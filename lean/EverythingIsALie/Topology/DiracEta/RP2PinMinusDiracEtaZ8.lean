/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Matrix.Basic
import EverythingIsALie.Topology.DiracEta.RP4PinPlusDiracEtaZ16

/-!
# 2D `ℝℙ² = S² / ℤ₂` `Pin⁻` Dirac Spectrum, Quaternionic Kramers Doubling, `η = ±1/4`, and `ℤ₈` Phase

1. Explicit `2×2` Hermitian Euclidean `Cl(3)` Pauli matrices `σ₁, σ₂, σ₃` (`σ₁ σ₂ σ₃ = i I₂`), `Pin⁻(3)`
   generators `e_μ = i σ_μ` (`e_μ e_ν + e_ν e_μ = -2 δ_{μν} I₂`, `e_1 e_2 e_3 = I₂`), and real
   quaternionic charge-conjugation matrix `K = i σ₂` (`K² = -I₂`, `K σ̄_μ = -σ_μ K`); antilinear
   `𝒥(ψ) = K ψ̄` satisfies `𝒥² = -1`, `⟨ψ, 𝒥(ψ)⟩ = 0`, forcing even complex dimension on `𝒥`-invariant subspaces.
2. Algebraic 3D Dirac operator `D_k : P_k(ℝ³) ⊗ ℂ² → P_{k-1}(ℝ³) ⊗ ℂ²`, surjectivity via `Δ₃`, exact `S²`
   harmonic spinor multiplicity `dim_ℂ(ker D_k) = 2(k + 1)`, and `D_k 𝒥 = -𝒥 D_k` (`k + 1` Kramers pairs).
3. Spherical Dirac operator `D_{S²}` with eigenvalues `±(k + 1)` on `ker D_k` and `γ_r (ker D_k)`, `[D_{S²}, 𝒥] = 0`,
   antipodal `Pin⁻` lifts `P̃_±(φ)(x) = ±φ(-x)`, complex Abel `η`-invariant `±1/2`, and Kramers-halved `Pin⁻`
   `η`-invariant `±1/4`.
4. Defines `etaPinMinusRP2 : ℝ` directly from the proved Abel limit (`= 1/4`), proves exact `ℤ₈` Dai–Freed phase
   periodicity `exp(2πi N (η_{Pin⁻} / 2)) = 1 ↔ 8 ∣ N`, and links `ℝℙ²` to `ℝℙ⁴` via the Smith-cascade
   relation `η_{Pin⁻}(ℝℙ²) = 2 η_{Pin⁺}(ℝℙ⁴)`. That this phase is a bordism invariant on `Ω₂^{Pin⁻}`
   (Kitaev 2009; Fidkowski–Kitaev 2010; Witten 2016, RMP 88, 035001 §III.B) is taken from the literature,
   and bordism completeness remains open.
-/

noncomputable section
namespace EverythingIsALie.Topology.RP2PinMinusDiracEta
open Complex Real Filter _root_.Topology Matrix MvPolynomial BigOperators

/-! ## Part 1: Explicit 3D Euclidean `Cl(3)` Pauli Matrices & Quaternionic Kramers Structure -/

/-- Explicit `2×2` Hermitian Euclidean `Cl(3)` Pauli matrices `σ₁, σ₂, σ₃`. -/
def pauli3D : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![0, 1; 1, 0] | 1 => !![0, -I; I, 0] | 2 => !![1, 0; 0, -1]
theorem pauli3D_hermitian (μ : Fin 3) : (pauli3D μ)ᴴ = pauli3D μ := by fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauli3D, Matrix.conjTranspose_apply]

/-- Exact 3D Euclidean `Cl(3)` Clifford anticommutation, volume element `σ₁ σ₂ σ₃ = i I₂`, and `Pin⁻(3)` lift. -/
theorem pauli3D_anticomm (μ ν : Fin 3) : pauli3D μ * pauli3D ν + pauli3D ν * pauli3D μ = (if μ = ν then (2 : ℂ) else 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  fin_cases μ <;> fin_cases ν <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [pauli3D] <;> ring_nf
theorem pauli3D_volume_element : pauli3D 0 * pauli3D 1 * pauli3D 2 = I • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by ext i j; fin_cases i <;> fin_cases j <;> simp [pauli3D, Matrix.mul_apply, Fin.sum_univ_two]
theorem pinMinus3D_clifford_and_volume :
    (∀ μ ν : Fin 3, (I • pauli3D μ) * (I • pauli3D ν) + (I • pauli3D ν) * (I • pauli3D μ) = (if μ = ν then (-2 : ℂ) else 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ∧
    (I • pauli3D 0) * (I • pauli3D 1) * (I • pauli3D 2) = 1 := by
  refine ⟨fun μ ν => ?_, by calc (I • pauli3D 0) * (I • pauli3D 1) * (I • pauli3D 2) = (I * I * I) • (pauli3D 0 * pauli3D 1 * pauli3D 2) := by simp [smul_smul, mul_assoc]
    _ = 1 := by rw [pauli3D_volume_element, smul_smul]; simp⟩
  calc (I • pauli3D μ) * (I • pauli3D ν) + (I • pauli3D ν) * (I • pauli3D μ) = (I * I) • (pauli3D μ * pauli3D ν + pauli3D ν * pauli3D μ) := by simp [smul_add, smul_smul]
    _ = (if μ = ν then (-2 : ℂ) else 0) • 1 := by rw [pauli3D_anticomm, Complex.I_mul_I, smul_smul]; split_ifs <;> simp

/-- Real `2×2` quaternionic charge-conjugation matrix `K = i σ₂` (`K² = -I₂`, `K σ̄_μ = -σ_μ K`). -/
def kramersMat2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
theorem kramersMat2_real : kramersMat2.map (starRingEnd ℂ) = kramersMat2 := by ext i j; fin_cases i <;> fin_cases j <;> simp [kramersMat2]
theorem kramersMat2_sq : kramersMat2 * kramersMat2 = -1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [kramersMat2, Matrix.mul_apply, Fin.sum_univ_two]
private lemma kramersMat2_transpose : kramersMat2ᵀ = -kramersMat2 := by ext i j; fin_cases i <;> fin_cases j <;> simp [kramersMat2]
private lemma kramersMat2_conjTranspose_mul : kramersMat2ᴴ * kramersMat2 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [kramersMat2, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
theorem kramersMat2_anticomm_conj_pauli3D (μ : Fin 3) : kramersMat2 * (pauli3D μ).map (starRingEnd ℂ) = -(pauli3D μ * kramersMat2) := by
  fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [kramersMat2, pauli3D, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_two]

/-- Antilinear quaternionic Kramers operator `𝒥(ψ) = K ψ̄` and Hermitian inner product on `Fin 2 → ι → ℂ`. -/
def kramersOp2 {ι : Type*} (ψ : Fin 2 → ι → ℂ) : Fin 2 → ι → ℂ := fun a i => ∑ b : Fin 2, kramersMat2 a b * star (ψ b i)
def hermitianInner2 {ι : Type*} [Fintype ι] (ψ φ : Fin 2 → ι → ℂ) : ℂ := ∑ a : Fin 2, ∑ i : ι, star (ψ a i) * φ a i
theorem kramersOp2_sq {ι : Type*} (ψ : Fin 2 → ι → ℂ) : kramersOp2 (kramersOp2 ψ) = -ψ := by
  ext a i; simp only [kramersOp2, Pi.neg_apply, star_sum, star_mul', star_star, Finset.mul_sum]
  simp_rw [show ∀ b c : Fin 2, star (kramersMat2 b c) = kramersMat2 b c from fun b c => congrFun (congrFun kramersMat2_real b) c, ← mul_assoc]
  rw [Finset.sum_comm]; simp_rw [show ∀ c : Fin 2, ∑ b : Fin 2, kramersMat2 a b * kramersMat2 b c * ψ c i = (kramersMat2 * kramersMat2) a c * ψ c i from fun c => by rw [← Finset.sum_mul, Matrix.mul_apply], kramersMat2_sq]; simp [Matrix.one_apply]
theorem kramersOp2_orthogonal {ι : Type*} [Fintype ι] (ψ : Fin 2 → ι → ℂ) : hermitianInner2 ψ (kramersOp2 ψ) = 0 := by
  have hneg : hermitianInner2 ψ (kramersOp2 ψ) = -hermitianInner2 ψ (kramersOp2 ψ) := calc
    hermitianInner2 ψ (kramersOp2 ψ) = ∑ i : ι, ∑ a : Fin 2, ∑ b : Fin 2, star (ψ a i) * (kramersMat2 a b * star (ψ b i)) := by simp only [hermitianInner2, kramersOp2, Finset.mul_sum]; rw [Finset.sum_comm]
    _ = ∑ i : ι, ∑ b : Fin 2, ∑ a : Fin 2, -(star (ψ b i) * (kramersMat2 b a * star (ψ a i))) := Finset.sum_congr rfl fun i _ => by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [show kramersMat2 b a = -kramersMat2 a b from congrFun (congrFun kramersMat2_transpose a) b]; ring
    _ = -hermitianInner2 ψ (kramersOp2 ψ) := by simp only [Finset.sum_neg_distrib, hermitianInner2, kramersOp2, Finset.mul_sum]; rw [Finset.sum_comm]
  linear_combination hneg / 2
theorem kramersOp2_antiunitary {ι : Type*} [Fintype ι] (ψ φ : Fin 2 → ι → ℂ) :
    hermitianInner2 (kramersOp2 ψ) (kramersOp2 φ) = hermitianInner2 φ ψ := by
  have hH : ∀ b c : Fin 2, ∑ a : Fin 2, star (kramersMat2 a b) * kramersMat2 a c = if b = c then 1 else 0 := fun b c => by simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using congrFun (congrFun kramersMat2_conjTranspose_mul b) c
  calc hermitianInner2 (kramersOp2 ψ) (kramersOp2 φ) = ∑ a : Fin 2, ∑ i : ι, ∑ b : Fin 2, ∑ c : Fin 2, (star (kramersMat2 a b) * ψ b i) * (kramersMat2 a c * star (φ c i)) := by
          simp only [hermitianInner2, kramersOp2, star_sum, star_mul', star_star, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => Finset.sum_comm
    _ = ∑ i : ι, ∑ b : Fin 2, ∑ c : Fin 2, (∑ a : Fin 2, star (kramersMat2 a b) * kramersMat2 a c) * (star (φ c i) * ψ b i) := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun a _ => by ring
    _ = hermitianInner2 φ ψ := by simp_rw [hH]; simp [hermitianInner2, Finset.sum_add_distrib]
private lemma hermitianInner2_self_eq_zero {ι : Type*} [Fintype ι] {ψ : Fin 2 → ι → ℂ} : hermitianInner2 ψ ψ = 0 ↔ ψ = 0 := by
  refine ⟨fun h => ?_, fun h => by subst h; simp [hermitianInner2]⟩
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a _ => Finset.sum_nonneg fun i _ => by positivity).mp (show ∑ a : Fin 2, ∑ i : ι, ((ψ a i).re ^ 2 + (ψ a i).im ^ 2) = 0 by simpa [hermitianInner2, Complex.mul_re, sq] using congrArg Complex.re h)
  ext a i; have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => by positivity).mp (h1 a (Finset.mem_univ a)) i (Finset.mem_univ i)
  exact Complex.ext (by simp only [Pi.zero_apply, Complex.zero_re]; nlinarith) (by simp only [Pi.zero_apply, Complex.zero_im]; nlinarith)
private lemma hermitianInner2_conj_symm {ι : Type*} [Fintype ι] (ψ φ : Fin 2 → ι → ℂ) : star (hermitianInner2 ψ φ) = hermitianInner2 φ ψ := by simp [hermitianInner2, mul_comm]

/-- Kramers linear independence and even-dimension theorem for `𝒥`-invariant finite-dimensional complex subspaces. -/
theorem kramersOp2_linearIndependent {ι : Type*} [Fintype ι] {ψ : Fin 2 → ι → ℂ} (hψ : ψ ≠ 0) : LinearIndependent ℂ ![ψ, kramersOp2 ψ] := by
  rw [Fintype.linearIndependent_iff]; intro g hg i; have hsum : g 0 • ψ + g 1 • kramersOp2 ψ = 0 := by simpa [Fin.sum_univ_two] using hg
  have hinner : g 0 * hermitianInner2 ψ ψ + g 1 * hermitianInner2 ψ (kramersOp2 ψ) = 0 := by
    rw [show g 0 * hermitianInner2 ψ ψ + g 1 * hermitianInner2 ψ (kramersOp2 ψ) = hermitianInner2 ψ (g 0 • ψ + g 1 • kramersOp2 ψ) by
      simp only [hermitianInner2, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib, Finset.mul_sum]; congr 1 <;> (refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ => by ring), hsum]; simp [hermitianInner2]
  rw [kramersOp2_orthogonal, mul_zero, add_zero] at hinner
  have hg0 : g 0 = 0 := (mul_eq_zero.mp hinner).resolve_right (mt hermitianInner2_self_eq_zero.mp hψ); rw [hg0, zero_smul, zero_add] at hsum
  have hg1 : g 1 = 0 := (smul_eq_zero.mp hsum).resolve_right fun h => hψ (by have h0 := kramersOp2_sq ψ; rw [h, show kramersOp2 (0 : Fin 2 → ι → ℂ) = 0 by ext; simp [kramersOp2]] at h0; exact neg_eq_zero.mp h0.symm)
  fin_cases i <;> assumption

theorem even_finrank_of_kramers2_invariant {ι : Type*} [Fintype ι] (V : Submodule ℂ (Fin 2 → ι → ℂ)) (hV : ∀ v ∈ V, kramersOp2 v ∈ V) :
    Even (Module.finrank ℂ V) := by
  induction hn : Module.finrank ℂ V using Nat.strongRecOn generalizing V with
  | ind n ih =>
    by_cases hn0 : n = 0
    · exact hn0 ▸ Even.zero
    · obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (show V ≠ ⊥ from fun h => hn0 (by rw [← hn, h, finrank_bot]))
      let φ : V →ₗ[ℂ] (ℂ × ℂ) :=
        { toFun := fun w => (hermitianInner2 u w.1, hermitianInner2 (kramersOp2 u) w.1),
          map_add' := fun x y => by ext <;> simp [hermitianInner2, mul_add, Finset.sum_add_distrib],
          map_smul' := fun c x => by ext <;> simp [hermitianInner2, mul_left_comm, mul_add, Finset.mul_sum] }
      have hsurj : Function.Surjective φ := fun ⟨α, β⟩ => by
        let r : ℂ := hermitianInner2 u u; have hr : r ≠ 0 := mt hermitianInner2_self_eq_zero.mp hu0
        have h12 : hermitianInner2 u (kramersOp2 u) = 0 := kramersOp2_orthogonal u; have h21 : hermitianInner2 (kramersOp2 u) u = 0 := by rw [← hermitianInner2_conj_symm, h12, star_zero]
        refine ⟨(α * r⁻¹) • ⟨u, hu⟩ + (β * r⁻¹) • ⟨kramersOp2 u, hV u hu⟩, ?_⟩; rw [map_add, map_smul, map_smul]; ext <;> simp [φ, r, h12, h21, kramersOp2_antiunitary u u, mul_assoc, inv_mul_cancel₀ hr]
      have hrk := LinearMap.finrank_range_add_finrank_ker φ; rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_prod, Module.finrank_self, hn] at hrk
      let W : Submodule ℂ (Fin 2 → ι → ℂ) := (LinearMap.ker φ).map V.subtype; have hW_fin : Module.finrank ℂ W = Module.finrank ℂ (LinearMap.ker φ) := Submodule.finrank_map_subtype_eq V _
      have hW_inv : ∀ w ∈ W, kramersOp2 w ∈ W := by
        rintro _ ⟨⟨w, hwV⟩, hwK, rfl⟩; have h1 : hermitianInner2 u w = 0 := congrArg Prod.fst (LinearMap.mem_ker.mp hwK); have h2 : hermitianInner2 (kramersOp2 u) w = 0 := congrArg Prod.snd (LinearMap.mem_ker.mp hwK)
        refine ⟨⟨kramersOp2 w, hV w hwV⟩, LinearMap.mem_ker.mpr (Prod.ext ?_ ?_), rfl⟩
        · change hermitianInner2 u (kramersOp2 w) = 0; rw [← kramersOp2_antiunitary (kramersOp2 w) u, kramersOp2_sq, show hermitianInner2 (-w) (kramersOp2 u) = -hermitianInner2 w (kramersOp2 u) by simp [hermitianInner2, Finset.sum_neg_distrib], ← hermitianInner2_conj_symm, h2, star_zero, neg_zero]
        · change hermitianInner2 (kramersOp2 u) (kramersOp2 w) = 0; rw [kramersOp2_antiunitary, ← hermitianInner2_conj_symm, h1, star_zero]
      rw [show n = Module.finrank ℂ W + 2 by omega]; exact (ih (Module.finrank ℂ W) (by omega) W hW_inv rfl).add ⟨1, rfl⟩

/-- Specialization of Kramers doubling to `ℂ²` (`Fin 2 → ℂ`). -/
def kramersVec2 (ψ : Fin 2 → ℂ) : Fin 2 → ℂ := fun a => ∑ b : Fin 2, kramersMat2 a b * star (ψ b)
theorem kramersVec2_sq (ψ : Fin 2 → ℂ) : kramersVec2 (kramersVec2 ψ) = -ψ := by ext a; exact congrFun (congrFun (kramersOp2_sq (fun b (_ : Unit) => ψ b)) a) ()
theorem kramersVec2_orthogonal (ψ : Fin 2 → ℂ) : (∑ a : Fin 2, star (ψ a) * kramersVec2 ψ a) = 0 := by simpa [hermitianInner2, kramersOp2, kramersVec2] using kramersOp2_orthogonal (fun b (_ : Unit) => ψ b)

/-! ## Part 2: Algebraic 3D Euclidean Dirac Operator, Surjectivity, `S²` Harmonic Spinors & Kramers Invariance -/

abbrev HomPoly3 (k : ℕ) := MvPolynomial.homogeneousSubmodule (Fin 3) ℂ k
private def degN (n k : ℕ) : Finset (Fin (n + 1) → ℕ) := (Fintype.piFinset fun _ : Fin (n + 1) => Finset.range (k + 1)).filter fun d => ∑ i, d i = k
def deg3 (k : ℕ) : Finset (Fin 3 → ℕ) := degN 2 k
private abbrev toM3 (d : Fin 3 → ℕ) : Fin 3 →₀ ℕ := Finsupp.equivFunOnFinite.symm d
private lemma mem_degN_iff {n k : ℕ} {d : Fin (n + 1) → ℕ} : d ∈ degN n k ↔ ∑ i, d i = k := by
  simp only [degN, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]; intro h i; have := Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i); omega
private lemma mem_deg3_iff {k : ℕ} {d : Fin 3 → ℕ} : d ∈ deg3 k ↔ d 0 + d 1 + d 2 = k := by rw [deg3, mem_degN_iff, Fin.sum_univ_three]
private lemma deg_eq_sum3 (d : Fin 3 →₀ ℕ) : d.degree = d 0 + d 1 + d 2 := by
  rw [Finsupp.degree_apply, ← Fin.sum_univ_three]; exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
private lemma weight1_eq_deg3 (d : Fin 3 →₀ ℕ) : Finsupp.weight (1 : Fin 3 → ℕ) d = d.degree := DFunLike.congr_fun Finsupp.degree_eq_weight_one.symm d
private def homMonom3 {k : ℕ} (d : { d // d ∈ deg3 k }) : HomPoly3 k := ⟨MvPolynomial.monomial (toM3 d.1) 1, MvPolynomial.isHomogeneous_monomial 1 (by rw [deg_eq_sum3]; exact mem_deg3_iff.mp d.2)⟩
private lemma coeff_sum_homMonom3 {k : ℕ} (f : { d // d ∈ deg3 k } → ℂ) (m : Fin 3 →₀ ℕ) :
    MvPolynomial.coeff m (∑ d : { d // d ∈ deg3 k }, f d • homMonom3 d).1 = if hm : (fun i => m i) ∈ deg3 k then f ⟨fun i => m i, hm⟩ else 0 := by
  simp only [homMonom3, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with hm
  · exact (Finset.sum_eq_single ⟨fun i => m i, hm⟩ (fun b _ hbm => by simp [show toM3 b.1 ≠ m from fun h => hbm (Subtype.ext (by ext i; exact congrArg (fun f => f i) h))]) (fun h => (h (Finset.mem_univ _)).elim)).trans (by simp [show toM3 (fun i => m i) = m by ext i; rfl])
  · exact Finset.sum_eq_zero fun b _ => by simp [show toM3 b.1 ≠ m from fun h => hm (by rw [show (fun i => m i) = b.1 by ext i; exact (congrArg (fun f => f i) h).symm]; exact b.2)]

def homPoly3Equiv (k : ℕ) : HomPoly3 k ≃ₗ[ℂ] ({ d // d ∈ deg3 k } → ℂ) where
  toFun p d := MvPolynomial.coeff (toM3 d.1) p.1
  invFun f := ∑ d : { d // d ∈ deg3 k }, f d • homMonom3 d
  map_add' _ _ := funext fun _ => MvPolynomial.coeff_add _ _ _
  map_smul' _ _ := funext fun _ => MvPolynomial.coeff_smul _ _ _
  left_inv p := Subtype.ext <| MvPolynomial.ext _ _ fun m => by
    dsimp only; rw [coeff_sum_homMonom3]; split_ifs with hm
    · rw [show toM3 (fun i => m i) = m by ext i; rfl]
    · symm; by_contra hc; exact hm (mem_deg3_iff.mpr (by rw [← deg_eq_sum3, ← weight1_eq_deg3]; exact ((MvPolynomial.mem_homogeneousSubmodule k p.1).mp p.2) hc))
  right_inv f := funext fun d => by dsimp only; rw [coeff_sum_homMonom3]; change (if hm : d.1 ∈ deg3 k then f ⟨d.1, hm⟩ else 0) = f d; rw [dif_pos d.2]
def homPoly3Basis (k : ℕ) : Module.Basis { d // d ∈ deg3 k } ℂ (HomPoly3 k) := (Pi.basisFun ℂ { d // d ∈ deg3 k }).map (homPoly3Equiv k).symm
private lemma homPoly3Basis_apply {k : ℕ} (d : { d // d ∈ deg3 k }) : homPoly3Basis k d = homMonom3 d := by simp [homPoly3Basis, homPoly3Equiv, Pi.single_apply]
instance (k : ℕ) : Module.Finite ℂ (HomPoly3 k) := Module.Finite.of_basis (homPoly3Basis k)
private lemma sum_choose_hockey (n k : ℕ) : ∑ j ∈ Finset.range (k + 1), Nat.choose (j + n) n = Nat.choose (k + n + 1) (n + 1) := by
  induction k with | zero => simp | succ k ih => rw [Finset.sum_range_succ, ih, show k + 1 + n + 1 = (k + n + 1) + 1 by omega, Nat.choose_succ_succ (k + n + 1) n, show k + 1 + n = k + n + 1 by omega, add_comm]
private lemma card_degN (n k : ℕ) : (degN n k).card = Nat.choose (k + n) n := by
  induction n generalizing k with
  | zero => rw [show degN 0 k = {fun _ : Fin 1 => k} by ext d; simp only [mem_degN_iff, Finset.mem_singleton]; exact ⟨fun h => funext fun i => by fin_cases i; simpa using h, fun h => by subst h; simp⟩, Finset.card_singleton, Nat.choose_zero_right]
  | succ n ih =>
    let snocN : ℕ → (Fin (n + 1) → ℕ) → (Fin (n + 2) → ℕ) := fun m f => Fin.snoc (α := fun _ => ℕ) f m
    have hpart : degN (n + 1) k = (Finset.range (k + 1)).biUnion fun m => (degN n (k - m)).image (snocN m) := by
      ext d; simp only [mem_degN_iff, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
      refine ⟨fun hd => ⟨d (Fin.last (n + 1)), by have := Finset.single_le_sum (f := d) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (Fin.last (n + 1))); omega, Fin.init d, by rw [Fin.sum_univ_castSucc] at hd; change ∑ i : Fin (n + 1), d i.castSucc = k - d (Fin.last (n + 1)); omega, Fin.snoc_init_self d⟩,
        fun ⟨m, hm, f, hf, hEq⟩ => by subst hEq; rw [Fin.sum_univ_castSucc]; simp only [snocN, Fin.snoc_castSucc, Fin.snoc_last]; omega⟩
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (k + 1)) : Set ℕ) fun m => (degN n (k - m)).image (snocN m) := fun m₁ _ m₂ _ hne => by
      change Disjoint _ _; rw [Finset.disjoint_left]; intro d h1 h2; rcases Finset.mem_image.mp h1 with ⟨_, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨_, _, hEq⟩; have := congrFun hEq (Fin.last (n + 1)); simp [snocN] at this; exact hne this.symm
    rw [hpart, Finset.card_biUnion hdisj, Finset.sum_congr rfl fun m _ => Finset.card_image_of_injective _ fun f g h => funext fun i => by simpa [snocN] using congrFun h (Fin.castSucc i), Finset.sum_congr rfl fun m _ => ih (k - m),
      show ∑ m ∈ Finset.range (k + 1), Nat.choose (k - m + n) n = ∑ m ∈ Finset.range (k + 1), Nat.choose (k + 1 - 1 - m + n) n from rfl, Finset.sum_range_reflect (fun j => Nat.choose (j + n) n) (k + 1), sum_choose_hockey]; rfl
theorem finrank_homPoly3 (k : ℕ) : Module.finrank ℂ (HomPoly3 k) = Nat.choose (k + 2) 2 := by rw [Module.finrank_eq_card_basis (homPoly3Basis k), Fintype.card_coe]; exact card_degN 2 k

private lemma pderiv_mem_homPoly3 {k : ℕ} (μ : Fin 3) {p : MvPolynomial (Fin 3) ℂ} (hp : p ∈ HomPoly3 (k + 1)) : MvPolynomial.pderiv μ p ∈ HomPoly3 k := by
  rw [MvPolynomial.mem_homogeneousSubmodule] at hp ⊢; intro m hm; rw [MvPolynomial.coeff_pderiv] at hm; have hdeg : (m + Finsupp.single μ 1).degree = k + 1 := by rw [← weight1_eq_deg3]; exact hp (left_ne_zero_of_mul hm)
  rw [weight1_eq_deg3, deg_eq_sum3]; rw [deg_eq_sum3] at hdeg; fin_cases μ <;> simp at hdeg <;> omega

/-- Partial derivative `∂_μ`, 3D Euclidean Dirac operator `D_k`, and 3D Laplacian `Δ₃`. -/
def pderivHom3 (μ : Fin 3) (k : ℕ) : HomPoly3 (k + 1) →ₗ[ℂ] HomPoly3 k where
  toFun p := ⟨MvPolynomial.pderiv μ p.1, pderiv_mem_homPoly3 μ p.2⟩
  map_add' p q := Subtype.ext (map_add (MvPolynomial.pderiv μ) p.1 q.1)
  map_smul' c p := Subtype.ext ((MvPolynomial.pderiv μ).toLinearMap.map_smul c p.1)
private lemma pderivHom3_comm (μ ν : Fin 3) (k : ℕ) (p : HomPoly3 (k + 2)) : pderivHom3 μ k (pderivHom3 ν (k + 1) p) = pderivHom3 ν k (pderivHom3 μ (k + 1) p) :=
  Subtype.ext <| MvPolynomial.ext _ _ fun m => by
    simp only [pderivHom3, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_pderiv]
    by_cases h : μ = ν
    · subst h; rfl
    · simp [h, Ne.symm h, add_assoc, add_comm (Finsupp.single μ 1)]; ring
def dirac3D : (k : ℕ) → (Fin 2 → HomPoly3 k) →ₗ[ℂ] (Fin 2 → HomPoly3 (k - 1))
  | 0 => 0
  | k + 1 =>
    { toFun := fun ψ a => ∑ μ : Fin 3, ∑ b : Fin 2, pauli3D μ a b • pderivHom3 μ k (ψ b),
      map_add' := fun _ _ => by ext; simp [smul_add, Finset.sum_add_distrib], map_smul' := fun c _ => by ext; simp [smul_comm c, Finset.smul_sum] }
def laplacian3D (k : ℕ) : HomPoly3 (k + 2) →ₗ[ℂ] HomPoly3 k := ∑ μ : Fin 3, (pderivHom3 μ k).comp (pderivHom3 μ (k + 1))
private lemma clifford3_comp_eq_diag {V : Type*} [AddCommGroup V] [Module ℂ V] (T : Fin 3 → Fin 3 → Fin 2 → V) (hcomm : ∀ μ ν c, T μ ν c = T ν μ c) (a : Fin 2) :
    (∑ μ : Fin 3, ∑ ν : Fin 3, ∑ c : Fin 2, (pauli3D μ * pauli3D ν) a c • T μ ν c) = ∑ μ : Fin 3, T μ μ a := by
  have hswap : (∑ μ, ∑ ν, ∑ c, (pauli3D μ * pauli3D ν) a c • T μ ν c) = ∑ μ, ∑ ν, ∑ c, (pauli3D ν * pauli3D μ) a c • T μ ν c := by rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun c _ => by rw [hcomm]
  exact smul_right_injective V (by norm_num : (2 : ℂ) ≠ 0) (calc
    (2 : ℂ) • (∑ μ, ∑ ν, ∑ c, (pauli3D μ * pauli3D ν) a c • T μ ν c) = (∑ μ, ∑ ν, ∑ c, (pauli3D μ * pauli3D ν) a c • T μ ν c) + (∑ μ, ∑ ν, ∑ c, (pauli3D ν * pauli3D μ) a c • T μ ν c) := by rw [two_smul, ← hswap]
    _ = ∑ μ, ∑ ν, ∑ c, ((pauli3D μ * pauli3D ν + pauli3D ν * pauli3D μ) a c) • T μ ν c := by simp_rw [← Finset.sum_add_distrib, ← add_smul, ← Matrix.add_apply]
    _ = (2 : ℂ) • ∑ μ, T μ μ a := by simp_rw [pauli3D_anticomm]; simp [Matrix.one_apply, Finset.smul_sum, mul_ite, ite_smul])
theorem dirac3D_sq_eq_laplacian3D (k : ℕ) (ψ : Fin 2 → HomPoly3 (k + 2)) (a : Fin 2) : dirac3D (k + 1) (dirac3D (k + 2) ψ) a = laplacian3D k (ψ a) := by
  have hexp : dirac3D (k + 1) (dirac3D (k + 2) ψ) a = ∑ μ : Fin 3, ∑ ν : Fin 3, ∑ c : Fin 2, (pauli3D μ * pauli3D ν) a c • pderivHom3 μ k (pderivHom3 ν (k + 1) (ψ c)) := by
    simp only [dirac3D, LinearMap.coe_mk, AddHom.coe_mk, map_sum, map_smul, Finset.smul_sum, smul_smul]; refine Finset.sum_congr rfl fun μ _ => ?_; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ν _ => ?_; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_; rw [← Finset.sum_smul, Matrix.mul_apply]
  rw [hexp, clifford3_comp_eq_diag (fun μ ν c => pderivHom3 μ k (pderivHom3 ν (k + 1) (ψ c))) (fun μ ν c => pderivHom3_comm μ ν k (ψ c))]; simp [laplacian3D]
private lemma toM3_sub_single (d : Fin 3 → ℕ) (μ : Fin 3) : toM3 d - Finsupp.single μ 1 = toM3 (Function.update d μ (d μ - 1)) := by ext j; by_cases h : j = μ <;> simp [h]
private lemma pderiv_sq_homMonom3 {k : ℕ} (μ : Fin 3) (d : { d // d ∈ deg3 (k + 2) }) :
    (pderivHom3 μ k (pderivHom3 μ (k + 1) (homMonom3 d))).1 = if 2 ≤ d.1 μ then (((d.1 μ * (d.1 μ - 1) : ℕ) : ℂ)) • MvPolynomial.monomial (toM3 (Function.update d.1 μ (d.1 μ - 2))) 1 else 0 := by
  simp only [pderivHom3, homMonom3, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.pderiv_monomial, toM3_sub_single]
  rw [show Function.update (Function.update d.1 μ (d.1 μ - 1)) μ (Function.update d.1 μ (d.1 μ - 1) μ - 1) = Function.update d.1 μ (d.1 μ - 2) by ext j; by_cases h : j = μ <;> simp [h]; omega]
  split_ifs with h2
  · simp [MvPolynomial.smul_monomial, show toM3 d.1 μ = d.1 μ from rfl, show toM3 (Function.update d.1 μ (d.1 μ - 1)) μ = d.1 μ - 1 by simp]
  · rcases (show d.1 μ = 0 ∨ d.1 μ = 1 by omega) with h | h <;> simp [show toM3 d.1 μ = d.1 μ from rfl, h]

/-- Surjectivity of `Δ₃`, `D_{k+1}`, and exact `S²` harmonic spinor multiplicity `2(k + 1)`. -/
theorem laplacian3D_surjective (k : ℕ) : Function.Surjective (laplacian3D k) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← (homPoly3Basis k).span_eq, Submodule.span_le]; rintro _ ⟨d, rfl⟩
  suffices ∀ n : ℕ, ∀ d : { d // d ∈ deg3 k }, d.1 1 + d.1 2 = n → homMonom3 d ∈ LinearMap.range (laplacian3D k) by rw [homPoly3Basis_apply]; exact this (d.1 1 + d.1 2) d rfl
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro d hsum; let d' : Fin 3 → ℕ := Function.update d.1 0 (d.1 0 + 2); have hd' : d' ∈ deg3 (k + 2) := mem_deg3_iff.mpr (by have := mem_deg3_iff.mp d.2; simp [d']; omega)
    let c : ℂ := (((d.1 0 + 2) * (d.1 0 + 1) : ℕ) : ℂ); have hc : c ≠ 0 := Nat.cast_ne_zero.mpr (Nat.mul_ne_zero (Nat.succ_ne_zero _) (Nat.succ_ne_zero _))
    have h0 : pderivHom3 0 k (pderivHom3 0 (k + 1) (homMonom3 ⟨d', hd'⟩)) = c • homMonom3 d := Subtype.ext (by rw [pderiv_sq_homMonom3 0 ⟨d', hd'⟩]; simp [d', c, homMonom3, Function.update_idem, Function.update_eq_self])
    have htail : ∀ μ : Fin 3, μ ≠ 0 → pderivHom3 μ k (pderivHom3 μ (k + 1) (homMonom3 ⟨d', hd'⟩)) ∈ LinearMap.range (laplacian3D k) := fun μ hμ => by
      by_cases h2 : 2 ≤ d' μ
      · let d'' : Fin 3 → ℕ := Function.update d' μ (d' μ - 2); have hd'' : d'' ∈ deg3 k := mem_deg3_iff.mpr (by have := mem_deg3_iff.mp hd'; fin_cases μ <;> simp_all [d''] <;> omega)
        have hlt : d'' 1 + d'' 2 < n := by fin_cases μ <;> simp_all [d'', d'] <;> omega
        rw [show pderivHom3 μ k (pderivHom3 μ (k + 1) (homMonom3 ⟨d', hd'⟩)) = (((d' μ * (d' μ - 1) : ℕ) : ℂ)) • homMonom3 ⟨d'', hd''⟩ from Subtype.ext (by rw [pderiv_sq_homMonom3 μ ⟨d', hd'⟩, if_pos h2]; rfl)]
        exact Submodule.smul_mem _ _ (ih _ hlt ⟨d'', hd''⟩ rfl)
      · rw [show pderivHom3 μ k (pderivHom3 μ (k + 1) (homMonom3 ⟨d', hd'⟩)) = 0 from Subtype.ext (by rw [pderiv_sq_homMonom3 μ ⟨d', hd'⟩, if_neg h2]; rfl)]; exact Submodule.zero_mem _
    have hlap : laplacian3D k (homMonom3 ⟨d', hd'⟩) = c • homMonom3 d + ∑ μ ∈ Finset.univ.erase (0 : Fin 3), pderivHom3 μ k (pderivHom3 μ (k + 1) (homMonom3 ⟨d', hd'⟩)) := by simp only [laplacian3D, LinearMap.coe_sum, Finset.sum_apply, LinearMap.comp_apply]; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Fin 3)), h0]
    have hrem : ∑ μ ∈ Finset.univ.erase (0 : Fin 3), pderivHom3 μ k (pderivHom3 μ (k + 1) (homMonom3 ⟨d', hd'⟩)) ∈ LinearMap.range (laplacian3D k) := Submodule.sum_mem _ fun μ hμ => htail μ (Finset.ne_of_mem_erase hμ)
    have hmem := Submodule.sub_mem _ (LinearMap.mem_range_self (laplacian3D k) (homMonom3 ⟨d', hd'⟩)) hrem; rw [hlap, add_sub_cancel_right] at hmem; simpa [smul_smul, inv_mul_cancel₀ hc] using Submodule.smul_mem _ c⁻¹ hmem
theorem dirac3D_surjective (k : ℕ) : Function.Surjective (dirac3D (k + 1)) := fun φ => by choose ψ hψ using fun a => laplacian3D_surjective k (φ a); exact ⟨dirac3D (k + 2) ψ, funext fun a => by rw [dirac3D_sq_eq_laplacian3D, hψ a]⟩
theorem finrank_ker_dirac3D (k : ℕ) : Module.finrank ℂ (LinearMap.ker (dirac3D k)) = 2 * (k + 1) := by
  have hpi : ∀ m : ℕ, Module.finrank ℂ (Fin 2 → HomPoly3 m) = 2 * Nat.choose (m + 2) 2 := fun m => by rw [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, finrank_homPoly3]
  cases k with
  | zero => rw [show LinearMap.ker (dirac3D 0) = ⊤ from LinearMap.ker_eq_top.mpr rfl, finrank_top, hpi 0]; decide
  | succ k =>
    have hrk := LinearMap.finrank_range_add_finrank_ker (dirac3D (k + 1)); rw [LinearMap.range_eq_top.mpr (dirac3D_surjective k), finrank_top, hpi (k + 1 - 1), hpi (k + 1)] at hrk
    change 2 * Nat.choose (k + 2) 2 + Module.finrank ℂ (LinearMap.ker (dirac3D (k + 1))) = 2 * Nat.choose (k + 1 + 2) 2 at hrk
    have hpas : Nat.choose (k + 1 + 2) 2 = Nat.choose (k + 2) 1 + Nat.choose (k + 2) 2 := by simpa [add_assoc] using Nat.choose_succ_succ (k + 2) 1
    rw [Nat.choose_one_right] at hpas; omega

/-- Coefficientwise complex conjugation and Kramers operator `𝒥` on `Fin 2 → HomPoly3 k`. -/
def conjPoly3 (k : ℕ) (p : HomPoly3 k) : HomPoly3 k :=
  ⟨MvPolynomial.map (starRingEnd ℂ) p.1, by rw [MvPolynomial.mem_homogeneousSubmodule]; intro m hm; rw [MvPolynomial.coeff_map] at hm; exact ((MvPolynomial.mem_homogeneousSubmodule k p.1).mp p.2) (fun h => hm (by rw [h, map_zero]))⟩
def kramersPoly3 (k : ℕ) (ψ : Fin 2 → HomPoly3 k) : Fin 2 → HomPoly3 k := fun a => ∑ b : Fin 2, kramersMat2 a b • conjPoly3 k (ψ b)
private lemma conjPoly3_smul (k : ℕ) (c : ℂ) (p : HomPoly3 k) : conjPoly3 k (c • p) = star c • conjPoly3 k p := Subtype.ext (by ext m; simp [conjPoly3, MvPolynomial.coeff_map, MvPolynomial.coeff_smul])
private lemma pderivHom3_conjPoly3 (μ : Fin 3) (k : ℕ) (p : HomPoly3 (k + 1)) : pderivHom3 μ k (conjPoly3 (k + 1) p) = conjPoly3 k (pderivHom3 μ k p) :=
  Subtype.ext <| MvPolynomial.ext _ _ fun m => by simp [pderivHom3, conjPoly3, MvPolynomial.coeff_pderiv, MvPolynomial.coeff_map]
private lemma pauliOp_anticomm_kramers {m n : ℕ} (op : Fin 3 → (HomPoly3 m →ₗ[ℂ] HomPoly3 n))
    (hop : ∀ μ p, op μ (conjPoly3 m p) = conjPoly3 n (op μ p)) (ψ : Fin 2 → HomPoly3 m) (a : Fin 2) :
    (∑ μ : Fin 3, ∑ b : Fin 2, pauli3D μ a b • op μ (kramersPoly3 m ψ b)) =
      -(kramersPoly3 n (fun b => ∑ μ : Fin 3, ∑ c : Fin 2, pauli3D μ b c • op μ (ψ c)) a) := by
  have hconj : ∀ b : Fin 2, conjPoly3 n (∑ μ : Fin 3, ∑ c : Fin 2, pauli3D μ b c • op μ (ψ c)) =
      ∑ μ : Fin 3, ∑ c : Fin 2, star (pauli3D μ b c) • conjPoly3 n (op μ (ψ c)) := fun b => Subtype.ext (by ext x; simp [conjPoly3, MvPolynomial.coeff_map, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul])
  have hanti : ∀ (μ : Fin 3) (c : Fin 2), (pauli3D μ * kramersMat2) a c = -((kramersMat2 * (pauli3D μ).map (starRingEnd ℂ)) a c) := fun μ c => by
    have h := congrFun (congrFun (kramersMat2_anticomm_conj_pauli3D μ) a) c; rw [Matrix.neg_apply] at h; rw [← neg_neg ((pauli3D μ * kramersMat2) a c), ← h]
  calc ∑ μ : Fin 3, ∑ b : Fin 2, pauli3D μ a b • op μ (kramersPoly3 m ψ b)
      = ∑ μ : Fin 3, ∑ c : Fin 2, (pauli3D μ * kramersMat2) a c • conjPoly3 n (op μ (ψ c)) := Finset.sum_congr rfl fun μ _ => by
          simp only [kramersPoly3, map_sum, map_smul, hop, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => by rw [← Finset.sum_smul, Matrix.mul_apply]
    _ = ∑ μ : Fin 3, ∑ c : Fin 2, -((kramersMat2 * (pauli3D μ).map (starRingEnd ℂ)) a c • conjPoly3 n (op μ (ψ c))) :=
          Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun c _ => by rw [hanti μ c]; exact neg_smul ((kramersMat2 * (pauli3D μ).map (starRingEnd ℂ)) a c) (conjPoly3 n (op μ (ψ c)))
    _ = -(∑ μ : Fin 3, ∑ c : Fin 2, (kramersMat2 * (pauli3D μ).map (starRingEnd ℂ)) a c • conjPoly3 n (op μ (ψ c))) := by simp only [Finset.sum_neg_distrib]
    _ = -(kramersPoly3 n (fun b => ∑ μ : Fin 3, ∑ c : Fin 2, pauli3D μ b c • op μ (ψ c)) a) := by
          congr 1; simp only [kramersPoly3, hconj, Finset.smul_sum, smul_smul]; conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun μ _ => ?_; conv_rhs => rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => by rw [Matrix.mul_apply, Finset.sum_smul]; exact Finset.sum_congr rfl fun b _ => by simp only [Matrix.map_apply]; rfl
theorem dirac3D_anticomm_kramersPoly3 (k : ℕ) (ψ : Fin 2 → HomPoly3 k) : dirac3D k (kramersPoly3 k ψ) = -kramersPoly3 (k - 1) (dirac3D k ψ) := by
  cases k with
  | zero => funext a; exact Subtype.ext (by simp [dirac3D, kramersPoly3, conjPoly3])
  | succ k => funext a; exact pauliOp_anticomm_kramers (fun μ => pderivHom3 μ k) (fun μ p => pderivHom3_conjPoly3 μ k p) ψ a
theorem kramersPoly3_mem_ker_dirac3D (k : ℕ) {ψ : Fin 2 → HomPoly3 k} (hψ : ψ ∈ LinearMap.ker (dirac3D k)) : kramersPoly3 k ψ ∈ LinearMap.ker (dirac3D k) := by
  rw [LinearMap.mem_ker] at hψ ⊢; rw [dirac3D_anticomm_kramersPoly3, hψ]; funext a; exact Subtype.ext (by simp [kramersPoly3, conjPoly3])
private def spinorCoordEquiv3 (k : ℕ) : (Fin 2 → HomPoly3 k) ≃ₗ[ℂ] (Fin 2 → { d // d ∈ deg3 k } → ℂ) := LinearEquiv.piCongrRight fun _ => homPoly3Equiv k
private lemma spinorCoordEquiv3_kramers (k : ℕ) (ψ : Fin 2 → HomPoly3 k) : spinorCoordEquiv3 k (kramersPoly3 k ψ) = kramersOp2 (spinorCoordEquiv3 k ψ) := by
  ext a d; simp [spinorCoordEquiv3, homPoly3Equiv, kramersPoly3, kramersOp2, conjPoly3, MvPolynomial.coeff_smul, MvPolynomial.coeff_map]
theorem even_finrank_of_kramersPoly3_invariant (k : ℕ) (V : Submodule ℂ (Fin 2 → HomPoly3 k)) (hV : ∀ v ∈ V, kramersPoly3 k v ∈ V) : Even (Module.finrank ℂ V) := by
  rw [LinearEquiv.finrank_eq ((spinorCoordEquiv3 k).submoduleMap V)]; refine even_finrank_of_kramers2_invariant _ ?_
  rintro _ ⟨v, hv, rfl⟩; exact ⟨kramersPoly3 k v, hV v hv, (spinorCoordEquiv3_kramers k v).symm⟩
theorem kramers_pairs_ker_dirac3D (k : ℕ) : Even (Module.finrank ℂ (LinearMap.ker (dirac3D k))) ∧ Module.finrank ℂ (LinearMap.ker (dirac3D k)) = 2 * (k + 1) :=
  ⟨even_finrank_of_kramersPoly3_invariant k _ fun _ h => kramersPoly3_mem_ker_dirac3D k h, finrank_ker_dirac3D k⟩

/-! ## Part 3: Spherical Dirac Operator on `S²`, Antipodal `Pin⁻` Quotient `ℝℙ²`, and Exact Abel `η`-Invariants -/

def mulXHom3 (μ : Fin 3) (k : ℕ) : HomPoly3 k →ₗ[ℂ] HomPoly3 (k + 1) where
  toFun p := ⟨MvPolynomial.X μ * p.1, by rw [show k + 1 = 1 + k by omega]; exact MvPolynomial.IsHomogeneous.mul (MvPolynomial.isHomogeneous_X ℂ μ) p.2⟩
  map_add' p q := Subtype.ext (mul_add _ p.1 q.1)
  map_smul' c p := Subtype.ext (mul_smul_comm c _ p.1)
def gammaRadial3 (k : ℕ) : (Fin 2 → HomPoly3 k) →ₗ[ℂ] (Fin 2 → HomPoly3 (k + 1)) where
  toFun ψ a := ∑ μ : Fin 3, ∑ b : Fin 2, pauli3D μ a b • mulXHom3 μ k (ψ b)
  map_add' _ _ := by ext; simp [smul_add, Finset.sum_add_distrib]
  map_smul' c _ := by ext; simp [smul_comm c, Finset.smul_sum]
theorem gammaRadial3_anticomm_kramersPoly3 (k : ℕ) (ψ : Fin 2 → HomPoly3 k) : gammaRadial3 k (kramersPoly3 k ψ) = -kramersPoly3 (k + 1) (gammaRadial3 k ψ) :=
  funext fun a => pauliOp_anticomm_kramers (fun μ => mulXHom3 μ k) (fun μ p => Subtype.ext (by simp [mulXHom3, conjPoly3, map_mul, MvPolynomial.map_X])) ψ a
theorem gammaRadial3_injective (k : ℕ) : Function.Injective (gammaRadial3 k) := by
  let rSq : MvPolynomial (Fin 3) ℂ := ∑ μ : Fin 3, (MvPolynomial.X μ) ^ 2
  have hrSq_ne : rSq ≠ 0 := fun h => by have h0 := congrArg (MvPolynomial.coeff (Finsupp.single (0 : Fin 3) 2)) h; simp [rSq, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial, Finsupp.single_eq_single_iff, Fin.sum_univ_three] at h0
  have hsq : ∀ (ψ : Fin 2 → HomPoly3 k) (a : Fin 2), (gammaRadial3 (k + 1) (gammaRadial3 k ψ) a).1 = rSq * (ψ a).1 := fun ψ a => by
    have hexp : (gammaRadial3 (k + 1) (gammaRadial3 k ψ) a).1 = ∑ μ : Fin 3, ∑ ν : Fin 3, ∑ c : Fin 2, (pauli3D μ * pauli3D ν) a c • (MvPolynomial.X μ * (MvPolynomial.X ν * (ψ c).1)) := by
      simp only [gammaRadial3, mulXHom3, LinearMap.coe_mk, AddHom.coe_mk, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, Finset.mul_sum, mul_smul_comm, Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun μ _ => ?_; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ν _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_; rw [← Finset.sum_smul, Matrix.mul_apply]
    rw [hexp, clifford3_comp_eq_diag (fun μ ν c => MvPolynomial.X μ * (MvPolynomial.X ν * (ψ c).1)) (fun μ ν c => mul_left_comm _ _ _)]; simp [rSq, sq, Finset.sum_mul, mul_assoc]
  rw [injective_iff_map_eq_zero]; intro ψ hψ; funext a; exact Subtype.ext (by have h0 := hsq ψ a; rw [hψ, map_zero] at h0; exact (mul_eq_zero.mp h0.symm).resolve_left hrSq_ne)

private lemma homPoly3_val_eq_sum {k : ℕ} (p : HomPoly3 k) : p.1 = ∑ d : { d // d ∈ deg3 k }, (homPoly3Equiv k p d) • (homMonom3 d).1 := by
  have h : p.1 = (∑ d : { d // d ∈ deg3 k }, (homPoly3Equiv k p d) • homMonom3 d).1 := congrArg Subtype.val ((homPoly3Equiv k).left_inv p).symm
  simpa only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul] using h
private lemma pderiv3_smul_eq (μ : Fin 3) (c : ℂ) (q : MvPolynomial (Fin 3) ℂ) : MvPolynomial.pderiv μ (c • q) = c • MvPolynomial.pderiv μ q := (MvPolynomial.pderiv μ).toLinearMap.map_smul c q
private lemma euler_identity_homPoly3 (k : ℕ) (p : HomPoly3 k) : ∑ μ : Fin 3, MvPolynomial.X μ * MvPolynomial.pderiv μ p.1 = (k : ℂ) • p.1 := by
  have hmon : ∀ d : { d // d ∈ deg3 k }, ∑ μ : Fin 3, MvPolynomial.X μ * MvPolynomial.pderiv μ (homMonom3 d).1 = (k : ℂ) • (homMonom3 d).1 := fun d => by
    have hterm : ∀ μ : Fin 3, MvPolynomial.X μ * MvPolynomial.pderiv μ (MvPolynomial.monomial (toM3 d.1) (1 : ℂ)) = (d.1 μ : ℂ) • MvPolynomial.monomial (toM3 d.1) 1 := fun μ => by
      rw [MvPolynomial.pderiv_monomial, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul, one_mul]
      by_cases h0 : d.1 μ = 0
      · simp [show toM3 d.1 μ = 0 from h0, h0]
      · rw [add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (by change 1 ≤ d.1 μ; omega)), MvPolynomial.smul_monomial, smul_eq_mul, mul_one]; rfl
    simp_rw [homMonom3, hterm, ← Finset.sum_smul]; congr 1; rw [Fin.sum_univ_three]; exact_mod_cast mem_deg3_iff.mp d.2
  conv_lhs => rw [homPoly3_val_eq_sum p]
  conv_rhs => rw [homPoly3_val_eq_sum p]
  simp only [map_sum, pderiv3_smul_eq, Finset.mul_sum, mul_smul_comm, Finset.smul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => by rw [← Finset.smul_sum, hmon d, smul_comm]

private lemma dirac3D_gammaRadial3 (k : ℕ) (ψ : Fin 2 → HomPoly3 k) (hψ : ψ ∈ LinearMap.ker (dirac3D k)) : dirac3D (k + 1) (gammaRadial3 k ψ) = ((2 * k + 3 : ℕ) : ℂ) • ψ := by
  funext a; refine Subtype.ext ?_
  have hleib : ∀ (μ ν : Fin 3) (q : MvPolynomial (Fin 3) ℂ), MvPolynomial.pderiv μ (MvPolynomial.X ν * q) = (if μ = ν then q else 0) + MvPolynomial.X ν * MvPolynomial.pderiv μ q := fun μ ν q => by
    rw [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply]; by_cases h : μ = ν
    · subst h; simp [smul_eq_mul, add_comm]
    · simp [h, Ne.symm h, smul_eq_mul]
  have hD0 : ∀ b : Fin 2, ∑ μ : Fin 3, ∑ c : Fin 2, pauli3D μ b c • MvPolynomial.pderiv μ (ψ c).1 = 0 := fun b => by
    cases k with
    | zero =>
      refine Finset.sum_eq_zero fun μ _ => Finset.sum_eq_zero fun c _ => ?_
      have h0 : MvPolynomial.pderiv μ (ψ c).1 = 0 := by
        ext m; rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_zero]; refine mul_eq_zero_of_left ?_ _; by_contra hc
        have hdeg : (m + Finsupp.single μ 1).degree = 0 := by rw [← weight1_eq_deg3]; exact ((MvPolynomial.mem_homogeneousSubmodule 0 (ψ c).1).mp (ψ c).2) hc
        rw [deg_eq_sum3] at hdeg; fin_cases μ <;> simp at hdeg
      simp [h0]
    | succ k' => simpa [dirac3D, pderivHom3] using congrArg Subtype.val (congrFun (LinearMap.mem_ker.mp hψ) b)
  have h1 : (dirac3D (k + 1) (gammaRadial3 k ψ) a).1 = ∑ μ : Fin 3, ∑ ν : Fin 3, ∑ c : Fin 2, (pauli3D μ * pauli3D ν) a c • ((if μ = ν then (ψ c).1 else 0) + MvPolynomial.X ν * MvPolynomial.pderiv μ (ψ c).1) := by
    simp only [dirac3D, gammaRadial3, pderivHom3, mulXHom3, LinearMap.coe_mk, AddHom.coe_mk, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, map_sum, pderiv3_smul_eq, Finset.smul_sum, smul_smul, hleib]
    refine Finset.sum_congr rfl fun μ _ => ?_; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ν _ => ?_; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_; rw [← Finset.sum_smul, Matrix.mul_apply]
  have hanti : ∀ μ ν : Fin 3, pauli3D μ * pauli3D ν = (if μ = ν then (2 : ℂ) else 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ) - pauli3D ν * pauli3D μ := fun μ ν => eq_sub_of_add_eq (pauli3D_anticomm μ ν)
  have hdiag : ∀ μ : Fin 3, pauli3D μ * pauli3D μ = 1 := fun μ => smul_right_injective (Matrix (Fin 2) (Fin 2) ℂ) (by norm_num : (2 : ℂ) ≠ 0) (by simpa [two_smul] using pauli3D_anticomm μ μ)
  rw [h1]; simp_rw [smul_add, Finset.sum_add_distrib]
  have hpart1 : ∑ μ : Fin 3, ∑ ν : Fin 3, ∑ c : Fin 2, (pauli3D μ * pauli3D ν) a c • (if μ = ν then (ψ c).1 else 0) = (3 : ℂ) • (ψ a).1 := by fin_cases a <;> simp [hdiag, Finset.sum_const, Algebra.smul_def, map_ofNat]
  have hpart2 : ∑ μ : Fin 3, ∑ ν : Fin 3, ∑ c : Fin 2, (pauli3D μ * pauli3D ν) a c • (MvPolynomial.X ν * MvPolynomial.pderiv μ (ψ c).1) = (2 * k : ℂ) • (ψ a).1 := by
    have hsplit : ∑ μ : Fin 3, ∑ ν : Fin 3, ∑ c : Fin 2, (pauli3D μ * pauli3D ν) a c • (MvPolynomial.X ν * MvPolynomial.pderiv μ (ψ c).1) =
        (∑ μ : Fin 3, ∑ ν : Fin 3, ∑ c : Fin 2, (((if μ = ν then (2 : ℂ) else 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) a c) • (MvPolynomial.X ν * MvPolynomial.pderiv μ (ψ c).1)) -
        (∑ μ : Fin 3, ∑ ν : Fin 3, ∑ c : Fin 2, (pauli3D ν * pauli3D μ) a c • (MvPolynomial.X ν * MvPolynomial.pderiv μ (ψ c).1)) := by
      simp_rw [← Finset.sum_sub_distrib, ← sub_smul]; exact Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => Finset.sum_congr rfl fun c _ => by rw [hanti μ ν, Matrix.sub_apply]
    have hA : ∑ μ : Fin 3, ∑ ν : Fin 3, ∑ c : Fin 2, (((if μ = ν then (2 : ℂ) else 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) a c) • (MvPolynomial.X ν * MvPolynomial.pderiv μ (ψ c).1) = (2 * k : ℂ) • (ψ a).1 := by
      simp_rw [show ∀ μ ν : Fin 3, ∑ c : Fin 2, (((if μ = ν then (2 : ℂ) else 0) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) a c) • (MvPolynomial.X ν * MvPolynomial.pderiv μ (ψ c).1) = (if μ = ν then (2 : ℂ) else 0) • (MvPolynomial.X ν * MvPolynomial.pderiv μ (ψ a).1) from fun μ ν => by simp [Matrix.one_apply, mul_ite, ite_smul], ite_smul, zero_smul]
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]; rw [← Finset.smul_sum, euler_identity_homPoly3, smul_smul]
    have hB : ∑ μ : Fin 3, ∑ ν : Fin 3, ∑ c : Fin 2, (pauli3D ν * pauli3D μ) a c • (MvPolynomial.X ν * MvPolynomial.pderiv μ (ψ c).1) = 0 := by
      rw [Finset.sum_comm]; refine Finset.sum_eq_zero fun ν _ => ?_
      rw [show ∑ μ : Fin 3, ∑ c : Fin 2, (pauli3D ν * pauli3D μ) a c • (MvPolynomial.X ν * MvPolynomial.pderiv μ (ψ c).1) = ∑ b : Fin 2, pauli3D ν a b • (MvPolynomial.X ν * ∑ μ : Fin 3, ∑ c : Fin 2, pauli3D μ b c • MvPolynomial.pderiv μ (ψ c).1) by
        symm; simp_rw [Finset.mul_sum, mul_smul_comm, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun μ _ => ?_; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun c _ => ?_; rw [← Finset.sum_smul, Matrix.mul_apply]]
      simp_rw [hD0, mul_zero, smul_zero, Finset.sum_const_zero]
    rw [hsplit, hA, hB, sub_zero]
  rw [hpart1, hpart2, ← add_smul]; change _ = (((2 * k + 3 : ℕ) : ℂ) • (ψ a).1); congr 1; push_cast; ring

/-- Algebraic spherical Dirac operator `D_{S²} = (m + 1) I - γ_r D` on `P_m(ℝ³) ⊗ ℂ²`. -/
def sphericalDirac3 : (m : ℕ) → (Fin 2 → HomPoly3 m) →ₗ[ℂ] (Fin 2 → HomPoly3 m)
  | 0 => (1 : ℂ) • LinearMap.id
  | m + 1 => (((m + 1 + 1 : ℕ) : ℂ) • LinearMap.id) - (gammaRadial3 m).comp (dirac3D (m + 1))
theorem sphericalDirac3_on_ker (k : ℕ) {ψ : Fin 2 → HomPoly3 k} (hψ : ψ ∈ LinearMap.ker (dirac3D k)) : sphericalDirac3 k ψ = ((k + 1 : ℕ) : ℂ) • ψ := by cases k <;> simp [sphericalDirac3, LinearMap.mem_ker.mp hψ]
theorem sphericalDirac3_on_gammaRadial3_ker (k : ℕ) {ψ : Fin 2 → HomPoly3 k} (hψ : ψ ∈ LinearMap.ker (dirac3D k)) : sphericalDirac3 (k + 1) (gammaRadial3 k ψ) = -(((k + 1 : ℕ) : ℂ)) • gammaRadial3 k ψ := by
  simp only [sphericalDirac3, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.comp_apply, dirac3D_gammaRadial3 k ψ hψ, map_smul, ← sub_smul]; congr 1; push_cast; ring
theorem sphericalDirac3_comm_kramersPoly3 (m : ℕ) (ψ : Fin 2 → HomPoly3 m) : sphericalDirac3 m (kramersPoly3 m ψ) = kramersPoly3 m (sphericalDirac3 m ψ) := by
  have hk_sub : ∀ φ₁ φ₂ : Fin 2 → HomPoly3 m, kramersPoly3 m (φ₁ - φ₂) = kramersPoly3 m φ₁ - kramersPoly3 m φ₂ := fun φ₁ φ₂ => by funext a; exact Subtype.ext (by simp [kramersPoly3, conjPoly3, map_sub, smul_sub]; abel)
  have hk_nat : ∀ (n : ℕ) (φ : Fin 2 → HomPoly3 m), kramersPoly3 m ((n : ℂ) • φ) = (n : ℂ) • kramersPoly3 m φ := fun n φ => by funext a; simp only [kramersPoly3, Pi.smul_apply, conjPoly3_smul, star_natCast, Finset.smul_sum, smul_smul, mul_comm]
  cases m with
  | zero => simp [sphericalDirac3]
  | succ m =>
    simp only [sphericalDirac3, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, LinearMap.comp_apply, hk_sub, hk_nat, dirac3D_anticomm_kramersPoly3, map_neg]
    exact congrArg (((m + 1 + 1 : ℕ) : ℂ) • kramersPoly3 (m + 1) ψ - ·) (by change -(gammaRadial3 m (kramersPoly3 m (dirac3D (m + 1) ψ))) = _; rw [gammaRadial3_anticomm_kramersPoly3, neg_neg])

/-- Antipodal pullback `x ↦ -x` and the two `Pin⁻` lifts `P̃_±(φ)(x) = ±φ(-x)` (`true` = `P̃_+`, `false` = `P̃_-`). -/
private def antipodalAlgHom3 : MvPolynomial (Fin 3) ℂ →ₐ[ℂ] MvPolynomial (Fin 3) ℂ := MvPolynomial.aeval (fun μ : Fin 3 => -(MvPolynomial.X μ))
private lemma antipodalAlgHom3_on_homPoly3 (k : ℕ) (p : HomPoly3 k) : antipodalAlgHom3 p.1 = ((-1 : ℂ) ^ k) • p.1 := by
  have hmon : ∀ d : { d // d ∈ deg3 k }, antipodalAlgHom3 (homMonom3 d).1 = ((-1 : ℂ) ^ k) • (homMonom3 d).1 := fun d => by
    change antipodalAlgHom3 (MvPolynomial.monomial (toM3 d.1) 1) = ((-1 : ℂ) ^ k) • MvPolynomial.monomial (toM3 d.1) 1
    rw [antipodalAlgHom3, MvPolynomial.aeval_monomial, map_one, one_mul, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod, Finsupp.prod]
    simp_rw [show ∀ μ : Fin 3, (-(MvPolynomial.X μ : MvPolynomial (Fin 3) ℂ)) ^ (toM3 d.1 μ) = MvPolynomial.C ((-1 : ℂ) ^ (toM3 d.1 μ)) * (MvPolynomial.X μ) ^ (toM3 d.1 μ) from fun μ => by rw [neg_pow, map_pow, map_neg, map_one]]
    rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_pow_eq_pow_sum, Algebra.smul_def, MvPolynomial.algebraMap_eq]
    congr 3; rw [← Finsupp.degree_apply, deg_eq_sum3]; exact mem_deg3_iff.mp d.2
  conv_lhs => rw [homPoly3_val_eq_sum p]
  conv_rhs => rw [homPoly3_val_eq_sum p]
  simp only [map_sum, map_smul, hmon, Finset.smul_sum]; exact Finset.sum_congr rfl fun d _ => smul_comm _ _ _
def antipodalPoly3 (k : ℕ) : (Fin 2 → HomPoly3 k) →ₗ[ℂ] (Fin 2 → HomPoly3 k) where
  toFun ψ a := ⟨antipodalAlgHom3 (ψ a).1, by rw [antipodalAlgHom3_on_homPoly3]; exact Submodule.smul_mem _ _ (ψ a).2⟩
  map_add' _ _ := by ext; simp [map_add]
  map_smul' _ _ := by ext; simp [map_smul]
theorem antipodalPoly3_eq_smul (k : ℕ) : antipodalPoly3 k = ((-1 : ℂ) ^ k) • LinearMap.id := LinearMap.ext fun ψ => funext fun a => Subtype.ext (antipodalAlgHom3_on_homPoly3 k (ψ a))
def pinMinusLift (s : Bool) (k : ℕ) : (Fin 2 → HomPoly3 k) →ₗ[ℂ] (Fin 2 → HomPoly3 k) := (if s then (1 : ℂ) else -1) • antipodalPoly3 k
theorem pinMinusLift_sq (s : Bool) (k : ℕ) : (pinMinusLift s k).comp (pinMinusLift s k) = LinearMap.id :=
  LinearMap.ext fun ψ => funext fun a => by
    simp only [pinMinusLift, antipodalPoly3_eq_smul, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, smul_smul]
    rw [show ((if s then (1 : ℂ) else -1) * (-1 : ℂ) ^ k) * ((if s then (1 : ℂ) else -1) * (-1 : ℂ) ^ k) = 1 by cases s <;> simp [← mul_pow], one_smul]
theorem pinMinusLift_comm_kramersPoly3 (s : Bool) (k : ℕ) (ψ : Fin 2 → HomPoly3 k) : pinMinusLift s k (kramersPoly3 k ψ) = kramersPoly3 k (pinMinusLift s k ψ) := by
  funext a; simp only [pinMinusLift, antipodalPoly3_eq_smul, LinearMap.smul_apply, LinearMap.id_apply, kramersPoly3, Pi.smul_apply, conjPoly3_smul, Finset.smul_sum, smul_smul]
  refine Finset.sum_congr rfl fun b _ => ?_; rw [show star ((if s then (1 : ℂ) else -1) * (-1 : ℂ) ^ k) = (if s then (1 : ℂ) else -1) * (-1 : ℂ) ^ k by cases s <;> simp]; congr 1; ring

/-- Surviving `+(k + 1)` and `-(k + 1)` Dirac eigenspaces on `ℝℙ² = S² / ℤ₂` under `P̃_±`. -/
def posSurviving (s : Bool) (k : ℕ) : Submodule ℂ (Fin 2 → HomPoly3 k) := LinearMap.ker (dirac3D k) ⊓ LinearMap.ker (pinMinusLift s k - LinearMap.id)
def negSurviving (s : Bool) (k : ℕ) : Submodule ℂ (Fin 2 → HomPoly3 (k + 1)) := (LinearMap.ker (dirac3D k)).map (gammaRadial3 k) ⊓ LinearMap.ker (pinMinusLift s (k + 1) - LinearMap.id)
private lemma ker_pinMinusLift_sub_id (s : Bool) (m : ℕ) : LinearMap.ker (pinMinusLift s m - LinearMap.id) = if s = decide (Even m) then ⊤ else ⊥ := by
  have hc : pinMinusLift s m - LinearMap.id = (((if s then (1 : ℂ) else -1) * (-1 : ℂ) ^ m - 1)) • LinearMap.id :=
    LinearMap.ext fun ψ => funext fun a => by cases s <;> simp [pinMinusLift, antipodalPoly3_eq_smul, sub_smul, smul_smul]
  rw [hc]; rcases Nat.even_or_odd m with he | ho
  · cases s <;> simp [he, he.neg_one_pow, LinearMap.ker_smul _ _ (by norm_num : (-1 - 1 : ℂ) ≠ 0)]
  · have hnot : ¬ Even m := Nat.not_even_iff_odd.mpr ho
    cases s <;> simp [hnot, ho.neg_one_pow, LinearMap.ker_smul _ _ (by norm_num : (-1 - 1 : ℂ) ≠ 0)]
theorem finrank_posSurviving (s : Bool) (k : ℕ) : Module.finrank ℂ (posSurviving s k) = if s = decide (Even k) then 2 * (k + 1) else 0 := by
  rw [posSurviving, ker_pinMinusLift_sub_id]; by_cases h : s = decide (Even k)
  · rw [if_pos h, if_pos h, inf_top_eq, finrank_ker_dirac3D]
  · rw [if_neg h, if_neg h, inf_bot_eq, finrank_bot]
theorem finrank_negSurviving (s : Bool) (k : ℕ) : Module.finrank ℂ (negSurviving s k) = if s = decide (Even (k + 1)) then 2 * (k + 1) else 0 := by
  have hmap : Module.finrank ℂ ((LinearMap.ker (dirac3D k)).map (gammaRadial3 k)) = 2 * (k + 1) := by
    rw [← finrank_ker_dirac3D k, show (LinearMap.ker (dirac3D k)).map (gammaRadial3 k) = LinearMap.range ((gammaRadial3 k).comp (LinearMap.ker (dirac3D k)).subtype) by rw [LinearMap.range_comp, Submodule.range_subtype]]
    exact LinearEquiv.finrank_eq (LinearEquiv.ofInjective ((gammaRadial3 k).comp (LinearMap.ker (dirac3D k)).subtype) ((gammaRadial3_injective k).comp (LinearMap.ker (dirac3D k)).injective_subtype)).symm
  rw [negSurviving, ker_pinMinusLift_sub_id]; by_cases h : s = decide (Even (k + 1))
  · rw [if_pos h, if_pos h, inf_top_eq, hmap]
  · rw [if_neg h, if_neg h, inf_bot_eq, finrank_bot]
theorem even_finrank_rp2_surviving (s : Bool) (k : ℕ) : Even (Module.finrank ℂ (posSurviving s k)) ∧ Even (Module.finrank ℂ (negSurviving s k)) := by
  have hker_inv : ∀ m (ψ : Fin 2 → HomPoly3 m), ψ ∈ LinearMap.ker (pinMinusLift s m - LinearMap.id) → kramersPoly3 m ψ ∈ LinearMap.ker (pinMinusLift s m - LinearMap.id) := fun m ψ hψ => by
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero] at hψ ⊢; rw [pinMinusLift_comm_kramersPoly3, hψ]
  refine ⟨even_finrank_of_kramersPoly3_invariant k _ fun v hv => ⟨kramersPoly3_mem_ker_dirac3D k hv.1, hker_inv k v hv.2⟩,
          even_finrank_of_kramersPoly3_invariant (k + 1) _ fun v hv => ⟨?_, hker_inv (k + 1) v hv.2⟩⟩
  rcases hv.1 with ⟨ψ, hψ, rfl⟩
  exact ⟨-kramersPoly3 k ψ, Submodule.neg_mem _ (kramersPoly3_mem_ker_dirac3D k hψ), by rw [map_neg, gammaRadial3_anticomm_kramersPoly3, neg_neg]⟩

/-- Exact signed complex and Kramers-halved (`Pin⁻`) spectral asymmetries and Abel `η`-invariants on `ℝℙ²`. -/
def rp2ComplexAsym (s : Bool) (k : ℕ) : ℂ := (Module.finrank ℂ (posSurviving s k) : ℂ) - (Module.finrank ℂ (negSurviving s k) : ℂ)
def rp2PinMinusAsym (s : Bool) (k : ℕ) : ℂ := ((Module.finrank ℂ (posSurviving s k) / 2 : ℕ) : ℂ) - ((Module.finrank ℂ (negSurviving s k) / 2 : ℕ) : ℂ)
theorem rp2PinMinusAsym_eq_half (s : Bool) (k : ℕ) : rp2PinMinusAsym s k = rp2ComplexAsym s k / 2 := by
  obtain ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩ := even_finrank_rp2_surviving s k
  rw [rp2PinMinusAsym, rp2ComplexAsym, hm₁, hm₂, show (m₁ + m₁) / 2 = m₁ by omega, show (m₂ + m₂) / 2 = m₂ by omega]; push_cast; ring
theorem rp2ComplexAsym_eq (s : Bool) (k : ℕ) : rp2ComplexAsym s k = (if s then (1 : ℂ) else -1) * ((-1 : ℂ) ^ k) * (2 * ((k + 1 : ℕ) : ℂ)) := by
  rw [rp2ComplexAsym, finrank_posSurviving, finrank_negSurviving]; rcases Nat.even_or_odd k with he | ho
  · have ho1 : ¬ Even (k + 1) := Nat.not_even_iff_odd.mpr (he.add_odd odd_one); cases s <;> simp [he, ho1, he.neg_one_pow]
  · have hnot : ¬ Even k := Nat.not_even_iff_odd.mpr ho; have he1 : Even (k + 1) := ho.add_odd odd_one; cases s <;> simp [hnot, he1, ho.neg_one_pow]
theorem rp2PinMinusAsym_eq (s : Bool) (k : ℕ) : rp2PinMinusAsym s k = (if s then (1 : ℂ) else -1) * ((-1 : ℂ) ^ k) * ((k + 1 : ℕ) : ℂ) := by rw [rp2PinMinusAsym_eq_half, rp2ComplexAsym_eq]; ring
theorem hasSum_rp2ComplexAsym (s : Bool) {t : ℝ} (ht : |t| < 1) : HasSum (fun k : ℕ => rp2ComplexAsym s k * (t : ℂ) ^ k) ((if s then (2 : ℂ) else -2) / (1 + (t : ℂ)) ^ 2) := by
  have hs := (hasSum_choose_mul_geometric_of_norm_lt_one 1 (show ‖-(t : ℂ)‖ < 1 by simpa [norm_neg, Complex.norm_real] using ht)).mul_left (if s then (2 : ℂ) else -2)
  rwa [show (fun k : ℕ => (if s then (2 : ℂ) else -2) * (↑((k + 1).choose 1) * (-(t : ℂ)) ^ k)) = fun k : ℕ => rp2ComplexAsym s k * (t : ℂ) ^ k from funext fun k => by rw [rp2ComplexAsym_eq, Nat.choose_one_right, neg_pow]; cases s <;> simp <;> ring,
       show (if s then (2 : ℂ) else -2) * (1 / (1 - -(t : ℂ)) ^ (1 + 1)) = (if s then (2 : ℂ) else -2) / (1 + (t : ℂ)) ^ 2 by rw [sub_neg_eq_add]; ring] at hs
theorem hasSum_rp2PinMinusAsym (s : Bool) {t : ℝ} (ht : |t| < 1) : HasSum (fun k : ℕ => rp2PinMinusAsym s k * (t : ℂ) ^ k) ((if s then (1 : ℂ) else -1) / (1 + (t : ℂ)) ^ 2) := by
  have hs := (hasSum_rp2ComplexAsym s ht).mul_right ((2 : ℂ)⁻¹)
  rwa [show (fun k : ℕ => rp2ComplexAsym s k * (t : ℂ) ^ k * (2 : ℂ)⁻¹) = fun k : ℕ => rp2PinMinusAsym s k * (t : ℂ) ^ k from funext fun k => by rw [rp2PinMinusAsym_eq_half]; ring,
       show (if s then (2 : ℂ) else -2) / (1 + (t : ℂ)) ^ 2 * (2 : ℂ)⁻¹ = (if s then (1 : ℂ) else -1) / (1 + (t : ℂ)) ^ 2 by cases s <;> simp <;> ring] at hs
theorem hasSum_rp2PinMinusAsym_eig (s : Bool) {t : ℝ} (ht : |t| < 1) : HasSum (fun k : ℕ => rp2PinMinusAsym s k * (t : ℂ) ^ (k + 1)) ((if s then (1 : ℂ) else -1) * (t : ℂ) / (1 + (t : ℂ)) ^ 2) := by
  have hs := (hasSum_rp2PinMinusAsym s ht).mul_right (t : ℂ)
  rwa [show (fun k : ℕ => rp2PinMinusAsym s k * (t : ℂ) ^ k * (t : ℂ)) = fun k : ℕ => rp2PinMinusAsym s k * (t : ℂ) ^ (k + 1) from funext fun k => by rw [pow_succ, mul_assoc],
       show (if s then (1 : ℂ) else -1) / (1 + (t : ℂ)) ^ 2 * (t : ℂ) = (if s then (1 : ℂ) else -1) * (t : ℂ) / (1 + (t : ℂ)) ^ 2 by ring] at hs
private lemma tendsto_rp2_abel (f : ℕ → ℂ) (c : ℂ) (hsum : ∀ {t : ℝ}, |t| < 1 → HasSum (fun k : ℕ => f k * (t : ℂ) ^ k) (c / (1 + (t : ℂ)) ^ 2)) :
    Tendsto (fun t : ℝ => ∑' k : ℕ, f k * (t : ℂ) ^ k) (nhdsWithin 1 (Set.Iio 1)) (nhds (c / 4)) ∧
    Tendsto (fun t : ℝ => ∑' k : ℕ, f k * (t : ℂ) ^ (k + 1)) (nhdsWithin 1 (Set.Iio 1)) (nhds (c / 4)) := by
  have hioo : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) := by rw [show Set.Ioo (0 : ℝ) 1 = Set.Iio 1 ∩ Set.Ioi 0 by ext x; simp [and_comm]]; exact inter_mem_nhdsWithin (Set.Iio 1) (Ioi_mem_nhds zero_lt_one)
  have hbase : Tendsto (fun t : ℝ => c / (1 + (t : ℂ)) ^ 2) (nhdsWithin 1 (Set.Iio 1)) (nhds (c / 4)) := by
    have hcont : ContinuousAt (fun t : ℝ => c / (1 + (t : ℂ)) ^ 2) 1 := continuousAt_const.div ((continuousAt_const.add Complex.continuous_ofReal.continuousAt).pow 2) (by norm_num)
    simpa [show (1 + (1 : ℂ)) ^ 2 = 4 by norm_num] using hcont.continuousWithinAt.tendsto
  refine ⟨hbase.congr' (by filter_upwards [hioo] with t ⟨ht0, ht1⟩; exact (hsum (abs_lt.mpr ⟨by linarith, ht1⟩)).tsum_eq.symm), ?_⟩
  have hmul : Tendsto (fun t : ℝ => (c / (1 + (t : ℂ)) ^ 2) * (t : ℂ)) (nhdsWithin 1 (Set.Iio 1)) (nhds (c / 4)) := by simpa using hbase.mul (Complex.continuous_ofReal.continuousAt.continuousWithinAt.tendsto)
  exact hmul.congr' (by filter_upwards [hioo] with t ⟨ht0, ht1⟩; have hs := (hsum (abs_lt.mpr ⟨by linarith, ht1⟩)).mul_right (t : ℂ); rw [show (fun k : ℕ => f k * (t : ℂ) ^ k * (t : ℂ)) = fun k : ℕ => f k * (t : ℂ) ^ (k + 1) from funext fun k => by rw [pow_succ, mul_assoc]] at hs; exact hs.tsum_eq.symm)
theorem rp2_complex_eta_abel_limit (s : Bool) :
    Tendsto (fun t : ℝ => ∑' k : ℕ, rp2ComplexAsym s k * (t : ℂ) ^ k) (nhdsWithin 1 (Set.Iio 1)) (nhds (if s then (1 / 2 : ℂ) else -(1 / 2 : ℂ))) ∧
    Tendsto (fun t : ℝ => ∑' k : ℕ, rp2ComplexAsym s k * (t : ℂ) ^ (k + 1)) (nhdsWithin 1 (Set.Iio 1)) (nhds (if s then (1 / 2 : ℂ) else -(1 / 2 : ℂ))) := by
  simpa [show (if s then (2 : ℂ) else -2) / 4 = (if s then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) by cases s <;> norm_num] using tendsto_rp2_abel (rp2ComplexAsym s) (if s then (2 : ℂ) else -2) (fun ht => hasSum_rp2ComplexAsym s ht)
theorem rp2_pinMinus_eta_abel_limit (s : Bool) :
    Tendsto (fun t : ℝ => ∑' k : ℕ, rp2PinMinusAsym s k * (t : ℂ) ^ k) (nhdsWithin 1 (Set.Iio 1)) (nhds (if s then (1 / 4 : ℂ) else -(1 / 4 : ℂ))) ∧
    Tendsto (fun t : ℝ => ∑' k : ℕ, rp2PinMinusAsym s k * (t : ℂ) ^ (k + 1)) (nhdsWithin 1 (Set.Iio 1)) (nhds (if s then (1 / 4 : ℂ) else -(1 / 4 : ℂ))) := by
  simpa [show (if s then (1 : ℂ) else -1) / 4 = (if s then (1 / 4 : ℂ) else -(1 / 4 : ℂ)) by cases s <;> norm_num] using tendsto_rp2_abel (rp2PinMinusAsym s) (if s then (1 : ℂ) else -1) (fun ht => hasSum_rp2PinMinusAsym s ht)

/-! ## Part 4: Dai–Freed / Fidkowski–Kitaev `ℤ₈` Phase Periodicity, Smith Cascade & Master Theorem -/

/-- Kramers-halved `Pin⁻` `η`-invariant on `ℝℙ²` (`P̃_+`), defined directly from the Abel limit `t → 1⁻`. -/
def etaPinMinusRP2 : ℝ := (limUnder (nhdsWithin (1 : ℝ) (Set.Iio 1)) (fun t : ℝ => ∑' k : ℕ, rp2PinMinusAsym true k * (t : ℂ) ^ (k + 1))).re
theorem etaPinMinusRP2_eq : etaPinMinusRP2 = 1 / 4 := by
  have : (nhdsWithin (1 : ℝ) (Set.Iio (1 : ℝ))).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (show (1 : ℝ) ∈ closure (Set.Iio (1 : ℝ)) by rw [closure_Iio]; exact le_refl (1 : ℝ))
  have hlim : limUnder (nhdsWithin (1 : ℝ) (Set.Iio 1)) (fun t : ℝ => ∑' k : ℕ, rp2PinMinusAsym true k * (t : ℂ) ^ (k + 1)) = (1 / 4 : ℂ) := by simpa using (rp2_pinMinus_eta_abel_limit true).2.limUnder_eq
  rw [etaPinMinusRP2, hlim]; norm_num
theorem tendsto_etaPinMinusRP2 : Tendsto (fun t : ℝ => ∑' k : ℕ, rp2PinMinusAsym true k * (t : ℂ) ^ (k + 1)) (nhdsWithin 1 (Set.Iio 1)) (nhds (etaPinMinusRP2 : ℂ)) := by
  rw [etaPinMinusRP2_eq]; simpa using (rp2_pinMinus_eta_abel_limit true).2
/-- Dai–Freed / Fidkowski–Kitaev partition-function phase `exp(2πi N (η_{Pin⁻} / 2))` of `N` Majorana fermions on `ℝℙ²`. -/
def rp2PinMinusDaiFreedPhase (N : ℤ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((N : ℂ) * (etaPinMinusRP2 / 2 : ℂ)))
/-- Exact `ℤ₈` phase triviality criterion (`rp2PinMinusDaiFreedPhase N = 1 ↔ 8 ∣ N`) from `etaPinMinusRP2 = 1/4`. -/
theorem rp2_pinMinus_z8_anomaly_iff (N : ℤ) : rp2PinMinusDaiFreedPhase N = 1 ↔ (8 : ℤ) ∣ N := by
  rw [rp2PinMinusDaiFreedPhase, etaPinMinusRP2_eq, Complex.exp_eq_one_iff]
  have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
  constructor
  · rintro ⟨k, hk⟩; have hq : (N : ℂ) * ((1 / 4 : ℂ) / 2) = (k : ℂ) := mul_right_cancel₀ h2piI (by push_cast at hk; linear_combination hk)
    exact ⟨k, Int.cast_injective (show (N : ℂ) = ((8 * k : ℤ) : ℂ) by push_cast; linear_combination 8 * hq)⟩
  · rintro ⟨k, rfl⟩; exact ⟨k, by push_cast; ring⟩
theorem rp2_pinMinus_z8_anomaly_nat_iff (N : ℕ) : Complex.exp (2 * Real.pi * Complex.I * ((N : ℂ) * (etaPinMinusRP2 / 2 : ℂ))) = 1 ↔ 8 ∣ N := by
  have h := rp2_pinMinus_z8_anomaly_iff (N : ℤ); rw [show ((8 : ℤ) ∣ (N : ℤ)) ↔ 8 ∣ N from Int.ofNat_dvd] at h; simpa [rp2PinMinusDaiFreedPhase] using h
theorem rp2_pinMinus_order_8_lower_bound : (∀ N : ℤ, 1 ≤ N → N < 8 → rp2PinMinusDaiFreedPhase N ≠ 1) ∧ rp2PinMinusDaiFreedPhase 8 = 1 :=
  ⟨fun N h1 h8 h => by obtain ⟨k, hk⟩ := (rp2_pinMinus_z8_anomaly_iff N).mp h; omega, (rp2_pinMinus_z8_anomaly_iff 8).mpr (dvd_refl 8)⟩
/-- Smith-cascade relation linking `Pin⁻` `ℝℙ²` (`η = 1/4`, `ℤ₈`) to `Pin⁺` `ℝℙ⁴` (`η = 1/8`, `ℤ₁₆`). -/
theorem smith_cascade_rp2_rp4_eta : (etaPinMinusRP2 : ℂ) = 2 * RP4PinPlusDiracEta.etaPinPlusRP4 := by rw [etaPinMinusRP2_eq, RP4PinPlusDiracEta.etaPinPlusRP4_eq]; norm_num
theorem smith_cascade_rp2_rp4_phase (N : ℤ) : rp2PinMinusDaiFreedPhase N = RP4PinPlusDiracEta.rp4PinPlusDaiFreedPhase (2 * N) := by rw [rp2PinMinusDaiFreedPhase, RP4PinPlusDiracEta.rp4PinPlusDaiFreedPhase, smith_cascade_rp2_rp4_eta]; push_cast; ring_nf

/-- Master theorem bundling `Cl(3)`, `Pin⁻(3)`, quaternionic Kramers doubling, `S²` harmonic spinor
multiplicities, `ℝℙ²` Abel `η`-invariants `±1/2` (complex) and `±1/4` (`Pin⁻`), `etaPinMinusRP2 = 1/4`,
exact order-8 Dai–Freed phase periodicity, and the Smith-cascade relation to `ℝℙ⁴` (bordism invariance
of the phase on `Ω₂^{Pin⁻}` is from the literature). -/
theorem rp2_pin_minus_dirac_eta_z8_master :
    (∀ μ ν : Fin 3, pauli3D μ * pauli3D ν + pauli3D ν * pauli3D μ = (if μ = ν then (2 : ℂ) else 0) • 1) ∧
    (kramersMat2 * kramersMat2 = -1 ∧ ∀ μ : Fin 3, kramersMat2 * (pauli3D μ).map (starRingEnd ℂ) = -(pauli3D μ * kramersMat2)) ∧
    (∀ k : ℕ, Module.finrank ℂ (LinearMap.ker (dirac3D k)) = 2 * (k + 1) ∧ Even (Module.finrank ℂ (LinearMap.ker (dirac3D k)))) ∧
    (∀ s : Bool, Tendsto (fun t : ℝ => ∑' k : ℕ, rp2ComplexAsym s k * (t : ℂ) ^ (k + 1)) (nhdsWithin 1 (Set.Iio 1)) (nhds (if s then (1 / 2 : ℂ) else -(1 / 2 : ℂ))) ∧
      Tendsto (fun t : ℝ => ∑' k : ℕ, rp2PinMinusAsym s k * (t : ℂ) ^ (k + 1)) (nhdsWithin 1 (Set.Iio 1)) (nhds (if s then (1 / 4 : ℂ) else -(1 / 4 : ℂ)))) ∧
    (etaPinMinusRP2 = 1 / 4 ∧ (∀ N : ℤ, rp2PinMinusDaiFreedPhase N = 1 ↔ (8 : ℤ) ∣ N) ∧ (∀ N : ℕ, Complex.exp (2 * Real.pi * Complex.I * ((N : ℂ) * (etaPinMinusRP2 / 2 : ℂ))) = 1 ↔ 8 ∣ N) ∧
      (∀ N : ℤ, 1 ≤ N → N < 8 → rp2PinMinusDaiFreedPhase N ≠ 1) ∧ rp2PinMinusDaiFreedPhase 8 = 1 ∧ (etaPinMinusRP2 : ℂ) = 2 * RP4PinPlusDiracEta.etaPinPlusRP4) :=
  ⟨pauli3D_anticomm, ⟨kramersMat2_sq, kramersMat2_anticomm_conj_pauli3D⟩, fun k => ⟨finrank_ker_dirac3D k, (kramers_pairs_ker_dirac3D k).1⟩,
   fun s => ⟨(rp2_complex_eta_abel_limit s).2, (rp2_pinMinus_eta_abel_limit s).2⟩,
   ⟨etaPinMinusRP2_eq, rp2_pinMinus_z8_anomaly_iff, rp2_pinMinus_z8_anomaly_nat_iff, rp2_pinMinus_order_8_lower_bound.1, rp2_pinMinus_order_8_lower_bound.2, smith_cascade_rp2_rp4_eta⟩⟩

/-! ### Sanity Checks -/
example : Module.finrank ℂ (LinearMap.ker (dirac3D 0)) = 2 ∧ Module.finrank ℂ (LinearMap.ker (dirac3D 1)) = 4 ∧
    Module.finrank ℂ (LinearMap.ker (dirac3D 2)) = 6 ∧ rp2PinMinusAsym true 0 = 1 ∧ rp2PinMinusAsym true 1 = -2 ∧
    rp2PinMinusAsym true 2 = 3 ∧ rp2PinMinusDaiFreedPhase 4 = -1 ∧ rp2PinMinusDaiFreedPhase 8 = 1 := by
  refine ⟨by rw [finrank_ker_dirac3D], by rw [finrank_ker_dirac3D], by rw [finrank_ker_dirac3D],
    by rw [rp2PinMinusAsym_eq]; norm_num, by rw [rp2PinMinusAsym_eq]; norm_num, by rw [rp2PinMinusAsym_eq]; norm_num,
    by rw [rp2PinMinusDaiFreedPhase, etaPinMinusRP2_eq, show (2 : ℂ) * Real.pi * Complex.I * ((4 : ℤ) * ((1 / 4 : ℝ) / 2 : ℂ)) = Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I],
    rp2_pinMinus_order_8_lower_bound.2⟩

end EverythingIsALie.Topology.RP2PinMinusDiracEta
