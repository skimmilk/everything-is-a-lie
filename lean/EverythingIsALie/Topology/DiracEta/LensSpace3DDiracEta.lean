/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Data.Matrix.Basic

/-!
# First-Principles 3D Lens Space `L(m; 1) = S³ / ℤ_m` Dirac Spectrum and `η`-Invariant

1. Explicit `4×4` Euclidean `Cl(4)` matrices `γ_μ`, algebraic Dirac operator on degree-`k`
   homogeneous polynomials in `ℝ⁴ = ℂ²`, surjectivity of `D_k^±` via the 4D Laplacian, exact
   harmonic spinor multiplicities `dim_ℂ(ker D_k^±) = (k + 1)(k + 2)`, and `U(1) ⊂ Spin(4)`
   equivariant trace difference `(k + 1) χ_{(k+1)/2}(e^{iθ}) - (k + 2) χ_{k/2}(e^{iθ})`.
2. Uniform rational Abel generating function `-2(1 + t)(1 - cos θ) / (1 - 2 t cos θ + t^2)^2`
   for all `θ : ℝ`, `|t| < 1`, and Abel limit `-1 / (2 sin²(θ / 2))` as `t → 1⁻` (`sin(θ/2) ≠ 0`).
3. Root-of-unity cosecant sum `∑_{r=1}^{m-1} 1 / sin²(π r / m) = (m² - 1) / 3` (`m ≥ 2`), giving
   the Donnelly/Bär theorem `η_Abel(L(m; 1)) = -(m² - 1) / (6m)`.
4. `ℝℙ³ = L(2; 1)` (`η = ±1/4` for the two Spin structures, reduced `η/2 = ±1/8`) and concrete
   small-`m` lens-space evaluations (`m = 3, 4, 5, 6`).
-/

noncomputable section
namespace EverythingIsALie.Topology.LensSpace3DDiracEta
open Complex Real Filter _root_.Topology Matrix MvPolynomial BigOperators

/-! ## Part 1: Euclidean `Cl(4)`, Algebraic Dirac Operator, and `S³` Harmonic Spinors -/

def sigmaBlock : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1] | 1 => !![0, I; I, 0] | 2 => !![0, 1; -1, 0] | 3 => !![I, 0; 0, -I]
def sigmaBarBlock : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![1, 0; 0, 1] | 1 => !![0, -I; -I, 0] | 2 => !![0, -1; 1, 0] | 3 => !![-I, 0; 0, I]
private lemma sigma_anticomm (μ ν : Fin 4) :
    sigmaBlock μ * sigmaBarBlock ν + sigmaBlock ν * sigmaBarBlock μ = (if μ = ν then (2 : ℂ) else 0) • 1 ∧
    sigmaBarBlock μ * sigmaBlock ν + sigmaBarBlock ν * sigmaBlock μ = (if μ = ν then (2 : ℂ) else 0) • 1 := by
  constructor <;> (fin_cases μ <;> fin_cases ν <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [sigmaBlock, sigmaBarBlock] <;> ring_nf)

/-- Explicit `4×4` Euclidean `Cl(4)` Clifford matrices `γ_μ = [[0, σ_μ], [σ̄_μ, 0]]`. -/
def cliffordGamma (μ : Fin 4) : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.reindexAlgEquiv ℂ ℂ (finSumFinEquiv (m := 2) (n := 2)) (Matrix.fromBlocks 0 (sigmaBlock μ) (sigmaBarBlock μ) 0)

/-- Exact Euclidean `Cl(4)` anticommutation relation `γ_μ γ_ν + γ_ν γ_μ = 2 δ_{μν} I₄`. -/
theorem cliffordGamma_anticomm (μ ν : Fin 4) :
    cliffordGamma μ * cliffordGamma ν + cliffordGamma ν * cliffordGamma μ = (if μ = ν then (2 : ℂ) else 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
  unfold cliffordGamma; rw [← map_mul, ← map_mul, ← map_add, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add]
  simp only [Matrix.zero_mul, Matrix.mul_zero, zero_add, add_zero, (sigma_anticomm μ ν).1, (sigma_anticomm μ ν).2]
  conv_lhs => arg 2; rw [show (0 : Matrix (Fin 2) (Fin 2) ℂ) = (if μ = ν then (2 : ℂ) else 0) • 0 by simp]
  rw [← Matrix.fromBlocks_smul, Matrix.fromBlocks_one, map_smul, map_one]

/-- Degree-`k` homogeneous polynomials in complex coordinates `(z₁, z₂, z̄₁, z̄₂)` on `ℝ⁴ = ℂ²`. -/
abbrev HomPoly4 (k : ℕ) := MvPolynomial.homogeneousSubmodule (Fin 4) ℂ k
def deg4 (k : ℕ) : Finset (Fin 4 → ℕ) := (Fintype.piFinset fun _ : Fin 4 => Finset.range (k + 1)).filter fun d => d 0 + d 1 + d 2 + d 3 = k
private abbrev toM (d : Fin 4 → ℕ) : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm d
private lemma mem_deg4_iff {k : ℕ} {d : Fin 4 → ℕ} : d ∈ deg4 k ↔ d 0 + d 1 + d 2 + d 3 = k := by
  simp only [deg4, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]; intro h i; fin_cases i <;> dsimp <;> omega
private lemma deg_eq_sum4 (d : Fin 4 →₀ ℕ) : d.degree = d 0 + d 1 + d 2 + d 3 := by
  rw [Finsupp.degree_apply, ← Fin.sum_univ_four]; exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
private lemma weight1_eq_deg (d : Fin 4 →₀ ℕ) : Finsupp.weight (1 : Fin 4 → ℕ) d = d.degree := DFunLike.congr_fun Finsupp.degree_eq_weight_one.symm d
private def homMonom {k : ℕ} (d : { d // d ∈ deg4 k }) : HomPoly4 k :=
  ⟨MvPolynomial.monomial (toM d.1) 1, MvPolynomial.isHomogeneous_monomial 1 (by rw [deg_eq_sum4]; exact mem_deg4_iff.mp d.2)⟩

private lemma coeff_sum_homMonom {k : ℕ} (f : { d // d ∈ deg4 k } → ℂ) (m : Fin 4 →₀ ℕ) :
    MvPolynomial.coeff m (∑ d : { d // d ∈ deg4 k }, f d • homMonom d).1 = if hm : (fun i => m i) ∈ deg4 k then f ⟨fun i => m i, hm⟩ else 0 := by
  simp only [homMonom, AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, MvPolynomial.coeff_monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  split_ifs with hm
  · exact (Finset.sum_eq_single ⟨fun i => m i, hm⟩ (fun b _ hbm => by simp [show toM b.1 ≠ m from fun h => hbm (Subtype.ext (by ext i; exact congrArg (fun f => f i) h))]) (fun h => (h (Finset.mem_univ _)).elim)).trans (by simp [show toM (fun i => m i) = m by ext i; rfl])
  · exact Finset.sum_eq_zero fun b _ => by simp [show toM b.1 ≠ m from fun h => hm (by rw [show (fun i => m i) = b.1 by ext i; exact (congrArg (fun f => f i) h).symm]; exact b.2)]
/-- Coordinate isomorphism `HomPoly4 k ≃ₗ[ℂ] ({ d // d ∈ deg4 k } → ℂ)` and monomial basis. -/
def homPoly4Equiv (k : ℕ) : HomPoly4 k ≃ₗ[ℂ] ({ d // d ∈ deg4 k } → ℂ) where
  toFun p d := MvPolynomial.coeff (toM d.1) p.1
  invFun f := ∑ d : { d // d ∈ deg4 k }, f d • homMonom d
  map_add' _ _ := funext fun _ => MvPolynomial.coeff_add _ _ _
  map_smul' _ _ := funext fun _ => MvPolynomial.coeff_smul _ _ _
  left_inv p := Subtype.ext <| MvPolynomial.ext _ _ fun m => by
    dsimp only; rw [coeff_sum_homMonom]; split_ifs with hm
    · rw [show toM (fun i => m i) = m by ext i; rfl]
    · symm; by_contra hc; exact hm (mem_deg4_iff.mpr (by rw [← deg_eq_sum4, ← weight1_eq_deg]; exact ((MvPolynomial.mem_homogeneousSubmodule k p.1).mp p.2) hc))
  right_inv f := funext fun d => by dsimp only; rw [coeff_sum_homMonom]; change (if hm : d.1 ∈ deg4 k then f ⟨d.1, hm⟩ else 0) = f d; rw [dif_pos d.2]
def homPoly4Basis (k : ℕ) : Module.Basis { d // d ∈ deg4 k } ℂ (HomPoly4 k) := (Pi.basisFun ℂ { d // d ∈ deg4 k }).map (homPoly4Equiv k).symm
private lemma homPoly4Basis_apply {k : ℕ} (d : { d // d ∈ deg4 k }) : homPoly4Basis k d = homMonom d := by simp [homPoly4Basis, homPoly4Equiv, Pi.single_apply]
instance (k : ℕ) : Module.Finite ℂ (HomPoly4 k) := Module.Finite.of_basis (homPoly4Basis k)

private lemma sum_deg4_by_p {α : Type*} [AddCommMonoid α] (k : ℕ) (f : ℕ → α) :
    ∑ d ∈ deg4 k, f (d 0 + d 1) = ∑ p ∈ Finset.range (k + 1), ((p + 1) * (k - p + 1)) • f p := by
  have hpart : deg4 k = (Finset.range (k + 1)).biUnion fun p => ((Finset.range (p + 1) ×ˢ Finset.range (k - p + 1)).image fun ac => ![ac.1, p - ac.1, ac.2, k - p - ac.2]) := by
    ext d; simp only [mem_deg4_iff, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image, Finset.mem_product]
    exact ⟨fun hd => ⟨d 0 + d 1, by omega, (d 0, d 2), ⟨by omega, by omega⟩, by ext i; fin_cases i <;> simp; omega⟩, fun ⟨p, hp, ⟨a, c⟩, ⟨ha, hc⟩, h⟩ => by subst h; simp; omega⟩
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range (k + 1)) : Set ℕ) fun p => (Finset.range (p + 1) ×ˢ Finset.range (k - p + 1)).image fun ac => ![ac.1, p - ac.1, ac.2, k - p - ac.2] := by
    intro p₁ _ p₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro d h1 h2
    rcases Finset.mem_image.mp h1 with ⟨⟨a₁, c₁⟩, hm1, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨⟨a₂, c₂⟩, hm2, hEq⟩
    have := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hm1).1); have := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hm2).1)
    have e0 := congrFun hEq 0; have e1 := congrFun hEq 1; simp at e0 e1; omega
  rw [hpart, Finset.sum_biUnion hdisj]; refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_image (fun x _ y _ hxy => Prod.ext (by simpa using congrFun hxy 0) (by simpa using congrFun hxy 2)),
    Finset.sum_congr rfl (show ∀ ac ∈ Finset.range (p + 1) ×ˢ Finset.range (k - p + 1), f ((![ac.1, p - ac.1, ac.2, k - p - ac.2] : Fin 4 → ℕ) 0 + (![ac.1, p - ac.1, ac.2, k - p - ac.2] : Fin 4 → ℕ) 1) = f p from fun ac hac => by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hac).1); simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; congr 1; omega),
    Finset.sum_const, Finset.card_product, Finset.card_range, Finset.card_range]

/-- Exact complex dimension of degree-`k` homogeneous polynomials in 4 variables: `C(k + 3, 3)`. -/
theorem finrank_homPoly4 (k : ℕ) : Module.finrank ℂ (HomPoly4 k) = Nat.choose (k + 3) 3 := by
  rw [Module.finrank_eq_card_basis (homPoly4Basis k), Fintype.card_coe, show (deg4 k).card = ∑ p ∈ Finset.range (k + 1), (p + 1) * (k - p + 1) by simpa using sum_deg4_by_p k (fun _ => (1 : ℕ))]
  have htri : ∀ n : ℕ, ∑ p ∈ Finset.range (n + 1), (p + 1) = Nat.choose (n + 2) 2 := fun n => by
    induction n with | zero => decide | succ n ih => rw [Finset.sum_range_succ, ih, show n + 1 + 2 = (n + 2) + 1 by omega, Nat.choose_succ_succ (n + 2) 1, Nat.choose_one_right]; ring
  induction k with | zero => decide | succ k ih =>
    rw [Finset.sum_range_succ, show k + 1 - (k + 1) + 1 = 1 by omega, mul_one,
      show ∑ p ∈ Finset.range (k + 1), (p + 1) * (k + 1 - p + 1) = ∑ p ∈ Finset.range (k + 1), (p + 1) * (k - p + 1) + ∑ p ∈ Finset.range (k + 1), (p + 1) by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p hp => by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp); rw [show k + 1 - p + 1 = (k - p + 1) + 1 by omega]; ring,
      ih, htri k, show k + 1 + 3 = (k + 3) + 1 by omega, Nat.choose_succ_succ (k + 3) 2, Nat.choose_succ_succ (k + 2) 1, Nat.choose_one_right]; ring

private lemma pderiv_mem_homPoly4 {k : ℕ} (i : Fin 4) {p : MvPolynomial (Fin 4) ℂ} (hp : p ∈ HomPoly4 (k + 1)) : MvPolynomial.pderiv i p ∈ HomPoly4 k := by
  rw [MvPolynomial.mem_homogeneousSubmodule] at hp ⊢; intro m hm; rw [MvPolynomial.coeff_pderiv] at hm
  have hdeg : (m + Finsupp.single i 1).degree = k + 1 := by rw [← weight1_eq_deg]; exact hp (left_ne_zero_of_mul hm)
  rw [weight1_eq_deg, deg_eq_sum4]; rw [deg_eq_sum4] at hdeg; fin_cases i <;> simp at hdeg <;> omega

/-- Partial derivatives `∂_i`, real coordinate derivatives `∂_{x_μ}`, 4D Dirac operator `dirac4D`,
and chiral Weyl-Dirac operators `diracPlus` / `diracMinus`. -/
def pderivHom (i : Fin 4) (k : ℕ) : HomPoly4 (k + 1) →ₗ[ℂ] HomPoly4 k where
  toFun p := ⟨MvPolynomial.pderiv i p.1, pderiv_mem_homPoly4 i p.2⟩
  map_add' p q := Subtype.ext (map_add (MvPolynomial.pderiv i) p.1 q.1)
  map_smul' c p := Subtype.ext ((MvPolynomial.pderiv i).toLinearMap.map_smul c p.1)
def dCoordHom (k : ℕ) : Fin 4 → (HomPoly4 (k + 1) →ₗ[ℂ] HomPoly4 k)
  | 0 => pderivHom 0 k + pderivHom 2 k | 1 => I • (pderivHom 1 k - pderivHom 3 k)
  | 2 => pderivHom 1 k + pderivHom 3 k | 3 => I • (pderivHom 0 k - pderivHom 2 k)
def dirac4D (k : ℕ) : (Fin 4 → HomPoly4 (k + 1)) →ₗ[ℂ] (Fin 4 → HomPoly4 k) where
  toFun ψ a := ∑ μ : Fin 4, ∑ b : Fin 4, cliffordGamma μ a b • dCoordHom k μ (ψ b)
  map_add' _ _ := by ext; simp [smul_add, Finset.sum_add_distrib]
  map_smul' c _ := by ext; simp [smul_comm c, Finset.smul_sum]
def diracPlus : (k : ℕ) → (HomPoly4 k × HomPoly4 k) →ₗ[ℂ] (HomPoly4 (k - 1) × HomPoly4 (k - 1))
  | 0 => 0
  | k + 1 => { toFun := fun q => ((2 : ℂ) • pderivHom 0 k q.1 - (2 : ℂ) • pderivHom 3 k q.2, (2 : ℂ) • pderivHom 1 k q.1 + (2 : ℂ) • pderivHom 2 k q.2), map_add' := fun _ _ => by ext <;> simp <;> abel, map_smul' := fun c _ => by ext <;> simp [smul_add, smul_sub, smul_comm c] }
def diracMinus : (k : ℕ) → (HomPoly4 k × HomPoly4 k) →ₗ[ℂ] (HomPoly4 (k - 1) × HomPoly4 (k - 1))
  | 0 => 0
  | k + 1 => { toFun := fun p => ((2 : ℂ) • pderivHom 2 k p.1 + (2 : ℂ) • pderivHom 3 k p.2, -(2 : ℂ) • pderivHom 1 k p.1 + (2 : ℂ) • pderivHom 0 k p.2), map_add' := fun _ _ => by ext <;> simp <;> abel, map_smul' := fun c _ => by ext <;> simp [smul_add, smul_comm c] }

private lemma finSumFinEquiv_symm_vals :
    (finSumFinEquiv (m := 2) (n := 2)).symm 0 = Sum.inl 0 ∧ (finSumFinEquiv (m := 2) (n := 2)).symm 1 = Sum.inl 1 ∧
    (finSumFinEquiv (m := 2) (n := 2)).symm 2 = Sum.inr 0 ∧ (finSumFinEquiv (m := 2) (n := 2)).symm 3 = Sum.inr 1 :=
  ⟨Equiv.symm_apply_eq _ |>.mpr rfl, Equiv.symm_apply_eq _ |>.mpr rfl, Equiv.symm_apply_eq _ |>.mpr rfl, Equiv.symm_apply_eq _ |>.mpr rfl⟩

/-- Exact chiral block decomposition of the 4-component Clifford Dirac operator `dirac4D`. -/
theorem dirac4D_eq_chiral_blocks (k : ℕ) (ψ : Fin 4 → HomPoly4 (k + 1)) :
    (dirac4D k ψ 0, dirac4D k ψ 1) = diracMinus (k + 1) (ψ 2, ψ 3) ∧ (dirac4D k ψ 2, dirac4D k ψ 3) = diracPlus (k + 1) (ψ 0, ψ 1) := by
  have hcomp : ∀ a : Fin 4, dirac4D k ψ a = match a with
      | 0 => (diracMinus (k + 1) (ψ 2, ψ 3)).1 | 1 => (diracMinus (k + 1) (ψ 2, ψ 3)).2
      | 2 => (diracPlus (k + 1) (ψ 0, ψ 1)).1  | 3 => (diracPlus (k + 1) (ψ 0, ψ 1)).2 := fun a => by
    fin_cases a <;> simp [dirac4D, diracPlus, diracMinus, dCoordHom, cliffordGamma, sigmaBlock, sigmaBarBlock,
      Fin.sum_univ_four, Matrix.coe_reindexAlgEquiv, Matrix.reindex_apply, Matrix.submatrix_apply, finSumFinEquiv_symm_vals, Matrix.fromBlocks, smul_add, smul_sub, smul_smul] <;> module
  exact ⟨Prod.ext (hcomp 0) (hcomp 1), Prod.ext (hcomp 2) (hcomp 3)⟩

/-- Complex 4D Laplacian `L = ∂_{z₁} ∂_{z̄₁} + ∂_{z₂} ∂_{z̄₂} = (1/4) Δ_{ℝ⁴}` and surjectivity. -/
def laplacian4D (k : ℕ) : HomPoly4 (k + 2) →ₗ[ℂ] HomPoly4 k := (pderivHom 0 k).comp (pderivHom 2 (k + 1)) + (pderivHom 1 k).comp (pderivHom 3 (k + 1))
private lemma pderivHom_comm (i j : Fin 4) (k : ℕ) (p : HomPoly4 (k + 2)) : pderivHom i k (pderivHom j (k + 1) p) = pderivHom j k (pderivHom i (k + 1) p) :=
  Subtype.ext <| MvPolynomial.ext _ _ fun m => by
    simp only [pderivHom, LinearMap.coe_mk, AddHom.coe_mk, MvPolynomial.coeff_pderiv]
    by_cases hij : i = j
    · subst hij; rfl
    · simp [hij, Ne.symm hij, add_assoc, add_comm (Finsupp.single i 1)]; ring
private lemma dirac_sq_eq_laplacian (k : ℕ) (p : HomPoly4 (k + 2) × HomPoly4 (k + 2)) :
    diracPlus (k + 1) (diracMinus (k + 2) p) = ((4 : ℂ) • laplacian4D k p.1, (4 : ℂ) • laplacian4D k p.2) ∧
    diracMinus (k + 1) (diracPlus (k + 2) p) = ((4 : ℂ) • laplacian4D k p.1, (4 : ℂ) • laplacian4D k p.2) := by
  have c := fun i j q => pderivHom_comm i j k q; constructor <;> refine Prod.ext ?_ ?_ <;> simp [diracPlus, diracMinus, laplacian4D, c 0 1, c 0 2, c 0 3, c 1 2, c 1 3, c 2 3] <;> module
private lemma toM_sub_single (d : Fin 4 → ℕ) (i : Fin 4) : toM d - Finsupp.single i 1 = toM (Function.update d i (d i - 1)) := by ext j; by_cases h : j = i <;> simp [h]

theorem laplacian4D_surjective (k : ℕ) : Function.Surjective (laplacian4D k) := by
  rw [← LinearMap.range_eq_top, eq_top_iff, ← (homPoly4Basis k).span_eq, Submodule.span_le]; rintro _ ⟨d, rfl⟩
  suffices ∀ n : ℕ, ∀ d : { d // d ∈ deg4 k }, d.1 1 = n → homMonom d ∈ LinearMap.range (laplacian4D k) by rw [homPoly4Basis_apply]; exact this (d.1 1) d rfl
  intro n; induction n using Nat.strongRecOn with | ind n ih =>
    intro d hd1; let d' : Fin 4 → ℕ := ![d.1 0 + 1, d.1 1, d.1 2 + 1, d.1 3]
    have hd' : d' ∈ deg4 (k + 2) := mem_deg4_iff.mpr (by have := mem_deg4_iff.mp d.2; simp [d']; omega)
    let c : ℂ := ((d.1 0 + 1 : ℕ) : ℂ) * ((d.1 2 + 1 : ℕ) : ℂ)
    have hc : c ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)) (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _))
    have h0 : Function.update (Function.update d' 2 (d' 2 - 1)) 0 (Function.update d' 2 (d' 2 - 1) 0 - 1) = d.1 := by ext i; fin_cases i <;> simp [d']
    have hrem : ∃ r ∈ LinearMap.range (laplacian4D k), laplacian4D k (homMonom ⟨d', hd'⟩) = c • homMonom d + r := by
      by_cases hzero : d.1 1 = 0 ∨ d.1 3 = 0
      · refine ⟨0, Submodule.zero_mem _, Subtype.ext ?_⟩
        simp only [laplacian4D, homMonom, LinearMap.add_apply, LinearMap.comp_apply, pderivHom, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, ZeroMemClass.coe_zero, SetLike.val_smul, MvPolynomial.pderiv_monomial, toM_sub_single, h0]
        rcases hzero with h | h <;> simp [d', h, c, MvPolynomial.smul_monomial, mul_comm]
      · push Not at hzero; let d'' : Fin 4 → ℕ := ![d.1 0 + 1, d.1 1 - 1, d.1 2 + 1, d.1 3 - 1]
        have hd'' : d'' ∈ deg4 k := mem_deg4_iff.mpr (by have := mem_deg4_iff.mp d.2; simp [d'']; omega)
        refine ⟨(((d.1 1 : ℕ) : ℂ) * ((d.1 3 : ℕ) : ℂ)) • homMonom ⟨d'', hd''⟩, Submodule.smul_mem _ _ (ih (d.1 1 - 1) (by omega) ⟨d'', hd''⟩ (by simp [d''])), Subtype.ext ?_⟩
        simp only [laplacian4D, homMonom, LinearMap.add_apply, LinearMap.comp_apply, pderivHom, LinearMap.coe_mk, AddHom.coe_mk, Submodule.coe_add, SetLike.val_smul, MvPolynomial.pderiv_monomial, toM_sub_single, h0,
          show Function.update (Function.update d' 3 (d' 3 - 1)) 1 (Function.update d' 3 (d' 3 - 1) 1 - 1) = d'' by ext i; fin_cases i <;> simp [d', d'']]
        simp [d', c, MvPolynomial.smul_monomial, mul_comm]
    rcases hrem with ⟨r, hr, hlap⟩
    have hmem := Submodule.sub_mem _ (LinearMap.mem_range_self (laplacian4D k) (homMonom ⟨d', hd'⟩)) hr
    rw [hlap, add_sub_cancel_right] at hmem; simpa [smul_smul, inv_mul_cancel₀ hc] using Submodule.smul_mem _ c⁻¹ hmem

/-- Surjectivity and exact harmonic spinor multiplicities `(k + 1)(k + 2)` of `D_k⁺` and `D_k⁻`. -/
theorem diracPlus_surjective (k : ℕ) : Function.Surjective (diracPlus (k + 1)) := fun ⟨u, v⟩ => by
  obtain ⟨u', hu'⟩ := laplacian4D_surjective k ((4 : ℂ)⁻¹ • u); obtain ⟨v', hv'⟩ := laplacian4D_surjective k ((4 : ℂ)⁻¹ • v)
  exact ⟨diracMinus (k + 2) (u', v'), by rw [(dirac_sq_eq_laplacian k (u', v')).1, hu', hv', smul_smul, smul_smul]; norm_num⟩
theorem diracMinus_surjective (k : ℕ) : Function.Surjective (diracMinus (k + 1)) := fun ⟨u, v⟩ => by
  obtain ⟨u', hu'⟩ := laplacian4D_surjective k ((4 : ℂ)⁻¹ • u); obtain ⟨v', hv'⟩ := laplacian4D_surjective k ((4 : ℂ)⁻¹ • v)
  exact ⟨diracPlus (k + 2) (u', v'), by rw [(dirac_sq_eq_laplacian k (u', v')).2, hu', hv', smul_smul, smul_smul]; norm_num⟩

private lemma two_mul_choose_two (n : ℕ) : 2 * Nat.choose (n + 2) 2 = (n + 1) * (n + 2) := by
  rw [Nat.choose_two_right, show n + 2 - 1 = n + 1 by omega, mul_comm (n + 2)]; exact Nat.mul_div_cancel' (by rw [mul_comm]; exact (Nat.even_mul_pred_self (n + 2)).two_dvd)
private lemma finrank_ker_of_surj (k : ℕ) (D : (HomPoly4 (k + 1) × HomPoly4 (k + 1)) →ₗ[ℂ] (HomPoly4 k × HomPoly4 k))
    (hD : Function.Surjective D) : Module.finrank ℂ (LinearMap.ker D) = (k + 2) * (k + 3) := by
  have hr := LinearMap.finrank_range_add_finrank_ker D
  rw [LinearMap.range_eq_top.mpr hD, finrank_top, Module.finrank_prod, Module.finrank_prod, finrank_homPoly4, finrank_homPoly4, show k + 1 + 3 = k + 4 by omega] at hr
  have hc := Nat.choose_succ_succ (k + 3) 2; have h2 := two_mul_choose_two (k + 1); linarith
theorem finrank_ker_diracPlus (k : ℕ) : Module.finrank ℂ (LinearMap.ker (diracPlus k)) = (k + 1) * (k + 2) := by
  cases k with | zero => rw [diracPlus, LinearMap.ker_zero, finrank_top, Module.finrank_prod, finrank_homPoly4]; decide | succ k => exact finrank_ker_of_surj k _ (diracPlus_surjective k)
theorem finrank_ker_diracMinus (k : ℕ) : Module.finrank ℂ (LinearMap.ker (diracMinus k)) = (k + 1) * (k + 2) := by
  cases k with | zero => rw [diracMinus, LinearMap.ker_zero, finrank_top, Module.finrank_prod, finrank_homPoly4]; decide | succ k => exact finrank_ker_of_surj k _ (diracMinus_surjective k)

/-- `U(1) ⊂ SU(2)_R ⊂ Spin(4)` actions on `HomPoly4 k`, `P_k ⊗ Δ₄⁺`, and `P_k ⊗ Δ₄⁻`. -/
def gPoly (θ : ℝ) (k : ℕ) : HomPoly4 k →ₗ[ℂ] HomPoly4 k :=
  (homPoly4Basis k).constr ℂ fun d => Complex.exp (Complex.I * θ) ^ ((d.1 0 + d.1 1 : ℤ) - (d.1 2 + d.1 3 : ℤ)) • homPoly4Basis k d
def gSpinPlus (θ : ℝ) (k : ℕ) : (HomPoly4 k × HomPoly4 k) →ₗ[ℂ] (HomPoly4 k × HomPoly4 k) :=
  LinearMap.prodMap ((Complex.exp (Complex.I * θ))⁻¹ • gPoly θ k) (Complex.exp (Complex.I * θ) • gPoly θ k)
def gSpinMinus (θ : ℝ) (k : ℕ) : (HomPoly4 k × HomPoly4 k) →ₗ[ℂ] (HomPoly4 k × HomPoly4 k) := LinearMap.prodMap (gPoly θ k) (gPoly θ k)

private lemma pderivHom_comp_gPoly (θ : ℝ) (i : Fin 4) (k : ℕ) :
    (pderivHom i k).comp (gPoly θ (k + 1)) = (if i.1 < 2 then Complex.exp (Complex.I * θ) else (Complex.exp (Complex.I * θ))⁻¹) • (gPoly θ k).comp (pderivHom i k) := by
  apply (homPoly4Basis (k + 1)).ext; intro d; set z : ℂ := Complex.exp (Complex.I * θ); have hz : z ≠ 0 := Complex.exp_ne_zero _
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, gPoly, Module.Basis.constr_basis, map_smul]; rw [homPoly4Basis_apply]
  by_cases hdi : d.1 i = 0
  · simp [show pderivHom i k (homMonom d) = 0 from Subtype.ext (by simp [pderivHom, homMonom, hdi])]
  · let d' : Fin 4 → ℕ := Function.update d.1 i (d.1 i - 1)
    have hd' : d' ∈ deg4 k := mem_deg4_iff.mpr (by have := mem_deg4_iff.mp d.2; fin_cases i <;> simp [d'] at hdi ⊢ <;> omega)
    have hpd : pderivHom i k (homMonom d) = (d.1 i : ℂ) • homPoly4Basis k ⟨d', hd'⟩ := Subtype.ext (by simp [pderivHom, homMonom, homPoly4Basis_apply, toM_sub_single, MvPolynomial.smul_monomial, d'])
    rw [hpd, map_smul, Module.Basis.constr_basis, smul_smul, smul_smul, smul_smul]; congr 1
    have hstep : (d.1 0 + d.1 1 : ℤ) - (d.1 2 + d.1 3 : ℤ) = (if i.1 < 2 then (1 : ℤ) else -1) + ((d' 0 + d' 1 : ℤ) - (d' 2 + d' 3 : ℤ)) := by fin_cases i <;> simp [d'] at hdi ⊢ <;> omega
    rw [hstep, zpow_add₀ hz]; split_ifs <;> simp <;> ring

theorem diracPlus_equivariant (θ : ℝ) (k : ℕ) : (diracPlus k).comp (gSpinPlus θ k) = (gSpinMinus θ (k - 1)).comp (diracPlus k) := by
  cases k with | zero => simp [diracPlus] | succ k =>
    apply LinearMap.ext; rintro ⟨p, q⟩
    have h0 := LinearMap.congr_fun (pderivHom_comp_gPoly θ 0 k) p; have h1 := LinearMap.congr_fun (pderivHom_comp_gPoly θ 1 k) p
    have h2 := LinearMap.congr_fun (pderivHom_comp_gPoly θ 2 k) q; have h3 := LinearMap.congr_fun (pderivHom_comp_gPoly θ 3 k) q
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h0 h1 h2 h3; refine Prod.ext ?_ ?_ <;> simp [diracPlus, gSpinPlus, gSpinMinus, h0, h1, h2, h3, smul_smul]
theorem diracMinus_equivariant (θ : ℝ) (k : ℕ) : (diracMinus k).comp (gSpinMinus θ k) = (gSpinPlus θ (k - 1)).comp (diracMinus k) := by
  cases k with | zero => simp [diracMinus] | succ k =>
    apply LinearMap.ext; rintro ⟨p, q⟩
    have h0 := LinearMap.congr_fun (pderivHom_comp_gPoly θ 0 k) q; have h1 := LinearMap.congr_fun (pderivHom_comp_gPoly θ 1 k) p
    have h2 := LinearMap.congr_fun (pderivHom_comp_gPoly θ 2 k) p; have h3 := LinearMap.congr_fun (pderivHom_comp_gPoly θ 3 k) q
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h0 h1 h2 h3; refine Prod.ext ?_ ?_ <;> simp [diracMinus, gSpinPlus, gSpinMinus, h0, h1, h2, h3, smul_add, smul_smul, mul_comm]

private lemma ker_inv_of_eq {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {D : V →ₗ[ℂ] W} {gV : V →ₗ[ℂ] V} {gW : W →ₗ[ℂ] W} (heq : D.comp gV = gW.comp D) : ∀ x ∈ LinearMap.ker D, gV x ∈ LinearMap.ker D :=
  fun x hx => by rw [LinearMap.mem_ker] at hx ⊢; have h := LinearMap.congr_fun heq x; simp only [LinearMap.comp_apply] at h; rw [h, hx, map_zero]

/-- Restricted `U(1)` actions on `ker D_k⁺` and `ker D_k⁻`. -/
def gKerPlus (θ : ℝ) (k : ℕ) : LinearMap.ker (diracPlus k) →ₗ[ℂ] LinearMap.ker (diracPlus k) := (gSpinPlus θ k).restrict (ker_inv_of_eq (diracPlus_equivariant θ k))
def gKerMinus (θ : ℝ) (k : ℕ) : LinearMap.ker (diracMinus k) →ₗ[ℂ] LinearMap.ker (diracMinus k) := (gSpinMinus θ k).restrict (ker_inv_of_eq (diracMinus_equivariant θ k))

private lemma trace_prodMap_eq {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (f : V →ₗ[ℂ] V) (g : W →ₗ[ℂ] W) : LinearMap.trace ℂ (V × W) (LinearMap.prodMap f g) = LinearMap.trace ℂ V f + LinearMap.trace ℂ W g := by
  let bV := Module.finBasis ℂ V; let bW := Module.finBasis ℂ W
  rw [LinearMap.trace_eq_matrix_trace ℂ (bV.prod bW), LinearMap.trace_eq_matrix_trace ℂ bV, LinearMap.trace_eq_matrix_trace ℂ bW, Matrix.trace, Matrix.trace, Matrix.trace, Fintype.sum_sum_type]
  simp [Matrix.diag, LinearMap.toMatrix_apply, Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr]

private lemma trace_restrict_add_of_surjective {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (D : V →ₗ[ℂ] W) (hD : Function.Surjective D) (gV : V →ₗ[ℂ] V) (gW : W →ₗ[ℂ] W) (heq : D.comp gV = gW.comp D) (hinv : ∀ x ∈ LinearMap.ker D, gV x ∈ LinearMap.ker D) :
    LinearMap.trace ℂ (LinearMap.ker D) (gV.restrict hinv) + LinearMap.trace ℂ W gW = LinearMap.trace ℂ V gV := by
  obtain ⟨s, hs⟩ := D.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hD)
  have hsy : ∀ y : W, D (s y) = y := fun y => by simpa using LinearMap.congr_fun hs y
  let e : (LinearMap.ker D × W) ≃ₗ[ℂ] V :=
    { toFun := fun p => p.1.1 + s p.2, invFun := fun v => (⟨v - s (D v), by rw [LinearMap.mem_ker, map_sub, hsy, sub_self]⟩, D v),
      left_inv := fun ⟨⟨x, hx⟩, y⟩ => by rw [LinearMap.mem_ker] at hx; exact Prod.ext (Subtype.ext (by simp [hx, hsy])) (by simp [hx, hsy]),
      right_inv := fun _ => by simp, map_add' := fun _ _ => by simp; abel, map_smul' := fun _ _ => by simp }
  rw [(LinearMap.trace_conj' gV e.symm).symm]; let bK := Module.finBasis ℂ (LinearMap.ker D); let bW := Module.finBasis ℂ W
  rw [LinearMap.trace_eq_matrix_trace ℂ (bK.prod bW), LinearMap.trace_eq_matrix_trace ℂ bK, LinearMap.trace_eq_matrix_trace ℂ bW, Matrix.trace, Matrix.trace, Matrix.trace, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun j _ => ?_)
  · have hD0 : D (gV (bK i).1) = 0 := hinv _ (bK i).2
    simp [Matrix.diag, LinearMap.toMatrix_apply, LinearEquiv.conj_apply, Module.Basis.prod_repr_inl, show e (bK i, 0) = (bK i).1 by simp [e], show (e.symm (gV (bK i).1)).1 = gV.restrict hinv (bK i) from Subtype.ext (by simp [e, hD0])]
  · have hDs : D (gV (s (bW j))) = gW (bW j) := by have h1 := LinearMap.congr_fun heq (s (bW j)); simp only [LinearMap.comp_apply] at h1; rw [h1, hsy]
    simp [Matrix.diag, LinearMap.toMatrix_apply, LinearEquiv.conj_apply, e, hDs, Module.Basis.prod_repr_inr]

/-- `SU(2)` spin-`n/2` character `χ_{n/2}(z) = ∑_{j=0}^n z^{n - 2j}`. -/
def su2Char (n : ℕ) (z : ℂ) : ℂ := ∑ j ∈ Finset.range (n + 1), z ^ ((n : ℤ) - 2 * j)
private def polyTrace (k : ℕ) (z : ℂ) : ℂ := ∑ p ∈ Finset.range (k + 1), (((p + 1) * (k - p + 1) : ℕ) : ℂ) * z ^ ((2 * p : ℤ) - k)

private lemma trace_gPoly (θ : ℝ) (k : ℕ) : LinearMap.trace ℂ (HomPoly4 k) (gPoly θ k) = polyTrace k (Complex.exp (Complex.I * θ)) := by
  set z : ℂ := Complex.exp (Complex.I * θ); rw [LinearMap.trace_eq_matrix_trace ℂ (homPoly4Basis k), Matrix.trace]
  have hdiag : ∀ d : { d // d ∈ deg4 k }, LinearMap.toMatrix (homPoly4Basis k) (homPoly4Basis k) (gPoly θ k) d d = z ^ ((2 * (d.1 0 + d.1 1) : ℤ) - k) := fun d => by
    have := mem_deg4_iff.mp d.2; simp only [LinearMap.toMatrix_apply, gPoly, Module.Basis.constr_basis, map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]; congr 1; omega
  simp_rw [Matrix.diag, hdiag]; rw [Finset.univ_eq_attach, Finset.sum_attach (deg4 k) (fun d => z ^ ((2 * (d 0 + d 1) : ℤ) - k))]
  simpa [polyTrace, nsmul_eq_mul] using sum_deg4_by_p k (fun p => z ^ ((2 * p : ℤ) - k))

private lemma su2Char_clebsch (n : ℕ) {z : ℂ} (hz : z ≠ 0) : (z⁻¹ + z) * su2Char (n + 1) z = su2Char (n + 2) z + su2Char n z := by
  unfold su2Char; rw [add_mul, Finset.mul_sum, Finset.mul_sum]
  have h1 : ∑ j ∈ Finset.range (n + 2), z * z ^ (((n + 1 : ℕ) : ℤ) - 2 * j) = ∑ j ∈ Finset.range (n + 2), z ^ (((n + 2 : ℕ) : ℤ) - 2 * j) := Finset.sum_congr rfl fun j _ => by rw [mul_comm, ← zpow_add_one₀ hz]; congr 1; omega
  have h2 : ∑ j ∈ Finset.range (n + 2), z⁻¹ * z ^ (((n + 1 : ℕ) : ℤ) - 2 * j) = ∑ j ∈ Finset.range (n + 2), z ^ ((n : ℤ) - 2 * j) := Finset.sum_congr rfl fun j _ => by rw [mul_comm, ← zpow_sub_one₀ hz]; congr 1; omega
  rw [h1, h2, Finset.sum_range_succ (fun j => z ^ (((n + 2 : ℕ) : ℤ) - 2 * j)) (n + 2), Finset.sum_range_succ (fun j => z ^ ((n : ℤ) - 2 * j)) (n + 1),
    show z ^ ((n : ℤ) - 2 * ((n + 1 : ℕ) : ℤ)) = z ^ (((n + 2 : ℕ) : ℤ) - 2 * ((n + 2 : ℕ) : ℤ)) by congr 1; push_cast; ring]; ring

private lemma polyTrace_step2 (k : ℕ) (z : ℂ) : polyTrace (k + 2) z - polyTrace k z = ((k + 3 : ℕ) : ℂ) * su2Char (k + 2) z := by
  have hrev : su2Char (k + 2) z = ∑ p ∈ Finset.range (k + 3), z ^ ((2 * p : ℤ) - ((k + 2 : ℕ) : ℤ)) := by
    unfold su2Char; rw [← Finset.sum_range_reflect]; exact Finset.sum_congr rfl fun p hp => by have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp); congr 1; omega
  rw [hrev, polyTrace, polyTrace, Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ (fun p => z ^ ((2 * p : ℤ) - ((k + 2 : ℕ) : ℤ))), Finset.sum_range_succ' (fun p => z ^ ((2 * p : ℤ) - ((k + 2 : ℕ) : ℤ))), mul_add ((k + 3 : ℕ) : ℂ), mul_add ((k + 3 : ℕ) : ℂ), Finset.mul_sum]
  have hmid : ∑ p ∈ Finset.range (k + 1), ((((p + 1) + 1) * (k + 2 - (p + 1) + 1) : ℕ) : ℂ) * z ^ ((2 * ((p + 1 : ℕ) : ℤ)) - ((k + 2 : ℕ) : ℤ)) - ∑ p ∈ Finset.range (k + 1), (((p + 1) * (k - p + 1) : ℕ) : ℂ) * z ^ ((2 * p : ℤ) - k) =
      ∑ p ∈ Finset.range (k + 1), ((k + 3 : ℕ) : ℂ) * z ^ ((2 * ((p + 1 : ℕ) : ℤ)) - ((k + 2 : ℕ) : ℤ)) := by
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun p hp => ?_; have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hp)
    rw [show (2 * ((p + 1 : ℕ) : ℤ)) - ((k + 2 : ℕ) : ℤ) = (2 * p : ℤ) - k by push_cast; ring, ← sub_mul]; congr 1
    have hadd : ((p : ℕ) : ℂ) + ((k - p : ℕ) : ℂ) = ((k : ℕ) : ℂ) := by norm_cast; omega
    rw [show k + 2 - (p + 1) + 1 = (k - p + 1) + 1 by omega]; push_cast; linear_combination hadd
  have hlo : (((0 + 1) * (k + 2 - 0 + 1) : ℕ) : ℂ) = ((k + 3 : ℕ) : ℂ) := by norm_cast; simp
  have hhi : (((k + 2 + 1) * (k + 2 - (k + 2) + 1) : ℕ) : ℂ) = ((k + 3 : ℕ) : ℂ) := by norm_cast; simp
  rw [hlo, hhi]; linear_combination hmid

private lemma alg_trace_both (k : ℕ) {z : ℂ} (hz : z ≠ 0) :
    (z⁻¹ + z) * polyTrace (k + 1) z - 2 * polyTrace k z = ((k + 2 : ℕ) : ℂ) * su2Char (k + 2) z ∧
    2 * polyTrace (k + 1) z - (z⁻¹ + z) * polyTrace k z = ((k + 3 : ℕ) : ℂ) * su2Char (k + 1) z := by
  induction k using Nat.strongRecOn with | ind k ih =>
    have h0 : polyTrace 0 z = 1 := by simp [polyTrace]
    have h1 : polyTrace 1 z = 2 * su2Char 1 z := by simp [polyTrace, su2Char, Finset.sum_range_succ]; ring
    have hC0 : (z⁻¹ + z) * su2Char 1 z = su2Char 2 z + 1 := by simpa [su2Char] using su2Char_clebsch 0 hz
    have hS1 : su2Char 1 z = z⁻¹ + z := by simp [su2Char, Finset.sum_range_succ, add_comm]
    match k with
    | 0 => rw [h0, h1]; exact ⟨by linear_combination 2 * hC0, by rw [hS1]; ring⟩
    | 1 => have hT2 := polyTrace_step2 0 z; have hC1 := su2Char_clebsch 1 hz
           exact ⟨by push_cast; linear_combination (z⁻¹ + z) * hT2 + (z⁻¹ + z) * h0 - 2 * h1 + 3 * hC1 + hS1.symm, by push_cast; linear_combination 2 * hT2 + 2 * h0 - (z⁻¹ + z) * h1 - 2 * hC0⟩
    | k + 2 =>
      obtain ⟨ihA, ihB⟩ := ih k (by omega); have hs1 := polyTrace_step2 (k + 1) z; have hs0 := polyTrace_step2 k z; have hc1 := su2Char_clebsch (k + 2) hz; have hc0 := su2Char_clebsch (k + 1) hz
      exact ⟨by push_cast at ihA hs1 hs0 hc1 ⊢; linear_combination ihA + (z⁻¹ + z) * hs1 - 2 * hs0 + ((k : ℂ) + 4) * hc1,
             by push_cast at ihB hs1 hs0 hc0 ⊢; linear_combination ihB + 2 * hs1 - (z⁻¹ + z) * hs0 - ((k : ℂ) + 3) * hc0⟩

private lemma trace_ker_eq_top {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V] {K : Submodule ℂ V} (hK : K = ⊤) (g : V →ₗ[ℂ] V) (hinv : ∀ x ∈ K, g x ∈ K) :
    LinearMap.trace ℂ K (g.restrict hinv) = LinearMap.trace ℂ V g := by
  let e : K ≃ₗ[ℂ] V := (LinearEquiv.ofEq _ _ hK).trans Submodule.topEquiv
  have hc := LinearMap.trace_conj' (g.restrict hinv) e; rw [show e.conj (g.restrict hinv) = g by ext; rfl] at hc; exact hc.symm

/-- Exact equivariant traces of `g(θ)` on `ker D_k⁺` and `ker D_k⁻`. -/
theorem trace_gKerPlus (θ : ℝ) (k : ℕ) : LinearMap.trace ℂ (LinearMap.ker (diracPlus k)) (gKerPlus θ k) = ((k + 1 : ℕ) : ℂ) * su2Char (k + 1) (Complex.exp (Complex.I * θ)) := by
  set z : ℂ := Complex.exp (Complex.I * θ); have hz : z ≠ 0 := Complex.exp_ne_zero _
  cases k with
  | zero => rw [gKerPlus, trace_ker_eq_top (by simp [diracPlus]), gSpinPlus, trace_prodMap_eq, map_smul, map_smul, trace_gPoly]; simp [polyTrace, su2Char, Finset.sum_range_succ, z, add_comm]
  | succ k =>
    have h1 := eq_sub_of_add_eq (trace_restrict_add_of_surjective (diracPlus (k + 1)) (diracPlus_surjective k) (gSpinPlus θ (k + 1)) (gSpinMinus θ k) (diracPlus_equivariant θ (k + 1)) (ker_inv_of_eq (diracPlus_equivariant θ (k + 1))))
    change LinearMap.trace ℂ _ (gKerPlus θ (k + 1)) = _ at h1; rw [h1, gSpinPlus, gSpinMinus, trace_prodMap_eq, trace_prodMap_eq, map_smul, map_smul, trace_gPoly]
    change z⁻¹ • polyTrace (k + 1) z + z • polyTrace (k + 1) z - (LinearMap.trace ℂ (HomPoly4 k) (gPoly θ k) + LinearMap.trace ℂ (HomPoly4 k) (gPoly θ k)) = _; rw [trace_gPoly]; simp only [smul_eq_mul]; rw [← (alg_trace_both k hz).1]; ring

theorem trace_gKerMinus (θ : ℝ) (k : ℕ) : LinearMap.trace ℂ (LinearMap.ker (diracMinus k)) (gKerMinus θ k) = ((k + 2 : ℕ) : ℂ) * su2Char k (Complex.exp (Complex.I * θ)) := by
  set z : ℂ := Complex.exp (Complex.I * θ); have hz : z ≠ 0 := Complex.exp_ne_zero _
  cases k with
  | zero => rw [gKerMinus, trace_ker_eq_top (by simp [diracMinus]), gSpinMinus, trace_prodMap_eq, trace_gPoly]; simp [polyTrace, su2Char]; norm_num
  | succ k =>
    have h1 := eq_sub_of_add_eq (trace_restrict_add_of_surjective (diracMinus (k + 1)) (diracMinus_surjective k) (gSpinMinus θ (k + 1)) (gSpinPlus θ k) (diracMinus_equivariant θ (k + 1)) (ker_inv_of_eq (diracMinus_equivariant θ (k + 1))))
    change LinearMap.trace ℂ _ (gKerMinus θ (k + 1)) = _ at h1; rw [h1, gSpinPlus, gSpinMinus, trace_prodMap_eq, trace_prodMap_eq, map_smul, map_smul, trace_gPoly]
    change polyTrace (k + 1) z + polyTrace (k + 1) z - (z⁻¹ • LinearMap.trace ℂ (HomPoly4 k) (gPoly θ k) + z • LinearMap.trace ℂ (HomPoly4 k) (gPoly θ k)) = _; rw [trace_gPoly]; simp only [smul_eq_mul]; rw [← (alg_trace_both k hz).2]; ring

/-- Equivariant `S³` Dirac character difference `Tr_{ker D_k⁺}(g(θ)) - Tr_{ker D_k⁻}(g(θ))`. -/
def s3DiracCharDiff (k : ℕ) (θ : ℝ) : ℂ := LinearMap.trace ℂ (LinearMap.ker (diracPlus k)) (gKerPlus θ k) - LinearMap.trace ℂ (LinearMap.ker (diracMinus k)) (gKerMinus θ k)
theorem s3DiracCharDiff_eq (k : ℕ) (θ : ℝ) : s3DiracCharDiff k θ = ((k + 1 : ℕ) : ℂ) * su2Char (k + 1) (Complex.exp (Complex.I * θ)) - ((k + 2 : ℕ) : ℂ) * su2Char k (Complex.exp (Complex.I * θ)) := by rw [s3DiracCharDiff, trace_gKerPlus, trace_gKerMinus]
theorem s3DiracCharDiff_zero (k : ℕ) : s3DiracCharDiff k 0 = 0 := by rw [s3DiracCharDiff_eq]; simp [su2Char]; ring
private lemma su2Char_neg_one (n : ℕ) : su2Char n (-1 : ℂ) = ((n + 1 : ℕ) : ℂ) * (-1 : ℂ) ^ n := by
  unfold su2Char
  have h : ∀ j ∈ Finset.range (n + 1), (-1 : ℂ) ^ ((n : ℤ) - 2 * j) = (-1 : ℂ) ^ n := fun j _ => by rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_natCast, show (2 * (j : ℤ)) = (2 * j : ℕ) by push_cast; ring, zpow_natCast, pow_mul]; norm_num
  rw [Finset.sum_congr rfl h, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
theorem s3DiracCharDiff_pi (k : ℕ) : s3DiracCharDiff k Real.pi = 2 * (-1 : ℂ) ^ (k + 1) * ((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ) := by
  rw [s3DiracCharDiff_eq, show Complex.I * (Real.pi : ℂ) = Real.pi * Complex.I by ring, Complex.exp_pi_mul_I, su2Char_neg_one, su2Char_neg_one, pow_succ]; ring

/-! ## Part 2: Exact Rational Abel Generating Function and `t → 1⁻` Limit -/

def s3EtaRatFn (θ t : ℝ) : ℂ := (-2 * (1 + (t : ℂ)) * (1 - (Real.cos θ : ℂ))) / (1 - 2 * (t : ℂ) * (Real.cos θ : ℂ) + (t : ℂ) ^ 2) ^ 2
private lemma one_sub_ne_zero {w : ℂ} (hw : ‖w‖ < 1) : 1 - w ≠ 0 := fun h =>
  lt_irrefl (1 : ℝ) (by have hw1 : w = 1 := (sub_eq_zero.mp h).symm; rw [hw1, norm_one] at hw; exact hw)
private lemma su2Char_mul_sub_inv (n : ℕ) {z : ℂ} (hz : z ≠ 0) : (z - z⁻¹) * su2Char n z = z ^ (n + 1) - (z⁻¹) ^ (n + 1) := by
  unfold su2Char; rw [sub_mul, Finset.mul_sum, Finset.mul_sum]
  have h1 : ∑ j ∈ Finset.range (n + 1), z * z ^ ((n : ℤ) - 2 * j) = ∑ j ∈ Finset.range (n + 1), z ^ (((n + 1 : ℕ) : ℤ) - 2 * j) := Finset.sum_congr rfl fun j _ => by rw [mul_comm, ← zpow_add_one₀ hz]; congr 1; omega
  have h2 : ∑ j ∈ Finset.range (n + 1), z⁻¹ * z ^ ((n : ℤ) - 2 * j) = ∑ j ∈ Finset.range (n + 1), z ^ (((n + 1 : ℕ) : ℤ) - 2 * ((j + 1 : ℕ) : ℤ)) := Finset.sum_congr rfl fun j _ => by rw [mul_comm, ← zpow_sub_one₀ hz]; congr 1; omega
  rw [h1, h2, ← Finset.sum_sub_distrib]; have htel := Finset.sum_range_sub' (fun j => z ^ (((n + 1 : ℕ) : ℤ) - 2 * (j : ℤ))) (n + 1)
  rw [show z ^ (((n + 1 : ℕ) : ℤ) - 2 * ((0 : ℕ) : ℤ)) = z ^ (n + 1) by rw [Nat.cast_zero, mul_zero, sub_zero, zpow_natCast],
      show z ^ (((n + 1 : ℕ) : ℤ) - 2 * ((n + 1 : ℕ) : ℤ)) = (z⁻¹) ^ (n + 1) by rw [show (((n + 1 : ℕ) : ℤ) - 2 * ((n + 1 : ℕ) : ℤ)) = -((n + 1 : ℕ) : ℤ) by ring, zpow_neg, zpow_natCast, inv_pow]] at htel; exact htel

/-- Exact rational Abel generating function valid uniformly for all `θ : ℝ` and `|t| < 1`. -/
theorem hasSum_s3DiracCharDiff (θ : ℝ) {t : ℝ} (ht : |t| < 1) : HasSum (fun k : ℕ => s3DiracCharDiff k θ * (t : ℂ) ^ k) (s3EtaRatFn θ t) := by
  set z : ℂ := Complex.exp (Complex.I * θ); have hz : z ≠ 0 := Complex.exp_ne_zero _
  have hzn : ‖z‖ = 1 := by rw [show z = Complex.exp ((θ : ℂ) * Complex.I) by simp [z, mul_comm], Complex.norm_exp_ofReal_mul_I]
  have hcos : z + z⁻¹ = 2 * (Real.cos θ : ℂ) := by
    have h1 : z = (Real.cos θ : ℂ) + (Real.sin θ : ℂ) * Complex.I := by rw [show z = Complex.exp ((θ : ℂ) * Complex.I) by simp [z, mul_comm], Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    have h2 : z⁻¹ = (Real.cos θ : ℂ) - (Real.sin θ : ℂ) * Complex.I := by rw [show z⁻¹ = Complex.exp (((-θ : ℝ) : ℂ) * Complex.I) by simp [z, ← Complex.exp_neg, mul_comm], Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring
    linear_combination h1 + h2
  have hden : (1 - z * (t : ℂ)) * (1 - z⁻¹ * (t : ℂ)) = 1 - 2 * (t : ℂ) * (Real.cos θ : ℂ) + (t : ℂ) ^ 2 := by
    calc (1 - z * (t : ℂ)) * (1 - z⁻¹ * (t : ℂ)) = 1 - (z + z⁻¹) * (t : ℂ) + (z * z⁻¹) * (t : ℂ) ^ 2 := by ring
      _ = 1 - 2 * (t : ℂ) * (Real.cos θ : ℂ) + (t : ℂ) ^ 2 := by rw [hcos, mul_inv_cancel₀ hz]; ring
  by_cases hz1 : z = 1
  · have hcos1 : (Real.cos θ : ℂ) = 1 := by rw [hz1] at hcos; linear_combination -hcos / 2
    simp_rw [show ∀ k : ℕ, s3DiracCharDiff k θ * (t : ℂ) ^ k = 0 from fun k => by rw [s3DiracCharDiff_eq, show Complex.exp (Complex.I * θ) = 1 from hz1]; simp only [su2Char, one_zpow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]; ring]
    rw [s3EtaRatFn, hcos1]; simp [hasSum_zero]
  · by_cases hzm1 : z = -1
    · have hcosm1 : (Real.cos θ : ℂ) = -1 := by rw [hzm1] at hcos; linear_combination -hcos / 2
      have hnt : ‖-(t : ℂ)‖ < 1 := by simpa [norm_neg, Complex.norm_real] using ht
      have hs := (hasSum_choose_mul_geometric_of_norm_lt_one 2 hnt).mul_left (-4 : ℂ)
      have hterm : (fun k : ℕ => (-4 : ℂ) * (↑((k + 2).choose 2) * (-(t : ℂ)) ^ k)) = fun k : ℕ => s3DiracCharDiff k θ * (t : ℂ) ^ k := funext fun k => by
        have hchC : (2 : ℂ) * ((k + 2).choose 2 : ℂ) = ((k + 1 : ℕ) : ℂ) * ((k + 2 : ℕ) : ℂ) := by exact_mod_cast two_mul_choose_two k
        rw [s3DiracCharDiff_eq, show Complex.exp (Complex.I * θ) = -1 from hzm1, su2Char_neg_one, su2Char_neg_one, neg_pow (t : ℂ) k, pow_succ]
        linear_combination (-2 * (-1 : ℂ) ^ k * (t : ℂ) ^ k) * hchC
      have hval : (-4 : ℂ) * (1 / (1 - -(t : ℂ)) ^ (2 + 1)) = s3EtaRatFn θ t := by
        rw [s3EtaRatFn, hcosm1, show 1 - 2 * (t : ℂ) * (-1) + (t : ℂ) ^ 2 = (1 + (t : ℂ)) ^ 2 by ring]
        field_simp [show (1 + (t : ℂ)) ≠ 0 by simpa [sub_neg_eq_add] using one_sub_ne_zero hnt]; ring
      rwa [hterm, hval] at hs
    · have hz2 : z ^ 2 - 1 ≠ 0 := fun h => (sq_eq_one_iff.mp (sub_eq_zero.mp h)).elim hz1 hzm1
      have hzz : z - z⁻¹ ≠ 0 := fun h => hz2 (by have h0 := mul_eq_zero_of_left h z; rw [sub_mul, inv_mul_cancel₀ hz] at h0; linear_combination h0)
      have hzt : ‖z * (t : ℂ)‖ < 1 := by rw [norm_mul, hzn, one_mul, Complex.norm_real]; exact ht
      have hzit : ‖z⁻¹ * (t : ℂ)‖ < 1 := by rw [norm_mul, norm_inv, hzn, inv_one, one_mul, Complex.norm_real]; exact ht
      have hsum_w : ∀ {w : ℂ}, ‖w‖ < 1 → ∀ u : ℂ, HasSum (fun k : ℕ => (((k + 1 : ℕ) : ℂ) * u ^ 2 - ((k + 2 : ℕ) : ℂ) * u) * w ^ k) ((u ^ 2 - u * (2 - w)) / (1 - w) ^ 2) := fun {w} hw u => by
        have h1 : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℂ) * w ^ k) (1 / (1 - w) ^ 2) := by simpa [Nat.choose_one_right] using hasSum_choose_mul_geometric_of_norm_lt_one 1 hw
        have hcomb := (h1.mul_left (u ^ 2 - u)).add ((hasSum_geometric_of_norm_lt_one hw).mul_left (-u))
        rwa [show (fun k : ℕ => (u ^ 2 - u) * (((k + 1 : ℕ) : ℂ) * w ^ k) + (-u) * w ^ k) = fun k : ℕ => (((k + 1 : ℕ) : ℂ) * u ^ 2 - ((k + 2 : ℕ) : ℂ) * u) * w ^ k by ext k; push_cast; ring,
             show (u ^ 2 - u) * (1 / (1 - w) ^ 2) + (-u) * (1 - w)⁻¹ = (u ^ 2 - u * (2 - w)) / (1 - w) ^ 2 by field_simp [one_sub_ne_zero hw]; ring] at hcomb
      have hdiff := ((hsum_w hzt z).sub (hsum_w hzit z⁻¹)).mul_left (z - z⁻¹)⁻¹
      have hterm : (fun k : ℕ => (z - z⁻¹)⁻¹ * ((((k + 1 : ℕ) : ℂ) * z ^ 2 - ((k + 2 : ℕ) : ℂ) * z) * (z * (t : ℂ)) ^ k - (((k + 1 : ℕ) : ℂ) * (z⁻¹) ^ 2 - ((k + 2 : ℕ) : ℂ) * z⁻¹) * (z⁻¹ * (t : ℂ)) ^ k)) = fun k : ℕ => s3DiracCharDiff k θ * (t : ℂ) ^ k := funext fun k => mul_left_cancel₀ hzz (by
        rw [← mul_assoc, mul_inv_cancel₀ hzz, one_mul, ← mul_assoc, s3DiracCharDiff_eq, mul_sub, mul_left_comm (z - z⁻¹) ((k + 1 : ℕ) : ℂ), mul_left_comm (z - z⁻¹) ((k + 2 : ℕ) : ℂ), su2Char_mul_sub_inv (k + 1) hz, su2Char_mul_sub_inv k hz, mul_pow, mul_pow]; ring)
      have h1zt := one_sub_ne_zero hzt; have h1zit := one_sub_ne_zero hzit
      have hval : (z - z⁻¹)⁻¹ * ((z ^ 2 - z * (2 - z * (t : ℂ))) / (1 - z * (t : ℂ)) ^ 2 - ((z⁻¹) ^ 2 - z⁻¹ * (2 - z⁻¹ * (t : ℂ))) / (1 - z⁻¹ * (t : ℂ)) ^ 2) = s3EtaRatFn θ t := by
        rw [s3EtaRatFn, ← hden, mul_pow, show 1 - (Real.cos θ : ℂ) = (2 - z - z⁻¹) / 2 by linear_combination hcos / 2, inv_eq_one_div (z - z⁻¹)]
        have hzt2 : z - (t : ℂ) ≠ 0 := fun h => h1zit (by rw [← sub_eq_zero.mp h, inv_mul_cancel₀ hz, sub_self])
        rw [inv_eq_one_div z] at hzz h1zit ⊢; field_simp [hz, hzz, h1zt, h1zit, hz2, hzt2]; ring
      rwa [hterm, hval] at hdiff

private lemma ioo_mem_nhdsWithin_Iio : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) := by
  rw [show Set.Ioo (0 : ℝ) 1 = Set.Iio 1 ∩ Set.Ioi 0 by ext x; simp [and_comm]]; exact inter_mem_nhdsWithin (Set.Iio 1) (Ioi_mem_nhds zero_lt_one)

/-- Exact Abel limit `t → 1⁻` for any `θ` with `sin(θ / 2) ≠ 0`: `-1 / (2 sin²(θ / 2))`. -/
theorem tendsto_s3DiracCharDiff_abel (θ : ℝ) (hsin : Real.sin (θ / 2) ≠ 0) :
    Tendsto (fun t : ℝ => ∑' k : ℕ, s3DiracCharDiff k θ * (t : ℂ) ^ k) (nhdsWithin 1 (Set.Iio 1)) (nhds (((-1 / (2 * Real.sin (θ / 2) ^ 2) : ℝ) : ℂ))) := by
  rw [tendsto_congr' (by filter_upwards [ioo_mem_nhdsWithin_Iio] with t ⟨ht0, ht1⟩; exact (hasSum_s3DiracCharDiff θ (abs_lt.mpr ⟨by linarith, ht1⟩)).tsum_eq)]
  have h1cos : (1 : ℝ) - Real.cos θ = 2 * Real.sin (θ / 2) ^ 2 := by have := Real.cos_two_mul' (θ / 2); rw [mul_div_cancel₀ θ two_ne_zero] at this; linarith [Real.sin_sq_add_cos_sq (θ / 2)]
  have h1cos_ne : (1 - (Real.cos θ : ℂ)) ≠ 0 := by rw [← Complex.ofReal_one, ← Complex.ofReal_sub, h1cos]; exact Complex.ofReal_ne_zero.mpr (by positivity)
  have hcont : ContinuousAt (fun t : ℝ => s3EtaRatFn θ t) 1 := ContinuousAt.div (((continuousAt_const.add Complex.continuous_ofReal.continuousAt).const_mul _).mul continuousAt_const)
    (((continuousAt_const.sub ((continuousAt_const.mul Complex.continuous_ofReal.continuousAt).mul continuousAt_const)).add (Complex.continuous_ofReal.continuousAt.pow 2)).pow 2)
    (by rw [show (1 - 2 * ((1 : ℝ) : ℂ) * (Real.cos θ : ℂ) + ((1 : ℝ) : ℂ) ^ 2) = 2 * (1 - (Real.cos θ : ℂ)) by push_cast; ring]; exact pow_ne_zero 2 (mul_ne_zero two_ne_zero h1cos_ne))
  have hval : s3EtaRatFn θ 1 = (((-1 / (2 * Real.sin (θ / 2) ^ 2) : ℝ) : ℂ)) := by
    have hreal : (-2 * (1 + (1 : ℝ)) * (1 - Real.cos θ)) / (1 - 2 * 1 * Real.cos θ + 1 ^ 2) ^ 2 = -1 / (2 * Real.sin (θ / 2) ^ 2) := by rw [show 1 - 2 * (1 : ℝ) * Real.cos θ + 1 ^ 2 = 2 * (1 - Real.cos θ) by ring, h1cos]; field_simp [hsin]; ring
    unfold s3EtaRatFn; rw [← hreal]; push_cast; rfl
  rw [← hval]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Exact Abel limit including the `S³` Dirac eigenvalue weight `t^{k + 3/2}`. -/
theorem tendsto_s3DiracCharDiff_abel_eigenvalue (θ : ℝ) (hsin : Real.sin (θ / 2) ≠ 0) :
    Tendsto (fun t : ℝ => ∑' k : ℕ, s3DiracCharDiff k θ * ((t ^ ((k : ℝ) + 3 / 2) : ℝ) : ℂ)) (nhdsWithin 1 (Set.Iio 1)) (nhds (((-1 / (2 * Real.sin (θ / 2) ^ 2) : ℝ) : ℂ))) := by
  rw [tendsto_congr' (show (fun t : ℝ => ∑' k : ℕ, s3DiracCharDiff k θ * ((t ^ ((k : ℝ) + 3 / 2) : ℝ) : ℂ)) =ᶠ[nhdsWithin 1 (Set.Iio 1)] fun t : ℝ => ((t ^ (3 / 2 : ℝ) : ℝ) : ℂ) * ∑' k : ℕ, s3DiracCharDiff k θ * (t : ℂ) ^ k by
    filter_upwards [ioo_mem_nhdsWithin_Iio] with t ⟨ht0, _⟩; rw [← tsum_mul_left]; congr 1; ext k; rw [Real.rpow_add ht0, Real.rpow_natCast, Complex.ofReal_mul, Complex.ofReal_pow]; ring)]
  simpa using ((Complex.continuous_ofReal.continuousAt.comp (ContinuousAt.rpow_const continuousAt_id (Or.inl one_ne_zero))).tendsto.mono_left nhdsWithin_le_nhds).mul (tendsto_s3DiracCharDiff_abel θ hsin)

/-! ## Part 3: Root-of-Unity Cosecant Sum and All-`m` Lens Space `L(m; 1)` Theorem -/

private lemma poly_geom_eq_prod_roots (m : ℕ) (hm : 2 ≤ m) :
    (∑ j ∈ Finset.range m, (Polynomial.X : Polynomial ℂ) ^ j) = ∏ r ∈ Finset.Ico 1 m, (Polynomial.X - Polynomial.C (Complex.exp (2 * Real.pi * Complex.I / m) ^ r)) := by
  have : NeZero m := ⟨by omega⟩; set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m); have hprim : IsPrimitiveRoot ζ m := Complex.isPrimitiveRoot_exp m (by omega)
  have hinj : Set.InjOn (fun r => ζ ^ r) (Finset.range m : Set ℕ) := fun a ha b hb hab => hprim.pow_inj (Finset.mem_range.mp ha) (Finset.mem_range.mp hb) hab
  have hnth : Polynomial.nthRootsFinset m (1 : ℂ) = (Finset.range m).image (fun r => ζ ^ r) := Finset.eq_of_subset_of_card_le
    (fun x hx => by obtain ⟨r, hr, rfl⟩ := hprim.eq_pow_of_pow_eq_one ((Polynomial.mem_nthRootsFinset (by omega : 0 < m) (1 : ℂ)).mp hx); exact Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr hr, rfl⟩)
    (by rw [Finset.card_image_of_injOn hinj, Finset.card_range, Polynomial.nthRootsFinset, Multiset.toFinset_card_of_nodup hprim.nthRoots_one_nodup, hprim.card_nthRoots_one])
  have hprod : (Polynomial.X : Polynomial ℂ) ^ m - 1 = ∏ r ∈ Finset.range m, (Polynomial.X - Polynomial.C (ζ ^ r)) := by rw [Polynomial.X_pow_sub_one_eq_prod (by omega) hprim, hnth, Finset.prod_image hinj]
  exact mul_left_cancel₀ (Polynomial.X_sub_C_ne_zero 1) (by rw [map_one, mul_comm, geom_sum_mul, hprod, show Finset.range m = insert 0 (Finset.Ico 1 m) by ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega, Finset.prod_insert (by simp), pow_zero, map_one])

private lemma deriv_prod_X_sub_C {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℂ) :
    Polynomial.derivative (∏ i ∈ s, (Polynomial.X - Polynomial.C (a i))) = ∑ i ∈ s, ∏ j ∈ s.erase i, (Polynomial.X - Polynomial.C (a j)) := by
  induction s using Finset.induction_on with | empty => simp | insert x s hx ih =>
    rw [Finset.prod_insert hx, Polynomial.derivative_mul, Polynomial.derivative_X_sub_C, one_mul, ih, Finset.mul_sum, Finset.sum_insert hx, Finset.erase_insert hx]
    exact congrArg _ (Finset.sum_congr rfl fun i hi => by have hxi : x ≠ i := fun h => hx (h ▸ hi); rw [Finset.erase_insert_of_ne hxi, Finset.prod_insert (by simp [hx])])
private lemma eval_derivs_geom_sum (n : ℕ) :
    (Polynomial.derivative (∑ j ∈ Finset.range n, (Polynomial.X : Polynomial ℂ) ^ j)).eval 1 = (n : ℂ) * ((n : ℂ) - 1) / 2 ∧
    (Polynomial.derivative (Polynomial.derivative (∑ j ∈ Finset.range n, (Polynomial.X : Polynomial ℂ) ^ j))).eval 1 = (n : ℂ) * ((n : ℂ) - 1) * ((n : ℂ) - 2) / 3 := by
  induction n with | zero => simp | succ n ih =>
    refine ⟨by rw [Finset.sum_range_succ, map_add, Polynomial.eval_add, ih.1, Polynomial.derivative_X_pow, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]; push_cast; ring, ?_⟩
    rw [Finset.sum_range_succ, map_add, map_add, Polynomial.eval_add, ih.2, Polynomial.derivative_X_pow, Polynomial.derivative_C_mul, Polynomial.derivative_X_pow]
    cases n with | zero => simp | succ n => simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, one_pow, mul_one]; push_cast; ring

/-- Algebraic root-of-unity cosecant sum: `∑_{r=1}^{m-1} 1 / sin²(π r / m) = (m² - 1) / 3`. -/
theorem sum_inv_sin_sq_eq (m : ℕ) (hm : 2 ≤ m) : ∑ r ∈ Finset.Ico 1 m, (1 : ℝ) / Real.sin (Real.pi * r / m) ^ 2 = ((m : ℝ) ^ 2 - 1) / 3 := by
  set ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I / m); set I := Finset.Ico 1 m; set f : Polynomial ℂ := ∑ j ∈ Finset.range m, Polynomial.X ^ j
  have hf : f = ∏ r ∈ I, (Polynomial.X - Polynomial.C (ζ ^ r)) := poly_geom_eq_prod_roots m hm
  have h1sub : ∀ r ∈ I, 1 - ζ ^ r ≠ 0 ∧ -(ζ ^ r) / (1 - ζ ^ r) ^ 2 = (1 : ℂ) / (4 * ((Real.sin (Real.pi * r / m) : ℂ) ^ 2)) := fun r hr => by
    rcases Finset.mem_Ico.mp hr with ⟨hr1, hrm⟩; set α : ℝ := Real.pi * r / m
    have hsinC : (Real.sin α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by positivity) ((div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos, show (r : ℝ) < m by exact_mod_cast hrm]))))
    have hζr : ζ ^ r = Complex.exp (2 * α * Complex.I) := by rw [← Complex.exp_nat_mul]; congr 1; simp [α]; ring
    have hfac : 1 - ζ ^ r = Complex.exp (α * Complex.I) * (-2 * Complex.I * Real.sin α) := by
      rw [hζr, Complex.ofReal_sin, Complex.sin, show (2 : ℂ) * α * Complex.I = α * Complex.I + α * Complex.I by ring, Complex.exp_add]
      have hinv : Complex.exp (-(α * Complex.I)) * Complex.exp (α * Complex.I) = 1 := by rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      field_simp [mul_ne_zero two_ne_zero I_ne_zero]; linear_combination -hinv + (Complex.exp (α * Complex.I) * Complex.exp (-(α * Complex.I)) - Complex.exp (α * Complex.I) ^ 2) * I_sq
    refine ⟨by rw [hfac]; exact mul_ne_zero (Complex.exp_ne_zero _) (mul_ne_zero (mul_ne_zero (by norm_num) I_ne_zero) hsinC), ?_⟩
    have hsq : (1 - ζ ^ r) ^ 2 = -(4 * ζ ^ r * (Real.sin α : ℂ) ^ 2) := by rw [hfac, mul_pow, ← Complex.exp_nat_mul, hζr, show (2 : ℕ) * ((α : ℂ) * Complex.I) = 2 * α * Complex.I by push_cast; ring]; ring_nf; simp [I_sq]
    rw [hsq]; field_simp [pow_ne_zero r (Complex.exp_ne_zero _), hsinC]; exact div_self (pow_ne_zero r (Complex.exp_ne_zero _))
  have hprod1 : ∏ r ∈ I, (1 - ζ ^ r) = (m : ℂ) := by simpa [show f.eval 1 = (m : ℂ) by simp [f, Polynomial.eval_finsetSum], Polynomial.eval_prod] using (congrArg (Polynomial.eval 1) hf).symm
  have hmC : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hS1 : ∑ r ∈ I, (1 - ζ ^ r)⁻¹ = ((m : ℂ) - 1) / 2 := by
    have hd1 := congrArg (Polynomial.eval 1) (congrArg Polynomial.derivative hf); rw [(eval_derivs_geom_sum m).1, deriv_prod_X_sub_C, Polynomial.eval_finsetSum] at hd1
    have hterm : ∀ r ∈ I, (∏ j ∈ I.erase r, (Polynomial.X - Polynomial.C (ζ ^ j))).eval 1 = (m : ℂ) * (1 - ζ ^ r)⁻¹ := fun r hr => by rw [Polynomial.eval_prod]; have hne := (h1sub r hr).1; apply mul_left_cancel₀ hne; simpa [mul_left_comm, mul_inv_cancel₀ hne, hprod1] using Finset.mul_prod_erase I (fun j => 1 - ζ ^ j) hr
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hd1; exact mul_left_cancel₀ hmC (by rw [← hd1]; ring)
  have hS2 : (∑ r ∈ I, (1 - ζ ^ r)⁻¹) ^ 2 - ∑ r ∈ I, ((1 - ζ ^ r) ^ 2)⁻¹ = ((m : ℂ) - 1) * ((m : ℂ) - 2) / 3 := by
    have hd2 := congrArg (Polynomial.eval 1) (congrArg (fun p => Polynomial.derivative (Polynomial.derivative p)) hf); rw [(eval_derivs_geom_sum m).2, deriv_prod_X_sub_C, map_sum, Polynomial.eval_finsetSum] at hd2
    have hinner : ∀ r ∈ I, (Polynomial.derivative (∏ j ∈ I.erase r, (Polynomial.X - Polynomial.C (ζ ^ j)))).eval 1 = (m : ℂ) * ((1 - ζ ^ r)⁻¹ * ∑ s ∈ I.erase r, (1 - ζ ^ s)⁻¹) := fun r hr => by
      rw [deriv_prod_X_sub_C, Polynomial.eval_finsetSum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun s hs => ?_
      have hne_r := (h1sub r hr).1; have hne_s := (h1sub s (Finset.mem_of_mem_erase hs)).1; rw [Polynomial.eval_prod]
      have h1 := Finset.mul_prod_erase I (fun j => 1 - ζ ^ j) hr; rw [← Finset.mul_prod_erase (I.erase r) (fun j => 1 - ζ ^ j) hs, hprod1] at h1
      exact mul_left_cancel₀ (mul_ne_zero hne_r hne_s) (by simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C]; rw [mul_assoc, h1]; field_simp [hne_r, hne_s])
    rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum,
      show ∑ r ∈ I, (1 - ζ ^ r)⁻¹ * ∑ s ∈ I.erase r, (1 - ζ ^ s)⁻¹ = (∑ r ∈ I, (1 - ζ ^ r)⁻¹) ^ 2 - ∑ r ∈ I, ((1 - ζ ^ r) ^ 2)⁻¹ by
        rw [Finset.sum_congr rfl (show ∀ r ∈ I, (1 - ζ ^ r)⁻¹ * ∑ s ∈ I.erase r, (1 - ζ ^ s)⁻¹ = (1 - ζ ^ r)⁻¹ * (∑ s ∈ I, (1 - ζ ^ s)⁻¹) - ((1 - ζ ^ r) ^ 2)⁻¹ from fun r hr => by rw [Finset.sum_erase_eq_sub hr, mul_sub, ← mul_inv, ← sq]), Finset.sum_sub_distrib, ← Finset.sum_mul, sq]] at hd2
    exact mul_left_cancel₀ hmC (by rw [← hd2]; ring)
  have hsumC : ∑ r ∈ I, (1 : ℂ) / (4 * ((Real.sin (Real.pi * r / m) : ℂ) ^ 2)) = ((m : ℂ) ^ 2 - 1) / 12 := by
    rw [Finset.sum_congr rfl (show ∀ r ∈ I, (1 : ℂ) / (4 * ((Real.sin (Real.pi * r / m) : ℂ) ^ 2)) = (1 - ζ ^ r)⁻¹ - ((1 - ζ ^ r) ^ 2)⁻¹ from fun r hr => by rw [← (h1sub r hr).2]; field_simp [(h1sub r hr).1]; ring), Finset.sum_sub_distrib]
    linear_combination hS1 + hS2 - congrArg (· ^ 2) hS1
  have h4 : (4 : ℂ) * (∑ r ∈ I, (1 : ℂ) / (4 * ((Real.sin (Real.pi * r / m) : ℂ) ^ 2))) = ∑ r ∈ I, (1 : ℂ) / ((Real.sin (Real.pi * r / m) : ℂ) ^ 2) := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring
  exact Complex.ofReal_injective (by rw [show ((∑ r ∈ I, (1 : ℝ) / Real.sin (Real.pi * r / m) ^ 2 : ℝ) : ℂ) = ∑ r ∈ I, (1 : ℂ) / ((Real.sin (Real.pi * r / m) : ℂ) ^ 2) by rw [Complex.ofReal_sum]; exact Finset.sum_congr rfl fun r _ => by simp, ← h4, hsumC]; push_cast; ring)

/-- Abel-regularized equivariant Dirac series and closed-form `η`-invariant for `L(m; 1)`. -/
def lensSpace3DAbelSeries (m : ℕ) (t : ℝ) : ℂ := ((m : ℂ))⁻¹ * ∑ r ∈ Finset.range m, ∑' k : ℕ, s3DiracCharDiff k (2 * Real.pi * r / m) * (t : ℂ) ^ k
def lensSpace3DEta (m : ℕ) : ℝ := -((m : ℝ) ^ 2 - 1) / (6 * (m : ℝ))

/-- **All-`m` 3D Lens Space Dirac `η`-Invariant Theorem (Donnelly 1978, Bär 1996):** `η_Abel(L(m; 1)) = -(m² - 1) / (6m)` for all `m ≥ 2`. -/
theorem lensSpace3D_dirac_eta_exact (m : ℕ) (hm : 2 ≤ m) :
    Tendsto (lensSpace3DAbelSeries m) (nhdsWithin 1 (Set.Iio 1)) (nhds ((lensSpace3DEta m : ℝ) : ℂ)) := by
  rw [show lensSpace3DAbelSeries m = fun t : ℝ => ((m : ℂ))⁻¹ * ∑ r ∈ Finset.Ico 1 m, ∑' k : ℕ, s3DiracCharDiff k (2 * Real.pi * r / m) * (t : ℂ) ^ k from funext fun t => by
    unfold lensSpace3DAbelSeries
    rw [show Finset.range m = insert 0 (Finset.Ico 1 m) by ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega, Finset.sum_insert (by simp),
      show ∑' k : ℕ, s3DiracCharDiff k (2 * Real.pi * ((0 : ℕ) : ℝ) / (m : ℝ)) * (t : ℂ) ^ k = 0 by rw [show (fun k : ℕ => s3DiracCharDiff k (2 * Real.pi * ((0 : ℕ) : ℝ) / (m : ℝ)) * (t : ℂ) ^ k) = fun _ => 0 by ext k; simp [s3DiracCharDiff_zero], tsum_zero], zero_add]]
  have hsum := (tendsto_finsetSum (Finset.Ico 1 m) fun r hr => by
    rcases Finset.mem_Ico.mp hr with ⟨hr1, hrm⟩; have harg : (2 * Real.pi * r / m) / 2 = Real.pi * r / m := by ring
    have ht := tendsto_s3DiracCharDiff_abel (2 * Real.pi * r / m) (by rw [harg]; exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by positivity) ((div_lt_iff₀ (by positivity)).mpr (by nlinarith [Real.pi_pos, show (r : ℝ) < m by exact_mod_cast hrm])))); rwa [harg] at ht).const_mul ((m : ℂ))⁻¹
  rwa [show ((m : ℂ))⁻¹ * ∑ r ∈ Finset.Ico 1 m, (((-1 / (2 * Real.sin (Real.pi * r / m) ^ 2) : ℝ) : ℂ)) = ((lensSpace3DEta m : ℝ) : ℂ) by
    rw [← Complex.ofReal_sum, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul]; congr 1
    rw [show ∑ r ∈ Finset.Ico 1 m, (-1 / (2 * Real.sin (Real.pi * r / m) ^ 2)) = -(1 / 2) * ∑ r ∈ Finset.Ico 1 m, (1 / Real.sin (Real.pi * r / m) ^ 2) by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun r _ => by ring,
      sum_inv_sin_sq_eq m hm, lensSpace3DEta]; field_simp [Nat.cast_ne_zero.mpr (by omega : m ≠ 0)]; ring] at hsum
theorem lensSpace3D_dirac_eta_opposite_chirality (m : ℕ) (hm : 2 ≤ m) :
    Tendsto (fun t => -lensSpace3DAbelSeries m t) (nhdsWithin 1 (Set.Iio 1)) (nhds (((((m : ℝ) ^ 2 - 1) / (6 * (m : ℝ)) : ℝ) : ℂ))) := by
  have h := (lensSpace3D_dirac_eta_exact m hm).neg
  rwa [show -((lensSpace3DEta m : ℝ) : ℂ) = (((((m : ℝ) ^ 2 - 1) / (6 * (m : ℝ)) : ℝ) : ℂ)) by rw [← Complex.ofReal_neg]; congr 1; unfold lensSpace3DEta; ring] at h

/-! ## Part 4: `ℝℙ³ = L(2; 1)` (`η = ±1/4`) and Small-`m` Lens-Space Evaluations -/

theorem lensSpace3D_eta_rp3 : lensSpace3DEta 2 = -(1 / 4 : ℝ) := by unfold lensSpace3DEta; norm_num
def rp3OppositeSpinSeries (t : ℝ) : ℂ := (2 : ℂ)⁻¹ * ∑ r ∈ Finset.range 2, (-1 : ℂ) ^ r * ∑' k : ℕ, s3DiracCharDiff k (2 * Real.pi * r / 2) * (t : ℂ) ^ k
theorem rp3_opposite_spin_eta_exact : Tendsto rp3OppositeSpinSeries (nhdsWithin 1 (Set.Iio 1)) (nhds (((1 / 4 : ℝ) : ℂ))) := by
  rw [show rp3OppositeSpinSeries = fun t => -lensSpace3DAbelSeries 2 t from funext fun t => by unfold rp3OppositeSpinSeries lensSpace3DAbelSeries; simp [Finset.sum_range_succ, show ∑' k : ℕ, s3DiracCharDiff k 0 * (t : ℂ) ^ k = 0 by simp_rw [s3DiracCharDiff_zero, zero_mul, tsum_zero]]]
  have h := lensSpace3D_dirac_eta_opposite_chirality 2 (le_refl 2); rwa [show (((((2 : ℕ) : ℝ) ^ 2 - 1) / (6 * ((2 : ℕ) : ℝ)) : ℝ) : ℂ) = (((1 / 4 : ℝ) : ℂ)) by congr 1; norm_num] at h
theorem lensSpace3D_eta_small_values :
    lensSpace3DEta 3 = -(4 / 9 : ℝ) ∧ lensSpace3DEta 4 = -(5 / 8 : ℝ) ∧ lensSpace3DEta 5 = -(4 / 5 : ℝ) ∧ lensSpace3DEta 6 = -(35 / 36 : ℝ) := by unfold lensSpace3DEta; norm_num
theorem rp3_reduced_eta_values : lensSpace3DEta 2 / 2 = -(1 / 8 : ℝ) ∧ -(lensSpace3DEta 2) / 2 = (1 / 8 : ℝ) := by unfold lensSpace3DEta; norm_num

/-- Master theorem bundling the `Cl(4)` Dirac spectrum, exact rational Abel generating function,
all-`m` `L(m; 1)` `η`-invariant formula, and `ℝℙ³` / small-`m` evaluations. -/
theorem lens_space_3d_dirac_eta_master :
    (∀ μ ν : Fin 4, cliffordGamma μ * cliffordGamma ν + cliffordGamma ν * cliffordGamma μ = (if μ = ν then (2 : ℂ) else 0) • (1 : Matrix (Fin 4) (Fin 4) ℂ)) ∧
    (∀ k : ℕ, Module.finrank ℂ (LinearMap.ker (diracPlus k)) = (k + 1) * (k + 2) ∧ Module.finrank ℂ (LinearMap.ker (diracMinus k)) = (k + 1) * (k + 2)) ∧
    (∀ θ : ℝ, ∀ t : ℝ, |t| < 1 → HasSum (fun k : ℕ => s3DiracCharDiff k θ * (t : ℂ) ^ k) (s3EtaRatFn θ t)) ∧
    (∀ m : ℕ, 2 ≤ m → Tendsto (lensSpace3DAbelSeries m) (nhdsWithin 1 (Set.Iio 1)) (nhds ((lensSpace3DEta m : ℝ) : ℂ))) ∧
    (lensSpace3DEta 2 = -(1 / 4 : ℝ)) ∧ (Tendsto rp3OppositeSpinSeries (nhdsWithin 1 (Set.Iio 1)) (nhds (((1 / 4 : ℝ) : ℂ)))) ∧
    (lensSpace3DEta 3 = -(4 / 9 : ℝ) ∧ lensSpace3DEta 4 = -(5 / 8 : ℝ) ∧ lensSpace3DEta 5 = -(4 / 5 : ℝ) ∧ lensSpace3DEta 6 = -(35 / 36 : ℝ)) :=
  ⟨cliffordGamma_anticomm, fun k => ⟨finrank_ker_diracPlus k, finrank_ker_diracMinus k⟩, fun θ _ ht => hasSum_s3DiracCharDiff θ ht,
   lensSpace3D_dirac_eta_exact, lensSpace3D_eta_rp3, rp3_opposite_spin_eta_exact, lensSpace3D_eta_small_values⟩

example :
    Module.finrank ℂ (LinearMap.ker (diracPlus 0)) = 2 ∧ Module.finrank ℂ (LinearMap.ker (diracPlus 1)) = 6 ∧
    Module.finrank ℂ (LinearMap.ker (diracPlus 2)) = 12 ∧ lensSpace3DEta 2 = -(1 / 4 : ℝ) ∧
    lensSpace3DEta 3 = -(4 / 9 : ℝ) ∧ lensSpace3DEta 4 = -(5 / 8 : ℝ) :=
  ⟨finrank_ker_diracPlus 0, finrank_ker_diracPlus 1, finrank_ker_diracPlus 2, lensSpace3D_eta_rp3,
   lensSpace3D_eta_small_values.1, lensSpace3D_eta_small_values.2.1⟩

end EverythingIsALie.Topology.LensSpace3DDiracEta
