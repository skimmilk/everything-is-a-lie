/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.CompactLie.Classical.SUNHaarWeylIntegration
import SymmetryPhysics.LatticeGauge.SUN.D4CoupledAreaLaw
import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.ZNCharactersAndGeometry

/-!
# Hilbert–Schmidt Geometry, Center Sectors, Charge Conjugation, and Flat Non-Central Matrices on `CompactSU N`

Provides the metric and algebraic primitives on `CompactSU N` (`N ≥ 2`) for 4D finite-temperature
`SU(N)` Wilson lattice gauge theory:
1. **Hilbert–Schmidt Distance (`hsDistSq`, `hsDist`):** exact Wilson-action identity
   `hsDistSq N U V = 2 * (N - suNReTr N (U * V⁻¹))`, bi-invariance, triangle inequality,
   submultiplicativity along ordered paths, and trace Cauchy–Schwarz bound.
2. **Exact `ℤ_N` Center Subgroup & Sector Neighborhoods (`suNCenterElem`, `centerDist`,
   `sectorRadius1`, `sectorRadius2`, `sectorBall`, `badRegion`):** disjointness of the `N`
   center neighborhoods, conjugation invariance, center-shift covariance, and lower bounds
   `Re(ω^{-k} (1/N) Tr g) ≥ 7/8` and `Re((1/N) Tr g · conj((1/N) Tr h)) ≥ 3/4` on `sectorBall`.
3. **Entrywise Charge Conjugation (`suNConj`):** measure-preserving automorphism of `CompactSU N`
   reversing center sectors while preserving the Wilson plaquette action.
4. **Explicit Flat Non-Central Element (`suNFlatNoncentral`):** diagonal `W₀ ∈ CompactSU N`
   (`N ≥ 2`) with `Tr W₀ = 0` and `hsDistSq N W₀ (ω_k I_N) = 2 N`, hence `W₀ ∈ badRegion`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUND4Coupled
open SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
open MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

/-! ### 1. Hilbert–Schmidt Distance on `CompactSU N` -/

/-- Squared Hilbert–Schmidt distance `∑_{i,j} ‖U_{ij} - V_{ij}‖²` on `CompactSU N`. -/
def hsDistSq (N : ℕ) (U V : CompactSU N) : ℝ := ∑ i : Fin N, ∑ j : Fin N, ‖U.1 i j - V.1 i j‖ ^ 2
/-- Hilbert–Schmidt distance `√(hsDistSq N U V)` on `CompactSU N`. -/
def hsDist (N : ℕ) (U V : CompactSU N) : ℝ := Real.sqrt (hsDistSq N U V)
lemma hsDistSq_nonneg (N : ℕ) (U V : CompactSU N) : 0 ≤ hsDistSq N U V :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
lemma hsDist_nonneg (N : ℕ) (U V : CompactSU N) : 0 ≤ hsDist N U V := Real.sqrt_nonneg _
lemma hsDist_sq (N : ℕ) (U V : CompactSU N) : (hsDist N U V) ^ 2 = hsDistSq N U V :=
  Real.sq_sqrt (hsDistSq_nonneg N U V)
lemma hsDistSq_self (N : ℕ) (U : CompactSU N) : hsDistSq N U U = 0 := by simp [hsDistSq]
lemma hsDist_self (N : ℕ) (U : CompactSU N) : hsDist N U U = 0 := by simp [hsDist, hsDistSq_self]
lemma hsDistSq_symm (N : ℕ) (U V : CompactSU N) : hsDistSq N U V = hsDistSq N V U :=
  Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by rw [norm_sub_rev]
lemma hsDist_symm (N : ℕ) (U V : CompactSU N) : hsDist N U V = hsDist N V U := by
  unfold hsDist; rw [hsDistSq_symm]
lemma continuous_hsDistSq (N : ℕ) : Continuous (fun p : CompactSU N × CompactSU N => hsDistSq N p.1 p.2) :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_norm.comp (((continuous_suN_entry N i j).comp continuous_fst).sub
      ((continuous_suN_entry N i j).comp continuous_snd))).pow 2
lemma continuous_hsDist (N : ℕ) : Continuous (fun p : CompactSU N × CompactSU N => hsDist N p.1 p.2) :=
  Real.continuous_sqrt.comp (continuous_hsDistSq N)
lemma continuous_hsDist_right (N : ℕ) (V : CompactSU N) : Continuous (fun U : CompactSU N => hsDist N U V) :=
  Real.continuous_sqrt.comp <| continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    (continuous_norm.comp ((continuous_suN_entry N i j).sub continuous_const)).pow 2

lemma hsDistSq_eq_zero_iff (N : ℕ) (U V : CompactSU N) : hsDistSq N U V = 0 ↔ U = V := by
  constructor
  · intro h; apply Subtype.ext; ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => sq_nonneg _).mp h i (Finset.mem_univ i)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hi j (Finset.mem_univ j)
    exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hj))
  · rintro rfl; exact hsDistSq_self N U

lemma hsDist_eq_zero_iff (N : ℕ) (U V : CompactSU N) : hsDist N U V = 0 ↔ U = V := by
  rw [hsDist, Real.sqrt_eq_zero (hsDistSq_nonneg N U V), hsDistSq_eq_zero_iff]

private lemma sum_norm_sq_suN (N : ℕ) (U : CompactSU N) :
    ∑ i : Fin N, ∑ j : Fin N, ‖U.1 i j‖ ^ 2 = (N : ℝ) := by
  have hrow : ∀ i : Fin N, ∑ j : Fin N, ‖U.1 i j‖ ^ 2 = 1 := fun i => by
    have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp
      (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1) i) i
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h1
    have hre := congrArg Complex.re h1
    simp only [Complex.re_sum, Complex.one_re] at hre
    rw [← hre]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  simp [hrow]

/-- **Exact Wilson-Action / Hilbert–Schmidt Identity on `CompactSU N`:**
`hsDistSq N U V = 2 * (N - Re Tr(U V⁻¹))`. -/
theorem hsDistSq_eq_two_mul_sub_suNReTr (N : ℕ) (U V : CompactSU N) :
    hsDistSq N U V = 2 * ((N : ℝ) - suNReTr N (U * V⁻¹)) := by
  unfold hsDistSq
  have hterm : ∀ i j : Fin N,
      ‖U.1 i j - V.1 i j‖ ^ 2 = ‖U.1 i j‖ ^ 2 + ‖V.1 i j‖ ^ 2 -
        2 * ((U.1 i j).re * (V.1 i j).re + (U.1 i j).im * (V.1 i j).im) := fun i j => by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.sq_norm,
      Complex.normSq_apply, Complex.normSq_apply, Complex.normSq_apply,
      Complex.sub_re, Complex.sub_im]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [sum_norm_sq_suN N U, sum_norm_sq_suN N V, ← suNReTr_mul_inv_eq_inner N U V]; ring

/-- Exact distance-to-identity Wilson penalty identity: `hsDistSq N U 1 = 2 * (N - Re Tr U)`. -/
theorem hsDistSq_one (N : ℕ) (U : CompactSU N) :
    hsDistSq N U 1 = 2 * ((N : ℝ) - suNReTr N U) := by
  simpa using hsDistSq_eq_two_mul_sub_suNReTr N U 1

lemma hsDistSq_mul_left (N : ℕ) (A U V : CompactSU N) : hsDistSq N (A * U) (A * V) = hsDistSq N U V := by
  rw [hsDistSq_eq_two_mul_sub_suNReTr, hsDistSq_eq_two_mul_sub_suNReTr,
    show (A * U) * (A * V)⁻¹ = A * (U * V⁻¹) * A⁻¹ by group, suNReTr_conj]
lemma hsDistSq_mul_right (N : ℕ) (B U V : CompactSU N) : hsDistSq N (U * B) (V * B) = hsDistSq N U V := by
  rw [hsDistSq_eq_two_mul_sub_suNReTr, hsDistSq_eq_two_mul_sub_suNReTr, show (U * B) * (V * B)⁻¹ = U * V⁻¹ by group]
lemma hsDistSq_inv (N : ℕ) (U V : CompactSU N) : hsDistSq N U⁻¹ V⁻¹ = hsDistSq N U V := by
  rw [hsDistSq_eq_two_mul_sub_suNReTr, hsDistSq_eq_two_mul_sub_suNReTr, inv_inv,
    ← suNReTr_inv N (U⁻¹ * V), mul_inv_rev, inv_inv,
    show V⁻¹ * U = V⁻¹ * (U * V⁻¹) * (V⁻¹)⁻¹ by group, suNReTr_conj]
lemma hsDistSq_conj (N : ℕ) (A U V : CompactSU N) : hsDistSq N (A * U * A⁻¹) (A * V * A⁻¹) = hsDistSq N U V := by
  rw [hsDistSq_mul_right, hsDistSq_mul_left]
lemma hsDist_mul_left (N : ℕ) (A U V : CompactSU N) : hsDist N (A * U) (A * V) = hsDist N U V := by
  unfold hsDist; rw [hsDistSq_mul_left]
lemma hsDist_mul_right (N : ℕ) (B U V : CompactSU N) : hsDist N (U * B) (V * B) = hsDist N U V := by
  unfold hsDist; rw [hsDistSq_mul_right]
lemma hsDist_inv (N : ℕ) (U V : CompactSU N) : hsDist N U⁻¹ V⁻¹ = hsDist N U V := by
  unfold hsDist; rw [hsDistSq_inv]
lemma hsDist_conj (N : ℕ) (A U V : CompactSU N) : hsDist N (A * U * A⁻¹) (A * V * A⁻¹) = hsDist N U V := by
  unfold hsDist; rw [hsDistSq_conj]
lemma hsDist_inv_one (N : ℕ) (U : CompactSU N) : hsDist N U⁻¹ 1 = hsDist N U 1 := by
  have h := hsDist_inv N U 1; rwa [inv_one] at h

/-- Triangle inequality for the Hilbert–Schmidt distance on `CompactSU N`. -/
theorem hsDist_triangle (N : ℕ) (U V W : CompactSU N) :
    hsDist N U W ≤ hsDist N U V + hsDist N V W := by
  let a : Fin N × Fin N → ℝ := fun p => ‖U.1 p.1 p.2 - V.1 p.1 p.2‖
  let b : Fin N × Fin N → ℝ := fun p => ‖V.1 p.1 p.2 - W.1 p.1 p.2‖
  have hsq : hsDistSq N U W ≤ (hsDist N U V + hsDist N V W) ^ 2 := by
    have h1 : hsDistSq N U W ≤ ∑ p : Fin N × Fin N, (a p + b p) ^ 2 := by
      rw [hsDistSq, ← Fintype.sum_prod_type']
      refine Finset.sum_le_sum fun p _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      simpa [a, b] using norm_sub_le_norm_sub_add_norm_sub (U.1 p.1 p.2) (V.1 p.1 p.2) (W.1 p.1 p.2)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N × Fin N)) a b
    have hA : ∑ p : Fin N × Fin N, a p ^ 2 = hsDistSq N U V := by rw [hsDistSq, ← Fintype.sum_prod_type']
    have hB : ∑ p : Fin N × Fin N, b p ^ 2 = hsDistSq N V W := by rw [hsDistSq, ← Fintype.sum_prod_type']
    have hAB : ∑ p : Fin N × Fin N, a p * b p ≤ hsDist N U V * hsDist N V W := by
      have hnn := mul_nonneg (hsDist_nonneg N U V) (hsDist_nonneg N V W)
      rw [← Real.sqrt_sq hnn, mul_pow, hsDist_sq, hsDist_sq]
      exact Real.le_sqrt_of_sq_le (by rwa [hA, hB] at hcs)
    have hexp : ∑ p : Fin N × Fin N, (a p + b p) ^ 2 =
        hsDistSq N U V + 2 * (∑ p : Fin N × Fin N, a p * b p) + hsDistSq N V W := by
      simp_rw [add_sq]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hA, hB]
      have h2 : ∑ p : Fin N × Fin N, 2 * a p * b p = 2 * ∑ p : Fin N × Fin N, a p * b p := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      linarith
    rw [add_sq, hsDist_sq, hsDist_sq]; linarith
  exact Real.sqrt_le_iff.mpr ⟨add_nonneg (hsDist_nonneg _ _ _) (hsDist_nonneg _ _ _), hsq⟩

/-- Submultiplicativity of Hilbert–Schmidt distance from the identity. -/
theorem hsDist_mul_one_le (N : ℕ) (U V : CompactSU N) :
    hsDist N (U * V) 1 ≤ hsDist N U 1 + hsDist N V 1 := by
  calc hsDist N (U * V) 1
      ≤ hsDist N (U * V) U + hsDist N U 1 := hsDist_triangle N (U * V) U 1
    _ = hsDist N V 1 + hsDist N U 1 := by
        rw [show hsDist N (U * V) U = hsDist N (U * V) (U * 1) by rw [mul_one], hsDist_mul_left]
    _ = hsDist N U 1 + hsDist N V 1 := add_comm _ _

/-- Submultiplicativity of Hilbert–Schmidt distance from `1` along any ordered product `prodPath`. -/
theorem hsDist_prodPath_one_le {N : ℕ} : ∀ {n : ℕ} (f : Fin n → CompactSU N),
    hsDist N (prodPath f) 1 ≤ ∑ i : Fin n, hsDist N (f i) 1
  | 0, _ => by simp [prodPath_zero, hsDist_self]
  | n + 1, f => by
    rw [prodPath_succ, Fin.sum_univ_succ]
    exact (hsDist_mul_one_le N (f 0) _).trans
      (add_le_add_right (hsDist_prodPath_one_le (fun i : Fin n => f i.succ)) _)

/-- Cauchy–Schwarz control of the normalized trace by the Hilbert–Schmidt distance. -/
theorem norm_normTrace_sub_le_hsDist {N : ℕ} (hN : 1 ≤ N) (U V : CompactSU N) :
    ‖((1 : ℂ) / (N : ℂ)) * U.1.trace - ((1 : ℂ) / (N : ℂ)) * V.1.trace‖ ≤
      hsDist N U V / Real.sqrt (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsqPos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hNpos
  have htr : ‖U.1.trace - V.1.trace‖ ≤ Real.sqrt (N : ℝ) * hsDist N U V := by
    have h1 : ‖U.1.trace - V.1.trace‖ ≤ ∑ i : Fin N, ‖U.1 i i - V.1 i i‖ := by
      simp only [Matrix.trace, Matrix.diag, ← Finset.sum_sub_distrib]; exact norm_sum_le _ _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin N))
      (fun _ => (1 : ℝ)) (fun i => ‖U.1 i i - V.1 i i‖)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one] at hcs
    have hdiag : ∑ i : Fin N, ‖U.1 i i - V.1 i i‖ ^ 2 ≤ hsDistSq N U V :=
      Finset.sum_le_sum fun i _ =>
        Finset.single_le_sum (fun j _ => sq_nonneg ‖U.1 i j - V.1 i j‖) (Finset.mem_univ i)
    have hsq : (∑ i : Fin N, ‖U.1 i i - V.1 i i‖) ^ 2 ≤ (Real.sqrt (N : ℝ) * hsDist N U V) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hNpos.le, hsDist_sq]
      exact hcs.trans (mul_le_mul_of_nonneg_left hdiag hNpos.le)
    refine h1.trans ?_
    nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin N)))
        (f := fun i => ‖U.1 i i - V.1 i i‖) (fun _ _ => norm_nonneg _),
      mul_nonneg hsqPos.le (hsDist_nonneg N U V)]
  rw [← mul_sub, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  calc (1 / (N : ℝ)) * ‖U.1.trace - V.1.trace‖
      ≤ (1 / (N : ℝ)) * (Real.sqrt (N : ℝ) * hsDist N U V) :=
        mul_le_mul_of_nonneg_left htr (by positivity)
    _ = hsDist N U V / Real.sqrt (N : ℝ) := by
        have hsq : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hNpos.le
        field_simp [hNpos.ne', hsqPos.ne']; rw [hsq]

/-! ### 2. Exact `ℤ_N` Center Subgroup and Disjoint Center Sector Neighborhoods -/

lemma znChar_pow_N (N : ℕ) [NeZero N] (k : ZMod N) : (znChar N k) ^ N = 1 := by
  have hk : (k.val : ZMod N) = k := ZMod.natCast_zmod_val k
  rw [← hk, znChar_eq_exp_nat, ← Complex.exp_nat_mul]
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  rw [show (N : ℂ) * (Complex.I * ((2 * Real.pi * (k.val : ℝ) / (N : ℝ) : ℝ) : ℂ)) =
      (k.val : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hN0]]
  exact Complex.exp_nat_mul_two_pi_mul_I k.val

/-- The `k`-th `ℤ_N` center element `ω^k I_N ∈ Z(CompactSU N)` (`k : ZMod N`). -/
def suNCenterElem (N : ℕ) [NeZero N] (k : ZMod N) : CompactSU N :=
  ⟨znChar N k • (1 : Matrix (Fin N) (Fin N) ℂ), by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · simp only [star_smul, star_one, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul]
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_znChar]; simp
    · rw [Matrix.det_smul, Fintype.card_fin, Matrix.det_one, mul_one, znChar_pow_N]⟩

lemma suNCenterElem_val (N : ℕ) [NeZero N] (k : ZMod N) :
    (suNCenterElem N k).1 = znChar N k • (1 : Matrix (Fin N) (Fin N) ℂ) := rfl

lemma suNCenterElem_zero (N : ℕ) [NeZero N] : suNCenterElem N 0 = 1 :=
  Subtype.ext (by simp [suNCenterElem_val, znChar_zero])

lemma suNCenterElem_add (N : ℕ) [NeZero N] (j k : ZMod N) :
    suNCenterElem N (j + k) = suNCenterElem N j * suNCenterElem N k := by
  apply Subtype.ext
  change (suNCenterElem N (j + k)).1 = (suNCenterElem N j).1 * (suNCenterElem N k).1
  simp only [suNCenterElem_val, znChar_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    smul_smul, mul_comm]

lemma suNCenterElem_neg (N : ℕ) [NeZero N] (k : ZMod N) :
    suNCenterElem N (-k) = (suNCenterElem N k)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← suNCenterElem_add, neg_add_cancel, suNCenterElem_zero])

lemma suNCenterElem_mem_center (N : ℕ) [NeZero N] (k : ZMod N) (g : CompactSU N) :
    suNCenterElem N k * g = g * suNCenterElem N k :=
  Subtype.ext (by change (suNCenterElem N k).1 * g.1 = g.1 * (suNCenterElem N k).1; simp [suNCenterElem_val])

lemma suNCenterElem_trace_mul (N : ℕ) [NeZero N] (k : ZMod N) (g : CompactSU N) :
    (suNCenterElem N k * g).1.trace = znChar N k * g.1.trace := by
  change ((suNCenterElem N k).1 * g.1).trace = _
  rw [suNCenterElem_val, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul]

lemma suNReTr_suNCenterElem (N : ℕ) [NeZero N] (k : ZMod N) :
    suNReTr N (suNCenterElem N k) = (N : ℝ) * znCos N k := by
  rw [suNReTr_eq_sum_diag]; simp [suNCenterElem_val, znChar_re]

/-- Exact minimal Hilbert–Schmidt separation between distinct `ℤ_N` center elements of `SU(N)`. -/
def centerDist (N : ℕ) : ℝ :=
  Real.sqrt (2 * (N : ℝ) * (1 - Real.cos (2 * Real.pi / (N : ℝ))))

lemma centerDist_sq {N : ℕ} (hN : 2 ≤ N) :
    (centerDist N) ^ 2 = 2 * (N : ℝ) * (1 - Real.cos (2 * Real.pi / (N : ℝ))) :=
  Real.sq_sqrt (mul_nonneg (by positivity) (one_sub_cos_two_pi_div_pos hN).le)

lemma centerDist_pos {N : ℕ} (hN : 2 ≤ N) : 0 < centerDist N :=
  Real.sqrt_pos.mpr (mul_pos (by positivity) (one_sub_cos_two_pi_div_pos hN))

lemma centerDist_sq_le {N : ℕ} (hN : 2 ≤ N) : (centerDist N) ^ 2 ≤ 4 * (N : ℝ) := by
  rw [centerDist_sq hN]
  nlinarith [Real.neg_one_le_cos (2 * Real.pi / (N : ℝ)), Nat.cast_nonneg (α := ℝ) N]

/-- Any two distinct `ℤ_N` center elements of `CompactSU N` are separated by at least
`centerDist N` in Hilbert–Schmidt distance. -/
theorem centerDist_le_hsDist_centerElem {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {j k : ZMod N} (hne : j ≠ k) :
    centerDist N ≤ hsDist N (suNCenterElem N j) (suNCenterElem N k) := by
  unfold centerDist hsDist; refine Real.sqrt_le_sqrt ?_
  rw [hsDistSq_eq_two_mul_sub_suNReTr, ← suNCenterElem_neg, ← suNCenterElem_add,
    ← sub_eq_add_neg, suNReTr_suNCenterElem]
  have hcos := znCos_le_cos_two_pi_div hN (sub_ne_zero.mpr hne)
  nlinarith [Nat.cast_nonneg (α := ℝ) N]

/-- Outer center-sector radius `ε₁(N) = centerDist N / 16`. -/
def sectorRadius1 (N : ℕ) : ℝ := centerDist N / 16
/-- Inner center-sector radius `ε₂(N) = centerDist N / 32`. -/
def sectorRadius2 (N : ℕ) : ℝ := centerDist N / 32

lemma sectorRadius1_pos {N : ℕ} (hN : 2 ≤ N) : 0 < sectorRadius1 N :=
  div_pos (centerDist_pos hN) (by norm_num)
lemma sectorRadius2_pos {N : ℕ} (hN : 2 ≤ N) : 0 < sectorRadius2 N :=
  div_pos (centerDist_pos hN) (by norm_num)
lemma sectorRadius1_eq_two_mul {N : ℕ} : sectorRadius1 N = 2 * sectorRadius2 N := by
  unfold sectorRadius1 sectorRadius2; ring

/-- Open Hilbert–Schmidt ball `B_k(ε) = { g ∈ SU(N) | hsDist N g (ω^k I_N) < ε }`. -/
def sectorBall (N : ℕ) [NeZero N] (ε : ℝ) (k : ZMod N) : Set (CompactSU N) :=
  { g : CompactSU N | hsDist N g (suNCenterElem N k) < ε }

/-- Closed bad complement `B_bad(ε) = { g ∈ SU(N) | ∀ k, ε ≤ hsDist N g (ω^k I_N) }`. -/
def badRegion (N : ℕ) [NeZero N] (ε : ℝ) : Set (CompactSU N) :=
  { g : CompactSU N | ∀ k : ZMod N, ε ≤ hsDist N g (suNCenterElem N k) }

lemma isOpen_sectorBall (N : ℕ) [NeZero N] (ε : ℝ) (k : ZMod N) : IsOpen (sectorBall N ε k) :=
  isOpen_lt (continuous_hsDist_right N (suNCenterElem N k)) continuous_const

lemma isClosed_badRegion (N : ℕ) [NeZero N] (ε : ℝ) : IsClosed (badRegion N ε) := by
  rw [show badRegion N ε = ⋂ k : ZMod N, { g : CompactSU N | ε ≤ hsDist N g (suNCenterElem N k) } by
    ext g; simp [badRegion]]
  exact isClosed_iInter fun k => isClosed_le continuous_const (continuous_hsDist_right N (suNCenterElem N k))

lemma sectorBall_conj_invariant (N : ℕ) [NeZero N] (ε : ℝ) (k : ZMod N) (h g : CompactSU N) :
    h * g * h⁻¹ ∈ sectorBall N ε k ↔ g ∈ sectorBall N ε k := by
  change hsDist N (h * g * h⁻¹) (suNCenterElem N k) < ε ↔ hsDist N g (suNCenterElem N k) < ε
  have hc : h * suNCenterElem N k * h⁻¹ = suNCenterElem N k := by
    rw [← suNCenterElem_mem_center, mul_assoc, mul_inv_cancel, mul_one]
  conv_lhs => rw [← hc, hsDist_conj]

lemma badRegion_conj_invariant (N : ℕ) [NeZero N] (ε : ℝ) (h g : CompactSU N) :
    h * g * h⁻¹ ∈ badRegion N ε ↔ g ∈ badRegion N ε := by
  refine forall_congr' fun k => ?_
  have hc : h * suNCenterElem N k * h⁻¹ = suNCenterElem N k := by
    rw [← suNCenterElem_mem_center, mul_assoc, mul_inv_cancel, mul_one]
  conv_lhs => rw [← hc, hsDist_conj]

lemma sectorBall_center_mul (N : ℕ) [NeZero N] (ε : ℝ) (j k : ZMod N) (g : CompactSU N) :
    suNCenterElem N j * g ∈ sectorBall N ε (j + k) ↔ g ∈ sectorBall N ε k := by
  change hsDist N (suNCenterElem N j * g) (suNCenterElem N (j + k)) < ε ↔ _
  rw [suNCenterElem_add, hsDist_mul_left]; rfl

lemma badRegion_center_mul (N : ℕ) [NeZero N] (ε : ℝ) (j : ZMod N) (g : CompactSU N) :
    suNCenterElem N j * g ∈ badRegion N ε ↔ g ∈ badRegion N ε := by
  constructor
  · intro h k; simpa [suNCenterElem_add, hsDist_mul_left] using h (j + k)
  · intro h k
    have hk : k = j + (k - j) := by ring
    change ε ≤ hsDist N (suNCenterElem N j * g) (suNCenterElem N k)
    rw [hk, suNCenterElem_add, hsDist_mul_left]; exact h (k - j)

lemma sectorBall_disjoint {N : ℕ} [NeZero N] (hN : 2 ≤ N) {ε : ℝ}
    (hε : 2 * ε ≤ centerDist N) {j k : ZMod N} (hne : j ≠ k) :
    Disjoint (sectorBall N ε j) (sectorBall N ε k) := by
  rw [Set.disjoint_left]; intro g hj hk
  have hj' : hsDist N g (suNCenterElem N j) < ε := hj
  have hk' : hsDist N g (suNCenterElem N k) < ε := hk
  have hsep := centerDist_le_hsDist_centerElem hN hne
  have htri := hsDist_triangle N (suNCenterElem N j) g (suNCenterElem N k)
  rw [hsDist_symm N (suNCenterElem N j) g] at htri
  linarith

lemma sectorBall_disjoint_radius1 {N : ℕ} [NeZero N] (hN : 2 ≤ N) {j k : ZMod N} (hne : j ≠ k) :
    Disjoint (sectorBall N (sectorRadius1 N) j) (sectorBall N (sectorRadius1 N) k) :=
  sectorBall_disjoint hN (by unfold sectorRadius1; linarith [centerDist_pos hN]) hne

lemma hsDist_gt_of_mem_sectorBall_and_not_two_mul {N : ℕ} [NeZero N] (ε : ℝ) (k : ZMod N)
    {g h : CompactSU N} (hg : g ∈ sectorBall N ε k) (hh : h ∉ sectorBall N (2 * ε) k) :
    ε < hsDist N g h := by
  have hg' : hsDist N g (suNCenterElem N k) < ε := hg
  have hh' : 2 * ε ≤ hsDist N h (suNCenterElem N k) := not_lt.mp hh
  have htri := hsDist_triangle N h g (suNCenterElem N k)
  rw [hsDist_symm N h g] at htri; linarith

/-- On `sectorBall N (sectorRadius1 N) k`, the rotated normalized trace has real part `≥ 7/8`. -/
theorem re_center_conj_normTrace_ge_on_sectorBall1 {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (k : ZMod N) {g : CompactSU N} (hg : g ∈ sectorBall N (sectorRadius1 N) k) :
    (7 / 8 : ℝ) ≤ (starRingEnd ℂ (znChar N k) * (((1 : ℂ) / (N : ℂ)) * g.1.trace)).re := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hval : (starRingEnd ℂ (znChar N k) * (((1 : ℂ) / (N : ℂ)) * g.1.trace)).re =
      1 - hsDistSq N g (suNCenterElem N k) / (2 * (N : ℝ)) := by
    have hmul : starRingEnd ℂ (znChar N k) * (((1 : ℂ) / (N : ℂ)) * g.1.trace) =
        ((1 : ℂ) / (N : ℂ)) * ((suNCenterElem N k)⁻¹ * g).1.trace := by
      rw [← suNCenterElem_neg, suNCenterElem_trace_mul, znChar_neg]; ring
    rw [hmul, show ((1 : ℂ) / (N : ℂ)) = (((1 / (N : ℝ) : ℝ) : ℂ)) by push_cast; rfl,
      Complex.re_ofReal_mul]
    have htr : (((suNCenterElem N k)⁻¹ * g).1.trace).re = suNReTr N (g * (suNCenterElem N k)⁻¹) := by
      rw [← suNReTr, ← suNCenterElem_neg, suNCenterElem_mem_center]
    rw [htr, hsDistSq_eq_two_mul_sub_suNReTr]; field_simp [hNpos.ne']; ring
  rw [hval]
  have hsq : hsDistSq N g (suNCenterElem N k) ≤ (sectorRadius1 N) ^ 2 := by
    rw [← hsDist_sq]; exact pow_le_pow_left₀ (hsDist_nonneg _ _ _) (le_of_lt hg) 2
  have hrad : (sectorRadius1 N) ^ 2 ≤ (N : ℝ) / 64 := by
    unfold sectorRadius1; linarith [centerDist_sq_le hN, show (centerDist N / 16) ^ 2 = (centerDist N) ^ 2 / 256 by ring]
  have hdiv : hsDistSq N g (suNCenterElem N k) / (2 * (N : ℝ)) ≤ 1 / 128 := by
    rw [div_le_iff₀ (by positivity)]; linarith
  linarith

/-- If `g, h ∈ sectorBall N (sectorRadius1 N) k`, then `Re(((1/N) Tr g) · conj((1/N) Tr h)) ≥ 3/4`. -/
theorem re_normTrace_mul_conj_ge_on_sectorBall1 {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    (k : ZMod N) {g h : CompactSU N}
    (hg : g ∈ sectorBall N (sectorRadius1 N) k) (hh : h ∈ sectorBall N (sectorRadius1 N) k) :
    (3 / 4 : ℝ) ≤
      ((((1 : ℂ) / (N : ℂ)) * g.1.trace) * starRingEnd ℂ (((1 : ℂ) / (N : ℂ)) * h.1.trace)).re := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hbound : ∀ u : CompactSU N, u ∈ sectorBall N (sectorRadius1 N) k →
      ‖((1 : ℂ) / (N : ℂ)) * u.1.trace - znChar N k‖ ≤ 1 / 8 := fun u hu => by
    have htrK : ((1 : ℂ) / (N : ℂ)) * (suNCenterElem N k).1.trace = znChar N k := by
      have h1 := suNCenterElem_trace_mul N k 1; rw [mul_one] at h1
      have htr1 : (1 : CompactSU N).1.trace = (N : ℂ) := by
        change (1 : Matrix (Fin N) (Fin N) ℂ).trace = (N : ℂ); simp [Matrix.trace]
      rw [h1, htr1]; field_simp [(Nat.cast_ne_zero.mpr (by omega : N ≠ 0) : (N : ℂ) ≠ 0)]
    rw [← htrK]
    refine (norm_normTrace_sub_le_hsDist (by omega) u (suNCenterElem N k)).trans ?_
    rw [div_le_iff₀ (Real.sqrt_pos.mpr hNpos)]
    have h1 : centerDist N ≤ 2 * Real.sqrt (N : ℝ) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 2 * Real.sqrt (N : ℝ)), mul_pow, Real.sq_sqrt hNpos.le]
      exact Real.sqrt_le_sqrt (by nlinarith [Real.neg_one_le_cos (2 * Real.pi / (N : ℝ)), hNpos])
    have hrad : sectorRadius1 N ≤ (1 / 8 : ℝ) * Real.sqrt (N : ℝ) := by unfold sectorRadius1; linarith
    exact le_trans (le_of_lt hu) hrad
  set pg : ℂ := ((1 : ℂ) / (N : ℂ)) * g.1.trace
  set ph : ℂ := ((1 : ℂ) / (N : ℂ)) * h.1.trace
  set ω : ℂ := znChar N k
  have hpg1 : ‖pg‖ ≤ 1 := by
    simp only [pg, norm_mul, norm_div, norm_one, Complex.norm_natCast]
    have htr : ‖g.1.trace‖ ≤ (N : ℝ) := by
      rw [Matrix.trace]
      exact (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => norm_suN_entry_le_one N g i i).trans_eq (by simp))
    exact (mul_le_mul_of_nonneg_left htr (by positivity)).trans_eq (one_div_mul_cancel hNpos.ne')
  have hdiff : ‖pg * starRingEnd ℂ ph - 1‖ ≤ 1 / 4 := by
    have hω : ω * starRingEnd ℂ ω = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_znChar]; simp
    have hdecomp : pg * starRingEnd ℂ ph - 1 =
        pg * starRingEnd ℂ (ph - ω) + (pg - ω) * starRingEnd ℂ ω := by
      rw [map_sub]; calc pg * starRingEnd ℂ ph - 1
          = pg * starRingEnd ℂ ph - ω * starRingEnd ℂ ω := by rw [hω]
        _ = pg * (starRingEnd ℂ ph - starRingEnd ℂ ω) + (pg - ω) * starRingEnd ℂ ω := by ring
    rw [hdecomp]
    calc ‖pg * starRingEnd ℂ (ph - ω) + (pg - ω) * starRingEnd ℂ ω‖
        ≤ ‖pg * starRingEnd ℂ (ph - ω)‖ + ‖(pg - ω) * starRingEnd ℂ ω‖ := norm_add_le _ _
      _ = ‖pg‖ * ‖ph - ω‖ + ‖pg - ω‖ * ‖ω‖ := by
          rw [norm_mul pg, norm_mul (pg - ω), Complex.norm_conj, Complex.norm_conj]
      _ ≤ 1 * (1 / 8) + (1 / 8) * 1 := by
          rw [norm_znChar]
          exact add_le_add (mul_le_mul hpg1 (hbound h hh) (norm_nonneg _) zero_le_one)
            (mul_le_mul_of_nonneg_right (hbound g hg) zero_le_one)
      _ = 1 / 4 := by norm_num
  have hre : |(pg * starRingEnd ℂ ph - 1).re| ≤ 1 / 4 := (Complex.abs_re_le_norm _).trans hdiff
  rw [Complex.sub_re, Complex.one_re] at hre; linarith [(abs_le.mp hre).1]

/-! ### 3. Entrywise Charge Conjugation Automorphism on `CompactSU N` -/

/-- Entrywise complex conjugation `U ↦ Ū` on `CompactSU N`. -/
def suNConj (N : ℕ) (U : CompactSU N) : CompactSU N :=
  ⟨U.1.map (starRingEnd ℂ), by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · have h1 := Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp U.2).1
      ext i j
      have hij := congrArg (starRingEnd ℂ) (congrFun (congrFun h1 i) j)
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply, map_sum, map_mul,
        Matrix.map_apply, Complex.star_def, RingHomCompTriple.comp_apply, RingHom.id_apply] at hij ⊢
      simpa [apply_ite (starRingEnd ℂ)] using hij
    · have hd := (Matrix.mem_specialUnitaryGroup_iff.mp U.2).2
      have hdet : (U.1.map (starRingEnd ℂ)).det = starRingEnd ℂ U.1.det :=
        (RingHom.map_det (starRingEnd ℂ) U.1).symm
      rw [hdet, hd, map_one]⟩

lemma suNConj_mul (N : ℕ) (U V : CompactSU N) : suNConj N (U * V) = suNConj N U * suNConj N V := by
  apply Subtype.ext; ext i j
  change starRingEnd ℂ ((U.1 * V.1) i j) = ((suNConj N U).1 * (suNConj N V).1) i j
  simp [suNConj, Matrix.mul_apply, map_sum, map_mul]

lemma suNConj_one (N : ℕ) : suNConj N 1 = 1 := by
  apply Subtype.ext; ext i j
  simp only [suNConj, Matrix.map_apply, OneMemClass.coe_one, Matrix.one_apply]
  split_ifs <;> simp

lemma suNConj_inv (N : ℕ) (U : CompactSU N) : suNConj N U⁻¹ = (suNConj N U)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← suNConj_mul, inv_mul_cancel, suNConj_one])

lemma suNConj_invol (N : ℕ) (U : CompactSU N) : suNConj N (suNConj N U) = U := by
  apply Subtype.ext; ext i j; simp [suNConj]

lemma continuous_suNConj (N : ℕ) : Continuous (suNConj N) :=
  Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j =>
    Complex.continuous_conj.comp (continuous_suN_entry N i j)) _

lemma suNConj_trace (N : ℕ) (U : CompactSU N) : (suNConj N U).1.trace = starRingEnd ℂ U.1.trace := by
  simp [suNConj, Matrix.trace, Matrix.diag, map_sum]

lemma suNReTr_suNConj (N : ℕ) (U : CompactSU N) : suNReTr N (suNConj N U) = suNReTr N U := by
  unfold suNReTr; rw [suNConj_trace, Complex.conj_re]

lemma suNConj_suNCenterElem (N : ℕ) [NeZero N] (k : ZMod N) :
    suNConj N (suNCenterElem N k) = suNCenterElem N (-k) := by
  apply Subtype.ext; ext i j
  simp only [suNConj, suNCenterElem_val, Matrix.map_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul, map_mul, znChar_neg]
  split_ifs <;> simp

/-- Entrywise charge conjugation preserves the normalized Haar measure `suNHaarMeasure N`. -/
theorem measurePreserving_suNConj (N : ℕ) :
    MeasurePreserving (suNConj N) (suNHaarMeasure N) (suNHaarMeasure N) := by
  refine ⟨(continuous_suNConj N).measurable, ?_⟩
  let μ : Measure (CompactSU N) := Measure.map (suNConj N) (suNHaarMeasure N)
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map (continuous_suNConj N).measurable.aemeasurable
  have : Measure.IsMulLeftInvariant μ := ⟨fun V => by
    have hc : (fun g : CompactSU N => V * g) ∘ suNConj N = suNConj N ∘ (fun g => suNConj N V * g) :=
      funext fun g => by simp [suNConj_mul, suNConj_invol]
    simp only [μ, Measure.map_map (continuous_const_mul V).measurable (continuous_suNConj N).measurable, hc]
    rw [← Measure.map_map (continuous_suNConj N).measurable (continuous_const_mul (suNConj N V)).measurable,
      (measurePreserving_mul_left (suNHaarMeasure N) (suNConj N V)).map_eq]⟩
  have : Measure.IsHaarMeasure μ := Measure.isHaarMeasure_of_isCompact_nonempty_interior μ Set.univ
    isCompact_univ (by simp [Set.univ_nonempty]) (by simp) (by simp)
  exact suNHaarMeasure_unique N μ

/-! ### 4. Explicit Flat Non-Central Matrix `W₀ ∈ CompactSU N` (`Tr W₀ = 0`) -/

private def flatPhase (N : ℕ) : ℝ := -Real.pi * ((N - 1 : ℕ) : ℝ) / (N : ℝ)

private def flatDiag (N : ℕ) (j : Fin N) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * (j.1 : ℝ) / (N : ℝ) + flatPhase N : ℝ) : ℂ))

/-- Explicit diagonal matrix `W₀ ∈ CompactSU N` (`N ≥ 2`) whose eigenvalues are uniformly spaced
around the unit circle (`det W₀ = 1`, `Tr W₀ = 0`). -/
def suNFlatNoncentral (N : ℕ) (hN : 2 ≤ N) : CompactSU N :=
  ⟨Matrix.diagonal (flatDiag N), by
    rw [Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff]
    refine ⟨?_, ?_⟩
    · ext a b
      simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.diagonal_apply, Matrix.one_apply]
      rw [Finset.sum_eq_single a (fun c _ hc => by simp [hc.symm]) (fun h => absurd (Finset.mem_univ _) h)]
      by_cases hab : a = b
      · subst hab; simp only [↓reduceIte, flatDiag, Complex.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq, mul_comm Complex.I _, Complex.norm_exp_ofReal_mul_I]; simp
      · simp [hab, Ne.symm hab]
    · rw [Matrix.det_diagonal]; simp only [flatDiag, ← Complex.exp_sum]
      have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hsumNat : ∑ j : Fin N, (j.1 : ℝ) = ((N : ℝ) * ((N - 1 : ℕ) : ℝ)) / 2 := by
        have h1 : 2 * ∑ j : Fin N, j.1 = N * (N - 1) := by
          rw [Fin.sum_univ_eq_sum_range (fun k : ℕ => k) N]; linarith [Finset.sum_range_id_mul_two N]
        have h2 : (2 : ℝ) * ∑ j : Fin N, (j.1 : ℝ) = (N : ℝ) * ((N - 1 : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
      have hsum0 : ∑ j : Fin N, (Complex.I * ((2 * Real.pi * (j.1 : ℝ) / (N : ℝ) + flatPhase N : ℝ) : ℂ)) = 0 := by
        rw [← Finset.mul_sum]
        have hreal : ∑ j : Fin N, (2 * Real.pi * (j.1 : ℝ) / (N : ℝ) + flatPhase N) = 0 := by
          rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hpull : ∑ j : Fin N, 2 * Real.pi * (j.1 : ℝ) / (N : ℝ) =
              (2 * Real.pi / (N : ℝ)) * ∑ j : Fin N, (j.1 : ℝ) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
          rw [hpull, hsumNat, flatPhase]; field_simp [hN0]; ring
        rw [show ∑ j : Fin N, ((2 * Real.pi * (j.1 : ℝ) / (N : ℝ) + flatPhase N : ℝ) : ℂ) = 0 by
          rw [← Complex.ofReal_sum, hreal, Complex.ofReal_zero], mul_zero]
      rw [hsum0, Complex.exp_zero]⟩

/-- The explicit flat non-central matrix `suNFlatNoncentral N hN` has vanishing fundamental trace. -/
theorem suNFlatNoncentral_trace {N : ℕ} (hN : 2 ≤ N) :
    (suNFlatNoncentral N hN).1.trace = 0 := by
  have : NeZero N := ⟨by omega⟩
  rw [suNFlatNoncentral, Matrix.trace_diagonal]
  have hfac : ∀ j : Fin N, flatDiag N j =
      Complex.exp (Complex.I * (flatPhase N : ℂ)) * znChar N (j.1 : ZMod N) := fun j => by
    unfold flatDiag; rw [znChar_eq_exp_nat, ← Complex.exp_add]; congr 1; push_cast; ring
  simp_rw [hfac, ← Finset.mul_sum]
  have hsum : ∑ j : Fin N, znChar N (j.1 : ZMod N) = 0 := by
    have hbij : ∑ j : Fin N, znChar N (j.1 : ZMod N) = ∑ a : ZMod N, znChar N a :=
      Finset.sum_bij (fun j _ => (j.1 : ZMod N)) (fun _ _ => Finset.mem_univ _)
        (fun a _ b _ h => Fin.ext (by
          have ha := congrArg ZMod.val h
          rw [ZMod.val_natCast_of_lt a.isLt, ZMod.val_natCast_of_lt b.isLt] at ha; exact ha))
        (fun a _ => ⟨⟨a.val, ZMod.val_lt a⟩, Finset.mem_univ _, ZMod.natCast_zmod_val a⟩)
        (fun _ _ => rfl)
    rw [hbij]
    have h1 : (1 : ZMod N) ≠ 0 := by
      have : Fact (1 < N) := ⟨by omega⟩
      exact one_ne_zero
    have hsum0 := sum_znChar_mul (N := N) (1 : ZMod N)
    rw [if_neg h1] at hsum0
    simpa only [one_mul] using hsum0
  rw [hsum, mul_zero]

/-- `suNFlatNoncentral N hN` lies strictly inside `badRegion N (sectorRadius1 N)` at squared
Hilbert–Schmidt distance `2 N` from every center element `ω^k I_N`. -/
theorem suNFlatNoncentral_mem_badRegion {N : ℕ} [NeZero N] (hN : 2 ≤ N) :
    suNFlatNoncentral N hN ∈ badRegion N (sectorRadius1 N) := by
  intro k
  have hsq : hsDistSq N (suNFlatNoncentral N hN) (suNCenterElem N k) = 2 * (N : ℝ) := by
    rw [hsDistSq_eq_two_mul_sub_suNReTr, ← suNCenterElem_neg]
    have htr : suNReTr N (suNFlatNoncentral N hN * suNCenterElem N (-k)) = 0 := by
      rw [← suNCenterElem_mem_center, suNReTr, suNCenterElem_trace_mul, suNFlatNoncentral_trace hN,
        mul_zero, Complex.zero_re]
    rw [htr, sub_zero]
  rw [hsDist, hsq]
  exact Real.le_sqrt_of_sq_le (by
    unfold sectorRadius1
    linarith [centerDist_sq_le hN, show (centerDist N / 16) ^ 2 = (centerDist N) ^ 2 / 256 by ring,
      (Nat.cast_pos.mpr (by omega : 0 < N) : (0 : ℝ) < (N : ℝ))])

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
