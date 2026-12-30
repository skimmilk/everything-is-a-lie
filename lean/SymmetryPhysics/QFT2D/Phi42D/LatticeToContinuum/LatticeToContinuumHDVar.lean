/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.Lattice.LatticeTorusNelson
import SymmetryPhysics.QFT2D.Phi42D.Lattice.LatticeDirichletGreenBase

/-!
# Free-vs-Torus Diagonal Variance Comparison on 2D Massive Lattices

Establishes two-sided uniform-in-`N` bounds comparing the periodic discrete-torus diagonal variance
`latFullVar L m N = G_{δ, T²_L}(0, 0)` and the infinite-lattice free diagonal variance
`freeLatticeGreen (L / N) m (0, 0) = G_{δ, ℝ²}(0)`:

1. `freeLatticeGreen_zero_le_latFullVar`: `freeLatticeGreen (L / N) m (0, 0) ≤ latFullVar L m N`
   via the exact random-walk Neumann series for `latTorusCovMat`.
2. `latFullVar_sub_freeLatticeGreen_zero_le`:
   `latFullVar L m N - freeLatticeGreen (L / N) m (0, 0) ≤ latFreeVarDiffBound L m`
   for every `L > 0`, `m > 0`, and `N ≥ 1`, via quadrant monotonicity on `[0, π]²`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

private def modFin {N : ℕ} (hN : 1 ≤ N) (a : ℤ) : Fin N :=
  ⟨(a % (N : ℤ)).toNat, by
    have hNpos : (0 : ℤ) < (N : ℤ) := by omega
    have h0 := Int.emod_nonneg a hNpos.ne'
    have h1 := Int.emod_lt_of_pos a hNpos
    omega⟩

private lemma modFin_add_one {N : ℕ} (hN : 1 ≤ N) (a : ℤ) :
    modFin hN (a + 1) = finInc hN (modFin hN a) := by
  ext; simp only [modFin, finInc]
  have hNpos : (0 : ℤ) < (N : ℤ) := by omega
  have h0 := Int.emod_nonneg a hNpos.ne'
  have h1 := Int.emod_lt_of_pos a hNpos
  have h0' := Int.emod_nonneg (a + 1) hNpos.ne'
  have h1' := Int.emod_lt_of_pos (a + 1) hNpos
  have hmod : (a + 1) % (N : ℤ) = (a % (N : ℤ) + 1) % (N : ℤ) := by
    rw [Int.add_emod a 1, Int.add_emod (a % (N : ℤ)) 1, Int.emod_emod]
  have hnat : ((a % (N : ℤ)).toNat + 1) % N = ((a % (N : ℤ) + 1) % (N : ℤ)).toNat := by
    have hcast : (((((a % (N : ℤ)).toNat + 1) % N : ℕ)) : ℤ) = (a % (N : ℤ) + 1) % (N : ℤ) := by
      rw [Int.natCast_emod, Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg h0]
    have hnn := Int.emod_nonneg (a % (N : ℤ) + 1) hNpos.ne'
    omega
  rw [hmod, ← hnat]

private lemma modFin_sub_one {N : ℕ} (hN : 1 ≤ N) (a : ℤ) :
    modFin hN (a - 1) = finDec hN (modFin hN a) := by
  have h1 := congrArg (finDec hN) (modFin_add_one hN (a - 1))
  rw [sub_add_cancel, finDec_finInc] at h1; exact h1.symm

private def torusAdjMat (N : ℕ) (hN : 1 ≤ N) : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  Matrix.of fun x y => latTorusAdj N hN x y

private lemma freeWalkCount_le_torusAdjMat_pow {N : ℕ} (hN : 1 ≤ N) (r : ℕ) (z : ℤ × ℤ) :
    freeWalkCount r z ≤
      (torusAdjMat N hN ^ r) (modFin hN z.1, modFin hN z.2) (⟨0, hN⟩, ⟨0, hN⟩) := by
  induction r generalizing z with
  | zero =>
    unfold freeWalkCount; simp only [pow_zero, Matrix.one_apply]
    split_ifs with h1 h2
    · exact le_rfl
    · exfalso; subst h1; apply h2
      exact Prod.ext (Fin.ext (by simp [modFin])) (Fin.ext (by simp [modFin]))
    · norm_num
    · exact le_rfl
  | succ r ih =>
    rw [pow_succ', Matrix.mul_apply, freeWalkCount]
    have hstep : ∀ (x : Fin N × Fin N) (g : Fin N × Fin N → ℝ),
        ∑ y : Fin N × Fin N, torusAdjMat N hN x y * g y =
          g (finInc hN x.1, x.2) + g (finDec hN x.1, x.2) +
          g (x.1, finInc hN x.2) + g (x.1, finDec hN x.2) := fun x g => by
      simp only [torusAdjMat, Matrix.of_apply, latTorusAdj, add_mul, Finset.sum_add_distrib,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hstep, sum_nnDirs]
    have h1 := ih (z + (1, 0)); have h2 := ih (z + (-1, 0))
    have h3 := ih (z + (0, 1)); have h4 := ih (z + (0, -1))
    simp only [Prod.fst_add, Prod.snd_add, add_zero, ← sub_eq_add_neg,
      modFin_add_one hN, modFin_sub_one hN] at h1 h2 h3 h4
    linarith

private lemma torusAdjMat_pow_le_four_pow {N : ℕ} (hN : 1 ≤ N) (r : ℕ) (x y : Fin N × Fin N) :
    0 ≤ (torusAdjMat N hN ^ r) x y ∧ (torusAdjMat N hN ^ r) x y ≤ 4 ^ r := by
  induction r generalizing x with
  | zero => simp only [pow_zero, Matrix.one_apply]; split_ifs <;> norm_num
  | succ r ih =>
    rw [pow_succ', Matrix.mul_apply]
    have hstep : ∑ w : Fin N × Fin N, torusAdjMat N hN x w * (torusAdjMat N hN ^ r) w y =
        (torusAdjMat N hN ^ r) (finInc hN x.1, x.2) y + (torusAdjMat N hN ^ r) (finDec hN x.1, x.2) y +
        (torusAdjMat N hN ^ r) (x.1, finInc hN x.2) y + (torusAdjMat N hN ^ r) (x.1, finDec hN x.2) y := by
      simp only [torusAdjMat, Matrix.of_apply, latTorusAdj, add_mul, Finset.sum_add_distrib,
        ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hstep, pow_succ]
    have h1 := ih (finInc hN x.1, x.2); have h2 := ih (finDec hN x.1, x.2)
    have h3 := ih (x.1, finInc hN x.2); have h4 := ih (x.1, finDec hN x.2)
    exact ⟨by linarith [h1.1, h2.1, h3.1, h4.1], by linarith [h1.2, h2.2, h3.2, h4.2]⟩

private lemma latTorusCovMat_eq_neumann {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {N : ℕ} (hN : 1 ≤ N) (x y : Fin N × Fin N) :
    latTorusCovMat L m N x y =
      ∑' r : ℕ, ((4 + (latSpacing L N) ^ 2 * m ^ 2)⁻¹) ^ (r + 1) * (torusAdjMat N hN ^ r) x y := by
  let γ : ℝ := (4 + (latSpacing L N) ^ 2 * m ^ 2)⁻¹
  have hδ : 0 < latSpacing L N := latSpacing_pos hL hN
  have hγ_cancel : (4 + (latSpacing L N) ^ 2 * m ^ 2) * γ = 1 :=
    mul_inv_cancel₀ (by positivity)
  have h4γ : 4 * γ < 1 := by
    dsimp [γ]; rw [mul_inv_lt_iff₀ (by positivity)]; nlinarith [mul_pos (sq_pos_of_pos hδ) (sq_pos_of_pos hm)]
  have hsum : ∀ a b : Fin N × Fin N, Summable (fun r : ℕ => γ ^ (r + 1) * (torusAdjMat N hN ^ r) a b) := fun a b =>
    Summable.of_nonneg_of_le (fun r => mul_nonneg (by positivity) (torusAdjMat_pow_le_four_pow hN r a b).1)
      (fun r => (mul_le_mul_of_nonneg_left (torusAdjMat_pow_le_four_pow hN r a b).2 (by positivity)).trans_eq
        (by rw [pow_succ', mul_pow]; ring))
      ((summable_geometric_of_lt_one (by positivity) h4γ).mul_left γ)
  let G : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ := Matrix.of fun a b => ∑' r, γ ^ (r + 1) * (torusAdjMat N hN ^ r) a b
  have hmul : latTorusPrecision L m N hN * G = 1 := by
    ext a b
    have hprec : latTorusPrecision L m N hN = (4 + (latSpacing L N) ^ 2 * m ^ 2) • (1 : Matrix _ _ ℝ) - torusAdjMat N hN := by
      ext u v; simp [latTorusPrecision, torusAdjMat, Matrix.one_apply]
    rw [hprec, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    simp only [G, Matrix.of_apply, Matrix.mul_apply]
    rw [← tsum_mul_left]
    have hrec : ∑' r : ℕ, (4 + (latSpacing L N) ^ 2 * m ^ 2) * (γ ^ (r + 1) * (torusAdjMat N hN ^ r) a b) =
        (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ) a b +
          ∑ w : Fin N × Fin N, torusAdjMat N hN a w * ∑' r : ℕ, γ ^ (r + 1) * (torusAdjMat N hN ^ r) w b := by
      rw [((hsum a b).mul_left _).tsum_eq_zero_add]
      have h0 : (4 + (latSpacing L N) ^ 2 * m ^ 2) * (γ ^ (0 + 1) * (torusAdjMat N hN ^ 0) a b) =
          (1 : Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ) a b := by
        simp only [zero_add, pow_one, pow_zero, ← mul_assoc, hγ_cancel, one_mul]
      rw [h0]; congr 1
      have hshift : ∀ r : ℕ, (4 + (latSpacing L N) ^ 2 * m ^ 2) * (γ ^ (r + 1 + 1) * (torusAdjMat N hN ^ (r + 1)) a b) =
          ∑ w : Fin N × Fin N, torusAdjMat N hN a w * (γ ^ (r + 1) * (torusAdjMat N hN ^ r) w b) := fun r => by
        rw [pow_succ' γ (r + 1), ← mul_assoc, ← mul_assoc, hγ_cancel, one_mul,
          pow_succ' (torusAdjMat N hN) r, Matrix.mul_apply, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring
      simp_rw [hshift, Summable.tsum_finsetSum (fun w _ => (hsum w b).mul_left _), tsum_mul_left]
    rw [hrec]; ring
  have heq : latTorusCovMat L m N = G := by
    have hcomm : latTorusCovMat L m N * latTorusPrecision L m N hN = 1 := by
      have hdet : IsUnit (latTorusPrecision L m N hN).det :=
        isUnit_iff_ne_zero.mpr (latTorusPrecision_posDef hL hm hN).det_pos.ne'
      have h1 := congrArg (· * latTorusCovMat L m N) (Matrix.nonsing_inv_mul _ hdet)
      rw [Matrix.mul_assoc, latTorusPrecision_mul_cov hL hm hN, Matrix.mul_one, Matrix.one_mul] at h1
      rw [← h1]; exact Matrix.nonsing_inv_mul _ hdet
    have h1 := congrArg (latTorusCovMat L m N * ·) hmul
    rw [← Matrix.mul_assoc, hcomm, Matrix.one_mul, Matrix.mul_one] at h1
    exact h1.symm
  exact congrFun (congrFun heq x) y

/-- **Free-vs-Torus Diagonal Variance Lower Bound:**
`freeLatticeGreen (L / N) m (0, 0) ≤ latFullVar L m N` for every `L > 0`, `m > 0`, `N ≥ 1`. -/
theorem freeLatticeGreen_zero_le_latFullVar {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {N : ℕ} (hN : 1 ≤ N) :
    freeLatticeGreen (latSpacing L N) m (0, 0) ≤ latFullVar L m N := by
  have hδ : 0 < latSpacing L N := latSpacing_pos hL hN
  rw [freeLatticeGreen_eq_tsum_walkCount hδ hm (0, 0)]
  have hfv : latFullVar L m N = latTorusCovMat L m N (⟨0, hN⟩, ⟨0, hN⟩) (⟨0, hN⟩, ⟨0, hN⟩) := by
    simp [latTorusCovMat, latCov_self, latFullVar]
  rw [hfv, latTorusCovMat_eq_neumann hL hm hN]
  let γ : ℝ := (4 + (latSpacing L N) ^ 2 * m ^ 2)⁻¹
  have h4γ : 4 * γ < 1 := by
    dsimp [γ]; rw [mul_inv_lt_iff₀ (by positivity)]; nlinarith [mul_pos (sq_pos_of_pos hδ) (sq_pos_of_pos hm)]
  have hsum_rhs : Summable (fun r : ℕ => γ ^ (r + 1) * (torusAdjMat N hN ^ r) (⟨0, hN⟩, ⟨0, hN⟩) (⟨0, hN⟩, ⟨0, hN⟩)) :=
    Summable.of_nonneg_of_le (fun r => mul_nonneg (by positivity) (torusAdjMat_pow_le_four_pow hN r _ _).1)
      (fun r => (mul_le_mul_of_nonneg_left (torusAdjMat_pow_le_four_pow hN r _ _).2 (by positivity)).trans_eq
        (by rw [pow_succ', mul_pow]; ring))
      ((summable_geometric_of_lt_one (by positivity) h4γ).mul_left γ)
  refine (summable_freeWalkCount_term hδ hm (0, 0)).tsum_le_tsum (fun r => ?_) hsum_rhs
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h0 := freeWalkCount_le_torusAdjMat_pow hN r (0, 0)
  have hm0 : modFin hN 0 = ⟨0, hN⟩ := by ext; simp [modFin]
  simpa [hm0] using h0

/-- Explicit `N`-independent upper bound on `latFullVar L m N - freeLatticeGreen (L / N) m (0, 0)`. -/
def latFreeVarDiffBound (L m : ℝ) : ℝ :=
  (L * m)⁻¹ ^ 2 + (1 / 4 : ℝ) * ∑' j : ℕ, (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹

theorem latFreeVarDiffBound_nonneg (L m : ℝ) : 0 ≤ latFreeVarDiffBound L m := by
  unfold latFreeVarDiffBound
  exact add_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (tsum_nonneg fun _ => by positivity))

/-- **Uniform-in-`N` Free-vs-Torus Diagonal Variance Upper Bound:**
`latFullVar L m N - freeLatticeGreen (L / N) m (0, 0) ≤ latFreeVarDiffBound L m` for all `N ≥ 1`. -/
theorem latFullVar_sub_freeLatticeGreen_zero_le {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {N : ℕ} (hN : 1 ≤ N) :
    latFullVar L m N - freeLatticeGreen (latSpacing L N) m (0, 0) ≤ latFreeVarDiffBound L m := by
  have hδ : 0 < latSpacing L N := latSpacing_pos hL hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let g : ℝ × ℝ → ℝ := fun p => (latticeDisp p + (latSpacing L N) ^ 2 * m ^ 2)⁻¹
  have hg_cont : Continuous g := Continuous.inv₀ (by unfold latticeDisp; fun_prop) fun p =>
    (add_pos_of_nonneg_of_pos (latticeDisp_nonneg p) (by positivity)).ne'
  have hg_cont2 : ∀ k₁, Continuous (fun k₂ => g (k₁, k₂)) := fun k₁ => hg_cont.comp (continuous_const.prodMk continuous_id)
  have hg_even1 : ∀ a b, g (-a, b) = g (a, b) := fun a b => by simp [g, latticeDisp, neg_div]
  have hg_even2 : ∀ a b, g (a, -b) = g (a, b) := fun a b => by simp [g, latticeDisp, neg_div]
  have hg_anti : ∀ a₁ a₂ b₁ b₂ : ℝ, 0 ≤ a₁ → a₁ ≤ a₂ → a₂ ≤ Real.pi →
      0 ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ Real.pi → g (a₂, b₂) ≤ g (a₁, b₁) := fun a₁ a₂ b₁ b₂ ha1 ha12 ha2 hb1 hb12 hb2 => by
    dsimp only [g]; refine inv_anti₀ (add_pos_of_nonneg_of_pos (latticeDisp_nonneg _) (by positivity)) ?_
    unfold latticeDisp
    have hs1 : Real.sin (a₁ / 2) ≤ Real.sin (a₂ / 2) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have hs2 : Real.sin (b₁ / 2) ≤ Real.sin (b₂ / 2) :=
      Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
    have hsn1 : 0 ≤ Real.sin (a₁ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    have hsn2 : 0 ≤ Real.sin (b₁ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
    nlinarith [pow_le_pow_left₀ hsn1 hs1 2, pow_le_pow_left₀ hsn2 hs2 2]
  have hfree_eq : freeLatticeGreen (latSpacing L N) m (0, 0) =
      Real.pi⁻¹ ^ 2 * ∫ k₁ in (0 : ℝ)..Real.pi, ∫ k₂ in (0 : ℝ)..Real.pi, g (k₁, k₂) := by
    unfold freeLatticeGreen
    have hinner : ∀ k₁, ∫ k₂ in (-Real.pi)..Real.pi, Real.cos ((0 : ℤ) * k₁ + (0 : ℤ) * k₂) /
        (latticeDisp (k₁, k₂) + (latSpacing L N) ^ 2 * m ^ 2) = 2 * ∫ k₂ in (0 : ℝ)..Real.pi, g (k₁, k₂) := fun k₁ => by
      have hrew : (fun k₂ => Real.cos (((0 : ℤ) : ℝ) * k₁ + ((0 : ℤ) : ℝ) * k₂) /
          (latticeDisp (k₁, k₂) + (latSpacing L N) ^ 2 * m ^ 2)) = fun k₂ => g (k₁, k₂) := funext fun k₂ => by simp [g, div_eq_mul_inv]
      rw [hrew, ← intervalIntegral.integral_add_adjacent_intervals
        ((hg_cont2 k₁).intervalIntegrable (-Real.pi) 0) ((hg_cont2 k₁).intervalIntegrable 0 Real.pi)]
      have hneg : ∫ k₂ in (-Real.pi)..0, g (k₁, k₂) = ∫ k₂ in (0 : ℝ)..Real.pi, g (k₁, k₂) := by
        have h := intervalIntegral.integral_comp_neg (f := fun k₂ => g (k₁, k₂)) (a := (0 : ℝ)) (b := Real.pi)
        simp only [neg_zero, hg_even2] at h; exact h.symm
      rw [hneg, two_mul]
    simp only [hinner, intervalIntegral.integral_const_mul]
    have hcont1 : Continuous (fun k₁ => ∫ k₂ in (0 : ℝ)..Real.pi, g (k₁, k₂)) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun k₁ k₂ => g (k₁, k₂)) hg_cont 0 Real.pi
    rw [← intervalIntegral.integral_add_adjacent_intervals (hcont1.intervalIntegrable (-Real.pi) 0)
      (hcont1.intervalIntegrable 0 Real.pi)]
    have hneg1 : ∫ k₁ in (-Real.pi)..0, ∫ k₂ in (0 : ℝ)..Real.pi, g (k₁, k₂) =
        ∫ k₁ in (0 : ℝ)..Real.pi, ∫ k₂ in (0 : ℝ)..Real.pi, g (k₁, k₂) := by
      have h := intervalIntegral.integral_comp_neg (f := fun k₁ => ∫ k₂ in (0 : ℝ)..Real.pi, g (k₁, k₂)) (a := (0 : ℝ)) (b := Real.pi)
      simp only [neg_zero, hg_even1] at h; exact h.symm
    rw [hneg1, two_mul]; ring
  set h : ℝ := 2 * Real.pi / (N : ℝ)
  have hh_pos : 0 < h := by positivity
  set M : ℕ := N / 2
  have hM_le : (M : ℝ) * h ≤ Real.pi := by
    dsimp [h, M]; rw [div_eq_mul_inv, ← mul_assoc]
    have h2M : 2 * ((N / 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 2 * (N / 2) ≤ N)
    rw [show ((N / 2 : ℕ) : ℝ) * (2 * Real.pi) * (N : ℝ)⁻¹ = (2 * ((N / 2 : ℕ) : ℝ) / (N : ℝ)) * Real.pi by ring]
    exact mul_le_of_le_one_left Real.pi_pos.le ((div_le_one hNpos).mpr h2M)
  have hriem_le : h ^ 2 * ∑ j₁ ∈ Finset.Icc 1 M, ∑ j₂ ∈ Finset.Icc 1 M, g ((j₁ : ℝ) * h, (j₂ : ℝ) * h) ≤
      ∫ k₁ in (0 : ℝ)..Real.pi, ∫ k₂ in (0 : ℝ)..Real.pi, g (k₁, k₂) := by
    have hcell : ∀ j₁ ∈ Finset.Icc 1 M, ∀ j₂ ∈ Finset.Icc 1 M,
        h ^ 2 * g ((j₁ : ℝ) * h, (j₂ : ℝ) * h) ≤
          ∫ k₁ in (((j₁ - 1 : ℕ) : ℝ) * h)..((j₁ : ℝ) * h),
            ∫ k₂ in (((j₂ - 1 : ℕ) : ℝ) * h)..((j₂ : ℝ) * h), g (k₁, k₂) := fun j₁ hj₁ j₂ hj₂ => by
      simp only [Finset.mem_Icc] at hj₁ hj₂
      have hj1_le : ((j₁ - 1 : ℕ) : ℝ) * h ≤ (j₁ : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j₁ - 1 ≤ j₁)) hh_pos.le
      have hj2_le : ((j₂ - 1 : ℕ) : ℝ) * h ≤ (j₂ : ℝ) * h :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : j₂ - 1 ≤ j₂)) hh_pos.le
      have hlen1 : (j₁ : ℝ) * h - ((j₁ - 1 : ℕ) : ℝ) * h = h := by rw [Nat.cast_sub hj₁.1, Nat.cast_one]; ring
      have hlen2 : (j₂ : ℝ) * h - ((j₂ - 1 : ℕ) : ℝ) * h = h := by rw [Nat.cast_sub hj₂.1, Nat.cast_one]; ring
      have hle_j1 : (j₁ : ℝ) * h ≤ Real.pi := (mul_le_mul_of_nonneg_right (by exact_mod_cast hj₁.2) hh_pos.le).trans hM_le
      have hle_j2 : (j₂ : ℝ) * h ≤ Real.pi := (mul_le_mul_of_nonneg_right (by exact_mod_cast hj₂.2) hh_pos.le).trans hM_le
      calc h ^ 2 * g ((j₁ : ℝ) * h, (j₂ : ℝ) * h)
          = ∫ _k₁ in (((j₁ - 1 : ℕ) : ℝ) * h)..((j₁ : ℝ) * h),
              ∫ _k₂ in (((j₂ - 1 : ℕ) : ℝ) * h)..((j₂ : ℝ) * h), g ((j₁ : ℝ) * h, (j₂ : ℝ) * h) := by
            simp only [intervalIntegral.integral_const, smul_eq_mul, hlen1, hlen2]; ring
        _ ≤ _ := intervalIntegral.integral_mono_on hj1_le intervalIntegrable_const
            ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
              (f := fun k₁ k₂ => g (k₁, k₂)) hg_cont _ _).intervalIntegrable _ _) fun k₁ hk₁ =>
            intervalIntegral.integral_mono_on hj2_le intervalIntegrable_const
              ((hg_cont2 k₁).intervalIntegrable _ _) fun k₂ hk₂ =>
              hg_anti k₁ ((j₁ : ℝ) * h) k₂ ((j₂ : ℝ) * h) (le_trans (by positivity) hk₁.1) hk₁.2 hle_j1
                (le_trans (by positivity) hk₂.1) hk₂.2 hle_j2
    have hsum1d : ∀ (F : ℝ → ℝ), Continuous F →
        ∑ j ∈ Finset.Icc 1 M, ∫ t in (((j - 1 : ℕ) : ℝ) * h)..((j : ℝ) * h), F t =
          ∫ t in (0 : ℝ)..((M : ℝ) * h), F t := fun F hF => by
      clear hM_le hcell
      induction M with
      | zero => simp
      | succ r ih =>
        rw [show Finset.Icc 1 (r + 1) = insert (r + 1) (Finset.Icc 1 r) by ext a; simp; omega,
          Finset.sum_insert (by simp), ih, show r + 1 - 1 = r by omega, add_comm,
          intervalIntegral.integral_add_adjacent_intervals (hF.intervalIntegrable _ _) (hF.intervalIntegrable _ _)]
    have hbox : ∑ j₁ ∈ Finset.Icc 1 M, ∑ j₂ ∈ Finset.Icc 1 M,
          ∫ k₁ in (((j₁ - 1 : ℕ) : ℝ) * h)..((j₁ : ℝ) * h),
            ∫ k₂ in (((j₂ - 1 : ℕ) : ℝ) * h)..((j₂ : ℝ) * h), g (k₁, k₂) =
        ∫ k₁ in (0 : ℝ)..((M : ℝ) * h), ∫ k₂ in (0 : ℝ)..((M : ℝ) * h), g (k₁, k₂) := by
      have hinner : ∀ j₁ ∈ Finset.Icc 1 M,
          ∑ j₂ ∈ Finset.Icc 1 M, ∫ k₁ in (((j₁ - 1 : ℕ) : ℝ) * h)..((j₁ : ℝ) * h),
            ∫ k₂ in (((j₂ - 1 : ℕ) : ℝ) * h)..((j₂ : ℝ) * h), g (k₁, k₂) =
          ∫ k₁ in (((j₁ - 1 : ℕ) : ℝ) * h)..((j₁ : ℝ) * h), ∫ k₂ in (0 : ℝ)..((M : ℝ) * h), g (k₁, k₂) := fun j₁ _ => by
        rw [← intervalIntegral.integral_finsetSum fun j₂ _ =>
          (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
            (f := fun k₁ k₂ => g (k₁, k₂)) hg_cont _ _).intervalIntegrable _ _]
        exact intervalIntegral.integral_congr fun k₁ _ => hsum1d (fun k₂ => g (k₁, k₂)) (hg_cont2 k₁)
      rw [Finset.sum_congr rfl hinner]
      exact hsum1d (fun k₁ => ∫ k₂ in (0 : ℝ)..((M : ℝ) * h), g (k₁, k₂))
        (intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun k₁ k₂ => g (k₁, k₂)) hg_cont _ _)
    have hmono_int : ∫ k₁ in (0 : ℝ)..((M : ℝ) * h), ∫ k₂ in (0 : ℝ)..((M : ℝ) * h), g (k₁, k₂) ≤
        ∫ k₁ in (0 : ℝ)..Real.pi, ∫ k₂ in (0 : ℝ)..Real.pi, g (k₁, k₂) := by
      have hnn : ∀ k₁ k₂, 0 ≤ g (k₁, k₂) := fun k₁ k₂ => inv_nonneg.mpr (add_pos_of_nonneg_of_pos (latticeDisp_nonneg _) (by positivity)).le
      have h1 : ∫ k₁ in (0 : ℝ)..((M : ℝ) * h), ∫ k₂ in (0 : ℝ)..((M : ℝ) * h), g (k₁, k₂) ≤
          ∫ k₁ in (0 : ℝ)..((M : ℝ) * h), ∫ k₂ in (0 : ℝ)..Real.pi, g (k₁, k₂) :=
        intervalIntegral.integral_mono_on (by positivity)
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun k₁ k₂ => g (k₁, k₂)) hg_cont _ _).intervalIntegrable _ _)
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun k₁ k₂ => g (k₁, k₂)) hg_cont _ _).intervalIntegrable _ _)
          fun k₁ _ => intervalIntegral.integral_mono_interval le_rfl (by positivity) hM_le
            (Eventually.of_forall fun k₂ => hnn k₁ k₂) ((hg_cont2 k₁).intervalIntegrable _ _)
      have h2 : ∫ k₁ in (0 : ℝ)..((M : ℝ) * h), ∫ k₂ in (0 : ℝ)..Real.pi, g (k₁, k₂) ≤
          ∫ k₁ in (0 : ℝ)..Real.pi, ∫ k₂ in (0 : ℝ)..Real.pi, g (k₁, k₂) :=
        intervalIntegral.integral_mono_interval le_rfl (by positivity) hM_le
          (Eventually.of_forall fun k₁ => intervalIntegral.integral_nonneg Real.pi_pos.le fun k₂ _ => hnn k₁ k₂)
          ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' (f := fun k₁ k₂ => g (k₁, k₂)) hg_cont _ _).intervalIntegrable _ _)
      exact h1.trans h2
    calc h ^ 2 * ∑ j₁ ∈ Finset.Icc 1 M, ∑ j₂ ∈ Finset.Icc 1 M, g ((j₁ : ℝ) * h, (j₂ : ℝ) * h)
        = ∑ j₁ ∈ Finset.Icc 1 M, ∑ j₂ ∈ Finset.Icc 1 M, h ^ 2 * g ((j₁ : ℝ) * h, (j₂ : ℝ) * h) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      _ ≤ ∑ j₁ ∈ Finset.Icc 1 M, ∑ j₂ ∈ Finset.Icc 1 M,
            ∫ k₁ in (((j₁ - 1 : ℕ) : ℝ) * h)..((j₁ : ℝ) * h),
              ∫ k₂ in (((j₂ - 1 : ℕ) : ℝ) * h)..((j₂ : ℝ) * h), g (k₁, k₂) :=
          Finset.sum_le_sum fun j₁ hj₁ => Finset.sum_le_sum fun j₂ hj₂ => hcell j₁ hj₁ j₂ hj₂
      _ = ∫ k₁ in (0 : ℝ)..((M : ℝ) * h), ∫ k₂ in (0 : ℝ)..((M : ℝ) * h), g (k₁, k₂) := hbox
      _ ≤ ∫ k₁ in (0 : ℝ)..Real.pi, ∫ k₂ in (0 : ℝ)..Real.pi, g (k₁, k₂) := hmono_int
  have hbulk : ∑ k ∈ (latFreq2D N).filter (fun k => k.1 ≠ 0 ∧ k.2 ≠ 0), (latTorusEig L m N k)⁻¹ ≤
      freeLatticeGreen (latSpacing L N) m (0, 0) := by
    have hterm_eq : ∀ k : ℤ × ℤ, (latTorusEig L m N k)⁻¹ =
        ((N : ℝ) ^ 2)⁻¹ * g ((k.1.natAbs : ℝ) * h, (k.2.natAbs : ℝ) * h) := fun k => by
      rw [latTorusEig_eq hL.ne']
      have hs : ∀ a : ℤ, Real.sin ((a.natAbs : ℝ) * h / 2) ^ 2 = Real.sin (Real.pi * (a : ℝ) / (N : ℝ)) ^ 2 := fun a => by
        dsimp [h]
        have heq : (a.natAbs : ℝ) * (2 * Real.pi / (N : ℝ)) / 2 = Real.pi * |(a : ℝ)| / (N : ℝ) := by
          rw [← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]; ring
        rw [heq]; rcases le_total 0 (a : ℝ) with ha | ha
        · rw [abs_of_nonneg ha]
        · rw [abs_of_nonpos ha, mul_neg, neg_div, Real.sin_neg, neg_sq]
      dsimp only [g, latticeDisp]; rw [hs k.1, hs k.2, latSpacing]
      field_simp [hNpos.ne']
    have hcard_fiber : ∀ j₁ ∈ Finset.Icc 1 M, ∀ j₂ ∈ Finset.Icc 1 M,
        (((latFreq2D N).filter fun k => k.1 ≠ 0 ∧ k.2 ≠ 0).filter fun k => k.1.natAbs = j₁ ∧ k.2.natAbs = j₂).card ≤ 4 := fun j₁ _ j₂ _ => by
      let S4 : Finset (ℤ × ℤ) := {((j₁ : ℤ), (j₂ : ℤ)), ((j₁ : ℤ), -(j₂ : ℤ)), (-(j₁ : ℤ), (j₂ : ℤ)), (-(j₁ : ℤ), -(j₂ : ℤ))}
      refine (Finset.card_le_card (s := _) (t := S4) fun k hk => ?_).trans ?_
      · simp only [Finset.mem_filter] at hk
        have h1 : k.1 = (j₁ : ℤ) ∨ k.1 = -(j₁ : ℤ) := Int.natAbs_eq_iff.mp hk.2.1
        have h2 : k.2 = (j₂ : ℤ) ∨ k.2 = -(j₂ : ℤ) := Int.natAbs_eq_iff.mp hk.2.2
        rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [S4, Prod.ext_iff, h1, h2]
      · exact (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
            ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)
    have hmap : ∀ k ∈ (latFreq2D N).filter (fun k => k.1 ≠ 0 ∧ k.2 ≠ 0),
        (k.1.natAbs, k.2.natAbs) ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M := fun k hk => by
      simp only [Finset.mem_filter, latFreq2D, latFreq1D, Finset.mem_product, Finset.mem_Ico, Finset.mem_Icc] at hk ⊢
      exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩
    have hfib := (Finset.sum_fiberwise_of_maps_to (g := fun k : ℤ × ℤ => (k.1.natAbs, k.2.natAbs)) hmap
      (fun k => (latTorusEig L m N k)⁻¹)).symm
    rw [hfib, Finset.sum_product]
    have hle1 : ∑ j₁ ∈ Finset.Icc 1 M, ∑ j₂ ∈ Finset.Icc 1 M,
          ∑ k ∈ ((latFreq2D N).filter fun k => k.1 ≠ 0 ∧ k.2 ≠ 0).filter (fun k => (k.1.natAbs, k.2.natAbs) = (j₁, j₂)),
            (latTorusEig L m N k)⁻¹ ≤
        4 * ((N : ℝ) ^ 2)⁻¹ * ∑ j₁ ∈ Finset.Icc 1 M, ∑ j₂ ∈ Finset.Icc 1 M, g ((j₁ : ℝ) * h, (j₂ : ℝ) * h) := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j₁ hj₁ => ?_
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j₂ hj₂ => ?_
      have hcongr : ∑ k ∈ ((latFreq2D N).filter fun k => k.1 ≠ 0 ∧ k.2 ≠ 0).filter (fun k => (k.1.natAbs, k.2.natAbs) = (j₁, j₂)),
            (latTorusEig L m N k)⁻¹ =
          ((((latFreq2D N).filter fun k => k.1 ≠ 0 ∧ k.2 ≠ 0).filter fun k => k.1.natAbs = j₁ ∧ k.2.natAbs = j₂).card : ℝ) *
            (((N : ℝ) ^ 2)⁻¹ * g ((j₁ : ℝ) * h, (j₂ : ℝ) * h)) := by
        have hf : ((latFreq2D N).filter fun k => k.1 ≠ 0 ∧ k.2 ≠ 0).filter (fun k => (k.1.natAbs, k.2.natAbs) = (j₁, j₂)) =
            ((latFreq2D N).filter fun k => k.1 ≠ 0 ∧ k.2 ≠ 0).filter (fun k => k.1.natAbs = j₁ ∧ k.2.natAbs = j₂) := by
          ext k; simp [Prod.ext_iff]
        rw [hf, Finset.sum_congr rfl fun k hk => by
          rw [hterm_eq k, (Finset.mem_filter.mp hk).2.1, (Finset.mem_filter.mp hk).2.2],
          Finset.sum_const, nsmul_eq_mul]
      rw [hcongr, ← mul_assoc]
      have hcardR : ((((latFreq2D N).filter fun k => k.1 ≠ 0 ∧ k.2 ≠ 0).filter fun k => k.1.natAbs = j₁ ∧ k.2.natAbs = j₂).card : ℝ) ≤ 4 := by
        exact_mod_cast hcard_fiber j₁ hj₁ j₂ hj₂
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcardR (by positivity))
        (inv_nonneg.mpr (add_pos_of_nonneg_of_pos (latticeDisp_nonneg _) (by positivity)).le)
    have hcoeff : 4 * ((N : ℝ) ^ 2)⁻¹ = Real.pi⁻¹ ^ 2 * h ^ 2 := by dsimp [h]; field_simp [Real.pi_ne_zero, hNpos.ne']; ring
    rw [hfree_eq]; refine hle1.trans ?_; rw [hcoeff, mul_assoc]
    exact mul_le_mul_of_nonneg_left hriem_le (by positivity)
  have haxes : ∑ k ∈ (latFreq2D N).filter (fun k => ¬(k.1 ≠ 0 ∧ k.2 ≠ 0)), (latTorusEig L m N k)⁻¹ ≤
      latFreeVarDiffBound L m := by
    have h1d_sum : ∑ a ∈ (latFreq1D N).filter (fun a => a ≠ 0), (latTorusEig L m N (a, 0))⁻¹ ≤
        (1 / 8 : ℝ) * ∑' j : ℕ, (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
      have hterm : ∀ a ∈ (latFreq1D N).filter (fun a => a ≠ 0),
          (latTorusEig L m N (a, 0))⁻¹ ≤ (1 / 16 : ℝ) * ((a.natAbs : ℝ) ^ 2)⁻¹ := fun a ha => by
        have haF := (Finset.mem_filter.mp ha).1; have ha0 := (Finset.mem_filter.mp ha).2
        have hmem : (a, (0 : ℤ)) ∈ latFreq2D N := Finset.mem_product.mpr ⟨haF, zero_mem_latFreq1D hN⟩
        have hge := latTorusEig_ge_continuum hL m hN hmem
        have hlhs : (4 / Real.pi ^ 2) * gffEig ((Real.pi / 2) * L * m) (a, 0) = 16 * (a : ℝ) ^ 2 + (L * m) ^ 2 := by
          unfold gffEig; simp only [Int.cast_zero, zero_pow (by norm_num : 2 ≠ 0), add_zero]; field_simp [Real.pi_ne_zero]; ring
        rw [hlhs] at hge
        have ha_sq : (a : ℝ) ^ 2 = (a.natAbs : ℝ) ^ 2 := by rw [← sq_abs (a : ℝ), ← Int.cast_abs, ← Int.natCast_natAbs, Int.cast_natCast]
        have hpos : 0 < 16 * (a.natAbs : ℝ) ^ 2 := by have : 0 < a.natAbs := Int.natAbs_pos.mpr ha0; positivity
        have hle : 16 * (a.natAbs : ℝ) ^ 2 ≤ latTorusEig L m N (a, 0) := by nlinarith [sq_nonneg (L * m)]
        exact (inv_anti₀ hpos hle).trans_eq (by rw [mul_inv]; ring)
      have hfib := (Finset.sum_fiberwise_of_maps_to (s := (latFreq1D N).filter (fun a => a ≠ 0))
        (t := Finset.Icc 1 M) (g := Int.natAbs) (fun a ha => by
          simp only [Finset.mem_filter, latFreq1D, Finset.mem_Ico, Finset.mem_Icc] at ha ⊢; omega)
        (fun a => (latTorusEig L m N (a, 0))⁻¹)).symm
      rw [hfib]
      have hsum_j : ∑ j ∈ Finset.Icc 1 M, ∑ a ∈ ((latFreq1D N).filter (fun a => a ≠ 0)).filter (fun a => a.natAbs = j),
            (latTorusEig L m N (a, 0))⁻¹ ≤
          (1 / 8 : ℝ) * ∑ j ∈ Finset.Icc 1 M, ((j : ℝ) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ => ?_
        have hcard : (((latFreq1D N).filter (fun a => a ≠ 0)).filter (fun a => a.natAbs = j)).card ≤ 2 := by
          refine (Finset.card_le_card (t := ({(j : ℤ), -(j : ℤ)} : Finset ℤ)) fun a ha => by
            rcases Int.natAbs_eq_iff.mp (Finset.mem_filter.mp ha).2 with h | h <;> simp [h]).trans
            ((Finset.card_insert_le _ _).trans (by simp))
        calc ∑ a ∈ ((latFreq1D N).filter (fun a => a ≠ 0)).filter (fun a => a.natAbs = j), (latTorusEig L m N (a, 0))⁻¹
            ≤ ∑ _a ∈ ((latFreq1D N).filter (fun a => a ≠ 0)).filter (fun a => a.natAbs = j),
                (1 / 16 : ℝ) * ((j : ℝ) ^ 2)⁻¹ :=
              Finset.sum_le_sum fun a ha => by
                rw [← (Finset.mem_filter.mp ha).2]; exact hterm a (Finset.mem_filter.mp ha).1
          _ = ((((latFreq1D N).filter (fun a => a ≠ 0)).filter (fun a => a.natAbs = j)).card : ℝ) * ((1 / 16 : ℝ) * ((j : ℝ) ^ 2)⁻¹) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 2 * ((1 / 16 : ℝ) * ((j : ℝ) ^ 2)⁻¹) := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
          _ = (1 / 8 : ℝ) * ((j : ℝ) ^ 2)⁻¹ := by ring
      have htsum : ∑ j ∈ Finset.Icc 1 M, ((j : ℝ) ^ 2)⁻¹ ≤ ∑' j : ℕ, (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ := by
        have hs : Summable (fun j : ℕ => (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) :=
          (Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)).comp_injective Nat.succ_injective
        have hbij : ∑ j ∈ Finset.Icc 1 M, ((j : ℝ) ^ 2)⁻¹ = ∑ j ∈ Finset.range M, (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
          Finset.sum_nbij (fun j => j - 1) (fun j hj => by simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega)
            (fun a ha b hb h => by simp only [Finset.mem_coe, Finset.mem_Icc] at ha hb; dsimp only at h; omega)
            (fun k hk => ⟨k + 1, by simp only [Finset.mem_coe, Finset.mem_range, Finset.mem_Icc] at hk ⊢; omega, by dsimp only; omega⟩)
            (fun j hj => by simp only [Finset.mem_Icc] at hj; rw [Nat.sub_add_cancel hj.1])
        rw [hbij]; exact hs.sum_le_tsum _ fun _ _ => by positivity
      exact hsum_j.trans (mul_le_mul_of_nonneg_left htsum (by norm_num))
    have hsplit_ax : (latFreq2D N).filter (fun k => ¬(k.1 ≠ 0 ∧ k.2 ≠ 0)) =
        insert ((0, 0) : ℤ × ℤ) ((((latFreq1D N).filter (· ≠ 0)).image fun a => (a, (0 : ℤ))) ∪
          (((latFreq1D N).filter (· ≠ 0)).image fun b => ((0 : ℤ), b))) := by
      ext ⟨a, b⟩; simp only [Finset.mem_filter, latFreq2D, Finset.mem_product, Finset.mem_insert,
        Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, hb⟩, hnot⟩
        by_cases ha0 : a = 0
        · by_cases hb0 : b = 0
          · exact Or.inl ⟨ha0, hb0⟩
          · exact Or.inr (Or.inr ⟨b, ⟨hb, hb0⟩, ha0.symm, rfl⟩)
        · have hb0 : b = 0 := by tauto
          exact Or.inr (Or.inl ⟨a, ⟨ha, ha0⟩, rfl, hb0.symm⟩)
      · rintro (⟨rfl, rfl⟩ | ⟨a', ⟨ha', ha'0⟩, rfl, rfl⟩ | ⟨b', ⟨hb', hb'0⟩, rfl, rfl⟩)
        · exact ⟨⟨zero_mem_latFreq1D hN, zero_mem_latFreq1D hN⟩, by simp⟩
        · exact ⟨⟨ha', zero_mem_latFreq1D hN⟩, by simp⟩
        · exact ⟨⟨zero_mem_latFreq1D hN, hb'⟩, by simp⟩
    have hnotmem : ((0, 0) : ℤ × ℤ) ∉ (((latFreq1D N).filter (· ≠ 0)).image fun a => (a, (0 : ℤ))) ∪
        (((latFreq1D N).filter (· ≠ 0)).image fun b => ((0 : ℤ), b)) := by simp
    have hdisj : Disjoint (((latFreq1D N).filter (· ≠ 0)).image fun a => (a, (0 : ℤ)))
        (((latFreq1D N).filter (· ≠ 0)).image fun b => ((0 : ℤ), b)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_image, Finset.mem_filter] at hk1 hk2
      obtain ⟨a, ⟨_, ha0⟩, rfl⟩ := hk1; obtain ⟨b, _, h⟩ := hk2
      exact ha0 (Prod.mk.inj h).1.symm
    rw [hsplit_ax, Finset.sum_insert hnotmem, Finset.sum_union hdisj,
      Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).1),
      Finset.sum_image (fun _ _ _ _ h => (Prod.mk.inj h).2)]
    have h00 : (latTorusEig L m N (0, 0))⁻¹ = (L * m)⁻¹ ^ 2 := by
      rw [latTorusEig_eq hL.ne', inv_pow]; simp
    have hsym : ∑ b ∈ (latFreq1D N).filter (· ≠ 0), (latTorusEig L m N (0, b))⁻¹ =
        ∑ a ∈ (latFreq1D N).filter (· ≠ 0), (latTorusEig L m N (a, 0))⁻¹ :=
      Finset.sum_congr rfl fun b _ => by rw [latTorusEig_eq hL.ne', latTorusEig_eq hL.ne', add_comm (Real.sin _ ^ 2)]
    rw [h00, hsym]; unfold latFreeVarDiffBound; linarith
  have hfull : latFullVar L m N =
      ∑ k ∈ (latFreq2D N).filter (fun k => k.1 ≠ 0 ∧ k.2 ≠ 0), (latTorusEig L m N k)⁻¹ +
      ∑ k ∈ (latFreq2D N).filter (fun k => ¬(k.1 ≠ 0 ∧ k.2 ≠ 0)), (latTorusEig L m N k)⁻¹ := by
    unfold latFullVar latVar; rw [latCutoffModes_eq_full, Finset.sum_filter_add_sum_filter_not]
  linarith

end

end SymmetryPhysics.QFT2D.Phi42D
