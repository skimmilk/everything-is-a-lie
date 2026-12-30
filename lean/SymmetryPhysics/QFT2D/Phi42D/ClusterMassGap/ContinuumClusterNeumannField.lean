/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterNeumannBlock
import SymmetryPhysics.QFT2D.Phi42D.Lattice.LatticeTorusNelsonExp

/-!
# Single-Square `G₄`-Symmetrized Discrete Neumann Field and Wick Orthogonality

Realizes the single-square discrete Neumann GFF on `Fin M × Fin M` (spacing `δ = 1 / M`) as the
`G₄`-symmetrized projection of the `L = 2` periodic lattice torus GFF on `T²_{2, 2M}`:

- `sqNeuFieldCutoff`, `sqNeuField`, `sqNeuCovCutoff`, `sqNeuVarCutoff`, `sqNeuGFFMeasure`.
- `sqNeuCovCutoff_full`: exact agreement with `sqNeuCov M m` at full cutoff `K = 2 * M`.
- `sqNeuVarCutoff_le_log`: uniform-in-`(M, m ≥ 1)` logarithmic UV variance bound.
- `integral_wickPoly_sqNeuFieldCutoff_mul`: exact cross-cutoff Wick orthogonality under `gffMeasure 1`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix ComplexConjugate
open MeasureTheory ProbabilityTheory Filter Topology
open SymmetryPhysics.YangMills2D.WhiteNoise

noncomputable section

/-- `G₄`-symmetrized UV-cutoff discrete Neumann field on `Fin M × Fin M`, realized on `GFFSample`. -/
def sqNeuFieldCutoff (m : ℝ) (M K : ℕ) (ω : GFFSample) (x : Fin M × Fin M) : ℝ :=
  (1 / 2 : ℝ) * ∑ g : Bool × Bool, latFieldCutoff 2 m (2 * M) K ω (reflect2D M g (embedSq x))

/-- Full single-square discrete Neumann field (`K = 2 * M`) on `Fin M × Fin M`. -/
def sqNeuField (m : ℝ) (M : ℕ) (ω : GFFSample) (x : Fin M × Fin M) : ℝ :=
  sqNeuFieldCutoff m M (2 * M) ω x

/-- UV-cutoff single-square discrete Neumann covariance on `Fin M × Fin M`. -/
def sqNeuCovCutoff (m : ℝ) (M K : ℕ) (x y : Fin M × Fin M) : ℝ :=
  ∑ g : Bool × Bool, latCov 2 m (2 * M) K (embedSq x) (reflect2D M g (embedSq y))

/-- UV-cutoff single-square discrete Neumann diagonal variance `sqNeuCovCutoff m M K x x`. -/
def sqNeuVarCutoff (m : ℝ) (M K : ℕ) (x : Fin M × Fin M) : ℝ :=
  sqNeuCovCutoff m M K x x

/-- Single-square discrete Neumann GFF probability measure on `(Fin M × Fin M) → ℝ`. -/
def sqNeuGFFMeasure (m : ℝ) (M : ℕ) : Measure (Fin M × Fin M → ℝ) :=
  (gffMeasure 1 zero_lt_one).map (sqNeuField m M)

theorem measurable_sqNeuField (m : ℝ) (M : ℕ) : Measurable (sqNeuField m M) :=
  measurable_pi_lambda _ fun _ => measurable_const.mul (Finset.measurable_sum Finset.univ fun _ _ =>
    Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_pi_apply k))

instance instIsProbabilityMeasure_sqNeuGFFMeasure (m : ℝ) (M : ℕ) :
    IsProbabilityMeasure (sqNeuGFFMeasure m M) :=
  Measure.isProbabilityMeasure_map (measurable_sqNeuField m M).aemeasurable

theorem sqNeuCovCutoff_full {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (x y : Fin M × Fin M) :
    sqNeuCovCutoff m M (2 * M) x y = sqNeuCov M m x y :=
  (sqNeuCov_eq_sum_reflections hM hm x y).symm

/-- Monotonicity of `latVarLogConst 2 m` for `1 ≤ m`. -/
theorem latVarLogConst_le_of_one_le {m : ℝ} (hm1 : 1 ≤ m) :
    latVarLogConst 2 m ≤ latVarLogConst 2 1 := by
  unfold latVarLogConst
  have h1 : (0 : ℝ) < ((Real.pi / 2) * 2 * 1) ^ 2 := by positivity
  have h2 : ((Real.pi / 2) * 2 * 1) ^ 2 ≤ ((Real.pi / 2) * 2 * m) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by nlinarith [Real.pi_pos]) 2
  have hinv := inv_anti₀ h1 h2
  nlinarith [sq_nonneg Real.pi]

/-- Monotonicity of `latWickConvConst 2 m n` for `1 ≤ m`. -/
theorem latWickConvConst_le_of_one_le {m : ℝ} (hm1 : 1 ≤ m) (n : ℕ) :
    latWickConvConst 2 m n ≤ latWickConvConst 2 1 n := by
  unfold latWickConvConst
  have hmin : min ((2 * 1 : ℝ) ^ 2) 16 ≤ min ((2 * m) ^ 2) 16 :=
    min_le_min_right 16 (by nlinarith)
  have hpos : (0 : ℝ) < min ((2 * 1 : ℝ) ^ 2) 16 := by norm_num
  have hinv : (min ((2 * m) ^ 2) 16)⁻¹ ≤ (min ((2 * 1 : ℝ) ^ 2) 16)⁻¹ := inv_anti₀ hpos hmin
  split_ifs
  · exact hinv
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hinv n) (by positivity))
      (pow_nonneg (tsum_nonneg fun k => Real.rpow_nonneg (by unfold modeWeight; positivity) _) _)

/-- Uniform-in-`(M, m ≥ 1)` logarithmic UV variance bound for `sqNeuVarCutoff`. -/
theorem sqNeuVarCutoff_le_log {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm1 : 1 ≤ m) (K : ℕ)
    (x : Fin M × Fin M) :
    sqNeuVarCutoff m M K x ≤ 4 * latVarLogConst 2 1 * (1 + Real.log ((K : ℝ) + 1)) := by
  have hm : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  have h2M : 1 ≤ 2 * M := by omega
  have hterm : ∀ g : Bool × Bool, latCov 2 m (2 * M) K (embedSq x) (reflect2D M g (embedSq x)) ≤
      latVar 2 m (2 * M) K := fun g => by
    unfold latCov latVar
    refine Finset.sum_le_sum fun k _ => ?_
    have heig := inv_nonneg.mpr (latTorusEig_pos zero_lt_two hm (2 * M) k).le
    nlinarith [Real.cos_le_one (latPhase (2 * M) k (embedSq x) - latPhase (2 * M) k (reflect2D M g (embedSq x)))]
  have hsum : sqNeuVarCutoff m M K x ≤ 4 * latVar 2 m (2 * M) K := by
    unfold sqNeuVarCutoff sqNeuCovCutoff
    calc ∑ g : Bool × Bool, latCov 2 m (2 * M) K (embedSq x) (reflect2D M g (embedSq x))
        ≤ ∑ _g : Bool × Bool, latVar 2 m (2 * M) K := Finset.sum_le_sum fun g _ => hterm g
      _ = 4 * latVar 2 m (2 * M) K := by simp [Finset.sum_const, Fintype.card_prod, Fintype.card_bool]
  have hlog_nn : 0 ≤ 1 + Real.log ((K : ℝ) + 1) := by
    linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K] : (1 : ℝ) ≤ (K : ℝ) + 1)]
  calc sqNeuVarCutoff m M K x
      ≤ 4 * latVar 2 m (2 * M) K := hsum
    _ ≤ 4 * (latVarLogConst 2 m * (1 + Real.log ((K : ℝ) + 1))) :=
        mul_le_mul_of_nonneg_left (latVar_le_log zero_lt_two hm h2M K) (by norm_num)
    _ ≤ 4 * latVarLogConst 2 1 * (1 + Real.log ((K : ℝ) + 1)) := by
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (latVarLogConst_le_of_one_le hm1) hlog_nn) (by norm_num)

private lemma xor2_inj (c a b : Bool × Bool)
    (h : (xor c.1 a.1, xor c.2 a.2) = (xor c.1 b.1, xor c.2 b.2)) : a = b := by
  revert c a b h; decide

private lemma xor2_invol (c a : Bool × Bool) :
    (xor c.1 (xor c.1 a.1), xor c.2 (xor c.2 a.2)) = a := by
  revert c a; decide

theorem sqNeuCovCutoff_eq_quarter_sum {M : ℕ} (hM : 1 ≤ M) (m : ℝ) (K : ℕ) (x y : Fin M × Fin M) :
    sqNeuCovCutoff m M K x y = (1 / 4 : ℝ) * ∑ g₁ : Bool × Bool, ∑ g₂ : Bool × Bool,
      latCov 2 m (2 * M) K (reflect2D M g₁ (embedSq x)) (reflect2D M g₂ (embedSq y)) := by
  have hinner : ∀ g₁ : Bool × Bool,
      ∑ g₂ : Bool × Bool, latCov 2 m (2 * M) K (reflect2D M g₁ (embedSq x)) (reflect2D M g₂ (embedSq y)) =
        sqNeuCovCutoff m M K x y := fun g₁ => by
    unfold sqNeuCovCutoff
    refine Finset.sum_nbij (fun g₂ => (xor g₁.1 g₂.1, xor g₁.2 g₂.2))
      (fun _ _ => Finset.mem_univ _)
      (fun a _ b _ h => xor2_inj g₁ a b h)
      (fun g _ => ⟨(xor g₁.1 g.1, xor g₁.2 g.2), Finset.mem_univ _, xor2_invol g₁ g⟩)
      fun g₂ _ => by
        rw [← latCov_reflect2D hM m K g₁ (reflect2D M g₁ (embedSq x)), reflect2D_invol, reflect2D_comp]
  simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_bool, nsmul_eq_mul]
  norm_num; ring

/-- Exact cross-cutoff covariance computation for `sqNeuFieldCutoff` modes. -/
theorem sqNeuFieldCutoff_cov_eq {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m)
    {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (x y : Fin M × Fin M) :
    let a : ℤ × ℤ → ℝ := fun k =>
      if k ∈ latCutoffModes (2 * M) K₁ then
        (1 / 2 : ℝ) * latModeCoeff 2 m (2 * M) k * ∑ g : Bool × Bool, latBasis (2 * M) k (reflect2D M g (embedSq x))
      else 0
    let b : ℤ × ℤ → ℝ := fun k =>
      (1 / 2 : ℝ) * latModeCoeff 2 m (2 * M) k * ∑ g : Bool × Bool, latBasis (2 * M) k (reflect2D M g (embedSq y))
    ∑ k ∈ latCutoffModes (2 * M) K₂, a k * b k * (gffEig 1 k)⁻¹ = sqNeuCovCutoff m M K₁ x y := by
  intro a b
  have h2M : 1 ≤ 2 * M := by omega
  have hsq : ∀ k, (latModeCoeff 2 m (2 * M) k) ^ 2 * (gffEig 1 k)⁻¹ = (latTorusEig 2 m (2 * M) k)⁻¹ := fun k => by
    unfold latModeCoeff
    rw [div_pow, Real.sq_sqrt (gffEig_pos zero_lt_one k).le, Real.sq_sqrt (latTorusEig_pos zero_lt_two hm (2 * M) k).le]
    field_simp [(gffEig_pos zero_lt_one k).ne', (latTorusEig_pos zero_lt_two hm (2 * M) k).ne']
  have hinv_neg : ∀ k, (latTorusEig 2 m (2 * M) (negMod (2 * M) k))⁻¹ = (latTorusEig 2 m (2 * M) k)⁻¹ := fun k => by
    rw [latTorusEig_negMod (by norm_num) m (2 * M) k]
  have hfilt : ∑ k ∈ latCutoffModes (2 * M) K₂, a k * b k * (gffEig 1 k)⁻¹ =
      (1 / 4 : ℝ) * ∑ g₁ : Bool × Bool, ∑ g₂ : Bool × Bool,
        ∑ k ∈ latCutoffModes (2 * M) K₁, (latTorusEig 2 m (2 * M) k)⁻¹ *
          (latBasis (2 * M) k (reflect2D M g₁ (embedSq x)) * latBasis (2 * M) k (reflect2D M g₂ (embedSq y))) := by
    rw [Finset.sum_congr rfl fun k _ => (by
        by_cases hk : k ∈ latCutoffModes (2 * M) K₁
        · simp only [a, b, hk, ↓reduceIte]
          have heq : ((1 / 2 : ℝ) * latModeCoeff 2 m (2 * M) k * ∑ g₁, latBasis (2 * M) k (reflect2D M g₁ (embedSq x))) *
              ((1 / 2 : ℝ) * latModeCoeff 2 m (2 * M) k * ∑ g₂, latBasis (2 * M) k (reflect2D M g₂ (embedSq y))) * (gffEig 1 k)⁻¹ =
              (1 / 4 : ℝ) * ((latModeCoeff 2 m (2 * M) k) ^ 2 * (gffEig 1 k)⁻¹) *
                ((∑ g₁, latBasis (2 * M) k (reflect2D M g₁ (embedSq x))) * ∑ g₂, latBasis (2 * M) k (reflect2D M g₂ (embedSq y))) := by ring
          rw [heq, hsq k, Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun g₁ _ => ?_
          rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun g₂ _ => by ring
        · simp [a, hk] :
        a k * b k * (gffEig 1 k)⁻¹ = if k ∈ latCutoffModes (2 * M) K₁ then
          ∑ g₁ : Bool × Bool, ∑ g₂ : Bool × Bool, (1 / 4 : ℝ) * ((latTorusEig 2 m (2 * M) k)⁻¹ *
            (latBasis (2 * M) k (reflect2D M g₁ (embedSq x)) * latBasis (2 * M) k (reflect2D M g₂ (embedSq y)))) else 0),
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (latCutoffModes_mono (2 * M) hK)]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun g₁ _ => ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g₂ _ => by rw [← Finset.mul_sum]
  rw [hfilt]
  have hcos : ∀ g₁ g₂ : Bool × Bool,
      ∑ k ∈ latCutoffModes (2 * M) K₁, (latTorusEig 2 m (2 * M) k)⁻¹ *
        (latBasis (2 * M) k (reflect2D M g₁ (embedSq x)) * latBasis (2 * M) k (reflect2D M g₂ (embedSq y))) =
      latCov 2 m (2 * M) K₁ (reflect2D M g₁ (embedSq x)) (reflect2D M g₂ (embedSq y)) := fun g₁ g₂ =>
    sum_latBasis_mul_eq_cos h2M Finset.inter_subset_left (fun _ hk => latCutoffModes_negMod hk) _ hinv_neg _ _
  simp_rw [hcos]
  exact (sqNeuCovCutoff_eq_quarter_sum hM m K₁ x y).symm

theorem sqNeuVarCutoff_nonneg {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (K : ℕ)
    (x : Fin M × Fin M) : 0 ≤ sqNeuVarCutoff m M K x := by
  have h := sqNeuFieldCutoff_cov_eq hM hm (le_refl K) x x
  unfold sqNeuVarCutoff; rw [← h]
  refine Finset.sum_nonneg fun k hk => ?_
  simp only [hk, ↓reduceIte]
  exact mul_nonneg (mul_self_nonneg _) (inv_nonneg.mpr (gffEig_pos zero_lt_one k).le)

/-- Exact cross-cutoff Wick orthogonality for `sqNeuFieldCutoff` under `gffMeasure 1`. -/
theorem integral_wickPoly_sqNeuFieldCutoff_mul {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m)
    {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (n r : ℕ) (x y : Fin M × Fin M) :
    ∫ ω, wickPoly n (sqNeuVarCutoff m M K₁ x) (sqNeuFieldCutoff m M K₁ ω x) *
        wickPoly r (sqNeuVarCutoff m M K₂ y) (sqNeuFieldCutoff m M K₂ ω y) ∂gffMeasure 1 zero_lt_one =
      if n = r then (n.factorial : ℝ) * (sqNeuCovCutoff m M K₁ x y) ^ n else 0 := by
  let a : ℤ × ℤ → ℝ := fun k =>
    if k ∈ latCutoffModes (2 * M) K₁ then
      (1 / 2 : ℝ) * latModeCoeff 2 m (2 * M) k * ∑ g : Bool × Bool, latBasis (2 * M) k (reflect2D M g (embedSq x))
    else 0
  let b : ℤ × ℤ → ℝ := fun k =>
    (1 / 2 : ℝ) * latModeCoeff 2 m (2 * M) k * ∑ g : Bool × Bool, latBasis (2 * M) k (reflect2D M g (embedSq y))
  have hX : ∀ ω, linMode (latCutoffModes (2 * M) K₂) a ω = sqNeuFieldCutoff m M K₁ ω x := fun ω => by
    unfold linMode sqNeuFieldCutoff latFieldCutoff
    rw [Finset.sum_congr rfl fun k _ => (by
        by_cases hk : k ∈ latCutoffModes (2 * M) K₁
        · simp only [a, hk, ↓reduceIte]; rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun _ _ => by ring
        · simp [a, hk] :
        a k * ω k = if k ∈ latCutoffModes (2 * M) K₁ then
          ∑ g : Bool × Bool, (1 / 2 : ℝ) * (latModeCoeff 2 m (2 * M) k * latBasis (2 * M) k (reflect2D M g (embedSq x)) * ω k) else 0),
      ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr (latCutoffModes_mono (2 * M) hK),
      Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by rw [Finset.mul_sum]
  have hY : ∀ ω, linMode (latCutoffModes (2 * M) K₂) b ω = sqNeuFieldCutoff m M K₂ ω y := fun ω => by
    unfold linMode sqNeuFieldCutoff latFieldCutoff
    have hre : ∑ k ∈ latCutoffModes (2 * M) K₂, b k * ω k =
        ∑ k ∈ latCutoffModes (2 * M) K₂, ∑ g : Bool × Bool,
          (1 / 2 : ℝ) * (latModeCoeff 2 m (2 * M) k * latBasis (2 * M) k (reflect2D M g (embedSq y)) * ω k) :=
      Finset.sum_congr rfl fun k _ => by dsimp only [b]; rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    rw [hre, Finset.sum_comm, Finset.mul_sum]
    exact Finset.sum_congr rfl fun g _ => by rw [Finset.mul_sum]
  have hvX : ∑ k ∈ latCutoffModes (2 * M) K₂, (a k) ^ 2 * (gffEig 1 k)⁻¹ = sqNeuVarCutoff m M K₁ x := by
    have h1 := sqNeuFieldCutoff_cov_eq hM hm hK x x
    unfold sqNeuVarCutoff; rw [← h1]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k ∈ latCutoffModes (2 * M) K₁
    · simp only [a, hk, ↓reduceIte]; ring
    · simp [a, hk]
  have hvY : ∑ k ∈ latCutoffModes (2 * M) K₂, (b k) ^ 2 * (gffEig 1 k)⁻¹ = sqNeuVarCutoff m M K₂ y := by
    have h1 := sqNeuFieldCutoff_cov_eq hM hm (le_refl K₂) y y
    unfold sqNeuVarCutoff; rw [← h1]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [b, hk, ↓reduceIte]; ring
  have hcov : ∑ k ∈ latCutoffModes (2 * M) K₂, a k * b k * (gffEig 1 k)⁻¹ = sqNeuCovCutoff m M K₁ x y :=
    sqNeuFieldCutoff_cov_eq hM hm hK x y
  have hmain := integral_wickPoly_linMode_mul 1 zero_lt_one (latCutoffModes (2 * M) K₂) a b n r
  simp_rw [hX, hY, hvX, hvY, hcov] at hmain; exact hmain

end

end SymmetryPhysics.QFT2D.Phi42D
