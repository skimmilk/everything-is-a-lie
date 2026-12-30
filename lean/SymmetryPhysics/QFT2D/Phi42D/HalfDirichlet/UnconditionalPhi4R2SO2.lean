/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDLimitAndSO2
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDOSRealTime
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDConv
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDTorus

/-!
# Unconditional Infinite-Volume Continuum `φ⁴₂` Schwinger Functions with Exact `ISO(2)` / `SO(2)` Invariance

Assembles the unconditional Half-Dirichlet continuum monotonicity (`dirHDSchwingerSet_monotone_nonneg`)
and volume-uniform upper bound (`dirHDSchwingerSet_bdd_above_nonneg`) to instantiate
`DirichletHDMonotoneAndBounded` for every mass `m > 0` and coupling `lam ≥ 0`, yielding the
unconditional infinite-volume continuum `φ⁴₂` Schwinger family `phi4R2HDSchwinger` on `ℝ²`:

1. **Unconditional Half-Dirichlet Monotonicity & Upper Bound (`unconditionalDirichletHDMonotoneAndBounded`):**
   discharges `DirichletHDMonotoneAndBounded m hm lam hlam` unconditionally for all `m > 0` and `lam ≥ 0`.
2. **Subsequence-Free, Shape-Independent Convergence (`phi4R2HDSchwinger`,
   `phi4R2HDSchwinger_tendsto_of_cofinal`, `phi4R2HDSchwinger_axis_vs_rotated_45_witness`):**
   full-sequence convergence along every cofinal exhaustion by rotated squares on all `TestFnR2`
   (arbitrary sign), with concrete witness showing axis-aligned and `45°`-rotated squares converge
   to the same `SO(2)`-invariant limit.
3. **Exact Euclidean `ISO(2) = ℝ² ⋊ SO(2)` Invariance, Symmetry, and OS Positivity
   (`phi4R2HDSchwinger_euclidAct`, `phi4R2HDSchwinger_rotate`, `phi4R2HDSchwinger_translate`,
   `phi4R2HDSchwinger_zero`, `phi4R2HDSchwinger_perm`, `phi4R2HDSchwinger_update_sub`,
   `phi4R2HD_os_reflection_positivity`):**
   exact `ISO(2)` invariance, normalization, permutation symmetry, multilinearity, and infinite-volume
   Osterwalder–Schrader reflection positivity on all `PosPolyR2`.
4. **Strict Positivity of the Two-Point Function, Real-Time Evolution & Master Theorem
   (`phi4R2HDSchwinger_twoPoint_pos`, `unconditional_phi4_2d_R2_SO2_master`,
   `unconditional_phi4_2d_R2_os_realtime_master`):**
   proves `0 < phi4R2HDSchwinger m hm lam hlam 2 (fun _ => TestFnR2.smoothBumpR2 1)` for every
   `m > 0` and `lam ≥ 0` (note: strict non-Gaussianity `u₄ < 0` for `lam > 0` on this limit
   is not proved here), bundles all infinite-volume properties, and instantiates the OS Hilbert
   space, real-time unitary group `e^{-i t H}`, and conditional mass-gap spectral bridge
   (`ContinuumHDOSRealTime`) unconditionally.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Topology InnerProductSpace
open MeasureTheory ProbabilityTheory Filter Set

noncomputable section

/-! ### 1. Unconditional `DirichletHDMonotoneAndBounded` Instance -/

/-- Unconditional Half-Dirichlet region monotonicity and volume-uniform upper bound on rotated
open squares for every mass `m > 0` and coupling `lam ≥ 0`. -/
theorem unconditionalDirichletHDMonotoneAndBounded (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam) :
    DirichletHDMonotoneAndBounded m hm lam hlam :=
  ⟨dirHDSchwingerSet_monotone_nonneg hm hlam, dirHDSchwingerSet_bdd_above_nonneg hm hlam⟩

/-! ### 2. Unconditional Infinite-Volume Continuum `φ⁴₂` Schwinger Family -/

/-- Unconditional infinite-volume continuum Half-Dirichlet `φ⁴₂` `n`-point Schwinger function on `ℝ²`
for arbitrary `f : Fin n → TestFnR2`. -/
def phi4R2HDSchwinger (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (n : ℕ) (f : Fin n → TestFnR2) : ℝ :=
  dirHDInfSchwinger m hm lam hlam n f

/-- **Unconditional Full-Sequence, Shape-Independent Convergence:**
for EVERY `m > 0`, `lam ≥ 0`, EVERY cofinal sequence `Λ : ℕ → Set (ℝ × ℝ)` of rotated open squares,
and EVERY `f : Fin n → TestFnR2` (of arbitrary sign), the full sequence of finite-volume Half-Dirichlet
Schwinger functions converges to `phi4R2HDSchwinger m hm lam hlam n f` without subsequence extraction. -/
theorem phi4R2HDSchwinger_tendsto_of_cofinal {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {Λ : ℕ → Set (ℝ × ℝ)} (hΛsq : ∀ k, IsDirSquare (Λ k)) (hΛcof : IsCofinalRegions (0 : ℝ × ℝ) Λ)
    (n : ℕ) (f : Fin n → TestFnR2) :
    Tendsto (fun k => dirHDSchwingerSet m hm lam hlam (Λ k) n f) atTop
      (𝓝 (phi4R2HDSchwinger m hm lam hlam n f)) :=
  dirHDInfSchwinger_tendsto_of_cofinal
    (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) hΛsq hΛcof n f

/-- Concrete unconditional shape-independence witness: axis-aligned squares `dirSquare 0 (0, 0) (k + 1)`
and `45°`-rotated squares `dirSquare (π / 4) (0, 0) (k + 1)` converge along the full sequence to the
exact same `SO(2)`-invariant infinite-volume 2-point Schwinger value on `smoothBumpR2 1`. -/
theorem phi4R2HDSchwinger_axis_vs_rotated_45_witness {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) :
    Tendsto (fun k : ℕ => dirHDSchwingerSet m hm lam hlam (dirSquare 0 (0, 0) ((k : ℝ) + 1)) 2
        (fun _ => TestFnR2.smoothBumpR2 1))
      atTop (𝓝 (phi4R2HDSchwinger m hm lam hlam 2 (fun _ => TestFnR2.smoothBumpR2 1))) ∧
    Tendsto (fun k : ℕ => dirHDSchwingerSet m hm lam hlam (dirSquare (Real.pi / 4) (0, 0) ((k : ℝ) + 1)) 2
        (fun _ => TestFnR2.smoothBumpR2 1))
      atTop (𝓝 (phi4R2HDSchwinger m hm lam hlam 2 (fun _ => TestFnR2.smoothBumpR2 1))) ∧
    phi4R2HDSchwinger m hm lam hlam 2 (fun _ => (TestFnR2.smoothBumpR2 1).rotate (Real.pi / 4)) =
      phi4R2HDSchwinger m hm lam hlam 2 (fun _ => TestFnR2.smoothBumpR2 1) :=
  dirHD_axis_vs_rotated_limit_witness
    (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) (Real.pi / 4)

/-- **Unconditional Exact `ISO(2) = ℝ² ⋊ SO(2)` Invariance** on all `TestFnR2` of arbitrary sign. -/
theorem phi4R2HDSchwinger_euclidAct {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    (θ : ℝ) (a : ℝ × ℝ) (n : ℕ) (f : Fin n → TestFnR2) :
    phi4R2HDSchwinger m hm lam hlam n (fun i => (f i).euclidAct θ a) =
      phi4R2HDSchwinger m hm lam hlam n f :=
  dirHDInfSchwinger_euclidAct (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) θ a n f

/-- **Unconditional Exact `SO(2)` Rotational Invariance** on all `TestFnR2` of arbitrary sign. -/
theorem phi4R2HDSchwinger_rotate {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    (θ : ℝ) (n : ℕ) (f : Fin n → TestFnR2) :
    phi4R2HDSchwinger m hm lam hlam n (fun i => (f i).rotate θ) =
      phi4R2HDSchwinger m hm lam hlam n f :=
  dirHDInfSchwinger_rotate (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) θ n f

/-- **Unconditional Exact `ℝ²` Translation Invariance** on all `TestFnR2` of arbitrary sign. -/
theorem phi4R2HDSchwinger_translate {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    (a : ℝ × ℝ) (n : ℕ) (f : Fin n → TestFnR2) :
    phi4R2HDSchwinger m hm lam hlam n (fun i => (f i).translate a) =
      phi4R2HDSchwinger m hm lam hlam n f :=
  dirHDInfSchwinger_translate (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) a n f

theorem phi4R2HDSchwinger_zero {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    (f : Fin 0 → TestFnR2) :
    phi4R2HDSchwinger m hm lam hlam 0 f = 1 :=
  dirHDInfSchwinger_zero (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) f

theorem phi4R2HDSchwinger_perm {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → TestFnR2) :
    phi4R2HDSchwinger m hm lam hlam n (f ∘ σ) = phi4R2HDSchwinger m hm lam hlam n f :=
  dirHDInfSchwinger_perm (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) σ f

theorem phi4R2HDSchwinger_update_sub {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {n : ℕ} (f : Fin n → TestFnR2) (i₀ : Fin n) (g h : TestFnR2) :
    phi4R2HDSchwinger m hm lam hlam n (Function.update f i₀ (g - h)) =
      phi4R2HDSchwinger m hm lam hlam n (Function.update f i₀ g) -
        phi4R2HDSchwinger m hm lam hlam n (Function.update f i₀ h) :=
  dirHDInfSchwinger_update_sub (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) f i₀ g h

/-- **Unconditional Infinite-Volume Osterwalder–Schrader Reflection Positivity** on all `PosPolyR2`. -/
theorem phi4R2HD_os_reflection_positivity {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    (P : PosPolyR2) :
    0 ≤ dirHDInfOSBilinFun m hm lam hlam P P :=
  dirHDInf_os_reflection_positivity (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) P

/-! ### 3. Strict Positivity of the Two-Point Function (`0 < S₂(b, b)`) -/

private lemma integral_sin2D_one_one_bump_pos :
    0 < ∫ x in unitSquare, 2 * sin2D (1, 1) x * dirPullback 0 (0, 0) 4 (TestFnR2.smoothBumpR2 1) x := by
  let g := dirPullback 0 (0, 0) 4 (TestFnR2.smoothBumpR2 1)
  let h : ℝ × ℝ → ℝ := fun x => 2 * sin2D (1, 1) x * g x
  have hh_cont : Continuous h :=
    (continuous_const.mul (continuous_sin2D (1, 1))).mul (continuous_dirPullback 0 (0, 0) 4 _)
  have hh_int : IntegrableOn h unitSquare volume :=
    hh_cont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hh_nn : ∀ x ∈ unitSquare, 0 ≤ h x := fun x hx => by
    dsimp only [h, sin2D, sin1D]
    have h1 : 0 ≤ Real.sin (Real.pi * (1 : ℕ) * x.1) := by
      rw [Nat.cast_one, mul_one]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx.1.1)
        (mul_le_of_le_one_right Real.pi_pos.le hx.1.2)
    have h2 : 0 ≤ Real.sin (Real.pi * (1 : ℕ) * x.2) := by
      rw [Nat.cast_one, mul_one]
      exact Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hx.2.1)
        (mul_le_of_le_one_right Real.pi_pos.le hx.2.2)
    have hg : 0 ≤ g x := TestFnR2.smoothBumpR2_nonneg 1 _
    simp only [Nat.one_ne_zero, ↓reduceIte]
    positivity
  rw [integral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_unitSquare).mpr (Eventually.of_forall hh_nn)) hh_int]
  let U : Set (ℝ × ℝ) := {x | 0 < h x} ∩ unitOpenSquare
  have hU_open : IsOpen U := (isOpen_lt continuous_const hh_cont).inter (isOpen_Ioo.prod isOpen_Ioo)
  have hhalf_val : 0 < h ((1 / 2 : ℝ), (1 / 2 : ℝ)) := by
    have hsin : Real.sin (Real.pi * ((1 : ℕ) : ℝ) * (1 / 2 : ℝ)) = 1 := by
      rw [Nat.cast_one, mul_one, show Real.pi * (1 / 2 : ℝ) = Real.pi / 2 by ring, Real.sin_pi_div_two]
    have hg : g ((1 / 2 : ℝ), (1 / 2 : ℝ)) = 1 := by
      have hpt : unitToDirSquare 0 (0, 0) 4 ((1 / 2 : ℝ), (1 / 2 : ℝ)) = ((0 : ℝ), (0 : ℝ)) := by
        unfold unitToDirSquare euclidIsom rot2D; ext <;> simp
      unfold g dirPullback; rw [hpt]
      exact TestFnR2.smoothBumpR2_eq_one 1 (by norm_num) (by norm_num)
    dsimp only [h, sin2D, sin1D]
    simp only [Nat.one_ne_zero, ↓reduceIte, hsin, hg, mul_one]
    have h2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  have hU_ne : U.Nonempty := ⟨((1 / 2 : ℝ), (1 / 2 : ℝ)), hhalf_val, ⟨by norm_num, by norm_num⟩, ⟨by norm_num, by norm_num⟩⟩
  have hU_sub : U ⊆ Function.support h ∩ unitSquare := fun x hx =>
    ⟨ne_of_gt hx.1, ⟨hx.2.1.1.le, hx.2.1.2.le⟩, ⟨hx.2.2.1.le, hx.2.2.2.le⟩⟩
  rw [Measure.restrict_apply' measurableSet_unitSquare]
  exact lt_of_lt_of_le (hU_open.measure_pos volume hU_ne) (measure_mono hU_sub)

private lemma integral_phiDirSquare_bump_sq_pos {m : ℝ} (hm : 0 < m) :
    0 < ∫ ω, (phiDirSquare m hm 0 (0, 0) 4 (by norm_num) (TestFnR2.smoothBumpR2 1) ω) ^ 2
      ∂gffMeasure (2 * (4 * m)) (by positivity) := by
  have hm4 : 0 < 4 * m := by positivity
  have h2m4 : 0 < 2 * (4 * m) := by positivity
  let μ := gffMeasure (2 * (4 * m)) h2m4
  let b := TestFnR2.smoothBumpR2 1
  let g := dirPullback 0 (0, 0) 4 b
  have hg_m := measurable_dirPullback 0 (0, 0) 4 b
  have hg_i := (integrableOn_dirPullback 0 (0, 0) 4 b).1
  have hg_s := (integrableOn_dirPullback 0 (0, 0) 4 b).2
  have hlim_Lp := tendsto_dirWickLp (4 * m) hm4 (by omega : 1 ≤ 1) hg_m hg_i hg_s
  have hlim_sq : Tendsto (fun K : ℕ => ∫ ω, (dirWick (4 * m) K 1 g ω) ^ 2 ∂μ) atTop
      (𝓝 (∫ ω, (phiDirUnit (4 * m) hm4 hg_m hg_i hg_s ω) ^ 2 ∂μ)) := by
    have hnorm : Tendsto (fun K : ℕ => ‖dirWickLp (4 * m) hm4 K 1 hg_i‖ ^ 2) atTop
        (𝓝 (‖dirWickLimit (4 * m) hm4 (by omega : 1 ≤ 1) hg_m hg_i hg_s‖ ^ 2)) :=
      (continuous_norm.pow 2).continuousAt.tendsto.comp hlim_Lp
    have hLp_sq : ∀ (f : Lp ℝ 2 μ), ‖f‖ ^ 2 = ∫ ω, (f ω) ^ 2 ∂μ := fun f => by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]
      exact integral_congr_ae (Eventually.of_forall fun ω => by dsimp only; rw [real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs])
    have hlim_eq : ∫ ω, (dirWickLimit (4 * m) hm4 (by omega : 1 ≤ 1) hg_m hg_i hg_s ω) ^ 2 ∂μ =
        ∫ ω, (phiDirUnit (4 * m) hm4 hg_m hg_i hg_s ω) ^ 2 ∂μ :=
      integral_congr_ae ((dirWickLimitRep_ae_eq (4 * m) hm4 (by omega : 1 ≤ 1) hg_m hg_i hg_s).symm.mono
        fun ω hω => by dsimp only [phiDirUnit]; rw [hω])
    rw [hLp_sq, hlim_eq] at hnorm
    refine hnorm.congr fun K => ?_
    rw [hLp_sq]
    exact integral_congr_ae ((MemLp.coeFn_toLp (memLp_dirWick (4 * m) hm4 K 1 hg_i 2 (by simp))).mono
      fun ω hω => by dsimp only [dirWickLp] at hω ⊢; rw [hω])
  let c₀ : ℝ := (gffEig (2 * (4 * m)) ((1 : ℤ), (1 : ℤ)))⁻¹ *
    (∫ x in unitSquare, 2 * sin2D (1, 1) x * g x) ^ 2
  have hc₀_pos : 0 < c₀ :=
    mul_pos (inv_pos.mpr (gffEig_pos h2m4 ((1 : ℤ), (1 : ℤ)))) (sq_pos_of_pos integral_sin2D_one_one_bump_pos)
  have hge_c₀ : ∀ K : ℕ, 1 ≤ K → c₀ ≤ ∫ ω, (dirWick (4 * m) K 1 g ω) ^ 2 ∂μ := fun K hK => by
    have hsq_eq : ∫ ω, (dirWick (4 * m) K 1 g ω) ^ 2 ∂μ =
        ∫ x in unitSquare, ∫ y in unitSquare, dirCov (4 * m) K x y * (g x * g y) := by
      have h1 := integral_dirWick_mul_eq (4 * m) hm4 (le_rfl : K ≤ K) 1 hg_m hg_i
      simp only [Nat.factorial_one, Nat.cast_one, one_mul, pow_one, ← sq] at h1
      exact h1
    rw [hsq_eq]
    have hterm_int : ∀ k : ℤ × ℤ, IntegrableOn (fun x => 2 * sin2D (k.1.toNat, k.2.toNat) x * g x) unitSquare volume :=
      fun k => ((continuous_const.mul (continuous_sin2D _)).mul (continuous_dirPullback 0 (0, 0) 4 b)).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    have hinner : ∀ x : ℝ × ℝ, ∫ y in unitSquare, dirCov (4 * m) K x y * (g x * g y) =
        ∑ k ∈ posBox2D K, ((gffEig (2 * (4 * m)) k)⁻¹ * (∫ y in unitSquare, 2 * sin2D (k.1.toNat, k.2.toNat) y * g y)) *
          (2 * sin2D (k.1.toNat, k.2.toNat) x * g x) := fun x => by
      have hrew : (fun y => dirCov (4 * m) K x y * (g x * g y)) =
          fun y => ∑ k ∈ posBox2D K, ((gffEig (2 * (4 * m)) k)⁻¹ * (2 * sin2D (k.1.toNat, k.2.toNat) x * g x)) *
            (2 * sin2D (k.1.toNat, k.2.toNat) y * g y) := funext fun y => by
        unfold dirCov; rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun k _ => by ring
      rw [hrew, integral_finsetSum _ fun k _ => (hterm_int k).const_mul _]
      exact Finset.sum_congr rfl fun k _ => by rw [integral_const_mul]; ring
    simp_rw [hinner]
    rw [integral_finsetSum _ fun k _ => (hterm_int k).const_mul _]
    have hsum_eq : (∑ k ∈ posBox2D K, ∫ x in unitSquare,
        ((gffEig (2 * (4 * m)) k)⁻¹ * (∫ y in unitSquare, 2 * sin2D (k.1.toNat, k.2.toNat) y * g y)) *
          (2 * sin2D (k.1.toNat, k.2.toNat) x * g x)) =
        ∑ k ∈ posBox2D K, (gffEig (2 * (4 * m)) k)⁻¹ * (∫ x in unitSquare, 2 * sin2D (k.1.toNat, k.2.toNat) x * g x) ^ 2 :=
      Finset.sum_congr rfl fun k _ => by rw [integral_const_mul]; ring
    rw [hsum_eq]
    have hmem : ((1 : ℤ), (1 : ℤ)) ∈ posBox2D K := by
      simp only [posBox2D, Finset.mem_product, Finset.mem_Icc]; omega
    exact Finset.single_le_sum
      (f := fun k : ℤ × ℤ => (gffEig (2 * (4 * m)) k)⁻¹ * (∫ x in unitSquare, 2 * sin2D (k.1.toNat, k.2.toNat) x * g x) ^ 2)
      (fun k _ => mul_nonneg (inv_nonneg.mpr (gffEig_pos h2m4 k).le) (sq_nonneg _)) hmem
  have hunit_pos : 0 < ∫ ω, (phiDirUnit (4 * m) hm4 hg_m hg_i hg_s ω) ^ 2 ∂μ :=
    lt_of_lt_of_le hc₀_pos (ge_of_tendsto hlim_sq (eventually_atTop.mpr ⟨1, hge_c₀⟩))
  have hscale : ∫ ω, (phiDirSquare m hm 0 (0, 0) 4 (by norm_num) b ω) ^ 2 ∂μ =
      (4 : ℝ) ^ 4 * ∫ ω, (phiDirUnit (4 * m) hm4 hg_m hg_i hg_s ω) ^ 2 ∂μ := by
    rw [← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun ω => by unfold phiDirSquare; ring)
  rw [hscale]; positivity

/-- **Strict Positivity of the Two-Point Function:** for EVERY mass `m > 0` and coupling `lam ≥ 0`,
the unconditional infinite-volume 2-point Schwinger function on `smoothBumpR2 1` is strictly positive. -/
theorem phi4R2HDSchwinger_twoPoint_pos {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) :
    0 < phi4R2HDSchwinger m hm lam hlam 2 (fun _ => TestFnR2.smoothBumpR2 1) := by
  let b := TestFnR2.smoothBumpR2 1
  have hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
  have hsq : IsDirSquare (dirSquare 0 (0, 0) 4) := ⟨0, (0, 0), 4, by norm_num, rfl⟩
  have hge_fin : dirHDSchwinger m hm lam hlam 0 (0, 0) 4 (by norm_num) 2 (fun _ => b) ≤
      phi4R2HDSchwinger m hm lam hlam 2 (fun _ => b) := by
    rw [phi4R2HDSchwinger, dirHDInfSchwinger_eq_sSup_of_nonneg hMB _ (fun _ x => TestFnR2.smoothBumpR2_nonneg 1 x),
      ← dirHDSchwingerSet_dirSquare m hm lam hlam 0 (0, 0) 4 (by norm_num) 2 (fun _ => b)]
    obtain ⟨M, hM⟩ := hMB.bdd_above_nonneg (fun _ : Fin 2 => b) (fun _ x => TestFnR2.smoothBumpR2_nonneg 1 x)
    exact le_csSup ⟨M, fun _ ⟨Ω, hΩ, hy⟩ => hy ▸ hM Ω hΩ⟩ ⟨dirSquare 0 (0, 0) 4, hsq, rfl⟩
  refine lt_of_lt_of_le ?_ hge_fin
  have h4 : (0 : ℝ) < 4 := by norm_num
  have hLm : 0 < 4 * m := mul_pos h4 hm
  let μ := gffMeasure (2 * (4 * m)) (by positivity)
  let F : GFFSample → ℝ := fun ω =>
    Real.exp (-((4 : ℝ) ^ 2 * lam) * dirHDActionUnit (4 * m) hLm ω) *
      (phiDirSquare m hm 0 (0, 0) 4 h4 b ω) ^ 2
  have hrew : dirHDSchwinger m hm lam hlam 0 (0, 0) 4 h4 2 (fun _ => b) =
      (dirHDPartition m hm 4 h4 lam)⁻¹ * ∫ ω, F ω ∂μ := by
    unfold dirHDSchwinger
    rw [integral_dirHDMeasure_eq m hm 4 h4 hlam]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
    simp only [F, Fin.prod_univ_two, sq]
  rw [hrew]
  refine mul_pos (inv_pos.mpr (dirHDPartition_pos m hm 4 h4 hlam)) ?_
  have hF_int : Integrable F μ := by
    have hprod_int := integrable_prod_phiDirSquare_dirHDMeasure m hm 4 h4 hlam 0 (0, 0) (fun _ : Fin 2 => b)
    have hne0 : ENNReal.ofReal (dirHDPartition m hm 4 h4 lam)⁻¹ ≠ 0 :=
      (ENNReal.ofReal_pos.mpr (inv_pos.mpr (dirHDPartition_pos m hm 4 h4 hlam))).ne'
    have hfm : Measurable (fun ω => ENNReal.ofReal (Real.exp (-((4 : ℝ) ^ 2 * lam) * dirHDActionUnit (4 * m) hLm ω))) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_const.mul (measurable_dirHDActionUnit (4 * m) hLm)))
    rw [dirHDMeasure, integrable_smul_measure hne0 ENNReal.ofReal_ne_top,
      integrable_withDensity_iff hfm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)] at hprod_int
    exact hprod_int.congr (Eventually.of_forall fun ω => by
      dsimp only [F, Pi.mul_apply]
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, Fin.prod_univ_two, mul_comm, ← sq])
  rw [integral_pos_iff_support_of_nonneg (fun ω => mul_nonneg (Real.exp_pos _).le (sq_nonneg _)) hF_int]
  have hsup : Function.support F = Function.support (fun ω => (phiDirSquare m hm 0 (0, 0) 4 h4 b ω) ^ 2) := by
    ext ω; simp only [Function.mem_support, F, mul_ne_zero_iff]; exact and_iff_right (Real.exp_ne_zero _)
  rw [hsup]
  have hphi2_int : Integrable (fun ω => (phiDirSquare m hm 0 (0, 0) 4 h4 b ω) ^ 2) μ :=
    ((memLp_phiDirUnit_all (4 * m) hLm _ _ _ 2 (by simp)).const_mul ((4 : ℝ) ^ 2)).integrable_sq
  exact (integral_pos_iff_support_of_nonneg (fun _ => sq_nonneg _) hphi2_int).mp (integral_phiDirSquare_bump_sq_pos hm)

/-! ### 4. Unconditional Master Theorem -/

/-- **Unconditional Infinite-Volume Continuum `φ⁴₂` on `ℝ²` with Exact `ISO(2)` / `SO(2)` Invariance:**
for EVERY mass `m > 0` and coupling `lam ≥ 0`, the infinite-volume continuum Half-Dirichlet `φ⁴₂`
Schwinger family `phi4R2HDSchwinger m hm lam hlam` satisfies simultaneously:
1. Subsequence-free, shape-independent convergence along EVERY cofinal exhaustion by rotated squares
   on all `TestFnR2` of arbitrary sign;
2. Exact full Euclidean `ISO(2) = ℝ² ⋊ SO(2)` invariance (`SO(2)` rotations and `ℝ²` translations)
   on all `TestFnR2`;
3. Exact infinite-volume Osterwalder–Schrader reflection positivity on all `PosPolyR2`;
4. Strict positivity of the two-point function: `0 < S₂(smoothBumpR2 1, smoothBumpR2 1)`. -/
theorem unconditional_phi4_2d_R2_SO2_master {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) :
    (∀ {Λ : ℕ → Set (ℝ × ℝ)}, (∀ k, IsDirSquare (Λ k)) → IsCofinalRegions (0 : ℝ × ℝ) Λ →
      ∀ (n : ℕ) (f : Fin n → TestFnR2),
        Tendsto (fun k => dirHDSchwingerSet m hm lam hlam (Λ k) n f) atTop
          (𝓝 (phi4R2HDSchwinger m hm lam hlam n f))) ∧
    (∀ (θ : ℝ) (a : ℝ × ℝ) (n : ℕ) (f : Fin n → TestFnR2),
      phi4R2HDSchwinger m hm lam hlam n (fun i => (f i).euclidAct θ a) =
        phi4R2HDSchwinger m hm lam hlam n f) ∧
    (∀ P : PosPolyR2, 0 ≤ dirHDInfOSBilinFun m hm lam hlam P P) ∧
    0 < phi4R2HDSchwinger m hm lam hlam 2 (fun _ => TestFnR2.smoothBumpR2 1) :=
  ⟨fun hΛsq hΛcof n f => phi4R2HDSchwinger_tendsto_of_cofinal hm hlam hΛsq hΛcof n f,
   fun θ a n f => phi4R2HDSchwinger_euclidAct hm hlam θ a n f,
   fun P => phi4R2HD_os_reflection_positivity hm hlam P,
   phi4R2HDSchwinger_twoPoint_pos hm hlam⟩

/-- **Unconditional Real-Time Evolution & Spectral-Gap Bridge:**
instantiates `dirHD_os_realtime_master` unconditionally via `unconditionalDirichletHDMonotoneAndBounded`,
delivering the OS Hilbert space, strongly continuous `T_t` and `U_a`, holomorphic `T_z`, real-time
unitary group `e^{-i t H}`, strict two-point positivity, and conditional mass-gap spectral bridge
for every mass `m > 0` and coupling `lam ≥ 0`. -/
theorem unconditional_phi4_2d_R2_os_realtime_master {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) :
    let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
    (∀ (θ : ℝ) (a : ℝ × ℝ) (n : ℕ) (f : Fin n → TestFnR2),
      dirHDInfSchwinger m hm lam hlam n (fun i => (f i).euclidAct θ a) =
        dirHDInfSchwinger m hm lam hlam n f) ∧
    (∀ u : DirHDOSHilbert m hm lam hlam hMB,
      Continuous (fun t : {t : ℝ // 0 ≤ t} => dirHDTransferCLM m hm lam hlam hMB t.1 t.2 u) ∧
      Continuous (fun a : ℝ => dirHDSpaceCLM m hm lam hlam hMB a u)) ∧
    (DifferentiableOn ℂ (dirHDTransferHolC m hm lam hlam hMB) {z : ℂ | 0 < z.re} ∧
     (∀ {z : ℂ}, 0 < z.re → ‖dirHDTransferHolC m hm lam hlam hMB z‖ ≤ 1) ∧
     (∀ u : DirHDOSHilbertC m hm lam hlam hMB, Continuous (fun t : ℝ => dirHDTimeUnitaryC m hm lam hlam hMB t u)) ∧
     (∀ t : ℝ, dirHDTimeUnitaryC m hm lam hlam hMB t (dirHDOSVacuumC m hm lam hlam hMB) =
       dirHDOSVacuumC m hm lam hlam hMB) ∧
     (∀ t a u, dirHDTimeUnitaryC m hm lam hlam hMB t (dirHDSpaceUnitaryC m hm lam hlam hMB a u) =
       dirHDSpaceUnitaryC m hm lam hlam hMB a (dirHDTimeUnitaryC m hm lam hlam hMB t u))) ∧
    (∀ P Q : PosPolyR2,
      DifferentiableOn ℂ (dirHDTimeCorr m hm lam hlam hMB P Q) {z : ℂ | 0 < z.re} ∧
      (∀ {z : ℂ}, 0 < z.re → ‖dirHDTimeCorr m hm lam hlam hMB P Q z‖ ≤
        ‖dirHDOSMkC m hm lam hlam hMB P‖ * ‖dirHDOSMkC m hm lam hlam hMB Q‖) ∧
      (∀ {t : ℝ} (ht : 0 < t), dirHDTimeCorr m hm lam hlam hMB P Q (t : ℂ) =
        (dirHDInfOSBilinFun m hm lam hlam P (posPolyTimeShift t ht.le Q) : ℂ)) ∧
      (∀ t : ℝ, Tendsto (dirHDTimeCorr m hm lam hlam hMB P Q)
        (𝓝[{z : ℂ | 0 < z.re}] (Complex.I * (t : ℂ)))
        (𝓝 ⟪dirHDOSMkC m hm lam hlam hMB P,
          dirHDTimeUnitaryC m hm lam hlam hMB t (dirHDOSMkC m hm lam hlam hMB Q)⟫_ℂ))) ∧
    (∀ {μ : ℝ}, 0 < μ →
      (∀ P : PosPolyR2, ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 ≤ t),
        |dirHDInfOSBilinFun m hm lam hlam P (posPolyTimeShift t ht P) -
          (dirHDVacuumExp m hm lam hlam P) ^ 2| ≤ C * Real.exp (-μ * t)) →
      (∀ (t : ℝ) (ht : 0 ≤ t) (u : DirHDOSHilbert m hm lam hlam hMB),
        u ∈ (ℝ ∙ dirHDOSVacuum m hm lam hlam hMB)ᗮ →
        ‖dirHDTransferCLM m hm lam hlam hMB t ht u‖ ≤ Real.exp (-μ * t) * ‖u‖) ∧
      (∀ (t : ℝ) (ht : 0 < t) (u : DirHDOSHilbert m hm lam hlam hMB),
        dirHDTransferCLM m hm lam hlam hMB t ht.le u = u ↔ u ∈ ℝ ∙ dirHDOSVacuum m hm lam hlam hMB)) ∧
    (∀ f : TestFnR2, (∀ x, 0 ≤ f.toFun x) → (∃ x, f.toFun x ≠ 0) →
      0 < dirHDInfSchwinger m hm lam hlam 2 ![f, f]) ∧
    (∃ P₂ : PosPolyR2, dirHDOSMkC m hm lam hlam hMB P₂ ≠ 0 ∧
      0 < (⟪dirHDOSVacuumC m hm lam hlam hMB, dirHDOSMkC m hm lam hlam hMB P₂⟫_ℂ).re ∧
      ∃ δ > 0, ∀ t : ℝ, |t| < δ →
        0 < (⟪dirHDOSMkC m hm lam hlam hMB P₂,
          dirHDTimeUnitaryC m hm lam hlam hMB t (dirHDOSMkC m hm lam hlam hMB P₂)⟫_ℂ).re) :=
  dirHD_os_realtime_master (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam)

end

end SymmetryPhysics.QFT2D.Phi42D
