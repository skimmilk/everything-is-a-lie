/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletOSInteracting
import SymmetryPhysics.QFT2D.Phi42D.Lattice.FullSequenceR2LimitAndSO2

/-!
# Continuum Half-Dirichlet `φ⁴₂` Full-Sequence Shape-Independent Limit, `ISO(2)` Invariance & OS Positivity

Upgrades the continuum Half-Dirichlet `φ⁴₂` Schwinger family `dirHDSchwingerSet` from finite
rotated squares `dirSquare θ a L` to a subsequence-free, region-shape-independent, exact
`ISO(2) = ℝ² ⋊ SO(2)`-invariant, Osterwalder–Schrader reflection-positive infinite-volume family
`dirHDInfSchwinger`, parameterized explicitly by the continuum GKS-II region monotonicity and
uniform upper bound hypothesis `DirichletHDMonotoneAndBounded`:

1. **Smooth Nonnegative Decomposition (`TestFnR2.exists_nonneg_sub`):**
   every smooth compactly supported test function `f : TestFnR2` decomposes as `f = f₊ - f₋`
   with `f₊, f₋ : TestFnR2` everywhere nonnegative.
2. **Cofinal Rotated-Square Exhaustions (`isCofinal_dirSquare_seq`, `isCofinal_euclidIsom_image`):**
   for any fixed angle `θ : ℝ` and center `a : ℝ × ℝ`, `k ↦ dirSquare θ a (k + 1)` is cofinal,
   and every Euclidean isometry preserves cofinality.
3. **Full-Sequence Convergence, Exact `ISO(2)` Invariance, and OS Reflection Positivity
   (`DirichletHDMonotoneAndBounded`, `dirHDInfSchwinger`, `dirHDInfSchwinger_tendsto_of_cofinal`,
   `dirHDInfSchwinger_euclidAct`, `dirHDInfSchwinger_rotate`, `dirHDInfSchwinger_translate`,
   `dirHDInf_os_reflection_positivity`):**
   extends convergence from nonnegative test functions to arbitrary `f : Fin n → TestFnR2` by
   multilinearity, proves full-sequence convergence along EVERY cofinal sequence of rotated squares
   without any subsequence choice, establishes exact `ISO(2)` (`ℝ² ⋊ SO(2)`) invariance on all
   `TestFnR2`, and passes finite-volume OS reflection positivity to `dirHDInfOSBilinFun`.
4. **Concrete Witnesses (`dirHD_finiteVolume_witness`, `dirHD_axis_vs_rotated_limit_witness`):**
   unconditional finite-volume `ISO(2)` covariance and OS positivity on `smoothBumpR2 1`, and
   axis-aligned vs. `θ`-rotated cofinal exhaustion convergence to the same `SO(2)`-invariant limit.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Topology
open MeasureTheory ProbabilityTheory Filter Set

noncomputable section

/-! ### 1. Smooth Nonnegative Decomposition on `TestFnR2` -/

/-- Every smooth compactly supported test function `f : TestFnR2` decomposes as `f = f₊ - f₋`
with `f₊, f₋ : TestFnR2` everywhere nonnegative. -/
theorem TestFnR2.exists_nonneg_sub (f : TestFnR2) :
    ∃ f_pos f_neg : TestFnR2, (∀ x, 0 ≤ f_pos.toFun x) ∧ (∀ x, 0 ≤ f_neg.toFun x) ∧ f = f_pos - f_neg := by
  let g : TestFnR2 := f.supNorm • TestFnR2.smoothBumpR2 f.suppRadius
  refine ⟨f + g, g, fun x => ?_, fun x => mul_nonneg f.supNorm_nonneg (TestFnR2.smoothBumpR2_nonneg _ x),
    by ext x; simp [g]⟩
  by_cases h : max |x.1| |x.2| ≤ (f.suppRadius : ℝ)
  · have h1 := TestFnR2.smoothBumpR2_eq_one f.suppRadius (le_trans (le_max_left _ _) h) (le_trans (le_max_right _ _) h)
    have hab := f.abs_le_supNorm x
    simp only [TestFnR2.add_toFun, TestFnR2.smul_toFun, g, h1, mul_one]; linarith [neg_le_abs (f.toFun x)]
  · push Not at h
    have h0 := f.eq_zero_of_suppRadius_le h.le
    simp only [TestFnR2.add_toFun, TestFnR2.smul_toFun, g, h0, zero_add]
    exact mul_nonneg f.supNorm_nonneg (TestFnR2.smoothBumpR2_nonneg _ x)

/-! ### 2. Cofinal Rotated-Square Exhaustions -/

/-- Every expanding sequence of squares `k ↦ dirSquare θ a (k + 1)` with arbitrary fixed rotation
`θ : ℝ` and center `a : ℝ × ℝ` is cofinal about `0 : ℝ × ℝ`. -/
theorem isCofinal_dirSquare_seq (θ : ℝ) (a : ℝ × ℝ) :
    IsCofinalRegions (0 : ℝ × ℝ) (fun k : ℕ => dirSquare θ a ((k : ℝ) + 1)) := by
  intro R hR
  obtain ⟨N, hN⟩ := exists_nat_gt (4 * (R + |a.1| + |a.2|))
  refine ⟨N, fun k hk x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hx
  have hx1 : |x.1| ≤ R := (le_max_left _ _).trans hx
  have hx2 : |x.2| ≤ R := (le_max_right _ _).trans hx
  let z : ℝ × ℝ := rot2D (-θ) (x.1 - a.1, x.2 - a.2)
  have hz_eq : euclidIsom θ a z = x := by
    change rot2D θ (rot2D (-θ) (x.1 - a.1, x.2 - a.2)) + a = x
    rw [rot2D_rot2D_neg]; ext <;> simp
  refine ⟨z, ?_, hz_eq⟩
  have hL : 4 * (R + |a.1| + |a.2|) < (k : ℝ) + 1 := by
    have hNk : (N : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hcs : ∀ u v : ℝ, |Real.cos (-θ) * u - Real.sin (-θ) * v| ≤ |u| + |v| := fun u v =>
    (abs_sub _ _).trans (by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
        (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)))
  have hsc : ∀ u v : ℝ, |Real.sin (-θ) * u + Real.cos (-θ) * v| ≤ |u| + |v| := fun u v =>
    (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _))
        (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)))
  have hxa1 : |x.1 - a.1| ≤ R + |a.1| := (abs_sub _ _).trans (by linarith)
  have hxa2 : |x.2 - a.2| ≤ R + |a.2| := (abs_sub _ _).trans (by linarith)
  have hz1 : |z.1| < ((k : ℝ) + 1) / 2 := (hcs (x.1 - a.1) (x.2 - a.2)).trans_lt (by linarith [abs_nonneg a.1, abs_nonneg a.2])
  have hz2 : |z.2| < ((k : ℝ) + 1) / 2 := (hsc (x.1 - a.1) (x.2 - a.2)).trans_lt (by linarith [abs_nonneg a.1, abs_nonneg a.2])
  have hb1 := abs_lt.mp hz1; have hb2 := abs_lt.mp hz2
  exact ⟨⟨by linarith, hb1.2⟩, ⟨by linarith, hb2.2⟩⟩

/-- Every Euclidean isometry `euclidIsom θ a` preserves cofinality of region sequences. -/
theorem isCofinal_euclidIsom_image (θ : ℝ) (a : ℝ × ℝ) {Λ : ℕ → Set (ℝ × ℝ)}
    (hΛ : IsCofinalRegions (0 : ℝ × ℝ) Λ) :
    IsCofinalRegions (0 : ℝ × ℝ) (fun k => euclidIsom θ a '' Λ k) := by
  intro R hR
  obtain ⟨N, hN⟩ := hΛ (2 * (R + |a.1| + |a.2|) + 1) (by positivity)
  refine ⟨N, fun k hk x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hx
  have hx1 : |x.1| ≤ R := (le_max_left _ _).trans hx
  have hx2 : |x.2| ≤ R := (le_max_right _ _).trans hx
  let z : ℝ × ℝ := rot2D (-θ) (x.1 - a.1, x.2 - a.2)
  have hz_eq : euclidIsom θ a z = x := by
    change rot2D θ (rot2D (-θ) (x.1 - a.1, x.2 - a.2)) + a = x
    rw [rot2D_rot2D_neg]; ext <;> simp
  refine ⟨z, hN k hk ?_, hz_eq⟩
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have hxa1 : |x.1 - a.1| ≤ R + |a.1| := (abs_sub _ _).trans (by linarith)
  have hxa2 : |x.2 - a.2| ≤ R + |a.2| := (abs_sub _ _).trans (by linarith)
  have hz1 : |z.1| ≤ |x.1 - a.1| + |x.2 - a.2| :=
    (abs_sub _ _).trans (by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _))
        (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)))
  have hz2 : |z.2| ≤ |x.1 - a.1| + |x.2 - a.2| :=
    (abs_add_le _ _).trans (by
      rw [abs_mul, abs_mul]
      exact add_le_add (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _))
        (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)))
  exact max_le (by linarith [abs_nonneg a.1, abs_nonneg a.2]) (by linarith [abs_nonneg a.1, abs_nonneg a.2])

/-! ### 3. Continuum Half-Dirichlet Monotonicity & Uniform Bound Interface -/

/-- Explicit interface bundling the two continuum Guerra–Rosen–Simon Half-Dirichlet estimates on
`dirHDSchwingerSet` for nonnegative test functions:
1. `monotone_nonneg`: region inclusion monotonicity `Ω₁ ⊆ Ω₂ → S_{Ω₁}^{HD}(f) ≤ S_{Ω₂}^{HD}(f)`.
2. `bdd_above_nonneg`: volume-uniform upper bound across all rotated squares `IsDirSquare Ω`. -/
structure DirichletHDMonotoneAndBounded (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam) : Prop where
  monotone_nonneg : ∀ {Ω₁ Ω₂ : Set (ℝ × ℝ)}, IsDirSquare Ω₁ → IsDirSquare Ω₂ → Ω₁ ⊆ Ω₂ →
    ∀ {n : ℕ} (f : Fin n → TestFnR2), (∀ i x, 0 ≤ (f i).toFun x) →
      dirHDSchwingerSet m hm lam hlam Ω₁ n f ≤ dirHDSchwingerSet m hm lam hlam Ω₂ n f
  bdd_above_nonneg : ∀ {n : ℕ} (f : Fin n → TestFnR2), (∀ i x, 0 ≤ (f i).toFun x) →
    ∃ M : ℝ, ∀ Ω : Set (ℝ × ℝ), IsDirSquare Ω → dirHDSchwingerSet m hm lam hlam Ω n f ≤ M

/-- Supremum infinite-volume Half-Dirichlet Schwinger value over rotated squares (for nonnegative `f`). -/
def dirHDInfSchwingerNonneg (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (n : ℕ) (f : Fin n → TestFnR2) : ℝ :=
  sSup {y : ℝ | ∃ Ω : Set (ℝ × ℝ), IsDirSquare Ω ∧ y = dirHDSchwingerSet m hm lam hlam Ω n f}

/-- Canonical infinite-volume continuum Half-Dirichlet `φ⁴₂` Schwinger function on ALL
`f : Fin n → TestFnR2` (arbitrary sign), defined as the full-sequence limit over centered squares
`dirSquare 0 (0, 0) (k + 1)` (proved below to equal the unique limit along EVERY cofinal sequence
of rotated squares under `DirichletHDMonotoneAndBounded`). -/
def dirHDInfSchwinger (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam)
    (n : ℕ) (f : Fin n → TestFnR2) : ℝ :=
  limUnder atTop fun k : ℕ => dirHDSchwingerSet m hm lam hlam (dirSquare 0 (0, 0) ((k : ℝ) + 1)) n f

/-! ### 4. Shape-Independent Full-Sequence Convergence, `ISO(2)` Invariance & OS Positivity -/

private lemma exists_shape_independent_limit_aux {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) {n : ℕ} :
    ∀ (r : ℕ) (f : Fin n → TestFnR2), (∀ i : Fin n, r ≤ i.val → ∀ x, 0 ≤ (f i).toFun x) →
      ∃ L : ℝ, ∀ {Λ : ℕ → Set (ℝ × ℝ)}, (∀ k, IsDirSquare (Λ k)) → IsCofinalRegions (0 : ℝ × ℝ) Λ →
        Tendsto (fun k => dirHDSchwingerSet m hm lam hlam (Λ k) n f) atTop (𝓝 L) := by
  intro r
  induction r with
  | zero =>
    intro f hf
    have hf' : ∀ i x, 0 ≤ (f i).toFun x := fun i => hf i (Nat.zero_le _)
    obtain ⟨M, hM⟩ := hMB.bdd_above_nonneg f hf'
    refine ⟨dirHDInfSchwingerNonneg m hm lam hlam n f, fun {Λ} hΛsq hΛcof => ?_⟩
    exact monotone_region_limit_shape_independent (0 : ℝ × ℝ) IsDirSquare
      (fun _ ⟨θ, a, L, _, hΩ⟩ => hΩ ▸ isBounded_dirSquare θ a L)
      (fun Ω => dirHDSchwingerSet m hm lam hlam Ω n f)
      (fun U V hU hV hUV => hMB.monotone_nonneg hU hV hUV f hf') hM hΛsq hΛcof
  | succ r ih =>
    intro f hf
    by_cases hrn : r < n
    · let i₀ : Fin n := ⟨r, hrn⟩
      obtain ⟨g, h, hg, hh, hfg⟩ := (f i₀).exists_nonneg_sub
      have hfg_upd : f = Function.update f i₀ (g - h) := by
        funext i; by_cases hi : i = i₀
        · subst hi; rw [Function.update_self, hfg]
        · rw [Function.update_of_ne hi]
      have hcond : ∀ (u : TestFnR2), (∀ x, 0 ≤ u.toFun x) →
          ∀ i : Fin n, r ≤ i.val → ∀ x, 0 ≤ (Function.update f i₀ u i).toFun x := fun u hu i hi x => by
        by_cases hEq : i = i₀
        · subst hEq; rw [Function.update_self]; exact hu x
        · rw [Function.update_of_ne hEq]
          have hne : i.val ≠ r := fun hval => hEq (Fin.ext hval)
          exact hf i (by omega) x
      obtain ⟨Lg, hLg⟩ := ih (Function.update f i₀ g) (hcond g hg)
      obtain ⟨Lh, hLh⟩ := ih (Function.update f i₀ h) (hcond h hh)
      refine ⟨Lg - Lh, fun {Λ} hΛsq hΛcof => ?_⟩
      have heq : (fun k => dirHDSchwingerSet m hm lam hlam (Λ k) n f) =
          fun k => dirHDSchwingerSet m hm lam hlam (Λ k) n (Function.update f i₀ g) -
            dirHDSchwingerSet m hm lam hlam (Λ k) n (Function.update f i₀ h) :=
        funext fun k => by conv_lhs => rw [hfg_upd]; exact dirHDSchwingerSet_update_sub m hm lam hlam (hΛsq k) f i₀ g h
      rw [heq]
      exact (hLg hΛsq hΛcof).sub (hLh hΛsq hΛcof)
    · exact ih f fun i hi => hf i (by omega)

/-- **Full-Sequence Shape-Independent Convergence on All `TestFnR2`:**
under `DirichletHDMonotoneAndBounded`, for EVERY cofinal sequence `Λ : ℕ → Set (ℝ × ℝ)` of rotated
squares (axis-aligned, tilted at any angle `θ`, varying centers/angles, not required to be nested)
and EVERY `f : Fin n → TestFnR2` (of arbitrary sign!), the full sequence converges to
`dirHDInfSchwinger m hm lam hlam n f` without any subsequence extraction. -/
theorem dirHDInfSchwinger_tendsto_of_cofinal {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam)
    {Λ : ℕ → Set (ℝ × ℝ)} (hΛsq : ∀ k, IsDirSquare (Λ k)) (hΛcof : IsCofinalRegions (0 : ℝ × ℝ) Λ)
    (n : ℕ) (f : Fin n → TestFnR2) :
    Tendsto (fun k => dirHDSchwingerSet m hm lam hlam (Λ k) n f) atTop
      (𝓝 (dirHDInfSchwinger m hm lam hlam n f)) := by
  obtain ⟨L, hL⟩ := exists_shape_independent_limit_aux hMB n f (fun i hi => absurd hi (not_le.mpr i.isLt))
  have hbase : Tendsto (fun k : ℕ => dirHDSchwingerSet m hm lam hlam (dirSquare 0 (0, 0) ((k : ℝ) + 1)) n f)
      atTop (𝓝 L) := hL (fun k => ⟨0, (0, 0), (k : ℝ) + 1, by positivity, rfl⟩) (isCofinal_dirSquare_seq 0 (0, 0))
  have hEq : dirHDInfSchwinger m hm lam hlam n f = L := hbase.limUnder_eq
  rw [hEq]; exact hL hΛsq hΛcof

/-- On nonnegative test functions, `dirHDInfSchwinger` equals the shape-independent supremum
`dirHDInfSchwingerNonneg` over all rotated squares. -/
theorem dirHDInfSchwinger_eq_sSup_of_nonneg {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam)
    {n : ℕ} (f : Fin n → TestFnR2) (hf : ∀ i x, 0 ≤ (f i).toFun x) :
    dirHDInfSchwinger m hm lam hlam n f = dirHDInfSchwingerNonneg m hm lam hlam n f := by
  obtain ⟨M, hM⟩ := hMB.bdd_above_nonneg f hf
  have h1 := dirHDInfSchwinger_tendsto_of_cofinal hMB
    (fun k => ⟨0, (0, 0), (k : ℝ) + 1, by positivity, rfl⟩) (isCofinal_dirSquare_seq 0 (0, 0)) n f
  have h2 := monotone_region_limit_shape_independent (0 : ℝ × ℝ) IsDirSquare
    (fun _ ⟨θ, a, L, _, hΩ⟩ => hΩ ▸ isBounded_dirSquare θ a L)
    (fun Ω => dirHDSchwingerSet m hm lam hlam Ω n f)
    (fun U V hU hV hUV => hMB.monotone_nonneg hU hV hUV f hf) hM
    (fun k => ⟨0, (0, 0), (k : ℝ) + 1, by positivity, rfl⟩) (isCofinal_dirSquare_seq 0 (0, 0))
  exact tendsto_nhds_unique h1 h2

/-- **Exact `ISO(2) = ℝ² ⋊ SO(2)` Invariance on All `TestFnR2`:**
for every rotation angle `θ : ℝ`, every translation `a : ℝ × ℝ`, and EVERY `f : Fin n → TestFnR2`,
`dirHDInfSchwinger m hm lam hlam n (fun i => (f i).euclidAct θ a) = dirHDInfSchwinger m hm lam hlam n f`. -/
theorem dirHDInfSchwinger_euclidAct {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam)
    (θ : ℝ) (a : ℝ × ℝ) (n : ℕ) (f : Fin n → TestFnR2) :
    dirHDInfSchwinger m hm lam hlam n (fun i => (f i).euclidAct θ a) =
      dirHDInfSchwinger m hm lam hlam n f := by
  let Λ₀ : ℕ → Set (ℝ × ℝ) := fun k => dirSquare 0 (0, 0) ((k : ℝ) + 1)
  have hΛ₀_sq : ∀ k, IsDirSquare (Λ₀ k) := fun k => ⟨0, (0, 0), (k : ℝ) + 1, by positivity, rfl⟩
  have hΛ₀_cof : IsCofinalRegions (0 : ℝ × ℝ) Λ₀ := isCofinal_dirSquare_seq 0 (0, 0)
  have h1 := dirHDInfSchwinger_tendsto_of_cofinal hMB
    (fun k => isDirSquare_image_euclidIsom θ a (hΛ₀_sq k)) (isCofinal_euclidIsom_image θ a hΛ₀_cof)
    n (fun i => (f i).euclidAct θ a)
  have h2 := dirHDInfSchwinger_tendsto_of_cofinal hMB hΛ₀_sq hΛ₀_cof n f
  have heq : (fun k => dirHDSchwingerSet m hm lam hlam (euclidIsom θ a '' Λ₀ k) n (fun i => (f i).euclidAct θ a)) =
      fun k => dirHDSchwingerSet m hm lam hlam (Λ₀ k) n f :=
    funext fun k => dirHDSchwingerSet_euclidAct m hm lam hlam θ a (hΛ₀_sq k) n f
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- **Exact `SO(2)` Rotational Invariance** of `dirHDInfSchwinger` on all `TestFnR2`. -/
theorem dirHDInfSchwinger_rotate {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam)
    (θ : ℝ) (n : ℕ) (f : Fin n → TestFnR2) :
    dirHDInfSchwinger m hm lam hlam n (fun i => (f i).rotate θ) =
      dirHDInfSchwinger m hm lam hlam n f := by
  have heq : (fun i => (f i).rotate θ) = fun i => (f i).euclidAct θ (0, 0) :=
    funext fun i => by ext x; simp [TestFnR2.rotate, TestFnR2.euclidAct]
  rw [heq]; exact dirHDInfSchwinger_euclidAct hMB θ (0, 0) n f

/-- **Exact `ℝ²` Translation Invariance** of `dirHDInfSchwinger` on all `TestFnR2`. -/
theorem dirHDInfSchwinger_translate {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam)
    (a : ℝ × ℝ) (n : ℕ) (f : Fin n → TestFnR2) :
    dirHDInfSchwinger m hm lam hlam n (fun i => (f i).translate a) =
      dirHDInfSchwinger m hm lam hlam n f := by
  have heq : (fun i => (f i).translate a) = fun i => (f i).euclidAct 0 a :=
    funext fun i => by ext x; simp [TestFnR2.translate, TestFnR2.euclidAct, rot2D_zero]
  rw [heq]; exact dirHDInfSchwinger_euclidAct hMB 0 a n f

theorem dirHDInfSchwinger_zero {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (f : Fin 0 → TestFnR2) :
    dirHDInfSchwinger m hm lam hlam 0 f = 1 := by
  have h1 := dirHDInfSchwinger_tendsto_of_cofinal hMB
    (fun k => ⟨0, (0, 0), (k : ℝ) + 1, by positivity, rfl⟩) (isCofinal_dirSquare_seq 0 (0, 0)) 0 f
  have heq : (fun k : ℕ => dirHDSchwingerSet m hm lam hlam (dirSquare 0 (0, 0) ((k : ℝ) + 1)) 0 f) = fun _ => (1 : ℝ) :=
    funext fun k => dirHDSchwingerSet_zero m hm lam hlam ⟨0, (0, 0), (k : ℝ) + 1, by positivity, rfl⟩ f
  rw [heq] at h1
  exact tendsto_nhds_unique h1 tendsto_const_nhds

theorem dirHDInfSchwinger_perm {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam)
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → TestFnR2) :
    dirHDInfSchwinger m hm lam hlam n (f ∘ σ) = dirHDInfSchwinger m hm lam hlam n f := by
  have h1 := dirHDInfSchwinger_tendsto_of_cofinal hMB
    (fun k => ⟨0, (0, 0), (k : ℝ) + 1, by positivity, rfl⟩) (isCofinal_dirSquare_seq 0 (0, 0)) n (f ∘ σ)
  have h2 := dirHDInfSchwinger_tendsto_of_cofinal hMB
    (fun k => ⟨0, (0, 0), (k : ℝ) + 1, by positivity, rfl⟩) (isCofinal_dirSquare_seq 0 (0, 0)) n f
  have heq : (fun k : ℕ => dirHDSchwingerSet m hm lam hlam (dirSquare 0 (0, 0) ((k : ℝ) + 1)) n (f ∘ σ)) =
      fun k : ℕ => dirHDSchwingerSet m hm lam hlam (dirSquare 0 (0, 0) ((k : ℝ) + 1)) n f :=
    funext fun k => dirHDSchwingerSet_perm m hm lam hlam ⟨0, (0, 0), (k : ℝ) + 1, by positivity, rfl⟩ σ f
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

theorem dirHDInfSchwinger_update_sub {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam)
    {n : ℕ} (f : Fin n → TestFnR2) (i₀ : Fin n) (g h : TestFnR2) :
    dirHDInfSchwinger m hm lam hlam n (Function.update f i₀ (g - h)) =
      dirHDInfSchwinger m hm lam hlam n (Function.update f i₀ g) -
        dirHDInfSchwinger m hm lam hlam n (Function.update f i₀ h) := by
  have hsq : ∀ k : ℕ, IsDirSquare (dirSquare 0 (0, 0) ((k : ℝ) + 1)) := fun k => ⟨0, (0, 0), (k : ℝ) + 1, by positivity, rfl⟩
  have h1 := dirHDInfSchwinger_tendsto_of_cofinal hMB hsq (isCofinal_dirSquare_seq 0 (0, 0)) n (Function.update f i₀ (g - h))
  have h2 := (dirHDInfSchwinger_tendsto_of_cofinal hMB hsq (isCofinal_dirSquare_seq 0 (0, 0)) n (Function.update f i₀ g)).sub
    (dirHDInfSchwinger_tendsto_of_cofinal hMB hsq (isCofinal_dirSquare_seq 0 (0, 0)) n (Function.update f i₀ h))
  have heq : (fun k : ℕ => dirHDSchwingerSet m hm lam hlam (dirSquare 0 (0, 0) ((k : ℝ) + 1)) n (Function.update f i₀ (g - h))) =
      fun k : ℕ => dirHDSchwingerSet m hm lam hlam (dirSquare 0 (0, 0) ((k : ℝ) + 1)) n (Function.update f i₀ g) -
        dirHDSchwingerSet m hm lam hlam (dirSquare 0 (0, 0) ((k : ℝ) + 1)) n (Function.update f i₀ h) :=
    funext fun k => dirHDSchwingerSet_update_sub m hm lam hlam (hsq k) f i₀ g h
  rw [heq] at h1
  exact tendsto_nhds_unique h1 h2

/-- Infinite-volume list-indexed continuum Half-Dirichlet Schwinger function. -/
def dirHDInfListSchwinger (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam) (l : List TestFnR2) : ℝ :=
  dirHDInfSchwinger m hm lam hlam l.length (fun i => l.get i)

/-- Infinite-volume continuum Half-Dirichlet OS bilinear pairing on `PosPolyR2`. -/
def dirHDInfOSBilinFun (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam) (P Q : PosPolyR2) : ℝ :=
  P.sum fun l₁ c₁ => Q.sum fun l₂ c₂ =>
    c₁ * c₂ * dirHDInfListSchwinger m hm lam hlam ((l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn)

/-- **Infinite-Volume Continuum Half-Dirichlet `φ⁴₂` Osterwalder–Schrader Reflection Positivity:**
under `DirichletHDMonotoneAndBounded`, `0 ≤ dirHDInfOSBilinFun m hm lam hlam P P` for EVERY
positive-time polynomial `P : PosPolyR2`. -/
theorem dirHDInf_os_reflection_positivity {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (P : PosPolyR2) :
    0 ≤ dirHDInfOSBilinFun m hm lam hlam P P := by
  have hlim : Tendsto (fun k : ℕ => dirHDOSBilinFun m hm lam hlam ((k : ℝ) + 1) (by positivity) P P)
      atTop (𝓝 (dirHDInfOSBilinFun m hm lam hlam P P)) := by
    unfold dirHDOSBilinFun dirHDInfOSBilinFun Finsupp.sum
    refine tendsto_finsetSum P.support fun l₁ _ => tendsto_finsetSum P.support fun l₂ _ => ?_
    refine Tendsto.const_mul (P l₁ * P l₂) ?_
    let L12 := (l₁.map fun f => f.fn.reflect1) ++ l₂.map PosTestFnR2.fn
    have h1 := dirHDInfSchwinger_tendsto_of_cofinal hMB
      (fun k => ⟨0, (0, 0), (k : ℝ) + 1, by positivity, rfl⟩) (isCofinal_dirSquare_seq 0 (0, 0))
      L12.length (fun i => L12.get i)
    exact h1.congr fun k => dirHDSchwingerSet_dirSquare m hm lam hlam 0 (0, 0) ((k : ℝ) + 1) (by positivity) _ _
  exact ge_of_tendsto' hlim fun k => dirHD_os_reflection_positivity m hm lam hlam ((k : ℝ) + 1) (by positivity) P

/-! ### 5. Concrete Non-Vacuous Witnesses -/

/-- Unconditional finite-volume continuum Half-Dirichlet `φ⁴₂` witness at `m = 1, lam = 1, L = 4`:
exact `ISO(2)` covariance on `smoothBumpR2 1` and exact vacuum OS positivity (`= 1`). -/
theorem dirHD_finiteVolume_witness (θ : ℝ) (a : ℝ × ℝ) :
    dirHDSchwingerSet 1 zero_lt_one 1 zero_le_one (dirSquare θ a 4) 2
        (fun _ => (TestFnR2.smoothBumpR2 1).euclidAct θ a) =
      dirHDSchwingerSet 1 zero_lt_one 1 zero_le_one (dirSquare 0 (0, 0) 4) 2
        (fun _ => TestFnR2.smoothBumpR2 1) ∧
    dirHDOSBilinFun 1 zero_lt_one 1 zero_le_one 4 (by norm_num) posPolyOne posPolyOne = 1 ∧
    0 ≤ dirHDOSBilinFun 1 zero_lt_one 1 zero_le_one 4 (by norm_num) posPolyOne posPolyOne := by
  have hcov := dirHDSchwingerSet_euclidAct 1 zero_lt_one 1 zero_le_one θ a
    ⟨0, (0, 0), 4, by norm_num, rfl⟩ 2 (fun _ => TestFnR2.smoothBumpR2 1)
  rw [euclidIsom_image_dirSquare, add_zero, show euclidIsom θ a (0, 0) = a by
    unfold euclidIsom rot2D; ext <;> simp] at hcov
  refine ⟨hcov, ?_, dirHD_os_reflection_positivity 1 zero_lt_one 1 zero_le_one 4 (by norm_num) posPolyOne⟩
  simp only [dirHDOSBilinFun, posPolyOne, Finsupp.sum_single_index, dirHDListSchwinger, one_mul, zero_mul]
  exact dirHDSchwinger_zero 1 zero_lt_one 1 zero_le_one 0 (0, 0) 4 (by norm_num) _

/-- Concrete shape-independence witness: under `DirichletHDMonotoneAndBounded`, both axis-aligned
squares `dirSquare 0 (0, 0) (k + 1)` and `θ`-rotated squares `dirSquare θ (0, 0) (k + 1)` converge
along the full sequence to the exact same `SO(2)`-invariant infinite-volume Schwinger value on
`smoothBumpR2 1`. -/
theorem dirHD_axis_vs_rotated_limit_witness {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
    (hMB : DirichletHDMonotoneAndBounded m hm lam hlam) (θ : ℝ) :
    Tendsto (fun k : ℕ => dirHDSchwingerSet m hm lam hlam (dirSquare 0 (0, 0) ((k : ℝ) + 1)) 2
        (fun _ => TestFnR2.smoothBumpR2 1))
      atTop (𝓝 (dirHDInfSchwinger m hm lam hlam 2 (fun _ => TestFnR2.smoothBumpR2 1))) ∧
    Tendsto (fun k : ℕ => dirHDSchwingerSet m hm lam hlam (dirSquare θ (0, 0) ((k : ℝ) + 1)) 2
        (fun _ => TestFnR2.smoothBumpR2 1))
      atTop (𝓝 (dirHDInfSchwinger m hm lam hlam 2 (fun _ => TestFnR2.smoothBumpR2 1))) ∧
    dirHDInfSchwinger m hm lam hlam 2 (fun _ => (TestFnR2.smoothBumpR2 1).rotate θ) =
      dirHDInfSchwinger m hm lam hlam 2 (fun _ => TestFnR2.smoothBumpR2 1) :=
  ⟨dirHDInfSchwinger_tendsto_of_cofinal hMB
      (fun k => ⟨0, (0, 0), (k : ℝ) + 1, by positivity, rfl⟩) (isCofinal_dirSquare_seq 0 (0, 0)) 2 _,
    dirHDInfSchwinger_tendsto_of_cofinal hMB
      (fun k => ⟨θ, (0, 0), (k : ℝ) + 1, by positivity, rfl⟩) (isCofinal_dirSquare_seq θ (0, 0)) 2 _,
    dirHDInfSchwinger_rotate hMB θ 2 _⟩

end

end SymmetryPhysics.QFT2D.Phi42D
