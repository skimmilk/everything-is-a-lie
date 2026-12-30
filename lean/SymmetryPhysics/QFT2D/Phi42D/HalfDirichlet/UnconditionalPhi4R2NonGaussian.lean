/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletU4
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletU4Lebowitz
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletMomentsFree
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.StrictNonGaussian

/-!
# Half-Dirichlet `φ⁴₂`: Unconditional Lebowitz Inequality and Conditional Non-Gaussianity Bridges

Packages the unconditional and conditional connected 4-point results for the full-sequence,
`ISO(2)`/`SO(2)`-invariant infinite-volume continuum Half-Dirichlet `φ⁴₂` Schwinger family
`phi4R2HDSchwinger` (`UnconditionalPhi4R2SO2`):

1. **Positive-Time Translation Bridge (`translateToPosTime`,
   `phi4R2HD_os_hilbert_u4_witness_of_neg`):**
   unconditionally translates any `h : TestFnR2` with `u₄^{HD, ∞}(h) < 0` into `PosTestFnR2`
   (preserving `u₄` by `phi4R2HDSchwinger_translate`) and invokes `dirHD_os_hilbert_u4_bridge` to
   produce explicit `P₂, P₄ : PosPolyR2` witnessing connected 4-point negativity on
   `DirHDOSHilbertC` and excluding every Gaussian covariance `G : TestFnR2 → TestFnR2 → ℝ`.
2. **Uniqueness-to-Non-Gaussianity Bridge (`phi4R2HD_connected4_strict_neg_of_eq_periodic`,
   `phi4R2HD_strict_nonGaussian_of_eq_periodic`):**
   whenever `phi4R2HDSchwinger m hm lam hlam.le` agrees with the periodic-torus limit
   `phi4R2Schwinger m hm lam hlam` on 2-point and 4-point functions (for instance via weak-coupling
   cluster-expansion uniqueness), `phi4R2HDSchwinger` satisfies `u₄ < 0`, excludes
   every Gaussian covariance `G`, and instantiates `dirHD_os_hilbert_u4_bridge`.
3. **All-`lam > 0` Local-Wick-Bounds Bridge (`phi4R2HD_strict_nonGaussian_of_local_wick_bounds`):**
   given `DirichletLocalWickMoments m hm lam hlam.le` (verified non-vacuous at `lam = 0` by
   `dirichletLocalWickMoments_free`), proves `u₄ < 0`, excludes every Gaussian covariance `G`, and
   instantiates `dirHD_os_hilbert_u4_bridge` for every `m > 0` and `lam > 0`.
4. **Master Theorem (`phi4_2d_R2_SO2_lebowitz_and_nonGaussian_master`):**
   transparently combines the unconditional `ISO(2)`/`SO(2)` convergence, OS real-time evolution,
   unconditional continuum Lebowitz inequality `u₄ ≤ 0`, exact `lam = 0` Gaussian baseline plus
   non-vacuous `DirichletLocalWickMoments` free-field witness, and both strict non-Gaussianity
   bridges.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real InnerProductSpace
open Filter Topology

noncomputable section

/-! ### 1. Positive-Time Translation Bridge to `DirHDOSHilbertC` -/

/-- Shifts any compactly supported test function `h : TestFnR2` along the positive time axis by
`(h.suppRadius : ℝ) + 1` so that its support lies strictly in `{x | 0 < x.1}`. -/
def translateToPosTime (h : TestFnR2) : PosTestFnR2 where
  fn := h.translate ((h.suppRadius : ℝ) + 1, 0)
  posSupp := fun x hx =>
    h.eq_zero_of_suppRadius_le
      (le_trans (by linarith [neg_le_abs (x.1 - ((h.suppRadius : ℝ) + 1))]) (le_max_left _ _))

/-- Translation invariance preserves the connected 4-point function `u₄^{HD, ∞}(h)` when shifting
`h` into the positive-time half-plane via `translateToPosTime`. -/
theorem phi4R2HD_u4_translateToPosTime {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    (h : TestFnR2) :
    let hPos := translateToPosTime h
    phi4R2HDSchwinger m hm lam hlam 4 ![hPos.fn, hPos.fn, hPos.fn, hPos.fn] -
      3 * (phi4R2HDSchwinger m hm lam hlam 2 ![hPos.fn, hPos.fn]) ^ 2 =
    phi4R2HDSchwinger m hm lam hlam 4 ![h, h, h, h] -
      3 * (phi4R2HDSchwinger m hm lam hlam 2 ![h, h]) ^ 2 := by
  intro hPos
  have h4 : phi4R2HDSchwinger m hm lam hlam 4 ![hPos.fn, hPos.fn, hPos.fn, hPos.fn] =
      phi4R2HDSchwinger m hm lam hlam 4 ![h, h, h, h] := by
    have heq : ![hPos.fn, hPos.fn, hPos.fn, hPos.fn] =
        fun i : Fin 4 => (![h, h, h, h] i).translate ((h.suppRadius : ℝ) + 1, 0) := by
      funext i; fin_cases i <;> rfl
    rw [heq]; exact phi4R2HDSchwinger_translate hm hlam ((h.suppRadius : ℝ) + 1, 0) 4 ![h, h, h, h]
  have h2 : phi4R2HDSchwinger m hm lam hlam 2 ![hPos.fn, hPos.fn] =
      phi4R2HDSchwinger m hm lam hlam 2 ![h, h] := by
    have heq : ![hPos.fn, hPos.fn] =
        fun i : Fin 2 => (![h, h] i).translate ((h.suppRadius : ℝ) + 1, 0) := by
      funext i; fin_cases i <;> rfl
    rw [heq]; exact phi4R2HDSchwinger_translate hm hlam ((h.suppRadius : ℝ) + 1, 0) 2 ![h, h]
  rw [h4, h2]

/-- **Unconditional OS-Hilbert `U₄ < 0` Bridge from any `TestFnR2` Witness:**
any `h : TestFnR2` with `u₄^{HD, ∞}(h) < 0` translates into `PosTestFnR2` and yields explicit
`P₂, P₄ : PosPolyR2` witnessing connected 4-point negativity on `DirHDOSHilbertC` together with
exclusion of every Gaussian covariance `G : TestFnR2 → TestFnR2 → ℝ`. -/
theorem phi4R2HD_os_hilbert_u4_witness_of_neg {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {h : TestFnR2}
    (hu4 : phi4R2HDSchwinger m hm lam hlam 4 ![h, h, h, h] -
      3 * (phi4R2HDSchwinger m hm lam hlam 2 ![h, h]) ^ 2 < 0) :
    let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
    (∃ P₂ P₄ : PosPolyR2,
      (⟪dirHDOSVacuumC m hm lam hlam hMB, dirHDOSMkC m hm lam hlam hMB P₄⟫_ℂ -
        3 * (⟪dirHDOSVacuumC m hm lam hlam hMB, dirHDOSMkC m hm lam hlam hMB P₂⟫_ℂ) ^ 2).re < 0) ∧
    (∀ G : TestFnR2 → TestFnR2 → ℝ,
      ¬ ((∀ f g : TestFnR2, phi4R2HDSchwinger m hm lam hlam 2 ![f, g] = G f g) ∧
         (∀ f : TestFnR2, phi4R2HDSchwinger m hm lam hlam 4 ![f, f, f, f] = 3 * (G f f) ^ 2))) := by
  intro hMB
  let hPos := translateToPosTime h
  have hu4_pos : dirHDInfSchwinger m hm lam hlam 4 ![hPos.fn, hPos.fn, hPos.fn, hPos.fn] -
      3 * (dirHDInfSchwinger m hm lam hlam 2 ![hPos.fn, hPos.fn]) ^ 2 < 0 := by
    change phi4R2HDSchwinger m hm lam hlam 4 ![hPos.fn, hPos.fn, hPos.fn, hPos.fn] -
      3 * (phi4R2HDSchwinger m hm lam hlam 2 ![hPos.fn, hPos.fn]) ^ 2 < 0
    rwa [phi4R2HD_u4_translateToPosTime hm hlam h]
  exact dirHD_os_hilbert_u4_bridge hMB hu4_pos

/-! ### 2. Uniqueness-to-Non-Gaussianity Bridge (Agreement with Periodic `φ⁴₂`) -/

/-- **Uniqueness-to-Non-Gaussianity (`u₄ < 0` from Periodic Agreement):**
whenever `phi4R2HDSchwinger m hm lam hlam.le` agrees with `phi4R2Schwinger m hm lam hlam` on
2-point and 4-point functions, `phi4R2HDSchwinger` satisfies `u₄ < 0` on an explicit `TestFnR2`. -/
theorem phi4R2HD_connected4_strict_neg_of_eq_periodic {m : ℝ} (hm : 0 < m)
    {lam : ℝ} (hlam : 0 < lam)
    (heq2 : ∀ f₁ f₂ : TestFnR2,
      phi4R2HDSchwinger m hm lam hlam.le 2 ![f₁, f₂] = phi4R2Schwinger m hm lam hlam 2 ![f₁, f₂])
    (heq4 : ∀ f₁ f₂ f₃ f₄ : TestFnR2,
      phi4R2HDSchwinger m hm lam hlam.le 4 ![f₁, f₂, f₃, f₄] =
        phi4R2Schwinger m hm lam hlam 4 ![f₁, f₂, f₃, f₄]) :
    ∃ h : TestFnR2,
      phi4R2HDSchwinger m hm lam hlam.le 4 ![h, h, h, h] -
        3 * (phi4R2HDSchwinger m hm lam hlam.le 2 ![h, h]) ^ 2 < 0 := by
  obtain ⟨h, hh⟩ := phi4R2_connected4_strict_neg m hm lam hlam
  refine ⟨h, ?_⟩
  rw [heq4 h h h h, heq2 h h]
  exact hh

/-- **Full Uniqueness-to-Non-Gaussianity Bridge (`phi4R2HD_strict_nonGaussian_of_eq_periodic`):**
whenever `phi4R2HDSchwinger m hm lam hlam.le` agrees with `phi4R2Schwinger m hm lam hlam` on
2-point and 4-point functions, `phi4R2HDSchwinger` simultaneously satisfies:
1. Strict connected 4-point negativity `u₄^{HD, ∞}(h) < 0` on `TestFnR2`;
2. Exclusion of EVERY Gaussian field of ANY covariance `G : TestFnR2 → TestFnR2 → ℝ`;
3. An explicit OS-Hilbert strict non-Gaussianity witness `P₂, P₄ : PosPolyR2` on `DirHDOSHilbertC`. -/
theorem phi4R2HD_strict_nonGaussian_of_eq_periodic {m : ℝ} (hm : 0 < m)
    {lam : ℝ} (hlam : 0 < lam)
    (heq2 : ∀ f₁ f₂ : TestFnR2,
      phi4R2HDSchwinger m hm lam hlam.le 2 ![f₁, f₂] = phi4R2Schwinger m hm lam hlam 2 ![f₁, f₂])
    (heq4 : ∀ f₁ f₂ f₃ f₄ : TestFnR2,
      phi4R2HDSchwinger m hm lam hlam.le 4 ![f₁, f₂, f₃, f₄] =
        phi4R2Schwinger m hm lam hlam 4 ![f₁, f₂, f₃, f₄]) :
    let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam.le
    (∃ h : TestFnR2,
      phi4R2HDSchwinger m hm lam hlam.le 4 ![h, h, h, h] -
        3 * (phi4R2HDSchwinger m hm lam hlam.le 2 ![h, h]) ^ 2 < 0) ∧
    (∃ P₂ P₄ : PosPolyR2,
      (⟪dirHDOSVacuumC m hm lam hlam.le hMB, dirHDOSMkC m hm lam hlam.le hMB P₄⟫_ℂ -
        3 * (⟪dirHDOSVacuumC m hm lam hlam.le hMB, dirHDOSMkC m hm lam hlam.le hMB P₂⟫_ℂ) ^ 2).re < 0) ∧
    (∀ G : TestFnR2 → TestFnR2 → ℝ,
      ¬ ((∀ f g : TestFnR2, phi4R2HDSchwinger m hm lam hlam.le 2 ![f, g] = G f g) ∧
         (∀ f : TestFnR2, phi4R2HDSchwinger m hm lam hlam.le 4 ![f, f, f, f] = 3 * (G f f) ^ 2))) := by
  intro hMB
  obtain ⟨h, hu4⟩ := phi4R2HD_connected4_strict_neg_of_eq_periodic hm hlam heq2 heq4
  obtain ⟨hOS, hNotG⟩ := phi4R2HD_os_hilbert_u4_witness_of_neg hm hlam.le hu4
  exact ⟨⟨h, hu4⟩, hOS, hNotG⟩

/-! ### 3. All-`lam > 0` Local-Wick-Bounds OS-Hilbert Bridge -/

/-- **All-`lam > 0` Strict Non-Gaussianity and OS-Hilbert Bridge from `DirichletLocalWickMoments`:**
for every `m > 0` and `lam > 0`, given `W : DirichletLocalWickMoments m hm lam hlam.le` (verified
non-vacuous at `lam = 0` by `dirichletLocalWickMoments_free`), `phi4R2HDSchwinger` simultaneously
satisfies `u₄ < 0` on `TestFnR2`, yields an explicit OS-Hilbert `U₄ < 0` witness on
`DirHDOSHilbertC`, and excludes every Gaussian covariance `G : TestFnR2 → TestFnR2 → ℝ`. -/
theorem phi4R2HD_strict_nonGaussian_of_local_wick_bounds {m : ℝ} (hm : 0 < m)
    {lam : ℝ} (hlam : 0 < lam) (W : DirichletLocalWickMoments m hm lam hlam.le) :
    let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam.le
    (∃ h : TestFnR2,
      phi4R2HDSchwinger m hm lam hlam.le 4 ![h, h, h, h] -
        3 * (phi4R2HDSchwinger m hm lam hlam.le 2 ![h, h]) ^ 2 < 0) ∧
    (∃ P₂ P₄ : PosPolyR2,
      (⟪dirHDOSVacuumC m hm lam hlam.le hMB, dirHDOSMkC m hm lam hlam.le hMB P₄⟫_ℂ -
        3 * (⟪dirHDOSVacuumC m hm lam hlam.le hMB, dirHDOSMkC m hm lam hlam.le hMB P₂⟫_ℂ) ^ 2).re < 0) ∧
    (∀ G : TestFnR2 → TestFnR2 → ℝ,
      ¬ ((∀ f g : TestFnR2, phi4R2HDSchwinger m hm lam hlam.le 2 ![f, g] = G f g) ∧
         (∀ f : TestFnR2, phi4R2HDSchwinger m hm lam hlam.le 4 ![f, f, f, f] = 3 * (G f f) ^ 2))) := by
  intro hMB
  obtain ⟨h, hu4⟩ := phi4R2HD_connected4_strict_neg_of_local_wick_bounds hm hlam W
  obtain ⟨hOS, hNotG⟩ := phi4R2HD_os_hilbert_u4_witness_of_neg hm hlam.le hu4
  exact ⟨⟨h, hu4⟩, hOS, hNotG⟩

/-! ### 4. Combined Master Theorem -/

/-- **Combined Master Theorem for `ISO(2)`-Invariant Half-Dirichlet `φ⁴₂` (Unconditional Lebowitz `u₄ ≤ 0` and Conditional Strict Non-Gaussianity Bridges):**
for every mass `m > 0` and coupling `lam > 0`, transparently packages:
1. **Unconditional:** full-sequence shape-independent convergence, exact `ISO(2)`/`SO(2)`
   invariance, OS reflection positivity, and strict 2-point positivity
   (`unconditional_phi4_2d_R2_SO2_master`);
2. **Unconditional:** continuum Half-Dirichlet Lebowitz inequality `u₄^{HD, ∞}(f₁, f₂, f₃, f₄) ≤ 0`
   for all nonnegative `f₁, f₂, f₃, f₄ : TestFnR2` (`phi4R2HD_u4_le_zero`);
3. **Unconditional (`lam = 0` baseline & non-vacuity witness):** exact vanishing `u₄ = 0` for the
   free field (`dirHDInfSchwinger_free_u4_eq_zero`) together with a concrete witness of
   `DirichletLocalWickMoments m hm 0 le_rfl` (`dirichletLocalWickMoments_free`);
4. **Conditional on `DirichletLocalWickMoments m hm lam hlam.le`:** strict non-Gaussianity
   `u₄ < 0`, OS-Hilbert `U₄ < 0` witness on `DirHDOSHilbertC`, and exclusion of every Gaussian
   covariance `G`;
5. **Conditional on periodic 2-pt/4-pt agreement:** strict non-Gaussianity `u₄ < 0`, OS-Hilbert
   `U₄ < 0` witness on `DirHDOSHilbertC`, and exclusion of every Gaussian covariance `G`. -/
theorem phi4_2d_R2_SO2_lebowitz_and_nonGaussian_master
    {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) :
    let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam.le
    -- (1) Unconditional ISO(2)/SO(2), full-sequence convergence, OS RP, strict 2-pt positivity
    ((∀ {Λ : ℕ → Set (ℝ × ℝ)}, (∀ k, IsDirSquare (Λ k)) → IsCofinalRegions (0 : ℝ × ℝ) Λ →
        ∀ (n : ℕ) (f : Fin n → TestFnR2),
          Tendsto (fun k => dirHDSchwingerSet m hm lam hlam.le (Λ k) n f) atTop
            (𝓝 (phi4R2HDSchwinger m hm lam hlam.le n f))) ∧
     (∀ (θ : ℝ) (a : ℝ × ℝ) (n : ℕ) (f : Fin n → TestFnR2),
        phi4R2HDSchwinger m hm lam hlam.le n (fun i => (f i).euclidAct θ a) =
          phi4R2HDSchwinger m hm lam hlam.le n f) ∧
     (∀ P : PosPolyR2, 0 ≤ dirHDInfOSBilinFun m hm lam hlam.le P P) ∧
     0 < phi4R2HDSchwinger m hm lam hlam.le 2 (fun _ => TestFnR2.smoothBumpR2 1)) ∧
    -- (2) Unconditional continuum Half-Dirichlet Lebowitz inequality u₄ ≤ 0
    (∀ f₁ f₂ f₃ f₄ : TestFnR2,
      (∀ x, 0 ≤ f₁.toFun x) → (∀ x, 0 ≤ f₂.toFun x) →
      (∀ x, 0 ≤ f₃.toFun x) → (∀ x, 0 ≤ f₄.toFun x) →
      phi4R2HDSchwinger m hm lam hlam.le 4 ![f₁, f₂, f₃, f₄] -
        phi4R2HDSchwinger m hm lam hlam.le 2 ![f₁, f₂] *
          phi4R2HDSchwinger m hm lam hlam.le 2 ![f₃, f₄] -
        phi4R2HDSchwinger m hm lam hlam.le 2 ![f₁, f₃] *
          phi4R2HDSchwinger m hm lam hlam.le 2 ![f₂, f₄] -
        phi4R2HDSchwinger m hm lam hlam.le 2 ![f₁, f₄] *
          phi4R2HDSchwinger m hm lam hlam.le 2 ![f₂, f₃] ≤ 0) ∧
    -- (3) Unconditional free-field Gaussian baseline (lam = 0) & non-vacuity of DirichletLocalWickMoments
    ((∀ f : TestFnR2,
      phi4R2HDSchwinger m hm 0 le_rfl 4 ![f, f, f, f] -
        3 * (phi4R2HDSchwinger m hm 0 le_rfl 2 ![f, f]) ^ 2 = 0) ∧
     Nonempty (DirichletLocalWickMoments m hm 0 le_rfl)) ∧
    -- (4) All-lam > 0 strict non-Gaussianity + OS-Hilbert bridge from DirichletLocalWickMoments
    (DirichletLocalWickMoments m hm lam hlam.le →
      (∃ h : TestFnR2,
        phi4R2HDSchwinger m hm lam hlam.le 4 ![h, h, h, h] -
          3 * (phi4R2HDSchwinger m hm lam hlam.le 2 ![h, h]) ^ 2 < 0) ∧
      (∃ P₂ P₄ : PosPolyR2,
        (⟪dirHDOSVacuumC m hm lam hlam.le hMB, dirHDOSMkC m hm lam hlam.le hMB P₄⟫_ℂ -
          3 * (⟪dirHDOSVacuumC m hm lam hlam.le hMB, dirHDOSMkC m hm lam hlam.le hMB P₂⟫_ℂ) ^ 2).re < 0) ∧
      (∀ G : TestFnR2 → TestFnR2 → ℝ,
        ¬ ((∀ f g : TestFnR2, phi4R2HDSchwinger m hm lam hlam.le 2 ![f, g] = G f g) ∧
           (∀ f : TestFnR2, phi4R2HDSchwinger m hm lam hlam.le 4 ![f, f, f, f] = 3 * (G f f) ^ 2)))) ∧
    -- (5) Uniqueness-to-non-Gaussianity bridge from periodic 2-pt and 4-pt agreement
    ((∀ f₁ f₂ : TestFnR2,
        phi4R2HDSchwinger m hm lam hlam.le 2 ![f₁, f₂] = phi4R2Schwinger m hm lam hlam 2 ![f₁, f₂]) →
     (∀ f₁ f₂ f₃ f₄ : TestFnR2,
        phi4R2HDSchwinger m hm lam hlam.le 4 ![f₁, f₂, f₃, f₄] =
          phi4R2Schwinger m hm lam hlam 4 ![f₁, f₂, f₃, f₄]) →
      (∃ h : TestFnR2,
        phi4R2HDSchwinger m hm lam hlam.le 4 ![h, h, h, h] -
          3 * (phi4R2HDSchwinger m hm lam hlam.le 2 ![h, h]) ^ 2 < 0) ∧
      (∃ P₂ P₄ : PosPolyR2,
        (⟪dirHDOSVacuumC m hm lam hlam.le hMB, dirHDOSMkC m hm lam hlam.le hMB P₄⟫_ℂ -
          3 * (⟪dirHDOSVacuumC m hm lam hlam.le hMB, dirHDOSMkC m hm lam hlam.le hMB P₂⟫_ℂ) ^ 2).re < 0) ∧
      (∀ G : TestFnR2 → TestFnR2 → ℝ,
        ¬ ((∀ f g : TestFnR2, phi4R2HDSchwinger m hm lam hlam.le 2 ![f, g] = G f g) ∧
           (∀ f : TestFnR2, phi4R2HDSchwinger m hm lam hlam.le 4 ![f, f, f, f] = 3 * (G f f) ^ 2)))) :=
  ⟨unconditional_phi4_2d_R2_SO2_master hm hlam.le,
   fun f₁ f₂ f₃ f₄ h₁ h₂ h₃ h₄ =>
     phi4R2HD_u4_le_zero hm hlam.le ![f₁, f₂, f₃, f₄] (fun r x => by
       fin_cases r
       · exact h₁ x
       · exact h₂ x
       · exact h₃ x
       · exact h₄ x),
   ⟨fun f => dirHDInfSchwinger_free_u4_eq_zero (unconditionalDirichletHDMonotoneAndBounded m hm 0 le_rfl) f,
    ⟨dirichletLocalWickMoments_free m hm⟩⟩,
   fun W => phi4R2HD_strict_nonGaussian_of_local_wick_bounds hm hlam W,
   fun heq2 heq4 => phi4R2HD_strict_nonGaussian_of_eq_periodic hm hlam heq2 heq4⟩

end

end SymmetryPhysics.QFT2D.Phi42D
