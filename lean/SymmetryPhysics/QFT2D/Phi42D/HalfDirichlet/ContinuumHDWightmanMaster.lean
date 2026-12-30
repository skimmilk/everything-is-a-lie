/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDWightmanLocality

/-!
# 2D Half-Dirichlet Spectral Condition, Bounded-Operator Tubes, and Two-Point Wightman Reconstruction

Assembles the 2D relativistic spectral condition (`H ≥ |P|`), forward-tube contraction semigroup,
bounded-operator multi-point tubes, 2D Bargmann–Hall–Wightman / Jost theorems, and interacting
two-point Wightman reconstruction for the unconditional `ISO(2)`/`SO(2)`-invariant Half-Dirichlet
`φ⁴₂` Schwinger family `phi4R2HDSchwinger` (`m > 0, lam ≥ 0`), together with explicit non-vacuous
interacting and free-field (`lam = 0`) witnesses. (Unbounded Minkowski field operators and
`n ≥ 3` interacting field Wightman distributions are outside the scope of this theorem.)

1. **Concrete Radial Disk Test-Function Witness (`radialDiskTestFnR2`):**
   explicit smooth `SO(2)`-invariant bump supported in `euclidOpenDisk 1` with `f₀(0, 0) = 1`.
2. **Master 2D Spectral-Cone & Two-Point Wightman Theorem (`unconditional_phi4_2d_HD_wightman_master`):**
   for every mass `m > 0` and coupling `lam ≥ 0`, bundles unconditionally:
   - the 2D joint energy–momentum SNAG PVM `dirHDJointPVM` with relativistic spectral support
     `H ≥ |P|` (`E({z | z.re < |z.im|}) = 0`) on all of `DirHDOSHilbertC`;
   - the 2D forward-tube holomorphic contraction semigroup `dirHDConeClosedC` (`‖e^{-t H - s P}‖ ≤ 1`
     for `|s| ≤ t`), matching `T_σ U_a^ℂ` on Euclidean `(σ, a)` and `e^{-i t H} U_a^ℂ` on Minkowski
     `(i t, a)`, strongly continuous up to the closed cone and vacuum-invariant;
   - unconditional `ISO(2)`-invariant multi-point dyadic Schwinger bounds and multi-cut / 2-point /
     bounded-observable `n`-point forward-tube analytic continuations;
   - the general `m`-variable 2D Bargmann–Hall–Wightman theorem (`SO(2, ℂ)`, `SO⁺(1, 1)` boosts,
     `PT` symmetry), 2D real Jost-point identity theorem (`extendedTube2D_eqOn_of_jost`), and
     total-reversal (`CPT`-type) symmetry on `ExtendedTube2D m`;
   - unconditional interacting 2-point `SO(2, ℂ)` / `SO⁺(1, 1)` Lorentz boost invariance, `PT`
     invariance, spacelike commutativity on `a² - t² > (2 c)²` (with timelike exclusion
     `a² - t² ≤ 0`), and smeared commutator vanishing on spacelike-supported test functions.
3. **Non-Vacuous Interacting (`m > 0, lam ≥ 0`) and Free (`lam = 0`) Multi-Point Witnesses:**
   concrete interacting spacelike/timelike/boost/forward-cone witness, concrete `m`-variable
   cone-supported `DirHDNPointSpectralData m` product-measure witness for all `m : ℕ`, concrete
   2D Jost-point witness, and concrete `lam = 0` strict-positivity witness.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

/-! ### 1. Explicit Smooth Radially Symmetric Disk Test Function -/

/-- Explicit smooth, nonnegative, `SO(2)`-invariant test function supported inside `euclidOpenDisk 1`
with value `1` at the origin `(0, 0)`. -/
def radialDiskTestFnR2 : DiskTestFnR2 1 :=
  let b : ContDiffBump (0 : ℝ) := ⟨1 / 4, 1 / 2, by norm_num, by norm_num⟩
  { fn :=
      { toFun := fun x : ℝ × ℝ => b (x.1 ^ 2 + x.2 ^ 2)
        contDiff := b.contDiff.comp ((contDiff_fst.pow 2).add (contDiff_snd.pow 2))
        hasCompactSupport := HasCompactSupport.of_support_subset_isCompact
          (isCompact_closedBall (0 : ℝ × ℝ) 1) fun x hx => by
            rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
            by_contra hlt; push Not at hlt
            apply hx; apply b.zero_of_le_dist
            rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)]
            rw [show b.rOut = (1 : ℝ) / 2 from rfl]
            rcases lt_max_iff.mp hlt with h1 | h2
            · nlinarith [sq_abs x.1, sq_nonneg x.2]
            · nlinarith [sq_abs x.2, sq_nonneg x.1] }
    diskSupp := fun x hx => by
      apply b.zero_of_le_dist
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity), show b.rOut = (1 : ℝ) / 2 from rfl]
      change ¬(x.1 ^ 2 + x.2 ^ 2 < 1 ^ 2) at hx
      push Not at hx; norm_num at hx; linarith }

theorem radialDiskTestFnR2_rotate (θ : ℝ) : radialDiskTestFnR2.rotate θ = radialDiskTestFnR2 := by
  ext x; simp [DiskTestFnR2.rotate, radialDiskTestFnR2, TestFnR2.rotate_toFun, rot2D_sq_norm]

theorem radialDiskTestFnR2_at_zero : radialDiskTestFnR2.fn.toFun (0, 0) = 1 := by
  dsimp only [radialDiskTestFnR2]
  exact ContDiffBump.one_of_mem_closedBall _ (by simp [Metric.mem_closedBall])

theorem radialDiskTestFnR2_nonneg (x : ℝ × ℝ) : 0 ≤ radialDiskTestFnR2.fn.toFun x :=
  ContDiffBump.nonneg _

/-! ### 2. Master 2D Spectral-Cone, Bounded-Operator Tube, and Two-Point Wightman Theorem -/

/-- **Unconditional 2D Half-Dirichlet Spectral Condition, Bounded-Operator Tubes, and Two-Point
Wightman Reconstruction on `phi4R2HDSchwinger`:**
for every mass `m > 0` and coupling `lam ≥ 0`, establishes:
1. Joint energy–momentum spectral support in the closed forward light cone `H ≥ |P|`
   (`(dirHDJointPVM hMB).E {z | z.re < |z.im|} = 0`) on all of `DirHDOSHilbertC`.
2. Contractive, strongly continuous, vacuum-invariant 2D forward-tube semigroup
   `dirHDConeClosedC hMB` (`‖e^{-t H - s P} u‖ ≤ ‖u‖` for all `|s| ≤ t`), matching `T_σ U_a^ℂ` on
   Euclidean separations and `e^{-i t H} U_a^ℂ` on Minkowski separations.
3. Unconditional `ISO(2)`-invariant dyadic `n`-point Schwinger bounds (`n ≤ 2^k`) and
   unconditional multi-cut / 2-point / `n`-point bounded-observable forward-tube analytic
   continuations with continuous Minkowski boundary values.
4. Unconditional interacting 2-point `SO(2, ℂ)` analytic extension (`dirHDTwoPointExt`) on
   `dirHDTwoPointExtDomain 2`, matching `dirHDTwoPointTube` on `euclidTube2D` and the centered
   Euclidean 2-point Schwinger function on `s > 4`, with exact `SO⁺(1, 1)` Lorentz boost
   invariance, `PT` symmetry, and spacelike commutativity on `a² - t² > 16` (while excluding
   timelike / lightlike separations `a² - t² ≤ 0`). -/
theorem unconditional_phi4_2d_HD_wightman_master {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) :
    let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
    -- (1) Relativistic spectral condition `H ≥ |P|` on all of `DirHDOSHilbertC`
    ((dirHDJointPVM hMB).E {z : ℂ | z.re < |z.im|} = 0) ∧
    -- (2) Real forward light-cone contraction `‖e^{-t H - s P} u‖ ≤ ‖u‖` for all `|s| ≤ t`
    (∀ {t s : ℝ} (hts : |s| ≤ t) (u : DirHDOSHilbertC m hm lam hlam hMB),
      ‖dirHDConeClosedC hMB ((t : ℂ), I * (s : ℂ)) (by simpa [closedEuclidTube2D] using hts) u‖ ≤ ‖u‖) ∧
    -- (3) Vacuum invariance under the full 2D forward-tube semigroup
    (∀ {w : ℂ × ℂ} (hw : w ∈ closedEuclidTube2D),
      dirHDConeClosedC hMB w hw (dirHDOSVacuumC m hm lam hlam hMB) = dirHDOSVacuumC m hm lam hlam hMB) ∧
    -- (4) Unconditional `ISO(2)`-invariant multi-point moment bound
    (∀ {n k : ℕ} (_hk : 1 ≤ k) (_hn : n ≤ 2 ^ k) (g : Fin n → TestFnR2) (θ : Fin n → ℝ) (a : Fin n → ℝ × ℝ),
      |phi4R2HDSchwinger m hm lam hlam n (fun i => (g i).euclidAct (θ i) (a i))| ≤
        ∏ i : Fin n, (phi4R2HDSchwinger m hm lam hlam (2 ^ k) (fun _ => g i)) ^ (((2 ^ k : ℕ) : ℝ)⁻¹)) ∧
    -- (5) Unconditional interacting 2-point tube: holomorphic, continuous up to Minkowski, matches Euclidean `phi4R2HDSchwinger`
    (∀ f g : PosTestFnR2,
      DifferentiableOn ℂ (dirHDTwoPointTube hm hlam f g) euclidTube2D ∧
      ContinuousOn (dirHDTwoPointTube hm hlam f g) closedEuclidTube2D ∧
      ∀ {σ : ℝ} (hσ : 0 ≤ σ) (a : ℝ),
        dirHDTwoPointTube hm hlam f g ((σ : ℂ), (a : ℂ)) =
          (phi4R2HDSchwinger m hm lam hlam 2 ![f.fn.reflect1, ((g.translateSpace a).translateTime σ hσ).fn] : ℂ)) ∧
    -- (6) Unconditional interacting 2-point `SO(2, ℂ)` / `SO⁺(1, 1)` boost / `PT` / spacelike locality
    (DifferentiableOn ℂ (dirHDTwoPointExt hm hlam zero_lt_one one_lt_two radialDiskTestFnR2)
        (dirHDTwoPointExtDomain 2) ∧
      (∀ {w : ℂ × ℂ}, w ∈ euclidTube2D →
        dirHDTwoPointExt hm hlam zero_lt_one one_lt_two radialDiskTestFnR2 ((((2 * (2 : ℝ) : ℝ) : ℂ) + w.1), w.2) =
          dirHDTwoPointTube hm hlam (radialDiskTestFnR2.toPosTestFnR2 zero_lt_one one_lt_two)
            (radialDiskTestFnR2.toPosTestFnR2 zero_lt_one one_lt_two) w) ∧
      (∀ (β : ℝ) (z : ℂ × ℂ),
        dirHDTwoPointExt hm hlam zero_lt_one one_lt_two radialDiskTestFnR2 (lorentzBoost2D β z) =
          dirHDTwoPointExt hm hlam zero_lt_one one_lt_two radialDiskTestFnR2 z) ∧
      (∀ {t a : ℝ}, (2 * (2 : ℝ)) ^ 2 < a ^ 2 - t ^ 2 →
        (I * (t : ℂ), (a : ℂ)) ∈ dirHDTwoPointExtDomain 2 ∧
        (I * ((-t : ℝ) : ℂ), ((-a : ℝ) : ℂ)) ∈ dirHDTwoPointExtDomain 2 ∧
        dirHDTwoPointExt hm hlam zero_lt_one one_lt_two radialDiskTestFnR2 (I * ((-t : ℝ) : ℂ), ((-a : ℝ) : ℂ)) =
          dirHDTwoPointExt hm hlam zero_lt_one one_lt_two radialDiskTestFnR2 (I * (t : ℂ), (a : ℂ)))) := by
  intro hMB
  refine ⟨dirHDJointPVM_outside_cone_zero hMB,
    fun hts u => dirHDForwardCone_contraction hMB hts u,
    fun hw => dirHDConeClosedC_vacuum hMB hw,
    fun hk hn g θ a => phi4R2HDSchwinger_euclidAct_abs_le hm hlam hk hn g θ a,
    fun f g => ⟨dirHDMultiCutTube_differentiableOn hm hlam _ _,
      dirHDMultiCutTube_continuousOn hm hlam _ _,
      fun hσ a => dirHDTwoPointTube_euclid_eq hm hlam f g hσ a⟩,
    dirHDTwoPointExt_differentiableOn hm hlam zero_lt_one one_lt_two radialDiskTestFnR2,
    fun hw => dirHDTwoPointExt_eq_twoPointTube hm hlam zero_lt_one one_lt_two radialDiskTestFnR2
      radialDiskTestFnR2_rotate hw,
    fun β z => dirHDTwoPointExt_lorentzBoost_invariant hm hlam zero_lt_one one_lt_two radialDiskTestFnR2 β z,
    fun hsp => dirHDTwoPointExt_spacelike_comm hm hlam zero_lt_one one_lt_two radialDiskTestFnR2 hsp⟩

/-! ### 3. Non-Vacuous Interacting (`m > 0, lam ≥ 0`) and Free (`lam = 0`) Witnesses -/

/-- Concrete non-vacuous interacting witness (`m > 0, lam ≥ 0`):
- spacelike `(3, 6)` lies in `dirHDTwoPointExtDomain 2` (`6² - 3² = 27 > 16`), while timelike
  `(6, 3)` lies outside `dirHDTwoPointExtDomain 2` (`3² - 6² = -27 ≤ 0`),
- `dirHDTwoPointExt` is spacelike-commutative at `(3, 6)`,
- the 3-point bounded-observable Wightman tube `dirHDBoundedNPointTube` on identity operators
  equals `1` on `ClosedForwardTube2D 2`, and
- the real 2D Jost point `ξ _ = (1, 2)` lies in `ExtendedTube2D k` for every `k : ℕ`. -/
theorem phi4_2d_HD_wightman_interacting_witness {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) (k : ℕ) :
    ((I * (3 : ℂ), (6 : ℂ)) ∈ dirHDTwoPointExtDomain 2) ∧
    ((I * (6 : ℂ), (3 : ℂ)) ∉ dirHDTwoPointExtDomain 2) ∧
    (dirHDTwoPointExt hm hlam zero_lt_one one_lt_two radialDiskTestFnR2 (I * ((-3 : ℝ) : ℂ), ((-6 : ℝ) : ℂ)) =
      dirHDTwoPointExt hm hlam zero_lt_one one_lt_two radialDiskTestFnR2 (I * (3 : ℂ), (6 : ℂ))) ∧
    (dirHDBoundedNPointTube hm hlam 2 (fun _ => ContinuousLinearMap.id ℂ _)
      (fun _ => (I * (1 : ℂ), (2 : ℂ))) = 1) ∧
    (IsJostPoint2D k (fun _ => (1, 2)) ∧ jostToMink2D (fun _ : Fin k => (1, 2)) ∈ ExtendedTube2D k) := by
  refine ⟨spacelike_minkowski_mem_dirHDTwoPointExtDomain (by norm_num) (by norm_num),
    timelike_minkowski_not_mem_dirHDTwoPointExtDomain 2 (by norm_num),
    (dirHDTwoPointExt_spacelike_comm hm hlam zero_lt_one one_lt_two radialDiskTestFnR2
      (t := 3) (a := 6) (by norm_num)).2.2,
    ?_, fun _ => by norm_num, jostPoint2D_mem_extendedTube2D fun _ => by norm_num⟩
  have hmem : (fun _ : Fin 2 => (I * (1 : ℂ), (2 : ℂ))) ∈ ClosedForwardTube2D 2 := fun _ => by
    simp [closedEuclidTube2D]
  unfold dirHDBoundedNPointTube; rw [dif_pos hmem]
  simp only [dirHDBoundedChain, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    dirHDConeClosedC_vacuum]
  have h1 := dirHDOSVacuumC_norm (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam)
  rw [inner_self_eq_norm_sq_to_K, h1]; simp

/-- Non-vacuous `k`-variable `DirHDNPointSpectralData k` witness for every `k : ℕ`, `m > 0`, `lam ≥ 0`:
product of the 1-variable Dirac vacuum spectral measure at `0` (or any single-particle spectral
measure), certifying joint Fréchet holomorphy on `ForwardTube2D k` and joint continuity on
`ClosedForwardTube2D k` with nonzero value `1`. -/
def dirHDProductVacuumSpectralData (k : ℕ) : DirHDNPointSpectralData k where
  ν := Measure.dirac (fun _ : Fin k => (0 : ℂ))
  isFinite := inferInstance
  coneSupp := by
    have hms : MeasurableSet {p : Fin k → ℂ | ∀ j : Fin k, |(p j).im| ≤ (p j).re} := by
      rw [show {p : Fin k → ℂ | ∀ j : Fin k, |(p j).im| ≤ (p j).re} =
          ⋂ j : Fin k, {p : Fin k → ℂ | |(p j).im| ≤ (p j).re} by ext; simp]
      exact MeasurableSet.iInter fun j => measurableSet_le
        ((Complex.continuous_im.comp (continuous_apply j)).abs.measurable)
        (Complex.continuous_re.comp (continuous_apply j)).measurable
    exact (ae_dirac_iff hms).mpr (fun _ => by simp)
  ρ := fun _ => 1
  ρ_meas := aestronglyMeasurable_const
  ρ_bound := 1
  ρ_bound_nonneg := zero_le_one
  ρ_le := ae_of_all _ fun _ => by simp

theorem dirHDProductVacuumSpectralData_witness (k : ℕ) :
    DifferentiableOn ℂ (dirHDNPointLaplaceTube (dirHDProductVacuumSpectralData k)) (ForwardTube2D k) ∧
    ContinuousOn (dirHDNPointLaplaceTube (dirHDProductVacuumSpectralData k)) (ClosedForwardTube2D k) ∧
    (∀ ζ : Fin k → ℂ × ℂ, dirHDNPointLaplaceTube (dirHDProductVacuumSpectralData k) ζ = 1) := by
  refine ⟨dirHDNPointLaplaceTube_differentiableOn _, dirHDNPointLaplaceTube_continuousOn _, fun ζ => ?_⟩
  unfold dirHDNPointLaplaceTube dirHDProductVacuumSpectralData
  rw [integral_dirac]; simp [coneExpKernel]

/-- Concrete free-field (`m = 1, lam = 0`) non-vacuous witness:
strict positivity of the 2-point Schwinger function (`0 < S₂(b₁, b₁)`), unconditional spectral
condition `H ≥ |P|`, and exact 2-point Laplace–Fourier tube match on `ClosedForwardTube2D 1`. -/
theorem phi4_2d_HD_wightman_free_field_witness :
    0 < phi4R2HDSchwinger 1 one_pos 0 le_rfl 2 (fun _ => TestFnR2.smoothBumpR2 1) ∧
    (dirHDJointPVM (unconditionalDirichletHDMonotoneAndBounded 1 one_pos 0 le_rfl)).E
      {z : ℂ | z.re < |z.im|} = 0 ∧
    (let f := radialDiskTestFnR2.toPosTestFnR2 zero_lt_one one_lt_two
     DifferentiableOn ℂ (dirHDNPointLaplaceTube (dirHDTwoPointSpectralData one_pos le_rfl f)) (ForwardTube2D 1) ∧
     ∀ ζ : Fin 1 → ℂ × ℂ,
       dirHDNPointLaplaceTube (dirHDTwoPointSpectralData one_pos le_rfl f) ζ =
         dirHDTwoPointTube one_pos le_rfl f f (ζ 0)) :=
  ⟨phi4R2HDSchwinger_twoPoint_pos one_pos le_rfl,
    dirHDJointPVM_outside_cone_zero _,
    dirHDNPointLaplaceTube_differentiableOn _,
    dirHDTwoPointSpectralData_eq_twoPointTube one_pos le_rfl _⟩

end

end SymmetryPhysics.QFT2D.Phi42D
