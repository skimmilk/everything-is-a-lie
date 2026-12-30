/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.WightmanLocality4D
import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975.OS1975ContactNonInj
import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975.OS1975WickSquareRP
import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DFreeScalarWitness

/-!
# Exact 1975 Osterwalder–Schrader 4D Reconstruction Theorem

Proves unconditional 4D scalar Osterwalder–Schrader reconstruction directly from the exact 1975
axioms `E : OS1975SchwingerSystem4D` — with test functions restricted to the coincidence-free
subspace `𝒮₀(ℝ^{4n})` (vanishing with all iterated Fréchet derivatives whenever `x_i = x_j`,
`i ≠ j`), strictly time-ordered reflection positivity `(E2)` (`0 < t₁ < … < t_k`), linear growth
`(E0')` with factorial constant `C₁ · C₂^n · (n!)^β` and total Schwartz seminorm order `≤ s · n`
for one fixed `s`, Euclidean `SO(4)` (`det = 1`) and translation invariance `(E1)`, and full
permutation symmetry `(E3)` on `𝒮₀(ℝ^{4n})`, with zero analytic-continuation, density,
pointwise-bound, forward-tube, Hamiltonian, or boundary-value hypotheses.

## Headline Theorems
1. `os1975_tube_continuation_of_axioms`: unconditionally builds `OS1975TubeContinuation E` with
   reconstructed Minkowski Wightman distributions defined on ALL of `𝒮(ℝ^{4n})` (including
   coinciding Minkowski points).
2. `os1975_unconditional_reconstruction`: reconstructs `F : StandardWightmanField4D scalarSpinorRep H`
   with exact `n`-point distribution reproduction on all of Minkowski `𝒮(ℝ^{4n})`, exact Euclidean–
   Minkowski Wick-rotation agreement on all strictly time-separated Euclidean test tuples
   (`IsTimeSeparated f`) and all positive-time 2-point pairs `(θ f, g)`, `PureStarOpSpacelikeComm`,
   Reeh–Schlieder local cyclicity, operator-level Dynamical CPT (`Θ² = 1`), and
   `SatisfiesSpacelikeCluster ↔ HasUniqueVacuum`.
3. `os1975_unconditional_reconstruction_cluster`: derives `SatisfiesSpacelikeCluster` and
   `HasUniqueVacuum` from Euclidean `(E4)` clustering `SatisfiesEuclideanCluster1975 E` on `𝒮₀`.
4. `os1975_forgetful_non_injective`: witnesses the forgetful map
   `OSSchwingerSystem4D.toOS1975 : OSSchwingerSystem4D → OS1975SchwingerSystem4D` and proves it is
   **not injective** because Euclidean contact terms supported on coinciding-point diagonals
   `x_i = x_j` (e.g., 4D Gaussian white noise) vanish on `𝒮₀(ℝ^{4n})`.
5. `os1975_freeScalar_witness`: instantiates the exact 1975 reconstruction and cluster theorems on
   the 4D free massive scalar field `(freeEuclidScalarSystem hm).toOS1975`.
6. `os1975_wickSquare_witness`: instantiates the exact 1975 reconstruction on the 4D massive Wick
   square `:φ²:` (`wickSquareSystem1975 hm`), whose 2-point function `2 · G_m(z)² ~ |z|⁻⁴` is
   proved not locally integrable near `0` (`not_integrableOn_wickSquare_twoPt hm`), exhibiting a
   concrete composite free-field witness accepted directly by the 1975 axioms on `𝒮₀(ℝ^{4n})` with
   no subtraction or choice at coinciding points.

**Scope Note:**
The free massive scalar and Wick-square `:φ²:` witnesses establish non-vacuous satisfiability of
the exact 1975 axioms (including a non-locally-integrable 2-point function accepted without
subtraction), not existence of an interacting 4D quantum field theory. Non-injectivity of
`OSSchwingerSystem4D.toOS1975` is proved via diagonal contact terms; whether the forgetful map
`OSSchwingerSystem4D.toOS1975` is surjective remains open.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace BigOperators ENNReal NNReal

noncomputable section

/-! ### Section 1: Exact 1975 Unconditional Reconstruction and Clustering -/

/-- **Unconditional Analytic Tube Continuation from Exact 1975 Osterwalder–Schrader Axioms:**
Constructs `OS1975TubeContinuation E` from `E : OS1975SchwingerSystem4D` alone (`(E0)` on
`𝒮₀(ℝ^{4n})`, `(E0')` linear growth of total Schwartz order `≤ s · n`, `(E1)` `SO(4)` +
translations, `(E2)` strictly time-ordered reflection positivity `0 < t₁ < … < t_k`, and `(E3)`
permutation symmetry on `𝒮₀(ℝ^{4n})`), producing tempered Minkowski Wightman distributions
`W n : SchwartzConfig n →L[ℂ] ℂ` on ALL of `𝒮(ℝ^{4n})`.

**Euclidean agreement domain:** `euclid_match_all` holds on all strictly time-separated Euclidean
test tuples (`IsTimeSeparated f`, whose product lies in `𝒮₀(ℝ^{4(m+1)})`), and `euclid_match_two`
holds on all positive-time pairs `(θ f, g)` (`f, g : PosTestFn4D`). -/
def os1975_tube_continuation_of_axioms (E : OS1975SchwingerSystem4D) :
    OS1975TubeContinuation E where
  W := osWightmanDist E
  norm_zero := osWightmanDist_norm_zero E
  poincare_inv g Φ := osWightmanDist_poincare_inv E g Φ
  hermitian f := osWightmanDist_hermitian E f
  positivity N w c := osWightmanDist_positivity E N w c
  spectral_support m := osWightmanDist_spectral_support E m
  spacelike_comm k f hsep := osWightmanDist_spacelike_comm E k f hsep
  euclid_match_all m f hf := osWightmanDist_euclid_match_all E m f hf
  euclid_match_two f g := osWightmanDist_euclid_match_two E f g

/-- **Exact 1975 Unconditional 4D Osterwalder–Schrader Reconstruction Theorem:**
From `E : OS1975SchwingerSystem4D` alone (`𝒮₀(ℝ^{4n})` test space, strictly time-ordered
reflection positivity `0 < t₁ < … < t_k`, and `(E0')` linear growth of total Schwartz order
`≤ s · n`), reconstructs `F : StandardWightmanField4D scalarSpinorRep H` with:
1. Tempered `n`-point Minkowski Wightman distributions on ALL of `𝒮(ℝ^{4n})` (including coinciding
   Minkowski points), `wightmanDist F b α = osWightmanDist E n`;
2. Exact Euclidean–Minkowski agreement against `E.S (m + 1)` on all strictly time-separated
   Euclidean test tuples (`IsTimeSeparated f`, in `𝒮₀(ℝ^{4(m+1)})`), and at `n = 2` against `E.S 2`
   on all positive-time pairs `(θ f, g)` (`f, g : PosTestFn4D`);
3. Operator-level all-pair spacelike commutativity (`PureStarOpSpacelikeComm`, bosonic
   Spin–Statistics for `scalarSpinorRep`);
4. Automatic Reeh–Schlieder local cyclicity on every nonempty open `𝒪 ⊆ ℝ⁴`;
5. Automatic operator-level Dynamical CPT (`Θ² = 1`, antiunitary, vacuum-invariant, Poincaré
   CPT-covariant);
6. Exact cluster–vacuum equivalence `SatisfiesSpacelikeCluster ↔ HasUniqueVacuum`. -/
theorem os1975_unconditional_reconstruction (E : OS1975SchwingerSystem4D) :
    let C := os1975_tube_continuation_of_axioms E
    let F := C.reconstructField
    (∀ {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin 1), wightmanDist F b α = C.W n) ∧
    (∀ (m : ℕ) (f : Fin (m + 1) → TestFn4D) (hf : IsTimeSeparated f),
      E.S (m + 1) ⟨prodSchwartz f, prodSchwartz_mem_zeroAtCoincidences_of_timeSeparated hf⟩ =
        ∫ x : Fin (m + 1) → Momentum,
          (∏ k : Fin (m + 1), f k (x k)) *
            tubeLaplace m (wightmanDiffDist F (fun _ => false) (fun _ => 0)) (euclidWickDiff m x)) ∧
    (∀ (f g : PosTestFn4D),
      E.S 2 ⟨prodSchwartz ![thetaTestFn f.1, g.1], twoPt_theta_mem_zeroAtCoincidences f g⟩ =
        ∫ p : Momentum × Momentum,
          thetaTestFn f.1 p.1 * g.1 p.2 *
            tubeLaplace 1 (wightmanDiffDist F ![false, false] ![0, 0]) (euclidWickDiff1 p.1 p.2)) ∧
    (Even scalarSpinorRep.parity ∧ PureStarOpSpacelikeComm F.toPureWightmanField4D) ∧
    (∀ {𝒪 : Set Momentum}, IsOpen 𝒪 → 𝒪.Nonempty →
      Dense (Submodule.span ℂ (localPureStarFieldMonomials F.toPureWightmanField4D 𝒪) :
        Set (ReconstructedHilbert C.toWightmanDistSystem))) ∧
    (∃ Θ : ReconstructedHilbert C.toWightmanDistSystem ≃ₗᵢ⋆[ℂ]
        ReconstructedHilbert C.toWightmanDistSystem,
      (∀ ψ χ, ⟪Θ ψ, Θ χ⟫_ℂ = ⟪χ, ψ⟫_ℂ) ∧
      Θ F.Ω = F.Ω ∧
      (∀ (g : PoincareCover) (ψ : ReconstructedHilbert C.toWightmanDistSystem),
        Θ (F.U g ψ) = F.U ⟨g.rot, -g.trans⟩ (Θ ψ)) ∧
      (∀ ψ : ReconstructedHilbert C.toWightmanDistSystem, Θ (Θ ψ) = ψ)) ∧
    (SatisfiesSpacelikeCluster C.toWightmanDistSystem ↔ HasUniqueVacuum F) := by
  intro C F
  obtain ⟨hW, hall, htwo, hcomm, hrs, hcpt, hcl⟩ := C.os1975_tube_bridge_master
  exact ⟨hW, hall, htwo, ⟨⟨0, rfl⟩, hcomm⟩, hrs, hcpt, hcl⟩

/-- **Exact 1975 Unconditional 4D Reconstruction with `(E4)` Euclidean Clustering on `𝒮₀`:**
If `E : OS1975SchwingerSystem4D` additionally satisfies `SatisfiesEuclideanCluster1975 E`, then
the unconditionally reconstructed Wightman system satisfies `SatisfiesSpacelikeCluster` and its
reconstructed field `F` has a unique translation-invariant vacuum ray (`HasUniqueVacuum F`).

**Euclidean agreement domain:** inherits the strictly time-separated all-`n` and positive-time
2-point Euclidean–Minkowski agreement of `os1975_unconditional_reconstruction`. -/
theorem os1975_unconditional_reconstruction_cluster (E : OS1975SchwingerSystem4D)
    (hclust : SatisfiesEuclideanCluster1975 E) :
    let C := os1975_tube_continuation_of_axioms E
    SatisfiesSpacelikeCluster C.toWightmanDistSystem ∧
    HasUniqueVacuum C.reconstructField := by
  intro C
  have hsp : SatisfiesSpacelikeCluster C.toWightmanDistSystem :=
    fun _ _ _ _ f₁ f₂ v hv => osWightmanDist_spacelike_cluster E hclust f₁ f₂ v hv
  exact ⟨hsp, C.os1975_tube_bridge_master.2.2.2.2.2.2.mp hsp⟩

/-- **Forgetful Map Non-Injectivity via Diagonal Contact Terms:**
Every full-`𝒮(ℝ^{4n})` system `OSSchwingerSystem4D` restricts to an `OS1975SchwingerSystem4D` via
`OSSchwingerSystem4D.toOS1975`, but this map is **not injective** because contact terms supported
on coinciding-point diagonals `x_i = x_j` (such as 4D Gaussian white noise) vanish identically on
`𝒮₀(ℝ^{4n})`. The 1975 axioms determine the reconstructed Minkowski Wightman field, not the
Euclidean distributions at coinciding points. -/
theorem os1975_forgetful_non_injective :
    ¬ Function.Injective OSSchwingerSystem4D.toOS1975 ∧
    ultralocalWhiteNoiseOS4D ≠ trivialVacuumOS4D ∧
    ultralocalWhiteNoiseOS4D.toOS1975 = trivialVacuumOS4D.toOS1975 :=
  ⟨not_injective_toOS1975, ultralocalWhiteNoiseOS4D_ne_trivialVacuum, ultralocalWhiteNoiseOS4D_toOS1975_eq⟩

/-! ### Section 2: Non-Vacuous Free Massive Scalar Witness (`m > 0`) -/

def freeScalarPosBump1975 : PosTestFn4D :=
  ⟨euclidTransTestFn (euclidTimeVec 1) (gevreyBump4D 1 zero_lt_one), fun x hx => by
    rw [euclidTransTestFn_apply]
    refine gevreyBump4D_eq_zero_of_norm_ge zero_lt_one ?_
    have h0 : |x 0 - 1| ≤ ‖x - euclidTimeVec 1‖ := by
      simpa [Real.norm_eq_abs, euclidTimeVec] using norm_le_pi_norm (x - euclidTimeVec 1) 0
    have hge : 1 ≤ |x 0 - 1| := by rw [abs_of_nonpos (by linarith)]; linarith
    linarith⟩

lemma freeScalarPosBump1975_two_pt_ne_zero {m : ℝ} (hm : 0 < m) :
    (freeEuclidScalarSystem hm).S 2
      (prodSchwartz ![thetaTestFn freeScalarPosBump1975.1, freeScalarPosBump1975.1]) ≠ 0 := by
  change freeEuclidSchwingerDist hm 2
      (prodSchwartz ![thetaTestFn freeScalarPosBump1975.1, freeScalarPosBump1975.1]) ≠ 0
  rw [freeEuclidSchwingerDist_two, euclidProp2_theta_eq_laplace hm freeScalarPosBump1975 freeScalarPosBump1975]
  intro hzero
  have hint_m := integrable_osLaplaceFourier_mul hm freeScalarPosBump1975 freeScalarPosBump1975
  have hre : (∫ p : Fin 3 → ℝ,
      star (osLaplaceFourier hm freeScalarPosBump1975 p) * osLaplaceFourier hm freeScalarPosBump1975 p
      ∂(onShellMeasure m)).re = 0 := by rw [hzero, Complex.zero_re]
  rw [← RCLike.re_eq_complex_re, ← integral_re hint_m] at hre
  have hpt_re (p : Fin 3 → ℝ) :
      RCLike.re (star (osLaplaceFourier hm freeScalarPosBump1975 p) * osLaplaceFourier hm freeScalarPosBump1975 p) =
        ‖osLaplaceFourier hm freeScalarPosBump1975 p‖ ^ 2 := by
    rw [RCLike.re_eq_complex_re, RCLike.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]
  simp_rw [hpt_re] at hre
  rw [onShellMeasure, lorentzInvMeasure, integral_withDensity_eq_integral_toReal_smul
    (continuous_invEnergyDensity hm).measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at hre
  have hcont_L : Continuous (osLaplaceFourier hm freeScalarPosBump1975) := by
    have hdom : Integrable (fun x : Momentum => ‖freeScalarPosBump1975.1 x‖) volume :=
      freeScalarPosBump1975.1.integrable.norm
    refine MeasureTheory.continuous_of_dominated
      (F := fun (p : Fin 3 → ℝ) (x : Momentum) =>
        freeScalarPosBump1975.1 x * ((Real.exp (-omegaMass m p * x 0) : ℝ) : ℂ) *
          Complex.exp (-I * ((p 0 * x 1 + p 1 * x 2 + p 2 * x 3 : ℝ) : ℂ)))
      (bound := fun x => ‖freeScalarPosBump1975.1 x‖) (fun p => ?_) (fun p => ae_of_all _ fun x => ?_)
      hdom (ae_of_all _ fun x => ?_)
    · have h1 : Continuous fun x : Momentum =>
          freeScalarPosBump1975.1 x * ((Real.exp (-omegaMass m p * x 0) : ℝ) : ℂ) *
            Complex.exp (-I * ((p 0 * x 1 + p 1 * x 2 + p 2 * x 3 : ℝ) : ℂ)) :=
        (freeScalarPosBump1975.1.continuous.mul
          (Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul (continuous_apply 0))))).mul
          (by fun_prop)
      exact h1.aestronglyMeasurable
    · by_cases hx : x 0 ≤ 0
      · rw [freeScalarPosBump1975.2 x hx, zero_mul, zero_mul, norm_zero]
      · push Not at hx
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          show -I * ((p 0 * x 1 + p 1 * x 2 + p 2 * x 3 : ℝ) : ℂ) =
            ((-(p 0 * x 1 + p 1 * x 2 + p 2 * x 3) : ℝ) : ℂ) * I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one]
        exact mul_le_of_le_one_right (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [massShellEnergy_pos hm p]))
    · unfold omegaMass
      exact (continuous_const.mul (Complex.continuous_ofReal.comp
        (Real.continuous_exp.comp (((continuous_massShellEnergy m).neg).mul continuous_const)))).mul
        (by fun_prop)
  have hcont_f : Continuous (fun p : Fin 3 → ℝ =>
      (ENNReal.ofReal (invEnergyDensity m p)).toReal • ‖osLaplaceFourier hm freeScalarPosBump1975 p‖ ^ 2) := by
    have heq : (fun p : Fin 3 → ℝ =>
        (ENNReal.ofReal (invEnergyDensity m p)).toReal • ‖osLaplaceFourier hm freeScalarPosBump1975 p‖ ^ 2) =
        fun p => invEnergyDensity m p * ‖osLaplaceFourier hm freeScalarPosBump1975 p‖ ^ 2 := funext fun p => by
      rw [ENNReal.toReal_ofReal (invEnergyDensity_pos hm p).le, smul_eq_mul]
    rw [heq]; exact (continuous_invEnergyDensity hm).mul (hcont_L.norm.pow 2)
  have hint_f : Integrable (fun p : Fin 3 → ℝ =>
      (ENNReal.ofReal (invEnergyDensity m p)).toReal • ‖osLaplaceFourier hm freeScalarPosBump1975 p‖ ^ 2) volume := by
    have hre_int := hint_m.re
    simp_rw [hpt_re] at hre_int
    rw [onShellMeasure, lorentzInvMeasure] at hre_int
    have hnn : (fun p : Fin 3 → ℝ => ENNReal.ofReal (invEnergyDensity m p)) =
        fun p => ((Real.toNNReal (invEnergyDensity m p) : ℝ≥0) : ℝ≥0∞) := by ext p; simp [ENNReal.ofReal]
    rw [hnn, integrable_withDensity_iff_integrable_smul
      (continuous_invEnergyDensity hm).measurable.real_toNNReal] at hre_int
    refine hre_int.congr (ae_of_all _ fun p => ?_)
    dsimp only
    rw [NNReal.smul_def, smul_eq_mul, smul_eq_mul, ENNReal.toReal_ofReal (invEnergyDensity_pos hm p).le,
      Real.coe_toNNReal _ (invEnergyDensity_pos hm p).le]
  have hae0 := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun p => smul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)) hint_f).mp hre
  have hval0 : (ENNReal.ofReal (invEnergyDensity m 0)).toReal • ‖osLaplaceFourier hm freeScalarPosBump1975 0‖ ^ 2 = 0 :=
    congrFun (MeasureTheory.Measure.eq_of_ae_eq hae0 hcont_f continuous_const) 0
  rw [smul_eq_mul, ENNReal.toReal_ofReal (invEnergyDensity_pos hm 0).le, mul_eq_zero] at hval0
  rcases hval0 with hdens | hL0
  · exact (invEnergyDensity_pos hm 0).ne' hdens
  · have hL_zero : osLaplaceFourier hm freeScalarPosBump1975 0 = 0 :=
      norm_eq_zero.mp (by nlinarith [norm_nonneg (osLaplaceFourier hm freeScalarPosBump1975 0)])
    have hre0 : RCLike.re (osLaplaceFourier hm freeScalarPosBump1975 0) = 0 := by rw [hL_zero, map_zero]
    unfold osLaplaceFourier at hre0
    simp only [Pi.zero_apply, zero_mul, add_zero, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero, mul_one] at hre0
    have hint0 : Integrable (fun x : Momentum =>
        freeScalarPosBump1975.1 x * ((Real.exp (-omegaMass m 0 * x 0) : ℝ) : ℂ)) volume := by
      refine freeScalarPosBump1975.1.integrable.norm.mono' ?_ (ae_of_all _ fun x => ?_)
      · exact (freeScalarPosBump1975.1.continuous.mul
          (Complex.continuous_ofReal.comp
            (Real.continuous_exp.comp (continuous_const.mul (continuous_apply 0))))).aestronglyMeasurable
      · by_cases hx : x 0 ≤ 0
        · rw [freeScalarPosBump1975.2 x hx, zero_mul, norm_zero]
        · push Not at hx
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_right (norm_nonneg _)
            (Real.exp_le_one_iff.mpr (by nlinarith [massShellEnergy_pos hm 0]))
    rw [← integral_re hint0] at hre0
    let bumpReal (x : Momentum) : ℝ := ∏ μ : Fin 4, gevreyScaled1D 1 ((x - euclidTimeVec 1) μ)
    have hpt0 (x : Momentum) :
        RCLike.re (freeScalarPosBump1975.1 x * ((Real.exp (-omegaMass m 0 * x 0) : ℝ) : ℂ)) =
        bumpReal x * Real.exp (-omegaMass m 0 * x 0) := by
      rw [RCLike.re_eq_complex_re]
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
      have hfv : freeScalarPosBump1975.1 x = gevreyBump4D 1 zero_lt_one (x - euclidTimeVec 1) :=
        euclidTransTestFn_apply (euclidTimeVec 1) (gevreyBump4D 1 zero_lt_one) x
      rw [hfv, gevreyBump4D_apply, ← Complex.ofReal_prod, Complex.ofReal_re]
    have hcont0 : Continuous (fun x : Momentum => bumpReal x * Real.exp (-omegaMass m 0 * x 0)) :=
      (continuous_finsetProd _ fun μ _ => gevreyScaled1D_contDiff.continuous.comp
        ((continuous_apply μ).comp (continuous_id.sub continuous_const))).mul
        (Real.continuous_exp.comp (continuous_const.mul (continuous_apply 0)))
    have hint0_re : Integrable (fun x : Momentum => bumpReal x * Real.exp (-omegaMass m 0 * x 0)) volume := by
      simpa only [hpt0] using hint0.re
    simp_rw [hpt0] at hre0
    have hae_x := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae
      (ae_of_all _ fun x => mul_nonneg (Finset.prod_nonneg fun μ _ => gevreyScaled1D_nonneg zero_lt_one _)
        (Real.exp_pos _).le) hint0_re).mp hre0
    have h0_at := congrFun (MeasureTheory.Measure.eq_of_ae_eq hae_x hcont0 continuous_const) (euclidTimeVec 1)
    simp only [Pi.zero_apply, mul_eq_zero] at h0_at
    rcases h0_at with hb0 | hexp0
    · have hpos1 : 0 < gevreyScaled1D 1 0 := by
        unfold gevreyScaled1D gevreyBump1D gevreyRaw1D
        simp only [div_one, inv_one, one_mul]
        exact mul_pos gevreyNormConst_pos (expNegInvGlue.pos_of_pos (by norm_num))
      have hpos4 : 0 < bumpReal (euclidTimeVec 1) := by
        dsimp only [bumpReal]; rw [sub_self]
        exact Finset.prod_pos fun μ _ => by simpa using hpos1
      exact hpos4.ne' hb0
    · exact (Real.exp_pos _).ne' hexp0

/-- **Non-Vacuous Witness 1 — Exact 1975 Reconstruction on the 4D Free Massive Scalar (`m > 0`):**
Instantiates `os1975_unconditional_reconstruction` and `os1975_unconditional_reconstruction_cluster`
on `E := (freeEuclidScalarSystem hm).toOS1975`, proving non-triviality
(`wightmanDist F ![false, false] ![0, 0] ≠ 0`), exact Euclidean–Minkowski agreement on all strictly
time-separated Euclidean test tuples (`IsTimeSeparated f`) and positive-time 2-point pairs,
`PureStarOpSpacelikeComm`, Reeh–Schlieder, Dynamical CPT (`Θ² = 1`), `SatisfiesSpacelikeCluster`,
and `HasUniqueVacuum`. -/
theorem os1975_freeScalar_witness {m : ℝ} (hm : 0 < m) :
    let E := (freeEuclidScalarSystem hm).toOS1975
    let C := os1975_tube_continuation_of_axioms E
    let F := C.reconstructField
    wightmanDist F ![false, false] ![0, 0] ≠ 0 ∧
    (∀ (f g : PosTestFn4D),
      E.S 2 ⟨prodSchwartz ![thetaTestFn f.1, g.1], twoPt_theta_mem_zeroAtCoincidences f g⟩ =
        ∫ p : Momentum × Momentum,
          thetaTestFn f.1 p.1 * g.1 p.2 *
            tubeLaplace 1 (wightmanDiffDist F ![false, false] ![0, 0]) (euclidWickDiff1 p.1 p.2)) ∧
    (∀ (n : ℕ) (f : Fin (n + 1) → TestFn4D) (hf : IsTimeSeparated f),
      E.S (n + 1) ⟨prodSchwartz f, prodSchwartz_mem_zeroAtCoincidences_of_timeSeparated hf⟩ =
        ∫ x : Fin (n + 1) → Momentum,
          (∏ k : Fin (n + 1), f k (x k)) *
            tubeLaplace n (wightmanDiffDist F (fun _ => false) (fun _ => 0)) (euclidWickDiff n x)) ∧
    PureStarOpSpacelikeComm F.toPureWightmanField4D ∧
    (∀ {𝒪 : Set Momentum}, IsOpen 𝒪 → 𝒪.Nonempty →
      Dense (Submodule.span ℂ (localPureStarFieldMonomials F.toPureWightmanField4D 𝒪) :
        Set (ReconstructedHilbert C.toWightmanDistSystem))) ∧
    (∃ Θ : ReconstructedHilbert C.toWightmanDistSystem ≃ₗᵢ⋆[ℂ]
        ReconstructedHilbert C.toWightmanDistSystem,
      (∀ ψ χ, ⟪Θ ψ, Θ χ⟫_ℂ = ⟪χ, ψ⟫_ℂ) ∧
      Θ F.Ω = F.Ω ∧
      (∀ (g : PoincareCover) (ψ : ReconstructedHilbert C.toWightmanDistSystem),
        Θ (F.U g ψ) = F.U ⟨g.rot, -g.trans⟩ (Θ ψ)) ∧
      (∀ ψ : ReconstructedHilbert C.toWightmanDistSystem, Θ (Θ ψ) = ψ)) ∧
    SatisfiesSpacelikeCluster C.toWightmanDistSystem ∧
    HasUniqueVacuum F := by
  intro E C F
  obtain ⟨_, hall, htwo, ⟨_, hcomm⟩, hrs, hcpt, _⟩ := os1975_unconditional_reconstruction E
  obtain ⟨hsp, huv⟩ := os1975_unconditional_reconstruction_cluster E
    (SatisfiesEuclideanCluster.toOS1975 (freeEuclidScalarSystem_cluster hm))
  have hne : wightmanDist F ![false, false] ![0, 0] ≠ 0 := by
    intro h0
    have hdiff0 : wightmanDiffDist F ![false, false] ![0, 0] = 0 := by
      ext G; unfold wightmanDiffDist; rw [h0]; rfl
    have htl0 : ∀ z, tubeLaplace 1 (wightmanDiffDist F ![false, false] ![0, 0]) z = 0 := fun z => by
      rw [hdiff0]; unfold tubeLaplace temperedLaplace; split_ifs <;> simp
    have hS0 := htwo freeScalarPosBump1975 freeScalarPosBump1975
    have hzero_int : (∫ p : Momentum × Momentum,
        thetaTestFn freeScalarPosBump1975.1 p.1 * freeScalarPosBump1975.1 p.2 *
          tubeLaplace 1 (wightmanDiffDist F ![false, false] ![0, 0]) (euclidWickDiff1 p.1 p.2)) = 0 := by
      simp_rw [htl0, mul_zero, integral_zero]
    rw [hzero_int] at hS0
    exact freeScalarPosBump1975_two_pt_ne_zero hm hS0
  exact ⟨hne, htwo, hall, hcomm, hrs, hcpt, hsp, huv⟩

/-! ### Section 3: Non-Locally-Integrable Composite Witness — 4D Massive Wick Square `:φ²:` -/

private def wickSquarePosBump {m : ℝ} (hm : 0 < m) : PosTestFn4D :=
  let δ : ℝ := min (1 / 2) (1 / (4 * m))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  ⟨euclidTransTestFn (euclidTimeVec δ) (gevreyBump4D δ hδ), fun x hx => by
    rw [euclidTransTestFn_apply]
    refine gevreyBump4D_eq_zero_of_norm_ge hδ ?_
    have h0 : |x 0 - δ| ≤ ‖x - euclidTimeVec δ‖ := by
      simpa [Real.norm_eq_abs, euclidTimeVec] using norm_le_pi_norm (x - euclidTimeVec δ) 0
    have hge : δ ≤ |x 0 - δ| := by rw [abs_of_nonpos (by linarith)]; linarith
    linarith⟩

private lemma wickSquarePosBump_two_pt_ne_zero {m : ℝ} (hm : 0 < m) :
    (wickSquareSystem1975 hm).S 2
      ⟨prodSchwartz ![thetaTestFn (wickSquarePosBump hm).1, (wickSquarePosBump hm).1],
        twoPt_theta_mem_zeroAtCoincidences (wickSquarePosBump hm) (wickSquarePosBump hm)⟩ ≠ 0 := by
  let δ : ℝ := min (1 / 2) (1 / (4 * m))
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  let b := wickSquarePosBump hm
  let Φ : S0Config 2 := ⟨prodSchwartz ![thetaTestFn b.1, b.1], twoPt_theta_mem_zeroAtCoincidences b b⟩
  change wickSquareDist4D m 2 Φ ≠ 0
  rw [wickSquareDist4D_two m Φ]
  let bumpR (u : Momentum) : ℝ := ∏ μ : Fin 4, gevreyScaled1D δ ((u - euclidTimeVec δ) μ)
  have hb_eq (u : Momentum) : b.1 u = ((bumpR u : ℝ) : ℂ) := by
    change euclidTransTestFn (euclidTimeVec δ) (gevreyBump4D δ hδ) u = _
    rw [euclidTransTestFn_apply, gevreyBump4D_apply, Complex.ofReal_prod]
  have hth_eq (u : Momentum) : thetaTestFn b.1 u = ((bumpR (timeReflect4D u) : ℝ) : ℂ) := by
    rw [thetaTestFn_apply, hb_eq, Complex.star_def, Complex.conj_ofReal]
  let g (x : Fin 2 → Momentum) : ℝ :=
    bumpR (timeReflect4D (x 0)) * bumpR (x 1) * (2 * (heatKernelProp4D m (x 0 - x 1)) ^ 2)
  have hpt (x : Fin 2 → Momentum) :
      Φ.1 x * ((2 * (heatKernelProp4D m (x 0 - x 1)) ^ 2 : ℝ) : ℂ) = ((g x : ℝ) : ℂ) := by
    have hΦ : Φ.1 x = thetaTestFn b.1 (x 0) * b.1 (x 1) := by
      change (∏ k : Fin 2, (![thetaTestFn b.1, b.1] k) (x k)) = _; simp [Fin.prod_univ_two]
    rw [hΦ, hth_eq, hb_eq]; dsimp only [g]; push_cast; ring
  simp_rw [hpt]
  have hcoe : (∫ x : Fin 2 → Momentum, ((g x : ℝ) : ℂ)) = ((∫ x : Fin 2 → Momentum, g x : ℝ) : ℂ) :=
    integral_ofReal
  rw [hcoe, ne_eq, Complex.ofReal_eq_zero]
  intro hzero
  let P₁ : LoopFreePairing 2 :=
    ⟨Equiv.swap ((0 : Fin 2), (0 : Fin 2)) (1, 0) * Equiv.swap ((0 : Fin 2), (1 : Fin 2)) (1, 1),
     fun ⟨i, a⟩ => by fin_cases i <;> fin_cases a <;> decide,
     fun ⟨i, a⟩ => by fin_cases i <;> fin_cases a <;> decide⟩
  have hkerP1 (x : Fin 2 → Momentum) : wickSquareKernel m P₁ x = (heatKernelProp4D m (x 0 - x 1)) ^ 2 := by
    unfold wickSquareKernel
    have hset : lfPairsOf P₁ = {((0 : Fin 2), (0 : Fin 2)), ((0 : Fin 2), (1 : Fin 2))} := by
      ext ⟨i, a⟩; fin_cases i <;> fin_cases a <;> simp [lfPairsOf, P₁] <;> decide
    have h00 : (P₁.1 ((0 : Fin 2), (0 : Fin 2))).1 = 1 := by decide
    have h01 : (P₁.1 ((0 : Fin 2), (1 : Fin 2))).1 = 1 := by decide
    rw [hset, Finset.prod_pair (by decide), h00, h01, sq]
  have hint_g : Integrable g volume := by
    have h1 := ((integrable_wickSquare_pairing m P₁ Φ).const_mul (2 : ℂ)).re
    refine h1.congr (ae_of_all _ fun x => ?_)
    dsimp only; rw [hkerP1]
    have hΦ : Φ.1 x = ((bumpR (timeReflect4D (x 0)) * bumpR (x 1) : ℝ) : ℂ) := by
      change (∏ k : Fin 2, (![thetaTestFn b.1, b.1] k) (x k)) = _
      simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hth_eq, hb_eq, Complex.ofReal_mul]
    rw [hΦ, show (2 : ℂ) * (((bumpR (timeReflect4D (x 0)) * bumpR (x 1) : ℝ) : ℂ) *
        (((heatKernelProp4D m (x 0 - x 1)) ^ 2 : ℝ) : ℂ)) = ((g x : ℝ) : ℂ) by dsimp only [g]; push_cast; ring]
    exact Complex.ofReal_re (g x)
  have hbump_cont : Continuous bumpR :=
    continuous_finsetProd _ fun μ _ => gevreyScaled1D_contDiff.continuous.comp
      ((continuous_apply μ).comp (continuous_id.sub continuous_const))
  have hcont_g : Continuous g := continuous_iff_continuousAt.mpr fun x => by
    by_cases hne : x 0 ≠ x 1
    · have hsub_ne : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr hne
      have hhk : ContinuousAt (fun y : Fin 2 → Momentum => heatKernelProp4D m (y 0 - y 1)) x :=
        ((continuousOn_heatKernelProp4D m).continuousAt (isOpen_ne.mem_nhds hsub_ne)).comp
          (f := fun y : Fin 2 → Momentum => y 0 - y 1)
          (((continuous_apply (0 : Fin 2)).sub (continuous_apply (1 : Fin 2))).continuousAt)
      have h1 : ContinuousAt (fun y : Fin 2 → Momentum => bumpR (timeReflect4D (y 0)) * bumpR (y 1)) x :=
        ((hbump_cont.comp (timeReflectCLE.continuous.comp (continuous_apply 0))).mul
          (hbump_cont.comp (continuous_apply 1))).continuousAt
      exact h1.mul (continuousAt_const.mul (hhk.pow 2))
    · push Not at hne
      have hzero_nhd : g =ᶠ[𝓝 x] 0 := by
        by_cases hx0 : -(δ / 4) < x 0 0
        · have hopen0 : IsOpen {y : Fin 2 → Momentum | -(δ / 4) < y 0 0} :=
            isOpen_lt continuous_const ((continuous_apply (0 : Fin 4)).comp (continuous_apply (0 : Fin 2)))
          filter_upwards [hopen0.mem_nhds hx0] with y (hy : -(δ / 4) < y 0 0)
          have hge : δ / 2 ≤ ‖timeReflect4D (y 0) - euclidTimeVec δ‖ := by
            have h0 : |(-y 0 0) - δ| ≤ ‖timeReflect4D (y 0) - euclidTimeVec δ‖ := by
              simpa [Real.norm_eq_abs, timeReflect4D, euclidTimeVec] using
                norm_le_pi_norm (timeReflect4D (y 0) - euclidTimeVec δ) 0
            have h1 : δ / 2 ≤ |(-y 0 0) - δ| := by rw [abs_of_neg (by linarith)]; linarith
            linarith
          have hb0 : bumpR (timeReflect4D (y 0)) = 0 := by
            have h := gevreyBump4D_eq_zero_of_norm_ge hδ hge
            rw [gevreyBump4D_apply, ← Complex.ofReal_prod, Complex.ofReal_eq_zero] at h
            exact h
          simp [g, hb0]
        · push Not at hx0
          have hx1 : x 1 0 < δ / 4 := by rw [← hne]; linarith
          have hopen1 : IsOpen {y : Fin 2 → Momentum | y 1 0 < δ / 4} :=
            isOpen_lt ((continuous_apply (0 : Fin 4)).comp (continuous_apply (1 : Fin 2))) continuous_const
          filter_upwards [hopen1.mem_nhds hx1] with y (hy : y 1 0 < δ / 4)
          have hge : δ / 2 ≤ ‖y 1 - euclidTimeVec δ‖ := by
            have h0 : |y 1 0 - δ| ≤ ‖y 1 - euclidTimeVec δ‖ := by
              simpa [Real.norm_eq_abs, euclidTimeVec] using norm_le_pi_norm (y 1 - euclidTimeVec δ) 0
            have h1 : δ / 2 ≤ |y 1 0 - δ| := by rw [abs_of_neg (by linarith)]; linarith
            linarith
          have hb0 : bumpR (y 1) = 0 := by
            have h := gevreyBump4D_eq_zero_of_norm_ge hδ hge
            rw [gevreyBump4D_apply, ← Complex.ofReal_prod, Complex.ofReal_eq_zero] at h
            exact h
          simp [g, hb0]
      exact (continuousAt_const (y := (0 : ℝ))).congr hzero_nhd.symm
  have hgnn (x : Fin 2 → Momentum) : 0 ≤ g x :=
    mul_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => gevreyScaled1D_nonneg hδ _)
      (Finset.prod_nonneg fun _ _ => gevreyScaled1D_nonneg hδ _)) (by positivity)
  have hae0 := (MeasureTheory.integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hgnn) hint_g).mp hzero
  let z₀ : Fin 2 → Momentum := ![euclidTimeVec (-δ), euclidTimeVec δ]
  have hz0 : g z₀ = 0 := congrFun (MeasureTheory.Measure.eq_of_ae_eq hae0 hcont_g continuous_const) z₀
  have hb_pos : 0 < bumpR (euclidTimeVec δ) := by
    dsimp only [bumpR]; rw [sub_self]
    refine Finset.prod_pos fun _ _ => ?_
    unfold gevreyScaled1D gevreyBump1D gevreyRaw1D
    simp only [Pi.zero_apply, zero_div, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
    exact mul_pos (inv_pos.mpr hδ) (mul_pos gevreyNormConst_pos (expNegInvGlue.pos_of_pos (by norm_num)))
  have htr0 : timeReflect4D (z₀ 0) = euclidTimeVec δ := by
    ext μ; fin_cases μ <;> simp [z₀, timeReflect4D, euclidTimeVec]
  have hdiff_ne : z₀ 0 - z₀ 1 ≠ 0 := by
    intro h; have := congrFun h 0; simp [z₀, euclidTimeVec] at this; linarith
  have hsmall : m ^ 2 * eucNormSq (z₀ 0 - z₀ 1) ≤ 1 := by
    have heuc : eucNormSq (z₀ 0 - z₀ 1) = (2 * δ) ^ 2 := by
      unfold eucNormSq; simp [z₀, euclidTimeVec]; ring
    rw [heuc]
    have hδ_le : δ ≤ 1 / (4 * m) := min_le_right _ _
    have h2δ : 2 * δ ≤ 1 / (2 * m) :=
      (mul_le_mul_of_nonneg_left hδ_le zero_le_two).trans_eq (by ring)
    have hsq : (2 * δ) ^ 2 ≤ (1 / (2 * m)) ^ 2 := pow_le_pow_left₀ (by positivity) h2δ 2
    have hmul := mul_le_mul_of_nonneg_left hsq (sq_nonneg m)
    have hcancel : m ^ 2 * (1 / (2 * m)) ^ 2 = 1 / 4 := by field_simp; ring
    linarith
  have hhk_pos : 0 < heatKernelProp4D m (z₀ 0 - z₀ 1) := by
    have hlo := heatKernelProp4D_ge_inv_sq hm hdiff_ne hsmall
    have hr2 := eucNormSq_pos_of_ne_zero hdiff_ne
    have hpos : 0 < Real.exp (-9 / 4) * (4 * Real.pi ^ 2 * eucNormSq (z₀ 0 - z₀ 1))⁻¹ := by positivity
    linarith
  have hg_pos : 0 < g z₀ := by
    dsimp only [g]; rw [htr0, show z₀ 1 = euclidTimeVec δ from rfl]
    exact mul_pos (mul_pos hb_pos hb_pos) (mul_pos two_pos (sq_pos_of_pos hhk_pos))
  exact hg_pos.ne' hz0

/-- **Non-Vacuous Witness 2 — 4D Massive Wick Square `:φ²:` (`m > 0`):**
Instantiates `os1975_unconditional_reconstruction` directly on `wickSquareSystem1975 hm`, whose
2-point Schwinger function `2 · G_m(x - y)²` grows like `|x - y|⁻⁴` near zero and is proved
**not locally integrable** on `Metric.ball 0 1` (`not_integrableOn_wickSquare_twoPt hm`).

This exhibits a concrete 4D composite free-field witness accepted directly by the exact 1975
axioms on `𝒮₀(ℝ^{4n})` (with strictly time-ordered `(E2)` and `(E0')` of total Schwartz order
`≤ 8 · n`) with **no subtraction or choice at coinciding points**, reconstructing a non-trivial
4D Minkowski Wightman field (`wightmanDist F ![false, false] ![0, 0] ≠ 0`) on ALL of Minkowski
`𝒮(ℝ^{4n})` that agrees with `wickSquareDist4D m` on all strictly time-separated Euclidean test
tuples (`IsTimeSeparated f`) and positive-time 2-point pairs `(θ f, g)`.

(Note: this witnesses a non-locally-integrable composite free field; it does not claim existence of
an interacting 4D QFT, nor non-surjectivity of `OSSchwingerSystem4D.toOS1975`.) -/
theorem os1975_wickSquare_witness {m : ℝ} (hm : 0 < m) :
    let E := wickSquareSystem1975 hm
    let C := os1975_tube_continuation_of_axioms E
    let F := C.reconstructField
    ¬ IntegrableOn (fun z : Momentum => 2 * (heatKernelProp4D m z) ^ 2) (Metric.ball 0 1) volume ∧
    wightmanDist F ![false, false] ![0, 0] ≠ 0 ∧
    (∀ (f g : PosTestFn4D),
      E.S 2 ⟨prodSchwartz ![thetaTestFn f.1, g.1], twoPt_theta_mem_zeroAtCoincidences f g⟩ =
        ∫ p : Momentum × Momentum,
          thetaTestFn f.1 p.1 * g.1 p.2 *
            tubeLaplace 1 (wightmanDiffDist F ![false, false] ![0, 0]) (euclidWickDiff1 p.1 p.2)) ∧
    (∀ (n : ℕ) (f : Fin (n + 1) → TestFn4D) (hf : IsTimeSeparated f),
      E.S (n + 1) ⟨prodSchwartz f, prodSchwartz_mem_zeroAtCoincidences_of_timeSeparated hf⟩ =
        ∫ x : Fin (n + 1) → Momentum,
          (∏ k : Fin (n + 1), f k (x k)) *
            tubeLaplace n (wightmanDiffDist F (fun _ => false) (fun _ => 0)) (euclidWickDiff n x)) ∧
    PureStarOpSpacelikeComm F.toPureWightmanField4D ∧
    (∀ {𝒪 : Set Momentum}, IsOpen 𝒪 → 𝒪.Nonempty →
      Dense (Submodule.span ℂ (localPureStarFieldMonomials F.toPureWightmanField4D 𝒪) :
        Set (ReconstructedHilbert C.toWightmanDistSystem))) ∧
    (∃ Θ : ReconstructedHilbert C.toWightmanDistSystem ≃ₗᵢ⋆[ℂ]
        ReconstructedHilbert C.toWightmanDistSystem,
      (∀ ψ χ, ⟪Θ ψ, Θ χ⟫_ℂ = ⟪χ, ψ⟫_ℂ) ∧
      Θ F.Ω = F.Ω ∧
      (∀ (g : PoincareCover) (ψ : ReconstructedHilbert C.toWightmanDistSystem),
        Θ (F.U g ψ) = F.U ⟨g.rot, -g.trans⟩ (Θ ψ)) ∧
      (∀ ψ : ReconstructedHilbert C.toWightmanDistSystem, Θ (Θ ψ) = ψ)) ∧
    (SatisfiesSpacelikeCluster C.toWightmanDistSystem ↔ HasUniqueVacuum F) := by
  intro E C F
  obtain ⟨_, hall, htwo, ⟨_, hcomm⟩, hrs, hcpt, hcl⟩ := os1975_unconditional_reconstruction E
  have hne : wightmanDist F ![false, false] ![0, 0] ≠ 0 := by
    intro h0
    have hdiff0 : wightmanDiffDist F ![false, false] ![0, 0] = 0 := by
      ext G; unfold wightmanDiffDist; rw [h0]; rfl
    have htl0 : ∀ z, tubeLaplace 1 (wightmanDiffDist F ![false, false] ![0, 0]) z = 0 := fun z => by
      rw [hdiff0]; unfold tubeLaplace temperedLaplace; split_ifs <;> simp
    have hS0 := htwo (wickSquarePosBump hm) (wickSquarePosBump hm)
    have hzero_int : (∫ p : Momentum × Momentum,
        thetaTestFn (wickSquarePosBump hm).1 p.1 * (wickSquarePosBump hm).1 p.2 *
          tubeLaplace 1 (wightmanDiffDist F ![false, false] ![0, 0]) (euclidWickDiff1 p.1 p.2)) = 0 := by
      simp_rw [htl0, mul_zero, integral_zero]
    rw [hzero_int] at hS0
    exact wickSquarePosBump_two_pt_ne_zero hm hS0
  exact ⟨not_integrableOn_wickSquare_twoPt hm, hne, htwo, hall, hcomm, hrs, hcpt, hcl⟩

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
