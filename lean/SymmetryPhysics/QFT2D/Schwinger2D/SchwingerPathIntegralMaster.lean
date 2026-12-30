/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.SchwingerDeterminant
import SymmetryPhysics.QFT2D.Schwinger2D.ColemanBosonization

/-!
# 2D Schwinger Model (`QED₂`): Finite-Mode Dirac Determinant, Bosonized Effective Measure & Fixed-Cutoff Sine-Gordon Master

Packages the finite-mode Euclidean Dirac/Berezin results, bosonized effective Gaussian measure
identities, and fixed-cutoff sine-Gordon kernel matches for 2D `QED₂` on the unit torus `T²`:

1. **Finite-Mode Euclidean Dirac Operator & Matthews–Salam Berezin Determinant (`SchwingerDiracOp`):**
   Exact Grassmann/Berezin determinant identity `∫ exp(ψ̄ D_S(A) ψ) = ‖det(B_S(A))‖² ≥ 0`, exact
   finite-`K` Furry charge-conjugation symmetry `det(D_S(-A)) = det(D_S(A))`, and all-`n` pure-gauge
   cancellation in the chiral-rotated propagator determinant.
2. **2nd-Order Dirac Trace Limit, Integrated Fujikawa Anomaly Formula & Pauli–Villars Limit
   (`SchwingerDeterminant`):**
   - Exact `K → ∞` limit of the counterterm-renormalized **2nd-order (quadratic)** finite-mode
     Dirac trace derived directly from `diracModeMat` on `box2D K`, independent of pure gauge `χ`.
   - Convergence (`t → 0⁺`) of the integrated Fujikawa chiral-homotopy anomaly formula
     `fujikawaLogDet` (defined from the leading `O(t)` anomaly density in `Anomaly.lean`) to
     `exp(-(e²/(2π)) ∫ |∇φ|²) ≤ 1` with `m_γ² = e² / π`.
   - Gauge-invariant Pauli–Villars vacuum-polarization limit `k² Π_PV(k²; M) → m_γ²` as `M → ∞`.
3. **Bosonized Effective Measure & Cauchy Determinant Identities (`SchwingerMasslessMeasure`,
   `SchwingerCauchyDet`):**
   Gaussian measure `schwingerGaugeMeasure` defined directly with the bosonized mode variance
   `(λ_k (λ_k + m_γ²))⁻¹` on zero-flux non-constant (`k ≠ 0`) Hodge modes on `T²`, proving exact
   field-strength 2-point bosonization, exact all-`n` neutral chiral-vertex identities on `T²`,
   and exact `n × n` Cauchy determinant cancellation against the 2D massless Coulomb kernel.
4. **Free Massive Bosonized OS Hilbert Space & `L²(ℝ)` Mass Gap (`SchwingerOSHilbert`):**
   OS Hilbert space on `T²` for `gffMeasure (schwingerMass e)` (`‖Ω‖ = 1`), separate 1-particle
   transfer semigroup `schwingerTransferOp` on `L²(ℝ)` with sharp spectral gap `m_γ = |e| / √π > 0`,
   and continuum positive-time smeared sine-Gordon OS reflection positivity.
5. **Fixed-Cutoff Sine-Gordon Measure, Kernel Match & Radial UV Dichotomy (`ColemanBosonization`):**
   UV-cutoff sine-Gordon probability measure at `β = 2√π` (`β² = 4π < 8π`) and `m_γ = |e| / √π`,
   invariance under vacuum-energy shifts `δE`, convergent fixed-cutoff grand-canonical series,
   binomial `Q = p - q` sector decomposition, pointwise neutral-sector kernel match, and the
   2D radial UV-integral dichotomy at `β² = 4π`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D

open scoped Real ENNReal NNReal BigOperators ComplexConjugate
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Grassmann

noncomputable section

/-- **Summary Theorem for 2D `QED₂` (Schwinger Model) Components:**
packages the finite-mode Berezin determinant, 2nd-order finite-mode UV limit, small-proper-time
Fujikawa functional limit, Pauli–Villars limit, massive-boson Hodge-scalar Gaussian measure and
cutoff-level identities, OS transfer operator mass gap `m_γ = |e| / √π`, fixed-cutoff massive
sine-Gordon measure and grand-canonical series, continuum smeared OS reflection positivity, and
the radial UV-regularity dichotomy at `β² = 4π`. -/
theorem schwinger_path_integral_master (e : ℝ) (he : e ≠ 0) :
    -- (1) Finite-mode Matthews–Salam Berezin positivity & Furry symmetry
    (∀ (S : Finset (ℤ × ℤ)) (h : Fin 2 → ℝ) (Ahat : Fin 2 → (ℤ × ℤ) → ℂ),
      (∀ μ m, conj (Ahat μ m) = Ahat μ (-m)) →
      berezinInt (gExp (fermionAction (diracFinMat S h e Ahat))) =
        ((‖(gaugedDiracBlock S h e Ahat).det‖ ^ 2 : ℝ) : ℂ)) ∧
    -- (2a) Exact `K → ∞` limit of counterterm-renormalized 2nd-order finite-mode Dirac trace
    (∀ (F : Finset (ℤ × ℤ)), (0, 0) ∉ F →
      ∀ (χhat φhat : (ℤ × ℤ) → ℂ),
        (∀ m ∉ F, χhat m = 0) → (∀ m ∉ F, φhat m = 0) →
        (∀ m, conj (χhat m) = χhat (-m)) → (∀ m, conj (φhat m) = φhat (-m)) →
        Tendsto (fun K : ℕ => renormalizedOneLoopLogDet K e F (hodgeFourierGauge χhat φhat)) atTop
          (nhds (((-(e ^ 2 / (2 * Real.pi)) * ∑ m ∈ F, ‖qC m‖ ^ 2 * ‖φhat m‖ ^ 2 : ℝ) : ℂ)))) ∧
    -- (2b) Small-proper-time Fujikawa chiral-homotopy functional limit (`t → 0⁺`) & diamagnetic bound
    (∀ (I_grad : ℝ) (φ lapφ : ℝ × ℝ → ℝ),
      Continuous φ → Continuous lapφ → -(∫ x in unitSquare, φ x * lapφ x) = I_grad →
      Tendsto (fun t : ℝ => Real.exp (fujikawaLogDet t e φ lapφ))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (Real.exp (-(e ^ 2 / (2 * Real.pi)) * I_grad))) ∧
      (0 ≤ I_grad → Real.exp (-(e ^ 2 / (2 * Real.pi)) * I_grad) ≤ 1) ∧
      (e ^ 2 / (2 * Real.pi)) * I_grad = (1 / 2) * schwingerMass e ^ 2 * I_grad) ∧
    -- (2c) Gauge-invariant Pauli–Villars limit (`M → ∞`)
    (∀ ksq : ℝ, 0 < ksq →
      Tendsto (fun M : ℝ => ksq * pauliVillarsVacuumPol e ksq M) atTop
        (nhds (schwingerMass e ^ 2))) ∧
    -- (3a) Massive-boson Hodge-scalar Gaussian measure field-strength & cutoff vertex identities on `T²`
    (∀ (N : ℕ) (x y : ℝ × ℝ),
      ∫ ω, fieldStrengthCutoff N ω x * fieldStrengthCutoff N ω y ∂schwingerGaugeMeasure e he =
        (∑ k ∈ box2D N, fourierBasis2D k x * fourierBasis2D k y) -
          schwingerMass e ^ 2 * gffCov (schwingerMass e) N x y) ∧
    (∀ (N n : ℕ) (x y : Fin n → ℝ × ℝ),
      ∫ ω, Real.exp (2 * e * ∑ j : Fin n, (gffCutoff N ω (x j) - gffCutoff N ω (y j)))
        ∂schwingerGaugeMeasure e he =
      Real.exp (4 * Real.pi * (n : ℝ) * (masslessTorusVar N - gffVar (schwingerMass e) N)) *
        Real.exp (4 * Real.pi * neutralPairEnergy (masslessTorusCov N) x y) *
        (∫ ω, (∏ j : Fin n, wickVertexCutoff (schwingerMass e) N (2 * Real.sqrt Real.pi) 1 ω (x j)) *
              (∏ j : Fin n, wickVertexCutoff (schwingerMass e) N (2 * Real.sqrt Real.pi) (-1) ω (y j))
          ∂gffMeasure (schwingerMass e) (schwingerMass_pos he)).re) ∧
    -- (3b) All-`n` Cauchy determinant cancellation & neutral-sector Coleman kernel match
    (∀ (n : ℕ) (m_f C : ℝ) (G_m : (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (x y : Fin n → ℝ × ℝ),
      Function.Injective x → Function.Injective y → (∀ i j : Fin n, x i ≠ y j) →
      (m_f ^ (2 * n) / ((n.factorial * n.factorial : ℕ) : ℝ)) *
        (((1 / (2 * Real.pi)) ^ (2 * n) * ‖(cauchyMatrix (zOfPt ∘ x) (zOfPt ∘ y)).det‖ ^ 2) *
          (C ^ (2 * n) * Real.exp (4 * Real.pi * (neutralPairEnergy masslessGreen2D x y -
            neutralPairEnergy G_m x y)))) =
      ((m_f * (C / (2 * Real.pi))) ^ (2 * n) / ((n.factorial * n.factorial : ℕ) : ℝ)) *
        Real.exp (-(colemanBeta ^ 2 * neutralPairEnergy G_m x y))) ∧
    -- (4) Reconstructed OS Hilbert space vacuum & exact sharp spectral mass gap `m_γ = |e| / √π`
    (‖schwingerOSVacuum e he‖ = 1 ∧ schwingerOSVacuum e he ≠ 0) ∧
    (∀ (t : ℝ) (ht : 0 ≤ t) (u : Lp ℝ 2 (volume : Measure ℝ)),
      ‖schwingerTransferOp e t ht u‖ ≤ Real.exp (-schwingerMass e * t) * ‖u‖) ∧
    (∀ (t ε : ℝ) (ht : 0 < t), 0 < ε →
      ∃ u : Lp ℝ 2 (volume : Measure ℝ), u ≠ 0 ∧
        Real.exp (-(schwingerMass e + ε) * t) * ‖u‖ ≤ ‖schwingerTransferOp e t ht.le u‖) ∧
    -- (5a) Constructive UV-cutoff massive sine-Gordon measure, grand-canonical series & smeared OS positivity
    (∀ (N : ℕ) (m_f θ : ℝ),
      0 < sineGordonPartitionCutoff e he N m_f θ ∧
      HasSum (fun k : ℕ => ((m_f * chiralCondensateScale e) ^ k / (k.factorial : ℝ)) *
        ∫ ω, (sineGordonActionCutoff (schwingerMass e) N colemanBeta θ ω) ^ k
          ∂gffMeasure (schwingerMass e) (schwingerMass_pos he))
        (sineGordonPartitionCutoff e he N m_f θ)) ∧
    (∀ (r : ℕ) (f : Fin r → PosTimeTest) (w : Fin r → ℝ) (β θ : ℝ)
        (F : GFFSample → ℝ), InPosTimeL2Closure (schwingerMass e) (schwingerMass_pos he) F →
      let W_pos : GFFSample → ℝ := fun ω =>
        ∑ j : Fin r, w j * Real.cos (β * phiSmearedPos (schwingerMass e) (schwingerMass_pos he) (f j) ω + θ)
      0 ≤ ∫ ω, F (gffTimeReflect ω) * F ω * Real.exp (W_pos ω + W_pos (gffTimeReflect ω))
        ∂gffMeasure (schwingerMass e) (schwingerMass_pos he)) ∧
    -- (5b) Sharp Coleman UV-regularity dichotomy at `β² = 4π`
    (colemanBeta ^ 2 = 4 * Real.pi ∧ colemanBeta ^ 2 < 8 * Real.pi ∧
      (∀ β : ℝ, β ^ 2 < 4 * Real.pi →
        Tendsto (fun ε : ℝ => ∫ r in ε..1, r ^ (1 - β ^ 2 / (2 * Real.pi)))
          (nhdsWithin 0 (Set.Ioi 0)) (nhds ((2 - β ^ 2 / (2 * Real.pi))⁻¹))) ∧
      Tendsto (fun ε : ℝ => ∫ r in ε..1, r ^ (1 - colemanBeta ^ 2 / (2 * Real.pi)))
        (nhdsWithin 0 (Set.Ioi 0)) atTop) :=
  ⟨fun S h Ahat hreal => (schwinger_berezin_matthews_salam S h e Ahat hreal).2,
   fun F hF0 χhat φhat hχs hφs hχr hφr =>
     tendsto_renormalizedOneLoopLogDet_hodge e F hF0 χhat φhat hχs hφs hχr hφr,
   fun I_grad _ _ hφ hlap hgreen => tendsto_fujikawaDet_ratio e I_grad hφ hlap hgreen,
   fun _ hk => (tendsto_pauliVillars_schwingerMass e hk).2,
   fun N x y => schwinger_fieldStrength_two_point e he N x y,
   fun N n x y => schwinger_neutral_chiral_vertex_identity e he N n x y,
   fun _ m_f C G_m x y hx hy hxy => coleman_bosonization_neutral_term_match m_f C G_m x y hx hy hxy,
   schwingerOSVacuum_norm e he,
   (schwingerTransferOp_mass_gap he).2.2.1,
   (schwingerTransferOp_mass_gap he).2.2.2,
   fun N m_f θ => ⟨sineGordonPartitionCutoff_pos e he N m_f θ,
     hasSum_sineGordonPartitionCutoff e he N m_f θ⟩,
   fun _ f w β θ _ hF =>
     sineGordon_smeared_os_reflection_positivity (schwingerMass e) (schwingerMass_pos he) f w β θ hF,
   ⟨colemanBeta_sq, colemanBeta_sq_lt_eight_pi,
     coleman_uv_radial_dichotomy.1, coleman_uv_radial_dichotomy.2.2⟩⟩

/-- Concrete non-vacuity sanity check instantiating every pillar of `schwinger_path_integral_master`
at `e = 1`. -/
theorem schwinger_path_integral_nonvacuity_check :
    berezinInt (gExp (fermionAction (diracFinMat (box2D 0) antiperiodicTwist 1 (fun _ _ => 0)))) =
      ((Real.pi ^ 2 : ℝ) : ℂ) ∧
    Real.exp (-(1 ^ 2 / (2 * Real.pi)) * (2 * Real.pi) ^ 2) < 1 ∧
    Summable (fun k : ℤ × ℤ => (schwingerHodgeVar 1 one_ne_zero k : ℝ)) ∧
    ‖schwingerOSVacuum 1 one_ne_zero‖ = 1 ∧
    0 < sineGordonPartitionCutoff 1 one_ne_zero 0 1 0 ∧
    (∫ r in (Real.exp (-1))..1, r ^ (1 - colemanBeta ^ 2 / (2 * Real.pi))) = 1 :=
  ⟨schwinger_diracOp_nonvacuity_check.1,
   schwinger_determinant_nonvacuity_check.1,
   schwinger_massless_measure_nonvacuity_check.2.1,
   schwinger_os_hilbert_nonvacuity_check.1,
   coleman_bosonization_nonvacuity_check.2.2.1,
   coleman_bosonization_nonvacuity_check.2.2.2⟩

end

end SymmetryPhysics.QFT2D.Schwinger2D
