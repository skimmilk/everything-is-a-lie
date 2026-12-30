/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization.QED2FluxTwoInfiniteVolume
import SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization.TwistAveragedTorusBosonization

/-!
# Exponential Cluster Factorization in `QED₂` & Fixed-Flux Clustering Violation

Completes the exact infinite-volume two-point analysis of the massless 2D Schwinger model (`QED₂`)
on rectangular tori `T²(s L₁, s L₂)` (`m_f = 0` first, then `s → ∞` at fixed separation `x ≠ y`,
and ONLY THEN large separation `|x - y| → ∞`):

1. **Exact `Q = 0` Opposite-Chirality Correlator (`tendsto_integral_exp_oscFieldTrunc_twoPt_opp`,
   `qed2ChiralTwoPtOpp`, `qed2ChiralTwoPtOpp_eq_cond_sq_mul_exp`,
   `tendsto_qed2ChiralTwoPtOpp_atTop`):** derives the finite-volume `Q = 0` two-point correlator
   directly from the `n = 1` twist-averaged physical Szegő kernel (`twistAveraged_torus_bosonization_phys`)
   times the oscillating-mode Gaussian expectation `𝔼[e^{2e(φ(x) - φ(y))}]`, proves the exact
   finite-volume Sachs–Wipf identity `⟨(ψ̄_L ψ_R)(x)(ψ̄_R ψ_L)(y)⟩_{L₁, L₂} = (chiralCondDensity)² e^{+4π G_{m_γ}^{T²}(x - y)}`,
   and proves its `s → ∞` limit `c² e^{+2 K₀(m_γ |x - y|)}` (`c = m_γ e^γ / (4π)`).
2. **`Q = -2` (by Charge Conjugation) & Full Scalar Two-Point Infinite-Volume Limits
   (`qed2ChiralTwoPtMinus`, `qed2ScalarTwoPt`, `tendsto_qed2ChiralTwoPtMinus_atTop`,
   `tendsto_qed2ScalarTwoPt_atTop`):** defines the `Q = -2` correlator from the derived `Q = +2`
   correlator by charge conjugation (complex conjugation), combines the derived `Q = +2` and
   `Q = 0` correlators with the charge-conjugated `Q = -2` term into `qed2ScalarTwoPt`, and proves
   their `s → ∞` limits with `4π Δ_{m_γ}(d) = 2 K₀(m_γ |d|)` (`four_pi_yukawaGreen2D_eq_two_besselK0`).
3. **Exponential Large-Distance Cluster Factorization with Explicit `O(e^{-m_γ r} / √r)` Bounds
   (`cluster_bound_sameChirality`, `cluster_bound_oppChirality`, `cluster_bound_scalar`,
   `tendsto_infVolChiralTwoPtPlus_largeDist`, `tendsto_infVolChiralTwoPtOpp_largeDist`,
   `tendsto_infVolScalarTwoPt_largeDist`):** proves that as `r = |x - y| → ∞`, every infinite-volume
   two-point correlator clusters exponentially to the exact product of single-point `θ`-vacuum
   condensates (`(e^{±iθ} c)²`, `c²`, and `(2 c cos θ)²`).
4. **Fixed-`Q = 0` Clustering Failure vs. Flux-Sum Restoration
   (`fixed_Q0_violates_cluster_decomposition`, `theta_vacuum_restores_cluster_decomposition`):**
   proves formally that in the fixed `Q = 0` sector both single-point chiral condensates vanish
   identically while the opposite-chirality two-point function tends to `c² > 0` at large distance,
   violating cluster decomposition; summing over topological flux sectors (`∑_Q e^{i Q θ}`)
   restores exact exponential clustering.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization

open scoped Real BigOperators ComplexConjugate
open Filter MeasureTheory
open SymmetryPhysics.QFT2D.Phi42D SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral
open SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate

noncomputable section

/-! ### 1. Derived Finite-Volume `Q = 0` Opposite-Chirality & Scalar Correlators -/

/-- Derived finite-volume `Q = 0` opposite-chirality two-point correlator
`⟨(ψ̄_L ψ_R)(x) (ψ̄_R ψ_L)(y)⟩_{L₁, L₂}` on `T²(L₁, L₂)`:
normalized flat-connection integral of `detFlat · |S_α^{phys}(x - y)|²` times the continuum
oscillating-mode expectation `𝔼[e^{2e(φ(x) - φ(y))}]`. -/
def qed2ChiralTwoPtOpp (L₁ L₂ e : ℝ) (x y : ℝ × ℝ) : ℝ :=
  (flatPartitionRect L₁ L₂)⁻¹ *
    (∫ α in unitSquare, detFlat L₁ L₂ (0, 0) α *
      ‖twistedSzegoPhys L₁ L₂ α (torusComplexCoord L₁ (x - y))‖ ^ 2) *
    Real.exp (4 * e ^ 2 * (oscPointVar L₁ L₂ e - oscGreen L₁ L₂ e (x - y)))

/-- Finite-volume `Q = -2` same-chirality two-point correlator defined by charge conjugation
(complex conjugation) from the derived `Q = +2` correlator:
`⟨(ψ̄_R ψ_L)(x) (ψ̄_R ψ_L)(y)⟩_{L₁, L₂, θ} := conj ⟨(ψ̄_L ψ_R)(x) (ψ̄_L ψ_R)(y)⟩_{L₁, L₂, θ}`. -/
def qed2ChiralTwoPtMinus (L₁ L₂ e θ : ℝ) (φ₀ φ₁ : ℝ × ℝ → ℝ × ℝ → ℂ) (x y : ℝ × ℝ) : ℂ :=
  conj (qed2ChiralTwoPtPlus L₁ L₂ e θ φ₀ φ₁ x y)

/-- Finite-volume full scalar two-point correlator combining the derived `Q = +2` and `Q = 0`
correlators with the charge-conjugated `Q = -2` term (`qed2ChiralTwoPtMinus`):
`⟨ψ̄ ψ(x) ψ̄ ψ(y)⟩_{L₁, L₂, θ} = ⟨(ψ̄_L ψ_R + ψ̄_R ψ_L)(x) (ψ̄_L ψ_R + ψ̄_R ψ_L)(y)⟩_{L₁, L₂, θ}`. -/
def qed2ScalarTwoPt (L₁ L₂ e θ : ℝ) (φ₀ φ₁ : ℝ × ℝ → ℝ × ℝ → ℂ) (x y : ℝ × ℝ) : ℝ :=
  (qed2ChiralTwoPtPlus L₁ L₂ e θ φ₀ φ₁ x y + qed2ChiralTwoPtMinus L₁ L₂ e θ φ₀ φ₁ x y).re +
    2 * qed2ChiralTwoPtOpp L₁ L₂ e x y

/-- **Exact Finite-Volume Sachs–Wipf Identity for the `Q = 0` Opposite-Chirality Two-Point Correlator:**
for EVERY `L₁, L₂ > 0`, `e ≠ 0`, and `x - y ∉ L₁ ℤ × L₂ ℤ`,
`qed2ChiralTwoPtOpp L₁ L₂ e x y = (chiralCondDensity L₁ L₂ e)² · exp(+4π G_{m_γ}^{T²}(x - y))`. -/
theorem qed2ChiralTwoPtOpp_eq_cond_sq_mul_exp {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) {x y : ℝ × ℝ} (hxy : NotInTorusLattice L₁ L₂ (x - y)) :
    qed2ChiralTwoPtOpp L₁ L₂ e x y =
      chiralCondDensity L₁ L₂ e ^ 2 *
        Real.exp (4 * Real.pi * torusMassiveGreen L₁ L₂ (schwingerMass e) (x - y)) := by
  have hbos := twistAveraged_torus_bosonization_phys hL₁ hL₂ ![x] ![y]
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    (fun i j => by simpa [Fin.eq_zero i, Fin.eq_zero j] using hxy)
  have h1_det : ∀ α : ℝ × ℝ,
      ‖(Matrix.of fun i j : Fin 1 =>
          twistedSzegoPhys L₁ L₂ α (torusComplexCoord L₁ (![x] i) - torusComplexCoord L₁ (![y] j))).det‖ ^ 2 =
      ‖twistedSzegoPhys L₁ L₂ α (torusComplexCoord L₁ (x - y))‖ ^ 2 := fun α => by
    simp [torusComplexCoord_sub]
  have h1_gas : torusCoulombGasWeight L₁ L₂ ![x] ![y] =
      Real.exp (4 * Real.pi * torusMasslessGreen L₁ L₂ (x - y)) := by
    unfold torusCoulombGasWeight torusNeutralCoulombEnergy
    have hlt : ∀ i : Fin 1, Finset.univ.filter (fun j : Fin 1 => i < j) = ∅ := fun i => by
      ext j; simp [Subsingleton.elim i j]
    simp only [Fin.sum_univ_one, Matrix.cons_val_zero, hlt, Finset.sum_empty, zero_sub]
    congr 1; ring
  simp_rw [h1_det, h1_gas] at hbos
  unfold qed2ChiralTwoPtOpp
  rw [hbos, mul_sub, Real.exp_sub, four_mul_sq_mul_oscGreen_decomp hL₁ hL₂ he hxy]
  rw [Real.exp_add, Real.exp_sub]
  rw [chiralCondDensity_eq_sachs_wipf hL₁ hL₂ e]
  have hK : Real.exp (4 * e ^ 2 * oscPointVar L₁ L₂ e) =
      (Real.exp (2 * e ^ 2 * oscPointVar L₁ L₂ e)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hact : (Real.exp (4 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂))))⁻¹ =
      (Real.exp (-2 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂)))) ^ 2 := by
    rw [← Real.exp_neg, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hG0 : Real.exp (4 * Real.pi * torusMasslessGreen L₁ L₂ (x - y)) ≠ 0 := Real.exp_ne_zero _
  have hGm : Real.exp (4 * Real.pi * torusMassiveGreen L₁ L₂ (schwingerMass e) (x - y)) ≠ 0 := Real.exp_ne_zero _
  have hA : Real.exp (4 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂))) ≠ 0 := Real.exp_ne_zero _
  have h21 : (2 * Nat.succ 0 : ℕ) = 2 := rfl
  rw [h21]
  calc (dedekindEtaRect (L₂ / L₁) ^ 2 / L₁) ^ 2 *
        Real.exp (4 * Real.pi * torusMasslessGreen L₁ L₂ (x - y)) *
        (Real.exp (4 * e ^ 2 * oscPointVar L₁ L₂ e) /
          (Real.exp (4 * Real.pi * torusMasslessGreen L₁ L₂ (x - y)) /
            Real.exp (4 * Real.pi * torusMassiveGreen L₁ L₂ (schwingerMass e) (x - y)) *
            Real.exp (4 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂)))))
      = (Real.exp (4 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂))))⁻¹ *
        (dedekindEtaRect (L₂ / L₁) ^ 2 / L₁) ^ 2 *
        Real.exp (4 * e ^ 2 * oscPointVar L₁ L₂ e) *
        Real.exp (4 * Real.pi * torusMassiveGreen L₁ L₂ (schwingerMass e) (x - y)) := by
          field_simp [hG0, hGm, hA]
    _ = _ := by rw [hact, hK]; ring

/-! ### 2. Exact Infinite-Volume Correlators (Proved as `s → ∞` Limits First) & `2 K₀(m_γ r)` Identity -/

/-- Standard integral representation of the modified Bessel function `K₀(x) = ∫₀^∞ e^{-x cosh u} du`. -/
def besselK0 (x : ℝ) : ℝ :=
  ∫ u in Set.Ioi (0 : ℝ), Real.exp (-x * Real.cosh u)

/-- Exact identification `4π Δ_{m}(d) = 2 K₀(m |d|)` for every `m > 0` and `d ≠ 0`. -/
theorem four_pi_yukawaGreen2D_eq_two_besselK0 {m : ℝ} (hm : 0 < m) {d : ℝ × ℝ}
    (hd : d ≠ (0, 0)) :
    4 * Real.pi * yukawaGreen2D m d = 2 * besselK0 (m * euclidDist2D d) := by
  rw [yukawaGreen2D_eq_cosh_integral hm hd, besselK0]
  set a : ℝ := m * euclidDist2D d
  have ha : 0 < a := mul_pos hm (euclidDist2D_pos hd)
  have hint_pos : Integrable (fun u : ℝ => Real.exp (-a * Real.cosh u)) volume := by
    refine ((integrable_exp_neg_mul_sq (show 0 < a / 2 by positivity)).const_mul (Real.exp (-a))).mono'
      (by fun_prop) (Eventually.of_forall fun u => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [one_add_half_sq_le_cosh u])
  have hsplit : ∫ u : ℝ, Real.exp (-a * Real.cosh u) =
      (∫ u in Set.Iic (0 : ℝ), Real.exp (-a * Real.cosh u)) +
        (∫ u in Set.Ioi (0 : ℝ), Real.exp (-a * Real.cosh u)) := by
    rw [← setIntegral_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hint_pos.integrableOn hint_pos.integrableOn,
      Set.Iic_union_Ioi, setIntegral_univ]
  have heven : ∫ u in Set.Iic (0 : ℝ), Real.exp (-a * Real.cosh u) =
      ∫ u in Set.Ioi (0 : ℝ), Real.exp (-a * Real.cosh u) := by
    rw [integral_Iic_eq_integral_Iio, ← integral_indicator measurableSet_Iio,
      ← integral_indicator measurableSet_Ioi, ← integral_neg_eq_self]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    dsimp only
    by_cases hu : 0 < u
    · rw [Set.indicator_of_mem (show -u ∈ Set.Iio (0 : ℝ) by simpa using hu),
        Set.indicator_of_mem (show u ∈ Set.Ioi (0 : ℝ) from hu), Real.cosh_neg]
    · rw [Set.indicator_of_notMem (show -u ∉ Set.Iio (0 : ℝ) by simpa using hu),
        Set.indicator_of_notMem (show u ∉ Set.Ioi (0 : ℝ) from hu)]
  have heq : ∫ u : ℝ, Real.exp (-a * Real.cosh u) =
      2 * ∫ u in Set.Ioi (0 : ℝ), Real.exp (-a * Real.cosh u) := by
    rw [hsplit, heven, two_mul]
  rw [show 4 * Real.pi * (1 / (4 * Real.pi) * ∫ u : ℝ, Real.exp (-a * Real.cosh u)) =
    ∫ u : ℝ, Real.exp (-a * Real.cosh u) by field_simp [Real.pi_ne_zero], heq]

/-- Infinite-volume `Q = +2` same-chirality two-point function
`G_{++}^∞(e, θ, d) = (e^{iθ} m_γ e^γ / (4π))² · e^{-4π Δ_{m_γ}(d)} = (e^{iθ} c)² · e^{-2 K₀(m_γ |d|)}`. -/
def infVolChiralTwoPtPlus (e θ : ℝ) (d : ℝ × ℝ) : ℂ :=
  (Complex.exp (Complex.I * (θ : ℂ)) * (infiniteVolumeChiralCondensate e : ℂ)) ^ 2 *
    ((Real.exp (-4 * Real.pi * yukawaGreen2D (schwingerMass e) d) : ℝ) : ℂ)

/-- Infinite-volume `Q = -2` same-chirality two-point function
`G_{--}^∞(e, θ, d) = (e^{-iθ} c)² · e^{-4π Δ_{m_γ}(d)} = (e^{-iθ} c)² · e^{-2 K₀(m_γ |d|)}`. -/
def infVolChiralTwoPtMinus (e θ : ℝ) (d : ℝ × ℝ) : ℂ :=
  (Complex.exp (-Complex.I * (θ : ℂ)) * (infiniteVolumeChiralCondensate e : ℂ)) ^ 2 *
    ((Real.exp (-4 * Real.pi * yukawaGreen2D (schwingerMass e) d) : ℝ) : ℂ)

/-- Infinite-volume `Q = 0` opposite-chirality two-point function
`G_{+-}^∞(e, d) = c² · e^{+4π Δ_{m_γ}(d)} = c² · e^{+2 K₀(m_γ |d|)}`. -/
def infVolChiralTwoPtOpp (e : ℝ) (d : ℝ × ℝ) : ℝ :=
  infiniteVolumeChiralCondensate e ^ 2 *
    Real.exp (4 * Real.pi * yukawaGreen2D (schwingerMass e) d)

/-- Infinite-volume full scalar two-point function
`G_{scalar}^∞(e, θ, d) = c² · (2 cos(2θ) e^{-2 K₀(m_γ |d|)} + 2 e^{+2 K₀(m_γ |d|)})`. -/
def infVolScalarTwoPt (e θ : ℝ) (d : ℝ × ℝ) : ℝ :=
  infiniteVolumeChiralCondensate e ^ 2 *
    (2 * Real.cos (2 * θ) * Real.exp (-4 * Real.pi * yukawaGreen2D (schwingerMass e) d) +
      2 * Real.exp (4 * Real.pi * yukawaGreen2D (schwingerMass e) d))

/-- **Exact Infinite-Volume Limit of the `Q = 0` Opposite-Chirality Correlator (`s → ∞` at fixed `x ≠ y`):**
proves `infVolChiralTwoPtOpp e (x - y)` directly as the limit of `qed2ChiralTwoPtOpp (s L₁) (s L₂) e x y`. -/
theorem tendsto_qed2ChiralTwoPtOpp_atTop {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) {x y : ℝ × ℝ} (hxy : x ≠ y) :
    Tendsto (fun s : ℝ => qed2ChiralTwoPtOpp (s * L₁) (s * L₂) e x y)
      atTop (nhds (infVolChiralTwoPtOpp e (x - y))) := by
  have hd : x - y ≠ (0, 0) := sub_ne_zero.mpr hxy
  have hm : 0 < schwingerMass e := schwingerMass_pos he
  have hcond := (tendsto_chiralCondDensity_atTop hL₁ hL₂ he).pow 2
  have hgreen := tendsto_torusMassiveGreen_atTop hL₁ hL₂ hm hd
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp (hgreen.const_mul (4 * Real.pi))
  have hprod := hcond.mul hexp
  have hev : ∀ᶠ s : ℝ in atTop,
      chiralCondDensity (s * L₁) (s * L₂) e ^ 2 *
        Real.exp (4 * Real.pi * torusMassiveGreen (s * L₁) (s * L₂) (schwingerMass e) (x - y)) =
      qed2ChiralTwoPtOpp (s * L₁) (s * L₂) e x y := by
    filter_upwards [eventually_gt_atTop (max 0 (2 * (|(x - y).1| + |(x - y).2|) / min L₁ L₂))] with s hs
    have hs0 : 0 < s := lt_of_le_of_lt (le_max_left _ _) hs
    have hmin : 0 < min L₁ L₂ := lt_min hL₁ hL₂
    have hlarge : 2 * (|(x - y).1| + |(x - y).2|) < s * min L₁ L₂ :=
      (div_lt_iff₀ hmin).mp (lt_of_le_of_lt (le_max_right _ _) hs)
    have hnot := notInTorusLattice_of_ne_zero_large hL₁ hL₂ hd hlarge
    exact (qed2ChiralTwoPtOpp_eq_cond_sq_mul_exp (mul_pos hs0 hL₁) (mul_pos hs0 hL₂) he hnot).symm
  exact hprod.congr' hev

/-- **Exact Infinite-Volume Limit of the `Q = -2` Same-Chirality Correlator (`s → ∞` at fixed `x ≠ y`):**
proves `infVolChiralTwoPtMinus e θ (x - y)` directly as the limit of `qed2ChiralTwoPtMinus`. -/
theorem tendsto_qed2ChiralTwoPtMinus_atTop {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) (θ : ℝ) {x y : ℝ × ℝ} (hxy : x ≠ y) :
    Tendsto (fun s : ℝ =>
        qed2ChiralTwoPtMinus (s * L₁) (s * L₂) e θ
          (landauQ2HolModeRect0 (s * L₁) (s * L₂)) (landauQ2HolModeRect1 (s * L₁) (s * L₂)) x y)
      atTop (nhds (infVolChiralTwoPtMinus e θ (x - y))) := by
  have hplus := tendsto_qed2ChiralTwoPtPlus_atTop hL₁ hL₂ he θ hxy
  have hconj := Complex.continuous_conj.continuousAt.tendsto.comp hplus
  have hlim_eq : conj ((Complex.exp (Complex.I * (θ : ℂ)) * (infiniteVolumeChiralCondensate e : ℂ)) ^ 2 *
      ((Real.exp (-4 * Real.pi * yukawaGreen2D (schwingerMass e) (x - y)) : ℝ) : ℂ)) =
      infVolChiralTwoPtMinus e θ (x - y) := by
    unfold infVolChiralTwoPtMinus
    simp only [map_mul, map_pow, ← Complex.exp_conj, Complex.conj_I, Complex.conj_ofReal, neg_mul]
  rwa [hlim_eq] at hconj

/-- **Exact Infinite-Volume Limit of the Full Scalar Two-Point Correlator (`s → ∞` at fixed `x ≠ y`):**
proves `infVolScalarTwoPt e θ (x - y)` directly as the limit of `qed2ScalarTwoPt`. -/
theorem tendsto_qed2ScalarTwoPt_atTop {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) (θ : ℝ) {x y : ℝ × ℝ} (hxy : x ≠ y) :
    Tendsto (fun s : ℝ =>
        qed2ScalarTwoPt (s * L₁) (s * L₂) e θ
          (landauQ2HolModeRect0 (s * L₁) (s * L₂)) (landauQ2HolModeRect1 (s * L₁) (s * L₂)) x y)
      atTop (nhds (infVolScalarTwoPt e θ (x - y))) := by
  have hp := tendsto_qed2ChiralTwoPtPlus_atTop hL₁ hL₂ he θ hxy
  have hm := tendsto_qed2ChiralTwoPtMinus_atTop hL₁ hL₂ he θ hxy
  have ho := tendsto_qed2ChiralTwoPtOpp_atTop hL₁ hL₂ he hxy
  have hsum := (Complex.continuous_re.continuousAt.tendsto.comp (hp.add hm)).add (ho.const_mul 2)
  have hlim_eq : ((Complex.exp (Complex.I * (θ : ℂ)) * (infiniteVolumeChiralCondensate e : ℂ)) ^ 2 *
        ((Real.exp (-4 * Real.pi * yukawaGreen2D (schwingerMass e) (x - y)) : ℝ) : ℂ) +
        infVolChiralTwoPtMinus e θ (x - y)).re + 2 * infVolChiralTwoPtOpp e (x - y) =
      infVolScalarTwoPt e θ (x - y) := by
    unfold infVolChiralTwoPtMinus infVolChiralTwoPtOpp infVolScalarTwoPt
    have hpair : ((Complex.exp (Complex.I * (θ : ℂ)) * (infiniteVolumeChiralCondensate e : ℂ)) ^ 2 +
        (Complex.exp (-Complex.I * (θ : ℂ)) * (infiniteVolumeChiralCondensate e : ℂ)) ^ 2) =
        ((infiniteVolumeChiralCondensate e ^ 2 * (2 * Real.cos (2 * θ)) : ℝ) : ℂ) := by
      have hexp1 : (Complex.exp (Complex.I * (θ : ℂ))) ^ 2 = Complex.exp (2 * (θ : ℂ) * Complex.I) := by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hexp2 : (Complex.exp (-Complex.I * (θ : ℂ))) ^ 2 = Complex.exp (-(2 * (θ : ℂ) * Complex.I)) := by
        rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
      have hcos : Complex.exp (2 * (θ : ℂ) * Complex.I) + Complex.exp (-(2 * (θ : ℂ) * Complex.I)) =
          ((2 * Real.cos (2 * θ) : ℝ) : ℂ) := by
        rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.cos]
        have h1 : ((2 * θ : ℝ) : ℂ) * Complex.I = 2 * (θ : ℂ) * Complex.I := by push_cast; ring
        have h2 : -((2 * θ : ℝ) : ℂ) * Complex.I = -(2 * (θ : ℂ) * Complex.I) := by push_cast; ring
        rw [h1, h2]; ring
      rw [mul_pow, mul_pow, ← add_mul, hexp1, hexp2, hcos]
      simp only [Complex.ofReal_mul, Complex.ofReal_pow]; ring
    rw [← add_mul, hpair, ← Complex.ofReal_mul, Complex.ofReal_re]; ring
  rwa [hlim_eq] at hsum

/-! ### 3. Explicit `O(e^{-m_γ r} / √r)` Exponential Cluster Factorization Bounds -/

/-- Quantitative upper bound `4π Δ_m(d) ≤ √(2π / m) · e^{-m |d|} / √|d|`. -/
theorem four_pi_yukawaGreen2D_le_exp_div_sqrt {m : ℝ} (hm : 0 < m) {d : ℝ × ℝ}
    (hd : d ≠ (0, 0)) :
    4 * Real.pi * yukawaGreen2D m d ≤
      Real.sqrt (2 * Real.pi / m) * (Real.exp (-m * euclidDist2D d) / Real.sqrt (euclidDist2D d)) := by
  have hr : 0 < euclidDist2D d := euclidDist2D_pos hd
  have hbd := yukawaGreen2D_le_exp_div_sqrt hm hd
  rw [← neg_mul] at hbd
  calc 4 * Real.pi * yukawaGreen2D m d
      ≤ 4 * Real.pi * (Real.exp (-m * euclidDist2D d) / Real.sqrt (8 * Real.pi * m * euclidDist2D d)) :=
        mul_le_mul_of_nonneg_left hbd (by positivity)
    _ = Real.sqrt (2 * Real.pi / m) * (Real.exp (-m * euclidDist2D d) / Real.sqrt (euclidDist2D d)) := by
        have hsqrt : 4 * Real.pi / Real.sqrt (8 * Real.pi * m * euclidDist2D d) =
            Real.sqrt (2 * Real.pi / m) / Real.sqrt (euclidDist2D d) := by
          have h1 : 8 * Real.pi * m * euclidDist2D d = (8 * Real.pi * m) * euclidDist2D d := by ring
          rw [h1, Real.sqrt_mul (by positivity), ← div_div]
          congr 1
          have hl : 0 < 4 * Real.pi / Real.sqrt (8 * Real.pi * m) := by positivity
          have hr' : 0 < Real.sqrt (2 * Real.pi / m) := by positivity
          rw [← Real.sqrt_sq hl.le, ← Real.sqrt_sq hr'.le]
          congr 1
          rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
          field_simp [hm.ne', Real.pi_ne_zero]; ring
        calc 4 * Real.pi * (Real.exp (-m * euclidDist2D d) / Real.sqrt (8 * Real.pi * m * euclidDist2D d))
            = (4 * Real.pi / Real.sqrt (8 * Real.pi * m * euclidDist2D d)) * Real.exp (-m * euclidDist2D d) := by ring
          _ = (Real.sqrt (2 * Real.pi / m) / Real.sqrt (euclidDist2D d)) * Real.exp (-m * euclidDist2D d) := by rw [hsqrt]
          _ = _ := by ring

private lemma abs_exp_neg_sub_one_le {u : ℝ} (hu : 0 ≤ u) : |Real.exp (-u) - 1| ≤ u := by
  have hle : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [abs_of_nonpos (by linarith)]
  have h1 : -u + 1 ≤ Real.exp (-u) := Real.add_one_le_exp (-u)
  linarith

private lemma abs_exp_sub_one_le_three_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    |Real.exp u - 1| ≤ 3 * u := by
  have hge : 1 ≤ Real.exp u := Real.one_le_exp hu0
  rw [abs_of_nonneg (by linarith)]
  have hneg : 1 - Real.exp (-u) ≤ u := by linarith [Real.add_one_le_exp (-u)]
  have hmul : Real.exp u - 1 ≤ u * Real.exp u := by
    have := mul_le_mul_of_nonneg_right hneg (Real.exp_pos u).le
    rw [sub_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at this
    linarith
  have he3 : Real.exp u ≤ 3 := (Real.exp_le_exp.mpr hu1).trans (by linarith [Real.exp_one_lt_d9])
  nlinarith

/-- **Quantitative Exponential Cluster Factorization for Same-Chirality `Q = +2` Correlator:**
for EVERY `e ≠ 0`, `θ ∈ ℝ`, and nonzero separation `d ≠ 0` (`r = |d| > 0`):
`‖G_{++}^∞(e, θ, d) - (e^{iθ} c)²‖ ≤ c² √(2π / m_γ) · (e^{-m_γ r} / √r)`. -/
theorem cluster_bound_sameChirality {e : ℝ} (he : e ≠ 0) (θ : ℝ) {d : ℝ × ℝ} (hd : d ≠ (0, 0)) :
    ‖infVolChiralTwoPtPlus e θ d -
        (Complex.exp (Complex.I * (θ : ℂ)) * (infiniteVolumeChiralCondensate e : ℂ)) ^ 2‖ ≤
      infiniteVolumeChiralCondensate e ^ 2 * Real.sqrt (2 * Real.pi / schwingerMass e) *
        (Real.exp (-schwingerMass e * euclidDist2D d) / Real.sqrt (euclidDist2D d)) := by
  have hm : 0 < schwingerMass e := schwingerMass_pos he
  set c := infiniteVolumeChiralCondensate e
  set u := 4 * Real.pi * yukawaGreen2D (schwingerMass e) d
  have hu0 : 0 ≤ u := mul_nonneg (by positivity) (yukawaGreen2D_pos hm hd).le
  unfold infVolChiralTwoPtPlus
  have hfac : (Complex.exp (Complex.I * (θ : ℂ)) * (c : ℂ)) ^ 2 * ((Real.exp (-u) : ℝ) : ℂ) -
      (Complex.exp (Complex.I * (θ : ℂ)) * (c : ℂ)) ^ 2 =
      (Complex.exp (Complex.I * (θ : ℂ)) * (c : ℂ)) ^ 2 * (((Real.exp (-u) - 1 : ℝ)) : ℂ) := by
    push_cast; ring
  have hnorm_c : ‖(Complex.exp (Complex.I * (θ : ℂ)) * (c : ℂ)) ^ 2‖ = c ^ 2 := by
    rw [norm_pow, norm_mul, show Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hrew : -4 * Real.pi * yukawaGreen2D (schwingerMass e) d = -u := by dsimp [u]; ring
  rw [hrew, hfac, norm_mul, hnorm_c, Complex.norm_real, Real.norm_eq_abs]
  calc c ^ 2 * |Real.exp (-u) - 1|
      ≤ c ^ 2 * u := mul_le_mul_of_nonneg_left (abs_exp_neg_sub_one_le hu0) (sq_nonneg c)
    _ ≤ c ^ 2 * (Real.sqrt (2 * Real.pi / schwingerMass e) *
          (Real.exp (-schwingerMass e * euclidDist2D d) / Real.sqrt (euclidDist2D d))) :=
        mul_le_mul_of_nonneg_left (four_pi_yukawaGreen2D_le_exp_div_sqrt hm hd) (sq_nonneg c)
    _ = _ := by ring

/-- **Quantitative Exponential Cluster Factorization for Opposite-Chirality `Q = 0` Correlator:**
for EVERY `e ≠ 0` and separation `d ≠ 0` with `m_γ |d| ≥ 2π`:
`|G_{+-}^∞(e, d) - c²| ≤ 3 c² √(2π / m_γ) · (e^{-m_γ r} / √r)`. -/
theorem cluster_bound_oppChirality {e : ℝ} (he : e ≠ 0) {d : ℝ × ℝ} (hd : d ≠ (0, 0))
    (hr : 2 * Real.pi ≤ schwingerMass e * euclidDist2D d) :
    |infVolChiralTwoPtOpp e d - infiniteVolumeChiralCondensate e ^ 2| ≤
      3 * infiniteVolumeChiralCondensate e ^ 2 * Real.sqrt (2 * Real.pi / schwingerMass e) *
        (Real.exp (-schwingerMass e * euclidDist2D d) / Real.sqrt (euclidDist2D d)) := by
  have hm : 0 < schwingerMass e := schwingerMass_pos he
  have hrd : 0 < euclidDist2D d := euclidDist2D_pos hd
  set c := infiniteVolumeChiralCondensate e
  set u := 4 * Real.pi * yukawaGreen2D (schwingerMass e) d
  have hu0 : 0 ≤ u := mul_nonneg (by positivity) (yukawaGreen2D_pos hm hd).le
  have hubd := four_pi_yukawaGreen2D_le_exp_div_sqrt hm hd
  have hu1 : u ≤ 1 := by
    have hsqrt_le : Real.sqrt (2 * Real.pi / schwingerMass e) / Real.sqrt (euclidDist2D d) ≤ 1 := by
      rw [div_le_one (Real.sqrt_pos.mpr hrd), Real.sqrt_le_sqrt_iff hrd.le]
      exact (div_le_iff₀ hm).mpr (by linarith)
    have hexp_le : Real.exp (-schwingerMass e * euclidDist2D d) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith)
    calc u ≤ Real.sqrt (2 * Real.pi / schwingerMass e) *
            (Real.exp (-schwingerMass e * euclidDist2D d) / Real.sqrt (euclidDist2D d)) := hubd
      _ = (Real.sqrt (2 * Real.pi / schwingerMass e) / Real.sqrt (euclidDist2D d)) *
            Real.exp (-schwingerMass e * euclidDist2D d) := by ring
      _ ≤ 1 * 1 := mul_le_mul hsqrt_le hexp_le (Real.exp_pos _).le zero_le_one
      _ = 1 := one_mul 1
  unfold infVolChiralTwoPtOpp
  rw [show c ^ 2 * Real.exp u - c ^ 2 = c ^ 2 * (Real.exp u - 1) by ring,
    abs_mul, abs_of_nonneg (sq_nonneg c)]
  calc c ^ 2 * |Real.exp u - 1|
      ≤ c ^ 2 * (3 * u) := mul_le_mul_of_nonneg_left (abs_exp_sub_one_le_three_mul hu0 hu1) (sq_nonneg c)
    _ ≤ c ^ 2 * (3 * (Real.sqrt (2 * Real.pi / schwingerMass e) *
          (Real.exp (-schwingerMass e * euclidDist2D d) / Real.sqrt (euclidDist2D d)))) := by
        gcongr
    _ = _ := by ring

/-- **Quantitative Exponential Cluster Factorization for the Full Scalar Correlator:**
for EVERY `e ≠ 0`, `θ ∈ ℝ`, and `d ≠ 0` with `m_γ |d| ≥ 2π`:
`|⟨ψ̄ ψ(x) ψ̄ ψ(y)⟩_θ^∞ - (2 c cos θ)²| ≤ 8 c² √(2π / m_γ) · (e^{-m_γ r} / √r)`. -/
theorem cluster_bound_scalar {e : ℝ} (he : e ≠ 0) (θ : ℝ) {d : ℝ × ℝ} (hd : d ≠ (0, 0))
    (hr : 2 * Real.pi ≤ schwingerMass e * euclidDist2D d) :
    |infVolScalarTwoPt e θ d - (2 * infiniteVolumeChiralCondensate e * Real.cos θ) ^ 2| ≤
      8 * infiniteVolumeChiralCondensate e ^ 2 * Real.sqrt (2 * Real.pi / schwingerMass e) *
        (Real.exp (-schwingerMass e * euclidDist2D d) / Real.sqrt (euclidDist2D d)) := by
  have hm : 0 < schwingerMass e := schwingerMass_pos he
  set c := infiniteVolumeChiralCondensate e
  set u := 4 * Real.pi * yukawaGreen2D (schwingerMass e) d
  have hu0 : 0 ≤ u := mul_nonneg (by positivity) (yukawaGreen2D_pos hm hd).le
  have hcos : (2 * c * Real.cos θ) ^ 2 = c ^ 2 * (2 * Real.cos (2 * θ) + 2) := by
    rw [Real.cos_two_mul]; ring
  have hsplit : infVolScalarTwoPt e θ d - (2 * c * Real.cos θ) ^ 2 =
      2 * Real.cos (2 * θ) * (c ^ 2 * (Real.exp (-u) - 1)) +
        2 * (infVolChiralTwoPtOpp e d - c ^ 2) := by
    unfold infVolScalarTwoPt infVolChiralTwoPtOpp
    rw [hcos, show -4 * Real.pi * yukawaGreen2D (schwingerMass e) d = -u by dsimp [u]; ring]
    dsimp only [c, u]; ring
  have h1 : |2 * Real.cos (2 * θ) * (c ^ 2 * (Real.exp (-u) - 1))| ≤
      2 * c ^ 2 * Real.sqrt (2 * Real.pi / schwingerMass e) *
        (Real.exp (-schwingerMass e * euclidDist2D d) / Real.sqrt (euclidDist2D d)) := by
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2),
      abs_of_nonneg (sq_nonneg c)]
    calc 2 * |Real.cos (2 * θ)| * (c ^ 2 * |Real.exp (-u) - 1|)
        ≤ 2 * 1 * (c ^ 2 * u) := by
          gcongr
          · exact Real.abs_cos_le_one _
          · exact abs_exp_neg_sub_one_le hu0
      _ ≤ 2 * 1 * (c ^ 2 * (Real.sqrt (2 * Real.pi / schwingerMass e) *
            (Real.exp (-schwingerMass e * euclidDist2D d) / Real.sqrt (euclidDist2D d)))) := by
          gcongr; exact four_pi_yukawaGreen2D_le_exp_div_sqrt hm hd
      _ = _ := by ring
  have h2 := cluster_bound_oppChirality he hd hr
  have h2abs : |2 * (infVolChiralTwoPtOpp e d - c ^ 2)| = 2 * |infVolChiralTwoPtOpp e d - c ^ 2| := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  calc |infVolScalarTwoPt e θ d - (2 * c * Real.cos θ) ^ 2|
      ≤ |2 * Real.cos (2 * θ) * (c ^ 2 * (Real.exp (-u) - 1))| +
        |2 * (infVolChiralTwoPtOpp e d - c ^ 2)| := by rw [hsplit]; exact abs_add_le _ _
    _ = |2 * Real.cos (2 * θ) * (c ^ 2 * (Real.exp (-u) - 1))| +
        2 * |infVolChiralTwoPtOpp e d - c ^ 2| := by rw [h2abs]
    _ ≤ _ := by linarith

private lemma tendsto_exp_neg_div_sqrt_atTop {m : ℝ} (hm : 0 < m) {v : ℝ × ℝ} (hv : v ≠ (0, 0)) :
    Tendsto (fun R : ℝ =>
        Real.exp (-m * euclidDist2D (R * v.1, R * v.2)) / Real.sqrt (euclidDist2D (R * v.1, R * v.2)))
      atTop (nhds 0) := by
  have hv0 : 0 < euclidDist2D v := euclidDist2D_pos hv
  have hscale : ∀ R > 0, euclidDist2D (R * v.1, R * v.2) = R * euclidDist2D v := fun R hR => by
    unfold euclidDist2D
    rw [show (R * v.1) ^ 2 + (R * v.2) ^ 2 = R ^ 2 * (v.1 ^ 2 + v.2 ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
  have hlim : Tendsto (fun R : ℝ => Real.exp (-(m * euclidDist2D v) * R)) atTop (nhds 0) := by
    have hmul : Tendsto (fun R : ℝ => -(m * euclidDist2D v) * R) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by nlinarith) tendsto_id
    exact Real.tendsto_exp_atBot.comp hmul
  refine squeeze_zero' (eventually_atTop.mpr ⟨1 / euclidDist2D v, fun R hR => by positivity⟩)
    (eventually_atTop.mpr ⟨1 / euclidDist2D v, fun R hR => ?_⟩) hlim
  have hR0 : 0 < R := lt_of_lt_of_le (by positivity) hR
  rw [hscale R hR0]
  have h1 : 1 ≤ Real.sqrt (R * euclidDist2D v) := by
    rw [Real.one_le_sqrt]; exact (div_le_iff₀ hv0).mp hR
  calc Real.exp (-m * (R * euclidDist2D v)) / Real.sqrt (R * euclidDist2D v)
      ≤ Real.exp (-m * (R * euclidDist2D v)) / 1 := div_le_div_of_nonneg_left (Real.exp_pos _).le zero_lt_one h1
    _ = Real.exp (-(m * euclidDist2D v) * R) := by rw [div_one]; congr 1; ring

/-- **Large-Distance Cluster Factorization (`|x - y| → ∞`) for `Q = +2`:**
`lim_{R → ∞} G_{++}^∞(e, θ, R v) = (e^{iθ} c)² = (⟨ψ̄_L ψ_R⟩_θ^∞)²`. -/
theorem tendsto_infVolChiralTwoPtPlus_largeDist {e : ℝ} (he : e ≠ 0) (θ : ℝ)
    {v : ℝ × ℝ} (hv : v ≠ (0, 0)) :
    Tendsto (fun R : ℝ => infVolChiralTwoPtPlus e θ (R * v.1, R * v.2)) atTop
      (nhds ((Complex.exp (Complex.I * (θ : ℂ)) * (infiniteVolumeChiralCondensate e : ℂ)) ^ 2)) := by
  have hm : 0 < schwingerMass e := schwingerMass_pos he
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim_zero : Tendsto (fun R : ℝ =>
      infiniteVolumeChiralCondensate e ^ 2 * Real.sqrt (2 * Real.pi / schwingerMass e) *
        (Real.exp (-schwingerMass e * euclidDist2D (R * v.1, R * v.2)) /
          Real.sqrt (euclidDist2D (R * v.1, R * v.2)))) atTop (nhds 0) := by
    simpa using (tendsto_exp_neg_div_sqrt_atTop hm hv).const_mul
      (infiniteVolumeChiralCondensate e ^ 2 * Real.sqrt (2 * Real.pi / schwingerMass e))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_atTop.mpr ⟨1, fun R hR => ?_⟩) hlim_zero
  have hRv : (R * v.1, R * v.2) ≠ (0, 0) := fun h => hv (Prod.ext
    ((mul_eq_zero.mp (congrArg Prod.fst h)).resolve_left (by linarith))
    ((mul_eq_zero.mp (congrArg Prod.snd h)).resolve_left (by linarith)))
  exact cluster_bound_sameChirality he θ hRv

/-- **Large-Distance Cluster Factorization (`|x - y| → ∞`) for `Q = 0` Opposite Chirality:**
`lim_{R → ∞} G_{+-}^∞(e, R v) = c² = ⟨ψ̄_L ψ_R⟩_θ^∞ ⟨ψ̄_R ψ_L⟩_θ^∞`. -/
theorem tendsto_infVolChiralTwoPtOpp_largeDist {e : ℝ} (he : e ≠ 0)
    {v : ℝ × ℝ} (hv : v ≠ (0, 0)) :
    Tendsto (fun R : ℝ => infVolChiralTwoPtOpp e (R * v.1, R * v.2)) atTop
      (nhds (infiniteVolumeChiralCondensate e ^ 2)) := by
  have hm : 0 < schwingerMass e := schwingerMass_pos he
  have hv0 : 0 < euclidDist2D v := euclidDist2D_pos hv
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim_zero : Tendsto (fun R : ℝ =>
      3 * infiniteVolumeChiralCondensate e ^ 2 * Real.sqrt (2 * Real.pi / schwingerMass e) *
        (Real.exp (-schwingerMass e * euclidDist2D (R * v.1, R * v.2)) /
          Real.sqrt (euclidDist2D (R * v.1, R * v.2)))) atTop (nhds 0) := by
    simpa using (tendsto_exp_neg_div_sqrt_atTop hm hv).const_mul
      (3 * infiniteVolumeChiralCondensate e ^ 2 * Real.sqrt (2 * Real.pi / schwingerMass e))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_atTop.mpr ⟨max 1 (2 * Real.pi / (schwingerMass e * euclidDist2D v)), fun R hR => ?_⟩) hlim_zero
  have hR1 : 1 ≤ R := le_trans (le_max_left _ _) hR
  have hRv : (R * v.1, R * v.2) ≠ (0, 0) := fun h => hv (Prod.ext
    ((mul_eq_zero.mp (congrArg Prod.fst h)).resolve_left (by linarith))
    ((mul_eq_zero.mp (congrArg Prod.snd h)).resolve_left (by linarith)))
  have hscale : euclidDist2D (R * v.1, R * v.2) = R * euclidDist2D v := by
    unfold euclidDist2D
    rw [show (R * v.1) ^ 2 + (R * v.2) ^ 2 = R ^ 2 * (v.1 ^ 2 + v.2 ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq (by linarith)]
  have hmr : 2 * Real.pi ≤ schwingerMass e * euclidDist2D (R * v.1, R * v.2) := by
    rw [hscale, ← mul_assoc, mul_comm (schwingerMass e) R, mul_assoc]
    have h2 := (div_le_iff₀ (mul_pos hm hv0)).mp (le_trans (le_max_right _ _) hR)
    linarith
  simpa [Real.norm_eq_abs] using cluster_bound_oppChirality he hRv hmr

/-- **Large-Distance Cluster Factorization (`|x - y| → ∞`) for the Full Scalar Correlator:**
`lim_{R → ∞} ⟨ψ̄ ψ(R v) ψ̄ ψ(0)⟩_θ^∞ = (2 c cos θ)² = (⟨ψ̄ ψ⟩_θ^∞)²`. -/
theorem tendsto_infVolScalarTwoPt_largeDist {e : ℝ} (he : e ≠ 0) (θ : ℝ)
    {v : ℝ × ℝ} (hv : v ≠ (0, 0)) :
    Tendsto (fun R : ℝ => infVolScalarTwoPt e θ (R * v.1, R * v.2)) atTop
      (nhds ((2 * infiniteVolumeChiralCondensate e * Real.cos θ) ^ 2)) := by
  have hm : 0 < schwingerMass e := schwingerMass_pos he
  have hv0 : 0 < euclidDist2D v := euclidDist2D_pos hv
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hlim_zero : Tendsto (fun R : ℝ =>
      8 * infiniteVolumeChiralCondensate e ^ 2 * Real.sqrt (2 * Real.pi / schwingerMass e) *
        (Real.exp (-schwingerMass e * euclidDist2D (R * v.1, R * v.2)) /
          Real.sqrt (euclidDist2D (R * v.1, R * v.2)))) atTop (nhds 0) := by
    simpa using (tendsto_exp_neg_div_sqrt_atTop hm hv).const_mul
      (8 * infiniteVolumeChiralCondensate e ^ 2 * Real.sqrt (2 * Real.pi / schwingerMass e))
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
    (eventually_atTop.mpr ⟨max 1 (2 * Real.pi / (schwingerMass e * euclidDist2D v)), fun R hR => ?_⟩) hlim_zero
  have hR1 : 1 ≤ R := le_trans (le_max_left _ _) hR
  have hRv : (R * v.1, R * v.2) ≠ (0, 0) := fun h => hv (Prod.ext
    ((mul_eq_zero.mp (congrArg Prod.fst h)).resolve_left (by linarith))
    ((mul_eq_zero.mp (congrArg Prod.snd h)).resolve_left (by linarith)))
  have hscale : euclidDist2D (R * v.1, R * v.2) = R * euclidDist2D v := by
    unfold euclidDist2D
    rw [show (R * v.1) ^ 2 + (R * v.2) ^ 2 = R ^ 2 * (v.1 ^ 2 + v.2 ^ 2) by ring,
      Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq (by linarith)]
  have hmr : 2 * Real.pi ≤ schwingerMass e * euclidDist2D (R * v.1, R * v.2) := by
    rw [hscale, ← mul_assoc, mul_comm (schwingerMass e) R, mul_assoc]
    have h2 := (div_le_iff₀ (mul_pos hm hv0)).mp (le_trans (le_max_right _ _) hR)
    linarith
  simpa [Real.norm_eq_abs] using cluster_bound_scalar he θ hRv hmr

/-! ### 4. Fixed-`Q = 0` Clustering Failure vs. Flux-Sum (`θ`-Vacuum) Restoration -/

/-- **Fixed-`Q = 0` Ensemble Violates Cluster Decomposition:**
in the fixed topological sector `Q = 0` (for any `e ≠ 0` and nonzero direction `v ≠ 0`):
1. Both single-point chiral condensate weights vanish identically at every finite volume (`= 0`);
2. The infinite-volume `Q = 0` opposite-chirality two-point function `G_{+-}^∞(e, R v)` (proved as
   the `s → ∞` limit of `qed2ChiralTwoPtOpp`) converges to `c² > 0 ≠ 0 · 0` as `R → ∞`. -/
theorem fixed_Q0_violates_cluster_decomposition {e : ℝ} (he : e ≠ 0)
    {v : ℝ × ℝ} (hv : v ≠ (0, 0)) :
    (∀ L₁ L₂ : ℝ, chiralPlusDensityWeight L₁ L₂ e 0 = 0 ∧ chiralMinusDensityWeight L₁ L₂ e 0 = 0) ∧
    Tendsto (fun R : ℝ => infVolChiralTwoPtOpp e (R * v.1, R * v.2)) atTop
      (nhds (infiniteVolumeChiralCondensate e ^ 2)) ∧
    0 < infiniteVolumeChiralCondensate e ^ 2 := by
  refine ⟨fun L₁ L₂ => ⟨by simp [chiralPlusDensityWeight], by simp [chiralMinusDensityWeight]⟩,
    tendsto_infVolChiralTwoPtOpp_largeDist he hv, ?_⟩
  exact sq_pos_of_pos (by
    unfold infiniteVolumeChiralCondensate
    exact div_pos (mul_pos (schwingerMass_pos he) (Real.exp_pos _)) (by positivity))

/-- **Flux-Sum (`θ`-Vacuum) Restoration of Cluster Decomposition:**
summing over all topological flux sectors weighted by `e^{i Q θ}` gives single-point condensates
`⟨ψ̄_L ψ_R⟩_θ^∞ = e^{iθ} c`, `⟨ψ̄_R ψ_L⟩_θ^∞ = e^{-iθ} c`, and `⟨ψ̄ ψ⟩_θ^∞ = 2 c cos θ`, and
restores exact large-distance cluster factorization for `G_{++}^∞`, `G_{+-}^∞`, and `G_{scalar}^∞`. -/
theorem theta_vacuum_restores_cluster_decomposition {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) (θ : ℝ) {v : ℝ × ℝ} (hv : v ≠ (0, 0)) :
    Tendsto (fun s : ℝ => qed2ChiralCondPlus (s * L₁) (s * L₂) e θ) atTop
      (nhds (Complex.exp (Complex.I * (θ : ℂ)) * (infiniteVolumeChiralCondensate e : ℂ))) ∧
    Tendsto (fun R : ℝ => infVolChiralTwoPtPlus e θ (R * v.1, R * v.2)) atTop
      (nhds ((Complex.exp (Complex.I * (θ : ℂ)) * (infiniteVolumeChiralCondensate e : ℂ)) ^ 2)) ∧
    Tendsto (fun R : ℝ => infVolChiralTwoPtOpp e (R * v.1, R * v.2)) atTop
      (nhds (infiniteVolumeChiralCondensate e ^ 2)) ∧
    Tendsto (fun R : ℝ => infVolScalarTwoPt e θ (R * v.1, R * v.2)) atTop
      (nhds ((2 * infiniteVolumeChiralCondensate e * Real.cos θ) ^ 2)) :=
  ⟨tendsto_qed2ChiralCondPlus_atTop hL₁ hL₂ he θ,
    tendsto_infVolChiralTwoPtPlus_largeDist he θ hv,
    tendsto_infVolChiralTwoPtOpp_largeDist he hv,
    tendsto_infVolScalarTwoPt_largeDist he θ hv⟩

end

end SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization
