/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization.QED2ClusterFactorization

/-!
# Master Theorem: `QED₂` Exponential Cluster Factorization & All-`n` Torus Bosonization

Aggregates both 2D constructive QFT closures on rectangular tori `T²(L₁, L₂)` (`ρ = L₂ / L₁ = Im τ > 0`)
together with concrete non-vacuous witnesses:

1. **Infinite-Volume `QED₂` Two-Point Correlators & Exponential Cluster Factorization
   (`qed2_infinite_volume_cluster_factorization_master`):**
   - Proves the exact infinite-volume limits (`m_f = 0` first, then `s → ∞` at fixed separation `x ≠ y`)
     directly from the derived finite-volume correlators `qed2ChiralTwoPtPlus` (`chiralTwoPtDensity`),
     `qed2ChiralTwoPtMinus`, `qed2ChiralTwoPtOpp`, and `qed2ScalarTwoPt`, yielding
     `(e^{±iθ} c)² e^{-2 K₀(m_γ r)}` (`Q = ±2`) and `c² e^{+2 K₀(m_γ r)}` (`Q = 0`) with
     `c = m_γ e^γ / (4π)` and `4π Δ_{m_γ}(d) = 2 K₀(m_γ |d|)`.
   - Proves exponential large-distance cluster factorization as `r = |x - y| → ∞` with explicit
     `O(e^{-m_γ r} / √r)` error bounds to the exact squares/products of the `θ`-vacuum condensates.
   - Proves formally that the fixed `Q = 0` sector violates cluster decomposition (single-point
     condensates vanish identically while the opposite-chirality two-point function tends to `c² > 0`),
     whereas summing over topological flux sectors (`∑_Q e^{i Q θ}`) restores clustering.
2. **All-`n` Critical `β² = 4π` Twist-Averaged Torus Bosonization
   (`critical_torus_bosonization_master`):**
   - Proves the exact all-`n` (`n : ℕ`) Fay trisecant determinant identity for the `U(1)`-twisted
     Szegő kernel `K_α` on `T²(L₁, L₂)`.
   - Keeps the position-dependent twist factor `e^{-2π ρ (α₁ + δ₁)²} |ϑ₁(u + ∑(z_k - w_k) | iρ)|²`
     explicitly inside the integrand before integrating over `α ∈ [0, 1]²`.
   - Proves that integrating over all flat twists `α ∈ [0, 1]²` weighted by `e^{-2π ρ α₁²} |ϑ₁(u | iρ)|²`
     equals `(1 / √(2 Im τ)) · Z_gas^{T²}(x, y)` with ONE universal constant `1 / √(2 Im τ)`
     independent of `n` and of all positions `(x_i, y_j)`, while a single antiperiodic twist
     vanishes at the half-period `(L₁ / 2, L₂ / 2)`.
3. **Non-Vacuous Concrete Witnesses (`sanity_witness_qed2_clustering`,
   `sanity_witness_bosonization_n1_n2`):** explicitly instantiate every hypothesis on concrete
   parameters (`L₁ = 1, L₂ = 2, e = 1, θ = 0`, `n = 1` and `n = 2`).

**Scope honesty:** The torus bosonization identity holds for the **massless** theory, order by
order in the mass expansion (every `n : ℕ`), on any rectangular torus `T²(L₁, L₂)`. It does **not**
construct an interacting continuum Radon probability measure on `𝒮'(T²)` at `β² = 4π`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization

open scoped Real BigOperators Matrix
open Filter MeasureTheory
open SymmetryPhysics.QFT2D.Phi42D SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral
open SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate

noncomputable section

/-- **Part A Master Theorem:** exact infinite-volume limits of derived finite-volume `QED₂`
two-point correlators (`Q = +2, -2, 0` and scalar), `4π Δ_{m_γ} = 2 K₀(m_γ r)` identification,
explicit `O(e^{-m_γ r} / √r)` exponential cluster factorization bounds, fixed-`Q = 0` clustering
failure, and `θ`-vacuum restoration. -/
theorem qed2_infinite_volume_cluster_factorization_master
    {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (he : e ≠ 0) (θ : ℝ)
    {x y v : ℝ × ℝ} (hxy : x ≠ y) (hv : v ≠ (0, 0)) :
    (4 * Real.pi * yukawaGreen2D (schwingerMass e) (x - y) =
      2 * besselK0 (schwingerMass e * euclidDist2D (x - y))) ∧
    Tendsto (fun s : ℝ =>
        qed2ChiralTwoPtPlus (s * L₁) (s * L₂) e θ
          (landauQ2HolModeRect0 (s * L₁) (s * L₂)) (landauQ2HolModeRect1 (s * L₁) (s * L₂)) x y)
      atTop (nhds (infVolChiralTwoPtPlus e θ (x - y))) ∧
    Tendsto (fun s : ℝ =>
        qed2ChiralTwoPtMinus (s * L₁) (s * L₂) e θ
          (landauQ2HolModeRect0 (s * L₁) (s * L₂)) (landauQ2HolModeRect1 (s * L₁) (s * L₂)) x y)
      atTop (nhds (infVolChiralTwoPtMinus e θ (x - y))) ∧
    Tendsto (fun s : ℝ => qed2ChiralTwoPtOpp (s * L₁) (s * L₂) e x y)
      atTop (nhds (infVolChiralTwoPtOpp e (x - y))) ∧
    Tendsto (fun s : ℝ =>
        qed2ScalarTwoPt (s * L₁) (s * L₂) e θ
          (landauQ2HolModeRect0 (s * L₁) (s * L₂)) (landauQ2HolModeRect1 (s * L₁) (s * L₂)) x y)
      atTop (nhds (infVolScalarTwoPt e θ (x - y))) ∧
    (‖infVolChiralTwoPtPlus e θ (x - y) -
        (Complex.exp (Complex.I * (θ : ℂ)) * (infiniteVolumeChiralCondensate e : ℂ)) ^ 2‖ ≤
      infiniteVolumeChiralCondensate e ^ 2 * Real.sqrt (2 * Real.pi / schwingerMass e) *
        (Real.exp (-schwingerMass e * euclidDist2D (x - y)) / Real.sqrt (euclidDist2D (x - y)))) ∧
    ((∀ A B : ℝ, chiralPlusDensityWeight A B e 0 = 0 ∧ chiralMinusDensityWeight A B e 0 = 0) ∧
      Tendsto (fun R : ℝ => infVolChiralTwoPtOpp e (R * v.1, R * v.2)) atTop
        (nhds (infiniteVolumeChiralCondensate e ^ 2)) ∧
      0 < infiniteVolumeChiralCondensate e ^ 2) ∧
    (Tendsto (fun s : ℝ => qed2ChiralCondPlus (s * L₁) (s * L₂) e θ) atTop
        (nhds (Complex.exp (Complex.I * (θ : ℂ)) * (infiniteVolumeChiralCondensate e : ℂ))) ∧
      Tendsto (fun R : ℝ => infVolChiralTwoPtPlus e θ (R * v.1, R * v.2)) atTop
        (nhds ((Complex.exp (Complex.I * (θ : ℂ)) * (infiniteVolumeChiralCondensate e : ℂ)) ^ 2)) ∧
      Tendsto (fun R : ℝ => infVolScalarTwoPt e θ (R * v.1, R * v.2)) atTop
        (nhds ((2 * infiniteVolumeChiralCondensate e * Real.cos θ) ^ 2))) := by
  have hd : x - y ≠ (0, 0) := sub_ne_zero.mpr hxy
  have hrest := theta_vacuum_restores_cluster_decomposition hL₁ hL₂ he θ hv
  exact ⟨four_pi_yukawaGreen2D_eq_two_besselK0 (schwingerMass_pos he) hd,
    tendsto_qed2ChiralTwoPtPlus_atTop hL₁ hL₂ he θ hxy,
    tendsto_qed2ChiralTwoPtMinus_atTop hL₁ hL₂ he θ hxy,
    tendsto_qed2ChiralTwoPtOpp_atTop hL₁ hL₂ he hxy,
    tendsto_qed2ScalarTwoPt_atTop hL₁ hL₂ he θ hxy,
    cluster_bound_sameChirality he θ hd,
    fixed_Q0_violates_cluster_decomposition he hv,
    ⟨hrest.1, hrest.2.1, hrest.2.2.2⟩⟩

/-- **Part B Master Theorem:** exact all-`n` twist-averaged torus bosonization at critical
`β² = 4π` on any rectangular torus `T²(L₁, L₂)`, keeping `|ϑ₁(u + ∑(z_k - w_k))|²` explicit
before twist integration, producing the single universal constant `1 / √(2 Im τ)` independent
of `n` and positions, and contrasting with single-antiperiodic half-period vanishing. -/
theorem critical_torus_bosonization_master {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    {n : ℕ} (x y : Fin n → ℝ × ℝ)
    (hxx : ∀ i j : Fin n, i ≠ j → NotInTorusLattice L₁ L₂ (x i - x j))
    (hyy : ∀ i j : Fin n, i ≠ j → NotInTorusLattice L₁ L₂ (y i - y j))
    (hxy : ∀ i j : Fin n, NotInTorusLattice L₁ L₂ (x i - y j)) :
    let ρ := L₂ / L₁
    let z := fun i => torusComplexCoord L₁ (x i)
    let w := fun j => torusComplexCoord L₁ (y j)
    (∫ α in unitSquare,
        Real.exp (-2 * Real.pi * ρ * α.1 ^ 2) *
          ‖jacobiTheta1Rect ρ ((α.2 : ℂ) + Complex.I * (ρ : ℂ) * (α.1 : ℂ))‖ ^ 2 *
          ‖(Matrix.of fun i j : Fin n => twistedSzegoDimless ρ α (z i - w j)).det‖ ^ 2 =
      (1 / Real.sqrt (2 * ρ)) * torusCoulombGasWeight L₁ L₂ x y) ∧
    ((flatPartitionRect L₁ L₂)⁻¹ *
      ∫ α in unitSquare, detFlat L₁ L₂ (0, 0) α *
        ‖(Matrix.of fun i j : Fin n => twistedSzegoPhys L₁ L₂ α (z i - w j)).det‖ ^ 2 =
      (dedekindEtaRect ρ ^ 2 / L₁) ^ (2 * n) * torusCoulombGasWeight L₁ L₂ x y) ∧
    (‖twistedSzegoDimless ρ (1 / 2, 1 / 2) (torusComplexCoord L₁ (L₁ / 2, L₂ / 2))‖ ^ 2 = 0 ∧
      0 < torusCoulombGasWeight L₁ L₂ ![(L₁ / 2, L₂ / 2)] ![(0, 0)]) :=
  ⟨twistAveraged_torus_bosonization_dimless hL₁ hL₂ x y hxx hyy hxy,
    twistAveraged_torus_bosonization_phys hL₁ hL₂ x y hxx hyy hxy,
    antiperiodic_szego_halfPeriod_eq_zero hL₁ hL₂⟩

/-! ### Non-Vacuous Concrete Sanity Witnesses -/

/-- Non-vacuous sanity witness for Part A on `T²(1, 2)` with `e = 1, θ = 0`, `x = (0, 0)`,
`y = (1/2, 1/2)`, `v = (1, 0)`. -/
theorem sanity_witness_qed2_clustering :
    Tendsto (fun s : ℝ =>
        qed2ScalarTwoPt (s * 1) (s * 2) 1 0
          (landauQ2HolModeRect0 (s * 1) (s * 2)) (landauQ2HolModeRect1 (s * 1) (s * 2))
          (0, 0) (1 / 2, 1 / 2))
      atTop (nhds (infVolScalarTwoPt 1 0 ((0, 0) - (1 / 2, 1 / 2)))) ∧
    Tendsto (fun R : ℝ => infVolScalarTwoPt 1 0 (R * 1, R * 0)) atTop
      (nhds ((2 * infiniteVolumeChiralCondensate 1 * Real.cos 0) ^ 2)) ∧
    0 < infiniteVolumeChiralCondensate 1 ^ 2 := by
  have hxy : ((0 : ℝ), (0 : ℝ)) ≠ (1 / 2, 1 / 2) := by norm_num
  have hv : ((1 : ℝ), (0 : ℝ)) ≠ (0, 0) := by norm_num
  have hm := qed2_infinite_volume_cluster_factorization_master
    (zero_lt_one) (by norm_num : (0 : ℝ) < 2) one_ne_zero 0 hxy hv
  exact ⟨hm.2.2.2.2.1, hm.2.2.2.2.2.2.2.2.2, hm.2.2.2.2.2.2.1.2.2⟩

private lemma notInTorusLattice_1_2_of_fst_frac {a b : ℝ} (ha0 : 0 < a) (ha1 : a < 1) :
    NotInTorusLattice 1 2 (a, b) := fun k hk => by
  have h1 : a + (k.1 : ℝ) * 1 = 0 := congrArg Prod.fst hk
  have hlt : -(1 : ℝ) < (k.1 : ℝ) := by linarith
  have hgt : (k.1 : ℝ) < 0 := by linarith
  have hltZ : (-1 : ℤ) < k.1 := by exact_mod_cast hlt
  have hgtZ : k.1 < (0 : ℤ) := by exact_mod_cast hgt
  omega

private lemma notInTorusLattice_1_2_of_fst_neg_frac {a b : ℝ} (ha0 : -1 < a) (ha1 : a < 0) :
    NotInTorusLattice 1 2 (a, b) := fun k hk => by
  have h1 : a + (k.1 : ℝ) * 1 = 0 := congrArg Prod.fst hk
  have hlt : (0 : ℝ) < (k.1 : ℝ) := by linarith
  have hgt : (k.1 : ℝ) < 1 := by linarith
  have hltZ : (0 : ℤ) < k.1 := by exact_mod_cast hlt
  have hgtZ : k.1 < (1 : ℤ) := by exact_mod_cast hgt
  omega

/-- Non-vacuous sanity witness for Part B on `T²(1, 2)` (`Im τ = 2`, universal constant
`1 / √(2 Im τ) = 1 / 2`) at BOTH `n = 1` and `n = 2`, confirming the exact same constant `1 / 2`
independently of `n` and positions. -/
theorem sanity_witness_bosonization_n1_n2 :
    let x1 : Fin 1 → ℝ × ℝ := ![(0, 0)]
    let y1 : Fin 1 → ℝ × ℝ := ![(1 / 2, 1 / 2)]
    let x2 : Fin 2 → ℝ × ℝ := ![(0, 0), (1 / 4, 0)]
    let y2 : Fin 2 → ℝ × ℝ := ![(1 / 2, 1 / 2), (3 / 4, 1 / 2)]
    (∫ α in unitSquare,
        Real.exp (-2 * Real.pi * 2 * α.1 ^ 2) *
          ‖jacobiTheta1Rect 2 ((α.2 : ℂ) + Complex.I * (2 : ℂ) * (α.1 : ℂ))‖ ^ 2 *
          ‖(Matrix.of fun i j : Fin 1 =>
              twistedSzegoDimless 2 α (torusComplexCoord 1 (x1 i) - torusComplexCoord 1 (y1 j))).det‖ ^ 2 =
      (1 / 2 : ℝ) * torusCoulombGasWeight 1 2 x1 y1) ∧
    (∫ α in unitSquare,
        Real.exp (-2 * Real.pi * 2 * α.1 ^ 2) *
          ‖jacobiTheta1Rect 2 ((α.2 : ℂ) + Complex.I * (2 : ℂ) * (α.1 : ℂ))‖ ^ 2 *
          ‖(Matrix.of fun i j : Fin 2 =>
              twistedSzegoDimless 2 α (torusComplexCoord 1 (x2 i) - torusComplexCoord 1 (y2 j))).det‖ ^ 2 =
      (1 / 2 : ℝ) * torusCoulombGasWeight 1 2 x2 y2) := by
  intro x1 y1 x2 y2
  have h2 : (2 : ℝ) / 1 = 2 := div_one 2
  have hsqrt : (1 : ℝ) / Real.sqrt (2 * (2 / 1)) = 1 / 2 := by
    rw [h2, show (2 : ℝ) * 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have h1 := (critical_torus_bosonization_master zero_lt_one (by norm_num : (0 : ℝ) < 2) x1 y1
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    (fun i j hij => (hij (Subsingleton.elim i j)).elim)
    (fun i j => by
      fin_cases i; fin_cases j
      simpa [x1, y1] using notInTorusLattice_1_2_of_fst_neg_frac (b := -(1 / 2 : ℝ)) (by norm_num) (by norm_num))).1
  have h2_thm := (critical_torus_bosonization_master zero_lt_one (by norm_num : (0 : ℝ) < 2) x2 y2
    (fun i j hij => by
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · simpa [x2] using notInTorusLattice_1_2_of_fst_neg_frac (b := (0 : ℝ)) (by norm_num) (by norm_num)
      · simpa [x2] using notInTorusLattice_1_2_of_fst_frac (b := (0 : ℝ)) (by norm_num) (by norm_num)
      · exact (hij rfl).elim)
    (fun i j hij => by
      fin_cases i <;> fin_cases j
      · exact (hij rfl).elim
      · simpa [y2] using notInTorusLattice_1_2_of_fst_neg_frac (b := (0 : ℝ)) (by norm_num) (by norm_num)
      · simpa [y2] using notInTorusLattice_1_2_of_fst_frac (b := (0 : ℝ)) (by norm_num) (by norm_num)
      · exact (hij rfl).elim)
    (fun i j => by
      fin_cases i <;> fin_cases j
      · simpa [x2, y2] using notInTorusLattice_1_2_of_fst_neg_frac (b := -(1 / 2 : ℝ)) (by norm_num) (by norm_num)
      · simpa [x2, y2] using notInTorusLattice_1_2_of_fst_neg_frac (b := -(1 / 2 : ℝ)) (by norm_num) (by norm_num)
      · simpa [x2, y2] using notInTorusLattice_1_2_of_fst_neg_frac (b := -(1 / 2 : ℝ)) (by norm_num) (by norm_num)
      · simpa [x2, y2] using notInTorusLattice_1_2_of_fst_neg_frac (b := -(1 / 2 : ℝ)) (by norm_num) (by norm_num))).1
  dsimp only at h1 h2_thm
  rw [hsqrt, h2] at h1 h2_thm
  exact ⟨by simpa using h1, by simpa using h2_thm⟩

end

end SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization
