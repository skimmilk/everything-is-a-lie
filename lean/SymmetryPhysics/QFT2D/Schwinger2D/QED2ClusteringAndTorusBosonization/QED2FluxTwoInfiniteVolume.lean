/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization.OscGreenDecomp
import SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate.ChiralCondensateLimit
import SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate.LandauQ2RectSlater

/-!
# Exact Infinite-Volume Limit of the `Q = +2` Two-Point Correlator in Massless `QED₂`

Starts directly from the derived finite-volume `Q = +2` two-point correlator
`qed2ChiralTwoPtPlus L₁ L₂ e θ (landauQ2HolModeRect0 L₁ L₂) (landauQ2HolModeRect1 L₁ L₂) x y`
on `T²(L₁, L₂)` (`m_f = 0`) and proves its exact finite-volume Sachs–Wipf factorization and
exact infinite-volume limit as `(s L₁, s L₂)` scales with `s → ∞`:

1. **Exact `Q = +2` Slater Determinant Factorization & Holonomy Average
   (`slaterDet2_landauQ2HolRect_factor`, `slaterDet2Avg_landauQ2HolRect_eq_detFlat`):**
   factors the unaveraged `Q = +2` rectangular-torus Slater determinant identically into a
   midpoint-holonomy theta factor and a separation theta factor, and evaluates the flat-holonomy
   average over `α ∈ [0, 1]²` in closed form via `flatPartitionRect_eq_setIntegral`.
2. **Exact Finite-Volume Cancellation Identity (`chiralTwoPtDensity_landauQ2HolRect_eq`):**
   for EVERY `L₁, L₂ > 0`, `e ≠ 0`, and `x - y ∉ L₁ ℤ × L₂ ℤ`, proves
   `chiralTwoPtDensity L₁ L₂ e (landauQ2HolModeRect0 L₁ L₂) (landauQ2HolModeRect1 L₁ L₂) x y =
     (chiralCondDensity L₁ L₂ e)² · exp(-4π G_{m_γ}^{T²}(L₁, L₂; x - y))`.
3. **Exact Infinite-Volume `Q = +2` Two-Point Correlator Limit (`tendsto_chiralTwoPtDensity_atTop`,
   `tendsto_qed2ChiralTwoPtPlus_atTop`):**
   for EVERY fixed aspect ratio `L₁, L₂ > 0`, coupling `e ≠ 0`, vacuum angle `θ ∈ ℝ`, and fixed
   distinct points `x ≠ y`, proves (with `m_f = 0` taken first, then `s → ∞`):
   `qed2ChiralTwoPtPlus (s L₁) (s L₂) e θ ... x y →
     (e^{iθ} m_γ e^γ / (4π))² · exp(-4π Δ_{m_γ}(x - y))`,
   where `4π Δ_{m_γ}(x - y) = 2 K₀(m_γ |x - y|)`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization

open scoped Real ENNReal BigOperators ComplexConjugate
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral
open SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate

noncomputable section

/-! ### 1. Exact Conjugation Symmetry & Eta Modular Scaling -/

/-- Exact complex conjugation symmetry of `jacobiTheta1Rect`:
`conj (ϑ₁(z | iρ)) = ϑ₁(conj z | iρ)` for every `ρ > 0` and `z ∈ ℂ`. -/
theorem jacobiTheta1Rect_conj {ρ : ℝ} (hρ : 0 < ρ) (z : ℂ) :
    conj (jacobiTheta1Rect ρ z) = jacobiTheta1Rect ρ (conj z) := by
  rw [jacobiTheta1Rect_eq_tsum hρ, jacobiTheta1Rect_eq_tsum hρ, map_mul, map_neg, Complex.conj_I,
    Complex.conj_tsum]
  let e : ℤ ≃ ℤ :=
    { toFun := fun k => -1 - k
      invFun := fun k => -1 - k
      left_inv := fun k => by ring
      right_inv := fun k => by ring }
  rw [← e.tsum_eq, neg_neg]
  have hnegI : ∀ s : ℂ, Complex.I * s = (-Complex.I) * (-s) := fun s => by ring
  rw [hnegI, ← tsum_neg]
  congr 1; refine tsum_congr fun k => ?_
  have he : ((e k : ℤ) : ℝ) = -1 - (k : ℝ) := by dsimp [e]; push_cast; ring
  have heC : ((-1 : ℂ) ^ (e k)) = -((-1 : ℂ) ^ k) := by
    dsimp [e]
    rw [show (-1 - k : ℤ) = (-1 : ℤ) + (-k) by ring, zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0),
      zpow_neg, zpow_neg, zpow_one, inv_neg, inv_one]
    have hinv : ((-1 : ℂ) ^ k)⁻¹ = (-1 : ℂ) ^ k := by
      have hsq : (-1 : ℂ) ^ k * (-1 : ℂ) ^ k = 1 := by rw [← mul_zpow]; norm_num
      exact inv_eq_of_mul_eq_one_right hsq
    rw [hinv]; ring
  simp only [map_mul, Complex.conj_ofReal, ← Complex.exp_conj, map_zpow₀, map_neg, map_one,
    Complex.conj_I, map_ofNat]
  rw [heC, he]
  have hsq : (-1 - (k : ℝ) + 1 / 2) ^ 2 = ((k : ℝ) + 1 / 2) ^ 2 := by ring
  have harg : 2 * (Real.pi : ℂ) * (-Complex.I) * (((-1 - (k : ℝ) + 1 / 2 : ℝ) : ℂ)) * conj z =
      2 * (Real.pi : ℂ) * Complex.I * (((k : ℝ) + 1 / 2 : ℝ) : ℂ) * conj z := by
    push_cast; ring
  rw [hsq, harg]; ring

lemma detFlat_neg_fst {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (β₁ β₂ : ℝ) :
    detFlat L₁ L₂ (0, 0) (-β₁, β₂) = detFlat L₁ L₂ (0, 0) (β₁, β₂) := by
  have hρ : 0 < L₂ / L₁ := div_pos hL₂ hL₁
  dsimp only [detFlat]
  have hconj : conj (((0 + β₂ : ℝ) : ℂ) + Complex.I * ((L₂ / L₁ : ℝ) : ℂ) * ((0 + β₁ : ℝ) : ℂ)) =
      ((0 + β₂ : ℝ) : ℂ) + Complex.I * ((L₂ / L₁ : ℝ) : ℂ) * ((0 + -β₁ : ℝ) : ℂ) := by
    simp only [map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]; push_cast; ring
  rw [← hconj, ← jacobiTheta1Rect_conj hρ, ← Complex.conj_ofReal (dedekindEtaRect (L₂ / L₁)),
    ← map_div₀, Complex.norm_conj]
  simp

lemma detFlat_neg_snd {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) (β₁ β₂ : ℝ) :
    detFlat L₁ L₂ (0, 0) (β₁, -β₂) = detFlat L₁ L₂ (0, 0) (β₁, β₂) := by
  rw [detFlat_modular_S_invariance hL₁ hL₂, detFlat_modular_S_invariance hL₁ hL₂]
  exact detFlat_neg_fst hL₂ hL₁ β₂ β₁

lemma dedekindEtaRect_inv_sq {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    dedekindEtaRect (L₁ / L₂) ^ 2 = (L₂ / L₁) * dedekindEtaRect (L₂ / L₁) ^ 2 := by
  have hS := flatPartitionRect_modular_S hL₁ hL₂
  unfold flatPartitionRect at hS
  have h1 : Real.sqrt (2 * (L₂ / L₁)) * dedekindEtaRect (L₂ / L₁) ^ 2 =
      Real.sqrt (2 * (L₁ / L₂)) * dedekindEtaRect (L₁ / L₂) ^ 2 := by
    have hpos1 : 0 < Real.sqrt (2 * (L₂ / L₁)) * dedekindEtaRect (L₂ / L₁) ^ 2 :=
      mul_pos (Real.sqrt_pos.mpr (by positivity)) (sq_pos_of_pos (dedekindEtaRect_pos (div_pos hL₂ hL₁)))
    have hpos2 : 0 < Real.sqrt (2 * (L₁ / L₂)) * dedekindEtaRect (L₁ / L₂) ^ 2 :=
      mul_pos (Real.sqrt_pos.mpr (by positivity)) (sq_pos_of_pos (dedekindEtaRect_pos (div_pos hL₁ hL₂)))
    exact inv_injective (by simpa [one_div] using hS)
  have hmul : Real.sqrt (2 * (L₂ / L₁)) / Real.sqrt (2 * (L₁ / L₂)) = L₂ / L₁ := by
    rw [← Real.sqrt_div (by positivity)]
    have hrat : 2 * (L₂ / L₁) / (2 * (L₁ / L₂)) = (L₂ / L₁) ^ 2 := by field_simp [hL₁.ne', hL₂.ne']
    rw [hrat, Real.sqrt_sq (div_pos hL₂ hL₁).le]
  have hs2 : Real.sqrt (2 * (L₁ / L₂)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  calc dedekindEtaRect (L₁ / L₂) ^ 2
      = (Real.sqrt (2 * (L₁ / L₂)) * dedekindEtaRect (L₁ / L₂) ^ 2) / Real.sqrt (2 * (L₁ / L₂)) := by
        field_simp [hs2]
    _ = (Real.sqrt (2 * (L₂ / L₁)) * dedekindEtaRect (L₂ / L₁) ^ 2) / Real.sqrt (2 * (L₁ / L₂)) := by
        rw [← h1]
    _ = (Real.sqrt (2 * (L₂ / L₁)) / Real.sqrt (2 * (L₁ / L₂))) * dedekindEtaRect (L₂ / L₁) ^ 2 := by ring
    _ = (L₂ / L₁) * dedekindEtaRect (L₂ / L₁) ^ 2 := by rw [hmul]

/-! ### 2. Exact Factorization & Closed-Form Evaluation of `slaterDet2Avg` -/

private def landauF1 (L₁ L₂ : ℝ) (m α : ℝ × ℝ) : ℂ :=
  ∑' s : ℤ, ((-1 : ℂ) ^ s) *
    ((Real.exp (-Real.pi * (L₁ / L₂) * (α.1 + (s : ℝ) + 1 / 2 + 2 * m.1 / L₁) ^ 2) : ℝ) : ℂ) *
    Complex.exp (-2 * Real.pi * Complex.I * (((s : ℝ) + 1 / 2 : ℝ) : ℂ) * ((α.2 + 2 * m.2 / L₂ : ℝ) : ℂ))

private def landauF2 (L₁ L₂ : ℝ) (d : ℝ × ℝ) : ℂ :=
  ∑' n : ℤ, ((-1 : ℂ) ^ n) *
    ((Real.exp (-Real.pi / (L₁ * L₂) * (d.1 + ((n : ℝ) - 1 / 2) * L₁) ^ 2) : ℝ) : ℂ) *
    Complex.exp (-2 * Real.pi * Complex.I * (((n : ℝ) - 1 / 2 : ℝ) : ℂ) * ((d.2 / L₂ : ℝ) : ℂ))

private lemma summable_exp_quad_shift_int {c : ℝ} (hc : 0 < c) (u : ℝ) :
    Summable (fun k : ℤ => Real.exp (-c * ((k : ℝ) + u) ^ 2)) := by
  have hbd : ∀ k : ℤ, Real.exp (-c * ((k : ℝ) + u) ^ 2) ≤
      Real.exp (2 * c * u ^ 2) * Real.exp (-(c / 2) * (k : ℝ) ^ 2) := fun k => by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    nlinarith [sq_nonneg ((k : ℝ) + 2 * u)]
  exact Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) hbd
    ((summable_exp_neg_quad_int (by linarith : 0 < c / 2)).mul_left _)

/-- **Exact Algebraic Factorization of the `Q = +2` Rectangular-Torus Slater Determinant:**
for EVERY `L₁, L₂ > 0`, flat holonomy `α ∈ ℝ²`, and `x, y ∈ ℝ²`,
`ψ₀(x_α) ψ₁(y_α) - ψ₀(y_α) ψ₁(x_α) = N² · landauF1(L₁, L₂, (x+y)/2, α) · landauF2(L₁, L₂, x - y)`. -/
private lemma slaterDet2_landauQ2HolRect_factor {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (α x y : ℝ × ℝ) :
    let m : ℝ × ℝ := ((x.1 + y.1) / 2, (x.2 + y.2) / 2)
    landauQ2HolModeRect0 L₁ L₂ α x * landauQ2HolModeRect1 L₁ L₂ α y -
      landauQ2HolModeRect0 L₁ L₂ α y * landauQ2HolModeRect1 L₁ L₂ α x =
    ((landauQ2NormRect L₁ L₂ ^ 2 : ℝ) : ℂ) * landauF1 L₁ L₂ m α * landauF2 L₁ L₂ (x - y) := by
  intro m
  set xα : ℝ × ℝ := (x.1 + α.1 * L₁ / 2, x.2 + α.2 * L₂ / 2)
  set yα : ℝ × ℝ := (y.1 + α.1 * L₁ / 2, y.2 + α.2 * L₂ / 2)
  let c1 : ℤ → ℂ := fun s => ((-1 : ℂ) ^ s) *
    ((Real.exp (-Real.pi * (L₁ / L₂) * (α.1 + (s : ℝ) + 1 / 2 + 2 * m.1 / L₁) ^ 2) : ℝ) : ℂ) *
    Complex.exp (-2 * Real.pi * Complex.I * (((s : ℝ) + 1 / 2 : ℝ) : ℂ) * ((α.2 + 2 * m.2 / L₂ : ℝ) : ℂ))
  let c2 : ℤ → ℂ := fun n => ((-1 : ℂ) ^ n) *
    ((Real.exp (-Real.pi / (L₁ * L₂) * ((x - y).1 + ((n : ℝ) - 1 / 2) * L₁) ^ 2) : ℝ) : ℂ) *
    Complex.exp (-2 * Real.pi * Complex.I * (((n : ℝ) - 1 / 2 : ℝ) : ℂ) * (((x - y).2 / L₂ : ℝ) : ℂ))
  have hc1_norm : ∀ s : ℤ, ‖c1 s‖ = Real.exp (-Real.pi * (L₁ / L₂) * ((s : ℝ) + (α.1 + 1 / 2 + 2 * m.1 / L₁)) ^ 2) := fun s => by
    dsimp [c1]
    rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le,
      show -2 * Real.pi * Complex.I * (((s : ℝ) + 1 / 2 : ℝ) : ℂ) * ((α.2 + 2 * m.2 / L₂ : ℝ) : ℂ) =
        (((-2 * Real.pi * ((s : ℝ) + 1 / 2) * (α.2 + 2 * m.2 / L₂) : ℝ)) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    congr 2; ring
  have hc2_norm : ∀ n : ℤ, ‖c2 n‖ = Real.exp (-(Real.pi * L₁ / L₂) * ((n : ℝ) + ((x - y).1 / L₁ - 1 / 2)) ^ 2) := fun n => by
    dsimp [c2]
    rw [norm_mul, norm_mul, norm_zpow, norm_neg, norm_one, one_zpow, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le,
      show -2 * Real.pi * Complex.I * (((n : ℝ) - 1 / 2 : ℝ) : ℂ) * (((x.2 - y.2) / L₂ : ℝ) : ℂ) =
        (((-2 * Real.pi * ((n : ℝ) - 1 / 2) * ((x.2 - y.2) / L₂) : ℝ)) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    congr 1; field_simp [hL₁.ne', hL₂.ne']; ring
  have hs1 : Summable (fun s : ℤ => ‖c1 s‖) :=
    (summable_exp_quad_shift_int (by positivity : 0 < Real.pi * (L₁ / L₂))
      (α.1 + 1 / 2 + 2 * m.1 / L₁)).congr fun s => by rw [hc1_norm s]; congr 1; ring
  have hs2 : Summable (fun n : ℤ => ‖c2 n‖) :=
    (summable_exp_quad_shift_int (by positivity : 0 < Real.pi * L₁ / L₂) _).congr fun n => (hc2_norm n).symm
  have hprod_sum : Summable (fun p : ℤ × ℤ => c1 p.1 * c2 p.2) :=
    Summable.of_norm ((hs1.mul_of_nonneg hs2 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).congr fun p => (norm_mul _ _).symm)
  have hprod_F : landauF1 L₁ L₂ m α * landauF2 L₁ L₂ (x - y) = ∑' p : ℤ × ℤ, c1 p.1 * c2 p.2 :=
    tsum_mul_tsum_of_summable_norm hs1 hs2
  have hLHS1 : landauQ2HolModeRect0 L₁ L₂ α x * landauQ2HolModeRect1 L₁ L₂ α y =
      ∑' p : ℤ × ℤ, landauQ2ModeRectTerm L₁ L₂ ⟨0, by decide⟩ p.1 xα * landauQ2ModeRectTerm L₁ L₂ ⟨1, by decide⟩ p.2 yα :=
    tsum_mul_tsum_of_summable_norm (summable_landauQ2ModeRectTerm hL₁ hL₂ ⟨0, by decide⟩ xα).norm
      (summable_landauQ2ModeRectTerm hL₁ hL₂ ⟨1, by decide⟩ yα).norm
  have hLHS2 : landauQ2HolModeRect0 L₁ L₂ α y * landauQ2HolModeRect1 L₁ L₂ α x =
      ∑' p : ℤ × ℤ, landauQ2ModeRectTerm L₁ L₂ ⟨0, by decide⟩ p.1 yα * landauQ2ModeRectTerm L₁ L₂ ⟨1, by decide⟩ p.2 xα :=
    tsum_mul_tsum_of_summable_norm (summable_landauQ2ModeRectTerm hL₁ hL₂ ⟨0, by decide⟩ yα).norm
      (summable_landauQ2ModeRectTerm hL₁ hL₂ ⟨1, by decide⟩ xα).norm
  have heven_match : ∀ k l : ℤ,
      ((landauQ2NormRect L₁ L₂ ^ 2 : ℝ) : ℂ) * (c1 (k + l) * c2 (k - l)) =
        landauQ2ModeRectTerm L₁ L₂ ⟨0, by decide⟩ k xα * landauQ2ModeRectTerm L₁ L₂ ⟨1, by decide⟩ l yα := fun k l => by
    dsimp [c1, c2, landauQ2ModeRectTerm, xα, yα, m]
    have hsign : (-1 : ℂ) ^ (k + l) * (-1 : ℂ) ^ (k - l) = 1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show k + l + (k - l) = 2 * k by ring,
        zpow_mul]; norm_num
    set r1 := Real.exp (-Real.pi * (L₁ / L₂) * (α.1 + ((k + l : ℤ) : ℝ) + 1 / 2 + 2 * ((x.1 + y.1) / 2) / L₁) ^ 2)
    set r2 := Real.exp (-Real.pi / (L₁ * L₂) * ((x.1 - y.1) + (((k - l : ℤ) : ℝ) - 1 / 2) * L₁) ^ 2)
    set e1 := Complex.exp (-2 * Real.pi * Complex.I * ((((k + l : ℤ) : ℝ) + 1 / 2 : ℝ) : ℂ) * ((α.2 + 2 * ((x.2 + y.2) / 2) / L₂ : ℝ) : ℂ))
    set e2 := Complex.exp (-2 * Real.pi * Complex.I * ((((k - l : ℤ) : ℝ) - 1 / 2 : ℝ) : ℂ) * (((x.2 - y.2) / L₂ : ℝ) : ℂ))
    have hexpR : r1 * r2 =
        Real.exp (-2 * Real.pi / (L₁ * L₂) * (x.1 + α.1 * L₁ / 2 + ((k : ℝ) + ((0 : ℕ) : ℝ) / 2) * L₁) ^ 2) *
        Real.exp (-2 * Real.pi / (L₁ * L₂) * (y.1 + α.1 * L₁ / 2 + ((l : ℝ) + ((1 : ℕ) : ℝ) / 2) * L₁) ^ 2) := by
      dsimp only [r1, r2]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; field_simp [hL₁.ne', hL₂.ne']; ring
    have hexpC : e1 * e2 =
        Complex.exp (-Complex.I * ((2 * Real.pi * (2 * (k : ℝ) + ((0 : ℕ) : ℝ)) * (x.2 + α.2 * L₂ / 2) / L₂ : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((2 * Real.pi * (2 * (l : ℝ) + ((1 : ℕ) : ℝ)) * (y.2 + α.2 * L₂ / 2) / L₂ : ℝ) : ℂ)) := by
      dsimp only [e1, e2]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hL₂.ne']; ring
    calc ((landauQ2NormRect L₁ L₂ ^ 2 : ℝ) : ℂ) *
          (((-1 : ℂ) ^ (k + l) * (r1 : ℂ) * e1) * ((-1 : ℂ) ^ (k - l) * (r2 : ℂ) * e2))
        = ((-1 : ℂ) ^ (k + l) * (-1 : ℂ) ^ (k - l)) *
          ((landauQ2NormRect L₁ L₂ ^ 2 * (r1 * r2) : ℝ) : ℂ) * (e1 * e2) := by
          simp only [Complex.ofReal_mul, Complex.ofReal_pow]; ring
      _ = _ := by rw [hsign, one_mul, hexpR, hexpC]; simp only [Complex.ofReal_mul, Complex.ofReal_pow]; ring
  have hodd_match : ∀ k l : ℤ,
      ((landauQ2NormRect L₁ L₂ ^ 2 : ℝ) : ℂ) * (c1 (k + l) * c2 (l - k + 1)) =
        -(landauQ2ModeRectTerm L₁ L₂ ⟨0, by decide⟩ k yα * landauQ2ModeRectTerm L₁ L₂ ⟨1, by decide⟩ l xα) := fun k l => by
    dsimp [c1, c2, landauQ2ModeRectTerm, xα, yα, m]
    have hsign : (-1 : ℂ) ^ (k + l) * (-1 : ℂ) ^ (l - k + 1) = -1 := by
      rw [← zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), show k + l + (l - k + 1) = 2 * l + 1 by ring,
        zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_mul]; norm_num
    set r1 := Real.exp (-Real.pi * (L₁ / L₂) * (α.1 + ((k + l : ℤ) : ℝ) + 1 / 2 + 2 * ((x.1 + y.1) / 2) / L₁) ^ 2)
    set r2 := Real.exp (-Real.pi / (L₁ * L₂) * ((x.1 - y.1) + (((l - k + 1 : ℤ) : ℝ) - 1 / 2) * L₁) ^ 2)
    set e1 := Complex.exp (-2 * Real.pi * Complex.I * ((((k + l : ℤ) : ℝ) + 1 / 2 : ℝ) : ℂ) * ((α.2 + 2 * ((x.2 + y.2) / 2) / L₂ : ℝ) : ℂ))
    set e2 := Complex.exp (-2 * Real.pi * Complex.I * ((((l - k + 1 : ℤ) : ℝ) - 1 / 2 : ℝ) : ℂ) * (((x.2 - y.2) / L₂ : ℝ) : ℂ))
    have hexpR : r1 * r2 =
        Real.exp (-2 * Real.pi / (L₁ * L₂) * (y.1 + α.1 * L₁ / 2 + ((k : ℝ) + ((0 : ℕ) : ℝ) / 2) * L₁) ^ 2) *
        Real.exp (-2 * Real.pi / (L₁ * L₂) * (x.1 + α.1 * L₁ / 2 + ((l : ℝ) + ((1 : ℕ) : ℝ) / 2) * L₁) ^ 2) := by
      dsimp only [r1, r2]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; push_cast; field_simp [hL₁.ne', hL₂.ne']; ring
    have hexpC : e1 * e2 =
        Complex.exp (-Complex.I * ((2 * Real.pi * (2 * (k : ℝ) + ((0 : ℕ) : ℝ)) * (y.2 + α.2 * L₂ / 2) / L₂ : ℝ) : ℂ)) *
        Complex.exp (-Complex.I * ((2 * Real.pi * (2 * (l : ℝ) + ((1 : ℕ) : ℝ)) * (x.2 + α.2 * L₂ / 2) / L₂ : ℝ) : ℂ)) := by
      dsimp only [e1, e2]; rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; field_simp [Complex.ofReal_ne_zero.mpr hL₂.ne']; ring
    calc ((landauQ2NormRect L₁ L₂ ^ 2 : ℝ) : ℂ) *
          (((-1 : ℂ) ^ (k + l) * (r1 : ℂ) * e1) * ((-1 : ℂ) ^ (l - k + 1) * (r2 : ℂ) * e2))
        = ((-1 : ℂ) ^ (k + l) * (-1 : ℂ) ^ (l - k + 1)) *
          ((landauQ2NormRect L₁ L₂ ^ 2 * (r1 * r2) : ℝ) : ℂ) * (e1 * e2) := by
          simp only [Complex.ofReal_mul, Complex.ofReal_pow]; ring
      _ = _ := by rw [hsign, hexpR, hexpC]; simp only [Complex.ofReal_mul, Complex.ofReal_pow]; ring
  let g : ℤ × ℤ → ℂ := fun p => ((landauQ2NormRect L₁ L₂ ^ 2 : ℝ) : ℂ) * (c1 p.1 * c2 p.2)
  have hg_sum : Summable g := hprod_sum.mul_left _
  let S_even : Set (ℤ × ℤ) := {p | Even (p.1 + p.2)}
  have hsplit_g : (∑' p : ℤ × ℤ, g p) = (∑' p : S_even, g p.1) + (∑' p : (S_evenᶜ : Set (ℤ × ℤ)), g p.1) := by
    have hsE : Summable (S_even.indicator g) := hg_sum.indicator S_even
    have hsO : Summable (S_evenᶜ.indicator g) := hg_sum.indicator S_evenᶜ
    rw [tsum_subtype S_even g, tsum_subtype S_evenᶜ g, ← hsE.tsum_add hsO]
    refine tsum_congr fun p => ?_
    by_cases hp : p ∈ S_even
    · simp [Set.indicator_of_mem hp, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hp)]
    · simp [Set.indicator_of_notMem hp, Set.indicator_of_mem (Set.mem_compl hp)]
  let eEven : ℤ × ℤ ≃ S_even :=
    { toFun := fun p => ⟨(p.1 + p.2, p.1 - p.2), ⟨p.1, by ring⟩⟩
      invFun := fun q => ((q.1.1 + q.1.2) / 2, (q.1.1 - q.1.2) / 2)
      left_inv := fun ⟨k, l⟩ => by ext <;> dsimp <;> omega
      right_inv := fun ⟨⟨s, n⟩, ⟨r, hr⟩⟩ => by ext <;> dsimp <;> omega }
  let eOdd : ℤ × ℤ ≃ (S_evenᶜ : Set (ℤ × ℤ)) :=
    { toFun := fun p => ⟨(p.1 + p.2, p.2 - p.1 + 1), by
        show ¬ Even ((p.1 + p.2) + (p.2 - p.1 + 1))
        rintro ⟨r, hr⟩; omega⟩
      invFun := fun q => ((q.1.1 + 1 - q.1.2) / 2, (q.1.1 - 1 + q.1.2) / 2)
      left_inv := fun ⟨k, l⟩ => by ext <;> dsimp <;> omega
      right_inv := fun ⟨⟨s, n⟩, hne⟩ => by
        have hodd : (s + n) % 2 = 1 := by
          by_contra h; apply hne
          refine ⟨(s + n) / 2, ?_⟩; omega
        ext <;> dsimp <;> omega }
  rw [mul_assoc, hprod_F, ← tsum_mul_left]
  change _ = ∑' p : ℤ × ℤ, g p
  rw [hsplit_g, ← eEven.tsum_eq, ← eOdd.tsum_eq, hLHS1, hLHS2, sub_eq_add_neg, ← tsum_neg]
  congr 1
  · exact (tsum_congr fun ⟨k, l⟩ => heven_match k l).symm
  · exact (tsum_congr fun ⟨k, l⟩ => hodd_match k l).symm

private lemma norm_sq_landauF1_eq_detFlat {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (m α : ℝ × ℝ) :
    ‖landauF1 L₁ L₂ m α‖ ^ 2 =
      dedekindEtaRect (L₁ / L₂) ^ 2 * detFlat L₂ L₁ (2 * m.1 / L₁, -2 * m.2 / L₂) (α.1, -α.2) := by
  have hρ' : 0 < L₁ / L₂ := div_pos hL₁ hL₂
  set β₁ : ℝ := 2 * m.1 / L₁ + α.1
  set β₂ : ℝ := -2 * m.2 / L₂ + (-α.2)
  have hF1_eq : landauF1 L₁ L₂ m α =
      Complex.I * ((Real.exp (-Real.pi * (L₁ / L₂) * β₁ ^ 2) : ℝ) : ℂ) *
        jacobiTheta1Rect (L₁ / L₂) ((β₂ : ℂ) + Complex.I * ((L₁ / L₂ : ℝ) : ℂ) * (β₁ : ℂ)) := by
    rw [jacobiTheta1Rect_eq_tsum hρ', ← mul_assoc, mul_right_comm Complex.I _ (-Complex.I),
      show Complex.I * -Complex.I = 1 by rw [mul_neg, Complex.I_mul_I, neg_neg], one_mul,
      ← tsum_mul_left]
    unfold landauF1
    refine tsum_congr fun s => ?_
    rw [Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_exp]
    have harg : -Real.pi * (L₁ / L₂) * (α.1 + (s : ℝ) + 1 / 2 + 2 * m.1 / L₁) ^ 2 =
        -Real.pi * (L₁ / L₂) * β₁ ^ 2 + -Real.pi * (L₁ / L₂) * ((s : ℝ) + 1 / 2) ^ 2 +
          -2 * Real.pi * (L₁ / L₂) * ((s : ℝ) + 1 / 2) * β₁ := by dsimp [β₁]; ring
    calc (-1 : ℂ) ^ s * Complex.exp ((-Real.pi * (L₁ / L₂) * (α.1 + (s : ℝ) + 1 / 2 + 2 * m.1 / L₁) ^ 2 : ℝ) : ℂ) *
          Complex.exp (-2 * Real.pi * Complex.I * (((s : ℝ) + 1 / 2 : ℝ) : ℂ) * ((α.2 + 2 * m.2 / L₂ : ℝ) : ℂ))
        = (-1 : ℂ) ^ s * Complex.exp (((-Real.pi * (L₁ / L₂) * (α.1 + (s : ℝ) + 1 / 2 + 2 * m.1 / L₁) ^ 2 : ℝ) : ℂ) +
            -2 * Real.pi * Complex.I * (((s : ℝ) + 1 / 2 : ℝ) : ℂ) * ((α.2 + 2 * m.2 / L₂ : ℝ) : ℂ)) := by
          rw [mul_assoc, Complex.exp_add]
      _ = Complex.exp ((-Real.pi * (L₁ / L₂) * β₁ ^ 2 : ℝ) : ℂ) *
            ((-1 : ℂ) ^ s * Complex.exp ((-Real.pi * (L₁ / L₂) * ((s : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((s : ℝ) + 1 / 2 : ℝ) : ℂ) *
                ((β₂ : ℂ) + Complex.I * ((L₁ / L₂ : ℝ) : ℂ) * (β₁ : ℂ)))) := by
          rw [mul_left_comm (Complex.exp _), ← mul_assoc, mul_assoc ((-1 : ℂ) ^ s),
            ← Complex.exp_add, mul_assoc ((-1 : ℂ) ^ s), ← Complex.exp_add]
          congr 2; rw [harg]; dsimp [β₂]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hη : dedekindEtaRect (L₁ / L₂) ≠ 0 := (dedekindEtaRect_pos hρ').ne'
  rw [hF1_eq, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
  dsimp only [detFlat]
  rw [norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg (dedekindEtaRect_pos hρ').le]
  have h2 : ((2 : ℕ) : ℝ) * (-Real.pi * (L₁ / L₂) * β₁ ^ 2) = -2 * Real.pi * (L₁ / L₂) * β₁ ^ 2 := by
    push_cast; ring
  rw [h2]; dsimp only [β₁, β₂]
  field_simp [hη]

private lemma norm_sq_landauF2_eq_detFlat {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (d : ℝ × ℝ) :
    ‖landauF2 L₁ L₂ d‖ ^ 2 =
      (L₂ / L₁) * dedekindEtaRect (L₂ / L₁) ^ 2 * detFlat L₁ L₂ (0, 0) (d.2 / L₂, d.1 / L₁) := by
  have hρ' : 0 < L₁ / L₂ := div_pos hL₁ hL₂
  set β₁ : ℝ := d.1 / L₁
  set β₂ : ℝ := -d.2 / L₂
  have hF2_eq : landauF2 L₁ L₂ d =
      (-Complex.I) * ((Real.exp (-Real.pi * (L₁ / L₂) * β₁ ^ 2) : ℝ) : ℂ) *
        jacobiTheta1Rect (L₁ / L₂) ((β₂ : ℂ) + Complex.I * ((L₁ / L₂ : ℝ) : ℂ) * (β₁ : ℂ)) := by
    rw [jacobiTheta1Rect_eq_tsum hρ', ← mul_assoc, mul_right_comm (-Complex.I) _ (-Complex.I),
      show (-Complex.I) * (-Complex.I) = -1 by rw [neg_mul_neg, Complex.I_mul_I],
      neg_one_mul, neg_mul, ← tsum_mul_left, ← tsum_neg]
    unfold landauF2
    rw [← (Equiv.addRight (1 : ℤ)).tsum_eq]
    refine tsum_congr fun k => ?_
    change ((-1 : ℂ) ^ (k + 1)) *
        ((Real.exp (-Real.pi / (L₁ * L₂) * (d.1 + (((k + 1 : ℤ) : ℝ) - 1 / 2) * L₁) ^ 2) : ℝ) : ℂ) *
        Complex.exp (-2 * Real.pi * Complex.I * ((((k + 1 : ℤ) : ℝ) - 1 / 2 : ℝ) : ℂ) * ((d.2 / L₂ : ℝ) : ℂ)) = _
    have hsign : (-1 : ℂ) ^ (k + 1) = -((-1 : ℂ) ^ k) := by
      rw [zpow_add₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_one]; ring
    rw [hsign, Complex.ofReal_exp, Complex.ofReal_exp, Complex.ofReal_exp]
    have hquad : -Real.pi / (L₁ * L₂) * (d.1 + (((k + 1 : ℤ) : ℝ) - 1 / 2) * L₁) ^ 2 =
        -Real.pi * (L₁ / L₂) * β₁ ^ 2 + -Real.pi * (L₁ / L₂) * ((k : ℝ) + 1 / 2) ^ 2 +
          -2 * Real.pi * (L₁ / L₂) * ((k : ℝ) + 1 / 2) * β₁ := by
      dsimp [β₁]; push_cast; field_simp [hL₁.ne', hL₂.ne']; ring
    calc (-((-1 : ℂ) ^ k)) * Complex.exp _ * Complex.exp _
        = -(((-1 : ℂ) ^ k) * Complex.exp (((-Real.pi / (L₁ * L₂) * (d.1 + (((k + 1 : ℤ) : ℝ) - 1 / 2) * L₁) ^ 2 : ℝ) : ℂ) +
            -2 * Real.pi * Complex.I * ((((k + 1 : ℤ) : ℝ) - 1 / 2 : ℝ) : ℂ) * ((d.2 / L₂ : ℝ) : ℂ))) := by
          rw [mul_assoc, Complex.exp_add]; ring
      _ = -(Complex.exp ((-Real.pi * (L₁ / L₂) * β₁ ^ 2 : ℝ) : ℂ) *
            ((-1 : ℂ) ^ k * Complex.exp ((-Real.pi * (L₁ / L₂) * ((k : ℝ) + 1 / 2) ^ 2 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (((k : ℝ) + 1 / 2 : ℝ) : ℂ) *
                ((β₂ : ℂ) + Complex.I * ((L₁ / L₂ : ℝ) : ℂ) * (β₁ : ℂ))))) := by
          congr 1
          rw [mul_left_comm (Complex.exp _), ← mul_assoc, mul_assoc ((-1 : ℂ) ^ k),
            ← Complex.exp_add, mul_assoc ((-1 : ℂ) ^ k), ← Complex.exp_add]
          congr 2; rw [hquad]; dsimp [β₂]; push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hη : dedekindEtaRect (L₁ / L₂) ≠ 0 := (dedekindEtaRect_pos hρ').ne'
  rw [hF2_eq, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le, mul_pow, ← Real.exp_nat_mul]
  have hstep : Real.exp (((2 : ℕ) : ℝ) * (-Real.pi * (L₁ / L₂) * β₁ ^ 2)) *
        ‖jacobiTheta1Rect (L₁ / L₂) ((β₂ : ℂ) + Complex.I * ((L₁ / L₂ : ℝ) : ℂ) * (β₁ : ℂ))‖ ^ 2 =
      dedekindEtaRect (L₁ / L₂) ^ 2 * detFlat L₂ L₁ (0, 0) (β₁, β₂) := by
    have h2 : ((2 : ℕ) : ℝ) * (-Real.pi * (L₁ / L₂) * β₁ ^ 2) = -2 * Real.pi * (L₁ / L₂) * β₁ ^ 2 := by
      push_cast; ring
    rw [h2]
    dsimp only [detFlat]
    rw [zero_add, zero_add, norm_div, div_pow, Complex.norm_real,
      Real.norm_of_nonneg (dedekindEtaRect_pos hρ').le]
    field_simp [hη]
  rw [hstep, dedekindEtaRect_inv_sq hL₁ hL₂, detFlat_modular_S_invariance hL₂ hL₁]
  dsimp only [β₁, β₂]
  rw [show -d.2 / L₂ = -(d.2 / L₂) by ring, detFlat_neg_fst hL₁ hL₂]

/-- **Exact Closed-Form Evaluation of the Flat-Holonomy-Averaged `Q = +2` Slater Determinant:**
for EVERY `L₁, L₂ > 0` and EVERY `x, y ∈ ℝ²`:
`slaterDet2Avg (landauQ2HolModeRect0 L₁ L₂) (landauQ2HolModeRect1 L₁ L₂) x y =
  (4 / (L₁ L₂³)) · √(L₂ / (2 L₁)) · (L₂ / L₁) · η(i L₂ / L₁)² · detFlat(L₁, L₂, (0, 0), ((x-y)₂/L₂, (x-y)₁/L₁))`. -/
theorem slaterDet2Avg_landauQ2HolRect_eq_detFlat {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (x y : ℝ × ℝ) :
    slaterDet2Avg (landauQ2HolModeRect0 L₁ L₂) (landauQ2HolModeRect1 L₁ L₂) x y =
      (4 / (L₁ * L₂ ^ 3)) * Real.sqrt (L₂ / (2 * L₁)) *
        ((L₂ / L₁) * dedekindEtaRect (L₂ / L₁) ^ 2 *
          detFlat L₁ L₂ (0, 0) ((x - y).2 / L₂, (x - y).1 / L₁)) := by
  set m : ℝ × ℝ := ((x.1 + y.1) / 2, (x.2 + y.2) / 2)
  have hnorm4 : landauQ2NormRect L₁ L₂ ^ 4 = 4 / (L₁ * L₂ ^ 3) := by
    unfold landauQ2NormRect
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]; norm_num
  have hpt : ∀ α : ℝ × ℝ,
      slaterDet2 (landauQ2HolModeRect0 L₁ L₂ α) (landauQ2HolModeRect1 L₁ L₂ α) x y =
      (4 / (L₁ * L₂ ^ 3) * ‖landauF2 L₁ L₂ (x - y)‖ ^ 2 * dedekindEtaRect (L₁ / L₂) ^ 2) *
        detFlat L₂ L₁ (2 * m.1 / L₁, -2 * m.2 / L₂) (α.1, -α.2) := fun α => by
    unfold slaterDet2
    rw [slaterDet2_landauQ2HolRect_factor hL₁ hL₂ α x y, norm_mul, norm_mul, mul_pow, mul_pow,
      Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), ← pow_mul, hnorm4,
      norm_sq_landauF1_eq_detFlat hL₁ hL₂ m α]
    ring
  unfold slaterDet2Avg
  simp_rw [hpt, integral_const_mul]
  have hint_det : ∫ α in Phi42D.unitSquare, detFlat L₂ L₁ (2 * m.1 / L₁, -2 * m.2 / L₂) (α.1, -α.2) =
      flatPartitionRect L₂ L₁ := by
    have hcont : Continuous (fun α : ℝ × ℝ => detFlat L₂ L₁ (2 * m.1 / L₁, -2 * m.2 / L₂) (α.1, -α.2)) :=
      (continuous_detFlat hL₂ hL₁ _).comp (continuous_fst.prodMk continuous_snd.neg)
    have hio : IntegrableOn (fun α : ℝ × ℝ => detFlat L₂ L₁ (2 * m.1 / L₁, -2 * m.2 / L₂) (α.1, -α.2))
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) (volume.prod volume) :=
      hcont.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    rw [Phi42D.unitSquare, Measure.volume_eq_prod, setIntegral_prod _ hio]
    simp_rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
    have hflip : ∀ α₁ : ℝ,
        ∫ α₂ in (0 : ℝ)..1, detFlat L₂ L₁ (2 * m.1 / L₁, -2 * m.2 / L₂) (α₁, -α₂) =
        ∫ α₂ in (0 : ℝ)..1, detFlat L₂ L₁ (2 * m.1 / L₁, -2 * m.2 / L₂) (α₁, α₂) := fun α₁ => by
      have h1 := intervalIntegral.integral_comp_sub_left
        (fun u : ℝ => detFlat L₂ L₁ (2 * m.1 / L₁, -2 * m.2 / L₂) (α₁, u)) (1 : ℝ) (a := 0) (b := 1)
      rw [sub_zero, sub_self] at h1
      have hper : ∀ α₂ : ℝ, detFlat L₂ L₁ (2 * m.1 / L₁, -2 * m.2 / L₂) (α₁, 1 - α₂) =
          detFlat L₂ L₁ (2 * m.1 / L₁, -2 * m.2 / L₂) (α₁, -α₂) := fun α₂ => by
        rw [show (1 - α₂ : ℝ) = -α₂ + 1 by ring, (detFlat_periodic hL₂ hL₁ _ (α₁, -α₂)).2]
      simp_rw [← hper]; exact h1
    simp_rw [hflip]
    exact integral_detFlat_unitSquare hL₂ hL₁ (2 * m.1 / L₁, -2 * m.2 / L₂)
  rw [hint_det, norm_sq_landauF2_eq_detFlat hL₁ hL₂ (x - y)]
  unfold flatPartitionRect
  have hη_ne : dedekindEtaRect (L₁ / L₂) ^ 2 ≠ 0 := (sq_pos_of_pos (dedekindEtaRect_pos (div_pos hL₁ hL₂))).ne'
  have hsqrt : (Real.sqrt (2 * (L₁ / L₂)))⁻¹ = Real.sqrt (L₂ / (2 * L₁)) := by
    rw [← Real.sqrt_inv]; congr 1; field_simp [hL₁.ne', hL₂.ne']
  calc 4 / (L₁ * L₂ ^ 3) *
        ((L₂ / L₁) * dedekindEtaRect (L₂ / L₁) ^ 2 * detFlat L₁ L₂ (0, 0) ((x - y).2 / L₂, (x - y).1 / L₁)) *
        dedekindEtaRect (L₁ / L₂) ^ 2 * (1 / (Real.sqrt (2 * (L₁ / L₂)) * dedekindEtaRect (L₁ / L₂) ^ 2))
      = (4 / (L₁ * L₂ ^ 3)) * (Real.sqrt (2 * (L₁ / L₂)))⁻¹ *
        ((L₂ / L₁) * dedekindEtaRect (L₂ / L₁) ^ 2 * detFlat L₁ L₂ (0, 0) ((x - y).2 / L₂, (x - y).1 / L₁)) *
        (dedekindEtaRect (L₁ / L₂) ^ 2 / dedekindEtaRect (L₁ / L₂) ^ 2) := by ring
    _ = _ := by rw [div_self hη_ne, mul_one, hsqrt]

/-! ### 3. Exact Finite-Volume Sachs–Wipf Formula & Infinite-Volume Limit of `Q = +2` Correlator -/

/-- **Exact Finite-Volume Sachs–Wipf Factorization of the `Q = +2` Two-Point Density:**
for EVERY `L₁, L₂ > 0`, `e ≠ 0`, and `x, y ∈ ℝ²` with `x - y ∉ L₁ ℤ × L₂ ℤ`,
`chiralTwoPtDensity L₁ L₂ e (landauQ2HolModeRect0 L₁ L₂) (landauQ2HolModeRect1 L₁ L₂) x y =
  (chiralCondDensity L₁ L₂ e)² · exp(-4π G_{m_γ}^{T²}(L₁, L₂; x - y))`. -/
theorem chiralTwoPtDensity_landauQ2HolRect_eq {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) {x y : ℝ × ℝ} (hd : NotInTorusLattice L₁ L₂ (x - y)) :
    chiralTwoPtDensity L₁ L₂ e (landauQ2HolModeRect0 L₁ L₂) (landauQ2HolModeRect1 L₁ L₂) x y =
      chiralCondDensity L₁ L₂ e ^ 2 *
        Real.exp (-4 * Real.pi * torusMassiveGreen L₁ L₂ (schwingerMass e) (x - y)) := by
  unfold chiralTwoPtDensity fluxMaxwellActionRect primedDetZeta flatPartitionRect
  rw [slaterDet2Avg_landauQ2HolRect_eq_detFlat hL₁ hL₂ x y,
    chiralCondDensity_eq_sachs_wipf hL₁ hL₂ e,
    mul_add, Real.exp_add, four_mul_sq_mul_oscGreen_decomp hL₁ hL₂ he hd,
    ← exp_neg_four_pi_torusMasslessGreen hL₁ hL₂ hd]
  have hdet2 : ((L₁ * L₂) / (2 * ((2 : ℤ).natAbs : ℝ))) ^ (((2 : ℤ).natAbs : ℝ) / 2) = L₁ * L₂ / 4 := by
    norm_num
  rw [hdet2]
  have hsqrt_prod : Real.sqrt (L₂ / (2 * L₁)) * Real.sqrt (2 * (L₂ / L₁)) = L₂ / L₁ := by
    rw [← Real.sqrt_mul (by positivity)]
    have hp : L₂ / (2 * L₁) * (2 * (L₂ / L₁)) = (L₂ / L₁) ^ 2 := by field_simp [hL₁.ne']
    rw [hp, Real.sqrt_sq (div_pos hL₂ hL₁).le]
  have hcancel_G0 : Real.exp (-4 * Real.pi * torusMasslessGreen L₁ L₂ (x - y)) *
      Real.exp (4 * Real.pi * torusMasslessGreen L₁ L₂ (x - y)) = 1 := by
    rw [← Real.exp_add]; simp
  have hexp_G : Real.exp (4 * Real.pi * torusMasslessGreen L₁ L₂ (x - y) -
        4 * Real.pi * torusMassiveGreen L₁ L₂ (schwingerMass e) (x - y) +
        4 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂))) =
      Real.exp (4 * Real.pi * torusMasslessGreen L₁ L₂ (x - y)) *
      Real.exp (-4 * Real.pi * torusMassiveGreen L₁ L₂ (schwingerMass e) (x - y)) *
      Real.exp (4 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂))) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have hact : Real.exp (-(2 * Real.pi ^ 2 * ((2 : ℤ) : ℝ) ^ 2 / (e ^ 2 * (L₁ * L₂)))) *
      Real.exp (4 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂))) =
      Real.exp (-2 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂))) ^ 2 := by
    rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hK : Real.exp (4 * e ^ 2 * oscPointVar L₁ L₂ e) =
      Real.exp (2 * e ^ 2 * oscPointVar L₁ L₂ e) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [hexp_G, one_div, div_inv_eq_mul]
  calc Real.exp (-(2 * Real.pi ^ 2 * ((2 : ℤ) : ℝ) ^ 2 / (e ^ 2 * (L₁ * L₂)))) * (L₁ * L₂ / 4) *
        (4 / (L₁ * L₂ ^ 3) * Real.sqrt (L₂ / (2 * L₁)) *
          (L₂ / L₁ * dedekindEtaRect (L₂ / L₁) ^ 2 * Real.exp (-4 * Real.pi * torusMasslessGreen L₁ L₂ (x - y)))) *
        (Real.exp (4 * e ^ 2 * oscPointVar L₁ L₂ e) *
          (Real.exp (4 * Real.pi * torusMasslessGreen L₁ L₂ (x - y)) *
            Real.exp (-4 * Real.pi * torusMassiveGreen L₁ L₂ (schwingerMass e) (x - y)) *
            Real.exp (4 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂))))) *
        (Real.sqrt (2 * (L₂ / L₁)) * dedekindEtaRect (L₂ / L₁) ^ 2)
      = (Real.exp (-(2 * Real.pi ^ 2 * ((2 : ℤ) : ℝ) ^ 2 / (e ^ 2 * (L₁ * L₂)))) *
          Real.exp (4 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂)))) *
        (Real.exp (-4 * Real.pi * torusMasslessGreen L₁ L₂ (x - y)) *
          Real.exp (4 * Real.pi * torusMasslessGreen L₁ L₂ (x - y))) *
        ((Real.sqrt (L₂ / (2 * L₁)) * Real.sqrt (2 * (L₂ / L₁))) *
          ((L₁ * L₂ / 4) * (4 / (L₁ * L₂ ^ 3)) * (L₂ / L₁)) *
          dedekindEtaRect (L₂ / L₁) ^ 4) *
        Real.exp (4 * e ^ 2 * oscPointVar L₁ L₂ e) *
        Real.exp (-4 * Real.pi * torusMassiveGreen L₁ L₂ (schwingerMass e) (x - y)) := by ring
    _ = (Real.exp (-2 * Real.pi ^ 2 / (e ^ 2 * (L₁ * L₂))) *
          (dedekindEtaRect (L₂ / L₁) ^ 2 / L₁) * Real.exp (2 * e ^ 2 * oscPointVar L₁ L₂ e)) ^ 2 *
        Real.exp (-4 * Real.pi * torusMassiveGreen L₁ L₂ (schwingerMass e) (x - y)) := by
        rw [hact, hcancel_G0, hsqrt_prod, hK, mul_one]
        field_simp [hL₁.ne', hL₂.ne']

/-- **Exact Infinite-Volume Limit of the `Q = +2` Two-Point Density (`m_f = 0` first, then `s → ∞`):**
for EVERY `L₁, L₂ > 0`, `e ≠ 0`, and fixed distinct points `x ≠ y`:
`chiralTwoPtDensity (s L₁) (s L₂) e (landauQ2HolModeRect0 (s L₁) (s L₂)) (landauQ2HolModeRect1 (s L₁) (s L₂)) x y
  → (m_γ e^γ / (4π))² · exp(-4π Δ_{m_γ}(x - y))`. -/
theorem tendsto_chiralTwoPtDensity_atTop {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) {x y : ℝ × ℝ} (hxy : x ≠ y) :
    Tendsto (fun s : ℝ =>
        chiralTwoPtDensity (s * L₁) (s * L₂) e
          (landauQ2HolModeRect0 (s * L₁) (s * L₂)) (landauQ2HolModeRect1 (s * L₁) (s * L₂)) x y)
      atTop
      (nhds (infiniteVolumeChiralCondensate e ^ 2 *
        Real.exp (-4 * Real.pi * yukawaGreen2D (schwingerMass e) (x - y)))) := by
  have hd : x - y ≠ (0, 0) := sub_ne_zero.mpr hxy
  have hLmin : 0 < min L₁ L₂ := lt_min hL₁ hL₂
  set s₀ : ℝ := max 1 (2 * (|(x - y).1| + |(x - y).2|) / min L₁ L₂ + 1)
  have hev : ∀ᶠ s : ℝ in atTop,
      chiralTwoPtDensity (s * L₁) (s * L₂) e
          (landauQ2HolModeRect0 (s * L₁) (s * L₂)) (landauQ2HolModeRect1 (s * L₁) (s * L₂)) x y =
        chiralCondDensity (s * L₁) (s * L₂) e ^ 2 *
          Real.exp (-4 * Real.pi * torusMassiveGreen (s * L₁) (s * L₂) (schwingerMass e) (x - y)) := by
    filter_upwards [eventually_ge_atTop s₀] with s hs
    have hs_pos : 0 < s := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hs)
    have hlat : NotInTorusLattice (s * L₁) (s * L₂) (x - y) := by
      refine notInTorusLattice_of_ne_zero_large hL₁ hL₂ hd ?_
      have h1 : 2 * (|(x - y).1| + |(x - y).2|) / min L₁ L₂ + 1 ≤ s := le_trans (le_max_right _ _) hs
      have hmul := mul_le_mul_of_nonneg_right h1 hLmin.le
      rw [add_mul, div_mul_cancel₀ _ hLmin.ne', one_mul] at hmul; linarith
    exact chiralTwoPtDensity_landauQ2HolRect_eq (mul_pos hs_pos hL₁) (mul_pos hs_pos hL₂) he hlat
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  have hcond := (tendsto_chiralCondDensity_atTop hL₁ hL₂ he).pow 2
  have hgreen := Real.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_torusMassiveGreen_atTop hL₁ hL₂ (schwingerMass_pos he) hd).const_mul (-4 * Real.pi))
  exact hcond.mul hgreen

/-- **Exact Infinite-Volume Limit of the Full `θ`-Vacuum `Q = +2` Two-Point Correlator
`⟨(ψ̄_L ψ_R)(x) (ψ̄_L ψ_R)(y)⟩_θ` (`m_f = 0` first, then `s → ∞`):**
for EVERY `L₁, L₂ > 0`, `e ≠ 0`, `θ ∈ ℝ`, and fixed distinct `x ≠ y`:
`qed2ChiralTwoPtPlus (s L₁) (s L₂) e θ (landauQ2HolModeRect0 (s L₁) (s L₂)) (landauQ2HolModeRect1 (s L₁) (s L₂)) x y
  → (e^{iθ} m_γ e^γ / (4π))² · exp(-4π Δ_{m_γ}(x - y))`. -/
theorem tendsto_qed2ChiralTwoPtPlus_atTop {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) (θ : ℝ) {x y : ℝ × ℝ} (hxy : x ≠ y) :
    Tendsto (fun s : ℝ =>
        qed2ChiralTwoPtPlus (s * L₁) (s * L₂) e θ
          (landauQ2HolModeRect0 (s * L₁) (s * L₂)) (landauQ2HolModeRect1 (s * L₁) (s * L₂)) x y)
      atTop
      (nhds ((Complex.exp (Complex.I * (θ : ℂ)) * (infiniteVolumeChiralCondensate e : ℂ)) ^ 2 *
        ((Real.exp (-4 * Real.pi * yukawaGreen2D (schwingerMass e) (x - y)) : ℝ) : ℂ))) := by
  have hev : ∀ᶠ s : ℝ in atTop,
      qed2ChiralTwoPtPlus (s * L₁) (s * L₂) e θ
          (landauQ2HolModeRect0 (s * L₁) (s * L₂)) (landauQ2HolModeRect1 (s * L₁) (s * L₂)) x y =
        Complex.exp (2 * Complex.I * (θ : ℂ)) *
          ((chiralTwoPtDensity (s * L₁) (s * L₂) e
            (landauQ2HolModeRect0 (s * L₁) (s * L₂)) (landauQ2HolModeRect1 (s * L₁) (s * L₂)) x y : ℝ) : ℂ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact (qed2ChiralTwoPtPlus_landauQ2HolRect (mul_pos hs hL₁) (mul_pos hs hL₂) e θ x y).2.2.1
  refine Tendsto.congr' (EventuallyEq.symm hev) ?_
  have hreal := tendsto_chiralTwoPtDensity_atTop hL₁ hL₂ he hxy
  have hlim := (Complex.continuous_ofReal.continuousAt.tendsto.comp hreal).const_mul
    (Complex.exp (2 * Complex.I * (θ : ℂ)))
  have hval : Complex.exp (2 * Complex.I * (θ : ℂ)) *
      ((infiniteVolumeChiralCondensate e ^ 2 *
        Real.exp (-4 * Real.pi * yukawaGreen2D (schwingerMass e) (x - y)) : ℝ) : ℂ) =
      (Complex.exp (Complex.I * (θ : ℂ)) * (infiniteVolumeChiralCondensate e : ℂ)) ^ 2 *
        ((Real.exp (-4 * Real.pi * yukawaGreen2D (schwingerMass e) (x - y)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_mul, Complex.ofReal_pow, mul_pow, ← Complex.exp_nat_mul]
    have h2 : ((2 : ℕ) : ℂ) * (Complex.I * (θ : ℂ)) = 2 * Complex.I * (θ : ℂ) := by push_cast; ring
    rw [h2]; ring
  rwa [hval] at hlim

end

end SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization
