/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Geometry.DriverBrownianBase

/-!
# Driver's Multi-Time Finite-Dimensional Brownian Distributions on `SU(2)` and Axial-Gauge Factorization

Builds on `YangMills2DDriverBrownianBase` to establish Driver's (1989) multi-time finite-dimensional
Brownian distributions on `SU(2)` and their axial-gauge white-noise factorization in 2D continuum
`SU(2)` Yang–Mills theory:

1. **Multi-time finite-dimensional distributions (`su2BrownianFDD`):**
   for any finite time grid parameterized by positive increments `Δt : Fin m → ℝ`, defines Driver's
   `m`-time Brownian density `∏ i, K_{Δt_i}(U_{i-1}⁻¹ U_i)` against `Measure.pi (fun _ => su2HaarMeasure)`.
2. **Exact independent stationary multiplicative increments (axial-gauge white-noise factorization):**
   proves that `U_i = X_0 ⋯ X_i` preserves product Haar measure (`integral_pi_su2PathFromIncrements`),
   transforms `su2BrownianFDD` to independent heat-kernel increments (`su2BrownianFDD_eq_increments`,
   `su2BrownianFDD_increments_independent`), and gives unit normalization (`su2BrownianFDD_one`).
3. **Exact Kolmogorov marginal consistency:**
   proves intermediate-time Chapman–Kolmogorov merging (`su2BrownianFDD_kolmogorov_marginal`) and
   final-time marginalization (`su2BrownianFDD_kolmogorov_marginal_last`).
4. **Exact multi-time character correlations and master summary:**
   proves `E[χ_j(U_a⁻¹ U_b)] = (j + 1) exp(-(t_b - t_a) C₂(j/2))` (`su2BrownianFDD_char_increment`),
   `E[χ_j(U_b)] = (j + 1) exp(-t_b C₂(j/2))` (`su2BrownianFDD_char_single`), and packages all results
   in `yang_mills_2d_driver_brownian_master`.
-/

namespace EverythingIsALie.YangMills2D.DriverBrownian
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SU2Temporal
open EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion
open EverythingIsALie.YangMills2D.SU2 MeasureTheory Filter Topology
open YangMills2DHolonomyMeasure (snocSU2 continuous_snocSU2 snocSU2_castSucc snocSU2_last
  integral_pi_fin_succ_last integral_heatKernel_mul_char_shift)
noncomputable section

/-! ### 1. Path Increments, Cumulative Products, and Multi-Time Brownian Expectations -/

/-- Previous group element along a discrete-time `SU(2)` path starting at `1`:
`su2PathPrev U 0 = 1` and `su2PathPrev U (i + 1) = U i`. -/
def su2PathPrev {m : ℕ} (U : Fin m → CompactSU 2) (i : Fin m) : CompactSU 2 :=
  if h : i.1 = 0 then 1 else U ⟨i.1 - 1, by omega⟩

/-- Multiplicative increment `X_i = U_{i-1}⁻¹ * U_i` along a discrete-time `SU(2)` path
starting at `U_{-1} = 1`. -/
def su2PathIncrement {m : ℕ} (U : Fin m → CompactSU 2) (i : Fin m) : CompactSU 2 :=
  (su2PathPrev U i)⁻¹ * U i

/-- Cumulative left-to-right product of the first `k` multiplicative increments. -/
def su2PrefixProd {m : ℕ} (X : Fin m → CompactSU 2) : (k : ℕ) → k ≤ m → CompactSU 2
  | 0, _ => 1
  | k + 1, hk => su2PrefixProd X k (Nat.le_of_succ_le hk) * X ⟨k, hk⟩

/-- Reconstruct path positions `U_i = X_0 * X_1 * ⋯ * X_i` from multiplicative increments `X`. -/
def su2PathFromIncrements {m : ℕ} (X : Fin m → CompactSU 2) (i : Fin m) : CompactSU 2 :=
  su2PrefixProd X (i.1 + 1) i.2

/-- Product of increments `X_{k₁} * ⋯ * X_{k₂ - 1}` over `[k₁, k₂)`. -/
def su2RangeProd {m : ℕ} (X : Fin m → CompactSU 2) (k₁ : ℕ) : (k₂ : ℕ) → k₂ ≤ m → CompactSU 2
  | 0, _ => 1
  | k + 1, hk => if k₁ ≤ k then su2RangeProd X k₁ k (Nat.le_of_succ_le hk) * X ⟨k, hk⟩ else 1

/-- Cumulative grid time `t_i = ∑_{r ≤ i} Δt_r` for time-increment vector `Δt`. -/
def su2GridTime {m : ℕ} (Δt : Fin m → ℝ) (i : Fin m) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin m => r ≤ i), Δt r

/-- Driver's `m`-time Brownian density `∏ i : Fin m, K_{Δt_i}(U_{i-1}⁻¹ U_i)`. -/
def su2BrownianDensity {m : ℕ} (Δt : Fin m → ℝ) (U : Fin m → CompactSU 2) : ℝ :=
  ∏ i : Fin m, heatKernel (Δt i) (su2PathIncrement U i)

/-- Driver's `m`-time finite-dimensional Brownian expectation functional on `(Fin m → CompactSU 2)`. -/
def su2BrownianFDD {m : ℕ} (Δt : Fin m → ℝ) (Φ : (Fin m → CompactSU 2) → ℝ) : ℝ :=
  ∫ U : Fin m → CompactSU 2, su2BrownianDensity Δt U * Φ U ∂(Measure.pi fun _ => su2HaarMeasure)

/-- Merged increment vector obtained by dropping intermediate time `k₀.castSucc` and summing
`Δt k₀.castSucc + Δt k₀.succ`. -/
def mergeIncrement {m : ℕ} (Δt : Fin (m + 1) → ℝ) (k₀ : Fin m) (i : Fin m) : ℝ :=
  if i = k₀ then Δt k₀.castSucc + Δt k₀.succ else Δt (k₀.castSucc.succAbove i)

private lemma continuous_su2PathPrev {m : ℕ} (i : Fin m) :
    Continuous (fun U : Fin m → CompactSU 2 => su2PathPrev U i) := by
  unfold su2PathPrev; split_ifs; exact continuous_const; exact continuous_apply _

private lemma continuous_su2PathIncrement {m : ℕ} (i : Fin m) :
    Continuous (fun U : Fin m → CompactSU 2 => su2PathIncrement U i) :=
  (continuous_su2PathPrev i).inv.mul (continuous_apply i)

private lemma continuous_su2BrownianDensity {m : ℕ} {Δt : Fin m → ℝ} (hΔt : ∀ i, 0 < Δt i) :
    Continuous (su2BrownianDensity Δt) :=
  continuous_finsetProd _ fun i _ => (continuous_heatKernel (hΔt i)).comp (continuous_su2PathIncrement i)

private lemma continuous_su2PrefixProd {m : ℕ} :
    ∀ (k : ℕ) (hk : k ≤ m), Continuous (fun X : Fin m → CompactSU 2 => su2PrefixProd X k hk)
  | 0, _ => continuous_const
  | k + 1, hk => (continuous_su2PrefixProd k (Nat.le_of_succ_le hk)).mul (continuous_apply (⟨k, hk⟩ : Fin m))

private lemma continuous_su2PathFromIncrements {m : ℕ} : Continuous (su2PathFromIncrements (m := m)) :=
  continuous_pi fun i => continuous_su2PrefixProd (i.1 + 1) i.2

private lemma continuous_su2RangeProd {m : ℕ} (k₁ : ℕ) :
    ∀ (k₂ : ℕ) (hk₂ : k₂ ≤ m), Continuous (fun X : Fin m → CompactSU 2 => su2RangeProd X k₁ k₂ hk₂)
  | 0, _ => continuous_const
  | k + 1, hk => by
      dsimp only [su2RangeProd]; split_ifs
      · exact (continuous_su2RangeProd k₁ k (Nat.le_of_succ_le hk)).mul (continuous_apply (⟨k, hk⟩ : Fin m))
      · exact continuous_const

/-! ### 2. Independent Stationary Multiplicative Increments and Unit Normalization -/

private lemma su2PathPrev_fromIncrements {m : ℕ} (X : Fin m → CompactSU 2) (i : Fin m) :
    su2PathPrev (su2PathFromIncrements X) i = su2PrefixProd X i.1 (Nat.le_of_lt i.2) := by
  unfold su2PathPrev; split_ifs with h0
  · simp [h0, su2PrefixProd]
  · cases i with | mk v hv => dsimp only at h0 ⊢; cases v with | zero => exact absurd rfl h0 | succ k => rfl

private lemma su2PathIncrement_fromIncrements {m : ℕ} (X : Fin m → CompactSU 2) (i : Fin m) :
    su2PathIncrement (su2PathFromIncrements X) i = X i := by
  rw [su2PathIncrement, su2PathPrev_fromIncrements, su2PathFromIncrements, su2PrefixProd]
  simp [inv_mul_cancel_left]

private lemma su2PrefixProd_snoc {m : ℕ} (X : Fin m → CompactSU 2) (Y : CompactSU 2) :
    ∀ (k : ℕ) (hk : k ≤ m),
      su2PrefixProd (snocSU2 X Y) k (Nat.le_succ_of_le hk) = su2PrefixProd X k hk
  | 0, _ => rfl
  | k + 1, hk => by
      simp only [su2PrefixProd, su2PrefixProd_snoc X Y k (Nat.le_of_succ_le hk)]
      congr 1; exact snocSU2_castSucc X Y ⟨k, hk⟩

private lemma su2PathFromIncrements_snoc {m : ℕ} (X : Fin m → CompactSU 2) (Y : CompactSU 2) :
    su2PathFromIncrements (snocSU2 X Y) =
      snocSU2 (su2PathFromIncrements X) (su2PrefixProd X m le_rfl * Y) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [snocSU2_last, su2PathFromIncrements, Fin.val_last, su2PrefixProd]
    rw [su2PrefixProd_snoc X Y m le_rfl]; congr 1; exact snocSU2_last X Y
  · simp only [snocSU2_castSucc, su2PathFromIncrements, Fin.val_castSucc]
    exact su2PrefixProd_snoc X Y (j.1 + 1) j.2

/-- Exact product-Haar change of variables `U = su2PathFromIncrements X` on `Fin m → CompactSU 2`. -/
theorem integral_pi_su2PathFromIncrements :
    ∀ {m : ℕ} {H : (Fin m → CompactSU 2) → ℝ}, Continuous H →
      ∫ X : Fin m → CompactSU 2, H (su2PathFromIncrements X) ∂(Measure.pi fun _ => su2HaarMeasure) =
        ∫ U : Fin m → CompactSU 2, H U ∂(Measure.pi fun _ => su2HaarMeasure)
  | 0, H, _ => integral_congr_ae (Eventually.of_forall fun X => by
      dsimp only; congr 1; funext i; exact Fin.elim0 i)
  | m + 1, H, hH => by
      rw [integral_pi_fin_succ_last (H := fun X => H (su2PathFromIncrements X))
            (hH.comp continuous_su2PathFromIncrements), integral_pi_fin_succ_last hH]
      have hinner : ∀ X : Fin m → CompactSU 2,
          (∫ Y, H (su2PathFromIncrements (snocSU2 X Y)) ∂su2HaarMeasure) =
            ∫ Y, H (snocSU2 (su2PathFromIncrements X) Y) ∂su2HaarMeasure := fun X => by
        simp_rw [su2PathFromIncrements_snoc X]
        exact integral_mul_left_eq_self (μ := su2HaarMeasure)
          (fun Y => H (snocSU2 (su2PathFromIncrements X) Y)) (su2PrefixProd X m le_rfl)
      simp_rw [hinner]
      have hF : Continuous (fun p : (Fin m → CompactSU 2) × CompactSU 2 => H (snocSU2 p.1 p.2)) :=
        hH.comp continuous_snocSU2
      obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
      have hG : Continuous (fun U : Fin m → CompactSU 2 => ∫ Y, H (snocSU2 U Y) ∂su2HaarMeasure) :=
        continuous_of_dominated (bound := fun _ => M)
          (fun U => (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
          (fun U => Eventually.of_forall fun Y => hM (U, Y) (Set.mem_univ _))
          (integrable_const _) (Eventually.of_forall fun Y => hF.comp (continuous_id.prodMk continuous_const))
      exact integral_pi_su2PathFromIncrements hG

/-- **Driver's Axial-Gauge Change of Variables (`su2BrownianFDD_eq_increments`):**
rewriting `U_i = X_0 X_1 ⋯ X_i` transforms `su2BrownianFDD Δt Φ` into an integral over
independent heat-kernel increments `X_i ~ K_{Δt_i}`. -/
theorem su2BrownianFDD_eq_increments {m : ℕ} {Δt : Fin m → ℝ} (hΔt : ∀ i, 0 < Δt i)
    {Φ : (Fin m → CompactSU 2) → ℝ} (hΦ : Continuous Φ) :
    su2BrownianFDD Δt Φ =
      ∫ X : Fin m → CompactSU 2,
        (∏ i : Fin m, heatKernel (Δt i) (X i)) * Φ (su2PathFromIncrements X)
        ∂(Measure.pi fun _ => su2HaarMeasure) := by
  unfold su2BrownianFDD
  rw [← integral_pi_su2PathFromIncrements (H := fun U => su2BrownianDensity Δt U * Φ U)
    ((continuous_su2BrownianDensity hΔt).mul hΦ)]
  refine integral_congr_ae (Eventually.of_forall fun X => ?_)
  dsimp only; simp [su2BrownianDensity, su2PathIncrement_fromIncrements]

private lemma integral_pi_prod_su2 :
    ∀ {m : ℕ} {f : Fin m → CompactSU 2 → ℝ}, (∀ i, Continuous (f i)) →
      ∫ X : Fin m → CompactSU 2, (∏ i : Fin m, f i (X i)) ∂(Measure.pi fun _ => su2HaarMeasure) =
        ∏ i : Fin m, ∫ x : CompactSU 2, f i x ∂su2HaarMeasure
  | 0, _, _ => by simp
  | m + 1, f, hf => by
      have hcont : Continuous (fun X : Fin (m + 1) → CompactSU 2 => ∏ i, f i (X i)) :=
        continuous_finsetProd _ fun i _ => (hf i).comp (continuous_apply i)
      rw [integral_pi_fin_succ_last hcont, Fin.prod_univ_castSucc]
      have hinner : ∀ X : Fin m → CompactSU 2,
          (∫ Y, ∏ i : Fin (m + 1), f i (snocSU2 X Y i) ∂su2HaarMeasure) =
            (∏ i : Fin m, f i.castSucc (X i)) * ∫ Y, f (Fin.last m) Y ∂su2HaarMeasure := fun X => by
        have hrew : (fun Y => ∏ i : Fin (m + 1), f i (snocSU2 X Y i)) =
            fun Y => (∏ i : Fin m, f i.castSucc (X i)) * f (Fin.last m) Y := funext fun Y => by
          rw [Fin.prod_univ_castSucc]; simp
        rw [hrew, integral_const_mul]
      simp_rw [hinner, integral_mul_const]
      rw [integral_pi_prod_su2 (f := fun i => f i.castSucc) (fun i => hf i.castSucc)]

/-- **Exact Independent Stationary Multiplicative Increments (Axial-Gauge White-Noise Factorization):**
for arbitrary continuous functions `ψ i : CompactSU 2 → ℝ`, the expectations of increment products
factorize completely into single-increment heat-kernel expectations. -/
theorem su2BrownianFDD_increments_independent {m : ℕ} {Δt : Fin m → ℝ} (hΔt : ∀ i, 0 < Δt i)
    {ψ : Fin m → CompactSU 2 → ℝ} (hψ : ∀ i, Continuous (ψ i)) :
    su2BrownianFDD Δt (fun U => ∏ i : Fin m, ψ i (su2PathIncrement U i)) =
      ∏ i : Fin m, ∫ X : CompactSU 2, heatKernel (Δt i) X * ψ i X ∂su2HaarMeasure := by
  have hΦ : Continuous (fun U : Fin m → CompactSU 2 => ∏ i, ψ i (su2PathIncrement U i)) :=
    continuous_finsetProd _ fun i _ => (hψ i).comp (continuous_su2PathIncrement i)
  rw [su2BrownianFDD_eq_increments hΔt hΦ]
  have hrew : (fun X : Fin m → CompactSU 2 =>
      (∏ i, heatKernel (Δt i) (X i)) * ∏ i, ψ i (su2PathIncrement (su2PathFromIncrements X) i)) =
      fun X => ∏ i, (heatKernel (Δt i) (X i) * ψ i (X i)) := funext fun X => by
    simp_rw [su2PathIncrement_fromIncrements, Finset.prod_mul_distrib]
  rw [hrew]
  exact integral_pi_prod_su2 (f := fun i x => heatKernel (Δt i) x * ψ i x)
    fun i => (continuous_heatKernel (hΔt i)).mul (hψ i)

/-- **Exact Normalization of Driver's Multi-Time Brownian Distribution:** `su2BrownianFDD Δt 1 = 1`. -/
theorem su2BrownianFDD_one {m : ℕ} {Δt : Fin m → ℝ} (hΔt : ∀ i, 0 < Δt i) :
    su2BrownianFDD Δt (fun _ => 1) = 1 := by
  have h := su2BrownianFDD_increments_independent hΔt (ψ := fun _ _ => (1 : ℝ)) (fun _ => continuous_const)
  simpa [integral_heatKernel_one (hΔt _)] using h

/-! ### 3. Exact Kolmogorov Marginal Consistency -/

private lemma integral_pi_fin_succAbove {m : ℕ} (p : Fin (m + 1))
    {H : (Fin (m + 1) → CompactSU 2) → ℝ} (hH : Continuous H) :
    ∫ U : Fin (m + 1) → CompactSU 2, H U ∂(Measure.pi fun _ => su2HaarMeasure) =
      ∫ W : Fin m → CompactSU 2,
        (∫ V : CompactSU 2, H (Fin.insertNth (α := fun _ => CompactSU 2) p V W) ∂su2HaarMeasure)
        ∂(Measure.pi fun _ => su2HaarMeasure) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => CompactSU 2) p
  have hmp := (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => su2HaarMeasure) p).symm
  have hcont : Continuous (fun q : CompactSU 2 × (Fin m → CompactSU 2) =>
      H (Fin.insertNth (α := fun _ => CompactSU 2) p q.1 q.2)) :=
    hH.comp (continuous_pi fun j => by
      by_cases hj : j = p
      · subst hj; simpa [Fin.insertNth_apply_same] using continuous_fst
      · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
        have hq : Continuous (fun q : CompactSU 2 × (Fin m → CompactSU 2) => q.2 i) :=
          (continuous_apply i).comp continuous_snd
        simpa [Fin.insertNth_apply_succAbove] using hq)
  rw [← hmp.integral_comp' H]
  change ∫ q : CompactSU 2 × (Fin m → CompactSU 2),
      H (Fin.insertNth (α := fun _ => CompactSU 2) p q.1 q.2)
      ∂(su2HaarMeasure.prod (Measure.pi fun _ => su2HaarMeasure)) = _
  rw [integral_prod _ (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_integral_swap (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]

private lemma su2PathPrev_insertNth_castSucc {m : ℕ} (k₀ : Fin m) (V : CompactSU 2)
    (W : Fin m → CompactSU 2) :
    su2PathPrev (Fin.insertNth (α := fun _ => CompactSU 2) k₀.castSucc V W) k₀.castSucc =
      su2PathPrev W k₀ := by
  unfold su2PathPrev; simp only [Fin.val_castSucc]; split_ifs with h0
  · rfl
  · have hlt : (⟨k₀.1 - 1, by omega⟩ : Fin m).castSucc < k₀.castSucc := by show k₀.1 - 1 < k₀.1; omega
    have heq : (⟨k₀.1 - 1, by omega⟩ : Fin (m + 1)) = k₀.castSucc.succAbove ⟨k₀.1 - 1, by omega⟩ := by
      ext; simp [Fin.succAbove_of_castSucc_lt _ _ hlt]
    rw [heq, Fin.insertNth_apply_succAbove]

private lemma su2PathIncrement_insertNth_succAbove_ne {m : ℕ} (k₀ i : Fin m) (hi : i ≠ k₀)
    (V : CompactSU 2) (W : Fin m → CompactSU 2) :
    su2PathIncrement (Fin.insertNth (α := fun _ => CompactSU 2) k₀.castSucc V W)
        (k₀.castSucc.succAbove i) = su2PathIncrement W i := by
  unfold su2PathIncrement; rw [Fin.insertNth_apply_succAbove]; congr 2; unfold su2PathPrev
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; simp only [Fin.val_castSucc]; split_ifs with h0
    · rfl
    · have hlt2 : (⟨i.1 - 1, by omega⟩ : Fin m).castSucc < k₀.castSucc := by
        show i.1 - 1 < k₀.1; have : i.1 < k₀.1 := hlt; omega
      have heq : (⟨i.1 - 1, by omega⟩ : Fin (m + 1)) = k₀.castSucc.succAbove ⟨i.1 - 1, by omega⟩ := by
        ext; simp [Fin.succAbove_of_castSucc_lt _ _ hlt2]
      rw [heq, Fin.insertNth_apply_succAbove]
  · have hi0 : i.1 ≠ 0 := by have : k₀.1 < i.1 := hgt; omega
    rw [Fin.succAbove_of_le_castSucc _ _ (le_of_lt hgt)]
    simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte, hi0]
    have hle2 : k₀.castSucc ≤ (⟨i.1 - 1, by omega⟩ : Fin m).castSucc := by
      show k₀.1 ≤ i.1 - 1; have : k₀.1 < i.1 := hgt; omega
    have heq : (⟨i.1 + 1 - 1, by omega⟩ : Fin (m + 1)) = k₀.castSucc.succAbove ⟨i.1 - 1, by omega⟩ := by
      ext; simp [Fin.succAbove_of_le_castSucc _ _ hle2]; omega
    rw [heq, Fin.insertNth_apply_succAbove]

/-- **Exact Kolmogorov Marginal Consistency (Intermediate Time):**
integrating out any intermediate time `U_{k₀}` (`k₀ : Fin m`) reproduces the exact `m`-time
Brownian distribution with merged increment `Δt_{k₀} + Δt_{k₀ + 1}` via Chapman–Kolmogorov. -/
theorem su2BrownianFDD_kolmogorov_marginal {m : ℕ} {Δt : Fin (m + 1) → ℝ}
    (hΔt : ∀ i, 0 < Δt i) (k₀ : Fin m)
    {Φ : (Fin m → CompactSU 2) → ℝ} (hΦ : Continuous Φ) :
    su2BrownianFDD Δt (fun U => Φ (fun i => U (k₀.castSucc.succAbove i))) =
      su2BrownianFDD (mergeIncrement Δt k₀) Φ := by
  unfold su2BrownianFDD
  have hcont : Continuous (fun U : Fin (m + 1) → CompactSU 2 =>
      su2BrownianDensity Δt U * Φ (fun i => U (k₀.castSucc.succAbove i))) :=
    (continuous_su2BrownianDensity hΔt).mul (hΦ.comp (continuous_pi fun i => continuous_apply _))
  rw [integral_pi_fin_succAbove k₀.castSucc hcont]
  refine integral_congr_ae (Eventually.of_forall fun W => ?_); dsimp only
  have hΦ_eq : ∀ V : CompactSU 2,
      (fun i : Fin m => Fin.insertNth (α := fun _ => CompactSU 2) k₀.castSucc V W (k₀.castSucc.succAbove i)) = W :=
    fun V => funext fun i => Fin.insertNth_apply_succAbove (α := fun _ => CompactSU 2) k₀.castSucc V W i
  simp_rw [hΦ_eq, integral_mul_const]; congr 1
  let rest : ℝ := ∏ i ∈ Finset.univ.erase k₀, heatKernel (mergeIncrement Δt k₀ i) (su2PathIncrement W i)
  have hfac : ∀ V : CompactSU 2,
      su2BrownianDensity Δt (Fin.insertNth (α := fun _ => CompactSU 2) k₀.castSucc V W) =
        rest * (su2TransitionKernel (Δt k₀.castSucc) (su2PathPrev W k₀) V *
          su2TransitionKernel (Δt k₀.succ) V (W k₀)) := fun V => by
    unfold su2BrownianDensity
    rw [Fin.prod_univ_succAbove _ k₀.castSucc, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀)]
    have hk_succ : k₀.castSucc.succAbove k₀ = k₀.succ := Fin.succAbove_of_le_castSucc _ _ le_rfl
    have h1 : heatKernel (Δt k₀.castSucc)
        (su2PathIncrement (Fin.insertNth (α := fun _ => CompactSU 2) k₀.castSucc V W) k₀.castSucc) =
        su2TransitionKernel (Δt k₀.castSucc) (su2PathPrev W k₀) V := by
      rw [su2PathIncrement, su2PathPrev_insertNth_castSucc, Fin.insertNth_apply_same]; rfl
    have h2 : heatKernel (Δt (k₀.castSucc.succAbove k₀))
        (su2PathIncrement (Fin.insertNth (α := fun _ => CompactSU 2) k₀.castSucc V W)
          (k₀.castSucc.succAbove k₀)) = su2TransitionKernel (Δt k₀.succ) V (W k₀) := by
      rw [su2PathIncrement, Fin.insertNth_apply_succAbove, hk_succ]
      have hprev : su2PathPrev (Fin.insertNth (α := fun _ => CompactSU 2) k₀.castSucc V W) k₀.succ = V := by
        unfold su2PathPrev; simp only [Fin.val_succ, Nat.succ_ne_zero, ↓reduceDIte]
        have heq : (⟨k₀.1 + 1 - 1, by omega⟩ : Fin (m + 1)) = k₀.castSucc := by ext; simp
        rw [heq, Fin.insertNth_apply_same]
      rw [hprev]; rfl
    have hrest : ∏ i ∈ Finset.univ.erase k₀, heatKernel (Δt (k₀.castSucc.succAbove i))
        (su2PathIncrement (Fin.insertNth (α := fun _ => CompactSU 2) k₀.castSucc V W)
          (k₀.castSucc.succAbove i)) = rest :=
      Finset.prod_congr rfl fun i hi => by
        have hne : i ≠ k₀ := Finset.ne_of_mem_erase hi
        rw [su2PathIncrement_insertNth_succAbove_ne k₀ i hne, mergeIncrement, if_neg hne]
    rw [h1, h2, hrest]; ring
  simp_rw [hfac, integral_const_mul,
    integral_su2TransitionKernel_comp (hΔt k₀.castSucc) (hΔt k₀.succ) (su2PathPrev W k₀) (W k₀)]
  unfold su2BrownianDensity
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀), mul_comm]
  congr 1; simp [mergeIncrement, su2TransitionKernel, su2PathIncrement]

private lemma su2PathIncrement_snoc_castSucc {m : ℕ} (W : Fin m → CompactSU 2) (V : CompactSU 2)
    (i : Fin m) : su2PathIncrement (snocSU2 W V) i.castSucc = su2PathIncrement W i := by
  unfold su2PathIncrement; rw [snocSU2_castSucc]; congr 2; unfold su2PathPrev
  simp only [Fin.val_castSucc]; split_ifs with h0
  · rfl
  · exact snocSU2_castSucc W V ⟨i.1 - 1, by omega⟩

private lemma su2PathPrev_snoc_last {m : ℕ} (W : Fin m → CompactSU 2) (V : CompactSU 2) :
    su2PathPrev (snocSU2 W V) (Fin.last m) = if h : m = 0 then 1 else W ⟨m - 1, by omega⟩ := by
  unfold su2PathPrev; simp only [Fin.val_last]; split_ifs with h0
  · rfl
  · exact snocSU2_castSucc W V ⟨m - 1, by omega⟩

/-- **Exact Kolmogorov Marginal Consistency (Final Time):**
integrating out the final time `U_m` reproduces the exact `m`-time Brownian distribution on
`(U_0, …, U_{m-1})`. -/
theorem su2BrownianFDD_kolmogorov_marginal_last {m : ℕ} {Δt : Fin (m + 1) → ℝ}
    (hΔt : ∀ i, 0 < Δt i) {Φ : (Fin m → CompactSU 2) → ℝ} (hΦ : Continuous Φ) :
    su2BrownianFDD Δt (fun U => Φ (fun i => U i.castSucc)) =
      su2BrownianFDD (fun i => Δt i.castSucc) Φ := by
  unfold su2BrownianFDD
  have hcont : Continuous (fun U : Fin (m + 1) → CompactSU 2 =>
      su2BrownianDensity Δt U * Φ (fun i => U i.castSucc)) :=
    (continuous_su2BrownianDensity hΔt).mul (hΦ.comp (continuous_pi fun i => continuous_apply i.castSucc))
  rw [integral_pi_fin_succ_last hcont]
  refine integral_congr_ae (Eventually.of_forall fun W => ?_); dsimp only
  have hcast : ∀ V : CompactSU 2, (fun i : Fin m => snocSU2 W V i.castSucc) = W :=
    fun V => funext fun i => snocSU2_castSucc W V i
  simp_rw [hcast, integral_mul_const]; congr 1
  let P : CompactSU 2 := if h : m = 0 then 1 else W ⟨m - 1, by omega⟩
  have hfac : ∀ V : CompactSU 2, su2BrownianDensity Δt (snocSU2 W V) =
      su2BrownianDensity (fun i => Δt i.castSucc) W * su2TransitionKernel (Δt (Fin.last m)) P V := fun V => by
    unfold su2BrownianDensity; rw [Fin.prod_univ_castSucc]
    have h1 : (∏ i : Fin m, heatKernel (Δt i.castSucc) (su2PathIncrement (snocSU2 W V) i.castSucc)) =
        ∏ i : Fin m, heatKernel (Δt i.castSucc) (su2PathIncrement W i) :=
      Finset.prod_congr rfl fun i _ => by rw [su2PathIncrement_snoc_castSucc]
    have h2 : heatKernel (Δt (Fin.last m)) (su2PathIncrement (snocSU2 W V) (Fin.last m)) =
        su2TransitionKernel (Δt (Fin.last m)) P V := by
      rw [su2PathIncrement, su2PathPrev_snoc_last, snocSU2_last]; rfl
    rw [h1, h2]
  simp_rw [hfac, integral_const_mul, integral_su2TransitionKernel (hΔt (Fin.last m)), mul_one]

/-! ### 4. Exact Multi-Time Character Correlations -/

private lemma su2RangeProd_congr_right {m : ℕ} (X : Fin m → CompactSU 2) (k₁ : ℕ)
    {k₂ k₂' : ℕ} (h : k₂ = k₂') (hk₂ : k₂ ≤ m) (hk₂' : k₂' ≤ m) :
    su2RangeProd X k₁ k₂ hk₂ = su2RangeProd X k₁ k₂' hk₂' := by subst h; rfl

private lemma su2PrefixProd_eq_mul_rangeProd {m : ℕ} (X : Fin m → CompactSU 2) (k₁ : ℕ) :
    ∀ (k₂ : ℕ) (hk₁₂ : k₁ ≤ k₂) (hk₂ : k₂ ≤ m),
      su2PrefixProd X k₂ hk₂ = su2PrefixProd X k₁ (hk₁₂.trans hk₂) * su2RangeProd X k₁ k₂ hk₂
  | 0, hk₁₂, _ => by have hk₁ : k₁ = 0 := Nat.eq_zero_of_le_zero hk₁₂; subst hk₁; simp [su2PrefixProd, su2RangeProd]
  | k + 1, hk₁₂, hk₂ => by
      rcases Nat.eq_or_lt_of_le hk₁₂ with rfl | hlt
      · simp [su2RangeProd]
      · have hk₁k : k₁ ≤ k := Nat.le_of_lt_succ hlt
        simp only [su2PrefixProd, su2RangeProd, hk₁k, ↓reduceIte]
        rw [su2PrefixProd_eq_mul_rangeProd X k₁ k hk₁k (Nat.le_of_succ_le hk₂), mul_assoc]

private lemma su2RangeProd_snoc_le {m : ℕ} (X : Fin m → CompactSU 2) (Y : CompactSU 2) (k₁ : ℕ) :
    ∀ (k₂ : ℕ) (hk₂ : k₂ ≤ m),
      su2RangeProd (snocSU2 X Y) k₁ k₂ (Nat.le_succ_of_le hk₂) = su2RangeProd X k₁ k₂ hk₂
  | 0, _ => rfl
  | k + 1, hk₂ => by
      dsimp only [su2RangeProd]; split_ifs
      · rw [su2RangeProd_snoc_le X Y k₁ k (Nat.le_of_succ_le hk₂)]; congr 1; exact snocSU2_castSucc X Y ⟨k, hk₂⟩
      · rfl

private lemma integral_increments_char_rangeProd :
    ∀ {m : ℕ} {Δt : Fin m → ℝ}, (∀ i, 0 < Δt i) → ∀ (j k₁ k₂ : ℕ) (hk₂ : k₂ ≤ m) (W : CompactSU 2),
      ∫ X : Fin m → CompactSU 2,
          (∏ i : Fin m, heatKernel (Δt i) (X i)) * su2CharOnGroup j (W * su2RangeProd X k₁ k₂ hk₂)
          ∂(Measure.pi fun _ => su2HaarMeasure) =
        Real.exp (-(∑ i ∈ Finset.univ.filter (fun i : Fin m => k₁ ≤ i.1 ∧ i.1 < k₂), Δt i) *
          su2Casimir j) * su2CharOnGroup j W
  | 0, _, _, _, _, k₂, hk₂, _ => by have hk₂0 : k₂ = 0 := Nat.eq_zero_of_le_zero hk₂; subst hk₂0; simp [su2RangeProd]
  | m + 1, Δt, hΔt, j, k₁, k₂, hk₂, W => by
      have hcont : Continuous (fun X : Fin (m + 1) → CompactSU 2 =>
          (∏ i, heatKernel (Δt i) (X i)) * su2CharOnGroup j (W * su2RangeProd X k₁ k₂ hk₂)) :=
        (continuous_finsetProd _ fun i _ => (continuous_heatKernel (hΔt i)).comp (continuous_apply i)).mul
          ((continuous_su2CharOnGroup j).comp (continuous_const.mul (continuous_su2RangeProd k₁ k₂ hk₂)))
      rw [integral_pi_fin_succ_last hcont]
      by_cases hlast : k₁ ≤ m ∧ k₂ = m + 1
      · rcases hlast with ⟨hk₁m, rfl⟩
        have hinner : ∀ X : Fin m → CompactSU 2,
            (∫ Y, (∏ i : Fin (m + 1), heatKernel (Δt i) (snocSU2 X Y i)) *
                su2CharOnGroup j (W * su2RangeProd (snocSU2 X Y) k₁ (m + 1) hk₂) ∂su2HaarMeasure) =
              Real.exp (-Δt (Fin.last m) * su2Casimir j) *
                ((∏ i : Fin m, heatKernel (Δt i.castSucc) (X i)) *
                  su2CharOnGroup j (W * su2RangeProd X k₁ m le_rfl)) := fun X => by
          have hrew : (fun Y => (∏ i : Fin (m + 1), heatKernel (Δt i) (snocSU2 X Y i)) *
                su2CharOnGroup j (W * su2RangeProd (snocSU2 X Y) k₁ (m + 1) hk₂)) =
              fun Y => (∏ i : Fin m, heatKernel (Δt i.castSucc) (X i)) *
                (heatKernel (Δt (Fin.last m)) Y * su2CharOnGroup j ((W * su2RangeProd X k₁ m le_rfl) * Y)) :=
            funext fun Y => by
              rw [Fin.prod_univ_castSucc]
              simp only [snocSU2_castSucc, snocSU2_last, su2RangeProd, hk₁m, ↓reduceIte,
                su2RangeProd_snoc_le X Y k₁ m le_rfl]
              rw [show snocSU2 X Y ⟨m, hk₂⟩ = Y from snocSU2_last X Y, mul_assoc W]; ring
          rw [hrew, integral_const_mul, integral_heatKernel_mul_char_shift (hΔt (Fin.last m)) j _]; ring
        simp_rw [hinner, integral_const_mul]
        rw [integral_increments_char_rangeProd (fun i => hΔt i.castSucc) j k₁ m le_rfl W,
          ← mul_assoc, ← Real.exp_add]
        have hsum : (∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => k₁ ≤ i.1 ∧ i.1 < m + 1), Δt i) =
            (∑ i ∈ Finset.univ.filter (fun i : Fin m => k₁ ≤ i.1 ∧ i.1 < m), Δt i.castSucc) +
              Δt (Fin.last m) := by
          rw [Finset.sum_filter, Fin.sum_univ_castSucc, Finset.sum_filter]; simp [hk₁m, Fin.is_lt]
        rw [hsum]; congr 2; ring
      · have hrange : ∀ (X : Fin m → CompactSU 2) (Y : CompactSU 2),
            su2RangeProd (snocSU2 X Y) k₁ k₂ hk₂ = su2RangeProd X k₁ (min k₂ m) (Nat.min_le_right k₂ m) := fun X Y => by
          by_cases hk₂m : k₂ ≤ m
          · exact (su2RangeProd_snoc_le X Y k₁ k₂ hk₂m).trans
              (su2RangeProd_congr_right X k₁ (Nat.min_eq_left hk₂m).symm hk₂m (Nat.min_le_right k₂ m))
          · have hk₂_eq : k₂ = m + 1 := by omega
            subst hk₂_eq
            have hk₁_gt : ¬ (k₁ ≤ m) := fun h => hlast ⟨h, rfl⟩
            simp only [su2RangeProd, hk₁_gt, ↓reduceIte]
            have h1 : ∀ (r : ℕ) (hr : r ≤ m), ¬ (k₁ ≤ r) → su2RangeProd X k₁ r hr = 1 := by
              intro r hr hkr; cases r with | zero => rfl | succ r' => simp [su2RangeProd, show ¬ k₁ ≤ r' by omega]
            symm; exact h1 (min (m + 1) m) (Nat.min_le_right _ _) (by omega)
        have hinner : ∀ X : Fin m → CompactSU 2,
            (∫ Y, (∏ i : Fin (m + 1), heatKernel (Δt i) (snocSU2 X Y i)) *
                su2CharOnGroup j (W * su2RangeProd (snocSU2 X Y) k₁ k₂ hk₂) ∂su2HaarMeasure) =
              (∏ i : Fin m, heatKernel (Δt i.castSucc) (X i)) *
                su2CharOnGroup j (W * su2RangeProd X k₁ (min k₂ m) (Nat.min_le_right k₂ m)) := fun X => by
          have hrew : (fun Y => (∏ i : Fin (m + 1), heatKernel (Δt i) (snocSU2 X Y i)) *
                su2CharOnGroup j (W * su2RangeProd (snocSU2 X Y) k₁ k₂ hk₂)) =
              fun Y => ((∏ i : Fin m, heatKernel (Δt i.castSucc) (X i)) *
                su2CharOnGroup j (W * su2RangeProd X k₁ (min k₂ m) (Nat.min_le_right k₂ m))) *
                heatKernel (Δt (Fin.last m)) Y := funext fun Y => by
            rw [Fin.prod_univ_castSucc, hrange X Y]; simp only [snocSU2_castSucc, snocSU2_last]; ring
          rw [hrew, integral_const_mul, integral_heatKernel_one (hΔt (Fin.last m)), mul_one]
        simp_rw [hinner]
        rw [integral_increments_char_rangeProd (fun i => hΔt i.castSucc) j k₁ (min k₂ m) (Nat.min_le_right k₂ m) W]
        have hsum : (∑ i ∈ Finset.univ.filter (fun i : Fin m => k₁ ≤ i.1 ∧ i.1 < min k₂ m), Δt i.castSucc) =
            ∑ i ∈ Finset.univ.filter (fun i : Fin (m + 1) => k₁ ≤ i.1 ∧ i.1 < k₂), Δt i := by
          rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
          have hlast_false : ¬ (k₁ ≤ m ∧ m < k₂) := fun h => hlast ⟨h.1, by omega⟩
          simp only [Fin.val_last, hlast_false, ↓reduceIte, add_zero]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hiff : (k₁ ≤ i.1 ∧ i.1 < min k₂ m) ↔ (k₁ ≤ i.1 ∧ i.1 < k₂) := by
            have hi : i.1 < m := i.2; omega
          simp only [Fin.val_castSucc, hiff]
        rw [hsum]

/-- **Exact Multi-Time Character Correlation for Driver's `SU(2)` Brownian Motion:**
`E[χ_j(U_a⁻¹ U_b)] = (j + 1) exp(-(t_b - t_a) C₂(j/2))` for all `a ≤ b`. -/
theorem su2BrownianFDD_char_increment {m : ℕ} {Δt : Fin m → ℝ} (hΔt : ∀ i, 0 < Δt i)
    (j : ℕ) {a b : Fin m} (hab : a ≤ b) :
    su2BrownianFDD Δt (fun U => su2CharOnGroup j ((U a)⁻¹ * U b)) =
      ((j : ℝ) + 1) * Real.exp (-(su2GridTime Δt b - su2GridTime Δt a) * su2Casimir j) := by
  have hΦ : Continuous (fun U : Fin m → CompactSU 2 => su2CharOnGroup j ((U a)⁻¹ * U b)) :=
    (continuous_su2CharOnGroup j).comp ((continuous_apply a).inv.mul (continuous_apply b))
  rw [su2BrownianFDD_eq_increments hΔt hΦ]
  have hrew : (fun X : Fin m → CompactSU 2 =>
      (∏ i, heatKernel (Δt i) (X i)) * su2CharOnGroup j ((su2PathFromIncrements X a)⁻¹ * su2PathFromIncrements X b)) =
      fun X => (∏ i, heatKernel (Δt i) (X i)) *
        su2CharOnGroup j ((1 : CompactSU 2) * su2RangeProd X (a.1 + 1) (b.1 + 1) b.2) := funext fun X => by
    congr 2; rw [one_mul]; unfold su2PathFromIncrements
    rw [su2PrefixProd_eq_mul_rangeProd X (a.1 + 1) (b.1 + 1) (Nat.succ_le_succ hab) b.2, inv_mul_cancel_left]
  rw [hrew, integral_increments_char_rangeProd hΔt j (a.1 + 1) (b.1 + 1) b.2 1,
    su2CharOnGroup_one_unit, mul_comm]
  have hdiff : su2GridTime Δt b - su2GridTime Δt a =
      ∑ i ∈ Finset.univ.filter (fun i : Fin m => a.1 + 1 ≤ i.1 ∧ i.1 < b.1 + 1), Δt i := by
    unfold su2GridTime
    have hsub : Finset.univ.filter (fun r : Fin m => r ≤ a) ⊆ Finset.univ.filter (fun r : Fin m => r ≤ b) :=
      fun r hr => Finset.mem_filter.mpr ⟨Finset.mem_univ r, le_trans (Finset.mem_filter.mp hr).2 hab⟩
    rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
  rw [hdiff]

/-- Exact single-time character expectation `E[χ_j(U_b)] = (j + 1) exp(-t_b C₂(j/2))`. -/
theorem su2BrownianFDD_char_single {m : ℕ} {Δt : Fin m → ℝ} (hΔt : ∀ i, 0 < Δt i)
    (j : ℕ) (b : Fin m) :
    su2BrownianFDD Δt (fun U => su2CharOnGroup j (U b)) =
      ((j : ℝ) + 1) * Real.exp (-su2GridTime Δt b * su2Casimir j) := by
  have hΦ : Continuous (fun U : Fin m → CompactSU 2 => su2CharOnGroup j (U b)) :=
    (continuous_su2CharOnGroup j).comp (continuous_apply b)
  rw [su2BrownianFDD_eq_increments hΔt hΦ]
  have hrew : (fun X : Fin m → CompactSU 2 =>
      (∏ i, heatKernel (Δt i) (X i)) * su2CharOnGroup j (su2PathFromIncrements X b)) =
      fun X => (∏ i, heatKernel (Δt i) (X i)) *
        su2CharOnGroup j ((1 : CompactSU 2) * su2RangeProd X 0 (b.1 + 1) b.2) := funext fun X => by
    congr 2; rw [one_mul]; unfold su2PathFromIncrements
    simpa [su2PrefixProd] using su2PrefixProd_eq_mul_rangeProd X 0 (b.1 + 1) (Nat.zero_le _) b.2
  rw [hrew, integral_increments_char_rangeProd hΔt j 0 (b.1 + 1) b.2 1,
    su2CharOnGroup_one_unit, mul_comm]
  have hsum : (∑ i ∈ Finset.univ.filter (fun i : Fin m => 0 ≤ i.1 ∧ i.1 < b.1 + 1), Δt i) =
      su2GridTime Δt b := by
    unfold su2GridTime; refine Finset.sum_congr ?_ fun _ _ => rfl
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
  rw [hsum]

/-! ### 5. Master Summary Theorem -/

/-- Master summary theorem for Driver's continuum Brownian motion on `SU(2)`:
Feller–Markov transition semigroup, exact character generator and uniform `L∞` exponential
ergodicity at rate `exp(-3 t / 4)`, exact chordal quadratic variation `3 / 2`, and multi-time
finite-dimensional distributions with exact normalization, Kolmogorov marginal consistency,
independent stationary multiplicative increments, and multi-time character correlations. -/
theorem yang_mills_2d_driver_brownian_master :
    (∀ (t : ℝ) (U V : CompactSU 2), 0 < t →
      0 < su2TransitionKernel t U V ∧ ∫ W, su2TransitionKernel t U W ∂su2HaarMeasure = 1) ∧
    (∀ (t₁ t₂ : ℝ) (f : CompactSU 2 → ℝ) (U : CompactSU 2), 0 ≤ t₁ → 0 ≤ t₂ → Continuous f →
      su2MarkovOp t₁ (su2MarkovOp t₂ f) U = su2MarkovOp (t₁ + t₂) f U) ∧
    (∀ (t : ℝ) (f g : CompactSU 2 → ℝ), Continuous f → Continuous g →
      ∫ U, g U * su2MarkovOp t f U ∂su2HaarMeasure =
        ∫ U, su2MarkovOp t g U * f U ∂su2HaarMeasure) ∧
    (∀ (f : CompactSU 2 → ℝ) (U : CompactSU 2), Continuous f →
      Tendsto (fun t : ℝ => su2MarkovOp t f U) (nhdsWithin 0 (Set.Ioi 0)) (nhds (f U))) ∧
    (∀ (n : ℕ) (U : CompactSU 2),
      (∀ t : ℝ, 0 ≤ t → su2MarkovOp t (su2CharOnGroup n) U =
        Real.exp (-t * su2Casimir n) * su2CharOnGroup n U) ∧
      HasDerivWithinAt (fun t : ℝ => su2MarkovOp t (su2CharOnGroup n) U)
        (-su2Casimir n * su2CharOnGroup n U) (Set.Ici 0) 0) ∧
    (∀ (f : CompactSU 2 → ℝ) (t₀ : ℝ), Continuous f → 0 < t₀ →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, t₀ ≤ t → ∀ U : CompactSU 2,
        |su2MarkovOp t f U - ∫ V, f V ∂su2HaarMeasure| ≤ C * Real.exp (-(3 / 4 : ℝ) * t)) ∧
    ((∀ U : CompactSU 2, 0 ≤ su2ChordalDistSq U ∧ su2ChordalDistSq U ≤ 4 ∧
        (su2ChordalDistSq U = 0 ↔ U = 1)) ∧
      (∀ t : ℝ, 0 < t → ∫ U, su2ChordalDistSq U * heatKernel t U ∂su2HaarMeasure =
        2 * (1 - Real.exp (-(3 / 4 : ℝ) * t))) ∧
      HasDerivWithinAt
        (fun t : ℝ => if 0 < t then ∫ U, su2ChordalDistSq U * heatKernel t U ∂su2HaarMeasure else 0)
        (3 / 2 : ℝ) (Set.Ici 0) 0) ∧
    ((∀ {m : ℕ} (Δt : Fin m → ℝ), (∀ i, 0 < Δt i) → su2BrownianFDD Δt (fun _ => 1) = 1) ∧
      (∀ {m : ℕ} (Δt : Fin (m + 1) → ℝ), (∀ i, 0 < Δt i) → ∀ (k₀ : Fin m)
        (Φ : (Fin m → CompactSU 2) → ℝ), Continuous Φ →
          su2BrownianFDD Δt (fun U => Φ (fun i => U (k₀.castSucc.succAbove i))) =
            su2BrownianFDD (mergeIncrement Δt k₀) Φ) ∧
      (∀ {m : ℕ} (Δt : Fin m → ℝ), (∀ i, 0 < Δt i) → ∀ (ψ : Fin m → CompactSU 2 → ℝ),
        (∀ i, Continuous (ψ i)) →
          su2BrownianFDD Δt (fun U => ∏ i : Fin m, ψ i (su2PathIncrement U i)) =
            ∏ i : Fin m, ∫ X : CompactSU 2, heatKernel (Δt i) X * ψ i X ∂su2HaarMeasure) ∧
      (∀ {m : ℕ} (Δt : Fin m → ℝ), (∀ i, 0 < Δt i) → ∀ (j : ℕ) (a b : Fin m), a ≤ b →
        su2BrownianFDD Δt (fun U => su2CharOnGroup j ((U a)⁻¹ * U b)) =
          ((j : ℝ) + 1) * Real.exp (-(su2GridTime Δt b - su2GridTime Δt a) * su2Casimir j))) :=
  ⟨fun _ U V ht => ⟨su2TransitionKernel_pos ht U V, integral_su2TransitionKernel ht U⟩,
   fun _ _ _ U ht₁ ht₂ hf => su2MarkovOp_semigroup ht₁ ht₂ hf U,
   fun t _ _ hf hg => su2MarkovOp_selfAdjoint t hf hg,
   fun _ U hf => tendsto_su2MarkovOp_at_zero hf U,
   fun n U => ⟨fun _ ht => su2MarkovOp_char ht n U, su2MarkovOp_gen_char n U⟩,
   fun _ _ hf ht₀ => su2MarkovOp_ergodic hf ht₀,
   ⟨fun U => ⟨su2ChordalDistSq_nonneg U, su2ChordalDistSq_le_four U, su2ChordalDistSq_eq_zero_iff U⟩,
    fun _ ht => integral_su2ChordalDistSq_heatKernel ht,
    hasDerivWithinAt_su2ChordalDistSq_expectation⟩,
   ⟨fun _ hΔt => su2BrownianFDD_one hΔt,
    fun _ hΔt k₀ _ hΦ => su2BrownianFDD_kolmogorov_marginal hΔt k₀ hΦ,
    fun _ hΔt _ hψ => su2BrownianFDD_increments_independent hΔt hψ,
    fun _ hΔt j _ _ hab => su2BrownianFDD_char_increment hΔt j hab⟩⟩

end
end EverythingIsALie.YangMills2D.DriverBrownian
