/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Geometry.SU2KolmogorovExtension
import Mathlib.Probability.Process.Kolmogorov

/-!
# Chordal Metric, Exact Fourth-Moment Identity, and `O(t²)` Kolmogorov–Chentsov Bound on `SU(2)`

Establishes the metric and fourth-moment analytic estimates underlying continuous-path Brownian
motion on `SU(2)`:

1. **Exact two-time multiplicative increment law (`integral_su2PathMeasure_pair`):**
   for all `0 ≤ s < t` and continuous `ψ : CompactSU 2 → ℝ`,
   `∫ ω, ψ ((ω s)⁻¹ * ω t) ∂su2PathMeasure = ∫ X, heatKernel (t - s) X * ψ X ∂su2HaarMeasure`.
2. **Exact chordal metric on `SU(2)` (`su2ChordalDist`):**
   defines `su2ChordalDist U V = √(2 - χ₁(U⁻¹ V))`, proves the exact isometric identification
   `su2ChordalDist U V = dist (su2EquivS3 U) (su2EquivS3 V)` with the Euclidean chordal metric on
   `S³ ⊂ ℝ⁴`, and deduces all metric axioms and continuity.
3. **Exact fourth-moment identity and sharp `O(t²)` Kolmogorov–Chentsov bound:**
   proves `∫ (su2ChordalDistSq U)² K_t(U) dμ = 5 - 8 exp(-3t/4) + 3 exp(-2t)` and the sharp
   estimate `≤ (15/4) t²` for all `t > 0`, lifts this to `su2PathMeasure` for all `s, t ≥ 0`, and
   verifies Mathlib's `ProbabilityTheory.IsKolmogorovProcess` with `p = 4`, `q = 2`, `M = 15/4`.
-/

namespace EverythingIsALie.YangMills2D.DriverBrownian
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal NNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SU2Temporal
open EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion
open EverythingIsALie.YangMills2D.SU2 MeasureTheory Filter _root_.Topology Set
noncomputable section

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
private abbrev S3 := Metric.sphere (0 : E4) 1

/-! ### 1. Exact Two-Time Multiplicative Increment Law under `su2PathMeasure` -/

private lemma integral_su2PathMeasure_pair_zero {s t : Set.Ici (0 : ℝ)} (hs0 : s.1 = 0)
    (ht_pos : 0 < t.1) {ψ : CompactSU 2 → ℝ} (hψ : Continuous ψ) :
    ∫ ω, ψ ((ω s)⁻¹ * ω t) ∂su2PathMeasure =
      ∫ X, heatKernel (t.1 - s.1) X * ψ X ∂su2HaarMeasure := by
  let I : Finset (Set.Ici (0 : ℝ)) := {s, t}
  have hsI : s ∈ I := Finset.mem_insert_self s {t}
  have htI : t ∈ I := Finset.mem_insert_of_mem (Finset.mem_singleton_self t)
  have hΦ : Continuous (fun x : ∀ _ : I, CompactSU 2 => ψ ((x ⟨s, hsI⟩)⁻¹ * x ⟨t, htI⟩)) :=
    hψ.comp ((continuous_inv.comp (continuous_apply (⟨s, hsI⟩ : I))).mul
      (continuous_apply (⟨t, htI⟩ : I)))
  have h1 := integral_su2PathMeasure_restrict I hΦ
  simp only [Finset.restrict_def] at h1; rw [h1]
  have hpos : posTimeSet I = {t.1} := by
    ext x; simp only [posTimeSet, I, Finset.mem_erase, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun ⟨hx0, ⟨u, hu, hux⟩⟩ => by rcases hu with rfl | rfl; exact absurd hs0 (hux ▸ hx0); exact hux.symm,
      fun h => ⟨h ▸ ht_pos.ne', ⟨t, Or.inr rfl, h.symm⟩⟩⟩
  have hcard : (posTimeSet I).card = 1 := by rw [hpos, Finset.card_singleton]
  have hstep := su2BrownianFDD_finCongr hcard (gridIncrements I) ![t.1]
    (fun i => by
      unfold gridIncrements sortedPosTime
      have hi0 : i.1 = 0 := by have := i.2; omega
      rw [dif_pos hi0]
      have hmem : sortedPosTime I i = t.1 :=
        Finset.mem_singleton.mp (hpos ▸ (posTimeSet I).orderEmbOfFin_mem rfl i)
      have hfin : finCongr hcard i = 0 := Fin.ext (by simp)
      rw [hfin]; exact hmem)
    (fun U => ψ ((gridToFinset I U ⟨s, hsI⟩)⁻¹ * gridToFinset I U ⟨t, htI⟩)) (fun U => ψ (U 0))
    (fun U => by
      have hgs : gridToFinset I U ⟨s, hsI⟩ = 1 := by unfold gridToFinset; rw [dif_pos hs0]
      have hgt : gridToFinset I U ⟨t, htI⟩ = U ((finCongr hcard).symm 0) := by
        unfold gridToFinset; rw [dif_neg ht_pos.ne']; congr 1
        exact Fin.ext (by
          have h1 := (((posTimeSet I).orderIsoOfFin rfl).symm ⟨t.1,
            Finset.mem_erase.mpr ⟨ht_pos.ne', Finset.mem_image.mpr ⟨t, htI, rfl⟩⟩⟩).2
          have h2 : ((finCongr hcard).symm 0).1 = 0 := by simp
          omega)
      rw [hgs, hgt, inv_one, one_mul])
  rw [hstep]
  have hΔ1_pos : ∀ i : Fin 1, 0 < ![t.1] i := fun i => by fin_cases i; exact ht_pos
  have hind := su2BrownianFDD_increments_independent hΔ1_pos (ψ := fun _ => ψ) (fun _ => hψ)
  have hrew : (fun U : Fin 1 → CompactSU 2 => ψ (U 0)) =
      fun U => ∏ i : Fin 1, ψ (su2PathIncrement U i) :=
    funext fun U => by
      rw [Fin.prod_univ_one]
      have hinc : su2PathIncrement U 0 = U 0 := by unfold su2PathIncrement su2PathPrev; simp
      rw [hinc]
  rw [hrew, hind, Fin.prod_univ_one]
  have hv0 : (![t.1] : Fin 1 → ℝ) 0 = t.1 := rfl
  rw [hv0, hs0, sub_zero]

private lemma integral_su2PathMeasure_pair_pos {s t : Set.Ici (0 : ℝ)} (hs_pos : 0 < s.1)
    (hst : s.1 < t.1) {ψ : CompactSU 2 → ℝ} (hψ : Continuous ψ) :
    ∫ ω, ψ ((ω s)⁻¹ * ω t) ∂su2PathMeasure =
      ∫ X, heatKernel (t.1 - s.1) X * ψ X ∂su2HaarMeasure := by
  let I : Finset (Set.Ici (0 : ℝ)) := {s, t}
  have hsI : s ∈ I := Finset.mem_insert_self s {t}
  have htI : t ∈ I := Finset.mem_insert_of_mem (Finset.mem_singleton_self t)
  have ht_pos : 0 < t.1 := lt_trans hs_pos hst
  have hΦ : Continuous (fun x : ∀ _ : I, CompactSU 2 => ψ ((x ⟨s, hsI⟩)⁻¹ * x ⟨t, htI⟩)) :=
    hψ.comp ((continuous_inv.comp (continuous_apply (⟨s, hsI⟩ : I))).mul
      (continuous_apply (⟨t, htI⟩ : I)))
  have h1 := integral_su2PathMeasure_restrict I hΦ
  simp only [Finset.restrict_def] at h1; rw [h1]
  have hpos : posTimeSet I = {s.1, t.1} := by
    ext x; simp only [posTimeSet, I, Finset.mem_erase, Finset.mem_image, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨fun ⟨_, ⟨u, hu, hux⟩⟩ => by rcases hu with rfl | rfl; exact Or.inl hux.symm; exact Or.inr hux.symm,
      fun h => by rcases h with rfl | rfl; exact ⟨hs_pos.ne', ⟨s, Or.inl rfl, rfl⟩⟩; exact ⟨ht_pos.ne', ⟨t, Or.inr rfl, rfl⟩⟩⟩
  have hcard : (posTimeSet I).card = 2 := by rw [hpos, Finset.card_pair hst.ne]
  let e2 : Fin (posTimeSet I).card ≃ Fin 2 := finCongr hcard
  have hlt01 : sortedPosTime I (e2.symm 0) < sortedPosTime I (e2.symm 1) :=
    (sortedPosTime I).strictMono (by show (e2.symm 0).1 < (e2.symm 1).1; simp [e2])
  have hord0 : sortedPosTime I (e2.symm 0) = s.1 := by
    have h0m : sortedPosTime I (e2.symm 0) ∈ ({s.1, t.1} : Finset ℝ) :=
      hpos ▸ (posTimeSet I).orderEmbOfFin_mem rfl (e2.symm 0)
    have h1m : sortedPosTime I (e2.symm 1) ∈ ({s.1, t.1} : Finset ℝ) :=
      hpos ▸ (posTimeSet I).orderEmbOfFin_mem rfl (e2.symm 1)
    rw [Finset.mem_insert, Finset.mem_singleton] at h0m h1m
    rcases h0m with h0 | h0 <;> rcases h1m with h1 | h1 <;> linarith
  have hord1 : sortedPosTime I (e2.symm 1) = t.1 := by
    have h1m : sortedPosTime I (e2.symm 1) ∈ ({s.1, t.1} : Finset ℝ) :=
      hpos ▸ (posTimeSet I).orderEmbOfFin_mem rfl (e2.symm 1)
    rw [Finset.mem_insert, Finset.mem_singleton] at h1m
    rcases h1m with h1 | h1 <;> linarith
  have hstep := su2BrownianFDD_finCongr hcard (gridIncrements I) ![s.1, t.1 - s.1]
    (fun i => by
      have hi : i = e2.symm 0 ∨ i = e2.symm 1 := by
        have hlt2 : (e2 i).1 < 2 := (e2 i).2
        rcases (show (e2 i).1 = 0 ∨ (e2 i).1 = 1 by omega) with h0 | h1
        · exact Or.inl (e2.injective (by simp [Fin.ext_iff, h0]))
        · exact Or.inr (e2.injective (by simp [Fin.ext_iff, h1]))
      rcases hi with rfl | rfl
      · unfold gridIncrements; have h0 : (e2.symm 0).1 = 0 := by simp [e2]
        rw [dif_pos h0, hord0, Equiv.apply_symm_apply]; rfl
      · unfold gridIncrements; have h1 : (e2.symm 1).1 ≠ 0 := by simp [e2]
        have hp0 : (⟨(e2.symm 1).1 - 1, by omega⟩ : Fin (posTimeSet I).card) = e2.symm 0 := by
          ext; simp [e2]
        rw [dif_neg h1, hord1, hp0, hord0, Equiv.apply_symm_apply]; rfl)
    (fun U => ψ ((gridToFinset I U ⟨s, hsI⟩)⁻¹ * gridToFinset I U ⟨t, htI⟩))
    (fun U => ψ ((U 0)⁻¹ * U 1))
    (fun U => by
      have hgs : gridToFinset I U ⟨s, hsI⟩ = U (e2.symm 0) := by
        unfold gridToFinset; rw [dif_neg hs_pos.ne']; congr 1
        apply (sortedPosTime I).injective; rw [hord0]
        change (((posTimeSet I).orderIsoOfFin rfl) (((posTimeSet I).orderIsoOfFin rfl).symm _)).1 = s.1; simp
      have hgt : gridToFinset I U ⟨t, htI⟩ = U (e2.symm 1) := by
        unfold gridToFinset; rw [dif_neg ht_pos.ne']; congr 1
        apply (sortedPosTime I).injective; rw [hord1]
        change (((posTimeSet I).orderIsoOfFin rfl) (((posTimeSet I).orderIsoOfFin rfl).symm _)).1 = t.1; simp
      rw [hgs, hgt])
  rw [hstep]
  have hΔ2_pos : ∀ i : Fin 2, 0 < ![s.1, t.1 - s.1] i := fun i => by
    fin_cases i; exact hs_pos; exact sub_pos.mpr hst
  let ψ2 : Fin 2 → CompactSU 2 → ℝ := ![fun _ => (1 : ℝ), ψ]
  have hind := su2BrownianFDD_increments_independent hΔ2_pos (ψ := ψ2)
    (fun i => by fin_cases i; exact continuous_const; exact hψ)
  have hrew : (fun U : Fin 2 → CompactSU 2 => ψ ((U 0)⁻¹ * U 1)) =
      fun U => ∏ i : Fin 2, ψ2 i (su2PathIncrement U i) :=
    funext fun U => by
      rw [Fin.prod_univ_two]
      have hinc1 : su2PathIncrement U 1 = (U 0)⁻¹ * U 1 := by unfold su2PathIncrement su2PathPrev; simp
      change ψ ((U 0)⁻¹ * U 1) = (1 : ℝ) * ψ (su2PathIncrement U 1); rw [one_mul, hinc1]
  rw [hrew, hind, Fin.prod_univ_two]
  have hv0 : (![s.1, t.1 - s.1] : Fin 2 → ℝ) 0 = s.1 := rfl
  have hv1 : (![s.1, t.1 - s.1] : Fin 2 → ℝ) 1 = t.1 - s.1 := rfl
  have hψ0 : ψ2 0 = fun _ => (1 : ℝ) := rfl
  have hψ1 : ψ2 1 = ψ := rfl
  rw [hv0, hv1, hψ0, hψ1]; simp only [mul_one, integral_heatKernel_one hs_pos, one_mul]

/-- **Exact Two-Time Multiplicative Increment Law under `su2PathMeasure`:**
for every `0 ≤ s < t` and continuous `ψ : CompactSU 2 → ℝ`,
`∫ ω, ψ ((ω s)⁻¹ * ω t) ∂su2PathMeasure = ∫ X, heatKernel (t - s) X * ψ X ∂su2HaarMeasure`. -/
theorem integral_su2PathMeasure_pair {s t : Set.Ici (0 : ℝ)} (hst : s.1 < t.1)
    {ψ : CompactSU 2 → ℝ} (hψ : Continuous ψ) :
    ∫ ω, ψ ((ω s)⁻¹ * ω t) ∂su2PathMeasure =
      ∫ X, heatKernel (t.1 - s.1) X * ψ X ∂su2HaarMeasure := by
  rcases (show (0 : ℝ) ≤ s.1 from s.2).eq_or_lt with hs0 | hs_pos
  · exact integral_su2PathMeasure_pair_zero hs0.symm (lt_of_le_of_lt s.2 hst) hψ
  · exact integral_su2PathMeasure_pair_pos hs_pos hst hψ

/-! ### 2. Exact Chordal Metric on `SU(2)` -/

/-- Genuine bi-invariant chordal metric on `SU(2) ≅ S³`:
`su2ChordalDist U V = √(2 - χ₁(U⁻¹ V)) = ‖su2EquivS3 U - su2EquivS3 V‖_{ℝ⁴}`. -/
def su2ChordalDist (U V : CompactSU 2) : ℝ :=
  Real.sqrt (su2ChordalDistSq (U⁻¹ * V))

private lemma e4_norm_sq_eq (x : E4) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]

/-- Exact isometric identification between `su2ChordalDistSq (U⁻¹ * V)` and squared Euclidean
distance on `S³ ⊂ ℝ⁴`. -/
theorem su2ChordalDistSq_eq_s3_dist_sq (U V : CompactSU 2) :
    su2ChordalDistSq (U⁻¹ * V) = dist (su2EquivS3 U) (su2EquivS3 V) ^ 2 := by
  set x : E4 := (su2EquivS3 U).1
  set y : E4 := (su2EquivS3 V).1
  have hU : U.1 = e4ToMat2 x := (congrArg Subtype.val (su2EquivS3.symm_apply_apply U)).symm
  have hV : V.1 = e4ToMat2 y := (congrArg Subtype.val (su2EquivS3.symm_apply_apply V)).symm
  have hx1 : x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 + x 3 ^ 2 = 1 := by
    rw [← e4_norm_sq_eq, mem_sphere_zero_iff_norm.mp (su2EquivS3 U).2]; norm_num
  have hy1 : y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2 = 1 := by
    rw [← e4_norm_sq_eq, mem_sphere_zero_iff_norm.mp (su2EquivS3 V).2]; norm_num
  have htr : su2CharOnGroup 1 (U⁻¹ * V) =
      2 * (x 0 * y 0 + x 1 * y 1 + x 2 * y 2 + x 3 * y 3) := by
    rw [su2CharOnGroup_one]
    have hmul : (U⁻¹ * V).1 = star (e4ToMat2 x) * e4ToMat2 y := by
      change (U⁻¹).1 * V.1 = _; rw [← hU, ← hV]; rfl
    rw [hmul]
    simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply, e4ToMat2]
    ring
  have hdist : dist (su2EquivS3 U) (su2EquivS3 V) ^ 2 =
      (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 + (x 2 - y 2) ^ 2 + (x 3 - y 3) ^ 2 := by
    change dist x y ^ 2 = _
    rw [dist_eq_norm, e4_norm_sq_eq]; rfl
  unfold su2ChordalDistSq; linarith

/-- Exact isometric equality `su2ChordalDist U V = dist (su2EquivS3 U) (su2EquivS3 V)`. -/
theorem su2ChordalDist_eq_s3_dist (U V : CompactSU 2) :
    su2ChordalDist U V = dist (su2EquivS3 U) (su2EquivS3 V) := by
  unfold su2ChordalDist
  rw [su2ChordalDistSq_eq_s3_dist_sq, Real.sqrt_sq dist_nonneg]

theorem su2ChordalDist_nonneg (U V : CompactSU 2) : 0 ≤ su2ChordalDist U V := by
  rw [su2ChordalDist_eq_s3_dist]; exact dist_nonneg

theorem su2ChordalDist_self (U : CompactSU 2) : su2ChordalDist U U = 0 := by
  rw [su2ChordalDist_eq_s3_dist, dist_self]

theorem su2ChordalDist_comm (U V : CompactSU 2) : su2ChordalDist U V = su2ChordalDist V U := by
  rw [su2ChordalDist_eq_s3_dist, su2ChordalDist_eq_s3_dist, dist_comm]

theorem su2ChordalDist_triangle (U V W : CompactSU 2) :
    su2ChordalDist U W ≤ su2ChordalDist U V + su2ChordalDist V W := by
  simp_rw [su2ChordalDist_eq_s3_dist]; exact dist_triangle _ _ _

theorem su2ChordalDist_eq_zero_iff (U V : CompactSU 2) : su2ChordalDist U V = 0 ↔ U = V := by
  rw [su2ChordalDist_eq_s3_dist, dist_eq_zero]; exact su2EquivS3.injective.eq_iff

theorem su2ChordalDist_sq (U V : CompactSU 2) :
    su2ChordalDist U V ^ 2 = su2ChordalDistSq (U⁻¹ * V) :=
  Real.sq_sqrt (su2ChordalDistSq_nonneg _)

theorem continuous_su2ChordalDist :
    Continuous (fun p : CompactSU 2 × CompactSU 2 => su2ChordalDist p.1 p.2) := by
  have hrew : (fun p : CompactSU 2 × CompactSU 2 => su2ChordalDist p.1 p.2) =
      fun p => dist (su2EquivS3 p.1) (su2EquivS3 p.2) :=
    funext fun p => su2ChordalDist_eq_s3_dist p.1 p.2
  rw [hrew]
  exact continuous_dist.comp ((su2EquivS3.continuous.comp continuous_fst).prodMk
    (su2EquivS3.continuous.comp continuous_snd))

/-! ### 3. Exact Fourth-Moment Identity, Sharp `O(t²)` Bound, and `IsKolmogorovProcess` -/

/-- **Exact Fourth-Moment Identity on `SU(2)`:**
`∫ (su2ChordalDistSq U)² K_t(U) dμ = 5 - 8 exp(-3t/4) + 3 exp(-2t)` for all `t > 0`. -/
theorem integral_su2ChordalDistSq_sq_heatKernel {t : ℝ} (ht : 0 < t) :
    ∫ U, (su2ChordalDistSq U) ^ 2 * heatKernel t U ∂su2HaarMeasure =
      5 - 8 * Real.exp (-(3 / 4 : ℝ) * t) + 3 * Real.exp (-2 * t) := by
  have hsq : ∀ U : CompactSU 2, (su2ChordalDistSq U) ^ 2 =
      5 - 4 * su2CharOnGroup 1 U + su2CharOnGroup 2 U := fun U => by
    have hcg : su2CharOnGroup 1 U * su2CharOnGroup 1 U = su2CharOnGroup 2 U + 1 := by
      have h := su2CharOnGroup_mul_clebschGordan 1 1 U
      simpa [Finset.sum_range_succ, su2CharOnGroup_zero] using h
    unfold su2ChordalDistSq; nlinarith
  have hrew : (fun U => (su2ChordalDistSq U) ^ 2 * heatKernel t U) =
      fun U => (5 * heatKernel t U - 4 * (heatKernel t U * su2CharOnGroup 1 U)) +
        heatKernel t U * su2CharOnGroup 2 U := funext fun U => by rw [hsq U]; ring
  have hint0 : Integrable (fun U => 5 * heatKernel t U) su2HaarMeasure :=
    (continuous_const.mul (continuous_heatKernel ht)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint1 : Integrable (fun U => 4 * (heatKernel t U * su2CharOnGroup 1 U)) su2HaarMeasure :=
    (continuous_const.mul ((continuous_heatKernel ht).mul (continuous_su2CharOnGroup 1))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint01 : Integrable (fun U => 5 * heatKernel t U - 4 * (heatKernel t U * su2CharOnGroup 1 U))
      su2HaarMeasure := hint0.sub hint1
  have hint2 : Integrable (fun U => heatKernel t U * su2CharOnGroup 2 U) su2HaarMeasure :=
    ((continuous_heatKernel ht).mul (continuous_su2CharOnGroup 2)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [hrew, integral_add hint01 hint2, integral_sub hint0 hint1,
    integral_const_mul, integral_const_mul, integral_heatKernel_one ht,
    integral_heatKernel_mul_char ht 1, integral_heatKernel_mul_char ht 2]
  have hc1 : su2Casimir 1 = 3 / 4 := by unfold su2Casimir; norm_num
  have hc2 : su2Casimir 2 = 2 := by unfold su2Casimir; norm_num
  rw [hc1, hc2, show -t * (3 / 4 : ℝ) = -(3 / 4 : ℝ) * t by ring,
    show -t * (2 : ℝ) = -2 * t by ring]
  ring

/-- **Sharp `O(t²)` Kolmogorov–Chentsov Fourth-Moment Bound on `SU(2)`:**
`∫ (su2ChordalDistSq U)² K_t(U) dμ ≤ (15 / 4) t²` for EVERY `t > 0`. -/
theorem su2_brownian_fourth_moment_le {t : ℝ} (ht : 0 < t) :
    ∫ U, (su2ChordalDistSq U) ^ 2 * heatKernel t U ∂su2HaarMeasure ≤ (15 / 4 : ℝ) * t ^ 2 := by
  rw [integral_su2ChordalDistSq_sq_heatKernel ht]
  let f : ℝ → ℝ := fun x => (15 / 4 : ℝ) * x ^ 2 - (5 - 8 * Real.exp (-(3 / 4 : ℝ) * x) + 3 * Real.exp (-2 * x))
  let f' : ℝ → ℝ := fun x => (15 / 2 : ℝ) * x - 6 * Real.exp (-(3 / 4 : ℝ) * x) + 6 * Real.exp (-2 * x)
  let f'' : ℝ → ℝ := fun x => 15 / 2 + (9 / 2 : ℝ) * Real.exp (-(3 / 4 : ℝ) * x) - 12 * Real.exp (-2 * x)
  have hce1 : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Real.exp (-(3 / 4 : ℝ) * y))
      (-(3 / 4 : ℝ) * Real.exp (-(3 / 4 : ℝ) * x)) x := fun x => by
    have hl : HasDerivAt (fun y : ℝ => -(3 / 4 : ℝ) * y) (-(3 / 4 : ℝ)) x := by
      simpa using (hasDerivAt_id x).const_mul (-(3 / 4 : ℝ))
    have h := hl.exp
    rw [mul_comm] at h; exact h
  have hce2 : ∀ x : ℝ, HasDerivAt (fun y : ℝ => Real.exp (-2 * y))
      ((-2 : ℝ) * Real.exp (-2 * x)) x := fun x => by
    have hl : HasDerivAt (fun y : ℝ => (-2 : ℝ) * y) (-2) x := by
      simpa using (hasDerivAt_id x).const_mul (-2 : ℝ)
    have h := hl.exp
    rw [mul_comm] at h; exact h
  have hf_deriv : ∀ x : ℝ, HasDerivAt f (f' x) x := fun x => by
    have h1 := (hasDerivAt_pow 2 x).const_mul (15 / 4 : ℝ)
    have h2 := (hce1 x).const_mul 8
    have h3 := (hce2 x).const_mul 3
    have h := h1.sub (((hasDerivAt_const x (5 : ℝ)).sub h2).add h3)
    have hval : (15 / 4 : ℝ) * (↑2 * x ^ (2 - 1)) -
        (0 - 8 * (-(3 / 4 : ℝ) * Real.exp (-(3 / 4 : ℝ) * x)) +
          3 * ((-2 : ℝ) * Real.exp (-2 * x))) = f' x := by
      dsimp only [f']; norm_num; ring
    exact hval ▸ h
  have hf'_deriv : ∀ x : ℝ, HasDerivAt f' (f'' x) x := fun x => by
    have h1 : HasDerivAt (fun y : ℝ => (15 / 2 : ℝ) * y) (15 / 2 : ℝ) x := by
      simpa using (hasDerivAt_id x).const_mul (15 / 2 : ℝ)
    have h2 := (hce1 x).const_mul 6
    have h3 := (hce2 x).const_mul 6
    have h := (h1.sub h2).add h3
    have hval : (15 / 2 : ℝ) - 6 * (-(3 / 4 : ℝ) * Real.exp (-(3 / 4 : ℝ) * x)) +
        6 * ((-2 : ℝ) * Real.exp (-2 * x)) = f'' x := by
      dsimp only [f'']; ring
    exact hval ▸ h
  have hf''_nn : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ f'' x := fun x hx => by
    have hx0 : 0 ≤ x := hx
    have hle1 : Real.exp (-2 * x) ≤ Real.exp (-(3 / 4 : ℝ) * x) :=
      Real.exp_le_exp.mpr (by linarith)
    have hle2 : Real.exp (-2 * x) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    dsimp only [f'']; linarith
  have hf'_mono : MonotoneOn f' (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hf'_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hf'_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hf'_deriv x).deriv]; exact hf''_nn x (interior_subset hx))
  have hf'_nn : ∀ x ∈ Set.Ici (0 : ℝ), 0 ≤ f' x := fun x hx => by
    have h0 : f' 0 = 0 := by simp [f']
    exact h0 ▸ hf'_mono (Set.mem_Ici.mpr le_rfl) hx hx
  have hf_mono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hf_deriv x).continuousAt.continuousWithinAt)
      (fun x _ => (hf_deriv x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hf_deriv x).deriv]; exact hf'_nn x (interior_subset hx))
  have hf0 : f 0 = 0 := by simp [f]; norm_num
  have hft : 0 ≤ f t := hf0 ▸ hf_mono (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht.le) ht.le
  dsimp only [f] at hft; linarith

/-- Path-space fourth-moment bound under `su2PathMeasure` for ALL `s, t ∈ [0, ∞)`:
`E[su2ChordalDist(ω s, ω t)⁴] ≤ (15 / 4) |s - t|²`. -/
theorem integral_su2PathMeasure_chordalDist_pow_four (s t : Set.Ici (0 : ℝ)) :
    ∫ ω, su2ChordalDist (ω s) (ω t) ^ 4 ∂su2PathMeasure ≤ (15 / 4 : ℝ) * |s.1 - t.1| ^ 2 := by
  have hψ_cont : Continuous (fun U : CompactSU 2 => (su2ChordalDistSq U) ^ 2) :=
    (continuous_const.sub (continuous_su2CharOnGroup 1)).pow 2
  rcases lt_trichotomy s.1 t.1 with hlt | heq | hgt
  · have hrew : (fun ω : Set.Ici (0 : ℝ) → CompactSU 2 => su2ChordalDist (ω s) (ω t) ^ 4) =
        fun ω => (su2ChordalDistSq ((ω s)⁻¹ * ω t)) ^ 2 := funext fun ω => by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, su2ChordalDist_sq]
    rw [hrew, integral_su2PathMeasure_pair hlt (ψ := fun U => (su2ChordalDistSq U) ^ 2) hψ_cont]
    have hcomm : (∫ X, heatKernel (t.1 - s.1) X * (su2ChordalDistSq X) ^ 2 ∂su2HaarMeasure) =
        ∫ X, (su2ChordalDistSq X) ^ 2 * heatKernel (t.1 - s.1) X ∂su2HaarMeasure :=
      integral_congr_ae (Filter.Eventually.of_forall fun X => by ring)
    rw [hcomm, abs_of_neg (sub_neg.mpr hlt), neg_sub]
    exact su2_brownian_fourth_moment_le (sub_pos.mpr hlt)
  · have hst : s = t := Subtype.ext heq
    subst hst; simp [su2ChordalDist_self]
  · have hcomm : (fun ω : Set.Ici (0 : ℝ) → CompactSU 2 => su2ChordalDist (ω s) (ω t) ^ 4) =
        fun ω => su2ChordalDist (ω t) (ω s) ^ 4 := funext fun ω => by rw [su2ChordalDist_comm]
    rw [hcomm, abs_sub_comm]
    have hrew : (fun ω : Set.Ici (0 : ℝ) → CompactSU 2 => su2ChordalDist (ω t) (ω s) ^ 4) =
        fun ω => (su2ChordalDistSq ((ω t)⁻¹ * ω s)) ^ 2 := funext fun ω => by
      rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, su2ChordalDist_sq]
    rw [hrew, integral_su2PathMeasure_pair hgt (ψ := fun U => (su2ChordalDistSq U) ^ 2) hψ_cont]
    have hcomm2 : (∫ X, heatKernel (s.1 - t.1) X * (su2ChordalDistSq X) ^ 2 ∂su2HaarMeasure) =
        ∫ X, (su2ChordalDistSq X) ^ 2 * heatKernel (s.1 - t.1) X ∂su2HaarMeasure :=
      integral_congr_ae (Filter.Eventually.of_forall fun X => by ring)
    rw [hcomm2, abs_of_neg (sub_neg.mpr hgt), neg_sub]
    exact su2_brownian_fourth_moment_le (sub_pos.mpr hgt)

/-- Mathlib `ProbabilityTheory.IsKolmogorovProcess` verification for the `S³`-valued coordinate
process `t, ω ↦ su2EquivS3 (ω t)` under `su2PathMeasure` with `p = 4`, `q = 2`, `M = 15 / 4`. -/
theorem isKolmogorovProcess_su2PathMeasure :
    ProbabilityTheory.IsKolmogorovProcess
      (fun (t : Set.Ici (0 : ℝ)) (ω : Set.Ici (0 : ℝ) → CompactSU 2) => su2EquivS3 (ω t))
      su2PathMeasure 4 2 ⟨15 / 4, by norm_num⟩ := by
  have hsu2S3_meas : Measurable (su2EquivS3 : CompactSU 2 → S3) := su2EquivS3.continuous.measurable
  refine ProbabilityTheory.IsKolmogorovProcess.mk_of_secondCountableTopology
    (fun s => hsu2S3_meas.comp (measurable_pi_apply s)) (fun s t => ?_)
    (by norm_num) (by norm_num)
  have hmeas : Measurable (fun ω : Set.Ici (0 : ℝ) → CompactSU 2 => su2ChordalDist (ω s) (ω t) ^ 4) := by
    have hrew : (fun ω : Set.Ici (0 : ℝ) → CompactSU 2 => su2ChordalDist (ω s) (ω t) ^ 4) =
        fun ω => dist (su2EquivS3 (ω s)) (su2EquivS3 (ω t)) ^ 4 :=
      funext fun ω => by rw [su2ChordalDist_eq_s3_dist]
    rw [hrew]
    exact ((hsu2S3_meas.comp (measurable_pi_apply s)).dist
      (hsu2S3_meas.comp (measurable_pi_apply t))).pow_const 4
  have hint : Integrable (fun ω : Set.Ici (0 : ℝ) → CompactSU 2 => su2ChordalDist (ω s) (ω t) ^ 4)
      su2PathMeasure :=
    Integrable.of_bound hmeas.aestronglyMeasurable 16 (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (su2ChordalDist_nonneg _ _) 4),
        show (4 : ℕ) = 2 * 2 by rfl, pow_mul, su2ChordalDist_sq]
      nlinarith [su2ChordalDistSq_nonneg ((ω s)⁻¹ * ω t), su2ChordalDistSq_le_four ((ω s)⁻¹ * ω t)])
  have hlin : ∫⁻ ω, edist (su2EquivS3 (ω s)) (su2EquivS3 (ω t)) ^ (4 : ℝ) ∂su2PathMeasure =
      ENNReal.ofReal (∫ ω, su2ChordalDist (ω s) (ω t) ^ 4 ∂su2PathMeasure) := by
    rw [ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun ω => pow_nonneg (su2ChordalDist_nonneg _ _) 4)]
    refine lintegral_congr fun ω => ?_
    rw [edist_dist, ← su2ChordalDist_eq_s3_dist,
      ENNReal.ofReal_rpow_of_nonneg (su2ChordalDist_nonneg _ _) (by norm_num),
      show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hlin]
  calc ENNReal.ofReal (∫ ω, su2ChordalDist (ω s) (ω t) ^ 4 ∂su2PathMeasure)
      ≤ ENNReal.ofReal ((15 / 4 : ℝ) * |s.1 - t.1| ^ 2) :=
        ENNReal.ofReal_le_ofReal (integral_su2PathMeasure_chordalDist_pow_four s t)
    _ = ENNReal.ofNNReal ⟨15 / 4, by norm_num⟩ * edist s t ^ (2 : ℝ) := by
        rw [ENNReal.ofReal_mul (by norm_num), edist_dist, Subtype.dist_eq, Real.dist_eq,
          ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num),
          show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        congr 1; exact ENNReal.ofReal_eq_coe_nnreal (by norm_num)

/-- Markov tail bound for chordal increments under `su2PathMeasure` from the sharp `O(t²)`
fourth-moment inequality. -/
theorem su2PathMeasure_markov_chordal {s t : Set.Ici (0 : ℝ)} {ε : ℝ} (hε : 0 < ε) :
    su2PathMeasure { ω | ε ≤ su2ChordalDist (ω s) (ω t) } ≤
      ENNReal.ofReal (((15 / 4 : ℝ) * |s.1 - t.1| ^ 2) / ε ^ 4) := by
  have hsu2S3_meas : Measurable (su2EquivS3 : CompactSU 2 → S3) := su2EquivS3.continuous.measurable
  have hmeas : Measurable (fun ω : Set.Ici (0 : ℝ) → CompactSU 2 => su2ChordalDist (ω s) (ω t) ^ 4) := by
    have hrew : (fun ω : Set.Ici (0 : ℝ) → CompactSU 2 => su2ChordalDist (ω s) (ω t) ^ 4) =
        fun ω => dist (su2EquivS3 (ω s)) (su2EquivS3 (ω t)) ^ 4 :=
      funext fun ω => by rw [su2ChordalDist_eq_s3_dist]
    rw [hrew]
    exact ((hsu2S3_meas.comp (measurable_pi_apply s)).dist
      (hsu2S3_meas.comp (measurable_pi_apply t))).pow_const 4
  have hint : Integrable (fun ω : Set.Ici (0 : ℝ) → CompactSU 2 => su2ChordalDist (ω s) (ω t) ^ 4)
      su2PathMeasure :=
    Integrable.of_bound hmeas.aestronglyMeasurable 16 (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (su2ChordalDist_nonneg _ _) 4),
        show (4 : ℕ) = 2 * 2 by rfl, pow_mul, su2ChordalDist_sq]
      nlinarith [su2ChordalDistSq_nonneg ((ω s)⁻¹ * ω t), su2ChordalDistSq_le_four ((ω s)⁻¹ * ω t)])
  have hsub : { ω : Set.Ici (0 : ℝ) → CompactSU 2 | ε ≤ su2ChordalDist (ω s) (ω t) } ⊆
      { ω | ENNReal.ofReal (ε ^ 4) ≤ ENNReal.ofReal (su2ChordalDist (ω s) (ω t) ^ 4) } := fun ω hω =>
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ hε.le hω 4)
  have hmul := mul_meas_ge_le_lintegral₀ (μ := su2PathMeasure)
    hmeas.ennreal_ofReal.aemeasurable (ENNReal.ofReal (ε ^ 4))
  have hlint : ∫⁻ ω, ENNReal.ofReal (su2ChordalDist (ω s) (ω t) ^ 4) ∂su2PathMeasure ≤
      ENNReal.ofReal ((15 / 4 : ℝ) * |s.1 - t.1| ^ 2) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun ω => pow_nonneg (su2ChordalDist_nonneg _ _) 4)]
    exact ENNReal.ofReal_le_ofReal (integral_su2PathMeasure_chordalDist_pow_four s t)
  have hε4 : ENNReal.ofReal (ε ^ 4) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hε 4)).ne'
  calc su2PathMeasure { ω | ε ≤ su2ChordalDist (ω s) (ω t) }
      ≤ su2PathMeasure { ω | ENNReal.ofReal (ε ^ 4) ≤ ENNReal.ofReal (su2ChordalDist (ω s) (ω t) ^ 4) } :=
        measure_mono hsub
    _ ≤ (∫⁻ ω, ENNReal.ofReal (su2ChordalDist (ω s) (ω t) ^ 4) ∂su2PathMeasure) / ENNReal.ofReal (ε ^ 4) := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl hε4) (Or.inl ENNReal.ofReal_ne_top), mul_comm]; exact hmul
    _ ≤ ENNReal.ofReal ((15 / 4 : ℝ) * |s.1 - t.1| ^ 2) / ENNReal.ofReal (ε ^ 4) :=
        ENNReal.div_le_div_right hlint _
    _ = ENNReal.ofReal (((15 / 4 : ℝ) * |s.1 - t.1| ^ 2) / ε ^ 4) :=
        (ENNReal.ofReal_div_of_pos (pow_pos hε 4)).symm

/-- Nonnegative dyadic rational `k / 2^n` viewed in `Set.Ici (0 : ℝ)`. -/
def dyadicIci (n k : ℕ) : Set.Ici (0 : ℝ) :=
  ⟨(k : ℝ) / (2 : ℝ) ^ n, Set.mem_Ici.mpr (div_nonneg (Nat.cast_nonneg k) (by positivity))⟩

lemma dyadicIci_double (n k : ℕ) : dyadicIci (n + 1) (2 * k) = dyadicIci n k := by
  apply Subtype.ext
  change ((2 * k : ℕ) : ℝ) / (2 : ℝ) ^ (n + 1) = (k : ℝ) / (2 : ℝ) ^ n
  push_cast; rw [pow_succ']; field_simp

lemma dyadicIci_refine (n k d : ℕ) : dyadicIci (n + d) (k * 2 ^ d) = dyadicIci n k := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [show n + (d + 1) = (n + d) + 1 by omega, pow_succ, ← mul_assoc, mul_comm (k * 2 ^ d) 2,
      dyadicIci_double, ih]

lemma dist_s3_le_two (x y : S3) : dist x y ≤ 2 := by
  change dist x.1 y.1 ≤ 2
  rw [dist_eq_norm]
  calc ‖x.1 - y.1‖ ≤ ‖x.1‖ + ‖y.1‖ := norm_sub_le x.1 y.1
    _ = 2 := by rw [mem_sphere_zero_iff_norm.mp x.2, mem_sphere_zero_iff_norm.mp y.2]; norm_num

/-- Dyadic lower approximation `⌊2^n t⌋ / 2^n` of `t ∈ [0, ∞)` at resolution `n`. -/
def dyadicApprox (n : ℕ) (t : Set.Ici (0 : ℝ)) : Set.Ici (0 : ℝ) :=
  dyadicIci n ⌊(2 : ℝ) ^ n * t.1⌋₊

lemma dyadicApprox_le (n : ℕ) (t : Set.Ici (0 : ℝ)) : (dyadicApprox n t).1 ≤ t.1 := by
  simp only [dyadicApprox, dyadicIci]; rw [div_le_iff₀ (by positivity), mul_comm t.1]
  exact Nat.floor_le (mul_nonneg (by positivity) (show (0 : ℝ) ≤ t.1 from t.2))

lemma sub_dyadicApprox_le (n : ℕ) (t : Set.Ici (0 : ℝ)) :
    t.1 - (dyadicApprox n t).1 ≤ 1 / (2 : ℝ) ^ n := by
  simp only [dyadicApprox, dyadicIci]
  have h1 : t.1 * (2 : ℝ) ^ n - (⌊(2 : ℝ) ^ n * t.1⌋₊ : ℝ) ≤ 1 := by
    linarith [Nat.lt_floor_add_one ((2 : ℝ) ^ n * t.1)]
  rw [le_div_iff₀ (by positivity)]
  calc (t.1 - (⌊(2 : ℝ) ^ n * t.1⌋₊ : ℝ) / (2 : ℝ) ^ n) * (2 : ℝ) ^ n
      = t.1 * (2 : ℝ) ^ n - (⌊(2 : ℝ) ^ n * t.1⌋₊ : ℝ) := by field_simp
    _ ≤ 1 := h1

lemma tendsto_dyadicApprox (t : Set.Ici (0 : ℝ)) :
    Tendsto (fun n : ℕ => (dyadicApprox n t).1) atTop (nhds t.1) := by
  refine tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero (g := fun n : ℕ => 1 / (2 : ℝ) ^ n) (fun _ => norm_nonneg _) (fun n => ?_) ?_)
  · rw [Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (dyadicApprox_le n t))]
    exact sub_dyadicApprox_le n t
  · simpa [one_div, inv_pow] using tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 2⁻¹) (by norm_num)

/-- Countable sequence of Hölder exponents `γ_m = 1/4 - 1/(4(m + 2))` increasing to `1/4`. -/
def holderExpSeq (m : ℕ) : ℝ := 1 / 4 - 1 / (4 * ((m : ℝ) + 2))

lemma holderExpSeq_pos (m : ℕ) : 0 < holderExpSeq m := by
  unfold holderExpSeq
  have h1 : 1 / (4 * ((m : ℝ) + 2)) ≤ 1 / 8 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith [Nat.cast_nonneg (α := ℝ) m]
  linarith

lemma holderExpSeq_lt (m : ℕ) : holderExpSeq m < 1 / 4 := by
  unfold holderExpSeq; linarith [show (0 : ℝ) < 1 / (4 * ((m : ℝ) + 2)) by positivity]

end
end EverythingIsALie.YangMills2D.DriverBrownian
