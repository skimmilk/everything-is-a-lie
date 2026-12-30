/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.PeierlsContour
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.DoubleWellExpBound
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.ZeroModeIdentities

/-!
# Sign-Conditioned Tail Suppression and Cell-Average Long-Range Order Helpers

Provides the modular proof components for volume-uniform spontaneous `ℤ₂` symmetry breaking:
1. `dyadic_rescale_r_unique`: uniqueness of the dyadic refinement exponent `r` with `x / (2^r)² ∈ (1/2, 2]`.
2. `cellAvgRep_comp_translate_origin_ae`: `cellAvgRep N 0 0 ∘ τ_{p/N} =ᵐ cellAvgRep N p`.
3. `ssb_tail_bound_helper`: 3-case Markov + Cauchy–Schwarz + Peierls suppression bound
   `μ_+.real {φ̄_{0,0} ≤ σ / 2} ≤ (34 + 8 √3 √C_e) exp (-(43 / 6000) σ²)`.
4. `ssb_cellAvg_lro_helper`: derives `σ² / 8 ≤ ∫ φ̄_{0,0} ω * φ̄_{0,0} (τ_b ω) ∂μ` from the
   sign-conditioned tail bound and the fourth-moment bound on `φ̄_{0,0}`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

theorem dyadic_rescale_r_unique {x : ℝ} {r₁ r₂ : ℕ}
    (h1a : 1 / 2 < x / ((2 ^ r₁ : ℕ) : ℝ) ^ 2) (h1b : x / ((2 ^ r₁ : ℕ) : ℝ) ^ 2 ≤ 2)
    (h2a : 1 / 2 < x / ((2 ^ r₂ : ℕ) : ℝ) ^ 2) (h2b : x / ((2 ^ r₂ : ℕ) : ℝ) ^ 2 ≤ 2) :
    r₁ = r₂ := by
  have hlt : ∀ {a b : ℕ}, a < b →
      1 / 2 < x / ((2 ^ a : ℕ) : ℝ) ^ 2 → x / ((2 ^ a : ℕ) : ℝ) ^ 2 ≤ 2 →
      1 / 2 < x / ((2 ^ b : ℕ) : ℝ) ^ 2 → False := fun {a b} hab _ ha2 hb1 => by
    have h4 : (4 : ℝ) * ((2 ^ a : ℕ) : ℝ) ^ 2 ≤ ((2 ^ b : ℕ) : ℝ) ^ 2 := by
      have hn : 2 * 2 ^ a ≤ 2 ^ b := by
        rw [mul_comm, ← pow_succ]; exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hr : (2 : ℝ) * ((2 ^ a : ℕ) : ℝ) ≤ ((2 ^ b : ℕ) : ℝ) := by exact_mod_cast hn
      nlinarith [sq_nonneg ((2 ^ a : ℕ) : ℝ)]
    have hx_pos : 0 < x := by
      have : 0 < ((2 ^ b : ℕ) : ℝ) ^ 2 := by positivity
      have := (lt_div_iff₀ this).mp hb1; nlinarith
    have hdiv : x / ((2 ^ b : ℕ) : ℝ) ^ 2 ≤ x / (4 * ((2 ^ a : ℕ) : ℝ) ^ 2) :=
      div_le_div_of_nonneg_left hx_pos.le (by positivity) h4
    have hdiv4 : x / (4 * ((2 ^ a : ℕ) : ℝ) ^ 2) = (x / ((2 ^ a : ℕ) : ℝ) ^ 2) / 4 := by ring
    linarith
  rcases lt_trichotomy r₁ r₂ with h | h | h
  · exact absurd h (fun h => hlt h h1a h1b h2a)
  · exact h
  · exact absurd h (fun h => hlt h h2a h2b h1a)

theorem cellAvgRep_comp_translate_origin_ae {N : ℕ} (hN : 1 ≤ N) {m₀ : ℝ} (hm₀ : 0 < m₀)
    (p : Fin N × Fin N) :
    (fun ω => cellAvgRep N hN m₀ hm₀ 0 0 (gffTranslate ((p.1.1 : ℝ) / (N : ℝ), (p.2.1 : ℝ) / (N : ℝ)) ω)) =ᵐ[torusGFFMeasure N hN m₀ hm₀]
      cellAvgRep N hN m₀ hm₀ p.1.1 p.2.1 := by
  have hNm : 0 < torusMass N m₀ := torusMass_pos hN hm₀
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let sh : ℝ × ℝ := ((p.1.1 : ℝ) / (N : ℝ), (p.2.1 : ℝ) / (N : ℝ))
  let sfun : ℝ × ℝ → ℝ × ℝ := fun y => fractPt (y.1 - sh.1, y.2 - sh.2)
  have hsfun_m : Measurable sfun := measurable_fractPt.comp ((measurable_fst.sub measurable_const).prodMk (measurable_snd.sub measurable_const))
  have hcomp := wickSmearedLimit_comp_mp hNm le_rfl (gffTranslateEquiv sh)
    (measurePreserving_gffTranslate (torusMass N m₀) hNm sh)
    (measurable_cellInd N 0 0) ((measurable_cellInd N 0 0).comp hsfun_m)
    (sq_nonneg (N : ℝ)) (sq_nonneg (N : ℝ))
    (fun y _ => abs_cellInd_le N 0 0 y) (fun y _ => abs_cellInd_le N 0 0 _)
    (fun K ω => wickSmeared_translate (torusMass N m₀) K 1 sh (measurable_cellInd N 0 0) (sq_nonneg (N : ℝ)) (fun y _ => abs_cellInd_le N 0 0 y) ω)
  have htest_ae : (fun y => cellInd N 0 0 (sfun y)) =ᵐ[volume.restrict unitSquare] cellInd N p.1.1 p.2.1 := by
    have hz1 : ∀ c : ℝ, volume {y : ℝ × ℝ | y.1 = c} = 0 := fun c => by
      rw [show {y : ℝ × ℝ | y.1 = c} = {c} ×ˢ (Set.univ : Set ℝ) by ext ⟨a, b⟩; simp,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    have hz2 : ∀ c : ℝ, volume {y : ℝ × ℝ | y.2 = c} = 0 := fun c => by
      rw [show {y : ℝ × ℝ | y.2 = c} = (Set.univ : Set ℝ) ×ˢ {c} by ext ⟨a, b⟩; simp,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    filter_upwards [ae_restrict_mem measurableSet_unitSquare,
      ae_restrict_of_ae (by rw [ae_iff]; simpa using hz1 0 : ∀ᵐ y : ℝ × ℝ, y.1 ≠ 0),
      ae_restrict_of_ae (by rw [ae_iff]; simpa using hz1 1 : ∀ᵐ y : ℝ × ℝ, y.1 ≠ 1),
      ae_restrict_of_ae (by rw [ae_iff]; simpa using hz1 sh.1 : ∀ᵐ y : ℝ × ℝ, y.1 ≠ sh.1),
      ae_restrict_of_ae (by rw [ae_iff]; simpa using hz2 0 : ∀ᵐ y : ℝ × ℝ, y.2 ≠ 0),
      ae_restrict_of_ae (by rw [ae_iff]; simpa using hz2 1 : ∀ᵐ y : ℝ × ℝ, y.2 ≠ 1),
      ae_restrict_of_ae (by rw [ae_iff]; simpa using hz2 sh.2 : ∀ᵐ y : ℝ × ℝ, y.2 ≠ sh.2)] with y hy hz01 hz11 ha1 hz02 hz12 ha2
    have h1d : ∀ (j : Fin N) (t : ℝ), 0 < t → t < 1 → t ≠ (j.1 : ℝ) / (N : ℝ) →
        (0 ≤ Int.fract (t - (j.1 : ℝ) / (N : ℝ)) ∧ Int.fract (t - (j.1 : ℝ) / (N : ℝ)) ≤ (N : ℝ)⁻¹ ↔
          (j.1 : ℝ) * (N : ℝ)⁻¹ ≤ t ∧ t ≤ ((j.1 : ℝ) + 1) * (N : ℝ)⁻¹) := fun j t ht0 ht1 hne0 => by
      have hj_lt : (j.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast j.isLt
      have hj_nn : (0 : ℝ) ≤ (j.1 : ℝ) := Nat.cast_nonneg _
      have hsh_nn : 0 ≤ (j.1 : ℝ) / (N : ℝ) := div_nonneg hj_nn hNpos.le
      have hsh_lt : (j.1 : ℝ) / (N : ℝ) < 1 := (div_lt_one hNpos).mpr (by linarith)
      rcases lt_or_gt_of_ne hne0 with hlt | hgt
      · have hfr : Int.fract (t - (j.1 : ℝ) / (N : ℝ)) = t - (j.1 : ℝ) / (N : ℝ) + 1 := by
          conv_lhs => rw [show t - (j.1 : ℝ) / (N : ℝ) = (t - (j.1 : ℝ) / (N : ℝ) + 1) + ((-1 : ℤ) : ℝ) by push_cast; ring]
          rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩]
        rw [hfr]; constructor
        · rintro ⟨_, hle⟩; exfalso
          have h1 : (j.1 : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ ≤ 1 := by
            rw [div_eq_mul_inv, show (j.1 : ℝ) * (N : ℝ)⁻¹ + (N : ℝ)⁻¹ = ((j.1 : ℝ) + 1) * (N : ℝ)⁻¹ by ring]
            exact (mul_inv_le_iff₀ hNpos).mpr (by linarith)
          linarith
        · rintro ⟨hge, _⟩; rw [div_eq_mul_inv] at hlt; linarith
      · have hfr : Int.fract (t - (j.1 : ℝ) / (N : ℝ)) = t - (j.1 : ℝ) / (N : ℝ) :=
          Int.fract_eq_self.mpr ⟨by linarith, by linarith⟩
        rw [hfr, div_eq_mul_inv]
        constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
    have hc1 := h1d p.1 y.1 (lt_of_le_of_ne hy.1.1 (Ne.symm hz01)) (lt_of_le_of_ne hy.1.2 hz11) ha1
    have hc2 := h1d p.2 y.2 (lt_of_le_of_ne hy.2.1 (Ne.symm hz02)) (lt_of_le_of_ne hy.2.2 hz12) ha2
    dsimp only [sfun, fractPt]; unfold cellInd
    simp only [Nat.cast_zero, zero_mul, zero_add, one_mul]
    by_cases h : (0 : ℝ) ≤ Int.fract (y.1 - sh.1) ∧ Int.fract (y.1 - sh.1) ≤ (N : ℝ)⁻¹ ∧
        (0 : ℝ) ≤ Int.fract (y.2 - sh.2) ∧ Int.fract (y.2 - sh.2) ≤ (N : ℝ)⁻¹
    · have h' : (p.1.1 : ℝ) * (N : ℝ)⁻¹ ≤ y.1 ∧ y.1 ≤ ((p.1.1 : ℝ) + 1) * (N : ℝ)⁻¹ ∧
          (p.2.1 : ℝ) * (N : ℝ)⁻¹ ≤ y.2 ∧ y.2 ≤ ((p.2.1 : ℝ) + 1) * (N : ℝ)⁻¹ :=
        ⟨(hc1.mp ⟨h.1, h.2.1⟩).1, (hc1.mp ⟨h.1, h.2.1⟩).2, (hc2.mp ⟨h.2.2.1, h.2.2.2⟩).1, (hc2.mp ⟨h.2.2.1, h.2.2.2⟩).2⟩
      rw [if_pos h, if_pos h']
    · have h' : ¬ ((p.1.1 : ℝ) * (N : ℝ)⁻¹ ≤ y.1 ∧ y.1 ≤ ((p.1.1 : ℝ) + 1) * (N : ℝ)⁻¹ ∧
          (p.2.1 : ℝ) * (N : ℝ)⁻¹ ≤ y.2 ∧ y.2 ≤ ((p.2.1 : ℝ) + 1) * (N : ℝ)⁻¹) := fun ⟨a1, a2, b1, b2⟩ =>
        h ⟨(hc1.mpr ⟨a1, a2⟩).1, (hc1.mpr ⟨a1, a2⟩).2, (hc2.mpr ⟨b1, b2⟩).1, (hc2.mpr ⟨b1, b2⟩).2⟩
      rw [if_neg h, if_neg h']
  have hlp := wickSmearedLimit_ae_eq_of_ae_test hNm le_rfl ((measurable_cellInd N 0 0).comp hsfun_m)
    (measurable_cellInd N p.1.1 p.2.1) (sq_nonneg (N : ℝ)) (sq_nonneg (N : ℝ))
    (fun y _ => abs_cellInd_le N 0 0 _) (fun y _ => abs_cellInd_le N p.1.1 p.2.1 y) htest_ae
  filter_upwards [(measurePreserving_gffTranslate _ hNm sh).quasiMeasurePreserving.ae
      (wickLimitRep_ae_eq _ hNm le_rfl (measurable_cellInd N 0 0) (sq_nonneg (N : ℝ)) (fun y _ => abs_cellInd_le N 0 0 y)),
    hcomp, wickLimitRep_ae_eq _ hNm le_rfl (measurable_cellInd N p.1.1 p.2.1) (sq_nonneg (N : ℝ)) (fun y _ => abs_cellInd_le N p.1.1 p.2.1 y)] with ω a1 a2 a3
  dsimp only [cellAvgRep]; rw [a1]
  have a2' : (wickSmearedLimit _ hNm le_rfl (measurable_cellInd N 0 0) _ _ : GFFSample → ℝ) (gffTranslate sh ω) = _ := a2
  rw [a2', hlp, ← a3]

theorem ssb_tail_bound_helper {N : ℕ} (hN : 1 ≤ N) {σ C_e : ℝ} (hσ2 : 2 ≤ σ) (hCe_pos : 0 < C_e)
    (μ μp : Measure GFFSample) [IsProbabilityMeasure μ] [IsProbabilityMeasure μp]
    (hμp_def : μp = (2 : ℝ≥0∞) • μ.restrict zeroModePosSet)
    (hμp_le : μp ≤ (2 : ℝ≥0∞) • μ)
    (φbar : Fin N × Fin N → GFFSample → ℝ) (hφ_meas : ∀ p, Measurable (φbar p))
    (hsum_ae : (fun ω => ((N : ℝ) ^ 2)⁻¹ * ∑ q : Fin N × Fin N, φbar q ω) =ᵐ[μ] fun ω => ω (0, 0))
    (hφbar_sq : ∀ p : Fin N × Fin N, Integrable (fun ω => (φbar p ω) ^ 2) μ ∧
      ∫ ω, (φbar p ω) ^ 2 ∂μ ≤ 4 * C_e * Real.exp ((1 / 600 : ℝ) * σ ^ 2))
    (hopp : ∀ p q : Fin N × Fin N, μ.real {ω | 0 < φbar p ω ∧ φbar q ω ≤ 0} ≤ 3 * Real.exp (-(2 / 125 : ℝ) * σ ^ 2))
    (hsmall : ∀ p : Fin N × Fin N, μ.real {ω | |φbar p ω| ≤ σ / 2} ≤ Real.exp (-(2 / 125 : ℝ) * σ ^ 2)) :
    let p0 : Fin N × Fin N := (⟨0, by omega⟩, ⟨0, by omega⟩)
    μp.real {ω | φbar p0 ω ≤ σ / 2} ≤ (34 + 8 * Real.sqrt 3 * Real.sqrt C_e) * Real.exp (-(43 / 6000 : ℝ) * σ ^ 2) := by
  intro p0
  let φ0 := φbar p0
  have hN2_pos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  let E1 : Set GFFSample := {ω | (1 / 4 : ℝ) ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ q : Fin N × Fin N,
    ({ω' | 0 < φbar q ω' ∧ φ0 ω' ≤ 0} : Set GFFSample).indicator (fun _ => (1 : ℝ)) ω}
  let E2 : Set GFFSample := {ω | (1 / 4 : ℝ) ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ q : Fin N × Fin N,
    ({ω' | |φbar q ω'| ≤ σ / 2} : Set GFFSample).indicator (fun _ => (1 : ℝ)) ω}
  let E3 : Set GFFSample := {ω | σ / 4 ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ q : Fin N × Fin N,
    ({ω' | 0 < φbar q ω' ∧ φ0 ω' ≤ 0} : Set GFFSample).indicator (fun ω' => |φbar q ω'|) ω}
  have hcov_ae : ∀ᵐ ω ∂μ, (0 < ω (0, 0) ∧ φ0 ω ≤ 0) → ω ∈ E1 ∪ E2 ∪ E3 := hsum_ae.mono fun ω hω ⟨h0pos, hφ0le⟩ => by
    by_contra hnot
    simp only [Set.mem_union, not_or] at hnot
    rcases hnot with ⟨⟨hnot1, hnot2⟩, hnot3⟩
    have h1 : ((N : ℝ) ^ 2)⁻¹ * ∑ q : Fin N × Fin N, ({ω' | 0 < φbar q ω' ∧ φ0 ω' ≤ 0} : Set GFFSample).indicator (fun _ => (1 : ℝ)) ω < 1 / 4 := lt_of_not_ge hnot1
    have h2 : ((N : ℝ) ^ 2)⁻¹ * ∑ q : Fin N × Fin N, ({ω' | |φbar q ω'| ≤ σ / 2} : Set GFFSample).indicator (fun _ => (1 : ℝ)) ω < 1 / 4 := lt_of_not_ge hnot2
    have h3 : ((N : ℝ) ^ 2)⁻¹ * ∑ q : Fin N × Fin N, ({ω' | 0 < φbar q ω' ∧ φ0 ω' ≤ 0} : Set GFFSample).indicator (fun ω' => |φbar q ω'|) ω < σ / 4 := lt_of_not_ge hnot3
    have hpt : ∀ q : Fin N × Fin N, φbar q ω ≤
        ({ω' | 0 < φbar q ω' ∧ φ0 ω' ≤ 0} : Set GFFSample).indicator (fun ω' => |φbar q ω'|) ω -
        (σ / 2) * (1 - ({ω' | 0 < φbar q ω' ∧ φ0 ω' ≤ 0} : Set GFFSample).indicator (fun _ => (1 : ℝ)) ω -
          ({ω' | |φbar q ω'| ≤ σ / 2} : Set GFFSample).indicator (fun _ => (1 : ℝ)) ω) := fun q => by
      by_cases hp : 0 < φbar q ω
      · have hmem : ω ∈ {ω' | 0 < φbar q ω' ∧ φ0 ω' ≤ 0} := ⟨hp, hφ0le⟩
        rw [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem, abs_of_pos hp]
        have hnn : 0 ≤ ({ω' | |φbar q ω'| ≤ σ / 2} : Set GFFSample).indicator (fun _ => (1 : ℝ)) ω := by
          by_cases h : |φbar q ω| ≤ σ / 2 <;> simp [Set.indicator, h]
        nlinarith
      · have hnotm : ω ∉ {ω' | 0 < φbar q ω' ∧ φ0 ω' ≤ 0} := fun h => hp h.1
        rw [Set.indicator_of_notMem hnotm, Set.indicator_of_notMem hnotm, zero_sub]
        by_cases hsm : |φbar q ω| ≤ σ / 2
        · rw [Set.indicator_of_mem (show ω ∈ {ω' | |φbar q ω'| ≤ σ / 2} from hsm)]; linarith
        · rw [Set.indicator_of_notMem (show ω ∉ {ω' | |φbar q ω'| ≤ σ / 2} from hsm)]
          have hle0 : φbar q ω ≤ 0 := not_lt.mp hp
          have hgt : σ / 2 < |φbar q ω| := not_le.mp hsm
          rw [abs_of_nonpos hle0] at hgt; linarith
    have hsum_le : ((N : ℝ) ^ 2)⁻¹ * ∑ q : Fin N × Fin N, φbar q ω ≤
        (((N : ℝ) ^ 2)⁻¹ * ∑ q : Fin N × Fin N, ({ω' | 0 < φbar q ω' ∧ φ0 ω' ≤ 0} : Set GFFSample).indicator (fun ω' => |φbar q ω'|) ω) -
        (σ / 2) * (1 - (((N : ℝ) ^ 2)⁻¹ * ∑ q : Fin N × Fin N, ({ω' | 0 < φbar q ω' ∧ φ0 ω' ≤ 0} : Set GFFSample).indicator (fun _ => (1 : ℝ)) ω) -
          (((N : ℝ) ^ 2)⁻¹ * ∑ q : Fin N × Fin N, ({ω' | |φbar q ω'| ≤ σ / 2} : Set GFFSample).indicator (fun _ => (1 : ℝ)) ω)) := by
      have hs := Finset.sum_le_sum (s := (Finset.univ : Finset (Fin N × Fin N))) fun q _ => hpt q
      refine (mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hN2_pos.le)).trans_eq ?_
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
      have hNcard : ((N * N : ℕ) : ℝ) = (N : ℝ) ^ 2 := by push_cast; ring
      rw [hNcard]; field_simp [hN2_pos.ne']
    dsimp only at hω; rw [hω] at hsum_le; nlinarith only [h0pos, h1, h2, h3, hsum_le, hσ2]
  have hAq_m : ∀ q : Fin N × Fin N, MeasurableSet {ω' | 0 < φbar q ω' ∧ φ0 ω' ≤ 0} := fun q =>
    (measurableSet_lt measurable_const (hφ_meas q)).inter (measurableSet_le (hφ_meas p0) measurable_const)
  have hBq_m : ∀ q : Fin N × Fin N, MeasurableSet {ω' | |φbar q ω'| ≤ σ / 2} := fun q =>
    measurableSet_le (hφ_meas q).abs measurable_const
  have hE1_bd : μ.real E1 ≤ 12 * Real.exp (-(2 / 125 : ℝ) * σ ^ 2) := by
    let Y1 : GFFSample → ℝ := fun ω => ((N : ℝ) ^ 2)⁻¹ * ∑ q : Fin N × Fin N,
      ({ω' | 0 < φbar q ω' ∧ φ0 ω' ≤ 0} : Set GFFSample).indicator (fun _ => (1 : ℝ)) ω
    have hY1_int : Integrable Y1 μ := (integrable_finsetSum Finset.univ fun q _ => (integrable_const (1 : ℝ)).indicator (hAq_m q)).const_mul _
    have hE1_m : MeasurableSet E1 := measurableSet_le measurable_const
      ((Finset.measurable_sum Finset.univ fun q _ => measurable_const.indicator (hAq_m q)).const_mul _)
    have hmark : (1 / 4 : ℝ) * μ.real E1 ≤ ∫ ω, Y1 ω ∂μ := by
      calc (1 / 4 : ℝ) * μ.real E1 = ∫ ω, E1.indicator (fun _ => (1 / 4 : ℝ)) ω ∂μ := by
            rw [integral_indicator_const _ hE1_m, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω, Y1 ω ∂μ := integral_mono ((integrable_const _).indicator hE1_m) hY1_int fun ω => by
            by_cases h : ω ∈ E1
            · rw [Set.indicator_of_mem h]; exact h
            · rw [Set.indicator_of_notMem h]; exact mul_nonneg (inv_nonneg.mpr hN2_pos.le)
                (Finset.sum_nonneg fun q _ => by by_cases hm : ω ∈ {ω' | 0 < φbar q ω' ∧ φ0 ω' ≤ 0} <;> simp [Set.indicator, hm])
    have hEY1 : ∫ ω, Y1 ω ∂μ ≤ 3 * Real.exp (-(2 / 125 : ℝ) * σ ^ 2) := by
      dsimp only [Y1]; rw [integral_const_mul, integral_finsetSum Finset.univ fun q _ => (integrable_const (1 : ℝ)).indicator (hAq_m q)]
      have hterm : ∀ q : Fin N × Fin N, ∫ ω, ({ω' | 0 < φbar q ω' ∧ φ0 ω' ≤ 0} : Set GFFSample).indicator (fun _ => (1 : ℝ)) ω ∂μ =
          μ.real {ω' | 0 < φbar q ω' ∧ φ0 ω' ≤ 0} := fun q => integral_indicator_one (hAq_m q)
      rw [Finset.sum_congr rfl fun q _ => hterm q]
      calc ((N : ℝ) ^ 2)⁻¹ * ∑ q : Fin N × Fin N, μ.real {ω' | 0 < φbar q ω' ∧ φ0 ω' ≤ 0}
          ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ _q : Fin N × Fin N, (3 * Real.exp (-(2 / 125 : ℝ) * σ ^ 2)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => hopp q p0) (inv_nonneg.mpr hN2_pos.le)
        _ = 3 * Real.exp (-(2 / 125 : ℝ) * σ ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
            have hNcard : ((N * N : ℕ) : ℝ) = (N : ℝ) ^ 2 := by push_cast; ring
            rw [hNcard, ← mul_assoc, inv_mul_cancel₀ hN2_pos.ne', one_mul]
    linarith only [hmark, hEY1]
  have hE2_bd : μ.real E2 ≤ 4 * Real.exp (-(2 / 125 : ℝ) * σ ^ 2) := by
    let Y2 : GFFSample → ℝ := fun ω => ((N : ℝ) ^ 2)⁻¹ * ∑ q : Fin N × Fin N,
      ({ω' | |φbar q ω'| ≤ σ / 2} : Set GFFSample).indicator (fun _ => (1 : ℝ)) ω
    have hY2_int : Integrable Y2 μ := (integrable_finsetSum Finset.univ fun q _ => (integrable_const (1 : ℝ)).indicator (hBq_m q)).const_mul _
    have hE2_m : MeasurableSet E2 := measurableSet_le measurable_const
      ((Finset.measurable_sum Finset.univ fun q _ => measurable_const.indicator (hBq_m q)).const_mul _)
    have hmark : (1 / 4 : ℝ) * μ.real E2 ≤ ∫ ω, Y2 ω ∂μ := by
      calc (1 / 4 : ℝ) * μ.real E2 = ∫ ω, E2.indicator (fun _ => (1 / 4 : ℝ)) ω ∂μ := by
            rw [integral_indicator_const _ hE2_m, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω, Y2 ω ∂μ := integral_mono ((integrable_const _).indicator hE2_m) hY2_int fun ω => by
            by_cases h : ω ∈ E2
            · rw [Set.indicator_of_mem h]; exact h
            · rw [Set.indicator_of_notMem h]; exact mul_nonneg (inv_nonneg.mpr hN2_pos.le)
                (Finset.sum_nonneg fun q _ => by by_cases hm : ω ∈ {ω' | |φbar q ω'| ≤ σ / 2} <;> simp [Set.indicator, hm])
    have hEY2 : ∫ ω, Y2 ω ∂μ ≤ Real.exp (-(2 / 125 : ℝ) * σ ^ 2) := by
      dsimp only [Y2]; rw [integral_const_mul, integral_finsetSum Finset.univ fun q _ => (integrable_const (1 : ℝ)).indicator (hBq_m q)]
      have hterm : ∀ q : Fin N × Fin N, ∫ ω, ({ω' | |φbar q ω'| ≤ σ / 2} : Set GFFSample).indicator (fun _ => (1 : ℝ)) ω ∂μ =
          μ.real {ω' | |φbar q ω'| ≤ σ / 2} := fun q => integral_indicator_one (hBq_m q)
      rw [Finset.sum_congr rfl fun q _ => hterm q]
      calc ((N : ℝ) ^ 2)⁻¹ * ∑ q : Fin N × Fin N, μ.real {ω' | |φbar q ω'| ≤ σ / 2}
          ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ _q : Fin N × Fin N, Real.exp (-(2 / 125 : ℝ) * σ ^ 2) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => hsmall q) (inv_nonneg.mpr hN2_pos.le)
        _ = Real.exp (-(2 / 125 : ℝ) * σ ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
            have hNcard : ((N * N : ℕ) : ℝ) = (N : ℝ) ^ 2 := by push_cast; ring
            rw [hNcard, ← mul_assoc, inv_mul_cancel₀ hN2_pos.ne', one_mul]
    linarith only [hmark, hEY2]
  have hE3_bd : μ.real E3 ≤ 4 * Real.sqrt 3 * Real.sqrt C_e * Real.exp (-(43 / 6000 : ℝ) * σ ^ 2) := by
    let Y3 : GFFSample → ℝ := fun ω => ((N : ℝ) ^ 2)⁻¹ * ∑ q : Fin N × Fin N,
      ({ω' | 0 < φbar q ω' ∧ φ0 ω' ≤ 0} : Set GFFSample).indicator (fun ω' => |φbar q ω'|) ω
    have hq_int : ∀ q : Fin N × Fin N, Integrable (({ω' | 0 < φbar q ω' ∧ φ0 ω' ≤ 0} : Set GFFSample).indicator (fun ω' => |φbar q ω'|)) μ := fun q =>
      ((integrable_const (1 : ℝ)).add (hφbar_sq q).1).mono' ((hφ_meas q).abs.indicator (hAq_m q)).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, Pi.add_apply]; by_cases h : ω ∈ {ω' | 0 < φbar q ω' ∧ φ0 ω' ≤ 0}
          · rw [Set.indicator_of_mem h, abs_abs]; nlinarith [sq_nonneg (|φbar q ω| - 1), sq_abs (φbar q ω)]
          · rw [Set.indicator_of_notMem h, abs_zero]; positivity)
    have hY3_int : Integrable Y3 μ := (integrable_finsetSum Finset.univ fun q _ => hq_int q).const_mul _
    have hE3_m : MeasurableSet E3 := measurableSet_le measurable_const
      ((Finset.measurable_sum Finset.univ fun q _ => (hφ_meas q).abs.indicator (hAq_m q)).const_mul _)
    have hmark : (σ / 4) * μ.real E3 ≤ ∫ ω, Y3 ω ∂μ := by
      calc (σ / 4) * μ.real E3 = ∫ ω, E3.indicator (fun _ => σ / 4) ω ∂μ := by
            rw [integral_indicator_const _ hE3_m, smul_eq_mul, mul_comm]
        _ ≤ ∫ ω, Y3 ω ∂μ := integral_mono ((integrable_const _).indicator hE3_m) hY3_int fun ω => by
            by_cases h : ω ∈ E3
            · rw [Set.indicator_of_mem h]; exact h
            · rw [Set.indicator_of_notMem h]; exact mul_nonneg (inv_nonneg.mpr hN2_pos.le)
                (Finset.sum_nonneg fun q _ => by by_cases hm : ω ∈ {ω' | 0 < φbar q ω' ∧ φ0 ω' ≤ 0} <;> simp [Set.indicator, hm])
    have hterm_cs : ∀ q : Fin N × Fin N,
        ∫ ω, ({ω' | 0 < φbar q ω' ∧ φ0 ω' ≤ 0} : Set GFFSample).indicator (fun ω' => |φbar q ω'|) ω ∂μ ≤
          2 * Real.sqrt 3 * Real.sqrt C_e * Real.exp (-(43 / 6000 : ℝ) * σ ^ 2) := fun q => by
      let A := {ω' : GFFSample | 0 < φbar q ω' ∧ φ0 ω' ≤ 0}
      have hrew : (fun ω => A.indicator (fun ω' => |φbar q ω'|) ω) =
          fun ω => A.indicator (fun _ => (1 : ℝ)) ω * |φbar q ω| := funext fun ω => by
        by_cases h : ω ∈ A <;> simp [Set.indicator, h]
      rw [hrew]
      have h1_sq_int : Integrable (fun ω => (A.indicator (fun _ => (1 : ℝ)) ω) ^ 2) μ :=
        ((integrable_const (1 : ℝ)).indicator (hAq_m q)).congr (Eventually.of_forall fun ω => by
          change A.indicator (fun _ => (1 : ℝ)) ω = (A.indicator (fun _ => (1 : ℝ)) ω) ^ 2
          by_cases h : ω ∈ A <;> [rw [Set.indicator_of_mem h]; rw [Set.indicator_of_notMem h]] <;> ring)
      have hcs := integral_mul_cauchy_schwarz (μ := μ) (measurable_const.indicator (hAq_m q)) (hφ_meas q).abs
        h1_sq_int ((hφbar_sq q).1.congr (Eventually.of_forall fun ω => (sq_abs _).symm))
      have h1sq : ∫ ω, (A.indicator (fun _ => (1 : ℝ)) ω) ^ 2 ∂μ = μ.real A := by
        rw [show (fun ω => (A.indicator (fun _ => (1 : ℝ)) ω) ^ 2) = A.indicator (fun _ => (1 : ℝ)) from funext fun ω => by
          by_cases h : ω ∈ A <;> [rw [Set.indicator_of_mem h]; rw [Set.indicator_of_notMem h]] <;> ring]
        exact integral_indicator_one (hAq_m q)
      have h2sq : ∫ ω, |φbar q ω| ^ 2 ∂μ ≤ 4 * C_e * Real.exp ((1 / 600 : ℝ) * σ ^ 2) := by simp_rw [sq_abs]; exact (hφbar_sq q).2
      have hprod : (∫ ω, A.indicator (fun _ => (1 : ℝ)) ω * |φbar q ω| ∂μ) ^ 2 ≤
          (2 * Real.sqrt 3 * Real.sqrt C_e * Real.exp (-(43 / 6000 : ℝ) * σ ^ 2)) ^ 2 := by
        refine hcs.trans ?_; rw [h1sq]
        calc μ.real A * ∫ ω, |φbar q ω| ^ 2 ∂μ
            ≤ (3 * Real.exp (-(2 / 125 : ℝ) * σ ^ 2)) * (4 * C_e * Real.exp ((1 / 600 : ℝ) * σ ^ 2)) :=
              mul_le_mul (hopp q p0) h2sq (integral_nonneg fun _ => sq_nonneg _) (by positivity)
          _ = (2 * Real.sqrt 3 * Real.sqrt C_e * Real.exp (-(43 / 6000 : ℝ) * σ ^ 2)) ^ 2 := by
              rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt hCe_pos.le,
                ← Real.exp_nat_mul, show (2 : ℕ) * (-(43 / 6000 : ℝ) * σ ^ 2) = -(2 / 125 : ℝ) * σ ^ 2 + (1 / 600 : ℝ) * σ ^ 2 by push_cast; ring,
                Real.exp_add]; ring
      have hnn_l : 0 ≤ ∫ ω, A.indicator (fun _ => (1 : ℝ)) ω * |φbar q ω| ∂μ :=
        integral_nonneg fun ω => mul_nonneg (by by_cases h : ω ∈ A <;> simp [Set.indicator, h]) (abs_nonneg _)
      nlinarith only [hprod, hnn_l, show (0 : ℝ) ≤ 2 * Real.sqrt 3 * Real.sqrt C_e * Real.exp (-(43 / 6000 : ℝ) * σ ^ 2) by positivity]
    have hEY3 : ∫ ω, Y3 ω ∂μ ≤ 2 * Real.sqrt 3 * Real.sqrt C_e * Real.exp (-(43 / 6000 : ℝ) * σ ^ 2) := by
      dsimp only [Y3]; rw [integral_const_mul, integral_finsetSum Finset.univ fun q _ => hq_int q]
      calc ((N : ℝ) ^ 2)⁻¹ * ∑ q : Fin N × Fin N, ∫ ω, _ ∂μ
          ≤ ((N : ℝ) ^ 2)⁻¹ * ∑ _q : Fin N × Fin N, (2 * Real.sqrt 3 * Real.sqrt C_e * Real.exp (-(43 / 6000 : ℝ) * σ ^ 2)) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun q _ => hterm_cs q) (inv_nonneg.mpr hN2_pos.le)
        _ = 2 * Real.sqrt 3 * Real.sqrt C_e * Real.exp (-(43 / 6000 : ℝ) * σ ^ 2) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
            have hNcard : ((N * N : ℕ) : ℝ) = (N : ℝ) ^ 2 := by push_cast; ring
            rw [hNcard, ← mul_assoc, inv_mul_cancel₀ hN2_pos.ne', one_mul]
    have hmul : (1 / 2 : ℝ) * μ.real E3 ≤ (σ / 4) * μ.real E3 :=
      mul_le_mul_of_nonneg_right (by linarith only [hσ2]) measureReal_nonneg
    linarith only [hmul, hmark, hEY3]
  have hexp_cmp : Real.exp (-(2 / 125 : ℝ) * σ ^ 2) ≤ Real.exp (-(43 / 6000 : ℝ) * σ ^ 2) :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg σ])
  have hneg_bd : μ.real {ω | 0 < ω (0, 0) ∧ φ0 ω ≤ 0} ≤
      (16 + 4 * Real.sqrt 3 * Real.sqrt C_e) * Real.exp (-(43 / 6000 : ℝ) * σ ^ 2) := by
    have h1 : μ.real {ω | 0 < ω (0, 0) ∧ φ0 ω ≤ 0} ≤ μ.real (E1 ∪ E2 ∪ E3) := by
      rw [Measure.real, Measure.real]; exact ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono_ae hcov_ae)
    have h2 : μ.real (E1 ∪ E2 ∪ E3) ≤ μ.real E1 + μ.real E2 + μ.real E3 :=
      (measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl)
    linarith only [h1, h2, hE1_bd, hE2_bd, hE3_bd, hexp_cmp]
  have hsplit_half : μp.real {ω | φ0 ω ≤ σ / 2} ≤ μp.real {ω | φ0 ω ≤ 0} + μp.real {ω | |φ0 ω| ≤ σ / 2} := by
    have hsub : {ω : GFFSample | φ0 ω ≤ σ / 2} ⊆ {ω | φ0 ω ≤ 0} ∪ {ω | |φ0 ω| ≤ σ / 2} := fun ω hω => by
      by_cases h0 : φ0 ω ≤ 0
      · exact Or.inl h0
      · exact Or.inr (show |φ0 ω| ≤ σ / 2 by rw [abs_of_pos (not_le.mp h0)]; exact hω)
    exact (measureReal_mono hsub (measure_ne_top μp _)).trans (measureReal_union_le _ _)
  have hμp_le0 : μp.real {ω | φ0 ω ≤ 0} = 2 * μ.real {ω | 0 < ω (0, 0) ∧ φ0 ω ≤ 0} := by
    have hset : {ω : GFFSample | φ0 ω ≤ 0} ∩ zeroModePosSet = {ω | 0 < ω (0, 0) ∧ φ0 ω ≤ 0} := by
      ext ω; simp [zeroModePosSet, and_comm]
    rw [hμp_def, Measure.real, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (measurableSet_le (hφ_meas p0) measurable_const),
      hset, ENNReal.toReal_mul, show (2 : ℝ≥0∞).toReal = 2 by norm_num]; rfl
  have hμp_sm : μp.real {ω | |φ0 ω| ≤ σ / 2} ≤ 2 * μ.real {ω | |φ0 ω| ≤ σ / 2} := by
    have h1 : μp {ω | |φ0 ω| ≤ σ / 2} ≤ (2 : ℝ≥0∞) * μ {ω | |φ0 ω| ≤ σ / 2} := hμp_le _
    rw [Measure.real, Measure.real]
    calc (μp {ω | |φ0 ω| ≤ σ / 2}).toReal ≤ ((2 : ℝ≥0∞) * μ {ω | |φ0 ω| ≤ σ / 2}).toReal :=
          ENNReal.toReal_mono (ENNReal.mul_ne_top (by norm_num) (measure_ne_top μ _)) h1
      _ = 2 * (μ {ω | |φ0 ω| ≤ σ / 2}).toReal := by rw [ENNReal.toReal_mul]; norm_num
  have hsm0 : μ.real {ω | |φ0 ω| ≤ σ / 2} ≤ Real.exp (-(2 / 125 : ℝ) * σ ^ 2) := hsmall p0
  linarith only [hsplit_half, hμp_le0, hneg_bd, hμp_sm, hsm0, hexp_cmp]

/-- Derives the uniform 2-point cell-average lower bound `σ² / 8 ≤ ∫ φ0 ω * φ0 (τ_b ω) ∂μp`
from the sign-conditioned tail bound and the 4th-moment bound on `φ0`. -/
theorem ssb_cellAvg_lro_plus_helper {σ C_e A_tail : ℝ} (hσ2 : 2 ≤ σ) (hCe_pos : 0 < C_e) (hA_pos : 0 < A_tail)
    (hAtail_le : A_tail * Real.exp (-(43 / 6000 : ℝ) * σ ^ 2) ≤ 1 / 8)
    (hBerr_le : Real.sqrt (2 * A_tail) * Real.sqrt (96 * C_e) * Real.exp (-(11 / 4000 : ℝ) * σ ^ 2) ≤ 1 / 4)
    (μp : Measure GFFSample) [IsProbabilityMeasure μp]
    (φ0 : GFFSample → ℝ) (hφ0_m : Measurable φ0)
    (htail_pos : μp.real {ω | φ0 ω ≤ σ / 2} ≤ A_tail * Real.exp (-(43 / 6000 : ℝ) * σ ^ 2))
    (hφ0_sq_p : Integrable (fun ω => (φ0 ω) ^ 2) μp)
    (hφ0_4_p : Integrable (fun ω => (φ0 ω) ^ 4) μp ∧ ∫ ω, (φ0 ω) ^ 4 ∂μp ≤ 96 * C_e * Real.exp ((1 / 600 : ℝ) * σ ^ 2))
    (b : ℝ × ℝ) (hmp_p : MeasurePreserving (gffTranslate b) μp μp) :
    σ ^ 2 / 8 ≤ ∫ ω, φ0 ω * φ0 (gffTranslate b ω) ∂μp := by
  have hφ0b_sq_p : Integrable (fun ω => (φ0 (gffTranslate b ω)) ^ 2) μp :=
    (hmp_p.integrable_comp_emb (gffTranslateEquiv b).measurableEmbedding).mpr hφ0_sq_p
  have hφ0b_4_p : Integrable (fun ω => (φ0 (gffTranslate b ω)) ^ 4) μp ∧
      ∫ ω, (φ0 (gffTranslate b ω)) ^ 4 ∂μp = ∫ ω, (φ0 ω) ^ 4 ∂μp :=
    ⟨(hmp_p.integrable_comp_emb (gffTranslateEquiv b).measurableEmbedding).mpr hφ0_4_p.1,
     hmp_p.integral_comp (gffTranslateEquiv b).measurableEmbedding (fun ω => (φ0 ω) ^ 4)⟩
  have hprod_int_p : Integrable (fun ω => φ0 ω * φ0 (gffTranslate b ω)) μp :=
    integrable_mul_of_sq hφ0_m (hφ0_m.comp (measurable_gffTranslate b))
      (by simpa only [sq_abs] using hφ0_sq_p) (by simpa only [sq_abs] using hφ0b_sq_p)
  let B0 := {ω : GFFSample | φ0 ω ≤ σ / 2}
  let B1 := {ω : GFFSample | φ0 (gffTranslate b ω) ≤ σ / 2}
  let B := B0 ∪ B1
  have hB0_m : MeasurableSet B0 := measurableSet_le hφ0_m measurable_const
  have hB1_m : MeasurableSet B1 := measurableSet_le (hφ0_m.comp (measurable_gffTranslate b)) measurable_const
  have hB_m : MeasurableSet B := hB0_m.union hB1_m
  have hB_prob : μp.real B ≤ 2 * A_tail * Real.exp (-(43 / 6000 : ℝ) * σ ^ 2) := by
    have hB1_eq : μp.real B1 = μp.real B0 := by
      change μp.real (gffTranslate b ⁻¹' B0) = μp.real B0
      rw [Measure.real, Measure.real, hmp_p.measure_preimage hB0_m.nullMeasurableSet]
    linarith only [measureReal_union_le (μ := μp) B0 B1, hB1_eq, htail_pos]
  have hpt : ∀ ω, Bᶜ.indicator (fun _ => σ ^ 2 / 4) ω -
      B.indicator (fun _ => (1 : ℝ)) ω * ((φ0 ω) ^ 2 + (φ0 (gffTranslate b ω)) ^ 2) / 2 ≤
      φ0 ω * φ0 (gffTranslate b ω) := fun ω => by
    by_cases h : ω ∈ B
    · rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr h), Set.indicator_of_mem h, zero_sub, one_mul]
      nlinarith [sq_nonneg (φ0 ω + φ0 (gffTranslate b ω))]
    · rw [Set.indicator_of_mem h, Set.indicator_of_notMem h, zero_mul, zero_div, sub_zero]
      have hnot0 : σ / 2 < φ0 ω := not_le.mp fun h0 => h (Or.inl h0)
      have hnot1 : σ / 2 < φ0 (gffTranslate b ω) := not_le.mp fun h1 => h (Or.inr h1)
      nlinarith
  have hterm_err : ∀ (G : GFFSample → ℝ), Measurable G → Integrable (fun ω => (G ω) ^ 4) μp →
      ∫ ω, (G ω) ^ 4 ∂μp ≤ 96 * C_e * Real.exp ((1 / 600 : ℝ) * σ ^ 2) →
      Integrable (fun ω => B.indicator (fun _ => (1 : ℝ)) ω * (G ω) ^ 2) μp ∧
      ∫ ω, B.indicator (fun _ => (1 : ℝ)) ω * (G ω) ^ 2 ∂μp ≤ 1 / 4 := fun G hGm hG4 hG4_bd => by
    have hG2 : Integrable (fun ω => (G ω) ^ 2) μp :=
      ((integrable_const (1 : ℝ)).add hG4).mono' (hGm.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), Pi.add_apply]; nlinarith [sq_nonneg ((G ω) ^ 2 - 1)])
    have hi : Integrable (fun ω => B.indicator (fun _ => (1 : ℝ)) ω * (G ω) ^ 2) μp :=
      hG2.mono' ((measurable_const.indicator hB_m).mul (hGm.pow_const 2)).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (G ω))]
          by_cases h : ω ∈ B
          · rw [Set.indicator_of_mem h, abs_one, one_mul]
          · rw [Set.indicator_of_notMem h, abs_zero, zero_mul]; exact sq_nonneg _)
    refine ⟨hi, ?_⟩
    have hB1_sq_int : Integrable (fun ω => (B.indicator (fun _ => (1 : ℝ)) ω) ^ 2) μp :=
      ((integrable_const (1 : ℝ)).indicator hB_m).congr (Eventually.of_forall fun ω => by
        dsimp only
        by_cases h : ω ∈ B
        · rw [Set.indicator_of_mem h]; ring
        · rw [Set.indicator_of_notMem h]; ring)
    have hG4_sq_int : Integrable (fun ω => ((G ω) ^ 2) ^ 2) μp :=
      hG4.congr (Eventually.of_forall fun ω => by ring)
    have hcs := integral_mul_cauchy_schwarz (μ := μp) (measurable_const.indicator hB_m) (hGm.pow_const 2) hB1_sq_int hG4_sq_int
    have h1 : ∫ ω, (B.indicator (fun _ => (1 : ℝ)) ω) ^ 2 ∂μp = μp.real B := by
      rw [show (fun ω => (B.indicator (fun _ => (1 : ℝ)) ω) ^ 2) = B.indicator (fun _ => (1 : ℝ)) from funext fun ω => by
        by_cases h : ω ∈ B <;> [rw [Set.indicator_of_mem h]; rw [Set.indicator_of_notMem h]] <;> ring]
      exact integral_indicator_one hB_m
    have h2 : ∫ ω, ((G ω) ^ 2) ^ 2 ∂μp = ∫ ω, (G ω) ^ 4 ∂μp := integral_congr_ae (Eventually.of_forall fun ω => by ring)
    have hsq : (∫ ω, B.indicator (fun _ => (1 : ℝ)) ω * (G ω) ^ 2 ∂μp) ^ 2 ≤ (1 / 4 : ℝ) ^ 2 := by
      refine hcs.trans ?_; rw [h1, h2]
      calc μp.real B * ∫ ω, (G ω) ^ 4 ∂μp
          ≤ (2 * A_tail * Real.exp (-(43 / 6000 : ℝ) * σ ^ 2)) * (96 * C_e * Real.exp ((1 / 600 : ℝ) * σ ^ 2)) :=
            mul_le_mul hB_prob hG4_bd (integral_nonneg fun _ => by positivity) (by positivity)
        _ = (Real.sqrt (2 * A_tail) * Real.sqrt (96 * C_e) * Real.exp (-(11 / 4000 : ℝ) * σ ^ 2)) ^ 2 := by
            rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
              ← Real.exp_nat_mul, show (2 : ℕ) * (-(11 / 4000 : ℝ) * σ ^ 2) = -(43 / 6000 : ℝ) * σ ^ 2 + (1 / 600 : ℝ) * σ ^ 2 by push_cast; ring,
              Real.exp_add]; ring
        _ ≤ (1 / 4 : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hBerr_le 2
    have hnn : 0 ≤ ∫ ω, B.indicator (fun _ => (1 : ℝ)) ω * (G ω) ^ 2 ∂μp :=
      integral_nonneg fun ω => mul_nonneg (by by_cases h : ω ∈ B <;> simp [Set.indicator, h]) (sq_nonneg _)
    nlinarith only [hsq, hnn]
  have he0 := hterm_err φ0 hφ0_m hφ0_4_p.1 hφ0_4_p.2
  have he1 := hterm_err (fun ω => φ0 (gffTranslate b ω)) (hφ0_m.comp (measurable_gffTranslate b))
    hφ0b_4_p.1 (hφ0b_4_p.2.le.trans hφ0_4_p.2)
  have herr_i : Integrable (fun ω => B.indicator (fun _ => (1 : ℝ)) ω * ((φ0 ω) ^ 2 + (φ0 (gffTranslate b ω)) ^ 2) / 2) μp :=
    ((he0.1.add he1.1).div_const 2).congr (Eventually.of_forall fun ω => by simp only [Pi.add_apply]; ring)
  have herr_bd : ∫ ω, B.indicator (fun _ => (1 : ℝ)) ω * ((φ0 ω) ^ 2 + (φ0 (gffTranslate b ω)) ^ 2) / 2 ∂μp ≤ 1 / 4 := by
    have hrew : (fun ω => B.indicator (fun _ => (1 : ℝ)) ω * ((φ0 ω) ^ 2 + (φ0 (gffTranslate b ω)) ^ 2) / 2) =
        fun ω => (B.indicator (fun _ => (1 : ℝ)) ω * (φ0 ω) ^ 2 + B.indicator (fun _ => (1 : ℝ)) ω * (φ0 (gffTranslate b ω)) ^ 2) / 2 :=
      funext fun ω => by ring
    rw [hrew, integral_div, integral_add he0.1 he1.1]; linarith only [he0.2, he1.2]
  have hlow := integral_mono (((integrable_const (σ ^ 2 / 4)).indicator hB_m.compl).sub herr_i) hprod_int_p hpt
  change ∫ ω, (Bᶜ.indicator (fun _ => σ ^ 2 / 4) ω - B.indicator (fun _ => (1 : ℝ)) ω * ((φ0 ω) ^ 2 + (φ0 (gffTranslate b ω)) ^ 2) / 2) ∂μp ≤ _ at hlow
  rw [integral_sub ((integrable_const _).indicator hB_m.compl) herr_i, integral_indicator_const _ hB_m.compl,
    smul_eq_mul, probReal_compl_eq_one_sub hB_m] at hlow
  have hB_le : μp.real B ≤ 1 / 4 := hB_prob.trans (by linarith only [hAtail_le])
  nlinarith only [hlow, herr_bd, hB_le, hσ2]

end

end SymmetryPhysics.QFT2D.Phi42D
