/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MultiFlavorSchwinger2D.MultiFlavorTorusLimits

/-!
# Multi-Flavor `QED₂` `Q = 0` Single-Flavor Correlator, `1 / r` Decay & Cluster Decomposition

Derives the exact finite-volume to infinite-volume (`m_f = 0` first, then `s → ∞` on `T²(s L₁, s L₂)`
at fixed separation `x ≠ y`, and then `|x - y| → ∞`) `Q = 0` single-flavor opposite-chirality
two-point correlator `⟨(ψ̄_{L,a} ψ_{R,a})(x) (ψ̄_{R,a} ψ_{L,a})(y)⟩` for EVERY `N_f ≥ 1`:

1. **Exact Finite-Volume Factorization & Infinite-Volume Limit (`multiFlavorChiralTwoPtOpp`,
   `multiFlavorChiralTwoPtOpp_eq_factor`, `infVolMultiFlavorTwoPtOpp`,
   `tendsto_multiFlavorChiralTwoPtOpp_atTop`):**
   derives
   `G_{N_f}^{+-}(e, d) = (1 / (4π² |d|²)) · (m_γ(N_f) e^γ |d| / 2)^{2 / N_f} · exp((2 / N_f) K₀(m_γ(N_f) |d|))`
   directly from the three-sector torus integral on `T²(s L₁, s L₂)`, recovering `infVolChiralTwoPtOpp`
   at `N_f = 1` and `(m_γ(2) e^γ / (8π² |d|)) exp(K₀(m_γ(2) |d|))` at `N_f = 2`.
2. **Power-Law Large-Distance Decay for `N_f ≥ 2` (`tendsto_infVolMultiFlavorTwoPtOpp_largeDist`):**
   proves for every `N_f ≥ 2` that `G_{N_f}^{+-}(e, R v)` decays like `C_{N_f} · R^{-2(1 - 1 / N_f)} → 0`
   (specifically **`1 / R → 0`** at `N_f = 2`), agreeing with `⟨ψ̄_{L,a} ψ_{R,a}⟩ = 0` and
   confirming cluster decomposition (not a failure of clustering).
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MultiFlavorSchwinger2D

open scoped Real BigOperators ComplexConjugate
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D SymmetryPhysics.QFT2D.Schwinger2D
open SymmetryPhysics.QFT2D.Schwinger2D.FullTorusGaugeIntegral
open SymmetryPhysics.QFT2D.Schwinger2D.InfiniteVolumeCondensate
open SymmetryPhysics.QFT2D.Schwinger2D.QED2ClusteringAndTorusBosonization

noncomputable section

/-! ### 1. Derived Finite-Volume & Infinite-Volume `Q = 0` Single-Flavor Correlator (`N_f ≥ 1`) -/

/-- Derived finite-volume `Q = 0` single-flavor opposite-chirality two-point correlator
`⟨(ψ̄_{L,a} ψ_{R,a})(x) (ψ̄_{R,a} ψ_{L,a})(y)⟩_{L₁, L₂}` in the `N_f`-flavor massless theory. -/
def multiFlavorChiralTwoPtOpp (L₁ L₂ e : ℝ) (Nf : ℕ) (x y : ℝ × ℝ) : ℝ :=
  (multiFlavorFlatPartitionRect L₁ L₂ Nf)⁻¹ *
    (∫ α in unitSquare, (detFlat L₁ L₂ (0, 0) α) ^ Nf *
      ‖twistedSzegoPhys L₁ L₂ α (torusComplexCoord L₁ (x - y))‖ ^ 2) *
    Real.exp (4 * e ^ 2 * (multiFlavorOscPointVar L₁ L₂ e Nf - multiFlavorOscGreen L₁ L₂ e Nf (x - y)))

theorem multiFlavorChiralTwoPtOpp_one {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (e : ℝ) (x y : ℝ × ℝ) :
    multiFlavorChiralTwoPtOpp L₁ L₂ e 1 x y = qed2ChiralTwoPtOpp L₁ L₂ e x y := by
  unfold multiFlavorChiralTwoPtOpp qed2ChiralTwoPtOpp multiFlavorOscPointVar multiFlavorOscGreen
    multiFlavorEffCoupling
  rw [multiFlavorFlatPartitionRect_one hL₁ hL₂]; simp

private lemma ae_notInComplexLattice_unitSquare {L₁ L₂ : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂) :
    ∀ᵐ α ∂(volume.restrict unitSquare),
      NotInComplexLattice (L₂ / L₁) ((α.2 : ℂ) + Complex.I * ((L₂ / L₁ : ℝ) : ℂ) * (α.1 : ℂ)) := by
  set S : Set (ℝ × ℝ) := ({(0 : ℝ), 1} ×ˢ {(0 : ℝ), 1})
  have hS_zero : volume S = 0 := ((Set.toFinite _).prod (Set.toFinite _)).measure_zero volume
  have hsub : {α : ℝ × ℝ | α ∈ unitSquare ∧
      ¬ NotInComplexLattice (L₂ / L₁) ((α.2 : ℂ) + Complex.I * ((L₂ / L₁ : ℝ) : ℂ) * (α.1 : ℂ))} ⊆ S := by
    intro α ⟨hα, hnot⟩
    simp only [NotInComplexLattice, not_forall, not_ne_iff] at hnot
    obtain ⟨n, m, hnm⟩ := hnot
    have hre := congrArg Complex.re hnm
    have him := congrArg Complex.im hnm
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.intCast_re,
      Complex.intCast_im, zero_mul, mul_zero, one_mul, sub_zero, add_zero, zero_add] at hre him
    have hm_eq : α.1 = (m : ℝ) := mul_left_cancel₀ (div_pos hL₂ hL₁).ne' him
    have h1 : m = 0 ∨ m = 1 := by
      have hlo : (0 : ℤ) ≤ m := by exact_mod_cast (show (0 : ℝ) ≤ (m : ℝ) by linarith [hα.1.1])
      have hhi : m ≤ 1 := by exact_mod_cast (show (m : ℝ) ≤ 1 by linarith [hα.1.2])
      omega
    have h2 : n = 0 ∨ n = 1 := by
      have hlo : (0 : ℤ) ≤ n := by exact_mod_cast (show (0 : ℝ) ≤ (n : ℝ) by linarith [hα.2.1])
      have hhi : n ≤ 1 := by exact_mod_cast (show (n : ℝ) ≤ 1 by linarith [hα.2.2])
      omega
    exact ⟨by rcases h1 with rfl | rfl <;> simp [hm_eq], by rcases h2 with rfl | rfl <;> simp [hre]⟩
  unfold unitSquare
  rw [ae_restrict_iff' (measurableSet_Icc.prod measurableSet_Icc), ae_iff]
  convert measure_mono_null hsub hS_zero using 2; ext α; simp [unitSquare, and_assoc]

/-- **Exact Finite-Volume Factorization of the `Q = 0` Single-Flavor Two-Point Correlator (`N_f ≥ 1`):**
separates the correlator into `flatOverlapRatio`, the massless free-fermion factor to power
`1 - 1 / N_f`, and the massive charged factor to power `2 / N_f`. -/
theorem multiFlavorChiralTwoPtOpp_eq_factor {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) {Nf : ℕ} (hNf : 1 ≤ Nf) {x y : ℝ × ℝ} (hxy : NotInTorusLattice L₁ L₂ (x - y)) :
    multiFlavorChiralTwoPtOpp L₁ L₂ e Nf x y =
      flatOverlapRatio L₁ L₂ Nf ((x.2 - y.2) / L₂, (x.1 - y.1) / L₁) *
        ((dedekindEtaRect (L₂ / L₁) ^ 2 / L₁) ^ 2 *
          Real.exp (4 * Real.pi * torusMasslessGreen L₁ L₂ (x - y))) ^ (1 - 1 / (Nf : ℝ)) *
        (chiralCondDensity L₁ L₂ (multiFlavorEffCoupling e Nf)) ^ (2 / (Nf : ℝ)) *
        Real.exp ((4 * Real.pi / (Nf : ℝ)) *
          torusMassiveGreen L₁ L₂ (multiFlavorSchwingerMass e Nf) (x - y)) := by
  set ρ : ℝ := L₂ / L₁
  have hρ : 0 < ρ := div_pos hL₂ hL₁
  have hη : 0 < dedekindEtaRect ρ := dedekindEtaRect_pos hρ
  have hN_pos : (0 : ℝ) < (Nf : ℝ) := by exact_mod_cast hNf
  set e' : ℝ := multiFlavorEffCoupling e Nf
  have he' : e' ≠ 0 := multiFlavorEffCoupling_ne_zero he hNf
  have hae : (fun α : ℝ × ℝ => (detFlat L₁ L₂ (0, 0) α) ^ Nf *
        ‖twistedSzegoPhys L₁ L₂ α (torusComplexCoord L₁ (x - y))‖ ^ 2) =ᵐ[volume.restrict unitSquare]
      fun α : ℝ × ℝ => ((dedekindEtaRect ρ ^ 2 / L₁) ^ 2 *
        Real.exp (4 * Real.pi * torusMasslessGreen L₁ L₂ (x - y))) *
        ((detFlat L₁ L₂ (0, 0) α) ^ (Nf - 1) *
          detFlat L₁ L₂ (0, 0) (α.1 + (x.2 - y.2) / L₂, α.2 + (x.1 - y.1) / L₁)) := by
    filter_upwards [ae_notInComplexLattice_unitSquare hL₁ hL₂] with α hα
    have htw := twistWeighted_det_twistedSzegoDimless_sq hL₁ hL₂ ![x] ![y]
      (fun i j hij => (hij (Subsingleton.elim i j)).elim)
      (fun i j hij => (hij (Subsingleton.elim i j)).elim)
      (fun i j => by simpa [Fin.eq_zero i, Fin.eq_zero j] using hxy) hα
    have h1_det : ‖(Matrix.of fun i j : Fin 1 =>
          twistedSzegoDimless (L₂ / L₁) α (torusComplexCoord L₁ (![x] i) - torusComplexCoord L₁ (![y] j))).det‖ ^ 2 =
        ‖twistedSzegoDimless ρ α (torusComplexCoord L₁ (x - y))‖ ^ 2 := by simp [ρ, torusComplexCoord_sub]
    have h1_gas : torusCoulombGasWeight L₁ L₂ ![x] ![y] =
        Real.exp (4 * Real.pi * torusMasslessGreen L₁ L₂ (x - y)) := by
      unfold torusCoulombGasWeight torusNeutralCoulombEnergy
      have hlt : ∀ i : Fin 1, Finset.univ.filter (fun j : Fin 1 => i < j) = ∅ := fun i => by
        ext j; simp [Subsingleton.elim i j]
      simp only [Fin.sum_univ_one, Matrix.cons_val_zero, hlt, Finset.sum_empty, zero_sub]; congr 1; ring
    simp only [h1_det, h1_gas, Fin.sum_univ_one, Matrix.cons_val_zero] at htw
    have hphys : ‖twistedSzegoPhys L₁ L₂ α (torusComplexCoord L₁ (x - y))‖ ^ 2 =
        (dedekindEtaRect ρ ^ 2 / L₁) ^ 2 * ‖twistedSzegoDimless ρ α (torusComplexCoord L₁ (x - y))‖ ^ 2 := by
      rw [twistedSzegoPhys_eq_mul_dimless hL₁ hL₂, norm_mul, Complex.norm_real,
        Real.norm_of_nonneg (by positivity), mul_pow]
    have hdet_lhs : detFlat L₁ L₂ (0, 0) α =
        Real.exp (-2 * Real.pi * ρ * α.1 ^ 2) *
          ‖jacobiTheta1Rect ρ ((α.2 : ℂ) + Complex.I * (ρ : ℂ) * (α.1 : ℂ))‖ ^ 2 / dedekindEtaRect ρ ^ 2 := by
      unfold detFlat
      simp only [zero_add, norm_div, Complex.norm_real, div_pow]
      dsimp only [ρ]; rw [Real.norm_of_nonneg hη.le]; ring
    have hdet_rhs : detFlat L₁ L₂ (0, 0) (α.1 + (x.2 - y.2) / L₂, α.2 + (x.1 - y.1) / L₁) =
        Real.exp (-2 * Real.pi * ρ * (α.1 + (x.2 - y.2) / L₂) ^ 2) *
          ‖jacobiTheta1Rect ρ (((α.2 : ℂ) + Complex.I * (ρ : ℂ) * (α.1 : ℂ)) +
            (torusComplexCoord L₁ x - torusComplexCoord L₁ y))‖ ^ 2 / dedekindEtaRect ρ ^ 2 := by
      dsimp only [detFlat]
      have harg : (((0 + (α.2 + (x.1 - y.1) / L₁) : ℝ) : ℂ) +
          Complex.I * (ρ : ℂ) * ((0 + (α.1 + (x.2 - y.2) / L₂) : ℝ) : ℂ)) =
          (((α.2 : ℂ) + Complex.I * (ρ : ℂ) * (α.1 : ℂ)) +
            (torusComplexCoord L₁ x - torusComplexCoord L₁ y)) := by
        rw [← torusComplexCoord_sub, torusComplexCoord_eq_rect hL₁ hL₂ (x - y)]
        dsimp only [ρ, Prod.fst_sub, Prod.snd_sub]; push_cast; ring
      change Real.exp (-2 * Real.pi * ρ * (0 + (α.1 + (x.2 - y.2) / L₂)) ^ 2) *
          ‖jacobiTheta1Rect ρ (((0 + (α.2 + (x.1 - y.1) / L₁) : ℝ) : ℂ) +
            Complex.I * (ρ : ℂ) * ((0 + (α.1 + (x.2 - y.2) / L₂) : ℝ) : ℂ)) /
            (dedekindEtaRect ρ : ℂ)‖ ^ 2 = _
      rw [harg, zero_add, norm_div, Complex.norm_real, Real.norm_of_nonneg hη.le, div_pow]; ring
    have hpow_split : (detFlat L₁ L₂ (0, 0) α) ^ Nf =
        (detFlat L₁ L₂ (0, 0) α) ^ (Nf - 1) * detFlat L₁ L₂ (0, 0) α := by
      rw [← pow_succ, Nat.sub_add_cancel hNf]
    rw [hpow_split, hphys, mul_assoc, ← mul_assoc (detFlat L₁ L₂ (0, 0) α),
      mul_comm (detFlat L₁ L₂ (0, 0) α) ((dedekindEtaRect ρ ^ 2 / L₁) ^ 2), mul_assoc,
      hdet_lhs, hdet_rhs]
    have hstep : Real.exp (-2 * Real.pi * ρ * α.1 ^ 2) *
        ‖jacobiTheta1Rect ρ ((α.2 : ℂ) + Complex.I * (ρ : ℂ) * (α.1 : ℂ))‖ ^ 2 / dedekindEtaRect ρ ^ 2 *
        ‖twistedSzegoDimless ρ α (torusComplexCoord L₁ (x - y))‖ ^ 2 =
        Real.exp (-2 * Real.pi * ρ * (α.1 + (x.2 - y.2) / L₂) ^ 2) *
          ‖jacobiTheta1Rect ρ (((α.2 : ℂ) + Complex.I * (ρ : ℂ) * (α.1 : ℂ)) +
            (torusComplexCoord L₁ x - torusComplexCoord L₁ y))‖ ^ 2 / dedekindEtaRect ρ ^ 2 *
          Real.exp (4 * Real.pi * torusMasslessGreen L₁ L₂ (x - y)) := by
      rw [div_mul_eq_mul_div, show Real.exp (-2 * Real.pi * ρ * α.1 ^ 2) *
          ‖jacobiTheta1Rect ρ ((α.2 : ℂ) + Complex.I * (ρ : ℂ) * (α.1 : ℂ))‖ ^ 2 *
          ‖twistedSzegoDimless ρ α (torusComplexCoord L₁ (x - y))‖ ^ 2 =
          Real.exp (-2 * Real.pi * ρ * (α.1 + (x.2 - y.2) / L₂) ^ 2) *
          ‖jacobiTheta1Rect ρ (((α.2 : ℂ) + Complex.I * (ρ : ℂ) * (α.1 : ℂ)) +
            (torusComplexCoord L₁ x - torusComplexCoord L₁ y))‖ ^ 2 *
          Real.exp (4 * Real.pi * torusMasslessGreen L₁ L₂ (x - y)) from htw,
        div_mul_eq_mul_div]
    rw [hstep]; ring
  unfold multiFlavorChiralTwoPtOpp
  rw [integral_congr_ae hae, integral_const_mul]
  set F0 : ℝ := (dedekindEtaRect ρ ^ 2 / L₁) ^ 2 * Real.exp (4 * Real.pi * torusMasslessGreen L₁ L₂ (x - y))
  have hF0_pos : 0 < F0 := by dsimp [F0]; positivity
  have hosc_decomp : 4 * e ^ 2 * (multiFlavorOscPointVar L₁ L₂ e Nf - multiFlavorOscGreen L₁ L₂ e Nf (x - y)) =
      (1 / (Nf : ℝ)) * (4 * e' ^ 2 * oscPointVar L₁ L₂ e' -
        (4 * Real.pi * torusMasslessGreen L₁ L₂ (x - y) -
          4 * Real.pi * torusMassiveGreen L₁ L₂ (multiFlavorSchwingerMass e Nf) (x - y) +
          4 * Real.pi ^ 2 / (e' ^ 2 * (L₁ * L₂)))) := by
    have h4g := four_mul_sq_mul_oscGreen_decomp hL₁ hL₂ he' hxy
    rw [← multiFlavorSchwingerMass_eq_schwingerMass_eff] at h4g
    rw [← h4g]; unfold multiFlavorOscPointVar multiFlavorOscGreen
    have he2 : e ^ 2 = e' ^ 2 / (Nf : ℝ) := by
      dsimp [e']; rw [multiFlavorEffCoupling_sq]; field_simp [hN_pos.ne']
    rw [he2]; dsimp [e']; ring
  rw [hosc_decomp]
  have hcond_pow : (chiralCondDensity L₁ L₂ e') ^ (2 / (Nf : ℝ)) =
      (dedekindEtaRect ρ ^ 2 / L₁) ^ (2 / (Nf : ℝ)) *
        Real.exp ((1 / (Nf : ℝ)) * (-4 * Real.pi ^ 2 / (e' ^ 2 * (L₁ * L₂)) +
          4 * e' ^ 2 * oscPointVar L₁ L₂ e')) := by
    rw [chiralCondDensity_eq_sachs_wipf hL₁ hL₂ e']
    have h1 : Real.exp (-2 * Real.pi ^ 2 / (e' ^ 2 * (L₁ * L₂))) * (dedekindEtaRect ρ ^ 2 / L₁) *
        Real.exp (2 * e' ^ 2 * oscPointVar L₁ L₂ e') =
        (dedekindEtaRect ρ ^ 2 / L₁) *
          Real.exp (-2 * Real.pi ^ 2 / (e' ^ 2 * (L₁ * L₂)) + 2 * e' ^ 2 * oscPointVar L₁ L₂ e') := by
      rw [Real.exp_add]; ring
    rw [h1, Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul]; congr 2; ring
  have hF0_split : F0 = F0 ^ (1 - 1 / (Nf : ℝ)) *
      ((dedekindEtaRect ρ ^ 2 / L₁) ^ (2 / (Nf : ℝ)) *
        Real.exp ((4 * Real.pi / (Nf : ℝ)) * torusMasslessGreen L₁ L₂ (x - y))) := by
    have hpow : F0 ^ (1 / (Nf : ℝ)) = (dedekindEtaRect ρ ^ 2 / L₁) ^ (2 / (Nf : ℝ)) *
        Real.exp ((4 * Real.pi / (Nf : ℝ)) * torusMasslessGreen L₁ L₂ (x - y)) := by
      dsimp only [F0]
      rw [Real.mul_rpow (by positivity) (Real.exp_pos _).le, ← Real.exp_mul,
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1
      · congr 1; push_cast; ring
      · congr 1; ring
    rw [← hpow, ← Real.rpow_add hF0_pos, sub_add_cancel, Real.rpow_one]
  rw [hcond_pow]
  have hrat_def : (multiFlavorFlatPartitionRect L₁ L₂ Nf)⁻¹ *
      (F0 * ∫ α in unitSquare, (detFlat L₁ L₂ (0, 0) α) ^ (Nf - 1) *
        detFlat L₁ L₂ (0, 0) (α.1 + (x.2 - y.2) / L₂, α.2 + (x.1 - y.1) / L₁)) =
      flatOverlapRatio L₁ L₂ Nf ((x.2 - y.2) / L₂, (x.1 - y.1) / L₁) * F0 := by
    unfold flatOverlapRatio; ring
  rw [hrat_def]
  conv_lhs => rw [hF0_split]
  have hexp_comb : Real.exp ((4 * Real.pi / (Nf : ℝ)) * torusMasslessGreen L₁ L₂ (x - y)) *
      Real.exp ((1 / (Nf : ℝ)) * (4 * e' ^ 2 * oscPointVar L₁ L₂ e' -
        (4 * Real.pi * torusMasslessGreen L₁ L₂ (x - y) -
          4 * Real.pi * torusMassiveGreen L₁ L₂ (multiFlavorSchwingerMass e Nf) (x - y) +
          4 * Real.pi ^ 2 / (e' ^ 2 * (L₁ * L₂))))) =
      Real.exp ((1 / (Nf : ℝ)) * (-4 * Real.pi ^ 2 / (e' ^ 2 * (L₁ * L₂)) +
        4 * e' ^ 2 * oscPointVar L₁ L₂ e')) *
      Real.exp ((4 * Real.pi / (Nf : ℝ)) *
        torusMassiveGreen L₁ L₂ (multiFlavorSchwingerMass e Nf) (x - y)) := by
    rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc flatOverlapRatio L₁ L₂ Nf ((x.2 - y.2) / L₂, (x.1 - y.1) / L₁) *
        (F0 ^ (1 - 1 / (Nf : ℝ)) * ((dedekindEtaRect ρ ^ 2 / L₁) ^ (2 / (Nf : ℝ)) *
          Real.exp ((4 * Real.pi / (Nf : ℝ)) * torusMasslessGreen L₁ L₂ (x - y)))) *
        Real.exp ((1 / (Nf : ℝ)) * (4 * e' ^ 2 * oscPointVar L₁ L₂ e' -
          (4 * Real.pi * torusMasslessGreen L₁ L₂ (x - y) -
            4 * Real.pi * torusMassiveGreen L₁ L₂ (multiFlavorSchwingerMass e Nf) (x - y) +
            4 * Real.pi ^ 2 / (e' ^ 2 * (L₁ * L₂)))))
      = flatOverlapRatio L₁ L₂ Nf ((x.2 - y.2) / L₂, (x.1 - y.1) / L₁) *
        F0 ^ (1 - 1 / (Nf : ℝ)) * (dedekindEtaRect ρ ^ 2 / L₁) ^ (2 / (Nf : ℝ)) *
        (Real.exp ((4 * Real.pi / (Nf : ℝ)) * torusMasslessGreen L₁ L₂ (x - y)) *
          Real.exp ((1 / (Nf : ℝ)) * (4 * e' ^ 2 * oscPointVar L₁ L₂ e' -
            (4 * Real.pi * torusMasslessGreen L₁ L₂ (x - y) -
              4 * Real.pi * torusMassiveGreen L₁ L₂ (multiFlavorSchwingerMass e Nf) (x - y) +
              4 * Real.pi ^ 2 / (e' ^ 2 * (L₁ * L₂)))))) := by ring
    _ = _ := by rw [hexp_comb]; ring

/-- Exact infinite-volume `N_f`-flavor single-flavor opposite-chirality two-point correlator:
`G_{N_f}^{+-}(e, d) = (1 / (4π² |d|²)) · (m_γ(N_f) e^γ |d| / 2)^{2 / N_f} · exp((2 / N_f) K₀(m_γ(N_f) |d|))`. -/
def infVolMultiFlavorTwoPtOpp (e : ℝ) (Nf : ℕ) (d : ℝ × ℝ) : ℝ :=
  (1 / (4 * Real.pi ^ 2 * euclidDist2D d ^ 2)) *
    (multiFlavorSchwingerMass e Nf * Real.exp Real.eulerMascheroniConstant * euclidDist2D d / 2) ^ (2 / (Nf : ℝ)) *
    Real.exp ((2 / (Nf : ℝ)) * QED2ClusteringAndTorusBosonization.besselK0 (multiFlavorSchwingerMass e Nf * euclidDist2D d))

theorem infVolMultiFlavorTwoPtOpp_one {e : ℝ} (he : e ≠ 0) {d : ℝ × ℝ} (hd : d ≠ (0, 0)) :
    infVolMultiFlavorTwoPtOpp e 1 d = infVolChiralTwoPtOpp e d := by
  unfold infVolMultiFlavorTwoPtOpp infVolChiralTwoPtOpp infiniteVolumeChiralCondensate
  rw [Nat.cast_one, div_one, multiFlavorSchwingerMass_one,
    ← four_pi_yukawaGreen2D_eq_two_besselK0 (schwingerMass_pos he) hd]
  have hr : euclidDist2D d ≠ 0 := (euclidDist2D_pos hd).ne'
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  field_simp [hr, Real.pi_ne_zero]; ring

theorem infVolMultiFlavorTwoPtOpp_two (e : ℝ) {d : ℝ × ℝ} (hd : d ≠ (0, 0)) :
    infVolMultiFlavorTwoPtOpp e 2 d =
      (multiFlavorSchwingerMass e 2 * Real.exp Real.eulerMascheroniConstant /
        (8 * Real.pi ^ 2 * euclidDist2D d)) *
        Real.exp (QED2ClusteringAndTorusBosonization.besselK0 (multiFlavorSchwingerMass e 2 * euclidDist2D d)) := by
  unfold infVolMultiFlavorTwoPtOpp
  have h2 : (2 : ℝ) / ((2 : ℕ) : ℝ) = 1 := by norm_num
  have hr : euclidDist2D d ≠ 0 := (euclidDist2D_pos hd).ne'
  rw [h2, Real.rpow_one, one_mul]
  field_simp [hr, Real.pi_ne_zero]; ring

/-- **Exact Infinite-Volume Limit of the Derived `Q = 0` Single-Flavor Two-Point Correlator (`N_f ≥ 1`):**
for EVERY aspect ratio `L₁, L₂ > 0`, coupling `e ≠ 0`, `Nf ≥ 1`, and distinct points `x ≠ y`,
`multiFlavorChiralTwoPtOpp (s L₁) (s L₂) e Nf x y → infVolMultiFlavorTwoPtOpp e Nf (x - y)` as `s → ∞`. -/
theorem tendsto_multiFlavorChiralTwoPtOpp_atTop {L₁ L₂ e : ℝ} (hL₁ : 0 < L₁) (hL₂ : 0 < L₂)
    (he : e ≠ 0) {Nf : ℕ} (hNf : 1 ≤ Nf) {x y : ℝ × ℝ} (hxy : x ≠ y) :
    Tendsto (fun s : ℝ => multiFlavorChiralTwoPtOpp (s * L₁) (s * L₂) e Nf x y)
      atTop (nhds (infVolMultiFlavorTwoPtOpp e Nf (x - y))) := by
  set d : ℝ × ℝ := x - y
  have hd : d ≠ (0, 0) := sub_ne_zero.mpr hxy
  have hr_pos : 0 < euclidDist2D d := euclidDist2D_pos hd
  have hm : 0 < multiFlavorSchwingerMass e Nf := multiFlavorSchwingerMass_pos he hNf
  have he' : multiFlavorEffCoupling e Nf ≠ 0 := multiFlavorEffCoupling_ne_zero he hNf
  have hδ : Tendsto (fun s : ℝ => (d.2 / (s * L₂), d.1 / (s * L₁))) atTop (nhds (0, 0)) := by
    have h1 : Tendsto (fun s : ℝ => d.2 / (s * L₂)) atTop (nhds 0) := by
      simpa [mul_zero] using (tendsto_inv_atTop_zero.const_mul (d.2 / L₂)).congr fun s => by ring
    have h2 : Tendsto (fun s : ℝ => d.1 / (s * L₁)) atTop (nhds 0) := by
      simpa [mul_zero] using (tendsto_inv_atTop_zero.const_mul (d.1 / L₁)).congr fun s => by ring
    exact h1.prodMk_nhds h2
  have h1 := tendsto_flatOverlapRatio_of_tendsto_zero hL₁ hL₂ hNf hδ
  have h2 := (tendsto_eta_sq_div_L1_sq_mul_exp_green0 hL₁ hL₂ hd).rpow_const
    (p := 1 - 1 / (Nf : ℝ)) (Or.inl (by positivity))
  have h3 := (tendsto_chiralCondDensity_atTop hL₁ hL₂ he').rpow_const
    (p := 2 / (Nf : ℝ)) (Or.inl (by have := infiniteVolumeChiralCondensate_pos he'; positivity))
  have h4 := Real.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_torusMassiveGreen_atTop hL₁ hL₂ hm hd).const_mul (4 * Real.pi / (Nf : ℝ)))
  have hprod := ((h1.mul h2).mul h3).mul h4
  have hlim_eq : 1 * (1 / (4 * Real.pi ^ 2 * euclidDist2D d ^ 2)) ^ (1 - 1 / (Nf : ℝ)) *
      (infiniteVolumeChiralCondensate (multiFlavorEffCoupling e Nf)) ^ (2 / (Nf : ℝ)) *
      Real.exp ((4 * Real.pi / (Nf : ℝ)) * yukawaGreen2D (multiFlavorSchwingerMass e Nf) d) =
      infVolMultiFlavorTwoPtOpp e Nf d := by
    unfold infVolMultiFlavorTwoPtOpp infiniteVolumeChiralCondensate
    rw [one_mul, ← multiFlavorSchwingerMass_eq_schwingerMass_eff]
    have hbes : (4 * Real.pi / (Nf : ℝ)) * yukawaGreen2D (multiFlavorSchwingerMass e Nf) d =
        (2 / (Nf : ℝ)) * QED2ClusteringAndTorusBosonization.besselK0 (multiFlavorSchwingerMass e Nf * euclidDist2D d) := by
      have h := four_pi_yukawaGreen2D_eq_two_besselK0 hm hd
      calc (4 * Real.pi / (Nf : ℝ)) * yukawaGreen2D (multiFlavorSchwingerMass e Nf) d
          = (1 / (Nf : ℝ)) * (4 * Real.pi * yukawaGreen2D (multiFlavorSchwingerMass e Nf) d) := by ring
        _ = (1 / (Nf : ℝ)) * (2 * QED2ClusteringAndTorusBosonization.besselK0 (multiFlavorSchwingerMass e Nf * euclidDist2D d)) := by rw [h]
        _ = _ := by ring
    rw [hbes]; congr 1
    have hpow_free : (1 / (4 * Real.pi ^ 2 * euclidDist2D d ^ 2)) ^ (1 - 1 / (Nf : ℝ)) =
        (1 / (4 * Real.pi ^ 2 * euclidDist2D d ^ 2)) * (2 * Real.pi * euclidDist2D d) ^ (2 / (Nf : ℝ)) := by
      have hpos_a : 0 < 1 / (4 * Real.pi ^ 2 * euclidDist2D d ^ 2) := by positivity
      rw [Real.rpow_sub hpos_a, Real.rpow_one, div_eq_mul_inv]; congr 1
      rw [← Real.inv_rpow hpos_a.le, one_div, inv_inv,
        show 4 * Real.pi ^ 2 * euclidDist2D d ^ 2 = (2 * Real.pi * euclidDist2D d) ^ (2 : ℕ) by ring,
        ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      congr 1; push_cast; ring
    rw [hpow_free, mul_assoc, ← Real.mul_rpow (by positivity) (by positivity)]
    congr 2; field_simp [Real.pi_ne_zero]; ring
  rw [hlim_eq] at hprod
  refine hprod.congr' ?_
  filter_upwards [eventually_gt_atTop (max 0 (2 * (|d.1| + |d.2|) / min L₁ L₂))] with s hs
  have hs0 : 0 < s := lt_of_le_of_lt (le_max_left _ _) hs
  have hlarge : 2 * (|d.1| + |d.2|) < s * min L₁ L₂ :=
    (div_lt_iff₀ (lt_min hL₁ hL₂)).mp (lt_of_le_of_lt (le_max_right _ _) hs)
  have hnot := notInTorusLattice_of_ne_zero_large hL₁ hL₂ hd hlarge
  have hfac := multiFlavorChiralTwoPtOpp_eq_factor (mul_pos hs0 hL₁) (mul_pos hs0 hL₂) he hNf hnot
  have hrat : (s * L₂) / (s * L₁) = L₂ / L₁ := by field_simp [hs0.ne', hL₁.ne']
  rw [flatOverlapRatio_scale hs0 Nf, hrat] at hfac
  exact hfac.symm

/-- **Exact Power-Law Large-Distance Decay for `N_f ≥ 2` (`1 / r` at `N_f = 2`), Matching
`⟨ψ̄_{L,a} ψ_{R,a}⟩ = 0` (Cluster Decomposition Holds):**
for EVERY `e ≠ 0`, `Nf ≥ 2`, and nonzero direction `v ≠ (0, 0)`, as `R → ∞`:
1. `R^{2 (1 - 1 / N_f)} · G_{N_f}^{+-}(e, R v) → (1 / (4π² |v|²)) · (m_γ(N_f) e^γ |v| / 2)^{2 / N_f} > 0`;
2. `G_{N_f}^{+-}(e, R v) → 0` (specifically `R · G_2^{+-}(e, R v) → m_γ(2) e^γ / (8π² |v|)` at `N_f = 2`). -/
theorem tendsto_infVolMultiFlavorTwoPtOpp_largeDist {e : ℝ} (he : e ≠ 0) {Nf : ℕ} (hNf : 2 ≤ Nf)
    {v : ℝ × ℝ} (hv : v ≠ (0, 0)) :
    let amp : ℝ := (1 / (4 * Real.pi ^ 2 * euclidDist2D v ^ 2)) *
      (multiFlavorSchwingerMass e Nf * Real.exp Real.eulerMascheroniConstant * euclidDist2D v / 2) ^ (2 / (Nf : ℝ))
    0 < amp ∧
    Tendsto (fun R : ℝ => R ^ (2 * (1 - 1 / (Nf : ℝ))) * infVolMultiFlavorTwoPtOpp e Nf (R * v.1, R * v.2))
      atTop (nhds amp) ∧
    Tendsto (fun R : ℝ => infVolMultiFlavorTwoPtOpp e Nf (R * v.1, R * v.2)) atTop (nhds 0) := by
  intro amp
  have hv_pos : 0 < euclidDist2D v := euclidDist2D_pos hv
  have hm : 0 < multiFlavorSchwingerMass e Nf := multiFlavorSchwingerMass_pos he (by omega)
  have hamp_pos : 0 < amp := by dsimp [amp]; positivity
  have hK0_zero := tendsto_besselK0_largeDist hm hv
  have hexp_one : Tendsto (fun R : ℝ => Real.exp ((2 / (Nf : ℝ)) *
      QED2ClusteringAndTorusBosonization.besselK0 (multiFlavorSchwingerMass e Nf * euclidDist2D (R * v.1, R * v.2)))) atTop (nhds 1) := by
    have hmul : Tendsto (fun R : ℝ => (2 / (Nf : ℝ)) *
        QED2ClusteringAndTorusBosonization.besselK0 (multiFlavorSchwingerMass e Nf * euclidDist2D (R * v.1, R * v.2))) atTop (nhds 0) := by
      simpa [mul_zero] using hK0_zero.const_mul (2 / (Nf : ℝ))
    simpa [Function.comp_def, Real.exp_zero] using Real.continuous_exp.continuousAt.tendsto.comp hmul
  have hscale : ∀ {R : ℝ}, 0 < R →
      R ^ (2 * (1 - 1 / (Nf : ℝ))) * infVolMultiFlavorTwoPtOpp e Nf (R * v.1, R * v.2) =
        amp * Real.exp ((2 / (Nf : ℝ)) *
          QED2ClusteringAndTorusBosonization.besselK0 (multiFlavorSchwingerMass e Nf * euclidDist2D (R * v.1, R * v.2))) := fun {R} hR => by
    have hdist : euclidDist2D (R * v.1, R * v.2) = R * euclidDist2D v := by
      unfold euclidDist2D
      rw [show (R * v.1) ^ 2 + (R * v.2) ^ 2 = R ^ 2 * (v.1 ^ 2 + v.2 ^ 2) by ring,
        Real.sqrt_mul (sq_nonneg R), Real.sqrt_sq hR.le]
    unfold infVolMultiFlavorTwoPtOpp; dsimp only [amp]; rw [hdist]
    have hfac : R ^ (2 * (1 - 1 / (Nf : ℝ))) * (1 / (4 * Real.pi ^ 2 * (R * euclidDist2D v) ^ 2)) *
        (multiFlavorSchwingerMass e Nf * Real.exp Real.eulerMascheroniConstant * (R * euclidDist2D v) / 2) ^ (2 / (Nf : ℝ)) =
        (1 / (4 * Real.pi ^ 2 * euclidDist2D v ^ 2)) *
        (multiFlavorSchwingerMass e Nf * Real.exp Real.eulerMascheroniConstant * euclidDist2D v / 2) ^ (2 / (Nf : ℝ)) := by
      rw [show multiFlavorSchwingerMass e Nf * Real.exp Real.eulerMascheroniConstant * (R * euclidDist2D v) / 2 =
        R * (multiFlavorSchwingerMass e Nf * Real.exp Real.eulerMascheroniConstant * euclidDist2D v / 2) by ring,
        Real.mul_rpow hR.le (by positivity), mul_pow]
      have hR_cancel : R ^ (2 * (1 - 1 / (Nf : ℝ))) * (R ^ 2)⁻¹ * R ^ (2 / (Nf : ℝ)) = 1 := by
        rw [← Real.rpow_natCast R 2, ← Real.rpow_neg hR.le, ← Real.rpow_add hR, ← Real.rpow_add hR]
        have h0 : 2 * (1 - 1 / (Nf : ℝ)) + -((2 : ℕ) : ℝ) + 2 / (Nf : ℝ) = 0 := by push_cast; ring
        rw [h0, Real.rpow_zero]
      calc R ^ (2 * (1 - 1 / (Nf : ℝ))) * (1 / (4 * Real.pi ^ 2 * (R ^ 2 * euclidDist2D v ^ 2))) *
            (R ^ (2 / (Nf : ℝ)) * (multiFlavorSchwingerMass e Nf * Real.exp Real.eulerMascheroniConstant * euclidDist2D v / 2) ^ (2 / (Nf : ℝ)))
          = (R ^ (2 * (1 - 1 / (Nf : ℝ))) * (R ^ 2)⁻¹ * R ^ (2 / (Nf : ℝ))) *
            ((1 / (4 * Real.pi ^ 2 * euclidDist2D v ^ 2)) *
              (multiFlavorSchwingerMass e Nf * Real.exp Real.eulerMascheroniConstant * euclidDist2D v / 2) ^ (2 / (Nf : ℝ))) := by
            field_simp [hR.ne', hv_pos.ne', Real.pi_ne_zero]
        _ = _ := by rw [hR_cancel, one_mul]
    rw [← mul_assoc, ← mul_assoc, hfac]
  have hpow_lim : Tendsto (fun R : ℝ => R ^ (2 * (1 - 1 / (Nf : ℝ))) *
      infVolMultiFlavorTwoPtOpp e Nf (R * v.1, R * v.2)) atTop (nhds amp) := by
    have h1 := hexp_one.const_mul amp
    rw [mul_one] at h1
    exact h1.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR => (hscale hR).symm)
  have hexp_pos : 0 < 2 * (1 - 1 / (Nf : ℝ)) := by
    have h2 : (2 : ℝ) ≤ (Nf : ℝ) := by exact_mod_cast hNf
    have hlt : 1 / (Nf : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have hdecay : Tendsto (fun R : ℝ => infVolMultiFlavorTwoPtOpp e Nf (R * v.1, R * v.2)) atTop (nhds 0) := by
    have h0 := hpow_lim.mul (tendsto_rpow_neg_atTop hexp_pos)
    rw [mul_zero] at h0
    refine h0.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun R hR => ?_)
    rw [mul_comm (R ^ (2 * (1 - 1 / (Nf : ℝ)))), mul_assoc, ← Real.rpow_add hR, add_neg_cancel,
      Real.rpow_zero, mul_one]
  exact ⟨hamp_pos, hpow_lim, hdecay⟩

end

end SymmetryPhysics.QFT2D.Schwinger2D.MultiFlavorSchwinger2D
