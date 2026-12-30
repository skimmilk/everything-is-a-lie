/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop.CubePackingCoset
import SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop.SingleCubeContraction
import SymmetryPhysics.LatticeGauge.U1ThooftDuality.U1ThooftInfiniteVolume
import SymmetryPhysics.LatticeGauge.U1ThooftDuality.U1ThooftDualityMaster

/-!
# Genuine Two-Sided Small-`β` Perimeter Law for 4D Compact `U(1)` Villain 't Hooft Loops

Establishes an explicit strictly-below-1 exponential upper perimeter bound for EVERY `β > 0`,
EVERY finite box `Λ_L`, and EVERY `f : BCochain ℝ L 2` carrying non-integer fractional flux on
`U ⊆ supp(d₂ f)`, combining with `U1ThooftSmallBetaPerimeter` to yield a genuine two-sided
small-`β` (`0 < β ≤ 1 / 70`) perimeter law in finite boxes and infinite volume:

1. **All-`β` Upper Perimeter Bound (`u1ThooftExpect_allBeta_upper_perimeter_general`,
   `u1ThooftExpect_allBeta_upper_perimeter`):**
   Using the 1/19 plaquette-disjoint cube packing, canonical coset bijection (`CubePackingCoset`),
   and representative-uniform 1D contraction (`SingleCubeContraction`), for every `β > 0`, box
   `Λ_L`, and unit-charge dual loop (`∀ c ∈ suppBd2 L f, |bd ℝ L 2 f c| = 1`):
   `u1ThooftExpect L β α f ≤ exp(-smallBetaUpperPerimeterCoeff β α * (suppBd2 L f).card)`,
   with `smallBetaUpperPerimeterCoeff β α > 0` for every non-integer `α` (`distToInt α > 0`).
2. **Genuine Two-Sided Small-`β` Perimeter Law (`u1ThooftExpect_smallBeta_two_sided_perimeter`,
   `u1BulkThooft_smallBeta_two_sided_perimeter`) & Witness (`u1BulkThooft_smallBeta_two_sided_witness`):**
   For `0 < β ≤ 1 / 70`, finite-box and infinite-volume expectations satisfy two-sided
   exponential perimeter bounds `exp(-C₊(β) |Γ*|) ≤ ⟨V_{α, S}⟩ ≤ exp(-c₋(β, α) |Γ*|)` with
   `0 < c₋(β, α)` for every non-integer `α`.
-/

open scoped Real BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.U1NoMassGap
open SymmetryPhysics.LatticeGauge.GeneralLoopBounds
open SymmetryPhysics.LatticeGauge.U1ThooftDuality

noncomputable section

/-! ### 1. All-`β` Upper Perimeter Bound & Genuine Two-Sided Small-`β` Perimeter Law -/

section UpperPerimeterLaw

/-- Explicit strictly positive upper-perimeter decay coefficient
`exp(-3 / β) * (1 - cos(2π α)) / (38 * (3 + 4 √β))` for unit-charge dual loops. -/
def smallBetaUpperPerimeterCoeff (β α : ℝ) : ℝ :=
  Real.exp (-3 / β) * (1 - Real.cos (2 * Real.pi * α)) / (38 * (3 + 4 * Real.sqrt β))

lemma one_sub_cos_two_pi_ge_eight_distToInt_sq (α : ℝ) :
    8 * (distToInt α) ^ 2 ≤ 1 - Real.cos (2 * Real.pi * α) := by
  have hCosEq : Real.cos (2 * Real.pi * α) = Real.cos (2 * Real.pi * distToInt α) := by
    unfold distToInt
    have hPer : Real.cos (2 * Real.pi * α) = Real.cos (2 * Real.pi * (α - (round α : ℝ))) := by
      have hArg : 2 * Real.pi * α = 2 * Real.pi * (α - (round α : ℝ)) + (round α : ℝ) * (2 * Real.pi) := by ring
      rw [hArg, Real.cos_add_int_mul_two_pi]
    rw [hPer]
    rcases le_or_gt 0 (α - (round α : ℝ)) with h | h
    · rw [abs_of_nonneg h]
    · rw [abs_of_neg h, mul_neg, Real.cos_neg]
  rw [hCosEq]
  have hHalf : 1 - Real.cos (2 * Real.pi * distToInt α) = 2 * (Real.sin (Real.pi * distToInt α)) ^ 2 := by
    have h2 := Real.cos_two_mul' (Real.pi * distToInt α)
    have hSC := Real.sin_sq_add_cos_sq (Real.pi * distToInt α)
    rw [show 2 * (Real.pi * distToInt α) = 2 * Real.pi * distToInt α by ring] at h2; nlinarith
  rw [hHalf]
  have hJ := Real.mul_le_sin (mul_nonneg Real.pi_pos.le (distToInt_nonneg α))
    (by nlinarith [distToInt_le_half α, Real.pi_pos])
  rw [show 2 / Real.pi * (Real.pi * distToInt α) = 2 * distToInt α by field_simp [Real.pi_ne_zero]] at hJ
  have hSq := sq_le_sq' (by linarith [distToInt_nonneg α]) hJ
  nlinarith

lemma smallBetaUpperPerimeterCoeff_nonneg {β : ℝ} (hβ : 0 < β) (α : ℝ) :
    0 ≤ smallBetaUpperPerimeterCoeff β α := by
  unfold smallBetaUpperPerimeterCoeff
  have hCos : 0 ≤ 1 - Real.cos (2 * Real.pi * α) := by linarith [Real.cos_le_one (2 * Real.pi * α)]
  positivity

lemma smallBetaUpperPerimeterCoeff_pos {β : ℝ} (hβ : 0 < β) {α : ℝ} (hα : 0 < distToInt α) :
    0 < smallBetaUpperPerimeterCoeff β α := by
  unfold smallBetaUpperPerimeterCoeff
  have hCos : 0 < 1 - Real.cos (2 * Real.pi * α) :=
    lt_of_lt_of_le (by positivity) (one_sub_cos_two_pi_ge_eight_distToInt_sq α)
  positivity

lemma smallBetaUpperPerimeterCoeff_ge_distToInt_sq {β : ℝ} (hβ : 0 < β) (α : ℝ) :
    Real.exp (-3 / β) * (8 * (distToInt α) ^ 2) / (38 * (3 + 4 * Real.sqrt β)) ≤
      smallBetaUpperPerimeterCoeff β α := by
  unfold smallBetaUpperPerimeterCoeff
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (one_sub_cos_two_pi_ge_eight_distToInt_sq α) (Real.exp_pos _).le)
    (by positivity)

/-- **General All-`β` Exponential Upper Perimeter Bound on Any Finite Box `Λ_L`:**
For EVERY `L : Fin 4 → ℕ`, `β > 0`, `α : ℝ`, `f : BCochain ℝ L 2`, subset `U : Finset (BoxCell L 3)`,
and `η ≥ 0` with `∀ c ∈ U, η ≤ 1 - cos(2π α (d₂ f)_c)`:
`u1ThooftExpect L β α f ≤ exp(-(exp(-3 / β) * η / (38 * (3 + 4 √β))) * U.card)`. -/
theorem u1ThooftExpect_allBeta_upper_perimeter_general (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β)
    (α : ℝ) (f : BCochain ℝ L 2) (U : Finset (BoxCell L 3)) {η : ℝ} (hη0 : 0 ≤ η)
    (hη : ∀ c ∈ U, η ≤ 1 - Real.cos (2 * Real.pi * α * bd ℝ L 2 f c)) :
    u1ThooftExpect L β α f ≤
      Real.exp (-(Real.exp (-3 / β) * η / (38 * (3 + 4 * Real.sqrt β))) * (U.card : ℝ)) := by
  obtain ⟨S, hSU, hDisj, hPack⟩ := exists_packed_plaqDisjoint_cubes U
  set δ : ℝ := Real.exp (-3 / β) * η / (2 * (3 + 4 * Real.sqrt β))
  have hδ0 : 0 ≤ δ := by positivity
  let w : DualClosed2 L → ℝ := fun m => Real.exp (-((bDot ℤ m.1 m.1 : ℝ) / (2 * β)))
  let phase : DualClosed2 L → ℂ := fun m =>
    Complex.exp (Complex.I * ((2 * Real.pi * α * bDot ℝ (fun p => (m.1 p : ℝ)) f : ℝ) : ℂ))
  have hSumW : Summable w := (summable_dual_m_weight L hβ).comp_injective Subtype.val_injective
  have hNormPhase : ∀ m : DualClosed2 L, ‖phase m‖ = 1 := fun m => by
    dsimp only [phase]; rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hSumC : Summable (fun m : DualClosed2 L => (w m : ℂ) * phase m) :=
    Summable.of_norm (hSumW.congr fun m => by
      rw [norm_mul, Complex.norm_real, hNormPhase m, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le])
  have hExpectLe : u1ThooftExpect L β α f ≤
      ‖∑' m : DualClosed2 L, (w m : ℂ) * phase m‖ / dualClosed2Z L β := by
    rw [u1ThooftExpect_eq_dual_m L hβ α f]
    refine div_le_div_of_nonneg_right ?_ (dualClosed2Z_pos L hβ).le
    have hRe : (∑' m : DualClosed2 L, (w m : ℂ) * phase m).re =
        ∑' m : DualClosed2 L, w m * Real.cos (2 * Real.pi * α * bDot ℝ (fun p => (m.1 p : ℝ)) f) := by
      rw [Complex.re_tsum hSumC]; refine tsum_congr fun m => ?_
      dsimp only [phase]
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
    rw [← hRe]; exact Complex.re_le_norm _
  let Φ := dualClosed2Equiv hDisj
  have hSumWProd : Summable (fun p : DualCosetRep S × (S → ℤ) => w (Φ p)) :=
    (Φ.summable_iff (f := w)).mpr hSumW
  have hSumCProd : Summable (fun p : DualCosetRep S × (S → ℤ) => (w (Φ p) : ℂ) * phase (Φ p)) :=
    (Φ.summable_iff (f := fun m => (w m : ℂ) * phase m)).mpr hSumC
  have hCosetBound : ∀ m₀ : DualCosetRep S,
      ‖∑' k : S → ℤ, (w (Φ (m₀, k)) : ℂ) * phase (Φ (m₀, k))‖ ≤
        Real.exp (-δ * (S.card : ℝ)) * ∑' k : S → ℤ, w (Φ (m₀, k)) := fun m₀ => by
    let aC (c : S) (k : ℤ) : ℝ :=
      Real.exp (-((6 * (k : ℝ) ^ 2 + 2 * (bDot ℤ m₀.1.1 (cubeBdry c.1) : ℝ) * (k : ℝ)) / (2 * β)))
    let θC (c : S) : ℝ := 2 * Real.pi * α * bd ℝ L 2 f c.1
    have hFactorW : ∀ k : S → ℤ, w (Φ (m₀, k)) = w m₀.1 * ∏ c : S, aC c (k c) := fun k => by
      dsimp only [w, aC]; rw [← Real.exp_sum, ← Real.exp_add]; congr 1
      rw [bDot_dualClosed2Equiv hDisj m₀ k, Int.cast_add, Int.cast_sum, add_div, neg_add,
        Finset.sum_div, ← Finset.sum_neg_distrib]
      congr 1; exact Finset.sum_congr rfl fun c _ => by push_cast; ring
    have hFactorC : ∀ k : S → ℤ, (w (Φ (m₀, k)) : ℂ) * phase (Φ (m₀, k)) =
        ((w m₀.1 : ℂ) * phase m₀.1) *
          ∏ c : S, ((aC c (k c) : ℂ) * Complex.exp (Complex.I * ((θC c * (k c : ℝ) : ℝ) : ℂ))) := fun k => by
      rw [hFactorW k, Complex.ofReal_mul, Complex.ofReal_prod, Finset.prod_mul_distrib]
      have hPh : phase (Φ (m₀, k)) = phase m₀.1 *
          ∏ c : S, Complex.exp (Complex.I * ((θC c * (k c : ℝ) : ℝ) : ℂ)) := by
        dsimp only [phase, θC]; rw [← Complex.exp_sum, ← Complex.exp_add]; congr 1
        rw [bDot_real_dualClosed2Equiv hDisj m₀ k f, mul_add, Complex.ofReal_add, mul_add,
          Finset.mul_sum, Complex.ofReal_sum, Finset.mul_sum]
        congr 1; exact Finset.sum_congr rfl fun c _ => by push_cast; ring
      rw [hPh]; ring
    have hSum1D : ∀ c : S, Summable (fun k : ℤ => aC c k) := fun c =>
      summable_gauss1D hβ (m₀.2 c.1 c.2).1 (m₀.2 c.1 c.2).2
    have hProdC := (prod_tsum_eq_tsum_pi_int (fun (c : S) (k : ℤ) =>
        (aC c k : ℂ) * Complex.exp (Complex.I * ((θC c * (k : ℝ) : ℝ) : ℂ)))
      fun c => (hSum1D c).congr fun k => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]).2
    have hProdW : (∑' k : S → ℤ, ∏ c : S, aC c (k c)) = ∏ c : S, ∑' k : ℤ, aC c k := by
      have hC := (prod_tsum_eq_tsum_pi_int (fun (c : S) (k : ℤ) => (aC c k : ℂ))
        fun c => (hSum1D c).congr fun k => by
          rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]).2
      have hRe := congrArg Complex.re hC
      simp_rw [← Complex.ofReal_prod, ← Complex.ofReal_tsum] at hRe
      rw [← Complex.ofReal_prod, Complex.ofReal_re, Complex.ofReal_re] at hRe
      exact hRe.symm
    simp_rw [hFactorC, hFactorW]
    rw [tsum_mul_left, tsum_mul_left, ← hProdC, hProdW, norm_mul, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le, hNormPhase m₀.1, mul_one, norm_prod]
    have hProdLe : (∏ c : S, ‖∑' k : ℤ, (aC c k : ℂ) * Complex.exp (Complex.I * ((θC c * (k : ℝ) : ℝ) : ℂ))‖) ≤
        ∏ c : S, (Real.exp (-δ) * ∑' k : ℤ, aC c k) := by
      refine Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun c _ => ?_
      have hb := m₀.2 c.1 c.2
      refine (norm_tsum_gauss1D_phase_le hβ hb.1 hb.2 (θC c)).trans
        (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (tsum_nonneg fun _ => (Real.exp_pos _).le))
      have hDiv := div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hη c.1 (hSU c.2)) (Real.exp_pos (-3 / β)).le)
        (by positivity : (0 : ℝ) ≤ 2 * (3 + 4 * Real.sqrt β))
      linarith
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      ← Real.exp_nat_mul, show (S.card : ℝ) * -δ = -δ * (S.card : ℝ) by ring] at hProdLe
    calc w m₀.1 * ∏ c : S, ‖∑' k : ℤ, (aC c k : ℂ) * Complex.exp (Complex.I * ((θC c * (k : ℝ) : ℝ) : ℂ))‖
        ≤ w m₀.1 * (Real.exp (-δ * (S.card : ℝ)) * ∏ c : S, ∑' k : ℤ, aC c k) :=
          mul_le_mul_of_nonneg_left hProdLe (Real.exp_pos _).le
      _ = Real.exp (-δ * (S.card : ℝ)) * (w m₀.1 * ∏ c : S, ∑' k : ℤ, aC c k) := by ring
  have hNumLe : ‖∑' m : DualClosed2 L, (w m : ℂ) * phase m‖ ≤
      Real.exp (-δ * (S.card : ℝ)) * dualClosed2Z L β := by
    rw [← Φ.tsum_eq, hSumCProd.tsum_prod]
    have hDen : dualClosed2Z L β = ∑' m₀ : DualCosetRep S, ∑' k : S → ℤ, w (Φ (m₀, k)) := by
      unfold dualClosed2Z; rw [← Φ.tsum_eq, hSumWProd.tsum_prod]
    rw [hDen, ← tsum_mul_left]
    have hSumOuterW : Summable (fun m₀ : DualCosetRep S => ∑' k : S → ℤ, w (Φ (m₀, k))) :=
      (hSumWProd.hasSum.prod_fiberwise fun m₀ => (hSumWProd.prod_factor m₀).hasSum).summable
    have hSumOuterN : Summable (fun m₀ : DualCosetRep S =>
        ‖∑' k : S → ℤ, (w (Φ (m₀, k)) : ℂ) * phase (Φ (m₀, k))‖) :=
      (hSumOuterW.mul_left (Real.exp (-δ * (S.card : ℝ)))).of_nonneg_of_le
        (fun _ => norm_nonneg _) hCosetBound
    exact (norm_tsum_le_tsum_norm hSumOuterN).trans
      (hSumOuterN.tsum_le_tsum hCosetBound (hSumOuterW.mul_left _))
  refine hExpectLe.trans ?_
  rw [div_le_iff₀ (dualClosed2Z_pos L hβ)]
  refine hNumLe.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_) (dualClosed2Z_pos L hβ).le)
  have hPackR : (U.card : ℝ) ≤ 19 * (S.card : ℝ) := by exact_mod_cast hPack
  rw [show Real.exp (-3 / β) * η / (38 * (3 + 4 * Real.sqrt β)) = δ / 19 by
    dsimp only [δ]; field_simp [show (3 + 4 * Real.sqrt β) ≠ 0 by positivity]; ring]
  nlinarith

/-- **All-`β` Exponential Upper Perimeter Bound for Unit-Charge Dual Loops:**
For EVERY `L : Fin 4 → ℕ`, EVERY `β > 0`, EVERY `α : ℝ`, and EVERY `f : BCochain ℝ L 2` with
unit dual-loop charges (`∀ c ∈ suppBd2 L f, |bd ℝ L 2 f c| = 1`):
`u1ThooftExpect L β α f ≤ exp(-smallBetaUpperPerimeterCoeff β α * |supp(d₂ f)|)`. -/
theorem u1ThooftExpect_allBeta_upper_perimeter (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) (α : ℝ)
    (f : BCochain ℝ L 2) (hUnit : ∀ c ∈ suppBd2 L f, |bd ℝ L 2 f c| = 1) :
    u1ThooftExpect L β α f ≤
      Real.exp (-(smallBetaUpperPerimeterCoeff β α * ((suppBd2 L f).card : ℝ))) := by
  have hCos0 : 0 ≤ 1 - Real.cos (2 * Real.pi * α) := by linarith [Real.cos_le_one (2 * Real.pi * α)]
  have hBnd := u1ThooftExpect_allBeta_upper_perimeter_general L hβ α f (suppBd2 L f) hCos0 fun c hc => by
    rcases (abs_eq (by norm_num : (0 : ℝ) ≤ 1)).mp (hUnit c hc) with h1 | hm1
    · rw [h1, mul_one]
    · rw [hm1, mul_neg_one, Real.cos_neg]
  simpa only [smallBetaUpperPerimeterCoeff, neg_mul] using hBnd

/-- **Genuine Two-Sided Small-`β` Perimeter Law on Every Finite Box `Λ_L` (`0 < β ≤ 1 / 70`):**
`exp(-smallBetaPerimeterCoeff β * |Γ*|) ≤ ⟨V_{α, f}⟩_{Λ_L, β} ≤ exp(-smallBetaUpperPerimeterCoeff β α * |Γ*|)`. -/
theorem u1ThooftExpect_smallBeta_two_sided_perimeter (L : Fin 4 → ℕ) {β : ℝ} (hβ0 : 0 < β)
    (hβ : β ≤ 1 / 70) (α : ℝ) (f : BCochain ℝ L 2)
    (hUnit : ∀ c ∈ suppBd2 L f, |bd ℝ L 2 f c| = 1) :
    Real.exp (-(smallBetaPerimeterCoeff β * ((suppBd2 L f).card : ℝ))) ≤
      u1ThooftExpect L β α f ∧
    u1ThooftExpect L β α f ≤
      Real.exp (-(smallBetaUpperPerimeterCoeff β α * ((suppBd2 L f).card : ℝ))) :=
  ⟨(u1ThooftExpect_smallBeta_perimeter_bound L hβ0 hβ α f).1,
   u1ThooftExpect_allBeta_upper_perimeter L hβ0 α f hUnit⟩

/-- **All-`β` Infinite-Volume Upper Perimeter Bound (`∀ β > 0`):**
For every `β > 0`, `α : ℝ`, and `S : Current2Z4` with unit coboundary charges:
`u1BulkThooftLimsup β α S ≤ exp(-smallBetaUpperPerimeterCoeff β α * |coboundary2Z4Supp S|)`. -/
theorem u1BulkThooft_allBeta_upper_perimeter {β : ℝ} (hβ : 0 < β) (α : ℝ) (S : Current2Z4)
    (hUnit : ∀ c ∈ coboundary2Z4Supp S, |coboundary2Z4 S c| = 1) :
    u1BulkThooftLimsup β α S ≤
      Real.exp (-(smallBetaUpperPerimeterCoeff β α * ((coboundary2Z4Supp S).card : ℝ))) := by
  have hBge : Filter.IsBoundedUnder (· ≥ ·) atTop (fun n => u1ThooftCenteredBox n β α S) :=
    ⟨0, Filter.eventually_map.mpr (Filter.Eventually.of_forall fun _ => (u1ThooftExpect_pos _ hβ α _).le)⟩
  refine Filter.limsup_le_of_le hBge.isCoboundedUnder_le ?_
  filter_upwards [surfaceStrictInBox_eventually_centeredBox S] with n hIn
  rw [← (card_suppBd2_restrictSurface_eq hIn).1]
  refine u1ThooftExpect_allBeta_upper_perimeter (isoL (2 * n + 1)) hβ α _ fun c hc => ?_
  let emb3 (c' : BoxCell (isoL (2 * n + 1)) 3) : Dir 3 × SiteZ4 :=
    (c'.1.1, fun σ => centeredBoxLo n σ + (c'.1.2 σ).val)
  have hVal : bd ℝ (isoL (2 * n + 1)) 2
      (intToReal2 (restrictSurfaceToBox (centeredBoxLo n) (isoL (2 * n + 1)) S)) c =
      (coboundary2Z4 S (emb3 c) : ℝ) := by
    simp only [bd, LinearMap.coe_mk, AddHom.coe_mk, coboundary2Z4, Int.cast_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    by_cases hμ : μ ∈ c.1.1.1
    · rw [dif_pos hμ, dif_pos hμ]; push_cast
      have hP : embedBoxCell2 (centeredBoxLo n) (boxFacePlus c μ hμ) =
          dir2ToPlaqZ4 ⟨c.1.1.1.erase μ, card_erase_of_mem c.1.1.2 hμ⟩ (stepZ4 (emb3 c).2 μ) :=
        Prod.ext rfl (funext fun σ => by
          by_cases hσ : σ = μ
          · subst hσ; simp [embedBoxCell2, boxFacePlus, dir2ToPlaqZ4, stepZ4, emb3]; omega
          · simp [embedBoxCell2, boxFacePlus, boxStep, dir2ToPlaqZ4, stepZ4, emb3, hσ])
      have hM : embedBoxCell2 (centeredBoxLo n) (boxFaceMinus c μ hμ) =
          dir2ToPlaqZ4 ⟨c.1.1.1.erase μ, card_erase_of_mem c.1.1.2 hμ⟩ (emb3 c).2 := rfl
      simp only [intToReal2, restrictSurfaceToBox, hP, hM]; ring
    · rw [dif_neg hμ, dif_neg hμ, Int.cast_zero]
  have hneR : bd ℝ (isoL (2 * n + 1)) 2
      (intToReal2 (restrictSurfaceToBox (centeredBoxLo n) (isoL (2 * n + 1)) S)) c ≠ 0 :=
    (Finset.mem_filter.mp hc).2
  rw [hVal] at hneR ⊢
  have hneZ : coboundary2Z4 S (emb3 c) ≠ 0 := by exact_mod_cast hneR
  have hMem : emb3 c ∈ coboundary2Z4Supp S := (mem_coboundary2Z4Supp_iff S _).mpr hneZ
  exact_mod_cast hUnit (emb3 c) hMem

/-- **Genuine Two-Sided Infinite-Volume Small-`β` Perimeter Law (`0 < β ≤ 1 / 70`):**
`exp(-smallBetaPerimeterCoeff β * |Γ*|) ≤ u1BulkThooftLiminf β α S ≤ u1BulkThooftLimsup β α S ≤ exp(-smallBetaUpperPerimeterCoeff β α * |Γ*|)`. -/
theorem u1BulkThooft_smallBeta_two_sided_perimeter {β : ℝ} (hβ0 : 0 < β) (hβ : β ≤ 1 / 70)
    (α : ℝ) (S : Current2Z4) (hUnit : ∀ c ∈ coboundary2Z4Supp S, |coboundary2Z4 S c| = 1) :
    Real.exp (-(smallBetaPerimeterCoeff β * ((coboundary2Z4Supp S).card : ℝ))) ≤
      u1BulkThooftLiminf β α S ∧
    u1BulkThooftLiminf β α S ≤ u1BulkThooftLimsup β α S ∧
    u1BulkThooftLimsup β α S ≤
      Real.exp (-(smallBetaUpperPerimeterCoeff β α * ((coboundary2Z4Supp S).card : ℝ))) :=
  ⟨(u1BulkThooft_smallBeta_perimeter_bound hβ0 hβ α S).1,
   (u1BulkThooft_smallBeta_perimeter_bound hβ0 hβ α S).2.1,
   u1BulkThooft_allBeta_upper_perimeter hβ0 α S hUnit⟩

end UpperPerimeterLaw

/-! ### 2. Non-Vacuous Sanity Check Witness -/

section Witness

private lemma dir2ToPlaqZ4_dirSet (I : Dir 2) (v : SiteZ4) :
    ({(dir2ToPlaqZ4 I v).1.1.1, (dir2ToPlaqZ4 I v).1.1.2} : Finset (Fin 4)) = I.1 := by
  dsimp only [dir2ToPlaqZ4]
  have hNe : I.1.Nonempty := Finset.card_pos.mp (by rw [I.2]; omega)
  have hSub : ({I.1.min' hNe, I.1.max' hNe} : Finset (Fin 4)) ⊆ I.1 := fun x hx => by
    rcases Finset.mem_insert.mp hx with rfl | hx'
    · exact Finset.min'_mem _ hNe
    · exact (Finset.mem_singleton.mp hx') ▸ Finset.max'_mem _ hNe
  have hLt : I.1.min' hNe < I.1.max' hNe := by
    by_contra h; push Not at h
    have hEq := le_antisymm (Finset.min'_le _ _ (Finset.max'_mem _ _)) h
    have hSub' : I.1 ⊆ {I.1.min' hNe} := fun x hx =>
      Finset.mem_singleton.mpr (le_antisymm (hEq ▸ Finset.le_max' _ _ hx) (Finset.min'_le _ _ hx))
    have hC := Finset.card_le_card hSub'; rw [I.2, Finset.card_singleton] at hC; omega
  exact Finset.eq_of_subset_of_card_le hSub (by rw [I.2, Finset.card_pair hLt.ne])

/-- Every coboundary 3-cube of `singlePlaqSurfaceZ4` carries unit charge `±1`. -/
lemma singlePlaqSurfaceZ4_unit_coboundary :
    ∀ c ∈ coboundary2Z4Supp singlePlaqSurfaceZ4, |coboundary2Z4 singlePlaqSurfaceZ4 c| = 1 := by
  intro c hc
  have hne : coboundary2Z4 singlePlaqSurfaceZ4 c ≠ 0 := (mem_coboundary2Z4Supp_iff _ _).mp hc
  unfold coboundary2Z4 singlePlaqSurfaceZ4 at hne ⊢
  obtain ⟨μ₀, _, hμ₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  have hμ₀In : μ₀ ∈ c.1.1 := by by_contra h; exact hμ₀ (dif_neg h)
  have hDir0 : ({originPlaqZ4.1.1.1, originPlaqZ4.1.1.2} : Finset (Fin 4)) = c.1.1.erase μ₀ := by
    rw [dif_pos hμ₀In] at hμ₀
    have hHit : dir2ToPlaqZ4 ⟨c.1.1.erase μ₀, card_erase_of_mem c.1.2 hμ₀In⟩ (stepZ4 c.2 μ₀) = originPlaqZ4 ∨
        dir2ToPlaqZ4 ⟨c.1.1.erase μ₀, card_erase_of_mem c.1.2 hμ₀In⟩ c.2 = originPlaqZ4 := by
      by_contra hNot; push Not at hNot
      rw [Finsupp.single_eq_of_ne hNot.1, Finsupp.single_eq_of_ne hNot.2, sub_self, mul_zero] at hμ₀
      exact hμ₀ rfl
    rcases hHit with h1 | h2
    · rw [← h1]; exact dir2ToPlaqZ4_dirSet _ _
    · rw [← h2]; exact dir2ToPlaqZ4_dirSet _ _
  have hOnly : ∀ μ : Fin 4, μ ≠ μ₀ →
      (if hμ : μ ∈ c.1.1 then (orientSign μ c.1.1 : ℤ) *
        (Finsupp.single originPlaqZ4 (1 : ℤ) (dir2ToPlaqZ4 ⟨c.1.1.erase μ, card_erase_of_mem c.1.2 hμ⟩ (stepZ4 c.2 μ)) -
         Finsupp.single originPlaqZ4 (1 : ℤ) (dir2ToPlaqZ4 ⟨c.1.1.erase μ, card_erase_of_mem c.1.2 hμ⟩ c.2)) else 0) = 0 := by
    intro μ hneμ
    by_cases hμIn : μ ∈ c.1.1
    · rw [dif_pos hμIn]
      have hDirNe : ∀ v : SiteZ4, dir2ToPlaqZ4 ⟨c.1.1.erase μ, card_erase_of_mem c.1.2 hμIn⟩ v ≠ originPlaqZ4 := fun v hEq => by
        have hSet := dir2ToPlaqZ4_dirSet ⟨c.1.1.erase μ, card_erase_of_mem c.1.2 hμIn⟩ v
        rw [hEq, hDir0] at hSet
        have hMem : μ ∈ c.1.1.erase μ₀ := Finset.mem_erase.mpr ⟨hneμ, hμIn⟩
        rw [hSet] at hMem; exact Finset.notMem_erase μ c.1.1 hMem
      rw [Finsupp.single_eq_of_ne (hDirNe _), Finsupp.single_eq_of_ne (hDirNe _), sub_self, mul_zero]
    · rw [dif_neg hμIn]
  rw [Finset.sum_eq_single μ₀ (fun μ _ hneμ => hOnly μ hneμ) (fun h => absurd (Finset.mem_univ μ₀) h),
    dif_pos hμ₀In]
  rw [dif_pos hμ₀In] at hμ₀
  have hSignAbs : |orientSign μ₀ c.1.1| = 1 := by
    rcases mul_self_eq_one_iff.mp (orientSign_sq μ₀ c.1.1) with h | h <;> rw [h] <;> norm_num
  have hNeStep : dir2ToPlaqZ4 ⟨c.1.1.erase μ₀, card_erase_of_mem c.1.2 hμ₀In⟩ (stepZ4 c.2 μ₀) ≠
      dir2ToPlaqZ4 ⟨c.1.1.erase μ₀, card_erase_of_mem c.1.2 hμ₀In⟩ c.2 := fun h =>
    stepZ4_ne_self c.2 μ₀ (congrArg Prod.snd h)
  rw [abs_mul, hSignAbs, one_mul]
  by_cases h1 : dir2ToPlaqZ4 ⟨c.1.1.erase μ₀, card_erase_of_mem c.1.2 hμ₀In⟩ (stepZ4 c.2 μ₀) = originPlaqZ4
  · rw [h1, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by rw [← h1]; exact hNeStep.symm)]; norm_num
  · by_cases h2 : dir2ToPlaqZ4 ⟨c.1.1.erase μ₀, card_erase_of_mem c.1.2 hμ₀In⟩ c.2 = originPlaqZ4
    · rw [Finsupp.single_eq_of_ne h1, h2, Finsupp.single_eq_same]; norm_num
    · exfalso; rw [Finsupp.single_eq_of_ne h1, Finsupp.single_eq_of_ne h2, sub_self, mul_zero] at hμ₀
      exact hμ₀ rfl

/-- Non-vacuous witness of the genuine two-sided small-`β` perimeter law in infinite volume for
`singlePlaqSurfaceZ4` at `β = 1 / 70` and `α = 1 / 2`. -/
theorem u1BulkThooft_smallBeta_two_sided_witness :
    0 < smallBetaUpperPerimeterCoeff (1 / 70) (1 / 2) ∧
    Real.exp (-(smallBetaPerimeterCoeff (1 / 70) * ((coboundary2Z4Supp singlePlaqSurfaceZ4).card : ℝ))) ≤
      u1BulkThooftLiminf (1 / 70) (1 / 2) singlePlaqSurfaceZ4 ∧
    u1BulkThooftLimsup (1 / 70) (1 / 2) singlePlaqSurfaceZ4 ≤
      Real.exp (-(smallBetaUpperPerimeterCoeff (1 / 70) (1 / 2) *
        ((coboundary2Z4Supp singlePlaqSurfaceZ4).card : ℝ))) ∧
    Real.exp (-(smallBetaUpperPerimeterCoeff (1 / 70) (1 / 2) *
        ((coboundary2Z4Supp singlePlaqSurfaceZ4).card : ℝ))) < 1 := by
  have hα : 0 < distToInt (1 / 2 : ℝ) := by
    rw [distToInt_eq_self_of_nonneg_of_le_half (by norm_num) (by norm_num)]; norm_num
  have hPos := smallBetaUpperPerimeterCoeff_pos (by norm_num : (0 : ℝ) < 1 / 70) hα
  have hTS := u1BulkThooft_smallBeta_two_sided_perimeter (by norm_num) le_rfl (1 / 2)
    singlePlaqSurfaceZ4 singlePlaqSurfaceZ4_unit_coboundary
  have hCardPos : (0 : ℝ) < ((coboundary2Z4Supp singlePlaqSurfaceZ4).card : ℝ) := by
    have hNe : (coboundary2Z4Supp singlePlaqSurfaceZ4).Nonempty :=
      ⟨(⟨{0, 1, 2}, by decide⟩, 0), (mem_coboundary2Z4Supp_iff _ _).mpr singlePlaqSurfaceZ4_coboundary_ne_zero⟩
    exact_mod_cast Finset.card_pos.mpr hNe
  refine ⟨hPos, hTS.1, hTS.2.2, Real.exp_lt_one_iff.mpr (by nlinarith)⟩

end Witness

end
end SymmetryPhysics.LatticeGauge.U1ThooftLargeLoop
