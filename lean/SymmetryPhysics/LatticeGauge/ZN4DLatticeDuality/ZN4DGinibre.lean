/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality.ZN4DDiracComb
import SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality.ZN4DColdHodgeDuality
import SymmetryPhysics.LatticeGauge.U1Deconfinement.VillainMonotonicity

/-!
# Exact `ℤ_N` Ginibre `G₂`, `U(1) ≤ ℤ_N` Domination, Pinning & Free ≤ Cold Monotonicity

Establishes the correlation-inequality backbone for 4D `ℤ_N` (`N ≥ 1`) Villain lattice gauge theory:

1. **Exact `ℤ_N` Ginibre `G₂` (`zn_ginibre_G2_posCos`):**
   for every `N ≥ 1`, `IsGinibreWeight W`, and `IsPosCos F, G` on `U1Torus ι`.
2. **Exact `U(1) ≤ ℤ_N` Wilson-Loop Domination (`boxVillainWilsonExpect_le_znFreeWilsonExpectRe`):**
   `(boxVillainWilsonExpect L β q J).re ≤ znFreeWilsonExpectRe L N β (fun e => ((q * J e : ℤ) : ZMod N))`
   for EVERY `L`, `N ≥ 1`, `β > 0`, `q : ℤ`, and `J`.
3. **Exact `ℤ_N` Pinning Monotonicity (`znPinning_mono`), Free ≤ Cold Domination
   (`znFreeWilsonExpectRe_le_znColdWilsonExpectRe`), & Plaquette-Subset Monotonicity
   (`znVillainSubsetExpectRe_mono`).**
-/

namespace SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality

open scoped Real ENNReal BigOperators
open MeasureTheory Filter
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement

noncomputable section

/-! ### 1. Exact `ℤ_N` Ginibre `G₂` & `U(1) ≤ ℤ_N` Domination -/

section ZNGinibreCore

/-- **Exact `ℤ_N` Ginibre Second Correlation Inequality (`G₂`):**
for EVERY `N ≥ 1`, `IsGinibreWeight W`, and `IsPosCos F, G` on `U1Torus ι`,
`(∑_a F(znToU1 a) W(znToU1 a)) * (∑_a G(znToU1 a) W(znToU1 a)) ≤ (∑_a W(znToU1 a)) * (∑_a F(znToU1 a) G(znToU1 a) W(znToU1 a))`. -/
theorem zn_ginibre_G2_posCos {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ) [NeZero N]
    {W F G : U1Torus ι → ℝ} (hW : IsGinibreWeight W) (hF : IsPosCos F) (hG : IsPosCos G) :
    (∑ a : ι → ZMod N, F (fun i => znToU1 N (a i)) * W (fun i => znToU1 N (a i))) *
      (∑ a : ι → ZMod N, G (fun i => znToU1 N (a i)) * W (fun i => znToU1 N (a i))) ≤
    (∑ a : ι → ZMod N, W (fun i => znToU1 N (a i))) *
      (∑ a : ι → ZMod N, F (fun i => znToU1 N (a i)) * G (fun i => znToU1 N (a i)) * W (fun i => znToU1 N (a i))) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  let K : ℕ → U1Torus ι → ℝ := fun M θ => ∏ i : ι, expCosKernel1 M (N • θ i)
  let Z : ℕ → ℝ := fun M => ∫ θ : U1Torus ι, K M θ ∂(μU1Torus ι)
  have hKM : ∀ M : ℕ, IsGinibreWeight (K M) := fun M => by
    refine isGinibreWeight_finset_prod Finset.univ _ fun i _ => ?_
    let Li : U1Torus ι →+ U1 :=
      { toFun := fun θ => N • θ i, map_zero' := by simp, map_add' := fun u v => by simp [smul_add] }
    exact isGinibreWeight_exp_cos_comp (Nat.cast_nonneg M) Li ((continuous_apply i).nsmul N)
  have hLimF := tendsto_expCosComb_u1Torus N (fun θ => F θ * W θ) (hF.continuous.mul hW.1)
  have hLimG := tendsto_expCosComb_u1Torus N (fun θ => G θ * W θ) (hG.continuous.mul hW.1)
  have hLimW := tendsto_expCosComb_u1Torus N W hW.1
  have hLimFG := tendsto_expCosComb_u1Torus N (fun θ => F θ * G θ * W θ)
    ((hF.continuous.mul hG.continuous).mul hW.1)
  have hLe := le_of_tendsto_of_tendsto (hLimF.mul hLimG) (hLimW.mul hLimFG)
    (Eventually.of_forall fun M => by
      have hG2 := ginibre_G2_posCos (isGinibreWeight_mul hW (hKM M)) hF hG
      have hDiv := div_le_div_of_nonneg_right hG2 (sq_nonneg (Z M))
      have hEq1 : (∫ θ, F θ * (W θ * K M θ) ∂(μU1Torus ι)) = ∫ θ, (F θ * W θ) * K M θ ∂(μU1Torus ι) :=
        integral_congr_ae (Filter.Eventually.of_forall fun θ => by ring)
      have hEq2 : (∫ θ, G θ * (W θ * K M θ) ∂(μU1Torus ι)) = ∫ θ, (G θ * W θ) * K M θ ∂(μU1Torus ι) :=
        integral_congr_ae (Filter.Eventually.of_forall fun θ => by ring)
      have hEq3 : (∫ θ, F θ * G θ * (W θ * K M θ) ∂(μU1Torus ι)) =
          ∫ θ, (F θ * G θ * W θ) * K M θ ∂(μU1Torus ι) :=
        integral_congr_ae (Filter.Eventually.of_forall fun θ => by ring)
      rw [hEq1, hEq2, hEq3] at hDiv
      simpa only [sq, mul_div_mul_comm] using hDiv)
  have hPowPos : (0 : ℝ) < (((N : ℝ)⁻¹) ^ Fintype.card ι) ^ 2 := by positivity
  have hScaled : (((N : ℝ)⁻¹) ^ Fintype.card ι) ^ 2 *
      ((∑ a : ι → ZMod N, F (fun i => znToU1 N (a i)) * W (fun i => znToU1 N (a i))) *
        (∑ a : ι → ZMod N, G (fun i => znToU1 N (a i)) * W (fun i => znToU1 N (a i)))) ≤
      (((N : ℝ)⁻¹) ^ Fintype.card ι) ^ 2 *
      ((∑ a : ι → ZMod N, W (fun i => znToU1 N (a i))) *
        (∑ a : ι → ZMod N, F (fun i => znToU1 N (a i)) * G (fun i => znToU1 N (a i)) * W (fun i => znToU1 N (a i)))) := by
    nlinarith [hLe]
  exact le_of_mul_le_mul_left hScaled hPowPos

/-- Exact identification between compact `U(1)` Villain weight at `znToU1 N a` and `znVillainWeight N β a`. -/
lemma villainWeightU1_znToU1 (N : ℕ) [NeZero N] (β : ℝ) (a : ZMod N) :
    villainWeightU1 β (znToU1 N a) = znVillainWeight N β a := rfl

lemma boxPlaqAngle_znToU1 (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] (A : ZNBoxConfig L N) (p : BoxCell L 2) :
    boxPlaqAngle L (fun e => znToU1 N (A e)) p = znToU1 N (bd (ZMod N) L 1 A p) := by
  unfold boxPlaqAngle; simp only [bd, LinearMap.coe_mk, AddHom.coe_mk, map_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases hμ : μ ∈ p.1.1.1
  · rw [dif_pos hμ, dif_pos hμ, ← zsmul_eq_mul, map_zsmul, map_sub]
  · rw [dif_neg hμ, dif_neg hμ, map_zero]

lemma boxVillainWeight_znToU1 (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] (β : ℝ) (A : ZNBoxConfig L N) :
    boxVillainWeight L β (fun e => znToU1 N (A e)) = znFreeWeight L N β A := by
  unfold boxVillainWeight znFreeWeight
  exact Finset.prod_congr rfl fun p _ => by rw [boxPlaqAngle_znToU1, villainWeightU1_znToU1]

lemma u1Char_znToU1_eq_znChar (N : ℕ) [NeZero N] (m : ℤ) (a : ZMod N) :
    u1Char m (znToU1 N a) = znChar N (m : ZMod N) a := by
  unfold znChar
  have hMod : m = ((m : ZMod N).val : ℤ) + (N : ℤ) * (m / (N : ℤ)) := by
    rw [ZMod.val_intCast]; linarith [Int.mul_ediv_add_emod m (N : ℤ)]
  conv_lhs => rw [hMod]
  rw [u1Char_add_charge, mul_comm (N : ℤ), ← u1Char_zsmul, natCast_zsmul, nsmul_znToU1_eq_zero]
  rw [show u1Char (m / (N : ℤ)) 0 = 1 by rw [show (0 : U1) = ((0 : ℝ) : U1) from rfl, u1Char_coe]; simp, mul_one]

lemma u1TorusCos_znToU1_eq_re_znWilsonLoop (L : Fin 4 → ℕ) (N : ℕ) [NeZero N]
    (J : BCochain (ZMod N) L 1) (A : ZNBoxConfig L N) :
    u1TorusCos (fun e => (J e).val) (fun e => znToU1 N (A e)) = (znWilsonLoop L N J A).re := by
  unfold u1TorusCos u1TorusChar znWilsonLoop; congr 1

lemma u1TorusCos_znToU1_int (L : Fin 4 → ℕ) (N : ℕ) [NeZero N]
    (k : BCochain ℤ L 1) (A : ZNBoxConfig L N) :
    u1TorusCos k (fun e => znToU1 N (A e)) = (znWilsonLoop L N (fun e => (k e : ZMod N)) A).re := by
  unfold u1TorusCos u1TorusChar znWilsonLoop; congr 1
  exact Finset.prod_congr rfl fun e _ => u1Char_znToU1_eq_znChar N (k e) (A e)

lemma znFreeWilsonExpectRe_eq_ratio (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] (β : ℝ)
    (J : BCochain (ZMod N) L 1) :
    znFreeWilsonExpectRe L N β J =
      (∑ A : ZNBoxConfig L N, (znWilsonLoop L N J A).re * znFreeWeight L N β A) /
        (∑ A : ZNBoxConfig L N, znFreeWeight L N β A) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  unfold znFreeWilsonExpectRe znFreeWilsonExpect znFreeZ
  rw [Complex.div_ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.re_sum, mul_div_mul_left _ _ (by positivity)]
  congr 1; refine Finset.sum_congr rfl fun A _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]

/-- **Exact `U(1) ≤ ℤ_N` Wilson-Loop Domination (`∀ L, ∀ N ≥ 1, ∀ β > 0, ∀ q, J`):**
`(boxVillainWilsonExpect L β q J).re ≤ znFreeWilsonExpectRe L N β (fun e => ((q * J e : ℤ) : ZMod N))`. -/
theorem boxVillainWilsonExpect_le_znFreeWilsonExpectRe (L : Fin 4 → ℕ) (N : ℕ) [NeZero N]
    {β : ℝ} (hβ : 0 < β) (q : ℤ) (J : BCochain ℤ L 1) :
    (boxVillainWilsonExpect L β q J).re ≤
      znFreeWilsonExpectRe L N β (fun e => ((q * J e : ℤ) : ZMod N)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  let W : BoxConfig4D L → ℝ := boxVillainWeight L β
  have hW : IsGinibreWeight W := by
    refine isGinibreWeight_finset_prod Finset.univ (fun p A => villainWeightU1 β (boxPlaqAngle L A p)) fun p _ => ?_
    simpa only [boxPlaqAngle_eq_linearU1Hom] using
      isGinibreWeight_villainWeightU1_comp hβ (linearU1Hom (plaqInc L p)) (continuous_linearU1Hom _)
  let F : BoxConfig4D L → ℝ := u1TorusCos (fun e => q * J e)
  have hF : IsPosCos F := isPosCos_u1TorusCos _
  let GM : ℕ → BoxConfig4D L → ℝ := fun M A => ∏ e : BoxCell L 1, approxKernel1 M (N • A e)
  have hGM : ∀ M : ℕ, IsPosCos (GM M) := fun M => by
    refine isPosCos_finset_prod Finset.univ _ fun e _ => ?_
    have hBase : IsPosCos (fun A : BoxConfig4D L => 1 + u1Cos (N • A e)) := by
      have hEq : (fun A : BoxConfig4D L => 1 + u1Cos (N • A e)) =
          fun A => 1 + u1TorusCos (fun e' => if e' = e then (N : ℤ) else 0) A := funext fun A => by
        congr 1; unfold u1TorusCos u1TorusChar u1Cos; congr 1
        rw [Finset.prod_eq_single e (fun e' _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h)]
        simp only [↓reduceIte]; rw [← natCast_zsmul, u1Char_zsmul, one_mul]
      rw [hEq]; exact isPosCos_add (isPosCos_const zero_le_one) (isPosCos_u1TorusCos _)
    have hPow : ∀ m : ℕ, IsPosCos (fun A : BoxConfig4D L => (1 + u1Cos (N • A e)) ^ m) := fun m => by
      induction m with
      | zero => simpa using isPosCos_const (ι := BoxCell L 1) zero_le_one
      | succ m ih => simp_rw [pow_succ]; exact isPosCos_mul ih hBase
    exact hPow M
  have hLimNum := tendsto_approxComb_u1Torus N (fun A => F A * W A) (hF.continuous.mul hW.1)
  have hLimDen := tendsto_approxComb_u1Torus N W hW.1
  have hDenPos : 0 < ((N : ℝ)⁻¹) ^ Fintype.card (BoxCell L 1) *
      ∑ A : ZNBoxConfig L N, W (fun e => znToU1 N (A e)) := by
    simp_rw [W, boxVillainWeight_znToU1]; exact znFreeZ_pos L N hβ
  have hRatioLim := hLimNum.div hLimDen hDenPos.ne'
  have hTarget : (((N : ℝ)⁻¹) ^ Fintype.card (BoxCell L 1) *
        ∑ A : ZNBoxConfig L N, F (fun e => znToU1 N (A e)) * W (fun e => znToU1 N (A e))) /
      (((N : ℝ)⁻¹) ^ Fintype.card (BoxCell L 1) *
        ∑ A : ZNBoxConfig L N, W (fun e => znToU1 N (A e))) =
      znFreeWilsonExpectRe L N β (fun e => ((q * J e : ℤ) : ZMod N)) := by
    rw [mul_div_mul_left _ _ (by positivity), znFreeWilsonExpectRe_eq_ratio]
    simp_rw [F, W, u1TorusCos_znToU1_int, boxVillainWeight_znToU1]
  rw [← hTarget]
  refine ge_of_tendsto hRatioLim (Eventually.of_forall fun M => ?_)
  have hG2 := ginibre_G2_posCos hW hF (hGM M)
  have hKpos : 0 < ∫ A : BoxConfig4D L, GM M A ∂(μBox4D L) := by
    have hEq := integral_u1Torus_nsmul N (fun φ : BoxConfig4D L => ∏ e, approxKernel1 M (φ e))
      (continuous_finsetProd _ fun e _ => (continuous_approxKernel1 M).comp (continuous_apply e))
    have hK : (∫ A : BoxConfig4D L, GM M A ∂(μBox4D L)) =
        ∫ φ : BoxConfig4D L, (∏ e, approxKernel1 M (φ e)) ∂(μBox4D L) := hEq
    rw [hK]; unfold μBox4D; rw [integral_fintype_prod_eq_prod]
    exact Finset.prod_pos fun _ _ => integral_approxKernel1_pos M
  have hWGMpos : 0 < ∫ A : BoxConfig4D L, GM M A * W A ∂(μBox4D L) := by
    obtain ⟨A₀, _, hMin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hW.1.continuousOn
    have hW0pos : 0 < W A₀ := Finset.prod_pos fun _ _ => villainWeightU1_pos hβ _
    have hLe : W A₀ * ∫ A, GM M A ∂(μBox4D L) ≤ ∫ A, GM M A * W A ∂(μBox4D L) := by
      rw [← integral_const_mul]
      exact integral_mono ((continuous_const.mul (hGM M).continuous).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (((hGM M).continuous.mul hW.1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        fun A => by
          rw [mul_comm (W A₀)]
          exact mul_le_mul_of_nonneg_left (hMin (Set.mem_univ A)) (Finset.prod_nonneg fun _ _ => approxKernel1_nonneg M _)
    exact lt_of_lt_of_le (mul_pos hW0pos hKpos) hLe
  dsimp only [Pi.div_apply]
  change (boxVillainWilsonExpect L β q J).re ≤
    ((∫ A : BoxConfig4D L, F A * W A * GM M A ∂(μBox4D L)) / (∫ A : BoxConfig4D L, GM M A ∂(μBox4D L))) /
    ((∫ A : BoxConfig4D L, W A * GM M A ∂(μBox4D L)) / (∫ A : BoxConfig4D L, GM M A ∂(μBox4D L)))
  rw [div_div_div_cancel_right₀ hKpos.ne', ← boxVillainSubsetExpectRe_univ L hβ q J]
  unfold boxVillainSubsetExpectRe
  have hEq1 : (∫ A : BoxConfig4D L, F A * W A * GM M A ∂(μBox4D L)) =
      ∫ A : BoxConfig4D L, F A * GM M A * W A ∂(μBox4D L) :=
    integral_congr_ae (Filter.Eventually.of_forall fun A => by ring)
  have hEq2 : (∫ A : BoxConfig4D L, W A * GM M A ∂(μBox4D L)) =
      ∫ A : BoxConfig4D L, GM M A * W A ∂(μBox4D L) :=
    integral_congr_ae (Filter.Eventually.of_forall fun A => by ring)
  rw [hEq1, hEq2, div_le_div_iff₀ (boxVillainSubsetZ_pos L Finset.univ hβ) hWGMpos]
  unfold boxVillainSubsetZ boxVillainSubsetWeight
  change (∫ A : BoxConfig4D L, F A * W A ∂(μBox4D L)) * (∫ A : BoxConfig4D L, GM M A * W A ∂(μBox4D L)) ≤
    (∫ A : BoxConfig4D L, W A ∂(μBox4D L)) * (∫ A : BoxConfig4D L, F A * GM M A * W A ∂(μBox4D L)) at hG2
  change (∫ A, F A * W A ∂(μBox4D L)) * (∫ A, GM M A * W A ∂(μBox4D L)) ≤
    (∫ A, F A * GM M A * W A ∂(μBox4D L)) * (∫ A, W A ∂(μBox4D L))
  linarith [hG2]

end ZNGinibreCore

/-! ### 2. Pinning Monotonicity, Free ≤ Cold Domination & Plaquette-Subset Monotonicity -/

section PinningAndFreeCold

/-- **Exact `ℤ_N` Pinning Monotonicity:** pinning any subset `S` of link variables to `0`
monotonically increases `(∑ F W) / (∑ W)` for any `IsGinibreWeight W` and `IsPosCos F`. -/
theorem znPinning_mono {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ) [NeZero N]
    {W F : U1Torus ι → ℝ} (hW : IsGinibreWeight W)
    (hWpos : ∀ a : ι → ZMod N, 0 < W (fun i => znToU1 N (a i)))
    (hF : IsPosCos F) (S : Finset ι) :
    (∑ a : ι → ZMod N, F (fun i => znToU1 N (a i)) * W (fun i => znToU1 N (a i))) /
      (∑ a : ι → ZMod N, W (fun i => znToU1 N (a i))) ≤
    (∑ a ∈ (Finset.univ : Finset (ι → ZMod N)).filter (fun a => ∀ i ∈ S, a i = 0),
        F (fun i => znToU1 N (a i)) * W (fun i => znToU1 N (a i))) /
      (∑ a ∈ (Finset.univ : Finset (ι → ZMod N)).filter (fun a => ∀ i ∈ S, a i = 0),
        W (fun i => znToU1 N (a i))) := by
  let G : U1Torus ι → ℝ := fun θ =>
    ∏ i ∈ S, ∑ r : ZMod N, u1TorusCos (fun j => if j = i then (r.val : ℤ) else 0) θ
  have hG : IsPosCos G := by
    refine isPosCos_finset_prod S _ fun i _ => ?_
    have hSum : ∀ (t : Finset (ZMod N)),
        IsPosCos (fun θ : U1Torus ι => ∑ r ∈ t, u1TorusCos (fun j => if j = i then (r.val : ℤ) else 0) θ) := fun t => by
      induction t using Finset.induction_on with
      | empty => simpa using isPosCos_const (ι := ι) le_rfl
      | @insert r s hr ih =>
        simp_rw [Finset.sum_insert hr]
        exact isPosCos_add (isPosCos_u1TorusCos _) ih
    exact hSum Finset.univ
  have hGeval : ∀ a : ι → ZMod N,
      G (fun i => znToU1 N (a i)) = if ∀ i ∈ S, a i = 0 then (N : ℝ) ^ S.card else 0 := fun a => by
    have hFac : ∀ i : ι, (∑ r : ZMod N, u1TorusCos (fun j => if j = i then (r.val : ℤ) else 0)
        (fun j => znToU1 N (a j))) = if a i = 0 then (N : ℝ) else 0 := fun i => by
      have hTerm : ∀ r : ZMod N,
          u1TorusCos (fun j => if j = i then (r.val : ℤ) else 0) (fun j => znToU1 N (a j)) =
            (znChar N r (a i)).re := fun r => by
        unfold u1TorusCos u1TorusChar; congr 1
        rw [Finset.prod_eq_single i (fun j _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ _) h)]
        simp [znChar]
      simp_rw [hTerm, ← Complex.re_sum]
      have hSumC : (∑ r : ZMod N, znChar N r (a i)) = if a i = 0 then (N : ℂ) else 0 := by
        have hSym : ∀ r : ZMod N, znChar N r (a i) = znChar N (a i) r := fun r => by
          rw [show znChar N r (a i) = znChar N 1 (r * a i) by rw [← znChar_mul_left, one_mul],
            show znChar N (a i) r = znChar N 1 (a i * r) by rw [← znChar_mul_left, one_mul], mul_comm]
        simp_rw [hSym]; exact sum_znChar N (a i)
      rw [hSumC]; split_ifs <;> simp
    dsimp only [G]; simp_rw [hFac]
    by_cases hall : ∀ i ∈ S, a i = 0
    · rw [if_pos hall]
      calc ∏ i ∈ S, (if a i = 0 then (N : ℝ) else 0)
          = ∏ _i ∈ S, (N : ℝ) := Finset.prod_congr rfl fun i hi => if_pos (hall i hi)
        _ = (N : ℝ) ^ S.card := Finset.prod_const _
    · rw [if_neg hall]; push Not at hall; rcases hall with ⟨i₀, hi₀S, hi₀ne⟩
      exact Finset.prod_eq_zero hi₀S (if_neg hi₀ne)
  have hG2 := zn_ginibre_G2_posCos N hW hF hG
  have hPowPos : (0 : ℝ) < (N : ℝ) ^ S.card := pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))) _
  have hSumGW : (∑ a : ι → ZMod N, G (fun i => znToU1 N (a i)) * W (fun i => znToU1 N (a i))) =
      (N : ℝ) ^ S.card * ∑ a ∈ (Finset.univ : Finset (ι → ZMod N)).filter (fun a => ∀ i ∈ S, a i = 0),
        W (fun i => znToU1 N (a i)) := by
    simp_rw [hGeval, Finset.mul_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  have hSumFGW : (∑ a : ι → ZMod N, F (fun i => znToU1 N (a i)) * G (fun i => znToU1 N (a i)) * W (fun i => znToU1 N (a i))) =
      (N : ℝ) ^ S.card * ∑ a ∈ (Finset.univ : Finset (ι → ZMod N)).filter (fun a => ∀ i ∈ S, a i = 0),
        F (fun i => znToU1 N (a i)) * W (fun i => znToU1 N (a i)) := by
    simp_rw [hGeval, Finset.mul_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun a _ => by split_ifs <;> ring
  rw [hSumGW, hSumFGW] at hG2
  have hZ1pos : 0 < ∑ a : ι → ZMod N, W (fun i => znToU1 N (a i)) :=
    Finset.sum_pos (fun a _ => hWpos a) ⟨0, Finset.mem_univ _⟩
  have hZ2pos : 0 < ∑ a ∈ (Finset.univ : Finset (ι → ZMod N)).filter (fun a => ∀ i ∈ S, a i = 0),
      W (fun i => znToU1 N (a i)) :=
    Finset.sum_pos (fun a _ => hWpos a) ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩⟩
  rw [div_le_div_iff₀ hZ1pos hZ2pos]
  nlinarith [hG2]

/-- Exact vanishing of `bd 1 (extendColdZero B) q` on every boundary plaquette `¬ IsColdIntCell L q`. -/
lemma bd1_extendColdZero_eq_zero_of_not_coldInt (L : Fin 4 → ℕ) (N : ℕ)
    (B : ColdIntCell L 1 → ZMod N) {q : BoxCell (boxDualL L) 2} (hq : ¬ IsColdIntCell L q) :
    bd (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L B) q = 0 := by
  simp only [bd, LinearMap.coe_mk, AddHom.coe_mk]
  unfold IsColdIntCell at hq; push Not at hq
  rcases hq with ⟨α, hαq, hOut⟩
  refine Finset.sum_eq_zero fun μ _ => ?_
  by_cases hμ : μ ∈ q.1.1.1
  · rw [dif_pos hμ]
    have hne : α ≠ μ := fun h => hαq (h ▸ hμ)
    have hNotP : ¬ IsColdIntCell L (boxFacePlus q μ hμ) := fun hP => by
      have hα0 : α ∉ (boxFacePlus q μ hμ).1.1.1 := fun h => hαq (Finset.mem_of_mem_erase h)
      have hB := hP α hα0
      simp only [boxFacePlus, boxStep_ne _ _ hne] at hB
      rcases lt_or_ge (q.1.2 α).val 1 with h1 | h2
      · omega
      · exact absurd hB.2 (not_lt.mpr (hOut h2))
    have hNotM : ¬ IsColdIntCell L (boxFaceMinus q μ hμ) := fun hM => by
      have hα0 : α ∉ (boxFaceMinus q μ hμ).1.1.1 := fun h => hαq (Finset.mem_of_mem_erase h)
      have hB := hM α hα0
      simp only [boxFaceMinus] at hB
      rcases lt_or_ge (q.1.2 α).val 1 with h1 | h2
      · omega
      · exact absurd hB.2 (not_lt.mpr (hOut h2))
    simp [extendColdZero, hNotP, hNotM]
  · rw [dif_neg hμ]

private lemma sum_filter_pin_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ) [NeZero N]
    (P : ι → Prop) [DecidablePred P] (f : (ι → ZMod N) → ℝ) :
    (∑ a ∈ (Finset.univ : Finset (ι → ZMod N)).filter
        (fun a => ∀ i ∈ (Finset.univ : Finset ι).filter (fun i => ¬ P i), a i = 0), f a) =
      ∑ b : { i : ι // P i } → ZMod N, f (fun i => if h : P i then b ⟨i, h⟩ else 0) := by
  symm
  refine Finset.sum_bij (fun (b : { i : ι // P i } → ZMod N) _ => fun i => if h : P i then b ⟨i, h⟩ else 0)
    (fun b _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i hi => by
      have hnot : ¬ P i := (Finset.mem_filter.mp hi).2; exact dif_neg hnot⟩)
    (fun b₁ _ b₂ _ hEq => funext fun ⟨i, hi⟩ => by
      have h := congrFun hEq i; simp only [dif_pos hi] at h; exact h)
    (fun a ha => ⟨fun i => a i.1, Finset.mem_univ _, funext fun i => by
      by_cases hi : P i
      · simp [hi]
      · simp only [dif_neg hi]
        exact ((Finset.mem_filter.mp ha).2 i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)).symm⟩)
    (fun _ _ => rfl)

/-- **Exact `ℤ_N` Pinning Monotonicity (Predicate Form):** pinning all link variables outside
`{ i // P i }` to `0` monotonically increases `(∑ F W) / (∑ W)` for any `IsGinibreWeight W` and
`IsPosCos F`. -/
theorem znPinning_mono_pred {ι : Type*} [Fintype ι] [DecidableEq ι] (N : ℕ) [NeZero N]
    {W F : U1Torus ι → ℝ} (hW : IsGinibreWeight W)
    (hWpos : ∀ a : ι → ZMod N, 0 < W (fun i => znToU1 N (a i)))
    (hF : IsPosCos F) (P : ι → Prop) [DecidablePred P] :
    (∑ a : ι → ZMod N, F (fun i => znToU1 N (a i)) * W (fun i => znToU1 N (a i))) /
      (∑ a : ι → ZMod N, W (fun i => znToU1 N (a i))) ≤
    (∑ b : { i : ι // P i } → ZMod N,
        F (fun i => znToU1 N (if h : P i then b ⟨i, h⟩ else 0)) *
        W (fun i => znToU1 N (if h : P i then b ⟨i, h⟩ else 0))) /
      (∑ b : { i : ι // P i } → ZMod N,
        W (fun i => znToU1 N (if h : P i then b ⟨i, h⟩ else 0))) := by
  let S : Finset ι := (Finset.univ : Finset ι).filter (fun i => ¬ P i)
  have hPin := znPinning_mono N hW hWpos hF S
  have hNum : (∑ a ∈ (Finset.univ : Finset (ι → ZMod N)).filter (fun a => ∀ i ∈ S, a i = 0),
        F (fun i => znToU1 N (a i)) * W (fun i => znToU1 N (a i))) =
      ∑ b : { i : ι // P i } → ZMod N,
        F (fun i => znToU1 N (if h : P i then b ⟨i, h⟩ else 0)) *
        W (fun i => znToU1 N (if h : P i then b ⟨i, h⟩ else 0)) :=
    sum_filter_pin_eq N P (fun a : ι → ZMod N => F (fun i => znToU1 N (a i)) * W (fun i => znToU1 N (a i)))
  have hDen : (∑ a ∈ (Finset.univ : Finset (ι → ZMod N)).filter (fun a => ∀ i ∈ S, a i = 0),
        W (fun i => znToU1 N (a i))) =
      ∑ b : { i : ι // P i } → ZMod N, W (fun i => znToU1 N (if h : P i then b ⟨i, h⟩ else 0)) :=
    sum_filter_pin_eq N P (fun a : ι → ZMod N => W (fun i => znToU1 N (a i)))
  rwa [hNum, hDen] at hPin

/-- Helper equating ratios of `Fintype` sums across any two `Fintype` instances without unfolding. -/
lemma div_sum_congr_fintype {α : Type*} {inst1 inst2 : Fintype α}
    (f g h k : α → ℝ) (hNum : ∀ a, f a = h a) (hDen : ∀ a, g a = k a) :
    (@Finset.sum α ℝ _ (@Finset.univ α inst1) f) / (@Finset.sum α ℝ _ (@Finset.univ α inst1) g) =
    (@Finset.sum α ℝ _ (@Finset.univ α inst2) h) / (@Finset.sum α ℝ _ (@Finset.univ α inst2) k) := by
  have hEq : inst1 = inst2 := Subsingleton.elim inst1 inst2
  subst hEq
  exact congrArg₂ (· / ·) (Finset.sum_congr rfl fun a _ => hNum a) (Finset.sum_congr rfl fun a _ => hDen a)

/-- **Exact Free BC ≤ Cold BC Wilson-Loop Domination (`∀ L, ∀ N ≥ 1, ∀ β > 0`):**
on `Λ_{boxDualL L}`, for every cold-interior current `J : ColdIntCell L 1 → ZMod N`,
`znFreeWilsonExpectRe (boxDualL L) N β (extendColdZero (ZMod N) L J) ≤ znColdWilsonExpectRe L N β J`. -/
theorem znFreeWilsonExpectRe_le_znColdWilsonExpectRe (L : Fin 4 → ℕ) (N : ℕ) [NeZero N]
    {β : ℝ} (hβ : 0 < β) (J : ColdIntCell L 1 → ZMod N) :
    znFreeWilsonExpectRe (boxDualL L) N β (extendColdZero (ZMod N) L J) ≤
      znColdWilsonExpectRe L N β J := by
  have hW : IsGinibreWeight (boxVillainWeight (boxDualL L) β) := by
    refine isGinibreWeight_finset_prod Finset.univ
      (fun p A => villainWeightU1 β (boxPlaqAngle (boxDualL L) A p)) fun p _ => ?_
    simpa only [boxPlaqAngle_eq_linearU1Hom] using
      isGinibreWeight_villainWeightU1_comp hβ (linearU1Hom (plaqInc (boxDualL L) p)) (continuous_linearU1Hom _)
  have hPin := znPinning_mono_pred N hW
    (fun A => by rw [boxVillainWeight_znToU1]; exact znFreeWeight_pos (boxDualL L) N hβ A)
    (isPosCos_u1TorusCos (fun e => (extendColdZero (ZMod N) L J e).val)) (IsColdIntCell L)
  have hLHS : znFreeWilsonExpectRe (boxDualL L) N β (extendColdZero (ZMod N) L J) =
      (∑ A : ZNBoxConfig (boxDualL L) N,
        u1TorusCos (fun e => (extendColdZero (ZMod N) L J e).val) (fun e => znToU1 N (A e)) *
          boxVillainWeight (boxDualL L) β (fun e => znToU1 N (A e))) /
      (∑ A : ZNBoxConfig (boxDualL L) N, boxVillainWeight (boxDualL L) β (fun e => znToU1 N (A e))) := by
    rw [znFreeWilsonExpectRe_eq_ratio]
    exact div_sum_congr_fintype _ _ _ _
      (fun A => by rw [u1TorusCos_znToU1_eq_re_znWilsonLoop, boxVillainWeight_znToU1])
      (fun A => by rw [boxVillainWeight_znToU1])
  let c0 : ℝ := (znVillainWeight N β 0) ^ Fintype.card { q : BoxCell (boxDualL L) 2 // ¬ IsColdIntCell L q }
  have hc0Pos : 0 < c0 := pow_pos (znVillainWeight_pos hβ 0) _
  have hWtExt : ∀ B : ColdIntCell L 1 → ZMod N,
      znFreeWeight (boxDualL L) N β (extendColdZero (ZMod N) L B) = c0 * znColdDualWeight L N β B := fun B => by
    unfold znFreeWeight znColdDualWeight
    rw [← Fintype.prod_subtype_mul_prod_subtype (IsColdIntCell L)
      (fun q : BoxCell (boxDualL L) 2 => znVillainWeight N β (bd (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L B) q))]
    rw [mul_comm]; congr 1
    calc ∏ q : { q : BoxCell (boxDualL L) 2 // ¬ IsColdIntCell L q },
            znVillainWeight N β (bd (ZMod N) (boxDualL L) 1 (extendColdZero (ZMod N) L B) q.1)
        = ∏ _q : { q : BoxCell (boxDualL L) 2 // ¬ IsColdIntCell L q }, znVillainWeight N β 0 :=
          Finset.prod_congr rfl fun q _ => by rw [bd1_extendColdZero_eq_zero_of_not_coldInt L N B q.2]
      _ = c0 := by rw [Finset.prod_const, Finset.card_univ]
  have hLoopExt : ∀ B : ColdIntCell L 1 → ZMod N,
      znWilsonLoop (boxDualL L) N (extendColdZero (ZMod N) L J) (extendColdZero (ZMod N) L B) =
        ∏ e : ColdIntCell L 1, znChar N (J e) (B e) := fun B => by
    unfold znWilsonLoop
    rw [← Fintype.prod_subtype_mul_prod_subtype (IsColdIntCell L)
      (fun e : BoxCell (boxDualL L) 1 => znChar N (extendColdZero (ZMod N) L J e) (extendColdZero (ZMod N) L B e))]
    have hIn : (∏ e : ColdIntCell L 1, znChar N (extendColdZero (ZMod N) L J e.1) (extendColdZero (ZMod N) L B e.1)) =
        ∏ e : ColdIntCell L 1, znChar N (J e) (B e) :=
      Finset.prod_congr rfl fun e _ => by simp [extendColdZero, e.2]
    have hOut : (∏ e : { e : BoxCell (boxDualL L) 1 // ¬ IsColdIntCell L e },
        znChar N (extendColdZero (ZMod N) L J e.1) (extendColdZero (ZMod N) L B e.1)) = 1 :=
      Finset.prod_eq_one fun e _ => by simp [extendColdZero, e.2, znChar]
    rw [hIn, hOut, mul_one]
  have hRHS : (∑ B : ColdIntCell L 1 → ZMod N,
        u1TorusCos (fun e => (extendColdZero (ZMod N) L J e).val) (fun e => znToU1 N (if h : IsColdIntCell L e then B ⟨e, h⟩ else 0)) *
          boxVillainWeight (boxDualL L) β (fun e => znToU1 N (if h : IsColdIntCell L e then B ⟨e, h⟩ else 0))) /
      (∑ B : ColdIntCell L 1 → ZMod N,
        boxVillainWeight (boxDualL L) β (fun e => znToU1 N (if h : IsColdIntCell L e then B ⟨e, h⟩ else 0))) =
      znColdWilsonExpectRe L N β J := by
    have hNumEq : (∑ B : ColdIntCell L 1 → ZMod N,
        u1TorusCos (fun e => (extendColdZero (ZMod N) L J e).val) (fun e => znToU1 N (extendColdZero (ZMod N) L B e)) *
          boxVillainWeight (boxDualL L) β (fun e => znToU1 N (extendColdZero (ZMod N) L B e))) =
        c0 * ∑ B : ColdIntCell L 1 → ZMod N, (∏ e : ColdIntCell L 1, znChar N (J e) (B e)).re * znColdDualWeight L N β B := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B _ => ?_
      rw [u1TorusCos_znToU1_eq_re_znWilsonLoop, boxVillainWeight_znToU1, hLoopExt B, hWtExt B]; ring
    have hDenEq : (∑ B : ColdIntCell L 1 → ZMod N,
        boxVillainWeight (boxDualL L) β (fun e => znToU1 N (extendColdZero (ZMod N) L B e))) =
        c0 * ∑ B : ColdIntCell L 1 → ZMod N, znColdDualWeight L N β B := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun B _ => ?_
      rw [boxVillainWeight_znToU1, hWtExt B]
    have hExtEq : ∀ B : ColdIntCell L 1 → ZMod N,
        (fun e => znToU1 N (if h : IsColdIntCell L e then B ⟨e, h⟩ else 0)) =
          fun e => znToU1 N (extendColdZero (ZMod N) L B e) := fun _ => rfl
    simp_rw [hExtEq]
    rw [hNumEq, hDenEq, mul_div_mul_left _ _ hc0Pos.ne']
    unfold znColdWilsonExpectRe znColdWilsonExpect
    rw [Complex.div_ofReal_re, Complex.re_sum]
    exact div_sum_congr_fintype _ _ _ _
      (fun B => by rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero])
      (fun _ => rfl)
  rw [hLHS, ← hRHS]
  refine le_trans (le_of_eq (div_sum_congr_fintype _ _ _ _ (fun _ => rfl) (fun _ => rfl)))
    (hPin.trans (le_of_eq (div_sum_congr_fintype _ _ _ _ (fun _ => rfl) (fun _ => rfl))))

/-- Plaquette-subset Boltzmann weight and real expectation for 4D `ℤ_N` Villain LGT on `Λ_L`. -/
def znVillainSubsetWeight (L : Fin 4 → ℕ) (P : Finset (BoxCell L 2)) (N : ℕ) [NeZero N]
    (β : ℝ) (A : ZNBoxConfig L N) : ℝ :=
  ∏ p ∈ P, znVillainWeight N β (bd (ZMod N) L 1 A p)

def znVillainSubsetExpectRe (L : Fin 4 → ℕ) (P : Finset (BoxCell L 2)) (N : ℕ) [NeZero N]
    (β : ℝ) (J : BCochain (ZMod N) L 1) : ℝ :=
  (∑ A : ZNBoxConfig L N, (znWilsonLoop L N J A).re * znVillainSubsetWeight L P N β A) /
    (∑ A : ZNBoxConfig L N, znVillainSubsetWeight L P N β A)

lemma znVillainSubsetExpectRe_univ (L : Fin 4 → ℕ) (N : ℕ) [NeZero N] (β : ℝ) (J : BCochain (ZMod N) L 1) :
    znVillainSubsetExpectRe L Finset.univ N β J = znFreeWilsonExpectRe L N β J := by
  rw [znFreeWilsonExpectRe_eq_ratio]; rfl

/-- **Exact `ℤ_N` Plaquette-Subset Monotonicity (`∀ L, P₁ ⊆ P₂, N ≥ 1, β > 0`).** -/
theorem znVillainSubsetExpectRe_mono (L : Fin 4 → ℕ) {P₁ P₂ : Finset (BoxCell L 2)}
    (hSub : P₁ ⊆ P₂) (N : ℕ) [NeZero N] {β : ℝ} (hβ : 0 < β) (J : BCochain (ZMod N) L 1) :
    znVillainSubsetExpectRe L P₁ N β J ≤ znVillainSubsetExpectRe L P₂ N β J := by
  have hW : IsGinibreWeight (boxVillainSubsetWeight L P₁ β) := by
    refine isGinibreWeight_finset_prod P₁ (fun p A => villainWeightU1 β (boxPlaqAngle L A p)) fun p _ => ?_
    simpa only [boxPlaqAngle_eq_linearU1Hom] using
      isGinibreWeight_villainWeightU1_comp hβ (linearU1Hom (plaqInc L p)) (continuous_linearU1Hom _)
  have hG : IsPosCos (boxVillainSubsetWeight L (P₂ \ P₁) β) := by
    refine isPosCos_finset_prod (P₂ \ P₁) (fun p A => villainWeightU1 β (boxPlaqAngle L A p)) fun p _ => ?_
    simpa only [boxPlaqAngle_eq_linearU1Hom, linearU1Hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] using
      isPosCos_villainWeightU1_linear hβ (plaqInc L p)
  have hSubWt : ∀ (P : Finset (BoxCell L 2)) (A : ZNBoxConfig L N),
      boxVillainSubsetWeight L P β (fun e => znToU1 N (A e)) = znVillainSubsetWeight L P N β A := fun P A => by
    unfold boxVillainSubsetWeight znVillainSubsetWeight
    exact Finset.prod_congr rfl fun p _ => by rw [boxPlaqAngle_znToU1, villainWeightU1_znToU1]
  have hProd : ∀ A : ZNBoxConfig L N,
      znVillainSubsetWeight L (P₂ \ P₁) N β A * znVillainSubsetWeight L P₁ N β A =
        znVillainSubsetWeight L P₂ N β A := fun A => by
    unfold znVillainSubsetWeight
    rw [← Finset.prod_union Finset.sdiff_disjoint, Finset.sdiff_union_of_subset hSub]
  have hG2 := zn_ginibre_G2_posCos N hW (isPosCos_u1TorusCos (fun e => (J e).val)) hG
  simp_rw [u1TorusCos_znToU1_eq_re_znWilsonLoop, hSubWt, mul_assoc _ (znVillainSubsetWeight L (P₂ \ P₁) N β _), hProd] at hG2
  have hZ1 : 0 < ∑ A : ZNBoxConfig L N, znVillainSubsetWeight L P₁ N β A :=
    Finset.sum_pos (fun A _ => Finset.prod_pos fun _ _ => znVillainWeight_pos hβ _) ⟨0, Finset.mem_univ _⟩
  have hZ2 : 0 < ∑ A : ZNBoxConfig L N, znVillainSubsetWeight L P₂ N β A :=
    Finset.sum_pos (fun A _ => Finset.prod_pos fun _ _ => znVillainWeight_pos hβ _) ⟨0, Finset.mem_univ _⟩
  unfold znVillainSubsetExpectRe
  rw [div_le_div_iff₀ hZ1 hZ2]; linarith [hG2]

end PinningAndFreeCold

end
end SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality
