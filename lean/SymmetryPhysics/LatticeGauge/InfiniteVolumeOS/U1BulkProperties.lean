/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.InfiniteVolumeOS.U1BulkState

/-!
# Positivity, Rectangular Agreement & Single-Plaquette Strict Bound for 4D `U(1)` Villain Bulk State

Establishes three core properties of the infinite-volume free-BC 4D compact `U(1)` Villain state
`u1BulkState β` (`∀ β > 0`):

1. **Finite-Box Evaluation & State Positivity (`tendsto_u1BoxState_centeredBox`, `u1BulkState_pos`):**
   Every local observable `F : U1LocalObs` evaluates to a continuous gauge-invariant function on
   every finite box, converges along centered cubes `[-n, n]⁴` to `u1BulkState β F`, and satisfies
   `0 ≤ (u1BulkState β (F^* * F)).re` and `(u1BulkState β (F^* * F)).im = 0`.
2. **Exact Agreement with Rectangular Bulk Wilson Loops (`u1BulkWilson_rect_eq_u1VillainBulkWilson`):**
   `u1BulkWilson β (rectCurrentZ4 v₀ q R T) = u1VillainBulkWilson β v₀ q R T` for every `β > 0`,
   `v₀ ∈ ℤ⁴`, `q : ℤ`, and `1 ≤ R, T`.
3. **Uniform Strict Single-Plaquette Bound (`u1BulkWilson_refPlaq_lt_one`):**
   Via a single-link `π`-shift on one edge of `refSpatialPlaqZ4` (affecting at most 6 incident
   plaquettes in 4D), proves `u1BulkWilson β refSpatialPlaqCurrentZ4.1 < 1` for **EVERY `β > 0`**.
-/

namespace SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

open scoped Real ENNReal BigOperators
open MeasureTheory Filter
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.Z2D4Thermo

noncomputable section

/-! ### 1. Finite-Box Evaluation & State Positivity (`∀ β > 0`) -/

/-- Evaluation of a local observable `F : U1LocalObs` on a finite box `[lo, lo + L)`. -/
def evalU1ObsBox (lo : SiteZ4) (L : Fin 4 → ℕ) (F : U1LocalObs) (A : BoxConfig4D L) : ℂ :=
  F.coeff.sum fun J c => c * boxWilsonLoop L 1 (restrictCurrentToBox lo L J.1) A

lemma evalU1ObsBox_zero (lo : SiteZ4) (L : Fin 4 → ℕ) (A : BoxConfig4D L) :
    evalU1ObsBox lo L 0 A = 0 := by simp [evalU1ObsBox]

lemma evalU1ObsBox_add (lo : SiteZ4) (L : Fin 4 → ℕ) (F₁ F₂ : U1LocalObs) (A : BoxConfig4D L) :
    evalU1ObsBox lo L (F₁ + F₂) A = evalU1ObsBox lo L F₁ A + evalU1ObsBox lo L F₂ A := by
  unfold evalU1ObsBox; rw [AddMonoidAlgebra.coeff_add]
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by ring)

lemma evalU1ObsBox_single (lo : SiteZ4) (L : Fin 4 → ℕ) (J : ClosedCurrentZ4) (c : ℂ)
    (A : BoxConfig4D L) :
    evalU1ObsBox lo L (AddMonoidAlgebra.single J c) A =
      c * boxWilsonLoop L 1 (restrictCurrentToBox lo L J.1) A := by
  unfold evalU1ObsBox; rw [AddMonoidAlgebra.coeff_single, Finsupp.sum_single_index (by simp)]

lemma evalU1ObsBox_mul (lo : SiteZ4) (L : Fin 4 → ℕ) (F₁ F₂ : U1LocalObs) (A : BoxConfig4D L) :
    evalU1ObsBox lo L (F₁ * F₂) A = evalU1ObsBox lo L F₁ A * evalU1ObsBox lo L F₂ A := by
  induction F₁ using AddMonoidAlgebra.induction_linear with
  | zero => simp [evalU1ObsBox_zero]
  | add a b iha ihb => rw [add_mul, evalU1ObsBox_add, evalU1ObsBox_add, add_mul, iha, ihb]
  | single J₁ c₁ =>
    induction F₂ using AddMonoidAlgebra.induction_linear with
    | zero => simp [evalU1ObsBox_zero]
    | add a b iha ihb => rw [mul_add, evalU1ObsBox_add, evalU1ObsBox_add, mul_add, iha, ihb]
    | single J₂ c₂ =>
      rw [AddMonoidAlgebra.single_mul_single, evalU1ObsBox_single, evalU1ObsBox_single,
        evalU1ObsBox_single]
      have hLoop : boxWilsonLoop L 1 (restrictCurrentToBox lo L (J₁ + J₂).1) A =
          boxWilsonLoop L 1 (restrictCurrentToBox lo L J₁.1) A *
          boxWilsonLoop L 1 (restrictCurrentToBox lo L J₂.1) A := by
        unfold boxWilsonLoop; rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun e _ => ?_
        simp only [restrictCurrentToBox, AddSubgroup.coe_add, Finsupp.add_apply, one_mul,
          u1Char_add_charge]
      rw [hLoop]; ring

lemma evalU1ObsBox_star (lo : SiteZ4) (L : Fin 4 → ℕ) (F : U1LocalObs) (A : BoxConfig4D L) :
    evalU1ObsBox lo L (u1ObsStar F) A = starRingEnd ℂ (evalU1ObsBox lo L F A) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [evalU1ObsBox_zero]
  | add a b iha ihb => rw [map_add, evalU1ObsBox_add, evalU1ObsBox_add, map_add, iha, ihb]
  | single J c =>
    rw [u1ObsStar, groupAlgAntiInvol_single, evalU1ObsBox_single, evalU1ObsBox_single, map_mul]
    congr 1
    change boxWilsonLoop L 1 (restrictCurrentToBox lo L (-J).1) A =
      starRingEnd ℂ (boxWilsonLoop L 1 (restrictCurrentToBox lo L J.1) A)
    unfold boxWilsonLoop; rw [map_prod]
    exact Finset.prod_congr rfl fun e _ => by
      simp only [restrictCurrentToBox, AddSubgroup.coe_neg, Finsupp.neg_apply, mul_neg,
        ← star_u1Char, Complex.star_def]

lemma continuous_evalU1ObsBox (lo : SiteZ4) (L : Fin 4 → ℕ) (F : U1LocalObs) :
    Continuous (evalU1ObsBox lo L F) := by
  unfold evalU1ObsBox Finsupp.sum
  exact continuous_finsetSum _ fun J _ => continuous_const.mul (continuous_boxWilsonLoop L 1 _)

/-- Finite-box normalized Villain expectation of `F : U1LocalObs` on `[lo, lo + L)`. -/
def u1BoxState (lo : SiteZ4) (L : Fin 4 → ℕ) (β : ℝ) (F : U1LocalObs) : ℂ :=
  (∫ A : BoxConfig4D L, evalU1ObsBox lo L F A * (boxVillainWeight L β A : ℂ) ∂(μBox4D L)) /
    (boxVillainZ L β : ℂ)

lemma u1BoxState_zero (lo : SiteZ4) (L : Fin 4 → ℕ) (β : ℝ) : u1BoxState lo L β 0 = 0 := by
  unfold u1BoxState; simp [evalU1ObsBox_zero]

lemma u1BoxState_add (lo : SiteZ4) (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) (F₁ F₂ : U1LocalObs) :
    u1BoxState lo L β (F₁ + F₂) = u1BoxState lo L β F₁ + u1BoxState lo L β F₂ := by
  unfold u1BoxState; rw [← add_div]; congr 1
  have hI : ∀ G : U1LocalObs, Integrable (fun A : BoxConfig4D L =>
      evalU1ObsBox lo L G A * (boxVillainWeight L β A : ℂ)) (μBox4D L) := fun G =>
    ((continuous_evalU1ObsBox lo L G).mul (Complex.continuous_ofReal.comp
      (continuous_boxVillainSubsetWeight L Finset.univ hβ))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  rw [← integral_add (hI F₁) (hI F₂)]
  exact integral_congr_ae (Filter.Eventually.of_forall fun A => by
    simp only [evalU1ObsBox_add, add_mul])

lemma u1BoxState_single (lo : SiteZ4) (L : Fin 4 → ℕ) (β : ℝ) (J : ClosedCurrentZ4) (c : ℂ) :
    u1BoxState lo L β (AddMonoidAlgebra.single J c) =
      c * boxVillainWilsonExpect L β 1 (restrictCurrentToBox lo L J.1) := by
  unfold u1BoxState boxVillainWilsonExpect
  simp_rw [evalU1ObsBox_single, mul_assoc, integral_const_mul, mul_div_assoc]

/-- Convergence of the finite-box state on centered cubes `[-n, n]⁴` to `u1BulkState β F`
for EVERY `β > 0` and EVERY `F : U1LocalObs`. -/
theorem tendsto_u1BoxState_centeredBox {β : ℝ} (hβ : 0 < β) (F : U1LocalObs) :
    Tendsto (fun n => u1BoxState (centeredBoxLo n) (centeredBoxL n) β F) atTop
      (nhds (u1BulkState β F)) := by
  induction F using AddMonoidAlgebra.induction_linear with
  | zero => simp [u1BoxState_zero]
  | add a b iha ihb =>
    simp_rw [u1BoxState_add _ _ hβ, map_add]; exact iha.add ihb
  | single J c =>
    have hS : u1BulkState β (AddMonoidAlgebra.single J c) = c * (u1BulkWilson β J : ℂ) := by
      have hEq : AddMonoidAlgebra.single J c = c • u1WilsonObs J := by
        rw [u1WilsonObs, AddMonoidAlgebra.smul_single, smul_eq_mul, mul_one]
      rw [hEq, map_smul, u1BulkState_wilson, smul_eq_mul]
    rw [hS]
    obtain ⟨lo₀, L₀, hIn₀⟩ := exists_box_containing_current J.1
    have hLim : Tendsto (fun n => c * (u1CurrentBoxExpect (centeredBoxLo n) (centeredBoxL n) J.1 β : ℂ))
        atTop (nhds (c * (u1BulkWilson β J : ℂ))) :=
      (Complex.continuous_ofReal.continuousAt.tendsto.comp
        (tendsto_u1CurrentBoxExpect_centeredBox J hβ)).const_mul c
    refine hLim.congr' ?_
    filter_upwards [isExhaustionU1_centeredBox lo₀ L₀] with n hLe
    have hIn : CurrentInBoxU1 (centeredBoxLo n) (centeredBoxL n) J.1 := currentInBoxU1_mono hLe hIn₀
    rw [u1BoxState_single, u1CurrentBoxExpect, if_pos hIn, ← boxVillainWilsonExpect_eq_ofReal]

/-- **State Positivity (`u1BulkState_pos`, `∀ β > 0`):**
For every `F : U1LocalObs`, `(u1BulkState β (F^* * F)).re ≥ 0` and `.im = 0`. -/
theorem u1BulkState_pos {β : ℝ} (hβ : 0 < β) (F : U1LocalObs) :
    0 ≤ (u1BulkState β (u1ObsStar F * F)).re ∧ (u1BulkState β (u1ObsStar F * F)).im = 0 := by
  have hIm : (u1BulkState β (u1ObsStar F * F)).im = 0 := by
    have h := u1BulkState_star hβ (u1ObsStar F * F)
    rw [u1ObsStar_mul, u1ObsStar_invol, mul_comm] at h
    have hI := congrArg Complex.im h; simp only [Complex.conj_im] at hI; linarith
  refine ⟨?_, hIm⟩
  have hLim := Complex.continuous_re.continuousAt.tendsto.comp
    (tendsto_u1BoxState_centeredBox hβ (u1ObsStar F * F))
  refine ge_of_tendsto hLim (Eventually.of_forall fun n => ?_)
  dsimp only [Function.comp_apply, u1BoxState]; rw [Complex.div_ofReal_re]
  refine div_nonneg ?_ (boxVillainSubsetZ_pos (centeredBoxL n) Finset.univ hβ).le
  have hIntC : Integrable (fun A : BoxConfig4D (centeredBoxL n) =>
      evalU1ObsBox (centeredBoxLo n) (centeredBoxL n) (u1ObsStar F * F) A *
        (boxVillainWeight (centeredBoxL n) β A : ℂ)) (μBox4D (centeredBoxL n)) :=
    ((continuous_evalU1ObsBox _ _ _).mul (Complex.continuous_ofReal.comp
      (continuous_boxVillainSubsetWeight _ Finset.univ hβ))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  change 0 ≤ Complex.reCLM (∫ A : BoxConfig4D (centeredBoxL n),
      evalU1ObsBox (centeredBoxLo n) (centeredBoxL n) (u1ObsStar F * F) A *
        (boxVillainWeight (centeredBoxL n) β A : ℂ) ∂(μBox4D (centeredBoxL n)))
  rw [← Complex.reCLM.integral_comp_comm hIntC]
  refine integral_nonneg fun A => ?_
  change 0 ≤ (evalU1ObsBox (centeredBoxLo n) (centeredBoxL n) (u1ObsStar F * F) A *
    (boxVillainWeight (centeredBoxL n) β A : ℂ)).re
  rw [evalU1ObsBox_mul, evalU1ObsBox_star, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  have hNormSq : (starRingEnd ℂ (evalU1ObsBox (centeredBoxLo n) (centeredBoxL n) F A) *
      evalU1ObsBox (centeredBoxLo n) (centeredBoxL n) F A).re =
      (evalU1ObsBox (centeredBoxLo n) (centeredBoxL n) F A).re ^ 2 +
      (evalU1ObsBox (centeredBoxLo n) (centeredBoxL n) F A).im ^ 2 := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]; ring
  rw [hNormSq]
  exact mul_nonneg (add_nonneg (sq_nonneg _) (sq_nonneg _)) (boxVillainWeight_pos _ hβ A).le

/-! ### 2. Exact Agreement with `u1VillainBulkWilson` on `(0, 3)`-Plane Rectangles -/

lemma rectCurrentZ4_apply (v₀ : SiteZ4) (q : ℤ) (R T : ℕ) (hR : 1 ≤ R) (hT : 1 ≤ T) (e : LinkZ4) :
    (rectCurrentZ4 v₀ q R T).1 e =
      q * if e.1 = 0 then
        (if v₀ 0 ≤ e.2 0 ∧ e.2 0 < v₀ 0 + (R : ℤ) ∧ e.2 1 = v₀ 1 ∧ e.2 2 = v₀ 2 ∧ e.2 3 = v₀ 3 then 1
         else if v₀ 0 ≤ e.2 0 ∧ e.2 0 < v₀ 0 + (R : ℤ) ∧ e.2 1 = v₀ 1 ∧ e.2 2 = v₀ 2 ∧ e.2 3 = v₀ 3 + (T : ℤ) then -1
         else 0)
      else if e.1 = 3 then
        (if e.2 0 = v₀ 0 + (R : ℤ) ∧ e.2 1 = v₀ 1 ∧ e.2 2 = v₀ 2 ∧ v₀ 3 ≤ e.2 3 ∧ e.2 3 < v₀ 3 + (T : ℤ) then 1
         else if e.2 0 = v₀ 0 ∧ e.2 1 = v₀ 1 ∧ e.2 2 = v₀ 2 ∧ v₀ 3 ≤ e.2 3 ∧ e.2 3 < v₀ 3 + (T : ℤ) then -1
         else 0)
      else 0 := by
  unfold rectCurrentZ4
  simp only [AddSubgroup.coe_zsmul, AddSubgroup.val_finsetSum,
    Finsupp.coe_smul, Finsupp.coe_finsetSum, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  change (∑ ab : Fin R × Fin T, plaqCurrentRaw (⟨(0, 3), by decide⟩, fun ρ =>
      if ρ = 0 then v₀ 0 + (ab.1.1 : ℤ) else if ρ = 3 then v₀ 3 + (ab.2.1 : ℤ) else v₀ ρ) e) = _
  rw [Fintype.sum_prod_type]
  have hP : ∀ (a : Fin R) (b : Fin T),
      plaqCurrentRaw (⟨(0, 3), by decide⟩, fun ρ =>
        if ρ = 0 then v₀ 0 + (a.1 : ℤ) else if ρ = 3 then v₀ 3 + (b.1 : ℤ) else v₀ ρ) e =
      (if e.1 = 0 ∧ e.2 0 = v₀ 0 + (a.1 : ℤ) ∧ e.2 1 = v₀ 1 ∧ e.2 2 = v₀ 2 ∧ e.2 3 = v₀ 3 + (b.1 : ℤ) then 1 else 0) +
      (if e.1 = 3 ∧ e.2 0 = v₀ 0 + (a.1 : ℤ) + 1 ∧ e.2 1 = v₀ 1 ∧ e.2 2 = v₀ 2 ∧ e.2 3 = v₀ 3 + (b.1 : ℤ) then 1 else 0) -
      (if e.1 = 0 ∧ e.2 0 = v₀ 0 + (a.1 : ℤ) ∧ e.2 1 = v₀ 1 ∧ e.2 2 = v₀ 2 ∧ e.2 3 = v₀ 3 + (b.1 : ℤ) + 1 then 1 else 0) -
      (if e.1 = 3 ∧ e.2 0 = v₀ 0 + (a.1 : ℤ) ∧ e.2 1 = v₀ 1 ∧ e.2 2 = v₀ 2 ∧ e.2 3 = v₀ 3 + (b.1 : ℤ) then 1 else 0) := by
    intro a b; rcases e with ⟨μ, x⟩
    unfold plaqCurrentRaw
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply]
    have hEqV : ∀ (c0 c3 : ℤ),
        (fun ρ : Fin 4 => if ρ = 0 then c0 else if ρ = 3 then c3 else v₀ ρ) = x ↔
        x 0 = c0 ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ x 3 = c3 := fun c0 c3 => by
      constructor
      · intro h; refine ⟨(congrFun h 0).symm, (congrFun h 1).symm, (congrFun h 2).symm, (congrFun h 3).symm⟩
      · rintro ⟨h0, h1, h2, h3⟩; funext ρ; fin_cases ρ <;> simp [h0, h1, h2, h3]
    have hS0 : stepZ4 (fun ρ : Fin 4 => if ρ = 0 then v₀ 0 + (a.1 : ℤ) else if ρ = 3 then v₀ 3 + (b.1 : ℤ) else v₀ ρ) 0 =
        fun ρ => if ρ = 0 then v₀ 0 + (a.1 : ℤ) + 1 else if ρ = 3 then v₀ 3 + (b.1 : ℤ) else v₀ ρ := by
      funext ρ; fin_cases ρ <;> simp [stepZ4]
    have hS3 : stepZ4 (fun ρ : Fin 4 => if ρ = 0 then v₀ 0 + (a.1 : ℤ) else if ρ = 3 then v₀ 3 + (b.1 : ℤ) else v₀ ρ) 3 =
        fun ρ => if ρ = 0 then v₀ 0 + (a.1 : ℤ) else if ρ = 3 then v₀ 3 + (b.1 : ℤ) + 1 else v₀ ρ := by
      funext ρ; fin_cases ρ <;> simp [stepZ4]
    rw [hS0, hS3]
    simp only [Prod.mk.injEq, eq_comm (a := (0 : Fin 4)), eq_comm (a := (3 : Fin 4)), hEqV]
  simp_rw [hP]
  rcases e with ⟨μ, x⟩
  by_cases h0 : μ = 0
  · subst h0; simp only [↓reduceIte, show (0 : Fin 4) ≠ 3 by decide, false_and, add_zero, sub_zero]
    have hTel : ∀ (m : ℕ) (a : Fin R),
        (∑ k ∈ Finset.range m, ((if x 0 = v₀ 0 + (a.1 : ℤ) ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 + (k : ℤ) then (1 : ℤ) else 0) -
          (if x 0 = v₀ 0 + (a.1 : ℤ) ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 + (k : ℤ) + 1 then 1 else 0))) =
        (if x 0 = v₀ 0 + (a.1 : ℤ) ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 then 1 else 0) -
        (if x 0 = v₀ 0 + (a.1 : ℤ) ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 + (m : ℤ) then 1 else 0) := fun m a => by
      induction m with
      | zero => simp
      | succ k ih =>
        have hAdd : v₀ 3 + ((k + 1 : ℕ) : ℤ) = v₀ 3 + (k : ℤ) + 1 := by push_cast; ring
        rw [Finset.sum_range_succ, ih, hAdd]; ring
    have hTel' : ∀ a : Fin R,
        (∑ b : Fin T, ((if x 0 = v₀ 0 + (a.1 : ℤ) ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 + (b.1 : ℤ) then (1 : ℤ) else 0) -
          (if x 0 = v₀ 0 + (a.1 : ℤ) ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 + (b.1 : ℤ) + 1 then 1 else 0))) =
        (if x 0 = v₀ 0 + (a.1 : ℤ) ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 then 1 else 0) -
        (if x 0 = v₀ 0 + (a.1 : ℤ) ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 + (T : ℤ) then 1 else 0) := fun a => by
      rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
        (if x 0 = v₀ 0 + (a.1 : ℤ) ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 + (k : ℤ) then (1 : ℤ) else 0) -
        (if x 0 = v₀ 0 + (a.1 : ℤ) ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 + (k : ℤ) + 1 then 1 else 0)) T]
      exact hTel T a
    simp_rw [true_and, hTel']
    have hSumA : ∀ (tTarget : ℤ),
        (∑ a : Fin R, if x 0 = v₀ 0 + (a.1 : ℤ) ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ x 3 = tTarget then (1 : ℤ) else 0) =
        if v₀ 0 ≤ x 0 ∧ x 0 < v₀ 0 + (R : ℤ) ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ x 3 = tTarget then 1 else 0 := fun tTarget => by
      by_cases hC : v₀ 0 ≤ x 0 ∧ x 0 < v₀ 0 + (R : ℤ) ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ x 3 = tTarget
      · rw [if_pos hC]
        let a₀ : Fin R := ⟨(x 0 - v₀ 0).toNat, by omega⟩
        rw [Finset.sum_eq_single a₀]
        · rw [if_pos]; refine ⟨?_, hC.2.2.1, hC.2.2.2.1, hC.2.2.2.2⟩; dsimp [a₀]; omega
        · intro a _ hne; rw [if_neg]; intro hA; apply hne; apply Fin.ext; dsimp [a₀]; omega
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hC]; refine Finset.sum_eq_zero fun a _ => if_neg ?_; intro hA; apply hC
        have := a.isLt; exact ⟨by omega, by omega, hA.2.1, hA.2.2.1, hA.2.2.2⟩
    rw [Finset.sum_sub_distrib, hSumA (v₀ 3), hSumA (v₀ 3 + (T : ℤ))]
    split_ifs <;> first | rfl | omega
  · by_cases h3 : μ = 3
    · subst h3; simp only [h0, ↓reduceIte, false_and, zero_add, sub_zero]
      rw [Finset.sum_comm]
      have hTel : ∀ (m : ℕ) (b : Fin T),
          (∑ k ∈ Finset.range m, ((if x 0 = v₀ 0 + (k : ℤ) + 1 ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 + (b.1 : ℤ) then (1 : ℤ) else 0) -
            (if x 0 = v₀ 0 + (k : ℤ) ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 + (b.1 : ℤ) then 1 else 0))) =
          (if x 0 = v₀ 0 + (m : ℤ) ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 + (b.1 : ℤ) then 1 else 0) -
          (if x 0 = v₀ 0 ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 + (b.1 : ℤ) then 1 else 0) := fun m b => by
        induction m with
        | zero => simp
        | succ k ih =>
          have hAdd : v₀ 0 + ((k + 1 : ℕ) : ℤ) = v₀ 0 + (k : ℤ) + 1 := by push_cast; ring
          rw [Finset.sum_range_succ, ih, hAdd]; ring
      have hTel' : ∀ b : Fin T,
          (∑ a : Fin R, ((if x 0 = v₀ 0 + (a.1 : ℤ) + 1 ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 + (b.1 : ℤ) then (1 : ℤ) else 0) -
            (if x 0 = v₀ 0 + (a.1 : ℤ) ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 + (b.1 : ℤ) then 1 else 0))) =
          (if x 0 = v₀ 0 + (R : ℤ) ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 + (b.1 : ℤ) then 1 else 0) -
          (if x 0 = v₀ 0 ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 + (b.1 : ℤ) then 1 else 0) := fun b => by
        rw [Fin.sum_univ_eq_sum_range (fun k : ℕ =>
          (if x 0 = v₀ 0 + (k : ℤ) + 1 ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 + (b.1 : ℤ) then (1 : ℤ) else 0) -
          (if x 0 = v₀ 0 + (k : ℤ) ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 + (b.1 : ℤ) then 1 else 0)) R]
        exact hTel R b
      simp_rw [true_and, hTel']
      have hSumB : ∀ (xTarget : ℤ),
          (∑ b : Fin T, if x 0 = xTarget ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 + (b.1 : ℤ) then (1 : ℤ) else 0) =
          if x 0 = xTarget ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ v₀ 3 ≤ x 3 ∧ x 3 < v₀ 3 + (T : ℤ) then 1 else 0 := fun xTarget => by
        by_cases hC : x 0 = xTarget ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ v₀ 3 ≤ x 3 ∧ x 3 < v₀ 3 + (T : ℤ)
        · rw [if_pos hC]
          let b₀ : Fin T := ⟨(x 3 - v₀ 3).toNat, by omega⟩
          rw [Finset.sum_eq_single b₀]
          · rw [if_pos]; refine ⟨hC.1, hC.2.1, hC.2.2.1, ?_⟩; dsimp [b₀]; omega
          · intro b _ hne; rw [if_neg]; intro hB; apply hne; apply Fin.ext; dsimp [b₀]; omega
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hC]; refine Finset.sum_eq_zero fun b _ => if_neg ?_; intro hB; apply hC
          have := b.isLt; exact ⟨hB.1, hB.2.1, hB.2.2.1, by omega, by omega⟩
      rw [Finset.sum_sub_distrib, hSumB (v₀ 0 + (R : ℤ)), hSumB (v₀ 0)]
      split_ifs <;> first | rfl | omega
    · simp [h0, h3]

/-- **Exact Agreement with `u1VillainBulkWilson` (`∀ β > 0`):**
On every `(0, 3)`-plane rectangular Wilson loop `(v₀, q, R, T)` (`1 ≤ R, T`), `u1BulkWilson β`
agrees identically with `U1Deconfinement.u1VillainBulkWilson β`. -/
theorem u1BulkWilson_rect_eq_u1VillainBulkWilson (v₀ : SiteZ4) (q : ℤ) (R T : ℕ)
    (hR : 1 ≤ R) (hT : 1 ≤ T) {β : ℝ} (hβ : 0 < β) :
    u1BulkWilson β (rectCurrentZ4 v₀ q R T) = u1VillainBulkWilson β v₀ q R T := by
  have h1 := tendsto_u1CurrentBoxExpect_centeredBox (rectCurrentZ4 v₀ q R T) hβ
  have h2 := tendsto_u1VillainRectBulk_centeredBox v₀ q R T hR hT hβ
  refine tendsto_nhds_unique (h1.congr' ?_) h2
  filter_upwards [isExhaustionU1_centeredBox v₀ (minBoxL R T)] with n hBox
  have hRectIn : RectInBoxU1 (centeredBoxLo n) (centeredBoxL n) v₀ R T := ⟨hR, hT, hBox⟩
  have hCurrIn : CurrentInBoxU1 (centeredBoxLo n) (centeredBoxL n) (rectCurrentZ4 v₀ q R T).1 := by
    intro e he
    have hne : (rectCurrentZ4 v₀ q R T).1 e ≠ 0 := Finsupp.mem_support_iff.mp he
    rw [rectCurrentZ4_apply v₀ q R T hR hT] at hne
    have h0 := hBox 0; have h1' := hBox 1; have h2' := hBox 2; have h3 := hBox 3
    simp [minBoxL] at h0 h1' h2' h3
    by_cases he0 : e.1 = 0
    · rw [if_pos he0] at hne; split_ifs at hne with c1 c2
      · intro ρ; fin_cases ρ <;> simp [he0] <;> omega
      · intro ρ; fin_cases ρ <;> simp [he0] <;> omega
      · simp at hne
    · rw [if_neg he0] at hne; by_cases he3 : e.1 = 3
      · rw [if_pos he3] at hne; split_ifs at hne with c1 c2
        · intro ρ; fin_cases ρ <;> simp [he3] <;> omega
        · intro ρ; fin_cases ρ <;> simp [he3] <;> omega
        · simp at hne
      · rw [if_neg he3] at hne; simp at hne
  unfold u1CurrentBoxExpect u1VillainRectBulkExpect
  rw [if_pos hCurrIn, if_pos hRectIn]
  have hEqLoop : boxWilsonLoop (centeredBoxL n) 1
      (restrictCurrentToBox (centeredBoxLo n) (centeredBoxL n) (rectCurrentZ4 v₀ q R T).1) =
      boxWilsonLoop (centeredBoxL n) q
      (boxInteriorRectLoopCurrent (centeredBoxL n) (fun μ => (v₀ μ - centeredBoxLo n μ).toNat) R T) := by
    funext A; unfold boxWilsonLoop
    refine Finset.prod_congr rfl fun c _ => ?_
    congr 1; rw [one_mul]; unfold restrictCurrentToBox
    rw [rectCurrentZ4_apply v₀ q R T hR hT, boxInteriorRectLoopCurrent_apply _ _ _ _ (rectInBoxU1_to_interiorValid hRectIn)]
    congr 1
    have hDir0 : dir1Equiv.symm c.1.1 = 0 ↔ c.1.1 = dir1 0 :=
      ⟨fun h => by rw [← h]; exact (dir1Equiv.apply_symm_apply c.1.1).symm,
       fun h => by rw [h]; exact dir1Equiv.symm_apply_apply 0⟩
    have hDir3 : dir1Equiv.symm c.1.1 = 3 ↔ c.1.1 = dir1 3 :=
      ⟨fun h => by rw [← h]; exact (dir1Equiv.apply_symm_apply c.1.1).symm,
       fun h => by rw [h]; exact dir1Equiv.symm_apply_apply 3⟩
    have h0 := hBox 0; have h1' := hBox 1; have h2' := hBox 2; have h3 := hBox 3
    simp only [minBoxL, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1' h2' h3
    simp only [embedBoxCell1, hDir0, hDir3]
    by_cases hd0 : c.1.1 = dir1 0
    · simp only [hd0, ↓reduceIte]
      have c1 : (v₀ 0 ≤ centeredBoxLo n 0 + ↑(c.1.2 0).val ∧ centeredBoxLo n 0 + ↑(c.1.2 0).val < v₀ 0 + ↑R ∧
          centeredBoxLo n 1 + ↑(c.1.2 1).val = v₀ 1 ∧ centeredBoxLo n 2 + ↑(c.1.2 2).val = v₀ 2 ∧
          centeredBoxLo n 3 + ↑(c.1.2 3).val = v₀ 3) ↔
          ((v₀ 0 - centeredBoxLo n 0).toNat ≤ (c.1.2 0).val ∧ (c.1.2 0).val < (v₀ 0 - centeredBoxLo n 0).toNat + R ∧
          (c.1.2 1).val = (v₀ 1 - centeredBoxLo n 1).toNat ∧ (c.1.2 2).val = (v₀ 2 - centeredBoxLo n 2).toNat ∧
          (c.1.2 3).val = (v₀ 3 - centeredBoxLo n 3).toNat) := by omega
      have c2 : (v₀ 0 ≤ centeredBoxLo n 0 + ↑(c.1.2 0).val ∧ centeredBoxLo n 0 + ↑(c.1.2 0).val < v₀ 0 + ↑R ∧
          centeredBoxLo n 1 + ↑(c.1.2 1).val = v₀ 1 ∧ centeredBoxLo n 2 + ↑(c.1.2 2).val = v₀ 2 ∧
          centeredBoxLo n 3 + ↑(c.1.2 3).val = v₀ 3 + ↑T) ↔
          ((v₀ 0 - centeredBoxLo n 0).toNat ≤ (c.1.2 0).val ∧ (c.1.2 0).val < (v₀ 0 - centeredBoxLo n 0).toNat + R ∧
          (c.1.2 1).val = (v₀ 1 - centeredBoxLo n 1).toNat ∧ (c.1.2 2).val = (v₀ 2 - centeredBoxLo n 2).toNat ∧
          (c.1.2 3).val = (v₀ 3 - centeredBoxLo n 3).toNat + T) := by omega
      simp only [c1, c2]
    · simp only [hd0, ↓reduceIte]
      by_cases hd3 : c.1.1 = dir1 3
      · simp only [hd3, ↓reduceIte]
        have c1 : (centeredBoxLo n 0 + ↑(c.1.2 0).val = v₀ 0 + ↑R ∧
            centeredBoxLo n 1 + ↑(c.1.2 1).val = v₀ 1 ∧ centeredBoxLo n 2 + ↑(c.1.2 2).val = v₀ 2 ∧
            v₀ 3 ≤ centeredBoxLo n 3 + ↑(c.1.2 3).val ∧ centeredBoxLo n 3 + ↑(c.1.2 3).val < v₀ 3 + ↑T) ↔
            ((c.1.2 0).val = (v₀ 0 - centeredBoxLo n 0).toNat + R ∧
            (c.1.2 1).val = (v₀ 1 - centeredBoxLo n 1).toNat ∧ (c.1.2 2).val = (v₀ 2 - centeredBoxLo n 2).toNat ∧
            (v₀ 3 - centeredBoxLo n 3).toNat ≤ (c.1.2 3).val ∧ (c.1.2 3).val < (v₀ 3 - centeredBoxLo n 3).toNat + T) := by omega
        have c2 : (centeredBoxLo n 0 + ↑(c.1.2 0).val = v₀ 0 ∧
            centeredBoxLo n 1 + ↑(c.1.2 1).val = v₀ 1 ∧ centeredBoxLo n 2 + ↑(c.1.2 2).val = v₀ 2 ∧
            v₀ 3 ≤ centeredBoxLo n 3 + ↑(c.1.2 3).val ∧ centeredBoxLo n 3 + ↑(c.1.2 3).val < v₀ 3 + ↑T) ↔
            ((c.1.2 0).val = (v₀ 0 - centeredBoxLo n 0).toNat ∧
            (c.1.2 1).val = (v₀ 1 - centeredBoxLo n 1).toNat ∧ (c.1.2 2).val = (v₀ 2 - centeredBoxLo n 2).toNat ∧
            (v₀ 3 - centeredBoxLo n 3).toNat ≤ (c.1.2 3).val ∧ (c.1.2 3).val < (v₀ 3 - centeredBoxLo n 3).toNat + T) := by omega
        simp only [c1, c2]
      · simp [hd3]
  unfold boxVillainWilsonExpect; rw [hEqLoop]

end
end SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
