/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1NoMassGap.VillainFieldFourier
import SymmetryPhysics.LatticeGauge.U1Deconfinement.VillainSemigroup
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Finite-Box Villain Schwinger–Dyson Identity, Exact Ward Identity & `β ⟨Var⟩ ≤ 1/4` Bound

Establishes the exact finite-box Schwinger–Dyson second-derivative identity for the 4D compact
`U(1)` Villain partition function with an arbitrary real 2-form source `f : BCochain ℝ L 2`,
together with the explicit large-`β` single-plaquette conditional variance bound:

1. **Source-Perturbed Partition Function & Observables:**
   `boxVillainSourceZ L β f ε`, `boxFieldQuadExpect L β f`, and `boxCondVarExpect L β p`.
2. **Exact Schwinger–Dyson Second-Derivative Identity (`hasDerivAt_boxVillainSourceZ_deriv_zero`):**
   Valid at EVERY `β > 0`, EVERY finite box `Λ_L`, and EVERY real 2-form `f`:
   `Z''(0) / Z(0) = β² * boxFieldQuadExpect L β f - β * ‖f‖₂² + β² * ∑_p f_p² * boxCondVarExpect L β p`.
3. **Exact Ward Identity for Exact 2-Forms (`boxFieldQuadExpect_bd1_eq`):**
   Since `boxVillainSourceZ L β (bd ℝ L 1 a) ε = boxVillainZ L β` identically by Haar translation
   invariance, `boxFieldQuadExpect L β (d₁ a) = (1 / β) * ‖d₁ a‖₂² - ∑_p (d₁ a)_p² * ⟨Var_p⟩`.
4. **Explicit Conditional-Variance Suppression (`boxCondVarExpect_le`,
   `beta_mul_condVarExpectBound_le_quarter`):**
   Using Ginibre `G₁` (`Z_{Λ \ {p}} ≤ √(2π β) Z_Λ`) and `villainCondVar_mul_weight_le`,
   `boxCondVarExpect L β p ≤ condVarExpectBound β := 80 π² √(2π β) exp(-(π² / 4) β)`
   for every `β ≥ 1`, with `β * condVarExpectBound β ≤ 1 / 4` (hence `⟨Var_p⟩ ≤ 1 / (4β)`) for
   every `β ≥ 170`.
-/

open scoped Real BigOperators Topology
open MeasureTheory

namespace SymmetryPhysics.LatticeGauge.U1NoMassGap

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4Villain
open SymmetryPhysics.LatticeGauge.U1Coulomb SymmetryPhysics.LatticeGauge.U1Deconfinement

noncomputable section

/-! ### 1. Source-Perturbed Partition Function & Schwinger–Dyson Derivatives -/

section SchwingerDyson

/-- Shifted Villain plaquette Boltzmann weight at real source amplitude `ε` along 2-form `f`. -/
def boxVillainSourceWeight (L : Fin 4 → ℕ) (β : ℝ) (f : BCochain ℝ L 2) (ε : ℝ)
    (A : BoxConfig4D L) : ℝ :=
  ∏ p : BoxCell L 2, villainWeightU1 β (boxPlaqAngle L A p + ((ε * f p : ℝ) : U1))

/-- Source-perturbed Villain partition function `Z_Λ(ε f)`. -/
def boxVillainSourceZ (L : Fin 4 → ℕ) (β : ℝ) (f : BCochain ℝ L 2) (ε : ℝ) : ℝ :=
  ∫ A : BoxConfig4D L, boxVillainSourceWeight L β f ε A ∂(μBox4D L)

/-- Finite-box field-strength quadratic expectation `⟨(∑_p f_p E_p)²⟩_{Λ_L, β}`. -/
def boxFieldQuadExpect (L : Fin 4 → ℕ) (β : ℝ) (f : BCochain ℝ L 2) : ℝ :=
  (∫ A : BoxConfig4D L,
      (∑ p : BoxCell L 2, f p * boxFieldStrength L β p A) ^ 2 * boxVillainWeight L β A ∂(μBox4D L)) /
    boxVillainZ L β

/-- Finite-box single-plaquette conditional variance expectation `⟨Var_{n_p | (dA)_p}(2π n_p)⟩`. -/
def boxCondVarExpect (L : Fin 4 → ℕ) (β : ℝ) (p : BoxCell L 2) : ℝ :=
  (∫ A : BoxConfig4D L,
      villainCondVarU1 β (boxPlaqAngle L A p) * boxVillainWeight L β A ∂(μBox4D L)) /
    boxVillainZ L β

lemma boxVillainSourceWeight_zero (L : Fin 4 → ℕ) (β : ℝ) (f : BCochain ℝ L 2) (A : BoxConfig4D L) :
    boxVillainSourceWeight L β f 0 A = boxVillainWeight L β A :=
  Finset.prod_congr rfl fun _ _ => by simp
lemma boxVillainSourceZ_zero (L : Fin 4 → ℕ) (β : ℝ) (f : BCochain ℝ L 2) :
    boxVillainSourceZ L β f 0 = boxVillainZ L β :=
  integral_congr_ae (Filter.Eventually.of_forall fun A => boxVillainSourceWeight_zero L β f A)
lemma boxCondVarExpect_nonneg (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) (p : BoxCell L 2) :
    0 ≤ boxCondVarExpect L β p := by
  refine div_nonneg (integral_nonneg fun A => mul_nonneg ?_ (boxVillainWeight_pos L hβ A).le) (boxVillainZ_pos L hβ).le
  induction boxPlaqAngle L A p using QuotientAddGroup.induction_on with | H θ =>
  rw [villainCondVarU1_coe]; exact villainCondVar_nonneg hβ θ
lemma boxFieldQuadExpect_nonneg (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) (f : BCochain ℝ L 2) :
    0 ≤ boxFieldQuadExpect L β f :=
  div_nonneg (integral_nonneg fun A => mul_nonneg (sq_nonneg _) (boxVillainWeight_pos L hβ A).le) (boxVillainZ_pos L hβ).le

private lemma hasDerivAt_villainWeightU1_shift {β : ℝ} (hβ : 0 < β) (u : U1) (c ε : ℝ) :
    HasDerivAt (fun s : ℝ => villainWeightU1 β (u + ((s * c : ℝ) : U1)))
      (-β * c * villainFieldStrengthU1 β (u + ((ε * c : ℝ) : U1)) *
        villainWeightU1 β (u + ((ε * c : ℝ) : U1))) ε := by
  induction u using QuotientAddGroup.induction_on with | H θ =>
  have hEq : (fun s : ℝ => villainWeightU1 β ((θ : U1) + ((s * c : ℝ) : U1))) =
      fun s => villainWeight β (θ + s * c) := funext fun s => by
    rw [← QuotientAddGroup.mk_add, villainWeightU1_coe]
  rw [hEq, ← QuotientAddGroup.mk_add, villainFieldStrengthU1_coe, villainWeightU1_coe]
  have hLin : HasDerivAt (fun s : ℝ => θ + s * c) c ε := by
    simpa using ((hasDerivAt_id ε).mul_const c).const_add θ
  have hD := (hasDerivAt_villainWeight hβ (θ + ε * c)).comp ε hLin
  refine hD.congr_deriv ?_
  unfold villainFieldStrength
  have hv := (villainWeight_pos hβ (θ + ε * c)).ne'
  field_simp [hβ.ne', hv]

private lemma hasDerivAt_villainFieldStrengthU1_shift {β : ℝ} (hβ : 0 < β) (u : U1) (c ε : ℝ) :
    HasDerivAt (fun s : ℝ => villainFieldStrengthU1 β (u + ((s * c : ℝ) : U1)))
      (c * (1 - β * villainCondVarU1 β (u + ((ε * c : ℝ) : U1)))) ε := by
  induction u using QuotientAddGroup.induction_on with | H θ =>
  have hEq : (fun s : ℝ => villainFieldStrengthU1 β ((θ : U1) + ((s * c : ℝ) : U1))) =
      fun s => villainFieldStrength β (θ + s * c) := funext fun s => by
    rw [← QuotientAddGroup.mk_add, villainFieldStrengthU1_coe]
  rw [hEq, ← QuotientAddGroup.mk_add, villainCondVarU1_coe]
  have hLin : HasDerivAt (fun s : ℝ => θ + s * c) c ε := by
    simpa using ((hasDerivAt_id ε).mul_const c).const_add θ
  exact (HasDerivAt.comp (h := fun s => θ + s * c) ε (hasDerivAt_villainFieldStrength hβ (θ + ε * c)) hLin).congr_deriv (by ring)

@[fun_prop] lemma continuous_villainCondVarU1 {β : ℝ} (hβ : 0 < β) :
    Continuous (villainCondVarU1 β) := by
  have hQ : Topology.IsQuotientMap (QuotientAddGroup.mk : ℝ → U1) :=
    QuotientAddGroup.isQuotientMap_mk _
  rw [hQ.continuous_iff]
  have hEq : (villainCondVarU1 β ∘ (QuotientAddGroup.mk : ℝ → U1)) = villainCondVar β :=
    funext fun θ => villainCondVarU1_coe β θ
  rw [hEq]
  have hForm : villainCondVar β = fun θ =>
      (1 / β) * (1 - (-(1 / β) * ((villainWeightDeriv2 β θ * villainWeight β θ -
        villainWeightDeriv β θ ^ 2) / villainWeight β θ ^ 2))) := funext fun θ => by
    have hvPos := (villainWeight_pos hβ θ).ne'
    have h1 := hasDerivAt_villainFieldStrength hβ θ
    have h2 := ((hasDerivAt_villainWeightDeriv hβ θ).div (hasDerivAt_villainWeight hβ θ) hvPos).const_mul (-(1 / β))
    have hEqD := h1.unique h2
    have hSub : 1 - β * villainCondVar β θ = -(1 / β) *
        ((villainWeightDeriv2 β θ * villainWeight β θ - villainWeightDeriv β θ ^ 2) / villainWeight β θ ^ 2) := by
      rw [hEqD]; ring
    rw [← hSub]; field_simp [hβ.ne']; ring
  rw [hForm]
  have hvC : Continuous (villainWeight β) :=
    continuous_iff_continuousAt.mpr fun θ => (hasDerivAt_villainWeight hβ θ).continuousAt
  have hv1C : Continuous (villainWeightDeriv β) :=
    continuous_iff_continuousAt.mpr fun θ => (hasDerivAt_villainWeightDeriv hβ θ).continuousAt
  have hv2C : Continuous (villainWeightDeriv2 β) :=
    continuous_iff_continuousAt.mpr fun θ => (hasDerivAt_villainWeightDeriv2 hβ θ).continuousAt
  refine continuous_const.mul (continuous_const.sub (continuous_const.mul (Continuous.div ?_ (hvC.pow 2) fun θ =>
    pow_ne_zero 2 (villainWeight_pos hβ θ).ne')))
  exact (hv2C.mul hvC).sub (hv1C.pow 2)

/-- First derivative integrand `W'(ε, A) = (-β ∑_p f_p E_p(ε)) * W(ε, A)`. -/
def boxVillainSourceWeightDeriv (L : Fin 4 → ℕ) (β : ℝ) (f : BCochain ℝ L 2) (ε : ℝ)
    (A : BoxConfig4D L) : ℝ :=
  (-β * ∑ p : BoxCell L 2, f p * villainFieldStrengthU1 β (boxPlaqAngle L A p + ((ε * f p : ℝ) : U1))) *
    boxVillainSourceWeight L β f ε A

/-- Second derivative integrand `W''(ε, A)`. -/
def boxVillainSourceWeightDeriv2 (L : Fin 4 → ℕ) (β : ℝ) (f : BCochain ℝ L 2) (ε : ℝ)
    (A : BoxConfig4D L) : ℝ :=
  ((-β * ∑ p : BoxCell L 2, f p * villainFieldStrengthU1 β (boxPlaqAngle L A p + ((ε * f p : ℝ) : U1))) ^ 2 -
    β * ∑ p : BoxCell L 2, (f p) ^ 2 * (1 - β * villainCondVarU1 β (boxPlaqAngle L A p + ((ε * f p : ℝ) : U1)))) *
    boxVillainSourceWeight L β f ε A

private lemma hasDerivAt_boxVillainSourceWeight (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β)
    (f : BCochain ℝ L 2) (A : BoxConfig4D L) (ε : ℝ) :
    HasDerivAt (fun s => boxVillainSourceWeight L β f s A)
      (boxVillainSourceWeightDeriv L β f ε A) ε := by
  have hP := HasDerivAt.fun_finsetProd (u := (Finset.univ : Finset (BoxCell L 2)))
    (f := fun p s => villainWeightU1 β (boxPlaqAngle L A p + ((s * f p : ℝ) : U1)))
    (f' := fun p => -β * f p * villainFieldStrengthU1 β (boxPlaqAngle L A p + ((ε * f p : ℝ) : U1)) *
      villainWeightU1 β (boxPlaqAngle L A p + ((ε * f p : ℝ) : U1)))
    fun p _ => hasDerivAt_villainWeightU1_shift hβ (boxPlaqAngle L A p) (f p) ε
  refine hP.congr_deriv ?_
  unfold boxVillainSourceWeightDeriv boxVillainSourceWeight
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ => ?_
  have hProd : villainWeightU1 β (boxPlaqAngle L A p + ((ε * f p : ℝ) : U1)) *
      ∏ q ∈ Finset.univ.erase p, villainWeightU1 β (boxPlaqAngle L A q + ((ε * f q : ℝ) : U1)) =
      ∏ q : BoxCell L 2, villainWeightU1 β (boxPlaqAngle L A q + ((ε * f q : ℝ) : U1)) :=
    Finset.mul_prod_erase Finset.univ (fun q => villainWeightU1 β (boxPlaqAngle L A q + ((ε * f q : ℝ) : U1))) (Finset.mem_univ p)
  rw [← hProd]; ring

private lemma hasDerivAt_boxVillainSourceWeightDeriv (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β)
    (f : BCochain ℝ L 2) (A : BoxConfig4D L) (ε : ℝ) :
    HasDerivAt (fun s => boxVillainSourceWeightDeriv L β f s A)
      (boxVillainSourceWeightDeriv2 L β f ε A) ε := by
  have hSum : HasDerivAt (fun s => -β * ∑ p : BoxCell L 2,
        f p * villainFieldStrengthU1 β (boxPlaqAngle L A p + ((s * f p : ℝ) : U1)))
      (-β * ∑ p : BoxCell L 2,
        f p * (f p * (1 - β * villainCondVarU1 β (boxPlaqAngle L A p + ((ε * f p : ℝ) : U1))))) ε :=
    (HasDerivAt.fun_sum fun p _ =>
      (hasDerivAt_villainFieldStrengthU1_shift hβ (boxPlaqAngle L A p) (f p) ε).const_mul (f p)).const_mul (-β)
  have hMul := hSum.mul (hasDerivAt_boxVillainSourceWeight L hβ f A ε)
  refine hMul.congr_deriv ?_
  unfold boxVillainSourceWeightDeriv boxVillainSourceWeightDeriv2
  have hSq : ∑ p : BoxCell L 2, f p * (f p * (1 - β * villainCondVarU1 β (boxPlaqAngle L A p + ((ε * f p : ℝ) : U1)))) =
      ∑ p : BoxCell L 2, (f p) ^ 2 * (1 - β * villainCondVarU1 β (boxPlaqAngle L A p + ((ε * f p : ℝ) : U1))) :=
    Finset.sum_congr rfl fun p _ => by ring
  rw [hSq]; ring

private lemma continuous_boxVillainSourceWeight_uncurry (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β)
    (f : BCochain ℝ L 2) :
    Continuous (fun p : ℝ × BoxConfig4D L => boxVillainSourceWeight L β f p.1 p.2) := by
  unfold boxVillainSourceWeight
  refine continuous_finsetProd _ fun q _ => (continuous_villainWeightU1 hβ).comp ?_
  exact ((continuous_boxPlaqAngle L q).comp continuous_snd).add
    (QuotientAddGroup.continuous_mk.comp (continuous_fst.mul continuous_const))

private lemma continuous_boxVillainSourceWeightDeriv_uncurry (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β)
    (f : BCochain ℝ L 2) :
    Continuous (fun p : ℝ × BoxConfig4D L => boxVillainSourceWeightDeriv L β f p.1 p.2) := by
  unfold boxVillainSourceWeightDeriv
  refine (continuous_const.mul (continuous_finsetSum _ fun q _ => continuous_const.mul
    ((continuous_villainFieldStrengthU1 hβ).comp (((continuous_boxPlaqAngle L q).comp continuous_snd).add
      (QuotientAddGroup.continuous_mk.comp (continuous_fst.mul continuous_const)))))).mul
    (continuous_boxVillainSourceWeight_uncurry L hβ f)

private lemma continuous_boxVillainSourceWeightDeriv2_uncurry (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β)
    (f : BCochain ℝ L 2) :
    Continuous (fun p : ℝ × BoxConfig4D L => boxVillainSourceWeightDeriv2 L β f p.1 p.2) := by
  unfold boxVillainSourceWeightDeriv2
  refine (((continuous_const.mul (continuous_finsetSum _ fun q _ => continuous_const.mul
      ((continuous_villainFieldStrengthU1 hβ).comp (((continuous_boxPlaqAngle L q).comp continuous_snd).add
        (QuotientAddGroup.continuous_mk.comp (continuous_fst.mul continuous_const)))))).pow 2).sub
    (continuous_const.mul (continuous_finsetSum _ fun q _ => continuous_const.mul
      (continuous_const.sub (continuous_const.mul
        ((continuous_villainCondVarU1 hβ).comp (((continuous_boxPlaqAngle L q).comp continuous_snd).add
          (QuotientAddGroup.continuous_mk.comp (continuous_fst.mul continuous_const))))))))).mul
    (continuous_boxVillainSourceWeight_uncurry L hβ f)

/-- First derivative of `boxVillainSourceZ L β f` at every `ε : ℝ`. -/
theorem hasDerivAt_boxVillainSourceZ (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β)
    (f : BCochain ℝ L 2) (ε : ℝ) :
    HasDerivAt (boxVillainSourceZ L β f)
      (∫ A : BoxConfig4D L, boxVillainSourceWeightDeriv L β f ε A ∂(μBox4D L)) ε := by
  have hComp : IsCompact (Set.Icc (ε - 1) (ε + 1) ×ˢ (Set.univ : Set (BoxConfig4D L))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hC⟩ := hComp.exists_bound_of_continuousOn
    (continuous_boxVillainSourceWeightDeriv_uncurry L hβ f).continuousOn
  have hBall : Metric.ball ε 1 ∈ 𝓝 ε := Metric.ball_mem_nhds ε zero_lt_one
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μBox4D L)
    (F := fun s A => boxVillainSourceWeight L β f s A)
    (F' := fun s A => boxVillainSourceWeightDeriv L β f s A)
    (bound := fun _ => C) hBall ?_ ?_ ?_ ?_ (integrable_const C) ?_).2
  · exact Filter.Eventually.of_forall fun s =>
      ((continuous_boxVillainSourceWeight_uncurry L hβ f).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact ((continuous_boxVillainSourceWeight_uncurry L hβ f).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  · exact ((continuous_boxVillainSourceWeightDeriv_uncurry L hβ f).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun A s hs => ?_
    have hs' : s ∈ Set.Icc (ε - 1) (ε + 1) := by
      have h1 : |s - ε| < 1 := by simpa [Real.dist_eq] using hs
      exact ⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩
    exact hC (s, A) ⟨hs', Set.mem_univ A⟩
  · exact Filter.Eventually.of_forall fun A s _ => hasDerivAt_boxVillainSourceWeight L hβ f A s

/-- **Exact Schwinger–Dyson Second-Derivative Identity (Valid at EVERY `β > 0`, EVERY box `Λ_L`,
and EVERY real 2-form `f`):**
`Z''(0) = Z(0) * (β² ⟨(E, f)²⟩ - β ‖f‖₂² + β² ∑_p f_p² ⟨Var_p⟩)`. -/
theorem hasDerivAt_boxVillainSourceZ_deriv_zero (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β)
    (f : BCochain ℝ L 2) :
    HasDerivAt (fun ε => ∫ A : BoxConfig4D L, boxVillainSourceWeightDeriv L β f ε A ∂(μBox4D L))
      (boxVillainZ L β * (β ^ 2 * boxFieldQuadExpect L β f - β * bDot ℝ f f +
        β ^ 2 * ∑ p : BoxCell L 2, (f p) ^ 2 * boxCondVarExpect L β p)) 0 := by
  have hComp : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ (Set.univ : Set (BoxConfig4D L))) :=
    isCompact_Icc.prod isCompact_univ
  obtain ⟨C, hC⟩ := hComp.exists_bound_of_continuousOn
    (continuous_boxVillainSourceWeightDeriv2_uncurry L hβ f).continuousOn
  have hD := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μBox4D L)
    (F := fun s A => boxVillainSourceWeightDeriv L β f s A)
    (F' := fun s A => boxVillainSourceWeightDeriv2 L β f s A)
    (bound := fun _ => C) (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
    (Filter.Eventually.of_forall fun s =>
      ((continuous_boxVillainSourceWeightDeriv_uncurry L hβ f).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (((continuous_boxVillainSourceWeightDeriv_uncurry L hβ f).comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    (((continuous_boxVillainSourceWeightDeriv2_uncurry L hβ f).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun A s hs => by
      have h1 : |s| < 1 := by simpa [Real.dist_eq] using hs
      exact hC (s, A) ⟨⟨by linarith [(abs_lt.mp h1).1], by linarith [(abs_lt.mp h1).2]⟩, Set.mem_univ A⟩)
    (integrable_const C)
    (Filter.Eventually.of_forall fun A s _ => hasDerivAt_boxVillainSourceWeightDeriv L hβ f A s)).2
  refine hD.congr_deriv ?_
  have hZpos : boxVillainZ L β ≠ 0 := (boxVillainZ_pos L hβ).ne'
  have hWcont : Continuous (boxVillainWeight L β) := continuous_boxVillainSubsetWeight L Finset.univ hβ
  have hInt1 : Integrable (fun A : BoxConfig4D L =>
      β ^ 2 * ((∑ p : BoxCell L 2, f p * boxFieldStrength L β p A) ^ 2 * boxVillainWeight L β A)) (μBox4D L) :=
    (continuous_const.mul (((continuous_finsetSum _ fun p _ => continuous_const.mul
      (continuous_boxFieldStrength L hβ p)).pow 2).mul hWcont)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hInt2 : Integrable (fun A : BoxConfig4D L => (β * bDot ℝ f f) * boxVillainWeight L β A) (μBox4D L) :=
    (continuous_const.mul hWcont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hInt3 : ∀ p : BoxCell L 2, Integrable (fun A : BoxConfig4D L =>
      (f p) ^ 2 * (villainCondVarU1 β (boxPlaqAngle L A p) * boxVillainWeight L β A)) (μBox4D L) := fun p =>
    (continuous_const.mul (((continuous_villainCondVarU1 hβ).comp (continuous_boxPlaqAngle L p)).mul
      hWcont)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hPt : (fun A : BoxConfig4D L => boxVillainSourceWeightDeriv2 L β f 0 A) =
      fun A => β ^ 2 * ((∑ p : BoxCell L 2, f p * boxFieldStrength L β p A) ^ 2 * boxVillainWeight L β A) -
        (β * bDot ℝ f f) * boxVillainWeight L β A +
        β ^ 2 * ∑ p : BoxCell L 2, (f p) ^ 2 * (villainCondVarU1 β (boxPlaqAngle L A p) * boxVillainWeight L β A) := by
    funext A
    unfold boxVillainSourceWeightDeriv2 boxFieldStrength
    rw [boxVillainSourceWeight_zero]
    simp only [zero_mul, QuotientAddGroup.mk_zero, add_zero]
    have hSub : (∑ p : BoxCell L 2, (f p) ^ 2 * (1 - β * villainCondVarU1 β (boxPlaqAngle L A p))) =
        bDot ℝ f f - β * ∑ p : BoxCell L 2, (f p) ^ 2 * villainCondVarU1 β (boxPlaqAngle L A p) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, ← mul_assoc, mul_comm _ β, mul_assoc, ← Finset.mul_sum]
      congr 1; unfold bDot; exact Finset.sum_congr rfl fun p _ => sq (f p)
    rw [hSub]
    have hPull : ∑ p : BoxCell L 2, (f p) ^ 2 * (villainCondVarU1 β (boxPlaqAngle L A p) * boxVillainWeight L β A) =
        (∑ p : BoxCell L 2, (f p) ^ 2 * villainCondVarU1 β (boxPlaqAngle L A p)) * boxVillainWeight L β A := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => by ring
    rw [hPull]; ring
  have hInt12 : Integrable (fun A : BoxConfig4D L =>
      β ^ 2 * ((∑ p : BoxCell L 2, f p * boxFieldStrength L β p A) ^ 2 * boxVillainWeight L β A) -
        (β * bDot ℝ f f) * boxVillainWeight L β A) (μBox4D L) := hInt1.sub hInt2
  have hInt3S : Integrable (fun A : BoxConfig4D L =>
      β ^ 2 * ∑ p : BoxCell L 2, (f p) ^ 2 * (villainCondVarU1 β (boxPlaqAngle L A p) * boxVillainWeight L β A)) (μBox4D L) :=
    (integrable_finsetSum _ fun p _ => hInt3 p).const_mul (β ^ 2)
  rw [hPt, integral_add hInt12 hInt3S, integral_sub hInt1 hInt2, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_finsetSum _ fun p _ => hInt3 p]
  have hEach3 : ∀ p : BoxCell L 2,
      (∫ A : BoxConfig4D L, (f p) ^ 2 * (villainCondVarU1 β (boxPlaqAngle L A p) * boxVillainWeight L β A) ∂(μBox4D L)) =
      (f p) ^ 2 * (boxVillainZ L β * boxCondVarExpect L β p) := fun p => by
    rw [integral_const_mul]; unfold boxCondVarExpect; rw [mul_div_cancel₀ _ hZpos]
  simp_rw [hEach3]
  have hQuad : (∫ A : BoxConfig4D L,
      (∑ p : BoxCell L 2, f p * boxFieldStrength L β p A) ^ 2 * boxVillainWeight L β A ∂(μBox4D L)) =
      boxVillainZ L β * boxFieldQuadExpect L β f := by
    unfold boxFieldQuadExpect; rw [mul_div_cancel₀ _ hZpos]
  rw [hQuad, show (∫ A : BoxConfig4D L, boxVillainWeight L β A ∂(μBox4D L)) = boxVillainZ L β from rfl]
  have hPullZ : ∑ p : BoxCell L 2, (f p) ^ 2 * (boxVillainZ L β * boxCondVarExpect L β p) =
      boxVillainZ L β * ∑ p : BoxCell L 2, (f p) ^ 2 * boxCondVarExpect L β p := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun p _ => by ring
  rw [hPullZ]; ring

end SchwingerDyson

/-! ### 2. Exact Ward Identity for Exact 2-Forms `f = d₁ a` -/

section WardIdentity

/-- Haar translation invariance gives `boxVillainSourceZ L β (bd ℝ L 1 a) ε = boxVillainZ L β`
for EVERY `a : BCochain ℝ L 1` and `ε : ℝ`. -/
theorem boxVillainSourceZ_bd1 (L : Fin 4 → ℕ) (β : ℝ) (a : BCochain ℝ L 1) (ε : ℝ) :
    boxVillainSourceZ L β (bd ℝ L 1 a) ε = boxVillainZ L β := by
  let shift : BoxConfig4D L := fun e => ((ε * a e : ℝ) : U1)
  let eqv : BoxConfig4D L ≃ᵐ BoxConfig4D L :=
    { toFun := fun A e => shift e + A e
      invFun := fun A e => -shift e + A e
      left_inv := fun A => funext fun e => by simp
      right_inv := fun A => funext fun e => by simp
      measurable_toFun := measurable_pi_lambda _ fun e =>
        (continuous_const.add continuous_id).measurable.comp (measurable_pi_apply e)
      measurable_invFun := measurable_pi_lambda _ fun e =>
        (continuous_const.add continuous_id).measurable.comp (measurable_pi_apply e) }
  have hMP : MeasurePreserving eqv (μBox4D L) (μBox4D L) :=
    measurePreserving_pi _ _ (f := fun e x => shift e + x) fun e => measurePreserving_add_left_u1 (shift e)
  have hPlaq : ∀ (A : BoxConfig4D L) (p : BoxCell L 2),
      boxPlaqAngle L (eqv A) p = boxPlaqAngle L A p + ((ε * bd ℝ L 1 a p : ℝ) : U1) := fun A p => by
    unfold boxPlaqAngle bd
    simp only [LinearMap.coe_mk, AddHom.coe_mk, eqv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      shift, Finset.mul_sum, QuotientAddGroup.mk_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    split_ifs with h
    · have hSub : ((((ε * a (boxFacePlus p μ h) : ℝ) : U1) + A (boxFacePlus p μ h)) -
          (((ε * a (boxFaceMinus p μ h) : ℝ) : U1) + A (boxFaceMinus p μ h))) =
          (A (boxFacePlus p μ h) - A (boxFaceMinus p μ h)) +
            (((ε * (a (boxFacePlus p μ h) - a (boxFaceMinus p μ h)) : ℝ) : U1)) := by
        have hDiff : (((ε * (a (boxFacePlus p μ h) - a (boxFaceMinus p μ h)) : ℝ) : U1)) =
            ((ε * a (boxFacePlus p μ h) : ℝ) : U1) - ((ε * a (boxFaceMinus p μ h) : ℝ) : U1) := by
          rw [← QuotientAddGroup.mk_sub]; congr 1; ring
        rw [hDiff]; abel
      rw [hSub, smul_add, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]
      congr 2; ring
    · simp
  unfold boxVillainSourceZ boxVillainZ boxVillainSourceWeight boxVillainWeight
  rw [← hMP.integral_comp' (g := fun A => ∏ p : BoxCell L 2, villainWeightU1 β (boxPlaqAngle L A p))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun A => Finset.prod_congr rfl fun p _ => ?_)
  rw [hPlaq A p]

/-- **Exact Finite-Box Ward–Takahashi Identity (Valid at EVERY `β > 0`):**
For every real 1-cochain `a : BCochain ℝ L 1`,
`⟨(E, d₁ a)²⟩_{Λ_L, β} = (1 / β) ‖d₁ a‖₂² - ∑_p (d₁ a)_p² ⟨Var_p⟩_{Λ_L, β}`. -/
theorem boxFieldQuadExpect_bd1_eq (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) (a : BCochain ℝ L 1) :
    boxFieldQuadExpect L β (bd ℝ L 1 a) =
      (1 / β) * bDot ℝ (bd ℝ L 1 a) (bd ℝ L 1 a) -
        ∑ p : BoxCell L 2, (bd ℝ L 1 a p) ^ 2 * boxCondVarExpect L β p := by
  have hConst : (fun ε => ∫ A : BoxConfig4D L, boxVillainSourceWeightDeriv L β (bd ℝ L 1 a) ε A ∂(μBox4D L)) =
      fun _ => 0 := funext fun ε => by
    have h1 := hasDerivAt_boxVillainSourceZ L hβ (bd ℝ L 1 a) ε
    have h2 : HasDerivAt (boxVillainSourceZ L β (bd ℝ L 1 a)) 0 ε := by
      have hEq : boxVillainSourceZ L β (bd ℝ L 1 a) = fun _ => boxVillainZ L β :=
        funext (boxVillainSourceZ_bd1 L β a)
      rw [hEq]; exact hasDerivAt_const ε _
    exact h1.unique h2
  have hD2 := hasDerivAt_boxVillainSourceZ_deriv_zero L hβ (bd ℝ L 1 a)
  rw [hConst] at hD2
  have hZero : boxVillainZ L β * (β ^ 2 * boxFieldQuadExpect L β (bd ℝ L 1 a) -
      β * bDot ℝ (bd ℝ L 1 a) (bd ℝ L 1 a) +
      β ^ 2 * ∑ p : BoxCell L 2, (bd ℝ L 1 a p) ^ 2 * boxCondVarExpect L β p) = 0 :=
    hD2.unique (hasDerivAt_const 0 (0 : ℝ))
  have hInner : β ^ 2 * boxFieldQuadExpect L β (bd ℝ L 1 a) - β * bDot ℝ (bd ℝ L 1 a) (bd ℝ L 1 a) +
      β ^ 2 * ∑ p : BoxCell L 2, (bd ℝ L 1 a p) ^ 2 * boxCondVarExpect L β p = 0 :=
    (mul_eq_zero.mp hZero).resolve_left (boxVillainZ_pos L hβ).ne'
  field_simp [hβ.ne']; nlinarith

end WardIdentity

/-! ### 3. Exponential Conditional-Variance Bound via Ginibre `G₁` (`β ⟨Var_p⟩ ≤ 1/4` for `β ≥ 170`) -/

section CondVarBound

/-- Explicit single-plaquette conditional variance expectation bound
`condVarExpectBound β = 80 π² √(2π β) exp(-(π² / 4) β)`. -/
def condVarExpectBound (β : ℝ) : ℝ :=
  condVarWeightBound β * Real.sqrt (2 * Real.pi * β)

lemma condVarExpectBound_pos {β : ℝ} (hβ : 0 < β) : 0 < condVarExpectBound β := by
  unfold condVarExpectBound; exact mul_pos (condVarWeightBound_pos β) (Real.sqrt_pos.mpr (by positivity))

/-- Dropping one plaquette changes the Villain partition function by at most `√(2π β)` via Ginibre `G₁`. -/
theorem boxVillainZ_erase_le (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) (p : BoxCell L 2) :
    boxVillainSubsetZ L (Finset.univ.erase p) β ≤ Real.sqrt (2 * Real.pi * β) * boxVillainZ L β := by
  let P' := (Finset.univ : Finset (BoxCell L 2)).erase p
  have hWpos : IsPosCos (boxVillainSubsetWeight L P' β) := by
    refine isPosCos_finset_prod P' (fun q A => villainWeightU1 β (boxPlaqAngle L A q)) fun q _ => ?_
    simpa only [boxPlaqAngle_eq_linearU1Hom, linearU1Hom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] using
      isPosCos_villainWeightU1_linear hβ (plaqInc L q)
  have hSumExp := summable_exp_neg_sq_div hβ
  have hFac : ∀ A : BoxConfig4D L,
      boxVillainWeight L β A =
        Real.sqrt (1 / (2 * Real.pi * β)) *
          ∑' m : ℤ, Real.exp (-((m : ℝ) ^ 2 / (2 * β))) *
            u1TorusCos (fun e => m * plaqInc L p e) A * boxVillainSubsetWeight L P' β A := fun A => by
    have hProd : boxVillainWeight L β A =
        villainWeightU1 β (boxPlaqAngle L A p) * boxVillainSubsetWeight L P' β A := by
      unfold boxVillainWeight boxVillainSubsetWeight
      exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)).symm
    have hRe := congrArg Complex.re (villainWeightU1_poisson_expansion hβ (boxPlaqAngle L A p))
    rw [Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hRe
    have hSumC : Summable (fun m : ℤ => (Real.exp (-((m : ℝ) ^ 2 / (2 * β))) : ℂ) * u1Char m (boxPlaqAngle L A p)) :=
      Summable.of_norm (hSumExp.congr fun m => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_u1Char, mul_one])
    rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hSumC] at hRe
    have hTerm : ∀ m : ℤ, Complex.reCLM ((Real.exp (-((m : ℝ) ^ 2 / (2 * β))) : ℂ) * u1Char m (boxPlaqAngle L A p)) =
        Real.exp (-((m : ℝ) ^ 2 / (2 * β))) * u1TorusCos (fun e => m * plaqInc L p e) A := fun m => by
      change ((Real.exp (-((m : ℝ) ^ 2 / (2 * β))) : ℂ) * u1Char m (boxPlaqAngle L A p)).re = _
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      congr 1; unfold u1TorusCos u1TorusChar
      rw [boxPlaqAngle_eq_linearU1Hom]; unfold linearU1Hom
      simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
      have hChar : u1Char m (∑ e : BoxCell L 1, plaqInc L p e • A e) =
          ∏ e : BoxCell L 1, u1Char (m * plaqInc L p e) (A e) := by
        have hAdd : ∀ (s : Finset (BoxCell L 1)), u1Char m (∑ e ∈ s, plaqInc L p e • A e) =
            ∏ e ∈ s, u1Char (m * plaqInc L p e) (A e) := fun s => by
          classical induction s using Finset.induction_on with
          | empty => simp
          | @insert e s he ih => rw [Finset.sum_insert he, Finset.prod_insert he, u1Char_add, u1Char_zsmul, ih]
        exact hAdd Finset.univ
      rw [hChar]
    simp_rw [hTerm] at hRe
    rw [hProd, hRe, mul_assoc, ← tsum_mul_right]
  have hContW' := continuous_boxVillainSubsetWeight L P' hβ
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hContW'.continuousOn
  have hM0 : 0 ≤ M := le_trans (norm_nonneg _) (hM 0 (Set.mem_univ _))
  have hZeq : boxVillainZ L β = Real.sqrt (1 / (2 * Real.pi * β)) *
      ∑' m : ℤ, Real.exp (-((m : ℝ) ^ 2 / (2 * β))) *
        ∫ A : BoxConfig4D L, u1TorusCos (fun e => m * plaqInc L p e) A * boxVillainSubsetWeight L P' β A ∂(μBox4D L) := by
    unfold boxVillainZ; simp_rw [hFac]; rw [integral_const_mul]; congr 1
    have hMeas : ∀ m : ℤ, AEStronglyMeasurable (fun A : BoxConfig4D L =>
        Real.exp (-((m : ℝ) ^ 2 / (2 * β))) * u1TorusCos (fun e => m * plaqInc L p e) A *
          boxVillainSubsetWeight L P' β A) (μBox4D L) := fun m =>
      ((continuous_const.mul (continuous_u1TorusCos _)).mul hContW').aestronglyMeasurable
    have hTop : (∑' m : ℤ, ∫⁻ A : BoxConfig4D L, ‖Real.exp (-((m : ℝ) ^ 2 / (2 * β))) *
        u1TorusCos (fun e => m * plaqInc L p e) A * boxVillainSubsetWeight L P' β A‖ₑ ∂(μBox4D L)) ≠ ⊤ := by
      refine ne_top_of_le_ne_top (by
        rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) (hSumExp.mul_right M)]
        exact ENNReal.ofReal_ne_top) (ENNReal.tsum_le_tsum fun m => by
          calc _ ≤ ∫⁻ _A : BoxConfig4D L, ENNReal.ofReal (Real.exp (-((m : ℝ) ^ 2 / (2 * β))) * M) ∂(μBox4D L) :=
                lintegral_mono fun A => by
                  rw [← ofReal_norm]; refine ENNReal.ofReal_le_ofReal ?_
                  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
                  have hC := abs_u1TorusCos_le_one (fun e => m * plaqInc L p e) A
                  have hW := hM A (Set.mem_univ A); rw [Real.norm_eq_abs] at hW
                  calc Real.exp (-((m : ℝ) ^ 2 / (2 * β))) * |u1TorusCos _ A| * |boxVillainSubsetWeight L P' β A|
                      ≤ Real.exp (-((m : ℝ) ^ 2 / (2 * β))) * 1 * M :=
                        mul_le_mul (mul_le_mul_of_nonneg_left hC (Real.exp_pos _).le) hW (abs_nonneg _) (by positivity)
                    _ = _ := by ring
            _ = ENNReal.ofReal (Real.exp (-((m : ℝ) ^ 2 / (2 * β))) * M) := by rw [lintegral_const, measure_univ, mul_one])
    rw [integral_tsum hMeas hTop]
    exact tsum_congr fun m => by simp_rw [mul_assoc]; rw [integral_const_mul]
  have hTermGe : ∀ m : ℤ, 0 ≤ Real.exp (-((m : ℝ) ^ 2 / (2 * β))) *
      ∫ A : BoxConfig4D L, u1TorusCos (fun e => m * plaqInc L p e) A * boxVillainSubsetWeight L P' β A ∂(μBox4D L) := fun m =>
    mul_nonneg (Real.exp_pos _).le (ginibre_G1_cos hWpos _)
  have hSumInt : Summable (fun m : ℤ => Real.exp (-((m : ℝ) ^ 2 / (2 * β))) *
      ∫ A : BoxConfig4D L, u1TorusCos (fun e => m * plaqInc L p e) A * boxVillainSubsetWeight L P' β A ∂(μBox4D L)) := by
    refine (hSumExp.mul_right M).of_nonneg_of_le hTermGe fun m => ?_
    refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
    calc ∫ A : BoxConfig4D L, u1TorusCos (fun e => m * plaqInc L p e) A * boxVillainSubsetWeight L P' β A ∂(μBox4D L)
        ≤ ∫ _A : BoxConfig4D L, M ∂(μBox4D L) :=
          integral_mono (((continuous_u1TorusCos _).mul hContW').integrable_of_hasCompactSupport
            (HasCompactSupport.of_compactSpace _)) (integrable_const M) fun A => by
              have h1 := (le_abs_self _).trans (abs_u1TorusCos_le_one (fun e => m * plaqInc L p e) A)
              have h2 := hM A (Set.mem_univ A); rw [Real.norm_eq_abs, abs_of_pos (boxVillainSubsetWeight_pos L P' hβ A)] at h2
              nlinarith [boxVillainSubsetWeight_pos L P' hβ A]
      _ = M := by simp
  have hGe0 := hSumInt.le_tsum (0 : ℤ) (fun m _ => hTermGe m)
  simp only [Int.cast_zero, zero_pow (by decide : 2 ≠ 0), zero_div, neg_zero, Real.exp_zero, one_mul,
    zero_mul] at hGe0
  have hCos0 : (fun A : BoxConfig4D L => u1TorusCos (fun _ => (0 : ℤ)) A * boxVillainSubsetWeight L P' β A) =
      boxVillainSubsetWeight L P' β := funext fun A => by rw [show (fun _ : BoxCell L 1 => (0 : ℤ)) = 0 from rfl, u1TorusCos_zero, one_mul]
  rw [hCos0] at hGe0
  have hSqrt : Real.sqrt (2 * Real.pi * β) * Real.sqrt (1 / (2 * Real.pi * β)) = 1 := by
    rw [← Real.sqrt_mul (by positivity), mul_one_div_cancel (by positivity), Real.sqrt_one]
  calc boxVillainSubsetZ L P' β
      ≤ ∑' m : ℤ, Real.exp (-((m : ℝ) ^ 2 / (2 * β))) *
          ∫ A : BoxConfig4D L, u1TorusCos (fun e => m * plaqInc L p e) A * boxVillainSubsetWeight L P' β A ∂(μBox4D L) := hGe0
    _ = Real.sqrt (2 * Real.pi * β) * boxVillainZ L β := by
        rw [hZeq, ← mul_assoc, hSqrt, one_mul]

/-- **Volume-Uniform Exponential Single-Plaquette Conditional-Variance Bound (`β ≥ 1`):**
For EVERY box `Λ_L`, EVERY `β ≥ 1`, and EVERY plaquette `p : BoxCell L 2`,
`boxCondVarExpect L β p ≤ condVarExpectBound β`. -/
theorem boxCondVarExpect_le (L : Fin 4 → ℕ) {β : ℝ} (hβ : 1 ≤ β) (p : BoxCell L 2) :
    boxCondVarExpect L β p ≤ condVarExpectBound β := by
  have hβPos : 0 < β := by linarith
  have hZpos := boxVillainZ_pos L hβPos
  let P' := (Finset.univ : Finset (BoxCell L 2)).erase p
  unfold boxCondVarExpect condVarExpectBound
  rw [div_le_iff₀ hZpos]
  have hPt : ∀ A : BoxConfig4D L,
      villainCondVarU1 β (boxPlaqAngle L A p) * boxVillainWeight L β A ≤
      condVarWeightBound β * boxVillainSubsetWeight L P' β A := fun A => by
    have hProd : boxVillainWeight L β A =
        villainWeightU1 β (boxPlaqAngle L A p) * boxVillainSubsetWeight L P' β A := by
      unfold boxVillainWeight boxVillainSubsetWeight
      exact (Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ p)).symm
    rw [hProd, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (boxVillainSubsetWeight_pos L P' hβPos A).le
    induction boxPlaqAngle L A p using QuotientAddGroup.induction_on with | H θ =>
    rw [villainCondVarU1_coe, villainWeightU1_coe]
    exact villainCondVar_mul_weight_le hβ θ
  have hIntL : Integrable (fun A : BoxConfig4D L =>
      villainCondVarU1 β (boxPlaqAngle L A p) * boxVillainWeight L β A) (μBox4D L) :=
    (((continuous_villainCondVarU1 hβPos).comp (continuous_boxPlaqAngle L p)).mul
      (continuous_boxVillainSubsetWeight L Finset.univ hβPos)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hIntR : Integrable (fun A : BoxConfig4D L =>
      condVarWeightBound β * boxVillainSubsetWeight L P' β A) (μBox4D L) :=
    (continuous_const.mul (continuous_boxVillainSubsetWeight L P' hβPos)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  calc ∫ A : BoxConfig4D L, villainCondVarU1 β (boxPlaqAngle L A p) * boxVillainWeight L β A ∂(μBox4D L)
      ≤ ∫ A : BoxConfig4D L, condVarWeightBound β * boxVillainSubsetWeight L P' β A ∂(μBox4D L) :=
        integral_mono hIntL hIntR hPt
    _ = condVarWeightBound β * boxVillainSubsetZ L P' β := integral_const_mul _ _
    _ ≤ condVarWeightBound β * (Real.sqrt (2 * Real.pi * β) * boxVillainZ L β) :=
        mul_le_mul_of_nonneg_left (boxVillainZ_erase_le L hβPos p) (condVarWeightBound_pos β).le
    _ = condVarWeightBound β * Real.sqrt (2 * Real.pi * β) * boxVillainZ L β := by ring

/-- **Explicit Large-`β` Conditional-Variance Inequality (`β ≥ 170`):**
`β * condVarExpectBound β ≤ 1 / 4`, hence `boxCondVarExpect L β p ≤ 1 / (4 * β) < 1 / (2 * β)`. -/
theorem beta_mul_condVarExpectBound_le_quarter {β : ℝ} (hβ : 170 ≤ β) :
    β * condVarExpectBound β ≤ 1 / 4 := by
  have hβPos : 0 < β := by linarith
  have hPi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hPi4 : Real.pi < 4 := Real.pi_lt_four
  have hSqrt : Real.sqrt (2 * Real.pi * β) ≤ 3 * β := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    nlinarith
  have hExpSplit : Real.exp (-(Real.pi ^ 2 / 4) * β) ≤ Real.exp (-β) * Real.exp (-β) := by
    rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
    have : (2 : ℝ) ≤ Real.pi ^ 2 / 4 := by nlinarith
    nlinarith
  have hβ2Exp : β ^ 2 * Real.exp (-β) ≤ 2 := by
    have h1 := Real.pow_div_factorial_le_exp β hβPos.le 2
    norm_num [Nat.factorial] at h1
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos β)]
    linarith
  have hExp20 : Real.exp (-β) ≤ (1 / 2 : ℝ) ^ 20 := by
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hPow : (2 : ℝ) ^ 20 ≤ Real.exp 20 := by
      calc (2 : ℝ) ^ 20 ≤ (Real.exp 1) ^ 20 := pow_le_pow_left₀ (by norm_num) h2e 20
        _ = Real.exp 20 := by rw [← Real.exp_nat_mul]; norm_num
    calc Real.exp (-β) ≤ Real.exp (-20 : ℝ) := Real.exp_le_exp.mpr (by linarith)
      _ = (Real.exp 20)⁻¹ := Real.exp_neg 20
      _ ≤ ((2 : ℝ) ^ 20)⁻¹ := inv_anti₀ (by positivity) hPow
      _ = (1 / 2 : ℝ) ^ 20 := by norm_num
  unfold condVarExpectBound condVarWeightBound
  have hPiSq : Real.pi ^ 2 ≤ 16 := by nlinarith
  calc β * (80 * Real.pi ^ 2 * Real.exp (-(Real.pi ^ 2 / 4) * β) * Real.sqrt (2 * Real.pi * β))
      ≤ β * (80 * 16 * (Real.exp (-β) * Real.exp (-β)) * (3 * β)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul (mul_le_mul (by linarith) hExpSplit (Real.exp_pos _).le (by positivity))
          hSqrt (Real.sqrt_nonneg _) (by positivity)) hβPos.le
    _ = 3840 * (β ^ 2 * Real.exp (-β)) * Real.exp (-β) := by ring
    _ ≤ 3840 * 2 * (1 / 2 : ℝ) ^ 20 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hβ2Exp (by norm_num)) hExp20 (Real.exp_pos _).le (by norm_num)
    _ ≤ 1 / 4 := by norm_num

end CondVarBound

end
end SymmetryPhysics.LatticeGauge.U1NoMassGap
