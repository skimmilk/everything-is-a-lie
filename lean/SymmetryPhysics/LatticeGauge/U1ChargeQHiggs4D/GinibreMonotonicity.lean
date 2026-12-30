/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D.KappaLimit

/-!
# Ginibre `G₂` Monotonicity, Universal `U(1) ≤ Higgs ≤ ℤ_q` Sandwich & Charge-`q` Perimeter Law

Establishes the correlation-inequality backbone for the unified 4D `U(1)` charge-`q` gauge–Higgs
model (`q ≥ 1`, `β > 0`, `κ ≥ 0`):

1. **Monotonicity in `κ ≥ 0` (`u1ChargeQUnitaryWilsonExpectRe_mono_kappa`):**
   `Re⟨W_{r, J}⟩_{L, q, β, κ₁} ≤ Re⟨W_{r, J}⟩_{L, q, β, κ₂}` for all `0 ≤ κ₁ ≤ κ₂`.
2. **Universal `U(1) ≤ Charge-q Higgs ≤ ℤ_q` Sandwich (`u1ChargeQ_sandwich_u1_zn`):**
   For ALL `L`, `q ≥ 1`, `β > 0`, `κ ≥ 0`, `r : ℤ`, and `J`,
   `(boxVillainWilsonExpect L β r J).re ≤ Re⟨W_{r, J}⟩_{L, q, β, κ} ≤ znFreeWilsonExpectRe L q β (r • J)`.
3. **Plaquette-Subset Monotonicity (`u1ChargeQSubsetExpectRe_mono_subset`) & All-`β`, All-`κ > 0`
   Charge-`q` Perimeter Law (`u1ChargeQUnitaryWilsonExpectRe_charge_q_perimeter_law`):**
   Setting `P₁ = ∅ ⊆ P₂ = Finset.univ` yields
   `(I₁(κ) / Z₁(κ))^|supp J| ≤ Re⟨W_{q, J}⟩_{L, q, β, κ} ≤ 1` for EVERY `q ≥ 1`, `β > 0`, `κ > 0`
   (covering both fundamental `q = 1, r = 1` screening and charge-`q` loop screening for `q ≥ 2`).
4. **Coupling `β`-Monotonicity (`u1ChargeQUnitaryWilsonExpectRe_mono_beta`):**
   Monotone non-decreasing in `β > 0` for all `q ≥ 1`, `κ ≥ 0`.
-/

namespace SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D

open scoped Real ENNReal BigOperators
open MeasureTheory Filter
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.ZN4DLatticeDuality

noncomputable section

/-- Plaquette-subset unitary-gauge weight `∏_{p ∈ P} hatVillainR β (dA_p) * ∏_e exp(κ cos(q A_e))`. -/
def u1ChargeQSubsetWeight (L : Fin 4 → ℕ) (q : ℕ) (β κ : ℝ) (P : Finset (BoxCell L 2))
    (A : BoxConfig4D L) : ℝ :=
  (∏ p ∈ P, hatVillainR β (boxPlaqAngle L A p)) * (∏ e : BoxCell L 1, higgsLinkWeight q κ (A e))

/-- Plaquette-subset real cosine Wilson-loop expectation on `Λ_L`. -/
def u1ChargeQSubsetExpectRe (L : Fin 4 → ℕ) (q : ℕ) (β κ : ℝ) (P : Finset (BoxCell L 2))
    (r : ℤ) (J : BCochain ℤ L 1) : ℝ :=
  (∫ A : BoxConfig4D L, u1TorusCos (fun e => r * J e) A * u1ChargeQSubsetWeight L q β κ P A ∂(μBox4D L)) /
    (∫ A : BoxConfig4D L, u1ChargeQSubsetWeight L q β κ P A ∂(μBox4D L))

lemma u1ChargeQSubsetExpectRe_univ (L : Fin 4 → ℕ) (q : ℕ) (β κ : ℝ) (r : ℤ) (J : BCochain ℤ L 1) :
    u1ChargeQSubsetExpectRe L q β κ Finset.univ r J = u1ChargeQUnitaryWilsonExpectRe L q β κ r J := rfl

lemma u1ChargeQSubsetExpectRe_empty (L : Fin 4 → ℕ) (q : ℕ) (β κ : ℝ) (r : ℤ) (J : BCochain ℤ L 1) :
    u1ChargeQSubsetExpectRe L q β κ ∅ r J = u1ChargeQUnitaryWilsonExpectRe L q 0 κ r J := by
  unfold u1ChargeQSubsetExpectRe u1ChargeQSubsetWeight u1ChargeQUnitaryWilsonExpectRe
    u1ChargeQUnitaryZ u1ChargeQUnitaryWeight
  simp [hatVillainR_zero]

lemma isGinibreWeight_higgsProd (L : Fin 4 → ℕ) (q : ℕ) {κ : ℝ} (hκ : 0 ≤ κ) :
    IsGinibreWeight (fun A : BoxConfig4D L => ∏ e : BoxCell L 1, higgsLinkWeight q κ (A e)) := by
  refine isGinibreWeight_finset_prod Finset.univ _ fun e _ => ?_
  let Le : U1Torus (BoxCell L 1) →+ U1 :=
    { toFun := fun A => q • A e, map_zero' := by simp, map_add' := fun u v => by simp [smul_add] }
  exact isGinibreWeight_exp_cos_comp hκ Le ((continuous_apply e).nsmul q)

lemma isGinibreWeight_u1ChargeQSubsetWeight (L : Fin 4 → ℕ) (q : ℕ) {β κ : ℝ}
    (hβ : 0 < β) (hκ : 0 ≤ κ) (P : Finset (BoxCell L 2)) :
    IsGinibreWeight (u1ChargeQSubsetWeight L q β κ P) := by
  have hP : IsGinibreWeight (fun A : BoxConfig4D L => ∏ p ∈ P, hatVillainR β (boxPlaqAngle L A p)) := by
    refine isGinibreWeight_finset_prod P _ fun p _ => ?_
    have hEq : (fun A : BoxConfig4D L => hatVillainR β (boxPlaqAngle L A p)) =
        fun A => Real.sqrt (2 * Real.pi * β) * villainWeightU1 β (linearU1Hom (plaqInc L p) A) :=
      funext fun A => by rw [hatVillainR_of_pos hβ, boxPlaqAngle_eq_linearU1Hom]
    rw [hEq]
    exact isGinibreWeight_mul (isGinibreWeight_const (Real.sqrt_nonneg _))
      (isGinibreWeight_villainWeightU1_comp hβ (linearU1Hom (plaqInc L p)) (continuous_linearU1Hom _))
  exact isGinibreWeight_mul hP (isGinibreWeight_higgsProd L q hκ)

private lemma isPosCos_exp_partialSum {ι : Type*} [Fintype ι] {h : ℝ} (hh : 0 ≤ h) (k : ι → ℤ) (N : ℕ) :
    IsPosCos (fun θ : U1Torus ι => ∑ n ∈ Finset.range N, (h ^ n / (n.factorial : ℝ)) * (u1TorusCos k θ) ^ n) := by
  induction N with
  | zero => simpa using isPosCos_const (ι := ι) le_rfl
  | succ N ih =>
    simp_rw [Finset.sum_range_succ]
    refine isPosCos_add ih (isPosCos_smul (by positivity) ?_)
    have hPow : ∀ m : ℕ, IsPosCos (fun θ : U1Torus ι => (u1TorusCos k θ) ^ m) := fun m => by
      induction m with
      | zero => simpa using isPosCos_const (ι := ι) zero_le_one
      | succ m ihm => simp_rw [pow_succ]; exact isPosCos_mul ihm (isPosCos_u1TorusCos k)
    exact hPow N

private lemma tendsto_exp_partialSum_u1Torus {ι : Type*} [Fintype ι] (h : ℝ) (k : ι → ℤ) (θ : U1Torus ι) :
    Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (h ^ n / (n.factorial : ℝ)) * (u1TorusCos k θ) ^ n)
      atTop (nhds (Real.exp (h * u1TorusCos k θ))) := by
  have hS := (Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp (h * u1TorusCos k θ)).tendsto_sum_nat
  refine hS.congr fun N => Finset.sum_congr rfl fun n _ => ?_
  rw [mul_pow]; ring

private lemma abs_exp_partialSum_le {ι : Type*} [Fintype ι] {h : ℝ} (hh : 0 ≤ h) (k : ι → ℤ)
    (N : ℕ) (θ : U1Torus ι) :
    |∑ n ∈ Finset.range N, (h ^ n / (n.factorial : ℝ)) * (u1TorusCos k θ) ^ n| ≤ Real.exp h := by
  calc |∑ n ∈ Finset.range N, (h ^ n / (n.factorial : ℝ)) * (u1TorusCos k θ) ^ n|
      ≤ ∑ n ∈ Finset.range N, |(h ^ n / (n.factorial : ℝ)) * (u1TorusCos k θ) ^ n| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ n ∈ Finset.range N, h ^ n / (n.factorial : ℝ) := Finset.sum_le_sum fun n _ => by
        rw [abs_mul, abs_of_nonneg (by positivity), abs_pow]
        exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (abs_nonneg _) (abs_u1TorusCos_le_one k θ))
    _ ≤ Real.exp h := by
        have hHas : HasSum (fun n : ℕ => h ^ n / (n.factorial : ℝ)) (Real.exp h) := by
          simpa only [← Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp h
        rw [← hHas.tsum_eq]
        exact hHas.summable.sum_le_tsum (Finset.range N) fun n _ => by positivity

private lemma u1Char_zero_eq_one (u : U1) : u1Char 0 u = 1 := by
  induction u using QuotientAddGroup.induction_on with | H t => rw [u1Char_coe]; simp

/-- **Exact Ginibre `G₂` Monotonicity in `κ ≥ 0` (`∀ L, q ≥ 1, β > 0, 0 ≤ κ₁ ≤ κ₂`).** -/
theorem u1ChargeQUnitaryWilsonExpectRe_mono_kappa (L : Fin 4 → ℕ) (q : ℕ) {β κ₁ κ₂ : ℝ}
    (hβ : 0 < β) (hκ₁ : 0 ≤ κ₁) (hLe : κ₁ ≤ κ₂) (r : ℤ) (J : BCochain ℤ L 1) :
    u1ChargeQUnitaryWilsonExpectRe L q β κ₁ r J ≤ u1ChargeQUnitaryWilsonExpectRe L q β κ₂ r J := by
  set h : ℝ := κ₂ - κ₁
  have hh : 0 ≤ h := sub_nonneg.mpr hLe
  let W₁ := u1ChargeQUnitaryWeight L q β κ₁
  have hW₁ : IsGinibreWeight W₁ := isGinibreWeight_u1ChargeQSubsetWeight L q hβ hκ₁ Finset.univ
  let ke : BoxCell L 1 → (BoxCell L 1 → ℤ) := fun e e' => if e' = e then (q : ℤ) else 0
  have hCosE : ∀ (e : BoxCell L 1) (A : BoxConfig4D L), u1TorusCos (ke e) A = u1Cos (q • A e) := fun e A => by
    unfold u1TorusCos u1TorusChar
    rw [Finset.prod_eq_single e]
    · simp only [ke, if_pos rfl]
      rw [show u1Char (q : ℤ) (A e) = u1Char 1 (q • A e) from by rw [← natCast_zsmul, u1Char_zsmul, one_mul]]
      induction q • A e using QuotientAddGroup.induction_on with | H t =>
      rw [u1Char_coe, u1Cos_coe]; simp [Complex.exp_re]
    · intro e' _ hne; simp only [ke, if_neg hne, u1Char_zero_eq_one]
    · intro hAbs; exact absurd (Finset.mem_univ e) hAbs
  let GN : ℕ → BoxConfig4D L → ℝ := fun N A =>
    ∏ e : BoxCell L 1, ∑ n ∈ Finset.range N, (h ^ n / (n.factorial : ℝ)) * (u1TorusCos (ke e) A) ^ n
  let G : BoxConfig4D L → ℝ := fun A => ∏ e : BoxCell L 1, Real.exp (h * u1Cos (q • A e))
  have hGNPos : ∀ N, IsPosCos (GN N) := fun N =>
    isPosCos_finset_prod Finset.univ _ fun e _ => isPosCos_exp_partialSum hh (ke e) N
  have hGNLim : ∀ A, Tendsto (fun N => GN N A) atTop (nhds (G A)) := fun A =>
    tendsto_finsetProd _ fun e _ => by
      simpa only [hCosE e A] using tendsto_exp_partialSum_u1Torus h (ke e) A
  have hGNBnd : ∀ N A, |GN N A| ≤ (Real.exp h) ^ Fintype.card (BoxCell L 1) := fun N A => by
    dsimp only [GN]; rw [Finset.abs_prod, show (Real.exp h) ^ Fintype.card (BoxCell L 1) =
      ∏ _e : BoxCell L 1, Real.exp h by simp]
    exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun e _ => abs_exp_partialSum_le hh (ke e) N A
  have hW₂Eq : ∀ A, G A * W₁ A = u1ChargeQUnitaryWeight L q β κ₂ A := fun A => by
    dsimp only [G, W₁]; unfold u1ChargeQUnitaryWeight higgsLinkWeight
    rw [show (∏ e : BoxCell L 1, Real.exp (h * u1Cos (q • A e))) *
        ((∏ p : BoxCell L 2, hatVillainR β (boxPlaqAngle L A p)) *
          ∏ e : BoxCell L 1, Real.exp (κ₁ * u1Cos (q • A e))) =
        (∏ p : BoxCell L 2, hatVillainR β (boxPlaqAngle L A p)) *
        ∏ e : BoxCell L 1, (Real.exp (h * u1Cos (q • A e)) * Real.exp (κ₁ * u1Cos (q • A e))) by
      rw [Finset.prod_mul_distrib]; ring]
    congr 1; refine Finset.prod_congr rfl fun e _ => ?_
    rw [← Real.exp_add]; congr 1; dsimp only [h]; ring
  obtain ⟨MW, hMW⟩ := isCompact_univ.exists_bound_of_continuousOn hW₁.1.continuousOn
  have hLimDen : Tendsto (fun N => ∫ A, GN N A * W₁ A ∂(μBox4D L)) atTop (nhds (u1ChargeQUnitaryZ L q β κ₂)) := by
    rw [show u1ChargeQUnitaryZ L q β κ₂ = ∫ A, G A * W₁ A ∂(μBox4D L) from
      integral_congr_ae (Filter.Eventually.of_forall fun A => (hW₂Eq A).symm)]
    refine tendsto_integral_of_dominated_convergence (fun _ => (Real.exp h) ^ Fintype.card (BoxCell L 1) * MW)
      (fun N => ((hGNPos N).continuous.mul hW₁.1).aestronglyMeasurable) (integrable_const _)
      (fun N => Filter.Eventually.of_forall fun A => by
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hGNBnd N A) (by simpa [Real.norm_eq_abs] using hMW A (Set.mem_univ _))
          (abs_nonneg _) (by positivity))
      (Filter.Eventually.of_forall fun A => (hGNLim A).mul_const (W₁ A))
  have hLimNum : Tendsto (fun N => ∫ A, u1TorusCos (fun e => r * J e) A * GN N A * W₁ A ∂(μBox4D L))
      atTop (nhds (∫ A, u1TorusCos (fun e => r * J e) A * u1ChargeQUnitaryWeight L q β κ₂ A ∂(μBox4D L))) := by
    rw [show (∫ A, u1TorusCos (fun e => r * J e) A * u1ChargeQUnitaryWeight L q β κ₂ A ∂(μBox4D L)) =
      ∫ A, u1TorusCos (fun e => r * J e) A * G A * W₁ A ∂(μBox4D L) from
      integral_congr_ae (Filter.Eventually.of_forall fun A => by dsimp only; rw [mul_assoc, hW₂Eq A])]
    refine tendsto_integral_of_dominated_convergence (fun _ => (Real.exp h) ^ Fintype.card (BoxCell L 1) * MW)
      (fun N => (((continuous_u1TorusCos _).mul (hGNPos N).continuous).mul hW₁.1).aestronglyMeasurable)
      (integrable_const _)
      (fun N => Filter.Eventually.of_forall fun A => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul]
        have h1 : |u1TorusCos (fun e => r * J e) A| * |GN N A| ≤ (Real.exp h) ^ Fintype.card (BoxCell L 1) :=
          (mul_le_of_le_one_left (abs_nonneg _) (abs_u1TorusCos_le_one _ A)).trans (hGNBnd N A)
        exact mul_le_mul h1 (by simpa [Real.norm_eq_abs] using hMW A (Set.mem_univ _))
          (abs_nonneg _) (by positivity))
      (Filter.Eventually.of_forall fun A => ((hGNLim A).const_mul _).mul_const (W₁ A))
  have hCross := le_of_tendsto_of_tendsto
    (tendsto_const_nhds.mul hLimDen) (tendsto_const_nhds.mul hLimNum)
    (Eventually.of_forall fun N => ginibre_G2_posCos hW₁ (isPosCos_u1TorusCos (fun e => r * J e)) (hGNPos N))
  change (∫ A : BoxConfig4D L, u1TorusCos (fun e => r * J e) A * u1ChargeQUnitaryWeight L q β κ₁ A ∂(μBox4D L)) *
      u1ChargeQUnitaryZ L q β κ₂ ≤
    u1ChargeQUnitaryZ L q β κ₁ *
      (∫ A : BoxConfig4D L, u1TorusCos (fun e => r * J e) A * u1ChargeQUnitaryWeight L q β κ₂ A ∂(μBox4D L)) at hCross
  unfold u1ChargeQUnitaryWilsonExpectRe
  rw [div_le_div_iff₀ (u1ChargeQUnitaryZ_pos L q β κ₁) (u1ChargeQUnitaryZ_pos L q β κ₂),
    mul_comm _ (u1ChargeQUnitaryZ L q β κ₁)]
  exact hCross

/-- **Universal `U(1) ≤ Charge-q Higgs ≤ ℤ_q` Sandwich (`∀ L, q ≥ 1, β > 0, κ ≥ 0, r, J`):**
Pure `U(1)` Villain (`κ = 0`) lower-bounds and pure `ℤ_q` Villain (`κ = ∞`) upper-bounds every
charge-`q` Higgs Wilson-loop expectation at the exact same coupling `β`. -/
theorem u1ChargeQ_sandwich_u1_zn (L : Fin 4 → ℕ) (q : ℕ) [NeZero q]
    {β κ : ℝ} (hβ : 0 < β) (hκ : 0 ≤ κ) (r : ℤ) (J : BCochain ℤ L 1) :
    (boxVillainWilsonExpect L β r J).re ≤ u1ChargeQUnitaryWilsonExpectRe L q β κ r J ∧
    u1ChargeQUnitaryWilsonExpectRe L q β κ r J ≤
      znFreeWilsonExpectRe L q β (fun e => ((r * J e : ℤ) : ZMod q)) := by
  refine ⟨?_, ?_⟩
  · rw [← u1ChargeQUnitaryWilsonExpectRe_kappa_zero L q hβ r J]
    exact u1ChargeQUnitaryWilsonExpectRe_mono_kappa L q hβ le_rfl hκ r J
  · exact ge_of_tendsto (tendsto_u1ChargeQ_wilson_to_znVillain L q hβ r J)
      (Filter.eventually_atTop.mpr ⟨κ, fun κ' hκ' =>
        u1ChargeQUnitaryWilsonExpectRe_mono_kappa L q hβ hκ hκ' r J⟩)

private lemma integral_u1Torus_pos {α : Type*} [Fintype α] (F : U1Torus α → ℝ)
    (hF : Continuous F) (hPos : ∀ x, 0 < F x) : 0 < ∫ x : U1Torus α, F x ∂(μU1Torus α) := by
  obtain ⟨x₀, _, hMin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hF.continuousOn
  have hLe : F x₀ ≤ ∫ x : U1Torus α, F x ∂(μU1Torus α) := by
    rw [show F x₀ = ∫ _x : U1Torus α, F x₀ ∂(μU1Torus α) by simp]
    exact integral_mono (integrable_const _) (hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun x => hMin (Set.mem_univ x)
  exact lt_of_lt_of_le (hPos x₀) hLe

/-- **Plaquette-Subset Monotonicity (`P₁ ⊆ P₂`) for Charge-`q` Gauge–Higgs (`∀ L, q ≥ 1, β > 0, κ ≥ 0`).** -/
theorem u1ChargeQSubsetExpectRe_mono_subset (L : Fin 4 → ℕ) (q : ℕ) {β κ : ℝ}
    (hβ : 0 < β) (hκ : 0 ≤ κ) {P₁ P₂ : Finset (BoxCell L 2)} (hSub : P₁ ⊆ P₂)
    (r : ℤ) (J : BCochain ℤ L 1) :
    u1ChargeQSubsetExpectRe L q β κ P₁ r J ≤ u1ChargeQSubsetExpectRe L q β κ P₂ r J := by
  let W₁ := u1ChargeQSubsetWeight L q β κ P₁
  let G : BoxConfig4D L → ℝ := fun A => ∏ p ∈ P₂ \ P₁, hatVillainR β (boxPlaqAngle L A p)
  have hW₁ : IsGinibreWeight W₁ := isGinibreWeight_u1ChargeQSubsetWeight L q hβ hκ P₁
  have hG : IsPosCos G := isPosCos_finset_prod (P₂ \ P₁) _ fun p _ => by
    have hEq : (fun A : BoxConfig4D L => hatVillainR β (boxPlaqAngle L A p)) =
        fun A => Real.sqrt (2 * Real.pi * β) * villainWeightU1 β (∑ e : BoxCell L 1, plaqInc L p e • A e) :=
      funext fun A => by rw [hatVillainR_of_pos hβ, boxPlaqAngle_eq_linearU1Hom]; rfl
    rw [hEq]; exact isPosCos_smul (Real.sqrt_nonneg _) (isPosCos_villainWeightU1_linear hβ (plaqInc L p))
  have hProd : ∀ A, G A * W₁ A = u1ChargeQSubsetWeight L q β κ P₂ A := fun A => by
    dsimp only [G, W₁]; unfold u1ChargeQSubsetWeight
    rw [← mul_assoc, Finset.prod_sdiff hSub]
  have hPos : ∀ P : Finset (BoxCell L 2), 0 < ∫ A : BoxConfig4D L, u1ChargeQSubsetWeight L q β κ P A ∂(μBox4D L) := fun P =>
    integral_u1Torus_pos _ ((isGinibreWeight_u1ChargeQSubsetWeight L q hβ hκ P).1)
      fun A => mul_pos (Finset.prod_pos fun _ _ => hatVillainR_pos _) (Finset.prod_pos fun _ _ => higgsLinkWeight_pos _ _ _)
  have hG2 := ginibre_G2_posCos hW₁ (isPosCos_u1TorusCos (fun e => r * J e)) hG
  unfold u1ChargeQSubsetExpectRe
  rw [div_le_div_iff₀ (hPos P₁) (hPos P₂)]
  have h1 : (∫ A, G A * W₁ A ∂(μBox4D L)) = ∫ A, u1ChargeQSubsetWeight L q β κ P₂ A ∂(μBox4D L) :=
    integral_congr_ae (Filter.Eventually.of_forall hProd)
  have h2 : (∫ A, u1TorusCos (fun e => r * J e) A * G A * W₁ A ∂(μBox4D L)) =
      ∫ A, u1TorusCos (fun e => r * J e) A * u1ChargeQSubsetWeight L q β κ P₂ A ∂(μBox4D L) :=
    integral_congr_ae (Filter.Eventually.of_forall fun A => by dsimp only; rw [mul_assoc, hProd A])
  change (∫ A : BoxConfig4D L, u1TorusCos (fun e => r * J e) A * W₁ A ∂(μBox4D L)) *
      (∫ A : BoxConfig4D L, G A * W₁ A ∂(μBox4D L)) ≤
    (∫ A : BoxConfig4D L, W₁ A ∂(μBox4D L)) *
      (∫ A : BoxConfig4D L, u1TorusCos (fun e => r * J e) A * G A * W₁ A ∂(μBox4D L)) at hG2
  rw [h1, h2] at hG2
  simpa only [mul_comm (∫ A, W₁ A ∂(μBox4D L))] using hG2

/-- **All-`β > 0`, All-`κ > 0` Charge-`q` Wilson-Loop Perimeter Law (`∀ q ≥ 1`):**
For EVERY `q ≥ 1`, EVERY `β > 0`, EVERY `κ > 0`, and EVERY `{-1, 0, 1}`-valued current `J`
(covering both fundamental `q = 1, r = 1` screening and screened charge-`q` loops for `q ≥ 2`!),
`(I₁(κ) / Z₁(κ))^|supp J| ≤ Re⟨W_{q, J}⟩_{L, q, β, κ} ≤ 1`. -/
theorem u1ChargeQUnitaryWilsonExpectRe_charge_q_perimeter_law (L : Fin 4 → ℕ) (q : ℕ) [NeZero q]
    {β κ : ℝ} (hβ : 0 < β) (hκ : 0 < κ) {J : BCochain ℤ L 1}
    (hJ : ∀ e : BoxCell L 1, J e = 0 ∨ J e = 1 ∨ J e = -1) :
    (i1HiggsR κ / z1HiggsR κ) ^ ((Finset.univ : Finset (BoxCell L 1)).filter (fun e => J e ≠ 0)).card ≤
      u1ChargeQUnitaryWilsonExpectRe L q β κ (q : ℤ) J ∧
    u1ChargeQUnitaryWilsonExpectRe L q β κ (q : ℤ) J ≤ 1 := by
  have hSub := u1ChargeQSubsetExpectRe_mono_subset L q hβ hκ.le (Finset.empty_subset Finset.univ) (q : ℤ) J
  rw [u1ChargeQSubsetExpectRe_empty, u1ChargeQSubsetExpectRe_univ,
    u1ChargeQUnitaryWilsonExpectRe_beta_zero_charge_q L q κ hJ] at hSub
  refine ⟨hSub, ?_⟩
  unfold u1ChargeQUnitaryWilsonExpectRe
  rw [div_le_one (u1ChargeQUnitaryZ_pos L q β κ)]
  exact integral_mono (((continuous_u1TorusCos _).mul (continuous_u1ChargeQUnitaryWeight L q β κ)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    ((continuous_u1ChargeQUnitaryWeight L q β κ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    fun A => mul_le_of_le_one_left (u1ChargeQUnitaryWeight_pos L q β κ A).le (abs_le.mp (abs_u1TorusCos_le_one _ A)).2

private lemma sumPi_integral_eq' {α β : Type*} [Fintype α] [Fintype β]
    (H : U1Torus α → U1Torus β → ℝ) (hH : Continuous (Function.uncurry H)) :
    ∫ z : U1Torus (α ⊕ β), H (z ∘ Sum.inl) (z ∘ Sum.inr) ∂(μU1Torus (α ⊕ β)) =
      ∫ A : U1Torus α, (∫ ψ : U1Torus β, H A ψ ∂(μU1Torus β)) ∂(μU1Torus α) := by
  have hmp : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : α ⊕ β => U1))
      (μU1Torus (α ⊕ β)) ((μU1Torus α).prod (μU1Torus β)) :=
    measurePreserving_sumPiEquivProdPi (fun _ : α ⊕ β => u1HaarMeasure)
  have h1 := hmp.integral_comp' (g := Function.uncurry H)
  change ∫ z : U1Torus (α ⊕ β), H (z ∘ Sum.inl) (z ∘ Sum.inr) ∂(μU1Torus (α ⊕ β)) =
      ∫ y : U1Torus α × U1Torus β, Function.uncurry H y ∂((μU1Torus α).prod (μU1Torus β)) at h1
  rwa [integral_prod _ (hH.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))] at h1

private lemma integral_mul_approxKernel_pos' {α : Type*} [Fintype α]
    (F : U1Torus α → ℝ) (hF : Continuous F) (hPos : ∀ x, 0 < F x) (N : ℕ) :
    0 < ∫ ψ : U1Torus α, F ψ * (∏ i : α, approxKernel1 N (ψ i)) ∂(μU1Torus α) := by
  obtain ⟨ψ₀, _, hMin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hF.continuousOn
  have hKCont : Continuous (fun ψ : U1Torus α => ∏ i : α, approxKernel1 N (ψ i)) :=
    continuous_finsetProd _ fun i _ => (continuous_approxKernel1 N).comp (continuous_apply i)
  have hDpos : 0 < ∫ ψ : U1Torus α, (∏ i : α, approxKernel1 N (ψ i)) ∂(μU1Torus α) := by
    unfold μU1Torus; rw [integral_fintype_prod_eq_prod]
    exact Finset.prod_pos fun _ _ => integral_approxKernel1_pos N
  have hLe : F ψ₀ * (∫ ψ : U1Torus α, (∏ i : α, approxKernel1 N (ψ i)) ∂(μU1Torus α)) ≤
      ∫ ψ : U1Torus α, F ψ * (∏ i : α, approxKernel1 N (ψ i)) ∂(μU1Torus α) := by
    rw [← integral_const_mul]
    exact integral_mono ((continuous_const.mul hKCont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((hF.mul hKCont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      fun ψ => mul_le_mul_of_nonneg_right (hMin (Set.mem_univ ψ)) (Finset.prod_nonneg fun _ _ => approxKernel1_nonneg N _)
  exact lt_of_lt_of_le (mul_pos (hPos ψ₀) hDpos) hLe

private def betaMonoHiggsK (L : Fin 4 → ℕ) (q : ℕ) (β₂ γ κ : ℝ)
    (A : BoxConfig4D L) (ψ : U1Torus (BoxCell L 2)) : ℝ :=
  (∏ p : BoxCell L 2, villainWeightU1 β₂ (boxPlaqAngle L A p - ψ p)) *
    (∏ p : BoxCell L 2, villainWeightU1 γ (ψ p)) *
    (∏ e : BoxCell L 1, higgsLinkWeight q κ (A e))

private lemma continuous_betaMonoHiggsK (L : Fin 4 → ℕ) (q : ℕ) {β₂ γ : ℝ} (hβ₂ : 0 < β₂) (hγ : 0 < γ) (κ : ℝ) :
    Continuous (Function.uncurry (betaMonoHiggsK L q β₂ γ κ)) :=
  ((continuous_finsetProd _ fun p _ => (continuous_villainWeightU1 hβ₂).comp
      (((continuous_boxPlaqAngle L p).comp continuous_fst).sub ((continuous_apply p).comp continuous_snd))).mul
    (continuous_finsetProd _ fun p _ => (continuous_villainWeightU1 hγ).comp ((continuous_apply p).comp continuous_snd))).mul
    ((continuous_finsetProd _ fun e _ => (continuous_higgsLinkWeight q κ).comp (continuous_apply e)).comp continuous_fst)

private lemma isGinibreWeight_betaMonoHiggsK (L : Fin 4 → ℕ) (q : ℕ) {β₂ γ κ : ℝ}
    (hβ₂ : 0 < β₂) (hγ : 0 < γ) (hκ : 0 ≤ κ) :
    IsGinibreWeight (ι := BoxCell L 1 ⊕ BoxCell L 2)
      (fun z => betaMonoHiggsK L q β₂ γ κ (z ∘ Sum.inl) (z ∘ Sum.inr)) := by
  have h1 : IsGinibreWeight (ι := BoxCell L 1 ⊕ BoxCell L 2)
      (fun z => ∏ p : BoxCell L 2, villainWeightU1 β₂ (boxPlaqAngle L (z ∘ Sum.inl) p - z (Sum.inr p))) :=
    isGinibreWeight_finset_prod Finset.univ _ fun p _ => by
      let Lp : U1Torus (BoxCell L 1 ⊕ BoxCell L 2) →+ U1 :=
        { toFun := fun z => linearU1Hom (plaqInc L p) (z ∘ Sum.inl) - z (Sum.inr p)
          map_zero' := by simp
          map_add' := fun u v => by
            change linearU1Hom (plaqInc L p) ((u ∘ Sum.inl) + (v ∘ Sum.inl)) - (u (Sum.inr p) + v (Sum.inr p)) = _
            rw [map_add]; abel }
      have hEq : (fun z : U1Torus (BoxCell L 1 ⊕ BoxCell L 2) =>
          villainWeightU1 β₂ (boxPlaqAngle L (z ∘ Sum.inl) p - z (Sum.inr p))) =
          fun z => villainWeightU1 β₂ (Lp z) := funext fun z => by rw [boxPlaqAngle_eq_linearU1Hom]; rfl
      rw [hEq]
      exact isGinibreWeight_villainWeightU1_comp hβ₂ Lp
        (((continuous_linearU1Hom _).comp (continuous_pi fun e => continuous_apply (Sum.inl e))).sub (continuous_apply (Sum.inr p)))
  have h2 : IsGinibreWeight (ι := BoxCell L 1 ⊕ BoxCell L 2)
      (fun z => ∏ p : BoxCell L 2, villainWeightU1 γ (z (Sum.inr p))) :=
    isGinibreWeight_finset_prod Finset.univ _ fun p _ =>
      isGinibreWeight_villainWeightU1_comp hγ
        { toFun := fun z => z (Sum.inr p), map_zero' := rfl, map_add' := fun _ _ => rfl }
        (continuous_apply (Sum.inr p))
  have h3 : IsGinibreWeight (ι := BoxCell L 1 ⊕ BoxCell L 2)
      (fun z => ∏ e : BoxCell L 1, higgsLinkWeight q κ (z (Sum.inl e))) :=
    isGinibreWeight_finset_prod Finset.univ _ fun e _ =>
      isGinibreWeight_exp_cos_comp hκ
        { toFun := fun z => q • z (Sum.inl e), map_zero' := by simp, map_add' := fun _ _ => by simp [smul_add] }
        ((continuous_apply (Sum.inl e)).nsmul q)
  exact isGinibreWeight_mul (isGinibreWeight_mul h1 h2) h3

private lemma isPosCos_approxKernelProd (L : Fin 4 → ℕ) (N : ℕ) :
    IsPosCos (ι := BoxCell L 1 ⊕ BoxCell L 2) (fun z => ∏ p : BoxCell L 2, approxKernel1 N (z (Sum.inr p))) :=
  isPosCos_finset_prod Finset.univ _ fun p _ => by
    let kp : BoxCell L 1 ⊕ BoxCell L 2 → ℤ := fun x => if x = Sum.inr p then 1 else 0
    have hBase : IsPosCos (fun z : U1Torus (BoxCell L 1 ⊕ BoxCell L 2) => 1 + u1Cos (z (Sum.inr p))) := by
      have hEq : (fun z : U1Torus (BoxCell L 1 ⊕ BoxCell L 2) => 1 + u1Cos (z (Sum.inr p))) =
          fun z => 1 + u1TorusCos kp z := funext fun z => by
        congr 1; unfold u1TorusCos u1TorusChar
        rw [Finset.prod_eq_single (Sum.inr p)]
        · simp only [kp, if_pos rfl]
          induction z (Sum.inr p) using QuotientAddGroup.induction_on with | H t =>
          rw [u1Char_coe, u1Cos_coe]; simp [Complex.exp_re]
        · intro x _ hne; simp only [kp, if_neg hne]; exact u1Char_zero_eq_one _
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hEq]; exact isPosCos_add (isPosCos_const zero_le_one) (isPosCos_u1TorusCos kp)
    have hPow : ∀ m : ℕ, IsPosCos (fun z : U1Torus (BoxCell L 1 ⊕ BoxCell L 2) => (1 + u1Cos (z (Sum.inr p))) ^ m) := fun m => by
      induction m with
      | zero => simpa using isPosCos_const (ι := BoxCell L 1 ⊕ BoxCell L 2) zero_le_one
      | succ m ihm => simp_rw [pow_succ]; exact isPosCos_mul ihm hBase
    exact hPow N

private lemma betaMonoHiggs_base_int (L : Fin 4 → ℕ) (q : ℕ) {β₁ β₂ : ℝ} (hβ₁ : 0 < β₁) (hLt : β₁ < β₂)
    (κ : ℝ) (F : BoxConfig4D L → ℝ) (hF : Continuous F) :
    let γ : ℝ := β₁ * β₂ / (β₂ - β₁)
    ∫ z : U1Torus (BoxCell L 1 ⊕ BoxCell L 2),
      F (z ∘ Sum.inl) * betaMonoHiggsK L q β₂ γ κ (z ∘ Sum.inl) (z ∘ Sum.inr) ∂(μU1Torus (BoxCell L 1 ⊕ BoxCell L 2)) =
    (Real.sqrt (β₁ / (2 * Real.pi * β₂ * γ))) ^ Fintype.card (BoxCell L 2) *
      ∫ A : BoxConfig4D L, F A * (boxVillainWeight L β₁ A * ∏ e : BoxCell L 1, higgsLinkWeight q κ (A e)) ∂(μBox4D L) := by
  intro γ
  have hβ₂ : 0 < β₂ := lt_trans hβ₁ hLt
  have hγ : 0 < γ := div_pos (mul_pos hβ₁ hβ₂) (sub_pos.mpr hLt)
  rw [sumPi_integral_eq' (fun A ψ => F A * betaMonoHiggsK L q β₂ γ κ A ψ)
    ((hF.comp continuous_fst).mul (continuous_betaMonoHiggsK L q hβ₂ hγ κ)), ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
  dsimp only
  have hIn : (∫ ψ : U1Torus (BoxCell L 2), F A * betaMonoHiggsK L q β₂ γ κ A ψ ∂(μU1Torus (BoxCell L 2))) =
      (F A * ∏ e : BoxCell L 1, higgsLinkWeight q κ (A e)) *
      ∫ ψ : U1Torus (BoxCell L 2),
        (∏ p : BoxCell L 2, villainWeightU1 β₂ (boxPlaqAngle L A p - ψ p) * villainWeightU1 γ (ψ p))
        ∂(μU1Torus (BoxCell L 2)) := by
    rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun ψ => ?_)
    dsimp only; unfold betaMonoHiggsK; rw [Finset.prod_mul_distrib]; ring
  rw [hIn]; unfold μU1Torus
  rw [integral_fintype_prod_eq_prod (f := fun p u => villainWeightU1 β₂ (boxPlaqAngle L A p - u) * villainWeightU1 γ u)]
  have hProdConv : (∏ p : BoxCell L 2, ∫ u : U1, villainWeightU1 β₂ (boxPlaqAngle L A p - u) * villainWeightU1 γ u ∂u1HaarMeasure) =
      ∏ p : BoxCell L 2, (Real.sqrt (β₁ / (2 * Real.pi * β₂ * γ)) * villainWeightU1 β₁ (boxPlaqAngle L A p)) :=
    Finset.prod_congr rfl fun p _ => integral_villainWeightU1_mul_shift hβ₁ hLt (boxPlaqAngle L A p)
  rw [hProdConv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  change (F A * ∏ e : BoxCell L 1, higgsLinkWeight q κ (A e)) *
    ((Real.sqrt (β₁ / (2 * Real.pi * β₂ * γ))) ^ Fintype.card (BoxCell L 2) * boxVillainWeight L β₁ A) = _
  ring

private lemma betaMonoHiggs_gn_int (L : Fin 4 → ℕ) (q : ℕ) {β₂ γ : ℝ} (hβ₂ : 0 < β₂) (hγ : 0 < γ) (κ : ℝ)
    (F : BoxConfig4D L → ℝ) (hF : Continuous F) (N : ℕ) :
    ∫ z : U1Torus (BoxCell L 1 ⊕ BoxCell L 2),
      F (z ∘ Sum.inl) * (∏ p : BoxCell L 2, approxKernel1 N (z (Sum.inr p))) *
        betaMonoHiggsK L q β₂ γ κ (z ∘ Sum.inl) (z ∘ Sum.inr) ∂(μU1Torus (BoxCell L 1 ⊕ BoxCell L 2)) =
    ∫ ψ : U1Torus (BoxCell L 2),
      (∫ A : BoxConfig4D L, F A * betaMonoHiggsK L q β₂ γ κ A ψ ∂(μBox4D L)) *
        (∏ p : BoxCell L 2, approxKernel1 N (ψ p)) ∂(μU1Torus (BoxCell L 2)) := by
  have hGNCont : Continuous (fun ψ : U1Torus (BoxCell L 2) => ∏ p : BoxCell L 2, approxKernel1 N (ψ p)) :=
    continuous_finsetProd _ fun p _ => (continuous_approxKernel1 N).comp (continuous_apply p)
  have hC : Continuous (Function.uncurry fun A ψ => (F A * betaMonoHiggsK L q β₂ γ κ A ψ) * (∏ p : BoxCell L 2, approxKernel1 N (ψ p))) :=
    ((hF.comp continuous_fst).mul (continuous_betaMonoHiggsK L q hβ₂ hγ κ)).mul (hGNCont.comp continuous_snd)
  have hEq : (fun z : U1Torus (BoxCell L 1 ⊕ BoxCell L 2) =>
      F (z ∘ Sum.inl) * (∏ p : BoxCell L 2, approxKernel1 N (z (Sum.inr p))) *
        betaMonoHiggsK L q β₂ γ κ (z ∘ Sum.inl) (z ∘ Sum.inr)) =
      fun z => (F (z ∘ Sum.inl) * betaMonoHiggsK L q β₂ γ κ (z ∘ Sum.inl) (z ∘ Sum.inr)) *
        (∏ p : BoxCell L 2, approxKernel1 N ((z ∘ Sum.inr) p)) :=
    funext fun z => by dsimp only [Function.comp_apply]; ring
  rw [hEq, sumPi_integral_eq' (fun A ψ => (F A * betaMonoHiggsK L q β₂ γ κ A ψ) * (∏ p, approxKernel1 N (ψ p))) hC,
    integral_integral_swap (hC.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]
  exact integral_congr_ae (Filter.Eventually.of_forall fun ψ => integral_mul_const _ _)

/-- **Exact Coupling `β`-Monotonicity (`0 < β₁ ≤ β₂`, ALL `q ≥ 1`, ALL `κ ≥ 0`).** -/
theorem u1ChargeQUnitaryWilsonExpectRe_mono_beta (L : Fin 4 → ℕ) (q : ℕ) {β₁ β₂ κ : ℝ}
    (hβ₁ : 0 < β₁) (hLe : β₁ ≤ β₂) (hκ : 0 ≤ κ) (r : ℤ) (J : BCochain ℤ L 1) :
    u1ChargeQUnitaryWilsonExpectRe L q β₁ κ r J ≤ u1ChargeQUnitaryWilsonExpectRe L q β₂ κ r J := by
  rcases eq_or_lt_of_le hLe with rfl | hLt
  · exact le_rfl
  · have hβ₂ : 0 < β₂ := lt_trans hβ₁ hLt
    set γ : ℝ := β₁ * β₂ / (β₂ - β₁)
    have hγ : 0 < γ := div_pos (mul_pos hβ₁ hβ₂) (sub_pos.mpr hLt)
    let ι := BoxCell L 1 ⊕ BoxCell L 2
    let W0 : U1Torus ι → ℝ := fun z => betaMonoHiggsK L q β₂ γ κ (z ∘ Sum.inl) (z ∘ Sum.inr)
    let GN : ℕ → U1Torus ι → ℝ := fun N z => ∏ p : BoxCell L 2, approxKernel1 N (z (Sum.inr p))
    let kJ : ι → ℤ := Sum.elim (fun e => r * J e) (fun _ => 0)
    have hCosJ : ∀ z : U1Torus ι, u1TorusCos kJ z = u1TorusCos (fun e => r * J e) (z ∘ Sum.inl) := fun z => by
      unfold u1TorusCos u1TorusChar; congr 1
      rw [Fintype.prod_sum_type]
      have hR : (∏ p : BoxCell L 2, u1Char (kJ (Sum.inr p)) (z (Sum.inr p))) = 1 :=
        Finset.prod_eq_one fun p _ => by simp only [kJ, Sum.elim_inr]; exact u1Char_zero_eq_one _
      rw [hR, mul_one]; rfl
    have hKCont := continuous_betaMonoHiggsK L q hβ₂ hγ κ
    have hKSwap : Continuous (Function.uncurry fun (ψ : U1Torus (BoxCell L 2)) (A : BoxConfig4D L) =>
        betaMonoHiggsK L q β₂ γ κ A ψ) := by
      have hEq : Function.uncurry (fun (ψ : U1Torus (BoxCell L 2)) (A : BoxConfig4D L) =>
          betaMonoHiggsK L q β₂ γ κ A ψ) = Function.uncurry (betaMonoHiggsK L q β₂ γ κ) ∘ Prod.swap := by
        ext ⟨ψ, A⟩; rfl
      rw [hEq]; exact hKCont.comp continuous_swap
    let Fnum : U1Torus (BoxCell L 2) → ℝ := fun ψ =>
      ∫ A, u1TorusCos (fun e => r * J e) A * betaMonoHiggsK L q β₂ γ κ A ψ ∂(μBox4D L)
    let Fden : U1Torus (BoxCell L 2) → ℝ := fun ψ => ∫ A, betaMonoHiggsK L q β₂ γ κ A ψ ∂(μBox4D L)
    have hContNum : Continuous Fnum := continuous_integral_compact (μBox4D L)
      (fun ψ A => u1TorusCos (fun e => r * J e) A * betaMonoHiggsK L q β₂ γ κ A ψ)
      (((continuous_u1TorusCos _).comp continuous_snd).mul hKSwap)
    have hContDen : Continuous Fden := continuous_integral_compact (μBox4D L) (fun ψ A => betaMonoHiggsK L q β₂ γ κ A ψ) hKSwap
    have hPosDen : ∀ ψ, 0 < Fden ψ := fun ψ => by
      have hContLeft : Continuous (fun A : BoxConfig4D L => betaMonoHiggsK L q β₂ γ κ A ψ) := by
        have hEq : (fun A : BoxConfig4D L => betaMonoHiggsK L q β₂ γ κ A ψ) =
            Function.uncurry (betaMonoHiggsK L q β₂ γ κ) ∘ fun A => (A, ψ) := by ext A; rfl
        rw [hEq]; exact hKCont.comp (continuous_id.prodMk continuous_const)
      exact integral_u1Torus_pos _ hContLeft fun A =>
        mul_pos (mul_pos (Finset.prod_pos fun _ _ => villainWeightU1_pos hβ₂ _)
          (Finset.prod_pos fun _ _ => villainWeightU1_pos hγ _))
          (Finset.prod_pos fun _ _ => higgsLinkWeight_pos _ _ _)
    have hScale : ∀ {β : ℝ}, 0 < β →
        (∫ A, u1TorusCos (fun e => r * J e) A * (boxVillainWeight L β A * ∏ e, higgsLinkWeight q κ (A e)) ∂(μBox4D L)) /
          (∫ A, boxVillainWeight L β A * ∏ e, higgsLinkWeight q κ (A e) ∂(μBox4D L)) =
          u1ChargeQUnitaryWilsonExpectRe L q β κ r J := fun {β} hβ => by
      set c : ℝ := (Real.sqrt (2 * Real.pi * β)) ^ Fintype.card (BoxCell L 2)
      have hc : 0 < c := pow_pos (Real.sqrt_pos.mpr (by positivity)) _
      unfold u1ChargeQUnitaryWilsonExpectRe u1ChargeQUnitaryZ
      have hSc : ∀ A, u1ChargeQUnitaryWeight L q β κ A = c * (boxVillainWeight L β A * ∏ e, higgsLinkWeight q κ (A e)) :=
        fun A => u1ChargeQUnitaryWeight_eq_scaled L q hβ κ A
      simp_rw [hSc]
      rw [integral_const_mul, show (∫ A, u1TorusCos (fun e => r * J e) A *
          (c * (boxVillainWeight L β A * ∏ e, higgsLinkWeight q κ (A e))) ∂(μBox4D L)) =
          c * ∫ A, u1TorusCos (fun e => r * J e) A * (boxVillainWeight L β A * ∏ e, higgsLinkWeight q κ (A e)) ∂(μBox4D L) from by
        rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun A => by ring),
        mul_div_mul_left _ _ hc.ne']
    have hLimRatio : Tendsto (fun N =>
        (∫ z : U1Torus ι, u1TorusCos kJ z * GN N z * W0 z ∂(μU1Torus ι)) /
          (∫ z : U1Torus ι, GN N z * W0 z ∂(μU1Torus ι)))
        atTop (nhds (u1ChargeQUnitaryWilsonExpectRe L q β₂ κ r J)) := by
      have hDiv := (tendsto_approxId_u1Torus Fnum hContNum).div (tendsto_approxId_u1Torus Fden hContDen) (hPosDen 0).ne'
      have hAt0 : Fnum 0 / Fden 0 = u1ChargeQUnitaryWilsonExpectRe L q β₂ κ r J := by
        set c₀ : ℝ := (villainWeightU1 γ 0) ^ Fintype.card (BoxCell L 2)
        have hc₀ : 0 < c₀ := pow_pos (villainWeightU1_pos hγ 0) _
        have hK0 : ∀ A, betaMonoHiggsK L q β₂ γ κ A 0 = c₀ * (boxVillainWeight L β₂ A * ∏ e, higgsLinkWeight q κ (A e)) := fun A => by
          unfold betaMonoHiggsK boxVillainWeight; dsimp only [c₀]; simp [sub_zero]; ring
        have hN0 : Fnum 0 = c₀ * ∫ A, u1TorusCos (fun e => r * J e) A *
            (boxVillainWeight L β₂ A * ∏ e, higgsLinkWeight q κ (A e)) ∂(μBox4D L) := by
          dsimp only [Fnum]; simp_rw [hK0]; rw [← integral_const_mul]
          exact integral_congr_ae (Filter.Eventually.of_forall fun A => by ring)
        have hD0 : Fden 0 = c₀ * ∫ A, boxVillainWeight L β₂ A * ∏ e, higgsLinkWeight q κ (A e) ∂(μBox4D L) := by
          dsimp only [Fden]; simp_rw [hK0]; rw [integral_const_mul]
        rw [hN0, hD0, mul_div_mul_left _ _ hc₀.ne', hScale hβ₂]
      rw [hAt0] at hDiv
      refine hDiv.congr fun N => ?_
      have hKPos : 0 < ∫ ψ : U1Torus (BoxCell L 2), (∏ p : BoxCell L 2, approxKernel1 N (ψ p)) ∂(μU1Torus (BoxCell L 2)) := by
        simpa only [one_mul] using integral_mul_approxKernel_pos' (fun _ => 1) continuous_const (fun _ => zero_lt_one) N
      simp only [Pi.div_apply]; rw [div_div_div_cancel_right₀ hKPos.ne']
      have hN := betaMonoHiggs_gn_int L q hβ₂ hγ κ (u1TorusCos (fun e => r * J e)) (continuous_u1TorusCos _) N
      have hD := betaMonoHiggs_gn_int L q hβ₂ hγ κ (fun _ => 1) continuous_const N; simp only [one_mul] at hD
      rw [show (∫ z : U1Torus ι, u1TorusCos kJ z * GN N z * W0 z ∂(μU1Torus ι)) =
          ∫ z : U1Torus ι, u1TorusCos (fun e => r * J e) (z ∘ Sum.inl) * GN N z * W0 z ∂(μU1Torus ι) from
        integral_congr_ae (Filter.Eventually.of_forall fun z => by dsimp only; rw [hCosJ z]), hN, hD]
    set cSem : ℝ := (Real.sqrt (β₁ / (2 * Real.pi * β₂ * γ))) ^ Fintype.card (BoxCell L 2)
    have hcSemPos : 0 < cSem := pow_pos (Real.sqrt_pos.mpr (by positivity)) _
    have hDbase := betaMonoHiggs_base_int L q hβ₁ hLt κ (fun _ => 1) continuous_const; simp only [one_mul] at hDbase
    have hLHS : u1ChargeQUnitaryWilsonExpectRe L q β₁ κ r J =
        (∫ z : U1Torus ι, u1TorusCos kJ z * W0 z ∂(μU1Torus ι)) / (∫ z : U1Torus ι, W0 z ∂(μU1Torus ι)) := by
      have hN := betaMonoHiggs_base_int L q hβ₁ hLt κ (u1TorusCos (fun e => r * J e)) (continuous_u1TorusCos _)
      rw [show (∫ z : U1Torus ι, u1TorusCos kJ z * W0 z ∂(μU1Torus ι)) =
          ∫ z : U1Torus ι, u1TorusCos (fun e => r * J e) (z ∘ Sum.inl) * W0 z ∂(μU1Torus ι) from
        integral_congr_ae (Filter.Eventually.of_forall fun z => by dsimp only; rw [hCosJ z]), hN, hDbase,
        mul_div_mul_left _ _ hcSemPos.ne', hScale hβ₁]
    have hW0DenPos : 0 < ∫ z : U1Torus ι, W0 z ∂(μU1Torus ι) := by
      rw [hDbase]
      exact mul_pos hcSemPos (integral_u1Torus_pos _
        ((continuous_boxVillainWeight' L hβ₁).mul (continuous_finsetProd _ fun e _ => (continuous_higgsLinkWeight q κ).comp (continuous_apply e)))
        fun A => mul_pos (boxVillainWeight_pos L hβ₁ A) (Finset.prod_pos fun _ _ => higgsLinkWeight_pos _ _ _))
    refine ge_of_tendsto hLimRatio (Eventually.of_forall fun N => ?_)
    have hGNDenPos : 0 < ∫ z : U1Torus ι, GN N z * W0 z ∂(μU1Torus ι) := by
      have hD := betaMonoHiggs_gn_int L q hβ₂ hγ κ (fun _ => 1) continuous_const N; simp only [one_mul] at hD
      rw [hD]; exact integral_mul_approxKernel_pos' Fden hContDen hPosDen N
    rw [hLHS, div_le_div_iff₀ hW0DenPos hGNDenPos, mul_comm _ (∫ z : U1Torus ι, W0 z ∂(μU1Torus ι))]
    exact ginibre_G2_posCos (isGinibreWeight_betaMonoHiggsK L q hβ₂ hγ hκ) (isPosCos_u1TorusCos kJ) (isPosCos_approxKernelProd L N)

end
end SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D
