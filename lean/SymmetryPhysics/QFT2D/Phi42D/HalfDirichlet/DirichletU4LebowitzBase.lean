/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletU4LebowitzHad

/-!
# Multi-Site Ferromagnetic `φ⁴` Lebowitz Inequality (`ferroPhi4_u4_le_zero`)

Proves the multi-site Lebowitz inequality for `ferroMeasure (fun _ => phi4SiteMeasure a lam_s) J`
(`lam_s > 0`, `J ≥ 0`):
`E[x_{i₁} x_{i₂} x_{i₃} x_{i₄}] - E[x_{i₁} x_{i₂}] E[x_{i₃} x_{i₄}] - E[x_{i₁} x_{i₃}] E[x_{i₂} x_{i₄}] - E[x_{i₁} x_{i₄}] E[x_{i₂} x_{i₃}] ≤ 0`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-- **Multi-Site Ferromagnetic `φ⁴` Lebowitz Inequality (`ferroPhi4_u4_le_zero`):**
for every finite site set `ι`, quadratic parameter `a : ℝ`, quartic coupling `lam_s > 0`,
nonnegative pair couplings `J ≥ 0`, and sites `i₁, i₂, i₃, i₄ : ι`, the connected 4-point
function `u₄(i₁, i₂, i₃, i₄)` of `ferroMeasure (fun _ => phi4SiteMeasure a lam_s) J` is `≤ 0`. -/
theorem ferroPhi4_u4_le_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (a : ℝ) {lam_s : ℝ} (hlam : 0 < lam_s) {J : ι → ι → ℝ} (hJ : ∀ i j, 0 ≤ J i j)
    (i₁ i₂ i₃ i₄ : ι) :
    let μ := ferroMeasure (fun _ : ι => phi4SiteMeasure a lam_s) J
    (∫ x, x i₁ * x i₂ * x i₃ * x i₄ ∂μ) -
      (∫ x, x i₁ * x i₂ ∂μ) * (∫ x, x i₃ * x i₄ ∂μ) -
      (∫ x, x i₁ * x i₃ ∂μ) * (∫ x, x i₂ * x i₄ ∂μ) -
      (∫ x, x i₁ * x i₄ ∂μ) * (∫ x, x i₂ * x i₃ ∂μ) ≤ 0 := by
  intro μ
  have hZ1_pos : 0 < phi4SitePartition a lam_s := phi4SitePartition_pos a hlam
  let Z1 := phi4SitePartition a lam_s
  let E1 : (ι → ℝ) → ℝ := fun x => (∑ i : ι, (-lam_s * (x i) ^ 4 - a * (x i) ^ 2)) + pairEnergy J x
  let Z : ℝ := ∫ x : ι → ℝ, Real.exp (E1 x)
  have hE1_int_poly : ∀ (α : ι → ℕ), Integrable (fun x : ι → ℝ => (∏ i : ι, |x i| ^ (α i)) * Real.exp (E1 x)) volume := fun α => by
    let b : ℝ := |a| + ∑ i : ι, couplingRowSum J i
    refine (integrable_pi_quartic_poly hlam b α).mono' (by unfold E1 pairEnergy; fun_prop : Continuous _).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Finset.prod_nonneg fun _ _ => by positivity), abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Finset.prod_nonneg fun _ _ => by positivity)
    have hpe : pairEnergy J x ≤ ∑ i : ι, couplingRowSum J i * (x i) ^ 2 := (le_abs_self _).trans (abs_pairEnergy_le J x)
    have hsum : ∑ i : ι, (-lam_s * (x i) ^ 4 - a * (x i) ^ 2) + ∑ i : ι, couplingRowSum J i * (x i) ^ 2 ≤
        ∑ i : ι, (-lam_s * (x i) ^ 4 + b * (x i) ^ 2) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_le_sum fun i _ => ?_
      have hcr : couplingRowSum J i ≤ ∑ j : ι, couplingRowSum J j :=
        Finset.single_le_sum (fun j _ => by
          unfold couplingRowSum; exact div_nonneg (Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num))
          (Finset.mem_univ i)
      dsimp only [b]; nlinarith [sq_nonneg (x i), neg_le_abs a]
    unfold E1; linarith
  have hZ_pos : 0 < Z := by
    have h0 : Integrable (fun x : ι → ℝ => Real.exp (E1 x)) volume := by simpa using hE1_int_poly 0
    rw [integral_pos_iff_support_of_nonneg (fun _ => (Real.exp_pos _).le) h0]
    have hsup : Function.support (fun x : ι → ℝ => Real.exp (E1 x)) = Set.univ :=
      Set.eq_univ_of_forall fun _ => (Real.exp_pos _).ne'
    rw [hsup]; exact pos_iff_ne_zero.mpr (Measure.IsOpenPosMeasure.open_pos (μ := (volume : Measure (ι → ℝ))) Set.univ isOpen_univ Set.univ_nonempty)
  have hμ_eq_vol : ∀ (f : (ι → ℝ) → ℝ), (∫ x, f x ∂μ) = Z⁻¹ * ∫ x : ι → ℝ, f x * Real.exp (E1 x) := fun f => by
    have hm_d : Measurable (fun t : ℝ => ENNReal.ofReal (phi4SiteDensity a lam_s t)) :=
      ENNReal.measurable_ofReal.comp (by unfold phi4SiteDensity; fun_prop : Continuous _).measurable
    have hm_s : Measurable (fun x : ι → ℝ => ENNReal.ofReal (Real.exp (∑ i : ι, (-lam_s * (x i) ^ 4 - a * (x i) ^ 2)))) :=
      ENNReal.measurable_ofReal.comp (by fun_prop : Continuous fun x : ι → ℝ => Real.exp (∑ i : ι, (-lam_s * (x i) ^ 4 - a * (x i) ^ 2))).measurable
    have hm_fw : Measurable (fun x : ι → ℝ => ENNReal.ofReal (ferroWeight J x)) :=
      ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp (measurable_pairEnergy J))
    have hm_E1 : Measurable (fun x : ι → ℝ => ENNReal.ofReal (Real.exp (E1 x))) :=
      ENNReal.measurable_ofReal.comp (by unfold E1 pairEnergy; fun_prop : Continuous _).measurable
    have hsite_eq : phi4SiteMeasure a lam_s = (volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (Z1⁻¹ * phi4SiteDensity a lam_s t)) := by
      rw [phi4SiteMeasure, ← withDensity_smul _ hm_d]; congr 1; ext t
      exact (ENNReal.ofReal_mul (inv_nonneg.mpr hZ1_pos.le)).symm
    have hpi : Measure.pi (fun _ : ι => phi4SiteMeasure a lam_s) =
        (ENNReal.ofReal (Z1⁻¹ ^ Fintype.card ι)) •
          (volume : Measure (ι → ℝ)).withDensity (fun x => ENNReal.ofReal (Real.exp (∑ i : ι, (-lam_s * (x i) ^ 4 - a * (x i) ^ 2)))) := by
      have : ∀ _ : ι, IsFiniteMeasure ((volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (Z1⁻¹ * phi4SiteDensity a lam_s t))) :=
        fun _ => isFiniteMeasure_withDensity_ofReal ((integrable_phi4SiteDensity a hlam).const_mul Z1⁻¹).hasFiniteIntegral
      have h1 := measure_pi_withDensity_ofReal_local (ι := ι) (fun _ t => Z1⁻¹ * phi4SiteDensity a lam_s t)
        (fun _ t => mul_nonneg (inv_nonneg.mpr hZ1_pos.le) (Real.exp_pos _).le)
        (fun _ => (integrable_phi4SiteDensity a hlam).const_mul Z1⁻¹)
      simp_rw [hsite_eq]; rw [h1, ← withDensity_smul _ hm_s]; congr 1; ext x
      simp only [Pi.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
      rw [ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hZ1_pos.le) _)]
      congr 2; unfold phi4SiteDensity; rw [Real.exp_sum]
    have hZ_rel : ferroPartition (fun _ : ι => phi4SiteMeasure a lam_s) J = Z1⁻¹ ^ Fintype.card ι * Z := by
      unfold ferroPartition ferroWeight
      rw [hpi, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hZ1_pos.le) _), smul_eq_mul,
        integral_withDensity_eq_integral_toReal_smul hm_s (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
      congr 1; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, ← Real.exp_add]
    have hdens : μ = (ENNReal.ofReal Z⁻¹) • (volume : Measure (ι → ℝ)).withDensity (fun x => ENNReal.ofReal (Real.exp (E1 x))) := by
      unfold μ ferroMeasure; rw [hpi, hZ_rel, withDensity_smul_measure, smul_smul, ← withDensity_mul _ hm_s hm_fw]
      have hmul_c : ENNReal.ofReal (Z1⁻¹ ^ Fintype.card ι * Z)⁻¹ * ENNReal.ofReal (Z1⁻¹ ^ Fintype.card ι) = ENNReal.ofReal Z⁻¹ := by
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr (mul_nonneg (pow_nonneg (inv_nonneg.mpr hZ1_pos.le) _) hZ_pos.le)),
          mul_inv, mul_comm (Z1⁻¹ ^ Fintype.card ι)⁻¹, mul_assoc,
          inv_mul_cancel₀ (pow_pos (inv_pos.mpr hZ1_pos) _).ne', mul_one]
      rw [hmul_c]; congr 2; ext x
      rw [Pi.mul_apply, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ferroWeight, ← Real.exp_add]
    rw [hdens, integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hZ_pos.le), smul_eq_mul,
      integral_withDensity_eq_integral_toReal_smul hm_E1 (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    dsimp only; rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, mul_comm]
  let E4 : (ι × Fin 4 → ℝ) → ℝ := fun x => ∑ r : Fin 4, E1 (fun i => x (i, r))
  let I4 : ℝ := ∫ w : ι × Fin 4 → ℝ, w (i₁, 0) * w (i₂, 1) * w (i₃, 2) * w (i₄, 3) * Real.exp (E4 (had4Block *ᵥ w))
  have hI4_nonneg : 0 ≤ I4 := by
    let Q : (ι × Fin 4 → ℝ) → ℝ := fun w =>
      ∑ i : ι, (-(lam_s / 4) * ((w (i, 0)) ^ 4 + (w (i, 1)) ^ 4 + (w (i, 2)) ^ 4 + (w (i, 3)) ^ 4) -
        (3 * lam_s / 2) * ((w (i, 0)) ^ 2 * (w (i, 1)) ^ 2 + (w (i, 0)) ^ 2 * (w (i, 2)) ^ 2 +
          (w (i, 0)) ^ 2 * (w (i, 3)) ^ 2 + (w (i, 1)) ^ 2 * (w (i, 2)) ^ 2 +
          (w (i, 1)) ^ 2 * (w (i, 3)) ^ 2 + (w (i, 2)) ^ 2 * (w (i, 3)) ^ 2) -
        a * ((w (i, 0)) ^ 2 + (w (i, 1)) ^ 2 + (w (i, 2)) ^ 2 + (w (i, 3)) ^ 2))
    let P : (ι × Fin 4 → ℝ) → ℝ := fun w =>
      (∑ b : Fin 4, ∑ i : ι, ∑ j : ι, J i j * w (i, b) * w (j, b)) +
        ∑ i : ι, (6 * lam_s) * (w (i, 0) * w (i, 1) * w (i, 2) * w (i, 3))
    have hE4_eq : ∀ w : ι × Fin 4 → ℝ, E4 (had4Block *ᵥ w) = Q w + P w := fun w => by
      have hsite : ∀ i : ι, ∑ r : Fin 4, (-lam_s * ((had4Block *ᵥ w) (i, r)) ^ 4 - a * ((had4Block *ᵥ w) (i, r)) ^ 2) =
          (-(lam_s / 4) * ((w (i, 0)) ^ 4 + (w (i, 1)) ^ 4 + (w (i, 2)) ^ 4 + (w (i, 3)) ^ 4) -
            (3 * lam_s / 2) * ((w (i, 0)) ^ 2 * (w (i, 1)) ^ 2 + (w (i, 0)) ^ 2 * (w (i, 2)) ^ 2 +
              (w (i, 0)) ^ 2 * (w (i, 3)) ^ 2 + (w (i, 1)) ^ 2 * (w (i, 2)) ^ 2 +
              (w (i, 1)) ^ 2 * (w (i, 3)) ^ 2 + (w (i, 2)) ^ 2 * (w (i, 3)) ^ 2) -
            a * ((w (i, 0)) ^ 2 + (w (i, 1)) ^ 2 + (w (i, 2)) ^ 2 + (w (i, 3)) ^ 2)) +
          (6 * lam_s) * (w (i, 0) * w (i, 1) * w (i, 2) * w (i, 3)) := fun i => by
        obtain ⟨h0, h1, h2, h3⟩ := had4Block_eval_fin4 w i; rw [Fin.sum_univ_four, h0, h1, h2, h3]; ring
      have hpair : ∑ r : Fin 4, pairEnergy J (fun i => (had4Block *ᵥ w) (i, r)) =
          ∑ b : Fin 4, ∑ i : ι, ∑ j : ι, J i j * w (i, b) * w (j, b) := by
        unfold pairEnergy; rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        obtain ⟨hi0, hi1, hi2, hi3⟩ := had4Block_eval_fin4 w i
        obtain ⟨hj0, hj1, hj2, hj3⟩ := had4Block_eval_fin4 w j
        simp only [Fin.sum_univ_four, hi0, hi1, hi2, hi3, hj0, hj1, hj2, hj3]; ring
      dsimp only [E4, E1, Q, P]; rw [Finset.sum_add_distrib, Finset.sum_comm, hpair]
      simp_rw [hsite, Finset.sum_add_distrib]; ring
    have hQ_even : ∀ (k : ι × Fin 4) (w : ι × Fin 4 → ℝ), Q (Function.update w k (-w k)) = Q w := fun ⟨i₀, b₀⟩ w => by
      dsimp only [Q]; refine Finset.sum_congr rfl fun i _ => ?_
      have hsq : ∀ b : Fin 4, (Function.update w (i₀, b₀) (-w (i₀, b₀)) (i, b)) ^ 2 = (w (i, b)) ^ 2 := fun b => by
        by_cases h : (i, b) = (i₀, b₀)
        · rw [h, Function.update_self, neg_sq]
        · rw [Function.update_of_ne h]
      have h4 : ∀ b : Fin 4, (Function.update w (i₀, b₀) (-w (i₀, b₀)) (i, b)) ^ 4 = (w (i, b)) ^ 4 := fun b => by
        by_cases h : (i, b) = (i₀, b₀)
        · rw [h, Function.update_self]; ring
        · rw [Function.update_of_ne h]
      rw [h4 0, h4 1, h4 2, h4 3, hsq 0, hsq 1, hsq 2, hsq 3]
    let bDom : ℝ := |a| + ∑ i : ι, couplingRowSum J i
    have hQP_dom : ∀ w : ι × Fin 4 → ℝ, Q w + |P w| ≤
        ∑ p : ι × Fin 4, (-(lam_s / 4) * (w p) ^ 4 + bDom * (w p) ^ 2) := fun w => by
      have hP_le : |P w| ≤ (∑ i : ι, couplingRowSum J i * ((w (i, 0)) ^ 2 + (w (i, 1)) ^ 2 + (w (i, 2)) ^ 2 + (w (i, 3)) ^ 2)) +
          ∑ i : ι, lam_s * ((w (i, 0)) ^ 2 * (w (i, 1)) ^ 2 + (w (i, 0)) ^ 2 * (w (i, 2)) ^ 2 +
            (w (i, 0)) ^ 2 * (w (i, 3)) ^ 2 + (w (i, 1)) ^ 2 * (w (i, 2)) ^ 2 +
            (w (i, 1)) ^ 2 * (w (i, 3)) ^ 2 + (w (i, 2)) ^ 2 * (w (i, 3)) ^ 2) := by
        dsimp only [P]; refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
        · refine ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun b _ => abs_pairEnergy_le J (fun i => w (i, b)))).trans_eq ?_
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Fin.sum_univ_four]; ring
        · refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
          rw [abs_mul, abs_of_pos (by positivity : 0 < 6 * lam_s)]
          nlinarith [had4_cross_le (w (i, 0)) (w (i, 1)) (w (i, 2)) (w (i, 3))]
      have hrhs : ∑ p : ι × Fin 4, (-(lam_s / 4) * (w p) ^ 4 + bDom * (w p) ^ 2) =
          ∑ i : ι, (-(lam_s / 4) * ((w (i, 0)) ^ 4 + (w (i, 1)) ^ 4 + (w (i, 2)) ^ 4 + (w (i, 3)) ^ 4) +
            bDom * ((w (i, 0)) ^ 2 + (w (i, 1)) ^ 2 + (w (i, 2)) ^ 2 + (w (i, 3)) ^ 2)) := by
        rw [Fintype.sum_prod_type]; refine Finset.sum_congr rfl fun i _ => ?_; rw [Fin.sum_univ_four]; ring
      rw [hrhs]; refine (add_le_add le_rfl hP_le).trans ?_
      dsimp only [Q]; rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have hcr : couplingRowSum J i ≤ ∑ j : ι, couplingRowSum J j :=
        Finset.single_le_sum (fun j _ => by
          unfold couplingRowSum; exact div_nonneg (Finset.sum_nonneg fun _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num))
          (Finset.mem_univ i)
      have hsq_nn : 0 ≤ (w (i, 0)) ^ 2 + (w (i, 1)) ^ 2 + (w (i, 2)) ^ 2 + (w (i, 3)) ^ 2 := by positivity
      have hcross_nn : 0 ≤ (w (i, 0)) ^ 2 * (w (i, 1)) ^ 2 + (w (i, 0)) ^ 2 * (w (i, 2)) ^ 2 +
          (w (i, 0)) ^ 2 * (w (i, 3)) ^ 2 + (w (i, 1)) ^ 2 * (w (i, 2)) ^ 2 +
          (w (i, 1)) ^ 2 * (w (i, 3)) ^ 2 + (w (i, 2)) ^ 2 * (w (i, 3)) ^ 2 := by positivity
      dsimp only [bDom]; nlinarith [neg_le_abs a]
    have hPM_const : ∀ (c : ℝ), 0 ≤ c → IsPosMono (κ := ι × Fin 4) (fun _ => c) := fun c hc => by
      simpa using isPosMono_single (κ := ι × Fin 4) c 0 hc
    have hPM_coord : ∀ p : ι × Fin 4, IsPosMono (fun w : ι × Fin 4 → ℝ => w p) := fun p => by
      simpa [Pi.single_apply] using isPosMono_single 1 (Pi.single p 1) zero_le_one
    have hPM_P : IsPosMono P :=
      isPosMono_add (isPosMono_sum (γ := Fin 4) Finset.univ (fun b w => ∑ i : ι, ∑ j : ι, J i j * w (i, b) * w (j, b)) fun b _ =>
          isPosMono_sum (γ := ι) Finset.univ (fun i w => ∑ j : ι, J i j * w (i, b) * w (j, b)) fun i _ =>
          isPosMono_sum (γ := ι) Finset.univ (fun j w => J i j * w (i, b) * w (j, b)) fun j _ =>
            isPosMono_mul (isPosMono_mul (hPM_const (J i j) (hJ i j)) (hPM_coord (i, b))) (hPM_coord (j, b)))
        (isPosMono_sum (γ := ι) Finset.univ (fun i w => (6 * lam_s) * (w (i, 0) * w (i, 1) * w (i, 2) * w (i, 3))) fun i _ =>
          isPosMono_mul (hPM_const (6 * lam_s) (by positivity))
            (isPosMono_mul (isPosMono_mul (isPosMono_mul (hPM_coord (i, 0)) (hPM_coord (i, 1))) (hPM_coord (i, 2))) (hPM_coord (i, 3))))
    have hPM_pow : ∀ n : ℕ, IsPosMono (fun w => (P w) ^ n / (Nat.factorial n : ℝ)) := fun n => by
      have hpow : ∀ k : ℕ, IsPosMono (fun w => (P w) ^ k) := fun k => by
        induction k with | zero => simpa using hPM_const 1 zero_le_one | succ r ih => simpa [pow_succ] using isPosMono_mul ih hPM_P
      simpa [div_eq_mul_inv] using isPosMono_mul (hpow n) (hPM_const ((Nat.factorial n : ℝ))⁻¹ (by positivity))
    have hPM_int : ∀ {F}, IsPosMono F → 0 ≤ ∫ w : ι × Fin 4 → ℝ, F w * Real.exp (Q w) := by
      rintro F ⟨L, hL, hE⟩
      have hQ_le : ∀ w : ι × Fin 4 → ℝ, Q w ≤ ∑ p : ι × Fin 4, (-(lam_s / 4) * (w p) ^ 4 + bDom * (w p) ^ 2) := fun w =>
        (le_add_of_nonneg_right (abs_nonneg (P w))).trans (hQP_dom w)
      have hterm_int : ∀ (t : ℝ × (ι × Fin 4 → ℕ)),
          Integrable (fun w : ι × Fin 4 → ℝ => (t.1 * ∏ p, (w p) ^ (t.2 p)) * Real.exp (Q w)) volume := fun t => by
        refine ((integrable_pi_quartic_poly (by positivity : 0 < lam_s / 4) bDom t.2).const_mul |t.1|).mono'
          (by dsimp only [Q]; fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun w => ?_)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, Finset.abs_prod, abs_of_pos (Real.exp_pos _), mul_assoc]
        simp_rw [abs_pow]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (hQ_le w))
          (Finset.prod_nonneg fun _ _ => by positivity)) (abs_nonneg _)
      have hrew : (fun w => F w * Real.exp (Q w)) = fun w =>
          (L.map fun t => (t.1 * ∏ p, (w p) ^ (t.2 p)) * Real.exp (Q w)).sum := funext fun w => by
        rw [hE w]; clear hL hE
        induction L with | nil => simp | cons a l ih => simp only [List.map_cons, List.sum_cons, add_mul, ih]
      rw [hrew]; clear hE hrew
      induction L with
      | nil => simp
      | cons t l ih =>
        simp only [List.map_cons, List.sum_cons]
        have hl_int : Integrable (fun w => (l.map fun s => (s.1 * ∏ p, (w p) ^ (s.2 p)) * Real.exp (Q w)).sum) volume := by
          clear hL ih
          induction l with | nil => simp | cons s m ihm => simp only [List.map_cons, List.sum_cons]; exact (hterm_int s).add ihm
        rw [integral_add (hterm_int t) hl_int]
        have ht_nn : 0 ≤ ∫ w, (t.1 * ∏ p, (w p) ^ (t.2 p)) * Real.exp (Q w) := by
          rw [show (fun w => (t.1 * ∏ p, (w p) ^ (t.2 p)) * Real.exp (Q w)) =
              fun w => t.1 * ((∏ p, (w p) ^ (t.2 p)) * Real.exp (Q w)) from funext fun _ => by ring, integral_const_mul]
          exact mul_nonneg (hL t List.mem_cons_self) (integral_volume_pi_even_monomial_nonneg hQ_even t.2)
        exact add_nonneg ht_nn (ih fun s hs => hL s (List.mem_cons_of_mem t hs))
    let M : (ι × Fin 4 → ℝ) → ℝ := fun w => w (i₁, 0) * w (i₂, 1) * w (i₃, 2) * w (i₄, 3)
    let αM : ι × Fin 4 → ℕ := Pi.single (i₁, 0) 1 + Pi.single (i₂, 1) 1 + Pi.single (i₃, 2) 1 + Pi.single (i₄, 3) 1
    have hM_abs : ∀ w : ι × Fin 4 → ℝ, |M w| = ∏ p : ι × Fin 4, |w p| ^ (αM p) := fun w => by
      dsimp only [M, αM]; simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, abs_mul]
      have hs : ∀ q : ι × Fin 4, ∏ p : ι × Fin 4, |w p| ^ (Pi.single q (1 : ℕ) p) = |w q| := fun q => by
        rw [Finset.prod_eq_single q (fun p _ hp => by simp [Pi.single_eq_of_ne hp]) (by simp)]; simp
      rw [hs, hs, hs, hs]
    have hlim : Tendsto (fun N : ℕ => ∫ w : ι × Fin 4 → ℝ,
        M w * (∑ n ∈ Finset.range N, (P w) ^ n / (Nat.factorial n : ℝ)) * Real.exp (Q w)) atTop (nhds I4) := by
      refine tendsto_integral_of_dominated_convergence
        (fun w => (∏ p : ι × Fin 4, |w p| ^ (αM p)) * Real.exp (∑ p : ι × Fin 4, (-(lam_s / 4) * (w p) ^ 4 + bDom * (w p) ^ 2)))
        (fun N => (by dsimp only [M, P, Q]; fun_prop : Continuous _).aestronglyMeasurable)
        (integrable_pi_quartic_poly (by positivity : 0 < lam_s / 4) bDom αM)
        (fun N => Eventually.of_forall fun w => ?_) (Eventually.of_forall fun w => ?_)
      · rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), hM_abs w, mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun _ _ => by positivity)
        have hsum_le : |∑ n ∈ Finset.range N, (P w) ^ n / (Nat.factorial n : ℝ)| ≤ Real.exp |P w| :=
          (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun n _ => by
            rw [abs_div, abs_pow, abs_of_pos (by positivity : (0 : ℝ) < (Nat.factorial n : ℝ))]).trans
            (Real.sum_le_exp_of_nonneg (abs_nonneg _) N))
        exact (mul_le_mul_of_nonneg_right hsum_le (Real.exp_pos _).le).trans
          (by rw [← Real.exp_add, add_comm]; exact Real.exp_le_exp.mpr (hQP_dom w))
      · have ht : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range N, (P w) ^ n / (Nat.factorial n : ℝ)) atTop (nhds (Real.exp (P w))) := by
          simpa [Real.exp_eq_exp_ℝ] using (NormedSpace.expSeries_div_hasSum_exp (P w)).tendsto_sum_nat
        simpa [M, hE4_eq w, add_comm (Q w) (P w), Real.exp_add, mul_assoc] using (ht.const_mul (M w)).mul_const (Real.exp (Q w))
    refine ge_of_tendsto hlim (Eventually.of_forall fun N => hPM_int (isPosMono_mul
      (isPosMono_mul (isPosMono_mul (isPosMono_mul (hPM_coord (i₁, 0)) (hPM_coord (i₂, 1))) (hPM_coord (i₃, 2))) (hPM_coord (i₄, 3)))
      (isPosMono_sum (Finset.range N) (fun n w => (P w) ^ n / (Nat.factorial n : ℝ)) fun n _ => hPM_pow n)))
  have hI4_x : I4 = ∫ x : ι × Fin 4 → ℝ,
      (had4Block *ᵥ x) (i₁, 0) * (had4Block *ᵥ x) (i₂, 1) * (had4Block *ᵥ x) (i₃, 2) * (had4Block *ᵥ x) (i₄, 3) *
        Real.exp (E4 x) := by
    have hdet : (had4Block (ι := ι)).det ≠ 0 := by
      intro h0; have := had4Block_det_abs (ι := ι); rw [h0, abs_zero] at this; norm_num at this
    let hadEquiv : (ι × Fin 4 → ℝ) ≃ᵐ (ι × Fin 4 → ℝ) :=
      { toFun := fun w => had4Block *ᵥ w, invFun := fun w => had4Block *ᵥ w
        left_inv := fun w => by dsimp only; rw [Matrix.mulVec_mulVec, had4Block_mul_self, Matrix.one_mulVec]
        right_inv := fun w => by dsimp only; rw [Matrix.mulVec_mulVec, had4Block_mul_self, Matrix.one_mulVec]
        measurable_toFun := (LinearMap.continuous_on_pi (Matrix.toLin' (had4Block (ι := ι)))).measurable
        measurable_invFun := (LinearMap.continuous_on_pi (Matrix.toLin' (had4Block (ι := ι)))).measurable }
    have hmp : MeasurePreserving hadEquiv volume volume :=
      ⟨hadEquiv.measurable, by
        change Measure.map (Matrix.toLin' (had4Block (ι := ι))) volume = volume
        rw [Real.map_matrix_volume_pi_eq_smul_volume_pi hdet, abs_inv, had4Block_det_abs, inv_one, ENNReal.ofReal_one, one_smul]⟩
    rw [← hmp.integral_comp hadEquiv.measurableEmbedding (fun x : ι × Fin 4 → ℝ =>
      (had4Block *ᵥ x) (i₁, 0) * (had4Block *ᵥ x) (i₂, 1) * (had4Block *ᵥ x) (i₃, 2) * (had4Block *ᵥ x) (i₄, 3) * Real.exp (E4 x))]
    refine integral_congr_ae (Eventually.of_forall fun w => ?_)
    have hinv : had4Block *ᵥ (hadEquiv w) = w := by
      change had4Block *ᵥ (had4Block *ᵥ w) = w; rw [Matrix.mulVec_mulVec, had4Block_mul_self, Matrix.one_mulVec]
    dsimp only; rw [hinv]; rfl
  have he4_mp := measurePreserving_copyEquiv ι
  have hcopy_prod : ∀ (g : Fin 4 → (ι → ℝ) → ℝ),
      ∫ x : ι × Fin 4 → ℝ, (∏ r : Fin 4, g r (fun i => x (i, r))) * Real.exp (E4 x) =
        ∏ r : Fin 4, ∫ y : ι → ℝ, g r y * Real.exp (E1 y) := fun g => by
    have hpt : ∀ x : ι × Fin 4 → ℝ, (∏ r : Fin 4, g r (fun i => x (i, r))) * Real.exp (E4 x) =
        ∏ r : Fin 4, (g r (copyEquiv ι x r) * Real.exp (E1 (copyEquiv ι x r))) := fun x => by
      dsimp only [copyEquiv, E4]; rw [Real.exp_sum, ← Finset.prod_mul_distrib]; rfl
    simp_rw [hpt]
    rw [he4_mp.integral_comp (copyEquiv ι).measurableEmbedding (fun y : Fin 4 → ι → ℝ => ∏ r : Fin 4, (g r (y r) * Real.exp (E1 (y r))))]
    exact integral_fintype_prod_eq_prod (E := fun _ : Fin 4 => ι → ℝ) (μ := fun _ : Fin 4 => (volume : Measure (ι → ℝ)))
      (f := fun r y => g r y * Real.exp (E1 y))
  have hodd1 : ∀ i₀ : ι, ∫ y : ι → ℝ, y i₀ * Real.exp (E1 y) = 0 := fun i₀ => by
    let negEquiv : (ι → ℝ) ≃ᵐ (ι → ℝ) :=
      { toFun := fun y => -y, invFun := fun y => -y, left_inv := neg_neg, right_inv := neg_neg,
        measurable_toFun := measurable_neg, measurable_invFun := measurable_neg }
    have hmp_neg : MeasurePreserving negEquiv (volume : Measure (ι → ℝ)) volume :=
      MeasureTheory.measurePreserving_pi _ _ fun _ => Measure.measurePreserving_neg volume
    have hE1_neg : ∀ y : ι → ℝ, E1 (-y) = E1 y := fun y => by
      unfold E1 pairEnergy; congr 1
      · refine Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring
      · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by simp only [Pi.neg_apply]; ring
    have hneg := hmp_neg.integral_comp negEquiv.measurableEmbedding (fun y : ι → ℝ => y i₀ * Real.exp (E1 y))
    change ∫ y : ι → ℝ, (-y) i₀ * Real.exp (E1 (-y)) = _ at hneg
    simp_rw [Pi.neg_apply, hE1_neg, neg_mul] at hneg; rw [integral_neg] at hneg; linarith
  have hint_copies : ∀ (r₁ r₂ r₃ r₄ : Fin 4),
      Integrable (fun x : ι × Fin 4 → ℝ => x (i₁, r₁) * x (i₂, r₂) * x (i₃, r₃) * x (i₄, r₄) * Real.exp (E4 x)) volume := fun r₁ r₂ r₃ r₄ => by
    let α : Fin 4 → ι → ℕ := fun r =>
      (if r = r₁ then Pi.single i₁ 1 else 0) + (if r = r₂ then Pi.single i₂ 1 else 0) +
      (if r = r₃ then Pi.single i₃ 1 else 0) + (if r = r₄ then Pi.single i₄ 1 else 0)
    have hpi_int : Integrable (fun y : Fin 4 → ι → ℝ => ∏ r : Fin 4, (∏ i : ι, |y r i| ^ (α r i)) * Real.exp (E1 (y r)))
        (Measure.pi fun _ : Fin 4 => (volume : Measure (ι → ℝ))) :=
      Integrable.fintype_prod fun r => hE1_int_poly (α r)
    refine ((he4_mp.integrable_comp_emb (copyEquiv ι).measurableEmbedding).mpr hpi_int).mono'
      (by dsimp only [E4, E1, pairEnergy]; fun_prop : Continuous _).aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
    change |x (i₁, r₁)| * |x (i₂, r₂)| * |x (i₃, r₃)| * |x (i₄, r₄)| * Real.exp (E4 x) ≤
      ∏ r : Fin 4, (∏ i : ι, |x (i, r)| ^ (α r i)) * Real.exp (E1 (fun i => x (i, r)))
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    have h1 : ∀ (r₀ : Fin 4) (i₀ : ι), ∏ r : Fin 4, ∏ i : ι, |x (i, r)| ^ ((if r = r₀ then Pi.single i₀ (1 : ℕ) else 0) i) = |x (i₀, r₀)| := fun r₀ i₀ => by
      rw [Finset.prod_eq_single r₀ (fun r _ hr => by simp [hr]) (by simp), if_pos rfl,
        Finset.prod_eq_single i₀ (fun i _ hi => by simp [Pi.single_eq_of_ne hi]) (by simp)]; simp
    dsimp only [α, E4]; simp only [Pi.add_apply, pow_add, Finset.prod_mul_distrib, h1]; exact le_rfl
  set S4 := ∫ y : ι → ℝ, y i₁ * y i₂ * y i₃ * y i₄ * Real.exp (E1 y)
  set S12 := ∫ y : ι → ℝ, y i₁ * y i₂ * Real.exp (E1 y)
  set S34 := ∫ y : ι → ℝ, y i₃ * y i₄ * Real.exp (E1 y)
  set S13 := ∫ y : ι → ℝ, y i₁ * y i₃ * Real.exp (E1 y)
  set S24 := ∫ y : ι → ℝ, y i₂ * y i₄ * Real.exp (E1 y)
  set S14 := ∫ y : ι → ℝ, y i₁ * y i₄ * Real.exp (E1 y)
  set S23 := ∫ y : ι → ℝ, y i₂ * y i₃ * Real.exp (E1 y)
  have hterm_val : ∀ r₁ r₂ r₃ r₄ : Fin 4,
      ∫ x : ι × Fin 4 → ℝ, x (i₁, r₁) * x (i₂, r₂) * x (i₃, r₃) * x (i₄, r₄) * Real.exp (E4 x) =
      (if r₁ = r₂ ∧ r₁ = r₃ ∧ r₁ = r₄ then S4 * Z ^ 3 else 0) +
      (if r₁ = r₂ ∧ r₃ = r₄ ∧ r₁ ≠ r₃ then S12 * S34 * Z ^ 2 else 0) +
      (if r₁ = r₃ ∧ r₂ = r₄ ∧ r₁ ≠ r₂ then S13 * S24 * Z ^ 2 else 0) +
      (if r₁ = r₄ ∧ r₂ = r₃ ∧ r₁ ≠ r₂ then S14 * S23 * Z ^ 2 else 0) := fun r₁ r₂ r₃ r₄ => by
    let g : Fin 4 → (ι → ℝ) → ℝ := fun r y =>
      (if r = r₁ then y i₁ else 1) * (if r = r₂ then y i₂ else 1) *
      (if r = r₃ then y i₃ else 1) * (if r = r₄ then y i₄ else 1)
    have hprod_eq : ∀ x : ι × Fin 4 → ℝ, x (i₁, r₁) * x (i₂, r₂) * x (i₃, r₃) * x (i₄, r₄) = ∏ r : Fin 4, g r (fun i => x (i, r)) := fun x => by
      dsimp only [g]; simp only [Finset.prod_mul_distrib, Finset.prod_ite_eq', Finset.mem_univ, ↓reduceIte]
    simp_rw [hprod_eq]; rw [hcopy_prod g]
    have hprod_Z : ∀ s : Finset (Fin 4), (∀ r ∈ s, r ≠ r₁ ∧ r ≠ r₂ ∧ r ≠ r₃ ∧ r ≠ r₄) →
        ∏ r ∈ s, ∫ y : ι → ℝ, g r y * Real.exp (E1 y) = Z ^ s.card := fun s hs => by
      calc ∏ r ∈ s, ∫ y : ι → ℝ, g r y * Real.exp (E1 y) = ∏ _r ∈ s, Z :=
            Finset.prod_congr rfl fun r hr => by simp [g, (hs r hr).1, (hs r hr).2.1, (hs r hr).2.2.1, (hs r hr).2.2.2, Z]
        _ = Z ^ s.card := Finset.prod_const Z
    have hpair_prod : ∀ {a b : Fin 4}, a ≠ b → (∀ r, r ≠ a → r ≠ b → r ≠ r₁ ∧ r ≠ r₂ ∧ r ≠ r₃ ∧ r ≠ r₄) →
        ∏ r : Fin 4, ∫ y : ι → ℝ, g r y * Real.exp (E1 y) =
          (∫ y, g a y * Real.exp (E1 y)) * (∫ y, g b y * Real.exp (E1 y)) * Z ^ 2 := fun {a b} hab hrest => by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ a),
        ← Finset.mul_prod_erase (Finset.univ.erase a) _ (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
        hprod_Z _ (fun r hr => hrest r (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hr)) (Finset.ne_of_mem_erase hr)),
        Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ b⟩),
        Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]; ring
    by_cases h1234 : r₁ = r₂ ∧ r₁ = r₃ ∧ r₁ = r₄
    · rcases h1234 with ⟨rfl, rfl, rfl⟩
      simp only [true_and, ne_eq, not_true_eq_false, and_false, ↓reduceIte, add_zero]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₁),
        hprod_Z _ (fun r hr => ⟨Finset.ne_of_mem_erase hr, Finset.ne_of_mem_erase hr, Finset.ne_of_mem_erase hr, Finset.ne_of_mem_erase hr⟩),
        Finset.card_erase_of_mem (Finset.mem_univ r₁), Finset.card_univ, Fintype.card_fin]; simp [g, S4]
    · by_cases h12_34 : r₁ = r₂ ∧ r₃ = r₄ ∧ r₁ ≠ r₃
      · rcases h12_34 with ⟨rfl, rfl, hne⟩
        simp only [hne, false_and, and_false, ↓reduceIte, zero_add, add_zero, true_and, ne_eq, not_false_eq_true]
        rw [hpair_prod hne (fun r h1 h2 => ⟨h1, h1, h2, h2⟩)]; simp [g, hne, hne.symm, S12, S34]
      · by_cases h13_24 : r₁ = r₃ ∧ r₂ = r₄ ∧ r₁ ≠ r₂
        · rcases h13_24 with ⟨rfl, rfl, hne⟩
          simp only [hne, false_and, and_false, ↓reduceIte, zero_add, add_zero, true_and, ne_eq, not_false_eq_true]
          rw [hpair_prod hne (fun r h1 h2 => ⟨h1, h2, h1, h2⟩)]; simp [g, hne, hne.symm, S13, S24]
        · by_cases h14_23 : r₁ = r₄ ∧ r₂ = r₃ ∧ r₁ ≠ r₂
          · rcases h14_23 with ⟨rfl, rfl, hne⟩
            simp only [hne, false_and, and_false, ↓reduceIte, zero_add, true_and, ne_eq, not_false_eq_true]
            rw [hpair_prod hne (fun r h1 h2 => ⟨h1, h2, h2, h1⟩)]; simp [g, hne, hne.symm, S14, S23]
          · simp only [h1234, h12_34, h13_24, h14_23, ↓reduceIte, add_zero]
            have hzero : ∃ r : Fin 4, ∫ y : ι → ℝ, g r y * Real.exp (E1 y) = 0 := by
              by_cases e12 : r₁ = r₂
              · subst e12
                by_cases e13 : r₁ = r₃
                · subst e13; exact ⟨r₄, by have hne4 : r₁ ≠ r₄ := fun h => h1234 ⟨rfl, rfl, h⟩; simp [g, Ne.symm hne4, hodd1]⟩
                · exact ⟨r₃, by have hne34 : r₃ ≠ r₄ := fun h => h12_34 ⟨rfl, h, e13⟩; simp [g, Ne.symm e13, hne34, hodd1]⟩
              · by_cases e13 : r₁ = r₃
                · subst e13; have hne24 : r₂ ≠ r₄ := fun h => h13_24 ⟨rfl, h, e12⟩
                  exact ⟨r₂, by simp [g, Ne.symm e12, hne24, hodd1]⟩
                · by_cases e14 : r₁ = r₄
                  · subst e14; have hne23 : r₂ ≠ r₃ := fun h => h14_23 ⟨rfl, h, e12⟩
                    exact ⟨r₂, by simp [g, Ne.symm e12, hne23, hodd1]⟩
                  · exact ⟨r₁, by simp [g, e12, e13, e14, hodd1]⟩
            obtain ⟨r₀, hr₀⟩ := hzero; exact Finset.prod_eq_zero (Finset.mem_univ r₀) hr₀
  have hI4_expand : I4 = (1 / 4 : ℝ) * Z ^ 2 * (S12 * S34 + S13 * S24 + S14 * S23 - S4 * Z) := by
    rw [hI4_x]
    have hpt_exp : ∀ x : ι × Fin 4 → ℝ,
        (had4Block *ᵥ x) (i₁, 0) * (had4Block *ᵥ x) (i₂, 1) * (had4Block *ᵥ x) (i₃, 2) * (had4Block *ᵥ x) (i₄, 3) * Real.exp (E4 x) =
        ∑ r : Fin 4 × Fin 4 × Fin 4 × Fin 4,
          (had4Mat 0 r.1 * had4Mat 1 r.2.1 * had4Mat 2 r.2.2.1 * had4Mat 3 r.2.2.2) *
            (x (i₁, r.1) * x (i₂, r.2.1) * x (i₃, r.2.2.1) * x (i₄, r.2.2.2) * Real.exp (E4 x)) := fun x => by
      have hmul4 : ∀ (a b c d : Fin 4 → ℝ) (e : ℝ),
          (∑ r₁, a r₁) * (∑ r₂, b r₂) * (∑ r₃, c r₃) * (∑ r₄, d r₄) * e =
            ∑ r₁, ∑ r₂, ∑ r₃, ∑ r₄, a r₁ * b r₂ * c r₃ * d r₄ * e := fun a b c d e => by
        symm
        calc ∑ r₁, ∑ r₂, ∑ r₃, ∑ r₄, a r₁ * b r₂ * c r₃ * d r₄ * e
            = ∑ r₁, ∑ r₂, ∑ r₃, (a r₁ * b r₂ * c r₃) * ((∑ r₄, d r₄) * e) :=
              Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => Finset.sum_congr rfl fun r₃ _ => by
                rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ r₁, ∑ r₂, (a r₁ * b r₂) * ((∑ r₃, c r₃) * ((∑ r₄, d r₄) * e)) :=
              Finset.sum_congr rfl fun r₁ _ => Finset.sum_congr rfl fun r₂ _ => by
                conv_rhs => rw [Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ => by ring
          _ = ∑ r₁, a r₁ * ((∑ r₂, b r₂) * ((∑ r₃, c r₃) * ((∑ r₄, d r₄) * e))) :=
              Finset.sum_congr rfl fun r₁ _ => by
                conv_rhs => rw [Finset.sum_mul, Finset.mul_sum]
                exact Finset.sum_congr rfl fun _ _ => by ring
          _ = _ := by rw [← Finset.sum_mul]; ring
      rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, had4Block_mulVec_apply]
      rw [hmul4]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    simp_rw [hpt_exp]
    rw [integral_finsetSum Finset.univ fun r _ => (hint_copies r.1 r.2.1 r.2.2.1 r.2.2.2).const_mul _]
    simp_rw [integral_const_mul, hterm_val, mul_add, Finset.sum_add_distrib]
    rw [had4_sum_diag, had4_sum_pair12, had4_sum_pair13, had4_sum_pair14]; ring
  have hnum_nonpos : S4 * Z - S12 * S34 - S13 * S24 - S14 * S23 ≤ 0 := by
    have hZ2_pos : 0 < (1 / 4 : ℝ) * Z ^ 2 := by positivity
    nlinarith [hI4_nonneg, hI4_expand]
  rw [hμ_eq_vol (fun x => x i₁ * x i₂ * x i₃ * x i₄), hμ_eq_vol (fun x => x i₁ * x i₂),
    hμ_eq_vol (fun x => x i₃ * x i₄), hμ_eq_vol (fun x => x i₁ * x i₃), hμ_eq_vol (fun x => x i₂ * x i₄),
    hμ_eq_vol (fun x => x i₁ * x i₄), hμ_eq_vol (fun x => x i₂ * x i₃)]
  have hrew : Z⁻¹ * S4 - (Z⁻¹ * S12) * (Z⁻¹ * S34) - (Z⁻¹ * S13) * (Z⁻¹ * S24) - (Z⁻¹ * S14) * (Z⁻¹ * S23) =
      (Z ^ 2)⁻¹ * (S4 * Z - S12 * S34 - S13 * S24 - S14 * S23) := by field_simp [hZ_pos.ne']
  rw [hrew]
  exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (sq_nonneg Z)) hnum_nonpos

end

end SymmetryPhysics.QFT2D.Phi42D
