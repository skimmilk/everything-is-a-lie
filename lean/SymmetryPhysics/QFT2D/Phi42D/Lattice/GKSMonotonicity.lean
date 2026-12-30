/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.Lattice.GKSSecond
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Ferromagnetic Coupling Monotonicity, Infinite-Volume Convergence, and 2-Site `φ⁴` Checks

Derives the principal consequences of the Griffiths–Kelly–Sherman inequalities (`gks1_nonneg` in
`GKSBase`, `gks2_cov_nonneg` in `GKSSecond`):

1. **Ferromagnetic Coupling Monotonicity (`gks_monotone_in_J`):** Differentiating
   `t ↦ ⟨x^α⟩_{(1 - t) J₀ + t J₁}` along `t ∈ [0, 1]` for `0 ≤ J₀ ≤ J₁` expresses the derivative
   as a nonnegative sum of GKS-II covariances, proving `⟨x^α⟩_{J₀} ≤ ⟨x^α⟩_{J₁}` for every
   multi-index `α : ι → ℕ`.
2. **Finite-Volume Box Monotonicity (`ferroMoment_monotone_volume`):** Enlarging a finite volume
   `Λ₁ ⊆ Λ₂` with free (decoupled) boundary conditions monotonically increases every correlation
   function supported in `Λ₁`.
3. **Full-Sequence Infinite-Volume Convergence (`tendsto_of_monotone_bdd_schwinger`):** Any
   increasing sequence of ferromagnetic volumes `Λ_0 ⊆ Λ_1 ⊆ ⋯` with uniform upper moment bounds
   converges along the full sequence `atTop` (not merely a subsequence) to a unique nonnegative
   infinite-volume Schwinger limit.
4. **Concrete 2-Site `φ⁴` Sanity Checks (`twoSite_phi4_corr_zero`, `twoSite_phi4_corr_pos`,
   `twoSite_phi4_corr_monotone`, `twoSite_phi4_gks2_witness`):** verifies strict positivity
   `0 < ⟨x₀ x₁⟩` for `J₀₁ > 0`, vanishing at `J₀₁ = 0`, and monotonicity in `J₀₁` for an explicit
   2-site `φ⁴` ferromagnetic system.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Ferromagnetic Coupling Monotonicity (`gks_monotone_in_J`) -/

/-- **Ferromagnetic Coupling Monotonicity (`gks_monotone_in_J`):**
for ferromagnetic couplings `0 ≤ J₀ ≤ J₁`, even single-site probability measures `ν_i` satisfying
`FerroIntegrable ν J₁`, and every multi-index `α : ι → ℕ`,
`⟨x^α⟩_{J₀} ≤ ⟨x^α⟩_{J₁}`. -/
theorem gks_monotone_in_J {ι : Type*} [Fintype ι]
    {ν : ι → Measure ℝ} [∀ i, IsProbabilityMeasure (ν i)]
    (hν_even : ∀ i, (ν i).map Neg.neg = ν i)
    {J₀ J₁ : ι → ι → ℝ} (hJ₀ : ∀ i j, 0 ≤ J₀ i j) (hJle : ∀ i j, J₀ i j ≤ J₁ i j)
    (hν_int : FerroIntegrable ν J₁) (α : ι → ℕ) :
    ferroMoment ν J₀ α ≤ ferroMoment ν J₁ α := by
  classical
  let ΔJ : ι → ι → ℝ := fun i j => J₁ i j - J₀ i j
  let E : ℝ → ℝ := fun t => ferroMoment ν (interpCoupling J₀ J₁ t) α
  have hE_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt E d t := fun t ht => by
    have hJt_nn : ∀ i j, 0 ≤ interpCoupling J₀ J₁ t i j := fun i j =>
      add_nonneg (mul_nonneg (sub_nonneg.mpr ht.2) (hJ₀ i j))
        (mul_nonneg ht.1 ((hJ₀ i j).trans (hJle i j)))
    have hJt_le : ∀ i j, interpCoupling J₀ J₁ t i j ≤ J₁ i j := fun i j => by
      unfold interpCoupling; nlinarith [ht.1, ht.2, hJle i j]
    have hJt_int : FerroIntegrable ν (interpCoupling J₀ J₁ t) :=
      ferroIntegrable_mono (fun i j => by
        rw [abs_of_nonneg (hJt_nn i j), abs_of_nonneg ((hJ₀ i j).trans (hJle i j))]
        exact hJt_le i j) hν_int
    have hZpos : 0 < ferroPartition ν (interpCoupling J₀ J₁ t) := ferroPartition_pos hJt_int
    have hN := hasDerivAt_ferroUnnormExpect_interp hJ₀ hJle hν_int α ht
    have hZ0 := hasDerivAt_ferroUnnormExpect_interp hJ₀ hJle hν_int 0 ht
    have hZ : HasDerivAt (fun s => ferroPartition ν (interpCoupling J₀ J₁ s))
        (∫ x : ι → ℝ, pairEnergy ΔJ x * ferroWeight (interpCoupling J₀ J₁ t) x ∂(Measure.pi ν)) t := by
      simpa only [ferroUnnormExpect, ferroPartition, monomial_zero, one_mul] using hZ0
    have hQ := (hZ.inv hZpos.ne').mul hN
    let Zt := ferroPartition ν (interpCoupling J₀ J₁ t)
    let Nt := ferroUnnormExpect ν (interpCoupling J₀ J₁ t) (monomial α)
    let N' := ∫ x : ι → ℝ, monomial α x * pairEnergy ΔJ x * ferroWeight (interpCoupling J₀ J₁ t) x ∂(Measure.pi ν)
    let Z' := ∫ x : ι → ℝ, pairEnergy ΔJ x * ferroWeight (interpCoupling J₀ J₁ t) x ∂(Measure.pi ν)
    have hEq_E : E =ᶠ[𝓝 t] fun s =>
        (ferroPartition ν (interpCoupling J₀ J₁ s))⁻¹ *
          ferroUnnormExpect ν (interpCoupling J₀ J₁ s) (monomial α) := by
      obtain ⟨δ, hδ, hν_dom⟩ := exists_dom_radius hν_int
      filter_upwards [Metric.ball_mem_nhds t hδ] with s hs
      have hs_int : FerroIntegrable ν (interpCoupling J₀ J₁ s) :=
        ferroIntegrable_mono (fun i j => by
          have h1 := abs_interpCoupling_le hJ₀ hJle hδ ht hs i j
          simpa [abs_mul, abs_of_pos (by linarith : 0 < 1 + 2 * δ),
            abs_of_nonneg ((hJ₀ i j).trans (hJle i j))] using h1) hν_dom
      exact integral_ferroMeasure_eq hs_int (monomial α)
    have hEd : HasDerivAt E (Zt⁻¹ * N' - Zt⁻¹ * Nt * (Zt⁻¹ * Z')) t := by
      refine (hQ.congr_of_eventuallyEq hEq_E).congr_deriv ?_
      dsimp only [Zt, Nt, N', Z', ΔJ, Pi.inv_apply]; ring
    have hN'_eq : N' = ∑ i : ι, ∑ j : ι, ΔJ i j *
        ferroUnnormExpect ν (interpCoupling J₀ J₁ t) (monomial (α + (Pi.single i 1 + Pi.single j 1))) := by
      have hrew : (fun x : ι → ℝ => monomial α x * pairEnergy ΔJ x * ferroWeight (interpCoupling J₀ J₁ t) x) =
          fun x => ∑ i : ι, ∑ j : ι, ΔJ i j *
            (monomial (α + (Pi.single i 1 + Pi.single j 1)) x * ferroWeight (interpCoupling J₀ J₁ t) x) := by
        ext x; unfold pairEnergy; rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← add_assoc, ← monomial_mul_coord_mul_coord α i j x]; ring
      dsimp only [N']
      rw [hrew, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (integrable_monomial_mul_ferroWeight hJt_int _).const_mul _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => (integrable_monomial_mul_ferroWeight hJt_int _).const_mul _]
      refine Finset.sum_congr rfl fun j _ => by rw [integral_const_mul]; rfl
    have hZ'_eq : Z' = ∑ i : ι, ∑ j : ι, ΔJ i j *
        ferroUnnormExpect ν (interpCoupling J₀ J₁ t) (monomial (Pi.single i 1 + Pi.single j 1)) := by
      have hrew : (fun x : ι → ℝ => pairEnergy ΔJ x * ferroWeight (interpCoupling J₀ J₁ t) x) =
          fun x => ∑ i : ι, ∑ j : ι, ΔJ i j *
            (monomial (Pi.single i 1 + Pi.single j 1) x * ferroWeight (interpCoupling J₀ J₁ t) x) := by
        ext x; unfold pairEnergy; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [monomial_add, monomial_single_one, monomial_single_one]; ring
      dsimp only [Z']
      rw [hrew, integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        (integrable_monomial_mul_ferroWeight hJt_int _).const_mul _]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => (integrable_monomial_mul_ferroWeight hJt_int _).const_mul _]
      refine Finset.sum_congr rfl fun j _ => by rw [integral_const_mul]; rfl
    have hcov_eq : Zt⁻¹ * N' - Zt⁻¹ * Nt * (Zt⁻¹ * Z') =
        ∑ i : ι, ∑ j : ι, ΔJ i j *
          (ferroMoment ν (interpCoupling J₀ J₁ t) (α + (Pi.single i 1 + Pi.single j 1)) -
           ferroMoment ν (interpCoupling J₀ J₁ t) α *
             ferroMoment ν (interpCoupling J₀ J₁ t) (Pi.single i 1 + Pi.single j 1)) := by
      rw [hN'_eq, hZ'_eq, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [ferroMoment, integral_ferroMeasure_eq hJt_int, ferroUnnormExpect, Zt, Nt]
      ring
    refine ⟨Zt⁻¹ * N' - Zt⁻¹ * Nt * (Zt⁻¹ * Z'), ?_, hEd⟩
    rw [hcov_eq]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
      mul_nonneg (sub_nonneg.mpr (hJle i j))
        (gks2_cov_nonneg hν_even hJt_nn hJt_int α (Pi.single i 1 + Pi.single j 1))
  have hcont : ContinuousOn E (Set.Icc 0 1) := fun t ht =>
    let ⟨_, _, hd⟩ := hE_deriv t ht
    hd.continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ E (interior (Set.Icc 0 1)) := fun t ht =>
    let ⟨_, _, hd⟩ := hE_deriv t (interior_subset ht)
    hd.differentiableAt.differentiableWithinAt
  have hnn : ∀ t ∈ interior (Set.Icc 0 1), 0 ≤ deriv E t := fun t ht => by
    obtain ⟨d, hd0, hd⟩ := hE_deriv t (interior_subset ht)
    rw [hd.deriv]; exact hd0
  have hmono := monotoneOn_of_deriv_nonneg (convex_Icc (0 : ℝ) 1) hcont hdiff hnn
  have h01 := hmono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have hJ0_eq : interpCoupling J₀ J₁ 0 = J₀ := by ext i j; simp [interpCoupling]
  have hJ1_eq : interpCoupling J₀ J₁ 1 = J₁ := by ext i j; simp [interpCoupling]
  simpa only [E, hJ0_eq, hJ1_eq] using h01

/-! ### 2. Finite-Volume Monotonicity and Full-Sequence Infinite-Volume Convergence -/

/-- Finite-volume multi-index Schwinger moment on a finite subset `Λ : Finset L`. -/
def volumeMoment {L : Type*} (ν : L → Measure ℝ) (J : L → L → ℝ) (Λ : Finset L)
    (α : L → ℕ) : ℝ :=
  ferroMoment (fun i : ↥Λ => ν i.1) (fun i j : ↥Λ => J i.1 j.1) (fun i : ↥Λ => α i.1)

private lemma decoupled_integral_eq {L : Type*} [DecidableEq L]
    {ν : L → Measure ℝ} [∀ x, IsProbabilityMeasure (ν x)]
    {Λ₁ Λ₂ : Finset L} (hsub : Λ₁ ⊆ Λ₂)
    (f : (↥Λ₁ → ℝ) → ℝ) :
    ∫ x : ↥Λ₂ → ℝ, f (fun i => x ⟨i.1, hsub i.2⟩) ∂(Measure.pi fun i : ↥Λ₂ => ν i.1) =
      ∫ y : ↥Λ₁ → ℝ, f y ∂(Measure.pi fun i : ↥Λ₁ => ν i.1) := by
  let p : ↥Λ₂ → Prop := fun i => i.1 ∈ Λ₁
  let eSplit := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : ↥Λ₂ => ℝ) p
  have hmp1 := measurePreserving_piEquivPiSubtypeProd (fun i : ↥Λ₂ => ν i.1) p
  let eSub : ↥Λ₁ ≃ {i : ↥Λ₂ // p i} :=
    ⟨fun i => ⟨⟨i.1, hsub i.2⟩, i.2⟩, fun j => ⟨j.1.1, j.2⟩, fun _ => rfl, fun _ => rfl⟩
  have hmp2 := measurePreserving_piCongrLeft (fun j : {i : ↥Λ₂ // p i} => ν j.1.1) eSub
  let F₁ : ({i : ↥Λ₂ // p i} → ℝ) → ℝ := fun z => f (fun i => z (eSub i))
  have h1 : ∫ x : ↥Λ₂ → ℝ, f (fun i => x ⟨i.1, hsub i.2⟩) ∂(Measure.pi fun i : ↥Λ₂ => ν i.1) =
      ∫ q : ({i : ↥Λ₂ // p i} → ℝ) × ({i : ↥Λ₂ // ¬p i} → ℝ), F₁ q.1 * (1 : ℝ)
        ∂((Measure.pi fun j : {i : ↥Λ₂ // p i} => ν j.1.1).prod
          (Measure.pi fun j : {i : ↥Λ₂ // ¬p i} => ν j.1.1)) := by
    rw [← hmp1.symm.integral_comp']
    refine integral_congr_ae (Eventually.of_forall fun q => ?_)
    dsimp only [F₁]; rw [mul_one]; congr 1; funext i
    change eSplit.symm q ⟨i.1, hsub i.2⟩ = q.1 ⟨⟨i.1, hsub i.2⟩, i.2⟩
    simp [eSplit, MeasurableEquiv.piEquivPiSubtypeProd, Equiv.piEquivPiSubtypeProd_symm_apply, p, i.2]
  rw [h1, integral_prod_mul (f := F₁) (g := fun _ : ({i : ↥Λ₂ // ¬p i} → ℝ) => (1 : ℝ))]
  simp only [integral_const, probReal_univ, smul_eq_mul, mul_one]
  rw [← hmp2.integral_comp']
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  dsimp only [F₁]; congr 1

/-- **Finite-Volume Box Monotonicity (`ferroMoment_monotone_volume`):**
for ferromagnetic couplings `J ≥ 0`, even single-site probability measures `ν`, and volumes
`Λ₁ ⊆ Λ₂`, every multi-index correlation `α` supported in `Λ₁` increases monotonically from `Λ₁`
to `Λ₂`. -/
theorem ferroMoment_monotone_volume {L : Type*} [DecidableEq L]
    {ν : L → Measure ℝ} [∀ x, IsProbabilityMeasure (ν x)]
    (hν_even : ∀ x, (ν x).map Neg.neg = ν x)
    {J : L → L → ℝ} (hJ : ∀ x y, 0 ≤ J x y)
    {Λ₁ Λ₂ : Finset L} (hsub : Λ₁ ⊆ Λ₂)
    (hν_int : FerroIntegrable (fun i : ↥Λ₂ => ν i.1) (fun i j : ↥Λ₂ => J i.1 j.1))
    {α : L → ℕ} (hα : ∀ x ∉ Λ₁, α x = 0) :
    volumeMoment ν J Λ₁ α ≤ volumeMoment ν J Λ₂ α := by
  let ν₂ : ↥Λ₂ → Measure ℝ := fun i => ν i.1
  let J₂ : ↥Λ₂ → ↥Λ₂ → ℝ := fun i j => J i.1 j.1
  let J_res : ↥Λ₂ → ↥Λ₂ → ℝ := fun i j => if i.1 ∈ Λ₁ ∧ j.1 ∈ Λ₁ then J i.1 j.1 else 0
  have hJres_nn : ∀ i j, 0 ≤ J_res i j := fun i j => by
    dsimp only [J_res]; split_ifs <;> [exact hJ i.1 j.1; exact le_rfl]
  have hJres_le : ∀ i j, J_res i j ≤ J₂ i j := fun i j => by
    dsimp only [J_res, J₂]; split_ifs <;> [exact le_rfl; exact hJ i.1 j.1]
  have hmono := gks_monotone_in_J (ν := ν₂) (fun i => hν_even i.1) hJres_nn hJres_le hν_int
    (fun i : ↥Λ₂ => α i.1)
  have hJres_int : FerroIntegrable ν₂ J_res :=
    ferroIntegrable_mono (fun i j => by
      rw [abs_of_nonneg (hJres_nn i j), abs_of_nonneg (hJ i.1 j.1)]
      exact hJres_le i j) hν_int
  have hν₁_int : FerroIntegrable (fun i : ↥Λ₁ => ν i.1) (fun i j : ↥Λ₁ => J i.1 j.1) := by
    intro i
    obtain ⟨c, hc, hint⟩ := hν_int ⟨i.1, hsub i.2⟩
    refine ⟨c, lt_of_le_of_lt ?_ hc, hint⟩
    unfold couplingRowSum
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    have hsum1 := Finset.sum_coe_sort Λ₁ (fun j => |J i.1 j| + |J j i.1|)
    have hsum2 := Finset.sum_coe_sort Λ₂ (fun j => |J i.1 j| + |J j i.1|)
    rw [hsum1, hsum2]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => add_nonneg (abs_nonneg _) (abs_nonneg _)
  have hE_eq : ∀ x : ↥Λ₂ → ℝ, pairEnergy J_res x =
      pairEnergy (fun i j : ↥Λ₁ => J i.1 j.1) (fun i => x ⟨i.1, hsub i.2⟩) := fun x => by
    unfold pairEnergy
    have h1 : ∀ i : ↥Λ₂, ∑ j : ↥Λ₂, J_res i j * x i * x j =
        if hi : i.1 ∈ Λ₁ then ∑ j : ↥Λ₁, J i.1 j.1 * x i * x ⟨j.1, hsub j.2⟩ else 0 := fun i => by
      by_cases hi : i.1 ∈ Λ₁
      · rw [dif_pos hi]
        let f_j : L → ℝ := fun b => if hb : b ∈ Λ₁ then J i.1 b * x i * x ⟨b, hsub hb⟩ else 0
        have hL : ∑ j : ↥Λ₂, J_res i j * x i * x j = ∑ b ∈ Λ₂, f_j b := by
          rw [← Finset.sum_coe_sort Λ₂ f_j]
          refine Finset.sum_congr rfl fun j _ => ?_
          dsimp only [J_res, f_j]; by_cases hj : j.1 ∈ Λ₁ <;> simp [hi, hj]
        have hR : ∑ j : ↥Λ₁, J i.1 j.1 * x i * x ⟨j.1, hsub j.2⟩ = ∑ b ∈ Λ₁, f_j b := by
          rw [← Finset.sum_coe_sort Λ₁ f_j]
          refine Finset.sum_congr rfl fun j _ => by simp [f_j, j.2]
        rw [hL, hR]
        exact (Finset.sum_subset hsub fun b _ hb => by simp [f_j, hb]).symm
      · rw [dif_neg hi]
        exact Finset.sum_eq_zero fun j _ => by simp [J_res, hi]
    simp_rw [h1]
    let g : L → ℝ := fun a =>
      if ha : a ∈ Λ₁ then ∑ j : ↥Λ₁, J a j.1 * x ⟨a, hsub ha⟩ * x ⟨j.1, hsub j.2⟩ else 0
    have hL : ∑ i : ↥Λ₂, (if hi : i.1 ∈ Λ₁ then ∑ j : ↥Λ₁, J i.1 j.1 * x i * x ⟨j.1, hsub j.2⟩ else 0) =
        ∑ a ∈ Λ₂, g a := by
      rw [← Finset.sum_coe_sort Λ₂ g]
    have hR : ∑ i : ↥Λ₁, ∑ j : ↥Λ₁, J i.1 j.1 * x ⟨i.1, hsub i.2⟩ * x ⟨j.1, hsub j.2⟩ =
        ∑ a ∈ Λ₁, g a := by
      rw [← Finset.sum_coe_sort Λ₁ g]
      refine Finset.sum_congr rfl fun i _ => by simp [g, i.2]
    rw [hL, hR]
    exact (Finset.sum_subset hsub fun a _ ha => by simp [g, ha]).symm
  have hM_eq : ∀ x : ↥Λ₂ → ℝ, monomial (fun i : ↥Λ₂ => α i.1) x =
      monomial (fun i : ↥Λ₁ => α i.1) (fun i => x ⟨i.1, hsub i.2⟩) := fun x => by
    unfold monomial
    let g : L → ℝ := fun a => if ha : a ∈ Λ₁ then (x ⟨a, hsub ha⟩) ^ (α a) else 1
    have hL : ∏ i : ↥Λ₂, (x i) ^ (α i.1) = ∏ a ∈ Λ₂, g a := by
      rw [← Finset.prod_coe_sort Λ₂ g]
      refine Finset.prod_congr rfl fun i _ => ?_
      dsimp only [g]; split_ifs with hi
      · rfl
      · rw [hα i.1 hi, pow_zero]
    have hR : ∏ i : ↥Λ₁, (x ⟨i.1, hsub i.2⟩) ^ (α i.1) = ∏ a ∈ Λ₁, g a := by
      rw [← Finset.prod_coe_sort Λ₁ g]
      refine Finset.prod_congr rfl fun i _ => by simp [g, i.2]
    rw [hL, hR]
    exact (Finset.prod_subset hsub fun a _ ha => by simp [g, ha]).symm
  have hZ_eq : ferroPartition ν₂ J_res =
      ferroPartition (fun i : ↥Λ₁ => ν i.1) (fun i j : ↥Λ₁ => J i.1 j.1) := by
    unfold ferroPartition ferroWeight
    simp_rw [hE_eq]
    exact decoupled_integral_eq hsub (fun y => Real.exp (pairEnergy (fun i j : ↥Λ₁ => J i.1 j.1) y))
  have hN_eq : ferroUnnormExpect ν₂ J_res (monomial (fun i : ↥Λ₂ => α i.1)) =
      ferroUnnormExpect (fun i : ↥Λ₁ => ν i.1) (fun i j : ↥Λ₁ => J i.1 j.1) (monomial (fun i : ↥Λ₁ => α i.1)) := by
    unfold ferroUnnormExpect ferroWeight
    simp_rw [hM_eq, hE_eq]
    exact decoupled_integral_eq hsub
      (fun y => monomial (fun i : ↥Λ₁ => α i.1) y * Real.exp (pairEnergy (fun i j : ↥Λ₁ => J i.1 j.1) y))
  have hdec : ferroMoment ν₂ J_res (fun i : ↥Λ₂ => α i.1) = volumeMoment ν J Λ₁ α := by
    rw [ferroMoment, volumeMoment, ferroMoment, integral_ferroMeasure_eq hJres_int,
      integral_ferroMeasure_eq hν₁_int]
    change (ferroPartition ν₂ J_res)⁻¹ * ferroUnnormExpect ν₂ J_res (monomial (fun i : ↥Λ₂ => α i.1)) = _
    rw [hZ_eq, hN_eq]; rfl
  rwa [hdec] at hmono

/-- **Full-Sequence Infinite-Volume Monotone Convergence (`tendsto_of_monotone_bdd_schwinger`):**
for any increasing exhaustion `Λ : ℕ → Finset L` (`Monotone Λ`), ferromagnetic couplings `J ≥ 0`,
even single-site probability measures `ν`, and any multi-index `α : L → ℕ` supported in `Λ k₀`
with a uniform upper bound `M`, the finite-volume Schwinger moments `volumeMoment ν J (Λ k) α`
converge along the **full** sequence `k → ∞` (not merely a subsequence) to a unique limit
`S ∈ [0, M]`. -/
theorem tendsto_of_monotone_bdd_schwinger {L : Type*} [DecidableEq L]
    {ν : L → Measure ℝ} [∀ x, IsProbabilityMeasure (ν x)]
    (hν_even : ∀ x, (ν x).map Neg.neg = ν x)
    {J : L → L → ℝ} (hJ : ∀ x y, 0 ≤ J x y)
    {Λ : ℕ → Finset L} (hΛ : Monotone Λ)
    (hν_int : ∀ k : ℕ, FerroIntegrable (fun i : ↥(Λ k) => ν i.1) (fun i j : ↥(Λ k) => J i.1 j.1))
    {α : L → ℕ} {k₀ : ℕ} (hα : ∀ x ∉ Λ k₀, α x = 0)
    {M : ℝ} (hM : ∀ k : ℕ, k₀ ≤ k → volumeMoment ν J (Λ k) α ≤ M) :
    ∃! S : ℝ, Tendsto (fun k : ℕ => volumeMoment ν J (Λ k) α) atTop (nhds S) ∧
      0 ≤ S ∧ S ≤ M ∧ ∀ k : ℕ, k₀ ≤ k → volumeMoment ν J (Λ k) α ≤ S := by
  let g : ℕ → ℝ := fun n => volumeMoment ν J (Λ (k₀ + n)) α
  have hg_mono : Monotone g := fun m n hmn => by
    have hα_m : ∀ x ∉ Λ (k₀ + m), α x = 0 := fun x hx =>
      hα x fun hx0 => hx (hΛ (Nat.le_add_right k₀ m) hx0)
    exact ferroMoment_monotone_volume hν_even hJ (hΛ (Nat.add_le_add_left hmn k₀))
      (hν_int (k₀ + n)) hα_m
  have hg_bdd : BddAbove (Set.range g) := ⟨M, fun y hy => by
    obtain ⟨n, rfl⟩ := hy; exact hM (k₀ + n) (Nat.le_add_right k₀ n)⟩
  have hlim_g : Tendsto g atTop (nhds (⨆ n : ℕ, g n)) := tendsto_atTop_ciSup hg_mono hg_bdd
  have hlim : Tendsto (fun k : ℕ => volumeMoment ν J (Λ k) α) atTop (nhds (⨆ n : ℕ, g n)) := by
    refine (tendsto_add_atTop_iff_nat k₀).mp ?_
    exact hlim_g.congr fun n => by dsimp only [g]; rw [add_comm]
  have hg0 : 0 ≤ g 0 := by
    dsimp only [g]; rw [Nat.add_zero]
    exact gks1_nonneg (ν := fun i : ↥(Λ k₀) => ν i.1)
      (fun i => hν_even i.1) (fun i j => hJ i.1 j.1) (hν_int k₀) (fun i => α i.1)
  refine ⟨⨆ n : ℕ, g n, ⟨hlim, hg0.trans (le_ciSup hg_bdd 0), ?_, ?_⟩,
    fun S' hS' => tendsto_nhds_unique hS'.1 hlim⟩
  · exact ciSup_le fun n => hM (k₀ + n) (Nat.le_add_right k₀ n)
  · intro k hk
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact le_ciSup hg_bdd n

/-! ### 3. Concrete Non-Vacuous Sanity Checks: 2-Site `φ⁴` Ferromagnetic System -/

/-- Two-site ferromagnetic coupling matrix on `Fin 2` with bond strength `J₀₁` between sites `0`
and `1` (giving `pairEnergy (twoSiteCoupling J₀₁) x = J₀₁ * x 0 * x 1`). -/
def twoSiteCoupling (J₀₁ : ℝ) (i j : Fin 2) : ℝ :=
  if i = 0 ∧ j = 1 then J₀₁ else 0

private lemma pairEnergy_twoSiteCoupling (J₀₁ : ℝ) (x : Fin 2 → ℝ) :
    pairEnergy (twoSiteCoupling J₀₁) x = J₀₁ * x 0 * x 1 := by
  unfold pairEnergy twoSiteCoupling
  simp [Fin.sum_univ_two]

private lemma phi4SiteMeasure_Icc_pos (a : ℝ) {lam : ℝ} (hlam : 0 < lam) :
    0 < phi4SiteMeasure a lam (Set.Icc (1 : ℝ) 2) := by
  rw [phi4SiteMeasure, Measure.smul_apply, withDensity_apply _ measurableSet_Icc, smul_eq_mul]
  refine ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (inv_pos.mpr (phi4SitePartition_pos a hlam))).ne' ?_
  let c : ℝ := Real.exp (-lam * 16 - |a| * 4)
  have hc : 0 < c := Real.exp_pos _
  have hle : ∀ t ∈ Set.Icc (1 : ℝ) 2, ENNReal.ofReal c ≤ ENNReal.ofReal (phi4SiteDensity a lam t) :=
    fun t ht => ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr (by
      have ht2 : t ^ 2 ≤ 4 := by nlinarith [ht.1, ht.2]
      have ht4 : t ^ 4 ≤ 16 := by
        have h0 : 0 ≤ t ^ 2 := sq_nonneg t
        calc t ^ 4 = (t ^ 2) ^ 2 := by ring
          _ ≤ 4 ^ 2 := by nlinarith
          _ = 16 := by norm_num
      have ha : -a * t ^ 2 ≥ -|a| * 4 := by
        have h1 : -|a| ≤ -a := neg_le_neg (le_abs_self a)
        nlinarith [sq_nonneg t, abs_nonneg a]
      nlinarith))
  have hconst : ENNReal.ofReal c * volume (Set.Icc (1 : ℝ) 2) ≤
      ∫⁻ t in Set.Icc (1 : ℝ) 2, ENNReal.ofReal (phi4SiteDensity a lam t) := by
    calc ENNReal.ofReal c * volume (Set.Icc (1 : ℝ) 2)
        = ∫⁻ _t in Set.Icc (1 : ℝ) 2, ENNReal.ofReal c := by rw [setLIntegral_const]
      _ ≤ ∫⁻ t in Set.Icc (1 : ℝ) 2, ENNReal.ofReal (phi4SiteDensity a lam t) :=
          setLIntegral_mono' measurableSet_Icc hle
  have hpos : 0 < ENNReal.ofReal c * volume (Set.Icc (1 : ℝ) 2) := by
    rw [Real.volume_Icc, show (2 : ℝ) - 1 = 1 by norm_num, ENNReal.ofReal_one, mul_one]
    exact ENNReal.ofReal_pos.mpr hc
  exact (hpos.trans_le hconst).ne'

/-- **Sanity check (zero-coupling factorization):** at `J₀₁ = 0`, the 2-site `φ⁴` spin-spin
correlation `⟨x₀ x₁⟩` vanishes identically. -/
theorem twoSite_phi4_corr_zero (a lam : Fin 2 → ℝ) (hlam : ∀ i, 0 < lam i) :
    let ν := fun i : Fin 2 => phi4SiteMeasure (a i) (lam i)
    ferroMoment ν (twoSiteCoupling 0) (fun _ => 1) = 0 := by
  intro ν
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i => isProbabilityMeasure_phi4SiteMeasure (a i) (hlam i)
  have hν_int := ferroIntegrable_phi4 a lam hlam (twoSiteCoupling 0)
  rw [ferroMoment, integral_ferroMeasure_eq hν_int]
  have hw1 : ∀ x : Fin 2 → ℝ, ferroWeight (twoSiteCoupling 0) x = 1 := fun x => by
    rw [ferroWeight, pairEnergy_twoSiteCoupling]; simp
  simp_rw [hw1, mul_one]
  unfold monomial
  rw [integral_fintype_prod_eq_prod (E := fun _ => ℝ) (f := fun _ t => t ^ 1), Fin.prod_univ_two]
  rw [even_measure_integral_pow_eq_zero_of_odd (phi4SiteMeasure_even (a 0) (hlam 0)) odd_one]
  ring

/-- **Sanity check (strict positivity of 2-site `φ⁴` correlation):** for every `J₀₁ > 0` and
every single-site `φ⁴` parameters `lam i > 0`, `0 < ⟨x₀ x₁⟩_{J₀₁}` strictly. -/
theorem twoSite_phi4_corr_pos (a lam : Fin 2 → ℝ) (hlam : ∀ i, 0 < lam i)
    {J₀₁ : ℝ} (hJ₀₁ : 0 < J₀₁) :
    let ν := fun i : Fin 2 => phi4SiteMeasure (a i) (lam i)
    0 < ferroMoment ν (twoSiteCoupling J₀₁) (fun _ => 1) := by
  intro ν
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i => isProbabilityMeasure_phi4SiteMeasure (a i) (hlam i)
  have hν_int := ferroIntegrable_phi4 a lam hlam (twoSiteCoupling J₀₁)
  rw [ferroMoment, integral_ferroMeasure_eq hν_int]
  refine mul_pos (inv_pos.mpr (ferroPartition_pos hν_int)) ?_
  have hmp := measurePreserving_piFinTwo ν
  have h2d : ∫ x : Fin 2 → ℝ, monomial (fun _ => 1) x * ferroWeight (twoSiteCoupling J₀₁) x ∂(Measure.pi ν) =
      ∫ p : ℝ × ℝ, p.1 * p.2 * Real.exp (J₀₁ * p.1 * p.2) ∂((ν 0).prod (ν 1)) := by
    rw [← hmp.integral_comp' (f := MeasurableEquiv.piFinTwo (fun _ => ℝ))
      (g := fun p : ℝ × ℝ => p.1 * p.2 * Real.exp (J₀₁ * p.1 * p.2))]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only [MeasurableEquiv.piFinTwo_apply, monomial, Fin.prod_univ_two, pow_one,
      ferroWeight, pairEnergy_twoSiteCoupling]
  rw [h2d]
  let f : ℝ × ℝ → ℝ := fun p => p.1 * p.2 * Real.exp (J₀₁ * p.1 * p.2)
  have hf_int : Integrable f ((ν 0).prod (ν 1)) := by
    have h := integrable_monomial_mul_ferroWeight hν_int (fun _ => 1)
    rw [← hmp.integrable_comp_emb (MeasurableEquiv.piFinTwo (fun _ => ℝ)).measurableEmbedding]
    refine h.congr (Eventually.of_forall fun x => ?_)
    simp only [Function.comp_apply, MeasurableEquiv.piFinTwo_apply, monomial, Fin.prod_univ_two,
      pow_one, ferroWeight, pairEnergy_twoSiteCoupling, f]
  let eneg : ℝ × ℝ ≃ᵐ ℝ × ℝ := (MeasurableEquiv.neg ℝ).prodCongr (MeasurableEquiv.refl ℝ)
  have hmp_neg : MeasurePreserving eneg ((ν 0).prod (ν 1)) ((ν 0).prod (ν 1)) :=
    (⟨measurable_neg, phi4SiteMeasure_even (a 0) (hlam 0)⟩ : MeasurePreserving Neg.neg (ν 0) (ν 0)).prod
      (MeasurePreserving.id (ν 1))
  have hf_neg_int : Integrable (fun p : ℝ × ℝ => -(p.1 * p.2 * Real.exp (-(J₀₁ * p.1 * p.2))))
      ((ν 0).prod (ν 1)) := by
    have hc := (hmp_neg.integrable_comp_emb eneg.measurableEmbedding).mpr hf_int
    refine hc.congr (Eventually.of_forall fun p => ?_)
    change (-p.1) * p.2 * Real.exp (J₀₁ * (-p.1) * p.2) = _
    rw [show J₀₁ * (-p.1) * p.2 = -(J₀₁ * p.1 * p.2) by ring]; ring
  have hsym : ∫ p : ℝ × ℝ, f p ∂((ν 0).prod (ν 1)) =
      ∫ p : ℝ × ℝ, -(p.1 * p.2 * Real.exp (-(J₀₁ * p.1 * p.2))) ∂((ν 0).prod (ν 1)) := by
    rw [← hmp_neg.integral_comp']
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    change (-p.1) * p.2 * Real.exp (J₀₁ * (-p.1) * p.2) = _
    rw [show J₀₁ * (-p.1) * p.2 = -(J₀₁ * p.1 * p.2) by ring]; ring
  let g : ℝ × ℝ → ℝ := fun p => p.1 * p.2 * (Real.exp (J₀₁ * p.1 * p.2) - Real.exp (-(J₀₁ * p.1 * p.2)))
  have hg_int : Integrable g ((ν 0).prod (ν 1)) :=
    (hf_int.add hf_neg_int).congr (Eventually.of_forall fun p => by dsimp only [Pi.add_apply, f, g]; ring)
  have h2eq : 2 * ∫ p : ℝ × ℝ, f p ∂((ν 0).prod (ν 1)) = ∫ p : ℝ × ℝ, g p ∂((ν 0).prod (ν 1)) := by
    have hadd := integral_add hf_int hf_neg_int
    have hg_eq : (fun p : ℝ × ℝ => f p + -(p.1 * p.2 * Real.exp (-(J₀₁ * p.1 * p.2)))) = g :=
      funext fun p => by dsimp only [f, g]; ring
    rw [hg_eq, ← hsym] at hadd; linarith
  have hg_nn : ∀ p : ℝ × ℝ, 0 ≤ g p := fun p => by
    dsimp only [g]
    rcases le_total 0 (p.1 * p.2) with h | h
    · exact mul_nonneg h (sub_nonneg.mpr (Real.exp_le_exp.mpr (by nlinarith)))
    · exact mul_nonneg_of_nonpos_of_nonpos h (sub_nonpos.mpr (Real.exp_le_exp.mpr (by nlinarith)))
  have hg_pos : 0 < ∫ p : ℝ × ℝ, g p ∂((ν 0).prod (ν 1)) := by
    rw [integral_pos_iff_support_of_nonneg hg_nn hg_int]
    have hsub : Set.Icc (1 : ℝ) 2 ×ˢ Set.Icc (1 : ℝ) 2 ⊆ Function.support g := fun p hp => by
      have hp12 : 0 < p.1 * p.2 := mul_pos (by linarith [hp.1.1]) (by linarith [hp.2.1])
      have hexp : Real.exp (-(J₀₁ * p.1 * p.2)) < Real.exp (J₀₁ * p.1 * p.2) :=
        Real.exp_lt_exp.mpr (by nlinarith)
      exact ne_of_gt (mul_pos hp12 (sub_pos.mpr hexp))
    refine lt_of_lt_of_le ?_ (measure_mono hsub)
    rw [Measure.prod_prod]
    exact ENNReal.mul_pos (phi4SiteMeasure_Icc_pos (a 0) (hlam 0)).ne'
      (phi4SiteMeasure_Icc_pos (a 1) (hlam 1)).ne'
  linarith

/-- **Sanity check (monotonicity in `J₀₁` for the 2-site `φ⁴` system):**
for every `0 ≤ J₁ ≤ J₂` and every multi-index `α : Fin 2 → ℕ`,
`⟨x^α⟩_{J₁} ≤ ⟨x^α⟩_{J₂}`. -/
theorem twoSite_phi4_corr_monotone (a lam : Fin 2 → ℝ) (hlam : ∀ i, 0 < lam i)
    {J₁ J₂ : ℝ} (hJ₁ : 0 ≤ J₁) (hJle : J₁ ≤ J₂) (α : Fin 2 → ℕ) :
    let ν := fun i : Fin 2 => phi4SiteMeasure (a i) (lam i)
    ferroMoment ν (twoSiteCoupling J₁) α ≤ ferroMoment ν (twoSiteCoupling J₂) α := by
  intro ν
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i => isProbabilityMeasure_phi4SiteMeasure (a i) (hlam i)
  refine gks_monotone_in_J (fun i => phi4SiteMeasure_even (a i) (hlam i))
    (fun i j => by unfold twoSiteCoupling; split_ifs <;> [exact hJ₁; exact le_rfl])
    (fun i j => by unfold twoSiteCoupling; split_ifs <;> [exact hJle; exact le_rfl])
    (ferroIntegrable_phi4 a lam hlam (twoSiteCoupling J₂)) α

/-- **Sanity check (GKS-II witness for the 2-site `φ⁴` system):**
for every `0 ≤ J₀₁`, the squared-field covariance `⟨x₀² x₁²⟩ - ⟨x₀²⟩ ⟨x₁²⟩` is nonnegative. -/
theorem twoSite_phi4_gks2_witness (a lam : Fin 2 → ℝ) (hlam : ∀ i, 0 < lam i)
    {J₀₁ : ℝ} (hJ₀₁ : 0 ≤ J₀₁) :
    let ν := fun i : Fin 2 => phi4SiteMeasure (a i) (lam i)
    0 ≤ ferroMoment ν (twoSiteCoupling J₀₁) (Pi.single 0 2 + Pi.single 1 2) -
      ferroMoment ν (twoSiteCoupling J₀₁) (Pi.single 0 2) *
      ferroMoment ν (twoSiteCoupling J₀₁) (Pi.single 1 2) := by
  intro ν
  have : ∀ i, IsProbabilityMeasure (ν i) := fun i => isProbabilityMeasure_phi4SiteMeasure (a i) (hlam i)
  exact gks2_cov_nonneg (fun i => phi4SiteMeasure_even (a i) (hlam i))
    (fun i j => by unfold twoSiteCoupling; split_ifs <;> [exact hJ₀₁; exact le_rfl])
    (ferroIntegrable_phi4 a lam hlam (twoSiteCoupling J₀₁)) (Pi.single 0 2) (Pi.single 1 2)

end

end SymmetryPhysics.QFT2D.Phi42D
