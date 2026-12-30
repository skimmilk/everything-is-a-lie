/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.Lattice.GKSBase
import SymmetryPhysics.QFT2D.Phi42D.Lattice.Lebowitz

/-!
# 4-Copy Hadamard Algebra and Measure-Theoretic Helpers for Multi-Site Lebowitz

Provides the involutive orthogonal `4 × 4` Hadamard transform `had4Mat` / `had4Block`, exact
4-copy monomial contraction identities, positive-monomial cone `IsPosMono`, and product-measure
Lebesgue density helpers used to prove the multi-site ferromagnetic `φ⁴` Lebowitz inequality.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-- Involutive symmetric orthogonal `4 × 4` Hadamard matrix `(1/2) H₄`. -/
def had4Mat : Matrix (Fin 4) (Fin 4) ℝ :=
  (1 / 2 : ℝ) • ![![1, 1, 1, -1], ![1, 1, -1, 1], ![1, -1, 1, 1], ![-1, 1, 1, 1]]

lemma had4Mat_eval (a b : Fin 4) :
    had4Mat a b = (1 / 2 : ℝ) * (![![1, 1, 1, -1], ![1, 1, -1, 1], ![1, -1, 1, 1], ![-1, 1, 1, 1]] a b) := rfl

lemma had4Mat_mul_self : had4Mat * had4Mat = 1 := by
  ext a b; fin_cases a <;> fin_cases b <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, had4Mat_eval] <;> norm_num

/-- Site-diagonal block `4 × 4` Hadamard matrix on `ι × Fin 4`. -/
def had4Block {ι : Type*} [Fintype ι] [DecidableEq ι] :
    Matrix (ι × Fin 4) (ι × Fin 4) ℝ :=
  Matrix.of fun p q => if p.1 = q.1 then had4Mat p.2 q.2 else 0

lemma had4Block_mul_self {ι : Type*} [Fintype ι] [DecidableEq ι] :
    had4Block (ι := ι) * had4Block = 1 := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, had4Block, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
  by_cases hij : i = j
  · subst hij
    rw [Finset.sum_eq_single i (fun k _ hki => by simp [Ne.symm hki]) (by simp)]
    simp only [↓reduceIte, Prod.mk.injEq, true_and]
    simpa [Matrix.mul_apply, Matrix.one_apply] using congrFun (congrFun had4Mat_mul_self a) b
  · rw [if_neg (fun h => hij (Prod.mk.inj h).1)]
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun c _ => ?_
    by_cases hik : i = k
    · subst hik; simp [hij]
    · simp [hik]

lemma had4Block_det_abs {ι : Type*} [Fintype ι] [DecidableEq ι] :
    |(had4Block (ι := ι)).det| = 1 := by
  have hsq : ((had4Block (ι := ι)).det) ^ 2 = 1 := by
    rw [sq, ← Matrix.det_mul, had4Block_mul_self, Matrix.det_one]
  exact (sq_eq_one_iff.mp (by rw [sq_abs]; exact hsq)).resolve_right
    (by linarith [abs_nonneg (had4Block (ι := ι)).det])

lemma had4Block_mulVec_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι × Fin 4 → ℝ) (i : ι) (a : Fin 4) :
    (had4Block *ᵥ w) (i, a) = ∑ b : Fin 4, had4Mat a b * w (i, b) := by
  simp only [Matrix.mulVec, dotProduct, had4Block, Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single i (fun k _ hki => by simp [Ne.symm hki]) (by simp)]; simp

lemma had4Block_eval_fin4 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (w : ι × Fin 4 → ℝ) (i : ι) :
    (had4Block *ᵥ w) (i, 0) = (1 / 2 : ℝ) * (w (i, 0) + w (i, 1) + w (i, 2) - w (i, 3)) ∧
    (had4Block *ᵥ w) (i, 1) = (1 / 2 : ℝ) * (w (i, 0) + w (i, 1) - w (i, 2) + w (i, 3)) ∧
    (had4Block *ᵥ w) (i, 2) = (1 / 2 : ℝ) * (w (i, 0) - w (i, 1) + w (i, 2) + w (i, 3)) ∧
    (had4Block *ᵥ w) (i, 3) = (1 / 2 : ℝ) * (-w (i, 0) + w (i, 1) + w (i, 2) + w (i, 3)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (rw [had4Block_mulVec_apply, Fin.sum_univ_four]; simp [had4Mat_eval]; ring)

lemma had4_cross_le (u₀ u₁ u₂ u₃ : ℝ) :
    6 * |u₀ * u₁ * u₂ * u₃| ≤
      u₀ ^ 2 * u₁ ^ 2 + u₀ ^ 2 * u₂ ^ 2 + u₀ ^ 2 * u₃ ^ 2 +
        u₁ ^ 2 * u₂ ^ 2 + u₁ ^ 2 * u₃ ^ 2 + u₂ ^ 2 * u₃ ^ 2 := by
  have hp : ∀ a b c d : ℝ, 2 * |a * b * c * d| ≤ a ^ 2 * b ^ 2 + c ^ 2 * d ^ 2 := fun a b c d => by
    have h := sq_nonneg (|a * b| - |c * d|)
    rw [sub_sq, sq_abs, sq_abs, mul_pow, mul_pow, mul_assoc 2, ← abs_mul,
      show a * b * (c * d) = a * b * c * d by ring] at h; linarith
  have h1 := hp u₀ u₁ u₂ u₃
  have h2 : 2 * |u₀ * u₁ * u₂ * u₃| ≤ u₀ ^ 2 * u₂ ^ 2 + u₁ ^ 2 * u₃ ^ 2 := by
    simpa [show u₀ * u₂ * u₁ * u₃ = u₀ * u₁ * u₂ * u₃ by ring] using hp u₀ u₂ u₁ u₃
  have h3 : 2 * |u₀ * u₁ * u₂ * u₃| ≤ u₀ ^ 2 * u₃ ^ 2 + u₁ ^ 2 * u₂ ^ 2 := by
    simpa [show u₀ * u₃ * u₁ * u₂ = u₀ * u₁ * u₂ * u₃ by ring] using hp u₀ u₃ u₁ u₂
  linarith

lemma integral_volume_pi_even_monomial_nonneg {κ : Type*} [Fintype κ] [DecidableEq κ]
    {Q : (κ → ℝ) → ℝ} (hQ_even : ∀ (k : κ) (w : κ → ℝ), Q (Function.update w k (-w k)) = Q w)
    (α : κ → ℕ) :
    0 ≤ ∫ w : κ → ℝ, (∏ k : κ, (w k) ^ (α k)) * Real.exp (Q w) := by
  by_cases hev : ∀ k : κ, Even (α k)
  · refine integral_nonneg fun w => mul_nonneg ?_ (Real.exp_pos _).le
    exact Finset.prod_nonneg fun k _ => by
      obtain ⟨r, hr⟩ := hev k; rw [hr, ← two_mul, pow_mul]; exact pow_nonneg (sq_nonneg _) r
  · push Not at hev; obtain ⟨k₀, hk₀⟩ := hev
    have hodd : Odd (α k₀) := Nat.not_even_iff_odd.mp hk₀
    have hm_flip : Measurable (fun w : κ → ℝ => Function.update w k₀ (-w k₀)) :=
      measurable_pi_lambda _ fun k => by
        by_cases h : k = k₀
        · subst h
          have heq : (fun w : κ → ℝ => Function.update w k (-w k) k) = fun w => -w k :=
            funext fun w => Function.update_self k (-w k) w
          rw [heq]; exact (measurable_pi_apply (X := fun _ : κ => ℝ) k).neg
        · have heq : (fun w : κ → ℝ => Function.update w k₀ (-w k₀) k) = fun w => w k :=
            funext fun w => Function.update_of_ne h (-w k₀) w
          rw [heq]; exact measurable_pi_apply (X := fun _ : κ => ℝ) k
    let flipEquiv : (κ → ℝ) ≃ᵐ (κ → ℝ) :=
      { toFun := fun w => Function.update w k₀ (-w k₀), invFun := fun w => Function.update w k₀ (-w k₀)
        left_inv := fun w => funext fun k => by by_cases h : k = k₀ <;> simp [h]
        right_inv := fun w => funext fun k => by by_cases h : k = k₀ <;> simp [h]
        measurable_toFun := hm_flip, measurable_invFun := hm_flip }
    have hmp : MeasurePreserving flipEquiv (volume : Measure (κ → ℝ)) volume := by
      have h1 : ∀ k : κ, MeasurePreserving (fun t : ℝ => if k = k₀ then -t else t) volume volume := fun k => by
        by_cases hk : k = k₀
        · subst hk; simpa using Measure.measurePreserving_neg (volume : Measure ℝ)
        · simp only [hk, ↓reduceIte]; exact MeasurePreserving.id volume
      have hpi := MeasureTheory.measurePreserving_pi _ _ h1
      have heq : (fun w : κ → ℝ => fun k => if k = k₀ then -w k else w k) = flipEquiv := funext fun w => funext fun k => by
        by_cases hk : k = k₀
        · subst hk; simp [flipEquiv]
        · simp [flipEquiv, hk]
      exact heq ▸ hpi
    have hneg : ∀ w : κ → ℝ, (∏ k : κ, (flipEquiv w k) ^ (α k)) * Real.exp (Q (flipEquiv w)) =
        -((∏ k : κ, (w k) ^ (α k)) * Real.exp (Q w)) := fun w => by
      rw [show flipEquiv w = Function.update w k₀ (-w k₀) from rfl, hQ_even k₀ w]
      have hprod : ∏ k : κ, (Function.update w k₀ (-w k₀) k) ^ (α k) = -(∏ k : κ, (w k) ^ (α k)) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k₀),
          ← Finset.mul_prod_erase Finset.univ (fun k => (w k) ^ (α k)) (Finset.mem_univ k₀),
          Function.update_self, hodd.neg_pow]
        have hrest : ∏ k ∈ Finset.univ.erase k₀, (Function.update w k₀ (-w k₀) k) ^ (α k) =
            ∏ k ∈ Finset.univ.erase k₀, (w k) ^ (α k) :=
          Finset.prod_congr rfl fun k hk => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
        rw [hrest]; ring
      rw [hprod]; ring
    have heq := hmp.integral_comp flipEquiv.measurableEmbedding (fun w : κ → ℝ => (∏ k : κ, (w k) ^ (α k)) * Real.exp (Q w))
    simp_rw [hneg] at heq; rw [integral_neg] at heq; linarith

lemma integrable_pi_quartic_poly {κ : Type*} [Fintype κ] {c : ℝ} (hc : 0 < c) (b : ℝ)
    (α : κ → ℕ) :
    Integrable (fun w : κ → ℝ => (∏ k : κ, |w k| ^ (α k)) * Real.exp (∑ k : κ, (-c * (w k) ^ 4 + b * (w k) ^ 2)))
      (volume : Measure (κ → ℝ)) := by
  have h1d : ∀ k : κ, Integrable (fun t : ℝ => |t| ^ (α k) * Real.exp (-c * t ^ 4 + b * t ^ 2)) volume := fun k => by
    obtain ⟨C, _, hC⟩ := pow_mul_exp_quartic_le hc b (α k)
    refine ((integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1)).const_mul C).mono'
      (by fun_prop : Continuous _).aestronglyMeasurable (Eventually.of_forall fun t => ?_)
    have := hC t; rw [abs_mul, abs_pow, abs_of_pos (Real.exp_pos _)] at this
    simpa [Real.norm_eq_abs, abs_mul, abs_pow, abs_of_pos (Real.exp_pos _), one_mul] using this
  exact (Integrable.fintype_prod (μ := fun _ : κ => (volume : Measure ℝ))
    (f := fun k t => |t| ^ (α k) * Real.exp (-c * t ^ 4 + b * t ^ 2)) h1d).congr
    (Eventually.of_forall fun w => by dsimp only; rw [Finset.prod_mul_distrib, Real.exp_sum])

/-- Measurable equivalence regrouping `ι × Fin 4 → ℝ` into 4 copies `Fin 4 → ι → ℝ`. -/
def copyEquiv (ι : Type*) : (ι × Fin 4 → ℝ) ≃ᵐ (Fin 4 → ι → ℝ) where
  toFun := fun x r i => x (i, r)
  invFun := fun y p => y p.2 p.1
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl
  measurable_toFun := measurable_pi_lambda _ fun r => measurable_pi_lambda _ fun i => measurable_pi_apply (i, r)
  measurable_invFun := measurable_pi_lambda _ fun p => (measurable_pi_apply p.1).comp (measurable_pi_apply p.2)

lemma measurePreserving_copyEquiv (ι : Type*) [Fintype ι] :
    MeasurePreserving (copyEquiv ι) (volume : Measure (ι × Fin 4 → ℝ))
      (Measure.pi fun _ : Fin 4 => (volume : Measure (ι → ℝ))) := by
  have hsymm : Measure.map (copyEquiv ι).symm (Measure.pi fun _ : Fin 4 => (volume : Measure (ι → ℝ))) =
      (volume : Measure (ι × Fin 4 → ℝ)) := by
    symm; refine Measure.pi_eq fun t ht => ?_
    rw [Measure.map_apply (copyEquiv ι).symm.measurable (MeasurableSet.univ_pi ht)]
    have hpre : (copyEquiv ι).symm ⁻¹' Set.univ.pi t =
        Set.univ.pi fun r : Fin 4 => Set.univ.pi fun i : ι => t (i, r) := by
      ext y; simp only [Set.mem_preimage, Set.mem_univ_pi, copyEquiv, Prod.forall]
      exact ⟨fun h r i => h i r, fun h i r => h r i⟩
    rw [hpre, Measure.pi_pi]
    have hvol : ∀ r : Fin 4, (volume : Measure (ι → ℝ)) (Set.univ.pi fun i : ι => t (i, r)) =
        ∏ i : ι, (volume : Measure ℝ) (t (i, r)) := fun r =>
      Measure.pi_pi (fun _ : ι => (volume : Measure ℝ)) (fun i => t (i, r))
    simp_rw [hvol]; rw [Fintype.prod_prod_type, Finset.prod_comm]
  refine ⟨(copyEquiv ι).measurable, ?_⟩
  rw [← hsymm, Measure.map_map (copyEquiv ι).measurable (copyEquiv ι).symm.measurable,
    show (copyEquiv ι) ∘ (copyEquiv ι).symm = id from funext fun _ => rfl, Measure.map_id]

lemma measure_pi_withDensity_ofReal_local {ι : Type*} [Fintype ι] (g : ι → ℝ → ℝ)
    (hg_nn : ∀ i t, 0 ≤ g i t) (hg_int : ∀ i, Integrable (g i) volume)
    [∀ i, SigmaFinite ((volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (g i t)))] :
    Measure.pi (fun i : ι => (volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (g i t))) =
      (volume : Measure (ι → ℝ)).withDensity (fun x => ENNReal.ofReal (∏ i : ι, g i (x i))) := by
  refine Measure.pi_eq (μ := fun i : ι => (volume : Measure ℝ).withDensity (fun t => ENNReal.ofReal (g i t))) fun s hs => ?_
  have hgi : ∀ i, Integrable ((s i).indicator (g i)) volume := fun i => (hg_int i).indicator (hs i)
  have hind : (Set.univ.pi s).indicator (fun x : ι → ℝ => ∏ i : ι, g i (x i)) =
      fun x => ∏ i : ι, (s i).indicator (g i) (x i) := funext fun x => by
    by_cases hx : x ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hx]; exact Finset.prod_congr rfl fun i _ => (Set.indicator_of_mem (hx i (Set.mem_univ i)) _).symm
    · rw [Set.indicator_of_notMem hx]; simp only [Set.mem_univ_pi, not_forall] at hx; obtain ⟨i₀, hi₀⟩ := hx
      exact (Finset.prod_eq_zero (Finset.mem_univ i₀) (Set.indicator_of_notMem hi₀ _)).symm
  have hprod_int : Integrable (fun x : ι → ℝ => ∏ i : ι, (s i).indicator (g i) (x i)) volume := Integrable.fintype_prod hgi
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs),
    show (Set.univ.pi s).indicator (fun x => ENNReal.ofReal (∏ i, g i (x i))) =
      fun x => ENNReal.ofReal (∏ i, (s i).indicator (g i) (x i)) from funext fun x => by
        rw [← congrFun hind x]; by_cases hx : x ∈ Set.univ.pi s <;> simp [hx],
    ← ofReal_integral_eq_lintegral_ofReal hprod_int (Eventually.of_forall fun x =>
      Finset.prod_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => hg_nn i _) _),
    integral_fintype_prod_volume_eq_prod, ENNReal.ofReal_prod_of_nonneg (fun i _ =>
      integral_nonneg fun t => Set.indicator_nonneg (fun _ _ => hg_nn i _) _)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [withDensity_apply _ (hs i), ← lintegral_indicator (hs i),
    show (s i).indicator (fun t => ENNReal.ofReal (g i t)) =
      fun t => ENNReal.ofReal ((s i).indicator (g i) t) from funext fun t => by by_cases ht : t ∈ s i <;> simp [ht],
    ← ofReal_integral_eq_lintegral_ofReal (hgi i) (Eventually.of_forall fun t => Set.indicator_nonneg (fun _ _ => hg_nn i _) _)]

lemma had4_coeff_sums :
    (∑ r : Fin 4, had4Mat 0 r * had4Mat 1 r * had4Mat 2 r * had4Mat 3 r = -(1 / 4 : ℝ)) ∧
    (∑ r₁ : Fin 4, ∑ r₃ ∈ Finset.univ.erase r₁, had4Mat 0 r₁ * had4Mat 1 r₁ * had4Mat 2 r₃ * had4Mat 3 r₃ = (1 / 4 : ℝ)) ∧
    (∑ r₁ : Fin 4, ∑ r₂ ∈ Finset.univ.erase r₁, had4Mat 0 r₁ * had4Mat 1 r₂ * had4Mat 2 r₁ * had4Mat 3 r₂ = (1 / 4 : ℝ)) ∧
    (∑ r₁ : Fin 4, ∑ r₂ ∈ Finset.univ.erase r₁, had4Mat 0 r₁ * had4Mat 1 r₂ * had4Mat 2 r₂ * had4Mat 3 r₁ = (1 / 4 : ℝ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp [Fin.sum_univ_four, Finset.sum_erase_eq_sub, had4Mat_eval]; norm_num)

lemma had4_sum_diag (c : ℝ) :
    ∑ r : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      had4Mat 0 r.1 * had4Mat 1 r.2.1 * had4Mat 2 r.2.2.1 * had4Mat 3 r.2.2.2 *
        (if r.1 = r.2.1 ∧ r.1 = r.2.2.1 ∧ r.1 = r.2.2.2 then c else 0) = -(1 / 4 : ℝ) * c := by
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, mul_ite, mul_zero]
  have hinner : ∀ r₁ : Fin 4, ∑ r₂ : Fin 4, ∑ r₃ : Fin 4, ∑ r₄ : Fin 4,
      (if r₁ = r₂ ∧ r₁ = r₃ ∧ r₁ = r₄ then had4Mat 0 r₁ * had4Mat 1 r₂ * had4Mat 2 r₃ * had4Mat 3 r₄ * c else 0) =
      (had4Mat 0 r₁ * had4Mat 1 r₁ * had4Mat 2 r₁ * had4Mat 3 r₁) * c := fun r₁ => by
    rw [Finset.sum_eq_single r₁ (fun r₂ _ h => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => if_neg fun ⟨h1, _⟩ => h h1.symm) (by simp),
      Finset.sum_eq_single r₁ (fun r₃ _ h => Finset.sum_eq_zero fun _ _ => if_neg fun ⟨_, h1, _⟩ => h h1.symm) (by simp),
      Finset.sum_eq_single r₁ (fun r₄ _ h => if_neg fun ⟨_, _, h1⟩ => h h1.symm) (by simp),
      if_pos ⟨rfl, rfl, rfl⟩]
  simp_rw [hinner, ← Finset.sum_mul, had4_coeff_sums.1]

lemma had4_sum_pair12 (c : ℝ) :
    ∑ r : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      had4Mat 0 r.1 * had4Mat 1 r.2.1 * had4Mat 2 r.2.2.1 * had4Mat 3 r.2.2.2 *
        (if r.1 = r.2.1 ∧ r.2.2.1 = r.2.2.2 ∧ r.1 ≠ r.2.2.1 then c else 0) = (1 / 4 : ℝ) * c := by
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, mul_ite, mul_zero]
  have hinner : ∀ r₁ : Fin 4, ∑ r₂ : Fin 4, ∑ r₃ : Fin 4, ∑ r₄ : Fin 4,
      (if r₁ = r₂ ∧ r₃ = r₄ ∧ r₁ ≠ r₃ then had4Mat 0 r₁ * had4Mat 1 r₂ * had4Mat 2 r₃ * had4Mat 3 r₄ * c else 0) =
      (∑ r₃ ∈ Finset.univ.erase r₁, had4Mat 0 r₁ * had4Mat 1 r₁ * had4Mat 2 r₃ * had4Mat 3 r₃) * c := fun r₁ => by
    rw [Finset.sum_eq_single r₁ (fun r₂ _ h => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => if_neg fun ⟨h1, _⟩ => h h1.symm) (by simp),
      Finset.sum_mul, ← Finset.sum_subset (Finset.erase_subset r₁ Finset.univ)
        (fun r₃ _ hr₃ => Finset.sum_eq_zero fun _ _ => if_neg fun ⟨_, _, hne⟩ => hne (by simpa using hr₃ : r₃ = r₁).symm)]
    refine Finset.sum_congr rfl fun r₃ hr₃ => ?_
    rw [Finset.sum_eq_single r₃ (fun r₄ _ h => if_neg fun ⟨_, h1, _⟩ => h h1.symm) (by simp),
      if_pos ⟨rfl, rfl, Ne.symm (Finset.ne_of_mem_erase hr₃)⟩]
  simp_rw [hinner, ← Finset.sum_mul, had4_coeff_sums.2.1]

lemma had4_sum_pair13 (c : ℝ) :
    ∑ r : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      had4Mat 0 r.1 * had4Mat 1 r.2.1 * had4Mat 2 r.2.2.1 * had4Mat 3 r.2.2.2 *
        (if r.1 = r.2.2.1 ∧ r.2.1 = r.2.2.2 ∧ r.1 ≠ r.2.1 then c else 0) = (1 / 4 : ℝ) * c := by
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, mul_ite, mul_zero]
  have hinner : ∀ r₁ : Fin 4, ∑ r₂ : Fin 4, ∑ r₃ : Fin 4, ∑ r₄ : Fin 4,
      (if r₁ = r₃ ∧ r₂ = r₄ ∧ r₁ ≠ r₂ then had4Mat 0 r₁ * had4Mat 1 r₂ * had4Mat 2 r₃ * had4Mat 3 r₄ * c else 0) =
      (∑ r₂ ∈ Finset.univ.erase r₁, had4Mat 0 r₁ * had4Mat 1 r₂ * had4Mat 2 r₁ * had4Mat 3 r₂) * c := fun r₁ => by
    rw [Finset.sum_mul, ← Finset.sum_subset (Finset.erase_subset r₁ Finset.univ)
      (fun r₂ _ hr₂ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => if_neg fun ⟨_, _, hne⟩ => hne (by simpa using hr₂ : r₂ = r₁).symm)]
    refine Finset.sum_congr rfl fun r₂ hr₂ => ?_
    rw [Finset.sum_eq_single r₁ (fun r₃ _ h => Finset.sum_eq_zero fun _ _ => if_neg fun ⟨h1, _⟩ => h h1.symm) (by simp),
      Finset.sum_eq_single r₂ (fun r₄ _ h => if_neg fun ⟨_, h1, _⟩ => h h1.symm) (by simp),
      if_pos ⟨rfl, rfl, Ne.symm (Finset.ne_of_mem_erase hr₂)⟩]
  simp_rw [hinner, ← Finset.sum_mul, had4_coeff_sums.2.2.1]

lemma had4_sum_pair14 (c : ℝ) :
    ∑ r : Fin 4 × Fin 4 × Fin 4 × Fin 4,
      had4Mat 0 r.1 * had4Mat 1 r.2.1 * had4Mat 2 r.2.2.1 * had4Mat 3 r.2.2.2 *
        (if r.1 = r.2.2.2 ∧ r.2.1 = r.2.2.1 ∧ r.1 ≠ r.2.1 then c else 0) = (1 / 4 : ℝ) * c := by
  rw [Fintype.sum_prod_type]; simp_rw [Fintype.sum_prod_type, mul_ite, mul_zero]
  have hinner : ∀ r₁ : Fin 4, ∑ r₂ : Fin 4, ∑ r₃ : Fin 4, ∑ r₄ : Fin 4,
      (if r₁ = r₄ ∧ r₂ = r₃ ∧ r₁ ≠ r₂ then had4Mat 0 r₁ * had4Mat 1 r₂ * had4Mat 2 r₃ * had4Mat 3 r₄ * c else 0) =
      (∑ r₂ ∈ Finset.univ.erase r₁, had4Mat 0 r₁ * had4Mat 1 r₂ * had4Mat 2 r₂ * had4Mat 3 r₁) * c := fun r₁ => by
    rw [Finset.sum_mul, ← Finset.sum_subset (Finset.erase_subset r₁ Finset.univ)
      (fun r₂ _ hr₂ => Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => if_neg fun ⟨_, _, hne⟩ => hne (by simpa using hr₂ : r₂ = r₁).symm)]
    refine Finset.sum_congr rfl fun r₂ hr₂ => ?_
    rw [Finset.sum_eq_single r₂ (fun r₃ _ h => Finset.sum_eq_zero fun _ _ => if_neg fun ⟨_, h1, _⟩ => h h1.symm)
        (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single r₁ (fun r₄ _ h => if_neg fun ⟨h1, _⟩ => h h1.symm)
        (fun h => absurd (Finset.mem_univ _) h),
      if_pos ⟨rfl, rfl, Ne.symm (Finset.ne_of_mem_erase hr₂)⟩]
  rw [Finset.sum_congr rfl fun r₁ _ => hinner r₁, ← Finset.sum_mul, had4_coeff_sums.2.2.2]

/-- Cone of polynomials on `κ → ℝ` with nonnegative monomial coefficients. -/
def IsPosMono {κ : Type*} [Fintype κ] (F : (κ → ℝ) → ℝ) : Prop :=
  ∃ L : List (ℝ × (κ → ℕ)), (∀ t ∈ L, 0 ≤ t.1) ∧
    ∀ w, F w = (L.map fun t => t.1 * ∏ p : κ, (w p) ^ (t.2 p)).sum

lemma isPosMono_single {κ : Type*} [Fintype κ] (c : ℝ) (α : κ → ℕ) (hc : 0 ≤ c) :
    IsPosMono (fun w : κ → ℝ => c * ∏ p, (w p) ^ (α p)) := ⟨[(c, α)], by simpa using hc, fun _ => by simp⟩

lemma isPosMono_add {κ : Type*} [Fintype κ] {F G : (κ → ℝ) → ℝ} (hF : IsPosMono F) (hG : IsPosMono G) :
    IsPosMono (fun w => F w + G w) := by
  rcases hF with ⟨L₁, h1, e1⟩; rcases hG with ⟨L₂, h2, e2⟩
  exact ⟨L₁ ++ L₂, fun t ht => (List.mem_append.mp ht).elim (h1 t) (h2 t), fun w => by simp [e1 w, e2 w]⟩

lemma isPosMono_mul {κ : Type*} [Fintype κ] {F G : (κ → ℝ) → ℝ} (hF : IsPosMono F) (hG : IsPosMono G) :
    IsPosMono (fun w => F w * G w) := by
  rcases hF with ⟨L₁, h1, e1⟩; rcases hG with ⟨L₂, h2, e2⟩
  refine ⟨L₁.flatMap fun t₁ => L₂.map fun t₂ => (t₁.1 * t₂.1, t₁.2 + t₂.2), fun t ht => ?_, fun w => ?_⟩
  · obtain ⟨t₁, ht₁, ht'⟩ := List.mem_flatMap.mp ht; obtain ⟨t₂, ht₂, rfl⟩ := List.mem_map.mp ht'
    exact mul_nonneg (h1 t₁ ht₁) (h2 t₂ ht₂)
  · dsimp only; rw [e1 w, e2 w]; clear h1 e1 h2 e2
    induction L₁ with
    | nil => simp
    | cons a l ih =>
      simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, add_mul, ih]
      congr 1; rw [List.map_map]; clear ih l
      induction L₂ with
      | nil => simp
      | cons b m ihm => simp only [List.map_cons, Function.comp_apply, List.sum_cons, mul_add, ihm, Pi.add_apply, pow_add, Finset.prod_mul_distrib]; ring

lemma isPosMono_sum {κ γ : Type*} [Fintype κ] (s : Finset γ) (F : γ → (κ → ℝ) → ℝ)
    (hF : ∀ x ∈ s, IsPosMono (F x)) : IsPosMono (fun w => ∑ x ∈ s, F x w) := by
  classical induction s using Finset.induction_on with
  | empty => exact ⟨[], by simp, by simp⟩
  | insert x s hx ih =>
    rw [show (fun w => ∑ y ∈ insert x s, F y w) = fun w => F x w + ∑ y ∈ s, F y w from funext fun w => Finset.sum_insert hx]
    exact isPosMono_add (hF x (Finset.mem_insert_self x s)) (ih fun y hy => hF y (Finset.mem_insert_of_mem hy))

end

end SymmetryPhysics.QFT2D.Phi42D
