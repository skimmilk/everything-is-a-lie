/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.AbelianAndCluster.FiniteLatticeGaugeMeasure
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Temporal-plaquette transfer for finite ℤ₂ lattice gauge theory

In temporal gauge with spatial plaquette coupling zero, the transfer weight factors
over the spatial links. The Walsh characters form an eigenbasis, and the largest
nonconstant eigenvalue at positive temporal coupling is independent of the number
of links.
-/

namespace EverythingIsALie.LatticeGauge.Z2Temporal

variable {E : Type*} [Fintype E] [DecidableEq E]

/-- A time slice assigns a ℤ₂ gauge variable to each spatial link. -/
abbrev Configuration (E : Type*) := E → ZMod 2

/-- The row sum of the one-plaquette Wilson weight. -/
noncomputable def linkPartition (β : ℝ) : ℝ :=
  Real.exp β + Real.exp (-β)

private theorem linkPartition_pos (β : ℝ) : 0 < linkPartition β :=
  add_pos (Real.exp_pos _) (Real.exp_pos _)

/-- The eigenvalue of the one-link spin observable. -/
noncomputable def linkEigenvalue (β : ℝ) : ℝ :=
  (Real.exp β - Real.exp (-β)) / linkPartition β

/-- A temporal plaquette in temporal gauge has flux equal to the sum of its two spatial links. -/
noncomputable def linkKernel (β : ℝ) (a b : ZMod 2) : ℝ :=
  Real.exp (β * z2Spin (a + b)) / linkPartition β

private theorem linkKernel_sum (β : ℝ) (a : ZMod 2) :
    ∑ b, linkKernel β a b = 1 := by
  rw [z2_univ_eq]
  have h := ne_of_gt (linkPartition_pos β)
  rw [Finset.sum_insert (by decide : (0 : ZMod 2) ∉ ({1} : Finset (ZMod 2)))]
  rcases z2_cases a with rfl | rfl
  · simp only [Finset.sum_singleton, linkKernel, zero_add, z2Spin_zero, z2Spin_one,
      mul_one, mul_neg, ← add_div]
    exact div_self h
  · simp only [Finset.sum_singleton, linkKernel, add_zero, z2_add_self, z2Spin_zero,
      z2Spin_one, mul_one, mul_neg, ← add_div, add_comm (Real.exp (-β))]
    exact div_self h

private theorem linkKernel_sum_spin (β : ℝ) (a : ZMod 2) :
    ∑ b, linkKernel β a b * z2Spin b = linkEigenvalue β * z2Spin a := by
  rw [z2_univ_eq, Finset.sum_insert (by decide : (0 : ZMod 2) ∉ ({1} : Finset (ZMod 2)))]
  rcases z2_cases a with rfl | rfl <;>
    simp [linkKernel, linkEigenvalue, z2Spin_zero, z2Spin_one, z2_add_self, sub_div] <;> ring

/-- Row-normalized temporal-gauge transfer matrix, with spatial plaquette coupling zero. -/
noncomputable def kernel (β : ℝ) (u v : Configuration E) : ℝ :=
  ∏ e, linkKernel β (u e) (v e)

omit [DecidableEq E] in
theorem kernel_nonneg (β : ℝ) (u v : Configuration E) :
    0 ≤ kernel β u v :=
  Finset.prod_nonneg fun _ _ => div_nonneg (Real.exp_nonneg _) (linkPartition_pos β).le

theorem kernel_sum (β : ℝ) (u : Configuration E) : ∑ v, kernel β u v = 1 := by
  unfold kernel
  rw [← Fintype.prod_sum]
  simp [linkKernel_sum]

omit [DecidableEq E] in
theorem kernel_symm (β : ℝ) (u v : Configuration E) : kernel β u v = kernel β v u := by
  simp only [kernel, linkKernel, add_comm (u _) (v _)]

/-- The transfer operator acts on real-valued time-slice observables. -/
noncomputable def transfer (β : ℝ) : (Configuration E → ℝ) →ₗ[ℝ] (Configuration E → ℝ) where
  toFun f u := ∑ v, kernel β u v * f v
  map_add' f g := funext fun _ => by simp [mul_add, Finset.sum_add_distrib]
  map_smul' r f := funext fun _ => by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v _
    ring

@[simp] theorem transfer_apply (β : ℝ) (f : Configuration E → ℝ) (u : Configuration E) :
    transfer β f u = ∑ v, kernel β u v * f v := rfl

/-- Transfer preserves the uniform mean. -/
theorem transfer_preserves_sum (β : ℝ) (f : Configuration E → ℝ) :
    (∑ u, transfer β f u) = ∑ u, f u := by
  simp only [transfer_apply]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, kernel_symm β _ (_ : Configuration E), kernel_sum, one_mul]

/-- The Walsh character indexed by the chosen subset of spatial links. -/
def walsh (S : Finset E) (u : Configuration E) : ℝ :=
  ∏ e ∈ S, z2Spin (u e)

private theorem walsh_eq_prod (S : Finset E) (u : Configuration E) :
    walsh S u = ∏ e, if e ∈ S then z2Spin (u e) else 1 := by
  rw [Finset.prod_ite_mem, Finset.univ_inter]
  rfl

omit [Fintype E] [DecidableEq E] in
@[simp] theorem walsh_empty : walsh (∅ : Finset E) = 1 := by
  ext u
  simp [walsh]

omit [Fintype E] [DecidableEq E] in
@[simp] theorem walsh_zero (S : Finset E) : walsh S (0 : Configuration E) = 1 := by
  simp [walsh, z2Spin_zero]

/-- A Walsh character on a subset has eigenvalue equal to the product of the one-link eigenvalues. -/
theorem transfer_walsh (β : ℝ) (S : Finset E) :
    transfer β (walsh S) = linkEigenvalue β ^ S.card • walsh S := by
  ext u
  simp only [transfer_apply, Pi.smul_apply, smul_eq_mul]
  simp_rw [kernel, walsh_eq_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun e (b : ZMod 2) =>
    linkKernel β (u e) b * (if e ∈ S then z2Spin b else 1)]
  have local_sum (e : E) :
      (∑ b, linkKernel β (u e) b * (if e ∈ S then z2Spin b else 1)) =
      (if e ∈ S then linkEigenvalue β else 1) * (if e ∈ S then z2Spin (u e) else 1) := by
    by_cases he : e ∈ S
    · simp [he, linkKernel_sum_spin]
    · simp [he, linkKernel_sum]
  simp_rw [local_sum, Finset.prod_mul_distrib]
  rw [Finset.prod_ite_mem, Finset.univ_inter]
  simp

/-- Orthogonality for counting measure on the space of time-slice configurations. -/
theorem walsh_orthogonal (S T : Finset E) :
    (∑ u : Configuration E, walsh S u * walsh T u) =
      if S = T then (Fintype.card (Configuration E) : ℝ) else 0 := by
  simp_rw [walsh_eq_prod, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun e (b : ZMod 2) =>
    (if e ∈ S then z2Spin b else 1) * (if e ∈ T then z2Spin b else 1)]
  have local_sum (e : E) :
      (∑ b : ZMod 2, (if e ∈ S then z2Spin b else 1) * (if e ∈ T then z2Spin b else 1)) =
        if (e ∈ S ↔ e ∈ T) then (2 : ℝ) else 0 := by
    rw [z2_univ_eq, Finset.sum_insert (by decide : (0 : ZMod 2) ∉ ({1} : Finset (ZMod 2)))]
    by_cases hs : e ∈ S <;> by_cases ht : e ∈ T <;>
      norm_num [hs, ht, z2Spin_zero, z2Spin_one]
  simp_rw [local_sum]
  by_cases h : S = T
  · subst T
    simp
  · have hex : ∃ e, ¬ (e ∈ S ↔ e ∈ T) := by
      by_contra! hn
      exact h (Finset.ext hn)
    obtain ⟨e, he⟩ := hex
    rw [if_neg h]
    exact Finset.prod_eq_zero (Finset.mem_univ e) (if_neg he)

private theorem walsh_combination_dot (c : Finset E → ℝ) (S : Finset E) :
    (∑ u : Configuration E, (∑ T, c T * walsh T u) * walsh S u) =
      c S * (Fintype.card (Configuration E) : ℝ) := by
  simp_rw [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, walsh_orthogonal]
  simp [mul_ite]

private theorem walsh_linearIndependent :
    LinearIndependent ℝ (walsh (E := E)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc S
  have hz (u : Configuration E) : (∑ T, c T * walsh T u) = 0 := by
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      using congrFun hc u
  have h := walsh_combination_dot c S
  simp only [hz, zero_mul, Finset.sum_const_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_right (by positivity)

/-- Completeness holds since there are as many Walsh characters as configurations. -/
noncomputable def walshBasis : Module.Basis (Finset E) ℝ (Configuration E → ℝ) :=
  basisOfLinearIndependentOfCardEqFinrank walsh_linearIndependent (by
    simp [Module.finrank_fintype_fun_eq_card, Fintype.card_finset])

@[simp] theorem walshBasis_apply (S : Finset E) : walshBasis S = walsh S := by
  exact congrFun (coe_basisOfLinearIndependentOfCardEqFinrank ..) S

theorem linkEigenvalue_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ linkEigenvalue β := by
  unfold linkEigenvalue
  exact div_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr (by linarith))) (linkPartition_pos β).le

theorem linkEigenvalue_lt_one (β : ℝ) : linkEigenvalue β < 1 := by
  unfold linkEigenvalue
  rw [div_lt_one (linkPartition_pos β)]
  unfold linkPartition
  linarith [Real.exp_pos (-β)]

omit [Fintype E] [DecidableEq E] in
/-- Every nonempty Walsh sector contracts by at most the one-link eigenvalue at nonnegative coupling. -/
theorem nonempty_walsh_eigenvalue_le {β : ℝ} (hβ : 0 ≤ β) {S : Finset E} (hS : S.Nonempty) :
    linkEigenvalue β ^ S.card ≤ linkEigenvalue β := by
  simpa using pow_le_pow_of_le_one (linkEigenvalue_nonneg hβ)
    (linkEigenvalue_lt_one β).le (show 1 ≤ S.card from Finset.card_pos.mpr hS)

/-- A singleton Walsh sector attains the volume-independent eigenvalue. -/
theorem transfer_walsh_singleton (β : ℝ) (e : E) :
    transfer β (walsh {e}) = linkEigenvalue β • walsh {e} := by
  simpa using transfer_walsh β ({e} : Finset E)

private theorem walsh_combination_norm_sq (c : Finset E → ℝ) :
    (∑ u : Configuration E, (∑ S, c S * walsh S u) ^ 2) =
      (Fintype.card (Configuration E) : ℝ) * ∑ S, (c S) ^ 2 := by
  simp_rw [pow_two]
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp_rw [← mul_assoc, mul_comm _ (c _), mul_assoc (c _), ← Finset.mul_sum, walsh_combination_dot]

private theorem transfer_walsh_combination (β : ℝ) (c : Finset E → ℝ) :
    transfer β (∑ S, c S • walsh S) =
      ∑ S, (c S * linkEigenvalue β ^ S.card) • walsh S := by
  simp [transfer_walsh, mul_smul]

/-- Counting-measure squared norm contracts by the square of the one-link eigenvalue
on every mean-zero observable, independently of the number of spatial links. -/
theorem transfer_mean_zero_norm_sq (β : ℝ) (hβ : 0 ≤ β)
    (f : Configuration E → ℝ) (hf : ∑ u, f u = 0) :
    (∑ u, (transfer β f u) ^ 2) ≤ linkEigenvalue β ^ 2 * ∑ u, (f u) ^ 2 := by
  let c := walshBasis.repr f
  have hrepr : ∑ S, c S • walsh S = f := by
    simpa only [walshBasis_apply] using walshBasis.sum_repr f
  have hempty : c ∅ = 0 := by
    have h := walsh_combination_dot (⇑c) ∅
    simp only [walsh_empty, Pi.one_apply, mul_one] at h
    have hpoint (u : Configuration E) : (∑ S, c S * walsh S u) = f u := by
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hrepr u
    simp only [hpoint, hf] at h
    exact (mul_eq_zero.mp h.symm).resolve_right (by positivity)
  have htransfer := transfer_walsh_combination β (⇑c)
  rw [hrepr] at htransfer
  conv_rhs => rw [← hrepr]
  rw [htransfer]
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, walsh_combination_norm_sq]
  rw [mul_left_comm]
  simp only [Finset.mul_sum]
  refine Finset.sum_le_sum fun S _ => mul_le_mul_of_nonneg_left ?_
    (show (0 : ℝ) ≤ (Fintype.card (Configuration E) : ℝ) by positivity)
  rw [mul_pow]
  by_cases hs : S = ∅
  · simp [hs, hempty]
  · rw [mul_comm (c S ^ 2)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    exact (sq_le_sq₀ (pow_nonneg (linkEigenvalue_nonneg hβ) _)
      (linkEigenvalue_nonneg hβ)).2
      (nonempty_walsh_eigenvalue_le hβ (Finset.nonempty_iff_ne_empty.mpr hs))

/-- Every nonempty Walsh character has mean zero. -/
theorem walsh_sum_eq_zero {S : Finset E} (hS : S.Nonempty) :
    (∑ u : Configuration E, walsh S u) = 0 := by
  simpa [Finset.nonempty_iff_ne_empty.mp hS] using walsh_orthogonal S ∅

/-- The uniform squared-norm bound is attained on a nonconstant singleton observable. -/
theorem transfer_walsh_singleton_norm_sq (β : ℝ) (e : E) :
    (∑ u, (transfer β (walsh {e}) u) ^ 2) =
      linkEigenvalue β ^ 2 * ∑ u, (walsh {e} u) ^ 2 := by
  rw [transfer_walsh_singleton, Finset.mul_sum]
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow]

/-- At zero coupling the transfer operator is uniform averaging. -/
theorem transfer_zero (f : Configuration E → ℝ) (u : Configuration E) :
    transfer 0 f u = (∑ v, f v) / (Fintype.card (Configuration E) : ℝ) := by
  norm_num [kernel, linkKernel, linkPartition, div_eq_mul_inv]
  rw [← Finset.mul_sum, mul_comm]


omit [DecidableEq E] in
private theorem kernel_translate (β : ℝ) (u v a : Configuration E) :
    kernel β (u + a) (v + a) = kernel β u v := by
  unfold kernel
  apply Finset.prod_congr rfl
  intro e _
  have h : (u e + a e) + (v e + a e) = u e + v e := by
    rw [add_add_add_comm, z2_add_self, add_zero]
  simp only [linkKernel, Pi.add_apply, h]

/-- Transfer commutes with translation by a fixed configuration. -/
theorem transfer_translate (β : ℝ) (f : Configuration E → ℝ) (u a : Configuration E) :
    transfer β f (u + a) = transfer β (fun v => f (v + a)) u := by
  simp only [transfer_apply]
  refine (Fintype.sum_equiv (Equiv.addRight a) _ _ ?_).symm
  intro v
  change kernel β u v * f (v + a) = kernel β (u + a) (v + a) * f (v + a)
  rw [kernel_translate]

/-- The residual gauge transformation adds a vertex potential at each link endpoint. -/
def vertexShift {V : Type*} (source target : E → V) (g : V → ZMod 2) : Configuration E :=
  fun e => g (source e) + g (target e)

/-- The physical observables are fixed by the residual gauge transformations. -/
def GaugeInvariant {V : Type*} (source target : E → V) (f : Configuration E → ℝ) : Prop :=
  ∀ g u, f (u + vertexShift source target g) = f u

/-- The temporal transfer preserves the residual gauge invariants on any graph. -/
theorem transfer_gaugeInvariant {V : Type*} (source target : E → V) (β : ℝ)
    {f : Configuration E → ℝ} (hf : GaugeInvariant source target f) :
    GaugeInvariant source target (transfer β f) := by
  intro g u
  rw [transfer_translate]
  simp only [hf g]

omit [Fintype E] [DecidableEq E] in
/-- A Walsh observable is gauge invariant exactly when its selected links have zero
total endpoint flux for every vertex potential. -/
theorem walsh_gaugeInvariant_iff {V : Type*} (source target : E → V) (S : Finset E) :
    GaugeInvariant source target (walsh S) ↔ ∀ g, ∑ e ∈ S, vertexShift source target g e = 0 := by
  have heq (u a : Configuration E) : walsh S (u + a) = walsh S u * walsh S a := by
    simp only [walsh, Pi.add_apply, z2Spin_add, Finset.prod_mul_distrib]
  constructor
  · intro h g
    have hg : walsh S (vertexShift source target g) = 1 := by simpa using h g 0
    rw [walsh, ← z2Spin_sum] at hg
    by_contra hn
    norm_num [z2Spin, hn] at hg
  · intro h g u
    rw [heq, show walsh S (vertexShift source target g) = 1 by
      rw [walsh, ← z2Spin_sum, h g, z2Spin_zero], mul_one]

/-- The four links around a square give a nonzero, mean-zero gauge-invariant
observable with eigenvalue equal to the fourth power of the single-link value. -/
theorem square_walsh (β : ℝ) :
    let S : Finset (Fin 4) := Finset.univ
    GaugeInvariant id (fun e : Fin 4 => e + 1) (walsh S) ∧
      walsh S (0 : Configuration (Fin 4)) = 1 ∧
      (∑ u : Configuration (Fin 4), walsh S u) = 0 ∧
      transfer β (walsh S) = linkEigenvalue β ^ 4 • walsh S := by
  dsimp only
  refine ⟨(walsh_gaugeInvariant_iff _ _ _).2 ?_, walsh_zero _,
    walsh_sum_eq_zero Finset.univ_nonempty, ?_⟩
  · intro g
    rw [Fin.sum_univ_four]
    change (g 0 + g 1) + (g 1 + g 2) + (g 2 + g 3) + (g 3 + g 0) = 0
    calc
      _ = (g 0 + g 0) + (g 1 + g 1) + (g 2 + g 2) + (g 3 + g 3) := by abel
      _ = 0 := by simp [z2_add_self]
  · simpa using transfer_walsh β (Finset.univ : Finset (Fin 4))

end EverythingIsALie.LatticeGauge.Z2Temporal
