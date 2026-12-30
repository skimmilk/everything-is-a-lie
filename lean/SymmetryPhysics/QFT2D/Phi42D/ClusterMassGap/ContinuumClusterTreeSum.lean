/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterTreeSplit
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Rooted Tree-Sum Convergence by Size Induction

Proves uniform-in-volume convergence of rooted spanning-tree sums over finite boxes `Λ₀`:

1. **`rootedTreeSum`, `rootedTreeSumGeTwo`:**
   sums `ε ^ (γ.card - 1) * exp (a * γ.card) * ∏ e, exp (-c * gridDist e)` over all subsets
   `γ ⊆ Λ₀` containing `Δ₀` (of size `≤ n`, or of size `≥ 2`) and all rooted spanning trees
   `p ∈ rootedTrees (toSingletons γ) hroot`.
2. **`rootedTreeSum_le`:**
   by induction on `n` via `splitTreeEntry` and `∏ (1 + x) ≤ exp (∑ x)`, proves
   `rootedTreeSum Λ₀ a c ε n Δ₀ ≤ 2 * exp a` whenever `c ≥ 1`, `0 ≤ ε`, and
   `50 * ε * exp a ≤ 1 / 2`.
3. **`rootedTreeSumGeTwo_le`:**
   subtracting the singleton `{Δ₀}` term proves
   `rootedTreeSumGeTwo Λ₀ a c ε Δ₀ ≤ 100 * ε * exp (2 * a)` uniformly in `Λ₀` and `Δ₀`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real BigOperators

noncomputable section

/-- Rooted tree-sum over all subsets `γ ⊆ Λ₀` containing `Δ₀` of size `≤ n`. -/
def rootedTreeSum (Λ₀ : Finset (ℤ × ℤ)) (a c ε : ℝ) (n : ℕ) (Δ₀ : ℤ × ℤ) : ℝ :=
  ∑ γ ∈ Λ₀.powerset.filter (fun γ => Δ₀ ∈ γ ∧ γ.card ≤ n),
    if hΔ₀ : Δ₀ ∈ γ then
      ∑ p ∈ rootedTrees (toSingletons γ) (Finset.mem_image_of_mem _ hΔ₀),
        ε ^ (γ.card - 1) * Real.exp (a * (γ.card : ℝ)) *
        ∏ e : ↥((toSingletons γ).erase {Δ₀}),
          Real.exp (-c * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))
    else 0

/-- Rooted tree-sum over all subsets `γ ⊆ Λ₀` containing `Δ₀` of size `≥ 2`. -/
def rootedTreeSumGeTwo (Λ₀ : Finset (ℤ × ℤ)) (a c ε : ℝ) (Δ₀ : ℤ × ℤ) : ℝ :=
  ∑ γ ∈ (polyBox Λ₀).filter (fun γ => Δ₀ ∈ γ),
    if hΔ₀ : Δ₀ ∈ γ then
      ∑ p ∈ rootedTrees (toSingletons γ) (Finset.mem_image_of_mem _ hΔ₀),
        ε ^ (γ.card - 1) * Real.exp (a * (γ.card : ℝ)) *
        ∏ e : ↥((toSingletons γ).erase {Δ₀}),
          Real.exp (-c * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))
    else 0

theorem rootedTreeSum_eq_sum_treeEntry (Λ₀ : Finset (ℤ × ℤ)) (a c ε : ℝ) (n : ℕ) (Δ₀ : ℤ × ℤ) :
    rootedTreeSum Λ₀ a c ε n Δ₀ = ∑ t : TreeEntry Λ₀ n Δ₀, treeEntryWeight a c ε t := by
  unfold rootedTreeSum treeEntryWeight
  rw [Fintype.sum_sigma, ← Finset.sum_coe_sort]
  refine Finset.sum_congr rfl fun γ _ => ?_
  rw [dif_pos (Finset.mem_filter.mp γ.2).2.1, ← Finset.sum_coe_sort]

private theorem exp_half_le_two : Real.exp ((1 : ℝ) / 2) ≤ 2 := by
  have h1 : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have hsq : Real.exp ((1 : ℝ) / 2) ^ 2 = Real.exp 1 := by rw [sq, ← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos ((1 : ℝ) / 2)]

private theorem exp_sub_one_le_two_mul {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp u - 1 ≤ 2 * u := by
  have h1 := Real.add_one_le_exp (-u)
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos u).le
  rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2
  have h3 : Real.exp u ≤ 2 := (Real.exp_le_exp.mpr hu1).trans exp_half_le_two
  nlinarith

private theorem sum_le_sum_of_injective_nonneg {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (hf : Function.Injective f) (g : β → ℝ) (hg : ∀ b, 0 ≤ g b) :
    (∑ a : α, g (f a)) ≤ ∑ b : β, g b := by
  classical
  rw [← Finset.sum_image (f := g) (g := f) fun _ _ _ _ h => hf h]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun b _ _ => hg b

private theorem rootedTreeSum_step_le (Λ₀ : Finset (ℤ × ℤ)) {a c ε : ℝ} (hε : 0 ≤ ε)
    (n : ℕ) (Δ₀ : ℤ × ℤ) :
    rootedTreeSum Λ₀ a c ε (n + 1) Δ₀ ≤
      Real.exp a * ∑ S ∈ Λ₀.powerset,
        ∏ Δ ∈ S, (ε * Real.exp (-c * (gridDist Δ₀ Δ : ℝ)) * rootedTreeSum Λ₀ a c ε n Δ) := by
  rw [rootedTreeSum_eq_sum_treeEntry]
  let G : (Σ S : ↥(Λ₀.powerset), (Δ : ↥S.1) → TreeEntry Λ₀ n Δ.1) → ℝ := fun Sf =>
    Real.exp a * ∏ Δ : ↥Sf.1.1,
      (ε * Real.exp (-c * (gridDist Δ₀ Δ.1 : ℝ)) * treeEntryWeight a c ε (Sf.2 Δ))
  have hG_nn : ∀ Sf, 0 ≤ G Sf := fun Sf =>
    mul_nonneg (Real.exp_pos a).le (Finset.prod_nonneg fun Δ _ =>
      mul_nonneg (by positivity) (treeEntryWeight_nonneg hε _))
  have hle : (∑ t : TreeEntry Λ₀ (n + 1) Δ₀, G (splitTreeEntry t)) ≤
      ∑ Sf : (Σ S : ↥(Λ₀.powerset), (Δ : ↥S.1) → TreeEntry Λ₀ n Δ.1), G Sf :=
    sum_le_sum_of_injective_nonneg splitTreeEntry splitTreeEntry_injective G hG_nn
  calc (∑ t : TreeEntry Λ₀ (n + 1) Δ₀, treeEntryWeight a c ε t)
      = ∑ t : TreeEntry Λ₀ (n + 1) Δ₀, G (splitTreeEntry t) :=
        Finset.sum_congr rfl fun t _ => treeEntryWeight_split a c ε t
    _ ≤ ∑ Sf : (Σ S : ↥(Λ₀.powerset), (Δ : ↥S.1) → TreeEntry Λ₀ n Δ.1), G Sf := hle
    _ = Real.exp a * ∑ S : ↥(Λ₀.powerset), ∑ f : ((Δ : ↥S.1) → TreeEntry Λ₀ n Δ.1),
          ∏ Δ : ↥S.1, (ε * Real.exp (-c * (gridDist Δ₀ Δ.1 : ℝ)) * treeEntryWeight a c ε (f Δ)) := by
        rw [Fintype.sum_sigma, Finset.mul_sum]
        refine Finset.sum_congr rfl fun S _ => (Finset.mul_sum _ _ _).symm
    _ = Real.exp a * ∑ S ∈ Λ₀.powerset,
          ∏ Δ ∈ S, (ε * Real.exp (-c * (gridDist Δ₀ Δ : ℝ)) * rootedTreeSum Λ₀ a c ε n Δ) := by
        congr 1
        rw [← Finset.sum_coe_sort Λ₀.powerset]
        refine Finset.sum_congr rfl fun S _ => ?_
        have hps := (Fintype.prod_sum (f := fun (Δ : ↥S.1) (t : TreeEntry Λ₀ n Δ.1) =>
            ε * Real.exp (-c * (gridDist Δ₀ Δ.1 : ℝ)) * treeEntryWeight a c ε t)).symm
        rw [hps, ← Finset.prod_coe_sort S.1]
        refine Finset.prod_congr rfl fun Δ _ => ?_
        rw [← Finset.mul_sum, ← rootedTreeSum_eq_sum_treeEntry]

/-- **Inductive Rooted Tree-Sum Bound (`rootedTreeSum_le`):**
for `c ≥ 1`, `0 ≤ ε`, and `50 * ε * exp a ≤ 1 / 2`,
`rootedTreeSum Λ₀ a c ε n Δ₀ ≤ 2 * exp a` uniformly in `n`, `Δ₀`, and `Λ₀`. -/
theorem rootedTreeSum_le (Λ₀ : Finset (ℤ × ℤ)) {a c ε : ℝ} (hc : 1 ≤ c)
    (hε : 0 ≤ ε) (hsmall : 50 * ε * Real.exp a ≤ 1 / 2) :
    ∀ n : ℕ, ∀ Δ₀ ∈ Λ₀, rootedTreeSum Λ₀ a c ε n Δ₀ ≤ 2 * Real.exp a := by
  intro n
  induction n with
  | zero =>
    intro Δ₀ _
    unfold rootedTreeSum
    have hemp : Λ₀.powerset.filter (fun γ => Δ₀ ∈ γ ∧ γ.card ≤ 0) = ∅ := by
      ext γ; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.notMem_empty, iff_false, not_and]
      intro _ hmem hle
      have := Finset.card_pos.mpr ⟨Δ₀, hmem⟩; omega
    rw [hemp, Finset.sum_empty]; positivity
  | succ n ih =>
    intro Δ₀ hΔ₀Λ
    have hW_nn : ∀ Δ, 0 ≤ rootedTreeSum Λ₀ a c ε n Δ := fun Δ => by
      rw [rootedTreeSum_eq_sum_treeEntry]; exact Finset.sum_nonneg fun t _ => treeEntryWeight_nonneg hε t
    calc rootedTreeSum Λ₀ a c ε (n + 1) Δ₀
        ≤ Real.exp a * ∑ S ∈ Λ₀.powerset,
            ∏ Δ ∈ S, (ε * Real.exp (-c * (gridDist Δ₀ Δ : ℝ)) * rootedTreeSum Λ₀ a c ε n Δ) :=
          rootedTreeSum_step_le Λ₀ hε n Δ₀
      _ = Real.exp a * ∏ Δ ∈ Λ₀, (1 + ε * Real.exp (-c * (gridDist Δ₀ Δ : ℝ)) * rootedTreeSum Λ₀ a c ε n Δ) := by
          congr 1; rw [Finset.prod_one_add]
      _ ≤ Real.exp a * Real.exp (∑ Δ ∈ Λ₀, ε * Real.exp (-c * (gridDist Δ₀ Δ : ℝ)) * rootedTreeSum Λ₀ a c ε n Δ) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos a).le
          rw [Real.exp_sum]
          exact Finset.prod_le_prod (fun Δ _ => by have := hW_nn Δ; positivity) fun Δ _ => by
            linarith [Real.add_one_le_exp (ε * Real.exp (-c * (gridDist Δ₀ Δ : ℝ)) * rootedTreeSum Λ₀ a c ε n Δ)]
      _ ≤ Real.exp a * Real.exp (1 / 2) := by
          refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (Real.exp_pos a).le
          calc (∑ Δ ∈ Λ₀, ε * Real.exp (-c * (gridDist Δ₀ Δ : ℝ)) * rootedTreeSum Λ₀ a c ε n Δ)
              ≤ ∑ Δ ∈ Λ₀, ε * Real.exp (-c * (gridDist Δ₀ Δ : ℝ)) * (2 * Real.exp a) :=
                Finset.sum_le_sum fun Δ hΔ =>
                  mul_le_mul_of_nonneg_left (ih Δ hΔ) (by positivity)
            _ = (2 * ε * Real.exp a) * ∑ Δ ∈ Λ₀, Real.exp (-c * (gridDist Δ₀ Δ : ℝ)) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
            _ ≤ (2 * ε * Real.exp a) * 25 :=
                mul_le_mul_of_nonneg_left (sum_exp_neg_gridDist_le hc Λ₀ Δ₀) (by positivity)
            _ = 50 * ε * Real.exp a := by ring
            _ ≤ 1 / 2 := hsmall
      _ ≤ Real.exp a * 2 := mul_le_mul_of_nonneg_left exp_half_le_two (Real.exp_pos a).le
      _ = 2 * Real.exp a := mul_comm _ _

/-- **Size-`≥ 2` Rooted Tree-Sum Bound (`rootedTreeSumGeTwo_le`):**
for `c ≥ 1`, `0 ≤ ε`, and `50 * ε * exp a ≤ 1 / 2`,
`rootedTreeSumGeTwo Λ₀ a c ε Δ₀ ≤ 100 * ε * exp (2 * a)` uniformly in `Λ₀` and `Δ₀ ∈ Λ₀`. -/
theorem rootedTreeSumGeTwo_le (Λ₀ : Finset (ℤ × ℤ)) {a c ε : ℝ} (hc : 1 ≤ c)
    (hε : 0 ≤ ε) (hsmall : 50 * ε * Real.exp a ≤ 1 / 2) {Δ₀ : ℤ × ℤ} (hΔ₀ : Δ₀ ∈ Λ₀) :
    rootedTreeSumGeTwo Λ₀ a c ε Δ₀ ≤ 100 * ε * Real.exp (2 * a) := by
  set n := Λ₀.card
  have hsub_le : rootedTreeSumGeTwo Λ₀ a c ε Δ₀ + Real.exp a ≤ rootedTreeSum Λ₀ a c ε (n + 1) Δ₀ := by
    have hsing_mem : ({Δ₀} : Finset (ℤ × ℤ)) ∈ Λ₀.powerset.filter (fun γ => Δ₀ ∈ γ ∧ γ.card ≤ n + 1) :=
      Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hΔ₀),
        Finset.mem_singleton_self _, by simp⟩
    have hge2_sub : (polyBox Λ₀).filter (fun γ => Δ₀ ∈ γ) ⊆
        (Λ₀.powerset.filter (fun γ => Δ₀ ∈ γ ∧ γ.card ≤ n + 1)).erase {Δ₀} := by
      intro γ hγ
      have h1 := Finset.mem_filter.mp hγ
      have h2 := Finset.mem_filter.mp h1.1
      refine Finset.mem_erase.mpr ⟨fun heq => by rw [heq] at h2; simp at h2,
        Finset.mem_filter.mpr ⟨h2.1, h1.2, (Finset.card_le_card (Finset.mem_powerset.mp h2.1)).trans (Nat.le_succ n)⟩⟩
    unfold rootedTreeSum rootedTreeSumGeTwo
    rw [← Finset.add_sum_erase _ _ hsing_mem, add_comm]
    refine add_le_add ?_ ?_
    · rw [dif_pos (Finset.mem_singleton_self Δ₀)]
      have htree1 : rootedTrees (toSingletons ({Δ₀} : Finset (ℤ × ℤ)))
          (Finset.mem_image_of_mem _ (Finset.mem_singleton_self Δ₀)) = {id} := by
        ext p; simp only [rootedTrees, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hp
          funext u
          have hu : u = ⟨{Δ₀}, Finset.mem_image_of_mem _ (Finset.mem_singleton_self Δ₀)⟩ := by
            apply Subtype.ext
            obtain ⟨x, hx, hEq⟩ := mem_toSingletons.mp u.2
            rw [Finset.mem_singleton.mp hx] at hEq; exact hEq
          rw [hu, hp.1]; rfl
        · intro hp; subst hp
          refine ⟨rfl, fun u hu => ?_, fun u => ?_⟩
          · exfalso
            obtain ⟨x, hx, hEq⟩ := mem_toSingletons.mp u.2
            rw [Finset.mem_singleton.mp hx] at hEq; exact hu hEq
          · simp only [Function.iterate_id, id_eq]
            apply Subtype.ext
            obtain ⟨x, hx, hEq⟩ := mem_toSingletons.mp u.2
            rw [Finset.mem_singleton.mp hx] at hEq; exact hEq
      rw [htree1, Finset.sum_singleton]
      have hemp : (toSingletons ({Δ₀} : Finset (ℤ × ℤ))).erase {Δ₀} = ∅ := by simp [toSingletons]
      have hprod1 : (∏ e : ↥((toSingletons ({Δ₀} : Finset (ℤ × ℤ))).erase {Δ₀}),
          Real.exp (-c * (gridDist (singSq (id ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))) = 1 :=
        Finset.prod_eq_one fun e _ => False.elim (by simpa [hemp] using e.2)
      rw [hprod1]; simp
    · exact Finset.sum_le_sum_of_subset_of_nonneg hge2_sub fun γ _ _ => by
        split_ifs
        · exact Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (pow_nonneg hε _) (Real.exp_pos _).le)
            (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
        · exact le_rfl
  have hW_nn : ∀ Δ, 0 ≤ rootedTreeSum Λ₀ a c ε n Δ := fun Δ => by
    rw [rootedTreeSum_eq_sum_treeEntry]; exact Finset.sum_nonneg fun t _ => treeEntryWeight_nonneg hε t
  set U : ℝ := ∑ Δ ∈ Λ₀, ε * Real.exp (-c * (gridDist Δ₀ Δ : ℝ)) * rootedTreeSum Λ₀ a c ε n Δ
  have hU_nn : 0 ≤ U := Finset.sum_nonneg fun Δ _ => mul_nonneg (by positivity) (hW_nn Δ)
  have hU_le : U ≤ 50 * ε * Real.exp a := by
    calc U ≤ ∑ Δ ∈ Λ₀, ε * Real.exp (-c * (gridDist Δ₀ Δ : ℝ)) * (2 * Real.exp a) :=
          Finset.sum_le_sum fun Δ hΔ =>
            mul_le_mul_of_nonneg_left (rootedTreeSum_le Λ₀ hc hε hsmall n Δ hΔ) (by positivity)
      _ = (2 * ε * Real.exp a) * ∑ Δ ∈ Λ₀, Real.exp (-c * (gridDist Δ₀ Δ : ℝ)) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ => by ring
      _ ≤ (2 * ε * Real.exp a) * 25 :=
          mul_le_mul_of_nonneg_left (sum_exp_neg_gridDist_le hc Λ₀ Δ₀) (by positivity)
      _ = 50 * ε * Real.exp a := by ring
  have hstep_exp : rootedTreeSum Λ₀ a c ε (n + 1) Δ₀ ≤ Real.exp a * Real.exp U := by
    calc rootedTreeSum Λ₀ a c ε (n + 1) Δ₀
        ≤ Real.exp a * ∑ S ∈ Λ₀.powerset,
            ∏ Δ ∈ S, (ε * Real.exp (-c * (gridDist Δ₀ Δ : ℝ)) * rootedTreeSum Λ₀ a c ε n Δ) :=
          rootedTreeSum_step_le Λ₀ hε n Δ₀
      _ = Real.exp a * ∏ Δ ∈ Λ₀, (1 + ε * Real.exp (-c * (gridDist Δ₀ Δ : ℝ)) * rootedTreeSum Λ₀ a c ε n Δ) := by
          congr 1; rw [Finset.prod_one_add]
      _ ≤ Real.exp a * Real.exp U := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos a).le
          rw [Real.exp_sum]
          exact Finset.prod_le_prod (fun Δ _ => by have := hW_nn Δ; positivity) fun Δ _ => by
            linarith [Real.add_one_le_exp (ε * Real.exp (-c * (gridDist Δ₀ Δ : ℝ)) * rootedTreeSum Λ₀ a c ε n Δ)]
  have hexp_diff : Real.exp U - 1 ≤ 100 * ε * Real.exp a := by
    calc Real.exp U - 1 ≤ 2 * U := exp_sub_one_le_two_mul hU_nn (hU_le.trans hsmall)
      _ ≤ 2 * (50 * ε * Real.exp a) := by linarith
      _ = 100 * ε * Real.exp a := by ring
  calc rootedTreeSumGeTwo Λ₀ a c ε Δ₀
      ≤ Real.exp a * Real.exp U - Real.exp a := by linarith
    _ = Real.exp a * (Real.exp U - 1) := by ring
    _ ≤ Real.exp a * (100 * ε * Real.exp a) := mul_le_mul_of_nonneg_left hexp_diff (Real.exp_pos a).le
    _ = 100 * ε * Real.exp (2 * a) := by rw [show 2 * a = a + a by ring, Real.exp_add]; ring

end

end SymmetryPhysics.QFT2D.Phi42D
