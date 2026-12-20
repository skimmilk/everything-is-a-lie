/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DGaussianIBP
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Hafnian Row-Sum Bound and Vertex-by-Vertex Multigraph Hölder Inequality

1. **Perfect matchings & Hafnian row-sum bound (`FPFInvolution`, `matchingWeight`,
   `sum_matchingWeight_filter_succ`, `hafnian_le_rowSum_pow`):** fixed-point-free involutions on
   `Fin (2 * k)`, first-vertex expansion over symmetric pair predicates, and `∑ σ, w_K(σ) ≤ S^k`.
2. **Vertex-by-vertex `d`-regular multigraph Hölder (`lintegral_finset_prod_le_prod_rpow`,
   `multigraph_lintegral_le_prod_Lp`, `multigraph_integral_le_prod_Lp`):** `Measure.pi ν` integral
   of edge kernels on any loopless multigraph of max degree `≤ d` (`1 ≤ d`) bounded by `∏ ‖F_e‖_{L^d}`.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Fixed-Point-Free Involutions, Exact First-Vertex Expansion, and Hafnian Row-Sum Bound -/

/-- Fixed-point-free involutions on `Fin (2 * k)`, in bijection with perfect matchings of `2k` labels. -/
abbrev FPFInvolution (k : ℕ) :=
  { σ : Equiv.Perm (Fin (2 * k)) // (∀ i, σ (σ i) = i) ∧ (∀ i, σ i ≠ i) }

/-- Signed product of `K i (σ i)` over the `k` unordered matched pairs `{i, σ i}` (`i < σ i`). -/
def matchingWeight {k : ℕ} (K : Fin (2 * k) → Fin (2 * k) → ℝ) (σ : FPFInvolution k) : ℝ :=
  ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * k) => i < σ.1 i), K i (σ.1 i)

theorem matchingWeight_zero (K : Fin (2 * 0) → Fin (2 * 0) → ℝ) (σ : FPFInvolution 0) :
    matchingWeight K σ = 1 := by
  have he : Finset.univ.filter (fun i : Fin (2 * 0) => i < σ.1 i) = ∅ := by ext i; exact Fin.elim0 i
  simp [matchingWeight, he]

theorem matchingWeight_nonneg {k : ℕ} {K : Fin (2 * k) → Fin (2 * k) → ℝ}
    (hK : ∀ i j, 0 ≤ K i j) (σ : FPFInvolution k) : 0 ≤ matchingWeight K σ :=
  Finset.prod_nonneg fun i _ => hK i (σ.1 i)

/-- Order-preserving embedding `Fin (2 * k) ↪o Fin (2 * (k + 1))` omitting `0` and `j` (`j ≠ 0`). -/
def delPairEmb {k : ℕ} (j : Fin (2 * (k + 1))) (hj : j ≠ 0) :
    Fin (2 * k) ↪o Fin (2 * (k + 1)) :=
  (Fin.succAboveOrderEmb (j.pred hj)).trans (Fin.succAboveOrderEmb (0 : Fin (2 * (k + 1))))

theorem delPairEmb_apply {k : ℕ} {j : Fin (2 * (k + 1))} (hj : j ≠ 0) (a : Fin (2 * k)) :
    delPairEmb j hj a = ((j.pred hj).succAbove a).succ := by simp [delPairEmb]

theorem delPairEmb_ne_zero {k : ℕ} {j : Fin (2 * (k + 1))} (hj : j ≠ 0) (a : Fin (2 * k)) :
    delPairEmb j hj a ≠ 0 := by rw [delPairEmb_apply]; exact Fin.succ_ne_zero _

theorem delPairEmb_ne_j {k : ℕ} {j : Fin (2 * (k + 1))} (hj : j ≠ 0) (a : Fin (2 * k)) :
    delPairEmb j hj a ≠ j := by
  rw [delPairEmb_apply]; intro h
  exact Fin.succAbove_ne (j.pred hj) a (Fin.succ_injective _ (h.trans (Fin.succ_pred j hj).symm))

theorem exists_delPairEmb_eq {k : ℕ} {j : Fin (2 * (k + 1))} (hj : j ≠ 0)
    {x : Fin (2 * (k + 1))} (hx0 : x ≠ 0) (hxj : x ≠ j) :
    ∃ a : Fin (2 * k), delPairEmb j hj a = x := by
  have hne : x.pred hx0 ≠ j.pred hj := fun h => hxj (by rw [← Fin.succ_pred x hx0, ← Fin.succ_pred j hj, h])
  obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hne
  exact ⟨a, by rw [delPairEmb_apply, ha, Fin.succ_pred]⟩

/-- Uniquely extracts `a` such that `delPairEmb j hj a = x` when `x ≠ 0, j`. -/
def delPairInv {k : ℕ} {j : Fin (2 * (k + 1))} (hj : j ≠ 0)
    (x : Fin (2 * (k + 1))) (hx0 : x ≠ 0) (hxj : x ≠ j) : Fin (2 * k) :=
  Classical.choose (exists_delPairEmb_eq hj hx0 hxj)

theorem delPairEmb_delPairInv {k : ℕ} {j : Fin (2 * (k + 1))} (hj : j ≠ 0)
    (x : Fin (2 * (k + 1))) (hx0 : x ≠ 0) (hxj : x ≠ j) :
    delPairEmb j hj (delPairInv hj x hx0 hxj) = x :=
  Classical.choose_spec (exists_delPairEmb_eq hj hx0 hxj)

theorem delPairInv_delPairEmb {k : ℕ} {j : Fin (2 * (k + 1))} (hj : j ≠ 0) (a : Fin (2 * k)) :
    delPairInv hj (delPairEmb j hj a) (delPairEmb_ne_zero hj a) (delPairEmb_ne_j hj a) = a :=
  (delPairEmb j hj).injective (delPairEmb_delPairInv hj _ _ _)

/-- Exact bijection between `{ σ : FPFInvolution (k + 1) // σ 0 = j }` and `FPFInvolution k`. -/
def fpfSplitEquiv (k : ℕ) (j : Fin (2 * (k + 1))) (hj : j ≠ 0) :
    { σ : FPFInvolution (k + 1) // σ.1 0 = j } ≃ FPFInvolution k where
  toFun := fun ⟨σ, hσ0⟩ =>
    let f : Fin (2 * k) → Fin (2 * k) := fun a =>
      delPairInv hj (σ.1 (delPairEmb j hj a))
        (fun h => delPairEmb_ne_j hj a (by rw [← σ.2.1 (delPairEmb j hj a), h, hσ0]))
        (fun h => delPairEmb_ne_zero hj a (by rw [← σ.2.1 (delPairEmb j hj a), h, ← hσ0, σ.2.1 0]))
    have hf_emb : ∀ a, delPairEmb j hj (f a) = σ.1 (delPairEmb j hj a) := fun a => delPairEmb_delPairInv hj _ _ _
    have hf_inv : ∀ a, f (f a) = a := fun a => (delPairEmb j hj).injective (by rw [hf_emb, hf_emb, σ.2.1])
    have hf_fpf : ∀ a, f a ≠ a := fun a h => σ.2.2 (delPairEmb j hj a) (by rw [← hf_emb, h])
    ⟨⟨f, f, hf_inv, hf_inv⟩, hf_inv, hf_fpf⟩
  invFun := fun τ =>
    let g : Fin (2 * (k + 1)) → Fin (2 * (k + 1)) := fun x =>
      if hx0 : x = 0 then j else if hxj : x = j then 0 else delPairEmb j hj (τ.1 (delPairInv hj x hx0 hxj))
    have hg0 : g 0 = j := by simp [g]
    have hgj : g j = 0 := by simp [g, hj]
    have hg_emb : ∀ a, g (delPairEmb j hj a) = delPairEmb j hj (τ.1 a) := fun a => by
      simp [g, delPairEmb_ne_zero hj a, delPairEmb_ne_j hj a, delPairInv_delPairEmb hj a]
    have hg_inv : ∀ x, g (g x) = x := fun x => by
      by_cases hx0 : x = 0
      · subst hx0; rw [hg0, hgj]
      · by_cases hxj : x = j
        · rw [hxj, hgj, hg0]
        · obtain ⟨a, rfl⟩ := exists_delPairEmb_eq hj hx0 hxj; rw [hg_emb, hg_emb, τ.2.1]
    have hg_fpf : ∀ x, g x ≠ x := fun x => by
      by_cases hx0 : x = 0
      · subst hx0; rw [hg0]; exact hj
      · by_cases hxj : x = j
        · rw [hxj, hgj]; exact hj.symm
        · obtain ⟨a, rfl⟩ := exists_delPairEmb_eq hj hx0 hxj
          rw [hg_emb]; exact fun h => τ.2.2 a ((delPairEmb j hj).injective h)
    ⟨⟨⟨g, g, hg_inv, hg_inv⟩, hg_inv, hg_fpf⟩, hg0⟩
  left_inv := fun ⟨σ, hσ0⟩ => by
    apply Subtype.ext; apply Subtype.ext; ext x
    by_cases hx0 : x = 0
    · subst hx0; simp [hσ0]
    · by_cases hxj : x = j
      · rw [hxj]; simp [← hσ0, σ.2.1]
      · obtain ⟨a, rfl⟩ := exists_delPairEmb_eq hj hx0 hxj
        simp [delPairEmb_ne_zero hj a, delPairEmb_ne_j hj a, delPairEmb_delPairInv]
  right_inv := fun τ => by
    apply Subtype.ext; ext a
    simp [delPairEmb_ne_zero hj a, delPairEmb_ne_j hj a, delPairInv_delPairEmb hj a, delPairInv_delPairEmb hj (τ.1 a)]

theorem fpfSplitEquiv_apply_emb {k : ℕ} {j : Fin (2 * (k + 1))} (hj : j ≠ 0)
    (σ : FPFInvolution (k + 1)) (hσ0 : σ.1 0 = j) (a : Fin (2 * k)) :
    delPairEmb j hj ((fpfSplitEquiv k j hj ⟨σ, hσ0⟩).1 a) = σ.1 (delPairEmb j hj a) :=
  delPairEmb_delPairInv hj (σ.1 (delPairEmb j hj a))
    (fun h => delPairEmb_ne_j hj a (by rw [← σ.2.1 (delPairEmb j hj a), h, hσ0]))
    (fun h => delPairEmb_ne_zero hj a (by rw [← σ.2.1 (delPairEmb j hj a), h, ← hσ0, σ.2.1 0]))

theorem matchingWeight_fpfSplit {k : ℕ} (K : Fin (2 * (k + 1)) → Fin (2 * (k + 1)) → ℝ)
    {j : Fin (2 * (k + 1))} (hj : j ≠ 0) (σ : FPFInvolution (k + 1)) (hσ0 : σ.1 0 = j) :
    matchingWeight K σ = K 0 j *
      matchingWeight (fun a b => K (delPairEmb j hj a) (delPairEmb j hj b)) (fpfSplitEquiv k j hj ⟨σ, hσ0⟩) := by
  set τ := fpfSplitEquiv k j hj ⟨σ, hσ0⟩
  have hfilt : Finset.univ.filter (fun i : Fin (2 * (k + 1)) => i < σ.1 i) =
      insert 0 ((Finset.univ.filter (fun a : Fin (2 * k) => a < τ.1 a)).image (delPairEmb j hj)) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
    by_cases hx0 : x = 0
    · subst hx0; rw [hσ0]; exact ⟨fun _ => Or.inl rfl, fun _ => Fin.pos_iff_ne_zero.mpr hj⟩
    · by_cases hxj : x = j
      · have hσj : σ.1 j = 0 := by rw [← hσ0, σ.2.1]
        rw [hxj, hσj]
        exact ⟨fun h => absurd h (not_lt_of_ge (Fin.zero_le _)), fun h => by
          rcases h with h0 | ⟨a, _, ha⟩
          · exact absurd h0 hj
          · exact absurd ha (delPairEmb_ne_j hj a)⟩
      · obtain ⟨a, rfl⟩ := exists_delPairEmb_eq hj hx0 hxj
        rw [← fpfSplitEquiv_apply_emb hj σ hσ0 a, (delPairEmb j hj).lt_iff_lt]
        exact ⟨fun h => Or.inr ⟨a, h, rfl⟩, fun h => by
          rcases h with h0 | ⟨b, hb, hba⟩
          · exact absurd h0 (delPairEmb_ne_zero hj a)
          · rwa [(delPairEmb j hj).injective hba] at hb⟩
  unfold matchingWeight
  rw [hfilt, Finset.prod_insert (by simp [delPairEmb_ne_zero hj]),
    Finset.prod_image (fun a _ b _ h => (delPairEmb j hj).injective h), hσ0]
  congr 1; refine Finset.prod_congr rfl fun a _ => ?_
  rw [← fpfSplitEquiv_apply_emb hj σ hσ0 a]

/-- Exact first-vertex expansion of the sum of `matchingWeight` over any symmetric pair-predicate
subset of fixed-point-free involutions. -/
theorem sum_matchingWeight_filter_succ {k : ℕ}
    (P : Fin (2 * (k + 1)) → Fin (2 * (k + 1)) → Prop) [DecidableRel P]
    (hPsym : ∀ x y, P x y → P y x) (K : Fin (2 * (k + 1)) → Fin (2 * (k + 1)) → ℝ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : FPFInvolution (k + 1) => ∀ i, P i (σ.1 i)), matchingWeight K σ =
      ∑ j : Fin (2 * (k + 1)), if hj : j ≠ 0 ∧ P 0 j then
        K 0 j * ∑ τ ∈ Finset.univ.filter (fun τ : FPFInvolution k =>
          ∀ a, P (delPairEmb j hj.1 a) (delPairEmb j hj.1 (τ.1 a))),
          matchingWeight (fun a b => K (delPairEmb j hj.1 a) (delPairEmb j hj.1 b)) τ
      else 0 := by
  let S := Finset.univ.filter (fun σ : FPFInvolution (k + 1) => ∀ i, P i (σ.1 i))
  have hpart : ∑ σ ∈ S, matchingWeight K σ =
      ∑ j : Fin (2 * (k + 1)), ∑ σ ∈ S.filter (fun σ => σ.1 0 = j), matchingWeight K σ :=
    (Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _) _).symm
  rw [hpart]; refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with hj
  · rcases hj with ⟨hj0, hP0j⟩
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun σ hσ => fpfSplitEquiv k j hj0 ⟨σ, (Finset.mem_filter.mp hσ).2⟩) ?_ ?_ ?_ ?_
    · intro σ hσ
      have hσS : ∀ i, P i (σ.1 i) := (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2
      have hσ0 : σ.1 0 = j := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun a => ?_⟩
      rw [fpfSplitEquiv_apply_emb hj0 σ hσ0 a]; exact hσS _
    · intro σ₁ _ σ₂ _ h; exact congrArg Subtype.val ((fpfSplitEquiv k j hj0).injective h)
    · intro τ hτ
      have hτP : ∀ a, P (delPairEmb j hj0 a) (delPairEmb j hj0 (τ.1 a)) := (Finset.mem_filter.mp hτ).2
      let σsub := (fpfSplitEquiv k j hj0).symm τ
      refine ⟨σsub.1, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun x => ?_⟩, σsub.2⟩, ?_⟩
      · by_cases hx0 : x = 0
        · subst hx0; rw [σsub.2]; exact hP0j
        · by_cases hxj : x = j
          · have hσj : σsub.1.1 j = 0 :=
              (congrArg σsub.1.1 σsub.2.symm).trans (σsub.1.2.1 0)
            rw [hxj, hσj]; exact hPsym 0 j hP0j
          · obtain ⟨a, rfl⟩ := exists_delPairEmb_eq hj0 hx0 hxj
            have hemb := fpfSplitEquiv_apply_emb hj0 σsub.1 σsub.2 a
            rw [show fpfSplitEquiv k j hj0 ⟨σsub.1, σsub.2⟩ = τ from (fpfSplitEquiv k j hj0).apply_symm_apply τ] at hemb
            rw [← hemb]; exact hτP a
      · exact (fpfSplitEquiv k j hj0).apply_symm_apply τ
    · intro σ hσ; exact matchingWeight_fpfSplit K hj0 σ (Finset.mem_filter.mp hσ).2
  · refine Finset.sum_eq_zero fun σ hσ => ?_
    exfalso; exact hj ⟨(Finset.mem_filter.mp hσ).2 ▸ σ.2.2 0,
      (Finset.mem_filter.mp hσ).2 ▸ (Finset.mem_filter.mp (Finset.mem_filter.mp hσ).1).2 0⟩

/-- **Hafnian row-sum bound:** if `K ≥ 0` and every row sum `∑ j, K i j ≤ S` (`S ≥ 0`), then
`∑ σ : FPFInvolution k, matchingWeight K σ ≤ S ^ k`. -/
theorem hafnian_le_rowSum_pow :
    ∀ {k : ℕ} {K : Fin (2 * k) → Fin (2 * k) → ℝ} {S : ℝ}
      (_hK : ∀ i j, 0 ≤ K i j) (_hS : 0 ≤ S) (_hrow : ∀ i, ∑ j, K i j ≤ S),
      ∑ σ : FPFInvolution k, matchingWeight K σ ≤ S ^ k
  | 0, K, S, _, _, _ => by
    have hcard : (Finset.univ : Finset (FPFInvolution 0)).card = 1 := by
      have : Unique (FPFInvolution 0) :=
        { default := ⟨Equiv.refl _, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
          uniq := fun σ => Subtype.ext (Equiv.ext fun i => Fin.elim0 i) }
      exact Fintype.card_unique
    simp [matchingWeight_zero, hcard]
  | k + 1, K, S, hK, hS, hrow => by
    have hexp := sum_matchingWeight_filter_succ (k := k) (fun _ _ => True) (fun _ _ _ => trivial) K
    simp only [implies_true, Finset.filter_true, and_true] at hexp
    rw [hexp, pow_succ']
    calc ∑ j : Fin (2 * (k + 1)), (if hj : j ≠ 0 then
            K 0 j * ∑ τ : FPFInvolution k, matchingWeight (fun a b => K (delPairEmb j hj a) (delPairEmb j hj b)) τ else 0)
        ≤ ∑ j : Fin (2 * (k + 1)), K 0 j * S ^ k := by
          refine Finset.sum_le_sum fun j _ => ?_
          split_ifs with hj
          · refine mul_le_mul_of_nonneg_left ?_ (hK 0 j)
            refine hafnian_le_rowSum_pow (fun a b => hK _ _) hS fun a => ?_
            calc ∑ b : Fin (2 * k), K (delPairEmb j hj a) (delPairEmb j hj b)
                = ∑ y ∈ Finset.univ.image (delPairEmb j hj), K (delPairEmb j hj a) y :=
                  (Finset.sum_image (fun x _ y _ h => (delPairEmb j hj).injective h)).symm
              _ ≤ ∑ y : Fin (2 * (k + 1)), K (delPairEmb j hj a) y :=
                  Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => hK _ _)
              _ ≤ S := hrow _
          · exact mul_nonneg (hK 0 j) (pow_nonneg hS k)
      _ = (∑ j : Fin (2 * (k + 1)), K 0 j) * S ^ k := (Finset.sum_mul _ _ _).symm
      _ ≤ S * S ^ k := mul_le_mul_of_nonneg_right (hrow 0) (pow_nonneg hS k)

/-! ### 2. Generalized `d`-Fold Hölder and Vertex-by-Vertex Multigraph Hölder Inequality -/

private lemma lintegral_finset_prod_rpow_le {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    {μ : Measure α} {d : ℕ} (hd : 1 ≤ d) :
    ∀ (s : Finset ι), s.Nonempty → ∀ {f : ι → α → ℝ≥0∞}, (∀ i ∈ s, AEMeasurable (f i) μ) →
      (∫⁻ x, (∏ i ∈ s, f i x) ^ ((d : ℝ) / (s.card : ℝ)) ∂μ) ^ ((s.card : ℝ) / (d : ℝ)) ≤
        ∏ i ∈ s, (∫⁻ x, (f i x) ^ (d : ℝ) ∂μ) ^ ((1 : ℝ) / (d : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  intro s
  induction s using Finset.induction_on with
  | empty => intro hne; exact (Finset.not_nonempty_empty hne).elim
  | insert a t ha ih =>
    intro _ f hf
    by_cases ht : t.Nonempty
    · set m : ℕ := t.card
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr ht.card_pos
      have hcard : ((insert a t).card : ℝ) = (m : ℝ) + 1 := by rw [Finset.card_insert_of_notMem ha]; push_cast; rfl
      have hfa : AEMeasurable (f a) μ := hf a (Finset.mem_insert_self a t)
      have hft : AEMeasurable (fun x => ∏ i ∈ t, f i x) μ :=
        Finset.aemeasurable_fun_prod t fun i hi => hf i (Finset.mem_insert_of_mem hi)
      have hpq : Real.HolderConjugate ((m : ℝ) + 1) (((m : ℝ) + 1) / (m : ℝ)) := by
        rw [Real.holderConjugate_iff]
        exact ⟨by linarith, by field_simp [hm_pos.ne', (by linarith : (m : ℝ) + 1 ≠ 0)]; ring⟩
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
        (hfa.pow_const ((d : ℝ) / ((m : ℝ) + 1))) (hft.pow_const ((d : ℝ) / ((m : ℝ) + 1)))
      have hmul_eq : (fun x => (∏ i ∈ insert a t, f i x) ^ ((d : ℝ) / ((insert a t).card : ℝ))) =
          (fun x => (f a x) ^ ((d : ℝ) / ((m : ℝ) + 1))) * (fun x => (∏ i ∈ t, f i x) ^ ((d : ℝ) / ((m : ℝ) + 1))) :=
        funext fun x => by
          rw [hcard, Finset.prod_insert ha, Pi.mul_apply, ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      have hFpow : ∀ x, ((f a x) ^ ((d : ℝ) / ((m : ℝ) + 1))) ^ ((m : ℝ) + 1) = (f a x) ^ (d : ℝ) := fun x => by
        rw [← ENNReal.rpow_mul, div_mul_cancel₀ _ (by linarith)]
      have hGpow : ∀ x, ((∏ i ∈ t, f i x) ^ ((d : ℝ) / ((m : ℝ) + 1))) ^ (((m : ℝ) + 1) / (m : ℝ)) =
          (∏ i ∈ t, f i x) ^ ((d : ℝ) / (m : ℝ)) := fun x => by
        rw [← ENNReal.rpow_mul, div_mul_div_cancel₀ (by linarith : (m : ℝ) + 1 ≠ 0)]
      simp_rw [hFpow, hGpow] at hhold
      rw [hmul_eq, hcard, Finset.prod_insert ha]
      have hr := ENNReal.rpow_le_rpow hhold (by positivity : (0 : ℝ) ≤ ((m : ℝ) + 1) / (d : ℝ))
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
        show (1 : ℝ) / ((m : ℝ) + 1) * (((m : ℝ) + 1) / (d : ℝ)) = 1 / (d : ℝ) by field_simp [hd_pos.ne', (by linarith : (m : ℝ) + 1 ≠ 0)],
        show (1 : ℝ) / (((m : ℝ) + 1) / (m : ℝ)) * (((m : ℝ) + 1) / (d : ℝ)) = (m : ℝ) / (d : ℝ) by
          field_simp [hd_pos.ne', hm_pos.ne', (by linarith : (m : ℝ) + 1 ≠ 0)]] at hr
      exact hr.trans (by gcongr; exact ih ht fun i hi => hf i (Finset.mem_insert_of_mem hi))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht; simp [div_one]

/-- **Generalized `d`-fold Hölder inequality** on a probability space (`ℝ≥0∞`):
for `1 ≤ d` and `s.card ≤ d`, `∫⁻ ∏_{i ∈ s} f_i ∂μ ≤ ∏_{i ∈ s} (∫⁻ f_i^d ∂μ)^{1/d}`. -/
theorem lintegral_finset_prod_le_prod_rpow {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    {μ : Measure α} [IsProbabilityMeasure μ] {d : ℕ} (hd : 1 ≤ d)
    {s : Finset ι} (hcard : s.card ≤ d) {f : ι → α → ℝ≥0∞} (hf : ∀ i ∈ s, AEMeasurable (f i) μ) :
    ∫⁻ x, (∏ i ∈ s, f i x) ∂μ ≤ ∏ i ∈ s, (∫⁻ x, (f i x) ^ d ∂μ) ^ ((1 : ℝ) / (d : ℝ)) := by
  simp_rw [← ENNReal.rpow_natCast]
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simp
  · have hmain := lintegral_finset_prod_rpow_le hd s hne hf
    rcases eq_or_lt_of_le hcard with heq | hlt
    · rw [heq, div_self (Nat.cast_ne_zero.mpr (by omega)), ENNReal.rpow_one] at hmain
      simpa [ENNReal.rpow_one] using hmain
    · have hk_pos : (0 : ℝ) < (s.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
      have hpq : Real.HolderConjugate ((d : ℝ) / (s.card : ℝ)) ((d : ℝ) / ((d : ℝ) - (s.card : ℝ))) := by
        rw [Real.holderConjugate_iff]
        refine ⟨(one_lt_div hk_pos).mpr (Nat.cast_lt.mpr hlt), ?_⟩
        field_simp [hd_pos.ne', hk_pos.ne', (by linarith [Nat.cast_lt (α := ℝ).mpr hlt] : (d : ℝ) - (s.card : ℝ) ≠ 0)]; ring
      have hhold := ENNReal.lintegral_mul_le_Lp_mul_Lq μ hpq
        (Finset.aemeasurable_fun_prod s hf) (aemeasurable_const (b := (1 : ℝ≥0∞)))
      simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, measure_univ, one_div_div] at hhold
      exact hhold.trans hmain

private lemma multigraph_lintegral_aux {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    {d : ℕ} (hd : 1 ≤ d) :
    ∀ {V : ℕ} (ν : Fin V → Measure α) [∀ v, IsProbabilityMeasure (ν v)]
      (E S : Finset ι) (_hdisj : Disjoint E S)
      (u w loc : ι → Fin V) (_hne : ∀ e ∈ E, u e ≠ w e)
      (F : ι → α → α → ℝ≥0∞) (_hF : ∀ e ∈ E, Measurable (Function.uncurry (F e)))
      (G : ι → α → ℝ≥0∞) (_hG : ∀ s ∈ S, Measurable (G s))
      (_hdeg : ∀ v : Fin V, (E.filter (fun e => u e = v ∨ w e = v)).card + (S.filter (fun s => loc s = v)).card ≤ d),
      ∫⁻ x : Fin V → α, (∏ e ∈ E, F e (x (u e)) (x (w e))) * (∏ s ∈ S, G s (x (loc s))) ∂(Measure.pi ν) ≤
        (∏ e ∈ E, (∫⁻ p : α × α, (F e p.1 p.2) ^ d ∂((ν (u e)).prod (ν (w e)))) ^ ((1 : ℝ) / (d : ℝ))) *
        (∏ s ∈ S, (∫⁻ z : α, (G s z) ^ d ∂(ν (loc s))) ^ ((1 : ℝ) / (d : ℝ))) := by
  intro V
  induction V with
  | zero =>
    intro ν _ E S _ u _ loc _ F _ G _ _
    have hE : E = ∅ := Finset.eq_empty_of_forall_notMem fun e _ => Fin.elim0 (u e)
    have hS : S = ∅ := Finset.eq_empty_of_forall_notMem fun s _ => Fin.elim0 (loc s)
    subst hE hS; simp
  | succ V ih =>
    intro ν _ E S hdisj u w loc hne F hF G hG hdeg
    let ν' : Fin V → Measure α := fun j => ν j.succ
    have hmp := (measurePreserving_piFinSuccAbove ν 0).symm
    let cons (y : α) (x' : Fin V → α) : Fin (V + 1) → α := Fin.cons y x'
    have hmeas_all : Measurable (fun x : Fin (V + 1) → α =>
        (∏ e ∈ E, F e (x (u e)) (x (w e))) * (∏ s ∈ S, G s (x (loc s)))) :=
      (Finset.measurable_fun_prod E fun e he => by
        change Measurable (Function.uncurry (F e) ∘ fun x : Fin (V + 1) → α => (x (u e), x (w e)))
        exact (hF e he).comp ((measurable_pi_apply (u e)).prodMk (measurable_pi_apply (w e)))).mul
      (Finset.measurable_fun_prod S fun s hs => (hG s hs).comp (measurable_pi_apply (loc s)))
    have hsplit_int : ∫⁻ x : Fin (V + 1) → α, (∏ e ∈ E, F e (x (u e)) (x (w e))) * (∏ s ∈ S, G s (x (loc s))) ∂(Measure.pi ν) =
        ∫⁻ x' : Fin V → α, (∫⁻ y : α,
          (∏ e ∈ E, F e (cons y x' (u e)) (cons y x' (w e))) * (∏ s ∈ S, G s (cons y x' (loc s))) ∂(ν 0)) ∂(Measure.pi ν') := by
      rw [← hmp.lintegral_comp_emb (MeasurableEquiv.piFinSuccAbove (fun _ => α) 0).symm.measurableEmbedding]
      have hν' : (fun j : Fin V => ν ((0 : Fin (V + 1)).succAbove j)) = ν' := funext fun j => by simp [ν']
      have hsymm := lintegral_prod_symm (μ := ν 0) (ν := Measure.pi ν') _
        (hmeas_all.comp (MeasurableEquiv.piFinSuccAbove (fun _ => α) 0).symm.measurable).aemeasurable
      simp only [Function.comp_apply] at hsymm; rw [hν', hsymm]
      refine lintegral_congr fun x' => lintegral_congr fun y => ?_
      have heq : (MeasurableEquiv.piFinSuccAbove (fun _ => α) 0).symm (y, x') = cons y x' := by ext i; simp [cons]
      rw [heq]
    rcases V with _ | V'
    · have hE : E = ∅ := Finset.eq_empty_of_forall_notMem fun e he =>
        hne e he ((Fin.eq_zero (u e)).trans (Fin.eq_zero (w e)).symm)
      subst hE
      have hloc : ∀ s ∈ S, loc s = 0 := fun s _ => Fin.eq_zero (loc s)
      have hScard : S.card ≤ d := by have h0 := hdeg 0; simp [Finset.filter_true_of_mem hloc] at h0; exact h0
      rw [hsplit_int]; simp only [Finset.prod_empty, one_mul]
      have hconst : ∀ x' : Fin 0 → α,
          ∫⁻ y : α, (∏ s ∈ S, G s (cons y x' (loc s))) ∂(ν 0) = ∫⁻ y : α, (∏ s ∈ S, G s y) ∂(ν 0) :=
        fun x' => lintegral_congr fun y => Finset.prod_congr rfl fun s hs => by rw [hloc s hs]; simp [cons]
      simp_rw [hconst, lintegral_const, measure_univ, mul_one]
      exact (lintegral_finset_prod_le_prod_rpow hd hScard fun s hs => (hG s hs).aemeasurable).trans_eq
        (Finset.prod_congr rfl fun s hs => by rw [hloc s hs])
    · let E₀ := E.filter (fun e => u e = 0 ∨ w e = 0)
      let E' := E.filter (fun e => ¬ (u e = 0 ∨ w e = 0))
      let S₀ := S.filter (fun s => loc s = 0); let S' := S.filter (fun s => loc s ≠ 0)
      let predOr : Fin (V' + 2) → Fin (V' + 1) := fun v => if h : v ≠ 0 then v.pred h else 0
      have hsucc : ∀ {v : Fin (V' + 2)}, v ≠ 0 → (predOr v).succ = v := fun hv => by simp [predOr, hv]
      have hpeq : ∀ {v : Fin (V' + 2)} {j : Fin (V' + 1)}, v ≠ 0 → (predOr v = j ↔ v = j.succ) := fun hv =>
        ⟨fun h => by rw [← h, hsucc hv], fun h => Fin.succ_injective _ (by rw [hsucc hv, h])⟩
      let u' (e : ι) := predOr (u e); let w' (e : ι) := predOr (w e)
      let other (e : ι) := if u e = 0 then w' e else u' e
      let H (e : ι) (z y : α) := if u e = 0 then F e y z else F e z y
      have hH_meas : ∀ e ∈ E₀, Measurable (Function.uncurry (H e)) := fun e he => by
        by_cases hu : u e = 0
        · exact (show Function.uncurry (H e) = Function.uncurry (F e) ∘ Prod.swap by ext ⟨z, y⟩; simp [H, hu]) ▸
            (hF e (Finset.mem_filter.mp he).1).comp measurable_swap
        · exact (show Function.uncurry (H e) = Function.uncurry (F e) by ext ⟨z, y⟩; simp [H, hu]) ▸
            hF e (Finset.mem_filter.mp he).1
      let loc' (i : ι) := if i ∈ E₀ then other i else predOr (loc i)
      let G' (i : ι) (z : α) := if i ∈ E₀ then (∫⁻ y : α, (H i z y) ^ d ∂(ν 0)) ^ ((1 : ℝ) / (d : ℝ)) else G i z
      have hdisj_E₀S₀ : Disjoint E₀ S₀ := hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hdisj_E'S' : Disjoint E' S' := hdisj.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      have hdisj_E'E₀ : Disjoint E' E₀ := Finset.disjoint_filter.mpr fun _ _ h1 h2 => h1 h2
      have hdisj_S'E₀ : Disjoint S' E₀ := hdisj.symm.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      set C₀ : ℝ≥0∞ := ∏ s ∈ S₀, (∫⁻ y : α, (G s y) ^ d ∂(ν 0)) ^ ((1 : ℝ) / (d : ℝ))
      have hinner : ∀ x' : Fin (V' + 1) → α,
          ∫⁻ y : α, (∏ e ∈ E, F e (cons y x' (u e)) (cons y x' (w e))) * (∏ s ∈ S, G s (cons y x' (loc s))) ∂(ν 0) ≤
          C₀ * ((∏ e ∈ E', F e (x' (u' e)) (x' (w' e))) * (∏ i ∈ S' ∪ E₀, G' i (x' (loc' i)))) := fun x' => by
        have hrew : ∀ y : α,
            (∏ e ∈ E, F e (cons y x' (u e)) (cons y x' (w e))) * (∏ s ∈ S, G s (cons y x' (loc s))) =
            ((∏ e ∈ E', F e (x' (u' e)) (x' (w' e))) * (∏ s ∈ S', G s (x' (predOr (loc s))))) *
            (∏ i ∈ E₀ ∪ S₀, (if i ∈ E₀ then H i (x' (other i)) y else G i y)) := fun y => by
          rw [← Finset.prod_filter_mul_prod_filter_not E (fun e => u e = 0 ∨ w e = 0),
              ← Finset.prod_filter_mul_prod_filter_not S (fun s => loc s = 0), Finset.prod_union hdisj_E₀S₀]
          have h1 : ∏ e ∈ E₀, F e (cons y x' (u e)) (cons y x' (w e)) =
              ∏ i ∈ E₀, (if i ∈ E₀ then H i (x' (other i)) y else G i y) :=
            Finset.prod_congr rfl fun e he => by
              rcases Finset.mem_filter.mp he with ⟨heE, hu0 | hw0⟩
              · have hwne : w e ≠ 0 := by rw [← hu0]; exact (hne e heE).symm
                have hw' : w e = (w' e).succ := (hsucc hwne).symm
                simp only [he, ↓reduceIte, H, other, hu0, cons]
                rw [hw', Fin.cons_zero, Fin.cons_succ]
              · by_cases hu0 : u e = 0
                · exact absurd (hu0.trans hw0.symm) (hne e heE)
                · have hu' : u e = (u' e).succ := (hsucc hu0).symm
                  simp only [he, ↓reduceIte, H, other, hu0, cons]
                  rw [hu', hw0, Fin.cons_zero, Fin.cons_succ]
          have h2 : ∏ e ∈ E', F e (cons y x' (u e)) (cons y x' (w e)) = ∏ e ∈ E', F e (x' (u' e)) (x' (w' e)) :=
            Finset.prod_congr rfl fun e he => by
              have hnot := (Finset.mem_filter.mp he).2; push Not at hnot
              have hu' : u e = (u' e).succ := (hsucc hnot.1).symm
              have hw' : w e = (w' e).succ := (hsucc hnot.2).symm
              simp only [cons]; rw [hu', hw', Fin.cons_succ, Fin.cons_succ]
          have h3 : ∏ s ∈ S₀, G s (cons y x' (loc s)) = ∏ i ∈ S₀, (if i ∈ E₀ then H i (x' (other i)) y else G i y) :=
            Finset.prod_congr rfl fun s hs => by simp [cons, Finset.disjoint_right.mp hdisj_E₀S₀ hs, (Finset.mem_filter.mp hs).2]
          have h4 : ∏ s ∈ S', G s (cons y x' (loc s)) = ∏ s ∈ S', G s (x' (predOr (loc s))) :=
            Finset.prod_congr rfl fun s hs => by
              conv_lhs => rw [← hsucc (Finset.mem_filter.mp hs).2]
              simp only [cons, Fin.cons_succ]
          rw [h1, h2, h3, h4]; ring
        simp_rw [hrew]
        have hf_meas : ∀ i ∈ E₀ ∪ S₀, Measurable (fun y : α => if i ∈ E₀ then H i (x' (other i)) y else G i y) := fun i hi => by
          by_cases hiE : i ∈ E₀
          · simp only [hiE, ↓reduceIte]
            change Measurable (Function.uncurry (H i) ∘ fun y : α => (x' (other i), y))
            exact (hH_meas i hiE).comp (measurable_const.prodMk measurable_id)
          · simpa [hiE] using hG i (Finset.mem_filter.mp ((Finset.mem_union.mp hi).resolve_left hiE)).1
        rw [lintegral_const_mul _ (Finset.measurable_fun_prod _ hf_meas)]
        have hhold := lintegral_finset_prod_le_prod_rpow (μ := ν 0) hd
          (by rw [Finset.card_union_of_disjoint hdisj_E₀S₀]; exact hdeg 0) (fun i hi => (hf_meas i hi).aemeasurable)
        have hsplit : (∏ i ∈ E₀ ∪ S₀, (∫⁻ y : α, (if i ∈ E₀ then H i (x' (other i)) y else G i y) ^ d ∂(ν 0)) ^ ((1 : ℝ) / (d : ℝ))) =
            (∏ e ∈ E₀, G' e (x' (loc' e))) * C₀ := by
          rw [Finset.prod_union hdisj_E₀S₀]
          exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun e he => by simp [G', loc', he])
            (Finset.prod_congr rfl fun s hs => by simp [Finset.disjoint_right.mp hdisj_E₀S₀ hs])
        rw [hsplit] at hhold
        have hS'E₀ : (∏ s ∈ S', G s (x' (predOr (loc s)))) * (∏ e ∈ E₀, G' e (x' (loc' e))) =
            ∏ i ∈ S' ∪ E₀, G' i (x' (loc' i)) := by
          rw [Finset.prod_union hdisj_S'E₀]
          exact congrArg (· * _) (Finset.prod_congr rfl fun s hs => by simp [G', loc', Finset.disjoint_left.mp hdisj_S'E₀ hs])
        calc _ ≤ ((∏ e ∈ E', F e (x' (u' e)) (x' (w' e))) * (∏ s ∈ S', G s (x' (predOr (loc s))))) *
              ((∏ e ∈ E₀, G' e (x' (loc' e))) * C₀) := by gcongr
          _ = C₀ * ((∏ e ∈ E', F e (x' (u' e)) (x' (w' e))) *
              ((∏ s ∈ S', G s (x' (predOr (loc s)))) * (∏ e ∈ E₀, G' e (x' (loc' e))))) := by ring
          _ = _ := by rw [hS'E₀]
      have hG'_meas : ∀ i ∈ S' ∪ E₀, Measurable (G' i) := fun i hi => by
        by_cases hiE : i ∈ E₀
        · simpa [G', hiE] using ((hH_meas i hiE).pow_const d).lintegral_prod_right'.pow_const _
        · simpa [G', hiE] using hG i (Finset.mem_filter.mp ((Finset.mem_union.mp hi).resolve_right hiE)).1
      have hF'_meas : ∀ e ∈ E', Measurable (Function.uncurry (F e)) := fun e he => hF e (Finset.mem_filter.mp he).1
      have hne' : ∀ e ∈ E', u' e ≠ w' e := fun e he h => by
        rcases Finset.mem_filter.mp he with ⟨heE, hnot⟩; push Not at hnot
        exact hne e heE (by rw [← hsucc hnot.1, ← hsucc hnot.2]; exact congrArg Fin.succ h)
      have hdeg' : ∀ j : Fin (V' + 1),
          (E'.filter (fun e => u' e = j ∨ w' e = j)).card + ((S' ∪ E₀).filter (fun i => loc' i = j)).card ≤ d := fun j => by
        rw [Finset.filter_union, Finset.card_union_of_disjoint (hdisj_S'E₀.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _))]
        have hE_eq : E'.filter (fun e => u' e = j ∨ w' e = j) ∪ E₀.filter (fun e => loc' e = j) =
            E.filter (fun e => u e = j.succ ∨ w e = j.succ) := by
          ext e; simp only [Finset.mem_union, Finset.mem_filter, E', E₀]; constructor
          · rintro (⟨⟨heE, hnot⟩, hm⟩ | ⟨⟨heE, hu0 | hw0⟩, hloc⟩)
            · push Not at hnot; exact ⟨heE, hm.imp (hpeq hnot.1).mp (hpeq hnot.2).mp⟩
            · have he0 : e ∈ E₀ := Finset.mem_filter.mpr ⟨heE, Or.inl hu0⟩
              have hwne : w e ≠ 0 := by rw [← hu0]; exact (hne e heE).symm
              simp only [loc', he0, ↓reduceIte, other, hu0] at hloc
              exact ⟨heE, Or.inr ((hpeq hwne).mp hloc)⟩
            · have he0 : e ∈ E₀ := Finset.mem_filter.mpr ⟨heE, Or.inr hw0⟩
              have hune : u e ≠ 0 := by rw [← hw0]; exact hne e heE
              simp only [loc', he0, ↓reduceIte, other, hune] at hloc
              exact ⟨heE, Or.inl ((hpeq hune).mp hloc)⟩
          · rintro ⟨heE, hu | hw⟩
            · have hune : u e ≠ 0 := hu ▸ Fin.succ_ne_zero j
              by_cases hw0 : w e = 0
              · right; have he0 : e ∈ E₀ := Finset.mem_filter.mpr ⟨heE, Or.inr hw0⟩
                exact ⟨⟨heE, Or.inr hw0⟩, by simp [loc', he0, other, hune, u', (hpeq hune).mpr hu]⟩
              · left; exact ⟨⟨heE, by push Not; exact ⟨hune, hw0⟩⟩, Or.inl ((hpeq hune).mpr hu)⟩
            · have hwne : w e ≠ 0 := hw ▸ Fin.succ_ne_zero j
              by_cases hu0 : u e = 0
              · right; have he0 : e ∈ E₀ := Finset.mem_filter.mpr ⟨heE, Or.inl hu0⟩
                exact ⟨⟨heE, Or.inl hu0⟩, by simp [loc', he0, other, hu0, w', (hpeq hwne).mpr hw]⟩
              · left; exact ⟨⟨heE, by push Not; exact ⟨hu0, hwne⟩⟩, Or.inr ((hpeq hwne).mpr hw)⟩
        have hS_eq : S'.filter (fun s => loc' s = j) = S.filter (fun s => loc s = j.succ) := by
          ext s; simp only [Finset.mem_filter, S']; constructor
          · rintro ⟨⟨hsS, hsne⟩, hloc⟩
            have hsnot : s ∉ E₀ := Finset.disjoint_left.mp hdisj_S'E₀ (Finset.mem_filter.mpr ⟨hsS, hsne⟩)
            simp only [loc', hsnot, ↓reduceIte] at hloc; exact ⟨hsS, (hpeq hsne).mp hloc⟩
          · rintro ⟨hsS, hloc⟩
            have hsne : loc s ≠ 0 := hloc ▸ Fin.succ_ne_zero j
            have hsnot : s ∉ E₀ := Finset.disjoint_left.mp hdisj_S'E₀ (Finset.mem_filter.mpr ⟨hsS, hsne⟩)
            exact ⟨⟨hsS, hsne⟩, by simp [loc', hsnot, (hpeq hsne).mpr hloc]⟩
        have hcard_E : (E'.filter (fun e => u' e = j ∨ w' e = j)).card + (E₀.filter (fun e => loc' e = j)).card =
            (E.filter (fun e => u e = j.succ ∨ w e = j.succ)).card := by
          rw [← Finset.card_union_of_disjoint (hdisj_E'E₀.mono (Finset.filter_subset _ _) (Finset.filter_subset _ _)), hE_eq]
        rw [hS_eq]; have hdj := hdeg j.succ; omega
      have hmeas_new : Measurable (fun x' : Fin (V' + 1) → α =>
          (∏ e ∈ E', F e (x' (u' e)) (x' (w' e))) * (∏ i ∈ S' ∪ E₀, G' i (x' (loc' i)))) :=
        (Finset.measurable_fun_prod E' fun e he => by
          change Measurable (Function.uncurry (F e) ∘ fun x' : Fin (V' + 1) → α => (x' (u' e), x' (w' e)))
          exact (hF'_meas e he).comp ((measurable_pi_apply (u' e)).prodMk (measurable_pi_apply (w' e)))).mul
        (Finset.measurable_fun_prod (S' ∪ E₀) fun i hi => (hG'_meas i hi).comp (measurable_pi_apply (loc' i)))
      have hih := ih ν' E' (S' ∪ E₀) (Finset.disjoint_union_right.mpr ⟨hdisj_E'S', hdisj_E'E₀⟩)
        u' w' loc' hne' F hF'_meas G' hG'_meas hdeg'
      have hE₀_norm : ∀ e ∈ E₀,
          (∫⁻ z : α, (G' e z) ^ d ∂(ν' (loc' e))) ^ ((1 : ℝ) / (d : ℝ)) =
          (∫⁻ p : α × α, (F e p.1 p.2) ^ d ∂((ν (u e)).prod (ν (w e)))) ^ ((1 : ℝ) / (d : ℝ)) := fun e he => by
        have hpow : ∀ z, (G' e z) ^ d = ∫⁻ y : α, (H e z y) ^ d ∂(ν 0) := fun z => by
          simp only [G', he, ↓reduceIte]
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)), ENNReal.rpow_one]
        simp_rw [hpow]; simp only [loc', he, ↓reduceIte]; congr 1
        rcases Finset.mem_filter.mp he with ⟨heE, hu0 | hw0⟩
        · have hwne : w e ≠ 0 := by rw [← hu0]; exact (hne e heE).symm
          rw [show ν' (other e) = ν (w e) by simp [ν', other, hu0, w', hsucc hwne], hu0]
          simp_rw [show ∀ z y, H e z y = F e y z from fun z y => by simp [H, hu0]]
          exact (lintegral_prod_symm (fun p : α × α => (F e p.1 p.2) ^ d) ((hF e heE).pow_const d).aemeasurable).symm
        · have hune : u e ≠ 0 := by rw [← hw0]; exact hne e heE
          rw [show ν' (other e) = ν (u e) by simp [ν', other, hune, u', hsucc hune], hw0]
          simp_rw [show ∀ z y, H e z y = F e z y from fun z y => by simp [H, hune]]
          exact (lintegral_prod (fun p : α × α => (F e p.1 p.2) ^ d) ((hF e heE).pow_const d).aemeasurable).symm
      have hE'_norm : ∏ e ∈ E', (∫⁻ p : α × α, (F e p.1 p.2) ^ d ∂((ν' (u' e)).prod (ν' (w' e)))) ^ ((1 : ℝ) / (d : ℝ)) =
          ∏ e ∈ E', (∫⁻ p : α × α, (F e p.1 p.2) ^ d ∂((ν (u e)).prod (ν (w e)))) ^ ((1 : ℝ) / (d : ℝ)) :=
        Finset.prod_congr rfl fun e he => by
          have hnot := (Finset.mem_filter.mp he).2; push Not at hnot; simp [ν', u', w', hsucc hnot.1, hsucc hnot.2]
      have hS'_norm : ∏ s ∈ S', (∫⁻ z : α, (G' s z) ^ d ∂(ν' (loc' s))) ^ ((1 : ℝ) / (d : ℝ)) =
          ∏ s ∈ S', (∫⁻ z : α, (G s z) ^ d ∂(ν (loc s))) ^ ((1 : ℝ) / (d : ℝ)) :=
        Finset.prod_congr rfl fun s hs => by simp [G', loc', Finset.disjoint_left.mp hdisj_S'E₀ hs, ν', hsucc (Finset.mem_filter.mp hs).2]
      rw [hsplit_int]
      calc _ ≤ ∫⁻ x' : Fin (V' + 1) → α, C₀ * ((∏ e ∈ E', F e (x' (u' e)) (x' (w' e))) * (∏ i ∈ S' ∪ E₀, G' i (x' (loc' i)))) ∂(Measure.pi ν') := lintegral_mono hinner
        _ = C₀ * ∫⁻ x' : Fin (V' + 1) → α, (∏ e ∈ E', F e (x' (u' e)) (x' (w' e))) * (∏ i ∈ S' ∪ E₀, G' i (x' (loc' i))) ∂(Measure.pi ν') := lintegral_const_mul _ hmeas_new
        _ ≤ C₀ * ((∏ e ∈ E', (∫⁻ p : α × α, (F e p.1 p.2) ^ d ∂((ν' (u' e)).prod (ν' (w' e)))) ^ ((1 : ℝ) / (d : ℝ))) *
              (∏ i ∈ S' ∪ E₀, (∫⁻ z : α, (G' i z) ^ d ∂(ν' (loc' i))) ^ ((1 : ℝ) / (d : ℝ)))) := by gcongr
        _ = (∏ e ∈ E, (∫⁻ p : α × α, (F e p.1 p.2) ^ d ∂((ν (u e)).prod (ν (w e)))) ^ ((1 : ℝ) / (d : ℝ))) *
            (∏ s ∈ S, (∫⁻ z : α, (G s z) ^ d ∂(ν (loc s))) ^ ((1 : ℝ) / (d : ℝ))) := by
            rw [Finset.prod_union hdisj_S'E₀, hE'_norm, hS'_norm, Finset.prod_congr rfl hE₀_norm,
                show C₀ = ∏ s ∈ S₀, (∫⁻ z : α, (G s z) ^ d ∂(ν (loc s))) ^ ((1 : ℝ) / (d : ℝ)) from
                  Finset.prod_congr rfl fun s hs => by rw [(Finset.mem_filter.mp hs).2],
                ← Finset.prod_filter_mul_prod_filter_not E (fun e => u e = 0 ∨ w e = 0),
                ← Finset.prod_filter_mul_prod_filter_not S (fun s => loc s = 0)]; ring

/-- **Vertex-by-vertex `d`-regular multigraph Hölder inequality (`ℝ≥0∞`):**
for any finite loopless multigraph `(Fin V, E)` of maximum vertex degree `≤ d` (`1 ≤ d`),
probability measures `ν`, and measurable `ℝ≥0∞` edge kernels `F e`, the `Measure.pi ν` integral of
`∏_{e ∈ E} F e (x (u e)) (x (w e))` is bounded by the product of their pairwise `L^d` norms. -/
theorem multigraph_lintegral_le_prod_Lp {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    {V d : ℕ} (hd : 1 ≤ d) (ν : Fin V → Measure α) [∀ v, IsProbabilityMeasure (ν v)]
    (E : Finset ι) (u w : ι → Fin V) (hne : ∀ e ∈ E, u e ≠ w e)
    (F : ι → α → α → ℝ≥0∞) (hF : ∀ e ∈ E, Measurable (Function.uncurry (F e)))
    (hdeg : ∀ v : Fin V, (E.filter (fun e => u e = v ∨ w e = v)).card ≤ d) :
    ∫⁻ x : Fin V → α, (∏ e ∈ E, F e (x (u e)) (x (w e))) ∂(Measure.pi ν) ≤
      ∏ e ∈ E, (∫⁻ p : α × α, (F e p.1 p.2) ^ d ∂((ν (u e)).prod (ν (w e)))) ^ ((1 : ℝ) / (d : ℝ)) := by
  simpa using multigraph_lintegral_aux hd ν E ∅ (Finset.disjoint_empty_right E) u w u hne F hF
    (fun _ _ => 1) (fun _ h => (Finset.notMem_empty _ h).elim) (fun v => by simpa using hdeg v)

/-- **Vertex-by-vertex `d`-regular multigraph Hölder inequality (`ℝ`):**
non-negative measurable edge kernels in `L^d(ν_{u e} ⊗ ν_{w e})` have an integrable product on
`Measure.pi ν` bounded by the product of their pairwise `L^d` norms. -/
theorem multigraph_integral_le_prod_Lp {α ι : Type*} [MeasurableSpace α] [DecidableEq ι]
    {V d : ℕ} (hd : 1 ≤ d) (ν : Fin V → Measure α) [∀ v, IsProbabilityMeasure (ν v)]
    (E : Finset ι) (u w : ι → Fin V) (hne : ∀ e ∈ E, u e ≠ w e)
    (F : ι → α → α → ℝ) (hF_meas : ∀ e ∈ E, Measurable (Function.uncurry (F e)))
    (hF_nn : ∀ e ∈ E, ∀ x y, 0 ≤ F e x y)
    (hF_int : ∀ e ∈ E, Integrable (fun p : α × α => (F e p.1 p.2) ^ d) ((ν (u e)).prod (ν (w e))))
    (hdeg : ∀ v : Fin V, (E.filter (fun e => u e = v ∨ w e = v)).card ≤ d) :
    Integrable (fun x : Fin V → α => ∏ e ∈ E, F e (x (u e)) (x (w e))) (Measure.pi ν) ∧
    ∫ x : Fin V → α, (∏ e ∈ E, F e (x (u e)) (x (w e))) ∂(Measure.pi ν) ≤
      ∏ e ∈ E, (∫ p : α × α, (F e p.1 p.2) ^ d ∂((ν (u e)).prod (ν (w e)))) ^ ((1 : ℝ) / (d : ℝ)) := by
  let F' : ι → α → α → ℝ≥0∞ := fun e x y => ENNReal.ofReal (F e x y)
  have hbound := multigraph_lintegral_le_prod_Lp hd ν E u w hne F'
    (fun e he => ENNReal.measurable_ofReal.comp (hF_meas e he)) hdeg
  have hprod_eq : ∀ x : Fin V → α,
      ENNReal.ofReal (∏ e ∈ E, F e (x (u e)) (x (w e))) = ∏ e ∈ E, F' e (x (u e)) (x (w e)) := fun x =>
    ENNReal.ofReal_prod_of_nonneg fun e he => hF_nn e he _ _
  have hpow_eq : ∀ e ∈ E, (∫⁻ p : α × α, (F' e p.1 p.2) ^ d ∂((ν (u e)).prod (ν (w e)))) ^ ((1 : ℝ) / (d : ℝ)) =
      ENNReal.ofReal ((∫ p : α × α, (F e p.1 p.2) ^ d ∂((ν (u e)).prod (ν (w e)))) ^ ((1 : ℝ) / (d : ℝ))) := fun e he => by
    simp_rw [show ∀ p : α × α, (F' e p.1 p.2) ^ d = ENNReal.ofReal ((F e p.1 p.2) ^ d) from
      fun p => (ENNReal.ofReal_pow (hF_nn e he p.1 p.2) d).symm]
    rw [← ofReal_integral_eq_lintegral_ofReal (hF_int e he) (ae_of_all _ fun p => pow_nonneg (hF_nn e he p.1 p.2) d),
      ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun p : α × α => pow_nonneg (hF_nn e he p.1 p.2) d) (by positivity)]
  have hrhs_eq : (∏ e ∈ E, (∫⁻ p : α × α, (F' e p.1 p.2) ^ d ∂((ν (u e)).prod (ν (w e)))) ^ ((1 : ℝ) / (d : ℝ))) =
      ENNReal.ofReal (∏ e ∈ E, (∫ p : α × α, (F e p.1 p.2) ^ d ∂((ν (u e)).prod (ν (w e)))) ^ ((1 : ℝ) / (d : ℝ))) := by
    rw [Finset.prod_congr rfl hpow_eq, ENNReal.ofReal_prod_of_nonneg fun e he =>
      Real.rpow_nonneg (integral_nonneg fun p : α × α => pow_nonneg (hF_nn e he p.1 p.2) d) _]
  have hprod_meas : Measurable (fun x : Fin V → α => ∏ e ∈ E, F e (x (u e)) (x (w e))) :=
    Finset.measurable_fun_prod E fun e he =>
      show Measurable (Function.uncurry (F e) ∘ fun x : Fin V → α => (x (u e), x (w e))) from
        (hF_meas e he).comp ((measurable_pi_apply (u e)).prodMk (measurable_pi_apply (w e)))
  have hprod_nn : ∀ x : Fin V → α, 0 ≤ ∏ e ∈ E, F e (x (u e)) (x (w e)) := fun x => Finset.prod_nonneg fun e he => hF_nn e he _ _
  have hint : Integrable (fun x : Fin V → α => ∏ e ∈ E, F e (x (u e)) (x (w e))) (Measure.pi ν) :=
    ⟨hprod_meas.aestronglyMeasurable, by
      rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hprod_nn)]; simp_rw [hprod_eq]
      exact lt_of_le_of_lt (hbound.trans_eq hrhs_eq) ENNReal.ofReal_lt_top⟩
  refine ⟨hint, (ENNReal.ofReal_le_ofReal_iff (Finset.prod_nonneg fun e he =>
    Real.rpow_nonneg (integral_nonneg fun p : α × α => pow_nonneg (hF_nn e he p.1 p.2) d) _)).mp ?_⟩
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hprod_nn)]; simp_rw [hprod_eq]; exact hbound.trans_eq hrhs_eq

end

end EverythingIsALie.Bridge.Phi42D
