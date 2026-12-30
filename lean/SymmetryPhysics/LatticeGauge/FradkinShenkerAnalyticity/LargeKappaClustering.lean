/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity.LargeKappaSwitch

/-!
# Ambient 4D Duplicate-Lattice Exponential Clustering Bound

Builds on `LargeKappaSwitch.lean` to prove the duplicate-lattice defect-link switching bound
(`abs_defectConnCorr_le`) for truncated correlations of arbitrary pairs of bounded local
observables `f₁, f₂` supported on finite link sets `S₁, S₂ ⊆ LinkZ4`.
-/

open scoped BigOperators Real Topology
open Set Filter

namespace SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity

open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap

noncomputable section

/-- **Master Duplicate-Lattice Exponential Clustering Bound:** For any positive factorizing defect
weight `W` on `Λ` obeying `W A ≤ q ^ |A|` (`2^20 * q ≤ 1 / 2`) and any two bounded local
observables `f₁, f₂` supported on `S₁, S₂`, the truncated correlation decays exponentially in
`linkSetDistZ4 S₁ S₂`. -/
theorem abs_defectConnCorr_le {Λ S₁ S₂ : Finset LinkZ4}
    {W f₁ f₂ : Finset LinkZ4 → ℝ} {M₁ M₂ q : ℝ}
    (hM₁ : 0 ≤ M₁) (hM₂ : 0 ≤ M₂) (hq0 : 0 ≤ q) (hqSmall : (2 : ℝ) ^ 20 * q ≤ 1 / 2)
    (hWpos : ∀ D ⊆ Λ, 0 < W D)
    (hFact : ∀ A ⊆ Λ, ∀ R ⊆ Λ, (∀ a ∈ A, ∀ r ∈ R, ¬ linkAdjZ4 a r) → W (A ∪ R) = W A * W R)
    (hDecay : ∀ A ⊆ Λ, W A ≤ q ^ A.card)
    (hf₁B : ∀ D, |f₁ D| ≤ M₁) (hf₂B : ∀ D, |f₂ D| ≤ M₂)
    (hf₁Dep : ∀ D₁ D₂, D₁ ∩ S₁ = D₂ ∩ S₁ → f₁ D₁ = f₁ D₂)
    (hf₂Dep : ∀ D₁ D₂, D₁ ∩ S₂ = D₂ ∩ S₂ → f₂ D₁ = f₂ D₂) :
    let Z := ∑ D ∈ Λ.powerset, W D
    |(∑ D ∈ Λ.powerset, f₁ D * f₂ D * W D) / Z -
      ((∑ D ∈ Λ.powerset, f₁ D * W D) / Z) * ((∑ D ∈ Λ.powerset, f₂ D * W D) / Z)| ≤
      152 * M₁ * M₂ * (S₁.card : ℝ) * ((2 : ℝ) ^ 20 * q) ^ (linkSetDistZ4 S₁ S₂ - 1) := by
  classical
  intro Z
  have hZpos : 0 < Z := Finset.sum_pos (fun D hD => hWpos D (Finset.mem_powerset.mp hD))
    ⟨∅, Finset.mem_powerset.mpr (Finset.empty_subset _)⟩
  have hSplit : ∀ A ⊆ Λ, ∀ R ⊆ Λ, (∀ a ∈ A, ∀ r ∈ R, ¬ linkAdjZ4 a r) → W (A ∪ R) ≤ q ^ A.card * W R :=
    fun A hA R hR hSep => (hFact A hA R hR hSep).le.trans
      (mul_le_mul_of_nonneg_right (hDecay A hA) (hWpos R hR).le)
  set P := Λ.powerset ×ˢ Λ.powerset
  have hDup : (∑ D ∈ Λ.powerset, f₁ D * f₂ D * W D) / Z -
      ((∑ D ∈ Λ.powerset, f₁ D * W D) / Z) * ((∑ D ∈ Λ.powerset, f₂ D * W D) / Z) =
      (∑ x ∈ P, (f₁ x.1 - f₁ x.2) * (f₂ x.1 - f₂ x.2) * (W x.1 * W x.2)) / (2 * Z * Z) := by
    have hNum : ∑ x ∈ P, (f₁ x.1 - f₁ x.2) * (f₂ x.1 - f₂ x.2) * (W x.1 * W x.2) =
        2 * ((∑ D ∈ Λ.powerset, f₁ D * f₂ D * W D) * Z -
          (∑ D ∈ Λ.powerset, f₁ D * W D) * (∑ D ∈ Λ.powerset, f₂ D * W D)) := by
      have hExp : ∀ x : Finset LinkZ4 × Finset LinkZ4,
          (f₁ x.1 - f₁ x.2) * (f₂ x.1 - f₂ x.2) * (W x.1 * W x.2) =
          (f₁ x.1 * f₂ x.1 * W x.1) * W x.2 + W x.1 * (f₁ x.2 * f₂ x.2 * W x.2) -
          (f₁ x.1 * W x.1) * (f₂ x.2 * W x.2) - (f₂ x.1 * W x.1) * (f₁ x.2 * W x.2) := fun _ => by ring
      simp_rw [hExp]
      rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      have hP1 : ∑ x ∈ P, (f₁ x.1 * f₂ x.1 * W x.1) * W x.2 = (∑ D ∈ Λ.powerset, f₁ D * f₂ D * W D) * Z := by
        rw [Finset.sum_product, Finset.sum_mul]; exact Finset.sum_congr rfl fun D _ => by dsimp only; rw [← Finset.mul_sum]
      have hP2 : ∑ x ∈ P, W x.1 * (f₁ x.2 * f₂ x.2 * W x.2) = Z * (∑ D ∈ Λ.powerset, f₁ D * f₂ D * W D) := by
        rw [Finset.sum_product, Finset.sum_mul]; exact Finset.sum_congr rfl fun D _ => by dsimp only; rw [← Finset.mul_sum]
      have hP3 : ∑ x ∈ P, (f₁ x.1 * W x.1) * (f₂ x.2 * W x.2) = (∑ D ∈ Λ.powerset, f₁ D * W D) * (∑ D ∈ Λ.powerset, f₂ D * W D) := by
        rw [Finset.sum_product, Finset.sum_mul]; exact Finset.sum_congr rfl fun D _ => by dsimp only; rw [← Finset.mul_sum]
      have hP4 : ∑ x ∈ P, (f₂ x.1 * W x.1) * (f₁ x.2 * W x.2) = (∑ D ∈ Λ.powerset, f₂ D * W D) * (∑ D ∈ Λ.powerset, f₁ D * W D) := by
        rw [Finset.sum_product, Finset.sum_mul]; exact Finset.sum_congr rfl fun D _ => by dsimp only; rw [← Finset.mul_sum]
      rw [hP1, hP2, hP3, hP4]; ring
    rw [hNum]; field_simp [hZpos.ne']
  by_cases hDisj : Disjoint S₁ S₂
  · set Good := P.filter fun x => Disjoint (reachFrom S₁ (x.1 ∪ x.2)) S₂
    set BadP := P.filter fun x => ¬ Disjoint (reachFrom S₁ (x.1 ∪ x.2)) S₂
    have hGoodZero : ∑ x ∈ Good, (f₁ x.1 - f₁ x.2) * (f₂ x.1 - f₂ x.2) * (W x.1 * W x.2) = 0 := by
      let sw : Finset LinkZ4 × Finset LinkZ4 → Finset LinkZ4 × Finset LinkZ4 := fun x =>
        let C := reachFrom S₁ (x.1 ∪ x.2)
        ((x.1 \ C) ∪ (x.2 ∩ C), (x.2 \ C) ∪ (x.1 ∩ C))
      have hUnion : ∀ x, (sw x).1 ∪ (sw x).2 = x.1 ∪ x.2 := fun x => by
        ext e; simp only [sw, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto
      have hInv : ∀ x, sw (sw x) = x := fun x => by
        have hC : reachFrom S₁ ((sw x).1 ∪ (sw x).2) = reachFrom S₁ (x.1 ∪ x.2) := by rw [hUnion]
        apply Prod.ext <;> (ext e; simp only [sw, hC, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]; tauto)
      have hMem : ∀ x ∈ Good, sw x ∈ Good := fun x hx => by
        rcases Finset.mem_filter.mp hx with ⟨hP, hD⟩; rcases Finset.mem_product.mp hP with ⟨h1, h2⟩
        have hCsub : reachFrom S₁ (x.1 ∪ x.2) ⊆ Λ :=
          (reachFrom_subset _ _).trans (Finset.union_subset (Finset.mem_powerset.mp h1) (Finset.mem_powerset.mp h2))
        refine Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr
          (Finset.union_subset (Finset.sdiff_subset.trans (Finset.mem_powerset.mp h1)) (Finset.inter_subset_right.trans hCsub)),
          Finset.mem_powerset.mpr (Finset.union_subset (Finset.sdiff_subset.trans (Finset.mem_powerset.mp h2))
            (Finset.inter_subset_right.trans hCsub))⟩, by rw [hUnion]; exact hD⟩
      have hNeg : ∀ x ∈ Good, -((f₁ x.1 - f₁ x.2) * (f₂ x.1 - f₂ x.2) * (W x.1 * W x.2)) =
          (f₁ (sw x).1 - f₁ (sw x).2) * (f₂ (sw x).1 - f₂ (sw x).2) * (W (sw x).1 * W (sw x).2) := fun x hx => by
        rcases Finset.mem_filter.mp hx with ⟨hP, hD⟩; rcases Finset.mem_product.mp hP with ⟨h1, h2⟩
        have h1Sub := Finset.mem_powerset.mp h1; have h2Sub := Finset.mem_powerset.mp h2
        set C := reachFrom S₁ (x.1 ∪ x.2)
        have hCsub : C ⊆ Λ := (reachFrom_subset _ _).trans (Finset.union_subset h1Sub h2Sub)
        have hSep := reachFrom_separated S₁ (x.1 ∪ x.2)
        have hW1 : W x.1 = W (x.1 ∩ C) * W (x.1 \ C) := by
          conv_lhs => rw [← finset_inter_union_sdiff x.1 C]
          exact hFact _ (Finset.inter_subset_left.trans h1Sub) _ (Finset.sdiff_subset.trans h1Sub)
            fun a ha r hr => hSep a (Finset.mem_inter.mp ha).2 r
              (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp hr).1, (Finset.mem_sdiff.mp hr).2⟩)
        have hW2 : W x.2 = W (x.2 ∩ C) * W (x.2 \ C) := by
          conv_lhs => rw [← finset_inter_union_sdiff x.2 C]
          exact hFact _ (Finset.inter_subset_left.trans h2Sub) _ (Finset.sdiff_subset.trans h2Sub)
            fun a ha r hr => hSep a (Finset.mem_inter.mp ha).2 r
              (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mp hr).1, (Finset.mem_sdiff.mp hr).2⟩)
        have hW1' : W (sw x).1 = W (x.2 ∩ C) * W (x.1 \ C) := by
          change W ((x.1 \ C) ∪ (x.2 ∩ C)) = _; rw [Finset.union_comm]
          exact hFact _ (Finset.inter_subset_right.trans hCsub) _ (Finset.sdiff_subset.trans h1Sub)
            fun a ha r hr => hSep a (Finset.mem_inter.mp ha).2 r
              (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ (Finset.mem_sdiff.mp hr).1, (Finset.mem_sdiff.mp hr).2⟩)
        have hW2' : W (sw x).2 = W (x.1 ∩ C) * W (x.2 \ C) := by
          change W ((x.2 \ C) ∪ (x.1 ∩ C)) = _; rw [Finset.union_comm]
          exact hFact _ (Finset.inter_subset_right.trans hCsub) _ (Finset.sdiff_subset.trans h2Sub)
            fun a ha r hr => hSep a (Finset.mem_inter.mp ha).2 r
              (Finset.mem_sdiff.mpr ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mp hr).1, (Finset.mem_sdiff.mp hr).2⟩)
        have hf1a : f₁ (sw x).1 = f₁ x.2 := hf₁Dep _ _ (by
          ext e; simp only [sw, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
          exact ⟨fun ⟨h, heS⟩ => ⟨h.elim (fun ⟨h1e, hnc⟩ => absurd (inter_subset_reachFrom S₁ (x.1 ∪ x.2)
            (Finset.mem_inter.mpr ⟨heS, Finset.mem_union_left _ h1e⟩)) hnc) And.left, heS⟩,
            fun ⟨h2e, heS⟩ => ⟨Or.inr ⟨h2e, inter_subset_reachFrom S₁ (x.1 ∪ x.2)
              (Finset.mem_inter.mpr ⟨heS, Finset.mem_union_right _ h2e⟩)⟩, heS⟩⟩)
        have hf1b : f₁ (sw x).2 = f₁ x.1 := hf₁Dep _ _ (by
          ext e; simp only [sw, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
          exact ⟨fun ⟨h, heS⟩ => ⟨h.elim (fun ⟨h2e, hnc⟩ => absurd (inter_subset_reachFrom S₁ (x.1 ∪ x.2)
            (Finset.mem_inter.mpr ⟨heS, Finset.mem_union_right _ h2e⟩)) hnc) And.left, heS⟩,
            fun ⟨h1e, heS⟩ => ⟨Or.inr ⟨h1e, inter_subset_reachFrom S₁ (x.1 ∪ x.2)
              (Finset.mem_inter.mpr ⟨heS, Finset.mem_union_left _ h1e⟩)⟩, heS⟩⟩)
        have hf2a : f₂ (sw x).1 = f₂ x.1 := hf₂Dep _ _ (by
          ext e; simp only [sw, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
          exact ⟨fun ⟨h, heS2⟩ => ⟨h.elim And.left (fun ⟨_, hC⟩ => absurd hC (Finset.disjoint_right.mp hD heS2)), heS2⟩,
            fun ⟨h1e, heS2⟩ => ⟨Or.inl ⟨h1e, Finset.disjoint_right.mp hD heS2⟩, heS2⟩⟩)
        have hf2b : f₂ (sw x).2 = f₂ x.2 := hf₂Dep _ _ (by
          ext e; simp only [sw, Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff]
          exact ⟨fun ⟨h, heS2⟩ => ⟨h.elim And.left (fun ⟨_, hC⟩ => absurd hC (Finset.disjoint_right.mp hD heS2)), heS2⟩,
            fun ⟨h2e, heS2⟩ => ⟨Or.inl ⟨h2e, Finset.disjoint_right.mp hD heS2⟩, heS2⟩⟩)
        rw [hf1a, hf1b, hf2a, hf2b, hW1', hW2', hW1, hW2]; ring
      have hEq := Finset.sum_nbij' sw sw
        (f := fun x => -((f₁ x.1 - f₁ x.2) * (f₂ x.1 - f₂ x.2) * (W x.1 * W x.2)))
        (g := fun x => (f₁ x.1 - f₁ x.2) * (f₂ x.1 - f₂ x.2) * (W x.1 * W x.2))
        hMem hMem (fun x _ => hInv x) (fun x _ => hInv x) hNeg
      rw [Finset.sum_neg_distrib] at hEq; linarith
    have hSplitSum : ∑ x ∈ P, (f₁ x.1 - f₁ x.2) * (f₂ x.1 - f₂ x.2) * (W x.1 * W x.2) =
        ∑ x ∈ BadP, (f₁ x.1 - f₁ x.2) * (f₂ x.1 - f₂ x.2) * (W x.1 * W x.2) := by
      rw [← Finset.sum_filter_add_sum_filter_not P (fun x => Disjoint (reachFrom S₁ (x.1 ∪ x.2)) S₂), hGoodZero, zero_add]
    set d := linkSetDistZ4 S₁ S₂ - 1
    have hBadBound : ∑ x ∈ BadP, W x.1 * W x.2 ≤ 76 * (S₁.card : ℝ) * ((2 : ℝ) ^ 20 * q) ^ d * (Z * Z) :=
      sum_bad_pairs_weight_le hq0 hqSmall hWpos hWpos hSplit hSplit (Finset.filter_subset _ _) fun x hx => by
        rcases Finset.mem_filter.mp hx with ⟨hP, hNotD⟩
        rcases Finset.mem_product.mp hP with ⟨h1, h2⟩
        have hSubU : x.1 ∪ x.2 ⊆ Λ ∪ Λ := Finset.union_subset_union (Finset.mem_powerset.mp h1) (Finset.mem_powerset.mp h2)
        rw [Finset.disjoint_left] at hNotD; push Not at hNotD
        obtain ⟨e_bad, heBadR, heS2⟩ := hNotD
        obtain ⟨K, hKIn, _, hKSep, s, hsS1, hTouch, hDistK⟩ :=
          exists_bad_linkCluster heBadR (Finset.disjoint_right.mp hDisj heS2)
        have hDistS : linkSetDistZ4 S₁ S₂ ≤ K.links.card := (linkSetDistZ4_le_of_mem hsS1 heS2).trans hDistK
        exact ⟨K, mem_linkClustersIn_iff.mpr ((mem_linkClustersIn_iff.mp hKIn).trans hSubU),
          ⟨s, hsS1, hTouch⟩, by omega, mem_linkClustersIn_iff.mp hKIn, hKSep⟩
    rw [hDup, hSplitSum, abs_div, abs_of_pos (by positivity : 0 < 2 * Z * Z), div_le_iff₀ (by positivity : 0 < 2 * Z * Z)]
    calc |∑ x ∈ BadP, (f₁ x.1 - f₁ x.2) * (f₂ x.1 - f₂ x.2) * (W x.1 * W x.2)|
        ≤ ∑ x ∈ BadP, |(f₁ x.1 - f₁ x.2) * (f₂ x.1 - f₂ x.2) * (W x.1 * W x.2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ BadP, (4 * M₁ * M₂) * (W x.1 * W x.2) := Finset.sum_le_sum fun x hx => by
            rcases Finset.mem_product.mp (Finset.mem_filter.mp hx).1 with ⟨h1, h2⟩
            rw [abs_mul, abs_mul, abs_of_pos (mul_pos (hWpos _ (Finset.mem_powerset.mp h1)) (hWpos _ (Finset.mem_powerset.mp h2)))]
            have hb1 : |f₁ x.1 - f₁ x.2| ≤ 2 * M₁ := (abs_sub _ _).trans (by linarith [hf₁B x.1, hf₁B x.2])
            have hb2 : |f₂ x.1 - f₂ x.2| ≤ 2 * M₂ := (abs_sub _ _).trans (by linarith [hf₂B x.1, hf₂B x.2])
            exact mul_le_mul_of_nonneg_right ((mul_le_mul hb1 hb2 (abs_nonneg _) (by linarith)).trans_eq (by ring))
              (mul_pos (hWpos _ (Finset.mem_powerset.mp h1)) (hWpos _ (Finset.mem_powerset.mp h2))).le
      _ = (4 * M₁ * M₂) * ∑ x ∈ BadP, W x.1 * W x.2 := (Finset.mul_sum _ _ _).symm
      _ ≤ (4 * M₁ * M₂) * (76 * (S₁.card : ℝ) * ((2 : ℝ) ^ 20 * q) ^ d * (Z * Z)) :=
            mul_le_mul_of_nonneg_left hBadBound (by positivity)
      _ = 152 * M₁ * M₂ * (S₁.card : ℝ) * ((2 : ℝ) ^ 20 * q) ^ d * (2 * Z * Z) := by ring
  · rw [Finset.disjoint_left] at hDisj; push Not at hDisj
    obtain ⟨e, he1, he2⟩ := hDisj
    have hDist0 : linkSetDistZ4 S₁ S₂ = 0 := Nat.le_zero.mp ((linkSetDistZ4_le_of_mem he1 he2).trans (by rw [linkDistZ4_refl]))
    have hS1Pos : (1 : ℝ) ≤ (S₁.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨e, he1⟩
    rw [hDist0, Nat.zero_sub, pow_zero, mul_one, hDup, abs_div, abs_of_pos (by positivity : 0 < 2 * Z * Z),
      div_le_iff₀ (by positivity : 0 < 2 * Z * Z)]
    calc |∑ x ∈ P, (f₁ x.1 - f₁ x.2) * (f₂ x.1 - f₂ x.2) * (W x.1 * W x.2)|
        ≤ ∑ x ∈ P, |(f₁ x.1 - f₁ x.2) * (f₂ x.1 - f₂ x.2) * (W x.1 * W x.2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x ∈ P, (4 * M₁ * M₂) * (W x.1 * W x.2) := Finset.sum_le_sum fun x hx => by
            rcases Finset.mem_product.mp hx with ⟨h1, h2⟩
            rw [abs_mul, abs_mul, abs_of_pos (mul_pos (hWpos _ (Finset.mem_powerset.mp h1)) (hWpos _ (Finset.mem_powerset.mp h2)))]
            have hb1 : |f₁ x.1 - f₁ x.2| ≤ 2 * M₁ := (abs_sub _ _).trans (by linarith [hf₁B x.1, hf₁B x.2])
            have hb2 : |f₂ x.1 - f₂ x.2| ≤ 2 * M₂ := (abs_sub _ _).trans (by linarith [hf₂B x.1, hf₂B x.2])
            exact mul_le_mul_of_nonneg_right ((mul_le_mul hb1 hb2 (abs_nonneg _) (by linarith)).trans_eq (by ring))
              (mul_pos (hWpos _ (Finset.mem_powerset.mp h1)) (hWpos _ (Finset.mem_powerset.mp h2))).le
      _ = (4 * M₁ * M₂) * (Z * Z) := by
            rw [← Finset.mul_sum]; congr 1; rw [Finset.sum_product, Finset.sum_mul]
            exact Finset.sum_congr rfl fun _ _ => by dsimp only; rw [← Finset.mul_sum]
      _ ≤ 152 * M₁ * M₂ * (S₁.card : ℝ) * (2 * Z * Z) := by
            have hNN : 0 ≤ M₁ * M₂ * (Z * Z) := by positivity
            nlinarith

end
end SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity
