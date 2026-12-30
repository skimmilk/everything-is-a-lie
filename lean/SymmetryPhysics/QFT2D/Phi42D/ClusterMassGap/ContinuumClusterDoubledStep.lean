/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterUnifMeasure

/-!
# Single-Matching Multigraph `L⁴` Hölder Bound on Unit-Square Lattices

Proves `wick_graph_matching_le`: for any loopless fixed-edge + Wick-matching multigraph on `N`
vertices residing in unit squares `sqV : Fin N → ℤ × ℤ` with optional local site weights `locW`
and maximum total degree `≤ 4` at every vertex, the site-summed product over all `x : Fin N → ↥Ω₀`
is bounded by the product of `sqLocL4` norms, `sqPairL4` norms, and the unit-square `L⁴` Green
matching weight.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-- **Single-Matching Multigraph `L⁴` Hölder Bound (`wick_graph_matching_le`):**
applies `HafnianHolder.multigraph_integral_le_prod_Lp` (`d = 4`) to the extended `2 N`-vertex
multigraph (pairing each vertex `w` having `hasLoc w = true` with its own degree-1 dummy neighbor)
and bounds every Wick covariance edge `|C x y|` by `freeLatticeGreen_sqUnif_l4_le`. -/
theorem wick_graph_matching_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm1 : 1 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ))
    (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ)
    (hC_entry : ∀ x y : ↥(unionUnitSquares M Λ₀),
      |C x y| ≤ freeLatticeGreen (M : ℝ)⁻¹ m (x.1 - y.1))
    {N nE nLegs : ℕ}
    (sqV : Fin N → ℤ × ℤ) (hsqV : ∀ w, sqV w ∈ Λ₀)
    (uE wE : Fin nE → Fin N) (hE_ne : ∀ e, uE e ≠ wE e)
    (KE : Fin nE → ↥(unionUnitSquares M Λ₀) → ↥(unionUnitSquares M Λ₀) → ℝ)
    (hasLoc : Fin N → Bool) (locW : Fin N → ↥(unionUnitSquares M Λ₀) → ℝ)
    (hloc_one : ∀ w, hasLoc w = false → ∀ x, locW w x = 1)
    (vert : Fin (2 * nLegs) → Fin N) (σ : FPFInvolution nLegs)
    (hσ_loopless : ∀ a, vert a ≠ vert (σ.1 a))
    (hdeg : ∀ w : Fin N,
      (Finset.univ.filter fun e : Fin nE => uE e = w ∨ wE e = w).card +
        legDeg vert w + (if hasLoc w then 1 else 0) ≤ 4) :
    (∑ x : Fin N → ↥(unionUnitSquares M Λ₀),
      if ∀ w : Fin N, sqOf M (x w).1 = sqV w then
        (∏ w : Fin N, ((M : ℝ)⁻¹) ^ 2 * locW w (x w)) *
        (∏ e : Fin nE, KE e (x (uE e)) (x (wE e))) *
        matchingWeight (fun a b => C (x (vert a)) (x (vert b))) σ
      else 0) ≤
    (∏ w ∈ Finset.univ.filter (fun w : Fin N => hasLoc w = true), sqLocL4 M Λ₀ (sqV w) (locW w)) *
    (∏ e : Fin nE, sqPairL4 M Λ₀ (sqV (uE e)) (sqV (wE e)) (KE e)) *
    matchingWeight (fun a b => (freeGreenSqL4Const / Real.sqrt m) *
      Real.exp (-(m / 8) * (gridDist (sqV (vert a)) (sqV (vert b)) : ℝ))) σ := by
  let Ω₀ := unionUnitSquares M Λ₀
  let sqExt : Fin (N + N) → ℤ × ℤ := Fin.addCases sqV sqV
  let νExt : Fin (N + N) → Measure ↥Ω₀ := fun v => sqUnifMeasure M Λ₀ (sqExt v)
  have hsqExt : ∀ v : Fin (N + N), sqExt v ∈ Λ₀ := fun v =>
    Fin.addCases (motive := fun v => sqExt v ∈ Λ₀)
      (fun i => by dsimp only [sqExt]; rw [Fin.addCases_left]; exact hsqV i)
      (fun i => by dsimp only [sqExt]; rw [Fin.addCases_right]; exact hsqV i) v
  have : ∀ v : Fin (N + N), IsProbabilityMeasure (νExt v) :=
    fun v => isProbabilityMeasure_sqUnifMeasure hM (hsqExt v)
  let E1 : Finset (Fin nE ⊕ Fin (2 * nLegs) ⊕ Fin N) := Finset.univ.image Sum.inl
  let E2 : Finset (Fin nE ⊕ Fin (2 * nLegs) ⊕ Fin N) :=
    (Finset.univ.filter fun a : Fin (2 * nLegs) => a < σ.1 a).image (fun a => Sum.inr (Sum.inl a))
  let E3 : Finset (Fin nE ⊕ Fin (2 * nLegs) ⊕ Fin N) :=
    (Finset.univ.filter fun w : Fin N => hasLoc w = true).image (fun w => Sum.inr (Sum.inr w))
  let Eall := E1 ∪ E2 ∪ E3
  let uAll : (Fin nE ⊕ Fin (2 * nLegs) ⊕ Fin N) → Fin (N + N)
    | Sum.inl e => Fin.castAdd N (uE e)
    | Sum.inr (Sum.inl a) => Fin.castAdd N (vert a)
    | Sum.inr (Sum.inr w) => Fin.castAdd N w
  let wAll : (Fin nE ⊕ Fin (2 * nLegs) ⊕ Fin N) → Fin (N + N)
    | Sum.inl e => Fin.castAdd N (wE e)
    | Sum.inr (Sum.inl a) => Fin.castAdd N (vert (σ.1 a))
    | Sum.inr (Sum.inr w) => Fin.natAdd N w
  let FAll : (Fin nE ⊕ Fin (2 * nLegs) ⊕ Fin N) → ↥Ω₀ → ↥Ω₀ → ℝ
    | Sum.inl e => fun x y => |KE e x y|
    | Sum.inr (Sum.inl _) => fun x y => |C x y|
    | Sum.inr (Sum.inr w) => fun x _ => |locW w x|
  have hE_loopless : ∀ e ∈ Eall, uAll e ≠ wAll e := fun e _ => by
    rcases e with e | a | w
    · simp only [uAll, wAll, ne_eq, Fin.castAdd_inj]; exact hE_ne e
    · simp only [uAll, wAll, ne_eq, Fin.castAdd_inj]; exact hσ_loopless a
    · simp only [uAll, wAll, ne_eq]; intro h
      have := congrArg Fin.val h; simp at this; omega
  have hdegAll : ∀ v : Fin (N + N), (Eall.filter fun e => uAll e = v ∨ wAll e = v).card ≤ 4 := fun v => by
    have hsub_u : Eall.filter (fun e => uAll e = v ∨ wAll e = v) ⊆
        E1.filter (fun e => uAll e = v ∨ wAll e = v) ∪
        E2.filter (fun e => uAll e = v ∨ wAll e = v) ∪
        E3.filter (fun e => uAll e = v ∨ wAll e = v) := by
      intro e he; simp only [Eall, Finset.mem_filter, Finset.mem_union] at he ⊢; tauto
    have hcard_le : (Eall.filter fun e => uAll e = v ∨ wAll e = v).card ≤
        (E1.filter fun e => uAll e = v ∨ wAll e = v).card +
        (E2.filter fun e => uAll e = v ∨ wAll e = v).card +
        (E3.filter fun e => uAll e = v ∨ wAll e = v).card :=
      (Finset.card_le_card hsub_u).trans
        ((Finset.card_union_le _ _).trans (Nat.add_le_add_right (Finset.card_union_le _ _) _))
    refine hcard_le.trans ?_
    refine Fin.addCases (motive := fun v =>
        (E1.filter fun e => uAll e = v ∨ wAll e = v).card +
        (E2.filter fun e => uAll e = v ∨ wAll e = v).card +
        (E3.filter fun e => uAll e = v ∨ wAll e = v).card ≤ 4)
      (fun w => by
        have hc1 : (E1.filter fun e => uAll e = Fin.castAdd N w ∨ wAll e = Fin.castAdd N w).card =
            (Finset.univ.filter fun e : Fin nE => uE e = w ∨ wE e = w).card := by
          rw [Finset.filter_image, Finset.card_image_of_injective _ Sum.inl_injective]
          congr 1; ext e; simp [uAll, wAll]
        have hc2 : (E2.filter fun e => uAll e = Fin.castAdd N w ∨ wAll e = Fin.castAdd N w).card ≤
            legDeg vert w := by
          rw [Finset.filter_image, Finset.card_image_of_injective _ (fun _ _ h => Sum.inl.inj (Sum.inr.inj h))]
          unfold legDeg
          refine Finset.card_le_card_of_injOn (fun a => if vert a = w then a else σ.1 a) ?_ ?_
          · intro a ha
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, uAll, wAll,
              Fin.castAdd_inj] at ha ⊢
            split_ifs with h1
            · exact h1
            · exact ha.2.resolve_left h1
          · intro a ha b hb heq
            simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and, uAll, wAll,
              Fin.castAdd_inj] at ha hb
            dsimp only at heq
            by_cases h1 : vert a = w <;> by_cases h2 : vert b = w
            · rw [if_pos h1, if_pos h2] at heq; exact heq
            · rw [if_pos h1, if_neg h2] at heq
              have hlt1 := ha.1; have hlt2 := hb.1
              rw [heq, σ.2.1 b] at hlt1; exact absurd hlt1 (not_lt_of_gt hlt2)
            · rw [if_neg h1, if_pos h2] at heq
              have hlt1 := ha.1; have hlt2 := hb.1
              rw [← heq, σ.2.1 a] at hlt2; exact absurd hlt2 (not_lt_of_gt hlt1)
            · rw [if_neg h1, if_neg h2] at heq; exact σ.1.injective heq
        have hc3 : (E3.filter fun e => uAll e = Fin.castAdd N w ∨ wAll e = Fin.castAdd N w).card ≤
            if hasLoc w then 1 else 0 := by
          rw [Finset.filter_image, Finset.card_image_of_injective _ (fun _ _ h => Sum.inr.inj (Sum.inr.inj h))]
          by_cases hl : hasLoc w = true
          · rw [if_pos hl]
            refine (Finset.card_le_card (t := {w}) fun u hu => ?_).trans (by simp)
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, uAll, wAll, Finset.mem_singleton] at hu ⊢
            rcases hu.2 with h | h
            · exact Fin.castAdd_injective N N h
            · exfalso; have := congrArg Fin.val h; simp at this; omega
          · rw [if_neg hl]
            have hemp : (Finset.univ.filter fun u : Fin N => hasLoc u = true).filter
                (fun u => uAll (Sum.inr (Sum.inr u)) = Fin.castAdd N w ∨
                  wAll (Sum.inr (Sum.inr u)) = Fin.castAdd N w) = ∅ :=
              Finset.eq_empty_of_forall_notMem fun u hu => by
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, uAll, wAll] at hu
                rcases hu.2 with h | h
                · exact hl (Fin.castAdd_injective N N h ▸ hu.1)
                · have := congrArg Fin.val h; simp at this; omega
            rw [hemp, Finset.card_empty]
        have := hdeg w; omega)
      (fun w => by
        have hc1 : (E1.filter fun e => uAll e = Fin.natAdd N w ∨ wAll e = Fin.natAdd N w) = ∅ :=
          Finset.eq_empty_of_forall_notMem fun e he => by
            obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
            rcases (Finset.mem_filter.mp he).2 with h | h <;>
              (have := congrArg Fin.val h; simp [uAll, wAll] at this; omega)
        have hc2 : (E2.filter fun e => uAll e = Fin.natAdd N w ∨ wAll e = Fin.natAdd N w) = ∅ :=
          Finset.eq_empty_of_forall_notMem fun e he => by
            obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
            rcases (Finset.mem_filter.mp he).2 with h | h <;>
              (have := congrArg Fin.val h; simp [uAll, wAll] at this; omega)
        have hc3 : (E3.filter fun e => uAll e = Fin.natAdd N w ∨ wAll e = Fin.natAdd N w).card ≤ 1 := by
          refine (Finset.card_le_card (t := {Sum.inr (Sum.inr w)}) fun e he => ?_).trans (by simp)
          obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_filter.mp he).1
          simp only [Finset.mem_singleton, Sum.inr.injEq]
          rcases (Finset.mem_filter.mp he).2 with h | h
          · exfalso; have := congrArg Fin.val h; simp [uAll] at this; omega
          · exact Fin.natAdd_injective N N h
        rw [hc1, hc2, Finset.card_empty, zero_add, zero_add]; omega)
      v
  have hmg := (multigraph_integral_le_prod_Lp (d := 4) (by decide) νExt Eall uAll wAll hE_loopless
    FAll (fun _ _ => measurable_of_finite _) (fun e _ x y => by rcases e with e | a | w <;> exact abs_nonneg _)
    (fun _ _ => Integrable.of_finite) hdegAll).2
  have hdisj12 : Disjoint E1 E2 := Finset.disjoint_left.mpr fun e h1 h2 => by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
  have hdisj12_3 : Disjoint (E1 ∪ E2) E3 := Finset.disjoint_left.mpr fun e h1 h2 => by
    obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h2
    rcases Finset.mem_union.mp h1 with h | h <;> (obtain ⟨_, _, h'⟩ := Finset.mem_image.mp h; cases h')
  have hprod_FAll : ∀ x : Fin (N + N) → ↥Ω₀,
      (∏ e ∈ Eall, FAll e (x (uAll e)) (x (wAll e))) =
      (∏ w : Fin N, |locW w (x (Fin.castAdd N w))|) *
      (∏ e : Fin nE, |KE e (x (Fin.castAdd N (uE e))) (x (Fin.castAdd N (wE e)))|) *
      matchingWeight (fun a b => |C (x (Fin.castAdd N (vert a))) (x (Fin.castAdd N (vert b)))|) σ := fun x => by
    dsimp only [Eall]
    rw [Finset.prod_union hdisj12_3, Finset.prod_union hdisj12,
      Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj h),
      Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj (Sum.inr.inj h)),
      Finset.prod_image (fun _ _ _ _ h => Sum.inr.inj (Sum.inr.inj h))]
    have hloc_all : (∏ w ∈ Finset.univ.filter (fun w : Fin N => hasLoc w = true),
          |locW w (x (Fin.castAdd N w))|) =
        ∏ w : Fin N, |locW w (x (Fin.castAdd N w))| := by
      refine Finset.prod_subset (Finset.filter_subset _ _) fun w _ hnot => ?_
      have hf : hasLoc w = false := by
        cases h : hasLoc w
        · rfl
        · exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ w, h⟩) hnot
      rw [hloc_one w hf _, abs_one]
    dsimp only [FAll, uAll, wAll, matchingWeight]
    rw [hloc_all]; ring
  -- Project `Measure.pi νExt` onto its first `N` coordinates
  have hLHS_eq : ∫ x : Fin (N + N) → ↥Ω₀, (∏ e ∈ Eall, FAll e (x (uAll e)) (x (wAll e))) ∂Measure.pi νExt =
      ∑ x : Fin N → ↥Ω₀,
        if ∀ w : Fin N, sqOf M (x w).1 = sqV w then
          (∏ w : Fin N, ((M : ℝ)⁻¹) ^ 2 * |locW w (x w)|) *
          (∏ e : Fin nE, |KE e (x (uE e)) (x (wE e))|) *
          matchingWeight (fun a b => |C (x (vert a)) (x (vert b))|) σ
        else 0 := by
    simp_rw [hprod_FAll]
    rw [integral_pi_sqUnifMeasure hM Λ₀ sqExt hsqExt]
    let eDbl : (Fin N → ↥Ω₀) × (Fin N → ↥Ω₀) ≃ (Fin (N + N) → ↥Ω₀) :=
      { toFun := fun p => Fin.addCases p.1 p.2
        invFun := fun x => (fun w => x (Fin.castAdd N w), fun w => x (Fin.natAdd N w))
        left_inv := fun p => Prod.ext (funext fun w => by dsimp only; exact Fin.addCases_left w)
          (funext fun w => by dsimp only; exact Fin.addCases_right w)
        right_inv := fun x => funext fun v => Fin.addCases
          (motive := fun v => Fin.addCases (fun w => x (Fin.castAdd N w)) (fun w => x (Fin.natAdd N w)) v = x v)
          (fun w => Fin.addCases_left w) (fun w => Fin.addCases_right w) v }
    rw [← Fintype.sum_equiv eDbl _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hinner : ∀ x₁ : Fin N → ↥Ω₀,
        (∑ x₂ : Fin N → ↥Ω₀,
          if ∀ v : Fin (N + N), sqOf M (eDbl (x₁, x₂) v).1 = sqExt v then
            (∏ w : Fin N, |locW w (eDbl (x₁, x₂) (Fin.castAdd N w))|) *
            (∏ e : Fin nE, |KE e (eDbl (x₁, x₂) (Fin.castAdd N (uE e))) (eDbl (x₁, x₂) (Fin.castAdd N (wE e)))|) *
            matchingWeight (fun a b => |C (eDbl (x₁, x₂) (Fin.castAdd N (vert a))) (eDbl (x₁, x₂) (Fin.castAdd N (vert b)))|) σ
          else 0) =
        ((M : ℝ) ^ 2) ^ N *
          if ∀ w : Fin N, sqOf M (x₁ w).1 = sqV w then
            (∏ w : Fin N, |locW w (x₁ w)|) *
            (∏ e : Fin nE, |KE e (x₁ (uE e)) (x₁ (wE e))|) *
            matchingWeight (fun a b => |C (x₁ (vert a)) (x₁ (vert b))|) σ
          else 0 := fun x₁ => by
      have heDbl : ∀ (p : (Fin N → ↥Ω₀) × (Fin N → ↥Ω₀)) (v : Fin (N + N)),
          eDbl p v = Fin.addCases p.1 p.2 v := fun _ _ => rfl
      have hcond2 : ∀ x₂ : Fin N → ↥Ω₀,
          (∀ v : Fin (N + N), sqOf M (eDbl (x₁, x₂) v).1 = sqExt v) ↔
          ((∀ w : Fin N, sqOf M (x₁ w).1 = sqV w) ∧ (∀ w : Fin N, sqOf M (x₂ w).1 = sqV w)) := fun x₂ =>
        ⟨fun h => ⟨fun w => by have := h (Fin.castAdd N w); rw [heDbl] at this; dsimp only [sqExt] at this; rwa [Fin.addCases_left, Fin.addCases_left] at this,
            fun w => by have := h (Fin.natAdd N w); rw [heDbl] at this; dsimp only [sqExt] at this; rwa [Fin.addCases_right, Fin.addCases_right] at this⟩,
          fun ⟨h1, h2⟩ v => Fin.addCases (motive := fun v => sqOf M (eDbl (x₁, x₂) v).1 = sqExt v)
            (fun w => by rw [heDbl]; dsimp only [sqExt]; rw [Fin.addCases_left, Fin.addCases_left]; exact h1 w)
            (fun w => by rw [heDbl]; dsimp only [sqExt]; rw [Fin.addCases_right, Fin.addCases_right]; exact h2 w) v⟩
      by_cases h1 : ∀ w : Fin N, sqOf M (x₁ w).1 = sqV w
      · rw [if_pos h1]
        have hterm : ∀ x₂ : Fin N → ↥Ω₀,
            (if ∀ v : Fin (N + N), sqOf M (eDbl (x₁, x₂) v).1 = sqExt v then
              (∏ w : Fin N, |locW w (eDbl (x₁, x₂) (Fin.castAdd N w))|) *
              (∏ e : Fin nE, |KE e (eDbl (x₁, x₂) (Fin.castAdd N (uE e))) (eDbl (x₁, x₂) (Fin.castAdd N (wE e)))|) *
              matchingWeight (fun a b => |C (eDbl (x₁, x₂) (Fin.castAdd N (vert a))) (eDbl (x₁, x₂) (Fin.castAdd N (vert b)))|) σ
            else 0) =
            (if ∀ w : Fin N, sqOf M (x₂ w).1 = sqV w then (1 : ℝ) else 0) *
              ((∏ w : Fin N, |locW w (x₁ w)|) *
              (∏ e : Fin nE, |KE e (x₁ (uE e)) (x₁ (wE e))|) *
              matchingWeight (fun a b => |C (x₁ (vert a)) (x₁ (vert b))|) σ) := fun x₂ => by
          by_cases h2 : ∀ w : Fin N, sqOf M (x₂ w).1 = sqV w
          · rw [if_pos ((hcond2 x₂).mpr ⟨h1, h2⟩), if_pos h2, one_mul]; simp [eDbl]
          · rw [if_neg fun h => h2 ((hcond2 x₂).mp h).2, if_neg h2, zero_mul]
        simp_rw [hterm, ← Finset.sum_mul]
        congr 1
        have hcnt := integral_pi_sqUnifMeasure hM Λ₀ sqV hsqV (fun _ => (1 : ℝ))
        have : ∀ w : Fin N, IsProbabilityMeasure (sqUnifMeasure M Λ₀ (sqV w)) :=
          fun w => isProbabilityMeasure_sqUnifMeasure hM (hsqV w)
        rw [integral_const] at hcnt
        simp only [Measure.real_def, measure_univ, ENNReal.toReal_one, smul_eq_mul, mul_one] at hcnt
        have hmul : ((M : ℝ) ^ 2) ^ N * (((M : ℝ)⁻¹) ^ 2) ^ N = 1 := by
          rw [← mul_pow, inv_pow, mul_inv_cancel₀ (by positivity), one_pow]
        calc (∑ x₂ : Fin N → ↥Ω₀, if ∀ w : Fin N, sqOf M (x₂ w).1 = sqV w then (1 : ℝ) else 0)
            = ((M : ℝ) ^ 2) ^ N * ((((M : ℝ)⁻¹) ^ 2) ^ N *
                ∑ x₂ : Fin N → ↥Ω₀, if ∀ w : Fin N, sqOf M (x₂ w).1 = sqV w then (1 : ℝ) else 0) := by
              rw [← mul_assoc, hmul, one_mul]
          _ = ((M : ℝ) ^ 2) ^ N := by rw [← hcnt, mul_one]
      · rw [if_neg h1, mul_zero]
        exact Finset.sum_eq_zero fun x₂ _ => if_neg fun h => h1 ((hcond2 x₂).mp h).1
    simp_rw [hinner, ← Finset.mul_sum, ← mul_assoc, pow_add]
    have hcancel : (((M : ℝ)⁻¹) ^ 2) ^ N * (((M : ℝ)⁻¹) ^ 2) ^ N * ((M : ℝ) ^ 2) ^ N =
        (((M : ℝ)⁻¹) ^ 2) ^ N := by
      rw [mul_assoc, ← mul_pow, inv_pow, inv_mul_cancel₀ (by positivity), one_pow, mul_one]
    rw [hcancel, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hc : ∀ w : Fin N, sqOf M (x w).1 = sqV w
    · rw [if_pos hc, if_pos hc, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    · rw [if_neg hc, if_neg hc, mul_zero]
  -- Bound the RHS of `hmg`
  have hRHS_le : (∏ e ∈ Eall, (∫ p : ↥Ω₀ × ↥Ω₀, (FAll e p.1 p.2) ^ 4
        ∂((νExt (uAll e)).prod (νExt (wAll e)))) ^ ((1 : ℝ) / 4)) ≤
      (∏ w ∈ Finset.univ.filter (fun w : Fin N => hasLoc w = true), sqLocL4 M Λ₀ (sqV w) (locW w)) *
      (∏ e : Fin nE, sqPairL4 M Λ₀ (sqV (uE e)) (sqV (wE e)) (KE e)) *
      matchingWeight (fun a b => (freeGreenSqL4Const / Real.sqrt m) *
        Real.exp (-(m / 8) * (gridDist (sqV (vert a)) (sqV (vert b)) : ℝ))) σ := by
    dsimp only [Eall]
    rw [Finset.prod_union hdisj12_3, Finset.prod_union hdisj12,
      Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj h),
      Finset.prod_image (fun _ _ _ _ h => Sum.inl.inj (Sum.inr.inj h)),
      Finset.prod_image (fun _ _ _ _ h => Sum.inr.inj (Sum.inr.inj h))]
    have hE1_eq : (∏ e : Fin nE, (∫ p : ↥Ω₀ × ↥Ω₀, (FAll (Sum.inl e) p.1 p.2) ^ 4
          ∂((νExt (uAll (Sum.inl e))).prod (νExt (wAll (Sum.inl e))))) ^ ((1 : ℝ) / 4)) =
        ∏ e : Fin nE, sqPairL4 M Λ₀ (sqV (uE e)) (sqV (wE e)) (KE e) :=
      Finset.prod_congr rfl fun e _ => by simp [FAll, uAll, wAll, νExt, sqExt, sqPairL4]; rfl
    have hE3_eq : (∏ w ∈ Finset.univ.filter (fun w : Fin N => hasLoc w = true),
          (∫ p : ↥Ω₀ × ↥Ω₀, (FAll (Sum.inr (Sum.inr w)) p.1 p.2) ^ 4
            ∂((νExt (uAll (Sum.inr (Sum.inr w)))).prod (νExt (wAll (Sum.inr (Sum.inr w)))))) ^ ((1 : ℝ) / 4)) =
        ∏ w ∈ Finset.univ.filter (fun w : Fin N => hasLoc w = true), sqLocL4 M Λ₀ (sqV w) (locW w) :=
      Finset.prod_congr rfl fun w _ => by
        dsimp only [FAll, uAll, wAll, νExt, sqExt, sqLocL4]
        simp only [Fin.addCases_left, Fin.addCases_right]
        have := isProbabilityMeasure_sqUnifMeasure hM (hsqV w)
        rw [integral_prod _ Integrable.of_finite]; simp [integral_const]; rfl
    have hE2_le : (∏ a ∈ Finset.univ.filter (fun a : Fin (2 * nLegs) => a < σ.1 a),
          (∫ p : ↥Ω₀ × ↥Ω₀, (FAll (Sum.inr (Sum.inl a)) p.1 p.2) ^ 4
            ∂((νExt (uAll (Sum.inr (Sum.inl a)))).prod (νExt (wAll (Sum.inr (Sum.inl a)))))) ^ ((1 : ℝ) / 4)) ≤
        matchingWeight (fun a b => (freeGreenSqL4Const / Real.sqrt m) *
          Real.exp (-(m / 8) * (gridDist (sqV (vert a)) (sqV (vert b)) : ℝ))) σ := by
      unfold matchingWeight
      refine Finset.prod_le_prod (fun _ _ => Real.rpow_nonneg (integral_nonneg fun _ => by positivity) _)
        fun a _ => ?_
      dsimp only [FAll, uAll, wAll, νExt, sqExt]
      simp only [Fin.addCases_left]
      have := isProbabilityMeasure_sqUnifMeasure hM (hsqV (vert a))
      have := isProbabilityMeasure_sqUnifMeasure hM (hsqV (vert (σ.1 a)))
      have hmono : ∫ p : ↥Ω₀ × ↥Ω₀, |C p.1 p.2| ^ 4
            ∂((sqUnifMeasure M Λ₀ (sqV (vert a))).prod (sqUnifMeasure M Λ₀ (sqV (vert (σ.1 a))))) ≤
          ∫ p : ↥Ω₀ × ↥Ω₀, (freeLatticeGreen (M : ℝ)⁻¹ m (p.1.1 - p.2.1)) ^ 4
            ∂((sqUnifMeasure M Λ₀ (sqV (vert a))).prod (sqUnifMeasure M Λ₀ (sqV (vert (σ.1 a))))) :=
        integral_mono Integrable.of_finite Integrable.of_finite fun p =>
          pow_le_pow_left₀ (abs_nonneg _) (hC_entry p.1 p.2) 4
      exact (Real.rpow_le_rpow (integral_nonneg fun _ => by positivity) hmono (by norm_num)).trans
        (freeLatticeGreen_sqUnif_l4_le hM hm1 hmδ (hsqV _) (hsqV _))
    rw [hE1_eq, hE3_eq]
    have hnn1 : 0 ≤ ∏ w ∈ Finset.univ.filter (fun w : Fin N => hasLoc w = true), sqLocL4 M Λ₀ (sqV w) (locW w) :=
      Finset.prod_nonneg fun _ _ => sqLocL4_nonneg ..
    have hnn2 : 0 ≤ ∏ e : Fin nE, sqPairL4 M Λ₀ (sqV (uE e)) (sqV (wE e)) (KE e) :=
      Finset.prod_nonneg fun _ _ => sqPairL4_nonneg ..
    calc (∏ e : Fin nE, sqPairL4 M Λ₀ (sqV (uE e)) (sqV (wE e)) (KE e)) *
          (∏ a ∈ Finset.univ.filter (fun a : Fin (2 * nLegs) => a < σ.1 a),
            (∫ p : ↥Ω₀ × ↥Ω₀, (FAll (Sum.inr (Sum.inl a)) p.1 p.2) ^ 4
              ∂((νExt (uAll (Sum.inr (Sum.inl a)))).prod (νExt (wAll (Sum.inr (Sum.inl a)))))) ^ ((1 : ℝ) / 4)) *
          (∏ w ∈ Finset.univ.filter (fun w : Fin N => hasLoc w = true), sqLocL4 M Λ₀ (sqV w) (locW w))
        = ((∏ w ∈ Finset.univ.filter (fun w : Fin N => hasLoc w = true), sqLocL4 M Λ₀ (sqV w) (locW w)) *
            (∏ e : Fin nE, sqPairL4 M Λ₀ (sqV (uE e)) (sqV (wE e)) (KE e))) *
          (∏ a ∈ Finset.univ.filter (fun a : Fin (2 * nLegs) => a < σ.1 a),
            (∫ p : ↥Ω₀ × ↥Ω₀, (FAll (Sum.inr (Sum.inl a)) p.1 p.2) ^ 4
              ∂((νExt (uAll (Sum.inr (Sum.inl a)))).prod (νExt (wAll (Sum.inr (Sum.inl a)))))) ^ ((1 : ℝ) / 4)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hE2_le (mul_nonneg hnn1 hnn2)
  have htri : (∑ x : Fin N → ↥Ω₀,
        if ∀ w : Fin N, sqOf M (x w).1 = sqV w then
          (∏ w : Fin N, ((M : ℝ)⁻¹) ^ 2 * locW w (x w)) *
          (∏ e : Fin nE, KE e (x (uE e)) (x (wE e))) *
          matchingWeight (fun a b => C (x (vert a)) (x (vert b))) σ
        else 0) ≤
      ∑ x : Fin N → ↥Ω₀,
        if ∀ w : Fin N, sqOf M (x w).1 = sqV w then
          (∏ w : Fin N, ((M : ℝ)⁻¹) ^ 2 * |locW w (x w)|) *
          (∏ e : Fin nE, |KE e (x (uE e)) (x (wE e))|) *
          matchingWeight (fun a b => |C (x (vert a)) (x (vert b))|) σ
        else 0 := Finset.sum_le_sum fun x _ => by
    by_cases hc : ∀ w : Fin N, sqOf M (x w).1 = sqV w
    · rw [if_pos hc, if_pos hc]
      refine (le_abs_self _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
      congr 1
      · congr 1; exact Finset.prod_congr rfl fun w _ => by rw [abs_mul, abs_of_nonneg (sq_nonneg _)]
      · unfold matchingWeight; rw [Finset.abs_prod]
    · rw [if_neg hc, if_neg hc]
  exact htri.trans ((hLHS_eq.symm.trans_le hmg).trans hRHS_le)

end

end SymmetryPhysics.QFT2D.Phi42D
