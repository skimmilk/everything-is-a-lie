/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterBBFTree

/-!
# Linearity of BBF Activities and Site-Summed Partial Tree Functionals

Establishes linearity of `bbfAct` in the root functional and constructs the site-summed partial
tree functional `partialTreeFunc`:

1. **Linearity of `bbfAct` (`bbfAct_add`, `bbfAct_const_mul`, `bbfAct_finsetSum`):**
   `Φ ↦ bbfAct ... blocks t Φ Γ'` is linear on `IsSmoothPoly` functionals.
2. **Site-summed partial tree functional (`partialTreeFunc`, `partialTreeFunc_step`):**
   combines the edge Green-function products and iterated block derivatives along a partial
   ordering `(blocks, par)`, satisfying the exact one-step recurrence `partialTreeFunc_step`.
3. **Full-ordering identification (`partialTreeFunc_integral_eq_treeExpect`):**
   at `Γ' = ∅`, integrating `partialTreeFunc` against `gaussianMeasureOfCov C hC` recovers
   `treeExpect` for `treeOfOrder V hB₀ blocks par`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Linearity of `bbfAct` in the Root Functional -/

theorem bbfAct_add {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (Λ₀ : Finset (ℤ × ℤ))
    (w : Finset (ℤ × ℤ) → (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ) :
    ∀ (n : ℕ) (Γ' : Finset (Finset (ℤ × ℤ))), Γ'.card = n →
      (∀ B ∈ Γ', IsSmoothPoly (w B)) →
      ∀ {k : ℕ} (blocks : Fin (k + 1) → Finset (ℤ × ℤ)) (t : Fin k → ℝ)
        (Φ₁ Φ₂ : (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ), IsSmoothPoly Φ₁ → IsSmoothPoly Φ₂ →
        bbfAct hM hm Λ₀ w blocks t (fun φ => Φ₁ φ + Φ₂ φ) Γ' =
          bbfAct hM hm Λ₀ w blocks t Φ₁ Γ' + bbfAct hM hm Λ₀ w blocks t Φ₂ Γ'
  | 0, Γ', hcard, _, _, blocks, t, Φ₁, Φ₂, h1, h2 => by
    have hΓ : Γ' = ∅ := Finset.card_eq_zero.mp hcard
    subst hΓ; simp_rw [bbfAct_empty]
    exact integral_add
      (HasPolyBound.integrable (h1.contDiff 0).continuous h1.hasPolyBound _ _)
      (HasPolyBound.integrable (h2.contDiff 0).continuous h2.hasPolyBound _ _)
  | n + 1, Γ', hcard, hw, k, blocks, t, Φ₁, Φ₂, h1, h2 => by
    have hΓ : Γ' ≠ ∅ := by intro h; rw [h, Finset.card_empty] at hcard; omega
    rw [bbfAct_nonempty hM hm Λ₀ w blocks t _ hΓ,
      bbfAct_nonempty hM hm Λ₀ w blocks t Φ₁ hΓ,
      bbfAct_nonempty hM hm Λ₀ w blocks t Φ₂ hΓ,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun B' hB' => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_add]; congr 1
    have hsnoc_c : Continuous (fun u : ℝ => snocReal t u) := continuous_pi fun j => by
      by_cases hj : j = Fin.last k
      · subst hj; simp only [snocReal_last]; exact continuous_id
      · have hjlt : j.1 < k := lt_of_le_of_ne (Fin.is_le j) (fun h => hj (Fin.ext h))
        have hjeq : j = (⟨j.1, hjlt⟩ : Fin k).castSucc := Fin.ext rfl
        rw [hjeq]; simp only [snocReal_castSucc]; exact continuous_const
    have hcont : ∀ (Φ : (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ), IsSmoothPoly Φ →
        Continuous (fun u : ℝ => ∑ x : ↥(unionUnitSquares M Λ₀), ∑ y : ↥(unionUnitSquares M Λ₀),
          if sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B' then
            latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 y.1 *
              bbfAct hM hm Λ₀ w (snocBlock blocks B') (snocReal t u)
                (fun φ => coordDeriv x Φ φ * coordDeriv y (w B') φ) (Γ'.erase B')
          else 0) := fun Φ hΦ =>
      continuous_finsetSum Finset.univ fun x _ => continuous_finsetSum Finset.univ fun y _ => by
        by_cases hxy : sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B'
        · simp only [hxy, and_self, ↓reduceIte]
          have hc := continuous_bbfAct hM hm Λ₀ w n (Γ'.erase B')
            (by rw [Finset.card_erase_of_mem hB', hcard]; simp)
            (fun B hB => hw B (Finset.mem_of_mem_erase hB))
            (snocBlock blocks B') (fun φ => coordDeriv x Φ φ * coordDeriv y (w B') φ)
            ((hΦ.deriv x).mul ((hw B' hB').deriv y))
          exact continuous_const.mul (hc.comp hsnoc_c)
        · simp only [hxy, ↓reduceIte]; exact continuous_const
    rw [← intervalIntegral.integral_add
      ((hcont Φ₁ h1).intervalIntegrable 0 1) ((hcont Φ₂ h2).intervalIntegrable 0 1)]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B'
    · simp only [hxy, and_self, ↓reduceIte, ← mul_add]
      congr 1
      have hfun : (fun φ => coordDeriv x (fun ψ => Φ₁ ψ + Φ₂ ψ) φ * coordDeriv y (w B') φ) =
          (fun φ => coordDeriv x Φ₁ φ * coordDeriv y (w B') φ +
            coordDeriv x Φ₂ φ * coordDeriv y (w B') φ) := funext fun φ => by
        rw [coordDeriv_add ((h1.contDiff 1).differentiable (by decide) φ)
          ((h2.contDiff 1).differentiable (by decide) φ), add_mul]
      rw [hfun]
      exact bbfAct_add hM hm Λ₀ w n (Γ'.erase B')
        (by rw [Finset.card_erase_of_mem hB', hcard]; simp)
        (fun B hB => hw B (Finset.mem_of_mem_erase hB))
        (snocBlock blocks B') (snocReal t u) _ _
        ((h1.deriv x).mul ((hw B' hB').deriv y)) ((h2.deriv x).mul ((hw B' hB').deriv y))
    · simp only [hxy, ↓reduceIte, add_zero]

theorem bbfAct_const_mul {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (Λ₀ : Finset (ℤ × ℤ))
    (w : Finset (ℤ × ℤ) → (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ) :
    ∀ (n : ℕ) (Γ' : Finset (Finset (ℤ × ℤ))), Γ'.card = n →
      (∀ B ∈ Γ', IsSmoothPoly (w B)) →
      ∀ {k : ℕ} (blocks : Fin (k + 1) → Finset (ℤ × ℤ)) (t : Fin k → ℝ) (c : ℝ)
        (Φ : (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ), IsSmoothPoly Φ →
        bbfAct hM hm Λ₀ w blocks t (fun φ => c * Φ φ) Γ' =
          c * bbfAct hM hm Λ₀ w blocks t Φ Γ'
  | 0, Γ', hcard, _, _, blocks, t, c, Φ, _ => by
    have hΓ : Γ' = ∅ := Finset.card_eq_zero.mp hcard
    subst hΓ; simp_rw [bbfAct_empty]; exact integral_const_mul c Φ
  | n + 1, Γ', hcard, hw, k, blocks, t, c, Φ, hΦ => by
    have hΓ : Γ' ≠ ∅ := by intro h; rw [h, Finset.card_empty] at hcard; omega
    rw [bbfAct_nonempty hM hm Λ₀ w blocks t _ hΓ,
      bbfAct_nonempty hM hm Λ₀ w blocks t Φ hΓ, Finset.mul_sum]
    refine Finset.sum_congr rfl fun B' hB' => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, mul_comm c (chainTailProd t i), mul_assoc]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B'
    · simp only [hxy, and_self, ↓reduceIte]
      have hfun : (fun φ => coordDeriv x (fun ψ => c * Φ ψ) φ * coordDeriv y (w B') φ) =
          (fun φ => c * (coordDeriv x Φ φ * coordDeriv y (w B') φ)) := funext fun φ => by
        rw [coordDeriv_const_mul ((hΦ.contDiff 1).differentiable (by decide) φ), mul_assoc]
      rw [hfun, bbfAct_const_mul hM hm Λ₀ w n (Γ'.erase B')
        (by rw [Finset.card_erase_of_mem hB', hcard]; simp)
        (fun B hB => hw B (Finset.mem_of_mem_erase hB))
        (snocBlock blocks B') (snocReal t u) c _ ((hΦ.deriv x).mul ((hw B' hB').deriv y))]
      ring
    · simp only [hxy, ↓reduceIte, mul_zero]

theorem bbfAct_finsetSum {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (Λ₀ : Finset (ℤ × ℤ))
    (w : Finset (ℤ × ℤ) → (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ)
    {Γ' : Finset (Finset (ℤ × ℤ))} (hw : ∀ B ∈ Γ', IsSmoothPoly (w B))
    {k : ℕ} (blocks : Fin (k + 1) → Finset (ℤ × ℤ)) (t : Fin k → ℝ)
    {α : Type*} [DecidableEq α] (s : Finset α)
    (Φ : α → (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ) (hΦ : ∀ a ∈ s, IsSmoothPoly (Φ a)) :
    bbfAct hM hm Λ₀ w blocks t (fun φ => ∑ a ∈ s, Φ a φ) Γ' =
      ∑ a ∈ s, bbfAct hM hm Λ₀ w blocks t (Φ a) Γ' := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h0 := bbfAct_const_mul hM hm Λ₀ w Γ'.card Γ' rfl hw blocks t 0 (fun _ => 0)
      (isSmoothPoly_const 0)
    simpa using h0
  | insert a s ha ih =>
    have hfa : IsSmoothPoly (Φ a) := hΦ a (Finset.mem_insert_self a s)
    have hfs : ∀ b ∈ s, IsSmoothPoly (Φ b) := fun b hb => hΦ b (Finset.mem_insert_of_mem hb)
    simp_rw [Finset.sum_insert ha]
    rw [bbfAct_add hM hm Λ₀ w Γ'.card Γ' rfl hw blocks t (Φ a) (fun φ => ∑ b ∈ s, Φ b φ)
      hfa (IsSmoothPoly.finsetSum s hfs), ih hfs]

/-! ### 2. Product Rule and Site-Summed Partial Tree Functional -/

private theorem differentiableAt_finsetProd {ι α : Type*} [Fintype ι] [DecidableEq α]
    (s : Finset α) (f : α → (ι → ℝ) → ℝ) (φ : ι → ℝ)
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) φ) :
    DifferentiableAt ℝ (fun ψ => ∏ a ∈ s, f a ψ) φ := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.prod_empty]; exact differentiableAt_const 1
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).mul
      (ih fun b hb => hf b (Finset.mem_insert_of_mem hb))

theorem coordDeriv_finsetProd {ι α : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq α]
    (s : Finset α) (f : α → (ι → ℝ) → ℝ) (i : ι) (φ : ι → ℝ)
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) φ) :
    coordDeriv i (fun ψ => ∏ a ∈ s, f a ψ) φ =
      ∑ a ∈ s, coordDeriv i (f a) φ * ∏ b ∈ s.erase a, f b φ := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty, Finset.sum_empty]
    unfold coordDeriv; simp
  | insert a s ha ih =>
    have hfa := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ b ∈ s, DifferentiableAt ℝ (f b) φ := fun b hb => hf b (Finset.mem_insert_of_mem hb)
    have hprod_diff : DifferentiableAt ℝ (fun ψ => ∏ b ∈ s, f b ψ) φ :=
      differentiableAt_finsetProd s f φ hfs
    simp_rw [Finset.prod_insert ha]
    rw [coordDeriv_mul hfa hprod_diff, ih hfs, Finset.sum_insert ha, Finset.erase_insert ha]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b hb => ?_
    have hab : a ≠ b := fun h => ha (h ▸ hb)
    have hmem : a ∉ s.erase b := fun h => ha (Finset.mem_of_mem_erase h)
    rw [Finset.erase_insert_of_ne hab, Finset.prod_insert hmem]; ring

/-- Non-dependent `Fin.snoc` for site-pair tuples `Fin k → ↥Ω₀ × ↥Ω₀`. -/
def snocPair {α : Type*} {k : ℕ} (f : Fin k → α) (a : α) : Fin (k + 1) → α :=
  Fin.snoc (α := fun _ => α) f a

theorem snocPair_last {α : Type*} {k : ℕ} (f : Fin k → α) (a : α) :
    snocPair f a (Fin.last k) = a := by simp [snocPair]

theorem snocPair_castSucc {α : Type*} {k : ℕ} (f : Fin k → α) (a : α) (r : Fin k) :
    snocPair f a r.castSucc = f r := by simp [snocPair]

/-- Incident site list at block index `j : Fin (k + 1)` along a partial ordering `(par, edgeSites)`. -/
def partialIncSites {M : ℕ} {Λ₀ : Finset (ℤ × ℤ)} {k : ℕ}
    (par : Fin k → Fin (k + 1))
    (edgeSites : Fin k → ↥(unionUnitSquares M Λ₀) × ↥(unionUnitSquares M Λ₀))
    (j : Fin (k + 1)) : List ↥(unionUnitSquares M Λ₀) :=
  (if hj : j.1 = 0 then [] else [(edgeSites ⟨j.1 - 1, by omega⟩).2]) ++
    ((List.finRange k).filter fun r => par r = j).map fun r => (edgeSites r).1

theorem partialIncSites_snoc_last {M : ℕ} {Λ₀ : Finset (ℤ × ℤ)} {k : ℕ}
    (par : Fin k → Fin (k + 1)) (i : Fin (k + 1))
    (edgeSites : Fin k → ↥(unionUnitSquares M Λ₀) × ↥(unionUnitSquares M Λ₀))
    (x y : ↥(unionUnitSquares M Λ₀)) :
    partialIncSites (snocPar par i) (snocPair edgeSites (x, y)) (Fin.last (k + 1)) = [y] := by
  unfold partialIncSites
  have hne : (Fin.last (k + 1)).1 ≠ 0 := by simp
  rw [dif_neg hne]
  have hidx : (⟨(Fin.last (k + 1)).1 - 1, by simp⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp)
  rw [hidx, snocPair_last]
  have hfilt : (List.finRange (k + 1)).filter (fun r => snocPar par i r = Fin.last (k + 1)) = [] := by
    rw [List.filter_eq_nil_iff]
    intro r _
    simp only [decide_eq_true_eq]
    by_cases hr : r = Fin.last k
    · subst hr; rw [snocPar_last]; exact Fin.castSucc_ne_last i
    · have hrlt : r.1 < k := lt_of_le_of_ne (Fin.is_le r) (fun h => hr (Fin.ext h))
      have hreq : r = (⟨r.1, hrlt⟩ : Fin k).castSucc := Fin.ext rfl
      rw [hreq, snocPar_castSucc]; exact Fin.castSucc_ne_last _
  rw [hfilt]; simp

theorem partialIncSites_snoc_castSucc {M : ℕ} {Λ₀ : Finset (ℤ × ℤ)} {k : ℕ}
    (par : Fin k → Fin (k + 1)) (i l : Fin (k + 1))
    (edgeSites : Fin k → ↥(unionUnitSquares M Λ₀) × ↥(unionUnitSquares M Λ₀))
    (x y : ↥(unionUnitSquares M Λ₀)) :
    partialIncSites (snocPar par i) (snocPair edgeSites (x, y)) l.castSucc =
      if l = i then partialIncSites par edgeSites i ++ [x] else partialIncSites par edgeSites l := by
  unfold partialIncSites
  have hhead : (if hj : l.castSucc.1 = 0 then []
      else [(snocPair edgeSites (x, y) ⟨l.castSucc.1 - 1, by omega⟩).2]) =
      (if hj : l.1 = 0 then [] else [(edgeSites ⟨l.1 - 1, by omega⟩).2]) := by
    by_cases h0 : l.1 = 0
    · simp [h0]
    · simp only [Fin.val_castSucc, dif_neg h0]
      have hidx : (⟨l.1 - 1, by omega⟩ : Fin (k + 1)) = (⟨l.1 - 1, by omega⟩ : Fin k).castSucc :=
        Fin.ext rfl
      rw [hidx, snocPair_castSucc]
  have htail : ((List.finRange (k + 1)).filter fun r => snocPar par i r = l.castSucc).map
        (fun r => (snocPair edgeSites (x, y) r).1) =
      (((List.finRange k).filter fun r => par r = l).map fun r => (edgeSites r).1) ++
        (if l = i then [x] else []) := by
    rw [List.finRange_succ_last, List.filter_append, List.map_append]
    congr 1
    · rw [List.filter_map, List.map_map]
      have hcomp : ((fun r : Fin (k + 1) => decide (snocPar par i r = l.castSucc)) ∘ Fin.castSucc) =
          fun r : Fin k => decide (par r = l) := funext fun r => by
        simp [snocPar_castSucc, Fin.castSucc_inj]
      rw [hcomp]
      refine List.map_congr_left fun r _ => ?_
      simp [snocPair_castSucc]
    · simp only [List.filter_cons, snocPar_last, Fin.castSucc_inj, List.filter_nil]
      by_cases hli : l = i
      · subst hli; simp [snocPair_last]
      · have hil : ¬ (i = l) := fun h => hli h.symm
        simp [hli, hil]
  by_cases hli : l = i
  · subst hli; rw [if_pos rfl, hhead, htail, if_pos rfl, List.append_assoc]
  · rw [if_neg hli, hhead, htail, if_neg hli, List.append_nil]

/-- Site-summed partial tree functional along a partial ordering `(blocks, par)`. -/
def partialTreeFunc (M : ℕ) (m : ℝ) (Λ₀ : Finset (ℤ × ℤ))
    (w : Finset (ℤ × ℤ) → (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ)
    {k : ℕ} (blocks : Fin (k + 1) → Finset (ℤ × ℤ)) (par : Fin k → Fin (k + 1))
    (φ : ↥(unionUnitSquares M Λ₀) → ℝ) : ℝ :=
  ∑ edgeSites : Fin k → ↥(unionUnitSquares M Λ₀) × ↥(unionUnitSquares M Λ₀),
    if ∀ r : Fin k, sqOf M (edgeSites r).1.1 ∈ blocks (par r) ∧
        sqOf M (edgeSites r).2.1 ∈ blocks r.succ then
      (∏ r : Fin k, latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀)
        (edgeSites r).1.1 (edgeSites r).2.1) *
      (∏ j : Fin (k + 1), iterCoordDeriv (partialIncSites par edgeSites j) (w (blocks j)) φ)
    else 0

theorem isSmoothPoly_partialTreeFunc {M : ℕ} {m : ℝ} {Λ₀ : Finset (ℤ × ℤ)}
    {w : Finset (ℤ × ℤ) → (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ}
    {k : ℕ} {blocks : Fin (k + 1) → Finset (ℤ × ℤ)} (par : Fin k → Fin (k + 1))
    (hw : ∀ j : Fin (k + 1), IsSmoothPoly (w (blocks j))) :
    IsSmoothPoly (partialTreeFunc M m Λ₀ w blocks par) := by
  unfold partialTreeFunc
  refine IsSmoothPoly.finsetSum Finset.univ fun edgeSites _ => ?_
  by_cases hcond : ∀ r : Fin k, sqOf M (edgeSites r).1.1 ∈ blocks (par r) ∧
      sqOf M (edgeSites r).2.1 ∈ blocks r.succ
  · simp_rw [if_pos hcond]
    exact (IsSmoothPoly.finsetProd Finset.univ fun j _ => (hw j).iterDeriv _).const_mul _
  · simp_rw [if_neg hcond]; exact isSmoothPoly_const 0

theorem partialTreeFunc_zero (M : ℕ) (m : ℝ) (Λ₀ : Finset (ℤ × ℤ))
    (w : Finset (ℤ × ℤ) → (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ) (B₀ : Finset (ℤ × ℤ)) :
    partialTreeFunc M m Λ₀ w (fun _ : Fin 1 => B₀) (fun i : Fin 0 => Fin.elim0 i) = w B₀ := by
  funext φ; unfold partialTreeFunc
  rw [Fintype.sum_unique]
  simp [partialIncSites, iterCoordDeriv]

/-- Equivalence `(Fin k → α) × α ≃ (Fin (k + 1) → α)` given by `snocPair`. -/
def snocPairEquiv {α : Type*} (k : ℕ) : (Fin k → α) × α ≃ (Fin (k + 1) → α) where
  toFun p := snocPair p.1 p.2
  invFun f := (fun r : Fin k => f r.castSucc, f (Fin.last k))
  left_inv p := by
    refine Prod.ext (funext fun r => snocPair_castSucc p.1 p.2 r) (snocPair_last p.1 p.2)
  right_inv f := by
    funext r
    by_cases hr : r = Fin.last k
    · subst hr; exact snocPair_last _ _
    · have hrlt : r.1 < k := lt_of_le_of_ne (Fin.is_le r) (fun h => hr (Fin.ext h))
      have hreq : r = (⟨r.1, hrlt⟩ : Fin k).castSucc := Fin.ext rfl
      dsimp only; rw [hreq, snocPair_castSucc]

theorem snocPairEquiv_apply {α : Type*} (k : ℕ) (p : (Fin k → α) × α) :
    snocPairEquiv k p = snocPair p.1 p.2 := rfl

/-- Exact one-step identity: summing `(x, y)` weighted by `G(x, y)` over `coordDeriv x` of
`partialTreeFunc blocks par` times `coordDeriv y (w B')` yields `partialTreeFunc (snocBlock) (snocPar)`. -/
theorem partialTreeFunc_step {M : ℕ} {m : ℝ} {Λ₀ : Finset (ℤ × ℤ)}
    {w : Finset (ℤ × ℤ) → (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ}
    {k : ℕ} {blocks : Fin (k + 1) → Finset (ℤ × ℤ)} (hdisj : PairwiseDisjointBlocks blocks)
    (par : Fin k → Fin (k + 1)) (i : Fin (k + 1)) (B' : Finset (ℤ × ℤ))
    (hw : ∀ j : Fin (k + 1), IsSmoothPoly (w (blocks j)) ∧ DependsOnlyOn M Λ₀ (blocks j) (w (blocks j)))
    (φ : ↥(unionUnitSquares M Λ₀) → ℝ) :
    (∑ x : ↥(unionUnitSquares M Λ₀), ∑ y : ↥(unionUnitSquares M Λ₀),
      if sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B' then
        latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 y.1 *
          (coordDeriv x (partialTreeFunc M m Λ₀ w blocks par) φ * coordDeriv y (w B') φ)
      else 0) =
    partialTreeFunc M m Λ₀ w (snocBlock blocks B') (snocPar par i) φ := by
  let Ω := unionUnitSquares M Λ₀
  let G := latticeDirichletGreen (M : ℝ)⁻¹ m Ω
  have hderiv_ptf : ∀ x : ↥Ω, sqOf M x.1 ∈ blocks i →
      coordDeriv x (partialTreeFunc M m Λ₀ w blocks par) φ =
      ∑ edgeSites : Fin k → ↥Ω × ↥Ω,
        if ∀ r : Fin k, sqOf M (edgeSites r).1.1 ∈ blocks (par r) ∧ sqOf M (edgeSites r).2.1 ∈ blocks r.succ then
          (∏ r : Fin k, G (edgeSites r).1.1 (edgeSites r).2.1) *
          (∏ j : Fin (k + 1), iterCoordDeriv
            (if j = i then partialIncSites par edgeSites i ++ [x] else partialIncSites par edgeSites j)
            (w (blocks j)) φ)
        else 0 := fun x hx => by
    unfold partialTreeFunc
    rw [coordDeriv_finsetSum Finset.univ (F := fun edgeSites ψ =>
      if ∀ r : Fin k, sqOf M (edgeSites r).1.1 ∈ blocks (par r) ∧ sqOf M (edgeSites r).2.1 ∈ blocks r.succ then
        (∏ r : Fin k, G (edgeSites r).1.1 (edgeSites r).2.1) *
        (∏ j : Fin (k + 1), iterCoordDeriv (partialIncSites par edgeSites j) (w (blocks j)) ψ)
      else 0) (fun edgeSites _ => by
      by_cases hc : ∀ r : Fin k, sqOf M (edgeSites r).1.1 ∈ blocks (par r) ∧ sqOf M (edgeSites r).2.1 ∈ blocks r.succ
      · simp_rw [if_pos hc]
        exact (((IsSmoothPoly.finsetProd Finset.univ fun j _ => ((hw j).1).iterDeriv _).const_mul _).contDiff 1).differentiable (by decide) φ
      · simp_rw [if_neg hc]; exact differentiableAt_const 0)]
    refine Finset.sum_congr rfl fun edgeSites _ => ?_
    by_cases hc : ∀ r : Fin k, sqOf M (edgeSites r).1.1 ∈ blocks (par r) ∧ sqOf M (edgeSites r).2.1 ∈ blocks r.succ
    · simp_rw [if_pos hc]
      rw [coordDeriv_const_mul (((IsSmoothPoly.finsetProd Finset.univ fun j _ => ((hw j).1).iterDeriv _).contDiff 1).differentiable (by decide) φ)]
      congr 1
      rw [coordDeriv_finsetProd Finset.univ _ x φ (fun j _ => (((hw j).1.iterDeriv _).contDiff 1).differentiable (by decide) φ)]
      have hsingle : ∀ j ∈ (Finset.univ : Finset (Fin (k + 1))), j ≠ i →
          coordDeriv x (iterCoordDeriv (partialIncSites par edgeSites j) (w (blocks j))) φ *
            ∏ b ∈ Finset.univ.erase j, iterCoordDeriv (partialIncSites par edgeSites b) (w (blocks b)) φ = 0 := by
        intro j _ hji
        have hnot : sqOf M x.1 ∉ blocks j := Finset.disjoint_left.mp (hdisj i j hji.symm) hx
        rw [coordDeriv_eq_zero_of_not_mem_support ((((hw j).1.iterDeriv _).contDiff 1).differentiable (by decide))
          ((hw j).2.iterDeriv (hw j).1 _) hnot, zero_mul]
      rw [Finset.sum_eq_single i hsingle (fun h => absurd (Finset.mem_univ i) h),
        show coordDeriv x (iterCoordDeriv (partialIncSites par edgeSites i) (w (blocks i))) φ =
          iterCoordDeriv (partialIncSites par edgeSites i ++ [x]) (w (blocks i)) φ by rw [iterCoordDeriv_append]; rfl,
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), if_pos rfl]
      congr 1
      exact Finset.prod_congr rfl fun b hb => by rw [if_neg (Finset.mem_erase.mp hb).1]
    · simp_rw [if_neg hc]; unfold coordDeriv; simp
  have hre : (∑ x : ↥Ω, ∑ y : ↥Ω,
      if sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B' then
        G x.1 y.1 * (coordDeriv x (partialTreeFunc M m Λ₀ w blocks par) φ * coordDeriv y (w B') φ)
      else 0) =
    ∑ xy : ↥Ω × ↥Ω, ∑ edgeSites : Fin k → ↥Ω × ↥Ω,
      if (∀ r : Fin k, sqOf M (edgeSites r).1.1 ∈ blocks (par r) ∧ sqOf M (edgeSites r).2.1 ∈ blocks r.succ) ∧
          (sqOf M xy.1.1 ∈ blocks i ∧ sqOf M xy.2.1 ∈ B') then
        ((∏ r : Fin k, G (edgeSites r).1.1 (edgeSites r).2.1) * G xy.1.1 xy.2.1) *
        ((∏ j : Fin (k + 1), iterCoordDeriv
            (if j = i then partialIncSites par edgeSites i ++ [xy.1] else partialIncSites par edgeSites j)
            (w (blocks j)) φ) * coordDeriv xy.2 (w B') φ)
      else 0 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    by_cases hxy : sqOf M x.1 ∈ blocks i ∧ sqOf M y.1 ∈ B'
    · rw [if_pos hxy, hderiv_ptf x hxy.1, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun edgeSites _ => ?_
      by_cases hc : ∀ r : Fin k, sqOf M (edgeSites r).1.1 ∈ blocks (par r) ∧ sqOf M (edgeSites r).2.1 ∈ blocks r.succ
      · rw [if_pos hc, if_pos ⟨hc, hxy⟩]; ring
      · rw [if_neg hc, if_neg (fun h => hc h.1), zero_mul, mul_zero]
    · rw [if_neg hxy]; symm; exact Finset.sum_eq_zero fun _ _ => if_neg fun h => hxy h.2
  rw [hre, Finset.sum_comm]
  rw [← Fintype.sum_prod_type (f := fun p : (Fin k → ↥Ω × ↥Ω) × (↥Ω × ↥Ω) =>
    if (∀ r : Fin k, sqOf M (p.1 r).1.1 ∈ blocks (par r) ∧ sqOf M (p.1 r).2.1 ∈ blocks r.succ) ∧
        (sqOf M p.2.1.1 ∈ blocks i ∧ sqOf M p.2.2.1 ∈ B') then
      ((∏ r : Fin k, G (p.1 r).1.1 (p.1 r).2.1) * G p.2.1.1 p.2.2.1) *
      ((∏ j : Fin (k + 1), iterCoordDeriv
          (if j = i then partialIncSites par p.1 i ++ [p.2.1] else partialIncSites par p.1 j)
          (w (blocks j)) φ) *
        coordDeriv p.2.2 (w B') φ)
    else 0)]
  unfold partialTreeFunc
  refine Fintype.sum_equiv (snocPairEquiv k) _ _ fun p => ?_
  have hcond_iff :
      ((∀ r : Fin k, sqOf M (p.1 r).1.1 ∈ blocks (par r) ∧ sqOf M (p.1 r).2.1 ∈ blocks r.succ) ∧
        (sqOf M p.2.1.1 ∈ blocks i ∧ sqOf M p.2.2.1 ∈ B')) ↔
      (∀ r : Fin (k + 1), sqOf M (snocPair p.1 p.2 r).1.1 ∈ snocBlock blocks B' (snocPar par i r) ∧
        sqOf M (snocPair p.1 p.2 r).2.1 ∈ snocBlock blocks B' r.succ) := by
    constructor
    · rintro ⟨hc, hxy⟩ r
      by_cases hr : r = Fin.last k
      · subst hr; rw [snocPair_last, snocPar_last, snocBlock_castSucc]
        have hls : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext (by simp)
        rw [hls, snocBlock_last]; exact hxy
      · have hrlt : r.1 < k := lt_of_le_of_ne (Fin.is_le r) (fun h => hr (Fin.ext h))
        have hreq : r = (⟨r.1, hrlt⟩ : Fin k).castSucc := Fin.ext rfl
        rw [hreq, snocPair_castSucc, snocPar_castSucc, snocBlock_castSucc]
        have hs : (⟨r.1, hrlt⟩ : Fin k).castSucc.succ = (⟨r.1, hrlt⟩ : Fin k).succ.castSucc :=
          Fin.ext rfl
        rw [hs, snocBlock_castSucc]; exact hc ⟨r.1, hrlt⟩
    · intro hall
      refine ⟨fun r => ?_, ?_⟩
      · have h := hall r.castSucc
        rw [snocPair_castSucc, snocPar_castSucc, snocBlock_castSucc] at h
        have hs : r.castSucc.succ = r.succ.castSucc := Fin.ext rfl
        rw [hs, snocBlock_castSucc] at h; exact h
      · have h := hall (Fin.last k)
        rw [snocPair_last, snocPar_last, snocBlock_castSucc] at h
        have hls : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext (by simp)
        rw [hls, snocBlock_last] at h; exact h
  split_ifs with h1 h2 h3
  · congr 1
    · rw [Fin.prod_univ_castSucc (n := k)]
      simp [G, Ω, snocPairEquiv_apply, snocPair_castSucc, snocPair_last]
    · rw [Fin.prod_univ_castSucc (n := k + 1)]
      congr 1
      · refine Finset.prod_congr rfl fun j _ => ?_
        rw [snocBlock_castSucc, snocPairEquiv_apply, partialIncSites_snoc_castSucc]
      · rw [snocBlock_last, snocPairEquiv_apply, partialIncSites_snoc_last]; rfl
  · exact absurd (hcond_iff.mp h1) h2
  · exact absurd (hcond_iff.mpr h3) h1
  · rfl

/-! ### 3. Matching `partialTreeFunc` at `Γ' = ∅` to `treeExpect` -/

theorem partialTreeFunc_integral_eq_treeExpect {M : ℕ} {m : ℝ} {Λ₀ : Finset (ℤ × ℤ)}
    {w : Finset (ℤ × ℤ) → (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ}
    {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)} (hB₀ : B₀ ∈ V)
    {k : ℕ} {blocks : Fin (k + 1) → Finset (ℤ × ℤ)} (hinj : Function.Injective blocks)
    (h0 : blocks 0 = B₀) (hV : Finset.image blocks Finset.univ = V)
    (par : Fin k → Fin (k + 1)) (hw : ∀ B ∈ V, IsSmoothPoly (w B))
    (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ) (hC : C.PosSemidef) :
    ∫ φ, partialTreeFunc M m Λ₀ w blocks par φ ∂gaussianMeasureOfCov C hC =
      treeExpect (m := m) (B₀ := B₀) Λ₀ w V (treeOfOrder V hB₀ blocks par) C hC := by
  have himg : ∀ j : Fin (k + 1), blocks j ∈ V := fun j => by
    rw [← hV]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have himg_erase : ∀ r : Fin k, blocks r.succ ∈ V.erase B₀ := fun r =>
    Finset.mem_erase.mpr ⟨fun h => Fin.succ_ne_zero r (hinj (h.trans h0.symm)), himg r.succ⟩
  -- Equivalence `Fin k ≃ ↥(V.erase B₀)` via `r ↦ blocks r.succ`
  let eIdx : Fin k ≃ ↥(V.erase B₀) := Equiv.ofBijective
    (fun r => ⟨blocks r.succ, himg_erase r⟩)
    ⟨fun a b h => Fin.succ_injective _ (hinj (congrArg Subtype.val h)),
      fun u => by
        have huV : u.1 ∈ Finset.image blocks Finset.univ := by
          rw [hV]; exact Finset.mem_of_mem_erase u.2
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp huV
        have hj0 : j ≠ 0 := fun h => (Finset.mem_erase.mp u.2).1 (hj.symm.trans (h.symm ▸ h0))
        obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.mpr hj0
        exact ⟨r, Subtype.ext hj⟩⟩
  let eVert : Fin (k + 1) ≃ ↥V := Equiv.ofBijective
    (fun j => ⟨blocks j, himg j⟩)
    ⟨fun a b h => hinj (congrArg Subtype.val h),
      fun u => by
        have huV : u.1 ∈ Finset.image blocks Finset.univ := by rw [hV]; exact u.2
        obtain ⟨j, _, hj⟩ := Finset.mem_image.mp huV
        exact ⟨j, Subtype.ext hj⟩⟩
  let eFun : (Fin k → ↥(unionUnitSquares M Λ₀) × ↥(unionUnitSquares M Λ₀)) ≃
      (↥(V.erase B₀) → ↥(unionUnitSquares M Λ₀) × ↥(unionUnitSquares M Λ₀)) :=
    Equiv.arrowCongr eIdx (Equiv.refl _)
  unfold partialTreeFunc treeExpect
  rw [integral_finsetSum Finset.univ (fun edgeSites _ => by
    by_cases hc : ∀ r : Fin k, sqOf M (edgeSites r).1.1 ∈ blocks (par r) ∧
        sqOf M (edgeSites r).2.1 ∈ blocks r.succ
    · simp_rw [if_pos hc]
      have hsp : IsSmoothPoly (fun φ =>
          (∏ r : Fin k, latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀)
            (edgeSites r).1.1 (edgeSites r).2.1) *
          (∏ j : Fin (k + 1), iterCoordDeriv (partialIncSites par edgeSites j) (w (blocks j)) φ)) :=
        (IsSmoothPoly.finsetProd Finset.univ fun j _ =>
          (hw (blocks j) (himg j)).iterDeriv (partialIncSites par edgeSites j)).const_mul _
      exact HasPolyBound.integrable (hsp.contDiff 0).continuous hsp.hasPolyBound C hC
    · simp_rw [if_neg hc]; exact integrable_zero _ _ _)]
  refine Fintype.sum_equiv eFun _ _ fun edgeSites => ?_
  have heFun_apply : ∀ r : Fin k, eFun edgeSites (eIdx r) = edgeSites r := fun r => by
    simp [eFun]
  have hcond_iff :
      (∀ r : Fin k, sqOf M (edgeSites r).1.1 ∈ blocks (par r) ∧ sqOf M (edgeSites r).2.1 ∈ blocks r.succ) ↔
      (∀ v : ↥(V.erase B₀),
        sqOf M (eFun edgeSites v).1.1 ∈ (treeOfOrder V hB₀ blocks par ⟨v.1, Finset.mem_of_mem_erase v.2⟩).1 ∧
        sqOf M (eFun edgeSites v).2.1 ∈ v.1) := by
    constructor
    · intro hc v
      obtain ⟨r, rfl⟩ := eIdx.surjective v
      rw [heFun_apply r]
      have hp := treeOfOrder_apply_succ hB₀ hinj himg par r
      change sqOf M (edgeSites r).1.1 ∈ (treeOfOrder V hB₀ blocks par ⟨blocks r.succ, himg r.succ⟩).1 ∧
        sqOf M (edgeSites r).2.1 ∈ blocks r.succ
      rw [hp]; exact hc r
    · intro hc r
      have h := hc (eIdx r)
      rw [heFun_apply r] at h
      have hp := treeOfOrder_apply_succ hB₀ hinj himg par r
      change sqOf M (edgeSites r).1.1 ∈ (treeOfOrder V hB₀ blocks par ⟨blocks r.succ, himg r.succ⟩).1 ∧
        sqOf M (edgeSites r).2.1 ∈ blocks r.succ at h
      rwa [hp] at h
  by_cases hc : ∀ r : Fin k, sqOf M (edgeSites r).1.1 ∈ blocks (par r) ∧
      sqOf M (edgeSites r).2.1 ∈ blocks r.succ
  · simp_rw [if_pos hc, if_pos (hcond_iff.mp hc)]
    rw [integral_const_mul]
    congr 1
    · exact Fintype.prod_equiv eIdx _ _ fun r => by rw [heFun_apply r]
    · refine integral_congr_ae (Filter.Eventually.of_forall fun φ => ?_)
      refine Fintype.prod_equiv eVert _ _ fun j => ?_
      have hperm : (partialIncSites par edgeSites j).Perm
          (treeIncSites V (treeOfOrder V hB₀ blocks par) (eFun edgeSites) (eVert j)) := by
        unfold partialIncSites treeIncSites
        refine List.Perm.append ?_ ?_
        · by_cases hj0 : j.1 = 0
          · have hjz : j = 0 := Fin.ext hj0
            have hbe : (eVert j).1 = B₀ := by subst hjz; exact h0
            rw [dif_pos hj0, dif_pos hbe]
          · have hne : (eVert j).1 ≠ B₀ := fun h => hj0 (by
              have : j = 0 := hinj (h.trans h0.symm); simp [this])
            rw [dif_neg hj0, dif_neg hne]
            have hidx_eq : eIdx ⟨j.1 - 1, by omega⟩ = ⟨(eVert j).1, Finset.mem_erase.mpr ⟨hne, (eVert j).2⟩⟩ :=
              Subtype.ext (by
                show blocks (⟨j.1 - 1, by omega⟩ : Fin k).succ = blocks j
                congr 1; exact Fin.ext (by simp; omega))
            rw [← hidx_eq, heFun_apply]
        · let L1 : List ↥(V.erase B₀) := ((List.finRange k).filter fun r => par r = j).map eIdx
          let L2 : List ↥(V.erase B₀) := ((V.erase B₀).attach.filter fun v =>
            treeOfOrder V hB₀ blocks par ⟨v.1, Finset.mem_of_mem_erase v.2⟩ = eVert j).toList
          have hL12 : L1.Perm L2 := by
            rw [List.perm_ext_iff_of_nodup]
            · intro v
              obtain ⟨r, rfl⟩ := eIdx.surjective v
              simp only [L1, L2, List.mem_map, List.mem_filter, List.mem_finRange, true_and,
                decide_eq_true_eq, Finset.mem_toList, Finset.mem_filter, Finset.mem_attach]
              have hp : treeOfOrder V hB₀ blocks par ⟨blocks r.succ, himg r.succ⟩ =
                  ⟨blocks (par r), himg (par r)⟩ := treeOfOrder_apply_succ hB₀ hinj himg par r
              constructor
              · rintro ⟨r', hr', heq⟩
                have hrr' : r' = r := eIdx.injective heq
                subst hrr'
                change treeOfOrder V hB₀ blocks par ⟨blocks r'.succ, himg r'.succ⟩ = ⟨blocks j, himg j⟩
                rw [hp, hr']
              · intro hpv
                refine ⟨r, ?_, rfl⟩
                change treeOfOrder V hB₀ blocks par ⟨blocks r.succ, himg r.succ⟩ = ⟨blocks j, himg j⟩ at hpv
                rw [hp] at hpv
                exact hinj (congrArg Subtype.val hpv)
            · exact ((List.nodup_finRange k).filter _).map eIdx.injective
            · exact Finset.nodup_toList _
          have hmap := hL12.map (fun v => (eFun edgeSites v).1)
          have hlhs : L1.map (fun v => (eFun edgeSites v).1) =
              ((List.finRange k).filter fun r => par r = j).map fun r => (edgeSites r).1 := by
            simp only [L1, List.map_map]
            exact List.map_congr_left fun r _ => by simp [heFun_apply r]
          rwa [← hlhs]
      exact congrFun (iterCoordDeriv_perm (hw (blocks j) (himg j)) hperm) φ
  · simp_rw [if_neg hc, if_neg (fun h => hc (hcond_iff.mpr h))]
    exact integral_zero _ _

end

end SymmetryPhysics.QFT2D.Phi42D
