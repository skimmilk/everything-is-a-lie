/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterBBF
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Rooted Tree-Graph Structure and Pending-Edge Monomial for BBF Activities

Provides the rooted spanning-tree combinatorics and pending-edge monomial `pendingProd`
underlying the tree-graph upper bound on `bbfAct`:

1. **Schwarz symmetry (`coordDeriv_comm`, `iterCoordDeriv_perm`):** `iterCoordDeriv xs F` is
   invariant under permutations of `xs` for `IsSmoothPoly F`.
2. **Rooted spanning trees (`IsRootedTree`, `rootedTrees`, `treeIncSites`, `treeExpect`):**
   for any finite block set `V ∋ B₀`, `treeExpect` sums over all valid tree-edge site pairs and
   evaluates the factorized derivative expectation under a covariance `C`.
3. **Pending-edge monomial (`pendingProd`, `chainTailProd_mul_pendingProd_snoc`,
   `treeFrontier_nonempty`, `filter_extendsPartial_full`):**
   establishes the exact monomial identity and frontier nonemptiness used to sum `∏ (1 / c_j) = 1`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Schwarz Symmetry for `coordDeriv` and `iterCoordDeriv` -/

theorem coordDeriv_comm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : ContDiff ℝ 2 F) (i j : ι) (φ : ι → ℝ) :
    coordDeriv i (coordDeriv j F) φ = coordDeriv j (coordDeriv i F) φ := by
  have hsym := (hF.contDiffAt (x := φ)).isSymmSndFDerivAt (by norm_num)
  have h1 : ∀ a b : ι, coordDeriv a (coordDeriv b F) φ =
      fderiv ℝ (fderiv ℝ F) φ (Pi.single a 1) (Pi.single b 1) := fun a b => by
    unfold coordDeriv
    have hdiff : DifferentiableAt ℝ (fderiv ℝ F) φ :=
      (hF.fderiv_right (m := (1 : ℕ∞)) (by norm_num)).differentiable (by decide) φ
    have hclm := (ContinuousLinearMap.apply ℝ ℝ (Pi.single b (1 : ℝ) : ι → ℝ)).hasFDerivAt
      (x := fderiv ℝ F φ)
    have hcomp := hclm.comp φ hdiff.hasFDerivAt
    change fderiv ℝ ((ContinuousLinearMap.apply ℝ ℝ (Pi.single b (1 : ℝ) : ι → ℝ)) ∘ fderiv ℝ F) φ
      (Pi.single a 1) = _
    rw [hcomp.fderiv]; rfl
  rw [h1 i j, h1 j i]
  exact hsym.eq (Pi.single i 1) (Pi.single j 1)

theorem iterCoordDeriv_append {ι : Type*} [DecidableEq ι] (xs ys : List ι) (F : (ι → ℝ) → ℝ) :
    iterCoordDeriv (xs ++ ys) F = iterCoordDeriv ys (iterCoordDeriv xs F) := by
  induction xs generalizing F with
  | nil => rfl
  | cons x xs ih => exact ih (coordDeriv x F)

theorem iterCoordDeriv_perm {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsSmoothPoly F) {xs ys : List ι} (hp : xs.Perm ys) :
    iterCoordDeriv xs F = iterCoordDeriv ys F := by
  induction hp generalizing F with
  | nil => rfl
  | cons x _ ih => exact ih (hF.deriv x)
  | swap x y l =>
    show iterCoordDeriv l (coordDeriv x (coordDeriv y F)) = iterCoordDeriv l (coordDeriv y (coordDeriv x F))
    rw [show coordDeriv x (coordDeriv y F) = coordDeriv y (coordDeriv x F) from
      funext fun φ => coordDeriv_comm (hF.contDiff 2) x y φ]
  | trans _ _ ih1 ih2 => exact (ih1 hF).trans (ih2 hF)

theorem IsSmoothPoly.iterDeriv {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsSmoothPoly F) (xs : List ι) : IsSmoothPoly (iterCoordDeriv xs F) := by
  intro ys; rw [← iterCoordDeriv_append]; exact hF (xs ++ ys)

theorem DependsOnlyOn.iterDeriv {M : ℕ} {Λ U : Finset (ℤ × ℤ)}
    {F : (↥(unionUnitSquares M Λ) → ℝ) → ℝ} (hF : IsSmoothPoly F)
    (hU : DependsOnlyOn M Λ U F) (xs : List ↥(unionUnitSquares M Λ)) :
    DependsOnlyOn M Λ U (iterCoordDeriv xs F) := by
  induction xs generalizing F with
  | nil => exact hU
  | cons x xs ih => exact ih (hF.deriv x) (hU.deriv ((hF.contDiff 1).differentiable (by decide)) x)

/-! ### 2. Rooted Spanning Trees and `treeExpect` -/

/-- A parent map `p : ↥V → ↥V` is a rooted spanning tree on `V` rooted at `B₀ ∈ V` if `p B₀ = B₀`,
no other vertex is a fixed point, and iterating `p` reaches `B₀` in `V.card` steps. -/
def IsRootedTree (V : Finset (Finset (ℤ × ℤ))) {B₀ : Finset (ℤ × ℤ)} (hB₀ : B₀ ∈ V)
    (p : ↥V → ↥V) : Prop :=
  p ⟨B₀, hB₀⟩ = ⟨B₀, hB₀⟩ ∧ (∀ v : ↥V, v.1 ≠ B₀ → p v ≠ v) ∧ (∀ v : ↥V, p^[V.card] v = ⟨B₀, hB₀⟩)

instance instDecidableIsRootedTree (V : Finset (Finset (ℤ × ℤ))) {B₀ : Finset (ℤ × ℤ)} (hB₀ : B₀ ∈ V)
    (p : ↥V → ↥V) : Decidable (IsRootedTree V hB₀ p) := by
  unfold IsRootedTree; infer_instance

/-- Finite set of all rooted spanning trees on `V` rooted at `B₀`. -/
def rootedTrees (V : Finset (Finset (ℤ × ℤ))) {B₀ : Finset (ℤ × ℤ)} (hB₀ : B₀ ∈ V) :
    Finset (↥V → ↥V) :=
  Finset.univ.filter (IsRootedTree V hB₀)

/-- Incident site list at block `u ∈ V` for a rooted tree `p` and tree-edge site assignment
`edgeSites : ↥(V.erase B₀) → ↥Ω₀ × ↥Ω₀`. -/
def treeIncSites {M : ℕ} {Λ₀ : Finset (ℤ × ℤ)}
    (V : Finset (Finset (ℤ × ℤ))) {B₀ : Finset (ℤ × ℤ)}
    (p : ↥V → ↥V)
    (edgeSites : ↥(V.erase B₀) → ↥(unionUnitSquares M Λ₀) × ↥(unionUnitSquares M Λ₀))
    (u : ↥V) : List ↥(unionUnitSquares M Λ₀) :=
  (if hu : u.1 = B₀ then [] else [(edgeSites ⟨u.1, Finset.mem_erase.mpr ⟨hu, u.2⟩⟩).2]) ++
    ((V.erase B₀).attach.filter fun v => p ⟨v.1, Finset.mem_of_mem_erase v.2⟩ = u).toList.map
      fun v => (edgeSites v).1

/-- Exact tree-level expectation `treeExpect` for a rooted tree `p` on `V` under covariance `C`. -/
def treeExpect {M : ℕ} {m : ℝ} (Λ₀ : Finset (ℤ × ℤ))
    (w : Finset (ℤ × ℤ) → (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ)
    (V : Finset (Finset (ℤ × ℤ))) {B₀ : Finset (ℤ × ℤ)}
    (p : ↥V → ↥V)
    (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ) (hC : C.PosSemidef) : ℝ :=
  ∑ edgeSites : ↥(V.erase B₀) → ↥(unionUnitSquares M Λ₀) × ↥(unionUnitSquares M Λ₀),
    if ∀ v : ↥(V.erase B₀),
        sqOf M (edgeSites v).1.1 ∈ (p ⟨v.1, Finset.mem_of_mem_erase v.2⟩).1 ∧
        sqOf M (edgeSites v).2.1 ∈ v.1 then
      (∏ v : ↥(V.erase B₀), latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀)
          (edgeSites v).1.1 (edgeSites v).2.1) *
      ∫ φ, (∏ u : ↥V, iterCoordDeriv (treeIncSites V p edgeSites u) (w u.1) φ)
        ∂gaussianMeasureOfCov C hC
    else 0

/-! ### 3. Ordered Tree Recursion, `pendingProd`, and `abs_bbfAct_le_treeSum` -/

/-- Non-dependent `Fin.snoc` for parent-index vectors `Fin k → Fin (k + 1)`. -/
def snocPar {k : ℕ} (par : Fin k → Fin (k + 1)) (i : Fin (k + 1)) : Fin (k + 1) → Fin (k + 2) :=
  Fin.snoc (α := fun _ => Fin (k + 2)) (fun r => (par r).castSucc) i.castSucc

theorem snocPar_last {k : ℕ} (par : Fin k → Fin (k + 1)) (i : Fin (k + 1)) :
    snocPar par i (Fin.last k) = i.castSucc := by simp [snocPar]

theorem snocPar_castSucc {k : ℕ} (par : Fin k → Fin (k + 1)) (i : Fin (k + 1)) (r : Fin k) :
    snocPar par i r.castSucc = (par r).castSucc := by simp [snocPar]

/-- A partial parent-map `par : Fin k → Fin (k + 1)` is valid if `par r ≤ r` for all `r : Fin k`. -/
def ValidPar {k : ℕ} (par : Fin k → Fin (k + 1)) : Prop :=
  ∀ r : Fin k, (par r).1 ≤ r.1

theorem validPar_snoc {k : ℕ} {par : Fin k → Fin (k + 1)} (hpar : ValidPar par) (i : Fin (k + 1)) :
    ValidPar (snocPar par i) := fun r => by
  by_cases hr : r = Fin.last k
  · subst hr; rw [snocPar_last]; simp; exact Nat.le_of_lt_succ i.2
  · have hrlt : r.1 < k := lt_of_le_of_ne (Fin.is_le r) (fun h => hr (Fin.ext h))
    have hreq : r = (⟨r.1, hrlt⟩ : Fin k).castSucc := Fin.ext rfl
    rw [hreq, snocPar_castSucc]; exact hpar ⟨r.1, hrlt⟩

/-- Rooted tree `p : ↥V → ↥V` constructed from a full block ordering `blocks : Fin (k + 1) → Block`
(bijecting onto `V` with `blocks 0 = B₀`) and valid parent indices `par : Fin k → Fin (k + 1)`. -/
def treeOfOrder (V : Finset (Finset (ℤ × ℤ))) {B₀ : Finset (ℤ × ℤ)} (hB₀ : B₀ ∈ V)
    {k : ℕ} (blocks : Fin (k + 1) → Finset (ℤ × ℤ)) (par : Fin k → Fin (k + 1))
    (u : ↥V) : ↥V :=
  if h : ∃ r : Fin k, blocks r.succ = u.1 ∧ blocks (par r) ∈ V then
    ⟨blocks (par (Classical.choose h)), (Classical.choose_spec h).2⟩
  else ⟨B₀, hB₀⟩

/-- A tree `p : ↥V → ↥V` extends the partial ordering `(blocks, par)` if `p (blocks 0) = blocks 0`
and `p (blocks r.succ) = blocks (par r)` for every `r : Fin k`. -/
def ExtendsPartial (V : Finset (Finset (ℤ × ℤ))) {k : ℕ}
    (blocks : Fin (k + 1) → Finset (ℤ × ℤ)) (par : Fin k → Fin (k + 1))
    (p : ↥V → ↥V) : Prop :=
  ∀ r : Fin k, ∀ (h1 : blocks r.succ ∈ V), (p ⟨blocks r.succ, h1⟩).1 = blocks (par r)

instance instDecidableExtendsPartial (V : Finset (Finset (ℤ × ℤ))) {k : ℕ}
    (blocks : Fin (k + 1) → Finset (ℤ × ℤ)) (par : Fin k → Fin (k + 1)) (p : ↥V → ↥V) :
    Decidable (ExtendsPartial V blocks par p) := by
  unfold ExtendsPartial; infer_instance

/-- Frontier of a rooted tree `p` between the visited block image `blocks` and unvisited `Γ_rem`. -/
def treeFrontier (V : Finset (Finset (ℤ × ℤ))) {k : ℕ}
    (blocks : Fin (k + 1) → Finset (ℤ × ℤ)) (p : ↥V → ↥V)
    (Γ_rem : Finset (Finset (ℤ × ℤ))) : Finset (Finset (ℤ × ℤ)) :=
  Γ_rem.filter fun B => ∃ (hB : B ∈ V) (i : Fin (k + 1)), (p ⟨B, hB⟩).1 = blocks i

/-- Pending-edge monomial `∏_{B ∈ Γ_rem, p B = blocks i} chainTailProd t i`. -/
def pendingProd (V : Finset (Finset (ℤ × ℤ))) {k : ℕ}
    (blocks : Fin (k + 1) → Finset (ℤ × ℤ)) (t : Fin k → ℝ) (p : ↥V → ↥V)
    (Γ_rem : Finset (Finset (ℤ × ℤ))) : ℝ :=
  ∏ B ∈ Γ_rem,
    if h : ∃ (hB : B ∈ V) (i : Fin (k + 1)), (p ⟨B, hB⟩).1 = blocks i then
      chainTailProd t (Classical.choose (Classical.choose_spec h))
    else 1

theorem pendingProd_empty (V : Finset (Finset (ℤ × ℤ))) {k : ℕ}
    (blocks : Fin (k + 1) → Finset (ℤ × ℤ)) (t : Fin k → ℝ) (p : ↥V → ↥V) :
    pendingProd V blocks t p ∅ = 1 := by simp [pendingProd]

theorem pendingProd_nonneg (V : Finset (Finset (ℤ × ℤ))) {k : ℕ}
    (blocks : Fin (k + 1) → Finset (ℤ × ℤ)) (t : Fin k → ℝ) (p : ↥V → ↥V)
    (Γ_rem : Finset (Finset (ℤ × ℤ))) :
    0 ≤ pendingProd V blocks t p Γ_rem :=
  Finset.prod_nonneg fun _ _ => by split_ifs; exact chainTailProd_nonneg _ _; exact zero_le_one

theorem pendingProd_root (V : Finset (Finset (ℤ × ℤ))) (B₀ : Finset (ℤ × ℤ))
    (p : ↥V → ↥V) (Γ' : Finset (Finset (ℤ × ℤ))) :
    pendingProd V (fun _ : Fin 1 => B₀) (fun i : Fin 0 => Fin.elim0 i) p Γ' = 1 := by
  unfold pendingProd
  refine Finset.prod_eq_one fun B _ => ?_
  split_ifs with h
  · unfold chainTailProd
    have he : Finset.univ.filter (fun j : Fin 0 => (Classical.choose (Classical.choose_spec h)).1 ≤ j.1) = ∅ :=
      Finset.eq_empty_of_forall_notMem fun j _ => Fin.elim0 j
    rw [he, Finset.prod_empty]
  · rfl

/-- Key algebraic identity for `pendingProd`: attaching `B' ∈ treeFrontier` with `p B' = blocks i`
at parameter `u ∈ [0, 1]` multiplies `pendingProd` by `u ^ (front.card - 1)`! -/
theorem chainTailProd_mul_pendingProd_snoc (V : Finset (Finset (ℤ × ℤ))) {k : ℕ}
    {blocks : Fin (k + 1) → Finset (ℤ × ℤ)} (hinj : Function.Injective blocks)
    (t : Fin k → ℝ) {p : ↥V → ↥V} {Γ_rem : Finset (Finset (ℤ × ℤ))}
    (hdisj_img : ∀ B ∈ Γ_rem, ∀ j : Fin (k + 1), blocks j ≠ B)
    {B' : Finset (ℤ × ℤ)} (hB' : B' ∈ Γ_rem) (hB'V : B' ∈ V)
    {i : Fin (k + 1)} (hi : (p ⟨B', hB'V⟩).1 = blocks i)
    {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    chainTailProd t i * pendingProd V (snocBlock blocks B') (snocReal t u) p (Γ_rem.erase B') =
      pendingProd V blocks t p Γ_rem * u ^ ((treeFrontier V blocks p Γ_rem).card - 1) := by
  have hB'_front : B' ∈ treeFrontier V blocks p Γ_rem :=
    Finset.mem_filter.mpr ⟨hB', ⟨hB'V, i, hi⟩⟩
  have hcl : clamp01 u = u := clamp01_eq_self hu0 hu1
  have hsnoc_tail_cast : ∀ j : Fin (k + 1), chainTailProd (snocReal t u) j.castSucc = chainTailProd t j * u := fun j => by
    unfold chainTailProd
    have hmem : Fin.last k ∈ Finset.univ.filter (fun r : Fin (k + 1) => j.castSucc.1 ≤ r.1) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.val_castSucc, Fin.val_last]
      exact Nat.le_of_lt_succ j.2
    rw [← Finset.mul_prod_erase _ _ hmem, snocReal_last, hcl, mul_comm]
    congr 1
    refine Finset.prod_bij (fun r hr => (⟨r.1, lt_of_le_of_ne (Fin.is_le r)
        (fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h))⟩ : Fin k)) ?_ ?_ ?_ ?_
    · intro r hr; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_erase.mp hr).2).2⟩
    · intro a _ b _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
    · intro r hr
      exact ⟨r.castSucc, Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last r,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hr).2⟩⟩, Fin.ext rfl⟩
    · intro r hr
      have hlt : r.1 < k := lt_of_le_of_ne (Fin.is_le r) (fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h))
      have hr' : r = (⟨r.1, hlt⟩ : Fin k).castSucc := Fin.ext rfl
      conv_lhs => rw [hr', snocReal_castSucc]
  have hsnoc_tail_last : chainTailProd (snocReal t u) (Fin.last (k + 1)) = 1 := by
    unfold chainTailProd
    have he : Finset.univ.filter (fun r : Fin (k + 1) => (Fin.last (k + 1)).1 ≤ r.1) = ∅ := by
      ext r; simp; omega
    rw [he, Finset.prod_empty]
  have hfac_B : ∀ B ∈ Γ_rem.erase B',
      (if h : ∃ (hB : B ∈ V) (j : Fin (k + 2)), (p ⟨B, hB⟩).1 = snocBlock blocks B' j then
        chainTailProd (snocReal t u) (Classical.choose (Classical.choose_spec h)) else 1) =
      (if h : ∃ (hB : B ∈ V) (j : Fin (k + 1)), (p ⟨B, hB⟩).1 = blocks j then
        chainTailProd t (Classical.choose (Classical.choose_spec h)) else 1) *
      (if B ∈ treeFrontier V blocks p Γ_rem then u else 1) := fun B hB => by
    have hBR : B ∈ Γ_rem := Finset.mem_of_mem_erase hB
    by_cases hf : B ∈ treeFrontier V blocks p Γ_rem
    · rcases (Finset.mem_filter.mp hf).2 with ⟨hBV, j, hj⟩
      have hex1 : ∃ (hB : B ∈ V) (r : Fin (k + 1)), (p ⟨B, hB⟩).1 = blocks r := ⟨hBV, j, hj⟩
      have hex2 : ∃ (hB : B ∈ V) (r : Fin (k + 2)), (p ⟨B, hB⟩).1 = snocBlock blocks B' r :=
        ⟨hBV, j.castSucc, by rw [snocBlock_castSucc]; exact hj⟩
      rw [dif_pos hex2, dif_pos hex1, if_pos hf]
      have hj1 : Classical.choose (Classical.choose_spec hex1) = j :=
        hinj ((Classical.choose_spec (Classical.choose_spec hex1)).symm.trans hj)
      have hj2 : Classical.choose (Classical.choose_spec hex2) = j.castSucc := by
        set r := Classical.choose (Classical.choose_spec hex2)
        have hr : (p ⟨B, hBV⟩).1 = snocBlock blocks B' r := Classical.choose_spec (Classical.choose_spec hex2)
        by_cases hrl : r = Fin.last (k + 1)
        · rw [hrl, snocBlock_last] at hr
          exact absurd (hj.symm.trans hr) (hdisj_img B' hB' j)
        · have hrlt : r.1 < k + 1 := lt_of_le_of_ne (Fin.is_le r) (fun h => hrl (Fin.ext h))
          have hreq : r = (⟨r.1, hrlt⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
          rw [hreq, snocBlock_castSucc] at hr
          have := hinj (hr.symm.trans hj)
          exact hreq.trans (congrArg Fin.castSucc this)
      rw [hj1, hj2, hsnoc_tail_cast j]
    · have hnot1 : ¬ ∃ (hB : B ∈ V) (r : Fin (k + 1)), (p ⟨B, hB⟩).1 = blocks r :=
        fun h => hf (Finset.mem_filter.mpr ⟨hBR, h⟩)
      rw [dif_neg hnot1, if_neg hf, one_mul]
      by_cases hex2 : ∃ (hB : B ∈ V) (r : Fin (k + 2)), (p ⟨B, hB⟩).1 = snocBlock blocks B' r
      · rw [dif_pos hex2]
        set r := Classical.choose (Classical.choose_spec hex2)
        have hr : (p ⟨B, Classical.choose hex2⟩).1 = snocBlock blocks B' r :=
          Classical.choose_spec (Classical.choose_spec hex2)
        have hrl : r = Fin.last (k + 1) := by
          by_contra hne
          have hrlt : r.1 < k + 1 := lt_of_le_of_ne (Fin.is_le r) (fun h => hne (Fin.ext h))
          have hreq : r = (⟨r.1, hrlt⟩ : Fin (k + 1)).castSucc := Fin.ext rfl
          rw [hreq, snocBlock_castSucc] at hr
          exact hnot1 ⟨Classical.choose hex2, ⟨r.1, hrlt⟩, hr⟩
        rw [hrl, hsnoc_tail_last]
      · rw [dif_neg hex2]
  have hB'_fac : (if h : ∃ (hB : B' ∈ V) (j : Fin (k + 1)), (p ⟨B', hB⟩).1 = blocks j then
      chainTailProd t (Classical.choose (Classical.choose_spec h)) else 1) = chainTailProd t i := by
    have hex : ∃ (hB : B' ∈ V) (j : Fin (k + 1)), (p ⟨B', hB⟩).1 = blocks j := ⟨hB'V, i, hi⟩
    rw [dif_pos hex]
    have hj : Classical.choose (Classical.choose_spec hex) = i :=
      hinj ((Classical.choose_spec (Classical.choose_spec hex)).symm.trans hi)
    rw [hj]
  unfold pendingProd
  rw [Finset.prod_congr rfl hfac_B, Finset.prod_mul_distrib, ← Finset.mul_prod_erase Γ_rem _ hB', hB'_fac]
  rw [← mul_assoc]; congr 1
  rw [← Finset.prod_filter, Finset.prod_const]
  congr 1
  have hfilt : (Γ_rem.erase B').filter (fun B => B ∈ treeFrontier V blocks p Γ_rem) =
      (treeFrontier V blocks p Γ_rem).erase B' := by
    ext B; simp only [Finset.mem_filter, Finset.mem_erase, treeFrontier]
    tauto
  rw [hfilt, Finset.card_erase_of_mem hB'_front]

/-- Every rooted tree `p` on `V` rooted at `B₀` has a nonempty frontier whenever `Γ_rem ⊆ V` is
nonempty and disjoint from the visited blocks `S = V \ Γ_rem ∋ B₀`. -/
theorem treeFrontier_nonempty {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)} (hB₀ : B₀ ∈ V)
    {k : ℕ} {blocks : Fin (k + 1) → Finset (ℤ × ℤ)} {p : ↥V → ↥V} (hp : IsRootedTree V hB₀ p)
    {Γ_rem : Finset (Finset (ℤ × ℤ))} (hΓ_sub : Γ_rem ⊆ V) (hΓ_ne : Γ_rem.Nonempty)
    (hpart : ∀ B ∈ V, B ∈ Γ_rem ↔ ∀ i : Fin (k + 1), blocks i ≠ B)
    (hB₀_vis : ∃ i : Fin (k + 1), blocks i = B₀) :
    (treeFrontier V blocks p Γ_rem).Nonempty := by
  by_contra hEmpty
  rw [Finset.not_nonempty_iff_eq_empty] at hEmpty
  have hstep : ∀ B ∈ Γ_rem, ∀ (hBV : B ∈ V), (p ⟨B, hBV⟩).1 ∈ Γ_rem := fun B hB hBV => by
    rw [hpart _ (p ⟨B, hBV⟩).2]
    intro i hi
    have hm : B ∈ treeFrontier V blocks p Γ_rem := Finset.mem_filter.mpr ⟨hB, hBV, i, hi.symm⟩
    rw [hEmpty] at hm; exact Finset.notMem_empty _ hm
  obtain ⟨B, hB⟩ := hΓ_ne
  have hiter : ∀ n : ℕ, (p^[n] ⟨B, hΓ_sub hB⟩).1 ∈ Γ_rem := fun n => by
    induction n with
    | zero => exact hB
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hstep _ ih (p^[n] ⟨B, hΓ_sub hB⟩).2
  have hroot_mem : B₀ ∈ Γ_rem := by
    have h := hiter V.card
    rw [hp.2.2 ⟨B, hΓ_sub hB⟩] at h; exact h
  obtain ⟨i₀, hi₀⟩ := hB₀_vis
  exact ((hpart B₀ hB₀).mp hroot_mem) i₀ hi₀

theorem treeOfOrder_apply_succ {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)} (hB₀ : B₀ ∈ V)
    {k : ℕ} {blocks : Fin (k + 1) → Finset (ℤ × ℤ)} (hinj : Function.Injective blocks)
    (himg : ∀ j : Fin (k + 1), blocks j ∈ V) (par : Fin k → Fin (k + 1)) (r : Fin k) :
    treeOfOrder V hB₀ blocks par ⟨blocks r.succ, himg r.succ⟩ =
      ⟨blocks (par r), himg (par r)⟩ := by
  unfold treeOfOrder
  have hex : ∃ r' : Fin k, blocks r'.succ = blocks r.succ ∧ blocks (par r') ∈ V :=
    ⟨r, rfl, himg (par r)⟩
  rw [dif_pos hex]
  have hreq : Classical.choose hex = r :=
    Fin.succ_injective _ (hinj (Classical.choose_spec hex).1)
  exact Subtype.ext (by simp [hreq])

theorem treeOfOrder_apply_zero {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)} (hB₀ : B₀ ∈ V)
    {k : ℕ} {blocks : Fin (k + 1) → Finset (ℤ × ℤ)} (hinj : Function.Injective blocks)
    (h0 : blocks 0 = B₀) (par : Fin k → Fin (k + 1)) :
    treeOfOrder V hB₀ blocks par ⟨B₀, hB₀⟩ = ⟨B₀, hB₀⟩ := by
  unfold treeOfOrder
  have hnot : ¬ ∃ r : Fin k, blocks r.succ = B₀ ∧ blocks (par r) ∈ V := by
    rintro ⟨r, hr, _⟩
    exact Fin.succ_ne_zero r (hinj (hr.trans h0.symm))
  rw [dif_neg hnot]

theorem treeOfOrder_isRootedTree {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)} (hB₀ : B₀ ∈ V)
    {k : ℕ} {blocks : Fin (k + 1) → Finset (ℤ × ℤ)} (hinj : Function.Injective blocks)
    (h0 : blocks 0 = B₀) (hV : Finset.image blocks Finset.univ = V)
    {par : Fin k → Fin (k + 1)} (hpar : ValidPar par) :
    IsRootedTree V hB₀ (treeOfOrder V hB₀ blocks par) := by
  have himg : ∀ j : Fin (k + 1), blocks j ∈ V := fun j => by
    rw [← hV]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  have hroot := treeOfOrder_apply_zero hB₀ hinj h0 par
  refine ⟨hroot, ?_, ?_⟩
  · intro u hu
    have hu' : u.1 ∈ Finset.image blocks Finset.univ := hV.symm ▸ u.2
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hu'
    have hj0 : j ≠ 0 := fun h => hu (hj.symm.trans (h.symm ▸ h0))
    obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.mpr hj0
    have hueq : u = ⟨blocks r.succ, himg r.succ⟩ := Subtype.ext hj.symm
    rw [hueq, treeOfOrder_apply_succ hB₀ hinj himg par r]
    intro heq
    have hpar_eq : par r = r.succ := hinj (congrArg Subtype.val heq)
    have := hpar r
    rw [hpar_eq, Fin.val_succ] at this; omega
  · have hiter : ∀ (n : ℕ) (j : Fin (k + 1)), j.1 ≤ n →
        (treeOfOrder V hB₀ blocks par)^[n] ⟨blocks j, himg j⟩ = ⟨B₀, hB₀⟩ := fun n => by
      induction n with
      | zero =>
        intro j hj
        have hj0 : j = 0 := Fin.ext (Nat.eq_zero_of_le_zero hj)
        subst hj0; exact Subtype.ext h0
      | succ n ih =>
        intro j hj
        rw [Function.iterate_succ_apply]
        by_cases hj0 : j = 0
        · subst hj0
          have hsub : (⟨blocks 0, himg 0⟩ : ↥V) = ⟨B₀, hB₀⟩ := Subtype.ext h0
          have h0_ih := ih 0 (Nat.zero_le n)
          rw [hsub] at h0_ih ⊢; rw [hroot]; exact h0_ih
        · obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.mpr hj0
          rw [treeOfOrder_apply_succ hB₀ hinj himg par r]
          exact ih (par r) (le_trans (hpar r) (Nat.le_of_succ_le_succ hj))
    intro u
    have hu' : u.1 ∈ Finset.image blocks Finset.univ := hV.symm ▸ u.2
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hu'
    have hueq : u = ⟨blocks j, himg j⟩ := Subtype.ext hj.symm
    have hcard : V.card = k + 1 := by
      rw [← hV, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    rw [hueq, hcard]
    exact hiter (k + 1) j (Nat.le_of_lt j.2)

theorem treeOfOrder_extendsPartial {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)} (hB₀ : B₀ ∈ V)
    {k : ℕ} {blocks : Fin (k + 1) → Finset (ℤ × ℤ)} (hinj : Function.Injective blocks)
    (himg : ∀ j : Fin (k + 1), blocks j ∈ V) (par : Fin k → Fin (k + 1)) :
    ExtendsPartial V blocks par (treeOfOrder V hB₀ blocks par) := fun r _ => by
  rw [treeOfOrder_apply_succ hB₀ hinj himg par r]

theorem filter_extendsPartial_full {V : Finset (Finset (ℤ × ℤ))} {B₀ : Finset (ℤ × ℤ)} (hB₀ : B₀ ∈ V)
    {k : ℕ} {blocks : Fin (k + 1) → Finset (ℤ × ℤ)} (hinj : Function.Injective blocks)
    (h0 : blocks 0 = B₀) (hV : Finset.image blocks Finset.univ = V)
    {par : Fin k → Fin (k + 1)} (hpar : ValidPar par) :
    (rootedTrees V hB₀).filter (ExtendsPartial V blocks par) =
      {treeOfOrder V hB₀ blocks par} := by
  have himg : ∀ j : Fin (k + 1), blocks j ∈ V := fun j => by
    rw [← hV]; exact Finset.mem_image_of_mem _ (Finset.mem_univ j)
  ext q
  simp only [Finset.mem_filter, rootedTrees, Finset.mem_univ, true_and, Finset.mem_singleton]
  constructor
  · rintro ⟨hq_tree, hq_ext⟩
    funext u
    have hu' : u.1 ∈ Finset.image blocks Finset.univ := hV.symm ▸ u.2
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp hu'
    by_cases hj0 : j = 0
    · subst hj0
      have hueq : u = ⟨B₀, hB₀⟩ := Subtype.ext (hj.symm.trans h0)
      rw [hueq, hq_tree.1, treeOfOrder_apply_zero hB₀ hinj h0 par]
    · obtain ⟨r, rfl⟩ := Fin.exists_succ_eq.mpr hj0
      have hueq : u = ⟨blocks r.succ, himg r.succ⟩ := Subtype.ext hj.symm
      rw [hueq, treeOfOrder_apply_succ hB₀ hinj himg par r]
      exact Subtype.ext (hq_ext r (himg r.succ))
  · rintro rfl
    exact ⟨treeOfOrder_isRootedTree hB₀ hinj h0 hV hpar,
      treeOfOrder_extendsPartial hB₀ hinj himg par⟩

end

end SymmetryPhysics.QFT2D.Phi42D
