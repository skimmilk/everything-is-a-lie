/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterObsTreeBound
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterConnected

/-!
# Rooted-Tree Re-Indexing and Normalized Pinned Cluster Activity Bound

Provides the shared rooted-tree re-indexing and single-square normalization lemmas together
with the `(M, Λ₀)`-uniform bound on normalized pinned cluster activities `pinnedAct`:

1. **Monotonicity and rooted-tree re-indexing (`degCrushConst_mono`,
   `singleton_bulkRaw_le_obsBlockRaw`, `sum_rootedTrees_equiv`):**
   compares `bulkDegBase` with `obsDegBase` and transports rooted-tree edge-weight sums across
   any root-preserving block bijection `e : ↥V₁ ≃ ↥V₂`.
2. **Shared normalization and smoothness helpers (`sqZ0_prod_ge_exp`, `obsWeight1_smooth_dep`,
   `obsWeight2_smooth_dep`).**
3. **Pinned activity bound (`abs_pinnedAct_le`):**
   bounds `|pinnedAct ... A (smearedProd fs) Γ|` by
   `obsBlockConst * ∑_{q ∈ rootedTrees(insert Δ_A Γ)} ...`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Degree-Crushing Monotonicity and Rooted-Tree Re-Indexing -/

theorem degCrushConst_mono {C₁ C₂ c : ℝ} (hC₁ : 1 ≤ C₁) (h12 : C₁ ≤ C₂) (hc : 0 < c) :
    degCrushConst C₁ c ≤ degCrushConst C₂ c := by
  unfold degCrushConst
  set D₁ : ℕ := max 18 (Nat.ceil ((6 * C₁ * (72 / c) ^ 3) ^ 2))
  set D₂ : ℕ := max 18 (Nat.ceil ((6 * C₂ * (72 / c) ^ 3) ^ 2))
  have hD_le : D₁ ≤ D₂ := by
    refine max_le_max_left 18 (Nat.ceil_mono ?_)
    have hnn : 0 ≤ 6 * C₁ * (72 / c) ^ 3 := by positivity
    exact pow_le_pow_left₀ hnn
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h12 (by norm_num)) (by positivity)) 2
  have hC₂ : 1 ≤ C₂ := hC₁.trans h12
  have hD₂1 : (1 : ℝ) ≤ (D₂ : ℝ) := by
    exact_mod_cast le_trans (by omega : 1 ≤ 18) (le_max_left 18 _)
  have hbase : C₁ * (D₁ : ℝ) ≤ C₂ * (D₂ : ℝ) :=
    mul_le_mul h12 (Nat.cast_le.mpr hD_le) (Nat.cast_nonneg _) (by linarith)
  calc (C₁ * (D₁ : ℝ)) ^ (4 * D₁)
      ≤ (C₂ * (D₂ : ℝ)) ^ (4 * D₁) := pow_le_pow_left₀ (by positivity) hbase _
    _ ≤ (C₂ * (D₂ : ℝ)) ^ (4 * D₂) := pow_le_pow_right₀ (by nlinarith) (by omega)

theorem singleton_bulkRaw_le_obsBlockRaw (s D q : ℕ) (Mf : ℝ) :
    (if s = 1 ∧ q = 0 then
      degCrushConst bulkDegBase (1 / 4) * max 1 (Real.sqrt sqNeuStabConst)
    else obsBlockRawConst s D q Mf) ≤ obsBlockRawConst s D q Mf := by
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩
    unfold obsBlockRawConst
    simp only [pow_zero, one_mul, pow_one]
    exact mul_le_mul_of_nonneg_right
      (degCrushConst_mono one_le_bulkDegBase (le_max_left _ _) (by norm_num))
      (le_trans zero_le_one (le_max_left _ _))
  · exact le_rfl

private theorem conj_iterate {α β : Type*} (e : α ≃ β) (p : α → α) (n : ℕ) (v : β) :
    (fun y => e (p (e.symm y)))^[n] v = e (p^[n] (e.symm v)) := by
  induction n generalizing v with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, e.symm_apply_apply]

/-- Transports a rooted-tree sum of edge weights across any root-preserving bijection `e : ↥V₁ ≃ ↥V₂`. -/
theorem sum_rootedTrees_equiv
    {V₁ V₂ : Finset (Finset (ℤ × ℤ))} {B₁ B₂ : Finset (ℤ × ℤ)}
    (hB₁ : B₁ ∈ V₁) (hB₂ : B₂ ∈ V₂)
    (e : ↥V₁ ≃ ↥V₂) (he_root : e ⟨B₁, hB₁⟩ = ⟨B₂, hB₂⟩)
    (a₁ : ↥V₁ → ℤ × ℤ) (a₂ : ↥V₂ → ℤ × ℤ) (ha : ∀ u : ↥V₁, a₂ (e u) = a₁ u)
    (W : ℤ × ℤ → ℤ × ℤ → ℝ) :
    (∑ p ∈ rootedTrees V₁ hB₁, ∏ x : ↥(V₁.erase B₁),
      W (a₁ (p ⟨x.1, Finset.mem_of_mem_erase x.2⟩)) (a₁ ⟨x.1, Finset.mem_of_mem_erase x.2⟩)) =
    ∑ q ∈ rootedTrees V₂ hB₂, ∏ y : ↥(V₂.erase B₂),
      W (a₂ (q ⟨y.1, Finset.mem_of_mem_erase y.2⟩)) (a₂ ⟨y.1, Finset.mem_of_mem_erase y.2⟩) := by
  have hcard : V₁.card = V₂.card := by
    simpa [Fintype.card_coe] using Fintype.card_congr e
  have he_symm_root : e.symm ⟨B₂, hB₂⟩ = ⟨B₁, hB₁⟩ := by
    rw [← he_root, e.symm_apply_apply]
  have hne_iff : ∀ u : ↥V₁, (e u).1 ≠ B₂ ↔ u.1 ≠ B₁ := fun u => by
    constructor
    · intro h heq; apply h; have hu : u = ⟨B₁, hB₁⟩ := Subtype.ext heq; rw [hu, he_root]
    · intro h heq; apply h
      have hu : e u = ⟨B₂, hB₂⟩ := Subtype.ext heq
      have := e.injective (hu.trans he_root.symm); exact congrArg Subtype.val this
  let eEr : ↥(V₁.erase B₁) ≃ ↥(V₂.erase B₂) :=
    { toFun := fun x =>
        ⟨(e ⟨x.1, Finset.mem_of_mem_erase x.2⟩).1,
          Finset.mem_erase.mpr ⟨(hne_iff _).mpr (Finset.mem_erase.mp x.2).1, (e _).2⟩⟩
      invFun := fun y =>
        ⟨(e.symm ⟨y.1, Finset.mem_of_mem_erase y.2⟩).1,
          Finset.mem_erase.mpr ⟨by
            intro h; apply (Finset.mem_erase.mp y.2).1
            have : e.symm ⟨y.1, Finset.mem_of_mem_erase y.2⟩ = ⟨B₁, hB₁⟩ := Subtype.ext h
            have := congrArg e this; rw [e.apply_symm_apply, he_root] at this
            exact congrArg Subtype.val this, (e.symm _).2⟩⟩
      left_inv := fun x => Subtype.ext (by
        have := congrArg Subtype.val (e.symm_apply_apply ⟨x.1, Finset.mem_of_mem_erase x.2⟩)
        exact this)
      right_inv := fun y => Subtype.ext (by
        have := congrArg Subtype.val (e.apply_symm_apply ⟨y.1, Finset.mem_of_mem_erase y.2⟩)
        exact this) }
  refine Finset.sum_bij (fun p _ => fun y => e (p (e.symm y))) ?_ ?_ ?_ ?_
  · intro p hp
    rcases (Finset.mem_filter.mp hp).2 with ⟨hr, hfix, hiter⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
    · dsimp only; rw [he_symm_root, hr, he_root]
    · intro v hv heq
      have hne1 : (e.symm v).1 ≠ B₁ := by
        intro h; apply hv
        have := congrArg e (Subtype.ext h : e.symm v = ⟨B₁, hB₁⟩)
        rw [e.apply_symm_apply, he_root] at this; exact congrArg Subtype.val this
      exact hfix (e.symm v) hne1 (e.injective (heq.trans (e.apply_symm_apply v).symm))
    · intro v; rw [conj_iterate, ← hcard, hiter, he_root]
  · intro p₁ _ p₂ _ h
    funext u
    have := congrFun h (e u)
    simpa using e.injective this
  · intro q hq
    refine ⟨fun u => e.symm (q (e u)), ?_, ?_⟩
    · rcases (Finset.mem_filter.mp hq).2 with ⟨hr, hfix, hiter⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
      · dsimp only; rw [he_root, hr, he_symm_root]
      · intro u hu heq
        exact hfix (e u) ((hne_iff u).mpr hu) (e.symm.injective (heq.trans (e.symm_apply_apply u).symm))
      · intro u
        have hc := conj_iterate e.symm q V₁.card u
        simp only [Equiv.symm_symm] at hc
        rw [hc, hcard, hiter, he_symm_root]
    · funext v; simp
  · intro p _
    refine Fintype.prod_equiv eEr _ _ fun x => ?_
    have h1 : (⟨(eEr x).1, Finset.mem_of_mem_erase (eEr x).2⟩ : ↥V₂) =
        e ⟨x.1, Finset.mem_of_mem_erase x.2⟩ := rfl
    dsimp only; rw [h1, e.symm_apply_apply, ha, ha]

/-! ### 2. Shared Single-Square Normalization and Smoothness Helpers -/

theorem sqZ0_prod_ge_exp {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm1 : 1 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {U : Finset (ℤ × ℤ)} (hU : U ⊆ Λ₀) :
    Real.exp (-3 * wickShiftL2Const) ^ U.card ≤
      ∏ Δ ∈ U, sqZ0 hM (lt_of_lt_of_le zero_lt_one hm1) Λ₀ lam Δ := by
  have hm : 0 < m := lt_of_lt_of_le zero_lt_one hm1
  calc Real.exp (-3 * wickShiftL2Const) ^ U.card
      = ∏ _Δ ∈ U, Real.exp (-3 * wickShiftL2Const) := (Finset.prod_const _).symm
    _ ≤ ∏ Δ ∈ U, sqZ0 hM hm Λ₀ lam Δ :=
        Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun Δ hΔ => by
          refine (Real.exp_le_exp.mpr ?_).trans (sqZ0_ge_exp hM hm1 hmδ Λ₀ hlam0 (hU hΔ))
          have h1 : lam * wickShiftL2Const / Real.sqrt m ≤ wickShiftL2Const :=
            (div_le_self (mul_nonneg hlam0 wickShiftL2Const_pos.le) (Real.one_le_sqrt.mpr hm1)).trans
              (by nlinarith [wickShiftL2Const_pos])
          linarith [show -3 * lam * wickShiftL2Const / Real.sqrt m =
            -3 * (lam * wickShiftL2Const / Real.sqrt m) by ring]

theorem obsWeight1_smooth_dep {M : ℕ} {m : ℝ} {Λ₀ A : Finset (ℤ × ℤ)} {lam : ℝ}
    (hlam0 : 0 ≤ lam) {p : ℕ} {fs : Fin p → ↥(unionUnitSquares M Λ₀) → ℝ}
    (hfs_supp : ∀ r x, sqOf M x.1 ∉ A → fs r x = 0) (X : Finset (ℤ × ℤ)) :
    IsSmoothPoly (obsWeight1 M m Λ₀ lam A (smearedProd M Λ₀ fs) X) ∧
      DependsOnlyOn M Λ₀ X (obsWeight1 M m Λ₀ lam A (smearedProd M Λ₀ fs) X) := by
  unfold obsWeight1
  split_ifs with h
  · subst h
    exact ⟨(isSmoothPoly_smearedProd M Λ₀ fs).mul (isSmoothPoly_blockBulkW M m Λ₀ hlam0 X),
      (dependsOnlyOn_smearedProd hfs_supp).mul (dependsOnlyOn_blockBulkW M m Λ₀ lam X)⟩
  · exact ⟨isSmoothPoly_blockBulkW M m Λ₀ hlam0 X, dependsOnlyOn_blockBulkW M m Λ₀ lam X⟩

theorem obsWeight2_smooth_dep {M : ℕ} {m : ℝ} {Λ₀ A B : Finset (ℤ × ℤ)} {lam : ℝ}
    (hlam0 : 0 ≤ lam) {p q : ℕ}
    {fs : Fin p → ↥(unionUnitSquares M Λ₀) → ℝ} (hfs_supp : ∀ r x, sqOf M x.1 ∉ A → fs r x = 0)
    {gs : Fin q → ↥(unionUnitSquares M Λ₀) → ℝ} (hgs_supp : ∀ r x, sqOf M x.1 ∉ B → gs r x = 0)
    (X : Finset (ℤ × ℤ)) :
    IsSmoothPoly (obsWeight2 M m Λ₀ lam A B (smearedProd M Λ₀ fs) (smearedProd M Λ₀ gs) X) ∧
      DependsOnlyOn M Λ₀ X (obsWeight2 M m Λ₀ lam A B (smearedProd M Λ₀ fs) (smearedProd M Λ₀ gs) X) := by
  unfold obsWeight2
  split_ifs with hA hB
  · subst hA
    exact ⟨(isSmoothPoly_smearedProd M Λ₀ fs).mul (isSmoothPoly_blockBulkW M m Λ₀ hlam0 X),
      (dependsOnlyOn_smearedProd hfs_supp).mul (dependsOnlyOn_blockBulkW M m Λ₀ lam X)⟩
  · subst hB
    exact ⟨(isSmoothPoly_smearedProd M Λ₀ gs).mul (isSmoothPoly_blockBulkW M m Λ₀ hlam0 X),
      (dependsOnlyOn_smearedProd hgs_supp).mul (dependsOnlyOn_blockBulkW M m Λ₀ lam X)⟩
  · exact ⟨isSmoothPoly_blockBulkW M m Λ₀ hlam0 X, dependsOnlyOn_blockBulkW M m Λ₀ lam X⟩

/-! ### 3. Normalized Pinned Activity Bound (`abs_pinnedAct_le`) -/

/-- **Uniform Rooted-Tree Bound on Pinned Cluster Activities (`abs_pinnedAct_le`):**
for `1 ≤ M`, `32 ≤ m`, `m * M⁻¹ ≤ 1`, `0 ≤ lam ≤ 1`, `A ⊆ Λ₀`, `Δ_A ∈ A`, `Γ ⊆ Λ₀ \ A`,
and a smeared product `smearedProd fs` supported on `A` with `|fs r x| ≤ Mf` (`1 ≤ Mf`),
bounds `|pinnedAct A (smearedProd fs) Γ|` by an `(M, Λ₀)`-uniform rooted-tree sum over
`toSingletons (insert Δ_A Γ)`. -/
theorem abs_pinnedAct_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm32 : 32 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {A Γ : Finset (ℤ × ℤ)} (hA_sub : A ⊆ Λ₀) {Δ_A : ℤ × ℤ} (hΔ_A : Δ_A ∈ A)
    (hΓ_sub : Γ ⊆ Λ₀ \ A) {p : ℕ} (fs : Fin p → ↥(unionUnitSquares M Λ₀) → ℝ)
    (hfs_supp : ∀ r x, sqOf M x.1 ∉ A → fs r x = 0)
    {Mf : ℝ} (hMf1 : 1 ≤ Mf) (hfs_bd : ∀ r x, |fs r x| ≤ Mf) :
    let hm : 0 < m := by linarith
    let V₂ := toSingletons (insert Δ_A Γ)
    |pinnedAct hM hm Λ₀ lam A (smearedProd M Λ₀ fs) Γ| ≤
      obsBlockConst A.card (polyDiam A) p Mf *
      ∑ q ∈ rootedTrees V₂ (Finset.mem_image_of_mem _ (Finset.mem_insert_self Δ_A Γ)),
        (bulkActConst / Real.sqrt m) ^ Γ.card *
        ∏ e : ↥(V₂.erase {Δ_A}),
          Real.exp (-2 * (gridDist (singSq (q ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)) := by
  classical
  intro hm V₂
  have hm1 : 1 ≤ m := by linarith
  have hdisj_AΓ : Disjoint A Γ :=
    Finset.disjoint_left.mpr fun Δ hΔ hΓ => (Finset.mem_sdiff.mp (hΓ_sub hΓ)).2 hΔ
  have hΔ_A_not : Δ_A ∉ Γ := Finset.disjoint_left.mp hdisj_AΓ hΔ_A
  have hA_not : A ∉ toSingletons Γ := fun h => by
    obtain ⟨Δ, hΔ, heq⟩ := mem_toSingletons.mp h
    exact Finset.disjoint_left.mp hdisj_AΓ (by rw [heq]; exact Finset.mem_singleton_self Δ) hΔ
  let V₁ := insert A (toSingletons Γ)
  have hB₁ : A ∈ V₁ := Finset.mem_insert_self A _
  have hB₂ : ({Δ_A} : Finset (ℤ × ℤ)) ∈ V₂ := Finset.mem_image_of_mem _ (Finset.mem_insert_self Δ_A Γ)
  have hdisj₁ : DisjointBlockFamily V₁ := by
    intro X hX Y hY hXY
    rcases Finset.mem_insert.mp hX with rfl | hX' <;>
    rcases Finset.mem_insert.mp hY with rfl | hY'
    · exact absurd rfl hXY
    · obtain ⟨Δ, hΔ, rfl⟩ := mem_toSingletons.mp hY'
      exact Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp hdisj_AΓ hΔ)
    · obtain ⟨Δ, hΔ, rfl⟩ := mem_toSingletons.mp hX'
      exact Finset.disjoint_singleton_left.mpr (Finset.disjoint_right.mp hdisj_AΓ hΔ)
    · exact disjointBlockFamily_toSingletons Γ X hX' Y hY' hXY
  have hV₁_sub : ∀ X ∈ V₁, X ⊆ Λ₀ := fun X hX => by
    rcases Finset.mem_insert.mp hX with rfl | hX'
    · exact hA_sub
    · obtain ⟨Δ, hΔ, rfl⟩ := mem_toSingletons.mp hX'
      exact Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mp (hΓ_sub hΔ)).1
  have hV₁_ne : ∀ X ∈ V₁, X.Nonempty := fun X hX => by
    rcases Finset.mem_insert.mp hX with rfl | hX'
    · exact ⟨Δ_A, hΔ_A⟩
    · obtain ⟨Δ, _, rfl⟩ := mem_toSingletons.mp hX'; exact Finset.singleton_nonempty Δ
  let anchor : ↥V₁ → ℤ × ℤ := fun u =>
    if h : u.1 = A then Δ_A else singSq ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left h⟩
  have hanchor : ∀ u : ↥V₁, anchor u ∈ u.1 := fun u => by
    dsimp only [anchor]; split_ifs with h
    · rw [h]; exact hΔ_A
    · let u' : ↥(toSingletons Γ) := ⟨u.1, (Finset.mem_insert.mp u.2).resolve_left h⟩
      change singSq u' ∈ u'.1
      rw [singSq_eq_block u']; exact Finset.mem_singleton_self _
  let nObs : ↥V₁ → ℕ := fun u => if u.1 = A then p else 0
  let fsB : ∀ u : ↥V₁, Fin (nObs u) → ↥(unionUnitSquares M Λ₀) → ℝ := fun u =>
    if h : u.1 = A then fun r => fs (Fin.cast (by simp [nObs, h]) r)
    else fun r => Fin.elim0 (Fin.cast (by simp [nObs, h]) r)
  let MfB : ↥V₁ → ℝ := fun u => if u.1 = A then Mf else 1
  have hfsB_supp : ∀ u r x, sqOf M x.1 ∉ u.1 → fsB u r x = 0 := fun u r x hx => by
    dsimp only [fsB]; split_ifs with h
    · exact hfs_supp _ x (h ▸ hx)
    · exact Fin.elim0 (Fin.cast (by simp [nObs, h]) r)
  have hMfB1 : ∀ u, 1 ≤ MfB u := fun u => by dsimp only [MfB]; split_ifs; exact hMf1; exact le_rfl
  have hfsB_bd : ∀ u r x, |fsB u r x| ≤ MfB u := fun u r x => by
    dsimp only [fsB, MfB]; split_ifs with h
    · exact hfs_bd _ x
    · exact Fin.elim0 (Fin.cast (by simp [nObs, h]) r)
  have hw_eq : ∀ u : ↥V₁, obsWeight1 M m Λ₀ lam A (smearedProd M Λ₀ fs) u.1 =
      obsBlockW M m Λ₀ lam u.1 (fsB u) := fun u => by
    funext φ; unfold obsWeight1 obsBlockW smearedProd
    dsimp only [fsB]
    by_cases h : u.1 = A
    · rw [if_pos h, dif_pos h]
      refine congrArg₂ (· * ·) ?_ (by rw [h])
      symm; exact Fintype.prod_equiv (finCongr (by simp [nObs, h])) _ _ fun _ => rfl
    · rw [if_neg h, dif_neg h]
      have hn0 : nObs u = 0 := by simp [nObs, h]
      have hprod1 : (∏ r : Fin (nObs u), smearedField M Λ₀ (Fin.elim0 (Fin.cast hn0 r)) φ) = 1 :=
        Finset.prod_eq_one fun r _ => Fin.elim0 (Fin.cast hn0 r)
      rw [hprod1, one_mul]
  let rawBulk : ℝ := degCrushConst bulkDegBase (1 / 4) * max 1 (Real.sqrt sqNeuStabConst)
  have hbbf := abs_bbfAct_le_treeSum hM hm Λ₀ (obsWeight1 M m Λ₀ lam A (smearedProd M Λ₀ fs))
    hA_not hdisj₁ (fun X _ => obsWeight1_smooth_dep hlam0 hfs_supp X)
    (fun tr => obsBlockRawConst A.card (polyDiam A) p Mf * rawBulk ^ Γ.card *
      (freeGreenSqL4Const / Real.sqrt m) ^ Γ.card *
      ∏ e : ↥(V₁.erase A), Real.exp (-2 * (gridDist (anchor (tr ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
        (anchor ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)))
    (fun tr htr C hC hC_le hC_diag hC_entry => by
      have htr' : IsRootedTree V₁ hB₁ tr := (Finset.mem_filter.mp htr).2
      have htree := abs_treeExpect_obs_le hM hm32 hmδ Λ₀ hlam0 hlam1 hdisj₁ hV₁_sub hV₁_ne
        htr' anchor hanchor nObs fsB hfsB_supp MfB hMfB1 hfsB_bd
        (obsWeight1 M m Λ₀ lam A (smearedProd M Λ₀ fs)) hw_eq C hC hC_le hC_diag hC_entry
      refine htree.trans ?_
      have hcardE : Fintype.card ↥(V₁.erase A) = Γ.card := by
        rw [Fintype.card_coe, Finset.erase_insert hA_not, toSingletons,
          Finset.card_image_of_injective Γ Finset.singleton_injective]
      rw [Finset.prod_mul_distrib (s := Finset.univ (α := ↥(V₁.erase A))), Finset.prod_const,
        Finset.card_univ, hcardE, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (div_nonneg freeGreenSqL4Const_pos.le (Real.sqrt_nonneg _)) _)
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨A, hB₁⟩ : ↥V₁))]
      have hrest : (∏ u ∈ Finset.univ.erase (⟨A, hB₁⟩ : ↥V₁),
          if u.1.card = 1 ∧ nObs u = 0 then rawBulk
          else obsBlockRawConst u.1.card (polyDiam u.1) (nObs u) (MfB u)) = rawBulk ^ Γ.card := by
        have heq_f : ∀ u ∈ Finset.univ.erase (⟨A, hB₁⟩ : ↥V₁),
            (if u.1.card = 1 ∧ nObs u = 0 then rawBulk
             else obsBlockRawConst u.1.card (polyDiam u.1) (nObs u) (MfB u)) = rawBulk := fun u hu => by
          have hne : u.1 ≠ A := fun h => (Finset.mem_erase.mp hu).1 (Subtype.ext h)
          obtain ⟨Δ, _, hΔ⟩ := mem_toSingletons.mp ((Finset.mem_insert.mp u.2).resolve_left hne)
          rw [if_pos ⟨by rw [hΔ, Finset.card_singleton], by simp [nObs, hne]⟩]
        rw [Finset.prod_congr rfl heq_f, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, Fintype.card_coe, Finset.card_insert_of_notMem hA_not,
          toSingletons, Finset.card_image_of_injective Γ Finset.singleton_injective, Nat.add_sub_cancel]
      rw [hrest]
      refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (mul_nonneg
        (le_trans zero_le_one (one_le_degCrushConst one_le_bulkDegBase))
        (le_trans zero_le_one (le_max_left _ _))) _)
      have hroot_le := singleton_bulkRaw_le_obsBlockRaw A.card (polyDiam A) p Mf
      simpa [nObs, MfB] using hroot_le)
  have hAUΓ_sub : A ∪ Γ ⊆ Λ₀ := Finset.union_subset hA_sub (hΓ_sub.trans Finset.sdiff_subset)
  have hprod_lb := sqZ0_prod_ge_exp hM hm1 hmδ Λ₀ hlam0 hlam1 hAUΓ_sub
  have hprod_pos : 0 < ∏ Δ ∈ A ∪ Γ, sqZ0 hM hm Λ₀ lam Δ :=
    lt_of_lt_of_le (pow_pos (Real.exp_pos _) _) hprod_lb
  unfold pinnedAct
  rw [abs_div, abs_of_pos hprod_pos]
  have hdiv := div_le_div₀ (Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg
      (mul_nonneg (obsBlockRawConst_nonneg _ _ _ _) (pow_nonneg (mul_nonneg
        (le_trans zero_le_one (one_le_degCrushConst one_le_bulkDegBase))
        (le_trans zero_le_one (le_max_left _ _))) _))
      (pow_nonneg (div_nonneg freeGreenSqL4Const_pos.le (Real.sqrt_nonneg _)) _))
      (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le))
    hbbf (pow_pos (Real.exp_pos _) _) hprod_lb
  refine hdiv.trans ?_
  have hcard_u : (A ∪ Γ).card = A.card + Γ.card := Finset.card_union_of_disjoint hdisj_AΓ
  have hexp_inv : (Real.exp (-3 * wickShiftL2Const) ^ (A ∪ Γ).card)⁻¹ =
      Real.exp (3 * wickShiftL2Const) ^ A.card * Real.exp (3 * wickShiftL2Const) ^ Γ.card := by
    rw [hcard_u, pow_add, mul_inv, ← inv_pow, ← inv_pow, ← Real.exp_neg,
      show -(-3 * wickShiftL2Const) = 3 * wickShiftL2Const by ring]
  rw [div_eq_mul_inv, hexp_inv, Finset.sum_mul]
  have hsum_le : (∑ tr ∈ rootedTrees V₁ hB₁,
      obsBlockRawConst A.card (polyDiam A) p Mf * rawBulk ^ Γ.card *
        (freeGreenSqL4Const / Real.sqrt m) ^ Γ.card *
        (∏ e : ↥(V₁.erase A), Real.exp (-2 * (gridDist (anchor (tr ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
          (anchor ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))) *
        (Real.exp (3 * wickShiftL2Const) ^ A.card * Real.exp (3 * wickShiftL2Const) ^ Γ.card)) ≤
      obsBlockConst A.card (polyDiam A) p Mf * ((bulkActConst / Real.sqrt m) ^ Γ.card *
      ∑ tr ∈ rootedTrees V₁ hB₁,
        ∏ e : ↥(V₁.erase A), Real.exp (-2 * (gridDist (anchor (tr ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
          (anchor ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))) := by
    rw [← mul_assoc, Finset.mul_sum]
    refine Finset.sum_le_sum fun tr _ => ?_
    have hre : obsBlockRawConst A.card (polyDiam A) p Mf * rawBulk ^ Γ.card *
        (freeGreenSqL4Const / Real.sqrt m) ^ Γ.card *
        (∏ e : ↥(V₁.erase A), Real.exp (-2 * (gridDist (anchor (tr ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
          (anchor ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))) *
        (Real.exp (3 * wickShiftL2Const) ^ A.card * Real.exp (3 * wickShiftL2Const) ^ Γ.card) =
        obsBlockConst A.card (polyDiam A) p Mf *
        (bulkVertConst ^ Γ.card * (freeGreenSqL4Const / Real.sqrt m) ^ Γ.card) *
        ∏ e : ↥(V₁.erase A), Real.exp (-2 * (gridDist (anchor (tr ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
          (anchor ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)) := by
      unfold obsBlockConst bulkVertConst; dsimp only [rawBulk]; rw [mul_pow]; ring
    rw [hre]
    refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (obsBlockConst_nonneg _ _ _ _))
      (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
    have hbv : bulkVertConst ^ Γ.card ≤ (bulkVertConst ^ 2) ^ Γ.card := by
      rw [← pow_mul]; exact pow_le_pow_right₀ one_le_bulkVertConst (by omega)
    calc bulkVertConst ^ Γ.card * (freeGreenSqL4Const / Real.sqrt m) ^ Γ.card
        ≤ (bulkVertConst ^ 2) ^ Γ.card * (freeGreenSqL4Const / Real.sqrt m) ^ Γ.card :=
          mul_le_mul_of_nonneg_right hbv (pow_nonneg (div_nonneg freeGreenSqL4Const_pos.le (Real.sqrt_nonneg _)) _)
      _ = (bulkActConst / Real.sqrt m) ^ Γ.card := by
          unfold bulkActConst; rw [← mul_pow]; congr 1; ring
  refine hsum_le.trans_eq ?_
  rw [← Finset.mul_sum (rootedTrees V₂ hB₂)]
  congr 2
  let eV : ↥V₁ ≃ ↥V₂ :=
    { toFun := fun u => ⟨{anchor u}, by
        dsimp only [anchor, V₂, toSingletons]
        split_ifs with h
        · exact Finset.mem_image_of_mem _ (Finset.mem_insert_self _ _)
        · have hmem := (Finset.mem_insert.mp u.2).resolve_left h
          exact Finset.mem_image_of_mem _ (Finset.mem_insert_of_mem (singSq_mem ⟨u.1, hmem⟩))⟩
      invFun := fun v =>
        if h : v.1 = {Δ_A} then ⟨A, hB₁⟩
        else ⟨v.1, Finset.mem_insert_of_mem (by
          obtain ⟨Δ, hΔ, hv⟩ := mem_toSingletons.mp v.2
          have hne : Δ ≠ Δ_A := fun heq => h (hv.trans (by rw [heq]))
          exact Finset.mem_image.mpr ⟨Δ, (Finset.mem_insert.mp hΔ).resolve_left hne, hv.symm⟩)⟩
      left_inv := fun u => by
        dsimp only [anchor]
        by_cases h1 : u.1 = A
        · simp only [h1, ↓reduceDIte]; exact Subtype.ext h1.symm
        · simp only [h1, ↓reduceDIte]
          have hmem := (Finset.mem_insert.mp u.2).resolve_left h1
          have hne : ({singSq ⟨u.1, hmem⟩} : Finset (ℤ × ℤ)) ≠ {Δ_A} := fun h2 =>
            hΔ_A_not ((Finset.singleton_injective h2) ▸ singSq_mem ⟨u.1, hmem⟩)
          simp only [hne, ↓reduceDIte]
          exact Subtype.ext (singSq_eq_block ⟨u.1, hmem⟩).symm
      right_inv := fun v => by
        dsimp only
        by_cases h : v.1 = {Δ_A}
        · rw [dif_pos h]; exact Subtype.ext (by simp [anchor, h])
        · rw [dif_neg h]
          obtain ⟨Δ, hΔ, hv⟩ := mem_toSingletons.mp v.2
          have hneΔ : Δ ≠ Δ_A := fun h' => h (hv.trans (by rw [h']))
          have hne : v.1 ≠ A := fun heq =>
            hA_not (heq ▸ Finset.mem_image.mpr ⟨Δ, (Finset.mem_insert.mp hΔ).resolve_left hneΔ, hv.symm⟩)
          exact Subtype.ext (by
            dsimp only [anchor]; rw [dif_neg hne]
            exact (singSq_eq_block ⟨v.1, _⟩).symm) }
  have he_root : eV ⟨A, hB₁⟩ = ⟨{Δ_A}, hB₂⟩ := Subtype.ext (by simp [eV, anchor])
  have ha_eq : ∀ u : ↥V₁, singSq (eV u) = anchor u := fun u =>
    Finset.singleton_injective (singSq_eq_block (eV u)).symm
  exact sum_rootedTrees_equiv hB₁ hB₂ eV he_root anchor singSq ha_eq
    (fun Δ₁ Δ₂ => Real.exp (-2 * (gridDist Δ₁ Δ₂ : ℝ)))

end

end SymmetryPhysics.QFT2D.Phi42D
