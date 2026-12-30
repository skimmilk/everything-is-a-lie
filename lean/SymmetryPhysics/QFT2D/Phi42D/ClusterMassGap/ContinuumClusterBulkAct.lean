/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterBulkTerm

/-!
# Uniform-in-`(M, Λ₀)` Bulk Polymer Activity Bound

Combines `abs_treeExpect_bulk_term_le`, `iterCoordDeriv_bulkW_eq_faaSum`, `wick4Deriv_shift_split`,
`deg_pow_mul_exp_sum_gridDist_le`, `sqZ0_ge_exp`, and `abs_bbfAct_le_treeSum` to prove:

1. **`abs_bbfAct_le_treeSum_eq`:** convenience wrapper around `abs_bbfAct_le_treeSum` for any
   `V` equal to `insert B₀ Γ'`.
2. **`abs_treeExpect_bulk_le`:** single-tree expectation bound for `V = toSingletons γ`.
3. **`abs_bulkPolyAct_le`:** `(M, Λ₀)`-uniform rooted-tree activity bound on `|bulkPolyAct γ|`
   for all `1 ≤ M`, `8 ≤ m`, `m * (M : ℝ)⁻¹ ≤ 1`, `0 ≤ lam ≤ 1`, and `γ ⊆ Λ₀` (`2 ≤ γ.card`).
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-- Convenience wrapper around `abs_bbfAct_le_treeSum` for an explicit `V` equal to `insert B₀ Γ'`. -/
theorem abs_bbfAct_le_treeSum_eq {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m) (Λ₀ : Finset (ℤ × ℤ))
    (w : Finset (ℤ × ℤ) → (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ)
    {B₀ : Finset (ℤ × ℤ)} {Γ' V : Finset (Finset (ℤ × ℤ))} (hB₀_not : B₀ ∉ Γ')
    (hV : insert B₀ Γ' = V) (hB₀V : B₀ ∈ V)
    (hdisj : DisjointBlockFamily V)
    (hw : ∀ B ∈ V, IsSmoothPoly (w B) ∧ DependsOnlyOn M Λ₀ B (w B))
    (M_tree : (↥V → ↥V) → ℝ)
    (hM_tree : ∀ p ∈ rootedTrees V hB₀V,
      ∀ (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ) (hC : C.PosSemidef),
        (blockNeuCov hM m Λ₀ - C).PosSemidef →
        (∀ x : ↥(unionUnitSquares M Λ₀),
          C x x = latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 x.1) →
        (∀ x y : ↥(unionUnitSquares M Λ₀),
          |C x y| ≤ freeLatticeGreen (M : ℝ)⁻¹ m (x.1 - y.1)) →
        |treeExpect (m := m) (B₀ := B₀) Λ₀ w V p C hC| ≤ M_tree p) :
    |bbfAct hM hm Λ₀ w (fun _ : Fin 1 => B₀) (fun i : Fin 0 => Fin.elim0 i) (w B₀) Γ'| ≤
      ∑ p ∈ rootedTrees V hB₀V, M_tree p := by
  subst hV
  exact abs_bbfAct_le_treeSum hM hm Λ₀ w hB₀_not hdisj hw M_tree hM_tree

private theorem nat_factorial_le_pow (d : ℕ) : (Nat.factorial d : ℝ) ≤ (d : ℝ) ^ d := by
  exact_mod_cast Nat.factorial_le_pow d

/-- **Single-Tree Bulk Expectation Bound (`abs_treeExpect_bulk_le`):**
for any rooted spanning tree `p` on `toSingletons γ`, bounds `|treeExpect|` uniformly over all
PSD covariances `0 ≤ C ≤ blockNeuCov` with Dirichlet diagonal and free-Green off-diagonal. -/
theorem abs_treeExpect_bulk_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm8 : 8 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {γ : Finset (ℤ × ℤ)} (hγ_sub : γ ⊆ Λ₀) {Δ₀ : ℤ × ℤ} (hΔ₀ : Δ₀ ∈ γ)
    {p : ↥(toSingletons γ) → ↥(toSingletons γ)}
    (hp : IsRootedTree (toSingletons γ) (Finset.mem_image_of_mem _ hΔ₀) p)
    (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ) (hC : C.PosSemidef)
    (hC_le : (blockNeuCov hM m Λ₀ - C).PosSemidef)
    (hC_diag : ∀ x : ↥(unionUnitSquares M Λ₀),
      C x x = latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 x.1)
    (hC_entry : ∀ x y : ↥(unionUnitSquares M Λ₀),
      |C x y| ≤ freeLatticeGreen (M : ℝ)⁻¹ m (x.1 - y.1)) :
    let V := toSingletons γ
    let B₀ : Finset (ℤ × ℤ) := {Δ₀}
    |treeExpect (m := m) (B₀ := B₀) Λ₀ (blockBulkW M m Λ₀ lam) V p C hC| ≤
      (degCrushConst bulkDegBase (1 / 4) * max 1 (Real.sqrt sqNeuStabConst)) ^ γ.card *
      ∏ e : ↥(V.erase B₀), (freeGreenSqL4Const / Real.sqrt m) *
        Real.exp (-(m / 16) * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
          (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)) := by
  intro V B₀
  let Ω₀ := unionUnitSquares M Λ₀
  let d : ↥V → ℕ := fun u => (treeIncSlots V B₀ p u).length
  let partIdx := ∀ u : ↥V, Fin (faaPartList (d u)).length
  let P_of : partIdx → ∀ u : ↥V, FaaPart (d u) := fun idx u => (faaPartList (d u)).get (idx u)
  have hexpand : treeExpect (m := m) (B₀ := B₀) Λ₀ (blockBulkW M m Λ₀ lam) V p C hC =
      ∑ idx : partIdx, ∑ b : (∀ u : ↥V, Fin (P_of idx u).nVert → Bool),
        bulkTermSum M m Λ₀ lam γ Δ₀ p C hC (P_of idx) b := by
    unfold treeExpect bulkTermSum
    symm
    rw [Finset.sum_congr rfl fun idx _ => Finset.sum_comm, Finset.sum_comm]
    refine Finset.sum_congr rfl fun edgeSites _ => ?_
    by_cases hvalid : ∀ e : ↥((toSingletons γ).erase {Δ₀}),
        sqOf M (edgeSites e).1.1 ∈ (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩).1 ∧
        sqOf M (edgeSites e).2.1 ∈ e.1
    · rw [if_pos hvalid]
      rw [Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun b _ => if_pos hvalid]
      simp_rw [← Finset.mul_sum]
      congr 1
      have hint_term : ∀ (idx : partIdx) (b : ∀ u : ↥V, Fin (P_of idx u).nVert → Bool),
          Integrable (fun φ => blockBulkW M m Λ₀ lam γ φ *
            (∏ u : ↥V, ∏ v : Fin (P_of idx u).nVert,
              ∑ x : ↥Ω₀,
                if sqOf M x.1 = singSq u ∧
                    ∀ a : Fin (d u), (P_of idx u).assign a = v →
                      (let s := (treeIncSlots V B₀ p u).get a
                        if s.2 then (edgeSites s.1).1 else (edgeSites s.1).2) = x then
                  ((-lam) * shiftCoeff ((P_of idx u).deg v) (b u v)) *
                  (((M : ℝ)⁻¹) ^ 2 * (latticeWickShift (M : ℝ)⁻¹ m Ω₀ x.1) ^
                    (shiftHPow ((P_of idx u).deg v) (b u v))) *
                  wickPoly (shiftWickDeg ((P_of idx u).deg v) (b u v)) (C x x) (φ x)
                else 0)) (gaussianMeasureOfCov C hC) := fun idx b => by
        have hsp : IsSmoothPoly (fun φ => blockBulkW M m Λ₀ lam γ φ *
            (∏ u : ↥V, ∏ v : Fin (P_of idx u).nVert,
              ∑ x : ↥Ω₀,
                if sqOf M x.1 = singSq u ∧
                    ∀ a : Fin (d u), (P_of idx u).assign a = v →
                      (let s := (treeIncSlots V B₀ p u).get a
                        if s.2 then (edgeSites s.1).1 else (edgeSites s.1).2) = x then
                  ((-lam) * shiftCoeff ((P_of idx u).deg v) (b u v)) *
                  (((M : ℝ)⁻¹) ^ 2 * (latticeWickShift (M : ℝ)⁻¹ m Ω₀ x.1) ^
                    (shiftHPow ((P_of idx u).deg v) (b u v))) *
                  wickPoly (shiftWickDeg ((P_of idx u).deg v) (b u v)) (C x x) (φ x)
                else 0)) :=
          (isSmoothPoly_blockBulkW M m Λ₀ hlam0 γ).mul
            (IsSmoothPoly.finsetProd Finset.univ fun u _ =>
              IsSmoothPoly.finsetProd Finset.univ fun v _ =>
                IsSmoothPoly.finsetSum Finset.univ fun x _ => by
                  split_ifs
                  · exact (isSmoothPoly_wickPoly_eval _ _ x).const_mul _
                  · exact isSmoothPoly_const 0)
        exact HasPolyBound.integrable (hsp.contDiff 0).continuous hsp.hasPolyBound C hC
      rw [Finset.sum_congr rfl fun idx _ => (integral_finsetSum Finset.univ fun b _ => hint_term idx b).symm,
        ← integral_finsetSum Finset.univ fun idx _ =>
          integrable_finsetSum Finset.univ fun b _ => hint_term idx b]
      refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
      have hsite : ∀ u : ↥V,
          iterCoordDeriv (treeIncSites V (B₀ := B₀) p edgeSites u) (blockBulkW M m Λ₀ lam u.1) φ =
          bulkW M m Λ₀ lam (singSq u) φ *
            ∑ k : Fin (faaPartList (d u)).length,
              ∑ bu : Fin ((faaPartList (d u)).get k).nVert → Bool,
                ∏ v : Fin ((faaPartList (d u)).get k).nVert,
                  ∑ x : ↥Ω₀,
                    if sqOf M x.1 = singSq u ∧
                        ∀ a : Fin (d u), ((faaPartList (d u)).get k).assign a = v →
                          (let s := (treeIncSlots V B₀ p u).get a
                            if s.2 then (edgeSites s.1).1 else (edgeSites s.1).2) = x then
                      ((-lam) * shiftCoeff (((faaPartList (d u)).get k).deg v) (bu v)) *
                      (((M : ℝ)⁻¹) ^ 2 * (latticeWickShift (M : ℝ)⁻¹ m Ω₀ x.1) ^
                        (shiftHPow (((faaPartList (d u)).get k).deg v) (bu v))) *
                      wickPoly (shiftWickDeg (((faaPartList (d u)).get k).deg v) (bu v)) (C x x) (φ x)
                    else 0 := fun u => by
        rw [singSq_eq_block u]
        have hbw : blockBulkW M m Λ₀ lam {singSq u} = bulkW M m Λ₀ lam (singSq u) := funext fun ψ => by
          simp [blockBulkW]
        rw [hbw]
        let zs : Fin (d u) → ↥Ω₀ := fun a =>
          let s := (treeIncSlots V B₀ p u).get a
          if s.2 then (edgeSites s.1).1 else (edgeSites s.1).2
        have hzs_list : treeIncSites V (B₀ := B₀) p edgeSites u = List.ofFn zs := by
          rw [treeIncSites_eq_map_slots]
          conv_lhs => rw [← List.ofFn_get (treeIncSlots V B₀ p u), List.map_ofFn]
          rfl
        have hzs_sq : ∀ a : Fin (d u), sqOf M (zs a).1 = singSq u := fun a => by
          have hm := (mem_treeIncSlots_iff V B₀ p u _).mp (List.get_mem (treeIncSlots V B₀ p u) a)
          dsimp only [zs]
          rcases hm with ⟨hf, hu1⟩ | ⟨ht, hp1⟩
          · simp only [hf, Bool.false_eq_true, ↓reduceIte]
            have h2 := (hvalid ((treeIncSlots V B₀ p u).get a).1).2
            rw [hu1, singSq_eq_block u, Finset.mem_singleton] at h2; exact h2
          · simp only [ht, ↓reduceIte]
            have h1 := (hvalid ((treeIncSlots V B₀ p u).get a).1).1
            rw [hp1, singSq_eq_block u, Finset.mem_singleton] at h1; exact h1
        rw [hzs_list, iterCoordDeriv_bulkW_eq_faaSum M m Λ₀ lam (singSq u) (d u) zs hzs_sq φ]
        congr 1
        have hlist_sum : ∀ (L : List (FaaPart (d u))) (g : FaaPart (d u) → ℝ),
            (L.map g).sum = ∑ k : Fin L.length, g (L.get k) := fun L g => by
          conv_lhs => rw [← List.ofFn_get L, List.map_ofFn]
          rw [List.sum_ofFn]; rfl
        rw [hlist_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        set P_u := (faaPartList (d u)).get k
        have hv_eq : ∀ v : Fin P_u.nVert,
            faaVertTerm M m lam (singSq u) zs P_u v φ =
            ∑ b_v : Bool, ∑ x : ↥Ω₀,
              if sqOf M x.1 = singSq u ∧ ∀ a : Fin (d u), P_u.assign a = v → zs a = x then
                ((-lam) * shiftCoeff (P_u.deg v) b_v) *
                (((M : ℝ)⁻¹) ^ 2 * (latticeWickShift (M : ℝ)⁻¹ m Ω₀ x.1) ^ (shiftHPow (P_u.deg v) b_v)) *
                wickPoly (shiftWickDeg (P_u.deg v) b_v) (C x x) (φ x)
              else 0 := fun v => by
          unfold faaVertTerm
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hc : sqOf M x.1 = singSq u ∧ ∀ a : Fin (d u), P_u.assign a = v → zs a = x
          · simp_rw [if_pos hc]
            unfold sqVertWeight
            have hshift_eq : freeLatticeGreen (M : ℝ)⁻¹ m 0 =
                C x x + latticeWickShift (M : ℝ)⁻¹ m Ω₀ x.1 := by
              rw [hC_diag x]; unfold latticeWickShift; ring
            have hsplit := wick4Deriv_shift_split (r := P_u.deg v) (P_u.deg_pos v) (P_u.deg_le_four v)
              (C x x) (latticeWickShift (M : ℝ)⁻¹ m Ω₀ x.1) (φ x)
            rw [hshift_eq, hsplit, Finset.mul_sum]
            refine Finset.sum_congr rfl fun b_v _ => by ring
          · simp_rw [if_neg hc, Finset.sum_const_zero]
        rw [Finset.prod_congr rfl fun v _ => hv_eq v, Fintype.prod_sum]
      simp_rw [hsite]
      rw [Finset.prod_mul_distrib]
      have hblk_eq : (∏ u : ↥V, bulkW M m Λ₀ lam (singSq u) φ) = blockBulkW M m Λ₀ lam γ φ := by
        unfold blockBulkW
        rw [← Finset.prod_coe_sort γ]
        exact (Fintype.prod_equiv (toSingletonsEquiv γ) (fun Δ : ↥γ => bulkW M m Λ₀ lam Δ.1 φ)
          (fun u : ↥V => bulkW M m Λ₀ lam (singSq u) φ) fun Δ => by
            congr 1; unfold singSq; simp).symm
      rw [hblk_eq, Fintype.prod_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ => ?_
      rw [Fintype.prod_sum, Finset.mul_sum]
    · rw [if_neg hvalid]
      rw [Finset.sum_congr rfl fun idx _ => Finset.sum_congr rfl fun b _ => if_neg hvalid]
      simp [Finset.sum_const_zero]
  rw [hexpand]
  have hsum_le : |∑ idx : partIdx, ∑ b : (∀ u : ↥V, Fin (P_of idx u).nVert → Bool),
        bulkTermSum M m Λ₀ lam γ Δ₀ p C hC (P_of idx) b| ≤
      ((max 1 (Real.sqrt sqNeuStabConst)) ^ γ.card *
        (∏ e : ↥(V.erase B₀), (freeGreenSqL4Const / Real.sqrt m) *
          Real.exp (-(m / 8) * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)))) *
      (∏ u : ↥V, (bulkDegBase * (d u : ℝ)) ^ (4 * d u)) := by
    have h1 := (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum fun idx _ =>
      (Finset.abs_sum_le_sum_abs _ Finset.univ).trans (Finset.sum_le_sum fun b _ =>
        abs_treeExpect_bulk_term_le hM hm8 hmδ Λ₀ hlam0 hlam1 hγ_sub hΔ₀ hp C hC hC_le hC_diag
          hC_entry (P_of idx) b))
    refine h1.trans ?_
    have hrearr : (∑ idx : partIdx, ∑ _b : (∀ u : ↥V, Fin (P_of idx u).nVert → Bool),
          (max 1 (Real.sqrt sqNeuStabConst)) ^ γ.card *
          (∏ e : ↥(V.erase B₀), (freeGreenSqL4Const / Real.sqrt m) *
            Real.exp (-(m / 8) * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
              (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))) *
          (∏ u : ↥V, (24 * bulkShiftL4Bound * bulkWickLegBound ^ 3 * 27) ^ (d u) * (d u : ℝ) ^ (3 * d u))) =
        ((max 1 (Real.sqrt sqNeuStabConst)) ^ γ.card *
          (∏ e : ↥(V.erase B₀), (freeGreenSqL4Const / Real.sqrt m) *
            Real.exp (-(m / 8) * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
              (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)))) *
        ((∑ idx : partIdx, (Fintype.card (∀ u : ↥V, Fin (P_of idx u).nVert → Bool) : ℝ)) *
          (∏ u : ↥V, (24 * bulkShiftL4Bound * bulkWickLegBound ^ 3 * 27) ^ (d u) * (d u : ℝ) ^ (3 * d u))) := by
      simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun idx _ => by ring
    rw [hrearr]
    have hnn_pre : 0 ≤ (max 1 (Real.sqrt sqNeuStabConst)) ^ γ.card *
        ∏ e : ↥(V.erase B₀), (freeGreenSqL4Const / Real.sqrt m) *
          Real.exp (-(m / 8) * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)) :=
      mul_nonneg (by positivity) (Finset.prod_nonneg fun _ _ => by positivity [freeGreenSqL4Const_pos.le])
    refine mul_le_mul_of_nonneg_left ?_ hnn_pre
    have hcard_b : ∀ idx : partIdx,
        (Fintype.card (∀ u : ↥V, Fin (P_of idx u).nVert → Bool) : ℝ) ≤ ∏ u : ↥V, (2 : ℝ) ^ (d u) := fun idx => by
      simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, Nat.cast_prod, Nat.cast_pow, Nat.cast_ofNat]
      exact Finset.prod_le_prod (fun _ _ => by positivity) fun u _ =>
        pow_le_pow_right₀ (by norm_num) (P_of idx u).nVert_le
    have hcard_idx : (Fintype.card partIdx : ℝ) ≤ ∏ u : ↥V, (d u : ℝ) ^ (d u) := by
      simp only [partIdx, Fintype.card_pi, Fintype.card_fin, Nat.cast_prod]
      exact Finset.prod_le_prod (fun _ _ => Nat.cast_nonneg _) fun u _ =>
        (Nat.cast_le.mpr (faaPartList_length_le (d u))).trans (nat_factorial_le_pow (d u))
    set P2 : ℝ := ∏ u : ↥V, (2 : ℝ) ^ (d u)
    set P3 : ℝ := ∏ u : ↥V, (24 * bulkShiftL4Bound * bulkWickLegBound ^ 3 * 27) ^ (d u) * (d u : ℝ) ^ (3 * d u)
    set P4 : ℝ := ∏ u : ↥V, (d u : ℝ) ^ (d u)
    have hP2_nn : 0 ≤ P2 := Finset.prod_nonneg fun _ _ => by positivity
    have hP3_nn : 0 ≤ P3 := Finset.prod_nonneg fun _ _ => by
      positivity [one_le_bulkShiftL4Bound, one_le_bulkWickLegBound]
    have hsum_b_le : (∑ idx : partIdx, (Fintype.card (∀ u : ↥V, Fin (P_of idx u).nVert → Bool) : ℝ)) ≤
        (Fintype.card partIdx : ℝ) * P2 := by
      calc (∑ idx : partIdx, (Fintype.card (∀ u : ↥V, Fin (P_of idx u).nVert → Bool) : ℝ))
          ≤ ∑ _idx : partIdx, P2 := Finset.sum_le_sum fun idx _ => hcard_b idx
        _ = (Fintype.card partIdx : ℝ) * P2 := by simp
    have hcomb_eq : P4 * P2 * P3 =
        ∏ u : ↥V, (48 * bulkShiftL4Bound * bulkWickLegBound ^ 3 * 27) ^ (d u) * (d u : ℝ) ^ (4 * d u) := by
      dsimp only [P4, P2, P3]
      rw [← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u _ => ?_
      have hpow4 : (d u : ℝ) ^ (d u) * (d u : ℝ) ^ (3 * d u) = (d u : ℝ) ^ (4 * d u) := by
        rw [← pow_add, show d u + 3 * d u = 4 * d u by omega]
      have hpow2 : (2 : ℝ) ^ (d u) * (24 * bulkShiftL4Bound * bulkWickLegBound ^ 3 * 27) ^ (d u) =
          (48 * bulkShiftL4Bound * bulkWickLegBound ^ 3 * 27) ^ (d u) := by
        rw [← mul_pow]; congr 1; ring
      calc (d u : ℝ) ^ d u * (2 : ℝ) ^ d u *
            ((24 * bulkShiftL4Bound * bulkWickLegBound ^ 3 * 27) ^ d u * (d u : ℝ) ^ (3 * d u))
          = ((2 : ℝ) ^ d u * (24 * bulkShiftL4Bound * bulkWickLegBound ^ 3 * 27) ^ d u) *
            ((d u : ℝ) ^ d u * (d u : ℝ) ^ (3 * d u)) := by ring
        _ = (48 * bulkShiftL4Bound * bulkWickLegBound ^ 3 * 27) ^ d u * (d u : ℝ) ^ (4 * d u) := by
            rw [hpow2, hpow4]
    have hcomb_le : (∏ u : ↥V, (48 * bulkShiftL4Bound * bulkWickLegBound ^ 3 * 27) ^ (d u) * (d u : ℝ) ^ (4 * d u)) ≤
        ∏ u : ↥V, (bulkDegBase * (d u : ℝ)) ^ (4 * d u) :=
      Finset.prod_le_prod (fun _ _ => by positivity [one_le_bulkShiftL4Bound, one_le_bulkWickLegBound])
        fun u _ => by
          rw [mul_pow bulkDegBase (d u : ℝ)]
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (Nat.cast_nonneg _) _)
          calc (48 * bulkShiftL4Bound * bulkWickLegBound ^ 3 * 27) ^ (d u)
              ≤ bulkDegBase ^ (d u) := pow_le_pow_left₀
                (by positivity [one_le_bulkShiftL4Bound, one_le_bulkWickLegBound])
                (le_max_right (1 : ℝ) (48 * bulkShiftL4Bound * bulkWickLegBound ^ 3 * 27)) _
            _ ≤ bulkDegBase ^ (4 * d u) := pow_le_pow_right₀ one_le_bulkDegBase (by omega)
    calc (∑ idx : partIdx, (Fintype.card (∀ u : ↥V, Fin (P_of idx u).nVert → Bool) : ℝ)) * P3
        ≤ ((Fintype.card partIdx : ℝ) * P2) * P3 := mul_le_mul_of_nonneg_right hsum_b_le hP3_nn
      _ ≤ (P4 * P2) * P3 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcard_idx hP2_nn) hP3_nn
      _ = ∏ u : ↥V, (48 * bulkShiftL4Bound * bulkWickLegBound ^ 3 * 27) ^ (d u) * (d u : ℝ) ^ (4 * d u) := hcomb_eq
      _ ≤ ∏ u : ↥V, (bulkDegBase * (d u : ℝ)) ^ (4 * d u) := hcomb_le
  refine hsum_le.trans ?_
  have hexp_split : (∏ e : ↥(V.erase B₀), (freeGreenSqL4Const / Real.sqrt m) *
        Real.exp (-(m / 8) * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
          (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))) =
      (∏ e : ↥(V.erase B₀), (freeGreenSqL4Const / Real.sqrt m) *
        Real.exp (-(m / 16) * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
          (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))) *
      Real.exp (-(m / 16) * ∑ e : ↥(V.erase B₀),
        (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
          (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)) := by
    rw [Finset.mul_sum, Real.exp_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [mul_assoc, ← Real.exp_add]; congr 2; ring
  have hexp_deg : Real.exp (-(m / 16) * ∑ e : ↥(V.erase B₀),
        (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
          (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)) ≤
      ∏ u : ↥V, Real.exp (-(1 / 4 : ℝ) * ∑ Δ' ∈ treeNbrs B₀ p u, (gridDist (singSq u) Δ' : ℝ)) := by
    rw [← Real.exp_sum, ← Finset.mul_sum, sum_treeNbrs_gridDist hp]
    refine Real.exp_le_exp.mpr ?_
    have hnn : 0 ≤ ∑ e : ↥(V.erase B₀),
        (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
          (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ) :=
      Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    nlinarith
  have hcrush : (∏ u : ↥V, (bulkDegBase * (d u : ℝ)) ^ (4 * d u)) *
      (∏ u : ↥V, Real.exp (-(1 / 4 : ℝ) * ∑ Δ' ∈ treeNbrs B₀ p u, (gridDist (singSq u) Δ' : ℝ))) ≤
      (degCrushConst bulkDegBase (1 / 4)) ^ γ.card := by
    rw [← Finset.prod_mul_distrib]
    have hcardV : Fintype.card ↥V = γ.card := by
      rw [Fintype.card_coe]; exact Finset.card_image_of_injective γ Finset.singleton_injective
    calc (∏ u : ↥V, (bulkDegBase * (d u : ℝ)) ^ (4 * d u) *
            Real.exp (-(1 / 4 : ℝ) * ∑ Δ' ∈ treeNbrs B₀ p u, (gridDist (singSq u) Δ' : ℝ)))
        ≤ ∏ _u : ↥V, degCrushConst bulkDegBase (1 / 4) :=
          Finset.prod_le_prod (fun _ _ => by positivity [one_le_bulkDegBase]) fun u _ => by
            have hcu : (treeNbrs B₀ p u).card = d u := card_treeNbrs_eq_len hp u
            simpa only [hcu] using deg_pow_mul_exp_sum_gridDist_le one_le_bulkDegBase
              (by norm_num : (0 : ℝ) < 1 / 4) (singSq u) (treeNbrs B₀ p u)
      _ = (degCrushConst bulkDegBase (1 / 4)) ^ γ.card := by rw [Finset.prod_const, Finset.card_univ, hcardV]
  rw [hexp_split]
  have hnn_e : 0 ≤ ∏ e : ↥(V.erase B₀), (freeGreenSqL4Const / Real.sqrt m) *
      Real.exp (-(m / 16) * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
        (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)) :=
    Finset.prod_nonneg fun _ _ => by positivity [freeGreenSqL4Const_pos.le]
  calc (max 1 (Real.sqrt sqNeuStabConst)) ^ γ.card *
        ((∏ e : ↥(V.erase B₀), (freeGreenSqL4Const / Real.sqrt m) *
          Real.exp (-(m / 16) * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))) *
        Real.exp (-(m / 16) * ∑ e : ↥(V.erase B₀),
          (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))) *
        (∏ u : ↥V, (bulkDegBase * (d u : ℝ)) ^ (4 * d u))
      = (max 1 (Real.sqrt sqNeuStabConst)) ^ γ.card *
        (∏ e : ↥(V.erase B₀), (freeGreenSqL4Const / Real.sqrt m) *
          Real.exp (-(m / 16) * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))) *
        ((∏ u : ↥V, (bulkDegBase * (d u : ℝ)) ^ (4 * d u)) *
          Real.exp (-(m / 16) * ∑ e : ↥(V.erase B₀),
            (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
              (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))) := by ring
    _ ≤ (max 1 (Real.sqrt sqNeuStabConst)) ^ γ.card *
        (∏ e : ↥(V.erase B₀), (freeGreenSqL4Const / Real.sqrt m) *
          Real.exp (-(m / 16) * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))) *
        (degCrushConst bulkDegBase (1 / 4)) ^ γ.card := by
        refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (by positivity) hnn_e)
        exact (mul_le_mul_of_nonneg_left hexp_deg
          (Finset.prod_nonneg fun _ _ => by positivity [one_le_bulkDegBase])).trans hcrush
    _ = (degCrushConst bulkDegBase (1 / 4) * max 1 (Real.sqrt sqNeuStabConst)) ^ γ.card *
        ∏ e : ↥(V.erase B₀), (freeGreenSqL4Const / Real.sqrt m) *
          Real.exp (-(m / 16) * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)) := by rw [mul_pow]; ring

/-- **Headline `(M, Λ₀)`-Uniform Bulk Polymer Activity Bound (`abs_bulkPolyAct_le`):**
for all `1 ≤ M`, `8 ≤ m`, `m * (M : ℝ)⁻¹ ≤ 1`, `0 ≤ lam ≤ 1`, and `γ ⊆ Λ₀` (`2 ≤ γ.card`),
with canonical root `Δ₀ := lexMin γ _`:
`|bulkPolyAct γ| ≤ ∑ p ∈ rootedTrees (toSingletons γ) hroot, (bulkActConst / √m)^(γ.card - 1) * ∏ e, exp (-(m/16) * gridDist e)`. -/
theorem abs_bulkPolyAct_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm8 : 8 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {γ : Finset (ℤ × ℤ)} (hγ_sub : γ ⊆ Λ₀) (hγ_card : 2 ≤ γ.card) :
    let Δ₀ := lexMin γ (Finset.card_pos.mp (by omega))
    let V := toSingletons γ
    let B₀ : Finset (ℤ × ℤ) := {Δ₀}
    |bulkPolyAct hM (by linarith : 0 < m) Λ₀ lam γ| ≤
      ∑ p ∈ rootedTrees V (Finset.mem_image_of_mem _ (lexMin_mem γ (Finset.card_pos.mp (by omega)))),
        (bulkActConst / Real.sqrt m) ^ (γ.card - 1) *
        ∏ e : ↥(V.erase B₀),
          Real.exp (-(m / 16) * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)) := by
  intro Δ₀ V B₀
  have hm : 0 < m := by linarith
  have hm1 : 1 ≤ m := by linarith
  have hΔ₀_mem : Δ₀ ∈ γ := lexMin_mem γ (Finset.card_pos.mp (by omega))
  unfold bulkPolyAct
  rw [dif_pos hγ_card, abs_div]
  have hZ0_lb : ∀ Δ ∈ γ, Real.exp (-3 * wickShiftL2Const) ≤ sqZ0 hM hm Λ₀ lam Δ := fun Δ hΔ => by
    refine (Real.exp_le_exp.mpr ?_).trans (sqZ0_ge_exp hM hm1 hmδ Λ₀ hlam0 (hγ_sub hΔ))
    have h1 : lam * wickShiftL2Const / Real.sqrt m ≤ wickShiftL2Const := by
      calc lam * wickShiftL2Const / Real.sqrt m
          ≤ lam * wickShiftL2Const :=
            div_le_self (mul_nonneg hlam0 wickShiftL2Const_pos.le) (Real.one_le_sqrt.mpr hm1)
        _ ≤ 1 * wickShiftL2Const := mul_le_mul_of_nonneg_right hlam1 wickShiftL2Const_pos.le
        _ = wickShiftL2Const := one_mul _
    linarith [show -3 * lam * wickShiftL2Const / Real.sqrt m = -3 * (lam * wickShiftL2Const / Real.sqrt m) by ring]
  have hprod_lb : Real.exp (-3 * wickShiftL2Const) ^ γ.card ≤ ∏ Δ ∈ γ, sqZ0 hM hm Λ₀ lam Δ := by
    calc Real.exp (-3 * wickShiftL2Const) ^ γ.card
        = ∏ _Δ ∈ γ, Real.exp (-3 * wickShiftL2Const) := (Finset.prod_const _).symm
      _ ≤ ∏ Δ ∈ γ, sqZ0 hM hm Λ₀ lam Δ :=
          Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) hZ0_lb
  have hprod_pos : 0 < ∏ Δ ∈ γ, sqZ0 hM hm Λ₀ lam Δ :=
    lt_of_lt_of_le (pow_pos (Real.exp_pos _) _) hprod_lb
  rw [abs_of_pos hprod_pos]
  have hV_ins : insert B₀ (toSingletons (γ.erase Δ₀)) = V := by
    ext B; simp only [V, B₀, toSingletons, Finset.mem_insert, Finset.mem_image, Finset.mem_erase]
    constructor
    · rintro (rfl | ⟨Δ, ⟨_, hΔ⟩, rfl⟩)
      · exact ⟨Δ₀, hΔ₀_mem, rfl⟩
      · exact ⟨Δ, hΔ, rfl⟩
    · rintro ⟨Δ, hΔ, rfl⟩
      by_cases h : Δ = Δ₀
      · left; rw [h]
      · right; exact ⟨Δ, ⟨h, hΔ⟩, rfl⟩
  have hB₀_not : B₀ ∉ toSingletons (γ.erase Δ₀) := fun h => by
    obtain ⟨Δ, hΔ, heq⟩ := mem_toSingletons.mp h
    exact (Finset.mem_erase.mp hΔ).1 (Finset.singleton_injective heq.symm)
  have hbbf := abs_bbfAct_le_treeSum_eq hM hm Λ₀ (blockBulkW M m Λ₀ lam) hB₀_not hV_ins
    (Finset.mem_image_of_mem _ hΔ₀_mem) (disjointBlockFamily_toSingletons γ)
    (fun B _ => ⟨isSmoothPoly_blockBulkW M m Λ₀ hlam0 B, dependsOnlyOn_blockBulkW M m Λ₀ lam B⟩)
    (fun p => (degCrushConst bulkDegBase (1 / 4) * max 1 (Real.sqrt sqNeuStabConst)) ^ γ.card *
      ∏ e : ↥(V.erase B₀), (freeGreenSqL4Const / Real.sqrt m) *
        Real.exp (-(m / 16) * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
          (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)))
    (fun p hp C hC hC_le hC_diag hC_entry => by
      have hp' : IsRootedTree V (Finset.mem_image_of_mem _ hΔ₀_mem) p := by
        simpa [rootedTrees] using hp
      exact abs_treeExpect_bulk_le hM hm8 hmδ Λ₀ hlam0 hlam1 hγ_sub hΔ₀_mem
        hp' C hC hC_le hC_diag hC_entry)
  have hdiv : |bbfAct hM hm Λ₀ (blockBulkW M m Λ₀ lam) (fun _ : Fin 1 => B₀)
      (fun i : Fin 0 => Fin.elim0 i) (blockBulkW M m Λ₀ lam B₀) (toSingletons (γ.erase Δ₀))| /
      ∏ Δ ∈ γ, sqZ0 hM hm Λ₀ lam Δ ≤
      (∑ p ∈ rootedTrees V (Finset.mem_image_of_mem _ hΔ₀_mem),
        (degCrushConst bulkDegBase (1 / 4) * max 1 (Real.sqrt sqNeuStabConst)) ^ γ.card *
        ∏ e : ↥(V.erase B₀), (freeGreenSqL4Const / Real.sqrt m) *
          Real.exp (-(m / 16) * (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))) /
      (Real.exp (-3 * wickShiftL2Const) ^ γ.card) :=
    div_le_div₀ (Finset.sum_nonneg fun _ _ => mul_nonneg
        (by positivity [one_le_degCrushConst (c := 1 / 4) one_le_bulkDegBase])
        (Finset.prod_nonneg fun _ _ => by positivity [freeGreenSqL4Const_pos.le]))
      hbbf (pow_pos (Real.exp_pos _) _) hprod_lb
  refine hdiv.trans ?_
  rw [Finset.sum_div]
  have hcardE : Fintype.card ↥(V.erase B₀) = γ.card - 1 := by
    rw [Fintype.card_coe]
    dsimp only [V, B₀, toSingletons]
    rw [Finset.card_erase_of_mem (Finset.mem_image_of_mem _ hΔ₀_mem),
      Finset.card_image_of_injective γ Finset.singleton_injective]
  refine Finset.sum_le_sum fun p _ => ?_
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcardE]
  have hexp_inv : (Real.exp (-3 * wickShiftL2Const) ^ γ.card)⁻¹ =
      (Real.exp (3 * wickShiftL2Const)) ^ γ.card := by
    rw [← inv_pow, ← Real.exp_neg, show -(-3 * wickShiftL2Const) = 3 * wickShiftL2Const by ring]
  rw [div_eq_mul_inv, hexp_inv]
  have hstep : (degCrushConst bulkDegBase (1 / 4) * max 1 (Real.sqrt sqNeuStabConst)) ^ γ.card *
      ((freeGreenSqL4Const / Real.sqrt m) ^ (γ.card - 1) *
        ∏ e : ↥(V.erase B₀), Real.exp (-(m / 16) *
          (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
            (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ))) *
      Real.exp (3 * wickShiftL2Const) ^ γ.card =
      (bulkVertConst ^ γ.card * (freeGreenSqL4Const / Real.sqrt m) ^ (γ.card - 1)) *
      ∏ e : ↥(V.erase B₀), Real.exp (-(m / 16) *
        (gridDist (singSq (p ⟨e.1, Finset.mem_of_mem_erase e.2⟩))
          (singSq ⟨e.1, Finset.mem_of_mem_erase e.2⟩) : ℝ)) := by
    unfold bulkVertConst; rw [mul_pow, mul_pow]; ring
  rw [hstep]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
  have hle_2 : bulkVertConst ^ γ.card ≤ (bulkVertConst ^ 2) ^ (γ.card - 1) := by
    rw [← pow_mul]
    exact pow_le_pow_right₀ one_le_bulkVertConst (by omega)
  calc bulkVertConst ^ γ.card * (freeGreenSqL4Const / Real.sqrt m) ^ (γ.card - 1)
      ≤ (bulkVertConst ^ 2) ^ (γ.card - 1) * (freeGreenSqL4Const / Real.sqrt m) ^ (γ.card - 1) :=
        mul_le_mul_of_nonneg_right hle_2 (by positivity [freeGreenSqL4Const_pos.le])
    _ = (bulkActConst / Real.sqrt m) ^ (γ.card - 1) := by
        unfold bulkActConst; rw [← mul_pow]; congr 1; ring

end

end SymmetryPhysics.QFT2D.Phi42D
