/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.LevyMasterFieldDef
import SymmetryPhysics.YangMills2D.LargeN.LevyMasterFieldBridge

/-!
# Large-`N` Convergence and All-Tuple Multi-Trace Factorization to Lévy's Master Field

Builds on `LevyMasterFieldDef`, `LevyMasterFieldPDE`, and `LevyMasterFieldBridge` to prove:
1. **Uniform Compact-Box `O(1 / N²)` Rates (`uNMultiWordExpect_levy_rate_box`,
   `suNMultiWordExpect_levy_rate_box`):** for every `r D : ℕ` and `B > 0`, both `U(N)` (`N ≥ 1`)
   and `SU(N)` (`N ≥ 2`) multi-word expectations converge to `levyMultiWord W t` at rate `C / N²`
   uniformly on `(0, B]^r`.
2. **All-Tuple Large-`N` Factorization (`tendsto_uN_multiLoop_factorization`,
   `tendsto_suN_multiLoop_factorization`):** for every finite tuple of closed planar loops
   `ws : List (FaceWord r)` and positive face areas `t`, both `U(N)` and `SU(N)` multi-loop
   expectations converge to `∏_{w ∈ ws} Φ(w; t)`.
3. **Explicit `O(1 / N²)` Two-Loop Covariance Vanishing (`uN_twoLoop_cov_rate`,
   `suN_twoLoop_cov_rate`):** for any two closed planar loops `w₁, w₂` and positive face areas `t`,
   the connected 2-loop correlator decays as `O(1 / N²)` for both `U(N)` and `SU(N)`.
-/

namespace SymmetryPhysics.YangMills2D.LevyMasterField

open scoped Matrix Real ENNReal BigOperators
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.CompactLie SymmetryPhysics.Lie
open SymmetryPhysics.YangMills2D.CompactGroup SymmetryPhysics.YangMills2D.SUN
open SymmetryPhysics.YangMills2D.UNHeatEquation
open SymmetryPhysics.YangMills2D.BianeMasterField
open SymmetryPhysics.YangMills2D.BianeAllK

noncomputable section

/-! ### 1. Helper Bounds and Smooth `L²` Grönwall Lemma -/

lemma norm_levyMultiWord_le {r D : ℕ} (W : WordConfig r D) {t : Fin r → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (ht : ∀ c : Fin r, 0 ≤ t c ∧ t c ≤ B) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    ‖levyMultiWord W (s • t)‖ ≤ (levyBound D B) ^ D := by
  have h1 : 1 ≤ levyBound D B := one_le_levyBound D hB
  have hlen_list : W.words.length ≤ D := by
    have haux : ∀ ws : List (FaceWord r), (∀ w ∈ ws, w ≠ []) → ws.length ≤ totalLen ws := by
      intro ws; induction ws with
      | nil => intro _; simp [totalLen]
      | cons w ws ih =>
        intro hne
        have hw : 1 ≤ w.length := List.length_pos_iff.mpr (hne w List.mem_cons_self)
        have htl := ih fun u hu => hne u (List.mem_cons_of_mem _ hu)
        simp only [List.length_cons, totalLen, List.map_cons, List.sum_cons] at htl ⊢; omega
    exact (haux W.words W.nonempty).trans W.len_le
  have hprod : ∀ ws : List (FaceWord r), (∀ w ∈ ws, w.length ≤ D) →
      ‖(ws.map fun w => (levyMasterField w (s • t) : ℂ)).prod‖ ≤ (levyBound D B) ^ ws.length := by
    intro ws; induction ws with
    | nil => intro _; simp
    | cons w ws ih =>
      intro hle
      simp only [List.map_cons, List.prod_cons, List.length_cons, norm_mul, pow_succ']
      have hw : ‖(levyMasterField w (s • t) : ℂ)‖ ≤ levyBound D B := by
        rw [levyMasterField, levyMasterRay_smul w t s 1, mul_one, Complex.norm_real, Real.norm_eq_abs]
        exact abs_levyMasterRay_le D w (hle w List.mem_cons_self) hB ht hs0 hs1
      exact mul_le_mul hw (ih fun u hu => hle u (List.mem_cons_of_mem _ hu)) (norm_nonneg _) (by positivity)
  have hmem_le : ∀ w ∈ W.words, w.length ≤ D := fun w hw => by
    have haux : ∀ ws : List (FaceWord r), ∀ u ∈ ws, u.length ≤ totalLen ws := by
      intro ws; induction ws with
      | nil => intro _ hu; simp at hu
      | cons v vs ih =>
        intro u hu; simp only [totalLen, List.map_cons, List.sum_cons]
        rcases List.mem_cons.mp hu with rfl | hu'
        · omega
        · have := ih u hu'; unfold totalLen at this; omega
    exact (haux W.words w hw).trans W.len_le
  exact (hprod W.words hmem_le).trans (pow_le_pow_right₀ h1 hlen_list)

lemma levyMultiWord_singleWordConfig {r : ℕ} (w : FaceWord r) (t : Fin r → ℝ) :
    levyMultiWord (singleWordConfig w) t = (levyMasterField w t : ℂ) := by
  unfold levyMultiWord singleWordConfig; dsimp only
  by_cases hw : w = []
  · subst hw; simp [levyMasterField_nil]
  · simp [hw]

lemma levyMultiWord_pairWordConfig {r : ℕ} (w₁ w₂ : FaceWord r) (t : Fin r → ℝ) :
    levyMultiWord (pairWordConfig w₁ w₂) t = (levyMasterField w₁ t : ℂ) * (levyMasterField w₂ t : ℂ) := by
  unfold levyMultiWord pairWordConfig; dsimp only
  rw [list_prod_consNonempty (by simp [levyMasterField_nil]),
    list_prod_consNonempty (by simp [levyMasterField_nil])]
  simp

lemma levyMultiWord_configOfList {r : ℕ} (ws : List (FaceWord r)) (t : Fin r → ℝ) :
    levyMultiWord (configOfList ws) t = (ws.map fun w => (levyMasterField w t : ℂ)).prod := by
  unfold levyMultiWord configOfList; dsimp only
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.map_cons, List.prod_cons, List.filter_cons]
    by_cases hw : w = []
    · subst hw; simp [levyMasterField_nil, ih]
    · simp [hw, ih]

lemma uNMultiWord_singleWordConfig {N : ℕ} (hN : 1 ≤ N) {r : ℕ} (w : FaceWord r)
    (U : Fin r → CompactU N) :
    uNMultiWord N (singleWordConfig w) U = uNWordTrace N w U := by
  unfold uNMultiWord singleWordConfig; dsimp only
  by_cases hw : w = []
  · subst hw; simp [uNWordTrace_nil hN U]
  · simp [hw]

lemma tendsto_of_inv_sq_rate {f : ℕ → ℂ} {L : ℂ} {C : ℝ} (hC : 0 ≤ C) {N₀ : ℕ}
    (hrate : ∀ N ≥ N₀, ‖f N - L‖ ≤ C / (N : ℝ) ^ 2) :
    Tendsto f atTop (nhds L) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨M, hM⟩ := exists_nat_gt (Real.sqrt (C / ε))
  refine ⟨max N₀ (max M 1), fun N hN => ?_⟩
  have hN0 : N₀ ≤ N := le_trans (le_max_left _ _) hN
  have hNM : M ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hN1 : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  rw [dist_eq_norm]
  refine (hrate N hN0).trans_lt ?_
  have hlt : Real.sqrt (C / ε) < (N : ℝ) := hM.trans_le (by exact_mod_cast hNM)
  have hsq : C / ε < (N : ℝ) ^ 2 := by
    have := mul_self_lt_mul_self (Real.sqrt_nonneg _) hlt
    rwa [Real.mul_self_sqrt (div_nonneg hC hε.le), ← sq] at this
  exact (div_lt_iff₀ (by positivity)).mpr ((div_lt_iff₀ hε).mp hsq |>.trans_eq (mul_comm _ _))

private lemma gronwall_smooth_bound' {V V' : ℝ → ℝ} {α β : ℝ} (hα : 1 ≤ α) (hβ : 0 ≤ β)
    (hV0 : V 0 = 0) (hVc : ContinuousOn V (Set.Icc 0 1))
    (hVd : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt V (V' s) s)
    (hVineq : ∀ s ∈ Set.Ioo (0 : ℝ) 1, V' s ≤ α * V s + β) :
    V 1 ≤ β * Real.exp α := by
  have hα_pos : 0 < α := by linarith
  let g : ℝ → ℝ := fun s => Real.exp (-α * s) * (V s + β / α)
  have hg_cont : ContinuousOn g (Set.Icc 0 1) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul (hVc.add continuousOn_const)
  have hg_deriv {s : ℝ} (hs : s ∈ Set.Ioo (0 : ℝ) 1) :
      HasDerivAt g (Real.exp (-α * s) * (V' s - α * V s - β)) s := by
    have hlin : HasDerivAt (fun x : ℝ => -α * x) (-α) s := by simpa using (hasDerivAt_id s).const_mul (-α)
    have he1 : HasDerivAt (fun x : ℝ => Real.exp (-α * x)) (Real.exp (-α * s) * (-α)) s := hlin.exp
    refine (he1.fun_mul ((hVd s hs).add_const (β / α))).congr_deriv ?_
    have hα0 : α ≠ 0 := hα_pos.ne'
    field_simp [hα0]; ring
  have hanti := antitoneOn_of_deriv_nonpos (convex_Icc (0 : ℝ) 1) hg_cont
    (fun s hs => by rw [interior_Icc] at hs; exact (hg_deriv hs).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [interior_Icc] at hs; rw [(hg_deriv hs).deriv]
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith [hVineq s hs]))
  have hgt : g 1 ≤ g 0 := hanti ⟨le_rfl, zero_le_one⟩ ⟨zero_le_one, le_rfl⟩ zero_le_one
  dsimp only [g] at hgt; rw [mul_zero, Real.exp_zero, one_mul, hV0, zero_add, mul_one] at hgt
  have h1 : Real.exp (-α) * V 1 ≤ β / α := by
    have hnn : 0 ≤ Real.exp (-α) * (β / α) := by positivity
    linarith
  have h2 : V 1 ≤ (β / α) * Real.exp α := by
    have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos α).le
    rw [mul_right_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at hm; exact hm
  exact h2.trans (mul_le_mul_of_nonneg_right (div_le_self hβ hα) (Real.exp_pos _).le)

private lemma hasDerivAt_norm_sq_complex {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (hd : HasDerivAt f f' s) :
    HasDerivAt (fun x => ‖f x‖ ^ 2) (2 * (f s * star f').re) s := by
  have hre : HasDerivAt (fun x => (f x).re) f'.re s := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hd
  have him : HasDerivAt (fun x => (f x).im) f'.im s := Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hd
  have hsq : HasDerivAt (fun x => (f x).re ^ 2 + (f x).im ^ 2) (2 * (f s).re * f'.re + 2 * (f s).im * f'.im) s := by
    simpa [pow_one] using (hre.fun_pow 2).fun_add (him.fun_pow 2)
  have heq : (fun x => ‖f x‖ ^ 2) = fun x => (f x).re ^ 2 + (f x).im ^ 2 := funext fun x => by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  rw [heq]; refine hsq.congr_deriv ?_
  simp only [Complex.mul_re, Complex.star_def, Complex.conj_re, Complex.conj_im]; ring

/-! ### 2. Uniform Compact-Box `O(1 / N²)` Rates for `U(N)` and `SU(N)` -/

/-- **Explicit Uniform Compact-Box `O(1 / N²)` Rate for `U(N)` Multi-Word Expectations:**
for every `r D : ℕ` and `B > 0`, there is `C ≥ 0` such that for all face areas `t` with
`∀ c, 0 < t c ∧ t c ≤ B`, all `N ≥ 1`, and all `W : WordConfig r D`,
`‖uNMultiWordExpect N W t - levyMultiWord W t‖ ≤ C / N²`. -/
theorem uNMultiWordExpect_levy_rate_box (r D : ℕ) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : Fin r → ℝ}, (∀ c : Fin r, 0 < t c ∧ t c ≤ B) →
      ∀ {N : ℕ}, 1 ≤ N → ∀ W : WordConfig r D,
        ‖uNMultiWordExpect N W t - levyMultiWord W t‖ ≤ C / (N : ℝ) ^ 2 := by
  let P : ℝ := (Fintype.card (WordConfig r D) : ℝ)
  let S : ℝ := (r : ℝ) * B
  have hS : 0 ≤ S := by positivity
  let BY : ℝ := (levyBound D B) ^ D
  have hBY : 0 ≤ BY := pow_nonneg (le_trans zero_le_one (one_le_levyBound D hB.le)) D
  let K : ℝ := S * (2 * (D : ℝ) ^ 2 + (D : ℝ))
  let R : ℝ := S * ((D : ℝ) ^ 2 / 2) * BY
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  have hR_nn : 0 ≤ R := by dsimp only [R]; positivity
  let α : ℝ := 2 * P * K + 1
  have hα : 1 ≤ α := by dsimp only [α]; nlinarith [show (0 : ℝ) ≤ P * K by positivity]
  refine ⟨Real.sqrt P * R * Real.exp (α / 2), by positivity, fun {t} ht {N} hN W₀ => ?_⟩
  have ht_pos : ∀ c : Fin r, 0 < t c := fun c => (ht c).1
  have ht_nn : ∀ c : Fin r, 0 ≤ t c := fun c => (ht c).1.le
  have htsum_le : ∑ c : Fin r, t c ≤ S := by
    calc ∑ c : Fin r, t c ≤ ∑ _c : Fin r, B := Finset.sum_le_sum fun c _ => (ht c).2
      _ = (r : ℝ) * B := by simp
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNsq_ge : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hN1
  let e : WordConfig r D → ℝ → ℂ := fun W s => uNMultiWordExpect N W (s • t) - levyMultiWord W (s • t)
  let e' : WordConfig r D → ℝ → ℂ := fun W s =>
    ∑ c : Fin r, (t c : ℂ) * (planarSplitGen c (fun W' => e W' s) W +
      (1 / (N : ℂ) ^ 2) * nonPlanarMergeOp c (fun W' => e W' s) W +
      (1 / (N : ℂ) ^ 2) * nonPlanarMergeOp c (fun W' => levyMultiWord W' (s • t)) W)
  have he_deriv (W : WordConfig r D) {s : ℝ} (hs : 0 < s) : HasDerivAt (e W) (e' W s) s := by
    have hd1 := hasDerivAt_uNMultiWordExpect_ray hN W ht_pos hs
    have hd2 := hasDerivAt_levyMultiWord_ray W t s
    refine (hd1.sub hd2).congr_deriv ?_
    dsimp only [e']
    rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun c _ => ?_
    have hsub := planarSplitGen_sub c (fun W' => uNMultiWordExpect N W' (s • t)) (fun W' => levyMultiWord W' (s • t)) W
    have hadd := nonPlanarMergeOp_add c (fun W' => e W' s) (fun W' => levyMultiWord W' (s • t)) W
    have hsum_fn : (fun W' => e W' s + levyMultiWord W' (s • t)) = fun W' => uNMultiWordExpect N W' (s • t) :=
      funext fun W' => sub_add_cancel _ _
    rw [hsum_fn] at hadd; rw [hsub, hadd]; ring
  have he0 (W : WordConfig r D) : e W 0 = 0 := by
    dsimp only [e]; rw [zero_smul, levyMultiWord_zero]
    have h1 : uNMultiWordExpect N W 0 = 1 := by
      unfold uNMultiWordExpect
      by_cases h : ∀ c : Fin r, 0 < (0 : Fin r → ℝ) c
      · rw [if_pos h]
        have hr0 : r = 0 := by by_contra hr; exact lt_irrefl 0 (h ⟨0, Nat.pos_of_ne_zero hr⟩)
        subst hr0
        have hW : ∀ U : Fin 0 → CompactU N, uNMultiWord N W U = 1 := fun U => by
          have hU : U = fun _ => (1 : CompactU N) := funext fun c => c.elim0
          rw [hU]; exact uNMultiWord_one hN W
        simp_rw [Finset.univ_eq_empty, Finset.prod_empty, one_mul, hW]
        have : NeZero N := ⟨by omega⟩; simp
      · rw [if_neg h]
    rw [h1, sub_self]
  have he_cont (W : WordConfig r D) : ContinuousOn (e W) (Set.Icc 0 1) := by
    intro s hs
    by_cases hs0 : s = 0
    · subst hs0
      have hIcc : Set.Icc (0 : ℝ) 1 = insert 0 (Set.Ioc 0 1) := by
        ext x; simp only [Set.mem_Icc, Set.mem_insert_iff, Set.mem_Ioc]
        constructor
        · rintro ⟨h1, h2⟩; rcases eq_or_lt_of_le h1 with rfl | hlt
          · exact Or.inl rfl
          · exact Or.inr ⟨hlt, h2⟩
        · rintro (rfl | ⟨h1, h2⟩)
          · exact ⟨le_rfl, zero_le_one⟩
          · exact ⟨h1.le, h2⟩
      have hIoc : nhdsWithin (0 : ℝ) (Set.Ioc 0 1) ≤ nhdsWithin 0 (Set.Ioi 0) :=
        nhdsWithin_mono 0 Set.Ioc_subset_Ioi_self
      rw [ContinuousWithinAt, hIcc, nhdsWithin_insert, tendsto_sup]
      refine ⟨tendsto_pure_nhds (e W) 0, ?_⟩
      have hl1 := tendsto_uNMultiWordExpect_ray_zero hN W ht_pos
      have hl2 : Tendsto (fun σ : ℝ => levyMultiWord W (σ • t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
        have hc : Continuous fun σ : ℝ => levyMultiWord W (σ • t) := by
          have hmap : (fun σ : ℝ => levyMultiWord W (σ • t)) =
              fun σ => (W.words.map fun w => (levyMasterRay w t σ : ℂ)).prod := funext fun σ => by
            unfold levyMultiWord; congr 1; exact List.map_congr_left fun w _ => by
              rw [levyMasterField, levyMasterRay_smul w t σ 1, mul_one]
          rw [hmap]
          exact continuous_list_map_prod W.words (fun w σ => (levyMasterRay w t σ : ℂ)) fun w _ =>
            Complex.continuous_ofReal.comp (continuous_levyMasterRay w t)
        have h0' : levyMultiWord W ((0 : ℝ) • t) = 1 := by rw [zero_smul, levyMultiWord_zero]
        simpa [h0'] using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
      exact (by simpa [e, he0 W] using hl1.sub hl2 : Tendsto (e W) (nhdsWithin 0 (Set.Ioi 0)) (nhds (e W 0))).mono_left hIoc
    · exact (he_deriv W (lt_of_le_of_ne hs.1 (Ne.symm hs0))).continuousAt.continuousWithinAt
  let V : ℝ → ℝ := fun s => ∑ W : WordConfig r D, ‖e W s‖ ^ 2
  let V' : ℝ → ℝ := fun s => ∑ W : WordConfig r D, 2 * (e W s * star (e' W s)).re
  have hV0 : V 0 = 0 := by simp [V, he0]
  have hVc : ContinuousOn V (Set.Icc 0 1) :=
    continuousOn_finsetSum Finset.univ fun W _ => (continuous_norm.comp_continuousOn (he_cont W)).pow 2
  have hVd : ∀ s ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt V (V' s) s := fun s hs =>
    HasDerivAt.fun_sum fun W _ => hasDerivAt_norm_sq_complex (he_deriv W hs.1)
  have hVineq : ∀ s ∈ Set.Ioo (0 : ℝ) 1, V' s ≤ α * V s + P * R ^ 2 / (N : ℝ) ^ 4 := by
    intro s hs
    have hVnn : 0 ≤ V s := Finset.sum_nonneg fun W _ => sq_nonneg _
    let M : ℝ := Real.sqrt (V s)
    have hMnn : 0 ≤ M := Real.sqrt_nonneg _
    have he_le (W : WordConfig r D) : ‖e W s‖ ≤ M := by
      have hsq : ‖e W s‖ ^ 2 ≤ V s :=
        Finset.single_le_sum (f := fun W' => ‖e W' s‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ W)
      exact (Real.sqrt_sq (norm_nonneg (e W s))).symm ▸ Real.sqrt_le_sqrt hsq
    have hY_le (W : WordConfig r D) : ‖levyMultiWord W (s • t)‖ ≤ BY :=
      norm_levyMultiWord_le W hB.le (fun c => ⟨(ht c).1.le, (ht c).2⟩) hs.1.le hs.2.le
    have he'_le (W : WordConfig r D) : ‖e' W s‖ ≤ K * M + R / (N : ℝ) ^ 2 := by
      dsimp only [e']
      refine (norm_sum_le _ _).trans ?_
      have hterm (c : Fin r) :
          ‖(t c : ℂ) * (planarSplitGen c (fun W' => e W' s) W +
            (1 / (N : ℂ) ^ 2) * nonPlanarMergeOp c (fun W' => e W' s) W +
            (1 / (N : ℂ) ^ 2) * nonPlanarMergeOp c (fun W' => levyMultiWord W' (s • t)) W)‖ ≤
          t c * ((2 * (D : ℝ) ^ 2 + (D : ℝ)) * M + ((D : ℝ) ^ 2 / 2) * BY / (N : ℝ) ^ 2) := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (ht_nn c)]
        refine mul_le_mul_of_nonneg_left ?_ (ht_nn c)
        have h1 : ‖planarSplitGen c (fun W' => e W' s) W‖ ≤ ((D : ℝ) ^ 2 + (D : ℝ)) * M :=
          norm_planarSplitGen_le c _ W hMnn he_le
        have h2 : ‖(1 / (N : ℂ) ^ 2) * nonPlanarMergeOp c (fun W' => e W' s) W‖ ≤ ((D : ℝ) ^ 2 / 2) * M := by
          rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast]
          have hinv : 1 / (N : ℝ) ^ 2 ≤ 1 := div_le_one_of_le₀ hNsq_ge (by positivity)
          exact (mul_le_mul hinv (norm_nonPlanarMergeOp_le c _ W hMnn he_le) (norm_nonneg _) zero_le_one).trans (by rw [one_mul])
        have h3 : ‖(1 / (N : ℂ) ^ 2) * nonPlanarMergeOp c (fun W' => levyMultiWord W' (s • t)) W‖ ≤
            ((D : ℝ) ^ 2 / 2) * BY / (N : ℝ) ^ 2 := by
          rw [norm_mul, norm_div, norm_one, norm_pow, Complex.norm_natCast, one_div_mul_eq_div]
          exact div_le_div_of_nonneg_right (norm_nonPlanarMergeOp_le c _ W hBY hY_le) (by positivity)
        refine ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans ?_
        have hDsq : (0 : ℝ) ≤ (D : ℝ) ^ 2 * M := by positivity
        linarith
      refine (Finset.sum_le_sum fun c _ => hterm c).trans ?_
      rw [← Finset.sum_mul]
      calc (∑ c : Fin r, t c) * ((2 * (D : ℝ) ^ 2 + (D : ℝ)) * M + (D : ℝ) ^ 2 / 2 * BY / (N : ℝ) ^ 2)
          ≤ S * ((2 * (D : ℝ) ^ 2 + (D : ℝ)) * M + (D : ℝ) ^ 2 / 2 * BY / (N : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_right htsum_le (by positivity)
        _ = K * M + R / (N : ℝ) ^ 2 := by dsimp only [K, R]; ring
    have hpt (W : WordConfig r D) : 2 * (e W s * star (e' W s)).re ≤ 2 * K * M ^ 2 + ‖e W s‖ ^ 2 + R ^ 2 / (N : ℝ) ^ 4 := by
      have hre : (e W s * star (e' W s)).re ≤ ‖e W s‖ * ‖e' W s‖ := by
        calc (e W s * star (e' W s)).re ≤ ‖e W s * star (e' W s)‖ := Complex.re_le_norm _
          _ = ‖e W s‖ * ‖e' W s‖ := by rw [norm_mul, norm_star]
      have hprod : ‖e W s‖ * ‖e' W s‖ ≤ K * M ^ 2 + ‖e W s‖ * (R / (N : ℝ) ^ 2) := by
        have h1 := mul_le_mul_of_nonneg_left (he'_le W) (norm_nonneg (e W s))
        have h2 : ‖e W s‖ * (K * M) ≤ M * (K * M) := mul_le_mul_of_nonneg_right (he_le W) (by positivity)
        linarith [show M * (K * M) = K * M ^ 2 by ring,
          show ‖e W s‖ * (K * M + R / (N : ℝ) ^ 2) = ‖e W s‖ * (K * M) + ‖e W s‖ * (R / (N : ℝ) ^ 2) by ring]
      have ham : 2 * (‖e W s‖ * (R / (N : ℝ) ^ 2)) ≤ ‖e W s‖ ^ 2 + R ^ 2 / (N : ℝ) ^ 4 := by
        have hsq : 0 ≤ (‖e W s‖ - R / (N : ℝ) ^ 2) ^ 2 := sq_nonneg _
        nlinarith [show (R / (N : ℝ) ^ 2) ^ 2 = R ^ 2 / (N : ℝ) ^ 4 by ring]
      linarith
    calc V' s ≤ ∑ W : WordConfig r D, (2 * K * M ^ 2 + ‖e W s‖ ^ 2 + R ^ 2 / (N : ℝ) ^ 4) :=
          Finset.sum_le_sum fun W _ => hpt W
      _ = P * (2 * K * M ^ 2) + V s + P * (R ^ 2 / (N : ℝ) ^ 4) := by
          simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, V, P]
      _ = α * V s + P * R ^ 2 / (N : ℝ) ^ 4 := by
          rw [Real.sq_sqrt hVnn]; ring
  have hgron := gronwall_smooth_bound' hα (by positivity : 0 ≤ P * R ^ 2 / (N : ℝ) ^ 4) hV0 hVc hVd hVineq
  have hsq : ‖e W₀ 1‖ ^ 2 ≤ (Real.sqrt P * R * Real.exp (α / 2) / (N : ℝ) ^ 2) ^ 2 := by
    have h1 : ‖e W₀ 1‖ ^ 2 ≤ V 1 :=
      Finset.single_le_sum (f := fun W' => ‖e W' 1‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ W₀)
    have hrhs : P * R ^ 2 / (N : ℝ) ^ 4 * Real.exp α = (Real.sqrt P * R * Real.exp (α / 2) / (N : ℝ) ^ 2) ^ 2 := by
      rw [div_pow, mul_pow (Real.sqrt P * R) (Real.exp (α / 2)), mul_pow (Real.sqrt P) R,
        Real.sq_sqrt (by positivity : 0 ≤ P), ← Real.exp_nat_mul]
      have h2 : (2 : ℕ) * (α / 2) = α := by push_cast; ring
      rw [h2]; ring
    exact h1.trans (hgron.trans_eq hrhs)
  have h1 := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (by positivity)] at h1
  simpa [e, one_smul] using h1

private lemma abs_exp_sub_one_le {x : ℝ} (hx : 0 ≤ x) : |Real.exp x - 1| ≤ x * Real.exp x := by
  have hge : 1 ≤ Real.exp x := Real.one_le_exp hx
  rw [abs_of_nonneg (sub_nonneg.mpr hge)]
  have h1 : 1 - x ≤ Real.exp (-x) := by linarith [Real.add_one_le_exp (-x)]
  have h2 := mul_le_mul_of_nonneg_right h1 (Real.exp_pos x).le
  rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h2; linarith

private lemma abs_totalWinding_le {r D : ℕ} (c : Fin r) (W : WordConfig r D) :
    |(totalWinding c W : ℝ)| ≤ (D : ℝ) := by
  have hwd (w : FaceWord r) : |(wordWinding c w : ℝ)| ≤ (w.length : ℝ) := by
    induction w with
    | nil => simp [wordWinding]
    | cons s w ih =>
      simp only [wordWinding, List.map_cons, List.sum_cons, Int.cast_add, List.length_cons, Nat.cast_add, Nat.cast_one]
      have hs : |((if s.1 = c then if s.2 = true then (1 : ℤ) else -1 else 0 : ℤ) : ℝ)| ≤ 1 := by
        split_ifs <;> norm_num
      have h1 := (abs_add_le _ _).trans (add_le_add hs ih)
      change |((if s.1 = c then if s.2 = true then (1 : ℤ) else -1 else 0 : ℤ) : ℝ) + (wordWinding c w : ℝ)| ≤ (w.length : ℝ) + 1
      linarith
  have hsum : |(totalWinding c W : ℝ)| ≤ (totalLen W.words : ℝ) := by
    unfold totalWinding; rw [Int.cast_sum]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hwd (W.words[i])).trans ?_)
    have hlen (ws : List (FaceWord r)) : ∑ i : Fin ws.length, (ws[i].length : ℝ) = (totalLen ws : ℝ) := by
      induction ws with
      | nil => simp [totalLen]
      | cons w ws ih =>
        change ∑ i : Fin (ws.length + 1), ((w :: ws)[i].length : ℝ) = ((w.length + totalLen ws : ℕ) : ℝ)
        rw [Fin.sum_univ_succ, Nat.cast_add]
        change (w.length : ℝ) + ∑ i : Fin ws.length, (ws[i].length : ℝ) = (w.length : ℝ) + (totalLen ws : ℝ)
        rw [ih]
    rw [hlen W.words]
  exact hsum.trans (by exact_mod_cast W.len_le)

/-- **Explicit Uniform Compact-Box `O(1 / N²)` Rate for `SU(N)` Multi-Word Expectations (`N ≥ 2`):** -/
theorem suNMultiWordExpect_levy_rate_box (r D : ℕ) {B : ℝ} (hB : 0 < B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {t : Fin r → ℝ}, (∀ c : Fin r, 0 < t c ∧ t c ≤ B) →
      ∀ {N : ℕ}, 2 ≤ N → ∀ W : WordConfig r D,
        ‖suNMultiWordExpect N W t - levyMultiWord W t‖ ≤ C / (N : ℝ) ^ 2 := by
  obtain ⟨Cu, hCu0, hCu⟩ := uNMultiWordExpect_levy_rate_box r D hB
  let S : ℝ := (r : ℝ) * B
  have hS : 0 ≤ S := by positivity
  let BY : ℝ := (levyBound D B) ^ D
  have hBY : 0 ≤ BY := pow_nonneg (le_trans zero_le_one (one_le_levyBound D hB.le)) D
  let E : ℝ := S * (D : ℝ) ^ 2 / 2
  have hE : 0 ≤ E := by dsimp only [E]; positivity
  let C : ℝ := Real.exp E * Cu + E * Real.exp E * BY
  refine ⟨C, add_nonneg (mul_nonneg (Real.exp_pos _).le hCu0) (mul_nonneg (mul_nonneg hE (Real.exp_pos _).le) hBY),
    fun {t} ht {N} h2 W => ?_⟩
  have hN : 1 ≤ N := by omega
  have hNsq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hN)
  have ht_pos : ∀ c : Fin r, 0 < t c := fun c => (ht c).1
  have ht_nn : ∀ c : Fin r, 0 ≤ t c := fun c => (ht c).1.le
  have hbridge := uNMultiWordExpect_eq_exp_mul_suNMultiWordExpect h2 W ht_pos
  set αN : ℝ := ∑ c : Fin r, t c * (totalWinding c W : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)
  have hαN_nn : 0 ≤ αN := Finset.sum_nonneg fun c _ => div_nonneg (mul_nonneg (ht_nn c) (sq_nonneg _)) (by positivity)
  have hαN_le : αN ≤ E / (N : ℝ) ^ 2 := by
    dsimp only [αN, E, S]
    have h1 : ∀ c : Fin r, t c * (totalWinding c W : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2) ≤ B * (D : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2) := fun c => by
      have hw : (totalWinding c W : ℝ) ^ 2 ≤ (D : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_totalWinding_le c W) 2
      exact div_le_div_of_nonneg_right (mul_le_mul (ht c).2 hw (sq_nonneg _) hB.le) (by positivity)
    calc ∑ c : Fin r, t c * (totalWinding c W : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)
        ≤ ∑ _c : Fin r, B * (D : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2) := Finset.sum_le_sum fun c _ => h1 c
      _ = (r : ℝ) * (B * (D : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)) := by simp
      _ = (r : ℝ) * B * (D : ℝ) ^ 2 / 2 / (N : ℝ) ^ 2 := by ring
  have hαN_leE : αN ≤ E := hαN_le.trans (div_le_self hE hNsq)
  have hsu_eq : suNMultiWordExpect N W t = (Real.exp αN : ℂ) * uNMultiWordExpect N W t := by
    have hprod : (∏ c : Fin r, (Real.exp (-t c * (totalWinding c W : ℝ) ^ 2 / (2 * (N : ℝ) ^ 2)) : ℂ)) =
        (Real.exp (-αN) : ℂ) := by
      rw [← Complex.ofReal_prod, ← Real.exp_sum]; congr 2
      dsimp only [αN]; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun c _ => by ring
    rw [hbridge, hprod, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      Complex.ofReal_one, one_mul]
  have hsplit : suNMultiWordExpect N W t - levyMultiWord W t =
      (Real.exp αN : ℂ) * (uNMultiWordExpect N W t - levyMultiWord W t) +
        ((Real.exp αN - 1 : ℝ) : ℂ) * levyMultiWord W t := by
    rw [hsu_eq]; push_cast; ring
  have hY : ‖levyMultiWord W t‖ ≤ BY := by
    have h1 := norm_levyMultiWord_le W hB.le (fun c => ⟨(ht c).1.le, (ht c).2⟩) zero_le_one le_rfl
    rwa [one_smul] at h1
  rw [hsplit]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    norm_mul, Complex.norm_real, Real.norm_eq_abs]
  have hterm1 : Real.exp αN * ‖uNMultiWordExpect N W t - levyMultiWord W t‖ ≤ Real.exp E * (Cu / (N : ℝ) ^ 2) :=
    mul_le_mul (Real.exp_le_exp.mpr hαN_leE) (hCu ht hN W) (norm_nonneg _) (Real.exp_pos _).le
  have hterm2 : |Real.exp αN - 1| * ‖levyMultiWord W t‖ ≤ (E / (N : ℝ) ^ 2 * Real.exp E) * BY :=
    mul_le_mul ((abs_exp_sub_one_le hαN_nn).trans (mul_le_mul hαN_le (Real.exp_le_exp.mpr hαN_leE) (Real.exp_pos _).le (by positivity)))
      hY (norm_nonneg _) (by positivity)
  calc Real.exp αN * ‖uNMultiWordExpect N W t - levyMultiWord W t‖ + |Real.exp αN - 1| * ‖levyMultiWord W t‖
      ≤ Real.exp E * (Cu / (N : ℝ) ^ 2) + (E / (N : ℝ) ^ 2 * Real.exp E) * BY := add_le_add hterm1 hterm2
    _ = C / (N : ℝ) ^ 2 := by dsimp only [C]; ring

/-! ### 3. All-Tuple Large-`N` Factorization and `O(1 / N²)` Two-Loop Covariance Decay -/

/-- **All-Tuple `U(N)` Large-`N` Convergence & Multi-Trace Factorization:**
for every finite list of closed planar loops `ws` and positive face areas `t`,
`uNMultiWordExpect N (configOfList ws) t → ∏_{w ∈ ws} Φ(w; t)` as `N → ∞`. -/
theorem tendsto_uN_multiLoop_factorization {r : ℕ} (ws : List (FaceWord r))
    {t : Fin r → ℝ} (ht : ∀ c : Fin r, 0 < t c) :
    Tendsto (fun N : ℕ => uNMultiWordExpect N (configOfList ws) t) atTop
      (nhds ((ws.map fun w => (levyMasterField w t : ℂ)).prod)) := by
  let B : ℝ := (∑ c : Fin r, t c) + 1
  have hB : 0 < B := by have : 0 ≤ ∑ c : Fin r, t c := Finset.sum_nonneg fun c _ => (ht c).le; linarith
  have htB : ∀ c : Fin r, 0 < t c ∧ t c ≤ B := fun c =>
    ⟨ht c, (Finset.single_le_sum (fun i _ => (ht i).le) (Finset.mem_univ c)).trans (by dsimp only [B]; linarith)⟩
  obtain ⟨C, hC0, hC⟩ := uNMultiWordExpect_levy_rate_box r (totalLen ws) hB
  rw [← levyMultiWord_configOfList ws t]
  exact tendsto_of_inv_sq_rate hC0 (N₀ := 1) fun N hN => hC htB hN (configOfList ws)

/-- **All-Tuple `SU(N)` Large-`N` Convergence & Multi-Trace Factorization:**
for every finite list of closed planar loops `ws` and positive face areas `t`,
`suNMultiWordExpect N (configOfList ws) t → ∏_{w ∈ ws} Φ(w; t)` as `N → ∞`. -/
theorem tendsto_suN_multiLoop_factorization {r : ℕ} (ws : List (FaceWord r))
    {t : Fin r → ℝ} (ht : ∀ c : Fin r, 0 < t c) :
    Tendsto (fun N : ℕ => suNMultiWordExpect N (configOfList ws) t) atTop
      (nhds ((ws.map fun w => (levyMasterField w t : ℂ)).prod)) := by
  let B : ℝ := (∑ c : Fin r, t c) + 1
  have hB : 0 < B := by have : 0 ≤ ∑ c : Fin r, t c := Finset.sum_nonneg fun c _ => (ht c).le; linarith
  have htB : ∀ c : Fin r, 0 < t c ∧ t c ≤ B := fun c =>
    ⟨ht c, (Finset.single_le_sum (fun i _ => (ht i).le) (Finset.mem_univ c)).trans (by dsimp only [B]; linarith)⟩
  obtain ⟨C, hC0, hC⟩ := suNMultiWordExpect_levy_rate_box r (totalLen ws) hB
  rw [← levyMultiWord_configOfList ws t]
  exact tendsto_of_inv_sq_rate hC0 (N₀ := 2) fun N h2 => hC htB h2 (configOfList ws)

/-- **Explicit `O(1 / N²)` Two-Loop Covariance Vanishing (`U(N)`):** -/
theorem uN_twoLoop_cov_rate {r : ℕ} (w₁ w₂ : FaceWord r) {t : Fin r → ℝ} (ht : ∀ c : Fin r, 0 < t c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 1 ≤ N →
      ‖uNMultiWordExpect N (pairWordConfig w₁ w₂) t -
        uNMultiWordExpect N (singleWordConfig w₁) t * uNMultiWordExpect N (singleWordConfig w₂) t‖ ≤
        C / (N : ℝ) ^ 2 := by
  let B : ℝ := (∑ c : Fin r, t c) + 1
  have hB : 0 < B := by have : 0 ≤ ∑ c : Fin r, t c := Finset.sum_nonneg fun c _ => (ht c).le; linarith
  have htB : ∀ c : Fin r, 0 < t c ∧ t c ≤ B := fun c =>
    ⟨ht c, (Finset.single_le_sum (fun i _ => (ht i).le) (Finset.mem_univ c)).trans (by dsimp only [B]; linarith)⟩
  obtain ⟨C₁₂, hC₁₂0, hC₁₂⟩ := uNMultiWordExpect_levy_rate_box r (w₁.length + w₂.length) hB
  obtain ⟨C₁, hC₁0, hC₁⟩ := uNMultiWordExpect_levy_rate_box r w₁.length hB
  obtain ⟨C₂, hC₂0, hC₂⟩ := uNMultiWordExpect_levy_rate_box r w₂.length hB
  let Φ₁ : ℂ := levyMultiWord (singleWordConfig w₁) t
  let Φ₂ : ℂ := levyMultiWord (singleWordConfig w₂) t
  have hpair : levyMultiWord (pairWordConfig w₁ w₂) t = Φ₁ * Φ₂ := by
    dsimp only [Φ₁, Φ₂]; rw [levyMultiWord_pairWordConfig, levyMultiWord_singleWordConfig, levyMultiWord_singleWordConfig]
  refine ⟨C₁₂ + C₁ * (‖Φ₂‖ + C₂) + ‖Φ₁‖ * C₂, by positivity, fun {N} hN => ?_⟩
  have hNsq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hN)
  set e₁ := uNMultiWordExpect N (singleWordConfig w₁) t
  set e₂ := uNMultiWordExpect N (singleWordConfig w₂) t
  have he₂_bd : ‖e₂‖ ≤ ‖Φ₂‖ + C₂ := by
    have h := hC₂ htB hN (singleWordConfig w₂)
    have htri : ‖e₂‖ - ‖Φ₂‖ ≤ ‖e₂ - Φ₂‖ := norm_sub_norm_le _ _
    linarith [div_le_self hC₂0 hNsq]
  have hid : uNMultiWordExpect N (pairWordConfig w₁ w₂) t - e₁ * e₂ =
      (uNMultiWordExpect N (pairWordConfig w₁ w₂) t - Φ₁ * Φ₂) - (e₁ - Φ₁) * e₂ - Φ₁ * (e₂ - Φ₂) := by ring
  rw [hid]
  have h1 := hC₁₂ htB hN (pairWordConfig w₁ w₂); rw [hpair] at h1
  have h2 := hC₁ htB hN (singleWordConfig w₁)
  have h3 := hC₂ htB hN (singleWordConfig w₂)
  calc ‖(uNMultiWordExpect N (pairWordConfig w₁ w₂) t - Φ₁ * Φ₂) - (e₁ - Φ₁) * e₂ - Φ₁ * (e₂ - Φ₂)‖
      ≤ ‖uNMultiWordExpect N (pairWordConfig w₁ w₂) t - Φ₁ * Φ₂‖ + ‖(e₁ - Φ₁) * e₂‖ + ‖Φ₁ * (e₂ - Φ₂)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ = ‖uNMultiWordExpect N (pairWordConfig w₁ w₂) t - Φ₁ * Φ₂‖ + ‖e₁ - Φ₁‖ * ‖e₂‖ + ‖Φ₁‖ * ‖e₂ - Φ₂‖ := by
        rw [norm_mul, norm_mul]
    _ ≤ C₁₂ / (N : ℝ) ^ 2 + (C₁ / (N : ℝ) ^ 2) * (‖Φ₂‖ + C₂) + ‖Φ₁‖ * (C₂ / (N : ℝ) ^ 2) :=
        add_le_add (add_le_add h1 (mul_le_mul h2 he₂_bd (norm_nonneg _) (by positivity)))
          (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
    _ = (C₁₂ + C₁ * (‖Φ₂‖ + C₂) + ‖Φ₁‖ * C₂) / (N : ℝ) ^ 2 := by ring

/-- **Explicit `O(1 / N²)` Two-Loop Covariance Vanishing (`SU(N)`, `N ≥ 2`):** -/
theorem suN_twoLoop_cov_rate {r : ℕ} (w₁ w₂ : FaceWord r) {t : Fin r → ℝ} (ht : ∀ c : Fin r, 0 < t c) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {N : ℕ}, 2 ≤ N →
      ‖suNMultiWordExpect N (pairWordConfig w₁ w₂) t -
        suNMultiWordExpect N (singleWordConfig w₁) t * suNMultiWordExpect N (singleWordConfig w₂) t‖ ≤
        C / (N : ℝ) ^ 2 := by
  let B : ℝ := (∑ c : Fin r, t c) + 1
  have hB : 0 < B := by have : 0 ≤ ∑ c : Fin r, t c := Finset.sum_nonneg fun c _ => (ht c).le; linarith
  have htB : ∀ c : Fin r, 0 < t c ∧ t c ≤ B := fun c =>
    ⟨ht c, (Finset.single_le_sum (fun i _ => (ht i).le) (Finset.mem_univ c)).trans (by dsimp only [B]; linarith)⟩
  obtain ⟨C₁₂, hC₁₂0, hC₁₂⟩ := suNMultiWordExpect_levy_rate_box r (w₁.length + w₂.length) hB
  obtain ⟨C₁, hC₁0, hC₁⟩ := suNMultiWordExpect_levy_rate_box r w₁.length hB
  obtain ⟨C₂, hC₂0, hC₂⟩ := suNMultiWordExpect_levy_rate_box r w₂.length hB
  let Φ₁ : ℂ := levyMultiWord (singleWordConfig w₁) t
  let Φ₂ : ℂ := levyMultiWord (singleWordConfig w₂) t
  have hpair : levyMultiWord (pairWordConfig w₁ w₂) t = Φ₁ * Φ₂ := by
    dsimp only [Φ₁, Φ₂]; rw [levyMultiWord_pairWordConfig, levyMultiWord_singleWordConfig, levyMultiWord_singleWordConfig]
  refine ⟨C₁₂ + C₁ * (‖Φ₂‖ + C₂) + ‖Φ₁‖ * C₂, by positivity, fun {N} h2 => ?_⟩
  have hNsq : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast (show 1 ≤ N by omega))
  set e₁ := suNMultiWordExpect N (singleWordConfig w₁) t
  set e₂ := suNMultiWordExpect N (singleWordConfig w₂) t
  have he₂_bd : ‖e₂‖ ≤ ‖Φ₂‖ + C₂ := by
    have h := hC₂ htB h2 (singleWordConfig w₂)
    have htri : ‖e₂‖ - ‖Φ₂‖ ≤ ‖e₂ - Φ₂‖ := norm_sub_norm_le _ _
    linarith [div_le_self hC₂0 hNsq]
  have hid : suNMultiWordExpect N (pairWordConfig w₁ w₂) t - e₁ * e₂ =
      (suNMultiWordExpect N (pairWordConfig w₁ w₂) t - Φ₁ * Φ₂) - (e₁ - Φ₁) * e₂ - Φ₁ * (e₂ - Φ₂) := by ring
  rw [hid]
  have h1 := hC₁₂ htB h2 (pairWordConfig w₁ w₂); rw [hpair] at h1
  have h2' := hC₁ htB h2 (singleWordConfig w₁)
  have h3 := hC₂ htB h2 (singleWordConfig w₂)
  calc ‖(suNMultiWordExpect N (pairWordConfig w₁ w₂) t - Φ₁ * Φ₂) - (e₁ - Φ₁) * e₂ - Φ₁ * (e₂ - Φ₂)‖
      ≤ ‖suNMultiWordExpect N (pairWordConfig w₁ w₂) t - Φ₁ * Φ₂‖ + ‖(e₁ - Φ₁) * e₂‖ + ‖Φ₁ * (e₂ - Φ₂)‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ = ‖suNMultiWordExpect N (pairWordConfig w₁ w₂) t - Φ₁ * Φ₂‖ + ‖e₁ - Φ₁‖ * ‖e₂‖ + ‖Φ₁‖ * ‖e₂ - Φ₂‖ := by
        rw [norm_mul, norm_mul]
    _ ≤ C₁₂ / (N : ℝ) ^ 2 + (C₁ / (N : ℝ) ^ 2) * (‖Φ₂‖ + C₂) + ‖Φ₁‖ * (C₂ / (N : ℝ) ^ 2) :=
        add_le_add (add_le_add h1 (mul_le_mul h2' he₂_bd (norm_nonneg _) (by positivity)))
          (mul_le_mul_of_nonneg_left h3 (norm_nonneg _))
    _ = (C₁₂ + C₁ * (‖Φ₂‖ + C₂) + ‖Φ₁‖ * C₂) / (N : ℝ) ^ 2 := by ring

end
end SymmetryPhysics.YangMills2D.LevyMasterField
