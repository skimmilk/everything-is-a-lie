/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D.UrsellCluster4D

/-!
# Unconditional Araki–Hepp–Ruelle `n`-Point Truncated Cluster Decay

Proves `araki_hepp_ruelle_truncated_cluster` unconditionally from `StandardWightmanField4D`,
`StrictPureStarOpSpacelikeComm`, `HasMassGap m` (`m > 0`), and `HasUniqueVacuum`: for every `|S| ≥ 2`,
time-slab width `R_t ≥ 0`, and decay order `N : ℕ`,
`‖truncatedExpect F b α h x S‖ ≤ C * (1 + spatialDiam S x)⁻¹ ^ N`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace ENNReal

noncomputable section

/-! ### Section 4: Unconditional Araki–Hepp–Ruelle Truncated Cluster Decay Theorem -/

/-- Diameter-only polynomial bound for `subsetWordExpect` and `truncatedExpect`. -/
lemma subsetWordExpect_and_truncatedExpect_poly_bound {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {k : ℕ} (b : Fin k → Bool) (α : Fin k → Fin d)
    (h : Fin k → TestFn4D) (S : Finset (Fin k)) :
    ∃ (C : ℝ) (deg : ℕ), 0 ≤ C ∧ ∀ (x : Fin k → Momentum) {D : ℝ}, 0 ≤ D →
      (∀ i ∈ S, ∀ j ∈ S, ‖x i - x j‖ ≤ D) →
      ‖subsetWordExpect F.toPureWightmanField4D b α h x S‖ ≤ C * (1 + D) ^ deg ∧
      ‖truncatedExpect F.toPureWightmanField4D b α h x S‖ ≤ C * (1 + D) ^ deg := by
  have hW_poly : ∀ U : Finset (Fin k), ∃ (C : ℝ) (deg : ℕ), 0 ≤ C ∧ ∀ (x : Fin k → Momentum) {D : ℝ},
      0 ≤ D → (∀ i ∈ U, ∀ j ∈ U, ‖x i - x j‖ ≤ D) →
      ‖subsetWordExpect F.toPureWightmanField4D b α h x U‖ ≤ C * (1 + D) ^ deg := fun U => by
    let idx := subsetList U
    let eU : Fin idx.length → Fin k := fun i => idx.get i
    obtain ⟨deg, hdeg⟩ := evalPureStarWord_diameter_and_cutoff_bounds F
      (fun i => b (eU i)) (fun i => α (eU i)) (fun i => h (eU i))
    obtain ⟨C, hC_nn, hbd⟩ := hdeg 0
    refine ⟨C, deg, hC_nn, fun x {D} hD hdiam => ?_⟩
    have hofFn : (idx.map fun j => (b j, α j, poincareTestAct (poincareTrans (x j)) (h j))) =
        List.ofFn fun i : Fin idx.length => (b (eU i), α (eU i), poincareTestAct (poincareTrans (x (eU i))) (h (eU i))) :=
      List.ext_getElem (by simp) fun i h1 h2 => by simp [eU]
    have hmem (i : Fin idx.length) : eU i ∈ U :=
      of_decide_eq_true (List.mem_filter.mp (List.get_mem idx i)).2
    have h1 := (hbd (fun i => x (eU i)) (r := 3) (by norm_num) hD le_rfl (fun i j => hdiam _ (hmem i) _ (hmem j))).1
    unfold subsetWordExpect wordVacExpect
    rw [hofFn]
    exact ((norm_inner_le_norm _ _).trans_eq (by rw [F.Ω_norm, one_mul])).trans h1
  induction hcard : S.card using Nat.strong_induction_on generalizing S with
  | _ n ih =>
    obtain ⟨Cw, dw, hCw_nn, hCw⟩ := hW_poly S
    by_cases hS : S.Nonempty
    · let T := S.powerset.filter fun I => S.min' hS ∈ I ∧ I ≠ S
      have hterm_bd (I : Finset (Fin k)) (hI : I ∈ T) :
          ∃ (C : ℝ) (deg : ℕ), 0 ≤ C ∧ ∀ (x : Fin k → Momentum) {D : ℝ}, 0 ≤ D →
            (∀ i ∈ S, ∀ j ∈ S, ‖x i - x j‖ ≤ D) →
            ‖truncatedExpect F.toPureWightmanField4D b α h x I *
             subsetWordExpect F.toPureWightmanField4D b α h x (S \ I)‖ ≤ C * (1 + D) ^ deg := by
        have hIsub : I ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hI).1
        have hIne : I ≠ S := (Finset.mem_filter.mp hI).2.2
        have hlt : I.card < n := by rw [← hcard]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hIsub, hIne⟩)
        obtain ⟨C1, d1, hC1_nn, h1⟩ := ih I.card hlt I rfl
        obtain ⟨C2, d2, hC2_nn, h2⟩ := hW_poly (S \ I)
        refine ⟨C1 * C2, d1 + d2, by positivity, fun x {D} hD hdiam => ?_⟩
        rw [norm_mul, pow_add]
        calc _ ≤ (C1 * (1 + D) ^ d1) * (C2 * (1 + D) ^ d2) :=
              mul_le_mul (h1 x hD (fun i hi j hj => hdiam i (hIsub hi) j (hIsub hj))).2
                (h2 x hD (fun i hi j hj => hdiam i (Finset.sdiff_subset hi) j (Finset.sdiff_subset hj)))
                (norm_nonneg _) (by positivity)
          _ = C1 * C2 * ((1 + D) ^ d1 * (1 + D) ^ d2) := by ring
      choose Ci di hCi_nn hCi using fun I : T => hterm_bd I.1 I.2
      let deg : ℕ := max dw (T.attach.sup di)
      let C_sum : ℝ := ∑ I ∈ T.attach, Ci I
      refine ⟨Cw + C_sum, deg, add_nonneg hCw_nn (Finset.sum_nonneg fun I _ => hCi_nn I), fun x {D} hD hdiam => ?_⟩
      have h1D : (1 : ℝ) ≤ 1 + D := by linarith
      have hW_S : ‖subsetWordExpect F.toPureWightmanField4D b α h x S‖ ≤ Cw * (1 + D) ^ deg :=
        (hCw x hD hdiam).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1D (le_max_left _ _)) hCw_nn)
      refine ⟨hW_S.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (Finset.sum_nonneg fun I _ => hCi_nn I)) (by positivity)), ?_⟩
      rw [truncatedExpect_nonempty F.toPureWightmanField4D b α h x hS]
      have hsum_bd : ‖∑ I ∈ T, truncatedExpect F.toPureWightmanField4D b α h x I *
            subsetWordExpect F.toPureWightmanField4D b α h x (S \ I)‖ ≤ C_sum * (1 + D) ^ deg := by
        rw [← Finset.sum_attach T]
        refine (norm_sum_le _ _).trans ?_
        calc ∑ I ∈ T.attach, ‖truncatedExpect F.toPureWightmanField4D b α h x I.1 *
                subsetWordExpect F.toPureWightmanField4D b α h x (S \ I.1)‖
            ≤ ∑ I ∈ T.attach, Ci I * (1 + D) ^ deg := Finset.sum_le_sum fun I _ =>
              (hCi I x hD hdiam).trans (mul_le_mul_of_nonneg_left
                (pow_le_pow_right₀ h1D (le_trans (Finset.le_sup (Finset.mem_attach T I)) (le_max_right _ _))) (hCi_nn I))
          _ = C_sum * (1 + D) ^ deg := (Finset.sum_mul _ _ _).symm
      calc ‖subsetWordExpect F.toPureWightmanField4D b α h x S -
              ∑ I ∈ T, truncatedExpect F.toPureWightmanField4D b α h x I *
                subsetWordExpect F.toPureWightmanField4D b α h x (S \ I)‖
          ≤ Cw * (1 + D) ^ deg + C_sum * (1 + D) ^ deg := (norm_sub_le _ _).trans (add_le_add hW_S hsum_bd)
        _ = (Cw + C_sum) * (1 + D) ^ deg := by ring
    · have hSe : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS
      subst hSe
      refine ⟨Cw, dw, hCw_nn, fun x {D} hD hdiam => ⟨hCw x hD hdiam, by rw [truncatedExpect_empty, norm_zero]; positivity⟩⟩

/-- **Unconditional Araki–Hepp–Ruelle `n`-Point Truncated Cluster Decay Theorem:**
In any 4D local bosonic Wightman theory (`StandardWightmanField4D` + `StrictPureStarOpSpacelikeComm`)
with a spectral mass gap `m > 0` (`HasMassGap`) and unique vacuum (`HasUniqueVacuum`), for every
`k`-point word, every subset `S : Finset (Fin k)` with `2 ≤ S.card`, every time-slab width
`R_t ≥ 0`, and every decay order `N : ℕ`, there exists `C ≥ 0` such that for all `x : Fin k →
Momentum` with `|x i 0 - x j 0| ≤ R_t` on `S`,
`‖truncatedExpect F b α h x S‖ ≤ C * (1 + spatialDiam S x)⁻¹ ^ N`. -/
theorem araki_hepp_ruelle_truncated_cluster {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hcomm : StrictPureStarOpSpacelikeComm F.toPureWightmanField4D)
    {m : ℝ} (hm : 0 < m) (hgap : HasMassGap F.U F.U_trans_cont m) (hvac : HasUniqueVacuum F)
    {k : ℕ} (b : Fin k → Bool) (α : Fin k → Fin d) (h : Fin k → TestFn4D)
    {R_t : ℝ} (hRt : 0 ≤ R_t) (S : Finset (Fin k)) (hcard : 2 ≤ S.card) (N : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Fin k → Momentum),
      (∀ i ∈ S, ∀ j ∈ S, |x i 0 - x j 0| ≤ R_t) →
      ‖truncatedExpect F.toPureWightmanField4D b α h x S‖ ≤ C * (1 + spatialDiam S x)⁻¹ ^ N := by
  classical
  -- Helper: twoCluster_interleaved_rapid_decay applied to any subset U ⊆ S and sub-mask S₁
  have hΔ_bd (U S₁ : Finset (Fin k)) :
      ∃ deg : ℕ, ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Fin k → Momentum) {D d_sep : ℝ}, 0 ≤ D → 0 ≤ d_sep →
        (∀ i ∈ U, ∀ j ∈ U, ‖x i - x j‖ ≤ D) →
        (∀ i ∈ U, ∀ j ∈ U, |x i 0 - x j 0| ≤ R_t) →
        (∀ i ∈ U ∩ S₁, ∀ j ∈ U \ S₁, d_sep ≤ ‖spatialVec (x i - x j)‖) →
        ‖subsetWordExpect F.toPureWightmanField4D b α h x U -
          subsetWordExpect F.toPureWightmanField4D b α h x (U ∩ S₁) *
          subsetWordExpect F.toPureWightmanField4D b α h x (U \ S₁)‖ ≤
          C * (1 + D) ^ deg * (1 + d_sep)⁻¹ ^ M := by
    let idx := subsetList U
    let eU : Fin idx.length → Fin k := fun i => idx.get i
    let maskU : Fin idx.length → Bool := fun i => decide (eU i ∈ S₁)
    obtain ⟨deg, hbd_M⟩ := twoCluster_interleaved_rapid_decay F hcomm hm hgap hvac
      (fun i => b (eU i)) (fun i => α (eU i)) (fun i => h (eU i)) maskU hRt
    refine ⟨deg, fun M => ?_⟩
    obtain ⟨C, hC_nn, hbd⟩ := hbd_M M
    refine ⟨C, hC_nn, fun x {D d_sep} hD hd_sep hdiam htime hsep => ?_⟩
    have hmem (i : Fin idx.length) : eU i ∈ U :=
      of_decide_eq_true (List.mem_filter.mp (List.get_mem idx i)).2
    have hsub_all : subsetWordExpect F.toPureWightmanField4D b α h x U =
        wordVacExpect F.toPureWightmanField4D
          (List.ofFn fun i : Fin idx.length => (b (eU i), α (eU i), poincareTestAct (poincareTrans (x (eU i))) (h (eU i)))) := by
      unfold subsetWordExpect; congr 1
      exact List.ext_getElem (by simp [idx]) fun i h1 h2 => by simp [eU, idx]
    have hfilter_eq (P : Fin k → Bool) :
        ((List.finRange idx.length).filter (fun i => P (eU i))).map eU = idx.filter P := by
      have hmap_fr : (List.finRange idx.length).map eU = idx :=
        List.ext_getElem (by simp) fun i h1 h2 => by simp [eU]
      calc ((List.finRange idx.length).filter (fun i => P (eU i))).map eU
          = ((List.finRange idx.length).map eU).filter P := (List.filter_map (f := eU) (p := P)).symm
        _ = idx.filter P := by rw [hmap_fr]
    have hsub_T : subsetWordExpect F.toPureWightmanField4D b α h x (U ∩ S₁) =
        wordVacExpect F.toPureWightmanField4D
          (((List.finRange idx.length).filter fun i => maskU i).map fun i =>
            (b (eU i), α (eU i), poincareTestAct (poincareTrans (x (eU i))) (h (eU i)))) := by
      unfold subsetWordExpect; congr 1
      have hlist : subsetList (U ∩ S₁) = idx.filter (fun j => decide (j ∈ S₁)) := by
        dsimp only [idx]; unfold subsetList; rw [List.filter_filter]
        refine List.filter_congr fun j _ => by simp [Bool.and_comm]
      rw [hlist, ← hfilter_eq (fun j => decide (j ∈ S₁)), List.map_map]; rfl
    have hsub_F : subsetWordExpect F.toPureWightmanField4D b α h x (U \ S₁) =
        wordVacExpect F.toPureWightmanField4D
          (((List.finRange idx.length).filter fun i => !maskU i).map fun i =>
            (b (eU i), α (eU i), poincareTestAct (poincareTrans (x (eU i))) (h (eU i)))) := by
      unfold subsetWordExpect; congr 1
      have hlist : subsetList (U \ S₁) = idx.filter (fun j => !decide (j ∈ S₁)) := by
        dsimp only [idx]; unfold subsetList; rw [List.filter_filter]
        refine List.filter_congr fun j _ => by simp [Bool.and_comm]
      rw [hlist, ← hfilter_eq (fun j => !decide (j ∈ S₁)), List.map_map]; rfl
    rw [hsub_all, hsub_T, hsub_F]
    exact hbd (fun i => x (eU i)) hD hd_sep (fun i j => hdiam _ (hmem i) _ (hmem j))
      (fun i j => htime _ (hmem i) _ (hmem j)) fun i j hi hj =>
        hsep _ (Finset.mem_inter.mpr ⟨hmem i, of_decide_eq_true hi⟩)
          _ (Finset.mem_sdiff.mpr ⟨hmem j, of_decide_eq_false (by simpa [maskU] using hj)⟩)
  -- Strong induction on S.card ≥ 2 (for all N simultaneously)
  suffices hmain : ∀ n : ℕ, ∀ S : Finset (Fin k), S.card = n → 2 ≤ n → ∀ N : ℕ,
      ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Fin k → Momentum),
        (∀ i ∈ S, ∀ j ∈ S, |x i 0 - x j 0| ≤ R_t) →
        ‖truncatedExpect F.toPureWightmanField4D b α h x S‖ ≤ C * (1 + spatialDiam S x)⁻¹ ^ N from
    hmain S.card S rfl hcard N
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro S hcard h2 N
    have hS : S.Nonempty := Finset.card_pos.mp (by omega)
    let K_t : ℝ := R_t + 1
    have hKt_ge1 : (1 : ℝ) ≤ K_t := by dsimp only [K_t]; linarith
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
    have hdiam_4d (x : Fin k → Momentum) (htime : ∀ i ∈ S, ∀ j ∈ S, |x i 0 - x j 0| ≤ R_t)
        {i j : Fin k} (hi : i ∈ S) (hj : j ∈ S) : ‖x i - x j‖ ≤ R_t + spatialDiam S x := by
      rw [pi_norm_le_iff_of_nonneg (add_nonneg hRt (spatialDiam_nonneg S x))]
      intro μ; fin_cases μ
      · change |x i 0 - x j 0| ≤ R_t + spatialDiam S x
        linarith [htime i hi j hj, spatialDiam_nonneg S x]
      · have h : |x i 1 - x j 1| ≤ spatialDiam S x :=
          (show |x i 1 - x j 1| ≤ ‖spatialVec (x i - x j)‖ by
            simpa [spatialVec, Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (spatialVec (x i - x j)) 0).trans
            (norm_spatialVec_sub_le_spatialDiam x hi hj)
        change |x i 1 - x j 1| ≤ R_t + spatialDiam S x; linarith
      · have h : |x i 2 - x j 2| ≤ spatialDiam S x :=
          (show |x i 2 - x j 2| ≤ ‖spatialVec (x i - x j)‖ by
            simpa [spatialVec, Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (spatialVec (x i - x j)) 1).trans
            (norm_spatialVec_sub_le_spatialDiam x hi hj)
        change |x i 2 - x j 2| ≤ R_t + spatialDiam S x; linarith
      · have h : |x i 3 - x j 3| ≤ spatialDiam S x :=
          (show |x i 3 - x j 3| ≤ ‖spatialVec (x i - x j)‖ by
            simpa [spatialVec, Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (spatialVec (x i - x j)) 2).trans
            (norm_spatialVec_sub_le_spatialDiam x hi hj)
        change |x i 3 - x j 3| ≤ R_t + spatialDiam S x; linarith
    have h1D_le (x : Fin k → Momentum) : 1 + (R_t + spatialDiam S x) ≤ K_t * (1 + spatialDiam S x) := by
      dsimp only [K_t]; nlinarith [spatialDiam_nonneg S x]
    have hsep_inv (x : Fin k → Momentum) (M : ℕ) :
        (1 + spatialDiam S x / (n : ℝ))⁻¹ ^ M ≤ (n : ℝ) ^ M * (1 + spatialDiam S x)⁻¹ ^ M := by
      have hD_nn := spatialDiam_nonneg S x
      rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ M
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have h1 : (n : ℝ) * (1 + spatialDiam S x / (n : ℝ)) = (n : ℝ) + spatialDiam S x := by
        field_simp [hn_pos.ne']
      linarith
    let Bip := { p : Finset (Fin k) × Finset (Fin k) //
      p.1.Nonempty ∧ p.2.Nonempty ∧ Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = S ∧ S.min' hS ∈ p.1 }
    have hbip_bd (p : Bip) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Fin k → Momentum),
        (∀ i ∈ S, ∀ j ∈ S, |x i 0 - x j 0| ≤ R_t) →
        (∀ i ∈ p.1.1, ∀ j ∈ p.1.2, spatialDiam S x / (n : ℝ) ≤ ‖spatialVec (x i - x j)‖) →
        ‖truncatedExpect F.toPureWightmanField4D b α h x S‖ ≤ C * (1 + spatialDiam S x)⁻¹ ^ N := by
      rcases p with ⟨⟨S₁, S₂⟩, hS₁, hS₂, hdisj, hunion, hmin⟩
      have hS₁_sub : S₁ ⊆ S := hunion ▸ Finset.subset_union_left
      have hS₂_sub : S₂ ⊆ S := hunion ▸ Finset.subset_union_right
      have hSdiff_eq (U : Finset (Fin k)) (hU : U ⊆ S) : U \ S₁ = U ∩ S₂ := by
        ext y; simp only [Finset.mem_sdiff, Finset.mem_inter]
        refine ⟨fun ⟨hyU, hy1⟩ => ⟨hyU, (Finset.mem_union.mp (hunion ▸ hU hyU)).resolve_left hy1⟩,
          fun ⟨hyU, hy2⟩ => ⟨hyU, fun hy1 => Finset.disjoint_left.mp hdisj hy1 hy2⟩⟩
      have hΔ_decay (U : Finset (Fin k)) (hU : U ⊆ S) (d_extra : ℕ) :
          ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Fin k → Momentum),
            (∀ i ∈ S, ∀ j ∈ S, |x i 0 - x j 0| ≤ R_t) →
            (∀ i ∈ S₁, ∀ j ∈ S₂, spatialDiam S x / (n : ℝ) ≤ ‖spatialVec (x i - x j)‖) →
            ‖subsetWordExpect F.toPureWightmanField4D b α h x U -
              subsetWordExpect F.toPureWightmanField4D b α h x (U ∩ S₁) *
              subsetWordExpect F.toPureWightmanField4D b α h x (U ∩ S₂)‖ ≤
              C * (1 + spatialDiam S x)⁻¹ ^ (N + d_extra) := by
        obtain ⟨deg_U, hbd_M⟩ := hΔ_bd U S₁
        obtain ⟨C_U, hCU_nn, hCU⟩ := hbd_M (N + d_extra + deg_U)
        refine ⟨C_U * K_t ^ deg_U * (n : ℝ) ^ (N + d_extra + deg_U), by positivity, fun x htime hsep => ?_⟩
        rw [← hSdiff_eq U hU]
        have h1 := hCU x (D := R_t + spatialDiam S x) (d_sep := spatialDiam S x / (n : ℝ))
          (add_nonneg hRt (spatialDiam_nonneg S x)) (div_nonneg (spatialDiam_nonneg S x) hn_pos.le)
          (fun i hi j hj => hdiam_4d x htime (hU hi) (hU hj))
          (fun i hi j hj => htime i (hU hi) j (hU hj))
          (fun i hi j hj => by
            rw [hSdiff_eq U hU] at hj
            exact hsep i (Finset.mem_inter.mp hi).2 j (Finset.mem_inter.mp hj).2)
        have hD_nn := spatialDiam_nonneg S x
        have hpos1 : 0 < 1 + spatialDiam S x := by linarith
        calc _ ≤ C_U * (1 + (R_t + spatialDiam S x)) ^ deg_U * (1 + spatialDiam S x / (n : ℝ))⁻¹ ^ (N + d_extra + deg_U) := h1
          _ ≤ C_U * (K_t * (1 + spatialDiam S x)) ^ deg_U * ((n : ℝ) ^ (N + d_extra + deg_U) * (1 + spatialDiam S x)⁻¹ ^ (N + d_extra + deg_U)) :=
              mul_le_mul (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (h1D_le x) _) hCU_nn)
                (hsep_inv x _) (by positivity) (by positivity)
          _ = C_U * K_t ^ deg_U * (n : ℝ) ^ (N + d_extra + deg_U) *
                (((1 + spatialDiam S x) * (1 + spatialDiam S x)⁻¹) ^ deg_U * (1 + spatialDiam S x)⁻¹ ^ (N + d_extra)) := by
              rw [mul_pow, pow_add, mul_pow]; ring
          _ = C_U * K_t ^ deg_U * (n : ℝ) ^ (N + d_extra + deg_U) * (1 + spatialDiam S x)⁻¹ ^ (N + d_extra) := by
              rw [mul_inv_cancel₀ hpos1.ne', one_pow, one_mul]
      -- Term 1: Δ S
      obtain ⟨C1, hC1_nn, hC1⟩ := hΔ_decay S Finset.Subset.rfl 0
      -- Term 2: Class A sum over I ∈ T_A := S₁.powerset.filter (S.min' hS ∈ ·)
      let T_A := S₁.powerset.filter fun I => S.min' hS ∈ I
      have htermA (I : T_A) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Fin k → Momentum),
          (∀ i ∈ S, ∀ j ∈ S, |x i 0 - x j 0| ≤ R_t) →
          (∀ i ∈ S₁, ∀ j ∈ S₂, spatialDiam S x / (n : ℝ) ≤ ‖spatialVec (x i - x j)‖) →
          ‖truncatedExpect F.toPureWightmanField4D b α h x I.1 *
            (subsetWordExpect F.toPureWightmanField4D b α h x (S \ I.1) -
             subsetWordExpect F.toPureWightmanField4D b α h x ((S \ I.1) ∩ S₁) *
             subsetWordExpect F.toPureWightmanField4D b α h x ((S \ I.1) ∩ S₂))‖ ≤
            C * (1 + spatialDiam S x)⁻¹ ^ N := by
        obtain ⟨Cw, dw, hCw_nn, hCw⟩ := subsetWordExpect_and_truncatedExpect_poly_bound F b α h I.1
        obtain ⟨CΔ, hCΔ_nn, hCΔ⟩ := hΔ_decay (S \ I.1) Finset.sdiff_subset dw
        refine ⟨Cw * K_t ^ dw * CΔ, by positivity, fun x htime hsep => ?_⟩
        have hD_nn := spatialDiam_nonneg S x
        have hIsub : I.1 ⊆ S := (Finset.mem_powerset.mp (Finset.mem_filter.mp I.2).1).trans hS₁_sub
        have hpos1 : 0 < 1 + spatialDiam S x := by linarith
        rw [norm_mul]
        calc _ ≤ (Cw * (1 + (R_t + spatialDiam S x)) ^ dw) * (CΔ * (1 + spatialDiam S x)⁻¹ ^ (N + dw)) :=
              mul_le_mul (hCw x (add_nonneg hRt (spatialDiam_nonneg S x)) (fun i hi j hj => hdiam_4d x htime (hIsub hi) (hIsub hj))).2
                (hCΔ x htime hsep) (norm_nonneg _) (by positivity)
          _ ≤ (Cw * (K_t * (1 + spatialDiam S x)) ^ dw) * (CΔ * (1 + spatialDiam S x)⁻¹ ^ (N + dw)) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (h1D_le x) _) hCw_nn) (by positivity)
          _ = Cw * K_t ^ dw * CΔ * (((1 + spatialDiam S x) * (1 + spatialDiam S x)⁻¹) ^ dw * (1 + spatialDiam S x)⁻¹ ^ N) := by
              rw [mul_pow, pow_add, mul_pow]; ring
          _ = Cw * K_t ^ dw * CΔ * (1 + spatialDiam S x)⁻¹ ^ N := by rw [mul_inv_cancel₀ hpos1.ne', one_pow, one_mul]
      choose CA hCA_nn hCA using htermA
      -- Term 3: Class B sum over I ∈ T_B := S.powerset.filter (min S ∈ I ∧ I ≠ S ∧ (I ∩ S₂).Nonempty)
      let T_B := S.powerset.filter fun I => S.min' hS ∈ I ∧ I ≠ S ∧ (I ∩ S₂).Nonempty
      have htermB (I : T_B) : ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Fin k → Momentum),
          (∀ i ∈ S, ∀ j ∈ S, |x i 0 - x j 0| ≤ R_t) →
          (∀ i ∈ S₁, ∀ j ∈ S₂, spatialDiam S x / (n : ℝ) ≤ ‖spatialVec (x i - x j)‖) →
          ‖truncatedExpect F.toPureWightmanField4D b α h x I.1 *
            subsetWordExpect F.toPureWightmanField4D b α h x (S \ I.1)‖ ≤
            C * (1 + spatialDiam S x)⁻¹ ^ N := by
        have hIsub : I.1 ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp I.2).1
        have haI : S.min' hS ∈ I.1 := (Finset.mem_filter.mp I.2).2.1
        have hIne : I.1 ≠ S := (Finset.mem_filter.mp I.2).2.2.1
        obtain ⟨y₂, hy₂⟩ := (Finset.mem_filter.mp I.2).2.2.2
        have hy₂I : y₂ ∈ I.1 := (Finset.mem_inter.mp hy₂).1
        have hy₂2 : y₂ ∈ S₂ := (Finset.mem_inter.mp hy₂).2
        have hne_ay : S.min' hS ≠ y₂ := fun heq => Finset.disjoint_left.mp hdisj hmin (heq ▸ hy₂2)
        have hI2 : 2 ≤ I.1.card := Finset.one_lt_card.mpr ⟨S.min' hS, haI, y₂, hy₂I, hne_ay⟩
        have hIlt : I.1.card < n := by rw [← hcard]; exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hIsub, hIne⟩)
        obtain ⟨Cw, dw, hCw_nn, hCw⟩ := subsetWordExpect_and_truncatedExpect_poly_bound F b α h (S \ I.1)
        obtain ⟨CI, hCI_nn, hCI⟩ := ih I.1.card hIlt I.1 rfl hI2 (N + dw)
        refine ⟨CI * (n : ℝ) ^ (N + dw) * Cw * K_t ^ dw, by positivity, fun x htime hsep => ?_⟩
        have hD_nn := spatialDiam_nonneg S x
        have hDI_nn := spatialDiam_nonneg I.1 x
        have hpos1 : 0 < 1 + spatialDiam S x := by linarith
        have hdiamI : spatialDiam S x / (n : ℝ) ≤ spatialDiam I.1 x :=
          (hsep _ hmin y₂ hy₂2).trans (norm_spatialVec_sub_le_spatialDiam x haI hy₂I)
        have hinvI : (1 + spatialDiam I.1 x)⁻¹ ^ (N + dw) ≤ (n : ℝ) ^ (N + dw) * (1 + spatialDiam S x)⁻¹ ^ (N + dw) :=
          (pow_le_pow_left₀ (by positivity) (inv_anti₀ (by positivity) (by linarith)) _).trans (hsep_inv x _)
        rw [norm_mul]
        calc _ ≤ (CI * (1 + spatialDiam I.1 x)⁻¹ ^ (N + dw)) * (Cw * (1 + (R_t + spatialDiam S x)) ^ dw) :=
              mul_le_mul (hCI x (fun i hi j hj => htime i (hIsub hi) j (hIsub hj)))
                (hCw x (add_nonneg hRt (spatialDiam_nonneg S x)) (fun i hi j hj => hdiam_4d x htime (Finset.sdiff_subset hi) (Finset.sdiff_subset hj))).1
                (norm_nonneg _) (by positivity)
          _ ≤ (CI * ((n : ℝ) ^ (N + dw) * (1 + spatialDiam S x)⁻¹ ^ (N + dw))) * (Cw * (K_t * (1 + spatialDiam S x)) ^ dw) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hinvI hCI_nn)
                (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (h1D_le x) _) hCw_nn) (by positivity) (by positivity)
          _ = CI * (n : ℝ) ^ (N + dw) * Cw * K_t ^ dw *
                (((1 + spatialDiam S x) * (1 + spatialDiam S x)⁻¹) ^ dw * (1 + spatialDiam S x)⁻¹ ^ N) := by
              rw [mul_pow, pow_add, mul_pow]; ring
          _ = CI * (n : ℝ) ^ (N + dw) * Cw * K_t ^ dw * (1 + spatialDiam S x)⁻¹ ^ N := by
              rw [mul_inv_cancel₀ hpos1.ne', one_pow, one_mul]
      choose CB hCB_nn hCB using htermB
      refine ⟨C1 + (∑ I ∈ T_A.attach, CA I) + (∑ I ∈ T_B.attach, CB I),
        add_nonneg (add_nonneg hC1_nn (Finset.sum_nonneg fun I _ => hCA_nn I)) (Finset.sum_nonneg fun I _ => hCB_nn I),
        fun x htime hsep => ?_⟩
      rw [truncatedExpect_cluster_decomp F.toPureWightmanField4D b α h x hS hS₁ hS₂ hdisj hunion hmin]
      have htri : ‖(subsetWordExpect F.toPureWightmanField4D b α h x S -
            subsetWordExpect F.toPureWightmanField4D b α h x (S ∩ S₁) *
            subsetWordExpect F.toPureWightmanField4D b α h x (S ∩ S₂)) -
          (∑ I ∈ T_A, truncatedExpect F.toPureWightmanField4D b α h x I *
            (subsetWordExpect F.toPureWightmanField4D b α h x (S \ I) -
             subsetWordExpect F.toPureWightmanField4D b α h x ((S \ I) ∩ S₁) *
             subsetWordExpect F.toPureWightmanField4D b α h x ((S \ I) ∩ S₂))) -
          (∑ I ∈ T_B, truncatedExpect F.toPureWightmanField4D b α h x I *
            subsetWordExpect F.toPureWightmanField4D b α h x (S \ I))‖ ≤
          C1 * (1 + spatialDiam S x)⁻¹ ^ N +
          (∑ I ∈ T_A.attach, CA I) * (1 + spatialDiam S x)⁻¹ ^ N +
          (∑ I ∈ T_B.attach, CB I) * (1 + spatialDiam S x)⁻¹ ^ N := by
        have h1 : ‖subsetWordExpect F.toPureWightmanField4D b α h x S -
            subsetWordExpect F.toPureWightmanField4D b α h x (S ∩ S₁) *
            subsetWordExpect F.toPureWightmanField4D b α h x (S ∩ S₂)‖ ≤ C1 * (1 + spatialDiam S x)⁻¹ ^ N := by
          simpa only [add_zero] using hC1 x htime hsep
        have h2 : ‖∑ I ∈ T_A, truncatedExpect F.toPureWightmanField4D b α h x I *
            (subsetWordExpect F.toPureWightmanField4D b α h x (S \ I) -
             subsetWordExpect F.toPureWightmanField4D b α h x ((S \ I) ∩ S₁) *
             subsetWordExpect F.toPureWightmanField4D b α h x ((S \ I) ∩ S₂))‖ ≤
            (∑ I ∈ T_A.attach, CA I) * (1 + spatialDiam S x)⁻¹ ^ N := by
          rw [← Finset.sum_attach T_A, Finset.sum_mul]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ => hCA I x htime hsep)
        have h3 : ‖∑ I ∈ T_B, truncatedExpect F.toPureWightmanField4D b α h x I *
            subsetWordExpect F.toPureWightmanField4D b α h x (S \ I)‖ ≤
            (∑ I ∈ T_B.attach, CB I) * (1 + spatialDiam S x)⁻¹ ^ N := by
          rw [← Finset.sum_attach T_B, Finset.sum_mul]
          exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun I _ => hCB I x htime hsep)
        exact ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add h1 h2)) h3))
      exact htri.trans_eq (by ring)
    choose C_bip hCbip_nn hCbip using hbip_bd
    refine ⟨∑ p : Bip, C_bip p, Finset.sum_nonneg fun p _ => hCbip_nn p, fun x htime => ?_⟩
    obtain ⟨S₁, S₂, hS₁, hS₂, hdisj, hunion, hmin, hsep⟩ := exists_separated_bipartition (hcard ▸ h2) x
    let p : Bip := ⟨(S₁, S₂), hS₁, hS₂, hdisj, hunion, hmin⟩
    have hsep' : ∀ i ∈ p.1.1, ∀ j ∈ p.1.2, spatialDiam S x / (n : ℝ) ≤ ‖spatialVec (x i - x j)‖ := by
      simpa only [hcard] using hsep
    have hD_nn := spatialDiam_nonneg S x
    exact (hCbip p x htime hsep').trans (mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun q _ => hCbip_nn q) (Finset.mem_univ p)) (by positivity))


end
end SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D
