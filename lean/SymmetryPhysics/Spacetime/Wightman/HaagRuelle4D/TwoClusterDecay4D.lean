/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D.WordDiameterBounds4D

/-!
# Unconditional Interleaved Two-Cluster Rapid Spacelike Decay

Combines `spectralGap_twoSided_commutator_bound`, `cutoffTestFn4D`, and
`word_partition_eq_append_of_spacelike` to prove unconditional rapid spacelike cluster decay
(`twoCluster_interleaved_rapid_decay`) for arbitrary interleaved bipartitions of `k`-point
Wightman vacuum expectation values in any 4D local bosonic Wightman theory with mass gap `m > 0`
and unique vacuum.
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

/-! ### Section 3: Unconditional Interleaved Two-Cluster Rapid Spacelike Decay -/

/-- Vacuum expectation value of a Borchers word `w`. -/
def wordVacExpect {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) (w : ReconWord d) : ℂ :=
  ⟪F.Ω, (evalPureStarWord F w : H)⟫_ℂ

/-- Elementary spacelike separation for two cutoff functions shifted by `x, y` with time-slab
`|x 0 - y 0| ≤ R_t`, spatial separation `d_sep ≤ ‖spatialVec (x - y)‖`, and time shift `|t| < d_sep / 4`. -/
private lemma spacelikeSeparated_cutoff_timeShift {r d_sep R_t t : ℝ} (hr : 0 < r)
    (hr_eq : r = d_sep / 8) (hd_R : 4 * R_t < d_sep) (ht : |t| < d_sep / 4)
    {x y : Momentum} (ht_xy : |x 0 - y 0| ≤ R_t) (hsp : d_sep ≤ ‖spatialVec (x - y)‖)
    (f g : TestFn4D) :
    ∀ u ∈ tsupport ((poincareTestAct (poincareTrans x) (cutoffTestFn4D hr f)) : Momentum → ℂ),
    ∀ v ∈ tsupport ((poincareTestAct (poincareTrans (y + mkMomentum t 0)) (cutoffTestFn4D hr g)) : Momentum → ℂ),
      (u - v) ∈ SpacelikeSet := by
  have htsupp (a : Momentum) (h : TestFn4D) :
      tsupport ((poincareTestAct (poincareTrans a) (cutoffTestFn4D hr h)) : Momentum → ℂ) ⊆
        Metric.closedBall a r :=
    closure_minimal (fun w hw => by
      rw [Metric.mem_closedBall, dist_eq_norm]
      simp only [Function.mem_support, poincareTestAct_apply, poincareTrans, inv_one, sl2Act_one] at hw
      exact cutoffTestFn4D_support hr h hw) Metric.isClosed_closedBall
  intro u hu v hv
  have hu' : ‖u - x‖ ≤ r := by simpa [Metric.mem_closedBall, dist_eq_norm] using htsupp x f hu
  have hv' : ‖v - (y + mkMomentum t 0)‖ ≤ r := by
    simpa [Metric.mem_closedBall, dist_eq_norm] using htsupp (y + mkMomentum t 0) g hv
  have hu_c (μ : Fin 4) : |u μ - x μ| ≤ r :=
    (show |u μ - x μ| ≤ ‖u - x‖ by simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (u - x) μ).trans hu'
  have hv_c (μ : Fin 4) : |v μ - (y μ + mkMomentum t 0 μ)| ≤ r :=
    (show |v μ - (y μ + mkMomentum t 0 μ)| ≤ ‖v - (y + mkMomentum t 0)‖ by
      simpa [Real.norm_eq_abs, Pi.sub_apply] using norm_le_pi_norm (v - (y + mkMomentum t 0)) μ).trans hv'
  have htime : |(u - v) 0| < (3 / 4 : ℝ) * d_sep := by
    have h0 : (u - v) 0 = (u 0 - x 0) - (v 0 - (y 0 + mkMomentum t 0 0)) + (x 0 - y 0) - t := by
      simp [Pi.sub_apply, mkMomentum]; ring
    rw [h0]
    have htri : |(u 0 - x 0) - (v 0 - (y 0 + mkMomentum t 0 0)) + (x 0 - y 0) - t| ≤
        |u 0 - x 0| + |v 0 - (y 0 + mkMomentum t 0 0)| + |x 0 - y 0| + |t| := by
      calc _ ≤ |(u 0 - x 0) - (v 0 - (y 0 + mkMomentum t 0 0)) + (x 0 - y 0)| + |t| := abs_sub _ _
        _ ≤ |(u 0 - x 0) - (v 0 - (y 0 + mkMomentum t 0 0))| + |x 0 - y 0| + |t| := by linarith [abs_add_le ((u 0 - x 0) - (v 0 - (y 0 + mkMomentum t 0 0))) (x 0 - y 0)]
        _ ≤ |u 0 - x 0| + |v 0 - (y 0 + mkMomentum t 0 0)| + |x 0 - y 0| + |t| := by linarith [abs_sub (u 0 - x 0) (v 0 - (y 0 + mkMomentum t 0 0))]
    linarith [hu_c 0, hv_c 0, ht_xy, ht, hr_eq, hd_R]
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin 3)) (fun i => |spatialVec (x - y) i|) ⟨0, Finset.mem_univ 0⟩
  have hsp_j : d_sep ≤ |x j.succ - y j.succ| := by
    have hnorm : ‖spatialVec (x - y)‖ = |spatialVec (x - y) j| := le_antisymm
      ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).mpr fun i => by simpa [Real.norm_eq_abs] using hj i (Finset.mem_univ i))
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (spatialVec (x - y)) j)
    have h1 := hsp.trans_eq hnorm; simpa [spatialVec] using h1
  have hmk_j : mkMomentum t 0 j.succ = 0 := by fin_cases j <;> simp [mkMomentum]
  have hsp_uv : (3 / 4 : ℝ) * d_sep ≤ |(u - v) j.succ| := by
    have heq : x j.succ - y j.succ = (u - v) j.succ - (u j.succ - x j.succ) + (v j.succ - (y j.succ + mkMomentum t 0 j.succ)) := by
      simp only [Pi.sub_apply, hmk_j, add_zero]; ring
    have htri : |x j.succ - y j.succ| ≤ |(u - v) j.succ| + |u j.succ - x j.succ| + |v j.succ - (y j.succ + mkMomentum t 0 j.succ)| := by
      rw [heq]
      calc _ ≤ |(u - v) j.succ - (u j.succ - x j.succ)| + |v j.succ - (y j.succ + mkMomentum t 0 j.succ)| := abs_add_le _ _
        _ ≤ |(u - v) j.succ| + |u j.succ - x j.succ| + |v j.succ - (y j.succ + mkMomentum t 0 j.succ)| := by
          linarith [abs_sub ((u - v) j.succ) (u j.succ - x j.succ)]
    linarith [hu_c j.succ, hv_c j.succ, hsp_j, hr_eq]
  change minkNormSq (u - v) < 0
  rw [minkNormSq_eq]
  have h0sq : (u - v) 0 ^ 2 < ((3 / 4 : ℝ) * d_sep) ^ 2 := by
    rw [← sq_abs ((u - v) 0)]
    exact pow_lt_pow_left₀ htime (abs_nonneg _) two_ne_zero
  have hjsq : ((3 / 4 : ℝ) * d_sep) ^ 2 ≤ (u - v) j.succ ^ 2 := by
    rw [← sq_abs ((u - v) j.succ)]
    exact pow_le_pow_left₀ (by linarith [hr_eq, hr]) hsp_uv 2
  fin_cases j
  · change ((3 / 4 : ℝ) * d_sep) ^ 2 ≤ (u - v) 1 ^ 2 at hjsq
    nlinarith [sq_nonneg ((u - v) 1), sq_nonneg ((u - v) 2), sq_nonneg ((u - v) 3)]
  · change ((3 / 4 : ℝ) * d_sep) ^ 2 ≤ (u - v) 2 ^ 2 at hjsq
    nlinarith [sq_nonneg ((u - v) 1), sq_nonneg ((u - v) 2), sq_nonneg ((u - v) 3)]
  · change ((3 / 4 : ℝ) * d_sep) ^ 2 ≤ (u - v) 3 ^ 2 at hjsq
    nlinarith [sq_nonneg ((u - v) 1), sq_nonneg ((u - v) 2), sq_nonneg ((u - v) 3)]

/-- Spectral-gap bound on the truncated two-cluster difference for two already-separated words
`wT_c` and `wF_c` whose time shifts `wF_t` remain strictly spacelike to `wT_c` for `|t| < R'`. -/
private lemma twoCluster_cutoff_spectral_bound {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hcomm : StrictPureStarOpSpacelikeComm F.toPureWightmanField4D)
    (M : ℕ) {R' C_gap : ℝ} (hC_gap : 0 ≤ C_gap) (hR' : 0 < R')
    (hgap_bd : ∀ {u₁ v₁ u₂ v₂ : H},
      ⟪F.Ω, u₁⟫_ℂ = 0 → ⟪F.Ω, v₁⟫_ℂ = 0 → ⟪F.Ω, u₂⟫_ℂ = 0 → ⟪F.Ω, v₂⟫_ℂ = 0 →
      (∀ t : ℝ, |t| < R' →
        ⟪u₁, F.U (poincareTrans (mkMomentum t 0)) v₁⟫_ℂ =
          ⟪u₂, F.U (poincareTrans (mkMomentum (-t) 0)) v₂⟫_ℂ) →
      ‖⟪u₁, v₁⟫_ℂ‖ ≤ C_gap * (‖u₁‖ * ‖v₁‖ + ‖u₂‖ * ‖v₂‖) * (1 + R')⁻¹ ^ M)
    (wT_c wF_c : ReconWord d)
    (hsep_shift : ∀ t : ℝ, |t| < R' →
      ∀ p ∈ wT_c, ∀ q ∈ (wF_c.map fun q => (q.1, q.2.1, poincareTestAct (poincareTrans (mkMomentum t 0)) q.2.2)),
        ∀ u ∈ tsupport (p.2.2 : Momentum → ℂ), ∀ v ∈ tsupport (q.2.2 : Momentum → ℂ),
          (u - v) ∈ SpacelikeSet) :
    ‖wordVacExpect F.toPureWightmanField4D (wT_c ++ wF_c) -
      wordVacExpect F.toPureWightmanField4D wT_c * wordVacExpect F.toPureWightmanField4D wF_c‖ ≤
      C_gap *
        (4 * ‖(evalPureStarWord F.toPureWightmanField4D (wordAdj wT_c) : H)‖ *
             ‖(evalPureStarWord F.toPureWightmanField4D wF_c : H)‖ +
         4 * ‖(evalPureStarWord F.toPureWightmanField4D (wordAdj wF_c) : H)‖ *
             ‖(evalPureStarWord F.toPureWightmanField4D wT_c : H)‖) * (1 + R')⁻¹ ^ M := by
  set u₁_raw : H := (evalPureStarWord F.toPureWightmanField4D (wordAdj wT_c) : H)
  set v₁_raw : H := (evalPureStarWord F.toPureWightmanField4D wF_c : H)
  set u₂_raw : H := (evalPureStarWord F.toPureWightmanField4D (wordAdj wF_c) : H)
  set v₂_raw : H := (evalPureStarWord F.toPureWightmanField4D wT_c : H)
  set u₁ : H := u₁_raw - ⟪F.Ω, u₁_raw⟫_ℂ • F.Ω
  set v₁ : H := v₁_raw - ⟪F.Ω, v₁_raw⟫_ℂ • F.Ω
  set u₂ : H := u₂_raw - ⟪F.Ω, u₂_raw⟫_ℂ • F.Ω
  set v₂ : H := v₂_raw - ⟪F.Ω, v₂_raw⟫_ℂ • F.Ω
  have horth (w : H) : ⟪F.Ω, w - ⟪F.Ω, w⟫_ℂ • F.Ω⟫_ℂ = 0 := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, F.Ω_norm]; simp
  have hnorm_proj (w : H) : ‖w - ⟪F.Ω, w⟫_ℂ • F.Ω‖ ≤ 2 * ‖w‖ := by
    calc ‖w - ⟪F.Ω, w⟫_ℂ • F.Ω‖ ≤ ‖w‖ + ‖⟪F.Ω, w⟫_ℂ • F.Ω‖ := norm_sub_le _ _
      _ = ‖w‖ + ‖⟪F.Ω, w⟫_ℂ‖ * ‖F.Ω‖ := by rw [norm_smul]
      _ ≤ ‖w‖ + (‖F.Ω‖ * ‖w‖) * ‖F.Ω‖ :=
          add_le_add le_rfl (mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _))
      _ = 2 * ‖w‖ := by rw [F.Ω_norm]; ring
  have hinner_sub (a b : H) (s : ℝ) :
      ⟪a - ⟪F.Ω, a⟫_ℂ • F.Ω, F.U (poincareTrans (mkMomentum s 0)) (b - ⟪F.Ω, b⟫_ℂ • F.Ω)⟫_ℂ =
      ⟪a, F.U (poincareTrans (mkMomentum s 0)) b⟫_ℂ - ⟪a, F.Ω⟫_ℂ * ⟪F.Ω, b⟫_ℂ := by
    rw [map_sub, map_smul, F.Ω_inv, inner_sub_left, inner_sub_right, inner_sub_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      inner_self_eq_norm_sq_to_K, F.Ω_norm, ← inner_conj_symm (x := F.Ω) (y := a)]
    have hUΩ : ⟪F.Ω, F.U (poincareTrans (mkMomentum s 0)) b⟫_ℂ = ⟪F.Ω, b⟫_ℂ := by
      calc ⟪F.Ω, F.U (poincareTrans (mkMomentum s 0)) b⟫_ℂ
          = ⟪F.U (poincareTrans (mkMomentum s 0)) F.Ω, F.U (poincareTrans (mkMomentum s 0)) b⟫_ℂ := by rw [F.Ω_inv]
        _ = ⟪F.Ω, b⟫_ℂ := (F.U _).inner_map_map F.Ω b
    rw [hUΩ]; simp; ring
  have hadj_vac (w : ReconWord d) (χ : F.domain) :
      ⟪F.Ω, (wordApply F.toPureWightmanField4D w χ : H)⟫_ℂ =
        ⟪(evalPureStarWord F.toPureWightmanField4D (wordAdj w) : H), (χ : H)⟫_ℂ := by
    rw [← inner_conj_symm]
    have h := inner_wordApply_adj F.toPureWightmanField4D w χ ⟨F.Ω, F.Ω_mem_domain⟩
    change ⟪(wordApply F.toPureWightmanField4D w χ : H), F.Ω⟫_ℂ = _ at h
    rw [h, wordApply_vac, inner_conj_symm]
  have hmat_eq : wordVacExpect F.toPureWightmanField4D (wT_c ++ wF_c) -
      wordVacExpect F.toPureWightmanField4D wT_c * wordVacExpect F.toPureWightmanField4D wF_c = ⟪u₁, v₁⟫_ℂ := by
    have h0 := hinner_sub u₁_raw v₁_raw 0
    have hmk0 : mkMomentum 0 0 = 0 := by ext μ; fin_cases μ <;> simp [mkMomentum]
    simp only [hmk0, poincareTrans_zero, map_one] at h0
    change ⟪u₁, v₁⟫_ℂ = ⟪u₁_raw, v₁_raw⟫_ℂ - ⟪u₁_raw, F.Ω⟫_ℂ * ⟪F.Ω, v₁_raw⟫_ℂ at h0
    rw [h0]; unfold wordVacExpect
    rw [← wordApply_vac, wordApply_append, wordApply_vac, hadj_vac wT_c,
      ← wordApply_vac (w := wT_c), hadj_vac wT_c]
  have hcomm_t (t : ℝ) (ht : |t| < R') :
      ⟪u₁, F.U (poincareTrans (mkMomentum t 0)) v₁⟫_ℂ =
        ⟪u₂, F.U (poincareTrans (mkMomentum (-t) 0)) v₂⟫_ℂ := by
    rw [hinner_sub u₁_raw v₁_raw t, hinner_sub u₂_raw v₂_raw (-t)]
    let wF_t : ReconWord d := wF_c.map fun q => (q.1, q.2.1, poincareTestAct (poincareTrans (mkMomentum t 0)) q.2.2)
    have hshift_F : F.U (poincareTrans (mkMomentum t 0)) v₁_raw =
        (evalPureStarWord F.toPureWightmanField4D wF_t : H) := wordApply_trans F.toPureWightmanField4D _ wF_c
    have hL : ⟪u₁_raw, F.U (poincareTrans (mkMomentum t 0)) v₁_raw⟫_ℂ =
        ⟪F.Ω, (wordApply F.toPureWightmanField4D (wT_c ++ wF_t) ⟨F.Ω, F.Ω_mem_domain⟩ : H)⟫_ℂ := by
      rw [hshift_F, wordApply_append, wordApply_vac, hadj_vac wT_c]
    have hR : ⟪u₂_raw, F.U (poincareTrans (mkMomentum (-t) 0)) v₂_raw⟫_ℂ =
        ⟪F.Ω, (wordApply F.toPureWightmanField4D (wF_t ++ wT_c) ⟨F.Ω, F.Ω_mem_domain⟩ : H)⟫_ℂ := by
      have hstep1 : ⟪u₂_raw, F.U (poincareTrans (mkMomentum (-t) 0)) v₂_raw⟫_ℂ =
          ⟪F.U (poincareTrans (mkMomentum t 0)) u₂_raw, v₂_raw⟫_ℂ := by
        calc _ = ⟪F.U (poincareTrans (mkMomentum t 0)) u₂_raw,
              F.U (poincareTrans (mkMomentum t 0)) (F.U (poincareTrans (mkMomentum (-t) 0)) v₂_raw)⟫_ℂ :=
              ((F.U _).inner_map_map _ _).symm
          _ = _ := by
              change ⟪F.U (poincareTrans (mkMomentum t 0)) u₂_raw,
                (F.U (poincareTrans (mkMomentum t 0)) * F.U (poincareTrans (mkMomentum (-t) 0))) v₂_raw⟫_ℂ = _
              have hz : poincareTrans (mkMomentum t 0) * poincareTrans (mkMomentum (-t) 0) = 1 :=
                PoincareCover.ext (one_mul 1) (by
                  change mkMomentum t 0 + sl2Act 1 (mkMomentum (-t) 0) = 0
                  rw [sl2Act_one]; ext μ; fin_cases μ <;> simp [mkMomentum])
              rw [← map_mul, hz, map_one]; rfl
      have hshift_u2 : F.U (poincareTrans (mkMomentum t 0)) u₂_raw =
          (evalPureStarWord F.toPureWightmanField4D (wordAdj wF_t) : H) := by
        rw [wordApply_trans]; congr 2
        dsimp only [wF_t, wordAdj]; rw [List.map_reverse, List.map_map, List.map_map]
        exact congr_arg List.reverse (List.map_congr_left fun q _ =>
          Prod.ext rfl (Prod.ext rfl (by
            ext y; simp [poincareTestAct_apply, poincareTrans, inv_one, sl2Act_one, conjTestFn_apply])))
      rw [hstep1, hshift_u2, wordApply_append, wordApply_vac, hadj_vac wF_t]
    have hprod_eq : ⟪u₁_raw, F.Ω⟫_ℂ * ⟪F.Ω, v₁_raw⟫_ℂ = ⟪u₂_raw, F.Ω⟫_ℂ * ⟪F.Ω, v₂_raw⟫_ℂ := by
      have h1 : ⟪u₁_raw, F.Ω⟫_ℂ = ⟪F.Ω, v₂_raw⟫_ℂ := by
        simpa [v₂_raw, wordApply_vac] using (hadj_vac wT_c ⟨F.Ω, F.Ω_mem_domain⟩).symm
      have h2 : ⟪u₂_raw, F.Ω⟫_ℂ = ⟪F.Ω, v₁_raw⟫_ℂ := by
        simpa [v₁_raw, wordApply_vac] using (hadj_vac wF_c ⟨F.Ω, F.Ω_mem_domain⟩).symm
      rw [h1, h2, mul_comm]
    rw [hL, hR, word_comm_of_pairwise_spacelike F.toPureWightmanField4D hcomm wT_c wF_t (hsep_shift t ht), hprod_eq]
  rw [hmat_eq]
  refine (hgap_bd (horth u₁_raw) (horth v₁_raw) (horth u₂_raw) (horth v₂_raw) hcomm_t).trans ?_
  have h1 := mul_le_mul (hnorm_proj u₁_raw) (hnorm_proj v₁_raw) (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))
  have h2 := mul_le_mul (hnorm_proj u₂_raw) (hnorm_proj v₂_raw) (norm_nonneg _) (mul_nonneg (by norm_num) (norm_nonneg _))
  have hposR : 0 ≤ (1 + R')⁻¹ ^ M := pow_nonneg (inv_nonneg.mpr (by linarith)) M
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hC_gap) hposR

private lemma wordAdj_map_cutoff {d k : ℕ} (b : Fin k → Bool) (α : Fin k → Fin d)
    (h : Fin k → TestFn4D) (x : Fin k → Momentum) {r : ℝ} (hr : 0 < r) (idx : List (Fin k)) :
    wordAdj (idx.map fun j => (b j, α j, poincareTestAct (poincareTrans (x j)) (cutoffTestFn4D hr (h j)))) =
      List.ofFn fun i : Fin idx.length =>
        (!(b (idx.get i.rev)), α (idx.get i.rev),
          poincareTestAct (poincareTrans (x (idx.get i.rev))) (cutoffTestFn4D hr (conjTestFn (h (idx.get i.rev))))) := by
  dsimp only [wordAdj]; rw [List.map_map]
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.getElem_reverse, List.getElem_map, List.getElem_ofFn, List.length_map, Function.comp_def]
  have hi : i < idx.length := by simpa using h2
  have hrev_val : idx.length - 1 - i = (Fin.rev ⟨i, hi⟩).1 := by simp [Fin.rev]; omega
  have hget : idx[idx.length - 1 - i]'(by omega) = idx.get (Fin.rev ⟨i, hi⟩) := by
    simp [List.get_eq_getElem, hrev_val]
  refine Prod.ext (congr_arg (fun j => !(b j)) hget)
    (Prod.ext (congr_arg α hget) ?_)
  dsimp only
  rw [hget]
  ext y
  have hcut_conj := congr_fun (congr_arg DFunLike.coe (conjTestFn_cutoffTestFn4D hr (h (idx.get (Fin.rev ⟨i, hi⟩))))) (y - x (idx.get (Fin.rev ⟨i, hi⟩)))
  simpa [poincareTestAct_apply, poincareTrans, inv_one, sl2Act_one, conjTestFn_apply] using hcut_conj

/-- **Unconditional Interleaved Two-Cluster Rapid Spacelike Decay:**
For any `StandardWightmanField4D` with `StrictPureStarOpSpacelikeComm`, `HasMassGap m` (`m > 0`), and
`HasUniqueVacuum`, any `k`-point word, any bipartition `mask : Fin k → Bool`, any time-slab bound
`R_t ≥ 0`, and any decay order `M : ℕ`, there exist `C ≥ 0` and `deg : ℕ` such that whenever
`‖x i - x j‖ ≤ D`, `|x i 0 - x j 0| ≤ R_t`, and `d_sep ≤ ‖spatialVec (x i - x j)‖` across the
cut (`mask i = true`, `mask j = false`),
`‖W(all) - W(true) * W(false)‖ ≤ C * (1 + D) ^ deg * (1 + d_sep)⁻¹ ^ M`. -/
theorem twoCluster_interleaved_rapid_decay {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) (hcomm : StrictPureStarOpSpacelikeComm F.toPureWightmanField4D)
    {m : ℝ} (hm : 0 < m) (hgap : HasMassGap F.U F.U_trans_cont m) (hvac : HasUniqueVacuum F)
    {k : ℕ} (b : Fin k → Bool) (α : Fin k → Fin d) (h : Fin k → TestFn4D)
    (mask : Fin k → Bool) {R_t : ℝ} (_hRt : 0 ≤ R_t) :
    ∃ deg : ℕ, ∀ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (x : Fin k → Momentum) {D d_sep : ℝ},
      0 ≤ D → 0 ≤ d_sep →
      (∀ i j : Fin k, ‖x i - x j‖ ≤ D) →
      (∀ i j : Fin k, |x i 0 - x j 0| ≤ R_t) →
      (∀ i j : Fin k, mask i = true → mask j = false → d_sep ≤ ‖spatialVec (x i - x j)‖) →
      ‖wordVacExpect F.toPureWightmanField4D
          (List.ofFn fun j => (b j, α j, poincareTestAct (poincareTrans (x j)) (h j))) -
        wordVacExpect F.toPureWightmanField4D
          (((List.finRange k).filter fun j => mask j).map fun j =>
            (b j, α j, poincareTestAct (poincareTrans (x j)) (h j))) *
        wordVacExpect F.toPureWightmanField4D
          (((List.finRange k).filter fun j => !mask j).map fun j =>
            (b j, α j, poincareTestAct (poincareTrans (x j)) (h j)))‖ ≤
        C * (1 + D) ^ deg * (1 + d_sep)⁻¹ ^ M := by
  let idxT : List (Fin k) := (List.finRange k).filter fun j => mask j
  let idxF : List (Fin k) := (List.finRange k).filter fun j => !mask j
  let nT := idxT.length; let nF := idxF.length
  let eT : Fin nT → Fin k := fun i => idxT.get i
  let eF : Fin nF → Fin k := fun i => idxF.get i
  -- Adjoint-reversed index arrays for u₁ = A₁† Ω and u₂ = A₂† Ω
  let eT_adj : Fin nT → Fin k := fun i => eT i.rev
  let eF_adj : Fin nF → Fin k := fun i => eF i.rev
  obtain ⟨d_all, hall_M⟩ := evalPureStarWord_diameter_and_cutoff_bounds F b α h
  obtain ⟨d_T, hT_M⟩ := evalPureStarWord_diameter_and_cutoff_bounds F
    (fun i => b (eT i)) (fun i => α (eT i)) (fun i => h (eT i))
  obtain ⟨d_F, hF_M⟩ := evalPureStarWord_diameter_and_cutoff_bounds F
    (fun i => b (eF i)) (fun i => α (eF i)) (fun i => h (eF i))
  obtain ⟨d_Ta, hTa_M⟩ := evalPureStarWord_diameter_and_cutoff_bounds F
    (fun i => !(b (eT_adj i))) (fun i => α (eT_adj i)) (fun i => conjTestFn (h (eT_adj i)))
  obtain ⟨d_Fa, hFa_M⟩ := evalPureStarWord_diameter_and_cutoff_bounds F
    (fun i => !(b (eF_adj i))) (fun i => α (eF_adj i)) (fun i => conjTestFn (h (eF_adj i)))
  let deg : ℕ := max d_all (max (d_T + d_F) (max (d_Ta + d_F) (d_Fa + d_T)))
  refine ⟨deg, fun M => ?_⟩
  obtain ⟨C_all, hCall_nn, hbd_all⟩ := hall_M M
  obtain ⟨C_T, hCT_nn, hbd_T⟩ := hT_M M
  obtain ⟨C_F, hCF_nn, hbd_F⟩ := hF_M M
  obtain ⟨C_Ta, hCTa_nn, hbd_Ta⟩ := hTa_M M
  obtain ⟨C_Fa, hCFa_nn, hbd_Fa⟩ := hFa_M M
  obtain ⟨C_gap, hCgap_nn, hgap_bd⟩ := spectralGap_twoSided_commutator_bound F hm hgap hvac M
  let d₀ : ℝ := max 24 (4 * R_t + 8)
  have hd₀_pos : 0 < d₀ := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  let C_small : ℝ := (C_all + C_T * C_F) * (1 + d₀) ^ M
  let C_cut : ℝ := (C_all + C_T * C_F + C_T * C_F) * (16 : ℝ) ^ M
  let C_sp : ℝ := C_gap * (4 * C_Ta * C_F + 4 * C_Fa * C_T) * (4 : ℝ) ^ M
  refine ⟨max C_small (C_cut + C_sp), by positivity, fun x {D d_sep} hD hd_sep hdiam htime hsep => ?_⟩
  have h1D_ge1 : (1 : ℝ) ≤ 1 + D := by linarith
  have hofFn_T (f : Fin k → TestFn4D) :
      (idxT.map fun j => (b j, α j, poincareTestAct (poincareTrans (x j)) (f j))) =
        List.ofFn fun i : Fin nT => (b (eT i), α (eT i), poincareTestAct (poincareTrans (x (eT i))) (f (eT i))) := by
    refine List.ext_getElem (by simp [nT]) fun i h1 h2 => by simp [eT]
  have hofFn_F (f : Fin k → TestFn4D) :
      (idxF.map fun j => (b j, α j, poincareTestAct (poincareTrans (x j)) (f j))) =
        List.ofFn fun i : Fin nF => (b (eF i), α (eF i), poincareTestAct (poincareTrans (x (eF i))) (f (eF i))) := by
    refine List.ext_getElem (by simp [nF]) fun i h1 h2 => by simp [eF]
  have hW_norm_bd (w : ReconWord d) : ‖wordVacExpect F.toPureWightmanField4D w‖ ≤ ‖(evalPureStarWord F.toPureWightmanField4D w : H)‖ := by
    unfold wordVacExpect; exact (norm_inner_le_norm _ _).trans_eq (by rw [F.Ω_norm, one_mul])
  by_cases hsmall : d_sep < d₀
  · have h3pos : (0 : ℝ) < 3 := by norm_num
    have hA_bd := (hbd_all x h3pos hD le_rfl hdiam).1
    have hT_bd := (hbd_T (fun i => x (eT i)) h3pos hD le_rfl (fun i j => hdiam (eT i) (eT j))).1
    have hF_bd := (hbd_F (fun i => x (eF i)) h3pos hD le_rfl (fun i j => hdiam (eF i) (eF j))).1
    have hpow_d : (1 : ℝ) ≤ (1 + d₀) ^ M * (1 + d_sep)⁻¹ ^ M := by
      rw [← mul_pow]; refine one_le_pow₀ ?_
      rw [← div_eq_mul_inv, one_le_div (by positivity)]; linarith
    have hdiff_raw : ‖wordVacExpect F.toPureWightmanField4D
        (List.ofFn fun j => (b j, α j, poincareTestAct (poincareTrans (x j)) (h j))) -
      wordVacExpect F.toPureWightmanField4D (idxT.map fun j => (b j, α j, poincareTestAct (poincareTrans (x j)) (h j))) *
      wordVacExpect F.toPureWightmanField4D (idxF.map fun j => (b j, α j, poincareTestAct (poincareTrans (x j)) (h j)))‖ ≤
        (C_all + C_T * C_F) * (1 + D) ^ deg := by
      rw [hofFn_T h, hofFn_F h]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      have h1 : ‖wordVacExpect F.toPureWightmanField4D _‖ ≤ C_all * (1 + D) ^ deg :=
        (hW_norm_bd _).trans (hA_bd.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1D_ge1 (le_max_left _ _)) hCall_nn))
      have h2 : ‖wordVacExpect F.toPureWightmanField4D
            (List.ofFn fun i : Fin nT => (b (eT i), α (eT i), poincareTestAct (poincareTrans (x (eT i))) (h (eT i))))‖ *
          ‖wordVacExpect F.toPureWightmanField4D
            (List.ofFn fun i : Fin nF => (b (eF i), α (eF i), poincareTestAct (poincareTrans (x (eF i))) (h (eF i))))‖ ≤
          C_T * C_F * (1 + D) ^ deg := by
        calc _ ≤ (C_T * (1 + D) ^ d_T) * (C_F * (1 + D) ^ d_F) :=
              mul_le_mul ((hW_norm_bd _).trans hT_bd) ((hW_norm_bd _).trans hF_bd) (norm_nonneg _) (by positivity)
          _ = C_T * C_F * (1 + D) ^ (d_T + d_F) := by rw [pow_add]; ring
          _ ≤ C_T * C_F * (1 + D) ^ deg :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1D_ge1 (le_trans (le_max_left _ _) (le_max_right _ _))) (by positivity)
      linarith
    calc _ ≤ (C_all + C_T * C_F) * (1 + D) ^ deg * ((1 + d₀) ^ M * (1 + d_sep)⁻¹ ^ M) :=
          le_mul_of_one_le_right (by positivity) hpow_d |>.trans' (by linarith)
      _ = C_small * (1 + D) ^ deg * (1 + d_sep)⁻¹ ^ M := by dsimp only [C_small]; ring
      _ ≤ max C_small (C_cut + C_sp) * (1 + D) ^ deg * (1 + d_sep)⁻¹ ^ M :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)) (by positivity)
  push Not at hsmall
  have hd_ge24 : 24 ≤ d_sep := le_trans (le_max_left _ _) hsmall
  have hd_R : 4 * R_t < d_sep := lt_of_lt_of_le (by linarith : 4 * R_t < 4 * R_t + 8) (le_trans (le_max_right _ _) hsmall)
  set r : ℝ := d_sep / 8 with hr_eq
  have hr3 : 3 ≤ r := by linarith
  have hr : 0 < r := by linarith
  let hcut : Fin k → TestFn4D := fun j => cutoffTestFn4D hr (h j)
  let wAll : ReconWord d := List.ofFn fun j => (b j, α j, poincareTestAct (poincareTrans (x j)) (h j))
  let wAll_c : ReconWord d := List.ofFn fun j => (b j, α j, poincareTestAct (poincareTrans (x j)) (hcut j))
  let wT : ReconWord d := idxT.map fun j => (b j, α j, poincareTestAct (poincareTrans (x j)) (h j))
  let wT_c : ReconWord d := idxT.map fun j => (b j, α j, poincareTestAct (poincareTrans (x j)) (hcut j))
  let wF : ReconWord d := idxF.map fun j => (b j, α j, poincareTestAct (poincareTrans (x j)) (h j))
  let wF_c : ReconWord d := idxF.map fun j => (b j, α j, poincareTestAct (poincareTrans (x j)) (hcut j))
  -- Cutoff approximation error for W(all) - W(T)*W(F) vs W(all_c) - W(T_c)*W(F_c)
  have hrinv_le : r⁻¹ ^ M ≤ (16 : ℝ) ^ M * (1 + d_sep)⁻¹ ^ M := by
    rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ M
    rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ hr (by positivity)]; linarith
  have hcut_err : ‖(wordVacExpect F.toPureWightmanField4D wAll - wordVacExpect F.toPureWightmanField4D wT * wordVacExpect F.toPureWightmanField4D wF) -
      (wordVacExpect F.toPureWightmanField4D wAll_c - wordVacExpect F.toPureWightmanField4D wT_c * wordVacExpect F.toPureWightmanField4D wF_c)‖ ≤
      C_cut * (1 + D) ^ deg * (1 + d_sep)⁻¹ ^ M := by
    have h1 : ‖wordVacExpect F.toPureWightmanField4D wAll - wordVacExpect F.toPureWightmanField4D wAll_c‖ ≤
        C_all * (1 + D) ^ deg * r⁻¹ ^ M := by
      rw [wordVacExpect, wordVacExpect, ← inner_sub_right]
      refine ((norm_inner_le_norm _ _).trans_eq (by rw [F.Ω_norm, one_mul])).trans ?_
      exact (hbd_all x hr hD hr3 hdiam).2.2.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1D_ge1 (le_max_left _ _)) hCall_nn) (by positivity))
    have h2 : ‖wordVacExpect F.toPureWightmanField4D wT - wordVacExpect F.toPureWightmanField4D wT_c‖ ≤
        C_T * (1 + D) ^ d_T * r⁻¹ ^ M := by
      rw [wordVacExpect, wordVacExpect, ← inner_sub_right]
      refine ((norm_inner_le_norm _ _).trans_eq (by rw [F.Ω_norm, one_mul])).trans ?_
      dsimp only [wT, wT_c]; rw [hofFn_T h, hofFn_T hcut]
      exact (hbd_T (fun i => x (eT i)) hr hD hr3 (fun i j => hdiam (eT i) (eT j))).2.2
    have h3 : ‖wordVacExpect F.toPureWightmanField4D wF - wordVacExpect F.toPureWightmanField4D wF_c‖ ≤
        C_F * (1 + D) ^ d_F * r⁻¹ ^ M := by
      rw [wordVacExpect, wordVacExpect, ← inner_sub_right]
      refine ((norm_inner_le_norm _ _).trans_eq (by rw [F.Ω_norm, one_mul])).trans ?_
      dsimp only [wF, wF_c]; rw [hofFn_F h, hofFn_F hcut]
      exact (hbd_F (fun i => x (eF i)) hr hD hr3 (fun i j => hdiam (eF i) (eF j))).2.2
    have hT_n : ‖wordVacExpect F.toPureWightmanField4D wT_c‖ ≤ C_T * (1 + D) ^ d_T := by
      dsimp only [wT_c]; rw [hofFn_T hcut]
      exact (hW_norm_bd _).trans (hbd_T (fun i => x (eT i)) hr hD hr3 (fun i j => hdiam (eT i) (eT j))).2.1
    have hF_n : ‖wordVacExpect F.toPureWightmanField4D wF‖ ≤ C_F * (1 + D) ^ d_F := by
      dsimp only [wF]; rw [hofFn_F h]
      exact (hW_norm_bd _).trans (hbd_F (fun i => x (eF i)) hr hD hr3 (fun i j => hdiam (eF i) (eF j))).1
    have hident : (wordVacExpect F.toPureWightmanField4D wAll - wordVacExpect F.toPureWightmanField4D wT * wordVacExpect F.toPureWightmanField4D wF) -
        (wordVacExpect F.toPureWightmanField4D wAll_c - wordVacExpect F.toPureWightmanField4D wT_c * wordVacExpect F.toPureWightmanField4D wF_c) =
        (wordVacExpect F.toPureWightmanField4D wAll - wordVacExpect F.toPureWightmanField4D wAll_c) -
        ((wordVacExpect F.toPureWightmanField4D wT - wordVacExpect F.toPureWightmanField4D wT_c) * wordVacExpect F.toPureWightmanField4D wF +
         wordVacExpect F.toPureWightmanField4D wT_c * (wordVacExpect F.toPureWightmanField4D wF - wordVacExpect F.toPureWightmanField4D wF_c)) := by ring
    rw [hident]
    have hdegTF : d_T + d_F ≤ deg := le_trans (le_max_left _ _) (le_max_right _ _)
    have hp1 : ‖(wordVacExpect F.toPureWightmanField4D wT - wordVacExpect F.toPureWightmanField4D wT_c) *
        wordVacExpect F.toPureWightmanField4D wF‖ ≤ C_T * C_F * (1 + D) ^ deg * r⁻¹ ^ M := by
      rw [norm_mul]
      calc _ ≤ (C_T * (1 + D) ^ d_T * r⁻¹ ^ M) * (C_F * (1 + D) ^ d_F) := mul_le_mul h2 hF_n (norm_nonneg _) (by positivity)
        _ = C_T * C_F * (1 + D) ^ (d_T + d_F) * r⁻¹ ^ M := by rw [pow_add]; ring
        _ ≤ C_T * C_F * (1 + D) ^ deg * r⁻¹ ^ M :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1D_ge1 hdegTF) (by positivity)) (by positivity)
    have hp2 : ‖wordVacExpect F.toPureWightmanField4D wT_c *
        (wordVacExpect F.toPureWightmanField4D wF - wordVacExpect F.toPureWightmanField4D wF_c)‖ ≤
        C_T * C_F * (1 + D) ^ deg * r⁻¹ ^ M := by
      rw [norm_mul]
      calc _ ≤ (C_T * (1 + D) ^ d_T) * (C_F * (1 + D) ^ d_F * r⁻¹ ^ M) := mul_le_mul hT_n h3 (norm_nonneg _) (by positivity)
        _ = C_T * C_F * (1 + D) ^ (d_T + d_F) * r⁻¹ ^ M := by rw [pow_add]; ring
        _ ≤ C_T * C_F * (1 + D) ^ deg * r⁻¹ ^ M :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1D_ge1 hdegTF) (by positivity)) (by positivity)
    have htri : ‖(wordVacExpect F.toPureWightmanField4D wAll - wordVacExpect F.toPureWightmanField4D wAll_c) -
        ((wordVacExpect F.toPureWightmanField4D wT - wordVacExpect F.toPureWightmanField4D wT_c) * wordVacExpect F.toPureWightmanField4D wF +
         wordVacExpect F.toPureWightmanField4D wT_c * (wordVacExpect F.toPureWightmanField4D wF - wordVacExpect F.toPureWightmanField4D wF_c))‖ ≤
        (C_all + C_T * C_F + C_T * C_F) * (1 + D) ^ deg * r⁻¹ ^ M := by
      have ha := norm_sub_le (wordVacExpect F.toPureWightmanField4D wAll - wordVacExpect F.toPureWightmanField4D wAll_c)
        ((wordVacExpect F.toPureWightmanField4D wT - wordVacExpect F.toPureWightmanField4D wT_c) * wordVacExpect F.toPureWightmanField4D wF +
         wordVacExpect F.toPureWightmanField4D wT_c * (wordVacExpect F.toPureWightmanField4D wF - wordVacExpect F.toPureWightmanField4D wF_c))
      have hb := norm_add_le ((wordVacExpect F.toPureWightmanField4D wT - wordVacExpect F.toPureWightmanField4D wT_c) * wordVacExpect F.toPureWightmanField4D wF)
        (wordVacExpect F.toPureWightmanField4D wT_c * (wordVacExpect F.toPureWightmanField4D wF - wordVacExpect F.toPureWightmanField4D wF_c))
      linarith
    calc _ ≤ (C_all + C_T * C_F + C_T * C_F) * (1 + D) ^ deg * ((16 : ℝ) ^ M * (1 + d_sep)⁻¹ ^ M) :=
          htri.trans (mul_le_mul_of_nonneg_left hrinv_le (by positivity))
      _ = C_cut * (1 + D) ^ deg * (1 + d_sep)⁻¹ ^ M := by dsimp only [C_cut]; ring
  -- Reorder cutoff word `wAll_c` into `wT_c ++ wF_c` via spacelike commutation at `t = 0`
  have hwAll_c_eq : evalPureStarWord F.toPureWightmanField4D wAll_c =
      evalPureStarWord F.toPureWightmanField4D (wT_c ++ wF_c) := by
    let tagged : List ((Bool × Fin d × TestFn4D) × Bool) :=
      (List.finRange k).map fun j => ((b j, α j, poincareTestAct (poincareTrans (x j)) (hcut j)), mask j)
    have hmap_all : tagged.map Prod.fst = wAll_c := by
      refine List.ext_getElem (by simp [tagged, wAll_c]) fun i h1 h2 => by simp [tagged, wAll_c]
    have hmap_T : (tagged.filter (·.2)).map Prod.fst = wT_c := by
      dsimp only [tagged, wT_c, idxT]; rw [List.filter_map, List.map_map]; rfl
    have hmap_F : (tagged.filter (!·.2)).map Prod.fst = wF_c := by
      dsimp only [tagged, wF_c, idxF]; rw [List.filter_map, List.map_map]; rfl
    rw [← wordApply_vac, ← wordApply_vac, ← hmap_all, ← hmap_T, ← hmap_F]
    refine word_partition_eq_append_of_spacelike F.toPureWightmanField4D hcomm tagged ?_ _
    intro p hp q hq hpT hqF
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hp
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hq
    have hmk0 : x j + mkMomentum 0 0 = x j := by ext μ; fin_cases μ <;> simp [mkMomentum]
    simpa [hcut, hmk0] using spacelikeSeparated_cutoff_timeShift hr hr_eq hd_R
      (t := 0) (by simp; linarith) (htime i j) (hsep i j hpT hqF) (h i) (h j)
  -- Spectral-gap decay for `W(wT_c ++ wF_c) - W(wT_c) * W(wF_c)`
  have hsp_err : ‖wordVacExpect F.toPureWightmanField4D wAll_c -
      wordVacExpect F.toPureWightmanField4D wT_c * wordVacExpect F.toPureWightmanField4D wF_c‖ ≤
      C_sp * (1 + D) ^ deg * (1 + d_sep)⁻¹ ^ M := by
    have hsep_shift : ∀ t : ℝ, |t| < d_sep / 4 →
        ∀ p ∈ wT_c, ∀ q ∈ (wF_c.map fun q => (q.1, q.2.1, poincareTestAct (poincareTrans (mkMomentum t 0)) q.2.2)),
          ∀ u ∈ tsupport (p.2.2 : Momentum → ℂ), ∀ v ∈ tsupport (q.2.2 : Momentum → ℂ),
            (u - v) ∈ SpacelikeSet := by
      intro t ht p hp q hq
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hp
      obtain ⟨q₀, hq₀, rfl⟩ := List.mem_map.mp hq
      obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hq₀
      have hiT : mask i = true := (List.mem_filter.mp hi).2
      have hjF : mask j = false := by simpa using (List.mem_filter.mp hj).2
      have hact : poincareTestAct (poincareTrans (mkMomentum t 0)) (poincareTestAct (poincareTrans (x j)) (hcut j)) =
          poincareTestAct (poincareTrans (x j + mkMomentum t 0)) (cutoffTestFn4D hr (h j)) := by
        ext y; simp [poincareTestAct_apply, poincareTrans, inv_one, sl2Act_one, hcut, sub_sub, add_comm]
      rw [hact]
      exact spacelikeSeparated_cutoff_timeShift hr hr_eq hd_R ht (htime i j) (hsep i j hiT hjF) (h i) (h j)
    have hbase := twoCluster_cutoff_spectral_bound F hcomm M hCgap_nn (R' := d_sep / 4) (by linarith)
      (fun hu₁ hv₁ hu₂ hv₂ hc => hgap_bd (R' := d_sep / 4) (by linarith) hu₁ hv₁ hu₂ hv₂ hc)
      wT_c wF_c hsep_shift
    have hadj_T_eq : wordAdj wT_c = List.ofFn fun i : Fin nT =>
        (!(b (eT_adj i)), α (eT_adj i), poincareTestAct (poincareTrans (x (eT_adj i))) (cutoffTestFn4D hr (conjTestFn (h (eT_adj i))))) :=
      wordAdj_map_cutoff b α h x hr idxT
    have hadj_F_eq : wordAdj wF_c = List.ofFn fun i : Fin nF =>
        (!(b (eF_adj i)), α (eF_adj i), poincareTestAct (poincareTrans (x (eF_adj i))) (cutoffTestFn4D hr (conjTestFn (h (eF_adj i))))) :=
      wordAdj_map_cutoff b α h x hr idxF
    have hu1_bd : ‖(evalPureStarWord F.toPureWightmanField4D (wordAdj wT_c) : H)‖ ≤ C_Ta * (1 + D) ^ d_Ta := by
      rw [hadj_T_eq]
      exact (hbd_Ta (fun i => x (eT_adj i)) hr hD hr3 (fun i j => hdiam (eT_adj i) (eT_adj j))).2.1
    have hv1_bd : ‖(evalPureStarWord F.toPureWightmanField4D wF_c : H)‖ ≤ C_F * (1 + D) ^ d_F := by
      dsimp only [wF_c]; rw [hofFn_F hcut]
      exact (hbd_F (fun i => x (eF i)) hr hD hr3 (fun i j => hdiam (eF i) (eF j))).2.1
    have hu2_bd : ‖(evalPureStarWord F.toPureWightmanField4D (wordAdj wF_c) : H)‖ ≤ C_Fa * (1 + D) ^ d_Fa := by
      rw [hadj_F_eq]
      exact (hbd_Fa (fun i => x (eF_adj i)) hr hD hr3 (fun i j => hdiam (eF_adj i) (eF_adj j))).2.1
    have hv2_bd : ‖(evalPureStarWord F.toPureWightmanField4D wT_c : H)‖ ≤ C_T * (1 + D) ^ d_T := by
      dsimp only [wT_c]; rw [hofFn_T hcut]
      exact (hbd_T (fun i => x (eT i)) hr hD hr3 (fun i j => hdiam (eT i) (eT j))).2.1
    have hvec_sum :
        4 * ‖(evalPureStarWord F.toPureWightmanField4D (wordAdj wT_c) : H)‖ *
            ‖(evalPureStarWord F.toPureWightmanField4D wF_c : H)‖ +
        4 * ‖(evalPureStarWord F.toPureWightmanField4D (wordAdj wF_c) : H)‖ *
            ‖(evalPureStarWord F.toPureWightmanField4D wT_c : H)‖ ≤
          (4 * C_Ta * C_F + 4 * C_Fa * C_T) * (1 + D) ^ deg := by
      have h1 : 4 * ‖(evalPureStarWord F.toPureWightmanField4D (wordAdj wT_c) : H)‖ *
            ‖(evalPureStarWord F.toPureWightmanField4D wF_c : H)‖ ≤ 4 * C_Ta * C_F * (1 + D) ^ deg := by
        calc _ ≤ 4 * (C_Ta * (1 + D) ^ d_Ta) * (C_F * (1 + D) ^ d_F) := by
              rw [mul_assoc, mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul hu1_bd hv1_bd (norm_nonneg _) (by positivity)) (by norm_num)
          _ = 4 * C_Ta * C_F * (1 + D) ^ (d_Ta + d_F) := by rw [pow_add]; ring
          _ ≤ 4 * C_Ta * C_F * (1 + D) ^ deg :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1D_ge1 (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) (by positivity)
      have h2 : 4 * ‖(evalPureStarWord F.toPureWightmanField4D (wordAdj wF_c) : H)‖ *
            ‖(evalPureStarWord F.toPureWightmanField4D wT_c : H)‖ ≤ 4 * C_Fa * C_T * (1 + D) ^ deg := by
        calc _ ≤ 4 * (C_Fa * (1 + D) ^ d_Fa) * (C_T * (1 + D) ^ d_T) := by
              rw [mul_assoc, mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul hu2_bd hv2_bd (norm_nonneg _) (by positivity)) (by norm_num)
          _ = 4 * C_Fa * C_T * (1 + D) ^ (d_Fa + d_T) := by rw [pow_add]; ring
          _ ≤ 4 * C_Fa * C_T * (1 + D) ^ deg :=
              mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h1D_ge1 (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) (by positivity)
      linarith
    have h4pow : (1 + d_sep / 4)⁻¹ ^ M ≤ (4 : ℝ) ^ M * (1 + d_sep)⁻¹ ^ M := by
      rw [← mul_pow]; refine pow_le_pow_left₀ (by positivity) ?_ M
      rw [← div_eq_mul_inv, inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]; linarith
    have hW_eq : wordVacExpect F.toPureWightmanField4D wAll_c =
        wordVacExpect F.toPureWightmanField4D (wT_c ++ wF_c) := by
      unfold wordVacExpect; rw [hwAll_c_eq]
    rw [hW_eq]
    calc _ ≤ C_gap * ((4 * C_Ta * C_F + 4 * C_Fa * C_T) * (1 + D) ^ deg) * ((4 : ℝ) ^ M * (1 + d_sep)⁻¹ ^ M) :=
          hbase.trans (mul_le_mul (mul_le_mul_of_nonneg_left hvec_sum hCgap_nn) h4pow (by positivity) (by positivity))
      _ = C_sp * (1 + D) ^ deg * (1 + d_sep)⁻¹ ^ M := by dsimp only [C_sp]; ring
  have hcomb := norm_add_le
    ((wordVacExpect F.toPureWightmanField4D wAll - wordVacExpect F.toPureWightmanField4D wT * wordVacExpect F.toPureWightmanField4D wF) -
     (wordVacExpect F.toPureWightmanField4D wAll_c - wordVacExpect F.toPureWightmanField4D wT_c * wordVacExpect F.toPureWightmanField4D wF_c))
    (wordVacExpect F.toPureWightmanField4D wAll_c - wordVacExpect F.toPureWightmanField4D wT_c * wordVacExpect F.toPureWightmanField4D wF_c)
  rw [sub_add_cancel] at hcomb
  calc ‖wordVacExpect F.toPureWightmanField4D wAll - wordVacExpect F.toPureWightmanField4D wT * wordVacExpect F.toPureWightmanField4D wF‖
      ≤ (C_cut + C_sp) * (1 + D) ^ deg * (1 + d_sep)⁻¹ ^ M := by linarith [hcomb, hcut_err, hsp_err]
    _ ≤ max C_small (C_cut + C_sp) * (1 + D) ^ deg * (1 + d_sep)⁻¹ ^ M :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)) (by positivity)


end
end SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D
