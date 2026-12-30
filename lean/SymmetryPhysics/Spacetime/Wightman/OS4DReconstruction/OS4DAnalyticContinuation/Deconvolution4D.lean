/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.DeconvolutionSymm4D

/-!
# Unconditional Deconvolved Momentum Distribution `osMomDist4D`

Constructs the canonical `ε`-independent tempered distribution `osMomDist4D E m : SchwartzConfig m →L[ℂ] ℂ`
on momentum space `Fin m → Momentum` for any `E : OS1975SchwingerSystem4D` via the absolutely summable
dyadic deconvolution series:
```lean
osMomDist4D E m ψ = ∑' r : ℕ, regMomDist4D E m (deconvEps_pos m r) (deconvEps_le_one m r) (deconvWeight4DCLM m r ψ)
```
Proves:
1. Uniform seminorm continuity (`osMomDist4D : SchwartzConfig m →L[ℂ] ℂ`).
2. Half-space support (`osMomDist4D_eq_zero_of_disjoint_halfSpace`).
3. Exact deconvolution identity (`osMomDist4D_regMult4DCLM`):
   `osMomDist4D E m (regMult4DCLM m hε ψ) = regMomDist4D E m hε hε1 ψ` for ALL `ε ∈ (0, 1]`
   and ALL `ψ : SchwartzConfig m`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
open SymmetryPhysics.QFT2D.Phi42D
open MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical

noncomputable section

/-- Individual `r`-th dyadic deconvolution summand. -/
def osMomDist4D_term (E : OS1975SchwingerSystem4D) (m r : ℕ) (ψ : SchwartzConfig m) : ℂ :=
  regMomDist4D E m (deconvEps_pos m r) (deconvEps_le_one m r) (deconvWeight4DCLM m r ψ)

/-- Geometric `2⁻¹ ^ r` seminorm bound on `osMomDist4D_term E m r ψ`, uniform in `r` and `ψ`! -/
lemma norm_osMomDist4D_term_le (E : OS1975SchwingerSystem4D) (m : ℕ) :
    ∃ (C : ℝ) (s : Finset (ℕ × ℕ)), 0 ≤ C ∧
      ∀ (r : ℕ) (ψ : SchwartzConfig m),
        ‖osMomDist4D_term E m r ψ‖ ≤
          C * ((2 : ℝ)⁻¹ ^ r) * ∑ kl ∈ s, SchwartzMap.seminorm ℂ kl.1 kl.2 ψ := by
  obtain ⟨C_m, s_m, hCm_nn, hreg⟩ := regMomDist4D_seminorm_bound E m
  let D : ℕ := regTubeN E m + 1
  choose C_kl hCkl_nn hCkl using fun kl : ℕ × ℕ => deconvWeight4DCLM_seminorm_decay m D kl.1 kl.2
  let s : Finset (ℕ × ℕ) :=
    s_m.biUnion fun kl => (Finset.range (kl.2 + 1)).biUnion fun i => {(kl.1, i), (kl.1 + D, i)}
  let C_shell : ℝ := ∑ kl ∈ s_m, C_kl kl
  let C : ℝ := C_m * (16 * ((m : ℝ) + 1)) ^ regTubeN E m * C_shell
  have hCsh_nn : 0 ≤ C_shell := Finset.sum_nonneg fun kl _ => hCkl_nn kl
  have hC_nn : 0 ≤ C := mul_nonneg (mul_nonneg hCm_nn (by positivity)) hCsh_nn
  refine ⟨C, s, hC_nn, fun r ψ => ?_⟩
  unfold osMomDist4D_term
  have h1 := hreg (deconvEps_pos m r) (deconvEps_le_one m r) (deconvWeight4DCLM m r ψ)
  have heps : (deconvEps m r)⁻¹ ^ regTubeN E m ≤
      (16 * ((m : ℝ) + 1)) ^ regTubeN E m * ((2 : ℝ) ^ r) ^ regTubeN E m := by
    calc (deconvEps m r)⁻¹ ^ regTubeN E m
        ≤ (16 * ((m : ℝ) + 1) * (2 : ℝ) ^ r) ^ regTubeN E m :=
          pow_le_pow_left₀ (inv_nonneg.mpr (deconvEps_pos m r).le) (deconvEps_inv_le m r) _
      _ = (16 * ((m : ℝ) + 1)) ^ regTubeN E m * ((2 : ℝ) ^ r) ^ regTubeN E m := mul_pow _ _ _
  have hsum_le : ∑ kl ∈ s_m, SchwartzMap.seminorm ℂ kl.1 kl.2 (deconvWeight4DCLM m r ψ) ≤
      C_shell * ((2 : ℝ)⁻¹ ^ r) ^ D * ∑ pq ∈ s, SchwartzMap.seminorm ℂ pq.1 pq.2 ψ := by
    have hterm (kl : ℕ × ℕ) (hkl : kl ∈ s_m) :
        SchwartzMap.seminorm ℂ kl.1 kl.2 (deconvWeight4DCLM m r ψ) ≤
          C_kl kl * ((2 : ℝ)⁻¹ ^ r) ^ D * ∑ pq ∈ s, SchwartzMap.seminorm ℂ pq.1 pq.2 ψ := by
      refine (hCkl kl r ψ).trans (mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hCkl_nn kl) (by positivity)))
      -- Each `seminorm kl.1 i ψ + seminorm (kl.1 + D) i ψ` is bounded by `∑ pq ∈ s, ...`!
      have hpart : ∑ i ∈ Finset.range (kl.2 + 1),
            (SchwartzMap.seminorm ℂ kl.1 i ψ + SchwartzMap.seminorm ℂ (kl.1 + D) i ψ) ≤
          ∑ pq ∈ s, SchwartzMap.seminorm ℂ pq.1 pq.2 ψ := by
        -- Use disjointness of the `i`-fibers? Even easier: `Finset.sum_add_distrib` and `Finset.sum_le_sum_of_subset`!
        rw [Finset.sum_add_distrib]
        have hsub1 : (Finset.range (kl.2 + 1)).image (fun i => (kl.1, i)) ⊆ s := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          exact Finset.mem_biUnion.mpr ⟨kl, hkl, Finset.mem_biUnion.mpr ⟨i, hi, by simp⟩⟩
        have hsub2 : (Finset.range (kl.2 + 1)).image (fun i => (kl.1 + D, i)) ⊆ s := by
          intro x hx; rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          exact Finset.mem_biUnion.mpr ⟨kl, hkl, Finset.mem_biUnion.mpr ⟨i, hi, by simp⟩⟩
        have hdisj : Disjoint ((Finset.range (kl.2 + 1)).image (fun i => (kl.1, i)))
            ((Finset.range (kl.2 + 1)).image (fun i => (kl.1 + D, i))) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rcases Finset.mem_image.mp hx1 with ⟨i, _, rfl⟩
          rcases Finset.mem_image.mp hx2 with ⟨j, _, heq⟩
          have hfst := congrArg Prod.fst heq
          dsimp only [D] at hfst; omega
        have h1' : ∑ i ∈ Finset.range (kl.2 + 1), SchwartzMap.seminorm ℂ kl.1 i ψ =
            ∑ pq ∈ (Finset.range (kl.2 + 1)).image (fun i => (kl.1, i)), SchwartzMap.seminorm ℂ pq.1 pq.2 ψ := by
          rw [Finset.sum_image]; intro a _ b _ h; exact congrArg Prod.snd h
        have h2' : ∑ i ∈ Finset.range (kl.2 + 1), SchwartzMap.seminorm ℂ (kl.1 + D) i ψ =
            ∑ pq ∈ (Finset.range (kl.2 + 1)).image (fun i => (kl.1 + D, i)), SchwartzMap.seminorm ℂ pq.1 pq.2 ψ := by
          rw [Finset.sum_image]; intro a _ b _ h; exact congrArg Prod.snd h
        rw [h1', h2', ← Finset.sum_union hdisj]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.union_subset hsub1 hsub2) fun _ _ _ => apply_nonneg _ _
      exact hpart
    calc ∑ kl ∈ s_m, SchwartzMap.seminorm ℂ kl.1 kl.2 (deconvWeight4DCLM m r ψ)
        ≤ ∑ kl ∈ s_m, (C_kl kl * ((2 : ℝ)⁻¹ ^ r) ^ D * ∑ pq ∈ s, SchwartzMap.seminorm ℂ pq.1 pq.2 ψ) :=
          Finset.sum_le_sum hterm
      _ = C_shell * ((2 : ℝ)⁻¹ ^ r) ^ D * ∑ pq ∈ s, SchwartzMap.seminorm ℂ pq.1 pq.2 ψ := by
          dsimp only [C_shell]; rw [Finset.sum_mul, Finset.sum_mul]
  have hcancel : ((2 : ℝ) ^ r) ^ regTubeN E m * ((2 : ℝ)⁻¹ ^ r) ^ D = (2 : ℝ)⁻¹ ^ r := by
    dsimp only [D]; rw [pow_succ, ← mul_assoc, ← mul_pow, ← mul_pow,
      mul_inv_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow, one_pow, one_mul]
  refine h1.trans ?_
  have hstep := mul_le_mul (mul_le_mul_of_nonneg_left heps hCm_nn) hsum_le
    (Finset.sum_nonneg fun _ _ => apply_nonneg _ _) (mul_nonneg hCm_nn (by positivity))
  exact hstep.trans_eq (by
    calc C_m * ((16 * ((m : ℝ) + 1)) ^ regTubeN E m * ((2 : ℝ) ^ r) ^ regTubeN E m) *
          (C_shell * ((2 : ℝ)⁻¹ ^ r) ^ D * ∑ pq ∈ s, SchwartzMap.seminorm ℂ pq.1 pq.2 ψ)
        = C * (((2 : ℝ) ^ r) ^ regTubeN E m * ((2 : ℝ)⁻¹ ^ r) ^ D) * ∑ pq ∈ s, SchwartzMap.seminorm ℂ pq.1 pq.2 ψ := by
          dsimp only [C]; ring
      _ = C * ((2 : ℝ)⁻¹ ^ r) * ∑ pq ∈ s, SchwartzMap.seminorm ℂ pq.1 pq.2 ψ := by rw [hcancel])

lemma summable_osMomDist4D_term (E : OS1975SchwingerSystem4D) (m : ℕ) (ψ : SchwartzConfig m) :
    Summable (fun r : ℕ => osMomDist4D_term E m r ψ) := by
  obtain ⟨C, s, hC_nn, hbd⟩ := norm_osMomDist4D_term_le E m
  have hgeom : Summable (fun r : ℕ => (C * ∑ kl ∈ s, SchwartzMap.seminorm ℂ kl.1 kl.2 ψ) * ((2 : ℝ)⁻¹ ^ r)) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  exact Summable.of_norm_bounded hgeom fun r => (hbd r ψ).trans_eq (by ring)

/-- Underlying linear functional of `osMomDist4D E m`. -/
def osMomDist4D_fun (E : OS1975SchwingerSystem4D) (m : ℕ) (ψ : SchwartzConfig m) : ℂ :=
  ∑' r : ℕ, osMomDist4D_term E m r ψ

/-- **Unconditional Deconvolved Momentum Distribution `osMomDist4D E m : SchwartzConfig m →L[ℂ] ℂ`.** -/
def osMomDist4D (E : OS1975SchwingerSystem4D) (m : ℕ) : SchwartzConfig m →L[ℂ] ℂ :=
  let L : SchwartzConfig m →ₗ[ℂ] ℂ :=
    { toFun := osMomDist4D_fun E m
      map_add' := fun ψ₁ ψ₂ => by
        unfold osMomDist4D_fun
        have hadd : (fun r => osMomDist4D_term E m r (ψ₁ + ψ₂)) =
            fun r => osMomDist4D_term E m r ψ₁ + osMomDist4D_term E m r ψ₂ :=
          funext fun r => by simp [osMomDist4D_term]
        rw [hadd, (summable_osMomDist4D_term E m ψ₁).tsum_add (summable_osMomDist4D_term E m ψ₂)]
      map_smul' := fun c ψ => by
        unfold osMomDist4D_fun
        have hsm : (fun r => osMomDist4D_term E m r (c • ψ)) = fun r => c * osMomDist4D_term E m r ψ :=
          funext fun r => by simp [osMomDist4D_term, smul_eq_mul]
        rw [hsm, tsum_mul_left]; rfl }
  have hcont : Continuous L := by
    refine WithSeminorms.continuous_of_isBounded (schwartz_withSeminorms ℂ (Fin m → Momentum) ℂ)
      (norm_withSeminorms ℂ ℂ) L fun _ => ?_
    obtain ⟨C, s, hC_nn, hbd⟩ := norm_osMomDist4D_term_le E m
    let K_nn : NNReal := ⟨2 * C * ((s.card : ℝ) + 1), by positivity⟩
    refine ⟨s, K_nn, fun ψ => ?_⟩
    change ‖osMomDist4D_fun E m ψ‖ ≤ (K_nn : ℝ) * (s.sup (schwartzSeminormFamily ℂ (Fin m → Momentum) ℂ)) ψ
    unfold osMomDist4D_fun
    have hgeom : Summable (fun r : ℕ => (C * ∑ kl ∈ s, SchwartzMap.seminorm ℂ kl.1 kl.2 ψ) * ((2 : ℝ)⁻¹ ^ r)) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
    have htsum_le : ‖∑' r : ℕ, osMomDist4D_term E m r ψ‖ ≤
        ∑' r : ℕ, (C * ∑ kl ∈ s, SchwartzMap.seminorm ℂ kl.1 kl.2 ψ) * ((2 : ℝ)⁻¹ ^ r) :=
      (norm_tsum_le_tsum_norm (summable_osMomDist4D_term E m ψ).norm).trans
        (Summable.tsum_le_tsum (fun r => (hbd r ψ).trans_eq (by ring))
          (summable_osMomDist4D_term E m ψ).norm hgeom)
    have hgeom_val : (∑' r : ℕ, (C * ∑ kl ∈ s, SchwartzMap.seminorm ℂ kl.1 kl.2 ψ) * ((2 : ℝ)⁻¹ ^ r)) =
        2 * C * ∑ kl ∈ s, SchwartzMap.seminorm ℂ kl.1 kl.2 ψ := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    have hsup_le : ∑ kl ∈ s, SchwartzMap.seminorm ℂ kl.1 kl.2 ψ ≤
        ((s.card : ℝ) + 1) * (s.sup (schwartzSeminormFamily ℂ (Fin m → Momentum) ℂ)) ψ := by
      have h1 : ∑ kl ∈ s, SchwartzMap.seminorm ℂ kl.1 kl.2 ψ ≤
          ∑ _kl ∈ s, (s.sup (schwartzSeminormFamily ℂ (Fin m → Momentum) ℂ)) ψ :=
        Finset.sum_le_sum fun kl hkl => Seminorm.le_def.mp (Finset.le_sup (f := schwartzSeminormFamily ℂ (Fin m → Momentum) ℂ) hkl) ψ
      rw [Finset.sum_const, nsmul_eq_mul] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith) (apply_nonneg _ _))
    refine (htsum_le.trans_eq hgeom_val).trans ?_
    calc 2 * C * ∑ kl ∈ s, SchwartzMap.seminorm ℂ kl.1 kl.2 ψ
        ≤ 2 * C * (((s.card : ℝ) + 1) * (s.sup (schwartzSeminormFamily ℂ (Fin m → Momentum) ℂ)) ψ) :=
          mul_le_mul_of_nonneg_left hsup_le (by linarith)
      _ = (K_nn : ℝ) * (s.sup (schwartzSeminormFamily ℂ (Fin m → Momentum) ℂ)) ψ := by
          rw [← mul_assoc]; rfl
  ⟨L, hcont⟩

lemma osMomDist4D_apply (E : OS1975SchwingerSystem4D) (m : ℕ) (ψ : SchwartzConfig m) :
    osMomDist4D E m ψ = ∑' r : ℕ, osMomDist4D_term E m r ψ := rfl

/-- `osMomDist4D E m` is supported in `HalfSpaceConfig m = {p | ∀ j, 0 ≤ p j 0}`. -/
theorem osMomDist4D_eq_zero_of_disjoint_halfSpace (E : OS1975SchwingerSystem4D) (m : ℕ)
    {ψ : SchwartzConfig m}
    (hdisj : Disjoint (tsupport (ψ : (Fin m → Momentum) → ℂ)) (HalfSpaceConfig m)) :
    osMomDist4D E m ψ = 0 := by
  rw [osMomDist4D_apply]
  have hzero (r : ℕ) : osMomDist4D_term E m r ψ = 0 := by
    unfold osMomDist4D_term
    refine regMomDist4D_eq_zero_of_disjoint_halfSpace E m (deconvEps_pos m r) (deconvEps_le_one m r) ?_
    refine hdisj.mono_left (closure_mono fun p hp => ?_)
    intro h0; exact hp (by
      unfold deconvWeight4DCLM
      rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_deconvWeight4D m r), smul_eq_mul, h0, mul_zero])
  simp_rw [hzero, tsum_zero]

/-- **Exact Deconvolution Identity:**
for ALL `ε ∈ (0, 1]` and ALL `ψ : SchwartzConfig m`,
`osMomDist4D E m (regMult4DCLM m hε ψ) = regMomDist4D E m hε hε1 ψ`! -/
theorem osMomDist4D_regMult4DCLM (E : OS1975SchwingerSystem4D) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (ψ : SchwartzConfig m) :
    osMomDist4D E m (regMult4DCLM m hε ψ) = regMomDist4D E m hε hε1 ψ := by
  have hterm (r : ℕ) : osMomDist4D_term E m r (regMult4DCLM m hε ψ) =
      regMomDist4D E m hε hε1 (dyadicShell4DCLM m r ψ) := by
    unfold osMomDist4D_term
    have hcomm : deconvWeight4DCLM m r (regMult4DCLM m hε ψ) =
        regMult4DCLM m hε (deconvWeight4DCLM m r ψ) := by
      ext p
      rw [deconvWeight4DCLM,
        SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_deconvWeight4D m r),
        regMult4DCLM_apply, regMult4DCLM_apply,
        SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_deconvWeight4D m r),
        smul_eq_mul, smul_eq_mul]; ring
    rw [hcomm, regMomDist4D_regMult4DCLM_symm E m (deconvEps_pos m r) (deconvEps_le_one m r) hε hε1,
      regMult4DCLM_deconvWeight4DCLM m r ψ,
      halfSpace_dist_smulLeft_cutoff (fun χ h => regMomDist4D_eq_zero_of_disjoint_halfSpace E m hε hε1 h)]
  have hsum := (summable_osMomDist4D_term E m (regMult4DCLM m hε ψ)).hasSum
  have htend1 : Tendsto (fun R : ℕ => ∑ r ∈ Finset.range (R + 1), osMomDist4D_term E m r (regMult4DCLM m hε ψ))
      atTop (𝓝 (osMomDist4D E m (regMult4DCLM m hε ψ))) := by
    have h1 := hsum.tendsto_sum_nat
    exact h1.comp (tendsto_add_atTop_nat 1)
  have htend2 : Tendsto (fun R : ℕ => ∑ r ∈ Finset.range (R + 1), osMomDist4D_term E m r (regMult4DCLM m hε ψ))
      atTop (𝓝 (regMomDist4D E m hε hε1 ψ)) := by
    have heq : (fun R : ℕ => ∑ r ∈ Finset.range (R + 1), osMomDist4D_term E m r (regMult4DCLM m hε ψ)) =
        fun R => regMomDist4D E m hε hε1 (∑ r ∈ Finset.range (R + 1), dyadicShell4DCLM m r ψ) :=
      funext fun R => by simp_rw [hterm, map_sum]
    rw [heq]
    exact ((regMomDist4D E m hε hε1).continuous.tendsto ψ).comp (tendsto_sum_dyadicShell4DCLM m ψ)
  exact tendsto_nhds_unique htend1 htend2

/-- Corollary: exact evaluation of `osMomDist4D E m` on `regMult4DCLM m hε (euclidWaveSchwartz m w hw g)`. -/
theorem osMomDist4D_eval_euclidWave_reg (E : OS1975SchwingerSystem4D) (m : ℕ)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {w : Fin m → ℂ} (hw : w ∈ RightPolytube (Fin m))
    (g : SchwartzMap (Fin m → Fin 3 → ℝ) ℂ) :
    osMomDist4D E m (regMult4DCLM m hε (euclidWaveSchwartz m w hw g)) =
      ∫ y : Fin m → Fin 3 → ℝ, g y * regTube4D E m ε hε w y := by
  rw [osMomDist4D_regMult4DCLM E m hε hε1, regMomDist4D_eval_euclidWave E m hε hε1 hw g]

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
