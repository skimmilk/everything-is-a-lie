/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.WightmanSmearLimit

/-!
# Unconditional `n`-Point Wightman Positivity and Hermiticity

From `regStateTube_inner_vacuum`, `regStateTube_inner_holOp_space`, `regTube_smear_tendsto_uncondTube`,
and `dirHDTemperedWightman_boundary_value`, proves unconditionally for ALL `m > 0` and `lam ≥ 0`:
1. **`phi4R2HDWightman_positivity`:** for every finite family `(c r, n r, f r)` (`r : Fin N`,
   `c r : ℂ`, `n r : ℕ`, `f r : Fin (n r) → TestFnR2`),
   `(∑ r, ∑ s, star (c r) * c s * phi4R2HDWightman (n r + n s) (appendRevTest (f r) (f s))).im = 0`
   and `0 ≤ (∑ r, ∑ s, star (c r) * c s * phi4R2HDWightman (n r + n s) (appendRevTest (f r) (f s))).re`.
2. **`phi4R2HDWightman_hermitian`:** for every `n : ℕ` and `f : Fin n → TestFnR2`,
   `star (phi4R2HDWightman n f) = phi4R2HDWightman n (fun i => f (Fin.rev i))`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory Filter Complex

noncomputable section

section WightmanPositivity

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

/-! ### 1. Smeared Regularized OS Vectors and Unconditional Wightman Positivity -/

private def regWightmanApprox (ε : ℝ) (hε : 0 < ε) (δ : ℝ) : (n : ℕ) → (Fin n → TestFnR2) → ℂ
  | 0 => fun _ => 1
  | k + 1 => fun g => ∫ z : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((g i).toFun (z i) : ℂ)) *
      regTube hm hlam k ε hε (minkRegDiff δ z)

private def uncondWightmanApprox (δ : ℝ) : (n : ℕ) → (Fin n → TestFnR2) → ℂ
  | 0 => fun _ => 1
  | k + 1 => fun g => ∫ z : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((g i).toFun (z i) : ℂ)) *
      uncondTube hm hlam k (minkRegDiff δ z)

private def stateAt (ε : ℝ) (hε : 0 < ε) (δ : ℝ) {d : ℕ} (x : Fin (d + 1) → ℝ × ℝ) :
    DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) :=
  let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
  dirHDTransferHolC m hm lam hlam hMB (((δ / 2 : ℝ) : ℂ) + I * ((x 0).1 : ℂ))
    (dirHDSpaceUnitaryC m hm lam hlam hMB (x 0).2
      (regStateTube hm hlam d ε hε (tubeToLC (minkRegDiff δ x))))

private def smearState (ε : ℝ) (hε : 0 < ε) (δ : ℝ) :
    (n : ℕ) → (Fin n → TestFnR2) →
      DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam)
  | 0 => fun _ => dirHDOSVacuumC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam)
  | d + 1 => fun f => ∫ x : Fin (d + 1) → ℝ × ℝ, (∏ i : Fin (d + 1), ((f i).toFun (x i) : ℂ)) •
      stateAt hm hlam ε hε δ x

private lemma stateAt_continuous {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {δ : ℝ} (hδ : 0 < δ) (d : ℕ) :
    Continuous (stateAt hm hlam ε hε δ (d := d)) := by
  let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
  rw [continuous_iff_continuousAt]; intro x₀
  have h1 : Continuous (fun x : Fin (d + 1) → ℝ × ℝ => regStateTube hm hlam d ε hε (tubeToLC (minkRegDiff δ x))) :=
    (regStateTube_differentiableOn hm hlam d hε hε1).continuousOn.comp_continuous
      ((differentiable_tubeToLC d).continuous.comp (minkRegDiff_continuous δ)) fun x =>
        tubeToLC_mem_rightPolytube (minkRegDiff_mem_forwardTube hδ x)
  have h2 : Continuous (fun x : Fin (d + 1) → ℝ × ℝ =>
      dirHDSpaceUnitaryC m hm lam hlam hMB (x 0).2 (regStateTube hm hlam d ε hε (tubeToLC (minkRegDiff δ x)))) := by
    rw [continuous_iff_continuousAt]; intro y₀
    rw [Metric.continuousAt_iff]; intro γ hγ
    have hu_cont := (dirHDSpaceUnitaryC_strong_continuous hMB
      (regStateTube hm hlam d ε hε (tubeToLC (minkRegDiff δ y₀)))).continuousAt (x := (y₀ 0).2)
    obtain ⟨η₁, hη₁, hb₁⟩ := Metric.continuousAt_iff.mp (h1.continuousAt (x := y₀)) (γ / 2) (half_pos hγ)
    obtain ⟨η₂, hη₂, hb₂⟩ := Metric.continuousAt_iff.mp hu_cont (γ / 2) (half_pos hγ)
    refine ⟨min η₁ η₂, lt_min hη₁ hη₂, fun y hy => ?_⟩
    have hsplit : dist (dirHDSpaceUnitaryC m hm lam hlam hMB (y 0).2 (regStateTube hm hlam d ε hε (tubeToLC (minkRegDiff δ y))))
        (dirHDSpaceUnitaryC m hm lam hlam hMB (y₀ 0).2 (regStateTube hm hlam d ε hε (tubeToLC (minkRegDiff δ y₀)))) ≤
        dist (dirHDSpaceUnitaryC m hm lam hlam hMB (y 0).2 (regStateTube hm hlam d ε hε (tubeToLC (minkRegDiff δ y))))
          (dirHDSpaceUnitaryC m hm lam hlam hMB (y 0).2 (regStateTube hm hlam d ε hε (tubeToLC (minkRegDiff δ y₀)))) +
        dist (dirHDSpaceUnitaryC m hm lam hlam hMB (y 0).2 (regStateTube hm hlam d ε hε (tubeToLC (minkRegDiff δ y₀))))
          (dirHDSpaceUnitaryC m hm lam hlam hMB (y₀ 0).2 (regStateTube hm hlam d ε hε (tubeToLC (minkRegDiff δ y₀)))) :=
      dist_triangle _ _ _
    have hd1 : dist (dirHDSpaceUnitaryC m hm lam hlam hMB (y 0).2 (regStateTube hm hlam d ε hε (tubeToLC (minkRegDiff δ y))))
        (dirHDSpaceUnitaryC m hm lam hlam hMB (y 0).2 (regStateTube hm hlam d ε hε (tubeToLC (minkRegDiff δ y₀)))) < γ / 2 := by
      rw [LinearIsometryEquiv.dist_map]; exact hb₁ (lt_of_lt_of_le hy (min_le_left _ _))
    have hy2 : dist (y 0).2 (y₀ 0).2 < η₂ := by
      have h0 := (dist_le_pi_dist y y₀ 0).trans_lt (lt_of_lt_of_le hy (min_le_right _ _))
      rw [Prod.dist_eq] at h0; exact (le_max_right _ _).trans_lt h0
    linarith [hb₂ hy2]
  have hz_cont : Continuous (fun x : Fin (d + 1) → ℝ × ℝ => ((δ / 2 : ℝ) : ℂ) + I * ((x 0).1 : ℂ)) := by fun_prop
  have hT_cont : ContinuousAt (fun x : Fin (d + 1) → ℝ × ℝ =>
      dirHDTransferHolC m hm lam hlam hMB (((δ / 2 : ℝ) : ℂ) + I * ((x 0).1 : ℂ))) x₀ :=
    ((dirHDTransferHolC_differentiableOn hMB).continuousOn.continuousAt
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds (by simp [hδ]))).comp hz_cont.continuousAt
  exact hT_cont.clm_apply (h2.continuousAt (x := x₀))

private lemma smearState_integrand_integrable {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    {d : ℕ} (f : Fin (d + 1) → TestFnR2) :
    Integrable (fun x : Fin (d + 1) → ℝ × ℝ => (∏ i : Fin (d + 1), ((f i).toFun (x i) : ℂ)) •
      stateAt hm hlam ε hε δ x) volume := by
  have hcont : Continuous (fun x : Fin (d + 1) → ℝ × ℝ =>
      (∏ i : Fin (d + 1), ((f i).toFun (x i) : ℂ)) • stateAt hm hlam ε hε δ x) :=
    (continuous_finsetProd Finset.univ fun i _ =>
      Complex.continuous_ofReal.comp ((f i).continuous.comp (continuous_apply i))).smul
    (stateAt_continuous hm hlam hε hε1 hδ d)
  exact hcont.integrable_of_hasCompactSupport
    (HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi fun i => (f i).hasCompactSupport) fun x hx i _ =>
      subset_tsupport _ fun h0 => hx (by
        change (∏ j : Fin (d + 1), ((f j).toFun (x j) : ℂ)) • stateAt hm hlam ε hε δ x = 0
        rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0]), zero_smul]))

private lemma dirHDSpaceUnitaryC_vacuum (a : ℝ) :
    let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
    dirHDSpaceUnitaryC m hm lam hlam hMB a (dirHDOSVacuumC m hm lam hlam hMB) =
      dirHDOSVacuumC m hm lam hlam hMB := by
  intro hMB
  change HilbertComplexification.complexifyCLM (dirHDSpaceCLM m hm lam hlam hMB a)
    (HilbertComplexification.ofReal (dirHDOSVacuum m hm lam hlam hMB)) = _
  rw [HilbertComplexification.complexifyCLM_ofReal]
  congr 1; exact dirHDSpaceUnitary_vacuum hMB a

private lemma dirHDTransferHolC_comm_space (z : ℂ) (hz : 0 < z.re) (a : ℝ)
    (u : DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam)) :
    let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
    dirHDTransferHolC m hm lam hlam hMB z (dirHDSpaceUnitaryC m hm lam hlam hMB a u) =
      dirHDSpaceUnitaryC m hm lam hlam hMB a (dirHDTransferHolC m hm lam hlam hMB z u) := by
  intro hMB
  exact (dirHDTransferSemigroupC m hm lam hlam hMB).holOp_comm (fun t ht v => by
    ext <;> exact dirHDTransferCLM_comm_spaceUnitary hMB a ht _) hz u

private lemma stateAt_inner {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    {d₁ d₂ : ℕ} (x : Fin (d₁ + 1) → ℝ × ℝ) (y : Fin (d₂ + 1) → ℝ × ℝ) :
    ⟪stateAt hm hlam ε hε δ x, stateAt hm hlam ε hε δ y⟫_ℂ =
      regTube hm hlam (d₁ + 1 + d₂) ε hε
        (minkRegDiff δ (Fin.append (fun i => x (Fin.rev i)) y ∘ finCongr (by omega))) := by
  let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
  let S := dirHDTransferSemigroupC m hm lam hlam hMB
  let z₁ : ℂ := ((δ / 2 : ℝ) : ℂ) + I * ((x 0).1 : ℂ)
  let z₂ : ℂ := ((δ / 2 : ℝ) : ℂ) + I * ((y 0).1 : ℂ)
  have hz₁ : 0 < z₁.re := by simp [z₁, hδ]
  have hz₂ : 0 < z₂.re := by simp [z₂, hδ]
  have hz₁s : 0 < (star z₁).re := by simp [z₁, hδ]
  have hcut_eq : star z₁ + z₂ = ((δ : ℝ) : ℂ) + I * (((y 0).1 - (x 0).1 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp [z₁, z₂]
    · simp [z₁, z₂]; ring
  have hcut_pos : 0 < (star z₁ + z₂).re := by rw [hcut_eq]; simp [hδ]
  unfold stateAt; dsimp only
  rw [← (dirHDTransferHolC m hm lam hlam hMB z₁).adjoint_inner_right]
  have hadj : (dirHDTransferHolC m hm lam hlam hMB z₁).adjoint =
      dirHDTransferHolC m hm lam hlam hMB (star z₁) := S.holOp_adjoint hz₁
  rw [hadj]
  change ⟪dirHDSpaceUnitaryC m hm lam hlam hMB (x 0).2 (regStateTube hm hlam d₁ ε hε (tubeToLC (minkRegDiff δ x))),
    S.holOp (star z₁) (S.holOp z₂ (dirHDSpaceUnitaryC m hm lam hlam hMB (y 0).2
      (regStateTube hm hlam d₂ ε hε (tubeToLC (minkRegDiff δ y)))))⟫_ℂ = _
  rw [← ContinuousLinearMap.comp_apply, ← S.holOp_add hz₁s hz₂]
  have hsymm : ∀ u v, ⟪dirHDSpaceUnitaryC m hm lam hlam hMB (x 0).2 u, v⟫_ℂ =
      ⟪u, dirHDSpaceUnitaryC m hm lam hlam hMB (-(x 0).2) v⟫_ℂ := fun u v => by
    have hinv : dirHDSpaceUnitaryC m hm lam hlam hMB (x 0).2
        (dirHDSpaceUnitaryC m hm lam hlam hMB (-(x 0).2) v) = v :=
      (dirHDSpaceUnitaryC m hm lam hlam hMB (x 0).2).apply_symm_apply v
    conv_lhs => rw [← hinv]
    exact LinearIsometryEquiv.inner_map_map _ _ _
  rw [hsymm]
  change ⟪regStateTube hm hlam d₁ ε hε (tubeToLC (minkRegDiff δ x)),
    dirHDSpaceUnitaryC m hm lam hlam hMB (-(x 0).2) (dirHDTransferHolC m hm lam hlam hMB (star z₁ + z₂)
      (dirHDSpaceUnitaryC m hm lam hlam hMB (y 0).2 (regStateTube hm hlam d₂ ε hε (tubeToLC (minkRegDiff δ y)))))⟫_ℂ = _
  rw [← dirHDTransferHolC_comm_space hm hlam (star z₁ + z₂) hcut_pos (-(x 0).2)]
  have hsp_add : ∀ u, dirHDSpaceUnitaryC m hm lam hlam hMB (-(x 0).2)
      (dirHDSpaceUnitaryC m hm lam hlam hMB (y 0).2 u) =
      dirHDSpaceUnitaryC m hm lam hlam hMB ((y 0).2 - (x 0).2) u := fun u => by
    change dirHDSpaceCLMC m hm lam hlam hMB (-(x 0).2) (dirHDSpaceCLMC m hm lam hlam hMB (y 0).2 u) =
      dirHDSpaceCLMC m hm lam hlam hMB ((y 0).2 - (x 0).2) u
    rw [← ContinuousLinearMap.comp_apply, dirHDSpaceCLMC, dirHDSpaceCLMC, dirHDSpaceCLMC,
      ← HilbertComplexification.complexifyCLM_comp, ← dirHDSpaceCLM_add, neg_add_eq_sub]
  rw [hsp_add, regStateTube_inner_holOp_space hm hlam d₁ d₂ hε hε1
    (minkRegDiff_mem_forwardTube hδ x) hcut_pos ((y 0).2 - (x 0).2) (minkRegDiff_mem_forwardTube hδ y)]
  congr 1; funext j
  unfold concatTube minkRegDiff
  split_ifs with h1 h2
  · have hcast1 : (finCongr (by omega : d₁ + 1 + d₂ + 1 = d₁ + 1 + (d₂ + 1)) j.succ) =
        Fin.castAdd (d₂ + 1) ⟨j.1 + 1, by omega⟩ := Fin.ext rfl
    have hcast2 : (finCongr (by omega : d₁ + 1 + d₂ + 1 = d₁ + 1 + (d₂ + 1)) j.castSucc) =
        Fin.castAdd (d₂ + 1) ⟨j.1, by omega⟩ := Fin.ext rfl
    simp only [Function.comp_apply, hcast1, hcast2, Fin.append_left]
    have hr1 : (Fin.rev (⟨j.1, h1⟩ : Fin d₁)).castSucc = Fin.rev (⟨j.1 + 1, by omega⟩ : Fin (d₁ + 1)) := by
      ext; simp [Fin.val_rev]
    have hr2 : (Fin.rev (⟨j.1, h1⟩ : Fin d₁)).succ = Fin.rev (⟨j.1, by omega⟩ : Fin (d₁ + 1)) := by
      ext; simp [Fin.val_rev]; omega
    rw [hr1, hr2]; apply Prod.ext
    · simp only [map_add, Complex.conj_ofReal, map_mul, Complex.conj_I]; push_cast; ring
    · simp only [Complex.conj_ofReal]; push_cast; ring
  · have hcast1 : (finCongr (by omega : d₁ + 1 + d₂ + 1 = d₁ + 1 + (d₂ + 1)) j.succ) =
        Fin.natAdd (d₁ + 1) 0 := Fin.ext (by simp; omega)
    have hcast2 : (finCongr (by omega : d₁ + 1 + d₂ + 1 = d₁ + 1 + (d₂ + 1)) j.castSucc) =
        Fin.castAdd (d₂ + 1) ⟨d₁, by omega⟩ := Fin.ext (by simp; omega)
    simp only [Function.comp_apply, hcast1, hcast2, Fin.append_left, Fin.append_right]
    have hrev_last : Fin.rev (⟨d₁, by omega⟩ : Fin (d₁ + 1)) = 0 := by ext; simp [Fin.val_rev]
    rw [hrev_last, hcut_eq]
  · have hcast1 : (finCongr (by omega : d₁ + 1 + d₂ + 1 = d₁ + 1 + (d₂ + 1)) j.succ) =
        Fin.natAdd (d₁ + 1) (⟨j.1 - (d₁ + 1), by omega⟩ : Fin d₂).succ := Fin.ext (by simp; omega)
    have hcast2 : (finCongr (by omega : d₁ + 1 + d₂ + 1 = d₁ + 1 + (d₂ + 1)) j.castSucc) =
        Fin.natAdd (d₁ + 1) (⟨j.1 - (d₁ + 1), by omega⟩ : Fin d₂).castSucc := Fin.ext (by simp; omega)
    simp only [Function.comp_apply, hcast1, hcast2, Fin.append_right]

private lemma regWightmanApprox_congr {ε : ℝ} (hε : 0 < ε) (δ : ℝ)
    {n₁ n₂ : ℕ} (hn : n₁ = n₂) (a : Fin n₁ → TestFnR2) (b : Fin n₂ → TestFnR2)
    (hab : ∀ i : Fin n₁, a i = b (i.cast hn)) :
    regWightmanApprox hm hlam ε hε δ n₁ a = regWightmanApprox hm hlam ε hε δ n₂ b := by
  subst hn; congr 1; funext i; exact hab i

private lemma regWightmanApprox_tendsto_uncond {δ : ℝ} (hδ : 0 < δ) (n : ℕ) (g : Fin n → TestFnR2) :
    Tendsto (fun q : ℕ =>
        let ε : ℝ := (1 : ℝ) / ((q : ℝ) + 1)
        have hε : 0 < ε := by positivity
        regWightmanApprox hm hlam ε hε δ n g)
      atTop (𝓝 (uncondWightmanApprox hm hlam δ n g)) := by
  cases n with
  | zero => exact tendsto_const_nhds
  | succ k => exact regTube_smear_tendsto_uncondTube hm hlam k hδ g

private lemma uncondWightmanApprox_tendsto_wightman (n : ℕ) (g : Fin n → TestFnR2) :
    Tendsto (fun q : ℕ => uncondWightmanApprox hm hlam (1 / ((q : ℝ) + 1)) n g)
      atTop (𝓝 (phi4R2HDWightman hm hlam n g)) := by
  cases n with
  | zero => exact tendsto_const_nhds
  | succ k =>
    refine (dirHDTemperedWightman_boundary_value (unconditionalDirHDNPointOSLaplaceRep hm hlam k).data g).congr fun q => ?_
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only; congr 1
    exact unconditionalDirHDNPointOSLaplaceRep_tube_eq hm hlam k (minkRegDiff_mem_forwardTube (by positivity) z)

private lemma smearState_inner {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {δ : ℝ} (hδ : 0 < δ)
    (a b : ℕ) (f : Fin a → TestFnR2) (g : Fin b → TestFnR2) :
    ⟪smearState hm hlam ε hε δ a f, smearState hm hlam ε hε δ b g⟫_ℂ =
      regWightmanApprox hm hlam ε hε δ (a + b) (appendRevTest f g) := by
  let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
  cases a with
  | zero =>
    cases b with
    | zero =>
      simp [smearState, regWightmanApprox, inner_self_eq_norm_sq_to_K, dirHDOSVacuumC_norm]
    | succ d₂ =>
      have h0_eq : regWightmanApprox hm hlam ε hε δ (0 + (d₂ + 1)) (appendRevTest f g) =
          regWightmanApprox hm hlam ε hε δ (d₂ + 1) g :=
        regWightmanApprox_congr hm hlam hε δ (Nat.zero_add _) _ _ fun i => by
          have hi : i = Fin.natAdd 0 (i.cast (Nat.zero_add _)) := Fin.ext (by simp)
          conv_lhs => rw [hi]
          exact Fin.append_right _ _ _
      rw [h0_eq]
      simp only [smearState, regWightmanApprox]
      change (innerSL ℂ (dirHDOSVacuumC m hm lam hlam hMB))
        (∫ x : Fin (d₂ + 1) → ℝ × ℝ, (∏ i : Fin (d₂ + 1), ((g i).toFun (x i) : ℂ)) • stateAt hm hlam ε hε δ x) = _
      rw [← (innerSL ℂ (dirHDOSVacuumC m hm lam hlam hMB)).integral_comp_comm
        (smearState_integrand_integrable hm hlam hε hε1 hδ g)]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      simp only [innerSL_apply_apply, inner_smul_right]
      congr 1
      unfold stateAt dirHDTransferHolC; dsimp only
      rw [← ((dirHDTransferSemigroupC m hm lam hlam hMB).holOp _).adjoint_inner_left,
        (dirHDTransferSemigroupC m hm lam hlam hMB).holOp_adjoint (by simp [hδ])]
      change ⟪dirHDTransferHolC m hm lam hlam hMB _ (dirHDOSVacuumC m hm lam hlam hMB), _⟫_ℂ = _
      rw [dirHDTransferHolC_vacuum hMB (by simp [hδ])]
      have hsp : ⟪dirHDOSVacuumC m hm lam hlam hMB, dirHDSpaceUnitaryC m hm lam hlam hMB (y 0).2
          (regStateTube hm hlam d₂ ε hε (tubeToLC (minkRegDiff δ y)))⟫_ℂ =
          ⟪dirHDOSVacuumC m hm lam hlam hMB, regStateTube hm hlam d₂ ε hε (tubeToLC (minkRegDiff δ y))⟫_ℂ := by
        conv_lhs => rw [← dirHDSpaceUnitaryC_vacuum hm hlam (y 0).2]
        exact LinearIsometryEquiv.inner_map_map _ _ _
      exact hsp
  | succ d₁ =>
    cases b with
    | zero =>
      have hf_eq : regWightmanApprox hm hlam ε hε δ (d₁ + 1 + 0) (appendRevTest f g) =
          regWightmanApprox hm hlam ε hε δ (d₁ + 1) (fun i => f (Fin.rev i)) :=
        regWightmanApprox_congr hm hlam hε δ (Nat.add_zero _) _ _ fun i => by
          have hi : i = Fin.castAdd 0 (i.cast (Nat.add_zero _)) := Fin.ext rfl
          conv_lhs => rw [hi]
          exact Fin.append_left _ _ _
      rw [hf_eq]
      simp only [smearState, regWightmanApprox]
      have hint_f := smearState_integrand_integrable hm hlam hε hε1 hδ f
      have hcomm := (innerSL ℂ (dirHDOSVacuumC m hm lam hlam hMB)).integral_comp_comm hint_f
      rw [← inner_conj_symm]
      change Complex.conjCLE.toContinuousLinearMap ((innerSL ℂ (dirHDOSVacuumC m hm lam hlam hMB))
        (∫ x : Fin (d₁ + 1) → ℝ × ℝ, (∏ i : Fin (d₁ + 1), ((f i).toFun (x i) : ℂ)) • stateAt hm hlam ε hε δ x)) = _
      rw [← hcomm, ← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
        ((innerSL ℂ (dirHDOSVacuumC m hm lam hlam hMB)).integrable_comp hint_f)]
      let eRev : (Fin (d₁ + 1) → ℝ × ℝ) ≃ᵐ (Fin (d₁ + 1) → ℝ × ℝ) :=
        MeasurableEquiv.piCongrLeft (fun _ : Fin (d₁ + 1) => ℝ × ℝ) Fin.revPerm
      have hmp : MeasurePreserving eRev volume volume := MeasureTheory.measurePreserving_piCongrLeft
        (fun _ : Fin (d₁ + 1) => (volume : Measure (ℝ × ℝ))) Fin.revPerm
      symm; rw [← hmp.integral_comp' (f := eRev)]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      have hex (i : Fin (d₁ + 1)) : eRev x i = x (Fin.rev i) := by
        have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin (d₁ + 1) => ℝ × ℝ) Fin.revPerm x (Fin.rev i)
        change Equiv.piCongrLeft (fun _ : Fin (d₁ + 1) => ℝ × ℝ) Fin.revPerm x i = x (Fin.rev i)
        rwa [show Fin.revPerm (Fin.rev i) = i from Fin.rev_rev i] at h
      have hprod : (∏ i : Fin (d₁ + 1), ((f (Fin.rev i)).toFun (eRev x i) : ℂ)) =
          starRingEnd ℂ (∏ i : Fin (d₁ + 1), ((f i).toFun (x i) : ℂ)) := by
        rw [map_prod]; simp_rw [Complex.conj_ofReal, hex]
        exact Equiv.prod_comp Fin.revPerm fun i => ((f i).toFun (x i) : ℂ)
      dsimp only
      change _ = starRingEnd ℂ _
      simp only [innerSL_apply_apply, inner_smul_right, map_mul, inner_conj_symm]
      rw [hprod]; congr 1
      have hvac_l : ⟪stateAt hm hlam ε hε δ x, dirHDOSVacuumC m hm lam hlam hMB⟫_ℂ =
          ⟪regStateTube hm hlam d₁ ε hε (tubeToLC (minkRegDiff δ x)), dirHDOSVacuumC m hm lam hlam hMB⟫_ℂ := by
        unfold stateAt dirHDTransferHolC; dsimp only
        rw [← ((dirHDTransferSemigroupC m hm lam hlam hMB).holOp _).adjoint_inner_right,
          (dirHDTransferSemigroupC m hm lam hlam hMB).holOp_adjoint (by simp [hδ])]
        change ⟪_, dirHDTransferHolC m hm lam hlam hMB _ (dirHDOSVacuumC m hm lam hlam hMB)⟫_ℂ = _
        rw [dirHDTransferHolC_vacuum hMB (by simp [hδ])]
        conv_lhs => rw [← dirHDSpaceUnitaryC_vacuum hm hlam (x 0).2]
        exact LinearIsometryEquiv.inner_map_map _ _ _
      rw [hvac_l, regStateTube_inner_vacuum hm hlam d₁ hε hε1 (minkRegDiff_mem_forwardTube hδ x)]
      congr 1; funext j
      have hs1 : (Fin.rev j).succ = Fin.rev j.castSucc := by ext; simp [Fin.val_rev]; omega
      have hs2 : (Fin.rev j).castSucc = Fin.rev j.succ := by ext; simp [Fin.val_rev]
      unfold minkRegDiff revConjSpace; rw [hex, hex, ← hs1, ← hs2]
      apply Prod.ext
      · simp only [map_add, Complex.conj_ofReal, map_mul, Complex.conj_I]; push_cast; ring
      · simp only [Complex.conj_ofReal]; push_cast; ring
    | succ d₂ =>
      simp only [smearState]
      have hint_f := smearState_integrand_integrable hm hlam hε hε1 hδ f
      have hint_g := smearState_integrand_integrable hm hlam hε hε1 hδ g
      have h1 : ⟪∫ x, (∏ i, ((f i).toFun (x i) : ℂ)) • stateAt hm hlam ε hε δ x,
            ∫ y, (∏ j, ((g j).toFun (y j) : ℂ)) • stateAt hm hlam ε hε δ y⟫_ℂ =
          ∫ x, (∏ i, ((f i).toFun (x i) : ℂ)) *
            (∫ y, (∏ j, ((g j).toFun (y j) : ℂ)) * ⟪stateAt hm hlam ε hε δ x, stateAt hm hlam ε hε δ y⟫_ℂ) := by
        let V := ∫ y, (∏ j, ((g j).toFun (y j) : ℂ)) • stateAt hm hlam ε hε δ y
        rw [← inner_conj_symm]
        change Complex.conjCLE.toContinuousLinearMap ((innerSL ℂ V) (∫ x, (∏ i, ((f i).toFun (x i) : ℂ)) • stateAt hm hlam ε hε δ x)) = _
        rw [← (innerSL ℂ V).integral_comp_comm hint_f,
          ← Complex.conjCLE.toContinuousLinearMap.integral_comp_comm ((innerSL ℂ V).integrable_comp hint_f)]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        change starRingEnd ℂ _ = _
        simp only [innerSL_apply_apply, inner_smul_right, map_mul, map_prod, Complex.conj_ofReal, inner_conj_symm]
        congr 1
        change (innerSL ℂ (stateAt hm hlam ε hε δ x))
          (∫ y, (∏ j, ((g j).toFun (y j) : ℂ)) • stateAt hm hlam ε hε δ y) = _
        rw [← (innerSL ℂ (stateAt hm hlam ε hε δ x)).integral_comp_comm hint_g]
        exact integral_congr_ae (ae_of_all _ fun y => by simp)
      rw [h1]
      have h2 : (∫ x : Fin (d₁ + 1) → ℝ × ℝ, (∏ i : Fin (d₁ + 1), ((f i).toFun (x i) : ℂ)) *
            (∫ y : Fin (d₂ + 1) → ℝ × ℝ, (∏ j : Fin (d₂ + 1), ((g j).toFun (y j) : ℂ)) *
              ⟪stateAt hm hlam ε hε δ x, stateAt hm hlam ε hε δ y⟫_ℂ)) =
          ∫ p : (Fin (d₁ + 1) → ℝ × ℝ) × (Fin (d₂ + 1) → ℝ × ℝ),
            ((∏ i : Fin (d₁ + 1), ((f i).toFun (p.1 i) : ℂ)) * (∏ j : Fin (d₂ + 1), ((g j).toFun (p.2 j) : ℂ))) *
              ⟪stateAt hm hlam ε hε δ p.1, stateAt hm hlam ε hε δ p.2⟫_ℂ := by
        rw [Measure.volume_eq_prod, integral_prod]
        · exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun y => by ring))
        · have hcont : Continuous (fun p : (Fin (d₁ + 1) → ℝ × ℝ) × (Fin (d₂ + 1) → ℝ × ℝ) =>
              ((∏ i : Fin (d₁ + 1), ((f i).toFun (p.1 i) : ℂ)) * (∏ j : Fin (d₂ + 1), ((g j).toFun (p.2 j) : ℂ))) *
                ⟪stateAt hm hlam ε hε δ p.1, stateAt hm hlam ε hε δ p.2⟫_ℂ) :=
            (((continuous_finsetProd Finset.univ fun i _ =>
                Complex.continuous_ofReal.comp ((f i).continuous.comp ((continuous_apply i).comp continuous_fst))).mul
              (continuous_finsetProd Finset.univ fun j _ =>
                Complex.continuous_ofReal.comp ((g j).continuous.comp ((continuous_apply j).comp continuous_snd)))).mul
              ((stateAt_continuous hm hlam hε hε1 hδ d₁).comp continuous_fst |>.inner
                ((stateAt_continuous hm hlam hε hε1 hδ d₂).comp continuous_snd)))
          exact hcont.integrable_of_hasCompactSupport
            (HasCompactSupport.of_support_subset_isCompact
              ((isCompact_univ_pi fun i => (f i).hasCompactSupport).prod (isCompact_univ_pi fun j => (g j).hasCompactSupport))
              fun p hp => ⟨fun i _ => subset_tsupport _ fun h0 => hp (by
                  change ((∏ r, ((f r).toFun (p.1 r) : ℂ)) * _) * _ = 0
                  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0]), zero_mul, zero_mul]),
                fun j _ => subset_tsupport _ fun h0 => hp (by
                  change (_ * (∏ r, ((g r).toFun (p.2 r) : ℂ))) * _ = 0
                  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [h0]), mul_zero, zero_mul])⟩)
      rw [h2]
      let eRev : (Fin (d₁ + 1) → ℝ × ℝ) ≃ᵐ (Fin (d₁ + 1) → ℝ × ℝ) :=
        MeasurableEquiv.piCongrLeft (fun _ : Fin (d₁ + 1) => ℝ × ℝ) Fin.revPerm
      let eProd : (Fin (d₁ + 1) → ℝ × ℝ) × (Fin (d₂ + 1) → ℝ × ℝ) ≃ᵐ
          (Fin (d₁ + 1) ⊕ Fin (d₂ + 1) → ℝ × ℝ) :=
        (MeasurableEquiv.prodCongr eRev (MeasurableEquiv.refl _)).trans
          (MeasurableEquiv.sumPiEquivProdPi fun _ : Fin (d₁ + 1) ⊕ Fin (d₂ + 1) => ℝ × ℝ).symm
      let eAll : (Fin (d₁ + 1) → ℝ × ℝ) × (Fin (d₂ + 1) → ℝ × ℝ) ≃ᵐ
          (Fin (d₁ + 1 + (d₂ + 1)) → ℝ × ℝ) :=
        eProd.trans (MeasurableEquiv.piCongrLeft (fun _ : Fin (d₁ + 1 + (d₂ + 1)) => ℝ × ℝ) finSumFinEquiv)
      have hmp : MeasurePreserving eAll volume volume := by
        have h1mp := MeasureTheory.measurePreserving_piCongrLeft
          (fun _ : Fin (d₁ + 1) => (volume : Measure (ℝ × ℝ))) Fin.revPerm
        have h2mp : MeasurePreserving (MeasurableEquiv.prodCongr eRev (MeasurableEquiv.refl (Fin (d₂ + 1) → ℝ × ℝ))) volume volume := by
          rw [Measure.volume_eq_prod]; exact h1mp.prod (MeasurePreserving.id _)
        have h3mp : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi
            fun _ : Fin (d₁ + 1) ⊕ Fin (d₂ + 1) => ℝ × ℝ).symm volume volume :=
          (MeasureTheory.measurePreserving_sumPiEquivProdPi (fun _ : Fin (d₁ + 1) ⊕ Fin (d₂ + 1) => (volume : Measure (ℝ × ℝ)))).symm
        have h4mp := MeasureTheory.measurePreserving_piCongrLeft
          (fun _ : Fin (d₁ + 1 + (d₂ + 1)) => (volume : Measure (ℝ × ℝ))) finSumFinEquiv
        exact h4mp.comp (h3mp.comp h2mp)
      have hreg_eq : regWightmanApprox hm hlam ε hε δ (d₁ + 1 + (d₂ + 1)) (appendRevTest f g) =
          ∫ z : Fin (d₁ + 1 + (d₂ + 1)) → ℝ × ℝ,
            (∏ i : Fin (d₁ + 1 + (d₂ + 1)), ((appendRevTest f g i).toFun (z i) : ℂ)) *
              regTube hm hlam (d₁ + 1 + d₂) ε hε (minkRegDiff δ (z ∘ finCongr (by omega))) := by
        change ∫ z : Fin (d₁ + 1 + d₂ + 1) → ℝ × ℝ,
            (∏ i : Fin (d₁ + 1 + d₂ + 1), ((appendRevTest f g i).toFun (z i) : ℂ)) *
              regTube hm hlam (d₁ + 1 + d₂) ε hε (minkRegDiff δ z) = _
        rfl
      rw [hreg_eq, ← hmp.integral_comp' (f := eAll)]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      dsimp only
      have heAll_eq : eAll p = Fin.append (fun i => p.1 (Fin.rev i)) p.2 := by
        funext i
        refine Fin.addCases (fun a => ?_) (fun b => ?_) i
        · have h1 := Equiv.piCongrLeft_apply_apply (fun _ : Fin (d₁ + 1 + (d₂ + 1)) => ℝ × ℝ)
            finSumFinEquiv (eProd p) (Sum.inl a)
          have h2 : finSumFinEquiv (Sum.inl a) = Fin.castAdd (d₂ + 1) a := rfl
          rw [h2] at h1
          change Equiv.piCongrLeft (fun _ : Fin (d₁ + 1 + (d₂ + 1)) => ℝ × ℝ) finSumFinEquiv (eProd p) (Fin.castAdd (d₂ + 1) a) = _
          rw [h1, Fin.append_left]
          change eRev p.1 a = p.1 (Fin.rev a)
          have h3 := Equiv.piCongrLeft_apply_apply (fun _ : Fin (d₁ + 1) => ℝ × ℝ) Fin.revPerm p.1 (Fin.rev a)
          change Equiv.piCongrLeft (fun _ : Fin (d₁ + 1) => ℝ × ℝ) Fin.revPerm p.1 a = p.1 (Fin.rev a)
          rwa [show Fin.revPerm (Fin.rev a) = a from Fin.rev_rev a] at h3
        · have h1 := Equiv.piCongrLeft_apply_apply (fun _ : Fin (d₁ + 1 + (d₂ + 1)) => ℝ × ℝ)
            finSumFinEquiv (eProd p) (Sum.inr b)
          have h2 : finSumFinEquiv (Sum.inr b) = Fin.natAdd (d₁ + 1) b := rfl
          rw [h2] at h1
          change Equiv.piCongrLeft (fun _ : Fin (d₁ + 1 + (d₂ + 1)) => ℝ × ℝ) finSumFinEquiv (eProd p) (Fin.natAdd (d₁ + 1) b) = _
          rw [h1, Fin.append_right]; rfl
      rw [heAll_eq, stateAt_inner hm hlam hε hε1 hδ p.1 p.2]
      congr 1; symm
      rw [Fin.prod_univ_add]
      congr 1
      · have hleft : (∏ i : Fin (d₁ + 1), ((appendRevTest f g (Fin.castAdd (d₂ + 1) i)).toFun
            (Fin.append (fun a => p.1 (Fin.rev a)) p.2 (Fin.castAdd (d₂ + 1) i)) : ℂ)) =
            ∏ i : Fin (d₁ + 1), ((f (Fin.rev i)).toFun (p.1 (Fin.rev i)) : ℂ) :=
          Finset.prod_congr rfl fun i _ => by simp only [appendRevTest, Fin.append_left]
        rw [hleft]
        exact Equiv.prod_comp Fin.revPerm fun i => ((f i).toFun (p.1 i) : ℂ)
      · exact Finset.prod_congr rfl fun j _ => by simp only [appendRevTest, Fin.append_right]

/-- **Unconditional `n`-Point Wightman Positivity:** for EVERY `m > 0`, `lam ≥ 0`, and EVERY
finite sequence of complex coefficients `c r`, arities `n r`, and arbitrary `TestFnR2` tuples `f r`,
the Wightman inner-product matrix sum is real and nonnegative. -/
theorem phi4R2HDWightman_positivity {N : ℕ} (c : Fin N → ℂ) (n : Fin N → ℕ)
    (f : (r : Fin N) → Fin (n r) → TestFnR2) :
    (∑ r : Fin N, ∑ s : Fin N, starRingEnd ℂ (c r) * c s *
      phi4R2HDWightman hm hlam (n r + n s) (appendRevTest (f r) (f s))).im = 0 ∧
    0 ≤ (∑ r : Fin N, ∑ s : Fin N, starRingEnd ℂ (c r) * c s *
      phi4R2HDWightman hm hlam (n r + n s) (appendRevTest (f r) (f s))).re := by
  have hclosed : IsClosed {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} :=
    (isClosed_eq Complex.continuous_im continuous_const).inter (isClosed_le continuous_const Complex.continuous_re)
  have hstep_δ (δ : ℝ) (hδ : 0 < δ) :
      (∑ r : Fin N, ∑ s : Fin N, starRingEnd ℂ (c r) * c s *
        uncondWightmanApprox hm hlam δ (n r + n s) (appendRevTest (f r) (f s))) ∈ {z : ℂ | z.im = 0 ∧ 0 ≤ z.re} := by
    have htend : Tendsto (fun q : ℕ =>
        let ε : ℝ := (1 : ℝ) / ((q : ℝ) + 1)
        have hε : 0 < ε := by positivity
        ∑ r : Fin N, ∑ s : Fin N, starRingEnd ℂ (c r) * c s *
          regWightmanApprox hm hlam ε hε δ (n r + n s) (appendRevTest (f r) (f s)))
        atTop (𝓝 (∑ r : Fin N, ∑ s : Fin N, starRingEnd ℂ (c r) * c s *
          uncondWightmanApprox hm hlam δ (n r + n s) (appendRevTest (f r) (f s)))) :=
      tendsto_finsetSum _ fun r _ => tendsto_finsetSum _ fun s _ =>
        tendsto_const_nhds.mul (regWightmanApprox_tendsto_uncond hm hlam hδ (n r + n s) (appendRevTest (f r) (f s)))
    refine hclosed.mem_of_tendsto htend (Eventually.of_forall fun q => ?_)
    dsimp only
    let ε : ℝ := (1 : ℝ) / ((q : ℝ) + 1)
    have hε : 0 < ε := by dsimp only [ε]; positivity
    have hε1 : ε ≤ 1 := by
      dsimp only [ε]; exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) q]) (by positivity)
    let Ψ := ∑ r : Fin N, c r • smearState hm hlam ε hε δ (n r) (f r)
    have hsum_eq : (∑ r : Fin N, ∑ s : Fin N, starRingEnd ℂ (c r) * c s *
          regWightmanApprox hm hlam ε hε δ (n r + n s) (appendRevTest (f r) (f s))) = ⟪Ψ, Ψ⟫_ℂ := by
      dsimp only [Ψ]
      rw [sum_inner]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [inner_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [inner_smul_left, inner_smul_right, smearState_inner hm hlam hε hε1 hδ (n r) (n s) (f r) (f s)]
      change starRingEnd ℂ (c r) * c s * _ = starRingEnd ℂ (c r) * (c s * _); ring
    rw [hsum_eq]
    exact ⟨inner_self_im (𝕜 := ℂ) Ψ, inner_self_nonneg (𝕜 := ℂ) (x := Ψ)⟩
  have htend_δ : Tendsto (fun k : ℕ =>
      ∑ r : Fin N, ∑ s : Fin N, starRingEnd ℂ (c r) * c s *
        uncondWightmanApprox hm hlam (1 / ((k : ℝ) + 1)) (n r + n s) (appendRevTest (f r) (f s)))
      atTop (𝓝 (∑ r : Fin N, ∑ s : Fin N, starRingEnd ℂ (c r) * c s *
        phi4R2HDWightman hm hlam (n r + n s) (appendRevTest (f r) (f s)))) :=
    tendsto_finsetSum _ fun r _ => tendsto_finsetSum _ fun s _ =>
      tendsto_const_nhds.mul (uncondWightmanApprox_tendsto_wightman hm hlam (n r + n s) (appendRevTest (f r) (f s)))
  exact hclosed.mem_of_tendsto htend_δ (Eventually.of_forall fun k : ℕ => hstep_δ (1 / ((k : ℝ) + 1)) (by positivity))

/-- **Unconditional `n`-Point Wightman Hermiticity:**
`star (W_n(f)) = W_n(f ∘ Fin.rev)` for ALL `n : ℕ`, `f : Fin n → TestFnR2`, `m > 0`, `lam ≥ 0`. -/
theorem phi4R2HDWightman_hermitian (n : ℕ) (f : Fin n → TestFnR2) :
    starRingEnd ℂ (phi4R2HDWightman hm hlam n f) =
      phi4R2HDWightman hm hlam n (fun i => f (Fin.rev i)) := by
  cases n with
  | zero => simp [phi4R2HDWightman]
  | succ k =>
    have hlim_l := (Complex.continuous_conj.tendsto _).comp
      (dirHDTemperedWightman_boundary_value (unconditionalDirHDNPointOSLaplaceRep hm hlam k).data f)
    have hlim_r := dirHDTemperedWightman_boundary_value
      (unconditionalDirHDNPointOSLaplaceRep hm hlam k).data (fun i => f (Fin.rev i))
    have hstep (q : ℕ) :
        starRingEnd ℂ (∫ z : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((f i).toFun (z i) : ℂ)) *
          dirHDTemperedTube (unconditionalDirHDNPointOSLaplaceRep hm hlam k).data (minkRegDiff (1 / ((q : ℝ) + 1)) z)) =
        ∫ z : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((f (Fin.rev i)).toFun (z i) : ℂ)) *
          dirHDTemperedTube (unconditionalDirHDNPointOSLaplaceRep hm hlam k).data (minkRegDiff (1 / ((q : ℝ) + 1)) z) := by
      let δ : ℝ := 1 / ((q : ℝ) + 1)
      have hδ : 0 < δ := by dsimp only [δ]; positivity
      have hl_uncond : (∫ z, (∏ i, ((f i).toFun (z i) : ℂ)) *
          dirHDTemperedTube (unconditionalDirHDNPointOSLaplaceRep hm hlam k).data (minkRegDiff δ z)) =
          uncondWightmanApprox hm hlam δ (k + 1) f :=
        integral_congr_ae (ae_of_all _ fun z => congr_arg _
          (unconditionalDirHDNPointOSLaplaceRep_tube_eq hm hlam k (minkRegDiff_mem_forwardTube hδ z)))
      have hr_uncond : (∫ z, (∏ i, ((f (Fin.rev i)).toFun (z i) : ℂ)) *
          dirHDTemperedTube (unconditionalDirHDNPointOSLaplaceRep hm hlam k).data (minkRegDiff δ z)) =
          uncondWightmanApprox hm hlam δ (k + 1) (fun i => f (Fin.rev i)) :=
        integral_congr_ae (ae_of_all _ fun z => congr_arg _
          (unconditionalDirHDNPointOSLaplaceRep_tube_eq hm hlam k (minkRegDiff_mem_forwardTube hδ z)))
      rw [hl_uncond, hr_uncond]
      have ht1 := (Complex.continuous_conj.tendsto _).comp (regTube_smear_tendsto_uncondTube hm hlam k hδ f)
      have ht2 := regTube_smear_tendsto_uncondTube hm hlam k hδ (fun i => f (Fin.rev i))
      refine tendsto_nhds_unique (ht1.congr fun r => ?_) ht2
      dsimp only
      let ε : ℝ := (1 : ℝ) / ((r : ℝ) + 1)
      have hε : 0 < ε := by dsimp only [ε]; positivity
      have hε1 : ε ≤ 1 := by
        dsimp only [ε]; exact div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) r]) (by positivity)
      have h0f := smearState_inner hm hlam hε hε1 hδ 0 (k + 1) Fin.elim0 f
      have hf0 := smearState_inner hm hlam hε hε1 hδ (k + 1) 0 f Fin.elim0
      have h0_eq : regWightmanApprox hm hlam ε hε δ (0 + (k + 1)) (appendRevTest Fin.elim0 f) =
          regWightmanApprox hm hlam ε hε δ (k + 1) f :=
        regWightmanApprox_congr hm hlam hε δ (Nat.zero_add _) _ _ fun i => by
          have hi : i = Fin.natAdd 0 (i.cast (Nat.zero_add _)) := Fin.ext (by simp)
          conv_lhs => rw [hi]
          exact Fin.append_right _ _ _
      have hf_eq : regWightmanApprox hm hlam ε hε δ (k + 1 + 0) (appendRevTest f Fin.elim0) =
          regWightmanApprox hm hlam ε hε δ (k + 1) (fun i => f (Fin.rev i)) :=
        regWightmanApprox_congr hm hlam hε δ (Nat.add_zero _) _ _ fun i => by
          have hi : i = Fin.castAdd 0 (i.cast (Nat.add_zero _)) := Fin.ext rfl
          conv_lhs => rw [hi]
          exact Fin.append_left _ _ _
      have heq0 : starRingEnd ℂ (regWightmanApprox hm hlam ε hε δ (k + 1) f) =
          regWightmanApprox hm hlam ε hε δ (k + 1) (fun i => f (Fin.rev i)) := by
        rw [← h0_eq, ← hf_eq, ← h0f, ← hf0, inner_conj_symm]
      exact heq0
    exact tendsto_nhds_unique (hlim_l.congr hstep) hlim_r

end WightmanPositivity

end

end SymmetryPhysics.QFT2D.Phi42D
