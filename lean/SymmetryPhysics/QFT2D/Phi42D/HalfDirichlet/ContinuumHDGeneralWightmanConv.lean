/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDGeneralWightmanRiemann

/-!
# Hilbert-Space Convolution Symmetry and Master Spectral-Measure Factorization

Uses `ContinuumHDGeneralWightmanRiemann` to prove:

1. **Hilbert-Space Convolution Symmetry (`dirHDOSMkC_bochner_conv_symm`):**
   for any `f, g : TestFnR2` supported in `(-R_f, R_f)²` and `(-R_g, R_g)²` (`1 ≤ R_f, R_g`) with
   positive shifts `c_f > R_f`, `c_g > R_g`, the Bochner convolution vectors
   `dirHDBochnerConvVec hMB f hcf u_g` and `dirHDBochnerConvVec hMB g hcg u_f` coincide in
   `DirHDOSHilbertC`.
2. **Bochner Spectral Measure Formula (`dirHDDiagMeasure_bochnerConvVec`):**
   proves `dirHDDiagMeasure hMB (dirHDBochnerConvVec hMB f hcf u) =
   (dirHDDiagMeasure hMB u).withDensity (e^{-2 c_f E} ‖euclidLF f z‖²)`.
3. **Master Spectral-Measure Factorization (`dirHDDiagMeasure_conv_factorization`):**
   deduces `(e^{-2 c_f E} ‖euclidLF f z‖²) dμ_{u_g} = (e^{-2 c_g E} ‖euclidLF g z‖²) dμ_{u_f}`
   for arbitrary compactly supported test functions `f, g : TestFnR2`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

section ConvFactorization

variable {m : ℝ} {hm : 0 < m} {lam : ℝ} {hlam : 0 ≤ lam}
variable (hMB : DirichletHDMonotoneAndBounded m hm lam hlam)

private lemma riemannConv_sub_supNorm_tendsto_zero {R_f R_g R_tot : ℕ} (hRf : 1 ≤ R_f) (hRg : 1 ≤ R_g)
    (f g : TestFnR2) (hf : f.SupportedIn R_f) (hg : g.SupportedIn R_g)
    {c_f c_g : ℝ} (hcf : (R_f : ℝ) < c_f) (hcg : (R_g : ℝ) < c_g)
    (hRtot : c_f + c_g + (R_f : ℝ) + (R_g : ℝ) + 1 < (R_tot : ℝ)) :
    Tendsto (fun N : ℕ => ((riemannConvPosTestFn f g hg hcf hcg N).fn -
      (riemannConvPosTestFn g f hf hcg hcf N).fn).supNorm) atTop (𝓝 0) := by
  have hRf_pos : (0 : ℝ) < (R_f : ℝ) := by exact_mod_cast (by omega : 0 < R_f)
  have hRg_pos : (0 : ℝ) < (R_g : ℝ) := by exact_mod_cast (by omega : 0 < R_g)
  rw [Metric.tendsto_nhds]; intro ε hε
  let K_x : Set (ℝ × ℝ) := Set.Icc (-(R_tot : ℝ)) (R_tot : ℝ) ×ˢ Set.Icc (-(R_tot : ℝ)) (R_tot : ℝ)
  let K_f : Set (ℝ × ℝ) := Set.Icc (-(R_f : ℝ)) (R_f : ℝ) ×ˢ Set.Icc (-(R_f : ℝ)) (R_f : ℝ)
  let K_g : Set (ℝ × ℝ) := Set.Icc (-(R_g : ℝ)) (R_g : ℝ) ×ˢ Set.Icc (-(R_g : ℝ)) (R_g : ℝ)
  let Φ_f : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p => f.toFun p.2 * g.toFun (p.1.1 - c_f - c_g - p.2.1, p.1.2 - p.2.2)
  let Φ_g : (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun p => g.toFun p.2 * f.toFun (p.1.1 - c_f - c_g - p.2.1, p.1.2 - p.2.2)
  have huc_f : UniformContinuousOn Φ_f (K_x ×ˢ K_f) :=
    ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)).uniformContinuousOn_of_continuous
      ((f.continuous.comp continuous_snd).mul (g.continuous.comp (by fun_prop))).continuousOn
  have huc_g : UniformContinuousOn Φ_g (K_x ×ˢ K_g) :=
    ((isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)).uniformContinuousOn_of_continuous
      ((g.continuous.comp continuous_snd).mul (f.continuous.comp (by fun_prop))).continuousOn
  obtain ⟨δ_f, hδ_f, huc_f'⟩ := Metric.uniformContinuousOn_iff.mp huc_f (ε / (4 * (2 * (R_f : ℝ)) ^ 2)) (by positivity)
  obtain ⟨δ_g, hδ_g, huc_g'⟩ := Metric.uniformContinuousOn_iff.mp huc_g (ε / (4 * (2 * (R_g : ℝ)) ^ 2)) (by positivity)
  obtain ⟨N₁, hN₁⟩ := exists_nat_gt (max (2 * (R_f : ℝ) / δ_f) (2 * (R_g : ℝ) / δ_g))
  refine Filter.eventually_atTop.mpr ⟨N₁, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (TestFnR2.supNorm_nonneg _)]
  refine (TestFnR2.supNorm_le _ fun x => ?_).trans_lt (show ε / 2 < ε by linarith)
  by_cases hx : x ∈ K_x
  · have hconv_eq : (∫ y in K_f, Φ_f (x, y)) = ∫ y in K_g, Φ_g (x, y) := by
      have hfull (R : ℕ) (h : TestFnR2) (hh : h.SupportedIn R) (φ : ℝ × ℝ → ℝ) :
          (∫ y in Set.Icc (-(R : ℝ)) (R : ℝ) ×ˢ Set.Icc (-(R : ℝ)) (R : ℝ), h.toFun y * φ y) =
          ∫ y : ℝ × ℝ, h.toFun y * φ y := by
        rw [← integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
        refine integral_congr_ae (ae_of_all _ fun y => ?_)
        by_cases hy : y ∈ Set.Icc (-(R : ℝ)) (R : ℝ) ×ˢ Set.Icc (-(R : ℝ)) (R : ℝ)
        · rw [Set.indicator_of_mem hy]
        · rw [Set.indicator_of_notMem hy]
          have h0 : h.toFun y = 0 := by
            refine hh y ?_
            simp only [Set.mem_prod, Set.mem_Icc, not_and_or, not_le] at hy
            rcases hy with (h1 | h1) | (h1 | h1)
            · exact Or.inl h1
            · exact Or.inr (Or.inl h1.le)
            · exact Or.inr (Or.inr (Or.inl h1))
            · exact Or.inr (Or.inr (Or.inr h1.le))
          simp [h0]
      rw [hfull R_f f hf, hfull R_g g hg]
      have hmp : MeasurePreserving (fun y : ℝ × ℝ => (x.1 - c_f - c_g - y.1, x.2 - y.2)) volume volume := by
        have hrew : (fun y : ℝ × ℝ => (x.1 - c_f - c_g - y.1, x.2 - y.2)) =
            (fun y : ℝ × ℝ => (x.1 - c_f - c_g, x.2) - y) := funext fun y => by ext <;> simp
        rw [hrew]; exact Measure.measurePreserving_sub_left volume (x.1 - c_f - c_g, x.2)
      rw [← hmp.integral_comp' (f := MeasurableEquiv.subLeft (x.1 - c_f - c_g, x.2))]
      refine integral_congr_ae (ae_of_all _ fun y => ?_)
      change f.toFun (x.1 - c_f - c_g - y.1, x.2 - y.2) *
        g.toFun (x.1 - c_f - c_g - (x.1 - c_f - c_g - y.1), x.2 - (x.2 - y.2)) = _
      have hback : (x.1 - c_f - c_g - (x.1 - c_f - c_g - y.1), x.2 - (x.2 - y.2)) = y := by ext <;> ring
      rw [hback, mul_comm]
    have hS_eq : (riemannConvPosTestFn f g hg hcf hcg N).fn.toFun x = riemannSum2D (R_f : ℝ) N (fun y => Φ_f (x, y)) := by
      unfold riemannConvPosTestFn posTestFnFinSum riemannSum2D
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [PosTestFnR2.translateTime, PosTestFnR2.translateSpace, testFnShiftPos,
        TestFnR2.translate_toFun, sub_zero, Φ_f, smul_eq_mul, mul_assoc]
      congr 2; congr 1; ext <;> ring
    have hT_eq : (riemannConvPosTestFn g f hf hcg hcf N).fn.toFun x = riemannSum2D (R_g : ℝ) N (fun y => Φ_g (x, y)) := by
      unfold riemannConvPosTestFn posTestFnFinSum riemannSum2D
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [PosTestFnR2.translateTime, PosTestFnR2.translateSpace, testFnShiftPos,
        TestFnR2.translate_toFun, sub_zero, Φ_g, smul_eq_mul, mul_assoc]
      congr 2; congr 1; ext <;> ring
    have hcell_bd {R : ℕ} (hRp : (0 : ℝ) < (R : ℝ)) {δ : ℝ} (hδ : 0 < δ)
        (hNlt : 2 * (R : ℝ) / ((N : ℝ) + 1) < δ)
        {Φ : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hΦc : Continuous fun y => Φ (x, y))
        (huc : ∀ a ∈ K_x ×ˢ (Set.Icc (-(R : ℝ)) (R : ℝ) ×ˢ Set.Icc (-(R : ℝ)) (R : ℝ)),
          ∀ b ∈ K_x ×ˢ (Set.Icc (-(R : ℝ)) (R : ℝ) ×ˢ Set.Icc (-(R : ℝ)) (R : ℝ)),
          dist a b < δ → dist (Φ a) (Φ b) < ε / (4 * (2 * (R : ℝ)) ^ 2)) :
        |riemannSum2D (R : ℝ) N (fun y => Φ (x, y)) -
          ∫ y in Set.Icc (-(R : ℝ)) (R : ℝ) ×ˢ Set.Icc (-(R : ℝ)) (R : ℝ), Φ (x, y)| ≤ ε / 4 := by
      have hbd := riemannSum2D_norm_sub_integral_le hRp N hΦc.continuousOn
        (ε := ε / (4 * (2 * (R : ℝ)) ^ 2)) (by positivity) fun p y hy1 hy2 => by
        let hN' := 2 * (R : ℝ) / ((N : ℝ) + 1)
        have hstep (k : Fin (N + 1)) : ((k : ℝ) + 1) * hN' ≤ 2 * (R : ℝ) := by
          have hk : ((k : ℝ) + 1) ≤ (N : ℝ) + 1 := by exact_mod_cast Nat.succ_le_of_lt k.2
          calc ((k : ℝ) + 1) * hN' ≤ ((N : ℝ) + 1) * hN' := mul_le_mul_of_nonneg_right hk (by dsimp only [hN']; positivity)
            _ = 2 * (R : ℝ) := by dsimp only [hN']; field_simp [(by positivity : (0 : ℝ) < (N : ℝ) + 1).ne']
        have hp_mem : (-(R : ℝ) + (p.1 : ℝ) * hN', -(R : ℝ) + (p.2 : ℝ) * hN') ∈
            Set.Icc (-(R : ℝ)) (R : ℝ) ×ˢ Set.Icc (-(R : ℝ)) (R : ℝ) := by
          have hhN' : 0 < hN' := by dsimp only [hN']; positivity
          exact ⟨⟨by nlinarith [Nat.cast_nonneg (α := ℝ) p.1], by nlinarith [hstep p.1]⟩,
           ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) p.2], by nlinarith [hstep p.2]⟩⟩
        have hy_mem : y ∈ Set.Icc (-(R : ℝ)) (R : ℝ) ×ˢ Set.Icc (-(R : ℝ)) (R : ℝ) :=
          ⟨⟨by linarith [hy1.1, hp_mem.1.1], by linarith [hy1.2, hstep p.1]⟩,
           ⟨by linarith [hy2.1, hp_mem.2.1], by linarith [hy2.2, hstep p.2]⟩⟩
        have hdist : dist (x, (-(R : ℝ) + (p.1 : ℝ) * hN', -(R : ℝ) + (p.2 : ℝ) * hN')) (x, y) < δ := by
          rw [Prod.dist_eq, dist_self, max_eq_right dist_nonneg, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
          exact ⟨by rw [abs_of_nonpos (by linarith [hy1.1])]; linarith [hy1.2],
            by rw [abs_of_nonpos (by linarith [hy2.1])]; linarith [hy2.2]⟩
        exact (Real.dist_eq _ _ ▸ huc _ ⟨hx, hp_mem⟩ _ ⟨hx, hy_mem⟩ hdist).le
      have hsimp : (2 * (R : ℝ)) ^ 2 * (ε / (4 * (2 * (R : ℝ)) ^ 2)) = ε / 4 := by
        have hne : (2 * (R : ℝ)) ^ 2 ≠ 0 := by positivity
        field_simp [hne]
      rwa [Real.norm_eq_abs, hsimp] at hbd
    have hhf_lt : 2 * (R_f : ℝ) / ((N : ℝ) + 1) < δ_f := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 2 * (R_f : ℝ) / δ_f < (N : ℝ) + 1 :=
        (le_max_left _ _).trans_lt (lt_of_lt_of_le hN₁ (by exact_mod_cast Nat.le_succ_of_le hN))
      linarith [(div_lt_iff₀ hδ_f).mp h1]
    have hhg_lt : 2 * (R_g : ℝ) / ((N : ℝ) + 1) < δ_g := by
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 2 * (R_g : ℝ) / δ_g < (N : ℝ) + 1 :=
        (le_max_right _ _).trans_lt (lt_of_lt_of_le hN₁ (by exact_mod_cast Nat.le_succ_of_le hN))
      linarith [(div_lt_iff₀ hδ_g).mp h1]
    have hbd_f := hcell_bd hRf_pos hδ_f hhf_lt (f.continuous.mul (g.continuous.comp (by fun_prop))) huc_f'
    have hbd_g := hcell_bd hRg_pos hδ_g hhg_lt (g.continuous.mul (f.continuous.comp (by fun_prop))) huc_g'
    simp only [TestFnR2.sub_toFun]; rw [hS_eq, hT_eq]
    have htri := abs_sub_le (riemannSum2D (R_f : ℝ) N (fun y => Φ_f (x, y))) (∫ y in K_f, Φ_f (x, y))
      (riemannSum2D (R_g : ℝ) N (fun y => Φ_g (x, y)))
    have hbd_f' : |riemannSum2D (R_f : ℝ) N (fun y => Φ_f (x, y)) - ∫ y in K_f, Φ_f (x, y)| ≤ ε / 4 := hbd_f
    have hbd_g' : |(∫ y in K_f, Φ_f (x, y)) - riemannSum2D (R_g : ℝ) N (fun y => Φ_g (x, y))| ≤ ε / 4 := by
      rw [hconv_eq, abs_sub_comm]; exact hbd_g
    linarith
  · have hout : x.1 < -(R_tot : ℝ) ∨ (R_tot : ℝ) ≤ x.1 ∨ x.2 < -(R_tot : ℝ) ∨ (R_tot : ℝ) ≤ x.2 := by
      simp only [K_x, Set.mem_prod, Set.mem_Icc, not_and_or, not_le] at hx
      rcases hx with (h | h) | (h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h.le)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h.le))
    have hS0 := riemannConvPosTestFn_supportedIn f g hg hcf hcg hRtot N x hout
    have hT0 := riemannConvPosTestFn_supportedIn g f hf hcg hcf (by linarith) N x hout
    simp only [TestFnR2.sub_toFun, hS0, hT0, sub_self, abs_zero]; linarith

/-- **Hilbert-Space Convolution Symmetry (`dirHDOSMkC_bochner_conv_symm`):**
for any `f, g : TestFnR2` supported in `(-R_f, R_f)²` and `(-R_g, R_g)²` (`1 ≤ R_f, R_g`) with
positive shifts `c_f > R_f`, `c_g > R_g`:
`dirHDBochnerConvVec hMB f hcf u_g = dirHDBochnerConvVec hMB g hcg u_f`. -/
theorem dirHDOSMkC_bochner_conv_symm {R_f R_g : ℕ} (hRf : 1 ≤ R_f) (hRg : 1 ≤ R_g)
    (f g : TestFnR2) (hf : f.SupportedIn R_f) (hg : g.SupportedIn R_g)
    {c_f c_g : ℝ} (hcf : (R_f : ℝ) < c_f) (hcg : (R_g : ℝ) < c_g) :
    dirHDBochnerConvVec hMB f hcf (dirHDOSMkC m hm lam hlam hMB (Finsupp.single [testFnShiftPos g hg hcg] 1)) =
      dirHDBochnerConvVec hMB g hcg (dirHDOSMkC m hm lam hlam hMB (Finsupp.single [testFnShiftPos f hf hcf] 1)) := by
  have hRf_pos : (0 : ℝ) < (R_f : ℝ) := by exact_mod_cast (by omega : 0 < R_f)
  have hRg_pos : (0 : ℝ) < (R_g : ℝ) := by exact_mod_cast (by omega : 0 < R_g)
  let u_f := dirHDOSMkC m hm lam hlam hMB (Finsupp.single [testFnShiftPos f hf hcf] 1)
  let u_g := dirHDOSMkC m hm lam hlam hMB (Finsupp.single [testFnShiftPos g hg hcg] 1)
  let F_vec : ℝ × ℝ → DirHDOSHilbertC m hm lam hlam hMB := fun y =>
    if hy : 0 ≤ c_f + y.1 then
      ((f.toFun y : ℝ) : ℂ) • dirHDConeClosedC hMB (((c_f + y.1 : ℝ) : ℂ), (y.2 : ℂ))
        (by simpa [closedEuclidTube2D] using hy) u_g
    else 0
  let G_vec : ℝ × ℝ → DirHDOSHilbertC m hm lam hlam hMB := fun y =>
    if hy : 0 ≤ c_g + y.1 then
      ((g.toFun y : ℝ) : ℂ) • dirHDConeClosedC hMB (((c_g + y.1 : ℝ) : ℂ), (y.2 : ℂ))
        (by simpa [closedEuclidTube2D] using hy) u_f
    else 0
  have hF_lim := tendsto_riemannSum2D hRf_pos (continuousOn_dirHDBochnerConvIntegrand hMB f hcf u_g)
  have hG_lim := tendsto_riemannSum2D hRg_pos (continuousOn_dirHDBochnerConvIntegrand hMB g hcg u_f)
  suffices hdiff : Tendsto (fun N : ℕ => riemannSum2D (R_f : ℝ) N F_vec - riemannSum2D (R_g : ℝ) N G_vec)
      atTop (𝓝 0) by
    exact sub_eq_zero.mp (tendsto_nhds_unique (hF_lim.sub hG_lim) hdiff)
  obtain ⟨R_tot, hRtot⟩ := exists_nat_gt (c_f + c_g + (R_f : ℝ) + (R_g : ℝ) + 1)
  have hsup_zero := riemannConv_sub_supNorm_tendsto_zero hRf hRg f g hf hg hcf hcg hRtot
  rw [tendsto_iff_norm_sub_tendsto_zero]; simp only [sub_zero]
  have hnorm_sq (N : ℕ) : ‖riemannSum2D (R_f : ℝ) N F_vec - riemannSum2D (R_g : ℝ) N G_vec‖ ^ 2 ≤
      ((riemannConvPosTestFn f g hg hcf hcg N).fn - (riemannConvPosTestFn g f hf hcg hcf N).fn).supNorm ^ 2 *
        dirHDInfSchwinger m hm lam hlam 2 (fun _ => TestFnR2.smoothBumpR2 (R_tot + 1)) := by
    rw [riemannSum2D_convVec_eq hMB f g hg hcf hcg N, riemannSum2D_convVec_eq hMB g f hf hcg hcf N]
    set S := riemannConvPosTestFn f g hg hcf hcg N
    set T := riemannConvPosTestFn g f hf hcg hcf N
    have hsub_mk : dirHDOSMkC m hm lam hlam hMB (Finsupp.single [S] 1) -
        dirHDOSMkC m hm lam hlam hMB (Finsupp.single [T] 1) =
        dirHDOSMkC m hm lam hlam hMB (Finsupp.single [S] 1 - Finsupp.single [T] 1) := by
      unfold dirHDOSMkC; rw [map_sub, map_sub]
    rw [hsub_mk]; unfold dirHDOSMkC; rw [LinearIsometry.norm_map, dirHDOSMk_norm_sq]
    have hbilin : dirHDInfOSBilinFun m hm lam hlam (Finsupp.single [S] 1 - Finsupp.single [T] 1)
        (Finsupp.single [S] 1 - Finsupp.single [T] 1) =
        dirHDInfSchwinger m hm lam hlam 2 ![(S.fn - T.fn).reflect1, S.fn - T.fn] := by
      rw [dirHDInfOSBilinFun_sub_left', dirHDInfOSBilinFun_sub_right' hMB, dirHDInfOSBilinFun_sub_right' hMB]
      have hpair (a b : PosTestFnR2) : dirHDInfOSBilinFun m hm lam hlam (Finsupp.single [a] 1) (Finsupp.single [b] 1) =
          dirHDInfSchwinger m hm lam hlam 2 ![a.fn.reflect1, b.fn] := by
        simp only [dirHDInfOSBilinFun, Finsupp.sum_single_index, zero_mul, one_mul, dirHDInfListSchwinger]
        exact dirHDInfSchwinger_cast (by simp) m hm lam hlam _ _ fun i => by fin_cases i <;> rfl
      rw [hpair, hpair, hpair, hpair]
      have hrefl : (S.fn - T.fn).reflect1 = S.fn.reflect1 - T.fn.reflect1 := by ext x; simp
      rw [hrefl]
      have h1 := dirHDInfSchwinger_update_sub hMB ![S.fn.reflect1, S.fn - T.fn] 0 S.fn.reflect1 T.fn.reflect1
      have h2 := dirHDInfSchwinger_update_sub hMB ![S.fn.reflect1, S.fn] 1 S.fn T.fn
      have h3 := dirHDInfSchwinger_update_sub hMB ![T.fn.reflect1, S.fn] 1 S.fn T.fn
      have hu (a b c : TestFnR2) :
          Function.update ![a, b] 0 c = ![c, b] ∧ Function.update ![a, b] 1 c = ![a, c] :=
        ⟨funext fun i => by fin_cases i <;> rfl, funext fun i => by fin_cases i <;> rfl⟩
      rw [(hu _ _ _).1, (hu _ _ _).1, (hu _ _ _).1] at h1
      rw [(hu _ _ _).2, (hu _ _ _).2, (hu _ _ _).2] at h2 h3
      linarith
    rw [hbilin]
    have hsupp_sub0 : (S.fn - T.fn).SupportedIn R_tot :=
      TestFnR2.supportedIn_sub (riemannConvPosTestFn_supportedIn f g hg hcf hcg hRtot N)
        (riemannConvPosTestFn_supportedIn g f hf hcg hcf (by linarith) N)
    have hsupp_sub : (S.fn - T.fn).SupportedIn (R_tot + 1) := fun x hx =>
      hsupp_sub0 x (by
        have hc : ((R_tot + 1 : ℕ) : ℝ) = (R_tot : ℝ) + 1 := by push_cast; rfl
        rw [hc] at hx
        rcases hx with h | h | h | h
        · exact Or.inl (by linarith)
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inr (Or.inr (Or.inl (by linarith)))
        · exact Or.inr (Or.inr (Or.inr (by linarith))))
    have hsupp_refl : (S.fn - T.fn).reflect1.SupportedIn (R_tot + 1) := fun x hx => by
      simp only [TestFnR2.reflect1_toFun]
      have hc : ((R_tot + 1 : ℕ) : ℝ) = (R_tot : ℝ) + 1 := by push_cast; rfl
      rw [hc] at hx
      exact hsupp_sub0 (-x.1, x.2) (by
        rcases hx with h | h | h | h
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inl (by linarith)
        · exact Or.inr (Or.inr (Or.inl (by linarith)))
        · exact Or.inr (Or.inr (Or.inr (by linarith))))
    have habs := dirHDInfSchwinger_abs_le_prod_supNorm hMB (R := R_tot + 1) ![(S.fn - T.fn).reflect1, S.fn - T.fn]
      (fun i => by fin_cases i; exact hsupp_refl; exact hsupp_sub)
    rw [Fin.prod_univ_two] at habs
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, TestFnR2.supNorm_reflect1, ← sq] at habs
    exact (le_abs_self _).trans habs
  have hsq_tend : Tendsto (fun N : ℕ => ‖riemannSum2D (R_f : ℝ) N F_vec - riemannSum2D (R_g : ℝ) N G_vec‖ ^ 2)
      atTop (𝓝 0) :=
    squeeze_zero (fun _ => sq_nonneg _) hnorm_sq
      (by simpa using (hsup_zero.pow 2).mul_const (dirHDInfSchwinger m hm lam hlam 2 (fun _ => TestFnR2.smoothBumpR2 (R_tot + 1))))
  simpa using (Real.continuous_sqrt.tendsto 0).comp hsq_tend |>.congr fun N => Real.sqrt_sq (norm_nonneg _)

/-- Exact spectral measure of `dirHDBochnerConvVec hMB f hcf u`:
`dirHDDiagMeasure (∫ f(y) T(c_f + y₁, y₂) u dy) = (e^{-2 c_f E} ‖euclidLF f z‖²) d(dirHDDiagMeasure u)`. -/
theorem dirHDDiagMeasure_bochnerConvVec {R_f : ℕ} (f : TestFnR2) (hf : f.SupportedIn R_f)
    {c_f : ℝ} (hcf : (R_f : ℝ) < c_f) (u : DirHDOSHilbertC m hm lam hlam hMB) :
    dirHDDiagMeasure hMB (dirHDBochnerConvVec hMB f hcf u) =
      (dirHDDiagMeasure hMB u).withDensity fun z =>
        ENNReal.ofReal (Real.exp (-2 * c_f * z.re) * ‖euclidLF f z‖ ^ 2) := by
  let K_f : Set (ℝ × ℝ) := Set.Icc (-(R_f : ℝ)) (R_f : ℝ) ×ˢ Set.Icc (-(R_f : ℝ)) (R_f : ℝ)
  have hK_meas : MeasurableSet K_f := measurableSet_Icc.prod measurableSet_Icc
  let F_vec : ℝ × ℝ → DirHDOSHilbertC m hm lam hlam hMB := fun y =>
    if hy : 0 ≤ c_f + y.1 then
      ((f.toFun y : ℝ) : ℂ) • dirHDConeClosedC hMB (((c_f + y.1 : ℝ) : ℂ), (y.2 : ℂ))
        (by simpa [closedEuclidTube2D] using hy) u
    else 0
  have hF_int : IntegrableOn F_vec K_f volume :=
    (continuousOn_dirHDBochnerConvIntegrand hMB f hcf u).integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hρ_cont : Continuous (fun z : ℂ => Real.exp (-2 * c_f * z.re) * ‖euclidLF f z‖ ^ 2) :=
    (Real.continuous_exp.comp (continuous_const.mul Complex.continuous_re)).mul ((continuous_euclidLF f).norm.pow 2)
  have hρ_bd (z : ℂ) (hz : 0 ≤ z.re) : Real.exp (-2 * c_f * z.re) * ‖euclidLF f z‖ ^ 2 ≤
      (∫ x : ℝ × ℝ, |f.toFun x|) ^ 2 := by
    have hlf : ‖euclidLF f z‖ ≤ Real.exp (c_f * z.re) * ∫ x : ℝ × ℝ, |f.toFun x| := by
      unfold euclidLF
      calc ‖∫ x : ℝ × ℝ, ((f.toFun x : ℝ) : ℂ) * coneExpKernel ((x.1 : ℂ), (x.2 : ℂ)) z‖
          ≤ ∫ x : ℝ × ℝ, ‖((f.toFun x : ℝ) : ℂ) * coneExpKernel ((x.1 : ℂ), (x.2 : ℂ)) z‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x : ℝ × ℝ, Real.exp (c_f * z.re) * |f.toFun x| := by
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
              (f.integrable.abs.const_mul _) (ae_of_all _ fun x => ?_)
            by_cases hx : f.toFun x = 0
            · simp [hx]
            · have hx1 : -(R_f : ℝ) ≤ x.1 := by
                by_contra hlt; push Not at hlt; exact hx (hf x (Or.inl hlt))
              dsimp only
              rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, coneExpKernel, Complex.norm_exp, coneExpKernel_re]
              simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
              rw [mul_comm (Real.exp _)]
              exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by nlinarith)) (abs_nonneg _)
        _ = Real.exp (c_f * z.re) * ∫ x : ℝ × ℝ, |f.toFun x| := integral_const_mul _ _
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hlf 2
    rw [mul_pow, ← Real.exp_nat_mul] at hsq
    calc Real.exp (-2 * c_f * z.re) * ‖euclidLF f z‖ ^ 2
        ≤ Real.exp (-2 * c_f * z.re) * (Real.exp ((2 : ℕ) * (c_f * z.re)) * (∫ x : ℝ × ℝ, |f.toFun x|) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq (Real.exp_pos _).le
      _ = (Real.exp (-2 * c_f * z.re) * Real.exp (2 * c_f * z.re)) * (∫ x : ℝ × ℝ, |f.toFun x|) ^ 2 := by
          rw [Nat.cast_ofNat, ← mul_assoc, show (2 : ℝ) * (c_f * z.re) = 2 * c_f * z.re by ring]
      _ = (∫ x : ℝ × ℝ, |f.toFun x|) ^ 2 := by rw [← Real.exp_add]; simp
  have hfin_wd : IsFiniteMeasure ((dirHDDiagMeasure hMB u).withDensity fun z =>
      ENNReal.ofReal (Real.exp (-2 * c_f * z.re) * ‖euclidLF f z‖ ^ 2)) := ⟨by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hae := dirHDSpectralMeasure_ae_forward_cone hMB u
    calc ∫⁻ z, ENNReal.ofReal (Real.exp (-2 * c_f * z.re) * ‖euclidLF f z‖ ^ 2) ∂(dirHDDiagMeasure hMB u)
        ≤ ∫⁻ _z, ENNReal.ofReal ((∫ x : ℝ × ℝ, |f.toFun x|) ^ 2) ∂(dirHDDiagMeasure hMB u) :=
          lintegral_mono_ae (hae.mono fun z hz => ENNReal.ofReal_le_ofReal (hρ_bd z ((abs_nonneg _).trans hz)))
      _ < ⊤ := by rw [lintegral_const]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  refine Spacetime.Wigner.measure_eq_of_complexFourier_eq fun w => ?_
  rw [← dirHDDiagMeasure_fourier hMB _ w]
  have hρ_m : Measurable (fun z : ℂ => ENNReal.ofReal (Real.exp (-2 * c_f * z.re) * ‖euclidLF f z‖ ^ 2)) :=
    ENNReal.measurable_ofReal.comp hρ_cont.measurable
  rw [integral_withDensity_eq_integral_toReal_smul hρ_m (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  let U : DirHDOSHilbertC m hm lam hlam hMB →L[ℂ] DirHDOSHilbertC m hm lam hlam hMB :=
    (dirHDSpacetimeU hMB w).toLinearIsometry.toContinuousLinearMap
  have hLHS : ⟪∫ y in K_f, F_vec y, U (∫ y in K_f, F_vec y)⟫_ℂ =
      ∫ y₁ in K_f, ∫ y₂ in K_f, ⟪F_vec y₁, U (F_vec y₂)⟫_ℂ := by
    rw [← U.integral_comp_comm hF_int]
    have hR (v : DirHDOSHilbertC m hm lam hlam hMB) :
        ⟪v, ∫ y₂ in K_f, U (F_vec y₂)⟫_ℂ = ∫ y₂ in K_f, ⟪v, U (F_vec y₂)⟫_ℂ :=
      ((innerSL ℂ v).integral_comp_comm (U.integrable_comp hF_int)).symm
    rw [← inner_conj_symm]
    have hL := ((innerSL ℂ (∫ y₂ in K_f, U (F_vec y₂))).integral_comp_comm hF_int).symm
    change starRingEnd ℂ ((innerSL ℂ (∫ y₂ in K_f, U (F_vec y₂))) (∫ y₁ in K_f, F_vec y₁)) = _
    rw [hL]
    have hC := (Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
      ((innerSL ℂ (∫ y₂ in K_f, U (F_vec y₂))).integrable_comp hF_int)).symm
    change Complex.conjCLE.toContinuousLinearMap _ = _
    rw [hC]; refine setIntegral_congr_fun hK_meas fun y₁ _ => ?_
    change starRingEnd ℂ ⟪∫ y₂ in K_f, U (F_vec y₂), F_vec y₁⟫_ℂ = _
    rw [inner_conj_symm, hR]
  change ⟪∫ y in K_f, F_vec y, U (∫ y in K_f, F_vec y)⟫_ℂ = _
  rw [hLHS]
  have hpt (y₁ y₂ : ℝ × ℝ) (hy₁ : y₁ ∈ K_f) (hy₂ : y₂ ∈ K_f) :
      ⟪F_vec y₁, U (F_vec y₂)⟫_ℂ =
      ∫ z, ((f.toFun y₁ : ℝ) : ℂ) * ((f.toFun y₂ : ℝ) : ℂ) *
        Complex.exp (I * (((starRingEnd ℂ w * z).re : ℝ) : ℂ)) *
        Complex.exp (-2 * (c_f : ℂ) * (z.re : ℂ)) *
        starRingEnd ℂ (coneExpKernel ((y₁.1 : ℂ), (y₁.2 : ℂ)) z) *
        coneExpKernel ((y₂.1 : ℂ), (y₂.2 : ℂ)) z ∂(dirHDDiagMeasure hMB u) := by
    have h1 : 0 ≤ c_f + y₁.1 := by linarith [hy₁.1.1]
    have h2 : 0 ≤ c_f + y₂.1 := by linarith [hy₂.1.1]
    dsimp only [F_vec]; rw [dif_pos h1, dif_pos h2, map_smul, inner_smul_left, inner_smul_right,
      Complex.conj_ofReal]
    have hU_eq : U = dirHDConeClosedC hMB (I * ((-w.re : ℝ) : ℂ), (w.im : ℂ))
        (by change |((w.im : ℝ) : ℂ).im| ≤ (I * ((-w.re : ℝ) : ℂ)).re; simp) :=
      (dirHDConeClosedC_minkowski_eq hMB (-w.re) w.im).symm
    rw [hU_eq, dirHDConeClosedC_adjoint,
      ← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply,
      ← dirHDConeClosedC_add, ← dirHDConeClosedC_add, dirHDConeClosedC_inner_self,
      ← integral_const_mul, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have hker : coneExpKernel
        ((starRingEnd ℂ (((c_f + y₁.1 : ℝ) : ℂ)), -(starRingEnd ℂ (y₁.2 : ℂ))) +
          ((I * ((-w.re : ℝ) : ℂ), (w.im : ℂ)) + (((c_f + y₂.1 : ℝ) : ℂ), (y₂.2 : ℂ)))) z =
        Complex.exp (I * (((starRingEnd ℂ w * z).re : ℝ) : ℂ)) *
        Complex.exp (-2 * (c_f : ℂ) * (z.re : ℂ)) *
        starRingEnd ℂ (coneExpKernel ((y₁.1 : ℂ), (y₁.2 : ℂ)) z) *
        coneExpKernel ((y₂.1 : ℂ), (y₂.2 : ℂ)) z := by
      rw [coneExpKernel_conj]; unfold coneExpKernel
      rw [← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]; congr 1
      have hre : (starRingEnd ℂ w * z).re = w.re * z.re + w.im * z.im := by simp [Complex.mul_re]
      rw [hre]; simp only [Prod.fst_add, Prod.snd_add, Complex.conj_ofReal]; push_cast; ring
    dsimp only; rw [add_assoc, hker]; ring
  let μ := dirHDDiagMeasure hMB u
  let νK : Measure (ℝ × ℝ) := volume.restrict K_f
  have : IsFiniteMeasure νK := ⟨by
    rw [Measure.restrict_apply_univ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩
  let G : (ℝ × ℝ) × (ℝ × ℝ) → ℂ → ℂ := fun p z =>
    ((f.toFun p.1 : ℝ) : ℂ) * ((f.toFun p.2 : ℝ) : ℂ) *
      Complex.exp (I * (((starRingEnd ℂ w * z).re : ℝ) : ℂ)) *
      Complex.exp (-2 * (c_f : ℂ) * (z.re : ℂ)) *
      starRingEnd ℂ (coneExpKernel ((p.1.1 : ℂ), (p.1.2 : ℂ)) z) *
      coneExpKernel ((p.2.1 : ℂ), (p.2.2 : ℂ)) z
  have hG_int : Integrable (Function.uncurry G) ((νK.prod νK).prod μ) := by
    have hcont : Continuous (Function.uncurry G) := by
      unfold Function.uncurry G coneExpKernel
      have hf1 : Continuous (fun a : ((ℝ × ℝ) × (ℝ × ℝ)) × ℂ => ((f.toFun a.1.1 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (f.continuous.comp (continuous_fst.comp continuous_fst))
      have hf2 : Continuous (fun a : ((ℝ × ℝ) × (ℝ × ℝ)) × ℂ => ((f.toFun a.1.2 : ℝ) : ℂ)) :=
        Complex.continuous_ofReal.comp (f.continuous.comp (continuous_snd.comp continuous_fst))
      exact ((((hf1.mul hf2).mul (by fun_prop)).mul (by fun_prop)).mul (by fun_prop)).mul (by fun_prop)
    refine (integrable_const (f.supNorm ^ 2)).mono' hcont.aestronglyMeasurable ?_
    have hae_z : ∀ᵐ z ∂μ, 0 ≤ z.re := (dirHDSpectralMeasure_ae_forward_cone hMB u).mono fun z hz => (abs_nonneg _).trans hz
    have hae_y : ∀ᵐ y ∂νK, y ∈ K_f := ae_restrict_mem hK_meas
    have hae_p1 : ∀ᵐ p : (ℝ × ℝ) × (ℝ × ℝ) ∂(νK.prod νK), p.1 ∈ K_f :=
      Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hae_y
    have hae_p2 : ∀ᵐ p : (ℝ × ℝ) × (ℝ × ℝ) ∂(νK.prod νK), p.2 ∈ K_f :=
      Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hae_y
    have hae_all1 : ∀ᵐ q : ((ℝ × ℝ) × (ℝ × ℝ)) × ℂ ∂((νK.prod νK).prod μ), q.1.1 ∈ K_f :=
      Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hae_p1
    have hae_all2 : ∀ᵐ q : ((ℝ × ℝ) × (ℝ × ℝ)) × ℂ ∂((νK.prod νK).prod μ), q.1.2 ∈ K_f :=
      Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_fst hae_p2
    have hae_allz : ∀ᵐ q : ((ℝ × ℝ) × (ℝ × ℝ)) × ℂ ∂((νK.prod νK).prod μ), 0 ≤ q.2.re :=
      Measure.QuasiMeasurePreserving.ae Measure.quasiMeasurePreserving_snd hae_z
    filter_upwards [hae_all1, hae_all2, hae_allz] with ⟨p, z⟩ hp₁ hp₂ hz
    dsimp only [Function.uncurry, G]
    rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one,
      Complex.norm_exp, Complex.norm_conj, coneExpKernel, coneExpKernel, Complex.norm_exp, Complex.norm_exp,
      coneExpKernel_re, coneExpKernel_re]
    simp only [Complex.mul_re, Complex.neg_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
      mul_zero, sub_zero, zero_mul]
    rw [mul_assoc (|f.toFun p.1| * |f.toFun p.2|), ← Real.exp_add, mul_assoc (|f.toFun p.1| * |f.toFun p.2|), ← Real.exp_add]
    have hexp_le : Real.exp (-2 * c_f * z.re + -p.1.1 * z.re + -p.2.1 * z.re) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hp₁.1.1, hp₂.1.1])
    calc |f.toFun p.1| * |f.toFun p.2| * Real.exp (-2 * c_f * z.re + -p.1.1 * z.re + -p.2.1 * z.re)
        ≤ |f.toFun p.1| * |f.toFun p.2| * 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
      _ ≤ f.supNorm * f.supNorm := by rw [mul_one]; exact mul_le_mul (f.abs_le_supNorm _) (f.abs_le_supNorm _) (abs_nonneg _) f.supNorm_nonneg
      _ = f.supNorm ^ 2 := (sq _).symm
  have h1 : (∫ y₁ in K_f, ∫ y₂ in K_f, ⟪F_vec y₁, U (F_vec y₂)⟫_ℂ) =
      ∫ p : (ℝ × ℝ) × (ℝ × ℝ), ∫ z : ℂ, G p z ∂μ ∂(νK.prod νK) := by
    rw [integral_prod (f := fun p : (ℝ × ℝ) × (ℝ × ℝ) => ∫ z : ℂ, G p z ∂μ) hG_int.integral_prod_left]
    refine setIntegral_congr_fun hK_meas fun y₁ hy₁ => setIntegral_congr_fun hK_meas fun y₂ hy₂ => ?_
    exact hpt y₁ y₂ hy₁ hy₂
  rw [h1, integral_integral_swap hG_int]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  have hfactor (p : (ℝ × ℝ) × (ℝ × ℝ)) : G p z =
      (Complex.exp (I * (((starRingEnd ℂ w * z).re : ℝ) : ℂ)) * Complex.exp (-2 * (c_f : ℂ) * (z.re : ℂ))) *
      ((((f.toFun p.1 : ℝ) : ℂ) * starRingEnd ℂ (coneExpKernel ((p.1.1 : ℂ), (p.1.2 : ℂ)) z)) *
        (((f.toFun p.2 : ℝ) : ℂ) * coneExpKernel ((p.2.1 : ℂ), (p.2.2 : ℂ)) z)) := by
    dsimp only [G]; ring
  dsimp only
  simp_rw [hfactor, integral_const_mul]
  rw [integral_prod_mul (μ := νK) (ν := νK)
    (f := fun y : ℝ × ℝ => ((f.toFun y : ℝ) : ℂ) * starRingEnd ℂ (coneExpKernel ((y.1 : ℂ), (y.2 : ℂ)) z))
    (g := fun y : ℝ × ℝ => ((f.toFun y : ℝ) : ℂ) * coneExpKernel ((y.1 : ℂ), (y.2 : ℂ)) z)]
  have hK_lf : (∫ y in K_f, ((f.toFun y : ℝ) : ℂ) * coneExpKernel ((y.1 : ℂ), (y.2 : ℂ)) z) = euclidLF f z := by
    unfold euclidLF; rw [← integral_indicator hK_meas]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    by_cases hy : y ∈ K_f
    · rw [Set.indicator_of_mem hy]
    · rw [Set.indicator_of_notMem hy]
      have hf0 : f.toFun y = 0 := by
        refine hf y ?_
        simp only [K_f, Set.mem_prod, Set.mem_Icc, not_and_or, not_le] at hy
        rcases hy with (h | h) | (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inl h.le)
        · exact Or.inr (Or.inr (Or.inl h))
        · exact Or.inr (Or.inr (Or.inr h.le))
      have h0 : ((f.toFun y : ℝ) : ℂ) * coneExpKernel ((y.1 : ℂ), (y.2 : ℂ)) z = 0 := by
        simp [hf0]
      exact h0.symm
  have hK_lf_conj : (∫ y in K_f, ((f.toFun y : ℝ) : ℂ) * starRingEnd ℂ (coneExpKernel ((y.1 : ℂ), (y.2 : ℂ)) z)) =
      starRingEnd ℂ (euclidLF f z) := by
    rw [← hK_lf, ← integral_conj]
    refine setIntegral_congr_fun hK_meas fun y _ => by simp
  change _ = (ENNReal.ofReal (Real.exp (-2 * c_f * z.re) * ‖euclidLF f z‖ ^ 2)).toReal • _
  rw [hK_lf, hK_lf_conj, ENNReal.toReal_ofReal (by positivity), Complex.real_smul, Complex.ofReal_mul,
    Complex.ofReal_exp, Complex.ofReal_pow, Complex.conj_mul']
  push_cast; ring

/-- **Master Spectral-Measure Factorization Identity:**
for any `f, g : TestFnR2` supported in `(-R_f, R_f)²` and `(-R_g, R_g)²` (`1 ≤ R_f, R_g`) with
positive shifts `c_f > R_f`, `c_g > R_g`:
`(e^{-2 c_f E} ‖euclidLF f z‖²) dμ_{u_g} = (e^{-2 c_g E} ‖euclidLF g z‖²) dμ_{u_f}`. -/
theorem dirHDDiagMeasure_conv_factorization {R_f R_g : ℕ} (hRf : 1 ≤ R_f) (hRg : 1 ≤ R_g)
    (f g : TestFnR2) (hf : f.SupportedIn R_f) (hg : g.SupportedIn R_g)
    {c_f c_g : ℝ} (hcf : (R_f : ℝ) < c_f) (hcg : (R_g : ℝ) < c_g) :
    (dirHDDiagMeasure hMB (dirHDOSMkC m hm lam hlam hMB (Finsupp.single [testFnShiftPos g hg hcg] 1))).withDensity
        (fun z => ENNReal.ofReal (Real.exp (-2 * c_f * z.re) * ‖euclidLF f z‖ ^ 2)) =
      (dirHDDiagMeasure hMB (dirHDOSMkC m hm lam hlam hMB (Finsupp.single [testFnShiftPos f hf hcf] 1))).withDensity
        (fun z => ENNReal.ofReal (Real.exp (-2 * c_g * z.re) * ‖euclidLF g z‖ ^ 2)) := by
  rw [← dirHDDiagMeasure_bochnerConvVec hMB f hf hcf,
    ← dirHDDiagMeasure_bochnerConvVec hMB g hg hcg,
    dirHDOSMkC_bochner_conv_symm hMB hRf hRg f g hf hg hcf hcg]

end ConvFactorization

end

end SymmetryPhysics.QFT2D.Phi42D
