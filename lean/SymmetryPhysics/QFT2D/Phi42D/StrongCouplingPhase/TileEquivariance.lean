/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.Chessboard2D
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.PeierlsTileBounds
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.PeierlsCounting

/-!
# Tile and Symmetry Equivariance for Unit-Cell and Domino Observables

Proves the continuum a.e. transformation laws needed to connect 2D chessboard tiling and
torus symmetries to the unit-cell averages `cellAvgRep` and domino jumps `dominoJumpRep`:

1. `cellAvgRep_comp_tileMap_ae`: `cellAvgRep N 0 0 (tileMap N N i j ω) =ᵐ cellAvgRep N i j ω`.
2. `peierlsJump_dominoJumpRep_comp_tileMap_ae`:
   `peierlsJumpFn σ (dominoJumpRep h 0 0 (tileMap h (2h) i j ω)) =ᵐ peierlsJumpFn σ (dominoJumpRep h i j ω)`.
3. `cellAvgRep_comp_translate_cell1_ae`:
   `cellAvgRep N i j (gffTranslate (1/N, 0) ω) =ᵐ cellAvgRep N (finSuccMod i) j ω`.
4. `cellAvgRep_comp_swap_ae`:
   `cellAvgRep N i j (gffSwap ω) =ᵐ cellAvgRep N j i ω`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-- Tiled pullback of a test function supported in `[0, 1/N₁] × [0, 1/N₂]` onto tile `(i, j)`. -/
def tileTestFn (N₁ N₂ i j : ℕ) (g : ℝ × ℝ → ℝ) (y : ℝ × ℝ) : ℝ :=
  let w₁ : ℝ := (N₁ : ℝ)⁻¹; let w₂ : ℝ := (N₂ : ℝ)⁻¹
  if (i : ℝ) * w₁ ≤ y.1 ∧ y.1 ≤ ((i : ℝ) + 1) * w₁ ∧
     (j : ℝ) * w₂ ≤ y.2 ∧ y.2 ≤ ((j : ℝ) + 1) * w₂ then
    g (chessCoord w₁ i y.1, chessCoord w₂ j y.2)
  else 0

private lemma measurable_tileTestFn (N₁ N₂ i j : ℕ) {g : ℝ × ℝ → ℝ} (hg : Measurable g) :
    Measurable (tileTestFn N₁ N₂ i j g) := by
  unfold tileTestFn
  have hcond : MeasurableSet {y : ℝ × ℝ | (i : ℝ) * (N₁ : ℝ)⁻¹ ≤ y.1 ∧ y.1 ≤ ((i : ℝ) + 1) * (N₁ : ℝ)⁻¹ ∧
      (j : ℝ) * (N₂ : ℝ)⁻¹ ≤ y.2 ∧ y.2 ≤ ((j : ℝ) + 1) * (N₂ : ℝ)⁻¹} :=
    (measurableSet_Ici.preimage measurable_fst).inter
      ((measurableSet_Iic.preimage measurable_fst).inter
        ((measurableSet_Ici.preimage measurable_snd).inter (measurableSet_Iic.preimage measurable_snd)))
  exact Measurable.ite hcond
    (hg.comp (((measurable_chessCoord _ i).comp measurable_fst).prodMk ((measurable_chessCoord _ j).comp measurable_snd)))
    measurable_const

private lemma abs_tileTestFn_le {N₁ N₂ i j : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂)
    {g : ℝ × ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hg_bd : ∀ y ∈ unitSquare, |g y| ≤ M)
    (y : ℝ × ℝ) : |tileTestFn N₁ N₂ i j g y| ≤ M := by
  unfold tileTestFn; dsimp only
  by_cases hc : (i : ℝ) * (N₁ : ℝ)⁻¹ ≤ y.1 ∧ y.1 ≤ ((i : ℝ) + 1) * (N₁ : ℝ)⁻¹ ∧
      (j : ℝ) * (N₂ : ℝ)⁻¹ ≤ y.2 ∧ y.2 ≤ ((j : ℝ) + 1) * (N₂ : ℝ)⁻¹
  · rw [if_pos hc]
    have hw1 : (N₁ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN₁)
    have hw2 : (N₂ : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN₂)
    have h1 := chessCoord_mem_Icc (N₁ : ℝ)⁻¹ i hc.1 hc.2.1
    have h2 := chessCoord_mem_Icc (N₂ : ℝ)⁻¹ j hc.2.2.1 hc.2.2.2
    exact hg_bd _ ⟨⟨h1.1, h1.2.trans hw1⟩, ⟨h2.1, h2.2.trans hw2⟩⟩
  · rw [if_neg hc]; simpa using hM

private lemma wickLimitRep_comp_tileMap_ae {m : ℝ} (hm : 0 < m)
    {N₁ N₂ i j : ℕ} (hN₁ : 1 ≤ N₁) (hN₂ : 1 ≤ N₂) (hi : i < N₁) (hj : j < N₂)
    {g : ℝ × ℝ → ℝ} (hg_m : Measurable g) {M : ℝ} (hM : 0 ≤ M) (hg_bd : ∀ y ∈ unitSquare, |g y| ≤ M)
    (hg_s1 : ∀ y ∈ unitSquare, (N₁ : ℝ)⁻¹ < y.1 → g y = 0)
    (hg_s2 : ∀ y ∈ unitSquare, (N₂ : ℝ)⁻¹ < y.2 → g y = 0) :
    (fun ω => wickLimitRep m hm le_rfl hg_m hM hg_bd (tileMap N₁ N₂ i j ω)) =ᵐ[gffMeasure m hm]
      wickLimitRep m hm le_rfl (measurable_tileTestFn N₁ N₂ i j hg_m) hM
        (fun y _ => abs_tileTestFn_le hN₁ hN₂ hM hg_bd y) := by
  let e : GFFSample ≃ᵐ GFFSample :=
    ((gffSwapEquiv.trans (stripMapEquiv N₂ j)).trans gffSwapEquiv).trans (stripMapEquiv N₁ i)
  have he_eq : ∀ ω, e ω = tileMap N₁ N₂ i j ω := fun ω => by
    simp only [e, MeasurableEquiv.trans_apply, stripMapEquiv_apply]; rfl
  have he_mp : MeasurePreserving e (gffMeasure m hm) (gffMeasure m hm) := by
    have hfn : (e : GFFSample → GFFSample) = tileMap N₁ N₂ i j := funext he_eq
    rw [hfn]; exact measurePreserving_tileMap m hm N₁ N₂ i j
  let w₁ : ℝ := (N₁ : ℝ)⁻¹; let w₂ : ℝ := (N₂ : ℝ)⁻¹
  have hN1pos : (0 : ℝ) < (N₁ : ℝ) := by positivity
  have hN2pos : (0 : ℝ) < (N₂ : ℝ) := by positivity
  have hN_eq : ∀ K ω, wickSmeared m K 1 g (e ω) = wickSmeared m K 1 (tileTestFn N₁ N₂ i j g) ω := fun K ω => by
    let s1 : Bool := decide (i % 2 ≠ 0); let s2 : Bool := decide (j % 2 ≠ 0)
    let φ1 : ℝ → ℝ := fun t => if s1 then ((i : ℝ) + 1) * w₁ - t else (i : ℝ) * w₁ + t
    let φ2 : ℝ → ℝ := fun t => if s2 then ((j : ℝ) + 1) * w₂ - t else (j : ℝ) * w₂ + t
    have hcov : ∀ x, gffCutoff K (e ω) x = gffCutoff K ω (φ1 x.1, φ2 x.2) := fun x => by
      rw [he_eq]
      have hmod1 : ∀ (a b : ℝ), gffCutoff K ω (a + 1, b) = gffCutoff K ω (a, b) := fun a b => by
        simpa using gffCutoff_add_int K ω (a, b) 1 0
      have hmod2 : ∀ (a b : ℝ), gffCutoff K ω (a, b + 1) = gffCutoff K ω (a, b) := fun a b => by
        simpa using gffCutoff_add_int K ω (a, b) 0 1
      by_cases hi2 : i % 2 = 0 <;> by_cases hj2 : j % 2 = 0
      · simp only [tileMap, gffCutoff_stripMap, gffCutoff_swap, hi2, hj2, φ1, φ2, s1, s2,
          ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
        congr 1; refine Prod.ext ?_ ?_ <;> dsimp [w₁, w₂] <;> ring
      · simp only [tileMap, gffCutoff_stripMap, gffCutoff_swap, hi2, hj2, φ1, φ2, s1, s2,
          ne_eq, not_true_eq_false, decide_false, not_false_eq_true, decide_true, Bool.false_eq_true, ↓reduceIte]
        rw [show (x.1 + (i : ℝ) / (N₁ : ℝ), 1 - x.2 + ((j : ℝ) + 1) / (N₂ : ℝ)) =
            ((i : ℝ) * w₁ + x.1, (((j : ℝ) + 1) * w₂ - x.2) + 1) by
            refine Prod.ext ?_ ?_ <;> dsimp [w₁, w₂] <;> ring, hmod2]
      · simp only [tileMap, gffCutoff_stripMap, gffCutoff_swap, hi2, hj2, φ1, φ2, s1, s2,
          ne_eq, not_true_eq_false, decide_false, not_false_eq_true, decide_true, Bool.false_eq_true, ↓reduceIte]
        rw [show (1 - x.1 + ((i : ℝ) + 1) / (N₁ : ℝ), x.2 + (j : ℝ) / (N₂ : ℝ)) =
            ((((i : ℝ) + 1) * w₁ - x.1) + 1, (j : ℝ) * w₂ + x.2) by
            refine Prod.ext ?_ ?_ <;> dsimp [w₁, w₂] <;> ring, hmod1]
      · simp only [tileMap, gffCutoff_stripMap, gffCutoff_swap, hi2, hj2, φ1, φ2, s1, s2,
          ne_eq, not_false_eq_true, decide_true, ↓reduceIte]
        rw [show (1 - x.1 + ((i : ℝ) + 1) / (N₁ : ℝ), 1 - x.2 + ((j : ℝ) + 1) / (N₂ : ℝ)) =
            ((((i : ℝ) + 1) * w₁ - x.1) + 1, (((j : ℝ) + 1) * w₂ - x.2) + 1) by
            refine Prod.ext ?_ ?_ <;> dsimp [w₁, w₂] <;> ring, hmod1, hmod2]
    unfold wickSmeared; simp_rw [wickPoly_one, hcov]
    let rect0 : Set (ℝ × ℝ) := Set.Icc 0 w₁ ×ˢ Set.Icc 0 w₂
    let rectIJ : Set (ℝ × ℝ) := Set.Icc ((i : ℝ) * w₁) (((i : ℝ) + 1) * w₁) ×ˢ Set.Icc ((j : ℝ) * w₂) (((j : ℝ) + 1) * w₂)
    have hsub0 : rect0 ⊆ unitSquare := fun x hx =>
      ⟨⟨hx.1.1, hx.1.2.trans (inv_le_one_of_one_le₀ (by exact_mod_cast hN₁))⟩,
       ⟨hx.2.1, hx.2.2.trans (inv_le_one_of_one_le₀ (by exact_mod_cast hN₂))⟩⟩
    have hsubij : rectIJ ⊆ unitSquare := fun y hy => by
      have hi1 : ((i : ℝ) + 1) * w₁ ≤ 1 := by dsimp [w₁]; rw [← div_eq_mul_inv, div_le_one hN1pos]; exact_mod_cast (by omega : i + 1 ≤ N₁)
      have hj1 : ((j : ℝ) + 1) * w₂ ≤ 1 := by dsimp [w₂]; rw [← div_eq_mul_inv, div_le_one hN2pos]; exact_mod_cast (by omega : j + 1 ≤ N₂)
      exact ⟨⟨le_trans (by positivity) hy.1.1, hy.1.2.trans hi1⟩, ⟨le_trans (by positivity) hy.2.1, hy.2.2.trans hj1⟩⟩
    have hL_eq : ∫ x in unitSquare, gffCutoff K ω (φ1 x.1, φ2 x.2) * g x =
        ∫ x in rect0, gffCutoff K ω (φ1 x.1, φ2 x.2) * g x := by
      rw [← integral_indicator measurableSet_unitSquare, ← integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
      congr 1; ext x; by_cases hx0 : x ∈ rect0
      · rw [Set.indicator_of_mem (hsub0 hx0), Set.indicator_of_mem hx0]
      · by_cases hxu : x ∈ unitSquare
        · rw [Set.indicator_of_mem hxu, Set.indicator_of_notMem hx0]
          have : g x = 0 := by
            by_cases h1 : w₁ < x.1
            · exact hg_s1 x hxu h1
            · exact hg_s2 x hxu (by by_contra h2; push Not at h1 h2; exact hx0 ⟨⟨hxu.1.1, h1⟩, ⟨hxu.2.1, h2⟩⟩)
          simp [this]
        · rw [Set.indicator_of_notMem hxu, Set.indicator_of_notMem hx0]
    have hR_eq : ∫ y in unitSquare, gffCutoff K ω y * tileTestFn N₁ N₂ i j g y =
        ∫ y in rectIJ, gffCutoff K ω y * tileTestFn N₁ N₂ i j g y := by
      rw [← integral_indicator measurableSet_unitSquare, ← integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
      congr 1; ext y; by_cases hy : y ∈ rectIJ
      · rw [Set.indicator_of_mem (hsubij hy), Set.indicator_of_mem hy]
      · by_cases hyu : y ∈ unitSquare
        · rw [Set.indicator_of_mem hyu, Set.indicator_of_notMem hy]
          have : tileTestFn N₁ N₂ i j g y = 0 := by
            unfold tileTestFn; dsimp only; rw [if_neg]; intro hc; exact hy ⟨⟨hc.1, hc.2.1⟩, ⟨hc.2.2.1, hc.2.2.2⟩⟩
          simp [this]
        · rw [Set.indicator_of_notMem hyu, Set.indicator_of_notMem hy]
    rw [hL_eq, hR_eq, Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict]
    have hint_L : Integrable (fun x : ℝ × ℝ => gffCutoff K ω (φ1 x.1, φ2 x.2) * g x)
        ((volume.restrict (Set.Icc 0 w₁)).prod (volume.restrict (Set.Icc 0 w₂))) := by
      have hcont : Continuous fun x : ℝ × ℝ => gffCutoff K ω (φ1 x.1, φ2 x.2) := by
        have h1 : Continuous φ1 := by dsimp [φ1]; split_ifs <;> fun_prop
        have h2 : Continuous φ2 := by dsimp [φ2]; split_ifs <;> fun_prop
        exact (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_fourierBasis2D k)).comp
          ((h1.comp continuous_fst).prodMk (h2.comp continuous_snd))
      obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact rect0).exists_bound_of_continuousOn hcont.continuousOn
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (integrableOn_const (C := max C 0 * M) (by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).mono'
        (hcont.measurable.mul hg_m).aestronglyMeasurable ((ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono fun x hx => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((by simpa [Real.norm_eq_abs] using hC x hx : |_| ≤ C).trans (le_max_left _ _))
            (hg_bd x (hsub0 hx)) (abs_nonneg _) (le_max_right _ _))
    have hint_R : Integrable (fun y : ℝ × ℝ => gffCutoff K ω y * tileTestFn N₁ N₂ i j g y)
        ((volume.restrict (Set.Icc ((i : ℝ) * w₁) (((i : ℝ) + 1) * w₁))).prod
         (volume.restrict (Set.Icc ((j : ℝ) * w₂) (((j : ℝ) + 1) * w₂)))) := by
      have hcont : Continuous fun y : ℝ × ℝ => gffCutoff K ω y :=
        continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_fourierBasis2D k)
      obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact rectIJ).exists_bound_of_continuousOn hcont.continuousOn
      rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
      exact (integrableOn_const (C := max C 0 * M) (by
        rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, Real.volume_Icc]; exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).mono'
        (hcont.measurable.mul (measurable_tileTestFn N₁ N₂ i j hg_m)).aestronglyMeasurable
        ((ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono fun y hy => by
          rw [Real.norm_eq_abs, abs_mul]
          exact mul_le_mul ((by simpa [Real.norm_eq_abs] using hC y hy : |_| ≤ C).trans (le_max_left _ _))
            (abs_tileTestFn_le hN₁ hN₂ hM hg_bd y) (abs_nonneg _) (le_max_right _ _))
    rw [integral_prod _ hint_L, integral_prod _ hint_R]
    have hinv1 : ∀ u, chessCoord w₁ i u = if s1 then ((i : ℝ) + 1) * w₁ - u else u - (i : ℝ) * w₁ := fun u => by
      dsimp only [chessCoord, s1]; by_cases hi2 : i % 2 = 0 <;> simp [hi2]
    have hinv2 : ∀ v, chessCoord w₂ j v = if s2 then ((j : ℝ) + 1) * w₂ - v else v - (j : ℝ) * w₂ := fun v => by
      dsimp only [chessCoord, s2]; by_cases hj2 : j % 2 = 0 <;> simp [hj2]
    have hinner : ∀ t₁ ∈ Set.Icc 0 w₁,
        ∫ t₂ in Set.Icc 0 w₂, gffCutoff K ω (φ1 t₁, φ2 t₂) * g (t₁, t₂) =
        ∫ v in Set.Icc ((j : ℝ) * w₂) (((j : ℝ) + 1) * w₂), gffCutoff K ω (φ1 t₁, v) * g (t₁, chessCoord w₂ j v) := fun t₁ _ => by
      have haff := integral_Icc_affine s2 ((j : ℝ) * w₂) (((j : ℝ) + 1) * w₂) (fun v => gffCutoff K ω (φ1 t₁, v) * g (t₁, chessCoord w₂ j v))
      rw [show ((j : ℝ) + 1) * w₂ - (j : ℝ) * w₂ = w₂ by ring] at haff; rw [← haff]
      refine setIntegral_congr_fun measurableSet_Icc fun t₂ _ => ?_
      dsimp only [φ2]; rw [hinv2]; cases s2 <;> simp
    have houter := integral_Icc_affine s1 ((i : ℝ) * w₁) (((i : ℝ) + 1) * w₁)
      (fun u => ∫ v in Set.Icc ((j : ℝ) * w₂) (((j : ℝ) + 1) * w₂), gffCutoff K ω (u, v) * tileTestFn N₁ N₂ i j g (u, v))
    rw [show ((i : ℝ) + 1) * w₁ - (i : ℝ) * w₁ = w₁ by ring] at houter
    rw [setIntegral_congr_fun measurableSet_Icc hinner, ← houter]
    refine setIntegral_congr_fun measurableSet_Icc fun t₁ ht₁ => setIntegral_congr_fun measurableSet_Icc fun v hv => ?_
    have hu_mem : (if s1 then ((i : ℝ) + 1) * w₁ - t₁ else (i : ℝ) * w₁ + t₁) ∈ Set.Icc ((i : ℝ) * w₁) (((i : ℝ) + 1) * w₁) := by
      cases s1 <;> simp <;> constructor <;> linarith [ht₁.1, ht₁.2]
    have hinv_t1 : chessCoord w₁ i (if s1 then ((i : ℝ) + 1) * w₁ - t₁ else (i : ℝ) * w₁ + t₁) = t₁ := by
      rw [hinv1]; cases s1 <;> simp
    dsimp only [tileTestFn, φ1]
    cases hs1 : s1 <;> simp only [hs1, ↓reduceIte, Bool.false_eq_true] at hu_mem hinv_t1 ⊢ <;>
      rw [if_pos ⟨hu_mem.1, hu_mem.2, hv.1, hv.2⟩, hinv_t1]
  have hae := ((he_mp.quasiMeasurePreserving.ae_eq_comp (wickLimitRep_ae_eq m hm le_rfl hg_m hM hg_bd)).trans
    (wickSmearedLimit_comp_mp hm le_rfl e he_mp hg_m (measurable_tileTestFn N₁ N₂ i j hg_m) hM hM hg_bd
      (fun y _ => abs_tileTestFn_le hN₁ hN₂ hM hg_bd y) hN_eq)).trans (wickLimitRep_ae_eq _ _ _ _ _ _).symm
  exact hae.mono fun ω hω => by dsimp only [Function.comp_apply] at hω; rwa [he_eq] at hω

/-- Tiling cell `(0, 0)` by `tileMap N N i j` reproduces `cellAvgRep N i j` almost everywhere. -/
theorem cellAvgRep_comp_tileMap_ae {N : ℕ} (hN : 1 ≤ N) {m₀ : ℝ} (hm₀ : 0 < m₀) {i j : ℕ}
    (hi : i < N) (hj : j < N) :
    (fun ω => cellAvgRep N hN m₀ hm₀ 0 0 (tileMap N N i j ω)) =ᵐ[torusGFFMeasure N hN m₀ hm₀]
      cellAvgRep N hN m₀ hm₀ i j := by
  have htile := wickLimitRep_comp_tileMap_ae (torusMass_pos hN hm₀) hN hN hi hj
    (measurable_cellInd N 0 0) (sq_nonneg (N : ℝ)) (fun y _ => abs_cellInd_le N 0 0 y)
    (fun y _ hy => by unfold cellInd; dsimp only; rw [if_neg]; intro h; linarith [h.2.1])
    (fun y _ hy => by unfold cellInd; dsimp only; rw [if_neg]; intro h; linarith [h.2.2.2])
  have hfn : tileTestFn N N i j (cellInd N 0 0) = cellInd N i j := funext fun y => by
    unfold tileTestFn cellInd; dsimp only
    by_cases hc : (i : ℝ) * (N : ℝ)⁻¹ ≤ y.1 ∧ y.1 ≤ ((i : ℝ) + 1) * (N : ℝ)⁻¹ ∧
        (j : ℝ) * (N : ℝ)⁻¹ ≤ y.2 ∧ y.2 ≤ ((j : ℝ) + 1) * (N : ℝ)⁻¹
    · rw [if_pos hc, if_pos hc, if_pos]
      have h1 := chessCoord_mem_Icc (N : ℝ)⁻¹ i hc.1 hc.2.1
      have h2 := chessCoord_mem_Icc (N : ℝ)⁻¹ j hc.2.2.1 hc.2.2.2
      simp only [Nat.cast_zero, zero_mul, zero_add, one_mul]; exact ⟨h1.1, h1.2, h2.1, h2.2⟩
    · rw [if_neg hc, if_neg hc]
  have hae_lim := wickSmearedLimit_ae_eq_of_ae_test (torusMass_pos hN hm₀) le_rfl
    (measurable_tileTestFn N N i j (measurable_cellInd N 0 0)) (measurable_cellInd N i j)
    (sq_nonneg (N : ℝ)) (sq_nonneg (N : ℝ))
    (fun y _ => abs_tileTestFn_le hN hN (sq_nonneg _) (fun z _ => abs_cellInd_le N 0 0 z) y)
    (fun y _ => abs_cellInd_le N i j y) (Eventually.of_forall fun y => congrFun hfn y)
  refine htile.trans ?_
  filter_upwards [wickLimitRep_ae_eq (torusMass N m₀) (torusMass_pos hN hm₀) le_rfl
      (measurable_tileTestFn N N i j (measurable_cellInd N 0 0)) (sq_nonneg _)
      (fun y _ => abs_tileTestFn_le hN hN (sq_nonneg _) (fun z _ => abs_cellInd_le N 0 0 z) y),
    wickLimitRep_ae_eq (torusMass N m₀) (torusMass_pos hN hm₀) le_rfl (measurable_cellInd N i j)
      (sq_nonneg _) (fun y _ => abs_cellInd_le N i j y)] with ω h1 h2
  change _ = wickLimitRep _ _ _ _ _ _ ω
  rw [h1, hae_lim, ← h2]

/-- Tiling domino `(0, 0)` by `tileMap h (2h) i j` reproduces `peierlsJumpFn σ (dominoJumpRep h i j)`
almost everywhere (sign flips for odd `i` are absorbed by `peierlsJumpFn_even`). -/
theorem peierlsJump_dominoJumpRep_comp_tileMap_ae {h : ℕ} (hh : 1 ≤ h) {m₀ : ℝ} (hm₀ : 0 < m₀)
    (σ : ℝ) {i j : ℕ} (hi : i < h) (hj : j < 2 * h) :
    (fun ω => peierlsJumpFn σ (dominoJumpRep h hh m₀ hm₀ 0 0 (tileMap h (2 * h) i j ω))) =ᵐ[torusGFFMeasure (2 * h) (by omega) m₀ hm₀]
      fun ω => peierlsJumpFn σ (dominoJumpRep h hh m₀ hm₀ i j ω) := by
  have hN : 1 ≤ 2 * h := by omega
  have hNm : 0 < torusMass (2 * h) m₀ := torusMass_pos hN hm₀
  have htile := wickLimitRep_comp_tileMap_ae hNm hh hN hi hj
    (measurable_dominoDiffInd h 0 0) (by positivity) (fun y _ => abs_dominoDiffInd_le h 0 0 y)
    (fun y _ hy => by
      unfold dominoDiffInd cellInd; simp only [mul_zero, zero_add, Nat.cast_one, Nat.cast_zero]
      have h1 : ¬ ((1 : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ≤ y.1 ∧ y.1 ≤ ((1 : ℝ) + 1) * ((2 * h : ℕ) : ℝ)⁻¹ ∧
          (0 : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ≤ y.2 ∧ y.2 ≤ (1 : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹) := fun hc => by
        have h2 : ((1 : ℝ) + 1) * ((2 * h : ℕ) : ℝ)⁻¹ = (h : ℝ)⁻¹ := by push_cast; field_simp; ring
        linarith [hc.2.1]
      have h0 : ¬ ((0 : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ≤ y.1 ∧ y.1 ≤ (1 : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ∧
          (0 : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ≤ y.2 ∧ y.2 ≤ (1 : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹) := fun hc => by
        have h2 : (1 : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ≤ (h : ℝ)⁻¹ := by
          rw [one_mul, inv_le_inv₀ (by positivity) (by positivity)]; exact_mod_cast (by omega : h ≤ 2 * h)
        linarith [hc.2.1]
      rw [if_neg h1, if_neg h0, sub_self])
    (fun y _ hy => by
      unfold dominoDiffInd cellInd; simp only [mul_zero, zero_add, Nat.cast_one, Nat.cast_zero]
      have h1 : ¬ ((1 : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ≤ y.1 ∧ y.1 ≤ ((1 : ℝ) + 1) * ((2 * h : ℕ) : ℝ)⁻¹ ∧
          (0 : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ≤ y.2 ∧ y.2 ≤ (1 : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹) := fun hc => by linarith [hc.2.2.2]
      have h0 : ¬ ((0 : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ≤ y.1 ∧ y.1 ≤ (1 : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ∧
          (0 : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ≤ y.2 ∧ y.2 ≤ (1 : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹) := fun hc => by linarith [hc.2.2.2]
      rw [if_neg h1, if_neg h0, sub_self])
  let sgn : ℝ := if i % 2 = 0 then 1 else -1
  have hae_test : tileTestFn h (2 * h) i j (dominoDiffInd h 0 0) =ᵐ[volume.restrict unitSquare]
      fun y => sgn * dominoDiffInd h i j y := by
    have hz : volume {y : ℝ × ℝ | y.1 = (2 * (i : ℝ) + 1) * ((2 * h : ℕ) : ℝ)⁻¹} = 0 := by
      rw [show {y : ℝ × ℝ | y.1 = (2 * (i : ℝ) + 1) * ((2 * h : ℕ) : ℝ)⁻¹} =
        {(2 * (i : ℝ) + 1) * ((2 * h : ℕ) : ℝ)⁻¹} ×ˢ (Set.univ : Set ℝ) by ext ⟨a, b⟩; simp,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    filter_upwards [ae_restrict_of_ae (by rw [ae_iff]; simpa using hz : ∀ᵐ y : ℝ × ℝ, y.1 ≠ (2 * (i : ℝ) + 1) * ((2 * h : ℕ) : ℝ)⁻¹)] with y hy
    have hw_eq : (h : ℝ)⁻¹ = 2 * ((2 * h : ℕ) : ℝ)⁻¹ := by push_cast; field_simp
    have hlo : (i : ℝ) * (h : ℝ)⁻¹ = ((2 * i : ℕ) : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ := by rw [hw_eq]; push_cast; ring
    have hhi : ((i : ℝ) + 1) * (h : ℝ)⁻¹ = (((2 * i + 1 : ℕ) : ℝ) + 1) * ((2 * h : ℕ) : ℝ)⁻¹ := by rw [hw_eq]; push_cast; ring
    have hmid : (2 * (i : ℝ) + 1) * ((2 * h : ℕ) : ℝ)⁻¹ = ((2 * i + 1 : ℕ) : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ := by push_cast; ring
    have hmid2 : (((2 * i : ℕ) : ℝ) + 1) * ((2 * h : ℕ) : ℝ)⁻¹ = (2 * (i : ℝ) + 1) * ((2 * h : ℕ) : ℝ)⁻¹ := by push_cast; ring
    unfold tileTestFn dominoDiffInd cellInd; simp only [sgn, mul_zero, zero_add, Nat.cast_one, Nat.cast_zero]
    by_cases hc : (i : ℝ) * (h : ℝ)⁻¹ ≤ y.1 ∧ y.1 ≤ ((i : ℝ) + 1) * (h : ℝ)⁻¹ ∧
        (j : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ≤ y.2 ∧ y.2 ≤ ((j : ℝ) + 1) * ((2 * h : ℕ) : ℝ)⁻¹
    · rw [if_pos hc]
      have h2m := chessCoord_mem_Icc ((2 * h : ℕ) : ℝ)⁻¹ j hc.2.2.1 hc.2.2.2
      have h2m' : (0 : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ≤ chessCoord ((2 * h : ℕ) : ℝ)⁻¹ j y.2 ∧
          chessCoord ((2 * h : ℕ) : ℝ)⁻¹ j y.2 ≤ (1 : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ := by
        simpa only [zero_mul, one_mul] using h2m
      rcases lt_or_gt_of_ne hy with hlt | hgt
      · have hc0 : ((2 * i : ℕ) : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ≤ y.1 ∧ y.1 ≤ (((2 * i : ℕ) : ℝ) + 1) * ((2 * h : ℕ) : ℝ)⁻¹ ∧
            (j : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ≤ y.2 ∧ y.2 ≤ ((j : ℝ) + 1) * ((2 * h : ℕ) : ℝ)⁻¹ :=
          ⟨by linarith [hc.1], by linarith, hc.2.2.1, hc.2.2.2⟩
        have hc1 : ¬ (((2 * i + 1 : ℕ) : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ≤ y.1 ∧ y.1 ≤ (((2 * i + 1 : ℕ) : ℝ) + 1) * ((2 * h : ℕ) : ℝ)⁻¹ ∧
            (j : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ≤ y.2 ∧ y.2 ≤ ((j : ℝ) + 1) * ((2 * h : ℕ) : ℝ)⁻¹) := fun h' => by linarith [h'.1]
        rw [if_neg hc1, if_pos hc0]
        by_cases hi2 : i % 2 = 0
        · have hu : chessCoord (h : ℝ)⁻¹ i y.1 = y.1 - (i : ℝ) * (h : ℝ)⁻¹ := by unfold chessCoord; rw [if_pos hi2]
          have hL : 0 ≤ chessCoord (h : ℝ)⁻¹ i y.1 ∧ chessCoord (h : ℝ)⁻¹ i y.1 < ((2 * h : ℕ) : ℝ)⁻¹ := by rw [hu]; exact ⟨by linarith [hc.1], by linarith⟩
          rw [if_pos hi2, if_neg (fun h' => by linarith [h'.1]), if_pos ⟨by linarith [hL.1], by linarith [hL.2], h2m'.1, h2m'.2⟩]; ring
        · have hu : chessCoord (h : ℝ)⁻¹ i y.1 = ((i : ℝ) + 1) * (h : ℝ)⁻¹ - y.1 := by unfold chessCoord; rw [if_neg hi2]
          have hR : ((2 * h : ℕ) : ℝ)⁻¹ < chessCoord (h : ℝ)⁻¹ i y.1 ∧ chessCoord (h : ℝ)⁻¹ i y.1 ≤ 2 * ((2 * h : ℕ) : ℝ)⁻¹ := by rw [hu]; exact ⟨by linarith, by linarith [hc.1]⟩
          rw [if_neg hi2, if_pos ⟨by linarith [hR.1], by linarith [hR.2], h2m'.1, h2m'.2⟩, if_neg (fun h' => by linarith [h'.2.1])]; ring
      · have hc1 : ((2 * i + 1 : ℕ) : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ≤ y.1 ∧ y.1 ≤ (((2 * i + 1 : ℕ) : ℝ) + 1) * ((2 * h : ℕ) : ℝ)⁻¹ ∧
            (j : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ≤ y.2 ∧ y.2 ≤ ((j : ℝ) + 1) * ((2 * h : ℕ) : ℝ)⁻¹ :=
          ⟨by linarith, by linarith [hc.2.1], hc.2.2.1, hc.2.2.2⟩
        have hc0 : ¬ (((2 * i : ℕ) : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ≤ y.1 ∧ y.1 ≤ (((2 * i : ℕ) : ℝ) + 1) * ((2 * h : ℕ) : ℝ)⁻¹ ∧
            (j : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ≤ y.2 ∧ y.2 ≤ ((j : ℝ) + 1) * ((2 * h : ℕ) : ℝ)⁻¹) := fun h' => by linarith [h'.2.1]
        rw [if_pos hc1, if_neg hc0]
        by_cases hi2 : i % 2 = 0
        · have hu : chessCoord (h : ℝ)⁻¹ i y.1 = y.1 - (i : ℝ) * (h : ℝ)⁻¹ := by unfold chessCoord; rw [if_pos hi2]
          have hR : ((2 * h : ℕ) : ℝ)⁻¹ < chessCoord (h : ℝ)⁻¹ i y.1 ∧ chessCoord (h : ℝ)⁻¹ i y.1 ≤ 2 * ((2 * h : ℕ) : ℝ)⁻¹ := by rw [hu]; exact ⟨by linarith, by linarith [hc.2.1]⟩
          rw [if_pos hi2, if_pos ⟨by linarith [hR.1], by linarith [hR.2], h2m'.1, h2m'.2⟩, if_neg (fun h' => by linarith [h'.2.1])]; ring
        · have hu : chessCoord (h : ℝ)⁻¹ i y.1 = ((i : ℝ) + 1) * (h : ℝ)⁻¹ - y.1 := by unfold chessCoord; rw [if_neg hi2]
          have hL : 0 ≤ chessCoord (h : ℝ)⁻¹ i y.1 ∧ chessCoord (h : ℝ)⁻¹ i y.1 < ((2 * h : ℕ) : ℝ)⁻¹ := by rw [hu]; exact ⟨by linarith [hc.2.1], by linarith⟩
          rw [if_neg hi2, if_neg (fun h' => by linarith [h'.1]), if_pos ⟨by linarith [hL.1], by linarith [hL.2], h2m'.1, h2m'.2⟩]; ring
    · rw [if_neg hc]
      have h1 : ¬ (((2 * i + 1 : ℕ) : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ≤ y.1 ∧ y.1 ≤ (((2 * i + 1 : ℕ) : ℝ) + 1) * ((2 * h : ℕ) : ℝ)⁻¹ ∧
          (j : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ≤ y.2 ∧ y.2 ≤ ((j : ℝ) + 1) * ((2 * h : ℕ) : ℝ)⁻¹) := fun h' =>
        hc ⟨by linarith [h'.1, inv_pos.mpr (by positivity : (0 : ℝ) < ((2 * h : ℕ) : ℝ))], by linarith [h'.2.1], h'.2.2.1, h'.2.2.2⟩
      have h0 : ¬ (((2 * i : ℕ) : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ≤ y.1 ∧ y.1 ≤ (((2 * i : ℕ) : ℝ) + 1) * ((2 * h : ℕ) : ℝ)⁻¹ ∧
          (j : ℝ) * ((2 * h : ℕ) : ℝ)⁻¹ ≤ y.2 ∧ y.2 ≤ ((j : ℝ) + 1) * ((2 * h : ℕ) : ℝ)⁻¹) := fun h' =>
        hc ⟨by linarith [h'.1], by linarith [h'.2.1, inv_pos.mpr (by positivity : (0 : ℝ) < ((2 * h : ℕ) : ℝ))], h'.2.2.1, h'.2.2.2⟩
      rw [if_neg h1, if_neg h0, sub_self, mul_zero]
  have hsgn_abs : |sgn| = 1 := by dsimp [sgn]; split_ifs <;> norm_num
  have hlim_eq := wickSmearedLimit_ae_eq_of_ae_test hNm le_rfl
    (measurable_tileTestFn h (2 * h) i j (measurable_dominoDiffInd h 0 0))
    ((measurable_dominoDiffInd h i j).const_mul sgn)
    (by positivity : (0 : ℝ) ≤ 2 * ((2 * h : ℕ) : ℝ) ^ 2)
    (by positivity : (0 : ℝ) ≤ 2 * ((2 * h : ℕ) : ℝ) ^ 2)
    (fun y _ => abs_tileTestFn_le hh hN (by positivity) (fun z _ => abs_dominoDiffInd_le h 0 0 z) y)
    (fun y _ => by rw [abs_mul, hsgn_abs, one_mul]; exact abs_dominoDiffInd_le h i j y) hae_test
  have hcm := wickSmearedLimit_const_mul hNm le_rfl sgn (measurable_dominoDiffInd h i j)
    (by positivity : (0 : ℝ) ≤ 2 * ((2 * h : ℕ) : ℝ) ^ 2) (fun y _ => abs_dominoDiffInd_le h i j y)
  filter_upwards [htile,
    wickLimitRep_ae_eq (torusMass (2 * h) m₀) hNm le_rfl (measurable_tileTestFn h (2 * h) i j (measurable_dominoDiffInd h 0 0))
      (by positivity : (0 : ℝ) ≤ 2 * ((2 * h : ℕ) : ℝ) ^ 2) (fun y _ => abs_tileTestFn_le hh hN (by positivity) (fun z _ => abs_dominoDiffInd_le h 0 0 z) y),
    wickLimitRep_ae_eq (torusMass (2 * h) m₀) hNm le_rfl (measurable_dominoDiffInd h i j)
      (by positivity : (0 : ℝ) ≤ 2 * ((2 * h : ℕ) : ℝ) ^ 2) (fun y _ => abs_dominoDiffInd_le h i j y),
    Lp.coeFn_smul sgn (wickSmearedLimit (torusMass (2 * h) m₀) hNm le_rfl (measurable_dominoDiffInd h i j)
      (by positivity : (0 : ℝ) ≤ 2 * ((2 * h : ℕ) : ℝ) ^ 2) (fun y _ => abs_dominoDiffInd_le h i j y))] with ω h1 h2 h3 h4
  have hval : dominoJumpRep h hh m₀ hm₀ 0 0 (tileMap h (2 * h) i j ω) = sgn * dominoJumpRep h hh m₀ hm₀ i j ω := by
    change wickLimitRep _ _ _ _ _ _ (tileMap h (2 * h) i j ω) = sgn * wickLimitRep _ _ _ _ _ _ ω
    rw [h1, h2, hlim_eq]
    have hcm' : wickSmearedLimit (torusMass (2 * h) m₀) hNm le_rfl ((measurable_dominoDiffInd h i j).const_mul sgn)
        (by positivity : (0 : ℝ) ≤ 2 * ((2 * h : ℕ) : ℝ) ^ 2)
        (fun y _ => by rw [abs_mul, hsgn_abs, one_mul]; exact abs_dominoDiffInd_le h i j y) =
        sgn • wickSmearedLimit (torusMass (2 * h) m₀) hNm le_rfl (measurable_dominoDiffInd h i j)
          (by positivity : (0 : ℝ) ≤ 2 * ((2 * h : ℕ) : ℝ) ^ 2) (fun y _ => abs_dominoDiffInd_le h i j y) := by
      simpa only [hsgn_abs, one_mul] using hcm
    rw [hcm', h4, Pi.smul_apply, smul_eq_mul, ← h3]
  rw [hval]; dsimp only [sgn]; split_ifs
  · rw [one_mul]
  · rw [neg_one_mul, peierlsJumpFn_even]

/-- Shifting by `(1/N, 0)` advances the x-cell index by `1 mod N` almost everywhere. -/
theorem cellAvgRep_comp_translate_cell1_ae {N : ℕ} (hN : 1 ≤ N) {m₀ : ℝ} (hm₀ : 0 < m₀)
    (i j : Fin N) :
    (fun ω => cellAvgRep N hN m₀ hm₀ i.1 j.1 (gffTranslate ((N : ℝ)⁻¹, 0) ω)) =ᵐ[torusGFFMeasure N hN m₀ hm₀]
      cellAvgRep N hN m₀ hm₀ (finSuccMod i).1 j.1 := by
  have hNm := torusMass_pos hN hm₀
  let fshift : ℝ × ℝ → ℝ := fun x => cellInd N i.1 j.1 (fractPt (x.1 - (N : ℝ)⁻¹, x.2 - 0))
  have hfs_m : Measurable fshift := (measurable_cellInd N i.1 j.1).comp
    (measurable_fractPt.comp ((measurable_fst.sub measurable_const).prodMk (measurable_snd.sub measurable_const)))
  have hcomp := wickSmearedLimit_comp_mp hNm le_rfl (gffTranslateEquiv ((N : ℝ)⁻¹, 0))
    (measurePreserving_gffTranslate _ hNm ((N : ℝ)⁻¹, 0))
    (measurable_cellInd N i.1 j.1) hfs_m (sq_nonneg _) (sq_nonneg _)
    (fun y _ => abs_cellInd_le N i.1 j.1 y) (fun y _ => abs_cellInd_le N i.1 j.1 _)
    (fun K ω => wickSmeared_translate (torusMass N m₀) K 1 ((N : ℝ)⁻¹, 0)
      (measurable_cellInd N i.1 j.1) (sq_nonneg _) (fun y _ => abs_cellInd_le N i.1 j.1 y) ω)
  have hae_test : fshift =ᵐ[volume.restrict unitSquare] cellInd N (finSuccMod i).1 j.1 := by
    have hz : ∀ c : ℝ, volume {y : ℝ × ℝ | y.1 = c} = 0 := fun c => by
      rw [show {y : ℝ × ℝ | y.1 = c} = {c} ×ˢ (Set.univ : Set ℝ) by ext ⟨a, b⟩; simp,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    have hz2 : volume {y : ℝ × ℝ | y.2 = 1} = 0 := by
      rw [show {y : ℝ × ℝ | y.2 = 1} = (Set.univ : Set ℝ) ×ˢ {(1 : ℝ)} by ext ⟨a, b⟩; simp,
        Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    filter_upwards [ae_restrict_mem measurableSet_unitSquare,
      ae_restrict_of_ae (by rw [ae_iff]; simpa using hz 0 : ∀ᵐ y : ℝ × ℝ, y.1 ≠ 0),
      ae_restrict_of_ae (by rw [ae_iff]; simpa using hz (N : ℝ)⁻¹ : ∀ᵐ y : ℝ × ℝ, y.1 ≠ (N : ℝ)⁻¹),
      ae_restrict_of_ae (by rw [ae_iff]; simpa using hz 1 : ∀ᵐ y : ℝ × ℝ, y.1 ≠ 1),
      ae_restrict_of_ae (by rw [ae_iff]; simpa using hz2 : ∀ᵐ y : ℝ × ℝ, y.2 ≠ 1)] with y hy hy0 hyw hy1 hy2
    have hfy2 : Int.fract (y.2 - 0) = y.2 := by rw [sub_zero]; exact Int.fract_eq_self.mpr ⟨hy.2.1, lt_of_le_of_ne hy.2.2 hy2⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
    have hNmul : (N : ℝ) * (N : ℝ)⁻¹ = 1 := mul_inv_cancel₀ hNpos.ne'
    dsimp only [fshift, fractPt, cellInd]; rw [hfy2]
    rcases lt_or_gt_of_ne hyw with hlt | hgt
    · have hfy1 : Int.fract (y.1 - (N : ℝ)⁻¹) = y.1 - (N : ℝ)⁻¹ + 1 := by
        have hinv1 : (N : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hN)
        conv_lhs => rw [show y.1 - (N : ℝ)⁻¹ = (y.1 - (N : ℝ)⁻¹ + 1) + ((-1 : ℤ) : ℝ) by push_cast; ring]
        rw [Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨by linarith [hy.1.1], by linarith⟩]
      rw [hfy1]
      by_cases hi_last : i.1 + 1 = N
      · have hsucc : (finSuccMod i).1 = 0 := by dsimp [finSuccMod]; rw [hi_last, Nat.mod_self]
        rw [hsucc]; simp only [Nat.cast_zero]
        have hi_cast : (i.1 : ℝ) = (N : ℝ) - 1 := by exact_mod_cast (by omega : (i.1 : ℤ) = (N : ℤ) - 1)
        have hlo : (i.1 : ℝ) * (N : ℝ)⁻¹ = 1 - (N : ℝ)⁻¹ := by rw [hi_cast, sub_mul, hNmul, one_mul]
        have hhi : ((i.1 : ℝ) + 1) * (N : ℝ)⁻¹ = 1 := by rw [hi_cast]; simp [hNmul]
        have hiff : ((i.1 : ℝ) * (N : ℝ)⁻¹ ≤ y.1 - (N : ℝ)⁻¹ + 1 ∧ y.1 - (N : ℝ)⁻¹ + 1 ≤ ((i.1 : ℝ) + 1) * (N : ℝ)⁻¹) ↔
            ((0 : ℝ) * (N : ℝ)⁻¹ ≤ y.1 ∧ y.1 ≤ ((0 : ℝ) + 1) * (N : ℝ)⁻¹) := by
          rw [hlo, hhi]; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
        by_cases hjc : (j.1 : ℝ) * (N : ℝ)⁻¹ ≤ y.2 ∧ y.2 ≤ ((j.1 : ℝ) + 1) * (N : ℝ)⁻¹
        · by_cases hx : (0 : ℝ) * (N : ℝ)⁻¹ ≤ y.1 ∧ y.1 ≤ ((0 : ℝ) + 1) * (N : ℝ)⁻¹
          · rw [if_pos ⟨(hiff.mpr hx).1, (hiff.mpr hx).2, hjc.1, hjc.2⟩, if_pos ⟨hx.1, hx.2, hjc.1, hjc.2⟩]
          · rw [if_neg (fun h => hx (hiff.mp ⟨h.1, h.2.1⟩)), if_neg (fun h => hx ⟨h.1, h.2.1⟩)]
        · rw [if_neg (fun h => hjc ⟨h.2.2.1, h.2.2.2⟩), if_neg (fun h => hjc ⟨h.2.2.1, h.2.2.2⟩)]
      · have hsucc : (finSuccMod i).1 = i.1 + 1 := by dsimp [finSuccMod]; exact Nat.mod_eq_of_lt (by omega)
        rw [hsucc]
        have hL : ¬ ((i.1 : ℝ) * (N : ℝ)⁻¹ ≤ y.1 - (N : ℝ)⁻¹ + 1 ∧ y.1 - (N : ℝ)⁻¹ + 1 ≤ ((i.1 : ℝ) + 1) * (N : ℝ)⁻¹) := fun h => by
          have hi_le : ((i.1 : ℝ) + 1) * (N : ℝ)⁻¹ ≤ 1 - (N : ℝ)⁻¹ := by
            have : ((i.1 : ℝ) + 2) * (N : ℝ)⁻¹ ≤ 1 := by
              rw [← div_eq_mul_inv, div_le_one hNpos]; exact_mod_cast (by omega : i.1 + 2 ≤ N)
            linarith
          linarith [h.2, lt_of_le_of_ne hy.1.1 (Ne.symm hy0)]
        have hR : ¬ ((((i.1 + 1 : ℕ) : ℝ)) * (N : ℝ)⁻¹ ≤ y.1 ∧ y.1 ≤ ((((i.1 + 1 : ℕ) : ℝ)) + 1) * (N : ℝ)⁻¹) := fun h => by
          have hge : (N : ℝ)⁻¹ ≤ (((i.1 + 1 : ℕ) : ℝ)) * (N : ℝ)⁻¹ := by
            push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) i.1, inv_pos.mpr hNpos]
          linarith [h.1]
        rw [if_neg (fun h => hL ⟨h.1, h.2.1⟩), if_neg (fun h => hR ⟨h.1, h.2.1⟩)]
    · have hfy1 : Int.fract (y.1 - (N : ℝ)⁻¹) = y.1 - (N : ℝ)⁻¹ :=
        Int.fract_eq_self.mpr ⟨by linarith, by linarith [hy.1.2, inv_pos.mpr hNpos]⟩
      rw [hfy1]
      by_cases hi_last : i.1 + 1 = N
      · have hsucc : (finSuccMod i).1 = 0 := by dsimp [finSuccMod]; rw [hi_last, Nat.mod_self]
        rw [hsucc]; simp only [Nat.cast_zero]
        have hi_cast : (i.1 : ℝ) = (N : ℝ) - 1 := by exact_mod_cast (by omega : (i.1 : ℤ) = (N : ℤ) - 1)
        have hlo : (i.1 : ℝ) * (N : ℝ)⁻¹ = 1 - (N : ℝ)⁻¹ := by rw [hi_cast, sub_mul, hNmul, one_mul]
        have hL : ¬ ((i.1 : ℝ) * (N : ℝ)⁻¹ ≤ y.1 - (N : ℝ)⁻¹) := by
          rw [hlo]; linarith [lt_of_le_of_ne hy.1.2 hy1]
        have hR : ¬ (y.1 ≤ ((0 : ℝ) + 1) * (N : ℝ)⁻¹) := by linarith
        rw [if_neg (fun h => hL h.1), if_neg (fun h => hR h.2.1)]
      · have hsucc : (finSuccMod i).1 = i.1 + 1 := by dsimp [finSuccMod]; exact Nat.mod_eq_of_lt (by omega)
        rw [hsucc]
        have hiff : ((i.1 : ℝ) * (N : ℝ)⁻¹ ≤ y.1 - (N : ℝ)⁻¹ ∧ y.1 - (N : ℝ)⁻¹ ≤ ((i.1 : ℝ) + 1) * (N : ℝ)⁻¹) ↔
            ((((i.1 + 1 : ℕ) : ℝ)) * (N : ℝ)⁻¹ ≤ y.1 ∧ y.1 ≤ ((((i.1 + 1 : ℕ) : ℝ)) + 1) * (N : ℝ)⁻¹) := by
          push_cast; constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
        by_cases hjc : (j.1 : ℝ) * (N : ℝ)⁻¹ ≤ y.2 ∧ y.2 ≤ ((j.1 : ℝ) + 1) * (N : ℝ)⁻¹
        · by_cases hx : (((i.1 + 1 : ℕ) : ℝ)) * (N : ℝ)⁻¹ ≤ y.1 ∧ y.1 ≤ ((((i.1 + 1 : ℕ) : ℝ)) + 1) * (N : ℝ)⁻¹
          · rw [if_pos ⟨(hiff.mpr hx).1, (hiff.mpr hx).2, hjc.1, hjc.2⟩, if_pos ⟨hx.1, hx.2, hjc.1, hjc.2⟩]
          · rw [if_neg (fun h => hx (hiff.mp ⟨h.1, h.2.1⟩)), if_neg (fun h => hx ⟨h.1, h.2.1⟩)]
        · rw [if_neg (fun h => hjc ⟨h.2.2.1, h.2.2.2⟩), if_neg (fun h => hjc ⟨h.2.2.1, h.2.2.2⟩)]
  have hlim := wickSmearedLimit_ae_eq_of_ae_test hNm le_rfl hfs_m (measurable_cellInd N (finSuccMod i).1 j.1)
    (sq_nonneg _) (sq_nonneg _) (fun y _ => abs_cellInd_le N i.1 j.1 _) (fun y _ => abs_cellInd_le N _ _ y) hae_test
  filter_upwards [(measurePreserving_gffTranslate _ hNm ((N : ℝ)⁻¹, 0)).quasiMeasurePreserving.ae
      (wickLimitRep_ae_eq _ hNm le_rfl (measurable_cellInd N i.1 j.1) (sq_nonneg _) (fun y _ => abs_cellInd_le N i.1 j.1 y)),
    hcomp, wickLimitRep_ae_eq _ hNm le_rfl (measurable_cellInd N (finSuccMod i).1 j.1) (sq_nonneg _) (fun y _ => abs_cellInd_le N _ _ y)] with ω h1 h2 h3
  change wickLimitRep _ _ _ _ _ _ (gffTranslate ((N : ℝ)⁻¹, 0) ω) = wickLimitRep _ _ _ _ _ _ ω
  rw [h1]; exact h2.trans (by rw [hlim, ← h3])

/-- Coordinate swap exchanges the two cell indices of `cellAvgRep` almost everywhere. -/
theorem cellAvgRep_comp_swap_ae {N : ℕ} (hN : 1 ≤ N) {m₀ : ℝ} (hm₀ : 0 < m₀) (i j : ℕ) :
    (fun ω => cellAvgRep N hN m₀ hm₀ i j (gffSwap ω)) =ᵐ[torusGFFMeasure N hN m₀ hm₀]
      cellAvgRep N hN m₀ hm₀ j i := by
  have hNm := torusMass_pos hN hm₀
  have hcomp := wickSmearedLimit_comp_mp hNm le_rfl gffSwapEquiv (measurePreserving_gffSwap _ hNm)
    (measurable_cellInd N i j) ((measurable_cellInd N i j).comp measurable_swap) (sq_nonneg _) (sq_nonneg _)
    (fun y _ => abs_cellInd_le N i j y) (fun y _ => abs_cellInd_le N i j _) (fun K ω => wickSmeared_swap _ K 1 ω)
  have hfn : (cellInd N i j) ∘ Prod.swap = cellInd N j i := funext fun y => by
    unfold cellInd; dsimp only [Function.comp_apply, Prod.swap]
    by_cases hc : (j : ℝ) * (N : ℝ)⁻¹ ≤ y.1 ∧ y.1 ≤ ((j : ℝ) + 1) * (N : ℝ)⁻¹ ∧
        (i : ℝ) * (N : ℝ)⁻¹ ≤ y.2 ∧ y.2 ≤ ((i : ℝ) + 1) * (N : ℝ)⁻¹
    · rw [if_pos ⟨hc.2.2.1, hc.2.2.2, hc.1, hc.2.1⟩, if_pos hc]
    · rw [if_neg (fun h => hc ⟨h.2.2.1, h.2.2.2, h.1, h.2.1⟩), if_neg hc]
  have hlim := wickSmearedLimit_ae_eq_of_ae_test hNm le_rfl ((measurable_cellInd N i j).comp measurable_swap)
    (measurable_cellInd N j i) (sq_nonneg _) (sq_nonneg _) (fun y _ => abs_cellInd_le N i j _)
    (fun y _ => abs_cellInd_le N j i y) (Eventually.of_forall fun y => congrFun hfn y)
  filter_upwards [(measurePreserving_gffSwap _ hNm).quasiMeasurePreserving.ae
      (wickLimitRep_ae_eq _ hNm le_rfl (measurable_cellInd N i j) (sq_nonneg _) (fun y _ => abs_cellInd_le N i j y)),
    hcomp, wickLimitRep_ae_eq _ hNm le_rfl (measurable_cellInd N j i) (sq_nonneg _) (fun y _ => abs_cellInd_le N j i y)] with ω h1 h2 h3
  change wickLimitRep _ _ _ _ _ _ (gffSwap ω) = wickLimitRep _ _ _ _ _ _ ω
  rw [h1]; exact h2.trans (by rw [hlim, ← h3])

end

end SymmetryPhysics.QFT2D.Phi42D
