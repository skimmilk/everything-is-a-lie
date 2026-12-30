/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.GFFAndTorus.GaussianConditioning
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.DoubleWellAction
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.DominoParseval

/-!
# Fixed-Cutoff `T²_L` Double-Well + Cell-Barrier Martingale Identity

Defines the Neumann-projected cell field `dwCellX`, `dwCellPhiP`, `dwCellVarP`, and double-well +
barrier action `dwCellFK` at fixed UV cutoff `N` and cosine order `K`, proves the exact zero-mode
cell-average identity `dwCellX_zero_eq_cellAvg`, and establishes the fixed-`(N, K)` martingale
inequality `dw_martingale_K` (Hermite martingales for `wickPoly 4` and `wickPoly 2` plus variance
shift `≤ s / m²` per cell).
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

private lemma wickPoly_two_martingale (v₁ : ℝ) (v₂ : ℝ≥0) (x : ℝ) :
    ∫ y, wickPoly 2 (v₁ + (v₂ : ℝ)) (x + y) ∂gaussianReal 0 v₂ = wickPoly 2 v₁ x := by
  obtain ⟨h1, h2, _, _⟩ := integral_pow_gaussianReal_low v₂
  have hi := integrable_pow_gaussianReal_all v₂
  have hexp : (fun y : ℝ => wickPoly 2 (v₁ + (v₂ : ℝ)) (x + y)) =
      fun y => (x ^ 2 - (v₁ + (v₂ : ℝ))) + (2 * x) * y + y ^ 2 := funext fun y => by
    rw [wickPoly_two]; ring
  rw [hexp]
  have i0 : Integrable (fun _ : ℝ => x ^ 2 - (v₁ + (v₂ : ℝ))) (gaussianReal 0 v₂) := integrable_const _
  have i1 : Integrable (fun y : ℝ => (2 * x) * y) (gaussianReal 0 v₂) :=
    ((hi 1).const_mul (2 * x)).congr (Eventually.of_forall fun _ => by simp)
  have i01 : Integrable (fun y : ℝ => (x ^ 2 - (v₁ + (v₂ : ℝ))) + (2 * x) * y) (gaussianReal 0 v₂) := i0.add i1
  have i2 : Integrable (fun y : ℝ => y ^ 2) (gaussianReal 0 v₂) := hi 2
  rw [integral_add i01 i2, integral_add i0 i1, integral_const, integral_const_mul,
    h1, h2, wickPoly_two]; simp; ring

private lemma sq_add_gaussianReal_mean (v₂ : ℝ≥0) (x : ℝ) :
    ∫ y, (x + y) ^ 2 ∂gaussianReal 0 v₂ = x ^ 2 + (v₂ : ℝ) := by
  obtain ⟨h1, h2, _, _⟩ := integral_pow_gaussianReal_low v₂
  have hi := integrable_pow_gaussianReal_all v₂
  have hexp : (fun y : ℝ => (x + y) ^ 2) = fun y => x ^ 2 + (2 * x) * y + y ^ 2 := funext fun y => by ring
  rw [hexp]
  have i0 : Integrable (fun _ : ℝ => x ^ 2) (gaussianReal 0 v₂) := integrable_const _
  have i1 : Integrable (fun y : ℝ => (2 * x) * y) (gaussianReal 0 v₂) :=
    ((hi 1).const_mul (2 * x)).congr (Eventually.of_forall fun _ => by simp)
  have i01 : Integrable (fun y : ℝ => x ^ 2 + (2 * x) * y) (gaussianReal 0 v₂) := i0.add i1
  rw [integral_add i01 (hi 2), integral_add i0 i1, integral_const, integral_const_mul, h1, h2]; simp

def dwCellX (L N K : ℕ) (ω : GFFSample) (α : NeuIdx L K) : ℝ :=
  ∑ k ∈ box2D N, projCoeff L α k * ω k

def dwCellPhiP (L N K : ℕ) (ω : GFFSample) (j : Fin L × Fin L) (x : ℝ × ℝ) : ℝ :=
  ∑ n : Fin (K + 1) × Fin (K + 1), dwCellX L N K ω (j, n) * cos2D (n.1.1, n.2.1) x

def dwCellVarP (L : ℕ) (m : ℝ) (N K : ℕ) (j : Fin L × Fin L) (x : ℝ × ℝ) : ℝ :=
  ∑ k ∈ box2D N, (gffEig (torusMass L m) k)⁻¹ *
    (∑ n : Fin (K + 1) × Fin (K + 1), projCoeff L (j, n) k * cos2D (n.1.1, n.2.1) x) ^ 2

def dwCellFK (L : ℕ) (m lam b c s σ : ℝ) (N K : ℕ) (ω : GFFSample) : ℝ :=
  ∑ j : Fin L × Fin L,
    ((∫ x in unitSquare, (lam * wickPoly 4 (dwCellVarP L m N K j x) (dwCellPhiP L N K ω j x) -
        b * wickPoly 2 (dwCellVarP L m N K j x) (dwCellPhiP L N K ω j x) + c)) +
      s * ((dwCellX L N K ω (j, (0, 0))) ^ 2 - σ ^ 2 / 4))

/-- Exact identity: the `(j, (0, 0))` Neumann-projected coordinate equals the UV-cutoff cell average
`wickSmeared m N 1 (cellInd L j.1 j.2) ω`, independent of cosine order `K`. -/
theorem dwCellX_zero_eq_cellAvg {L : ℕ} (hL : 0 < L) (m : ℝ) (N K : ℕ)
    (j : Fin L × Fin L) (ω : GFFSample) :
    dwCellX L N K ω (j, (0, 0)) = wickSmeared m N 1 (cellInd L j.1.1 j.2.1) ω := by
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hsum : dwCellX L N K ω (j, (0, 0)) = ∫ x in unitSquare, gffCutoff N ω (cellPt L j x) := by
    unfold dwCellX projCoeff gffCutoff
    have hcos0 : ∀ x, cos2D (0, 0) x = 1 := fun x => by unfold cos2D cos1D; norm_num
    simp only [Fin.val_zero]
    simp_rw [hcos0, mul_one, ← integral_mul_const]
    have hint_k : ∀ k ∈ box2D N, IntegrableOn (fun x => fourierBasis2D k (cellPt L j x) * ω k) unitSquare volume := fun k _ =>
      (((continuous_fourierBasis2D k).comp (continuous_cellPt L j)).mul continuous_const).continuousOn.integrableOn_compact
        (isCompact_Icc.prod isCompact_Icc)
    rw [← integral_finsetSum (box2D N) hint_k]
    exact setIntegral_congr_fun measurableSet_unitSquare fun x _ =>
      Finset.sum_congr rfl fun k _ => mul_comm _ _
  rw [hsum]
  let w : ℝ := (L : ℝ)⁻¹
  have hwpos : 0 < w := inv_pos.mpr hLpos
  let rectJ : Set (ℝ × ℝ) := Set.Icc ((j.1.1 : ℝ) * w) (((j.1.1 : ℝ) + 1) * w) ×ˢ
    Set.Icc ((j.2.1 : ℝ) * w) (((j.2.1 : ℝ) + 1) * w)
  have hsubJ : rectJ ⊆ unitSquare := fun y hy => by
    have h1 : ((j.1.1 : ℝ) + 1) * w ≤ 1 := by
      dsimp [w]; rw [← div_eq_mul_inv, div_le_one hLpos]; exact_mod_cast (by omega : j.1.1 + 1 ≤ L)
    have h2 : ((j.2.1 : ℝ) + 1) * w ≤ 1 := by
      dsimp [w]; rw [← div_eq_mul_inv, div_le_one hLpos]; exact_mod_cast (by omega : j.2.1 + 1 ≤ L)
    exact ⟨⟨le_trans (by positivity) hy.1.1, hy.1.2.trans h1⟩, ⟨le_trans (by positivity) hy.2.1, hy.2.2.trans h2⟩⟩
  have hcont_φ : Continuous (gffCutoff N ω) :=
    continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_fourierBasis2D k)
  unfold wickSmeared; simp_rw [wickPoly_one]
  have hR : ∫ y in unitSquare, gffCutoff N ω y * cellInd L j.1.1 j.2.1 y =
      (L : ℝ) ^ 2 * ∫ y in rectJ, gffCutoff N ω y := by
    rw [← integral_const_mul, ← integral_indicator measurableSet_unitSquare,
      ← integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
    congr 1; ext y; by_cases hy : y ∈ rectJ
    · rw [Set.indicator_of_mem (hsubJ hy), Set.indicator_of_mem hy]
      unfold cellInd; rw [if_pos ⟨hy.1.1, hy.1.2, hy.2.1, hy.2.2⟩]; ring
    · by_cases hyu : y ∈ unitSquare
      · rw [Set.indicator_of_mem hyu, Set.indicator_of_notMem hy]
        have h0 : cellInd L j.1.1 j.2.1 y = 0 := by
          unfold cellInd; rw [if_neg]; intro hc; exact hy ⟨⟨hc.1, hc.2.1⟩, ⟨hc.2.2.1, hc.2.2.2⟩⟩
        simp [h0]
      · rw [Set.indicator_of_notMem hyu, Set.indicator_of_notMem hy]
  rw [hR]
  have hint_L : Integrable (fun x : ℝ × ℝ => gffCutoff N ω (cellPt L j x))
      ((volume.restrict (Set.Icc (0 : ℝ) 1)).prod (volume.restrict (Set.Icc (0 : ℝ) 1))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact (hcont_φ.comp (continuous_cellPt L j)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hint_R : Integrable (gffCutoff N ω)
      ((volume.restrict (Set.Icc ((j.1.1 : ℝ) * w) (((j.1.1 : ℝ) + 1) * w))).prod
       (volume.restrict (Set.Icc ((j.2.1 : ℝ) * w) (((j.2.1 : ℝ) + 1) * w)))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    exact hcont_φ.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have h1d : ∀ (a : ℝ) (f : ℝ → ℝ), Continuous f →
      ∫ t in Set.Icc (a * w) ((a + 1) * w), f t = w * ∫ s in Set.Icc (0 : ℝ) 1, f ((a + s) / (L : ℝ)) := fun a f hf => by
    have hIcc : ∀ (g : ℝ → ℝ) (u v : ℝ), u ≤ v → ∫ t in Set.Icc u v, g t = ∫ t in u..v, g t := fun g u v huv => by
      rw [intervalIntegral.integral_of_le huv, MeasureTheory.integral_Ioc_eq_integral_Ioo, ← MeasureTheory.integral_Icc_eq_integral_Ioo]
    rw [hIcc f (a * w) ((a + 1) * w) (by nlinarith), hIcc (fun s => f ((a + s) / (L : ℝ))) 0 1 zero_le_one]
    have hsub : ∀ s : ℝ, (a + s) / (L : ℝ) = w * s + a * w := fun s => by dsimp [w]; ring
    simp_rw [hsub]
    rw [intervalIntegral.integral_comp_mul_add f hwpos.ne' (a * w)]
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one]
    rw [← mul_assoc, mul_inv_cancel₀ hwpos.ne', one_mul, show w + a * w = (a + 1) * w by ring]
  rw [unitSquare, Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
    integral_prod _ hint_L, integral_prod _ hint_R]
  have hinner : ∀ x₁ : ℝ, ∫ y₂ in Set.Icc ((j.2.1 : ℝ) * w) (((j.2.1 : ℝ) + 1) * w), gffCutoff N ω (x₁, y₂) =
      w * ∫ s₂ in Set.Icc (0 : ℝ) 1, gffCutoff N ω (x₁, ((j.2.1 : ℝ) + s₂) / (L : ℝ)) := fun x₁ =>
    h1d (j.2.1 : ℝ) (fun y₂ => gffCutoff N ω (x₁, y₂)) (hcont_φ.comp (continuous_const.prodMk continuous_id))
  simp_rw [hinner]
  rw [integral_const_mul]
  have houter_c : Continuous fun x₁ : ℝ => ∫ s₂ in Set.Icc (0 : ℝ) 1, gffCutoff N ω (x₁, ((j.2.1 : ℝ) + s₂) / (L : ℝ)) := by
    have hc : Continuous (Function.uncurry fun x₁ s₂ : ℝ => gffCutoff N ω (x₁, ((j.2.1 : ℝ) + s₂) / (L : ℝ))) := by
      show Continuous fun p : ℝ × ℝ => gffCutoff N ω (p.1, ((j.2.1 : ℝ) + p.2) / (L : ℝ))
      exact hcont_φ.comp (by fun_prop)
    exact continuous_parametric_integral_of_continuous hc isCompact_Icc
  rw [h1d (j.1.1 : ℝ) _ houter_c]
  have hLw : (L : ℝ) ^ 2 * (w * w) = 1 := by dsimp [w]; field_simp [hLpos.ne']
  set I := ∫ s₁ in Set.Icc (0 : ℝ) 1, ∫ s₂ in Set.Icc (0 : ℝ) 1,
    gffCutoff N ω (((j.1.1 : ℝ) + s₁) / (L : ℝ), ((j.2.1 : ℝ) + s₂) / (L : ℝ))
  calc ∫ s₁ in Set.Icc (0 : ℝ) 1, ∫ s₂ in Set.Icc (0 : ℝ) 1, gffCutoff N ω (cellPt L j (s₁, s₂))
      = 1 * I := by rw [one_mul]; rfl
    _ = (L : ℝ) ^ 2 * (w * (w * I)) := by
        rw [show (L : ℝ) ^ 2 * (w * (w * I)) = ((L : ℝ) ^ 2 * (w * w)) * I by ring, hLw]

private lemma integrable_one_add_sum_abs_pow_four_dw (ι : Type*) [Fintype ι] :
    Integrable (fun z : ι → ℝ => (1 + ∑ α : ι, |z α|) ^ 4) (stdGaussianPi ι) := by
  let ν := stdGaussianPi ι
  have h4 : ∀ α : ι, Integrable (fun z : ι → ℝ => (z α) ^ 4) ν := fun α => by
    have hmap : ν.map (fun z : ι → ℝ => z α) = gaussianReal 0 1 := by
      simpa [ν, stdGaussianPi] using (MeasureTheory.measurePreserving_eval (fun _ : ι => gaussianReal 0 1) α).map_eq
    have hi := integrable_pow_gaussianReal_all 1 4
    rw [← hmap] at hi
    exact (integrable_map_measure hi.1 (measurable_pi_apply α).aemeasurable).mp hi
  let M : ℝ := ((Fintype.card ι + 1 : ℕ) : ℝ) ^ 3
  have hdom : Integrable (fun z : ι → ℝ => M * (1 + ∑ α : ι, (z α) ^ 4)) ν :=
    ((integrable_const (1 : ℝ)).add (integrable_finsetSum Finset.univ fun α _ => h4 α)).const_mul M
  have hmeas : Measurable (fun z : ι → ℝ => (1 + ∑ α : ι, |z α|) ^ 4) :=
    (measurable_const.add (Finset.measurable_sum Finset.univ fun α _ => (measurable_pi_apply α).abs)).pow_const 4
  refine hdom.mono' hmeas.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  have hcs1 : ∀ (n : ℕ) (f : Fin n → ℝ), (∑ i : Fin n, f i) ^ 2 ≤ (n : ℝ) * ∑ i : Fin n, (f i) ^ 2 := fun n f => by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun _ => (1 : ℝ)) f
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at h; exact h
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let u : Fin (Fintype.card ι + 1) → ℝ := Fin.cases 1 (fun i => |z (e i)|)
  have hu_sum : ∑ i : Fin (Fintype.card ι + 1), u i = 1 + ∑ α : ι, |z α| := by
    rw [Fin.sum_univ_succ]; simp only [u, Fin.cases_zero, Fin.cases_succ]; congr 1
    exact e.sum_comp (fun α => |z α|)
  have hpow4 : (∑ i : Fin (Fintype.card ι + 1), u i) ^ 4 ≤ M * ∑ i : Fin (Fintype.card ι + 1), (u i) ^ 4 := by
    have h1 := hcs1 (Fintype.card ι + 1) u
    have h2 := hcs1 (Fintype.card ι + 1) (fun i => (u i) ^ 2)
    have h1_sq := pow_le_pow_left₀ (sq_nonneg _) h1 2
    rw [← pow_mul, mul_pow] at h1_sq
    have h2' : (∑ i : Fin (Fintype.card ι + 1), (u i) ^ 2) ^ 2 ≤
        ((Fintype.card ι + 1 : ℕ) : ℝ) * ∑ i : Fin (Fintype.card ι + 1), (u i) ^ 4 := by
      simpa only [← pow_mul] using h2
    have h3 := mul_le_mul_of_nonneg_left h2' (sq_nonneg ((Fintype.card ι + 1 : ℕ) : ℝ))
    calc (∑ i, u i) ^ 4 ≤ ((Fintype.card ι + 1 : ℕ) : ℝ) ^ 2 * (∑ i, (u i) ^ 2) ^ 2 := h1_sq
      _ ≤ ((Fintype.card ι + 1 : ℕ) : ℝ) ^ 2 * (((Fintype.card ι + 1 : ℕ) : ℝ) * ∑ i, (u i) ^ 4) := h3
      _ = M * ∑ i, (u i) ^ 4 := by dsimp only [M]; ring
  have hu_four : ∑ i : Fin (Fintype.card ι + 1), (u i) ^ 4 = 1 + ∑ α : ι, (z α) ^ 4 := by
    rw [Fin.sum_univ_succ]; simp only [u, Fin.cases_zero, Fin.cases_succ, one_pow]; congr 1
    rw [← e.sum_comp (fun α => (z α) ^ 4)]
    exact Finset.sum_congr rfl fun i _ => by rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
  rwa [hu_sum, hu_four] at hpow4

/-- Martingale upper bound on `∫ z, G z ∂ν` at fixed `(N, K, ω)`: Hermite martingales for `wickPoly 4`
and `wickPoly 2`, plus variance shift `≤ s / m²` per cell for the cell-average quadratic term. -/
theorem dw_martingale_K {L : ℕ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    (lam b c : ℝ) {s : ℝ} (hs : 0 ≤ s) (σ : ℝ) (N K : ℕ)
    {S : Matrix (NeuIdx L K) (NeuIdx L K) ℝ}
    (hS : S * Sᵀ = neuCovMat m L K - perCovMat m L N K) (ω : GFFSample) :
    let ν := stdGaussianPi (NeuIdx L K)
    let G : (NeuIdx L K → ℝ) → ℝ := fun z => ∑ j : Fin L × Fin L,
      ((∫ x in unitSquare, (lam * wickPoly 4 (neuVar m K x)
          (dwCellPhiP L N K ω j x + ∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ z) (j, n) * cos2D (n.1.1, n.2.1) x) -
        b * wickPoly 2 (neuVar m K x)
          (dwCellPhiP L N K ω j x + ∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ z) (j, n) * cos2D (n.1.1, n.2.1) x) + c)) +
        s * ((dwCellX L N K ω (j, (0, 0)) + (S *ᵥ z) (j, (0, 0))) ^ 2 - σ ^ 2 / 4))
    Integrable G ν ∧ ∫ z, G z ∂ν ≤ dwCellFK L m lam b c s σ N K ω + (L : ℝ) ^ 2 * (s / m ^ 2) := by
  intro ν G
  have h2m : 0 < 2 * m := by positivity
  have hLm : 0 < torusMass L m := torusMass_pos hL hm
  have hnorm_int := integrable_one_add_sum_abs_pow_four_dw (NeuIdx L K)
  have hcell_m : ∀ j : Fin L × Fin L,
      Integrable (fun z =>
        (∫ x in unitSquare, (lam * wickPoly 4 (neuVar m K x)
            (dwCellPhiP L N K ω j x + ∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ z) (j, n) * cos2D (n.1.1, n.2.1) x) -
          b * wickPoly 2 (neuVar m K x)
            (dwCellPhiP L N K ω j x + ∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ z) (j, n) * cos2D (n.1.1, n.2.1) x) + c)) +
          s * ((dwCellX L N K ω (j, (0, 0)) + (S *ᵥ z) (j, (0, 0))) ^ 2 - σ ^ 2 / 4)) ν ∧
      ∫ z, ((∫ x in unitSquare, (lam * wickPoly 4 (neuVar m K x)
            (dwCellPhiP L N K ω j x + ∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ z) (j, n) * cos2D (n.1.1, n.2.1) x) -
          b * wickPoly 2 (neuVar m K x)
            (dwCellPhiP L N K ω j x + ∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ z) (j, n) * cos2D (n.1.1, n.2.1) x) + c)) +
          s * ((dwCellX L N K ω (j, (0, 0)) + (S *ᵥ z) (j, (0, 0))) ^ 2 - σ ^ 2 / 4)) ∂ν ≤
        (∫ x in unitSquare, (lam * wickPoly 4 (dwCellVarP L m N K j x) (dwCellPhiP L N K ω j x) -
          b * wickPoly 2 (dwCellVarP L m N K j x) (dwCellPhiP L N K ω j x) + c)) +
        s * ((dwCellX L N K ω (j, (0, 0))) ^ 2 - σ ^ 2 / 4) + s / m ^ 2 := fun j => by
    let H : (NeuIdx L K → ℝ) → (ℝ × ℝ) → ℝ := fun z x =>
      lam * wickPoly 4 (neuVar m K x)
        (dwCellPhiP L N K ω j x + ∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ z) (j, n) * cos2D (n.1.1, n.2.1) x) -
      b * wickPoly 2 (neuVar m K x)
        (dwCellPhiP L N K ω j x + ∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ z) (j, n) * cos2D (n.1.1, n.2.1) x) + c
    let ρ := (volume : Measure (ℝ × ℝ)).restrict unitSquare
    have hH_int : Integrable (Function.uncurry H) (ν.prod ρ) := by
      let Mphi : ℝ := ∑ n : Fin (K + 1) × Fin (K + 1), |dwCellX L N K ω (j, n)| * 2
      let MS : ℝ := ∑ n : Fin (K + 1) × Fin (K + 1), ∑ β' : NeuIdx L K, |S (j, n) β'| * 2
      let Mv : ℝ := 4 * gffVar (2 * m) K
      let A := max (1 + Mphi) MS
      have hA_ge1 : 1 ≤ A := le_trans (by linarith [Finset.sum_nonneg (s := Finset.univ) fun n _ => mul_nonneg (abs_nonneg (dwCellX L N K ω (j, n))) (by norm_num : (0 : ℝ) ≤ 2)]) (le_max_left _ _)
      let C := (|lam| * (1 + 6 * Mv + 3 * Mv ^ 2) + |b| * (1 + Mv) + |c|) * A ^ 4
      have hH_meas : Measurable (Function.uncurry H) := by
        have hY_m : Measurable (fun p : (NeuIdx L K → ℝ) × (ℝ × ℝ) =>
            dwCellPhiP L N K ω j p.2 + ∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ p.1) (j, n) * cos2D (n.1.1, n.2.1) p.2) :=
          ((continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_cos2D _)).measurable.comp measurable_snd).add
            (Finset.measurable_sum Finset.univ fun n _ =>
              ((Finset.measurable_sum Finset.univ fun β' _ => measurable_const.mul (measurable_pi_apply β')).comp measurable_fst).mul
                ((continuous_cos2D _).measurable.comp measurable_snd))
        exact ((measurable_const.mul ((continuous_wickPoly_twoArg 4).measurable.comp (((continuous_neuVar m K).measurable.comp measurable_snd).prodMk hY_m))).sub
          (measurable_const.mul ((continuous_wickPoly_twoArg 2).measurable.comp (((continuous_neuVar m K).measurable.comp measurable_snd).prodMk hY_m)))).add measurable_const
      refine ((hnorm_int.const_mul C).comp_fst (ν := ρ)).mono' hH_meas.aestronglyMeasurable ?_
      filter_upwards [(Measure.ae_prod_iff_ae_ae (MeasurableSet.univ.prod measurableSet_unitSquare)).mpr
        (Eventually.of_forall fun _ => (ae_restrict_mem measurableSet_unitSquare).mono fun _ hx => ⟨trivial, hx⟩)] with p ⟨_, _⟩
      rw [Real.norm_eq_abs]
      let Z := 1 + ∑ α : NeuIdx L K, |p.1 α|
      have hZ1 : 1 ≤ Z := by linarith [Finset.sum_nonneg (s := Finset.univ) fun α _ => abs_nonneg (p.1 α)]
      have hAZ1 : 1 ≤ A * Z := one_le_mul_of_one_le_of_one_le hA_ge1 hZ1
      let Y := dwCellPhiP L N K ω j p.2 + ∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ p.1) (j, n) * cos2D (n.1.1, n.2.1) p.2
      have hY_bd : |Y| ≤ A * Z := by
        have h1 : |dwCellPhiP L N K ω j p.2| ≤ Mphi :=
          (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => by
            rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_cos2D_le _ p.2) (abs_nonneg _))
        have h2 : |∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ p.1) (j, n) * cos2D (n.1.1, n.2.1) p.2| ≤ MS * ∑ α : NeuIdx L K, |p.1 α| := by
          calc _ ≤ ∑ n : Fin (K + 1) × Fin (K + 1), |(S *ᵥ p.1) (j, n) * cos2D (n.1.1, n.2.1) p.2| := Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ n : Fin (K + 1) × Fin (K + 1), (∑ β' : NeuIdx L K, |S (j, n) β'| * |p.1 β'|) * 2 :=
                Finset.sum_le_sum fun n _ => by
                  rw [abs_mul]; exact mul_le_mul ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun β' _ => by rw [abs_mul]))
                    (abs_cos2D_le _ p.2) (abs_nonneg _) (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))
            _ ≤ ∑ n : Fin (K + 1) × Fin (K + 1), ∑ β' : NeuIdx L K, (|S (j, n) β'| * 2) * ∑ α : NeuIdx L K, |p.1 α| :=
                Finset.sum_le_sum fun n _ => by
                  rw [Finset.sum_mul]; refine Finset.sum_le_sum fun β' _ => ?_
                  have hle : |p.1 β'| ≤ ∑ α : NeuIdx L K, |p.1 α| :=
                    Finset.single_le_sum (f := fun α : NeuIdx L K => |p.1 α|) (fun _ _ => abs_nonneg _) (Finset.mem_univ β')
                  nlinarith [abs_nonneg (S (j, n) β')]
            _ = MS * ∑ α : NeuIdx L K, |p.1 α| := by dsimp only [MS]; simp_rw [← Finset.sum_mul]
        have htri := abs_add_le (dwCellPhiP L N K ω j p.2) (∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ p.1) (j, n) * cos2D (n.1.1, n.2.1) p.2)
        nlinarith [le_max_left (1 + Mphi) MS, le_max_right (1 + Mphi) MS, Finset.sum_nonneg (s := Finset.univ) fun α _ => abs_nonneg (p.1 α)]
      have hMv_nn : 0 ≤ Mv := mul_nonneg (by norm_num) (Finset.sum_nonneg fun k _ => inv_nonneg.mpr (gffEig_pos h2m k).le)
      have hW4 : |wickPoly 4 (neuVar m K p.2) Y| ≤ (1 + 6 * Mv + 3 * Mv ^ 2) * (A * Z) ^ 4 := by
        have h := abs_wickPoly_four_le (neuVar_nonneg hm K p.2) (neuVar_le_four_gffVar m hm K p.2) hY_bd
        nlinarith [one_le_pow₀ (n := 4) hAZ1, pow_le_pow_right₀ hAZ1 (show 2 ≤ 4 by omega)]
      have hW2 : |wickPoly 2 (neuVar m K p.2) Y| ≤ (1 + Mv) * (A * Z) ^ 4 := by
        rw [wickPoly_two]
        have h1 : |Y ^ 2 - neuVar m K p.2| ≤ Y ^ 2 + neuVar m K p.2 := by
          have := abs_sub (Y ^ 2) (neuVar m K p.2)
          rwa [abs_of_nonneg (sq_nonneg Y), abs_of_nonneg (neuVar_nonneg hm K p.2)] at this
        have h2 : Y ^ 2 ≤ (A * Z) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hY_bd 2
        have h3 : neuVar m K p.2 ≤ Mv := neuVar_le_four_gffVar m hm K p.2
        nlinarith [one_le_pow₀ (n := 4) hAZ1, pow_le_pow_right₀ hAZ1 (show 2 ≤ 4 by omega)]
      have htri1 := abs_add_le (lam * wickPoly 4 (neuVar m K p.2) Y - b * wickPoly 2 (neuVar m K p.2) Y) c
      have htri2 := abs_sub (lam * wickPoly 4 (neuVar m K p.2) Y) (b * wickPoly 2 (neuVar m K p.2) Y)
      rw [abs_mul, abs_mul] at htri2
      dsimp only [Function.uncurry, H, C]
      have hpow_ge1 : 1 ≤ (A * Z) ^ 4 := one_le_pow₀ hAZ1
      have h1 := mul_le_mul_of_nonneg_left hW4 (abs_nonneg lam)
      have h2 := mul_le_mul_of_nonneg_left hW2 (abs_nonneg b)
      rw [mul_pow] at h1 h2 hpow_ge1; nlinarith [abs_nonneg c]
    have hA_eq : ∫ z, (∫ x in unitSquare, H z x) ∂ν =
        ∫ x in unitSquare, (lam * wickPoly 4 (dwCellVarP L m N K j x) (dwCellPhiP L N K ω j x) -
          b * wickPoly 2 (dwCellVarP L m N K j x) (dwCellPhiP L N K ω j x) + c) := by
      rw [integral_integral_swap hH_int]
      refine setIntegral_congr_fun measurableSet_unitSquare fun x _ => ?_
      let cv : NeuIdx L K → ℝ := fun α => if α.1 = j then cos2D (α.2.1.1, α.2.2.1) x else 0
      let a : NeuIdx L K → ℝ := Sᵀ *ᵥ cv
      have hY_lin : ∀ z : NeuIdx L K → ℝ,
          ∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ z) (j, n) * cos2D (n.1.1, n.2.1) x = ∑ β' : NeuIdx L K, a β' * z β' := fun z => by
        have h1 : ∑ n : Fin (K + 1) × Fin (K + 1), (S *ᵥ z) (j, n) * cos2D (n.1.1, n.2.1) x = cv ⬝ᵥ (S *ᵥ z) := by
          simp only [dotProduct]
          rw [Fintype.sum_prod_type (f := fun α : NeuIdx L K => cv α * (S *ᵥ z) α),
            Finset.sum_eq_single j (fun j' _ hj' => by simp [cv, hj']) (fun h => absurd (Finset.mem_univ _) h)]
          exact Finset.sum_congr rfl fun n _ => by simp [cv, mul_comm]
        rw [h1, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]; simp only [dotProduct, a]
      have hvar_eq : ∑ β' : NeuIdx L K, (a β') ^ 2 = neuVar m K x - dwCellVarP L m N K j x := by
        have h1 : ∑ β' : NeuIdx L K, (a β') ^ 2 = cv ⬝ᵥ ((neuCovMat m L K - perCovMat m L N K) *ᵥ cv) := by
          rw [← hS, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]; simp only [dotProduct, a, sq]
        rw [h1, Matrix.sub_mulVec, dotProduct_sub]; congr 1
        · rw [neuVar, neuCov_eq_cos2D]
          simp only [dotProduct, neuCovMat, Matrix.mulVec_diagonal]
          rw [Fintype.sum_prod_type (f := fun α : NeuIdx L K => cv α * ((neuEig m (α.2.1.1, α.2.2.1))⁻¹ * cv α)),
            Finset.sum_eq_single j (fun j' _ hj' => by simp [cv, hj']) (fun h => absurd (Finset.mem_univ _) h)]
          exact Finset.sum_congr rfl fun n _ => by simp [cv]; ring
        · dsimp only [dwCellVarP]; simp only [dotProduct, Matrix.mulVec, perCovMat, Matrix.of_apply, Finset.sum_mul, Finset.mul_sum]
          calc ∑ α : NeuIdx L K, ∑ β' : NeuIdx L K, ∑ k ∈ box2D N, cv α * ((gffEig (torusMass L m) k)⁻¹ * projCoeff L α k * projCoeff L β' k * cv β')
              = ∑ α : NeuIdx L K, ∑ k ∈ box2D N, ∑ β' : NeuIdx L K, cv α * ((gffEig (torusMass L m) k)⁻¹ * projCoeff L α k * projCoeff L β' k * cv β') :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
            _ = ∑ k ∈ box2D N, ∑ α : NeuIdx L K, ∑ β' : NeuIdx L K, cv α * ((gffEig (torusMass L m) k)⁻¹ * projCoeff L α k * projCoeff L β' k * cv β') := Finset.sum_comm
            _ = ∑ k ∈ box2D N, (gffEig (torusMass L m) k)⁻¹ * (∑ n : Fin (K + 1) × Fin (K + 1), projCoeff L (j, n) k * cos2D (n.1.1, n.2.1) x) ^ 2 :=
                Finset.sum_congr rfl fun k _ => by
                  have hsum_cv : ∑ α : NeuIdx L K, cv α * projCoeff L α k = ∑ n : Fin (K + 1) × Fin (K + 1), projCoeff L (j, n) k * cos2D (n.1.1, n.2.1) x := by
                    rw [Fintype.sum_prod_type, Finset.sum_eq_single j (fun j' _ hj' => by simp [cv, hj']) (fun h => absurd (Finset.mem_univ _) h)]
                    exact Finset.sum_congr rfl fun n _ => by simp [cv, mul_comm]
                  rw [← hsum_cv, sq, Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun α _ => ?_; rw [Finset.mul_sum, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun β' _ => by ring
      let v₂ : ℝ≥0 := (∑ β' : NeuIdx L K, (a β') ^ 2).toNNReal
      have hv₂_coe : (v₂ : ℝ) = neuVar m K x - dwCellVarP L m N K j x := by
        rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ => sq_nonneg _), hvar_eq]
      have hY_meas : Measurable (fun z : NeuIdx L K → ℝ => ∑ β' : NeuIdx L K, a β' * z β') :=
        Finset.measurable_sum Finset.univ fun β' _ => measurable_const.mul (measurable_pi_apply β')
      have hcont_f : Continuous (fun y : ℝ => lam * wickPoly 4 (neuVar m K x) (dwCellPhiP L N K ω j x + y) -
          b * wickPoly 2 (neuVar m K x) (dwCellPhiP L N K ω j x + y) + c) :=
        ((continuous_const.mul ((continuous_wickPoly 4 _).comp (continuous_const.add continuous_id))).sub
          (continuous_const.mul ((continuous_wickPoly 2 _).comp (continuous_const.add continuous_id)))).add continuous_const
      dsimp only [H]; simp_rw [hY_lin]
      rw [← integral_map hY_meas.aemeasurable hcont_f.aestronglyMeasurable, stdGaussianPi_linear_map_eq a]
      have hi := integrable_pow_gaussianReal_all v₂
      set x₀ := dwCellPhiP L N K ω j x
      set v₀ := neuVar m K x
      have hi4 : Integrable (fun y : ℝ => lam * wickPoly 4 v₀ (x₀ + y)) (gaussianReal 0 v₂) := by
        have h1 : Integrable (fun y : ℝ => (4 * x₀ ^ 3 - 12 * v₀ * x₀) * y) (gaussianReal 0 v₂) :=
          ((hi 1).const_mul (4 * x₀ ^ 3 - 12 * v₀ * x₀)).congr (Eventually.of_forall fun _ => by simp)
        have hsum : Integrable (fun y : ℝ => (x₀ ^ 4 - 6 * v₀ * x₀ ^ 2 + 3 * v₀ ^ 2) +
            (4 * x₀ ^ 3 - 12 * v₀ * x₀) * y + (6 * x₀ ^ 2 - 6 * v₀) * y ^ 2 + (4 * x₀) * y ^ 3 + y ^ 4) (gaussianReal 0 v₂) :=
          ((((integrable_const _).add h1).add ((hi 2).const_mul (6 * x₀ ^ 2 - 6 * v₀))).add ((hi 3).const_mul (4 * x₀))).add (hi 4)
        exact (hsum.const_mul lam).congr (Eventually.of_forall fun _ => by dsimp only; rw [wickPoly_four]; ring)
      have hi2 : Integrable (fun y : ℝ => b * wickPoly 2 v₀ (x₀ + y)) (gaussianReal 0 v₂) := by
        have h1 : Integrable (fun y : ℝ => (2 * x₀) * y) (gaussianReal 0 v₂) :=
          ((hi 1).const_mul (2 * x₀)).congr (Eventually.of_forall fun _ => by simp)
        have hsum : Integrable (fun y : ℝ => (x₀ ^ 2 - v₀) + (2 * x₀) * y + y ^ 2) (gaussianReal 0 v₂) :=
          ((integrable_const _).add h1).add (hi 2)
        exact (hsum.const_mul b).congr (Eventually.of_forall fun _ => by dsimp only; rw [wickPoly_two]; ring)
      have hi42 : Integrable (fun y : ℝ => lam * wickPoly 4 v₀ (x₀ + y) - b * wickPoly 2 v₀ (x₀ + y)) (gaussianReal 0 v₂) :=
        hi4.sub hi2
      rw [integral_add hi42 (integrable_const c), integral_sub hi4 hi2,
        integral_const_mul, integral_const_mul, integral_const,
        show v₀ = dwCellVarP L m N K j x + (v₂ : ℝ) by linarith [hv₂_coe],
        wickPoly_four_martingale, wickPoly_two_martingale]
      simp
    let a0 : NeuIdx L K → ℝ := fun β' => S (j, (0, 0)) β'
    have hY0_meas : Measurable (fun z : NeuIdx L K → ℝ => ∑ β' : NeuIdx L K, a0 β' * z β') :=
      Finset.measurable_sum Finset.univ fun β' _ => measurable_const.mul (measurable_pi_apply β')
    let v0 : ℝ≥0 := (∑ β' : NeuIdx L K, (a0 β') ^ 2).toNNReal
    have hv0_le : (v0 : ℝ) ≤ (m ^ 2)⁻¹ := by
      rw [Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      have hss : ∑ β' : NeuIdx L K, (a0 β') ^ 2 = (S * Sᵀ) (j, (0, 0)) (j, (0, 0)) := by
        simp only [Matrix.mul_apply, Matrix.transpose_apply, a0, sq]
      rw [hss, hS, Matrix.sub_apply]
      have hneu : neuCovMat m L K (j, (0, 0)) (j, (0, 0)) = (m ^ 2)⁻¹ := by
        simp [neuCovMat, neuEig]
      have hper_nn : 0 ≤ perCovMat m L N K (j, (0, 0)) (j, (0, 0)) := by
        simp only [perCovMat, Matrix.of_apply]
        exact Finset.sum_nonneg fun k _ => by
          rw [mul_assoc]; exact mul_nonneg (inv_nonneg.mpr (gffEig_pos hLm k).le) (mul_self_nonneg _)
      linarith
    have hB_int : Integrable (fun z : NeuIdx L K → ℝ =>
        s * ((dwCellX L N K ω (j, (0, 0)) + (S *ᵥ z) (j, (0, 0))) ^ 2 - σ ^ 2 / 4)) ν := by
      have hlin : (fun z : NeuIdx L K → ℝ => s * ((dwCellX L N K ω (j, (0, 0)) + (S *ᵥ z) (j, (0, 0))) ^ 2 - σ ^ 2 / 4)) =
          (fun y : ℝ => s * ((dwCellX L N K ω (j, (0, 0)) + y) ^ 2 - σ ^ 2 / 4)) ∘ (fun z => ∑ β' : NeuIdx L K, a0 β' * z β') :=
        funext fun z => by rfl
      rw [hlin]
      have hmap : ν.map (fun z => ∑ β' : NeuIdx L K, a0 β' * z β') = gaussianReal 0 v0 := stdGaussianPi_linear_map_eq a0
      have hi := integrable_pow_gaussianReal_all v0
      set x0 := dwCellX L N K ω (j, (0, 0))
      have hi_g : Integrable (fun y : ℝ => s * ((x0 + y) ^ 2 - σ ^ 2 / 4)) (gaussianReal 0 v0) := by
        have h1 : Integrable (fun y : ℝ => (2 * x0) * y) (gaussianReal 0 v0) :=
          ((hi 1).const_mul (2 * x0)).congr (Eventually.of_forall fun _ => by simp)
        have hsum : Integrable (fun y : ℝ => (x0 ^ 2 - σ ^ 2 / 4) + (2 * x0) * y + y ^ 2) (gaussianReal 0 v0) :=
          ((integrable_const _).add h1).add (hi 2)
        exact (hsum.const_mul s).congr (Eventually.of_forall fun _ => by ring)
      rw [← hmap] at hi_g
      exact (integrable_map_measure hi_g.1 hY0_meas.aemeasurable).mp hi_g
    have hB_mean : ∫ z, s * ((dwCellX L N K ω (j, (0, 0)) + (S *ᵥ z) (j, (0, 0))) ^ 2 - σ ^ 2 / 4) ∂ν =
        s * ((dwCellX L N K ω (j, (0, 0))) ^ 2 - σ ^ 2 / 4) + s * (v0 : ℝ) := by
      have hcont_b : Continuous fun y : ℝ => s * ((dwCellX L N K ω (j, (0, 0)) + y) ^ 2 - σ ^ 2 / 4) := by fun_prop
      have hrew : ∀ z : NeuIdx L K → ℝ, (S *ᵥ z) (j, (0, 0)) = ∑ β' : NeuIdx L K, a0 β' * z β' := fun _ => rfl
      simp_rw [hrew]
      rw [← integral_map hY0_meas.aemeasurable hcont_b.aestronglyMeasurable, stdGaussianPi_linear_map_eq a0]
      have hi := integrable_pow_gaussianReal_all v0
      set x0 := dwCellX L N K ω (j, (0, 0))
      have hi_sq : Integrable (fun y : ℝ => (x0 + y) ^ 2) (gaussianReal 0 v0) := by
        have h1 : Integrable (fun y : ℝ => (2 * x0) * y) (gaussianReal 0 v0) :=
          ((hi 1).const_mul (2 * x0)).congr (Eventually.of_forall fun _ => by simp)
        have hsum : Integrable (fun y : ℝ => x0 ^ 2 + (2 * x0) * y + y ^ 2) (gaussianReal 0 v0) :=
          ((integrable_const _).add h1).add (hi 2)
        exact hsum.congr (Eventually.of_forall fun _ => by ring)
      rw [integral_const_mul, integral_sub hi_sq (integrable_const (σ ^ 2 / 4)), sq_add_gaussianReal_mean, integral_const]
      simp; ring
    have hH_int_l : Integrable (fun z => ∫ x in unitSquare, H z x) ν := hH_int.integral_prod_left
    refine ⟨hH_int_l.add hB_int, ?_⟩
    rw [integral_add hH_int_l hB_int, hA_eq, hB_mean]
    have hmul : s * (v0 : ℝ) ≤ s / m ^ 2 := by
      rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_left hv0_le hs
    linarith
  refine ⟨integrable_finsetSum Finset.univ fun j _ => (hcell_m j).1, ?_⟩
  rw [integral_finsetSum Finset.univ fun j _ => (hcell_m j).1]
  calc ∑ j : Fin L × Fin L, _
      ≤ ∑ j : Fin L × Fin L,
          ((∫ x in unitSquare, (lam * wickPoly 4 (dwCellVarP L m N K j x) (dwCellPhiP L N K ω j x) -
            b * wickPoly 2 (dwCellVarP L m N K j x) (dwCellPhiP L N K ω j x) + c)) +
          s * ((dwCellX L N K ω (j, (0, 0))) ^ 2 - σ ^ 2 / 4) + s / m ^ 2) :=
        Finset.sum_le_sum fun j _ => (hcell_m j).2
    _ = dwCellFK L m lam b c s σ N K ω + (L : ℝ) ^ 2 * (s / m ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]; unfold dwCellFK; push_cast; ring

end

end SymmetryPhysics.QFT2D.Phi42D
