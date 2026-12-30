/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.WeakCouplingNonGaussian.WeakCouplingSingleSquare
import SymmetryPhysics.QFT2D.Phi42D.WeakCouplingNonGaussian.WeakCouplingBulkRatioLam

/-!
# `L⁴` Smeared-Product Bound, Single-Square `sqZ0` Expansion, and `Γ = ∅` Taylor Bound

Proves:
1. `smearedProd_L4_le`: uniform `(M, Λ₀, m ≥ 8, C)` fourth-moment bound on `smearedProd M Λ₀ fs`
   supported on `{Δ₀}`.
2. `abs_sqZ0_sub_one_le` and `abs_sqZ0_sub_linear_le`: one-sided (`0 ≤ lam ≤ 1 / 2`) Taylor bounds
   for `sqZ0 hM hm Λ₀ lam Δ`.
3. `pinnedAct_empty_taylor`: uniform `(M, Λ₀)` one-sided (`0 ≤ lam ≤ 1 / 2`) expansion
   `|pinnedAct {Δ₀} F ∅ * bulkRatio {Δ₀} - (E₀[F] - lam * Cov_0(F, V_{Δ₀}))| ≤ lam ^ 2 * singleSqFullConst p Mf`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Uniform `L⁴` Bound for Single-Square `smearedProd` -/

/-- Explicit `(M, Λ₀, m)`-free `L⁴` bound constant for `smearedProd M Λ₀ fs` supported on `{Δ₀}`. -/
def smearedProdL4Const (p : ℕ) (Mf : ℝ) : ℝ :=
  (Mf * (2 * p : ℝ) * bulkWickLegBound) ^ p

theorem smearedProdL4Const_nonneg (p : ℕ) {Mf : ℝ} (hMf : 0 ≤ Mf) : 0 ≤ smearedProdL4Const p Mf := by
  unfold smearedProdL4Const
  exact pow_nonneg (mul_nonneg (mul_nonneg hMf (by positivity)) (le_trans zero_le_one one_le_bulkWickLegBound)) p

/-- Uniform `(M, Λ₀, m ≥ 8, C)` fourth-moment bound on `smearedProd M Λ₀ fs` supported on `{Δ₀}`. -/
theorem smearedProd_L4_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm8 : 8 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {Δ₀ : ℤ × ℤ} (hΔ₀ : Δ₀ ∈ Λ₀)
    {p : ℕ} (fs : Fin p → ↥(unionUnitSquares M Λ₀) → ℝ)
    (hfs_supp : ∀ r x, sqOf M x.1 ∉ ({Δ₀} : Finset (ℤ × ℤ)) → fs r x = 0)
    {Mf : ℝ} (hMf1 : 1 ≤ Mf) (hfs_bd : ∀ r x, |fs r x| ≤ Mf)
    (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ) (hC : C.PosSemidef)
    (hC_entry : ∀ x y : ↥(unionUnitSquares M Λ₀),
      |C x y| ≤ freeLatticeGreen (M : ℝ)⁻¹ m (x.1 - y.1)) :
    ∫ φ, (smearedProd M Λ₀ fs φ) ^ 4 ∂gaussianMeasureOfCov C hC ≤
      (smearedProdL4Const p Mf) ^ 4 := by
  have hm1 : 1 ≤ m := by linarith
  let Ω := unionUnitSquares M Λ₀
  let fs2 : Fin (2 * p) → ↥Ω → ℝ := fun r => fs ⟨r.1 % p, Nat.mod_lt r.1 (by
    by_contra h0; have hp0 : p = 0 := by omega
    subst hp0; exact Fin.elim0 r)⟩
  have hfs2_supp : ∀ r x, sqOf M x.1 ≠ Δ₀ → fs2 r x = 0 := fun r x hx =>
    hfs_supp _ x (by simpa [Finset.mem_singleton] using hx)
  have hfs2_bd : ∀ r x, |fs2 r x| ≤ Mf := fun r x => hfs_bd _ x
  have hld : ∀ v : Fin (2 * p), legDeg id v = 1 := fun v => by
    unfold legDeg; simp [Finset.filter_eq']
  have hXeq : ∀ φ, (smearedProd M Λ₀ fs φ) ^ 2 =
      ∑ x : Fin (2 * p) → ↥Ω,
        if ∀ v : Fin (2 * p), sqOf M (x v).1 = Δ₀ then
          (∏ v : Fin (2 * p), ((M : ℝ)⁻¹) ^ 2 * fs2 v (x v)) * (∏ _e : Fin 0, (0 : ℝ)) *
          (∏ v : Fin (2 * p), wickPoly (legDeg id v) (C (x v) (x v)) (φ (x v)))
        else 0 := fun φ => by
    have hprod2 : (smearedProd M Λ₀ fs φ) ^ 2 = ∏ v : Fin (2 * p), smearedField M Λ₀ (fs2 v) φ := by
      let he : Fin (p + p) ≃ Fin (2 * p) := finCongr (by omega)
      rw [sq, ← Fintype.prod_equiv he (fun v => smearedField M Λ₀ (fs2 (he v)) φ)
        (fun v => smearedField M Λ₀ (fs2 v) φ) (fun _ => rfl), Fin.prod_univ_add]
      unfold smearedProd
      congr 1
      · refine Finset.prod_congr rfl fun r _ => ?_
        congr 1; funext x; dsimp only [fs2, he, finCongr]
        congr 1; exact Fin.ext (Nat.mod_eq_of_lt r.isLt).symm
      · refine Finset.prod_congr rfl fun r _ => ?_
        congr 1; funext x; dsimp only [fs2, he, finCongr]
        congr 1; exact Fin.ext (by
          change r.1 = (p + r.1) % p
          rw [Nat.add_mod_left, Nat.mod_eq_of_lt r.isLt])
    rw [hprod2]
    have hsf : ∀ v : Fin (2 * p), smearedField M Λ₀ (fs2 v) φ =
        ∑ x : ↥Ω, if sqOf M x.1 = Δ₀ then ((M : ℝ)⁻¹) ^ 2 * fs2 v x * φ x else 0 := fun v => by
      unfold smearedField; rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : sqOf M x.1 = Δ₀
      · rw [if_pos hx]; ring
      · rw [if_neg hx, hfs2_supp v x hx, zero_mul, mul_zero]
    simp_rw [hsf, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hax : ∀ v : Fin (2 * p), sqOf M (x v).1 = Δ₀
    · rw [if_pos hax]
      have hterm : ∀ v : Fin (2 * p),
          (if sqOf M (x v).1 = Δ₀ then ((M : ℝ)⁻¹) ^ 2 * fs2 v (x v) * φ (x v) else 0) =
          (((M : ℝ)⁻¹) ^ 2 * fs2 v (x v)) * wickPoly (legDeg id v) (C (x v) (x v)) (φ (x v)) := fun v => by
        rw [if_pos (hax v), hld v]; simp [wickPoly]
      simp_rw [hterm, Finset.prod_mul_distrib, Fin.prod_univ_zero, mul_one]
    · rw [if_neg hax]
      push Not at hax; obtain ⟨v₀, hv₀⟩ := hax
      exact Finset.prod_eq_zero (Finset.mem_univ v₀) (if_neg hv₀)
  have hbd := wick_graph_sum_L2_le hM hm8 hmδ Λ₀ C hC hC_entry
    (nV := 2 * p) (nE := 0) (nLegs := 2 * p) (fun _ => Δ₀) (fun _ => hΔ₀)
    Fin.elim0 Fin.elim0 (fun e => Fin.elim0 e) (fun e => Fin.elim0 e)
    (fun _ => true) fs2 (fun _ hf => by cases hf) id
    (fun v => by rw [hld v]; simp)
  have heq4 : (fun φ => (smearedProd M Λ₀ fs φ) ^ 4) = fun φ => ((smearedProd M Λ₀ fs φ) ^ 2) ^ 2 :=
    funext fun _ => by ring
  rw [heq4]; simp_rw [hXeq]
  refine hbd.trans ?_
  have hsqrt_le : Real.sqrt (50 * freeGreenSqL4Const / Real.sqrt m) ≤ bulkWickLegBound := by
    calc Real.sqrt (50 * freeGreenSqL4Const / Real.sqrt m)
        ≤ Real.sqrt (50 * freeGreenSqL4Const) := Real.sqrt_le_sqrt
          (div_le_self (by positivity [freeGreenSqL4Const_pos.le]) (Real.one_le_sqrt.mpr hm1))
      _ ≤ bulkWickLegBound := le_max_right _ _
  have hflt : (Finset.univ.filter fun _v : Fin (2 * p) => true = true) = Finset.univ :=
    Finset.filter_true_of_mem fun _ _ => rfl
  have hloc_le : (∏ v : Fin (2 * p), sqLocL4 M Λ₀ Δ₀ (fs2 v)) ≤ Mf ^ (2 * p) := by
    calc (∏ v : Fin (2 * p), sqLocL4 M Λ₀ Δ₀ (fs2 v))
        ≤ ∏ _v : Fin (2 * p), Mf := Finset.prod_le_prod (fun _ _ => sqLocL4_nonneg ..) fun v _ =>
            sqLocL4_le_of_bound hM hΔ₀ (by linarith) (hfs2_bd v)
      _ = Mf ^ (2 * p) := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hleg_eq : (∏ _a : Fin (2 * p), ((Finset.univ.filter fun _a' : Fin (2 * p) => Δ₀ = Δ₀).card : ℝ)) =
      (2 * (p : ℝ)) ^ (2 * p) := by simp [Nat.cast_mul]
  rw [hflt, Fin.prod_univ_zero, mul_one, hleg_eq]
  have hbase : (∏ v : Fin (2 * p), sqLocL4 M Λ₀ Δ₀ (fs2 v)) *
      (2 * (p : ℝ)) ^ (2 * p) * (Real.sqrt (50 * freeGreenSqL4Const / Real.sqrt m)) ^ (2 * p) ≤
      (smearedProdL4Const p Mf) ^ 2 := by
    unfold smearedProdL4Const
    have hmul : (Mf * (2 * (p : ℝ)) * bulkWickLegBound) ^ (2 * p) =
        (Mf ^ (2 * p) * (2 * (p : ℝ)) ^ (2 * p)) * bulkWickLegBound ^ (2 * p) := by
      rw [mul_pow, mul_pow]
    rw [← pow_mul, mul_comm p 2, hmul]
    have hMf0 : 0 ≤ Mf := zero_le_one.trans hMf1
    have h2p0 : (0 : ℝ) ≤ 2 * (p : ℝ) := by positivity
    exact mul_le_mul (mul_le_mul_of_nonneg_right hloc_le (pow_nonneg h2p0 _))
      (pow_le_pow_left₀ (Real.sqrt_nonneg _) hsqrt_le _) (pow_nonneg (Real.sqrt_nonneg _) _)
      (mul_nonneg (pow_nonneg hMf0 _) (pow_nonneg h2p0 _))
  have h4eq : ((smearedProdL4Const p Mf) ^ 2) ^ 2 = (smearedProdL4Const p Mf) ^ 4 := by ring
  rw [← h4eq]
  have hprod_nn : 0 ≤ (∏ v : Fin (2 * p), sqLocL4 M Λ₀ Δ₀ (fs2 v)) :=
    Finset.prod_nonneg fun _ _ => sqLocL4_nonneg ..
  exact pow_le_pow_left₀ (mul_nonneg (mul_nonneg hprod_nn (pow_nonneg (by positivity) _))
    (pow_nonneg (Real.sqrt_nonneg _) _)) hbase 2

/-! ### 2. Single-Square `sqZ0` and `Γ = ∅` One-Sided Taylor Expansions -/

theorem subCov_entry_le_free {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m)
    (Λ₀ S : Finset (ℤ × ℤ)) (x y : ↥(unionUnitSquares M Λ₀)) :
    |subCov M m Λ₀ S x y| ≤ freeLatticeGreen (M : ℝ)⁻¹ m (x.1 - y.1) := by
  have hδ : (0 : ℝ) < (M : ℝ)⁻¹ := inv_pos.mpr (Nat.cast_pos.mpr hM)
  unfold subCov chainCov bkarCovMat; simp only [Matrix.of_apply]
  have hcc : 0 ≤ chainCoupling (fun _ : Fin 1 => S) (fun i : Fin 0 => Fin.elim0 i) (sqOf M x.1) (sqOf M y.1) ∧
      chainCoupling (fun _ : Fin 1 => S) (fun i : Fin 0 => Fin.elim0 i) (sqOf M x.1) (sqOf M y.1) ≤ 1 := by
    unfold chainCoupling
    refine ⟨Finset.sum_nonneg fun b _ => mul_nonneg (bernWeight_nonneg _ b) (by split_ifs <;> norm_num),
      (Finset.sum_le_sum fun b _ => mul_le_of_le_one_right (bernWeight_nonneg _ b) (by split_ifs <;> norm_num)).trans_eq
        (sum_bernWeight_eq_one _)⟩
  rw [abs_mul, abs_of_nonneg hcc.1, abs_of_nonneg (latticeDirichletGreen_nonneg hδ hm _ _ _)]
  exact (mul_le_of_le_one_left (latticeDirichletGreen_nonneg hδ hm _ _ _) hcc.2).trans
    (latticeDirichletGreen_le_free hδ hm _ _ _)

theorem integral_L2_le_of_L4 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {X : α → ℝ} (hX2 : Integrable (fun φ => (X φ) ^ 2) μ)
    (hX4 : Integrable (fun φ => (X φ) ^ 4) μ) {B : ℝ} (_hB : 0 ≤ B)
    (h4 : ∫ φ, (X φ) ^ 4 ∂μ ≤ B ^ 4) : ∫ φ, (X φ) ^ 2 ∂μ ≤ B ^ 2 := by
  have hcs := abs_integral_mul_le_of_sq_le (A := fun φ => (X φ) ^ 2) (X := fun _ => (1 : ℝ))
    (hX4.congr (Eventually.of_forall fun _ => by ring)) (integrable_const _)
    (hX2.congr (Eventually.of_forall fun _ => by ring)) (sq_nonneg B) zero_le_one
    (by rw [show (fun φ => ((X φ) ^ 2) ^ 2) = fun φ => (X φ) ^ 4 from funext fun _ => by ring]; linarith [show (B ^ 2) ^ 2 = B ^ 4 by ring])
    (by simp)
  simpa only [mul_one] using (le_abs_self _).trans hcs

theorem abs_integral_le_of_L4 {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] {X : α → ℝ} (hX1 : Integrable X μ)
    (hX2 : Integrable (fun φ => (X φ) ^ 2) μ) (hX4 : Integrable (fun φ => (X φ) ^ 4) μ)
    {B : ℝ} (hB : 0 ≤ B) (h4 : ∫ φ, (X φ) ^ 4 ∂μ ≤ B ^ 4) : |∫ φ, X φ ∂μ| ≤ B := by
  simpa only [mul_one] using abs_integral_mul_le_of_sq_le (A := X) (X := fun _ => (1 : ℝ))
    hX2 (integrable_const _) (hX1.congr (Eventually.of_forall fun _ => by ring)) hB zero_le_one
    (integral_L2_le_of_L4 hX2 hX4 hB h4) (by simp)

theorem isSmoothPoly_integrable {ι : Type*} [Fintype ι] [DecidableEq ι]
    {F : (ι → ℝ) → ℝ} (hF : IsSmoothPoly F) (C : Matrix ι ι ℝ) (hC : C.PosSemidef) :
    Integrable F (gaussianMeasureOfCov C hC) :=
  HasPolyBound.integrable (hF.contDiff 0).continuous hF.hasPolyBound C hC

theorem hasPolyBound_abs {ι : Type*} [Fintype ι] {F : (ι → ℝ) → ℝ}
    (hF : HasPolyBound F) : HasPolyBound (fun φ => |F φ|) := by
  obtain ⟨C, d, hC, hbd⟩ := hF
  exact ⟨C, d, hC, fun φ => by simpa only [abs_abs] using hbd φ⟩

theorem one_add_blockBulkW_L2_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm1 : 1 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {S : Finset (ℤ × ℤ)} (hS : S ⊆ Λ₀)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    (C : Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ) (hC : C.PosSemidef)
    (hC_le : (blockNeuCov hM m Λ₀ - C).PosSemidef)
    (hC_diag : ∀ x : ↥(unionUnitSquares M Λ₀),
      C x x = latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 x.1) :
    ∫ φ, (1 + blockBulkW M m Λ₀ lam S φ) ^ 2 ∂gaussianMeasureOfCov C hC ≤
      2 * (1 + ((max 1 (Real.sqrt sqNeuStabConst)) ^ S.card) ^ 2) := by
  have hintL := isSmoothPoly_integrable (((isSmoothPoly_const 1).add (isSmoothPoly_blockBulkW M m Λ₀ hlam0 S)).pow 2) C hC
  have hint2 := isSmoothPoly_integrable ((isSmoothPoly_blockBulkW M m Λ₀ hlam0 S).pow 2) C hC
  calc ∫ φ, (1 + blockBulkW M m Λ₀ lam S φ) ^ 2 ∂gaussianMeasureOfCov C hC
      ≤ ∫ φ, 2 * (1 + (blockBulkW M m Λ₀ lam S φ) ^ 2) ∂gaussianMeasureOfCov C hC :=
        integral_mono hintL ((integrable_const 1).add hint2 |>.const_mul 2) fun φ => by
          nlinarith [sq_nonneg (1 - blockBulkW M m Λ₀ lam S φ)]
    _ = 2 * (1 + ∫ φ, (blockBulkW M m Λ₀ lam S φ) ^ 2 ∂gaussianMeasureOfCov C hC) := by
        rw [integral_const_mul, integral_add (integrable_const 1) hint2, integral_const, probReal_univ, one_smul]
    _ ≤ 2 * (1 + ((max 1 (Real.sqrt sqNeuStabConst)) ^ S.card) ^ 2) := by
        linarith [blockBulkW_L2_le hM hm1 hmδ Λ₀ hlam0 hlam1 hS C hC hC_le hC_diag]

/-- Explicit `(M, Λ₀, m)`-free constants for single-square `sqZ0` errors. -/
def oneAddBulkL2Const (k : ℕ) : ℝ :=
  Real.sqrt (2 * (1 + ((max 1 (Real.sqrt sqNeuStabConst)) ^ k) ^ 2))

def oneAddBulkL4Const (k : ℕ) : ℝ :=
  (8 * (1 + sqNeuStabConst ^ k)) ^ ((1 : ℝ) / 4)

def sqZ0Err1Const : ℝ := sqActionL4Const * oneAddBulkL2Const 1
def sqZ0Err2Const : ℝ := sqActionL4Const ^ 2 * oneAddBulkL2Const 1

theorem oneAddBulkL4Const_nonneg (k : ℕ) : 0 ≤ oneAddBulkL4Const k :=
  Real.rpow_nonneg (by have hst := sqNeuStabConst_pos.le; positivity) _

theorem sqZ0Err1Const_nonneg : 0 ≤ sqZ0Err1Const :=
  mul_nonneg sqActionL4Const_pos.le (Real.sqrt_nonneg _)

theorem sqZ0Err2Const_nonneg : 0 ≤ sqZ0Err2Const :=
  mul_nonneg (sq_nonneg _) (Real.sqrt_nonneg _)

private theorem sqZ0_eq_integral_exp {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m)
    (Λ₀ : Finset (ℤ × ℤ)) (lam : ℝ) (Δ : ℤ × ℤ) :
    sqZ0 hM hm Λ₀ lam Δ =
      ∫ φ, Real.exp (-lam * sqActionHD M m Λ₀ Δ φ)
        ∂gaussianMeasureOfCov (subCov M m Λ₀ {Δ}) (subCov_psd_and_le_blockNeu hM hm Λ₀ {Δ}).1 := by
  unfold sqZ0 blockZ
  have hbi : (({{Δ}} : Finset (Finset (ℤ × ℤ))).biUnion id) = {Δ} := by simp
  have hcongr : ∀ {S₁ S₂ : Finset (ℤ × ℤ)} (h : S₁ = S₂),
      (∫ φ, (∏ B ∈ ({{Δ}} : Finset (Finset (ℤ × ℤ))), blockBulkW M m Λ₀ lam B φ)
        ∂gaussianMeasureOfCov (subCov M m Λ₀ S₁) (subCov_psd_and_le_blockNeu hM hm Λ₀ S₁).1) =
      ∫ φ, (∏ B ∈ ({{Δ}} : Finset (Finset (ℤ × ℤ))), blockBulkW M m Λ₀ lam B φ)
        ∂gaussianMeasureOfCov (subCov M m Λ₀ S₂) (subCov_psd_and_le_blockNeu hM hm Λ₀ S₂).1 := by
    intro S₁ S₂ h; subst h; rfl
  rw [hcongr hbi]
  exact integral_congr_ae (Eventually.of_forall fun φ => by simp [blockBulkW, bulkW])

/-- Uniform `(M, Λ₀)` `O(lam)` bound `|sqZ0 Δ - 1| ≤ lam * sqZ0Err1Const` for `0 ≤ lam ≤ 1`. -/
theorem abs_sqZ0_sub_one_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm8 : 8 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {Δ : ℤ × ℤ} (hΔ : Δ ∈ Λ₀) :
    |sqZ0 hM (by linarith : 0 < m) Λ₀ lam Δ - 1| ≤ lam * sqZ0Err1Const := by
  have hm : 0 < m := by linarith
  have hm1 : 1 ≤ m := by linarith
  let C := subCov M m Λ₀ {Δ}
  let hC := (subCov_psd_and_le_blockNeu hM hm Λ₀ {Δ}).1
  let hC_le := (subCov_psd_and_le_blockNeu hM hm Λ₀ {Δ}).2
  let μ := gaussianMeasureOfCov C hC
  let V := sqActionHD M m Λ₀ Δ
  let E := fun φ => Real.exp (-lam * V φ)
  have hspE : IsSmoothPoly E := isSmoothPoly_exp_neg_sqActionHD M m Λ₀ hlam0 Δ
  have hspV : IsSmoothPoly V := isSmoothPoly_sqActionHD M m Λ₀ Δ
  have hintE := HasPolyBound.integrable (hspE.contDiff 0).continuous hspE.hasPolyBound C hC
  have hintV2 := HasPolyBound.integrable ((hspV.pow 2).contDiff 0).continuous (hspV.pow 2).hasPolyBound C hC
  have hintV4 := HasPolyBound.integrable ((hspV.pow 4).contDiff 0).continuous (hspV.pow 4).hasPolyBound C hC
  have hsp1E : IsSmoothPoly (fun φ => 1 + E φ) := (isSmoothPoly_const 1).add hspE
  have hint1E2 := HasPolyBound.integrable ((hsp1E.pow 2).contDiff 0).continuous (hsp1E.pow 2).hasPolyBound C hC
  have hintProd : Integrable (fun φ => |V φ| * (1 + E φ)) μ :=
    ((HasPolyBound.integrable (((hspV.mul hsp1E).contDiff 0).continuous.abs)
      (hasPolyBound_abs (hspV.mul hsp1E).hasPolyBound) C hC)).congr
      (Eventually.of_forall fun φ => by
        dsimp only
        have hpos : 0 < 1 + E φ := by dsimp only [E]; linarith [Real.exp_pos (-lam * V φ)]
        rw [abs_mul, abs_of_pos hpos])
  change |sqZ0 hM hm Λ₀ lam Δ - 1| ≤ _
  rw [sqZ0_eq_integral_exp hM hm Λ₀ lam Δ]
  have hsub_int : (∫ φ, E φ ∂μ) - 1 = ∫ φ, (E φ - 1) ∂μ := by
    rw [integral_sub hintE (integrable_const 1), integral_const, probReal_univ, one_smul]
  change |(∫ φ, E φ ∂μ) - 1| ≤ _
  rw [hsub_int]
  have hpt : ∀ φ, |E φ - 1| ≤ lam * (|V φ| * (1 + E φ)) := fun φ => by
    have h := abs_exp_neg_sub_one_le (lam * V φ)
    rw [show -(lam * V φ) = -lam * V φ by ring, abs_mul, abs_of_nonneg hlam0] at h
    exact h.trans_eq (by ring)
  have habs_le : |∫ φ, (E φ - 1) ∂μ| ≤ lam * ∫ φ, |V φ| * (1 + E φ) ∂μ := by
    calc |∫ φ, (E φ - 1) ∂μ| ≤ ∫ φ, |E φ - 1| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ φ, lam * (|V φ| * (1 + E φ)) ∂μ := integral_mono (hintE.sub (integrable_const 1)).abs (hintProd.const_mul lam) hpt
      _ = lam * ∫ φ, |V φ| * (1 + E φ) ∂μ := integral_const_mul _ _
  have hV4 := sqActionHD_L4_le hM hm8 hmδ Λ₀ hΔ C hC (subCov_diag M m Λ₀ {Δ}) (subCov_entry_le_free hM hm Λ₀ {Δ})
  have hV2 : ∫ φ, (|V φ|) ^ 2 ∂μ ≤ sqActionL4Const ^ 2 := by
    have heq : (fun φ => |V φ| ^ 2) = fun φ => (V φ) ^ 2 := funext fun _ => sq_abs _
    rw [heq]; exact integral_L2_le_of_L4 hintV2 hintV4 sqActionL4Const_pos.le hV4
  have h1E2 : ∫ φ, (1 + E φ) ^ 2 ∂μ ≤ (oneAddBulkL2Const 1) ^ 2 := by
    have hblk : (fun φ => (1 + E φ) ^ 2) = fun φ => (1 + blockBulkW M m Λ₀ lam {Δ} φ) ^ 2 :=
      funext fun _ => by simp [E, V, blockBulkW, bulkW]
    rw [hblk, oneAddBulkL2Const, Real.sq_sqrt (by positivity)]
    simpa only [Finset.card_singleton] using one_add_blockBulkW_L2_le hM hm1 hmδ Λ₀
      (Finset.singleton_subset_iff.mpr hΔ) hlam0 hlam1 C hC hC_le (subCov_diag M m Λ₀ {Δ})
  have hcs := abs_integral_mul_le_of_sq_le (A := fun φ => |V φ|) (X := fun φ => 1 + E φ)
    (hintV2.congr (Eventually.of_forall fun _ => (sq_abs _).symm)) hint1E2 hintProd
    sqActionL4Const_pos.le (Real.sqrt_nonneg _) hV2 h1E2
  exact habs_le.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hcs) hlam0)

/-- Uniform `(M, Λ₀)` `O(lam²)` bound `|sqZ0 Δ - (1 - lam E₀[V_Δ])| ≤ lam² * sqZ0Err2Const`. -/
theorem abs_sqZ0_sub_linear_le {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm8 : 8 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {Δ : ℤ × ℤ} (hΔ : Δ ∈ Λ₀) :
    let hm : 0 < m := by linarith
    let μ₀ := gaussianMeasureOfCov (subCov M m Λ₀ Λ₀) (subCov_psd_and_le_blockNeu hM hm Λ₀ Λ₀).1
    |sqZ0 hM hm Λ₀ lam Δ - (1 - lam * ∫ φ, sqActionHD M m Λ₀ Δ φ ∂μ₀)| ≤ lam ^ 2 * sqZ0Err2Const := by
  intro hm μ₀
  have hm1 : 1 ≤ m := by linarith
  let C := subCov M m Λ₀ {Δ}
  let hC := (subCov_psd_and_le_blockNeu hM hm Λ₀ {Δ}).1
  let hC_le := (subCov_psd_and_le_blockNeu hM hm Λ₀ {Δ}).2
  let μ := gaussianMeasureOfCov C hC
  let V := sqActionHD M m Λ₀ Δ
  let E := fun φ => Real.exp (-lam * V φ)
  have hspE : IsSmoothPoly E := isSmoothPoly_exp_neg_sqActionHD M m Λ₀ hlam0 Δ
  have hspV : IsSmoothPoly V := isSmoothPoly_sqActionHD M m Λ₀ Δ
  have hintE := HasPolyBound.integrable (hspE.contDiff 0).continuous hspE.hasPolyBound C hC
  have hintV := HasPolyBound.integrable (hspV.contDiff 0).continuous hspV.hasPolyBound C hC
  have hintV4 := HasPolyBound.integrable ((hspV.pow 4).contDiff 0).continuous (hspV.pow 4).hasPolyBound C hC
  have hsp1E : IsSmoothPoly (fun φ => 1 + E φ) := (isSmoothPoly_const 1).add hspE
  have hint1E2 := HasPolyBound.integrable ((hsp1E.pow 2).contDiff 0).continuous (hsp1E.pow 2).hasPolyBound C hC
  have hintProd := HasPolyBound.integrable (((hspV.pow 2).mul hsp1E).contDiff 0).continuous
    ((hspV.pow 2).mul hsp1E).hasPolyBound C hC
  have hmargV : ∫ φ, V φ ∂μ = ∫ φ, V φ ∂μ₀ :=
    integral_subCov_eq_of_dependsOnlyOn hM hm Λ₀ {Δ} hspV
      (fun φ ψ h => by
        unfold V sqActionHD; congr 1; refine Finset.sum_congr rfl fun x _ => ?_
        by_cases hx : sqOf M x.1 = Δ
        · simp only [hx, ↓reduceIte]; rw [h x (Finset.mem_singleton.mpr hx)]
        · simp only [hx, ↓reduceIte])
  rw [sqZ0_eq_integral_exp hM hm Λ₀ lam Δ]
  change |(∫ φ, E φ ∂μ) - (1 - lam * ∫ φ, V φ ∂μ₀)| ≤ _
  rw [← hmargV]
  have hrew : (∫ φ, E φ ∂μ) - (1 - lam * ∫ φ, V φ ∂μ) = ∫ φ, (E φ - (1 - lam * V φ)) ∂μ := by
    have hsub1 : Integrable (fun φ => (1 : ℝ) - lam * V φ) μ :=
      (integrable_const 1).sub (hintV.const_mul lam)
    rw [integral_sub hintE hsub1, integral_sub (integrable_const 1) (hintV.const_mul lam),
      integral_const, probReal_univ, one_smul, integral_const_mul]
  rw [hrew]
  have hpt : ∀ φ, |E φ - (1 - lam * V φ)| ≤ lam ^ 2 * ((V φ) ^ 2 * (1 + E φ)) := fun φ => by
    have h := abs_exp_neg_sub_one_add_le (lam * V φ)
    rw [show -(lam * V φ) = -lam * V φ by ring] at h
    exact h.trans_eq (by ring)
  have habs_le : |∫ φ, (E φ - (1 - lam * V φ)) ∂μ| ≤ lam ^ 2 * ∫ φ, (V φ) ^ 2 * (1 + E φ) ∂μ := by
    calc |∫ φ, (E φ - (1 - lam * V φ)) ∂μ| ≤ ∫ φ, |E φ - (1 - lam * V φ)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ φ, lam ^ 2 * ((V φ) ^ 2 * (1 + E φ)) ∂μ :=
          integral_mono (hintE.sub ((integrable_const 1).sub (hintV.const_mul lam))).abs
            (hintProd.const_mul (lam ^ 2)) hpt
      _ = lam ^ 2 * ∫ φ, (V φ) ^ 2 * (1 + E φ) ∂μ := integral_const_mul _ _
  have hV4 := sqActionHD_L4_le hM hm8 hmδ Λ₀ hΔ C hC (subCov_diag M m Λ₀ {Δ}) (subCov_entry_le_free hM hm Λ₀ {Δ})
  have hV4' : ∫ φ, ((V φ) ^ 2) ^ 2 ∂μ ≤ (sqActionL4Const ^ 2) ^ 2 := by
    have heq : (fun φ => ((V φ) ^ 2) ^ 2) = fun φ => (V φ) ^ 4 := funext fun _ => by ring
    rw [heq]; linarith [show (sqActionL4Const ^ 2) ^ 2 = sqActionL4Const ^ 4 by ring]
  have h1E2 : ∫ φ, (1 + E φ) ^ 2 ∂μ ≤ (oneAddBulkL2Const 1) ^ 2 := by
    have hblk : (fun φ => (1 + E φ) ^ 2) = fun φ => (1 + blockBulkW M m Λ₀ lam {Δ} φ) ^ 2 :=
      funext fun _ => by simp [E, V, blockBulkW, bulkW]
    rw [hblk, oneAddBulkL2Const, Real.sq_sqrt (by positivity)]
    simpa only [Finset.card_singleton] using one_add_blockBulkW_L2_le hM hm1 hmδ Λ₀
      (Finset.singleton_subset_iff.mpr hΔ) hlam0 hlam1 C hC hC_le (subCov_diag M m Λ₀ {Δ})
  have hcs := abs_integral_mul_le_of_sq_le (A := fun φ => (V φ) ^ 2) (X := fun φ => 1 + E φ)
    (hintV4.congr (Eventually.of_forall fun _ => by ring)) hint1E2 hintProd
    (sq_nonneg _) (Real.sqrt_nonneg _) hV4' h1E2
  exact habs_le.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans hcs) (sq_nonneg lam))

/-- Explicit `(M, Λ₀, m)`-free constant for the `Γ = ∅` Taylor remainder. -/
def singleSqFullConst (p : ℕ) (Mf : ℝ) : ℝ :=
  let M_F := smearedProdL4Const p Mf
  let M_V := sqActionL4Const
  let cInv := Real.exp (3 * wickShiftL2Const)
  let cN := M_F * oneAddBulkL4Const 1 * M_V ^ 2
  let c0 := cInv * (cN + sqZ0Err2Const * (M_F + 2 * M_F * M_V) + M_V * (2 * M_F * M_V))
  c0 + (M_F + 2 * M_F * M_V + c0) * ((1 / 2 : ℝ) * Real.exp (1 / 2))

theorem singleSqFullConst_nonneg (p : ℕ) {Mf : ℝ} (hMf : 0 ≤ Mf) : 0 ≤ singleSqFullConst p Mf := by
  unfold singleSqFullConst
  have h1 := smearedProdL4Const_nonneg p hMf
  have h2 := sqActionL4Const_pos.le
  have h3 : 0 ≤ oneAddBulkL4Const 1 := Real.rpow_nonneg (by positivity [sqNeuStabConst_pos.le]) _
  have h4 := sqZ0Err2Const_nonneg
  positivity

/-- **Single-Square (`Γ = ∅`) One-Sided Taylor Expansion (`pinnedAct_empty_taylor`):**
for `m ≥ mCluster0`, `m * M⁻¹ ≤ 1`, `0 ≤ lam ≤ 1 / 2`, and `F = smearedProd fs` supported on `{Δ₀}`,
`|pinnedAct {Δ₀} F ∅ * bulkRatio {Δ₀} - (E₀[F] - lam * Cov_0(F, V_{Δ₀}))| ≤ lam ^ 2 * singleSqFullConst p Mf`. -/
theorem pinnedAct_empty_taylor {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : mCluster0 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam_half : lam ≤ 1 / 2)
    {Δ₀ : ℤ × ℤ} (hΔ₀ : Δ₀ ∈ Λ₀)
    {p : ℕ} (fs : Fin p → ↥(unionUnitSquares M Λ₀) → ℝ)
    (hfs_supp : ∀ r x, sqOf M x.1 ∉ ({Δ₀} : Finset (ℤ × ℤ)) → fs r x = 0)
    {Mf : ℝ} (hMf1 : 1 ≤ Mf) (hfs_bd : ∀ r x, |fs r x| ≤ Mf) :
    let hm_pos : 0 < m := lt_of_lt_of_le mCluster0_pos hm
    let μ₀ := gaussianMeasureOfCov (subCov M m Λ₀ Λ₀) (subCov_psd_and_le_blockNeu hM hm_pos Λ₀ Λ₀).1
    let F := smearedProd M Λ₀ fs
    let V := sqActionHD M m Λ₀ Δ₀
    let cov0 := (∫ φ, F φ * V φ ∂μ₀) - (∫ φ, F φ ∂μ₀) * (∫ φ, V φ ∂μ₀)
    |pinnedAct hM hm_pos Λ₀ lam {Δ₀} F ∅ * bulkRatio hM hm_pos Λ₀ lam ({Δ₀} ∪ ∅) -
      ((∫ φ, F φ ∂μ₀) - lam * cov0)| ≤ lam ^ 2 * singleSqFullConst p Mf := by
  intro hm_pos μ₀ F V cov0
  have hm32 : 32 ≤ m := mCluster0_ge_32.trans hm
  have hm8 : 8 ≤ m := by linarith
  have hm1 : 1 ≤ m := by linarith
  have hlam1 : lam ≤ 1 := by linarith
  let C := subCov M m Λ₀ {Δ₀}
  let hC := (subCov_psd_and_le_blockNeu hM hm_pos Λ₀ {Δ₀}).1
  let hC_le := (subCov_psd_and_le_blockNeu hM hm_pos Λ₀ {Δ₀}).2
  let μ := gaussianMeasureOfCov C hC
  let E := fun φ => Real.exp (-lam * V φ)
  have hspF : IsSmoothPoly F := isSmoothPoly_smearedProd M Λ₀ fs
  have hspV : IsSmoothPoly V := isSmoothPoly_sqActionHD M m Λ₀ Δ₀
  have hspE : IsSmoothPoly E := isSmoothPoly_exp_neg_sqActionHD M m Λ₀ hlam0 Δ₀
  have hsp1E : IsSmoothPoly (fun φ => 1 + E φ) := (isSmoothPoly_const 1).add hspE
  have hdepF : DependsOnlyOn M Λ₀ {Δ₀} F := dependsOnlyOn_smearedProd hfs_supp
  have hdepV : DependsOnlyOn M Λ₀ {Δ₀} V := fun φ ψ h => by
    unfold V sqActionHD; congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : sqOf M x.1 = Δ₀
    · simp only [hx, ↓reduceIte]; rw [h x (Finset.mem_singleton.mpr hx)]
    · simp only [hx, ↓reduceIte]
  have hmargF : ∫ φ, F φ ∂μ = ∫ φ, F φ ∂μ₀ := integral_subCov_eq_of_dependsOnlyOn hM hm_pos Λ₀ {Δ₀} hspF hdepF
  have hmargV : ∫ φ, V φ ∂μ = ∫ φ, V φ ∂μ₀ := integral_subCov_eq_of_dependsOnlyOn hM hm_pos Λ₀ {Δ₀} hspV hdepV
  have hmargFV : ∫ φ, F φ * V φ ∂μ = ∫ φ, F φ * V φ ∂μ₀ :=
    integral_subCov_eq_of_dependsOnlyOn hM hm_pos Λ₀ {Δ₀} (hspF.mul hspV)
      (fun φ ψ h => by rw [hdepF φ ψ h, hdepV φ ψ h])
  -- Bound numerator error `E_N = N - (E₀[F] - lam * E₀[F V])`
  set N : ℝ := ∫ φ, F φ * E φ ∂μ
  set D : ℝ := sqZ0 hM hm_pos Λ₀ lam Δ₀
  set M_F : ℝ := smearedProdL4Const p Mf
  set M_V : ℝ := sqActionL4Const
  have hMF_nn : 0 ≤ M_F := smearedProdL4Const_nonneg p (by linarith)
  have hMV_nn : 0 ≤ M_V := sqActionL4Const_pos.le
  have hF4 := smearedProd_L4_le hM hm8 hmδ Λ₀ hΔ₀ fs hfs_supp hMf1 hfs_bd C hC (subCov_entry_le_free hM hm_pos Λ₀ {Δ₀})
  have hV4 := sqActionHD_L4_le hM hm8 hmδ Λ₀ hΔ₀ C hC (subCov_diag M m Λ₀ {Δ₀}) (subCov_entry_le_free hM hm_pos Λ₀ {Δ₀})
  have h1E4 : ∫ φ, (1 + E φ) ^ 4 ∂μ ≤ (oneAddBulkL4Const 1) ^ 4 := by
    have hblk : (fun φ => (1 + E φ) ^ 4) = fun φ => (1 + blockBulkW M m Λ₀ lam {Δ₀} φ) ^ 4 :=
      funext fun _ => by simp [E, V, blockBulkW, bulkW]
    rw [hblk]; unfold oneAddBulkL4Const
    have hst := sqNeuStabConst_pos.le
    have hnn : 0 ≤ 8 * (1 + sqNeuStabConst ^ 1) := by positivity
    rw [← Real.rpow_natCast, ← Real.rpow_mul hnn]
    norm_num
    simpa only [Finset.card_singleton, pow_one] using one_add_blockBulkW_L4_le hM hm1 hmδ Λ₀
      (Finset.singleton_subset_iff.mpr hΔ₀) hlam0 hlam_half C hC hC_le (subCov_diag M m Λ₀ {Δ₀})
  have hintF := isSmoothPoly_integrable hspF C hC
  have hintF2 := isSmoothPoly_integrable (hspF.pow 2) C hC
  have hintF4 := isSmoothPoly_integrable (hspF.pow 4) C hC
  have hintV := isSmoothPoly_integrable hspV C hC
  have hintV2 := isSmoothPoly_integrable (hspV.pow 2) C hC
  have hintV4 := isSmoothPoly_integrable (hspV.pow 4) C hC
  have hintFV := isSmoothPoly_integrable (hspF.mul hspV) C hC
  have hintFE := isSmoothPoly_integrable (hspF.mul hspE) C hC
  have hint1E4 := isSmoothPoly_integrable (hsp1E.pow 4) C hC
  have hintAbsProd : Integrable (fun φ => |F φ| * (1 + E φ) * (V φ) ^ 2) μ :=
    (HasPolyBound.integrable ((((hspF.mul hsp1E).mul (hspV.pow 2)).contDiff 0).continuous.abs)
      (hasPolyBound_abs ((hspF.mul hsp1E).mul (hspV.pow 2)).hasPolyBound) C hC).congr
      (Eventually.of_forall fun φ => by
        dsimp only
        have hpos : 0 < 1 + E φ := by dsimp only [E]; linarith [Real.exp_pos (-lam * V φ)]
        rw [abs_mul, abs_mul, abs_of_pos hpos, abs_of_nonneg (sq_nonneg (V φ))])
  have hEN_le : |N - ((∫ φ, F φ ∂μ₀) - lam * ∫ φ, F φ * V φ ∂μ₀)| ≤
      lam ^ 2 * (M_F * oneAddBulkL4Const 1 * M_V ^ 2) := by
    rw [← hmargF, ← hmargFV]
    have hsubF : Integrable (fun φ => F φ - lam * (F φ * V φ)) μ := hintF.sub (hintFV.const_mul lam)
    have hrew : N - ((∫ φ, F φ ∂μ) - lam * ∫ φ, F φ * V φ ∂μ) =
        ∫ φ, F φ * (E φ - (1 - lam * V φ)) ∂μ := by
      change (∫ φ, F φ * E φ ∂μ) - ((∫ φ, F φ ∂μ) - lam * ∫ φ, F φ * V φ ∂μ) = _
      rw [← integral_const_mul, ← integral_sub hintF (hintFV.const_mul lam),
        ← integral_sub hintFE hsubF]
      exact integral_congr_ae (Eventually.of_forall fun φ => by ring)
    rw [hrew]
    have hpt : ∀ φ, |F φ * (E φ - (1 - lam * V φ))| ≤ lam ^ 2 * (|F φ| * (1 + E φ) * (V φ) ^ 2) := fun φ => by
      rw [abs_mul]
      have h := abs_exp_neg_sub_one_add_le (lam * V φ)
      rw [show -(lam * V φ) = -lam * V φ by ring] at h
      calc |F φ| * |E φ - (1 - lam * V φ)| ≤ |F φ| * ((lam * V φ) ^ 2 * (1 + E φ)) :=
            mul_le_mul_of_nonneg_left h (abs_nonneg _)
        _ = lam ^ 2 * (|F φ| * (1 + E φ) * (V φ) ^ 2) := by ring
    have habs : |∫ φ, F φ * (E φ - (1 - lam * V φ)) ∂μ| ≤
        lam ^ 2 * ∫ φ, |F φ| * (1 + E φ) * (V φ) ^ 2 ∂μ := by
      calc _ ≤ ∫ φ, |F φ * (E φ - (1 - lam * V φ))| ∂μ := abs_integral_le_integral_abs
        _ ≤ ∫ φ, lam ^ 2 * (|F φ| * (1 + E φ) * (V φ) ^ 2) ∂μ :=
            integral_mono ((hintFE.sub hsubF).congr
              (Eventually.of_forall fun _ => by dsimp only [Pi.sub_apply]; ring)).abs (hintAbsProd.const_mul _) hpt
        _ = lam ^ 2 * ∫ φ, |F φ| * (1 + E φ) * (V φ) ^ 2 ∂μ := integral_const_mul _ _
    have hF4_abs : ∫ φ, |F φ| ^ 4 ∂μ ≤ M_F ^ 4 := by
      have heq : (fun φ => |F φ| ^ 4) = fun φ => (F φ) ^ 4 := funext fun φ => by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul]
      rw [heq]; exact hF4
    have hV4_sq : ∫ φ, ((V φ) ^ 2) ^ 2 ∂μ ≤ (M_V ^ 2) ^ 2 := by
      have heq : (fun φ => ((V φ) ^ 2) ^ 2) = fun φ => (V φ) ^ 4 := funext fun _ => by ring
      rw [heq]; linarith [show (M_V ^ 2) ^ 2 = M_V ^ 4 by ring]
    have htrip := abs_integral_triple_le (A := fun φ => |F φ|) (B := fun φ => 1 + E φ)
      (C := fun φ => (V φ) ^ 2)
      (hintF4.congr (Eventually.of_forall fun φ => by dsimp only; rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, pow_mul, sq_abs]))
      hint1E4
      (hintV4.congr (Eventually.of_forall fun _ => by dsimp only; ring))
      ((isSmoothPoly_integrable ((hspF.mul hsp1E).pow 2) C hC).congr (Eventually.of_forall fun φ => by
          dsimp only; rw [mul_pow, mul_pow, sq_abs]))
      hintAbsProd hMF_nn (oneAddBulkL4Const_nonneg 1) (sq_nonneg _) hF4_abs h1E4 hV4_sq
    exact habs.trans (mul_le_mul_of_nonneg_left ((le_abs_self _).trans htrip) (sq_nonneg lam))
  -- Bound `|E₀[F]|`, `|E₀[V]|`, `|cov0|`
  have hEF_le : |∫ φ, F φ ∂μ₀| ≤ M_F := by
    rw [← hmargF]; exact abs_integral_le_of_L4 hintF hintF2 hintF4 hMF_nn hF4
  have hEV_le : |∫ φ, V φ ∂μ₀| ≤ M_V := by
    rw [← hmargV]; exact abs_integral_le_of_L4 hintV hintV2 hintV4 hMV_nn hV4
  have hEFV_le : |∫ φ, F φ * V φ ∂μ₀| ≤ M_F * M_V := by
    rw [← hmargFV]
    exact abs_integral_mul_le_of_sq_le hintF2 hintV2 hintFV hMF_nn hMV_nn
      (integral_L2_le_of_L4 hintF2 hintF4 hMF_nn hF4)
      (integral_L2_le_of_L4 hintV2 hintV4 hMV_nn hV4)
  have hcov0_le : |cov0| ≤ 2 * M_F * M_V := by
    dsimp only [cov0]
    calc |(∫ φ, F φ * V φ ∂μ₀) - (∫ φ, F φ ∂μ₀) * (∫ φ, V φ ∂μ₀)|
        ≤ |∫ φ, F φ * V φ ∂μ₀| + |(∫ φ, F φ ∂μ₀) * (∫ φ, V φ ∂μ₀)| := abs_sub _ _
      _ = |∫ φ, F φ * V φ ∂μ₀| + |∫ φ, F φ ∂μ₀| * |∫ φ, V φ ∂μ₀| := by rw [abs_mul]
      _ ≤ M_F * M_V + M_F * M_V := add_le_add hEFV_le (mul_le_mul hEF_le hEV_le (abs_nonneg _) hMF_nn)
      _ = 2 * M_F * M_V := by ring
  -- Denominator lower bound & linear Taylor bound
  have hD_lb : Real.exp (-3 * wickShiftL2Const) ≤ D := by
    have h1 := sqZ0_prod_ge_exp hM hm1 hmδ Λ₀ hlam0 hlam1 (Finset.singleton_subset_iff.mpr hΔ₀)
    simpa only [Finset.prod_singleton, Finset.card_singleton, pow_one] using h1
  have hD_pos : 0 < D := lt_of_lt_of_le (Real.exp_pos _) hD_lb
  have hED_le := abs_sqZ0_sub_linear_le hM hm8 hmδ Λ₀ hlam0 hlam1 hΔ₀
  -- Identify `pinnedAct {Δ₀} F ∅ = N / D`
  have hpin_eq : pinnedAct hM hm_pos Λ₀ lam {Δ₀} F ∅ = N / D := by
    unfold pinnedAct
    rw [show toSingletons ∅ = ∅ from Finset.image_empty _, bbfAct_empty, Finset.union_empty, Finset.prod_singleton]
    congr 1; refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    simp [obsWeight1, blockBulkW, bulkW, E, V]
  -- Bound `|pinnedAct ∅ - (E₀[F] - lam * cov0)| ≤ lam^2 * c0`
  set A0 : ℝ := (∫ φ, F φ ∂μ₀) - lam * cov0
  set cInv : ℝ := Real.exp (3 * wickShiftL2Const)
  set cN : ℝ := M_F * oneAddBulkL4Const 1 * M_V ^ 2
  set c0 : ℝ := cInv * (cN + sqZ0Err2Const * (M_F + 2 * M_F * M_V) + M_V * (2 * M_F * M_V))
  have hA0_le : |A0| ≤ M_F + 2 * M_F * M_V := by
    dsimp only [A0]
    calc |(∫ φ, F φ ∂μ₀) - lam * cov0| ≤ |∫ φ, F φ ∂μ₀| + |lam * cov0| := abs_sub _ _
      _ = |∫ φ, F φ ∂μ₀| + lam * |cov0| := by rw [abs_mul, abs_of_nonneg hlam0]
      _ ≤ M_F + 1 * (2 * M_F * M_V) := add_le_add hEF_le (mul_le_mul hlam1 hcov0_le (abs_nonneg _) zero_le_one)
      _ = M_F + 2 * M_F * M_V := by ring
  have hpin_err : |pinnedAct hM hm_pos Λ₀ lam {Δ₀} F ∅ - A0| ≤ lam ^ 2 * c0 := by
    rw [hpin_eq]
    have hnum_id : N / D - A0 =
        ((N - ((∫ φ, F φ ∂μ₀) - lam * ∫ φ, F φ * V φ ∂μ₀)) -
          (D - (1 - lam * ∫ φ, V φ ∂μ₀)) * A0 -
          lam ^ 2 * (∫ φ, V φ ∂μ₀) * cov0) / D := by
      field_simp [hD_pos.ne']; dsimp only [A0, cov0]; ring
    rw [hnum_id, abs_div, abs_of_pos hD_pos]
    have hnum_bd : |(N - ((∫ φ, F φ ∂μ₀) - lam * ∫ φ, F φ * V φ ∂μ₀)) -
          (D - (1 - lam * ∫ φ, V φ ∂μ₀)) * A0 - lam ^ 2 * (∫ φ, V φ ∂μ₀) * cov0| ≤
        lam ^ 2 * (cN + sqZ0Err2Const * (M_F + 2 * M_F * M_V) + M_V * (2 * M_F * M_V)) := by
      have h1 := abs_sub ((N - ((∫ φ, F φ ∂μ₀) - lam * ∫ φ, F φ * V φ ∂μ₀)) -
          (D - (1 - lam * ∫ φ, V φ ∂μ₀)) * A0) (lam ^ 2 * (∫ φ, V φ ∂μ₀) * cov0)
      have h2 := abs_sub (N - ((∫ φ, F φ ∂μ₀) - lam * ∫ φ, F φ * V φ ∂μ₀))
          ((D - (1 - lam * ∫ φ, V φ ∂μ₀)) * A0)
      have h3 : |(D - (1 - lam * ∫ φ, V φ ∂μ₀)) * A0| ≤ lam ^ 2 * sqZ0Err2Const * (M_F + 2 * M_F * M_V) := by
        rw [abs_mul]; exact mul_le_mul hED_le hA0_le (abs_nonneg _) (mul_nonneg (sq_nonneg lam) sqZ0Err2Const_nonneg)
      have h4 : |lam ^ 2 * (∫ φ, V φ ∂μ₀) * cov0| ≤ lam ^ 2 * M_V * (2 * M_F * M_V) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg lam)]
        exact mul_le_mul (mul_le_mul_of_nonneg_left hEV_le (sq_nonneg lam)) hcov0_le (abs_nonneg _) (by positivity)
      linarith
    have h1E_nn := oneAddBulkL4Const_nonneg 1
    have hsz_nn := sqZ0Err2Const_nonneg
    have hdiv := div_le_div₀ (by positivity) hnum_bd (Real.exp_pos _) hD_lb
    refine hdiv.trans_eq ?_
    rw [div_eq_mul_inv, ← Real.exp_neg, show -(-3 * wickShiftL2Const) = 3 * wickShiftL2Const by ring]
    dsimp only [c0, cInv]; ring
  -- Combine with `|bulkRatio {Δ₀} - 1| ≤ (1 / 2) * exp (1 / 2) * lam^2`
  have hR_err := abs_bulkRatio_sub_one_le_lam_sq hM hm hmδ Λ₀ hlam0 hlam1
    (Finset.singleton_subset_iff.mpr hΔ₀)
  simp only [Finset.card_singleton, Nat.cast_one] at hR_err
  have hc0_nn : 0 ≤ c0 := by
    dsimp only [c0, cN, cInv]
    have h1 := oneAddBulkL4Const_nonneg 1
    have h2 := sqZ0Err2Const_nonneg
    positivity
  have hpin_abs : |pinnedAct hM hm_pos Λ₀ lam {Δ₀} F ∅| ≤ M_F + 2 * M_F * M_V + c0 := by
    have h1 : |pinnedAct hM hm_pos Λ₀ lam {Δ₀} F ∅| ≤ |A0| + |pinnedAct hM hm_pos Λ₀ lam {Δ₀} F ∅ - A0| := by
      have h := abs_add_le A0 (pinnedAct hM hm_pos Λ₀ lam {Δ₀} F ∅ - A0)
      rwa [show A0 + (pinnedAct hM hm_pos Λ₀ lam {Δ₀} F ∅ - A0) = pinnedAct hM hm_pos Λ₀ lam {Δ₀} F ∅ by ring] at h
    have hlam2 : lam ^ 2 ≤ 1 := by nlinarith
    nlinarith
  rw [Finset.union_empty]
  have hdecomp : pinnedAct hM hm_pos Λ₀ lam {Δ₀} F ∅ * bulkRatio hM hm_pos Λ₀ lam {Δ₀} - A0 =
      (pinnedAct hM hm_pos Λ₀ lam {Δ₀} F ∅ - A0) +
      pinnedAct hM hm_pos Λ₀ lam {Δ₀} F ∅ * (bulkRatio hM hm_pos Λ₀ lam {Δ₀} - 1) := by ring
  rw [hdecomp]
  calc |(pinnedAct hM hm_pos Λ₀ lam {Δ₀} F ∅ - A0) +
        pinnedAct hM hm_pos Λ₀ lam {Δ₀} F ∅ * (bulkRatio hM hm_pos Λ₀ lam {Δ₀} - 1)|
      ≤ |pinnedAct hM hm_pos Λ₀ lam {Δ₀} F ∅ - A0| +
        |pinnedAct hM hm_pos Λ₀ lam {Δ₀} F ∅| * |bulkRatio hM hm_pos Λ₀ lam {Δ₀} - 1| := by
        rw [← abs_mul]; exact abs_add_le _ _
    _ ≤ lam ^ 2 * c0 + (M_F + 2 * M_F * M_V + c0) * (1 / 2 * Real.exp (1 / 2) * lam ^ 2) :=
        add_le_add hpin_err (mul_le_mul hpin_abs hR_err (abs_nonneg _) (by positivity))
    _ = lam ^ 2 * singleSqFullConst p Mf := by
        unfold singleSqFullConst; dsimp only [c0, cN, cInv, M_F, M_V]; ring

end

end SymmetryPhysics.QFT2D.Phi42D
