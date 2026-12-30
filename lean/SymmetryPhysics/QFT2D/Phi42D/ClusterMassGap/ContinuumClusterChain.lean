/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterSmooth

/-!
# BBF Bernoulli Interval-Partition Covariances

Constructs the interval-chain covariance family `chainCov M m Λ₀ blocks t` for any pairwise
disjoint sequence of square-blocks `blocks : Fin (k + 1) → Finset (ℤ × ℤ)` and parameters
`t : Fin k → ℝ`, via an exact Bernoulli convex combination of interval partitions:

- `chainCov_psd_and_le_blockNeu`: `0 ≤ chainCov ≤ blockNeuCov` via `bkarCov_convex_psd_and_le_blockNeu`;
- `chainCov_diag`, `subCov`, `subCov_full`: exact diagonal `G_{δ, Ω₀}(x, x)` and full-volume match;
- `continuous_chainCov_expect`: joint continuity of `t ↦ ∫ G ∂μ_{chainCov blocks t}` for every
  continuous `G` with polynomial growth (`HasPolyBound`).
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-- Non-dependent `Fin.snoc` helper for block sequences `Fin n → Finset (ℤ × ℤ)`. -/
abbrev snocBlock {n : ℕ} (blocks : Fin n → Finset (ℤ × ℤ)) (B : Finset (ℤ × ℤ)) :
    Fin (n + 1) → Finset (ℤ × ℤ) :=
  Fin.snoc (α := fun _ => Finset (ℤ × ℤ)) blocks B

/-- Non-dependent `Fin.snoc` helper for real parameter vectors `Fin n → ℝ`. -/
abbrev snocReal {n : ℕ} (t : Fin n → ℝ) (u : ℝ) : Fin (n + 1) → ℝ :=
  Fin.snoc (α := fun _ => ℝ) t u

/-- Bernoulli probability weight `∏_j (if b j then clamp01 (t j) else 1 - clamp01 (t j))`. -/
def bernWeight {k : ℕ} (t : Fin k → ℝ) (b : Fin k → Bool) : ℝ :=
  ∏ j : Fin k, if b j then clamp01 (t j) else 1 - clamp01 (t j)

theorem bernWeight_nonneg {k : ℕ} (t : Fin k → ℝ) (b : Fin k → Bool) : 0 ≤ bernWeight t b :=
  Finset.prod_nonneg fun j _ => by
    split_ifs
    · exact clamp01_nonneg (t j)
    · exact sub_nonneg.mpr (clamp01_le_one (t j))

theorem bernWeight_le_one {k : ℕ} (t : Fin k → ℝ) (b : Fin k → Bool) : bernWeight t b ≤ 1 :=
  Finset.prod_le_one (fun j _ => by split_ifs; exact clamp01_nonneg _; exact sub_nonneg.mpr (clamp01_le_one _))
    (fun j _ => by split_ifs; exact clamp01_le_one _; linarith [clamp01_nonneg (t j)])

theorem continuous_bernWeight {k : ℕ} (b : Fin k → Bool) :
    Continuous (fun t : Fin k → ℝ => bernWeight t b) := by
  unfold bernWeight
  refine continuous_finsetProd Finset.univ fun j _ => ?_
  have hc : Continuous (fun t : Fin k → ℝ => clamp01 (t j)) :=
    continuous_const.max (continuous_const.min (continuous_apply j))
  split_ifs
  · exact hc
  · exact continuous_const.sub hc

/-- Summing `bernWeight t b` over all `b` forced to `true` on `J : Finset (Fin k)` equals
`∏ j ∈ J, clamp01 (t j)`. -/
theorem sum_bernWeight_filter {k : ℕ} (t : Fin k → ℝ) (J : Finset (Fin k)) :
    ∑ b : Fin k → Bool, bernWeight t b * (if ∀ j ∈ J, b j = true then 1 else 0) =
      ∏ j ∈ J, clamp01 (t j) := by
  let f : Fin k → Bool → ℝ := fun j c =>
    (if c then clamp01 (t j) else 1 - clamp01 (t j)) * (if j ∈ J → c = true then 1 else 0)
  have hfac : ∀ b : Fin k → Bool,
      bernWeight t b * (if ∀ j ∈ J, b j = true then 1 else 0) = ∏ j : Fin k, f j (b j) := fun b => by
    dsimp only [bernWeight, f]
    rw [Finset.prod_mul_distrib]; congr 1
    by_cases h : ∀ j ∈ J, b j = true
    · rw [if_pos h, Finset.prod_eq_one fun j _ => if_pos (fun hj => h j hj)]
    · rw [if_neg h]
      push Not at h; rcases h with ⟨j₀, hj₀, hne⟩
      symm; refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
      rw [if_neg (fun h => hne (h hj₀))]
  simp_rw [hfac, ← Fintype.prod_sum]
  calc ∏ j : Fin k, ∑ c : Bool, f j c
      = ∏ j : Fin k, (if j ∈ J then clamp01 (t j) else 1) := by
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Fintype.sum_bool]
        by_cases hj : j ∈ J <;> simp [f, hj]
    _ = ∏ j ∈ J, clamp01 (t j) := by
        rw [← Finset.prod_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]

theorem sum_bernWeight_eq_one {k : ℕ} (t : Fin k → ℝ) : ∑ b : Fin k → Bool, bernWeight t b = 1 := by
  simpa using sum_bernWeight_filter t ∅

/-- Component index in the interval partition of `Fin (k + 1)` defined by cuts `b : Fin k → Bool`. -/
def compIdx {k : ℕ} (b : Fin k → Bool) (i : Fin (k + 1)) : ℕ :=
  (Finset.univ.filter fun j : Fin k => j.1 < i.1 ∧ b j = false).card

theorem compIdx_eq_iff {k : ℕ} (b : Fin k → Bool) {i₁ i₂ : Fin (k + 1)} (h : i₁ ≤ i₂) :
    compIdx b i₁ = compIdx b i₂ ↔ ∀ j : Fin k, i₁.1 ≤ j.1 → j.1 < i₂.1 → b j = true := by
  let S₁ := Finset.univ.filter fun j : Fin k => j.1 < i₁.1 ∧ b j = false
  let S₂ := Finset.univ.filter fun j : Fin k => j.1 < i₂.1 ∧ b j = false
  have hsub : S₁ ⊆ S₂ := fun j hj => by
    rcases Finset.mem_filter.mp hj with ⟨_, h1, h2⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_of_lt_of_le h1 h, h2⟩
  constructor
  · intro hcard j hj1 hj2
    have hEq := Finset.eq_of_subset_of_card_le hsub (le_of_eq hcard.symm)
    by_contra hnb
    have hbf : b j = false := Bool.eq_false_iff.mpr hnb
    have hj2m : j ∈ S₂ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj2, hbf⟩
    rw [← hEq] at hj2m
    exact absurd (Finset.mem_filter.mp hj2m).2.1 (not_lt_of_ge hj1)
  · intro hall
    have hEq : S₁ = S₂ := Finset.Subset.antisymm hsub fun j hj => by
      rcases Finset.mem_filter.mp hj with ⟨_, h2, hbf⟩
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, hbf⟩
      by_contra hge
      have hbt := hall j (not_lt.mp hge) h2
      rw [hbt] at hbf; exact Bool.noConfusion hbf
    exact congrArg Finset.card hEq

/-- Pairwise disjointness predicate for a block sequence `blocks : Fin n → Finset (ℤ × ℤ)`. -/
def PairwiseDisjointBlocks {n : ℕ} (blocks : Fin n → Finset (ℤ × ℤ)) : Prop :=
  ∀ i j : Fin n, i ≠ j → Disjoint (blocks i) (blocks j)

/-- Interval partition labeling of `ℤ × ℤ` induced by `blocks` and Bernoulli cuts `b`. -/
def intervalPart {k : ℕ} (blocks : Fin (k + 1) → Finset (ℤ × ℤ)) (b : Fin k → Bool)
    (Δ : ℤ × ℤ) : ℕ ⊕ (ℤ × ℤ) :=
  if h : ∃ i : Fin (k + 1), Δ ∈ blocks i then Sum.inl (compIdx b (Classical.choose h)) else Sum.inr Δ

/-- BBF interval-chain square-coupling matrix `s(Δ₁, Δ₂)`. -/
def chainCoupling {k : ℕ} (blocks : Fin (k + 1) → Finset (ℤ × ℤ)) (t : Fin k → ℝ)
    (Δ₁ Δ₂ : ℤ × ℤ) : ℝ :=
  ∑ b : Fin k → Bool, bernWeight t b * (if intervalPart blocks b Δ₁ = intervalPart blocks b Δ₂ then 1 else 0)

/-- Exact closed form of `chainCoupling` on two squares in `blocks i₁` and `blocks i₂`. -/
theorem chainCoupling_mem {k : ℕ} {blocks : Fin (k + 1) → Finset (ℤ × ℤ)}
    (hdisj : PairwiseDisjointBlocks blocks) (t : Fin k → ℝ)
    {i₁ i₂ : Fin (k + 1)} (hi : i₁ ≤ i₂) {Δ₁ Δ₂ : ℤ × ℤ} (h₁ : Δ₁ ∈ blocks i₁) (h₂ : Δ₂ ∈ blocks i₂) :
    chainCoupling blocks t Δ₁ Δ₂ =
      ∏ j ∈ Finset.univ.filter (fun j : Fin k => i₁.1 ≤ j.1 ∧ j.1 < i₂.1), clamp01 (t j) := by
  have hchoose : ∀ (i : Fin (k + 1)) (Δ : ℤ × ℤ) (h : Δ ∈ blocks i),
      Classical.choose (⟨i, h⟩ : ∃ r, Δ ∈ blocks r) = i := fun i Δ h => by
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj _ i hne) (Classical.choose_spec (⟨i, h⟩ : ∃ r, Δ ∈ blocks r)) h
  unfold chainCoupling
  have hpt : ∀ b : Fin k → Bool,
      (if intervalPart blocks b Δ₁ = intervalPart blocks b Δ₂ then (1 : ℝ) else 0) =
      (if ∀ j ∈ Finset.univ.filter (fun j : Fin k => i₁.1 ≤ j.1 ∧ j.1 < i₂.1), b j = true then 1 else 0) := fun b => by
    have hp1 : intervalPart blocks b Δ₁ = Sum.inl (compIdx b i₁) := by
      unfold intervalPart; rw [dif_pos ⟨i₁, h₁⟩, hchoose i₁ Δ₁ h₁]
    have hp2 : intervalPart blocks b Δ₂ = Sum.inl (compIdx b i₂) := by
      unfold intervalPart; rw [dif_pos ⟨i₂, h₂⟩, hchoose i₂ Δ₂ h₂]
    rw [hp1, hp2]
    refine if_congr ?_ rfl rfl
    simp only [Sum.inl.injEq, compIdx_eq_iff b hi, Finset.mem_filter, Finset.mem_univ, true_and, and_imp]
  simp_rw [hpt]
  exact sum_bernWeight_filter t _

theorem chainCoupling_symm {k : ℕ} (blocks : Fin (k + 1) → Finset (ℤ × ℤ)) (t : Fin k → ℝ)
    (Δ₁ Δ₂ : ℤ × ℤ) : chainCoupling blocks t Δ₁ Δ₂ = chainCoupling blocks t Δ₂ Δ₁ := by
  unfold chainCoupling; refine Finset.sum_congr rfl fun b _ => by simp only [eq_comm]

theorem chainCoupling_diag {k : ℕ} (blocks : Fin (k + 1) → Finset (ℤ × ℤ)) (t : Fin k → ℝ) (Δ : ℤ × ℤ) :
    chainCoupling blocks t Δ Δ = 1 := by
  unfold chainCoupling; simp only [↓reduceIte, mul_one]; exact sum_bernWeight_eq_one t

theorem chainCoupling_not_mem_left {k : ℕ} (blocks : Fin (k + 1) → Finset (ℤ × ℤ)) (t : Fin k → ℝ)
    {Δ₁ Δ₂ : ℤ × ℤ} (h1 : ∀ i, Δ₁ ∉ blocks i) :
    chainCoupling blocks t Δ₁ Δ₂ = if Δ₁ = Δ₂ then 1 else 0 := by
  unfold chainCoupling
  calc ∑ b : Fin k → Bool, bernWeight t b * (if intervalPart blocks b Δ₁ = intervalPart blocks b Δ₂ then (1 : ℝ) else 0)
      = ∑ b : Fin k → Bool, bernWeight t b * (if Δ₁ = Δ₂ then 1 else 0) := by
        refine Finset.sum_congr rfl fun b _ => ?_
        have hp1 : intervalPart blocks b Δ₁ = Sum.inr Δ₁ := by
          unfold intervalPart; rw [dif_neg (by push Not; exact h1)]
        rw [hp1]
        by_cases h2 : ∃ i, Δ₂ ∈ blocks i
        · have hp2 : intervalPart blocks b Δ₂ = Sum.inl (compIdx b (Classical.choose h2)) := by
            unfold intervalPart; rw [dif_pos h2]
          have hne : Δ₁ ≠ Δ₂ := fun h => by rcases h2 with ⟨i, hi⟩; exact h1 i (h ▸ hi)
          rw [hp2, if_neg (by simp), if_neg hne]
        · have hp2 : intervalPart blocks b Δ₂ = Sum.inr Δ₂ := by
            unfold intervalPart; rw [dif_neg h2]
          rw [hp2]; simp only [Sum.inr.injEq]
    _ = if Δ₁ = Δ₂ then 1 else 0 := by rw [← Finset.sum_mul, sum_bernWeight_eq_one, one_mul]

/-- Tail product `∏_{j ≥ i} clamp01 (t j)` giving the BBF edge weight from block `i` to the tail. -/
def chainTailProd {k : ℕ} (t : Fin k → ℝ) (i : Fin (k + 1)) : ℝ :=
  ∏ j ∈ Finset.univ.filter (fun j : Fin k => i.1 ≤ j.1), clamp01 (t j)

theorem chainTailProd_nonneg {k : ℕ} (t : Fin k → ℝ) (i : Fin (k + 1)) : 0 ≤ chainTailProd t i :=
  Finset.prod_nonneg fun j _ => clamp01_nonneg (t j)

theorem continuous_chainTailProd {k : ℕ} (i : Fin (k + 1)) :
    Continuous (fun t : Fin k → ℝ => chainTailProd t i) :=
  continuous_finsetProd _ fun j _ => continuous_const.max (continuous_const.min (continuous_apply j))

/-- BBF interval-chain covariance matrix `C(s_chain(blocks, t))` on `↥(unionUnitSquares M Λ₀)`. -/
def chainCov (M : ℕ) (m : ℝ) (Λ₀ : Finset (ℤ × ℤ)) {k : ℕ}
    (blocks : Fin (k + 1) → Finset (ℤ × ℤ)) (t : Fin k → ℝ) :
    Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ :=
  bkarCovMat M m Λ₀ (chainCoupling blocks t)

theorem chainCov_psd_and_le_blockNeu {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m)
    (Λ₀ : Finset (ℤ × ℤ)) {k : ℕ} (blocks : Fin (k + 1) → Finset (ℤ × ℤ)) (t : Fin k → ℝ) :
    (chainCov M m Λ₀ blocks t).PosSemidef ∧
      (blockNeuCov hM m Λ₀ - chainCov M m Λ₀ blocks t).PosSemidef :=
  bkarCov_convex_psd_and_le_blockNeu hM hm Λ₀ Finset.univ (bernWeight t) (intervalPart blocks)
    (fun b _ => bernWeight_nonneg t b) (sum_bernWeight_eq_one t)

theorem chainCov_diag (M : ℕ) (m : ℝ) (Λ₀ : Finset (ℤ × ℤ)) {k : ℕ}
    (blocks : Fin (k + 1) → Finset (ℤ × ℤ)) (t : Fin k → ℝ) (x : ↥(unionUnitSquares M Λ₀)) :
    chainCov M m Λ₀ blocks t x x =
      latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 x.1 := by
  simp [chainCov, bkarCovMat, chainCoupling_diag]

/-- Restricted ambient Dirichlet covariance on a subset `S ⊆ Λ₀`. -/
def subCov (M : ℕ) (m : ℝ) (Λ₀ S : Finset (ℤ × ℤ)) :
    Matrix ↥(unionUnitSquares M Λ₀) ↥(unionUnitSquares M Λ₀) ℝ :=
  chainCov M m Λ₀ (fun _ : Fin 1 => S) (fun i : Fin 0 => Fin.elim0 i)

theorem subCov_psd_and_le_blockNeu {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m)
    (Λ₀ S : Finset (ℤ × ℤ)) :
    (subCov M m Λ₀ S).PosSemidef ∧ (blockNeuCov hM m Λ₀ - subCov M m Λ₀ S).PosSemidef :=
  chainCov_psd_and_le_blockNeu hM hm Λ₀ _ _

theorem subCov_diag (M : ℕ) (m : ℝ) (Λ₀ S : Finset (ℤ × ℤ)) (x : ↥(unionUnitSquares M Λ₀)) :
    subCov M m Λ₀ S x x = latticeDirichletGreen (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) x.1 x.1 :=
  chainCov_diag M m Λ₀ _ _ x

theorem subCov_full {M : ℕ} (hM : 1 ≤ M) (m : ℝ) (Λ₀ : Finset (ℤ × ℤ)) :
    subCov M m Λ₀ Λ₀ = latticeDirichletGreenMat (M : ℝ)⁻¹ m (unionUnitSquares M Λ₀) := by
  ext x y
  simp only [subCov, chainCov, bkarCovMat, latticeDirichletGreenMat, Matrix.of_apply]
  have h1 : sqOf M x.1 ∈ Λ₀ := sqOf_mem_of_mem_unionUnitSquares hM x.2
  have h2 : sqOf M y.1 ∈ Λ₀ := sqOf_mem_of_mem_unionUnitSquares hM y.2
  have hc := chainCoupling_mem (blocks := fun _ : Fin 1 => Λ₀)
    (fun i j hne => (hne (Fin.ext (by omega))).elim) (fun i : Fin 0 => Fin.elim0 i)
    (le_refl (0 : Fin 1)) h1 h2
  have hempty : Finset.univ.filter (fun j : Fin 0 => (0 : Fin 1).1 ≤ j.1 ∧ j.1 < (0 : Fin 1).1) = ∅ :=
    Finset.eq_empty_of_forall_notMem fun j _ => Fin.elim0 j
  rw [hc, hempty, Finset.prod_empty, one_mul]

/-- Joint continuity of `t ↦ ∫ G ∂μ_{chainCov blocks t}` on `Fin k → ℝ` for every continuous
polynomially bounded `G`, proved via the exact `2^k`-component Bernoulli Gaussian sum representation. -/
theorem continuous_chainCov_expect {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m)
    (Λ₀ : Finset (ℤ × ℤ)) {k : ℕ} (blocks : Fin (k + 1) → Finset (ℤ × ℤ))
    {G : (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ} (hGc : Continuous G) (hGb : HasPolyBound G) :
    Continuous (fun t : Fin k → ℝ =>
      ∫ φ, G φ ∂gaussianMeasureOfCov (chainCov M m Λ₀ blocks t)
        (chainCov_psd_and_le_blockNeu hM hm Λ₀ blocks t).1) := by
  let Ω := unionUnitSquares M Λ₀
  let Cpart : (Fin k → Bool) → Matrix ↥Ω ↥Ω ℝ := fun b =>
    bkarCovMat M m Λ₀ (fun Δ₁ Δ₂ => if intervalPart blocks b Δ₁ = intervalPart blocks b Δ₂ then 1 else 0)
  have hCpart : ∀ b : Fin k → Bool, (Cpart b).PosSemidef := fun b =>
    (bkarCov_partition_psd_and_le_blockNeu hM hm Λ₀ (intervalPart blocks b)).1
  let μprod : Measure ((Fin k → Bool) → (↥Ω → ℝ)) :=
    Measure.pi fun b : Fin k → Bool => gaussianMeasureOfCov (Cpart b) (hCpart b)
  let Z : (Fin k → ℝ) → ((Fin k → Bool) → (↥Ω → ℝ)) → (↥Ω → ℝ) :=
    fun t X => ∑ b : Fin k → Bool, Real.sqrt (bernWeight t b) • X b
  have hZ_cont : ∀ t : Fin k → ℝ, Continuous (Z t) := fun t =>
    continuous_pi fun x => by
      simp only [Z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact continuous_finsetSum Finset.univ fun b _ =>
        continuous_const.mul ((continuous_apply x).comp (continuous_apply b))
  have hZ_law : ∀ t : Fin k → ℝ,
      μprod.map (Z t) = gaussianMeasureOfCov (chainCov M m Λ₀ blocks t)
        (chainCov_psd_and_le_blockNeu hM hm Λ₀ blocks t).1 := fun t => by
    have hZm : Measurable (Z t) := (hZ_cont t).measurable
    have : IsProbabilityMeasure (μprod.map (Z t)) := Measure.isProbabilityMeasure_map hZm.aemeasurable
    refine measure_pi_ext_of_exp_I fun a => ?_
    have hexp_c : Continuous (fun φ : ↥Ω → ℝ => Complex.exp (((∑ x : ↥Ω, a x * φ x : ℝ) : ℂ) * Complex.I)) :=
      Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_finsetSum Finset.univ fun x _ => continuous_const.mul (continuous_apply x))).mul continuous_const)
    rw [integral_map hZm.aemeasurable hexp_c.aestronglyMeasurable,
      gaussianMeasureOfCov_integral_exp_I]
    have hprod : (fun X : (Fin k → Bool) → (↥Ω → ℝ) =>
          Complex.exp (((∑ x : ↥Ω, a x * (Z t X) x : ℝ) : ℂ) * Complex.I)) =
        fun X => ∏ b : Fin k → Bool,
          Complex.exp (((∑ x : ↥Ω, (Real.sqrt (bernWeight t b) * a x) * X b x : ℝ) : ℂ) * Complex.I) :=
      funext fun X => by
        rw [← Complex.exp_sum]; congr 1
        have hsum : ∑ x : ↥Ω, a x * (Z t X) x =
            ∑ b : Fin k → Bool, ∑ x : ↥Ω, (Real.sqrt (bernWeight t b) * a x) * X b x := by
          dsimp only [Z]
          simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun x _ => by ring
        rw [hsum, Complex.ofReal_sum, Finset.sum_mul]
    rw [hprod, integral_fintype_prod_eq_prod (E := fun _ : Fin k → Bool => (↥Ω → ℝ))
      (f := fun b φ => Complex.exp (((∑ x : ↥Ω, (Real.sqrt (bernWeight t b) * a x) * φ x : ℝ) : ℂ) * Complex.I))]
    simp_rw [gaussianMeasureOfCov_integral_exp_I, ← Complex.exp_sum]
    congr 1; rw [← Finset.sum_div, Finset.sum_neg_distrib, ← Complex.ofReal_sum]; congr 1; congr 1
    apply congrArg Complex.ofReal
    have hquad : ∑ b : Fin k → Bool,
        (fun x => Real.sqrt (bernWeight t b) * a x) ⬝ᵥ (Cpart b *ᵥ fun x => Real.sqrt (bernWeight t b) * a x) =
        a ⬝ᵥ (chainCov M m Λ₀ blocks t *ᵥ a) := by
      have h1b : ∀ b : Fin k → Bool,
          (fun x => Real.sqrt (bernWeight t b) * a x) ⬝ᵥ (Cpart b *ᵥ fun x => Real.sqrt (bernWeight t b) * a x) =
          bernWeight t b * (a ⬝ᵥ (Cpart b *ᵥ a)) := fun b => by
        change (Real.sqrt (bernWeight t b) • a) ⬝ᵥ (Cpart b *ᵥ (Real.sqrt (bernWeight t b) • a)) = _
        rw [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul, ← mul_assoc,
          ← sq, Real.sq_sqrt (bernWeight_nonneg t b)]
      simp_rw [h1b]
      simp only [dotProduct, Matrix.mulVec, chainCov, Cpart, bkarCovMat, chainCoupling, Matrix.of_apply,
        Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun y _ => ?_
      exact Finset.sum_congr rfl fun b _ => by ring
    exact hquad
  have hrep : (fun t : Fin k → ℝ => ∫ φ, G φ ∂gaussianMeasureOfCov (chainCov M m Λ₀ blocks t)
        (chainCov_psd_and_le_blockNeu hM hm Λ₀ blocks t).1) =
      fun t => ∫ X, G (Z t X) ∂μprod := funext fun t => by
    rw [← hZ_law t, integral_map (hZ_cont t).measurable.aemeasurable hGc.aestronglyMeasurable]
  rw [hrep]
  rcases hGb with ⟨K, hK, d, hbd⟩
  let S : ((Fin k → Bool) → (↥Ω → ℝ)) → ℝ := fun X => 1 + ∑ b : Fin k → Bool, polyWeight (X b)
  have hS_int : Integrable (fun X => K * (S X) ^ d) μprod := by
    have h1b : ∀ b : Fin k → Bool, Integrable (fun X : (Fin k → Bool) → (↥Ω → ℝ) => (polyWeight (X b)) ^ d) μprod := fun b => by
      have hmp : MeasurePreserving (Function.eval b) μprod (gaussianMeasureOfCov (Cpart b) (hCpart b)) :=
        MeasureTheory.measurePreserving_eval (fun b => gaussianMeasureOfCov (Cpart b) (hCpart b)) b
      exact hmp.integrable_comp_of_integrable (integrable_polyWeight_pow_gaussianMeasureOfCov (Cpart b) (hCpart b) d)
    let N : ℝ := (Fintype.card (Fin k → Bool) : ℝ)
    have hdom : Integrable (fun X => K * (2 : ℝ) ^ d * (2 + N ^ d * ∑ b : Fin k → Bool, polyWeight (X b) ^ d)) μprod :=
      ((integrable_const (2 : ℝ)).add ((integrable_finsetSum Finset.univ fun b _ => h1b b).const_mul _)).const_mul _
    refine hdom.mono' (continuous_const.mul ((continuous_const.add
      (continuous_finsetSum Finset.univ fun b _ => continuous_polyWeight.comp (continuous_apply b))).pow d)).aestronglyMeasurable
      (Eventually.of_forall fun X => ?_)
    have hnn : ∀ b : Fin k → Bool, 0 ≤ polyWeight (X b) := fun b => (polyWeight_pos _).le
    have hsum_nn : 0 ≤ ∑ b : Fin k → Bool, polyWeight (X b) := Finset.sum_nonneg fun b _ => hnn b
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK (pow_nonneg (by dsimp only [S]; linarith) d))]
    have hle1 : (1 + ∑ b : Fin k → Bool, polyWeight (X b)) ^ d ≤
        (2 : ℝ) ^ d * (1 + (∑ b : Fin k → Bool, polyWeight (X b)) ^ d) := by
      have h1 : 1 + ∑ b : Fin k → Bool, polyWeight (X b) ≤ 2 * max 1 (∑ b : Fin k → Bool, polyWeight (X b)) := by
        linarith [le_max_left (1 : ℝ) (∑ b : Fin k → Bool, polyWeight (X b)),
          le_max_right (1 : ℝ) (∑ b : Fin k → Bool, polyWeight (X b))]
      have h2 := (pow_le_pow_left₀ (by linarith) h1 d).trans_eq (mul_pow _ _ _)
      have hmax : (max (1 : ℝ) (∑ b : Fin k → Bool, polyWeight (X b))) ^ d ≤
          1 + (∑ b : Fin k → Bool, polyWeight (X b)) ^ d := by
        rcases le_total (1 : ℝ) (∑ b : Fin k → Bool, polyWeight (X b)) with h | h
        · rw [max_eq_right h]; linarith
        · rw [max_eq_left h, one_pow]; linarith [pow_nonneg hsum_nn d]
      exact h2.trans (mul_le_mul_of_nonneg_left hmax (by positivity))
    have hle2 : (∑ b : Fin k → Bool, polyWeight (X b)) ^ d ≤
        1 + N ^ d * ∑ b : Fin k → Bool, polyWeight (X b) ^ d := by
      have hne : (Finset.univ : Finset (Fin k → Bool)).Nonempty := ⟨fun _ => false, Finset.mem_univ _⟩
      obtain ⟨bm, _, hmax⟩ := Finset.univ.exists_max_image (fun b => polyWeight (X b)) hne
      have hs : ∑ b : Fin k → Bool, polyWeight (X b) ≤ N * polyWeight (X bm) := by
        calc ∑ b : Fin k → Bool, polyWeight (X b) ≤ ∑ _b : Fin k → Bool, polyWeight (X bm) := Finset.sum_le_sum hmax
          _ = N * polyWeight (X bm) := by simp [N]
      have hp : polyWeight (X bm) ^ d ≤ ∑ b : Fin k → Bool, polyWeight (X b) ^ d :=
        Finset.single_le_sum (fun b _ => pow_nonneg (hnn b) d) (Finset.mem_univ bm)
      have h3 := (pow_le_pow_left₀ hsum_nn hs d).trans_eq (mul_pow _ _ _)
      linarith [mul_le_mul_of_nonneg_left hp (pow_nonneg (Nat.cast_nonneg (Fintype.card (Fin k → Bool))) d)]
    dsimp only [S]
    calc K * (1 + ∑ b : Fin k → Bool, polyWeight (X b)) ^ d
        ≤ K * ((2 : ℝ) ^ d * (2 + N ^ d * ∑ b : Fin k → Bool, polyWeight (X b) ^ d)) :=
          mul_le_mul_of_nonneg_left (hle1.trans (mul_le_mul_of_nonneg_left (by linarith) (by positivity))) hK
      _ = K * (2 : ℝ) ^ d * (2 + N ^ d * ∑ b : Fin k → Bool, polyWeight (X b) ^ d) := by ring
  refine MeasureTheory.continuous_of_dominated (bound := fun X => K * (S X) ^ d)
    (fun t => (hGc.comp (hZ_cont t)).aestronglyMeasurable)
    (fun t => Eventually.of_forall fun X => ?_) hS_int
    (Eventually.of_forall fun X => hGc.comp (continuous_pi fun x => by
      simp only [Z, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact continuous_finsetSum Finset.univ fun b _ =>
        (Real.continuous_sqrt.comp (continuous_bernWeight b)).mul continuous_const))
  rw [Real.norm_eq_abs]
  have hpw : polyWeight (Z t X) ≤ S X := by
    unfold polyWeight Z; dsimp only [S]
    have hsum : ∑ x : ↥Ω, |∑ b : Fin k → Bool, Real.sqrt (bernWeight t b) * X b x| ≤
        ∑ b : Fin k → Bool, ∑ x : ↥Ω, |X b x| := by
      calc ∑ x : ↥Ω, |∑ b : Fin k → Bool, Real.sqrt (bernWeight t b) * X b x|
          ≤ ∑ x : ↥Ω, ∑ b : Fin k → Bool, |Real.sqrt (bernWeight t b) * X b x| :=
            Finset.sum_le_sum fun x _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : ↥Ω, ∑ b : Fin k → Bool, |X b x| :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun b _ => by
              rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
              exact mul_le_of_le_one_left (abs_nonneg _) (Real.sqrt_le_one.mpr (bernWeight_le_one t b))
        _ = ∑ b : Fin k → Bool, ∑ x : ↥Ω, |X b x| := Finset.sum_comm
    have hsum2 : ∑ b : Fin k → Bool, ∑ x : ↥Ω, |X b x| ≤ ∑ b : Fin k → Bool, polyWeight (X b) :=
      Finset.sum_le_sum fun b _ => by unfold polyWeight; linarith
    simp_rw [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; linarith
  exact (hbd _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (polyWeight_pos _).le hpw d) hK)

end

end SymmetryPhysics.QFT2D.Phi42D
