/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.WeakCouplingNonGaussian.WeakCouplingFullExpansion
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.UnconditionalPhi4R2MassGap
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.UnconditionalPhi4R2NonGaussian
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDWightmanMaster

/-!
# Continuum Weak-Coupling Strict Non-Gaussianity (`u₄ < 0`) and Master Theorem on `phi4R2HDSchwinger`

Proves **unconditionally at weak coupling (`0 < lam ≤ phi4R2NonGaussWeakThreshold * m ^ 2`)** —
with zero auxiliary hypotheses, strictly `(δ, L)`-free universal positive threshold
`phi4R2NonGaussWeakThreshold ≤ phi4R2WeakCouplingThreshold`, and standard Lean axioms only —
that the infinite-volume continuum Half-Dirichlet `φ⁴₂` Schwinger family `phi4R2HDSchwinger`
is strictly non-Gaussian (`u₄ < 0`), excludes every Gaussian covariance, and admits an explicit
OS-Hilbert `U₄ < 0` witness on `DirHDOSHilbertC`, simultaneously with the continuum spectral mass
gap, unique vacuum, `ISO(2)`/`SO(2)` invariance, `H ≥ |P|` spectral cone, and 2-point `SO⁺(1, 1)`
boost / spacelike locality properties:

1. **Single-Square Smooth Bump (`phi4R2NonGaussBump`):**
   explicit smooth nonnegative bump supported strictly inside one lattice unit square `(L, L)`
   for every odd subdivision `M = 2 r + 1` and box size `L ≥ 6`, bounded by `1`, with strictly
   positive free-field continuum 2-point function `0 < phi4R2NonGaussFreeS2`.
2. **Continuum & Infinite-Volume Reference-Mass Bound (`phi4R2HD_u4_upper_bound_ref`):**
   passes `r → ∞` (`tendsto_latHDSchwinger_rotSquare` + `latHDSchwinger_eq_hdExpect`) and `L → ∞`
   (`phi4R2HDSchwinger_tendsto_of_cofinal`) on `hdExpect_u4_upper_bound` to obtain
   `u₄^{HD, ∞}(mCluster0, lam; f₀) ≤ -24 * lam * (phi4R2NonGaussFreeS2)⁴ + lam² * u4ErrorConst 1`
   on the one-sided interval `0 ≤ lam ≤ 1 / 2`.
3. **Weak-Coupling Strict Non-Gaussianity (`phi4R2HD_weak_coupling_u4_strict_neg`,
   `phi4R2HD_weak_coupling_strict_nonGaussian`):**
   rescales via `phi4R2HDSchwinger_rescale_to_mass` to every `m > 0` and every
   `0 < lam ≤ phi4R2NonGaussWeakThreshold * m ^ 2`, yielding `u₄ < 0`, an explicit OS-Hilbert
   `U₄ < 0` witness on `DirHDOSHilbertC`, and exclusion of every Gaussian covariance `G`.
4. **Combined Weak-Coupling Master Theorem (`unconditional_phi4_2d_R2_weak_coupling_master`):**
   bundles all continuum properties on the common weak-coupling cone
   `0 < lam ≤ phi4R2NonGaussWeakThreshold * m ^ 2`, accompanied by an explicit non-vacuous
   interacting witness (`phi4_2d_R2_weak_coupling_nonGaussian_witness`) and a `lam = 0` Gaussian
   contrast (`phi4_2d_R2_free_field_u4_contrast`).
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter Set Complex

noncomputable section

/-! ### 1. Fixed Single-Square Smooth Test Function and Strictly Positive Free 2-Point Baseline -/

/-- Explicit smooth nonnegative bump supported inside `[5/8, 7/8]²` and taking values in `[0, 1]`. -/
def phi4R2NonGaussBump : TestFnR2 :=
  ((TestFnR2.smoothBumpR2 1).scale (1 / 16) (by norm_num)).translate (3 / 4, 3 / 4)

/-- Free-field infinite-volume 2-point Schwinger value at reference mass `mCluster0` on
`phi4R2NonGaussBump`. -/
def phi4R2NonGaussFreeS2 : ℝ :=
  phi4R2HDSchwinger mCluster0 mCluster0_pos 0 le_rfl 2 ![phi4R2NonGaussBump, phi4R2NonGaussBump]

theorem phi4R2NonGaussBump_abs_le_one (x : ℝ × ℝ) : |phi4R2NonGaussBump.toFun x| ≤ 1 := by
  dsimp only [phi4R2NonGaussBump, TestFnR2.translate_toFun, TestFnR2.scale_toFun]
  rw [abs_of_nonneg (TestFnR2.smoothBumpR2_nonneg 1 _)]
  exact TestFnR2.smoothBumpR2_le_one 1 _

theorem phi4R2NonGaussBump_lat_supp (L r : ℕ) (x : ↥(unionUnitSquares (2 * r + 1) (clusterBox L)))
    (hx : sqOf (2 * r + 1) x.1 ≠ ((L : ℤ), (L : ℤ))) :
    (phi4R2NonGaussBump.translate ((L : ℝ) + 1 / 2, (L : ℝ) + 1 / 2)).toFun
      (latticeScale ((2 * r + 1 : ℕ) : ℝ)⁻¹ (x.1 + ((r + 1 : ℤ), (r + 1 : ℤ)))) = 0 := by
  let M : ℕ := 2 * r + 1
  have hMpos : (0 : ℝ) < (M : ℝ) := by dsimp only [M]; positivity
  have hMposZ : (0 : ℤ) < (M : ℤ) := by dsimp only [M]; omega
  dsimp only [phi4R2NonGaussBump, TestFnR2.translate_toFun, TestFnR2.scale_toFun, latticeScale]
  apply TestFnR2.smoothBumpR2_supportedIn 1
  have hcoord : ∀ (k : ℤ),
      ((k / (M : ℤ) : ℤ) : ℝ) + 1 / 2 < ((M : ℝ)⁻¹ * ((k + (r + 1 : ℤ) : ℤ) : ℝ)) ∧
      ((M : ℝ)⁻¹ * ((k + (r + 1 : ℤ) : ℤ) : ℝ)) < ((k / (M : ℤ) : ℤ) : ℝ) + 2 := fun k => by
    have hdiv := Int.mul_ediv_add_emod k (M : ℤ)
    have hr0 : (0 : ℤ) ≤ k % (M : ℤ) := Int.emod_nonneg k (ne_of_gt hMposZ)
    have hrM : k % (M : ℤ) < (M : ℤ) := Int.emod_lt_of_pos k hMposZ
    have hkr : (k : ℝ) = (M : ℝ) * ((k / (M : ℤ) : ℤ) : ℝ) + ((k % (M : ℤ) : ℤ) : ℝ) := by
      have := congrArg (Int.cast (R := ℝ)) hdiv; push_cast at this; linarith
    have hr0R : (0 : ℝ) ≤ ((k % (M : ℤ) : ℤ) : ℝ) := by exact_mod_cast hr0
    have hrMR : ((k % (M : ℤ) : ℤ) : ℝ) < (M : ℝ) := by exact_mod_cast hrM
    have hMcast : (M : ℝ) = 2 * (r : ℝ) + 1 := by dsimp only [M]; push_cast; ring
    have hsum : ((k + (r + 1 : ℤ) : ℤ) : ℝ) = (k : ℝ) + (r : ℝ) + 1 := by push_cast; ring
    rw [hsum, hkr]
    constructor
    · rw [lt_inv_mul_iff₀ hMpos]; nlinarith
    · rw [inv_mul_lt_iff₀ hMpos]; nlinarith
  have hMcast : (M : ℝ) = 2 * (r : ℝ) + 1 := by dsimp only [M]; push_cast; ring
  have hne_or : x.1.1 / (M : ℤ) ≠ (L : ℤ) ∨ x.1.2 / (M : ℤ) ≠ (L : ℤ) := by
    by_contra hall; push Not at hall
    exact hx (Prod.ext hall.1 hall.2)
  rcases hne_or with h1 | h2
  · have hb := hcoord x.1.1
    rw [hMcast] at hb; push_cast at hb
    rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have hle : ((x.1.1 / (M : ℤ) : ℤ) : ℝ) ≤ (L : ℝ) - 1 := by
        have : x.1.1 / (M : ℤ) ≤ (L : ℤ) - 1 := by omega
        exact_mod_cast this
      left; simp only [Prod.fst_add]; push_cast; linarith
    · have hge : (L : ℝ) + 1 ≤ ((x.1.1 / (M : ℤ) : ℤ) : ℝ) := by
        have : (L : ℤ) + 1 ≤ x.1.1 / (M : ℤ) := by omega
        exact_mod_cast this
      right; left; simp only [Prod.fst_add]; push_cast; linarith
  · have hb := hcoord x.1.2
    rw [hMcast] at hb; push_cast at hb
    rcases lt_or_gt_of_ne h2 with hlt | hgt
    · have hle : ((x.1.2 / (M : ℤ) : ℤ) : ℝ) ≤ (L : ℝ) - 1 := by
        have : x.1.2 / (M : ℤ) ≤ (L : ℤ) - 1 := by omega
        exact_mod_cast this
      right; right; left; simp only [Prod.snd_add]; push_cast; linarith
    · have hge : (L : ℝ) + 1 ≤ ((x.1.2 / (M : ℤ) : ℤ) : ℝ) := by
        have : (L : ℤ) + 1 ≤ x.1.2 / (M : ℤ) := by omega
        exact_mod_cast this
      right; right; right; simp only [Prod.snd_add]; push_cast; linarith

theorem phi4R2NonGaussFreeS2_pos : 0 < phi4R2NonGaussFreeS2 := by
  unfold phi4R2NonGaussFreeS2 phi4R2NonGaussBump
  let g := (TestFnR2.smoothBumpR2 1).scale (1 / 16) (by norm_num)
  have htr : ![g.translate (3 / 4, 3 / 4), g.translate (3 / 4, 3 / 4)] =
      fun i : Fin 2 => (![g, g] i).translate (3 / 4, 3 / 4) := by
    funext i; fin_cases i <;> rfl
  rw [htr, phi4R2HDSchwinger_translate mCluster0_pos le_rfl (3 / 4, 3 / 4) 2 ![g, g]]
  have hm' : 0 < mCluster0 * (1 / 16) := mul_pos mCluster0_pos (by norm_num)
  have hsc := phi4R2HDSchwinger_scale hm' le_rfl (by norm_num : (0 : ℝ) < 1 / 16)
    2 (fun _ => TestFnR2.smoothBumpR2 1)
  have hcongr : ∀ {m₁ m₂ l₁ l₂ : ℝ} (hm₁ : 0 < m₁) (hm₂ : 0 < m₂) (hl₁ : 0 ≤ l₁) (hl₂ : 0 ≤ l₂),
      m₁ = m₂ → l₁ = l₂ → ∀ f, phi4R2HDSchwinger m₁ hm₁ l₁ hl₁ 2 f = phi4R2HDSchwinger m₂ hm₂ l₂ hl₂ 2 f := by
    intro m₁ m₂ l₁ l₂ hm₁ hm₂ hl₁ hl₂ hm hl f; subst hm; subst hl; rfl
  have hm_eq : mCluster0 * (1 / 16) / (1 / 16) = mCluster0 := by ring
  have hl_eq : (0 : ℝ) / (1 / 16) ^ 2 = 0 := by norm_num
  have hfeq : ![g, g] = fun _ : Fin 2 => (TestFnR2.smoothBumpR2 1).scale (1 / 16) (by norm_num) := by
    funext i; fin_cases i <;> rfl
  rw [hfeq, ← hcongr (div_pos hm' (by norm_num)) mCluster0_pos (div_nonneg le_rfl (sq_nonneg _)) le_rfl hm_eq hl_eq, hsc]
  exact mul_pos (by positivity) (phi4R2HDSchwinger_twoPoint_pos hm' le_rfl)

/-! ### 2. Infinite-Volume Continuum Reference-Mass `u₄` Upper Bound -/

private theorem hdExpect_zero_eq_free {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : 0 < m)
    (Λ₀ : Finset (ℤ × ℤ)) (F : (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ) :
    hdExpect hM hm Λ₀ 0 F =
      ∫ φ, F φ ∂gaussianMeasureOfCov (subCov M m Λ₀ Λ₀) (subCov_psd_and_le_blockNeu hM hm Λ₀ Λ₀).1 := by
  unfold hdExpect bulkZ blockZ blockBulkW bulkW
  have hZ : ∫ _φ, (∏ _B ∈ toSingletons Λ₀, ∏ _Δ ∈ _B, Real.exp (-0 * sqActionHD M m Λ₀ _Δ _φ))
      ∂gaussianMeasureOfCov (subCov M m Λ₀ ((toSingletons Λ₀).biUnion id))
        (subCov_psd_and_le_blockNeu hM hm Λ₀ _).1 = 1 := by
    simp
  rw [hZ, div_one]
  refine integral_congr_ae (Eventually.of_forall fun φ => by simp)

private theorem dirHDSchwinger_u4_upper_bound_box {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam_half : lam ≤ 1 / 2)
    (L : ℕ) (hL : 1 ≤ L) :
    have h2L : (0 : ℝ) < 2 * (L : ℝ) := by
      have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
      linarith
    dirHDSchwinger mCluster0 mCluster0_pos lam hlam0 0 (0, 0) (2 * (L : ℝ)) h2L 4
        ![phi4R2NonGaussBump, phi4R2NonGaussBump, phi4R2NonGaussBump, phi4R2NonGaussBump] -
      3 * (dirHDSchwinger mCluster0 mCluster0_pos lam hlam0 0 (0, 0) (2 * (L : ℝ)) h2L 2
        ![phi4R2NonGaussBump, phi4R2NonGaussBump]) ^ 2 ≤
      -24 * lam * (dirHDSchwinger mCluster0 mCluster0_pos 0 le_rfl 0 (0, 0) (2 * (L : ℝ)) h2L 2
        ![phi4R2NonGaussBump, phi4R2NonGaussBump]) ^ 4 + lam ^ 2 * u4ErrorConst 1 := by
  intro h2L
  let a_L : ℝ × ℝ := ((L : ℝ) + 1 / 2, (L : ℝ) + 1 / 2)
  let L_T : ℝ := 4 * (L : ℝ) + 4
  have hLT : 0 < L_T := by dsimp only [L_T]; positivity
  let fL : TestFnR2 := phi4R2NonGaussBump.translate a_L
  have hshift_eq : ∀ (lam' : ℝ) (hlam' : 0 ≤ lam') (n : ℕ) (g : Fin n → TestFnR2),
      dirHDSchwinger mCluster0 mCluster0_pos lam' hlam' 0 (0, 0) (2 * (L : ℝ)) h2L n g =
        dirHDSchwinger mCluster0 mCluster0_pos lam' hlam' 0 a_L (2 * (L : ℝ)) h2L n (fun i => (g i).translate a_L) :=
    fun lam' hlam' n g => by
      have h := dirHDSchwinger_euclidAct mCluster0 mCluster0_pos lam' hlam' 0 0 a_L (0, 0) (2 * (L : ℝ)) h2L n g
      have ha : euclidIsom 0 a_L (0, 0) = a_L := by ext <;> simp [euclidIsom, rot2D]
      have htr : ∀ q : TestFnR2, q.euclidAct 0 a_L = q.translate a_L := fun q => by
        ext x; simp [TestFnR2.euclidAct, TestFnR2.translate, rot2D]
      simp only [add_zero, ha, htr] at h; exact h.symm
  have hvec4 : (fun i : Fin 4 => (![phi4R2NonGaussBump, phi4R2NonGaussBump, phi4R2NonGaussBump, phi4R2NonGaussBump] i).translate a_L) =
      fun _ => fL := by funext i; fin_cases i <;> rfl
  have hvec2 : (fun i : Fin 2 => (![phi4R2NonGaussBump, phi4R2NonGaussBump] i).translate a_L) =
      fun _ => fL := by funext i; fin_cases i <;> rfl
  rw [hshift_eq lam hlam0 4 _, hshift_eq lam hlam0 2 _, hshift_eq 0 le_rfl 2 _, hvec4, hvec2]
  let Nseq : ℕ → ℕ := fun r => (4 * L + 4) * (2 * r + 1)
  have hN4 : ∀ r, 4 ≤ Nseq r := fun r => by dsimp only [Nseq]; nlinarith
  have hNeven : ∀ r, Nseq r % 2 = 0 := fun r => by
    dsimp only [Nseq]; rw [show (4 * L + 4) * (2 * r + 1) = 2 * ((2 * L + 2) * (2 * r + 1)) by ring]; omega
  have hδ0 : Tendsto (fun r => latSpacing L_T (Nseq r)) atTop (nhds 0) := by
    have heq : (fun r => latSpacing L_T (Nseq r)) = fun r => ((2 * r + 1 : ℕ) : ℝ)⁻¹ :=
      funext fun r => oddSquare_latSpacing L r
    rw [heq]
    exact tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp
      (Filter.tendsto_atTop_mono (fun r => by omega : ∀ r, r ≤ 2 * r + 1) tendsto_id))
  have hlim4 := tendsto_latHDSchwinger_rotSquare hLT mCluster0_pos a_L h2L hlam0 (oddSquare_subset_quarter L)
    hN4 hNeven hδ0 4 (fun _ => fL)
  have hlim2 := tendsto_latHDSchwinger_rotSquare hLT mCluster0_pos a_L h2L hlam0 (oddSquare_subset_quarter L)
    hN4 hNeven hδ0 2 (fun _ => fL)
  have hlim0 := tendsto_latHDSchwinger_rotSquare hLT mCluster0_pos a_L h2L le_rfl (oddSquare_subset_quarter L)
    hN4 hNeven hδ0 2 (fun _ => fL)
  have hlimLHS := hlim4.sub ((hlim2.pow 2).const_mul 3)
  have hlimRHS := ((hlim0.pow 4).const_mul (-24 * lam)).add
    (tendsto_const_nhds (x := lam ^ 2 * u4ErrorConst 1))
  refine le_of_tendsto_of_tendsto hlimLHS hlimRHS ?_
  filter_upwards [Filter.eventually_ge_atTop (⌈mCluster0⌉₊)] with r hr
  dsimp only
  let M : ℕ := 2 * r + 1
  have hM : 1 ≤ M := by omega
  have hmδ : mCluster0 * (M : ℝ)⁻¹ ≤ 1 := by
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    rw [mul_inv_le_iff₀ hMpos, one_mul]
    have h1 : mCluster0 ≤ (⌈mCluster0⌉₊ : ℝ) := Nat.le_ceil mCluster0
    have h2 : (⌈mCluster0⌉₊ : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : ⌈mCluster0⌉₊ ≤ M)
    linarith
  have hEq4 := latHDSchwinger_eq_hdExpect L r mCluster0_pos hlam0 4 (fun _ => fL)
  have hEq2 := latHDSchwinger_eq_hdExpect L r mCluster0_pos hlam0 2 (fun _ => fL)
  have hEq0 := latHDSchwinger_eq_hdExpect L r mCluster0_pos le_rfl 2 (fun _ => fL)
  dsimp only at hEq4 hEq2 hEq0
  rw [hEq4, hEq2, hEq0]
  let fLat : ↥(unionUnitSquares M (clusterBox L)) → ℝ :=
    fun x => fL.toFun (latticeScale (M : ℝ)⁻¹ (x.1 + ((r + 1 : ℤ), (r + 1 : ℤ))))
  have hsp4 : smearedProd M (clusterBox L) (fun _ : Fin 4 => fLat) =
      fun φ => (smearedField M (clusterBox L) fLat φ) ^ 4 := funext fun φ => by simp [smearedProd]
  have hsp2 : smearedProd M (clusterBox L) (fun _ : Fin 2 => fLat) =
      fun φ => (smearedField M (clusterBox L) fLat φ) ^ 2 := funext fun φ => by simp [smearedProd]
  rw [hsp4, hsp2, hdExpect_zero_eq_free hM mCluster0_pos (clusterBox L)]
  have hΔ₀ : ((L : ℤ), (L : ℤ)) ∈ clusterBox L := by
    simp only [clusterBox, Finset.mem_product, Finset.mem_Ico]; omega
  have hbd := hdExpect_u4_upper_bound hM le_rfl hmδ (clusterBox L) hlam0 hlam_half hΔ₀ fLat
    (fun x hx => phi4R2NonGaussBump_lat_supp L r x hx) le_rfl
    (fun x => phi4R2NonGaussBump_abs_le_one _)
  simpa only [one_pow, div_one] using hbd

/-- **Infinite-Volume Reference-Mass Connected 4-Point Upper Bound (`0 ≤ lam ≤ 1 / 2`):**
`u₄^{HD, ∞}(mCluster0, lam; f₀) ≤ -24 * lam * (phi4R2NonGaussFreeS2)⁴ + lam² * u4ErrorConst 1`. -/
theorem phi4R2HD_u4_upper_bound_ref {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam_half : lam ≤ 1 / 2) :
    phi4R2HDSchwinger mCluster0 mCluster0_pos lam hlam0 4
        ![phi4R2NonGaussBump, phi4R2NonGaussBump, phi4R2NonGaussBump, phi4R2NonGaussBump] -
      3 * (phi4R2HDSchwinger mCluster0 mCluster0_pos lam hlam0 2
        ![phi4R2NonGaussBump, phi4R2NonGaussBump]) ^ 2 ≤
      -24 * lam * phi4R2NonGaussFreeS2 ^ 4 + lam ^ 2 * u4ErrorConst 1 := by
  let Λ : ℕ → Set (ℝ × ℝ) := fun k => dirSquare 0 (0, 0) (2 * ((k + 1 : ℕ) : ℝ))
  have hΛsq : ∀ k, IsDirSquare (Λ k) := fun k => ⟨0, (0, 0), 2 * ((k + 1 : ℕ) : ℝ), by positivity, rfl⟩
  have hcof : IsCofinalRegions (0 : ℝ × ℝ) Λ := by
    intro R hR
    obtain ⟨N, hN⟩ := isCofinal_dirSquare_seq 0 (0, 0) R hR
    refine ⟨N, fun k hk x hx => ?_⟩
    have hmem := hN k hk hx
    rw [mem_dirSquare_zero_iff] at hmem ⊢
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    rw [hcast]
    exact ⟨⟨by linarith [hmem.1.1], by linarith [hmem.1.2]⟩,
           ⟨by linarith [hmem.2.1], by linarith [hmem.2.2]⟩⟩
  have hlim4 := phi4R2HDSchwinger_tendsto_of_cofinal mCluster0_pos hlam0 hΛsq hcof 4
    ![phi4R2NonGaussBump, phi4R2NonGaussBump, phi4R2NonGaussBump, phi4R2NonGaussBump]
  have hlim2 := phi4R2HDSchwinger_tendsto_of_cofinal mCluster0_pos hlam0 hΛsq hcof 2
    ![phi4R2NonGaussBump, phi4R2NonGaussBump]
  have hlim0 := phi4R2HDSchwinger_tendsto_of_cofinal mCluster0_pos le_rfl hΛsq hcof 2
    ![phi4R2NonGaussBump, phi4R2NonGaussBump]
  have hlimLHS := hlim4.sub ((hlim2.pow 2).const_mul 3)
  have hlimRHS := ((hlim0.pow 4).const_mul (-24 * lam)).add
    (tendsto_const_nhds (x := lam ^ 2 * u4ErrorConst 1))
  refine le_of_tendsto_of_tendsto hlimLHS hlimRHS (Eventually.of_forall fun k => ?_)
  have h2k : (0 : ℝ) < 2 * ((k + 1 : ℕ) : ℝ) := by positivity
  dsimp only [Λ]
  rw [dirHDSchwingerSet_dirSquare mCluster0 mCluster0_pos lam hlam0 0 (0, 0) (2 * ((k + 1 : ℕ) : ℝ)) h2k,
    dirHDSchwingerSet_dirSquare mCluster0 mCluster0_pos lam hlam0 0 (0, 0) (2 * ((k + 1 : ℕ) : ℝ)) h2k,
    dirHDSchwingerSet_dirSquare mCluster0 mCluster0_pos 0 le_rfl 0 (0, 0) (2 * ((k + 1 : ℕ) : ℝ)) h2k]
  exact dirHDSchwinger_u4_upper_bound_box hlam0 hlam_half (k + 1) (by omega)

/-! ### 3. Common Weak-Coupling Cone Threshold and Unconditional Weak-Coupling `u₄ < 0` -/

/-- Explicit strictly `(δ, L)`-free reference-mass non-Gaussianity coupling threshold (`≤ 1 / 2`). -/
def phi4R2RefNonGaussLam : ℝ :=
  min (1 / 2) (12 * phi4R2NonGaussFreeS2 ^ 4 / (u4ErrorConst 1 + 1))

/-- Explicit strictly `(δ, L)`-free common weak-coupling threshold `c₀ > 0` satisfying
`c₀ ≤ phi4R2WeakCouplingThreshold`, so mass gap, unique vacuum, and strict non-Gaussianity
`u₄ < 0` hold simultaneously on the common weak-coupling cone `0 < lam ≤ c₀ * m ^ 2`. -/
def phi4R2NonGaussWeakThreshold : ℝ :=
  min phi4R2WeakCouplingThreshold (phi4R2RefNonGaussLam / mCluster0 ^ 2)

theorem phi4R2RefNonGaussLam_pos : 0 < phi4R2RefNonGaussLam := by
  unfold phi4R2RefNonGaussLam
  refine lt_min (by norm_num) (div_pos (mul_pos (by norm_num) (pow_pos phi4R2NonGaussFreeS2_pos 4)) ?_)
  linarith [u4ErrorConst_nonneg (zero_le_one : (0 : ℝ) ≤ 1)]

theorem phi4R2NonGaussWeakThreshold_pos : 0 < phi4R2NonGaussWeakThreshold :=
  lt_min phi4R2WeakCouplingThreshold_pos (div_pos phi4R2RefNonGaussLam_pos (pow_pos mCluster0_pos 2))

theorem phi4R2NonGaussWeakThreshold_le_massGap :
    phi4R2NonGaussWeakThreshold ≤ phi4R2WeakCouplingThreshold :=
  min_le_left _ _

/-- **Unconditional at Weak Coupling (`0 < lam ≤ phi4R2NonGaussWeakThreshold * m ^ 2`):
Strict Connected 4-Point Negativity `u₄ < 0` on `phi4R2HDSchwinger`.** -/
theorem phi4R2HD_weak_coupling_u4_strict_neg {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam)
    (hweak : lam ≤ phi4R2NonGaussWeakThreshold * m ^ 2) :
    ∃ h : TestFnR2,
      phi4R2HDSchwinger m hm lam hlam.le 4 ![h, h, h, h] -
        3 * (phi4R2HDSchwinger m hm lam hlam.le 2 ![h, h]) ^ 2 < 0 := by
  let lam' : ℝ := lam * (mCluster0 / m) ^ 2
  have hlam'_pos : 0 < lam' := mul_pos hlam (pow_pos (div_pos mCluster0_pos hm) 2)
  have hlam'_le : lam' ≤ phi4R2RefNonGaussLam := by
    have h1 : lam ≤ (phi4R2RefNonGaussLam / mCluster0 ^ 2) * m ^ 2 :=
      hweak.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg m))
    have hmul := mul_le_mul_of_nonneg_right h1 (div_nonneg (pow_nonneg mCluster0_pos.le 2) (pow_nonneg hm.le 2))
    have hcancel : phi4R2RefNonGaussLam / mCluster0 ^ 2 * m ^ 2 * (mCluster0 ^ 2 / m ^ 2) = phi4R2RefNonGaussLam := by
      field_simp [mCluster0_pos.ne', hm.ne']
    dsimp only [lam']; rw [div_pow]; linarith
  have hlam'_half : lam' ≤ 1 / 2 := hlam'_le.trans (min_le_left _ _)
  have hlam'_err : lam' * u4ErrorConst 1 < 12 * phi4R2NonGaussFreeS2 ^ 4 := by
    have h1 : lam' ≤ 12 * phi4R2NonGaussFreeS2 ^ 4 / (u4ErrorConst 1 + 1) := hlam'_le.trans (min_le_right _ _)
    have hden : 0 < u4ErrorConst 1 + 1 := by linarith [u4ErrorConst_nonneg (zero_le_one : (0 : ℝ) ≤ 1)]
    have h2 : lam' * (u4ErrorConst 1 + 1) ≤ 12 * phi4R2NonGaussFreeS2 ^ 4 := (le_div_iff₀ hden).mp h1
    linarith
  have href_neg :
      phi4R2HDSchwinger mCluster0 mCluster0_pos lam' hlam'_pos.le 4
          ![phi4R2NonGaussBump, phi4R2NonGaussBump, phi4R2NonGaussBump, phi4R2NonGaussBump] -
        3 * (phi4R2HDSchwinger mCluster0 mCluster0_pos lam' hlam'_pos.le 2
          ![phi4R2NonGaussBump, phi4R2NonGaussBump]) ^ 2 < 0 := by
    have hub := phi4R2HD_u4_upper_bound_ref hlam'_pos.le hlam'_half
    have hsq : lam' ^ 2 * u4ErrorConst 1 < 12 * lam' * phi4R2NonGaussFreeS2 ^ 4 := by
      calc lam' ^ 2 * u4ErrorConst 1 = lam' * (lam' * u4ErrorConst 1) := by ring
        _ < lam' * (12 * phi4R2NonGaussFreeS2 ^ 4) := mul_lt_mul_of_pos_left hlam'_err hlam'_pos
        _ = 12 * lam' * phi4R2NonGaussFreeS2 ^ 4 := by ring
    have hpos_lead : 0 < 12 * lam' * phi4R2NonGaussFreeS2 ^ 4 :=
      mul_pos (mul_pos (by norm_num) hlam'_pos) (pow_pos phi4R2NonGaussFreeS2_pos 4)
    linarith
  let h : TestFnR2 := phi4R2NonGaussBump.scale (mCluster0 / m) (div_pos mCluster0_pos hm)
  refine ⟨h, ?_⟩
  have hresc : h.scale (m / mCluster0) (div_pos hm mCluster0_pos) = phi4R2NonGaussBump := by
    ext x
    simp only [h, TestFnR2.scale_toFun]
    congr 1; ext <;> (field_simp [hm.ne', mCluster0_pos.ne'])
  have h4 := phi4R2HDSchwinger_rescale_to_mass hm mCluster0_pos hlam.le 4 ![h, h, h, h]
  have h2 := phi4R2HDSchwinger_rescale_to_mass hm mCluster0_pos hlam.le 2 ![h, h]
  have hv4 : (fun i : Fin 4 => (![h, h, h, h] i).scale (m / mCluster0) (div_pos hm mCluster0_pos)) =
      ![phi4R2NonGaussBump, phi4R2NonGaussBump, phi4R2NonGaussBump, phi4R2NonGaussBump] := by
    funext i; fin_cases i <;> exact hresc
  have hv2 : (fun i : Fin 2 => (![h, h] i).scale (m / mCluster0) (div_pos hm mCluster0_pos)) =
      ![phi4R2NonGaussBump, phi4R2NonGaussBump] := by
    funext i; fin_cases i <;> exact hresc
  rw [hv4] at h4; rw [hv2] at h2
  rw [h4, h2]
  have hfac : (((mCluster0 / m) ^ 2) ^ 4) *
      (phi4R2HDSchwinger mCluster0 mCluster0_pos lam' hlam'_pos.le 4
          ![phi4R2NonGaussBump, phi4R2NonGaussBump, phi4R2NonGaussBump, phi4R2NonGaussBump] -
        3 * (phi4R2HDSchwinger mCluster0 mCluster0_pos lam' hlam'_pos.le 2
          ![phi4R2NonGaussBump, phi4R2NonGaussBump]) ^ 2) =
      ((mCluster0 / m) ^ 2) ^ 4 *
        phi4R2HDSchwinger mCluster0 mCluster0_pos lam' hlam'_pos.le 4
          ![phi4R2NonGaussBump, phi4R2NonGaussBump, phi4R2NonGaussBump, phi4R2NonGaussBump] -
      3 * (((mCluster0 / m) ^ 2) ^ 2 *
        phi4R2HDSchwinger mCluster0 mCluster0_pos lam' hlam'_pos.le 2
          ![phi4R2NonGaussBump, phi4R2NonGaussBump]) ^ 2 := by ring
  rw [← hfac]
  exact mul_neg_of_pos_of_neg (pow_pos (pow_pos (div_pos mCluster0_pos hm) 2) 4) href_neg

/-- **Unconditional at Weak Coupling (`0 < lam ≤ phi4R2NonGaussWeakThreshold * m ^ 2`):
Strict Non-Gaussianity `u₄ < 0`, OS-Hilbert `U₄ < 0` Witness, and Full Gaussian Exclusion.** -/
theorem phi4R2HD_weak_coupling_strict_nonGaussian {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam)
    (hweak : lam ≤ phi4R2NonGaussWeakThreshold * m ^ 2) :
    let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam.le
    (∃ h : TestFnR2,
      phi4R2HDSchwinger m hm lam hlam.le 4 ![h, h, h, h] -
        3 * (phi4R2HDSchwinger m hm lam hlam.le 2 ![h, h]) ^ 2 < 0) ∧
    (∃ P₂ P₄ : PosPolyR2,
      (⟪dirHDOSVacuumC m hm lam hlam.le hMB, dirHDOSMkC m hm lam hlam.le hMB P₄⟫_ℂ -
        3 * (⟪dirHDOSVacuumC m hm lam hlam.le hMB, dirHDOSMkC m hm lam hlam.le hMB P₂⟫_ℂ) ^ 2).re < 0) ∧
    (∀ G : TestFnR2 → TestFnR2 → ℝ,
      ¬ ((∀ f g : TestFnR2, phi4R2HDSchwinger m hm lam hlam.le 2 ![f, g] = G f g) ∧
         (∀ f : TestFnR2, phi4R2HDSchwinger m hm lam hlam.le 4 ![f, f, f, f] = 3 * (G f f) ^ 2))) := by
  intro hMB
  obtain ⟨h, hu4⟩ := phi4R2HD_weak_coupling_u4_strict_neg hm hlam hweak
  obtain ⟨hOS, hNotG⟩ := phi4R2HD_os_hilbert_u4_witness_of_neg hm hlam.le hu4
  exact ⟨⟨h, hu4⟩, hOS, hNotG⟩

/-! ### 4. Combined Weak-Coupling Master Theorem and Non-Vacuous Witnesses -/

/-- **Unconditional Weak-Coupling Continuum `φ⁴₂` Master Theorem (`0 < lam ≤ c₀ * m ^ 2`):**
for every mass `m > 0` and every coupling `0 < lam ≤ phi4R2NonGaussWeakThreshold * m ^ 2`,
bundles unconditionally at weak coupling on the SAME parameter cone:
1. Full-sequence shape-independent convergence, exact `ISO(2)`/`SO(2)` invariance, OS reflection
   positivity, and strict 2-point positivity (`unconditional_phi4_2d_R2_SO2_master`);
2. Relativistic spectral condition `H ≥ |P|`, 2D forward-cone contraction, vacuum invariance,
   and interacting 2-point holomorphic tube / `SO⁺(1, 1)` boosts / spacelike locality
   (`unconditional_phi4_2d_HD_wightman_master`);
3. Exponential clustering on all `PosPolyR2`, continuum spectral mass gap
   `μ = phi4R2MassGapRate * m > 0`, and unique vacuum
   (`unconditional_phi4_2d_R2_weak_coupling_mass_gap`);
4. Continuum Half-Dirichlet Lebowitz inequality `u₄ ≤ 0` (`phi4R2HD_u4_le_zero`);
5. Strict connected 4-point negativity `u₄ < 0`, explicit OS-Hilbert `U₄ < 0` witness on
   `DirHDOSHilbertC`, and exclusion of every Gaussian covariance `G`. -/
theorem unconditional_phi4_2d_R2_weak_coupling_master {m lam : ℝ} (hm : 0 < m) (hlam : 0 < lam)
    (hweak : lam ≤ phi4R2NonGaussWeakThreshold * m ^ 2) :
    let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam.le
    let μ : ℝ := phi4R2MassGapRate * m
    -- (1) ISO(2)/SO(2) invariance, full-sequence convergence, OS RP, strict 2-pt positivity
    ((∀ {Λ : ℕ → Set (ℝ × ℝ)}, (∀ k, IsDirSquare (Λ k)) → IsCofinalRegions (0 : ℝ × ℝ) Λ →
        ∀ (n : ℕ) (f : Fin n → TestFnR2),
          Tendsto (fun k => dirHDSchwingerSet m hm lam hlam.le (Λ k) n f) atTop
            (𝓝 (phi4R2HDSchwinger m hm lam hlam.le n f))) ∧
     (∀ (θ : ℝ) (a : ℝ × ℝ) (n : ℕ) (f : Fin n → TestFnR2),
        phi4R2HDSchwinger m hm lam hlam.le n (fun i => (f i).euclidAct θ a) =
          phi4R2HDSchwinger m hm lam hlam.le n f) ∧
     (∀ P : PosPolyR2, 0 ≤ dirHDInfOSBilinFun m hm lam hlam.le P P) ∧
     0 < phi4R2HDSchwinger m hm lam hlam.le 2 (fun _ => TestFnR2.smoothBumpR2 1)) ∧
    -- (2) Relativistic spectral cone `H ≥ |P|`, forward-tube contraction, 2-pt boosts & locality
    ((dirHDJointPVM hMB).E {z : ℂ | z.re < |z.im|} = 0 ∧
     (∀ {t s : ℝ} (hts : |s| ≤ t) (u : DirHDOSHilbertC m hm lam hlam.le hMB),
        ‖dirHDConeClosedC hMB ((t : ℂ), I * (s : ℂ)) (by simpa [closedEuclidTube2D] using hts) u‖ ≤ ‖u‖) ∧
     (∀ (β : ℝ) (z : ℂ × ℂ),
        dirHDTwoPointExt hm hlam.le zero_lt_one one_lt_two radialDiskTestFnR2 (lorentzBoost2D β z) =
          dirHDTwoPointExt hm hlam.le zero_lt_one one_lt_two radialDiskTestFnR2 z) ∧
     (∀ {t a : ℝ}, (2 * (2 : ℝ)) ^ 2 < a ^ 2 - t ^ 2 →
        (I * (t : ℂ), (a : ℂ)) ∈ dirHDTwoPointExtDomain 2 ∧
        (I * ((-t : ℝ) : ℂ), ((-a : ℝ) : ℂ)) ∈ dirHDTwoPointExtDomain 2 ∧
        dirHDTwoPointExt hm hlam.le zero_lt_one one_lt_two radialDiskTestFnR2 (I * ((-t : ℝ) : ℂ), ((-a : ℝ) : ℂ)) =
          dirHDTwoPointExt hm hlam.le zero_lt_one one_lt_two radialDiskTestFnR2 (I * (t : ℂ), (a : ℂ)))) ∧
    -- (3) Exponential clustering, continuum spectral mass gap `μ > 0`, and unique vacuum
    (0 < μ ∧
     (∀ P : PosPolyR2, ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 ≤ t),
        |dirHDInfOSBilinFun m hm lam hlam.le P (posPolyTimeShift t ht P) -
          (dirHDVacuumExp m hm lam hlam.le P) ^ 2| ≤ C * Real.exp (-μ * t)) ∧
     (∀ (t : ℝ) (ht : 0 ≤ t) (u : DirHDOSHilbert m hm lam hlam.le hMB),
        u ∈ (ℝ ∙ dirHDOSVacuum m hm lam hlam.le hMB)ᗮ →
        ‖dirHDTransferCLM m hm lam hlam.le hMB t ht u‖ ≤ Real.exp (-μ * t) * ‖u‖) ∧
     (∀ (t : ℝ) (ht : 0 < t) (u : DirHDOSHilbert m hm lam hlam.le hMB),
        dirHDTransferCLM m hm lam hlam.le hMB t ht.le u = u ↔
          u ∈ ℝ ∙ dirHDOSVacuum m hm lam hlam.le hMB)) ∧
    -- (4) Unconditional Lebowitz inequality `u₄ ≤ 0`
    (∀ f₁ f₂ f₃ f₄ : TestFnR2,
      (∀ x, 0 ≤ f₁.toFun x) → (∀ x, 0 ≤ f₂.toFun x) →
      (∀ x, 0 ≤ f₃.toFun x) → (∀ x, 0 ≤ f₄.toFun x) →
      phi4R2HDSchwinger m hm lam hlam.le 4 ![f₁, f₂, f₃, f₄] -
        phi4R2HDSchwinger m hm lam hlam.le 2 ![f₁, f₂] *
          phi4R2HDSchwinger m hm lam hlam.le 2 ![f₃, f₄] -
        phi4R2HDSchwinger m hm lam hlam.le 2 ![f₁, f₃] *
          phi4R2HDSchwinger m hm lam hlam.le 2 ![f₂, f₄] -
        phi4R2HDSchwinger m hm lam hlam.le 2 ![f₁, f₄] *
          phi4R2HDSchwinger m hm lam hlam.le 2 ![f₂, f₃] ≤ 0) ∧
    -- (5) Unconditional at weak coupling: strict `u₄ < 0`, OS-Hilbert `U₄ < 0`, Gaussian exclusion
    ((∃ h : TestFnR2,
        phi4R2HDSchwinger m hm lam hlam.le 4 ![h, h, h, h] -
          3 * (phi4R2HDSchwinger m hm lam hlam.le 2 ![h, h]) ^ 2 < 0) ∧
     (∃ P₂ P₄ : PosPolyR2,
        (⟪dirHDOSVacuumC m hm lam hlam.le hMB, dirHDOSMkC m hm lam hlam.le hMB P₄⟫_ℂ -
          3 * (⟪dirHDOSVacuumC m hm lam hlam.le hMB, dirHDOSMkC m hm lam hlam.le hMB P₂⟫_ℂ) ^ 2).re < 0) ∧
     (∀ G : TestFnR2 → TestFnR2 → ℝ,
        ¬ ((∀ f g : TestFnR2, phi4R2HDSchwinger m hm lam hlam.le 2 ![f, g] = G f g) ∧
           (∀ f : TestFnR2, phi4R2HDSchwinger m hm lam hlam.le 4 ![f, f, f, f] = 3 * (G f f) ^ 2)))) := by
  intro hMB μ
  have hweak_mg : lam ≤ phi4R2WeakCouplingThreshold * m ^ 2 :=
    hweak.trans (mul_le_mul_of_nonneg_right phi4R2NonGaussWeakThreshold_le_massGap (sq_nonneg m))
  have hW := unconditional_phi4_2d_HD_wightman_master hm hlam.le
  have hMG := unconditional_phi4_2d_R2_weak_coupling_mass_gap hm hlam.le hweak_mg
  refine ⟨unconditional_phi4_2d_R2_SO2_master hm hlam.le,
    ⟨hW.1, hW.2.1, hW.2.2.2.2.2.2.2.1, hW.2.2.2.2.2.2.2.2⟩,
    ⟨hMG.1, hMG.2.1, hMG.2.2.1, hMG.2.2.2.1⟩,
    fun f₁ f₂ f₃ f₄ h₁ h₂ h₃ h₄ =>
      phi4R2HD_u4_le_zero hm hlam.le ![f₁, f₂, f₃, f₄] (fun i => by fin_cases i <;> assumption),
    phi4R2HD_weak_coupling_strict_nonGaussian hm hlam hweak⟩

/-- **Concrete Non-Vacuous Interacting Witness (`m = mCluster0`, `lam = c₀ * mCluster0² > 0`):**
confirms non-vacuity of the weak-coupling cone with explicit mass gap `μ = 1 > 0`, unique vacuum,
strict connected 4-point negativity `u₄ < 0`, OS-Hilbert `U₄ < 0` witness, and Gaussian exclusion. -/
theorem phi4_2d_R2_weak_coupling_nonGaussian_witness :
    let m : ℝ := mCluster0
    let hm : 0 < m := mCluster0_pos
    let lam : ℝ := phi4R2NonGaussWeakThreshold * m ^ 2
    let hlam : 0 < lam := mul_pos phi4R2NonGaussWeakThreshold_pos (pow_pos hm 2)
    let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam.le
    0 < lam ∧
    lam ≤ phi4R2NonGaussWeakThreshold * m ^ 2 ∧
    phi4R2MassGapRate * m = 1 ∧
    (∃ h : TestFnR2,
      phi4R2HDSchwinger m hm lam hlam.le 4 ![h, h, h, h] -
        3 * (phi4R2HDSchwinger m hm lam hlam.le 2 ![h, h]) ^ 2 < 0) ∧
    (∃ P₂ P₄ : PosPolyR2,
      (⟪dirHDOSVacuumC m hm lam hlam.le hMB, dirHDOSMkC m hm lam hlam.le hMB P₄⟫_ℂ -
        3 * (⟪dirHDOSVacuumC m hm lam hlam.le hMB, dirHDOSMkC m hm lam hlam.le hMB P₂⟫_ℂ) ^ 2).re < 0) ∧
    (∀ G : TestFnR2 → TestFnR2 → ℝ,
      ¬ ((∀ f g : TestFnR2, phi4R2HDSchwinger m hm lam hlam.le 2 ![f, g] = G f g) ∧
         (∀ f : TestFnR2, phi4R2HDSchwinger m hm lam hlam.le 4 ![f, f, f, f] = 3 * (G f f) ^ 2))) := by
  intro m hm lam hlam hMB
  have hrate : phi4R2MassGapRate * m = 1 := by
    dsimp only [m, phi4R2MassGapRate]; field_simp [mCluster0_pos.ne']
  obtain ⟨hu4, hOS, hNotG⟩ := phi4R2HD_weak_coupling_strict_nonGaussian hm hlam le_rfl
  exact ⟨hlam, le_rfl, hrate, hu4, hOS, hNotG⟩

/-- **Free-Field (`lam = 0`) Sanity Contrast:**
at `lam = 0`, the connected 4-point function vanishes identically (`u₄ = 0`) for every `f : TestFnR2`
while the 2-point function on `phi4R2NonGaussBump` is strictly positive, confirming that strict
non-Gaussianity `u₄ < 0` requires `lam > 0`. -/
theorem phi4_2d_R2_free_field_u4_contrast {m : ℝ} (hm : 0 < m) :
    (∀ f : TestFnR2,
      phi4R2HDSchwinger m hm 0 le_rfl 4 ![f, f, f, f] -
        3 * (phi4R2HDSchwinger m hm 0 le_rfl 2 ![f, f]) ^ 2 = 0) ∧
    0 < phi4R2NonGaussFreeS2 :=
  ⟨fun f => dirHDInfSchwinger_free_u4_eq_zero (unconditionalDirichletHDMonotoneAndBounded m hm 0 le_rfl) f,
    phi4R2NonGaussFreeS2_pos⟩

end

end SymmetryPhysics.QFT2D.Phi42D
