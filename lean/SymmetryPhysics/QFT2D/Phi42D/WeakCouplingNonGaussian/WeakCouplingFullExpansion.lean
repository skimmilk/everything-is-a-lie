/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.WeakCouplingNonGaussian.WeakCouplingOneStep
import SymmetryPhysics.QFT2D.Phi42D.WeakCouplingNonGaussian.WeakCouplingGaussU4

/-!
# Full Weak-Coupling Expansion of `hdExpect (Φ^{q+1})` and Finite-Box `u₄` Upper Bound

Combines the `Γ = ∅` (`WeakCouplingZeroTerm`), `|Γ| = 1` (`WeakCouplingOneStep`), and `|Γ| ≥ 2`
(`WeakCouplingObsSumLam`) cluster-expansion Taylor bounds with the exact Gaussian Wick identity
and single-square Cauchy–Schwarz lower bound (`WeakCouplingGaussU4`) to prove the `(M, Λ₀)`-uniform
one-sided (`0 ≤ lam ≤ 1 / 2`) finite-box connected 4-point upper bound:

1. `hdExpect_pow_taylor_singleSquare`:
   `|hdExpect (Φ^{q+1}) - (E₀[Φ^{q+1}] - lam * ∑ Δ ∈ Λ₀, Cov₀(Φ^{q+1}, V_Δ))| ≤ lam² * hdExpectTaylorConst q Mf`.
2. `hdExpect_u4_upper_bound`:
   `hdExpect (Φ⁴) - 3 * (hdExpect (Φ²))² ≤ -24 * lam * (E₀[Φ²])⁴ / Mf⁴ + lam² * u4ErrorConst Mf`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Full Single-Square Expansion of `hdExpect (Φ^{q+1})` -/

/-- Explicit `(M, Λ₀, m)`-free constant for the `O(lam²)` remainder in `hdExpect (Φ^{q+1})`. -/
def hdExpectTaylorConst (q : ℕ) (Mf : ℝ) : ℝ :=
  singleSqFullConst (q + 1) Mf + 25 * oneStepFullConst q Mf +
    obsBlockConst 1 0 (q + 1) Mf * (2 * Real.exp 1)

theorem hdExpectTaylorConst_nonneg (q : ℕ) {Mf : ℝ} (hMf : 0 ≤ Mf) :
    0 ≤ hdExpectTaylorConst q Mf := by
  unfold hdExpectTaylorConst
  have h1 := singleSqFullConst_nonneg (q + 1) hMf
  have h2 := oneStepFullConst_nonneg q hMf
  have h3 := obsBlockConst_nonneg 1 0 (q + 1) Mf
  positivity

private theorem smearedProd_const_eq_pow {M : ℕ} {Λ₀ : Finset (ℤ × ℤ)}
    (p : ℕ) (f : ↥(unionUnitSquares M Λ₀) → ℝ) :
    smearedProd M Λ₀ (fun _ : Fin p => f) = fun φ => (smearedField M Λ₀ f φ) ^ p :=
  funext fun φ => by simp [smearedProd]

/-- **Full Single-Square One-Sided Expansion of `hdExpect (Φ^{q+1})`:**
for every `m ≥ mCluster0`, `m * M⁻¹ ≤ 1`, `0 ≤ lam ≤ 1 / 2`, `Δ₀ ∈ Λ₀`, and `f` supported on `{Δ₀}`
with `|f x| ≤ Mf` (`1 ≤ Mf`):
`|hdExpect (Φ^{q+1}) - (E₀[Φ^{q+1}] - lam * ∑ Δ ∈ Λ₀, Cov₀(Φ^{q+1}, V_Δ))|
  ≤ lam ^ 2 * hdExpectTaylorConst q Mf`. -/
theorem hdExpect_pow_taylor_singleSquare {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : mCluster0 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam_half : lam ≤ 1 / 2) {Δ₀ : ℤ × ℤ} (hΔ₀ : Δ₀ ∈ Λ₀)
    (q : ℕ) (f : ↥(unionUnitSquares M Λ₀) → ℝ)
    (hf_supp : ∀ x, sqOf M x.1 ≠ Δ₀ → f x = 0)
    {Mf : ℝ} (hMf1 : 1 ≤ Mf) (hf_bd : ∀ x, |f x| ≤ Mf) :
    let hm_pos : 0 < m := lt_of_lt_of_le mCluster0_pos hm
    let μ₀ := gaussianMeasureOfCov (subCov M m Λ₀ Λ₀) (subCov_psd_and_le_blockNeu hM hm_pos Λ₀ Λ₀).1
    let F : (↥(unionUnitSquares M Λ₀) → ℝ) → ℝ := fun φ => (smearedField M Λ₀ f φ) ^ (q + 1)
    |hdExpect hM hm_pos Λ₀ lam F -
      ((∫ φ, F φ ∂μ₀) - lam * ∑ Δ ∈ Λ₀,
        ((∫ φ, F φ * sqActionHD M m Λ₀ Δ φ ∂μ₀) -
          (∫ φ, F φ ∂μ₀) * (∫ φ, sqActionHD M m Λ₀ Δ φ ∂μ₀)))| ≤
      lam ^ 2 * hdExpectTaylorConst q Mf := by
  intro hm_pos μ₀ F
  have hm32 : 32 ≤ m := mCluster0_ge_32.trans hm
  have hm1 : 1 ≤ m := by linarith
  have hlam1 : lam ≤ 1 := by linarith
  let fs : Fin (q + 1) → ↥(unionUnitSquares M Λ₀) → ℝ := fun _ => f
  have hF_eq : F = smearedProd M Λ₀ fs := (smearedProd_const_eq_pow (q + 1) f).symm
  have hfs_supp : ∀ r x, sqOf M x.1 ∉ ({Δ₀} : Finset (ℤ × ℤ)) → fs r x = 0 := fun _ x hx =>
    hf_supp x (by simpa [Finset.mem_singleton] using hx)
  have hfs_bd : ∀ r x, |fs r x| ≤ Mf := fun _ x => hf_bd x
  have hF_sp : IsSmoothPoly F := hF_eq ▸ isSmoothPoly_smearedProd M Λ₀ fs
  have hF_dep : DependsOnlyOn M Λ₀ {Δ₀} F := hF_eq ▸ dependsOnlyOn_smearedProd hfs_supp
  -- Expand `hdExpect F` via `hdExpect_eq_sum_pinned` and partition by `Γ.card`
  have hexp := hdExpect_eq_sum_pinned hM hm1 hmδ Λ₀ hlam0
    (Finset.singleton_subset_iff.mpr hΔ₀) (Finset.singleton_nonempty Δ₀) hF_sp hF_dep
  let term : Finset (ℤ × ℤ) → ℝ := fun Γ =>
    pinnedAct hM hm_pos Λ₀ lam {Δ₀} F Γ * bulkRatio hM hm_pos Λ₀ lam ({Δ₀} ∪ Γ)
  let P := (Λ₀ \ {Δ₀}).powerset
  have hpart : ∑ Γ ∈ P, term Γ =
      term ∅ + (∑ Γ ∈ P.filter (fun Γ => Γ.card = 1), term Γ) +
        ∑ Γ ∈ P.filter (fun Γ => 2 ≤ Γ.card), term Γ := by
    have hsplit1 := (Finset.sum_filter_add_sum_filter_not P (fun Γ => 2 ≤ Γ.card) term).symm
    have hlt2 : P.filter (fun Γ => ¬ 2 ≤ Γ.card) =
        insert ∅ (P.filter (fun Γ => Γ.card = 1)) := by
      ext Γ; simp only [Finset.mem_filter, Finset.mem_insert, P, Finset.mem_powerset]
      constructor
      · rintro ⟨hsub, hlt⟩
        have hle1 : Γ.card = 0 ∨ Γ.card = 1 := by omega
        rcases hle1 with h0 | h1
        · exact Or.inl (Finset.card_eq_zero.mp h0)
        · exact Or.inr ⟨hsub, h1⟩
      · rintro (rfl | ⟨hsub, h1⟩)
        · exact ⟨Finset.empty_subset _, by simp⟩
        · exact ⟨hsub, by omega⟩
    have hnot_mem : (∅ : Finset (ℤ × ℤ)) ∉ P.filter (fun Γ => Γ.card = 1) := by simp
    rw [hsplit1, hlt2, Finset.sum_insert hnot_mem]; ring
  -- Reindex `Γ.card = 1` over `Δ ∈ Λ₀ \ {Δ₀}`
  have hsing_sum : (∑ Γ ∈ P.filter (fun Γ => Γ.card = 1), term Γ) =
      ∑ Δ ∈ Λ₀ \ {Δ₀}, term {Δ} := by
    symm
    refine Finset.sum_bij (fun Δ _ => ({Δ} : Finset (ℤ × ℤ))) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro Δ hΔ
      exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hΔ), Finset.card_singleton Δ⟩
    · intro a _ b _ h; exact Finset.singleton_injective h
    · intro Γ hΓ
      obtain ⟨Δ, rfl⟩ := Finset.card_eq_one.mp (Finset.mem_filter.mp hΓ).2
      exact ⟨Δ, Finset.singleton_subset_iff.mp (Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1), rfl⟩
  -- Split `∑ Δ ∈ Λ₀, cov0 Δ` into `Δ₀` and `Λ₀ \ {Δ₀}`
  let cov0 : ℤ × ℤ → ℝ := fun Δ =>
    (∫ φ, F φ * sqActionHD M m Λ₀ Δ φ ∂μ₀) -
      (∫ φ, F φ ∂μ₀) * (∫ φ, sqActionHD M m Λ₀ Δ φ ∂μ₀)
  have hcov_split : (∑ Δ ∈ Λ₀, cov0 Δ) = cov0 Δ₀ + ∑ Δ ∈ Λ₀ \ {Δ₀}, cov0 Δ := by
    have hins : insert Δ₀ (Λ₀ \ {Δ₀}) = Λ₀ := by
      ext Δ; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton]
      exact ⟨fun h => h.elim (fun h => h ▸ hΔ₀) And.left, fun h => by by_cases heq : Δ = Δ₀; exact Or.inl heq; exact Or.inr ⟨h, heq⟩⟩
    conv_lhs => rw [← hins]
    exact Finset.sum_insert (by simp)
  -- Assemble the 3 error terms
  have hsum_term : (∑ Δ ∈ Λ₀ \ {Δ₀}, (term {Δ} - (-lam * cov0 Δ))) =
      (∑ Δ ∈ Λ₀ \ {Δ₀}, term {Δ}) + lam * ∑ Δ ∈ Λ₀ \ {Δ₀}, cov0 Δ := by
    rw [Finset.sum_congr rfl fun Δ _ => show term {Δ} - (-lam * cov0 Δ) = term {Δ} + lam * cov0 Δ by ring,
      Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdiff : hdExpect hM hm_pos Λ₀ lam F - ((∫ φ, F φ ∂μ₀) - lam * ∑ Δ ∈ Λ₀, cov0 Δ) =
      (term ∅ - ((∫ φ, F φ ∂μ₀) - lam * cov0 Δ₀)) +
      (∑ Δ ∈ Λ₀ \ {Δ₀}, (term {Δ} - (-lam * cov0 Δ))) +
      ∑ Γ ∈ P.filter (fun Γ => 2 ≤ Γ.card), term Γ := by
    rw [hexp, hpart, hsing_sum, hcov_split, hsum_term]; ring
  rw [hdiff]
  -- Bound Term 0 (`Γ = ∅`)
  have hE0 : |term ∅ - ((∫ φ, F φ ∂μ₀) - lam * cov0 Δ₀)| ≤ lam ^ 2 * singleSqFullConst (q + 1) Mf := by
    simpa only [term, cov0, ← hF_eq] using
      pinnedAct_empty_taylor hM hm hmδ Λ₀ hlam0 hlam_half hΔ₀ fs hfs_supp hMf1 hfs_bd
  -- Bound Term 1 (`|Γ| = 1`)
  have hE1 : |∑ Δ ∈ Λ₀ \ {Δ₀}, (term {Δ} - (-lam * cov0 Δ))| ≤
      lam ^ 2 * (25 * oneStepFullConst q Mf) := by
    have hsum1 : ∑ Δ ∈ Λ₀ \ {Δ₀}, |term {Δ} - (-lam * cov0 Δ)| ≤
        ∑ Δ ∈ Λ₀ \ {Δ₀}, lam ^ 2 * oneStepFullConst q Mf * Real.exp (-(m / 8) * (gridDist Δ₀ Δ : ℝ)) :=
      Finset.sum_le_sum fun Δ hΔ =>
        pinnedAct_singleton_taylor hM hm hmδ Λ₀ hlam0 hlam_half hΔ₀
          (Finset.mem_sdiff.mp hΔ).1 (by simpa [Finset.mem_singleton] using (Finset.mem_sdiff.mp hΔ).2)
          q f hf_supp hMf1 hf_bd
    calc |∑ Δ ∈ Λ₀ \ {Δ₀}, (term {Δ} - (-lam * cov0 Δ))|
        ≤ ∑ Δ ∈ Λ₀ \ {Δ₀}, |term {Δ} - (-lam * cov0 Δ)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ lam ^ 2 * oneStepFullConst q Mf * ∑ Δ ∈ Λ₀ \ {Δ₀}, Real.exp (-(m / 8) * (gridDist Δ₀ Δ : ℝ)) :=
          hsum1.trans_eq (Finset.mul_sum ..).symm
      _ ≤ lam ^ 2 * oneStepFullConst q Mf * 25 :=
          mul_le_mul_of_nonneg_left (sum_exp_neg_gridDist_le (by linarith : (1 : ℝ) ≤ m / 8) (Λ₀ \ {Δ₀}) Δ₀)
            (mul_nonneg (sq_nonneg lam) (oneStepFullConst_nonneg q (by linarith)))
      _ = lam ^ 2 * (25 * oneStepFullConst q Mf) := by ring
  -- Bound Term 2 (`|Γ| ≥ 2`)
  have hE2 : |∑ Γ ∈ P.filter (fun Γ => 2 ≤ Γ.card), term Γ| ≤
      lam ^ 2 * (obsBlockConst 1 0 (q + 1) Mf * (2 * Real.exp 1)) := by
    calc |∑ Γ ∈ P.filter (fun Γ => 2 ≤ Γ.card), term Γ|
        ≤ ∑ Γ ∈ P.filter (fun Γ => 2 ≤ Γ.card), |term Γ| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ lam ^ 2 * (obsBlockConst 1 0 (q + 1) Mf * (2 * Real.exp 1)) := by
          simpa only [term, ← hF_eq] using
            pinned_geTwo_sum_le_lam_sq hM hm hmδ Λ₀ hlam0 hlam1 hΔ₀ fs hfs_supp hMf1 hfs_bd
  have htri1 := abs_add_le
    ((term ∅ - ((∫ φ, F φ ∂μ₀) - lam * cov0 Δ₀)) + ∑ Δ ∈ Λ₀ \ {Δ₀}, (term {Δ} - (-lam * cov0 Δ)))
    (∑ Γ ∈ P.filter (fun Γ => 2 ≤ Γ.card), term Γ)
  have htri2 := abs_add_le
    (term ∅ - ((∫ φ, F φ ∂μ₀) - lam * cov0 Δ₀))
    (∑ Δ ∈ Λ₀ \ {Δ₀}, (term {Δ} - (-lam * cov0 Δ)))
  unfold hdExpectTaylorConst
  linarith

/-! ### 2. Uniform Finite-Box Connected 4-Point Upper Bound `u₄ ≤ -24 lam (E₀[Φ²])⁴ / Mf⁴ + C lam²` -/

/-- Explicit `(M, Λ₀, m)`-free constant for the `O(lam²)` error in the connected 4-point bound. -/
def u4ErrorConst (Mf : ℝ) : ℝ :=
  hdExpectTaylorConst 3 Mf + 6 * smearedProdL4Const 2 Mf * hdExpectTaylorConst 1 Mf

theorem u4ErrorConst_nonneg {Mf : ℝ} (hMf : 0 ≤ Mf) : 0 ≤ u4ErrorConst Mf := by
  unfold u4ErrorConst
  have h1 := hdExpectTaylorConst_nonneg 3 hMf
  have h2 := smearedProdL4Const_nonneg 2 hMf
  have h3 := hdExpectTaylorConst_nonneg 1 hMf
  positivity

/-- **Uniform `(M, Λ₀)` Finite-Box Connected 4-Point Upper Bound:**
for every `m ≥ mCluster0`, `m * M⁻¹ ≤ 1`, `0 ≤ lam ≤ 1 / 2`, `Δ₀ ∈ Λ₀`, and `f` supported on `{Δ₀}`
with `|f x| ≤ Mf` (`1 ≤ Mf`):
`hdExpect (Φ⁴) - 3 * (hdExpect (Φ²))² ≤ -24 * lam * (E₀[Φ²])⁴ / Mf⁴ + lam² * u4ErrorConst Mf`. -/
theorem hdExpect_u4_upper_bound {M : ℕ} (hM : 1 ≤ M) {m : ℝ} (hm : mCluster0 ≤ m)
    (hmδ : m * (M : ℝ)⁻¹ ≤ 1) (Λ₀ : Finset (ℤ × ℤ)) {lam : ℝ} (hlam0 : 0 ≤ lam)
    (hlam_half : lam ≤ 1 / 2) {Δ₀ : ℤ × ℤ} (hΔ₀ : Δ₀ ∈ Λ₀)
    (f : ↥(unionUnitSquares M Λ₀) → ℝ)
    (hf_supp : ∀ x, sqOf M x.1 ≠ Δ₀ → f x = 0)
    {Mf : ℝ} (hMf1 : 1 ≤ Mf) (hf_bd : ∀ x, |f x| ≤ Mf) :
    let hm_pos : 0 < m := lt_of_lt_of_le mCluster0_pos hm
    let μ₀ := gaussianMeasureOfCov (subCov M m Λ₀ Λ₀) (subCov_psd_and_le_blockNeu hM hm_pos Λ₀ Λ₀).1
    let Φ := smearedField M Λ₀ f
    hdExpect hM hm_pos Λ₀ lam (fun φ => (Φ φ) ^ 4) -
      3 * (hdExpect hM hm_pos Λ₀ lam (fun φ => (Φ φ) ^ 2)) ^ 2 ≤
      -24 * lam * (∫ φ, (Φ φ) ^ 2 ∂μ₀) ^ 4 / Mf ^ 4 + lam ^ 2 * u4ErrorConst Mf := by
  intro hm_pos μ₀ Φ
  have hm32 : 32 ≤ m := mCluster0_ge_32.trans hm
  have hm8 : 8 ≤ m := by linarith
  set m2 : ℝ := ∫ φ, (Φ φ) ^ 2 ∂μ₀
  set m4 : ℝ := ∫ φ, (Φ φ) ^ 4 ∂μ₀
  set c2 : ℝ := ∑ Δ ∈ Λ₀,
    ((∫ φ, (Φ φ) ^ 2 * sqActionHD M m Λ₀ Δ φ ∂μ₀) -
      m2 * (∫ φ, sqActionHD M m Λ₀ Δ φ ∂μ₀))
  set c4 : ℝ := ∑ Δ ∈ Λ₀,
    ((∫ φ, (Φ φ) ^ 4 * sqActionHD M m Λ₀ Δ φ ∂μ₀) -
      m4 * (∫ φ, sqActionHD M m Λ₀ Δ φ ∂μ₀))
  set S2 : ℝ := hdExpect hM hm_pos Λ₀ lam (fun φ => (Φ φ) ^ 2)
  set S4 : ℝ := hdExpect hM hm_pos Λ₀ lam (fun φ => (Φ φ) ^ 4)
  set e2 : ℝ := S2 - (m2 - lam * c2)
  set e4 : ℝ := S4 - (m4 - lam * c4)
  have he2 : |e2| ≤ lam ^ 2 * hdExpectTaylorConst 1 Mf :=
    hdExpect_pow_taylor_singleSquare hM hm hmδ Λ₀ hlam0 hlam_half hΔ₀ 1 f hf_supp hMf1 hf_bd
  have he4 : |e4| ≤ lam ^ 2 * hdExpectTaylorConst 3 Mf :=
    hdExpect_pow_taylor_singleSquare hM hm hmδ Λ₀ hlam0 hlam_half hΔ₀ 3 f hf_supp hMf1 hf_bd
  have hm4_eq : m4 = 3 * m2 ^ 2 :=
    gaussian_smearedField_fourth (subCov M m Λ₀ Λ₀) (subCov_psd_and_le_blockNeu hM hm_pos Λ₀ Λ₀).1 f
  have hderiv_lb : 24 * m2 ^ 4 / Mf ^ 4 ≤ c4 - 6 * m2 * c2 := by
    have h := gaussian_u4_deriv_lower_bound hM hm_pos Λ₀ hΔ₀ f hf_supp (by linarith : 0 < Mf) hf_bd
    have hrew : (∑ Δ ∈ Λ₀,
        (((∫ φ, (Φ φ) ^ 4 * sqActionHD M m Λ₀ Δ φ ∂μ₀) - m4 * (∫ φ, sqActionHD M m Λ₀ Δ φ ∂μ₀)) -
          6 * m2 * ((∫ φ, (Φ φ) ^ 2 * sqActionHD M m Λ₀ Δ φ ∂μ₀) - m2 * (∫ φ, sqActionHD M m Λ₀ Δ φ ∂μ₀)))) =
        c4 - 6 * m2 * c2 := by
      dsimp only [c4, c2]; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
    linarith
  have hm2_le : |m2| ≤ smearedProdL4Const 2 Mf := by
    let fs2 : Fin 2 → ↥(unionUnitSquares M Λ₀) → ℝ := fun _ => f
    have hsp2 : IsSmoothPoly (fun φ => (Φ φ) ^ 2) := (isSmoothPoly_smearedField M Λ₀ f).pow 2
    have hF4 := smearedProd_L4_le hM hm8 hmδ Λ₀ hΔ₀ fs2
      (fun _ x hx => hf_supp x (by simpa [Finset.mem_singleton] using hx))
      hMf1 (fun _ x => hf_bd x) (subCov M m Λ₀ Λ₀) (subCov_psd_and_le_blockNeu hM hm_pos Λ₀ Λ₀).1
      (subCov_entry_le_free hM hm_pos Λ₀ Λ₀)
    rw [smearedProd_const_eq_pow 2 f] at hF4
    exact abs_integral_le_of_L4
      (isSmoothPoly_integrable hsp2 _ _) (isSmoothPoly_integrable (hsp2.pow 2) _ _)
      (isSmoothPoly_integrable (hsp2.pow 4) _ _) (smearedProdL4Const_nonneg 2 (by linarith)) hF4
  have hident : S4 - 3 * S2 ^ 2 =
      (m4 - 3 * m2 ^ 2) - lam * (c4 - 6 * m2 * c2) + e4 - 6 * m2 * e2 -
        3 * (-lam * c2 + e2) ^ 2 := by
    have hS2 : S2 = m2 + (-lam * c2 + e2) := by dsimp only [e2]; ring
    have hS4 : S4 = m4 - lam * c4 + e4 := by dsimp only [e4]; ring
    rw [hS2, hS4]; ring
  have hsq_nn : 0 ≤ 3 * (-lam * c2 + e2) ^ 2 := by positivity
  have hm2e2 : -6 * m2 * e2 ≤ 6 * smearedProdL4Const 2 Mf * (lam ^ 2 * hdExpectTaylorConst 1 Mf) := by
    calc -6 * m2 * e2 ≤ |-6 * m2 * e2| := le_abs_self _
      _ = 6 * (|m2| * |e2|) := by rw [abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 6)]; ring
      _ ≤ 6 * (smearedProdL4Const 2 Mf * (lam ^ 2 * hdExpectTaylorConst 1 Mf)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul hm2_le he2 (abs_nonneg _) (smearedProdL4Const_nonneg 2 (by linarith)))
            (by norm_num)
      _ = 6 * smearedProdL4Const 2 Mf * (lam ^ 2 * hdExpectTaylorConst 1 Mf) := by ring
  have he4_le : e4 ≤ lam ^ 2 * hdExpectTaylorConst 3 Mf := (le_abs_self e4).trans he4
  have hlam_deriv : lam * (24 * m2 ^ 4 / Mf ^ 4) ≤ lam * (c4 - 6 * m2 * c2) :=
    mul_le_mul_of_nonneg_left hderiv_lb hlam0
  rw [hident, hm4_eq, sub_self, zero_sub]
  unfold u4ErrorConst
  linarith [show -lam * (24 * m2 ^ 4 / Mf ^ 4) = -24 * lam * m2 ^ 4 / Mf ^ 4 by ring]

end

end SymmetryPhysics.QFT2D.Phi42D
