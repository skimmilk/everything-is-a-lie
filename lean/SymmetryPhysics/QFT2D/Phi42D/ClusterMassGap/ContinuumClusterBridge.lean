/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterDecay
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDConv

/-!
# Exact Odd-Subdivision Lattice-to-Cluster Bridge

Connects the fine-lattice cluster expansion (`hdExpect`) identically to the quarter-torus
lattice Half-Dirichlet Schwinger functions (`latHDSchwinger`) on `dirSquare 0 (L + 1/2, L + 1/2) (2 L)`
with zero boundary-mismatch error:

1. **Translation invariance (`walkCount_translate`, `latticeDirichletGreen_translate`):**
   shifting `Λ` and `(x, y)` by `s ∈ ℤ²` preserves `latticeDirichletGreen`.
2. **Exact odd-subdivision bijection (`clusterBox`, `oddSquare_subset_quarter`,
   `oddSquare_latSpacing`, `latticeSites_oddSquare_eq_image`, `oddSquareSitesEquiv`,
   `oddSquareSitesEquiv_finToInt2D`):**
   for `L ≥ 1`, `L_T = 4 L + 4`, odd `M = 2 r + 1`, and `N = (4 L + 4) M`, `latQuarterSites`
   in `dirSquare 0 (L + 1/2, L + 1/2) (2 L)` translates bijectively onto
   `unionUnitSquares M (clusterBox L)`.
3. **Exact expectation identity (`latHDSchwinger_eq_hdExpect`):**
   identifies `latDirGFFMeasure`, `latDirWickActionHD`, and `latHDSchwinger` identically with
   `gaussianMeasureOfCov (subCov M m Λ₀ Λ₀)`, `blockBulkW`, and `hdExpect`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-! ### 1. Exact `ℤ²`-Translation Invariance of `latticeDirichletGreen` -/

theorem walkCount_translate (Λ : Finset (ℤ × ℤ)) (s : ℤ × ℤ) :
    ∀ (n : ℕ) (x y : ℤ × ℤ),
      walkCount (Λ.image (· + s)) n (x + s) (y + s) = walkCount Λ n x y
  | 0, x, y => by
    unfold walkCount
    have hmem : x + s ∈ Λ.image (· + s) ↔ x ∈ Λ := by
      simp only [Finset.mem_image]
      exact ⟨fun ⟨a, ha, heq⟩ => (add_right_cancel heq) ▸ ha, fun hx => ⟨x, hx, rfl⟩⟩
    have heq : (x + s = y + s) ↔ x = y := ⟨add_right_cancel, fun h => h ▸ rfl⟩
    simp only [hmem, heq]
  | n + 1, x, y => by
    unfold walkCount
    have hmem : x + s ∈ Λ.image (· + s) ↔ x ∈ Λ := by
      simp only [Finset.mem_image]
      exact ⟨fun ⟨a, ha, heq⟩ => (add_right_cancel heq) ▸ ha, fun hx => ⟨x, hx, rfl⟩⟩
    by_cases hx : x ∈ Λ
    · rw [if_pos (hmem.mpr hx), if_pos hx]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hadd : x + s + e = (x + e) + s := by abel
      rw [hadd, walkCount_translate Λ s n (x + e) y]
    · rw [if_neg (mt hmem.mp hx), if_neg hx]

theorem latticeDirichletGreen_translate (δ m : ℝ) (Λ : Finset (ℤ × ℤ)) (s x y : ℤ × ℤ) :
    latticeDirichletGreen δ m (Λ.image (· + s)) (x + s) (y + s) =
      latticeDirichletGreen δ m Λ x y := by
  unfold latticeDirichletGreen
  exact tsum_congr fun n => by rw [walkCount_translate]

/-! ### 2. Exact Odd-Subdivision Site Equivalence -/

/-- Square box of `2 L × 2 L` unit squares `[0, 2 L)²`. -/
def clusterBox (L : ℕ) : Finset (ℤ × ℤ) :=
  Finset.Ico (0 : ℤ) (2 * (L : ℤ)) ×ˢ Finset.Ico (0 : ℤ) (2 * (L : ℤ))

theorem mem_dirSquare_zero_iff (a : ℝ × ℝ) (S : ℝ) (z : ℝ × ℝ) :
    z ∈ dirSquare 0 a S ↔
      (a.1 - S / 2 < z.1 ∧ z.1 < a.1 + S / 2) ∧ (a.2 - S / 2 < z.2 ∧ z.2 < a.2 + S / 2) := by
  unfold dirSquare centeredOpenSquare euclidIsom rot2D
  simp only [Set.mem_image, Set.mem_prod, Set.mem_Ioo, Real.cos_zero, Real.sin_zero,
    one_mul, zero_mul, sub_zero]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨⟨hu1, hu2⟩, ⟨hv1, hv2⟩⟩, hEq⟩
    have h1 : u + a.1 = z.1 := congrArg Prod.fst hEq
    have h2 : 0 + v + a.2 = z.2 := congrArg Prod.snd hEq
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨hz1, hz2⟩, ⟨hz3, hz4⟩⟩
    refine ⟨(z.1 - a.1, z.2 - a.2), ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩, ?_⟩
    ext <;> ring

theorem oddSquare_subset_quarter (L : ℕ) :
    dirSquare 0 ((L : ℝ) + 1 / 2, (L : ℝ) + 1 / 2) (2 * (L : ℝ)) ⊆
      Set.Ioo (0 : ℝ) ((4 * (L : ℝ) + 4) / 2) ×ˢ Set.Ioo (0 : ℝ) ((4 * (L : ℝ) + 4) / 2) := by
  intro z hz
  rw [mem_dirSquare_zero_iff] at hz
  refine ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩⟩

theorem oddSquare_latSpacing (L r : ℕ) :
    latSpacing (4 * (L : ℝ) + 4) ((4 * L + 4) * (2 * r + 1)) = ((2 * r + 1 : ℕ) : ℝ)⁻¹ := by
  unfold latSpacing
  have h1 : (4 * (L : ℝ) + 4) ≠ 0 := by positivity
  have h2 : (((4 * L + 4) * (2 * r + 1) : ℕ) : ℝ) = (4 * (L : ℝ) + 4) * ((2 * r + 1 : ℕ) : ℝ) := by
    push_cast; ring
  rw [h2]; field_simp [h1]

theorem latticeSites_oddSquare_eq_image (L r : ℕ) :
    let M : ℕ := 2 * r + 1
    let shift : ℤ × ℤ := ((r + 1 : ℤ), (r + 1 : ℤ))
    latticeSites (M : ℝ)⁻¹ (dirSquare 0 ((L : ℝ) + 1 / 2, (L : ℝ) + 1 / 2) (2 * (L : ℝ))) =
      (unionUnitSquares M (clusterBox L)).image (· + shift) := by
  intro M shift
  have hM : 1 ≤ M := by omega
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hδ : (0 : ℝ) < (M : ℝ)⁻¹ := inv_pos.mpr hMpos
  have h1d : ∀ k : ℤ,
      ((1 / 2 : ℝ) < (M : ℝ)⁻¹ * (k : ℝ) ∧ (M : ℝ)⁻¹ * (k : ℝ) < 2 * (L : ℝ) + 1 / 2) ↔
        (r + 1 : ℤ) ≤ k ∧ k < (r + 1 : ℤ) + (M : ℤ) * (2 * (L : ℤ)) := fun k => by
    have hM2 : (M : ℝ) / 2 = (r : ℝ) + 1 / 2 := by
      have : (M : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast (rfl : M = 2 * r + 1)
      linarith
    have hl : (1 / 2 : ℝ) < (M : ℝ)⁻¹ * (k : ℝ) ↔ (r + 1 : ℤ) ≤ k := by
      rw [lt_inv_mul_iff₀ hMpos]
      constructor
      · intro h
        have hlt : ((r : ℤ) : ℝ) < (k : ℝ) := by push_cast; linarith
        have : (r : ℤ) < k := Int.cast_lt.mp hlt; omega
      · intro h
        have hle : ((r + 1 : ℤ) : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr h
        push_cast at hle; linarith
    have hr : (M : ℝ)⁻¹ * (k : ℝ) < 2 * (L : ℝ) + 1 / 2 ↔ k < (r + 1 : ℤ) + (M : ℤ) * (2 * (L : ℤ)) := by
      rw [inv_mul_lt_iff₀ hMpos]
      have hcast : ((r + 1 + (M : ℤ) * (2 * (L : ℤ)) : ℤ) : ℝ) =
          (r : ℝ) + 1 + (M : ℝ) * (2 * (L : ℝ)) := by push_cast; ring
      constructor
      · intro h
        have hlt : (k : ℝ) < ((r + 1 + (M : ℤ) * (2 * (L : ℤ)) : ℤ) : ℝ) := by rw [hcast]; linarith
        exact Int.cast_lt.mp hlt
      · intro h
        have hle : (k : ℝ) ≤ ((r + (M : ℤ) * (2 * (L : ℤ)) : ℤ) : ℝ) := by
          exact_mod_cast (by omega : k ≤ r + (M : ℤ) * (2 * (L : ℤ)))
        push_cast at hle; linarith
    exact and_congr hl hr
  ext z
  rw [mem_latticeSites hδ (isBounded_dirSquare _ _ _), mem_dirSquare_zero_iff, Finset.mem_image]
  simp only [latticeScale]
  have hcoord : (((L : ℝ) + 1 / 2) - 2 * (L : ℝ) / 2 = 1 / 2) ∧
      (((L : ℝ) + 1 / 2) + 2 * (L : ℝ) / 2 = 2 * (L : ℝ) + 1 / 2) := ⟨by ring, by ring⟩
  rw [hcoord.1, hcoord.2, h1d z.1, h1d z.2]
  constructor
  · rintro ⟨⟨h1l, h1r⟩, ⟨h2l, h2r⟩⟩
    refine ⟨(z.1 - (r + 1), z.2 - (r + 1)), ?_, by ext <;> simp [shift]⟩
    refine Finset.mem_biUnion.mpr ⟨sqOf M (z.1 - (r + 1), z.2 - (r + 1)), ?_, ?_⟩
    · simp only [clusterBox, Finset.mem_product, Finset.mem_Ico, sqOf]
      exact ⟨⟨Int.ediv_nonneg (by omega) (by omega), Int.ediv_lt_of_lt_mul (by omega) (by nlinarith)⟩,
             ⟨Int.ediv_nonneg (by omega) (by omega), Int.ediv_lt_of_lt_mul (by omega) (by nlinarith)⟩⟩
    · simp only [unitSquareSites, Finset.mem_product, Finset.mem_Ico, sqOf]
      have hm1 := Int.mul_ediv_add_emod (z.1 - (r + 1)) (M : ℤ)
      have hr10 := Int.emod_nonneg (z.1 - (r + 1)) (by omega : (M : ℤ) ≠ 0)
      have hr1M := Int.emod_lt_of_pos (z.1 - (r + 1)) (by omega : (0 : ℤ) < M)
      have hm2 := Int.mul_ediv_add_emod (z.2 - (r + 1)) (M : ℤ)
      have hr20 := Int.emod_nonneg (z.2 - (r + 1)) (by omega : (M : ℤ) ≠ 0)
      have hr2M := Int.emod_lt_of_pos (z.2 - (r + 1)) (by omega : (0 : ℤ) < M)
      exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
  · rintro ⟨x, hx, rfl⟩
    have hx' := sqOf_mem_of_mem_unionUnitSquares hM hx
    simp only [clusterBox, Finset.mem_product, Finset.mem_Ico, sqOf] at hx'
    have h1 : 0 ≤ x.1 ∧ x.1 < (M : ℤ) * (2 * (L : ℤ)) := by
      have hm1 := Int.mul_ediv_add_emod x.1 (M : ℤ)
      have hr0 := Int.emod_nonneg x.1 (by omega : (M : ℤ) ≠ 0)
      have hrM := Int.emod_lt_of_pos x.1 (by omega : (0 : ℤ) < M)
      exact ⟨by nlinarith [hx'.1.1], by nlinarith [hx'.1.2]⟩
    have h2 : 0 ≤ x.2 ∧ x.2 < (M : ℤ) * (2 * (L : ℤ)) := by
      have hm2 := Int.mul_ediv_add_emod x.2 (M : ℤ)
      have hr0 := Int.emod_nonneg x.2 (by omega : (M : ℤ) ≠ 0)
      have hrM := Int.emod_lt_of_pos x.2 (by omega : (0 : ℤ) < M)
      exact ⟨by nlinarith [hx'.2.1], by nlinarith [hx'.2.2]⟩
    exact ⟨⟨by simp [shift]; omega, by simp [shift]; omega⟩,
           ⟨by simp [shift]; omega, by simp [shift]; omega⟩⟩

/-- Exact bijection between quarter-torus lattice sites in `Ω_L` and `unionUnitSquares (2r+1) (clusterBox L)`. -/
def oddSquareSitesEquiv (L r : ℕ) :
    ↥(latQuarterSites (4 * (L : ℝ) + 4) ((4 * L + 4) * (2 * r + 1))
        (dirSquare 0 ((L : ℝ) + 1 / 2, (L : ℝ) + 1 / 2) (2 * (L : ℝ)))) ≃
      ↥(unionUnitSquares (2 * r + 1) (clusterBox L)) :=
  let L_T : ℝ := 4 * (L : ℝ) + 4
  let N : ℕ := (4 * L + 4) * (2 * r + 1)
  let M : ℕ := 2 * r + 1
  let shift : ℤ × ℤ := ((r + 1 : ℤ), (r + 1 : ℤ))
  let Ω_L := dirSquare 0 ((L : ℝ) + 1 / 2, (L : ℝ) + 1 / 2) (2 * (L : ℝ))
  have hLT : 0 < L_T := by dsimp only [L_T]; positivity
  have hN4 : 4 ≤ N := by dsimp only [N]; nlinarith
  have hNeven : N % 2 = 0 := by
    dsimp only [N]; rw [show (4 * L + 4) * (2 * r + 1) = 2 * ((2 * L + 2) * (2 * r + 1)) by ring]; omega
  have hsp : latSpacing L_T N = (M : ℝ)⁻¹ := oddSquare_latSpacing L r
  have himg : latticeSites (latSpacing L_T N) Ω_L = (unionUnitSquares M (clusterBox L)).image (· + shift) := by
    rw [hsp]; exact latticeSites_oddSquare_eq_image L r
  let e1 := latQuarterSitesEquiv hLT hN4 hNeven (isBounded_dirSquare _ _ _) (oddSquare_subset_quarter L)
  let e2 : ↥(latticeSites (latSpacing L_T N) Ω_L) ≃ ↥((unionUnitSquares M (clusterBox L)).image (· + shift)) :=
    Equiv.setCongr (congrArg (fun S : Finset (ℤ × ℤ) => (S : Set (ℤ × ℤ))) himg)
  let e3 : ↥(unionUnitSquares M (clusterBox L)) ≃ ↥((unionUnitSquares M (clusterBox L)).image (· + shift)) :=
    { toFun := fun x => ⟨x.1 + shift, Finset.mem_image_of_mem _ x.2⟩
      invFun := fun y => ⟨y.1 - shift, by
        obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp y.2
        rwa [← hxy, add_sub_cancel_right]⟩
      left_inv := fun x => Subtype.ext (add_sub_cancel_right x.1 shift)
      right_inv := fun y => Subtype.ext (sub_add_cancel y.1 shift) }
  e1.trans (e2.trans e3.symm)

theorem oddSquareSitesEquiv_finToInt2D (L r : ℕ)
    (i : ↥(latQuarterSites (4 * (L : ℝ) + 4) ((4 * L + 4) * (2 * r + 1))
      (dirSquare 0 ((L : ℝ) + 1 / 2, (L : ℝ) + 1 / 2) (2 * (L : ℝ))))) :
    finToInt2D i.1 = (oddSquareSitesEquiv L r i).1 + ((r + 1 : ℤ), (r + 1 : ℤ)) := by
  dsimp only [oddSquareSitesEquiv, Equiv.trans_apply, Equiv.symm_apply_apply,
    latQuarterSitesEquiv, Equiv.setCongr, Equiv.coe_fn_mk]
  exact (sub_add_cancel _ _).symm

/-! ### 3. Exact Lattice-to-Cluster Expectation Identity (`latHDSchwinger_eq_hdExpect`) -/

/-- **Exact Lattice-to-Cluster Expectation Identity (`latHDSchwinger_eq_hdExpect`):**
for all `L, r : ℕ`, `m > 0`, `lam ≥ 0`, and `f : Fin n → TestFnR2`, the lattice
Half-Dirichlet `n`-point Schwinger function on `dirSquare 0 (L + 1/2, L + 1/2) (2 L)` at
`N = (4 L + 4) (2 r + 1)` equals `hdExpect` on `unionUnitSquares (2 r + 1) (clusterBox L)`
identically with zero boundary error. -/
theorem latHDSchwinger_eq_hdExpect (L r : ℕ) {m : ℝ} (hm : 0 < m)
    {lam : ℝ} (hlam : 0 ≤ lam) (n : ℕ) (f : Fin n → TestFnR2) :
    let L_T : ℝ := 4 * (L : ℝ) + 4
    let hLT : 0 < L_T := by positivity
    let M : ℕ := 2 * r + 1
    let hM : 1 ≤ M := by omega
    let N : ℕ := (4 * L + 4) * M
    let hN1 : 1 ≤ N := Nat.mul_pos (by omega) hM
    let Ω_L := dirSquare 0 ((L : ℝ) + 1 / 2, (L : ℝ) + 1 / 2) (2 * (L : ℝ))
    let δ := latSpacing L_T N
    let Ωq := latQuarterSites L_T N Ω_L
    let Δc := freeLatticeGreen δ m 0 - latFullVar L_T m N
    let shift : ℤ × ℤ := ((r + 1 : ℤ), (r + 1 : ℤ))
    latHDSchwinger L_T hLT m hm N hN1 lam Δc Ωq
        (fun j x => (f j).toFun (latticeScale δ (finToInt2D x))) =
      hdExpect hM hm (clusterBox L) lam
        (smearedProd M (clusterBox L) (fun j x => (f j).toFun (latticeScale (M : ℝ)⁻¹ (x.1 + shift)))) := by
  intro L_T hLT M hM N hN1 Ω_L δ Ωq Δc shift
  have hN4 : 4 ≤ N := by dsimp only [N, M]; nlinarith
  have hNeven : N % 2 = 0 := by
    dsimp only [N, M]; rw [show (4 * L + 4) * (2 * r + 1) = 2 * ((2 * L + 2) * (2 * r + 1)) by ring]; omega
  have hsp : latSpacing L_T N = (M : ℝ)⁻¹ := oddSquare_latSpacing L r
  let e := oddSquareSitesEquiv L r
  let pull : (↥(unionUnitSquares M (clusterBox L)) → ℝ) → (↥Ωq → ℝ) := fun φ i => φ (e i)
  have hpull_meas : Measurable pull := by
    unfold pull; exact measurable_pi_lambda _ fun i => measurable_pi_apply (e i)
  let hpsd := (subCov_psd_and_le_blockNeu hM hm (clusterBox L) (clusterBox L)).1
  let μC := gaussianMeasureOfCov (subCov M m (clusterBox L) (clusterBox L)) hpsd
  let μD := latDirGFFMeasure L_T hLT m hm N hN1 Ωq
  -- Step 1: exact covariance equality `latDirCovMat i j = subCov (e i) (e j)`
  have hcov_eq : ∀ i j : ↥Ωq,
      latDirCovMat L_T m N hN1 Ωq i j = subCov M m (clusterBox L) (clusterBox L) (e i) (e j) := fun i j => by
    rw [latDirCovMat_eq_latticeDirichletGreen hLT hm hN4 hNeven (isBounded_dirSquare _ _ _)
      (oddSquare_subset_quarter L) i j, subCov_full hM m (clusterBox L)]
    unfold latticeDirichletGreenRegion latticeDirichletGreenMat
    simp only [Matrix.of_apply]
    rw [hsp, latticeSites_oddSquare_eq_image L r, oddSquareSitesEquiv_finToInt2D L r i,
      oddSquareSitesEquiv_finToInt2D L r j]
    exact latticeDirichletGreen_translate (M : ℝ)⁻¹ m (unionUnitSquares M (clusterBox L)) shift (e i).1 (e j).1
  -- Step 2: Gaussian law identity `μC.map pull = μD`
  have hlaw : μC.map pull = μD := by
    have : IsProbabilityMeasure (μC.map pull) := Measure.isProbabilityMeasure_map hpull_meas.aemeasurable
    refine measure_pi_ext_of_exp_I fun a => ?_
    rw [integral_map hpull_meas.aemeasurable (by fun_prop : Continuous _).aestronglyMeasurable]
    have hsum_eq : ∀ φ : ↥(unionUnitSquares M (clusterBox L)) → ℝ,
        (∑ i : ↥Ωq, a i * pull φ i) = ∑ x : ↥(unionUnitSquares M (clusterBox L)), a (e.symm x) * φ x := fun φ =>
      Fintype.sum_equiv e _ _ fun i => by simp [pull]
    simp_rw [hsum_eq]
    rw [gaussianMeasureOfCov_integral_exp_I]
    have hcfD := congrArg (fun ν => charFun ν (1 : ℝ)) (latDir_linear_law_eq hLT hm hN1 Ωq a)
    rw [charFun_apply_real, charFun_gaussianReal,
      integral_map (by fun_prop : Continuous _).measurable.aemeasurable
        (by fun_prop : Continuous _).aestronglyMeasurable] at hcfD
    simp only [Complex.ofReal_one, one_mul, one_pow, Complex.ofReal_zero, mul_zero] at hcfD
    rw [hcfD, Real.coe_toNNReal _ (by simpa [star_trivial] using (latDirCov_posSemidef hLT hm hN1 Ωq).dotProduct_mulVec_nonneg a)]
    congr 1
    have hquad : (fun x => a (e.symm x)) ⬝ᵥ (subCov M m (clusterBox L) (clusterBox L) *ᵥ fun x => a (e.symm x)) =
        a ⬝ᵥ (latDirCovMat L_T m N hN1 Ωq *ᵥ a) := by
      simp only [dotProduct, Matrix.mulVec]
      symm; refine Fintype.sum_equiv e _ _ fun i => ?_
      rw [e.symm_apply_apply]; congr 1
      refine Fintype.sum_equiv e _ _ fun j => ?_
      rw [e.symm_apply_apply, hcov_eq i j]
    rw [hquad]; ring
  -- Step 3: action identity `exp (-lam * latDirWickActionHD (pull φ)) = blockBulkW Λ₀ φ`
  have hact_eq : ∀ φ : ↥(unionUnitSquares M (clusterBox L)) → ℝ,
      Real.exp (-lam * latDirWickActionHD L_T m N Δc Ωq (pull φ)) =
        blockBulkW M m (clusterBox L) lam (clusterBox L) φ := fun φ => by
    unfold blockBulkW bulkW sqActionHD latDirWickActionHD
    rw [← Real.exp_sum]; congr 1
    have hvar : latFullVar L_T m N + Δc = freeLatticeGreen (M : ℝ)⁻¹ m 0 := by
      dsimp only [Δc, δ]; rw [hsp]; ring
    rw [hvar, hsp, ← Finset.mul_sum, ← Finset.mul_sum]
    congr 1; congr 1
    rw [Finset.sum_comm]
    calc ∑ i : ↥Ωq, wickPoly 4 (freeLatticeGreen (M : ℝ)⁻¹ m 0) (pull φ i)
        = ∑ x : ↥(unionUnitSquares M (clusterBox L)),
            wickPoly 4 (freeLatticeGreen (M : ℝ)⁻¹ m 0) (φ x) :=
          Fintype.sum_equiv e _ _ fun _ => rfl
      _ = ∑ x : ↥(unionUnitSquares M (clusterBox L)), ∑ Δ ∈ clusterBox L,
            if sqOf M x.1 = Δ then wickPoly 4 (freeLatticeGreen (M : ℝ)⁻¹ m 0) (φ x) else 0 :=
          Finset.sum_congr rfl fun x _ => by
            have hx : sqOf M x.1 ∈ clusterBox L := sqOf_mem_of_mem_unionUnitSquares hM x.2
            rw [Finset.sum_eq_single (sqOf M x.1)
              (fun _ _ hne => if_neg (Ne.symm hne)) (fun h => absurd hx h), if_pos rfl]
  -- Step 4: observable identity
  let F_lat : (↥Ωq → ℝ) → ℝ := fun ψ =>
    ∏ j : Fin n, δ ^ 2 * ∑ i : ↥Ωq, (f j).toFun (latticeScale δ (finToInt2D i.1)) * ψ i
  have hobs_eq : ∀ φ : ↥(unionUnitSquares M (clusterBox L)) → ℝ,
      F_lat (pull φ) = smearedProd M (clusterBox L)
        (fun j x => (f j).toFun (latticeScale (M : ℝ)⁻¹ (x.1 + shift))) φ := fun φ => by
    dsimp only [F_lat, δ]; unfold smearedProd smearedField
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [hsp]; congr 1
    refine Fintype.sum_equiv e _ _ fun i => ?_
    rw [oddSquareSitesEquiv_finToInt2D L r i]
  -- Step 5: combine via `hlaw`, `hact_eq`, `hobs_eq`
  have hZ_eq : latHDPartition L_T hLT m hm N hN1 lam Δc Ωq = bulkZ hM hm (clusterBox L) lam (clusterBox L) := by
    unfold latHDPartition bulkZ blockZ
    have hbi : (toSingletons (clusterBox L)).biUnion id = clusterBox L := biUnion_toSingletons _
    have hmeas_bi : gaussianMeasureOfCov (subCov M m (clusterBox L) ((toSingletons (clusterBox L)).biUnion id))
          (subCov_psd_and_le_blockNeu hM hm (clusterBox L) ((toSingletons (clusterBox L)).biUnion id)).1 = μC := by
      have hcongr : ∀ {S₁ S₂ : Finset (ℤ × ℤ)} (h : S₁ = S₂),
          gaussianMeasureOfCov (subCov M m (clusterBox L) S₁)
            (subCov_psd_and_le_blockNeu hM hm (clusterBox L) S₁).1 =
          gaussianMeasureOfCov (subCov M m (clusterBox L) S₂)
            (subCov_psd_and_le_blockNeu hM hm (clusterBox L) S₂).1 := by
        intro S₁ S₂ h; subst h; rfl
      exact hcongr hbi
    rw [hmeas_bi]
    have hcont_act : Continuous (fun ψ : ↥Ωq → ℝ => Real.exp (-lam * latDirWickActionHD L_T m N Δc Ωq ψ)) :=
      Real.continuous_exp.comp (continuous_const.mul (continuous_latDirWickActionHD _ _ _ _ _))
    change ∫ ψ, Real.exp (-lam * latDirWickActionHD L_T m N Δc Ωq ψ) ∂μD = _
    rw [← hlaw, integral_map hpull_meas.aemeasurable hcont_act.aestronglyMeasurable]
    refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
    dsimp only; rw [hact_eq φ]
    unfold toSingletons blockBulkW
    rw [Finset.prod_image (fun _ _ _ _ h => Finset.singleton_injective h)]
    exact Finset.prod_congr rfl fun Δ _ => by simp
  have hB : 0 ≤ δ ^ 2 * ∑ i : ↥Ωq, (latFullVar L_T m N - latDirCovMat L_T m N hN1 Ωq i i + Δc) ^ 2 :=
    mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hZ_pos : 0 < latHDPartition L_T hLT m hm N hN1 lam Δc Ωq :=
    lt_of_lt_of_le (Real.exp_pos _) (latHD_partition_bounds hLT hm hB hlam hN1 Δc Ωq le_rfl).1
  unfold latHDSchwinger latHDMeasure hdExpect
  have hfm : Measurable (fun ψ : ↥Ωq → ℝ => ENNReal.ofReal (Real.exp (-lam * latDirWickActionHD L_T m N Δc Ωq ψ))) :=
    ENNReal.measurable_ofReal.comp (Real.continuous_exp.measurable.comp
      (measurable_const.mul (measurable_latDirWickActionHD _ _ _ _ _)))
  rw [integral_smul_measure, ENNReal.toReal_ofReal (inv_nonneg.mpr hZ_pos.le), smul_eq_mul,
    integral_withDensity_eq_integral_toReal_smul hfm (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← div_eq_inv_mul, hZ_eq]
  congr 1
  have hcont_num : Continuous (fun ψ : ↥Ωq → ℝ =>
      (ENNReal.ofReal (Real.exp (-lam * latDirWickActionHD L_T m N Δc Ωq ψ))).toReal • F_lat ψ) := by
    have : (fun ψ : ↥Ωq → ℝ => (ENNReal.ofReal (Real.exp (-lam * latDirWickActionHD L_T m N Δc Ωq ψ))).toReal • F_lat ψ) =
        fun ψ => Real.exp (-lam * latDirWickActionHD L_T m N Δc Ωq ψ) * F_lat ψ := funext fun ψ => by
      rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul]
    rw [this]
    exact (Real.continuous_exp.comp (continuous_const.mul (continuous_latDirWickActionHD _ _ _ _ _))).mul
      (continuous_finsetProd Finset.univ fun _ _ => continuous_const.mul
        (continuous_finsetSum Finset.univ fun i _ => continuous_const.mul (continuous_apply i)))
  change ∫ ψ, (ENNReal.ofReal (Real.exp (-lam * latDirWickActionHD L_T m N Δc Ωq ψ))).toReal • F_lat ψ ∂μD = _
  rw [← hlaw, integral_map hpull_meas.aemeasurable hcont_num.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun φ => ?_)
  dsimp only [Function.comp_apply]
  rw [ENNReal.toReal_ofReal (Real.exp_pos _).le, smul_eq_mul, hact_eq φ, hobs_eq φ, mul_comm]

end

end SymmetryPhysics.QFT2D.Phi42D
