/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDObsMom
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.SchwingerUniform

/-!
# Lattice-to-Continuum Torus Coupling on `gffMeasure 1`, Basis Matching & Riemann Convergence

Couples the discrete periodic torus GFF (`latDirGFFMeasure` on `Finset.univ`, `latTorusGFFMeasure`)
and the continuum periodic torus GFF (`gffMeasure (L * m)`) on the single base probability space
`gffMeasure 1`, and establishes the foundational mode, basis, and Riemann-sum identities:

1. **Full-torus Dirichlet-to-periodic identity (`latDirCovMat_univ_eq_latTorusCovMat`,
   `latDirGFFMeasure_univ_eq_latTorusGFFMeasure`, `latHDSchwinger_num_univ_zero_eq_gff1`):**
   identifies `latDirGFFMeasure ... Finset.univ` with the marginal of `latTorusGFFMeasure` and
   pulls lattice torus expectations back to `gffMeasure 1`.
2. **Continuum mode rescaling (`gffRescale`, `gffMeasure_map_rescale`):** realizes
   `gffMeasure m'` as the pushforward of `gffMeasure 1` under coordinatewise mode rescaling.
3. **Mode/basis matching and eigenvalue/variance convergence (`latCutoffModes_eq_box2D`,
   `latBasis_eq_fourierBasis2D`, `tendsto_latTorusEig`, `tendsto_latModeCoeff`, `tendsto_latVar`):**
   establishes exact basis agreement on `box2D K` for `2 * K + 2 ≤ N` and eigenvalue/variance limits.
4. **2D Riemann-sum convergence and support embedding (`tendsto_unitSquare_riemann`,
   `torusEmbed_eq_scale_on_unitSquare`):** proves 2D Riemann-sum convergence on `unitSquare = [0, 1]²`
   and identifies `torusEmbed` with continuous rescaling on `unitSquare` for test functions
   supported in `(0, L_T / 2)²`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-! ### 1. Full-Torus Dirichlet = Periodic Torus on `gffMeasure 1` -/

theorem latDirCovMat_univ_eq_latTorusCovMat {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {N : ℕ} (hN : 1 ≤ N) :
    latDirCovMat L m N hN Finset.univ =
      (latTorusCovMat L m N).submatrix Subtype.val Subtype.val := by
  have hmul : latDirPrecision L m N hN Finset.univ *
      (latTorusCovMat L m N).submatrix Subtype.val Subtype.val = 1 := by
    ext i j
    simp only [Matrix.mul_apply, latDirPrecision, Matrix.submatrix_apply, Matrix.one_apply]
    have hsum : ∑ k : ↥(Finset.univ : Finset (Fin N × Fin N)),
        latTorusPrecision L m N hN i.1 k.1 * latTorusCovMat L m N k.1 j.1 =
        (latTorusPrecision L m N hN * latTorusCovMat L m N) i.1 j.1 := by
      simp only [Matrix.mul_apply]
      rw [Finset.univ_eq_attach]
      exact Finset.sum_attach Finset.univ
        (fun x => latTorusPrecision L m N hN i.1 x * latTorusCovMat L m N x j.1)
    rw [hsum, latTorusPrecision_mul_cov hL hm hN, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp
    · have hne : i.1 ≠ j.1 := fun hv => h (Subtype.ext hv)
      simp [h, hne]
  have hleft : latDirCovMat L m N hN Finset.univ * latDirPrecision L m N hN Finset.univ = 1 := by
    have h1 := congrArg Matrix.transpose (latDirPrecision_mul_cov hL hm hN Finset.univ)
    have hcov_symm : (latDirCovMat L m N hN Finset.univ)ᵀ = latDirCovMat L m N hN Finset.univ := by
      ext i j; simpa [Matrix.conjTranspose_apply] using
        congr_fun (congr_fun (latDirCov_posSemidef hL hm hN Finset.univ).isHermitian.eq i) j
    have hprec_symm : (latDirPrecision L m N hN Finset.univ)ᵀ = latDirPrecision L m N hN Finset.univ := by
      ext i j; simp only [Matrix.transpose_apply, latDirPrecision, Matrix.submatrix_apply]
      exact (latTorusPrecision_isSymm L m N hN).apply i.1 j.1
    rw [Matrix.transpose_mul, Matrix.transpose_one, hcov_symm, hprec_symm] at h1
    exact h1
  calc latDirCovMat L m N hN Finset.univ
      = latDirCovMat L m N hN Finset.univ * 1 := (Matrix.mul_one _).symm
    _ = latDirCovMat L m N hN Finset.univ *
          (latDirPrecision L m N hN Finset.univ * (latTorusCovMat L m N).submatrix Subtype.val Subtype.val) := by
        rw [hmul]
    _ = (latDirCovMat L m N hN Finset.univ * latDirPrecision L m N hN Finset.univ) *
          (latTorusCovMat L m N).submatrix Subtype.val Subtype.val := (Matrix.mul_assoc _ _ _).symm
    _ = (latTorusCovMat L m N).submatrix Subtype.val Subtype.val := by rw [hleft, Matrix.one_mul]

theorem latDirGFFMeasure_univ_eq_latTorusGFFMeasure {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {N : ℕ} (hN : 1 ≤ N) :
    latDirGFFMeasure L hL m hm N hN Finset.univ =
      (latTorusGFFMeasure L hL m hm N).map (Finset.restrict Finset.univ) := by
  have hS : (0 : Matrix (↥(Finset.univ : Finset (Fin N × Fin N))) _ ℝ) *
      (0 : Matrix (↥(Finset.univ : Finset (Fin N × Fin N))) _ ℝ)ᵀ =
      (latTorusCovMat L m N).submatrix Subtype.val Subtype.val - latDirCovMat L m N hN Finset.univ := by
    rw [latDirCovMat_univ_eq_latTorusCovMat hL hm hN, sub_self, Matrix.zero_mul]
  have hlaw := latDir_add_law_eq_latTorus hL hm hN Finset.univ hS
  have hfst : (fun p : (↥(Finset.univ : Finset (Fin N × Fin N)) → ℝ) ×
        (↥(Finset.univ : Finset (Fin N × Fin N)) → ℝ) =>
        p.1 + (0 : Matrix _ _ ℝ) *ᵥ p.2) = Prod.fst := by
    funext p; simp
  rw [hfst, Measure.map_fst_prod, measure_univ, one_smul] at hlaw
  exact hlaw

theorem latHDSchwinger_num_univ_zero_eq_gff1 {L : ℝ} (hL : 0 < L) {m : ℝ} (hm : 0 < m)
    {N : ℕ} (hN : 1 ≤ N) (lam : ℝ) (n : ℕ) (g : Fin n → (Fin N × Fin N) → ℝ) :
    ∫ φ, (∏ j : Fin n, (latSpacing L N) ^ 2 * ∑ i : ↥(Finset.univ : Finset (Fin N × Fin N)), g j i.1 * φ i) *
        Real.exp (-lam * latDirWickActionHD L m N 0 Finset.univ φ)
        ∂latDirGFFMeasure L hL m hm N hN Finset.univ =
      ∫ ω, (∏ j : Fin n, latWickSmeared L m N N 1 (g j) ω) *
        Real.exp (-lam * latWickSmeared L m N N 4 (fun _ => 1) ω) ∂gffMeasure 1 zero_lt_one := by
  have hcont_W : Continuous (latDirWickActionHD L m N 0 Finset.univ) :=
    continuous_latDirWickActionHD L m N 0 Finset.univ
  have hcont_F : Continuous fun φ : ↥(Finset.univ : Finset (Fin N × Fin N)) → ℝ =>
      (∏ j : Fin n, (latSpacing L N) ^ 2 * ∑ i : ↥(Finset.univ : Finset (Fin N × Fin N)), g j i.1 * φ i) *
        Real.exp (-lam * latDirWickActionHD L m N 0 Finset.univ φ) := by fun_prop
  rw [latDirGFFMeasure_univ_eq_latTorusGFFMeasure hL hm hN, latTorusGFFMeasure,
    Measure.map_map (Finset.measurable_restrict Finset.univ) (measurable_latTorusField L m N),
    integral_map ((Finset.measurable_restrict Finset.univ).comp (measurable_latTorusField L m N)).aemeasurable
      hcont_F.aestronglyMeasurable]
  refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
  dsimp only [Function.comp_apply]
  congr 1
  · refine Finset.prod_congr rfl fun j _ => ?_
    unfold latWickSmeared wickPoly latTorusField
    congr 1
    rw [Finset.univ_eq_attach]
    exact (Finset.sum_attach Finset.univ (fun x : Fin N × Fin N => g j x * latFieldCutoff L m N N ω x)).trans
      (Finset.sum_congr rfl fun _ _ => mul_comm _ _)
  · congr 1; congr 1
    unfold latDirWickActionHD latWickSmeared latFullVar latTorusField
    rw [add_zero]; congr 1
    rw [Finset.univ_eq_attach]
    exact (Finset.sum_attach Finset.univ (fun x : Fin N × Fin N =>
      wickPoly 4 (latVar L m N N) (latFieldCutoff L m N N ω x))).trans
      (Finset.sum_congr rfl fun _ _ => by ring)

/-! ### 2. Continuum Mode Rescaling on `gffMeasure 1` -/

/-- Coordinatewise mode rescaling transporting `gffMeasure 1` to `gffMeasure m'`. -/
def gffRescale (m' : ℝ) (ω : GFFSample) : GFFSample :=
  fun p => (Real.sqrt (gffEig 1 p) / Real.sqrt (gffEig m' p)) * ω p

theorem measurable_gffRescale (m' : ℝ) : Measurable (gffRescale m') :=
  measurable_pi_lambda _ fun p => measurable_const.mul (measurable_pi_apply p)

theorem gffMeasure_map_rescale {m' : ℝ} (hm' : 0 < m') :
    (gffMeasure 1 zero_lt_one).map (gffRescale m') = gffMeasure m' hm' := by
  have : IsProbabilityMeasure ((gffMeasure 1 zero_lt_one).map (gffRescale m')) :=
    Measure.isProbabilityMeasure_map (measurable_gffRescale m').aemeasurable
  refine Measure.eq_infinitePi (μ := fun p : ℤ × ℤ => gaussianReal 0 (gffModeVar m' hm' p))
    (ν := (gffMeasure 1 zero_lt_one).map (gffRescale m')) fun s t ht => ?_
  rw [Measure.map_apply (measurable_gffRescale m') (MeasurableSet.pi s.countable_toSet fun p _ => ht p)]
  have hpre : gffRescale m' ⁻¹' Set.pi (↑s) t =
      Set.pi (↑s) (fun p => (fun x : ℝ => (Real.sqrt (gffEig 1 p) / Real.sqrt (gffEig m' p)) * x) ⁻¹' t p) := by
    ext ω; simp [gffRescale, Set.mem_pi]
  rw [hpre, gffMeasure, Measure.infinitePi_pi _ fun p _ => measurable_const_mul _ (ht p)]
  refine Finset.prod_congr rfl fun p _ => ?_
  have hmap : (gaussianReal 0 (gffModeVar 1 zero_lt_one p)).map
      (fun x : ℝ => (Real.sqrt (gffEig 1 p) / Real.sqrt (gffEig m' p)) * x) =
      gaussianReal 0 (gffModeVar m' hm' p) := by
    rw [gaussianReal_map_const_mul, mul_zero]
    congr 1; ext
    change (Real.sqrt (gffEig 1 p) / Real.sqrt (gffEig m' p)) ^ 2 * (gffEig 1 p)⁻¹ = (gffEig m' p)⁻¹
    rw [div_pow, Real.sq_sqrt (gffEig_pos zero_lt_one p).le, Real.sq_sqrt (gffEig_pos hm' p).le]
    field_simp [(gffEig_pos zero_lt_one p).ne', (gffEig_pos hm' p).ne']
  rw [← hmap, Measure.map_apply (measurable_const_mul _) (ht p)]

/-! ### 3. Exact Mode/Basis Agreement and Eigenvalue/Variance Convergence -/

theorem latCutoffModes_eq_box2D {N K : ℕ} (hNK : 2 * K + 2 ≤ N) :
    latCutoffModes N K = box2D K := by
  refine Finset.inter_eq_right.mpr fun p hp => ?_
  simp only [box2D, latFreq2D, latFreq1D, Finset.mem_product, Finset.mem_Icc, Finset.mem_Ico] at hp ⊢
  omega

theorem negMod1D_eq_neg_of_abs_le {N K : ℕ} (hNK : 2 * K + 2 ≤ N) {a : ℤ}
    (ha1 : -(K : ℤ) ≤ a) : negMod1D N a = -a := by
  unfold negMod1D; rw [if_neg]; omega

theorem negMod_eq_neg_of_mem_box2D {N K : ℕ} (hNK : 2 * K + 2 ≤ N) {p : ℤ × ℤ} (hp : p ∈ box2D K) :
    negMod N p = -p := by
  simp only [box2D, Finset.mem_product, Finset.mem_Icc] at hp
  exact Prod.ext (negMod1D_eq_neg_of_abs_le hNK hp.1.1) (negMod1D_eq_neg_of_abs_le hNK hp.2.1)

theorem isPosLatMode_iff_isPosMode2D {N K : ℕ} (hNK : 2 * K + 2 ≤ N) {p : ℤ × ℤ} (hp : p ∈ box2D K) :
    isPosLatMode N p ↔ isPosMode2D p := by
  unfold isPosLatMode isPosMode2D
  rw [negMod_eq_neg_of_mem_box2D hNK hp]
  simp only [Prod.fst_neg, Prod.snd_neg]
  omega

theorem latBasis_eq_fourierBasis2D {N K : ℕ} (hNK : 2 * K + 2 ≤ N) {p : ℤ × ℤ} (hp : p ∈ box2D K)
    (x : Fin N × Fin N) :
    latBasis N p x = fourierBasis2D p ((x.1.1 : ℝ) / (N : ℝ), (x.2.1 : ℝ) / (N : ℝ)) := by
  have hneg : negMod N p = -p := negMod_eq_neg_of_mem_box2D hNK hp
  have hpos1 : isPosLatMode N p ↔ isPosMode2D p := isPosLatMode_iff_isPosMode2D hNK hp
  have hpos2 : isPosLatMode N (-p) ↔ isPosMode2D (-p) :=
    isPosLatMode_iff_isPosMode2D hNK (neg_mem_box2D hp)
  have hphase : ∀ q : ℤ × ℤ, latPhase N q x =
      2 * Real.pi * ((q.1 : ℝ) * ((x.1.1 : ℝ) / (N : ℝ)) + (q.2 : ℝ) * ((x.2.1 : ℝ) / (N : ℝ))) := fun q => by
    unfold latPhase; ring
  unfold latBasis fourierBasis2D
  rw [hneg]
  by_cases h1 : isPosMode2D p
  · rw [if_pos (hpos1.mpr h1), if_pos h1, hphase]
  · rw [if_neg (mt hpos1.mp h1), if_neg h1]
    by_cases h2 : isPosMode2D (-p)
    · rw [if_pos (hpos2.mpr h2), if_pos h2, hphase]
    · rw [if_neg (mt hpos2.mp h2), if_neg h2]
      rcases isPosMode2D_trichotomy p with ⟨rfl, _, _⟩ | ⟨hc, _⟩ | ⟨_, hc⟩
      · simp [latPhase]
      · exact absurd hc h1
      · exact absurd hc h2

private lemma tendsto_nat_mul_sin_div (c : ℝ) :
    Tendsto (fun N : ℕ => (N : ℝ) * Real.sin (c / (N : ℝ))) atTop (nhds c) := by
  by_cases hc : c = 0
  · subst hc; simp
  · have hderiv : Tendsto (fun t : ℝ => Real.sin t / t) (nhdsWithin 0 {(0 : ℝ)}ᶜ) (nhds 1) := by
      simpa [Real.sin_zero, sub_zero, div_eq_inv_mul] using (Real.hasDerivAt_sin 0).tendsto_slope_zero
    have hcomp : Tendsto (fun N : ℕ => c / (N : ℝ)) atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop, ?_⟩
      filter_upwards [eventually_ge_atTop 1] with N hN
      have hNpos : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [div_ne_zero hc hNpos]
    have hlim := (hderiv.comp hcomp).const_mul c
    rw [mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [Function.comp_apply]
    field_simp [hc, hNne]

theorem tendsto_latTorusEig {L : ℝ} (hL : 0 < L) (m : ℝ) (p : ℤ × ℤ) :
    Tendsto (fun N : ℕ => latTorusEig L m N p) atTop (nhds (gffEig (L * m) p)) := by
  have h1 := ((tendsto_nat_mul_sin_div (Real.pi * (p.1 : ℝ))).pow 2)
  have h2 := ((tendsto_nat_mul_sin_div (Real.pi * (p.2 : ℝ))).pow 2)
  have hcomb := ((h1.add h2).const_mul 4).add tendsto_const_nhds (b := (L * m) ^ 2)
  have htarget : 4 * ((Real.pi * (p.1 : ℝ)) ^ 2 + (Real.pi * (p.2 : ℝ)) ^ 2) + (L * m) ^ 2 =
      gffEig (L * m) p := by
    unfold gffEig; ring
  rw [htarget] at hcomb
  exact hcomb.congr fun N => by
    rw [latTorusEig_eq hL.ne']; ring

theorem tendsto_latModeCoeff {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (p : ℤ × ℤ) :
    Tendsto (fun N : ℕ => latModeCoeff L m N p) atTop
      (nhds (Real.sqrt (gffEig 1 p) / Real.sqrt (gffEig (L * m) p))) := by
  unfold latModeCoeff
  have hLm : 0 < L * m := mul_pos hL hm
  exact tendsto_const_nhds.div ((Real.continuous_sqrt.tendsto _).comp (tendsto_latTorusEig hL m p))
    (Real.sqrt_ne_zero'.mpr (gffEig_pos hLm p))

theorem tendsto_latVar {L m : ℝ} (hL : 0 < L) (hm : 0 < m) (K : ℕ) :
    Tendsto (fun N : ℕ => latVar L m N K) atTop (nhds (gffVar (L * m) K)) := by
  have hLm : 0 < L * m := mul_pos hL hm
  have hsum : Tendsto (fun N : ℕ => ∑ p ∈ box2D K, (latTorusEig L m N p)⁻¹) atTop
      (nhds (gffVar (L * m) K)) := by
    unfold gffVar
    exact tendsto_finsetSum _ fun p _ => (tendsto_latTorusEig hL m p).inv₀ (gffEig_pos hLm p).ne'
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop (2 * K + 2)] with N hN
  unfold latVar; rw [latCutoffModes_eq_box2D hN]

/-! ### 4. 2D Riemann Sum Convergence on `unitSquare = [0, 1]²` and Support Embedding -/

private def unitCell (N : ℕ) (x : Fin N × Fin N) : Set (ℝ × ℝ) :=
  Set.Ico ((x.1.1 : ℝ) / (N : ℝ)) (((x.1.1 : ℝ) + 1) / (N : ℝ)) ×ˢ
  Set.Ico ((x.2.1 : ℝ) / (N : ℝ)) (((x.2.1 : ℝ) + 1) / (N : ℝ))

private lemma measurableSet_unitCell (N : ℕ) (x : Fin N × Fin N) : MeasurableSet (unitCell N x) :=
  measurableSet_Ico.prod measurableSet_Ico

private lemma volume_unitCell {N : ℕ} (hN : 1 ≤ N) (x : Fin N × Fin N) :
    volume (unitCell N x) = ENNReal.ofReal (((N : ℝ) ^ 2)⁻¹) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [unitCell, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico]
  have hsub : ∀ k : ℕ, (((k : ℝ) + 1) / (N : ℝ)) - ((k : ℝ) / (N : ℝ)) = (N : ℝ)⁻¹ := fun k => by
    field_simp [hNpos.ne']; ring
  rw [hsub x.1.1, hsub x.2.1, ← ENNReal.ofReal_mul (inv_nonneg.mpr hNpos.le), ← sq, inv_pow]

private lemma unitCell_subset_unitSquare {N : ℕ} (hN : 1 ≤ N) (x : Fin N × Fin N) :
    unitCell N x ⊆ unitSquare := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  intro y hy
  have h1 : (x.1.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast x.1.isLt
  have h2 : (x.2.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast x.2.isLt
  refine ⟨⟨le_trans (by positivity) hy.1.1, hy.1.2.le.trans ((div_le_one hNpos).mpr h1)⟩,
          ⟨le_trans (by positivity) hy.2.1, hy.2.2.le.trans ((div_le_one hNpos).mpr h2)⟩⟩

private lemma pairwiseDisjoint_unitCell {N : ℕ} (hN : 1 ≤ N) :
    Set.PairwiseDisjoint ((Finset.univ : Finset (Fin N × Fin N)) : Set (Fin N × Fin N)) (unitCell N) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  intro x _ y _ hxy
  change Disjoint (unitCell N x) (unitCell N y)
  rw [Set.disjoint_left]; intro p hx hy
  apply hxy; ext
  · have h1 : (x.1.1 : ℝ) < (y.1.1 : ℝ) + 1 :=
      (div_lt_div_iff_of_pos_right hNpos).mp (lt_of_le_of_lt hx.1.1 hy.1.2)
    have h2 : (y.1.1 : ℝ) < (x.1.1 : ℝ) + 1 :=
      (div_lt_div_iff_of_pos_right hNpos).mp (lt_of_le_of_lt hy.1.1 hx.1.2)
    have h1' : x.1.1 < y.1.1 + 1 := by exact_mod_cast h1
    have h2' : y.1.1 < x.1.1 + 1 := by exact_mod_cast h2
    omega
  · have h1 : (x.2.1 : ℝ) < (y.2.1 : ℝ) + 1 :=
      (div_lt_div_iff_of_pos_right hNpos).mp (lt_of_le_of_lt hx.2.1 hy.2.2)
    have h2 : (y.2.1 : ℝ) < (x.2.1 : ℝ) + 1 :=
      (div_lt_div_iff_of_pos_right hNpos).mp (lt_of_le_of_lt hy.2.1 hx.2.2)
    have h1' : x.2.1 < y.2.1 + 1 := by exact_mod_cast h1
    have h2' : y.2.1 < x.2.1 + 1 := by exact_mod_cast h2
    omega

private lemma biUnion_unitCell_eq_Ico {N : ℕ} (hN : 1 ≤ N) :
    ⋃ x ∈ (Finset.univ : Finset (Fin N × Fin N)), unitCell N x =
      Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  ext y; constructor
  · intro hy
    rw [Set.mem_iUnion₂] at hy
    obtain ⟨x, _, hx⟩ := hy
    have h1 : (x.1.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast x.1.isLt
    have h2 : (x.2.1 : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast x.2.isLt
    exact ⟨⟨le_trans (by positivity) hx.1.1, hx.1.2.trans_le ((div_le_one hNpos).mpr h1)⟩,
           ⟨le_trans (by positivity) hx.2.1, hx.2.2.trans_le ((div_le_one hNpos).mpr h2)⟩⟩
  · rintro ⟨⟨hy10, hy11⟩, ⟨hy20, hy21⟩⟩
    have hi1 : ⌊y.1 * (N : ℝ)⌋.toNat < N := by
      have h1 : (⌊y.1 * (N : ℝ)⌋ : ℝ) < (N : ℝ) := (Int.floor_le _).trans_lt (by nlinarith)
      have h2 : ⌊y.1 * (N : ℝ)⌋ < (N : ℤ) := by exact_mod_cast h1
      have h0 : 0 ≤ ⌊y.1 * (N : ℝ)⌋ := Int.floor_nonneg.mpr (by positivity)
      omega
    have hi2 : ⌊y.2 * (N : ℝ)⌋.toNat < N := by
      have h1 : (⌊y.2 * (N : ℝ)⌋ : ℝ) < (N : ℝ) := (Int.floor_le _).trans_lt (by nlinarith)
      have h2 : ⌊y.2 * (N : ℝ)⌋ < (N : ℤ) := by exact_mod_cast h1
      have h0 : 0 ≤ ⌊y.2 * (N : ℝ)⌋ := Int.floor_nonneg.mpr (by positivity)
      omega
    rw [Set.mem_iUnion₂]
    let x₀ : Fin N × Fin N := (⟨⌊y.1 * (N : ℝ)⌋.toNat, hi1⟩, ⟨⌊y.2 * (N : ℝ)⌋.toNat, hi2⟩)
    refine ⟨x₀, Finset.mem_univ x₀, ?_⟩
    have he1 : (x₀.1.1 : ℝ) = (⌊y.1 * (N : ℝ)⌋ : ℝ) := by
      dsimp only [x₀]; exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))
    have he2 : (x₀.2.1 : ℝ) = (⌊y.2 * (N : ℝ)⌋ : ℝ) := by
      dsimp only [x₀]; exact_mod_cast Int.toNat_of_nonneg (Int.floor_nonneg.mpr (by positivity))
    exact ⟨⟨(div_le_iff₀ hNpos).mpr (by rw [he1]; exact Int.floor_le _),
            (lt_div_iff₀ hNpos).mpr (by rw [he1]; exact Int.lt_floor_add_one _)⟩,
           ⟨(div_le_iff₀ hNpos).mpr (by rw [he2]; exact Int.floor_le _),
            (lt_div_iff₀ hNpos).mpr (by rw [he2]; exact Int.lt_floor_add_one _)⟩⟩

private lemma ico_prod_ico_ae_eq_unitSquare :
    (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 : Set (ℝ × ℝ)) =ᵐ[volume] unitSquare := by
  have hsub : Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 ⊆ unitSquare :=
    Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self
  have hdiff : volume (unitSquare \ (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)) = 0 := by
    have hcov : unitSquare \ (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) ⊆
        ({(1 : ℝ)} ×ˢ Set.univ) ∪ (Set.univ ×ˢ {(1 : ℝ)}) := by
      rintro ⟨a, b⟩ ⟨⟨⟨ha0, ha1⟩, ⟨hb0, hb1⟩⟩, hnot⟩
      by_cases ha : a = 1
      · exact Or.inl ⟨ha, trivial⟩
      · right; refine ⟨trivial, ?_⟩
        by_contra hb
        exact hnot ⟨⟨ha0, lt_of_le_of_ne ha1 ha⟩, ⟨hb0, lt_of_le_of_ne hb1 hb⟩⟩
    have hz1 : volume ({(1 : ℝ)} ×ˢ (Set.univ : Set ℝ)) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    have hz2 : volume ((Set.univ : Set ℝ) ×ˢ {(1 : ℝ)}) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
    exact measure_mono_null hcov (measure_union_null hz1 hz2)
  exact MeasureTheory.ae_eq_set.mpr ⟨by rw [Set.sdiff_eq_empty.mpr hsub, measure_empty], hdiff⟩

theorem tendsto_unitSquare_riemann {F : ℝ × ℝ → ℝ} (hF : Continuous F) :
    Tendsto (fun N : ℕ => ((N : ℝ) ^ 2)⁻¹ *
      ∑ x : Fin N × Fin N, F ((x.1.1 : ℝ) / (N : ℝ), (x.2.1 : ℝ) / (N : ℝ)))
      atTop (nhds (∫ y in unitSquare, F y)) := by
  have hcomp : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  have huc : UniformContinuousOn F unitSquare := hcomp.uniformContinuousOn_of_continuous hF.continuousOn
  have hint_unit : IntegrableOn F unitSquare volume := hF.continuousOn.integrableOn_compact hcomp
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hδ_uc⟩ := Metric.uniformContinuousOn_iff.mp huc (ε / 2) (by linarith)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / δ)
  refine ⟨max N₀ 1, fun N hN => ?_⟩
  have hN1 : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN_gt : 1 / δ < (N : ℝ) := hN₀.trans_le (by exact_mod_cast le_trans (le_max_left _ _) hN)
  have hinv_lt : (N : ℝ)⁻¹ < δ := by
    rw [inv_lt_comm₀ hNpos hδ]; rwa [← one_div]
  have hsum_int : ∫ y in unitSquare, F y = ∑ x : Fin N × Fin N, ∫ y in unitCell N x, F y := by
    rw [← setIntegral_congr_set ico_prod_ico_ae_eq_unitSquare, ← biUnion_unitCell_eq_Ico hN1]
    exact integral_biUnion_finset Finset.univ (fun x _ => measurableSet_unitCell N x)
      (pairwiseDisjoint_unitCell hN1) (fun x _ => hint_unit.mono_set (unitCell_subset_unitSquare hN1 x))
  have hcell_val : ∀ x : Fin N × Fin N,
      ((N : ℝ) ^ 2)⁻¹ * F ((x.1.1 : ℝ) / (N : ℝ), (x.2.1 : ℝ) / (N : ℝ)) =
        ∫ _y in unitCell N x, F ((x.1.1 : ℝ) / (N : ℝ), (x.2.1 : ℝ) / (N : ℝ)) := fun x => by
    rw [setIntegral_const, Measure.real_def, volume_unitCell hN1 x,
      ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  rw [Real.dist_eq, Finset.mul_sum, hsum_int, ← Finset.sum_sub_distrib]
  calc |∑ x : Fin N × Fin N, (((N : ℝ) ^ 2)⁻¹ * F ((x.1.1 : ℝ) / (N : ℝ), (x.2.1 : ℝ) / (N : ℝ)) -
          ∫ y in unitCell N x, F y)|
      ≤ ∑ x : Fin N × Fin N, |((N : ℝ) ^ 2)⁻¹ * F ((x.1.1 : ℝ) / (N : ℝ), (x.2.1 : ℝ) / (N : ℝ)) -
          ∫ y in unitCell N x, F y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _x : Fin N × Fin N, ((N : ℝ) ^ 2)⁻¹ * (ε / 2) := by
        refine Finset.sum_le_sum fun x _ => ?_
        have hconst_int : IntegrableOn (fun _ : ℝ × ℝ => F ((x.1.1 : ℝ) / (N : ℝ), (x.2.1 : ℝ) / (N : ℝ)))
            (unitCell N x) volume :=
          integrableOn_const (by rw [volume_unitCell hN1 x]; exact ENNReal.ofReal_ne_top)
        have hcell_int : IntegrableOn F (unitCell N x) volume :=
          hint_unit.mono_set (unitCell_subset_unitSquare hN1 x)
        rw [hcell_val x, ← integral_sub hconst_int hcell_int]
        calc |∫ y in unitCell N x, (F ((x.1.1 : ℝ) / (N : ℝ), (x.2.1 : ℝ) / (N : ℝ)) - F y)|
            ≤ ∫ y in unitCell N x, |F ((x.1.1 : ℝ) / (N : ℝ), (x.2.1 : ℝ) / (N : ℝ)) - F y| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ _y in unitCell N x, (ε / 2) := by
              refine setIntegral_mono_on (hconst_int.sub hcell_int).abs
                (integrableOn_const (by rw [volume_unitCell hN1 x]; exact ENNReal.ofReal_ne_top))
                (measurableSet_unitCell N x) fun y hy => ?_
              have hx_mem : ((x.1.1 : ℝ) / (N : ℝ), (x.2.1 : ℝ) / (N : ℝ)) ∈ unitSquare := by
                have h1 : (x.1.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast x.1.isLt.le
                have h2 : (x.2.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast x.2.isLt.le
                exact ⟨⟨by positivity, (div_le_one hNpos).mpr h1⟩, ⟨by positivity, (div_le_one hNpos).mpr h2⟩⟩
              have hdist : dist ((x.1.1 : ℝ) / (N : ℝ), (x.2.1 : ℝ) / (N : ℝ)) y < δ := by
                rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
                have hd1 : |(x.1.1 : ℝ) / (N : ℝ) - y.1| < (N : ℝ)⁻¹ := by
                  rw [abs_of_nonpos (sub_nonpos.mpr hy.1.1), neg_sub]
                  have : y.1 < (x.1.1 : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ := by
                    simpa [add_div, one_div] using hy.1.2
                  linarith
                have hd2 : |(x.2.1 : ℝ) / (N : ℝ) - y.2| < (N : ℝ)⁻¹ := by
                  rw [abs_of_nonpos (sub_nonpos.mpr hy.2.1), neg_sub]
                  have : y.2 < (x.2.1 : ℝ) / (N : ℝ) + (N : ℝ)⁻¹ := by
                    simpa [add_div, one_div] using hy.2.2
                  linarith
                exact (max_lt hd1 hd2).trans hinv_lt
              exact (Real.dist_eq _ _ ▸ hδ_uc _ hx_mem y (unitCell_subset_unitSquare hN1 x hy) hdist).le
          _ = ((N : ℝ) ^ 2)⁻¹ * (ε / 2) := by
              rw [setIntegral_const, Measure.real_def, volume_unitCell hN1 x,
                ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_mul, ← sq, ← mul_assoc, mul_inv_cancel₀ (by positivity : (N : ℝ) ^ 2 ≠ 0), one_mul]
    _ < ε := by linarith

/-- For a test function `f` supported in `(0, L_T / 2)²`, its periodic torus embedding `torusEmbed`
coincides identically on `unitSquare` with the globally continuous rescaling `y ↦ f(L_T y₁, L_T y₂)`. -/
theorem torusEmbed_eq_scale_on_unitSquare (k : ℕ) (f : TestFnR2)
    (hf : ∀ x : ℝ × ℝ, x ∉ Set.Ioo (0 : ℝ) (((2 ^ k : ℕ) : ℝ) / 2) ×ˢ Set.Ioo (0 : ℝ) (((2 ^ k : ℕ) : ℝ) / 2) →
      f.toFun x = 0)
    {y : ℝ × ℝ} (hy : y ∈ unitSquare) :
    torusEmbed (2 ^ k) f.toFun y = f.toFun (((2 ^ k : ℕ) : ℝ) * y.1, ((2 ^ k : ℕ) : ℝ) * y.2) := by
  set L_T : ℝ := ((2 ^ k : ℕ) : ℝ)
  have hLT : 0 < L_T := by positivity
  unfold torusEmbed
  by_cases h1 : y.1 ≤ 1 / 2
  · by_cases h2 : y.2 ≤ 1 / 2
    · rw [if_pos h1, if_pos h2]
    · push Not at h2
      rw [if_pos h1, if_neg (not_le.mpr h2)]
      have hL : f.toFun (L_T * y.1, L_T * (y.2 - 1)) = 0 := hf _ fun hm => by
        have := hm.2.1; nlinarith [hy.2.2]
      have hR : f.toFun (L_T * y.1, L_T * y.2) = 0 := hf _ fun hm => by
        have := hm.2.2; nlinarith
      rw [hL, hR]
  · push Not at h1
    rw [if_neg (not_le.mpr h1)]
    have hL : f.toFun (L_T * (y.1 - 1), if y.2 ≤ 1 / 2 then L_T * y.2 else L_T * (y.2 - 1)) = 0 :=
      hf _ fun hm => by have := hm.1.1; nlinarith [hy.1.2]
    have hR : f.toFun (L_T * y.1, L_T * y.2) = 0 := hf _ fun hm => by
      have := hm.1.2; nlinarith
    rw [hL, hR]

end

end SymmetryPhysics.QFT2D.Phi42D
