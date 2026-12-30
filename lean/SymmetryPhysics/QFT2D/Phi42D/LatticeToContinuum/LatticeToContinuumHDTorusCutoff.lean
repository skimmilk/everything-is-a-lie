/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDTorusBase

/-!
# Fixed-Cutoff `L²` Torus Convergence and Mode-Polynomial Pullbacks

Provides the fixed-cutoff `L²(gffMeasure 1)` convergence of smeared lattice Wick powers to
continuum torus Wick powers (`tendsto_latWickSmeared_sub_cont_L2`) and mode-polynomial
representations of linear lattice–continuum differences:

1. **Polynomial growth and pointwise convergence (`tendsto_latWickSmeared_sub_cont_L2`):**
   proves that for fixed UV cutoff `K`, order `d : ℕ`, and continuous `G : ℝ × ℝ → ℝ`,
   `latWickSmeared L m (N r) K d g_r → L² * wickSmeared (L * m) K d G ∘ gffRescale (L * m)`
   in `L²(gffMeasure 1)` via dominated convergence and 2D Riemann-sum convergence.
2. **Mode-polynomial pullbacks (`isModePoly_wickSmeared_rescale_one`,
   `isModePoly_lat_sub_cont_one`):** realizes `L² * wickSmeared (L * m) K 1 G ∘ gffRescale (L * m)`
   and its difference with `latWickSmeared L m N N 1 g` as degree-`≤ 1` mode polynomials on
   `latFreq2D N`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-! ### 1. Polynomial Growth, Domination Helpers, and Fixed-Cutoff `L²` Convergence -/

private lemma wickPoly_abs_le_poly (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ v t : ℝ, |wickPoly d v t| ≤ C * (1 + |v| + |t|) ^ d := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    match d with
    | 0 => exact ⟨1, zero_le_one, fun _ _ => by simp [wickPoly]⟩
    | 1 => exact ⟨1, zero_le_one, fun v t => by simp only [wickPoly, pow_one, one_mul]; linarith [abs_nonneg v]⟩
    | r + 2 =>
      obtain ⟨C1, hC1, hb1⟩ := ih (r + 1) (by omega)
      obtain ⟨C2, hC2, hb2⟩ := ih r (by omega)
      refine ⟨C1 + ((r + 1 : ℕ) : ℝ) * C2, by positivity, fun v t => ?_⟩
      simp only [wickPoly]
      set S : ℝ := 1 + |v| + |t|
      have hS1 : 1 ≤ S := by dsimp only [S]; linarith [abs_nonneg v, abs_nonneg t]
      have htS : |t| ≤ S := by dsimp only [S]; linarith [abs_nonneg v]
      have hvS : |v| ≤ S ^ 2 := by
        have hv1 : |v| ≤ S := by dsimp only [S]; linarith [abs_nonneg t]
        exact hv1.trans (le_self_pow₀ hS1 (by norm_num))
      have h1 : |t * wickPoly (r + 1) v t| ≤ C1 * S ^ (r + 2) := by
        rw [abs_mul]
        calc |t| * |wickPoly (r + 1) v t| ≤ S * (C1 * S ^ (r + 1)) :=
              mul_le_mul htS (hb1 v t) (abs_nonneg _) (by linarith)
          _ = C1 * S ^ (r + 2) := by rw [pow_succ]; ring
      have h2 : |((r + 1 : ℕ) : ℝ) * v * wickPoly r v t| ≤ ((r + 1 : ℕ) : ℝ) * C2 * S ^ (r + 2) := by
        rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
        calc ((r + 1 : ℕ) : ℝ) * |v| * |wickPoly r v t|
            ≤ ((r + 1 : ℕ) : ℝ) * S ^ 2 * (C2 * S ^ r) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hvS (Nat.cast_nonneg _)) (hb2 v t) (abs_nonneg _) (by positivity)
          _ = ((r + 1 : ℕ) : ℝ) * C2 * S ^ (r + 2) := by rw [pow_add]; ring
      exact (abs_sub _ _).trans ((add_le_add h1 h2).trans_eq (by ring))

private lemma integrable_gff1_one_add_sum_abs_pow (K q : ℕ) :
    Integrable (fun ω : GFFSample => (1 + ∑ p ∈ box2D K, |ω p|) ^ q) (gffMeasure 1 zero_lt_one) := by
  have hsum : ∀ r : ℝ≥0∞, r ≠ ∞ →
      MemLp (fun ω : GFFSample => 1 + ∑ p ∈ box2D K, |ω p|) r (gffMeasure 1 zero_lt_one) := fun r hr => by
    refine (memLp_const (1 : ℝ)).add ?_
    exact (memLp_finsetSum' (f := fun p (ω : GFFSample) => |ω p|) (box2D K)
      fun p _ => (memLp_gff_eval 1 zero_lt_one p r hr).abs).ae_eq
      (Eventually.of_forall fun ω => by simp [Finset.sum_apply])
  exact memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all hsum q 1 (by simp))

private lemma abs_latFieldCutoff_le_box {L m : ℝ} {N K : ℕ} (hNK : 2 * K + 2 ≤ N)
    {cBound : ℤ × ℤ → ℝ} (hc : ∀ p ∈ box2D K, |latModeCoeff L m N p| ≤ cBound p)
    (ω : GFFSample) (x : Fin N × Fin N) :
    |latFieldCutoff L m N K ω x| ≤
      ((∑ p ∈ box2D K, cBound p) * Real.sqrt 2) * (1 + ∑ q ∈ box2D K, |ω q|) := by
  unfold latFieldCutoff; rw [latCutoffModes_eq_box2D hNK]
  set Z : ℝ := 1 + ∑ q ∈ box2D K, |ω q|
  calc |∑ p ∈ box2D K, latModeCoeff L m N p * latBasis N p x * ω p|
      ≤ ∑ p ∈ box2D K, |latModeCoeff L m N p * latBasis N p x * ω p| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ box2D K, (cBound p * Real.sqrt 2) * Z := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [abs_mul, abs_mul]
        have hω : |ω p| ≤ Z := by
          have := Finset.single_le_sum (f := fun q => |ω q|) (fun _ _ => abs_nonneg _) hp
          dsimp only [Z]; linarith
        have hcb0 : 0 ≤ cBound p := (abs_nonneg _).trans (hc p hp)
        exact mul_le_mul (mul_le_mul (hc p hp) (abs_latBasis_le N p x) (abs_nonneg _) hcb0)
          hω (abs_nonneg _) (by positivity)
    _ = ((∑ p ∈ box2D K, cBound p) * Real.sqrt 2) * Z := by rw [← Finset.sum_mul, ← Finset.sum_mul]

private lemma abs_gffCutoff_rescale_le_box (m' : ℝ) (K : ℕ)
    {cBound : ℤ × ℤ → ℝ} (hc : ∀ p ∈ box2D K, |Real.sqrt (gffEig 1 p) / Real.sqrt (gffEig m' p)| ≤ cBound p)
    (ω : GFFSample) (y : ℝ × ℝ) :
    |gffCutoff K (gffRescale m' ω) y| ≤
      ((∑ p ∈ box2D K, cBound p) * Real.sqrt 2) * (1 + ∑ q ∈ box2D K, |ω q|) := by
  unfold gffCutoff gffRescale
  set Z : ℝ := 1 + ∑ q ∈ box2D K, |ω q|
  calc |∑ p ∈ box2D K, (Real.sqrt (gffEig 1 p) / Real.sqrt (gffEig m' p)) * ω p * fourierBasis2D p y|
      ≤ ∑ p ∈ box2D K, |(Real.sqrt (gffEig 1 p) / Real.sqrt (gffEig m' p)) * ω p * fourierBasis2D p y| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ p ∈ box2D K, (cBound p * Real.sqrt 2) * Z := by
        refine Finset.sum_le_sum fun p hp => ?_
        rw [abs_mul, abs_mul]
        have hω : |ω p| ≤ Z := by
          have := Finset.single_le_sum (f := fun q => |ω q|) (fun _ _ => abs_nonneg _) hp
          dsimp only [Z]; linarith
        have hcb0 : 0 ≤ cBound p := (abs_nonneg _).trans (hc p hp)
        calc |Real.sqrt (gffEig 1 p) / Real.sqrt (gffEig m' p)| * |ω p| * |fourierBasis2D p y|
            = |Real.sqrt (gffEig 1 p) / Real.sqrt (gffEig m' p)| * |fourierBasis2D p y| * |ω p| := by ring
          _ ≤ (cBound p * Real.sqrt 2) * Z :=
              mul_le_mul (mul_le_mul (hc p hp) (abs_fourierBasis2D_le p y) (abs_nonneg _) hcb0)
                hω (abs_nonneg _) (by positivity)
    _ = ((∑ p ∈ box2D K, cBound p) * Real.sqrt 2) * Z := by rw [← Finset.sum_mul, ← Finset.sum_mul]

private lemma gridPt_mem_unitSquare {N : ℕ} (hN : 1 ≤ N) (x : Fin N × Fin N) :
    ((x.1.1 : ℝ) / (N : ℝ), (x.2.1 : ℝ) / (N : ℝ)) ∈ unitSquare := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have h1 : (x.1.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast x.1.isLt.le
  have h2 : (x.2.1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast x.2.isLt.le
  exact ⟨⟨by positivity, (div_le_one hNpos).mpr h1⟩, ⟨by positivity, (div_le_one hNpos).mpr h2⟩⟩

private lemma abs_latWickSmeared_le_poly {L m : ℝ} {N K d : ℕ} (hNK : 2 * K + 2 ≤ N)
    {G : ℝ × ℝ → ℝ} {MG Cw VMax cMax : ℝ} (_hMG : 0 ≤ MG) (hCw0 : 0 ≤ Cw) (hVMax : 0 ≤ VMax)
    (hcMax : 0 ≤ cMax) (hG_bd : ∀ y ∈ unitSquare, |G y| ≤ MG)
    (hCw : ∀ v t : ℝ, |wickPoly d v t| ≤ Cw * (1 + |v| + |t|) ^ d)
    (hVbd : |latVar L m N K| ≤ VMax)
    {ω : GFFSample} (hphi : ∀ x : Fin N × Fin N, |latFieldCutoff L m N K ω x| ≤ cMax * (1 + ∑ q ∈ box2D K, |ω q|)) :
    |latWickSmeared L m N K d (fun x => G ((x.1.1 : ℝ) / (N : ℝ), (x.2.1 : ℝ) / (N : ℝ))) ω| ≤
      L ^ 2 * MG * Cw * (1 + VMax + cMax) ^ d * (1 + ∑ q ∈ box2D K, |ω q|) ^ d := by
  have hN1 : 1 ≤ N := by omega
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  set Z : ℝ := 1 + ∑ q ∈ box2D K, |ω q|
  have hZ1 : 1 ≤ Z := by dsimp only [Z]; linarith [Finset.sum_nonneg fun q (_ : q ∈ box2D K) => abs_nonneg (ω q)]
  have hsp : (latSpacing L N) ^ 2 = L ^ 2 * ((N : ℝ) ^ 2)⁻¹ := by unfold latSpacing; field_simp [hNpos.ne']
  unfold latWickSmeared
  rw [hsp, abs_mul, abs_of_nonneg (by positivity)]
  have hpt : ∀ x : Fin N × Fin N,
      |wickPoly d (latVar L m N K) (latFieldCutoff L m N K ω x) *
        G ((x.1.1 : ℝ) / (N : ℝ), (x.2.1 : ℝ) / (N : ℝ))| ≤
        MG * Cw * (1 + VMax + cMax) ^ d * Z ^ d := fun x => by
    have hS : 1 + |latVar L m N K| + |latFieldCutoff L m N K ω x| ≤ (1 + VMax + cMax) * Z := by
      nlinarith [hVbd, hphi x, hZ1, hVMax, hcMax]
    rw [abs_mul]
    calc |wickPoly d (latVar L m N K) (latFieldCutoff L m N K ω x)| *
          |G ((x.1.1 : ℝ) / (N : ℝ), (x.2.1 : ℝ) / (N : ℝ))|
        ≤ (Cw * ((1 + VMax + cMax) * Z) ^ d) * MG :=
          mul_le_mul ((hCw _ _).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hS d) hCw0)) (hG_bd _ (gridPt_mem_unitSquare hN1 x))
            (abs_nonneg _) (by positivity)
      _ = MG * Cw * (1 + VMax + cMax) ^ d * Z ^ d := by rw [mul_pow]; ring
  calc L ^ 2 * ((N : ℝ) ^ 2)⁻¹ * |∑ x : Fin N × Fin N,
        wickPoly d (latVar L m N K) (latFieldCutoff L m N K ω x) *
          G ((x.1.1 : ℝ) / (N : ℝ), (x.2.1 : ℝ) / (N : ℝ))|
      ≤ L ^ 2 * ((N : ℝ) ^ 2)⁻¹ * ∑ _x : Fin N × Fin N, (MG * Cw * (1 + VMax + cMax) ^ d * Z ^ d) :=
        mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => hpt x))
          (by positivity)
    _ = L ^ 2 * MG * Cw * (1 + VMax + cMax) ^ d * Z ^ d := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_mul, ← sq]
        field_simp [hNpos.ne']

private lemma abs_wickSmeared_rescale_le_poly {L m : ℝ}
    (K d : ℕ) {G : ℝ × ℝ → ℝ} (hG : Continuous G) {MG Cw VMax cMax : ℝ}
    (_hMG : 0 ≤ MG) (hCw0 : 0 ≤ Cw) (hVMax : 0 ≤ VMax) (hcMax : 0 ≤ cMax)
    (hG_bd : ∀ y ∈ unitSquare, |G y| ≤ MG)
    (hCw : ∀ v t : ℝ, |wickPoly d v t| ≤ Cw * (1 + |v| + |t|) ^ d)
    (hVbd : |gffVar (L * m) K| ≤ VMax)
    {ω : GFFSample} (hphi : ∀ y ∈ unitSquare, |gffCutoff K (gffRescale (L * m) ω) y| ≤ cMax * (1 + ∑ q ∈ box2D K, |ω q|)) :
    |L ^ 2 * wickSmeared (L * m) K d G (gffRescale (L * m) ω)| ≤
      L ^ 2 * MG * Cw * (1 + VMax + cMax) ^ d * (1 + ∑ q ∈ box2D K, |ω q|) ^ d := by
  have hcomp : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  set Z : ℝ := 1 + ∑ q ∈ box2D K, |ω q|
  have hZ1 : 1 ≤ Z := by dsimp only [Z]; linarith [Finset.sum_nonneg fun q (_ : q ∈ box2D K) => abs_nonneg (ω q)]
  have hcont_int : Continuous fun y => wickPoly d (gffVar (L * m) K) (gffCutoff K (gffRescale (L * m) ω) y) * G y :=
    ((continuous_wickPoly d _).comp (continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_fourierBasis2D _))).mul hG
  have hpt : ∀ y ∈ unitSquare,
      |wickPoly d (gffVar (L * m) K) (gffCutoff K (gffRescale (L * m) ω) y) * G y| ≤
        MG * Cw * (1 + VMax + cMax) ^ d * Z ^ d := fun y hy => by
    have hS : 1 + |gffVar (L * m) K| + |gffCutoff K (gffRescale (L * m) ω) y| ≤ (1 + VMax + cMax) * Z := by
      nlinarith [hVbd, hphi y hy, hZ1, hVMax, hcMax]
    rw [abs_mul]
    calc |wickPoly d (gffVar (L * m) K) (gffCutoff K (gffRescale (L * m) ω) y)| * |G y|
        ≤ (Cw * ((1 + VMax + cMax) * Z) ^ d) * MG :=
          mul_le_mul ((hCw _ _).trans (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by positivity) hS d) hCw0)) (hG_bd y hy) (abs_nonneg _) (by positivity)
      _ = MG * Cw * (1 + VMax + cMax) ^ d * Z ^ d := by rw [mul_pow]; ring
  rw [abs_mul, abs_of_nonneg (sq_nonneg L)]
  unfold wickSmeared
  have hbound : |∫ y in unitSquare, wickPoly d (gffVar (L * m) K) (gffCutoff K (gffRescale (L * m) ω) y) * G y| ≤
      MG * Cw * (1 + VMax + cMax) ^ d * Z ^ d :=
    calc |∫ y in unitSquare, wickPoly d (gffVar (L * m) K) (gffCutoff K (gffRescale (L * m) ω) y) * G y|
        ≤ ∫ y in unitSquare, |wickPoly d (gffVar (L * m) K) (gffCutoff K (gffRescale (L * m) ω) y) * G y| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _y in unitSquare, (MG * Cw * (1 + VMax + cMax) ^ d * Z ^ d) :=
          setIntegral_mono_on (hcont_int.continuousOn.integrableOn_compact hcomp).abs
            (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top))
            measurableSet_unitSquare hpt
      _ = MG * Cw * (1 + VMax + cMax) ^ d * Z ^ d := by
          rw [setIntegral_const, Measure.real_def, volume_unitSquare]; simp
  exact (mul_le_mul_of_nonneg_left hbound (sq_nonneg L)).trans_eq (by ring)

private lemma tendsto_latWickSmeared_pointwise {L m : ℝ} (hL : 0 < L) (hm : 0 < m)
    (K d : ℕ) {G : ℝ × ℝ → ℝ} (hG : Continuous G) {N : ℕ → ℕ} (hNtop : Tendsto N atTop atTop)
    (ω : GFFSample) :
    Tendsto (fun r => latWickSmeared L m (N r) K d
        (fun x => G ((x.1.1 : ℝ) / (N r : ℝ), (x.2.1 : ℝ) / (N r : ℝ))) ω)
      atTop (nhds (L ^ 2 * wickSmeared (L * m) K d G (gffRescale (L * m) ω))) := by
  have hLm : 0 < L * m := mul_pos hL hm
  have hcomp : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M_G, hMG_bd⟩ := hcomp.exists_bound_of_continuousOn hG.continuousOn
  set MG : ℝ := max M_G 0
  have hMG0 : 0 ≤ MG := le_max_right _ _
  have hG_bd : ∀ y ∈ unitSquare, |G y| ≤ MG := fun y hy =>
    (by simpa [Real.norm_eq_abs] using hMG_bd y hy : |G y| ≤ M_G).trans (le_max_left _ _)
  let cInf : ℤ × ℤ → ℝ := fun p => Real.sqrt (gffEig 1 p) / Real.sqrt (gffEig (L * m) p)
  let VMax : ℝ := gffVar (L * m) K + 1
  let cBound : ℤ × ℤ → ℝ := fun p => |cInf p| + 1
  let Rω : ℝ := ((∑ p ∈ box2D K, cBound p) * Real.sqrt 2) * (1 + ∑ q ∈ box2D K, |ω q|)
  have hgff_nn : 0 ≤ gffVar (L * m) K := Finset.sum_nonneg fun p _ => inv_nonneg.mpr (gffEig_pos hLm p).le
  let F_cont : ℝ × ℝ → ℝ := fun y => wickPoly d (gffVar (L * m) K) (gffCutoff K (gffRescale (L * m) ω) y) * G y
  have hFc_cont : Continuous F_cont :=
    ((continuous_wickPoly d _).comp (continuous_finsetSum _ fun _ _ => continuous_const.mul (continuous_fourierBasis2D _))).mul hG
  have hriem : Tendsto (fun r => L ^ 2 * (((N r : ℝ) ^ 2)⁻¹ * ∑ x : Fin (N r) × Fin (N r),
      F_cont ((x.1.1 : ℝ) / (N r : ℝ), (x.2.1 : ℝ) / (N r : ℝ))))
      atTop (nhds (L ^ 2 * wickSmeared (L * m) K d G (gffRescale (L * m) ω))) :=
    ((tendsto_unitSquare_riemann hFc_cont).comp hNtop).const_mul (L ^ 2)
  have hdiff_zero : Tendsto (fun r => latWickSmeared L m (N r) K d
        (fun x => G ((x.1.1 : ℝ) / (N r : ℝ), (x.2.1 : ℝ) / (N r : ℝ))) ω -
        L ^ 2 * (((N r : ℝ) ^ 2)⁻¹ * ∑ x : Fin (N r) × Fin (N r),
          F_cont ((x.1.1 : ℝ) / (N r : ℝ), (x.2.1 : ℝ) / (N r : ℝ)))) atTop (nhds 0) := by
    have hbox : IsCompact (Set.Icc (-VMax) VMax ×ˢ Set.Icc (-Rω) Rω) := isCompact_Icc.prod isCompact_Icc
    have hucW := hbox.uniformContinuousOn_of_continuous (continuous_wickPoly_twoArg d).continuousOn
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨η, hη, hη_uc⟩ := Metric.uniformContinuousOn_iff.mp hucW
      (ε / (L ^ 2 * (MG + 1))) (div_pos hε (by positivity))
    have hZpos : 0 < 1 + ∑ q ∈ box2D K, |ω q| := by
      linarith [Finset.sum_nonneg fun q (_ : q ∈ box2D K) => abs_nonneg (ω q)]
    have hev1 := hNtop.eventually (eventually_ge_atTop (2 * K + 2))
    have hev2 := ((tendsto_latVar hL hm K).comp hNtop).eventually (Metric.ball_mem_nhds _ (lt_min hη zero_lt_one))
    have hev3 : ∀ᶠ r in atTop, ∀ p ∈ box2D K,
        |latModeCoeff L m (N r) p - cInf p| <
          min 1 (η / ((Real.sqrt 2 * (1 + ∑ q ∈ box2D K, |ω q|)) * ((box2D K).card + 1))) :=
      (Filter.eventually_all_finset (box2D K)).mpr fun p _ =>
        ((tendsto_latModeCoeff hL hm p).comp hNtop).eventually
          (Metric.ball_mem_nhds _ (lt_min zero_lt_one (div_pos hη (by positivity))))
    obtain ⟨r₁, hr₁⟩ := Filter.eventually_atTop.mp (hev1.and (hev2.and hev3))
    refine ⟨r₁, fun r hr => ?_⟩
    obtain ⟨hNK, hv_ball, hc_ball⟩ := hr₁ r hr
    have hN1 : 1 ≤ N r := by omega
    have hNpos : (0 : ℝ) < (N r : ℝ) := Nat.cast_pos.mpr hN1
    dsimp only [Function.comp_apply] at hv_ball
    rw [Real.dist_eq] at hv_ball
    have hv_lt_eta : |latVar L m (N r) K - gffVar (L * m) K| < η := lt_of_lt_of_le hv_ball (min_le_left _ _)
    have hv_bd : |latVar L m (N r) K| ≤ VMax := by
      rw [abs_of_nonneg (latVar_nonneg hL hm (N r) K)]
      have h1 : |latVar L m (N r) K - gffVar (L * m) K| < 1 := lt_of_lt_of_le hv_ball (min_le_right _ _)
      dsimp only [VMax]; linarith [(abs_lt.mp h1).2]
    have hc_bd : ∀ p ∈ box2D K, |latModeCoeff L m (N r) p| ≤ cBound p := fun p hp => by
      have h1 : |latModeCoeff L m (N r) p - cInf p| < 1 := lt_of_lt_of_le (hc_ball p hp) (min_le_left _ _)
      have htri := abs_sub_abs_le_abs_sub (latModeCoeff L m (N r) p) (cInf p)
      dsimp only [cBound]; linarith
    have hc_eta : ∀ p ∈ box2D K, |latModeCoeff L m (N r) p - cInf p| <
        η / ((Real.sqrt 2 * (1 + ∑ q ∈ box2D K, |ω q|)) * ((box2D K).card + 1)) := fun p hp =>
      lt_of_lt_of_le (hc_ball p hp) (min_le_right _ _)
    have hsp : (latSpacing L (N r)) ^ 2 = L ^ 2 * ((N r : ℝ) ^ 2)⁻¹ := by
      unfold latSpacing; field_simp [hNpos.ne']
    rw [Real.dist_eq, sub_zero]
    unfold latWickSmeared
    rw [hsp, mul_assoc, ← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib,
      abs_mul, abs_of_nonneg (sq_nonneg L), abs_mul, abs_of_nonneg (inv_nonneg.mpr (sq_nonneg _))]
    have hpt : ∀ x : Fin (N r) × Fin (N r),
        |wickPoly d (latVar L m (N r) K) (latFieldCutoff L m (N r) K ω x) *
            G ((x.1.1 : ℝ) / (N r : ℝ), (x.2.1 : ℝ) / (N r : ℝ)) -
          F_cont ((x.1.1 : ℝ) / (N r : ℝ), (x.2.1 : ℝ) / (N r : ℝ))| ≤
          MG * (ε / (L ^ 2 * (MG + 1))) := fun x => by
      set y : ℝ × ℝ := ((x.1.1 : ℝ) / (N r : ℝ), (x.2.1 : ℝ) / (N r : ℝ))
      have hphi_diff : |latFieldCutoff L m (N r) K ω x - gffCutoff K (gffRescale (L * m) ω) y| < η := by
        unfold latFieldCutoff gffCutoff gffRescale
        rw [latCutoffModes_eq_box2D hNK, ← Finset.sum_sub_distrib]
        have hterm : ∀ p ∈ box2D K,
            latModeCoeff L m (N r) p * latBasis (N r) p x * ω p -
              cInf p * ω p * fourierBasis2D p y =
            (latModeCoeff L m (N r) p - cInf p) * fourierBasis2D p y * ω p := fun p hp => by
          rw [latBasis_eq_fourierBasis2D hNK hp x]; ring
        rw [Finset.sum_congr rfl hterm]
        calc |∑ p ∈ box2D K, (latModeCoeff L m (N r) p - cInf p) * fourierBasis2D p y * ω p|
            ≤ ∑ p ∈ box2D K, |(latModeCoeff L m (N r) p - cInf p) * fourierBasis2D p y * ω p| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _p ∈ box2D K, (η / ((box2D K).card + 1)) := by
              refine Finset.sum_le_sum fun p hp => ?_
              rw [abs_mul, abs_mul]
              have hωle : |ω p| ≤ 1 + ∑ q ∈ box2D K, |ω q| := by
                have := Finset.single_le_sum (f := fun q => |ω q|) (fun _ _ => abs_nonneg _) hp
                linarith
              calc |latModeCoeff L m (N r) p - cInf p| * |fourierBasis2D p y| * |ω p|
                  ≤ (η / ((Real.sqrt 2 * (1 + ∑ q ∈ box2D K, |ω q|)) * ((box2D K).card + 1))) *
                      Real.sqrt 2 * (1 + ∑ q ∈ box2D K, |ω q|) :=
                    mul_le_mul (mul_le_mul (hc_eta p hp).le (abs_fourierBasis2D_le p y) (abs_nonneg _) (by positivity))
                      hωle (abs_nonneg _) (by positivity)
                _ = η / ((box2D K).card + 1) := by
                    have hpos1 : (0 : ℝ) < Real.sqrt 2 * (1 + ∑ q ∈ box2D K, |ω q|) := by positivity
                    field_simp [hpos1.ne']
          _ = ((box2D K).card : ℝ) * (η / ((box2D K).card + 1)) := by rw [Finset.sum_const, nsmul_eq_mul]
          _ < η := by
              rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < ((box2D K).card : ℝ) + 1)]
              nlinarith
      have hp1 : (latVar L m (N r) K, latFieldCutoff L m (N r) K ω x) ∈
          Set.Icc (-VMax) VMax ×ˢ Set.Icc (-Rω) Rω :=
        ⟨abs_le.mp hv_bd, abs_le.mp (abs_latFieldCutoff_le_box hNK hc_bd ω x)⟩
      have hp2 : (gffVar (L * m) K, gffCutoff K (gffRescale (L * m) ω) y) ∈
          Set.Icc (-VMax) VMax ×ˢ Set.Icc (-Rω) Rω :=
        ⟨abs_le.mp (by rw [abs_of_nonneg hgff_nn]; dsimp only [VMax]; linarith),
         abs_le.mp (abs_gffCutoff_rescale_le_box (L * m) K (fun p _ => by dsimp only [cBound, cInf]; linarith) ω y)⟩
      have hdist : dist (latVar L m (N r) K, latFieldCutoff L m (N r) K ω x)
          (gffVar (L * m) K, gffCutoff K (gffRescale (L * m) ω) y) < η := by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]; exact max_lt hv_lt_eta hphi_diff
      have hW := hη_uc _ hp1 _ hp2 hdist
      rw [Real.dist_eq] at hW
      dsimp only [F_cont]; rw [← sub_mul, abs_mul, mul_comm MG]
      exact mul_le_mul hW.le (hG_bd y (gridPt_mem_unitSquare hN1 x)) (abs_nonneg _) (by positivity)
    calc L ^ 2 * (((N r : ℝ) ^ 2)⁻¹ * |∑ x : Fin (N r) × Fin (N r),
          (wickPoly d (latVar L m (N r) K) (latFieldCutoff L m (N r) K ω x) *
              G ((x.1.1 : ℝ) / (N r : ℝ), (x.2.1 : ℝ) / (N r : ℝ)) -
            F_cont ((x.1.1 : ℝ) / (N r : ℝ), (x.2.1 : ℝ) / (N r : ℝ)))|)
        ≤ L ^ 2 * (((N r : ℝ) ^ 2)⁻¹ * ∑ _x : Fin (N r) × Fin (N r), (MG * (ε / (L ^ 2 * (MG + 1))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => hpt x)) (by positivity))
            (sq_nonneg L)
      _ = (MG / (MG + 1)) * ε := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul,
            Nat.cast_mul, ← sq]
          field_simp [hNpos.ne', hL.ne', (by linarith : MG + 1 ≠ 0)]
      _ < ε := by
          have hlt1 : MG / (MG + 1) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
          nlinarith
  have hcomb := hdiff_zero.add hriem
  rw [zero_add] at hcomb
  exact hcomb.congr fun r => by ring

/-- **Fixed-Cutoff `L²(gffMeasure 1)` Convergence of Lattice to Continuum Torus Smeared Wick Powers:**
for any `L > 0`, `m > 0`, `K d : ℕ`, continuous `G : ℝ × ℝ → ℝ`, and `N r → ∞`,
`latWickSmeared L m (N r) K d g_r → L² * wickSmeared (L * m) K d G ∘ gffRescale (L * m)` in `L²`. -/
theorem tendsto_latWickSmeared_sub_cont_L2 {L m : ℝ} (hL : 0 < L) (hm : 0 < m)
    (K d : ℕ) {G : ℝ × ℝ → ℝ} (hG : Continuous G) {N : ℕ → ℕ} (hNtop : Tendsto N atTop atTop) :
    Tendsto (fun r => ∫ ω, (latWickSmeared L m (N r) K d
        (fun x => G ((x.1.1 : ℝ) / (N r : ℝ), (x.2.1 : ℝ) / (N r : ℝ))) ω -
        L ^ 2 * wickSmeared (L * m) K d G (gffRescale (L * m) ω)) ^ 2 ∂gffMeasure 1 zero_lt_one)
      atTop (nhds 0) := by
  have hLm : 0 < L * m := mul_pos hL hm
  have hcomp : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M_G, hMG_bd⟩ := hcomp.exists_bound_of_continuousOn hG.continuousOn
  set MG : ℝ := max M_G 0
  have hMG0 : 0 ≤ MG := le_max_right _ _
  have hG_bd : ∀ y ∈ unitSquare, |G y| ≤ MG := fun y hy =>
    (by simpa [Real.norm_eq_abs] using hMG_bd y hy : |G y| ≤ M_G).trans (le_max_left _ _)
  obtain ⟨Cw, hCw0, hCw⟩ := wickPoly_abs_le_poly d
  let cInf : ℤ × ℤ → ℝ := fun p => Real.sqrt (gffEig 1 p) / Real.sqrt (gffEig (L * m) p)
  let cBound : ℤ × ℤ → ℝ := fun p => |cInf p| + 1
  let cMax : ℝ := (∑ p ∈ box2D K, cBound p) * Real.sqrt 2
  let VMax : ℝ := gffVar (L * m) K + 1
  have hgff_nn : 0 ≤ gffVar (L * m) K := Finset.sum_nonneg fun p _ => inv_nonneg.mpr (gffEig_pos hLm p).le
  have hVMax0 : 0 ≤ VMax := add_nonneg hgff_nn zero_le_one
  have hcMax0 : 0 ≤ cMax := mul_nonneg (Finset.sum_nonneg fun p _ => by dsimp only [cBound]; positivity) (Real.sqrt_nonneg 2)
  have hev_all : ∀ᶠ r in atTop, 2 * K + 2 ≤ N r ∧
      |latVar L m (N r) K| ≤ VMax ∧ ∀ p ∈ box2D K, |latModeCoeff L m (N r) p| ≤ cBound p := by
    have h1 := hNtop.eventually (eventually_ge_atTop (2 * K + 2))
    have h2 : ∀ᶠ r in atTop, |latVar L m (N r) K| ≤ VMax := by
      filter_upwards [((tendsto_latVar hL hm K).comp hNtop).eventually (Metric.ball_mem_nhds _ zero_lt_one)] with r hr
      dsimp only [Function.comp_apply] at hr; rw [Real.dist_eq] at hr
      rw [abs_of_nonneg (latVar_nonneg hL hm (N r) K)]; dsimp only [VMax]; linarith [(abs_lt.mp hr).2]
    have h3 : ∀ᶠ r in atTop, ∀ p ∈ box2D K, |latModeCoeff L m (N r) p| ≤ cBound p :=
      (Filter.eventually_all_finset (box2D K)).mpr fun p _ => by
        filter_upwards [((tendsto_latModeCoeff hL hm p).comp hNtop).eventually (Metric.ball_mem_nhds _ zero_lt_one)] with r hr
        dsimp only [Function.comp_apply] at hr; rw [Real.dist_eq] at hr
        have htri := abs_sub_abs_le_abs_sub (latModeCoeff L m (N r) p) (cInf p)
        dsimp only [cBound]; linarith
    filter_upwards [h1, h2, h3] with r h1' h2' h3' using ⟨h1', h2', h3'⟩
  obtain ⟨r₀, hr₀⟩ := Filter.eventually_atTop.mp hev_all
  let Bdom : ℝ := (2 * L ^ 2 * MG * Cw * (1 + VMax + cMax) ^ d) ^ 2
  suffices hshift : Tendsto (fun r => ∫ ω, (latWickSmeared L m (N (r + r₀)) K d
        (fun x => G ((x.1.1 : ℝ) / (N (r + r₀) : ℝ), (x.2.1 : ℝ) / (N (r + r₀) : ℝ))) ω -
        L ^ 2 * wickSmeared (L * m) K d G (gffRescale (L * m) ω)) ^ 2 ∂gffMeasure 1 zero_lt_one)
      atTop (nhds 0) by
    exact (tendsto_add_atTop_iff_nat r₀).mp hshift
  rw [show (0 : ℝ) = ∫ _ω, (0 : ℝ) ∂gffMeasure 1 zero_lt_one by simp]
  refine tendsto_integral_of_dominated_convergence
    (bound := fun ω => Bdom * (1 + ∑ p ∈ box2D K, |ω p|) ^ (2 * d)) ?_ ?_ ?_ ?_
  · intro r
    have h1 : Measurable (latWickSmeared L m (N (r + r₀)) K d
        (fun x => G ((x.1.1 : ℝ) / (N (r + r₀) : ℝ), (x.2.1 : ℝ) / (N (r + r₀) : ℝ)))) := by
      obtain ⟨I, c, _, he⟩ := isModePoly_latWickSmeared L m (N (r + r₀)) K d
        (fun x => G ((x.1.1 : ℝ) / (N (r + r₀) : ℝ), (x.2.1 : ℝ) / (N (r + r₀) : ℝ)))
      rw [show latWickSmeared L m (N (r + r₀)) K d _ =
          fun ω => ∑ α ∈ I, c α * ∏ k : latFreq2D (N (r + r₀)), (ω k.1) ^ (α k) from funext he]
      exact Finset.measurable_sum I fun β _ => measurable_const.mul
        (Finset.measurable_prod _ fun k _ => (measurable_pi_apply k.1).pow_const (β k))
    have h2 : Measurable (fun ω => L ^ 2 * wickSmeared (L * m) K d G (gffRescale (L * m) ω)) := by
      obtain ⟨I, c, _, he⟩ := isModePoly_wickSmeared (L * m) K d hG.measurable hMG0 hG_bd
      rw [show (fun ω => L ^ 2 * wickSmeared (L * m) K d G (gffRescale (L * m) ω)) =
          fun ω => L ^ 2 * ∑ α ∈ I, c α * ∏ k : box2D K, (gffRescale (L * m) ω k.1) ^ (α k) from
          funext fun ω => congrArg (L ^ 2 * ·) (he (gffRescale (L * m) ω))]
      exact measurable_const.mul (Finset.measurable_sum I fun β _ => measurable_const.mul
        (Finset.measurable_prod _ fun k _ => ((measurable_pi_apply k.1).comp (measurable_gffRescale (L * m))).pow_const (β k)))
    exact ((h1.sub h2).pow_const 2).aestronglyMeasurable
  · exact (integrable_gff1_one_add_sum_abs_pow K (2 * d)).const_mul Bdom
  · intro r
    refine Eventually.of_forall fun ω => ?_
    obtain ⟨hNK, hVbd, hCbd⟩ := hr₀ (r + r₀) (Nat.le_add_left r₀ r)
    have hlat := abs_latWickSmeared_le_poly hNK hMG0 hCw0 hVMax0 hcMax0 hG_bd hCw hVbd
      (fun x => abs_latFieldCutoff_le_box hNK hCbd ω x)
    have hcont := abs_wickSmeared_rescale_le_poly (L := L) (m := m) K d hG hMG0 hCw0 hVMax0 hcMax0 hG_bd hCw
      (by rw [abs_of_nonneg hgff_nn]; dsimp only [VMax]; linarith)
      (fun y _ => abs_gffCutoff_rescale_le_box (L * m) K (fun p _ => by dsimp only [cBound, cInf]; linarith) ω y)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hdiff : |latWickSmeared L m (N (r + r₀)) K d
        (fun x => G ((x.1.1 : ℝ) / (N (r + r₀) : ℝ), (x.2.1 : ℝ) / (N (r + r₀) : ℝ))) ω -
        L ^ 2 * wickSmeared (L * m) K d G (gffRescale (L * m) ω)| ≤
        2 * L ^ 2 * MG * Cw * (1 + VMax + cMax) ^ d * (1 + ∑ q ∈ box2D K, |ω q|) ^ d := by
      have := abs_sub (latWickSmeared L m (N (r + r₀)) K d
        (fun x => G ((x.1.1 : ℝ) / (N (r + r₀) : ℝ), (x.2.1 : ℝ) / (N (r + r₀) : ℝ))) ω)
        (L ^ 2 * wickSmeared (L * m) K d G (gffRescale (L * m) ω))
      linarith
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
    rw [sq_abs] at hsq
    refine hsq.trans_eq ?_
    dsimp only [Bdom]; rw [mul_pow, ← pow_mul, mul_comm d 2]
  · refine Eventually.of_forall fun ω => ?_
    have hpt := (tendsto_latWickSmeared_pointwise hL hm K d hG hNtop ω).comp (tendsto_add_atTop_nat r₀)
    have hsub := (hpt.sub (tendsto_const_nhds (x := L ^ 2 * wickSmeared (L * m) K d G (gffRescale (L * m) ω)))).pow 2
    simpa [sub_self] using hsub

/-! ### 2. Mode-Polynomial Representation of Linear Lattice–Continuum Differences -/

theorem isModePoly_wickSmeared_rescale_one {L m : ℝ} {N K : ℕ} (hNK : 2 * K + 2 ≤ N)
    {G : ℝ × ℝ → ℝ} (hG : Continuous G) :
    IsModePoly (latFreq2D N) 1 (fun ω => L ^ 2 * wickSmeared (L * m) K 1 G (gffRescale (L * m) ω)) := by
  classical
  have hcomp : IsCompact unitSquare := isCompact_Icc.prod isCompact_Icc
  have hsub : box2D K ⊆ latFreq2D N := by
    rw [← latCutoffModes_eq_box2D hNK]; exact Finset.inter_subset_left
  let coeff : ℤ × ℤ → ℝ := fun p =>
    L ^ 2 * (Real.sqrt (gffEig 1 p) / Real.sqrt (gffEig (L * m) p)) *
      ∫ y in unitSquare, fourierBasis2D p y * G y
  have heq : ∀ ω : GFFSample, L ^ 2 * wickSmeared (L * m) K 1 G (gffRescale (L * m) ω) =
      ∑ p ∈ box2D K, coeff p * ω p := fun ω => by
    unfold wickSmeared wickPoly gffCutoff gffRescale
    have hint : ∀ p ∈ box2D K, IntegrableOn (fun y : ℝ × ℝ =>
        (Real.sqrt (gffEig 1 p) / Real.sqrt (gffEig (L * m) p)) * ω p * fourierBasis2D p y * G y)
        unitSquare volume := fun p _ =>
      (((continuous_const.mul (continuous_fourierBasis2D p)).mul hG).continuousOn).integrableOn_compact hcomp
    have hsum_in : (fun y : ℝ × ℝ => (∑ p ∈ box2D K,
        (Real.sqrt (gffEig 1 p) / Real.sqrt (gffEig (L * m) p)) * ω p * fourierBasis2D p y) * G y) =
        fun y => ∑ p ∈ box2D K, (Real.sqrt (gffEig 1 p) / Real.sqrt (gffEig (L * m) p)) * ω p * fourierBasis2D p y * G y :=
      funext fun y => Finset.sum_mul _ _ _
    rw [hsum_in, integral_finsetSum _ hint, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    have hpull : (fun y : ℝ × ℝ => (Real.sqrt (gffEig 1 p) / Real.sqrt (gffEig (L * m) p)) * ω p * fourierBasis2D p y * G y) =
        fun y => ((Real.sqrt (gffEig 1 p) / Real.sqrt (gffEig (L * m) p)) * ω p) * (fourierBasis2D p y * G y) :=
      funext fun y => by ring
    rw [hpull, integral_const_mul]; dsimp only [coeff]; ring
  let δ : ℤ × ℤ → (latFreq2D N → ℕ) := fun p j => if j.1 = p then 1 else 0
  refine ⟨(box2D K).image δ, fun α => if h : ∃ p ∈ box2D K, δ p = α then coeff (Classical.choose h) else 0,
    fun α hα => ?_, fun ω => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hα
    let p' : latFreq2D N := ⟨p, hsub hp⟩
    rw [Finset.sum_eq_single p' (fun j _ hj => by
      have hne : j.1 ≠ p := fun h => hj (Subtype.ext h)
      simp [δ, hne]) (fun h => absurd (Finset.mem_univ p') h)]
    simp [δ, p']
  · dsimp only; rw [heq ω]
    have hinj : Set.InjOn δ (box2D K : Set (ℤ × ℤ)) := fun p hp q hq h => by
      have h1 := congrFun h ⟨p, hsub hp⟩
      simp only [δ, ↓reduceIte] at h1
      by_contra hne; rw [if_neg hne] at h1; omega
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun p hp => ?_
    have hex : ∃ q ∈ box2D K, δ q = δ p := ⟨p, hp, rfl⟩
    have hch : Classical.choose hex = p := hinj (Classical.choose_spec hex).1 hp (Classical.choose_spec hex).2
    simp only [hex, ↓reduceDIte, hch]
    let p' : latFreq2D N := ⟨p, hsub hp⟩
    rw [Finset.prod_eq_single p' (fun j _ hj => by
      have hne : j.1 ≠ p := fun h => hj (Subtype.ext h)
      simp [δ, hne]) (fun h => absurd (Finset.mem_univ p') h)]
    simp [δ, p']

theorem isModePoly_lat_sub_cont_one {L m : ℝ} {N K : ℕ} (hNK : 2 * K + 2 ≤ N)
    (g : Fin N × Fin N → ℝ) {G : ℝ × ℝ → ℝ} (hG : Continuous G) :
    IsModePoly (latFreq2D N) 1 (fun ω =>
      latWickSmeared L m N N 1 g ω - L ^ 2 * wickSmeared (L * m) K 1 G (gffRescale (L * m) ω)) := by
  classical
  obtain ⟨I₁, c₁, hd₁, he₁⟩ := isModePoly_latWickSmeared L m N N 1 g
  obtain ⟨I₂, c₂, hd₂, he₂⟩ := isModePoly_wickSmeared_rescale_one (L := L) (m := m) hNK hG
  refine ⟨I₁ ∪ I₂, fun α => (if α ∈ I₁ then c₁ α else 0) - (if α ∈ I₂ then c₂ α else 0),
    fun α hα => (Finset.mem_union.mp hα).elim (hd₁ α) (hd₂ α), fun ω => ?_⟩
  dsimp only at he₂ ⊢; rw [he₁, he₂]
  have h1 : ∑ α ∈ I₁ ∪ I₂, (if α ∈ I₁ then c₁ α else 0) * ∏ k : latFreq2D N, (ω k.1) ^ (α k) =
      ∑ α ∈ I₁, c₁ α * ∏ k : latFreq2D N, (ω k.1) ^ (α k) := by
    rw [← Finset.sum_subset Finset.subset_union_left (fun _ _ h => by simp [h])]
    exact Finset.sum_congr rfl fun _ h => by simp [h]
  have h2 : ∑ α ∈ I₁ ∪ I₂, (if α ∈ I₂ then c₂ α else 0) * ∏ k : latFreq2D N, (ω k.1) ^ (α k) =
      ∑ α ∈ I₂, c₂ α * ∏ k : latFreq2D N, (ω k.1) ^ (α k) := by
    rw [← Finset.sum_subset Finset.subset_union_right (fun _ _ h => by simp [h])]
    exact Finset.sum_congr rfl fun _ h => by simp [h]
  rw [← h1, ← h2, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end

end SymmetryPhysics.QFT2D.Phi42D
