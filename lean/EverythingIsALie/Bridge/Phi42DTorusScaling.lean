/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DInteractingMeasure
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Scaled Periodic Torus `T²_L`, Exact Symmetries, and Two-Axis OS Reflection Positivity

Identifies the massive 2D interacting `φ⁴₂` theory of mass `m > 0` and coupling `lam ≥ 0` on the
scaled periodic torus `T²_L = (ℝ / L ℤ)²` (`L ≥ 1`) with the unit-torus theory at rescaled mass
`L * m` and rescaled coupling `L² * lam` via zero-dimensional scalar scaling `φ_{L,m}(x) = φ_{1,Lm}(x/L)`:

1. **Scaled Torus Measure (`torusGFFMeasure`, `torusPartition`, `torusMeasure`):**
   rescaled mass `L * m`, coupling `L² * lam`, probability measures, and `1 ≤ torusPartition`.
2. **Exact Periodic Translation Symmetry (`gffTranslate`):**
   exact `MeasurePreserving` periodic translations on `GFFSample` for `gffMeasure` and `phi4Measure`.
3. **Exact Coordinate-Swap & Two-Axis OS Reflection Positivity (`gffSwap`, `gffReflectAxis1`,
   `gffReflectAxis2`):** exact interacting OS reflection positivity across arbitrary horizontal
   (`x₁ = a`) and vertical (`x₂ = b`) reflection planes.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Scaled Torus `T²_L` Measure -/

/-- Rescaled unit-torus mass `m_L = L * m` corresponding to mass `m` on `T²_L = (ℝ / L ℤ)²`. -/
def torusMass (L : ℕ) (m : ℝ) : ℝ := (L : ℝ) * m
/-- Rescaled unit-torus coupling `lam_L = L² * lam` corresponding to coupling `lam` on `T²_L`. -/
def torusCoupling (L : ℕ) (lam : ℝ) : ℝ := (L : ℝ) ^ 2 * lam
theorem torusMass_pos {L : ℕ} (hL : 1 ≤ L) {m : ℝ} (hm : 0 < m) : 0 < torusMass L m := mul_pos (Nat.cast_pos.mpr hL) hm
theorem torusCoupling_nonneg (L : ℕ) {lam : ℝ} (hlam : 0 ≤ lam) : 0 ≤ torusCoupling L lam := mul_nonneg (sq_nonneg _) hlam
theorem torusCoupling_pos {L : ℕ} (hL : 1 ≤ L) {lam : ℝ} (hlam : 0 < lam) : 0 < torusCoupling L lam :=
  mul_pos (sq_pos_of_pos (Nat.cast_pos.mpr hL)) hlam

/-- Massive 2D GFF probability measure on `T²_L` realized on `GFFSample` via `x ↦ x / L`. -/
def torusGFFMeasure (L : ℕ) (hL : 1 ≤ L) (m : ℝ) (hm : 0 < m) : Measure GFFSample :=
  gffMeasure (torusMass L m) (torusMass_pos hL hm)
/-- Partition function `Z_{T²_L}(m, lam)` of interacting `φ⁴₂` on `T²_L`. -/
def torusPartition (L : ℕ) (hL : 1 ≤ L) (m : ℝ) (hm : 0 < m) (lam : ℝ) : ℝ :=
  phi4Partition (torusMass L m) (torusMass_pos hL hm) (torusCoupling L lam)
/-- Interacting `φ⁴₂` probability measure on `T²_L` realized on `GFFSample`. -/
def torusMeasure (L : ℕ) (hL : 1 ≤ L) (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam) : Measure GFFSample :=
  phi4Measure (torusMass L m) (torusMass_pos hL hm) (torusCoupling L lam) (torusCoupling_nonneg L hlam)

instance instIsProbabilityMeasure_torusGFFMeasure (L : ℕ) (hL : 1 ≤ L) (m : ℝ) (hm : 0 < m) :
    IsProbabilityMeasure (torusGFFMeasure L hL m hm) := by unfold torusGFFMeasure; infer_instance
instance instIsProbabilityMeasure_torusMeasure (L : ℕ) (hL : 1 ≤ L) (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 ≤ lam) :
    IsProbabilityMeasure (torusMeasure L hL m hm lam hlam) := by unfold torusMeasure; infer_instance

theorem one_lt_torusPartition (L : ℕ) (hL : 1 ≤ L) (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 < lam) :
    1 < torusPartition L hL m hm lam := one_lt_phi4Partition (torusMass L m) (torusMass_pos hL hm) (torusCoupling_pos hL hlam)
theorem one_le_torusPartition (L : ℕ) (hL : 1 ≤ L) (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) :
    1 ≤ torusPartition L hL m hm lam := by
  rcases eq_or_lt_of_le hlam with rfl | hpos
  · simp [torusPartition, torusCoupling, phi4Partition]
  · exact (one_lt_torusPartition L hL m hm hpos).le
theorem integral_torusMeasure_eq (L : ℕ) (hL : 1 ≤ L) (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) (F : GFFSample → ℝ) :
    ∫ ω, F ω ∂torusMeasure L hL m hm lam hlam = (torusPartition L hL m hm lam)⁻¹ *
      ∫ ω, Real.exp (-torusCoupling L lam * wickActionLimitRep (torusMass L m) (torusMass_pos hL hm) ω) *
        F ω ∂torusGFFMeasure L hL m hm :=
  integral_phi4Measure_eq (torusMass L m) (torusMass_pos hL hm) (torusCoupling_nonneg L hlam) F

/-! ### 2. Exact Periodic Translation Symmetry `gffTranslate` on `GFFSample` -/

/-- Periodic translation operator `τ_a` on `GFFSample`, acting as a `2 × 2` rotation on `{k, -k}`. -/
def gffTranslate (a : ℝ × ℝ) (ω : GFFSample) : GFFSample := fun k =>
  if isPosMode2D k then
    Real.cos (2 * Real.pi * ((k.1 : ℝ) * a.1 + (k.2 : ℝ) * a.2)) * ω k +
      Real.sin (2 * Real.pi * ((k.1 : ℝ) * a.1 + (k.2 : ℝ) * a.2)) * ω (-k)
  else if isPosMode2D (-k) then
    -Real.sin (2 * Real.pi * (((-k).1 : ℝ) * a.1 + ((-k).2 : ℝ) * a.2)) * ω (-k) +
      Real.cos (2 * Real.pi * (((-k).1 : ℝ) * a.1 + ((-k).2 : ℝ) * a.2)) * ω k
  else ω k

theorem measurable_gffTranslate (a : ℝ × ℝ) : Measurable (gffTranslate a) := by
  refine measurable_pi_lambda _ fun k => ?_; unfold gffTranslate; split_ifs
  · exact (measurable_const.mul (measurable_pi_apply k)).add (measurable_const.mul (measurable_pi_apply (-k)))
  · exact (measurable_const.mul (measurable_pi_apply (-k))).add (measurable_const.mul (measurable_pi_apply k))
  · exact measurable_pi_apply k

theorem gffTranslate_zero (ω : GFFSample) : gffTranslate (0, 0) ω = ω := by
  ext k; unfold gffTranslate; split_ifs <;> simp

theorem gffTranslate_add (a b : ℝ × ℝ) (ω : GFFSample) :
    gffTranslate a (gffTranslate b ω) = gffTranslate (a.1 + b.1, a.2 + b.2) ω := by
  ext k; rcases isPosMode2D_trichotomy k with ⟨rfl, h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp [gffTranslate, h1]
  · have hnn : - -k = k := neg_neg k; simp only [gffTranslate, h1, h2, hnn, ↓reduceIte]
    rw [show 2 * Real.pi * ((k.1 : ℝ) * (a.1 + b.1) + (k.2 : ℝ) * (a.2 + b.2)) =
      2 * Real.pi * ((k.1 : ℝ) * a.1 + (k.2 : ℝ) * a.2) + 2 * Real.pi * ((k.1 : ℝ) * b.1 + (k.2 : ℝ) * b.2) by ring,
      Real.cos_add, Real.sin_add]; ring
  · have hnn : - -k = k := neg_neg k; simp only [gffTranslate, h1, h2, hnn, ↓reduceIte]
    rw [show 2 * Real.pi * (((-k).1 : ℝ) * (a.1 + b.1) + ((-k).2 : ℝ) * (a.2 + b.2)) =
      2 * Real.pi * (((-k).1 : ℝ) * a.1 + ((-k).2 : ℝ) * a.2) + 2 * Real.pi * (((-k).1 : ℝ) * b.1 + ((-k).2 : ℝ) * b.2) by ring,
      Real.cos_add, Real.sin_add]; ring

def gffTranslateEquiv (a : ℝ × ℝ) : GFFSample ≃ᵐ GFFSample where
  toFun := gffTranslate a; invFun := gffTranslate (-a.1, -a.2)
  left_inv := fun ω => by rw [gffTranslate_add]; simp [gffTranslate_zero]
  right_inv := fun ω => by rw [gffTranslate_add]; simp [gffTranslate_zero]
  measurable_toFun := measurable_gffTranslate a; measurable_invFun := measurable_gffTranslate (-a.1, -a.2)

/-- Exact spatial translation equivariance of UV-cutoff GFF fields: `φ_N(τ_a ω, x) = φ_N(ω, x + a)`. -/
theorem gffCutoff_translate (N : ℕ) (a : ℝ × ℝ) (ω : GFFSample) (x : ℝ × ℝ) :
    gffCutoff N (gffTranslate a ω) x = gffCutoff N ω (x.1 + a.1, x.2 + a.2) := by
  have h2 : 2 * gffCutoff N (gffTranslate a ω) x = 2 * gffCutoff N ω (x.1 + a.1, x.2 + a.2) := by
    have hneg : ∀ F : ℤ × ℤ → ℝ, ∑ k ∈ box2D N, F (-k) = ∑ k ∈ box2D N, F k := fun F =>
      Finset.sum_nbij (fun k => -k) (fun _ hk => neg_mem_box2D hk) (fun _ _ _ _ h => neg_inj.mp h)
        (fun k hk => ⟨-k, neg_mem_box2D hk, neg_neg k⟩) (fun _ _ => rfl)
    unfold gffCutoff; rw [two_mul, two_mul]; conv_lhs => rhs; rw [← hneg]
    conv_rhs => rhs; rw [← hneg]
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    rcases isPosMode2D_trichotomy k with ⟨rfl, h1, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have h0 : -((0, 0) : ℤ × ℤ) = (0, 0) := rfl; simp [gffTranslate, fourierBasis2D, h1, h0]
    · have hnn : - -k = k := neg_neg k; simp only [gffTranslate, fourierBasis2D, h1, h2, hnn, ↓reduceIte]
      rw [show 2 * Real.pi * ((k.1 : ℝ) * (x.1 + a.1) + (k.2 : ℝ) * (x.2 + a.2)) =
        2 * Real.pi * ((k.1 : ℝ) * x.1 + (k.2 : ℝ) * x.2) + 2 * Real.pi * ((k.1 : ℝ) * a.1 + (k.2 : ℝ) * a.2) by ring,
        Real.cos_add, Real.sin_add]; ring
    · have hnn : - -k = k := neg_neg k; simp only [gffTranslate, fourierBasis2D, h1, h2, hnn, ↓reduceIte]
      rw [show 2 * Real.pi * (((-k).1 : ℝ) * (x.1 + a.1) + ((-k).2 : ℝ) * (x.2 + a.2)) =
        2 * Real.pi * (((-k).1 : ℝ) * x.1 + ((-k).2 : ℝ) * x.2) + 2 * Real.pi * (((-k).1 : ℝ) * a.1 + ((-k).2 : ℝ) * a.2) by ring,
        Real.cos_add, Real.sin_add]; ring
  linarith

/-- Periodic coordinate modulo `1` on `[0, 1)`. -/
def fractPt (x : ℝ × ℝ) : ℝ × ℝ := (Int.fract x.1, Int.fract x.2)
theorem measurable_fractPt : Measurable fractPt := (measurable_fract.comp measurable_fst).prodMk (measurable_fract.comp measurable_snd)
theorem fractPt_mem_unitSquare (x : ℝ × ℝ) : fractPt x ∈ unitSquare :=
  ⟨⟨Int.fract_nonneg x.1, (Int.fract_lt_one x.1).le⟩, ⟨Int.fract_nonneg x.2, (Int.fract_lt_one x.2).le⟩⟩

/-- Periodic translation invariance of integrals over `unitSquare = [0, 1]²`. -/
theorem integral_unitSquare_fractAdd (a : ℝ × ℝ) {f : ℝ × ℝ → ℝ} (hf : IntegrableOn f unitSquare volume) :
    ∫ x in unitSquare, f (fractPt (x.1 + a.1, x.2 + a.2)) = ∫ x in unitSquare, f x := by
  have h1d_mp : ∀ c : ℝ, MeasurePreserving (fun t : ℝ => Int.fract (t + c))
      (volume.restrict (Set.Icc (0 : ℝ) 1)) (volume.restrict (Set.Icc (0 : ℝ) 1)) := fun c => by
    have hm : Measurable (fun t : ℝ => Int.fract (t + c)) := measurable_fract.comp (measurable_id.add measurable_const)
    refine ⟨hm, ?_⟩; ext s hs; rw [Measure.map_apply hm hs]
    let fc : ℝ := Int.fract c; have hfc0 : 0 ≤ fc := Int.fract_nonneg c; have hfc1 : fc < 1 := Int.fract_lt_one c
    have hrew : ∀ t : ℝ, Int.fract (t + c) = Int.fract (t + fc) := fun t => by
      rw [show t + c = (t + fc) + (⌊c⌋ : ℝ) by dsimp [fc]; rw [Int.fract]; ring, Int.fract_add_intCast]
    let g : ℝ → ℝ := s.indicator (fun _ => 1)
    have hg_ii : IntervalIntegrable g volume 0 1 := (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mpr
      ((integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).indicator hs)
    have hI1 : ∫ t in (0 : ℝ)..(1 - fc), g (Int.fract (t + fc)) = ∫ t in fc..1, g t := by
      have hc : ∫ t in (0 : ℝ)..(1 - fc), g (Int.fract (t + fc)) = ∫ t in (0 : ℝ)..(1 - fc), g (t + fc) := by
        rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by rw [Int.fract_eq_self.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      rw [hc, intervalIntegral.integral_comp_add_right g fc]; simp [sub_add_cancel]
    have hI2 : ∫ t in (1 - fc)..1, g (Int.fract (t + fc)) = ∫ t in (0 : ℝ)..fc, g t := by
      have hc : ∫ t in (1 - fc)..1, g (Int.fract (t + fc)) = ∫ t in (1 - fc)..1, g (t + (fc - 1)) := by
        rw [intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_of_le (by linarith),
          MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
        exact setIntegral_congr_fun measurableSet_Ioo fun t ht => by
          rw [show t + fc = (t + (fc - 1)) + ((1 : ℤ) : ℝ) by push_cast; ring, Int.fract_add_intCast,
            Int.fract_eq_self.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      rw [hc, intervalIntegral.integral_comp_add_right g (fc - 1), show 1 - fc + (fc - 1) = 0 by ring, show 1 + (fc - 1) = fc by ring]
    have hbd_g : ∀ u v, IntervalIntegrable (fun t => g (Int.fract (t + fc))) volume u v := fun u v =>
      (intervalIntegrable_const (c := (1 : ℝ))).mono_fun'
        ((measurable_const.indicator hs).comp (measurable_fract.comp (measurable_id.add measurable_const))).aestronglyMeasurable
        (Eventually.of_forall fun t => by dsimp [g]; by_cases h : Int.fract (t + fc) ∈ s <;> simp [h])
    have hEq : ∫ t in (0 : ℝ)..1, g (Int.fract (t + c)) = ∫ t in (0 : ℝ)..1, g t := by
      simp_rw [hrew]
      rw [← intervalIntegral.integral_add_adjacent_intervals (hbd_g 0 (1 - fc)) (hbd_g (1 - fc) 1), hI1, hI2, add_comm,
        intervalIntegral.integral_add_adjacent_intervals
          (hg_ii.mono_set (by rw [Set.uIcc_of_le hfc0, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc le_rfl hfc1.le))
          (hg_ii.mono_set (by rw [Set.uIcc_of_le hfc1.le, Set.uIcc_of_le zero_le_one]; exact Set.Icc_subset_Icc hfc0 le_rfl))]
    rw [intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_of_le zero_le_one,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc, ← MeasureTheory.integral_Icc_eq_integral_Ioc] at hEq
    have hL : ∫ t in Set.Icc (0 : ℝ) 1, g (Int.fract (t + c)) = ((volume.restrict (Set.Icc (0 : ℝ) 1)) ((fun t => Int.fract (t + c)) ⁻¹' s)).toReal := by
      rw [show (fun t => g (Int.fract (t + c))) = ((fun t => Int.fract (t + c)) ⁻¹' s).indicator (fun _ => (1 : ℝ)) from
        funext fun t => by dsimp [g]; by_cases ht : Int.fract (t + c) ∈ s <;> simp [ht],
        integral_indicator (hm hs), setIntegral_const, Measure.real_def, smul_eq_mul, mul_one]
    have hR : ∫ t in Set.Icc (0 : ℝ) 1, g t = ((volume.restrict (Set.Icc (0 : ℝ) 1)) s).toReal := by
      rw [integral_indicator hs, setIntegral_const, Measure.real_def, smul_eq_mul, mul_one]
    rw [hL, hR] at hEq; exact (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp hEq
  have h2d_mp : MeasurePreserving (fun x : ℝ × ℝ => fractPt (x.1 + a.1, x.2 + a.2))
      (volume.restrict unitSquare) (volume.restrict unitSquare) := by
    rw [unitSquare, Measure.volume_eq_prod, ← Measure.prod_restrict]; exact (h1d_mp a.1).prod (h1d_mp a.2)
  rw [← integral_map h2d_mp.measurable.aemeasurable (by rw [h2d_mp.map_eq]; exact hf.aestronglyMeasurable), h2d_mp.map_eq]

/-- **Translation invariance of the 2D massive GFF measure (`MeasurePreserving (gffTranslate a)`).** -/
theorem measurePreserving_gffTranslate (m : ℝ) (hm : 0 < m) (a : ℝ × ℝ) :
    MeasurePreserving (gffTranslate a) (gffMeasure m hm) (gffMeasure m hm) := by
  refine ⟨measurable_gffTranslate a, ?_⟩
  let P : (ℤ × ℤ) → Measure ℝ := fun k => gaussianReal 0 (gffModeVar m hm k)
  refine Measure.eq_infinitePi (μ := P) (ν := (gffMeasure m hm).map (gffTranslate a)) fun I s hs => ?_
  let S : Finset (ℤ × ℤ) := I ∪ I.image (-·)
  have hI_sub : I ⊆ S := Finset.subset_union_left
  have hS_sym : ∀ k ∈ S, -k ∈ S := fun k hk => (Finset.mem_union.mp hk).elim
    (fun h => Finset.mem_union_right _ (Finset.mem_image_of_mem _ h))
    (fun h => by obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h; rw [neg_neg]; exact Finset.mem_union_left _ hj)
  let s' : (ℤ × ℤ) → Set ℝ := fun k => if k ∈ I then s k else Set.univ
  have hs'_meas : ∀ k ∈ S, MeasurableSet (s' k) := fun k _ => by by_cases hk : k ∈ I <;> simp [s', hk, hs]
  have hpre_eq : (Set.pi (I : Set (ℤ × ℤ)) s) = Set.pi (S : Set (ℤ × ℤ)) s' := by
    ext ω; simp only [Set.mem_pi, Finset.mem_coe, s']
    exact ⟨fun h k _ => by by_cases hk : k ∈ I <;> simp [hk, h], fun h k hk => by simpa [hk] using h k (hI_sub hk)⟩
  have hprod_eq : ∏ k ∈ I, P k (s k) = ∏ k ∈ S, P k (s' k) := by
    rw [← Finset.prod_subset hI_sub fun k _ hk => by simp [s', hk]]; exact Finset.prod_congr rfl fun k hk => by simp [s', hk]
  rw [hpre_eq, hprod_eq, Measure.map_apply (measurable_gffTranslate a) (MeasurableSet.pi S.countable_toSet hs'_meas)]
  let μS : Measure (∀ k : S, ℝ) := Measure.pi (fun k : S => P k.1)
  let T_lin : (ℝ × ℝ) → (S → ℝ) →ₗ[ℝ] (S → ℝ) := fun b =>
    { toFun := fun x k =>
        if isPosMode2D k.1 then
          Real.cos (2 * Real.pi * ((k.1.1 : ℝ) * b.1 + (k.1.2 : ℝ) * b.2)) * x k +
            Real.sin (2 * Real.pi * ((k.1.1 : ℝ) * b.1 + (k.1.2 : ℝ) * b.2)) * x ⟨-k.1, hS_sym k.1 k.2⟩
        else if isPosMode2D (-k.1) then
          -Real.sin (2 * Real.pi * (((-k.1).1 : ℝ) * b.1 + ((-k.1).2 : ℝ) * b.2)) * x ⟨-k.1, hS_sym k.1 k.2⟩ +
            Real.cos (2 * Real.pi * (((-k.1).1 : ℝ) * b.1 + ((-k.1).2 : ℝ) * b.2)) * x k
        else x k
      map_add' := fun x y => funext fun k => by dsimp; split_ifs <;> ring
      map_smul' := fun c x => funext fun k => by dsimp; split_ifs <;> ring }
  have hT_comp : ∀ b c : ℝ × ℝ, (T_lin b).comp (T_lin c) = T_lin (b.1 + c.1, b.2 + c.2) := fun b c =>
    LinearMap.ext fun x => funext fun k => by
      simp only [LinearMap.comp_apply, T_lin, LinearMap.coe_mk, AddHom.coe_mk]
      rcases isPosMode2D_trichotomy k.1 with ⟨_, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [h1, h2]
      · have hnn : - -k.1 = k.1 := neg_neg k.1; simp only [h1, h2, hnn, ↓reduceIte]
        rw [show 2 * Real.pi * ((k.1.1 : ℝ) * (b.1 + c.1) + (k.1.2 : ℝ) * (b.2 + c.2)) =
          2 * Real.pi * ((k.1.1 : ℝ) * b.1 + (k.1.2 : ℝ) * b.2) + 2 * Real.pi * ((k.1.1 : ℝ) * c.1 + (k.1.2 : ℝ) * c.2) by ring,
          Real.cos_add, Real.sin_add]; ring
      · have hnn : - -k.1 = k.1 := neg_neg k.1; simp only [h1, h2, hnn, ↓reduceIte]
        rw [show 2 * Real.pi * (((-k.1).1 : ℝ) * (b.1 + c.1) + ((-k.1).2 : ℝ) * (b.2 + c.2)) =
          2 * Real.pi * (((-k.1).1 : ℝ) * b.1 + ((-k.1).2 : ℝ) * b.2) + 2 * Real.pi * (((-k.1).1 : ℝ) * c.1 + ((-k.1).2 : ℝ) * c.2) by ring,
          Real.cos_add, Real.sin_add]; ring
  have hT_zero : T_lin (0, 0) = LinearMap.id := LinearMap.ext fun x => funext fun k => by
    simp only [T_lin, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]; split_ifs <;> simp
  let negS : S → S := fun k => ⟨-k.1, hS_sym k.1 k.2⟩
  have hneg_sum : ∀ F : S → ℝ, ∑ k : S, F (negS k) = ∑ k : S, F k := fun F =>
    Finset.sum_nbij negS (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Subtype.ext (neg_inj.mp (congrArg Subtype.val h)))
      (fun k _ => ⟨negS k, Finset.mem_univ _, Subtype.ext (neg_neg k.1)⟩) (fun _ _ => rfl)
  have hT_adj : ∀ x y : S → ℝ, ∑ k : S, T_lin a x k * y k = ∑ k : S, x k * T_lin (-a.1, -a.2) y k := fun x y => by
    have h2 : 2 * ∑ k : S, T_lin a x k * y k = 2 * ∑ k : S, x k * T_lin (-a.1, -a.2) y k := by
      rw [two_mul, two_mul]; conv_lhs => rhs; rw [← hneg_sum]
      conv_rhs => rhs; rw [← hneg_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
      rcases isPosMode2D_trichotomy k.1 with ⟨h0, h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have hns : negS k = k := Subtype.ext (by simp [negS, h0]); simp [T_lin, hns, h1, h2]
      · have hnn : - -k.1 = k.1 := neg_neg k.1
        simp only [T_lin, negS, LinearMap.coe_mk, AddHom.coe_mk, h1, h2, hnn, ↓reduceIte]
        rw [show 2 * Real.pi * ((k.1.1 : ℝ) * -a.1 + (k.1.2 : ℝ) * -a.2) =
          -(2 * Real.pi * ((k.1.1 : ℝ) * a.1 + (k.1.2 : ℝ) * a.2)) by ring, Real.cos_neg, Real.sin_neg]; ring
      · have hnn : - -k.1 = k.1 := neg_neg k.1
        simp only [T_lin, negS, LinearMap.coe_mk, AddHom.coe_mk, h1, h2, hnn, ↓reduceIte]
        rw [show 2 * Real.pi * (((-k.1).1 : ℝ) * -a.1 + ((-k.1).2 : ℝ) * -a.2) =
          -(2 * Real.pi * (((-k.1).1 : ℝ) * a.1 + ((-k.1).2 : ℝ) * a.2)) by ring, Real.cos_neg, Real.sin_neg]; ring
    linarith
  have habs_det : |LinearMap.det (T_lin a)| = 1 := by
    have hM_tr : (LinearMap.toMatrix' (T_lin a))ᵀ = LinearMap.toMatrix' (T_lin (-a.1, -a.2)) := by
      ext i j; rw [Matrix.transpose_apply, LinearMap.toMatrix'_apply, LinearMap.toMatrix'_apply]
      have h := hT_adj (Pi.single (M := fun _ : S => ℝ) i 1) (Pi.single (M := fun _ : S => ℝ) j 1)
      have hL : ∑ k : S, T_lin a (Pi.single (M := fun _ : S => ℝ) i 1) k * Pi.single (M := fun _ : S => ℝ) j (1 : ℝ) k =
          T_lin a (Pi.single (M := fun _ : S => ℝ) i 1) j := by
        rw [Finset.sum_eq_single j (fun k _ hkj => by simp [Pi.single_eq_of_ne hkj]) (by simp)]; simp
      have hR : ∑ k : S, Pi.single (M := fun _ : S => ℝ) i (1 : ℝ) k * T_lin (-a.1, -a.2) (Pi.single (M := fun _ : S => ℝ) j 1) k =
          T_lin (-a.1, -a.2) (Pi.single (M := fun _ : S => ℝ) j 1) i := by
        rw [Finset.sum_eq_single i (fun k _ hki => by simp [Pi.single_eq_of_ne hki]) (by simp)]; simp
      rwa [hL, hR] at h
    have hmul : LinearMap.det (T_lin a) * LinearMap.det (T_lin (-a.1, -a.2)) = 1 := by rw [← LinearMap.det_comp, hT_comp]; simp [hT_zero]
    have htr : LinearMap.det (T_lin (-a.1, -a.2)) = LinearMap.det (T_lin a) := by
      rw [← LinearMap.det_toMatrix', ← hM_tr, Matrix.det_transpose, LinearMap.det_toMatrix']
    rw [htr, ← sq] at hmul; nlinarith [sq_abs (LinearMap.det (T_lin a)), abs_nonneg (LinearMap.det (T_lin a))]
  let T_equiv : (S → ℝ) ≃L[ℝ] (S → ℝ) := LinearEquiv.toContinuousLinearEquiv
    { toLinearMap := T_lin a, invFun := T_lin (-a.1, -a.2)
      left_inv := fun x => by simpa [hT_zero] using LinearMap.congr_fun (hT_comp (-a.1, -a.2) a) x
      right_inv := fun x => by simpa [hT_zero] using LinearMap.congr_fun (hT_comp a (-a.1, -a.2)) x }
  have hT_meas : Measurable (T_lin a) := T_equiv.continuous.measurable
  have hvol_mp : MeasurePreserving (T_lin a) volume volume := ⟨hT_meas, by
    ext A hA; rw [Measure.map_apply hT_meas hA,
      Measure.addHaar_preimage_linearMap volume (f := T_lin a) (by intro h0; rw [h0] at habs_det; norm_num at habs_det),
      abs_inv, habs_det]; simp⟩
  have hdens_eq : ∀ x : S → ℝ,
      (∏ k : S, gaussianPDF 0 (gffModeVar m hm k.1) (T_lin a x k)) = ∏ k : S, gaussianPDF 0 (gffModeVar m hm k.1) (x k) := fun x => by
    simp_rw [gaussianPDF, ← ENNReal.ofReal_prod_of_nonneg (fun (k : S) _ => gaussianPDFReal_nonneg 0 (gffModeVar m hm k.1) _)]
    congr 1; simp_rw [gaussianPDFReal, sub_zero, Finset.prod_mul_distrib, ← Real.exp_sum]; congr 2
    have h2 : 2 * ∑ k : S, -(T_lin a x k) ^ 2 / (2 * (gffModeVar m hm k.1 : ℝ)) =
        2 * ∑ k : S, -(x k) ^ 2 / (2 * (gffModeVar m hm k.1 : ℝ)) := by
      rw [two_mul, two_mul]; conv_lhs => rhs; rw [← hneg_sum]
      conv_rhs => rhs; rw [← hneg_sum]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ => ?_
      have hv_neg : (gffModeVar m hm (-k.1) : ℝ) = (gffModeVar m hm k.1 : ℝ) := by simp [gffModeVar, gffEig_neg]
      simp only [negS, hv_neg, ← add_div]; congr 1
      rcases isPosMode2D_trichotomy k.1 with ⟨h0, _, _⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
      · simp [T_lin, h0]
      · have hnn : - -k.1 = k.1 := neg_neg k.1; simp only [T_lin, LinearMap.coe_mk, AddHom.coe_mk, h1, h2, hnn, ↓reduceIte]
        nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * ((k.1.1 : ℝ) * a.1 + (k.1.2 : ℝ) * a.2))]
      · have hnn : - -k.1 = k.1 := neg_neg k.1; simp only [T_lin, LinearMap.coe_mk, AddHom.coe_mk, h1, h2, hnn, ↓reduceIte]
        nlinarith [Real.sin_sq_add_cos_sq (2 * Real.pi * (((-k.1).1 : ℝ) * a.1 + ((-k.1).2 : ℝ) * a.2))]
    linarith
  have hμS_wd : μS = (volume : Measure (S → ℝ)).withDensity (fun x => ∏ k : S, gaussianPDF 0 (gffModeVar m hm k.1) (x k)) := by
    refine Measure.pi_eq (μ := fun k : S => P k.1) fun t ht => ?_
    rw [withDensity_apply _ (MeasurableSet.univ_pi ht)]
    have hg_int : ∀ k : S, Integrable ((t k).indicator (gaussianPDFReal 0 (gffModeVar m hm k.1))) volume := fun k =>
      (integrable_gaussianPDFReal 0 (gffModeVar m hm k.1)).indicator (ht k)
    have hprod_ind : (fun x : S → ℝ => (Set.univ.pi t).indicator (fun y => ∏ k : S, gaussianPDF 0 (gffModeVar m hm k.1) (y k)) x) =
        fun x => ENNReal.ofReal (∏ k : S, (t k).indicator (gaussianPDFReal 0 (gffModeVar m hm k.1)) (x k)) := funext fun x => by
      rw [ENNReal.ofReal_prod_of_nonneg (fun k _ => Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _) _)]
      by_cases hx : x ∈ Set.univ.pi t
      · rw [Set.indicator_of_mem hx]; exact Finset.prod_congr rfl fun k _ => by rw [Set.indicator_of_mem (hx k trivial), gaussianPDF]
      · rw [Set.indicator_of_notMem hx]; simp only [Set.mem_univ_pi, not_forall] at hx; obtain ⟨k₀, hk₀⟩ := hx
        exact (Finset.prod_eq_zero (Finset.mem_univ k₀) (by rw [Set.indicator_of_notMem hk₀, ENNReal.ofReal_zero])).symm
    rw [← lintegral_indicator (MeasurableSet.univ_pi ht), hprod_ind,
      show (volume : Measure (S → ℝ)) = Measure.pi (fun _ : S => (volume : Measure ℝ)) from rfl,
      ← ofReal_integral_eq_lintegral_ofReal (Integrable.fintype_prod_dep (μ := fun _ : S => (volume : Measure ℝ)) hg_int)
        (Eventually.of_forall fun _ => Finset.prod_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _) _),
      integral_fintype_prod_eq_prod (f := fun k => (t k).indicator (gaussianPDFReal 0 (gffModeVar m hm k.1))),
      ENNReal.ofReal_prod_of_nonneg (fun k _ => integral_nonneg fun _ => Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _) _)]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [ofReal_integral_eq_lintegral_ofReal (hg_int k) (Eventually.of_forall fun _ => Set.indicator_nonneg (fun _ _ => gaussianPDFReal_nonneg _ _ _) _),
      show (fun y : ℝ => ENNReal.ofReal ((t k).indicator (gaussianPDFReal 0 (gffModeVar m hm k.1)) y)) =
        (t k).indicator (gaussianPDF 0 (gffModeVar m hm k.1)) from funext fun y => by by_cases hy : y ∈ t k <;> simp [hy, gaussianPDF],
      lintegral_indicator (ht k), ← withDensity_apply _ (ht k), ← gaussianReal_of_var_ne_zero 0 (gffModeVar_pos hm k.1).ne']
  have hmp_TS : MeasurePreserving (T_lin a) μS μS := ⟨hT_meas, by
    ext A hA; rw [Measure.map_apply hT_meas hA, hμS_wd, withDensity_apply _ (hT_meas hA), withDensity_apply _ hA,
      ← hvol_mp.setLIntegral_comp_preimage_emb T_equiv.toHomeomorph.measurableEmbedding
        (fun x => ∏ k : S, gaussianPDF 0 (gffModeVar m hm k.1) (x k)) A]
    exact setLIntegral_congr_fun (hT_meas hA) fun x _ => (hdens_eq x).symm⟩
  let A_S : Set (∀ k : S, ℝ) := Set.univ.pi (fun k : S => s' k.1)
  have hAS_meas : MeasurableSet A_S := MeasurableSet.univ_pi fun k => hs'_meas k.1 k.2
  have hpre_rest : gffTranslate a ⁻¹' Set.pi (S : Set (ℤ × ℤ)) s' = S.restrict ⁻¹' (T_lin a ⁻¹' A_S) := by
    ext ω; have h1 : S.restrict (gffTranslate a ω) = T_lin a (S.restrict ω) := funext fun _ => rfl
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, A_S]
    exact ⟨fun h k _ => by rw [← h1]; exact h k.1 k.2, fun h k hk => by have := h ⟨k, hk⟩ trivial; rwa [← h1] at this⟩
  have hμS_A : μS A_S = ∏ k ∈ S, P k (s' k) := by rw [Measure.pi_pi, Finset.prod_coe_sort S (fun k => P k (s' k))]
  rw [hpre_rest, ← Measure.map_apply (Finset.measurable_restrict S) (hT_meas hAS_meas),
    show gffMeasure m hm = Measure.infinitePi P from rfl, Measure.infinitePi_map_restrict (μ := P) (I := S),
    ← hμS_A, ← Measure.map_apply hT_meas hAS_meas, hmp_TS.map_eq]

theorem integral_gffTranslate (m : ℝ) (hm : 0 < m) (a : ℝ × ℝ) (F : GFFSample → ℝ) :
    ∫ ω, F (gffTranslate a ω) ∂gffMeasure m hm = ∫ ω, F ω ∂gffMeasure m hm :=
  (measurePreserving_gffTranslate m hm a).integral_comp' (f := gffTranslateEquiv a) F

theorem wickSmeared_translate (m : ℝ) (N n : ℕ) (a : ℝ × ℝ) {f : ℝ × ℝ → ℝ}
    (hf_meas : Measurable f) {M : ℝ} (_hM : 0 ≤ M) (hf_bd : ∀ x ∈ unitSquare, |f x| ≤ M) (ω : GFFSample) :
    wickSmeared m N n f (gffTranslate a ω) = wickSmeared m N n (fun x => f (fractPt (x.1 - a.1, x.2 - a.2))) ω := by
  unfold wickSmeared
  have hper : ∀ x : ℝ × ℝ, gffCutoff N ω (x.1 + a.1, x.2 + a.2) = gffCutoff N ω (fractPt (x.1 + a.1, x.2 + a.2)) := fun x => by
    unfold gffCutoff; refine Finset.sum_congr rfl fun k _ => ?_; congr 1; unfold fourierBasis2D fractPt
    have hph : ∀ p : ℤ × ℤ, 2 * Real.pi * ((p.1 : ℝ) * (x.1 + a.1) + (p.2 : ℝ) * (x.2 + a.2)) =
        2 * Real.pi * ((p.1 : ℝ) * Int.fract (x.1 + a.1) + (p.2 : ℝ) * Int.fract (x.2 + a.2)) +
          ((p.1 * ⌊x.1 + a.1⌋ + p.2 * ⌊x.2 + a.2⌋ : ℤ) : ℝ) * (2 * Real.pi) := fun p => by
      have h1 : x.1 + a.1 = Int.fract (x.1 + a.1) + (⌊x.1 + a.1⌋ : ℝ) := by rw [Int.fract]; ring
      have h2 : x.2 + a.2 = Int.fract (x.2 + a.2) + (⌊x.2 + a.2⌋ : ℝ) := by rw [Int.fract]; ring
      push_cast; linear_combination 2 * Real.pi * (p.1 : ℝ) * h1 + 2 * Real.pi * (p.2 : ℝ) * h2
    split_ifs
    · rw [hph k, Real.cos_add_int_mul_two_pi]
    · rw [hph (-k), Real.sin_add_int_mul_two_pi]
    · rfl
  have hcont : Continuous (fun x : ℝ × ℝ => wickPoly n (gffVar m N) (gffCutoff N ω x)) :=
    (continuous_wickPoly n _).comp (continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_fourierBasis2D k))
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod isCompact_Icc : IsCompact unitSquare).exists_bound_of_continuousOn hcont.continuousOn
  have hint : IntegrableOn (fun x => wickPoly n (gffVar m N) (gffCutoff N ω x) * f (fractPt (x.1 - a.1, x.2 - a.2))) unitSquare volume := by
    refine (integrableOn_const (C := max C 0 * M) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
      (hcont.measurable.mul (hf_meas.comp (measurable_fractPt.comp
        ((measurable_fst.sub measurable_const).prodMk (measurable_snd.sub measurable_const))))).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_unitSquare] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact mul_le_mul ((by simpa [Real.norm_eq_abs] using hC x hx : |_| ≤ C).trans (le_max_left _ _))
      (hf_bd _ (fractPt_mem_unitSquare _)) (abs_nonneg _) (le_max_right _ _)
  rw [← integral_unitSquare_fractAdd a hint]
  have hz1 : volume {x : ℝ × ℝ | x.1 = 1} = 0 := by
    rw [show {x : ℝ × ℝ | x.1 = 1} = {(1 : ℝ)} ×ˢ (Set.univ : Set ℝ) by ext ⟨u, v⟩; simp, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
  have hz2 : volume {x : ℝ × ℝ | x.2 = 1} = 0 := by
    rw [show {x : ℝ × ℝ | x.2 = 1} = (Set.univ : Set ℝ) ×ˢ {(1 : ℝ)} by ext ⟨u, v⟩; simp, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, mul_zero]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem measurableSet_unitSquare,
    ae_restrict_of_ae (by rw [ae_iff]; simpa using hz1 : ∀ᵐ x : ℝ × ℝ, x.1 ≠ 1),
    ae_restrict_of_ae (by rw [ae_iff]; simpa using hz2 : ∀ᵐ x : ℝ × ℝ, x.2 ≠ 1)] with x hx h1 h2
  rw [gffCutoff_translate, hper x]
  have hback : fractPt ((fractPt (x.1 + a.1, x.2 + a.2)).1 - a.1, (fractPt (x.1 + a.1, x.2 + a.2)).2 - a.2) = x := by
    unfold fractPt; ext
    · dsimp only; rw [show Int.fract (x.1 + a.1) - a.1 = x.1 + ((-⌊x.1 + a.1⌋ : ℤ) : ℝ) by rw [Int.fract]; push_cast; ring,
        Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hx.1.1, lt_of_le_of_ne hx.1.2 h1⟩]
    · dsimp only; rw [show Int.fract (x.2 + a.2) - a.2 = x.2 + ((-⌊x.2 + a.2⌋ : ℤ) : ℝ) by rw [Int.fract]; push_cast; ring,
        Int.fract_add_intCast, Int.fract_eq_self.mpr ⟨hx.2.1, lt_of_le_of_ne hx.2.2 h2⟩]
  rw [hback]

/-! ### 3. Coordinate Swap Symmetry `gffSwap` & Two-Axis OS Reflection Positivity -/

private lemma measurePreserving_phi4_of_wickAction_inv (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    (e : GFFSample ≃ᵐ GFFSample) (he_mp : MeasurePreserving e (gffMeasure m hm) (gffMeasure m hm))
    (hact : ∀ N ω, wickAction m N 4 (e ω) = wickAction m N 4 ω) :
    MeasurePreserving e (phi4Measure m hm lam hlam) (phi4Measure m hm lam hlam) := by
  have hV_ae : (fun ω => wickActionLimitRep m hm (e ω)) =ᵐ[gffMeasure m hm] wickActionLimitRep m hm := by
    have hmem : MemLp (fun ω => wickActionLimitRep m hm (e ω)) 2 (gffMeasure m hm) :=
      ((Lp.memLp _).ae_eq (wickActionLimitRep_ae_eq m hm).symm).comp_measurePreserving he_mp
    have hL2 : Tendsto (fun N => ∫ ω, (wickAction m N 4 ω - wickActionLimitRep m hm (e ω)) ^ 2 ∂gffMeasure m hm) atTop (nhds 0) := by
      have hcongr : ∀ N, ∫ ω, (wickAction m N 4 ω - wickActionLimitRep m hm (e ω)) ^ 2 ∂gffMeasure m hm =
          ‖wickActionLp m hm N 4 - wickActionLimit m hm (by omega : 1 ≤ 4)‖ ^ 2 := fun N => by
        rw [show ∫ ω, (wickAction m N 4 ω - wickActionLimitRep m hm (e ω)) ^ 2 ∂gffMeasure m hm =
            ∫ ω, (wickAction m N 4 (e ω) - wickActionLimitRep m hm (e ω)) ^ 2 ∂gffMeasure m hm from
          integral_congr_ae (Eventually.of_forall fun ω => by dsimp only; rw [hact N ω]),
          he_mp.integral_comp' (f := e) (fun ω => (wickAction m N 4 ω - wickActionLimitRep m hm ω) ^ 2),
          ← real_inner_self_eq_norm_sq, L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (wickActionLp m hm N 4) (wickActionLimit m hm (by omega : 1 ≤ 4)),
          MemLp.coeFn_toLp (memLp_wickSmeared m hm N 4 (f := fun _ => 1) measurable_const zero_le_one (fun _ _ => by simp) 2 (by simp)),
          wickActionLimitRep_ae_eq m hm] with ω hsub h1 h2
        rw [hsub, Pi.sub_apply]; dsimp only [wickActionLp, wickSmearedLp] at h1 ⊢; rw [h1, h2, RCLike.inner_apply, conj_trivial, sq]; rfl
      simp_rw [hcongr]
      simpa [sub_self] using (((tendsto_wickActionLp m hm (by omega : 1 ≤ 4)).sub
        (tendsto_const_nhds (x := wickActionLimit m hm (by omega : 1 ≤ 4)))).norm).pow 2
    have ht : Tendsto (fun N => wickActionLp m hm N 4) atTop (nhds (hmem.toLp _)) := by
      rw [Metric.tendsto_atTop]; intro ε hε; obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hL2 (ε ^ 2) (sq_pos_of_pos hε)
      refine ⟨N₀, fun N hN => ?_⟩; rw [dist_eq_norm]
      have hsq : ‖wickActionLp m hm N 4 - hmem.toLp _‖ ^ 2 = ∫ ω, (wickAction m N 4 ω - wickActionLimitRep m hm (e ω)) ^ 2 ∂gffMeasure m hm := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub (wickActionLp m hm N 4) (hmem.toLp _),
          MemLp.coeFn_toLp (memLp_wickSmeared m hm N 4 (f := fun _ => 1) measurable_const zero_le_one (fun _ _ => by simp) 2 (by simp)),
          hmem.coeFn_toLp] with ω hsub h1 h2
        rw [hsub, Pi.sub_apply]; dsimp only [wickActionLp, wickSmearedLp] at h1 ⊢; rw [h1, h2, RCLike.inner_apply, conj_trivial, sq]; rfl
      have hlt := hN₀ N hN; rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _), ← hsq] at hlt
      nlinarith [norm_nonneg (wickActionLp m hm N 4 - hmem.toLp _)]
    exact (hmem.coeFn_toLp.symm.trans (by rw [tendsto_nhds_unique ht (tendsto_wickActionLp m hm (by omega : 1 ≤ 4))])).trans (wickActionLimitRep_ae_eq m hm).symm
  refine ⟨e.measurable, ?_⟩; ext s hs
  rw [Measure.map_apply e.measurable hs, phi4Measure, Measure.smul_apply, Measure.smul_apply,
    withDensity_apply _ (e.measurable hs), withDensity_apply _ hs]
  congr 1; rw [← he_mp.setLIntegral_comp_preimage_emb e.measurableEmbedding
    (fun ω => ENNReal.ofReal (Real.exp (-lam * wickActionLimitRep m hm ω))) s]
  refine setLIntegral_congr_fun_ae (e.measurable hs) ?_; filter_upwards [hV_ae] with ω hω _; rw [hω]

/-- **Translation invariance of the interacting `φ⁴₂` measure (`MeasurePreserving (gffTranslate a)`).** -/
theorem measurePreserving_gffTranslate_phi4 (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) (a : ℝ × ℝ) :
    MeasurePreserving (gffTranslate a) (phi4Measure m hm lam hlam) (phi4Measure m hm lam hlam) :=
  measurePreserving_phi4_of_wickAction_inv m hm hlam (gffTranslateEquiv a) (measurePreserving_gffTranslate m hm a)
    fun N ω => wickSmeared_translate m N 4 a measurable_const zero_le_one (fun _ _ => by simp) ω

theorem integral_phi4_gffTranslate (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) (a : ℝ × ℝ) (F : GFFSample → ℝ) :
    ∫ ω, F (gffTranslate a ω) ∂phi4Measure m hm lam hlam = ∫ ω, F ω ∂phi4Measure m hm lam hlam :=
  (measurePreserving_gffTranslate_phi4 m hm hlam a).integral_comp' (f := gffTranslateEquiv a) F

/-- Fourier-mode involution induced by coordinate swap `(x₁, x₂) ↦ (x₂, x₁)`. -/
def modeSwap (k : ℤ × ℤ) : ℤ × ℤ :=
  if isPosMode2D k then if isPosMode2D (k.2, k.1) then (k.2, k.1) else (-k.2, -k.1)
  else if isPosMode2D (-k) then if isPosMode2D (k.2, k.1) then (-k.2, -k.1) else (k.2, k.1)
  else (0, 0)
/-- Fourier-mode sign `±1` induced by coordinate swap `(x₁, x₂) ↦ (x₂, x₁)`. -/
def modeSwapSign (k : ℤ × ℤ) : ℝ := if ¬ isPosMode2D k ∧ isPosMode2D (-k) ∧ isPosMode2D (k.2, k.1) then -1 else 1
theorem modeSwap_involutive : Function.Involutive modeSwap := by
  rintro ⟨a, b⟩; unfold modeSwap; split_ifs <;> simp_all [isPosMode2D] <;> omega
theorem modeSwapSign_swap (k : ℤ × ℤ) : modeSwapSign (modeSwap k) = modeSwapSign k := by
  rcases k with ⟨a, b⟩; unfold modeSwapSign modeSwap; split_ifs <;> simp_all [isPosMode2D] <;> omega
theorem modeSwapSign_sq (k : ℤ × ℤ) : modeSwapSign k * modeSwapSign k = 1 := by unfold modeSwapSign; split_ifs <;> norm_num
theorem gffEig_modeSwap (m : ℝ) (k : ℤ × ℤ) : gffEig m (modeSwap k) = gffEig m k := by
  rcases k with ⟨a, b⟩; rcases isPosMode2D_trichotomy (a, b) with ⟨h0, h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
  · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩; simp [modeSwap, h1]
  · unfold modeSwap gffEig; simp only [h1, ↓reduceIte]; split_ifs <;> simp <;> ring
  · unfold modeSwap gffEig; simp only [h1, h2, ↓reduceIte]; split_ifs <;> simp <;> ring
theorem modeSwap_mem_box2D {N : ℕ} {k : ℤ × ℤ} (hk : k ∈ box2D N) : modeSwap k ∈ box2D N := by
  simp only [box2D, Finset.mem_product, Finset.mem_Icc] at hk ⊢; unfold modeSwap; split_ifs <;> simp <;> omega

theorem fourierBasis2D_swap (k : ℤ × ℤ) (x : ℝ × ℝ) :
    fourierBasis2D k (x.2, x.1) = modeSwapSign k * fourierBasis2D (modeSwap k) x := by
  rcases k with ⟨a, b⟩; rcases isPosMode2D_trichotomy (a, b) with ⟨h0, h1, _⟩ | ⟨h1, _⟩ | ⟨h1, h2⟩
  · rcases Prod.mk.inj h0 with ⟨rfl, rfl⟩; simp [fourierBasis2D, modeSwap, modeSwapSign, h1]
  · by_cases hs : isPosMode2D (b, a)
    · simp only [fourierBasis2D, modeSwap, modeSwapSign, h1, hs, ↓reduceIte, not_true_eq_false, false_and, one_mul]; congr 2; ring
    · have hns : isPosMode2D (-b, -a) := by
        rcases isPosMode2D_trichotomy (b, a) with ⟨hb0, _, _⟩ | ⟨hp, _⟩ | ⟨_, hn⟩
        · exfalso; rcases Prod.mk.inj hb0 with ⟨rfl, rfl⟩; simp [isPosMode2D] at h1
        · exact absurd hp hs
        · exact hn
      simp only [fourierBasis2D, modeSwap, modeSwapSign, h1, hs, hns, ↓reduceIte, not_true_eq_false, false_and, one_mul, Int.cast_neg]
      rw [show 2 * Real.pi * ((a : ℝ) * x.2 + (b : ℝ) * x.1) = -(2 * Real.pi * (-(b : ℝ) * x.1 + -(a : ℝ) * x.2)) by ring, Real.cos_neg]
  · by_cases hs : isPosMode2D (b, a)
    · have hnn : ¬ isPosMode2D (-b, -a) := by
        rcases isPosMode2D_trichotomy (b, a) with ⟨_, h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩
        · exact absurd hs h
        · exact h
        · exact absurd hs h
      have hnn2 : isPosMode2D (-(-b, -a)) := by simpa [Prod.fst_neg, Prod.snd_neg] using hs
      simp only [fourierBasis2D, modeSwap, modeSwapSign, h1, h2, hs, hnn, hnn2, ↓reduceIte, not_false_eq_true, and_self,
        Prod.fst_neg, Prod.snd_neg, Int.cast_neg, neg_neg]
      rw [show 2 * Real.pi * (-(a : ℝ) * x.2 + -(b : ℝ) * x.1) = -(2 * Real.pi * ((b : ℝ) * x.1 + (a : ℝ) * x.2)) by ring, Real.sin_neg]; ring
    · have hns : isPosMode2D (-(b, a)) := by
        rcases isPosMode2D_trichotomy (b, a) with ⟨hb0, _, _⟩ | ⟨hp, _⟩ | ⟨_, hn⟩
        · exfalso; rcases Prod.mk.inj hb0 with ⟨rfl, rfl⟩; simp [isPosMode2D] at h2
        · exact absurd hp hs
        · exact hn
      simp only [fourierBasis2D, modeSwap, modeSwapSign, h1, h2, hs, hns, ↓reduceIte, and_false, one_mul, Prod.fst_neg, Prod.snd_neg, Int.cast_neg]
      congr 2; ring

/-- Coordinate-swap involution on GFF Fourier-mode samples `GFFSample`. -/
def gffSwap (ω : GFFSample) : GFFSample := fun k => modeSwapSign k * ω (modeSwap k)
theorem measurable_gffSwap : Measurable gffSwap :=
  measurable_pi_lambda _ fun k => measurable_const.mul (measurable_pi_apply (modeSwap k))
theorem gffSwap_involutive : Function.Involutive gffSwap := fun ω => funext fun k => by
  simp only [gffSwap, modeSwapSign_swap, modeSwap_involutive k, ← mul_assoc, modeSwapSign_sq, one_mul]
def gffSwapEquiv : GFFSample ≃ᵐ GFFSample where
  toFun := gffSwap; invFun := gffSwap; left_inv := gffSwap_involutive; right_inv := gffSwap_involutive
  measurable_toFun := measurable_gffSwap; measurable_invFun := measurable_gffSwap

theorem gffCutoff_swap (N : ℕ) (ω : GFFSample) (x : ℝ × ℝ) : gffCutoff N (gffSwap ω) x = gffCutoff N ω (x.2, x.1) := by
  unfold gffCutoff gffSwap
  refine Finset.sum_nbij modeSwap (fun _ hk => modeSwap_mem_box2D hk) (fun _ _ _ _ h => modeSwap_involutive.injective h)
    (fun k hk => ⟨modeSwap k, modeSwap_mem_box2D hk, modeSwap_involutive k⟩) fun k _ => ?_
  rw [fourierBasis2D_swap, modeSwap_involutive k, modeSwapSign_swap]; ring

theorem measurePreserving_gffSwap (m : ℝ) (hm : 0 < m) : MeasurePreserving gffSwap (gffMeasure m hm) (gffMeasure m hm) := by
  refine ⟨measurable_gffSwap, ?_⟩; let e : (ℤ × ℤ) ≃ (ℤ × ℤ) := modeSwap_involutive.toPerm
  have hvar : ∀ k : ℤ × ℤ, gffModeVar m hm (e k) = gffModeVar m hm k := fun k => Subtype.ext (by simp [gffModeVar, e, gffEig_modeSwap])
  have hcomp : gffSwap = (fun ω k => modeSwapSign k * ω k) ∘ (MeasurableEquiv.piCongrLeft (fun _ : ℤ × ℤ => ℝ) e) :=
    funext fun ω => funext fun k => by
      change modeSwapSign k * ω (modeSwap k) = modeSwapSign k * (Equiv.piCongrLeft (fun _ : ℤ × ℤ => ℝ) e ω k)
      rw [Equiv.piCongrLeft_apply_eq_cast]; simp [e, Function.Involutive.toPerm_symm]
  have hm1 : Measurable (fun (ω : GFFSample) (k : ℤ × ℤ) => modeSwapSign k * ω k) :=
    measurable_pi_lambda _ fun k => measurable_const.mul (measurable_pi_apply k)
  rw [hcomp, ← Measure.map_map hm1 (MeasurableEquiv.piCongrLeft (fun _ : ℤ × ℤ => ℝ) e).measurable]
  have hperm : (gffMeasure m hm).map (MeasurableEquiv.piCongrLeft (fun _ : ℤ × ℤ => ℝ) e) = gffMeasure m hm := by
    unfold gffMeasure; conv_lhs => rw [show (fun k => gaussianReal 0 (gffModeVar m hm k)) =
      fun k => gaussianReal 0 (gffModeVar m hm (e k)) from funext fun k => by rw [hvar k]]
    exact Measure.infinitePi_map_piCongrLeft (fun k => gaussianReal 0 (gffModeVar m hm k)) e
  rw [hperm]; unfold gffMeasure
  rw [Measure.infinitePi_map_pi (f := fun k x => modeSwapSign k * x) (μ := fun k => gaussianReal 0 (gffModeVar m hm k))
    (fun _ => measurable_const.mul measurable_id)]
  refine congrArg Measure.infinitePi (funext fun k => ?_)
  rw [gaussianReal_map_const_mul, mul_zero]; congr 1; apply Subtype.ext; simp [sq, modeSwapSign_sq]

theorem integral_gffSwap (m : ℝ) (hm : 0 < m) (F : GFFSample → ℝ) :
    ∫ ω, F (gffSwap ω) ∂gffMeasure m hm = ∫ ω, F ω ∂gffMeasure m hm :=
  (measurePreserving_gffSwap m hm).integral_comp' (f := gffSwapEquiv) F

theorem wickSmeared_swap (m : ℝ) (N n : ℕ) {f : ℝ × ℝ → ℝ} (ω : GFFSample) :
    wickSmeared m N n f (gffSwap ω) = wickSmeared m N n (fun x => f (x.2, x.1)) ω := by
  unfold wickSmeared
  rw [show (fun x => wickPoly n (gffVar m N) (gffCutoff N (gffSwap ω) x) * f x) =
      fun x => wickPoly n (gffVar m N) (gffCutoff N ω (Prod.swap x)) * f (Prod.swap (Prod.swap x)) from
    funext fun x => by rw [gffCutoff_swap]; rfl]
  have hmp : MeasurePreserving (Prod.swap : ℝ × ℝ → ℝ × ℝ) (volume.restrict unitSquare) (volume.restrict unitSquare) := by
    rw [unitSquare, Measure.volume_eq_prod, ← Measure.prod_restrict]; exact Measure.measurePreserving_swap
  exact hmp.integral_comp' (f := MeasurableEquiv.prodComm) (fun x => wickPoly n (gffVar m N) (gffCutoff N ω x) * f (Prod.swap x))

theorem measurePreserving_gffSwap_phi4 (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) :
    MeasurePreserving gffSwap (phi4Measure m hm lam hlam) (phi4Measure m hm lam hlam) :=
  measurePreserving_phi4_of_wickAction_inv m hm hlam gffSwapEquiv (measurePreserving_gffSwap m hm) fun N ω => wickSmeared_swap m N 4 ω
theorem integral_phi4_gffSwap (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) (F : GFFSample → ℝ) :
    ∫ ω, F (gffSwap ω) ∂phi4Measure m hm lam hlam = ∫ ω, F ω ∂phi4Measure m hm lam hlam :=
  (measurePreserving_gffSwap_phi4 m hm hlam).integral_comp' (f := gffSwapEquiv) F
theorem measurePreserving_gffTimeReflect_phi4 (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) :
    MeasurePreserving gffTimeReflect (phi4Measure m hm lam hlam) (phi4Measure m hm lam hlam) :=
  measurePreserving_phi4_of_wickAction_inv m hm hlam gffTimeReflectEquiv (measurePreserving_gffTimeReflect m hm)
    fun N ω => wickSmeared_timeReflect m N 4 measurable_const zero_le_one (fun _ _ => by simp) ω

/-- Horizontal reflection `Θ_{1, a}` across `x₁ = a` on `GFFSample`. -/
def gffReflectAxis1 (a : ℝ) (ω : GFFSample) : GFFSample := gffTranslate (a, 0) (gffTimeReflect (gffTranslate (-a, 0) ω))
/-- Vertical reflection `Θ_{2, b}` across `x₂ = b` on `GFFSample`. -/
def gffReflectAxis2 (b : ℝ) (ω : GFFSample) : GFFSample := gffSwap (gffReflectAxis1 b (gffSwap ω))

theorem gffReflectAxis1_involutive (a : ℝ) : Function.Involutive (gffReflectAxis1 a) := fun ω => by
  unfold gffReflectAxis1
  rw [gffTranslate_add, neg_add_cancel, add_zero, gffTranslate_zero, gffTimeReflect_involutive,
    gffTranslate_add, add_neg_cancel, add_zero, gffTranslate_zero]
theorem gffReflectAxis2_involutive (b : ℝ) : Function.Involutive (gffReflectAxis2 b) := fun ω => by
  unfold gffReflectAxis2; rw [gffSwap_involutive, gffReflectAxis1_involutive, gffSwap_involutive]
theorem measurePreserving_gffReflectAxis1_phi4 (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) (a : ℝ) :
    MeasurePreserving (gffReflectAxis1 a) (phi4Measure m hm lam hlam) (phi4Measure m hm lam hlam) :=
  ((measurePreserving_gffTranslate_phi4 m hm hlam (a, 0)).comp (measurePreserving_gffTimeReflect_phi4 m hm hlam)).comp
    (measurePreserving_gffTranslate_phi4 m hm hlam (-a, 0))
theorem measurePreserving_gffReflectAxis2_phi4 (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) (b : ℝ) :
    MeasurePreserving (gffReflectAxis2 b) (phi4Measure m hm lam hlam) (phi4Measure m hm lam hlam) :=
  ((measurePreserving_gffSwap_phi4 m hm hlam).comp (measurePreserving_gffReflectAxis1_phi4 m hm hlam b)).comp
    (measurePreserving_gffSwap_phi4 m hm hlam)

/-- **Axis-1 OS Reflection Positivity across any plane `x₁ = a`.** -/
theorem phi4_2d_os_reflection_positivity_axis1 (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) (a : ℝ)
    {F : GFFSample → ℝ} (hF : InPosTimeL2Closure m hm (fun ω => F (gffTranslate (a, 0) ω))) {B : ℝ} (hB : ∀ ω, |F ω| ≤ B) :
    0 ≤ ∫ ω, F (gffReflectAxis1 a ω) * F ω ∂phi4Measure m hm lam hlam := by
  have hpos := phi4_2d_os_reflection_positivity m hm hlam hF (fun ω => hB (gffTranslate (a, 0) ω))
  rw [← integral_phi4_gffTranslate m hm hlam (-a, 0)
    (fun ω => F (gffTranslate (a, 0) (gffTimeReflect ω)) * F (gffTranslate (a, 0) ω))] at hpos
  refine hpos.trans_eq (integral_congr_ae (Eventually.of_forall fun ω => ?_))
  simp only [gffReflectAxis1, gffTranslate_add, add_neg_cancel, add_zero, gffTranslate_zero]

/-- **Axis-2 OS Reflection Positivity across any plane `x₂ = b`.** -/
theorem phi4_2d_os_reflection_positivity_axis2 (m : ℝ) (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam) (b : ℝ)
    {F : GFFSample → ℝ} (hF : InPosTimeL2Closure m hm (fun ω => F (gffSwap (gffTranslate (b, 0) ω)))) {B : ℝ} (hB : ∀ ω, |F ω| ≤ B) :
    0 ≤ ∫ ω, F (gffReflectAxis2 b ω) * F ω ∂phi4Measure m hm lam hlam := by
  have hpos := phi4_2d_os_reflection_positivity_axis1 m hm hlam b (F := fun ω => F (gffSwap ω)) hF (fun ω => hB (gffSwap ω))
  rw [← integral_phi4_gffSwap m hm hlam (fun ω => F (gffSwap (gffReflectAxis1 b ω)) * F (gffSwap ω))] at hpos
  refine hpos.trans_eq (integral_congr_ae (Eventually.of_forall fun ω => ?_))
  dsimp only [gffReflectAxis2]; rw [gffSwap_involutive]

end

end EverythingIsALie.Bridge.Phi42D
