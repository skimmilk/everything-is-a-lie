/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Continuum.ContinuumOSReconstruction
import EverythingIsALie.YangMills2D.Geometry.DriverBrownianBase

/-!
# Euclidean Cylinder Measure, Time-Slice Factorization, and OS Reflection Positivity for 2D `SU(2)` Yang–Mills

Constructs the Euclidean cylinder measure expectation and proves Osterwalder–Schrader (OS)
reflection positivity for 2D continuum `SU(2)` Yang–Mills theory on `S¹_L × ℝ` directly from
Haar integration and the heat-kernel convolution semigroup `su2Conv_heatKernel`:

1. **Positive-Time Cylinder Observables and Euclidean Two-Point Measure (`CylPosObs`,
   `cylTimeReflect`, `cylTwoPoint`, `cylOSForm`):** finitely supported positive-time Polyakov-loop
   character observables, the exact two-time Euclidean cylinder expectation via Haar integration
   with the `SU(2)` heat-kernel transition density, Euclidean time reflection `Θ(t, n) = (-t, n)`,
   and the induced OS sesquilinear form.
2. **Direct Time-Slice Factorization and Reflection Positivity:** exact `t = 0` time-slice
   factorization `cylTwoPoint_timeSlice_factorization` directly from `su2Conv_heatKernel`,
   Haar-integral evaluation of the conditional expectation `cylObsCondExp_eq` and `cylSliceFn`,
   exact slice integral representation `cylOSForm_eq_slice_integral`, OS reflection positivity
   (`cylOSForm_conj_symm`, `cylOSForm_nonneg`, `cylOSForm_reflection_positive`), and an explicit
   nonzero null-space witness `cylOSForm_null_witness`.
-/

namespace EverythingIsALie.YangMills2D.CylinderOS
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open scoped Matrix Real ENNReal BigOperators InnerProductSpace
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SU2Temporal
open EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion
open EverythingIsALie.YangMills2D.SU2
open EverythingIsALie.YangMills2D.ContinuumOS
open EverythingIsALie.YangMills2D.DriverBrownian
open MeasureTheory Filter _root_.Topology

noncomputable section

/-! ### 1. Positive-Time Cylinder Observables and Euclidean Two-Point Measure -/

/-- Free complex vector space of finitely supported positive-time Polyakov-loop character
observables `∑ c_{t,n} χ_n(U_t)` on the half-cylinder `S¹_L × [0, ∞)`. -/
abbrev CylPosObs : Type := (Set.Ici (0 : ℝ) × ℕ) →₀ ℂ

/-- Base Euclidean time `t = 0` in `Set.Ici (0 : ℝ)`. -/
def cylTimeZero : Set.Ici (0 : ℝ) := ⟨0, Set.mem_Ici.mpr le_rfl⟩

@[simp] lemma cylTimeZero_val : (cylTimeZero : ℝ) = 0 := rfl

/-- Euclidean time reflection `Θ(t, n) = (-t, n)` on `ℝ × ℕ`. -/
def cylTimeReflect (p : ℝ × ℕ) : ℝ × ℕ := (-p.1, p.2)

/-- Exact Euclidean two-point cylinder expectation `⟨χ_m(U_s) χ_n(U_t)⟩_{S¹_L × ℝ}` defined directly
by Haar integration over `CompactSU 2` with the `SU(2)` heat-kernel transition weight. -/
def cylTwoPoint (g2 L s : ℝ) (m : ℕ) (t : ℝ) (n : ℕ) : ℂ :=
  if s = t then
    ∫ U : CompactSU 2, ((su2CharOnGroup m U : ℂ) * (su2CharOnGroup n U : ℂ)) ∂su2HaarMeasure
  else
    ∫ U₁ : CompactSU 2,
      (∫ U₂ : CompactSU 2,
        (heatKernel (g2 * L * |t - s|) (U₁⁻¹ * U₂) : ℂ) *
          (su2CharOnGroup m U₁ : ℂ) * (su2CharOnGroup n U₂ : ℂ) ∂su2HaarMeasure) ∂su2HaarMeasure

/-- Osterwalder–Schrader sesquilinear form on `CylPosObs` induced directly by Euclidean time
reflection `Θ(t, n) = (-t, n)` and the cylinder two-point expectation `cylTwoPoint`. -/
def cylOSForm (g2 L : ℝ) (F G : CylPosObs) : ℂ :=
  ∑ a ∈ F.support, ∑ b ∈ G.support,
    star (F a) * G b * cylTwoPoint g2 L (cylTimeReflect (a.1.1, a.2)).1 a.2 b.1.1 b.2

lemma cylOSForm_eq_sum (g2 L : ℝ) (F G : CylPosObs) (s : Finset (Set.Ici (0 : ℝ) × ℕ))
    (hF : F.support ⊆ s) (hG : G.support ⊆ s) :
    cylOSForm g2 L F G =
      ∑ a ∈ s, ∑ b ∈ s, star (F a) * G b * cylTwoPoint g2 L (-a.1.1) a.2 b.1.1 b.2 := by
  unfold cylOSForm cylTimeReflect
  rw [Finset.sum_subset hF fun a _ ha => by
    have h0 : F a = 0 := Finsupp.notMem_support_iff.mp ha
    simp [h0]]
  refine Finset.sum_congr rfl fun a _ =>
    Finset.sum_subset hG fun b _ hb => by
      have h0 : G b = 0 := Finsupp.notMem_support_iff.mp hb
      simp [h0]

lemma cylOSForm_single (g2 L : ℝ) (a b : Set.Ici (0 : ℝ) × ℕ) (c d : ℂ) :
    cylOSForm g2 L (Finsupp.single a c) (Finsupp.single b d) =
      star c * d * cylTwoPoint g2 L (-a.1.1) a.2 b.1.1 b.2 := by
  let s : Finset (Set.Ici (0 : ℝ) × ℕ) := {a, b}
  rw [cylOSForm_eq_sum g2 L _ _ s
    (Finsupp.support_single_subset.trans (by simp [s]))
    (Finsupp.support_single_subset.trans (by simp [s]))]
  rw [Finset.sum_eq_single a (fun x _ hxa => by simp [Finsupp.single_eq_of_ne hxa])
      (fun h => absurd (by simp [s]) h),
    Finset.sum_eq_single b (fun y _ hyb => by simp [Finsupp.single_eq_of_ne hyb])
      (fun h => absurd (by simp [s]) h)]
  simp

lemma cylOSForm_add_left (g2 L : ℝ) (F₁ F₂ G : CylPosObs) :
    cylOSForm g2 L (F₁ + F₂) G = cylOSForm g2 L F₁ G + cylOSForm g2 L F₂ G := by
  let s := F₁.support ∪ F₂.support ∪ G.support
  rw [cylOSForm_eq_sum g2 L (F₁ + F₂) G s
      (Finsupp.support_add.trans Finset.subset_union_left) Finset.subset_union_right,
    cylOSForm_eq_sum g2 L F₁ G s
      (Finset.subset_union_left.trans Finset.subset_union_left) Finset.subset_union_right,
    cylOSForm_eq_sum g2 L F₂ G s
      (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Finsupp.add_apply, star_add]; ring

lemma cylOSForm_smul_left (g2 L : ℝ) (c : ℂ) (F G : CylPosObs) :
    cylOSForm g2 L (c • F) G = star c * cylOSForm g2 L F G := by
  let s := F.support ∪ G.support
  rw [cylOSForm_eq_sum g2 L (c • F) G s
      (Finsupp.support_smul.trans Finset.subset_union_left) Finset.subset_union_right,
    cylOSForm_eq_sum g2 L F G s Finset.subset_union_left Finset.subset_union_right,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Finsupp.smul_apply, smul_eq_mul, star_mul']; ring

/-! ### 2. Direct Time-Slice Factorization via `su2Conv_heatKernel` and OS Reflection Positivity -/

/-- Single-observable `t = 0` time-slice conditional expectation on `CompactSU 2` given directly by
Haar integration against the heat-kernel transition density. -/
def cylObsCondExp (g2 L t : ℝ) (n : ℕ) (U₀ : CompactSU 2) : ℂ :=
  if t = 0 then
    (su2CharOnGroup n U₀ : ℂ)
  else
    ∫ U : CompactSU 2,
      (heatKernel (g2 * L * t) (U₀⁻¹ * U) : ℂ) * (su2CharOnGroup n U : ℂ) ∂su2HaarMeasure

/-- Direct evaluation of the Haar conditional expectation `cylObsCondExp` on characters. -/
theorem cylObsCondExp_eq {g2 L t : ℝ} (hg2 : 0 < g2) (hL : 0 < L) (ht : 0 ≤ t)
    (n : ℕ) (U₀ : CompactSU 2) :
    cylObsCondExp g2 L t n U₀ =
      (Real.exp (-(g2 * L * su2Casimir n) * t) : ℂ) * (su2CharOnGroup n U₀ : ℂ) := by
  rcases ht.eq_or_lt with rfl | ht_pos
  · simp [cylObsCondExp]
  · rw [cylObsCondExp, if_neg ht_pos.ne']
    have hA : 0 < g2 * L * t := by positivity
    have hrew : (fun U : CompactSU 2 =>
        (heatKernel (g2 * L * t) (U₀⁻¹ * U) : ℂ) * (su2CharOnGroup n U : ℂ)) =
        fun U => ((su2TransitionKernel (g2 * L * t) U₀ U * su2CharOnGroup n U : ℝ) : ℂ) :=
      funext fun U => by simp [su2TransitionKernel, Complex.ofReal_mul]
    have hcont : Continuous (fun U : CompactSU 2 =>
        su2TransitionKernel (g2 * L * t) U₀ U * su2CharOnGroup n U) :=
      ((continuous_heatKernel hA).comp (continuous_const.mul continuous_id)).mul
        (continuous_su2CharOnGroup n)
    rw [hrew, integral_ofReal_su2
      (fun U => su2TransitionKernel (g2 * L * t) U₀ U * su2CharOnGroup n U) hcont]
    have hmarkov : ∫ U, su2TransitionKernel (g2 * L * t) U₀ U * su2CharOnGroup n U ∂su2HaarMeasure =
        su2MarkovOp (g2 * L * t) (su2CharOnGroup n) U₀ := by
      rw [su2MarkovOp, if_pos hA]
    rw [hmarkov, su2MarkovOp_char hA.le n U₀, Complex.ofReal_mul,
      show -(g2 * L * t) * su2Casimir n = -(g2 * L * su2Casimir n) * t by ring]

private lemma star_cylObsCondExp {g2 L t : ℝ} (hg2 : 0 < g2) (hL : 0 < L) (ht : 0 ≤ t)
    (n : ℕ) (U₀ : CompactSU 2) :
    star (cylObsCondExp g2 L t n U₀) = cylObsCondExp g2 L t n U₀ := by
  rw [cylObsCondExp_eq hg2 hL ht n U₀, star_mul', Complex.star_def,
    Complex.conj_ofReal, Complex.conj_ofReal, mul_comm]

/-- **Exact `t = 0` Time-Slice Factorization Directly from `su2Conv_heatKernel`:**
for every `g2 > 0`, `L > 0`, `s ≥ 0`, `t ≥ 0`, and `m, n : ℕ`,
`cylTwoPoint g2 L (-s) m t n = ∫ U₀, star (cylObsCondExp g2 L s m U₀) * cylObsCondExp g2 L t n U₀ dμ`. -/
theorem cylTwoPoint_timeSlice_factorization {g2 L s t : ℝ} (hg2 : 0 < g2) (hL : 0 < L)
    (hs : 0 ≤ s) (ht : 0 ≤ t) (m n : ℕ) :
    cylTwoPoint g2 L (-s) m t n =
      ∫ U₀ : CompactSU 2,
        star (cylObsCondExp g2 L s m U₀) * cylObsCondExp g2 L t n U₀ ∂su2HaarMeasure := by
  simp_rw [star_cylObsCondExp hg2 hL hs m]
  rcases hs.eq_or_lt with rfl | hs_pos <;> rcases ht.eq_or_lt with rfl | ht_pos
  · simp [cylTwoPoint, cylObsCondExp]
  · have hne : (-(0 : ℝ)) ≠ t := by linarith
    have habs : |t - -(0 : ℝ)| = t := by simp [abs_of_pos ht_pos]
    rw [cylTwoPoint, if_neg hne, habs]
    refine integral_congr_ae (Eventually.of_forall fun U₁ => ?_)
    dsimp only [cylObsCondExp]
    rw [if_pos rfl, if_neg ht_pos.ne', ← integral_const_mul]
    exact integral_congr_ae (Eventually.of_forall fun U₂ => by dsimp only; ring)
  · have hne : -s ≠ (0 : ℝ) := by linarith
    have habs : |(0 : ℝ) - -s| = s := by simp [abs_of_pos hs_pos]
    have hAs : 0 < g2 * L * s := by positivity
    rw [cylTwoPoint, if_neg hne, habs]
    have hF_cont : Continuous (fun p : CompactSU 2 × CompactSU 2 =>
        (heatKernel (g2 * L * s) (p.1⁻¹ * p.2) : ℂ) *
          (su2CharOnGroup m p.1 : ℂ) * (su2CharOnGroup n p.2 : ℂ)) :=
      ((Complex.continuous_ofReal.comp ((continuous_heatKernel hAs).comp
        (continuous_fst.inv.mul continuous_snd))).mul
        (Complex.continuous_ofReal.comp ((continuous_su2CharOnGroup m).comp continuous_fst))).mul
        (Complex.continuous_ofReal.comp ((continuous_su2CharOnGroup n).comp continuous_snd))
    rw [integral_integral_swap (hF_cont.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    refine integral_congr_ae (Eventually.of_forall fun U₀ => ?_)
    dsimp only [cylObsCondExp]
    rw [if_neg hs_pos.ne', if_pos rfl, ← integral_mul_const]
    refine integral_congr_ae (Eventually.of_forall fun U₁ => ?_)
    dsimp only
    have hsymm : heatKernel (g2 * L * s) (U₁⁻¹ * U₀) = heatKernel (g2 * L * s) (U₀⁻¹ * U₁) :=
      su2TransitionKernel_symm (g2 * L * s) U₁ U₀
    rw [hsymm]
  · have hne : -s ≠ t := by linarith
    have habs : |t - -s| = s + t := by rw [sub_neg_eq_add, abs_of_pos (by linarith)]; ring
    have hAs : 0 < g2 * L * s := by positivity
    have hAt : 0 < g2 * L * t := by positivity
    rw [cylTwoPoint, if_neg hne, habs]
    have hconv : ∀ U₁ U₂ : CompactSU 2,
        (heatKernel (g2 * L * (s + t)) (U₁⁻¹ * U₂) : ℂ) =
          ∫ U₀ : CompactSU 2,
            (heatKernel (g2 * L * s) (U₀⁻¹ * U₁) : ℂ) *
              (heatKernel (g2 * L * t) (U₀⁻¹ * U₂) : ℂ) ∂su2HaarMeasure := fun U₁ U₂ => by
      have hreal : heatKernel (g2 * L * (s + t)) (U₁⁻¹ * U₂) =
          ∫ U₀ : CompactSU 2,
            heatKernel (g2 * L * s) (U₀⁻¹ * U₁) *
              heatKernel (g2 * L * t) (U₀⁻¹ * U₂) ∂su2HaarMeasure := by
        rw [show g2 * L * (s + t) = g2 * L * s + g2 * L * t by ring]
        change su2TransitionKernel (g2 * L * s + g2 * L * t) U₁ U₂ = _
        rw [← integral_su2TransitionKernel_comp hAs hAt U₁ U₂]
        refine integral_congr_ae (Eventually.of_forall fun U₀ => ?_)
        dsimp only
        rw [su2TransitionKernel_symm (g2 * L * s) U₁ U₀]; rfl
      have hrew : (fun U₀ : CompactSU 2 =>
          (heatKernel (g2 * L * s) (U₀⁻¹ * U₁) : ℂ) * (heatKernel (g2 * L * t) (U₀⁻¹ * U₂) : ℂ)) =
          fun U₀ => ((heatKernel (g2 * L * s) (U₀⁻¹ * U₁) *
            heatKernel (g2 * L * t) (U₀⁻¹ * U₂) : ℝ) : ℂ) :=
        funext fun U₀ => (Complex.ofReal_mul _ _).symm
      rw [hreal, hrew, integral_ofReal_su2
        (fun U₀ => heatKernel (g2 * L * s) (U₀⁻¹ * U₁) * heatKernel (g2 * L * t) (U₀⁻¹ * U₂))
        (((continuous_heatKernel hAs).comp (continuous_inv.mul continuous_const)).mul
          ((continuous_heatKernel hAt).comp (continuous_inv.mul continuous_const)))]
    have hinner1 : ∀ U₁ : CompactSU 2,
        ∫ U₂ : CompactSU 2,
          (heatKernel (g2 * L * (s + t)) (U₁⁻¹ * U₂) : ℂ) *
            (su2CharOnGroup m U₁ : ℂ) * (su2CharOnGroup n U₂ : ℂ) ∂su2HaarMeasure =
        ∫ U₀ : CompactSU 2,
          ((heatKernel (g2 * L * s) (U₀⁻¹ * U₁) : ℂ) * (su2CharOnGroup m U₁ : ℂ)) *
            cylObsCondExp g2 L t n U₀ ∂su2HaarMeasure := fun U₁ => by
      have hstep : ∀ U₂ : CompactSU 2,
          (heatKernel (g2 * L * (s + t)) (U₁⁻¹ * U₂) : ℂ) *
            (su2CharOnGroup m U₁ : ℂ) * (su2CharOnGroup n U₂ : ℂ) =
          ∫ U₀ : CompactSU 2,
            ((heatKernel (g2 * L * s) (U₀⁻¹ * U₁) : ℂ) * (su2CharOnGroup m U₁ : ℂ)) *
              ((heatKernel (g2 * L * t) (U₀⁻¹ * U₂) : ℂ) * (su2CharOnGroup n U₂ : ℂ))
              ∂su2HaarMeasure := fun U₂ => by
        rw [hconv U₁ U₂, ← integral_mul_const, ← integral_mul_const]
        exact integral_congr_ae (Eventually.of_forall fun U₀ => by dsimp only; ring)
      simp_rw [hstep]
      have hcont2 : Continuous (fun p : CompactSU 2 × CompactSU 2 =>
          ((heatKernel (g2 * L * s) (p.2⁻¹ * U₁) : ℂ) * (su2CharOnGroup m U₁ : ℂ)) *
            ((heatKernel (g2 * L * t) (p.2⁻¹ * p.1) : ℂ) * (su2CharOnGroup n p.1 : ℂ))) :=
        ((Complex.continuous_ofReal.comp ((continuous_heatKernel hAs).comp
          (continuous_snd.inv.mul continuous_const))).mul continuous_const).mul
          ((Complex.continuous_ofReal.comp ((continuous_heatKernel hAt).comp
            (continuous_snd.inv.mul continuous_fst))).mul
            (Complex.continuous_ofReal.comp ((continuous_su2CharOnGroup n).comp continuous_fst)))
      rw [integral_integral_swap (hcont2.integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
      refine integral_congr_ae (Eventually.of_forall fun U₀ => ?_)
      dsimp only [cylObsCondExp]
      rw [integral_const_mul, if_neg ht_pos.ne']
    simp_rw [hinner1]
    have hcond_cont : Continuous (cylObsCondExp g2 L t n) := by
      have hfun : cylObsCondExp g2 L t n =
          fun U₀ => (Real.exp (-(g2 * L * su2Casimir n) * t) : ℂ) * (su2CharOnGroup n U₀ : ℂ) :=
        funext fun U₀ => cylObsCondExp_eq hg2 hL ht_pos.le n U₀
      rw [hfun]
      exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_su2CharOnGroup n))
    have hcont1 : Continuous (fun p : CompactSU 2 × CompactSU 2 =>
        ((heatKernel (g2 * L * s) (p.2⁻¹ * p.1) : ℂ) * (su2CharOnGroup m p.1 : ℂ)) *
          cylObsCondExp g2 L t n p.2) :=
      ((Complex.continuous_ofReal.comp ((continuous_heatKernel hAs).comp
        (continuous_snd.inv.mul continuous_fst))).mul
        (Complex.continuous_ofReal.comp ((continuous_su2CharOnGroup m).comp continuous_fst))).mul
        (hcond_cont.comp continuous_snd)
    rw [integral_integral_swap (hcont1.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))]
    refine integral_congr_ae (Eventually.of_forall fun U₀ => ?_)
    dsimp only [cylObsCondExp]
    rw [integral_mul_const, if_neg hs_pos.ne']

/-- The `t = 0` time-slice conditional expectation function `CompactSU 2 → ℂ` associated to a
positive-time cylinder observable `F : CylPosObs`. -/
def cylSliceFn (g2 L : ℝ) (F : CylPosObs) (U₀ : CompactSU 2) : ℂ :=
  ∑ a ∈ F.support,
    F a * (Real.exp (-(g2 * L * su2Casimir a.2) * a.1.1) : ℂ) * (su2CharOnGroup a.2 U₀ : ℂ)

/-- Character-basis Fourier coefficient map `CylPosObs →ₗ[ℂ] (ℕ →₀ ℂ)` sending `F` to the
character-polynomial coefficients of `cylSliceFn g2 L F`. -/
def cylSliceCoeff (g2 L : ℝ) : CylPosObs →ₗ[ℂ] (ℕ →₀ ℂ) where
  toFun F := F.sum fun a c =>
    Finsupp.single a.2 (c * (Real.exp (-(g2 * L * su2Casimir a.2) * a.1.1) : ℂ))
  map_add' F₁ F₂ := Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [add_mul])
  map_smul' r F := by
    simp only [RingHom.id_apply]
    rw [Finsupp.sum_smul_index' (fun _ => by simp), Finsupp.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    dsimp only
    rw [Finsupp.smul_single, smul_eq_mul, smul_eq_mul, mul_assoc]

lemma cylSliceCoeff_single (g2 L : ℝ) (a : Set.Ici (0 : ℝ) × ℕ) (c : ℂ) :
    cylSliceCoeff g2 L (Finsupp.single a c) =
      Finsupp.single a.2 (c * (Real.exp (-(g2 * L * su2Casimir a.2) * a.1.1) : ℂ)) := by
  simp [cylSliceCoeff, Finsupp.sum_single_index]

lemma cylSliceFn_eq_charPoly (g2 L : ℝ) (F : CylPosObs) (U₀ : CompactSU 2) :
    cylSliceFn g2 L F U₀ = charPoly (cylSliceCoeff g2 L F) U₀ := by
  let ev : (ℕ →₀ ℂ) →ₗ[ℂ] ℂ :=
    Finsupp.lsum ℂ fun n : ℕ => LinearMap.toSpanSingleton ℂ ℂ (su2CharOnGroup n U₀ : ℂ)
  have hev : ∀ c : ℕ →₀ ℂ, charPoly c U₀ = ev c := fun c => by
    simp [charPoly, ev, Finsupp.lsum, Finsupp.sum, LinearMap.toSpanSingleton_apply, smul_eq_mul]
  rw [hev]
  change cylSliceFn g2 L F U₀ =
    ev (∑ a ∈ F.support,
      Finsupp.single a.2 (F a * (Real.exp (-(g2 * L * su2Casimir a.2) * a.1.1) : ℂ)))
  rw [map_sum]
  unfold cylSliceFn
  refine Finset.sum_congr rfl fun a _ => ?_
  simp [ev, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, smul_eq_mul]

lemma continuous_cylSliceFn (g2 L : ℝ) (F : CylPosObs) : Continuous (cylSliceFn g2 L F) := by
  have h : cylSliceFn g2 L F = charPoly (cylSliceCoeff g2 L F) :=
    funext (cylSliceFn_eq_charPoly g2 L F)
  rw [h]; exact continuous_charPoly _

/-- **Exact Time-Slice Integral Representation of `cylOSForm`:**
`cylOSForm g2 L F G = ∫ U₀, star (cylSliceFn g2 L F U₀) * cylSliceFn g2 L G U₀ ∂su2HaarMeasure`. -/
theorem cylOSForm_eq_slice_integral {g2 L : ℝ} (hg2 : 0 < g2) (hL : 0 < L) (F G : CylPosObs) :
    cylOSForm g2 L F G =
      ∫ U₀ : CompactSU 2,
        star (cylSliceFn g2 L F U₀) * cylSliceFn g2 L G U₀ ∂su2HaarMeasure := by
  have hint : ∀ h : CompactSU 2 → ℂ, Continuous h → Integrable h su2HaarMeasure := fun h hc =>
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcont_exp : ∀ a : Set.Ici (0 : ℝ) × ℕ, Continuous (cylObsCondExp g2 L a.1.1 a.2) := fun a => by
    rw [show cylObsCondExp g2 L a.1.1 a.2 =
      fun U => (Real.exp (-(g2 * L * su2Casimir a.2) * a.1.1) : ℂ) * (su2CharOnGroup a.2 U : ℂ) from
      funext (cylObsCondExp_eq hg2 hL a.1.2 a.2)]
    exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_su2CharOnGroup a.2))
  have hrew : (fun U₀ : CompactSU 2 => star (cylSliceFn g2 L F U₀) * cylSliceFn g2 L G U₀) =
      fun U₀ => ∑ a ∈ F.support, ∑ b ∈ G.support,
        (star (F a) * G b) * (star (cylObsCondExp g2 L a.1.1 a.2 U₀) *
          cylObsCondExp g2 L b.1.1 b.2 U₀) := funext fun U₀ => by
    simp only [cylSliceFn, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [cylObsCondExp_eq hg2 hL a.1.2 a.2 U₀, cylObsCondExp_eq hg2 hL b.1.2 b.2 U₀]
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]; ring
  rw [hrew, integral_finsetSum (f := fun a U₀ => ∑ b ∈ G.support,
      (star (F a) * G b) * (star (cylObsCondExp g2 L a.1.1 a.2 U₀) *
        cylObsCondExp g2 L b.1.1 b.2 U₀)) F.support fun a _ =>
    hint _ (continuous_finsetSum G.support fun b _ =>
      continuous_const.mul ((continuous_star.comp (hcont_exp a)).mul (hcont_exp b)))]
  unfold cylOSForm cylTimeReflect
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [integral_finsetSum (f := fun b U₀ =>
      (star (F a) * G b) * (star (cylObsCondExp g2 L a.1.1 a.2 U₀) *
        cylObsCondExp g2 L b.1.1 b.2 U₀)) G.support fun b _ =>
    hint _ (continuous_const.mul ((continuous_star.comp (hcont_exp a)).mul (hcont_exp b)))]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [integral_const_mul, cylTwoPoint_timeSlice_factorization hg2 hL a.1.2 b.1.2 a.2 b.2]

/-- Conjugate symmetry (Hermiticity) of the Euclidean OS sesquilinear form. -/
theorem cylOSForm_conj_symm {g2 L : ℝ} (hg2 : 0 < g2) (hL : 0 < L) (F G : CylPosObs) :
    star (cylOSForm g2 L F G) = cylOSForm g2 L G F := by
  rw [cylOSForm_eq_slice_integral hg2 hL F G, cylOSForm_eq_slice_integral hg2 hL G F,
    Complex.star_def, ← integral_conj]
  exact integral_congr_ae (Eventually.of_forall fun U₀ => by simp [mul_comm])

/-- Exact Euclidean `L²`-norm identity for the diagonal OS pairing. -/
theorem cylOSForm_self_eq_norm_sq {g2 L : ℝ} (hg2 : 0 < g2) (hL : 0 < L) (F : CylPosObs) :
    cylOSForm g2 L F F =
      ((∫ U₀ : CompactSU 2, ‖cylSliceFn g2 L F U₀‖ ^ 2 ∂su2HaarMeasure : ℝ) : ℂ) := by
  rw [cylOSForm_eq_slice_integral hg2 hL F F,
    ← integral_ofReal_su2 (fun U₀ => ‖cylSliceFn g2 L F U₀‖ ^ 2)
      ((continuous_cylSliceFn g2 L F).norm.pow 2)]
  exact integral_congr_ae (Eventually.of_forall fun U₀ => by
    dsimp only
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq])

/-- **Osterwalder–Schrader Reflection Positivity directly from the Euclidean Cylinder Measure:**
`0 ≤ (cylOSForm g2 L F F).re` and `(cylOSForm g2 L F F).im = 0` for every `F : CylPosObs`. -/
theorem cylOSForm_nonneg {g2 L : ℝ} (hg2 : 0 < g2) (hL : 0 < L) (F : CylPosObs) :
    0 ≤ (cylOSForm g2 L F F).re ∧ (cylOSForm g2 L F F).im = 0 := by
  rw [cylOSForm_self_eq_norm_sq hg2 hL F, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨integral_nonneg fun _ => sq_nonneg _, rfl⟩

/-- Alias emphasizing OS reflection positivity for the Euclidean cylinder form. -/
theorem cylOSForm_reflection_positive {g2 L : ℝ} (hg2 : 0 < g2) (hL : 0 < L) (F : CylPosObs) :
    0 ≤ (cylOSForm g2 L F F).re ∧ (cylOSForm g2 L F F).im = 0 :=
  cylOSForm_nonneg hg2 hL F

/-- **Non-Trivial OS Null-Space Witness:** for any `g2 > 0`, `L > 0`, `t > 0`, the observable
`F_null = δ_{(t, 1)} - exp(-(3/4) g² L t) δ_{(0, 1)}` is nonzero in `CylPosObs` yet satisfies
`cylOSForm g2 L F_null F_null = 0`, showing the OS null-space quotient is genuinely non-trivial. -/
theorem cylOSForm_null_witness {g2 L t : ℝ} (hg2 : 0 < g2) (hL : 0 < L) (ht : 0 < t) :
    let F_null : CylPosObs :=
      Finsupp.single (⟨t, Set.mem_Ici.mpr ht.le⟩, 1) (1 : ℂ) -
        Finsupp.single (cylTimeZero, 1)
          (Real.exp (-(3 / 4 : ℝ) * g2 * L * t) : ℂ)
    F_null ≠ 0 ∧ cylOSForm g2 L F_null F_null = 0 := by
  intro F_null
  set tPos : Set.Ici (0 : ℝ) := ⟨t, Set.mem_Ici.mpr ht.le⟩
  constructor
  · intro h0
    have hval := congr_arg (fun f : CylPosObs => f (tPos, 1)) h0
    have hne : (tPos, 1) ≠ (cylTimeZero, 1) := by
      intro heq
      have h1 : t = 0 := congr_arg (fun p : Set.Ici (0 : ℝ) × ℕ => p.1.1) heq
      linarith
    dsimp only [F_null] at hval
    rw [Finsupp.sub_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne,
      sub_zero, Finsupp.coe_zero, Pi.zero_apply] at hval
    exact one_ne_zero hval
  · have hcoeff : cylSliceCoeff g2 L F_null = 0 := by
      rw [show F_null = Finsupp.single (tPos, 1) (1 : ℂ) -
          Finsupp.single (cylTimeZero, 1)
            (Real.exp (-(3 / 4 : ℝ) * g2 * L * t) : ℂ) from rfl,
        map_sub, cylSliceCoeff_single, cylSliceCoeff_single, su2Casimir_one]
      have hexp : -(g2 * L * (3 / 4 : ℝ)) * t = -(3 / 4 : ℝ) * g2 * L * t := by ring
      simp [tPos, hexp]
    rw [cylOSForm_self_eq_norm_sq hg2 hL F_null]
    have hzero : ∀ U₀ : CompactSU 2, ‖cylSliceFn g2 L F_null U₀‖ ^ 2 = 0 := fun U₀ => by
      rw [cylSliceFn_eq_charPoly, hcoeff]; simp [charPoly]
    simp [hzero]

end

end EverythingIsALie.YangMills2D.CylinderOS
