/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.List.Sort
import SymmetryPhysics.YangMills2D.Geometry.PiecewiseSmoothLoopsBase

/-!
# Regular Piecewise-`C¹` Arcs, Tangent Angles, and Cyclic List Permutations

Provides the analytic and combinatorial primitives used to construct geometric rotation systems
for embedded piecewise-`C¹` plane graphs in `ℝ²`:

1. **Orientation-Preserving `C¹` Reparametrizations (`C1Reparam`):**
   strictly increasing `C¹` diffeomorphisms `ψ : [0, 1] → [0, 1]` fixing `0` and `1` with
   `ψ' > 0` on `[0, 1]`.
2. **Regular `C¹` Arcs (`PiecewiseC1Arc`):**
   `C1Segment`s with nonvanishing velocity on `[0, 1]` and injective open interior `(0, 1)`,
   equipped with reversal (`reverse`), reparametrization (`reparam`), translation (`translate`),
   and `SO(2)` rotation (`rotate`).
3. **Unit Tangents and `Complex.arg` Angles (`unitTangent`, `tangentAngle`):**
   proves positive-scaling invariance, injectivity equivalence `tangentAngle v₁ = tangentAngle v₂
   ↔ unitTangent v₁ = unitTangent v₂`, and the exact branch-cut wrap-around formula under `SO(2)`
   rotation `rotVec θ`.
4. **Strictly Sorted Lists and Cyclic Permutations (`cycleOfList`):**
   proves uniqueness of strictly increasing lists (`list_eq_of_pairwise_lt`), invertibility of
   `cycleOfList` on `Nodup` lists, and exact cyclic-shift invariance
   `cycleOfList (B ++ A) = cycleOfList (A ++ B)`.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1MasterField

open scoped Real
open SymmetryPhysics.YangMills2D.PiecewiseSmoothLoops

noncomputable section

/-! ### 1. Orientation-Preserving `C¹` Reparametrizations and Regular `C¹` Arcs -/

/-- An orientation-preserving `C¹` diffeomorphism `ψ : [0, 1] → [0, 1]` with `ψ(0) = 0`,
`ψ(1) = 1`, and strictly positive continuous derivative on `[0, 1]`. -/
structure C1Reparam where
  toFun : ℝ → ℝ
  derivFun : ℝ → ℝ
  map_zero : toFun 0 = 0
  map_one : toFun 1 = 1
  hasDeriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt toFun (derivFun t) t
  cont_deriv : ContinuousOn derivFun (Set.Icc (0 : ℝ) 1)
  deriv_pos : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 < derivFun t

namespace C1Reparam

lemma strictMonoOn (ψ : C1Reparam) : StrictMonoOn ψ.toFun (Set.Icc (0 : ℝ) 1) := by
  intro a ha b hb hab
  have hsub : Set.Icc a b ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc ha.1 hb.2
  have hcont : ContinuousOn ψ.derivFun (Set.Icc a b) := ψ.cont_deriv.mono hsub
  have hint : IntervalIntegrable ψ.derivFun MeasureTheory.volume a b :=
    (ψ.cont_deriv.mono (Set.uIcc_subset_Icc ha hb)).intervalIntegrable
  have hftc : ∫ t in a..b, ψ.derivFun t = ψ.toFun b - ψ.toFun a :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun t ht => ψ.hasDeriv t (Set.uIcc_subset_Icc ha hb ht)) hint
  have hpos : 0 < ∫ t in a..b, ψ.derivFun t :=
    intervalIntegral.integral_pos hab hcont
      (fun t ht => (ψ.deriv_pos t (hsub ⟨ht.1.le, ht.2⟩)).le)
      ⟨b, ⟨hab.le, le_rfl⟩, ψ.deriv_pos b hb⟩
  linarith

lemma mapsTo_Icc (ψ : C1Reparam) : Set.MapsTo ψ.toFun (Set.Icc (0 : ℝ) 1) (Set.Icc (0 : ℝ) 1) := by
  intro t ht
  have hmono := ψ.strictMonoOn.monotoneOn
  refine ⟨?_, ?_⟩
  · rw [← ψ.map_zero]
    exact hmono ⟨le_rfl, zero_le_one⟩ ht ht.1
  · rw [← ψ.map_one]
    exact hmono ht ⟨zero_le_one, le_rfl⟩ ht.2

lemma mapsTo_Ioo (ψ : C1Reparam) : Set.MapsTo ψ.toFun (Set.Ioo (0 : ℝ) 1) (Set.Ioo (0 : ℝ) 1) := by
  intro t ht
  refine ⟨?_, ?_⟩
  · rw [← ψ.map_zero]
    exact ψ.strictMonoOn ⟨le_rfl, zero_le_one⟩ ⟨ht.1.le, ht.2.le⟩ ht.1
  · rw [← ψ.map_one]
    exact ψ.strictMonoOn ⟨ht.1.le, ht.2.le⟩ ⟨zero_le_one, le_rfl⟩ ht.2

/-- The identity `C¹` reparametrization on `[0, 1]`. -/
def id : C1Reparam where
  toFun t := t
  derivFun _ := 1
  map_zero := rfl
  map_one := rfl
  hasDeriv t _ := hasDerivAt_id t
  cont_deriv := continuousOn_const
  deriv_pos _ _ := zero_lt_one

end C1Reparam

/-- A regular `C¹` arc `[0, 1] → ℝ²` with nonvanishing velocity on `[0, 1]` and injective open
interior `(0, 1)`. -/
structure PiecewiseC1Arc extends C1Segment where
  vel_ne_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, vel t ≠ (0, 0)
  injOn_Ioo : Set.InjOn pos (Set.Ioo (0 : ℝ) 1)

namespace PiecewiseC1Arc

/-- Reverse the orientation of a `PiecewiseC1Arc` via `t ↦ 1 - t`. -/
def reverse (a : PiecewiseC1Arc) : PiecewiseC1Arc where
  pos t := a.pos (1 - t)
  vel t := (-(a.vel (1 - t)).1, -(a.vel (1 - t)).2)
  hasDeriv t ht := by
    have h1 : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hd : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := (hasDerivAt_id t).const_sub (1 : ℝ)
    refine ⟨((a.hasDeriv (1 - t) h1).1.comp t hd).congr_deriv (by ring),
            ((a.hasDeriv (1 - t) h1).2.comp t hd).congr_deriv (by ring)⟩
  cont_vel := by
    have hmaps : Set.MapsTo (fun t : ℝ => 1 - t) (Set.Icc 0 1) (Set.Icc 0 1) :=
      fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hcomp : ContinuousOn (fun t : ℝ => a.vel (1 - t)) (Set.Icc 0 1) :=
      a.cont_vel.comp (continuousOn_const.sub continuousOn_id) hmaps
    exact (continuous_fst.comp_continuousOn hcomp).neg.prodMk
      (continuous_snd.comp_continuousOn hcomp).neg
  vel_ne_zero t ht h := by
    have h1 : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    apply a.vel_ne_zero (1 - t) h1
    exact Prod.ext (neg_eq_zero.mp (congrArg Prod.fst h)) (neg_eq_zero.mp (congrArg Prod.snd h))
  injOn_Ioo t₁ ht₁ t₂ ht₂ h := by
    have h1 : 1 - t₁ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht₁.2], by linarith [ht₁.1]⟩
    have h2 : 1 - t₂ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [ht₂.2], by linarith [ht₂.1]⟩
    have heq := a.injOn_Ioo h1 h2 h
    linarith

/-- Orientation-preserving `C¹` reparametrization `t ↦ a.pos (ψ t)`. -/
def reparam (a : PiecewiseC1Arc) (ψ : C1Reparam) : PiecewiseC1Arc where
  pos t := a.pos (ψ.toFun t)
  vel t := (ψ.derivFun t * (a.vel (ψ.toFun t)).1, ψ.derivFun t * (a.vel (ψ.toFun t)).2)
  hasDeriv t ht := by
    have hda := a.hasDeriv (ψ.toFun t) (ψ.mapsTo_Icc ht)
    have hdψ := ψ.hasDeriv t ht
    refine ⟨(hda.1.comp t hdψ).congr_deriv (by ring),
            (hda.2.comp t hdψ).congr_deriv (by ring)⟩
  cont_vel := by
    have hψcont : ContinuousOn ψ.toFun (Set.Icc 0 1) :=
      fun t ht => (ψ.hasDeriv t ht).continuousAt.continuousWithinAt
    have hcomp : ContinuousOn (fun t : ℝ => a.vel (ψ.toFun t)) (Set.Icc 0 1) :=
      a.cont_vel.comp hψcont ψ.mapsTo_Icc
    exact (ψ.cont_deriv.mul (continuous_fst.comp_continuousOn hcomp)).prodMk
      (ψ.cont_deriv.mul (continuous_snd.comp_continuousOn hcomp))
  vel_ne_zero t ht h := by
    have hpos : ψ.derivFun t ≠ 0 := (ψ.deriv_pos t ht).ne'
    apply a.vel_ne_zero (ψ.toFun t) (ψ.mapsTo_Icc ht)
    exact Prod.ext ((mul_eq_zero.mp (congrArg Prod.fst h)).resolve_left hpos)
      ((mul_eq_zero.mp (congrArg Prod.snd h)).resolve_left hpos)
  injOn_Ioo t₁ ht₁ t₂ ht₂ h := by
    have heq := a.injOn_Ioo (ψ.mapsTo_Ioo ht₁) (ψ.mapsTo_Ioo ht₂) h
    exact ψ.strictMonoOn.injOn ⟨ht₁.1.le, ht₁.2.le⟩ ⟨ht₂.1.le, ht₂.2.le⟩ heq

/-- Translate a `PiecewiseC1Arc` by `v ∈ ℝ²`. -/
def translate (v : ℝ × ℝ) (a : PiecewiseC1Arc) : PiecewiseC1Arc where
  toC1Segment := a.toC1Segment.translate v
  vel_ne_zero := a.vel_ne_zero
  injOn_Ioo _ ht₁ _ ht₂ h :=
    a.injOn_Ioo ht₁ ht₂ (Prod.ext (add_right_cancel (congrArg Prod.fst h))
      (add_right_cancel (congrArg Prod.snd h)))

/-- Counterclockwise rotation of a vector in `ℝ²` by angle `θ`. -/
def rotVec (θ : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  (p.1 * Real.cos θ - p.2 * Real.sin θ, p.1 * Real.sin θ + p.2 * Real.cos θ)

lemma rotVec_injective (θ : ℝ) : Function.Injective (rotVec θ) := by
  intro p q h
  have h1 : p.1 * Real.cos θ - p.2 * Real.sin θ = q.1 * Real.cos θ - q.2 * Real.sin θ :=
    congrArg Prod.fst h
  have h2 : p.1 * Real.sin θ + p.2 * Real.cos θ = q.1 * Real.sin θ + q.2 * Real.cos θ :=
    congrArg Prod.snd h
  have hsc := Real.sin_sq_add_cos_sq θ
  refine Prod.ext ?_ ?_
  · linear_combination Real.cos θ * h1 + Real.sin θ * h2 - (p.1 - q.1) * hsc
  · linear_combination -Real.sin θ * h1 + Real.cos θ * h2 - (p.2 - q.2) * hsc

/-- Rotate a `PiecewiseC1Arc` counterclockwise by angle `θ`. -/
def rotate (θ : ℝ) (a : PiecewiseC1Arc) : PiecewiseC1Arc where
  toC1Segment := a.toC1Segment.rotate θ
  vel_ne_zero t ht h :=
    a.vel_ne_zero t ht (rotVec_injective θ (by simpa [rotVec, C1Segment.rotate] using h))
  injOn_Ioo _ ht₁ _ ht₂ h := a.injOn_Ioo ht₁ ht₂ (rotVec_injective θ h)

end PiecewiseC1Arc

/-! ### 2. Unit Tangents, `Complex.arg` Angles, and `SO(2)` Rotation Formula -/

/-- Embed `ℝ²` into `ℂ` via `(x, y) ↦ x + y i`. -/
def vecToComplex (v : ℝ × ℝ) : ℂ := ⟨v.1, v.2⟩

lemma vecToComplex_ne_zero {v : ℝ × ℝ} (hv : v ≠ (0, 0)) : vecToComplex v ≠ 0 := by
  intro h
  exact hv (Prod.ext (congrArg Complex.re h) (congrArg Complex.im h))

/-- Unit tangent vector `v / ‖v‖ ∈ S¹` for `v ∈ ℝ²`. -/
def unitTangent (v : ℝ × ℝ) : ℝ × ℝ :=
  (v.1 / ‖vecToComplex v‖, v.2 / ‖vecToComplex v‖)

/-- Canonical counterclockwise angle `arg(v.1 + v.2 i) ∈ (-π, π]` of `v ∈ ℝ²`. -/
def tangentAngle (v : ℝ × ℝ) : ℝ :=
  Complex.arg (vecToComplex v)

lemma unitTangent_scale_pos {c : ℝ} (hc : 0 < c) (v : ℝ × ℝ) :
    unitTangent (c * v.1, c * v.2) = unitTangent v := by
  have hvc : vecToComplex (c * v.1, c * v.2) = (c : ℂ) * vecToComplex v := by
    apply Complex.ext <;> simp [vecToComplex]
  have hnorm : ‖vecToComplex (c * v.1, c * v.2)‖ = c * ‖vecToComplex v‖ := by
    rw [hvc, norm_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]
  unfold unitTangent
  rw [hnorm, mul_div_mul_left _ _ hc.ne', mul_div_mul_left _ _ hc.ne']

lemma tangentAngle_scale_pos {c : ℝ} (hc : 0 < c) (v : ℝ × ℝ) :
    tangentAngle (c * v.1, c * v.2) = tangentAngle v := by
  unfold tangentAngle
  have hvc : vecToComplex (c * v.1, c * v.2) = (c : ℂ) * vecToComplex v := by
    apply Complex.ext <;> simp [vecToComplex]
  rw [hvc, Complex.arg_real_mul _ hc]

lemma tangentAngle_eq_iff_unitTangent_eq {v₁ v₂ : ℝ × ℝ}
    (h₁ : v₁ ≠ (0, 0)) (h₂ : v₂ ≠ (0, 0)) :
    tangentAngle v₁ = tangentAngle v₂ ↔ unitTangent v₁ = unitTangent v₂ := by
  have hn1 : ‖vecToComplex v₁‖ ≠ 0 := norm_ne_zero_iff.mpr (vecToComplex_ne_zero h₁)
  have hn2 : ‖vecToComplex v₂‖ ≠ 0 := norm_ne_zero_iff.mpr (vecToComplex_ne_zero h₂)
  unfold tangentAngle unitTangent
  rw [Complex.arg_eq_arg_iff (vecToComplex_ne_zero h₁) (vecToComplex_ne_zero h₂)]
  constructor
  · intro h
    have hre : ‖vecToComplex v₂‖ / ‖vecToComplex v₁‖ * v₁.1 = v₂.1 := by
      have := congrArg Complex.re h
      simpa [vecToComplex] using this
    have him : ‖vecToComplex v₂‖ / ‖vecToComplex v₁‖ * v₁.2 = v₂.2 := by
      have := congrArg Complex.im h
      simpa [vecToComplex] using this
    refine Prod.ext ?_ ?_
    · rw [div_eq_div_iff hn1 hn2]; field_simp [hn1] at hre; linarith
    · rw [div_eq_div_iff hn1 hn2]; field_simp [hn1] at him; linarith
  · intro h
    have h1 : v₁.1 / ‖vecToComplex v₁‖ = v₂.1 / ‖vecToComplex v₂‖ := congrArg Prod.fst h
    have h2 : v₁.2 / ‖vecToComplex v₁‖ = v₂.2 / ‖vecToComplex v₂‖ := congrArg Prod.snd h
    rw [div_eq_div_iff hn1 hn2] at h1 h2
    apply Complex.ext
    · simp only [Complex.mul_re, Complex.div_ofReal_re, Complex.ofReal_re,
        Complex.div_ofReal_im, Complex.ofReal_im, zero_div, zero_mul, sub_zero]
      change ‖vecToComplex v₂‖ / ‖vecToComplex v₁‖ * v₁.1 = v₂.1
      field_simp [hn1]; linarith
    · simp only [Complex.mul_im, Complex.div_ofReal_re, Complex.ofReal_re,
        Complex.div_ofReal_im, Complex.ofReal_im, zero_div, zero_mul, add_zero]
      change ‖vecToComplex v₂‖ / ‖vecToComplex v₁‖ * v₁.2 = v₂.2
      field_simp [hn1]; linarith

lemma vecToComplex_rotVec (θ : ℝ) (v : ℝ × ℝ) :
    vecToComplex (PiecewiseC1Arc.rotVec θ v) =
      vecToComplex v * (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I) := by
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin]
  apply Complex.ext
  · simp only [vecToComplex, PiecewiseC1Arc.rotVec, Complex.mul_re, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
      Complex.add_im, Complex.mul_im, add_zero, mul_one]; ring
  · simp only [vecToComplex, PiecewiseC1Arc.rotVec, Complex.mul_im, Complex.add_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, mul_zero, sub_zero,
      Complex.add_im, Complex.mul_re, add_zero, mul_one]; ring

lemma tangentAngle_mem_Ioc (v : ℝ × ℝ) : tangentAngle v ∈ Set.Ioc (-Real.pi) Real.pi :=
  ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩

/-- Exact formula for `tangentAngle (rotVec θ v)` in terms of `tangentAngle v` and
`φ := Complex.arg (cos θ + sin θ i) ∈ (-π, π]`. -/
lemma tangentAngle_rotVec (θ : ℝ) {v : ℝ × ℝ} (hv : v ≠ (0, 0)) :
    let φ := Complex.arg (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I)
    let α := tangentAngle v
    tangentAngle (PiecewiseC1Arc.rotVec θ v) =
      if α + φ ≤ -Real.pi then α + φ + 2 * Real.pi
      else if Real.pi < α + φ then α + φ - 2 * Real.pi
      else α + φ := by
  intro φ α
  have hz : vecToComplex v ≠ 0 := vecToComplex_ne_zero hv
  have hnorm_pos : 0 < ‖vecToComplex v‖ := norm_pos_iff.mpr hz
  have hu_eq : Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I =
      Complex.cos (φ : ℂ) + Complex.sin (φ : ℂ) * Complex.I := by
    have h := Complex.norm_mul_cos_add_sin_mul_I (Complex.cos (θ : ℂ) + Complex.sin (θ : ℂ) * Complex.I)
    rw [Complex.norm_cos_add_sin_mul_I] at h
    simpa [φ] using h.symm
  have hprod : vecToComplex (PiecewiseC1Arc.rotVec θ v) =
      (‖vecToComplex v‖ : ℂ) * (Complex.cos ((α + φ : ℝ) : ℂ) + Complex.sin ((α + φ : ℝ) : ℂ) * Complex.I) := by
    rw [vecToComplex_rotVec, hu_eq]
    conv_lhs => rw [← Complex.norm_mul_cos_add_sin_mul_I (vecToComplex v)]
    change (‖vecToComplex v‖ : ℂ) * (Complex.cos (α : ℂ) + Complex.sin (α : ℂ) * Complex.I) *
        (Complex.cos (φ : ℂ) + Complex.sin (φ : ℂ) * Complex.I) = _
    rw [mul_assoc]
    congr 1
    rw [Complex.ofReal_add, Complex.cos_add, Complex.sin_add]
    ring_nf
    simp [Complex.I_sq]
    ring
  have hα_mem : α ∈ Set.Ioc (-Real.pi) Real.pi := tangentAngle_mem_Ioc v
  have hφ_mem : φ ∈ Set.Ioc (-Real.pi) Real.pi :=
    ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
  unfold tangentAngle
  rw [hprod, Complex.arg_real_mul _ hnorm_pos]
  split_ifs with h1 h2
  · have hcs : Complex.cos ((α + φ : ℝ) : ℂ) + Complex.sin ((α + φ : ℝ) : ℂ) * Complex.I =
        Complex.cos ((α + φ + 2 * Real.pi : ℝ) : ℂ) + Complex.sin ((α + φ + 2 * Real.pi : ℝ) : ℂ) * Complex.I := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_add_two_pi, Real.sin_add_two_pi]
    rw [hcs, Complex.arg_cos_add_sin_mul_I ⟨by linarith [hα_mem.1, hφ_mem.1], by linarith⟩]
  · have hcs : Complex.cos ((α + φ : ℝ) : ℂ) + Complex.sin ((α + φ : ℝ) : ℂ) * Complex.I =
        Complex.cos ((α + φ - 2 * Real.pi : ℝ) : ℂ) + Complex.sin ((α + φ - 2 * Real.pi : ℝ) : ℂ) * Complex.I := by
      rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_sub_two_pi, Real.sin_sub_two_pi]
    rw [hcs, Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith [hα_mem.2, hφ_mem.2]⟩]
  · rw [Complex.arg_cos_add_sin_mul_I ⟨by linarith, by linarith⟩]

/-! ### 3. Strictly Sorted Lists and Cyclic Permutations -/

/-- Two lists with the same membership that are both strictly increasing under `f : α → ℝ` are
equal. -/
lemma list_eq_of_pairwise_lt {α : Type*} {f : α → ℝ} :
    ∀ {L₁ L₂ : List α},
      L₁.Pairwise (fun a b => f a < f b) →
      L₂.Pairwise (fun a b => f a < f b) →
      (∀ x, x ∈ L₁ ↔ x ∈ L₂) → L₁ = L₂
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, hmem => absurd ((hmem b).mpr List.mem_cons_self) List.not_mem_nil
  | a :: _, [], _, _, hmem => absurd ((hmem a).mp List.mem_cons_self) List.not_mem_nil
  | a :: t₁, b :: t₂, h₁, h₂, hmem => by
    rw [List.pairwise_cons] at h₁ h₂
    have hab : a = b := by
      by_contra hne
      have ha : a ∈ t₂ := (List.mem_cons.mp ((hmem a).mp List.mem_cons_self)).resolve_left hne
      have hb : b ∈ t₁ :=
        (List.mem_cons.mp ((hmem b).mpr List.mem_cons_self)).resolve_left (Ne.symm hne)
      exact lt_asymm (h₁.1 b hb) (h₂.1 a ha)
    subst hab
    congr 1
    refine list_eq_of_pairwise_lt h₁.2 h₂.2 fun x => ?_
    have ha1 : a ∉ t₁ := fun ha => lt_irrefl (f a) (h₁.1 a ha)
    have ha2 : a ∉ t₂ := fun ha => lt_irrefl (f a) (h₂.1 a ha)
    constructor
    · intro hx
      have hne : x ≠ a := fun h => ha1 (h ▸ hx)
      exact (List.mem_cons.mp ((hmem x).mp (List.mem_cons_of_mem a hx))).resolve_left hne
    · intro hx
      have hne : x ≠ a := fun h => ha2 (h ▸ hx)
      exact (List.mem_cons.mp ((hmem x).mpr (List.mem_cons_of_mem a hx))).resolve_left hne

lemma pairwise_imp_of_mem {α : Type*} {R S : α → α → Prop} :
    ∀ {L : List α}, L.Pairwise R → (∀ x ∈ L, ∀ y ∈ L, R x y → S x y) → L.Pairwise S
  | [], _, _ => List.Pairwise.nil
  | a :: t, h, himp => by
    rw [List.pairwise_cons] at h ⊢
    exact ⟨fun b hb => himp a List.mem_cons_self b (List.mem_cons_of_mem a hb) (h.1 b hb),
      pairwise_imp_of_mem h.2 fun x hx y hy =>
        himp x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy)⟩

/-- Cyclic successor map of a list `L`: maps `L[i] ↦ L[(i + 1) % L.length]` for `x ∈ L` and fixes
all elements outside `L`. -/
def cycleOfList {α : Type*} [DecidableEq α] (L : List α) (x : α) : α :=
  if h : x ∈ L then
    L[(L.idxOf x + 1) % L.length]'(Nat.mod_lt _ (List.length_pos_of_mem h))
  else x

/-- Inverse cyclic predecessor map of a list `L`: maps `L[i] ↦ L[(i + L.length - 1) % L.length]`. -/
def cycleOfListInv {α : Type*} [DecidableEq α] (L : List α) (x : α) : α :=
  if h : x ∈ L then
    L[(L.idxOf x + L.length - 1) % L.length]'(Nat.mod_lt _ (List.length_pos_of_mem h))
  else x

lemma cycleOfList_getElem {α : Type*} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    (i : ℕ) (hi : i < L.length) :
    cycleOfList L (L[i]'hi) = L[(i + 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
  have hmem : L[i]'hi ∈ L := List.getElem_mem hi
  simp only [cycleOfList, dif_pos hmem, hnd.idxOf_getElem]

lemma cycleOfListInv_getElem {α : Type*} [DecidableEq α] {L : List α} (hnd : L.Nodup)
    (i : ℕ) (hi : i < L.length) :
    cycleOfListInv L (L[i]'hi) = L[(i + L.length - 1) % L.length]'(Nat.mod_lt _ (by omega)) := by
  have hmem : L[i]'hi ∈ L := List.getElem_mem hi
  simp only [cycleOfListInv, dif_pos hmem, hnd.idxOf_getElem]

lemma cycleOfList_mem_iff {α : Type*} [DecidableEq α] {L : List α} (x : α) :
    cycleOfList L x ∈ L ↔ x ∈ L := by
  unfold cycleOfList
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => List.getElem_mem _⟩
  · exact Iff.rfl

lemma cycleOfListInv_mem_iff {α : Type*} [DecidableEq α] {L : List α} (x : α) :
    cycleOfListInv L x ∈ L ↔ x ∈ L := by
  unfold cycleOfListInv
  split_ifs with h
  · exact ⟨fun _ => h, fun _ => List.getElem_mem _⟩
  · exact Iff.rfl

lemma cycleOfListInv_cycleOfList {α : Type*} [DecidableEq α] {L : List α} (hnd : L.Nodup) (x : α) :
    cycleOfListInv L (cycleOfList L x) = x := by
  by_cases h : x ∈ L
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    rw [cycleOfList_getElem hnd i hi, cycleOfListInv_getElem hnd _ (Nat.mod_lt _ (by omega))]
    congr 1
    by_cases hlast : i + 1 = L.length
    · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega : L.length - 1 < L.length)]
      omega
    · rw [Nat.mod_eq_of_lt (by omega : i + 1 < L.length),
        show i + 1 + L.length - 1 = i + L.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  · simp [cycleOfList, cycleOfListInv, h]

lemma cycleOfList_cycleOfListInv {α : Type*} [DecidableEq α] {L : List α} (hnd : L.Nodup) (x : α) :
    cycleOfList L (cycleOfListInv L x) = x := by
  by_cases h : x ∈ L
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem h
    rw [cycleOfListInv_getElem hnd i hi, cycleOfList_getElem hnd _ (Nat.mod_lt _ (by omega))]
    congr 1
    by_cases h0 : i = 0
    · subst h0
      rw [zero_add, Nat.mod_eq_of_lt (by omega : L.length - 1 < L.length),
        show L.length - 1 + 1 = L.length by omega, Nat.mod_self]
    · rw [show i + L.length - 1 = (i - 1) + L.length by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt (by omega : i - 1 < L.length),
        show i - 1 + 1 = i by omega, Nat.mod_eq_of_lt hi]
  · simp [cycleOfList, cycleOfListInv, h]

/-- **Cyclic-shift invariance of `cycleOfList`:** rotating a `Nodup` list `A ++ B` to `B ++ A`
induces the exact same cyclic permutation. -/
lemma cycleOfList_append_comm {α : Type*} [DecidableEq α] {A B : List α}
    (hnd : (A ++ B).Nodup) (x : α) :
    cycleOfList (B ++ A) x = cycleOfList (A ++ B) x := by
  have hnd' : (B ++ A).Nodup := (List.perm_append_comm.nodup_iff).mp hnd
  by_cases hA : x ∈ A
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hA
    have hAB : (A ++ B)[i]'(by simp; omega) = A[i]'hi := List.getElem_append_left hi
    have hBA : (B ++ A)[B.length + i]'(by simp; omega) = A[i]'hi := by
      rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp
    have hlhs : cycleOfList (B ++ A) (A[i]'hi) =
        (B ++ A)[(B.length + i + 1) % (B ++ A).length]'(Nat.mod_lt _ (by simp; omega)) := by
      rw [← hBA]; exact cycleOfList_getElem hnd' (B.length + i) (by simp; omega)
    have hrhs : cycleOfList (A ++ B) (A[i]'hi) =
        (A ++ B)[(i + 1) % (A ++ B).length]'(Nat.mod_lt _ (by simp; omega)) := by
      rw [← hAB]; exact cycleOfList_getElem hnd i (by simp; omega)
    rw [hlhs, hrhs]
    simp only [List.length_append]
    by_cases hlast : i + 1 < A.length
    · simp only [Nat.mod_eq_of_lt (by omega : B.length + i + 1 < B.length + A.length),
        Nat.mod_eq_of_lt (by omega : i + 1 < A.length + B.length)]
      rw [List.getElem_append_right (by omega), List.getElem_append_left hlast]
      congr 1; omega
    · have hi_eq : i + 1 = A.length := by omega
      cases B with
      | nil => simp [hi_eq]
      | cons b bs =>
        have h1 : (List.length (b :: bs) + i + 1) % (List.length (b :: bs) + A.length) = 0 := by
          rw [show List.length (b :: bs) + i + 1 = List.length (b :: bs) + A.length by omega,
            Nat.mod_self]
        have h2 : (i + 1) % (A.length + List.length (b :: bs)) = A.length := by
          rw [hi_eq, Nat.mod_eq_of_lt (by simp)]
        simp only [h1, h2, List.cons_append, List.getElem_cons_zero]
        rw [List.getElem_append_right le_rfl]; simp
  · by_cases hB : x ∈ B
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hB
      have hBA : (B ++ A)[j]'(by simp; omega) = B[j]'hj := List.getElem_append_left hj
      have hAB : (A ++ B)[A.length + j]'(by simp; omega) = B[j]'hj := by
        rw [List.getElem_append_right (Nat.le_add_right _ _)]; simp
      have hlhs : cycleOfList (B ++ A) (B[j]'hj) =
          (B ++ A)[(j + 1) % (B ++ A).length]'(Nat.mod_lt _ (by simp; omega)) := by
        rw [← hBA]; exact cycleOfList_getElem hnd' j (by simp; omega)
      have hrhs : cycleOfList (A ++ B) (B[j]'hj) =
          (A ++ B)[(A.length + j + 1) % (A ++ B).length]'(Nat.mod_lt _ (by simp; omega)) := by
        rw [← hAB]; exact cycleOfList_getElem hnd (A.length + j) (by simp; omega)
      rw [hlhs, hrhs]
      simp only [List.length_append]
      by_cases hlast : j + 1 < B.length
      · simp only [Nat.mod_eq_of_lt (by omega : j + 1 < B.length + A.length),
          Nat.mod_eq_of_lt (by omega : A.length + j + 1 < A.length + B.length)]
        rw [List.getElem_append_left hlast, List.getElem_append_right (by omega)]
        congr 1; omega
      · have hj_eq : j + 1 = B.length := by omega
        cases A with
        | nil => simp [hj_eq]
        | cons a as =>
          have h1 : (j + 1) % (B.length + List.length (a :: as)) = B.length := by
            rw [hj_eq, Nat.mod_eq_of_lt (by simp)]
          have h2 : (List.length (a :: as) + j + 1) % (List.length (a :: as) + B.length) = 0 := by
            rw [show List.length (a :: as) + j + 1 = List.length (a :: as) + B.length by omega,
              Nat.mod_self]
          simp only [h1, h2, List.cons_append, List.getElem_cons_zero]
          rw [List.getElem_append_right le_rfl]; simp
    · have h1 : x ∉ B ++ A := by simp [hA, hB]
      have h2 : x ∉ A ++ B := by simp [hA, hB]
      simp [cycleOfList, h1, h2]

end

end SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
