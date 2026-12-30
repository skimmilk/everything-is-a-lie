/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import SymmetryPhysics.YangMills2D.LargeN.PiecewiseC1CornersApproximation.CornerPolyEmbeddings

/-!
# Genuine Mixed Curved-Plus-Corners Witnesses

Constructs and verifies two genuine mixed curved-plus-corners `GenericPiecewiseC1Loop` witnesses
that are neither polygonal nor smooth `C¹`:

1. **D-Shape (`dShapeLoop r hr`):**
   upper semicircular arc `(r cos(π t), r sin(π t))` closed by the straight diameter
   `(-r + 2 r t, 0)` (`m = 2`, `K = 0`):
   - two genuine `90°` sharp non-smooth corners (`cross2 v_out v_in = 2 π r² ≠ 0`),
   - exact Green's-theorem signed area `curvedSignedArea (dShapeLoop r hr) = π * r ^ 2 / 2`,
   - exact 2D Lebesgue measure `volume (dShapeInterior r) = ENNReal.ofReal (π * r ^ 2 / 2)`,
   - exact master-field limit `Real.exp (-π * r ^ 2 / 4)` for every corner-preserving partition
     sequence with `mesh → 0`.

2. **Curved-Lobe Bowtie (`curvedBowtieLoop`):**
   genuine **self-crossing** mixed curved-plus-corners loop (`m = 4`, `K = 1` transverse crossing
   at `(0, 0)`):
   - piece `0`: right semicircular arc `(1 + sin(π t), -cos(π t))` (`(1, -1) → (1, 1)`),
   - pieces `1, 2, 3`: three straight edges `(1, 1) → (-1, -1) → (-1, 1) → (1, -1)`,
   - four genuine sharp non-smooth corners (`cross2 v_out v_in = 2 π, 2 π, -4, -4 ≠ 0`),
   - exact bounded face areas `1 + π / 2` (right curved lobe) and `1` (left triangle),
   - exact intrinsic master field `Real.exp (-1 - π / 4)`,
   - full corner-preserving approximation convergence (`N → ∞` first, then `mesh → 0` second) of
     every individual face area and master field to `Real.exp (-1 - π / 4)`.
-/

namespace SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation

open scoped BigOperators Real
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.PlanarMapTriangulation
open SymmetryPhysics.YangMills2D.PiecewiseC1MasterField
open SymmetryPhysics.YangMills2D.PolygonalPlanarMasterField

noncomputable section

open Classical

/-! ### 1. Mixed Witness A: D-Shape (Semicircle + Straight Diameter, 2 `90°` Corners, `K = 0`) -/

/-- Position map of the two pieces of the D-shape of radius `r > 0`:
piece `0` is the upper semicircle `(r cos(π t), r sin(π t))`, piece `1` is the straight diameter
`(-r + 2 r t, 0)`. -/
def dShapePos (r : ℝ) : Fin 2 → ℝ → ℝ × ℝ
  | ⟨0, _⟩, t => (r * Real.cos (π * t), r * Real.sin (π * t))
  | ⟨1, _⟩, t => (-r + 2 * r * t, 0)

/-- Velocity map of the two pieces of the D-shape of radius `r > 0`. -/
def dShapeVel (r : ℝ) : Fin 2 → ℝ → ℝ × ℝ
  | ⟨0, _⟩, t => (-π * r * Real.sin (π * t), π * r * Real.cos (π * t))
  | ⟨1, _⟩, _ => (2 * r, 0)

/-- Open interior of the D-shape of radius `r > 0`: `{ (x, y) | x² + y² < r² ∧ 0 < y }`. -/
def dShapeInterior (r : ℝ) : Set (ℝ × ℝ) :=
  {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 < r ^ 2 ∧ 0 < p.2}

/-- D-shape loop of radius `r > 0` (semicircle + straight diameter, two `90°` corners, `K = 0`)
as a `GenericPiecewiseC1Loop`. -/
def dShapeLoop (r : ℝ) (hr : 0 < r) : GenericPiecewiseC1Loop where
  numPieces := 2
  numPieces_pos := by decide
  piecePos := dShapePos r
  pieceVel := dShapeVel r
  piece_hasDeriv k t _ := by
    fin_cases k
    · have hπ : HasDerivAt (fun s : ℝ => π * s) π t := by simpa using (hasDerivAt_id t).const_mul π
      exact ⟨(hπ.cos.const_mul r).congr_deriv (by dsimp only [dShapeVel]; ring),
             (hπ.sin.const_mul r).congr_deriv (by dsimp only [dShapeVel]; ring)⟩
    · exact ⟨(((hasDerivAt_id t).const_mul (2 * r)).const_add (-r)).congr_deriv (by dsimp only [dShapeVel]; ring),
             hasDerivAt_const t (0 : ℝ)⟩
  piece_contVel k := by
    fin_cases k
    · exact ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).prodMk
        (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)))).continuousOn
    · exact continuousOn_const
  piece_vel_ne_zero k t _ h0 := by
    fin_cases k
    · have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0
      dsimp only [dShapeVel] at h1 h2
      have hsq : (-π * r * Real.sin (π * t)) ^ 2 + (π * r * Real.cos (π * t)) ^ 2 = (π * r) ^ 2 := by
        linear_combination (π * r) ^ 2 * Real.sin_sq_add_cos_sq (π * t)
      have hpos : 0 < (π * r) ^ 2 := by positivity
      rw [h1, h2] at hsq; norm_num at hsq; linarith
    · have h1 := congrArg Prod.fst h0; dsimp only [dShapeVel] at h1; linarith
  piece_join k := by
    fin_cases k
    · ext <;> simp [dShapePos, finNext]
    · ext <;> simp [dShapePos, finNext]; ring
  no_cusp k := by
    fin_cases k
    · intro v_out v_in hcr
      exfalso; dsimp only [v_out, v_in, dShapeVel, finPrev, cross2] at hcr
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, mul_zero, Real.sin_zero, Real.cos_zero] at hcr
      have hpos : 0 < 2 * π * r ^ 2 := by positivity
      linarith
    · intro v_out v_in hcr
      exfalso; dsimp only [v_out, v_in, dShapeVel, finPrev, cross2] at hcr
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, mul_one, Real.sin_pi, Real.cos_pi] at hcr
      have hpos : 0 < 2 * π * r ^ 2 := by positivity
      linarith
  crossings := []
  crossings_spec _ hc := by cases hc
  crossingParams_nodup := by simp
  selfIntersections_complete := by
    intro k₁ k₂ t₁ t₂ ht1_0 ht1_1 ht2_0 ht2_1 hlt heq
    exfalso
    have hx := congrArg Prod.fst heq; have hy := congrArg Prod.snd heq
    fin_cases k₁ <;> fin_cases k₂
    · simp only [Nat.cast_zero, zero_add] at hlt
      dsimp only [dShapePos] at hx
      have hcos : Real.cos (π * t₁) = Real.cos (π * t₂) := mul_left_cancel₀ hr.ne' hx
      have h1 : π * t₁ ∈ Set.Icc (0 : ℝ) π := ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      have h2 : π * t₂ ∈ Set.Icc (0 : ℝ) π := ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      have heqπ : π * t₁ = π * t₂ := Real.injOn_cos h1 h2 hcos
      have : t₁ = t₂ := mul_left_cancel₀ Real.pi_ne_zero heqπ
      linarith
    · dsimp only [dShapePos] at hx hy
      have hsin0 : Real.sin (π * t₁) = 0 := (mul_eq_zero.mp hy).resolve_left hr.ne'
      rcases eq_or_lt_of_le ht1_0 with rfl | ht1_pos
      · simp only [mul_zero, Real.cos_zero, mul_one] at hx; nlinarith
      · have hpos : 0 < Real.sin (π * t₁) :=
          Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos ht1_pos) (by nlinarith [Real.pi_pos])
        linarith
    · simp only [Nat.cast_zero, Nat.cast_one, zero_add] at hlt; linarith
    · simp only [Nat.cast_one] at hlt
      dsimp only [dShapePos] at hx; nlinarith

/-- Both corners of `dShapeLoop r hr` are genuine `90°` sharp non-smooth corners (`cross2 ≠ 0`). -/
theorem dShapeLoop_genuine_corners (r : ℝ) (hr : 0 < r) (k : Fin 2) :
    let γ := dShapeLoop r hr
    let v_out := γ.pieceVel k 0
    let v_in := (-((γ.pieceVel (finPrev γ.numPieces_pos k) 1).1),
                 -((γ.pieceVel (finPrev γ.numPieces_pos k) 1).2))
    cross2 v_out v_in = 2 * π * r ^ 2 ∧ cross2 v_out v_in ≠ 0 := by
  have hpos : 0 < 2 * π * r ^ 2 := by positivity
  fin_cases k
  · constructor
    · dsimp only [dShapeLoop, dShapeVel, finPrev, cross2]
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, mul_zero, Real.sin_zero, Real.cos_zero]; ring
    · intro h; dsimp only [dShapeLoop, dShapeVel, finPrev, cross2] at h
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, mul_zero, Real.sin_zero, Real.cos_zero] at h
      linarith
  · constructor
    · dsimp only [dShapeLoop, dShapeVel, finPrev, cross2]
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, mul_one, Real.sin_pi, Real.cos_pi]; ring
    · intro h; dsimp only [dShapeLoop, dShapeVel, finPrev, cross2] at h
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, mul_one, Real.sin_pi, Real.cos_pi] at h
      linarith

/-- Exact Green's-theorem signed area of the D-shape: `curvedSignedArea (dShapeLoop r hr) = π * r ^ 2 / 2`. -/
theorem dShapeLoop_curvedSignedArea (r : ℝ) (hr : 0 < r) :
    (dShapeLoop r hr).curvedSignedArea = π * r ^ 2 / 2 := by
  unfold GenericPiecewiseC1Loop.curvedSignedArea
  change ∑ k : Fin 2, (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1, cross2 (dShapePos r k t) (dShapeVel r k t) = _
  rw [Fin.sum_univ_two]
  have h0 : (fun t : ℝ => cross2 (dShapePos r 0 t) (dShapeVel r 0 t)) = fun _ => π * r ^ 2 := funext fun t => by
    change cross2 (r * Real.cos (π * t), r * Real.sin (π * t))
      (-π * r * Real.sin (π * t), π * r * Real.cos (π * t)) = _
    unfold cross2; linear_combination π * r ^ 2 * Real.sin_sq_add_cos_sq (π * t)
  have h1 : (fun t : ℝ => cross2 (dShapePos r 1 t) (dShapeVel r 1 t)) = fun _ => 0 := funext fun t => by
    change cross2 (-r + 2 * r * t, 0) (2 * r, 0) = 0; unfold cross2; ring
  rw [h0, h1, intervalIntegral.integral_const, intervalIntegral.integral_const]; simp; ring

/-- Exact 2D Lebesgue measure of the open D-shape interior: `volume (dShapeInterior r) = ENNReal.ofReal (π * r ^ 2 / 2)`. -/
theorem volume_dShapeInterior (r : ℝ) (hr : 0 < r) :
    volume (dShapeInterior r) = ENNReal.ofReal (π * r ^ 2 / 2) := by
  have hmeas : MeasurableSet (dShapeInterior r) := by
    refine (IsOpen.measurableSet ?_)
    unfold dShapeInterior
    exact (isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const).inter
      (isOpen_lt continuous_const continuous_snd)
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  have hslice : ∀ x : ℝ, volume (Prod.mk x ⁻¹' dShapeInterior r) =
      ENNReal.ofReal ((Set.Icc (-r) r).indicator (fun x => Real.sqrt (r ^ 2 - x ^ 2)) x) := by
    intro x
    by_cases hx : x ∈ Set.Icc (-r) r
    · rw [Set.indicator_of_mem hx]
      have hpre : Prod.mk x ⁻¹' dShapeInterior r = Set.Ioo (0 : ℝ) (Real.sqrt (r ^ 2 - x ^ 2)) := by
        ext y; simp only [Set.mem_preimage, dShapeInterior, Set.mem_ofPred_eq, Set.mem_Ioo]
        constructor
        · rintro ⟨h1, h2⟩
          exact ⟨h2, (Real.lt_sqrt h2.le).mpr (by linarith)⟩
        · rintro ⟨h1, h2⟩
          refine ⟨?_, h1⟩
          have hsq := (Real.lt_sqrt h1.le).mp h2; linarith
      rw [hpre, Real.volume_Ioo, sub_zero]
    · rw [Set.indicator_of_notMem hx]
      have hpre : Prod.mk x ⁻¹' dShapeInterior r = ∅ := by
        ext y; simp only [Set.mem_preimage, dShapeInterior, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨h1, _⟩
        have hlt : x ^ 2 < r ^ 2 := by nlinarith [sq_nonneg y]
        have habs : |x| < r := by
          have := (sq_lt_sq.mp hlt); rwa [abs_of_pos hr] at this
        exact hx ⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩
      rw [hpre, measure_empty, ENNReal.ofReal_zero]
  simp_rw [hslice]
  have hcont_sq : Continuous (fun x : ℝ => Real.sqrt (r ^ 2 - x ^ 2)) := by fun_prop
  have hint : Integrable ((Set.Icc (-r) r).indicator fun x : ℝ => Real.sqrt (r ^ 2 - x ^ 2)) volume :=
    hcont_sq.continuousOn.integrableOn_Icc.integrable_indicator measurableSet_Icc
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun x => Set.indicator_nonneg (fun _ _ => Real.sqrt_nonneg _) x)]
  congr 1
  have hind_eq : ∫ x, (Set.Icc (-r) r).indicator (fun x : ℝ => Real.sqrt (r ^ 2 - x ^ 2)) x =
      ∫ x in (-r)..r, Real.sqrt (r ^ 2 - x ^ 2) := by
    rw [intervalIntegral.integral_of_le (by linarith : -r ≤ r),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc, MeasureTheory.integral_indicator measurableSet_Icc]
  rw [hind_eq]
  -- Evaluate `∫ x in (-r)..r, √(r² - x²) = π r² / 2` via exact antiderivative FTC!
  let F : ℝ → ℝ := fun x => (1 / 2 : ℝ) * (x * Real.sqrt (r ^ 2 - x ^ 2) + r ^ 2 * Real.arcsin (x / r))
  have hF_cont : ContinuousOn F (Set.Icc (-r) r) := by
    dsimp only [F]; fun_prop
  have hF_deriv : ∀ x ∈ Set.Ioo (-r) r, HasDerivAt F (Real.sqrt (r ^ 2 - x ^ 2)) x := by
    intro x hx
    have hpos : 0 < r ^ 2 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hsq_pos : 0 < Real.sqrt (r ^ 2 - x ^ 2) := Real.sqrt_pos.mpr hpos
    have hsub_d : HasDerivAt (fun s : ℝ => r ^ 2 - s ^ 2) (-2 * x) x :=
      ((hasDerivAt_pow 2 x).const_sub (r ^ 2)).congr_deriv (by ring)
    have hsqrt_d : HasDerivAt (fun s : ℝ => Real.sqrt (r ^ 2 - s ^ 2)) (-x / Real.sqrt (r ^ 2 - x ^ 2)) x :=
      (hsub_d.sqrt hpos.ne').congr_deriv (by field_simp [hsq_pos.ne'])
    have h1_d := ((hasDerivAt_id x).mul hsqrt_d)
    have hdiv_d : HasDerivAt (fun s : ℝ => s / r) (1 / r) x := (hasDerivAt_id x).div_const r
    have hlt1 : (x / r) ^ 2 < 1 := by
      rw [div_pow, div_lt_one (sq_pos_of_pos hr)]; nlinarith [hx.1, hx.2]
    have hne1 : x / r ≠ -1 := fun h => by rw [h] at hlt1; norm_num at hlt1
    have hne2 : x / r ≠ 1 := fun h => by rw [h] at hlt1; norm_num at hlt1
    have harc_d := ((Real.hasDerivAt_arcsin hne1 hne2).comp x hdiv_d).const_mul (r ^ 2)
    have hF_d := (h1_d.add harc_d).const_mul (1 / 2 : ℝ)
    refine hF_d.congr_deriv ?_
    have h1sub : Real.sqrt (1 - (x / r) ^ 2) = Real.sqrt (r ^ 2 - x ^ 2) / r := by
      rw [show (1 - (x / r) ^ 2 : ℝ) = (r ^ 2 - x ^ 2) / r ^ 2 by field_simp [hr.ne'],
        Real.sqrt_div hpos.le, Real.sqrt_sq hr.le]
    rw [h1sub]
    have hsq_sq : Real.sqrt (r ^ 2 - x ^ 2) ^ 2 = r ^ 2 - x ^ 2 := Real.sq_sqrt hpos.le
    dsimp only [id]; field_simp [hsq_pos.ne', hr.ne']; nlinarith only [hsq_sq]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le (by linarith : -r ≤ r) hF_cont hF_deriv
    (hcont_sq.intervalIntegrable (-r) r)]
  dsimp only [F]
  rw [show r ^ 2 - (-r) ^ 2 = 0 by ring, sub_self, Real.sqrt_zero,
    div_self hr.ne', show (-r) / r = -1 by field_simp [hr.ne'],
    Real.arcsin_one, Real.arcsin_neg, Real.arcsin_one]
  ring

/-- **Mixed Curved-Plus-Corners Simple Witness (`dShapeLoop r hr` → `Real.exp (-π * r ^ 2 / 4)`):**
2 genuine `90°` corners, exact Green & 2D Lebesgue area `π * r ^ 2 / 2`, exact intrinsic master
field `Real.exp (-π * r ^ 2 / 4)`, and convergence for every corner-preserving partition sequence. -/
theorem dShapeLoop_masterField (r : ℝ) (hr : 0 < r) :
    let γ := dShapeLoop r hr
    γ.crossings = [] ∧
    γ.curvedSignedArea = π * r ^ 2 / 2 ∧
    volume (dShapeInterior r) = ENNReal.ofReal (π * r ^ 2 / 2) ∧
    γ.toPlanarMap.masterField γ.canonicalWalk = Real.exp (-π * r ^ 2 / 4) ∧
    ∀ (partSeq : ℕ → CornerPreservingPartition 2),
      Tendsto (fun n : ℕ => (partSeq n).mesh (by decide : 0 < 2)) atTop (nhds 0) →
      ∃ (N_stab : ℕ) (hcert : (n : ℕ) → N_stab ≤ n → γ.InscribedGenericCert (partSeq n)),
        (∀ (n : ℕ) (hn : N_stab ≤ n),
          let P := γ.inscribedPolygon (partSeq n) (hcert n hn)
          Tendsto (fun N : ℕ => P.toPlanarMap.uNLoopExpect N [P.canonicalWalk])
            atTop (nhds ((P.toPlanarMap.masterField P.canonicalWalk : ℝ) : ℂ)) ∧
          Tendsto (fun N : ℕ => if h2 : 2 ≤ N then P.toPlanarMap.suNLoopExpect N h2 [P.canonicalWalk] else 0)
            atTop (nhds ((P.toPlanarMap.masterField P.canonicalWalk : ℝ) : ℂ))) ∧
        Tendsto (fun n : ℕ =>
            if hn : N_stab ≤ n then
              (γ.inscribedPolygon (partSeq n) (hcert n hn)).toPlanarMap.masterField
                (γ.inscribedPolygon (partSeq n) (hcert n hn)).canonicalWalk
            else 0)
          atTop (nhds (Real.exp (-π * r ^ 2 / 4))) := by
  set γ := dShapeLoop r hr
  have hA : γ.curvedSignedArea = π * r ^ 2 / 2 := dShapeLoop_curvedSignedArea r hr
  have hexp : Real.exp (-|γ.curvedSignedArea| / 2) = Real.exp (-π * r ^ 2 / 4) := by
    rw [hA, abs_of_pos (by positivity)]; congr 1; ring
  refine ⟨rfl, hA, volume_dShapeInterior r hr, (γ.masterField_simple_eq_exp rfl).trans hexp, fun partSeq hmesh => ?_⟩
  obtain ⟨N_s, hcert, hN, hlim⟩ := γ.tendsto_simple_piecewiseC1_masterField rfl partSeq hmesh
  exact ⟨N_s, hcert, hN, hexp ▸ hlim⟩

/-! ### 2. Mixed Witness B: Curved-Lobe Bowtie (Semicircle + 3 Straight Edges, 4 Corners, `K = 1`) -/

/-- Position map of the four pieces of the self-crossing curved-lobe bowtie:
piece `0` is the right semicircle `(1 + sin(π t), -cos(π t))` from `(1, -1)` to `(1, 1)`,
pieces `1, 2, 3` are straight edges `(1, 1) → (-1, -1) → (-1, 1) → (1, -1)`. -/
def curvedBowtiePos : Fin 4 → ℝ → ℝ × ℝ
  | ⟨0, _⟩, t => (1 + Real.sin (π * t), -Real.cos (π * t))
  | ⟨1, _⟩, t => (1 - 2 * t, 1 - 2 * t)
  | ⟨2, _⟩, t => (-1, -1 + 2 * t)
  | ⟨3, _⟩, t => (-1 + 2 * t, 1 - 2 * t)

/-- Velocity map of the four pieces of the curved-lobe bowtie. -/
def curvedBowtieVel : Fin 4 → ℝ → ℝ × ℝ
  | ⟨0, _⟩, t => (π * Real.cos (π * t), π * Real.sin (π * t))
  | ⟨1, _⟩, _ => (-2, -2)
  | ⟨2, _⟩, _ => (0, 2)
  | ⟨3, _⟩, _ => (2, -2)

/-- Genuine self-crossing mixed curved-plus-corners loop (`curvedBowtieLoop`):
1 curved semicircular piece + 3 straight pieces, 4 sharp corners, and 1 transverse crossing
`((1, 1/2), (3, 1/2))` at `(0, 0)`. -/
def curvedBowtieLoop : GenericPiecewiseC1Loop where
  numPieces := 4
  numPieces_pos := by decide
  piecePos := curvedBowtiePos
  pieceVel := curvedBowtieVel
  piece_hasDeriv k t _ := by
    fin_cases k
    · have hπ : HasDerivAt (fun s : ℝ => π * s) π t := by simpa using (hasDerivAt_id t).const_mul π
      exact ⟨(hπ.sin.const_add 1).congr_deriv (by dsimp only [curvedBowtieVel]; ring),
             (hπ.cos.neg).congr_deriv (by dsimp only [curvedBowtieVel]; ring)⟩
    · exact ⟨(((hasDerivAt_id t).const_mul 2).const_sub 1).congr_deriv (by dsimp only [curvedBowtieVel]; ring),
             (((hasDerivAt_id t).const_mul 2).const_sub 1).congr_deriv (by dsimp only [curvedBowtieVel]; ring)⟩
    · exact ⟨hasDerivAt_const t (-1 : ℝ),
             (((hasDerivAt_id t).const_mul 2).const_add (-1)).congr_deriv (by dsimp only [curvedBowtieVel]; ring)⟩
    · exact ⟨(((hasDerivAt_id t).const_mul 2).const_add (-1)).congr_deriv (by dsimp only [curvedBowtieVel]; ring),
             (((hasDerivAt_id t).const_mul 2).const_sub 1).congr_deriv (by dsimp only [curvedBowtieVel]; ring)⟩
  piece_contVel k := by
    fin_cases k
    · exact ((continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).prodMk
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))).continuousOn
    · exact continuousOn_const
    · exact continuousOn_const
    · exact continuousOn_const
  piece_vel_ne_zero k t _ h0 := by
    fin_cases k
    · have h1 := congrArg Prod.fst h0; have h2 := congrArg Prod.snd h0
      dsimp only [curvedBowtieVel] at h1 h2
      have hsq : (π * Real.cos (π * t)) ^ 2 + (π * Real.sin (π * t)) ^ 2 = π ^ 2 := by
        linear_combination π ^ 2 * Real.cos_sq_add_sin_sq (π * t)
      have hpos : 0 < π ^ 2 := by positivity
      rw [h1, h2] at hsq; norm_num at hsq; linarith
    · have h1 := congrArg Prod.fst h0; dsimp only [curvedBowtieVel] at h1; norm_num at h1
    · have h2 := congrArg Prod.snd h0; dsimp only [curvedBowtieVel] at h2; norm_num at h2
    · have h1 := congrArg Prod.fst h0; dsimp only [curvedBowtieVel] at h1; norm_num at h1
  piece_join k := by
    fin_cases k <;> (ext <;> simp [curvedBowtiePos, finNext, Real.sin_pi, Real.cos_pi] <;> norm_num)
  no_cusp k := by
    fin_cases k
    · intro v_out v_in hcr; exfalso
      dsimp only [v_out, v_in, curvedBowtieVel, finPrev, cross2] at hcr
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, mul_zero, Real.cos_zero, Real.sin_zero] at hcr
      linarith [Real.pi_pos]
    · intro v_out v_in hcr; exfalso
      dsimp only [v_out, v_in, curvedBowtieVel, finPrev, cross2] at hcr
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod, mul_one, Real.cos_pi, Real.sin_pi] at hcr
      linarith [Real.pi_pos]
    · intro v_out v_in hcr; exfalso
      dsimp only [v_out, v_in, curvedBowtieVel, finPrev, cross2] at hcr
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod] at hcr; norm_num at hcr
    · intro v_out v_in hcr; exfalso
      dsimp only [v_out, v_in, curvedBowtieVel, finPrev, cross2] at hcr
      simp only [Nat.reduceAdd, Nat.reduceSub, Nat.reduceMod] at hcr; norm_num at hcr
  crossings := [(((1 : Fin 4), (1 / 2 : ℝ)), ((3 : Fin 4), (1 / 2 : ℝ)))]
  crossings_spec c hc := by
    rw [List.mem_singleton.mp hc]
    refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_⟩
    · ext <;> simp [curvedBowtiePos]
    · unfold cross2 curvedBowtieVel; norm_num
  crossingParams_nodup := by simp
  selfIntersections_complete := by
    intro k₁ k₂ t₁ t₂ ht1_0 ht1_1 ht2_0 ht2_1 hlt heq
    have hx := congrArg Prod.fst heq; have hy := congrArg Prod.snd heq
    have hsin_nn : ∀ t : ℝ, 0 ≤ t → t < 1 → 0 ≤ Real.sin (π * t) := fun t h0 h1 =>
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le h0) (by nlinarith [Real.pi_pos])
    fin_cases k₁ <;> fin_cases k₂
    · simp only [Nat.cast_zero, zero_add] at hlt
      dsimp only [curvedBowtiePos] at hy
      have hcos : Real.cos (π * t₁) = Real.cos (π * t₂) := by linarith
      have h1 : π * t₁ ∈ Set.Icc (0 : ℝ) π := ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      have h2 : π * t₂ ∈ Set.Icc (0 : ℝ) π := ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
      have : t₁ = t₂ := mul_left_cancel₀ Real.pi_ne_zero (Real.injOn_cos h1 h2 hcos)
      linarith
    · exfalso; dsimp only [curvedBowtiePos] at hx hy
      have hsn := hsin_nn t₁ ht1_0 ht1_1
      have ht2_0' : t₂ = 0 := by linarith
      rw [ht2_0'] at hx hy
      have hcos1 : Real.cos (π * t₁) = -1 := by linarith
      have hlt_pi : π * t₁ < π := by nlinarith [Real.pi_pos]
      have hge_0 : 0 ≤ π * t₁ := by nlinarith [Real.pi_pos]
      have hcos_gt : -1 < Real.cos (π * t₁) := by
        have := Real.strictAntiOn_cos ⟨hge_0, hlt_pi.le⟩ ⟨Real.pi_pos.le, le_rfl⟩ hlt_pi
        rwa [Real.cos_pi] at this
      linarith
    · exfalso; dsimp only [curvedBowtiePos] at hx
      have hsn := hsin_nn t₁ ht1_0 ht1_1; linarith
    · exfalso; dsimp only [curvedBowtiePos] at hx
      have hsn := hsin_nn t₁ ht1_0 ht1_1; linarith
    · exfalso; simp at hlt; linarith
    · exfalso; dsimp only [curvedBowtiePos] at hx; simp at hlt; linarith
    · exfalso; dsimp only [curvedBowtiePos] at hx hy; linarith
    · dsimp only [curvedBowtiePos] at hx hy
      have h1 : t₁ = 1 / 2 := by linarith
      have h2 : t₂ = 1 / 2 := by linarith
      simp [h1, h2]
    · exfalso; simp at hlt; linarith
    · exfalso; simp at hlt; linarith
    · exfalso; dsimp only [curvedBowtiePos] at hy; simp at hlt; linarith
    · exfalso; dsimp only [curvedBowtiePos] at hx hy; linarith
    · exfalso; simp at hlt; linarith
    · exfalso; simp at hlt; linarith
    · exfalso; simp at hlt; linarith
    · exfalso; dsimp only [curvedBowtiePos] at hx; simp at hlt; linarith

/-- All 4 corners of `curvedBowtieLoop` are genuine sharp non-smooth corners (`cross2 ≠ 0`). -/
theorem curvedBowtieLoop_genuine_corners (k : Fin 4) :
    let γ := curvedBowtieLoop
    let v_out := γ.pieceVel k 0
    let v_in := (-((γ.pieceVel (finPrev γ.numPieces_pos k) 1).1),
                 -((γ.pieceVel (finPrev γ.numPieces_pos k) 1).2))
    cross2 v_out v_in ≠ 0 := by
  fin_cases k
  · change cross2 (π * Real.cos (π * 0), π * Real.sin (π * 0)) (-2, -(-2)) ≠ 0
    unfold cross2; simp [Real.pi_ne_zero]
  · change cross2 (-2, -2) (-(π * Real.cos (π * 1)), -(π * Real.sin (π * 1))) ≠ 0
    unfold cross2; simp [Real.cos_pi, Real.sin_pi, Real.pi_ne_zero]
  · change cross2 (0, 2) (-(-2), -(-2)) ≠ 0; unfold cross2; norm_num
  · change cross2 (2, -2) (-0, -2) ≠ 0; unfold cross2; norm_num

/-- **Mixed Curved-Plus-Corners Self-Crossing Witness (`curvedBowtieLoop` → `Real.exp (-1 - π / 4)`):**
4 genuine sharp corners, 1 curved semicircular arc + 3 straight edges, 1 transverse crossing at
`(0, 0)`, exact bounded face areas `1 + π / 2` (right curved lobe) and `1` (left triangle),
exact intrinsic master field `Real.exp (-1 - π / 4)`, and full corner-preserving approximation
convergence (`N → ∞` first, then `mesh → 0` second). -/
theorem curvedBowtieLoop_masterField :
    let γ := curvedBowtieLoop
    let G := γ.toPlaneGraph
    let r0 : Fin γ.numArcs := ⟨0, by decide⟩
    let r2 : Fin γ.numArcs := ⟨2, by decide⟩
    γ.crossings.length = 1 ∧
    G.faceSignedArea (permOrbitMk G.φ (r0, true)) = 1 + π / 2 ∧
    G.faceSignedArea (permOrbitMk G.φ (r2, false)) = 1 ∧
    γ.toPlanarMap.masterField γ.canonicalWalk = Real.exp (-1 - π / 4) ∧
    ∀ {c_gap : ℝ}, 0 < c_gap →
      ∃ δ_stab : ℝ, 0 < δ_stab ∧
        ∀ (partSeq : ℕ → CornerPreservingPartition 4),
          Tendsto (fun n : ℕ => (partSeq n).mesh (by decide : 0 < 4)) atTop (nhds 0) →
          (∃ N_adm, ∀ n ≥ N_adm, γ.IsAdmissiblePartition c_gap (partSeq n)) →
          ∃ (N_stab : ℕ) (hcert : (n : ℕ) → N_stab ≤ n → γ.InscribedGenericCert (partSeq n))
            (e : (n : ℕ) → (hn : N_stab ≤ n) →
              G.Face ≃ (γ.inscribedPolygon (partSeq n) (hcert n hn)).toStraightLineGraph.Face),
            (∀ (n : ℕ) (hn : N_stab ≤ n),
              let P := γ.inscribedPolygon (partSeq n) (hcert n hn)
              Tendsto (fun N : ℕ => P.toPlanarMap.uNLoopExpect N [P.canonicalWalk])
                atTop (nhds ((P.toPlanarMap.masterField P.canonicalWalk : ℝ) : ℂ)) ∧
              Tendsto (fun N : ℕ => if h2 : 2 ≤ N then P.toPlanarMap.suNLoopExpect N h2 [P.canonicalWalk] else 0)
                atTop (nhds ((P.toPlanarMap.masterField P.canonicalWalk : ℝ) : ℂ))) ∧
            (∀ f : G.Face,
              Tendsto (fun n : ℕ =>
                if hn : N_stab ≤ n then
                  (γ.inscribedPolygon (partSeq n) (hcert n hn)).toStraightLineGraph.faceShoelaceArea (e n hn f)
                else 0) atTop (nhds (G.faceSignedArea f))) ∧
            Tendsto (fun n : ℕ =>
                if hn : N_stab ≤ n then
                  (γ.inscribedPolygon (partSeq n) (hcert n hn)).toPlanarMap.masterField
                    (γ.inscribedPolygon (partSeq n) (hcert n hn)).canonicalWalk
                else 0)
              atTop (nhds (Real.exp (-1 - π / 4))) := by
  let γ := curvedBowtieLoop
  have hint0 : (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
      cross2 (curvedBowtiePos 0 t) (curvedBowtieVel 0 t) = 1 + π / 2 := by
    have hfun : (fun t : ℝ => cross2 (curvedBowtiePos 0 t) (curvedBowtieVel 0 t)) =
        fun t => π * Real.sin (π * t) + π := funext fun t => by
      change cross2 (1 + Real.sin (π * t), -Real.cos (π * t))
        (π * Real.cos (π * t), π * Real.sin (π * t)) = _
      unfold cross2; linear_combination π * Real.sin_sq_add_cos_sq (π * t)
    rw [hfun]
    let F : ℝ → ℝ := fun t => -Real.cos (π * t) + π * t
    have hderiv : ∀ t : ℝ, HasDerivAt F (π * Real.sin (π * t) + π) t := fun t => by
      have hπ : HasDerivAt (fun s : ℝ => π * s) π t := by simpa using (hasDerivAt_id t).const_mul π
      exact ((hπ.cos.neg).add hπ).congr_deriv (by ring)
    have hint : IntervalIntegrable (fun t => π * Real.sin (π * t) + π) volume 0 1 := by
      exact ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).add
        continuous_const).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t) hint]
    dsimp only [F]; simp [Real.cos_pi]; ring
  have hint1 : ∀ a b : ℝ, ∫ t in a..b, cross2 (curvedBowtiePos 1 t) (curvedBowtieVel 1 t) = 0 := fun a b => by
    have hfun : (fun t : ℝ => cross2 (curvedBowtiePos 1 t) (curvedBowtieVel 1 t)) = fun _ => 0 :=
      funext fun t => by change cross2 (1 - 2 * t, 1 - 2 * t) (-2, -2) = 0; unfold cross2; ring
    rw [hfun, intervalIntegral.integral_zero]
  have hint2 : (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..1,
      cross2 (curvedBowtiePos 2 t) (curvedBowtieVel 2 t) = -1 := by
    have hfun : (fun t : ℝ => cross2 (curvedBowtiePos 2 t) (curvedBowtieVel 2 t)) = fun _ => -2 :=
      funext fun t => by change cross2 (-1, -1 + 2 * t) (0, 2) = -2; unfold cross2; ring
    rw [hfun, intervalIntegral.integral_const]; norm_num
  have hint3 : ∀ a b : ℝ, ∫ t in a..b, cross2 (curvedBowtiePos 3 t) (curvedBowtieVel 3 t) = 0 := fun a b => by
    have hfun : (fun t : ℝ => cross2 (curvedBowtiePos 3 t) (curvedBowtieVel 3 t)) = fun _ => 0 :=
      funext fun t => by change cross2 (-1 + 2 * t, 1 - 2 * t) (2, -2) = 0; unfold cross2; ring
    rw [hfun, intervalIntegral.integral_zero]
  have hbow := bowtie4_masterField_eq_exp γ rfl (c₀ := (((1 : Fin 4), (1 / 2 : ℝ)), ((3 : Fin 4), (1 / 2 : ℝ))))
    rfl rfl rfl (by change 0 < cross2 (-2, -2) (2, -2); unfold cross2; norm_num)
    (by linarith [Real.pi_pos] : (0 : ℝ) < 1 + π / 2) zero_lt_one
    (by change (1 / 2 : ℝ) * (∫ t in (1 / 2 : ℝ)..1, cross2 (curvedBowtiePos 3 t) (curvedBowtieVel 3 t)) +
          (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, cross2 (curvedBowtiePos 0 t) (curvedBowtieVel 0 t)) +
          (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..(1 / 2 : ℝ), cross2 (curvedBowtiePos 1 t) (curvedBowtieVel 1 t)) = 1 + π / 2
        rw [hint3, hint0, hint1]; ring)
    (by change -((1 / 2 : ℝ) * (∫ t in (1 / 2 : ℝ)..1, cross2 (curvedBowtiePos 1 t) (curvedBowtieVel 1 t)) +
          (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..1, cross2 (curvedBowtiePos 2 t) (curvedBowtieVel 2 t)) +
          (1 / 2 : ℝ) * (∫ t in (0 : ℝ)..(1 / 2 : ℝ), cross2 (curvedBowtiePos 3 t) (curvedBowtieVel 3 t))) = 1
        rw [hint1, hint2, hint3]; ring)
  have hexp : Real.exp (-(1 + π / 2 + 1) / 2) = Real.exp (-1 - π / 4) := by congr 1; ring
  have hmf : γ.toPlanarMap.masterField γ.canonicalWalk = Real.exp (-1 - π / 4) := hbow.2.2.trans hexp
  refine ⟨rfl, hbow.1, hbow.2.1, hmf, fun hc => ?_⟩
  obtain ⟨δ_s, hδ_s, hlim⟩ := γ.tendsto_piecewiseC1_masterField hc
  refine ⟨δ_s, hδ_s, fun partSeq hmesh hadm => ?_⟩
  obtain ⟨N_s, hcert, e, hprop, hface, hconv⟩ := hlim partSeq hmesh hadm
  exact ⟨N_s, hcert, e, fun n hn => (hprop n hn).2.2.2.2.2.2, hface, hmf ▸ hconv⟩

end

end SymmetryPhysics.YangMills2D.PiecewiseC1CornersApproximation
