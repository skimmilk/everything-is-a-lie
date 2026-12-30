/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDWightmanBoost

/-!
# Unconditional Interacting `φ⁴₂` Two-Point `SO(2, ℂ)` Extension, Boosts, and Spacelike Locality

Constructs the unconditional `SO(2, ℂ)`-invariant analytic extension of the interacting 2-point
function for `phi4R2HDSchwinger` (`m > 0, lam ≥ 0`) and every radially symmetric disk test
function `f₀ : DiskTestFnR2 r` (`0 < r < c`):

1. **`dirHDTwoPointExtDomain`:** open `SO(2, ℂ)`-invariant domain
   `{z ∈ ℂ² | z₀² + z₁² ∈ slitPlane ∧ 2 c < Re √(z₀² + z₁²)}`, containing the shifted forward
   tube `{2 c + |Im z₁| < Re z₀}` and all spacelike Minkowski separations `a² - t² > (2 c)²`,
   while excluding all timelike and lightlike separations `a² - t² ≤ 0`
   (`timelike_minkowski_not_mem_dirHDTwoPointExtDomain`).
2. **`dirHDTwoPointExt` & Exact Tube / Euclidean Match (`dirHDTwoPointExt_differentiableOn`,
   `dirHDTwoPointExt_eq_twoPointTube`, `dirHDTwoPointExt_euclid_centered_eq`):**
   holomorphic on `dirHDTwoPointExtDomain c`, matching `dirHDTwoPointTube` on `euclidTube2D` and
   the centered Euclidean 2-point Schwinger function `phi4R2HDSchwinger 2 ![f₀.fn.reflect1, f₀.fn.translate (s, a)]`
   for all `s > 2 c`.
3. **Unconditional `SO⁺(1, 1)` Boosts, `PT`, & Spacelike Locality (`dirHDTwoPointExt_lorentzBoost_invariant`,
   `dirHDTwoPointExt_pt_invariant`, `dirHDTwoPointExt_spacelike_comm`,
   `dirHDTwoPointExt_spacelike_boundary_limits`, `dirHDTwoPointExt_smeared_commutator_zero`):**
   proves exact 1+1D Lorentz boost invariance, equality of forward and reversed `ε → 0⁺` boundary
   limits at spacelike separation `a² - t² > (2 c)²`, spacelike commutativity, and vanishing of the
   smeared commutator for test functions supported in the spacelike region `a² - t² > (2 c)²`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

/-- `SO(2, ℂ)`-invariant analyticity domain for the centered interacting 2-point function at scale `c > 0`:
contains both the shifted forward tube `{2 c + |Im z₁| < Re z₀}` and all spacelike Minkowski
separations `(i t, a)` with `a² - t² > (2 c)²`. -/
def dirHDTwoPointExtDomain (c : ℝ) : Set (ℂ × ℂ) :=
  {z : ℂ × ℂ | z.1 ^ 2 + z.2 ^ 2 ∈ Complex.slitPlane ∧
    2 * c < (Complex.exp (Complex.log (z.1 ^ 2 + z.2 ^ 2) / 2)).re}

lemma isOpen_dirHDTwoPointExtDomain (c : ℝ) : IsOpen (dirHDTwoPointExtDomain c) := by
  have h1 : IsOpen {z : ℂ × ℂ | z.1 ^ 2 + z.2 ^ 2 ∈ Complex.slitPlane} :=
    Complex.isOpen_slitPlane.preimage ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  have h2 : ContinuousOn (fun z : ℂ × ℂ => (Complex.exp (Complex.log (z.1 ^ 2 + z.2 ^ 2) / 2)).re)
      {z : ℂ × ℂ | z.1 ^ 2 + z.2 ^ 2 ∈ Complex.slitPlane} := by
    intro z hz
    have hlog : ContinuousAt Complex.log (z.1 ^ 2 + z.2 ^ 2) := (Complex.differentiableAt_log hz).continuousAt
    have hmap : ContinuousAt (fun w : ℂ × ℂ => w.1 ^ 2 + w.2 ^ 2) z :=
      ((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousAt
    have hcomp : ContinuousAt (fun w : ℂ × ℂ => Complex.log (w.1 ^ 2 + w.2 ^ 2)) z :=
      ContinuousAt.comp (f := fun w : ℂ × ℂ => w.1 ^ 2 + w.2 ^ 2) (g := Complex.log) hlog hmap
    exact (Complex.continuous_re.continuousAt.comp (Complex.continuous_exp.continuousAt.comp
      (hcomp.div_const 2))).continuousWithinAt
  exact h2.isOpen_inter_preimage h1 isOpen_Ioi

lemma rot2DC_mem_dirHDTwoPointExtDomain (c : ℝ) (α : ℂ) {z : ℂ × ℂ}
    (hz : z ∈ dirHDTwoPointExtDomain c) : rot2DC α z ∈ dirHDTwoPointExtDomain c := by
  simpa [dirHDTwoPointExtDomain, rot2DC_sq_sum α z] using hz

lemma shifted_euclidTube_mem_dirHDTwoPointExtDomain {c : ℝ} (hc : 0 < c) {w : ℂ × ℂ}
    (hw : w ∈ euclidTube2D) : ((((2 * c : ℝ) : ℂ) + w.1), w.2) ∈ dirHDTwoPointExtDomain c :=
  ⟨tubeRadSq_mem_slitPlane hc hw, tubeSqrt_re_gt hc hw⟩

lemma spacelike_minkowski_mem_dirHDTwoPointExtDomain {c : ℝ} (hc : 0 < c) {t a : ℝ}
    (hsp : (2 * c) ^ 2 < a ^ 2 - t ^ 2) :
    (I * (t : ℂ), (a : ℂ)) ∈ dirHDTwoPointExtDomain c := by
  have hsq : (I * (t : ℂ)) ^ 2 + (a : ℂ) ^ 2 = ((a ^ 2 - t ^ 2 : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hpos : 0 < a ^ 2 - t ^ 2 := lt_trans (by positivity) hsp
  refine ⟨?_, ?_⟩
  · rw [hsq, Complex.mem_slitPlane_iff]; left; simpa only [Complex.ofReal_re] using hpos
  · rw [hsq, ← Complex.ofReal_log hpos.le, ← Complex.ofReal_ofNat, ← Complex.ofReal_div,
      ← Complex.ofReal_exp, Complex.ofReal_re]
    have hexp : Real.exp (Real.log (a ^ 2 - t ^ 2) / 2) = Real.sqrt (a ^ 2 - t ^ 2) := by
      rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hpos]; ring_nf
    rw [hexp]
    calc 2 * c = Real.sqrt ((2 * c) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ < Real.sqrt (a ^ 2 - t ^ 2) := Real.sqrt_lt_sqrt (by positivity) hsp

/-- Timelike or lightlike Minkowski separations (`a² - t² ≤ 0`) lie on the branch cut of the
radial square root and therefore lie outside `dirHDTwoPointExtDomain c`. -/
lemma timelike_minkowski_not_mem_dirHDTwoPointExtDomain (c : ℝ) {t a : ℝ}
    (htl : a ^ 2 - t ^ 2 ≤ 0) : (I * (t : ℂ), (a : ℂ)) ∉ dirHDTwoPointExtDomain c := by
  intro h
  have hsq : (I * (t : ℂ)) ^ 2 + (a : ℂ) ^ 2 = ((a ^ 2 - t ^ 2 : ℝ) : ℂ) := by
    push_cast; ring_nf; rw [Complex.I_sq]; ring
  have hmem := h.1
  rw [hsq, Complex.mem_slitPlane_iff] at hmem
  rcases hmem with hpos | him
  · simp only [Complex.ofReal_re] at hpos; linarith
  · simp only [Complex.ofReal_im, ne_eq, not_true_eq_false] at him

/-- **Unconditional Interacting `φ⁴₂` Radial 2-Point `SO(2, ℂ)` Analytic Extension** for every
`m > 0`, `lam ≥ 0`, and radially symmetric `DiskTestFnR2 r` (`0 < r < c`). -/
def dirHDTwoPointExt {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {r c : ℝ} (hr : 0 < r) (hrc : r < c) (f₀ : DiskTestFnR2 r) (z : ℂ × ℂ) : ℂ :=
  let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
  let u := dirHDOSMkC m hm lam hlam hMB (Finsupp.single [f₀.toPosTestFnR2 hr hrc] 1)
  ⟪u, (dirHDTransferSemigroupC m hm lam hlam hMB).holOp
    (Complex.exp (Complex.log (z.1 ^ 2 + z.2 ^ 2) / 2) - ((2 * c : ℝ) : ℂ)) u⟫_ℂ

theorem dirHDTwoPointExt_rot2DC_invariant {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {r c : ℝ} (hr : 0 < r) (hrc : r < c) (f₀ : DiskTestFnR2 r) (α : ℂ) (z : ℂ × ℂ) :
    dirHDTwoPointExt hm hlam hr hrc f₀ (rot2DC α z) = dirHDTwoPointExt hm hlam hr hrc f₀ z := by
  unfold dirHDTwoPointExt; rw [rot2DC_sq_sum]

theorem dirHDTwoPointExt_lorentzBoost_invariant {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {r c : ℝ} (hr : 0 < r) (hrc : r < c) (f₀ : DiskTestFnR2 r) (β : ℝ) (z : ℂ × ℂ) :
    dirHDTwoPointExt hm hlam hr hrc f₀ (lorentzBoost2D β z) = dirHDTwoPointExt hm hlam hr hrc f₀ z :=
  dirHDTwoPointExt_rot2DC_invariant hm hlam hr hrc f₀ (I * (β : ℂ)) z

theorem dirHDTwoPointExt_pt_invariant {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {r c : ℝ} (hr : 0 < r) (hrc : r < c) (f₀ : DiskTestFnR2 r) (z : ℂ × ℂ) :
    dirHDTwoPointExt hm hlam hr hrc f₀ (-z) = dirHDTwoPointExt hm hlam hr hrc f₀ z := by
  rw [← rot2DC_pi z]; exact dirHDTwoPointExt_rot2DC_invariant hm hlam hr hrc f₀ (Real.pi : ℂ) z

/-- **Unconditional Interacting 2-Point Spacelike Commutativity (`m > 0, lam ≥ 0`):**
for all spacelike Minkowski separations `(t, a)` with `a² - t² > (2 c)²`, both `(i t, a)` and
`(-i t, -a)` lie in the open holomorphy domain `dirHDTwoPointExtDomain c` and satisfy
`W₂^ext(-i t, -a) = W₂^ext(i t, a)`. -/
theorem dirHDTwoPointExt_spacelike_comm {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {r c : ℝ} (hr : 0 < r) (hrc : r < c) (f₀ : DiskTestFnR2 r) {t a : ℝ}
    (hsp : (2 * c) ^ 2 < a ^ 2 - t ^ 2) :
    (I * (t : ℂ), (a : ℂ)) ∈ dirHDTwoPointExtDomain c ∧
    (I * ((-t : ℝ) : ℂ), ((-a : ℝ) : ℂ)) ∈ dirHDTwoPointExtDomain c ∧
    dirHDTwoPointExt hm hlam hr hrc f₀ (I * ((-t : ℝ) : ℂ), ((-a : ℝ) : ℂ)) =
      dirHDTwoPointExt hm hlam hr hrc f₀ (I * (t : ℂ), (a : ℂ)) := by
  have hc : 0 < c := hr.trans hrc
  have hsp' : (2 * c) ^ 2 < (-a) ^ 2 - (-t) ^ 2 := by simpa [neg_sq] using hsp
  have heq : (I * ((-t : ℝ) : ℂ), ((-a : ℝ) : ℂ)) = -(I * (t : ℂ), (a : ℂ)) := by ext <;> simp
  exact ⟨spacelike_minkowski_mem_dirHDTwoPointExtDomain hc hsp,
    spacelike_minkowski_mem_dirHDTwoPointExtDomain hc hsp',
    by rw [heq]; exact dirHDTwoPointExt_pt_invariant hm hlam hr hrc f₀ _⟩

/-- **Unconditional Interacting 2-Point Smeared Spacelike Commutator Vanishing:**
for any test function `h : ℝ × ℝ → ℂ` supported in the spacelike domain
`{(t, a) | (2 c)² < a² - t²}` (where every point in `supp h` lies inside `dirHDTwoPointExtDomain c`),
the smeared commutator `∫ x, h x * (W₂^ext(i x₁, x₂) - W₂^ext(-i x₁, -x₂))` vanishes identically. -/
theorem dirHDTwoPointExt_smeared_commutator_zero {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {r c : ℝ} (hr : 0 < r) (hrc : r < c) (f₀ : DiskTestFnR2 r) (h : ℝ × ℝ → ℂ)
    (hsupp : ∀ x : ℝ × ℝ, h x ≠ 0 → (2 * c) ^ 2 < x.2 ^ 2 - x.1 ^ 2) :
    (∫ x : ℝ × ℝ, h x *
      (dirHDTwoPointExt hm hlam hr hrc f₀ (I * (x.1 : ℂ), (x.2 : ℂ)) -
        dirHDTwoPointExt hm hlam hr hrc f₀ (I * ((-x.1 : ℝ) : ℂ), ((-x.2 : ℝ) : ℂ)))) = 0 := by
  have hzero : ∀ x : ℝ × ℝ, h x *
      (dirHDTwoPointExt hm hlam hr hrc f₀ (I * (x.1 : ℂ), (x.2 : ℂ)) -
        dirHDTwoPointExt hm hlam hr hrc f₀ (I * ((-x.1 : ℝ) : ℂ), ((-x.2 : ℝ) : ℂ))) = 0 := by
    intro x
    by_cases hx : h x = 0
    · simp [hx]
    · rw [(dirHDTwoPointExt_spacelike_comm hm hlam hr hrc f₀ (hsupp x hx)).2.2, sub_self, mul_zero]
  simp_rw [hzero, integral_zero]

theorem dirHDTwoPointExt_differentiableOn {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {r c : ℝ} (hr : 0 < r) (hrc : r < c) (f₀ : DiskTestFnR2 r) :
    DifferentiableOn ℂ (dirHDTwoPointExt hm hlam hr hrc f₀) (dirHDTwoPointExtDomain c) := by
  intro z hz
  let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
  let u := dirHDOSMkC m hm lam hlam hMB (Finsupp.single [f₀.toPosTestFnR2 hr hrc] 1)
  have hrad : DifferentiableAt ℂ (fun w : ℂ × ℂ => w.1 ^ 2 + w.2 ^ 2) z := by fun_prop
  have hclog : DifferentiableAt ℂ (fun w : ℂ × ℂ => Complex.log (w.1 ^ 2 + w.2 ^ 2)) z :=
    DifferentiableAt.comp (f := fun w : ℂ × ℂ => w.1 ^ 2 + w.2 ^ 2) (g := Complex.log) z
      (Complex.differentiableAt_log hz.1) hrad
  have hhalf : DifferentiableAt ℂ (fun w : ℂ × ℂ => Complex.log (w.1 ^ 2 + w.2 ^ 2) / 2) z :=
    DifferentiableAt.comp (f := fun w : ℂ × ℂ => Complex.log (w.1 ^ 2 + w.2 ^ 2))
      (g := fun s : ℂ => s / 2) z (differentiableAt_id.div_const (2 : ℂ)) hclog
  have harg : DifferentiableAt ℂ (fun w : ℂ × ℂ =>
      Complex.exp (Complex.log (w.1 ^ 2 + w.2 ^ 2) / 2) - ((2 * c : ℝ) : ℂ)) z :=
    (Complex.differentiableAt_exp.comp z hhalf).sub (differentiableAt_const _)
  have hgt : 0 < (Complex.exp (Complex.log (z.1 ^ 2 + z.2 ^ 2) / 2) - ((2 * c : ℝ) : ℂ)).re := by
    simpa [Complex.sub_re] using sub_pos.mpr hz.2
  have hdiff := (dirHDTransferSemigroupC m hm lam hlam hMB).holOp_differentiableOn.differentiableAt
    ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds hgt)
  have hvec : DifferentiableAt ℂ (fun s : ℂ => (dirHDTransferSemigroupC m hm lam hlam hMB).holOp s u) _ :=
    (ContinuousLinearMap.apply ℂ (DirHDOSHilbertC m hm lam hlam hMB) u).differentiableAt.comp _ hdiff
  have hhol : DifferentiableAt ℂ (fun s : ℂ => ⟪u, (dirHDTransferSemigroupC m hm lam hlam hMB).holOp s u⟫_ℂ) _ :=
    (innerSL ℂ u).differentiableAt.comp _ hvec
  have hcomp : DifferentiableAt ℂ
      ((fun s : ℂ => ⟪u, (dirHDTransferSemigroupC m hm lam hlam hMB).holOp s u⟫_ℂ) ∘
        (fun w : ℂ × ℂ => Complex.exp (Complex.log (w.1 ^ 2 + w.2 ^ 2) / 2) - ((2 * c : ℝ) : ℂ))) z :=
    hhol.comp z harg
  exact hcomp.differentiableWithinAt

/-- **Exact Match of `dirHDTwoPointExt` with the Interacting 2-Point Tube** on the entire shifted
forward tube `euclidTube2D` for every radially symmetric `DiskTestFnR2 r` (`∀ θ, f₀.rotate θ = f₀`). -/
theorem dirHDTwoPointExt_eq_twoPointTube {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {r c : ℝ} (hr : 0 < r) (hrc : r < c) (f₀ : DiskTestFnR2 r)
    (hrad : ∀ θ : ℝ, f₀.rotate θ = f₀) {w : ℂ × ℂ} (hw : w ∈ euclidTube2D) :
    dirHDTwoPointExt hm hlam hr hrc f₀ ((((2 * c : ℝ) : ℂ) + w.1), w.2) =
      dirHDTwoPointTube hm hlam (f₀.toPosTestFnR2 hr hrc) (f₀.toPosTestFnR2 hr hrc) w := by
  let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
  have hc : 0 < c := hr.trans hrc
  let P₀ : DiskPolyR2 r := Finsupp.single [f₀] 1
  have hshift_eq (θ : ℝ) : diskPolyShiftVec hMB hr hrc P₀ θ =
      dirHDOSMkC m hm lam hlam hMB (Finsupp.single [f₀.toPosTestFnR2 hr hrc] 1) := by
    unfold diskPolyShiftVec diskPolyToPosPoly P₀
    simp [Finsupp.mapDomain_single, hrad]
  have hharm0 : angularHarmonicVec hMB hr hrc P₀ 0 =
      dirHDOSMkC m hm lam hlam hMB (Finsupp.single [f₀.toPosTestFnR2 hr hrc] 1) := by
    unfold angularHarmonicVec
    simp_rw [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, one_smul, hshift_eq]
    rw [intervalIntegral.integral_const, sub_zero]
    have h1 : (((2 * Real.pi : ℝ) : ℂ)⁻¹ * ((2 * Real.pi : ℝ) : ℂ)) = 1 :=
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr (by positivity))
    rw [← Complex.coe_smul, smul_smul, h1, one_smul]
  have hhol_eq (z : ℂ × ℂ) (hz : z ∈ euclidTube2D) :
      dirHDTwoPointExt hm hlam hr hrc f₀ ((((2 * c : ℝ) : ℂ) + z.1), z.2) =
        angularHarmonicHol hMB c hc (angularHarmonicVec hMB hr hrc P₀ 0) 0 z := by
    unfold dirHDTwoPointExt angularHarmonicHol
    rw [dif_pos hz, hharm0, mul_zero, zpow_zero, one_mul]; rfl
  rw [hhol_eq w hw]
  have h2 (s : ℂ) (hs : 0 < s.re) (a : ℝ) :
      angularHarmonicHol hMB c hc (angularHarmonicVec hMB hr hrc P₀ 0) 0 (s, (a : ℂ)) =
        dirHDTwoPointTube hm hlam (f₀.toPosTestFnR2 hr hrc) (f₀.toPosTestFnR2 hr hrc) (s, (a : ℂ)) := by
    rw [angularHarmonicHol_eq_spectral_halfPlane hMB hr hrc P₀ 0 hs a, hharm0]
    unfold dirHDTwoPointTube dirHDMultiCutTube
    rw [dirHDConeForm_self]; rfl
  have hs : 0 < w.1.re := (abs_nonneg _).trans_lt hw
  let S : Set ℂ := {ζ : ℂ | |ζ.im| < w.1.re}
  have hS_open : IsOpen S := isOpen_lt Complex.continuous_im.abs continuous_const
  have hS_conv : Convex ℝ S := by
    intro x hx y hy a b ha hb hab
    change |(a • x + b • y).im| < w.1.re
    simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, add_zero]
    have hle : |a * x.im + b * y.im| ≤ a * |x.im| + b * |y.im| :=
      (abs_add_le _ _).trans (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    rcases eq_or_lt_of_le ha with rfl | ha'
    · simp only [zero_add] at hab; subst hab; simpa using (show |y.im| < w.1.re from hy)
    · nlinarith [show |x.im| < w.1.re from hx, show |y.im| < w.1.re from hy]
  have hd1 : DifferentiableOn ℂ (fun ζ => angularHarmonicHol hMB c hc (angularHarmonicVec hMB hr hrc P₀ 0) 0 (w.1, ζ)) S :=
    fun ζ hζ => by
      have hmap : DifferentiableAt ℂ (fun z : ℂ => (w.1, z)) ζ := by fun_prop
      exact ((angularHarmonicHol_differentiableOn hMB hc _ 0).differentiableAt
        (isOpen_euclidTube2D.mem_nhds hζ)).comp ζ hmap |>.differentiableWithinAt
  have hd2 : DifferentiableOn ℂ (fun ζ => dirHDTwoPointTube hm hlam (f₀.toPosTestFnR2 hr hrc) (f₀.toPosTestFnR2 hr hrc) (w.1, ζ)) S :=
    fun ζ hζ => by
      have hmap : DifferentiableAt ℂ (fun z : ℂ => (w.1, z)) ζ := by fun_prop
      exact ((dirHDMultiCutTube_differentiableOn hm hlam _ _).differentiableAt
        (isOpen_euclidTube2D.mem_nhds hζ)).comp ζ hmap |>.differentiableWithinAt
  have hfreq : ∃ᶠ ζ in 𝓝[≠] (0 : ℂ),
      angularHarmonicHol hMB c hc (angularHarmonicVec hMB hr hrc P₀ 0) 0 (w.1, ζ) =
        dirHDTwoPointTube hm hlam (f₀.toPosTestFnR2 hr hrc) (f₀.toPosTestFnR2 hr hrc) (w.1, ζ) := by
    rw [Filter.frequently_iff]; intro U hU
    rw [nhdsWithin, Filter.mem_inf_principal] at hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    refine ⟨((ε / 2 : ℝ) : ℂ), hball ?_ (Complex.ofReal_ne_zero.mpr (by positivity)), h2 w.1 hs (ε / 2)⟩
    rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg (by positivity)]; linarith
  exact (hd1.analyticOnNhd hS_open).eqOn_of_preconnected_of_frequently_eq
    (hd2.analyticOnNhd hS_open) hS_conv.isPreconnected (by simpa [S] using hs) hfreq hw

/-- On Euclidean separations `(s, a)` with `2 c < s`, `dirHDTwoPointExt` equals the centered
Euclidean 2-point Schwinger function `phi4R2HDSchwinger 2 ![f₀.fn.reflect1, f₀.fn.translate (s, a)]`. -/
theorem dirHDTwoPointExt_euclid_centered_eq {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {r c : ℝ} (hr : 0 < r) (hrc : r < c) (f₀ : DiskTestFnR2 r)
    (hrad : ∀ θ : ℝ, f₀.rotate θ = f₀) {s : ℝ} (hs : 2 * c < s) (a : ℝ) :
    dirHDTwoPointExt hm hlam hr hrc f₀ ((s : ℂ), (a : ℂ)) =
      (phi4R2HDSchwinger m hm lam hlam 2 ![f₀.fn.reflect1, f₀.fn.translate (s, a)] : ℂ) := by
  have hσ : 0 < s - 2 * c := sub_pos.mpr hs
  have hw : (((s - 2 * c : ℝ) : ℂ), (a : ℂ)) ∈ euclidTube2D := by
    change |(a : ℂ).im| < ((s - 2 * c : ℝ) : ℂ).re; simpa using hσ
  have hs_eq : ((s : ℂ), (a : ℂ)) = ((((2 * c : ℝ) : ℂ) + ((s - 2 * c : ℝ) : ℂ)), (a : ℂ)) :=
    congrArg (fun x : ℂ => (x, (a : ℂ))) (by push_cast; ring)
  rw [hs_eq, dirHDTwoPointExt_eq_twoPointTube hm hlam hr hrc f₀ hrad hw,
    dirHDTwoPointTube_euclid_eq hm hlam _ _ hσ.le a]
  congr 1
  rw [← phi4R2HDSchwinger_euclidAct hm hlam 0 (c, 0) 2]
  congr 1; funext i; fin_cases i
  · ext ⟨x₁, x₂⟩
    simp [DiskTestFnR2.toPosTestFnR2, TestFnR2.euclidAct, TestFnR2.translate_toFun,
      TestFnR2.rotate_toFun, TestFnR2.reflect1_toFun, rot2D]
  · ext ⟨x₁, x₂⟩
    simp [DiskTestFnR2.toPosTestFnR2, PosTestFnR2.translateTime, PosTestFnR2.translateSpace,
      TestFnR2.euclidAct, TestFnR2.translate_toFun, TestFnR2.rotate_toFun, rot2D]
    congr 1; apply Prod.ext <;> ring

/-- At every spacelike separation `(t, a)` with `a² - t² > (2 c)²`, both the forward-tube
`ε → 0⁺` limit `W₂^ext(ε + i t, a)` and the reversed-order `ε → 0⁺` limit `W₂^ext(ε - i t, -a)`
converge to the same value `W₂^ext(i t, a)`. -/
theorem dirHDTwoPointExt_spacelike_boundary_limits {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {r c : ℝ} (hr : 0 < r) (hrc : r < c) (f₀ : DiskTestFnR2 r) {t a : ℝ}
    (hsp : (2 * c) ^ 2 < a ^ 2 - t ^ 2) :
    Tendsto (fun ε : ℝ => dirHDTwoPointExt hm hlam hr hrc f₀ ((ε : ℂ) + I * (t : ℂ), (a : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (dirHDTwoPointExt hm hlam hr hrc f₀ (I * (t : ℂ), (a : ℂ)))) ∧
    Tendsto (fun ε : ℝ => dirHDTwoPointExt hm hlam hr hrc f₀ ((ε : ℂ) + I * ((-t : ℝ) : ℂ), ((-a : ℝ) : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (dirHDTwoPointExt hm hlam hr hrc f₀ (I * (t : ℂ), (a : ℂ)))) := by
  have hcomm := dirHDTwoPointExt_spacelike_comm hm hlam hr hrc f₀ hsp
  have hdiff := dirHDTwoPointExt_differentiableOn hm hlam hr hrc f₀
  have hopen := isOpen_dirHDTwoPointExtDomain c
  have hcont1 : ContinuousAt (dirHDTwoPointExt hm hlam hr hrc f₀) (I * (t : ℂ), (a : ℂ)) :=
    (hdiff.differentiableAt (hopen.mem_nhds hcomm.1)).continuousAt
  have hcont2 : ContinuousAt (dirHDTwoPointExt hm hlam hr hrc f₀) (I * ((-t : ℝ) : ℂ), ((-a : ℝ) : ℂ)) :=
    (hdiff.differentiableAt (hopen.mem_nhds hcomm.2.1)).continuousAt
  have hmap1 : Tendsto (fun ε : ℝ => ((ε : ℂ) + I * (t : ℂ), (a : ℂ))) (𝓝[>] (0 : ℝ)) (𝓝 (I * (t : ℂ), (a : ℂ))) := by
    have h0 : Tendsto (fun ε : ℝ => (ε : ℂ) + I * (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (I * (t : ℂ))) := by
      simpa using ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).add tendsto_const_nhds
    exact h0.prodMk_nhds tendsto_const_nhds
  have hmap2 : Tendsto (fun ε : ℝ => ((ε : ℂ) + I * ((-t : ℝ) : ℂ), ((-a : ℝ) : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (I * ((-t : ℝ) : ℂ), ((-a : ℝ) : ℂ))) := by
    have h0 : Tendsto (fun ε : ℝ => (ε : ℂ) + I * ((-t : ℝ) : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝 (I * ((-t : ℝ) : ℂ))) := by
      simpa using ((Complex.continuous_ofReal.tendsto 0).mono_left nhdsWithin_le_nhds).add tendsto_const_nhds
    exact h0.prodMk_nhds tendsto_const_nhds
  exact ⟨hcont1.tendsto.comp hmap1, hcomm.2.2 ▸ (hcont2.tendsto.comp hmap2)⟩

end

end SymmetryPhysics.QFT2D.Phi42D
