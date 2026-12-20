/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DUniformBounds
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth Compactly Supported Test Functions `TestFnR2` on `ℝ²`

Defines `TestFnR2` (`C_c^∞(ℝ²)`), its algebraic operations, `L^∞` supremum norm `supNorm`,
support radius `suppRadius`, Euclidean symmetries (`translate`, `reflect1`, `reflect2`, `swap`),
partial derivatives (`partial1`, `partial2`) and massive Laplacian `massiveLap m = -Δ + m²`,
`L^2(ℝ²)` inner product `l2Inner`, and an explicit nonzero nonnegative bump witness
`exists_nonzero_nonneg_testFnR2`.
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ContDiff Topology
open MeasureTheory Filter Set

noncomputable section

/-- Smooth compactly supported test functions `C_c^∞(ℝ²)`. -/
@[ext]
structure TestFnR2 where
  toFun : ℝ × ℝ → ℝ
  contDiff : ContDiff ℝ ∞ toFun
  hasCompactSupport : HasCompactSupport toFun

namespace TestFnR2

theorem continuous (f : TestFnR2) : Continuous f.toFun := f.contDiff.continuous

theorem measurable (f : TestFnR2) : Measurable f.toFun := f.continuous.measurable

theorem integrable (f : TestFnR2) : Integrable f.toFun volume :=
  f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport

theorem bddAbove_abs_range (f : TestFnR2) : BddAbove (range fun x => |f.toFun x|) := by
  obtain ⟨C, hC⟩ := f.continuous.bounded_above_of_compact_support f.hasCompactSupport
  refine ⟨C, ?_⟩; rintro _ ⟨x, rfl⟩; exact hC x

/-- `L^∞` supremum norm `‖f‖_∞ = sup_x |f(x)|`. -/
def supNorm (f : TestFnR2) : ℝ := sSup (range fun x => |f.toFun x|)

theorem abs_le_supNorm (f : TestFnR2) (x : ℝ × ℝ) : |f.toFun x| ≤ f.supNorm :=
  le_csSup f.bddAbove_abs_range ⟨x, rfl⟩

theorem supNorm_nonneg (f : TestFnR2) : 0 ≤ f.supNorm :=
  (abs_nonneg (f.toFun (0, 0))).trans (f.abs_le_supNorm (0, 0))

theorem supNorm_le (f : TestFnR2) {M : ℝ} (h : ∀ x, |f.toFun x| ≤ M) :
    f.supNorm ≤ M :=
  csSup_le ⟨|f.toFun (0, 0)|, ⟨(0, 0), rfl⟩⟩ (by rintro _ ⟨x, rfl⟩; exact h x)

theorem supNorm_eq_zero_iff (f : TestFnR2) : f.supNorm = 0 ↔ ∀ x, f.toFun x = 0 := by
  constructor
  · intro h x; have := f.abs_le_supNorm x; rw [h] at this; exact abs_nonpos_iff.mp this
  · intro h; exact le_antisymm (f.supNorm_le fun x => by simp [h x]) f.supNorm_nonneg

theorem exists_suppRadius (f : TestFnR2) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ x : ℝ × ℝ, (R : ℝ) ≤ max |x.1| |x.2| → f.toFun x = 0 := by
  obtain ⟨r, hr⟩ := f.hasCompactSupport.isBounded.subset_closedBall (0 : ℝ × ℝ)
  obtain ⟨N, hN⟩ := exists_nat_gt (max r 0)
  refine ⟨N + 1, by omega, fun x hx => ?_⟩
  by_contra hne
  have hmem : x ∈ tsupport f.toFun := subset_tsupport f.toFun hne
  have hdist : dist x (0 : ℝ × ℝ) ≤ r := Metric.mem_closedBall.mp (hr hmem)
  rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hdist
  have : (N : ℝ) + 1 ≤ max |x.1| |x.2| := by exact_mod_cast hx
  linarith [le_max_left r 0]

/-- A positive integer support radius `R ≥ 1` such that `f` vanishes outside `(-R, R)²`. -/
def suppRadius (f : TestFnR2) : ℕ := Classical.choose f.exists_suppRadius

theorem one_le_suppRadius (f : TestFnR2) : 1 ≤ f.suppRadius :=
  (Classical.choose_spec f.exists_suppRadius).1

theorem eq_zero_of_suppRadius_le (f : TestFnR2) {x : ℝ × ℝ}
    (hx : (f.suppRadius : ℝ) ≤ max |x.1| |x.2|) : f.toFun x = 0 :=
  (Classical.choose_spec f.exists_suppRadius).2 x hx

/-- Predicate that `f` vanishes outside `(-R, R)²`. -/
def SupportedIn (f : TestFnR2) (R : ℕ) : Prop :=
  ∀ x : ℝ × ℝ, (x.1 < -(R : ℝ) ∨ (R : ℝ) ≤ x.1 ∨ x.2 < -(R : ℝ) ∨ (R : ℝ) ≤ x.2) → f.toFun x = 0

theorem supportedIn_of_le (f : TestFnR2) {R : ℕ} (hR : f.suppRadius ≤ R) : f.SupportedIn R := by
  intro x hx
  have hR' : (f.suppRadius : ℝ) ≤ (R : ℝ) := by exact_mod_cast hR
  refine f.eq_zero_of_suppRadius_le ?_
  rcases hx with h1 | h2 | h3 | h4
  · exact (hR'.trans (by linarith [neg_le_abs x.1])).trans (le_max_left _ _)
  · exact (hR'.trans (h2.trans (le_abs_self x.1))).trans (le_max_left _ _)
  · exact (hR'.trans (by linarith [neg_le_abs x.2])).trans (le_max_right _ _)
  · exact (hR'.trans (h4.trans (le_abs_self x.2))).trans (le_max_right _ _)

theorem supportedIn_suppRadius (f : TestFnR2) : f.SupportedIn f.suppRadius :=
  f.supportedIn_of_le le_rfl

/-! ### Algebraic Operations -/

def zero : TestFnR2 where
  toFun := fun _ => 0
  contDiff := contDiff_const
  hasCompactSupport := HasCompactSupport.zero

def neg (f : TestFnR2) : TestFnR2 where
  toFun := fun x => -f.toFun x
  contDiff := f.contDiff.neg
  hasCompactSupport := f.hasCompactSupport.neg

def add (f g : TestFnR2) : TestFnR2 where
  toFun := fun x => f.toFun x + g.toFun x
  contDiff := f.contDiff.add g.contDiff
  hasCompactSupport := f.hasCompactSupport.add g.hasCompactSupport

def sub (f g : TestFnR2) : TestFnR2 where
  toFun := fun x => f.toFun x - g.toFun x
  contDiff := f.contDiff.sub g.contDiff
  hasCompactSupport := f.hasCompactSupport.sub g.hasCompactSupport

def smul (c : ℝ) (f : TestFnR2) : TestFnR2 where
  toFun := fun x => c * f.toFun x
  contDiff := contDiff_const.mul f.contDiff
  hasCompactSupport := f.hasCompactSupport.mul_left

instance : Zero TestFnR2 := ⟨zero⟩
instance : Neg TestFnR2 := ⟨neg⟩
instance : Add TestFnR2 := ⟨add⟩
instance : Sub TestFnR2 := ⟨sub⟩
instance : SMul ℝ TestFnR2 := ⟨smul⟩

@[simp] theorem zero_toFun (x : ℝ × ℝ) : (0 : TestFnR2).toFun x = 0 := rfl
@[simp] theorem neg_toFun (f : TestFnR2) (x : ℝ × ℝ) : (-f).toFun x = -f.toFun x := rfl
@[simp] theorem add_toFun (f g : TestFnR2) (x : ℝ × ℝ) : (f + g).toFun x = f.toFun x + g.toFun x := rfl
@[simp] theorem sub_toFun (f g : TestFnR2) (x : ℝ × ℝ) : (f - g).toFun x = f.toFun x - g.toFun x := rfl
@[simp] theorem smul_toFun (c : ℝ) (f : TestFnR2) (x : ℝ × ℝ) : (c • f).toFun x = c * f.toFun x := rfl

theorem supportedIn_add {f g : TestFnR2} {R : ℕ} (hf : f.SupportedIn R) (hg : g.SupportedIn R) :
    (f + g).SupportedIn R := fun x hx => by simp [hf x hx, hg x hx]

theorem supportedIn_sub {f g : TestFnR2} {R : ℕ} (hf : f.SupportedIn R) (hg : g.SupportedIn R) :
    (f - g).SupportedIn R := fun x hx => by simp [hf x hx, hg x hx]

theorem supportedIn_smul (c : ℝ) {f : TestFnR2} {R : ℕ} (hf : f.SupportedIn R) :
    (c • f).SupportedIn R := fun x hx => by simp [hf x hx]

theorem supNorm_smul (c : ℝ) (f : TestFnR2) : (c • f).supNorm = |c| * f.supNorm := by
  refine le_antisymm (supNorm_le _ fun x => by
    rw [smul_toFun, abs_mul]; exact mul_le_mul_of_nonneg_left (f.abs_le_supNorm x) (abs_nonneg c)) ?_
  rcases eq_or_lt_of_le (abs_nonneg c) with hc0 | hcpos
  · rw [← hc0, zero_mul]; exact (c • f).supNorm_nonneg
  · rw [← le_div_iff₀' hcpos]
    exact f.supNorm_le fun x => by
      rw [le_div_iff₀' hcpos, ← abs_mul]; exact (c • f).abs_le_supNorm x

/-! ### Euclidean Symmetries -/

/-- Translation `(τ_a f)(x) = f(x - a)` on `ℝ²`. -/
def translate (a : ℝ × ℝ) (f : TestFnR2) : TestFnR2 where
  toFun := fun x => f.toFun (x.1 - a.1, x.2 - a.2)
  contDiff := f.contDiff.comp ((contDiff_fst.sub contDiff_const).prodMk (contDiff_snd.sub contDiff_const))
  hasCompactSupport := by
    have he : (fun x : ℝ × ℝ => f.toFun (x.1 - a.1, x.2 - a.2)) = f.toFun ∘ Homeomorph.addRight (-a) := by
      funext x; change f.toFun (x.1 - a.1, x.2 - a.2) = f.toFun (x.1 + -a.1, x.2 + -a.2); simp [sub_eq_add_neg]
    rw [he]; exact f.hasCompactSupport.comp_homeomorph (Homeomorph.addRight (-a))

/-- Time-axis (first coordinate) reflection `(θ₁ f)(x₁, x₂) = f(-x₁, x₂)` on `ℝ²`. -/
def reflect1 (f : TestFnR2) : TestFnR2 where
  toFun := fun x => f.toFun (-x.1, x.2)
  contDiff := f.contDiff.comp (contDiff_fst.neg.prodMk contDiff_snd)
  hasCompactSupport := by
    let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ)
    exact f.hasCompactSupport.comp_homeomorph e

/-- Space-axis (second coordinate) reflection `(θ₂ f)(x₁, x₂) = f(x₁, -x₂)` on `ℝ²`. -/
def reflect2 (f : TestFnR2) : TestFnR2 where
  toFun := fun x => f.toFun (x.1, -x.2)
  contDiff := f.contDiff.comp (contDiff_fst.prodMk contDiff_snd.neg)
  hasCompactSupport := by
    let e : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) := (Homeomorph.refl ℝ).prodCongr (Homeomorph.neg ℝ)
    exact f.hasCompactSupport.comp_homeomorph e

/-- Coordinate swap `(S f)(x₁, x₂) = f(x₂, x₁)` on `ℝ²`. -/
def swap (f : TestFnR2) : TestFnR2 where
  toFun := fun x => f.toFun (x.2, x.1)
  contDiff := f.contDiff.comp (contDiff_snd.prodMk contDiff_fst)
  hasCompactSupport := f.hasCompactSupport.comp_homeomorph (Homeomorph.prodComm ℝ ℝ)

@[simp] theorem translate_toFun (a : ℝ × ℝ) (f : TestFnR2) (x : ℝ × ℝ) :
    (f.translate a).toFun x = f.toFun (x.1 - a.1, x.2 - a.2) := rfl
@[simp] theorem reflect1_toFun (f : TestFnR2) (x : ℝ × ℝ) : (f.reflect1).toFun x = f.toFun (-x.1, x.2) := rfl
@[simp] theorem reflect2_toFun (f : TestFnR2) (x : ℝ × ℝ) : (f.reflect2).toFun x = f.toFun (x.1, -x.2) := rfl
@[simp] theorem swap_toFun (f : TestFnR2) (x : ℝ × ℝ) : (f.swap).toFun x = f.toFun (x.2, x.1) := rfl

theorem translate_zero (f : TestFnR2) : f.translate (0, 0) = f := by ext x; simp
theorem translate_translate (a b : ℝ × ℝ) (f : TestFnR2) :
    (f.translate b).translate a = f.translate (a.1 + b.1, a.2 + b.2) := by
  ext x; simp only [translate_toFun]; congr 1; ext <;> dsimp <;> ring
theorem reflect1_reflect1 (f : TestFnR2) : f.reflect1.reflect1 = f := by ext x; simp
theorem reflect2_reflect2 (f : TestFnR2) : f.reflect2.reflect2 = f := by ext x; simp

theorem supNorm_translate (a : ℝ × ℝ) (f : TestFnR2) : (f.translate a).supNorm = f.supNorm := by
  refine le_antisymm (supNorm_le _ fun x => f.abs_le_supNorm _) (supNorm_le _ fun x => ?_)
  simpa using (f.translate a).abs_le_supNorm (x.1 + a.1, x.2 + a.2)

theorem supNorm_reflect1 (f : TestFnR2) : f.reflect1.supNorm = f.supNorm := by
  refine le_antisymm (supNorm_le _ fun x => f.abs_le_supNorm _) (supNorm_le _ fun x => ?_)
  simpa using f.reflect1.abs_le_supNorm (-x.1, x.2)

/-! ### Partial Derivatives and Massive Laplacian `-Δ + m²` -/

/-- Directional derivative `∂_v f` along `v ∈ ℝ²` on `TestFnR2`. -/
def dirDeriv (v : ℝ × ℝ) (f : TestFnR2) : TestFnR2 where
  toFun := fun x => fderiv ℝ f.toFun x v
  contDiff := (f.contDiff.fderiv_right (by simp)).clm_apply contDiff_const
  hasCompactSupport := by
    refine HasCompactSupport.of_support_subset_isCompact f.hasCompactSupport fun x hx => ?_
    by_contra hnot
    have h0 : f.toFun =ᶠ[𝓝 x] fun _ => (0 : ℝ) := notMem_tsupport_iff_eventuallyEq.mp hnot
    have hfd : fderiv ℝ f.toFun x = 0 := by rw [h0.fderiv_eq]; exact fderiv_const_apply 0
    exact hx (by simp [hfd])

/-- First partial derivative `∂₁ f`. -/
def partial1 (f : TestFnR2) : TestFnR2 := dirDeriv (1, 0) f

/-- Second partial derivative `∂₂ f`. -/
def partial2 (f : TestFnR2) : TestFnR2 := dirDeriv (0, 1) f

/-- Massive Euclidean Laplacian `(-Δ + m²) f = -(∂₁² f + ∂₂² f) + m² f`. -/
def massiveLap (m : ℝ) (f : TestFnR2) : TestFnR2 :=
  -(f.partial1.partial1 + f.partial2.partial2) + (m ^ 2) • f

theorem hasDerivAt_fst (f : TestFnR2) (x : ℝ × ℝ) :
    HasDerivAt (fun s => f.toFun (s, x.2)) (f.partial1.toFun x) x.1 := by
  have h1 : HasFDerivAt f.toFun (fderiv ℝ f.toFun x) x :=
    (f.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => (s, x.2)) ((1 : ℝ), (0 : ℝ)) x.1 :=
    (hasDerivAt_id x.1).prodMk (hasDerivAt_const x.1 x.2)
  exact h1.comp_hasDerivAt x.1 h2

theorem hasDerivAt_snd (f : TestFnR2) (x : ℝ × ℝ) :
    HasDerivAt (fun s => f.toFun (x.1, s)) (f.partial2.toFun x) x.2 := by
  have h1 : HasFDerivAt f.toFun (fderiv ℝ f.toFun x) x :=
    (f.contDiff.differentiable (by simp)).differentiableAt.hasFDerivAt
  have h2 : HasDerivAt (fun s : ℝ => (x.1, s)) ((0 : ℝ), (1 : ℝ)) x.2 :=
    (hasDerivAt_const x.2 x.1).prodMk (hasDerivAt_id x.2)
  exact h1.comp_hasDerivAt x.2 h2

theorem dirDeriv_supportedIn (v : ℝ × ℝ) {f : TestFnR2} {R : ℕ} (hf : f.SupportedIn R) :
    (dirDeriv v f).SupportedIn R := by
  intro x hx
  have hopen : IsOpen {y : ℝ × ℝ | y.1 < -(R : ℝ) ∨ (R : ℝ) < y.1 ∨ y.2 < -(R : ℝ) ∨ (R : ℝ) < y.2} := by
    have heq : {y : ℝ × ℝ | y.1 < -(R : ℝ) ∨ (R : ℝ) < y.1 ∨ y.2 < -(R : ℝ) ∨ (R : ℝ) < y.2} =
        ((Prod.fst ⁻¹' Iio (-(R : ℝ)) ∪ Prod.fst ⁻¹' Ioi (R : ℝ)) ∪
          (Prod.snd ⁻¹' Iio (-(R : ℝ)) ∪ Prod.snd ⁻¹' Ioi (R : ℝ))) := by ext y; simp [or_assoc]
    rw [heq]
    exact ((isOpen_Iio.preimage continuous_fst).union (isOpen_Ioi.preimage continuous_fst)).union
      ((isOpen_Iio.preimage continuous_snd).union (isOpen_Ioi.preimage continuous_snd))
  have hlim : ∀ y : ℝ × ℝ, (y.1 < -(R : ℝ) ∨ (R : ℝ) < y.1 ∨ y.2 < -(R : ℝ) ∨ (R : ℝ) < y.2) →
      (dirDeriv v f).toFun y = 0 := fun y hy => by
    have h0 : f.toFun =ᶠ[𝓝 y] fun _ => (0 : ℝ) := by
      filter_upwards [hopen.mem_nhds hy] with z hz
      exact hf z (by rcases hz with h | h | h | h; exact Or.inl h; exact Or.inr (Or.inl h.le); exact Or.inr (Or.inr (Or.inl h)); exact Or.inr (Or.inr (Or.inr h.le)))
    dsimp [dirDeriv]; rw [h0.fderiv_eq, fderiv_const_apply]; rfl
  rcases hx with h1 | h2 | h3 | h4
  · exact hlim x (Or.inl h1)
  · have ht : Tendsto (fun n : ℕ => (x.1 + 1 / ((n : ℝ) + 1), x.2)) atTop (𝓝 x) := by
      have : Tendsto (fun n : ℕ => x.1 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (x.1 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using this.prodMk_nhds tendsto_const_nhds
    exact tendsto_nhds_unique ((dirDeriv v f).continuous.continuousAt.tendsto.comp ht)
      (tendsto_const_nhds.congr fun n => (hlim _ (Or.inr (Or.inl (by linarith [div_pos zero_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)])))).symm)
  · exact hlim x (Or.inr (Or.inr (Or.inl h3)))
  · have ht : Tendsto (fun n : ℕ => (x.1, x.2 + 1 / ((n : ℝ) + 1))) atTop (𝓝 x) := by
      have : Tendsto (fun n : ℕ => x.2 + 1 / ((n : ℝ) + 1)) atTop (𝓝 (x.2 + 0)) :=
        tendsto_const_nhds.add tendsto_one_div_add_atTop_nhds_zero_nat
      simpa using tendsto_const_nhds.prodMk_nhds this
    exact tendsto_nhds_unique ((dirDeriv v f).continuous.continuousAt.tendsto.comp ht)
      (tendsto_const_nhds.congr fun n => (hlim _ (Or.inr (Or.inr (Or.inr (by linarith [div_pos zero_lt_one (by positivity : (0 : ℝ) < (n : ℝ) + 1)]))))).symm)

theorem massiveLap_supportedIn (m : ℝ) {f : TestFnR2} {R : ℕ} (hf : f.SupportedIn R) :
    (f.massiveLap m).SupportedIn R :=
  supportedIn_add (fun x hx => by
    dsimp [TestFnR2.partial1, TestFnR2.partial2]
    have h1 := dirDeriv_supportedIn (1, 0) (dirDeriv_supportedIn (1, 0) hf) x hx
    have h2 := dirDeriv_supportedIn (0, 1) (dirDeriv_supportedIn (0, 1) hf) x hx
    simp [h1, h2])
    (supportedIn_smul _ hf)

/-! ### `L²(ℝ²)` Inner Product and Smooth Bump Witness -/

/-- `L²(ℝ²)` inner product `⟨f, g⟩_{L²} = ∫_{ℝ²} f(x) g(x) dx`. -/
def l2Inner (f g : TestFnR2) : ℝ := ∫ x : ℝ × ℝ, f.toFun x * g.toFun x

theorem integrable_mul (f g : TestFnR2) : Integrable (fun x => f.toFun x * g.toFun x) volume :=
  (f.continuous.mul g.continuous).integrable_of_hasCompactSupport (f.hasCompactSupport.mul_right)

theorem l2Inner_self_pos {f : TestFnR2} (hne : ∃ x, f.toFun x ≠ 0) : 0 < l2Inner f f := by
  obtain ⟨x₀, hx₀⟩ := hne
  have hpos : 0 < f.toFun x₀ * f.toFun x₀ := mul_self_pos.mpr hx₀
  have hcont : Continuous fun x => f.toFun x * f.toFun x := f.continuous.mul f.continuous
  exact (integral_pos_iff_support_of_nonneg (fun x => mul_self_nonneg _) (integrable_mul f f)).mpr
    ((hcont.isOpen_support).measure_pos volume ⟨x₀, hpos.ne'⟩)

/-- Explicit smooth compactly supported bump function `χ_R : TestFnR2` equal to `1` on `[-R, R]²`,
vanishing outside `[-(R+1), R+1]²`, and taking values in `[0, 1]`. -/
def smoothBumpR2 (R : ℕ) : TestFnR2 :=
  let b : ContDiffBump (0 : ℝ × ℝ) := ⟨(R : ℝ) + 1 / 2, (R : ℝ) + 1, by positivity, by linarith⟩
  { toFun := b
    contDiff := b.contDiff
    hasCompactSupport := b.hasCompactSupport }

theorem smoothBumpR2_nonneg (R : ℕ) (x : ℝ × ℝ) : 0 ≤ (smoothBumpR2 R).toFun x :=
  ContDiffBump.nonneg _

theorem smoothBumpR2_le_one (R : ℕ) (x : ℝ × ℝ) : (smoothBumpR2 R).toFun x ≤ 1 :=
  ContDiffBump.le_one _

theorem smoothBumpR2_eq_one (R : ℕ) {x : ℝ × ℝ} (hx1 : |x.1| ≤ (R : ℝ)) (hx2 : |x.2| ≤ (R : ℝ)) :
    (smoothBumpR2 R).toFun x = 1 := by
  apply ContDiffBump.one_of_mem_closedBall
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  exact (max_le hx1 hx2).trans (by dsimp; linarith)

theorem smoothBumpR2_supportedIn (R : ℕ) : (smoothBumpR2 R).SupportedIn (R + 1) := by
  intro x hx
  apply ContDiffBump.zero_of_le_dist
  rw [dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]
  have hcast : ((R + 1 : ℕ) : ℝ) = (R : ℝ) + 1 := by push_cast; rfl
  rcases hx with h1 | h2 | h3 | h4
  · exact (by linarith [neg_le_abs x.1, hcast] : (R : ℝ) + 1 ≤ |x.1|).trans (le_max_left _ _)
  · exact (by linarith [le_abs_self x.1, hcast] : (R : ℝ) + 1 ≤ |x.1|).trans (le_max_left _ _)
  · exact (by linarith [neg_le_abs x.2, hcast] : (R : ℝ) + 1 ≤ |x.2|).trans (le_max_right _ _)
  · exact (by linarith [le_abs_self x.2, hcast] : (R : ℝ) + 1 ≤ |x.2|).trans (le_max_right _ _)

theorem exists_nonzero_nonneg_testFnR2 :
    ∃ f : TestFnR2, (∀ x, 0 ≤ f.toFun x) ∧ 0 < f.toFun (0, 0) :=
  ⟨smoothBumpR2 1, smoothBumpR2_nonneg 1, by
    rw [smoothBumpR2_eq_one 1 (by simp) (by simp)]; exact zero_lt_one⟩

end TestFnR2

end

end EverythingIsALie.Bridge.Phi42D
