/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import EverythingIsALie.Gauge.Solitons.KinkSolitons1D
import EverythingIsALie.Gauge.Solitons.KinkFluctuations1D

/-!
# Exact Jackiw-Rebbi / Callias Domain-Wall Fermion Zero-Mode Index Theorem

First-principles formalization of topological fermion zero modes bound to 1D scalar domain walls
and their 4D Kaplan chiral domain-wall realization:

1. **Chiral zero-mode subspaces & ODE uniqueness:** `PosZeroMode m` (`(∂_x + m(x)) ψ = 0`,
   `ψ ∈ L²(ℝ)`) and `NegZeroMode m` (`(-∂_x + m(x)) ψ = 0`, `ψ ∈ L²(ℝ)`) as `ℝ`-submodules,
   with integrating-factor uniqueness `ψ(x) = ψ(0) exp(∓ ∫_0^x m)`.
2. **Exact `L²(ℝ)` dichotomy & Jackiw-Rebbi / Callias index theorem:** For any continuous
   `m : ℝ → ℝ` with nonzero limits `mMinus, mPlus` at `±∞`, exact `finrank` in the kink,
   anti-kink, and trivial sectors, and unified index formula
   `finrank Pos - finrank Neg = (sgn(mPlus) - sgn(mMinus)) / 2`.
3. **Concrete `φ⁴` kink zero mode & 4D Kaplan domain-wall chiral fermion:** Closed-form zero
   mode `cosh(κ (x - x₀)) ^ (-(g v / κ))`, exact supersymmetric `L²` norm `2 / κ` at `g v = κ`,
   explicit 4×4 Weyl-basis Clifford algebra, positive-chirality 4D Kaplan domain-wall solution
   `(D₃ + γ₅ ∂₄ + m(x₄))(ψ_+ χ) = 0`, opposite-chirality `L²` no-go on a kink, and master theorem.
-/

noncomputable section

namespace EverythingIsALie.Gauge.JackiwRebbiZeroMode

open scoped BigOperators Topology
open MeasureTheory Real Filter Set
open EverythingIsALie.Gauge.KinkSolitons1D

/-! ## Section 1: Chiral Zero-Mode Subspaces and Integrating-Factor ODE Uniqueness -/

/-- Integrated mass profile `M(x) = ∫_0^x m(t) dt`. -/
def massAntideriv (m : ℝ → ℝ) (x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, m t

/-- Canonical `+` chiral ODE profile `exp(-∫_0^x m(t) dt)`. -/
def posProfile (m : ℝ → ℝ) (x : ℝ) : ℝ := Real.exp (-massAntideriv m x)

/-- Canonical `-` chiral ODE profile `exp(+∫_0^x m(t) dt)`. -/
def negProfile (m : ℝ → ℝ) (x : ℝ) : ℝ := Real.exp (massAntideriv m x)

lemma integrable_add_sq {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hif : Integrable (fun x => (f x) ^ 2)) (hig : Integrable (fun x => (g x) ^ 2)) :
    Integrable (fun x => ((f + g) x) ^ 2) :=
  ((hif.const_mul 2).add (hig.const_mul 2)).mono' ((hf.add hg).pow 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      change (f x + g x) ^ 2 ≤ 2 * (f x) ^ 2 + 2 * (g x) ^ 2
      nlinarith [sq_nonneg (f x - g x)])

lemma integrable_smul_sq (c : ℝ) {f : ℝ → ℝ} (hi : Integrable (fun x => (f x) ^ 2)) :
    Integrable (fun x => ((c • f) x) ^ 2) := by
  have heq : (fun x => ((c • f) x) ^ 2) = fun x => c ^ 2 * (f x) ^ 2 := by
    funext x; simp [Pi.smul_apply]; ring
  rw [heq]; exact hi.const_mul (c ^ 2)

private def mkZeroModeSubmodule (f : ℝ → ℝ) : Submodule ℝ (ℝ → ℝ) where
  carrier := {ψ : ℝ → ℝ | (∀ x, HasDerivAt ψ (f x * ψ x) x) ∧ Integrable (fun x => (ψ x) ^ 2)}
  zero_mem' := ⟨fun x => by simp, by simp⟩
  add_mem' := fun ⟨h₁, hi₁⟩ ⟨h₂, hi₂⟩ =>
    ⟨fun x => ((h₁ x).add (h₂ x)).congr_deriv (by simp [Pi.add_apply]; ring),
      integrable_add_sq (continuous_iff_continuousAt.mpr fun x => (h₁ x).continuousAt)
        (continuous_iff_continuousAt.mpr fun x => (h₂ x).continuousAt) hi₁ hi₂⟩
  smul_mem' := fun c _ ⟨hψ, hi⟩ =>
    ⟨fun x => ((hψ x).const_mul c).congr_deriv (by simp [Pi.smul_apply]; ring),
      integrable_smul_sq c hi⟩

/-- Subspace of `L²(ℝ)` solutions of `(∂_x + m(x)) ψ(x) = 0`. -/
def PosZeroMode (m : ℝ → ℝ) : Submodule ℝ (ℝ → ℝ) := mkZeroModeSubmodule (fun x => -m x)

/-- Subspace of `L²(ℝ)` solutions of `(-∂_x + m(x)) ψ(x) = 0`. -/
def NegZeroMode (m : ℝ → ℝ) : Submodule ℝ (ℝ → ℝ) := mkZeroModeSubmodule m

/-- Exact chiral duality `NegZeroMode m ≃ₗ[ℝ] PosZeroMode (-m)`. -/
def negZeroModeEquivPos (m : ℝ → ℝ) : NegZeroMode m ≃ₗ[ℝ] PosZeroMode (fun x => -m x) where
  toFun ψ := ⟨ψ.1, ⟨fun x => by simpa using ψ.2.1 x, ψ.2.2⟩⟩
  invFun ψ := ⟨ψ.1, ⟨fun x => by simpa using ψ.2.1 x, ψ.2.2⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma hasDerivAt_massAntideriv {m : ℝ → ℝ} (hm : Continuous m) (x : ℝ) :
    HasDerivAt (massAntideriv m) (m x) x :=
  intervalIntegral.integral_hasDerivAt_right
    (hm.intervalIntegrable 0 x) (hm.stronglyMeasurableAtFilter _ _) hm.continuousAt
lemma massAntideriv_zero (m : ℝ → ℝ) : massAntideriv m 0 = 0 := by simp [massAntideriv]
lemma massAntideriv_split {m : ℝ → ℝ} (hm : Continuous m) (a b : ℝ) :
    massAntideriv m b = massAntideriv m a + ∫ t in a..b, m t :=
  (intervalIntegral.integral_add_adjacent_intervals
    (hm.intervalIntegrable 0 a) (hm.intervalIntegrable a b)).symm

lemma hasDerivAt_posProfile {m : ℝ → ℝ} (hm : Continuous m) (x : ℝ) :
    HasDerivAt (posProfile m) (-m x * posProfile m x) x := by
  unfold posProfile
  have h1 : HasDerivAt (Real.exp ∘ fun t => -massAntideriv m t)
      (Real.exp (-massAntideriv m x) * (-m x)) x :=
    (Real.hasDerivAt_exp (-massAntideriv m x)).comp x (hasDerivAt_massAntideriv hm x).fun_neg
  exact h1.congr_deriv (by ring)

lemma hasDerivAt_negProfile {m : ℝ → ℝ} (hm : Continuous m) (x : ℝ) :
    HasDerivAt (negProfile m) (m x * negProfile m x) x := by
  unfold negProfile
  have h1 : HasDerivAt (Real.exp ∘ massAntideriv m) (Real.exp (massAntideriv m x) * m x) x :=
    (Real.hasDerivAt_exp (massAntideriv m x)).comp x (hasDerivAt_massAntideriv hm x)
  exact h1.congr_deriv (by ring)

/-- Integrating-factor uniqueness: every solution of `ψ' = -m ψ` equals `ψ(0) exp(-∫_0^x m)`. -/
theorem eq_mul_exp_neg_antideriv {m ψ : ℝ → ℝ} (hm : Continuous m)
    (hψ : ∀ x, HasDerivAt ψ (-m x * ψ x) x) (x : ℝ) :
    ψ x = ψ 0 * posProfile m x := by
  let g : ℝ → ℝ := fun t => ψ t * negProfile m t
  have hg : ∀ t, HasDerivAt g 0 t := fun t =>
    ((hψ t).fun_mul (hasDerivAt_negProfile hm t)).congr_deriv (by ring)
  have hconst : g x = ψ 0 := by
    have h := is_const_of_deriv_eq_zero (fun t => (hg t).differentiableAt) (fun t => (hg t).deriv) x 0
    simpa [g, negProfile, massAntideriv_zero] using h
  unfold posProfile
  have hmul : ψ x * (Real.exp (massAntideriv m x) * Real.exp (-massAntideriv m x)) =
      ψ 0 * Real.exp (-massAntideriv m x) := by
    calc ψ x * (Real.exp (massAntideriv m x) * Real.exp (-massAntideriv m x))
        = g x * Real.exp (-massAntideriv m x) := by simp [g, negProfile, mul_assoc]
      _ = ψ 0 * Real.exp (-massAntideriv m x) := by rw [hconst]
  rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at hmul

/-- Integrating-factor uniqueness: every solution of `ψ' = +m ψ` equals `ψ(0) exp(+∫_0^x m)`. -/
theorem eq_mul_exp_pos_antideriv {m ψ : ℝ → ℝ} (hm : Continuous m)
    (hψ : ∀ x, HasDerivAt ψ (m x * ψ x) x) (x : ℝ) :
    ψ x = ψ 0 * negProfile m x := by
  have h := eq_mul_exp_neg_antideriv (m := fun t => -m t) hm.neg (fun t => by simpa using hψ t) x
  have hneg : massAntideriv (fun t => -m t) x = -massAntideriv m x := by
    unfold massAntideriv; exact intervalIntegral.integral_neg
  simpa [posProfile, negProfile, hneg] using h

/-! ## Section 2: `L²(ℝ)` Normalizability Dichotomy and Jackiw-Rebbi / Callias Index Theorem -/

lemma integrableOn_exp_neg_mul_Ioi {c : ℝ} (hc : 0 < c) (R : ℝ) :
    IntegrableOn (fun x => Real.exp (-c * x)) (Ioi R) := by
  let F : ℝ → ℝ := fun x => -(1 / c) * Real.exp (-c * x)
  have hderiv : ∀ x, HasDerivAt F (Real.exp (-c * x)) x := fun x => by
    have hlin : HasDerivAt (fun t => -c * t) (-c) x := by simpa using (hasDerivAt_id' x).const_mul (-c)
    have hexp : HasDerivAt (Real.exp ∘ fun t => -c * t) (Real.exp (-c * x) * (-c)) x :=
      (Real.hasDerivAt_exp (-c * x)).comp x hlin
    exact (hexp.const_mul (-(1 / c))).congr_deriv (by field_simp [hc.ne'])
  have hcont : Continuous F := continuous_iff_continuousAt.mpr fun x => (hderiv x).continuousAt
  have htop : Tendsto F atTop (𝓝 0) := by
    have h1 : Tendsto (fun x : ℝ => -c * x) atTop atBot := by
      simpa [Function.comp_def, neg_mul] using tendsto_neg_atTop_atBot.comp (tendsto_id.const_mul_atTop hc)
    simpa [F] using (Real.tendsto_exp_atBot.comp h1).const_mul (-(1 / c))
  exact integrableOn_Ioi_deriv_of_nonneg hcont.continuousWithinAt
    (fun x _ => hderiv x) (fun x _ => (Real.exp_pos _).le) htop

lemma integrableOn_exp_pos_mul_Iic {c : ℝ} (hc : 0 < c) (R : ℝ) :
    IntegrableOn (fun x => Real.exp (c * x)) (Iic R) := by
  have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) volume volume :=
    Measure.measurePreserving_neg (volume : Measure ℝ)
  have hme : MeasurableEmbedding (Neg.neg : ℝ → ℝ) := (Homeomorph.neg ℝ).measurableEmbedding
  have hpre : (Neg.neg : ℝ → ℝ) ⁻¹' Iio R = Ioi (-R) := by ext t; simp
  have hIio : IntegrableOn (fun x => Real.exp (c * x)) (Iio R) :=
    (hmp.integrableOn_comp_preimage hme).mp (by
      rw [hpre]; simpa [Function.comp_def, mul_neg, neg_mul] using integrableOn_exp_neg_mul_Ioi hc (-R))
  rw [← Iio_union_right (a := R)]
  exact hIio.union (integrableOn_singleton (f := fun x => Real.exp (c * x)) (x := R) (hx := by simp))

lemma not_integrableOn_of_pos_le {f : ℝ → ℝ} {s : Set ℝ} {c : ℝ}
    (hs : MeasurableSet s) (hvol : volume s = ⊤) (hc : 0 < c) (h : ∀ x ∈ s, c ≤ f x) :
    ¬ IntegrableOn f s := by
  intro hf
  have hconst : IntegrableOn (fun _ : ℝ => c) s :=
    hf.mono' aestronglyMeasurable_const ((ae_restrict_iff' hs).mpr
      (Filter.Eventually.of_forall fun x hx => by
        rw [Real.norm_eq_abs, abs_of_pos hc]; exact h x hx))
  rw [integrableOn_const_iff] at hconst
  rcases hconst with h0 | hfin
  · rw [enorm_eq_zero] at h0; exact hc.ne' h0
  · rw [hvol] at hfin; exact lt_irrefl ⊤ hfin

/-- Kink normalizability: if `m(-∞) < 0 < m(+∞)`, then `exp(-∫_0^x m) ∈ L²(ℝ)`. -/
theorem integrable_posProfile_sq_of_kink {m : ℝ → ℝ} {mMinus mPlus : ℝ}
    (hm : Continuous m)
    (hbot : Tendsto m atBot (𝓝 mMinus)) (htop : Tendsto m atTop (𝓝 mPlus))
    (hMinus : mMinus < 0) (hPlus : 0 < mPlus) :
    Integrable (fun x => (posProfile m x) ^ 2) := by
  have hcont_p2 : Continuous (fun x => (posProfile m x) ^ 2) :=
    (Real.continuous_exp.comp (continuous_iff_continuousAt.mpr fun x =>
      (hasDerivAt_massAntideriv hm x).continuousAt).neg).pow 2
  rcases eventually_atTop.mp (htop.eventually (Ici_mem_nhds (show mPlus / 2 < mPlus by linarith)))
    with ⟨Rhi0, hRhi0⟩
  rcases eventually_atBot.mp (hbot.eventually (Iic_mem_nhds (show mMinus < mMinus / 2 by linarith)))
    with ⟨Rlo0, hRlo0⟩
  let Rhi := max Rhi0 0
  let Rlo := min Rlo0 0
  have h_int_hi : IntegrableOn (fun x => (posProfile m x) ^ 2) (Ioi Rhi) := by
    refine ((integrableOn_exp_neg_mul_Ioi hPlus Rhi).const_mul
      (Real.exp (-2 * massAntideriv m Rhi + mPlus * Rhi))).mono'
      hcont_p2.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Ioi).mpr
        (Filter.Eventually.of_forall fun x hx => ?_))
    have hsplit := massAntideriv_split hm Rhi x
    have h1 := intervalIntegral.integral_mono_on (le_of_lt hx)
      (intervalIntegrable_const (μ := volume) (c := mPlus / 2)) (hm.intervalIntegrable Rhi x)
      (fun t ht => hRhi0 t (le_trans (le_max_left _ _) ht.1))
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    unfold posProfile; rw [← Real.exp_nat_mul, ← Real.exp_add]; simp only [Nat.cast_ofNat]
    exact Real.exp_le_exp.mpr (by linarith)
  have h_int_lo : IntegrableOn (fun x => (posProfile m x) ^ 2) (Iic Rlo) := by
    refine ((integrableOn_exp_pos_mul_Iic (neg_pos.mpr hMinus) Rlo).const_mul
      (Real.exp (-2 * massAntideriv m Rlo + mMinus * Rlo))).mono'
      hcont_p2.aestronglyMeasurable ((ae_restrict_iff' measurableSet_Iic).mpr
        (Filter.Eventually.of_forall fun x hx => ?_))
    have hsplit := massAntideriv_split hm x Rlo
    have h1 := intervalIntegral.integral_mono_on hx
      (hm.intervalIntegrable x Rlo) (intervalIntegrable_const (μ := volume) (c := mMinus / 2))
      (fun t ht => hRlo0 t (le_trans ht.2 (min_le_left _ _)))
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    unfold posProfile; rw [← Real.exp_nat_mul, ← Real.exp_add]; simp only [Nat.cast_ofNat]
    exact Real.exp_le_exp.mpr (by linarith)
  have huniv : (Iic Rlo ∪ Icc Rlo Rhi) ∪ Ioi Rhi = (univ : Set ℝ) := by
    ext x; simp only [mem_union, mem_Iic, mem_Icc, mem_Ioi, mem_univ, iff_true]
    rcases le_or_gt x Rlo with h1 | h1
    · exact Or.inl (Or.inl h1)
    · rcases le_or_gt x Rhi with h2 | h2
      · exact Or.inl (Or.inr ⟨h1.le, h2⟩)
      · exact Or.inr h2
  rw [← integrableOn_univ, ← huniv]
  exact (h_int_lo.union hcont_p2.integrableOn_Icc).union h_int_hi

/-- If `m(+∞) < 0`, then `exp(-∫_0^x m)` fails to be in `L²(ℝ)`. -/
theorem not_integrable_posProfile_sq_of_mPlus_neg {m : ℝ → ℝ} {mPlus : ℝ}
    (hm : Continuous m) (htop : Tendsto m atTop (𝓝 mPlus)) (hPlus : mPlus < 0) :
    ¬ Integrable (fun x => (posProfile m x) ^ 2) := by
  intro hint
  rcases eventually_atTop.mp (htop.eventually (Iic_mem_nhds hPlus)) with ⟨Rhi, hRhi⟩
  have hbound : ∀ x ∈ Ioi Rhi, Real.exp (-2 * massAntideriv m Rhi) ≤ (posProfile m x) ^ 2 := fun x hx => by
    have hsplit := massAntideriv_split hm Rhi x
    have hmono : ∫ t in Rhi..x, m t ≤ 0 := by
      simpa using intervalIntegral.integral_mono_on (le_of_lt hx)
        (hm.intervalIntegrable Rhi x) (intervalIntegrable_const (μ := volume) (c := (0 : ℝ)))
        (fun t ht => hRhi t ht.1)
    unfold posProfile; rw [← Real.exp_nat_mul]; simp only [Nat.cast_ofNat]
    exact Real.exp_le_exp.mpr (by linarith)
  exact not_integrableOn_of_pos_le measurableSet_Ioi Real.volume_Ioi (Real.exp_pos _) hbound hint.integrableOn

/-- If `m(-∞) > 0`, then `exp(-∫_0^x m)` fails to be in `L²(ℝ)`. -/
theorem not_integrable_posProfile_sq_of_mMinus_pos {m : ℝ → ℝ} {mMinus : ℝ}
    (hm : Continuous m) (hbot : Tendsto m atBot (𝓝 mMinus)) (hMinus : 0 < mMinus) :
    ¬ Integrable (fun x => (posProfile m x) ^ 2) := by
  intro hint
  rcases eventually_atBot.mp (hbot.eventually (Ici_mem_nhds hMinus)) with ⟨Rlo, hRlo⟩
  have hbound : ∀ x ∈ Iic Rlo, Real.exp (-2 * massAntideriv m Rlo) ≤ (posProfile m x) ^ 2 := fun x hx => by
    have hsplit := massAntideriv_split hm x Rlo
    have hmono : 0 ≤ ∫ t in x..Rlo, m t := by
      simpa using intervalIntegral.integral_mono_on hx
        (intervalIntegrable_const (μ := volume) (c := (0 : ℝ))) (hm.intervalIntegrable x Rlo)
        (fun t ht => hRlo t ht.2)
    unfold posProfile; rw [← Real.exp_nat_mul]; simp only [Nat.cast_ofNat]
    exact Real.exp_le_exp.mpr (by linarith)
  exact not_integrableOn_of_pos_le measurableSet_Iic Real.volume_Iic (Real.exp_pos _) hbound hint.integrableOn

lemma subsingleton_posZeroMode_of_not_integrable {m : ℝ → ℝ} (hm : Continuous m)
    (hnot : ¬ Integrable (fun x => (posProfile m x) ^ 2)) :
    Subsingleton (PosZeroMode m) := by
  refine ⟨fun ψ₁ ψ₂ => ?_⟩
  have hzero : ∀ ψ : PosZeroMode m, ψ.1 0 = 0 := fun ψ => by
    by_contra hne
    have heq : (fun x => (posProfile m x) ^ 2) = fun x => (ψ.1 0)⁻¹ ^ 2 * (ψ.1 x) ^ 2 := by
      funext x; rw [eq_mul_exp_neg_antideriv hm ψ.2.1 x, mul_pow]; field_simp [hne]
    exact hnot (heq ▸ ψ.2.2.const_mul ((ψ.1 0)⁻¹ ^ 2))
  ext x
  rw [eq_mul_exp_neg_antideriv hm ψ₁.2.1 x, eq_mul_exp_neg_antideriv hm ψ₂.2.1 x, hzero ψ₁, hzero ψ₂]

lemma finrank_posZeroMode_eq_one {m : ℝ → ℝ} (hm : Continuous m)
    (hint : Integrable (fun x => (posProfile m x) ^ 2)) :
    Module.finrank ℝ (PosZeroMode m) = 1 := by
  let e : PosZeroMode m ≃ₗ[ℝ] ℝ :=
    { toFun := fun ψ => ψ.1 0
      invFun := fun c => ⟨fun x => c * posProfile m x,
        ⟨fun x => ((hasDerivAt_posProfile hm x).const_mul c).congr_deriv (by ring),
          by simpa [mul_pow] using hint.const_mul (c ^ 2)⟩⟩
      left_inv := fun ψ => by ext x; exact (eq_mul_exp_neg_antideriv hm ψ.2.1 x).symm
      right_inv := fun c => by simp [posProfile, massAntideriv_zero]
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [e.finrank_eq, Module.finrank_self]

lemma finrank_posZeroMode_eq_zero {m : ℝ → ℝ} (hm : Continuous m)
    (hnot : ¬ Integrable (fun x => (posProfile m x) ^ 2)) :
    Module.finrank ℝ (PosZeroMode m) = 0 :=
  have := subsingleton_posZeroMode_of_not_integrable hm hnot
  Module.finrank_zero_of_subsingleton

/-- Kink case (`m(-∞) < 0 < m(+∞)`): exactly one `+` zero mode and zero `-` zero modes. -/
theorem jackiw_rebbi_kink {m : ℝ → ℝ} {mMinus mPlus : ℝ}
    (hm : Continuous m) (hbot : Tendsto m atBot (𝓝 mMinus)) (htop : Tendsto m atTop (𝓝 mPlus))
    (hMinus : mMinus < 0) (hPlus : 0 < mPlus) :
    Module.finrank ℝ (PosZeroMode m) = 1 ∧ Module.finrank ℝ (NegZeroMode m) = 0 := by
  refine ⟨finrank_posZeroMode_eq_one hm (integrable_posProfile_sq_of_kink hm hbot htop hMinus hPlus), ?_⟩
  rw [(negZeroModeEquivPos m).finrank_eq]
  exact finrank_posZeroMode_eq_zero hm.neg
    (not_integrable_posProfile_sq_of_mPlus_neg hm.neg htop.neg (neg_lt_zero.mpr hPlus))

/-- Anti-kink case (`m(-∞) > 0 > m(+∞)`): zero `+` zero modes and exactly one `-` zero mode. -/
theorem jackiw_rebbi_antikink {m : ℝ → ℝ} {mMinus mPlus : ℝ}
    (hm : Continuous m) (hbot : Tendsto m atBot (𝓝 mMinus)) (htop : Tendsto m atTop (𝓝 mPlus))
    (hMinus : 0 < mMinus) (hPlus : mPlus < 0) :
    Module.finrank ℝ (PosZeroMode m) = 0 ∧ Module.finrank ℝ (NegZeroMode m) = 1 := by
  have hk := jackiw_rebbi_kink hm.neg hbot.neg htop.neg (neg_lt_zero.mpr hMinus) (neg_pos.mpr hPlus)
  refine ⟨finrank_posZeroMode_eq_zero hm (not_integrable_posProfile_sq_of_mPlus_neg hm htop hPlus), ?_⟩
  rw [(negZeroModeEquivPos m).finrank_eq]; exact hk.1

/-- Trivial sector (`m(-∞) * m(+∞) > 0`): no `L²` zero modes of either chirality. -/
theorem jackiw_rebbi_trivial {m : ℝ → ℝ} {mMinus mPlus : ℝ}
    (hm : Continuous m) (hbot : Tendsto m atBot (𝓝 mMinus)) (htop : Tendsto m atTop (𝓝 mPlus))
    (hsame : 0 < mMinus * mPlus) :
    Module.finrank ℝ (PosZeroMode m) = 0 ∧ Module.finrank ℝ (NegZeroMode m) = 0 := by
  rcases mul_pos_iff.mp hsame with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · refine ⟨finrank_posZeroMode_eq_zero hm (not_integrable_posProfile_sq_of_mMinus_pos hm hbot h1), ?_⟩
    rw [(negZeroModeEquivPos m).finrank_eq]
    exact finrank_posZeroMode_eq_zero hm.neg
      (not_integrable_posProfile_sq_of_mPlus_neg hm.neg htop.neg (neg_lt_zero.mpr h2))
  · refine ⟨finrank_posZeroMode_eq_zero hm (not_integrable_posProfile_sq_of_mPlus_neg hm htop h2), ?_⟩
    rw [(negZeroModeEquivPos m).finrank_eq]
    exact finrank_posZeroMode_eq_zero hm.neg
      (not_integrable_posProfile_sq_of_mMinus_pos hm.neg hbot.neg (neg_pos.mpr h1))

/-- Exact Jackiw-Rebbi (1976) / Callias domain-wall fermion zero-mode index theorem. -/
theorem jackiw_rebbi_index_theorem {m : ℝ → ℝ} {mMinus mPlus : ℝ}
    (hm : Continuous m) (hbot : Tendsto m atBot (𝓝 mMinus)) (htop : Tendsto m atTop (𝓝 mPlus))
    (hMinus : mMinus ≠ 0) (hPlus : mPlus ≠ 0) :
    (Module.finrank ℝ (PosZeroMode m) : ℤ) - (Module.finrank ℝ (NegZeroMode m) : ℤ) =
      ((if 0 < mPlus then (1 : ℤ) else -1) - (if 0 < mMinus then (1 : ℤ) else -1)) / 2 := by
  rcases lt_or_gt_of_ne hMinus with hm1 | hm1 <;> rcases lt_or_gt_of_ne hPlus with hp1 | hp1
  · have h := jackiw_rebbi_trivial hm hbot htop (mul_pos_of_neg_of_neg hm1 hp1)
    simp [h.1, h.2, not_lt.mpr hm1.le, not_lt.mpr hp1.le]
  · have h := jackiw_rebbi_kink hm hbot htop hm1 hp1; simp [h.1, h.2, not_lt.mpr hm1.le, hp1]
  · have h := jackiw_rebbi_antikink hm hbot htop hm1 hp1; simp [h.1, h.2, hm1, not_lt.mpr hp1.le]
  · have h := jackiw_rebbi_trivial hm hbot htop (mul_pos hm1 hp1); simp [h.1, h.2, hm1, hp1]

/-! ## Section 3: Concrete `φ⁴` Kink Zero Mode and Supersymmetric `L²` Norm -/

/-- Closed-form Jackiw-Rebbi zero mode `ψ_+(x) = cosh(κ (x - x₀)) ^ (-(g v / κ))` on a `φ⁴` kink. -/
def phi4ZeroMode (g lam v x₀ x : ℝ) : ℝ :=
  (Real.cosh (phi4Kappa lam v * (x - x₀))) ^ (-(g * v / phi4Kappa lam v))

/-- Exact first-order Dirac zero-mode ODE `(∂_x + g φ_K(x)) ψ_+(x) = 0`. -/
theorem hasDerivAt_phi4ZeroMode {lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v) (g x₀ x : ℝ) :
    HasDerivAt (phi4ZeroMode g lam v x₀)
      (-(g * phi4Kink lam v x₀ x) * phi4ZeroMode g lam v x₀ x) x := by
  unfold phi4ZeroMode
  set κ := phi4Kappa lam v
  set u := κ * (x - x₀)
  have hκ : κ ≠ 0 := (phi4Kappa_pos hlam hv).ne'
  have hcpos : 0 < Real.cosh u := Real.cosh_pos u
  have hlin : HasDerivAt (fun t => κ * (t - x₀)) κ x := by
    simpa using ((hasDerivAt_id' x).sub_const x₀).const_mul κ
  have hcosh : HasDerivAt (fun t => Real.cosh (κ * (t - x₀))) (Real.sinh u * κ) x :=
    show HasDerivAt (Real.cosh ∘ fun t => κ * (t - x₀)) (Real.sinh u * κ) x from
      (Real.hasDerivAt_cosh u).comp x hlin
  refine (hcosh.rpow_const (Or.inl hcpos.ne') (p := -(g * v / κ))).congr_deriv ?_
  unfold phi4Kink
  rw [Real.tanh_eq_sinh_div_cosh, Real.rpow_sub hcpos, Real.rpow_one]
  field_simp [hκ, hcpos.ne']; ring

/-- Exact Jackiw-Rebbi index `+1` on a `φ⁴` kink (`g > 0`), with `phi4ZeroMode ∈ PosZeroMode`. -/
theorem phi4Kink_jackiw_rebbi_index {g lam v : ℝ} (hg : 0 < g) (hlam : 0 < lam) (hv : 0 < v)
    (x₀ : ℝ) :
    Module.finrank ℝ (PosZeroMode (fun x => g * phi4Kink lam v x₀ x)) = 1 ∧
    Module.finrank ℝ (NegZeroMode (fun x => g * phi4Kink lam v x₀ x)) = 0 ∧
    phi4ZeroMode g lam v x₀ ∈ PosZeroMode (fun x => g * phi4Kink lam v x₀ x) := by
  have hm : Continuous (fun x => g * phi4Kink lam v x₀ x) :=
    continuous_const.mul (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_phi4Kink lam v x₀ x).continuousAt)
  have hasy := phi4Kink_asymptotics hlam hv x₀
  have hbot : Tendsto (fun x => g * phi4Kink lam v x₀ x) atBot (𝓝 (-(g * v))) := by
    simpa [mul_neg] using hasy.1.const_mul g
  have htop : Tendsto (fun x => g * phi4Kink lam v x₀ x) atTop (𝓝 (g * v)) := hasy.2.const_mul g
  have hgv : 0 < g * v := mul_pos hg hv
  have hk := jackiw_rebbi_kink hm hbot htop (neg_lt_zero.mpr hgv) hgv
  refine ⟨hk.1, hk.2, fun x => hasDerivAt_phi4ZeroMode hlam hv g x₀ x, ?_⟩
  have heq : (fun x => (phi4ZeroMode g lam v x₀ x) ^ 2) =
      fun x => (phi4ZeroMode g lam v x₀ 0) ^ 2 * (posProfile (fun t => g * phi4Kink lam v x₀ t) x) ^ 2 := by
    funext x
    rw [eq_mul_exp_neg_antideriv hm (fun t => hasDerivAt_phi4ZeroMode hlam hv g x₀ t) x, mul_pow]
  rw [heq]; exact (integrable_posProfile_sq_of_kink hm hbot htop (neg_lt_zero.mpr hgv) hgv).const_mul _

/-- Exact Jackiw-Rebbi index `-1` on a `φ⁴` anti-kink (`g > 0`). -/
theorem phi4AntiKink_jackiw_rebbi_index {g lam v : ℝ} (hg : 0 < g) (hlam : 0 < lam) (hv : 0 < v)
    (x₀ : ℝ) :
    Module.finrank ℝ (PosZeroMode (fun x => g * phi4AntiKink lam v x₀ x)) = 0 ∧
    Module.finrank ℝ (NegZeroMode (fun x => g * phi4AntiKink lam v x₀ x)) = 1 := by
  have hm : Continuous (fun x => g * phi4AntiKink lam v x₀ x) :=
    continuous_const.mul (continuous_iff_continuousAt.mpr fun x => (hasDerivAt_phi4AntiKink lam v x₀ x).continuousAt)
  have hasy := phi4Kink_asymptotics hlam hv x₀
  have hbot : Tendsto (fun x => g * phi4AntiKink lam v x₀ x) atBot (𝓝 (g * v)) := by
    change Tendsto (fun x => g * -phi4Kink lam v x₀ x) atBot (𝓝 (g * v))
    simpa [mul_neg] using hasy.1.neg.const_mul g
  have htop : Tendsto (fun x => g * phi4AntiKink lam v x₀ x) atTop (𝓝 (-(g * v))) := by
    change Tendsto (fun x => g * -phi4Kink lam v x₀ x) atTop (𝓝 (-(g * v)))
    simpa [mul_neg] using hasy.2.neg.const_mul g
  exact jackiw_rebbi_antikink hm hbot htop (mul_pos hg hv) (neg_lt_zero.mpr (mul_pos hg hv))

/-- Exact `L²` norm squared `∫ ψ_+² = 2 / κ` at the supersymmetric Yukawa coupling `g v = κ`. -/
theorem phi4ZeroMode_susy_norm {g lam v : ℝ} (hlam : 0 < lam) (hv : 0 < v)
    (hsusy : g * v = phi4Kappa lam v) (x₀ : ℝ) :
    (∀ x, phi4ZeroMode g lam v x₀ x = 1 / Real.cosh (phi4Kappa lam v * (x - x₀))) ∧
    ∫ x : ℝ, (phi4ZeroMode g lam v x₀ x) ^ 2 = 2 / phi4Kappa lam v := by
  set κ := phi4Kappa lam v
  have hκ : 0 < κ := phi4Kappa_pos hlam hv
  have hform : ∀ x, phi4ZeroMode g lam v x₀ x = 1 / Real.cosh (κ * (x - x₀)) := fun x => by
    unfold phi4ZeroMode; rw [hsusy, div_self hκ.ne', Real.rpow_neg_one, one_div]
  refine ⟨hform, ?_⟩
  let F : ℝ → ℝ := fun x => (1 / κ) * Real.tanh (κ * (x - x₀))
  have hderiv : ∀ x, HasDerivAt F ((phi4ZeroMode g lam v x₀ x) ^ 2) x := fun x =>
    ((hasDerivAt_tanh_mul_sub κ x₀ x).const_mul (1 / κ)).congr_deriv (by rw [hform x]; field_simp [hκ.ne'])
  have htop : Tendsto F atTop (𝓝 (1 / κ)) := by
    have h := (tendsto_tanh_atTop.comp ((tendsto_id.atTop_add (tendsto_const_nhds (x := -x₀))).const_mul_atTop hκ)).const_mul (1 / κ)
    rw [mul_one] at h; simpa [F, sub_eq_add_neg] using h
  have hbot : Tendsto F atBot (𝓝 (-(1 / κ))) := by
    have h := (tendsto_tanh_atBot.comp ((tendsto_id.atBot_add (tendsto_const_nhds (x := -x₀))).const_mul_atBot hκ)).const_mul (1 / κ)
    rw [mul_neg_one] at h; simpa [F, sub_eq_add_neg] using h
  have hres := integrable_and_integral_of_hasDerivAt_nonneg hderiv (fun x => sq_nonneg _) hbot htop
  rw [hres.2]; ring

/-! ## Section 4: 4D Kaplan Domain-Wall Chiral Fermion Factorization and Master Theorem -/

/-- Explicit 4×4 Weyl-basis chirality matrix `γ₅ = diag(1, 1, -1, -1)`. -/
def gamma5 : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.of fun i j => if i = j then (if i.val < 2 then 1 else -1) else 0

/-- Explicit 4×4 Weyl-basis Euclidean 3D gamma matrices `γ_μ = [[0, σ_μ], [σ_μ, 0]]`. -/
def gamma3 : Fin 3 → Matrix (Fin 4) (Fin 4) ℂ
  | 0 => Matrix.of fun i j =>
      if (i = 0 ∧ j = 3) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 0) then 1 else 0
  | 1 => Matrix.of fun i j =>
      if (i = 0 ∧ j = 3) ∨ (i = 2 ∧ j = 1) then -Complex.I
      else if (i = 1 ∧ j = 2) ∨ (i = 3 ∧ j = 0) then Complex.I else 0
  | 2 => Matrix.of fun i j =>
      if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then 1
      else if (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then -1 else 0

/-- Euclidean 4D Clifford relations `{γ_μ, γ_ν} = 2 δ_{μν}`, `{γ_μ, γ₅} = 0`, `γ₅² = 1`. -/
theorem clifford4D_relations :
    gamma5 * gamma5 = 1 ∧
    (∀ μ : Fin 3, gamma3 μ * gamma5 + gamma5 * gamma3 μ = 0) ∧
    (∀ μ ν : Fin 3, gamma3 μ * gamma3 ν + gamma3 ν * gamma3 μ = if μ = ν then (2 : ℂ) • 1 else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j; fin_cases i <;> fin_cases j <;> simp [gamma5, Matrix.mul_apply]
  · intro μ; fin_cases μ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [gamma3, gamma5, Matrix.mul_apply]
  · intro μ ν; fin_cases μ <;> fin_cases ν <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [gamma3, Matrix.mul_apply] <;> norm_num

/-- 3D coordinate partial derivative on 4-component complex spinor fields. -/
def partialDeriv3C (μ : Fin 3) (χ : (Fin 3 → ℝ) → (Fin 4 → ℂ)) (x : Fin 3 → ℝ) : Fin 4 → ℂ :=
  fun a => deriv (fun t : ℝ => χ (Function.update x μ t) a) (x μ)

/-- 3D massless Dirac operator `D₃ χ = ∑_μ γ_μ ∂_μ χ`. -/
def dirac3D (χ : (Fin 3 → ℝ) → (Fin 4 → ℂ)) (x : Fin 3 → ℝ) : Fin 4 → ℂ :=
  ∑ μ : Fin 3, (gamma3 μ).mulVec (partialDeriv3C μ χ x)

/-- 4D Kaplan domain-wall Dirac operator `(D₃ + γ₅ ∂₄ + m(x₄)) Ψ`. -/
def domainWallDirac4D (m : ℝ → ℝ) (Ψ : (Fin 3 → ℝ) → ℝ → (Fin 4 → ℂ))
    (x3 : Fin 3 → ℝ) (x₄ : ℝ) : Fin 4 → ℂ :=
  dirac3D (fun y => Ψ y x₄) x3 +
    gamma5.mulVec (fun a => deriv (fun t : ℝ => Ψ x3 t a) x₄) +
    (m x₄ : ℂ) • Ψ x3 x₄

lemma hasDerivAt_ofReal_mul {ψ : ℝ → ℝ} {d x : ℝ} (c : ℂ) (hψ : HasDerivAt ψ d x) :
    HasDerivAt (fun t : ℝ => (ψ t : ℂ) * c) ((d : ℂ) * c) x :=
  ((Complex.ofRealCLM.hasFDerivAt (x := ψ x)).comp_hasDerivAt x hψ).mul_const c

lemma dirac3D_const_smul {χ : (Fin 3 → ℝ) → (Fin 4 → ℂ)} {x3 : Fin 3 → ℝ} (c : ℂ)
    (hχ_diff : ∀ (μ : Fin 3) (a : Fin 4),
      DifferentiableAt ℝ (fun t : ℝ => χ (Function.update x3 μ t) a) (x3 μ)) :
    dirac3D (fun y => c • χ y) x3 = c • dirac3D χ x3 := by
  unfold dirac3D; rw [Finset.smul_sum]
  refine Finset.sum_congr rfl fun μ _ => ?_
  have hp : partialDeriv3C μ (fun y => c • χ y) x3 = c • partialDeriv3C μ χ x3 := by
    ext a; unfold partialDeriv3C; simp only [Pi.smul_apply, smul_eq_mul]
    exact deriv_const_mul c (hχ_diff μ a)
  rw [hp, Matrix.mulVec_smul]

lemma sum_norm_smul_sq (c : ℝ) (v : Fin 4 → ℂ) :
    (∑ a : Fin 4, ‖((c : ℂ) • v) a‖ ^ 2) = (∑ a : Fin 4, ‖v a‖ ^ 2) * c ^ 2 := by
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => ?_
  simp [Pi.smul_apply, smul_eq_mul, mul_pow, mul_comm]

/-- 4D Kaplan domain-wall positive-chirality factorization: any 3D massless positive-chirality
Weyl spinor `χ` (`D₃ χ = 0`, `γ₅ χ = +χ`) multiplied by `ψ ∈ PosZeroMode m` solves the 4D
domain-wall Dirac equation and is `L²`-localized in the extra dimension `x₄`. -/
theorem kaplan_domain_wall_pos_chiral_solution {m : ℝ → ℝ}
    {χ : (Fin 3 → ℝ) → (Fin 4 → ℂ)} {ψ : ℝ → ℝ}
    (hψ : ψ ∈ PosZeroMode m)
    (hχ_diff : ∀ (x3 : Fin 3 → ℝ) (μ : Fin 3) (a : Fin 4),
      DifferentiableAt ℝ (fun t : ℝ => χ (Function.update x3 μ t) a) (x3 μ))
    (hD3 : ∀ x3, dirac3D χ x3 = 0)
    (hchiral : ∀ x3, gamma5.mulVec (χ x3) = χ x3) :
    (∀ x3 x₄, domainWallDirac4D m (fun y t => (ψ t : ℂ) • χ y) x3 x₄ = 0) ∧
    (∀ x3, Integrable (fun x₄ => ∑ a : Fin 4, ‖((ψ x₄ : ℂ) • χ x3) a‖ ^ 2)) := by
  refine ⟨fun x3 x₄ => ?_, fun x3 => by simp_rw [sum_norm_smul_sq]; exact hψ.2.const_mul _⟩
  unfold domainWallDirac4D
  have hd4 : (fun a => deriv (fun t : ℝ => ((ψ t : ℂ) • χ x3) a) x₄) =
      (-(m x₄ : ℂ) * (ψ x₄ : ℂ)) • χ x3 := by
    ext a; simpa [Pi.smul_apply, smul_eq_mul, mul_assoc] using
      (hasDerivAt_ofReal_mul (χ x3 a) (hψ.1 x₄)).deriv
  rw [dirac3D_const_smul (ψ x₄ : ℂ) (hχ_diff x3), hD3 x3, smul_zero, zero_add,
    hd4, Matrix.mulVec_smul, hchiral x3]
  ext a; simp [Pi.smul_apply, smul_eq_mul]; ring

/-- Opposite-chirality `L²` no-go on a kink (in fact whenever `m(+∞) > 0`): no nontrivial
negative-chirality (`γ₅ χ = -χ`) factorized 4D zero mode is `L²`-normalizable in `x₄`. -/
theorem kaplan_domain_wall_neg_chiral_no_zero_mode {m : ℝ → ℝ} {mPlus : ℝ}
    (hm : Continuous m) (htop : Tendsto m atTop (𝓝 mPlus)) (hPlus : 0 < mPlus)
    {χ : (Fin 3 → ℝ) → (Fin 4 → ℂ)} {x3 : Fin 3 → ℝ} {ψ : ℝ → ℝ}
    (hχ_ne : χ x3 ≠ 0)
    (hχ_diff : ∀ (μ : Fin 3) (a : Fin 4),
      DifferentiableAt ℝ (fun t : ℝ => χ (Function.update x3 μ t) a) (x3 μ))
    (hD3 : dirac3D χ x3 = 0)
    (hchiral : gamma5.mulVec (χ x3) = -(χ x3))
    (hψ_diff : ∀ x₄, DifferentiableAt ℝ ψ x₄)
    (hsol : ∀ x₄, domainWallDirac4D m (fun y t => (ψ t : ℂ) • χ y) x3 x₄ = 0)
    (hL2 : Integrable (fun x₄ => ∑ a : Fin 4, ‖((ψ x₄ : ℂ) • χ x3) a‖ ^ 2)) :
    ∀ x₄, ψ x₄ = 0 := by
  have hnorm_pos : 0 < ∑ a : Fin 4, ‖χ x3 a‖ ^ 2 := by
    rcases Function.ne_iff.mp hχ_ne with ⟨a₀, ha₀⟩
    exact Finset.sum_pos' (fun a _ => sq_nonneg _) ⟨a₀, Finset.mem_univ a₀, by positivity⟩
  have hψ_ode : ∀ x₄, HasDerivAt ψ (m x₄ * ψ x₄) x₄ := fun x₄ => by
    have hd4 : (fun a => deriv (fun t : ℝ => ((ψ t : ℂ) • χ x3) a) x₄) =
        ((deriv ψ x₄ : ℝ) : ℂ) • χ x3 := by
      ext a; simpa [Pi.smul_apply, smul_eq_mul] using
        (hasDerivAt_ofReal_mul (χ x3 a) (hψ_diff x₄).hasDerivAt).deriv
    have h0 := hsol x₄; unfold domainWallDirac4D at h0
    rw [dirac3D_const_smul (ψ x₄ : ℂ) hχ_diff, hD3, smul_zero, zero_add,
      hd4, Matrix.mulVec_smul, hchiral] at h0
    rcases Function.ne_iff.mp hχ_ne with ⟨a₀, ha₀⟩
    have ha := congr_fun h0 a₀
    simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul, mul_neg] at ha
    have hc0 : -((deriv ψ x₄ : ℝ) : ℂ) + (m x₄ : ℂ) * (ψ x₄ : ℂ) = 0 :=
      (mul_eq_zero.mp (show (-((deriv ψ x₄ : ℝ) : ℂ) + (m x₄ : ℂ) * (ψ x₄ : ℂ)) * χ x3 a₀ = 0 by
        linear_combination ha)).resolve_right ha₀
    have hre := congr_arg Complex.re hc0; simp at hre
    rw [show m x₄ * ψ x₄ = deriv ψ x₄ by linarith]; exact (hψ_diff x₄).hasDerivAt
  have hψ_L2 : Integrable (fun x₄ => (ψ x₄) ^ 2) := by
    have heq : (fun x₄ => (ψ x₄) ^ 2) =
        fun x₄ => (∑ a : Fin 4, ‖χ x3 a‖ ^ 2)⁻¹ * (∑ a : Fin 4, ‖((ψ x₄ : ℂ) • χ x3) a‖ ^ 2) := by
      funext x₄; rw [sum_norm_smul_sq]; field_simp [hnorm_pos.ne']
    rw [heq]; exact hL2.const_mul _
  have : Subsingleton (PosZeroMode (fun t => -m t)) :=
    subsingleton_posZeroMode_of_not_integrable hm.neg
      (not_integrable_posProfile_sq_of_mPlus_neg hm.neg htop.neg (neg_lt_zero.mpr hPlus))
  have hmem : ψ ∈ PosZeroMode (fun t => -m t) := ⟨fun x₄ => by simpa using hψ_ode x₄, hψ_L2⟩
  intro x₄; exact congr_fun (congr_arg Subtype.val (Subsingleton.elim (⟨ψ, hmem⟩ : PosZeroMode _) 0)) x₄

/-- Non-vacuity sanity check: constant Weyl spinor `![1, 0, 0, 0]` yields an explicit
`L²`-localized 4D Kaplan domain-wall zero mode on the `φ⁴` kink. -/
theorem kaplan_concrete_weyl_zero_mode {g lam v : ℝ} (hg : 0 < g) (hlam : 0 < lam) (hv : 0 < v)
    (x₀ : ℝ) :
    let χ : (Fin 3 → ℝ) → (Fin 4 → ℂ) := fun _ => ![1, 0, 0, 0]
    (∀ x3 x₄, domainWallDirac4D (fun x => g * phi4Kink lam v x₀ x)
      (fun y t => (phi4ZeroMode g lam v x₀ t : ℂ) • χ y) x3 x₄ = 0) ∧
    (∀ x3, Integrable (fun x₄ => ∑ a : Fin 4, ‖((phi4ZeroMode g lam v x₀ x₄ : ℂ) • χ x3) a‖ ^ 2)) := by
  intro χ
  refine kaplan_domain_wall_pos_chiral_solution (phi4Kink_jackiw_rebbi_index hg hlam hv x₀).2.2
    (fun _ _ _ => differentiableAt_const _) (fun x3 => ?_) (fun x3 => ?_)
  · unfold dirac3D partialDeriv3C; ext a; simp [χ, Matrix.mulVec, dotProduct]
  · ext a; fin_cases a <;> simp [χ, gamma5, Matrix.mulVec, dotProduct]

/-- Master summary theorem uniting exact 1D `φ⁴` and Sine-Gordon BPS kink masses, Pöschl-Teller
bound states and SUSY stability, and the exact Jackiw-Rebbi / Callias index theorem. -/
theorem kinks_and_jackiw_rebbi_master {lam v mSG g : ℝ}
    (hlam : 0 < lam) (hv : 0 < v) (hmSG : 0 < mSG) (hg : 0 < g) (x₀ : ℝ) :
    (∫ x : ℝ, phi4EnergyDensity lam v (phi4Kink lam v x₀) x =
      (4 / 3 : ℝ) * v ^ 3 * Real.sqrt (lam / 2)) ∧
    (∫ x : ℝ, sgEnergyDensity mSG (sgKink mSG x₀) x = 8 * mSG) ∧
    (∀ x, fluctOp (phi4Kappa lam v) (eta0 (phi4Kappa lam v)) x = 0) ∧
    (∀ x, fluctOp (phi4Kappa lam v) (eta1 (phi4Kappa lam v)) x =
      (3 * (phi4Kappa lam v) ^ 2) * eta1 (phi4Kappa lam v) x) ∧
    (∫ x : ℝ, (eta0 (phi4Kappa lam v) x) ^ 2 = 4 / (3 * phi4Kappa lam v)) ∧
    (∫ x : ℝ, (eta1 (phi4Kappa lam v) x) ^ 2 = 2 / (3 * phi4Kappa lam v)) ∧
    (∫ x : ℝ, eta0 (phi4Kappa lam v) x * eta1 (phi4Kappa lam v) x = 0) ∧
    (Module.finrank ℝ (PosZeroMode (fun x => g * phi4Kink lam v x₀ x)) = 1 ∧
      Module.finrank ℝ (NegZeroMode (fun x => g * phi4Kink lam v x₀ x)) = 0) ∧
    (Module.finrank ℝ (PosZeroMode (fun x => g * phi4AntiKink lam v x₀ x)) = 0 ∧
      Module.finrank ℝ (NegZeroMode (fun x => g * phi4AntiKink lam v x₀ x)) = 1) := by
  have hκ := phi4Kappa_pos hlam hv
  exact ⟨phi4Kink_energy_eq hlam hv x₀, sgKink_energy_eq hmSG x₀,
    fun x => (susyA_and_fluctOp_eta0 (phi4Kappa lam v) x).2,
    fun x => fluctOp_eta1 (phi4Kappa lam v) x,
    (integral_eta0_sq hκ).2, (integral_eta1_sq hκ).2, (integral_eta0_mul_eta1 hκ).2,
    ⟨(phi4Kink_jackiw_rebbi_index hg hlam hv x₀).1,
      (phi4Kink_jackiw_rebbi_index hg hlam hv x₀).2.1⟩,
    phi4AntiKink_jackiw_rebbi_index hg hlam hv x₀⟩

end EverythingIsALie.Gauge.JackiwRebbiZeroMode
