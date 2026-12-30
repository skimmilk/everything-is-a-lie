/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.TachyonicSU11Induced
import SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge.SU11Haar

/-!
# Unimodular `SU(1, 1)` Haar Measure & Tachyonic Polar Measure on `SL(2, ℂ) = T_μ · SU(1, 1)`

1. **Unimodular `SU(1, 1)` Haar Measure (`su11HaarSub`):** Equips `SU11` (with its canonical
   subtype Borel structure) with its bi-invariant Haar measure, proving full right-invariance via
   `su11Conj`, `su11Rot π * su11Boost t * (su11Rot π)⁻¹ = su11Boost (-t)`, and Cartan `KAK`.
2. **Tachyonic Polar Decomposition & Left-Invariant `SL(2, ℂ)` Measure (`tachyonPolar`,
   `tachyonPolarInv`, `sl2TachyonMeasure`):** Pushes `(lorentzTachyonicMeasure μ) × su11HaarSub`
   forward to a nonzero, σ-finite, open-positive, left-`SL(2, ℂ)`-invariant and right-`SU(1, 1)`-
   invariant Borel measure on `SL(2, ℂ)`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
open Complex Matrix MeasureTheory Filter Topology
open scoped Matrix InnerProductSpace ENNReal Topology
noncomputable section

namespace TachyonicMackey

/-! ### Section 1: Subtype Borel Instances & Unimodular Haar Measure on `SU(1, 1)` -/

scoped instance instBorelSpaceSU11Sub : BorelSpace SU11 := Subtype.borelSpace _

scoped instance instLocallyCompactSpaceSU11Sub : LocallyCompactSpace SU11 :=
  isClosedEmbedding_su11ToMat2.locallyCompactSpace

scoped instance instSecondCountableSU11Sub : SecondCountableTopology SU11 :=
  isClosedEmbedding_su11ToMat2.isInducing.secondCountableTopology

scoped instance instSecondCountableSL2CSub : SecondCountableTopology SL2C :=
  isClosedEmbedding_matOfSL2C.isInducing.secondCountableTopology

scoped instance instT2SpaceSU11Sub : T2Space SU11 :=
  isClosedEmbedding_su11ToMat2.isEmbedding.t2Space

scoped instance instSigmaCompactSU11Sub : SigmaCompactSpace SU11 :=
  isClosedEmbedding_su11ToMat2.sigmaCompactSpace

/-- Compact neighborhood of `1 : SU11` normalizing `su11HaarSub`. -/
def su11PosCompactSub : TopologicalSpace.PositiveCompacts SU11 :=
  let h := exists_compact_mem_nhds (1 : SU11)
  ⟨⟨Classical.choose h, (Classical.choose_spec h).1⟩,
    ⟨1, mem_interior_iff_mem_nhds.mpr (Classical.choose_spec h).2⟩⟩

/-- Bi-invariant Borel Haar measure on `SU(1, 1)` with respect to the subtype Borel σ-algebra. -/
def su11HaarSub : Measure SU11 := Measure.haarMeasure su11PosCompactSub

scoped instance instIsHaarMeasureSU11Sub : Measure.IsHaarMeasure su11HaarSub :=
  Measure.isHaarMeasure_haarMeasure su11PosCompactSub

private lemma isHaarMeasure_map_homeo_sub (f : SU11 ≃ₜ SU11)
    (hleft : (Measure.map f su11HaarSub).IsMulLeftInvariant) :
    Measure.IsHaarMeasure (Measure.map f su11HaarSub) := by
  have hlf : IsLocallyFiniteMeasure (Measure.map f su11HaarSub) := ⟨fun x => by
    obtain ⟨K, hK_comp, hK_nhds⟩ := exists_compact_mem_nhds (f.symm x)
    refine ⟨f.symm ⁻¹' K, f.symm.continuous.continuousAt.preimage_mem_nhds hK_nhds, ?_⟩
    have hpre : f ⁻¹' (f.symm ⁻¹' K) = K := by ext y; simp
    rw [Measure.map_apply f.continuous.measurable (hK_comp.isClosed.preimage f.symm.continuous).measurableSet, hpre]
    exact hK_comp.measure_lt_top⟩
  have hop : (Measure.map f su11HaarSub).IsOpenPosMeasure := ⟨fun U hU ⟨y, hy⟩ => by
    rw [Measure.map_apply f.continuous.measurable hU.measurableSet]
    exact ((hU.preimage f.continuous).measure_pos su11HaarSub ⟨f.symm y, by simpa using hy⟩).ne'⟩
  exact ⟨⟩

private lemma su11HaarSub_mul_right_scale (g : SU11) :
    Measure.map (· * g) su11HaarSub = (Measure.map (· * g) su11HaarSub su11PosCompactSub) • su11HaarSub := by
  have hleft : (Measure.map (· * g) su11HaarSub).IsMulLeftInvariant := ⟨fun h => by
    rw [Measure.map_map (continuous_const_mul h).measurable (continuous_mul_const g).measurable,
      show (fun x : SU11 => h * x) ∘ (fun x : SU11 => x * g) = (fun x => x * g) ∘ (fun x => h * x) from
        funext fun x => (mul_assoc h x g).symm,
      ← Measure.map_map (continuous_mul_const g).measurable (continuous_const_mul h).measurable,
      Measure.IsMulLeftInvariant.map_mul_left_eq_self]⟩
  have : Measure.IsHaarMeasure (Measure.map (· * g) su11HaarSub) :=
    isHaarMeasure_map_homeo_sub (Homeomorph.mulRight g) hleft
  exact Measure.haarMeasure_unique (Measure.map (· * g) su11HaarSub) su11PosCompactSub

private lemma su11HaarSub_mul_right_of_conj (φ : SU11 ≃* SU11) (hφ_cont : Continuous φ) (hφ_inv : Continuous φ.symm)
    {g : SU11} (hφg : φ g = g⁻¹) : Measure.map (· * g) su11HaarSub = su11HaarSub := by
  have hφ_haar : Measure.IsHaarMeasure (Measure.map (φ : SU11 → SU11) su11HaarSub) := by
    have hleft : (Measure.map (φ : SU11 → SU11) su11HaarSub).IsMulLeftInvariant := ⟨fun h => by
      rw [Measure.map_map (continuous_const_mul h).measurable hφ_cont.measurable,
        show (fun x : SU11 => h * x) ∘ (φ : SU11 → SU11) =
            (φ : SU11 → SU11) ∘ (fun x => φ.symm h * x) from funext fun x => by simp [map_mul],
        ← Measure.map_map hφ_cont.measurable (continuous_const_mul _).measurable,
        Measure.IsMulLeftInvariant.map_mul_left_eq_self]⟩
    exact isHaarMeasure_map_homeo_sub ⟨φ.toEquiv, hφ_cont, hφ_inv⟩ hleft
  have hφ_scale : Measure.map (φ : SU11 → SU11) su11HaarSub =
      (Measure.map (φ : SU11 → SU11) su11HaarSub su11PosCompactSub) • su11HaarSub :=
    Measure.haarMeasure_unique _ su11PosCompactSub
  set c : ℝ≥0∞ := Measure.map (· * g) su11HaarSub su11PosCompactSub
  set c' : ℝ≥0∞ := Measure.map (· * g⁻¹) su11HaarSub su11PosCompactSub
  set α : ℝ≥0∞ := Measure.map (φ : SU11 → SU11) su11HaarSub su11PosCompactSub
  have hK1 : su11HaarSub su11PosCompactSub = 1 := Measure.haarMeasure_self
  have hprod : c' * c = 1 := by
    have hcomp : Measure.map (· * g⁻¹) (Measure.map (· * g) su11HaarSub) = su11HaarSub := by
      rw [Measure.map_map (continuous_mul_const _).measurable (continuous_mul_const _).measurable]; simp [Function.comp_def]
    rw [su11HaarSub_mul_right_scale g, Measure.map_smul, su11HaarSub_mul_right_scale g⁻¹, smul_smul] at hcomp
    have heval := congr_arg (fun μ : Measure SU11 => μ su11PosCompactSub) hcomp
    simp only [Measure.smul_apply, smul_eq_mul, hK1, mul_one] at heval; rwa [mul_comm] at heval
  have hconj_eq : c' * α = α * c := by
    have h1 : Measure.map (· * g⁻¹) (Measure.map (φ : SU11 → SU11) su11HaarSub) =
        Measure.map (φ : SU11 → SU11) (Measure.map (· * g) su11HaarSub) := by
      rw [Measure.map_map (continuous_mul_const _).measurable hφ_cont.measurable,
        Measure.map_map hφ_cont.measurable (continuous_mul_const _).measurable]
      congr 1; funext x; simp [map_mul, hφg]
    rw [hφ_scale, su11HaarSub_mul_right_scale g, Measure.map_smul, Measure.map_smul,
      su11HaarSub_mul_right_scale g⁻¹, hφ_scale, smul_smul, smul_smul] at h1
    have heval := congr_arg (fun μ : Measure SU11 => μ su11PosCompactSub) h1
    simp only [Measure.smul_apply, smul_eq_mul, hK1, mul_one] at heval
    change α * c' = c * α at heval; rw [mul_comm, heval, mul_comm]
  have hα_ne0 : α ≠ 0 :=
    ((isOpen_interior.measure_pos (Measure.map (φ : SU11 → SU11) su11HaarSub)
      su11PosCompactSub.interior_nonempty).trans_le (measure_mono interior_subset)).ne'
  have hcc' : c' = c := by
    rw [mul_comm c' α] at hconj_eq
    exact (ENNReal.mul_right_inj hα_ne0 su11PosCompactSub.isCompact'.measure_lt_top.ne).mp hconj_eq
  rw [hcc'] at hprod
  have hc1 : c = 1 := by
    have hc_ne0 : c ≠ 0 := fun h0 => by rw [h0, zero_mul] at hprod; exact zero_ne_one hprod
    have hc_top : c ≠ ⊤ := fun ht => by rw [ht, ENNReal.top_mul_top] at hprod; exact ENNReal.top_ne_one hprod
    have hto : c.toReal * c.toReal = 1 := by rw [← ENNReal.toReal_mul, hprod, ENNReal.toReal_one]
    rw [← ENNReal.ofReal_toReal hc_top, show c.toReal = 1 by nlinarith [ENNReal.toReal_nonneg (a := c)], ENNReal.ofReal_one]
  rw [su11HaarSub_mul_right_scale g, show Measure.map (· * g) su11HaarSub su11PosCompactSub = c from rfl, hc1, one_smul]

private lemma su11_rot_pi_conj_boost (t : ℝ) :
    su11Rot Real.pi * su11Boost t * (su11Rot Real.pi)⁻¹ = (su11Boost t)⁻¹ := by
  have hrot_inv : (su11Rot Real.pi)⁻¹ = su11Rot (-Real.pi) :=
    (eq_inv_of_mul_eq_one_right (by rw [← su11Rot_add, add_neg_cancel, su11Rot_zero])).symm
  have hboost_inv : (su11Boost t)⁻¹ = su11Boost (-t) :=
    (eq_inv_of_mul_eq_one_right (by rw [← su11Boost_add, add_neg_cancel, su11Boost_zero])).symm
  rw [hrot_inv, hboost_inv]
  have he1 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * I) = I := by
    simpa [div_eq_mul_inv] using Complex.exp_pi_div_two_mul_I
  have he2 : Complex.exp (((-(Real.pi / 2) : ℝ) : ℂ) * I) = -I := by
    rw [show ((-(Real.pi / 2) : ℝ) : ℂ) * I = -(((Real.pi / 2 : ℝ) : ℂ) * I) by push_cast; ring,
      Complex.exp_neg, he1, inv_I]
  have he3 : Complex.exp (((-Real.pi / 2 : ℝ) : ℂ) * I) = -I := by
    rw [show (-Real.pi / 2 : ℝ) = -(Real.pi / 2) by ring]; exact he2
  have he4 : Complex.exp (((-(-Real.pi / 2) : ℝ) : ℂ) * I) = I := by
    rw [show -(-Real.pi / 2 : ℝ) = Real.pi / 2 by ring]; exact he1
  apply su11_ext_top_row
  · change (((su11Rot Real.pi).1.1 * (su11Boost t).1.1) * (su11Rot (-Real.pi)).1.1) 0 0 = ((Real.cosh (-t) : ℝ) : ℂ)
    simp only [su11Rot, su11Boost, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, he1, he3, Real.cosh_neg]
    linear_combination -((Real.cosh t : ℝ) : ℂ) * Complex.I_sq
  · change (((su11Rot Real.pi).1.1 * (su11Boost t).1.1) * (su11Rot (-Real.pi)).1.1) 0 1 = ((Real.sinh (-t) : ℝ) : ℂ)
    simp only [su11Rot, su11Boost, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, zero_mul, add_zero, zero_add, he1, he4, Real.sinh_neg]
    rw [Complex.ofReal_neg]; linear_combination ((Real.sinh t : ℝ) : ℂ) * Complex.I_sq

/-- **Unimodularity of `SU(1, 1)`:** `su11HaarSub` is right-invariant for every `g : SU11`. -/
scoped instance instIsMulRightInvariantSU11Sub : Measure.IsMulRightInvariant su11HaarSub := by
  refine ⟨fun g => ?_⟩
  obtain ⟨θ₁, t, θ₂, rfl⟩ := su11_exists_KAK g
  have hrot (θ : ℝ) : Measure.map (· * su11Rot θ) su11HaarSub = su11HaarSub :=
    su11HaarSub_mul_right_of_conj su11Conj SU11HaarScope.continuous_su11Conj
      SU11HaarScope.continuous_su11Conj (SU11HaarScope.su11Conj_rot θ)
  have hboost : Measure.map (· * su11Boost t) su11HaarSub = su11HaarSub :=
    su11HaarSub_mul_right_of_conj (MulAut.conj (su11Rot Real.pi))
      ((continuous_const_mul _).mul continuous_const) ((continuous_const_mul _).mul continuous_const)
      (su11_rot_pi_conj_boost t)
  have hcomp : (fun x : SU11 => x * (su11Rot θ₁ * su11Boost t * su11Rot θ₂)) =
      (· * su11Rot θ₂) ∘ (· * su11Boost t) ∘ (· * su11Rot θ₁) :=
    funext fun x => by simp [Function.comp_apply, mul_assoc]
  rw [hcomp, ← Measure.map_map (continuous_mul_const _).measurable ((continuous_mul_const _).comp (continuous_mul_const _)).measurable,
    ← Measure.map_map (continuous_mul_const _).measurable (continuous_mul_const _).measurable, hrot, hboost, hrot]

/-! ### Section 2: Tachyonic Polar Decomposition & Left-Invariant `SL(2, ℂ)` Measure -/

lemma boostTachyon_good_spec {μ : ℝ} {A : SL2C} {x : TachyonChart}
    (hx : x.2 ∈ tachyonExt μ) (h0 : (sl2Act A (tachyonVec μ x)) 0 ≠ 0) :
    (boostTachyon μ A x).2 ∈ tachyonExt μ ∧
    tachyonVec μ (boostTachyon μ A x) = sl2Act A (tachyonVec μ x) ∧
    boostTachyon μ A⁻¹ (boostTachyon μ A x) = x := by
  have hbt : boostTachyon μ A x = (decide (0 < (sl2Act A (tachyonVec μ x)) 0), fun i => (sl2Act A (tachyonVec μ x)) i.succ) := by
    unfold boostTachyon; rw [if_pos hx, if_pos h0]
  have hnorm : minkNormSq (sl2Act A (tachyonVec μ x)) = -(μ ^ 2) := by
    rw [sl2Act_preserves_minkNormSq, minkNormSq_eq]
    simp only [tachyonVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [mul_pow, tachyonSign_sq, one_mul, tachyonEnergy, Real.sq_sqrt (sub_pos.mpr hx).le, Fin.sum_univ_three]; ring
  have hsum : ∑ i : Fin 3, (sl2Act A (tachyonVec μ x)) i.succ ^ 2 = μ ^ 2 + (sl2Act A (tachyonVec μ x) 0) ^ 2 := by
    rw [minkNormSq_eq] at hnorm; rw [Fin.sum_univ_three]
    change (sl2Act A (tachyonVec μ x)) 1 ^ 2 + (sl2Act A (tachyonVec μ x)) 2 ^ 2 +
      (sl2Act A (tachyonVec μ x)) 3 ^ 2 = _; linarith
  have hext' : (boostTachyon μ A x).2 ∈ tachyonExt μ := by
    rw [hbt]; simp only [tachyonExt, Set.mem_ofPred_eq, hsum]; nlinarith [sq_pos_of_ne_zero h0]
  have hvec' : tachyonVec μ (boostTachyon μ A x) = sl2Act A (tachyonVec μ x) := by
    rw [hbt]; ext i; fin_cases i <;> try rfl
    change tachyonSign (decide (0 < sl2Act A (tachyonVec μ x) 0)) *
      Real.sqrt ((∑ j : Fin 3, sl2Act A (tachyonVec μ x) j.succ ^ 2) - μ ^ 2) = _
    rw [hsum, add_sub_cancel_left]
    rcases lt_or_gt_of_ne h0 with hneg | hpos
    · simp [tachyonSign, not_lt.mpr hneg.le, Real.sqrt_sq_eq_abs, abs_of_neg hneg]
    · simp [tachyonSign, hpos, Real.sqrt_sq hpos.le]
  have hinv_vec : sl2Act A⁻¹ (tachyonVec μ (boostTachyon μ A x)) = tachyonVec μ x := by
    rw [hvec', ← sl2Act_mul, inv_mul_cancel, sl2Act_one]
  have hx0 : tachyonVec μ x 0 ≠ 0 := mul_ne_zero (tachyonSign_ne_zero x.1) (tachyonEnergy_pos hx).ne'
  refine ⟨hext', hvec', ?_⟩
  set y := boostTachyon μ A x
  unfold boostTachyon; rw [if_pos hext', if_pos (hinv_vec.symm ▸ hx0), hinv_vec]
  refine Prod.ext ?_ (funext fun i => by fin_cases i <;> rfl)
  cases hb : x.1 <;> simp [tachyonVec, tachyonSign, hb, tachyonEnergy_pos hx, not_lt.mpr (tachyonEnergy_pos hx).le]

/-- Tachyonic polar map `(x, h) ↦ tachyonSection μ hμ x * h.1` from `TachyonChart × SU11` to `SL2C`. -/
def tachyonPolar (μ : ℝ) (hμ : 0 < μ) (p : TachyonChart × SU11) : SL2C :=
  tachyonSection μ hμ p.1 * p.2.1

/-- Chart coordinate of `sl2Act A (tachyonicRep μ)` (set to `(true, 0)` on the measure-zero equator). -/
def tachyonChartOfSL2C (μ : ℝ) (A : SL2C) : TachyonChart :=
  let p := sl2Act A (tachyonicRep μ)
  if p 0 ≠ 0 then (decide (0 < p 0), fun i => p i.succ) else (true, 0)

/-- Inverse tachyonic polar map `SL2C → TachyonChart × SU11` (valid on the conull set `p₀ ≠ 0`). -/
def tachyonPolarInv (μ : ℝ) (hμ : 0 < μ) (A : SL2C) : TachyonChart × SU11 :=
  if h : (sl2Act A (tachyonicRep μ)) 0 ≠ 0 then
    let x := tachyonChartOfSL2C μ A
    ⟨x, ⟨(tachyonSection μ hμ x)⁻¹ * A, by
      rw [← stabilizer_tachyonic_eq_SU11 hμ.ne']
      have hnorm : minkNormSq (sl2Act A (tachyonicRep μ)) = -(μ ^ 2) := by
        rw [sl2Act_preserves_minkNormSq, minkNormSq_eq]; simp [tachyonicRep]
      have hsum : ∑ i : Fin 3, (sl2Act A (tachyonicRep μ)) i.succ ^ 2 = μ ^ 2 + (sl2Act A (tachyonicRep μ) 0) ^ 2 := by
        rw [minkNormSq_eq] at hnorm; rw [Fin.sum_univ_three]
        change (sl2Act A (tachyonicRep μ)) 1 ^ 2 + (sl2Act A (tachyonicRep μ)) 2 ^ 2 +
          (sl2Act A (tachyonicRep μ)) 3 ^ 2 = _; linarith
      have hx_ext : x.2 ∈ tachyonExt μ := by
        simp only [x, tachyonChartOfSL2C, if_pos h, tachyonExt, Set.mem_ofPred_eq, hsum]
        nlinarith [sq_pos_of_ne_zero h]
      have hx_vec : tachyonVec μ x = sl2Act A (tachyonicRep μ) := by
        simp only [x, tachyonChartOfSL2C, if_pos h]; ext i; fin_cases i <;> try rfl
        change tachyonSign (decide (0 < sl2Act A (tachyonicRep μ) 0)) *
          Real.sqrt ((∑ j : Fin 3, sl2Act A (tachyonicRep μ) j.succ ^ 2) - μ ^ 2) = _
        rw [hsum, add_sub_cancel_left]
        rcases lt_or_gt_of_ne h with hneg | hpos
        · simp [tachyonSign, not_lt.mpr hneg.le, Real.sqrt_sq_eq_abs, abs_of_neg hneg]
        · simp [tachyonSign, hpos, Real.sqrt_sq hpos.le]
      rw [sl2Act_mul, ← hx_vec, ← tachyonSection_spec hμ hx_ext, ← sl2Act_mul, inv_mul_cancel, sl2Act_one]⟩⟩
  else ((true, 0), 1)

lemma tachyonPolar_tachyonPolarInv {μ : ℝ} (hμ : 0 < μ) {A : SL2C}
    (h0 : (sl2Act A (tachyonicRep μ)) 0 ≠ 0) :
    tachyonPolar μ hμ (tachyonPolarInv μ hμ A) = A := by
  simp only [tachyonPolar, tachyonPolarInv, dif_pos h0]; group

lemma tachyonPolarInv_tachyonPolar {μ : ℝ} (hμ : 0 < μ) {x : TachyonChart} (hx : x.2 ∈ tachyonExt μ) (h : SU11) :
    tachyonPolarInv μ hμ (tachyonPolar μ hμ (x, h)) = (x, h) := by
  have hact : sl2Act (tachyonPolar μ hμ (x, h)) (tachyonicRep μ) = tachyonVec μ x := by
    rw [tachyonPolar, sl2Act_mul, (stabilizer_tachyonic_eq_SU11 hμ.ne' h.1).mpr h.2, tachyonSection_spec hμ hx]
  have h0x : tachyonVec μ x 0 ≠ 0 := mul_ne_zero (tachyonSign_ne_zero x.1) (tachyonEnergy_pos hx).ne'
  have h0 : (sl2Act (tachyonPolar μ hμ (x, h)) (tachyonicRep μ)) 0 ≠ 0 := hact.symm ▸ h0x
  have hx_eq : tachyonChartOfSL2C μ (tachyonPolar μ hμ (x, h)) = x := by
    unfold tachyonChartOfSL2C; rw [hact, if_pos h0x]
    refine Prod.ext ?_ (funext fun i => by fin_cases i <;> rfl)
    cases hb : x.1 <;> simp [tachyonVec, tachyonSign, hb, tachyonEnergy_pos hx, not_lt.mpr (tachyonEnergy_pos hx).le]
  simp only [tachyonPolarInv, dif_pos h0, hx_eq]
  refine Prod.ext rfl (Subtype.ext ?_)
  change (tachyonSection μ hμ x)⁻¹ * (tachyonSection μ hμ x * h.1) = h.1; group

lemma tachyonPolar_mul_right (μ : ℝ) (hμ : 0 < μ) (x : TachyonChart) (h₁ h₂ : SU11) :
    tachyonPolar μ hμ (x, h₁) * h₂.1 = tachyonPolar μ hμ (x, h₁ * h₂) := by
  simp only [tachyonPolar, Subgroup.coe_mul, mul_assoc]

lemma tachyonPolar_mul_left {μ : ℝ} (hμ : 0 < μ) (A : SL2C) {x : TachyonChart}
    (hx : x.2 ∈ tachyonExt μ) (h0 : (sl2Act A (tachyonVec μ x)) 0 ≠ 0) (h : SU11) :
    A * tachyonPolar μ hμ (x, h) =
      tachyonPolar μ hμ (boostTachyon μ A x, tachyonCocycle μ hμ A (boostTachyon μ A x) * h) := by
  obtain ⟨hext', hvec', hinv⟩ := boostTachyon_good_spec hx h0
  have h0' : (sl2Act A⁻¹ (tachyonVec μ (boostTachyon μ A x))) 0 ≠ 0 := by
    rw [hvec', ← sl2Act_mul, inv_mul_cancel, sl2Act_one]
    exact mul_ne_zero (tachyonSign_ne_zero x.1) (tachyonEnergy_pos hx).ne'
  have hcoc : ((tachyonCocycle μ hμ A (boostTachyon μ A x) : SU11) : SL2C) =
      (tachyonSection μ hμ (boostTachyon μ A x))⁻¹ * A * tachyonSection μ hμ x := by
    unfold tachyonCocycle; rw [dif_pos ⟨hext', h0'⟩]; dsimp only; rw [hinv]
  simp only [tachyonPolar, Subgroup.coe_mul, hcoc]; group

lemma tachyonCocycle_inv_eq {μ : ℝ} (hμ : 0 < μ) (A : SL2C) {x : TachyonChart}
    (hx : x.2 ∈ tachyonExt μ) (h0 : (sl2Act A⁻¹ (tachyonVec μ x)) 0 ≠ 0) :
    (tachyonCocycle μ hμ A⁻¹ (boostTachyon μ A⁻¹ x))⁻¹ = tachyonCocycle μ hμ A x := by
  obtain ⟨hext', hvec', hinv⟩ := boostTachyon_good_spec hx h0
  have h0' : (sl2Act (A⁻¹)⁻¹ (tachyonVec μ (boostTachyon μ A⁻¹ x))) 0 ≠ 0 := by
    rw [inv_inv, hvec', ← sl2Act_mul, mul_inv_cancel, sl2Act_one]
    exact mul_ne_zero (tachyonSign_ne_zero x.1) (tachyonEnergy_pos hx).ne'
  apply Subtype.ext; rw [Subgroup.coe_inv]
  have h1 : ((tachyonCocycle μ hμ A⁻¹ (boostTachyon μ A⁻¹ x) : SU11) : SL2C) =
      (tachyonSection μ hμ (boostTachyon μ A⁻¹ x))⁻¹ * A⁻¹ * tachyonSection μ hμ x := by
    unfold tachyonCocycle; rw [dif_pos ⟨hext', h0'⟩]; dsimp only; rw [hinv]
  have h2 : ((tachyonCocycle μ hμ A x : SU11) : SL2C) =
      (tachyonSection μ hμ x)⁻¹ * A * tachyonSection μ hμ (boostTachyon μ A⁻¹ x) := by
    unfold tachyonCocycle; rw [dif_pos ⟨hx, h0⟩]
  rw [h1, h2]; group

lemma continuous_sl2Act_const_tm (p : Momentum) : Continuous fun A : SL2C => sl2Act A p :=
  continuous_pi fun i => by
    have heq : (fun A : SL2C => sl2Act A p i) = fun A => ∑ j : Fin 4, lorentzMat A i j * p j :=
      funext fun A => by rw [← lorentzMat_mulVec_eq_sl2Act]; rfl
    rw [heq]; exact continuous_finsetSum _ fun j _ =>
      (((continuous_apply j).comp ((continuous_apply i).comp continuous_lorentzMat)).mul continuous_const)

lemma measurable_tachyonPolar (μ : ℝ) (hμ : 0 < μ) : Measurable (tachyonPolar μ hμ) :=
  ((measurable_tachyonSection μ hμ).comp measurable_fst).mul (measurable_subtype_coe.comp measurable_snd)

lemma measurable_tachyonChartOfSL2C (μ : ℝ) : Measurable (tachyonChartOfSL2C μ) := by
  have hact := (continuous_sl2Act_const_tm (tachyonicRep μ)).measurable
  have h0 : Measurable fun A : SL2C => (sl2Act A (tachyonicRep μ)) 0 := (measurable_pi_apply 0).comp hact
  exact Measurable.ite (isOpen_ne.measurableSet.preimage h0)
    ((measurable_decide_pos h0).prodMk (measurable_pi_lambda _ fun i : Fin 3 => (measurable_pi_apply i.succ).comp hact))
    measurable_const

lemma measurable_tachyonPolarInv (μ : ℝ) (hμ : 0 < μ) : Measurable (tachyonPolarInv μ hμ) := by
  have hact := (continuous_sl2Act_const_tm (tachyonicRep μ)).measurable
  have h0 : Measurable fun A : SL2C => (sl2Act A (tachyonicRep μ)) 0 := (measurable_pi_apply 0).comp hact
  have hset : MeasurableSet {A : SL2C | (sl2Act A (tachyonicRep μ)) 0 ≠ 0} := isOpen_ne.measurableSet.preimage h0
  have h1 : Measurable fun A : SL2C => (tachyonPolarInv μ hμ A).1 := by
    have heq : (fun A => (tachyonPolarInv μ hμ A).1) = tachyonChartOfSL2C μ := funext fun A => by
      by_cases h : (sl2Act A (tachyonicRep μ)) 0 ≠ 0 <;> simp [tachyonPolarInv, tachyonChartOfSL2C, h]
    rw [heq]; exact measurable_tachyonChartOfSL2C μ
  have h2_val : Measurable fun A : SL2C => ((tachyonPolarInv μ hμ A).2 : SL2C) := by
    have heq : (fun A => ((tachyonPolarInv μ hμ A).2 : SL2C)) =
        Set.piecewise {A : SL2C | (sl2Act A (tachyonicRep μ)) 0 ≠ 0}
          (fun A => (tachyonSection μ hμ (tachyonChartOfSL2C μ A))⁻¹ * A) (fun _ => 1) := funext fun A => by
      by_cases h : (sl2Act A (tachyonicRep μ)) 0 ≠ 0 <;> simp [tachyonPolarInv, Set.piecewise, h]
    rw [heq]
    exact Measurable.piecewise hset
      (((measurable_tachyonSection μ hμ).comp (measurable_tachyonChartOfSL2C μ)).inv.mul measurable_id) measurable_const
  exact h1.prodMk h2_val.subtype_mk

/-- Left-`SL(2, ℂ)`-invariant and right-`SU(1, 1)`-invariant σ-finite Borel measure on `SL(2, ℂ)`
built from `(lorentzTachyonicMeasure μ) × su11HaarSub` via `tachyonPolar μ hμ`. -/
def sl2TachyonMeasure (μ : ℝ) (hμ : 0 < μ) : Measure SL2C :=
  Measure.map (tachyonPolar μ hμ) ((lorentzTachyonicMeasure μ).prod su11HaarSub)

lemma measurePreserving_tachyonPolar (μ : ℝ) (hμ : 0 < μ) :
    MeasurePreserving (tachyonPolar μ hμ) ((lorentzTachyonicMeasure μ).prod su11HaarSub) (sl2TachyonMeasure μ hμ) :=
  ⟨measurable_tachyonPolar μ hμ, rfl⟩

lemma measurePreserving_tachyonPolarInv (μ : ℝ) (hμ : 0 < μ) :
    MeasurePreserving (tachyonPolarInv μ hμ) (sl2TachyonMeasure μ hμ) ((lorentzTachyonicMeasure μ).prod su11HaarSub) := by
  refine ⟨measurable_tachyonPolarInv μ hμ, ?_⟩
  rw [sl2TachyonMeasure, Measure.map_map (measurable_tachyonPolarInv μ hμ) (measurable_tachyonPolar μ hμ)]
  have hae : tachyonPolarInv μ hμ ∘ tachyonPolar μ hμ =ᵐ[(lorentzTachyonicMeasure μ).prod su11HaarSub] id :=
    ((Measure.quasiMeasurePreserving_fst (μ := lorentzTachyonicMeasure μ) (ν := su11HaarSub)).ae (ae_mem_tachyonExt μ)).mono
      fun p hp => tachyonPolarInv_tachyonPolar hμ hp p.2
  rw [Measure.map_congr hae, Measure.map_id]

lemma ae_sl2TachyonMeasure_good (μ : ℝ) (hμ : 0 < μ) :
    ∀ᵐ A : SL2C ∂(sl2TachyonMeasure μ hμ),
      (sl2Act A (tachyonicRep μ)) 0 ≠ 0 ∧ (tachyonChartOfSL2C μ A).2 ∈ tachyonExt μ := by
  let S : Set SL2C := {A | (sl2Act A (tachyonicRep μ)) 0 ≠ 0 ∧ (tachyonChartOfSL2C μ A).2 ∈ tachyonExt μ}
  have hm : MeasurableSet S :=
    (isOpen_ne.measurableSet.preimage ((measurable_pi_apply 0).comp (continuous_sl2Act_const_tm (tachyonicRep μ)).measurable)).inter
      (((isOpen_tachyonExt μ).preimage continuous_snd).measurableSet.preimage (measurable_tachyonChartOfSL2C μ))
  rw [ae_iff]; change sl2TachyonMeasure μ hμ Sᶜ = 0
  rw [sl2TachyonMeasure, Measure.map_apply (measurable_tachyonPolar μ hμ) hm.compl]
  refine measure_mono_null (fun p hp => ?_) (ae_iff.mp ((Measure.quasiMeasurePreserving_fst (μ := lorentzTachyonicMeasure μ)
    (ν := su11HaarSub)).ae (ae_mem_tachyonExt μ)))
  intro hx; apply hp
  have hact : sl2Act (tachyonPolar μ hμ p) (tachyonicRep μ) = tachyonVec μ p.1 := by
    rw [tachyonPolar, sl2Act_mul, (stabilizer_tachyonic_eq_SU11 hμ.ne' p.2.1).mpr p.2.2, tachyonSection_spec hμ hx]
  have h0 : (sl2Act (tachyonPolar μ hμ p) (tachyonicRep μ)) 0 ≠ 0 := by
    rw [hact]; exact mul_ne_zero (tachyonSign_ne_zero p.1.1) (tachyonEnergy_pos hx).ne'
  have hch : tachyonChartOfSL2C μ (tachyonPolar μ hμ p) = p.1 := by
    have := congr_arg Prod.fst (tachyonPolarInv_tachyonPolar hμ hx p.2)
    simpa [tachyonPolarInv, dif_pos h0] using this
  exact ⟨h0, hch ▸ hx⟩

/-- Countable finite-measure covering shells of `TachyonChart`. -/
def tachyonShell (μ : ℝ) (n : ℕ) : Set TachyonChart :=
  Set.univ ×ˢ ({q : Fin 3 → ℝ | μ ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2 ≤ ∑ i : Fin 3, q i ^ 2} ∩ Metric.closedBall 0 ((n : ℝ) + 1))

lemma measurableSet_tachyonShell (μ : ℝ) (n : ℕ) : MeasurableSet (tachyonShell μ n) :=
  MeasurableSet.univ.prod
    ((isClosed_le continuous_const (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)).measurableSet.inter
      measurableSet_closedBall)

lemma lorentzTachyonicMeasure_tachyonShell_lt_top (μ : ℝ) (n : ℕ) :
    lorentzTachyonicMeasure μ (tachyonShell μ n) < ∞ := by
  let δ : ℝ := 1 / ((n : ℝ) + 1); have hδ : 0 < δ := by positivity
  let Q : Set (Fin 3 → ℝ) := {q | μ ^ 2 + δ ^ 2 ≤ ∑ i : Fin 3, q i ^ 2} ∩ Metric.closedBall 0 ((n : ℝ) + 1)
  have hQ_meas : MeasurableSet Q :=
    (isClosed_le continuous_const (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)).measurableSet.inter measurableSet_closedBall
  rw [tachyonShell, lorentzTachyonicMeasure, Measure.prod_prod]
  have hcount : (Measure.count : Measure Bool) Set.univ = 2 := by rw [Measure.count_apply_finite Set.univ Set.finite_univ]; simp
  rw [hcount]; refine ENNReal.mul_lt_top (by norm_num) ?_; rw [tachyonSpatialMeasure, withDensity_apply _ hQ_meas]
  calc ∫⁻ q in Q, ENNReal.ofReal (invTachyonDensity μ q) ∂volume
      ≤ ∫⁻ _ in Q, ENNReal.ofReal (1 / (2 * δ)) ∂volume := setLIntegral_mono' hQ_meas fun q hq => by
        refine ENNReal.ofReal_le_ofReal ?_
        have hq1 : μ ^ 2 + δ ^ 2 ≤ ∑ i : Fin 3, q i ^ 2 := hq.1
        have hext : μ ^ 2 < ∑ i : Fin 3, q i ^ 2 := by linarith [sq_pos_of_pos hδ]
        have hE : δ ≤ tachyonEnergy μ q := (Real.sqrt_sq hδ.le).symm.le.trans (Real.sqrt_le_sqrt (by linarith))
        simp only [invTachyonDensity, hext, ↓reduceIte]
        exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hE (by norm_num))
    _ = ENNReal.ofReal (1 / (2 * δ)) * volume Q := by simp
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        ((measure_mono Set.inter_subset_right).trans_lt (isCompact_closedBall (0 : Fin 3 → ℝ) _).measure_lt_top)

lemma ae_exists_mem_tachyonShell (μ : ℝ) :
    ∀ᵐ x : TachyonChart ∂(lorentzTachyonicMeasure μ), ∃ n : ℕ, x ∈ tachyonShell μ n :=
  (ae_mem_tachyonExt μ).mono fun x hx => by
    have hd : 0 < (∑ i : Fin 3, x.2 i ^ 2) - μ ^ 2 := sub_pos.mpr hx
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / Real.sqrt ((∑ i : Fin 3, x.2 i ^ 2) - μ ^ 2))
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (dist x.2 (0 : Fin 3 → ℝ))
    let n := max N₁ N₂
    refine ⟨n, trivial, ?_, Metric.mem_closedBall.mpr (hN₂.le.trans (by exact_mod_cast (le_max_right N₁ N₂).trans (Nat.le_succ _)))⟩
    have hlt : 1 / ((n : ℝ) + 1) ≤ Real.sqrt ((∑ i : Fin 3, x.2 i ^ 2) - μ ^ 2) := by
      have hpos := Real.sqrt_pos.mpr hd
      have h1 : 1 / Real.sqrt ((∑ i : Fin 3, x.2 i ^ 2) - μ ^ 2) < (n : ℝ) + 1 :=
        hN₁.trans_le (by exact_mod_cast (le_max_left N₁ N₂).trans (Nat.le_succ _))
      rw [div_lt_iff₀ hpos] at h1; rw [div_le_iff₀ (by positivity)]; linarith
    have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1)) hlt 2
    rw [Real.sq_sqrt hd.le] at hsq; change μ ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2 ≤ ∑ i : Fin 3, x.2 i ^ 2; linarith

lemma sigmaFinite_sl2TachyonMeasure (μ : ℝ) (hμ : 0 < μ) : SigmaFinite (sl2TachyonMeasure μ hμ) := by
  let K : ℕ → Set SU11 := compactCovering SU11
  let eqSet : Set SL2C := {A : SL2C | (sl2Act A (tachyonicRep μ)) 0 = 0}
  have heq_zero : sl2TachyonMeasure μ hμ eqSet = 0 :=
    measure_mono_null (fun A hA => fun h => h.1 hA) (ae_iff.mp (ae_sl2TachyonMeasure_good μ hμ))
  refine ⟨⟨{
    set := fun n => if n = 0 then eqSet else tachyonPolarInv μ hμ ⁻¹' (tachyonShell μ n ×ˢ K n)
    set_mem := fun _ => trivial
    finite := fun n => by
      split_ifs with h0
      · rw [heq_zero]; simp
      · have hm : MeasurableSet (tachyonShell μ n ×ˢ K n) :=
          (measurableSet_tachyonShell μ n).prod (isCompact_compactCovering SU11 n).isClosed.measurableSet
        rw [(measurePreserving_tachyonPolarInv μ hμ).measure_preimage hm.nullMeasurableSet, Measure.prod_prod]
        exact ENNReal.mul_lt_top (lorentzTachyonicMeasure_tachyonShell_lt_top μ n)
          (isCompact_compactCovering SU11 n).measure_lt_top
    spanning := Set.eq_univ_of_forall fun A => Set.mem_iUnion.mpr (by
      by_cases h0 : (sl2Act A (tachyonicRep μ)) 0 = 0
      · exact ⟨0, by simp [h0, eqSet]⟩
      · have hnorm : minkNormSq (sl2Act A (tachyonicRep μ)) = -(μ ^ 2) := by
          rw [sl2Act_preserves_minkNormSq, minkNormSq_eq]; simp [tachyonicRep]
        have hsum : ∑ i : Fin 3, (sl2Act A (tachyonicRep μ)) i.succ ^ 2 = μ ^ 2 + (sl2Act A (tachyonicRep μ) 0) ^ 2 := by
          rw [minkNormSq_eq] at hnorm; rw [Fin.sum_univ_three]
          change (sl2Act A (tachyonicRep μ)) 1 ^ 2 + (sl2Act A (tachyonicRep μ)) 2 ^ 2 +
            (sl2Act A (tachyonicRep μ)) 3 ^ 2 = _; linarith
        have hx_ext : (tachyonPolarInv μ hμ A).1.2 ∈ tachyonExt μ := by
          simp only [tachyonPolarInv, dif_pos h0, tachyonChartOfSL2C, if_pos h0, tachyonExt, Set.mem_ofPred_eq, hsum]
          nlinarith [sq_pos_of_ne_zero h0]
        have hd : 0 < (∑ i : Fin 3, (tachyonPolarInv μ hμ A).1.2 i ^ 2) - μ ^ 2 := sub_pos.mpr hx_ext
        obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / Real.sqrt ((∑ i : Fin 3, (tachyonPolarInv μ hμ A).1.2 i ^ 2) - μ ^ 2))
        obtain ⟨N₂, hN₂⟩ := exists_nat_gt (dist (tachyonPolarInv μ hμ A).1.2 (0 : Fin 3 → ℝ))
        obtain ⟨N₃, hN₃⟩ := Set.mem_iUnion.mp (iUnion_compactCovering SU11 ▸ Set.mem_univ (tachyonPolarInv μ hμ A).2)
        let n := max (max N₁ N₂) N₃ + 1
        refine ⟨n, ?_⟩; rw [if_neg (Nat.succ_ne_zero _)]
        refine ⟨⟨trivial, ?_, Metric.mem_closedBall.mpr (hN₂.le.trans (by exact_mod_cast (le_max_right N₁ N₂).trans ((le_max_left _ N₃).trans (Nat.le_succ _ |>.trans (Nat.le_succ _)))))⟩,
          compactCovering_subset SU11 ((le_max_right (max N₁ N₂) N₃).trans (Nat.le_succ _)) hN₃⟩
        have hpos := Real.sqrt_pos.mpr hd
        have h1 : 1 / Real.sqrt ((∑ i : Fin 3, (tachyonPolarInv μ hμ A).1.2 i ^ 2) - μ ^ 2) < (n : ℝ) + 1 :=
          hN₁.trans_le (by exact_mod_cast (le_max_left N₁ N₂).trans ((le_max_left _ N₃).trans (Nat.le_succ _ |>.trans (Nat.le_succ _))))
        rw [div_lt_iff₀ hpos] at h1
        have hlt : 1 / ((n : ℝ) + 1) ≤ Real.sqrt ((∑ i : Fin 3, (tachyonPolarInv μ hμ A).1.2 i ^ 2) - μ ^ 2) := by
          rw [div_le_iff₀ (by positivity)]; linarith
        have hsq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1)) hlt 2
        rw [Real.sq_sqrt hd.le] at hsq
        change μ ^ 2 + (1 / ((n : ℝ) + 1)) ^ 2 ≤ ∑ i : Fin 3, (tachyonPolarInv μ hμ A).1.2 i ^ 2; linarith) }⟩⟩

lemma neZero_sl2TachyonMeasure (μ : ℝ) (hμ : 0 < μ) : NeZero (sl2TachyonMeasure μ hμ) := ⟨by
  intro h0; have huniv : sl2TachyonMeasure μ hμ Set.univ = 0 := by rw [h0]; rfl
  rw [sl2TachyonMeasure, Measure.map_apply (measurable_tachyonPolar μ hμ) MeasurableSet.univ, Set.preimage_univ,
    show (Set.univ : Set (TachyonChart × SU11)) = Set.univ ×ˢ Set.univ from Set.univ_prod_univ.symm, Measure.prod_prod] at huniv
  exact (mul_ne_zero ((tachyonSheetBall_measure hμ true).1.trans_le (measure_mono (Set.subset_univ _))).ne'
    (Measure.measure_univ_ne_zero.mpr (NeZero.ne su11HaarSub))) huniv⟩

lemma isMulLeftInvariant_sl2TachyonMeasure (μ : ℝ) (hμ : 0 < μ) :
    Measure.IsMulLeftInvariant (sl2TachyonMeasure μ hμ) := by
  refine ⟨fun A => ?_⟩
  let T : TachyonChart × SU11 → TachyonChart × SU11 :=
    fun p => (boostTachyon μ A p.1, tachyonCocycle μ hμ A (boostTachyon μ A p.1) * p.2)
  have hT_m : Measurable T :=
    ((measurePreserving_boostTachyon μ A).measurable.comp measurable_fst).prodMk
      (((measurable_tachyonCocycle μ hμ A).comp ((measurePreserving_boostTachyon μ A).measurable.comp measurable_fst)).mul measurable_snd)
  have hT_mp : Measure.map T ((lorentzTachyonicMeasure μ).prod su11HaarSub) = (lorentzTachyonicMeasure μ).prod su11HaarSub := by
    refine Measure.ext fun S hS => ?_
    rw [Measure.map_apply hT_m hS, Measure.prod_apply (hT_m hS), Measure.prod_apply hS]
    have hinner (x : TachyonChart) : su11HaarSub (Prod.mk x ⁻¹' (T ⁻¹' S)) = su11HaarSub (Prod.mk (boostTachyon μ A x) ⁻¹' S) := by
      have hset : Prod.mk x ⁻¹' (T ⁻¹' S) =
          (fun h : SU11 => tachyonCocycle μ hμ A (boostTachyon μ A x) * h) ⁻¹' (Prod.mk (boostTachyon μ A x) ⁻¹' S) := rfl
      rw [hset, measure_preimage_mul]
    simp_rw [hinner]
    exact (measurePreserving_boostTachyon μ A).lintegral_comp (measurable_measure_prodMk_left hS)
  have hcomp_ae : (fun B : SL2C => A * B) ∘ tachyonPolar μ hμ =ᵐ[(lorentzTachyonicMeasure μ).prod su11HaarSub]
      tachyonPolar μ hμ ∘ T :=
    ((Measure.quasiMeasurePreserving_fst (μ := lorentzTachyonicMeasure μ) (ν := su11HaarSub)).ae
      (ae_boostTachyon_good μ A)).mono fun p ⟨hx, h0⟩ => tachyonPolar_mul_left hμ A hx h0 p.2
  rw [sl2TachyonMeasure, Measure.map_map (continuous_const_mul A).measurable (measurable_tachyonPolar μ hμ),
    Measure.map_congr hcomp_ae, ← Measure.map_map (measurable_tachyonPolar μ hμ) hT_m, hT_mp]

lemma measurePreserving_mul_right_su11 (μ : ℝ) (hμ : 0 < μ) (h : SU11) :
    MeasurePreserving (fun C : SL2C => C * h.1) (sl2TachyonMeasure μ hμ) (sl2TachyonMeasure μ hμ) := by
  refine ⟨(continuous_mul_const h.1).measurable, ?_⟩
  have hmp := (MeasurePreserving.id (lorentzTachyonicMeasure μ)).prod (measurePreserving_mul_right su11HaarSub h)
  have hcomp : (fun C : SL2C => C * h.1) ∘ tachyonPolar μ hμ = tachyonPolar μ hμ ∘ Prod.map id (fun g : SU11 => g * h) :=
    funext fun ⟨x, g⟩ => tachyonPolar_mul_right μ hμ x g h
  rw [sl2TachyonMeasure, Measure.map_map (continuous_mul_const h.1).measurable (measurable_tachyonPolar μ hμ),
    hcomp, ← Measure.map_map (measurable_tachyonPolar μ hμ) hmp.measurable, hmp.map_eq]

end TachyonicMackey

end
end SymmetryPhysics.Spacetime.Wigner
