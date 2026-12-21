/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.SNAGPolarization
import EverythingIsALie.Spacetime.Wigner.MackeyCore
import EverythingIsALie.Spacetime.Wigner.MackeyMasslessMeasure

/-!
# 2D Bochner Theorem, Complex PVMs, and Polarized Spectral Operators for `ISO(2)`

1. **2D Bochner Theorem & Fourier Uniqueness on `ℂ` (`bochner_complex`,
   `measure_eq_of_complexFourier_eq`):** Pulls back `bochner_momentum` and
   `measure_eq_of_minkFourier_eq` along the real-inner-product embedding into `Momentum` to establish
   existence and uniqueness of representing finite Borel measures on `ℂ` for continuous
   positive-definite functions with respect to the pairing `(w, z) ↦ Re(conj w · z)`.
2. **Complex PVMs (`ComplexPVM`, `CovariantISO2PVM`):** Defines Borel projection-valued measures
   on `ℂ`, spectral measures `μ_ψ(s) = ‖Q.E s ψ‖²`, basic Boolean/monotone properties, and
   triviality of translations when concentrated at `{0}`.
3. **Diagonal Bochner Measures & Polarized Operators (`iso2DiagMeasure`, `iso2PolarForm`,
   `iso2SnagProj`):** Constructs the self-adjoint contractions `iso2SnagProj σ₀ hcont s` via Riesz
   representation and proves translation commutation and `Circle` rotation covariance.
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex MeasureTheory Filter Topology Function MackeyMassless
open scoped InnerProductSpace ENNReal MackeyMassless

noncomputable section

/-! ### Section 1: 2D Bochner Theorem and Fourier Uniqueness on `ℂ` -/

/-- Positive-definiteness of a complex-valued function on `ℂ`. -/
def IsPosDefComplex (φ : ℂ → ℂ) : Prop :=
  ∀ (n : ℕ) (w : Fin n → ℂ) (c : Fin n → ℂ),
    (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * φ (w j - w i)).im = 0 ∧
    0 ≤ (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * φ (w j - w i)).re

private def cEmbedW (w : ℂ) : Momentum := ![w.re, w.im, 0, 0]
private def cProjW (a : Momentum) : ℂ := ⟨a 0, a 1⟩
private def cEmbedZ (z : ℂ) : Momentum := ![z.re, -z.im, 0, 0]
private def cProjZ (p : Momentum) : ℂ := ⟨p 0, -p 1⟩

private lemma cProjW_cEmbedW (w : ℂ) : cProjW (cEmbedW w) = w := Complex.ext rfl rfl
private lemma cProjZ_cEmbedZ (z : ℂ) : cProjZ (cEmbedZ z) = z := Complex.ext rfl (neg_neg z.im)

private lemma continuous_cEmbedZ : Continuous cEmbedZ :=
  continuous_pi fun μ => by fin_cases μ <;> simp [cEmbedZ] <;> fun_prop
private lemma continuous_cProjW : Continuous cProjW := by
  have heq : cProjW = fun a : Momentum => (a 0 : ℂ) + (a 1 : ℂ) * I :=
    funext fun a => Complex.ext (by simp [cProjW]) (by simp [cProjW])
  rw [heq]; fun_prop
private lemma continuous_cProjZ : Continuous cProjZ := by
  have heq : cProjZ = fun p : Momentum => (p 0 : ℂ) - (p 1 : ℂ) * I :=
    funext fun p => Complex.ext (by simp [cProjZ]) (by simp [cProjZ])
  rw [heq]; fun_prop

private lemma minkDot_cEmbedZ (a : Momentum) (z : ℂ) :
    minkDot a (cEmbedZ z) = (starRingEnd ℂ (cProjW a) * z).re := by
  simp [minkDot, cEmbedZ, cProjW]

private lemma minkDot_cEmbedW (w : ℂ) (p : Momentum) :
    minkDot (cEmbedW w) p = (starRingEnd ℂ w * cProjZ p).re := by
  simp [minkDot, cEmbedW, cProjZ]

lemma continuous_cexp_complex (w : ℂ) :
    Continuous fun z : ℂ => Complex.exp (I * (((starRingEnd ℂ w * z).re : ℝ) : ℂ)) := by
  fun_prop

lemma integrable_cexp_complex (w : ℂ) (μ : Measure ℂ) [IsFiniteMeasure μ] :
    Integrable (fun z : ℂ => Complex.exp (I * (((starRingEnd ℂ w * z).re : ℝ) : ℂ))) μ := by
  refine (integrable_const (1 : ℝ)).mono' (continuous_cexp_complex w).aestronglyMeasurable
    (ae_of_all _ fun z => ?_)
  rw [mul_comm I, Complex.norm_exp_ofReal_mul_I]

/-- **2D Fourier Uniqueness on `ℂ`:** Two finite Borel measures on `ℂ` with identical characteristic
transforms `w ↦ ∫ exp(i Re(conj w · z)) ∂μ` are equal. -/
theorem measure_eq_of_complexFourier_eq {μ ν : Measure ℂ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ w : ℂ,
      ∫ z : ℂ, Complex.exp (I * (((starRingEnd ℂ w * z).re : ℝ) : ℂ)) ∂μ =
      ∫ z : ℂ, Complex.exp (I * (((starRingEnd ℂ w * z).re : ℝ) : ℂ)) ∂ν) :
    μ = ν := by
  have hmap : μ.map cEmbedZ = ν.map cEmbedZ := by
    refine measure_eq_of_minkFourier_eq fun a => ?_
    rw [integral_map continuous_cEmbedZ.measurable.aemeasurable
        (continuous_cexp_minkDot a).aestronglyMeasurable,
      integral_map continuous_cEmbedZ.measurable.aemeasurable
        (continuous_cexp_minkDot a).aestronglyMeasurable]
    simp_rw [minkDot_cEmbedZ]
    exact h (cProjW a)
  have hback := congr_arg (Measure.map cProjZ) hmap
  rw [Measure.map_map continuous_cProjZ.measurable continuous_cEmbedZ.measurable,
      Measure.map_map continuous_cProjZ.measurable continuous_cEmbedZ.measurable] at hback
  have hid : cProjZ ∘ cEmbedZ = id := funext cProjZ_cEmbedZ
  simpa [hid] using hback

/-- **2D Bochner's Theorem on `ℂ`:** Every continuous positive-definite function on `ℂ` is the
Fourier transform `w ↦ ∫ exp(i Re(conj w · z)) ∂μ` of a unique finite Borel measure `μ` on `ℂ`. -/
theorem bochner_complex {φ : ℂ → ℂ} (hcont : Continuous φ) (hpd : IsPosDefComplex φ) :
    ∃! μ : Measure ℂ, IsFiniteMeasure μ ∧
      ∀ w : ℂ, φ w = ∫ z : ℂ, Complex.exp (I * (((starRingEnd ℂ w * z).re : ℝ) : ℂ)) ∂μ := by
  let Φ : Momentum → ℂ := fun a => φ (cProjW a)
  have hΦ_pd : IsPosDefMomentum Φ := fun n a c => by
    have hsub (i j : Fin n) : cProjW (a j - a i) = cProjW (a j) - cProjW (a i) :=
      Complex.ext rfl rfl
    simpa only [Φ, hsub] using hpd n (fun i => cProjW (a i)) c
  obtain ⟨ν, ⟨hfin_ν, hfour_ν⟩, _⟩ := bochner_momentum (hcont.comp continuous_cProjW) hΦ_pd
  let μ : Measure ℂ := ν.map cProjZ
  have hfin_μ : IsFiniteMeasure μ := Measure.isFiniteMeasure_map ν cProjZ
  have hfour (w : ℂ) :
      φ w = ∫ z : ℂ, Complex.exp (I * (((starRingEnd ℂ w * z).re : ℝ) : ℂ)) ∂μ := by
    rw [integral_map continuous_cProjZ.measurable.aemeasurable
        (continuous_cexp_complex w).aestronglyMeasurable]
    simp_rw [← minkDot_cEmbedW w]
    simpa [Φ, cProjW_cEmbedW] using hfour_ν (cEmbedW w)
  exact ⟨μ, ⟨hfin_μ, hfour⟩, fun μ' ⟨hfin', hfour'⟩ =>
    measure_eq_of_complexFourier_eq (μ := μ') (ν := μ) fun w => (hfour' w).symm.trans (hfour w)⟩

/-! ### Section 2: Complex PVMs and `ISO(2)`-Covariant Systems -/

section ComplexPVMDefs
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- Projection-valued measure on Borel subsets of `ℂ` acting on a complex Hilbert space `K`. -/
structure ComplexPVM (K : Type*) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] where
  E : Set ℂ → (K →L[ℂ] K)
  idem : ∀ {s}, MeasurableSet s → E s ∘L E s = E s
  selfAdj : ∀ {s}, MeasurableSet s → ContinuousLinearMap.adjoint (E s) = E s
  univ : E Set.univ = 1
  empty : E ∅ = 0
  inter : ∀ {s t}, MeasurableSet s → MeasurableSet t → E (s ∩ t) = E s ∘L E t
  sUnion_hasSum : ∀ (f : ℕ → Set ℂ), (∀ n, MeasurableSet (f n)) →
    Pairwise (Disjoint on f) → ∀ ψ : K, HasSum (fun n => E (f n) ψ) (E (⋃ n, f n) ψ)

lemma ComplexPVM.inner_apply_self (Q : ComplexPVM K) {s : Set ℂ} (hs : MeasurableSet s) (ψ : K) :
    ⟪ψ, Q.E s ψ⟫_ℂ = ((‖Q.E s ψ‖ ^ 2 : ℝ) : ℂ) := by
  have h1 : Q.E s ψ = Q.E s (Q.E s ψ) := (congr_arg (fun T : K →L[ℂ] K => T ψ) (Q.idem hs)).symm
  conv_lhs => rw [h1]
  rw [← ContinuousLinearMap.adjoint_inner_left, Q.selfAdj hs, inner_self_eq_norm_sq_to_K]; norm_cast

/-- The finite Borel spectral measure `μ_ψ(s) = ‖Q.E s ψ‖²` attached to `Q` and `ψ`. -/
def ComplexPVM.spectralMeasure (Q : ComplexPVM K) (ψ : K) : Measure ℂ :=
  Measure.ofMeasurable (fun s _ => ENNReal.ofReal (‖Q.E s ψ‖ ^ 2)) (by rw [Q.empty]; simp) fun f hm hd => by
    have hre {s : Set ℂ} (hs : MeasurableSet s) : Complex.reCLM ((innerSL ℂ ψ) (Q.E s ψ)) = ‖Q.E s ψ‖ ^ 2 := by
      change (⟪ψ, Q.E s ψ⟫_ℂ).re = _; rw [Q.inner_apply_self hs ψ, Complex.ofReal_re]
    have hR : HasSum (fun n => ‖Q.E (f n) ψ‖ ^ 2) (‖Q.E (⋃ n, f n) ψ‖ ^ 2) := by
      simpa only [hre (hm _), hre (MeasurableSet.iUnion hm)] using
        Complex.reCLM.hasSum ((innerSL ℂ ψ).hasSum (Q.sUnion_hasSum f hm hd ψ))
    rw [← hR.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) hR.summable]

lemma ComplexPVM.spectralMeasure_apply (Q : ComplexPVM K) (ψ : K) {s : Set ℂ} (hs : MeasurableSet s) :
    Q.spectralMeasure ψ s = ENNReal.ofReal (‖Q.E s ψ‖ ^ 2) := Measure.ofMeasurable_apply s hs

lemma ComplexPVM.spectralMeasure_univ (Q : ComplexPVM K) (ψ : K) :
    Q.spectralMeasure ψ Set.univ = ENNReal.ofReal (‖ψ‖ ^ 2) := by
  rw [Q.spectralMeasure_apply ψ MeasurableSet.univ, Q.univ]; rfl

instance ComplexPVM.isFiniteMeasure_spectralMeasure (Q : ComplexPVM K) (ψ : K) :
    IsFiniteMeasure (Q.spectralMeasure ψ) := ⟨by rw [Q.spectralMeasure_univ]; exact ENNReal.ofReal_lt_top⟩

/-- `Circle`-covariant Borel translation PVM on `ℂ` for a unitary `ISO(2)` representation `σ₀`. -/
structure CovariantISO2PVM (σ₀ : ISO2 →* (K →ₗᵢ[ℂ] K)) extends ComplexPVM K where
  comm_trans : ∀ {s}, MeasurableSet s → ∀ w : ℂ,
    E s ∘L (σ₀ (iso2Trans w)).toContinuousLinearMap = (σ₀ (iso2Trans w)).toContinuousLinearMap ∘L E s
  covariant : ∀ (u : Circle) {s}, MeasurableSet s →
    (σ₀ (iso2Rot u)).toContinuousLinearMap ∘L E s ∘L (σ₀ (iso2Rot u⁻¹)).toContinuousLinearMap =
      E ((fun z => (u : ℂ) ^ 2 * z) '' s)
  trans_spectral : ∀ (w : ℂ) (ψ : K),
    ⟪ψ, σ₀ (iso2Trans w) ψ⟫_ℂ =
      ∫ z : ℂ, Complex.exp (I * (((starRingEnd ℂ w * z).re : ℝ) : ℂ)) ∂(toComplexPVM.spectralMeasure ψ)

lemma pvmC_union_disjoint (Q : ComplexPVM K) {s t : Set ℂ} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hd : Disjoint s t) : Q.E (s ∪ t) = Q.E s + Q.E t := by
  let f : ℕ → Set ℂ := fun n => match n with | 0 => s | 1 => t | _ + 2 => ∅
  have hfm : ∀ n, MeasurableSet (f n) := fun n => by
    match n with | 0 => exact hs | 1 => exact ht | _ + 2 => exact MeasurableSet.empty
  have hfd : Pairwise (Disjoint on f) := fun i j hij => by
    match i, j with
    | 0, 1 => exact hd | 1, 0 => exact hd.symm
    | 0, 0 | 1, 1 => exact absurd rfl hij
    | _ + 2, _ => exact disjoint_bot_left | _, _ + 2 => exact disjoint_bot_right
  have hU : (⋃ n, f n) = s ∪ t := Set.ext fun z =>
    ⟨fun ⟨_, ⟨n, rfl⟩, hz⟩ => by match n with | 0 => exact Or.inl hz | 1 => exact Or.inr hz | _ + 2 => exact False.elim hz,
     fun h => h.elim (fun hz => Set.mem_iUnion.mpr ⟨0, hz⟩) (fun hz => Set.mem_iUnion.mpr ⟨1, hz⟩)⟩
  refine ContinuousLinearMap.ext fun ψ => (hU ▸ Q.sUnion_hasSum f hfm hfd ψ).unique ?_
  simpa [f] using hasSum_sum_of_ne_finset_zero (f := fun n => Q.E (f n) ψ) (s := {0, 1}) fun n hn => by
    match n with | 0 | 1 => simp at hn | _ + 2 => change Q.E ∅ ψ = 0; rw [Q.empty]; rfl

lemma pvmC_compl (Q : ComplexPVM K) {s : Set ℂ} (hs : MeasurableSet s) : Q.E sᶜ = 1 - Q.E s := by
  have h := pvmC_union_disjoint Q hs hs.compl disjoint_compl_right
  rw [Set.union_compl_self, Q.univ] at h; exact eq_sub_of_add_eq' h.symm

lemma pvmC_mono_one (Q : ComplexPVM K) {s t : Set ℂ} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hst : s ⊆ t) (hs1 : Q.E s = 1) : Q.E t = 1 := by
  have h := Q.inter ht hs; rw [Set.inter_eq_right.mpr hst, hs1] at h
  exact ContinuousLinearMap.ext fun x => by simpa using congr_arg (fun L : K →L[ℂ] K => L x) h.symm

lemma pvmC_disjoint_zero (Q : ComplexPVM K) {s t : Set ℂ} (hs : MeasurableSet s) (ht : MeasurableSet t)
    (hd : Disjoint s t) (hs1 : Q.E s = 1) : Q.E t = 0 := by
  have h := Q.inter ht hs; rw [hd.symm.inter_eq, Q.empty, hs1] at h
  exact ContinuousLinearMap.ext fun x => by simpa using congr_arg (fun L : K →L[ℂ] K => L x) h.symm

lemma pvmC_iUnion_eq_zero (Q : ComplexPVM K) {f : ℕ → Set ℂ} (hm : ∀ n, MeasurableSet (f n))
    (hd : Pairwise (Disjoint on f)) (h0 : ∀ n, Q.E (f n) = 0) : Q.E (⋃ n, f n) = 0 :=
  ContinuousLinearMap.ext fun ψ => by
    have hsum := Q.sUnion_hasSum f hm hd ψ
    rw [show (fun n => Q.E (f n) ψ) = fun _ => (0 : K) from funext fun n => by rw [h0 n]; rfl] at hsum
    exact hsum.unique hasSum_zero

lemma pvmC_iInter_antitone (Q : ComplexPVM K) {f : ℕ → Set ℂ} (hm : ∀ n, MeasurableSet (f n))
    (hanti : Antitone f) (h1 : ∀ n, Q.E (f n) = 1) : Q.E (⋂ n, f n) = 1 := by
  classical
  let g : ℕ → Set ℂ := fun n => match n with | 0 => (f 0)ᶜ | k + 1 => f k \ f (k + 1)
  have hgm : ∀ n, MeasurableSet (g n) := fun n => by
    cases n with | zero => exact (hm 0).compl | succ k => exact (hm k).diff (hm (k + 1))
  have hgd : Pairwise (Disjoint on g) := by
    intro i j hij; wlog hlt : i < j generalizing i j
    · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
    cases i with
    | zero => cases j with | zero => exact absurd rfl hij | succ k => exact Set.disjoint_left.mpr fun x hx0 hxk => hx0 (hanti (Nat.zero_le k) hxk.1)
    | succ m => cases j with | zero => omega | succ k => exact Set.disjoint_left.mpr fun x hxm hxk => hxm.2 (hanti (by omega) hxk.1)
  have hg0 : ∀ n, Q.E (g n) = 0 := fun n => by
    cases n with
    | zero => rw [show g 0 = (f 0)ᶜ from rfl, pvmC_compl Q (hm 0), h1 0, sub_self]
    | succ k =>
      have hadd := pvmC_union_disjoint Q (hm (k + 1)) ((hm k).diff (hm (k + 1))) disjoint_sdiff_self_right
      rw [Set.union_sdiff_cancel (hanti (Nat.le_succ k)), h1 k, h1 (k + 1)] at hadd
      exact add_left_cancel (a := (1 : K →L[ℂ] K)) (by simpa using hadd.symm)
  have hgU : (⋃ n, g n) = (⋂ n, f n)ᶜ := Set.ext fun x =>
    ⟨fun ⟨_, ⟨n, rfl⟩, hxn⟩ hxI => by cases n with | zero => exact hxn (Set.mem_iInter.mp hxI 0) | succ k => exact hxn.2 (Set.mem_iInter.mp hxI (k + 1)),
     fun hx => by
      have hex : ∃ n, x ∉ f n := by simpa [Set.mem_iInter] using hx
      cases hm_eq : Nat.find hex with
      | zero => exact Set.mem_iUnion.mpr ⟨0, by simpa [g, hm_eq] using Nat.find_spec hex⟩
      | succ k => exact Set.mem_iUnion.mpr ⟨k + 1, ⟨by by_contra hnk; exact Nat.find_min hex (show k < Nat.find hex by omega) hnk, by simpa [hm_eq] using Nat.find_spec hex⟩⟩⟩
  have hc := pvmC_compl Q (MeasurableSet.iInter hm)
  rw [← hgU, pvmC_iUnion_eq_zero Q hgm hgd hg0] at hc; exact (sub_eq_zero.mp hc.symm).symm

end ComplexPVMDefs

/-! ### Section 3: Diagonal Bochner Measures, Polarization & Self-Adjoint Contractions -/

lemma iso2Trans_zero : iso2Trans 0 = 1 := rfl
lemma iso2Trans_inv (w : ℂ) : (iso2Trans w)⁻¹ = iso2Trans (-w) :=
  inv_eq_of_mul_eq_one_right (by rw [← iso2Trans_add, add_neg_cancel, iso2Trans_zero])
lemma iso2Rot_inv (u : Circle) : (iso2Rot u)⁻¹ = iso2Rot u⁻¹ :=
  inv_eq_of_mul_eq_one_right (by rw [← iso2Rot_mul, mul_inv_cancel]; rfl)
lemma iso2Rot_conj_trans (u : Circle) (w : ℂ) :
    iso2Rot u * iso2Trans w * iso2Rot u⁻¹ = iso2Trans ((u : ℂ) ^ 2 * w) := by
  apply ISO2.ext
  · change u * 1 * u⁻¹ = 1; group
  · change (0 + (u : ℂ) ^ 2 * w) + ((u * 1 : Circle) : ℂ) ^ 2 * 0 = (u : ℂ) ^ 2 * w; ring

lemma rotZ_image_eq_preimage (u : Circle) (s : Set ℂ) :
    (fun z : ℂ => (u : ℂ) ^ 2 * z) '' s = (fun z : ℂ => ((u⁻¹ : Circle) : ℂ) ^ 2 * z) ⁻¹' s :=
  Set.ext fun z => ⟨fun ⟨w, hw, h⟩ => h ▸ by
      show ((u⁻¹ : Circle) : ℂ) ^ 2 * ((u : ℂ) ^ 2 * w) ∈ s
      rw [← mul_assoc, ← mul_pow, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_pow, one_mul]; exact hw,
    fun hz => ⟨((u⁻¹ : Circle) : ℂ) ^ 2 * z, hz, by
      change (u : ℂ) ^ 2 * (((u⁻¹ : Circle) : ℂ) ^ 2 * z) = z
      rw [← mul_assoc, ← mul_pow, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_pow, one_mul]⟩⟩

section ISO2Polarization
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
variable (σ₀ : ISO2 →* (K →ₗᵢ[ℂ] K))

lemma iso2_mul_apply (g h : ISO2) (ψ : K) : σ₀ g (σ₀ h ψ) = σ₀ (g * h) ψ :=
  congr_arg (fun L : K →ₗᵢ[ℂ] K => L ψ) (map_mul σ₀ g h).symm
lemma iso2_inner_inv_mul (g h : ISO2) (ψ φ : K) : ⟪σ₀ g ψ, σ₀ h φ⟫_ℂ = ⟪ψ, σ₀ (g⁻¹ * h) φ⟫_ℂ := by
  have h1 := (σ₀ g).inner_map_map ψ (σ₀ (g⁻¹ * h) φ); rw [iso2_mul_apply, mul_inv_cancel_left] at h1; exact h1
lemma iso2_inner_inv_left (g : ISO2) (ψ φ : K) : ⟪ψ, σ₀ g φ⟫_ℂ = ⟪σ₀ g⁻¹ ψ, φ⟫_ℂ := by
  simpa [map_one] using (iso2_inner_inv_mul σ₀ g⁻¹ 1 ψ φ).symm

private lemma iso2_matrixElement_isPosDef (ψ : K) :
    IsPosDefComplex (fun w => ⟪ψ, σ₀ (iso2Trans w) ψ⟫_ℂ) := by
  intro n w c
  have hsum : (∑ i : Fin n, ∑ j : Fin n, star (c i) * c j * ⟪ψ, σ₀ (iso2Trans (w j - w i)) ψ⟫_ℂ) =
      ((‖∑ i : Fin n, c i • σ₀ (iso2Trans (w i)) ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [show ((‖∑ i : Fin n, c i • σ₀ (iso2Trans (w i)) ψ‖ ^ 2 : ℝ) : ℂ) =
        ⟪∑ i : Fin n, c i • σ₀ (iso2Trans (w i)) ψ, ∑ j : Fin n, c j • σ₀ (iso2Trans (w j)) ψ⟫_ℂ by
      rw [inner_self_eq_norm_sq_to_K]; norm_cast, sum_inner]
    refine Finset.sum_congr rfl fun i _ => ?_; rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [inner_smul_left, inner_smul_right, iso2_inner_inv_mul, iso2Trans_inv, ← iso2Trans_add,
      neg_add_eq_sub, Complex.star_def, mul_assoc]
  rw [hsum, Complex.ofReal_im, Complex.ofReal_re]; exact ⟨rfl, sq_nonneg _⟩

variable (hcont : ∀ ψ : K, Continuous fun w : ℂ => σ₀ (iso2Trans w) ψ)
include hcont

private lemma iso2DiagMeasure_exists (ψ : K) :
    ∃! μ : Measure ℂ, IsFiniteMeasure μ ∧
      ∀ w : ℂ, ⟪ψ, σ₀ (iso2Trans w) ψ⟫_ℂ = ∫ z : ℂ, Complex.exp (I * (((starRingEnd ℂ w * z).re : ℝ) : ℂ)) ∂μ :=
  bochner_complex (continuous_const.inner (hcont ψ)) (iso2_matrixElement_isPosDef σ₀ ψ)

/-- Unique finite Borel diagonal spectral measure on `ℂ` attached to `ψ : K` by 2D Bochner. -/
def iso2DiagMeasure (ψ : K) : Measure ℂ := (iso2DiagMeasure_exists σ₀ hcont ψ).choose

instance iso2DiagMeasure_isFinite (ψ : K) : IsFiniteMeasure (iso2DiagMeasure σ₀ hcont ψ) :=
  (iso2DiagMeasure_exists σ₀ hcont ψ).choose_spec.1.1

lemma iso2DiagMeasure_fourier (ψ : K) (w : ℂ) :
    ⟪ψ, σ₀ (iso2Trans w) ψ⟫_ℂ =
      ∫ z : ℂ, Complex.exp (I * (((starRingEnd ℂ w * z).re : ℝ) : ℂ)) ∂(iso2DiagMeasure σ₀ hcont ψ) :=
  (iso2DiagMeasure_exists σ₀ hcont ψ).choose_spec.1.2 w

lemma iso2DiagMeasure_univ_real (ψ : K) : (iso2DiagMeasure σ₀ hcont ψ).real Set.univ = ‖ψ‖ ^ 2 := by
  have h0 := congr_arg Complex.re (iso2DiagMeasure_fourier σ₀ hcont ψ 0)
  have hL : (⟪ψ, σ₀ (iso2Trans 0) ψ⟫_ℂ).re = ‖ψ‖ ^ 2 := by
    rw [iso2Trans_zero, map_one]; exact inner_self_eq_norm_sq (𝕜 := ℂ) ψ
  have hR : (∫ z : ℂ, Complex.exp (I * (((starRingEnd ℂ 0 * z).re : ℝ) : ℂ)) ∂(iso2DiagMeasure σ₀ hcont ψ)).re =
      (iso2DiagMeasure σ₀ hcont ψ).real Set.univ := by simp
  linarith

private lemma iso2DiagMeasure_smul (c : ℂ) (ψ : K) :
    iso2DiagMeasure σ₀ hcont (c • ψ) = ENNReal.ofReal (‖c‖ ^ 2) • iso2DiagMeasure σ₀ hcont ψ := by
  have : IsFiniteMeasure (ENNReal.ofReal (‖c‖ ^ 2) • iso2DiagMeasure σ₀ hcont ψ) :=
    ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
  refine measure_eq_of_complexFourier_eq fun w => ?_
  rw [← iso2DiagMeasure_fourier σ₀ hcont (c • ψ) w, integral_smul_measure,
    ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, ← iso2DiagMeasure_fourier σ₀ hcont ψ w,
    map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', Complex.ofReal_pow]

/-- Complex sesquilinear polarization of `iso2DiagMeasure` on a subset `s ⊆ ℂ`. -/
def iso2PolarForm (s : Set ℂ) (ψ φ : K) : ℂ :=
  (1 / 4 : ℂ) * ((((iso2DiagMeasure σ₀ hcont (ψ + φ)).real s : ℝ) : ℂ) -
      (((iso2DiagMeasure σ₀ hcont (ψ - φ)).real s : ℝ) : ℂ) -
    I * ((((iso2DiagMeasure σ₀ hcont (ψ + I • φ)).real s : ℝ) : ℂ) -
      (((iso2DiagMeasure σ₀ hcont (ψ - I • φ)).real s : ℝ) : ℂ)))

lemma iso2PolarForm_self (s : Set ℂ) (ψ : K) :
    iso2PolarForm σ₀ hcont s ψ ψ = (((iso2DiagMeasure σ₀ hcont ψ).real s : ℝ) : ℂ) := by
  dsimp only [iso2PolarForm]
  have h2 : iso2DiagMeasure σ₀ hcont (ψ + ψ) = (4 : ℝ≥0∞) • iso2DiagMeasure σ₀ hcont ψ := by
    have h := iso2DiagMeasure_smul σ₀ hcont 2 ψ
    rw [show (2 : ℂ) • ψ = ψ + ψ from two_smul ℂ ψ, Complex.norm_ofNat] at h; norm_num at h; exact h
  have h0 : iso2DiagMeasure σ₀ hcont (ψ - ψ) = 0 := by
    rw [sub_self]; simpa using iso2DiagMeasure_smul σ₀ hcont 0 0
  have hI1 : iso2DiagMeasure σ₀ hcont (ψ + I • ψ) = (2 : ℝ≥0∞) • iso2DiagMeasure σ₀ hcont ψ := by
    have h := iso2DiagMeasure_smul σ₀ hcont (1 + I) ψ; rw [add_smul, one_smul] at h
    have hn : ‖(1 : ℂ) + I‖ ^ 2 = 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
    rw [hn] at h; norm_num at h; exact h
  have hI2 : iso2DiagMeasure σ₀ hcont (ψ - I • ψ) = (2 : ℝ≥0∞) • iso2DiagMeasure σ₀ hcont ψ := by
    have h := iso2DiagMeasure_smul σ₀ hcont (1 - I) ψ; rw [sub_smul, one_smul] at h
    have hn : ‖(1 : ℂ) - I‖ ^ 2 = 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
    rw [hn] at h; norm_num at h; exact h
  rw [h2, h0, hI1, hI2]
  simp only [Measure.real, Measure.smul_apply, smul_eq_mul, Measure.coe_zero, Pi.zero_apply,
    ENNReal.toReal_zero, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  push_cast; ring

lemma iso2PolarForm_hermitian (s : Set ℂ) (ψ φ : K) :
    iso2PolarForm σ₀ hcont s φ ψ = star (iso2PolarForm σ₀ hcont s ψ φ) := by
  dsimp only [iso2PolarForm]
  have hneg (x : K) : iso2DiagMeasure σ₀ hcont (-x) = iso2DiagMeasure σ₀ hcont x := by
    simpa using iso2DiagMeasure_smul σ₀ hcont (-1) x
  have hI (x : K) : iso2DiagMeasure σ₀ hcont (I • x) = iso2DiagMeasure σ₀ hcont x := by
    simpa using iso2DiagMeasure_smul σ₀ hcont I x
  have h1 : iso2DiagMeasure σ₀ hcont (φ + ψ) = iso2DiagMeasure σ₀ hcont (ψ + φ) := by rw [add_comm]
  have h2 : iso2DiagMeasure σ₀ hcont (φ - ψ) = iso2DiagMeasure σ₀ hcont (ψ - φ) := by rw [← neg_sub ψ φ, hneg]
  have h3 : iso2DiagMeasure σ₀ hcont (φ + I • ψ) = iso2DiagMeasure σ₀ hcont (ψ - I • φ) := by
    rw [← hI (ψ - I • φ), smul_sub, smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, add_comm]
  have h4 : iso2DiagMeasure σ₀ hcont (φ - I • ψ) = iso2DiagMeasure σ₀ hcont (ψ + I • φ) := by
    rw [← hI (ψ + I • φ), smul_add, smul_smul, Complex.I_mul_I, neg_one_smul, ← hneg]; congr 1; abel
  rw [h1, h2, h3, h4]; simp [Complex.conj_I, Complex.conj_ofReal]; ring

private lemma iso2PolarForm_add_right (s : Set ℂ) (ψ φ₁ φ₂ : K) :
    iso2PolarForm σ₀ hcont s ψ (φ₁ + φ₂) =
      iso2PolarForm σ₀ hcont s ψ φ₁ + iso2PolarForm σ₀ hcont s ψ φ₂ := by
  have hdiff (x₁ x₂ : K) :
      iso2DiagMeasure σ₀ hcont (ψ + (x₁ + x₂)) + iso2DiagMeasure σ₀ hcont (ψ - x₁) + iso2DiagMeasure σ₀ hcont (ψ - x₂) =
      iso2DiagMeasure σ₀ hcont (ψ - (x₁ + x₂)) + iso2DiagMeasure σ₀ hcont (ψ + x₁) + iso2DiagMeasure σ₀ hcont (ψ + x₂) := by
    refine measure_eq_of_complexFourier_eq fun w => ?_
    have hint (χ : K) := integrable_cexp_complex w (iso2DiagMeasure σ₀ hcont χ)
    rw [integral_add_measure ((hint _).add_measure (hint _)) (hint _), integral_add_measure (hint _) (hint _),
      integral_add_measure ((hint _).add_measure (hint _)) (hint _), integral_add_measure (hint _) (hint _)]
    simp_rw [← iso2DiagMeasure_fourier σ₀ hcont _ w]
    simp only [map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right]; ring
  have hreal (x₁ x₂ : K) :
      (iso2DiagMeasure σ₀ hcont (ψ + (x₁ + x₂))).real s - (iso2DiagMeasure σ₀ hcont (ψ - (x₁ + x₂))).real s =
      ((iso2DiagMeasure σ₀ hcont (ψ + x₁)).real s - (iso2DiagMeasure σ₀ hcont (ψ - x₁)).real s) +
      ((iso2DiagMeasure σ₀ hcont (ψ + x₂)).real s - (iso2DiagMeasure σ₀ hcont (ψ - x₂)).real s) := by
    have hm := congr_arg (fun μ : Measure ℂ => μ.real s) (hdiff x₁ x₂)
    simp only [Measure.real, Measure.coe_add, Pi.add_apply, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) (measure_ne_top _ _)] at hm
    simp only [Measure.real]; linarith
  have hR : (((iso2DiagMeasure σ₀ hcont (ψ + (φ₁ + φ₂))).real s : ℝ) : ℂ) -
      (((iso2DiagMeasure σ₀ hcont (ψ - (φ₁ + φ₂))).real s : ℝ) : ℂ) =
      ((((iso2DiagMeasure σ₀ hcont (ψ + φ₁)).real s : ℝ) : ℂ) - (((iso2DiagMeasure σ₀ hcont (ψ - φ₁)).real s : ℝ) : ℂ)) +
      ((((iso2DiagMeasure σ₀ hcont (ψ + φ₂)).real s : ℝ) : ℂ) - (((iso2DiagMeasure σ₀ hcont (ψ - φ₂)).real s : ℝ) : ℂ)) := by
    exact_mod_cast hreal φ₁ φ₂
  have hI0 := hreal (I • φ₁) (I • φ₂); rw [← smul_add] at hI0
  have hI : (((iso2DiagMeasure σ₀ hcont (ψ + I • (φ₁ + φ₂))).real s : ℝ) : ℂ) -
      (((iso2DiagMeasure σ₀ hcont (ψ - I • (φ₁ + φ₂))).real s : ℝ) : ℂ) =
      ((((iso2DiagMeasure σ₀ hcont (ψ + I • φ₁)).real s : ℝ) : ℂ) - (((iso2DiagMeasure σ₀ hcont (ψ - I • φ₁)).real s : ℝ) : ℂ)) +
      ((((iso2DiagMeasure σ₀ hcont (ψ + I • φ₂)).real s : ℝ) : ℂ) - (((iso2DiagMeasure σ₀ hcont (ψ - I • φ₂)).real s : ℝ) : ℂ)) := by
    exact_mod_cast hI0
  dsimp only [iso2PolarForm]; rw [hR, hI]; ring

private lemma iso2PolarForm_smul_right (s : Set ℂ) (ψ φ : K) (c : ℂ) :
    iso2PolarForm σ₀ hcont s ψ (c • φ) = c * iso2PolarForm σ₀ hcont s ψ φ := by
  have hneg (x : K) : iso2PolarForm σ₀ hcont s ψ (-x) = -iso2PolarForm σ₀ hcont s ψ x := by
    dsimp only [iso2PolarForm]; rw [smul_neg, sub_neg_eq_add, sub_neg_eq_add, ← sub_eq_add_neg, ← sub_eq_add_neg]; ring
  have hI (x : K) : iso2PolarForm σ₀ hcont s ψ (I • x) = I * iso2PolarForm σ₀ hcont s ψ x := by
    dsimp only [iso2PolarForm]; rw [smul_smul, Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, ← sub_eq_add_neg]
    ring_nf; rw [Complex.I_sq]; ring
  have hnonneg {t : ℝ} (ht : 0 ≤ t) (x : K) : iso2PolarForm σ₀ hcont s ψ ((t : ℂ) • x) = (t : ℂ) * iso2PolarForm σ₀ hcont s ψ x := by
    have hdiff (y : K) : (iso2DiagMeasure σ₀ hcont (ψ + (t : ℂ) • y)).real s - (iso2DiagMeasure σ₀ hcont (ψ - (t : ℂ) • y)).real s =
        t * ((iso2DiagMeasure σ₀ hcont (ψ + y)).real s - (iso2DiagMeasure σ₀ hcont (ψ - y)).real s) := by
      have : IsFiniteMeasure (ENNReal.ofReal t • iso2DiagMeasure σ₀ hcont (ψ - y)) :=
        ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
      have : IsFiniteMeasure (ENNReal.ofReal t • iso2DiagMeasure σ₀ hcont (ψ + y)) :=
        ⟨by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)⟩
      have heq : iso2DiagMeasure σ₀ hcont (ψ + (t : ℂ) • y) + ENNReal.ofReal t • iso2DiagMeasure σ₀ hcont (ψ - y) =
          iso2DiagMeasure σ₀ hcont (ψ - (t : ℂ) • y) + ENNReal.ofReal t • iso2DiagMeasure σ₀ hcont (ψ + y) := by
        refine measure_eq_of_complexFourier_eq fun w => ?_
        have hint (χ : K) := integrable_cexp_complex w (iso2DiagMeasure σ₀ hcont χ)
        rw [integral_add_measure (hint _) (Integrable.smul_measure (hint _) ENNReal.ofReal_ne_top),
          integral_add_measure (hint _) (Integrable.smul_measure (hint _) ENNReal.ofReal_ne_top),
          integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal ht, Complex.real_smul, Complex.real_smul]
        simp_rw [← iso2DiagMeasure_fourier σ₀ hcont _ w]
        simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
          inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_ofReal]; ring
      have hm := congr_arg (fun μ : Measure ℂ => μ.real s) heq
      simp only [Measure.real, Measure.coe_add, Measure.smul_apply, Pi.add_apply, smul_eq_mul,
        ENNReal.toReal_add (measure_ne_top _ _) (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)),
        ENNReal.toReal_mul, ENNReal.toReal_ofReal ht] at hm
      simp only [Measure.real]; linarith
    have hR : (((iso2DiagMeasure σ₀ hcont (ψ + (t : ℂ) • x)).real s : ℝ) : ℂ) -
        (((iso2DiagMeasure σ₀ hcont (ψ - (t : ℂ) • x)).real s : ℝ) : ℂ) =
        (t : ℂ) * ((((iso2DiagMeasure σ₀ hcont (ψ + x)).real s : ℝ) : ℂ) - (((iso2DiagMeasure σ₀ hcont (ψ - x)).real s : ℝ) : ℂ)) := by
      exact_mod_cast hdiff x
    have hI0 := hdiff (I • x); rw [smul_comm] at hI0
    have hI' : (((iso2DiagMeasure σ₀ hcont (ψ + I • ((t : ℂ) • x))).real s : ℝ) : ℂ) -
        (((iso2DiagMeasure σ₀ hcont (ψ - I • ((t : ℂ) • x))).real s : ℝ) : ℂ) =
        (t : ℂ) * ((((iso2DiagMeasure σ₀ hcont (ψ + I • x)).real s : ℝ) : ℂ) - (((iso2DiagMeasure σ₀ hcont (ψ - I • x)).real s : ℝ) : ℂ)) := by
      exact_mod_cast hI0
    dsimp only [iso2PolarForm]; rw [hR, hI']; ring
  have hreal (r : ℝ) (x : K) : iso2PolarForm σ₀ hcont s ψ ((r : ℂ) • x) = (r : ℂ) * iso2PolarForm σ₀ hcont s ψ x := by
    rcases le_total 0 r with hr | hr
    · exact hnonneg hr x
    · have h1 := hnonneg (neg_nonneg.mpr hr) x
      rw [Complex.ofReal_neg, neg_smul, hneg, neg_mul] at h1; exact neg_inj.mp h1
  conv_lhs => rw [← Complex.re_add_im c, add_smul, iso2PolarForm_add_right, mul_comm (c.im : ℂ) I, mul_smul]
  rw [hI, hreal c.re, hreal c.im]; conv_rhs => rw [← Complex.re_add_im c]
  ring

private lemma iso2PolarForm_norm_le (s : Set ℂ) (ψ φ : K) :
    ‖iso2PolarForm σ₀ hcont s ψ φ‖ ≤ ‖ψ‖ * ‖φ‖ := by
  have hq (x : K) : 0 ≤ (iso2PolarForm σ₀ hcont s x x).re ∧ (iso2PolarForm σ₀ hcont s x x).re ≤ ‖x‖ ^ 2 := by
    rw [iso2PolarForm_self, Complex.ofReal_re]
    exact ⟨measureReal_nonneg, (iso2DiagMeasure_univ_real σ₀ hcont x) ▸ measureReal_mono (Set.subset_univ s)⟩
  have hcs : ‖iso2PolarForm σ₀ hcont s ψ φ‖ ^ 2 ≤ (iso2PolarForm σ₀ hcont s ψ ψ).re * (iso2PolarForm σ₀ hcont s φ φ).re := by
    by_cases hb : iso2PolarForm σ₀ hcont s ψ φ = 0
    · rw [hb, norm_zero, sq_eq_zero_iff.mpr rfl]; exact mul_nonneg (hq ψ).1 (hq φ).1
    · let u : ℂ := star (iso2PolarForm σ₀ hcont s ψ φ) / ((‖iso2PolarForm σ₀ hcont s ψ φ‖ : ℝ) : ℂ)
      have hu_norm : ‖u‖ = 1 := by
        dsimp only [u]; rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _)]
        exact div_self (norm_ne_zero_iff.mpr hb)
      have hu_mul : u * iso2PolarForm σ₀ hcont s ψ φ = ((‖iso2PolarForm σ₀ hcont s ψ φ‖ : ℝ) : ℂ) := by
        dsimp only [u]; rw [div_mul_eq_mul_div, Complex.star_def, Complex.conj_mul', sq,
          mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hb))]
      have hquad (t : ℝ) : 0 ≤ (iso2PolarForm σ₀ hcont s φ φ).re * (t * t) +
          (2 * ‖iso2PolarForm σ₀ hcont s ψ φ‖) * t + (iso2PolarForm σ₀ hcont s ψ ψ).re := by
        have hnn := (hq (ψ + ((t : ℂ) * u) • φ)).1
        have hexp : iso2PolarForm σ₀ hcont s (ψ + ((t : ℂ) * u) • φ) (ψ + ((t : ℂ) * u) • φ) =
            iso2PolarForm σ₀ hcont s ψ ψ + 2 * (t : ℂ) * ((‖iso2PolarForm σ₀ hcont s ψ φ‖ : ℝ) : ℂ) +
              ((t ^ 2 : ℝ) : ℂ) * iso2PolarForm σ₀ hcont s φ φ := by
          have haddL (x y z : K) : iso2PolarForm σ₀ hcont s (x + y) z = iso2PolarForm σ₀ hcont s x z + iso2PolarForm σ₀ hcont s y z := by
            rw [iso2PolarForm_hermitian, iso2PolarForm_add_right, star_add, ← iso2PolarForm_hermitian, ← iso2PolarForm_hermitian]
          have hsmulL (a : ℂ) (x z : K) : iso2PolarForm σ₀ hcont s (a • x) z = star a * iso2PolarForm σ₀ hcont s x z := by
            rw [iso2PolarForm_hermitian, iso2PolarForm_smul_right, star_mul', ← iso2PolarForm_hermitian]
          rw [haddL, iso2PolarForm_add_right, iso2PolarForm_add_right, iso2PolarForm_smul_right, hsmulL, hsmulL, iso2PolarForm_smul_right]
          have hst : star ((t : ℂ) * u) * ((t : ℂ) * u) = ((t ^ 2 : ℝ) : ℂ) := by
            have hu2 : starRingEnd ℂ u * u = 1 := by rw [Complex.conj_mul', hu_norm]; norm_num
            rw [Complex.star_def, map_mul, Complex.conj_ofReal]
            calc (t : ℂ) * starRingEnd ℂ u * ((t : ℂ) * u) = (starRingEnd ℂ u * u) * ((t : ℂ) * (t : ℂ)) := by ring
              _ = ((t ^ 2 : ℝ) : ℂ) := by rw [hu2, one_mul, Complex.ofReal_pow, sq]
          have hcross : star ((t : ℂ) * u) * iso2PolarForm σ₀ hcont s φ ψ = (t : ℂ) * ((‖iso2PolarForm σ₀ hcont s ψ φ‖ : ℝ) : ℂ) := by
            conv_lhs => rw [iso2PolarForm_hermitian σ₀ hcont s ψ φ]
            rw [← star_mul, mul_comm (iso2PolarForm _ _ _ _ _), mul_assoc, hu_mul,
              Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
          rw [mul_assoc (t : ℂ) u, hu_mul, hcross, ← mul_assoc (star _), hst]; ring
        rw [hexp] at hnn; simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero, zero_mul] at hnn; linarith
      have hdisc := discrim_le_zero hquad
      unfold discrim at hdisc; linarith
  have hsq : ‖iso2PolarForm σ₀ hcont s ψ φ‖ ^ 2 ≤ (‖ψ‖ * ‖φ‖) ^ 2 :=
    hcs.trans (by rw [mul_pow]; exact mul_le_mul (hq ψ).2 (hq φ).2 (hq φ).1 (sq_nonneg _))
  nlinarith [norm_nonneg (iso2PolarForm σ₀ hcont s ψ φ), mul_nonneg (norm_nonneg ψ) (norm_nonneg φ)]

/-- Bounded self-adjoint spectral contraction `iso2SnagProj σ₀ hcont s` via Riesz representation. -/
def iso2SnagProj [CompleteSpace K] (s : Set ℂ) : K →L[ℂ] K :=
  LinearMap.mkContinuous
    { toFun := fun φ => (InnerProductSpace.toDual ℂ K).symm
        (LinearMap.mkContinuous
          { toFun := fun ψ => iso2PolarForm σ₀ hcont s φ ψ
            map_add' := fun x y => iso2PolarForm_add_right σ₀ hcont s φ x y
            map_smul' := fun c x => iso2PolarForm_smul_right σ₀ hcont s φ x c }
          ‖φ‖ fun ψ => iso2PolarForm_norm_le σ₀ hcont s φ ψ)
      map_add' := fun φ₁ φ₂ => ext_inner_right ℂ fun ψ => by
        simp only [InnerProductSpace.toDual_symm_apply, inner_add_left]
        change iso2PolarForm σ₀ hcont s (φ₁ + φ₂) ψ = iso2PolarForm σ₀ hcont s φ₁ ψ + iso2PolarForm σ₀ hcont s φ₂ ψ
        rw [iso2PolarForm_hermitian, iso2PolarForm_add_right, star_add, ← iso2PolarForm_hermitian, ← iso2PolarForm_hermitian]
      map_smul' := fun c φ => ext_inner_right ℂ fun ψ => by
        simp only [InnerProductSpace.toDual_symm_apply, inner_smul_left, RingHom.id_apply]
        change iso2PolarForm σ₀ hcont s (c • φ) ψ = star c * iso2PolarForm σ₀ hcont s φ ψ
        rw [iso2PolarForm_hermitian, iso2PolarForm_smul_right, star_mul', ← iso2PolarForm_hermitian] }
    1 fun φ => by
      rw [one_mul]; change ‖(InnerProductSpace.toDual ℂ K).symm _‖ ≤ ‖φ‖
      rw [LinearIsometryEquiv.norm_map]
      exact LinearMap.mkContinuous_norm_le _ (norm_nonneg φ) _

lemma inner_iso2SnagProj [CompleteSpace K] (s : Set ℂ) (ψ φ : K) :
    ⟪ψ, iso2SnagProj σ₀ hcont s φ⟫_ℂ = iso2PolarForm σ₀ hcont s ψ φ := by
  rw [← inner_conj_symm]
  change starRingEnd ℂ ⟪(InnerProductSpace.toDual ℂ K).symm _, ψ⟫_ℂ = _
  rw [InnerProductSpace.toDual_symm_apply]
  change star (iso2PolarForm σ₀ hcont s φ ψ) = _
  rw [iso2PolarForm_hermitian, star_star]

lemma inner_iso2SnagProj_self [CompleteSpace K] (s : Set ℂ) (ψ : K) :
    ⟪ψ, iso2SnagProj σ₀ hcont s ψ⟫_ℂ = (((iso2DiagMeasure σ₀ hcont ψ).real s : ℝ) : ℂ) := by
  rw [inner_iso2SnagProj, iso2PolarForm_self]

lemma iso2SnagProj_selfAdj [CompleteSpace K] (s : Set ℂ) :
    ContinuousLinearMap.adjoint (iso2SnagProj σ₀ hcont s) = iso2SnagProj σ₀ hcont s :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun ψ φ => by
    rw [inner_iso2SnagProj, ← inner_conj_symm, inner_iso2SnagProj, ← Complex.star_def, iso2PolarForm_hermitian, star_star]).symm

lemma iso2SnagProj_comm_trans [CompleteSpace K] (s : Set ℂ) (w : ℂ) :
    iso2SnagProj σ₀ hcont s ∘L (σ₀ (iso2Trans w)).toContinuousLinearMap =
      (σ₀ (iso2Trans w)).toContinuousLinearMap ∘L iso2SnagProj σ₀ hcont s := by
  have hdiag (ψ : K) : iso2DiagMeasure σ₀ hcont (σ₀ (iso2Trans w) ψ) = iso2DiagMeasure σ₀ hcont ψ :=
    measure_eq_of_complexFourier_eq fun b => by
      rw [← iso2DiagMeasure_fourier σ₀ hcont _ b, ← iso2DiagMeasure_fourier σ₀ hcont _ b,
        iso2_inner_inv_mul, iso2Trans_inv, ← iso2Trans_add, iso2_mul_apply, ← iso2Trans_add,
        show -w + b + w = b by ring]
  have hconj : (σ₀ (iso2Trans (-w))).toContinuousLinearMap ∘L iso2SnagProj σ₀ hcont s ∘L
      (σ₀ (iso2Trans w)).toContinuousLinearMap = iso2SnagProj σ₀ hcont s :=
    clm_eq_of_inner_self fun ψ => by
      change ⟪ψ, σ₀ (iso2Trans (-w)) (iso2SnagProj σ₀ hcont s (σ₀ (iso2Trans w) ψ))⟫_ℂ = _
      rw [iso2_inner_inv_left, iso2Trans_inv, neg_neg, inner_iso2SnagProj_self, inner_iso2SnagProj_self, hdiag]
  refine ContinuousLinearMap.ext fun ψ => ?_
  have h1 := congr_arg (fun L : K →L[ℂ] K => σ₀ (iso2Trans w) (L ψ)) hconj
  change σ₀ (iso2Trans w) (σ₀ (iso2Trans (-w)) (iso2SnagProj σ₀ hcont s (σ₀ (iso2Trans w) ψ))) =
      σ₀ (iso2Trans w) (iso2SnagProj σ₀ hcont s ψ) at h1
  rwa [iso2_mul_apply, ← iso2Trans_add, add_neg_cancel, iso2Trans_zero, map_one] at h1

lemma iso2SnagProj_covariant [CompleteSpace K] (u : Circle) {s : Set ℂ} (hs : MeasurableSet s) :
    (σ₀ (iso2Rot u)).toContinuousLinearMap ∘L iso2SnagProj σ₀ hcont s ∘L
      (σ₀ (iso2Rot u⁻¹)).toContinuousLinearMap = iso2SnagProj σ₀ hcont ((fun z => (u : ℂ) ^ 2 * z) '' s) := by
  refine clm_eq_of_inner_self fun ψ => ?_
  have hrot_m : Measurable (fun z : ℂ => ((u⁻¹ : Circle) : ℂ) ^ 2 * z) :=
    (continuous_const_mul (((u⁻¹ : Circle) : ℂ) ^ 2)).measurable
  have hmap : iso2DiagMeasure σ₀ hcont (σ₀ (iso2Rot u⁻¹) ψ) =
      (iso2DiagMeasure σ₀ hcont ψ).map (fun z : ℂ => ((u⁻¹ : Circle) : ℂ) ^ 2 * z) := by
    refine measure_eq_of_complexFourier_eq fun w => ?_
    rw [← iso2DiagMeasure_fourier σ₀ hcont _ w,
      integral_map hrot_m.aemeasurable (continuous_cexp_complex w).aestronglyMeasurable,
      iso2_inner_inv_mul, iso2Rot_inv, inv_inv, iso2_mul_apply, iso2Rot_conj_trans,
      iso2DiagMeasure_fourier σ₀ hcont ψ ((u : ℂ) ^ 2 * w)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    have hre : (starRingEnd ℂ ((u : ℂ) ^ 2 * w) * z).re = (starRingEnd ℂ w * (((u⁻¹ : Circle) : ℂ) ^ 2 * z)).re := by
      rw [map_mul, map_pow, ← Circle.coe_inv_eq_conj]; congr 1; ring
    dsimp only; rw [hre]
  change ⟪ψ, σ₀ (iso2Rot u) (iso2SnagProj σ₀ hcont s (σ₀ (iso2Rot u⁻¹) ψ))⟫_ℂ = _
  rw [iso2_inner_inv_left, iso2Rot_inv, inner_iso2SnagProj_self, inner_iso2SnagProj_self, hmap,
    Measure.real, Measure.map_apply hrot_m hs, ← rotZ_image_eq_preimage u s]; rfl

end ISO2Polarization

end
end EverythingIsALie.Spacetime.Wigner