/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDGeneralWightmanOSGrowth

/-!
# Polynomially Tempered `m`-Variable Cone Spectral Data & Peetre Integrability

Defines finite-order polynomially tempered forward-cone distributions `DirHDTemperedNPointData m`
supported in `Γ_+^m`: by the Schwartz/Vladimirov structure theorem on the orthant
`Γ_+^m ≅ [0, ∞)^{2m}` (Osterwalder–Schrader 1975 Theorem 4.1), every tempered distribution
`T ∈ 𝒮'(ℝ^{2m})` supported in `Γ_+^m` is represented as a finite-order lightcone derivative
`(∏_k (∂_{u_k} ∂_{v_k})^d) (ρ ν)` of a polynomially tempered measure `ν` with bounded density `ρ`,
whose Laplace–Fourier transform on `ForwardTube2D m` is
`tubeDerivPoly d ζ * ∫ p, ρ p * (∏ k, coneExpKernel (ζ k) (p k)) ∂ν`.

Proves `SigmaFinite`, exponential integrability, joint Fréchet holomorphy of `dirHDTemperedTube D`
on `ForwardTube2D m`, and Peetre integrability of `nPointMinkFourier f` for every
`f : Fin (m + 1) → TestFnR2`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

/-! ### 3. Polynomially Tempered `m`-Variable Cone Spectral Data & Peetre Integrability -/

section TemperedNPointBase

/-- **Finite-Order Tempered `m`-Variable Forward-Cone Distribution Data** on `Γ_+^m`:
represents a tempered distribution `T ∈ 𝒮'(ℝ^{2m})` supported in `Γ_+^m` of lightcone derivative
order `derivOrder : ℕ` (via the Schwartz/Vladimirov structure theorem on `Γ_+^m ≅ [0, ∞)^{2m}`),
with polynomially tempered cone measure `ν` (`∫ ∏ k, (1 + (p k).re)⁻¹ ^ deg ∂ν < ∞`) and bounded
measurable density `ρ`. The `derivOrder = 0` special case is a cone-supported measure with bounded
density; `derivOrder ≥ 1` accommodates genuine non-measure distributions (such as interacting
`φ⁴₂` `n`-point functions with propagator singularities `1 / (p² - m² ± iε)`). -/
structure DirHDTemperedNPointData (m : ℕ) where
  derivOrder : ℕ
  ν : Measure (Fin m → ℂ)
  coneSupp : ∀ᵐ p ∂ν, ∀ k : Fin m, |(p k).im| ≤ (p k).re
  deg : ℕ
  tempered : Integrable (fun p : Fin m → ℂ => ∏ k : Fin m, (1 + (p k).re)⁻¹ ^ deg) ν
  ρ : (Fin m → ℂ) → ℂ
  ρ_meas : AEStronglyMeasurable ρ ν
  ρ_bound : ℝ
  ρ_bound_nonneg : 0 ≤ ρ_bound
  ρ_le : ∀ᵐ p ∂ν, ‖ρ p‖ ≤ ρ_bound

/-- `SO(2)`-, `SO⁺(1, 1)`-, and `PT`-invariant Laplace symbol of the `d`-th order lightcone
differential operator `∏_{k=1}^m (∂_{u_k} ∂_{v_k})^d`:
`∏_{k=1}^m ((ζ k).1 ^ 2 + (ζ k).2 ^ 2) ^ d`. -/
def tubeDerivPoly {m : ℕ} (d : ℕ) (ζ : Fin m → ℂ × ℂ) : ℂ :=
  ∏ k : Fin m, ((ζ k).1 ^ 2 + (ζ k).2 ^ 2) ^ d

lemma tubeDerivPoly_zero {m : ℕ} (ζ : Fin m → ℂ × ℂ) : tubeDerivPoly 0 ζ = 1 := by
  simp [tubeDerivPoly]

lemma differentiable_tubeDerivPoly {m : ℕ} (d : ℕ) :
    Differentiable ℂ (tubeDerivPoly (m := m) d) := by
  intro ζ
  suffices ∀ s : Finset (Fin m), DifferentiableAt ℂ
      (fun η : Fin m → ℂ × ℂ => ∏ k ∈ s, ((η k).1 ^ 2 + (η k).2 ^ 2) ^ d) ζ from this Finset.univ
  intro s
  induction s using Finset.induction with
  | empty => simp [differentiableAt_const]
  | insert a s ha ih =>
    simp_rw [Finset.prod_insert ha]
    have h1 : DifferentiableAt ℂ (fun η : Fin m → ℂ × ℂ => (η a).1) ζ :=
      differentiableAt_fst.comp ζ (differentiableAt_apply a ζ)
    have h2 : DifferentiableAt ℂ (fun η : Fin m → ℂ × ℂ => (η a).2) ζ :=
      differentiableAt_snd.comp ζ (differentiableAt_apply a ζ)
    exact (((h1.pow 2).add (h2.pow 2)).pow d).mul ih

lemma tubeDerivPoly_rot2DCVec {m : ℕ} (d : ℕ) (θ : ℂ) (ζ : Fin m → ℂ × ℂ) :
    tubeDerivPoly d (rot2DCVec m θ ζ) = tubeDerivPoly d ζ := by
  unfold tubeDerivPoly
  refine Finset.prod_congr rfl fun k _ => ?_
  congr 1
  change (rot2DC θ (ζ k)).1 ^ 2 + (rot2DC θ (ζ k)).2 ^ 2 = (ζ k).1 ^ 2 + (ζ k).2 ^ 2
  unfold rot2DC; dsimp only
  have hcs := Complex.cos_sq_add_sin_sq θ
  linear_combination ((ζ k).1 ^ 2 + (ζ k).2 ^ 2) * hcs

lemma tubeDerivPoly_lorentzBoost2DVec {m : ℕ} (d : ℕ) (β : ℝ) (ζ : Fin m → ℂ × ℂ) :
    tubeDerivPoly d (lorentzBoost2DVec m β ζ) = tubeDerivPoly d ζ := by
  change tubeDerivPoly d (rot2DCVec m (I * (β : ℂ)) ζ) = tubeDerivPoly d ζ
  exact tubeDerivPoly_rot2DCVec d (I * (β : ℂ)) ζ

/-- Every polynomially tempered cone measure `D.ν` is `SigmaFinite`. -/
theorem DirHDTemperedNPointData.sigmaFinite {m : ℕ} (D : DirHDTemperedNPointData m) :
    SigmaFinite D.ν := by
  let g : (Fin m → ℂ) → ℝ := fun p => ∏ k : Fin m, (1 + (p k).re)⁻¹ ^ D.deg
  have hg_pos : ∀ᵐ p ∂D.ν, 0 < g p := D.coneSupp.mono fun p hp =>
    Finset.prod_pos fun k _ => by
      have : 0 ≤ (p k).re := (abs_nonneg _).trans (hp k); positivity
  refine ⟨⟨{
    set := fun n => if n = 0 then {p | g p ≤ 0} else {p | ((n : ℝ))⁻¹ ≤ g p}
    set_mem := fun _ => trivial
    finite := fun n => by
      by_cases hn : n = 0
      · subst hn; simp only [↓reduceIte]
        have hnull : D.ν {p | g p ≤ 0} = 0 := by
          have : {p | g p ≤ 0} = {p | ¬ 0 < g p} := by ext p; simp
          rw [this]; exact ae_iff.mp hg_pos
        rw [hnull]; exact ENNReal.zero_lt_top
      · simp only [hn, ↓reduceIte]
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hmark := mul_meas_ge_le_lintegral₀ D.tempered.aestronglyMeasurable.enorm (ENNReal.ofReal ((n : ℝ)⁻¹))
        have hsub : {p | ((n : ℝ))⁻¹ ≤ g p} ⊆ {p | ENNReal.ofReal ((n : ℝ)⁻¹) ≤ ‖g p‖ₑ} := fun p hp => by
          have hg_nn : 0 ≤ g p := le_trans (inv_nonneg.mpr hn_pos.le) hp
          show ENNReal.ofReal ((n : ℝ)⁻¹) ≤ ‖g p‖ₑ
          rw [Real.enorm_eq_ofReal hg_nn]; exact ENNReal.ofReal_le_ofReal hp
        have hlt : ENNReal.ofReal ((n : ℝ)⁻¹) * D.ν {p | ((n : ℝ))⁻¹ ≤ g p} < ⊤ :=
          lt_of_le_of_lt ((mul_le_mul_of_nonneg_left (measure_mono hsub) zero_le).trans hmark) D.tempered.2
        rcases ENNReal.mul_lt_top_iff.mp hlt with ⟨_, h⟩ | h | h
        · exact h
        · exact absurd h (ENNReal.ofReal_pos.mpr (inv_pos.mpr hn_pos)).ne'
        · rw [h]; exact ENNReal.zero_lt_top
    spanning := Set.eq_univ_iff_forall.mpr fun p => by
      by_cases hgp : g p ≤ 0
      · exact Set.mem_iUnion.mpr ⟨0, by simp [hgp]⟩
      · push Not at hgp
        obtain ⟨n, hn⟩ := exists_nat_gt (g p)⁻¹
        refine Set.mem_iUnion.mpr ⟨n + 1, ?_⟩
        simp only [Nat.succ_ne_zero, ↓reduceIte]
        show (((n + 1 : ℕ) : ℝ))⁻¹ ≤ g p
        have h1 : (g p)⁻¹ < ((n + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact (inv_le_comm₀ (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hgp).mpr h1.le }⟩⟩

/-- Exponential damping `∏ k, exp(-δ k * (p k).re)` (`δ k > 0`) is integrable against `D.ν`. -/
theorem DirHDTemperedNPointData.integrable_exp_neg {m : ℕ} (D : DirHDTemperedNPointData m)
    {δ : Fin m → ℝ} (hδ : ∀ k, 0 < δ k) :
    Integrable (fun p : Fin m → ℂ => ∏ k : Fin m, Real.exp (-(δ k) * (p k).re)) D.ν := by
  let M : Fin m → ℝ := fun k => (1 + (D.deg.factorial : ℝ) / (δ k) ^ D.deg) * (2 : ℝ) ^ D.deg
  have hM_nn (k : Fin m) : 0 ≤ M k := by dsimp only [M]; have := hδ k; positivity
  refine (D.tempered.const_mul (∏ k : Fin m, M k)).mono'
    (continuous_finsetProd Finset.univ fun k _ =>
      Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp (continuous_apply k)))).aestronglyMeasurable
    (D.coneSupp.mono fun p hp => ?_)
  rw [Real.norm_of_nonneg (Finset.prod_nonneg fun k _ => (Real.exp_pos _).le), ← Finset.prod_mul_distrib]
  refine Finset.prod_le_prod (fun k _ => (Real.exp_pos _).le) fun k _ => ?_
  have hnn : 0 ≤ (p k).re := (abs_nonneg _).trans (hp k)
  have hpos : 0 < (1 + (p k).re) ^ D.deg := by positivity
  rw [inv_pow, ← div_eq_mul_inv, le_div_iff₀ hpos]
  have h1 : (1 + (p k).re) ^ D.deg ≤ (2 : ℝ) ^ D.deg * (1 + (p k).re ^ D.deg) := by
    rcases le_total (p k).re 1 with h | h
    · have : (1 + (p k).re) ^ D.deg ≤ (2 : ℝ) ^ D.deg := pow_le_pow_left₀ (by positivity) (by linarith) _
      linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ D.deg * (p k).re ^ D.deg by positivity]
    · have : (1 + (p k).re) ^ D.deg ≤ (2 * (p k).re) ^ D.deg := pow_le_pow_left₀ (by positivity) (by linarith) _
      rw [mul_pow] at this; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ D.deg by positivity]
  have h2 : (1 + (p k).re ^ D.deg) * Real.exp (-(δ k) * (p k).re) ≤
      1 + (D.deg.factorial : ℝ) / (δ k) ^ D.deg := by
    have hfac := Real.pow_div_factorial_le_exp (δ k * (p k).re) (mul_nonneg (hδ k).le hnn) D.deg
    have hd : (p k).re ^ D.deg * Real.exp (-(δ k) * (p k).re) ≤ (D.deg.factorial : ℝ) / (δ k) ^ D.deg := by
      have hle : (p k).re ^ D.deg ≤ (D.deg.factorial : ℝ) / (δ k) ^ D.deg * Real.exp (δ k * (p k).re) := by
        calc (p k).re ^ D.deg = (D.deg.factorial : ℝ) / (δ k) ^ D.deg *
              ((δ k * (p k).re) ^ D.deg / (D.deg.factorial : ℝ)) := by
              rw [mul_pow]; field_simp [(hδ k).ne', (Nat.cast_pos.mpr (Nat.factorial_pos D.deg)).ne']
          _ ≤ (D.deg.factorial : ℝ) / (δ k) ^ D.deg * Real.exp (δ k * (p k).re) :=
              mul_le_mul_of_nonneg_left hfac (by have := hδ k; positivity)
      have hmul := mul_le_mul_of_nonneg_right hle (Real.exp_pos (-(δ k) * (p k).re)).le
      rw [mul_assoc, ← Real.exp_add, show δ k * (p k).re + -(δ k) * (p k).re = 0 by ring,
        Real.exp_zero, mul_one] at hmul
      exact hmul
    have he1 : Real.exp (-(δ k) * (p k).re) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [hδ k])
    rw [add_mul, one_mul]; linarith
  calc Real.exp (-(δ k) * (p k).re) * (1 + (p k).re) ^ D.deg
      ≤ Real.exp (-(δ k) * (p k).re) * ((2 : ℝ) ^ D.deg * (1 + (p k).re ^ D.deg)) :=
        mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
    _ = (2 : ℝ) ^ D.deg * ((1 + (p k).re ^ D.deg) * Real.exp (-(δ k) * (p k).re)) := by ring
    _ ≤ (2 : ℝ) ^ D.deg * (1 + (D.deg.factorial : ℝ) / (δ k) ^ D.deg) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = M k := by dsimp only [M]; ring

/-- `m`-variable Laplace–Fourier tube function associated to finite-order tempered cone
distribution data `D`:
`tubeDerivPoly D.derivOrder ζ * ∫ p, D.ρ p * ∏ k, coneExpKernel (ζ k) (p k) ∂D.ν`. -/
def dirHDTemperedTube {m : ℕ} (D : DirHDTemperedNPointData m) (ζ : Fin m → ℂ × ℂ) : ℂ :=
  tubeDerivPoly D.derivOrder ζ * ∫ p : Fin m → ℂ, D.ρ p * ∏ k : Fin m, coneExpKernel (ζ k) (p k) ∂D.ν

/-- Joint Fréchet holomorphy of `dirHDTemperedTube D` on `ForwardTube2D m` (by local reduction of
the underlying Laplace integral to finite-measure `DirHDNPointSpectralData m`). -/
theorem dirHDTemperedTube_differentiableOn {m : ℕ} (D : DirHDTemperedNPointData m) :
    DifferentiableOn ℂ (dirHDTemperedTube D) (ForwardTube2D m) := by
  have hint : DifferentiableOn ℂ
      (fun ζ : Fin m → ℂ × ℂ => ∫ p : Fin m → ℂ, D.ρ p * ∏ k : Fin m, coneExpKernel (ζ k) (p k) ∂D.ν)
      (ForwardTube2D m) := by
    intro ζ₀ hζ₀
    let δ : Fin m → ℝ := fun k => ((ζ₀ k).1.re - |(ζ₀ k).2.im|) / 2
    have hδ : ∀ k, 0 < δ k := fun k => half_pos (sub_pos.mpr (hζ₀ k))
    let w : (Fin m → ℂ) → ℝ := fun p => ∏ k : Fin m, Real.exp (-(δ k) * (p k).re)
    have hw_m : Measurable (fun p : Fin m → ℂ => ENNReal.ofReal (w p)) :=
      ENNReal.measurable_ofReal.comp (Finset.measurable_prod Finset.univ fun k _ =>
        (Real.continuous_exp.comp (continuous_const.mul (Complex.continuous_re.comp (continuous_apply k)))).measurable)
    let ν_δ : Measure (Fin m → ℂ) := D.ν.withDensity fun p => ENNReal.ofReal (w p)
    have hfin_δ : IsFiniteMeasure ν_δ := ⟨by
      rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
      have hi := (D.integrable_exp_neg hδ).2; rw [HasFiniteIntegral] at hi
      exact (lintegral_congr fun p => (Real.enorm_eq_ofReal
        (Finset.prod_nonneg fun k _ => (Real.exp_pos _).le)).symm).trans_lt hi⟩
    let D_δ : DirHDNPointSpectralData m :=
      { ν := ν_δ
        isFinite := hfin_δ
        coneSupp := (withDensity_absolutelyContinuous _ _).ae_le D.coneSupp
        ρ := D.ρ
        ρ_meas := D.ρ_meas.mono_ac (withDensity_absolutelyContinuous _ _)
        ρ_bound := D.ρ_bound
        ρ_bound_nonneg := D.ρ_bound_nonneg
        ρ_le := (withDensity_absolutelyContinuous _ _).ae_le D.ρ_le }
    have hshift_eq (ζ : Fin m → ℂ × ℂ) :
        (∫ p : Fin m → ℂ, D.ρ p * ∏ k : Fin m, coneExpKernel (ζ k) (p k) ∂D.ν) =
        dirHDNPointLaplaceTube D_δ (fun k => ((ζ k).1 - (δ k : ℂ), (ζ k).2)) := by
      unfold dirHDNPointLaplaceTube D_δ; dsimp only
      rw [integral_withDensity_eq_integral_toReal_smul hw_m (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun p => ?_)
      dsimp only [w]
      rw [ENNReal.toReal_ofReal (Finset.prod_nonneg fun k _ => (Real.exp_pos _).le),
        Complex.real_smul, Complex.ofReal_prod]
      have hprod : (∏ k : Fin m, ((Real.exp (-(δ k) * (p k).re) : ℝ) : ℂ)) *
          (∏ k : Fin m, coneExpKernel ((ζ k).1 - (δ k : ℂ), (ζ k).2) (p k)) =
          ∏ k : Fin m, coneExpKernel (ζ k) (p k) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun k _ => ?_
        rw [Complex.ofReal_exp]; unfold coneExpKernel; rw [← Complex.exp_add]; congr 1; push_cast; ring
      linear_combination D.ρ p * hprod.symm
    have hζ₀_shift : (fun k : Fin m => ((ζ₀ k).1 - (δ k : ℂ), (ζ₀ k).2)) ∈ ForwardTube2D m := fun k => by
      change |(ζ₀ k).2.im| < ((ζ₀ k).1 - (δ k : ℂ)).re
      simp only [Complex.sub_re, Complex.ofReal_re]; dsimp only [δ]
      linarith [show |(ζ₀ k).2.im| < (ζ₀ k).1.re from hζ₀ k]
    have hmap_d : DifferentiableAt ℂ (fun ζ : Fin m → ℂ × ℂ => fun k => ((ζ k).1 - (δ k : ℂ), (ζ k).2)) ζ₀ :=
      differentiableAt_pi.mpr fun k =>
        ((differentiableAt_fst.comp ζ₀ (differentiableAt_apply k ζ₀)).sub (differentiableAt_const _)).prodMk
          (differentiableAt_snd.comp ζ₀ (differentiableAt_apply k ζ₀))
    have hd_tube : DifferentiableAt ℂ (dirHDNPointLaplaceTube D_δ)
        (fun k : Fin m => ((ζ₀ k).1 - (δ k : ℂ), (ζ₀ k).2)) :=
      (dirHDNPointLaplaceTube_differentiableOn D_δ).differentiableAt ((isOpen_forwardTube2D m).mem_nhds hζ₀_shift)
    have hd := DifferentiableAt.comp
      (f := fun ζ : Fin m → ℂ × ℂ => fun k => ((ζ k).1 - (δ k : ℂ), (ζ k).2))
      (g := dirHDNPointLaplaceTube D_δ) ζ₀ hd_tube hmap_d
    exact (hd.congr_of_eventuallyEq (Eventually.of_forall hshift_eq)).differentiableWithinAt
  exact (differentiable_tubeDerivPoly D.derivOrder).differentiableOn.mul hint

/-! ### 4. Difference-Variable Vertex Momenta & `n`-Point Minkowski Fourier Transform -/

/-- Vertex momentum at site `i : Fin (m + 1)` dual to `m` difference momenta `p : Fin m → ℂ`:
`q₀ = -p₀`, `q_i = p_{i-1} - p_i` (`0 < i < m`), `q_m = p_{m-1}`. -/
def vertexMom {m : ℕ} (p : Fin m → ℂ) (i : Fin (m + 1)) : ℂ :=
  (if h : 0 < i.1 then p ⟨i.1 - 1, by omega⟩ else 0) -
  (if h : i.1 < m then p ⟨i.1, h⟩ else 0)

lemma vertexMom_sum_zero {m : ℕ} (p : Fin m → ℂ) :
    ∑ i : Fin (m + 1), vertexMom p i = 0 := by
  unfold vertexMom; rw [Finset.sum_sub_distrib, sub_eq_zero]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.val_zero, lt_self_iff_false, ↓reduceDIte, zero_add, Fin.val_succ, Nat.succ_pos,
    add_tsub_cancel_right, Fin.val_castSucc, Fin.is_lt, Fin.val_last, add_zero]

lemma vertexMom_tail_sum {m : ℕ} (p : Fin m → ℂ) (k : Fin m) :
    p k = ∑ i : Fin (m + 1), if k.1 < i.1 then vertexMom p i else 0 := by
  have haux : ∀ j : ℕ, (hj : j ≤ m) →
      (if h : j < m then p ⟨j, h⟩ else 0) =
        ∑ i : Fin (m + 1), if j < i.1 then vertexMom p i else 0 := by
    intro j hj
    induction hdiff : m - j generalizing j with
    | zero =>
      have hjm : j = m := by omega
      rw [hjm]; simp only [lt_self_iff_false, ↓reduceDIte]
      symm; refine Finset.sum_eq_zero fun i _ => ?_
      have hi : ¬ (m < i.1) := by omega
      simp [hi]
    | succ d ih =>
      have hjlt : j < m := by omega
      have hrec := ih (j + 1) (by omega) (by omega)
      have hsplit : (∑ i : Fin (m + 1), if j < i.1 then vertexMom p i else 0) =
          vertexMom p ⟨j + 1, by omega⟩ + ∑ i : Fin (m + 1), if j + 1 < i.1 then vertexMom p i else 0 := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j + 1, by omega⟩ : Fin (m + 1)))]
        simp only [lt_add_iff_pos_right, zero_lt_one, ↓reduceIte]
        congr 1
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨j + 1, by omega⟩ : Fin (m + 1)))]
        simp only [lt_self_iff_false, ↓reduceIte, zero_add]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hne : i.1 ≠ j + 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        by_cases h1 : j + 1 < i.1
        · have h2 : j < i.1 := by omega
          simp [h1, h2]
        · have h2 : ¬ j < i.1 := by omega
          simp [h1, h2]
      rw [hsplit, ← hrec, vertexMom]
      simp only [hjlt, ↓reduceDIte, Nat.succ_pos, add_tsub_cancel_right]
      by_cases h1 : j + 1 < m <;> simp [h1]
  simpa [k.2] using haux k.1 k.2.le

lemma vertexMom_minkMomBoost {m : ℕ} (β : ℝ) (p : Fin m → ℂ) (i : Fin (m + 1)) :
    vertexMom (fun k => minkMomBoost β (p k)) i = minkMomBoost β (vertexMom p i) := by
  unfold vertexMom minkMomBoost
  by_cases h1 : 0 < i.1 <;> by_cases h2 : i.1 < m <;>
    simp only [h1, h2, ↓reduceDIte] <;> apply Complex.ext <;> simp <;> ring

/-- `(m + 1)`-point Minkowski Fourier transform in difference momenta `p : Fin m → ℂ`:
`∏ i : Fin (m + 1), minkFourier (f i) (vertexMom p i)`. -/
def nPointMinkFourier {m : ℕ} (f : Fin (m + 1) → TestFnR2) (p : Fin m → ℂ) : ℂ :=
  ∏ i : Fin (m + 1), minkFourier (f i) (vertexMom p i)

lemma continuous_nPointMinkFourier {m : ℕ} (f : Fin (m + 1) → TestFnR2) :
    Continuous (nPointMinkFourier f) :=
  continuous_finsetProd Finset.univ fun i _ =>
    (continuous_minkFourier (f i)).comp (by
      unfold vertexMom
      refine Continuous.sub ?_ ?_
      · by_cases h : 0 < i.1 <;> simp only [h, ↓reduceDIte]
        · exact continuous_apply _
        · exact continuous_const
      · by_cases h : i.1 < m <;> simp only [h, ↓reduceDIte]
        · exact continuous_apply _
        · exact continuous_const)

/-- **Peetre Integrability for `(m + 1)`-Point Tempered Cone Spectral Data:**
for EVERY `f : Fin (m + 1) → TestFnR2`, `D.ρ * nPointMinkFourier f` is integrable against `D.ν`. -/
theorem DirHDTemperedNPointData.integrable_nPointMinkFourier {m : ℕ} (D : DirHDTemperedNPointData m)
    (f : Fin (m + 1) → TestFnR2) :
    Integrable (fun p : Fin m → ℂ => D.ρ p * nPointMinkFourier f p) D.ν := by
  let d : ℕ := m * D.deg
  let C : Fin (m + 1) → ℝ := fun i =>
    (2 : ℝ) ^ d * ((∫ x : ℝ × ℝ, |(f i).toFun x|) + (∫ x : ℝ × ℝ, |((f i).partial1Iter d).toFun x|))
  have hC_nn (i : Fin (m + 1)) : 0 ≤ C i :=
    mul_nonneg (by positivity) (add_nonneg (integral_nonneg fun _ => abs_nonneg _)
      (integral_nonneg fun _ => abs_nonneg _))
  refine (D.tempered.const_mul (D.ρ_bound * ∏ i : Fin (m + 1), C i)).mono'
    (D.ρ_meas.mul (continuous_nPointMinkFourier f).aestronglyMeasurable)
    ((D.coneSupp.and D.ρ_le).mono fun p ⟨hcone, hρ⟩ => ?_)
  rw [norm_mul, nPointMinkFourier, norm_prod]
  have hpeetre (k : Fin m) : 1 + (p k).re ≤ ∏ i : Fin (m + 1), (1 + |(vertexMom p i).re|) := by
    have hpk := congr_arg Complex.re (vertexMom_tail_sum p k)
    rw [Complex.re_sum] at hpk
    have hle_sum : (p k).re ≤ ∑ i : Fin (m + 1), |(vertexMom p i).re| := by
      rw [hpk]; refine Finset.sum_le_sum fun i _ => ?_
      split_ifs; exact le_abs_self _; simp [abs_nonneg]
    have hsum_prod : ∀ (s : Finset (Fin (m + 1))),
        1 + ∑ i ∈ s, |(vertexMom p i).re| ≤ ∏ i ∈ s, (1 + |(vertexMom p i).re|) := fun s => by
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.prod_insert ha]
        nlinarith [abs_nonneg (vertexMom p a).re,
          Finset.sum_nonneg fun i (_ : i ∈ s) => abs_nonneg (vertexMom p i).re]
    linarith [hsum_prod Finset.univ]
  have hprod_peetre : (∏ i : Fin (m + 1), (1 + |(vertexMom p i).re|)⁻¹ ^ d) ≤
      ∏ k : Fin m, (1 + (p k).re)⁻¹ ^ D.deg := by
    have h1 : (∏ k : Fin m, (1 + (p k).re) ^ D.deg) ≤
        ∏ i : Fin (m + 1), (1 + |(vertexMom p i).re|) ^ d := by
      calc ∏ k : Fin m, (1 + (p k).re) ^ D.deg
          ≤ ∏ _k : Fin m, (∏ i : Fin (m + 1), (1 + |(vertexMom p i).re|)) ^ D.deg :=
            Finset.prod_le_prod (fun k _ => by have := (abs_nonneg _).trans (hcone k); positivity)
              (fun k _ => pow_le_pow_left₀ (by have := (abs_nonneg _).trans (hcone k); positivity) (hpeetre k) _)
        _ = (∏ i : Fin (m + 1), (1 + |(vertexMom p i).re|)) ^ (m * D.deg) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul, mul_comm]
        _ = ∏ i : Fin (m + 1), (1 + |(vertexMom p i).re|) ^ d := by rw [Finset.prod_pow]
    have hposL : 0 < ∏ k : Fin m, (1 + (p k).re) ^ D.deg :=
      Finset.prod_pos fun k _ => by have := (abs_nonneg _).trans (hcone k); positivity
    have hposR : 0 < ∏ i : Fin (m + 1), (1 + |(vertexMom p i).re|) ^ d :=
      Finset.prod_pos fun i _ => by positivity
    simp_rw [inv_pow, Finset.prod_inv_distrib]
    exact inv_anti₀ hposL h1
  have hfourier : (∏ i : Fin (m + 1), ‖minkFourier (f i) (vertexMom p i)‖) ≤
      (∏ i : Fin (m + 1), C i) * (∏ i : Fin (m + 1), (1 + |(vertexMom p i).re|)⁻¹ ^ d) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun i _ => norm_nonneg _) fun i _ => minkFourier_poly_decay d (f i) (vertexMom p i)
  calc ‖D.ρ p‖ * ∏ i : Fin (m + 1), ‖minkFourier (f i) (vertexMom p i)‖
      ≤ D.ρ_bound * ((∏ i : Fin (m + 1), C i) * (∏ k : Fin m, (1 + (p k).re)⁻¹ ^ D.deg)) :=
        mul_le_mul hρ (hfourier.trans (mul_le_mul_of_nonneg_left hprod_peetre
          (Finset.prod_nonneg fun i _ => hC_nn i))) (Finset.prod_nonneg fun _ _ => norm_nonneg _) D.ρ_bound_nonneg
    _ = D.ρ_bound * (∏ i : Fin (m + 1), C i) * ∏ k : Fin m, (1 + (p k).re)⁻¹ ^ D.deg := by ring

end TemperedNPointBase

end

end SymmetryPhysics.QFT2D.Phi42D
