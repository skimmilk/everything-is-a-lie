/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.UnconditionalNPointWightmanFourier
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.Distribution.TemperateGrowth

/-!
# Smooth Forward-Cone Cutoffs and Distributional Spectral Support on `(V̄₊)^m`

Constructs smooth temperate-growth cutoffs around `(V̄₊)^m` and establishes the equivalence
between coordinate-wise cone vanishing and full distributional forward-cone Fourier support:

1. **Smooth Forward-Cone Cutoffs (`coneCutoff1`, `coneCutoffScale`, `coneCutoff`):**
   `C^∞` temperate-growth functions equal to `1` on an explicit open neighborhood `coneOpenNbhd m δ`
   of `ClosedForwardConeConfig m` and supported where `p k + ![3δ, 0, 0, 0] ∈ ClosedForwardCone`,
   giving coercive linear lower bounds `c(y) * ‖p‖ - C ≤ minkowskiBilin p y` for every `y ∈ V₊`.
2. **Distributional Forward-Cone Fourier Support (`HasForwardConeFourierSupport`,
   `HasCoordConeVanishing`):** Proves cutoff invariance `temperedDist_fourier_eq_cutoff` and
   `hasForwardConeFourierSupport_of_coordConeVanishing` via the telescoping identity
   `1 - ∏ a_k = ∑ (∏_{j<k} a_j)(1 - a_k)` and smooth radial truncation.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix ENNReal

noncomputable section

/-! ### Section 1: Smooth Forward-Cone Cutoffs with Temperate Growth -/

lemma hasTemperateGrowth_smoothTransition :
    Function.HasTemperateGrowth Real.smoothTransition := by
  refine ⟨Real.smoothTransition.contDiff, fun n => ?_⟩
  cases n with
  | zero =>
    refine ⟨0, 1, fun x => ?_⟩
    rw [pow_zero, mul_one, norm_iteratedFDeriv_zero, Real.norm_eq_abs,
      abs_of_nonneg (Real.smoothTransition.nonneg x)]
    exact Real.smoothTransition.le_one x
  | succ k =>
    have hcomp : HasCompactSupport (iteratedFDeriv ℝ (k + 1) Real.smoothTransition) := by
      refine HasCompactSupport.of_support_subset_isCompact (isCompact_Icc (a := (0 : ℝ)) (b := 1)) fun x hx => ?_
      by_contra hnot
      rw [Set.mem_Icc, not_and_or, not_le, not_le] at hnot
      have h0 : iteratedFDeriv ℝ (k + 1) Real.smoothTransition x = 0 := by
        rcases hnot with hlt | hgt
        · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (0 : ℝ) :=
            Filter.eventually_of_mem (Iio_mem_nhds hlt) fun y hy => Real.smoothTransition.zero_of_nonpos hy.le
          rw [(hev.iteratedFDeriv ℝ (k + 1)).self_of_nhds, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply]
        · have hev : Real.smoothTransition =ᶠ[𝓝 x] fun _ => (1 : ℝ) :=
            Filter.eventually_of_mem (Ioi_mem_nhds hgt) fun y hy => Real.smoothTransition.one_of_one_le hy.le
          rw [(hev.iteratedFDeriv ℝ (k + 1)).self_of_nhds, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero k), Pi.zero_apply]
      exact hx h0
    have hcont : Continuous (fun x => ‖iteratedFDeriv ℝ (k + 1) Real.smoothTransition x‖) :=
      (Real.smoothTransition.contDiff.continuous_iteratedFDeriv (mod_cast le_top)).norm
    obtain ⟨x₀, hx₀⟩ := hcont.exists_forall_ge_of_hasCompactSupport hcomp.norm
    exact ⟨0, ‖iteratedFDeriv ℝ (k + 1) Real.smoothTransition x₀‖, fun x => by simpa using hx₀ x⟩

/-- Smooth 1-particle forward-cone cutoff at scale `δ > 0`: equals `1` on an open neighborhood of
`ClosedForwardCone`, and vanishes whenever `p 0 - √(δ² + |p⃗|²) + 3δ ≤ 0`. -/
def coneCutoff1 (δ : ℝ) (p : Momentum) : ℝ :=
  Real.smoothTransition ((p 0 - Real.sqrt (δ ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2)) / δ + 3)

/-- Smooth `m`-point forward-cone cutoff at scale `δ > 0`. -/
def coneCutoffScale (m : ℕ) (δ : ℝ) (p : Fin m → Momentum) : ℂ :=
  ∏ k : Fin m, ((coneCutoff1 δ (p k) : ℝ) : ℂ)

/-- Canonical `m`-point forward-cone cutoff (`δ = 1`). -/
def coneCutoff (m : ℕ) (p : Fin m → Momentum) : ℂ := coneCutoffScale m 1 p

lemma hasTemperateGrowth_coneCutoff1 {δ : ℝ} (hδ : 0 < δ) :
    Function.HasTemperateGrowth (coneCutoff1 δ) := by
  let S : Momentum →L[ℝ] EuclideanSpace ℝ (Fin 3) := LinearMap.toContinuousLinearMap
    { toFun := fun p => (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![δ⁻¹ * p 1, δ⁻¹ * p 2, δ⁻¹ * p 3]
      map_add' := fun _ _ => by ext i; fin_cases i <;> simp [mul_add]
      map_smul' := fun _ _ => by ext i; fin_cases i <;> (simp; ring) }
  have hsqrt (p : Momentum) :
      Real.sqrt (δ ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) / δ = (1 + ‖S p‖ ^ 2) ^ ((1 : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow]
    have hnorm : ‖S p‖ ^ 2 = (δ⁻¹ * p 1) ^ 2 + (δ⁻¹ * p 2) ^ 2 + (δ⁻¹ * p 3) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [S, Fin.sum_univ_three]
    rw [hnorm, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow]
    have harg : δ ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 =
        δ ^ 2 * (1 + ((δ⁻¹ * p 1) ^ 2 + (δ⁻¹ * p 2) ^ 2 + (δ⁻¹ * p 3) ^ 2)) := by
      field_simp [hδ.ne']; ring
    rw [harg, Real.sqrt_mul (sq_nonneg δ), Real.sqrt_sq hδ.le, mul_div_cancel_left₀ _ hδ.ne']
  have hinner : Function.HasTemperateGrowth
      (fun p : Momentum => (p 0 - Real.sqrt (δ ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2)) / δ + 3) := by
    have heq : (fun p : Momentum => (p 0 - Real.sqrt (δ ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2)) / δ + 3) =
        fun p => δ⁻¹ * p 0 - (1 + ‖S p‖ ^ 2) ^ ((1 : ℝ) / 2) + 3 := by
      funext p; rw [sub_div, hsqrt p, div_eq_inv_mul]
    rw [heq]
    have h0 : Function.HasTemperateGrowth (fun p : Momentum => δ⁻¹ * p 0) :=
      (Function.HasTemperateGrowth.const δ⁻¹).mul
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) (0 : Fin 4)).hasTemperateGrowth
    have h1 : Function.HasTemperateGrowth (fun p : Momentum => (1 + ‖S p‖ ^ 2) ^ ((1 : ℝ) / 2)) :=
      (Function.hasTemperateGrowth_one_add_norm_sq_rpow (EuclideanSpace ℝ (Fin 3)) (1 / 2)).comp S.hasTemperateGrowth
    exact (h0.sub h1).add (Function.HasTemperateGrowth.const 3)
  exact hasTemperateGrowth_smoothTransition.comp hinner

lemma hasTemperateGrowth_coneCutoffScale {m : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Function.HasTemperateGrowth (coneCutoffScale m δ) := by
  have hprod : ∀ s : Finset (Fin m),
      Function.HasTemperateGrowth (fun p : Fin m → Momentum => ∏ k ∈ s, ((coneCutoff1 δ (p k) : ℝ) : ℂ)) := by
    intro s; induction s using Finset.induction_on with
    | empty => simp [Function.HasTemperateGrowth.const]
    | insert a s ha ih =>
      have hfactor : Function.HasTemperateGrowth (fun p : Fin m → Momentum => ((coneCutoff1 δ (p a) : ℝ) : ℂ)) :=
        Function.Complex.hasTemperateGrowth_ofReal.comp
          ((hasTemperateGrowth_coneCutoff1 hδ).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Momentum) a).hasTemperateGrowth)
      have heq : (fun p : Fin m → Momentum => ∏ k ∈ insert a s, ((coneCutoff1 δ (p k) : ℝ) : ℂ)) =
          fun p => ((coneCutoff1 δ (p a) : ℝ) : ℂ) * ∏ k ∈ s, ((coneCutoff1 δ (p k) : ℝ) : ℂ) :=
        funext fun p => Finset.prod_insert ha
      rw [heq]; fun_prop
  exact hprod Finset.univ

lemma hasTemperateGrowth_coneCutoff (m : ℕ) : Function.HasTemperateGrowth (coneCutoff m) :=
  hasTemperateGrowth_coneCutoffScale zero_lt_one

/-- Open neighborhood of `ClosedForwardCone` at scale `δ > 0` where `coneCutoff1 δ = 1`. -/
def coneOpenNbhd1 (δ : ℝ) : Set Momentum :=
  { p | 1 < (p 0 - Real.sqrt (δ ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2)) / δ + 3 }

/-- Open neighborhood of `ClosedForwardConeConfig m` at scale `δ > 0` where `coneCutoffScale m δ = 1`. -/
def coneOpenNbhd (m : ℕ) (δ : ℝ) : Set (Fin m → Momentum) :=
  { p | ∀ k : Fin m, p k ∈ coneOpenNbhd1 δ }

lemma isOpen_coneOpenNbhd (m : ℕ) (δ : ℝ) : IsOpen (coneOpenNbhd m δ) := by
  rw [show coneOpenNbhd m δ = ⋂ k : Fin m, (fun p : Fin m → Momentum => p k) ⁻¹' coneOpenNbhd1 δ by
    ext p; simp [coneOpenNbhd]]
  exact isOpen_iInter_of_finite fun k =>
    (isOpen_lt continuous_const (by fun_prop)).preimage (continuous_apply k)

lemma closedForwardCone_subset_coneOpenNbhd1 {δ : ℝ} (hδ : 0 < δ) :
    Spacetime.WightmanTube.ClosedForwardCone ⊆ coneOpenNbhd1 δ := by
  intro p hp
  have hp0 : 0 ≤ p 0 := hp.1
  have hp2 : p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 ≤ p 0 ^ 2 := by
    have := hp.2; simp only [minkowskiQuad] at this; linarith
  have hsq : Real.sqrt (δ ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) ≤ p 0 + δ := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ p 0 + δ)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  change 1 < (p 0 - Real.sqrt (δ ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2)) / δ + 3
  have hdiv : -1 ≤ (p 0 - Real.sqrt (δ ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2)) / δ := by
    rw [le_div_iff₀ hδ]; linarith
  linarith

lemma coneCutoff1_eq_one_of_mem_nbhd {δ : ℝ} {p : Momentum} (hp : p ∈ coneOpenNbhd1 δ) :
    coneCutoff1 δ p = 1 :=
  Real.smoothTransition.one_of_one_le (le_of_lt hp)

lemma coneCutoff1_eq_one_of_mem_closedForwardCone {δ : ℝ} (hδ : 0 < δ) {p : Momentum}
    (hp : p ∈ Spacetime.WightmanTube.ClosedForwardCone) : coneCutoff1 δ p = 1 :=
  coneCutoff1_eq_one_of_mem_nbhd (closedForwardCone_subset_coneOpenNbhd1 hδ hp)

lemma coneCutoffScale_eq_one_of_mem_nbhd {m : ℕ} {δ : ℝ} {p : Fin m → Momentum}
    (hp : p ∈ coneOpenNbhd m δ) : coneCutoffScale m δ p = 1 := by
  unfold coneCutoffScale
  exact Finset.prod_eq_one fun k _ => by rw [coneCutoff1_eq_one_of_mem_nbhd (hp k), Complex.ofReal_one]

/-- On `support (coneCutoff1 δ)`, shifting energy by `+3δ` lands strictly inside `ClosedForwardCone`. -/
lemma add_shift_mem_closedForwardCone_of_coneCutoff1_ne_zero {δ : ℝ} (hδ : 0 < δ) {p : Momentum}
    (h : coneCutoff1 δ p ≠ 0) :
    p + ![3 * δ, 0, 0, 0] ∈ Spacetime.WightmanTube.ClosedForwardCone := by
  have hpos : 0 < (p 0 - Real.sqrt (δ ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2)) / δ + 3 := by
    by_contra hle; push Not at hle
    exact h (Real.smoothTransition.zero_of_nonpos hle)
  have hlt : Real.sqrt (δ ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) < p 0 + 3 * δ := by
    have := (lt_div_iff₀ hδ).mp (by linarith : -3 < (p 0 - Real.sqrt (δ ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2)) / δ)
    linarith
  have h0 : 0 ≤ p 0 + 3 * δ := le_trans (Real.sqrt_nonneg _) hlt.le
  have hsq : δ ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 ≤ (p 0 + 3 * δ) ^ 2 := by
    have := Real.sq_sqrt (show 0 ≤ δ ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 by positivity)
    nlinarith [Real.sqrt_nonneg (δ ^ 2 + p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2)]
  refine ⟨by simpa using h0, ?_⟩
  simp only [minkowskiQuad, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    add_zero]
  nlinarith [sq_nonneg δ]

/-- Coercive lower bound on `support (coneCutoff1 δ)`: `minkowskiBilin p y ≥ c(y) * ‖p‖ - (c(y) + y₀) * 3δ`. -/
lemma minkowskiBilin_ge_of_coneCutoff1_ne_zero {δ : ℝ} (hδ : 0 < δ) {p y : Momentum}
    (hp : coneCutoff1 δ p ≠ 0) (hy : y ∈ Spacetime.WightmanTube.ForwardCone) :
    let c := y 0 - Real.sqrt (y 1 ^ 2 + y 2 ^ 2 + y 3 ^ 2)
    c * ‖p‖ - (c + y 0) * (3 * δ) ≤ minkowskiBilin p y := by
  intro c
  have hq := add_shift_mem_closedForwardCone_of_coneCutoff1_ne_zero hδ hp
  have hbd := minkowski_im_pos_of_forwardCone_closedForwardCone hq hy
  have hbil : minkowskiBilin (p + ![3 * δ, 0, 0, 0]) y = minkowskiBilin p y + 3 * δ * y 0 := by
    simp [minkowskiBilin, minkDot]; ring
  have hnorm : ‖p‖ - 3 * δ ≤ ‖p + ![3 * δ, 0, 0, 0]‖ := by
    have htri : ‖p‖ ≤ ‖p + ![3 * δ, 0, 0, 0]‖ + ‖(![3 * δ, 0, 0, 0] : Momentum)‖ := by
      calc ‖p‖ = ‖(p + ![3 * δ, 0, 0, 0]) - ![3 * δ, 0, 0, 0]‖ := by congr 1; abel
        _ ≤ _ := norm_sub_le _ _
    have hshift : ‖(![3 * δ, 0, 0, 0] : Momentum)‖ ≤ 3 * δ :=
      (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun μ => by
        fin_cases μ <;> simp [Real.norm_eq_abs, abs_of_pos hδ] <;> positivity
    linarith
  nlinarith [hbd.1, hbd.2]

/-! ### Section 2: Distributional Forward-Cone Fourier Support -/

/-- A tempered distribution `T : SchwartzConfig m →L[ℂ] ℂ` has **distributional Fourier support
inside `(V̄₊)^m`** if `T (ℱ⁻¹ ψ) = 0` for every `ψ ∈ SchwartzConfig m` whose topological support
is disjoint from `ClosedForwardConeConfig m`. -/
def HasForwardConeFourierSupport (m : ℕ) (T : SchwartzConfig m →L[ℂ] ℂ) : Prop :=
  ∀ ψ : SchwartzConfig m, Disjoint (tsupport ψ) (ClosedForwardConeConfig m) →
    T ((nPointMinkFourierPosCLE m).symm ψ) = 0

/-- Coordinate-wise spectral vanishing: `T (ℱ⁻¹ ψ) = 0` whenever some momentum coordinate `p_j`
causes `ψ(p) = 0` across `p_j ∈ ClosedForwardCone`. -/
def HasCoordConeVanishing (m : ℕ) (T : SchwartzConfig m →L[ℂ] ℂ) : Prop :=
  ∀ (j : Fin m) (ψ : SchwartzConfig m),
    (∀ p : Fin m → Momentum, p j ∈ Spacetime.WightmanTube.ClosedForwardCone → ψ p = 0) →
    T ((nPointMinkFourierPosCLE m).symm ψ) = 0

/-- Algebraic telescoping identity `1 - ∏ a_k = ∑_j (∏_{k < j} a_k) (1 - a_j)`. -/
lemma one_sub_prod_eq_sum_telescope :
    ∀ {m : ℕ} (a : Fin m → ℂ),
      1 - ∏ k : Fin m, a k =
        ∑ j : Fin m, (∏ k ∈ Finset.univ.filter (fun k : Fin m => k.1 < j.1), a k) * (1 - a j)
  | 0, _ => by simp
  | m + 1, a => by
    rw [Fin.prod_univ_castSucc, Fin.sum_univ_castSucc]
    have ih := one_sub_prod_eq_sum_telescope (fun k : Fin m => a k.castSucc)
    have hhead :
        ∑ j : Fin m,
          (∏ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => k.1 < j.castSucc.1), a k) * (1 - a j.castSucc) =
        ∑ j : Fin m,
          (∏ k ∈ Finset.univ.filter (fun k : Fin m => k.1 < j.1), a k.castSucc) * (1 - a j.castSucc) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      congr 1
      refine Finset.prod_bij (fun (k : Fin (m + 1)) hk => ⟨k.1, by simp at hk; omega⟩)
        (fun k hk => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢; exact hk)
        (fun _ _ _ _ h => Fin.ext (by simpa using congr_arg Fin.val h))
        (fun k hk => ⟨k.castSucc, by simpa using hk, Fin.ext rfl⟩)
        (fun _ _ => rfl)
    have hlast :
        (∏ k ∈ Finset.univ.filter (fun k : Fin (m + 1) => k.1 < (Fin.last m).1), a k) =
          ∏ k : Fin m, a k.castSucc :=
      Finset.prod_bij (fun (k : Fin (m + 1)) hk => ⟨k.1, by simp at hk; exact hk⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (by simpa using congr_arg Fin.val h))
        (fun k _ => ⟨k.castSucc, by simp [k.isLt], Fin.ext rfl⟩)
        (fun _ _ => rfl)
    rw [hhead, hlast, ← ih]; ring

/-- **Cutoff Invariance from Forward-Cone Fourier Support:** For any `T` with
`HasForwardConeFourierSupport m T` and any `δ > 0`, multiplying by `coneCutoffScale m δ` in
momentum space leaves `T ∘ ℱ⁻¹` invariant. -/
theorem temperedDist_fourier_eq_cutoff {m : ℕ} {T : SchwartzConfig m →L[ℂ] ℂ}
    (hT : HasForwardConeFourierSupport m T) {δ : ℝ} (hδ : 0 < δ) (ψ : SchwartzConfig m) :
    T ((nPointMinkFourierPosCLE m).symm (SchwartzMap.smulLeftCLM ℂ (coneCutoffScale m δ) ψ)) =
      T ((nPointMinkFourierPosCLE m).symm ψ) := by
  have hdiff : T ((nPointMinkFourierPosCLE m).symm
      (ψ - SchwartzMap.smulLeftCLM ℂ (coneCutoffScale m δ) ψ)) = 0 := by
    refine hT _ ?_
    refine Set.disjoint_left.mpr fun p hp_tsupp hp_cone => ?_
    have hopen : IsOpen (coneOpenNbhd m δ) := isOpen_coneOpenNbhd m δ
    have hmem : p ∈ coneOpenNbhd m δ := fun k => closedForwardCone_subset_coneOpenNbhd1 hδ (hp_cone k)
    have hzero_on : ∀ q ∈ coneOpenNbhd m δ, (ψ - SchwartzMap.smulLeftCLM ℂ (coneCutoffScale m δ) ψ) q = 0 := by
      intro q hq
      change ψ q - SchwartzMap.smulLeftCLM ℂ (coneCutoffScale m δ) ψ q = 0
      rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coneCutoffScale hδ),
        coneCutoffScale_eq_one_of_mem_nbhd hq, one_smul, sub_self]
    have hsub : tsupport (⇑(ψ - SchwartzMap.smulLeftCLM ℂ (coneCutoffScale m δ) ψ)) ⊆ (coneOpenNbhd m δ)ᶜ :=
      closure_minimal (fun q hq hqU => hq (hzero_on q hqU)) hopen.isClosed_compl
    exact hsub hp_tsupp hmem
  rw [map_sub, map_sub, sub_eq_zero] at hdiff
  exact hdiff.symm

/-- **Cutoff Invariance from Coordinate-Wise Cone Vanishing:** Directly via telescoping
`1 - ∏ coneCutoff1 δ (p k)`, `HasCoordConeVanishing m T` implies invariance under every
`coneCutoffScale m δ` (`δ > 0`). -/
theorem temperedDist_fourier_eq_cutoff_of_coord {m : ℕ} {T : SchwartzConfig m →L[ℂ] ℂ}
    (hT : HasCoordConeVanishing m T) {δ : ℝ} (hδ : 0 < δ) (ψ : SchwartzConfig m) :
    T ((nPointMinkFourierPosCLE m).symm (SchwartzMap.smulLeftCLM ℂ (coneCutoffScale m δ) ψ)) =
      T ((nPointMinkFourierPosCLE m).symm ψ) := by
  let g (j : Fin m) (p : Fin m → Momentum) : ℂ :=
    (∏ k ∈ Finset.univ.filter (fun k : Fin m => k.1 < j.1), ((coneCutoff1 δ (p k) : ℝ) : ℂ)) *
      (1 - ((coneCutoff1 δ (p j) : ℝ) : ℂ))
  have hg_temp (j : Fin m) : Function.HasTemperateGrowth (g j) := by
    have h1 : ∀ s : Finset (Fin m),
        Function.HasTemperateGrowth (fun p : Fin m → Momentum => ∏ k ∈ s, ((coneCutoff1 δ (p k) : ℝ) : ℂ)) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp [Function.HasTemperateGrowth.const]
      | insert a s ha ih =>
        have hf : Function.HasTemperateGrowth (fun p : Fin m → Momentum => ((coneCutoff1 δ (p a) : ℝ) : ℂ)) :=
          Function.Complex.hasTemperateGrowth_ofReal.comp
            ((hasTemperateGrowth_coneCutoff1 hδ).comp
              (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Momentum) a).hasTemperateGrowth)
        have heq : (fun p : Fin m → Momentum => ∏ k ∈ insert a s, ((coneCutoff1 δ (p k) : ℝ) : ℂ)) =
            fun p => ((coneCutoff1 δ (p a) : ℝ) : ℂ) * ∏ k ∈ s, ((coneCutoff1 δ (p k) : ℝ) : ℂ) :=
          funext fun p => Finset.prod_insert ha
        rw [heq]; fun_prop
    have h2 : Function.HasTemperateGrowth (fun p : Fin m → Momentum => 1 - ((coneCutoff1 δ (p j) : ℝ) : ℂ)) :=
      (Function.HasTemperateGrowth.const (1 : ℂ)).sub
        (Function.Complex.hasTemperateGrowth_ofReal.comp
          ((hasTemperateGrowth_coneCutoff1 hδ).comp
            (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m => Momentum) j).hasTemperateGrowth))
    exact (h1 _).mul h2
  have hdecomp : ψ - SchwartzMap.smulLeftCLM ℂ (coneCutoffScale m δ) ψ =
      ∑ j : Fin m, SchwartzMap.smulLeftCLM ℂ (g j) ψ := by
    ext p
    simp only [_root_.sub_apply, _root_.sum_apply,
      SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coneCutoffScale hδ),
      SchwartzMap.smulLeftCLM_apply_apply (hg_temp _), smul_eq_mul, ← Finset.sum_mul]
    rw [← one_sub_prod_eq_sum_telescope (fun k => ((coneCutoff1 δ (p k) : ℝ) : ℂ))]
    unfold coneCutoffScale; ring
  have hzero : T ((nPointMinkFourierPosCLE m).symm (ψ - SchwartzMap.smulLeftCLM ℂ (coneCutoffScale m δ) ψ)) = 0 := by
    rw [hdecomp, map_sum, map_sum]
    refine Finset.sum_eq_zero fun j _ => hT j _ fun p hpj => ?_
    rw [SchwartzMap.smulLeftCLM_apply_apply (hg_temp j), smul_eq_mul]
    dsimp only [g]
    rw [coneCutoff1_eq_one_of_mem_closedForwardCone hδ hpj, Complex.ofReal_one, sub_self, mul_zero, zero_mul]
  rw [map_sub, map_sub, sub_eq_zero] at hzero
  exact hzero.symm

private def smoothRadialCutoff (m : ℕ) (R : ℝ) (p : Fin m → Momentum) : ℂ :=
  ((Real.smoothTransition (2 - ‖eucConfigEquiv m p‖ ^ 2 / R ^ 2) : ℝ) : ℂ)

private lemma hasTemperateGrowth_smoothRadialCutoff (m : ℕ) (R : ℝ) :
    Function.HasTemperateGrowth (smoothRadialCutoff m R) := by
  have hsq : Function.HasTemperateGrowth (fun p : Fin m → Momentum => ‖eucConfigEquiv m p‖ ^ 2) :=
    (Function.hasTemperateGrowth_norm_sq (EuclideanSpace ℝ (Fin (m * 4)))).comp (eucConfigEquiv m).hasTemperateGrowth
  have hdiv : Function.HasTemperateGrowth (fun p : Fin m → Momentum => ‖eucConfigEquiv m p‖ ^ 2 / R ^ 2) := by
    rw [show (fun p : Fin m → Momentum => ‖eucConfigEquiv m p‖ ^ 2 / R ^ 2) =
      fun p => ‖eucConfigEquiv m p‖ ^ 2 * (R ^ 2)⁻¹ from funext fun p => div_eq_mul_inv _ _]
    exact hsq.mul (Function.HasTemperateGrowth.const (R ^ 2)⁻¹)
  exact Function.Complex.hasTemperateGrowth_ofReal.comp
    (hasTemperateGrowth_smoothTransition.comp ((Function.HasTemperateGrowth.const 2).sub hdiv))

/-- **Coordinate-Wise Vanishing Implies Full Distributional Forward-Cone Support:**
Every tempered distribution `T` satisfying `HasCoordConeVanishing m T` automatically satisfies
`HasForwardConeFourierSupport m T`. -/
theorem hasForwardConeFourierSupport_of_coordConeVanishing {m : ℕ} {T : SchwartzConfig m →L[ℂ] ℂ}
    (hT : HasCoordConeVanishing m T) : HasForwardConeFourierSupport m T := by
  intro ψ hdisj
  have hcomp : ∀ φ : SchwartzConfig m, HasCompactSupport φ →
      Disjoint (tsupport φ) (ClosedForwardConeConfig m) →
      T ((nPointMinkFourierPosCLE m).symm φ) = 0 := by
    intro φ hφ_comp hφ_disj
    by_cases hne : (tsupport (φ : (Fin m → Momentum) → ℂ)).Nonempty
    · have hclosed : IsClosed (ClosedForwardConeConfig m) := by
        rw [show ClosedForwardConeConfig m = ⋂ k : Fin m, (fun p : Fin m → Momentum => p k) ⁻¹' Spacetime.WightmanTube.ClosedForwardCone by
          ext p; simp [ClosedForwardConeConfig]]
        exact isClosed_iInter fun k => isClosed_closedForwardCone.preimage (continuous_apply k)
      obtain ⟨r, hr_pos, hthick⟩ := hφ_comp.exists_thickening_subset_open hclosed.isOpen_compl
        (Set.disjoint_left.mp hφ_disj)
      let δ : ℝ := r / 6; have hδ : 0 < δ := by positivity
      have hprod0 : SchwartzMap.smulLeftCLM ℂ (coneCutoffScale m δ) φ = 0 := by
        ext p
        rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_coneCutoffScale hδ),
          _root_.zero_apply, smul_eq_mul]
        by_cases hφp : φ p = 0
        · rw [hφp, mul_zero]
        · have hp_tsupp : p ∈ tsupport (φ : (Fin m → Momentum) → ℂ) := subset_closure hφp
          by_cases hcut : coneCutoffScale m δ p = 0
          · rw [hcut, zero_mul]
          · exfalso
            have hall : ∀ k : Fin m, coneCutoff1 δ (p k) ≠ 0 := fun k hk => hcut (by
              unfold coneCutoffScale; exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [hk, Complex.ofReal_zero]))
            let q : Fin m → Momentum := fun k => p k + ![3 * δ, 0, 0, 0]
            have hq : q ∈ ClosedForwardConeConfig m := fun k =>
              add_shift_mem_closedForwardCone_of_coneCutoff1_ne_zero hδ (hall k)
            have hdpq : dist p q ≤ 3 * δ := by
              rw [dist_pi_le_iff (by positivity)]; intro k
              rw [dist_eq_norm, show p k - q k = -![3 * δ, 0, 0, 0] by simp [q], norm_neg]
              exact (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun μ => by
                fin_cases μ <;> simp [Real.norm_eq_abs, abs_of_pos hδ] <;> positivity
            have hlt : dist q p < r := by rw [dist_comm]; dsimp only [δ] at hdpq; linarith
            exact hthick (Metric.mem_thickening_iff.mpr ⟨p, hp_tsupp, hlt⟩) hq
      rw [← temperedDist_fourier_eq_cutoff_of_coord hT hδ φ, hprod0, map_zero, map_zero]
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      have hφ0 : φ = 0 := by ext p; by_contra hp; exact Set.notMem_empty p (hne ▸ subset_closure hp)
      rw [hφ0, map_zero, map_zero]
  let χR (R : ℝ) : SchwartzConfig m := SchwartzMap.smulLeftCLM ℂ (smoothRadialCutoff m R) ψ
  have hχR_zero (R : ℝ) (hR : 1 ≤ R) : T ((nPointMinkFourierPosCLE m).symm (χR R)) = 0 := by
    refine hcomp (χR R) ?_ ?_
    · refine HasCompactSupport.of_support_subset_isCompact
        ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m * 4))) (Real.sqrt 2 * R)).image
          (eucConfigEquiv m).symm.continuous) ?_
      intro p hp
      have hcut_ne : smoothRadialCutoff m R p ≠ 0 := fun h0 => hp (by
        change SchwartzMap.smulLeftCLM ℂ (smoothRadialCutoff m R) ψ p = 0
        rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_smoothRadialCutoff m R), h0, zero_smul])
      have hpos : 0 < 2 - ‖eucConfigEquiv m p‖ ^ 2 / R ^ 2 := by
        by_contra hle; push Not at hle
        exact hcut_ne (by simp [smoothRadialCutoff, Real.smoothTransition.zero_of_nonpos hle])
      have hRpos : 0 < R := by linarith
      have hsq : ‖eucConfigEquiv m p‖ ^ 2 ≤ 2 * R ^ 2 := by
        have := (div_lt_iff₀ (pow_pos hRpos 2)).mp (by linarith : ‖eucConfigEquiv m p‖ ^ 2 / R ^ 2 < 2); linarith
      refine ⟨eucConfigEquiv m p, ?_, (eucConfigEquiv m).symm_apply_apply p⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      have hsq2 : ‖eucConfigEquiv m p‖ ^ 2 ≤ (Real.sqrt 2 * R) ^ 2 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; exact hsq
      nlinarith [norm_nonneg (eucConfigEquiv m p), mul_nonneg (Real.sqrt_nonneg 2) hRpos.le]
    · refine hdisj.mono_left (closure_minimal (fun p hp => subset_closure fun hψ0 => hp ?_) isClosed_closure)
      change SchwartzMap.smulLeftCLM ℂ (smoothRadialCutoff m R) ψ p = 0
      rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_smoothRadialCutoff m R), hψ0, smul_zero]
  have htend : Tendsto (fun R : ℝ => χR R) atTop (𝓝 ψ) := by
    rw [(schwartz_withSeminorms ℂ (Fin m → Momentum) ℂ).tendsto_nhds _ _]
    rintro ⟨k, n⟩ ε hε
    obtain ⟨cE, hcE_pos, hcE⟩ : ∃ c > 0, ∀ p : Fin m → Momentum, ‖eucConfigEquiv m p‖ ≤ c * ‖p‖ :=
      ⟨‖(eucConfigEquiv m).toContinuousLinearMap‖ + 1, by positivity, fun p =>
        ((eucConfigEquiv m).toContinuousLinearMap.le_opNorm p).trans (by nlinarith [norm_nonneg p])⟩
    have hderiv_bd : ∀ i : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 1 ≤ R → ∀ p : Fin m → Momentum,
        ‖iteratedFDeriv ℝ i (fun q => (1 : ℂ) - smoothRadialCutoff m R q) p‖ ≤ B * (1 + ‖p‖) ^ i := by
      intro i
      have hscale (R : ℝ) (hR : 1 ≤ R) :
          (fun q : Fin m → Momentum => (1 : ℂ) - smoothRadialCutoff m R q) =
            (fun q => (1 : ℂ) - smoothRadialCutoff m 1 q) ∘ (R⁻¹ • ContinuousLinearMap.id ℝ (Fin m → Momentum)) := by
        funext q; simp only [Function.comp_apply, _root_.smul_apply, ContinuousLinearMap.id_apply,
          smoothRadialCutoff, map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr (by linarith : 0 < R))]
        congr 3; field_simp [(by linarith : R ≠ 0)]
      have htemp1 : Function.HasTemperateGrowth (fun q : Fin m → Momentum => (1 : ℂ) - smoothRadialCutoff m 1 q) :=
        (Function.HasTemperateGrowth.const 1).sub (hasTemperateGrowth_smoothRadialCutoff m 1)
      have hbdd1 : ∃ M : ℝ, 0 ≤ M ∧ ∀ q : Fin m → Momentum,
          ‖iteratedFDeriv ℝ i (fun u => (1 : ℂ) - smoothRadialCutoff m 1 u) q‖ ≤ M := by
        cases i with
        | zero =>
          refine ⟨1, zero_le_one, fun q => ?_⟩
          rw [norm_iteratedFDeriv_zero, smoothRadialCutoff]
          have h1 : (1 : ℂ) - ((Real.smoothTransition (2 - ‖eucConfigEquiv m q‖ ^ 2 / 1 ^ 2) : ℝ) : ℂ) =
              ((1 - Real.smoothTransition (2 - ‖eucConfigEquiv m q‖ ^ 2 / 1 ^ 2) : ℝ) : ℂ) := by push_cast; rfl
          rw [h1, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.smoothTransition.le_one _))]
          linarith [Real.smoothTransition.nonneg (2 - ‖eucConfigEquiv m q‖ ^ 2 / 1 ^ 2)]
        | succ r =>
          have hcomp_d : HasCompactSupport (iteratedFDeriv ℝ (r + 1) (fun u => (1 : ℂ) - smoothRadialCutoff m 1 u)) := by
            refine HasCompactSupport.of_support_subset_isCompact
              ((isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (m * 4))) 2).image (eucConfigEquiv m).symm.continuous) ?_
            intro q hq; by_contra hnot
            have hgt : 2 < ‖eucConfigEquiv m q‖ := by
              by_contra hle; push Not at hle
              exact hnot ⟨eucConfigEquiv m q, by simpa [Metric.mem_closedBall, dist_zero_right] using hle,
                (eucConfigEquiv m).symm_apply_apply q⟩
            have hev : (fun u => (1 : ℂ) - smoothRadialCutoff m 1 u) =ᶠ[𝓝 q] fun _ => (1 : ℂ) := by
              have hopen : IsOpen { u : Fin m → Momentum | 2 < ‖eucConfigEquiv m u‖ } :=
                isOpen_lt continuous_const (continuous_norm.comp (eucConfigEquiv m).continuous)
              refine Filter.eventually_of_mem (hopen.mem_nhds hgt) fun u hu => ?_
              have hu' : 2 < ‖eucConfigEquiv m u‖ := hu
              have hle0 : 2 - ‖eucConfigEquiv m u‖ ^ 2 / 1 ^ 2 ≤ 0 := by
                rw [one_pow, div_one]; nlinarith
              dsimp only [smoothRadialCutoff]
              rw [Real.smoothTransition.zero_of_nonpos hle0, Complex.ofReal_zero, sub_zero]
            exact hq (by rw [(hev.iteratedFDeriv ℝ (r + 1)).self_of_nhds, iteratedFDeriv_const_of_ne (Nat.succ_ne_zero r), Pi.zero_apply])
          have hcont_d : Continuous (fun q => ‖iteratedFDeriv ℝ (r + 1) (fun u => (1 : ℂ) - smoothRadialCutoff m 1 u) q‖) :=
            (htemp1.1.continuous_iteratedFDeriv (mod_cast le_top)).norm
          obtain ⟨q₀, hq₀⟩ := hcont_d.exists_forall_ge_of_hasCompactSupport hcomp_d.norm
          exact ⟨‖iteratedFDeriv ℝ (r + 1) (fun u => (1 : ℂ) - smoothRadialCutoff m 1 u) q₀‖, norm_nonneg _, hq₀⟩
      obtain ⟨M, hM_nn, hM⟩ := hbdd1
      refine ⟨M, hM_nn, fun R hR p => ?_⟩
      rw [hscale R hR, (R⁻¹ • ContinuousLinearMap.id ℝ (Fin m → Momentum)).iteratedFDeriv_comp_right
        (htemp1.1.of_le (WithTop.coe_le_coe.mpr le_top)) p le_rfl]
      have hLop : ‖R⁻¹ • ContinuousLinearMap.id ℝ (Fin m → Momentum)‖ ≤ 1 := by
        refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => ?_
        rw [_root_.smul_apply, ContinuousLinearMap.id_apply, norm_smul, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr (by linarith)), one_mul]
        exact mul_le_of_le_one_left (norm_nonneg v) (inv_le_one_of_one_le₀ hR)
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hprod1 : ∏ _ : Fin i, ‖R⁻¹ • ContinuousLinearMap.id ℝ (Fin m → Momentum)‖ ≤ 1 :=
        (Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun _ _ => hLop).trans_eq (by simp)
      calc _ ≤ M * 1 := mul_le_mul (hM _) hprod1 (Finset.prod_nonneg fun _ _ => norm_nonneg _) hM_nn
        _ ≤ M * (1 + ‖p‖) ^ i := by
          rw [mul_one]; exact le_mul_of_one_le_right hM_nn (one_le_pow₀ (by linarith [norm_nonneg p]))
    choose B hB_nn hB using hderiv_bd
    let C_tot : ℝ := cE * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) * B i *
      ((2 : ℝ) ^ i * (SchwartzMap.seminorm ℂ (k + 1) (n - i) ψ + SchwartzMap.seminorm ℂ (k + 1 + i) (n - i) ψ))
    have hC_nn : 0 ≤ C_tot := mul_nonneg hcE_pos.le (Finset.sum_nonneg fun i _ =>
      mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB_nn i)) (mul_nonneg (by positivity)
        (add_nonneg (apply_nonneg _ _) (apply_nonneg _ _))))
    refine Filter.eventually_atTop.mpr ⟨max 1 (C_tot / ε + 1), fun R hR => ?_⟩
    have hR1 : 1 ≤ R := (le_max_left _ _).trans hR
    have hR_pos : 0 < R := by linarith
    have hR_gt : C_tot / ε < R := lt_of_lt_of_le (by linarith) ((le_max_right _ _).trans hR)
    have hsem : SchwartzMap.seminorm ℂ k n (χR R - ψ) ≤ C_tot / R := by
      rw [← map_neg_eq_map, neg_sub]
      refine SchwartzMap.seminorm_le_bound ℂ k n _ (div_nonneg hC_nn hR_pos.le) fun p => ?_
      have hfn : (⇑(ψ - χR R) : (Fin m → Momentum) → ℂ) =
          fun q => ((1 : ℂ) - smoothRadialCutoff m R q) * ψ q := funext fun q => by
        change ψ q - SchwartzMap.smulLeftCLM ℂ (smoothRadialCutoff m R) ψ q = _
        rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_smoothRadialCutoff m R), smul_eq_mul]; ring
      by_cases hsmall : ‖eucConfigEquiv m p‖ < R
      · have hopen : IsOpen { q : Fin m → Momentum | ‖eucConfigEquiv m q‖ < R } :=
          isOpen_lt (continuous_norm.comp (eucConfigEquiv m).continuous) continuous_const
        have hev : (⇑(ψ - χR R) : (Fin m → Momentum) → ℂ) =ᶠ[𝓝 p] (fun _ => (0 : ℂ)) :=
          Filter.eventually_of_mem (hopen.mem_nhds hsmall) fun q hq => by
            change ((⇑(ψ - χR R)) q) = 0; rw [hfn]
            have hsq : ‖eucConfigEquiv m q‖ ^ 2 < R ^ 2 :=
              sq_lt_sq' (by linarith [norm_nonneg (eucConfigEquiv m q)]) hq
            have hge1 : 1 ≤ 2 - ‖eucConfigEquiv m q‖ ^ 2 / R ^ 2 := by
              have : ‖eucConfigEquiv m q‖ ^ 2 / R ^ 2 < 1 := (div_lt_one (pow_pos hR_pos 2)).mpr hsq; linarith
            simp [smoothRadialCutoff, Real.smoothTransition.one_of_one_le hge1]
        rw [(hev.iteratedFDeriv ℝ n).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
        exact div_nonneg hC_nn hR_pos.le
      · push Not at hsmall
        have hmul_le : R * (‖p‖ ^ k * ‖iteratedFDeriv ℝ n (⇑(ψ - χR R)) p‖) ≤ C_tot := by
          have hleib : ‖iteratedFDeriv ℝ n (⇑(ψ - χR R)) p‖ ≤
              ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
                ‖iteratedFDeriv ℝ i (fun q => (1 : ℂ) - smoothRadialCutoff m R q) p‖ *
                ‖iteratedFDeriv ℝ (n - i) ψ p‖ := by
            rw [hfn]
            exact norm_iteratedFDeriv_mul_le (𝕜 := ℝ)
              ((Function.HasTemperateGrowth.const 1).sub (hasTemperateGrowth_smoothRadialCutoff m R)).1
              (ψ.smooth ⊤) p (WithTop.coe_le_coe.mpr le_top)
          have h1p (i : ℕ) : (1 + ‖p‖) ^ i ≤ (2 : ℝ) ^ i * (1 + ‖p‖ ^ i) := by
            rcases le_total 1 ‖p‖ with h | h
            · have := pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖p‖ ≤ 2 * ‖p‖) i
              rw [mul_pow] at this; nlinarith [pow_nonneg (norm_nonneg p) i, pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) i]
            · have := pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖p‖ ≤ 2) i
              nlinarith [pow_nonneg (norm_nonneg p) i, pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) i]
          calc R * (‖p‖ ^ k * ‖iteratedFDeriv ℝ n (⇑(ψ - χR R)) p‖)
              ≤ (cE * ‖p‖) * (‖p‖ ^ k * ‖iteratedFDeriv ℝ n (⇑(ψ - χR R)) p‖) :=
                mul_le_mul_of_nonneg_right (by linarith [hcE p]) (mul_nonneg (pow_nonneg (norm_nonneg p) k) (norm_nonneg _))
            _ = cE * (‖p‖ ^ (k + 1) * ‖iteratedFDeriv ℝ n (⇑(ψ - χR R)) p‖) := by rw [pow_succ]; ring
            _ ≤ cE * (‖p‖ ^ (k + 1) * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
                  ‖iteratedFDeriv ℝ i (fun q => (1 : ℂ) - smoothRadialCutoff m R q) p‖ *
                  ‖iteratedFDeriv ℝ (n - i) ψ p‖) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg p) _)) hcE_pos.le
            _ = cE * ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) *
                  ‖iteratedFDeriv ℝ i (fun q => (1 : ℂ) - smoothRadialCutoff m R q) p‖ *
                  (‖p‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (n - i) ψ p‖) := by
                congr 1; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
            _ ≤ C_tot := by
                refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_) hcE_pos.le
                have hBi := (hB i R hR1 p).trans (mul_le_mul_of_nonneg_left (h1p i) (hB_nn i))
                calc (n.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun q => (1 : ℂ) - smoothRadialCutoff m R q) p‖ *
                      (‖p‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (n - i) ψ p‖)
                    ≤ (n.choose i : ℝ) * (B i * ((2 : ℝ) ^ i * (1 + ‖p‖ ^ i))) *
                        (‖p‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (n - i) ψ p‖) :=
                      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hBi (Nat.cast_nonneg _)) (by positivity)
                  _ = (n.choose i : ℝ) * B i * ((2 : ℝ) ^ i *
                        (‖p‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (n - i) ψ p‖ +
                         ‖p‖ ^ (k + 1 + i) * ‖iteratedFDeriv ℝ (n - i) ψ p‖)) := by rw [pow_add]; ring
                  _ ≤ (n.choose i : ℝ) * B i * ((2 : ℝ) ^ i *
                        (SchwartzMap.seminorm ℂ (k + 1) (n - i) ψ +
                         SchwartzMap.seminorm ℂ (k + 1 + i) (n - i) ψ)) :=
                      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
                        (add_le_add (SchwartzMap.le_seminorm ℂ (k + 1) (n - i) ψ p)
                          (SchwartzMap.le_seminorm ℂ (k + 1 + i) (n - i) ψ p)) (by positivity))
                        (mul_nonneg (Nat.cast_nonneg _) (hB_nn i))
        exact (le_div_iff₀' hR_pos).mpr hmul_le
    exact hsem.trans_lt ((div_lt_iff₀ hR_pos).mpr (by have := (div_lt_iff₀ hε).mp hR_gt; linarith))
  have htend_val : Tendsto (fun R : ℝ => T ((nPointMinkFourierPosCLE m).symm (χR R))) atTop
      (𝓝 (T ((nPointMinkFourierPosCLE m).symm ψ))) :=
    ((T.comp (nPointMinkFourierPosCLE m).symm.toContinuousLinearMap).continuous.tendsto ψ).comp htend
  exact tendsto_nhds_unique htend_val
    (tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun R hR => (hχR_zero R hR).symm⟩))

end
end SymmetryPhysics.Spacetime.Wightman
