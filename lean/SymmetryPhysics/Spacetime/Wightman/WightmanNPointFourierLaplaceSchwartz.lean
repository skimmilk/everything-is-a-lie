/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.WightmanNPointFourierLaplaceBase
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# `n`-Point Schwartz Minkowski Fourier Decay and Distributional Boundary Value Theorem

1. **`n`-Point Minkowski Fourier Transform (`nPointMinkFourierPos`) & Rapid Decay
   (`nPointMinkFourierPos_rapid_decay`):** Iterated coordinate integration by parts on
   `SchwartzMap (Fin m → Momentum) ℂ` yields arbitrary-order polynomial decay
   `‖nPointMinkFourierPos m φ p‖ ≤ C * ((1 + ∑ ‖p_k‖)^K)⁻¹`.
2. **Distributional Boundary Value (`tendsto_nPointLaplaceWightman_schwartz`):** For any
   polynomially-tempered spectral measure `μ` supported on `(V̄₊)^m`, polynomially-bounded density
   `f`, open-cone direction `η : Fin m → Momentum` (`∀ k, η k ∈ ForwardCone`), and Schwartz test
   function `φ`, proves `∫ φ(x) W(x + i ε η) dx → ∫ φ̂(p) f(p) dμ(p)` as `ε → 0⁺`.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix ENNReal

noncomputable section

/-! ### Section 1: `n`-Point Minkowski Fourier Transform and Schwartz Rapid Decay -/

/-- `m`-point positive-frequency Minkowski Fourier transform of a Schwartz test function
`φ : SchwartzMap (Fin m → Momentum) ℂ`. -/
def nPointMinkFourierPos (m : ℕ) (φ : SchwartzMap (Fin m → Momentum) ℂ)
    (p : Fin m → Momentum) : ℂ :=
  ∫ x : Fin m → Momentum,
    φ x * Complex.exp (I * ∑ k : Fin m, (minkowskiBilin (p k) (x k) : ℂ))

/-- Directional Schwartz derivative `∂_{k, μ} φ` on `SchwartzMap (Fin m → Momentum) ℂ`. -/
def nPointSchwartzDeriv {m : ℕ} (k : Fin m) (μ : Fin 4)
    (φ : SchwartzMap (Fin m → Momentum) ℂ) : SchwartzMap (Fin m → Momentum) ℂ :=
  LineDeriv.lineDerivOp (Pi.single (M := fun _ : Fin m => Momentum) k
    (Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ))) φ

private lemma hasDerivAt_update_config {m : ℕ} (x : Fin m → Momentum) (k : Fin m) (μ : Fin 4) (t : ℝ) :
    HasDerivAt (fun s : ℝ => Function.update x k (Function.update (x k) μ s))
      (Pi.single (M := fun _ : Fin m => Momentum) k
        (Pi.single (M := fun _ : Fin 4 => ℝ) μ (1 : ℝ))) t := by
  refine hasDerivAt_pi.mpr fun j => ?_
  by_cases hj : j = k
  · subst hj
    simp only [Function.update_self, Pi.single_eq_same]
    refine hasDerivAt_pi.mpr fun ν => ?_
    by_cases hν : ν = μ
    · subst hν; simpa [Function.update] using hasDerivAt_id' t
    · simpa [Function.update, hν] using hasDerivAt_const t (x j ν)
  · simp only [Function.update_of_ne hj, Pi.single_eq_of_ne hj]
    exact hasDerivAt_const t (x j)

private lemma hasDerivAt_schwartz_config {m : ℕ} (φ : SchwartzMap (Fin m → Momentum) ℂ)
    (x : Fin m → Momentum) (k : Fin m) (μ : Fin 4) (t : ℝ) :
    HasDerivAt (fun s : ℝ => φ (Function.update x k (Function.update (x k) μ s)))
      (nPointSchwartzDeriv k μ φ (Function.update x k (Function.update (x k) μ t))) t := by
  unfold nPointSchwartzDeriv
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv]
  exact (φ.hasFDerivAt _).comp_hasDerivAt t (hasDerivAt_update_config x k μ t)

private lemma integrable_schwartz_phase {m : ℕ} (φ : SchwartzMap (Fin m → Momentum) ℂ)
    (p : Fin m → Momentum) :
    Integrable (fun x : Fin m → Momentum =>
      φ x * Complex.exp (I * ∑ k : Fin m, (minkowskiBilin (p k) (x k) : ℂ))) volume := by
  have hcont : Continuous fun x : Fin m → Momentum =>
      Complex.exp (I * ∑ k : Fin m, (minkowskiBilin (p k) (x k) : ℂ)) := by
    refine Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun k _ => ?_))
    exact Complex.continuous_ofReal.comp (by unfold minkowskiBilin minkDot; fun_prop)
  refine (schwartz_config_integrable φ).norm.mono'
    (φ.continuous.aestronglyMeasurable.mul hcont.aestronglyMeasurable) (ae_of_all _ fun x => ?_)
  rw [norm_mul, ← Complex.ofReal_sum, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Coordinate integration by parts for the `m`-point Minkowski Fourier transform on Schwartz space. -/
lemma nPointMinkFourierPos_deriv {n : ℕ} (k : Fin (n + 1)) (μ : Fin 4)
    (φ : SchwartzMap (Fin (n + 1) → Momentum) ℂ) (p : Fin (n + 1) → Momentum) :
    nPointMinkFourierPos (n + 1) (nPointSchwartzDeriv k μ φ) p =
      -I * ((etaDiag μ * p k μ : ℝ) : ℂ) * nPointMinkFourierPos (n + 1) φ p := by
  let e1 : (Fin (n + 1) → Momentum) ≃ᵐ Momentum × (Fin n → Momentum) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Momentum) k
  let e2 : Momentum ≃ᵐ ℝ × (Fin 3 → ℝ) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin 4 => ℝ) μ
  have hmp1 : MeasurePreserving e1.symm
      ((volume : Measure Momentum).prod (Measure.pi fun _ : Fin n => (volume : Measure Momentum)))
      (volume : Measure (Fin (n + 1) → Momentum)) := by
    rw [volume_pi]; exact (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure Momentum)) k).symm
  have hmp2 : MeasurePreserving e2.symm
      ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ)))
      (volume : Measure Momentum) := by
    rw [volume_pi]; exact (measurePreserving_piFinSuccAbove (fun _ : Fin 4 => (volume : Measure ℝ)) μ).symm
  let Φ (h : SchwartzMap (Fin (n + 1) → Momentum) ℂ) (x : Fin (n + 1) → Momentum) : ℂ :=
    h x * Complex.exp (I * ∑ j : Fin (n + 1), (minkowskiBilin (p j) (x j) : ℂ))
  have hfi1 : Integrable (fun z => Φ φ (e1.symm z))
      ((volume : Measure Momentum).prod (Measure.pi fun _ : Fin n => (volume : Measure Momentum))) :=
    (hmp1.integrable_comp_emb e1.symm.measurableEmbedding).mpr (integrable_schwartz_phase φ p)
  have hdfi1 : Integrable (fun z => Φ (nPointSchwartzDeriv k μ φ) (e1.symm z))
      ((volume : Measure Momentum).prod (Measure.pi fun _ : Fin n => (volume : Measure Momentum))) :=
    (hmp1.integrable_comp_emb e1.symm.measurableEmbedding).mpr
      (integrable_schwartz_phase (nPointSchwartzDeriv k μ φ) p)
  change (∫ x, Φ (nPointSchwartzDeriv k μ φ) x) =
    -I * ((etaDiag μ * p k μ : ℝ) : ℂ) * ∫ x, Φ φ x
  rw [← hmp1.integral_comp' (g := Φ (nPointSchwartzDeriv k μ φ)),
    ← hmp1.integral_comp' (g := Φ φ),
    integral_prod_symm _ hdfi1, integral_prod_symm _ hfi1, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hfi1.prod_left_ae, hdfi1.prod_left_ae] with y hfy hdfy
  have hfi2 : Integrable (fun z => Φ φ (e1.symm (e2.symm z, y)))
      ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ))) :=
    (hmp2.integrable_comp_emb e2.symm.measurableEmbedding).mpr hfy
  have hdfi2 : Integrable (fun z => Φ (nPointSchwartzDeriv k μ φ) (e1.symm (e2.symm z, y)))
      ((volume : Measure ℝ).prod (Measure.pi fun _ : Fin 3 => (volume : Measure ℝ))) :=
    (hmp2.integrable_comp_emb e2.symm.measurableEmbedding).mpr hdfy
  rw [← hmp2.integral_comp' (g := fun v => Φ (nPointSchwartzDeriv k μ φ) (e1.symm (v, y))),
    ← hmp2.integral_comp' (g := fun v => Φ φ (e1.symm (v, y))),
    integral_prod_symm _ hdfi2, integral_prod_symm _ hfi2, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hfi2.prod_left_ae, hdfi2.prod_left_ae] with w hfw hdfw
  set x0 : Fin (n + 1) → Momentum := e1.symm (e2.symm (0, w), y)
  have hupd : ∀ t : ℝ, e1.symm (e2.symm (t, w), y) = Function.update x0 k (Function.update (x0 k) μ t) := by
    intro t; ext j ν
    by_cases hj : j = k
    · subst hj
      simp only [Function.update_self, x0, e1, MeasurableEquiv.piFinSuccAbove_symm_apply]
      by_cases hν : ν = μ
      · subst hν; simp [e2]
      · obtain ⟨r, rfl⟩ := Fin.exists_succAbove_eq hν; simp [e2]
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq hj
      simp [x0, e1]
  have hx0_kμ : x0 k μ = 0 := by simp [x0, e1, e2]
  have hdot : ∀ t : ℝ,
      (∑ j : Fin (n + 1), minkowskiBilin (p j) (Function.update x0 k (Function.update (x0 k) μ t) j)) =
      (∑ j : Fin (n + 1), minkowskiBilin (p j) (x0 j)) + etaDiag μ * p k μ * t := by
    intro t
    have hsplit (f : Fin (n + 1) → ℝ) : ∑ j : Fin (n + 1), f j = f k + ∑ j ∈ Finset.univ.erase k, f j :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ k)).symm
    rw [hsplit, hsplit (fun j => minkowskiBilin (p j) (x0 j))]
    have hrest : ∑ j ∈ Finset.univ.erase k,
        minkowskiBilin (p j) (Function.update x0 k (Function.update (x0 k) μ t) j) =
        ∑ j ∈ Finset.univ.erase k, minkowskiBilin (p j) (x0 j) :=
      Finset.sum_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
    rw [hrest, Function.update_self]
    have h1 : minkowskiBilin (p k) (Function.update (x0 k) μ t) =
        minkowskiBilin (p k) (x0 k) + etaDiag μ * p k μ * t := by
      fin_cases μ
      · have h0 : x0 k 0 = 0 := hx0_kμ; simp [minkowskiBilin, minkDot, etaDiag, Function.update, h0]; ring
      · have h1 : x0 k 1 = 0 := hx0_kμ; simp [minkowskiBilin, minkDot, etaDiag, Function.update, h1]; ring
      · have h2 : x0 k 2 = 0 := hx0_kμ; simp [minkowskiBilin, minkDot, etaDiag, Function.update, h2]; ring
      · have h3 : x0 k 3 = 0 := hx0_kμ; simp [minkowskiBilin, minkDot, etaDiag, Function.update, h3]; ring
    linarith
  let E (t : ℝ) : ℂ :=
    Complex.exp (I * ∑ j : Fin (n + 1), (minkowskiBilin (p j) (Function.update x0 k (Function.update (x0 k) μ t) j) : ℂ))
  have hderiv_E : ∀ t : ℝ, HasDerivAt E (I * ((etaDiag μ * p k μ : ℝ) : ℂ) * E t) t := fun t => by
    let c₀ : ℂ := I * ((∑ j : Fin (n + 1), minkowskiBilin (p j) (x0 j) : ℝ) : ℂ)
    let c₁ : ℂ := I * ((etaDiag μ * p k μ : ℝ) : ℂ)
    have hlin : (fun s : ℝ => I * ∑ j : Fin (n + 1),
        (minkowskiBilin (p j) (Function.update x0 k (Function.update (x0 k) μ s) j) : ℂ)) =
        fun s : ℝ => c₀ + c₁ * (s : ℂ) := by
      funext s; rw [← Complex.ofReal_sum, hdot s]; simp only [c₀, c₁]; push_cast; ring
    have h1 : HasDerivAt (fun s : ℝ => I * ∑ j : Fin (n + 1),
        (minkowskiBilin (p j) (Function.update x0 k (Function.update (x0 k) μ s) j) : ℂ)) c₁ t := by
      rw [hlin]
      have hadd := (hasDerivAt_const t c₀).add ((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c₁)
      simp only [Complex.ofRealCLM_apply, Complex.ofReal_one, zero_add, mul_one] at hadd
      exact hadd
    simpa [E, c₁, mul_comm] using h1.cexp
  have hderiv_v : ∀ t : ℝ, HasDerivAt (fun s : ℝ => φ (Function.update x0 k (Function.update (x0 k) μ s)))
      (nPointSchwartzDeriv k μ φ (Function.update x0 k (Function.update (x0 k) μ t))) t :=
    fun t => hasDerivAt_schwartz_config φ x0 k μ t
  have huv : Integrable (fun t : ℝ => E t * φ (Function.update x0 k (Function.update (x0 k) μ t))) volume :=
    hfw.congr (ae_of_all _ fun t => by simp [Φ, E, hupd, mul_comm])
  have huv' : Integrable (fun t : ℝ => E t * nPointSchwartzDeriv k μ φ (Function.update x0 k (Function.update (x0 k) μ t))) volume :=
    hdfw.congr (ae_of_all _ fun t => by simp [Φ, E, hupd, mul_comm])
  have hu'v : Integrable (fun t : ℝ => (I * ((etaDiag μ * p k μ : ℝ) : ℂ) * E t) * φ (Function.update x0 k (Function.update (x0 k) μ t))) volume :=
    (huv.const_mul (I * ((etaDiag μ * p k μ : ℝ) : ℂ))).congr (ae_of_all _ fun t => by ring)
  have hibp := integral_mul_deriv_eq_deriv_mul_of_integrable
    (fun t _ => hderiv_E t) (fun t _ => hderiv_v t) huv' hu'v huv
  have hlhs : ∫ t : ℝ, Φ (nPointSchwartzDeriv k μ φ) (e1.symm (e2.symm (t, w), y)) =
      ∫ t : ℝ, E t * nPointSchwartzDeriv k μ φ (Function.update x0 k (Function.update (x0 k) μ t)) :=
    integral_congr_ae (ae_of_all _ fun t => by simp [Φ, E, hupd, mul_comm])
  have hrhs : ∫ t : ℝ, Φ φ (e1.symm (e2.symm (t, w), y)) =
      ∫ t : ℝ, E t * φ (Function.update x0 k (Function.update (x0 k) μ t)) :=
    integral_congr_ae (ae_of_all _ fun t => by simp [Φ, E, hupd, mul_comm])
  rw [hlhs, hrhs, hibp,
    show ∫ t : ℝ, (I * ((etaDiag μ * p k μ : ℝ) : ℂ) * E t) * φ (Function.update x0 k (Function.update (x0 k) μ t)) =
      I * ((etaDiag μ * p k μ : ℝ) : ℂ) * ∫ t : ℝ, E t * φ (Function.update x0 k (Function.update (x0 k) μ t)) by
      rw [← integral_const_mul]; exact integral_congr_ae (ae_of_all _ fun t => by ring)]
  ring

private lemma norm_nPointMinkFourierPos_le {m : ℕ} (φ : SchwartzMap (Fin m → Momentum) ℂ)
    (p : Fin m → Momentum) :
    ‖nPointMinkFourierPos m φ p‖ ≤ ∫ x : Fin m → Momentum, ‖φ x‖ := by
  unfold nPointMinkFourierPos
  refine (norm_integral_le_integral_norm _).trans_eq (integral_congr_ae (ae_of_all _ fun x => ?_))
  dsimp only
  rw [norm_mul, ← Complex.ofReal_sum, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one]

private lemma norm_nPointMinkFourierPos_coord_pow {n : ℕ} (k : Fin (n + 1)) (μ : Fin 4) (K : ℕ)
    (φ : SchwartzMap (Fin (n + 1) → Momentum) ℂ) (p : Fin (n + 1) → Momentum) :
    |p k μ| ^ K * ‖nPointMinkFourierPos (n + 1) φ p‖ ≤
      ∫ x : Fin (n + 1) → Momentum, ‖((nPointSchwartzDeriv k μ)^[K] φ) x‖ := by
  have heq : ∀ r : ℕ, ‖nPointMinkFourierPos (n + 1) ((nPointSchwartzDeriv k μ)^[r] φ) p‖ =
      |p k μ| ^ r * ‖nPointMinkFourierPos (n + 1) φ p‖ := by
    intro r; induction r with
    | zero => simp
    | succ r ih =>
      rw [Function.iterate_succ_apply', nPointMinkFourierPos_deriv, norm_mul, norm_mul, norm_neg,
        Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
        show |etaDiag μ| = 1 by fin_cases μ <;> simp [etaDiag], one_mul, ih, pow_succ', mul_assoc]
  rw [← heq K]
  exact norm_nPointMinkFourierPos_le _ p

/-- **Arbitrary-Order Polynomial Decay of `nPointMinkFourierPos`:** For every Schwartz test function
`φ : SchwartzMap (Fin m → Momentum) ℂ` and every order `K : ℕ`, there exists `C ≥ 0` such that
`‖nPointMinkFourierPos m φ p‖ ≤ C * ((1 + ∑ k, ‖p k‖)^K)⁻¹` for all `p : Fin m → Momentum`. -/
theorem nPointMinkFourierPos_rapid_decay {m : ℕ} (φ : SchwartzMap (Fin m → Momentum) ℂ) (K : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p : Fin m → Momentum,
      ‖nPointMinkFourierPos m φ p‖ ≤ C * ((1 + ∑ k : Fin m, ‖p k‖) ^ K)⁻¹ := by
  cases m with
  | zero =>
    refine ⟨∫ x : Fin 0 → Momentum, ‖φ x‖, integral_nonneg fun _ => norm_nonneg _, fun p => ?_⟩
    simpa using norm_nPointMinkFourierPos_le φ p
  | succ n =>
    let C₀ : ℝ := ∫ x : Fin (n + 1) → Momentum, ‖φ x‖
    let C₁ : ℝ := ∑ k : Fin (n + 1), ∑ μ : Fin 4,
      ∫ x : Fin (n + 1) → Momentum, ‖((nPointSchwartzDeriv k μ)^[K] φ) x‖
    let C : ℝ := ((n + 2 : ℝ) ^ K) * (C₀ + C₁)
    have hC₀ : 0 ≤ C₀ := integral_nonneg fun _ => norm_nonneg _
    have hC₁ : 0 ≤ C₁ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      integral_nonneg fun _ => norm_nonneg _
    refine ⟨C, by positivity, fun p => ?_⟩
    have hS : 0 ≤ ∑ k : Fin (n + 1), ‖p k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
    have hpos : 0 < (1 + ∑ k : Fin (n + 1), ‖p k‖) ^ K := pow_pos (by linarith) K
    have hpoly : (1 + ∑ k : Fin (n + 1), ‖p k‖) ^ K ≤
        ((n + 2 : ℝ) ^ K) * (1 + ∑ k : Fin (n + 1), ∑ μ : Fin 4, |p k μ| ^ K) := by
      let idx : Finset (Fin (n + 1) × Fin 4) := Finset.univ
      have hne : idx.Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
      set M : ℝ := idx.sup' hne (fun q => |p q.1 q.2|)
      obtain ⟨q₀, _, hq₀⟩ := Finset.exists_mem_eq_sup' hne (fun q => |p q.1 q.2|)
      have hM_eq : M = |p q₀.1 q₀.2| := hq₀
      have hM_nn : 0 ≤ M := by rw [hM_eq]; exact abs_nonneg _
      have hleM : ∀ k : Fin (n + 1), ‖p k‖ ≤ M := fun k =>
        (pi_norm_le_iff_of_nonneg hM_nn).mpr fun μ => by
          rw [Real.norm_eq_abs]; exact Finset.le_sup' (f := fun q : Fin (n + 1) × Fin 4 => |p q.1 q.2|)
            (Finset.mem_univ (k, μ))
      have hsum_le : ∑ k : Fin (n + 1), ‖p k‖ ≤ (n + 1 : ℝ) * M := by
        calc ∑ k : Fin (n + 1), ‖p k‖ ≤ ∑ _k : Fin (n + 1), M := Finset.sum_le_sum fun k _ => hleM k
          _ = (n + 1 : ℝ) * M := by simp
      have hbase : 1 + ∑ k : Fin (n + 1), ‖p k‖ ≤ (n + 2 : ℝ) * max 1 M := by
        have h1 : 1 ≤ max 1 M := le_max_left _ _
        have h2 : M ≤ max 1 M := le_max_right _ _
        nlinarith
      have hmax_pow : (max 1 M) ^ K ≤ 1 + ∑ k : Fin (n + 1), ∑ μ : Fin 4, |p k μ| ^ K := by
        rcases le_total M 1 with hM1 | h1M
        · rw [max_eq_left hM1, one_pow]
          have hnn : 0 ≤ ∑ k : Fin (n + 1), ∑ μ : Fin 4, |p k μ| ^ K :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg (abs_nonneg _) K
          linarith
        · rw [max_eq_right h1M, hM_eq]
          have h1 : |p q₀.1 q₀.2| ^ K ≤ ∑ μ : Fin 4, |p q₀.1 μ| ^ K :=
            Finset.single_le_sum (f := fun μ : Fin 4 => |p q₀.1 μ| ^ K)
              (fun μ _ => pow_nonneg (abs_nonneg _) K) (Finset.mem_univ q₀.2)
          have h2 : ∑ μ : Fin 4, |p q₀.1 μ| ^ K ≤ ∑ k : Fin (n + 1), ∑ μ : Fin 4, |p k μ| ^ K :=
            Finset.single_le_sum (f := fun k : Fin (n + 1) => ∑ μ : Fin 4, |p k μ| ^ K)
              (fun k _ => Finset.sum_nonneg fun μ _ => pow_nonneg (abs_nonneg _) K)
              (Finset.mem_univ q₀.1)
          linarith
      calc (1 + ∑ k : Fin (n + 1), ‖p k‖) ^ K
          ≤ ((n + 2 : ℝ) * max 1 M) ^ K := pow_le_pow_left₀ (by linarith) hbase K
        _ = (n + 2 : ℝ) ^ K * (max 1 M) ^ K := mul_pow _ _ _
        _ ≤ (n + 2 : ℝ) ^ K * (1 + ∑ k : Fin (n + 1), ∑ μ : Fin 4, |p k μ| ^ K) :=
          mul_le_mul_of_nonneg_left hmax_pow (by positivity)
    have hmul : (1 + ∑ k : Fin (n + 1), ‖p k‖) ^ K * ‖nPointMinkFourierPos (n + 1) φ p‖ ≤ C := by
      calc (1 + ∑ k : Fin (n + 1), ‖p k‖) ^ K * ‖nPointMinkFourierPos (n + 1) φ p‖
          ≤ ((n + 2 : ℝ) ^ K * (1 + ∑ k : Fin (n + 1), ∑ μ : Fin 4, |p k μ| ^ K)) *
              ‖nPointMinkFourierPos (n + 1) φ p‖ :=
            mul_le_mul_of_nonneg_right hpoly (norm_nonneg _)
        _ = (n + 2 : ℝ) ^ K * (‖nPointMinkFourierPos (n + 1) φ p‖ +
              ∑ k : Fin (n + 1), ∑ μ : Fin 4, |p k μ| ^ K * ‖nPointMinkFourierPos (n + 1) φ p‖) := by
            rw [mul_assoc, add_mul, one_mul, Finset.sum_mul]
            congr 2; exact Finset.sum_congr rfl fun k _ => Finset.sum_mul _ _ _
        _ ≤ (n + 2 : ℝ) ^ K * (C₀ + C₁) := by
            refine mul_le_mul_of_nonneg_left (add_le_add (norm_nPointMinkFourierPos_le φ p) ?_) (by positivity)
            exact Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun μ _ =>
              norm_nPointMinkFourierPos_coord_pow k μ K φ p
    calc ‖nPointMinkFourierPos (n + 1) φ p‖
        = ((1 + ∑ k : Fin (n + 1), ‖p k‖) ^ K * ‖nPointMinkFourierPos (n + 1) φ p‖) *
            ((1 + ∑ k : Fin (n + 1), ‖p k‖) ^ K)⁻¹ := by
          rw [mul_comm ((1 + _) ^ K), mul_assoc, mul_inv_cancel₀ hpos.ne', mul_one]
      _ ≤ C * ((1 + ∑ k : Fin (n + 1), ‖p k‖) ^ K)⁻¹ :=
          mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hpos.le)

/-! ### Section 2: Distributional Boundary Value on Schwartz Space -/

lemma integrable_nPointMinkFourierPos_mul {m : ℕ} {μ : Measure (Fin m → Momentum)}
    {f : (Fin m → Momentum) → ℂ} (hμ : IsPolyTemperedSpectral m μ)
    (hf : IsPolyBoundedDensity μ f) (φ : SchwartzMap (Fin m → Momentum) ℂ) :
    Integrable (fun p : Fin m → Momentum => nPointMinkFourierPos m φ p * f p) μ := by
  rcases hμ with ⟨_, M, hM⟩
  rcases hf with ⟨hmeas, C, hC, N, hbd⟩
  obtain ⟨D, hD, hdecay⟩ := nPointMinkFourierPos_rapid_decay φ (M + N)
  have hcont_hat : Continuous (nPointMinkFourierPos m φ) := by
    refine MeasureTheory.continuous_of_dominated
      (F := fun (p x : Fin m → Momentum) =>
        φ x * Complex.exp (I * ∑ k : Fin m, (minkowskiBilin (p k) (x k) : ℂ)))
      (bound := fun x => ‖φ x‖)
      (fun p => φ.continuous.aestronglyMeasurable.mul
        (Continuous.aestronglyMeasurable (by
          refine Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun k _ =>
            Complex.continuous_ofReal.comp ?_))
          unfold minkowskiBilin minkDot; fun_prop)))
      (fun p => ae_of_all _ fun x => by
        rw [norm_mul, ← Complex.ofReal_sum, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one])
      (schwartz_config_integrable φ).norm
      (ae_of_all _ fun x => continuous_const.mul (Complex.continuous_exp.comp
        (continuous_const.mul (continuous_finsetSum _ fun k _ => Complex.continuous_ofReal.comp (by
          unfold minkowskiBilin minkDot; fun_prop)))))
  refine (hM.const_mul (D * C)).mono' (hcont_hat.aestronglyMeasurable.mul hmeas) ?_
  filter_upwards [hbd] with p hfp
  have hS : 0 ≤ ∑ k : Fin m, ‖p k‖ := Finset.sum_nonneg fun _ _ => norm_nonneg _
  have hpos1 : 0 < (1 + ∑ k : Fin m, ‖p k‖) := by linarith
  rw [norm_mul]
  calc ‖nPointMinkFourierPos m φ p‖ * ‖f p‖
      ≤ (D * ((1 + ∑ k : Fin m, ‖p k‖) ^ (M + N))⁻¹) * (C * (1 + ∑ k : Fin m, ‖p k‖) ^ N) :=
        mul_le_mul (hdecay p) hfp (norm_nonneg _) (by positivity)
    _ = (D * C) * ((1 + ∑ k : Fin m, ‖p k‖) ^ M)⁻¹ := by
        rw [pow_add, mul_inv]; field_simp [hpos1.ne']

private lemma exp_real_plus_imag_factor {m : ℕ} (p x η : Fin m → Momentum) (ε : ℝ) :
    Complex.exp (I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (p k))
        ((ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig η) k)) =
      Complex.exp (I * ∑ k : Fin m, (minkowskiBilin (p k) (x k) : ℂ)) *
        ((Real.exp (-ε * ∑ k : Fin m, minkowskiBilin (p k) (η k)) : ℝ) : ℂ) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add]
  congr 1
  rw [Finset.mul_sum, Finset.mul_sum, Complex.ofReal_mul, Complex.ofReal_neg,
    Complex.ofReal_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ofRealConfig, ofRealVec,
    minkowskiBilinC, minkowskiBilin, minkDot]
  push_cast
  linear_combination ((p k 0 : ℂ) * (η k 0 : ℂ) - (p k 1 : ℂ) * (η k 1 : ℂ) -
    (p k 2 : ℂ) * (η k 2 : ℂ) - (p k 3 : ℂ) * (η k 3 : ℂ)) * (ε : ℂ) * Complex.I_sq

/-- **Schwartz Distributional Boundary-Value Theorem:** For any polynomially-tempered spectral
measure `μ` supported on `(V̄₊)^m`, polynomially-bounded density `f`, open-cone direction
`η : Fin m → Momentum` (`∀ k, η k ∈ ForwardCone`), and Schwartz test function
`φ : SchwartzMap (Fin m → Momentum) ℂ`,
`∫ φ(x) W(x + i ε η) dx → ∫ φ̂(p) f(p) dμ(p)` as `ε → 0⁺`. -/
theorem tendsto_nPointLaplaceWightman_schwartz {m : ℕ} {μ : Measure (Fin m → Momentum)}
    {f : (Fin m → Momentum) → ℂ} (hμ : IsPolyTemperedSpectral m μ)
    (hf : IsPolyBoundedDensity μ f) {η : Fin m → Momentum}
    (hη : ∀ k : Fin m, η k ∈ Spacetime.WightmanTube.ForwardCone)
    (φ : SchwartzMap (Fin m → Momentum) ℂ) :
    Tendsto
      (fun ε : ℝ =>
        ∫ x : Fin m → Momentum,
          φ x * nPointLaplaceWightman m μ f
            (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig η))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : Fin m → Momentum, nPointMinkFourierPos m φ p * f p ∂μ)) := by
  have : SigmaFinite μ := hμ.sigmaFinite
  have hsupp := hμ.1
  have hae_supp : ∀ᵐ p ∂μ, p ∈ ClosedForwardConeConfig m := by rwa [ae_iff]
  have hLtemp : IsLaplaceTemperedSpectral m μ := hμ.toLaplaceTempered
  have hFubini : ∀ ε : ℝ, 0 < ε →
      (∫ x : Fin m → Momentum,
        φ x * nPointLaplaceWightman m μ f
          (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig η)) =
      ∫ p : Fin m → Momentum,
        nPointMinkFourierPos m φ p * f p *
          ((Real.exp (-ε * ∑ k : Fin m, minkowskiBilin (p k) (η k)) : ℝ) : ℂ) ∂μ := by
    intro ε hε
    let zη : Fin m → (Fin 4 → ℂ) := ((ε : ℂ) * I) • ofRealConfig η
    have hzη : zη ∈ Spacetime.WightmanTube.ForwardTube m := fun k => by
      have him : imVec (zη k) = ε • η k := by ext μ'; simp [zη, imVec, ofRealConfig, ofRealVec]
      rw [him]; exact forwardCone_smul hε (hη k)
    have hint_p : Integrable (fun p : Fin m → Momentum =>
        ‖f p‖ * Real.exp (-ε * ∑ k : Fin m, minkowskiBilin (p k) (η k))) μ := by
      have h1 := (integrable_nPointLaplaceWightman_integrand hLtemp hf hzη).norm
      refine h1.congr (ae_of_all _ fun p => ?_)
      dsimp only
      rw [norm_mul, norm_exp_I_sum_minkowskiBilinC_eq]
      congr 2; rw [neg_mul, Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have him : imVec (zη k) = ε • η k := by ext μ'; simp [zη, imVec, ofRealConfig, ofRealVec]
      rw [him]; simp [minkowskiBilin, minkDot]; ring
    have hprod_norm : Integrable (fun q : (Fin m → Momentum) × (Fin m → Momentum) =>
        ‖φ q.1‖ * (‖f q.2‖ * Real.exp (-ε * ∑ k : Fin m, minkowskiBilin (q.2 k) (η k))))
        ((volume : Measure (Fin m → Momentum)).prod μ) :=
      (schwartz_config_integrable φ).norm.mul_prod hint_p
    let G : (Fin m → Momentum) → (Fin m → Momentum) → ℂ := fun x p =>
      φ x * (f p * Complex.exp (I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (p k))
        ((ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig η) k)))
    have hcont_exp : Continuous fun q : (Fin m → Momentum) × (Fin m → Momentum) =>
        Complex.exp (I * ∑ k : Fin m, minkowskiBilinC (ofRealVec (q.2 k))
          ((ofRealConfig q.1 + ((ε : ℂ) * I) • ofRealConfig η) k)) := by
      refine Complex.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun k _ => ?_))
      unfold minkowskiBilinC ofRealConfig ofRealVec
      fun_prop
    have hG_meas : AEStronglyMeasurable (Function.uncurry G)
        ((volume : Measure (Fin m → Momentum)).prod μ) :=
      (φ.continuous.comp continuous_fst).aestronglyMeasurable.mul
        ((hf.1.comp_snd (μ := (volume : Measure (Fin m → Momentum)))).mul hcont_exp.aestronglyMeasurable)
    have hG_int : Integrable (Function.uncurry G) ((volume : Measure (Fin m → Momentum)).prod μ) := by
      refine hprod_norm.mono' hG_meas (ae_of_all _ fun q => ?_)
      dsimp only [Function.uncurry, G]
      rw [exp_real_plus_imag_factor, norm_mul, norm_mul, norm_mul, ← Complex.ofReal_sum,
        mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Real.exp_pos _).le]
    calc (∫ x : Fin m → Momentum,
            φ x * nPointLaplaceWightman m μ f
              (ofRealConfig x + ((ε : ℂ) * I) • ofRealConfig η))
        = ∫ x : Fin m → Momentum, ∫ p : Fin m → Momentum, G x p ∂μ := by
            refine integral_congr_ae (ae_of_all _ fun x => ?_)
            dsimp only; unfold nPointLaplaceWightman; rw [← integral_const_mul]
      _ = ∫ p : Fin m → Momentum, (∫ x : Fin m → Momentum, G x p) ∂μ :=
            MeasureTheory.integral_integral_swap hG_int
      _ = ∫ p : Fin m → Momentum,
            nPointMinkFourierPos m φ p * f p *
              ((Real.exp (-ε * ∑ k : Fin m, minkowskiBilin (p k) (η k)) : ℝ) : ℂ) ∂μ := by
            refine integral_congr_ae (ae_of_all _ fun p => ?_)
            dsimp only
            have hfac : ∀ x : Fin m → Momentum, G x p =
                (φ x * Complex.exp (I * ∑ k : Fin m, (minkowskiBilin (p k) (x k) : ℂ))) *
                  (f p * ((Real.exp (-ε * ∑ k : Fin m, minkowskiBilin (p k) (η k)) : ℝ) : ℂ)) :=
              fun x => by simp only [G, exp_real_plus_imag_factor]; ring
            simp_rw [hfac, integral_mul_const]; unfold nPointMinkFourierPos; ring
  have hlim : Tendsto
      (fun ε : ℝ => ∫ p : Fin m → Momentum,
        nPointMinkFourierPos m φ p * f p *
          ((Real.exp (-ε * ∑ k : Fin m, minkowskiBilin (p k) (η k)) : ℝ) : ℂ) ∂μ)
      (𝓝[>] (0 : ℝ))
      (𝓝 (∫ p : Fin m → Momentum, nPointMinkFourierPos m φ p * f p ∂μ)) := by
    have hint_lim := integrable_nPointMinkFourierPos_mul hμ hf φ
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (bound := fun p => ‖nPointMinkFourierPos m φ p * f p‖) ?_ ?_ hint_lim.norm ?_
    · refine Filter.Eventually.of_forall fun ε => hint_lim.aestronglyMeasurable.mul ?_
      exact (Complex.continuous_ofReal.comp (Real.continuous_exp.comp
        (continuous_const.mul (continuous_finsetSum _ fun k _ => by
          unfold minkowskiBilin minkDot; fun_prop)))).aestronglyMeasurable
    · refine Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => ?_
      filter_upwards [hae_supp] with p hp
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      have hnn : 0 ≤ ∑ k : Fin m, minkowskiBilin (p k) (η k) :=
        Finset.sum_nonneg fun k _ =>
          minkowskiBilin_nonneg_of_mem_closedForwardCone (hp k) (forwardCone_subset_closedForwardCone (hη k))
      exact mul_le_of_le_one_right (norm_nonneg _) (Real.exp_le_one_iff.mpr (by nlinarith))
    · refine ae_of_all _ fun p => ?_
      have hcont : Continuous fun ε : ℝ =>
          nPointMinkFourierPos m φ p * f p *
            ((Real.exp (-ε * ∑ k : Fin m, minkowskiBilin (p k) (η k)) : ℝ) : ℂ) := by fun_prop
      simpa using (hcont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
  exact hlim.congr' (Filter.eventually_of_mem self_mem_nhdsWithin fun ε (hε : 0 < ε) => (hFubini ε hε).symm)

end
end SymmetryPhysics.Spacetime.Wightman
