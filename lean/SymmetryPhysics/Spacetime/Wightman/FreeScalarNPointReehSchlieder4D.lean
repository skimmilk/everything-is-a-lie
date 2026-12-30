/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.FreeScalarNPointReehSchliederNonTriv4D

/-!
# All-`n` Difference-Variable Fourier–Laplace Witness for 4D Free Massive Scalar Reeh–Schlieder

Discharges the difference-variable Fourier–Laplace hypothesis `hfl` of
`ReehSchlieder4D.reeh_schlieder_wightman_cyclicity` unconditionally for **every** `n : ℕ`,
**every** `f : Fin n → TestFn4D`, and **every** state `Ψ : BosonicFockHilbert m` on the full
local 4D free massive scalar field `freeScalarWightmanField hm` (`m > 0`):

1. **Single Wick-Term Fourier–Laplace (`wickTerm_inner_hasConeFL`):** Combines contraction and
   creation integrals into a single `L¹` integral over the product mass shell with forward-cone
   momentum map in `shiftGapConfig a`.
2. **Unconditional All-`n`, All-`Ψ` Fourier–Laplace Representation
   (`freeScalar_nPoint_shiftGap_fourierLaplace`, `freeScalar_nPoint_vac_shiftGap_fourierLaplace`,
   `freeScalar_nPoint_fockDom_shiftGap_fourierLaplace`):** Represents every shifted `n`-point
   matrix element `⟪Ψ, φ(f_0^{a_0}) ⋯ φ(f_{n-1}^{a_{n-1}}) Ω⟫_ℂ` as
   `fourierLaplace n μ g (ofRealConfig (shiftGapConfig a))` with `μ (ClosedForwardConeConfig n)ᶜ = 0`
   and `Integrable g μ`.
3. **Direct Reeh–Schlieder Instantiation & 4-Point Witness
   (`freeScalar_reeh_schlieder_wightman_cyclicity`, `freeScalar_fourPoint_vac_witness`):**
   Unconditionally discharges `hfl` in `ReehSchlieder4D.reeh_schlieder_wightman_cyclicity` and
   bundles the 4-point (`n = 4`) Fourier–Laplace representation with explicit non-vanishing and
   strict shift non-constancy.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix ENNReal InnerProductSpace

noncomputable section

/-! ### Section 1: Single Wick-Term Difference-Variable Fourier–Laplace -/

private lemma scalarOneParticleUnitary_trans_coeFn {m : ℝ} (hm : 0 < m) (b : Momentum)
    (w : Lp ℂ 2 (onShellMeasure m)) :
    scalarOneParticleUnitary hm (poincareTrans b) w =ᵐ[onShellMeasure m]
      fun q => Complex.exp (I * (minkDot (onShellFourMom hm q) b : ℂ)) * w q := by
  filter_upwards [scalarOneParticleUnitary_coeFn hm (poincareTrans b) w] with q hq
  rw [hq, show boostSpatial hm (poincareTrans b).rot⁻¹ q = q by
    change boostSpatial hm (1 : SL2C)⁻¹ q = q; rw [inv_one, boostSpatial_one]; rfl]
  congr 2; rw [minkDot_comm]; rfl

lemma closedForwardCone_tube_sum {ι : Type*} (s : Finset ι) (f : ι → Momentum)
    (hf : ∀ i ∈ s, f i ∈ Spacetime.WightmanTube.ClosedForwardCone) :
    ∑ i ∈ s, f i ∈ Spacetime.WightmanTube.ClosedForwardCone := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨le_rfl, by simp [minkowskiQuad]⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hp := hf a (Finset.mem_insert_self a s)
    have hq := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    exact ⟨add_nonneg hp.1 hq.1, by rw [minkowskiQuad_add]; linarith [hp.2, hq.2, minkowskiBilin_nonneg_of_mem_closedForwardCone hp hq]⟩

lemma minkDot_sub_right' (p a b : Momentum) : minkDot p (a - b) = minkDot p a - minkDot p b := by
  simp only [minkDot, Pi.sub_apply]; ring

lemma minkDot_sum_right {ι : Type*} (s : Finset ι) (p : Momentum) (v : ι → Momentum) :
    minkDot p (∑ i ∈ s, v i) = ∑ i ∈ s, minkDot p (v i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [minkDot]
  | insert a s ha ih => rw [Finset.sum_insert ha, minkDot_add_right, ih, Finset.sum_insert ha]

lemma minkDot_sum_left {ι : Type*} (s : Finset ι) (v : ι → Momentum) (q : Momentum) :
    minkDot (∑ i ∈ s, v i) q = ∑ i ∈ s, minkDot (v i) q := by
  rw [minkDot_comm, minkDot_sum_right]; exact Finset.sum_congr rfl fun _ _ => minkDot_comm _ _

private lemma inner_fockDomEmbed_single (m : ℝ) (Ψ : BosonicFockHilbert m) {r : ℕ}
    (χ : SectorLp (onShellMeasure m) true r) :
    ⟪Ψ, fockDomEmbed m (DFinsupp.single r χ)⟫_ℂ = ⟪(Ψ r).1, χ.1⟫_ℂ := by
  rw [lp.inner_eq_tsum, tsum_eq_single r]
  · simp [fockDomEmbed_apply]
  · intro k hk; simp [fockDomEmbed_apply, DFinsupp.single_eq_of_ne hk]

private lemma wickTerm_inner_hasConeFL {m : ℝ} (hm : 0 < m) {n : ℕ}
    (Ψ : BosonicFockHilbert m) (f : Fin n → TestFn4D)
    (t : List (OrderedPair n) × List (Fin n)) :
    HasConeFL n fun ξ =>
      ⟪Ψ, fockDomEmbed m (wickTermEval hm f (prefixSumConfig ξ) t)⟫_ℂ := by
  set d : ℕ := t.1.length; set r : ℕ := t.2.length
  let pFn : Fin d → OrderedPair n := t.1.get; let cFn : Fin r → Fin n := t.2.get
  let u (i : Fin n) := posShellLp hm (schwartzToFreeTestFn hm (f i))
  let v (i : Fin n) := negShellLp hm (schwartzToFreeTestFn hm (f i))
  let μd := prodMeasure (onShellMeasure m) d; let μr := prodMeasure (onShellMeasure m) r
  let H (e : Fin d) (q : Fin 3 → ℝ) : ℂ := star (v (pFn e).1.1 q) * u (pFn e).1.2 q
  let K (q : Fin r → (Fin 3 → ℝ)) : ℂ :=
    (Real.sqrt (Nat.factorial r : ℝ) : ℂ) * (star ((Ψ r).1 q) * ∏ j : Fin r, u (cFn j) (q j))
  let G : (Fin d → (Fin 3 → ℝ)) × (Fin r → (Fin 3 → ℝ)) → ℂ := fun z => (∏ e : Fin d, H e (z.1 e)) * K z.2
  let P : (Fin d → (Fin 3 → ℝ)) × (Fin r → (Fin 3 → ℝ)) → (Fin n → Momentum) := fun z l =>
    (∑ e : Fin d, if (pFn e).1.1.1 < l.1 ∧ l.1 ≤ (pFn e).1.2.1 then onShellFourMom hm (z.1 e) else 0) +
    (∑ j : Fin r, if l.1 ≤ (cFn j).1 then onShellFourMom hm (z.2 j) else 0)
  have hP_cont : Continuous P := continuous_pi fun l =>
    (continuous_finsetSum _ fun e _ => by
      split_ifs; exact (continuous_onShellFourMom hm).comp ((continuous_apply e).comp continuous_fst); exact continuous_const).add
    (continuous_finsetSum _ fun j _ => by
      split_ifs; exact (continuous_onShellFourMom hm).comp ((continuous_apply j).comp continuous_snd); exact continuous_const)
  have hP_cone : ∀ z, P z ∈ ClosedForwardConeConfig n := fun z l => by
    have h1 := closedForwardCone_tube_sum Finset.univ (fun e : Fin d =>
      if (pFn e).1.1.1 < l.1 ∧ l.1 ≤ (pFn e).1.2.1 then onShellFourMom hm (z.1 e) else 0) fun e _ => by
      split_ifs; exact onShellFourMom_mem_closedForwardCone hm (z.1 e); exact ⟨le_rfl, by simp [minkowskiQuad]⟩
    have h2 := closedForwardCone_tube_sum Finset.univ (fun j : Fin r =>
      if l.1 ≤ (cFn j).1 then onShellFourMom hm (z.2 j) else 0) fun j _ => by
      split_ifs; exact onShellFourMom_mem_closedForwardCone hm (z.2 j); exact ⟨le_rfl, by simp [minkowskiQuad]⟩
    exact ⟨add_nonneg h1.1 h2.1, by rw [minkowskiQuad_add]; linarith [h1.2, h2.2, minkowskiBilin_nonneg_of_mem_closedForwardCone h1 h2]⟩
  have hG_int : Integrable G (μd.prod μr) :=
    (Integrable.fin_nat_prod (μ := fun _ : Fin d => onShellMeasure m) fun e =>
      (Lp.memLp (v (pFn e).1.1)).star.integrable_mul (Lp.memLp (u (pFn e).1.2))).mul_prod
    (((Lp.memLp (Ψ r).1).star.integrable_mul (memLp_fin_prod (onShellMeasure m) fun j => u (cFn j))).const_mul _)
  rcases hasConeFL_of_complex_integral (μd.prod μr) G P hG_int hP_cont.measurable hP_cone with
    ⟨μ, g, hfin, hsupp, hg, hrep⟩
  refine ⟨μ, g, hfin, hsupp, hg, fun ξ => ?_⟩
  rw [← hrep ξ]; dsimp only
  let a : Fin n → Momentum := prefixSumConfig ξ
  have hfactor1 : (t.1.map fun p => ⟪shiftedNeg hm (a p.1.1) (f p.1.1), shiftedPos hm (a p.1.2) (f p.1.2)⟫_ℂ).prod =
      ∫ x : Fin d → (Fin 3 → ℝ), (∏ e : Fin d, H e (x e)) *
        Complex.exp (I * ((∑ e : Fin d, minkDot (onShellFourMom hm (x e)) (a (pFn e).1.2 - a (pFn e).1.1) : ℝ) : ℂ)) ∂μd := by
    have hprod_eq : (t.1.map fun p => ⟪shiftedNeg hm (a p.1.1) (f p.1.1), shiftedPos hm (a p.1.2) (f p.1.2)⟫_ℂ).prod =
        ∏ e : Fin d, ⟪shiftedNeg hm (a (pFn e).1.1) (f (pFn e).1.1), shiftedPos hm (a (pFn e).1.2) (f (pFn e).1.2)⟫_ℂ := by
      conv_lhs => rw [(List.ofFn_get t.1).symm, List.map_ofFn, List.prod_ofFn]
      rfl
    have heach (e : Fin d) :
        ⟪shiftedNeg hm (a (pFn e).1.1) (f (pFn e).1.1), shiftedPos hm (a (pFn e).1.2) (f (pFn e).1.2)⟫_ℂ =
        ∫ q : Fin 3 → ℝ, H e q * Complex.exp (I * (minkDot (onShellFourMom hm q) (a (pFn e).1.2 - a (pFn e).1.1) : ℂ))
          ∂(onShellMeasure m) := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [scalarOneParticleUnitary_trans_coeFn hm (a (pFn e).1.1) (v (pFn e).1.1),
        scalarOneParticleUnitary_trans_coeFn hm (a (pFn e).1.2) (u (pFn e).1.2)] with q h1 h2
      change inner ℂ (shiftedNeg hm (a (pFn e).1.1) (f (pFn e).1.1) q) (shiftedPos hm (a (pFn e).1.2) (f (pFn e).1.2) q) = _
      rw [RCLike.inner_apply, ← Complex.star_def]; dsimp only [shiftedNeg, shiftedPos]
      rw [h1, h2, star_mul, Complex.star_def, ← Complex.exp_conj,
        show (starRingEnd ℂ) (I * (minkDot (onShellFourMom hm q) (a (pFn e).1.1) : ℂ)) =
          -(I * (minkDot (onShellFourMom hm q) (a (pFn e).1.1) : ℂ)) by simp [Complex.conj_I], ← Complex.star_def]
      have hsub : (minkDot (onShellFourMom hm q) (a (pFn e).1.2 - a (pFn e).1.1) : ℂ) =
          (minkDot (onShellFourMom hm q) (a (pFn e).1.2) : ℂ) - (minkDot (onShellFourMom hm q) (a (pFn e).1.1) : ℂ) := by
        rw [minkDot_sub_right']; push_cast; rfl
      calc Complex.exp (I * (minkDot (onShellFourMom hm q) (a (pFn e).1.2) : ℂ)) * u (pFn e).1.2 q *
            (star (v (pFn e).1.1 q) * Complex.exp (-(I * (minkDot (onShellFourMom hm q) (a (pFn e).1.1) : ℂ))))
          = H e q * (Complex.exp (I * (minkDot (onShellFourMom hm q) (a (pFn e).1.2) : ℂ)) *
              Complex.exp (-(I * (minkDot (onShellFourMom hm q) (a (pFn e).1.1) : ℂ)))) := by dsimp only [H]; ring
        _ = H e q * Complex.exp (I * (minkDot (onShellFourMom hm q) (a (pFn e).1.2 - a (pFn e).1.1) : ℂ)) := by
            rw [← Complex.exp_add, hsub, mul_sub]; congr 2
    rw [hprod_eq]; simp_rw [heach]
    rw [← MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin d => onShellMeasure m)
      (f := fun e q => H e q * Complex.exp (I * (minkDot (onShellFourMom hm q) (a (pFn e).1.2 - a (pFn e).1.1) : ℂ)))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only; rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.mul_sum, Complex.ofReal_sum]
  have hfactor2 :
      ⟪Ψ, fockDomEmbed m (createList m (t.2.map fun i => shiftedPos hm (a i) (f i)))⟫_ℂ =
      ∫ q : Fin r → (Fin 3 → ℝ), K q *
        Complex.exp (I * ((∑ j : Fin r, minkDot (onShellFourMom hm (q j)) (a (cFn j)) : ℝ) : ℂ)) ∂μr := by
    have hof : t.2.map (fun i => shiftedPos hm (a i) (f i)) = List.ofFn (fun j : Fin r => shiftedPos hm (a (cFn j)) (f (cFn j))) := by
      conv_lhs => rw [(List.ofFn_get t.2).symm, List.map_ofFn]
      rfl
    rw [hof, createList_ofFn_eq_single, inner_fockDomEmbed_single,
      inner_sector_createSectorProd (onShellMeasure m) (Ψ r), ← integral_const_mul]
    have hae_all : ∀ᵐ q ∂μr, ∀ j : Fin r,
        shiftedPos hm (a (cFn j)) (f (cFn j)) (q j) =
          Complex.exp (I * (minkDot (onShellFourMom hm (q j)) (a (cFn j)) : ℂ)) * u (cFn j) (q j) := by
      rw [ae_all_iff]; intro j
      exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin r => onShellMeasure m) j).ae
        (scalarOneParticleUnitary_trans_coeFn hm (a (cFn j)) (u (cFn j)))
    refine integral_congr_ae (hae_all.mono fun q hq => ?_)
    have hprod : ∏ j : Fin r, shiftedPos hm (a (cFn j)) (f (cFn j)) (q j) =
        (∏ j : Fin r, u (cFn j) (q j)) * Complex.exp (I * ((∑ j : Fin r, minkDot (onShellFourMom hm (q j)) (a (cFn j)) : ℝ) : ℂ)) := by
      rw [Finset.prod_congr rfl fun j _ => hq j, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.mul_sum, mul_comm,
        Complex.ofReal_sum]
    change (Real.sqrt (Nat.factorial r : ℝ) : ℂ) * (star ((Ψ r).1 q) * ∏ j : Fin r, shiftedPos hm (a (cFn j)) (f (cFn j)) (q j)) = _
    rw [hprod]; dsimp only [K]; ring
  have hinner_split :
      ⟪Ψ, fockDomEmbed m (wickTermEval hm f a t)⟫_ℂ =
        (t.1.map fun p => ⟪shiftedNeg hm (a p.1.1) (f p.1.1), shiftedPos hm (a p.1.2) (f p.1.2)⟫_ℂ).prod *
          ⟪Ψ, fockDomEmbed m (createList m (t.2.map fun i => shiftedPos hm (a i) (f i)))⟫_ℂ := by
    unfold wickTermEval; rw [map_smul, inner_smul_right]
  change ⟪Ψ, fockDomEmbed m (wickTermEval hm f a t)⟫_ℂ = _
  rw [hinner_split, hfactor1, hfactor2, ← MeasureTheory.integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only [G]
  have hphase :
      Complex.exp (I * ((∑ e : Fin d, minkDot (onShellFourMom hm (z.1 e)) (a (pFn e).1.2 - a (pFn e).1.1) : ℝ) : ℂ)) *
        Complex.exp (I * ((∑ j : Fin r, minkDot (onShellFourMom hm (z.2 j)) (a (cFn j)) : ℝ) : ℂ)) =
      flKernel (P z) ξ := by
    rw [flKernel_eq_exp_minkDot, ← Complex.exp_add, ← mul_add]; congr 2; norm_cast
    have hs1 : ∑ e : Fin d, minkDot (onShellFourMom hm (z.1 e)) (a (pFn e).1.2 - a (pFn e).1.1) =
        ∑ l : Fin n, minkDot (∑ e : Fin d, if (pFn e).1.1.1 < l.1 ∧ l.1 ≤ (pFn e).1.2.1 then onShellFourMom hm (z.1 e) else 0) (ξ l) := by
      calc ∑ e : Fin d, minkDot (onShellFourMom hm (z.1 e)) (a (pFn e).1.2 - a (pFn e).1.1)
          = ∑ e : Fin d, ∑ l : Fin n, minkDot (onShellFourMom hm (z.1 e)) (if (pFn e).1.1.1 < l.1 ∧ l.1 ≤ (pFn e).1.2.1 then ξ l else 0) :=
            Finset.sum_congr rfl fun e _ => by rw [prefixSumConfig_sub ξ (pFn e).2, minkDot_sum_right]
        _ = ∑ l : Fin n, ∑ e : Fin d, minkDot (if (pFn e).1.1.1 < l.1 ∧ l.1 ≤ (pFn e).1.2.1 then onShellFourMom hm (z.1 e) else 0) (ξ l) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun e _ => by split_ifs <;> simp [minkDot]
        _ = _ := Finset.sum_congr rfl fun l _ => (minkDot_sum_left _ _ _).symm
    have hs2 : ∑ j : Fin r, minkDot (onShellFourMom hm (z.2 j)) (a (cFn j)) =
        ∑ l : Fin n, minkDot (∑ j : Fin r, if l.1 ≤ (cFn j).1 then onShellFourMom hm (z.2 j) else 0) (ξ l) := by
      calc ∑ j : Fin r, minkDot (onShellFourMom hm (z.2 j)) (a (cFn j))
          = ∑ j : Fin r, ∑ l : Fin n, minkDot (onShellFourMom hm (z.2 j)) (if l.1 ≤ (cFn j).1 then ξ l else 0) :=
            Finset.sum_congr rfl fun j _ => by dsimp only [a, prefixSumConfig]; rw [minkDot_sum_right]
        _ = ∑ l : Fin n, ∑ j : Fin r, minkDot (if l.1 ≤ (cFn j).1 then onShellFourMom hm (z.2 j) else 0) (ξ l) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [minkDot]
        _ = _ := Finset.sum_congr rfl fun l _ => (minkDot_sum_left _ _ _).symm
    rw [hs1, hs2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => (minkDot_add_left _ _ _).symm
  rw [← hphase]; ring

/-! ### Section 2: Headline All-`n` Difference-Variable Fourier–Laplace & Reeh–Schlieder Theorems -/

/-- **Unconditional All-`n`, All-`Ψ` Difference-Variable Fourier–Laplace Representation:**
For the full local 4D free massive scalar field `freeScalarWightmanField hm` (`m > 0`),
**every** Hilbert-space state `Ψ : BosonicFockHilbert m`, **every** `n : ℕ`, **every**
`α : Fin n → Fin 1`, and **every** `f : Fin n → TestFn4D` admit a Borel measure `μ` supported on
`ClosedForwardConeConfig n` and `g ∈ L¹(μ)` such that
`⟪Ψ, φ(f_0^{a_0}) ⋯ φ(f_{n-1}^{a_{n-1}}) Ω⟫_ℂ = fourierLaplace n μ g (ofRealConfig (shiftGapConfig a))`
for all spacetime shifts `a : Fin n → Momentum`. -/
theorem freeScalar_nPoint_shiftGap_fourierLaplace {m : ℝ} (hm : 0 < m)
    (Ψ : BosonicFockHilbert m) (n : ℕ) (α : Fin n → Fin 1) (f : Fin n → TestFn4D) :
    ∃ (μ : Measure (Fin n → Momentum)) (g : (Fin n → Momentum) → ℂ),
      μ (ClosedForwardConeConfig n)ᶜ = 0 ∧ Integrable g μ ∧
      ∀ a : Fin n → Momentum,
        ⟪Ψ, ((List.ofFn fun k => (α k, poincareTestAct (poincareTrans (a k)) (f k))).foldr
          (fun p u => (freeScalarWightmanField hm).field p.1 p.2 u)
          ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ :
          (freeScalarWightmanField hm).domain).1⟫_ℂ =
        fourierLaplace n μ g (ofRealConfig (shiftGapConfig a)) := by
  have hsum := hasConeFL_list_sum (wickTerms n)
    (fun t ξ => ⟪Ψ, fockDomEmbed m (wickTermEval hm f (prefixSumConfig ξ) t)⟫_ℂ)
    fun t _ => wickTerm_inner_hasConeFL hm Ψ f t
  rcases hsum with ⟨μ, g, _, hsupp, hg, hrep⟩
  refine ⟨μ, g, hsupp, hg, fun a => ?_⟩
  have hmap : (List.ofFn fun k : Fin n => (α k, poincareTestAct (poincareTrans (a k)) (f k))).map Prod.snd =
      List.ofFn fun k : Fin n => poincareTestAct (poincareTrans (a k)) (f k) := by
    rw [List.map_ofFn]; rfl
  have hcoe : (((List.ofFn fun k => (α k, poincareTestAct (poincareTrans (a k)) (f k))).foldr
      (fun p u => (freeScalarWightmanField hm).field p.1 p.2 u)
      ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ :
      (freeScalarWightmanField hm).domain) : BosonicFockHilbert m) =
      fockDomEmbed m (((wickTerms n).map (wickTermEval hm f a)).sum) := by
    change (((List.ofFn fun k => (α k, poincareTestAct (poincareTrans (a k)) (f k))).foldr
      (fun p u => (freeScalarWightmanField hm).field p.1 p.2 u)
      ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ : bosonicFockDomain m) :
      BosonicFockHilbert m) = _
    rw [wightman_foldr_eq_domainOp hm, hmap, domain_coe_eq m, freeScalarDomainOp_foldr_wick_expansion hm n f a]
  rw [hcoe, linearMap_list_sum (fockDomEmbed m)]
  have hinner_sum : ∀ l : List (BosonicFockHilbert m), ⟪Ψ, l.sum⟫_ℂ = (l.map fun v => ⟪Ψ, v⟫_ℂ).sum := fun l => by
    induction l with
    | nil => simp
    | cons v vs ih => simp [inner_add_right, ih]
  rw [hinner_sum, List.map_map, List.map_map]
  simpa only [Function.comp_def, prefixSumConfig_shiftGap a] using hrep (shiftGapConfig a)

/-- **All-`n` Vacuum Difference-Variable Fourier–Laplace Representation:**
Specialization of `freeScalar_nPoint_shiftGap_fourierLaplace` to `Ψ = Ω`. -/
theorem freeScalar_nPoint_vac_shiftGap_fourierLaplace {m : ℝ} (hm : 0 < m)
    (n : ℕ) (f : Fin n → TestFn4D) :
    ∃ (μ : Measure (Fin n → Momentum)) (g : (Fin n → Momentum) → ℂ),
      μ (ClosedForwardConeConfig n)ᶜ = 0 ∧ Integrable g μ ∧
      ∀ a : Fin n → Momentum,
        ⟪(freeScalarWightmanField hm).Ω,
          ((List.ofFn fun k : Fin n => ((0 : Fin 1), poincareTestAct (poincareTrans (a k)) (f k))).foldr
            (fun p u => (freeScalarWightmanField hm).field p.1 p.2 u)
            ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ :
            (freeScalarWightmanField hm).domain).1⟫_ℂ =
        fourierLaplace n μ g (ofRealConfig (shiftGapConfig a)) :=
  freeScalar_nPoint_shiftGap_fourierLaplace hm (freeScalarWightmanField hm).Ω n (fun _ => 0) f

/-- **All-`n` Finite-Particle Fock-Domain Difference-Variable Fourier–Laplace Representation:**
Specialization of `freeScalar_nPoint_shiftGap_fourierLaplace` to any `Ψ : bosonicFockDomain m`. -/
theorem freeScalar_nPoint_fockDom_shiftGap_fourierLaplace {m : ℝ} (hm : 0 < m)
    (Ψ : bosonicFockDomain m) (n : ℕ) (f : Fin n → TestFn4D) :
    ∃ (μ : Measure (Fin n → Momentum)) (g : (Fin n → Momentum) → ℂ),
      μ (ClosedForwardConeConfig n)ᶜ = 0 ∧ Integrable g μ ∧
      ∀ a : Fin n → Momentum,
        ⟪(Ψ : BosonicFockHilbert m),
          ((List.ofFn fun k : Fin n => ((0 : Fin 1), poincareTestAct (poincareTrans (a k)) (f k))).foldr
            (fun p u => (freeScalarWightmanField hm).field p.1 p.2 u)
            ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ :
            (freeScalarWightmanField hm).domain).1⟫_ℂ =
        fourierLaplace n μ g (ofRealConfig (shiftGapConfig a)) :=
  freeScalar_nPoint_shiftGap_fourierLaplace hm Ψ.1 n (fun _ => 0) f

/-- **Direct Instantiation of `ReehSchlieder4D.reeh_schlieder_wightman_cyclicity` on
`freeScalarWightmanField hm`:** The `hfl` hypothesis is completely discharged unconditionally. -/
theorem freeScalar_reeh_schlieder_wightman_cyclicity {m : ℝ} (hm : 0 < m) {𝒪 : Set Momentum}
    (hglob_dense : Dense (Submodule.span ℂ
      { v : BosonicFockHilbert m | ∃ (n : ℕ) (α : Fin n → Fin 1) (f : Fin n → TestFn4D) (a : Fin n → Momentum),
        (∀ k, Function.support (f k) ⊆ 𝒪) ∧
        (∃ ε > 0, ∀ k, ∀ b : Momentum, ‖b‖ < ε → Function.support (poincareTestAct (poincareTrans b) (f k)) ⊆ 𝒪) ∧
        v = ((List.ofFn fun k => (α k, poincareTestAct (poincareTrans (a k)) (f k))).foldr
          (fun p u => (freeScalarWightmanField hm).field p.1 p.2 u)
          ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ :
          (freeScalarWightmanField hm).domain).1 } : Set (BosonicFockHilbert m))) :
    Dense (Submodule.span ℂ (localFieldMonomials (freeScalarWightmanField hm) 𝒪) : Set (BosonicFockHilbert m)) :=
  reeh_schlieder_wightman_cyclicity (freeScalarWightmanField hm)
    (fun Ψ n α f _ => freeScalar_nPoint_shiftGap_fourierLaplace hm Ψ n α f) hglob_dense

/-- **Non-Vacuous 4-Point (`n = 4`) Vacuum Difference-Variable Witness:**
Combines the 4-point difference-variable Fourier–Laplace representation with explicit non-vanishing
and strict non-constancy in the spacetime shift `a : Fin 4 → Momentum`. -/
theorem freeScalar_fourPoint_vac_witness {m : ℝ} (hm : 0 < m) :
    (∀ f : Fin 4 → TestFn4D,
      ∃ (μ : Measure (Fin 4 → Momentum)) (g : (Fin 4 → Momentum) → ℂ),
        μ (ClosedForwardConeConfig 4)ᶜ = 0 ∧ Integrable g μ ∧
        ∀ a : Fin 4 → Momentum,
          ⟪(freeScalarWightmanField hm).Ω,
            ((List.ofFn fun k : Fin 4 => ((0 : Fin 1), poincareTestAct (poincareTrans (a k)) (f k))).foldr
              (fun p u => (freeScalarWightmanField hm).field p.1 p.2 u)
              ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ :
              (freeScalarWightmanField hm).domain).1⟫_ℂ =
          fourierLaplace 4 μ g (ofRealConfig (shiftGapConfig a))) ∧
    (∃ (f : Fin 4 → TestFn4D) (a : Fin 4 → Momentum),
      ⟪(freeScalarWightmanField hm).Ω,
        ((List.ofFn fun k : Fin 4 => ((0 : Fin 1), poincareTestAct (poincareTrans (0 : Momentum)) (f k))).foldr
          (fun p u => (freeScalarWightmanField hm).field p.1 p.2 u)
          ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ :
          (freeScalarWightmanField hm).domain).1⟫_ℂ ≠ 0 ∧
      ⟪(freeScalarWightmanField hm).Ω,
        ((List.ofFn fun k : Fin 4 => ((0 : Fin 1), poincareTestAct (poincareTrans (a k)) (f k))).foldr
          (fun p u => (freeScalarWightmanField hm).field p.1 p.2 u)
          ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ :
          (freeScalarWightmanField hm).domain).1⟫_ℂ ≠
      ⟪(freeScalarWightmanField hm).Ω,
        ((List.ofFn fun k : Fin 4 => ((0 : Fin 1), poincareTestAct (poincareTrans (0 : Momentum)) (f k))).foldr
          (fun p u => (freeScalarWightmanField hm).field p.1 p.2 u)
          ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ :
          (freeScalarWightmanField hm).domain).1⟫_ℂ) :=
  ⟨freeScalar_nPoint_vac_shiftGap_fourierLaplace hm 4,
    freeScalar_evenPoint_vac_nonconstant hm (k := 2) (by decide)⟩

end
end SymmetryPhysics.Spacetime.Wightman
