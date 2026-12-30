/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.FreeDiracReehSchliederBase4D

/-!
# Unconditional All-`n` Difference-Variable Fourier–Laplace Representation for 4D Free Massive Dirac

Establishes the unconditional all-`n`, all-`Ψ` difference-variable Fourier–Laplace representation
for arbitrary mixed `ψ` / `ψ†` Borchers words on the 4D free massive Dirac Wightman field
`freeDiracWightmanField hm` (`m > 0`) on `FermionicFockHilbert m`:

1. **Single Fermionic Wick-Term Fourier–Laplace (`fermiWickTerm_inner_hasConeFL`):**
   Combines time-ordered contraction integrals and antisymmetric creation integrals into a single
   `L¹` integral over the product Dirac mode space with forward-cone momentum map in
   `shiftGapConfig a`.
2. **Unconditional All-`n`, All-`Ψ` Mixed-Word Representation
   (`freeDirac_nPoint_shiftGap_fourierLaplace`):**
   Represents every shifted mixed-word matrix element
   `⟪Ψ, evalWord (freeDiracWightmanField hm) w_a⟫_ℂ` as
   `fourierLaplace n μ g (ofRealConfig (shiftGapConfig a))` with `μ (ClosedForwardConeConfig n)ᶜ = 0`
   and `Integrable g μ`.
3. **Local `*-Algebra` Monomials & General Reeh–Schlieder Cyclicity
   (`localStarFieldMonomials`, `reeh_schlieder_star_wightman_cyclicity`,
   `freeDirac_reeh_schlieder_star_wightman_cyclicity`):**
   Proves local `*-algebra` Reeh–Schlieder cyclicity from mixed-word `hfl` and `hglob_dense`,
   and discharges `hfl` unconditionally on `freeDiracWightmanField hm`.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix ENNReal InnerProductSpace

noncomputable section

/-! ### Section 1: Single Fermionic Wick-Term Difference-Variable Fourier–Laplace -/

private lemma inner_fermionicDomEmbed_single (m : ℝ) (Ψ : FermionicFockHilbert m) {r : ℕ}
    (χ : SectorLp (diracModeMeasure m) false r) :
    ⟪Ψ, fermionicDomEmbed m (DFinsupp.single r χ)⟫_ℂ = ⟪(Ψ r).1, χ.1⟫_ℂ := by
  rw [lp.inner_eq_tsum, tsum_eq_single r]
  · simp [fermionicDomEmbed_apply]
  · intro k hk; simp [fermionicDomEmbed_apply, DFinsupp.single_eq_of_ne hk]

private lemma fermiWickTerm_inner_hasConeFL {m : ℝ} (hm : 0 < m) {n : ℕ}
    (Ψ : FermionicFockHilbert m) (b : Fin n → Bool) (α : Fin n → Fin 4)
    (f : Fin n → TestFn4D) (t : FermiWickTerm n) :
    HasConeFL n fun ξ =>
      ⟪Ψ, fermionicDomEmbed m (fermiWickTermEval hm b α f (prefixSumConfig ξ) t)⟫_ℂ := by
  set d : ℕ := t.2.1.length; set r : ℕ := t.2.2.length
  let pFn : Fin d → OrderedPair n := t.2.1.get; let cFn : Fin r → Fin n := t.2.2.get
  let u (i : Fin n) := diracCreateMode hm (b i) (α i) (f i)
  let v (i : Fin n) := diracAnnihilMode hm (b i) (α i) (f i)
  let μd := prodMeasure (diracModeMeasure m) d; let μr := prodMeasure (diracModeMeasure m) r
  let H (e : Fin d) (x : DiracModeIdx) : ℂ := star (v (pFn e).1.1 x) * u (pFn e).1.2 x
  let K (x : Fin r → DiracModeIdx) : ℂ :=
    t.1 * (Real.sqrt (Nat.factorial r : ℝ) : ℂ) * (star ((Ψ r).1 x) * ∏ j : Fin r, u (cFn j) (x j))
  let G : (Fin d → DiracModeIdx) × (Fin r → DiracModeIdx) → ℂ := fun z => (∏ e : Fin d, H e (z.1 e)) * K z.2
  let P : (Fin d → DiracModeIdx) × (Fin r → DiracModeIdx) → (Fin n → Momentum) := fun z l =>
    (∑ e : Fin d, if (pFn e).1.1.1 < l.1 ∧ l.1 ≤ (pFn e).1.2.1 then onShellFourMom hm (z.1 e).2.2 else 0) +
    (∑ j : Fin r, if l.1 ≤ (cFn j).1 then onShellFourMom hm (z.2 j).2.2 else 0)
  have hP_meas : Measurable P := measurable_pi_lambda _ fun l =>
    (Finset.measurable_sum _ fun e _ => by
      split_ifs
      · exact (continuous_onShellFourMom hm).measurable.comp
          (measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply e).comp measurable_fst)))
      · exact measurable_const).add
    (Finset.measurable_sum _ fun j _ => by
      split_ifs
      · exact (continuous_onShellFourMom hm).measurable.comp
          (measurable_snd.comp (measurable_snd.comp ((measurable_pi_apply j).comp measurable_snd)))
      · exact measurable_const)
  have hP_cone : ∀ z, P z ∈ ClosedForwardConeConfig n := fun z l => by
    have h1 := closedForwardCone_tube_sum Finset.univ (fun e : Fin d =>
      if (pFn e).1.1.1 < l.1 ∧ l.1 ≤ (pFn e).1.2.1 then onShellFourMom hm (z.1 e).2.2 else 0) fun e _ => by
      split_ifs; exact onShellFourMom_mem_closedForwardCone hm (z.1 e).2.2; exact ⟨le_rfl, by simp [minkowskiQuad]⟩
    have h2 := closedForwardCone_tube_sum Finset.univ (fun j : Fin r =>
      if l.1 ≤ (cFn j).1 then onShellFourMom hm (z.2 j).2.2 else 0) fun j _ => by
      split_ifs; exact onShellFourMom_mem_closedForwardCone hm (z.2 j).2.2; exact ⟨le_rfl, by simp [minkowskiQuad]⟩
    exact ⟨add_nonneg h1.1 h2.1, by rw [minkowskiQuad_add]; linarith [h1.2, h2.2, minkowskiBilin_nonneg_of_mem_closedForwardCone h1 h2]⟩
  have hG_int : Integrable G (μd.prod μr) :=
    (Integrable.fin_nat_prod (μ := fun _ : Fin d => diracModeMeasure m) fun e =>
      (Lp.memLp (v (pFn e).1.1)).star.integrable_mul (Lp.memLp (u (pFn e).1.2))).mul_prod
    (((Lp.memLp (Ψ r).1).star.integrable_mul (memLp_fin_prod (diracModeMeasure m) fun j => u (cFn j))).const_mul _)
  rcases hasConeFL_of_complex_integral (μd.prod μr) G P hG_int hP_meas hP_cone with
    ⟨μ, g, hfin, hsupp, hg, hrep⟩
  refine ⟨μ, g, hfin, hsupp, hg, fun ξ => ?_⟩
  rw [← hrep ξ]; dsimp only
  let a : Fin n → Momentum := prefixSumConfig ξ
  have hfactor1 :
      (t.2.1.map fun p =>
        ⟪diracShiftedAnnihil hm (b p.1.1) (α p.1.1) (a p.1.1) (f p.1.1),
         diracShiftedCreate hm (b p.1.2) (α p.1.2) (a p.1.2) (f p.1.2)⟫_ℂ).prod =
      ∫ x : Fin d → DiracModeIdx, (∏ e : Fin d, H e (x e)) *
        Complex.exp (I * ((∑ e : Fin d, minkDot (onShellFourMom hm (x e).2.2) (a (pFn e).1.2 - a (pFn e).1.1) : ℝ) : ℂ)) ∂μd := by
    have hprod_eq :
        (t.2.1.map fun p =>
          ⟪diracShiftedAnnihil hm (b p.1.1) (α p.1.1) (a p.1.1) (f p.1.1),
           diracShiftedCreate hm (b p.1.2) (α p.1.2) (a p.1.2) (f p.1.2)⟫_ℂ).prod =
        ∏ e : Fin d,
          ⟪diracShiftedAnnihil hm (b (pFn e).1.1) (α (pFn e).1.1) (a (pFn e).1.1) (f (pFn e).1.1),
           diracShiftedCreate hm (b (pFn e).1.2) (α (pFn e).1.2) (a (pFn e).1.2) (f (pFn e).1.2)⟫_ℂ := by
      conv_lhs => rw [(List.ofFn_get t.2.1).symm, List.map_ofFn, List.prod_ofFn]
      rfl
    have heach (e : Fin d) :
        ⟪diracShiftedAnnihil hm (b (pFn e).1.1) (α (pFn e).1.1) (a (pFn e).1.1) (f (pFn e).1.1),
         diracShiftedCreate hm (b (pFn e).1.2) (α (pFn e).1.2) (a (pFn e).1.2) (f (pFn e).1.2)⟫_ℂ =
        ∫ x : DiracModeIdx, H e x * Complex.exp (I * (minkDot (onShellFourMom hm x.2.2) (a (pFn e).1.2 - a (pFn e).1.1) : ℂ))
          ∂(diracModeMeasure m) := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [diracOneParticleUnitary_trans_coeFn hm (a (pFn e).1.1) (v (pFn e).1.1),
        diracOneParticleUnitary_trans_coeFn hm (a (pFn e).1.2) (u (pFn e).1.2)] with x h1 h2
      change inner ℂ (diracShiftedAnnihil hm _ _ _ _ x) (diracShiftedCreate hm _ _ _ _ x) = _
      rw [RCLike.inner_apply, ← Complex.star_def]; dsimp only [diracShiftedAnnihil, diracShiftedCreate]
      rw [h1, h2, star_mul, Complex.star_def, ← Complex.exp_conj,
        show (starRingEnd ℂ) (I * (minkDot (onShellFourMom hm x.2.2) (a (pFn e).1.1) : ℂ)) =
          -(I * (minkDot (onShellFourMom hm x.2.2) (a (pFn e).1.1) : ℂ)) by simp [Complex.conj_I], ← Complex.star_def]
      have hsub : (minkDot (onShellFourMom hm x.2.2) (a (pFn e).1.2 - a (pFn e).1.1) : ℂ) =
          (minkDot (onShellFourMom hm x.2.2) (a (pFn e).1.2) : ℂ) - (minkDot (onShellFourMom hm x.2.2) (a (pFn e).1.1) : ℂ) := by
        rw [minkDot_sub_right']; push_cast; rfl
      calc Complex.exp (I * (minkDot (onShellFourMom hm x.2.2) (a (pFn e).1.2) : ℂ)) * u (pFn e).1.2 x *
            (star (v (pFn e).1.1 x) * Complex.exp (-(I * (minkDot (onShellFourMom hm x.2.2) (a (pFn e).1.1) : ℂ))))
          = H e x * (Complex.exp (I * (minkDot (onShellFourMom hm x.2.2) (a (pFn e).1.2) : ℂ)) *
              Complex.exp (-(I * (minkDot (onShellFourMom hm x.2.2) (a (pFn e).1.1) : ℂ)))) := by dsimp only [H]; ring
        _ = H e x * Complex.exp (I * (minkDot (onShellFourMom hm x.2.2) (a (pFn e).1.2 - a (pFn e).1.1) : ℂ)) := by
            rw [← Complex.exp_add, hsub, mul_sub]; congr 2
    rw [hprod_eq]; simp_rw [heach]
    rw [← MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : Fin d => diracModeMeasure m)
      (f := fun e x => H e x * Complex.exp (I * (minkDot (onShellFourMom hm x.2.2) (a (pFn e).1.2 - a (pFn e).1.1) : ℂ)))]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only; rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.mul_sum, Complex.ofReal_sum]
  have hfactor2 :
      t.1 * ⟪Ψ, fermionicDomEmbed m (fermiCreateList m (t.2.2.map fun i => diracShiftedCreate hm (b i) (α i) (a i) (f i)))⟫_ℂ =
      ∫ x : Fin r → DiracModeIdx, K x *
        Complex.exp (I * ((∑ j : Fin r, minkDot (onShellFourMom hm (x j).2.2) (a (cFn j)) : ℝ) : ℂ)) ∂μr := by
    have hof : t.2.2.map (fun i => diracShiftedCreate hm (b i) (α i) (a i) (f i)) =
        List.ofFn (fun j : Fin r => diracShiftedCreate hm (b (cFn j)) (α (cFn j)) (a (cFn j)) (f (cFn j))) := by
      conv_lhs => rw [(List.ofFn_get t.2.2).symm, List.map_ofFn]
      rfl
    rw [hof, fermiCreateList_ofFn_eq_single, inner_fermionicDomEmbed_single,
      inner_sector_createSectorProdFermi (diracModeMeasure m) (Ψ r), ← mul_assoc, ← integral_const_mul]
    have hae_all : ∀ᵐ x ∂μr, ∀ j : Fin r,
        diracShiftedCreate hm (b (cFn j)) (α (cFn j)) (a (cFn j)) (f (cFn j)) (x j) =
          Complex.exp (I * (minkDot (onShellFourMom hm (x j).2.2) (a (cFn j)) : ℂ)) * u (cFn j) (x j) := by
      rw [ae_all_iff]; intro j
      exact (Measure.quasiMeasurePreserving_eval (fun _ : Fin r => diracModeMeasure m) j).ae
        (diracOneParticleUnitary_trans_coeFn hm (a (cFn j)) (u (cFn j)))
    refine integral_congr_ae (hae_all.mono fun x hx => ?_)
    have hprod : ∏ j : Fin r, diracShiftedCreate hm (b (cFn j)) (α (cFn j)) (a (cFn j)) (f (cFn j)) (x j) =
        (∏ j : Fin r, u (cFn j) (x j)) *
          Complex.exp (I * ((∑ j : Fin r, minkDot (onShellFourMom hm (x j).2.2) (a (cFn j)) : ℝ) : ℂ)) := by
      rw [Finset.prod_congr rfl fun j _ => hx j, Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.mul_sum,
        mul_comm, Complex.ofReal_sum]
    change t.1 * (Real.sqrt (Nat.factorial r : ℝ) : ℂ) *
        (star ((Ψ r).1 x) * ∏ j : Fin r, diracShiftedCreate hm (b (cFn j)) (α (cFn j)) (a (cFn j)) (f (cFn j)) (x j)) = _
    rw [hprod]; dsimp only [K]; ring
  have hinner_split :
      ⟪Ψ, fermionicDomEmbed m (fermiWickTermEval hm b α f a t)⟫_ℂ =
        (t.2.1.map fun p =>
          ⟪diracShiftedAnnihil hm (b p.1.1) (α p.1.1) (a p.1.1) (f p.1.1),
           diracShiftedCreate hm (b p.1.2) (α p.1.2) (a p.1.2) (f p.1.2)⟫_ℂ).prod *
          (t.1 * ⟪Ψ, fermionicDomEmbed m (fermiCreateList m (t.2.2.map fun i => diracShiftedCreate hm (b i) (α i) (a i) (f i)))⟫_ℂ) := by
    unfold fermiWickTermEval; rw [map_smul, inner_smul_right]; ring
  change ⟪Ψ, fermionicDomEmbed m (fermiWickTermEval hm b α f a t)⟫_ℂ = _
  rw [hinner_split, hfactor1, hfactor2, ← MeasureTheory.integral_prod_mul]
  refine integral_congr_ae (ae_of_all _ fun z => ?_)
  dsimp only [G]
  have hphase :
      Complex.exp (I * ((∑ e : Fin d, minkDot (onShellFourMom hm (z.1 e).2.2) (a (pFn e).1.2 - a (pFn e).1.1) : ℝ) : ℂ)) *
        Complex.exp (I * ((∑ j : Fin r, minkDot (onShellFourMom hm (z.2 j).2.2) (a (cFn j)) : ℝ) : ℂ)) =
      flKernel (P z) ξ := by
    rw [flKernel_eq_exp_minkDot, ← Complex.exp_add, ← mul_add]; congr 2; norm_cast
    have hs1 : ∑ e : Fin d, minkDot (onShellFourMom hm (z.1 e).2.2) (a (pFn e).1.2 - a (pFn e).1.1) =
        ∑ l : Fin n, minkDot (∑ e : Fin d, if (pFn e).1.1.1 < l.1 ∧ l.1 ≤ (pFn e).1.2.1 then onShellFourMom hm (z.1 e).2.2 else 0) (ξ l) := by
      calc ∑ e : Fin d, minkDot (onShellFourMom hm (z.1 e).2.2) (a (pFn e).1.2 - a (pFn e).1.1)
          = ∑ e : Fin d, ∑ l : Fin n, minkDot (onShellFourMom hm (z.1 e).2.2) (if (pFn e).1.1.1 < l.1 ∧ l.1 ≤ (pFn e).1.2.1 then ξ l else 0) :=
            Finset.sum_congr rfl fun e _ => by rw [prefixSumConfig_sub ξ (pFn e).2, minkDot_sum_right]
        _ = ∑ l : Fin n, ∑ e : Fin d, minkDot (if (pFn e).1.1.1 < l.1 ∧ l.1 ≤ (pFn e).1.2.1 then onShellFourMom hm (z.1 e).2.2 else 0) (ξ l) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun e _ => by split_ifs <;> simp [minkDot]
        _ = _ := Finset.sum_congr rfl fun l _ => (minkDot_sum_left _ _ _).symm
    have hs2 : ∑ j : Fin r, minkDot (onShellFourMom hm (z.2 j).2.2) (a (cFn j)) =
        ∑ l : Fin n, minkDot (∑ j : Fin r, if l.1 ≤ (cFn j).1 then onShellFourMom hm (z.2 j).2.2 else 0) (ξ l) := by
      calc ∑ j : Fin r, minkDot (onShellFourMom hm (z.2 j).2.2) (a (cFn j))
          = ∑ j : Fin r, ∑ l : Fin n, minkDot (onShellFourMom hm (z.2 j).2.2) (if l.1 ≤ (cFn j).1 then ξ l else 0) :=
            Finset.sum_congr rfl fun j _ => by dsimp only [a, prefixSumConfig]; rw [minkDot_sum_right]
        _ = ∑ l : Fin n, ∑ j : Fin r, minkDot (if l.1 ≤ (cFn j).1 then onShellFourMom hm (z.2 j).2.2 else 0) (ξ l) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [minkDot]
        _ = _ := Finset.sum_congr rfl fun l _ => (minkDot_sum_left _ _ _).symm
    rw [hs1, hs2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun l _ => (minkDot_add_left _ _ _).symm
  rw [← hphase]; ring

/-! ### Section 2: Unconditional All-`n`, All-`Ψ` Dirac Fourier–Laplace & Star-Algebra Cyclicity -/

/-- **Unconditional All-`n`, All-`Ψ` Difference-Variable Fourier–Laplace Representation (4D Free Massive Dirac):**
For `freeDiracWightmanField hm` (`m > 0`), **every** Hilbert-space state `Ψ : FermionicFockHilbert m`,
**every** `n : ℕ`, **every** mixed `ψ`/`ψ†` word pattern `b : Fin n → Bool`, **every** spinor tuple
`α : Fin n → Fin 4`, and **every** `f : Fin n → TestFn4D` possess a Borel measure `μ` supported on
`ClosedForwardConeConfig n` and `g ∈ L¹(μ)` such that
`⟪Ψ, evalWord (freeDiracWightmanField hm) w_a⟫_ℂ = fourierLaplace n μ g (ofRealConfig (shiftGapConfig a))`
for all spacetime shifts `a : Fin n → Momentum`. -/
theorem freeDirac_nPoint_shiftGap_fourierLaplace {m : ℝ} (hm : 0 < m)
    (Ψ : FermionicFockHilbert m) (n : ℕ) (b : Fin n → Bool) (α : Fin n → Fin 4) (f : Fin n → TestFn4D) :
    ∃ (μ : Measure (Fin n → Momentum)) (g : (Fin n → Momentum) → ℂ),
      μ (ClosedForwardConeConfig n)ᶜ = 0 ∧ Integrable g μ ∧
      ∀ a : Fin n → Momentum,
        ⟪Ψ, (evalWord (freeDiracWightmanField hm)
          (List.ofFn fun k => (b k, α k, poincareTestAct (poincareTrans (a k)) (f k))) :
          FermionicFockHilbert m)⟫_ℂ =
        fourierLaplace n μ g (ofRealConfig (shiftGapConfig a)) := by
  have hsum := hasConeFL_list_sum (fermiWickTerms n)
    (fun t ξ => ⟪Ψ, fermionicDomEmbed m (fermiWickTermEval hm b α f (prefixSumConfig ξ) t)⟫_ℂ)
    fun t _ => fermiWickTerm_inner_hasConeFL hm Ψ b α f t
  rcases hsum with ⟨μ, g, _, hsupp, hg, hrep⟩
  refine ⟨μ, g, hsupp, hg, fun a => ?_⟩
  have hcoe : (evalWord (freeDiracWightmanField hm)
      (List.ofFn fun k => (b k, α k, poincareTestAct (poincareTrans (a k)) (f k))) :
      FermionicFockHilbert m) =
      fermionicDomEmbed m (((fermiWickTerms n).map (fermiWickTermEval hm b α f a)).sum) :=
    (fermionicFockDomain_coe_eq m _).trans
      (congr_arg (fermionicDomEmbed m) (freeDirac_evalWord_wick_expansion hm n b α f a))
  rw [hcoe, linearMap_list_sum (fermionicDomEmbed m)]
  have hinner_sum : ∀ l : List (FermionicFockHilbert m), ⟪Ψ, l.sum⟫_ℂ = (l.map fun v => ⟪Ψ, v⟫_ℂ).sum := fun l => by
    induction l with
    | nil => simp
    | cons v vs ih => simp [inner_add_right, ih]
  rw [hinner_sum, List.map_map, List.map_map]
  simpa only [Function.comp_def, prefixSumConfig_shiftGap a] using hrep (shiftGapConfig a)

/-- Local `*-algebra` field polynomial set `𝒜*(𝒪) Ω` generated by all mixed words of `F.field`
and `F.fieldAdj` smeared with test functions supported inside `𝒪`. -/
def localStarFieldMonomials {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : WightmanField4D ρ H) (𝒪 : Set Momentum) : Set H :=
  { v | ∃ w : BorchersWord d, (∀ p ∈ w, Function.support p.2.2 ⊆ 𝒪) ∧ v = (evalWord F w : H) }

private lemma shiftGapConfig_prefixSum_star {n : ℕ} {ε : ℝ} (hε : 0 < ε) {ξ : Fin n → Momentum}
    (hξ : ∀ k, ξ k ∈ Metric.ball (0 : Momentum) (ε / (n + 1 : ℝ))) :
    shiftGapConfig (prefixSumConfig ξ) = ξ ∧ ∀ k : Fin n, ‖prefixSumConfig ξ k‖ < ε := by
  constructor
  · funext k; unfold shiftGapConfig; by_cases hk : k.1 = 0
    · rw [dif_pos hk]; unfold prefixSumConfig
      simp_rw [show ∀ j : Fin n, (if j.1 ≤ k.1 then ξ j else 0) = if j = k then ξ j else 0 from fun j => by
        by_cases hj : j = k <;> simp [hj, show j ≠ k → ¬ j.1 ≤ k.1 by intro h; omega]]; simp
    · rw [dif_neg hk]; unfold prefixSumConfig; rw [← Finset.sum_sub_distrib]
      simp_rw [show ∀ j : Fin n, (if j.1 ≤ k.1 then ξ j else 0) - (if j.1 ≤ k.1 - 1 then ξ j else 0) = if j = k then ξ j else 0 from fun j => by
        by_cases hj : j = k
        · subst hj; simp [show ¬ j.1 ≤ j.1 - 1 by omega]
        · by_cases hle : j.1 ≤ k.1 <;> simp [hj, hle, show j.1 ≤ k.1 → j.1 ≤ k.1 - 1 by intro; omega,
            show ¬ j.1 ≤ k.1 → ¬ j.1 ≤ k.1 - 1 by intro; omega]]; simp
  · intro k; have hδ : 0 < ε / (n + 1 : ℝ) := by positivity
    calc ‖prefixSumConfig ξ k‖ ≤ ∑ j : Fin n, ‖if j.1 ≤ k.1 then ξ j else 0‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin n, (ε / (n + 1 : ℝ)) := Finset.sum_le_sum fun j _ => by
          split_ifs
          · exact (by simpa [Metric.mem_ball, dist_zero_right] using hξ j : ‖ξ j‖ < ε / (n + 1 : ℝ)).le
          · rw [norm_zero]; exact hδ.le
      _ = (n : ℝ) * (ε / (n + 1 : ℝ)) := by simp
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; nlinarith

/-- **General Local `*-Algebra` Reeh–Schlieder Cyclicity:**
For any `WightmanField4D ρ H`, if every shifted mixed-word correlation admits an `L¹`
Fourier–Laplace representation on `(ClosedForwardCone)^n` in `shiftGapConfig a`, then
`localStarFieldMonomials F 𝒪` has dense span whenever the global translated mixed-word span is dense. -/
theorem reeh_schlieder_star_wightman_cyclicity {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : WightmanField4D ρ H) {𝒪 : Set Momentum}
    (hfl : ∀ (Ψ : H) (n : ℕ) (b : Fin n → Bool) (α : Fin n → Fin d) (f : Fin n → TestFn4D),
      (∀ k, Function.support (f k) ⊆ 𝒪) →
      ∃ (μ : Measure (Fin n → Momentum)) (g : (Fin n → Momentum) → ℂ),
        μ (ClosedForwardConeConfig n)ᶜ = 0 ∧ Integrable g μ ∧
        ∀ a : Fin n → Momentum,
          ⟪Ψ, (evalWord F (List.ofFn fun k => (b k, α k, poincareTestAct (poincareTrans (a k)) (f k))) : H)⟫_ℂ =
          fourierLaplace n μ g (ofRealConfig (shiftGapConfig a)))
    (hglob_dense : Dense (Submodule.span ℂ
      { v : H | ∃ (n : ℕ) (b : Fin n → Bool) (α : Fin n → Fin d) (f : Fin n → TestFn4D) (a : Fin n → Momentum),
        (∀ k, Function.support (f k) ⊆ 𝒪) ∧
        (∃ ε > 0, ∀ k, ∀ c : Momentum, ‖c‖ < ε → Function.support (poincareTestAct (poincareTrans c) (f k)) ⊆ 𝒪) ∧
        v = (evalWord F (List.ofFn fun k => (b k, α k, poincareTestAct (poincareTrans (a k)) (f k))) : H) } : Set H)) :
    Dense (Submodule.span ℂ (localStarFieldMonomials F 𝒪) : Set H) := by
  rw [Submodule.dense_iff_topologicalClosure_eq_top, ← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro Ψ hΨ; refine eq_zero_of_orth_dense_span hglob_dense ?_
  rintro _ ⟨n, b, α, f, a, hf, ⟨ε, hε, hshift⟩, rfl⟩
  obtain ⟨μ, g, hsupp, hg, hrep⟩ := hfl Ψ n b α f hf; rw [hrep a]
  have hδ : 0 < ε / (n + 1 : ℝ) := by positivity
  refine (fourierLaplace_eq_zero_of_open_region_vanishing hsupp hg Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self hδ⟩ fun ξ hξ => ?_).2 (shiftGapConfig a)
  obtain ⟨hgap, hb_norm⟩ := shiftGapConfig_prefixSum_star hε hξ
  rw [← hgap, ← hrep]
  have hmem : (evalWord F (List.ofFn fun k => (b k, α k, poincareTestAct (poincareTrans (prefixSumConfig ξ k)) (f k))) : H) ∈
      localStarFieldMonomials F 𝒪 :=
    ⟨_, fun p hp => by rcases List.mem_ofFn.mp hp with ⟨k, rfl⟩; exact hshift k _ (hb_norm k), rfl⟩
  have h0 : ⟪_, Ψ⟫_ℂ = 0 := hΨ _ (Submodule.le_topologicalClosure _ (Submodule.subset_span hmem))
  rw [← inner_conj_symm, h0, map_zero]

/-- **Direct Instantiation of `reeh_schlieder_star_wightman_cyclicity` on
`freeDiracWightmanField hm`:** The `hfl` hypothesis is discharged unconditionally. -/
theorem freeDirac_reeh_schlieder_star_wightman_cyclicity {m : ℝ} (hm : 0 < m) {𝒪 : Set Momentum}
    (hglob_dense : Dense (Submodule.span ℂ
      { v : FermionicFockHilbert m | ∃ (n : ℕ) (b : Fin n → Bool) (α : Fin n → Fin 4) (f : Fin n → TestFn4D) (a : Fin n → Momentum),
        (∀ k, Function.support (f k) ⊆ 𝒪) ∧
        (∃ ε > 0, ∀ k, ∀ c : Momentum, ‖c‖ < ε → Function.support (poincareTestAct (poincareTrans c) (f k)) ⊆ 𝒪) ∧
        v = (evalWord (freeDiracWightmanField hm)
          (List.ofFn fun k => (b k, α k, poincareTestAct (poincareTrans (a k)) (f k))) : FermionicFockHilbert m) } :
      Set (FermionicFockHilbert m))) :
    Dense (Submodule.span ℂ (localStarFieldMonomials (freeDiracWightmanField hm) 𝒪) : Set (FermionicFockHilbert m)) :=
  reeh_schlieder_star_wightman_cyclicity (freeDiracWightmanField hm)
    (fun Ψ n b α f _ => freeDirac_nPoint_shiftGap_fourierLaplace hm Ψ n b α f) hglob_dense

end
end SymmetryPhysics.Spacetime.Wightman
