/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DFreeScalarWickComb
import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DWightmanBridge
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# 4D Free Massive Scalar: Difference-Variable Momentum Representation and All-`n` Tube Match

Using `wightmanDist_freeScalar_wick`, represents `wightmanDiffDist (freeScalarStandardWightmanField hm)
(fun _ => false) (fun _ => 0)` explicitly as an on-shell momentum integral over `Pairing (n + 1)`
(`freeScalarDiffCand`), and evaluates `tubeLaplace n` at every strictly time-ordered Euclidean
Wick-rotated configuration `euclidWickDiff n x ∈ ForwardTube n` (`tubeLaplace_freeScalar_euclidWickDiff`)
as the exact Wick sum of `schwinger4D hm` factors for EVERY `n : ℕ`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: On-Shell Partial-Sum Difference Momenta and Integrability -/

/-- Partial-sum on-shell difference momentum configuration `P_k = ∑_{e.1 ≤ k < P e.1} (ω(q_e), q_e)`. -/
def pairingDiffMom {m : ℝ} (hm : 0 < m) {n : ℕ} (P : Pairing (n + 1))
    (q : pairsOf P → (Fin 3 → ℝ)) (k : Fin n) : Momentum :=
  ∑ e : pairsOf P, if e.1.1 ≤ k.1 ∧ k.1 < (P.1 e.1).1 then onShellFourMom hm (q e) else 0

private lemma closedForwardCone_add_local {p q : Momentum}
    (hp : p ∈ Spacetime.WightmanTube.ClosedForwardCone)
    (hq : q ∈ Spacetime.WightmanTube.ClosedForwardCone) :
    p + q ∈ Spacetime.WightmanTube.ClosedForwardCone := by
  refine ⟨add_nonneg hp.1 hq.1, ?_⟩
  have hpq : minkowskiQuad (p + q) = minkowskiQuad p + minkowskiQuad q +
      2 * (p 0 * q 0 - (p 1 * q 1 + p 2 * q 2 + p 3 * q 3)) := by
    unfold minkowskiQuad; simp [Pi.add_apply]; ring
  have hcs : (p 1 * q 1 + p 2 * q 2 + p 3 * q 3) ^ 2 ≤
      (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) * (q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) := by
    nlinarith [sq_nonneg (p 1 * q 2 - p 2 * q 1), sq_nonneg (p 1 * q 3 - p 3 * q 1),
      sq_nonneg (p 2 * q 3 - p 3 * q 2)]
  have hp2 : p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 ≤ p 0 ^ 2 := by
    have := hp.2; unfold minkowskiQuad at this; linarith
  have hq2 : q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2 ≤ q 0 ^ 2 := by
    have := hq.2; unfold minkowskiQuad at this; linarith
  have hdot : p 1 * q 1 + p 2 * q 2 + p 3 * q 3 ≤ p 0 * q 0 := by
    have hsq : (p 1 * q 1 + p 2 * q 2 + p 3 * q 3) ^ 2 ≤ (p 0 * q 0) ^ 2 := by
      calc (p 1 * q 1 + p 2 * q 2 + p 3 * q 3) ^ 2
          ≤ (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) * (q 1 ^ 2 + q 2 ^ 2 + q 3 ^ 2) := hcs
        _ ≤ p 0 ^ 2 * q 0 ^ 2 := mul_le_mul hp2 hq2 (by positivity) (sq_nonneg _)
        _ = (p 0 * q 0) ^ 2 := by ring
    nlinarith [mul_nonneg hp.1 hq.1]
  linarith [hp.2, hq.2]

lemma pairingDiffMom_mem_cone {m : ℝ} (hm : 0 < m) {n : ℕ} (P : Pairing (n + 1))
    (q : pairsOf P → (Fin 3 → ℝ)) :
    pairingDiffMom hm P q ∈ ClosedForwardConeConfig n := by
  intro k
  unfold pairingDiffMom
  have hsum : ∀ s : Finset (pairsOf P),
      (∑ e ∈ s, if e.1.1 ≤ k.1 ∧ k.1 < (P.1 e.1).1 then onShellFourMom hm (q e) else (0 : Momentum)) ∈
        Spacetime.WightmanTube.ClosedForwardCone := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact ⟨le_rfl, by simp [minkowskiQuad]⟩
    | insert e s he ih =>
      rw [Finset.sum_insert he]
      split_ifs
      · exact closedForwardCone_add_local (onShellFourMom_mem_closedForwardCone hm (q e)) ih
      · simpa using ih
  exact hsum Finset.univ

lemma continuous_pairingDiffMom {m : ℝ} (hm : 0 < m) {n : ℕ} (P : Pairing (n + 1)) :
    Continuous (pairingDiffMom hm P) :=
  continuous_pi fun k => continuous_finsetSum _ fun e _ => by
    split_ifs
    · exact continuous_pi fun μ => by
        fin_cases μ
        · exact ((continuous_massShellEnergy m).comp (continuous_apply e)).congr
            fun (q : pairsOf P → (Fin 3 → ℝ)) => (onShellFourMom_zero hm (q e)).symm
        · exact ((continuous_apply (0 : Fin 3)).comp (continuous_apply e)).congr
            fun (q : pairsOf P → (Fin 3 → ℝ)) => (onShellFourMom_one hm (q e)).symm
        · exact ((continuous_apply (1 : Fin 3)).comp (continuous_apply e)).congr
            fun (q : pairsOf P → (Fin 3 → ℝ)) => (onShellFourMom_two hm (q e)).symm
        · exact ((continuous_apply (2 : Fin 3)).comp (continuous_apply e)).congr
            fun (q : pairsOf P → (Fin 3 → ℝ)) => (onShellFourMom_three hm (q e)).symm
    · exact continuous_const

lemma omegaMass_le_norm_pairingDiffMom {m : ℝ} (hm : 0 < m) {n : ℕ} (P : Pairing (n + 1))
    (q : pairsOf P → (Fin 3 → ℝ)) (e : pairsOf P) :
    omegaMass m (q e) ≤ ‖pairingDiffMom hm P q‖ := by
  have hlt : e.1.1 < (P.1 e.1).1 := Fin.lt_def.mp (Finset.mem_filter.mp e.2).2
  have hk_lt : e.1.1 < n := by have := (P.1 e.1).isLt; omega
  let k : Fin n := ⟨e.1.1, hk_lt⟩
  have hnonneg : ∀ e' : pairsOf P,
      0 ≤ (if e'.1.1 ≤ k.1 ∧ k.1 < (P.1 e'.1).1 then onShellFourMom hm (q e') else (0 : Momentum)) 0 := by
    intro e'; split_ifs
    · rw [onShellFourMom_zero]; exact (massShellEnergy_pos hm (q e')).le
    · exact le_rfl
  have h0_le : omegaMass m (q e) ≤ pairingDiffMom hm P q k 0 := by
    unfold pairingDiffMom
    rw [Finset.sum_apply]
    have hmem : e.1.1 ≤ k.1 ∧ k.1 < (P.1 e.1).1 := ⟨le_rfl, hlt⟩
    calc omegaMass m (q e)
        = (if e.1.1 ≤ k.1 ∧ k.1 < (P.1 e.1).1 then onShellFourMom hm (q e) else (0 : Momentum)) 0 := by
          simp [hmem]
      _ ≤ ∑ e' : pairsOf P,
          (if e'.1.1 ≤ k.1 ∧ k.1 < (P.1 e'.1).1 then onShellFourMom hm (q e') else (0 : Momentum)) 0 :=
          Finset.single_le_sum (fun e' _ => hnonneg e') (Finset.mem_univ e)
  exact h0_le.trans ((le_abs_self _).trans ((norm_le_pi_norm (pairingDiffMom hm P q k) 0).trans
    (norm_le_pi_norm (pairingDiffMom hm P q) k)))

lemma diffMom_pairingDiffMom {m : ℝ} (hm : 0 < m) {n : ℕ} (P : Pairing (n + 1))
    (q : pairsOf P → (Fin 3 → ℝ)) (k : Fin (n + 1)) :
    diffMom n (pairingDiffMom hm P q) k =
      if hk : k < P.1 k then -onShellFourMom hm (q ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩)
      else onShellFourMom hm (q ⟨P.1 k, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        by rw [P.2.1]; exact lt_of_le_of_ne (not_lt.mp hk) (fun h => P.2.2 k h)⟩⟩) := by
  have hterm (e : pairsOf P) :
      ((if h : 0 < k.1 then (if e.1.1 ≤ k.1 - 1 ∧ k.1 - 1 < (P.1 e.1).1 then onShellFourMom hm (q e) else 0) else 0) -
       (if h : k.1 < n then (if e.1.1 ≤ k.1 ∧ k.1 < (P.1 e.1).1 then onShellFourMom hm (q e) else 0) else 0)) =
      if k = e.1 then -onShellFourMom hm (q e) else if k = P.1 e.1 then onShellFourMom hm (q e) else 0 := by
    have hlt : e.1.1 < (P.1 e.1).1 := Fin.lt_def.mp (Finset.mem_filter.mp e.2).2
    have hPe_le : (P.1 e.1).1 ≤ n := Nat.lt_succ_iff.mp (P.1 e.1).isLt
    by_cases hke : k = e.1
    · subst hke
      have h2 : e.1.1 < n := by omega
      have h3 : e.1.1 ≤ e.1.1 ∧ e.1.1 < (P.1 e.1).1 := ⟨le_rfl, hlt⟩
      rw [if_pos rfl, dif_pos h2, if_pos h3]
      by_cases h0 : 0 < e.1.1
      · have h1 : ¬ (e.1.1 ≤ e.1.1 - 1 ∧ e.1.1 - 1 < (P.1 e.1).1) := by omega
        rw [dif_pos h0, if_neg h1, zero_sub]
      · rw [dif_neg h0, zero_sub]
    · by_cases hkP : k = P.1 e.1
      · subst hkP
        have h1 : 0 < (P.1 e.1).1 := by omega
        have h2 : e.1.1 ≤ (P.1 e.1).1 - 1 ∧ (P.1 e.1).1 - 1 < (P.1 e.1).1 := by omega
        have h3 : ¬ (e.1.1 ≤ (P.1 e.1).1 ∧ (P.1 e.1).1 < (P.1 e.1).1) := fun h => lt_irrefl _ h.2
        rw [if_neg hke, if_pos rfl, dif_pos h1, if_pos h2]
        by_cases hlt_n : (P.1 e.1).1 < n
        · rw [dif_pos hlt_n, if_neg h3, sub_zero]
        · rw [dif_neg hlt_n, sub_zero]
      · have hne1 : k.1 ≠ e.1.1 := fun h => hke (Fin.ext h)
        have hne2 : k.1 ≠ (P.1 e.1).1 := fun h => hkP (Fin.ext h)
        by_cases hmid : e.1.1 < k.1 ∧ k.1 < (P.1 e.1).1
        · have h1 : 0 < k.1 := by omega
          have h2 : e.1.1 ≤ k.1 - 1 ∧ k.1 - 1 < (P.1 e.1).1 := by omega
          have h3 : k.1 < n := by omega
          have h4 : e.1.1 ≤ k.1 ∧ k.1 < (P.1 e.1).1 := by omega
          rw [if_neg hke, if_neg hkP, dif_pos h1, if_pos h2, dif_pos h3, if_pos h4, sub_self]
        · have h1 : ¬ (e.1.1 ≤ k.1 - 1 ∧ k.1 - 1 < (P.1 e.1).1) := by omega
          have h2 : ¬ (e.1.1 ≤ k.1 ∧ k.1 < (P.1 e.1).1) := by omega
          rw [if_neg hke, if_neg hkP]
          split_ifs <;> simp_all
  have hsum : diffMom n (pairingDiffMom hm P q) k =
      ∑ e : pairsOf P,
        (if k = e.1 then -onShellFourMom hm (q e)
         else if k = P.1 e.1 then onShellFourMom hm (q e) else 0) := by
    unfold diffMom pairingDiffMom
    have hs1 : (if h : 0 < k.1 then ∑ e : pairsOf P,
        if e.1.1 ≤ k.1 - 1 ∧ k.1 - 1 < (P.1 e.1).1 then onShellFourMom hm (q e) else 0 else 0) =
        ∑ e : pairsOf P, if h : 0 < k.1 then
          if e.1.1 ≤ k.1 - 1 ∧ k.1 - 1 < (P.1 e.1).1 then onShellFourMom hm (q e) else 0 else 0 := by
      split_ifs <;> simp
    have hs2 : (if h : k.1 < n then ∑ e : pairsOf P,
        if e.1.1 ≤ k.1 ∧ k.1 < (P.1 e.1).1 then onShellFourMom hm (q e) else 0 else 0) =
        ∑ e : pairsOf P, if h : k.1 < n then
          if e.1.1 ≤ k.1 ∧ k.1 < (P.1 e.1).1 then onShellFourMom hm (q e) else 0 else 0 := by
      split_ifs <;> simp
    rw [hs1, hs2, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun e _ => hterm e
  rw [hsum]
  by_cases hk : k < P.1 k
  · rw [dif_pos hk]
    let e₀ : pairsOf P := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩⟩
    rw [Finset.sum_eq_single e₀]
    · simp [e₀]
    · intro e _ hne
      have hne1 : k ≠ e.1 := fun h => hne (Subtype.ext h.symm)
      have hne2 : k ≠ P.1 e.1 := fun h => by
        have hlt := Fin.lt_def.mp (Finset.mem_filter.mp e.2).2
        have hlt2 := Fin.lt_def.mp hk
        rw [h, P.2.1] at hlt2; omega
      simp [hne1, hne2]
    · intro h; exact absurd (Finset.mem_univ e₀) h
  · rw [dif_neg hk]
    have hPk_lt : P.1 k < k := lt_of_le_of_ne (not_lt.mp hk) (fun h => P.2.2 k h)
    let e₀ : pairsOf P := ⟨P.1 k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rwa [P.2.1]⟩⟩
    rw [Finset.sum_eq_single e₀]
    · have hne1 : k ≠ P.1 k := fun h => P.2.2 k h.symm
      simp [e₀, hne1, P.2.1]
    · intro e _ hne
      have hne1 : k ≠ e.1 := fun h => by
        subst h; exact hk (Finset.mem_filter.mp e.2).2
      have hne2 : k ≠ P.1 e.1 := fun h => hne (Subtype.ext (by
        have := congr_arg P.1 h; rw [P.2.1] at this; exact this.symm))
      simp [hne1, hne2]
    · intro h; exact absurd (Finset.mem_univ e₀) h

private lemma integrable_onShell_inv_omega6 {m : ℝ} (hm : 0 < m) :
    Integrable (fun q : Fin 3 → ℝ => ((1 + omegaMass m q) ^ 6 : ℝ)⁻¹) (onShellMeasure m) := by
  have h1d : Integrable (fun t : ℝ => (1 + t ^ 2)⁻¹) volume := integrable_inv_one_add_sq
  have h3d : Integrable (fun q : Fin 3 → ℝ => ∏ i : Fin 3, (1 + q i ^ 2)⁻¹) volume := by
    rw [volume_pi]; exact Integrable.fin_nat_prod (μ := fun _ : Fin 3 => (volume : Measure ℝ))
      (f := fun _ t => (1 + t ^ 2)⁻¹) fun _ => h1d
  have hdom : Integrable (fun q : Fin 3 → ℝ => ∏ i : Fin 3, (1 + q i ^ 2)⁻¹) (onShellMeasure m) :=
    (h3d.smul_measure ENNReal.ofReal_ne_top).mono_measure (lorentzInvMeasure_le_volume hm)
  have hcont : Continuous fun q : Fin 3 → ℝ => ((1 + omegaMass m q) ^ 6 : ℝ)⁻¹ :=
    ((continuous_const.add (continuous_massShellEnergy m)).pow 6).inv₀
      fun q => pow_ne_zero 6 (by change 1 + massShellEnergy m q ≠ 0; linarith [massShellEnergy_pos hm q])
  refine hdom.mono' hcont.aestronglyMeasurable (ae_of_all _ fun q => ?_)
  have hω_pos : 0 < omegaMass m q := massShellEnergy_pos hm q
  rw [Real.norm_of_nonneg (inv_nonneg.mpr (pow_nonneg (by linarith) 6)), Finset.prod_inv_distrib]
  refine inv_anti₀ (Finset.prod_pos fun i _ => by positivity) ?_
  have hle (i : Fin 3) : 1 + q i ^ 2 ≤ (1 + omegaMass m q) ^ 2 := by
    have hq : q i ^ 2 ≤ omegaMass m q ^ 2 := by
      have := abs_le_omegaMass m q i; nlinarith [abs_nonneg (q i), sq_abs (q i)]
    nlinarith
  calc ∏ i : Fin 3, (1 + q i ^ 2)
      ≤ ∏ _i : Fin 3, (1 + omegaMass m q) ^ 2 :=
        Finset.prod_le_prod (fun i _ => by positivity) fun i _ => hle i
    _ = (1 + omegaMass m q) ^ 6 := by simp [← pow_mul]

private lemma integrable_pi_inv_omega6 {m : ℝ} (hm : 0 < m) {α : Type*} [Fintype α] :
    Integrable (fun q : α → (Fin 3 → ℝ) => ∏ e : α, ((1 + omegaMass m (q e)) ^ 6 : ℝ)⁻¹)
      (Measure.pi fun _ : α => onShellMeasure m) := by
  let eFin := Fintype.equivFin α
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ => Fin 3 → ℝ) eFin)
      (Measure.pi fun _ : α => onShellMeasure m)
      (Measure.pi fun _ : Fin (Fintype.card α) => onShellMeasure m) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ => onShellMeasure m) eFin
  have hfin : Integrable (fun q : Fin (Fintype.card α) → (Fin 3 → ℝ) =>
      ∏ i : Fin (Fintype.card α), ((1 + omegaMass m (q i)) ^ 6 : ℝ)⁻¹)
      (Measure.pi fun _ : Fin (Fintype.card α) => onShellMeasure m) :=
    Integrable.fin_nat_prod (μ := fun _ => onShellMeasure m)
      (f := fun _ x => ((1 + omegaMass m x) ^ 6 : ℝ)⁻¹) fun _ => integrable_onShell_inv_omega6 hm
  have hcomp := (hmp.integrable_comp_emb
    (MeasurableEquiv.piCongrLeft (fun _ => Fin 3 → ℝ) eFin).measurableEmbedding).mpr hfin
  refine hcomp.congr (ae_of_all _ fun q => ?_)
  have hpi (i : Fin (Fintype.card α)) :
      (MeasurableEquiv.piCongrLeft (fun _ => Fin 3 → ℝ) eFin q) i = q (eFin.symm i) := by
    have := Equiv.piCongrLeft_apply_apply (P := fun _ => Fin 3 → ℝ) eFin q (eFin.symm i)
    simpa [MeasurableEquiv.piCongrLeft] using this
  dsimp only [Function.comp_apply]
  simp_rw [hpi]
  exact Equiv.prod_comp eFin.symm fun e : α => ((1 + omegaMass m (q e)) ^ 6 : ℝ)⁻¹

private lemma norm_schwartz_pairingDiffMom_le {m : ℝ} (hm : 0 < m) {n : ℕ} (P : Pairing (n + 1))
    (ψ : SchwartzConfig n) (q : pairsOf P → (Fin 3 → ℝ)) :
    ‖ψ (pairingDiffMom hm P q)‖ ≤
      (2 ^ (6 * (n + 1)) *
        (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ (6 * (n + 1)) 0 ψ)) *
      ∏ e : pairsOf P, ((1 + omegaMass m (q e)) ^ 6 : ℝ)⁻¹ := by
  let K : ℕ := 6 * (n + 1)
  let p := pairingDiffMom hm P q
  have hcard_le : 6 * (pairsOf P).card ≤ K := by
    have h1 : (pairsOf P).card ≤ n + 1 :=
      (Finset.card_le_univ (pairsOf P)).trans_eq (Fintype.card_fin (n + 1))
    omega
  have hprod_le : ∏ e : pairsOf P, (1 + omegaMass m (q e)) ^ 6 ≤ (1 + ‖p‖) ^ K := by
    calc ∏ e : pairsOf P, (1 + omegaMass m (q e)) ^ 6
        ≤ ∏ _e : pairsOf P, (1 + ‖p‖) ^ 6 :=
          Finset.prod_le_prod (fun e _ => pow_nonneg (by linarith [massShellEnergy_pos hm (q e)]) 6)
            fun e _ => pow_le_pow_left₀ (by linarith [massShellEnergy_pos hm (q e)])
              (by linarith [omegaMass_le_norm_pairingDiffMom hm P q e]) 6
      _ = ((1 + ‖p‖) ^ 6) ^ (pairsOf P).card := by simp
      _ = (1 + ‖p‖) ^ (6 * (pairsOf P).card) := by rw [← pow_mul]
      _ ≤ (1 + ‖p‖) ^ K := pow_le_pow_right₀ (by linarith [norm_nonneg p]) hcard_le
  have h2pow : (1 + ‖p‖) ^ K ≤ 2 ^ K * (1 + ‖p‖ ^ K) := by
    rcases le_total ‖p‖ 1 with hle | hge
    · have h1 : (1 + ‖p‖) ^ K ≤ (2 : ℝ) ^ K := pow_le_pow_left₀ (by positivity) (by linarith) K
      have h2 : (1 : ℝ) ≤ 1 + ‖p‖ ^ K := by linarith [pow_nonneg (norm_nonneg p) K]
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) K]
    · have h1 : (1 + ‖p‖) ^ K ≤ (2 * ‖p‖) ^ K := pow_le_pow_left₀ (by positivity) (by linarith) K
      rw [mul_pow] at h1
      nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) K]
  have h0 : ‖ψ p‖ ≤ SchwartzMap.seminorm ℂ 0 0 ψ := by
    simpa using SchwartzMap.le_seminorm ℂ 0 0 ψ p
  have hK : ‖p‖ ^ K * ‖ψ p‖ ≤ SchwartzMap.seminorm ℂ K 0 ψ := by
    simpa using SchwartzMap.le_seminorm ℂ K 0 ψ p
  have hmain : (1 + ‖p‖) ^ K * ‖ψ p‖ ≤
      2 ^ K * (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ K 0 ψ) := by
    calc (1 + ‖p‖) ^ K * ‖ψ p‖
        ≤ (2 ^ K * (1 + ‖p‖ ^ K)) * ‖ψ p‖ := mul_le_mul_of_nonneg_right h2pow (norm_nonneg _)
      _ = 2 ^ K * (‖ψ p‖ + ‖p‖ ^ K * ‖ψ p‖) := by ring
      _ ≤ 2 ^ K * (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ K 0 ψ) :=
          mul_le_mul_of_nonneg_left (add_le_add h0 hK) (by positivity)
  have hpos : 0 < ∏ e : pairsOf P, (1 + omegaMass m (q e)) ^ 6 :=
    Finset.prod_pos fun e _ => pow_pos (by linarith [massShellEnergy_pos hm (q e)]) 6
  rw [Finset.prod_inv_distrib, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
  exact (mul_le_mul_of_nonneg_right hprod_le (norm_nonneg _)).trans hmain

private lemma integrable_schwartz_pairingDiffMom {m : ℝ} (hm : 0 < m) {n : ℕ} (P : Pairing (n + 1))
    (ψ : SchwartzConfig n) :
    Integrable (fun q : pairsOf P → (Fin 3 → ℝ) => ψ (pairingDiffMom hm P q))
      (Measure.pi fun _ : pairsOf P => onShellMeasure m) :=
  ((integrable_pi_inv_omega6 hm).const_mul _).mono'
    (ψ.continuous.comp (continuous_pairingDiffMom hm P)).aestronglyMeasurable
    (ae_of_all _ fun q => norm_schwartz_pairingDiffMom_le hm P ψ q)

/-! ### Section 2: Difference Distribution Identification and All-`n` Forward-Tube `schwinger4D` Match -/

/-- Explicit on-shell momentum-space difference distribution for the 4D free massive scalar. -/
def freeScalarDiffCand {m : ℝ} (hm : 0 < m) (n : ℕ) : SchwartzConfig n →L[ℂ] ℂ :=
  let L_hat : SchwartzConfig n →ₗ[ℂ] ℂ :=
    { toFun := fun ψ => ∑ P : Pairing (n + 1),
        ∫ q : pairsOf P → (Fin 3 → ℝ), ψ (pairingDiffMom hm P q)
          ∂(Measure.pi fun _ : pairsOf P => onShellMeasure m)
      map_add' := fun ψ₁ ψ₂ => by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun P _ => ?_
        exact integral_add (integrable_schwartz_pairingDiffMom hm P ψ₁)
          (integrable_schwartz_pairingDiffMom hm P ψ₂)
      map_smul' := fun c ψ => by
        simp only [RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun P _ => ?_
        exact integral_const_mul c _ }
  let Kmax : ℕ := 6 * (n + 1)
  let Ival (P : Pairing (n + 1)) : ℝ :=
    2 ^ Kmax *
      ∫ q : pairsOf P → (Fin 3 → ℝ), ∏ e : pairsOf P, ((1 + omegaMass m (q e)) ^ 6 : ℝ)⁻¹
        ∂(Measure.pi fun _ : pairsOf P => onShellMeasure m)
  let C : ℝ := ∑ P : Pairing (n + 1), Ival P
  let L_hat_clm : SchwartzConfig n →L[ℂ] ℂ :=
    ⟨L_hat, continuous_of_schwartz_bound L_hat Kmax C
      (Finset.sum_nonneg fun P _ =>
        mul_nonneg (by positivity) (integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => by positivity))
      fun ψ => by
      have hterm (P : Pairing (n + 1)) :
          ‖∫ q : pairsOf P → (Fin 3 → ℝ), ψ (pairingDiffMom hm P q)
            ∂(Measure.pi fun _ : pairsOf P => onShellMeasure m)‖ ≤
            Ival P * (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ Kmax 0 ψ) := by
        calc ‖∫ q, ψ (pairingDiffMom hm P q) ∂(Measure.pi fun _ : pairsOf P => onShellMeasure m)‖
            ≤ ∫ q, ‖ψ (pairingDiffMom hm P q)‖ ∂(Measure.pi fun _ : pairsOf P => onShellMeasure m) :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ q, (2 ^ Kmax * (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ Kmax 0 ψ)) *
                ∏ e : pairsOf P, ((1 + omegaMass m (q e)) ^ 6 : ℝ)⁻¹
                ∂(Measure.pi fun _ : pairsOf P => onShellMeasure m) :=
              integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
                ((integrable_pi_inv_omega6 hm).const_mul _)
                (ae_of_all _ fun q => norm_schwartz_pairingDiffMom_le hm P ψ q)
          _ = Ival P * (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ Kmax 0 ψ) := by
              rw [integral_const_mul]; dsimp only [Ival]; ring
      calc ‖L_hat ψ‖
          ≤ ∑ P : Pairing (n + 1), ‖∫ q, ψ (pairingDiffMom hm P q)
              ∂(Measure.pi fun _ : pairsOf P => onShellMeasure m)‖ := norm_sum_le _ _
        _ ≤ ∑ P : Pairing (n + 1),
              Ival P * (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ Kmax 0 ψ) :=
            Finset.sum_le_sum fun P _ => hterm P
        _ = C * (SchwartzMap.seminorm ℂ 0 0 ψ + SchwartzMap.seminorm ℂ Kmax 0 ψ) := by
            rw [← Finset.sum_mul]⟩
  L_hat_clm.comp (nPointMinkFourierPosCLE n).toContinuousLinearMap

private lemma minkFourierPos_eq_fourier4D (g : TestFn4D) (p : Momentum) :
    minkFourierPos g p = fourier4D (⇑g) p := by
  unfold minkFourierPos fourier4D
  exact integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)

private lemma fourier4D_neg_eq_star_conjFn {m : ℝ} (hm : 0 < m) (g : TestFn4D) (q : Fin 3 → ℝ) :
    fourier4D (⇑g) (-onShellFourMom hm q) = star (fourierOnShell hm (conjFn (⇑g)) q) := by
  unfold fourierOnShell fourier4D conjFn
  change _ = (starRingEnd ℂ) (∫ x : Momentum, _)
  rw [← integral_conj]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [map_mul, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hneg : minkDot (-onShellFourMom hm q) x = -minkDot (onShellFourMom hm q) x := by
    unfold minkDot; simp; ring
  rw [hneg]; congr 1
  · congr 1; push_cast; ring
  · change g x = (starRingEnd ℂ) ((starRingEnd ℂ) (g x)); simp

/-- Exact identification of `wightmanDiffDist (freeScalarStandardWightmanField hm)` with
`freeScalarDiffCand hm n` on ALL `G : SchwartzConfig n`. -/
theorem wightmanDiffDist_freeScalar_eq_cand {m : ℝ} (hm : 0 < m) (n : ℕ) :
    wightmanDiffDist (freeScalarStandardWightmanField hm) (fun _ => false) (fun _ => 0) =
      freeScalarDiffCand hm n := by
  have hW_eq : (freeScalarDiffCand hm n).comp (diffMarginal n) =
      wightmanDist (freeScalarStandardWightmanField hm) (fun _ => false) (fun _ => 0) := by
    refine temperedDist_ext_prodSchwartz fun f => ?_
    rw [ContinuousLinearMap.comp_apply, diffMarginal_prodSchwartz_eq_diffConvSchwartz,
      wightmanDist_freeScalar_wick hm (n + 1) f]
    change ∑ P : Pairing (n + 1),
      ∫ q : pairsOf P → (Fin 3 → ℝ),
        nPointMinkFourierPosCLE n (diffConvSchwartz f) (pairingDiffMom hm P q)
        ∂(Measure.pi fun _ : pairsOf P => onShellMeasure m) = _
    refine Finset.sum_congr rfl fun P _ => ?_
    have hpt (q : pairsOf P → (Fin 3 → ℝ)) :
        nPointMinkFourierPosCLE n (diffConvSchwartz f) (pairingDiffMom hm P q) =
          ∏ e : pairsOf P,
            star (fourierOnShell hm (conjFn (⇑(f e.1))) (q e)) *
              fourierOnShell hm (⇑(f (P.1 e.1))) (q e) := by
      rw [nPointMinkFourierPosCLE_diffConvSchwartz]
      have hsplit : (Finset.univ : Finset (Fin (n + 1))) =
          pairsOf P ∪ (pairsOf P).image (fun k => P.1 k) := by
        ext k; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, pairsOf,
          Finset.mem_filter, true_and, true_iff]
        rcases lt_trichotomy k (P.1 k) with hlt | heq | hgt
        · exact Or.inl hlt
        · exact absurd heq.symm (P.2.2 k)
        · exact Or.inr ⟨P.1 k, by rwa [P.2.1], P.2.1 k⟩
      have hdisj : Disjoint (pairsOf P) ((pairsOf P).image fun k => P.1 k) := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hk2
        have h1 := (Finset.mem_filter.mp hk1).2
        have h2 := (Finset.mem_filter.mp ha).2
        rw [P.2.1] at h1; exact lt_asymm h1 h2
      rw [hsplit, Finset.prod_union hdisj,
        Finset.prod_image (fun a _ b _ h => P.1.injective h),
        ← Finset.prod_mul_distrib, ← Finset.prod_coe_sort (pairsOf P)]
      refine Finset.prod_congr rfl fun e _ => ?_
      have he1 : e.1 < P.1 e.1 := (Finset.mem_filter.mp e.2).2
      have he2 : ¬ P.1 e.1 < P.1 (P.1 e.1) := by rw [P.2.1]; exact not_lt_of_gt he1
      rw [minkFourierPos_eq_fourier4D, minkFourierPos_eq_fourier4D,
        diffMom_pairingDiffMom hm P q e.1, diffMom_pairingDiffMom hm P q (P.1 e.1),
        dif_pos he1, dif_neg he2, fourier4D_neg_eq_star_conjFn hm]
      exact congr_arg (fun a : pairsOf P =>
        star (fourierOnShell hm (conjFn (⇑(f e.1))) (q e)) * fourierOnShell hm (⇑(f (P.1 e.1))) (q a))
        (Subtype.ext (P.2.1 e.1))
    simp_rw [hpt]
    rw [MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : pairsOf P => onShellMeasure m)
      (f := fun e q => star (fourierOnShell hm (conjFn (⇑(f e.1))) q) *
        fourierOnShell hm (⇑(f (P.1 e.1))) q)]
    rfl
  ext G
  have h1 : wightmanDiffDist (freeScalarStandardWightmanField hm) (fun _ => false) (fun _ => 0) G =
      ((freeScalarDiffCand hm n).comp (diffMarginal n)) (diffLift n unitGauss4D G) := by
    rw [hW_eq]; rfl
  rw [h1, ContinuousLinearMap.comp_apply, diffMarginal_diffLift, integral_unitGauss4D, one_smul]

/-- **Exact All-`n` Forward-Tube Euclidean Match for the 4D Free Massive Scalar:**
For EVERY `n : ℕ` and EVERY strictly time-ordered Euclidean configuration `x : Fin (n + 1) → Momentum`
(`∀ k : Fin n, x k.castSucc 0 < x k.succ 0`),
`tubeLaplace n (wightmanDiffDist (freeScalarStandardWightmanField hm) (fun _ => false) (fun _ => 0))
  (euclidWickDiff n x) = ∑ P : Pairing (n + 1), ∏ e : pairsOf P,
    schwinger4D hm (x (P.1 e.1) 0 - x e.1 0) (fun a => x (P.1 e.1) a.succ - x e.1 a.succ)`. -/
theorem tubeLaplace_freeScalar_euclidWickDiff {m : ℝ} (hm : 0 < m) (n : ℕ)
    (x : Fin (n + 1) → Momentum) (hx : ∀ k : Fin n, x k.castSucc 0 < x k.succ 0) :
    tubeLaplace n (wightmanDiffDist (freeScalarStandardWightmanField hm) (fun _ => false) (fun _ => 0))
        (euclidWickDiff n x) =
      ∑ P : Pairing (n + 1), ∏ e : pairsOf P,
        schwinger4D hm (x (P.1 e.1) 0 - x e.1 0) (fun a => x (P.1 e.1) a.succ - x e.1 a.succ) := by
  have hz : euclidWickDiff n x ∈ Spacetime.WightmanTube.ForwardTube n :=
    euclidWickDiff_mem_forwardTube hx
  rw [tubeLaplace, temperedLaplace, dif_pos hz, wightmanDiffDist_freeScalar_eq_cand hm n]
  change ∑ P : Pairing (n + 1),
    ∫ q : pairsOf P → (Fin 3 → ℝ),
      nPointMinkFourierPosCLE n ((nPointMinkFourierPosCLE n).symm (laplaceSchwartz n (euclidWickDiff n x) hz))
        (pairingDiffMom hm P q)
      ∂(Measure.pi fun _ : pairsOf P => onShellMeasure m) = _
  refine Finset.sum_congr rfl fun P _ => ?_
  have hpt (q : pairsOf P → (Fin 3 → ℝ)) :
      nPointMinkFourierPosCLE n ((nPointMinkFourierPosCLE n).symm (laplaceSchwartz n (euclidWickDiff n x) hz))
        (pairingDiffMom hm P q) =
      ∏ e : pairsOf P,
        (Real.exp (-omegaMass m (q e) * |x (P.1 e.1) 0 - x e.1 0|) : ℂ) *
          Complex.exp (-I * ((q e 0 * (x (P.1 e.1) 1 - x e.1 1) +
            q e 1 * (x (P.1 e.1) 2 - x e.1 2) + q e 2 * (x (P.1 e.1) 3 - x e.1 3) : ℝ) : ℂ)) := by
    rw [ContinuousLinearEquiv.apply_symm_apply, laplaceSchwartz_apply]
    have hnbhd : pairingDiffMom hm P q ∈ coneOpenNbhd n 1 := fun k =>
      closedForwardCone_subset_coneOpenNbhd1 zero_lt_one (pairingDiffMom_mem_cone hm P q k)
    rw [coneCutoff, coneCutoffScale_eq_one_of_mem_nbhd hnbhd, one_mul, phaseCLM_apply]
    have htele (e : pairsOf P) :
        ∀ μ : Fin 4,
          (∑ k : Fin n, if e.1.1 ≤ k.1 ∧ k.1 < (P.1 e.1).1 then euclidWickDiff n x k μ else 0) =
            if μ = 0 then I * ((x (P.1 e.1) 0 - x e.1 0 : ℝ) : ℂ)
            else ((x (P.1 e.1) μ - x e.1 μ : ℝ) : ℂ) := by
      intro μ
      have hstep (a b : ℕ) (hab : a ≤ b) (hb : b < n + 1) (g : Fin (n + 1) → ℂ) :
          (∑ k : Fin n, if a ≤ k.1 ∧ k.1 < b then g k.succ - g k.castSucc else 0) =
            g ⟨b, hb⟩ - g ⟨a, by omega⟩ := by
        induction b with
        | zero =>
          have ha0 : a = 0 := by omega
          subst ha0; simp
        | succ b ih =>
          by_cases hab' : a = b + 1
          · subst hab'
            rw [sub_self]
            exact Finset.sum_eq_zero fun k _ => if_neg (by omega)
          · have hsplit (k : Fin n) :
                (if a ≤ k.1 ∧ k.1 < b + 1 then g k.succ - g k.castSucc else 0) =
                (if a ≤ k.1 ∧ k.1 < b then g k.succ - g k.castSucc else 0) +
                (if k.1 = b then g k.succ - g k.castSucc else 0) := by
              by_cases hkb : k.1 = b
              · have h1 : a ≤ k.1 ∧ k.1 < b + 1 := by omega
                have h2 : ¬ (a ≤ k.1 ∧ k.1 < b) := by omega
                rw [if_pos h1, if_neg h2, if_pos hkb, zero_add]
              · have hiff : (a ≤ k.1 ∧ k.1 < b + 1) ↔ (a ≤ k.1 ∧ k.1 < b) := by omega
                rw [if_neg hkb, add_zero]
                exact if_congr hiff rfl rfl
            simp_rw [hsplit, Finset.sum_add_distrib]
            rw [ih (by omega) (by omega)]
            have hb_lt : b < n := by omega
            have hsingle : (∑ k : Fin n, if k.1 = b then g k.succ - g k.castSucc else 0) =
                g ⟨b + 1, hb⟩ - g ⟨b, by omega⟩ := by
              rw [Finset.sum_eq_single ⟨b, hb_lt⟩]
              · simp
              · intro k _ hne; have : k.1 ≠ b := fun h => hne (Fin.ext h); simp [this]
              · intro h; exact absurd (Finset.mem_univ _) h
            rw [hsingle]; ring
      have hlt : e.1.1 < (P.1 e.1).1 := Fin.lt_def.mp (Finset.mem_filter.mp e.2).2
      fin_cases μ
      · simpa [euclidWickDiff, mul_sub, Complex.ofReal_sub] using
          hstep e.1.1 (P.1 e.1).1 hlt.le (P.1 e.1).isLt (fun r => I * (x r 0 : ℂ))
      · simpa [euclidWickDiff, Complex.ofReal_sub] using
          hstep e.1.1 (P.1 e.1).1 hlt.le (P.1 e.1).isLt (fun r => (x r 1 : ℂ))
      · simpa [euclidWickDiff, Complex.ofReal_sub] using
          hstep e.1.1 (P.1 e.1).1 hlt.le (P.1 e.1).isLt (fun r => (x r 2 : ℂ))
      · simpa [euclidWickDiff, Complex.ofReal_sub] using
          hstep e.1.1 (P.1 e.1).1 hlt.le (P.1 e.1).isLt (fun r => (x r 3 : ℂ))
    have hphase : I * ∑ k : Fin n, minkowskiBilinC (ofRealVec (pairingDiffMom hm P q k)) (euclidWickDiff n x k) =
        ∑ e : pairsOf P,
          (((-omegaMass m (q e) * |x (P.1 e.1) 0 - x e.1 0| : ℝ) : ℂ) +
           (-I * ((q e 0 * (x (P.1 e.1) 1 - x e.1 1) +
             q e 1 * (x (P.1 e.1) 2 - x e.1 2) + q e 2 * (x (P.1 e.1) 3 - x e.1 3) : ℝ) : ℂ))) := by
      have hswap : ∑ k : Fin n, minkowskiBilinC (ofRealVec (pairingDiffMom hm P q k)) (euclidWickDiff n x k) =
          ∑ e : pairsOf P, minkowskiBilinC (ofRealVec (onShellFourMom hm (q e)))
            (fun μ => ∑ k : Fin n, if e.1.1 ≤ k.1 ∧ k.1 < (P.1 e.1).1 then euclidWickDiff n x k μ else 0) := by
        have hlin (k : Fin n) :
            minkowskiBilinC (ofRealVec (pairingDiffMom hm P q k)) (euclidWickDiff n x k) =
            ∑ e : pairsOf P,
              if e.1.1 ≤ k.1 ∧ k.1 < (P.1 e.1).1 then
                minkowskiBilinC (ofRealVec (onShellFourMom hm (q e))) (euclidWickDiff n x k)
              else 0 := by
          unfold minkowskiBilinC ofRealVec pairingDiffMom
          simp only [Finset.sum_apply, Complex.ofReal_sum, Finset.sum_mul,
            ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun e _ => ?_
          split_ifs <;> simp
        simp_rw [hlin]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun e _ => ?_
        unfold minkowskiBilinC ofRealVec
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        split_ifs <;> simp
      rw [hswap, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      have hlt_time : x e.1 0 < x (P.1 e.1) 0 := by
        have hmono : ∀ a b : Fin (n + 1), a < b → x a 0 < x b 0 := by
          intro a b hab
          rcases b with ⟨bv, hbv⟩
          induction bv with
          | zero => exact absurd (Fin.lt_def.mp hab) (Nat.not_lt_zero _)
          | succ bv ih =>
            by_cases ha : a.1 = bv
            · have ha' : a = (⟨bv, by omega⟩ : Fin n).castSucc := Fin.ext ha
              have hb' : (⟨bv + 1, hbv⟩ : Fin (n + 1)) = (⟨bv, by omega⟩ : Fin n).succ := Fin.ext rfl
              rw [ha', hb']; exact hx ⟨bv, by omega⟩
            · have hlt' : a < ⟨bv, by omega⟩ :=
                Fin.lt_def.mpr (by have h := Fin.lt_def.mp hab; dsimp only at h ⊢; omega)
              exact (ih (by omega) hlt').trans (hx ⟨bv, by omega⟩)
        exact hmono e.1 (P.1 e.1) (Finset.mem_filter.mp e.2).2
      have habs : |x (P.1 e.1) 0 - x e.1 0| = x (P.1 e.1) 0 - x e.1 0 :=
        abs_of_pos (sub_pos.mpr hlt_time)
      rw [habs]
      unfold minkowskiBilinC ofRealVec
      dsimp only
      rw [htele e 0, htele e 1, htele e 2, htele e 3]
      simp only [↓reduceIte, Fin.reduceEq, onShellFourMom_zero, onShellFourMom_one,
        onShellFourMom_two, onShellFourMom_three]
      push_cast
      linear_combination (omegaMass m (q e) : ℂ) * ((x (P.1 e.1) 0 : ℂ) - (x e.1 0 : ℂ)) * Complex.I_sq
    rw [hphase, Complex.exp_sum]
    refine Finset.prod_congr rfl fun e _ => ?_
    rw [Complex.exp_add, Complex.ofReal_exp]
  simp_rw [hpt]
  rw [MeasureTheory.integral_fintype_prod_eq_prod (μ := fun _ : pairsOf P => onShellMeasure m)
    (f := fun e q => (Real.exp (-omegaMass m q * |x (P.1 e.1) 0 - x e.1 0|) : ℂ) *
      Complex.exp (-I * ((q 0 * (x (P.1 e.1) 1 - x e.1 1) +
        q 1 * (x (P.1 e.1) 2 - x e.1 2) + q 2 * (x (P.1 e.1) 3 - x e.1 3) : ℝ) : ℂ)))]
  refine Finset.prod_congr rfl fun e _ => ?_
  unfold schwinger4D
  rw [← (measurePreserving_neg_onShellMeasure m).integral_comp negFin3Equiv.measurableEmbedding]
  refine integral_congr_ae (ae_of_all _ fun q => ?_)
  have hω : omegaMass m (-q) = omegaMass m q := by
    unfold omegaMass massShellEnergy; simp [Fin.sum_univ_three]
  change (Real.exp (-omegaMass m (-q) * |x (P.1 e.1) 0 - x e.1 0|) : ℂ) *
      Complex.exp (-I * (((-q) 0 * (x (P.1 e.1) 1 - x e.1 1) +
        (-q) 1 * (x (P.1 e.1) 2 - x e.1 2) + (-q) 2 * (x (P.1 e.1) 3 - x e.1 3) : ℝ) : ℂ)) = _
  rw [hω]; congr 2; simp only [Pi.neg_apply]; push_cast; ring

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
