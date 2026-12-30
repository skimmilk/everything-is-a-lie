/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import EverythingIsALie.Occam.Core.PrefixFreeKraft
import EverythingIsALie.Occam.Runs.FlavorNeutrinoOccam.NeutrinoTwoZeroOccam
import EverythingIsALie.Occam.Runs.FlavorNeutrinoOccam.QuarkWeakBasisNNI
import EverythingIsALie.Occam.Runs.FlavorNeutrinoOccam.QuarkFritzschAndGST

/-!
# Unified Quark & Neutrino Flavor Texture Occam Audit

Combines the quark-sector (`Obs 10`) and neutrino-sector (`Obs 8 = Obs (5 + 3)` / `Obs (6 + 2)`)
output-side parameter counts, PDG 2024 / NuFIT 6.0 / DESI DR2 data tests, and constructive
self-delimiting Kraft description-length accounting (`Occam/Core/PrefixFreeKraft.lean`):

1. **Explicitly Named Observable Vectors (`Obs 15`, `Obs (15 + 3)`, `Obs (16 + 2)`):**
   - `obs15MeasuredNames`: 6 quark masses + 4 CKM + 5 well-measured neutrino oscillation observables.
   - `obs18Measured15Future3Names`: `Obs 15` plus 3 weak/unmeasured/future neutrino observables
     `(δ_CP, Σm_ν, m_{ββ}²)`.
   - `obs18Measured16Future2Names`: 6 quark + 4 CKM + 6 neutrino oscillation (including weakly
     constrained `δ_CP`) plus 2 unmeasured future observables `(Σm_ν, m_{ββ}²)`.
2. **Combined Output-Side Parameter & Tested-vs-Future Split (`combined_flavor_obs18_parameter_table`):**
   - `SM₃ + 3 ν_R` (unconstrained): `params = 18`, `testedPred = 0`, `futurePred = 0`, `volume ≠ 0`.
   - `SM₃ + NNI (8 basis zeros) + 3 ν_R`: `params = 18`, `testedPred = 0`, `futurePred = 0`,
     `volume ≠ 0` (basis-removable zeros predict nothing).
   - `SM₃ + 4-Zero Hermitian + 3 ν_R`: `params = 18`, `testedPred = 0`, `futurePred = 0`,
     `volume ≠ 0` (4 Hermitian zeros alone predict nothing).
   - `SM₃ + Weinberg–GST + 3 ν_R`: `params = 17`, `testedPred = 1`, `futurePred = 0`, `volume = 0`.
   - `SM₃ + 5-Zero Hermitian (RRR) + 3 ν_R`: `9` quark params (`1` tested prediction), `paramDim ≤ 17`,
     `volume = 0`.
   - `SM₃ + 6-Zero Hermitian Fritzsch + 3 ν_R`: `8` quark params (`2` tested predictions),
     `paramDim ≤ 16`, `volume = 0`, **FALSIFIED by PDG 2024 `|V_cb|`** (`≥ 16.5σ`, `χ² ≥ 272.25`).
   - `SM₃ + A₁` and `SM₃ + A₂`: `params = 15`, `testedPred = 0` on the `15` well-measured
     observables (`testedPred = 1` on `Obs (16 + 2)` with weak `δ_CP`), and `futurePred = 3` on
     `Obs (15 + 3)` (`δ_CP`, `.modelInferred` ΛCDM `Σm_ν`, cosmology-independent `m_{ββ} = 0`).
3. **Constructive Prefix-Free Kraft Description-Length Audit (`flavor_occam_kraft_verdict`):**
   Charges real prefix-free bits for basis zeros, Hermiticity, and choosing 2 zeros out of 6
   symmetric Majorana entries (`C(6, 2) = 15`, `+4` post-hoc texture-selection bits). Proves:
   - NNI and 4-zero Hermitian are strictly Occam-dominated by unconstrained `SM₃ + 3 ν_R`;
   - 6-zero Hermitian Fritzsch fails PDG 2024 `|V_cb|` (`χ² ≥ 272.25 > 11.83`);
   - `A₁`/`A₂` (the `2` survivors out of `15` for **Normal Ordering under a `.modelInferred`
     flat `ΛCDM` mass-sum bound**, with `3` excluded by oscillation data alone and `10` under
     Normal Ordering + `.modelInferred` `ΛCDM`) pay `+4` extra bits (`6 > 2`, `16×` smaller
     `α`-share), so on tested-only `Obs 15` they do not beat `SM₃ + 3 ν_R`, whereas on the
     future-testable view (`Obs 18`) they make `3` sharp falsifiable predictions.
-/

open MeasureTheory Set Filter Topology
open EverythingIsALie.Data EverythingIsALie.Parameters EverythingIsALie.Predictivity
open EverythingIsALie.Likelihood EverythingIsALie.Occam
open EverythingIsALie.Occam.FlavorNeutrinoOccam

namespace EverythingIsALie.Occam.Runs.FlavorNeutrinoOccam

/-! ### 1. Explicitly Named Combined Observable Vectors (`Obs 15`, `Obs (15 + 3)`, `Obs (16 + 2)`) -/

/-- Exact coordinate names of the 15 well-measured quark + neutrino oscillation observables. -/
def obs15MeasuredNames : Fin 15 → String :=
  !["m_u", "m_c", "m_t", "m_d", "m_s", "m_b",
    "|V_us|^2", "|V_cb|^2", "|V_ub|^2", "J_CP",
    "Delta_m2_21", "Delta_m2_31", "theta_12", "theta_23", "theta_13"]

/-- Exact coordinate names of `Obs (15 + 3)`: 15 well-measured observables + 3 weak/future
neutrino observables (`delta_CP`, `sum_m_nu`, `m_bb^2`). -/
def obs18Measured15Future3Names : Fin (15 + 3) → String :=
  !["m_u", "m_c", "m_t", "m_d", "m_s", "m_b",
    "|V_us|^2", "|V_cb|^2", "|V_ub|^2", "J_CP",
    "Delta_m2_21", "Delta_m2_31", "theta_12", "theta_23", "theta_13",
    "delta_CP", "sum_m_nu", "m_bb^2"]

/-- Exact coordinate names of `Obs (16 + 2)`: 10 quark + 6 oscillation (incl. weakly constrained
`delta_CP`) + 2 unmeasured future neutrino observables (`sum_m_nu`, `m_bb^2`). -/
def obs18Measured16Future2Names : Fin (16 + 2) → String := obs18Measured15Future3Names

/-! ### 2. Product-Observable `paramDim` and Lebesgue Volume Lemmas -/

/-- Concatenate `x : Obs a` and `y : Obs b` into `Obs (a + b)`. -/
def joinObs {a b : ℕ} (x : Obs a) (y : Obs b) : Obs (a + b) :=
  fun i => if h : i.1 < a then x ⟨i.1, h⟩ else y ⟨i.1 - a, by omega⟩

/-- Left coordinate projection `Obs (a + b) → Obs a`. -/
def splitLeft {a b : ℕ} (z : Obs (a + b)) : Obs a :=
  fun i => z ⟨i.1, by omega⟩

/-- Right coordinate projection `Obs (a + b) → Obs b`. -/
def splitRight {a b : ℕ} (z : Obs (a + b)) : Obs b :=
  fun j => z ⟨a + j.1, by omega⟩

/-- Cartesian product of observable loci `S₁ ⊆ Obs a` and `S₂ ⊆ Obs b` inside `Obs (a + b)`. -/
def prodObs {a b : ℕ} (S₁ : Set (Obs a)) (S₂ : Set (Obs b)) : Set (Obs (a + b)) :=
  {z | splitLeft z ∈ S₁ ∧ splitRight z ∈ S₂}

/-- Continuous linear map `(x, y) ↦ joinObs x y`. -/
def joinObsCLM (a b : ℕ) : (Obs a × Obs b) →L[ℝ] Obs (a + b) :=
  ContinuousLinearMap.pi fun i =>
    if h : i.1 < a then
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin a => ℝ) ⟨i.1, h⟩).comp
        (ContinuousLinearMap.fst ℝ (Obs a) (Obs b))
    else
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin b => ℝ) ⟨i.1 - a, by omega⟩).comp
        (ContinuousLinearMap.snd ℝ (Obs a) (Obs b))

/-- Continuous linear map `Obs (a + b) →L[ℝ] Obs a × Obs b`. -/
def splitObsCLM (a b : ℕ) : Obs (a + b) →L[ℝ] (Obs a × Obs b) :=
  (ContinuousLinearMap.pi fun i : Fin a =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (a + b) => ℝ) ⟨i.1, by omega⟩).prod
  (ContinuousLinearMap.pi fun j : Fin b =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (a + b) => ℝ) ⟨a + j.1, by omega⟩)

private lemma split_joinObs {a b : ℕ} (x : Obs a) (y : Obs b) :
    splitLeft (joinObs x y) = x ∧ splitRight (joinObs x y) = y := by
  constructor <;> ext i
  · simp [splitLeft, joinObs, i.isLt]
  · simp only [splitRight, joinObs]
    have hnot : ¬ (a + i.1 < a) := by omega
    simp only [hnot, ↓reduceDIte]; congr 1; ext; simp

private lemma join_splitObs {a b : ℕ} (z : Obs (a + b)) :
    joinObs (splitLeft z) (splitRight z) = z := by
  ext i; simp only [joinObs, splitLeft, splitRight]
  by_cases h : i.1 < a
  · simp [h]
  · simp only [h, ↓reduceDIte]; congr 1; ext; simp; omega

private lemma paramDim_prodObs_le {a b : ℕ} (S₁ : Set (Obs a)) (S₂ : Set (Obs b)) :
    paramDim (prodObs S₁ S₂) ≤ paramDim S₁ + paramDim S₂ := by
  obtain ⟨ι₁, hι₁, s₁, g₁, hg₁, hcov₁⟩ := paramDim_spec S₁
  obtain ⟨ι₂, hι₂, s₂, g₂, hg₂, hcov₂⟩ := paramDim_spec S₂
  refine paramDim_le_of_sweptBy ⟨ι₁ × ι₂, inferInstance,
    fun p => prodObs (s₁ p.1) (s₂ p.2),
    fun p x => joinObs (g₁ p.1 (splitLeft x)) (g₂ p.2 (splitRight x)),
    fun p => ?_, fun z hz => ?_⟩
  · have hL : DifferentiableOn ℝ (fun x : Obs (paramDim S₁ + paramDim S₂) => g₁ p.1 (splitLeft x))
        (prodObs (s₁ p.1) (s₂ p.2)) :=
      (hg₁ p.1).comp ((ContinuousLinearMap.fst ℝ _ _).comp (splitObsCLM _ _)).differentiableOn
        fun x hx => hx.1
    have hR : DifferentiableOn ℝ (fun x : Obs (paramDim S₁ + paramDim S₂) => g₂ p.2 (splitRight x))
        (prodObs (s₁ p.1) (s₂ p.2)) :=
      (hg₂ p.2).comp ((ContinuousLinearMap.snd ℝ _ _).comp (splitObsCLM _ _)).differentiableOn
        fun x hx => hx.2
    have hEq : (fun x : Obs (paramDim S₁ + paramDim S₂) =>
        joinObs (g₁ p.1 (splitLeft x)) (g₂ p.2 (splitRight x))) =
        (joinObsCLM a b) ∘ fun x => (g₁ p.1 (splitLeft x), g₂ p.2 (splitRight x)) := by
      funext x; ext i; simp only [Function.comp_apply, joinObs, joinObsCLM,
        ContinuousLinearMap.pi_apply]
      split_ifs <;> rfl
    dsimp only; rw [hEq]
    exact (joinObsCLM a b).differentiable.comp_differentiableOn (hL.prodMk hR)
  · obtain ⟨i₁, x₁, hx₁, hgx₁⟩ := mem_iUnion.1 (hcov₁ hz.1)
    obtain ⟨i₂, x₂, hx₂, hgx₂⟩ := mem_iUnion.1 (hcov₂ hz.2)
    refine mem_iUnion.2 ⟨(i₁, i₂), joinObs x₁ x₂, ?_, ?_⟩
    · simp only [prodObs, Set.mem_ofPred_eq, (split_joinObs x₁ x₂).1, (split_joinObs x₁ x₂).2]
      exact ⟨hx₁, hx₂⟩
    · simp only [(split_joinObs x₁ x₂).1, (split_joinObs x₁ x₂).2, hgx₁, hgx₂, join_splitObs]

private lemma volume_prodObs_ne_zero {a b : ℕ} {S₁ : Set (Obs a)} {S₂ : Set (Obs b)}
    (h₁ : volume S₁ ≠ 0) (h₂ : volume S₂ ≠ 0) :
    volume (prodObs S₁ S₂) ≠ 0 := by
  let p : Fin (a + b) → Prop := fun i => i.1 < a
  let eL : {i : Fin (a + b) // p i} ≃ Fin a :=
    { toFun := fun i => ⟨i.1.1, i.2⟩
      invFun := fun j => ⟨⟨j.1, by omega⟩, j.isLt⟩
      left_inv := fun i => by ext; rfl
      right_inv := fun j => by ext; rfl }
  let eR : {i : Fin (a + b) // ¬ p i} ≃ Fin b :=
    { toFun := fun i => ⟨i.1.1 - a, by have := i.2; dsimp [p] at this; omega⟩
      invFun := fun j => ⟨⟨a + j.1, by omega⟩, by dsimp [p]; omega⟩
      left_inv := fun i => by ext; simp; have := i.2; dsimp [p] at this; omega
      right_inv := fun j => by ext; simp }
  let eSub := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Fin (a + b) => ℝ) p
  let eProd := (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eL).prodCongr
    (MeasurableEquiv.piCongrLeft (fun _ => ℝ) eR)
  let e : Obs (a + b) ≃ᵐ Obs a × Obs b := eSub.trans eProd
  have hmpSub : MeasurePreserving eSub volume volume :=
    volume_preserving_piEquivPiSubtypeProd (fun _ : Fin (a + b) => ℝ) p
  have hmpProd : MeasurePreserving eProd volume volume :=
    (volume_measurePreserving_piCongrLeft (fun _ => ℝ) eL).prod
      (volume_measurePreserving_piCongrLeft (fun _ => ℝ) eR)
  have hmp : MeasurePreserving e volume volume := hmpProd.comp hmpSub
  have hPre : prodObs S₁ S₂ = e ⁻¹' (S₁ ×ˢ S₂) := by
    ext z
    have hL : (e z).1 = splitLeft z := by
      ext i; rfl
    have hR : (e z).2 = splitRight z := by
      ext j
      change MeasurableEquiv.piCongrLeft (fun _ => ℝ) eR (fun x => z x.1) j = z ⟨a + j.1, by omega⟩
      rw [MeasurableEquiv.coe_piCongrLeft, Equiv.piCongrLeft_apply_eq_cast]; rfl
    simp [prodObs, hL, hR]
  rw [hPre, hmp.measure_preimage_equiv, Measure.volume_eq_prod, Measure.prod_prod]
  exact mul_ne_zero h₁ h₂

private lemma paramDim_prodObs_eq_full {a b : ℕ} {S₁ : Set (Obs a)} {S₂ : Set (Obs b)}
    (h₁ : volume S₁ ≠ 0) (h₂ : volume S₂ ≠ 0) :
    paramDim (prodObs S₁ S₂) = a + b :=
  paramDim_eq_of_volume_ne_zero (volume_prodObs_ne_zero h₁ h₂)

private lemma splitMeasured15_prodObs {S₁ : Set (Obs 10)} {S₂ : Set (Obs 8)} :
    (fun z : Obs (15 + 3) => (fun i : Fin 15 => z ⟨i.1, by omega⟩)) '' prodObs (a := 10) (b := 8) S₁ S₂ =
      prodObs (a := 10) (b := 5) S₁ ((fun y : Obs (5 + 3) => (fun j : Fin 5 => y ⟨j.1, by omega⟩)) '' S₂) := by
  ext w; constructor
  · rintro ⟨z, ⟨hz1, hz2⟩, rfl⟩
    refine ⟨?_, splitRight (a := 10) (b := 8) z, hz2, ?_⟩
    · convert hz1 using 1; ext i; simp [splitLeft]
    · ext j; simp [splitRight]
  · rintro ⟨hw1, y, hy2, hyEq⟩
    refine ⟨joinObs (a := 10) (b := 8) (splitLeft (a := 10) (b := 5) w) y,
      ⟨by simpa [(split_joinObs (splitLeft (a := 10) (b := 5) w) y).1] using hw1,
       by simpa [(split_joinObs (splitLeft (a := 10) (b := 5) w) y).2] using hy2⟩, ?_⟩
    · ext i
      by_cases hi : i.1 < 10
      · simp [joinObs, splitLeft, hi]
      · have h5 : i.1 - 10 < 5 := by omega
        have hEq := congrFun hyEq ⟨i.1 - 10, h5⟩
        have hidx : (⟨10 + (i.1 - 10), by omega⟩ : Fin 15) = i := by ext; simp; omega
        simp only [joinObs, hi, ↓reduceDIte]
        simpa [splitRight, hidx] using hEq

/-! ### 3. Combined `Obs 18 = Obs (15 + 3)` and `Obs (16 + 2)` Output-Side Parameter Table -/

/-- Combined `SM₃ + 3 ν_R` (unconstrained quark + unconstrained 3-Majorana) locus in `Obs 18`. -/
noncomputable def locusSM3Unconstrained18 : Set (Obs (15 + 3)) :=
  prodObs (a := 10) (b := 8) (smQuark10Map '' D_Quark10) (obs9ToPhys8 '' A1PhysRegion)

/-- Combined `SM₃ + NNI (8 basis zeros) + 3 ν_R` locus in `Obs 18`. -/
noncomputable def locusNNIUnconstrained18 : Set (Obs (15 + 3)) :=
  prodObs (a := 10) (b := 8) NNIRealizableObs10 (obs9ToPhys8 '' A1PhysRegion)

/-- Combined `SM₃ + 4-Zero Hermitian + 3 ν_R` locus in `Obs 18`. -/
noncomputable def locusHerm4ZeroUnconstrained18 : Set (Obs (15 + 3)) :=
  prodObs (a := 10) (b := 8) (herm4ZeroObs10Map '' D_Herm4Zero) (obs9ToPhys8 '' A1PhysRegion)

/-- Combined `SM₃ + Weinberg–GST + 3 ν_R` locus in `Obs 18`. -/
noncomputable def locusGSTUnconstrained18 : Set (Obs (15 + 3)) :=
  prodObs (a := 10) (b := 8) (gstObs10Map '' D_GST10) (obs9ToPhys8 '' A1PhysRegion)

/-- Combined `SM₃ + 5-Zero Hermitian (RRR) + 3 ν_R` locus in `Obs 18`. -/
noncomputable def locusHerm5ZeroUnconstrained18 : Set (Obs (15 + 3)) :=
  prodObs (a := 10) (b := 8) (herm5ZeroObs10Map '' D_Herm5Zero) (obs9ToPhys8 '' A1PhysRegion)

/-- Combined `SM₃ + 6-Zero Hermitian Fritzsch + 3 ν_R` locus in `Obs 18`. -/
noncomputable def locusFritzsch6ZeroUnconstrained18 : Set (Obs (15 + 3)) :=
  prodObs (a := 10) (b := 8) (fritzsch6ZeroObs10Map '' D_Fritzsch6Zero) (obs9ToPhys8 '' A1PhysRegion)

/-- Combined `SM₃ + A₁` (unconstrained quarks + neutrino `A₁` two-zero Majorana) locus in `Obs 18`. -/
noncomputable def locusSM3WithA1_18 : Set (Obs (15 + 3)) :=
  prodObs (a := 10) (b := 8) (smQuark10Map '' D_Quark10) (obs9ToPhys8 '' A1PhysicalLocus)

/-- Combined `SM₃ + A₂` (unconstrained quarks + neutrino `A₂` two-zero Majorana) locus in `Obs 18`. -/
noncomputable def locusSM3WithA2_18 : Set (Obs (15 + 3)) :=
  prodObs (a := 10) (b := 8) (smQuark10Map '' D_Quark10) (obs9ToPhys8 '' A2PhysicalLocus)

/-- Helper proving the exact `(15 + 3)` and `(16 + 2)` parameter/prediction split for
`SM₃ + A_k` (`k ∈ {1, 2}`). -/
private lemma sm3_with_twoZero_obs18_split {L : Set (Obs 9)}
    (hDim8 : paramDim (obs9ToPhys8 '' L) = 5)
    (hVol5 : volume (obs9ToMeasured5 '' L) ≠ 0) :
    let S18 : Set (Obs (15 + 3)) := prodObs (a := 10) (b := 8) (smQuark10Map '' D_Quark10) (obs9ToPhys8 '' L)
    let proj15 : Obs (15 + 3) → Obs 15 := fun z i => z ⟨i.1, by omega⟩
    let proj16 : Obs (15 + 3) → Obs 16 := fun z i => z ⟨i.1, by omega⟩
    paramDim S18 = 15 ∧
    18 - paramDim S18 = 3 ∧
    volume S18 = 0 ∧
    paramDim (proj15 '' S18) = 15 ∧
    15 - paramDim (proj15 '' S18) = 0 ∧
    paramDim (proj16 '' S18) = 15 ∧
    16 - paramDim (proj16 '' S18) = 1 := by
  intro S18 proj15 proj16
  have hSM := nni_quark_obs10_zero_predictions.1
  have hLe : paramDim S18 ≤ 15 := by
    have h1 := paramDim_prodObs_le (a := 10) (b := 8) (smQuark10Map '' D_Quark10) (obs9ToPhys8 '' L)
    have hSM1 : paramDim (smQuark10Map '' D_Quark10) = 10 := hSM.1
    rw [hSM1, hDim8] at h1; exact h1
  have hEq5 : ∀ x, (fun j : Fin 5 => obs9ToPhys8 x ⟨j.1, by omega⟩) = obs9ToMeasured5 x := fun x => by
    ext j; fin_cases j <;> rfl
  have hImg5 : (fun y : Obs (5 + 3) => (fun j : Fin 5 => y ⟨j.1, by omega⟩)) '' (obs9ToPhys8 '' L) =
      obs9ToMeasured5 '' L := by
    ext v; simp [Set.image_image, hEq5]
  have hProj15Eq : proj15 '' S18 = prodObs (a := 10) (b := 5) (smQuark10Map '' D_Quark10) (obs9ToMeasured5 '' L) := by
    rw [show proj15 '' S18 = _ from splitMeasured15_prodObs, hImg5]
  have hDim15 : paramDim (proj15 '' S18) = 15 := by
    rw [hProj15Eq]; exact paramDim_prodObs_eq_full hSM.2.2 hVol5
  let clm15 : Obs (15 + 3) →L[ℝ] Obs 15 :=
    ContinuousLinearMap.pi fun i : Fin 15 =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (15 + 3) => ℝ) ⟨i.1, by omega⟩
  let clm16 : Obs (15 + 3) →L[ℝ] Obs 16 :=
    ContinuousLinearMap.pi fun i : Fin 16 =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (15 + 3) => ℝ) ⟨i.1, by omega⟩
  let clm16to15 : Obs 16 →L[ℝ] Obs 15 :=
    ContinuousLinearMap.pi fun i : Fin 15 =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 16 => ℝ) ⟨i.1, by omega⟩
  have hGe : 15 ≤ paramDim S18 := by
    have h1 := paramDim_image_le S18 clm15.differentiable
    change paramDim (proj15 '' S18) ≤ paramDim S18 at h1; omega
  have hDim18 : paramDim S18 = 15 := le_antisymm hLe hGe
  have hDim16Le : paramDim (proj16 '' S18) ≤ 15 := by
    have h1 := paramDim_image_le S18 clm16.differentiable
    change paramDim (proj16 '' S18) ≤ paramDim S18 at h1; omega
  have hDim16Ge : 15 ≤ paramDim (proj16 '' S18) := by
    have h1 := paramDim_image_le (proj16 '' S18) clm16to15.differentiable
    have hcomp : clm16to15 '' (proj16 '' S18) = proj15 '' S18 := by
      ext v; simp [Set.image_image, clm16to15, proj16, proj15]
    rw [hcomp, hDim15] at h1; exact h1
  have hDim16 : paramDim (proj16 '' S18) = 15 := le_antisymm hDim16Le hDim16Ge
  exact ⟨hDim18, by omega, volume_eq_zero_of_paramDim_lt (by omega),
    hDim15, by omega, hDim16, by omega⟩

/-- **Combined `Obs 18` Output-Side Parameter & Tested-vs-Future Prediction Table:**
Certifies the exact output-side parameter counts and Lebesgue volumes for all combined
quark + neutrino models on `Obs (15 + 3)` and `Obs (16 + 2)`. -/
theorem combined_flavor_obs18_parameter_table :
    let proj15 : Obs (15 + 3) → Obs 15 := fun z i => z ⟨i.1, by omega⟩
    let proj16 : Obs (15 + 3) → Obs 16 := fun z i => z ⟨i.1, by omega⟩
    (paramDim locusSM3Unconstrained18 = 18 ∧ volume locusSM3Unconstrained18 ≠ 0) ∧
    (paramDim locusNNIUnconstrained18 = 18 ∧ volume locusNNIUnconstrained18 ≠ 0) ∧
    (paramDim locusHerm4ZeroUnconstrained18 = 18 ∧ volume locusHerm4ZeroUnconstrained18 ≠ 0) ∧
    (paramDim locusGSTUnconstrained18 = 17 ∧ volume locusGSTUnconstrained18 = 0) ∧
    (paramDim locusHerm5ZeroUnconstrained18 ≤ 17 ∧ volume locusHerm5ZeroUnconstrained18 = 0) ∧
    (paramDim locusFritzsch6ZeroUnconstrained18 ≤ 16 ∧ volume locusFritzsch6ZeroUnconstrained18 = 0) ∧
    (paramDim locusSM3WithA1_18 = 15 ∧ 18 - paramDim locusSM3WithA1_18 = 3 ∧
      volume locusSM3WithA1_18 = 0 ∧
      paramDim (proj15 '' locusSM3WithA1_18) = 15 ∧ 15 - paramDim (proj15 '' locusSM3WithA1_18) = 0 ∧
      paramDim (proj16 '' locusSM3WithA1_18) = 15 ∧ 16 - paramDim (proj16 '' locusSM3WithA1_18) = 1) ∧
    (paramDim locusSM3WithA2_18 = 15 ∧ 18 - paramDim locusSM3WithA2_18 = 3 ∧
      volume locusSM3WithA2_18 = 0 ∧
      paramDim (proj15 '' locusSM3WithA2_18) = 15 ∧ 15 - paramDim (proj15 '' locusSM3WithA2_18) = 0 ∧
      paramDim (proj16 '' locusSM3WithA2_18) = 15 ∧ 16 - paramDim (proj16 '' locusSM3WithA2_18) = 1) := by
  have hQ := nni_quark_obs10_zero_predictions
  have h4 := herm4Zero_quark_obs10_params_and_zero_predictions
  have h5 := herm5Zero_quark_obs10_params_and_one_prediction
  have hGST := gst_quark_obs10_params_one_prediction_and_pdg2024_witness
  have h6 := fritzsch6Zero_quark_obs10_params_and_two_predictions
  have hNu := a1_a2_tested_vs_future_predictions
  have hNuU := hNu.2.2
  have hGST17 : paramDim locusGSTUnconstrained18 = 17 := by
    have hLe : paramDim locusGSTUnconstrained18 ≤ 17 := by
      have h1 := paramDim_prodObs_le (a := 10) (b := 8) (gstObs10Map '' D_GST10) (obs9ToPhys8 '' A1PhysRegion)
      have hG1 : paramDim (gstObs10Map '' D_GST10) = 9 := hGST.1
      have hN1 : paramDim (obs9ToPhys8 '' A1PhysRegion) = 8 := hNuU.1
      rw [hG1, hN1] at h1; exact h1
    let drop6_18 : Obs (15 + 3) →L[ℝ] Obs (9 + 8) :=
      ContinuousLinearMap.pi fun i : Fin (9 + 8) =>
        if hi : i.1 < 6 then
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (15 + 3) => ℝ) ⟨i.1, by omega⟩
        else
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (15 + 3) => ℝ) ⟨i.1 + 1, by omega⟩
    have hImg : drop6_18 '' locusGSTUnconstrained18 =
        prodObs (a := 9) (b := 8) D_GST10 (obs9ToPhys8 '' A1PhysRegion) := by
      ext w; constructor
      · rintro ⟨z, ⟨⟨p, hp, hgp⟩, hz2⟩, rfl⟩
        refine ⟨?_, ?_⟩
        · convert hp using 1
          ext i
          have hE : ∀ k : Fin 10, z ⟨k.1, by omega⟩ = gstObs10Map p k := fun k =>
            (congrFun hgp k).symm
          fin_cases i
          · simpa [splitLeft, drop6_18, gstObs10Map] using hE 0
          · simpa [splitLeft, drop6_18, gstObs10Map] using hE 1
          · simpa [splitLeft, drop6_18, gstObs10Map] using hE 2
          · simpa [splitLeft, drop6_18, gstObs10Map] using hE 3
          · simpa [splitLeft, drop6_18, gstObs10Map] using hE 4
          · simpa [splitLeft, drop6_18, gstObs10Map] using hE 5
          · simpa [splitLeft, drop6_18, gstObs10Map] using hE 7
          · simpa [splitLeft, drop6_18, gstObs10Map] using hE 8
          · simpa [splitLeft, drop6_18, gstObs10Map] using hE 9
        · convert hz2 using 1; ext j
          have hnot : ¬ (9 + j.1 < 6) := by omega
          simp [splitRight, drop6_18, hnot]; congr 1; ext; simp; omega
      · rintro ⟨hw1, hw2⟩
        refine ⟨joinObs (a := 10) (b := 8) (gstObs10Map (splitLeft (a := 9) (b := 8) w))
          (splitRight (a := 9) (b := 8) w), ⟨⟨splitLeft (a := 9) (b := 8) w, hw1, ?_⟩, ?_⟩, ?_⟩
        · exact ((split_joinObs (gstObs10Map (splitLeft (a := 9) (b := 8) w))
            (splitRight (a := 9) (b := 8) w)).1).symm
        · simpa [(split_joinObs (gstObs10Map (splitLeft (a := 9) (b := 8) w))
            (splitRight (a := 9) (b := 8) w)).2] using hw2
        · ext i; fin_cases i <;>
            simp [drop6_18, joinObs, splitLeft, splitRight, gstObs10Map]
    have hOpenGST : IsOpen D_GST10 :=
      (isOpen_lt continuous_const (continuous_apply 0)).inter <|
      (isOpen_lt (continuous_apply 0) (continuous_apply 1)).inter <|
      (isOpen_lt (continuous_apply 1) (continuous_apply 2)).inter <|
      (isOpen_lt continuous_const (continuous_apply 3)).inter <|
      (isOpen_lt (continuous_apply 3) (continuous_apply 4)).inter
        (isOpen_lt (continuous_apply 4) (continuous_apply 5))
    obtain ⟨pW, hpW, _⟩ := hGST.2.2.2
    have hVolGST : volume D_GST10 ≠ 0 :=
      (Measure.measure_pos_of_mem_nhds volume (hOpenGST.mem_nhds hpW)).ne'
    have hGe : 17 ≤ paramDim locusGSTUnconstrained18 := by
      have h1 := paramDim_image_le locusGSTUnconstrained18 drop6_18.differentiable
      rw [hImg, paramDim_prodObs_eq_full hVolGST hNuU.2.2.1] at h1; exact h1
    exact le_antisymm hLe hGe
  have h5Le : paramDim locusHerm5ZeroUnconstrained18 ≤ 17 := by
    have h1 := paramDim_prodObs_le (a := 10) (b := 8) (herm5ZeroObs10Map '' D_Herm5Zero) (obs9ToPhys8 '' A1PhysRegion)
    have h5d : paramDim (herm5ZeroObs10Map '' D_Herm5Zero) = 9 := h5.1
    have hNd : paramDim (obs9ToPhys8 '' A1PhysRegion) = 8 := hNuU.1
    rw [h5d, hNd] at h1; exact h1
  have h6Le : paramDim locusFritzsch6ZeroUnconstrained18 ≤ 16 := by
    have h1 := paramDim_prodObs_le (a := 10) (b := 8) (fritzsch6ZeroObs10Map '' D_Fritzsch6Zero) (obs9ToPhys8 '' A1PhysRegion)
    have h6d : paramDim (fritzsch6ZeroObs10Map '' D_Fritzsch6Zero) = 8 := h6.1
    have hNd : paramDim (obs9ToPhys8 '' A1PhysRegion) = 8 := hNuU.1
    rw [h6d, hNd] at h1; exact h1
  have hA1 := sm3_with_twoZero_obs18_split hNu.1.2.1.1 hNu.1.1.2.2
  have hA2 := sm3_with_twoZero_obs18_split hNu.2.1.2.1.1 hNu.2.1.1.2.2
  exact ⟨⟨paramDim_prodObs_eq_full (a := 10) (b := 8) hQ.1.2.2 hNuU.2.2.1,
      volume_prodObs_ne_zero (a := 10) (b := 8) hQ.1.2.2 hNuU.2.2.1⟩,
    ⟨paramDim_prodObs_eq_full (a := 10) (b := 8) hQ.2.2.2 hNuU.2.2.1,
      volume_prodObs_ne_zero (a := 10) (b := 8) hQ.2.2.2 hNuU.2.2.1⟩,
    ⟨paramDim_prodObs_eq_full (a := 10) (b := 8) h4.2.2 hNuU.2.2.1,
      volume_prodObs_ne_zero (a := 10) (b := 8) h4.2.2 hNuU.2.2.1⟩,
    ⟨hGST17, volume_eq_zero_of_paramDim_lt (by omega)⟩,
    ⟨h5Le, volume_eq_zero_of_paramDim_lt (by omega)⟩,
    ⟨h6Le, volume_eq_zero_of_paramDim_lt (by omega)⟩,
    hA1, hA2⟩

/-! ### 4. Constructive Prefix-Free Kraft Encoder & Post-Hoc Texture-Selection Audit -/

/-- Quark-sector texture hypotheses audited on `Obs 10`. -/
inductive QuarkTextureSpec where
  | unconstrained
  | nniBasisZeros
  | herm4Zero
  | weinbergGST
  | herm5ZeroRRR
  | fritzsch6Zero
  deriving DecidableEq, Repr

/-- Neutrino-sector texture hypotheses audited on `Obs 8` (unconstrained 3-Majorana vs. any of
the `C(6, 2) = 15` symmetric two-zero Majorana textures). -/
inductive NeutrinoTextureSpec where
  | unconstrainedMajorana
  | twoZero (cls : TwoZeroClass)
  deriving DecidableEq, Repr

/-- Combined flavor + neutrino model specification. -/
abbrev FlavorModelSpec := QuarkTextureSpec × NeutrinoTextureSpec

/-- Prefix-free encoder for `QuarkTextureSpec`:
- `unconstrained`: `1` bit (`[false]`)
- `nniBasisZeros`: `2` bits (`[true, false]`, `+1` bit for basis-removable zeros)
- `herm4Zero`, `weinbergGST`, `herm5ZeroRRR`, `fritzsch6Zero`: `4` bits each (`+3` bits for
  Hermiticity / structural texture constraints). -/
def quarkTextureEncoder : PrefixFreeEncoder QuarkTextureSpec :=
  (unitEncoder.sum (unitEncoder.sum ((unitEncoder.sum unitEncoder).sum
      (unitEncoder.sum unitEncoder)))).comap
    (fun
      | .unconstrained => Sum.inl ()
      | .nniBasisZeros => Sum.inr (Sum.inl ())
      | .herm4Zero => Sum.inr (Sum.inr (Sum.inl (Sum.inl ())))
      | .weinbergGST => Sum.inr (Sum.inr (Sum.inl (Sum.inr ())))
      | .herm5ZeroRRR => Sum.inr (Sum.inr (Sum.inr (Sum.inl ())))
      | .fritzsch6Zero => Sum.inr (Sum.inr (Sum.inr (Sum.inr ()))))
    (fun a b h => by cases a <;> cases b <;> first | rfl | cases h)

/-- Prefix-free 4-bit fixed-width encoder for the `15 = C(6, 2)` symmetric two-zero Majorana
textures (`⌈log₂ 15⌉ = 4` bits). -/
def twoZeroClassIndex : TwoZeroClass → Fin 15
  | .A1 => 0  | .A2 => 1  | .B1 => 2  | .B2 => 3  | .B3 => 4
  | .B4 => 5  | .C  => 6  | .D1 => 7  | .D2 => 8  | .E1 => 9
  | .E2 => 10 | .E3 => 11 | .F1 => 12 | .F2 => 13 | .F3 => 14

private lemma twoZeroClassIndex_inj : Function.Injective twoZeroClassIndex := by
  intro a b h; cases a <;> cases b <;> first | rfl | simp [twoZeroClassIndex] at h

/-- Fixed 4-bit prefix-free encoder on `TwoZeroClass` (`2^4 = 16 ≥ 15`). -/
def twoZeroClassEncoder : PrefixFreeEncoder TwoZeroClass where
  encode c := natToBitsFixed 4 (twoZeroClassIndex c).1
  prefixFree a b h := by
    have heq : natToBitsFixed 4 (twoZeroClassIndex a).1 =
        natToBitsFixed 4 (twoZeroClassIndex b).1 :=
      IsPrefix.eq_of_length_eq h (by simp [natToBitsFixed_length])
    have hdec := congrArg bitsToNatLSB heq
    rw [bitsToNatLSB_natToBitsFixed, bitsToNatLSB_natToBitsFixed,
      Nat.mod_eq_of_lt (lt_trans (twoZeroClassIndex a).isLt (by decide)),
      Nat.mod_eq_of_lt (lt_trans (twoZeroClassIndex b).isLt (by decide))] at hdec
    exact twoZeroClassIndex_inj (Fin.ext hdec)

/-- Prefix-free encoder for `NeutrinoTextureSpec`:
- `unconstrainedMajorana`: `1` bit (`[false]`)
- `twoZero c`: `5` bits (`true :: 4-bit index of c ∈ Fin 15`, charging `+4` post-hoc
  texture-selection bits for choosing 2 zeros out of 6 symmetric entries!). -/
def neutrinoTextureEncoder : PrefixFreeEncoder NeutrinoTextureSpec :=
  (unitEncoder.sum twoZeroClassEncoder).comap
    (fun | .unconstrainedMajorana => Sum.inl () | .twoZero c => Sum.inr c)
    (fun a b h => by cases a <;> cases b <;> simp_all)

/-- Joint self-delimiting prefix-free encoder for combined quark + neutrino models. -/
def flavorModelEncoder : PrefixFreeEncoder FlavorModelSpec :=
  quarkTextureEncoder.prod neutrinoTextureEncoder

/-- Duplicate-free audited menu of the 8 headline combined quark + neutrino models. -/
def flavorAuditMenu : List FlavorModelSpec :=
  [(.unconstrained, .unconstrainedMajorana),
   (.nniBasisZeros, .unconstrainedMajorana),
   (.herm4Zero, .unconstrainedMajorana),
   (.weinbergGST, .unconstrainedMajorana),
   (.herm5ZeroRRR, .unconstrainedMajorana),
   (.fritzsch6Zero, .unconstrainedMajorana),
   (.unconstrained, .twoZero .A1),
   (.unconstrained, .twoZero .A2)]

/-- **Unified Prefix-Free Kraft Occam Verdict for Quark & Neutrino Flavor Textures:**
1. Exact self-delimiting Kraft inequality (`∑ 2^{-L(m)} ≤ 1`) and strictly positive remaining
   infinite-tail budget `remainingAlphaOf flavorModelEncoder (1/20) flavorAuditMenu > 0`.
2. Exact bit-length penalties and `α`-share reductions at `α₀ = 0.05`:
   - `SM₃ + 3 ν_R`: `L = 2` bits (`alphaShare = 1/80`).
   - `SM₃ + NNI + 3 ν_R`: `L = 3 > 2` bits (`0` predictions ⇒ strictly Occam-dominated!).
   - `SM₃ + 4-Zero Hermitian + 3 ν_R`: `L = 5 > 2` bits (`0` predictions ⇒ strictly Occam-dominated!).
   - `SM₃ + Weinberg–GST / 5-Zero RRR + 3 ν_R`: `L = 5` bits (`+1` tested prediction).
   - `SM₃ + 6-Zero Fritzsch + 3 ν_R`: `L = 5` bits (`+2` tested predictions, **FALSIFIED** by PDG 2024 `|V_cb|`).
   - `SM₃ + A₁` and `SM₃ + A₂`: `L = 6 = 2 + 4` bits (`+4` post-hoc texture-selection bits ⇒
     `16×` smaller `alphaShare = 1/1280`): on tested-only `Obs 15` they make `0` tested
     predictions and do not beat `SM₃ + 3 ν_R`, whereas on future-testable `Obs 18` they make
     `3` sharp predictions (`δ_CP`, `.modelInferred` ΛCDM `Σm_ν ∈ (0.0625, 0.0642) eV`, and
     cosmology-independent `m_{ββ} = 0`). -/
theorem flavor_occam_kraft_verdict :
    flavorAuditMenu.Nodup ∧
    (flavorAuditMenu.map fun m => (2 : ℚ)⁻¹ ^ flavorModelEncoder.descLen m).sum ≤ 1 ∧
    0 < remainingAlphaOf flavorModelEncoder (1 / 20) flavorAuditMenu ∧
    flavorModelEncoder.descLen (.unconstrained, .unconstrainedMajorana) = 2 ∧
    flavorModelEncoder.descLen (.nniBasisZeros, .unconstrainedMajorana) = 3 ∧
    flavorModelEncoder.descLen (.herm4Zero, .unconstrainedMajorana) = 5 ∧
    flavorModelEncoder.descLen (.weinbergGST, .unconstrainedMajorana) = 5 ∧
    flavorModelEncoder.descLen (.herm5ZeroRRR, .unconstrainedMajorana) = 5 ∧
    flavorModelEncoder.descLen (.fritzsch6Zero, .unconstrainedMajorana) = 5 ∧
    flavorModelEncoder.descLen (.unconstrained, .twoZero .A1) = 6 ∧
    flavorModelEncoder.descLen (.unconstrained, .twoZero .A2) = 6 ∧
    alphaShare flavorModelEncoder (1 / 20) (.unconstrained, .twoZero .A1) =
      alphaShare flavorModelEncoder (1 / 20) (.unconstrained, .unconstrainedMajorana) / 16 ∧
    alphaShare flavorModelEncoder (1 / 20) (.nniBasisZeros, .unconstrainedMajorana) <
      alphaShare flavorModelEncoder (1 / 20) (.unconstrained, .unconstrainedMajorana) ∧
    alphaShare flavorModelEncoder (1 / 20) (.herm4Zero, .unconstrainedMajorana) <
      alphaShare flavorModelEncoder (1 / 20) (.unconstrained, .unconstrainedMajorana) := by
  have hnd : flavorAuditMenu.Nodup := by decide
  have hKraft : (flavorAuditMenu.map fun m => (2 : ℚ)⁻¹ ^ flavorModelEncoder.descLen m).sum ≤ 1 :=
    kraft_sum_list_le_one flavorModelEncoder hnd
  have hLenSM : flavorModelEncoder.descLen (.unconstrained, .unconstrainedMajorana) = 2 := by decide
  have hLenNNI : flavorModelEncoder.descLen (.nniBasisZeros, .unconstrainedMajorana) = 3 := by decide
  have hLen4Z : flavorModelEncoder.descLen (.herm4Zero, .unconstrainedMajorana) = 5 := by decide
  have hLenGST : flavorModelEncoder.descLen (.weinbergGST, .unconstrainedMajorana) = 5 := by decide
  have hLen5Z : flavorModelEncoder.descLen (.herm5ZeroRRR, .unconstrainedMajorana) = 5 := by decide
  have hLen6Z : flavorModelEncoder.descLen (.fritzsch6Zero, .unconstrainedMajorana) = 5 := by decide
  have hLenA1 : flavorModelEncoder.descLen (.unconstrained, .twoZero .A1) = 6 := by decide
  have hLenA2 : flavorModelEncoder.descLen (.unconstrained, .twoZero .A2) = 6 := by decide
  refine ⟨hnd, hKraft, ?_, hLenSM, hLenNNI, hLen4Z, hLenGST, hLen5Z, hLen6Z, hLenA1, hLenA2,
    ?_, ?_, ?_⟩
  · unfold remainingAlphaOf flavorAuditMenu
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      hLenSM, hLenNNI, hLen4Z, hLenGST, hLen5Z, hLen6Z, hLenA1, hLenA2]
    norm_num
  · simp [alphaShare, hLenA1, hLenSM]; norm_num
  · simp [alphaShare, hLenNNI, hLenSM]; norm_num
  · simp [alphaShare, hLen4Z, hLenSM]; norm_num

end EverythingIsALie.Occam.Runs.FlavorNeutrinoOccam
