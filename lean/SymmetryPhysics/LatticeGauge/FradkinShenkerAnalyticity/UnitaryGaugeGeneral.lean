/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FradkinShenker.Z2Base
import SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb.Z2SmallBetaBCIndep
import SymmetryPhysics.LatticeGauge.AbelianAndCluster.PolymerFreeEnergyDensity

/-!
# General Unitary-Gauge Equivalence, Tilted Link Measure & Boundary-Condition Free-Energy Bounds

Extends `FradkinShenker/Z2Base.lean` to:

1. **General Gauge-Invariant Observables on `(U, φ)` (`expectGH4D_full_eq_proca`):**
   Every gauge-invariant observable `F : Z2Config4D L → Z2HiggsConfig4D L → ℝ` (including Wilson
   loops, gauge-invariant Higgs links `σ_x U_e σ_y`, plaquettes, and arbitrary local functions
   dressed by Higgs spins via `localGaugeInvObsOfProca`) satisfies `⟨F(U, φ)⟩_GH = ⟨F(U, 0)⟩_Proca`.
2. **Tilted Single-Link Probability Measure (`μZ2Higgs κ`):**
   Defines the exact independent link measure `P(U_e = +1) = e^κ / (2 cosh κ)`,
   `P(U_e = -1) = e^{-κ} / (2 cosh κ)` on `ZMod 2` and proves that `glExpect` with `μZ2Higgs κ`
   and `z2PlaqPhi β` reproduces `expectProca4D` (free BC) and `expectProcaBC4D` (fixed BC)
   identically for all `β, κ ∈ ℝ`.
3. **Fixed Boundary Conditions & Universal Boundary Free-Energy Comparison:**
   Defines finite-box gauge–Higgs and unitary-gauge partition functions under arbitrary fixed
   boundary link configurations `U_bdry` on `E_bdry ⊆ boxBoundaryLinks L` and proves
   `|log Z_BC - log Z_free| ≤ (12 |β| + 2 |κ| + log 2) |E_bdry|`.
4. **4D Volume-Ratio Limits:**
   Proves `|Site4D (L_k)| / ∏ L_k → 1`, `|Link4D (L_k)| / ∏ L_k → 4`, and
   `|boxBoundaryLinks (L_k)| / ∏ L_k → 0` for every sequence of boxes `L_k` with `∀ ρ, L_k ρ → ∞`.
-/

open scoped BigOperators Real ENNReal Topology
open MeasureTheory Filter

namespace SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity

open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo (SiteZ4 LinkZ4 embedSite4D)
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.FradkinShenkerZ2
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb
open SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy.PlaqPolymerSystem4D

noncomputable section

local instance instTopZMod2FS : TopologicalSpace (ZMod 2) := ⊥
local instance instDiscZMod2FS : DiscreteTopology (ZMod 2) := ⟨rfl⟩
local instance instBorelZMod2FS : BorelSpace (ZMod 2) :=
  ⟨le_antisymm
    (fun s _ => MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s))
    (fun _ _ => MeasurableSpace.measurableSet_top)⟩

/-! ### 1. General Gauge-Invariant Observables & Exact Unitary-Gauge Reduction -/

section GeneralUnitaryGauge
variable {L : Fin 4 → ℕ}

/-- Expectation of an arbitrary function `F(U, φ)` in the 4D `ℤ₂` gauge–Higgs model. -/
def expectGH4D_full (L : Fin 4 → ℕ) (β κ : ℝ) (F : Z2Config4D L → Z2HiggsConfig4D L → ℝ) : ℝ :=
  (∑ U : Z2Config4D L, ∑ φ : Z2HiggsConfig4D L, F U φ * boltzmannWeightGH4D β κ U φ) /
    partitionFnGH4D L β κ

/-- Local 0-form `ℤ₂` gauge invariance of an observable `F(U, φ)`. -/
def IsGaugeInvariantGH4D (F : Z2Config4D L → Z2HiggsConfig4D L → ℝ) : Prop :=
  ∀ (g : Z2GaugeTransform4D L) (U : Z2Config4D L) (φ : Z2HiggsConfig4D L),
    F (z2GaugeAct4D g U) (z2HiggsGaugeAct4D g φ) = F U φ

private lemma z2HiggsGaugeAct4D_self (φ : Z2HiggsConfig4D L) :
    z2HiggsGaugeAct4D φ φ = (fun _ => 0) := by
  funext x
  simp only [z2HiggsGaugeAct4D, z2ChargeGaugeAct4D, Nat.cast_one, one_mul, z2_add_self]

/-- **General Unitary-Gauge Reduction:** For EVERY gauge-invariant observable `F(U, φ)` (including
Wilson loops, gauge-invariant Higgs links `φ_x U_e φ_y`, plaquettes, and arbitrary local products),
`⟨F(U, φ)⟩_GH = ⟨F(U, 0)⟩_Proca`. -/
theorem expectGH4D_full_eq_proca (L : Fin 4 → ℕ) (β κ : ℝ)
    (F : Z2Config4D L → Z2HiggsConfig4D L → ℝ) (hInv : IsGaugeInvariantGH4D F) :
    expectGH4D_full L β κ F = expectProca4D L β κ (fun U => F U (fun _ => 0)) := by
  have hNum : (∑ U : Z2Config4D L, ∑ φ : Z2HiggsConfig4D L, F U φ * boltzmannWeightGH4D β κ U φ) =
      (2 : ℝ) ^ Fintype.card (Site4D L) *
        ∑ U : Z2Config4D L, F U (fun _ => 0) * boltzmannWeightProca4D β κ U := by
    rw [Finset.sum_comm]
    have hInner : ∀ φ : Z2HiggsConfig4D L,
        (∑ U : Z2Config4D L, F U φ * boltzmannWeightGH4D β κ U φ) =
          ∑ U : Z2Config4D L, F U (fun _ => 0) * boltzmannWeightProca4D β κ U := fun φ => by
      refine (Fintype.sum_equiv (z2GaugeAct4D_involutive φ).toPerm
        (fun U => F (z2GaugeAct4D φ U) φ * boltzmannWeightGH4D β κ (z2GaugeAct4D φ U) φ)
        (fun U => F U φ * boltzmannWeightGH4D β κ U φ) (fun _ => rfl)).symm.trans ?_
      refine Finset.sum_congr rfl fun U _ => ?_
      have hF : F (z2GaugeAct4D φ U) φ = F U (fun _ => 0) := by
        have h1 := hInv φ (z2GaugeAct4D φ U) φ
        rw [z2GaugeAct4D_involutive φ U, z2HiggsGaugeAct4D_self φ] at h1
        exact h1.symm
      rw [hF, boltzmannWeightGH4D_unitary_gauge]
    simp_rw [hInner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    rw [show (Fintype.card (Z2HiggsConfig4D L) : ℝ) = (2 : ℝ) ^ Fintype.card (Site4D L) by
      simp [Z2HiggsConfig4D, Fintype.card_pi, ZMod.card]]
  rw [expectGH4D_full, expectProca4D, hNum, partitionFnGH4D_eq_unitary_gauge]
  exact mul_div_mul_left _ _ (by positivity)

/-- Gauge-invariant Higgs link observable `σ_{x(e)} U_e σ_{y(e)}`. -/
def higgsLinkObs4D (e : Link4D L) (U : Z2Config4D L) (φ : Z2HiggsConfig4D L) : ℝ :=
  z2Spin (higgsHop4D U φ e)

theorem higgsLinkObs4D_gauge_invariant (e : Link4D L) :
    IsGaugeInvariantGH4D (higgsLinkObs4D e) := fun g U φ => by
  unfold higgsLinkObs4D higgsHop4D z2HiggsGaugeAct4D
  rw [higgsHopCharge4D_gauge_invariant]

/-- Canonical gauge-invariant lift of any ambient local link observable `F : LocalLinkObsG (ZMod 2)`
onto a finite box `[lo, lo + L]`: each box link `U_e` is dressed by `φ_{x(e)} + U_e + φ_{y(e)}`. -/
def localGaugeInvObsOfProca (lo : SiteZ4) (L : Fin 4 → ℕ) (F : LocalLinkObsG (ZMod 2))
    (U : Z2Config4D L) (φ : Z2HiggsConfig4D L) : ℝ :=
  F.fn (extendBoxG lo (fun e => higgsHop4D U φ e) (fun _ => 0))

theorem localGaugeInvObsOfProca_gauge_invariant (lo : SiteZ4) (L : Fin 4 → ℕ)
    (F : LocalLinkObsG (ZMod 2)) :
    IsGaugeInvariantGH4D (localGaugeInvObsOfProca lo L F) := fun g U φ => by
  unfold localGaugeInvObsOfProca
  exact congrArg (fun u : Z2Config4D L => F.fn (extendBoxG lo u (fun _ => 0)))
    (funext fun e => higgsHopCharge4D_gauge_invariant 1 g U φ e)

theorem localGaugeInvObsOfProca_unitary (lo : SiteZ4) (L : Fin 4 → ℕ)
    (F : LocalLinkObsG (ZMod 2)) (U : Z2Config4D L) :
    localGaugeInvObsOfProca lo L F U (fun _ => 0) = F.fn (extendBoxG lo U (fun _ => 0)) := by
  unfold localGaugeInvObsOfProca
  exact congrArg (fun u : Z2Config4D L => F.fn (extendBoxG lo u (fun _ => 0)))
    (funext fun e => by simp [higgsHop4D, higgsHopCharge4D])

theorem expectGH4D_localGaugeInvObs_eq_proca (lo : SiteZ4) (L : Fin 4 → ℕ) (β κ : ℝ)
    (F : LocalLinkObsG (ZMod 2)) :
    expectGH4D_full L β κ (localGaugeInvObsOfProca lo L F) =
      expectProca4D L β κ (fun U => F.fn (extendBoxG lo U (fun _ => 0))) := by
  rw [expectGH4D_full_eq_proca L β κ _ (localGaugeInvObsOfProca_gauge_invariant lo L F)]
  simp_rw [localGaugeInvObsOfProca_unitary]

end GeneralUnitaryGauge

/-! ### 2. Tilted Single-Link Measure `μZ2Higgs κ` & Exact `glExpect` Identification -/

/-- Exact independent single-link probability measure on `ZMod 2` induced by the Higgs term
`exp (κ * z2Spin a) / (2 * cosh κ)` in unitary gauge. -/
def μZ2Higgs (κ : ℝ) : Measure (ZMod 2) :=
  ENNReal.ofReal (Real.exp κ / (2 * Real.cosh κ)) • Measure.dirac (0 : ZMod 2) +
  ENNReal.ofReal (Real.exp (-κ) / (2 * Real.cosh κ)) • Measure.dirac (1 : ZMod 2)

lemma μZ2Higgs_singleton (κ : ℝ) (a : ZMod 2) :
    μZ2Higgs κ {a} = ENNReal.ofReal (Real.exp (κ * z2Spin a) / (2 * Real.cosh κ)) := by
  unfold μZ2Higgs
  rcases z2_cases a with rfl | rfl
  · simp [z2Spin_zero]
  · simp [z2Spin_one]

instance instIsProbabilityμZ2Higgs (κ : ℝ) : IsProbabilityMeasure (μZ2Higgs κ) where
  measure_univ := by
    have hU : (Set.univ : Set (ZMod 2)) = {0} ∪ {1} := by
      ext x; rcases z2_cases x with rfl | rfl <;> simp
    rw [hU, measure_union (by simp) (by simp), μZ2Higgs_singleton, μZ2Higgs_singleton]
    have hnn1 : 0 ≤ Real.exp (κ * z2Spin 0) / (2 * Real.cosh κ) := by positivity
    have hnn2 : 0 ≤ Real.exp (κ * z2Spin 1) / (2 * Real.cosh κ) := by positivity
    rw [← ENNReal.ofReal_add hnn1 hnn2]
    have hSum : Real.exp (κ * z2Spin 0) / (2 * Real.cosh κ) +
        Real.exp (κ * z2Spin 1) / (2 * Real.cosh κ) = 1 := by
      rw [z2Spin_zero, z2Spin_one, mul_one, mul_neg_one, ← add_div, Real.cosh_eq]
      have hPos : Real.exp κ + Real.exp (-κ) ≠ 0 := by positivity
      field_simp [hPos]
    rw [hSum, ENNReal.ofReal_one]

lemma μGLCfg_z2Higgs_singleton {L : Fin 4 → ℕ} (κ : ℝ) (U : GLCfg (boxPlaqLattice L) (ZMod 2)) :
    μGLCfg (boxPlaqLattice L) (μZ2Higgs κ) {U} =
      ENNReal.ofReal (Real.exp (κ * ∑ e : Link4D L, z2Spin (U e)) /
        (2 * Real.cosh κ) ^ Fintype.card (Link4D L)) := by
  unfold μGLCfg
  have hEq : ({U} : Set (GLCfg (boxPlaqLattice L) (ZMod 2))) = Set.univ.pi fun e => ({U e} : Set (ZMod 2)) := by
    ext V; simp [funext_iff]
  rw [hEq, Measure.pi_pi]
  simp_rw [μZ2Higgs_singleton]
  rw [← ENNReal.ofReal_prod_of_nonneg (fun e _ => by positivity),
    Finset.prod_div_distrib, ← Real.exp_sum, ← Finset.mul_sum, Finset.prod_const, Finset.card_univ]
  rfl

lemma integral_μGLCfg_z2Higgs {L : Fin 4 → ℕ} (κ : ℝ) (f : GLCfg (boxPlaqLattice L) (ZMod 2) → ℝ) :
    ∫ U, f U ∂(μGLCfg (boxPlaqLattice L) (μZ2Higgs κ)) =
      (∑ U : Z2Config4D L, f U * Real.exp (κ * ∑ e : Link4D L, z2Spin (U e))) /
        (2 * Real.cosh κ) ^ Fintype.card (Link4D L) := by
  have hFin : IsFiniteMeasure (μGLCfg (boxPlaqLattice L) (μZ2Higgs κ)) := by unfold μGLCfg; infer_instance
  rw [MeasureTheory.integral_fintype (Integrable.of_finite), Finset.sum_div]
  refine Finset.sum_congr rfl fun U _ => ?_
  rw [Measure.real, μGLCfg_z2Higgs_singleton, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  ring

private lemma glWeight_z2PlaqPhi_eq {L : Fin 4 → ℕ} (β : ℝ) (U : Z2Config4D L) :
    glWeight (boxPlaqLattice L) (boxPlaqPerturbOf (z2PlaqPhi β)) U =
      Real.exp (β * ∑ p : Z2D4.Plaq4D L, z2Spin (plaqZ2_4D U p)) /
        (Real.cosh β) ^ Fintype.card (Z2D4.Plaq4D L) := by
  unfold glWeight
  change (∏ p : Z2D4.Plaq4D L, (1 + boxPlaqPerturbOf (z2PlaqPhi β) p U)) = _
  rw [boxPlaqPerturbOf_z2PlaqPhi_eq, Finset.mul_sum, Real.exp_sum,
    show (Real.cosh β) ^ Fintype.card (Z2D4.Plaq4D L) = ∏ _p : Z2D4.Plaq4D L, Real.cosh β by simp,
    ← Finset.prod_div_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  have hC : Real.cosh β ≠ 0 := (Real.cosh_pos β).ne'
  simp only [z2PlaqPerturb]
  rw [exp_mul_z2Spin, Real.tanh_eq_sinh_div_cosh]
  field_simp [hC]

/-- **Exact Small-`β` Measure Identification (Free BC):** On every finite box `[lo, lo + L]` and
every `β, κ ∈ ℝ`, `localBoxExpectFree (μZ2Higgs κ) (z2PlaqPhi β)` equals `expectProca4D L β κ`. -/
theorem localBoxExpectFree_z2Higgs_eq_expectProca4D (lo : SiteZ4) (L : Fin 4 → ℕ) (β κ : ℝ)
    (F : LocalLinkObsG (ZMod 2)) :
    localBoxExpectFree (μZ2Higgs κ) (z2PlaqPhi β) 0 lo L F =
      expectProca4D L β κ (fun U => F.fn (extendBoxG lo U (fun _ => 0))) := by
  unfold localBoxExpectFree glExpect glZ expectProca4D partitionFnProca4D
  rw [integral_μGLCfg_z2Higgs, integral_μGLCfg_z2Higgs]
  have hEach : ∀ U : Z2Config4D L,
      glWeight (boxPlaqLattice L) (boxPlaqPerturbOf (z2PlaqPhi β)) U *
        Real.exp (κ * ∑ e : Link4D L, z2Spin (U e)) =
      boltzmannWeightProca4D β κ U / (Real.cosh β) ^ Fintype.card (Z2D4.Plaq4D L) := fun U => by
    rw [glWeight_z2PlaqPhi_eq, boltzmannWeightProca4D, procaAction4D, Real.exp_add]; ring
  have hNum : (∑ U : Z2Config4D L, F.fn (extendBoxG lo U (fun _ => 0)) *
        glWeight (boxPlaqLattice L) (boxPlaqPerturbOf (z2PlaqPhi β)) U *
        Real.exp (κ * ∑ e : Link4D L, z2Spin (U e))) =
      (∑ U : Z2Config4D L, F.fn (extendBoxG lo U (fun _ => 0)) * boltzmannWeightProca4D β κ U) /
        (Real.cosh β) ^ Fintype.card (Z2D4.Plaq4D L) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun U _ => ?_
    rw [mul_assoc, hEach U]; ring
  have hDen : (∑ U : Z2Config4D L,
        glWeight (boxPlaqLattice L) (boxPlaqPerturbOf (z2PlaqPhi β)) U *
        Real.exp (κ * ∑ e : Link4D L, z2Spin (U e))) =
      (∑ U : Z2Config4D L, boltzmannWeightProca4D β κ U) /
        (Real.cosh β) ^ Fintype.card (Z2D4.Plaq4D L) := by
    rw [Finset.sum_div]; exact Finset.sum_congr rfl fun U _ => hEach U
  rw [hNum, hDen]
  have hc1 : (Real.cosh β) ^ Fintype.card (Z2D4.Plaq4D L) ≠ 0 := (pow_pos (Real.cosh_pos β) _).ne'
  have hc2 : (2 * Real.cosh κ) ^ Fintype.card (Link4D L) ≠ 0 := (pow_pos (by positivity) _).ne'
  field_simp [hc1, hc2]

/-! ### 3. Fixed Boundary Conditions & Boundary-Condition Free-Energy Comparison -/

/-- Fixed-BC unitary-gauge partition function on `[0, L]`, pinning links in `E_bdry` to `U_bdry`
and summing over all remaining link configurations (normalized by `2^{-|E_bdry|}` so that
`E_bdry = ∅` coincides with `partitionFnProca4D`). -/
def partitionFnProcaBC4D (L : Fin 4 → ℕ) (E_bdry : Finset (Link4D L)) (U_bdry : Z2Config4D L)
    (β κ : ℝ) : ℝ :=
  (∑ U : Z2Config4D L, boltzmannWeightProca4D β κ (pinLinks (ℒ := boxPlaqLattice L) E_bdry U_bdry U)) /
    (2 : ℝ) ^ E_bdry.card

/-- Fixed-BC full 4D `ℤ₂` gauge–Higgs partition function `2^{|V|} * Z_Proca_BC`. -/
def partitionFnGHBC4D (L : Fin 4 → ℕ) (E_bdry : Finset (Link4D L)) (U_bdry : Z2Config4D L)
    (β κ : ℝ) : ℝ :=
  (2 : ℝ) ^ Fintype.card (Site4D L) * partitionFnProcaBC4D L E_bdry U_bdry β κ

lemma partitionFnProcaBC4D_pos (L : Fin 4 → ℕ) (E_bdry : Finset (Link4D L)) (U_bdry : Z2Config4D L)
    (β κ : ℝ) : 0 < partitionFnProcaBC4D L E_bdry U_bdry β κ :=
  div_pos (Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => 0, Finset.mem_univ _⟩) (by positivity)

lemma partitionFnProcaBC4D_empty (L : Fin 4 → ℕ) (U_bdry : Z2Config4D L) (β κ : ℝ) :
    partitionFnProcaBC4D L ∅ U_bdry β κ = partitionFnProca4D L β κ := by
  unfold partitionFnProcaBC4D partitionFnProca4D
  simp only [Finset.card_empty, pow_zero, div_one]
  refine Finset.sum_congr rfl fun U _ => ?_
  exact congrArg (boltzmannWeightProca4D β κ) (funext fun e => by
    unfold pinLinks; exact if_neg (Finset.notMem_empty _))

/-- Fixed-BC unitary-gauge expectation matching `localBoxExpectBC (μZ2Higgs κ) (z2PlaqPhi β)`. -/
def expectProcaBC4D (lo : SiteZ4) (L : Fin 4 → ℕ) (E_bdry : Finset (Link4D L))
    (U_bdry : Z2Config4D L) (ω_ext : LinkZ4 → ZMod 2) (β κ : ℝ) (F : LocalLinkObsG (ZMod 2)) : ℝ :=
  (∑ U : Z2Config4D L,
    F.fn (extendBoxG lo (pinLinks (ℒ := boxPlaqLattice L) E_bdry U_bdry U) ω_ext) *
      boltzmannWeightProca4D β κ (pinLinks (ℒ := boxPlaqLattice L) E_bdry U_bdry U)) /
    (∑ U : Z2Config4D L, boltzmannWeightProca4D β κ (pinLinks (ℒ := boxPlaqLattice L) E_bdry U_bdry U))

private lemma sum_zmod2_pin_factor {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (κ : ℝ) (g : (ι → ZMod 2) → ℝ)
    (hg : ∀ U₁ U₂, (∀ e ∉ S, U₁ e = U₂ e) → g U₁ = g U₂) :
    (∑ U : ι → ZMod 2, g U * Real.exp (κ * ∑ e : ι, z2Spin (U e))) =
      (2 * Real.cosh κ) ^ S.card / (2 : ℝ) ^ S.card *
        (∑ U : ι → ZMod 2, g U * Real.exp (κ * ∑ e ∈ Finset.univ \ S, z2Spin (U e))) := by
  classical
  let eqv : (ι → ZMod 2) ≃ ({e : ι // e ∈ S} → ZMod 2) × ({e : ι // e ∉ S} → ZMod 2) :=
    Equiv.piEquivPiSubtypeProd (fun e => e ∈ S) (fun _ => ZMod 2)
  have hSplitExp : ∀ U : ι → ZMod 2,
      Real.exp (κ * ∑ e : ι, z2Spin (U e)) =
        Real.exp (κ * ∑ e ∈ S, z2Spin (U e)) * Real.exp (κ * ∑ e ∈ Finset.univ \ S, z2Spin (U e)) := fun U => by
    rw [← Real.exp_add, ← mul_add, ← Finset.sum_union disjoint_sdiff_self_right,
      Finset.union_sdiff_of_subset (Finset.subset_univ S)]
  have hOutEq : ∀ (U_b : {e : ι // e ∈ S} → ZMod 2) (U_i : {e : ι // e ∉ S} → ZMod 2),
      g (eqv.symm (U_b, U_i)) * Real.exp (κ * ∑ e ∈ Finset.univ \ S, z2Spin (eqv.symm (U_b, U_i) e)) =
      g (eqv.symm (fun _ => 0, U_i)) * Real.exp (κ * ∑ e ∈ Finset.univ \ S, z2Spin (eqv.symm (fun _ => 0, U_i) e)) := by
    intro U_b U_i
    have hOut : ∀ e ∉ S, eqv.symm (U_b, U_i) e = eqv.symm (fun _ => 0, U_i) e := fun e he => by
      simp [eqv, Equiv.piEquivPiSubtypeProd, he]
    rw [hg _ _ hOut]; congr 3
    exact Finset.sum_congr rfl fun e he => by rw [hOut e (Finset.mem_sdiff.mp he).2]
  have hLHS : (∑ U : ι → ZMod 2, g U * Real.exp (κ * ∑ e : ι, z2Spin (U e))) =
      (∑ U_b : {e : ι // e ∈ S} → ZMod 2, Real.exp (κ * ∑ e : {e // e ∈ S}, z2Spin (U_b e))) *
        (∑ U_i : {e : ι // e ∉ S} → ZMod 2,
          g (eqv.symm (fun _ => 0, U_i)) * Real.exp (κ * ∑ e ∈ Finset.univ \ S, z2Spin (eqv.symm (fun _ => 0, U_i) e))) := by
    rw [← Fintype.sum_equiv eqv.symm _ _ (fun _ => rfl), Fintype.sum_prod_type, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun U_b _ => Finset.sum_congr rfl fun U_i _ => ?_
    rw [hSplitExp]
    have hB : (∑ e ∈ S, z2Spin (eqv.symm (U_b, U_i) e)) = ∑ e : {e // e ∈ S}, z2Spin (U_b e) := by
      rw [← Finset.sum_coe_sort S]
      exact Finset.sum_congr rfl fun e _ => by simp [eqv, Equiv.piEquivPiSubtypeProd, e.2]
    rw [hB, ← mul_assoc, mul_right_comm (g _), hOutEq U_b U_i, mul_comm]
  have hRHS : (∑ U : ι → ZMod 2, g U * Real.exp (κ * ∑ e ∈ Finset.univ \ S, z2Spin (U e))) =
      (2 : ℝ) ^ S.card *
        (∑ U_i : {e : ι // e ∉ S} → ZMod 2,
          g (eqv.symm (fun _ => 0, U_i)) * Real.exp (κ * ∑ e ∈ Finset.univ \ S, z2Spin (eqv.symm (fun _ => 0, U_i) e))) := by
    rw [← Fintype.sum_equiv eqv.symm _ _ (fun _ => rfl), Fintype.sum_prod_type]
    have hIn : ∀ U_b : {e : ι // e ∈ S} → ZMod 2,
        (∑ U_i : {e : ι // e ∉ S} → ZMod 2,
          g (eqv.symm (U_b, U_i)) * Real.exp (κ * ∑ e ∈ Finset.univ \ S, z2Spin (eqv.symm (U_b, U_i) e))) =
        ∑ U_i : {e : ι // e ∉ S} → ZMod 2,
          g (eqv.symm (fun _ => 0, U_i)) * Real.exp (κ * ∑ e ∈ Finset.univ \ S, z2Spin (eqv.symm (fun _ => 0, U_i) e)) :=
      fun U_b => Finset.sum_congr rfl fun U_i _ => hOutEq U_b U_i
    have hCardB : (Fintype.card ({e : ι // e ∈ S} → ZMod 2) : ℝ) = (2 : ℝ) ^ S.card := by
      rw [Fintype.card_fun, ZMod.card, Fintype.card_coe]; push_cast; rfl
    simp_rw [hIn]; rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hCardB]
  have hBdrySum : (∑ U_b : {e : ι // e ∈ S} → ZMod 2, Real.exp (κ * ∑ e : {e // e ∈ S}, z2Spin (U_b e))) =
      (2 * Real.cosh κ) ^ S.card := by
    have hProd : ∀ U_b : {e : ι // e ∈ S} → ZMod 2,
        Real.exp (κ * ∑ e : {e // e ∈ S}, z2Spin (U_b e)) = ∏ e : {e // e ∈ S}, Real.exp (κ * z2Spin (U_b e)) := fun U_b => by
      rw [Finset.mul_sum, Real.exp_sum]
    simp_rw [hProd]
    rw [← Fintype.prod_sum (fun (_ : {e : ι // e ∈ S}) (a : ZMod 2) => Real.exp (κ * z2Spin a))]
    simp_rw [sum_exp_mul_z2Spin]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe]
  rw [hLHS, hBdrySum, hRHS]
  have h2 : (2 : ℝ) ^ S.card ≠ 0 := by positivity
  field_simp [h2]

/-- **Exact Fixed-BC Identification:** `localBoxExpectBC (μZ2Higgs κ) (z2PlaqPhi β)` equals
`expectProcaBC4D` identically for every box `[lo, lo + L]`, every `E_bdry`, every `U_bdry`, and
every `β, κ ∈ ℝ`. -/
theorem localBoxExpectBC_z2Higgs_eq_expectProcaBC4D (lo : SiteZ4) (L : Fin 4 → ℕ)
    (E_bdry : Finset (Link4D L)) (U_bdry : Z2Config4D L) (ω_ext : LinkZ4 → ZMod 2) (β κ : ℝ)
    (F : LocalLinkObsG (ZMod 2)) :
    localBoxExpectBC (μZ2Higgs κ) (z2PlaqPhi β) lo L E_bdry U_bdry ω_ext F =
      expectProcaBC4D lo L E_bdry U_bdry ω_ext β κ F := by
  unfold localBoxExpectBC expectProcaBC4D glExpect glZ
  rw [integral_μGLCfg_z2Higgs, integral_μGLCfg_z2Higgs]
  set C_bdry : ℝ := Real.exp (κ * ∑ e ∈ E_bdry, z2Spin (U_bdry e))
  set C_int_w : Z2Config4D L → ℝ := fun U =>
    Real.exp (κ * ∑ e ∈ Finset.univ \ E_bdry, z2Spin (U e))
  set C_pin_p : Z2Config4D L → ℝ := fun U =>
    Real.exp (β * ∑ p : Z2D4.Plaq4D L, z2Spin (plaqZ2_4D (pinLinks (ℒ := boxPlaqLattice L) E_bdry U_bdry U) p))
  have hPinW : ∀ U : Z2Config4D L,
      glWeight (boxPlaqLattice L) (pinPerturb (ℒ := boxPlaqLattice L) E_bdry U_bdry (boxPlaqPerturbOf (z2PlaqPhi β))) U =
        C_pin_p U / (Real.cosh β) ^ Fintype.card (Z2D4.Plaq4D L) := fun U =>
    glWeight_z2PlaqPhi_eq β (pinLinks (ℒ := boxPlaqLattice L) E_bdry U_bdry U)
  have hSplitPin : ∀ U : Z2Config4D L,
      boltzmannWeightProca4D β κ (pinLinks (ℒ := boxPlaqLattice L) E_bdry U_bdry U) =
        C_pin_p U * C_bdry * C_int_w U := fun U => by
    unfold boltzmannWeightProca4D procaAction4D
    rw [Real.exp_add]
    have hSum : ∑ e : Link4D L, z2Spin (pinLinks (ℒ := boxPlaqLattice L) E_bdry U_bdry U e) =
        (∑ e ∈ E_bdry, z2Spin (U_bdry e)) + ∑ e ∈ Finset.univ \ E_bdry, z2Spin (U e) := by
      conv_lhs => rw [← Finset.union_sdiff_of_subset (Finset.subset_univ E_bdry)]
      rw [Finset.sum_union disjoint_sdiff_self_right]
      congr 1
      · exact Finset.sum_congr rfl fun e he => by
          change z2Spin (if e ∈ E_bdry then U_bdry e else U e) = z2Spin (U_bdry e); rw [if_pos he]
      · exact Finset.sum_congr rfl fun e he => by
          change z2Spin (if e ∈ E_bdry then U_bdry e else U e) = z2Spin (U e)
          rw [if_neg (Finset.mem_sdiff.mp he).2]
    rw [hSum, mul_add, Real.exp_add, mul_assoc]
  have hPinDep : ∀ U₁ U₂ : Z2Config4D L, (∀ e ∉ E_bdry, U₁ e = U₂ e) →
      pinLinks (ℒ := boxPlaqLattice L) E_bdry U_bdry U₁ = pinLinks (ℒ := boxPlaqLattice L) E_bdry U_bdry U₂ := by
    intro U₁ U₂ hOut; funext e; unfold pinLinks; split_ifs with he
    · rfl
    · exact hOut e he
  have hNumEq := sum_zmod2_pin_factor E_bdry κ
    (fun U => F.fn (extendBoxG lo (pinLinks (ℒ := boxPlaqLattice L) E_bdry U_bdry U) ω_ext) *
      (C_pin_p U / (Real.cosh β) ^ Fintype.card (Z2D4.Plaq4D L)))
    (fun U₁ U₂ hOut => by simp only [C_pin_p, hPinDep U₁ U₂ hOut])
  have hDenEq := sum_zmod2_pin_factor E_bdry κ
    (fun U => C_pin_p U / (Real.cosh β) ^ Fintype.card (Z2D4.Plaq4D L))
    (fun U₁ U₂ hOut => by simp only [C_pin_p, hPinDep U₁ U₂ hOut])
  simp_rw [hPinW]
  rw [hNumEq, hDenEq]
  have hCb : C_bdry ≠ 0 := (Real.exp_pos _).ne'
  have hSimplN : (∑ U : Z2Config4D L,
      F.fn (extendBoxG lo (pinLinks (ℒ := boxPlaqLattice L) E_bdry U_bdry U) ω_ext) *
        (C_pin_p U / (Real.cosh β) ^ Fintype.card (Z2D4.Plaq4D L)) * C_int_w U) =
      (∑ U : Z2Config4D L,
        F.fn (extendBoxG lo (pinLinks (ℒ := boxPlaqLattice L) E_bdry U_bdry U) ω_ext) *
          boltzmannWeightProca4D β κ (pinLinks (ℒ := boxPlaqLattice L) E_bdry U_bdry U)) /
        (C_bdry * (Real.cosh β) ^ Fintype.card (Z2D4.Plaq4D L)) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun U _ => ?_
    rw [hSplitPin U]; field_simp [hCb]
  have hSimplD : (∑ U : Z2Config4D L,
      (C_pin_p U / (Real.cosh β) ^ Fintype.card (Z2D4.Plaq4D L)) * C_int_w U) =
      (∑ U : Z2Config4D L, boltzmannWeightProca4D β κ (pinLinks (ℒ := boxPlaqLattice L) E_bdry U_bdry U)) /
        (C_bdry * (Real.cosh β) ^ Fintype.card (Z2D4.Plaq4D L)) := by
    rw [Finset.sum_div]; refine Finset.sum_congr rfl fun U _ => ?_
    rw [hSplitPin U]; field_simp [hCb]
  change ((2 * Real.cosh κ) ^ E_bdry.card / 2 ^ E_bdry.card *
      (∑ U : Z2Config4D L, F.fn (extendBoxG lo (pinLinks (ℒ := boxPlaqLattice L) E_bdry U_bdry U) ω_ext) *
        (C_pin_p U / (Real.cosh β) ^ Fintype.card (Z2D4.Plaq4D L)) * C_int_w U) /
      (2 * Real.cosh κ) ^ Fintype.card (Link4D L)) /
    ((2 * Real.cosh κ) ^ E_bdry.card / 2 ^ E_bdry.card *
      (∑ U : Z2Config4D L, (C_pin_p U / (Real.cosh β) ^ Fintype.card (Z2D4.Plaq4D L)) * C_int_w U) /
      (2 * Real.cosh κ) ^ Fintype.card (Link4D L)) = _
  rw [hSimplN, hSimplD]
  have hne1 : (2 * Real.cosh κ) ^ E_bdry.card ≠ 0 := by positivity
  have hne2 : (2 : ℝ) ^ E_bdry.card ≠ 0 := by positivity
  have hne3 : (Real.cosh β) ^ Fintype.card (Z2D4.Plaq4D L) ≠ 0 := (pow_pos (Real.cosh_pos β) _).ne'
  have hne4 : (2 * Real.cosh κ) ^ Fintype.card (Link4D L) ≠ 0 := (pow_pos (by positivity) _).ne'
  field_simp [hCb, hne1, hne2, hne3, hne4]

/-- **Universal Boundary-Condition Free-Energy Comparison:** For EVERY box `L`, EVERY boundary
subset `E_bdry`, EVERY fixed boundary configuration `U_bdry`, and ALL `β, κ ∈ ℝ`,
`|log Z_BC - log Z_free| ≤ (12 |β| + 2 |κ| + log 2) |E_bdry|`. -/
theorem abs_log_partitionFnProcaBC4D_sub_free_le (L : Fin 4 → ℕ)
    (E_bdry : Finset (Link4D L)) (U_bdry : Z2Config4D L) (β κ : ℝ) :
    |Real.log (partitionFnProcaBC4D L E_bdry U_bdry β κ) - Real.log (partitionFnProca4D L β κ)| ≤
      (12 * |β| + 2 * |κ| + Real.log 2) * (E_bdry.card : ℝ) := by
  have hDiffAct : ∀ U : Z2Config4D L,
      |procaAction4D β κ (pinLinks (ℒ := boxPlaqLattice L) E_bdry U_bdry U) - procaAction4D β κ U| ≤
        (12 * |β| + 2 * |κ|) * (E_bdry.card : ℝ) := fun U => by
    set V := pinLinks (ℒ := boxPlaqLattice L) E_bdry U_bdry U
    set P_hit : Finset (Z2D4.Plaq4D L) := E_bdry.biUnion incidentPlaqs4D
    have hPcard : P_hit.card ≤ 6 * E_bdry.card :=
      Finset.card_biUnion_le.trans
        ((Finset.sum_le_sum fun e _ => card_incidentPlaqs4D_le_six e).trans_eq (by simp [mul_comm]))
    have hPlaqDiff : |∑ p : Z2D4.Plaq4D L, (z2Spin (plaqZ2_4D V p) - z2Spin (plaqZ2_4D U p))| ≤ 12 * (E_bdry.card : ℝ) := by
      have hZero : ∀ p : Z2D4.Plaq4D L, p ∉ P_hit → z2Spin (plaqZ2_4D V p) - z2Spin (plaqZ2_4D U p) = 0 := fun p hp => by
        have hEq : plaqZ2_4D V p = plaqZ2_4D U p := Finset.sum_congr rfl fun e he => by
          have heNot : e ∉ E_bdry := fun heE => hp (Finset.mem_biUnion.mpr ⟨e, heE, mem_incidentPlaqs4D_of_mem_edges he⟩)
          change (if e ∈ E_bdry then U_bdry e else U e) = U e; rw [if_neg heNot]
        rw [hEq, sub_self]
      rw [show (∑ p : Z2D4.Plaq4D L, (z2Spin (plaqZ2_4D V p) - z2Spin (plaqZ2_4D U p))) =
          ∑ p ∈ P_hit, (z2Spin (plaqZ2_4D V p) - z2Spin (plaqZ2_4D U p)) from
        (Finset.sum_subset (Finset.subset_univ P_hit) fun p _ hp => hZero p hp).symm]
      calc |∑ p ∈ P_hit, (z2Spin (plaqZ2_4D V p) - z2Spin (plaqZ2_4D U p))|
          ≤ ∑ p ∈ P_hit, |z2Spin (plaqZ2_4D V p) - z2Spin (plaqZ2_4D U p)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _p ∈ P_hit, (2 : ℝ) := Finset.sum_le_sum fun p _ => by
            rcases z2_cases (plaqZ2_4D V p) with h1 | h1 <;> rcases z2_cases (plaqZ2_4D U p) with h2 | h2 <;>
              simp [h1, h2, z2Spin_zero, z2Spin_one] <;> norm_num
        _ = 2 * (P_hit.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ 12 * (E_bdry.card : ℝ) := by
            have hR : (P_hit.card : ℝ) ≤ 6 * (E_bdry.card : ℝ) := by exact_mod_cast hPcard
            linarith
    have hLinkDiff : |∑ e : Link4D L, (z2Spin (V e) - z2Spin (U e))| ≤ 2 * (E_bdry.card : ℝ) := by
      have hZero : ∀ e : Link4D L, e ∉ E_bdry → z2Spin (V e) - z2Spin (U e) = 0 := fun e he => by
        have hV : V e = U e := by change (if e ∈ E_bdry then U_bdry e else U e) = U e; rw [if_neg he]
        rw [hV, sub_self]
      rw [show (∑ e : Link4D L, (z2Spin (V e) - z2Spin (U e))) = ∑ e ∈ E_bdry, (z2Spin (V e) - z2Spin (U e)) from
        (Finset.sum_subset (Finset.subset_univ E_bdry) fun e _ he => hZero e he).symm]
      calc |∑ e ∈ E_bdry, (z2Spin (V e) - z2Spin (U e))|
          ≤ ∑ e ∈ E_bdry, |z2Spin (V e) - z2Spin (U e)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _e ∈ E_bdry, (2 : ℝ) := Finset.sum_le_sum fun e _ => by
            rcases z2_cases (V e) with h1 | h1 <;> rcases z2_cases (U e) with h2 | h2 <;>
              simp [h1, h2, z2Spin_zero, z2Spin_one] <;> norm_num
        _ = 2 * (E_bdry.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]; ring
    have hEq : procaAction4D β κ V - procaAction4D β κ U =
        β * (∑ p : Z2D4.Plaq4D L, (z2Spin (plaqZ2_4D V p) - z2Spin (plaqZ2_4D U p))) +
          κ * (∑ e : Link4D L, (z2Spin (V e) - z2Spin (U e))) := by
      unfold procaAction4D; simp only [Finset.sum_sub_distrib]; ring
    rw [hEq]
    calc |β * _ + κ * _| ≤ |β * _| + |κ * _| := abs_add_le _ _
      _ = |β| * |_| + |κ| * |_| := by rw [abs_mul, abs_mul]
      _ ≤ |β| * (12 * (E_bdry.card : ℝ)) + |κ| * (2 * (E_bdry.card : ℝ)) :=
          add_le_add (mul_le_mul_of_nonneg_left hPlaqDiff (abs_nonneg _)) (mul_le_mul_of_nonneg_left hLinkDiff (abs_nonneg _))
      _ = (12 * |β| + 2 * |κ|) * (E_bdry.card : ℝ) := by ring
  set C : ℝ := (12 * |β| + 2 * |κ|) * (E_bdry.card : ℝ)
  set S_bc : ℝ := ∑ U : Z2Config4D L, boltzmannWeightProca4D β κ (pinLinks (ℒ := boxPlaqLattice L) E_bdry U_bdry U)
  have hSpos : 0 < S_bc := Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨fun _ => 0, Finset.mem_univ _⟩
  have hZpos : 0 < partitionFnProca4D L β κ := partitionFnProca4D_pos L β κ
  have hUp : S_bc ≤ Real.exp C * partitionFnProca4D L β κ := by
    rw [partitionFnProca4D, Finset.mul_sum]
    refine Finset.sum_le_sum fun U _ => ?_
    unfold boltzmannWeightProca4D; rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hDiffAct U)).2])
  have hLo : Real.exp (-C) * partitionFnProca4D L β κ ≤ S_bc := by
    rw [partitionFnProca4D, Finset.mul_sum]
    refine Finset.sum_le_sum fun U _ => ?_
    unfold boltzmannWeightProca4D; rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith [(abs_le.mp (hDiffAct U)).1])
  have hLogS : |Real.log S_bc - Real.log (partitionFnProca4D L β κ)| ≤ C := by
    rw [abs_le]; constructor
    · have h := Real.log_le_log (mul_pos (Real.exp_pos _) hZpos) hLo
      rw [Real.log_mul (Real.exp_pos _).ne' hZpos.ne', Real.log_exp] at h; linarith
    · have h := Real.log_le_log hSpos hUp
      rw [Real.log_mul (Real.exp_pos _).ne' hZpos.ne', Real.log_exp] at h; linarith
  have hLogBC : Real.log (partitionFnProcaBC4D L E_bdry U_bdry β κ) =
      Real.log S_bc - (E_bdry.card : ℝ) * Real.log 2 := by
    unfold partitionFnProcaBC4D
    rw [Real.log_div hSpos.ne' (by positivity), Real.log_pow]
  rw [hLogBC]
  have hLog2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  calc |Real.log S_bc - (E_bdry.card : ℝ) * Real.log 2 - Real.log (partitionFnProca4D L β κ)|
      = |(Real.log S_bc - Real.log (partitionFnProca4D L β κ)) + (-((E_bdry.card : ℝ) * Real.log 2))| := by ring_nf
    _ ≤ |Real.log S_bc - Real.log (partitionFnProca4D L β κ)| + |-((E_bdry.card : ℝ) * Real.log 2)| := abs_add_le _ _
    _ ≤ C + (E_bdry.card : ℝ) * Real.log 2 := by
        rw [abs_neg, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) hLog2)]; linarith
    _ = (12 * |β| + 2 * |κ| + Real.log 2) * (E_bdry.card : ℝ) := by simp only [C]; ring

/-! ### 4. 4D Site, Link & Boundary Volume-Ratio Limits -/

private lemma card_link4D_dir (L : Fin 4 → ℕ) (μ : Fin 4) :
    Fintype.card { v : Site4D L // (v μ).1 < L μ } = ∏ ρ : Fin 4, if ρ = μ then L ρ else L ρ + 1 := by
  classical
  let e : { v : Site4D L // (v μ).1 < L μ } ≃ (∀ ρ : Fin 4, Fin (if ρ = μ then L ρ else L ρ + 1)) :=
    { toFun := fun ⟨v, hμ⟩ ρ =>
        if h : ρ = μ then ⟨(v ρ).1, by rw [if_pos h]; subst h; exact hμ⟩
        else ⟨(v ρ).1, by rw [if_neg h]; exact (v ρ).2⟩
      invFun := fun f =>
        ⟨fun ρ => ⟨(f ρ).1, by have hf := (f ρ).2; split_ifs at hf <;> omega⟩,
         by have hf := (f μ).2; simp only [↓reduceIte] at hf; exact hf⟩
      left_inv := fun ⟨v, _⟩ => Subtype.ext (funext fun ρ => Fin.ext (by by_cases h : ρ = μ <;> simp [h]))
      right_inv := fun f => funext fun ρ => Fin.ext (by by_cases h : ρ = μ <;> simp [h]) }
  rw [Fintype.card_congr e, Fintype.card_pi]; simp

theorem card_link4D_eq_sum (L : Fin 4 → ℕ) :
    Fintype.card (Link4D L) = ∑ μ : Fin 4, ∏ ρ : Fin 4, if ρ = μ then L ρ else L ρ + 1 := by
  classical rw [Fintype.card_sigma]; exact Finset.sum_congr rfl fun μ _ => card_link4D_dir L μ

theorem tendsto_card_site4D_div_volume (LSeq : ℕ → (Fin 4 → ℕ))
    (hGrow : ∀ ρ : Fin 4, Tendsto (fun k => LSeq k ρ) atTop atTop) :
    Tendsto (fun k => (Fintype.card (Site4D (LSeq k)) : ℝ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ))) atTop (𝓝 1) := by
  have hCoord : ∀ ρ : Fin 4, Tendsto (fun k => ((LSeq k ρ + 1 : ℕ) : ℝ) / (LSeq k ρ : ℝ)) atTop (𝓝 1) := fun ρ => by
    have h1 : Tendsto (fun k => (1 : ℝ) + (1 : ℝ) / (LSeq k ρ : ℝ)) atTop (𝓝 1) := by
      simpa only [add_zero, Function.comp_apply] using (tendsto_const_nhds (x := (1 : ℝ))).add
        ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp (hGrow ρ)))
    refine h1.congr' ?_
    filter_upwards [(tendsto_atTop.mp (hGrow ρ)) 1] with k hk
    have hpos : (LSeq k ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast; field_simp [hpos]
  simpa only [Site4D, Fintype.card_pi, Fintype.card_fin, Nat.cast_prod, Finset.prod_const_one,
    Finset.prod_div_distrib] using tendsto_finsetProd _ fun ρ _ => hCoord ρ

theorem tendsto_card_link4D_div_volume (LSeq : ℕ → (Fin 4 → ℕ))
    (hGrow : ∀ ρ : Fin 4, Tendsto (fun k => LSeq k ρ) atTop atTop) :
    Tendsto (fun k => (Fintype.card (Link4D (LSeq k)) : ℝ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ))) atTop (𝓝 4) := by
  have hDir : ∀ μ : Fin 4, Tendsto (fun k => (∏ ρ : Fin 4, ((if ρ = μ then LSeq k ρ else LSeq k ρ + 1 : ℕ) : ℝ)) /
      (∏ ρ : Fin 4, (LSeq k ρ : ℝ))) atTop (𝓝 1) := fun μ => by
    have hCoord : ∀ ρ : Fin 4, Tendsto (fun k => ((if ρ = μ then LSeq k ρ else LSeq k ρ + 1 : ℕ) : ℝ) / (LSeq k ρ : ℝ)) atTop (𝓝 1) := fun ρ => by
      by_cases h : ρ = μ
      · simp only [if_pos h]
        exact tendsto_const_nhds.congr' (by filter_upwards [(tendsto_atTop.mp (hGrow ρ)) 1] with k hk; exact (div_self (Nat.cast_ne_zero.mpr (by omega))).symm)
      · simp only [if_neg h]
        have h1 : Tendsto (fun k => (1 : ℝ) + (1 : ℝ) / (LSeq k ρ : ℝ)) atTop (𝓝 1) := by
          simpa only [add_zero, Function.comp_apply] using (tendsto_const_nhds (x := (1 : ℝ))).add
            ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_natCast_atTop_atTop.comp (hGrow ρ)))
        refine h1.congr' ?_
        filter_upwards [(tendsto_atTop.mp (hGrow ρ)) 1] with k hk
        have hpos : (LSeq k ρ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast; field_simp [hpos]
    simpa only [Finset.prod_const_one, Finset.prod_div_distrib] using tendsto_finsetProd _ fun ρ _ => hCoord ρ
  have hSum := tendsto_finsetSum (Finset.univ : Finset (Fin 4)) fun μ _ => hDir μ
  have h4 : (∑ _μ : Fin 4, (1 : ℝ)) = 4 := by norm_num
  rw [h4] at hSum
  exact hSum.congr fun k => by
    rw [card_link4D_eq_sum, Nat.cast_sum, Finset.sum_div]
    exact Finset.sum_congr rfl fun μ _ => by rw [Nat.cast_prod]

theorem card_boxBoundaryLinks_le (L : Fin 4 → ℕ) :
    ((boxBoundaryLinks L).card : ℝ) / ((boxSites L).card : ℝ) ≤
      4 * ∑ ρ : Fin 4, (2 * (2 : ℝ)) / ((L ρ + 1 : ℕ) : ℝ) := by
  have hSub : boxBoundaryLinks L ⊆ (Finset.univ : Finset (Link4D L)).filter (fun e => embedSite4D e.2.1 ∈ boundarySites L 2) := fun e he => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_sdiff.mpr ⟨Finset.mem_image.mpr ⟨e.2.1, Finset.mem_univ _, rfl⟩, fun hInt => ?_⟩⟩
    rcases (Finset.mem_filter.mp he).2 with ⟨ρ, hρ⟩; have hρI := (Finset.mem_filter.mp hInt).2 ρ
    simp only [embedSite4D] at hρI; rcases hρ with h0 | hL | ⟨_, hL1⟩ <;> omega
  have hCard : (boxBoundaryLinks L).card ≤ 4 * (boundarySites L 2).card := by
    let f : Link4D L → Fin 4 × SiteZ4 := fun e => (e.1, embedSite4D e.2.1)
    have hfInj : Function.Injective f := fun ⟨μ₁, ⟨v₁, _⟩⟩ ⟨μ₂, ⟨v₂, _⟩⟩ h => by
      have hμ : μ₁ = μ₂ := congrArg Prod.fst h; subst hμ; have hv := embedSite4D_injective L (congrArg Prod.snd h); subst hv; rfl
    calc (boxBoundaryLinks L).card ≤ ((Finset.univ : Finset (Fin 4)) ×ˢ boundarySites L 2).card :=
          Finset.card_le_card_of_injOn f (fun e he => Finset.mem_product.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (hSub he)).2⟩) (fun _ _ _ _ h => hfInj h)
      _ = 4 * (boundarySites L 2).card := by rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  have hBpos : (0 : ℝ) < ((boxSites L).card : ℝ) := by rw [card_boxSites]; positivity
  calc ((boxBoundaryLinks L).card : ℝ) / ((boxSites L).card : ℝ)
      ≤ (4 * ((boundarySites L 2).card : ℝ)) / ((boxSites L).card : ℝ) := div_le_div_of_nonneg_right (by exact_mod_cast hCard) hBpos.le
    _ = 4 * (((boundarySites L 2).card : ℝ) / ((boxSites L).card : ℝ)) := by ring
    _ ≤ 4 * ∑ ρ : Fin 4, (2 * (2 : ℝ)) / ((L ρ + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left (by simpa using card_boundarySites_div_le L 2) (by norm_num)

theorem tendsto_card_boxBoundaryLinks_div_volume (LSeq : ℕ → (Fin 4 → ℕ))
    (hGrow : ∀ ρ : Fin 4, Tendsto (fun k => LSeq k ρ) atTop atTop) :
    Tendsto (fun k => ((boxBoundaryLinks (LSeq k)).card : ℝ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ))) atTop (𝓝 0) := by
  have hB0 : Tendsto (fun k => 4 * ∑ ρ : Fin 4, (2 * (2 : ℝ)) / ((LSeq k ρ + 1 : ℕ) : ℝ)) atTop (𝓝 0) := by
    have hT : ∀ ρ : Fin 4, Tendsto (fun k => (2 * (2 : ℝ)) / ((LSeq k ρ + 1 : ℕ) : ℝ)) atTop (𝓝 0) := fun ρ =>
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp ((tendsto_add_atTop_nat 1).comp (hGrow ρ)))
    simpa only [Finset.sum_const_zero, mul_zero] using (tendsto_finsetSum _ fun ρ _ => hT ρ).const_mul 4
  have hDivSites : Tendsto (fun k => ((boxBoundaryLinks (LSeq k)).card : ℝ) / ((boxSites (LSeq k)).card : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun k => div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (fun k => card_boxBoundaryLinks_le (LSeq k)) hB0
  have hRatio : Tendsto (fun k => ((boxSites (LSeq k)).card : ℝ) / (∏ ρ : Fin 4, (LSeq k ρ : ℝ))) atTop (𝓝 1) := by
    simpa only [card_boxSites, Site4D, Fintype.card_pi, Fintype.card_fin] using tendsto_card_site4D_div_volume LSeq hGrow
  have hMul := hDivSites.mul hRatio; rw [zero_mul] at hMul
  exact hMul.congr' (Filter.Eventually.of_forall fun k => by
    dsimp only; have hPos : ((boxSites (LSeq k)).card : ℝ) ≠ 0 := by rw [card_boxSites]; positivity
    field_simp [hPos])

end
end SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity
