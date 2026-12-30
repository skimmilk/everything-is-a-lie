/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D.Q1PolymerDecay
import SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap.PlaquettePerturbExpansion

/-!
# Box-Cell Bijection & Tilted `U(1)` Higgs Measure Bridge

Connects the free-boundary cubical box model `u1ChargeQUnitaryZ (Lplus1 L) 1 β κ` on `BoxCell`
to the finite-box plaquette perturbation engine `PlaquettePerturbExpansion` (`Link4D L`, `Plaq4D' L`):

1. **Tilted Single-Link Probability Measure `μU1Higgs κ`:** Defined as the density
   `exp(κ cos u) / z1HiggsR κ` with respect to `u1HaarMeasure`, with exact product-measure
   integral identity `integral_pi_μU1Higgs`.
2. **Canonical Cubical Bijections (`boxCell1EquivLink4D`, `boxCell2EquivPlaq4D`):** For
   `Lplus1 L := fun ρ => L ρ + 1`, identifies `BoxCell (Lplus1 L) 1 ≃ Link4D L` and
   `BoxCell (Lplus1 L) 2 ≃ Z2D4.Plaq4D L` while preserving oriented plaquette holonomies
   (`boxPlaqAngle_eq_plaqAngle4D`).
3. **Exact Finite-Box Partition-Function & Expectation Identifications:**
   `u1Charge1UnitaryZ_eq_ppZ` and `u1Charge1UnitaryExpect_eq_ppExpect`.
-/

open scoped BigOperators Real Topology NNReal ENNReal
open Set Metric Filter Complex MeasureTheory

namespace SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D

open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy
open SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity
open SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
open SymmetryPhysics.LatticeGauge.SU2D4Coupled
open SymmetryPhysics.LatticeGauge.U1D4Strong
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1Coulomb

noncomputable section

/-! ### 1. Tilted Single-Link `U(1)` Higgs Probability Measure `μU1Higgs` -/

/-- Single-link tilted probability measure `exp(κ cos u) / z1HiggsR κ` on `U1`. -/
def μU1Higgs (κ : ℝ) : Measure U1 :=
  u1HaarMeasure.withDensity fun u => ENNReal.ofReal (Real.exp (κ * u1Cos u) / z1HiggsR κ)

instance instIsProbability_μU1Higgs (κ : ℝ) : IsProbabilityMeasure (μU1Higgs κ) := by
  refine ⟨?_⟩
  rw [μU1Higgs, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
  have hCont : Continuous (fun u : U1 => Real.exp (κ * u1Cos u) / z1HiggsR κ) :=
    (Real.continuous_exp.comp (continuous_const.mul continuous_u1Cos)).div_const _
  have hInt : Integrable (fun u : U1 => Real.exp (κ * u1Cos u) / z1HiggsR κ) u1HaarMeasure :=
    hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← ofReal_integral_eq_lintegral_ofReal hInt
      (Filter.Eventually.of_forall fun u => div_nonneg (Real.exp_pos _).le (z1HiggsR_pos κ).le),
    integral_div, show ∫ u : U1, Real.exp (κ * u1Cos u) ∂u1HaarMeasure = z1HiggsR κ from rfl,
    div_self (z1HiggsR_pos κ).ne', ENNReal.ofReal_one]

lemma measure_pi_μU1Higgs_eq {ι : Type*} [Fintype ι] (κ : ℝ) :
    (Measure.pi fun _ : ι => μU1Higgs κ) =
      (Measure.pi fun _ : ι => u1HaarMeasure).withDensity fun U =>
        ENNReal.ofReal ((∏ e : ι, Real.exp (κ * u1Cos (U e))) / (z1HiggsR κ) ^ Fintype.card ι) := by
  have hZpos : 0 < z1HiggsR κ := z1HiggsR_pos κ
  have hwCont : Continuous (fun u : U1 => Real.exp (κ * u1Cos u)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_u1Cos)
  refine Measure.pi_eq (μ := fun _ : ι => μU1Higgs κ) fun s hs => ?_
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs), ← lintegral_indicator (MeasurableSet.univ_pi hs)]
  have hprodR : ∀ U : ι → U1,
      (Set.univ.pi s).indicator
        (fun U => (∏ e : ι, Real.exp (κ * u1Cos (U e))) / (z1HiggsR κ) ^ Fintype.card ι) U =
        ∏ e : ι, (s e).indicator (fun u => Real.exp (κ * u1Cos u) / z1HiggsR κ) (U e) := fun U => by
    by_cases hU : U ∈ Set.univ.pi s
    · rw [Set.indicator_of_mem hU,
        show (∏ e : ι, Real.exp (κ * u1Cos (U e))) / (z1HiggsR κ) ^ Fintype.card ι =
          ∏ e : ι, (Real.exp (κ * u1Cos (U e)) / z1HiggsR κ) by
          rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]]
      exact Finset.prod_congr rfl fun e _ =>
        (Set.indicator_of_mem (hU e (Set.mem_univ e)) (fun u => Real.exp (κ * u1Cos u) / z1HiggsR κ)).symm
    · rw [Set.indicator_of_notMem hU]
      have hEx : ∃ e : ι, U e ∉ s e := by by_contra hAll; push Not at hAll; exact hU fun e _ => hAll e
      rcases hEx with ⟨e₀, he₀⟩
      exact (Finset.prod_eq_zero (Finset.mem_univ e₀)
        (Set.indicator_of_notMem he₀ (fun u => Real.exp (κ * u1Cos u) / z1HiggsR κ))).symm
  have hnn1 : ∀ (e : ι) (u : U1), 0 ≤ (s e).indicator (fun u => Real.exp (κ * u1Cos u) / z1HiggsR κ) u :=
    fun _ _ => Set.indicator_nonneg (fun _ _ => div_nonneg (Real.exp_pos _).le hZpos.le) _
  have hInd : ∀ U : ι → U1,
      (Set.univ.pi s).indicator (fun U => ENNReal.ofReal ((∏ e : ι, Real.exp (κ * u1Cos (U e))) /
        (z1HiggsR κ) ^ Fintype.card ι)) U =
      ENNReal.ofReal (∏ e : ι, (s e).indicator (fun u => Real.exp (κ * u1Cos u) / z1HiggsR κ) (U e)) :=
    fun U => by rw [← hprodR U]; by_cases hU : U ∈ Set.univ.pi s <;> simp [hU]
  have hint : Integrable (fun U : ι → U1 =>
      ∏ e : ι, (s e).indicator (fun u => Real.exp (κ * u1Cos u) / z1HiggsR κ) (U e))
      (Measure.pi fun _ : ι => u1HaarMeasure) :=
    Integrable.fintype_prod (μ := fun _ : ι => u1HaarMeasure) fun e =>
      ((hwCont.div_const _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator (hs e)
  simp_rw [hInd]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun U => Finset.prod_nonneg fun e _ => hnn1 e (U e)),
    MeasureTheory.integral_fintype_prod_eq_prod
      (f := fun (e : ι) (u : U1) => (s e).indicator (fun u => Real.exp (κ * u1Cos u) / z1HiggsR κ) u),
    ENNReal.ofReal_prod_of_nonneg fun e _ => integral_nonneg fun u => hnn1 e u]
  refine Finset.prod_congr rfl fun e _ => ?_
  rw [ofReal_integral_eq_lintegral_ofReal
      (((hwCont.div_const _).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).indicator (hs e))
      (Filter.Eventually.of_forall fun u => hnn1 e u),
    μU1Higgs, withDensity_apply _ (hs e), ← lintegral_indicator (hs e)]
  exact lintegral_congr fun u => by by_cases hu : u ∈ s e <;> simp [hu]

lemma integral_pi_μU1Higgs {ι : Type*} [Fintype ι] (κ : ℝ) (F : (ι → U1) → ℝ) :
    ∫ U, F U ∂(Measure.pi fun _ : ι => μU1Higgs κ) =
      ((z1HiggsR κ) ^ Fintype.card ι)⁻¹ *
        ∫ U, (∏ e : ι, Real.exp (κ * u1Cos (U e))) * F U ∂(Measure.pi fun _ : ι => u1HaarMeasure) := by
  have hZpos : 0 < z1HiggsR κ := z1HiggsR_pos κ
  have hm : Measurable (fun U : ι → U1 =>
      ENNReal.ofReal ((∏ e : ι, Real.exp (κ * u1Cos (U e))) / (z1HiggsR κ) ^ Fintype.card ι)) :=
    ENNReal.continuous_ofReal.measurable.comp
      ((continuous_finsetProd _ fun e _ =>
        Real.continuous_exp.comp (continuous_const.mul (continuous_u1Cos.comp (continuous_apply e)))).div_const _).measurable
  rw [measure_pi_μU1Higgs_eq κ,
    integral_withDensity_eq_integral_toReal_smul hm (Filter.Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    ← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) (pow_nonneg hZpos.le _)),
    smul_eq_mul, div_eq_inv_mul, mul_assoc]

lemma integral_μLinkCfg_u1Higgs (L : Fin 4 → ℕ) (κ : ℝ) (F : LinkCfg U1 L → ℝ) :
    ∫ U, F U ∂(μLinkCfg (μU1Higgs κ) L) =
      ((z1HiggsR κ) ^ Fintype.card (Link4D L))⁻¹ *
        ∫ U, (∏ e : Link4D L, Real.exp (κ * u1Cos (U e))) * F U ∂(μLinkCfg u1HaarMeasure L) :=
  integral_pi_μU1Higgs κ F

/-! ### 2. Canonical Cubical Box Bijections (`Lplus1 L`) & Plaquette Angles -/

/-- Shifted side-length vector `ρ ↦ L ρ + 1` aligning `BoxVertex (Lplus1 L) = Site4D L`. -/
def Lplus1 (L : Fin 4 → ℕ) : Fin 4 → ℕ := fun ρ => L ρ + 1

instance instNeZeroLplus1 (L : Fin 4 → ℕ) (ρ : Fin 4) : NeZero (Lplus1 L ρ) := ⟨Nat.succ_ne_zero _⟩

private lemma link4D_sigma_ext {L : Fin 4 → ℕ} {μ₁ μ₂ : Fin 4} {v₁ v₂ : Site4D L}
    {h₁ : (v₁ μ₁).1 < L μ₁} {h₂ : (v₂ μ₂).1 < L μ₂} (hμ : μ₁ = μ₂) (hv : v₁ = v₂) :
    (⟨μ₁, ⟨v₁, h₁⟩⟩ : Link4D L) = ⟨μ₂, ⟨v₂, h₂⟩⟩ := by subst hμ; subst hv; rfl

private lemma plaq4D_sigma_ext {L : Fin 4 → ℕ} {μ₁ μ₂ ν₁ ν₂ : Fin 4} {v₁ v₂ : Site4D L}
    {h₁ : μ₁ < ν₁ ∧ (v₁ μ₁).1 < L μ₁ ∧ (v₁ ν₁).1 < L ν₁}
    {h₂ : μ₂ < ν₂ ∧ (v₂ μ₂).1 < L μ₂ ∧ (v₂ ν₂).1 < L ν₂}
    (hμ : μ₁ = μ₂) (hν : ν₁ = ν₂) (hv : v₁ = v₂) :
    (⟨μ₁, ν₁, ⟨v₁, h₁⟩⟩ : Z2D4.Plaq4D L) = ⟨μ₂, ν₂, ⟨v₂, h₂⟩⟩ := by
  subst hμ; subst hν; subst hv; rfl

/-- Canonical bijection `BoxCell (Lplus1 L) 1 ≃ Link4D L`. -/
def boxCell1EquivLink4D (L : Fin 4 → ℕ) : BoxCell (Lplus1 L) 1 ≃ Link4D L where
  toFun c :=
    let hne : c.1.1.1.Nonempty := Finset.card_pos.mp (by rw [c.1.1.2]; norm_num)
    let μ := c.1.1.1.min' hne
    ⟨μ, ⟨c.1.2, Nat.lt_of_succ_lt_succ (c.2 μ (Finset.min'_mem _ _))⟩⟩
  invFun e :=
    ⟨(⟨{e.1}, Finset.card_singleton e.1⟩, e.2.1), fun ν hν => by
      rw [Finset.mem_singleton.mp hν]; exact Nat.succ_lt_succ e.2.2⟩
  left_inv c := by
    apply boxCell_ext
    · obtain ⟨μ, hEq⟩ := Finset.card_eq_one.mp c.1.1.2; simp [hEq]
    · intro _; rfl
  right_inv e := by
    rcases e with ⟨μ, ⟨v, hμ⟩⟩
    exact link4D_sigma_ext (Finset.min'_singleton μ) rfl

/-- Canonical bijection `BoxCell (Lplus1 L) 2 ≃ Z2D4.Plaq4D L`. -/
def boxCell2EquivPlaq4D (L : Fin 4 → ℕ) : BoxCell (Lplus1 L) 2 ≃ Z2D4.Plaq4D L where
  toFun c :=
    let hne : c.1.1.1.Nonempty := Finset.card_pos.mp (by rw [c.1.1.2]; norm_num)
    let μ := c.1.1.1.min' hne
    let ν := c.1.1.1.max' hne
    have hlt : μ < ν := by
      refine lt_of_le_of_ne (Finset.min'_le _ _ (Finset.max'_mem _ _)) fun hEq => ?_
      have hSub : c.1.1.1 ⊆ {μ} := fun x hx => Finset.mem_singleton.mpr
        (le_antisymm ((Finset.le_max' _ x hx).trans_eq hEq.symm) (Finset.min'_le _ x hx))
      have hLe := Finset.card_le_card hSub; rw [c.1.1.2, Finset.card_singleton] at hLe; omega
    ⟨μ, ν, ⟨c.1.2, hlt, Nat.lt_of_succ_lt_succ (c.2 μ (Finset.min'_mem _ _)),
      Nat.lt_of_succ_lt_succ (c.2 ν (Finset.max'_mem _ _))⟩⟩
  invFun p :=
    ⟨(⟨{p.1, p.2.1}, Finset.card_pair (ne_of_lt p.2.2.2.1)⟩, p.2.2.1), fun ρ hρ => by
      rcases Finset.mem_insert.mp hρ with rfl | h2
      · exact Nat.succ_lt_succ p.2.2.2.2.1
      · rw [Finset.mem_singleton.mp h2]; exact Nat.succ_lt_succ p.2.2.2.2.2⟩
  left_inv c := by
    apply boxCell_ext
    · have hne : c.1.1.1.Nonempty := Finset.card_pos.mp (by rw [c.1.1.2]; norm_num)
      have hSub : ({c.1.1.1.min' hne, c.1.1.1.max' hne} : Finset (Fin 4)) ⊆ c.1.1.1 := by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | h2
        · exact Finset.min'_mem _ _
        · rw [Finset.mem_singleton.mp h2]; exact Finset.max'_mem _ _
      have hNe : c.1.1.1.min' hne ≠ c.1.1.1.max' hne := by
        intro hEqM
        have hS : c.1.1.1 ⊆ {c.1.1.1.min' hne} := fun x hx => Finset.mem_singleton.mpr
          (le_antisymm ((Finset.le_max' _ x hx).trans_eq hEqM.symm) (Finset.min'_le _ x hx))
        have := Finset.card_le_card hS; rw [c.1.1.2, Finset.card_singleton] at this; omega
      exact Finset.eq_of_subset_of_card_le hSub (by rw [c.1.1.2, Finset.card_pair hNe])
    · intro _; rfl
  right_inv p := by
    rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
    have hne : ({μ, ν} : Finset (Fin 4)).Nonempty := Finset.insert_nonempty _ _
    have hMin : ({μ, ν} : Finset (Fin 4)).min' hne = μ :=
      le_antisymm (Finset.min'_le _ _ (by simp)) (Finset.le_min' _ _ _ fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | h2; exact le_rfl; rw [Finset.mem_singleton.mp h2]; exact hlt.le)
    have hMax : ({μ, ν} : Finset (Fin 4)).max' hne = ν :=
      le_antisymm (Finset.max'_le _ _ _ fun x hx => by
        rcases Finset.mem_insert.mp hx with rfl | h2; exact hlt.le; rw [Finset.mem_singleton.mp h2])
        (Finset.le_max' _ _ (by simp))
    exact plaq4D_sigma_ext hMin hMax rfl

/-- Oriented plaquette holonomy `(d₁ U)_p ∈ U(1)` on `LinkCfg U1 L`. -/
def plaqAngle4D {L : Fin 4 → ℕ} (U : LinkCfg U1 L) (p : Z2D4.Plaq4D L) : U1 :=
  U ⟨p.1, ⟨p.2.2.1, p.2.2.2.2.1⟩⟩ +
  U ⟨p.2.1, ⟨stepSite p.2.2.1 p.1 p.2.2.2.2.1, by simpa [stepSite, ne_of_gt p.2.2.2.1] using p.2.2.2.2.2⟩⟩ -
  U ⟨p.1, ⟨stepSite p.2.2.1 p.2.1 p.2.2.2.2.2, by simpa [stepSite, ne_of_lt p.2.2.2.1] using p.2.2.2.2.1⟩⟩ -
  U ⟨p.2.1, ⟨p.2.2.1, p.2.2.2.2.2⟩⟩

/-- Real normalized Villain plaquette perturbation `etaVillainR β ((d₁ U)_p)` on `LinkCfg U1 L`. -/
def etaPlaq4D (L : Fin 4 → ℕ) (β : ℝ) (p : Plaq4D' L) (U : LinkCfg U1 L) : ℝ :=
  etaVillainR β (plaqAngle4D U p)

lemma continuous_plaqAngle4D {L : Fin 4 → ℕ} (p : Z2D4.Plaq4D L) :
    Continuous (fun U : LinkCfg U1 L => plaqAngle4D U p) := by
  unfold plaqAngle4D
  exact (((continuous_apply (⟨p.1, ⟨p.2.2.1, p.2.2.2.2.1⟩⟩ : Link4D L)).add
    (continuous_apply (⟨p.2.1, ⟨stepSite p.2.2.1 p.1 p.2.2.2.2.1, by simpa [stepSite, ne_of_gt p.2.2.2.1] using p.2.2.2.2.2⟩⟩ : Link4D L))).sub
    (continuous_apply (⟨p.1, ⟨stepSite p.2.2.1 p.2.1 p.2.2.2.2.2, by simpa [stepSite, ne_of_lt p.2.2.2.1] using p.2.2.2.2.1⟩⟩ : Link4D L))).sub
    (continuous_apply (⟨p.2.1, ⟨p.2.2.1, p.2.2.2.2.2⟩⟩ : Link4D L))

lemma continuous_etaPlaq4D (L : Fin 4 → ℕ) (β : ℝ) (p : Plaq4D' L) : Continuous (etaPlaq4D L β p) :=
  (((continuous_hatVillainR β).comp (continuous_plaqAngle4D p)).div_const _).sub continuous_const

lemma etaPlaq4D_dep (L : Fin 4 → ℕ) (β : ℝ) (p : Plaq4D' L) (U V : LinkCfg U1 L)
    (h : ∀ e ∈ plaq4DEdges p, U e = V e) : etaPlaq4D L β p U = etaPlaq4D L β p V := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
  unfold etaPlaq4D plaqAngle4D
  have h1 := h ⟨μ, ⟨v, hμ⟩⟩ (by simp [plaq4DEdges])
  have h2 := h ⟨ν, ⟨stepSite v μ hμ, by simpa [stepSite, ne_of_gt hlt] using hν⟩⟩ (by simp [plaq4DEdges])
  have h3 := h ⟨μ, ⟨stepSite v ν hν, by simpa [stepSite, ne_of_lt hlt] using hμ⟩⟩ (by simp [plaq4DEdges])
  have h4 := h ⟨ν, ⟨v, hν⟩⟩ (by simp [plaq4DEdges])
  rw [h1, h2, h3, h4]

private lemma orientSign_pair_left {μ ν : Fin 4} (hlt : μ < ν) :
    orientSign μ ({μ, ν} : Finset (Fin 4)) = 1 := by
  unfold orientSign
  have hEmp : ({μ, ν} : Finset (Fin 4)).filter (· < μ) = ∅ := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    rintro (rfl | rfl); exact lt_irrefl _; exact not_lt.mpr hlt.le
  rw [hEmp, Finset.card_empty, pow_zero]

private lemma orientSign_pair_right {μ ν : Fin 4} (hlt : μ < ν) :
    orientSign ν ({μ, ν} : Finset (Fin 4)) = -1 := by
  unfold orientSign
  have hSing : ({μ, ν} : Finset (Fin 4)).filter (· < ν) = {μ} := by
    ext x; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨hx, hlt'⟩ => hx.resolve_right fun h => (h ▸ hlt') |>.false, fun h => ⟨Or.inl h, h ▸ hlt⟩⟩
  rw [hSing, Finset.card_singleton, pow_one]

/-- Exact plaquette-holonomy preservation under `boxCell1EquivLink4D` and `boxCell2EquivPlaq4D`. -/
lemma boxPlaqAngle_eq_plaqAngle4D {L : Fin 4 → ℕ} (U : LinkCfg U1 L) (p : Z2D4.Plaq4D L) :
    boxPlaqAngle (Lplus1 L) (U ∘ boxCell1EquivLink4D L) ((boxCell2EquivPlaq4D L).symm p) =
      plaqAngle4D U p := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
  have hne : μ ≠ ν := ne_of_lt hlt
  set c := (boxCell2EquivPlaq4D L).symm ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
  have hDir : c.1.1.1 = {μ, ν} := rfl
  unfold boxPlaqAngle
  rw [Finset.sum_eq_add μ ν hne
    (fun ρ _ ⟨hρμ, hρν⟩ => dif_neg (by rw [hDir]; simp [hρμ, hρν]))
    (fun h => absurd (Finset.mem_univ μ) h) (fun h => absurd (Finset.mem_univ ν) h)]
  have hμIn : μ ∈ c.1.1.1 := by rw [hDir]; simp
  have hνIn : ν ∈ c.1.1.1 := by rw [hDir]; simp
  rw [dif_pos hμIn, dif_pos hνIn, hDir, orientSign_pair_left hlt, orientSign_pair_right hlt, one_zsmul, neg_one_zsmul]
  have hEraseμ : ({μ, ν} : Finset (Fin 4)).erase μ = {ν} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => h2.resolve_left h1, fun h => ⟨h ▸ hne.symm, Or.inr h⟩⟩
  have hEraseν : ({μ, ν} : Finset (Fin 4)).erase ν = {μ} := by
    ext x; simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => h2.resolve_right h1, fun h => ⟨h ▸ hne, Or.inl h⟩⟩
  have hFaceEq : ∀ (f : BoxCell (Lplus1 L) 1) (α : Fin 4) (w : Site4D L) (hw : (w α).1 < L α),
      f.1.1.1 = {α} → f.1.2 = w → boxCell1EquivLink4D L f = ⟨α, ⟨w, hw⟩⟩ := fun f α w hw hD hV => by
    apply (boxCell1EquivLink4D L).symm.injective
    rw [Equiv.symm_apply_apply]; apply boxCell_ext
    · exact hD
    · intro ρ; exact congrArg (fun s : Site4D L => (s ρ).val) hV
  have hStepEq : ∀ (α : Fin 4) (hα : (v α).1 < L α),
      boxStep (L := Lplus1 L) v α (Nat.succ_lt_succ hα) = stepSite v α hα := fun _ _ => rfl
  have hfpμ : boxCell1EquivLink4D L (boxFacePlus c μ hμIn) =
      ⟨ν, ⟨stepSite v μ hμ, by simpa [stepSite, hne.symm] using hν⟩⟩ :=
    hFaceEq _ _ _ _ hEraseμ (hStepEq μ hμ)
  have hfmμ : boxCell1EquivLink4D L (boxFaceMinus c μ hμIn) = ⟨ν, ⟨v, hν⟩⟩ := hFaceEq _ _ _ _ hEraseμ rfl
  have hfpν : boxCell1EquivLink4D L (boxFacePlus c ν hνIn) =
      ⟨μ, ⟨stepSite v ν hν, by simpa [stepSite, hne] using hμ⟩⟩ :=
    hFaceEq _ _ _ _ hEraseν (hStepEq ν hν)
  have hfmν : boxCell1EquivLink4D L (boxFaceMinus c ν hνIn) = ⟨μ, ⟨v, hμ⟩⟩ := hFaceEq _ _ _ _ hEraseν rfl
  simp only [Function.comp_apply, hfpμ, hfmμ, hfpν, hfmν, plaqAngle4D]
  abel

/-! ### 3. Exact Finite-Box Partition-Function & Expectation Identifications -/

lemma u1Charge1UnitaryWeight_pullback (L : Fin 4 → ℕ) (β κ : ℝ) (U : LinkCfg U1 L) :
    u1ChargeQUnitaryWeight (Lplus1 L) 1 β κ (U ∘ boxCell1EquivLink4D L) =
      (hatVillainR β 0) ^ Fintype.card (Z2D4.Plaq4D L) * ppWeight (etaPlaq4D L β) U *
        ∏ e : Link4D L, Real.exp (κ * u1Cos (U e)) := by
  unfold u1ChargeQUnitaryWeight higgsLinkWeight
  have hPlaq : (∏ p : BoxCell (Lplus1 L) 2, hatVillainR β (boxPlaqAngle (Lplus1 L) (U ∘ boxCell1EquivLink4D L) p)) =
      (hatVillainR β 0) ^ Fintype.card (Z2D4.Plaq4D L) * ppWeight (etaPlaq4D L β) U := by
    rw [Fintype.prod_equiv (boxCell2EquivPlaq4D L) _
      (fun p : Z2D4.Plaq4D L => hatVillainR β (plaqAngle4D U p))
      (fun c => by
        have hEq := boxPlaqAngle_eq_plaqAngle4D U (boxCell2EquivPlaq4D L c)
        rw [Equiv.symm_apply_apply] at hEq; rw [hEq])]
    unfold ppWeight etaPlaq4D etaVillainR
    rw [← Finset.card_univ, ← Finset.prod_const, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun p _ => ?_
    have hPos : (hatVillainR β 0) ≠ 0 := (hatVillainR_pos 0).ne'
    field_simp [hPos]; ring
  have hLink : (∏ e : BoxCell (Lplus1 L) 1, Real.exp (κ * u1Cos ((1 : ℕ) • (U ∘ boxCell1EquivLink4D L) e))) =
      ∏ e : Link4D L, Real.exp (κ * u1Cos (U e)) := by
    simp only [Function.comp_apply, one_nsmul]
    exact Fintype.prod_equiv (boxCell1EquivLink4D L) _ _ fun _ => rfl
  rw [hPlaq, hLink]

/-- Exact identification of `u1ChargeQUnitaryZ (Lplus1 L) 1 β κ` with `ppZ (μU1Higgs κ) (etaPlaq4D L β)`. -/
theorem u1Charge1UnitaryZ_eq_ppZ (L : Fin 4 → ℕ) (β κ : ℝ) :
    u1ChargeQUnitaryZ (Lplus1 L) 1 β κ =
      (z1HiggsR κ) ^ Fintype.card (Link4D L) * (hatVillainR β 0) ^ Fintype.card (Z2D4.Plaq4D L) *
        ppZ (μU1Higgs κ) (etaPlaq4D L β) := by
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : BoxCell (Lplus1 L) 1 => U1)
      (boxCell1EquivLink4D L).symm) (μLinkCfg u1HaarMeasure L) (μBox4D (Lplus1 L)) := by
    unfold μLinkCfg μBox4D
    exact MeasureTheory.measurePreserving_piCongrLeft (fun _ => u1HaarMeasure) (boxCell1EquivLink4D L).symm
  have hEquivVal : ∀ U : LinkCfg U1 L,
      MeasurableEquiv.piCongrLeft (fun _ : BoxCell (Lplus1 L) 1 => U1) (boxCell1EquivLink4D L).symm U =
        U ∘ boxCell1EquivLink4D L := fun U => funext fun c => by
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : BoxCell (Lplus1 L) 1 => U1)
      (boxCell1EquivLink4D L).symm U (boxCell1EquivLink4D L c)
    rwa [Equiv.symm_apply_apply] at h
  unfold u1ChargeQUnitaryZ ppZ
  rw [← hmp.integral_comp']
  simp_rw [hEquivVal, u1Charge1UnitaryWeight_pullback, integral_μLinkCfg_u1Higgs]
  have hZNe : (z1HiggsR κ) ^ Fintype.card (Link4D L) ≠ 0 := (pow_pos (z1HiggsR_pos κ) _).ne'
  have hMul : ∀ U : LinkCfg U1 L,
      (hatVillainR β 0) ^ Fintype.card (Z2D4.Plaq4D L) * ppWeight (etaPlaq4D L β) U *
        (∏ e : Link4D L, Real.exp (κ * u1Cos (U e))) =
      (hatVillainR β 0) ^ Fintype.card (Z2D4.Plaq4D L) *
        ((∏ e : Link4D L, Real.exp (κ * u1Cos (U e))) * ppWeight (etaPlaq4D L β) U) := fun _ => by ring
  simp_rw [hMul]; rw [integral_const_mul]
  field_simp [hZNe]

/-- Exact identification of unitary-gauge expectations on `Lplus1 L` with `ppExpect`. -/
theorem u1Charge1UnitaryExpect_eq_ppExpect (L : Fin 4 → ℕ) (β κ : ℝ) (f : LinkCfg U1 L → ℝ) :
    (∫ A : BoxConfig4D (Lplus1 L), f (A ∘ (boxCell1EquivLink4D L).symm) *
        u1ChargeQUnitaryWeight (Lplus1 L) 1 β κ A ∂(μBox4D (Lplus1 L))) /
      u1ChargeQUnitaryZ (Lplus1 L) 1 β κ =
      ppExpect (μU1Higgs κ) (etaPlaq4D L β) f := by
  have hmp : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : BoxCell (Lplus1 L) 1 => U1)
      (boxCell1EquivLink4D L).symm) (μLinkCfg u1HaarMeasure L) (μBox4D (Lplus1 L)) := by
    unfold μLinkCfg μBox4D
    exact MeasureTheory.measurePreserving_piCongrLeft (fun _ => u1HaarMeasure) (boxCell1EquivLink4D L).symm
  have hEquivVal : ∀ U : LinkCfg U1 L,
      MeasurableEquiv.piCongrLeft (fun _ : BoxCell (Lplus1 L) 1 => U1) (boxCell1EquivLink4D L).symm U =
        U ∘ boxCell1EquivLink4D L := fun U => funext fun c => by
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : BoxCell (Lplus1 L) 1 => U1)
      (boxCell1EquivLink4D L).symm U (boxCell1EquivLink4D L c)
    rwa [Equiv.symm_apply_apply] at h
  rw [← hmp.integral_comp', u1Charge1UnitaryZ_eq_ppZ, ppExpect, integral_μLinkCfg_u1Higgs]
  simp_rw [hEquivVal, show ∀ U : LinkCfg U1 L, (U ∘ boxCell1EquivLink4D L) ∘ (boxCell1EquivLink4D L).symm = U from
    fun U => funext fun e => by simp, u1Charge1UnitaryWeight_pullback]
  have hRearr : ∀ U : LinkCfg U1 L,
      f U * ((hatVillainR β 0) ^ Fintype.card (Z2D4.Plaq4D L) * ppWeight (etaPlaq4D L β) U *
        ∏ e : Link4D L, Real.exp (κ * u1Cos (U e))) =
      (hatVillainR β 0) ^ Fintype.card (Z2D4.Plaq4D L) *
        ((∏ e : Link4D L, Real.exp (κ * u1Cos (U e))) * (f U * ppWeight (etaPlaq4D L β) U)) := fun _ => by ring
  simp_rw [hRearr]; rw [integral_const_mul]
  have hZ1Ne : (z1HiggsR κ) ^ Fintype.card (Link4D L) ≠ 0 := (pow_pos (z1HiggsR_pos κ) _).ne'
  have hVNe : (hatVillainR β 0) ^ Fintype.card (Z2D4.Plaq4D L) ≠ 0 := (pow_pos (hatVillainR_pos 0) _).ne'
  field_simp [hZ1Ne, hVNe]

end
end SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D
