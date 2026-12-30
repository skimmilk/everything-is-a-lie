/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap.LinkDistanceGeometry
import SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap.OSGapAndClusterEngine
import SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap.SpatialUnitariesZ2U1
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Small-`β` Arbitrary-Loop Exponential Decay, Spectral Mass Gap & Double Vacuum Uniqueness for 4D Pure `ℤ₂`

Establishes the complete strong-coupling spectral mass gap (`m = 1 > 0`), double vacuum uniqueness,
and temporal/spatial cluster decomposition on the **entire** closed-loop OS Hilbert spaces
`Z2BulkOSHilbert β hβ` (site-plane `t = 0`) and `Z2LinkMidOSHilbert β hβ` (link-midpoint `t = 1/2`)
throughout the explicit coupling window
`Z2GapWindow β := 0 < β ∧ 84 * (2 ^ 20 * Real.exp 3 * Real.tanh β) ≤ 1`:

1. **Arbitrary-Closed-Loop Connected Exponential Decay (`z2BulkWilson_conn_exp_decay`):**
   For every `β` in `Z2GapWindow` and ANY two finite closed mod-2 1-chains `J₁, J₂ : ClosedChainZ2`,
   `|z2BulkWilson β (J₁ + J₂) - z2BulkWilson β J₁ * z2BulkWilson β J₂| ≤
     multiPlaqGapPrefactor |supp J₁| |supp J₂| * exp (-linkSetDistZ4 (supp J₁) (supp J₂))`.
2. **Prefactor-Free Spectral Mass Gap on ALL of `Ω⊥` (`z2BulkOSTransfer_gap_on_orth_vacuum`,
   `z2BulkOSStepEnergy_ge_one`, `z2LinkMidOSTransfer_gap_on_orth_vacuum`):**
   Every `v ⊥ Ω` obeys `‖T_t v‖ ≤ exp (-t) * ‖v‖` (`∀ t : ℕ`) and every `v ∈ osHamiltonianDomain`
   with `v ⊥ Ω` obeys `1 ≤ osStepEnergy v`.
3. **Double Vacuum Uniqueness & Cluster Decomposition:**
   `T_1 v = v ↔ v ∈ ℂ · Ω` and `(∀ a : Fin 3 → ℤ, U_a v = v) ↔ v ∈ ℂ · Ω` on both OS spaces
   (uniqueness of invariant vectors inside the free-BC OS Hilbert space, not uniqueness of the
   infinite-volume Gibbs state), plus prefactor-free exponential temporal clustering and cocompact
   3D spatial clustering.
-/

namespace SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap

open scoped Real ENNReal BigOperators InnerProductSpace
open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.SUND4Gap SymmetryPhysics.LatticeGauge.FradkinShenkerZ2
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS SymmetryPhysics.LatticeGauge.LatticeTimeEvolution

noncomputable section

/-! ### 1. Explicit Small-`β` Coupling Window & Concrete Rational Witness -/

/-- Explicit small-`β` coupling window for the 4D pure `ℤ₂` spectral mass gap (`m = 1`). -/
def Z2GapWindow (β : ℝ) : Prop :=
  0 < β ∧ 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * Real.tanh β) ≤ 1

lemma tanh_nonneg {β : ℝ} (hβ : 0 ≤ β) : 0 ≤ Real.tanh β := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq]
  have hExp : Real.exp (-β) ≤ Real.exp β := Real.exp_le_exp.mpr (by linarith)
  exact div_nonneg (by linarith) (Real.cosh_pos β).le

lemma tanh_le_two_mul {β : ℝ} (hβ : 0 ≤ β) : Real.tanh β ≤ 2 * β := by
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  have hPos : 0 < Real.exp β + Real.exp (-β) := add_pos (Real.exp_pos _) (Real.exp_pos _)
  rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0), div_le_iff₀ hPos]
  have h1 : 1 - 2 * β ≤ Real.exp (-2 * β) := by linarith [Real.add_one_le_exp (-2 * β)]
  have h2 : Real.exp β * (1 - 2 * β) ≤ Real.exp (-β) := by
    have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos β).le
    rw [← Real.exp_add, show β + -2 * β = -β by ring] at this; exact this
  have h3 : 0 ≤ Real.exp (-β) * (2 * β) := mul_nonneg (Real.exp_pos _).le (by linarith)
  linarith

/-- Explicit concrete rational coupling witness inside `Z2GapWindow`. -/
theorem z2GapWindow_witness : Z2GapWindow (1 / (2 : ℝ) ^ 34) := by
  refine ⟨by positivity, ?_⟩
  have he1 : Real.exp 1 < 3 := Real.exp_one_lt_d9.trans (by norm_num)
  have he3 : Real.exp 3 < 27 := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    calc Real.exp 1 ^ 3 < 3 ^ 3 := pow_lt_pow_left₀ he1 (Real.exp_pos 1).le (by norm_num)
      _ = 27 := by norm_num
  have ht : Real.tanh (1 / (2 : ℝ) ^ 34) ≤ 2 * (1 / (2 : ℝ) ^ 34) := tanh_le_two_mul (by positivity)
  have ht0 : 0 ≤ Real.tanh (1 / (2 : ℝ) ^ 34) := tanh_nonneg (by positivity)
  have hMul : 84 * ((2 : ℝ) ^ 20 * Real.exp 3 * Real.tanh (1 / (2 : ℝ) ^ 34)) ≤
      84 * ((2 : ℝ) ^ 20 * 27 * (2 * (1 / (2 : ℝ) ^ 34))) := by
    gcongr
  linarith [show (84 : ℝ) * ((2 : ℝ) ^ 20 * 27 * (2 * (1 / (2 : ℝ) ^ 34))) ≤ 1 by norm_num]

/-! ### 2. Uniform Probability Measure on `ZMod 2` & Exact `ppExpect` Identification -/

section Z2PlaquettePerturb

local instance instTopZMod2 : TopologicalSpace (ZMod 2) := ⊥
local instance instDiscZMod2 : DiscreteTopology (ZMod 2) := ⟨rfl⟩
local instance instBorelZMod2 : BorelSpace (ZMod 2) :=
  ⟨le_antisymm
    (fun s _ => MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s))
    (fun _ _ => MeasurableSpace.measurableSet_top)⟩

/-- Uniform probability measure on `ZMod 2`. -/
def μZ2 : Measure (ZMod 2) := (1 / 2 : ℝ≥0∞) • Measure.count

lemma μZ2_singleton (x : ZMod 2) : μZ2 {x} = (1 / 2 : ℝ≥0∞) := by
  simp [μZ2]

instance instIsProbabilityμZ2 : IsProbabilityMeasure μZ2 where
  measure_univ := by
    have hU : (Set.univ : Set (ZMod 2)) = {0} ∪ {1} := by
      ext x; rcases z2_cases x with rfl | rfl <;> simp
    rw [hU, measure_union (by simp) (by simp), μZ2_singleton, μZ2_singleton]
    rw [← ENNReal.add_div, one_add_one_eq_two, ENNReal.div_self (by norm_num) (by norm_num)]

lemma μLinkCfg_z2_singleton {L : Fin 4 → ℕ} (U : Z2Config4D L) :
    μLinkCfg μZ2 L {U} = (1 / 2 : ℝ≥0∞) ^ Fintype.card (Link4D L) := by
  unfold μLinkCfg
  have hEq : ({U} : Set (Link4D L → ZMod 2)) = Set.univ.pi fun e => ({U e} : Set (ZMod 2)) := by
    ext V; simp [funext_iff]
  rw [hEq, Measure.pi_pi]
  simp [μZ2_singleton]

lemma integral_μLinkCfg_z2 {L : Fin 4 → ℕ} (f : Z2Config4D L → ℝ) :
    ∫ U, f U ∂(μLinkCfg μZ2 L) =
      (∑ U : Z2Config4D L, f U) / (2 : ℝ) ^ Fintype.card (Link4D L) := by
  rw [MeasureTheory.integral_fintype
    (integrable_of_continuous_linkCfg μZ2 (continuous_of_discreteTopology (f := f)))]
  have hReal : ∀ U : Z2Config4D L, (μLinkCfg μZ2 L).real {U} =
      ((2 : ℝ) ^ Fintype.card (Link4D L))⁻¹ := fun U => by
    rw [Measure.real, μLinkCfg_z2_singleton, ENNReal.toReal_pow]
    simp
  simp_rw [hReal, smul_eq_mul, ← Finset.mul_sum, div_eq_inv_mul]

/-- Plaquette perturbation `η_p(U) = tanh(β) · σ_p(U)` for 4D pure `ℤ₂` Wilson LGT. -/
def z2PlaqPerturb {L : Fin 4 → ℕ} (β : ℝ) (p : Plaq4D' L) (U : Z2Config4D L) : ℝ :=
  Real.tanh β * z2Spin (plaqZ2_4D U p)

lemma abs_z2PlaqPerturb_le {L : Fin 4 → ℕ} {β : ℝ} (hβ : 0 ≤ β)
    (p : Plaq4D' L) (U : Z2Config4D L) : |z2PlaqPerturb β p U| ≤ Real.tanh β := by
  unfold z2PlaqPerturb
  rw [abs_mul, abs_of_nonneg (tanh_nonneg hβ)]
  rcases z2_cases (plaqZ2_4D U p) with h | h <;> simp [z2Spin, h]

lemma z2PlaqPerturb_dep {L : Fin 4 → ℕ} (β : ℝ) (p : Plaq4D' L) (U V : Z2Config4D L)
    (h : ∀ e ∈ plaq4DEdges p, U e = V e) : z2PlaqPerturb β p U = z2PlaqPerturb β p V := by
  unfold z2PlaqPerturb plaqZ2_4D; rw [Finset.sum_congr rfl h]

lemma boltzmannWeight4D_eq_cosh_mul_ppWeight {L : Fin 4 → ℕ} (β : ℝ) (U : Z2Config4D L) :
    boltzmannWeight4D β U =
      (Real.cosh β) ^ Fintype.card (Z2D4.Plaq4D L) * ppWeight (z2PlaqPerturb β) U := by
  unfold boltzmannWeight4D ppWeight z2PlaqPerturb
  rw [Finset.mul_sum, Real.exp_sum, ← Finset.card_univ, ← Finset.prod_const]
  change (∏ p : Z2D4.Plaq4D L, Real.exp (β * z2Spin (plaqZ2_4D U p))) =
    (∏ _p : Z2D4.Plaq4D L, Real.cosh β) * (∏ p : Z2D4.Plaq4D L, (1 + Real.tanh β * z2Spin (plaqZ2_4D U p)))
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p _ => ?_
  have hC : Real.cosh β ≠ 0 := (Real.cosh_pos β).ne'
  rcases z2_cases (plaqZ2_4D U p) with h | h
  · simp only [h, z2Spin, ↓reduceIte, mul_one]
    rw [Real.tanh_eq_sinh_div_cosh, mul_add, mul_one, mul_div_cancel₀ _ hC, Real.cosh_add_sinh]
  · simp only [h, z2Spin, show (1 : ZMod 2) ≠ 0 by decide, ↓reduceIte, mul_neg_one]
    rw [Real.tanh_eq_sinh_div_cosh, mul_add, mul_one, mul_neg, mul_div_cancel₀ _ hC,
      ← sub_eq_add_neg, Real.cosh_sub_sinh]

lemma z2ChainBoxExpect_eq_ppExpect {lo : SiteZ4} {L : Fin 4 → ℕ} {J : ChainZ2Z4}
    (hIn : ChainInBoxZ2 lo L J) (β : ℝ) :
    z2ChainBoxExpect lo L J β =
      ppExpect μZ2 (z2PlaqPerturb β) (fun U => spinProd U (restrictChainZ2 lo L J)) := by
  unfold z2ChainBoxExpect
  rw [if_pos hIn, gksExpect_const_eq_sum]
  unfold ppExpect ppZ partitionFn4D
  rw [integral_μLinkCfg_z2, integral_μLinkCfg_z2]
  have h2Pos : (2 : ℝ) ^ Fintype.card (Link4D L) ≠ 0 := by positivity
  have hCoshPos : (Real.cosh β) ^ Fintype.card (Z2D4.Plaq4D L) ≠ 0 :=
    (pow_pos (Real.cosh_pos β) _).ne'
  rw [div_div_div_cancel_right₀ h2Pos]
  simp_rw [boltzmannWeight4D_eq_cosh_mul_ppWeight β, ← mul_assoc,
    mul_comm (spinProd _ _) ((Real.cosh β) ^ Fintype.card (Z2D4.Plaq4D L)), mul_assoc,
    ← Finset.mul_sum]
  exact mul_div_mul_left _ _ hCoshPos

lemma spinProd_restrictChainZ2_add (lo : SiteZ4) (L : Fin 4 → ℕ) (J₁ J₂ : ChainZ2Z4)
    (U : Z2Config4D L) :
    spinProd U (restrictChainZ2 lo L (J₁ + J₂)) =
      spinProd U (restrictChainZ2 lo L J₁) * spinProd U (restrictChainZ2 lo L J₂) := by
  rw [restrictChainZ2_add]
  have hInd : ∀ S : Finset (Link4D L),
      spinProd U S = ∏ e : Link4D L, if e ∈ S then z2Spin (U e) else 1 := fun S => by
    unfold spinProd; rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    exact Finset.prod_congr (by ext e; simp) fun _ _ => rfl
  rw [hInd, hInd, hInd, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun e _ => ?_
  by_cases h1 : e ∈ restrictChainZ2 lo L J₁ <;> by_cases h2 : e ∈ restrictChainZ2 lo L J₂ <;>
    simp [Finset.mem_symmDiff, h1, h2]
  rcases z2_cases (U e) with h | h <;> simp [z2Spin, h]

private lemma restrictChainZ2_interior_of_centeredBox (J : ChainZ2Z4) :
    ∀ᶠ n : ℕ in atTop,
      ChainInBoxZ2 (centeredBox n).lo (centeredBox n).L J ∧
      (∀ e ∈ restrictChainZ2 (centeredBox n).lo (centeredBox n).L J, LinkInterior4D e) ∧
      (restrictChainZ2 (centeredBox n).lo (centeredBox n).L J).image
        (shiftedEmbedLink4D (centeredBox n).lo) = J.support ∧
      (restrictChainZ2 (centeredBox n).lo (centeredBox n).L J).card = J.support.card := by
  let M : ℕ := J.support.sup fun e => (Finset.univ : Finset (Fin 4)).sup fun ρ =>
    max (-e.2 ρ).toNat (e.2 ρ + 2).toNat
  filter_upwards [Filter.eventually_ge_atTop (M + 1)] with n hn
  have hBound : ∀ e ∈ J.support, ∀ ρ : Fin 4,
      -(n : ℤ) ≤ e.2 ρ ∧ e.2 ρ + 1 < (n : ℤ) := fun e he ρ => by
    have h1 : max (-e.2 ρ).toNat (e.2 ρ + 2).toNat ≤ M :=
      (Finset.le_sup (f := fun σ : Fin 4 => max (-e.2 σ).toNat (e.2 σ + 2).toNat) (Finset.mem_univ ρ)).trans
        (Finset.le_sup (f := fun f : LinkZ4 => (Finset.univ : Finset (Fin 4)).sup fun σ =>
          max (-f.2 σ).toNat (f.2 σ + 2).toNat) he)
    omega
  have hIn : ChainInBoxZ2 (centeredBox n).lo (centeredBox n).L J := fun e he ρ => by
    have := hBound e he ρ; simp only [centeredBox]; split_ifs <;> omega
  have hImg : (restrictChainZ2 (centeredBox n).lo (centeredBox n).L J).image
      (shiftedEmbedLink4D (centeredBox n).lo) = J.support := by
    ext x; simp only [Finset.mem_image, restrictChainZ2, Finset.mem_filter, Finset.mem_univ,
      true_and, Finsupp.mem_support_iff]
    constructor
    · rintro ⟨e, he, rfl⟩; rw [he]; decide
    · intro hx
      have hxSup : x ∈ J.support := Finsupp.mem_support_iff.mpr hx
      have hOne : J x = 1 := (z2_cases (J x)).resolve_left hx
      let v : Site4D (centeredBox n).L := fun ρ =>
        ⟨(x.2 ρ + (n : ℤ)).toNat, by have := hBound x hxSup ρ; simp only [centeredBox]; omega⟩
      let e : Link4D (centeredBox n).L :=
        ⟨x.1, ⟨v, by have := hBound x hxSup x.1; simp only [v, centeredBox]; omega⟩⟩
      have hEmb : shiftedEmbedLink4D (centeredBox n).lo e = x := by
        refine Prod.ext rfl (funext fun ρ => ?_)
        have := hBound x hxSup ρ
        rw [shiftedEmbedLink4D_apply]
        simp only [shiftSiteZ4, embedSite4D, e, v, centeredBox]; omega
      exact ⟨e, by rw [hEmb, hOne], hEmb⟩
  have hInt : ∀ e ∈ restrictChainZ2 (centeredBox n).lo (centeredBox n).L J, LinkInterior4D e := by
    intro e he ρ
    have hx : shiftedEmbedLink4D (centeredBox n).lo e ∈ J.support := by
      rw [← hImg]; exact Finset.mem_image_of_mem _ he
    have hb := hBound _ hx ρ
    rw [shiftedEmbedLink4D_apply] at hb
    simp only [shiftSiteZ4, embedSite4D, centeredBox] at hb ⊢; omega
  have hCard : (restrictChainZ2 (centeredBox n).lo (centeredBox n).L J).card = J.support.card := by
    rw [← hImg, Finset.card_image_of_injective _ (shiftedEmbedLink4D (centeredBox n).lo).injective]
  exact ⟨hIn, hInt, hImg, hCard⟩

/-- **Arbitrary-Closed-Loop Connected Exponential Decay for 4D Pure `ℤ₂` (`Z2GapWindow β`):**
For ANY two finite closed mod-2 1-chains `J₁, J₂ : ClosedChainZ2` (arbitrary non-planar 3D/4D
shape), the infinite-volume connected Wilson-loop correlation decays exponentially in their 4D
`ℓ∞` link-set distance `linkSetDistZ4` at uniform rate `m = 1`. -/
theorem z2BulkWilson_conn_exp_decay {β : ℝ} (hW : Z2GapWindow β) (J₁ J₂ : ClosedChainZ2) :
    |z2BulkWilson β (J₁ + J₂) - z2BulkWilson β J₁ * z2BulkWilson β J₂| ≤
      multiPlaqGapPrefactor J₁.1.support.card J₂.1.support.card *
        Real.exp (-(linkSetDistZ4 J₁.1.support J₂.1.support : ℝ)) := by
  have hβ0 : 0 ≤ β := hW.1.le
  have hLim : Tendsto (fun n =>
      |z2ChainBoxExpect (centeredBox n).lo (centeredBox n).L (J₁ + J₂).1 β -
        z2ChainBoxExpect (centeredBox n).lo (centeredBox n).L J₁.1 β *
          z2ChainBoxExpect (centeredBox n).lo (centeredBox n).L J₂.1 β|) atTop
      (nhds |z2BulkWilson β (J₁ + J₂) - z2BulkWilson β J₁ * z2BulkWilson β J₂|) :=
    ((tendsto_z2ChainBoxExpect_centeredBox (J₁ + J₂) hβ0).sub
      ((tendsto_z2ChainBoxExpect_centeredBox J₁ hβ0).mul
        (tendsto_z2ChainBoxExpect_centeredBox J₂ hβ0))).abs
  refine le_of_tendsto hLim ?_
  filter_upwards [restrictChainZ2_interior_of_centeredBox J₁.1,
    restrictChainZ2_interior_of_centeredBox J₂.1] with n ⟨hIn1, hInt1, hImg1, hCard1⟩
    ⟨hIn2, hInt2, hImg2, hCard2⟩
  have hIn12 : ChainInBoxZ2 (centeredBox n).lo (centeredBox n).L (J₁ + J₂).1 := fun e he => by
    have hMem : e ∈ J₁.1.support ∪ J₂.1.support := Finset.mem_union.mpr (by
      by_contra hNot; push Not at hNot
      have h1 : J₁.1 e = 0 := Finsupp.notMem_support_iff.mp hNot.1
      have h2 : J₂.1 e = 0 := Finsupp.notMem_support_iff.mp hNot.2
      exact Finsupp.mem_support_iff.mp he (by show J₁.1 e + J₂.1 e = 0; rw [h1, h2, add_zero]))
    rcases Finset.mem_union.mp hMem with h1 | h2
    · exact hIn1 e h1
    · exact hIn2 e h2
  set lo := (centeredBox n).lo; set L := (centeredBox n).L
  set B₁ := restrictChainZ2 lo L J₁.1; set B₂ := restrictChainZ2 lo L J₂.1
  set P₁ := coverPlaqs4D B₁ hInt1; set P₂ := coverPlaqs4D B₂ hInt2
  have hEq : z2ChainBoxExpect lo L (J₁ + J₂).1 β -
      z2ChainBoxExpect lo L J₁.1 β * z2ChainBoxExpect lo L J₂.1 β =
      ppConnCorr μZ2 (z2PlaqPerturb β) (fun U => spinProd U B₁) (fun U => spinProd U B₂) := by
    rw [z2ChainBoxExpect_eq_ppExpect hIn12 β, z2ChainBoxExpect_eq_ppExpect hIn1 β,
      z2ChainBoxExpect_eq_ppExpect hIn2 β, ppConnCorr]
    congr 1; unfold ppExpect; congr 1
    exact integral_congr_ae (Eventually.of_forall fun U => by
      dsimp only; rw [show (J₁ + J₂).1 = J₁.1 + J₂.1 from rfl, spinProd_restrictChainZ2_add])
  rw [hEq]
  have hDecay := ppConnCorr_uniform_exp_decay μZ2 (z2PlaqPerturb β)
    (fun _ => continuous_of_discreteTopology) (z2PlaqPerturb_dep β)
    (tanh_nonneg hβ0) (abs_z2PlaqPerturb_le hβ0) hW.2 P₁ P₂
    (fun U => spinProd U B₁) (fun U => spinProd U B₂)
    continuous_of_discreteTopology continuous_of_discreteTopology
    (fun U => by rcases spinProd_cases U B₁ with h | h <;> simp [h])
    (fun U => by rcases spinProd_cases U B₂ with h | h <;> simp [h])
    (fun U V hUV => Finset.prod_congr rfl fun e he => by
      rw [hUV e (subset_plaqSetEdges_coverPlaqs4D B₁ hInt1 he)])
    (fun U V hUV => Finset.prod_congr rfl fun e he => by
      rw [hUV e (subset_plaqSetEdges_coverPlaqs4D B₂ hInt2 he)])
  have hDist : plaqSetDist4D P₁ P₂ = linkSetDistZ4 J₁.1.support J₂.1.support := by
    rw [plaqSetDist4D_coverPlaqs4D_eq_linkSetDistZ4 lo B₁ B₂ hInt1 hInt2, hImg1, hImg2]
  rw [hDist] at hDecay
  exact hDecay.trans (mul_le_mul_of_nonneg_right
    (multiPlaqGapPrefactor_mono ((card_coverPlaqs4D_le B₁ hInt1).trans_eq hCard1)
      ((card_coverPlaqs4D_le B₂ hInt2).trans_eq hCard2)) (Real.exp_nonneg _))

end Z2PlaquettePerturb

/-! ### 3. Shift-Decay Bridge & Full OS Spectral Mass Gap / Double Vacuum Uniqueness (`Z2GapWindow`) -/

private lemma support_translateChainZ2 (w : SiteZ4) (J : ClosedChainZ2) :
    (translateChainZ2 w J).1.support = J.1.support.image (transLinkZ4Equiv w) := by
  ext e; simp only [Finset.mem_image, Finsupp.mem_support_iff]
  change transChainZ2Raw w J.1 e ≠ 0 ↔ _
  rw [transChainZ2Raw_apply]
  constructor
  · intro h; exact ⟨(transLinkZ4Equiv w).symm e, h, Equiv.apply_symm_apply _ e⟩
  · rintro ⟨e', he', rfl⟩; rwa [Equiv.symm_apply_apply]

/-- Unified temporal & spatial shift connected decay for ANY two closed mod-2 1-chains. -/
theorem z2BulkWilson_shift_conn_exp_decay {β : ℝ} (hW : Z2GapWindow β) (J₁ J₂ : ClosedChainZ2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (w : SiteZ4) (ρ : Fin 4),
      |z2BulkWilson β (J₁ + translateChainZ2 w J₂) - z2BulkWilson β J₁ * z2BulkWilson β J₂| ≤
        C * Real.exp (-((w ρ).natAbs : ℝ)) := by
  have hβ0 : 0 ≤ β := hW.1.le
  by_cases h1 : J₁.1.support.Nonempty
  · by_cases h2 : J₂.1.support.Nonempty
    · refine ⟨multiPlaqGapPrefactor J₁.1.support.card J₂.1.support.card *
          Real.exp (linkSetDiameterZ4 J₁.1.support J₂.1.support : ℝ),
        mul_nonneg (multiPlaqGapPrefactor_pos _ _).le (Real.exp_nonneg _), fun w ρ => ?_⟩
      have hDec := z2BulkWilson_conn_exp_decay hW J₁ (translateChainZ2 w J₂)
      rw [z2BulkWilson_translate w J₂ hβ0, support_translateChainZ2 w J₂,
        Finset.card_image_of_injective _ (transLinkZ4Equiv w).injective] at hDec
      exact hDec.trans (by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (exp_neg_linkSetDistZ4_shift_le h1 h2 w ρ)
          (multiPlaqGapPrefactor_pos _ _).le)
    · have hJ₂ : J₂ = 0 := Subtype.ext (Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp h2))
      refine ⟨0, le_rfl, fun w ρ => ?_⟩
      simp [hJ₂, z2BulkWilson_zero hβ0]
  · have hJ₁ : J₁ = 0 := Subtype.ext (Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp h1))
    refine ⟨0, le_rfl, fun w ρ => ?_⟩
    simp [hJ₁, z2BulkWilson_zero hβ0, z2BulkWilson_translate w J₂ hβ0]

private lemma z2_sitePlane_time_basis_decay {β : ℝ} (hW : Z2GapWindow β)
    (a b : PosTimeClosedChainZ2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ,
      |(z2OSKernelData β hW.1.le).K a ((z2OSKernelData β hW.1.le).shift t b) -
        (z2OSKernelData β hW.1.le).K (z2OSKernelData β hW.1.le).zero a *
          (z2OSKernelData β hW.1.le).K (z2OSKernelData β hW.1.le).zero b| ≤
        C * Real.exp (-1 * (t : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := z2BulkWilson_shift_conn_exp_decay hW (sitePlaneReflectChainZ2 a.1) b.1
  refine ⟨C, hC0, fun t => ?_⟩
  have hK0a : (z2OSKernelData β hW.1.le).K (z2OSKernelData β hW.1.le).zero a =
      z2BulkWilson β (sitePlaneReflectChainZ2 a.1) := by
    change z2BulkWilson β (sitePlaneReflectChainZ2 0 + a.1) = _
    rw [map_zero, zero_add, z2BulkWilson_sitePlane_reflect hW.1.le]
  have hK0b : (z2OSKernelData β hW.1.le).K (z2OSKernelData β hW.1.le).zero b = z2BulkWilson β b.1 := by
    change z2BulkWilson β (sitePlaneReflectChainZ2 0 + b.1) = _; rw [map_zero, zero_add]
  rw [hK0a, hK0b]
  simpa [z2OSKernelData, posTimeShiftChainZ2, timeShiftVecZ4] using hC (timeShiftVecZ4 (t : ℤ)) 3

private lemma z2_sitePlane_spatial_basis_decay {β : ℝ} (hW : Z2GapWindow β)
    (a b : PosTimeClosedChainZ2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Fin 3 → ℤ,
      |(z2OSKernelData β hW.1.le).K a ((z2BulkOSSpatialSymmetry β hW.1.le).spatialShift s b) -
        (z2OSKernelData β hW.1.le).K (z2OSKernelData β hW.1.le).zero a *
          (z2OSKernelData β hW.1.le).K (z2OSKernelData β hW.1.le).zero b| ≤
        C * Real.exp (-1 * (spatialNorm3 s : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := z2BulkWilson_shift_conn_exp_decay hW (sitePlaneReflectChainZ2 a.1) b.1
  refine ⟨C, hC0, fun s => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, (s i).natAbs = spatialNorm3 s := by
    unfold spatialNorm3
    by_cases h0 : max (s 1).natAbs (s 2).natAbs ≤ (s 0).natAbs
    · exact ⟨0, by omega⟩
    · by_cases h1 : (s 2).natAbs ≤ (s 1).natAbs
      · exact ⟨1, by omega⟩
      · exact ⟨2, by omega⟩
  have hNorm : (spatialShiftVecZ4 s ⟨i.1, by omega⟩).natAbs = spatialNorm3 s := by
    simp only [spatialShiftVecZ4, i.isLt, ↓reduceDIte, Fin.eta]; exact hi
  have hK0a : (z2OSKernelData β hW.1.le).K (z2OSKernelData β hW.1.le).zero a =
      z2BulkWilson β (sitePlaneReflectChainZ2 a.1) := by
    change z2BulkWilson β (sitePlaneReflectChainZ2 0 + a.1) = _
    rw [map_zero, zero_add, z2BulkWilson_sitePlane_reflect hW.1.le]
  have hK0b : (z2OSKernelData β hW.1.le).K (z2OSKernelData β hW.1.le).zero b = z2BulkWilson β b.1 := by
    change z2BulkWilson β (sitePlaneReflectChainZ2 0 + b.1) = _; rw [map_zero, zero_add]
  rw [hK0a, hK0b]
  simpa [z2OSKernelData, z2BulkOSSpatialSymmetry, posSpatialShiftChainZ2, hNorm] using
    hC (spatialShiftVecZ4 s) ⟨i.1, by omega⟩

private lemma z2_linkMid_time_basis_decay {β : ℝ} (hW : Z2GapWindow β)
    (a b : StrictPosTimeClosedChainZ2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℕ,
      |(z2LinkMidOSKernelData β hW.1.le).K a ((z2LinkMidOSKernelData β hW.1.le).shift t b) -
        (z2LinkMidOSKernelData β hW.1.le).K (z2LinkMidOSKernelData β hW.1.le).zero a *
          (z2LinkMidOSKernelData β hW.1.le).K (z2LinkMidOSKernelData β hW.1.le).zero b| ≤
        C * Real.exp (-1 * (t : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := z2BulkWilson_shift_conn_exp_decay hW (linkMidReflectChainZ2 a.1) b.1
  refine ⟨C, hC0, fun t => ?_⟩
  have hK0a : (z2LinkMidOSKernelData β hW.1.le).K (z2LinkMidOSKernelData β hW.1.le).zero a =
      z2BulkWilson β (linkMidReflectChainZ2 a.1) := by
    change z2BulkWilson β (linkMidReflectChainZ2 0 + a.1) = _
    rw [map_zero, zero_add, z2BulkWilson_linkMid_reflect hW.1.le]
  have hK0b : (z2LinkMidOSKernelData β hW.1.le).K (z2LinkMidOSKernelData β hW.1.le).zero b =
      z2BulkWilson β b.1 := by
    change z2BulkWilson β (linkMidReflectChainZ2 0 + b.1) = _; rw [map_zero, zero_add]
  rw [hK0a, hK0b]
  simpa [z2LinkMidOSKernelData, strictPosTimeShiftChainZ2, timeShiftVecZ4] using
    hC (timeShiftVecZ4 (t : ℤ)) 3

private lemma z2_linkMid_spatial_basis_decay {β : ℝ} (hW : Z2GapWindow β)
    (a b : StrictPosTimeClosedChainZ2) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ s : Fin 3 → ℤ,
      |(z2LinkMidOSKernelData β hW.1.le).K a ((z2LinkMidOSSpatialSymmetry β hW.1.le).spatialShift s b) -
        (z2LinkMidOSKernelData β hW.1.le).K (z2LinkMidOSKernelData β hW.1.le).zero a *
          (z2LinkMidOSKernelData β hW.1.le).K (z2LinkMidOSKernelData β hW.1.le).zero b| ≤
        C * Real.exp (-1 * (spatialNorm3 s : ℝ)) := by
  obtain ⟨C, hC0, hC⟩ := z2BulkWilson_shift_conn_exp_decay hW (linkMidReflectChainZ2 a.1) b.1
  refine ⟨C, hC0, fun s => ?_⟩
  obtain ⟨i, hi⟩ : ∃ i : Fin 3, (s i).natAbs = spatialNorm3 s := by
    unfold spatialNorm3
    by_cases h0 : max (s 1).natAbs (s 2).natAbs ≤ (s 0).natAbs
    · exact ⟨0, by omega⟩
    · by_cases h1 : (s 2).natAbs ≤ (s 1).natAbs
      · exact ⟨1, by omega⟩
      · exact ⟨2, by omega⟩
  have hNorm : (spatialShiftVecZ4 s ⟨i.1, by omega⟩).natAbs = spatialNorm3 s := by
    simp only [spatialShiftVecZ4, i.isLt, ↓reduceDIte, Fin.eta]; exact hi
  have hK0a : (z2LinkMidOSKernelData β hW.1.le).K (z2LinkMidOSKernelData β hW.1.le).zero a =
      z2BulkWilson β (linkMidReflectChainZ2 a.1) := by
    change z2BulkWilson β (linkMidReflectChainZ2 0 + a.1) = _
    rw [map_zero, zero_add, z2BulkWilson_linkMid_reflect hW.1.le]
  have hK0b : (z2LinkMidOSKernelData β hW.1.le).K (z2LinkMidOSKernelData β hW.1.le).zero b =
      z2BulkWilson β b.1 := by
    change z2BulkWilson β (linkMidReflectChainZ2 0 + b.1) = _; rw [map_zero, zero_add]
  rw [hK0a, hK0b]
  simpa [z2LinkMidOSKernelData, z2LinkMidOSSpatialSymmetry, strictPosSpatialShiftChainZ2, hNorm] using
    hC (spatialShiftVecZ4 s) ⟨i.1, by omega⟩

/-! ### 4. Headline Spectral Mass Gap, Vacuum Uniqueness & Clustering Theorems for 4D Pure `ℤ₂` -/

/-- **Prefactor-Free Spectral Mass Gap (`m = 1`) on ALL of `Ω⊥` in `Z2BulkOSHilbert β hW.1.le`**
for every `β` in `Z2GapWindow`. -/
theorem z2BulkOSTransfer_gap_on_orth_vacuum {β : ℝ} (hW : Z2GapWindow β)
    {v : Z2BulkOSHilbert β hW.1.le} (hOrth : ⟪z2BulkOSVacuum β hW.1.le, v⟫_ℂ = 0) (t : ℕ) :
    ‖z2BulkOSTransfer β hW.1.le t v‖ ≤ Real.exp (-(t : ℝ)) * ‖v‖ := by
  unfold z2BulkOSTransfer
  simpa [neg_one_mul] using osTransferOp_gap_on_orth_vacuum_of_decay
    (z2OSKernelData β hW.1.le) (z2_sitePlane_time_basis_decay hW) hOrth t

/-- **Euclidean Hamiltonian Step-Energy Spectral Gap (`1 ≤ osStepEnergy v`)** for every
non-kernel state `v ∈ osHamiltonianDomain` orthogonal to `Ω` in `Z2BulkOSHilbert β hW.1.le`
(`Z2GapWindow β`). -/
theorem z2BulkOSStepEnergy_ge_one {β : ℝ} (hW : Z2GapWindow β)
    {v : Z2BulkOSHilbert β hW.1.le} (hOrth : ⟪z2BulkOSVacuum β hW.1.le, v⟫_ℂ = 0)
    (hvDom : v ∈ osHamiltonianDomain (D₀ := z2OSKernelData β hW.1.le)) :
    1 ≤ osStepEnergy (D₀ := z2OSKernelData β hW.1.le) v :=
  osStepEnergy_ge_of_gap (z2OSKernelData β hW.1.le) (z2LinkMidBridge β hW.1.le)
    (by
      have h1 := z2BulkOSTransfer_gap_on_orth_vacuum hW hOrth 1
      unfold z2BulkOSTransfer at h1; simpa using h1) hvDom

/-- **Temporal Vacuum Uniqueness in `Z2BulkOSHilbert β hW.1.le` (`Z2GapWindow β`):**
`T_1 v = v ↔ v ∈ Submodule.span ℂ {Ω}` (uniqueness of the `T_1`-invariant vector in the free-BC
OS Hilbert space, not uniqueness of the infinite-volume Gibbs state). -/
theorem z2BulkOSTransfer_fixed_iff_span_vacuum {β : ℝ} (hW : Z2GapWindow β)
    (v : Z2BulkOSHilbert β hW.1.le) :
    z2BulkOSTransfer β hW.1.le 1 v = v ↔ v ∈ Submodule.span ℂ {z2BulkOSVacuum β hW.1.le} :=
  osTransferOp_fixed_iff_span_vacuum (z2OSKernelData β hW.1.le) one_pos
    (fun w => by
      simpa using osTransferOp_subVac_norm_le_of_basis_decay
        (z2OSKernelData β hW.1.le) (z2_sitePlane_time_basis_decay hW) 1 w) v

/-- **Complete Eigenvalue Dichotomy for `z2BulkOSTransfer β hW.1.le 1`** (`Z2GapWindow β`). -/
theorem z2BulkOSTransfer_eigenvalue_gap {β : ℝ} (hW : Z2GapWindow β)
    {v : Z2BulkOSHilbert β hW.1.le} (hv : v ≠ 0) {μ : ℂ}
    (hEig : z2BulkOSTransfer β hW.1.le 1 v = μ • v) :
    (μ = 1 ∧ v ∈ Submodule.span ℂ {z2BulkOSVacuum β hW.1.le}) ∨
    (⟪z2BulkOSVacuum β hW.1.le, v⟫_ℂ = 0 ∧ μ.im = 0 ∧ |μ.re| ≤ Real.exp (-1) ∧
      (μ ≠ 0 → 1 ≤ -Real.log |μ.re|)) :=
  osTransferOp_eigenvalue_gap (z2OSKernelData β hW.1.le) one_pos
    (fun w => by
      simpa using osTransferOp_subVac_norm_le_of_basis_decay
        (z2OSKernelData β hW.1.le) (z2_sitePlane_time_basis_decay hW) 1 w) hv hEig

/-- **Prefactor-Free Exponential Temporal Cluster Decomposition on ALL of `Z2BulkOSHilbert`**
(`Z2GapWindow β`). -/
theorem z2BulkOSTransfer_temporal_cluster {β : ℝ} (hW : Z2GapWindow β)
    (u v : Z2BulkOSHilbert β hW.1.le) (t : ℕ) :
    ‖⟪u, z2BulkOSTransfer β hW.1.le t v⟫_ℂ -
        ⟪u, z2BulkOSVacuum β hW.1.le⟫_ℂ * ⟪z2BulkOSVacuum β hW.1.le, v⟫_ℂ‖ ≤
      Real.exp (-(t : ℝ)) * ‖u‖ * ‖v‖ := by
  unfold z2BulkOSTransfer z2BulkOSVacuum
  simpa [neg_one_mul] using osTransferOp_temporal_cluster (z2OSKernelData β hW.1.le)
    (osTransferOp_subVac_norm_le_of_basis_decay (z2OSKernelData β hW.1.le)
      (z2_sitePlane_time_basis_decay hW)) u v t

/-- **3D Spatial Cluster Decomposition on ALL of `Z2BulkOSHilbert`** along `cocompact (Fin 3 → ℤ)`
(`Z2GapWindow β`). -/
theorem z2BulkOSSpatialShift_tendsto_cluster {β : ℝ} (hW : Z2GapWindow β)
    (u v : Z2BulkOSHilbert β hW.1.le) :
    Tendsto (fun a : Fin 3 → ℤ => ⟪u, z2BulkOSSpatialShift β hW.1.le a v⟫_ℂ)
      (cocompact (Fin 3 → ℤ))
      (nhds (⟪u, z2BulkOSVacuum β hW.1.le⟫_ℂ * ⟪z2BulkOSVacuum β hW.1.le, v⟫_ℂ)) :=
  osSpatialShift_tendsto_cluster_of_basis_decay (z2OSKernelData β hW.1.le)
    (z2BulkOSSpatialSymmetry β hW.1.le) one_pos (z2_sitePlane_spatial_basis_decay hW) u v

/-- **Spatial Vacuum Uniqueness in `Z2BulkOSHilbert β hW.1.le` (`Z2GapWindow β`):**
`(∀ a : Fin 3 → ℤ, U_a v = v) ↔ v ∈ Submodule.span ℂ {Ω}`. -/
theorem z2BulkOSSpatialShift_fixed_iff_span_vacuum {β : ℝ} (hW : Z2GapWindow β)
    (v : Z2BulkOSHilbert β hW.1.le) :
    (∀ a : Fin 3 → ℤ, z2BulkOSSpatialShift β hW.1.le a v = v) ↔
      v ∈ Submodule.span ℂ {z2BulkOSVacuum β hW.1.le} :=
  osSpatialShift_fixed_iff_span_vacuum (z2OSKernelData β hW.1.le)
    (z2BulkOSSpatialSymmetry β hW.1.le) one_pos (z2_sitePlane_spatial_basis_decay hW) v

/-- **Prefactor-Free Spectral Mass Gap (`m = 1`) on ALL of `Ω_{1/2}⊥` in `Z2LinkMidOSHilbert`**
(`Z2GapWindow β`). -/
theorem z2LinkMidOSTransfer_gap_on_orth_vacuum {β : ℝ} (hW : Z2GapWindow β)
    {v : Z2LinkMidOSHilbert β hW.1.le} (hOrth : ⟪z2LinkMidOSVacuum β hW.1.le, v⟫_ℂ = 0) (t : ℕ) :
    ‖z2LinkMidOSTransfer β hW.1.le t v‖ ≤ Real.exp (-(t : ℝ)) * ‖v‖ := by
  unfold z2LinkMidOSTransfer
  simpa [neg_one_mul] using osTransferOp_gap_on_orth_vacuum_of_decay
    (z2LinkMidOSKernelData β hW.1.le) (z2_linkMid_time_basis_decay hW) hOrth t

/-- **Temporal Vacuum Uniqueness in `Z2LinkMidOSHilbert`** (`Z2GapWindow β`). -/
theorem z2LinkMidOSTransfer_fixed_iff_span_vacuum {β : ℝ} (hW : Z2GapWindow β)
    (v : Z2LinkMidOSHilbert β hW.1.le) :
    z2LinkMidOSTransfer β hW.1.le 1 v = v ↔ v ∈ Submodule.span ℂ {z2LinkMidOSVacuum β hW.1.le} :=
  osTransferOp_fixed_iff_span_vacuum (z2LinkMidOSKernelData β hW.1.le) one_pos
    (fun w => by
      simpa using osTransferOp_subVac_norm_le_of_basis_decay
        (z2LinkMidOSKernelData β hW.1.le) (z2_linkMid_time_basis_decay hW) 1 w) v

/-- **Prefactor-Free Exponential Temporal Clustering on `Z2LinkMidOSHilbert`** (`Z2GapWindow β`). -/
theorem z2LinkMidOSTransfer_temporal_cluster {β : ℝ} (hW : Z2GapWindow β)
    (u v : Z2LinkMidOSHilbert β hW.1.le) (t : ℕ) :
    ‖⟪u, z2LinkMidOSTransfer β hW.1.le t v⟫_ℂ -
        ⟪u, z2LinkMidOSVacuum β hW.1.le⟫_ℂ * ⟪z2LinkMidOSVacuum β hW.1.le, v⟫_ℂ‖ ≤
      Real.exp (-(t : ℝ)) * ‖u‖ * ‖v‖ := by
  unfold z2LinkMidOSTransfer z2LinkMidOSVacuum
  simpa [neg_one_mul] using osTransferOp_temporal_cluster (z2LinkMidOSKernelData β hW.1.le)
    (osTransferOp_subVac_norm_le_of_basis_decay (z2LinkMidOSKernelData β hW.1.le)
      (z2_linkMid_time_basis_decay hW)) u v t

/-- **3D Spatial Clustering on `Z2LinkMidOSHilbert`** (`Z2GapWindow β`). -/
theorem z2LinkMidOSSpatialShift_tendsto_cluster {β : ℝ} (hW : Z2GapWindow β)
    (u v : Z2LinkMidOSHilbert β hW.1.le) :
    Tendsto (fun a : Fin 3 → ℤ => ⟪u, z2LinkMidOSSpatialShift β hW.1.le a v⟫_ℂ)
      (cocompact (Fin 3 → ℤ))
      (nhds (⟪u, z2LinkMidOSVacuum β hW.1.le⟫_ℂ * ⟪z2LinkMidOSVacuum β hW.1.le, v⟫_ℂ)) :=
  osSpatialShift_tendsto_cluster_of_basis_decay (z2LinkMidOSKernelData β hW.1.le)
    (z2LinkMidOSSpatialSymmetry β hW.1.le) one_pos (z2_linkMid_spatial_basis_decay hW) u v

/-- **Spatial Vacuum Uniqueness on `Z2LinkMidOSHilbert`** (`Z2GapWindow β`). -/
theorem z2LinkMidOSSpatialShift_fixed_iff_span_vacuum {β : ℝ} (hW : Z2GapWindow β)
    (v : Z2LinkMidOSHilbert β hW.1.le) :
    (∀ a : Fin 3 → ℤ, z2LinkMidOSSpatialShift β hW.1.le a v = v) ↔
      v ∈ Submodule.span ℂ {z2LinkMidOSVacuum β hW.1.le} :=
  osSpatialShift_fixed_iff_span_vacuum (z2LinkMidOSKernelData β hW.1.le)
    (z2LinkMidOSSpatialSymmetry β hW.1.le) one_pos (z2_linkMid_spatial_basis_decay hW) v

end
end SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
