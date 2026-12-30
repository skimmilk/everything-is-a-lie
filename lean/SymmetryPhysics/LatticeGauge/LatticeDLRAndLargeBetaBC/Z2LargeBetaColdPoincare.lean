/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC.Z2LargeBetaPolymerDiff

/-!
# Exact Cold-`+1` BC Discrete Mod-2 Poincaré Lemma & `μZ2` Boltzmann Weight Normalization

Provides the exact low-temperature finite-sum normalization of `μZ2` product expectations and the
discrete relative mod-2 Poincaré lemma for cold-`+1` boundary conditions (`U e = 0 ∈ ZMod 2` on
`boxBoundaryLinks L`):

1. `integral_pi_μZ2_eq_sum` & `glWeight_z2_eq_lowTemp`: exact finite-sum evaluation of `μZ2`
   product integrals and `(cosh β)⁻¹ * exp β * exp (-2β)^{|excited|}` factorization.
2. `coldConfigs4D`, `coldAllowedPlaqs`, `coldClosedCocycles`, `coldCocyclePolymers`, and
   `plaqZ2Z4_bianchi`: exact ambient 3-cube Bianchi identity and cold-BC cocycle spaces.
3. `exists_coldBC_config_iff`: on any 4D box `[lo, lo + L]` with `∀ ρ, 3 ≤ L ρ`, a plaquette set
   `ω : Finset PlaqZ4` arises as `(excitedPlaqs4D U).map (shiftedEmbedPlaq4D lo)` for some
   `U ∈ coldConfigs4D L` iff `ω ∈ coldClosedCocycles lo L`.
-/

open scoped Real ENNReal BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC

open MeasureTheory SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.Z2Deconfinement
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
open SymmetryPhysics.LatticeGauge.GeneralLoopBounds
open SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb

noncomputable section

local instance instTopZMod2ColdP : TopologicalSpace (ZMod 2) := ⊥
local instance instDiscZMod2ColdP : DiscreteTopology (ZMod 2) := ⟨rfl⟩
local instance instBorelZMod2ColdP : BorelSpace (ZMod 2) :=
  ⟨le_antisymm
    (fun s _ => MeasurableSpace.measurableSet_generateFrom (isOpen_discrete s))
    (fun _ _ => MeasurableSpace.measurableSet_top)⟩

/-! ### 1. Universal `μZ2` Product Integral & Boltzmann Weight Normalization -/

/-- Exact finite-sum evaluation of any function against the uniform product measure
`Measure.pi fun _ : ι => μZ2` on `ι → ZMod 2`. -/
lemma integral_pi_μZ2_eq_sum {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (ι → ZMod 2) → ℝ) :
    ∫ U : ι → ZMod 2, g U ∂(Measure.pi fun _ : ι => μZ2) =
      ((1 / 2 : ℝ) ^ Fintype.card ι) * ∑ U : ι → ZMod 2, g U := by
  rw [MeasureTheory.integral_fintype Integrable.of_finite, Finset.mul_sum]
  refine Finset.sum_congr rfl fun U _ => ?_
  have hSing : (Measure.pi fun _ : ι => μZ2) {U} = (1 / 2 : ℝ≥0∞) ^ Fintype.card ι := by
    rw [show ({U} : Set (ι → ZMod 2)) = Set.univ.pi (fun i => {U i}) by
          ext V; simp [funext_iff],
        Measure.pi_pi]
    simp [μZ2_singleton]
  rw [Measure.real, hSing, ENNReal.toReal_pow, smul_eq_mul]
  congr 1; simp

lemma one_add_tanh_mul_z2Spin_eq (β : ℝ) (x : ZMod 2) :
    1 + Real.tanh β * z2Spin x =
      (Real.cosh β)⁻¹ * Real.exp β * (if x = 1 then Real.exp (-2 * β) else 1) := by
  have hc : Real.cosh β ≠ 0 := (Real.cosh_pos β).ne'
  rw [Real.tanh_eq_sinh_div_cosh]
  rcases z2_cases x with rfl | rfl
  · simp only [z2Spin_zero, mul_one, zero_ne_one, ↓reduceIte, mul_one]
    have hSum : Real.cosh β + Real.sinh β = Real.exp β := Real.cosh_add_sinh β
    field_simp [hc]; linarith
  · simp only [z2Spin_one, mul_neg_one, ↓reduceIte]
    have hSub : Real.cosh β - Real.sinh β = Real.exp (-β) := Real.cosh_sub_sinh β
    have hExp : Real.exp β * Real.exp (-2 * β) = Real.exp (-β) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_assoc, hExp]; field_simp [hc]; linarith

lemma glWeight_z2_eq_lowTemp {L : Fin 4 → ℕ} (β : ℝ) (U : Z2Config4D L) :
    glWeight (boxPlaqLattice L) (boxPlaqPerturbOf (z2PlaqPhi β)) U =
      ((Real.cosh β)⁻¹ * Real.exp β) ^ Fintype.card (Z2D4.Plaq4D L) *
        (Real.exp (-2 * β)) ^ (excitedPlaqs4D U).card := by
  rw [boxPlaqPerturbOf_z2PlaqPhi_eq β]
  unfold glWeight z2PlaqPerturb
  change (∏ p : Z2D4.Plaq4D L, (1 + Real.tanh β * z2Spin (plaqZ2_4D U p))) = _
  simp_rw [one_add_tanh_mul_z2Spin_eq β]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  congr 1
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const_one, mul_one]
  rfl

/-! ### 2. Cold-`+1` Configurations, Allowed Plaquettes & Exact Relative Mod-2 Poincaré Lemma -/

/-- Cold-`+1` boundary configurations on `[0, L]`: `U e = 0` on every link in `boxBoundaryLinks L`. -/
def coldConfigs4D (L : Fin 4 → ℕ) : Finset (Z2Config4D L) :=
  Finset.univ.filter fun U => ∀ e ∈ boxBoundaryLinks L, U e = 0

/-- Plaquettes of `[lo, lo + L]` containing at least one interior link (not contained in `∂`). -/
def coldAllowedPlaqs (lo : SiteZ4) (L : Fin 4 → ℕ) : Finset PlaqZ4 :=
  (Finset.univ.filter fun p : Z2D4.Plaq4D L => ¬ (plaq4DEdges p ⊆ boxBoundaryLinks L)).map
    (shiftedEmbedPlaq4D lo)

/-- Globally closed mod-2 cocycles supported in `coldAllowedPlaqs lo L`. -/
def coldClosedCocycles (lo : SiteZ4) (L : Fin 4 → ℕ) : Finset (Finset PlaqZ4) :=
  @Finset.filter _ (fun ω => ∀ c : Cube3Z4, coboundaryZ4 ω c = 0) (Classical.decPred _)
    (coldAllowedPlaqs lo L).powerset

/-- 3-cube-connected globally closed cocycle polymers supported in `coldAllowedPlaqs lo L`. -/
def coldCocyclePolymers (lo : SiteZ4) (L : Fin 4 → ℕ) : Finset CubeClusterZ4 :=
  @Finset.filter _ (fun γ => γ.plaqs ⊆ coldAllowedPlaqs lo L ∧ ∀ c : Cube3Z4, coboundaryZ4 γ.plaqs c = 0)
    (Classical.decPred _) (cocyclePolymers lo L)

lemma coldCocyclePolymers_subset (lo : SiteZ4) (L : Fin 4 → ℕ) :
    coldCocyclePolymers lo L ⊆ cocyclePolymers lo L :=
  @Finset.filter_subset _ _ (Classical.decPred _) _

lemma plaqZ2Z4_eq_four' (U : LinkZ4 → ZMod 2) (μ ν : Fin 4) (hlt : μ < ν) (x : SiteZ4) :
    plaqZ2Z4 U (⟨(μ, ν), hlt⟩, x) =
      U (μ, x) + U (ν, stepZ4 x μ) + U (μ, stepZ4 x ν) + U (ν, x) := by
  have hne : μ ≠ ν := ne_of_lt hlt
  have hD : ∀ {a b : Fin 4} {u w : SiteZ4}, a ≠ b → (a, u) ≠ (b, w) := fun h hEq => h (congrArg Prod.fst hEq)
  have h13 : (μ, x) ≠ (μ, stepZ4 x ν) := fun h => (stepZ4_ne_self x ν).symm (congrArg Prod.snd h)
  have h24 : (ν, stepZ4 x μ) ≠ (ν, x) := fun h => stepZ4_ne_self x μ (congrArg Prod.snd h)
  unfold plaqZ2Z4 plaqEdgesZ4
  rw [Finset.sum_insert (by simp [hD hne, h13]), Finset.sum_insert (by simp [hD hne.symm, h24]),
      Finset.sum_insert (by simp [hD hne]), Finset.sum_singleton]; ring

lemma plaqEdgesZ4_shiftedEmbedPlaq4D (lo : SiteZ4) {L : Fin 4 → ℕ} (p : Z2D4.Plaq4D L) :
    plaqEdgesZ4 (shiftedEmbedPlaq4D lo p) = (plaq4DEdges p).map (shiftedEmbedLink4D lo) := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
  rw [SU2D4Coupled.plaq4DEdges_eq_four]; unfold plaqEdgesZ4
  simp only [Finset.map_insert, Finset.map_singleton]
  have hStep : ∀ (α : Fin 4) (hα : (v α).val < L α),
      shiftSiteZ4 lo (embedSite4D (stepSite v α hα)) = stepZ4 (shiftSiteZ4 lo (embedSite4D v)) α := fun α hα => by
    funext ρ; by_cases hρ : ρ = α
    · subst hρ; simp [shiftSiteZ4, embedSite4D, stepSite, stepZ4]; omega
    · simp [shiftSiteZ4, embedSite4D, stepSite, stepZ4, Function.update_of_ne hρ]
  have h1 : shiftedEmbedLink4D lo (SU2D4Coupled.plaqEdge1 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) =
      (μ, shiftSiteZ4 lo (embedSite4D v)) := rfl
  have h2 : shiftedEmbedLink4D lo (SU2D4Coupled.plaqEdge2 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) =
      (ν, stepZ4 (shiftSiteZ4 lo (embedSite4D v)) μ) :=
    Prod.ext rfl (hStep μ hμ)
  have h3 : shiftedEmbedLink4D lo (SU2D4Coupled.plaqEdge3 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) =
      (μ, stepZ4 (shiftSiteZ4 lo (embedSite4D v)) ν) :=
    Prod.ext rfl (hStep ν hν)
  have h4 : shiftedEmbedLink4D lo (SU2D4Coupled.plaqEdge4 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) =
      (ν, shiftSiteZ4 lo (embedSite4D v)) := rfl
  rw [h1, h2, h3, h4]; rfl

lemma plaqZ2Z4_bianchi (U : LinkZ4 → ZMod 2) (c : Cube3Z4) :
    (∑ p ∈ cube3FacesZ4 c, plaqZ2Z4 U p) = 0 := by
  rcases c with ⟨σ, v⟩
  have hStepComm : ∀ (x : SiteZ4) (a b : Fin 4), stepZ4 (stepZ4 x a) b = stepZ4 (stepZ4 x b) a := fun x a b => by
    funext ρ; by_cases h1 : ρ = a <;> by_cases h2 : ρ = b
    · subst h1; subst h2; rfl
    · subst h1; simp [stepZ4, Function.update_of_ne h2]
    · subst h2; simp [stepZ4, Function.update_of_ne h1]
    · simp [stepZ4, Function.update_of_ne h1, Function.update_of_ne h2]
  have hSix : ∀ {μ ν ρ : Fin 4} (h1 : μ < ν) (h2 : ν < ρ),
      let S : Finset PlaqZ4 := {(⟨(μ, ν), h1⟩, v), (⟨(μ, ν), h1⟩, stepZ4 v ρ),
        (⟨(μ, ρ), lt_trans h1 h2⟩, v), (⟨(μ, ρ), lt_trans h1 h2⟩, stepZ4 v ν),
        (⟨(ν, ρ), h2⟩, v), (⟨(ν, ρ), h2⟩, stepZ4 v μ)}
      (∑ p ∈ S, plaqZ2Z4 U p) = 0 := fun {μ ν ρ} h1 h2 => by
    have hS : ∀ {a b : Fin 4} {hab : a < b} {d : Fin 4},
        ((⟨(a, b), hab⟩, v) : PlaqZ4) ≠ (⟨(a, b), hab⟩, stepZ4 v d) := fun hEq =>
      (stepZ4_ne_self v _).symm (congrArg Prod.snd hEq)
    have hD : ∀ {a b c d : Fin 4} {hab : a < b} {hcd : c < d} {u w : SiteZ4},
        (a, b) ≠ (c, d) → ((⟨(a, b), hab⟩, u) : PlaqZ4) ≠ (⟨(c, d), hcd⟩, w) := fun h hEq =>
      h (congrArg (fun p : PlaqZ4 => p.1.1) hEq)
    have hne1 : (μ, ν) ≠ (μ, ρ) := fun h => ne_of_lt h2 (Prod.mk.inj h).2
    have hne2 : (μ, ν) ≠ (ν, ρ) := fun h => ne_of_lt h1 (Prod.mk.inj h).1
    have hne3 : (μ, ρ) ≠ (ν, ρ) := fun h => ne_of_lt h1 (Prod.mk.inj h).1
    simp only [Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      hS, hD hne1, hD hne2, hD hne3, or_self, not_false_eq_true]
    rw [plaqZ2Z4_eq_four' U μ ν h1 v, plaqZ2Z4_eq_four' U μ ν h1 (stepZ4 v ρ),
        plaqZ2Z4_eq_four' U μ ρ (lt_trans h1 h2) v, plaqZ2Z4_eq_four' U μ ρ (lt_trans h1 h2) (stepZ4 v ν),
        plaqZ2Z4_eq_four' U ν ρ h2 v, plaqZ2Z4_eq_four' U ν ρ h2 (stepZ4 v μ),
        hStepComm v ρ μ, hStepComm v ρ ν, hStepComm v ν μ]
    have h2z : ∀ a : ZMod 2, a + a = 0 := z2_add_self
    linear_combination h2z (U (μ, v)) + h2z (U (ν, v)) + h2z (U (ρ, v)) +
      h2z (U (μ, stepZ4 v ν)) + h2z (U (μ, stepZ4 v ρ)) + h2z (U (ν, stepZ4 v μ)) +
      h2z (U (ν, stepZ4 v ρ)) + h2z (U (ρ, stepZ4 v μ)) + h2z (U (ρ, stepZ4 v ν)) +
      h2z (U (μ, stepZ4 (stepZ4 v ν) ρ)) + h2z (U (ν, stepZ4 (stepZ4 v μ) ρ)) +
      h2z (U (ρ, stepZ4 (stepZ4 v μ) ν))
  fin_cases σ <;> (dsimp only [cube3FacesZ4, cube3Dirs]; exact hSix (by decide) (by decide))

lemma plaqZ2Z4_extendBoxG_zero {lo : SiteZ4} {L : Fin 4 → ℕ}
    {U : Z2Config4D L} (hCold : U ∈ coldConfigs4D L) (q : PlaqZ4) :
    plaqZ2Z4 (extendBoxG lo U 0) q =
      if q ∈ (excitedPlaqs4D U).map (shiftedEmbedPlaq4D lo) then 1 else 0 := by
  have hColdU := (Finset.mem_filter.mp hCold).2
  have hExtZero : ∀ e : LinkZ4, (∀ e₁ : Link4D L, shiftedEmbedLink4D lo e₁ = e → e₁ ∈ boxBoundaryLinks L) →
      extendBoxG lo U 0 e = 0 := fun e hB => by
    by_cases hEx : ∃ e₁ : Link4D L, shiftedEmbedLink4D lo e₁ = e
    · rcases hEx with ⟨e₁, rfl⟩; rw [extendBoxG_apply_emb]; exact hColdU e₁ (hB e₁ rfl)
    · unfold extendBoxG; rw [dif_neg hEx]; rfl
  by_cases hIn : q ∈ shiftedBoxPlaqs lo L
  · rw [shiftedBoxPlaqs_eq_map] at hIn
    rcases Finset.mem_map.mp hIn with ⟨p, _, rfl⟩
    have hMem : shiftedEmbedPlaq4D lo p ∈ (excitedPlaqs4D U).map (shiftedEmbedPlaq4D lo) ↔
        plaqZ2_4D U p = 1 := by simp [excitedPlaqs4D]
    have hCurl : plaqZ2Z4 (extendBoxG lo U 0) (shiftedEmbedPlaq4D lo p) = plaqZ2_4D U p := by
      unfold plaqZ2Z4 plaqZ2_4D
      rw [plaqEdgesZ4_shiftedEmbedPlaq4D lo p, Finset.sum_map]
      exact Finset.sum_congr rfl fun e _ => extendBoxG_apply_emb lo U 0 e
    rw [hCurl]; split_ifs with hM
    · exact hMem.mp hM
    · exact (z2_cases _).resolve_right (mt hMem.mpr hM)
  · have hNotMem : q ∉ (excitedPlaqs4D U).map (shiftedEmbedPlaq4D lo) := fun hM => by
      rcases Finset.mem_map.mp hM with ⟨p, _, rfl⟩
      exact hIn (shiftedBoxPlaqs_eq_map lo L ▸ Finset.mem_map.mpr ⟨p, Finset.mem_univ _, rfl⟩)
    rw [if_neg hNotMem]
    refine Finset.sum_eq_zero fun e he => hExtZero e fun e₁ he₁ => ?_
    by_contra hInt
    have hNotB : ∀ ρ : Fin 4, 1 ≤ (e₁.2.1 ρ).val ∧ (e₁.2.1 ρ).val < L ρ ∧
        (ρ = e₁.1 → (e₁.2.1 ρ).val + 1 < L ρ) := fun ρ => by
      have hM : ¬ (∃ σ : Fin 4, (e₁.2.1 σ).val = 0 ∨ (e₁.2.1 σ).val = L σ ∨
          (σ = e₁.1 ∧ (e₁.2.1 σ).val + 1 = L σ)) := fun h => hInt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      push Not at hM; have := hM ρ; have := (e₁.2.1 ρ).isLt; have := e₁.2.2
      exact ⟨by omega, by omega, fun hEq => by subst hEq; omega⟩
    rcases q with ⟨⟨⟨μ, ν⟩, hlt⟩, w⟩
    simp only [plaqEdgesZ4, Finset.mem_insert, Finset.mem_singleton] at he
    have hInBox : (⟨(μ, ν), hlt⟩, w) ∈ shiftedBoxPlaqs lo L := by
      rw [mem_shiftedBoxPlaqs_iff]
      have hC : ∀ ρ : Fin 4, lo ρ ≤ w ρ ∧ w ρ + (if ρ = μ ∨ ρ = ν then 1 else 0) ≤ lo ρ + (L ρ : ℤ) := by
        rcases he with rfl | rfl | rfl | rfl <;> intro ρ <;>
        · have hCoord := congrArg (fun x : LinkZ4 => x.2 ρ) he₁
          simp only [shiftedEmbedLink4D_apply, shiftSiteZ4, embedSite4D] at hCoord
          have hB := hNotB ρ
          by_cases hρμ : ρ = μ
          · subst ρ; simp only [stepZ4, Function.update_self, true_or, ↓reduceIte] at hCoord ⊢
            by_cases hμν : μ = ν
            · exact absurd hμν (ne_of_lt hlt)
            · try simp only [Function.update_of_ne hμν] at hCoord
              omega
          · by_cases hρν : ρ = ν
            · subst ρ; simp only [stepZ4, Function.update_self, Function.update_of_ne hρμ, or_true, ↓reduceIte] at hCoord ⊢
              omega
            · simp only [stepZ4, Function.update_of_ne hρμ, Function.update_of_ne hρν, hρμ, hρν, or_self, ↓reduceIte] at hCoord ⊢
              omega
      intro ρ; have := hC ρ; unfold plaqLoZ4 plaqHiZ4; dsimp only at *; split_ifs at * <;> omega
    exact hIn hInBox

/-- **Exact Cold-`+1` BC Discrete Mod-2 Poincaré Lemma:** On any 4D box `[lo, lo + L]` with
`∀ ρ, 3 ≤ L ρ`, a plaquette set `ω : Finset PlaqZ4` arises as `(excitedPlaqs4D U).map (shiftedEmbedPlaq4D lo)`
for some cold-`+1` configuration `U ∈ coldConfigs4D L` iff `ω ∈ coldClosedCocycles lo L`. -/
theorem exists_coldBC_config_iff {lo : SiteZ4} {L : Fin 4 → ℕ} (hL3 : ∀ ρ, 3 ≤ L ρ)
    (ω : Finset PlaqZ4) :
    (∃ U ∈ coldConfigs4D L, (excitedPlaqs4D U).map (shiftedEmbedPlaq4D lo) = ω) ↔
      ω ∈ coldClosedCocycles lo L := by
  classical
  constructor
  · rintro ⟨U, hCold, rfl⟩
    have hColdU := (Finset.mem_filter.mp hCold).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, fun c => ?_⟩
    · refine Finset.map_subset_map.mpr fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hSub => ?_⟩
      have h1 : plaqZ2_4D U p = 1 := (Finset.mem_filter.mp hp).2
      have h0 : plaqZ2_4D U p = 0 := Finset.sum_eq_zero fun e he => hColdU e (hSub he)
      rw [h0] at h1; exact zero_ne_one h1
    · unfold coboundaryZ4
      rw [Finset.sum_congr rfl fun p _ => (plaqZ2Z4_extendBoxG_zero hCold p).symm]
      exact plaqZ2Z4_bianchi (extendBoxG lo U 0) c
  · intro hω
    rcases Finset.mem_filter.mp hω with ⟨hSubPow, hCl⟩
    have hSub : ω ⊆ coldAllowedPlaqs lo L := Finset.mem_powerset.mp hSubPow
    let a : SiteZ4 := lo
    let b : SiteZ4 := fun ρ => lo ρ + (L ρ : ℤ) - 1
    have hab : ∀ ρ, a ρ ≤ b ρ := fun ρ => by have := hL3 ρ; dsimp only [a, b]; omega
    have hNotColdFace : ∀ (p : PlaqZ4) (ρ : Fin 4), p ∈ coldAllowedPlaqs lo L →
        a ρ ≤ p.2 ρ ∧ p.2 ρ ≤ b ρ ∧ (ρ ≠ p.1.1.1 → ρ ≠ p.1.1.2 → lo ρ + 1 ≤ p.2 ρ) := fun p ρ hp => by
      rcases Finset.mem_map.mp hp with ⟨q, hqF, rfl⟩
      have hEx : ∃ e ∈ plaq4DEdges q, e ∉ boxBoundaryLinks L := by
        by_contra hAll; push Not at hAll; exact (Finset.mem_filter.mp hqF).2 hAll
      rcases hEx with ⟨e, heq, heInt⟩
      have hNotB : ∀ σ : Fin 4, 1 ≤ (e.2.1 σ).val ∧ (e.2.1 σ).val < L σ ∧
          (σ = e.1 → (e.2.1 σ).val + 1 < L σ) := fun σ => by
        have hM : ¬ (∃ τ : Fin 4, (e.2.1 τ).val = 0 ∨ (e.2.1 τ).val = L τ ∨
            (τ = e.1 ∧ (e.2.1 τ).val + 1 = L τ)) := fun h => heInt (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
        push Not at hM; have := hM σ; have := (e.2.1 σ).isLt; have := e.2.2
        exact ⟨by omega, by omega, fun hEq => by subst hEq; omega⟩
      rcases q with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
      rw [SU2D4Coupled.plaq4DEdges_eq_four] at heq; simp only [Finset.mem_insert, Finset.mem_singleton] at heq
      have hv0 := (v ρ).isLt; have hBρ := hNotB ρ
      simp only [shiftedEmbedPlaq4D_apply, shiftSiteZ4, embedSite4D, a, b]
      rcases heq with rfl | rfl | rfl | rfl
      · dsimp only [SU2D4Coupled.plaqEdge1] at hBρ ⊢; exact ⟨by omega, by omega, fun _ _ => by omega⟩
      · dsimp only [SU2D4Coupled.plaqEdge2, stepSite] at hBρ ⊢
        by_cases hρμ : ρ = μ
        · subst hρμ; simp only [Function.update_self] at hBρ; exact ⟨by omega, by omega, fun h _ => absurd rfl h⟩
        · simp only [Function.update_of_ne hρμ] at hBρ; exact ⟨by omega, by omega, fun _ _ => by omega⟩
      · dsimp only [SU2D4Coupled.plaqEdge3, stepSite] at hBρ ⊢
        by_cases hρν : ρ = ν
        · subst hρν; simp only [Function.update_self] at hBρ; exact ⟨by omega, by omega, fun _ h => absurd rfl h⟩
        · simp only [Function.update_of_ne hρν] at hBρ; exact ⟨by omega, by omega, fun _ _ => by omega⟩
      · dsimp only [SU2D4Coupled.plaqEdge4] at hBρ ⊢; exact ⟨by omega, by omega, fun _ _ => by omega⟩
    obtain ⟨U₁, hCurl₁, hSupp₁⟩ := exists_compact_potential_Z2 hCl hab
      fun p hp ρ => ⟨(hNotColdFace p ρ (hSub hp)).1, (hNotColdFace p ρ (hSub hp)).2.1⟩
    have hU₁zeroOut : ∀ (e : LinkZ4), (∃ ρ, e.2 ρ < lo ρ ∨ lo ρ + (L ρ : ℤ) - 1 < e.2 ρ) → U₁ e = 0 :=
      fun e ⟨ρ, hOut⟩ => by_contra fun hne => by have := hSupp₁ e hne ρ; dsimp only [a, b] at this; omega
    have hU₁faceLo : ∀ (μ : Fin 4) (x : SiteZ4) (ρ : Fin 4), ρ ≠ μ → x ρ = lo ρ → U₁ (μ, x) = 0 :=
      fun μ x ρ hne hxρ => by
        have hPlaq : ∀ {α β : Fin 4} (hlt : α < β), plaqZ2Z4 U₁ (⟨(α, β), hlt⟩, unstepZ4 x ρ) = 0 := fun hlt => by
          rw [hCurl₁]; exact if_neg fun hp => by
            have := (hNotColdFace _ ρ (hSub hp)).1; dsimp only [a, unstepZ4] at this; simp [hxρ] at this
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · have h0 := hPlaq hlt
          rw [plaqZ2Z4_eq_four' U₁ ρ μ hlt (unstepZ4 x ρ), stepZ4_unstepZ4,
              hU₁zeroOut (ρ, unstepZ4 x ρ) ⟨ρ, Or.inl (by simp [unstepZ4, hxρ])⟩,
              hU₁zeroOut (ρ, stepZ4 (unstepZ4 x ρ) μ) ⟨ρ, Or.inl (by simp [stepZ4, unstepZ4, hne, hxρ])⟩,
              hU₁zeroOut (μ, unstepZ4 x ρ) ⟨ρ, Or.inl (by simp [unstepZ4, hxρ])⟩] at h0
          simpa using h0
        · have h0 := hPlaq hlt
          rw [plaqZ2Z4_eq_four' U₁ μ ρ hlt (unstepZ4 x ρ), stepZ4_unstepZ4,
              hU₁zeroOut (μ, unstepZ4 x ρ) ⟨ρ, Or.inl (by simp [unstepZ4, hxρ])⟩,
              hU₁zeroOut (ρ, stepZ4 (unstepZ4 x ρ) μ) ⟨ρ, Or.inl (by simp [stepZ4, unstepZ4, hne, hxρ])⟩,
              hU₁zeroOut (ρ, unstepZ4 x ρ) ⟨ρ, Or.inl (by simp [unstepZ4, hxρ])⟩] at h0
          simpa using h0
    have hCornerFlat : ∀ (p : PlaqZ4),
        (∀ e ∈ plaqEdgesZ4 p, ∃ ρ, e.2 ρ ≤ lo ρ ∨ lo ρ + (L ρ : ℤ) ≤ e.2 ρ ∨ (ρ = e.1 ∧ e.2 ρ = lo ρ + (L ρ : ℤ) - 1)) →
        plaqZ2Z4 U₁ p = 0 := fun p hAllB => by
      rw [hCurl₁]; refine if_neg fun hp => ?_
      rcases Finset.mem_map.mp (hSub hp) with ⟨q, hqF, hqEq⟩
      apply (Finset.mem_filter.mp hqF).2; intro e heq
      have heZ4 : shiftedEmbedLink4D lo e ∈ plaqEdgesZ4 p := by
        rw [← hqEq, plaqEdgesZ4_shiftedEmbedPlaq4D]; exact Finset.mem_map.mpr ⟨e, heq, rfl⟩
      obtain ⟨ρ, hρ⟩ := hAllB _ heZ4
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨ρ, ?_⟩⟩
      simp only [shiftedEmbedLink4D_apply, shiftSiteZ4, embedSite4D] at hρ
      have := (e.2.1 ρ).isLt; rcases hρ with h1 | h2 | ⟨h3, h4⟩ <;> [omega; omega; exact Or.inr (Or.inr ⟨h3, by omega⟩)]
    let inInner (x : SiteZ4) : Prop := ∀ ρ : Fin 4, lo ρ + 1 ≤ x ρ ∧ x ρ ≤ lo ρ + (L ρ : ℤ) - 1
    let radVal (x : SiteZ4) (μ : Fin 4) : ZMod 2 :=
      if x μ = lo μ + 1 then U₁ (μ, unstepZ4 x μ) else U₁ (μ, x)
    let isRadDir (x : SiteZ4) (μ : Fin 4) : Prop := x μ = lo μ + 1 ∨ x μ = lo μ + (L μ : ℤ) - 1
    have hRadEq : ∀ (x : SiteZ4), inInner x → ∀ (μ ν : Fin 4), isRadDir x μ → isRadDir x ν →
        radVal x μ = radVal x ν := fun x hx μ ν hμ hν => by
      by_cases hEq : μ = ν; · subst hEq; rfl
      have hSym : ∀ {α β : Fin 4}, α < β → isRadDir x α → isRadDir x β → radVal x α = radVal x β :=
        fun {α β} hlt hα hβ => by
          have hLα := hL3 α; have hLβ := hL3 β; have hne : α ≠ β := ne_of_lt hlt
          rcases hα with hαLo | hαHi <;> rcases hβ with hβLo | hβHi
          · let w := unstepZ4 (unstepZ4 x α) β
            have hFlat : plaqZ2Z4 U₁ (⟨(α, β), hlt⟩, w) = 0 := hCornerFlat _ fun e he => by
              simp only [plaqEdgesZ4, Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl | rfl | rfl
              · exact ⟨β, Or.inl (by simp [w, unstepZ4, Function.update_of_ne hne.symm, hβLo])⟩
              · exact ⟨β, Or.inl (by simp [w, stepZ4, unstepZ4, Function.update_of_ne hne.symm, hβLo])⟩
              · exact ⟨α, Or.inl (by simp [w, stepZ4, unstepZ4, Function.update_of_ne hne, hαLo])⟩
              · exact ⟨α, Or.inl (by simp [w, unstepZ4, Function.update_of_ne hne, hαLo])⟩
            have hSα : stepZ4 w α = unstepZ4 x β := funext fun ρ => by
              by_cases h1 : ρ = α <;> by_cases h2 : ρ = β
              · subst h1; exact absurd h2 hne
              · subst h1; simp [w, stepZ4, unstepZ4, Function.update_of_ne h2]
              · subst h2; simp [w, stepZ4, unstepZ4, Function.update_of_ne h1]
              · simp [w, stepZ4, unstepZ4, Function.update_of_ne h1, Function.update_of_ne h2]
            have hSβ : stepZ4 w β = unstepZ4 x α := funext fun ρ => by
              by_cases h1 : ρ = α <;> by_cases h2 : ρ = β
              · subst h1; exact absurd h2 hne
              · subst h1; simp [w, stepZ4, unstepZ4, Function.update_of_ne h2]
              · subst h2; simp [w, stepZ4, unstepZ4, Function.update_of_ne h1]
              · simp [w, stepZ4, unstepZ4, Function.update_of_ne h1, Function.update_of_ne h2]
            rw [plaqZ2Z4_eq_four' U₁ α β hlt w, hSα, hSβ,
                hU₁faceLo α w β hne.symm (by simp [w, unstepZ4, Function.update_of_ne hne.symm, hβLo]),
                hU₁faceLo β w α hne (by simp [w, unstepZ4, Function.update_of_ne hne, hαLo])] at hFlat
            simp only [radVal, if_pos hαLo, if_pos hβLo]
            linear_combination hFlat - z2_add_self (U₁ (β, unstepZ4 x β))
          · let w := unstepZ4 x α
            have hFlat : plaqZ2Z4 U₁ (⟨(α, β), hlt⟩, w) = 0 := hCornerFlat _ fun e he => by
              simp only [plaqEdgesZ4, Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl | rfl | rfl
              · exact ⟨α, Or.inl (by simp [w, unstepZ4, hαLo])⟩
              · exact ⟨β, Or.inr (Or.inr ⟨rfl, by simp [w, stepZ4, unstepZ4, Function.update_of_ne hne.symm, hβHi]⟩)⟩
              · exact ⟨β, Or.inr (Or.inl (by simp [w, stepZ4, unstepZ4, Function.update_of_ne hne.symm, hβHi]))⟩
              · exact ⟨α, Or.inl (by simp [w, unstepZ4, hαLo])⟩
            rw [plaqZ2Z4_eq_four' U₁ α β hlt w, stepZ4_unstepZ4,
                hU₁zeroOut (α, stepZ4 w β) ⟨β, Or.inr (by simp [w, stepZ4, unstepZ4, Function.update_of_ne hne.symm, hβHi])⟩,
                hU₁faceLo β w α hne (by simp [w, unstepZ4, hαLo])] at hFlat
            simp only [radVal, if_pos hαLo, if_neg (by omega : x β ≠ lo β + 1)]
            linear_combination hFlat - z2_add_self (U₁ (β, x))
          · let w := unstepZ4 x β
            have hFlat : plaqZ2Z4 U₁ (⟨(α, β), hlt⟩, w) = 0 := hCornerFlat _ fun e he => by
              simp only [plaqEdgesZ4, Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl | rfl | rfl
              · exact ⟨β, Or.inl (by simp [w, unstepZ4, hβLo])⟩
              · exact ⟨α, Or.inr (Or.inl (by simp [w, stepZ4, unstepZ4, Function.update_of_ne hne, hαHi]))⟩
              · exact ⟨α, Or.inr (Or.inr ⟨rfl, by simp [w, stepZ4, unstepZ4, Function.update_of_ne hne, hαHi]⟩)⟩
              · exact ⟨β, Or.inl (by simp [w, unstepZ4, hβLo])⟩
            rw [plaqZ2Z4_eq_four' U₁ α β hlt w, stepZ4_unstepZ4,
                hU₁zeroOut (β, stepZ4 w α) ⟨α, Or.inr (by simp [w, stepZ4, unstepZ4, Function.update_of_ne hne, hαHi])⟩,
                hU₁faceLo α w β hne.symm (by simp [w, unstepZ4, hβLo])] at hFlat
            simp only [radVal, if_neg (by omega : x α ≠ lo α + 1), if_pos hβLo]
            linear_combination hFlat - z2_add_self (U₁ (β, unstepZ4 x β))
          · have hFlat : plaqZ2Z4 U₁ (⟨(α, β), hlt⟩, x) = 0 := hCornerFlat _ fun e he => by
              simp only [plaqEdgesZ4, Finset.mem_insert, Finset.mem_singleton] at he
              rcases he with rfl | rfl | rfl | rfl
              · exact ⟨α, Or.inr (Or.inr ⟨rfl, hαHi⟩)⟩
              · exact ⟨α, Or.inr (Or.inl (by simp [stepZ4, hαHi]))⟩
              · exact ⟨β, Or.inr (Or.inl (by simp [stepZ4, hβHi]))⟩
              · exact ⟨β, Or.inr (Or.inr ⟨rfl, hβHi⟩)⟩
            rw [plaqZ2Z4_eq_four' U₁ α β hlt x,
                hU₁zeroOut (β, stepZ4 x α) ⟨α, Or.inr (by simp [stepZ4, hαHi])⟩,
                hU₁zeroOut (α, stepZ4 x β) ⟨β, Or.inr (by simp [stepZ4, hβHi])⟩] at hFlat
            simp only [radVal, if_neg (by omega : x α ≠ lo α + 1), if_neg (by omega : x β ≠ lo β + 1)]
            linear_combination hFlat - z2_add_self (U₁ (β, x))
      rcases lt_or_gt_of_ne hEq with hlt | hlt
      · exact hSym hlt hμ hν
      · exact (hSym hlt hν hμ).symm
    let ψ : SiteZ4 → ZMod 2 := fun x =>
      if hIn : inInner x then
        if hEx : ∃ μ : Fin 4, isRadDir x μ then radVal x (Classical.choose hEx) else 0
      else 0
    have hPsiRad : ∀ (x : SiteZ4), inInner x → ∀ (μ : Fin 4), isRadDir x μ → ψ x = radVal x μ :=
      fun x hx μ hμ => by
        dsimp only [ψ]; rw [dif_pos hx, dif_pos ⟨μ, hμ⟩]
        exact hRadEq x hx _ μ (Classical.choose_spec ⟨μ, hμ⟩) hμ
    let U₂ : LinkZ4 → ZMod 2 := fun e => U₁ e + ψ (stepZ4 e.2 e.1) + ψ e.2
    have hCurl₂ : ∀ p : PlaqZ4, plaqZ2Z4 U₂ p = if p ∈ ω then 1 else 0 := fun p => by
      rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, x⟩
      have hComm : stepZ4 (stepZ4 x μ) ν = stepZ4 (stepZ4 x ν) μ := funext fun ρ => by
        by_cases h1 : ρ = μ <;> by_cases h2 : ρ = ν
        · subst h1; subst h2; rfl
        · subst h1; simp [stepZ4, Function.update_of_ne h2]
        · subst h2; simp [stepZ4, Function.update_of_ne h1]
        · simp [stepZ4, Function.update_of_ne h1, Function.update_of_ne h2]
      rw [← hCurl₁, plaqZ2Z4_eq_four' U₂ μ ν hlt x, plaqZ2Z4_eq_four' U₁ μ ν hlt x]
      dsimp only [U₂]; rw [hComm]
      linear_combination z2_add_self (ψ x) + z2_add_self (ψ (stepZ4 x μ)) +
        z2_add_self (ψ (stepZ4 x ν)) + z2_add_self (ψ (stepZ4 (stepZ4 x ν) μ))
    let Ubox : Z2Config4D L := fun e => U₂ (shiftedEmbedLink4D lo e)
    have hUboxCold : Ubox ∈ coldConfigs4D L := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e heB => ?_⟩
      rcases e with ⟨μ, ⟨v, hv⟩⟩
      let x := shiftSiteZ4 lo (embedSite4D v)
      change U₁ (μ, x) + ψ (stepZ4 x μ) + ψ x = 0
      rcases (Finset.mem_filter.mp heB).2 with ⟨ρ, h0 | hL | ⟨hEq, hL1⟩⟩
      · dsimp only at h0
        by_cases hρμ : ρ = μ
        · subst ρ
          have hxμ : x μ = lo μ := by simp [x, shiftSiteZ4, embedSite4D, h0]
          have hPsiX : ψ x = 0 := by dsimp only [ψ]; rw [dif_neg fun h => by have := (h μ).1; omega]
          by_cases hStepIn : inInner (stepZ4 x μ)
          · rw [hPsiX, add_zero, hPsiRad _ hStepIn μ (Or.inl (by simp [stepZ4, hxμ]))]
            simp only [radVal, if_pos (by simp [stepZ4, hxμ] : stepZ4 x μ μ = lo μ + 1), unstepZ4_stepZ4, z2_add_self]
          · have hPsiS : ψ (stepZ4 x μ) = 0 := by dsimp only [ψ]; rw [dif_neg hStepIn]
            have hOut : ∃ σ, σ ≠ μ ∧ (x σ = lo σ ∨ x σ = lo σ + (L σ : ℤ)) := by
              by_contra hAll; push Not at hAll; apply hStepIn; intro σ
              by_cases hσ : σ = μ
              · subst σ; have := hL3 μ; simp [stepZ4, hxμ]; omega
              · have := (v σ).isLt; have hA := hAll σ hσ
                simp only [stepZ4, Function.update_of_ne hσ, x, shiftSiteZ4, embedSite4D] at hA ⊢; omega
            rcases hOut with ⟨σ, hσne, hσLo | hσHi⟩
            · rw [hU₁faceLo μ x σ hσne hσLo, hPsiS, hPsiX]; simp
            · rw [hU₁zeroOut (μ, x) ⟨σ, Or.inr (by dsimp only; omega)⟩, hPsiS, hPsiX]; simp
        · have hxρ : x ρ = lo ρ := by simp [x, shiftSiteZ4, embedSite4D, h0]
          rw [hU₁faceLo μ x ρ hρμ hxρ,
              show ψ (stepZ4 x μ) = 0 by dsimp only [ψ]; rw [dif_neg fun h => by
                have := (h ρ).1; simp [stepZ4, Function.update_of_ne hρμ, hxρ] at this],
              show ψ x = 0 by dsimp only [ψ]; rw [dif_neg fun h => by have := (h ρ).1; omega]]; simp
      · dsimp only at hL
        have hxρ : x ρ = lo ρ + (L ρ : ℤ) := by simp [x, shiftSiteZ4, embedSite4D, hL]; ring
        rw [hU₁zeroOut (μ, x) ⟨ρ, Or.inr (by dsimp only; omega)⟩,
            show ψ (stepZ4 x μ) = 0 by dsimp only [ψ]; rw [dif_neg fun h => by
              have := (h ρ).2; by_cases hρμ : ρ = μ
              · subst ρ; simp [stepZ4, hxρ] at this
              · simp [stepZ4, Function.update_of_ne hρμ, hxρ] at this],
            show ψ x = 0 by dsimp only [ψ]; rw [dif_neg fun h => by have := (h ρ).2; omega]]; simp
      · dsimp only at hEq hL1; subst ρ
        have hxμ : x μ = lo μ + (L μ : ℤ) - 1 := by simp [x, shiftSiteZ4, embedSite4D]; omega
        have hPsiS : ψ (stepZ4 x μ) = 0 := by
          dsimp only [ψ]; rw [dif_neg fun h => by have := (h μ).2; simp [stepZ4, hxμ] at this]
        by_cases hInX : inInner x
        · rw [hPsiS, add_zero, hPsiRad x hInX μ (Or.inr hxμ)]
          have hLμ := hL3 μ
          simp only [radVal, if_neg (by omega : x μ ≠ lo μ + 1), z2_add_self]
        · have hPsiX : ψ x = 0 := by dsimp only [ψ]; rw [dif_neg hInX]
          have hOut : ∃ σ, σ ≠ μ ∧ (x σ = lo σ ∨ x σ = lo σ + (L σ : ℤ)) := by
            by_contra hAll; push Not at hAll; apply hInX; intro σ
            by_cases hσ : σ = μ
            · subst σ; have := hL3 μ; omega
            · have := (v σ).isLt; have hA := hAll σ hσ
              simp only [x, shiftSiteZ4, embedSite4D] at hA ⊢; omega
          rcases hOut with ⟨σ, hσne, hσLo | hσHi⟩
          · rw [hU₁faceLo μ x σ hσne hσLo, hPsiS, hPsiX]; simp
          · rw [hU₁zeroOut (μ, x) ⟨σ, Or.inr (by dsimp only; omega)⟩, hPsiS, hPsiX]; simp
    have hCurlEq : ∀ p : Z2D4.Plaq4D L, plaqZ2_4D Ubox p = plaqZ2Z4 U₂ (shiftedEmbedPlaq4D lo p) := fun p => by
      unfold plaqZ2_4D plaqZ2Z4; rw [plaqEdgesZ4_shiftedEmbedPlaq4D, Finset.sum_map]
    refine ⟨Ubox, hUboxCold, ?_⟩
    ext q; simp only [Finset.mem_map, excitedPlaqs4D, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, hp1, rfl⟩
      rw [hCurlEq, hCurl₂] at hp1
      by_contra hN; rw [if_neg hN] at hp1; exact zero_ne_one hp1
    · intro hq
      rcases Finset.mem_map.mp (hSub hq) with ⟨p, _, rfl⟩
      exact ⟨p, by rw [hCurlEq, hCurl₂, if_pos hq], rfl⟩

/-! ### 3. Cold-`+1` Cocycle Membership & Connected-Component Decomposition -/

lemma mem_coldClosedCocycles_iff {lo : SiteZ4} {L : Fin 4 → ℕ} {ω : Finset PlaqZ4} :
    ω ∈ coldClosedCocycles lo L ↔ ω ⊆ coldAllowedPlaqs lo L ∧ ∀ c : Cube3Z4, coboundaryZ4 ω c = 0 := by
  unfold coldClosedCocycles; rw [@Finset.mem_filter _ _ (Classical.decPred _), Finset.mem_powerset]

lemma mem_coldCocyclePolymers_iff {lo : SiteZ4} {L : Fin 4 → ℕ} {γ : CubeClusterZ4} :
    γ ∈ coldCocyclePolymers lo L ↔ γ ∈ cocyclePolymers lo L ∧ γ.plaqs ⊆ coldAllowedPlaqs lo L ∧
      ∀ c : Cube3Z4, coboundaryZ4 γ.plaqs c = 0 := by
  unfold coldCocyclePolymers; rw [@Finset.mem_filter _ _ (Classical.decPred _)]

lemma biUnion_plaqs_inj_of_compatible {Γ₁ Γ₂ : Finset CubeClusterZ4}
    (h₁ : IsCompatible incompatCube Γ₁) (h₂ : IsCompatible incompatCube Γ₂)
    (hEq : Γ₁.biUnion CubeClusterZ4.plaqs = Γ₂.biUnion CubeClusterZ4.plaqs) : Γ₁ = Γ₂ := by
  have hSub : ∀ {A B : Finset CubeClusterZ4}, IsCompatible incompatCube A → IsCompatible incompatCube B →
      A.biUnion CubeClusterZ4.plaqs = B.biUnion CubeClusterZ4.plaqs → A ⊆ B := fun {A B} hA hB hAB γ₁ hγ₁ => by
    rcases γ₁.nonempty with ⟨p₀, hp₀⟩
    rcases Finset.mem_biUnion.mp (hAB ▸ Finset.mem_biUnion.mpr ⟨γ₁, hγ₁, hp₀⟩) with ⟨γ₂, hγ₂, hp₀γ₂⟩
    have hWalk : ∀ {C D : Finset CubeClusterZ4} {a b : CubeClusterZ4}, IsCompatible incompatCube D →
        C.biUnion CubeClusterZ4.plaqs = D.biUnion CubeClusterZ4.plaqs → a ∈ C → b ∈ D → p₀ ∈ b.plaqs →
        ∀ {q}, Relation.ReflTransGen (cubeAdjInZ4 a.plaqs) p₀ q → q ∈ b.plaqs := by
      intro C D a b hD hCD ha hb hp0b q hP; induction hP with
      | refl => exact hp0b
      | @tail x y _ hxy ih =>
        rcases Finset.mem_biUnion.mp (hCD ▸ Finset.mem_biUnion.mpr ⟨a, ha, hxy.2.1⟩) with ⟨b', hb', hyb'⟩
        exact (Classical.byContradiction fun hne => hD b hb b' hb' hne ⟨x, ih, y, hyb', hxy.2.2⟩ : b = b') ▸ hyb'
    exact CubeClusterZ4.ext (Finset.Subset.antisymm (fun q hq => hWalk hB hAB hγ₁ hγ₂ hp₀γ₂ (γ₁.connected p₀ hp₀ q hq))
      (fun q hq => hWalk hA hAB.symm hγ₂ hγ₁ hp₀ (γ₂.connected p₀ hp₀γ₂ q hq))) ▸ hγ₂
  exact Finset.Subset.antisymm (hSub h₁ h₂ hEq) (hSub h₂ h₁ hEq.symm)

lemma exists_cold_compatible_decomp {lo : SiteZ4} {L : Fin 4 → ℕ}
    {ω : Finset PlaqZ4} (hω : ω ∈ coldClosedCocycles lo L) :
    ∃ Γ ∈ (coldCocyclePolymers lo L).powerset.filter (IsCompatible incompatCube),
      Γ.biUnion CubeClusterZ4.plaqs = ω := by
  rcases mem_coldClosedCocycles_iff.mp hω with ⟨hSub, hCl⟩
  let comp (p : PlaqZ4) : Finset PlaqZ4 :=
    @Finset.filter _ (fun q => Relation.ReflTransGen (cubeAdjInZ4 ω) p q) (Classical.decPred _) ω
  have hMemComp : ∀ {p q : PlaqZ4}, q ∈ comp p ↔ q ∈ ω ∧ Relation.ReflTransGen (cubeAdjInZ4 ω) p q :=
    fun {p q} => @Finset.mem_filter _ _ (Classical.decPred _) _ _
  have hCompMem : ∀ p ∈ ω, p ∈ comp p := fun p hp => hMemComp.mpr ⟨hp, .refl⟩
  have hCompConn : ∀ p ∈ ω, IsCubeConnectedZ4 (comp p) := fun p _ a ha b hb => by
    have hLift : ∀ {x y}, x ∈ comp p → Relation.ReflTransGen (cubeAdjInZ4 ω) x y →
        Relation.ReflTransGen (cubeAdjInZ4 (comp p)) x y := by
      intro x y hx hxy; induction hxy with
      | refl => exact .refl
      | @tail u v huv hstep ih =>
        exact ih.tail ⟨hMemComp.mpr ⟨hstep.1, (hMemComp.mp hx).2.trans huv⟩,
          hMemComp.mpr ⟨hstep.2.1, (hMemComp.mp hx).2.trans (huv.tail hstep)⟩, hstep.2.2⟩
    exact hLift ha ((cubeReach_symm (hMemComp.mp ha).2).trans (hMemComp.mp hb).2)
  have hCompClosed : ∀ p ∈ ω, ∀ c : Cube3Z4, coboundaryZ4 (comp p) c = 0 := fun p _ c => by
    by_cases hHit : ∃ a ∈ comp p, a ∈ cube3FacesZ4 c
    · rcases hHit with ⟨a, ha, hac⟩
      have hRest : coboundaryZ4 (ω \ comp p) c = 0 := Finset.sum_eq_zero fun b hb => by
        simp [show b ∉ ω \ comp p from fun hb' => (Finset.mem_sdiff.mp hb').2
          (hMemComp.mpr ⟨(Finset.mem_sdiff.mp hb').1,
            (hMemComp.mp ha).2.tail ⟨(hMemComp.mp ha).1, (Finset.mem_sdiff.mp hb').1,
              sharesCubeZ4_iff.mpr ⟨c, hac, hb⟩⟩⟩)]
      have hC0 := hCl c
      have hCompSub : comp p ⊆ ω := fun q hq => (hMemComp.mp hq).1
      rw [← Finset.union_sdiff_of_subset hCompSub,
        coboundaryZ4_disjoint_union disjoint_sdiff_self_right, hRest, add_zero] at hC0; exact hC0
    · exact Finset.sum_eq_zero fun a ha => by simp [show a ∉ comp p from fun hac => hHit ⟨a, hac, ha⟩]
  let mkPoly : {p : PlaqZ4 // p ∈ ω} → CubeClusterZ4 := fun x => ⟨comp x.1, ⟨x.1, hCompMem x.1 x.2⟩, hCompConn x.1 x.2⟩
  let Γ : Finset CubeClusterZ4 := ω.attach.image mkPoly
  have hAllowSub : coldAllowedPlaqs lo L ⊆ shiftedBoxPlaqs lo L := by
    rw [shiftedBoxPlaqs_eq_map]; exact Finset.map_subset_map.mpr fun _ _ => Finset.mem_univ _
  have hΓSub : Γ ⊆ coldCocyclePolymers lo L := fun γ hγ => by
    rcases Finset.mem_image.mp hγ with ⟨⟨p, hp⟩, _, rfl⟩
    have hCompSub : comp p ⊆ ω := fun q hq => (hMemComp.mp hq).1
    exact mem_coldCocyclePolymers_iff.mpr ⟨mem_cocyclePolymers_iff.mpr
      ⟨(hCompSub.trans hSub).trans hAllowSub, fun c _ => hCompClosed p hp c⟩,
      hCompSub.trans hSub, hCompClosed p hp⟩
  have hΓComp : IsCompatible incompatCube Γ := fun γ₁ h₁ γ₂ h₂ hne hInc => by
    rcases Finset.mem_image.mp h₁ with ⟨⟨p₁, _⟩, _, rfl⟩; rcases Finset.mem_image.mp h₂ with ⟨⟨p₂, _⟩, _, rfl⟩
    rcases hInc with ⟨a, ha, b, hb, hs⟩
    have hp12 : Relation.ReflTransGen (cubeAdjInZ4 ω) p₁ p₂ :=
      ((hMemComp.mp ha).2.tail ⟨(hMemComp.mp ha).1, (hMemComp.mp hb).1, hs⟩).trans
        (cubeReach_symm (hMemComp.mp hb).2)
    exact hne (CubeClusterZ4.ext (by
      ext q; dsimp only [mkPoly]; rw [hMemComp, hMemComp]
      exact ⟨fun ⟨hq, h1q⟩ => ⟨hq, (cubeReach_symm hp12).trans h1q⟩, fun ⟨hq, h2q⟩ => ⟨hq, hp12.trans h2q⟩⟩))
  refine ⟨Γ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hΓSub, hΓComp⟩, ?_⟩
  ext q; simp only [Γ, Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  exact ⟨fun ⟨_, ⟨p, _, rfl⟩, hq⟩ => (hMemComp.mp hq).1, fun hq => ⟨mkPoly ⟨q, hq⟩, ⟨q, hq, rfl⟩, hCompMem q hq⟩⟩

end
end SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC
