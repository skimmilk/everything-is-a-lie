/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1NoMassGap.BoxWardIdentity

/-!
# 4D Compact `U(1)` Villain 't Hooft Magnetic Loop & Exact All-`β` Poisson Duality

Defines the fractional-flux 't Hooft magnetic loop observable `u1ThooftExpect L β α f` on the
contractible **free-boundary** 4D cubical box `Λ_L` (`H²(Λ_L; ℤ) = H³(Λ_L; ℤ) = 0`) by shifting
plaquette holonomies by the Dirac-string 2-cochain `2π α f` (`boxVillainSourceZ L β f (2π α)`):

1. **Exact Gauge Invariance, Homology-Class Surface Independence & Flux Symmetries:**
   - `u1ThooftWeight_gaugeAct`: local `U(1)` gauge invariance under `A ↦ A + d₀ χ`.
   - `u1ThooftExpect_add_bd1`: exact invariance under surface deformations `f ↦ f + d₁ λ` within
     the same relative homology class (`H²(Λ_L; ℤ) = 0`).
   - `u1ThooftExpect_eq_of_bd2_eq`: on the contractible box `Λ_L`, `u1ThooftExpect L β α f`
     depends ONLY on the dual closed loop `Γ* = d₂ f` (zero spanning-surface dependence).
   - `u1ThooftExpect_add_one`, `u1ThooftExpect_add_int_flux`, `u1ThooftExpect_one_sub_alpha`,
     `u1ThooftExpect_neg_alpha`, and `u1ThooftExpect_distToInt`: exact `α ↦ α + 1`, `α ↦ 1 - α`,
     and `α ↦ -α` symmetries for integer surfaces `S : BCochain ℤ L 2`, reducing every `α : ℝ`
     to its distance to the nearest integer `distToInt α := |α - round α| ∈ [0, 1/2]`.
2. **Exact All-`β` Electric–Magnetic Poisson Duality (Free Primal BC ↔ Cold Dual BC):**
   With dual coupling `dualBeta β := 1 / (4 * Real.pi ^ 2 * β)` (`dualBeta (dualBeta β) = β`),
   `u1ThooftZ_eq_dual_m`, `u1ThooftExpect_eq_dual_m`, and `u1ThooftExpect_eq_dual_m_dualBeta`
   identify the **free-boundary** primal Villain 't Hooft expectation on `Λ_L` with the
   **cold-boundary** (zero-exterior) dual closed integer 2-form (`m ∈ ker(d₁*)` on `Λ_L`,
   vanishing outside `Λ_L`) ensemble at Boltzmann weight
   `exp(-‖m‖₂² / (2β)) = exp(-2π² dualBeta(β) ‖m‖₂²)`, giving universal bounds
   `0 < u1ThooftExpect L β α f ≤ 1` for every `β > 0`, `α : ℝ`, and `f : BCochain ℝ L 2`.
-/

open scoped Real ENNReal BigOperators Topology
open MeasureTheory

namespace SymmetryPhysics.LatticeGauge.U1ThooftDuality

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.U1NoMassGap

noncomputable section

/-! ### 1. 't Hooft Magnetic Loop Observable, Distance to Nearest Integer & Exact Symmetries -/

section Observable

/-- Cast an integer 2-cochain `S : BCochain ℤ L 2` to a real 2-cochain on `Λ_L`. -/
def intToReal2 {L : Fin 4 → ℕ} (S : BCochain ℤ L 2) : BCochain ℝ L 2 :=
  fun p => (S p : ℝ)

/-- Distance `‖α‖ := |α - round α| ∈ [0, 1/2]` from a real magnetic flux `α` to the nearest integer. -/
def distToInt (α : ℝ) : ℝ := |α - (round α : ℝ)|

lemma distToInt_nonneg (α : ℝ) : 0 ≤ distToInt α := abs_nonneg _

lemma distToInt_le_half (α : ℝ) : distToInt α ≤ 1 / 2 := abs_sub_round α

lemma distToInt_eq_abs_of_le_half {α : ℝ} (hα : |α| < 1 / 2) : distToInt α = |α| := by
  have hR : round α = 0 := by
    rw [round_eq_zero_iff]; exact ⟨(abs_lt.mp hα).1.le, (abs_lt.mp hα).2⟩
  unfold distToInt; rw [hR, Int.cast_zero, sub_zero]

lemma distToInt_eq_self_of_nonneg_of_le_half {α : ℝ} (h0 : 0 ≤ α) (hHalf : α ≤ 1 / 2) :
    distToInt α = α := by
  rcases hHalf.eq_or_lt with rfl | hLt
  · unfold distToInt
    refine le_antisymm (abs_sub_round (1 / 2 : ℝ)) ?_
    rcases le_or_gt (round (1 / 2 : ℝ)) 0 with hLe | hGt
    · have hR : ((round (1 / 2 : ℝ) : ℤ) : ℝ) ≤ 0 := Int.cast_nonpos.mpr hLe
      exact (by linarith : (1 / 2 : ℝ) ≤ 1 / 2 - (round (1 / 2 : ℝ) : ℝ)).trans (le_abs_self _)
    · have hR : (1 : ℝ) ≤ ((round (1 / 2 : ℝ) : ℤ) : ℝ) := by exact_mod_cast hGt
      exact (by linarith : (1 / 2 : ℝ) ≤ -(1 / 2 - (round (1 / 2 : ℝ) : ℝ))).trans (neg_le_abs _)
  · rw [distToInt_eq_abs_of_le_half (by rwa [abs_of_nonneg h0]), abs_of_nonneg h0]

/-- Dual electric–magnetic coupling `β* = 1 / (4π² β)` for 4D compact `U(1)` Villain theory. -/
def dualBeta (β : ℝ) : ℝ := 1 / (4 * Real.pi ^ 2 * β)

lemma dualBeta_pos {β : ℝ} (hβ : 0 < β) : 0 < dualBeta β := by
  unfold dualBeta; positivity

lemma dualBeta_involutive {β : ℝ} (hβ : β ≠ 0) : dualBeta (dualBeta β) = β := by
  unfold dualBeta; field_simp [Real.pi_ne_zero, hβ]

/-- 't Hooft magnetic-loop Boltzmann weight at fractional flux `α` along 2-cochain `f`
on the free-boundary box `Λ_L`. -/
def u1ThooftWeight (L : Fin 4 → ℕ) (β α : ℝ) (f : BCochain ℝ L 2) (A : BoxConfig4D L) : ℝ :=
  boxVillainSourceWeight L β f (2 * Real.pi * α) A

/-- Free-boundary 't Hooft magnetic-loop partition function `Z_Λ(β; α f)` on `Λ_L`. -/
def u1ThooftZ (L : Fin 4 → ℕ) (β α : ℝ) (f : BCochain ℝ L 2) : ℝ :=
  boxVillainSourceZ L β f (2 * Real.pi * α)

/-- Normalized free-boundary 't Hooft magnetic-loop expectation
`⟨V_{α, f}⟩_{Λ_L, β} = Z_Λ(β; α f) / Z_Λ(β)`. -/
def u1ThooftExpect (L : Fin 4 → ℕ) (β α : ℝ) (f : BCochain ℝ L 2) : ℝ :=
  u1ThooftZ L β α f / boxVillainZ L β

/-- Local `U(1)` gauge invariance of `u1ThooftWeight` under `A ↦ A + d₀ χ`. -/
theorem u1ThooftWeight_gaugeAct (L : Fin 4 → ℕ) (β α : ℝ) (f : BCochain ℝ L 2)
    (χ : BoxCell L 0 → U1) (A : BoxConfig4D L) :
    u1ThooftWeight L β α f (boxGaugeAct L χ A) = u1ThooftWeight L β α f A :=
  Finset.prod_congr rfl fun p _ => by rw [boxPlaqAngle_gaugeAct]

lemma u1ThooftWeight_pos (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) (α : ℝ) (f : BCochain ℝ L 2)
    (A : BoxConfig4D L) : 0 < u1ThooftWeight L β α f A :=
  Finset.prod_pos fun _ _ => villainWeightU1_pos hβ _

lemma u1ThooftZ_pos (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) (α : ℝ) (f : BCochain ℝ L 2) :
    0 < u1ThooftZ L β α f := by
  have hCont : Continuous (u1ThooftWeight L β α f) :=
    continuous_finsetProd _ fun p _ =>
      (continuous_villainWeightU1 hβ).comp ((continuous_boxPlaqAngle L p).add continuous_const)
  obtain ⟨A₀, _, hMin⟩ := isCompact_univ.exists_isMinOn Set.univ_nonempty hCont.continuousOn
  have hLo : 0 < u1ThooftWeight L β α f A₀ := u1ThooftWeight_pos L hβ α f A₀
  have hInt : Integrable (u1ThooftWeight L β α f) (μBox4D L) :=
    hCont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hGe : u1ThooftWeight L β α f A₀ ≤ u1ThooftZ L β α f := by
    have h1 := integral_mono (integrable_const (u1ThooftWeight L β α f A₀)) hInt
      (fun A => hMin (Set.mem_univ A))
    rw [integral_const, probReal_univ, one_smul] at h1
    exact h1
  exact lt_of_lt_of_le hLo hGe

theorem u1ThooftExpect_pos (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) (α : ℝ) (f : BCochain ℝ L 2) :
    0 < u1ThooftExpect L β α f :=
  div_pos (u1ThooftZ_pos L hβ α f) (boxVillainZ_pos L hβ)

lemma u1ThooftZ_zero_alpha (L : Fin 4 → ℕ) (β : ℝ) (f : BCochain ℝ L 2) :
    u1ThooftZ L β 0 f = boxVillainZ L β := by
  unfold u1ThooftZ; rw [mul_zero, boxVillainSourceZ_zero]

theorem u1ThooftExpect_zero_alpha (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) (f : BCochain ℝ L 2) :
    u1ThooftExpect L β 0 f = 1 := by
  unfold u1ThooftExpect; rw [u1ThooftZ_zero_alpha, div_self (boxVillainZ_pos L hβ).ne']

/-- **Exact Surface Deformation Invariance Within One Homology Class (`f ↦ f + d₁ λ`):**
Shifting the spanning 2-cochain by any exact 2-cochain `d₁ λ` leaves `u1ThooftZ` invariant by
Haar translation `A ↦ A + (2π α λ : U1)` on `BoxConfig4D L`. -/
theorem u1ThooftZ_add_bd1 (L : Fin 4 → ℕ) (β α : ℝ) (f : BCochain ℝ L 2) (a : BCochain ℝ L 1) :
    u1ThooftZ L β α (f + bd ℝ L 1 a) = u1ThooftZ L β α f := by
  let ε : ℝ := 2 * Real.pi * α
  let shift : BoxConfig4D L := fun e => ((ε * a e : ℝ) : U1)
  let eqv : BoxConfig4D L ≃ᵐ BoxConfig4D L :=
    { toFun := fun A e => shift e + A e
      invFun := fun A e => -shift e + A e
      left_inv := fun A => funext fun e => by simp
      right_inv := fun A => funext fun e => by simp
      measurable_toFun := measurable_pi_lambda _ fun e =>
        (continuous_const.add continuous_id).measurable.comp (measurable_pi_apply e)
      measurable_invFun := measurable_pi_lambda _ fun e =>
        (continuous_const.add continuous_id).measurable.comp (measurable_pi_apply e) }
  have hMP : MeasurePreserving eqv (μBox4D L) (μBox4D L) :=
    measurePreserving_pi _ _ (f := fun e x => shift e + x) fun e => measurePreserving_add_left_u1 (shift e)
  have hPlaq : ∀ (A : BoxConfig4D L) (p : BoxCell L 2),
      boxPlaqAngle L (eqv A) p = boxPlaqAngle L A p + ((ε * bd ℝ L 1 a p : ℝ) : U1) := fun A p => by
    unfold boxPlaqAngle bd
    simp only [LinearMap.coe_mk, AddHom.coe_mk, eqv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk,
      shift, Finset.mul_sum, QuotientAddGroup.mk_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun μ _ => ?_
    split_ifs with h
    · have hSub : ((((ε * a (boxFacePlus p μ h) : ℝ) : U1) + A (boxFacePlus p μ h)) -
          (((ε * a (boxFaceMinus p μ h) : ℝ) : U1) + A (boxFaceMinus p μ h))) =
          (A (boxFacePlus p μ h) - A (boxFaceMinus p μ h)) +
            (((ε * (a (boxFacePlus p μ h) - a (boxFaceMinus p μ h)) : ℝ) : U1)) := by
        have h1 : (((ε * a (boxFacePlus p μ h) : ℝ) : U1) - ((ε * a (boxFaceMinus p μ h) : ℝ) : U1)) =
            ((ε * (a (boxFacePlus p μ h) - a (boxFaceMinus p μ h)) : ℝ) : U1) := by
          rw [← QuotientAddGroup.mk_sub]; congr 1; ring
        rw [← h1]; abel
      rw [hSub, smul_add, ← QuotientAddGroup.mk_zsmul, zsmul_eq_mul]; congr 2; ring
    · simp
  unfold u1ThooftZ boxVillainSourceZ
  rw [← hMP.integral_comp' (f := eqv) (g := boxVillainSourceWeight L β f ε)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
  unfold boxVillainSourceWeight
  refine Finset.prod_congr rfl fun p _ => ?_
  rw [hPlaq A p, Pi.add_apply, mul_add, QuotientAddGroup.mk_add]
  congr 1; abel

theorem u1ThooftExpect_add_bd1 (L : Fin 4 → ℕ) (β α : ℝ) (f : BCochain ℝ L 2) (a : BCochain ℝ L 1) :
    u1ThooftExpect L β α (f + bd ℝ L 1 a) = u1ThooftExpect L β α f := by
  unfold u1ThooftExpect; rw [u1ThooftZ_add_bd1]

/-- **Exact Surface Independence on the Contractible Box `Λ_L` (`H²(Λ_L; ℤ) = 0`):**
If two real 2-cochains `f₁, f₂` have the same coboundary `d₂ f₁ = d₂ f₂` (same dual closed loop
`Γ*`), then `f₁ - f₂` is exact on `Λ_L` and `u1ThooftExpect L β α f₁ = u1ThooftExpect L β α f₂`. -/
theorem u1ThooftExpect_eq_of_bd2_eq (L : Fin 4 → ℕ) [∀ ν, NeZero (L ν)] (β α : ℝ)
    {f₁ f₂ : BCochain ℝ L 2} (hEq : bd ℝ L 2 f₁ = bd ℝ L 2 f₂) :
    u1ThooftExpect L β α f₁ = u1ThooftExpect L β α f₂ := by
  have hClosed : bd ℝ L 2 (f₁ - f₂) = 0 := by rw [map_sub, hEq, sub_self]
  have hExact : bd ℝ L 1 (poincareH ℝ L 1 (f₁ - f₂)) = f₁ - f₂ :=
    bd_poincareH_of_closed ℝ L hClosed
  have hDecomp : f₁ = f₂ + bd ℝ L 1 (poincareH ℝ L 1 (f₁ - f₂)) := by
    rw [hExact]; abel
  conv_lhs => rw [hDecomp]
  exact u1ThooftExpect_add_bd1 L β α f₂ _

/-- Shifting the plaquette Dirac-string flux by any integer multiple `2π k_p` (`k : BCochain ℤ L 2`)
leaves `boxVillainSourceZ` identically unchanged. -/
theorem u1ThooftZ_add_int_shift (L : Fin 4 → ℕ) (β : ℝ) (f : BCochain ℝ L 2) (k : BCochain ℤ L 2) :
    boxVillainSourceZ L β (fun p => f p + 2 * Real.pi * (k p : ℝ)) 1 = boxVillainSourceZ L β f 1 := by
  unfold boxVillainSourceZ boxVillainSourceWeight
  refine integral_congr_ae (Filter.Eventually.of_forall fun A => Finset.prod_congr rfl fun p _ => ?_)
  have hZero : ((2 * Real.pi * (k p : ℝ) : ℝ) : U1) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨k p, by dsimp only; rw [zsmul_eq_mul, mul_comm]⟩
  simp only [one_mul, QuotientAddGroup.mk_add, hZero, add_zero]

/-- **Exact `α ↦ α + n` Periodicity for Integer Spanning Surfaces `S : BCochain ℤ L 2`:**
Integer magnetic flux shifts `2π n S_p` vanish in `U1 = ℝ / 2π ℤ`. -/
theorem u1ThooftZ_add_int_flux (L : Fin 4 → ℕ) (β α : ℝ) (n : ℤ) (S : BCochain ℤ L 2) :
    u1ThooftZ L β (α + (n : ℝ)) (intToReal2 S) = u1ThooftZ L β α (intToReal2 S) := by
  unfold u1ThooftZ boxVillainSourceZ boxVillainSourceWeight
  refine integral_congr_ae (Filter.Eventually.of_forall fun A => Finset.prod_congr rfl fun p _ => ?_)
  have hZero : ((2 * Real.pi * ((n * S p : ℤ) : ℝ) : ℝ) : U1) = 0 :=
    (QuotientAddGroup.eq_zero_iff _).mpr ⟨n * S p, by dsimp only; rw [zsmul_eq_mul, mul_comm]⟩
  have hArg : 2 * Real.pi * (α + (n : ℝ)) * intToReal2 S p =
      2 * Real.pi * α * intToReal2 S p + 2 * Real.pi * ((n * S p : ℤ) : ℝ) := by
    unfold intToReal2; push_cast; ring
  rw [hArg, QuotientAddGroup.mk_add, hZero, add_zero]

theorem u1ThooftExpect_add_int_flux (L : Fin 4 → ℕ) (β α : ℝ) (n : ℤ) (S : BCochain ℤ L 2) :
    u1ThooftExpect L β (α + (n : ℝ)) (intToReal2 S) = u1ThooftExpect L β α (intToReal2 S) := by
  unfold u1ThooftExpect; rw [u1ThooftZ_add_int_flux]

/-- Exact unit-periodicity `⟨V_{α + 1, S}⟩ = ⟨V_{α, S}⟩` for every `β`, `α`, and integer `S`. -/
theorem u1ThooftExpect_add_one (L : Fin 4 → ℕ) (β α : ℝ) (S : BCochain ℤ L 2) :
    u1ThooftExpect L β (α + 1) (intToReal2 S) = u1ThooftExpect L β α (intToReal2 S) := by
  simpa using u1ThooftExpect_add_int_flux L β α 1 S

theorem u1ThooftExpect_int_eq_one (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) (n : ℤ)
    (S : BCochain ℤ L 2) : u1ThooftExpect L β (n : ℝ) (intToReal2 S) = 1 := by
  have h := u1ThooftExpect_add_int_flux L β 0 n S
  rw [zero_add] at h
  exact h.trans (u1ThooftExpect_zero_alpha L hβ _)

/-- Exact scaling identity `u1ThooftExpect L β (c * α) f = u1ThooftExpect L β α (c • f)`. -/
theorem u1ThooftExpect_smul_surface (L : Fin 4 → ℕ) (β α c : ℝ) (f : BCochain ℝ L 2) :
    u1ThooftExpect L β (c * α) f = u1ThooftExpect L β α (c • f) := by
  unfold u1ThooftExpect u1ThooftZ boxVillainSourceZ boxVillainSourceWeight
  congr 1
  refine integral_congr_ae (Filter.Eventually.of_forall fun A => Finset.prod_congr rfl fun p _ => ?_)
  congr 3; simp only [Pi.smul_apply, smul_eq_mul]; ring

end Observable

/-! ### 2. Exact All-`β` Electric–Magnetic Poisson Duality (Free Primal BC ↔ Cold Dual BC) -/

section PoissonDuality

/-- Cold-boundary (zero-exterior) dual closed integer 2-form partition function
`∑'_{m ∈ ker d₁*} exp(-‖m‖₂² / (2β))` on `Λ_L`. -/
def dualClosed2Z (L : Fin 4 → ℕ) (β : ℝ) : ℝ :=
  ∑' m : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 },
    Real.exp (-((bDot ℤ m.1 m.1 : ℝ) / (2 * β)))

lemma dualClosed2Z_pos (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) : 0 < dualClosed2Z L β := by
  have hSum : Summable (fun m : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 } =>
      Real.exp (-((bDot ℤ m.1 m.1 : ℝ) / (2 * β)))) :=
    (summable_dual_m_weight L hβ).comp_injective Subtype.val_injective
  exact lt_of_lt_of_le (Real.exp_pos _) (hSum.le_tsum ⟨0, map_zero _⟩ fun _ _ => (Real.exp_pos _).le)

lemma summable_dual_m_cos (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) (α : ℝ) (f : BCochain ℝ L 2) :
    Summable (fun m : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 } =>
      Real.exp (-((bDot ℤ m.1 m.1 : ℝ) / (2 * β))) *
        Real.cos (2 * Real.pi * α * bDot ℝ (fun p => (m.1 p : ℝ)) f)) := by
  have hSum : Summable (fun m : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 } =>
      Real.exp (-((bDot ℤ m.1 m.1 : ℝ) / (2 * β)))) :=
    (summable_dual_m_weight L hβ).comp_injective Subtype.val_injective
  refine hSum.of_norm_bounded fun m => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)

/-- **Exact All-`β` Poisson Duality (Free-BC Primal Box ↔ Cold-BC Dual Closed 2-Form Model):**
`Z_Λ^{free}(β; α f) = (2π β)^{-|P|/2} ∑'_{m ∈ ker d₁* (cold BC)} exp(-‖m‖₂² / (2β)) cos(2π α ⟨m, f⟩)`. -/
theorem u1ThooftZ_eq_dual_m (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) (α : ℝ) (f : BCochain ℝ L 2) :
    u1ThooftZ L β α f =
      (Real.sqrt (1 / (2 * Real.pi * β))) ^ Fintype.card (BoxCell L 2) *
        ∑' m : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 },
          Real.exp (-((bDot ℤ m.1 m.1 : ℝ) / (2 * β))) *
            Real.cos (2 * Real.pi * α * bDot ℝ (fun p => (m.1 p : ℝ)) f) := by
  have hSum1 := summable_exp_neg_sq_div hβ
  have hSumW := summable_dual_m_weight L hβ
  let w : BCochain ℤ L 2 → ℝ := fun m => Real.exp (-((bDot ℤ m m : ℝ) / (2 * β)))
  have hwProd : ∀ m : BCochain ℤ L 2, ∏ p : BoxCell L 2, Real.exp (-((m p : ℝ) ^ 2 / (2 * β))) = w m := fun m => by
    dsimp only [w]; rw [← Real.exp_sum]; congr 1; unfold bDot
    rw [Int.cast_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun p _ => by push_cast; ring
  let phase (m : BCochain ℤ L 2) : ℂ :=
    Complex.exp (Complex.I * ((2 * Real.pi * α * bDot ℝ (fun p => (m p : ℝ)) f : ℝ) : ℂ))
  have hPhaseProd : ∀ (m : BCochain ℤ L 2) (A : BoxConfig4D L),
      (∏ p : BoxCell L 2, u1Char (m p) (boxPlaqAngle L A p + ((2 * Real.pi * α * f p : ℝ) : U1))) =
      phase m * ∏ p : BoxCell L 2, u1Char (m p) (boxPlaqAngle L A p) := fun m A => by
    have hEach : ∀ p : BoxCell L 2,
        u1Char (m p) (boxPlaqAngle L A p + ((2 * Real.pi * α * f p : ℝ) : U1)) =
        u1Char (m p) ((2 * Real.pi * α * f p : ℝ) : U1) * u1Char (m p) (boxPlaqAngle L A p) := fun p => by
      rw [u1Char_add, mul_comm]
    simp_rw [hEach, Finset.prod_mul_distrib]
    congr 1
    simp_rw [u1Char_coe, ← Complex.exp_sum]
    dsimp only [phase]; congr 1
    unfold bDot
    rw [Complex.ofReal_mul, Complex.ofReal_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => by push_cast; ring
  let g : BCochain ℤ L 2 → BoxConfig4D L → ℂ := fun m A =>
    (w m : ℂ) * (phase m * ∏ p : BoxCell L 2, u1Char (m p) (boxPlaqAngle L A p))
  have hPointwise : ∀ A : BoxConfig4D L,
      (u1ThooftWeight L β α f A : ℂ) =
        ((Real.sqrt (1 / (2 * Real.pi * β)) : ℝ) : ℂ) ^ Fintype.card (BoxCell L 2) *
          ∑' m : BCochain ℤ L 2, g m A := fun A => by
    unfold u1ThooftWeight boxVillainSourceWeight; rw [Complex.ofReal_prod]
    simp_rw [villainWeightU1_poisson_expansion hβ, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
    congr 1
    have hSumN : ∀ p : BoxCell L 2,
        Summable (fun n : ℤ => ‖(Real.exp (-((n : ℝ) ^ 2 / (2 * β))) : ℂ) *
          u1Char n (boxPlaqAngle L A p + ((2 * Real.pi * α * f p : ℝ) : U1))‖) := fun p =>
      hSum1.congr fun n => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_u1Char, mul_one]
    rw [(prod_tsum_eq_tsum_pi_int (fun p n => (Real.exp (-((n : ℝ) ^ 2 / (2 * β))) : ℂ) *
      u1Char n (boxPlaqAngle L A p + ((2 * Real.pi * α * f p : ℝ) : U1))) hSumN).2]
    refine tsum_congr fun m => ?_
    simp only [g, Finset.prod_mul_distrib, ← Complex.ofReal_prod, hwProd m, hPhaseProd m A]
  have hMeas : ∀ m : BCochain ℤ L 2, AEStronglyMeasurable (g m) (μBox4D L) := fun m =>
    (continuous_const.mul (continuous_const.mul
      (continuous_finsetProd _ fun p _ => (continuous_u1Char (m p)).comp (continuous_boxPlaqAngle L p)))).aestronglyMeasurable
  have hNormPhase : ∀ m : BCochain ℤ L 2, ‖phase m‖ = 1 := fun m => by
    dsimp only [phase]
    rw [mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I]
  have hNormG : ∀ m : BCochain ℤ L 2, ∀ A : BoxConfig4D L, ‖g m A‖ₑ = ENNReal.ofReal (w m) := fun m A => by
    have hR : ‖g m A‖ = w m := by
      simp only [g, norm_mul, Complex.norm_real, hNormPhase m, norm_prod, norm_u1Char,
        Finset.prod_const_one, mul_one]
      exact Real.norm_of_nonneg (Real.exp_pos _).le
    rw [← ofReal_norm, hR]
  have hSumTop : (∑' m : BCochain ℤ L 2, ∫⁻ A : BoxConfig4D L, ‖g m A‖ₑ ∂(μBox4D L)) ≠ ⊤ := by
    simp_rw [hNormG, lintegral_const, measure_univ, mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => (Real.exp_pos _).le) hSumW]
    exact ENNReal.ofReal_ne_top
  have hC : ((u1ThooftZ L β α f : ℝ) : ℂ) =
      ((Real.sqrt (1 / (2 * Real.pi * β)) : ℝ) : ℂ) ^ Fintype.card (BoxCell L 2) *
        ∑' m : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 }, (w m.1 : ℂ) * phase m.1 := by
    have hLift : ((u1ThooftZ L β α f : ℝ) : ℂ) = ∫ A : BoxConfig4D L, (u1ThooftWeight L β α f A : ℂ) ∂(μBox4D L) :=
      integral_ofReal.symm
    rw [hLift]
    simp_rw [hPointwise]
    rw [integral_const_mul, integral_tsum hMeas hSumTop]
    congr 1
    have hIntG : ∀ m : BCochain ℤ L 2, ∫ A : BoxConfig4D L, g m A ∂(μBox4D L) =
        if bdAdj ℤ L 1 m = 0 then (w m : ℂ) * phase m else 0 := fun m => by
      have h0 := integral_boxWilson_mul_plaqChar L 0 0 m
      have hW0 : ∀ A : BoxConfig4D L, boxWilsonLoop L 0 0 A = 1 := fun A => by
        unfold boxWilsonLoop; exact Finset.prod_eq_one fun e _ => by rw [zero_mul, u1Char_zero_charge]
      simp only [hW0, one_mul, zero_smul, neg_zero] at h0
      simp only [g, integral_const_mul, h0]; split_ifs <;> simp
    simp_rw [hIntG]
    rw [show (∑' i : BCochain ℤ L 2, if bdAdj ℤ L 1 i = 0 then (w i : ℂ) * phase i else 0) =
        ∑' i : BCochain ℤ L 2, Set.indicator { m : BCochain ℤ L 2 | bdAdj ℤ L 1 m = 0 }
          (fun m => (w m : ℂ) * phase m) i from tsum_congr fun i => by simp [Set.indicator],
      ← tsum_subtype { m : BCochain ℤ L 2 | bdAdj ℤ L 1 m = 0 } (fun m => (w m : ℂ) * phase m)]
    rfl
  have hRe := congrArg Complex.re hC
  have hSumC : Summable (fun m : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 } => (w m.1 : ℂ) * phase m.1) := by
    refine Summable.of_norm ((hSumW.comp_injective Subtype.val_injective).congr fun m => ?_)
    dsimp only [Function.comp_apply, w]
    rw [norm_mul, Complex.norm_real, hNormPhase m.1, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
  rw [Complex.ofReal_re, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.re_tsum hSumC] at hRe
  rw [hRe]
  congr 1
  refine tsum_congr fun m => ?_
  dsimp only [w, phase]
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]

/-- **Exact All-`β` Dual Cold-BC Closed 2-Form Expectation Formula for Free-BC `⟨V_{α, f}⟩_{Λ_L, β}`:**
`u1ThooftExpect L β α f = (∑'_{m ∈ ker d₁*} e^{-‖m‖₂² / (2β)} cos(2π α ⟨m, f⟩)) / Z_dual(β)`. -/
theorem u1ThooftExpect_eq_dual_m (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) (α : ℝ)
    (f : BCochain ℝ L 2) :
    u1ThooftExpect L β α f =
      (∑' m : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 },
          Real.exp (-((bDot ℤ m.1 m.1 : ℝ) / (2 * β))) *
            Real.cos (2 * Real.pi * α * bDot ℝ (fun p => (m.1 p : ℝ)) f)) /
        dualClosed2Z L β := by
  unfold u1ThooftExpect dualClosed2Z
  rw [u1ThooftZ_eq_dual_m L hβ α f, boxVillainZ_eq_dual_m L hβ]
  have hPre : (Real.sqrt (1 / (2 * Real.pi * β))) ^ Fintype.card (BoxCell L 2) ≠ 0 :=
    pow_ne_zero _ (Real.sqrt_pos.mpr (by positivity)).ne'
  exact mul_div_mul_left _ _ hPre

/-- Exact electric–magnetic duality written in terms of the dual coupling `β* = 1 / (4π² β)`
between the free-BC primal box `Λ_L` and the cold-BC dual closed integer 2-form model at weight
`exp(-2π² β* ‖m‖₂²)`. -/
theorem u1ThooftExpect_eq_dual_m_dualBeta (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) (α : ℝ)
    (f : BCochain ℝ L 2) :
    u1ThooftExpect L β α f =
      (∑' m : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 },
          Real.exp (-2 * Real.pi ^ 2 * dualBeta β * (bDot ℤ m.1 m.1 : ℝ)) *
            Real.cos (2 * Real.pi * α * bDot ℝ (fun p => (m.1 p : ℝ)) f)) /
        (∑' m : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 },
          Real.exp (-2 * Real.pi ^ 2 * dualBeta β * (bDot ℤ m.1 m.1 : ℝ))) := by
  rw [u1ThooftExpect_eq_dual_m L hβ α f]; unfold dualClosed2Z
  have hExp : ∀ m : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 },
      -((bDot ℤ m.1 m.1 : ℝ) / (2 * β)) = -2 * Real.pi ^ 2 * dualBeta β * (bDot ℤ m.1 m.1 : ℝ) := fun m => by
    unfold dualBeta; field_simp [Real.pi_ne_zero, hβ.ne']; ring
  congr 1
  · exact tsum_congr fun m => by rw [hExp m]
  · exact tsum_congr fun m => by rw [hExp m]

/-- Exact dual-potential pairing: whenever a closed dual 2-form `m = d₂* ω` is expressed in terms
of a cold-BC dual 1-form potential `ω : BCochain ℤ L 3`, `⟨m, f⟩ = ⟨ω, d₂ f⟩`. -/
theorem bDot_bdAdj2_eq_bd2 (L : Fin 4 → ℕ) (ω : BCochain ℤ L 3) (f : BCochain ℝ L 2) :
    bDot ℝ (fun p => (bdAdj ℤ L 2 ω p : ℝ)) f = bDot ℝ (fun c => (ω c : ℝ)) (bd ℝ L 2 f) := by
  have hCast : (fun p => (bdAdj ℤ L 2 ω p : ℝ)) = bdAdj ℝ L 2 (fun c => (ω c : ℝ)) := by
    ext p; simp only [bdAdj, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs <;> push_cast <;> ring
  rw [hCast, bDot_comm, ← bDot_bd_eq_bdAdj, bDot_comm]

/-- **Exact Charge-Conjugation Symmetry (`α ↔ -α`):** `⟨V_{-α, f}⟩ = ⟨V_{α, f}⟩`. -/
theorem u1ThooftExpect_neg_alpha (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) (α : ℝ)
    (f : BCochain ℝ L 2) : u1ThooftExpect L β (-α) f = u1ThooftExpect L β α f := by
  rw [u1ThooftExpect_eq_dual_m L hβ (-α) f, u1ThooftExpect_eq_dual_m L hβ α f]
  congr 1; refine tsum_congr fun m => ?_
  rw [show 2 * Real.pi * -α * bDot ℝ (fun p => (m.1 p : ℝ)) f =
      -(2 * Real.pi * α * bDot ℝ (fun p => (m.1 p : ℝ)) f) by ring, Real.cos_neg]

/-- **Universal All-`β` Upper Bound:** `⟨V_{α, f}⟩_{Λ_L, β} ≤ 1` for EVERY `β > 0`, `α`, `f`. -/
theorem u1ThooftExpect_le_one (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) (α : ℝ)
    (f : BCochain ℝ L 2) : u1ThooftExpect L β α f ≤ 1 := by
  rw [u1ThooftExpect_eq_dual_m L hβ α f, div_le_one (dualClosed2Z_pos L hβ)]
  have hSumW : Summable (fun m : { m : BCochain ℤ L 2 // bdAdj ℤ L 1 m = 0 } =>
      Real.exp (-((bDot ℤ m.1 m.1 : ℝ) / (2 * β)))) :=
    (summable_dual_m_weight L hβ).comp_injective Subtype.val_injective
  exact (summable_dual_m_cos L hβ α f).tsum_le_tsum
    (fun m => mul_le_of_le_one_right (Real.exp_pos _).le (Real.cos_le_one _)) hSumW

/-- Exact reflection symmetry `⟨V_{1 - α, S}⟩ = ⟨V_{α, S}⟩` for every `β > 0` and integer `S`. -/
theorem u1ThooftExpect_one_sub_alpha (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) (α : ℝ)
    (S : BCochain ℤ L 2) :
    u1ThooftExpect L β (1 - α) (intToReal2 S) = u1ThooftExpect L β α (intToReal2 S) := by
  have h1 : 1 - α = (-α) + ((1 : ℤ) : ℝ) := by push_cast; ring
  rw [h1, u1ThooftExpect_add_int_flux, u1ThooftExpect_neg_alpha L hβ]

/-- Exact reduction to distance to the nearest integer:
`⟨V_{‖α‖, S}⟩ = ⟨V_{α, S}⟩` for EVERY `β > 0`, `α : ℝ`, and integer surface `S`. -/
theorem u1ThooftExpect_distToInt (L : Fin 4 → ℕ) {β : ℝ} (hβ : 0 < β) (α : ℝ)
    (S : BCochain ℤ L 2) :
    u1ThooftExpect L β (distToInt α) (intToReal2 S) = u1ThooftExpect L β α (intToReal2 S) := by
  unfold distToInt
  rcases le_or_gt 0 (α - (round α : ℝ)) with hPos | hNeg
  · rw [abs_of_nonneg hPos, sub_eq_add_neg, ← Int.cast_neg, u1ThooftExpect_add_int_flux]
  · rw [abs_of_neg hNeg, u1ThooftExpect_neg_alpha L hβ, sub_eq_add_neg, ← Int.cast_neg,
      u1ThooftExpect_add_int_flux]

end PoissonDuality

/-! ### 3. Non-Vacuous Sanity Check -/

section Witness

/-- Non-vacuous witness on `Λ_2`: a single plaquette spanning surface `S = 1_{p₀}` obeys
`0 < ⟨V_{1/2, S}⟩ ≤ 1`, `⟨V_{1, S}⟩ = 1`, and `⟨V_{2/3, S}⟩ = ⟨V_{1/3, S}⟩` at every `β > 0`. -/
theorem u1ThooftExpect_single_plaq_witness {β : ℝ} (hβ : 0 < β) :
    let S : BCochain ℤ (isoL 2) 2 := boxRectSurface 2 1 1;
    0 < u1ThooftExpect (isoL 2) β (1 / 2) (intToReal2 S) ∧
    u1ThooftExpect (isoL 2) β (1 / 2) (intToReal2 S) ≤ 1 ∧
    u1ThooftExpect (isoL 2) β 1 (intToReal2 S) = 1 ∧
    u1ThooftExpect (isoL 2) β (2 / 3) (intToReal2 S) =
      u1ThooftExpect (isoL 2) β (1 / 3) (intToReal2 S) :=
  ⟨u1ThooftExpect_pos (isoL 2) hβ (1 / 2) _,
   u1ThooftExpect_le_one (isoL 2) hβ (1 / 2) _,
   by simpa using u1ThooftExpect_int_eq_one (isoL 2) hβ 1 (boxRectSurface 2 1 1),
   by
     have h := u1ThooftExpect_one_sub_alpha (isoL 2) hβ (1 / 3) (boxRectSurface 2 1 1)
     norm_num at h; exact h⟩

end Witness

end
end SymmetryPhysics.LatticeGauge.U1ThooftDuality
