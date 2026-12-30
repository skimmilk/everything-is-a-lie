/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Occam.Runs.Unified360OccamV2.JointObs9Base

/-!
# Physical `Obs 9` Coordinates `(α_s, sin²θ_W, α_em⁻¹, S, T, κ_g, κ_γ, κ_V, κ_F)` & `U(1)_X` Lift

Establishes the smooth coordinate diffeomorphism between inverse-GUT-coupling coordinates
`(α₁⁻¹, α₂⁻¹, α₃⁻¹, ΔS, ΔT, κ_V, κ_F, κ_g, κ_γ)` and the 9 physical observables
`Obs 9 = ![α_s, sin²θ_W, α_em⁻¹, ΔS, ΔT, κ_g, κ_γ, κ_V, κ_F]`:

1. **Partial-Domain Coordinate Invariance (`paramDim_image_le_on`,
   `paramDim_image_eq_of_inverseOn`, `paramsOn_physObs9_eq_of_inv36`):**
   proves that every single joint forward map `θ ↦ physObs9OfInv36 (fInv θ) (fEW θ)` on a domain
   with positive inverse couplings (`fInv θ ∈ posCube3`) has the exact same `paramsOn` as
   `θ ↦ joinObs36 (fInv θ) (fEW θ)`.
2. **Physical `Obs 9` `SM_3`, Extended SM (`42` Scored Models), and Broken `U(1)_X` (`8` Models):**
   - `smPhysObs9Map_paramsOn`: `paramsOn = 3`, `predictionsOn = 6`, `volume = 0`.
   - `oneLoopClassPhysObs9_paramsOn`: exact `paramsOn = 3 + cls.exactParamsOn` on the single
     joint physical `Obs 9` map for every `cls : OneLoopModelClass`.
   - `u1XBrokenPhysObs9Map_paramsOn`: exact `paramsOn = 6`, `predictionsOn = 3` on the single
     joint physical `Obs 9` map for every `q_H : ℝ` (including `q_H = 0`, induced by nonzero
     Peskin–Takeuchi `ΔU ≠ 0`).
-/

open MeasureTheory Set Filter Topology Matrix
open EverythingIsALie.Data EverythingIsALie.Likelihood EverythingIsALie.Parameters
open EverythingIsALie.Translators.OneLoopEW EverythingIsALie.Translators.U1X

namespace EverythingIsALie.Occam.Unified360V2

/-! ## 1. Partial-Domain Diffeomorphism Invariance & Physical `Obs 9` Map -/

/-- A map differentiable on a domain `U ⊇ S` cannot increase `paramDim S`. -/
theorem paramDim_image_le_on {n m : ℕ} {S U : Set (Obs n)} (hSU : S ⊆ U)
    {ψ : Obs n → Obs m} (hψ : DifferentiableOn ℝ ψ U) :
    paramDim (ψ '' S) ≤ paramDim S := by
  obtain ⟨ι, hι, s, g, hg, hcov⟩ := paramDim_spec S
  refine paramDim_le_of_sweptBy ⟨ι, hι, fun i => s i ∩ g i ⁻¹' U, fun i => ψ ∘ g i,
    fun i => hψ.comp ((hg i).mono inter_subset_left) (fun _ hx => hx.2), ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨i, x, hx, rfl⟩ := mem_iUnion.1 (hcov hy)
  exact mem_iUnion.2 ⟨i, x, ⟨hx, hSU hy⟩, rfl⟩

/-- Partial-domain coordinate invariance of `paramDim` under mutually inverse `DifferentiableOn`
maps (handles rational observable maps such as `α⁻¹ ↦ α` and `(α₁⁻¹, α₂⁻¹, α₃⁻¹) ↦ (α_s, sin²θ_W, α_em⁻¹)`). -/
theorem paramDim_image_eq_of_inverseOn {n m : ℕ} {S U : Set (Obs n)} {V : Set (Obs m)}
    {ψ : Obs n → Obs m} {χ : Obs m → Obs n}
    (hSU : S ⊆ U) (hSV : ∀ y ∈ S, ψ y ∈ V)
    (hψ : DifferentiableOn ℝ ψ U) (hχ : DifferentiableOn ℝ χ V)
    (hχψ : ∀ y ∈ S, χ (ψ y) = y) :
    paramDim (ψ '' S) = paramDim S := by
  refine le_antisymm (paramDim_image_le_on hSU hψ) ?_
  have himg : ψ '' S ⊆ V := by rintro _ ⟨y, hy, rfl⟩; exact hSV y hy
  have hcomp : χ '' (ψ '' S) = S := by
    ext y; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; rw [hχψ z hz]; exact hz
    · intro hy; exact ⟨ψ y, ⟨y, hy, rfl⟩, hχψ y hy⟩
  calc paramDim S = paramDim (χ '' (ψ '' S)) := by rw [hcomp]
    _ ≤ paramDim (ψ '' S) := paramDim_image_le_on himg hχ

/-- Physical 9-observable map `(α₁⁻¹, α₂⁻¹, α₃⁻¹) × (ΔS, ΔT, κ_V, κ_F, κ_g, κ_γ) ↦
![α_s, sin²θ_W, α_em⁻¹, ΔS, ΔT, κ_g, κ_γ, κ_V, κ_F]`. -/
noncomputable def physObs9OfInv36 (aInv : Obs 3) (ew : Obs 6) : Obs 9 :=
  let aEmInv := (5 / 3 : ℝ) * aInv 0 + aInv 1
  ![1 / aInv 2, aInv 1 / aEmInv, aEmInv, ew 0, ew 1, ew 4, ew 5, ew 2, ew 3]

/-- Smooth coordinate map `Obs 9 → Obs 9` sending `(α₁⁻¹, α₂⁻¹, α₃⁻¹, ΔS, ΔT, κ_V, κ_F, κ_g, κ_γ)`
to `(α_s, sin²θ_W, α_em⁻¹, ΔS, ΔT, κ_g, κ_γ, κ_V, κ_F)`. -/
noncomputable def inv36ToPhysObs9 (z : Obs 9) : Obs 9 :=
  physObs9OfInv36 ![z 0, z 1, z 2] ![z 3, z 4, z 5, z 6, z 7, z 8]

/-- Smooth inverse `Obs 9 → Obs 9` sending `(α_s, sin²θ_W, α_em⁻¹, ΔS, ΔT, κ_g, κ_γ, κ_V, κ_F)`
back to `(α₁⁻¹, α₂⁻¹, α₃⁻¹, ΔS, ΔT, κ_V, κ_F, κ_g, κ_γ)`. -/
noncomputable def physObs9ToInv36 (y : Obs 9) : Obs 9 :=
  ![(3 / 5 : ℝ) * (1 - y 1) * y 2, y 1 * y 2, 1 / y 0, y 3, y 4, y 7, y 8, y 5, y 6]

/-- Exact invariance of `paramsOn` and `predictionsOn` when converting any single joint forward
map from `(α₁⁻¹, α₂⁻¹, α₃⁻¹, ΔS, ΔT, κ_V, κ_F, κ_g, κ_γ)` to the physical observable tuple
`![α_s, sin²θ_W, α_em⁻¹, ΔS, ΔT, κ_g, κ_γ, κ_V, κ_F]`. -/
theorem paramsOn_physObs9_eq_of_inv36 {α : Type*} {fInv : α → Obs 3} {fEW : α → Obs 6} {D : Set α}
    (hpos : ∀ θ ∈ D, fInv θ ∈ posCube3) :
    paramsOn (fun θ => physObs9OfInv36 (fInv θ) (fEW θ)) D =
      paramsOn (fun θ => joinObs36 (fInv θ) (fEW θ)) D ∧
    predictionsOn (fun θ => physObs9OfInv36 (fInv θ) (fEW θ)) D =
      predictionsOn (fun θ => joinObs36 (fInv θ) (fEW θ)) D := by
  let U : Set (Obs 9) := {z | 0 < z 0 ∧ 0 < z 1 ∧ 0 < z 2}
  let V : Set (Obs 9) := {y | 0 < y 0 ∧ 0 < y 1 ∧ y 1 < 1 ∧ 0 < y 2}
  have hψ : DifferentiableOn ℝ inv36ToPhysObs9 U := fun z ⟨hz0, hz1, hz2⟩ => by
    have hsum : (5 / 3 : ℝ) * z 0 + z 1 ≠ 0 := by linarith
    have hd : ∀ k : Fin 9, DifferentiableAt ℝ (fun x : Obs 9 => x k) z := fun k => differentiable_apply k z
    have hsum_d : DifferentiableAt ℝ (fun x : Obs 9 => (5 / 3 : ℝ) * x 0 + x 1) z :=
      ((hd 0).const_mul (5 / 3 : ℝ)).add (hd 1)
    have h1_d : DifferentiableAt ℝ (fun _ : Obs 9 => (1 : ℝ)) z := differentiableAt_const (1 : ℝ)
    rw [differentiableWithinAt_pi]; intro i; fin_cases i
    · change DifferentiableWithinAt ℝ (fun x : Obs 9 => (1 : ℝ) / x 2) U z
      exact ((h1_d.mul ((hd 2).inv hz2.ne')).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => div_eq_mul_inv _ _)).differentiableWithinAt
    · change DifferentiableWithinAt ℝ (fun x : Obs 9 => x 1 / ((5 / 3 : ℝ) * x 0 + x 1)) U z
      exact (((hd 1).mul (hsum_d.inv hsum)).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => div_eq_mul_inv _ _)).differentiableWithinAt
    · exact hsum_d.differentiableWithinAt
    · exact (hd 3).differentiableWithinAt
    · exact (hd 4).differentiableWithinAt
    · exact (hd 7).differentiableWithinAt
    · exact (hd 8).differentiableWithinAt
    · exact (hd 5).differentiableWithinAt
    · exact (hd 6).differentiableWithinAt
  have hχ : DifferentiableOn ℝ physObs9ToInv36 V := fun y ⟨hy0, _, _, _⟩ => by
    have hd : ∀ k : Fin 9, DifferentiableAt ℝ (fun x : Obs 9 => x k) y := fun k => differentiable_apply k y
    have h1_d : DifferentiableAt ℝ (fun _ : Obs 9 => (1 : ℝ)) y := differentiableAt_const (1 : ℝ)
    rw [differentiableWithinAt_pi]; intro i; fin_cases i
    · change DifferentiableWithinAt ℝ (fun x : Obs 9 => (3 / 5 : ℝ) * (1 - x 1) * x 2) V y
      exact (((h1_d.sub (hd 1)).const_mul (3 / 5 : ℝ)).mul (hd 2)).differentiableWithinAt
    · change DifferentiableWithinAt ℝ (fun x : Obs 9 => x 1 * x 2) V y
      exact ((hd 1).mul (hd 2)).differentiableWithinAt
    · change DifferentiableWithinAt ℝ (fun x : Obs 9 => (1 : ℝ) / x 0) V y
      exact ((h1_d.mul ((hd 0).inv hy0.ne')).congr_of_eventuallyEq
        (Eventually.of_forall fun _ => div_eq_mul_inv _ _)).differentiableWithinAt
    · exact (hd 3).differentiableWithinAt
    · exact (hd 4).differentiableWithinAt
    · exact (hd 7).differentiableWithinAt
    · exact (hd 8).differentiableWithinAt
    · exact (hd 5).differentiableWithinAt
    · exact (hd 6).differentiableWithinAt
  have hcomp : (fun θ => physObs9OfInv36 (fInv θ) (fEW θ)) =
      inv36ToPhysObs9 ∘ (fun θ => joinObs36 (fInv θ) (fEW θ)) := by
    funext θ i; fin_cases i <;> rfl
  have hSU : (fun θ => joinObs36 (fInv θ) (fEW θ)) '' D ⊆ U := by
    rintro _ ⟨θ, hθ, rfl⟩; exact ⟨hpos θ hθ 0, hpos θ hθ 1, hpos θ hθ 2⟩
  have hSV : ∀ z ∈ (fun θ => joinObs36 (fInv θ) (fEW θ)) '' D, inv36ToPhysObs9 z ∈ V := by
    rintro _ ⟨θ, hθ, rfl⟩
    have h0 := hpos θ hθ 0; have h1 := hpos θ hθ 1; have h2 := hpos θ hθ 2
    have hs : 0 < (5 / 3 : ℝ) * fInv θ 0 + fInv θ 1 := by linarith
    exact ⟨by change 0 < 1 / fInv θ 2; positivity,
      by change 0 < fInv θ 1 / ((5 / 3 : ℝ) * fInv θ 0 + fInv θ 1); positivity,
      by change fInv θ 1 / ((5 / 3 : ℝ) * fInv θ 0 + fInv θ 1) < 1; rw [div_lt_one hs]; linarith,
      by change 0 < (5 / 3 : ℝ) * fInv θ 0 + fInv θ 1; exact hs⟩
  have hχψ : ∀ z ∈ (fun θ => joinObs36 (fInv θ) (fEW θ)) '' D, physObs9ToInv36 (inv36ToPhysObs9 z) = z := by
    rintro _ ⟨θ, hθ, rfl⟩
    have h0 := hpos θ hθ 0; have h1 := hpos θ hθ 1; have h2 := hpos θ hθ 2
    have hs : (5 / 3 : ℝ) * fInv θ 0 + fInv θ 1 ≠ 0 := by linarith
    funext i; fin_cases i
    · change (3 / 5 : ℝ) * (1 - fInv θ 1 / ((5 / 3 : ℝ) * fInv θ 0 + fInv θ 1)) *
        ((5 / 3 : ℝ) * fInv θ 0 + fInv θ 1) = fInv θ 0
      field_simp [hs]; ring
    · change fInv θ 1 / ((5 / 3 : ℝ) * fInv θ 0 + fInv θ 1) * ((5 / 3 : ℝ) * fInv θ 0 + fInv θ 1) = fInv θ 1
      exact div_mul_cancel₀ _ hs
    · change 1 / (1 / fInv θ 2) = fInv θ 2; field_simp [h2.ne']
    all_goals rfl
  have hp : paramsOn (fun θ => physObs9OfInv36 (fInv θ) (fEW θ)) D =
      paramsOn (fun θ => joinObs36 (fInv θ) (fEW θ)) D := by
    unfold paramsOn; rw [hcomp, Set.image_comp]
    exact paramDim_image_eq_of_inverseOn hSU hSV hψ hχ hχψ
  exact ⟨hp, by unfold predictionsOn; rw [hp]⟩

/-! ## 2. Physical `Obs 9` Single Joint Maps for `SM_3`, Extended SM, and Broken `U(1)_X` -/

/-- Single joint physical `Obs 9` forward map for `SM_3`:
`(α₁⁻¹, α₂⁻¹, α₃⁻¹) ↦ ![α_s, sin²θ_W, α_em⁻¹, 0, 0, 1, 1, 1, 1]`. -/
noncomputable def smPhysObs9Map (aInv : Obs 3) : Obs 9 :=
  physObs9OfInv36 aInv smPoint6

/-- **`SM_3` Physical `Obs 9` Parameter Count:** `paramsOn = 3`, `predictionsOn = 6`, `volume = 0`. -/
theorem smPhysObs9Map_paramsOn :
    paramsOn smPhysObs9Map posCube3 = 3 ∧
    predictionsOn smPhysObs9Map posCube3 = 6 ∧
    volume (smPhysObs9Map '' posCube3) = 0 := by
  have h := paramsOn_physObs9_eq_of_inv36 (fInv := id) (fEW := fun _ => smPoint6) (D := posCube3)
    (fun _ ha => ha)
  have hp : paramsOn smPhysObs9Map posCube3 = 3 := h.1.trans smObs9Map_paramsOn.1
  exact ⟨hp, by unfold predictionsOn; omega, volume_eq_zero_of_paramDim_lt (by unfold paramsOn at hp; omega)⟩

/-- Lift any `Obs 6` forward map to the single joint physical `Obs 9` map
`![α_s, sin²θ_W, α_em⁻¹, ΔS, ΔT, κ_g, κ_γ, κ_V, κ_F]`. -/
noncomputable def liftToPhysObs9 {α : Type*} (f : α → Obs 6) (p : Obs 3 × α) : Obs 9 :=
  physObs9OfInv36 p.1 (f p.2)

/-- Exact physical `Obs 9` `paramsOn` for every `OneLoopModelClass` (`42` scored SM models). -/
noncomputable def oneLoopClassPhysObs9ParamsOn : OneLoopModelClass → ℕ
  | .smOnly           => paramsOn (liftToPhysObs9 smForwardMap6) (posCube3 ×ˢ Set.univ)
  | .twoHDM           => paramsOn (liftToPhysObs9 twoHDMTypeIIMap6) (posCube3 ×ˢ twoHDMDomain)
  | .tripletY0        => paramsOn (liftToPhysObs9 tripletY0Map6) (posCube3 ×ˢ tripletDomain)
  | .tripletY1        => paramsOn (liftToPhysObs9 tripletY1Map6) (posCube3 ×ˢ tripletDomain)
  | .zeeBabu          => paramsOn (liftToPhysObs9 zeeBabuMap6) (posCube3 ×ˢ twoScalarDomain)
  | .leptoquarkS1     => paramsOn (liftToPhysObs9 (scalarPortalMap6 3 (1 / 2) (1 / 9))) (posCube3 ×ˢ scalarPortalDomain)
  | .diquarkS6        => paramsOn (liftToPhysObs9 (scalarPortalMap6 6 (5 / 2) (4 / 9))) (posCube3 ×ˢ scalarPortalDomain)
  | .vlOnly c         => paramsOn (liftToPhysObs9 (vlDoubletMap6 c.nc)) (posCube3 ×ˢ vlPosDomain)
  | .vlTwoHDM c       => paramsOn (liftToPhysObs9 (vlPlus2HDMMap6 c.nc)) (posCube3 ×ˢ vlPlus2HDMDomain)
  | .vlTripletY0 c    => paramsOn (liftToPhysObs9 (vlPlusTripletY0Map6 c.nc)) (posCube3 ×ˢ vlPlusTripletDomain)
  | .vlTripletY1 c    => paramsOn (liftToPhysObs9 (vlPlusTripletY1Map6 c.nc)) (posCube3 ×ˢ vlPlusTripletDomain)
  | .vlZeeBabu c      => paramsOn (liftToPhysObs9 (vlPlusZeeBabuMap6 c.nc)) (posCube3 ×ˢ vlPlusTwoScalarDomain)
  | .vlLeptoquarkS1 c => paramsOn (liftToPhysObs9 (vlPlusScalarPortalMap6 c.nc 3 (1 / 2) (1 / 9))) (posCube3 ×ˢ vlPlusScalarDomain)
  | .vlDiquarkS6 c    => paramsOn (liftToPhysObs9 (vlPlusScalarPortalMap6 c.nc 6 (5 / 2) (4 / 9))) (posCube3 ×ˢ vlPlusScalarDomain)

theorem oneLoopClassPhysObs9_paramsOn (cls : OneLoopModelClass) :
    oneLoopClassPhysObs9ParamsOn cls = 3 + cls.exactParamsOn := by
  have hlift : ∀ {α : Type} (f : α → Obs 6) (D : Set α),
      paramsOn (liftToPhysObs9 f) (posCube3 ×ˢ D) = paramsOn (liftToObs9 f) (posCube3 ×ˢ D) :=
    fun f D => (paramsOn_physObs9_eq_of_inv36 (fInv := Prod.fst) (fEW := fun p => f p.2)
      (D := posCube3 ×ˢ D) (fun p hp => hp.1)).1
  cases cls with
  | smOnly => exact (hlift smForwardMap6 Set.univ).trans (oneLoopModelClass_obs9_paramsOn .smOnly)
  | twoHDM => exact (hlift twoHDMTypeIIMap6 twoHDMDomain).trans (oneLoopModelClass_obs9_paramsOn .twoHDM)
  | tripletY0 => exact (hlift tripletY0Map6 tripletDomain).trans (oneLoopModelClass_obs9_paramsOn .tripletY0)
  | tripletY1 => exact (hlift tripletY1Map6 tripletDomain).trans (oneLoopModelClass_obs9_paramsOn .tripletY1)
  | zeeBabu => exact (hlift zeeBabuMap6 twoScalarDomain).trans (oneLoopModelClass_obs9_paramsOn .zeeBabu)
  | leptoquarkS1 => exact (hlift (scalarPortalMap6 3 (1 / 2) (1 / 9)) scalarPortalDomain).trans (oneLoopModelClass_obs9_paramsOn .leptoquarkS1)
  | diquarkS6 => exact (hlift (scalarPortalMap6 6 (5 / 2) (4 / 9)) scalarPortalDomain).trans (oneLoopModelClass_obs9_paramsOn .diquarkS6)
  | vlOnly c => exact (hlift (vlDoubletMap6 c.nc) vlPosDomain).trans (oneLoopModelClass_obs9_paramsOn (.vlOnly c))
  | vlTwoHDM c => exact (hlift (vlPlus2HDMMap6 c.nc) vlPlus2HDMDomain).trans (oneLoopModelClass_obs9_paramsOn (.vlTwoHDM c))
  | vlTripletY0 c => exact (hlift (vlPlusTripletY0Map6 c.nc) vlPlusTripletDomain).trans (oneLoopModelClass_obs9_paramsOn (.vlTripletY0 c))
  | vlTripletY1 c => exact (hlift (vlPlusTripletY1Map6 c.nc) vlPlusTripletDomain).trans (oneLoopModelClass_obs9_paramsOn (.vlTripletY1 c))
  | vlZeeBabu c => exact (hlift (vlPlusZeeBabuMap6 c.nc) vlPlusTwoScalarDomain).trans (oneLoopModelClass_obs9_paramsOn (.vlZeeBabu c))
  | vlLeptoquarkS1 c => exact (hlift (vlPlusScalarPortalMap6 c.nc 3 (1 / 2) (1 / 9)) vlPlusScalarDomain).trans (oneLoopModelClass_obs9_paramsOn (.vlLeptoquarkS1 c))
  | vlDiquarkS6 c => exact (hlift (vlPlusScalarPortalMap6 c.nc 6 (5 / 2) (4 / 9)) vlPlusScalarDomain).trans (oneLoopModelClass_obs9_paramsOn (.vlDiquarkS6 c))

/-! ## 3. Broken `U(1)_X` Single Joint Physical `Obs 9` Map (`paramsOn = 6`, `predictionsOn = 3`) -/

/-- Exact `(ΔS_full, ΔT_full)` evaluation lemma parameterized by `(a, b)`. -/
private lemma u1x_eval_ab {alphaInv cW2 sW mZ0Sq mPhiSq delta eps a b kVal : ℝ}
    (hm0 : 0 < mZ0Sq) (hheavy : mZ0Sq < mPhiSq) (heps : eps ^ 2 < 1)
    (ha0 : 0 < a) (ha1 : a < 1) (hb0 : 0 < b)
    (hs2mP : kinMixScale eps ^ 2 * mPhiSq = (1 - a) * (1 + b) * mZ0Sq)
    (hd2 : deltaEffOf delta sW eps ^ 2 = a * b)
    (hk : sW * kinMixEta eps * deltaEffOf delta sW eps / b = kVal) :
    let rhoZVal := (1 / (1 - a)) * (b / (a + b)) * (1 + kVal) ^ 2
    deltaSFullMatrix alphaInv cW2 sW mZ0Sq mPhiSq delta eps =
      alphaInv * (4 * cW2 * ((cW2 - sW ^ 2) * (kVal / (1 + kVal)) -
        sW ^ 2 * (a / (1 - a)) + sW ^ 2 * (rhoZVal - 1))) ∧
    deltaTFullMatrix alphaInv sW mZ0Sq mPhiSq delta eps = alphaInv * (rhoZVal - 1) := by
  have hdisc : zxDisc mZ0Sq ((1 - a) * (1 + b) * mZ0Sq) (deltaEffOf delta sW eps) = ((a + b) * mZ0Sq) ^ 2 := by
    unfold zxDisc; rw [hd2]; ring
  have hsqrt : Real.sqrt (zxDisc mZ0Sq ((1 - a) * (1 + b) * mZ0Sq) (deltaEffOf delta sW eps)) = (a + b) * mZ0Sq := by
    rw [hdisc, Real.sqrt_sq (by positivity)]
  have hmZ : mZSqFull mZ0Sq mPhiSq delta sW eps = (1 - a) * mZ0Sq := by
    unfold mZSqFull mZSqEig; rw [hs2mP, hsqrt, hd2]; ring
  have hmZP : mZPrimeSqFull mZ0Sq mPhiSq delta sW eps = (1 + b) * mZ0Sq := by
    unfold mZPrimeSqFull mZPrimeSqEig; rw [hs2mP, hsqrt, hd2]; ring
  have hcf := deltaSTFullMatrix_closed_form (alphaInv := alphaInv) (cW2 := cW2)
    (delta := delta) (sW := sW) hm0 hheavy heps
  have hk_eq : sW * kinMixEta eps * deltaEffOf delta sW eps * mZ0Sq /
      (mZPrimeSqFull mZ0Sq mPhiSq delta sW eps - mZ0Sq) = kVal := by
    rw [hmZP, ← hk, show (1 + b) * mZ0Sq - mZ0Sq = b * mZ0Sq by ring]; field_simp [hm0.ne', hb0.ne']
  have hcos_eq : (mZPrimeSqFull mZ0Sq mPhiSq delta sW eps - mZ0Sq) /
      (mZPrimeSqFull mZ0Sq mPhiSq delta sW eps - mZSqFull mZ0Sq mPhiSq delta sW eps) = b / (a + b) := by
    rw [hmZ, hmZP, show (1 + b) * mZ0Sq - mZ0Sq = b * mZ0Sq by ring,
      show (1 + b) * mZ0Sq - (1 - a) * mZ0Sq = (a + b) * mZ0Sq by ring]
    field_simp [hm0.ne', (show a + b ≠ 0 by positivity)]
  have hmrat : mZ0Sq / mZSqFull mZ0Sq mPhiSq delta sW eps = 1 / (1 - a) := by
    rw [hmZ]; field_simp [hm0.ne', (sub_pos.mpr ha1).ne']
  have hrho : mZ0Sq / mZSqFull mZ0Sq mPhiSq delta sW eps - 1 = a / (1 - a) := by
    rw [hmrat]; field_simp [(sub_pos.mpr ha1).ne']; ring
  exact ⟨by rw [hcf.2.2.2.2.1, hk_eq, hcos_eq, hrho, hmrat], by rw [hcf.2.2.2.2.2, hk_eq, hcos_eq, hmrat]⟩

private lemma u1XBroken_proj_mem_nhds_qh0 :
    ∃ w : Obs 3,
      (fun y : Obs 6 => ![y 0, y 1, y 2]) '' (u1XBrokenFullMatrixMap6 0 '' u1XBrokenDomain) ∈ 𝓝 w := by
  set alphaInv : ℝ := (alphaMZInvPDG : ℝ); set cW2 : ℝ := (cos2ThetaWPDG : ℝ)
  set sW : ℝ := u1XRefSW; set mZ0Sq : ℝ := (u1XRefMZ0Sq : ℝ); set gZ : ℝ := (u1XRefGZ : ℝ)
  have ha_pos : 0 < alphaInv := by simp only [alphaInv, alphaMZInvPDG]; norm_num
  have hc_pos : 0 < cW2 := by simp only [cW2, cos2ThetaWPDG, sin2ThetaWPDG]; norm_num
  have hsW2 : sW ^ 2 = (sin2ThetaWPDG : ℝ) := Real.sq_sqrt (by unfold sin2ThetaWPDG; norm_num)
  have hsW_pos : 0 < sW := Real.sqrt_pos.mpr (by unfold sin2ThetaWPDG; norm_num)
  have hm0 : 0 < mZ0Sq := by simp only [mZ0Sq, u1XRefMZ0Sq, mzGeVPDG]; positivity
  set A : ℝ := alphaInv * (4 * cW2)
  have hA_pos : 0 < A := by positivity
  let U : Set (Obs 3) := {z |
    40 / 1000 < -z 0 / A ∧ -z 0 / A < 50 / 1000 ∧
    70 / 1000 < -z 1 / alphaInv ∧ -z 1 / alphaInv < 80 / 1000 ∧ 0 < z 2 ∧ z 2 < 1}
  have hOpenU : IsOpen U :=
    (isOpen_lt continuous_const (by fun_prop : Continuous fun z : Obs 3 => -z 0 / A)).inter
      ((isOpen_lt (by fun_prop : Continuous fun z : Obs 3 => -z 0 / A) continuous_const).inter
        ((isOpen_lt continuous_const (by fun_prop : Continuous fun z : Obs 3 => -z 1 / alphaInv)).inter
          ((isOpen_lt (by fun_prop : Continuous fun z : Obs 3 => -z 1 / alphaInv) continuous_const).inter
            ((isOpen_lt continuous_const (continuous_apply 2)).inter
              (isOpen_lt (continuous_apply 2) continuous_const)))))
  refine ⟨![-(45 / 1000 : ℝ) * A, -(75 / 1000 : ℝ) * alphaInv, 1 / 2],
    Filter.mem_of_superset (hOpenU.mem_nhds ?_) fun z ⟨hu0, hu1, hv0, hv1, hz20, hz21⟩ => ?_⟩
  · simp only [U, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [neg_mul, neg_neg, mul_div_cancel_right₀ _ hA_pos.ne',
      neg_mul, neg_neg, mul_div_cancel_right₀ _ ha_pos.ne']; norm_num
  · obtain ⟨u, rfl_u⟩ : ∃ u : ℝ, u = -z 0 / A := ⟨_, rfl⟩
    obtain ⟨v, rfl_v⟩ : ∃ v : ℝ, v = -z 1 / alphaInv := ⟨_, rfl⟩
    obtain ⟨w, rfl_w⟩ : ∃ w : ℝ, w = (u - sW ^ 2 * v) / cW2 := ⟨_, rfl⟩
    have hw_lo : (25 / 1000 : ℝ) < w := by
      rw [rfl_w, lt_div_iff₀ hc_pos, hsW2]; simp only [cW2, cos2ThetaWPDG, sin2ThetaWPDG]; push_cast
      linarith only [rfl_u, rfl_v, hu0, hv1]
    have hw_hi : w < 45 / 1000 := by
      rw [rfl_w, div_lt_iff₀ hc_pos, hsW2]; simp only [cW2, cos2ThetaWPDG, sin2ThetaWPDG]; push_cast
      linarith only [rfl_u, rfl_v, hu1, hv0]
    obtain ⟨a, rfl_a⟩ : ∃ a : ℝ, a = w / (1 + w) := ⟨_, rfl⟩
    have ha0 : 0 < a := by rw [rfl_a]; exact div_pos (by linarith only [hw_lo]) (by linarith only [hw_lo])
    have ha1 : a < 1 := by rw [rfl_a]; exact (div_lt_one (by linarith only [hw_lo])).mpr (by linarith only [hw_lo])
    have ha_lo : (24 / 1000 : ℝ) < a := by rw [rfl_a, lt_div_iff₀ (by linarith only [hw_lo])]; linarith only [hw_lo]
    have ha_hi : a < 45 / 1000 :=
      lt_trans (by rw [rfl_a, div_lt_iff₀ (by linarith only [hw_lo])]; nlinarith only [hw_lo]) hw_hi
    have hv_gt_a : a < v := by linarith only [rfl_v, hv0, ha_hi]
    have hv_lt_1 : v < 1 := by linarith only [rfl_v, hv1]
    obtain ⟨b, rfl_b⟩ : ∃ b : ℝ, b = a * (1 - v) / (v - a) := ⟨_, rfl⟩
    have hb0 : 0 < b := by rw [rfl_b]; exact div_pos (mul_pos ha0 (sub_pos.mpr hv_lt_1)) (sub_pos.mpr hv_gt_a)
    have hb_lo : (1 / 3 : ℝ) < b := by rw [rfl_b, lt_div_iff₀ (sub_pos.mpr hv_gt_a)]; nlinarith only [rfl_v, hv1, ha_lo]
    obtain ⟨y, rfl_y⟩ : ∃ y : ℝ, y = a * b := ⟨_, rfl⟩
    have hy0 : 0 < y := by rw [rfl_y]; exact mul_pos ha0 hb0
    obtain ⟨s2, rfl_s2⟩ : ∃ s2 : ℝ, s2 = 1 + y / sW ^ 2 := ⟨_, rfl⟩
    have hs2_pos : 0 < s2 := by rw [rfl_s2]; exact add_pos_of_pos_of_nonneg zero_lt_one (div_nonneg hy0.le (sq_nonneg sW))
    have hP_gt_s2 : s2 < (1 - a) * (1 + b) := by
      have hcoef : (7 / 10 : ℝ) < 1 - a - a / sW ^ 2 := by rw [hsW2]; simp only [sin2ThetaWPDG]; push_cast; linarith only [ha_hi]
      have h1 : a < b * (1 - a - a / sW ^ 2) := by nlinarith only [hcoef, hb_lo, ha_hi]
      have h2 : (1 - a) * (1 + b) - s2 = b * (1 - a - a / sW ^ 2) - a := by rw [rfl_s2, rfl_y]; ring
      linarith only [h1, h2]
    obtain ⟨eps, rfl_eps⟩ : ∃ eps : ℝ, eps = Real.sqrt (y / (sW ^ 2 + y)) := ⟨_, rfl⟩
    have hden_y : 0 < sW ^ 2 + y := add_pos (sq_pos_of_pos hsW_pos) hy0
    have heps_pos : 0 < eps := by rw [rfl_eps]; exact Real.sqrt_pos.mpr (div_pos hy0 hden_y)
    have heps2 : eps ^ 2 = y / (sW ^ 2 + y) := by rw [rfl_eps]; exact Real.sq_sqrt (div_nonneg hy0.le hden_y.le)
    have heps2_lt1 : eps ^ 2 < 1 := by rw [heps2, div_lt_one hden_y]; exact lt_add_of_pos_left y (sq_pos_of_pos hsW_pos)
    have heps_abs : |eps| < 1 := by rw [abs_of_pos heps_pos]; nlinarith only [heps2_lt1, heps_pos]
    have hs_eq : kinMixScale eps ^ 2 = s2 := by
      rw [kinMixScale_sq heps2_lt1, heps2, rfl_s2]; field_simp [hsW_pos.ne', hden_y.ne']; ring
    have heta2_eq : kinMixEta eps ^ 2 = y / sW ^ 2 := by
      have h1 := kinMixScale_sq_eq_one_add_eta_sq heps2_lt1; rw [hs_eq, rfl_s2] at h1; linarith only [h1]
    obtain ⟨mPhi, rfl_mPhi⟩ : ∃ mPhi : ℝ, mPhi = Real.sqrt (((1 - a) * (1 + b) / s2) * mZ0Sq) := ⟨_, rfl⟩
    have hr1 : 1 < (1 - a) * (1 + b) / s2 := (one_lt_div hs2_pos).mpr hP_gt_s2
    have hmPhi2 : mPhi ^ 2 = ((1 - a) * (1 + b) / s2) * mZ0Sq := by
      rw [rfl_mPhi]; exact Real.sq_sqrt (mul_nonneg (lt_trans zero_lt_one hr1).le hm0.le)
    have hheavy : mZ0Sq < mPhi ^ 2 := by rw [hmPhi2]; exact lt_mul_of_one_lt_left hm0 hr1
    have hmPhi_gt : (mzGeVPDG : ℝ) < mPhi := by
      have hsq : (mzGeVPDG : ℝ) ^ 2 = mZ0Sq := by simp only [mZ0Sq, u1XRefMZ0Sq]; push_cast; rfl
      rw [← Real.sqrt_sq (by unfold mzGeVPDG; norm_num : (0 : ℝ) ≤ (mzGeVPDG : ℝ)), rfl_mPhi]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [← hmPhi2, hsq]; exact hheavy)
    have hdEff_eq : deltaEffOf 0 sW eps = -(sW * kinMixEta eps) := by simp [deltaEffOf, kinMixEta]; ring
    have ht2_eq : (sW * kinMixEta eps) ^ 2 = a * b := by rw [mul_pow, heta2_eq, rfl_y]; field_simp [hsW_pos.ne']
    have heval := u1x_eval_ab (alphaInv := alphaInv) (cW2 := cW2) (kVal := -a) hm0 hheavy heps2_lt1 ha0 ha1 hb0
      (by rw [hs_eq, hmPhi2]; field_simp [hs2_pos.ne']) (by rw [hdEff_eq, neg_sq, ht2_eq])
      (by rw [hdEff_eq, show sW * kinMixEta eps * -(sW * kinMixEta eps) = -(sW * kinMixEta eps) ^ 2 by ring, ht2_eq]; field_simp [hb0.ne'])
    have hrhoZ_eq : (1 / (1 - a)) * (b / (a + b)) * (1 + -a) ^ 2 - 1 = -v := by
      have h1 : (1 / (1 - a)) * (b / (a + b)) * (1 + -a) ^ 2 - 1 = -(a * (1 + b) / (a + b)) := by
        field_simp [(sub_pos.mpr ha1).ne', (show a + b ≠ 0 by positivity)]; ring
      rw [h1, rfl_b]; field_simp [(sub_pos.mpr hv_gt_a).ne', ha0.ne', (sub_pos.mpr ha1).ne']; ring
    have haw : a / (1 - a) = w := by rw [rfl_a]; field_simp [(show 1 + w ≠ 0 by linarith only [hw_lo])]; ring
    have hS : deltaSFullMatrix alphaInv cW2 sW mZ0Sq (mPhi ^ 2) 0 eps = z 0 := by
      rw [heval.1, hrhoZ_eq, show -a / (1 + -a) = -(a / (1 - a)) by rw [← sub_eq_add_neg, neg_div], haw]
      have hwu : cW2 * w + sW ^ 2 * v = u := by rw [rfl_w]; field_simp [hc_pos.ne']; ring
      rw [show (cW2 - sW ^ 2) * -w - sW ^ 2 * w + sW ^ 2 * -v = -u by linarith only [hwu], rfl_u]
      simp only [A]; field_simp [ha_pos.ne', hc_pos.ne']
    have hT : deltaTFullMatrix alphaInv sW mZ0Sq (mPhi ^ 2) 0 eps = z 1 := by
      rw [heval.2, hrhoZ_eq, rfl_v]; field_simp [ha_pos.ne']
    obtain ⟨th, rfl_th⟩ : ∃ th : ℝ, th = Real.arccos (z 2) := ⟨_, rfl⟩
    have hth0 : 0 < th := by rw [rfl_th]; exact Real.arccos_pos.mpr hz21
    have hth1 : th < Real.pi / 2 := by rw [rfl_th]; exact Real.arccos_lt_pi_div_two.mpr hz20
    have hth_lo : -Real.pi / 2 < th := by linarith only [hth0, Real.pi_pos]
    refine ⟨u1XBrokenFullMatrixMap6 0 ![1, mPhi, eps, th],
      ⟨![1, mPhi, eps, th], ⟨by norm_num, hmPhi_gt, heps_abs, hth_lo, hth1⟩, rfl⟩, ?_⟩
    funext j; fin_cases j
    · change deltaSFullMatrix alphaInv cW2 sW mZ0Sq (mPhi ^ 2) (2 * 0 * 1 / gZ) eps = z 0
      rw [show (2 * (0 : ℝ) * 1 / gZ) = 0 by ring]; exact hS
    · change deltaTFullMatrix alphaInv sW mZ0Sq (mPhi ^ 2) (2 * 0 * 1 / gZ) eps = z 1
      rw [show (2 * (0 : ℝ) * 1 / gZ) = 0 by ring]; exact hT
    · change Real.cos th = z 2; rw [rfl_th]; exact Real.cos_arccos (by linarith only [hz20]) (by linarith only [hz21])

private lemma u1XBroken_proj_mem_nhds_qhNe {qH : ℝ} (hq0 : qH ≠ 0) :
    ∃ w : Obs 3,
      (fun y : Obs 6 => ![y 0, y 1, y 2]) '' (u1XBrokenFullMatrixMap6 qH '' u1XBrokenDomain) ∈ 𝓝 w := by
  set alphaInv : ℝ := (alphaMZInvPDG : ℝ); set cW2 : ℝ := (cos2ThetaWPDG : ℝ)
  set sW : ℝ := u1XRefSW; set mZ0Sq : ℝ := (u1XRefMZ0Sq : ℝ); set gZ : ℝ := (u1XRefGZ : ℝ)
  have ha_pos : 0 < alphaInv := by simp only [alphaInv, alphaMZInvPDG]; norm_num
  have hc_pos : 0 < cW2 := by simp only [cW2, cos2ThetaWPDG, sin2ThetaWPDG]; norm_num
  have hgZ_pos : 0 < gZ := by simp only [gZ, u1XRefGZ, mzGeVPDG, ewVevGeV]; norm_num
  have hsW2 : sW ^ 2 = (sin2ThetaWPDG : ℝ) := Real.sq_sqrt (by unfold sin2ThetaWPDG; norm_num)
  have hsW_pos : 0 < sW := Real.sqrt_pos.mpr (by unfold sin2ThetaWPDG; norm_num)
  have hcs_sub : 0 < cW2 - sW ^ 2 := by rw [hsW2]; simp only [cW2, cos2ThetaWPDG, sin2ThetaWPDG]; norm_num
  have hm0 : 0 < mZ0Sq := by simp only [mZ0Sq, u1XRefMZ0Sq, mzGeVPDG]; positivity
  set A : ℝ := alphaInv * (4 * cW2)
  let U : Set (Obs 3) := {z |
    |z 0 / A| < 5 / 1000 ∧ 5 / 100 < z 1 / alphaInv ∧ z 1 / alphaInv < 7 / 100 ∧ 0 < z 2 ∧ z 2 < 1}
  have hOpenU : IsOpen U :=
    (isOpen_lt (by fun_prop : Continuous fun z : Obs 3 => |z 0 / A|) continuous_const).inter
      ((isOpen_lt continuous_const (by fun_prop : Continuous fun z : Obs 3 => z 1 / alphaInv)).inter
        ((isOpen_lt (by fun_prop : Continuous fun z : Obs 3 => z 1 / alphaInv) continuous_const).inter
          ((isOpen_lt continuous_const (continuous_apply 2)).inter
            (isOpen_lt (continuous_apply 2) continuous_const))))
  refine ⟨![0, (6 / 100 : ℝ) * alphaInv, 1 / 2],
    Filter.mem_of_superset (hOpenU.mem_nhds ?_) fun z ⟨hu, hv0, hv1, hz20, hz21⟩ => ?_⟩
  · simp only [U, Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      zero_div, abs_zero, mul_div_cancel_right₀ _ ha_pos.ne']; norm_num
  · obtain ⟨u, rfl_u⟩ : ∃ u : ℝ, u = z 0 / A := ⟨_, rfl⟩
    obtain ⟨v, rfl_v⟩ : ∃ v : ℝ, v = z 1 / alphaInv := ⟨_, rfl⟩
    have hu_lo : -(5 / 1000 : ℝ) < u := by rw [rfl_u]; exact (abs_lt.mp hu).1
    have hu_hi : u < 5 / 1000 := by rw [rfl_u]; exact (abs_lt.mp hu).2
    have hv_lo : (5 / 100 : ℝ) < v := by linarith only [rfl_v, hv0]
    have hv_hi : v < 7 / 100 := by linarith only [rfl_v, hv1]
    obtain ⟨k, rfl_k⟩ : ∃ k : ℝ, k = (u + sW ^ 2 * (1 / 9 - v)) / (cW2 - sW ^ 2) := ⟨_, rfl⟩
    have hk_pos : 0 < k := by rw [rfl_k, div_pos_iff_of_pos_right hcs_sub, hsW2]; simp only [sin2ThetaWPDG]; push_cast; linarith only [hu_lo, hv_hi]
    have hk_lt : k < 1 / 25 := by rw [rfl_k, div_lt_iff₀ hcs_sub, hsW2]; simp only [cW2, cos2ThetaWPDG, sin2ThetaWPDG]; push_cast; linarith only [hu_hi, hv_lo]
    obtain ⟨kap, rfl_kap⟩ : ∃ kap : ℝ, kap = k / (1 - k) := ⟨_, rfl⟩
    have hkap_pos : 0 < kap := by rw [rfl_kap]; exact div_pos hk_pos (by linarith only [hk_lt])
    have hkap_lt : kap < 1 / 24 := by rw [rfl_kap, div_lt_iff₀ (by linarith only [hk_lt])]; linarith only [hk_lt]
    obtain ⟨R, rfl_R⟩ : ∃ R : ℝ, R = (9 / 10) * (1 + v) * (1 - k) ^ 2 := ⟨_, rfl⟩
    have hR_lo : (85 / 100 : ℝ) < R := by rw [rfl_R]; nlinarith only [hv_lo, hk_lt]
    have hR_hi : R < 97 / 100 := by
      have h1k2 : (1 - k) ^ 2 < 1 := by nlinarith only [hk_pos, hk_lt]
      rw [rfl_R]; nlinarith only [hv_hi, h1k2]
    obtain ⟨b, rfl_b⟩ : ∃ b : ℝ, b = (1 / 10) * R / (1 - R) := ⟨_, rfl⟩
    have hb_lo : (1 / 2 : ℝ) < b := by rw [rfl_b, lt_div_iff₀ (by linarith only [hR_hi])]; linarith only [hR_lo]
    have hb0 : 0 < b := by linarith only [hb_lo]
    obtain ⟨sgn, rfl_sgn⟩ : ∃ sgn : ℝ, sgn = if 0 < qH then 1 else -1 := ⟨_, rfl⟩
    have hsgn2 : sgn ^ 2 = 1 := by rw [rfl_sgn]; split_ifs <;> norm_num
    obtain ⟨d, rfl_d⟩ : ∃ d : ℝ, d = sgn * Real.sqrt ((1 / 10) * b) := ⟨_, rfl⟩
    have hrtab : 0 < Real.sqrt ((1 / 10) * b) := Real.sqrt_pos.mpr (by linarith only [hb0])
    have hd2 : d ^ 2 = (1 / 10) * b := by rw [rfl_d, mul_pow, hsgn2, one_mul, Real.sq_sqrt (by linarith only [hb0])]
    have hd_ne : d ≠ 0 := by rw [rfl_d]; exact mul_ne_zero (by rw [rfl_sgn]; split_ifs <;> norm_num) hrtab.ne'
    obtain ⟨t, rfl_t⟩ : ∃ t : ℝ, t = kap * b / d := ⟨_, rfl⟩
    have ht_eq : t = (10 * kap) * d := by rw [rfl_t]; field_simp [hd_ne]; linarith only [hd2]
    have ht2_lt : t ^ 2 < (1 / 50) * b := by
      have hkap2 : kap ^ 2 < 1 / 500 := by nlinarith only [hkap_pos, hkap_lt]
      rw [ht_eq, mul_pow, hd2]; nlinarith only [hkap2, hb0]
    obtain ⟨eps, rfl_eps⟩ : ∃ eps : ℝ, eps = t / Real.sqrt (sW ^ 2 + t ^ 2) := ⟨_, rfl⟩
    have hden_t : 0 < sW ^ 2 + t ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos hsW_pos) (sq_nonneg t)
    have hrt_den : 0 < Real.sqrt (sW ^ 2 + t ^ 2) := Real.sqrt_pos.mpr hden_t
    have heps2 : eps ^ 2 = t ^ 2 / (sW ^ 2 + t ^ 2) := by rw [rfl_eps, div_pow, Real.sq_sqrt hden_t.le]
    have heps2_lt1 : eps ^ 2 < 1 := by rw [heps2, div_lt_one hden_t]; exact lt_add_of_pos_left (t ^ 2) (sq_pos_of_pos hsW_pos)
    have heps_abs : |eps| < 1 := by rw [abs_lt]; constructor <;> nlinarith only [heps2_lt1]
    have hs2_eq : kinMixScale eps ^ 2 = 1 + t ^ 2 / sW ^ 2 := by
      rw [kinMixScale_sq heps2_lt1, heps2]; field_simp [hsW_pos.ne', hden_t.ne']; ring
    have heta_eq : kinMixEta eps = t / sW := by
      have h1m : 1 - eps ^ 2 = sW ^ 2 / (sW ^ 2 + t ^ 2) := by rw [heps2]; field_simp [hden_t.ne']; ring
      unfold kinMixEta; rw [h1m, Real.sqrt_div (sq_nonneg sW), Real.sqrt_sq hsW_pos.le, rfl_eps]
      field_simp [hsW_pos.ne', hrt_den.ne']
    have hs_pos : 0 < kinMixScale eps := div_pos one_pos (Real.sqrt_pos.mpr (sub_pos.mpr heps2_lt1))
    obtain ⟨gX, rfl_gX⟩ : ∃ gX : ℝ, gX = gZ * (d + t) / (2 * qH * kinMixScale eps) := ⟨_, rfl⟩
    have hgX_pos : 0 < gX := by
      rw [rfl_gX, ht_eq, show d + 10 * kap * d = (1 + 10 * kap) * d by ring]
      have h1k : 0 < 1 + 10 * kap := by linarith only [hkap_pos]
      rcases lt_or_gt_of_ne hq0 with hn | hp
      · have hd_neg : d < 0 := by rw [rfl_d, rfl_sgn, if_neg (not_lt.mpr hn.le)]; linarith only [hrtab]
        exact div_pos_of_neg_of_neg (mul_neg_of_pos_of_neg hgZ_pos (mul_neg_of_pos_of_neg h1k hd_neg))
          (mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg two_pos hn) hs_pos)
      · have hd_pos : 0 < d := by rw [rfl_d, rfl_sgn, if_pos hp, one_mul]; exact hrtab
        exact div_pos (mul_pos hgZ_pos (mul_pos h1k hd_pos)) (mul_pos (mul_pos two_pos hp) hs_pos)
    have hP_gt : kinMixScale eps ^ 2 < (1 - 1 / 10) * (1 + b) := by
      rw [hs2_eq, hsW2]; simp only [sin2ThetaWPDG]; push_cast; linarith only [ht2_lt, hb_lo]
    obtain ⟨mPhi, rfl_mPhi⟩ : ∃ mPhi : ℝ, mPhi = Real.sqrt (((1 - 1 / 10) * (1 + b) / kinMixScale eps ^ 2) * mZ0Sq) := ⟨_, rfl⟩
    have hr1 : 1 < (1 - 1 / 10) * (1 + b) / kinMixScale eps ^ 2 := (one_lt_div (sq_pos_of_pos hs_pos)).mpr hP_gt
    have hmPhi2 : mPhi ^ 2 = ((1 - 1 / 10) * (1 + b) / kinMixScale eps ^ 2) * mZ0Sq := by
      rw [rfl_mPhi]; exact Real.sq_sqrt (mul_nonneg (lt_trans zero_lt_one hr1).le hm0.le)
    have hheavy : mZ0Sq < mPhi ^ 2 := by rw [hmPhi2]; exact lt_mul_of_one_lt_left hm0 hr1
    have hmPhi_gt : (mzGeVPDG : ℝ) < mPhi := by
      have hsq : (mzGeVPDG : ℝ) ^ 2 = mZ0Sq := by simp only [mZ0Sq, u1XRefMZ0Sq]; push_cast; rfl
      rw [← Real.sqrt_sq (by unfold mzGeVPDG; norm_num : (0 : ℝ) ≤ (mzGeVPDG : ℝ)), rfl_mPhi]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) (by rw [← hmPhi2, hsq]; exact hheavy)
    have hdEff_eq : deltaEffOf (2 * qH * gX / gZ) sW eps = d := by
      have hdelta : 2 * qH * gX / gZ = (d + t) / kinMixScale eps := by rw [rfl_gX]; field_simp [hgZ_pos.ne', hq0, hs_pos.ne']
      unfold deltaEffOf; rw [hdelta]
      have hrt_pos : 0 < Real.sqrt (1 - eps ^ 2) := Real.sqrt_pos.mpr (sub_pos.mpr heps2_lt1)
      have hsW_eps : sW * eps / Real.sqrt (1 - eps ^ 2) = t := by
        rw [show sW * eps / Real.sqrt (1 - eps ^ 2) = sW * kinMixEta eps by unfold kinMixEta; ring, heta_eq]
        exact mul_div_cancel₀ _ hsW_pos.ne'
      rw [sub_div, show (d + t) / kinMixScale eps / Real.sqrt (1 - eps ^ 2) = d + t by unfold kinMixScale; field_simp [hrt_pos.ne'], hsW_eps]; ring
    have heval := u1x_eval_ab (alphaInv := alphaInv) (cW2 := cW2) (kVal := kap) hm0 hheavy heps2_lt1
      (by norm_num : (0 : ℝ) < 1 / 10) (by norm_num : (1 / 10 : ℝ) < 1) hb0
      (by rw [hmPhi2]; field_simp [(sq_pos_of_pos hs_pos).ne']) (by rw [hdEff_eq, hd2])
      (by rw [hdEff_eq, heta_eq, mul_div_cancel₀ _ hsW_pos.ne', rfl_t]; field_simp [hd_ne, hb0.ne'])
    have h1kap : 1 + kap = 1 / (1 - k) := by rw [rfl_kap]; field_simp [(show 1 - k ≠ 0 by linarith only [hk_lt])]; ring
    have hkap_rat : kap / (1 + kap) = k := by rw [h1kap, rfl_kap]; field_simp [(show 1 - k ≠ 0 by linarith only [hk_lt])]
    have hb_rat : b / (1 / 10 + b) = R := by rw [rfl_b]; field_simp [(show 1 - R ≠ 0 by linarith only [hR_hi])]; ring
    have hrhoZ : (1 / (1 - 1 / 10)) * (b / (1 / 10 + b)) * (1 + kap) ^ 2 - 1 = v := by
      rw [hb_rat, h1kap, rfl_R]; field_simp [(show 1 - k ≠ 0 by linarith only [hk_lt])]; ring
    have hS : deltaSFullMatrix alphaInv cW2 sW mZ0Sq (mPhi ^ 2) (2 * qH * gX / gZ) eps = z 0 := by
      rw [heval.1, hkap_rat, hrhoZ, show (1 / 10 : ℝ) / (1 - 1 / 10) = 1 / 9 by norm_num]
      rw [show (cW2 - sW ^ 2) * k - sW ^ 2 * (1 / 9) + sW ^ 2 * v = u by rw [rfl_k]; field_simp [hcs_sub.ne']; ring, rfl_u]
      simp only [A]; field_simp [ha_pos.ne', hc_pos.ne']
    have hT : deltaTFullMatrix alphaInv sW mZ0Sq (mPhi ^ 2) (2 * qH * gX / gZ) eps = z 1 := by
      rw [heval.2, hrhoZ, rfl_v]; field_simp [ha_pos.ne']
    obtain ⟨th, rfl_th⟩ : ∃ th : ℝ, th = Real.arccos (z 2) := ⟨_, rfl⟩
    have hth0 : 0 < th := by rw [rfl_th]; exact Real.arccos_pos.mpr hz21
    have hth1 : th < Real.pi / 2 := by rw [rfl_th]; exact Real.arccos_lt_pi_div_two.mpr hz20
    have hth_lo : -Real.pi / 2 < th := by linarith only [hth0, Real.pi_pos]
    refine ⟨u1XBrokenFullMatrixMap6 qH ![gX, mPhi, eps, th],
      ⟨![gX, mPhi, eps, th], ⟨hgX_pos, hmPhi_gt, heps_abs, hth_lo, hth1⟩, rfl⟩, ?_⟩
    funext j; fin_cases j
    · exact hS
    · exact hT
    · change Real.cos th = z 2; rw [rfl_th]; exact Real.cos_arccos (by linarith only [hz20]) (by linarith only [hz21])

private lemma u1XBrokenFullMatrixMap6_proj_mem_nhds (qH : ℝ) :
    ∃ w : Obs 3,
      (fun y : Obs 6 => ![y 0, y 1, y 2]) '' (u1XBrokenFullMatrixMap6 qH '' u1XBrokenDomain) ∈ 𝓝 w := by
  by_cases h0 : qH = 0
  · subst h0; exact u1XBroken_proj_mem_nhds_qh0
  · exact u1XBroken_proj_mem_nhds_qhNe h0

/-- Single joint physical `Obs 9` forward map for broken `U(1)_X` models:
`(α₁⁻¹, α₂⁻¹, α₃⁻¹) × (g_X, M_Φ, ε, θ_H) ↦ ![α_s, sin²θ_W, α_em⁻¹, ΔS_full, ΔT_full, κ_g, κ_γ, κ_V, κ_F]`. -/
noncomputable def u1XBrokenPhysObs9Map (qH : ℝ) (p : Obs 3 × (Fin 4 → ℝ)) : Obs 9 :=
  liftToPhysObs9 (u1XBrokenFullMatrixMap6 qH) p

/-- **Broken `U(1)_X` Single Joint Physical `Obs 9` Parameter Count (`paramsOn = 6`, `predictionsOn = 3`):**
holds for EVERY `q_H : ℝ` (including `q_H = 0`), strictly exceeding `SM_3`'s `paramsOn = 3`. -/
theorem u1XBrokenPhysObs9Map_paramsOn (qH : ℝ) :
    paramsOn (u1XBrokenPhysObs9Map qH) (posCube3 ×ˢ u1XBrokenDomain) = 6 ∧
    predictionsOn (u1XBrokenPhysObs9Map qH) (posCube3 ×ˢ u1XBrokenDomain) = 3 := by
  have hconv := paramsOn_physObs9_eq_of_inv36 (fInv := Prod.fst)
    (fEW := fun p => u1XBrokenFullMatrixMap6 qH p.2) (D := posCube3 ×ˢ u1XBrokenDomain) (fun p hp => hp.1)
  obtain ⟨w, hw⟩ := u1XBrokenFullMatrixMap6_proj_mem_nhds qH
  have hπ : Differentiable ℝ (fun y : Obs 6 => (![y 0, y 1, y 2] : Obs 3)) := by
    rw [differentiable_pi]; intro i; fin_cases i <;> exact differentiable_apply _
  have hup := (u1XBrokenFullMatrixMap6_forall_paramsOn_and_decoupling qH).1.le
  have h9 := paramsOn_liftToObs9_eq hup hπ hw
  exact ⟨hconv.1.trans h9.1, hconv.2.trans h9.2⟩

end EverythingIsALie.Occam.Unified360V2
