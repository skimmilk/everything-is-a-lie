/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Symmetries.ColemanMandulaScattering.TensorCharges
import SymmetryPhysics.Spacetime.Symmetries.ColemanMandulaAlgebra

/-!
# S-Matrix Operator Intertwining, 5D Charge Classification, and Sharp Loophole Counterexamples

Completes the **kinematic 2 → 2 elastic scattering rigidity step** of Coleman–Mandula and states
it together with the algebraic last step in `ColemanMandulaAlgebra.lean` (as throughout this
directory, this formalizes the kinematic rigidity and algebraic direct-sum steps separately rather
than the full analytic S-matrix axioms and cluster decomposition of the complete Coleman–Mandula
theorem).

1. **S-Matrix Intertwining (`smatrix_commuting_poly_charge_affine`):** Any polynomial charge
   intertwining a 2 → 2 elastic amplitude `T : Momentum → Momentum → Momentum → Momentum → ℂ`
   nonvanishing on an open boosted scattering-angle neighborhood is uniquely affine on `MassShell m`.
2. **Exact 5D Space of Conserved Polynomial Charges (`conservedPolyChargesEquiv`,
   `finrank_conservedPolyCharges`):** `ConservedPolyCharges m k U ≃ₗ[ℝ] ℝ × Momentum` (dimension 5:
   1 scalar internal charge + 4 components of 4-momentum).
3. **Combined Summary with `ColemanMandulaAlgebra.lean` (`kinematic_algebraic_coleman_mandula_bridge`):**
   States S-matrix polynomial charge rigidity on `MassShell m` (`m > 0`) alongside the independent
   Lie-algebraic direct-sum theorem `direct_sum_of_lorentz_invariant_massive` at
   `massiveRep m ∈ MassShell m` (the two halves share only the mass parameter `m > 0`).
4. **Four Sharp Sanity Checks and Counterexamples:**
   - Positive check: every `affinePoly a b` is conserved everywhere and intertwines the nontrivial
     s-wave amplitude `swaveAmplitude`.
   - `1 + 1`D loophole: elastic kinematics forces `{p₁', p₂'} = {p₁, p₂}`, so every function
     (including non-affine `p₁³` and `p₀²`) is conserved in `1 + 1`D.
   - Forward/backward loophole: on `{±e₃}`, every function (including non-affine `p₃²`) is
     conserved for all boosts and intertwines the nonzero forward-scattering amplitude.
   - Fixed unboosted CM-frame loophole: at fixed total 3-momentum `P⃗ = 0` (`A = 1`), the
     non-affine quadratic charge `p₀²` is conserved at all CM energies `k > 0` and all angles
     `u ∈ S²`, proving that varying incoming momenta across Lorentz frames is strictly necessary.
-/

namespace SymmetryPhysics.Spacetime.Symmetries.ColemanMandulaScattering

open SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open MvPolynomial

noncomputable section

/-! ### Section 1: S-Matrix Operator Intertwining Bridge -/

/-- **S-Matrix Intertwining Rigidity (Fixed CM Momentum):** If a 2 → 2 elastic scattering amplitude
`T` is nonzero on boosted CM configurations over a nonempty open `U ⊆ S²` at `k > 0` (`m > 0`) and
intertwines an additive polynomial charge `P`, then `P` agrees uniquely on `MassShell m` with an
affine function `a + minkDot b p`. -/
theorem smatrix_commuting_poly_charge_affine_fixed_k {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    {U : Set UnitSphere2} (hU : IsOpen U) (hne : U.Nonempty)
    (T : Momentum → Momentum → Momentum → Momentum → ℂ)
    (hT_open : ∀ (A : SL2C), ∀ u ∈ U,
      T (sl2Act A (cmIn₁ m k)) (sl2Act A (cmIn₂ m k))
        (sl2Act A (cmOut₁ m k u.1)) (sl2Act A (cmOut₂ m k u.1)) ≠ 0)
    (P : MvPolynomial (Fin 4) ℝ)
    (hT_comm : ∀ p₁ p₂ p₁' p₂' : Momentum,
      p₁ ∈ MassShell m → p₂ ∈ MassShell m → p₁' ∈ MassShell m → p₂' ∈ MassShell m →
      p₁ + p₂ = p₁' + p₂' →
      ((MvPolynomial.eval p₁ P + MvPolynomial.eval p₂ P -
        MvPolynomial.eval p₁' P - MvPolynomial.eval p₂' P : ℝ) : ℂ) * T p₁ p₂ p₁' p₂' = 0) :
    ∃! ab : ℝ × Momentum, ∀ p ∈ MassShell m, MvPolynomial.eval p P = ab.1 + minkDot ab.2 p := by
  have hcons : ∀ (A : SL2C), ∀ u ∈ U,
      MvPolynomial.eval (sl2Act A (cmIn₁ m k)) P + MvPolynomial.eval (sl2Act A (cmIn₂ m k)) P =
      MvPolynomial.eval (sl2Act A (cmOut₁ m k u.1)) P + MvPolynomial.eval (sl2Act A (cmOut₂ m k u.1)) P := by
    intro A u hu
    obtain ⟨h1, h2, h3, h4⟩ := boosted_cmPair_onShell A hm k u.2
    have hmul := hT_comm _ _ _ _ h1 h2 h3 h4 (boosted_cmPair_momentum_conserved A m k u.1)
    have hzeroC := (mul_eq_zero.mp hmul).resolve_right (hT_open A u hu)
    have hzeroR : MvPolynomial.eval (sl2Act A (cmIn₁ m k)) P +
        MvPolynomial.eval (sl2Act A (cmIn₂ m k)) P -
        MvPolynomial.eval (sl2Act A (cmOut₁ m k u.1)) P -
        MvPolynomial.eval (sl2Act A (cmOut₂ m k u.1)) P = 0 :=
      Complex.ofReal_eq_zero.mp hzeroC
    linarith
  obtain ⟨a, b, hab⟩ := poly_charge_2to2_rigidity_fixed_k hm hk hU hne P hcons
  refine ⟨(a, b), hab, fun ⟨a', b'⟩ hab' => ?_⟩
  have huniq := affine_on_massShell_unique hm (a₁ := a') (a₂ := a) (b₁ := b') (b₂ := b)
    fun p hp => (hab' p hp).symm.trans (hab p hp)
  exact Prod.ext huniq.1 huniq.2

/-- **S-Matrix Intertwining Rigidity (Open Energy Interval):** Any additive polynomial charge `P`
intertwining a 2 → 2 elastic amplitude `T` nonvanishing on boosted CM pairs over `(k₁, k₂) × U`
(`0 ≤ k₁ < k₂`, `U ⊆ S²` nonempty open) agrees uniquely on `MassShell m` (`m > 0`) with an affine
function `a + minkDot b p`. -/
theorem smatrix_commuting_poly_charge_affine {m k₁ k₂ : ℝ} (hm : 0 < m)
    (hk₁ : 0 ≤ k₁) (hk12 : k₁ < k₂)
    {U : Set UnitSphere2} (hU : IsOpen U) (hne : U.Nonempty)
    (T : Momentum → Momentum → Momentum → Momentum → ℂ)
    (hT_open : ∀ (A : SL2C), ∀ k ∈ Set.Ioo k₁ k₂, ∀ u ∈ U,
      T (sl2Act A (cmIn₁ m k)) (sl2Act A (cmIn₂ m k))
        (sl2Act A (cmOut₁ m k u.1)) (sl2Act A (cmOut₂ m k u.1)) ≠ 0)
    (P : MvPolynomial (Fin 4) ℝ)
    (hT_comm : ∀ p₁ p₂ p₁' p₂' : Momentum,
      p₁ ∈ MassShell m → p₂ ∈ MassShell m → p₁' ∈ MassShell m → p₂' ∈ MassShell m →
      p₁ + p₂ = p₁' + p₂' →
      ((MvPolynomial.eval p₁ P + MvPolynomial.eval p₂ P -
        MvPolynomial.eval p₁' P - MvPolynomial.eval p₂' P : ℝ) : ℂ) * T p₁ p₂ p₁' p₂' = 0) :
    ∃! ab : ℝ × Momentum, ∀ p ∈ MassShell m, MvPolynomial.eval p P = ab.1 + minkDot ab.2 p := by
  let k₀ : ℝ := (k₁ + k₂) / 2
  have hk₀_pos : 0 < k₀ := by dsimp [k₀]; linarith
  have hk₀_mem : k₀ ∈ Set.Ioo k₁ k₂ := ⟨by dsimp [k₀]; linarith, by dsimp [k₀]; linarith⟩
  exact smatrix_commuting_poly_charge_affine_fixed_k hm hk₀_pos hU hne T
    (fun A u hu => hT_open A k₀ hk₀_mem u hu) P hT_comm

/-! ### Section 2: Exact 5-Dimensional Space of Conserved Polynomial Charges -/

/-- The `ℝ`-subspace of mass-shell functions `MassShell m → ℝ` realized by polynomials conserved
in boosted 2 → 2 elastic scattering over `U ⊆ S²` at CM momentum `k`. -/
def ConservedPolyCharges (m k : ℝ) (U : Set UnitSphere2) : Submodule ℝ (MassShell m → ℝ) where
  carrier := { f | ∃ P : MvPolynomial (Fin 4) ℝ,
    (∀ p : MassShell m, f p = MvPolynomial.eval p.1 P) ∧
    (∀ (A : SL2C), ∀ u ∈ U,
      MvPolynomial.eval (sl2Act A (cmIn₁ m k)) P + MvPolynomial.eval (sl2Act A (cmIn₂ m k)) P =
      MvPolynomial.eval (sl2Act A (cmOut₁ m k u.1)) P + MvPolynomial.eval (sl2Act A (cmOut₂ m k u.1)) P) }
  zero_mem' := ⟨0, fun _ => by simp, fun _ _ _ => by simp⟩
  add_mem' := by
    rintro f g ⟨P, hPf, hPc⟩ ⟨Q, hQg, hQc⟩
    refine ⟨P + Q, fun p => by simp [hPf p, hQg p], fun A u hu => ?_⟩
    simp only [map_add]; linarith [hPc A u hu, hQc A u hu]
  smul_mem' := by
    rintro c f ⟨P, hPf, hPc⟩
    refine ⟨MvPolynomial.C c * P, fun p => by simp [hPf p], fun A u hu => ?_⟩
    simp only [map_mul, MvPolynomial.eval_C]; linear_combination c * hPc A u hu

/-- Canonical linear map `(a, b) ↦ (p ↦ a + b · p)` into `ConservedPolyCharges m k U`. -/
def affineToConserved (m k : ℝ) (U : Set UnitSphere2) :
    (ℝ × Momentum) →ₗ[ℝ] ConservedPolyCharges m k U where
  toFun ab :=
    ⟨fun p => ab.1 + minkDot ab.2 p.1,
     ⟨affinePoly ab.1 ab.2,
      fun p => (eval_affinePoly ab.1 ab.2 p.1).symm,
      fun A u _ => by
        simp only [eval_affinePoly]
        have hsum : minkDot ab.2 (sl2Act A (cmIn₁ m k)) + minkDot ab.2 (sl2Act A (cmIn₂ m k)) =
            minkDot ab.2 (sl2Act A (cmOut₁ m k u.1)) + minkDot ab.2 (sl2Act A (cmOut₂ m k u.1)) := by
          rw [← minkDot_add_right, ← minkDot_add_right, boosted_cmPair_momentum_conserved]
        linarith⟩⟩
  map_add' ab₁ ab₂ := Subtype.ext <| funext fun p => by
    change (ab₁.1 + ab₂.1) + minkDot (ab₁.2 + ab₂.2) p.1 =
      (ab₁.1 + minkDot ab₁.2 p.1) + (ab₂.1 + minkDot ab₂.2 p.1)
    simp only [minkDot, Pi.add_apply]; ring
  map_smul' c ab := Subtype.ext <| funext fun p => by
    change (c * ab.1) + minkDot (c • ab.2) p.1 = c * (ab.1 + minkDot ab.2 p.1)
    simp only [minkDot, Pi.smul_apply, smul_eq_mul]; ring

/-- **Linear Equivalence `ConservedPolyCharges m k U ≃ₗ[ℝ] ℝ × Momentum`:** The space of
conserved polynomial charges on `MassShell m` is canonically isomorphic to scalar internal charges
plus 4-momentum (`1 + 4 = 5` dimensions). -/
def conservedPolyChargesEquiv {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    {U : Set UnitSphere2} (hU : IsOpen U) (hne : U.Nonempty) :
    ConservedPolyCharges m k U ≃ₗ[ℝ] ℝ × Momentum :=
  (LinearEquiv.ofBijective (affineToConserved m k U)
    ⟨fun ab₁ ab₂ h => by
      have hfn : ∀ p ∈ MassShell m, ab₁.1 + minkDot ab₁.2 p = ab₂.1 + minkDot ab₂.2 p :=
        fun p hp => congr_fun (congr_arg Subtype.val h) ⟨p, hp⟩
      obtain ⟨ha, hb⟩ := affine_on_massShell_unique hm hfn
      exact Prod.ext ha hb,
     fun ⟨f, P, hPf, hPc⟩ => by
      obtain ⟨a, b, hab⟩ := poly_charge_2to2_rigidity_fixed_k hm hk hU hne P hPc
      refine ⟨(a, b), Subtype.ext <| funext fun p => ?_⟩
      change a + minkDot b p.1 = f p
      rw [hPf p, hab p.1 p.2]⟩).symm

/-- Exact dimension `dim_ℝ (ConservedPolyCharges m k U) = 5` (`1` scalar + `4` translations). -/
theorem finrank_conservedPolyCharges {m k : ℝ} (hm : 0 < m) (hk : 0 < k)
    {U : Set UnitSphere2} (hU : IsOpen U) (hne : U.Nonempty) :
    Module.finrank ℝ (ConservedPolyCharges m k U) = 5 := by
  rw [(conservedPolyChargesEquiv hm hk hU hne).finrank_eq, Module.finrank_prod,
    Module.finrank_self, Module.finrank_fin_fun]

/-! ### Section 3: Combined Summary with `ColemanMandulaAlgebra.lean` -/

/-- **Combined Kinematic and Algebraic Coleman–Mandula Summary:**
States together, at the same mass `m > 0` (`massiveRep m ∈ MassShell m`):
1. On the kinematic 2 → 2 elastic scattering side, every additive polynomial momentum charge `P`
   intertwining a nontrivial elastic scattering amplitude `T` on `MassShell m` (`m > 0`) decomposes
   uniquely as `a + minkDot b p` (scalar internal charge + 4-momentum; no degree `≥ 2` charges).
2. Independently on the Lie-algebraic side (`ColemanMandulaAlgebra.lean`), any Lorentz-commuting,
   translation-normalizing internal subalgebra `G_int` disjoint from `ι_P.range` that preserves
   `massiveRep m` has vanishing dilatation character and splits off as a Lie-algebra direct product
   `(PoincareAlg × G_int) ≃ₗ⁅ℝ⁆ ↥(ι_P.range ⊔ G_int)`. -/
theorem kinematic_algebraic_coleman_mandula_bridge {m k₁ k₂ : ℝ} (hm : 0 < m)
    (hk₁ : 0 ≤ k₁) (hk12 : k₁ < k₂)
    {U : Set UnitSphere2} (hU : IsOpen U) (hne : U.Nonempty)
    (T : Momentum → Momentum → Momentum → Momentum → ℂ)
    (hT_open : ∀ (A : SL2C), ∀ k ∈ Set.Ioo k₁ k₂, ∀ u ∈ U,
      T (sl2Act A (cmIn₁ m k)) (sl2Act A (cmIn₂ m k))
        (sl2Act A (cmOut₁ m k u.1)) (sl2Act A (cmOut₂ m k u.1)) ≠ 0)
    {G : Type*} [LieRing G] [LieAlgebra ℝ G]
    (ι_P : PoincareAlg →ₗ⁅ℝ⁆ G) (hι : Function.Injective ι_P) (G_int : LieSubalgebra ℝ G)
    (hLorentz : ∀ X ∈ G_int, ∀ L : LorentzAlg, ⁅X, ι_P (lorentzToPoincare L)⁆ = 0)
    (hTrans : ∀ X ∈ G_int, ∀ p ∈ translationIdeal, ∃ q ∈ translationIdeal, ⁅X, ι_P p⁆ = ι_P q)
    (hmass : ∀ X ∈ G_int, ∃ w : Momentum,
      ⁅X, ι_P (vecToPoincare (massiveRep m))⁆ = ι_P (vecToPoincare w) ∧
      minkDot w (massiveRep m) = 0)
    (hdisj : ι_P.range ⊓ G_int = ⊥) :
    (∀ P : MvPolynomial (Fin 4) ℝ,
      (∀ p₁ p₂ p₁' p₂' : Momentum,
        p₁ ∈ MassShell m → p₂ ∈ MassShell m → p₁' ∈ MassShell m → p₂' ∈ MassShell m →
        p₁ + p₂ = p₁' + p₂' →
        ((MvPolynomial.eval p₁ P + MvPolynomial.eval p₂ P -
          MvPolynomial.eval p₁' P - MvPolynomial.eval p₂' P : ℝ) : ℂ) * T p₁ p₂ p₁' p₂' = 0) →
      ∃! ab : ℝ × Momentum, ∀ p ∈ MassShell m, MvPolynomial.eval p P = ab.1 + minkDot ab.2 p) ∧
    (∀ X : G_int, internalDilChar ι_P hι G_int hLorentz hTrans X = 0) ∧
    (∀ X ∈ G_int, ∀ Y : PoincareAlg, ⁅X, ι_P Y⁆ = 0) ∧
    Nonempty ((PoincareAlg × G_int) ≃ₗ⁅ℝ⁆ ↥(ι_P.range ⊔ G_int)) := by
  have hp_ne : minkNormSq (massiveRep m) ≠ 0 := by
    rw [(massiveRep_mem_massShell hm).2]; exact pow_ne_zero 2 hm.ne'
  obtain ⟨hdil, hcomm, heq⟩ :=
    direct_sum_of_lorentz_invariant_massive ι_P hι G_int hLorentz hTrans
      (massiveRep m) hp_ne hmass hdisj
  exact ⟨fun P hP => smatrix_commuting_poly_charge_affine hm hk₁ hk12 hU hne T hT_open P hP,
    hdil, hcomm, heq⟩

/-! ### Section 4: Four Sharp Sanity Checks and Loophole Counterexamples -/

/-- **Sanity Check (a) — Positive Witness:** Every affine function `a + b · p` is conserved for
ALL 4-momentum-conserving 2 → 2 scattering pairs (and all boosted CM angles/energies). -/
theorem affine_charge_conserved_all_angles (a : ℝ) (b : Momentum) :
    (∀ p₁ p₂ p₁' p₂' : Momentum, p₁ + p₂ = p₁' + p₂' →
      MvPolynomial.eval p₁ (affinePoly a b) + MvPolynomial.eval p₂ (affinePoly a b) =
      MvPolynomial.eval p₁' (affinePoly a b) + MvPolynomial.eval p₂' (affinePoly a b)) ∧
    (∀ (A : SL2C) (m k : ℝ) (u : Fin 3 → ℝ),
      MvPolynomial.eval (sl2Act A (cmIn₁ m k)) (affinePoly a b) +
        MvPolynomial.eval (sl2Act A (cmIn₂ m k)) (affinePoly a b) =
      MvPolynomial.eval (sl2Act A (cmOut₁ m k u)) (affinePoly a b) +
        MvPolynomial.eval (sl2Act A (cmOut₂ m k u)) (affinePoly a b)) := by
  have h1 : ∀ p₁ p₂ p₁' p₂' : Momentum, p₁ + p₂ = p₁' + p₂' →
      MvPolynomial.eval p₁ (affinePoly a b) + MvPolynomial.eval p₂ (affinePoly a b) =
      MvPolynomial.eval p₁' (affinePoly a b) + MvPolynomial.eval p₂' (affinePoly a b) := by
    intro p₁ p₂ p₁' p₂' hmom
    simp only [eval_affinePoly]
    have hdot : minkDot b p₁ + minkDot b p₂ = minkDot b p₁' + minkDot b p₂' := by
      rw [← minkDot_add_right, ← minkDot_add_right, hmom]
    linarith
  exact ⟨h1, fun A m k u => h1 _ _ _ _ (boosted_cmPair_momentum_conserved A m k u)⟩

/-- Nontrivial constant (s-wave) 2 → 2 scattering amplitude witnessing non-vacuity of `hT_open`
and `hT_comm` for every affine charge `affinePoly a b`. -/
def swaveAmplitude : Momentum → Momentum → Momentum → Momentum → ℂ := fun _ _ _ _ => 1

theorem swaveAmplitude_witness (a : ℝ) (b : Momentum) :
    (∀ p₁ p₂ p₁' p₂' : Momentum, swaveAmplitude p₁ p₂ p₁' p₂' ≠ 0) ∧
    (∀ p₁ p₂ p₁' p₂' : Momentum, p₁ + p₂ = p₁' + p₂' →
      ((MvPolynomial.eval p₁ (affinePoly a b) + MvPolynomial.eval p₂ (affinePoly a b) -
        MvPolynomial.eval p₁' (affinePoly a b) - MvPolynomial.eval p₂' (affinePoly a b) : ℝ) : ℂ) *
        swaveAmplitude p₁ p₂ p₁' p₂' = 0) := by
  refine ⟨fun _ _ _ _ => one_ne_zero, fun p₁ p₂ p₁' p₂' hmom => ?_⟩
  have h := (affine_charge_conserved_all_angles a b).1 p₁ p₂ p₁' p₂' hmom
  have hsub : MvPolynomial.eval p₁ (affinePoly a b) + MvPolynomial.eval p₂ (affinePoly a b) -
      MvPolynomial.eval p₁' (affinePoly a b) - MvPolynomial.eval p₂' (affinePoly a b) = 0 := by
    linarith
  simp [swaveAmplitude, hsub]

/-- `1 + 1`-dimensional momentum `(E, p)` and its mass shell `E > 0, E² - p² = m²`. -/
abbrev Momentum2D := Fin 2 → ℝ

def minkNormSq2D (p : Momentum2D) : ℝ := p 0 ^ 2 - p 1 ^ 2

def MassShell2D (m : ℝ) : Set Momentum2D := { p | 0 < p 0 ∧ minkNormSq2D p = m ^ 2 }

/-- **Sanity Check (b) — `1 + 1`D Integrability Loophole:** In `1 + 1` dimensions (`m > 0`),
elastic 2 → 2 kinematics forces `{p₁', p₂'} = {p₁, p₂}` (zero continuous scattering angles). -/
theorem elastic2D_set_equality {m : ℝ} (hm : 0 < m) {p₁ p₂ p₁' p₂' : Momentum2D}
    (h1 : p₁ ∈ MassShell2D m) (h2 : p₂ ∈ MassShell2D m)
    (h1' : p₁' ∈ MassShell2D m) (h2' : p₂' ∈ MassShell2D m)
    (hmom : p₁ + p₂ = p₁' + p₂') :
    (p₁' = p₁ ∧ p₂' = p₂) ∨ (p₁' = p₂ ∧ p₂' = p₁) := by
  have lc_pos : ∀ {q : Momentum2D}, q ∈ MassShell2D m → 0 < q 0 + q 1 ∧ 0 < q 0 - q 1 := by
    intro q hq
    have hsq : q 0 ^ 2 - q 1 ^ 2 = m ^ 2 := hq.2
    have hm2 : 0 < m ^ 2 := sq_pos_of_pos hm
    constructor
    · nlinarith [hq.1, sq_nonneg (q 0 + q 1)]
    · nlinarith [hq.1, sq_nonneg (q 0 - q 1)]
  set u₁ := p₁ 0 + p₁ 1; set u₂ := p₂ 0 + p₂ 1
  set u₁' := p₁' 0 + p₁' 1; set u₂' := p₂' 0 + p₂' 1
  have hu₁ : 0 < u₁ := (lc_pos h1).1
  have hu₂ : 0 < u₂ := (lc_pos h2).1
  have hu₁' : 0 < u₁' := (lc_pos h1').1
  have hu₂' : 0 < u₂' := (lc_pos h2').1
  have hE : p₁ 0 + p₂ 0 = p₁' 0 + p₂' 0 := congr_fun hmom 0
  have hX : p₁ 1 + p₂ 1 = p₁' 1 + p₂' 1 := congr_fun hmom 1
  have hsum_u : u₁ + u₂ = u₁' + u₂' := by dsimp [u₁, u₂, u₁', u₂']; linarith
  have hsum_v : (p₁ 0 - p₁ 1) + (p₂ 0 - p₂ 1) = (p₁' 0 - p₁' 1) + (p₂' 0 - p₂' 1) := by linarith
  have hv_id : ∀ {q : Momentum2D}, q ∈ MassShell2D m → (q 0 + q 1) * (q 0 - q 1) = m ^ 2 :=
    fun hq => by have hq' : _ ^ 2 - _ ^ 2 = m ^ 2 := hq.2; linear_combination hq'
  have hv₁ : u₁ * (p₁ 0 - p₁ 1) = m ^ 2 := hv_id h1
  have hv₂ : u₂ * (p₂ 0 - p₂ 1) = m ^ 2 := hv_id h2
  have hv₁' : u₁' * (p₁' 0 - p₁' 1) = m ^ 2 := hv_id h1'
  have hv₂' : u₂' * (p₂' 0 - p₂' 1) = m ^ 2 := hv_id h2'
  have hprod_eq : u₁ * u₂ = u₁' * u₂' := by
    have hmul : m ^ 2 * (u₁ + u₂) * (u₁' * u₂') = m ^ 2 * (u₁' + u₂') * (u₁ * u₂) := by
      have h1_eq : u₁ * u₂ * ((p₁ 0 - p₁ 1) + (p₂ 0 - p₂ 1)) = m ^ 2 * (u₁ + u₂) := by
        linear_combination u₂ * hv₁ + u₁ * hv₂
      have h2_eq : u₁' * u₂' * ((p₁' 0 - p₁' 1) + (p₂' 0 - p₂' 1)) = m ^ 2 * (u₁' + u₂') := by
        linear_combination u₂' * hv₁' + u₁' * hv₂'
      rw [hsum_v] at h1_eq
      linear_combination (u₁' * u₂') * h1_eq.symm - (u₁ * u₂) * h2_eq.symm
    have hpos : 0 < m ^ 2 * (u₁ + u₂) := by positivity
    rw [← hsum_u] at hmul
    nlinarith
  have hquad : (u₁' - u₁) * (u₁' - u₂) = 0 := by nlinarith [hsum_u, hprod_eq]
  have eq_of_u : ∀ {q r : Momentum2D}, q ∈ MassShell2D m → r ∈ MassShell2D m →
      q 0 + q 1 = r 0 + r 1 → q = r := by
    intro q r hq hr huq
    have hq_pos : 0 < q 0 + q 1 := (lc_pos hq).1
    have hdiff : (q 0 + q 1) * ((q 0 - q 1) - (r 0 - r 1)) = 0 := by
      have h1' : (q 0 + q 1) * (q 0 - q 1) = m ^ 2 := hv_id hq
      have h2' : (q 0 + q 1) * (r 0 - r 1) = m ^ 2 := by rw [huq]; exact hv_id hr
      linarith
    have hv_eq : q 0 - q 1 = r 0 - r 1 := by
      linarith [(mul_eq_zero.mp hdiff).resolve_left hq_pos.ne']
    ext i; fin_cases i <;> (dsimp; linarith)
  rcases mul_eq_zero.mp hquad with h | h
  · left
    have hu1 : u₁' = u₁ := by linarith
    have hu2 : u₂' = u₂ := by linarith
    exact ⟨eq_of_u h1' h1 hu1, eq_of_u h2' h2 hu2⟩
  · right
    have hu1 : u₁' = u₂ := by linarith
    have hu2 : u₂' = u₁ := by linarith
    exact ⟨eq_of_u h1' h2 hu1, eq_of_u h2' h1 hu2⟩

/-- In `1 + 1`D (`m > 0`), EVERY function `Q : Momentum2D → ℝ` (including non-affine higher-degree
polynomials such as `p ↦ p 1 ^ 3` and `p ↦ p 0 ^ 2`) is conserved in all 2 → 2 elastic scattering. -/
theorem elastic2D_every_function_conserved {m : ℝ} (hm : 0 < m) (Q : Momentum2D → ℝ)
    {p₁ p₂ p₁' p₂' : Momentum2D}
    (h1 : p₁ ∈ MassShell2D m) (h2 : p₂ ∈ MassShell2D m)
    (h1' : p₁' ∈ MassShell2D m) (h2' : p₂' ∈ MassShell2D m)
    (hmom : p₁ + p₂ = p₁' + p₂') :
    Q p₁ + Q p₂ = Q p₁' + Q p₂' := by
  rcases elastic2D_set_equality hm h1 h2 h1' h2' hmom with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · ring

/-- Non-affine witnesses in `1 + 1`D: neither `p ↦ p 1 ^ 3` nor `p ↦ p 0 ^ 2` agrees with any
affine function on `MassShell2D m` (`m > 0`), even though both are conserved in all `1 + 1`D
elastic 2 → 2 scattering. -/
theorem elastic2D_nonaffine_higher_charges {m : ℝ} (hm : 0 < m) :
    (¬ ∃ (a b₀ b₁ : ℝ), ∀ p ∈ MassShell2D m, p 1 ^ 3 = a + b₀ * p 0 - b₁ * p 1) ∧
    (¬ ∃ (a b₀ b₁ : ℝ), ∀ p ∈ MassShell2D m, p 0 ^ 2 = a + b₀ * p 0 - b₁ * p 1) := by
  have hmem (x : ℝ) : (![Real.sqrt (m ^ 2 + x ^ 2), x] : Momentum2D) ∈ MassShell2D m :=
    ⟨Real.sqrt_pos.mpr (by positivity), by
      simp [minkNormSq2D, Real.sq_sqrt (by positivity : 0 ≤ m ^ 2 + x ^ 2)]⟩
  constructor
  · rintro ⟨a, b₀, b₁, h⟩
    have h1p := h _ (hmem 1); have h1m := h _ (hmem (-1))
    have h2p := h _ (hmem 2); have h2m := h _ (hmem (-2))
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq] at h1p h1m h2p h2m
    linarith
  · rintro ⟨a, b₀, b₁, h⟩
    have h0 := h _ (hmem 0); have h1p := h _ (hmem 1); have h1m := h _ (hmem (-1))
    have h2p := h _ (hmem 2); have h2m := h _ (hmem (-2))
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, neg_sq, zero_pow (by norm_num : 2 ≠ 0),
      add_zero, mul_zero, sub_zero] at h0 h1p h1m h2p h2m
    have hE0 : Real.sqrt (m ^ 2) = m := Real.sqrt_sq hm.le
    rw [hE0] at h0
    set E₁ := Real.sqrt (m ^ 2 + 1 ^ 2)
    set E₂ := Real.sqrt (m ^ 2 + 2 ^ 2)
    have hE1_sq : E₁ ^ 2 = m ^ 2 + 1 := by dsimp [E₁]; rw [Real.sq_sqrt (by positivity)]; ring
    have hE2_sq : E₂ ^ 2 = m ^ 2 + 4 := by dsimp [E₂]; rw [Real.sq_sqrt (by positivity)]; ring
    have hE1_gt : m < E₁ := by
      have : m ^ 2 < E₁ ^ 2 := by linarith
      nlinarith [Real.sqrt_pos.mpr (by positivity : 0 < m ^ 2 + 1 ^ 2), sq_nonneg (E₁ - m)]
    have hE2_gt : E₁ < E₂ := by
      have : E₁ ^ 2 < E₂ ^ 2 := by linarith
      nlinarith [Real.sqrt_pos.mpr (by positivity : 0 < m ^ 2 + 2 ^ 2), sq_nonneg (E₂ - E₁)]
    have hlin1 : E₁ ^ 2 - m ^ 2 = b₀ * (E₁ - m) := by linarith
    have hlin2 : E₂ ^ 2 - E₁ ^ 2 = b₀ * (E₂ - E₁) := by linarith
    have hb1 : b₀ = E₁ + m := by
      have hfac : (E₁ - m) * (E₁ + m - b₀) = 0 := by nlinarith [hlin1]
      linarith [(mul_eq_zero.mp hfac).resolve_left (by linarith)]
    have hb2 : b₀ = E₂ + E₁ := by
      have hfac : (E₂ - E₁) * (E₂ + E₁ - b₀) = 0 := by nlinarith [hlin2]
      linarith [(mul_eq_zero.mp hfac).resolve_left (by linarith)]
    linarith

/-- **Sanity Check (c) — Forward/Backward Scattering Loophole:** When scattering is restricted to
forward/backward directions `u ∈ {e3Dir, -e3Dir}`, EVERY function (in particular the non-affine
quadratic polynomial `p ↦ p 3 ^ 2`) is conserved for all boosts `A ∈ SL(2, ℂ)`, and intertwines
the nonzero forward-scattering amplitude `forwardAmplitude`. -/
def forwardAmplitude : Momentum → Momentum → Momentum → Momentum → ℂ :=
  fun p₁ p₂ p₁' p₂' => if p₁' = p₁ ∧ p₂' = p₂ then 1 else 0

theorem forwardBackward_every_function_conserved (Q : Momentum → ℝ) (A : SL2C) (m k : ℝ)
    {u : Fin 3 → ℝ} (hu : u = e3Dir ∨ u = -e3Dir) :
    Q (sl2Act A (cmIn₁ m k)) + Q (sl2Act A (cmIn₂ m k)) =
      Q (sl2Act A (cmOut₁ m k u)) + Q (sl2Act A (cmOut₂ m k u)) := by
  rcases hu with rfl | rfl
  · rfl
  · simp only [cmOut₁, cmOut₂, cmIn₁, cmIn₂, neg_neg]; ring

theorem p3Sq_not_affine_on_massShell {m : ℝ} (hm : 0 < m) :
    ¬ ∃ (a : ℝ) (b : Momentum), ∀ p ∈ MassShell m, p 3 ^ 2 = a + minkDot b p := by
  rintro ⟨a, b, h⟩
  have h0 := h (massiveRep m) (massiveRep_mem_massShell hm)
  have h1p := h (cmMomentum m 1 e1Dir) (cmMomentum_onShell hm 1 e1Dir_mem_unitSphere2)
  have h1m := h (cmMomentum m 1 (-e1Dir)) (cmMomentum_onShell hm 1 (neg_mem_unitSphere2 e1Dir_mem_unitSphere2))
  have h3p := h (cmMomentum m 1 e3Dir) (cmMomentum_onShell hm 1 e3Dir_mem_unitSphere2)
  have h3m := h (cmMomentum m 1 (-e3Dir)) (cmMomentum_onShell hm 1 (neg_mem_unitSphere2 e3Dir_mem_unitSphere2))
  simp only [massiveRep, cmMomentum, e1Dir, e3Dir, minkDot,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Pi.neg_apply, mul_one, mul_zero, mul_neg, neg_zero, sub_zero, sub_neg_eq_add,
    zero_pow (by norm_num : 2 ≠ 0), one_pow, neg_sq] at h0 h1p h1m h3p h3m
  linarith

theorem forwardAmplitude_intertwines_p3Sq (m k : ℝ) :
    forwardAmplitude (cmIn₁ m k) (cmIn₂ m k) (cmOut₁ m k e3Dir) (cmOut₂ m k e3Dir) ≠ 0 ∧
    ∀ p₁ p₂ p₁' p₂' : Momentum,
      ((p₁ 3 ^ 2 + p₂ 3 ^ 2 - p₁' 3 ^ 2 - p₂' 3 ^ 2 : ℝ) : ℂ) *
        forwardAmplitude p₁ p₂ p₁' p₂' = 0 := by
  refine ⟨by simp [forwardAmplitude, cmIn₁, cmIn₂, cmOut₁, cmOut₂], fun p₁ p₂ p₁' p₂' => ?_⟩
  unfold forwardAmplitude
  split_ifs with h
  · rcases h with ⟨rfl, rfl⟩; simp
  · simp

/-- **Sanity Check (d) — Fixed Unboosted CM-Frame Loophole:** At fixed total 3-momentum `P⃗ = 0`
(unboosted CM frame `A = 1`), the non-affine quadratic charge `Q(p) = p 0 ^ 2` is conserved across
ALL CM momenta `k` and ALL scattering angles `u ∈ S²`, proving why varying boosted incoming pairs
`(sl2Act A p₁, sl2Act A p₂)` is strictly necessary! -/
theorem fixedCM_energySq_conserved_all_angles_all_energies (m k : ℝ) (u : Fin 3 → ℝ) :
    (cmIn₁ m k 0) ^ 2 + (cmIn₂ m k 0) ^ 2 =
      (cmOut₁ m k u 0) ^ 2 + (cmOut₂ m k u 0) ^ 2 := by
  simp [cmIn₁, cmIn₂, cmOut₁, cmOut₂, cmMomentum]

theorem p0Sq_not_affine_on_massShell {m : ℝ} (hm : 0 < m) :
    ¬ ∃ (a : ℝ) (b : Momentum), ∀ p ∈ MassShell m, p 0 ^ 2 = a + minkDot b p := by
  rintro ⟨a, b, h⟩
  apply (elastic2D_nonaffine_higher_charges hm).2
  refine ⟨a, b 0, b 1, fun p hp => ?_⟩
  have hp4 : (![p 0, p 1, 0, 0] : Momentum) ∈ MassShell m :=
    ⟨hp.1, by rw [minkNormSq_eq]; simpa [minkNormSq2D] using hp.2⟩
  have h4 := h ![p 0, p 1, 0, 0] hp4
  simp only [minkDot, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    mul_zero, sub_zero] at h4
  linarith

end

end SymmetryPhysics.Spacetime.Symmetries.ColemanMandulaScattering
