/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D.FreeScalarEqualTimeWitness

/-!
# Haag's Theorem Part 1: Vacuum Coincidence & All-`n` Equal-Time Wightman Equality

Proves the first core step of 4D Haag's theorem (Streater–Wightman Chapter 4) for theories
admitting sharp-time (`t = 0`) scalar fields (`EqualTimeScalarField4D`):

1. **Equal-Time Unitary Equivalence (`EqualTimeUnitaryEquiv`):**
   Packages a unitary isomorphism `V : H₁ ≃ₗᵢ[ℂ] H₂` mapping `F₁.domain` into `F₂.domain` and
   intertwining both the sharp-time (`t = 0`) fields `φ₀` and the 3D Euclidean unitaries
   `E(3) = SU(2) ⋉ ℝ³ ↪ PoincareCover`. Note that intertwining of 3D spatial translations /
   `E(3)` unitaries is taken as an explicit hypothesis (rather than derived from irreducibility
   of the canonical pair `(φ, π)` at `t = 0`).
2. **Vacuum Coincidence (`haag_vacuum_coincidence_of_spatial_trans`, `haag_vacuum_coincidence`):**
   Using ONLY `ℝ³`-spatial-translation intertwining and `HasUniqueSpatialTranslationVacuum F₂`
   (uniqueness of `F₂.Ω` up to scalar multiple under `ℝ³`-translations — proved for
   `freeScalarStandardWightmanField hm` in `EqualTimeField4D.lean`), proves
   `∃ c : ℂ, ‖c‖ = 1 ∧ V F₁.Ω = c • F₂.Ω`.
3. **All-`n` Equal-Time Wightman Equality (`haag_equalTime_wightman_eq`):**
   Inductively intertwines every `n`-fold equal-time word `evalEqualTimeWord` up to the same phase
   `c`, yielding `equalTimeWightman E₁ n f = equalTimeWightman E₂ n f` for EVERY `n : ℕ` and every
   `f : Fin n → TestFn3D`.
4. **Free-Scalar Specialization & Non-Vacuous Witness (`haag_vacuum_and_equalTime_freeScalar`,
   `haag_vacuum_coincidence_freeScalar_witness`):**
   Discharges vacuum uniqueness automatically for `freeScalarStandardWightmanField hm` (`m > 0`)
   and verifies every hypothesis non-vacuously on `EqualTimeUnitaryEquiv.refl`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
open Complex
open scoped InnerProductSpace

noncomputable section

/-! ### Section 1: Equal-Time Unitary Equivalence Interface -/

/-- Unitary equivalence at sharp time `t = 0` between two 4D scalar `StandardWightmanField4D`
theories equipped with sharp-time fields `E₁, E₂`.
- Existence of sharp-time (`t = 0`) fields `E₁, E₂` is an explicit hypothesis (satisfied by the
  free massive scalar field, but not guaranteed for general interacting 4D theories).
- Intertwining of the 3D Euclidean unitaries `E(3) = SU(2) ⋉ ℝ³` (in particular, `ℝ³` spatial
  translations) is taken directly as a hypothesis. -/
structure EqualTimeUnitaryEquiv {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {F₁ : StandardWightmanField4D scalarSpinorRep H₁}
    {F₂ : StandardWightmanField4D scalarSpinorRep H₂}
    (E₁ : EqualTimeScalarField4D F₁) (E₂ : EqualTimeScalarField4D F₂) where
  V : H₁ ≃ₗᵢ[ℂ] H₂
  domain_maps : ∀ {ψ : H₁}, ψ ∈ F₁.domain → V ψ ∈ F₂.domain
  intertwines_field : ∀ (f : TestFn3D) (ψ : F₁.domain),
    V (E₁.φ₀ f ψ : H₁) = (E₂.φ₀ f ⟨V (ψ : H₁), domain_maps ψ.2⟩ : H₂)
  intertwines_euclid3D : ∀ (R : SU2) (a : Fin 3 → ℝ) (ψ : H₁),
    V (F₁.U (euclid3DToPoincare R a) ψ) = F₂.U (euclid3DToPoincare R a) (V ψ)

/-- Identity equal-time unitary equivalence on any `EqualTimeScalarField4D`. -/
def EqualTimeUnitaryEquiv.refl {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {F : StandardWightmanField4D scalarSpinorRep H} (E : EqualTimeScalarField4D F) :
    EqualTimeUnitaryEquiv E E where
  V := LinearIsometryEquiv.refl ℂ H
  domain_maps hψ := hψ
  intertwines_field _ _ := rfl
  intertwines_euclid3D _ _ _ := rfl

/-! ### Section 2: Vacuum Coincidence & All-`n` Equal-Time Wightman Equality -/

/-- **Vacuum Coincidence from Spatial-Translation Intertwining Alone:**
If a unitary `V : H₁ ≃ₗᵢ[ℂ] H₂` intertwines the 3D spatial translation unitaries `U(0, a)`
(`a ∈ ℝ³`) and `F₂` has a unique `ℝ³`-translation-invariant vacuum (`HasUniqueSpatialTranslationVacuum F₂`),
then `V F₁.Ω = c • F₂.Ω` for some unit-modulus phase `c : ℂ` (`‖c‖ = 1`). -/
theorem haag_vacuum_coincidence_of_spatial_trans {d₁ d₂ : ℕ} {ρ₁ : SpinorRep d₁} {ρ₂ : SpinorRep d₂}
    {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    (F₁ : StandardWightmanField4D ρ₁ H₁) (F₂ : StandardWightmanField4D ρ₂ H₂)
    (huniq₂ : HasUniqueSpatialTranslationVacuum F₂)
    (V : H₁ ≃ₗᵢ[ℂ] H₂)
    (hspatial : ∀ (a : Fin 3 → ℝ) (ψ : H₁),
      V (F₁.U (poincareTrans (embedT0 a)) ψ) = F₂.U (poincareTrans (embedT0 a)) (V ψ)) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ V F₁.Ω = c • F₂.Ω := by
  have hinv : ∀ a : Fin 3 → ℝ, F₂.U (poincareTrans (embedT0 a)) (V F₁.Ω) = V F₁.Ω := fun a => by
    rw [← hspatial a F₁.Ω, F₁.Ω_inv]
  obtain ⟨c, hc⟩ := huniq₂ (V F₁.Ω) hinv
  have hnorm : ‖c‖ = 1 := by
    have h1 : ‖V F₁.Ω‖ = 1 := by rw [V.norm_map, F₁.Ω_norm]
    rw [hc, norm_smul, F₂.Ω_norm, mul_one] at h1
    exact h1
  exact ⟨c, hnorm, hc⟩

/-- **Vacuum Coincidence under Equal-Time Unitary Equivalence:**
Under `EqualTimeUnitaryEquiv E₁ E₂` and `HasUniqueSpatialTranslationVacuum F₂`, the interacting
vacuum `F₁.Ω` must map to `F₂.Ω` up to a phase `c` (`‖c‖ = 1`). -/
theorem haag_vacuum_coincidence {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {F₁ : StandardWightmanField4D scalarSpinorRep H₁}
    {F₂ : StandardWightmanField4D scalarSpinorRep H₂}
    {E₁ : EqualTimeScalarField4D F₁} {E₂ : EqualTimeScalarField4D F₂}
    (huniq₂ : HasUniqueSpatialTranslationVacuum F₂)
    (eqv : EqualTimeUnitaryEquiv E₁ E₂) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ eqv.V F₁.Ω = c • F₂.Ω :=
  haag_vacuum_coincidence_of_spatial_trans F₁ F₂ huniq₂ eqv.V fun a ψ =>
    eqv.intertwines_euclid3D 1 a ψ

/-- **Equal-Time Word Intertwining:** If `eqv.V F₁.Ω = c • F₂.Ω`, then `eqv.V` intertwines every
`n`-fold sharp-time field monomial `evalEqualTimeWord` up to the same scalar `c`. -/
theorem haag_equalTime_word_intertwine {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {F₁ : StandardWightmanField4D scalarSpinorRep H₁}
    {F₂ : StandardWightmanField4D scalarSpinorRep H₂}
    {E₁ : EqualTimeScalarField4D F₁} {E₂ : EqualTimeScalarField4D F₂}
    (eqv : EqualTimeUnitaryEquiv E₁ E₂) {c : ℂ} (hc : eqv.V F₁.Ω = c • F₂.Ω) :
    ∀ (n : ℕ) (f : Fin n → TestFn3D),
      eqv.V (evalEqualTimeWord E₁ n f : H₁) = c • (evalEqualTimeWord E₂ n f : H₂)
  | 0, _ => hc
  | n + 1, f => by
    have ih := haag_equalTime_word_intertwine eqv hc n (fun k => f k.succ)
    change eqv.V (E₁.φ₀ (f 0) (evalEqualTimeWord E₁ n fun k => f k.succ) : H₁) =
      c • (E₂.φ₀ (f 0) (evalEqualTimeWord E₂ n fun k => f k.succ) : H₂)
    rw [eqv.intertwines_field (f 0) (evalEqualTimeWord E₁ n fun k => f k.succ)]
    have hsub : (⟨eqv.V (evalEqualTimeWord E₁ n (fun k => f k.succ) : H₁),
        eqv.domain_maps (evalEqualTimeWord E₁ n fun k => f k.succ).2⟩ : F₂.domain) =
        c • evalEqualTimeWord E₂ n (fun k => f k.succ) := Subtype.ext ih
    rw [hsub, map_smul, Submodule.coe_smul_of_tower]

/-- **Haag's Theorem Part 1 — All-`n` Equal-Time Wightman Equality:**
Under `EqualTimeUnitaryEquiv E₁ E₂` and `HasUniqueSpatialTranslationVacuum F₂`, the equal-time
`n`-point vacuum expectation values of `E₁` and `E₂` coincide identically for EVERY `n : ℕ` and
every `f : Fin n → TestFn3D`. -/
theorem haag_equalTime_wightman_eq {H₁ H₂ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    [NormedAddCommGroup H₂] [InnerProductSpace ℂ H₂] [CompleteSpace H₂]
    {F₁ : StandardWightmanField4D scalarSpinorRep H₁}
    {F₂ : StandardWightmanField4D scalarSpinorRep H₂}
    {E₁ : EqualTimeScalarField4D F₁} {E₂ : EqualTimeScalarField4D F₂}
    (huniq₂ : HasUniqueSpatialTranslationVacuum F₂)
    (eqv : EqualTimeUnitaryEquiv E₁ E₂) :
    ∀ (n : ℕ) (f : Fin n → TestFn3D), equalTimeWightman E₁ n f = equalTimeWightman E₂ n f := by
  obtain ⟨c, hc_norm, hc_vac⟩ := haag_vacuum_coincidence huniq₂ eqv
  intro n f
  have hword := haag_equalTime_word_intertwine eqv hc_vac n f
  change ⟪F₁.Ω, (evalEqualTimeWord E₁ n f : H₁)⟫_ℂ = ⟪F₂.Ω, (evalEqualTimeWord E₂ n f : H₂)⟫_ℂ
  rw [← eqv.V.inner_map_map F₁.Ω (evalEqualTimeWord E₁ n f : H₁), hc_vac, hword,
    inner_smul_left, inner_smul_right, ← mul_assoc]
  have hcc : starRingEnd ℂ c * c = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc_norm]; norm_num
  rw [hcc, one_mul]

/-! ### Section 3: Free-Scalar Specialization & Non-Vacuous Sanity Witness -/

/-- Specialization of Part 1 to comparison against the 4D free massive Klein–Gordon field
(`m > 0`), discharging `HasUniqueSpatialTranslationVacuum` automatically. -/
theorem haag_vacuum_and_equalTime_freeScalar {m : ℝ} (hm : 0 < m) {H₁ : Type*}
    [NormedAddCommGroup H₁] [InnerProductSpace ℂ H₁] [CompleteSpace H₁]
    {F₁ : StandardWightmanField4D scalarSpinorRep H₁}
    {E₁ : EqualTimeScalarField4D F₁}
    (eqv : EqualTimeUnitaryEquiv E₁ (freeScalarEqualTimeField hm)) :
    (∃ c : ℂ, ‖c‖ = 1 ∧ eqv.V F₁.Ω = c • bosonicFockVac m) ∧
    (∀ (n : ℕ) (f : Fin n → TestFn3D),
      equalTimeWightman E₁ n f = equalTimeWightman (freeScalarEqualTimeField hm) n f) :=
  ⟨haag_vacuum_coincidence (freeScalar_unique_spatial_translation_vacuum hm) eqv,
   haag_equalTime_wightman_eq (freeScalar_unique_spatial_translation_vacuum hm) eqv⟩

/-- Non-vacuous witness instantiating Part 1 on `freeScalarEqualTimeField hm` (`m > 0`) together
with a non-vanishing equal-time 2-point function. -/
theorem haag_vacuum_coincidence_freeScalar_witness {m : ℝ} (hm : 0 < m) :
    (∃ c : ℂ, ‖c‖ = 1 ∧
      (EqualTimeUnitaryEquiv.refl (freeScalarEqualTimeField hm)).V (bosonicFockVac m) =
        c • bosonicFockVac m) ∧
    (∃ f : TestFn3D, equalTimeWightman (freeScalarEqualTimeField hm) 2 ![conjTestFn3D f, f] ≠ 0) :=
  ⟨(haag_vacuum_and_equalTime_freeScalar hm (EqualTimeUnitaryEquiv.refl _)).1,
   freeScalarEqualTimeField_nontrivial hm⟩

end
end SymmetryPhysics.Spacetime.Wightman.HaagsTheorem4D
