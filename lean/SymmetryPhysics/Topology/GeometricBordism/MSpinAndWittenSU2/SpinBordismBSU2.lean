/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.AdamsSpectralSequence
import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.AdamsE2SpinBSU2
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.MSpinOddPrimary
import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.MSpinStabilization
import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.WittenSU2StableMap

/-!
# Witten's `SU(2)` Global Anomaly Bordism Group `Ω₅^{Spin}(BSU(2)) ≅ ℤ₂`

Proves the geometric Spin bordism classification `Ω₅^{Spin}(ℍℙ^n) ≃+ ZMod 2` (`n ≥ 2`, where
`ℍℙ^n` approximates `BSU(2)` through degree `4n + 3 ≥ 11`, and `k ≥ 8, N ≥ k + 10, m ≥ 8` in
the stable range) by assembling:
1. the convergent mod-2 Adams spectral sequence (`AdamsSpectralSequence`),
2. the stem-5 Adams `E₂`-page `Ext_𝒜^{1, 6} ≃ ℤ₂` and `Ext_𝒜^{s, s+5} = 0` for `s ≠ 1`
   (`AdamsE2SpinBSU2`),
3. finite-type stable homotopy groups and geometric stabilization
   `Ω₅^{Spin}(ℍℙ^n) ≃+ π₅^s((ℍℙ^n)_+ ∧ MSpin)` (`MSpinStabilization`),
4. odd-primary torsion vanishing in `π_{k+5}((ℍℙ^n)_+ ∧ MSpin_k)` for all `k ≥ 8` and all odd
   primes `p` (`MSpinOddPrimary`), and
5. the surjective stable Witten `SU(2)` homomorphism
   `wittenStableHom : π₅^s((ℍℙ^n)_+ ∧ MSpin) →+ ZMod 2` (`WittenSU2StableMap`).

## Main Theorems

1. `pi5StableHPSmashMSpin_iso_zmod2`: `wittenStableHom n hn : π₅^s((ℍℙ^n)_+ ∧ MSpin) →+ ZMod 2`
   is bijective for every `n ≥ 1`.
2. `omega5_spin_bsu2_iso_zmod2`: `omega5SpinBSU2Hom k N m n hk hN hm hn : Ω₅^{Spin}(ℍℙ^n) →+ ZMod 2`
   is bijective for every `k ≥ 8`, `N ≥ k + 10`, `m ≥ 8`, and `n ≥ 2`.
3. `omega5SpinBSU2_witness`: concrete non-vacuous witness at `(k = 8, N = 18, m = 8, n = 2)`
   exhibiting a nonzero Spin 5-bordism class mapping to `1 ∈ ZMod 2`.
-/

noncomputable section

open Function
open SymmetryPhysics.Topology.GeometricBordism.ExactCouple
open SymmetryPhysics.Topology.GeometricBordism.TowerConvergence
open SymmetryPhysics.Topology.GeometricBordism.AdamsTowerCore
open SymmetryPhysics.Topology.GeometricBordism.AdamsTowerSpectrum
open SymmetryPhysics.Topology.GeometricBordism.AdamsSpectralSequence
open SymmetryPhysics.Topology.GeometricBordism.AdamsE2SpinBSU2
open SymmetryPhysics.Topology.GeometricBordism.StableHomotopy
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.Theta
open SymmetryPhysics.Topology.GeometricBordism.QuatProj
open SymmetryPhysics.Topology.GeometricBordism.MSpinSpec
open SymmetryPhysics.Topology.GeometricBordism.MSpinStabilization
open SymmetryPhysics.Topology.GeometricBordism.ModPTopology
open SymmetryPhysics.Topology.GeometricBordism.WittenSU2

namespace SymmetryPhysics.Topology.GeometricBordism.SpinBordismBSU2

/-! ### 1. Exact-Couple `E_∞` Subquotient Bounds from `E₂` -/

section EInftySubquotient

variable {R : Type} [CommRing R]

private def cyclesInftyToSubquot1 (C : BigradedExactCouple.{0, 0} R 0) (s t : ℤ) :
    (cyclesInfty C s t ⧸ Submodule.comap (cyclesInfty C s t).subtype (C.boundaries 1 s t)) →ₗ[R]
      C.subquot 1 s t :=
  Submodule.mapQ _ _
    (Submodule.inclusion (iInf_le (fun m => C.cycles m s t) 1))
    (fun z hz => by
      change z.1 ∈ C.boundaries 1 s t at hz
      exact hz)

private lemma cyclesInftyToSubquot1_injective (C : BigradedExactCouple.{0, 0} R 0) (s t : ℤ) :
    Injective (cyclesInftyToSubquot1 C s t) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]
  intro q hq
  refine Submodule.Quotient.induction_on _ q (fun z hz => ?_) hq
  rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
  rw [LinearMap.mem_ker] at hz
  change Submodule.Quotient.mk ⟨z.1, (iInf_le (fun m => C.cycles m s t) 1) z.2⟩ =
    (0 : C.subquot 1 s t) at hz
  rw [Submodule.Quotient.mk_eq_zero] at hz
  exact hz

private def cyclesInftyQuotToEInfty (C : BigradedExactCouple.{0, 0} R 0) (s t : ℤ) :
    (cyclesInfty C s t ⧸ Submodule.comap (cyclesInfty C s t).subtype (C.boundaries 1 s t)) →ₗ[R]
      pageEInfty C s t :=
  Submodule.factor (Submodule.comap_mono (le_iSup (fun m => C.boundaries m s t) 1))

private lemma cyclesInftyQuotToEInfty_surjective (C : BigradedExactCouple.{0, 0} R 0) (s t : ℤ) :
    Surjective (cyclesInftyQuotToEInfty C s t) :=
  Submodule.factor_surjective (Submodule.comap_mono (le_iSup (fun m => C.boundaries m s t) 1))

private lemma subsingleton_pageEInfty_of_pageE2 (C : BigradedExactCouple.{0, 0} R 0) (s t : ℤ)
    (h2 : Subsingleton (C.pageE 2 s t)) : Subsingleton (pageEInfty C s t) := by
  have hsq : Subsingleton (C.subquot 1 s t) :=
    (C.pageE_equiv_subquot 2 s t).toEquiv.subsingleton_congr.mp h2
  have hmid : Subsingleton
      (cyclesInfty C s t ⧸ Submodule.comap (cyclesInfty C s t).subtype (C.boundaries 1 s t)) :=
    (cyclesInftyToSubquot1_injective C s t).subsingleton
  exact (cyclesInftyQuotToEInfty_surjective C s t).subsingleton

private lemma finite_and_card_pageEInfty_le_pageE2 (C : BigradedExactCouple.{0, 0} R 0) (s t : ℤ)
    [Finite (C.pageE 2 s t)] :
    Finite (pageEInfty C s t) ∧ Nat.card (pageEInfty C s t) ≤ Nat.card (C.pageE 2 s t) := by
  let e := C.pageE_equiv_subquot 2 s t
  have hfin_sq : Finite (C.subquot 1 s t) := Finite.of_equiv _ e.toEquiv
  have hfin_mid : Finite
      (cyclesInfty C s t ⧸ Submodule.comap (cyclesInfty C s t).subtype (C.boundaries 1 s t)) :=
    Finite.of_injective _ (cyclesInftyToSubquot1_injective C s t)
  have hfin_inf : Finite (pageEInfty C s t) :=
    Finite.of_surjective _ (cyclesInftyQuotToEInfty_surjective C s t)
  refine ⟨hfin_inf, ?_⟩
  calc Nat.card (pageEInfty C s t)
      ≤ Nat.card (cyclesInfty C s t ⧸ Submodule.comap (cyclesInfty C s t).subtype (C.boundaries 1 s t)) :=
        Nat.card_le_card_of_surjective _ (cyclesInftyQuotToEInfty_surjective C s t)
    _ ≤ Nat.card (C.subquot 1 s t) :=
        Nat.card_le_card_of_injective _ (cyclesInftyToSubquot1_injective C s t)
    _ = Nat.card (C.pageE 2 s t) := Nat.card_congr e.symm.toEquiv

private lemma filtration_eq_succ_of_subsingleton_graded (C : BigradedExactCouple.{0, 0} R 0)
    (n : ℤ) (s : ℕ) (h : Subsingleton (filtrationGraded C n s)) :
    filtration C n (s + 1) = filtration C n s := by
  refine le_antisymm (filtration_antitone C n (Nat.le_succ s)) fun x hx => ?_
  have h0 : (Submodule.Quotient.mk ⟨x, hx⟩ : filtrationGraded C n s) = 0 := h.elim _ 0
  rw [Submodule.Quotient.mk_eq_zero] at h0
  exact h0

private def filtrationGradedEquivOfTopBot (C : BigradedExactCouple.{0, 0} R 0) (n : ℤ) (s : ℕ)
    (hTop : filtration C n s = ⊤) (hBot : filtration C n (s + 1) = ⊥) :
    C.D 0 n ≃ filtrationGraded C n s where
  toFun u := Submodule.Quotient.mk ⟨u, hTop.symm ▸ Submodule.mem_top⟩
  invFun := Quotient.lift (fun v : filtration C n s => v.1) (fun v₁ v₂ hrel => by
    have hmem : v₁ - v₂ ∈ Submodule.comap (filtration C n s).subtype (filtration C n (s + 1)) :=
      (Submodule.quotientRel_def _).mp hrel
    change v₁.1 - v₂.1 ∈ filtration C n (s + 1) at hmem
    rw [hBot, Submodule.mem_bot] at hmem
    exact sub_eq_zero.mp hmem)
  left_inv _ := rfl
  right_inv q := Submodule.Quotient.induction_on _ q fun _ => rfl

end EInftySubquotient

/-! ### 2. Stable Odd-Torsion Vanishing and Adams Collapse in Stem 5 -/

section StableStem5

private lemma stableShift_five : stableShift (5 : ℤ) = 0 := by decide
private lemma stableDeg_five : stableDeg (5 : ℤ) = 5 := by decide

private def spectrumLevelCast {E : Spectrum} {d₁ d₂ s₁ s₂ : ℕ}
    (hd : d₁ = d₂) (hs : s₁ = s₂) [Nontrivial (Fin d₁)] [Nontrivial (Fin d₂)] :
    PointedHomotopyGroup d₁ (E.space s₁) (E.base s₁) ≃+
      PointedHomotopyGroup d₂ (E.space s₂) (E.base s₂) := by
  subst hd; subst hs; exact AddEquiv.refl _

private lemma hpSmashMSpin_stable_no_odd_torsion (n : ℕ)
    (x : stableHomotopyGroup (hpSmashMSpinSpectrum n) 5) (r : ℕ) (hr : Odd r)
    (hrx : (r : ℤ) • x = 0) : x = 0 := by
  let E := hpSmashMSpinSpectrum n
  let eColim : spectrumLevelGroup E 5 8 ≃+ stableHomotopyGroup E 5 :=
    SeqColimit.equivOfEventuallyBijective (spectrumStepHom E 5) (r₀ := 8) (r := 8) le_rfl
      fun k hk => hpSmashMSpin_stepHom_bijective n 5 k (by
        change 5 + 3 ≤ stableShift (5 : ℤ) + k; rw [stableShift_five]; omega)
  let _ : Nontrivial (Fin (stableDeg (5 : ℤ) + 8)) :=
    fin_nontrivial_of_two_le (by rw [stableDeg_five]; omega)
  let _ : Nontrivial (Fin (8 + 5)) := fin_nontrivial_of_two_le (by omega)
  let eCast : spectrumLevelGroup E 5 8 ≃+
      PointedHomotopyGroup (8 + 5) (E.space 8) (E.base 8) :=
    spectrumLevelCast (E := E) (by rw [stableDeg_five]) (by rw [stableShift_five, zero_add])
  let e : stableHomotopyGroup E 5 ≃+ PointedHomotopyGroup (8 + 5) (E.space 8) (E.base 8) :=
    eColim.symm.trans eCast
  apply e.injective
  rw [map_zero]
  refine (hpSmashMSpin_no_odd_torsion_level n 8 le_rfl).2.2 (e x) r hr ?_
  rw [← map_nsmul, ← natCast_zsmul, hrx, map_zero]

/-- **Stable 5-stem classification for `(ℍℙ^n)_+ ∧ MSpin` (`1 ≤ n`):**
the canonical stable Witten `SU(2)` homomorphism
`wittenStableHom n hn : π₅^s((ℍℙ^n)_+ ∧ MSpin) →+ ZMod 2` is bijective. -/
theorem pi5StableHPSmashMSpin_iso_zmod2 (n : ℕ) (hn : 1 ≤ n) :
    Bijective (wittenStableHom n hn) := by
  let E := hpSmashMSpinSpectrum n
  have hConn : IsConnectiveSpectrum E := hpSmashMSpinSpectrum_connective n
  have hFin : IsFiniteTypeSpectrum E := isFiniteTypeSpectrum_hpSmashMSpin n
  obtain ⟨T, _, hAb, hE2, hFil, hOdd⟩ := adams_spectral_sequence_convergence E hConn hFin
  let C : BigradedExactCouple ℤ 0 := adamsExactCouple T
  have hfil_step : ∀ s : ℕ, s ≠ 1 → filtration C 5 (s + 1) = filtration C 5 s := fun s hs => by
    have hExt : Subsingleton (globalResExt (adamsCohomologyRes E hConn hFin) trivialAModule s (s + 5)) :=
      extA_hpMSpin_stem5_subsingleton_of_ne_one n hn (adamsCohomologyRes E hConn hFin) s hs
    have hE2_sub : Subsingleton (C.pageE 2 (s : ℤ) ((s + 5 : ℕ) : ℤ)) :=
      (Equiv.ofBijective _ (hE2 s (s + 5))).subsingleton_congr.mpr hExt
    have hcast : ((s + 5 : ℕ) : ℤ) = 5 + (s : ℤ) := by omega
    have hE2_sub' : Subsingleton (C.pageE 2 (s : ℤ) (5 + (s : ℤ))) := hcast ▸ hE2_sub
    have hInf_sub : Subsingleton (pageEInfty C (s : ℤ) (5 + (s : ℤ))) :=
      subsingleton_pageEInfty_of_pageE2 C (s : ℤ) (5 + (s : ℤ)) hE2_sub'
    have hGr_sub : Subsingleton (filtrationGraded C 5 s) :=
      (Equiv.ofBijective _ (hFil 5 s)).subsingleton_congr.mpr hInf_sub
    exact filtration_eq_succ_of_subsingleton_graded C 5 s hGr_sub
  have hF1 : filtration C 5 1 = ⊤ := (hfil_step 0 (by decide)).trans (filtration_zero C 5)
  have hFge2 : ∀ j : ℕ, filtration C 5 (j + 2) = filtration C 5 2 := fun j => by
    induction j with
    | zero => rfl
    | succ j ih => exact (hfil_step (j + 2) (by omega)).trans ih
  have hF2 : filtration C 5 2 = ⊥ := by
    rw [eq_bot_iff]
    intro u hu
    rw [Submodule.mem_bot]
    have hall : ∀ s : ℕ, adamsAbutmentMap T 5 u ∈ adamsFiltration T 5 s := fun s => by
      refine ⟨u, ?_, rfl⟩
      match s with
      | 0 => rw [filtration_zero]; trivial
      | 1 => rw [hF1]; trivial
      | j + 2 => rw [hFge2 j]; exact hu
    obtain ⟨r, hr, hrx⟩ := (hOdd 5 (adamsAbutmentMap T 5 u)).mp hall
    have hx0 : adamsAbutmentMap T 5 u = 0 :=
      hpSmashMSpin_stable_no_odd_torsion n (adamsAbutmentMap T 5 u) r hr hrx
    exact (hAb 5).1 (hx0.trans (map_zero (adamsAbutmentMap T 5)).symm)
  let eE2_16 : C.pageE 2 (1 : ℤ) (6 : ℤ) ≃ ZMod 2 :=
    (Equiv.ofBijective _ (hE2 1 6)).trans
      (extA_hpMSpin_stem5_equiv_zmod2 n hn (adamsCohomologyRes E hConn hFin)).toEquiv
  have hfin_E2 : Finite (C.pageE 2 (1 : ℤ) (6 : ℤ)) := Finite.of_equiv (ZMod 2) eE2_16.symm
  have hcard_E2 : Nat.card (C.pageE 2 (1 : ℤ) (6 : ℤ)) = 2 := by
    rw [Nat.card_congr eE2_16, Nat.card_zmod]
  obtain ⟨hfin_Inf, hcard_Inf⟩ := finite_and_card_pageEInfty_le_pageE2 C 1 6
  have eFil1 : C.D 0 5 ≃ filtrationGraded C 5 1 :=
    filtrationGradedEquivOfTopBot C 5 1 hF1 hF2
  let eTot : stableHomotopyGroup E 5 ≃ pageEInfty C 1 6 :=
    (Equiv.ofBijective _ (hAb 5)).symm.trans (eFil1.trans (Equiv.ofBijective _ (hFil 5 1)))
  have hfin_pi5 : Finite (stableHomotopyGroup E 5) := Finite.of_equiv _ eTot.symm
  have hcard_le : Nat.card (stableHomotopyGroup E 5) ≤ 2 := by
    rw [Nat.card_congr eTot]; exact hcard_Inf.trans (le_of_eq hcard_E2)
  have hsurj : Surjective (wittenStableHom n hn) := wittenStableHom_surjective n hn
  have hcard_ge : 2 ≤ Nat.card (stableHomotopyGroup E 5) := by
    have h := Nat.card_le_card_of_surjective _ hsurj
    rwa [Nat.card_zmod] at h
  have hcard_eq : Nat.card (stableHomotopyGroup E 5) = Nat.card (ZMod 2) := by
    rw [Nat.card_zmod]; omega
  let _ : Fintype (stableHomotopyGroup E 5) := Fintype.ofFinite _
  exact (Fintype.bijective_iff_surjective_and_card _).mpr ⟨hsurj, by
    simpa [Nat.card_eq_fintype_card] using hcard_eq⟩

end StableStem5

/-! ### 3. Geometric Spin 5-Bordism of `ℍℙ^n` (`BSU(2)` Approximation) -/

section GeometricBordism

/-- Canonical homomorphism `Ω₅^{Spin}(ℍℙ^n) →+ ZMod 2` obtained by stabilizing the embedded
Spin 5-bordism group to `π₅^s((ℍℙ^n)_+ ∧ MSpin)` and applying `wittenStableHom`. -/
def omega5SpinBSU2Hom (k N m n : ℕ) (hk : 8 ≤ k) (hN : k + 10 ≤ N) (hm : 8 ≤ m) (hn : 2 ≤ n) :
    ThetaBordismGroup 5 k N (by omega) (by omega) (spinStructure k N m) (QuatProjManifold n) →+
      ZMod 2 :=
  (wittenStableHom n (by omega)).comp
    (mspinThetaBordismToStableEquiv k N m n hk hN hm).toAddMonoidHom

/-- **Witten's `SU(2)` Anomaly Bordism Group (`Ω₅^{Spin}(BSU(2)) ≅ ℤ₂`):**
For `k ≥ 8`, `N ≥ k + 10`, `m ≥ 8`, and `n ≥ 2` (so `ℍℙ^n` approximates `BSU(2)` through
degree `4n + 3 ≥ 11`), the 5-dimensional geometric Spin bordism group
`Ω₅^{Spin}(ℍℙ^n) = ThetaBordismGroup 5 k N _ _ (spinStructure k N m) (QuatProjManifold n)`
is isomorphic to `ZMod 2` via `omega5SpinBSU2Hom`. -/
theorem omega5_spin_bsu2_iso_zmod2
    (k N m n : ℕ) (hk : 8 ≤ k) (hN : k + 10 ≤ N) (hm : 8 ≤ m) (hn : 2 ≤ n) :
    Function.Bijective (omega5SpinBSU2Hom k N m n hk hN hm hn) :=
  (pi5StableHPSmashMSpin_iso_zmod2 n (by omega)).comp
    (mspinThetaBordismToStableEquiv k N m n hk hN hm).bijective

/-- Concrete non-vacuous witness at `(k = 8, N = 18, m = 8, n = 2)`: there exists a unique
nonzero class in `Ω₅^{Spin}(ℍℙ²)` mapped to `1 ∈ ZMod 2`, and `adams_spectral_sequence_convergence`
applies to the nontrivial finite-type spectrum `(ℍℙ²)_+ ∧ MSpin`. -/
theorem omega5SpinBSU2_witness :
    ∃ x : ThetaBordismGroup 5 8 18 (by omega) (by omega) (spinStructure 8 18 8) (QuatProjManifold 2),
      omega5SpinBSU2Hom 8 18 8 2 (by omega) (by omega) (by omega) (by omega) x = 1 ∧ x ≠ 0 := by
  have hbij := omega5_spin_bsu2_iso_zmod2 8 18 8 2 (by omega) (by omega) (by omega) (by omega)
  obtain ⟨x, hx⟩ := hbij.2 1
  exact ⟨x, hx, fun h0 => one_ne_zero (α := ZMod 2) (by rw [← hx, h0, map_zero])⟩

end GeometricBordism

end SymmetryPhysics.Topology.GeometricBordism.SpinBordismBSU2
