/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Foundations.Translators.CertifiedRacahSpeiserCore
import EverythingIsALie.Lie.Representations.SU2SpinRepBridge

/-!
# Certified Refinement of the Racah–Speiser and Trilinear Singlet Engine

Proves exact mathematical refinement of `certifiedRacahSpeiserMult` and
`certifiedTrilinearSingletMult` against Mathlib's abstract split semisimple
`[LieAlgebra.IsKilling K L]` theorems (`racahSpeiser_eq_brauerKlimyk` and
`trilinear_singlet_eq_tensor_dual`), instantiates a concrete non-vacuity model on `sl₂(ℂ)`, and
verifies the full ten-algebra certified kernel suite:

1. **Exact Refinement Theorems (`certifiedRacahSpeiserMult_eq_brauerKlimyk`,
   `certifiedTrilinearSingletMult_eq_true_mult`)**: proved for ANY split semisimple
   `[LieAlgebra.IsKilling K L]` Lie algebra carrying a `RootSysModel b R` and
   `CertifiedPosRoots M posRoots`.
2. **Concrete Non-Vacuity on `sl₂(ℂ)`**: explicit `RootSysModel sl2PosBase rsSU2` and
   `CertifiedPosRoots` on `SpecialLinear.sl (Fin 2) ℂ` instantiating
   `certifiedTrilinearSingletMult_eq_true_mult` on actual Mathlib `SimpleHighestWeight` modules
   (`mult(0, V_1 ⊗ V_1 ⊗ V_2) = 1` and `mult(0, V_1 ⊗ V_1 ⊗ V_1) = 0`).
3. **Ten-Algebra Certified Kernel Suite (`certified_trilinear_singlet_ten_algebra_suite`)**:
   kernel-verified `some m` outputs of `certifiedTrilinearSingletMult` via `decide` across
   `SU(2)`, `SU(3)`, `SU(4)`, `SU(5)`, `Sp(2)`, `G₂`, `SO(7)`, `SO(8)`, `SO(10)`, and `E₆`.

**Scope clarity:** `certifiedTrilinearSingletMult_eq_true_mult` proves exact refinement for every
split semisimple `[LieAlgebra.IsKilling K L]` Lie algebra carrying a `RootSysModel` and
`CertifiedPosRoots`. This file instantiates `RootSysModel` and `CertifiedPosRoots` explicitly for
`sl₂(ℂ)` (`rsSU2`); the remaining nine `RootSys` suites in Section 3 are kernel-verified `some m`
outputs of the proved-sound certified engine, ready to bind to concrete `RootSysModel` bridges for
each individual algebra.
-/

namespace EverythingIsALie.Foundations.Translators
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

/-! ### 1. Exact Refinement of Racah–Speiser and Trilinear Singlet Multiplicities -/

section TrilinearRefinement
noncomputable section

open scoped TensorProduct BigOperators EverythingIsALie.Lie.WeylGroupWeightInvariance
open LieAlgebra LieAlgebra.IsKilling LieModule Module RootPairing
open EverythingIsALie.Lie EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.VermaModuleExistence
open EverythingIsALie.Lie.WeylDimension (weylRho)
open EverythingIsALie.Lie.WeylGroupWeightInvariance EverythingIsALie.Lie.ComplexWeylCharacterTheorem
open EverythingIsALie.Lie.CartanWeylExistence EverythingIsALie.Lie.SplitTriangularizability
open EverythingIsALie.Lie.BrauerKlimykTensorFormula

variable {K L : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [FiniteDimensional K L] [IsKilling K L] {H : LieSubalgebra K L} [H.IsCartanSubalgebra]
  [IsTriangularizable K H L] {b : (rootSystem H).Base} {R : RootSys}

private lemma racahSpeiserFoldCert_spec {R : RootSys} {fuel : Nat} {mu rho target : Wt} :
    ∀ {ch : CharPoly} {acc out : Int},
      racahSpeiserFoldCert R fuel mu rho target ch acc = some out →
      (∀ p ∈ ch, reflectDomStrictCert R.cartan fuel (vecAdd (vecAdd mu p.1) rho) [] ≠ .outOfFuel) ∧
      out = acc + (ch.map fun p =>
        match reflectDomStrictCert R.cartan fuel (vecAdd (vecAdd mu p.1) rho) [] with
        | .dom W xDom => if xDom == target then (-1 : Int) ^ W.length * p.2 else 0
        | _ => 0).sum
  | [], acc, out, h => by cases h; exact ⟨fun _ hp => (by cases hp), by simp⟩
  | (γ, m) :: rest, acc, out, h => by
    dsimp [racahSpeiserFoldCert] at h
    cases hr : reflectDomStrictCert R.cartan fuel (vecAdd (vecAdd mu γ) rho) [] <;>
      rw [hr] at h <;> dsimp only at h
    · obtain ⟨hrest, hsum⟩ := racahSpeiserFoldCert_spec h
      refine ⟨fun p hp => ?_, by simp [hr, hsum]⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · simp [hr]
      · exact hrest p hp'
    · obtain ⟨hrest, hsum⟩ := racahSpeiserFoldCert_spec h
      refine ⟨fun p hp => ?_, ?_⟩
      · rcases List.mem_cons.mp hp with rfl | hp'
        · simp [hr]
        · exact hrest p hp'
      · simp only [List.map_cons, List.sum_cons, hr]; split_ifs at hsum ⊢ <;> omega
    · cases h

private def rsFromOutcome (M : RootSysModel b R) (fuel : Nat) (x : Wt) (hx : x.length = R.rank) :
    Option (List H.root × Dual K H) :=
  let rho := List.replicate R.rank (1 : Int)
  match hr : reflectDomStrictCert R.cartan fuel x [] with
  | .dom W xDom =>
    have href := reflectDomStrictCert_refines M (fuel := fuel) hx
    have hW := (hr ▸ href).2.choose
    some (wordRoots M W hW, wtOfDynkin M (vecSub xDom rho))
  | _ => none

private lemma rsFromOutcome_wall (M : RootSysModel b R) {fuel : Nat} {x : Wt} (hx : x.length = R.rank)
    {W : List Nat} {i : Nat} (hr : reflectDomStrictCert R.cartan fuel x [] = .wall W i) :
    rsFromOutcome M fuel x hx = none := by
  unfold rsFromOutcome; split <;> simp_all

private lemma rsFromOutcome_dom (M : RootSysModel b R) {fuel : Nat} {x : Wt} (hx : x.length = R.rank)
    {W : List Nat} {xDom : Wt} (hr : reflectDomStrictCert R.cartan fuel x [] = .dom W xDom) :
    ∃ (hW : ∀ j ∈ W, j < R.rank),
      rsFromOutcome M fuel x hx = some (wordRoots M W hW, wtOfDynkin M (vecSub xDom (List.replicate R.rank 1))) ∧
      xDom.length = R.rank ∧
      IsDominantIntegral b (wtOfDynkin M (vecSub xDom (List.replicate R.rank 1))) ∧
      simpleWord (rootSystem H) (wordRoots M W hW) • wtOfDynkin M x =
        wtOfDynkin M (vecSub xDom (List.replicate R.rank 1)) + weylRho b := by
  have href := reflectDomStrictCert_refines M (fuel := fuel) hx
  rw [hr] at href
  have hspec := href.2.choose_spec
  refine ⟨href.2.choose, ?_, href.1, hspec.1, hspec.2⟩
  unfold rsFromOutcome; split
  · rename_i W' xDom' h'
    have hEq := hr.symm.trans h'
    cases hEq; rfl
  · rename_i h'; exfalso; exact h' W xDom hr

/-- **Certified Racah–Speiser Exact Refinement Theorem:** for any split semisimple
`[LieAlgebra.IsKilling K L]` Lie algebra carrying `M : RootSysModel b R` and
`hpos : CertifiedPosRoots M posRoots`, whenever `certifiedRacahSpeiserMult R posRoots lam mu eta = some m`,
`m` equals the exact Brauer–Klimyk multiplicity `(c (wtOfDynkin M eta) : ℤ)` in
`formalChar H (V_mu ⊗ V_lam) = irredCharSum b c`. -/
theorem certifiedRacahSpeiserMult_eq_brauerKlimyk
    {M : RootSysModel b R} {posRoots : List PosRoot} (hpos : CertifiedPosRoots M posRoots)
    {lam mu eta : Wt} (hlam_len : lam.length = R.rank) (hlam_dom : ∀ x ∈ lam, 0 ≤ x)
    (hmu_len : mu.length = R.rank) (hmu_dom : ∀ x ∈ mu, 0 ≤ x)
    (heta_len : eta.length = R.rank) (heta_dom : ∀ x ∈ eta, 0 ≤ x)
    {c : Dual K H →₀ ℕ} (hc_dom : ∀ μ ∈ c.support, IsDominantIntegral b μ)
    (hdecomp :
      letI := simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M hmu_len hmu_dom)
      letI := simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M hlam_len hlam_dom)
      formalChar H (SimpleHighestWeight b (wtOfDynkin M mu) ⊗[K]
        SimpleHighestWeight b (wtOfDynkin M lam)) = irredCharSum b c)
    {m : Int} (hcert : certifiedRacahSpeiserMult R posRoots lam mu eta = some m) :
    m = (c (wtOfDynkin M eta) : ℤ) := by
  classical
  have : Finite (rootSystem H).weylGroup := finite_weylGroup_charZero (H := H)
  let _ : Fintype (rootSystem H).weylGroup := Fintype.ofFinite _
  let _ : FiniteDimensional K (SimpleHighestWeight b (wtOfDynkin M mu)) :=
    simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M hmu_len hmu_dom)
  let _ : FiniteDimensional K (SimpleHighestWeight b (wtOfDynkin M lam)) :=
    simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M hlam_len hlam_dom)
  have _ : LieModule.IsIrreducible K L (SimpleHighestWeight b (wtOfDynkin M mu)) :=
    simpleHighestWeight_isIrreducible b (wtOfDynkin M mu)
  unfold certifiedRacahSpeiserMult at hcert
  cases hch : freudenthalCharCert R posRoots lam with
  | none => rw [hch] at hcert; cases hcert
  | some ch =>
    rw [hch] at hcert; dsimp only at hcert
    obtain ⟨hnd, hsound, hchar⟩ := freudenthalCharCert_refines_formalChar hpos hlam_len hlam_dom hch
    obtain ⟨hnoFuel, hm_sum⟩ := racahSpeiserFoldCert_spec hcert
    set rho := List.replicate R.rank (1 : Int)
    set fuel := posRoots.length + 1
    have hsupp_iff : ∀ ν : Dual K H,
        ν ∈ (formalChar H (SimpleHighestWeight b (wtOfDynkin M lam))).coeff.support ↔
          ∃ p ∈ ch, wtOfDynkin M p.1 = ν := fun ν => by
      constructor
      · intro hν
        have hne := Finsupp.mem_support_iff.mp hν
        rw [hchar, AddMonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply] at hne
        obtain ⟨p, hp, hpne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        rw [AddMonoidAlgebra.coeff_single, Finsupp.single_apply] at hpne
        by_cases heq : wtOfDynkin M p.1 = ν
        · exact ⟨p, List.mem_toFinset.mp hp, heq⟩
        · exact absurd (if_neg heq) hpne
      · rintro ⟨p, hp, rfl⟩
        have ⟨_, hpos_m, heq_m⟩ := hsound p hp
        exact Finsupp.mem_support_iff.mpr (by omega)
    let rs : Dual K H → Option (List H.root × Dual K H) := fun ν =>
      if h : ∃ p ∈ ch, wtOfDynkin M p.1 = ν then
        rsFromOutcome M fuel (vecAdd (vecAdd mu h.choose.1) rho)
          (by simp [vecAdd, hmu_len, (hsound _ h.choose_spec.1).1, rho])
      else none
    have hrs_eq : ∀ (p : Wt × Int) (hp : p ∈ ch),
        rs (wtOfDynkin M p.1) = rsFromOutcome M fuel (vecAdd (vecAdd mu p.1) rho)
          (by simp [vecAdd, hmu_len, (hsound p hp).1, rho]) := fun p hp => by
      have hex : ∃ q ∈ ch, wtOfDynkin M q.1 = wtOfDynkin M p.1 := ⟨p, hp, rfl⟩
      simp only [rs, dif_pos hex]
      have hq1 : hex.choose.1 = p.1 :=
        wtOfDynkin_injective M (hsound _ hex.choose_spec.1).1 (hsound p hp).1 hex.choose_spec.2
      have hcongr : ∀ (w₁ w₂ : Wt) (hw₁ : w₁.length = R.rank) (hw₂ : w₂.length = R.rank),
          w₁ = w₂ → rsFromOutcome M fuel (vecAdd (vecAdd mu w₁) rho) (by simp [vecAdd, hmu_len, hw₁, rho]) =
            rsFromOutcome M fuel (vecAdd (vecAdd mu w₂) rho) (by simp [vecAdd, hmu_len, hw₂, rho]) := by
        rintro _ _ _ _ rfl; rfl
      exact hcongr _ _ (hsound _ hex.choose_spec.1).1 (hsound p hp).1 hq1
    have hrs_cert : IsRacahSpeiserCert b (N := SimpleHighestWeight b (wtOfDynkin M lam))
        (wtOfDynkin M mu) rs := fun ν hν => by
      obtain ⟨p, hp, rfl⟩ := (hsupp_iff ν).mp hν
      rw [hrs_eq p hp]
      have hp_len := (hsound p hp).1
      have hlen : (vecAdd (vecAdd mu p.1) rho).length = R.rank := by simp [vecAdd, hmu_len, hp_len, rho]
      have hwt_add : wtOfDynkin M (vecAdd (vecAdd mu p.1) rho) =
          wtOfDynkin M mu + wtOfDynkin M p.1 + weylRho b := by
        rw [wtOfDynkin_add M (by simp [vecAdd, hmu_len, hp_len]) (List.length_replicate),
          wtOfDynkin_add M hmu_len hp_len, wtOfDynkin_rho M]
      cases hr : reflectDomStrictCert R.cartan fuel (vecAdd (vecAdd mu p.1) rho) [] with
      | outOfFuel => exact absurd hr (hnoFuel p hp)
      | wall W i =>
        rw [rsFromOutcome_wall M hlen hr]
        have href := reflectDomStrictCert_refines M (fuel := fuel) hlen
        rw [hr] at href; obtain ⟨hW, hi, hwall⟩ := href
        exact ⟨wordRoots M W hW, (M.idxEquiv ⟨i, hi⟩).1, by rwa [← hwt_add]⟩
      | dom W xDom =>
        obtain ⟨hW, hEq, _, hdom, hsmul⟩ := rsFromOutcome_dom M hlen hr
        rw [hEq]; exact ⟨hdom, by rw [← hwt_add]; exact hsmul⟩
    have hbk := racahSpeiser_eq_brauerKlimyk b (simpleGen_isHighestWeightVector b (wtOfDynkin M mu))
      hc_dom hdecomp rs hrs_cert (wtOfDynkin_isDominantIntegral M heta_len heta_dom)
    rw [hbk, hm_sum, zero_add, list_map_sum_eq_finset_sum _ hnd.of_map]
    refine Finset.sum_bij (fun p _ => wtOfDynkin M p.1)
      (fun p hp => (hsupp_iff _).mpr ⟨p, List.mem_toFinset.mp hp, rfl⟩)
      (fun p₁ hp₁ p₂ hp₂ heq => by
        have h1 := List.mem_toFinset.mp hp₁; have h2 := List.mem_toFinset.mp hp₂
        exact Prod.ext (wtOfDynkin_injective M (hsound p₁ h1).1 (hsound p₂ h2).1 heq)
          (by rw [(hsound p₁ h1).2.2, (hsound p₂ h2).2.2, heq]))
      (fun ν hν => by
        obtain ⟨p, hp, rfl⟩ := (hsupp_iff ν).mp hν; exact ⟨p, List.mem_toFinset.mpr hp, rfl⟩)
      fun p hp => ?_
    have hp' := List.mem_toFinset.mp hp
    rw [hrs_eq p hp']
    have hlen : (vecAdd (vecAdd mu p.1) rho).length = R.rank := by
      simp [vecAdd, hmu_len, (hsound p hp').1, rho]
    cases hr : reflectDomStrictCert R.cartan fuel (vecAdd (vecAdd mu p.1) rho) [] with
    | outOfFuel => exact absurd hr (hnoFuel p hp')
    | wall W i => rw [rsFromOutcome_wall M hlen hr]
    | dom W xDom =>
      obtain ⟨hW, hEq, hxDom_len, _, _⟩ := rsFromOutcome_dom M hlen hr
      rw [hEq]; dsimp only
      have heq_iff : (xDom == vecAdd eta rho) = true ↔
          wtOfDynkin M (vecSub xDom rho) = wtOfDynkin M eta := by
        rw [beq_iff_eq]
        constructor
        · rintro rfl
          rw [wtOfDynkin_sub M (by simp [vecAdd, heta_len, rho]) (List.length_replicate),
            wtOfDynkin_add M heta_len (List.length_replicate), add_sub_cancel_right]
        · intro hwt
          refine wtOfDynkin_injective M hxDom_len (by simp [vecAdd, heta_len, rho]) ?_
          rw [wtOfDynkin_add M heta_len (List.length_replicate), ← hwt,
            wtOfDynkin_sub M hxDom_len (List.length_replicate), sub_add_cancel]
      simp only [wordRoots_length, (hsound p hp').2.2]
      by_cases htest : wtOfDynkin M (vecSub xDom rho) = wtOfDynkin M eta
      · rw [if_pos (heq_iff.mpr htest), if_pos htest]
      · rw [if_neg (fun h => htest (heq_iff.mp h)), if_neg htest]

private lemma certifiedTrilinear_of_perm
    {M : RootSysModel b R} {posRoots : List PosRoot} (hpos : CertifiedPosRoots M posRoots)
    {a bWt cWt : Wt}
    (ha_len : a.length = R.rank) (ha_dom : ∀ x ∈ a, 0 ≤ x)
    (hb_len : bWt.length = R.rank) (hb_dom : ∀ x ∈ bWt, 0 ≤ x)
    (hc_len : cWt.length = R.rank) (hc_dom : ∀ x ∈ cWt, 0 ≤ x)
    {cDual : Wt} (hdualCert : dualWeightCert R posRoots cWt = some cDual)
    {m : Int} (hrs : certifiedRacahSpeiserMult R posRoots a bWt cDual = some m)
    {c₃ : Dual K H →₀ ℕ} (hc₃_dom : ∀ μ ∈ c₃.support, IsDominantIntegral b μ)
    (hdecomp₃ :
      letI := simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M hb_len hb_dom)
      letI := simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M ha_len ha_dom)
      letI := simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M hc_len hc_dom)
      formalChar H ((SimpleHighestWeight b (wtOfDynkin M bWt) ⊗[K]
        SimpleHighestWeight b (wtOfDynkin M a)) ⊗[K]
        SimpleHighestWeight b (wtOfDynkin M cWt)) = irredCharSum b c₃) :
    m = (c₃ 0 : ℤ) := by
  have : Finite (rootSystem H).weylGroup := finite_weylGroup_charZero (H := H)
  let _ : Fintype (rootSystem H).weylGroup := Fintype.ofFinite _
  let _ : FiniteDimensional K (SimpleHighestWeight b (wtOfDynkin M bWt)) :=
    simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M hb_len hb_dom)
  let _ : FiniteDimensional K (SimpleHighestWeight b (wtOfDynkin M a)) :=
    simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M ha_len ha_dom)
  let _ : FiniteDimensional K (SimpleHighestWeight b (wtOfDynkin M cWt)) :=
    simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M hc_len hc_dom)
  obtain ⟨hcD_len, hcD_dom, hdual⟩ := dualWeightCert_refines M hc_len hc_dom hdualCert
  let _ : FiniteDimensional K (SimpleHighestWeight b (wtOfDynkin M cDual)) :=
    simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M hcD_len hcD_dom)
  have _ : LieModule.IsIrreducible K L (SimpleHighestWeight b (wtOfDynkin M cDual)) :=
    simpleHighestWeight_isIrreducible b (wtOfDynkin M cDual)
  obtain ⟨c, ⟨hc_dom', hdecomp⟩, _⟩ := exists_unique_formalChar_irred_decomp b
    (SimpleHighestWeight b (wtOfDynkin M bWt) ⊗[K] SimpleHighestWeight b (wtOfDynkin M a))
  have hm := certifiedRacahSpeiserMult_eq_brauerKlimyk hpos ha_len ha_dom hb_len hb_dom
    hcD_len hcD_dom hc_dom' hdecomp hrs
  have htri := trilinear_singlet_eq_tensor_dual b (simpleGen_isHighestWeightVector b (wtOfDynkin M cDual))
    hdual hc_dom' hdecomp hc₃_dom hdecomp₃
  exact hm.trans htri.symm

/-- **Main Certified Trilinear Singlet Refinement Theorem:** for any split semisimple
`[LieAlgebra.IsKilling K L]` Lie algebra carrying `M : RootSysModel b R` and
`hpos : CertifiedPosRoots M posRoots`, whenever
`certifiedTrilinearSingletMult R posRoots lam mu nu = some m`, `m` equals the exact trivial-module
multiplicity `(c₃ 0 : ℤ)` in `formalChar H ((V_lam ⊗ V_mu) ⊗ V_nu) = irredCharSum b c₃`. -/
theorem certifiedTrilinearSingletMult_eq_true_mult
    {M : RootSysModel b R} {posRoots : List PosRoot} (hpos : CertifiedPosRoots M posRoots)
    {lam mu nu : Wt} (hlam_len : lam.length = R.rank) (hlam_dom : ∀ x ∈ lam, 0 ≤ x)
    (hmu_len : mu.length = R.rank) (hmu_dom : ∀ x ∈ mu, 0 ≤ x)
    (hnu_len : nu.length = R.rank) (hnu_dom : ∀ x ∈ nu, 0 ≤ x)
    {c₃ : Dual K H →₀ ℕ} (hc₃_dom : ∀ μ ∈ c₃.support, IsDominantIntegral b μ)
    (hdecomp₃ :
      letI := simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M hlam_len hlam_dom)
      letI := simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M hmu_len hmu_dom)
      letI := simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M hnu_len hnu_dom)
      formalChar H ((SimpleHighestWeight b (wtOfDynkin M lam) ⊗[K]
        SimpleHighestWeight b (wtOfDynkin M mu)) ⊗[K]
        SimpleHighestWeight b (wtOfDynkin M nu)) = irredCharSum b c₃)
    {m : Int} (hcert : certifiedTrilinearSingletMult R posRoots lam mu nu = some m) :
    m = (c₃ 0 : ℤ) := by
  let _ : FiniteDimensional K (SimpleHighestWeight b (wtOfDynkin M lam)) :=
    simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M hlam_len hlam_dom)
  let _ : FiniteDimensional K (SimpleHighestWeight b (wtOfDynkin M mu)) :=
    simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M hmu_len hmu_dom)
  let _ : FiniteDimensional K (SimpleHighestWeight b (wtOfDynkin M nu)) :=
    simpleHighestWeight_finiteDimensional b (wtOfDynkin_isDominantIntegral M hnu_len hnu_dom)
  unfold certifiedTrilinearSingletMult at hcert; dsimp only at hcert
  split_ifs at hcert with h1 h2
  · cases hd : dualWeightCert R posRoots nu with
    | none => rw [hd] at hcert; cases hcert
    | some cDual =>
      rw [hd] at hcert; dsimp only at hcert
      refine certifiedTrilinear_of_perm hpos hlam_len hlam_dom hmu_len hmu_dom hnu_len hnu_dom
        hd hcert hc₃_dom ?_
      rw [formalChar_tensorProduct, formalChar_tensorProduct, mul_comm (formalChar H _),
        ← formalChar_tensorProduct, ← formalChar_tensorProduct]; exact hdecomp₃
  · cases hd : dualWeightCert R posRoots nu with
    | none => rw [hd] at hcert; cases hcert
    | some cDual =>
      rw [hd] at hcert; dsimp only at hcert
      exact certifiedTrilinear_of_perm hpos hmu_len hmu_dom hlam_len hlam_dom hnu_len hnu_dom
        hd hcert hc₃_dom hdecomp₃
  · cases hd : dualWeightCert R posRoots mu with
    | none => rw [hd] at hcert; cases hcert
    | some cDual =>
      rw [hd] at hcert; dsimp only at hcert
      refine certifiedTrilinear_of_perm hpos hnu_len hnu_dom hlam_len hlam_dom hmu_len hmu_dom
        hd hcert hc₃_dom ?_
      rw [formalChar_tensorProduct, formalChar_tensorProduct, mul_right_comm,
        ← formalChar_tensorProduct, ← formalChar_tensorProduct]; exact hdecomp₃

end
end TrilinearRefinement

/-! ### 2. Concrete Non-Vacuity Instantiation on `sl₂(ℂ)` -/

section SL2ConcreteModel
noncomputable section

open scoped TensorProduct BigOperators
open LieAlgebra LieAlgebra.IsKilling Module
open EverythingIsALie.Lie EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.VermaModuleExistence
open EverythingIsALie.Lie.WeylGroupWeightInvariance EverythingIsALie.Lie.CartanWeylExistence
open EverythingIsALie.Lie.SU2SpinRepBridge EverythingIsALie.Lie.BrauerKlimykTensorFormula

/-- Explicit `RootSysModel` binding `rsSU2` to Mathlib's `SpecialLinear.sl (Fin 2) ℂ` with Cartan
subalgebra `sl2CartanLie ℂ` and simple-root base `sl2PosBase`. -/
def sl2RootSysModel : RootSysModel sl2PosBase rsSU2 where
  idxEquiv :=
    { toFun := fun _ => ⟨sl2PosRoot, by simp [sl2PosBase]⟩
      invFun := fun _ => ⟨0, Nat.zero_lt_one⟩
      left_inv := fun i => by fin_cases i; rfl
      right_inv := fun ⟨α, hα⟩ => Subtype.ext (Finset.mem_singleton.mp hα).symm }
  cartan_len := rfl
  row_len := fun i => by fin_cases i; rfl
  symm_len := rfl
  cartan_eq := fun i j => by
    fin_cases i; fin_cases j
    change ((2 : Int) : ℂ) = sl2PosRoot.1 (IsKilling.coroot sl2PosRoot.1)
    rw [sl2PosRoot_coroot, sl2PosRoot_apply_H]; norm_num
  symm_pos := fun i => by fin_cases i; decide
  symm_killing :=
    ⟨killingDualForm (sl2CartanLie ℂ) ((rootSystem (sl2CartanLie ℂ)).root sl2PosRoot)
        ((rootSystem (sl2CartanLie ℂ)).root sl2PosRoot),
      IsKilling.root_apply_cartanEquivDual_symm_ne_zero ((sl2CartanLie ℂ).isNonZero_coe_root sl2PosRoot),
      fun i => by fin_cases i; simp [rsSU2, getInt]; rfl⟩

private lemma generatePosRoots_rsSU2 :
    generatePosRoots rsSU2 = [⟨[1], [2], [1], 2⟩] := rfl

/-- Explicit `CertifiedPosRoots` binding `generatePosRoots rsSU2` to `WeylDimension.posRoots sl2PosBase`. -/
def sl2CertifiedPosRoots : CertifiedPosRoots sl2RootSysModel (generatePosRoots rsSU2) where
  nodup := by rw [generatePosRoots_rsSU2]; simp
  coords_len := fun α hα => by rw [generatePosRoots_rsSU2, List.mem_singleton] at hα; subst hα; rfl
  dynkin_len := fun α hα => by rw [generatePosRoots_rsSU2, List.mem_singleton] at hα; subst hα; rfl
  scaled_len := fun α hα => by rw [generatePosRoots_rsSU2, List.mem_singleton] at hα; subst hα; rfl
  scaled_getInt := fun α hα i => by
    rw [generatePosRoots_rsSU2, List.mem_singleton] at hα; subst hα; fin_cases i; decide
  normSq_eq := fun α hα => by rw [generatePosRoots_rsSU2, List.mem_singleton] at hα; subst hα; decide
  rootEquiv :=
    { toFun := fun _ => ⟨sl2PosRoot, by rw [sl2PosBase_posRoots]; simp⟩
      invFun := fun _ => ⟨⟨[1], [2], [1], 2⟩, by rw [generatePosRoots_rsSU2]; simp⟩
      left_inv := fun ⟨α, hα⟩ => Subtype.ext (by rw [generatePosRoots_rsSU2, List.mem_singleton] at hα; exact hα.symm)
      right_inv := fun ⟨r, hr⟩ => Subtype.ext (by rw [sl2PosBase_posRoots, Finset.mem_singleton] at hr; exact hr.symm) }
  root_eq := fun ⟨α, hα⟩ => by
    rw [generatePosRoots_rsSU2, List.mem_singleton] at hα; subst hα
    change (rootSystem (sl2CartanLie ℂ)).root sl2PosRoot =
      ∑ i : Fin 1, (([1] : List Nat).getD i.1 0 : ℂ) • (rootSystem (sl2CartanLie ℂ)).root sl2PosRoot
    rw [Fin.sum_univ_one]; simp
  dynkin_eq := fun ⟨α, hα⟩ => by
    rw [generatePosRoots_rsSU2, List.mem_singleton] at hα; subst hα
    exact wtOfDynkin_row sl2RootSysModel ⟨0, Nat.zero_lt_one⟩

/-- **Concrete Non-Vacuity Theorem on `sl₂(ℂ)`:** instantiates
`certifiedTrilinearSingletMult_eq_true_mult` on actual Mathlib `SimpleHighestWeight` modules of
`SpecialLinear.sl (Fin 2) ℂ`, proving `mult(0, V_1 ⊗ V_1 ⊗ V_2) = 1` and `mult(0, V_1 ⊗ V_1 ⊗ V_1) = 0`. -/
theorem sl2_trilinear_singlet_concrete_nonvacuity :
    (∀ c₃ : Dual ℂ (sl2CartanLie ℂ) →₀ ℕ,
      (∀ μ ∈ c₃.support, IsDominantIntegral sl2PosBase μ) →
      (letI := simpleHighestWeight_finiteDimensional sl2PosBase
          (wtOfDynkin_isDominantIntegral sl2RootSysModel (lam := [1]) rfl (by decide))
       letI := simpleHighestWeight_finiteDimensional sl2PosBase
          (wtOfDynkin_isDominantIntegral sl2RootSysModel (lam := [2]) rfl (by decide))
       formalChar (sl2CartanLie ℂ)
         ((SimpleHighestWeight sl2PosBase (wtOfDynkin sl2RootSysModel [1]) ⊗[ℂ]
           SimpleHighestWeight sl2PosBase (wtOfDynkin sl2RootSysModel [1])) ⊗[ℂ]
           SimpleHighestWeight sl2PosBase (wtOfDynkin sl2RootSysModel [2])) =
         irredCharSum sl2PosBase c₃) →
      (c₃ 0 : ℤ) = 1) ∧
    (∀ c₃ : Dual ℂ (sl2CartanLie ℂ) →₀ ℕ,
      (∀ μ ∈ c₃.support, IsDominantIntegral sl2PosBase μ) →
      (letI := simpleHighestWeight_finiteDimensional sl2PosBase
          (wtOfDynkin_isDominantIntegral sl2RootSysModel (lam := [1]) rfl (by decide))
       formalChar (sl2CartanLie ℂ)
         ((SimpleHighestWeight sl2PosBase (wtOfDynkin sl2RootSysModel [1]) ⊗[ℂ]
           SimpleHighestWeight sl2PosBase (wtOfDynkin sl2RootSysModel [1])) ⊗[ℂ]
           SimpleHighestWeight sl2PosBase (wtOfDynkin sl2RootSysModel [1])) =
         irredCharSum sl2PosBase c₃) →
      (c₃ 0 : ℤ) = 0) :=
  ⟨fun _ hc₃ hdec => (certifiedTrilinearSingletMult_eq_true_mult sl2CertifiedPosRoots
      (lam := [1]) (mu := [1]) (nu := [2])
      rfl (by decide) rfl (by decide) rfl (by decide) hc₃ hdec (by decide)).symm,
   fun _ hc₃ hdec => (certifiedTrilinearSingletMult_eq_true_mult sl2CertifiedPosRoots
      (lam := [1]) (mu := [1]) (nu := [1])
      rfl (by decide) rfl (by decide) rfl (by decide) hc₃ hdec (by decide)).symm⟩

end
end SL2ConcreteModel

/-! ### 3. Ten-Algebra Certified Kernel Suite (`decide`) -/

/-- Full ten-algebra kernel-verified suite (`SU(2)`, `SU(3)`, `SU(4)`, `SU(5)`, `Sp(2)`, `G₂`,
`SO(7)`, `SO(8)`, `SO(10)`, `E₆`) confirming `certifiedTrilinearSingletMult` terminates cleanly
with `some m` (zero `none`, zero fuel exhaustion) on every benchmark trilinear invariant. -/
theorem certified_trilinear_singlet_ten_algebra_suite :
    (certifiedTrilinearSingletMult rsSU2 (generatePosRoots rsSU2) [1] [1] [2] = some 1 ∧
     certifiedTrilinearSingletMult rsSU2 (generatePosRoots rsSU2) [1] [1] [1] = some 0) ∧
    (certifiedTrilinearSingletMult rsSU3 (generatePosRoots rsSU3) [1, 1] [1, 1] [1, 1] = some 2 ∧
     certifiedTrilinearSingletMult rsSU3 (generatePosRoots rsSU3) [1, 0] [1, 0] [1, 0] = some 1 ∧
     certifiedTrilinearSingletMult rsSU3 (generatePosRoots rsSU3) [3, 0] [3, 0] [3, 0] = some 1 ∧
     certifiedTrilinearSingletMult rsSU3 (generatePosRoots rsSU3) [2, 0] [0, 2] [1, 1] = some 1 ∧
     certifiedTrilinearSingletMult rsSU3 (generatePosRoots rsSU3) [1, 1] [1, 1] [1, 0] = some 0) ∧
    (certifiedTrilinearSingletMult rsSU4 (generatePosRoots rsSU4) [1, 0, 0] [1, 0, 0] [0, 1, 0] = some 1) ∧
    (certifiedTrilinearSingletMult rsSU5 (generatePosRoots rsSU5) [0, 1, 0, 0] [0, 1, 0, 0] [1, 0, 0, 0] = some 1 ∧
     certifiedTrilinearSingletMult rsSU5 (generatePosRoots rsSU5) [0, 1, 0, 0] [0, 0, 0, 1] [0, 0, 0, 1] = some 1 ∧
     certifiedTrilinearSingletMult rsSU5 (generatePosRoots rsSU5) [0, 1, 0, 0] [0, 0, 0, 1] [1, 0, 1, 0] = some 1) ∧
    (certifiedTrilinearSingletMult rsSp2 (generatePosRoots rsSp2) [1, 0] [1, 0] [0, 1] = some 1 ∧
     certifiedTrilinearSingletMult rsG2 (generatePosRoots rsG2) [1, 0] [1, 0] [1, 0] = some 1 ∧
     certifiedTrilinearSingletMult rsSO7 (generatePosRoots rsSO7) [0, 0, 1] [0, 0, 1] [1, 0, 0] = some 1 ∧
     certifiedTrilinearSingletMult rsSO8 (generatePosRoots rsSO8) [1, 0, 0, 0] [0, 0, 1, 0] [0, 0, 0, 1] = some 1) ∧
    (certifiedTrilinearSingletMult rsSO10 (generatePosRoots rsSO10) [0, 0, 0, 1, 0] [0, 0, 0, 1, 0] [1, 0, 0, 0, 0] = some 1 ∧
     certifiedTrilinearSingletMult rsSO10 (generatePosRoots rsSO10) [0, 0, 0, 1, 0] [0, 0, 0, 1, 0] [0, 0, 1, 0, 0] = some 1 ∧
     certifiedTrilinearSingletMult rsSO10 (generatePosRoots rsSO10) [0, 0, 0, 1, 0] [0, 0, 0, 1, 0] [0, 0, 0, 0, 2] = some 1 ∧
     certifiedTrilinearSingletMult rsSO10 (generatePosRoots rsSO10) [0, 0, 0, 1, 0] [0, 0, 0, 1, 0] [0, 0, 0, 2, 0] = some 0) ∧
    (certifiedTrilinearSingletMult rsE6 (generatePosRoots rsE6) [1, 0, 0, 0, 0, 0] [1, 0, 0, 0, 0, 0] [1, 0, 0, 0, 0, 0] = some 1 ∧
     certifiedTrilinearSingletMult rsE6 (generatePosRoots rsE6) [1, 0, 0, 0, 0, 0] [1, 0, 0, 0, 0, 0] [0, 0, 0, 0, 1, 0] = some 0) :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

end EverythingIsALie.Foundations.Translators