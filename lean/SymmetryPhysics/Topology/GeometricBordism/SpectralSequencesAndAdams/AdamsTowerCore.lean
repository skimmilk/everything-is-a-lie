/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.KanSpectrumPairing
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.KanSpectrumCohomologyCore
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.MonoKanSpectrum
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.SingSpectrumBridge
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.ExactCoupleTwoTorsion
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodExtIndependence

/-!
# Adams Towers, Adams Exact Couples, and `E₂`-Page Identification

Defines the core structure and spectral-sequence algebra of 2-primary Adams towers over
sequential topological spectra:

1. **Spectrum predicates and shift (`IsConnectiveSpectrum`, `IsFiniteTypeSpectrum`,
   `shiftSpectrumPiEquiv`):** connectivity and finite-type predicates on
   `StableHomotopy.Spectrum`, the stable homotopy isomorphism `π_{k+1}^s(shiftSpectrum X) ≃+ π_k^s(X)`,
   and canonical shifted fiber maps `hofibShiftProj`, `hofibShiftDelta`.
2. **Adams tower and exact couple (`AdamsTower`, `adamsExactCouple`, `adamsAbutmentMap`,
   `adamsFiltration`, `adamsFiltrationMap`):** constructs `BigradedExactCouple ℤ 0` from the
   stable homotopy long exact sequences of an Adams tower, proving `IsHalfPlane`,
   `IsTwoTorsionE1`, and `adamsAbutmentMap_bijective`.
3. **Realized `𝒜`-resolution and `E₂`-page identification (`adamsTowerRes`,
   `adamsE2EquivTowerRes`, `adamsE2EquivOfRes`):** identifies `C.pageE 2 s t` with
   `globalResExt P trivialAModule s t` for every `P : GlobalFreeAResolution (spectrumMod2Cohomology E)`
   via `genEMPiEquivAHom` and `global_ext_resolution_independent`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism
open StableHomotopy SingSpectrum KanSpectra KanSpectrumEM KanSpectrumGenEM
  GenEMCohomology MonoKanSpectrum KanSpectrumPairing KanSpectrumCohomologyLES
  ExactCouple TowerConvergence AdamsTwoTorsion
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.AdamsTowerCore

/-! ### 1. Connective / Finite-Type Spectra and `shiftSpectrum` -/

section ShiftAndPredicates

/-- A sequential topological spectrum `E` is connective if `π_n^s(E) = 0` for all `n < 0`. -/
def IsConnectiveSpectrum (E : Spectrum) : Prop :=
  ∀ n : ℤ, n < 0 → Subsingleton (stableHomotopyGroup E n)

/-- A sequential topological spectrum `E` is of finite type if every `π_n^s(E)` is finitely
generated as a `ℤ`-module. -/
def IsFiniteTypeSpectrum (E : Spectrum) : Prop :=
  ∀ n : ℤ, Module.Finite ℤ (stableHomotopyGroup E n)

lemma shiftSpectrum_hasInjectiveStructMaps {X : KanSpectrum} (hInj : HasInjectiveStructMaps X) :
    HasInjectiveStructMaps (shiftSpectrum X) := fun n => hInj (n + 1)

private def shiftColimOffset (k : ℤ) : ℕ := 1 - shiftOffset k
private lemma shiftColim_space_eq (k : ℤ) (r : ℕ) :
    kanStableShift (k + 1) + r + 1 = kanStableShift k + (shiftColimOffset k + r) := by
  unfold shiftColimOffset shiftOffset kanStableShift; omega
private lemma shiftColim_deg_eq (k : ℤ) (r : ℕ) :
    kanStableDeg (k + 1) - 2 + r = kanStableDeg k - 2 + (shiftColimOffset k + r) := by
  unfold shiftColimOffset shiftOffset kanStableDeg kanStableShift; omega

/-- Canonical stable homotopy group isomorphism `π_{k+1}^s(shiftSpectrum X) ≃+ π_k^s(X)`. -/
def shiftSpectrumPiEquiv (X : KanSpectrum) (k : ℤ) :
    kanStableHomotopyGroup (shiftSpectrum X) (k + 1) ≃+ kanStableHomotopyGroup X k := by
  let d := shiftColimOffset k
  let e : ∀ r, kanLevelGroup (shiftSpectrum X) (k + 1) r ≃+ kanLevelGroup X k (d + r) :=
    fun r => kanPiAddGroupCongr X (shiftColim_space_eq k r) (shiftColim_deg_eq k r)
  have hto : ∀ r x, e (r + 1) (kanStepHom (shiftSpectrum X) (k + 1) r x) = kanStepHom X k (d + r) (e r x) :=
    fun r x => kanPiAddGroupCongr_step X (shiftColim_space_eq k r) (shiftColim_deg_eq k r) x
  have hinv : ∀ r x, (e (r + 1)).symm (kanStepHom X k (d + r) x) =
      kanStepHom (shiftSpectrum X) (k + 1) r ((e r).symm x) := fun r x =>
    (e (r + 1)).injective (by rw [hto, (e (r + 1)).apply_symm_apply, (e r).apply_symm_apply])
  let fwd := KanSeqColimit.lift (kanStepHom (shiftSpectrum X) (k + 1))
    (fun r => (KanSeqColimit.of (kanStepHom X k) (d + r)).comp (e r).toAddMonoidHom)
    (fun r x => by
      change KanSeqColimit.of (kanStepHom X k) (d + r + 1) (e (r + 1) (kanStepHom _ _ r x)) = _
      rw [hto]; exact KanSeqColimit.of_step (kanStepHom X k) (d + r) (e r x))
  let bwd := KanSeqColimit.mapShift (kanStepHom X k) (kanStepHom (shiftSpectrum X) (k + 1)) d
    (fun r => (e r).symm.toAddMonoidHom) hinv
  exact
    { toFun := fwd, invFun := bwd, map_add' := map_add fwd
      left_inv := fun x => Quotient.inductionOn x fun ⟨r, a⟩ =>
        (KanSeqColimit.mapShift_of_add _ _ d _ hinv r (e r a)).trans
          (congrArg (KanSeqColimit.of _ r) ((e r).symm_apply_apply a))
      right_inv := fun x => Quotient.inductionOn x fun ⟨r, a⟩ => by
        let a' := iterStepTo (kanStepHom X k) (Nat.le_add_left r d) a
        have ha' := KanSeqColimit.of_iterStepTo (kanStepHom X k) (Nat.le_add_left r d) a
        exact (congrArg (fun z => fwd (bwd z)) ha'.symm).trans
          ((congrArg fwd (KanSeqColimit.mapShift_of_add _ _ d _ hinv r a')).trans
            ((congrArg (KanSeqColimit.of _ (d + r)) ((e r).apply_symm_apply a')).trans ha')) }

/-- Cast `kanStableHomotopyGroup` across equal spectra and equal degrees. -/
def kanStableCast {X Y : KanSpectrum} (hX : X = Y) {k₁ k₂ : ℤ} (hk : k₁ = k₂) :
    kanStableHomotopyGroup X k₁ ≃+ kanStableHomotopyGroup Y k₂ := by subst hX; subst hk; exact AddEquiv.refl _
private lemma kanStableCast_trans {X Y Z : KanSpectrum} (h1 : X = Y) (h2 : Y = Z)
    {k₁ k₂ k₃ : ℤ} (hk1 : k₁ = k₂) (hk2 : k₂ = k₃) (x : kanStableHomotopyGroup X k₁) :
    kanStableCast h2 hk2 (kanStableCast h1 hk1 x) = kanStableCast (h1.trans h2) (hk1.trans hk2) x := by
  subst h1; subst h2; subst hk1; subst hk2; rfl
private lemma kanStableCast_refl {X : KanSpectrum} {k : ℤ} (x : kanStableHomotopyGroup X k) :
    kanStableCast (rfl : X = X) (rfl : k = k) x = x := rfl
private lemma shiftPiEquiv_cast {X : KanSpectrum} {k₁ k₂ : ℤ} (hk : k₁ = k₂)
    (u : kanStableHomotopyGroup (shiftSpectrum X) (k₁ + 1)) :
    shiftSpectrumPiEquiv X k₂ (kanStableCast rfl (congrArg (· + 1) hk) u) =
      kanStableCast rfl hk (shiftSpectrumPiEquiv X k₁ u) := by subst hk; rfl
private lemma hofibDelta_cast {X Y : KanSpectrum} (f : KanSpectrumMap X Y) {k₁ k₂ : ℤ} (hk : k₁ = k₂)
    (u : kanStableHomotopyGroup Y (k₁ + 1)) :
    kanSpectrumHofibDelta f k₂ (kanStableCast rfl (congrArg (· + 1) hk) u) =
      kanStableCast rfl hk (kanSpectrumHofibDelta f k₁ u) := by subst hk; rfl
/-- Shifted fiber projection `π_{k+1}^s(Σ hofib f) →+ π_k^s(X)`. -/
def hofibShiftProj {X Y : KanSpectrum} (f : KanSpectrumMap X Y) (k : ℤ) :
    kanStableHomotopyGroup (shiftSpectrum (kanSpectrumHofib f)) (k + 1) →+ kanStableHomotopyGroup X k :=
  ((kanSpectrumHofibProj f).inducedHom k).comp (shiftSpectrumPiEquiv (kanSpectrumHofib f) k).toAddMonoidHom
/-- Shifted connecting map `π_k^s(Y) →+ π_k^s(Σ hofib f)`. -/
def hofibShiftDelta {X Y : KanSpectrum} (f : KanSpectrumMap X Y) (k : ℤ) :
    kanStableHomotopyGroup Y k →+ kanStableHomotopyGroup (shiftSpectrum (kanSpectrumHofib f)) k :=
  (kanStableCast rfl (sub_add_cancel k 1)).toAddMonoidHom.comp
    ((shiftSpectrumPiEquiv (kanSpectrumHofib f) (k - 1)).symm.toAddMonoidHom.comp
      ((kanSpectrumHofibDelta f (k - 1)).comp (kanStableCast rfl (sub_add_cancel k 1).symm).toAddMonoidHom))

end ShiftAndPredicates

/-! ### 2. `AdamsTower` and `adamsExactCouple` -/

section TowerAndExactCouple

/-- A 2-primary Adams tower over a sequential topological spectrum `E`:
a sequence of Kan spectra `stage s` and generalized mod-2 EM spectra `genEMKanSpectrum (mult s)`
connected by maps `map s : stage s ⟶ genEMKanSpectrum (mult s)` with
`stage (s + 1) = shiftSpectrum (kanSpectrumHofib (map s))`, linked at `s = 0` to `singSpectrum E`
by a zig-zag of homotopy and mod-2 cohomology equivalences, and realizing exact sequences
`0 → H^*(stage (s + 1); 𝔽₂) → H^*(K_s; 𝔽₂) → H^*(stage s; 𝔽₂) → 0` compatible with the
Kronecker pairing. -/
structure AdamsTower (E : Spectrum) where
  stage : ℕ → KanSpectrum
  mult : ℕ → (ℕ → ℕ)
  map : ∀ s, KanSpectrumMap (stage s) (genEMKanSpectrum (mult s))
  stage0Mid : KanSpectrum
  stage0Left : KanSpectrumMap stage0Mid (singSpectrum E)
  stage0Right : KanSpectrumMap stage0Mid (stage 0)
  stage0Left_pi : ∀ k : ℤ, Function.Bijective (stage0Left.inducedHom k)
  stage0Right_pi : ∀ k : ℤ, Function.Bijective (stage0Right.inducedHom k)
  stage0Left_coh : ∀ d : ℕ, Function.Bijective ((kanSpectrumMod2CohomologyMap stage0Left).toFun d)
  stage0Right_coh : ∀ d : ℕ, Function.Bijective ((kanSpectrumMod2CohomologyMap stage0Right).toFun d)
  stage_succ : ∀ s, stage (s + 1) = shiftSpectrum (kanSpectrumHofib (map s))
  connectCoh : ∀ s, AHom (kanSpectrumMod2Cohomology (stage (s + 1)))
    (kanSpectrumMod2Cohomology (genEMKanSpectrum (mult s)))
  connectCoh_pairing : ∀ (s t : ℕ)
    (u : (kanSpectrumMod2Cohomology (stage (s + 1))).carrier t)
    (y : kanStableHomotopyGroup (genEMKanSpectrum (mult s)) (t : ℤ)),
    kanSpectrumPairing (genEMKanSpectrum (mult s)) t ((connectCoh s).toFun t u) y =
      kanSpectrumPairing (stage (s + 1)) t u
        (kanStableCast (stage_succ s).symm rfl (hofibShiftDelta (map s) (t : ℤ) y))
  map_coh_surj : ∀ s t, Function.Surjective ((kanSpectrumMod2CohomologyMap (map s)).toFun t)
  connectCoh_inj : ∀ s t, Function.Injective ((connectCoh s).toFun t)
  coh_exact : ∀ s t,
    LinearMap.range ((connectCoh s).toFun t) =
      LinearMap.ker ((kanSpectrumMod2CohomologyMap (map s)).toFun t)

/-- Tower transition map `π_{k+1}^s(stage (s + 1)) →+ π_k^s(stage s)`. -/
def adamsTowerProj {E : Spectrum} (T : AdamsTower E) (s : ℕ) (k : ℤ) :
    kanStableHomotopyGroup (T.stage (s + 1)) (k + 1) →+ kanStableHomotopyGroup (T.stage s) k :=
  (hofibShiftProj (T.map s) k).comp (kanStableCast (T.stage_succ s) rfl).toAddMonoidHom

/-- Tower connecting map `π_k^s(K_s) →+ π_k^s(stage (s + 1))`. -/
def adamsTowerDelta {E : Spectrum} (T : AdamsTower E) (s : ℕ) (k : ℤ) :
    kanStableHomotopyGroup (genEMKanSpectrum (T.mult s)) k →+
      kanStableHomotopyGroup (T.stage (s + 1)) k :=
  (kanStableCast (T.stage_succ s).symm rfl).toAddMonoidHom.comp (hofibShiftDelta (T.map s) k)

private abbrev adamsD {E : Spectrum} (T : AdamsTower E) (s t : ℤ) : Type :=
  match s with
  | Int.ofNat n => kanStableHomotopyGroup (T.stage n) t
  | Int.negSucc n => kanStableHomotopyGroup (T.stage 0) (t + (n : ℤ) + 1)
private abbrev adamsE {E : Spectrum} (T : AdamsTower E) (s t : ℤ) : Type :=
  match s with
  | Int.ofNat n => kanStableHomotopyGroup (genEMKanSpectrum (T.mult n)) t
  | Int.negSucc _ => PUnit
private instance instAddAdamsD {E : Spectrum} (T : AdamsTower E) (s t : ℤ) : AddCommGroup (adamsD T s t) :=
  match s with
  | Int.ofNat _ => inferInstanceAs (AddCommGroup (kanStableHomotopyGroup _ _))
  | Int.negSucc _ => inferInstanceAs (AddCommGroup (kanStableHomotopyGroup _ _))
private instance instAddAdamsE {E : Spectrum} (T : AdamsTower E) (s t : ℤ) : AddCommGroup (adamsE T s t) :=
  match s with
  | Int.ofNat _ => inferInstanceAs (AddCommGroup (kanStableHomotopyGroup _ _))
  | Int.negSucc _ => inferInstanceAs (AddCommGroup PUnit)
private def adamsDCast {E : Spectrum} (T : AdamsTower E) {s₁ s₂ t₁ t₂ : ℤ} (hs : s₁ = s₂) (ht : t₁ = t₂) :
    adamsD T s₁ t₁ ≃+ adamsD T s₂ t₂ := by subst hs; subst ht; exact AddEquiv.refl _
private def adamsECast {E : Spectrum} (T : AdamsTower E) {s₁ s₂ t₁ t₂ : ℤ} (hs : s₁ = s₂) (ht : t₁ = t₂) :
    adamsE T s₁ t₁ ≃+ adamsE T s₂ t₂ := by subst hs; subst ht; exact AddEquiv.refl _
private lemma adamsDCast_trans {E : Spectrum} (T : AdamsTower E) {s₁ s₂ s₃ t₁ t₂ t₃ : ℤ}
    (hs1 : s₁ = s₂) (hs2 : s₂ = s₃) (ht1 : t₁ = t₂) (ht2 : t₂ = t₃) (x : adamsD T s₁ t₁) :
    adamsDCast T hs2 ht2 (adamsDCast T hs1 ht1 x) = adamsDCast T (hs1.trans hs2) (ht1.trans ht2) x := by
  subst hs1; subst hs2; subst ht1; subst ht2; rfl
private lemma adamsECast_trans {E : Spectrum} (T : AdamsTower E) {s₁ s₂ s₃ t₁ t₂ t₃ : ℤ}
    (hs1 : s₁ = s₂) (hs2 : s₂ = s₃) (ht1 : t₁ = t₂) (ht2 : t₂ = t₃) (x : adamsE T s₁ t₁) :
    adamsECast T hs2 ht2 (adamsECast T hs1 ht1 x) = adamsECast T (hs1.trans hs2) (ht1.trans ht2) x := by
  subst hs1; subst hs2; subst ht1; subst ht2; rfl
private lemma ofNat_succ_eq (n : ℕ) : (Int.ofNat n : ℤ) + 1 = Int.ofNat (n + 1) := rfl
private lemma negSucc_zero_add_one : (Int.negSucc 0 : ℤ) + 1 = Int.ofNat 0 := rfl
private lemma negSucc_succ_add_one (n : ℕ) : (Int.negSucc (n + 1) : ℤ) + 1 = Int.negSucc n := rfl

private def adamsI {E : Spectrum} (T : AdamsTower E) (s t : ℤ) :
    adamsD T (s + 1) (t + 1) →+ adamsD T s t :=
  match s with
  | Int.ofNat n => (adamsTowerProj T n t).comp (adamsDCast T (ofNat_succ_eq n) rfl).toAddMonoidHom
  | Int.negSucc 0 =>
      (kanStableCast rfl (by omega : t + 1 = t + (0 : ℤ) + 1)).toAddMonoidHom.comp
        (adamsDCast T negSucc_zero_add_one rfl).toAddMonoidHom
  | Int.negSucc (n + 1) =>
      (kanStableCast rfl (by omega : t + 1 + (n : ℤ) + 1 = t + ((n + 1 : ℕ) : ℤ) + 1)).toAddMonoidHom.comp
        (adamsDCast T (negSucc_succ_add_one n) rfl).toAddMonoidHom

private def adamsJ {E : Spectrum} (T : AdamsTower E) (s t : ℤ) :
    adamsD T s t →+ adamsE T (s + (0 : ℕ)) (t + (0 : ℕ)) :=
  match s with
  | Int.ofNat n =>
      (adamsECast T (add_zero (Int.ofNat n)).symm (add_zero t).symm).toAddMonoidHom.comp ((T.map n).inducedHom t)
  | Int.negSucc _ => 0

private def adamsK {E : Spectrum} (T : AdamsTower E) (s t : ℤ) :
    adamsE T s t →+ adamsD T (s + 1) t :=
  match s with
  | Int.ofNat n => (adamsDCast T (ofNat_succ_eq n).symm rfl).toAddMonoidHom.comp (adamsTowerDelta T n t)
  | Int.negSucc _ => 0

private lemma adamsI_neg_bijective {E : Spectrum} (T : AdamsTower E) (n : ℕ) (t : ℤ) :
    Function.Bijective (adamsI T (Int.negSucc n) t) := by
  cases n <;> exact (kanStableCast _ _).bijective.comp (adamsDCast T _ _).bijective

private theorem adamsE_neg_subsingleton {E : Spectrum} (T : AdamsTower E) (s t : ℤ) (hs : s < 0) :
    Subsingleton (adamsE T s t) := by
  cases s with
  | ofNat n => exact absurd hs (not_lt.mpr (Int.natCast_nonneg n))
  | negSucc _ => exact inferInstanceAs (Subsingleton PUnit)

/-- Bigraded exact couple `BigradedExactCouple ℤ 0` of a 2-primary Adams tower `T`. -/
def adamsExactCouple {E : Spectrum} (T : AdamsTower E) : BigradedExactCouple.{0, 0} ℤ 0 where
  D := adamsD T; E := adamsE T
  instAddD s t := instAddAdamsD T s t; instModD _ _ := inferInstance
  instAddE s t := instAddAdamsE T s t; instModE _ _ := inferInstance
  i s t := AddMonoidHom.toIntLinearMap (adamsI T s t)
  j s t := AddMonoidHom.toIntLinearMap (adamsJ T s t)
  k s t := AddMonoidHom.toIntLinearMap (adamsK T s t)
  exact_ij s t := by
    ext x; cases s with
    | ofNat n =>
      change (∃ z, adamsI T (Int.ofNat n) t z = x) ↔ adamsJ T (Int.ofNat n) t x = 0
      have hker : adamsJ T (Int.ofNat n) t x = 0 ↔ (T.map n).inducedHom t x = 0 :=
        map_eq_zero_iff _ (adamsECast T _ _).injective
      rw [hker, kanStable_exact_at_source]
      refine ⟨fun ⟨z, hz⟩ => ⟨shiftSpectrumPiEquiv (kanSpectrumHofib (T.map n)) t
          (kanStableCast (T.stage_succ n) rfl (adamsDCast T (ofNat_succ_eq n) rfl z)), hz⟩,
        fun ⟨w, hw⟩ => ⟨(adamsDCast T (ofNat_succ_eq n) rfl).symm ((kanStableCast (T.stage_succ n) rfl).symm
          ((shiftSpectrumPiEquiv (kanSpectrumHofib (T.map n)) t).symm w)), ?_⟩⟩
      change ((kanSpectrumHofibProj (T.map n)).inducedHom t)
        ((shiftSpectrumPiEquiv (kanSpectrumHofib (T.map n)) t)
          ((kanStableCast (T.stage_succ n) rfl) ((adamsDCast T (ofNat_succ_eq n) rfl) _))) = x
      simp only [AddEquiv.apply_symm_apply, hw]
    | negSucc n =>
      have hsub := adamsE_neg_subsingleton T (Int.negSucc n + (0 : ℕ)) (t + (0 : ℕ)) (by simp [Int.negSucc_lt_zero])
      simp only [LinearMap.mem_range, LinearMap.mem_ker]
      exact ⟨fun _ => hsub.elim _ _, fun _ => (adamsI_neg_bijective T n t).2 x⟩
  exact_jk s t := by
    ext e; cases s with
    | ofNat n =>
      have heq0 : (Int.ofNat n : ℤ) + (0 : ℕ) = Int.ofNat n := add_zero _
      have hteq0 : t + (0 : ℕ) = t := add_zero _
      let e' : kanStableHomotopyGroup (genEMKanSpectrum (T.mult n)) t := adamsECast T heq0 hteq0 e
      have hK : adamsK T ((Int.ofNat n : ℤ) + (0 : ℕ)) (t + (0 : ℕ)) e =
          adamsDCast T ((ofNat_succ_eq n).symm.trans (congrArg (· + 1) heq0.symm)) hteq0.symm
            (adamsTowerDelta T n t e') := by
        have hg : ∀ {s₁ s₂ t₁ t₂ : ℤ} (hs : s₁ = s₂) (ht : t₁ = t₂) (u : adamsE T s₁ t₁),
            adamsK T s₁ t₁ u = (adamsDCast T (congrArg (· + 1) hs.symm) ht.symm).toFun
              ((adamsK T s₂ t₂) ((adamsECast T hs ht).toFun u)) := by rintro _ _ _ _ rfl rfl _; rfl
        rw [hg heq0 hteq0 e]
        exact adamsDCast_trans T (ofNat_succ_eq n).symm (congrArg (· + 1) heq0.symm) rfl hteq0.symm
          (adamsTowerDelta T n t e')
      change (∃ x, adamsJ T (Int.ofNat n) t x = e) ↔ adamsK T ((Int.ofNat n : ℤ) + (0 : ℕ)) (t + (0 : ℕ)) e = 0
      have hker : adamsK T ((Int.ofNat n : ℤ) + (0 : ℕ)) (t + (0 : ℕ)) e = 0 ↔
          kanSpectrumHofibDelta (T.map n) (t - 1) (kanStableCast rfl (sub_add_cancel t 1).symm e') = 0 := by
        rw [hK]; simp only [adamsTowerDelta, hofibShiftDelta, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom,
          map_eq_zero_iff _ (adamsDCast T _ _).injective, map_eq_zero_iff _ (kanStableCast _ _).injective,
          map_eq_zero_iff _ (shiftSpectrumPiEquiv _ _).symm.injective]
      rw [hker, kanStable_exact_at_target]
      have hmap_cast : ∀ {k₁ k₂ : ℤ} (hk : k₁ = k₂) (a : kanStableHomotopyGroup (T.stage n) k₁),
          kanStableCast rfl hk ((T.map n).inducedHom k₁ a) = (T.map n).inducedHom k₂ (kanStableCast rfl hk a) := by
        rintro _ _ rfl _; rfl
      refine ⟨fun ⟨x, hx⟩ => ⟨kanStableCast rfl (sub_add_cancel t 1).symm x, ?_⟩,
        fun ⟨x', hx'⟩ => ⟨kanStableCast rfl (sub_add_cancel t 1) x', (adamsECast T heq0 hteq0).injective ?_⟩⟩
      · dsimp only [e']; rw [← hmap_cast (sub_add_cancel t 1).symm x, ← hx]
        change kanStableCast rfl _ _ = kanStableCast rfl _ (adamsECast T heq0 hteq0 (adamsECast T heq0.symm hteq0.symm _))
        rw [adamsECast_trans]; rfl
      · change adamsECast T heq0 hteq0 (adamsECast T heq0.symm hteq0.symm ((T.map n).inducedHom t _)) = e'
        rw [adamsECast_trans]
        change (T.map n).inducedHom t (kanStableCast rfl (sub_add_cancel t 1) x') = e'
        rw [← hmap_cast (sub_add_cancel t 1) x', hx', kanStableCast_trans, kanStableCast_refl]
    | negSucc n =>
      have hsub := adamsE_neg_subsingleton T (Int.negSucc n + (0 : ℕ)) (t + (0 : ℕ)) (by simp [Int.negSucc_lt_zero])
      change (∃ x, adamsJ T (Int.negSucc n) t x = e) ↔ adamsK T (Int.negSucc n + (0 : ℕ)) (t + (0 : ℕ)) e = 0
      exact ⟨fun _ => by rw [hsub.elim e 0, map_zero], fun _ => ⟨0, hsub.elim _ _⟩⟩
  exact_ki s t := by
    ext x; cases s with
    | ofNat n =>
      change (∃ e, adamsK T (Int.ofNat n) (t + 1) e = x) ↔ adamsI T (Int.ofNat n) t x = 0
      change _ ↔ (kanSpectrumHofibProj (T.map n)).inducedHom t
        (shiftSpectrumPiEquiv (kanSpectrumHofib (T.map n)) t
          (kanStableCast (T.stage_succ n) rfl (adamsDCast T (ofNat_succ_eq n) rfl x))) = 0
      rw [kanStable_exact_at_hofib]
      have heqt : t + 1 - 1 = t := by omega
      have hstep : ∀ e : kanStableHomotopyGroup (genEMKanSpectrum (T.mult n)) (t + 1),
          shiftSpectrumPiEquiv (kanSpectrumHofib (T.map n)) t
            (kanStableCast (T.stage_succ n) rfl (adamsDCast T (ofNat_succ_eq n) rfl
              (adamsDCast T (ofNat_succ_eq n).symm rfl (adamsTowerDelta T n (t + 1) e)))) =
          kanSpectrumHofibDelta (T.map n) t e := fun e => by
        rw [adamsDCast_trans]
        change shiftSpectrumPiEquiv _ t (kanStableCast (T.stage_succ n) rfl (kanStableCast (T.stage_succ n).symm rfl
          (kanStableCast rfl (sub_add_cancel (t + 1) 1) ((shiftSpectrumPiEquiv _ (t + 1 - 1)).symm
            (kanSpectrumHofibDelta (T.map n) (t + 1 - 1) (kanStableCast rfl (sub_add_cancel (t + 1) 1).symm e)))))) = _
        rw [kanStableCast_trans, kanStableCast_refl, shiftPiEquiv_cast heqt, AddEquiv.apply_symm_apply,
          ← hofibDelta_cast (T.map n) heqt, kanStableCast_trans, kanStableCast_refl]
      exact ⟨fun ⟨e, he⟩ => ⟨e, (hstep e).symm.trans (by rw [← he]; rfl)⟩,
        fun ⟨e, he⟩ => ⟨e, (adamsDCast T (ofNat_succ_eq n) rfl).injective
          ((kanStableCast (T.stage_succ n) rfl).injective
            ((shiftSpectrumPiEquiv (kanSpectrumHofib (T.map n)) t).injective ((hstep e).trans he)))⟩⟩
    | negSucc n =>
      have hinj := (adamsI_neg_bijective T n t).1
      change (∃ e, adamsK T (Int.negSucc n) (t + 1) e = x) ↔ adamsI T (Int.negSucc n) t x = 0
      exact ⟨fun ⟨e, he⟩ => (map_eq_zero_iff _ hinj).mpr ((Subsingleton.elim e 0 ▸ he).symm.trans (map_zero _)),
        fun hx => ⟨0, by rw [map_zero, (map_eq_zero_iff _ hinj).mp hx]⟩⟩

lemma adamsExactCouple_isHalfPlane {E : Spectrum} (T : AdamsTower E) :
    IsHalfPlane (adamsExactCouple T) := fun s hs t => adamsE_neg_subsingleton T s t hs

lemma adamsExactCouple_isTwoTorsionE1 {E : Spectrum} (T : AdamsTower E) :
    IsTwoTorsionE1 (adamsExactCouple T) := fun s t e => by
  cases s with
  | ofNat n => exact genEMKanSpectrum_two_smul_eq_zero (T.mult n) t e
  | negSucc n => exact (adamsE_neg_subsingleton T (Int.negSucc n) t (Int.negSucc_lt_zero n)).elim _ _

/-- Canonical abutment isomorphism `D^{0, n} ≃+ π_n^s(E)`. -/
def adamsAbutmentEquiv {E : Spectrum} (T : AdamsTower E) (n : ℤ) :
    (adamsExactCouple T).D 0 n ≃+ stableHomotopyGroup E n :=
  (AddEquiv.ofBijective (T.stage0Right.inducedHom n) (T.stage0Right_pi n)).symm.trans
    ((AddEquiv.ofBijective (T.stage0Left.inducedHom n) (T.stage0Left_pi n)).trans
      (singSpectrumStableHomotopyEquiv E n))

/-- Canonical abutment homomorphism `D^{0, n} →+ π_n^s(E)`. -/
def adamsAbutmentMap {E : Spectrum} (T : AdamsTower E) (n : ℤ) :
    (adamsExactCouple T).D 0 n →+ stableHomotopyGroup E n := (adamsAbutmentEquiv T n).toAddMonoidHom
theorem adamsAbutmentMap_bijective {E : Spectrum} (T : AdamsTower E) (n : ℤ) :
    Function.Bijective (adamsAbutmentMap T n) := (adamsAbutmentEquiv T n).bijective
/-- Adams filtration subgroup `F^s π_n^s(E) = im(D^{s, n+s} → D^{0, n} ≃ π_n^s(E))`. -/
def adamsFiltration {E : Spectrum} (T : AdamsTower E) (n : ℤ) (s : ℕ) :
    AddSubgroup (stableHomotopyGroup E n) := (filtration (adamsExactCouple T) n s).toAddSubgroup.map (adamsAbutmentMap T n)
/-- Associated graded filtration map `F^s π_n^s(E) / F^{s+1} π_n^s(E) →ₗ[ℤ] E_∞^{s, n+s}`. -/
def adamsFiltrationMap {E : Spectrum} (T : AdamsTower E) (n : ℤ) (s : ℕ) :
    filtrationGraded (adamsExactCouple T) n s →ₗ[ℤ] pageEInfty (adamsExactCouple T) (s : ℤ) (n + s) :=
  filtrationToEInfty (adamsExactCouple T) n s

end TowerAndExactCouple

/-! ### 3. Realized Free `𝒜`-Resolution and `E₂`-Page Identification -/

section E2Identification

/-- Two-sided `AHom` inverse of a degreewise-bijective `AHom`. -/
def aHomInvOfBij {M N : GradedAModule} (f : AHom M N) (hf : ∀ d, Function.Bijective (f.toFun d)) :
    AHom N M where
  toFun d := (LinearEquiv.ofBijective (f.toFun d) (hf d)).symm.toLinearMap
  map_actA p q a y := by
    apply (hf (q + p)).1
    have h1 := (LinearEquiv.ofBijective (f.toFun (q + p)) (hf (q + p))).apply_symm_apply (N.actA p q a y)
    have h2 := (LinearEquiv.ofBijective (f.toFun q) (hf q)).apply_symm_apply y
    exact h1.trans ((congrArg (N.actA p q a) h2.symm).trans (f.map_actA p q a _).symm)
lemma aHomInvOfBij_comp {M N : GradedAModule} (f : AHom M N) (hf : ∀ d, Function.Bijective (f.toFun d)) :
    (aHomInvOfBij f hf).comp f = AHom.id M :=
  AHom.ext (funext fun d => LinearMap.ext fun x => (LinearEquiv.ofBijective (f.toFun d) (hf d)).symm_apply_apply x)
lemma comp_aHomInvOfBij {M N : GradedAModule} (f : AHom M N) (hf : ∀ d, Function.Bijective (f.toFun d)) :
    f.comp (aHomInvOfBij f hf) = AHom.id N :=
  AHom.ext (funext fun d => LinearMap.ext fun y => (LinearEquiv.ofBijective (f.toFun d) (hf d)).apply_symm_apply y)
/-- Canonical `𝒜`-module isomorphism `H^*(stage 0; 𝔽₂) ⟶ H^*(E; 𝔽₂)` of an Adams tower. -/
def stage0ToSpecCoh {E : Spectrum} (T : AdamsTower E) :
    AHom (kanSpectrumMod2Cohomology (T.stage 0)) (spectrumMod2Cohomology E) :=
  (aHomInvOfBij (kanSpectrumMod2CohomologyMap T.stage0Left) T.stage0Left_coh).comp
    (kanSpectrumMod2CohomologyMap T.stage0Right)
lemma stage0ToSpecCoh_bijective {E : Spectrum} (T : AdamsTower E) (d : ℕ) :
    Function.Bijective ((stage0ToSpecCoh T).toFun d) :=
  (LinearEquiv.ofBijective _ (T.stage0Left_coh d)).symm.bijective.comp (T.stage0Right_coh d)
private lemma genEMEval_inv_apply (g : ℕ → ℕ) (d : ℕ)
    (x : (kanSpectrumMod2Cohomology (genEMKanSpectrum g)).carrier d) :
    (genEMFreeAFTypeEval g).toFun d ((genEMFreeAFTypeEvalInv g).toFun d x) = x :=
  LinearMap.congr_fun (congrFun (congrArg AHom.toFun (genEMFreeAFTypeEval_comp_inv g)) d) x
private lemma genEMInv_eval_apply (g : ℕ → ℕ) (d : ℕ) (x : (freeAFType g).carrier d) :
    (genEMFreeAFTypeEvalInv g).toFun d ((genEMFreeAFTypeEval g).toFun d x) = x :=
  LinearMap.congr_fun (congrFun (congrArg AHom.toFun (genEMFreeAFTypeEvalInv_comp g)) d) x

/-- The global free `𝒜`-resolution of `H^*(E; 𝔽₂)` realized by an Adams tower `T`. -/
def adamsTowerRes {E : Spectrum} (T : AdamsTower E) :
    GlobalFreeAResolution (spectrumMod2Cohomology E) where
  gens := T.mult
  d0 := (stage0ToSpecCoh T).comp ((kanSpectrumMod2CohomologyMap (T.map 0)).comp (genEMFreeAFTypeEval (T.mult 0)))
  d s := (genEMFreeAFTypeEvalInv (T.mult s)).comp
    ((T.connectCoh s).comp ((kanSpectrumMod2CohomologyMap (T.map (s + 1))).comp (genEMFreeAFTypeEval (T.mult (s + 1)))))
  d0_surj t :=
    ((stage0ToSpecCoh_bijective T t).2).comp ((T.map_coh_surj 0 t).comp (genEMFreeAFTypeEval_bijective (T.mult 0) t).2)
  exact_zero t := by
    ext x; constructor
    · rintro ⟨y, rfl⟩; rw [LinearMap.mem_ker]
      change (stage0ToSpecCoh T).toFun t ((kanSpectrumMod2CohomologyMap (T.map 0)).toFun t
        ((genEMFreeAFTypeEval (T.mult 0)).toFun t ((genEMFreeAFTypeEvalInv (T.mult 0)).toFun t
          ((T.connectCoh 0).toFun t ((kanSpectrumMod2CohomologyMap (T.map 1)).toFun t
            ((genEMFreeAFTypeEval (T.mult 1)).toFun t y)))))) = 0
      rw [genEMEval_inv_apply]
      have hmem : (T.connectCoh 0).toFun t ((kanSpectrumMod2CohomologyMap (T.map 1)).toFun t
          ((genEMFreeAFTypeEval (T.mult 1)).toFun t y)) ∈
          LinearMap.ker ((kanSpectrumMod2CohomologyMap (T.map 0)).toFun t) := by
        rw [← T.coh_exact 0 t]; exact ⟨_, rfl⟩
      rw [LinearMap.mem_ker.mp hmem, map_zero]
    · intro hx
      have hker : (genEMFreeAFTypeEval (T.mult 0)).toFun t x ∈
          LinearMap.ker ((kanSpectrumMod2CohomologyMap (T.map 0)).toFun t) :=
        (map_eq_zero_iff _ (stage0ToSpecCoh_bijective T t).1).mp hx
      rw [← T.coh_exact 0 t] at hker; rcases hker with ⟨u, hu⟩
      obtain ⟨v, hv⟩ := (T.map_coh_surj 1 t) u
      obtain ⟨w, hw⟩ := (genEMFreeAFTypeEval_bijective (T.mult 1) t).2 v
      exact ⟨w, by
        change (genEMFreeAFTypeEvalInv (T.mult 0)).toFun t ((T.connectCoh 0).toFun t
          ((kanSpectrumMod2CohomologyMap (T.map 1)).toFun t ((genEMFreeAFTypeEval (T.mult 1)).toFun t w))) = x
        rw [hw, hv, hu, genEMInv_eval_apply]⟩
  exact_succ s t := by
    ext x; constructor
    · rintro ⟨y, rfl⟩; rw [LinearMap.mem_ker]
      change (genEMFreeAFTypeEvalInv (T.mult s)).toFun t ((T.connectCoh s).toFun t
        ((kanSpectrumMod2CohomologyMap (T.map (s + 1))).toFun t
          ((genEMFreeAFTypeEval (T.mult (s + 1))).toFun t ((genEMFreeAFTypeEvalInv (T.mult (s + 1))).toFun t
            ((T.connectCoh (s + 1)).toFun t ((kanSpectrumMod2CohomologyMap (T.map (s + 2))).toFun t
              ((genEMFreeAFTypeEval (T.mult (s + 2))).toFun t y))))))) = 0
      rw [genEMEval_inv_apply]
      have hmem : (T.connectCoh (s + 1)).toFun t ((kanSpectrumMod2CohomologyMap (T.map (s + 2))).toFun t
          ((genEMFreeAFTypeEval (T.mult (s + 2))).toFun t y)) ∈
          LinearMap.ker ((kanSpectrumMod2CohomologyMap (T.map (s + 1))).toFun t) := by
        rw [← T.coh_exact (s + 1) t]; exact ⟨_, rfl⟩
      rw [LinearMap.mem_ker.mp hmem, map_zero, map_zero]
    · intro hx
      have hinv_inj : Function.Injective ((genEMFreeAFTypeEvalInv (T.mult s)).toFun t) := fun a b hab => by
        have := congrArg ((genEMFreeAFTypeEval (T.mult s)).toFun t) hab
        rwa [genEMEval_inv_apply, genEMEval_inv_apply] at this
      have hker : (genEMFreeAFTypeEval (T.mult (s + 1))).toFun t x ∈
          LinearMap.ker ((kanSpectrumMod2CohomologyMap (T.map (s + 1))).toFun t) :=
        (map_eq_zero_iff _ (T.connectCoh_inj s t)).mp ((map_eq_zero_iff _ hinv_inj).mp hx)
      rw [← T.coh_exact (s + 1) t] at hker; rcases hker with ⟨u, hu⟩
      obtain ⟨v, hv⟩ := (T.map_coh_surj (s + 2) t) u
      obtain ⟨w, hw⟩ := (genEMFreeAFTypeEval_bijective (T.mult (s + 2)) t).2 v
      exact ⟨w, by
        change (genEMFreeAFTypeEvalInv (T.mult (s + 1))).toFun t ((T.connectCoh (s + 1)).toFun t
          ((kanSpectrumMod2CohomologyMap (T.map (s + 2))).toFun t ((genEMFreeAFTypeEval (T.mult (s + 2))).toFun t w))) = x
        rw [hw, hv, hu, genEMInv_eval_apply]⟩

private def adamsE1Equiv {E : Spectrum} (T : AdamsTower E) (s t : ℕ) :
    (adamsExactCouple T).E (s : ℤ) (t : ℤ) ≃+
      AHom (freeAFType ((adamsTowerRes T).gens s)) (suspendA t trivialAModule) :=
  genEMPiEquivAHom ((adamsTowerRes T).gens s) t

private lemma adamsE1_dOut {E : Spectrum} (T : AdamsTower E) (s t : ℕ)
    (e : (adamsExactCouple T).E (s : ℤ) (t : ℤ)) :
    adamsE1Equiv T (s + 1) t
      ((adamsExactCouple T).eCast (by omega : (s : ℤ) + 1 + (0 : ℕ) = ((s + 1 : ℕ) : ℤ)) (by omega)
        ((adamsExactCouple T).dOut (s : ℤ) (t : ℤ) e)) =
      homPullbackA (K := suspendA t trivialAModule) ((adamsTowerRes T).d s) (adamsE1Equiv T s t e) := by
  let e' : kanStableHomotopyGroup (genEMKanSpectrum (T.mult s)) (t : ℤ) := e
  have hL : (adamsExactCouple T).eCast (by omega : (s : ℤ) + 1 + (0 : ℕ) = ((s + 1 : ℕ) : ℤ)) (by omega)
      ((adamsExactCouple T).dOut (s : ℤ) (t : ℤ) e) =
      (T.map (s + 1)).inducedHom (t : ℤ) (adamsTowerDelta T s (t : ℤ) e') := by
    have hg : ∀ {s₁ s₂ : ℤ} (hs : s₁ = s₂) (u : adamsD T s₁ (t : ℤ)),
        adamsJ T s₁ (t : ℤ) u =
          adamsECast T (congrArg (fun x : ℤ => x + (0 : ℕ)) hs.symm) rfl (adamsJ T s₂ (t : ℤ) (adamsDCast T hs rfl u)) := by
      rintro _ _ rfl _; rfl
    have hec : ∀ {s₁ s₂ t₁ t₂ : ℤ} (hs : s₁ = s₂) (ht : t₁ = t₂) (u : (adamsExactCouple T).E s₁ t₁),
        (adamsExactCouple T).eCast hs ht u = adamsECast T hs ht u := by rintro _ _ _ _ rfl rfl _; rfl
    rw [hec]
    have hs1 : (s : ℤ) + 1 = ((s + 1 : ℕ) : ℤ) := by omega
    have hs2 : ((s + 1 : ℕ) : ℤ) + (0 : ℕ) = ((s + 1 : ℕ) : ℤ) := add_zero _
    have hs3 : (s : ℤ) + 1 + (0 : ℕ) = ((s + 1 : ℕ) : ℤ) := by omega
    have ht0 : (t : ℤ) + (0 : ℕ) = (t : ℤ) := add_zero _
    change adamsECast T hs3 ht0 (adamsJ T ((s : ℤ) + 1) (t : ℤ) (adamsK T (s : ℤ) (t : ℤ) e')) = _
    rw [hg hs1, adamsECast_trans]
    change adamsECast T hs2 ht0 (adamsECast T hs2.symm ht0.symm ((T.map (s + 1)).inducedHom (t : ℤ)
      (adamsDCast T hs1 rfl (adamsDCast T hs1.symm rfl (adamsTowerDelta T s (t : ℤ) e'))))) = _
    rw [adamsDCast_trans, adamsECast_trans]; rfl
  change genEMPiEquivAHom (T.mult (s + 1)) t _ =
    homPullbackA (K := suspendA t trivialAModule) ((adamsTowerRes T).d s) (genEMPiEquivAHom (T.mult s) t e')
  rw [hL, genEMPiEquivAHom_apply, genEMPiEquivAHom_apply,
    ← kanSpectrumPairingAHom_natural (T.map (s + 1)) t (adamsTowerDelta T s (t : ℤ) e')]
  have hpair : kanSpectrumPairingAHom (T.stage (s + 1)) t (adamsTowerDelta T s (t : ℤ) e') =
      (kanSpectrumPairingAHom (genEMKanSpectrum (T.mult s)) t e').comp (T.connectCoh s) := by
    apply AHom.ext; funext d; apply LinearMap.ext; intro u; funext _ _
    show (if hd : d = t then kanSpectrumPairing (T.stage (s + 1)) t (hd ▸ u) (adamsTowerDelta T s (t : ℤ) e') else 0) =
      if hd : d = t then kanSpectrumPairing (genEMKanSpectrum (T.mult s)) t (hd ▸ (T.connectCoh s).toFun d u) e' else 0
    split_ifs with hd
    · subst hd; exact (T.connectCoh_pairing s d u e').symm
    · rfl
  rw [hpair]; apply AHom.ext; funext d; apply LinearMap.ext; intro x
  change (kanSpectrumPairingAHom (genEMKanSpectrum (T.mult s)) t e').toFun d _ =
    (kanSpectrumPairingAHom (genEMKanSpectrum (T.mult s)) t e').toFun d
      ((genEMFreeAFTypeEval (T.mult s)).toFun d ((genEMFreeAFTypeEvalInv (T.mult s)).toFun d _))
  rw [genEMEval_inv_apply]; rfl

private def quotAddEquivOfEquiv {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (S : AddSubgroup A) (T : AddSubgroup B) (e : A ≃+ B) (h : ∀ a, a ∈ S ↔ e a ∈ T) :
    (A ⧸ S) ≃+ (B ⧸ T) :=
  let fwd : (A ⧸ S) →+ (B ⧸ T) :=
    QuotientAddGroup.lift S ((QuotientAddGroup.mk' T).comp e.toAddMonoidHom) fun a ha =>
      (QuotientAddGroup.eq_zero_iff (e a)).mpr ((h a).mp ha)
  let bwd : (B ⧸ T) →+ (A ⧸ S) :=
    QuotientAddGroup.lift T ((QuotientAddGroup.mk' S).comp e.symm.toAddMonoidHom) fun b hb =>
      (QuotientAddGroup.eq_zero_iff (e.symm b)).mpr ((h (e.symm b)).mpr (by rwa [e.apply_symm_apply]))
  { toFun := fwd, invFun := bwd, map_add' := map_add fwd
    left_inv := fun q => QuotientAddGroup.induction_on q fun a => congrArg QuotientAddGroup.mk (e.symm_apply_apply a)
    right_inv := fun q => QuotientAddGroup.induction_on q fun b => congrArg QuotientAddGroup.mk (e.apply_symm_apply b) }

/-- Canonical `E₂`-page isomorphism against the realized Adams resolution `adamsTowerRes T`. -/
def adamsE2EquivTowerRes {E : Spectrum} (T : AdamsTower E) (s t : ℕ) :
    (adamsExactCouple T).pageE 2 (s : ℤ) (t : ℤ) ≃+
      globalResExt (adamsTowerRes T) trivialAModule s t := by
  let C := adamsExactCouple T
  have hZ : ∀ e : C.E (s : ℤ) (t : ℤ), e ∈ C.derivedZ (s : ℤ) (t : ℤ) ↔
      adamsE1Equiv T s t e ∈ globalResExtKer (adamsTowerRes T) trivialAModule s t := fun e => by
    change C.dOut (s : ℤ) (t : ℤ) e = 0 ↔
      homPullbackA (K := suspendA t trivialAModule) ((adamsTowerRes T).d s) (adamsE1Equiv T s t e) = 0
    rw [← adamsE1_dOut T s t e, map_eq_zero_iff _ (adamsE1Equiv T (s + 1) t).injective,
      map_eq_zero_iff _ (C.eCast _ _).injective]
  have hB : ∀ e : C.E (s : ℤ) (t : ℤ), e ∈ C.derivedB (s : ℤ) (t : ℤ) ↔
      adamsE1Equiv T s t e ∈ globalResExtBdry (adamsTowerRes T) trivialAModule s t := fun e => by
    cases s with
    | zero =>
      have hsub : Subsingleton (C.E ((0 : ℤ) - 1 - (0 : ℕ)) ((t : ℤ) - (0 : ℕ))) :=
        adamsE_neg_subsingleton T ((0 : ℤ) - 1 - (0 : ℕ)) ((t : ℤ) - (0 : ℕ)) (by omega)
      change (∃ u, C.dIn 0 (t : ℤ) u = e) ↔ adamsE1Equiv T 0 t e = 0
      exact ⟨fun ⟨u, hu⟩ => by rw [← hu, hsub.elim u 0, map_zero, map_zero],
        fun he => ⟨0, by rw [map_zero, (map_eq_zero_iff _ (adamsE1Equiv T 0 t).injective).mp he]⟩⟩
    | succ s' =>
      change (∃ u, C.dIn ((s' + 1 : ℕ) : ℤ) (t : ℤ) u = e) ↔
        ∃ φ, homPullbackA (K := suspendA t trivialAModule) ((adamsTowerRes T).d s') φ = adamsE1Equiv T (s' + 1) t e
      constructor
      · rintro ⟨u, rfl⟩
        let u' : C.E (s' : ℤ) (t : ℤ) := C.eCast (by omega) (by omega) u
        refine ⟨adamsE1Equiv T s' t u', ?_⟩
        rw [← adamsE1_dOut T s' t u']; congr 1
        change C.eCast _ _ (C.dOut (s' : ℤ) (t : ℤ) (C.eCast _ _ u)) = C.eCast _ _ (C.dOut _ _ u)
        rw [C.dOut_eCast, C.eCast_eCast]
      · rintro ⟨φ, hφ⟩
        let u' : C.E (s' : ℤ) (t : ℤ) := (adamsE1Equiv T s' t).symm φ
        refine ⟨C.eCast (by omega) (by omega) u', (adamsE1Equiv T (s' + 1) t).injective ?_⟩
        have h1 : C.dIn ((s' + 1 : ℕ) : ℤ) (t : ℤ) (C.eCast (by omega) (by omega) u') =
            C.eCast (by omega) (by omega) (C.dOut (s' : ℤ) (t : ℤ) u') := by
          change C.eCast _ _ (C.dOut _ _ (C.eCast _ _ u')) = _; rw [C.dOut_eCast, C.eCast_eCast]
        rw [h1, adamsE1_dOut T s' t u', (adamsE1Equiv T s' t).apply_symm_apply, hφ]
  let eqZ : C.derivedZ (s : ℤ) (t : ℤ) ≃+ globalResExtKer (adamsTowerRes T) trivialAModule s t :=
    { toFun := fun x => ⟨adamsE1Equiv T s t x.1, (hZ x.1).mp x.2⟩
      invFun := fun y => ⟨(adamsE1Equiv T s t).symm y.1, (hZ _).mpr (by rw [(adamsE1Equiv T s t).apply_symm_apply]; exact y.2)⟩
      left_inv := fun x => Subtype.ext ((adamsE1Equiv T s t).symm_apply_apply x.1)
      right_inv := fun y => Subtype.ext ((adamsE1Equiv T s t).apply_symm_apply y.1)
      map_add' := fun x y => Subtype.ext (map_add (adamsE1Equiv T s t) x.1 y.1) }
  exact quotAddEquivOfEquiv
    (Submodule.comap (C.derivedZ (s : ℤ) (t : ℤ)).subtype (C.derivedB (s : ℤ) (t : ℤ))).toAddSubgroup
    (Submodule.comap (globalResExtKer (adamsTowerRes T) trivialAModule s t).subtype
      (globalResExtBdry (adamsTowerRes T) trivialAModule s t)).toAddSubgroup
    eqZ (fun ⟨x, _⟩ => hB x)

/-- Canonical `E₂`-page isomorphism against ANY `GlobalFreeAResolution (spectrumMod2Cohomology E)`. -/
def adamsE2EquivOfRes {E : Spectrum} (T : AdamsTower E)
    (P : GlobalFreeAResolution (spectrumMod2Cohomology E)) (s t : ℕ) :
    (adamsExactCouple T).pageE 2 (s : ℤ) (t : ℤ) ≃+ globalResExt P trivialAModule s t :=
  (adamsE2EquivTowerRes T s t).trans
    (global_ext_resolution_independent (adamsTowerRes T) P trivialAModule s t).toAddEquiv

/-- Concrete sanity check: `shiftSpectrumPiEquiv` acts on `hF2KanSpectrum` producing nontrivial `π_1^s(Σ H𝔽₂)`. -/
theorem adamsTowerCore_sanity :
    Nontrivial (kanStableHomotopyGroup (shiftSpectrum hF2KanSpectrum) 1) := by
  let e := shiftSpectrumPiEquiv hF2KanSpectrum 0
  obtain ⟨x, y, hxy⟩ := kanSpectrumGenEM_sanity.1
  exact ⟨e.symm x, e.symm y, fun h => hxy (e.symm.injective h)⟩

end E2Identification

end SymmetryPhysics.Topology.GeometricBordism.AdamsTowerCore
