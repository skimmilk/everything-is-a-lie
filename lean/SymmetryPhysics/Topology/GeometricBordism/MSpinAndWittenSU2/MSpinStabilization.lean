/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.MSpinRangeStability
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.MSpinFiniteType
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.AdamsTowerCore

/-!
# Stable Range, Finite-Type Spectra, and `Ω₅^{Spin}(ℍℙ^n) ≃+ π₅^s((ℍℙ^n)_+ ∧ MSpin)`

Combines geometric `Spin` bordism range stability (`MSpinRangeStability`), levelwise finite
generation (`MSpinFiniteType`), and connectivity (`MSpinSpectrum`) to establish:

1. **Stabilization bijectivity (`hpSmashMSpin_stepHom_bijective`, `mspin_stepHom_bijective`):**
   for all `d r : ℕ` with `d + 3 ≤ stableShift (d : ℤ) + r`, `spectrumStepHom` is bijective for
   both `hpSmashMSpinSpectrum n` and `mspinSpectrum`.
2. **Finite-type spectra (`isFiniteTypeSpectrum_hpSmashMSpin`, `isFiniteTypeSpectrum_mspin`):**
   both `hpSmashMSpinSpectrum n` and `mspinSpectrum` satisfy `IsFiniteTypeSpectrum` (finitely
   generated `ℤ`-module in every integer stem `z : ℤ`).
3. **Geometric-to-stable 5-bordism equivalence (`mspinThetaBordismToStableEquiv`):**
   for every `k ≥ 8`, `N ≥ k + 10`, `m ≥ 8`, and `n : ℕ`, an additive isomorphism
   `ThetaBordismGroup 5 k N _ _ (spinStructure k N m) (QuatProjManifold n) ≃+
     stableHomotopyGroup (hpSmashMSpinSpectrum n) 5`,
   together with a concrete non-vacuous sanity check at `n = 2`.
-/

noncomputable section

open Function
open scoped Classical
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
open SymmetryPhysics.Topology.GeometricBordism.StableHomotopy
open SymmetryPhysics.Topology.GeometricBordism.Theta
open SymmetryPhysics.Topology.GeometricBordism.QuatProj
open SymmetryPhysics.Topology.GeometricBordism.MSpinSpec
open SymmetryPhysics.Topology.GeometricBordism.MSpinFiniteType
open SymmetryPhysics.Topology.GeometricBordism.AdamsTowerCore

namespace SymmetryPhysics.Topology.GeometricBordism.MSpinStabilization

/-! ### 1. Stabilization Bijectivity for `(ℍℙ^n)_+ ∧ MSpin` and `MSpin` -/

section StepBijectivity

private def piDegEquiv {m₁ m₂ : ℕ} (h : m₁ = m₂) {X : Type*} [TopologicalSpace X] {x₀ : X} :
    PointedHomotopyGroup m₁ X x₀ ≃ PointedHomotopyGroup m₂ X x₀ := by
  subst h; exact Equiv.refl _

private lemma piDegEquiv_spectrumStep (E : Spectrum) (z : ℤ) (r b : ℕ)
    (hab : stableDeg z + r = b) [Nonempty (Fin b)] [Nontrivial (Fin (b + 1))]
    (x : spectrumLevelGroup E z r) :
    piDegEquiv (congrArg (· + 1) hab) (spectrumStepHom E z r x) =
      inducedAddHom (b + 1) (E.structMap (stableShift z + r)) (E.structMap_base (stableShift z + r))
        (suspHomotopyHom b (E.base (stableShift z + r)) (piDegEquiv hab x)) := by
  have h1 : ∀ {a : ℕ} (h : a = b) [Nonempty (Fin a)] [Nontrivial (Fin (a + 1))]
      (y : PointedHomotopyGroup a (E.space (stableShift z + r)) (E.base (stableShift z + r))),
      piDegEquiv (congrArg (· + 1) h)
          (inducedAddHom (a + 1) (E.structMap (stableShift z + r)) (E.structMap_base (stableShift z + r))
            (suspHomotopyHom a (E.base (stableShift z + r)) y)) =
        inducedAddHom (b + 1) (E.structMap (stableShift z + r)) (E.structMap_base (stableShift z + r))
          (suspHomotopyHom b (E.base (stableShift z + r)) (piDegEquiv h y)) := by
    intro a h _ _ y; subst h; rfl
  have : Nonempty (Fin (stableDeg z + r)) := fin_nonempty_of_one_le (by have := two_le_stableDeg z; omega)
  have : Nontrivial (Fin (stableDeg z + r + 1)) := fin_nontrivial_of_two_le (by have := two_le_stableDeg z; omega)
  exact h1 hab x

private def piDegIndexCast (E : Spectrum) {m₁ m₂ i₁ i₂ : ℕ} (hm : m₁ = m₂) (hi : i₁ = i₂)
    [Nontrivial (Fin m₁)] [Nontrivial (Fin m₂)] :
    PointedHomotopyGroup m₁ (E.space i₁) (E.base i₁) ≃+
      PointedHomotopyGroup m₂ (E.space i₂) (E.base i₂) := by
  subst hm; subst hi; exact AddEquiv.refl _

private lemma stableDeg_add_eq (d r : ℕ) :
    stableDeg (d : ℤ) + r = d + (stableShift (d : ℤ) + r) := by
  have h := stableDeg_sub_stableShift (d : ℤ)
  omega

private lemma inducedAddHom_congr_map {m : ℕ} [Nontrivial (Fin m)] {X Y : Type*}
    [TopologicalSpace X] [TopologicalSpace Y] {x₀ : X} {y₀ : Y}
    {f g : C(X, Y)} (hfg : f = g) (hf : f x₀ = y₀) (hg : g x₀ = y₀)
    (z : PointedHomotopyGroup m X x₀) :
    inducedAddHom m f hf z = inducedAddHom m g hg z := by
  subst hfg; rfl

private lemma halfSmashMTheta_stepHom_bijective
    (ambientDim : ℕ → ℕ) (theta : ∀ k, TangentialStructure k (ambientDim k))
    [∀ k, SOEquivariantStructure (theta k)]
    (ambientDim_step : ∀ k, ambientDim k + 1 ≤ ambientDim (k + 1))
    (stabHom : ∀ k, TangentialHom (padStructure (theta k).stabilize (ambientDim_step k)) (theta (k + 1)))
    (X : Type) [TopologicalSpace X]
    (d r : ℕ) (h2 : 2 ≤ d + (stableShift (d : ℤ) + r))
    (hN2 : d + (stableShift (d : ℤ) + r) + 2 ≤ ambientDim (stableShift (d : ℤ) + r))
    (hbij : Bijective (thetaStabilizeHom h2 hN2 (ambientDim_step (stableShift (d : ℤ) + r))
      X (stabHom (stableShift (d : ℤ) + r)))) :
    Bijective (spectrumStepHom (halfSmashSpectrum X
      (mthetaSpectrum ⟨ambientDim, theta, ambientDim_step, stabHom⟩)) (d : ℤ) r) := by
  let D : TangentialSpectrumData := ⟨ambientDim, theta, ambientDim_step, stabHom⟩
  set k := stableShift (d : ℤ) + r
  have hdeg : stableDeg (d : ℤ) + r = d + k := stableDeg_add_eq d r
  have hNN' : ambientDim k + 1 ≤ ambientDim (k + 1) := ambientDim_step k
  let _ : Nonempty (Fin (d + k)) := fin_nonempty_of_one_le (by omega)
  let _ : Nontrivial (Fin (d + k)) := fin_nontrivial_of_two_le h2
  let _ : Nontrivial (Fin (d + k + 1)) := fin_nontrivial_of_two_le (by omega)
  let f := stabHom k
  let ePTL := thetaPontryaginThomEquiv d k (ambientDim k) h2 hN2 (theta k) X
  let ePTR := thetaPontryaginThomEquiv d (k + 1) (ambientDim (k + 1)) (by omega) (by omega) (theta (k + 1)) X
  let eL : spectrumLevelGroup (halfSmashSpectrum X (mthetaSpectrum D)) (d : ℤ) r ≃
      ThetaBordismGroup d k (ambientDim k) h2 hN2 (theta k) X :=
    (piDegEquiv hdeg).trans ePTL.symm.toEquiv
  let eR : spectrumLevelGroup (halfSmashSpectrum X (mthetaSpectrum D)) (d : ℤ) (r + 1) ≃
      ThetaBordismGroup d (k + 1) (ambientDim (k + 1)) (by omega) (by omega) (theta (k + 1)) X :=
    (piDegEquiv (congrArg (· + 1) hdeg)).trans ePTR.symm.toEquiv
  have hst : (halfSmashSpectrum X (mthetaSpectrum D)).structMap k = halfSmashStructMap X f := by
    apply ContinuousMap.ext; intro w
    induction w using Quotient.inductionOn with | h p =>
    rcases p with ⟨a, s⟩
    induction a using Quotient.inductionOn with | h o =>
    cases o with
    | inr _ => rfl
    | inl xy => rfl
  have hcomm : ∀ x : spectrumLevelGroup (halfSmashSpectrum X (mthetaSpectrum D)) (d : ℤ) r,
      eR (spectrumStepHom (halfSmashSpectrum X (mthetaSpectrum D)) (d : ℤ) r x) =
        thetaStabilizeHom h2 hN2 hNN' X f (eL x) := fun x => by
    set y : PointedHomotopyGroup (d + k) (HalfSmash X (Mθ (theta k)) (mthetaBase (theta k)))
        (halfSmashBasepoint X (Mθ (theta k)) (mthetaBase (theta k))) := piDegEquiv hdeg x
    have hstep := (piDegEquiv_spectrumStep (halfSmashSpectrum X (mthetaSpectrum D)) (d : ℤ) r (d + k) hdeg x).trans
      (inducedAddHom_congr_map hst _ (halfSmashStructMap_base X f) _)
    have h1 := congrArg ePTR.symm hstep
    have heL : ePTL (eL x) = y := ePTL.apply_symm_apply y
    exact h1.trans (congrArg (fun u => ePTR.symm
      (inducedAddHom (d + k + 1) (halfSmashStructMap X f) (halfSmashStructMap_base X f)
        (suspHomotopyHom (d + k) _ u))) heL).symm
  have heq : (spectrumStepHom (halfSmashSpectrum X (mthetaSpectrum D)) (d : ℤ) r : _ → _) =
      eR.symm ∘ thetaStabilizeHom h2 hN2 hNN' X f ∘ eL :=
    funext fun x => eR.eq_symm_apply.mpr (hcomm x)
  rw [heq]
  exact eR.symm.bijective.comp (hbij.comp eL.bijective)

/-- For `d + 3 ≤ stableShift d + r`, the spectrum stabilization step on
`halfSmashSpectrum X mspinSpectrum` in stem `d` is bijective for any space `X`. -/
theorem halfSmashMSpin_stepHom_bijective (X : Type) [TopologicalSpace X]
    (d r : ℕ) (hr : d + 3 ≤ stableShift (d : ℤ) + r) :
    Bijective (spectrumStepHom (halfSmashSpectrum X mspinSpectrum) (d : ℤ) r) := by
  have h2 : 2 ≤ d + (stableShift (d : ℤ) + r) := by omega
  have hN2 : d + (stableShift (d : ℤ) + r) + 2 ≤ mspinAmbientDim (stableShift (d : ℤ) + r) := by
    simp [mspinAmbientDim]; omega
  exact halfSmashMTheta_stepHom_bijective mspinAmbientDim
    (fun k => spinStructure k (mspinAmbientDim k) (mspinSpinorMult k))
    mspinSpectrumData.ambientDim_step
    (fun k => spinStabHom k (mspinAmbientDim k) (mspinAmbientDim (k + 1))
      (mspinSpinorMult k) (mspinSpinorMult (k + 1))
      (mspinSpectrumData.ambientDim_step k) (by simp [mspinSpinorMult]))
    X d r h2 hN2
    (thetaStabilizeHom_spinStabHom_bijective h2 hN2 (mspinSpectrumData.ambientDim_step _)
      (by simp [mspinSpinorMult]) hr X)

/-- For `d + 3 ≤ stableShift d + r`, the spectrum stabilization step on
`hpSmashMSpinSpectrum n` in stem `d` is bijective. -/
theorem hpSmashMSpin_stepHom_bijective (n d r : ℕ) (hr : d + 3 ≤ stableShift (d : ℤ) + r) :
    Bijective (spectrumStepHom (hpSmashMSpinSpectrum n) (d : ℤ) r) :=
  halfSmashMSpin_stepHom_bijective (QuatProjManifold n) d r hr

/-- For `d + 3 ≤ stableShift d + r`, the spectrum stabilization step on `mspinSpectrum` in
stem `d` is bijective. -/
theorem mspin_stepHom_bijective (d r : ℕ) (hr : d + 3 ≤ stableShift (d : ℤ) + r) :
    Bijective (spectrumStepHom mspinSpectrum (d : ℤ) r) := by
  set k := stableShift (d : ℤ) + r
  have hdeg : stableDeg (d : ℤ) + r = d + k := stableDeg_add_eq d r
  have h2 : 2 ≤ d + k := by omega
  have hN2 : d + k + 2 ≤ mspinAmbientDim k := by simp [mspinAmbientDim]; omega
  have hNN' : mspinAmbientDim k + 1 ≤ mspinAmbientDim (k + 1) := mspinSpectrumData.ambientDim_step k
  have hmm' : mspinSpinorMult k ≤ mspinSpinorMult (k + 1) := by simp [mspinSpinorMult]
  let _ : Nonempty (Fin (d + k)) := fin_nonempty_of_one_le (by omega)
  let _ : Nontrivial (Fin (d + k)) := fin_nontrivial_of_two_le h2
  let _ : Nontrivial (Fin (d + k + 1)) := fin_nontrivial_of_two_le (by omega)
  let θ := spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)
  let θ' := spinStructure (k + 1) (mspinAmbientDim (k + 1)) (mspinSpinorMult (k + 1))
  let f := spinStabHom k (mspinAmbientDim k) (mspinAmbientDim (k + 1))
    (mspinSpinorMult k) (mspinSpinorMult (k + 1)) hNN' hmm'
  let eL : spectrumLevelGroup mspinSpectrum (d : ℤ) r ≃
      ThetaBordismGroup d k (mspinAmbientDim k) h2 hN2 θ PUnit.{1} :=
    (piDegEquiv hdeg).trans
      ((halfSmashPUnitPiEquiv (d + k) θ).toEquiv.symm.trans (thetaPontryaginThomEquiv d k (mspinAmbientDim k) h2 hN2 θ PUnit.{1}).toEquiv.symm)
  let eR : spectrumLevelGroup mspinSpectrum (d : ℤ) (r + 1) ≃
      ThetaBordismGroup d (k + 1) (mspinAmbientDim (k + 1)) (by omega) (by omega) θ' PUnit.{1} :=
    (piDegEquiv (congrArg (· + 1) hdeg)).trans
      ((halfSmashPUnitPiEquiv (d + k + 1) θ').toEquiv.symm.trans
        (thetaPontryaginThomEquiv d (k + 1) (mspinAmbientDim (k + 1)) (by omega) (by omega) θ' PUnit.{1}).toEquiv.symm)
  have hhalf_comm : ∀ z : PointedHomotopyGroup (d + k) (HalfSmash PUnit.{1} (Mθ θ) (mthetaBase θ))
      (halfSmashBasepoint PUnit.{1} (Mθ θ) (mthetaBase θ)),
      inducedAddHom (d + k + 1) (thetaStructMap f) (thetaStructMap_base f)
          (suspHomotopyHom (d + k) (mthetaBase θ) (halfSmashPUnitPiEquiv (d + k) θ z)) =
        halfSmashPUnitPiEquiv (d + k + 1) θ'
          (inducedAddHom (d + k + 1) (halfSmashStructMap PUnit.{1} f) (halfSmashStructMap_base PUnit.{1} f)
            (suspHomotopyHom (d + k) (halfSmashBasepoint PUnit.{1} (Mθ θ) (mthetaBase θ)) z)) := fun z => by
    let e := halfSmashPUnitHomeomorph (Mθ θ) (mthetaBase θ)
    let e' := halfSmashPUnitHomeomorph (Mθ θ') (mthetaBase θ')
    have hnat := suspHomotopyHom_natural (y₀ := mthetaBase θ) (d + k) ⟨e, e.continuous⟩ rfl z
    rw [show halfSmashPUnitPiEquiv (d + k) θ z = inducedAddHom (y₀ := mthetaBase θ) (d + k) ⟨e, e.continuous⟩ rfl z from rfl, ← hnat]
    have hmap : (thetaStructMap f).comp (suspMap ⟨e, e.continuous⟩ rfl) =
        (⟨e', e'.continuous⟩ : C(_, _)).comp (halfSmashStructMap PUnit.{1} f) := by
      apply ContinuousMap.ext; intro w; induction w using Quotient.inductionOn with | h p =>
      rcases p with ⟨a, s⟩
      induction a using Quotient.inductionOn with | h o => cases o with
      | inr _ => rfl | inl xy => rcases xy with ⟨⟨⟩, y⟩; rfl
    rcases suspHomotopyHom (d + k) (halfSmashBasepoint PUnit.{1} (Mθ θ) (mthetaBase θ)) z with a
    refine Quotient.inductionOn a fun q => congrArg Additive.ofMul (congrArg Quotient.mk' ?_)
    ext t; exact congrFun (congrArg DFunLike.coe hmap) (q t)
  have hst : mspinSpectrum.structMap k = thetaStructMap f := ContinuousMap.ext fun _ => rfl
  have hcomm : ∀ x : spectrumLevelGroup mspinSpectrum (d : ℤ) r,
      eR (spectrumStepHom mspinSpectrum (d : ℤ) r x) =
        thetaStabilizeHom h2 hN2 hNN' PUnit.{1} f (eL x) := fun x => by
    have hstep := (piDegEquiv_spectrumStep mspinSpectrum (d : ℤ) r (d + k) hdeg x).trans
      (inducedAddHom_congr_map hst _ (thetaStructMap_base f) _)
    set y : PointedHomotopyGroup (d + k) (Mθ θ) (mthetaBase θ) := piDegEquiv hdeg x
    set z : PointedHomotopyGroup (d + k) (HalfSmash PUnit.{1} (Mθ θ) (mthetaBase θ))
        (halfSmashBasepoint PUnit.{1} (Mθ θ) (mthetaBase θ)) :=
      (halfSmashPUnitPiEquiv (d + k) θ).symm y
    have hyz : y = halfSmashPUnitPiEquiv (d + k) θ z := ((halfSmashPUnitPiEquiv (d + k) θ).apply_symm_apply _).symm
    have h1 := congrArg (fun u => (thetaPontryaginThomEquiv d (k + 1) (mspinAmbientDim (k + 1)) (by omega) (by omega) θ' PUnit.{1}).symm
      ((halfSmashPUnitPiEquiv (d + k + 1) θ').symm u)) hstep
    refine h1.trans ?_
    have h2' := congrArg (fun u => (thetaPontryaginThomEquiv d (k + 1) (mspinAmbientDim (k + 1)) (by omega) (by omega) θ' PUnit.{1}).symm
      ((halfSmashPUnitPiEquiv (d + k + 1) θ').symm
        (inducedAddHom (d + k + 1) (thetaStructMap f) (thetaStructMap_base f) (suspHomotopyHom (d + k) (mthetaBase θ) u)))) hyz
    refine h2'.trans ?_
    rw [hhalf_comm z, AddEquiv.symm_apply_apply]
    have heL : (thetaPontryaginThomEquiv d k (mspinAmbientDim k) h2 hN2 θ PUnit.{1}) (eL x) = z :=
      (thetaPontryaginThomEquiv d k (mspinAmbientDim k) h2 hN2 θ PUnit.{1}).apply_symm_apply z
    exact (congrArg (fun u => (thetaPontryaginThomEquiv d (k + 1) (mspinAmbientDim (k + 1)) (by omega) (by omega) θ' PUnit.{1}).symm
        (inducedAddHom (d + k + 1) (halfSmashStructMap PUnit.{1} f) (halfSmashStructMap_base PUnit.{1} f)
          (suspHomotopyHom (d + k) _ u))) heL).symm
  have heq : (spectrumStepHom mspinSpectrum (d : ℤ) r : _ → _) =
      eR.symm ∘ thetaStabilizeHom h2 hN2 hNN' PUnit.{1} f ∘ eL :=
    funext fun x => eR.eq_symm_apply.mpr (hcomm x)
  rw [heq]
  exact eR.symm.bijective.comp ((thetaStabilizeHom_spinStabHom_bijective h2 hN2 hNN' hmm' hr PUnit.{1}).comp eL.bijective)

end StepBijectivity

/-! ### 2. Finite-Type Spectrum Theorems and `Ω₅^{Spin}(ℍℙ^n) ≃+ π₅^s((ℍℙ^n)_+ ∧ MSpin)` -/

section FiniteTypeAndBordismEquiv

private lemma module_finite_of_subsingleton {M : Type*} [AddCommGroup M] [Subsingleton M] :
    Module.Finite ℤ M :=
  Module.Finite.of_surjective (0 : ℤ →ₗ[ℤ] M) fun x => ⟨0, Subsingleton.elim _ x⟩

/-- **Finite type of `(ℍℙ^n)_+ ∧ MSpin`:** every integer stem `π_z^s((ℍℙ^n)_+ ∧ MSpin)` is a
finitely generated `ℤ`-module. -/
theorem isFiniteTypeSpectrum_hpSmashMSpin (n : ℕ) :
    IsFiniteTypeSpectrum (hpSmashMSpinSpectrum n) := by
  intro z
  by_cases hz : z < 0
  · have : Subsingleton (stableHomotopyGroup (hpSmashMSpinSpectrum n) z) :=
      hpSmashMSpinSpectrum_connective n z hz
    exact module_finite_of_subsingleton
  · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hz)
    let r₀ : ℕ := d + 3
    let e : spectrumLevelGroup (hpSmashMSpinSpectrum n) (d : ℤ) r₀ ≃+
        stableHomotopyGroup (hpSmashMSpinSpectrum n) (d : ℤ) :=
      SeqColimit.equivOfEventuallyBijective (spectrumStepHom (hpSmashMSpinSpectrum n) (d : ℤ))
        (r₀ := r₀) (r := r₀) le_rfl fun r hr => hpSmashMSpin_stepHom_bijective n d r (by omega)
    have _ : Module.Finite ℤ (spectrumLevelGroup (hpSmashMSpinSpectrum n) (d : ℤ) r₀) :=
      hpSmashMSpin_spectrumLevelGroup_finite n (d : ℤ) r₀ (by omega)
    exact Module.Finite.of_surjective e.toAddMonoidHom.toIntLinearMap e.surjective

/-- **Finite type of `MSpin`:** every integer stem `π_z^s(MSpin)` is a finitely generated `ℤ`-module. -/
theorem isFiniteTypeSpectrum_mspin : IsFiniteTypeSpectrum mspinSpectrum := by
  intro z
  by_cases hz : z < 0
  · have : Subsingleton (stableHomotopyGroup mspinSpectrum z) := mspinSpectrum_connective z hz
    exact module_finite_of_subsingleton
  · obtain ⟨d, rfl⟩ := Int.eq_ofNat_of_zero_le (not_lt.mp hz)
    let r₀ : ℕ := d + 3
    let e : spectrumLevelGroup mspinSpectrum (d : ℤ) r₀ ≃+ stableHomotopyGroup mspinSpectrum (d : ℤ) :=
      SeqColimit.equivOfEventuallyBijective (spectrumStepHom mspinSpectrum (d : ℤ))
        (r₀ := r₀) (r := r₀) le_rfl fun r hr => mspin_stepHom_bijective d r (by omega)
    have _ : Module.Finite ℤ (spectrumLevelGroup mspinSpectrum (d : ℤ) r₀) :=
      mspin_spectrumLevelGroup_finite (d : ℤ) r₀ (by omega)
    exact Module.Finite.of_surjective e.toAddMonoidHom.toIntLinearMap e.surjective

private lemma mspin5_shift : stableShift (5 : ℤ) = 0 := by decide
private lemma mspin5_deg : stableDeg (5 : ℤ) = 5 := by decide

private def hpSmashMSpin5Cast (k n : ℕ) (hk : 2 ≤ 5 + k) :
    PointedHomotopyGroup (5 + k)
        (HalfSmash (QuatProjManifold n) (Mθ (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)))
          (mthetaBase (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k))))
        (halfSmashBasepoint (QuatProjManifold n) (Mθ (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)))
          (mthetaBase (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)))) ≃+
      spectrumLevelGroup (hpSmashMSpinSpectrum n) 5 k :=
  let _ : Nontrivial (Fin (5 + k)) := fin_nontrivial_of_two_le hk
  let _ : Nontrivial (Fin (stableDeg (5 : ℤ) + k)) := fin_nontrivial_of_two_le (by rw [mspin5_deg]; omega)
  piDegIndexCast (hpSmashMSpinSpectrum n) (by rw [mspin5_deg]) (by rw [mspin5_shift, zero_add])

/-- **Geometric-to-stable Spin 5-bordism equivalence for `ℍℙ^n`:**
for every `k ≥ 8`, `N ≥ k + 10`, `m ≥ 8`, and `n : ℕ`,
`Ω₅^{Spin(k, N, m)}(ℍℙ^n) ≃+ π₅^s((ℍℙ^n)_+ ∧ MSpin)`. -/
def mspinThetaBordismToStableEquiv (k N m n : ℕ) (hk : 8 ≤ k) (hN : k + 10 ≤ N) (hm : 8 ≤ m) :
    ThetaBordismGroup 5 k N (by omega) (by omega) (spinStructure k N m) (QuatProjManifold n) ≃+
      stableHomotopyGroup (hpSmashMSpinSpectrum n) 5 :=
  let Nmax := max N (mspinAmbientDim k)
  let mmax := max m (mspinSpinorMult k)
  have hdim_m : 5 + 1 < (m + 1) * 2 ^ k := by
    have : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have : 2 ^ k ≤ (m + 1) * 2 ^ k := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hdim_mk : 5 + 1 < (mspinSpinorMult k + 1) * 2 ^ k := by
    have : 2 ^ 8 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
    have : 2 ^ k ≤ (mspinSpinorMult k + 1) * 2 ^ k := Nat.le_mul_of_pos_left _ (by omega)
    omega
  let eN1 := spinBordismAmbientEquiv (d := 5) (k := k) (N := N) (N' := Nmax) (m := m)
    (by omega) (by omega) (le_max_left _ _) (QuatProjManifold n)
  let eN2 := (spinBordismAmbientEquiv (d := 5) (k := k) (N := mspinAmbientDim k) (N' := Nmax) (m := m)
    (by omega) (by simp [mspinAmbientDim]; omega) (le_max_right _ _) (QuatProjManifold n)).symm
  let em1 := spinBordismMultEquiv (d := 5) (k := k) (N := mspinAmbientDim k) (m := m) (m' := mmax)
    (by omega) (by simp [mspinAmbientDim]; omega) (le_max_left _ _) hdim_m (QuatProjManifold n)
  let em2 := (spinBordismMultEquiv (d := 5) (k := k) (N := mspinAmbientDim k) (m := mspinSpinorMult k) (m' := mmax)
    (by omega) (by simp [mspinAmbientDim]; omega) (le_max_right _ _) hdim_mk (QuatProjManifold n)).symm
  let ePT := thetaPontryaginThomEquiv 5 k (mspinAmbientDim k) (by omega) (by simp [mspinAmbientDim]; omega)
    (spinStructure k (mspinAmbientDim k) (mspinSpinorMult k)) (QuatProjManifold n)
  let eCast := hpSmashMSpin5Cast k n (by omega)
  let eColim : spectrumLevelGroup (hpSmashMSpinSpectrum n) 5 k ≃+
      stableHomotopyGroup (hpSmashMSpinSpectrum n) 5 :=
    SeqColimit.equivOfEventuallyBijective (spectrumStepHom (hpSmashMSpinSpectrum n) 5)
      (r₀ := 8) (r := k) hk fun r hr => hpSmashMSpin_stepHom_bijective n 5 r (by
        change 5 + 3 ≤ stableShift (5 : ℤ) + r; rw [mspin5_shift]; omega)
  (((((eN1.trans eN2).trans em1).trans em2).trans ePT).trans eCast).trans eColim

/-- Concrete non-vacuous sanity check at `n = 2`: `(ℍℙ²)_+ ∧ MSpin` is of finite type,
`mspinThetaBordismToStableEquiv` is bijective at `(k = 8, N = 18, m = 8, n = 2)`, and `MSpin`
is of finite type with nontrivial 1-stem. -/
theorem mspinStabilization_sanity :
    IsFiniteTypeSpectrum (hpSmashMSpinSpectrum 2) ∧
    IsFiniteTypeSpectrum mspinSpectrum ∧
    Bijective (mspinThetaBordismToStableEquiv 8 18 8 2 (by omega) (by omega) (by omega)) ∧
    Nontrivial (stableHomotopyGroup mspinSpectrum 1) :=
  ⟨isFiniteTypeSpectrum_hpSmashMSpin 2, isFiniteTypeSpectrum_mspin,
    (mspinThetaBordismToStableEquiv 8 18 8 2 (by omega) (by omega) (by omega)).bijective,
    let ⟨x, _, hx⟩ := pi1StableMSpin_nontrivial; ⟨⟨x, 0, hx⟩⟩⟩

end FiniteTypeAndBordismEquiv

end SymmetryPhysics.Topology.GeometricBordism.MSpinStabilization
