/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodExtE0Res
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodExtTruncation
import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.HPnMSpinCohomology

/-!
# Adams `E₂`-Page `Ext_𝒜^{s,t}(H^*(MSpin; 𝔽₂), 𝔽₂)` and `Ext_𝒜^{s,t}(H^*((ℍℙ^n)_+ ∧ MSpin; 𝔽₂), 𝔽₂)`

Combines the global 4-periodic `𝒜`-resolution of `𝒜 ⊗_{𝒜(1)} ℰ(0)` (`SteenrodExtE0Res`),
the minimal `𝒜(1)`-resolution `spinMinimalRes` (`AdamsExtSpinBase`), the long exact sequence and
truncation invariance for `globalResExt` (`SteenrodExtLES`, `SteenrodExtTruncation`), and the
spectrum mod-2 cohomology identifications below degree `8` (`MSpinSpectrumCohomology`,
`HPnMSpinCohomology`) to prove for ALL Adams filtrations `s : ℕ`:

1. **Stems `1, 3, 5, 6` of `Ext_𝒜^{s,t}(𝒜 ⊗_{𝒜(1)} 𝔽₂, 𝔽₂)`:**
   - Stems `3, 5, 6` vanish for all `s : ℕ`.
   - Stem `1` is `≃ₗ[ZMod 2] ZMod 2` at `s = 1` (`t = 2`) and vanishes for all `s ≠ 1`.
2. **Adams `E₂`-page for `MSpin`:**
   - `extA_mspin_stem3_subsingleton`: `Ext_𝒜^{s, s+3}(H^*(MSpin; 𝔽₂), 𝔽₂) = 0` for all `s : ℕ`.
   - `extA_mspin_stem5_subsingleton`: `Ext_𝒜^{s, s+5}(H^*(MSpin; 𝔽₂), 𝔽₂) = 0` for all `s : ℕ`.
   - `extA_mspin_stem6_subsingleton`: `Ext_𝒜^{s, s+6}(H^*(MSpin; 𝔽₂), 𝔽₂) = 0` for all `s : ℕ`.
3. **Adams `E₂`-page for `(ℍℙ^n)_+ ∧ MSpin` (`1 ≤ n`, in particular `2 ≤ n`):**
   - `extA_hpMSpin_stem5_equiv_zmod2`: `Ext_𝒜^{1, 6}(H^*((ℍℙ^n)_+ ∧ MSpin; 𝔽₂), 𝔽₂) ≃ₗ[ZMod 2] ZMod 2`.
   - `extA_hpMSpin_stem5_subsingleton_of_ne_one`: `Ext_𝒜^{s, s+5}(H^*((ℍℙ^n)_+ ∧ MSpin; 𝔽₂), 𝔽₂) = 0`
     for ALL `s ≠ 1`.
4. **`adamsE2SpinBSU2_sanity`:** concrete non-vacuous witness at `n = 2`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.AdamsE2SpinBSU2

open scoped BigOperators TensorProduct
open SymmetryPhysics.Topology.SteenrodA1Algebra
open SymmetryPhysics.Topology.AdamsExtSpin
open SymmetryPhysics.Topology.GeometricBordism
open SymmetryPhysics.Topology.GeometricBordism.SingSpectrum
open SymmetryPhysics.Topology.GeometricBordism.SpectrumCohomology
open SymmetryPhysics.Topology.GeometricBordism.MSpinSetup
open SymmetryPhysics.Topology.GeometricBordism.MSpinSpec
open SymmetryPhysics.Topology.GeometricBordism.HPnMSpinCoh

/-! ### Part 1: Degreewise Finiteness and `Ext` Finite-Dimensionality -/

private lemma globalResExt_finite {M : GradedAModule} (P : GlobalFreeAResolution M) (s t : ℕ) :
    Module.Finite (ZMod 2) (globalResExt P trivialAModule s t) := by
  have hhom : Module.Finite (ZMod 2) (AHom (freeAFType (P.gens s)) (suspendA t trivialAModule)) :=
    Module.Finite.equiv (freeAFTypeHomTrivEquiv (P.gens s) t).symm
  have hker : Module.Finite (ZMod 2) (globalResExtKer P trivialAModule s t) := inferInstance
  exact Module.Finite.of_surjective (Submodule.mkQ _) (Submodule.Quotient.mk_surjective _)

private lemma induceA1ToA_degreewiseFinite (M : GradedA1Module)
    (hM : ∀ d, Module.Finite (ZMod 2) (M.carrier d)) : IsDegreewiseFiniteA (induceA1ToA M) := fun t => by
  have ha : ∀ r : Fin (t + 1), Module.Finite (ZMod 2) (a1Compl r.1) := fun r => by
    have : Module.Finite (ZMod 2) (steenrodDeg r.1) := Module.Finite.of_basis (admissibleBasis r.1)
    change Module.Finite (ZMod 2) (a1Compl r.1); infer_instance
  have ht : ∀ r : Fin (t + 1), Module.Finite (ZMod 2) (a1Compl r.1 ⊗[ZMod 2] M.carrier (t - r.1)) := fun r => by
    have := ha r; have := hM (t - r.1); infer_instance
  change Module.Finite (ZMod 2) (∀ r : Fin (t + 1), a1Compl r.1 ⊗[ZMod 2] M.carrier (t - r.1))
  infer_instance

private lemma finite_plift_fun {P : Prop} {V : Type*} [AddCommGroup V] [Module (ZMod 2) V]
    (hV : P → Module.Finite (ZMod 2) V) : Module.Finite (ZMod 2) (PLift P → V) := by
  by_cases h : P
  · have := hV h
    let e : (PLift P → V) ≃ₗ[ZMod 2] V :=
      { toFun := fun f => f ⟨h⟩, invFun := fun x _ => x, map_add' := fun _ _ => rfl,
        map_smul' := fun _ _ => rfl, left_inv := fun _ => funext fun _ => rfl, right_inv := fun _ => rfl }
    exact Module.Finite.equiv e.symm
  · exact Module.Finite.of_surjective (0 : ZMod 2 →ₗ[ZMod 2] (PLift P → V)) fun f =>
      ⟨0, funext fun ⟨h'⟩ => absurd h' h⟩

private lemma suspendA_degreewiseFinite (k : ℕ) {M : GradedAModule}
    (hM : IsDegreewiseFiniteA M) : IsDegreewiseFiniteA (suspendA k M) := fun d =>
  finite_plift_fun fun _ => hM (d - k)

private lemma trivialA1_finite (d : ℕ) : Module.Finite (ZMod 2) (trivialA1Module.carrier d) :=
  finite_plift_fun fun _ => inferInstance

private lemma suspendTrivialA1_finite (k d : ℕ) :
    Module.Finite (ZMod 2) ((suspend k trivialA1Module).carrier d) :=
  finite_plift_fun fun _ => trivialA1_finite (d - k)

private lemma hpA1Mod_finite (d : ℕ) : Module.Finite (ZMod 2) (hpA1Mod.carrier d) := by
  have := trivialA1_finite d; have := suspendTrivialA1_finite 4 d
  change Module.Finite (ZMod 2) (trivialA1Module.carrier d × (suspend 4 trivialA1Module).carrier d)
  infer_instance

/-! ### Part 2: Suspension Isomorphism `𝒜 ⊗_{𝒜(1)} Σ^k 𝔽₂ ≃_𝒜 Σ^k (𝒜 ⊗_{𝒜(1)} 𝔽₂)` -/

/-- Canonical `𝒜`-module isomorphism `𝒜 ⊗_{𝒜(1)} Σ^k 𝔽₂ → Σ^k (𝒜 ⊗_{𝒜(1)} 𝔽₂)`. -/
noncomputable def induceSuspendTrivialIso (k : ℕ) :
    AHom (induceA1ToA (suspend k trivialA1Module)) (suspendA k (induceA1ToA trivialA1Module)) := by
  let N := suspendA k (induceA1ToA trivialA1Module)
  let ψFun : ∀ t, (suspend k trivialA1Module).carrier t →ₗ[ZMod 2] (restrictAToA1 N).carrier t := fun t =>
    { toFun := fun f ⟨hk⟩ => (induceUnit trivialA1Module).toFun (t - k) (f ⟨hk⟩)
      map_add' := fun f g => funext fun ⟨hk⟩ => ((induceUnit trivialA1Module).toFun (t - k)).map_add (f ⟨hk⟩) (g ⟨hk⟩)
      map_smul' := fun c f => funext fun ⟨hk⟩ => ((induceUnit trivialA1Module).toFun (t - k)).map_smul c (f ⟨hk⟩) }
  let ψ : A1Hom (suspend k trivialA1Module) (restrictAToA1 N) :=
    { toFun := ψFun
      map_sq1 := fun t f => funext fun ⟨hk'⟩ => by
        by_cases hk : k ≤ t
        · change (induceUnit trivialA1Module).toFun (t + 1 - k)
            (((suspend k trivialA1Module).actSq1 t f) ⟨hk'⟩) = (N.actSq 1 t (ψFun t f) ⟨hk'⟩)
          have h0 : ((suspend k trivialA1Module).actSq1 t f) ⟨hk'⟩ = 0 := by
            change dite (k ≤ t) _ _ = 0; rw [dif_pos hk]; exact map_zero _
          rw [h0, map_zero]
          change (0 : (induceA1ToA trivialA1Module).carrier (t + 1 - k)) = dite (k ≤ t) _ _
          rw [dif_pos hk]
          have hact : (induceA1ToA trivialA1Module).actSq 1 (t - k)
              ((induceUnit trivialA1Module).toFun (t - k) (f ⟨hk⟩)) = 0 :=
            ((induceUnit trivialA1Module).map_sq1 (t - k) (f ⟨hk⟩)).symm.trans (map_zero _)
          change 0 = (induceA1ToA trivialA1Module).castDeg _
            ((induceA1ToA trivialA1Module).actSq 1 (t - k) ((induceUnit trivialA1Module).toFun (t - k) (f ⟨hk⟩)))
          rw [hact, map_zero]
        · have hf0 : f = 0 := funext fun ⟨h⟩ => absurd h hk
          subst hf0
          change (ψFun (t + 1) ((suspend k trivialA1Module).actSq1 t 0)) ⟨hk'⟩ = (N.actSq 1 t (ψFun t 0)) ⟨hk'⟩
          rw [map_zero, map_zero, map_zero]; exact (congrFun (map_zero (N.actSq 1 t)) ⟨hk'⟩).symm
      map_sq2 := fun t f => funext fun ⟨hk'⟩ => by
        by_cases hk : k ≤ t
        · change (induceUnit trivialA1Module).toFun (t + 2 - k)
            (((suspend k trivialA1Module).actSq2 t f) ⟨hk'⟩) = (N.actSq 2 t (ψFun t f) ⟨hk'⟩)
          have h0 : ((suspend k trivialA1Module).actSq2 t f) ⟨hk'⟩ = 0 := by
            change dite (k ≤ t) _ _ = 0; rw [dif_pos hk]; exact map_zero _
          rw [h0, map_zero]
          change (0 : (induceA1ToA trivialA1Module).carrier (t + 2 - k)) = dite (k ≤ t) _ _
          rw [dif_pos hk]
          have hact : (induceA1ToA trivialA1Module).actSq 2 (t - k)
              ((induceUnit trivialA1Module).toFun (t - k) (f ⟨hk⟩)) = 0 :=
            ((induceUnit trivialA1Module).map_sq2 (t - k) (f ⟨hk⟩)).symm.trans (map_zero _)
          change 0 = (induceA1ToA trivialA1Module).castDeg _
            ((induceA1ToA trivialA1Module).actSq 2 (t - k) ((induceUnit trivialA1Module).toFun (t - k) (f ⟨hk⟩)))
          rw [hact, map_zero]
        · have hf0 : f = 0 := funext fun ⟨h⟩ => absurd h hk
          subst hf0
          change (ψFun (t + 2) ((suspend k trivialA1Module).actSq2 t 0)) ⟨hk'⟩ = (N.actSq 2 t (ψFun t 0)) ⟨hk'⟩
          rw [map_zero, map_zero, map_zero]; exact (congrFun (map_zero (N.actSq 2 t)) ⟨hk'⟩).symm }
  exact (changeOfRingsHomEquiv (suspend k trivialA1Module) N).symm ψ

private lemma induceSuspendTrivialIso_bijective (k t : ℕ) :
    Function.Bijective ((induceSuspendTrivialIso k).toFun t) := by
  by_cases hk : k ≤ t
  · let eDom : (induceA1ToA (suspend k trivialA1Module)).carrier t ≃ₗ[ZMod 2] a1Compl (t - k) := by
      let ek : (suspend k trivialA1Module).carrier (t - (t - k)) ≃ₗ[ZMod 2] ZMod 2 :=
        { toFun := fun f => f ⟨by omega⟩ ⟨by omega⟩
          invFun := fun c _ _ => c
          map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl
          left_inv := fun _ => funext fun _ => funext fun _ => rfl, right_inv := fun _ => rfl }
      let eT : a1Compl (t - k) ⊗[ZMod 2] (suspend k trivialA1Module).carrier (t - (t - k)) ≃ₗ[ZMod 2] a1Compl (t - k) :=
        (LinearEquiv.lTensor (a1Compl (t - k)) ek).trans (TensorProduct.rid (ZMod 2) (a1Compl (t - k)))
      refine
        { toFun := fun y => eT (y ⟨t - k, Nat.lt_succ_of_le (Nat.sub_le t k)⟩)
          invFun := fun v => induceSingleVec (suspend k trivialA1Module) (t - k) (Nat.sub_le t k) (eT.symm v)
          map_add' := fun _ _ => map_add eT _ _
          map_smul' := fun _ _ => map_smul eT _ _
          left_inv := fun y => funext fun r => by
            by_cases hr : r = ⟨t - k, Nat.lt_succ_of_le (Nat.sub_le t k)⟩
            · subst hr
              change (if h : _ then _ else 0) = y ⟨t - k, _⟩
              rw [dif_pos rfl]; exact eT.symm_apply_apply _
            · have hsub : Subsingleton ((suspend k trivialA1Module).carrier (t - r.1)) :=
                ⟨fun _ _ => funext fun ⟨h1⟩ => funext fun ⟨h2⟩ =>
                  absurd (Fin.ext (show r.1 = t - k by have := r.isLt; omega)) hr⟩
              exact @Subsingleton.elim _ (tensor_subsingleton_of_left_or_right (Or.inr hsub)) _ _
          right_inv := fun v => by
            change eT (if h : _ then _ else 0) = v
            rw [dif_pos rfl]; exact eT.apply_symm_apply v }
    let eCod : (suspendA k (induceA1ToA trivialA1Module)).carrier t ≃ₗ[ZMod 2] a1Compl (t - k) :=
      { toFun := fun f => induceTrivialEquivA1Compl (t - k) (f ⟨hk⟩)
        invFun := fun v _ => (induceTrivialEquivA1Compl (t - k)).symm v
        map_add' := fun f g => (induceTrivialEquivA1Compl (t - k)).map_add (f ⟨hk⟩) (g ⟨hk⟩)
        map_smul' := fun c f => (induceTrivialEquivA1Compl (t - k)).map_smul c (f ⟨hk⟩)
        left_inv := fun _ => funext fun _ => (induceTrivialEquivA1Compl (t - k)).symm_apply_apply _
        right_inv := fun _ => (induceTrivialEquivA1Compl (t - k)).apply_symm_apply _ }
    have hcomp : ∀ v : a1Compl (t - k),
        eCod ((induceSuspendTrivialIso k).toFun t (eDom.symm v)) = v := fun v => by
      have h1 : (induceSuspendTrivialIso k).toFun t (eDom.symm v) =
          (suspendA k (induceA1ToA trivialA1Module)).castDeg (by omega : (t - (t - k)) + (t - k) = t)
            ((suspendA k (induceA1ToA trivialA1Module)).actA (t - k) (t - (t - k)) v.1
              (fun ⟨hk'⟩ => (induceUnit trivialA1Module).toFun (t - (t - k) - k)
                ((fun (_ : PLift (k ≤ t - (t - k))) (_ : PLift (t - (t - k) - k = 0)) => (1 : ZMod 2)) ⟨hk'⟩))) := by
        let M' := suspend k trivialA1Module
        let p' : M'.carrier (t - (t - k)) := fun _ _ => 1
        have haux : ∀ (r' q d : ℕ) (hrd : r' ≤ d) (hqr : q + r' = d) (v' : a1Compl r') (m' : M'.carrier q),
            (induceSuspendTrivialIso k).toFun d (induceSingleVec M' r' hrd (v' ⊗ₜ[ZMod 2] (M'.castDeg (by omega) m'))) =
              (suspendA k (induceA1ToA trivialA1Module)).castDeg hqr
                ((suspendA k (induceA1ToA trivialA1Module)).actA r' q v'.1
                  ((changeOfRingsHomEquiv M' _ (induceSuspendTrivialIso k)).toFun q m')) := by
          intro r' q d hrd hqr v' m'; subst hqr
          have hs := induceSingleVec_eq_actA_unit M' r' q v' m'
          have h1' : (induceSuspendTrivialIso k).toFun (q + r') (induceSingleVec M' r' hrd (v' ⊗ₜ[ZMod 2] (M'.castDeg (by omega) m'))) =
              (induceSuspendTrivialIso k).toFun (q + r') ((induceA1ToA M').actA r' q v'.1 ((induceUnit M').toFun q m')) :=
            congrArg ((induceSuspendTrivialIso k).toFun (q + r')) hs
          exact h1'.trans (((induceSuspendTrivialIso k).map_actA r' q v'.1 ((induceUnit M').toFun q m')).trans
            (by rw [(suspendA k (induceA1ToA trivialA1Module)).castDeg_refl]; rfl))
        have hv : eDom.symm v = induceSingleVec M' (t - k) (Nat.sub_le t k)
            (v ⊗ₜ[ZMod 2] (M'.castDeg rfl p')) := by
          change induceSingleVec M' (t - k) (Nat.sub_le t k) (v ⊗ₜ[ZMod 2] p') = _
          rw [M'.castDeg_refl]
        rw [hv, haux (t - k) (t - (t - k)) t (Nat.sub_le t k) (by omega) v p']
        congr 2; unfold induceSuspendTrivialIso; rw [LinearEquiv.apply_symm_apply]; rfl
      change induceTrivialEquivA1Compl (t - k) (((induceSuspendTrivialIso k).toFun t (eDom.symm v)) ⟨hk⟩) = v
      rw [h1]
      have hcast : ∀ {a b : ℕ} (hab : a = b) (ha : k ≤ a) (hb : k ≤ b)
          (z : (suspendA k (induceA1ToA trivialA1Module)).carrier a),
          ((suspendA k (induceA1ToA trivialA1Module)).castDeg hab z) ⟨hb⟩ =
            (induceA1ToA trivialA1Module).castDeg (congrArg (· - k) hab) (z ⟨ha⟩) := by
        rintro _ _ rfl _ _ _; rfl
      rw [hcast _ (by omega) hk]
      have hact : ((suspendA k (induceA1ToA trivialA1Module)).actA (t - k) (t - (t - k)) v.1
            (fun ⟨hk'⟩ => (induceUnit trivialA1Module).toFun (t - (t - k) - k) (fun _ => (1 : ZMod 2)))) ⟨by omega⟩ =
          (induceA1ToA trivialA1Module).castDeg (by omega : (t - (t - k) - k) + (t - k) = t - (t - k) + (t - k) - k)
            ((induceA1ToA trivialA1Module).actA (t - k) (t - (t - k) - k) v.1
              ((induceUnit trivialA1Module).toFun (t - (t - k) - k) (fun _ => (1 : ZMod 2)))) := by
        change dite (k ≤ t - (t - k)) _ _ = _; rw [dif_pos (by omega)]
      rw [hact, (induceA1ToA trivialA1Module).castDeg_trans]
      have h0 : t - (t - k) - k = 0 := by omega
      have hact0 : ∀ (q : ℕ) (hq : q = 0) (hd : q + (t - k) = t - k),
          (induceA1ToA trivialA1Module).castDeg hd
            ((induceA1ToA trivialA1Module).actA (t - k) q v.1
              ((induceUnit trivialA1Module).toFun q (fun _ => (1 : ZMod 2)))) =
            (induceTrivialEquivA1Compl (t - k)).symm v := by
        rintro _ rfl hd
        have hsingle := induceSingleVec_eq_actA_unit trivialA1Module (t - k) 0 v (fun _ => 1)
        have h1' : (induceA1ToA trivialA1Module).castDeg (Nat.zero_add (t - k)).symm
            ((induceTrivialEquivA1Compl (t - k)).symm v) =
            (induceA1ToA trivialA1Module).actA (t - k) 0 v.1 ((induceUnit trivialA1Module).toFun 0 (fun _ => 1)) := by
          rw [← hsingle]
          have hcast' : ∀ {a b : ℕ} (h : a = b) (hd' : t - k ≤ a)
              (pa : trivialA1Module.carrier (a - (t - k))) (pb : trivialA1Module.carrier (b - (t - k))),
              (∀ x y, pa x = pb y) →
              (induceA1ToA trivialA1Module).castDeg h (induceSingleVec trivialA1Module (t - k) hd' (v ⊗ₜ[ZMod 2] pa)) =
                induceSingleVec trivialA1Module (t - k) (h ▸ hd') (v ⊗ₜ[ZMod 2] pb) := by
            rintro _ _ rfl _ pa pb hpq
            exact congrArg (induceSingleVec trivialA1Module (t - k) _) (congrArg (v ⊗ₜ[ZMod 2] ·) (funext fun x => hpq x x))
          exact hcast' (Nat.zero_add (t - k)).symm le_rfl (fun _ => 1)
            (trivialA1Module.castDeg (Nat.add_sub_cancel 0 (t - k)).symm (fun _ => 1)) fun _ y => by
              have h1'' : ∀ {a b : ℕ} (hab : a = b) (z : PLift (b = 0)),
                  (trivialA1Module.castDeg hab (fun _ => (1 : ZMod 2))) z = 1 := by rintro _ _ rfl _; rfl
              exact (h1'' (Nat.add_sub_cancel 0 (t - k)).symm y).symm
        rw [← h1', (induceA1ToA trivialA1Module).castDeg_trans, (induceA1ToA trivialA1Module).castDeg_refl]
      rw [hact0 (t - (t - k) - k) h0 (by omega), (induceTrivialEquivA1Compl (t - k)).apply_symm_apply]
    have hfun : ((induceSuspendTrivialIso k).toFun t : _ → _) = eCod.symm ∘ eDom := funext fun y =>
      eCod.injective <| by
        change eCod ((induceSuspendTrivialIso k).toFun t y) = eCod (eCod.symm (eDom y))
        rw [eCod.apply_symm_apply]
        conv_lhs => rw [← eDom.symm_apply_apply y]
        exact hcomp (eDom y)
    rw [hfun]; exact eCod.symm.bijective.comp eDom.bijective
  · have hsub1 : Subsingleton ((induceA1ToA (suspend k trivialA1Module)).carrier t) :=
      ⟨fun _ _ => funext fun r => by
        have hsub : Subsingleton ((suspend k trivialA1Module).carrier (t - r.1)) :=
          ⟨fun _ _ => funext fun ⟨h⟩ => by omega⟩
        exact @Subsingleton.elim _ (tensor_subsingleton_of_left_or_right (Or.inr hsub)) _ _⟩
    have hsub2 : Subsingleton ((suspendA k (induceA1ToA trivialA1Module)).carrier t) :=
      ⟨fun _ _ => funext fun ⟨h⟩ => absurd h hk⟩
    exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ y⟩⟩

/-- Suspension shift for induced trivial `𝒜(1)`-modules:
`Ext_𝒜^{s, t + k}(𝒜 ⊗_{𝒜(1)} Σ^k 𝔽₂, 𝔽₂) ≃ₗ[ZMod 2] Ext_𝒜^{s, t}(𝒜 ⊗_{𝒜(1)} 𝔽₂, 𝔽₂)`. -/
noncomputable def globalResExt_induceSuspendTrivial_equiv (k : ℕ)
    (Ps : GlobalFreeAResolution (induceA1ToA (suspend k trivialA1Module)))
    (P0 : GlobalFreeAResolution (induceA1ToA trivialA1Module)) (s t : ℕ) :
    globalResExt Ps trivialAModule s (t + k) ≃ₗ[ZMod 2] globalResExt P0 trivialAModule s t := by
  let Pk := minimalGlobalRes (suspendA k (induceA1ToA trivialA1Module))
    (suspendA_degreewiseFinite k (induceA1ToA_degreewiseFinite trivialA1Module trivialA1_finite))
  exact (globalResExt_equiv_of_bijective_below Ps Pk (induceSuspendTrivialIso k)
    (K := t + k + 2) (fun d _ => induceSuspendTrivialIso_bijective k d) s (t + k) (Or.inl (by omega))).trans
    (globalResExt_suspendA_equiv k P0 Pk s t)

/-! ### Part 3: Short Exact Sequence `0 → Σ¹ 𝔽₂ → ℰ(0) → 𝔽₂ → 0` and Stems `1, 3, 5, 6` -/

private def e0InclA1 : A1Hom (suspend 1 trivialA1Module) e0Module where
  toFun t :=
    { toFun := fun f ⟨ht⟩ => if h1 : t = 1 then f ⟨by omega⟩ ⟨by omega⟩ else 0
      map_add' := fun _ _ => funext fun _ => by split_ifs <;> rfl
      map_smul' := fun _ _ => funext fun _ => by split_ifs <;> rfl }
  map_sq1 t f := funext fun ⟨ht⟩ => by
    have h0 : ((suspend 1 trivialA1Module).actSq1 t f) = 0 := by
      funext ⟨h1⟩; change dite (1 ≤ t) _ _ = 0; split_ifs; exact map_zero _; rfl
    rw [h0, map_zero]; symm
    change (if h : t = 0 then (if h1 : t = 1 then f ⟨by omega⟩ ⟨by omega⟩ else 0) else 0) = 0
    split_ifs <;> first | omega | rfl
  map_sq2 t f := funext fun ⟨ht⟩ => by
    have h0 : ((suspend 1 trivialA1Module).actSq2 t f) = 0 := by
      funext ⟨h1⟩; change dite (1 ≤ t) _ _ = 0; split_ifs; exact map_zero _; rfl
    rw [h0, map_zero]; rfl

private def e0ProjA1 : A1Hom e0Module trivialA1Module where
  toFun t :=
    { toFun := fun f ⟨h0⟩ => f ⟨Or.inl h0⟩
      map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  map_sq1 t f := funext fun ⟨h0⟩ => by omega
  map_sq2 t f := funext fun ⟨h0⟩ => by omega

private noncomputable def e0ShortExactA :
    ShortExactA (induceA1ToA (suspend 1 trivialA1Module)) (induceA1ToA e0Module)
      (induceA1ToA trivialA1Module) where
  ι := induceA1ToA_map e0InclA1
  π := induceA1ToA_map e0ProjA1
  ι_inj t := by
    have hker : LinearMap.ker ((induceA1ToA_map e0InclA1).toFun t) = ⊥ := by
      have hex := induceA1ToA_exact (0 : A1Hom (suspend 1 trivialA1Module) (suspend 1 trivialA1Module))
        e0InclA1 t (fun k _ => by
          ext f; simp only [LinearMap.mem_range, LinearMap.mem_ker]
          change (∃ _, (0 : (suspend 1 trivialA1Module).carrier k) = f) ↔ e0InclA1.toFun k f = 0
          constructor
          · rintro ⟨_, rfl⟩; exact map_zero _
          · intro hf; refine ⟨0, funext fun ⟨hk⟩ => funext fun ⟨hk0⟩ => ?_⟩
            have h1 : k = 1 := by omega
            subst h1; exact (congrFun hf ⟨Or.inr rfl⟩).symm) t le_rfl
      rw [← hex, eq_bot_iff]; rintro _ ⟨x, rfl⟩
      have h0 : induceA1ToA_map (0 : A1Hom (suspend 1 trivialA1Module) (suspend 1 trivialA1Module)) = 0 := by
        ext t' y; funext r
        change (LinearMap.lTensor (a1Compl r.1) (0 : _ →ₗ[ZMod 2] _)) (y r) = 0
        rw [LinearMap.lTensor_zero]; rfl
      rw [h0]; exact Submodule.zero_mem _
    exact LinearMap.ker_eq_bot.mp hker
  π_surj t := induceA1ToA_surjective e0ProjA1 t (fun k _ y => by
    by_cases h0 : k = 0
    · subst h0; exact ⟨fun _ => y ⟨rfl⟩, funext fun _ => rfl⟩
    · exact ⟨0, funext fun ⟨h⟩ => absurd h h0⟩) t le_rfl
  exact t := induceA1ToA_exact e0InclA1 e0ProjA1 t (fun k _ => by
    ext f; simp only [LinearMap.mem_range, LinearMap.mem_ker]
    constructor
    · rintro ⟨g, rfl⟩; funext ⟨h0⟩; subst h0; rfl
    · intro hf
      by_cases h1 : k = 1
      · subst h1; exact ⟨fun _ _ => f ⟨Or.inr rfl⟩, funext fun ⟨_⟩ => rfl⟩
      · refine ⟨0, funext fun ⟨hk⟩ => ?_⟩
        rw [map_zero]; rcases hk with rfl | h'
        · exact (congrFun hf ⟨rfl⟩).symm
        · exact absurd h' h1) t le_rfl

private lemma e0Gens_not_mem (s t : ℕ) (h :
    (t = s + 7) ∨ (t = s + 6) ∨ (t = s + 5) ∨ (4 ≤ s ∧ t = s + 4) ∨
    (5 ≤ s ∧ t = s + 3) ∨ (3 ≤ s ∧ t = s + 2) ∨ (4 ≤ s ∧ t = s + 1)) : t ∉ e0Gens s := by
  have hmod : s % 4 = 0 ∨ s % 4 = 1 ∨ s % 4 = 2 ∨ s % 4 = 3 := by omega
  rcases hmod with hm | hm | hm | hm <;> simp [e0Gens, hm] <;> omega

/-- Shift isomorphism `Ext_𝒜^{s, t}(𝒜 ⊗_{𝒜(1)} 𝔽₂, 𝔽₂) ≃ₗ Ext_𝒜^{s+1, t+1}(𝒜 ⊗_{𝒜(1)} 𝔽₂, 𝔽₂)`
whenever `t + 1 ∉ e0Gens s` and `t + 1 ∉ e0Gens (s + 1)`. -/
private noncomputable def ext_induceTrivial_shift_equiv
    (P0 : GlobalFreeAResolution (induceA1ToA trivialA1Module)) (s t : ℕ)
    (h1 : t + 1 ∉ e0Gens s) (h2 : t + 1 ∉ e0Gens (s + 1)) :
    globalResExt P0 trivialAModule s t ≃ₗ[ZMod 2] globalResExt P0 trivialAModule (s + 1) (t + 1) := by
  let P1 := minimalGlobalRes (induceA1ToA (suspend 1 trivialA1Module))
    (induceA1ToA_degreewiseFinite _ (suspendTrivialA1_finite 1))
  have hL := globalResExt_les e0ShortExactA P1 e0GlobalRes P0 (t + 1)
  let α := hL.choose; let β := hL.choose_spec.choose; let δ := hL.choose_spec.choose_spec.choose
  have hE := hL.choose_spec.choose_spec.choose_spec
  haveI := e0GlobalRes_ext_subsingleton s (t + 1) h1
  haveI := e0GlobalRes_ext_subsingleton (s + 1) (t + 1) h2
  exact (globalResExt_induceSuspendTrivial_equiv 1 P1 P0 s t).symm.trans
    (linearEquiv_of_exact_subsingleton (β s) (δ s) (α (s + 1)) (hE.2.2.1 s) (hE.2.2.2 s))

private lemma ext_induceTrivial_subsingleton_of_finrank_zero
    (P0 : GlobalFreeAResolution (induceA1ToA trivialA1Module)) (s t : ℕ) (hs : s < 8) (ht : t ≤ 15)
    (hfr : Module.finrank (ZMod 2) (spinMinimalRes.ext s t) = 0) :
    Subsingleton (globalResExt P0 trivialAModule s t) := by
  have := globalResExt_finite P0 s t
  have h0 : Module.finrank (ZMod 2) (globalResExt P0 trivialAModule s t) = 0 := by
    rw [(globalResExt_equiv_minimalA1Ext spinMinimalRes P0 s t hs ht).finrank_eq]; exact hfr
  exact Module.finrank_zero_iff.mp h0

private lemma spinMinimalRes_finrank_low (s : ℕ) (hs : s < 8) :
    Module.finrank (ZMod 2) (spinMinimalRes.ext s (s + 1)) = (if s = 1 then 1 else 0) ∧
    Module.finrank (ZMod 2) (spinMinimalRes.ext s (s + 3)) = 0 ∧
    Module.finrank (ZMod 2) (spinMinimalRes.ext s (s + 5)) = 0 ∧
    Module.finrank (ZMod 2) (spinMinimalRes.ext s (s + 6)) = 0 := by
  simp only [spinMinimalRes.ext_finrank s hs]
  interval_cases s <;> decide

/-- Vanishing of stems `3, 5, 6` and exact computation of stem `1` for
`Ext_𝒜^{s,t}(𝒜 ⊗_{𝒜(1)} 𝔽₂, 𝔽₂)` across ALL filtrations `s : ℕ`. -/
theorem extA_induceTrivial_stems (P0 : GlobalFreeAResolution (induceA1ToA trivialA1Module)) :
    (∀ s, Subsingleton (globalResExt P0 trivialAModule s (s + 6))) ∧
    (∀ s, Subsingleton (globalResExt P0 trivialAModule s (s + 5))) ∧
    (∀ s, Subsingleton (globalResExt P0 trivialAModule s (s + 3))) ∧
    Nonempty (globalResExt P0 trivialAModule 1 2 ≃ₗ[ZMod 2] ZMod 2) ∧
    (∀ s, s ≠ 1 → Subsingleton (globalResExt P0 trivialAModule s (s + 1))) := by
  have h6 : ∀ s, Subsingleton (globalResExt P0 trivialAModule s (s + 6)) := by
    intro s; induction s with
    | zero =>
      exact ext_induceTrivial_subsingleton_of_finrank_zero P0 0 6 (by decide) (by decide)
        (spinMinimalRes_finrank_low 0 (by decide)).2.2.2
    | succ s ih =>
      have e := ext_induceTrivial_shift_equiv P0 s (s + 6)
        (e0Gens_not_mem s (s + 6 + 1) (Or.inl rfl))
        (e0Gens_not_mem (s + 1) (s + 6 + 1) (Or.inr (Or.inl (by omega))))
      rw [Nat.add_right_comm s 1 6]
      exact e.symm.toEquiv.subsingleton_congr.mpr ih
  have h5 : ∀ s, Subsingleton (globalResExt P0 trivialAModule s (s + 5)) := by
    intro s; induction s with
    | zero =>
      exact ext_induceTrivial_subsingleton_of_finrank_zero P0 0 5 (by decide) (by decide)
        (spinMinimalRes_finrank_low 0 (by decide)).2.2.1
    | succ s ih =>
      have e := ext_induceTrivial_shift_equiv P0 s (s + 5)
        (e0Gens_not_mem s (s + 5 + 1) (Or.inr (Or.inl rfl)))
        (e0Gens_not_mem (s + 1) (s + 5 + 1) (Or.inr (Or.inr (Or.inl (by omega)))))
      rw [Nat.add_right_comm s 1 5]
      exact e.symm.toEquiv.subsingleton_congr.mpr ih
  have h3_tail : ∀ k, Subsingleton (globalResExt P0 trivialAModule (k + 4) (k + 4 + 3)) := by
    intro k; induction k with
    | zero =>
      exact ext_induceTrivial_subsingleton_of_finrank_zero P0 4 7 (by decide) (by decide)
        (spinMinimalRes_finrank_low 4 (by decide)).2.1
    | succ k ih =>
      have e := ext_induceTrivial_shift_equiv P0 (k + 4) (k + 4 + 3)
        (e0Gens_not_mem (k + 4) (k + 4 + 3 + 1) (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))
        (e0Gens_not_mem (k + 4 + 1) (k + 4 + 3 + 1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩))))))
      have hdeg : k + 1 + 4 = k + 4 + 1 := by omega
      have hdeg2 : k + 1 + 4 + 3 = k + 4 + 3 + 1 := by omega
      rw [hdeg, hdeg2]; exact e.symm.toEquiv.subsingleton_congr.mpr ih
  have h3 : ∀ s, Subsingleton (globalResExt P0 trivialAModule s (s + 3)) := fun s => by
    by_cases hs : s ≤ 4
    · exact ext_induceTrivial_subsingleton_of_finrank_zero P0 s (s + 3) (by omega) (by omega)
        (spinMinimalRes_finrank_low s (by omega)).2.1
    · have h := h3_tail (s - 4)
      have hs4 : s - 4 + 4 = s := by omega
      rwa [hs4] at h
  have h1_eq : Nonempty (globalResExt P0 trivialAModule 1 2 ≃ₗ[ZMod 2] ZMod 2) := by
    have := globalResExt_finite P0 1 2
    have hfr : Module.finrank (ZMod 2) (globalResExt P0 trivialAModule 1 2) = 1 := by
      rw [(globalResExt_equiv_minimalA1Ext spinMinimalRes P0 1 2 (by decide) (by decide)).finrank_eq]
      simpa using (spinMinimalRes_finrank_low 1 (by decide)).1
    exact ⟨LinearEquiv.ofFinrankEq _ _ (by rw [hfr, Module.finrank_self])⟩
  have h1_tail : ∀ k, Subsingleton (globalResExt P0 trivialAModule (k + 3) (k + 3 + 1)) := by
    intro k; induction k with
    | zero =>
      exact ext_induceTrivial_subsingleton_of_finrank_zero P0 3 4 (by decide) (by decide)
        (by simpa using (spinMinimalRes_finrank_low 3 (by decide)).1)
    | succ k ih =>
      have e := ext_induceTrivial_shift_equiv P0 (k + 3) (k + 3 + 1)
        (e0Gens_not_mem (k + 3) (k + 3 + 1 + 1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega, by omega⟩)))))))
        (e0Gens_not_mem (k + 3 + 1) (k + 3 + 1 + 1) (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega, by omega⟩)))))))
      have hdeg : k + 1 + 3 = k + 3 + 1 := by omega
      have hdeg2 : k + 1 + 3 + 1 = k + 3 + 1 + 1 := by omega
      rw [hdeg, hdeg2]; exact e.symm.toEquiv.subsingleton_congr.mpr ih
  have h1_zero : ∀ s, s ≠ 1 → Subsingleton (globalResExt P0 trivialAModule s (s + 1)) := fun s hne => by
    by_cases hs : s ≤ 3
    · exact ext_induceTrivial_subsingleton_of_finrank_zero P0 s (s + 1) (by omega) (by omega)
        (by rw [(spinMinimalRes_finrank_low s (by omega)).1, if_neg hne])
    · have h := h1_tail (s - 3)
      have hs3 : s - 3 + 3 = s := by omega
      rwa [hs3] at h
  exact ⟨h6, h5, h3, h1_eq, h1_zero⟩

/-! ### Part 4: Adams `E₂`-Page for `MSpin` and `(ℍℙ^n)_+ ∧ MSpin` -/

private noncomputable def resInduceTrivial :
    GlobalFreeAResolution (induceA1ToA trivialA1Module) :=
  minimalGlobalRes (induceA1ToA trivialA1Module)
    (induceA1ToA_degreewiseFinite trivialA1Module trivialA1_finite)

/-- **Adams `E₂`-Page Vanishing for `MSpin` in Stem 5:**
`Ext_𝒜^{s, s + 5}(H^*(MSpin; 𝔽₂), 𝔽₂) = 0` for EVERY `s : ℕ`. -/
theorem extA_mspin_stem5_subsingleton
    (res_MSpin : GlobalFreeAResolution (spectrumMod2Cohomology mspinSpectrum)) (s : ℕ) :
    Subsingleton (globalResExt res_MSpin trivialAModule s (s + 5)) :=
  (globalResExt_equiv_of_bijective_below resInduceTrivial res_MSpin mspinSpectrumInduceHom (K := 8)
    mspinSpectrumInduceHom_bijective_below_eight s (s + 5) (Or.inl (by omega))).symm.toEquiv.subsingleton_congr.mpr
    ((extA_induceTrivial_stems resInduceTrivial).2.1 s)

/-- **Adams `E₂`-Page Vanishing for `MSpin` in Stem 3:**
`Ext_𝒜^{s, s + 3}(H^*(MSpin; 𝔽₂), 𝔽₂) = 0` for EVERY `s : ℕ`. -/
theorem extA_mspin_stem3_subsingleton
    (res_MSpin : GlobalFreeAResolution (spectrumMod2Cohomology mspinSpectrum)) (s : ℕ) :
    Subsingleton (globalResExt res_MSpin trivialAModule s (s + 3)) :=
  (globalResExt_equiv_of_bijective_below resInduceTrivial res_MSpin mspinSpectrumInduceHom (K := 8)
    mspinSpectrumInduceHom_bijective_below_eight s (s + 3) (Or.inl (by omega))).symm.toEquiv.subsingleton_congr.mpr
    ((extA_induceTrivial_stems resInduceTrivial).2.2.1 s)

/-- **Adams `E₂`-Page Vanishing for `MSpin` in Stem 6:**
`Ext_𝒜^{s, s + 6}(H^*(MSpin; 𝔽₂), 𝔽₂) = 0` for EVERY `s : ℕ`. -/
theorem extA_mspin_stem6_subsingleton
    (res_MSpin : GlobalFreeAResolution (spectrumMod2Cohomology mspinSpectrum)) (s : ℕ) :
    Subsingleton (globalResExt res_MSpin trivialAModule s (s + 6)) :=
  (globalResExt_equiv_of_bijective_below resInduceTrivial res_MSpin mspinSpectrumInduceHom (K := 8)
    mspinSpectrumInduceHom_bijective_below_eight s (s + 6) (Or.inl (by omega))).symm.toEquiv.subsingleton_congr.mpr
    ((extA_induceTrivial_stems resInduceTrivial).1 s)

private def hpA1Incl : A1Hom trivialA1Module hpA1Mod where
  toFun _ := LinearMap.inl (ZMod 2) _ _
  map_sq1 _ _ := Prod.ext rfl (map_zero ((suspend 4 trivialA1Module).actSq1 _)).symm
  map_sq2 _ _ := Prod.ext rfl (map_zero ((suspend 4 trivialA1Module).actSq2 _)).symm

private def hpA1Proj : A1Hom hpA1Mod (suspend 4 trivialA1Module) where
  toFun _ := LinearMap.snd (ZMod 2) _ _
  map_sq1 _ _ := rfl
  map_sq2 _ _ := rfl

private noncomputable def hpA1ShortExactA :
    ShortExactA (induceA1ToA trivialA1Module) (induceA1ToA hpA1Mod)
      (induceA1ToA (suspend 4 trivialA1Module)) where
  ι := induceA1ToA_map hpA1Incl
  π := induceA1ToA_map hpA1Proj
  ι_inj t := by
    have hker : LinearMap.ker ((induceA1ToA_map hpA1Incl).toFun t) = ⊥ := by
      have hex := induceA1ToA_exact (0 : A1Hom trivialA1Module trivialA1Module) hpA1Incl t
        (fun k _ => by
          ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker]
          exact ⟨fun ⟨_, h⟩ => by rw [← h]; exact map_zero _,
            fun hx => ⟨0, (show x = 0 from congrArg Prod.fst hx).symm⟩⟩) t le_rfl
      rw [← hex, eq_bot_iff]; rintro _ ⟨x, rfl⟩
      have h0 : induceA1ToA_map (0 : A1Hom trivialA1Module trivialA1Module) = 0 := by
        ext t' y; funext r
        change (LinearMap.lTensor (a1Compl r.1) (0 : _ →ₗ[ZMod 2] _)) (y r) = 0
        rw [LinearMap.lTensor_zero]; rfl
      rw [h0]; exact Submodule.zero_mem _
    exact LinearMap.ker_eq_bot.mp hker
  π_surj t := induceA1ToA_surjective hpA1Proj t (fun _ _ y => ⟨(0, y), rfl⟩) t le_rfl
  exact t := induceA1ToA_exact hpA1Incl hpA1Proj t (fun _ _ => by
    ext p; constructor
    · rintro ⟨u, hu⟩; rw [LinearMap.mem_ker]; exact (congrArg Prod.snd hu).symm
    · intro hp; exact ⟨p.1, Prod.ext rfl (LinearMap.mem_ker.mp hp).symm⟩) t le_rfl

private noncomputable def extA_hpA1_stem5_equiv_stem1
    (P0 : GlobalFreeAResolution (induceA1ToA trivialA1Module))
    (Php : GlobalFreeAResolution (induceA1ToA hpA1Mod))
    (P4 : GlobalFreeAResolution (induceA1ToA (suspend 4 trivialA1Module))) (s : ℕ) :
    globalResExt Php trivialAModule s (s + 5) ≃ₗ[ZMod 2]
      globalResExt P0 trivialAModule s (s + 1) := by
  have hL := globalResExt_les hpA1ShortExactA P0 Php P4 (s + 5)
  let α := hL.choose; let β := hL.choose_spec.choose; let δ := hL.choose_spec.choose_spec.choose
  have hE := hL.choose_spec.choose_spec.choose_spec
  haveI : Subsingleton (globalResExt P0 trivialAModule s (s + 5)) :=
    (extA_induceTrivial_stems P0).2.1 s
  have eMid : globalResExt P4 trivialAModule s (s + 5) ≃ₗ[ZMod 2]
      globalResExt Php trivialAModule s (s + 5) := by
    cases s with
    | zero =>
      exact LinearEquiv.ofBijective (α 0) ⟨hE.1, LinearMap.range_eq_top.mp (by
        rw [hE.2.1 0, eq_top_iff]; intro x _; exact Subsingleton.elim _ 0)⟩
    | succ s' =>
      have h6 := (extA_induceTrivial_stems P0).1 s'
      haveI : Subsingleton (globalResExt P0 trivialAModule s' (s' + 1 + 5)) := by
        rw [show s' + 1 + 5 = s' + 6 by omega]; exact h6
      exact linearEquiv_of_exact_subsingleton (δ s') (α (s' + 1)) (β (s' + 1))
        (hE.2.2.2 s') (hE.2.1 (s' + 1))
  exact eMid.symm.trans (globalResExt_induceSuspendTrivial_equiv 4 P4 P0 s (s + 1))

/-- Stem-5 isomorphism `Ext_𝒜^{s, s+5}(H^*((ℍℙ^n)_+ ∧ MSpin; 𝔽₂), 𝔽₂) ≃ₗ[ZMod 2] Ext_𝒜^{s, s+1}(𝒜 ⊗_{𝒜(1)} 𝔽₂, 𝔽₂)`
for all `1 ≤ n` and every `s : ℕ`. -/
noncomputable def extA_hpMSpin_stem5_equiv_stem1 (n : ℕ) (hn : 1 ≤ n)
    (res_HP : GlobalFreeAResolution (spectrumMod2Cohomology (hpSmashMSpinSpectrum n)))
    (P0 : GlobalFreeAResolution (induceA1ToA trivialA1Module)) (s : ℕ) :
    globalResExt res_HP trivialAModule s (s + 5) ≃ₗ[ZMod 2]
      globalResExt P0 trivialAModule s (s + 1) := by
  let Php := minimalGlobalRes (induceA1ToA hpA1Mod) (induceA1ToA_degreewiseFinite _ hpA1Mod_finite)
  let P4 := minimalGlobalRes (induceA1ToA (suspend 4 trivialA1Module))
    (induceA1ToA_degreewiseFinite _ (suspendTrivialA1_finite 4))
  exact (globalResExt_equiv_of_bijective_below Php res_HP (hpMSpinSpectrumInduceHom n) (K := 8)
    (hpMSpinSpectrumInduceHom_bijective_below_eight n hn) s (s + 5) (Or.inl (by omega))).symm.trans
    (extA_hpA1_stem5_equiv_stem1 P0 Php P4 s)

/-- **Main Adams `E₂`-Page Theorem for `(ℍℙ^n)_+ ∧ MSpin` at `(s, t) = (1, 6)` (`1 ≤ n`):**
`Ext_𝒜^{1, 6}(H^*((ℍℙ^n)_+ ∧ MSpin; 𝔽₂), 𝔽₂) ≃ₗ[ZMod 2] ZMod 2`. -/
noncomputable def extA_hpMSpin_stem5_equiv_zmod2 (n : ℕ) (hn : 1 ≤ n)
    (res_HP : GlobalFreeAResolution (spectrumMod2Cohomology (hpSmashMSpinSpectrum n))) :
    globalResExt res_HP trivialAModule 1 6 ≃ₗ[ZMod 2] ZMod 2 :=
  (extA_hpMSpin_stem5_equiv_stem1 n hn res_HP resInduceTrivial 1).trans
    (Classical.choice (extA_induceTrivial_stems resInduceTrivial).2.2.2.1)

/-- **Main Adams `E₂`-Page Vanishing for `(ℍℙ^n)_+ ∧ MSpin` in Stem 5 (`1 ≤ n`, `s ≠ 1`):**
`Ext_𝒜^{s, s + 5}(H^*((ℍℙ^n)_+ ∧ MSpin; 𝔽₂), 𝔽₂) = 0` for EVERY `s ≠ 1`. -/
theorem extA_hpMSpin_stem5_subsingleton_of_ne_one (n : ℕ) (hn : 1 ≤ n)
    (res_HP : GlobalFreeAResolution (spectrumMod2Cohomology (hpSmashMSpinSpectrum n)))
    (s : ℕ) (hs : s ≠ 1) :
    Subsingleton (globalResExt res_HP trivialAModule s (s + 5)) :=
  (extA_hpMSpin_stem5_equiv_stem1 n hn res_HP resInduceTrivial s).symm.toEquiv.subsingleton_congr.mp
    ((extA_induceTrivial_stems resInduceTrivial).2.2.2.2 s hs)

/-- Concrete non-vacuous sanity check: for `n = 2`, the Adams `E₂`-page of `(ℍℙ²)_+ ∧ MSpin` in
stem 5 is nontrivial (`finrank = 1`) at `s = 1, t = 6` and vanishes at `s = 0` and `s = 2`, while
the Adams `E₂`-page of `MSpin` vanishes at `s = 1, t = 6` and `s = 1, t = 4`. -/
theorem adamsE2SpinBSU2_sanity
    (res_MSpin : GlobalFreeAResolution (spectrumMod2Cohomology mspinSpectrum))
    (res_HP2 : GlobalFreeAResolution (spectrumMod2Cohomology (hpSmashMSpinSpectrum 2))) :
    Module.finrank (ZMod 2) (globalResExt res_HP2 trivialAModule 1 6) = 1 ∧
    Subsingleton (globalResExt res_HP2 trivialAModule 0 5) ∧
    Subsingleton (globalResExt res_HP2 trivialAModule 2 7) ∧
    Subsingleton (globalResExt res_MSpin trivialAModule 1 6) ∧
    Subsingleton (globalResExt res_MSpin trivialAModule 1 4) :=
  ⟨by rw [(extA_hpMSpin_stem5_equiv_zmod2 2 (by decide) res_HP2).finrank_eq, Module.finrank_self],
   extA_hpMSpin_stem5_subsingleton_of_ne_one 2 (by decide) res_HP2 0 (by decide),
   extA_hpMSpin_stem5_subsingleton_of_ne_one 2 (by decide) res_HP2 2 (by decide),
   extA_mspin_stem5_subsingleton res_MSpin 1,
   extA_mspin_stem3_subsingleton res_MSpin 1⟩

end SymmetryPhysics.Topology.GeometricBordism.AdamsE2SpinBSU2
