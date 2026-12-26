/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.ConeSuspCohomology
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.RelativeSteenrodAction
import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.MSpinInduceSetup

/-!
# Evaluation `𝒜`-Homomorphisms, Stabilization, and Thom-Space Naturality

Provides general spectrum-cohomology evaluation and Thom-space comparison infrastructure:

1. `ahomOfCommSq`, `spectrumEvalAHom`, `seqLoopCohStepAHom`, and
   `seqLoopCoh_eval_bijective_of_eventually_bijective`.
2. `susp_reducedCoh_zero_subsingleton`: `H̃⁰(Σ Y, *; 𝔽₂) = 0` for every pointed space `(Y, y₀)`.
3. `mtheta_compact_t2`, `mtheta_reducedCoh_lt_subsingleton`, `mthetaThomClass`, and
   `thomSpaceClass_pullback_of_iso`: compact Hausdorffness, rank-vanishing, and Thom-class
   naturality under norm-preserving fiber-homeomorphism bundle maps.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology Metric Set Function Matrix
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.HPnMSpinCoh

open SymmetryPhysics.Topology.GeometricBordism
open SymmetryPhysics.Topology.GeometricBordism.ConeSuspCohomology
open SymmetryPhysics.Topology.GeometricBordism.KanLoop
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.MSpinSetup
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.ReducedSSetCohomology
open SymmetryPhysics.Topology.GeometricBordism.RelativeSteenrod
open SymmetryPhysics.Topology.GeometricBordism.SingSpectrum
open SymmetryPhysics.Topology.GeometricBordism.SpectrumCohomology
open SymmetryPhysics.Topology.GeometricBordism.StableHomotopy
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

/-! ### 1. General `AHom` Constructor and Sequential Inverse-Limit Stabilization -/

/-- Any graded `𝔽₂`-linear family commuting with every `actSq k` is a genuine `AHom`. -/
def ahomOfCommSq {M N : GradedAModule} (f : ∀ t, M.carrier t →ₗ[ZMod 2] N.carrier t)
    (hsq : ∀ k q x, f (q + k) (M.actSq k q x) = N.actSq k q (f q x)) : AHom M N where
  toFun := f
  map_actA p q a x := by
    have hfCast : ∀ {t₁ t₂ : ℕ} (h : t₁ = t₂) (y : M.carrier t₁),
        f t₂ (M.castDeg h y) = N.castDeg h (f t₁ y) := by rintro _ _ rfl _; rfl
    have hmain : ∀ (r : ℕ) (u : SteenrodAlgebra) (hu : u ∈ steenrodDeg r) (m : ℕ) (y : M.carrier m),
        f (m + r) (M.actA r m ⟨u, hu⟩ y) = N.actA r m ⟨u, hu⟩ (f m y) := by
      intro r u hu
      induction hu using Submodule.span_induction with
      | mem v hv =>
        rcases hv with ⟨J, rfl, rfl⟩
        induction J with
        | nil =>
          intro m y
          change f (m + 0) (M.actA 0 m ⟨1, one_mem_steenrodDeg⟩ y) =
            N.actA 0 m ⟨1, one_mem_steenrodDeg⟩ (f m y)
          rw [M.actA_one, N.actA_one]; rfl
        | cons k L ih =>
          intro m y
          have hmem : sqMonomial (k :: L) ∈ steenrodDeg (k + L.sum) := by
            rw [sqMonomial_cons]; exact mul_mem_steenrodDeg (sqGen_mem_steenrodDeg k) (sqMonomial_mem_steenrodDeg L)
          have heq : (⟨sqMonomial (k :: L), hmem⟩ : steenrodDeg (k + L.sum)) =
              ⟨sqGen k * sqMonomial L, mul_mem_steenrodDeg (sqGen_mem_steenrodDeg k) (sqMonomial_mem_steenrodDeg L)⟩ :=
            Subtype.ext (sqMonomial_cons k L)
          change f (m + (k + L.sum)) (M.actA (k + L.sum) m ⟨sqMonomial (k :: L), hmem⟩ y) =
            N.actA (k + L.sum) m ⟨sqMonomial (k :: L), hmem⟩ (f m y)
          rw [heq,
            M.actA_mul_cast k L.sum m ⟨sqGen k, sqGen_mem_steenrodDeg k⟩ ⟨sqMonomial L, sqMonomial_mem_steenrodDeg L⟩ y,
            N.actA_mul_cast k L.sum m ⟨sqGen k, sqGen_mem_steenrodDeg k⟩ ⟨sqMonomial L, sqMonomial_mem_steenrodDeg L⟩ (f m y),
            hfCast]
          exact congrArg _ ((hsq k (m + L.sum) _).trans (congrArg (N.actSq k (m + L.sum)) (ih m y)))
      | zero => intro m y; change f (m + r) (M.actA r m 0 y) = N.actA r m 0 (f m y); simp
      | add u₁ u₂ hu₁ hu₂ ih₁ ih₂ =>
        intro m y
        have hsum : (⟨u₁ + u₂, Submodule.add_mem _ hu₁ hu₂⟩ : steenrodDeg r) = ⟨u₁, hu₁⟩ + ⟨u₂, hu₂⟩ := rfl
        rw [hsum, map_add, LinearMap.add_apply, map_add, map_add, LinearMap.add_apply, ih₁, ih₂]
      | smul c u hu ih =>
        intro m y
        have hsm : (⟨c • u, Submodule.smul_mem _ c hu⟩ : steenrodDeg r) = c • ⟨u, hu⟩ := rfl
        rw [hsm, map_smul, LinearMap.smul_apply, map_smul, map_smul, LinearMap.smul_apply, ih]
    exact hmain p a.1 a.2 q x

/-- Level-`K` evaluation `AHom` from `spectrumMod2Cohomology E` to `shiftedRelAModule (E.space K) {E.base K} K`. -/
def spectrumEvalAHom (E : Spectrum) (K : ℕ) :
    AHom (spectrumMod2Cohomology E) (shiftedRelAModule (E.space K) {E.base K} K) :=
  ahomOfCommSq
    (fun d =>
      let evalK : seqLoopCohCarrier (singSpectrum E).space (singSpectrum E).base (singSpectrum E).structMap
          (singSpectrum E).structMap_base d →ₗ[ZMod 2] ReducedCohomology (topSSet (E.space K)) (topPt (E.base K)) (d + K) :=
        { toFun := fun c => c.1 K, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      (reducedCohomologyEquivTopRel (E.space K) (E.base K) (d + K)).toLinearMap.comp evalK)
    (fun k d c => by
      let c' : seqLoopCohCarrier (singSpectrum E).space (singSpectrum E).base (singSpectrum E).structMap
          (singSpectrum E).structMap_base d := c
      let v : ReducedCohomology (topSSet (E.space K)) (topPt (E.base K)) (d + K) := c'.1 K
      have hsq_eq : (spectrumMod2Cohomology E).actSq k d c' =
          seqLoopSq (singSpectrum E).space (singSpectrum E).base (singSpectrum E).structMap
            (singSpectrum E).structMap_base d k c' := by
        dsimp only [spectrumMod2Cohomology, KanSpectrumGenEM.kanSpectrumMod2Cohomology, seqLoopMod2Cohomology]
        apply gradedAModuleOfSq_actSq
      have hact : ((spectrumMod2Cohomology E).actSq k d c' :
          seqLoopCohCarrier (singSpectrum E).space (singSpectrum E).base (singSpectrum E).structMap
            (singSpectrum E).structMap_base (d + k)).1 K =
          gradCast (M := ReducedCohomology (topSSet (E.space K)) (topPt (E.base K)))
            (by omega : (d + K) + k = (d + k) + K)
            (reducedSq (topSSet (E.space K)) (topPt (E.base K)) (d + K) k v) :=
        congrArg (fun z : seqLoopCohCarrier _ _ _ _ (d + k) => z.1 K) hsq_eq
      change reducedCohomologyEquivTopRel (E.space K) (E.base K) (d + k + K)
          (((spectrumMod2Cohomology E).actSq k d c' :
            seqLoopCohCarrier (singSpectrum E).space (singSpectrum E).base (singSpectrum E).structMap
              (singSpectrum E).structMap_base (d + k)).1 K) =
        relCohomologyCast (topSSet (E.space K)) (subspaceSubcomplex (E.space K) {E.base K})
          (by omega : d + K + k = d + k + K)
          (relSteenrodAct (topSSet (E.space K)) (subspaceSubcomplex (E.space K) {E.base K}) k (d + K)
            ⟨sqGen k, sqGen_mem_steenrodDeg k⟩
            (reducedCohomologyEquivTopRel (E.space K) (E.base K) (d + K) v))
      rw [hact, relSteenrodAct_sqGen, reducedCohomologyEquivTopRel_cast, reducedCohomologyEquivTopRel_sq])

/-- Transition `AHom` on shifted relative cohomology induced by `seqLoopCohStep` of `singSpectrum E`. -/
def seqLoopCohStepAHom (E : Spectrum) (k : ℕ) :
    AHom (shiftedRelAModule (E.space (k + 1)) {E.base (k + 1)} (k + 1))
      (shiftedRelAModule (E.space k) {E.base k} k) :=
  ahomOfCommSq
    (fun d =>
      (reducedCohomologyEquivTopRel (E.space k) (E.base k) (d + k)).toLinearMap.comp
        ((seqLoopCohStep (singSpectrum E).space (singSpectrum E).base (singSpectrum E).structMap
            (singSpectrum E).structMap_base d k).comp
          (reducedCohomologyEquivTopRel (E.space (k + 1)) (E.base (k + 1)) (d + (k + 1))).symm.toLinearMap))
    (fun r d y => by
      let y' : topRelCohomology (E.space (k + 1)) {E.base (k + 1)} (d + (k + 1)) := y
      change reducedCohomologyEquivTopRel (E.space k) (E.base k) (d + r + k)
          (seqLoopCohStep (singSpectrum E).space (singSpectrum E).base (singSpectrum E).structMap
            (singSpectrum E).structMap_base (d + r) k
            ((reducedCohomologyEquivTopRel (E.space (k + 1)) (E.base (k + 1)) (d + r + (k + 1))).symm
              (relCohomologyCast _ _ (by omega : d + (k + 1) + r = d + r + (k + 1))
                (relSteenrodAct _ _ r (d + (k + 1)) ⟨sqGen r, sqGen_mem_steenrodDeg r⟩ y')))) =
        relCohomologyCast _ _ (by omega : d + k + r = d + r + k)
          (relSteenrodAct _ _ r (d + k) ⟨sqGen r, sqGen_mem_steenrodDeg r⟩
            (reducedCohomologyEquivTopRel (E.space k) (E.base k) (d + k)
              (seqLoopCohStep (singSpectrum E).space (singSpectrum E).base (singSpectrum E).structMap
                (singSpectrum E).structMap_base d k
                ((reducedCohomologyEquivTopRel (E.space (k + 1)) (E.base (k + 1)) (d + (k + 1))).symm y'))))
      rw [relSteenrodAct_sqGen, relSteenrodAct_sqGen]
      set x := (reducedCohomologyEquivTopRel (E.space (k + 1)) (E.base (k + 1)) (d + (k + 1))).symm y'
      have hcast_symm : (reducedCohomologyEquivTopRel (E.space (k + 1)) (E.base (k + 1)) (d + r + (k + 1))).symm
            (relCohomologyCast _ _ (by omega : d + (k + 1) + r = d + r + (k + 1)) (relSq _ _ (d + (k + 1)) r y')) =
          gradCast (M := ReducedCohomology (topSSet (E.space (k + 1))) (topPt (E.base (k + 1))))
            (by omega : (d + (k + 1)) + r = (d + r) + (k + 1)) (reducedSq _ _ (d + (k + 1)) r x) := by
        apply (reducedCohomologyEquivTopRel _ _ (d + r + (k + 1))).injective
        rw [LinearEquiv.apply_symm_apply, reducedCohomologyEquivTopRel_cast, reducedCohomologyEquivTopRel_sq,
          LinearEquiv.apply_symm_apply]
      rw [hcast_symm]
      let z : ReducedCohomology (topSSet (E.space k)) (topPt (E.base k)) (d + k) :=
        seqLoopCohStep (singSpectrum E).space (singSpectrum E).base (singSpectrum E).structMap
          (singSpectrum E).structMap_base d k x
      have hrhs_eq : relCohomologyCast (topSSet (E.space k)) (subspaceSubcomplex (E.space k) {E.base k})
            (by omega : d + k + r = d + r + k)
            (relSq (topSSet (E.space k)) (subspaceSubcomplex (E.space k) {E.base k}) (d + k) r
              (reducedCohomologyEquivTopRel (E.space k) (E.base k) (d + k) z)) =
          reducedCohomologyEquivTopRel (E.space k) (E.base k) (d + r + k)
            (gradCast (M := ReducedCohomology (topSSet (E.space k)) (topPt (E.base k)))
              (by omega : d + k + r = d + r + k) (reducedSq (topSSet (E.space k)) (topPt (E.base k)) (d + k) r z)) := by
        rw [reducedCohomologyEquivTopRel_cast, reducedCohomologyEquivTopRel_sq]
      rw [hrhs_eq]; congr 1
      have hgen : ∀ {X : ℕ → SSet.{0}} {x₀ : ∀ n, (X n) _⦋0⦌}
          (σ : ∀ n, X n ⟶ kanLoopSpace (X (n + 1)) (x₀ (n + 1)))
          (hσ : ∀ n, (σ n).app (op ⦋0⦌) (x₀ n) = kanLoopBase (X (n + 1)) (x₀ (n + 1)))
          (w : ReducedCohomology (X (k + 1)) (x₀ (k + 1)) (d + (k + 1))),
          seqLoopCohStep X x₀ σ hσ (d + r) k
            (gradCast (M := ReducedCohomology (X (k + 1)) (x₀ (k + 1))) (by omega : d + (k + 1) + r = d + r + (k + 1))
              (reducedSq (X (k + 1)) (x₀ (k + 1)) (d + (k + 1)) r w)) =
          gradCast (M := ReducedCohomology (X k) (x₀ k)) (by omega : d + k + r = d + r + k)
            (reducedSq (X k) (x₀ k) (d + k) r (seqLoopCohStep X x₀ σ hσ d k w)) := by
        intro X x₀ σ hσ w
        change reducedCohomologyMap (σ k) (hσ k) ((d + r) + k)
            (loopCohomologyMap (X (k + 1)) (x₀ (k + 1)) ((d + r) + k)
              (gradCast (by omega) (gradCast (by omega) (reducedSq (X (k + 1)) (x₀ (k + 1)) (d + (k + 1)) r w)))) =
          gradCast (by omega : d + k + r = d + r + k)
            (reducedSq (X k) (x₀ k) (d + k) r
              (reducedCohomologyMap (σ k) (hσ k) (d + k)
                (loopCohomologyMap (X (k + 1)) (x₀ (k + 1)) (d + k)
                  (gradCast (by omega : d + (k + 1) = (d + k) + 1) w))))
        rw [gradCast_trans]
        have hsq_c : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (u : ReducedCohomology (X (k + 1)) (x₀ (k + 1)) m₁),
            gradCast (M := ReducedCohomology (X (k + 1)) (x₀ (k + 1))) (congrArg (· + r) h)
              (reducedSq (X (k + 1)) (x₀ (k + 1)) m₁ r u) =
              reducedSq (X (k + 1)) (x₀ (k + 1)) m₂ r (gradCast (M := ReducedCohomology (X (k + 1)) (x₀ (k + 1))) h u) := by
          rintro _ _ rfl _; rfl
        have hlc_c : ∀ {a b : ℕ} (h : a = b) (u : ReducedCohomology (X (k + 1)) (x₀ (k + 1)) (a + 1)),
            gradCast (M := ReducedCohomology (kanLoopSpace (X (k + 1)) (x₀ (k + 1))) (kanLoopBase (X (k + 1)) (x₀ (k + 1)))) h
              (loopCohomologyMap (X (k + 1)) (x₀ (k + 1)) a u) =
              loopCohomologyMap (X (k + 1)) (x₀ (k + 1)) b
                (gradCast (M := ReducedCohomology (X (k + 1)) (x₀ (k + 1))) (congrArg (· + 1) h) u) := by
          rintro _ _ rfl _; rfl
        have hrm_c : ∀ {a b : ℕ} (h : a = b)
            (u : ReducedCohomology (kanLoopSpace (X (k + 1)) (x₀ (k + 1))) (kanLoopBase (X (k + 1)) (x₀ (k + 1))) a),
            reducedCohomologyMap (σ k) (hσ k) b (gradCast h u) =
              gradCast h (reducedCohomologyMap (σ k) (hσ k) a u) := by rintro _ _ rfl _; rfl
        rw [← reducedCohomologyMap_sq, ← hrm_c (by omega : d + k + r = d + r + k),
          ← loopCohomologyMap_sq, hlc_c (by omega : d + k + r = d + r + k),
          ← hsq_c (show d + (k + 1) = (d + k) + 1 by omega), gradCast_trans, gradCast_trans]
      exact hgen (singSpectrum E).structMap (singSpectrum E).structMap_base x)

private def seqUpVal {X : ℕ → SSet.{0}} {x₀ : ∀ n, (X n) _⦋0⦌}
    (σ : ∀ n, X n ⟶ kanLoopSpace (X (n + 1)) (x₀ (n + 1)))
    (hσ : ∀ n, (σ n).app (op ⦋0⦌) (x₀ n) = kanLoopBase (X (n + 1)) (x₀ (n + 1)))
    {d K : ℕ} (hbij : ∀ k ≥ K, Function.Bijective (seqLoopCohStep X x₀ σ hσ d k))
    (y₀ : ReducedCohomology (X K) (x₀ K) (d + K)) :
    (m : ℕ) → ReducedCohomology (X (K + m)) (x₀ (K + m)) (d + (K + m)) := fun m =>
  match m with
  | 0 => y₀
  | m + 1 => (LinearEquiv.ofBijective _ (hbij (K + m) (by omega))).symm (seqUpVal σ hσ hbij y₀ m)

private def seqDownVal {X : ℕ → SSet.{0}} {x₀ : ∀ n, (X n) _⦋0⦌}
    (σ : ∀ n, X n ⟶ kanLoopSpace (X (n + 1)) (x₀ (n + 1)))
    (hσ : ∀ n, (σ n).app (op ⦋0⦌) (x₀ n) = kanLoopBase (X (n + 1)) (x₀ (n + 1)))
    {d K : ℕ} (y₀ : ReducedCohomology (X K) (x₀ K) (d + K)) :
    (m : ℕ) → m ≤ K → ReducedCohomology (X (K - m)) (x₀ (K - m)) (d + (K - m)) := fun m hm =>
  match m with
  | 0 => y₀
  | m + 1 =>
    seqLoopCohStep X x₀ σ hσ d (K - (m + 1))
      ((show K - (m + 1) + 1 = K - m by omega) ▸ seqDownVal σ hσ y₀ m (by omega))

private lemma seqUpVal_cast_zero {X : ℕ → SSet.{0}} {x₀ : ∀ n, (X n) _⦋0⦌}
    (σ : ∀ n, X n ⟶ kanLoopSpace (X (n + 1)) (x₀ (n + 1)))
    (hσ : ∀ n, (σ n).app (op ⦋0⦌) (x₀ n) = kanLoopBase (X (n + 1)) (x₀ (n + 1)))
    {d K a : ℕ} (hbij : ∀ k ≥ K, Function.Bijective (seqLoopCohStep X x₀ σ hσ d k))
    (y₀ : ReducedCohomology (X K) (x₀ K) (d + K)) (ha : a = 0) (h : K + a = K) :
    (h ▸ seqUpVal σ hσ hbij y₀ a : ReducedCohomology (X K) (x₀ K) (d + K)) = y₀ := by subst ha; rfl

private lemma seqDownVal_cast_step {X : ℕ → SSet.{0}} {x₀ : ∀ n, (X n) _⦋0⦌}
    (σ : ∀ n, X n ⟶ kanLoopSpace (X (n + 1)) (x₀ (n + 1)))
    (hσ : ∀ n, (σ n).app (op ⦋0⦌) (x₀ n) = kanLoopBase (X (n + 1)) (x₀ (n + 1)))
    {d K m n : ℕ} (y₀ : ReducedCohomology (X K) (x₀ K) (d + K))
    (hm : m + 1 ≤ K) (h1 : K - m = n + 1) (h2 : K - (m + 1) = n) :
    seqLoopCohStep X x₀ σ hσ d n (h1 ▸ seqDownVal σ hσ y₀ m (by omega)) =
      h2 ▸ seqDownVal σ hσ y₀ (m + 1) hm := by subst h2; rfl

private lemma seqDownVal_cast_one {X : ℕ → SSet.{0}} {x₀ : ∀ n, (X n) _⦋0⦌}
    (σ : ∀ n, X n ⟶ kanLoopSpace (X (n + 1)) (x₀ (n + 1)))
    (hσ : ∀ n, (σ n).app (op ⦋0⦌) (x₀ n) = kanLoopBase (X (n + 1)) (x₀ (n + 1)))
    {d K n : ℕ} (y₀ : ReducedCohomology (X K) (x₀ K) (d + K)) (hK : n + 1 = K) (h2 : K - 1 = n) :
    seqLoopCohStep X x₀ σ hσ d n (hK ▸ y₀) = h2 ▸ seqDownVal σ hσ y₀ 1 (by omega) := by subst hK; rfl

/-- If the transition maps are bijective for all `k ≥ K`, evaluation at level `K` is bijective. -/
theorem seqLoopCoh_eval_bijective_of_eventually_bijective
    {X : ℕ → SSet.{0}} {x₀ : ∀ n, (X n) _⦋0⦌}
    {σ : ∀ n, X n ⟶ kanLoopSpace (X (n + 1)) (x₀ (n + 1))}
    {hσ : ∀ n, (σ n).app (op ⦋0⦌) (x₀ n) = kanLoopBase (X (n + 1)) (x₀ (n + 1))}
    (d K : ℕ) (hbij : ∀ k ≥ K, Function.Bijective (seqLoopCohStep X x₀ σ hσ d k)) :
    Function.Bijective (fun c : seqLoopCohCarrier X x₀ σ hσ d => c.1 K) := by
  refine ⟨fun c₁ c₂ hK => Subtype.ext (funext fun n => ?_), fun y₀ => ?_⟩
  · by_cases hn : K ≤ n
    · obtain ⟨m, rfl⟩ : ∃ m, n = K + m := ⟨n - K, by omega⟩; clear hn
      induction m with
      | zero => exact hK
      | succ m ih => exact (hbij (K + m) (by omega)).1 ((c₁.2 (K + m)).trans (ih.trans (c₂.2 (K + m)).symm))
    · obtain ⟨m, hm, rfl⟩ : ∃ m ≤ K, n = K - m := ⟨K - n, by omega, by omega⟩; clear hn
      induction m with
      | zero => exact hK
      | succ m ih =>
        have h1 : K - (m + 1) + 1 = K - m := by omega
        have heq : c₁.1 (K - (m + 1) + 1) = c₂.1 (K - (m + 1) + 1) := by
          have ih' := ih (by omega); revert ih'; generalize K - (m + 1) + 1 = a at h1 ⊢; subst h1; exact id
        exact (c₁.2 (K - (m + 1))).symm.trans ((congrArg _ heq).trans (c₂.2 (K - (m + 1))))
  · let f : ∀ n : ℕ, ReducedCohomology (X n) (x₀ n) (d + n) := fun n =>
      if h : K ≤ n then (show K + (n - K) = n by omega) ▸ seqUpVal σ hσ hbij y₀ (n - K)
      else (show K - (K - n) = n by omega) ▸ seqDownVal σ hσ y₀ (K - n) (by omega)
    have hf_ge : ∀ n (h : K ≤ n), f n = (show K + (n - K) = n by omega) ▸ seqUpVal σ hσ hbij y₀ (n - K) := fun n h => dif_pos h
    have hf_lt : ∀ n (h : ¬ K ≤ n), f n = (show K - (K - n) = n by omega) ▸ seqDownVal σ hσ y₀ (K - n) (by omega) := fun n h => dif_neg h
    have hstep : ∀ n, seqLoopCohStep X x₀ σ hσ d n (f (n + 1)) = f n := fun n => by
      by_cases hKn : K ≤ n
      · rw [hf_ge (n + 1) (by omega), hf_ge n hKn]
        obtain ⟨m, rfl⟩ : ∃ m, n = K + m := ⟨n - K, by omega⟩
        have hcast : ∀ {a b r : ℕ} (hab : a = b) (h1 : K + a = r) (h2 : K + b = r),
            (h1 ▸ seqUpVal σ hσ hbij y₀ a : ReducedCohomology (X r) (x₀ r) (d + r)) = h2 ▸ seqUpVal σ hσ hbij y₀ b := by
          rintro _ _ _ rfl _ _; rfl
        rw [hcast (show K + m - K = m by omega) _ rfl, hcast (show K + m + 1 - K = m + 1 by omega) _ rfl]
        exact LinearEquiv.apply_symm_apply (LinearEquiv.ofBijective _ (hbij (K + m) (by omega))) _
      · rw [hf_lt n hKn]
        have hcastD : ∀ {a b : ℕ} (ha : a = b) (haK : a ≤ K) (hbK : b ≤ K) (h1 : K - a = n) (h2 : K - b = n),
            (h1 ▸ seqDownVal σ hσ y₀ a haK : ReducedCohomology (X n) (x₀ n) (d + n)) = h2 ▸ seqDownVal σ hσ y₀ b hbK := by
          rintro _ _ rfl _ _ _ _; rfl
        by_cases heqK : n + 1 = K
        · rw [hf_ge (n + 1) (by omega), hcastD (show K - n = 1 by omega) (by omega) (by omega) (by omega) (by omega)]
          subst heqK; rw [seqUpVal_cast_zero σ hσ hbij y₀ (Nat.sub_self _) _]
          exact seqDownVal_cast_one σ hσ y₀ rfl (by omega)
        · rw [hf_lt (n + 1) (by omega),
            hcastD (show K - n = (K - (n + 1)) + 1 by omega) (by omega) (by omega) (by omega) (by omega)]
          exact seqDownVal_cast_step σ hσ y₀ (by omega) (by omega) (by omega)
    exact ⟨⟨f, hstep⟩, by dsimp only [f]; rw [dif_pos le_rfl]; exact seqUpVal_cast_zero σ hσ hbij y₀ (Nat.sub_self K) _⟩

/-! ### 2. Suspension `H̃⁰ = 0`, Compact Hausdorff `Mθ`, and Thom-Class Pullback -/

lemma topRelCohomologyMap_cast_eq {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (z : topRelCohomology Y B m₁) :
    topRelCohomologyMap f hf m₂ (relCohomologyCast (topSSet Y) (subspaceSubcomplex Y B) h z) =
      relCohomologyCast (topSSet X) (subspaceSubcomplex X A) h (topRelCohomologyMap f hf m₁ z) := by
  subst h; rfl

/-- Reduced degree-`0` cohomology of any reduced suspension vanishes. -/
lemma susp_reducedCoh_zero_subsingleton (Y : Type) [TopologicalSpace Y] (y₀ : Y) :
    Subsingleton (ReducedCohomology (topSSet (ReducedSuspension Y y₀)) (topPt (suspBasepoint y₀)) 0) := by
  have hpath : ∀ z : ReducedSuspension Y y₀, Joined z (suspBasepoint y₀) := fun z => by
    induction z using Quotient.inductionOn with
    | h p =>
      refine ⟨{ toFun := fun t => suspMk y₀ p.1 ⟨(1 - (t : ℝ)) * (p.2 : ℝ),
                  mul_nonneg (sub_nonneg.mpr t.2.2) p.2.2.1,
                  mul_le_one₀ (by linarith [t.2.1]) p.2.2.1 p.2.2.2⟩
                continuous_toFun := continuous_quotient_mk'.comp (continuous_const.prodMk
                  (Continuous.subtype_mk ((continuous_const.sub continuous_subtype_val).mul continuous_const) _))
                source' := by change suspMk y₀ p.1 _ = suspMk y₀ p.1 p.2; congr 1; apply Subtype.ext; simp
                target' := suspMk_eq_basepoint (Or.inr (Or.inl (Subtype.ext (by simp)))) }⟩
  refine ⟨fun a b => ?_⟩
  have hzero : ∀ c : ReducedCohomology (topSSet (ReducedSuspension Y y₀)) (topPt (suspBasepoint y₀)) 0, c = 0 := fun c =>
    Submodule.Quotient.induction_on _ c fun α => by
      suffices hα : α = 0 by rw [hα]; rfl
      apply Subtype.ext; funext s
      let z := ((TopCat.of (ReducedSuspension Y y₀)).toSSetObjEquiv (op ⦋0⦌) s) (stdSimplex.vertex 0)
      obtain ⟨γ⟩ := hpath z
      let σ1 : (topSSet (ReducedSuspension Y y₀)) _⦋1⦌ := ((TopCat.of _).toSSetObjEquiv (op ⦋1⦌)).symm
        ⟨fun t => γ ⟨t.1 1, t.2.1 1, by have := t.2.2; rw [Fin.sum_univ_two] at this; linarith [t.2.1 0]⟩,
         γ.continuous.comp (Continuous.subtype_mk ((continuous_apply 1).comp continuous_subtype_val) _)⟩
      have hd := congrFun α.2.2 σ1
      simp only [SimplicialOrderFaces.coboundary, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at hd
      rw [Fin.sum_univ_two] at hd
      have hd0 : (topSSet _).δ 0 σ1 = constSimplex (topSSet _) (topPt (suspBasepoint y₀)) ⦋0⦌ := by
        apply ((TopCat.of _).toSSetObjEquiv (op ⦋0⦌)).injective; ext t
        rw [TopCat.toSSetObjEquiv_δ_apply, topSSetObjEquiv_constSimplex]
        have hm : stdSimplex.map (0 : Fin 2).succAbove t = stdSimplex.vertex 1 := by
          rw [show t = stdSimplex.vertex 0 from Subsingleton.elim _ _, stdSimplex.map_vertex]; rfl
        rw [hm]; dsimp only [σ1]; rw [Equiv.apply_symm_apply]
        exact (congrArg γ (Subtype.ext (by simp : (stdSimplex.vertex (1 : Fin 2)).1 1 = (1 : unitInterval).1))).trans
          (γ.target.trans ((TopCat.toSSetObj₀Equiv (X := TopCat.of _)).apply_symm_apply _).symm)
      have hd1 : (topSSet _).δ 1 σ1 = s := by
        apply ((TopCat.of _).toSSetObjEquiv (op ⦋0⦌)).injective; ext t
        rw [TopCat.toSSetObjEquiv_δ_apply]
        have hm : stdSimplex.map (1 : Fin 2).succAbove t = stdSimplex.vertex 0 := by
          rw [show t = stdSimplex.vertex 0 from Subsingleton.elim _ _, stdSimplex.map_vertex]; rfl
        rw [hm]; dsimp only [σ1]; rw [Equiv.apply_symm_apply]
        exact (congrArg γ (Subtype.ext (by simp : (stdSimplex.vertex (0 : Fin 2)).1 1 = (0 : unitInterval).1))).trans
          (γ.source.trans (by rw [show t = stdSimplex.vertex 0 from Subsingleton.elim _ _]))
      rw [hd0, hd1, α.2.1, zero_add] at hd; exact hd
  rw [hzero a, hzero b]

/-- Any `TangentialStructure` over a compact base has compact Hausdorff `Mθ θ`. -/
lemma mtheta_compact_t2 {k N : ℕ} (θ : TangentialStructure k N) [CompactSpace θ.B] :
    CompactSpace (Mθ θ) ∧ T2Space (Mθ θ) := by
  let emb : DiskBundle (EuclideanSpace ℝ (Fin k)) θ.tautBundle →
      θ.B × Grassmannian k N × Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 :=
    fun p => (p.1.1, θ.map p.1.1, ⟨p.1.2.1, by rw [Metric.mem_closedBall, dist_zero_right]; exact p.2⟩)
  have hemb_inj : Injective emb := fun ⟨⟨b₁, ⟨v₁, _⟩⟩, _⟩ ⟨⟨b₂, ⟨v₂, _⟩⟩, _⟩ h => by
    obtain rfl : b₁ = b₂ := congrArg Prod.fst h
    exact Subtype.ext (Bundle.TotalSpace.ext rfl (heq_of_eq (Subtype.ext (congrArg (fun q => q.2.2.1) h))))
  have h1 : IsInducing (fun p : DiskBundle (EuclideanSpace ℝ (Fin k)) θ.tautBundle =>
      (p.1.1, θ.map p.1.1, p.1.2.1)) :=
    (IsInducing.id.prodMap (isInducing_tautEmbed k N)).comp
      ((inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin k)) (TautFiber k N) θ.map).comp
        (IsInducing.subtypeVal : IsInducing (Subtype.val :
          DiskBundle (EuclideanSpace ℝ (Fin k)) θ.tautBundle → Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) θ.tautBundle)))
  have hemb_cont : Continuous emb :=
    (continuous_fst.comp h1.continuous).prodMk
      ((continuous_fst.comp (continuous_snd.comp h1.continuous)).prodMk
        (Continuous.subtype_mk (continuous_snd.comp (continuous_snd.comp h1.continuous)) _))
  have hemb_ind : IsInducing emb :=
    IsInducing.of_comp hemb_cont (continuous_id.prodMap (continuous_id.prodMap continuous_subtype_val)) h1
  have hrange : Set.range emb = Set.ofPred fun q => q.2.1 = θ.map q.1 ∧ q.2.1.1 *ᵥ q.2.2.1 = q.2.2.1 := by
    ext ⟨b, P, ⟨v, hv⟩⟩; constructor
    · rintro ⟨⟨⟨b', ⟨v', hv'⟩⟩, _⟩, h⟩
      have hb : b' = b := congrArg Prod.fst h; have hP : θ.map b' = P := congrArg (fun x => x.2.1) h
      have hv1 : v' = v := congrArg (fun x => x.2.2.1) h; subst hb; subst hP; subst hv1; exact ⟨rfl, hv'⟩
    · rintro ⟨hP, hmul⟩; dsimp only at hP hmul; subst hP
      exact ⟨⟨Bundle.TotalSpace.mk b ⟨v, hmul⟩, by rwa [Metric.mem_closedBall, dist_zero_right] at hv⟩, rfl⟩
  have : CompactSpace (Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall 0 1)
  have : T2Space (DiskBundle (EuclideanSpace ℝ (Fin k)) θ.tautBundle) :=
    (Topology.IsEmbedding.mk hemb_ind hemb_inj).t2Space
  have hcl : IsClosed (Set.range emb) := by
    rw [hrange]
    have hv_cont : Continuous (fun q : θ.B × Grassmannian k N × Metric.closedBall (0 : EuclideanSpace ℝ (Fin N)) 1 =>
        (q.2.2.1 : Fin N → ℝ)) :=
      (EuclideanSpace.equiv (Fin N) ℝ).continuous.comp (continuous_subtype_val.comp (continuous_snd.comp continuous_snd))
    exact (isClosed_eq (continuous_fst.comp continuous_snd) (θ.map.continuous.comp continuous_fst)).inter
      (isClosed_eq ((continuous_subtype_val.comp (continuous_fst.comp continuous_snd)).matrix_mulVec hv_cont) hv_cont)
  have : CompactSpace (DiskBundle (EuclideanSpace ℝ (Fin k)) θ.tautBundle) :=
    isCompact_univ_iff.mp ((Topology.IsEmbedding.mk hemb_ind hemb_inj).isCompact_iff.mpr (by
      rw [Set.image_univ]; exact hcl.isCompact))
  have : CompactSpace (Mθ θ) := inferInstanceAs (CompactSpace (Quotient _))
  have hbase_cl : IsClosed (Set.ofPred fun o : DiskBundle (EuclideanSpace ℝ (Fin k)) θ.tautBundle ⊕ PUnit.{1} =>
      isThomBoundary o) := by
    rw [isClosed_sum_iff]
    exact ⟨isClosed_eq (θ.continuous_norm.comp continuous_subtype_val) continuous_const, isClosed_univ⟩
  exact ⟨inferInstance, t2Space_of_collapseClosed hbase_cl (fun _ _ => Iff.rfl)⟩

/-- Reduced mod-2 cohomology of `Mθ θ` vanishes strictly below the bundle rank `k`. -/
lemma mtheta_reducedCoh_lt_subsingleton {k N : ℕ} (θ : TangentialStructure k N) [CompactSpace θ.B]
    {j : ℕ} (hj : j < k) :
    Subsingleton (ReducedCohomology (topSSet (Mθ θ)) (topPt (mthetaBase θ)) j) := by
  have := thom_relCohomology_lt_subsingleton k θ.tautBundle hj
  exact ((reducedCohomologyEquivTopRel (Mθ θ) (mthetaBase θ) j).trans
    (thomSpaceRelCohomologyEquiv θ.tautBundle θ.continuous_norm j)).toEquiv.subsingleton

/-- Canonical Thom class in `H^{0+k}(Mθ θ, {mthetaBase θ}; 𝔽₂)` for any tangential structure over a compact base. -/
abbrev mthetaThomClass {k N : ℕ} (θ : TangentialStructure k N) [CompactSpace θ.B] :
    topRelCohomology (Mθ θ) {mthetaBase θ} (0 + k) :=
  thomSpaceClass θ.tautBundle θ.continuous_norm

private lemma thomSpaceRel_comp_disk {B : Type} [TopologicalSpace B] [CompactSpace B] {r : ℕ}
    (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]
    (hn : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E => ‖p.2‖))
    (m : ℕ) (z : topRelCohomology (ThomSpace (EuclideanSpace ℝ (Fin r)) E) {thomBasepoint _ E} m) :
    diskSphereRelEquiv E hn m (diskBundleRelEquiv E hn m (thomSpaceRelCohomologyEquiv E hn m z)) =
      thomQuotRelEquiv E hn m z := by
  change diskSphereRelEquiv E hn m (diskBundleRelEquiv E hn m
    ((diskBundleRelEquiv E hn m).symm ((diskSphereRelEquiv E hn m).symm (thomQuotRelEquiv E hn m z)))) = _
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]

lemma thomSpaceRel_thomSpaceClass {B : Type} [TopologicalSpace B] [CompactSpace B] {r : ℕ}
    (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]
    (hn : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E => ‖p.2‖)) :
    thomSpaceRelCohomologyEquiv E hn (0 + r) (thomSpaceClass E hn) =
      relCohomologyCast _ _ (Nat.zero_add r).symm (thomClass r E) := by
  have h1 : thomSpaceRelCohomologyEquiv E hn (0 + r) (thomSpaceClass E hn) =
      thomCupEquiv r E 0 (cohomologyOne (topSSet B)) :=
    (thomSpaceRelCohomologyEquiv E hn (0 + r)).apply_symm_apply _
  rw [h1]; exact cupRelRight_one _ _ _

/-- Norm-preserving bundle maps inducing fiber homeomorphisms pull back `thomSpaceClass` to `thomSpaceClass`. -/
lemma thomSpaceClass_pullback_of_iso {B₁ B₂ : Type} [TopologicalSpace B₁] [CompactSpace B₁]
    [TopologicalSpace B₂] [CompactSpace B₂] {r : ℕ}
    (E₁ : B₁ → Type) [∀ b, NormedAddCommGroup (E₁ b)] [∀ b, NormedSpace ℝ (E₁ b)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E₁)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E₁] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E₁]
    (hnorm₁ : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E₁ => ‖p.2‖))
    (E₂ : B₂ → Type) [∀ b, NormedAddCommGroup (E₂ b)] [∀ b, NormedSpace ℝ (E₂ b)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E₂)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E₂] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E₂]
    (hnorm₂ : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E₂ => ‖p.2‖))
    (f : C(B₁, B₂))
    (φ : C(Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E₁, Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E₂))
    (hnormφ : ∀ p, ‖(φ p).2‖ = ‖p.2‖)
    (hfib : ∀ b : B₁, ∃ e : E₁ b ≃ₜ E₂ (f b),
      (∀ v, φ (Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin r)) b v) =
        Bundle.TotalSpace.mk' (EuclideanSpace ℝ (Fin r)) (f b) (e v)) ∧
      (∀ v, v ≠ 0 ↔ e v ≠ 0)) :
    topRelCohomologyMap (A := {thomBasepoint _ E₁}) (B := {thomBasepoint _ E₂})
      ⟨thomMap φ hnormφ, continuous_thomMap φ φ.continuous hnormφ⟩
      (fun _ h => by rw [Set.mem_singleton_iff.mp h]; rfl) (0 + r)
      (thomSpaceClass E₂ hnorm₂) = thomSpaceClass E₁ hnorm₁ := by
  have hφ_nz : Set.MapsTo φ (nonzeroSet _ E₁) (nonzeroSet _ E₂) := fun ⟨b, v⟩ hv => by
    rcases hfib b with ⟨e, he, h0e⟩; show (φ (Bundle.TotalSpace.mk' _ b v)).2 ≠ 0; rw [he v]; exact (h0e v).mp hv
  have hU : topRelCohomologyMap φ hφ_nz r (thomClass r E₂) = thomClass r E₁ := by
    refine thomClassGen_unique (eucEquivFin r) (eucEquivFin_nonzero r) _ fun b => ?_
    rcases hfib b with ⟨e, he, h0e⟩
    have hcomp : fiberRestrict E₁ b (topRelCohomologyMap φ hφ_nz r (thomClass r E₂)) =
        topPairHomeomorphEquiv e h0e r (fiberRestrict E₂ (f b) (thomClass r E₂)) :=
      (topRelCohomologyMap_comp_eq_t (A := {v | v ≠ 0}) (h := (fiberIncl _ E₂ (f b)).comp ⟨e, e.continuous⟩)
          (hh := fun v hv => (h0e v).mp hv) (fun v => he v) r _).trans
        (topRelCohomologyMap_comp_eq_t (A := {v | v ≠ 0}) (hf := fun v hv => (h0e v).mp hv) (fun _ => rfl) r _).symm
    rw [hcomp]; intro h0
    exact thomClassGen_fiber_ne_zero (eucEquivFin r) (eucEquivFin_nonzero r) (f b)
      ((topPairHomeomorphEquiv e h0e r).injective (h0.trans (map_zero _).symm))
  let φD : C(DiskBundle (EuclideanSpace ℝ (Fin r)) E₁, DiskBundle (EuclideanSpace ℝ (Fin r)) E₂) :=
    ⟨fun p => ⟨φ p.1, (hnormφ p.1).trans_le p.2⟩, (φ.continuous.comp continuous_subtype_val).subtype_mk _⟩
  let incl₁ : C(DiskBundle (EuclideanSpace ℝ (Fin r)) E₁, Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E₁) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let incl₂ : C(DiskBundle (EuclideanSpace ℝ (Fin r)) E₂, Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E₂) :=
    ⟨Subtype.val, continuous_subtype_val⟩
  let q₁ : C(DiskBundle (EuclideanSpace ℝ (Fin r)) E₁, ThomSpace (EuclideanSpace ℝ (Fin r)) E₁) := ⟨thomMk, continuous_thomMk⟩
  let q₂ : C(DiskBundle (EuclideanSpace ℝ (Fin r)) E₂, ThomSpace (EuclideanSpace ℝ (Fin r)) E₂) := ⟨thomMk, continuous_thomMk⟩
  let tMap : C(ThomSpace (EuclideanSpace ℝ (Fin r)) E₁, ThomSpace (EuclideanSpace ℝ (Fin r)) E₂) :=
    ⟨thomMap φ hnormφ, continuous_thomMap φ φ.continuous hnormφ⟩
  have hS1_nz : Set.MapsTo (ContinuousMap.id (DiskBundle (EuclideanSpace ℝ (Fin r)) E₁))
      (diskSphereSet _ E₁) (diskNonzeroSet _ E₁) := fun p hp h0 => by
    change ‖p.1.2‖ = 1 at hp; change p.1.2 = 0 at h0; rw [h0, norm_zero] at hp; exact zero_ne_one hp
  have hS2_nz : Set.MapsTo (ContinuousMap.id (DiskBundle (EuclideanSpace ℝ (Fin r)) E₂))
      (diskSphereSet _ E₂) (diskNonzeroSet _ E₂) := fun p hp h0 => by
    change ‖p.1.2‖ = 1 at hp; change p.1.2 = 0 at h0; rw [h0, norm_zero] at hp; exact zero_ne_one hp
  have hnat : ∀ y, thomSpaceRelCohomologyEquiv E₁ hnorm₁ (0 + r)
      (topRelCohomologyMap (A := {thomBasepoint _ E₁}) (B := {thomBasepoint _ E₂}) tMap
        (fun _ h => by rw [Set.mem_singleton_iff.mp h]; rfl) (0 + r) y) =
      topRelCohomologyMap φ hφ_nz (0 + r) (thomSpaceRelCohomologyEquiv E₂ hnorm₂ (0 + r) y) := fun y => by
    apply (diskBundleRelEquiv E₁ hnorm₁ (0 + r)).injective; apply (diskSphereRelEquiv E₁ hnorm₁ (0 + r)).injective
    rw [thomSpaceRel_comp_disk E₁ hnorm₁, thomQuotRelEquiv_apply, diskSphereRelEquiv_apply, diskBundleRelEquiv_apply]
    have hL1 := topRelCohomologyMap_comp_eq_t (A := diskSphereSet _ E₁) (B := {thomBasepoint _ E₁}) (C := {thomBasepoint _ E₂})
      (f := q₁) (g := tMap) (h := tMap.comp q₁)
      (hf := fun p hp => thomMk_eq_basepoint_of_norm_eq_one p hp)
      (hg := fun _ h => by rw [Set.mem_singleton_iff.mp h]; rfl)
      (hh := fun p hp => by rw [Set.mem_singleton_iff]; change thomMap φ hnormφ (thomMk p) = _; rw [thomMk_eq_basepoint_of_norm_eq_one p hp]; rfl)
      (fun _ => rfl) (0 + r) y
    have hL2 := topRelCohomologyMap_comp_eq_t (A := diskSphereSet _ E₁) (B := diskSphereSet _ E₂) (C := {thomBasepoint _ E₂})
      (f := φD) (g := q₂) (h := tMap.comp q₁)
      (hf := fun p hp => (hnormφ p.1).trans hp) (hg := fun p hp => thomMk_eq_basepoint_of_norm_eq_one p hp)
      (hh := fun p hp => by rw [Set.mem_singleton_iff]; change thomMap φ hnormφ (thomMk p) = _; rw [thomMk_eq_basepoint_of_norm_eq_one p hp]; rfl)
      (fun _ => rfl) (0 + r) y
    have hL3 : topRelCohomologyMap (A := diskSphereSet _ E₁) (B := diskSphereSet _ E₂) φD
        (fun p hp => (hnormφ p.1).trans hp) (0 + r) (thomQuotRelEquiv E₂ hnorm₂ (0 + r) y) =
        topRelCohomologyMap (A := diskSphereSet _ E₁) (B := nonzeroSet _ E₂) (incl₂.comp φD)
          (fun p hp => hφ_nz (hS1_nz hp)) (0 + r) (thomSpaceRelCohomologyEquiv E₂ hnorm₂ (0 + r) y) := by
      rw [← thomSpaceRel_comp_disk E₂ hnorm₂ (0 + r) y, diskSphereRelEquiv_apply, diskBundleRelEquiv_apply]
      have ha := topRelCohomologyMap_comp_eq_t (A := diskSphereSet _ E₁) (B := diskSphereSet _ E₂) (C := diskNonzeroSet _ E₂)
        (f := φD) (g := ContinuousMap.id _) (h := φD)
        (hf := fun p hp => (hnormφ p.1).trans hp) (hg := hS2_nz) (hh := fun p hp => hφ_nz (hS1_nz hp))
        (fun _ => rfl) (0 + r) (topRelCohomologyMap (A := diskNonzeroSet _ E₂) (B := nonzeroSet _ E₂) incl₂ (fun _ h => h) (0 + r)
          (thomSpaceRelCohomologyEquiv E₂ hnorm₂ (0 + r) y))
      have hb := topRelCohomologyMap_comp_eq_t (A := diskSphereSet _ E₁) (B := diskNonzeroSet _ E₂) (C := nonzeroSet _ E₂)
        (f := φD) (g := incl₂) (h := incl₂.comp φD)
        (hf := fun p hp => hφ_nz (hS1_nz hp)) (hg := fun _ h => h) (hh := fun p hp => hφ_nz (hS1_nz hp))
        (fun _ => rfl) (0 + r) (thomSpaceRelCohomologyEquiv E₂ hnorm₂ (0 + r) y)
      exact ha.trans hb
    have hR1 := topRelCohomologyMap_comp_eq_t (A := diskSphereSet _ E₁) (B := diskNonzeroSet _ E₁) (C := nonzeroSet _ E₁)
      (f := ContinuousMap.id _) (g := incl₁) (h := incl₁)
      (hf := hS1_nz) (hg := fun _ h => h) (hh := fun p hp => hS1_nz hp)
      (fun _ => rfl) (0 + r) (topRelCohomologyMap φ hφ_nz (0 + r) (thomSpaceRelCohomologyEquiv E₂ hnorm₂ (0 + r) y))
    have hR2 := topRelCohomologyMap_comp_eq_t (A := diskSphereSet _ E₁) (B := nonzeroSet _ E₁) (C := nonzeroSet _ E₂)
      (f := incl₁) (g := φ) (h := incl₂.comp φD)
      (hf := fun p hp => hS1_nz hp) (hg := hφ_nz) (hh := fun p hp => hφ_nz (hS1_nz hp))
      (fun _ => rfl) (0 + r) (thomSpaceRelCohomologyEquiv E₂ hnorm₂ (0 + r) y)
    exact (hL1.trans (hL2.symm.trans hL3)).trans (hR1.trans hR2).symm
  apply (thomSpaceRelCohomologyEquiv E₁ hnorm₁ (0 + r)).injective
  rw [hnat, thomSpaceRel_thomSpaceClass E₂ hnorm₂, thomSpaceRel_thomSpaceClass E₁ hnorm₁,
    topRelCohomologyMap_cast_eq, hU]

end SymmetryPhysics.Topology.GeometricBordism.HPnMSpinCoh
