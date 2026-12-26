/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.KanSpectrumGenEM
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.SerreKZ2Cohomology

/-!
# Mod-2 Cohomology of the Eilenberg–MacLane Spectrum `H𝔽₂`: `H^*(H𝔽₂; 𝔽₂) ≅ 𝒜`

Constructs the canonical `𝒜`-module isomorphism between the mod-2 Steenrod algebra `𝒜` (as a
free rank-1 graded left `𝒜`-module `steenrodRegularModule`) and the spectrum mod-2 cohomology
`kanSpectrumMod2Cohomology hF2KanSpectrum` (and `kanSpectrumMod2Cohomology (emKanSpectrum (ZMod 2))`):

1. `steenrodRegularModule`: `𝒜` as a `GradedAModule` with carrier `d ↦ steenrodDeg d`, together
   with the universal evaluation homomorphism `steenrodEvalHom M u₀ : AHom steenrodRegularModule M`
   and two-sided inverse builder `aHomInvOfBijective`.
2. `reducedToAbs_bijective_of_pos`: for every pointed simplicial set `(X, x₀)` and every `m ≥ 1`,
   `reducedToAbs X x₀ m : H̃^m(X, x₀; 𝔽₂) →ₗ H^m(X; 𝔽₂)` is bijective (every normalized `m`-cocycle
   vanishes on the degenerate constant simplex `constSimplex X x₀ ⦋m⦌`).
3. `emFundClassReduced`, `emLoopMap_fundClass`, and `emSpectrumFundClass`: the coherent sequence
   of fundamental classes `ι_n ∈ H̃^n(K(ℤ/2, n), 0; 𝔽₂)` satisfying `σ_n^* (loopCohomologyMap ι_{n+1}) = ι_n`
   strictly at the cochain level.
4. `emSteenrodEval`, `emSteenrodEval_bijective`, `hF2SteenrodEval`, `hF2SteenrodEvalInv`,
   `hF2SteenrodEval_bijective`: proving `H^*(H𝔽₂; 𝔽₂) ≅ 𝒜` as `GradedAModule`s via
   `serre_KZ2_stable_equiv`, with sanity check verifying `dim H^d(H𝔽₂; 𝔽₂) = 1, 1, 1, 2, 2, 2, 3`
   for `d = 0, …, 6`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.NormalizedCochains
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEMLoop
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEMPathSerre
open SymmetryPhysics.Topology.GeometricBordism.KanLoop
open SymmetryPhysics.Topology.GeometricBordism.KanSpectra
open SymmetryPhysics.Topology.GeometricBordism.KanSpectrumEM
open SymmetryPhysics.Topology.GeometricBordism.KanSpectrumGenEM
open SymmetryPhysics.Topology.GeometricBordism.ReducedSSetCohomology
open SymmetryPhysics.Topology.GeometricBordism.SpectrumCohomology
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.TransgressionSS
open SymmetryPhysics.Topology.GeometricBordism.SerreKZ2
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.HF2Cohomology

/-! ### 1. Regular Left `𝒜`-Module and Universal Evaluation -/

/-- The mod-2 Steenrod algebra `𝒜` as a free rank-1 graded left `𝒜`-module. -/
def steenrodRegularModule : GradedAModule where
  carrier d := steenrodDeg d
  addCommGroup _ := inferInstance
  module _ := inferInstance
  actA p q :=
    { toFun := fun a =>
        { toFun := fun b => ⟨a.1 * b.1, by rw [add_comm q p]; exact mul_mem_steenrodDeg a.2 b.2⟩
          map_add' := fun _ _ => Subtype.ext (mul_add _ _ _)
          map_smul' := fun _ _ => Subtype.ext (mul_smul_comm _ _ _) }
      map_add' := fun _ _ => LinearMap.ext fun _ => Subtype.ext (add_mul _ _ _)
      map_smul' := fun _ _ => LinearMap.ext fun _ => Subtype.ext (smul_mul_assoc _ _ _) }
  actA_one _ _ := Subtype.ext (one_mul _)
  actA_mul p₁ p₂ q a b x := by
    have hrec : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (y : steenrodDeg m₁), ((h ▸ y : steenrodDeg m₂)).1 = y.1 := by
      rintro _ _ rfl _; rfl
    apply Subtype.ext; rw [hrec]; exact mul_assoc a.1 b.1 x.1

/-- Universal evaluation `𝒜`-module homomorphism `𝒜 ⟶ M` sending `1 ↦ u₀`. -/
def steenrodEvalHom (M : GradedAModule) (u₀ : M.carrier 0) : AHom steenrodRegularModule M where
  toFun d :=
    { toFun := fun (a : steenrodDeg d) => M.castDeg (zero_add d) (M.actA d 0 a u₀)
      map_add' := fun (a b : steenrodDeg d) => by
        change M.castDeg (zero_add d) (M.actA d 0 (a + b) u₀) = _
        rw [map_add, LinearMap.add_apply, map_add]
      map_smul' := fun r (a : steenrodDeg d) => by
        change M.castDeg (zero_add d) (M.actA d 0 (r • a) u₀) = _
        rw [map_smul, LinearMap.smul_apply, map_smul]; rfl }
  map_actA p q a b := by
    let b' : steenrodDeg q := b
    change M.castDeg (zero_add (q + p)) (M.actA (q + p) 0 ⟨a.1 * b'.1, _⟩ u₀) =
      M.actA p q a (M.castDeg (zero_add q) (M.actA q 0 b' u₀))
    have hcomm : M.actA (q + p) 0 ⟨a.1 * b'.1, by rw [add_comm q p]; exact mul_mem_steenrodDeg a.2 b'.2⟩ u₀ =
        M.castDeg (show 0 + (p + q) = 0 + (q + p) by omega)
          (M.actA (p + q) 0 ⟨a.1 * b'.1, mul_mem_steenrodDeg a.2 b'.2⟩ u₀) := by
      have h : ∀ {m₁ m₂ : ℕ} (e : m₁ = m₂) (c : SteenrodAlgebra) (h1 : c ∈ steenrodDeg m₁) (h2 : c ∈ steenrodDeg m₂),
          M.actA m₂ 0 ⟨c, h2⟩ u₀ = M.castDeg (congrArg (0 + ·) e) (M.actA m₁ 0 ⟨c, h1⟩ u₀) := by
        rintro _ _ rfl _ _ _; rfl
      exact h (add_comm p q) (a.1 * b'.1) _ _
    rw [hcomm, M.actA_mul_cast p q 0 a b' u₀, M.actA_castDeg, M.castDeg_trans, M.castDeg_trans]

/-- Two-sided inverse `AHom` of a degreewise bijective `AHom`. -/
def aHomInvOfBijective {M N : GradedAModule} (f : AHom M N)
    (hf : ∀ t, Function.Bijective (f.toFun t)) : AHom N M where
  toFun t := (LinearEquiv.ofBijective (f.toFun t) (hf t)).symm.toLinearMap
  map_actA p q a x := by
    apply (hf (q + p)).1
    have hR : f.toFun (q + p) ((LinearEquiv.ofBijective (f.toFun (q + p)) (hf (q + p))).symm (N.actA p q a x)) =
        N.actA p q a x := (LinearEquiv.ofBijective _ (hf (q + p))).apply_symm_apply _
    have hL : f.toFun (q + p) (M.actA p q a ((LinearEquiv.ofBijective (f.toFun q) (hf q)).symm x)) =
        N.actA p q a x := by
      rw [f.map_actA]; exact congrArg (N.actA p q a) ((LinearEquiv.ofBijective _ (hf q)).apply_symm_apply x)
    exact hR.trans hL.symm

lemma aHomInvOfBijective_comp {M N : GradedAModule} (f : AHom M N)
    (hf : ∀ t, Function.Bijective (f.toFun t)) :
    (aHomInvOfBijective f hf).comp f = AHom.id M := by
  ext t x; exact (LinearEquiv.ofBijective _ (hf t)).symm_apply_apply x

lemma comp_aHomInvOfBijective {M N : GradedAModule} (f : AHom M N)
    (hf : ∀ t, Function.Bijective (f.toFun t)) :
    f.comp (aHomInvOfBijective f hf) = AHom.id N := by
  ext t x; exact (LinearEquiv.ofBijective _ (hf t)).apply_symm_apply x

/-! ### 2. Bijectivity of `reducedToAbs` in Positive Degrees and Action Compatibility -/

/-- For every pointed simplicial set `(X, x₀)` and every `m ≥ 1`, `reducedToAbs X x₀ m` is bijective. -/
theorem reducedToAbs_bijective_of_pos (X : SSet.{0}) (x₀ : X _⦋0⦌) {m : ℕ} (hm : 1 ≤ m) :
    Function.Bijective (reducedToAbs X x₀ m) := by
  refine ⟨reducedToAbs_injective X x₀ m, fun u => ?_⟩
  let u' : Mod2CapProduct.Cohomology X m := (ssetCohomologyEquiv X m).symm u
  obtain ⟨c, hc⟩ := (normCohomologyEquiv X m).surjective u'
  refine Quotient.inductionOn' c (fun α hα => ?_) hc
  have hdeg : constSimplex X x₀ ⦋m⦌ ∈ X.degenerate m :=
    ⟨0, by omega, toZero ⦋m⦌, x₀, rfl⟩
  have hred : α.1.1 ∈ ReducedCochain X x₀ m := α.1.2 (constSimplex X x₀ ⦋m⦌) hdeg
  have hcoc_mod2 : Mod2CapProduct.coboundary X m α.1.1 = 0 := congrArg Subtype.val α.2
  have hcoc : α.1.1 ∈ SimplicialOrderFaces.Cocycle (ofSSet X) m := by
    change SimplicialOrderFaces.coboundary (ssetToFaceComplex X) m α.1.1 = 0
    rw [coboundary_sset_eq]; exact hcoc_mod2
  refine ⟨reducedCohomologyMk X x₀ m ⟨α.1.1, hred, hcoc⟩, ?_⟩
  rw [reducedToAbs_mk]
  have hmk : cohomologyMk X m ⟨α.1.1, hcoc_mod2⟩ = (ssetCohomologyEquiv X m).symm u := hα
  have h1 := congrArg (ssetCohomologyEquiv X m) hmk
  rw [LinearEquiv.apply_symm_apply] at h1; exact h1

private lemma reducedActA_sqMonomial (X : SSet.{0}) (x₀ : X _⦋0⦌) (I : List ℕ) (n : ℕ)
    (x : (reducedSSetMod2Cohomology X x₀).carrier n) :
    (ssetCohomologyEquiv X (n + I.sum)).symm
      (reducedToAbs X x₀ (n + I.sum)
        ((reducedSSetMod2Cohomology X x₀).actA I.sum n ⟨sqMonomial I, sqMonomial_mem_steenrodDeg I⟩ x)) =
      ssetSqList X I n ((ssetCohomologyEquiv X n).symm (reducedToAbs X x₀ n x)) := by
  induction I with
  | nil =>
    change (ssetCohomologyEquiv X (n + 0)).symm
      (reducedToAbs X x₀ (n + 0) ((reducedSSetMod2Cohomology X x₀).actA 0 n ⟨1, one_mem_steenrodDeg⟩ x)) = _
    rw [(reducedSSetMod2Cohomology X x₀).actA_one n x]; rfl
  | cons k L ih =>
    have hact : (reducedSSetMod2Cohomology X x₀).actA (k + L.sum) n
        ⟨sqGen k * sqMonomial L, mul_mem_steenrodDeg (sqGen_mem_steenrodDeg k) (sqMonomial_mem_steenrodDeg L)⟩ x =
        gradCast (M := ReducedCohomology X x₀) (show (n + L.sum) + k = n + (k + L.sum) by omega)
          (reducedSq X x₀ (n + L.sum) k
            ((reducedSSetMod2Cohomology X x₀).actA L.sum n ⟨sqMonomial L, sqMonomial_mem_steenrodDeg L⟩ x)) := by
      have hm := (reducedSSetMod2Cohomology X x₀).actA_mul_cast k L.sum n
        ⟨sqGen k, sqGen_mem_steenrodDeg k⟩ ⟨sqMonomial L, sqMonomial_mem_steenrodDeg L⟩ x
      have hsq : ∀ y : (reducedSSetMod2Cohomology X x₀).carrier (n + L.sum),
          (reducedSSetMod2Cohomology X x₀).actA k (n + L.sum) ⟨sqGen k, sqGen_mem_steenrodDeg k⟩ y =
            reducedSq X x₀ (n + L.sum) k y :=
        fun y => gradedAModuleOfSq_actSq _ _ _ _ k (n + L.sum) y
      exact hm.trans (congrArg ((reducedSSetMod2Cohomology X x₀).castDeg _) (hsq _))
    have hcast : ∀ {a b : ℕ} (h : a = b) (y : ReducedCohomology X x₀ a),
        (ssetCohomologyEquiv X b).symm (reducedToAbs X x₀ b (gradCast (M := ReducedCohomology X x₀) h y)) =
          TransgressionSS.cohomologyCast X h ((ssetCohomologyEquiv X a).symm (reducedToAbs X x₀ a y)) := by
      rintro _ _ rfl _; rfl
    change (ssetCohomologyEquiv X (n + (k + L.sum))).symm
      (reducedToAbs X x₀ (n + (k + L.sum))
        ((reducedSSetMod2Cohomology X x₀).actA (k + L.sum) n ⟨sqGen k * sqMonomial L, _⟩ x)) =
      TransgressionSS.cohomologyCast X _ (ssetSq X (n + L.sum) k (ssetSqList X L n _))
    rw [hact, hcast]
    congr 1
    let y : ReducedCohomology X x₀ (n + L.sum) :=
      (reducedSSetMod2Cohomology X x₀).actA L.sum n ⟨sqMonomial L, sqMonomial_mem_steenrodDeg L⟩ x
    change (ssetCohomologyEquiv X (n + L.sum + k)).symm (reducedToAbs X x₀ (n + L.sum + k) (reducedSq X x₀ (n + L.sum) k y)) = _
    rw [reducedToAbs_reducedSq, ← ih]; unfold ssetSq
    simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.apply_symm_apply]; rfl

private lemma seqLoopActA_sqMonomial (X : ℕ → SSet.{0}) (x₀ : ∀ n, (X n) _⦋0⦌)
    (σ : ∀ n, X n ⟶ kanLoopSpace (X (n + 1)) (x₀ (n + 1)))
    (hσ : ∀ n, (σ n).app (op ⦋0⦌) (x₀ n) = kanLoopBase (X (n + 1)) (x₀ (n + 1)))
    (I : List ℕ) (u₀ : (seqLoopMod2Cohomology X x₀ σ hσ).carrier 0) (n : ℕ) :
    (((seqLoopMod2Cohomology X x₀ σ hσ).actA I.sum 0
        ⟨sqMonomial I, sqMonomial_mem_steenrodDeg I⟩ u₀).1 n) =
      gradCast (M := ReducedCohomology (X n) (x₀ n)) (show n + I.sum = (0 + I.sum) + n by omega)
        ((reducedSSetMod2Cohomology (X n) (x₀ n)).actA I.sum n
          ⟨sqMonomial I, sqMonomial_mem_steenrodDeg I⟩
          (gradCast (M := ReducedCohomology (X n) (x₀ n)) (zero_add n) (u₀.1 n))) := by
  induction I with
  | nil =>
    have h1 := (seqLoopMod2Cohomology X x₀ σ hσ).actA_one 0 u₀
    have h2 := (reducedSSetMod2Cohomology (X n) (x₀ n)).actA_one n
      (gradCast (M := ReducedCohomology (X n) (x₀ n)) (zero_add n) (u₀.1 n))
    change (((seqLoopMod2Cohomology X x₀ σ hσ).actA 0 0 ⟨1, one_mem_steenrodDeg⟩ u₀).1 n) =
      gradCast (M := ReducedCohomology (X n) (x₀ n)) (show n + 0 = (0 + 0) + n by omega)
        ((reducedSSetMod2Cohomology (X n) (x₀ n)).actA 0 n ⟨1, one_mem_steenrodDeg⟩
          (gradCast (M := ReducedCohomology (X n) (x₀ n)) (zero_add n) (u₀.1 n)))
    rw [congrArg (fun z => z.1 n) h1, h2]
    exact (gradCast_trans (M := ReducedCohomology (X n) (x₀ n)) (zero_add n) (show n + 0 = (0 + 0) + n by omega) (u₀.1 n)).symm
  | cons k L ih =>
    have hseq := (seqLoopMod2Cohomology X x₀ σ hσ).actA_mul_cast k L.sum 0
      ⟨sqGen k, sqGen_mem_steenrodDeg k⟩ ⟨sqMonomial L, sqMonomial_mem_steenrodDeg L⟩ u₀
    have hred := (reducedSSetMod2Cohomology (X n) (x₀ n)).actA_mul_cast k L.sum n
      ⟨sqGen k, sqGen_mem_steenrodDeg k⟩ ⟨sqMonomial L, sqMonomial_mem_steenrodDeg L⟩
      (gradCast (M := ReducedCohomology (X n) (x₀ n)) (zero_add n) (u₀.1 n))
    have hsq_seq : ∀ y : (seqLoopMod2Cohomology X x₀ σ hσ).carrier (0 + L.sum),
        ((seqLoopMod2Cohomology X x₀ σ hσ).actA k (0 + L.sum) ⟨sqGen k, sqGen_mem_steenrodDeg k⟩ y).1 n =
          gradCast (M := ReducedCohomology (X n) (x₀ n)) (by omega)
            (reducedSq (X n) (x₀ n) ((0 + L.sum) + n) k (y.1 n)) :=
      fun y => congrArg (fun z => z.1 n) (gradedAModuleOfSq_actSq _ _ _ _ k (0 + L.sum) y)
    have hsq_red : ∀ y : (reducedSSetMod2Cohomology (X n) (x₀ n)).carrier (n + L.sum),
        (reducedSSetMod2Cohomology (X n) (x₀ n)).actA k (n + L.sum) ⟨sqGen k, sqGen_mem_steenrodDeg k⟩ y =
          reducedSq (X n) (x₀ n) (n + L.sum) k y :=
      fun y => gradedAModuleOfSq_actSq _ _ _ _ k (n + L.sum) y
    have hcast_carr : ∀ {d₁ d₂ : ℕ} (h : d₁ = d₂) (y : (seqLoopMod2Cohomology X x₀ σ hσ).carrier d₁),
        ((seqLoopMod2Cohomology X x₀ σ hσ).castDeg h y).1 n =
          gradCast (M := ReducedCohomology (X n) (x₀ n)) (congrArg (· + n) h) (y.1 n) := by
      rintro _ _ rfl _; rfl
    have hsq_cast : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (y : ReducedCohomology (X n) (x₀ n) m₁),
        reducedSq (X n) (x₀ n) m₂ k (gradCast h y) =
          gradCast (congrArg (· + k) h) (reducedSq (X n) (x₀ n) m₁ k y) := by
      rintro _ _ rfl _; rfl
    have hcast_red : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (y : (reducedSSetMod2Cohomology (X n) (x₀ n)).carrier m₁),
        (reducedSSetMod2Cohomology (X n) (x₀ n)).castDeg h y = gradCast (M := ReducedCohomology (X n) (x₀ n)) h y := by
      rintro _ _ rfl _; rfl
    have hLHS : (((seqLoopMod2Cohomology X x₀ σ hσ).actA (k + L.sum) 0
        ⟨sqGen k * sqMonomial L, mul_mem_steenrodDeg (sqGen_mem_steenrodDeg k) (sqMonomial_mem_steenrodDeg L)⟩ u₀).1 n) =
        gradCast (M := ReducedCohomology (X n) (x₀ n)) (show (n + L.sum) + k = (0 + (k + L.sum)) + n by omega)
          (reducedSq (X n) (x₀ n) (n + L.sum) k
            ((reducedSSetMod2Cohomology (X n) (x₀ n)).actA L.sum n ⟨sqMonomial L, sqMonomial_mem_steenrodDeg L⟩
              (gradCast (M := ReducedCohomology (X n) (x₀ n)) (zero_add n) (u₀.1 n)))) := by
      refine (congrArg (fun z => z.1 n) hseq).trans ((hcast_carr _ _).trans ?_)
      refine (congrArg (gradCast _) (hsq_seq _)).trans ?_
      refine (congrArg (gradCast _) (congrArg (gradCast _) (congrArg (reducedSq (X n) (x₀ n) ((0 + L.sum) + n) k) ih))).trans ?_
      refine (congrArg (gradCast _) (congrArg (gradCast _) (hsq_cast _ _))).trans ?_
      rw [gradCast_trans, gradCast_trans]
    have hRHS : gradCast (M := ReducedCohomology (X n) (x₀ n)) (show n + (k + L.sum) = (0 + (k + L.sum)) + n by omega)
        ((reducedSSetMod2Cohomology (X n) (x₀ n)).actA (k + L.sum) n
          ⟨sqGen k * sqMonomial L, mul_mem_steenrodDeg (sqGen_mem_steenrodDeg k) (sqMonomial_mem_steenrodDeg L)⟩
          (gradCast (M := ReducedCohomology (X n) (x₀ n)) (zero_add n) (u₀.1 n))) =
        gradCast (M := ReducedCohomology (X n) (x₀ n)) (show (n + L.sum) + k = (0 + (k + L.sum)) + n by omega)
          (reducedSq (X n) (x₀ n) (n + L.sum) k
            ((reducedSSetMod2Cohomology (X n) (x₀ n)).actA L.sum n ⟨sqMonomial L, sqMonomial_mem_steenrodDeg L⟩
              (gradCast (M := ReducedCohomology (X n) (x₀ n)) (zero_add n) (u₀.1 n)))) := by
      refine (congrArg (gradCast (M := ReducedCohomology (X n) (x₀ n)) _) hred).trans ?_
      refine (congrArg (gradCast (M := ReducedCohomology (X n) (x₀ n)) _) (hcast_red _ _)).trans ?_
      refine (congrArg (gradCast (M := ReducedCohomology (X n) (x₀ n)) _)
        (congrArg (gradCast (M := ReducedCohomology (X n) (x₀ n)) _) (hsq_red _))).trans ?_
      exact gradCast_trans (M := ReducedCohomology (X n) (x₀ n)) _ _ _
    exact hLHS.trans hRHS.symm

/-! ### 3. Fundamental Class of `H𝔽₂` and `H^*(emKanSpectrum (ZMod 2); 𝔽₂) ≅ 𝒜` -/

/-- Reduced fundamental `n`-cocycle of `K(ℤ/2, n)`. -/
def emFundCocycleReduced (n : ℕ) :
    ReducedCocycle (simplicialEM (ZMod 2) n) (simplicialEMBase (ZMod 2) n) n :=
  ⟨(emFundCocycle n).1,
   by change (constSimplex (simplicialEM (ZMod 2) n) (simplicialEMBase (ZMod 2) n) ⦋n⦌).1 _ = 0; rfl,
   by change SimplicialOrderFaces.coboundary (ssetToFaceComplex (simplicialEM (ZMod 2) n)) n (emFundCocycle n).1 = 0
      rw [coboundary_sset_eq]; exact (emFundCocycle n).2⟩

/-- Reduced fundamental cohomology class `ι_n ∈ H̃^n(K(ℤ/2, n), 0; 𝔽₂)`. -/
def emFundClassReduced (n : ℕ) :
    ReducedCohomology (simplicialEM (ZMod 2) n) (simplicialEMBase (ZMod 2) n) n :=
  reducedCohomologyMk _ _ n (emFundCocycleReduced n)

private lemma emFundClassReduced_toAbs (n : ℕ) :
    (ssetCohomologyEquiv (simplicialEM (ZMod 2) n) n).symm
      (reducedToAbs _ _ n (emFundClassReduced n)) = emFundClass n := rfl

/-- Strict cochain-level loop suspension identity: `σ_n^*(loopCohomologyMap ι_{n+1}) = ι_n`. -/
lemma emLoopMap_fundClass (n : ℕ) :
    reducedCohomologyMap (emLoopMap (ZMod 2) n) (emLoopMap_base (ZMod 2) n) n
      (loopCohomologyMap (simplicialEM (ZMod 2) (n + 1)) (simplicialEMBase (ZMod 2) (n + 1)) n
        (emFundClassReduced (n + 1))) = emFundClassReduced n := by
  change reducedCohomologyMk _ _ n _ = reducedCohomologyMk _ _ n (emFundCocycleReduced n)
  congr 1; apply Subtype.ext; funext α
  let idN : (Δ[n] : SSet.{0}) _⦋n⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n⦌)
  let idN1 : (Δ[n + 1] : SSet.{0}) _⦋n + 1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 ⦋n + 1⦌)
  change (((emLoopMap (ZMod 2) n).app (op ⦋n⦌) α).1).1 idN1 = α.1 idN
  rw [show (((emLoopMap (ZMod 2) n).app (op ⦋n⦌) α).1).1 idN1 =
      ∑ i : Fin (n + 2), (-1 : ℤ) ^ i.1 •
        (if h : ∀ a : Fin (n + 1), ((Δ[n + 1] : SSet.{0}).δ i idN1) a ≠ 0 then
          α.1 (SSet.stdSimplex.objMk.{0} (m := op ⦋n⦌)
            ⟨fun a => (((Δ[n + 1] : SSet.{0}).δ i idN1) a).pred (h a),
             fun _ _ hab => Nat.sub_le_sub_right (SSet.stdSimplex.monotone_apply _ hab) 1⟩)
        else 0) from by
      change (SimplicialEM.coboundary (ZMod 2) Δ[n + 1] n _ idN1) = _
      rw [SimplicialEM.coboundary_apply]; rfl]
  rw [Fin.sum_univ_succ]
  have h0 : ∀ a : Fin (n + 1), ((Δ[n + 1] : SSet.{0}).δ (0 : Fin (n + 2)) idN1) a ≠ 0 := fun a =>
    Fin.succ_ne_zero a
  have hhead : (-1 : ℤ) ^ (0 : Fin (n + 2)).1 •
      (if h : ∀ a : Fin (n + 1), ((Δ[n + 1] : SSet.{0}).δ 0 idN1) a ≠ 0 then
        α.1 (SSet.stdSimplex.objMk.{0} (m := op ⦋n⦌)
          ⟨fun a => (((Δ[n + 1] : SSet.{0}).δ 0 idN1) a).pred (h a),
           fun _ _ hab => Nat.sub_le_sub_right (SSet.stdSimplex.monotone_apply _ hab) 1⟩)
      else 0) = α.1 idN := by
    rw [dif_pos h0]; change (-1 : ℤ) ^ (0 : ℕ) • _ = _; rw [pow_zero, one_zsmul]
    exact congrArg α.1 (SSet.stdSimplex.ext _ _ fun a => Fin.ext rfl)
  have htail : ∀ j : Fin (n + 1), (-1 : ℤ) ^ j.succ.1 •
      (if h : ∀ a : Fin (n + 1), ((Δ[n + 1] : SSet.{0}).δ j.succ idN1) a ≠ 0 then
        α.1 (SSet.stdSimplex.objMk.{0} (m := op ⦋n⦌)
          ⟨fun a => (((Δ[n + 1] : SSet.{0}).δ j.succ idN1) a).pred (h a),
           fun _ _ hab => Nat.sub_le_sub_right (SSet.stdSimplex.monotone_apply _ hab) 1⟩)
      else 0) = 0 := fun j => by
    have hz : ((Δ[n + 1] : SSet.{0}).δ j.succ idN1) 0 = 0 := by
      change j.succ.succAbove 0 = 0; exact Fin.succAbove_of_castSucc_lt _ _ (Fin.succ_pos j)
    rw [dif_neg (fun h => h 0 hz), smul_zero]
  rw [hhead, Finset.sum_eq_zero (fun j _ => htail j), add_zero]

/-- Degree-0 fundamental cohomology class `ι ∈ H^0(H𝔽₂; 𝔽₂)` of `emKanSpectrum (ZMod 2)`. -/
def emSpectrumFundClass : (kanSpectrumMod2Cohomology (emKanSpectrum (ZMod 2))).carrier 0 :=
  ⟨fun n => gradCast (M := ReducedCohomology (simplicialEM (ZMod 2) n) (simplicialEMBase (ZMod 2) n))
      (zero_add n).symm (emFundClassReduced n),
   fun n => by
    change reducedCohomologyMap (emLoopMap (ZMod 2) n) (emLoopMap_base (ZMod 2) n) (0 + n)
      (loopCohomologyMap (simplicialEM (ZMod 2) (n + 1)) (simplicialEMBase (ZMod 2) (n + 1)) (0 + n)
        (gradCast (M := ReducedCohomology (simplicialEM (ZMod 2) (n + 1)) (simplicialEMBase (ZMod 2) (n + 1)))
          (by omega) (gradCast (zero_add (n + 1)).symm (emFundClassReduced (n + 1))))) = _
    rw [gradCast_trans]
    have hstep : ∀ {a b : ℕ} (h : a = b) (x : ReducedCohomology (simplicialEM (ZMod 2) (n + 1)) (simplicialEMBase (ZMod 2) (n + 1)) (a + 1)),
        reducedCohomologyMap (emLoopMap (ZMod 2) n) (emLoopMap_base (ZMod 2) n) b
          (loopCohomologyMap (simplicialEM (ZMod 2) (n + 1)) (simplicialEMBase (ZMod 2) (n + 1)) b
            (gradCast (congrArg (· + 1) h) x)) =
          gradCast h (reducedCohomologyMap (emLoopMap (ZMod 2) n) (emLoopMap_base (ZMod 2) n) a
            (loopCohomologyMap (simplicialEM (ZMod 2) (n + 1)) (simplicialEMBase (ZMod 2) (n + 1)) a x)) := by
      rintro _ _ rfl _; rfl
    rw [hstep (zero_add n).symm (emFundClassReduced (n + 1)), emLoopMap_fundClass n]⟩

/-- Canonical `𝒜`-module homomorphism `𝒜 ⟶ H^*(emKanSpectrum (ZMod 2); 𝔽₂)` sending `a ↦ a • ι`. -/
def emSteenrodEval : AHom steenrodRegularModule (kanSpectrumMod2Cohomology (emKanSpectrum (ZMod 2))) :=
  steenrodEvalHom (kanSpectrumMod2Cohomology (emKanSpectrum (ZMod 2))) emSpectrumFundClass

private def emSteenrodLevelEval (d n : ℕ) :
    steenrodDeg d →ₗ[ZMod 2]
      ReducedCohomology (simplicialEM (ZMod 2) n) (simplicialEMBase (ZMod 2) n) (d + n) where
  toFun a := (emSteenrodEval.toFun d a).1 n
  map_add' a b := congrArg (fun c => c.1 n) (map_add (emSteenrodEval.toFun d) a b)
  map_smul' r a := congrArg (fun c => c.1 n) (map_smul (emSteenrodEval.toFun d) r a)

private lemma emSteenrodLevelEval_bijective (d n : ℕ) (hd : d < n) :
    Function.Bijective (emSteenrodLevelEval d n) := by
  let K := simplicialEM (ZMod 2) n; let k0 := simplicialEMBase (ZMod 2) n
  let e1 : ReducedCohomology K k0 (d + n) ≃ₗ[ZMod 2] ReducedCohomology K k0 (n + d) :=
    gradCast (M := ReducedCohomology K k0) (add_comm d n)
  let e2 : ReducedCohomology K k0 (n + d) ≃ₗ[ZMod 2] SimplicialOrderFaces.Cohomology (ofSSet K) (n + d) :=
    LinearEquiv.ofBijective (reducedToAbs K k0 (n + d)) (reducedToAbs_bijective_of_pos K k0 (by omega))
  let e3 : SimplicialOrderFaces.Cohomology (ofSSet K) (n + d) ≃ₗ[ZMod 2] Mod2CapProduct.Cohomology K (n + d) :=
    (ssetCohomologyEquiv K (n + d)).symm
  let eTot : ReducedCohomology K k0 (d + n) ≃ₗ[ZMod 2] Mod2CapProduct.Cohomology K (n + d) :=
    (e1.trans e2).trans e3
  have hcomp : eTot.toLinearMap.comp (emSteenrodLevelEval d n) = (serre_KZ2_stable_equiv n d hd).toLinearMap := by
    apply (admissibleBasis d).ext; intro I
    change (ssetCohomologyEquiv K (n + d)).symm (reducedToAbs K k0 (n + d)
      (gradCast (add_comm d n) ((emSteenrodEval.toFun d (admissibleBasis d I)).1 n))) =
      serre_KZ2_stable_equiv n d hd (admissibleBasis d I)
    rw [serre_KZ2_stable_equiv_basis n d hd I]
    have hI_val : (admissibleBasis d I).1 = sqMonomial I.1 := by
      unfold admissibleBasis; rw [Module.Basis.mk_apply]
    have hact_eq : ∀ {d₁ d₂ : ℕ} (h : d₁ = d₂) (a₁ : steenrodDeg d₁) (a₂ : steenrodDeg d₂), a₁.1 = a₂.1 →
        (emSteenrodEval.toFun d₂ a₂).1 n =
          gradCast (M := ReducedCohomology K k0) (congrArg (· + n) h) ((emSteenrodEval.toFun d₁ a₁).1 n) := by
      rintro _ _ rfl a₁ a₂ ha; rw [Subtype.ext ha]; rfl
    have hcast_carr : ∀ {d₁ d₂ : ℕ} (h : d₁ = d₂)
        (y : (kanSpectrumMod2Cohomology (emKanSpectrum (ZMod 2))).carrier d₁),
        ((kanSpectrumMod2Cohomology (emKanSpectrum (ZMod 2))).castDeg h y).1 n =
          gradCast (M := ReducedCohomology K k0) (congrArg (· + n) h) (y.1 n) := by
      rintro _ _ rfl _; rfl
    have hcast_mod2 : ∀ {a b : ℕ} (h : a = b) (y : ReducedCohomology K k0 a),
        (ssetCohomologyEquiv K b).symm (reducedToAbs K k0 b (gradCast (M := ReducedCohomology K k0) h y)) =
          Mod2CapProduct.cohomologyCast K h ((ssetCohomologyEquiv K a).symm (reducedToAbs K k0 a y)) := by
      rintro _ _ rfl _; rfl
    rw [hact_eq I.2.2 ⟨sqMonomial I.1, sqMonomial_mem_steenrodDeg I.1⟩ (admissibleBasis d I) hI_val.symm]
    change (ssetCohomologyEquiv K (n + d)).symm (reducedToAbs K k0 (n + d)
      (gradCast (add_comm d n) (gradCast (congrArg (· + n) I.2.2)
        (((kanSpectrumMod2Cohomology (emKanSpectrum (ZMod 2))).castDeg (zero_add I.1.sum)
          ((kanSpectrumMod2Cohomology (emKanSpectrum (ZMod 2))).actA I.1.sum 0
            ⟨sqMonomial I.1, sqMonomial_mem_steenrodDeg I.1⟩ emSpectrumFundClass)).1 n)))) = _
    have hseq : (((kanSpectrumMod2Cohomology (emKanSpectrum (ZMod 2))).actA I.1.sum 0
        ⟨sqMonomial I.1, sqMonomial_mem_steenrodDeg I.1⟩ emSpectrumFundClass).1 n) =
      gradCast (M := ReducedCohomology K k0) (show n + I.1.sum = (0 + I.1.sum) + n by omega)
        ((reducedSSetMod2Cohomology K k0).actA I.1.sum n ⟨sqMonomial I.1, sqMonomial_mem_steenrodDeg I.1⟩
          (gradCast (M := ReducedCohomology K k0) (zero_add n) (emSpectrumFundClass.1 n))) :=
      seqLoopActA_sqMonomial _ _ _ _ I.1 emSpectrumFundClass n
    have hstep1 : gradCast (M := ReducedCohomology K k0) (add_comm d n)
        (gradCast (M := ReducedCohomology K k0) (congrArg (· + n) I.2.2)
          (((kanSpectrumMod2Cohomology (emKanSpectrum (ZMod 2))).castDeg (zero_add I.1.sum)
            ((kanSpectrumMod2Cohomology (emKanSpectrum (ZMod 2))).actA I.1.sum 0
              ⟨sqMonomial I.1, sqMonomial_mem_steenrodDeg I.1⟩ emSpectrumFundClass)).1 n)) =
        gradCast (M := ReducedCohomology K k0) (congrArg (n + ·) I.2.2)
          ((reducedSSetMod2Cohomology K k0).actA I.1.sum n
            ⟨sqMonomial I.1, sqMonomial_mem_steenrodDeg I.1⟩ (emFundClassReduced n)) := by
      have hu0 : gradCast (M := ReducedCohomology K k0) (zero_add n) (emSpectrumFundClass.1 n) =
          emFundClassReduced n := by
        change gradCast (M := ReducedCohomology K k0) (zero_add n)
          (gradCast (M := ReducedCohomology K k0) (zero_add n).symm (emFundClassReduced n)) = _
        rw [gradCast_trans]; rfl
      refine (congrArg (gradCast (M := ReducedCohomology K k0) _)
        (congrArg (gradCast (M := ReducedCohomology K k0) _) ((hcast_carr _ _).trans
          (congrArg (gradCast (M := ReducedCohomology K k0) _) hseq)))).trans ?_
      refine (congrArg (gradCast (M := ReducedCohomology K k0) _)
        (congrArg (gradCast (M := ReducedCohomology K k0) _)
          (gradCast_trans (M := ReducedCohomology K k0) _ _ _))).trans ?_
      refine (congrArg (gradCast (M := ReducedCohomology K k0) _)
        (gradCast_trans (M := ReducedCohomology K k0) _ _ _)).trans ?_
      refine (gradCast_trans (M := ReducedCohomology K k0) _ _ _).trans ?_
      exact congrArg (gradCast (M := ReducedCohomology K k0) _)
        (congrArg ((reducedSSetMod2Cohomology K k0).actA I.1.sum n ⟨sqMonomial I.1, sqMonomial_mem_steenrodDeg I.1⟩) hu0)
    exact (congrArg (fun z => (ssetCohomologyEquiv K (n + d)).symm (reducedToAbs K k0 (n + d) z)) hstep1).trans
      ((hcast_mod2 (congrArg (n + ·) I.2.2) _).trans
        (congrArg (Mod2CapProduct.cohomologyCast K (congrArg (n + ·) I.2.2))
          ((reducedActA_sqMonomial K k0 I.1 n (emFundClassReduced n)).trans
            (congrArg (ssetSqList K I.1 n) (emFundClassReduced_toAbs n)))))
  have hbij : Function.Bijective (eTot ∘ emSteenrodLevelEval d n) := by
    have : (eTot ∘ emSteenrodLevelEval d n : steenrodDeg d → Mod2CapProduct.Cohomology K (n + d)) =
        serre_KZ2_stable_equiv n d hd := funext fun a => LinearMap.congr_fun hcomp a
    rw [this]; exact (serre_KZ2_stable_equiv n d hd).bijective
  exact (Function.Bijective.of_comp_iff' eTot.bijective _).mp hbij

/-- **Serre's Theorem for `emKanSpectrum (ZMod 2)`:** `a ↦ a • ι` is bijective in every degree `d`. -/
theorem emSteenrodEval_bijective (d : ℕ) : Function.Bijective (emSteenrodEval.toFun d) := by
  refine ⟨fun a₁ a₂ h => (emSteenrodLevelEval_bijective d (d + 1) (Nat.lt_succ_self d)).1
      (congrArg (fun c => c.1 (d + 1)) h), fun c => ?_⟩
  let eLvl : ∀ k : ℕ, steenrodDeg d ≃ₗ[ZMod 2]
      ReducedCohomology (simplicialEM (ZMod 2) (d + 1 + k)) (simplicialEMBase (ZMod 2) (d + 1 + k)) (d + (d + 1 + k)) :=
    fun k => LinearEquiv.ofBijective (emSteenrodLevelEval d (d + 1 + k))
      (emSteenrodLevelEval_bijective d (d + 1 + k) (by omega))
  let a : steenrodDeg d := (eLvl 0).symm (c.1 (d + 1))
  have hge : ∀ k : ℕ, (emSteenrodEval.toFun d a).1 (d + 1 + k) = c.1 (d + 1 + k) := fun k => by
    induction k with
    | zero => exact (eLvl 0).apply_symm_apply (c.1 (d + 1))
    | succ k ih =>
      let b : steenrodDeg d := (eLvl (k + 1)).symm (c.1 (d + 1 + (k + 1)))
      have hb : (emSteenrodEval.toFun d b).1 (d + 1 + k + 1) = c.1 (d + 1 + k + 1) :=
        (eLvl (k + 1)).apply_symm_apply (c.1 (d + 1 + (k + 1)))
      have heq_prev : (emSteenrodEval.toFun d b).1 (d + 1 + k) = (emSteenrodEval.toFun d a).1 (d + 1 + k) := by
        rw [← (emSteenrodEval.toFun d b).2 (d + 1 + k), hb, c.2 (d + 1 + k), ih]
      have hba : b = a := (eLvl k).injective heq_prev
      rw [← hba]; exact hb
  have hle : ∀ k : ℕ, k ≤ d + 1 → (emSteenrodEval.toFun d a).1 (d + 1 - k) = c.1 (d + 1 - k) := fun k => by
    induction k with
    | zero => intro _; simpa using hge 0
    | succ k ih =>
      intro hk
      have hsucc : d + 1 - (k + 1) + 1 = d + 1 - k := by omega
      have hprev := ih (by omega)
      rw [← (emSteenrodEval.toFun d a).2 (d + 1 - (k + 1)), ← c.2 (d + 1 - (k + 1))]
      have hcongr : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂),
          (emSteenrodEval.toFun d a).1 m₁ = c.1 m₁ →
          seqLoopCohStep (emKanSpectrum (ZMod 2)).space (emKanSpectrum (ZMod 2)).base
              (emKanSpectrum (ZMod 2)).structMap (emKanSpectrum (ZMod 2)).structMap_base d (d + 1 - (k + 1))
            ((emSteenrodEval.toFun d a).1 (d + 1 - (k + 1) + 1)) =
          seqLoopCohStep (emKanSpectrum (ZMod 2)).space (emKanSpectrum (ZMod 2)).base
              (emKanSpectrum (ZMod 2)).structMap (emKanSpectrum (ZMod 2)).structMap_base d (d + 1 - (k + 1))
            (c.1 (d + 1 - (k + 1) + 1)) := by
        intro m₁ m₂ hm hval
        exact congrArg _ (by
          have h1 : ∀ {r₁ r₂ : ℕ} (hr : r₁ = r₂) (u v : (kanSpectrumMod2Cohomology (emKanSpectrum (ZMod 2))).carrier d),
              u.1 r₂ = v.1 r₂ → u.1 r₁ = v.1 r₁ := by rintro _ _ rfl _ _ h; exact h
          exact h1 hsucc _ _ hprev)
      exact hcongr rfl (hge 0)
  refine ⟨a, Subtype.ext (funext fun n => ?_)⟩
  by_cases hn : d + 1 ≤ n
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn; exact hge k
  · have hlt : n ≤ d + 1 := by omega
    have hsub := hle (d + 1 - n) (by omega)
    have hnn : d + 1 - (d + 1 - n) = n := by omega
    have h1 : ∀ {r₁ r₂ : ℕ} (hr : r₁ = r₂) (u v : (kanSpectrumMod2Cohomology (emKanSpectrum (ZMod 2))).carrier d),
        u.1 r₁ = v.1 r₁ → u.1 r₂ = v.1 r₂ := by rintro _ _ rfl _ _ h; exact h
    exact h1 hnn _ _ hsub

/-! ### 4. Isomorphism `H^*(H𝔽₂; 𝔽₂) ≅ 𝒜` for `hF2KanSpectrum` and Sanity Check -/

private def hF2ToEM : KanSpectrumMap hF2KanSpectrum (emKanSpectrum (ZMod 2)) where
  level n := genEMSpaceProj (fun d => if d = 0 then 1 else 0) n 0 ⟨0, by decide⟩
  level_base _ := rfl
  comm n := by
    ext q x; apply Subtype.ext; apply Subtype.ext; funext φ; rfl

private def emToHF2 : KanSpectrumMap (emKanSpectrum (ZMod 2)) hF2KanSpectrum where
  level n := (genEMSpaceHomEquiv (simplicialEM (ZMod 2) n) (fun d => if d = 0 then 1 else 0) n).symm
    (fun d i => match d, i with
      | 0, _ => 𝟙 _
      | _ + 1, i => Fin.elim0 i)
  level_base n := funext fun d => funext fun i => match d, i with
    | 0, _ => rfl
    | _ + 1, i => Fin.elim0 i
  comm n := by
    ext q α; apply Subtype.ext; funext d i
    match d, i with
    | 0, _ => rfl
    | _ + 1, i => exact Fin.elim0 i

private lemma hF2ToEM_comp_emToHF2 :
    (kanSpectrumMod2CohomologyMap emToHF2).comp (kanSpectrumMod2CohomologyMap hF2ToEM) =
      AHom.id (kanSpectrumMod2Cohomology (emKanSpectrum (ZMod 2))) := by
  ext d c; apply Subtype.ext; funext n
  change reducedCohomologyMap (emToHF2.level n) _ (d + n) (reducedCohomologyMap (hF2ToEM.level n) _ (d + n) (c.1 n)) = c.1 n
  refine Submodule.Quotient.induction_on _ (c.1 n) fun _ => congrArg (reducedCohomologyMk _ _ (d + n)) (Subtype.ext rfl)

private lemma emToHF2_comp_hF2ToEM :
    (kanSpectrumMod2CohomologyMap hF2ToEM).comp (kanSpectrumMod2CohomologyMap emToHF2) =
      AHom.id (kanSpectrumMod2Cohomology hF2KanSpectrum) := by
  ext d c; apply Subtype.ext; funext n
  change reducedCohomologyMap (hF2ToEM.level n) _ (d + n) (reducedCohomologyMap (emToHF2.level n) _ (d + n) (c.1 n)) = c.1 n
  refine Submodule.Quotient.induction_on _ (c.1 n) fun α =>
    congrArg (reducedCohomologyMk _ _ (d + n)) (Subtype.ext (funext fun σ => congrArg α.1 (funext fun k => funext fun i => ?_)))
  match k, i with
  | 0, ⟨0, _⟩ => rfl
  | _ + 1, i => exact Fin.elim0 i

/-- Canonical `𝒜`-module isomorphism `𝒜 ⟶ H^*(H𝔽₂; 𝔽₂)` for `hF2KanSpectrum`. -/
def hF2SteenrodEval : AHom steenrodRegularModule (kanSpectrumMod2Cohomology hF2KanSpectrum) :=
  (kanSpectrumMod2CohomologyMap hF2ToEM).comp emSteenrodEval

/-- **Main Theorem (`H^*(H𝔽₂; 𝔽₂) ≅ 𝒜`):** `hF2SteenrodEval` is bijective in every degree `d`. -/
theorem hF2SteenrodEval_bijective (d : ℕ) : Function.Bijective (hF2SteenrodEval.toFun d) := by
  have h1 : Function.Bijective ((kanSpectrumMod2CohomologyMap hF2ToEM).toFun d) :=
    Function.bijective_iff_has_inverse.mpr ⟨(kanSpectrumMod2CohomologyMap emToHF2).toFun d,
      fun x => by
        have h := congrArg (fun f : AHom _ _ => f.toFun d x) hF2ToEM_comp_emToHF2; exact h,
      fun y => by
        have h := congrArg (fun f : AHom _ _ => f.toFun d y) emToHF2_comp_hF2ToEM; exact h⟩
  exact h1.comp (emSteenrodEval_bijective d)

/-- Two-sided inverse `𝒜`-module isomorphism `H^*(H𝔽₂; 𝔽₂) ⟶ 𝒜`. -/
def hF2SteenrodEvalInv : AHom (kanSpectrumMod2Cohomology hF2KanSpectrum) steenrodRegularModule :=
  aHomInvOfBijective hF2SteenrodEval hF2SteenrodEval_bijective

lemma hF2SteenrodEvalInv_comp : hF2SteenrodEvalInv.comp hF2SteenrodEval = AHom.id steenrodRegularModule :=
  aHomInvOfBijective_comp hF2SteenrodEval hF2SteenrodEval_bijective

lemma hF2SteenrodEval_comp_inv : hF2SteenrodEval.comp hF2SteenrodEvalInv = AHom.id (kanSpectrumMod2Cohomology hF2KanSpectrum) :=
  comp_aHomInvOfBijective hF2SteenrodEval hF2SteenrodEval_bijective

/-- Degree-`d` `𝔽₂`-linear isomorphism `𝒜_d ≃ₗ H^d(H𝔽₂; 𝔽₂)`. -/
def hF2CohomologyEquivSteenrod (d : ℕ) :
    steenrodDeg d ≃ₗ[ZMod 2] (kanSpectrumMod2Cohomology hF2KanSpectrum).carrier d :=
  LinearEquiv.ofBijective (hF2SteenrodEval.toFun d) (hF2SteenrodEval_bijective d)

/-- Concrete non-vacuous sanity check: exact dimensions of `H^d(H𝔽₂; 𝔽₂)` in degrees `0..6`. -/
theorem hF2SpectrumCohomology_sanity :
    Module.finrank (ZMod 2) ((kanSpectrumMod2Cohomology hF2KanSpectrum).carrier 0) = 1 ∧
    Module.finrank (ZMod 2) ((kanSpectrumMod2Cohomology hF2KanSpectrum).carrier 1) = 1 ∧
    Module.finrank (ZMod 2) ((kanSpectrumMod2Cohomology hF2KanSpectrum).carrier 2) = 1 ∧
    Module.finrank (ZMod 2) ((kanSpectrumMod2Cohomology hF2KanSpectrum).carrier 3) = 2 ∧
    Module.finrank (ZMod 2) ((kanSpectrumMod2Cohomology hF2KanSpectrum).carrier 4) = 2 ∧
    Module.finrank (ZMod 2) ((kanSpectrumMod2Cohomology hF2KanSpectrum).carrier 5) = 2 ∧
    Module.finrank (ZMod 2) ((kanSpectrumMod2Cohomology hF2KanSpectrum).carrier 6) = 3 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← (hF2CohomologyEquivSteenrod 0).finrank_eq]; exact finrank_steenrodDeg_zero
  · rw [← (hF2CohomologyEquivSteenrod 1).finrank_eq]; exact finrank_steenrodDeg_one
  · rw [← (hF2CohomologyEquivSteenrod 2).finrank_eq]; exact finrank_steenrodDeg_two
  · rw [← (hF2CohomologyEquivSteenrod 3).finrank_eq]; exact finrank_steenrodDeg_three
  · rw [← (hF2CohomologyEquivSteenrod 4).finrank_eq]; exact finrank_steenrodDeg_four
  · rw [← (hF2CohomologyEquivSteenrod 5).finrank_eq]; exact finrank_steenrodDeg_five
  · rw [← (hF2CohomologyEquivSteenrod 6).finrank_eq]; exact finrank_steenrodDeg_six

end SymmetryPhysics.Topology.GeometricBordism.HF2Cohomology
