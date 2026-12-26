/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.ReducedSSetCohomology
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodAModules

/-!
# Spectrum Mod-2 Cohomology as a Graded `𝒜`-Module

Builds left modules over the mod-2 Steenrod algebra `𝒜` (`GradedAModule`) from graded `𝔽₂`-linear
Steenrod square operations and applies this to sequential loop-prespectra:

1. `gradedAModuleOfSq`: turns any `ℕ`-graded `𝔽₂`-vector space equipped with linear operations
   `sqOp q k : M q →ₗ M (q + k)` satisfying `Sq⁰ = id` and all Adem relations into a genuine
   `GradedAModule`, with `gradedAModuleOfSq_actSq` identifying `actSq k q` with `sqOp q k`.
2. `gradedAModuleHomOfSq`: any degree-preserving `𝔽₂`-linear map commuting with all `sqOp`
   automatically induces an `AHom`.
3. `seqLoopMod2Cohomology`: for any sequential loop-prespectrum `(X_n, x₀ n, σ_n : X_n ⟶ Ω X_{n+1})`,
   defines the inverse-limit `GradedAModule` `d ↦ lim_n H̃^{d + n}(X_n, x₀ n; 𝔽₂)` along
   `σ_n^* ∘ loopCohomologyMap`. When `lim¹ = 0` (in particular, for every finite-type spectrum
   whose cohomology groups in each degree are finite), this inverse limit computes the genuine
   spectrum mod-2 cohomology `H^*(E; 𝔽₂)`. Topological spectra `E : Spectrum` connect via the
   singular Kan-spectrum functor `singSpectrum` in `SingSpectrumBridge.lean`.
4. `seqLoopMod2CohomologyMap`: contravariant `AHom` induced by a map of sequential loop-prespectra.
-/

noncomputable section

open CategoryTheory Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.SimplicialOrderFaces
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open SymmetryPhysics.Topology.GeometricBordism.KanLoop
open SymmetryPhysics.Topology.GeometricBordism.ReducedSSetCohomology
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.SpectrumCohomology

/-! ### 1. General Construction of a `GradedAModule` from Graded `Sq^k` Operations -/

private lemma directSum_of_gradCast {M : ℕ → Type} [∀ t, AddCommGroup (M t)]
    [∀ t, Module (ZMod 2) (M t)] {t₁ t₂ : ℕ} (h : t₁ = t₂) (x : M t₁) :
    DirectSum.of M t₂ (gradCast h x) = DirectSum.of M t₁ x := by
  subst h; rfl

private def totSq {M : ℕ → Type} [∀ t, AddCommGroup (M t)] [∀ t, Module (ZMod 2) (M t)]
    (sqOp : ∀ q k, M q →ₗ[ZMod 2] M (q + k)) (k : ℕ) : Module.End (ZMod 2) (DirectSum ℕ M) :=
  DirectSum.toModule (ZMod 2) ℕ (DirectSum ℕ M) fun q =>
    (DirectSum.lof (ZMod 2) ℕ M (q + k)).comp (sqOp q k)

private lemma totSq_of {M : ℕ → Type} [∀ t, AddCommGroup (M t)] [∀ t, Module (ZMod 2) (M t)]
    (sqOp : ∀ q k, M q →ₗ[ZMod 2] M (q + k)) (k q : ℕ) (x : M q) :
    totSq sqOp k (DirectSum.of M q x) = DirectSum.of M (q + k) (sqOp q k x) := by
  change DirectSum.toModule (ZMod 2) ℕ (DirectSum ℕ M)
    (fun q => (DirectSum.lof (ZMod 2) ℕ M (q + k)).comp (sqOp q k)) (DirectSum.lof (ZMod 2) ℕ M q x) = _
  rw [DirectSum.toModule_lof]; rfl

private def sqActionHom {M : ℕ → Type} [∀ t, AddCommGroup (M t)] [∀ t, Module (ZMod 2) (M t)]
    (sqOp : ∀ q k, M q →ₗ[ZMod 2] M (q + k))
    (h0 : ∀ q x, sqOp q 0 x = x)
    (hadem : ∀ q a b, 0 < a → a < 2 * b → ∀ x : M q,
      sqOp (q + b) a (sqOp q b x) =
        ∑ c : Fin (a / 2 + 1),
          (Nat.choose (b - c.1 - 1) (a - 2 * c.1) : ZMod 2) •
            gradCast (by omega : (q + c.1) + (a + b - c.1) = (q + b) + a)
              (sqOp (q + c.1) (a + b - c.1) (sqOp q c.1 x))) :
    SteenrodAlgebra →ₐ[ZMod 2] Module.End (ZMod 2) (DirectSum ℕ M) :=
  steenrodLift (totSq sqOp)
    (DirectSum.linearMap_ext (ZMod 2) fun q => LinearMap.ext fun x => by
      change totSq sqOp 0 (DirectSum.of M q x) = DirectSum.of M q x
      rw [totSq_of, h0]; rfl)
    (fun a b ha hab => DirectSum.linearMap_ext (ZMod 2) fun q => LinearMap.ext fun x => by
      change totSq sqOp a (totSq sqOp b (DirectSum.of M q x)) =
        (∑ c ∈ Finset.range (a / 2 + 1),
          (Nat.choose (b - c - 1) (a - 2 * c) : ZMod 2) • (totSq sqOp (a + b - c) * totSq sqOp c))
          (DirectSum.of M q x)
      rw [totSq_of, totSq_of, hadem q a b ha hab x, LinearMap.sum_apply,
        ← DirectSum.lof_eq_of (ZMod 2), map_sum, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [LinearMap.smul_apply, Module.End.mul_apply, totSq_of, totSq_of,
        map_smul, DirectSum.lof_eq_of, directSum_of_gradCast])

private lemma sqActionHom_sqGen {M : ℕ → Type} [∀ t, AddCommGroup (M t)] [∀ t, Module (ZMod 2) (M t)]
    (sqOp : ∀ q k, M q →ₗ[ZMod 2] M (q + k)) (h0) (hadem) (k : ℕ) :
    sqActionHom sqOp h0 hadem (sqGen k) = totSq sqOp k :=
  steenrodLift_sqGen _ _ _ k

private lemma sqActionHom_deg {M : ℕ → Type} [∀ t, AddCommGroup (M t)] [∀ t, Module (ZMod 2) (M t)]
    (sqOp : ∀ q k, M q →ₗ[ZMod 2] M (q + k)) (h0) (hadem) :
    ∀ p q (a : SteenrodAlgebra), a ∈ steenrodDeg p → ∀ (x : M q) (d : ℕ),
      d ≠ q + p → (sqActionHom sqOp h0 hadem a (DirectSum.of M q x)) d = 0 := by
  intro p q a ha
  induction ha using Submodule.span_induction generalizing q with
  | mem u hu =>
    rcases hu with ⟨I, rfl, rfl⟩
    induction I generalizing q with
    | nil =>
      intro x d hd; simp only [List.sum_nil, add_zero] at hd
      change (sqActionHom sqOp h0 hadem 1 (DirectSum.of M q x)) d = 0
      rw [map_one, Module.End.one_apply, DirectSum.of_eq_of_ne q d x hd]
    | cons k rest ih =>
      intro x d hd
      change (sqActionHom sqOp h0 hadem (sqGen k * sqMonomial rest) (DirectSum.of M q x)) d = 0
      rw [map_mul, Module.End.mul_apply, sqActionHom_sqGen]
      have hrest : sqActionHom sqOp h0 hadem (sqMonomial rest) (DirectSum.of M q x) =
          DirectSum.of M (q + rest.sum) ((sqActionHom sqOp h0 hadem (sqMonomial rest) (DirectSum.of M q x)) (q + rest.sum)) := by
        ext j; by_cases hj : j = q + rest.sum
        · subst hj; simp [DirectSum.of_eq_same]
        · rw [DirectSum.of_eq_of_ne (q + rest.sum) j _ hj]; exact ih q x j hj
      rw [hrest, totSq_of, DirectSum.of_eq_of_ne (q + rest.sum + k) d _ (by simp [List.sum_cons] at hd; omega)]
  | zero => intro x d _; simp
  | add u v _ _ ihu ihv =>
    intro x d hd; rw [map_add, LinearMap.add_apply, DirectSum.add_apply, ihu q x d hd, ihv q x d hd, add_zero]
  | smul r u _ ihu =>
    intro x d hd; rw [map_smul, LinearMap.smul_apply, DirectSum.smul_apply, ihu q x d hd, smul_zero]

private lemma sqActionHom_conc {M : ℕ → Type} [∀ t, AddCommGroup (M t)] [∀ t, Module (ZMod 2) (M t)]
    (sqOp : ∀ q k, M q →ₗ[ZMod 2] M (q + k)) (h0) (hadem) (p q : ℕ) (a : steenrodDeg p) (x : M q) :
    sqActionHom sqOp h0 hadem a.1 (DirectSum.of M q x) =
      DirectSum.of M (q + p) ((sqActionHom sqOp h0 hadem a.1 (DirectSum.of M q x)) (q + p)) := by
  ext d; by_cases hd : d = q + p
  · subst hd; simp [DirectSum.of_eq_same]
  · rw [DirectSum.of_eq_of_ne (q + p) d _ hd]; exact sqActionHom_deg sqOp h0 hadem p q a.1 a.2 x d hd

private lemma directSum_of_eq_rec {M : ℕ → Type} [∀ t, AddCommGroup (M t)]
    {m₁ m₂ : ℕ} (h : m₁ = m₂) (y : M m₁) : (DirectSum.of M m₁ y) m₂ = h ▸ y := by
  subst h; exact DirectSum.of_eq_same m₁ y

private lemma sqActionHom_mul_deg {M : ℕ → Type} [∀ t, AddCommGroup (M t)] [∀ t, Module (ZMod 2) (M t)]
    (sqOp : ∀ q k, M q →ₗ[ZMod 2] M (q + k)) (h0) (hadem)
    (p₁ p₂ q : ℕ) (a : steenrodDeg p₁) (b : steenrodDeg p₂) (x : M q) :
    (sqActionHom sqOp h0 hadem (a.1 * b.1) (DirectSum.of M q x)) (q + (p₁ + p₂)) =
      (show q + p₂ + p₁ = q + (p₁ + p₂) by omega) ▸
        (sqActionHom sqOp h0 hadem a.1
          (DirectSum.of M (q + p₂) ((sqActionHom sqOp h0 hadem b.1 (DirectSum.of M q x)) (q + p₂))))
          (q + p₂ + p₁) := by
  conv_lhs =>
    rw [map_mul, Module.End.mul_apply, sqActionHom_conc sqOp h0 hadem p₂ q b x,
      sqActionHom_conc sqOp h0 hadem p₁ (q + p₂) a _]
  exact directSum_of_eq_rec (M := M) (show q + p₂ + p₁ = q + (p₁ + p₂) by omega) _

/-- Build a `GradedAModule` from graded `𝔽₂`-linear operations `sqOp` satisfying `Sq⁰ = id`
and all Adem relations. -/
def gradedAModuleOfSq (M : ℕ → Type) [∀ t, AddCommGroup (M t)] [∀ t, Module (ZMod 2) (M t)]
    (sqOp : ∀ q k, M q →ₗ[ZMod 2] M (q + k))
    (h0 : ∀ q x, sqOp q 0 x = x)
    (hadem : ∀ q a b, 0 < a → a < 2 * b → ∀ x : M q,
      sqOp (q + b) a (sqOp q b x) =
        ∑ c : Fin (a / 2 + 1),
          (Nat.choose (b - c.1 - 1) (a - 2 * c.1) : ZMod 2) •
            gradCast (by omega : (q + c.1) + (a + b - c.1) = (q + b) + a)
              (sqOp (q + c.1) (a + b - c.1) (sqOp q c.1 x))) : GradedAModule where
  carrier := M
  addCommGroup := inferInstance
  module := inferInstance
  actA p q :=
    { toFun := fun a =>
        { toFun := fun x => (sqActionHom sqOp h0 hadem a.1 (DirectSum.of M q x)) (q + p)
          map_add' := fun x y => by rw [map_add, map_add, DirectSum.add_apply]
          map_smul' := fun r x => by
            rw [RingHom.id_apply, ← DirectSum.lof_eq_of (ZMod 2), map_smul, map_smul,
              DirectSum.smul_apply, DirectSum.lof_eq_of] }
      map_add' := fun a b => LinearMap.ext fun x => by
        change (sqActionHom sqOp h0 hadem (a.1 + b.1) (DirectSum.of M q x)) (q + p) = _
        rw [map_add, LinearMap.add_apply, DirectSum.add_apply]; rfl
      map_smul' := fun r a => LinearMap.ext fun x => by
        change (sqActionHom sqOp h0 hadem (r • a.1) (DirectSum.of M q x)) (q + p) = _
        rw [map_smul, LinearMap.smul_apply, DirectSum.smul_apply]; rfl }
  actA_one q x := by
    change (sqActionHom sqOp h0 hadem 1 (DirectSum.of M q x)) (q + 0) = x
    rw [map_one, Module.End.one_apply]
    exact DirectSum.of_eq_same q x
  actA_mul p₁ p₂ q a b x := sqActionHom_mul_deg sqOp h0 hadem p₁ p₂ q a b x

lemma gradedAModuleOfSq_actSq (M : ℕ → Type) [∀ t, AddCommGroup (M t)] [∀ t, Module (ZMod 2) (M t)]
    (sqOp : ∀ q k, M q →ₗ[ZMod 2] M (q + k)) (h0) (hadem) (k q : ℕ) (x : M q) :
    (gradedAModuleOfSq M sqOp h0 hadem).actSq k q x = sqOp q k x := by
  change (sqActionHom sqOp h0 hadem (sqGen k) (DirectSum.of M q x)) (q + k) = sqOp q k x
  rw [sqActionHom_sqGen, totSq_of, DirectSum.of_eq_same]

/-- Any degree-preserving `𝔽₂`-linear map between `gradedAModuleOfSq` modules commuting with all
`Sq^k` is an `AHom`. -/
def gradedAModuleHomOfSq {M N : ℕ → Type}
    [∀ t, AddCommGroup (M t)] [∀ t, Module (ZMod 2) (M t)]
    [∀ t, AddCommGroup (N t)] [∀ t, Module (ZMod 2) (N t)]
    {sqM : ∀ q k, M q →ₗ[ZMod 2] M (q + k)} {hM0} {hMAdem}
    {sqN : ∀ q k, N q →ₗ[ZMod 2] N (q + k)} {hN0} {hNAdem}
    (f : ∀ t, M t →ₗ[ZMod 2] N t)
    (hf : ∀ q k (x : M q), f (q + k) (sqM q k x) = sqN q k (f q x)) :
    AHom (gradedAModuleOfSq M sqM hM0 hMAdem) (gradedAModuleOfSq N sqN hN0 hNAdem) where
  toFun := f
  map_actA p q a x := by
    let F : DirectSum ℕ M →ₗ[ZMod 2] DirectSum ℕ N :=
      DirectSum.toModule (ZMod 2) ℕ (DirectSum ℕ N) fun t => (DirectSum.lof (ZMod 2) ℕ N t).comp (f t)
    have hF_of : ∀ t (y : M t), F (DirectSum.of M t y) = DirectSum.of N t (f t y) := fun t y => by
      change DirectSum.toModule (ZMod 2) ℕ (DirectSum ℕ N) _ (DirectSum.lof (ZMod 2) ℕ M t y) = _
      rw [DirectSum.toModule_lof]; rfl
    have hcomm : ∀ (r : ℕ) (u : SteenrodAlgebra), u ∈ steenrodDeg r → ∀ (y : DirectSum ℕ M),
        F (sqActionHom sqM hM0 hMAdem u y) = sqActionHom sqN hN0 hNAdem u (F y) := by
      intro r u hu
      induction hu using Submodule.span_induction with
      | mem v hv =>
        rcases hv with ⟨I, rfl, rfl⟩
        induction I with
        | nil => intro y; change F (sqActionHom sqM hM0 hMAdem 1 y) = _; simp
        | cons k rest ih =>
          intro y
          change F (sqActionHom sqM hM0 hMAdem (sqGen k * sqMonomial rest) y) =
            sqActionHom sqN hN0 hNAdem (sqGen k * sqMonomial rest) (F y)
          rw [map_mul, Module.End.mul_apply, map_mul, Module.End.mul_apply, ← ih y]
          refine DirectSum.induction_on (sqActionHom sqM hM0 hMAdem (sqMonomial rest) y)
            (by simp) (fun t z => ?_) (fun y₁ y₂ h1 h2 => by
              rw [map_add, map_add, map_add, map_add, h1, h2])
          rw [sqActionHom_sqGen, sqActionHom_sqGen, hF_of, totSq_of, totSq_of, hF_of, hf]
      | zero => intro y; simp
      | add u v _ _ hu hv => intro y; rw [map_add, LinearMap.add_apply, map_add, hu, hv, map_add, LinearMap.add_apply]
      | smul c u _ hu => intro y; rw [map_smul, LinearMap.smul_apply, map_smul, hu, map_smul, LinearMap.smul_apply]
    let x' : M q := x
    have h1 := congrArg (fun z : DirectSum ℕ N => z (q + p)) (hcomm p a.1 a.2 (DirectSum.of M q x'))
    rw [sqActionHom_conc sqM hM0 hMAdem p q a x', hF_of, DirectSum.of_eq_same, hF_of] at h1
    exact h1

/-! ### 2. Reduced Mod-2 Cohomology `GradedAModule` of a Pointed Simplicial Set -/

/-- The reduced mod-2 cohomology `H̃^*(X, x₀; 𝔽₂)` of any pointed simplicial set as a `GradedAModule`. -/
def reducedSSetMod2Cohomology (X : SSet.{0}) (x₀ : X _⦋0⦌) : GradedAModule :=
  gradedAModuleOfSq (ReducedCohomology X x₀) (reducedSq X x₀)
    (reducedSq_zero X x₀) (reducedSq_adem_relation X x₀)

/-! ### 3. Inverse-Limit Mod-2 Cohomology `GradedAModule` of a Sequential Loop System -/

/-- Compatibility transition map `H̃^{d + (n + 1)}(X (n + 1)) →ₗ H̃^{d + n}(X n)` along
`σ n : X n ⟶ Ω(X (n + 1))`. -/
def seqLoopCohStep (X : ℕ → SSet.{0}) (x₀ : ∀ n, (X n) _⦋0⦌)
    (σ : ∀ n, X n ⟶ kanLoopSpace (X (n + 1)) (x₀ (n + 1)))
    (hσ : ∀ n, (σ n).app (op ⦋0⦌) (x₀ n) = kanLoopBase (X (n + 1)) (x₀ (n + 1)))
    (d n : ℕ) :
    ReducedCohomology (X (n + 1)) (x₀ (n + 1)) (d + (n + 1)) →ₗ[ZMod 2]
      ReducedCohomology (X n) (x₀ n) (d + n) :=
  (reducedCohomologyMap (σ n) (hσ n) (d + n)).comp
    ((loopCohomologyMap (X (n + 1)) (x₀ (n + 1)) (d + n)).comp
      (gradCast (M := ReducedCohomology (X (n + 1)) (x₀ (n + 1))) (by omega)).toLinearMap)

/-- Degree-`d` inverse-limit mod-2 cohomology `lim_n H̃^{d + n}(X n, x₀ n; 𝔽₂)`. -/
def seqLoopCohCarrier (X : ℕ → SSet.{0}) (x₀ : ∀ n, (X n) _⦋0⦌)
    (σ : ∀ n, X n ⟶ kanLoopSpace (X (n + 1)) (x₀ (n + 1)))
    (hσ : ∀ n, (σ n).app (op ⦋0⦌) (x₀ n) = kanLoopBase (X (n + 1)) (x₀ (n + 1)))
    (d : ℕ) : Submodule (ZMod 2) (∀ n : ℕ, ReducedCohomology (X n) (x₀ n) (d + n)) where
  carrier := { c | ∀ n, seqLoopCohStep X x₀ σ hσ d n (c (n + 1)) = c n }
  zero_mem' _ := map_zero _
  add_mem' ha hb n := by simp [map_add, ha n, hb n]
  smul_mem' _ _ ha n := by simp [map_smul, ha n]

instance seqLoopCohAddCommGroup (X : ℕ → SSet.{0}) (x₀ : ∀ n, (X n) _⦋0⦌)
    (σ : ∀ n, X n ⟶ kanLoopSpace (X (n + 1)) (x₀ (n + 1)))
    (hσ : ∀ n, (σ n).app (op ⦋0⦌) (x₀ n) = kanLoopBase (X (n + 1)) (x₀ (n + 1))) (d : ℕ) :
    AddCommGroup (seqLoopCohCarrier X x₀ σ hσ d) :=
  @Submodule.addCommGroup (ZMod 2) (∀ n : ℕ, ReducedCohomology (X n) (x₀ n) (d + n)) _ _ _
    (seqLoopCohCarrier X x₀ σ hσ d)

/-- Levelwise Steenrod square `Sq^k` on the inverse-limit cohomology `seqLoopCohCarrier`. -/
def seqLoopSq (X : ℕ → SSet.{0}) (x₀ : ∀ n, (X n) _⦋0⦌)
    (σ : ∀ n, X n ⟶ kanLoopSpace (X (n + 1)) (x₀ (n + 1)))
    (hσ : ∀ n, (σ n).app (op ⦋0⦌) (x₀ n) = kanLoopBase (X (n + 1)) (x₀ (n + 1)))
    (d k : ℕ) :
    seqLoopCohCarrier X x₀ σ hσ d →ₗ[ZMod 2] seqLoopCohCarrier X x₀ σ hσ (d + k) where
  toFun c :=
    ⟨fun n => gradCast (M := ReducedCohomology (X n) (x₀ n)) (by omega)
        (reducedSq (X n) (x₀ n) (d + n) k (c.1 n)),
     fun n => by
      change reducedCohomologyMap (σ n) (hσ n) ((d + k) + n)
        (loopCohomologyMap (X (n + 1)) (x₀ (n + 1)) ((d + k) + n)
          (gradCast (M := ReducedCohomology (X (n + 1)) (x₀ (n + 1))) (by omega)
            (gradCast (M := ReducedCohomology (X (n + 1)) (x₀ (n + 1))) (by omega)
              (reducedSq (X (n + 1)) (x₀ (n + 1)) (d + (n + 1)) k (c.1 (n + 1)))))) = _
      rw [gradCast_trans]
      have hcast_sq : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (y : ReducedCohomology (X (n + 1)) (x₀ (n + 1)) m₁),
          gradCast (M := ReducedCohomology (X (n + 1)) (x₀ (n + 1))) (congrArg (· + k) h)
            (reducedSq (X (n + 1)) (x₀ (n + 1)) m₁ k y) =
          reducedSq (X (n + 1)) (x₀ (n + 1)) m₂ k (gradCast (M := ReducedCohomology (X (n + 1)) (x₀ (n + 1))) h y) := by
        rintro _ _ rfl _; rfl
      have hcomm : loopCohomologyMap (X (n + 1)) (x₀ (n + 1)) ((d + k) + n)
            (gradCast (M := ReducedCohomology (X (n + 1)) (x₀ (n + 1))) (by omega)
              (reducedSq (X (n + 1)) (x₀ (n + 1)) (d + (n + 1)) k (c.1 (n + 1)))) =
          gradCast (M := ReducedCohomology (kanLoopSpace (X (n + 1)) (x₀ (n + 1)))
              (kanLoopBase (X (n + 1)) (x₀ (n + 1)))) (by omega)
            (reducedSq _ _ (d + n) k
              (loopCohomologyMap (X (n + 1)) (x₀ (n + 1)) (d + n)
                (gradCast (M := ReducedCohomology (X (n + 1)) (x₀ (n + 1))) (by omega) (c.1 (n + 1))))) := by
        rw [← loopCohomologyMap_sq]
        have hlc : ∀ {a b : ℕ} (h : a = b) (z : ReducedCohomology (X (n + 1)) (x₀ (n + 1)) (a + 1)),
            gradCast (M := ReducedCohomology (kanLoopSpace (X (n + 1)) (x₀ (n + 1)))
              (kanLoopBase (X (n + 1)) (x₀ (n + 1)))) h (loopCohomologyMap (X (n + 1)) (x₀ (n + 1)) a z) =
            loopCohomologyMap (X (n + 1)) (x₀ (n + 1)) b
              (gradCast (M := ReducedCohomology (X (n + 1)) (x₀ (n + 1))) (congrArg (· + 1) h) z) := by
          rintro _ _ rfl _; rfl
        rw [hlc, gradCast_trans, ← hcast_sq (show d + (n + 1) = (d + n) + 1 by omega), gradCast_trans]
      rw [hcomm]
      have hmap_cast : ∀ {a b : ℕ} (h : a = b)
          (z : ReducedCohomology (kanLoopSpace (X (n + 1)) (x₀ (n + 1))) (kanLoopBase (X (n + 1)) (x₀ (n + 1))) a),
          reducedCohomologyMap (σ n) (hσ n) b (gradCast h z) =
            gradCast h (reducedCohomologyMap (σ n) (hσ n) a z) := by rintro _ _ rfl _; rfl
      rw [hmap_cast, reducedCohomologyMap_sq]; exact congrArg _ (congrArg _ (c.2 n))⟩
  map_add' _ _ := Subtype.ext (funext fun _ => by simp [map_add])
  map_smul' _ _ := Subtype.ext (funext fun _ => by simp [map_smul])

/-- **Spectrum Mod-2 Cohomology `GradedAModule`:** for any sequential loop-prespectrum
`(X, x₀, σ)`, `d ↦ lim_n H̃^{d + n}(X_n, x₀ n; 𝔽₂)` carries a genuine left `𝒜`-module structure.
When `lim¹ = 0` (in particular, for every finite-type spectrum whose cohomology groups in each
degree are finite), this inverse limit computes the genuine spectrum mod-2 cohomology `H^*(E; 𝔽₂)`.
Topological spectra `E : Spectrum` connect via `singSpectrum` in `SingSpectrumBridge.lean`. -/
def seqLoopMod2Cohomology (X : ℕ → SSet.{0}) (x₀ : ∀ n, (X n) _⦋0⦌)
    (σ : ∀ n, X n ⟶ kanLoopSpace (X (n + 1)) (x₀ (n + 1)))
    (hσ : ∀ n, (σ n).app (op ⦋0⦌) (x₀ n) = kanLoopBase (X (n + 1)) (x₀ (n + 1))) :
    GradedAModule :=
  gradedAModuleOfSq (fun d => seqLoopCohCarrier X x₀ σ hσ d) (seqLoopSq X x₀ σ hσ)
    (fun d c => Subtype.ext (funext fun n => by
      change gradCast (by omega) (reducedSq (X n) (x₀ n) (d + n) 0 (c.1 n)) = c.1 n
      rw [reducedSq_zero]; rfl))
    (fun d a b ha hab c => Subtype.ext (funext fun n => by
      have hsq_cast : ∀ {m₁ m₂ : ℕ} (k : ℕ) (h : m₁ = m₂) (y : ReducedCohomology (X n) (x₀ n) m₁),
          reducedSq (X n) (x₀ n) m₂ k (gradCast h y) =
            gradCast (congrArg (· + k) h) (reducedSq (X n) (x₀ n) m₁ k y) := by rintro _ _ _ rfl _; rfl
      have hcast_carrier : ∀ {d₁ d₂ : ℕ} (h : d₁ = d₂) (y : seqLoopCohCarrier X x₀ σ hσ d₁),
          (gradCast (M := fun d => seqLoopCohCarrier X x₀ σ hσ d) h y).1 n =
            gradCast (M := ReducedCohomology (X n) (x₀ n)) (congrArg (· + n) h) (y.1 n) := by
        rintro _ _ rfl _; rfl
      let evalAt : seqLoopCohCarrier X x₀ σ hσ ((d + b) + a) →ₗ[ZMod 2]
          ReducedCohomology (X n) (x₀ n) (((d + b) + a) + n) :=
        { toFun := fun y => y.1 n, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      change gradCast _ (reducedSq (X n) (x₀ n) ((d + b) + n) a (gradCast _ (reducedSq (X n) (x₀ n) (d + n) b (c.1 n)))) =
        evalAt (∑ r : Fin (a / 2 + 1), _)
      rw [hsq_cast, gradCast_trans, reducedSq_adem_relation (X n) (x₀ n) (d + n) a b ha hab (c.1 n),
        map_sum, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [map_smul]
      change _ = (Nat.choose (b - r.1 - 1) (a - 2 * r.1) : ZMod 2) •
        (gradCast (M := fun d => seqLoopCohCarrier X x₀ σ hσ d) _ _).1 n
      rw [hcast_carrier]
      change _ = (Nat.choose (b - r.1 - 1) (a - 2 * r.1) : ZMod 2) •
        gradCast _ (gradCast _ (reducedSq (X n) (x₀ n) ((d + r.1) + n) (a + b - r.1)
          (gradCast _ (reducedSq (X n) (x₀ n) (d + n) r.1 (c.1 n)))))
      rw [hsq_cast, gradCast_trans, gradCast_trans, gradCast_trans]))

/-- Contravariant `AHom` induced by a map of sequential loop-prespectra. -/
def seqLoopMod2CohomologyMap
    {X Y : ℕ → SSet.{0}} {x₀ : ∀ n, (X n) _⦋0⦌} {y₀ : ∀ n, (Y n) _⦋0⦌}
    {σX : ∀ n, X n ⟶ kanLoopSpace (X (n + 1)) (x₀ (n + 1))}
    {hσX : ∀ n, (σX n).app (op ⦋0⦌) (x₀ n) = kanLoopBase (X (n + 1)) (x₀ (n + 1))}
    {σY : ∀ n, Y n ⟶ kanLoopSpace (Y (n + 1)) (y₀ (n + 1))}
    {hσY : ∀ n, (σY n).app (op ⦋0⦌) (y₀ n) = kanLoopBase (Y (n + 1)) (y₀ (n + 1))}
    (f : ∀ n, X n ⟶ Y n) (hf : ∀ n, (f n).app (op ⦋0⦌) (x₀ n) = y₀ n)
    (hcomm : ∀ n, σX n ≫ kanLoopMap (f (n + 1)) (hf (n + 1)) = f n ≫ σY n) :
    AHom (seqLoopMod2Cohomology Y y₀ σY hσY) (seqLoopMod2Cohomology X x₀ σX hσX) :=
  gradedAModuleHomOfSq
    (M := fun d => seqLoopCohCarrier Y y₀ σY hσY d)
    (N := fun d => seqLoopCohCarrier X x₀ σX hσX d)
    (fun d =>
      { toFun := fun (c : seqLoopCohCarrier Y y₀ σY hσY d) =>
          ⟨fun n => reducedCohomologyMap (f n) (hf n) (d + n) (c.1 n), fun n => by
            have hstep : reducedCohomologyMap (f n) (hf n) (d + n)
                (seqLoopCohStep Y y₀ σY hσY d n (c.1 (n + 1))) =
                seqLoopCohStep X x₀ σX hσX d n (reducedCohomologyMap (f (n + 1)) (hf (n + 1)) (d + (n + 1)) (c.1 (n + 1))) := by
              have hcomp_map : ∀ {A B C : SSet.{0}} (g₁ : A ⟶ B) (g₂ : B ⟶ C) {a₀ b₀ c₀}
                  (hg₁ : g₁.app (op ⦋0⦌) a₀ = b₀) (hg₂ : g₂.app (op ⦋0⦌) b₀ = c₀) (m : ℕ)
                  (z : ReducedCohomology C c₀ m),
                  reducedCohomologyMap g₁ hg₁ m (reducedCohomologyMap g₂ hg₂ m z) =
                    reducedCohomologyMap (g₁ ≫ g₂) (by change g₂.app _ (g₁.app _ a₀) = _; rw [hg₁, hg₂]) m z := by
                intro A B C g₁ g₂ a₀ b₀ c₀ hg₁ hg₂ m z
                exact Submodule.Quotient.induction_on _ z fun _ => rfl
              have hloop_nat : ∀ (m : ℕ) (z : ReducedCohomology (Y (n + 1)) (y₀ (n + 1)) (m + 1)),
                  reducedCohomologyMap (kanLoopMap (f (n + 1)) (hf (n + 1)))
                    (by apply Subtype.ext; exact map_constSimplex (f (n + 1)) (hf (n + 1)) 1) m
                    (loopCohomologyMap (Y (n + 1)) (y₀ (n + 1)) m z) =
                  loopCohomologyMap (X (n + 1)) (x₀ (n + 1)) m
                    (reducedCohomologyMap (f (n + 1)) (hf (n + 1)) (m + 1) z) :=
                fun m z => Submodule.Quotient.induction_on _ z fun _ => rfl
              have hcast_map : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (z : ReducedCohomology (Y (n + 1)) (y₀ (n + 1)) m₁),
                  gradCast (M := ReducedCohomology (X (n + 1)) (x₀ (n + 1))) h
                    (reducedCohomologyMap (f (n + 1)) (hf (n + 1)) m₁ z) =
                  reducedCohomologyMap (f (n + 1)) (hf (n + 1)) m₂
                    (gradCast (M := ReducedCohomology (Y (n + 1)) (y₀ (n + 1))) h z) := by
                rintro _ _ rfl _; rfl
              change reducedCohomologyMap (f n) (hf n) (d + n)
                  (reducedCohomologyMap (σY n) (hσY n) (d + n)
                    (loopCohomologyMap (Y (n + 1)) (y₀ (n + 1)) (d + n) (gradCast (by omega) (c.1 (n + 1))))) =
                reducedCohomologyMap (σX n) (hσX n) (d + n)
                  (loopCohomologyMap (X (n + 1)) (x₀ (n + 1)) (d + n)
                    (gradCast (by omega) (reducedCohomologyMap (f (n + 1)) (hf (n + 1)) (d + (n + 1)) (c.1 (n + 1)))))
              rw [hcast_map, ← hloop_nat]
              refine (hcomp_map (f n) (σY n) (hf n) (hσY n) (d + n) _).trans ?_
              refine Eq.trans ?_ (hcomp_map (σX n) (kanLoopMap (f (n + 1)) (hf (n + 1))) (hσX n)
                (by apply Subtype.ext; exact map_constSimplex (f (n + 1)) (hf (n + 1)) 1) (d + n) _).symm
              have heq_f : ∀ {g₁ g₂ : X n ⟶ kanLoopSpace (Y (n + 1)) (y₀ (n + 1))} (hg : g₁ = g₂)
                  {hg₁ : g₁.app (op ⦋0⦌) (x₀ n) = kanLoopBase (Y (n + 1)) (y₀ (n + 1))}
                  {hg₂ : g₂.app (op ⦋0⦌) (x₀ n) = kanLoopBase (Y (n + 1)) (y₀ (n + 1))}
                  (z : ReducedCohomology (kanLoopSpace (Y (n + 1)) (y₀ (n + 1))) (kanLoopBase (Y (n + 1)) (y₀ (n + 1))) (d + n)),
                  reducedCohomologyMap g₁ hg₁ (d + n) z = reducedCohomologyMap g₂ hg₂ (d + n) z := by
                rintro _ _ rfl _ _ _; rfl
              exact heq_f (hcomm n).symm _
            rw [← hstep, c.2 n]⟩
        map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _)
        map_smul' := fun r c => Subtype.ext (funext fun n => map_smul (reducedCohomologyMap (f n) (hf n) (d + n)) r (c.1 n)) })
    (fun d k c => Subtype.ext (funext fun n => by
      have hcast_map : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (z : ReducedCohomology (Y n) (y₀ n) m₁),
          reducedCohomologyMap (f n) (hf n) m₂ (gradCast (M := ReducedCohomology (Y n) (y₀ n)) h z) =
            gradCast (M := ReducedCohomology (X n) (x₀ n)) h (reducedCohomologyMap (f n) (hf n) m₁ z) := by
        rintro _ _ rfl _; rfl
      change reducedCohomologyMap (f n) (hf n) ((d + k) + n)
          (gradCast (M := ReducedCohomology (Y n) (y₀ n)) (by omega) (reducedSq (Y n) (y₀ n) (d + n) k (c.1 n))) =
        gradCast (M := ReducedCohomology (X n) (x₀ n)) (by omega)
          (reducedSq (X n) (x₀ n) (d + n) k (reducedCohomologyMap (f n) (hf n) (d + n) (c.1 n)))
      rw [hcast_map, reducedCohomologyMap_sq]))

/-- Non-vacuous sanity check: `reducedSSetMod2Cohomology (K(𝔽₂, 1))` has a nonzero degree-`1` class
fixed by `actSq 0` whose loop cohomology suspension in `H̃⁰(Ω K(𝔽₂, 1), *; 𝔽₂)` is nonzero. -/
theorem spectrumCohomology_sanity :
    ∃ x : (reducedSSetMod2Cohomology (simplicialEM (ZMod 2) 1) (simplicialEMBase (ZMod 2) 1)).carrier 1,
      (reducedSSetMod2Cohomology (simplicialEM (ZMod 2) 1) (simplicialEMBase (ZMod 2) 1)).actSq 0 1 x = x ∧
      loopCohomologyMap (simplicialEM (ZMod 2) 1) (simplicialEMBase (ZMod 2) 1) 0 x ≠ 0 := by
  let K1 := simplicialEM (ZMod 2) 1; let k0 := simplicialEMBase (ZMod 2) 1
  let ι1 : SimplicialOrderFaces.Cochain (ofSSet K1) 1 :=
    (simplicialEMHomEquivCocycles (ZMod 2) K1 1 (𝟙 K1)).1
  have hι1_coc : ι1 ∈ SimplicialOrderFaces.Cocycle (ofSSet K1) 1 := by
    have hc := (simplicialEMHomEquivCocycles (ZMod 2) K1 1 (𝟙 K1)).2
    funext σ; simpa [SimplicialEM.coboundary_apply, Mod2CapProduct.zmod2_neg_eq] using congrFun hc σ
  let x : ReducedCohomology K1 k0 1 := reducedCohomologyMk K1 k0 1 ⟨ι1, rfl, hι1_coc⟩
  refine ⟨x, ?_, fun h0 => ?_⟩
  · change (gradedAModuleOfSq (ReducedCohomology K1 k0) (reducedSq K1 k0)
      (reducedSq_zero K1 k0) (reducedSq_adem_relation K1 k0)).actSq 0 1 x = x
    rw [gradedAModuleOfSq_actSq, reducedSq_zero]
  have hval : (loopCochain K1 k0 0 ⟨ι1, rfl⟩).1 = 0 :=
    congrArg Subtype.val ((Submodule.mem_bot (R := ZMod 2)).mp ((Submodule.Quotient.mk_eq_zero _).mp h0))
  let α1 : Cocycles (ZMod 2) Δ[1] 1 :=
    ⟨fun φ => if φ 0 = 0 ∧ φ 1 = 1 then 1 else 0, by
      funext σ
      have hmon : (σ 0).1 ≤ (σ 1).1 ∧ (σ 1).1 ≤ (σ 2).1 :=
        ⟨SSet.stdSimplex.monotone_apply σ (by decide), SSet.stdSimplex.monotone_apply σ (by decide)⟩
      change (∑ i : Fin 3, (-1 : ℤ) ^ (i : ℕ) •
        (if (Δ[1].δ i σ) 0 = 0 ∧ (Δ[1].δ i σ) 1 = 1 then (1 : ZMod 2) else 0)) = 0
      rw [Fin.sum_univ_three]
      change (-1 : ℤ) ^ 0 • (if σ 1 = 0 ∧ σ 2 = 1 then (1 : ZMod 2) else 0) +
        (-1 : ℤ) ^ 1 • (if σ 0 = 0 ∧ σ 2 = 1 then 1 else 0) +
        (-1 : ℤ) ^ 2 • (if σ 0 = 0 ∧ σ 1 = 1 then 1 else 0) = 0
      generalize σ 0 = a, σ 1 = b, σ 2 = c at hmon ⊢
      fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all <;> decide⟩
  let τ : (kanLoopSpace K1 k0) _⦋0⦌ :=
    ⟨α1,
     Subtype.ext (funext fun _ => by
       change (if (0 : Fin 2) = 0 ∧ (0 : Fin 2) = 1 then (1 : ZMod 2) else 0) = 0; decide),
     Subtype.ext (funext fun _ => by
       change (if (1 : Fin 2) = 0 ∧ (1 : Fin 2) = 1 then (1 : ZMod 2) else 0) = 0; decide)⟩
  have h1 := congrFun hval τ
  change α1.1 (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = 0 at h1
  exact one_ne_zero ((by decide : α1.1 (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌)) = 1).symm.trans h1)

end SymmetryPhysics.Topology.GeometricBordism.SpectrumCohomology
