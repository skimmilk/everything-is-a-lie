/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.RealProjCohomology
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.ThomNormEquiv
import SymmetryPhysics.Topology.AdamsBordism.ThomRPA1Modules

/-!
# Thom Isomorphism and Algebraic `ThomRPA1Modules` Bridge

Connects the geometric mod-2 Thom isomorphism and Stiefel–Whitney classes of the `k`-fold
Euclidean Whitney multiple `TautWhitneyFiber k N` over `RealProjManifold N` to the algebraic
4-periodic `𝒜(1)`-modules `ThomRPA1Modules.thomRPMod`:

1. **Stiefel–Whitney classes of `k γ₁` over `ℝℙ^N`:** `tautWhitney_sw_zero`, `tautWhitney_sw_one`,
   and `tautWhitney_sw_two` via `bundleSWClass_whitney_product`.
2. **Thom–Wu–Cartan formula:** `thomCupEquiv_relSq` and `thomSpaceIso_relSq` expressing
   `Sq^d (Φ(a))` in terms of `Sq^i a ⌣ w_{d - i}(E)`.
3. **Truncated `𝒜(1)`-module isomorphism:** `GradedMod2Sq12`, `reducedMod2Cohomology`,
   `ShiftedTruncatedA1Iso`, `tautWhitneyShiftedA1Iso`, and the main theorem
   `thomIsomorphism_and_a1_module_bridge`.
4. **Physical Thom-space realizations (`k = 0, 1, 2, 3` over `ℝℙ⁴`):** explicit non-vacuous
   realizations of `rpInfPlusMod`, `pinMinusMod`, `spinZ4Mod`, and `pinPlusMod`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology
open scoped BigOperators

namespace SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.SteenrodA1Algebra
open SymmetryPhysics.Topology.ThomRPA1Modules

/-! ### 1. Stiefel–Whitney Classes of `TautWhitneyFiber k N` over `ℝℙ^N` -/

private lemma topCohomologyCast_eq {X : Type} [TopologicalSpace X] {a b : ℕ} (h : a = b)
    (x : topCohomology X a) :
    topCohomologyCast h x = Mod2CapProduct.cohomologyCast (topSSet X) h x := by
  subst h; rfl

private lemma topCohomologyCast_cup_one_left {X : Type} [TopologicalSpace X] {n : ℕ}
    (h : 0 + n = n) (x : topCohomology X n) :
    topCohomologyCast h (cup (topSSet X) (cohomologyOne (topSSet X)) x) = x := by
  rw [topCohomologyCast_eq]; exact cup_one_left (topSSet X) x

private lemma topCohomologyCast_cup_one_right {X : Type} [TopologicalSpace X] {n : ℕ}
    (h : n + 0 = n) (x : topCohomology X n) :
    topCohomologyCast h (cup (topSSet X) x (cohomologyOne (topSSet X))) = x :=
  cup_one_right (topSSet X) x

private lemma cup_rpGenPow_add (N a b : ℕ) :
    cup (topSSet (RealProjManifold N)) (rpGenPow N a) (rpGenPow N b) = rpGenPow N (a + b) := by
  induction b with
  | zero => rw [rpGenPow_zero, cup_one_right]; rfl
  | succ b ih =>
    have hcast : ∀ {p q : ℕ} (h : p = q) (z : topCohomology (RealProjManifold N) p),
        Mod2CapProduct.cohomologyCast (topSSet (RealProjManifold N)) h.symm
          (Mod2CapProduct.cohomologyCast (topSSet (RealProjManifold N)) h z) = z := by
      rintro _ _ rfl _; rfl
    rw [rpGenPow_succ]
    have h1 := cup_assoc (topSSet (RealProjManifold N)) (rpGenPow N a) (rpGenPow N b) (rpGen N)
    have h2 := congrArg (Mod2CapProduct.cohomologyCast (topSSet (RealProjManifold N)) (Nat.add_assoc a b 1).symm) h1
    rw [hcast, ih] at h2
    exact h2.symm.trans (by rw [← rpGenPow_succ]; rfl)

private lemma topCohomologyCast_cup_rpGenPow (N a b c : ℕ) (h : a + b = c) :
    topCohomologyCast h (cup (topSSet (RealProjManifold N)) (rpGenPow N a) (rpGenPow N b)) =
      rpGenPow N c := by
  subst h; exact cup_rpGenPow_add N a b

private def tautWhitneySplitMap (k N : ℕ) :
    C(Bundle.TotalSpace (EuclideanSpace ℝ (Fin (k + 1))) (TautWhitneyFiber (k + 1) N),
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin 1))
        (fun p => TautWhitneyFiber k N p × TautLineFiber N p)) :=
  ⟨fun p => Bundle.TotalSpace.mk' _ p.1
      (WithLp.toLp 2 (fun i : Fin k => p.2 i.castSucc), p.2 (Fin.last k)), by
    rw [(FiberBundle.Prod.isInducing_diag (EuclideanSpace ℝ (Fin k)) (TautWhitneyFiber k N)
      (EuclideanSpace ℝ (Fin 1)) (TautLineFiber N)).continuous_iff]
    refine Continuous.prodMk ?_ ?_
    · rw [(isInducing_tautWhitneyEmbed k N).continuous_iff]
      refine (continuous_fst.comp (isInducing_tautWhitneyEmbed (k + 1) N).continuous).prodMk ?_
      exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i =>
        (PiLp.continuous_apply 2 _ i.castSucc).comp
          (continuous_snd.comp (isInducing_tautWhitneyEmbed (k + 1) N).continuous))
    · rw [(inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin 1))
        (TautFiber 1 (N + 1)) (realProjHomeomorphGrassmannian N)).continuous_iff]
      refine (continuous_fst.comp (isInducing_tautWhitneyEmbed (k + 1) N).continuous).prodMk ?_
      rw [(isInducing_tautEmbed 1 (N + 1)).continuous_iff]
      exact ((realProjHomeomorphGrassmannian N).continuous.comp
        (continuous_fst.comp (isInducing_tautWhitneyEmbed (k + 1) N).continuous)).prodMk
        ((PiLp.continuous_apply 2 _ (Fin.last k)).comp
          (continuous_snd.comp (isInducing_tautWhitneyEmbed (k + 1) N).continuous))⟩

private lemma tautWhitneySplitMap_fib (k N : ℕ) (p : RealProjManifold N) :
    ∃ e : TautWhitneyFiber (k + 1) N p ≃ₜ TautWhitneyFiber k N p × TautLineFiber N p,
      (∀ v, tautWhitneySplitMap k N (Bundle.TotalSpace.mk' _ p v) = Bundle.TotalSpace.mk' _ p (e v)) ∧
      (∀ v, v ≠ 0 ↔ e v ≠ 0) := by
  let e : TautWhitneyFiber (k + 1) N p ≃ₜ TautWhitneyFiber k N p × TautLineFiber N p :=
    { toFun := fun v => (WithLp.toLp 2 (fun i : Fin k => v i.castSucc), v (Fin.last k))
      invFun := fun w => WithLp.toLp 2 (fun i : Fin (k + 1) =>
        if h : i.val < k then w.1 ⟨i.val, h⟩
        else (w.2 : TautFiber 1 (N + 1) (realProjHomeomorphGrassmannian N p)))
      left_inv := fun v => PiLp.ext fun i => by
        change (if h : i.val < k then v ⟨i.val, Nat.lt_succ_of_lt h⟩ else v (Fin.last k)) = v i
        split_ifs with h
        · rfl
        · have hi : Fin.last k = i := Fin.ext (by have := i.isLt; simp; omega)
          rw [hi]
      right_inv := fun ⟨w₁, w₂⟩ => Prod.ext
        (PiLp.ext fun i => dif_pos i.isLt)
        (dif_neg (lt_irrefl k))
      continuous_toFun := ((PiLp.continuous_toLp 2 _).comp
          (continuous_pi fun i => PiLp.continuous_apply 2 _ i.castSucc)).prodMk
        (PiLp.continuous_apply 2 _ (Fin.last k))
      continuous_invFun := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
        by_cases h : i.val < k
        · have hfun : (fun a : TautWhitneyFiber k N p × TautLineFiber N p =>
              if h' : i.val < k then a.1 ⟨i.val, h'⟩
              else (a.2 : TautFiber 1 (N + 1) (realProjHomeomorphGrassmannian N p))) =
              fun a => a.1 ⟨i.val, h⟩ := funext fun _ => dif_pos h
          rw [hfun]; exact (PiLp.continuous_apply 2 _ (⟨i.val, h⟩ : Fin k)).comp continuous_fst
        · have hfun : (fun a : TautWhitneyFiber k N p × TautLineFiber N p =>
              if h' : i.val < k then a.1 ⟨i.val, h'⟩
              else (a.2 : TautFiber 1 (N + 1) (realProjHomeomorphGrassmannian N p))) =
              fun a => (a.2 : TautFiber 1 (N + 1) (realProjHomeomorphGrassmannian N p)) :=
            funext fun _ => dif_neg h
          rw [hfun]; exact continuous_snd) }
  have he0 : e 0 = 0 := Prod.ext (PiLp.ext fun _ => rfl) rfl
  exact ⟨e, fun _ => rfl, fun v => not_congr ⟨fun hv => by rw [hv, he0], fun hv => e.injective (hv.trans he0.symm)⟩⟩

/-- `w_0(k γ₁) = 1` in `H^0(ℝℙ^N; 𝔽₂)`. -/
theorem tautWhitney_sw_zero (k N : ℕ) :
    bundleSWClass k (TautWhitneyFiber k N) 0 = cohomologyOne (topSSet (RealProjManifold N)) :=
  bundleSWClass_zero k (TautWhitneyFiber k N)

/-- `w_1(k γ₁) = k · x_N` in `H^1(ℝℙ^N; 𝔽₂)`. -/
theorem tautWhitney_sw_one (k N : ℕ) :
    bundleSWClass k (TautWhitneyFiber k N) 1 = (k : ZMod 2) • rpGen N := by
  induction k with
  | zero =>
    rw [bundleSWClass_of_gt 0 (TautWhitneyFiber 0 N) Nat.zero_lt_one, Nat.cast_zero, zero_smul]
  | succ k ih =>
    rw [bundleSWClass_whitney_product (TautWhitneyFiber k N) (TautLineFiber N)
        (TautWhitneyFiber (k + 1) N) (tautWhitneySplitMap k N) (fun _ => rfl)
        (tautWhitneySplitMap_fib k N) 1,
      Fin.sum_univ_two]
    change topCohomologyCast (by omega : 0 + 1 = 1)
        (cup (topSSet (RealProjManifold N)) (bundleSWClass k (TautWhitneyFiber k N) 0)
          (bundleSWClass 1 (TautLineFiber N) 1)) +
      topCohomologyCast (by omega : 1 + 0 = 1)
        (cup (topSSet (RealProjManifold N)) (bundleSWClass k (TautWhitneyFiber k N) 1)
          (bundleSWClass 1 (TautLineFiber N) 0)) = _
    rw [bundleSWClass_zero, bundleSWClass_zero, topCohomologyCast_cup_one_left,
      topCohomologyCast_cup_one_right, ih]
    change rpGen N + (k : ZMod 2) • rpGen N = ((k + 1 : ℕ) : ZMod 2) • rpGen N
    calc rpGen N + (k : ZMod 2) • rpGen N
        = (1 : ZMod 2) • rpGen N + (k : ZMod 2) • rpGen N := by rw [one_smul]
      _ = ((k + 1 : ℕ) : ZMod 2) • rpGen N := by rw [← add_smul, Nat.cast_add, Nat.cast_one, add_comm]

/-- `w_2(k γ₁) = C(k, 2) · x_N²` in `H^2(ℝℙ^N; 𝔽₂)`. -/
theorem tautWhitney_sw_two (k N : ℕ) :
    bundleSWClass k (TautWhitneyFiber k N) 2 = (Nat.choose k 2 : ZMod 2) • rpGenPow N 2 := by
  induction k with
  | zero =>
    rw [bundleSWClass_of_gt 0 (TautWhitneyFiber 0 N) (by omega : 0 < 2), Nat.choose_zero_succ,
      Nat.cast_zero, zero_smul]
  | succ k ih =>
    rw [bundleSWClass_whitney_product (TautWhitneyFiber k N) (TautLineFiber N)
        (TautWhitneyFiber (k + 1) N) (tautWhitneySplitMap k N) (fun _ => rfl)
        (tautWhitneySplitMap_fib k N) 2,
      Fin.sum_univ_three]
    change topCohomologyCast (by omega : 0 + 2 = 2)
        (cup (topSSet (RealProjManifold N)) (bundleSWClass k (TautWhitneyFiber k N) 0)
          (bundleSWClass 1 (TautLineFiber N) 2)) +
      topCohomologyCast (by omega : 1 + 1 = 2)
        (cup (topSSet (RealProjManifold N)) (bundleSWClass k (TautWhitneyFiber k N) 1)
          (bundleSWClass 1 (TautLineFiber N) 1)) +
      topCohomologyCast (by omega : 2 + 0 = 2)
        (cup (topSSet (RealProjManifold N)) (bundleSWClass k (TautWhitneyFiber k N) 2)
          (bundleSWClass 1 (TautLineFiber N) 0)) = _
    rw [bundleSWClass_of_gt 1 (TautLineFiber N) (by omega : 1 < 2), map_zero, map_zero, zero_add,
      bundleSWClass_zero, topCohomologyCast_cup_one_right, tautWhitney_sw_one k N, ih]
    change topCohomologyCast (by omega : 1 + 1 = 2)
        (cup (topSSet (RealProjManifold N)) ((k : ZMod 2) • rpGen N) (rpGen N)) +
      (Nat.choose k 2 : ZMod 2) • rpGenPow N 2 = _
    rw [show topCohomologyCast (by omega : 1 + 1 = 2)
        (cup (topSSet (RealProjManifold N)) ((k : ZMod 2) • rpGen N) (rpGen N)) =
          (k : ZMod 2) • rpGenPow N 2 from by
      simp only [LinearMap.smul_apply, map_smul]; congr 1
      rw [← rpGenPow_one N]; exact topCohomologyCast_cup_rpGenPow N 1 1 2 rfl,
      ← add_smul, Nat.choose_succ_succ, Nat.choose_one_right, Nat.cast_add, add_comm]

/-! ### 2. Thom–Wu–Cartan Formula for `Sq^d` on Thom Spaces -/

private lemma relCohomologyCast_trans' (S : SSet.{0}) (A : S.Subcomplex) {a b c : ℕ}
    (h1 : a = b) (h2 : b = c) (z : RelCohomology S A a) :
    relCohomologyCast S A h2 (relCohomologyCast S A h1 z) = relCohomologyCast S A (h1.trans h2) z := by
  subst h1; subst h2; rfl

private lemma cupRelRight_cast_left (S : SSet.{0}) (A : S.Subcomplex) {p₁ p₂ q : ℕ}
    (hp : p₁ = p₂) (a : Mod2CapProduct.Cohomology S p₁) (u : RelCohomology S A q) :
    cupRelRight S A (Mod2CapProduct.cohomologyCast S hp a) u =
      relCohomologyCast S A (congrArg (· + q) hp) (cupRelRight S A a u) := by
  subst hp; rfl

private lemma cupRelRight_cast_right (S : SSet.{0}) (A : S.Subcomplex) {p q₁ q₂ : ℕ}
    (hq : q₁ = q₂) (a : Mod2CapProduct.Cohomology S p) (u : RelCohomology S A q₁) :
    cupRelRight S A a (relCohomologyCast S A hq u) =
      relCohomologyCast S A (congrArg (p + ·) hq) (cupRelRight S A a u) := by
  subst hq; rfl

private lemma cohomologyMap_topCast {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {p q : ℕ} (h : p = q) (a : topCohomology Y p) :
    Mod2CapProduct.cohomologyMap (topSSetMap f) q (topCohomologyCast h a) =
      Mod2CapProduct.cohomologyCast (topSSet X) h (Mod2CapProduct.cohomologyMap (topSSetMap f) p a) := by
  subst h; rfl

/-- **Thom–Wu–Cartan formula** on `(E, E \ 0)`:
`Sq^d (Φ(a)) = Φ(∑_{i=0}^d Sq^i a ⌣ w_{d - i}(E))`. -/
theorem thomCupEquiv_relSq {B : Type} [TopologicalSpace B] [CompactSpace B]
    (r : ℕ) (E : B → Type) [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]
    (t d : ℕ) (a : topCohomology B t) :
    relCohomologyCast (topSSet (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E))
      (subspaceSubcomplex _ (nonzeroSet _ E)) (Nat.add_right_comm t r d)
      (relSq (topSSet _) (subspaceSubcomplex _ (nonzeroSet _ E)) (t + r) d (thomCupEquiv r E t a)) =
    thomCupEquiv r E (t + d)
      (∑ i : Fin (d + 1), topCohomologyCast (by have := i.isLt; omega : (t + i.val) + (d - i.val) = t + d)
        (cup (topSSet B) (ssetSq (topSSet B) t i.val a) (bundleSWClass r E (d - i.val)))) := by
  let F := EuclideanSpace ℝ (Fin r)
  let π : C(Bundle.TotalSpace F E, B) := ⟨Bundle.TotalSpace.proj, FiberBundle.continuous_proj F E⟩
  change relCohomologyCast _ _ (Nat.add_right_comm t r d)
      (relSq _ _ (t + r) d (cupRelRight _ _ (Mod2CapProduct.cohomologyMap (topSSetMap π) t a) (thomClass r E))) = _
  rw [relSq_cupRelRight_cartan, map_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hterm : thomCupEquiv r E (t + d)
      (topCohomologyCast (by have := i.isLt; omega : (t + i.val) + (d - i.val) = t + d)
        (cup (topSSet B) (ssetSq (topSSet B) t i.val a) (bundleSWClass r E (d - i.val)))) =
      cupRelRight _ _ (Mod2CapProduct.cohomologyMap (topSSetMap π) (t + d)
        (topCohomologyCast (by have := i.isLt; omega)
          (cup (topSSet B) (ssetSq (topSSet B) t i.val a) (bundleSWClass r E (d - i.val)))))
        (thomClass r E) := rfl
  rw [hterm, cohomologyMap_topCast, cupRelRight_cast_left, cohomologyMap_cup, cupRelRight_cup_assoc,
    relCohomologyCast_trans', ← cohomologyMap_ssetSq]
  have hsw : cupRelRight (topSSet (Bundle.TotalSpace F E)) (subspaceSubcomplex _ (nonzeroSet F E))
      (Mod2CapProduct.cohomologyMap (topSSetMap π) (d - i.val) (bundleSWClass r E (d - i.val)))
      (thomClass r E) =
      relCohomologyCast _ _ (Nat.add_comm r (d - i.val))
        (relSq (topSSet _) (subspaceSubcomplex _ (nonzeroSet F E)) r (d - i.val) (thomClass r E)) :=
    bundleSWClass_spec r E (d - i.val)
  rw [hsw, cupRelRight_cast_right, relCohomologyCast_trans', relCohomologyCast_trans']

private lemma relCohomologyCast_thomSpaceRelEquiv {B : Type} [TopologicalSpace B] [CompactSpace B]
    {r : ℕ} (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]
    (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E => ‖p.2‖))
    {m₁ m₂ : ℕ} (h : m₁ = m₂)
    (z : topRelCohomology (ThomSpace (EuclideanSpace ℝ (Fin r)) E) {thomBasepoint _ E} m₁) :
    thomSpaceRelCohomologyEquiv E hnorm m₂ (relCohomologyCast _ _ h z) =
      relCohomologyCast _ _ h (thomSpaceRelCohomologyEquiv E hnorm m₁ z) := by
  subst h; rfl

/-- **Thom–Wu–Cartan formula** on `(Th(E), {∞})`:
`Sq^d (thomSpaceIso t a) = thomSpaceIso (t + d) (∑_{i=0}^d Sq^i a ⌣ w_{d - i}(E))`. -/
theorem thomSpaceIso_relSq {B : Type} [TopologicalSpace B] [CompactSpace B]
    {r : ℕ} (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E] [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]
    (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E => ‖p.2‖))
    (t d : ℕ) (a : topCohomology B t) :
    relCohomologyCast (topSSet (ThomSpace (EuclideanSpace ℝ (Fin r)) E))
      (subspaceSubcomplex _ {thomBasepoint _ E}) (Nat.add_right_comm t r d)
      (relSq (topSSet _) (subspaceSubcomplex _ {thomBasepoint _ E}) (t + r) d
        (thomSpaceIso E hnorm t a)) =
    thomSpaceIso E hnorm (t + d)
      (∑ i : Fin (d + 1), topCohomologyCast (by have := i.isLt; omega : (t + i.val) + (d - i.val) = t + d)
        (cup (topSSet B) (ssetSq (topSSet B) t i.val a) (bundleSWClass r E (d - i.val)))) := by
  apply (thomSpaceRelCohomologyEquiv E hnorm ((t + d) + r)).injective
  rw [relCohomologyCast_thomSpaceRelEquiv, thomSpaceRelCohomologyEquiv_relSq]
  have heq : ∀ (m : ℕ) (x : topCohomology B m),
      thomSpaceRelCohomologyEquiv E hnorm (m + r) (thomSpaceIso E hnorm m x) = thomCupEquiv r E m x :=
    fun m x => (thomSpaceRelCohomologyEquiv E hnorm (m + r)).apply_symm_apply _
  rw [heq t a, heq (t + d), thomCupEquiv_relSq]

/-! ### 3. `Sq¹` and `Sq²` Action on `Th(TautWhitneyFiber k N)` -/

private lemma choose_two_add (t k : ℕ) :
    Nat.choose (t + k) 2 = Nat.choose k 2 + t * k + Nat.choose t 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.choose_succ_succ, Nat.choose_one_right,
      Nat.choose_succ_succ k 1, Nat.choose_one_right, ih]
    ring

/-- Explicit `Sq¹` formula on the Thom class times `x_N^t` in `H̃^{t+k}(Th(k γ₁ over ℝℙ^N); 𝔽₂)`:
`Sq¹ (Φ(x_N^t)) = C(t + k, 1) · Φ(x_N^{t + 1})`. -/
theorem tautWhitney_thomSpaceIso_sq1 (k N t : ℕ) :
    relCohomologyCast (topSSet (ThomSpace (EuclideanSpace ℝ (Fin k)) (TautWhitneyFiber k N)))
      (subspaceSubcomplex _ {thomBasepoint _ _}) (Nat.add_right_comm t k 1)
      (relSq (topSSet _) (subspaceSubcomplex _ {thomBasepoint _ _}) (t + k) 1
        (thomSpaceIso (TautWhitneyFiber k N) (continuous_tautWhitneyFiber_norm k N) t (rpGenPow N t))) =
    intChoose1Mod2 ((t : ℤ) + (k : ℤ)) •
      thomSpaceIso (TautWhitneyFiber k N) (continuous_tautWhitneyFiber_norm k N) (t + 1) (rpGenPow N (t + 1)) := by
  rw [thomSpaceIso_relSq, Fin.sum_univ_two, ← map_smul]
  congr 1
  change topCohomologyCast (by omega : (t + 0) + 1 = t + 1)
      (cup (topSSet (RealProjManifold N)) (ssetSq _ t 0 (rpGenPow N t)) (bundleSWClass k (TautWhitneyFiber k N) 1)) +
    topCohomologyCast (by omega : (t + 1) + 0 = t + 1)
      (cup (topSSet (RealProjManifold N)) (ssetSq _ t 1 (rpGenPow N t)) (bundleSWClass k (TautWhitneyFiber k N) 0)) = _
  rw [ssetSq_zero, tautWhitney_sw_one, rpGenPow_sq1, tautWhitney_sw_zero,
    topCohomologyCast_cup_one_right,
    show topCohomologyCast (by omega : (t + 0) + 1 = t + 1)
      (cup (topSSet (RealProjManifold N)) (rpGenPow N t) ((k : ZMod 2) • rpGen N)) =
        (k : ZMod 2) • rpGenPow N (t + 1) from by
      simp only [map_smul]; rfl,
    ← add_smul, add_comm (k : ZMod 2), ← Nat.cast_add, ← Nat.choose_one_right (t + k),
    ← intChoose1Mod2_nat (t + k), Nat.cast_add]

/-- Explicit `Sq²` formula on the Thom class times `x_N^t` in `H̃^{t+k}(Th(k γ₁ over ℝℙ^N); 𝔽₂)`:
`Sq² (Φ(x_N^t)) = C(t + k, 2) · Φ(x_N^{t + 2})`. -/
theorem tautWhitney_thomSpaceIso_sq2 (k N t : ℕ) :
    relCohomologyCast (topSSet (ThomSpace (EuclideanSpace ℝ (Fin k)) (TautWhitneyFiber k N)))
      (subspaceSubcomplex _ {thomBasepoint _ _}) (Nat.add_right_comm t k 2)
      (relSq (topSSet _) (subspaceSubcomplex _ {thomBasepoint _ _}) (t + k) 2
        (thomSpaceIso (TautWhitneyFiber k N) (continuous_tautWhitneyFiber_norm k N) t (rpGenPow N t))) =
    intChoose2Mod2 ((t : ℤ) + (k : ℤ)) •
      thomSpaceIso (TautWhitneyFiber k N) (continuous_tautWhitneyFiber_norm k N) (t + 2) (rpGenPow N (t + 2)) := by
  rw [thomSpaceIso_relSq, Fin.sum_univ_three, ← map_smul]
  congr 1
  change topCohomologyCast (by omega : (t + 0) + 2 = t + 2)
      (cup (topSSet (RealProjManifold N)) (ssetSq _ t 0 (rpGenPow N t)) (bundleSWClass k (TautWhitneyFiber k N) 2)) +
    topCohomologyCast (by omega : (t + 1) + 1 = t + 2)
      (cup (topSSet (RealProjManifold N)) (ssetSq _ t 1 (rpGenPow N t)) (bundleSWClass k (TautWhitneyFiber k N) 1)) +
    topCohomologyCast (by omega : (t + 2) + 0 = t + 2)
      (cup (topSSet (RealProjManifold N)) (ssetSq _ t 2 (rpGenPow N t)) (bundleSWClass k (TautWhitneyFiber k N) 0)) = _
  rw [ssetSq_zero, tautWhitney_sw_two, rpGenPow_sq1, tautWhitney_sw_one, rpGenPow_sq2,
    tautWhitney_sw_zero, topCohomologyCast_cup_one_right,
    show topCohomologyCast (by omega : (t + 0) + 2 = t + 2)
      (cup (topSSet (RealProjManifold N)) (rpGenPow N t) ((Nat.choose k 2 : ZMod 2) • rpGenPow N 2)) =
        (Nat.choose k 2 : ZMod 2) • rpGenPow N (t + 2) from by
      simp only [map_smul]; congr 1; exact topCohomologyCast_cup_rpGenPow N t 2 (t + 2) rfl,
    show topCohomologyCast (by omega : (t + 1) + 1 = t + 2)
      (cup (topSSet (RealProjManifold N)) ((t : ZMod 2) • rpGenPow N (t + 1)) ((k : ZMod 2) • rpGen N)) =
        ((t * k : ℕ) : ZMod 2) • rpGenPow N (t + 2) from by
      simp only [LinearMap.smul_apply, map_smul, smul_smul, Nat.cast_mul, mul_comm (k : ZMod 2)]; rfl,
    ← add_smul, ← add_smul, ← Nat.cast_add, ← Nat.cast_add, ← choose_two_add t k,
    ← intChoose2Mod2_nat (t + k), Nat.cast_add]

/-! ### 4. Truncated `𝒜(1)`-Module Bridge and Main Theorem -/

/-- A `ℕ`-graded `𝔽₂`-vector space equipped with linear degree-1 and degree-2 Steenrod operations
`Sq¹` and `Sq²`. -/
structure GradedMod2Sq12 where
  carrier : ℕ → Type
  addCommGroup : ∀ m, AddCommGroup (carrier m)
  module : ∀ m, Module (ZMod 2) (carrier m)
  sq1 : ∀ m, carrier m →ₗ[ZMod 2] carrier (m + 1)
  sq2 : ∀ m, carrier m →ₗ[ZMod 2] carrier (m + 2)

attribute [instance] GradedMod2Sq12.addCommGroup GradedMod2Sq12.module

/-- Transport along an equality of degrees in a `GradedMod2Sq12`. -/
def GradedMod2Sq12.castDeg (C : GradedMod2Sq12) {m₁ m₂ : ℕ} (h : m₁ = m₂) :
    C.carrier m₁ ≃ₗ[ZMod 2] C.carrier m₂ :=
  h ▸ LinearEquiv.refl (ZMod 2) (C.carrier m₁)

/-- Reduced mod-2 singular cohomology `H̃^*(X, {x₀}; 𝔽₂) = H^*(X, {x₀}; 𝔽₂)` of a pointed
topological space `(X, x₀)`, equipped with the relative Steenrod operations `Sq¹` and `Sq²`. -/
def reducedMod2Cohomology (X : Type) [TopologicalSpace X] (x₀ : X) : GradedMod2Sq12 where
  carrier m := topRelCohomology X {x₀} m
  addCommGroup _ := inferInstance
  module _ := inferInstance
  sq1 m := relSq (topSSet X) (subspaceSubcomplex X {x₀}) m 1
  sq2 m := relSq (topSSet X) (subspaceSubcomplex X {x₀}) m 2

private lemma reducedMod2Cohomology_castDeg (X : Type) [TopologicalSpace X] (x₀ : X)
    {m₁ m₂ : ℕ} (h : m₁ = m₂) (z : topRelCohomology X {x₀} m₁) :
    (reducedMod2Cohomology X x₀).castDeg h z =
      relCohomologyCast (topSSet X) (subspaceSubcomplex X {x₀}) h z := by
  subst h; rfl

/-- An explicit degree-`k` shifted isomorphism between a graded `𝔽₂`-module `C` with `Sq¹`, `Sq²`
and a `GradedA1Module` `M` in degrees `t ≤ N`, commuting with `Sq¹` (for `t + 1 ≤ N`) and
`Sq²` (for `t + 2 ≤ N`). -/
structure ShiftedTruncatedA1Iso (k N : ℕ) (C : GradedMod2Sq12) (M : GradedA1Module) where
  iso : ∀ t : ℕ, t ≤ N → (C.carrier (t + k) ≃ₗ[ZMod 2] M.carrier t)
  map_sq1 : ∀ (t : ℕ) (ht : t + 1 ≤ N) (x : C.carrier (t + k)),
    iso (t + 1) ht (C.castDeg (Nat.add_right_comm t k 1) (C.sq1 (t + k) x)) =
      M.actSq1 t (iso t (Nat.le_of_succ_le ht) x)
  map_sq2 : ∀ (t : ℕ) (ht : t + 2 ≤ N) (x : C.carrier (t + k)),
    iso (t + 2) ht (C.castDeg (Nat.add_right_comm t k 2) (C.sq2 (t + k) x)) =
      M.actSq2 t (iso t (by omega) x)

private lemma zmod2_equiv_sq_of_gen {A B : Type} [AddCommGroup A] [Module (ZMod 2) A]
    [AddCommGroup B] [Module (ZMod 2) B]
    (eA : A ≃ₗ[ZMod 2] ZMod 2) (eB : B ≃ₗ[ZMod 2] ZMod 2)
    (op : A →ₗ[ZMod 2] B) (u : A) (v : B) (a : ZMod 2)
    (hu : eA u = 1) (hv : eB v = 1) (hop : op u = a • v) (x : A) :
    eB (op x) = a * eA x := by
  have hx : x = eA x • u := eA.injective (by rw [map_smul, hu, smul_eq_mul, mul_one])
  conv_lhs => rw [hx]
  rw [map_smul, hop, map_smul, map_smul, hv, smul_eq_mul, smul_eq_mul, mul_one, mul_comm]

/-- Explicit shifted truncated `𝒜(1)`-module isomorphism identifying
`H̃^{t + k}(Th(k γ₁ over ℝℙ^N), {∞}; 𝔽₂)` with `(ThomRPA1Modules.thomRPMod k).carrier t`
for all `t ≤ N`. -/
def tautWhitneyShiftedA1Iso (k N : ℕ) :
    ShiftedTruncatedA1Iso k N
      (reducedMod2Cohomology (ThomSpace (EuclideanSpace ℝ (Fin k)) (TautWhitneyFiber k N))
        (thomBasepoint (EuclideanSpace ℝ (Fin k)) (TautWhitneyFiber k N)))
      (ThomRPA1Modules.thomRPMod (k : ℤ)) where
  iso t ht :=
    (thomSpaceIso (TautWhitneyFiber k N) (continuous_tautWhitneyFiber_norm k N) t).symm.trans
      (rpCohomologyEquivZMod2 N t ht)
  map_sq1 t ht x := by
    let Φ := thomSpaceIso (TautWhitneyFiber k N) (continuous_tautWhitneyFiber_norm k N)
    refine zmod2_equiv_sq_of_gen
      ((Φ t).symm.trans (rpCohomologyEquivZMod2 N t (Nat.le_of_succ_le ht)))
      ((Φ (t + 1)).symm.trans (rpCohomologyEquivZMod2 N (t + 1) ht))
      (((reducedMod2Cohomology _ _).castDeg (Nat.add_right_comm t k 1)).toLinearMap.comp
        (relSq (topSSet _) (subspaceSubcomplex _ {thomBasepoint _ _}) (t + k) 1))
      (Φ t (rpGenPow N t)) (Φ (t + 1) (rpGenPow N (t + 1))) (intChoose1Mod2 ((t : ℤ) + (k : ℤ)))
      (by simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, rpCohomologyEquivZMod2_genPow])
      (by simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, rpCohomologyEquivZMod2_genPow])
      ((reducedMod2Cohomology_castDeg _ _ (Nat.add_right_comm t k 1) _).trans
        (tautWhitney_thomSpaceIso_sq1 k N t)) x
  map_sq2 t ht x := by
    let Φ := thomSpaceIso (TautWhitneyFiber k N) (continuous_tautWhitneyFiber_norm k N)
    refine zmod2_equiv_sq_of_gen
      ((Φ t).symm.trans (rpCohomologyEquivZMod2 N t (by omega)))
      ((Φ (t + 2)).symm.trans (rpCohomologyEquivZMod2 N (t + 2) ht))
      (((reducedMod2Cohomology _ _).castDeg (Nat.add_right_comm t k 2)).toLinearMap.comp
        (relSq (topSSet _) (subspaceSubcomplex _ {thomBasepoint _ _}) (t + k) 2))
      (Φ t (rpGenPow N t)) (Φ (t + 2) (rpGenPow N (t + 2))) (intChoose2Mod2 ((t : ℤ) + (k : ℤ)))
      (by simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, rpCohomologyEquivZMod2_genPow])
      (by simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply, rpCohomologyEquivZMod2_genPow])
      ((reducedMod2Cohomology_castDeg _ _ (Nat.add_right_comm t k 2) _).trans
        (tautWhitney_thomSpaceIso_sq2 k N t)) x

/-- **Mod-2 Thom Isomorphism and Algebraic `ThomRPA1Modules` Bridge:**
For any rank-`r` real Euclidean vector bundle `E → B` over compact `B` with continuous fiber norm
`hnorm`, and any `k, N : ℕ`:
1. There exists a unique mod-2 Thom class `U ∈ H^r(E, E \ 0; 𝔽₂)` restricting to the nonzero
   generator on every fiber;
2. The cup-product map `thomCupMap E m U : x ↦ π^* x ⌣ U` is bijective in every degree `m`;
3. `H^m(Th(E), {∞}; 𝔽₂) ≃ₗ H^m(E, E \ 0; 𝔽₂)` in every degree `m`;
4. The shifted reduced mod-2 cohomology `t ↦ H̃^{t + k}(Th(TautWhitneyFiber k N), {∞}; 𝔽₂)` is
   isomorphic as a degree-`≤ N` truncated `𝒜(1)`-module to `ThomRPA1Modules.thomRPMod (k : ℤ)`. -/
theorem thomIsomorphism_and_a1_module_bridge
    (B : Type) [TopologicalSpace B] [CompactSpace B]
    (r : ℕ) (E : B → Type) [∀ b, NormedAddCommGroup (E b)] [∀ b, NormedSpace ℝ (E b)]
    [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)]
    [FiberBundle (EuclideanSpace ℝ (Fin r)) E]
    [VectorBundle ℝ (EuclideanSpace ℝ (Fin r)) E]
    (hnorm : Continuous (fun p : Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E => ‖p.2‖))
    (k N : ℕ) :
    (∃! U : topRelCohomology (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)
        (nonzeroSet (EuclideanSpace ℝ (Fin r)) E) r,
      ∀ b : B, fiberRestrict E b U ≠ 0) ∧
    (∀ (U : topRelCohomology (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)
        (nonzeroSet (EuclideanSpace ℝ (Fin r)) E) r),
      (∀ b : B, fiberRestrict E b U ≠ 0) →
      ∀ m : ℕ, Function.Bijective (thomCupMap (EuclideanSpace ℝ (Fin r)) E m U)) ∧
    (∀ m : ℕ, Nonempty (topRelCohomology (ThomSpace (EuclideanSpace ℝ (Fin r)) E)
        {thomBasepoint (EuclideanSpace ℝ (Fin r)) E} m ≃ₗ[ZMod 2]
      topRelCohomology (Bundle.TotalSpace (EuclideanSpace ℝ (Fin r)) E)
        (nonzeroSet (EuclideanSpace ℝ (Fin r)) E) m)) ∧
    Nonempty (ShiftedTruncatedA1Iso k N
      (reducedMod2Cohomology (ThomSpace (EuclideanSpace ℝ (Fin k)) (TautWhitneyFiber k N))
        (thomBasepoint (EuclideanSpace ℝ (Fin k)) (TautWhitneyFiber k N)))
      (ThomRPA1Modules.thomRPMod (k : ℤ))) :=
  ⟨thomClass_existsUnique r E,
   fun U hU m => thomCupMap_bijective_of_fiber_ne_zero r E U hU m,
   fun m => ⟨thomSpaceRelCohomologyEquiv E hnorm m⟩,
   ⟨tautWhitneyShiftedA1Iso k N⟩⟩

/-! ### 5. Non-Vacuous Realizations of `rpInfPlusMod`, `pinMinusMod`, `spinZ4Mod`, `pinPlusMod` -/

/-- Realization of `rpInfPlusMod`, `pinMinusMod`, `spinZ4Mod`, and `pinPlusMod` in degrees `≤ 4`
via `Th(k γ₁ over ℝℙ⁴)` for `k = 0, 1, 2, 3`. -/
def rp4_physical_thom_realizations :
    ShiftedTruncatedA1Iso 0 4
      (reducedMod2Cohomology (ThomSpace (EuclideanSpace ℝ (Fin 0)) (TautWhitneyFiber 0 4))
        (thomBasepoint _ _)) rpInfPlusMod ×
    ShiftedTruncatedA1Iso 1 4
      (reducedMod2Cohomology (ThomSpace (EuclideanSpace ℝ (Fin 1)) (TautWhitneyFiber 1 4))
        (thomBasepoint _ _)) pinMinusMod ×
    ShiftedTruncatedA1Iso 2 4
      (reducedMod2Cohomology (ThomSpace (EuclideanSpace ℝ (Fin 2)) (TautWhitneyFiber 2 4))
        (thomBasepoint _ _)) spinZ4Mod ×
    ShiftedTruncatedA1Iso 3 4
      (reducedMod2Cohomology (ThomSpace (EuclideanSpace ℝ (Fin 3)) (TautWhitneyFiber 3 4))
        (thomBasepoint _ _)) pinPlusMod :=
  ⟨tautWhitneyShiftedA1Iso 0 4, tautWhitneyShiftedA1Iso 1 4, tautWhitneyShiftedA1Iso 2 4,
   pinPlusMod_eq_thomRPMod_three.symm ▸ tautWhitneyShiftedA1Iso 3 4⟩

/-- Non-vacuous Steenrod check on the degree-0 Thom classes `U_k ∈ H̃^k(Th(k γ₁ over ℝℙ⁴); 𝔽₂)`
for `k = 0, 1, 2, 3`, distinguishing all four mod-4 behaviors of `(Sq¹ U_k, Sq² U_k)`. -/
theorem rp4_thom_steenrod_sanity :
    let U : ∀ k : ℕ, topRelCohomology (ThomSpace (EuclideanSpace ℝ (Fin k)) (TautWhitneyFiber k 4))
        {thomBasepoint _ _} (0 + k) :=
      fun k => thomSpaceIso (TautWhitneyFiber k 4) (continuous_tautWhitneyFiber_norm k 4) 0 (rpGenPow 4 0)
    (relSq (topSSet _) (subspaceSubcomplex _ {thomBasepoint _ _}) (0 + 0) 1 (U 0) = 0 ∧
     relSq (topSSet _) (subspaceSubcomplex _ {thomBasepoint _ _}) (0 + 0) 2 (U 0) = 0) ∧
    (relSq (topSSet _) (subspaceSubcomplex _ {thomBasepoint _ _}) (0 + 1) 1 (U 1) ≠ 0 ∧
     relSq (topSSet _) (subspaceSubcomplex _ {thomBasepoint _ _}) (0 + 1) 2 (U 1) = 0) ∧
    (relSq (topSSet _) (subspaceSubcomplex _ {thomBasepoint _ _}) (0 + 2) 1 (U 2) = 0 ∧
     relSq (topSSet _) (subspaceSubcomplex _ {thomBasepoint _ _}) (0 + 2) 2 (U 2) ≠ 0) ∧
    (relSq (topSSet _) (subspaceSubcomplex _ {thomBasepoint _ _}) (0 + 3) 1 (U 3) ≠ 0 ∧
     relSq (topSSet _) (subspaceSubcomplex _ {thomBasepoint _ _}) (0 + 3) 2 (U 3) ≠ 0) := by
  have h1 : ∀ k : ℕ, relCohomologyCast (topSSet _) (subspaceSubcomplex _ {thomBasepoint _ _})
      (Nat.add_right_comm 0 k 1)
      (relSq (topSSet _) (subspaceSubcomplex _ {thomBasepoint _ _}) (0 + k) 1
        (thomSpaceIso (TautWhitneyFiber k 4) (continuous_tautWhitneyFiber_norm k 4) 0 (rpGenPow 4 0))) =
      intChoose1Mod2 ((0 : ℤ) + (k : ℤ)) •
        thomSpaceIso (TautWhitneyFiber k 4) (continuous_tautWhitneyFiber_norm k 4) 1 (rpGenPow 4 1) :=
    fun k => tautWhitney_thomSpaceIso_sq1 k 4 0
  have h2 : ∀ k : ℕ, relCohomologyCast (topSSet _) (subspaceSubcomplex _ {thomBasepoint _ _})
      (Nat.add_right_comm 0 k 2)
      (relSq (topSSet _) (subspaceSubcomplex _ {thomBasepoint _ _}) (0 + k) 2
        (thomSpaceIso (TautWhitneyFiber k 4) (continuous_tautWhitneyFiber_norm k 4) 0 (rpGenPow 4 0))) =
      intChoose2Mod2 ((0 : ℤ) + (k : ℤ)) •
        thomSpaceIso (TautWhitneyFiber k 4) (continuous_tautWhitneyFiber_norm k 4) 2 (rpGenPow 4 2) :=
    fun k => tautWhitney_thomSpaceIso_sq2 k 4 0
  have hne : ∀ (k t : ℕ), t ≤ 4 →
      thomSpaceIso (TautWhitneyFiber k 4) (continuous_tautWhitneyFiber_norm k 4) t (rpGenPow 4 t) ≠ 0 :=
    fun k t ht h0 => rpGenPow_ne_zero 4 t ht
      ((thomSpaceIso (TautWhitneyFiber k 4) (continuous_tautWhitneyFiber_norm k 4) t).injective
        (h0.trans (map_zero _).symm))
  have hzero : ∀ {X : Type} [TopologicalSpace X] {A : Set X} {m₁ m₂ : ℕ} (h : m₁ = m₂)
      {z : topRelCohomology X A m₁}, relCohomologyCast (topSSet X) (subspaceSubcomplex X A) h z = 0 → z = 0 := by
    intro _ _ _ _ _ h z hz; subst h; exact hz
  have hnonzero : ∀ {X : Type} [TopologicalSpace X] {A : Set X} {m₁ m₂ : ℕ} (h : m₁ = m₂)
      {z : topRelCohomology X A m₁}, relCohomologyCast (topSSet X) (subspaceSubcomplex X A) h z ≠ 0 → z ≠ 0 := by
    intro _ _ _ _ _ h z hz h0; subst h; exact hz h0
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · exact hzero (Nat.add_right_comm 0 0 1) (by rw [h1 0]; change (0 : ZMod 2) • _ = 0; rw [zero_smul])
  · exact hzero (Nat.add_right_comm 0 0 2) (by rw [h2 0]; change (0 : ZMod 2) • _ = 0; rw [zero_smul])
  · exact hnonzero (Nat.add_right_comm 0 1 1) (by rw [h1 1]; change (1 : ZMod 2) • _ ≠ 0; rw [one_smul]; exact hne 1 1 (by omega))
  · exact hzero (Nat.add_right_comm 0 1 2) (by rw [h2 1]; change (0 : ZMod 2) • _ = 0; rw [zero_smul])
  · exact hzero (Nat.add_right_comm 0 2 1) (by rw [h1 2]; change (0 : ZMod 2) • _ = 0; rw [zero_smul])
  · exact hnonzero (Nat.add_right_comm 0 2 2) (by rw [h2 2]; change (1 : ZMod 2) • _ ≠ 0; rw [one_smul]; exact hne 2 2 (by omega))
  · exact hnonzero (Nat.add_right_comm 0 3 1) (by rw [h1 3]; change (1 : ZMod 2) • _ ≠ 0; rw [one_smul]; exact hne 3 1 (by omega))
  · exact hnonzero (Nat.add_right_comm 0 3 2) (by rw [h2 3]; change (1 : ZMod 2) • _ ≠ 0; rw [one_smul]; exact hne 3 2 (by omega))

end SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
