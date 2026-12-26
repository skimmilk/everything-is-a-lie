/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.MSpinAndWittenSU2.MSpinSpectrumCohomology
import SymmetryPhysics.Topology.AdamsBordism.AdamsExtResCombinators

/-!
# Transition-Map Stability and Relative Cross-Product Steenrod Action for `(ℍℙ^n)_+ ∧ MSpin`

Establishes:
1. `relCrossProd_natural_right`: right naturality of the relative cross product `relCrossProd`.
2. `relCrossProd_actA_of_sq_zero`: Steenrod algebra action on `relCrossProd y₀ aM b` when all
   positive Steenrod squares of degree `≤ P` vanish on `aM`.
3. `hpSmashMSpin_seqLoopCohStep_bijective` and `hpSmashMSpin_eval8_bijective`: stability of the
   sequential transition maps of `hpSmashMSpinSpectrum n` for `k ≥ 8, t < 8`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology Metric Set Function
open scoped BigOperators TensorProduct Classical

namespace SymmetryPhysics.Topology.GeometricBordism.HPnMSpinCoh

open SymmetryPhysics.Topology.GeometricBordism
open SymmetryPhysics.Topology.GeometricBordism.ConeSuspCohomology
open SymmetryPhysics.Topology.GeometricBordism.HalfSmashKunneth
open SymmetryPhysics.Topology.GeometricBordism.KanLoop
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.MSpinCohomology
open SymmetryPhysics.Topology.GeometricBordism.MSpinSetup
open SymmetryPhysics.Topology.GeometricBordism.MSpinSpec
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.QuatProj
open SymmetryPhysics.Topology.GeometricBordism.ReducedSSetCohomology
open SymmetryPhysics.Topology.GeometricBordism.RelativeSteenrod
open SymmetryPhysics.Topology.GeometricBordism.SingSpectrum
open SymmetryPhysics.Topology.GeometricBordism.SpectrumCohomology
open SymmetryPhysics.Topology.GeometricBordism.StableHomotopy
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.Theta
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
open SymmetryPhysics.Topology.SteenrodA1Algebra
open SymmetryPhysics.Topology.AdamsExtGaugeGroups

/-! ### 1. Relative Cross-Product Naturality and Low-Degree `𝒜`-Action -/

lemma relCrossProd_natural_right {M Y₁ Y₂ : Type} [TopologicalSpace M] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {y₁ : Y₁} {y₂ : Y₂} (f : C(Y₁, Y₂)) (hf : f y₁ = y₂) {p q : ℕ}
    (a : topCohomology M p) (b : ReducedCohomology (topSSet Y₂) (topPt y₂) q) :
    topRelCohomologyMap (A := (Set.univ : Set M) ×ˢ ({y₁} : Set Y₁))
      (B := (Set.univ : Set M) ×ˢ ({y₂} : Set Y₂))
      (ContinuousMap.prodMap (ContinuousMap.id M) f)
      (fun _ h => ⟨trivial, by rw [Set.mem_singleton_iff]; change f _ = y₂; rw [Set.mem_singleton_iff.mp h.2, hf]⟩) (p + q)
      (relCrossProd y₂ a b) =
      relCrossProd y₁ a (reducedCohomologyMap (topSSetMap f) (topSSetMap_topPt f hf) q b) := by
  have hf_rel : Set.MapsTo f {y₁} {y₂} := fun _ h => by rw [Set.mem_singleton_iff] at h ⊢; rw [h, hf]
  have hpf : Set.MapsTo (ContinuousMap.prodMap (ContinuousMap.id M) f)
      ((Set.univ : Set M) ×ˢ ({y₁} : Set Y₁)) ((Set.univ : Set M) ×ˢ ({y₂} : Set Y₂)) :=
    fun _ h => ⟨trivial, by rw [Set.mem_singleton_iff]; change f _ = y₂; rw [Set.mem_singleton_iff.mp h.2, hf]⟩
  have h1 := topRelCohomologyMap_cupRelRight
    (A := (Set.univ : Set M) ×ˢ ({y₁} : Set Y₁)) (B := (Set.univ : Set M) ×ˢ ({y₂} : Set Y₂))
    (ContinuousMap.prodMap (ContinuousMap.id M) f) hpf
    (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) p a)
    (topRelCohomologyMap (A := (Set.univ : Set M) ×ˢ ({y₂} : Set Y₂)) (B := {y₂}) ⟨Prod.snd, continuous_snd⟩
      (fun _ h => h.2) q (reducedCohomologyEquivTopRel Y₂ y₂ q b))
  have h2 := topRelCohomologyMap_comp_eq_t
    (A := (Set.univ : Set M) ×ˢ ({y₁} : Set Y₁)) (B := (Set.univ : Set M) ×ˢ ({y₂} : Set Y₂)) (C := {y₂})
    (f := ContinuousMap.prodMap (ContinuousMap.id M) f) (g := ⟨Prod.snd, continuous_snd⟩)
    (h := f.comp ⟨Prod.snd, continuous_snd⟩) (hf := hpf) (hg := fun _ h => h.2)
    (hh := fun x h => by rw [Set.mem_singleton_iff]; change f x.2 = y₂; rw [Set.mem_singleton_iff.mp h.2, hf])
    (fun _ => rfl) q (reducedCohomologyEquivTopRel Y₂ y₂ q b)
  have h3 := topRelCohomologyMap_comp_eq_t
    (A := (Set.univ : Set M) ×ˢ ({y₁} : Set Y₁)) (B := {y₁}) (C := {y₂})
    (f := (⟨Prod.snd, continuous_snd⟩ : C(M × Y₁, Y₁))) (g := f) (h := f.comp ⟨Prod.snd, continuous_snd⟩)
    (hf := fun _ h => h.2) (hg := hf_rel)
    (hh := fun x h => by rw [Set.mem_singleton_iff]; change f x.2 = y₂; rw [Set.mem_singleton_iff.mp h.2, hf])
    (fun _ => rfl) q (reducedCohomologyEquivTopRel Y₂ y₂ q b)
  have hnat := reducedCohomologyEquivTopRel_natural f hf q b
  have hfst := topCohomologyMap_comp_eq_t (f := ContinuousMap.prodMap (ContinuousMap.id M) f)
    (g := ⟨Prod.fst, continuous_fst⟩) (h := ⟨Prod.fst, continuous_fst⟩) (fun _ => rfl) p a
  have hrhs : topRelCohomologyMap (A := (Set.univ : Set M) ×ˢ ({y₁} : Set Y₁))
      (B := (Set.univ : Set M) ×ˢ ({y₂} : Set Y₂))
      (ContinuousMap.prodMap (ContinuousMap.id M) f) hpf q
      (topRelCohomologyMap (A := (Set.univ : Set M) ×ˢ ({y₂} : Set Y₂)) (B := {y₂}) ⟨Prod.snd, continuous_snd⟩
        (fun _ h => h.2) q (reducedCohomologyEquivTopRel Y₂ y₂ q b)) =
      topRelCohomologyMap (A := (Set.univ : Set M) ×ˢ ({y₁} : Set Y₁)) (B := {y₁}) ⟨Prod.snd, continuous_snd⟩
        (fun _ h => h.2) q
        (reducedCohomologyEquivTopRel Y₁ y₁ q (reducedCohomologyMap (topSSetMap f) (topSSetMap_topPt f hf) q b)) :=
    h2.trans (h3.symm.trans (congrArg _ hnat.symm))
  dsimp only [relCrossProd, LinearMap.flip_apply, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  exact h1.trans (congrArg₂ (fun x y => cupRelRight _ _ x y) hfst hrhs)

private lemma relCrossProd_actA_monomial {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y] (y₀ : Y)
    {p P : ℕ} (aM : topCohomology M p) (hsqM : ∀ r, 0 < r → r ≤ P → ssetSq (topSSet M) p r aM = 0)
    (J : List ℕ) (hJ : J.sum ≤ P) (m : ℕ) (z : ReducedCohomology (topSSet Y) (topPt y₀) m) :
    relSteenrodAct (topSSet (M × Y)) (subspaceSubcomplex (M × Y) (Set.univ ×ˢ ({y₀} : Set Y)))
        J.sum (p + m) ⟨sqMonomial J, sqMonomial_mem_steenrodDeg J⟩ (relCrossProd y₀ aM z) =
      relCohomologyCast _ _ (by omega : p + (m + J.sum) = p + m + J.sum)
        (relCrossProd y₀ aM ((reducedCohomologyEquivTopRel Y y₀ (m + J.sum)).symm
          (relSteenrodAct (topSSet Y) (subspaceSubcomplex Y {y₀}) J.sum m
            ⟨sqMonomial J, sqMonomial_mem_steenrodDeg J⟩ (reducedCohomologyEquivTopRel Y y₀ m z)))) := by
  let S := topSSet (M × Y)
  let A := subspaceSubcomplex (M × Y) (Set.univ ×ˢ ({y₀} : Set Y))
  have hcast_eq : ∀ {m₁ m₂ : ℕ} (h : m₁ = m₂) (w : topRelCohomology Y {y₀} m₁),
      relCohomologyCast S A (congrArg (p + ·) h)
        (relCrossProd y₀ aM ((reducedCohomologyEquivTopRel Y y₀ m₁).symm w)) =
      relCrossProd y₀ aM ((reducedCohomologyEquivTopRel Y y₀ m₂).symm (relCohomologyCast _ _ h w)) := by
    rintro _ _ rfl _; rfl
  have hsq : ∀ (k : ℕ) (_ : k ≤ P) (n : ℕ) (w : ReducedCohomology (topSSet Y) (topPt y₀) n),
      relSq S A (p + n) k (relCrossProd y₀ aM w) =
        relCohomologyCast S A (by omega : p + (n + k) = p + n + k)
          (relCrossProd y₀ aM (reducedSq (topSSet Y) (topPt y₀) n k w)) := fun k hk n w => by
    rw [relCrossProd_sq_cartan, Finset.sum_eq_single (0 : Fin (k + 1))]
    · change relCohomologyCast S A _ (relCrossProd y₀ (ssetSq (topSSet M) p 0 aM)
        (reducedSq (topSSet Y) (topPt y₀) n (k - 0) w)) = _
      rw [ssetSq_zero]; rfl
    · intro r _ hr; rw [hsqM r.1 (Nat.pos_of_ne_zero (fun h => hr (Fin.ext h))) (by have := r.isLt; omega),
        map_zero, LinearMap.zero_apply, map_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  induction J generalizing m with
  | nil =>
    change relSteenrodAct S A 0 (p + m) ⟨1, one_mem_steenrodDeg⟩ _ =
      relCohomologyCast S A rfl (relCrossProd y₀ aM ((reducedCohomologyEquivTopRel Y y₀ (m + 0)).symm
        (relSteenrodAct _ _ 0 m ⟨1, one_mem_steenrodDeg⟩ _)))
    rw [relSteenrodAct_one, relSteenrodAct_one]
    exact (congrArg (relCrossProd y₀ aM) ((reducedCohomologyEquivTopRel Y y₀ m).symm_apply_apply z)).symm
  | cons k L ih =>
    have hsumL : k + L.sum ≤ P := by simpa [List.sum_cons] using hJ
    have hheq : ∀ {a : ℕ} (h : a = k + L.sum) (u : steenrodDeg a),
        u.1 = sqGen k * sqMonomial L →
        relSteenrodAct S A a (p + m) u (relCrossProd y₀ aM z) =
          relCohomologyCast S A (by omega : p + (m + a) = p + m + a)
            (relCrossProd y₀ aM ((reducedCohomologyEquivTopRel Y y₀ (m + a)).symm
              (relSteenrodAct (topSSet Y) (subspaceSubcomplex Y {y₀}) a m u (reducedCohomologyEquivTopRel Y y₀ m z)))) := by
      rintro _ rfl u hu
      have heq : u = ⟨sqGen k * sqMonomial L,
          mul_mem_steenrodDeg (sqGen_mem_steenrodDeg k) (sqMonomial_mem_steenrodDeg L)⟩ := Subtype.ext hu
      rw [heq,
        relSteenrodAct_mul S A k L.sum (p + m) ⟨sqGen k, sqGen_mem_steenrodDeg k⟩
          ⟨sqMonomial L, sqMonomial_mem_steenrodDeg L⟩ _,
        relSteenrodAct_mul _ _ k L.sum m ⟨sqGen k, sqGen_mem_steenrodDeg k⟩
          ⟨sqMonomial L, sqMonomial_mem_steenrodDeg L⟩ _,
        ih (by omega) m z hsq]
      have hstep : ∀ (n : ℕ) (h1 : p + n = p + m + L.sum) (h2 : n + k = m + (k + L.sum))
          (w : topRelCohomology Y {y₀} n),
          (show p + m + L.sum + k = p + m + (k + L.sum) by omega) ▸
            relSteenrodAct S A k (p + m + L.sum) ⟨sqGen k, sqGen_mem_steenrodDeg k⟩
              (relCohomologyCast S A h1 (relCrossProd y₀ aM ((reducedCohomologyEquivTopRel Y y₀ n).symm w))) =
          relCohomologyCast S A (by omega : p + (m + (k + L.sum)) = p + m + (k + L.sum))
            (relCrossProd y₀ aM ((reducedCohomologyEquivTopRel Y y₀ (m + (k + L.sum))).symm
              (h2 ▸ relSteenrodAct (topSSet Y) (subspaceSubcomplex Y {y₀}) k n ⟨sqGen k, sqGen_mem_steenrodDeg k⟩ w))) := by
        intro n h1 h2 w
        have htr1 : ∀ {a₁ a₂ : ℕ} (h : a₁ = a₂) (z' : RelCohomology S A a₁),
            h ▸ z' = relCohomologyCast S A h z' := by rintro _ _ rfl _; rfl
        have htr2 : ∀ {a₁ a₂ : ℕ} (h : a₁ = a₂) (z' : topRelCohomology Y {y₀} a₁),
            h ▸ z' = relCohomologyCast _ _ h z' := by rintro _ _ rfl _; rfl
        have hact_c : ∀ {a₁ a₂ : ℕ} (h : a₁ = a₂) (z' : RelCohomology S A a₁),
            relSteenrodAct S A k a₂ ⟨sqGen k, sqGen_mem_steenrodDeg k⟩ (relCohomologyCast S A h z') =
              relCohomologyCast S A (congrArg (· + k) h) (relSq S A a₁ k z') := by
          rintro a₁ _ rfl z'; exact relSteenrodAct_sqGen S A k a₁ z'
        have hred : reducedSq (topSSet Y) (topPt y₀) n k ((reducedCohomologyEquivTopRel Y y₀ n).symm w) =
            (reducedCohomologyEquivTopRel Y y₀ (n + k)).symm
              (relSteenrodAct (topSSet Y) (subspaceSubcomplex Y {y₀}) k n ⟨sqGen k, sqGen_mem_steenrodDeg k⟩ w) := by
          apply (reducedCohomologyEquivTopRel Y y₀ (n + k)).injective
          exact (reducedCohomologyEquivTopRel_sq y₀ n k _).trans
            ((congrArg (relSq _ _ n k) ((reducedCohomologyEquivTopRel Y y₀ n).apply_symm_apply w)).trans
              ((relSteenrodAct_sqGen _ _ k n w).symm.trans
                ((reducedCohomologyEquivTopRel Y y₀ (n + k)).apply_symm_apply _).symm))
        let w' := relSteenrodAct (topSSet Y) (subspaceSubcomplex Y {y₀}) k n ⟨sqGen k, sqGen_mem_steenrodDeg k⟩ w
        have h3 : ∀ {a₁ a₂ a₃ a₄ b₁ : ℕ} (ha : a₁ = a₂) (hb : a₂ = a₃) (hc : a₃ = a₄) (hd : a₁ = b₁) (he : b₁ = a₄)
            (x : RelCohomology S A a₁),
            relCohomologyCast S A hc (relCohomologyCast S A hb (relCohomologyCast S A ha x)) =
              relCohomologyCast S A he (relCohomologyCast S A hd x) := by
          rintro _ _ _ _ _ rfl rfl rfl rfl _ _; rfl
        refine (htr1 _ _).trans ?_
        refine (congrArg (relCohomologyCast S A _) (hact_c h1 _)).trans ?_
        refine (congrArg (relCohomologyCast S A _) (congrArg (relCohomologyCast S A _) (hsq k (by omega) n _))).trans ?_
        refine (congrArg (relCohomologyCast S A _) (congrArg (relCohomologyCast S A _)
          (congrArg (relCohomologyCast S A _) (congrArg (relCrossProd y₀ aM) hred)))).trans ?_
        exact (h3 _ _ _ _ _ _).trans <|
          (congrArg (relCohomologyCast S A _) (hcast_eq h2 w')).trans <|
          congrArg (relCohomologyCast S A _) (congrArg (relCrossProd y₀ aM)
            (congrArg (reducedCohomologyEquivTopRel Y y₀ _).symm (htr2 h2 w').symm))
      exact hstep (m + L.sum) (by omega) (by omega) _
    exact hheq List.sum_cons ⟨sqMonomial (k :: L), sqMonomial_mem_steenrodDeg (k :: L)⟩ (sqMonomial_cons k L)

lemma relCrossProd_actA_of_sq_zero {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y] (y₀ : Y)
    {p q P : ℕ} (aM : topCohomology M p) (hsqM : ∀ r, 0 < r → r ≤ P → ssetSq (topSSet M) p r aM = 0)
    (b : ReducedCohomology (topSSet Y) (topPt y₀) q)
    (d : ℕ) (hd : d ≤ P) (α : steenrodDeg d) :
    topRelSteenrodAct (M × Y) (Set.univ ×ˢ ({y₀} : Set Y)) d (p + q) α (relCrossProd y₀ aM b) =
      relCohomologyCast _ _ (by omega : p + (q + d) = p + q + d)
        (relCrossProd y₀ aM ((reducedCohomologyEquivTopRel Y y₀ (q + d)).symm
          (topRelSteenrodAct Y {y₀} d q α (reducedCohomologyEquivTopRel Y y₀ q b)))) := by
  let S := topSSet (M × Y)
  let A := subspaceSubcomplex (M × Y) (Set.univ ×ˢ ({y₀} : Set Y))
  have hrep := (admissibleBasis d).sum_repr α
  change relSteenrodAct S A d (p + q) α (relCrossProd y₀ aM b) =
    relCohomologyCast S A (by omega : p + (q + d) = p + q + d)
      (relCrossProd y₀ aM ((reducedCohomologyEquivTopRel Y y₀ (q + d)).symm
        (relSteenrodAct (topSSet Y) (subspaceSubcomplex Y {y₀}) d q α (reducedCohomologyEquivTopRel Y y₀ q b))))
  rw [← hrep, map_sum, LinearMap.sum_apply, map_sum, LinearMap.sum_apply, map_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun J _ => ?_
  rw [map_smul, LinearMap.smul_apply, map_smul, LinearMap.smul_apply, map_smul, map_smul, map_smul]
  congr 1
  have hJ : J.1.sum = d := J.2.2
  have hbas : ∀ {r : ℕ} (hr : J.1.sum = r) (u : steenrodDeg r), u.1 = sqMonomial J.1 →
      relSteenrodAct S A r (p + q) u (relCrossProd y₀ aM b) =
        relCohomologyCast S A (by omega : p + (q + r) = p + q + r)
          (relCrossProd y₀ aM ((reducedCohomologyEquivTopRel Y y₀ (q + r)).symm
            (relSteenrodAct (topSSet Y) (subspaceSubcomplex Y {y₀}) r q u (reducedCohomologyEquivTopRel Y y₀ q b)))) := by
    rintro _ rfl u hu
    rw [show u = ⟨sqMonomial J.1, sqMonomial_mem_steenrodDeg J.1⟩ from Subtype.ext hu]
    exact relCrossProd_actA_monomial y₀ aM hsqM J.1 (by omega) q b
  exact hbas hJ (admissibleBasis d J) (by simp [admissibleBasis])

/-! ### 2. Transition Stability for `(ℍℙ^n)_+ ∧ MSpin` -/

private lemma suspHalfSmash_reducedCoh_bijective (M Y : Type) [TopologicalSpace M] [CompactSpace M] [T2Space M]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (y₀ : Y) (m : ℕ) :
    Function.Bijective (reducedCohomologyMap (topSSetMap (suspHalfSmashToHalfSmashSusp M Y y₀))
      (topSSetMap_topPt (suspHalfSmashToHalfSmashSusp M Y y₀)
        (x₀ := suspBasepoint (halfSmashBasepoint M Y y₀))
        (y₀ := halfSmashBasepoint M (ReducedSuspension Y y₀) (suspBasepoint y₀)) rfl) m) := by
  let e := suspHalfSmashHomeo M Y y₀
  have hbase : e.symm (halfSmashBasepoint M (ReducedSuspension Y y₀) (suspBasepoint y₀)) =
      suspBasepoint (halfSmashBasepoint M Y y₀) := e.symm_apply_eq.mpr rfl
  let g : C(HalfSmash M (ReducedSuspension Y y₀) (suspBasepoint y₀),
      ReducedSuspension (HalfSmash M Y y₀) (halfSmashBasepoint M Y y₀)) := ⟨e.symm, e.symm.continuous⟩
  have hinv : reducedCohomologyMap (topSSetMap g) (topSSetMap_topPt g hbase) m ∘
      reducedCohomologyMap (topSSetMap (suspHalfSmashToHalfSmashSusp M Y y₀))
        (topSSetMap_topPt (suspHalfSmashToHalfSmashSusp M Y y₀)
          (x₀ := suspBasepoint (halfSmashBasepoint M Y y₀))
          (y₀ := halfSmashBasepoint M (ReducedSuspension Y y₀) (suspBasepoint y₀)) rfl) m = id := funext fun z =>
    Submodule.Quotient.induction_on _ z fun α => congrArg (reducedCohomologyMk _ _ _) (Subtype.ext (funext fun s =>
      congrArg α.1 (((TopCat.of _).toSSetObjEquiv _).injective (by ext u; exact e.apply_symm_apply _))))
  have hinv' : reducedCohomologyMap (topSSetMap (suspHalfSmashToHalfSmashSusp M Y y₀))
      (topSSetMap_topPt (suspHalfSmashToHalfSmashSusp M Y y₀)
        (x₀ := suspBasepoint (halfSmashBasepoint M Y y₀))
        (y₀ := halfSmashBasepoint M (ReducedSuspension Y y₀) (suspBasepoint y₀)) rfl) m ∘
      reducedCohomologyMap (topSSetMap g) (topSSetMap_topPt g hbase) m = id := funext fun z =>
    Submodule.Quotient.induction_on _ z fun α => congrArg (reducedCohomologyMk _ _ _) (Subtype.ext (funext fun s =>
      congrArg α.1 (((TopCat.of _).toSSetObjEquiv _).injective (by ext u; exact e.symm_apply_apply _))))
  exact Function.bijective_iff_has_inverse.mpr ⟨_, congrFun hinv, congrFun hinv'⟩

private lemma halfSmashSpectrum_structMap_reducedCoh (M : Type) [TopologicalSpace M] (E : Spectrum) (k m : ℕ)
    (z : ReducedCohomology (topSSet ((halfSmashSpectrum M E).space (k + 1)))
      (topPt ((halfSmashSpectrum M E).base (k + 1))) m) :
    reducedCohomologyMap (topSSetMap ((halfSmashSpectrum M E).structMap k))
        (topSSetMap_topPt _ ((halfSmashSpectrum M E).structMap_base k)) m z =
      reducedCohomologyMap (topSSetMap (suspHalfSmashToHalfSmashSusp M (E.space k) (E.base k)))
          (topSSetMap_topPt (suspHalfSmashToHalfSmashSusp M (E.space k) (E.base k))
            (x₀ := suspBasepoint (halfSmashBasepoint M (E.space k) (E.base k)))
            (y₀ := halfSmashBasepoint M (ReducedSuspension (E.space k) (E.base k)) (suspBasepoint (E.base k))) rfl) m
        (reducedCohomologyMap (topSSetMap (halfSmashMap (ContinuousMap.id M) (E.structMap k) (E.structMap_base k)))
          (topSSetMap_topPt _ (halfSmashMap_basepoint _ _ _)) m z) :=
  Submodule.Quotient.induction_on _ z fun _ => rfl

lemma halfSmashRelCohEquiv_apply_eq {M Y : Type} [TopologicalSpace M] [TopologicalSpace Y]
    {y₀ : Y} (c : PointedCollar Y y₀) (m : ℕ)
    (z : topRelCohomology (HalfSmash M Y y₀) {halfSmashBasepoint M Y y₀} m) :
    halfSmashRelCohEquiv M c m z =
      topRelCohomologyMap (A := (Set.univ : Set M) ×ˢ ({y₀} : Set Y)) (B := {halfSmashBasepoint M Y y₀})
        ⟨fun p => halfSmashMk p.1 p.2, continuous_halfSmashMk⟩
        (fun _ h => by change halfSmashMk _ _ = _; rw [Set.mem_singleton_iff.mp h.2, halfSmashMk_base]) m z := rfl

private lemma halfSmashMap_kunneth_bijective {M Y₁ Y₂ : Type} [TopologicalSpace M]
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] {y₁ : Y₁} {y₂ : Y₂}
    (dM : ℕ) [ChartedSpace (EuclideanSpace ℝ (Fin dM)) M] [CompactSpace M] [T2Space M]
    [CompactSpace Y₁] [T2Space Y₁] [CompactSpace Y₂] [T2Space Y₂]
    (c₁ : PointedCollar Y₁ y₁) (c₂ : PointedCollar Y₂ y₂)
    (f : C(Y₁, Y₂)) (hf : f y₁ = y₂) (m : ℕ)
    (hf_bij : ∀ j ≤ m, Function.Bijective (reducedCohomologyMap (topSSetMap f) (topSSetMap_topPt f hf) j)) :
    Function.Bijective (reducedCohomologyMap (topSSetMap (halfSmashMap (ContinuousMap.id M) f hf))
      (topSSetMap_topPt _ (halfSmashMap_basepoint _ _ _)) m) := by
  let e2 := halfSmashKunnethEquiv dM M Y₂ c₂ m
  let e1 := halfSmashKunnethEquiv dM M Y₁ c₁ m
  let diag : (∀ i : Fin (m + 1), topCohomology M i.1 ⊗[ZMod 2] ReducedCohomology (topSSet Y₂) (topPt y₂) (m - i.1)) →
      (∀ i : Fin (m + 1), topCohomology M i.1 ⊗[ZMod 2] ReducedCohomology (topSSet Y₁) (topPt y₁) (m - i.1)) :=
    fun v i => TensorProduct.map LinearMap.id (reducedCohomologyMap (topSSetMap f) (topSSetMap_topPt f hf) (m - i.1)) (v i)
  have hdiag_bij : Function.Bijective diag := by
    have hi : ∀ i : Fin (m + 1), Function.Bijective (TensorProduct.map (LinearMap.id (R := ZMod 2) (M := topCohomology M i.1))
        (reducedCohomologyMap (topSSetMap f) (topSSetMap_topPt f hf) (m - i.1))) := fun i =>
      (TensorProduct.congr (LinearEquiv.refl (ZMod 2) (topCohomology M i.1))
        (LinearEquiv.ofBijective _ (hf_bij (m - i.1) (Nat.sub_le m i.1)))).bijective
    exact ⟨fun u v h => funext fun i => (hi i).1 (congrFun h i),
      fun w => ⟨fun i => ((hi i).2 (w i)).choose, funext fun i => ((hi i).2 (w i)).choose_spec⟩⟩
  have hpf : Set.MapsTo (ContinuousMap.prodMap (ContinuousMap.id M) f)
      ((Set.univ : Set M) ×ˢ ({y₁} : Set Y₁)) ((Set.univ : Set M) ×ˢ ({y₂} : Set Y₂)) :=
    fun x h => ⟨trivial, by rw [Set.mem_singleton_iff]; change f x.2 = y₂; rw [Set.mem_singleton_iff.mp h.2, hf]⟩
  have hcomm : ∀ v, reducedCohomologyMap (topSSetMap (halfSmashMap (ContinuousMap.id M) f hf))
      (topSSetMap_topPt _ (halfSmashMap_basepoint _ _ _)) m (e2 v) = e1 (diag v) := fun v => by
    apply (reducedCohomologyEquivTopRel _ _ m).injective
    apply (halfSmashRelCohEquiv M c₁ m).injective
    rw [reducedCohomologyEquivTopRel_natural (halfSmashMap (ContinuousMap.id M) f hf) (halfSmashMap_basepoint _ _ _)]
    have hhm : Set.MapsTo (halfSmashMap (ContinuousMap.id M) f hf)
        {halfSmashBasepoint M Y₁ y₁} {halfSmashBasepoint M Y₂ y₂} :=
      fun _ h => by rw [Set.mem_singleton_iff] at h ⊢; rw [h]; exact halfSmashMap_basepoint _ _ _
    have hl : ∀ z : topRelCohomology (HalfSmash M Y₂ y₂) {halfSmashBasepoint M Y₂ y₂} m,
        halfSmashRelCohEquiv M c₁ m (topRelCohomologyMap (halfSmashMap (ContinuousMap.id M) f hf) hhm m z) =
        topRelCohomologyMap (ContinuousMap.prodMap (ContinuousMap.id M) f) hpf m (halfSmashRelCohEquiv M c₂ m z) := fun z => by
      rw [halfSmashRelCohEquiv_apply_eq, halfSmashRelCohEquiv_apply_eq]
      let q1 : C(M × Y₁, HalfSmash M Y₁ y₁) := ⟨fun p => halfSmashMk p.1 p.2, continuous_halfSmashMk⟩
      let q2 : C(M × Y₂, HalfSmash M Y₂ y₂) := ⟨fun p => halfSmashMk p.1 p.2, continuous_halfSmashMk⟩
      have hq1 : Set.MapsTo q1 ((Set.univ : Set M) ×ˢ ({y₁} : Set Y₁)) {halfSmashBasepoint M Y₁ y₁} :=
        fun _ h => by change halfSmashMk _ _ = _; rw [Set.mem_singleton_iff.mp h.2, halfSmashMk_base]
      have hq2 : Set.MapsTo q2 ((Set.univ : Set M) ×ˢ ({y₂} : Set Y₂)) {halfSmashBasepoint M Y₂ y₂} :=
        fun _ h => by change halfSmashMk _ _ = _; rw [Set.mem_singleton_iff.mp h.2, halfSmashMk_base]
      have hcomp_eq : ∀ p : M × Y₁, q2 ((ContinuousMap.prodMap (ContinuousMap.id M) f) p) =
          (halfSmashMap (ContinuousMap.id M) f hf) (q1 p) := fun _ => rfl
      have hhh : Set.MapsTo ((halfSmashMap (ContinuousMap.id M) f hf).comp q1)
          ((Set.univ : Set M) ×ˢ ({y₁} : Set Y₁)) {halfSmashBasepoint M Y₂ y₂} :=
        fun _ h => hhm (hq1 h)
      have hL := topRelCohomologyMap_comp_eq_t
        (A := (Set.univ : Set M) ×ˢ ({y₁} : Set Y₁)) (B := {halfSmashBasepoint M Y₁ y₁}) (C := {halfSmashBasepoint M Y₂ y₂})
        (f := q1) (g := halfSmashMap (ContinuousMap.id M) f hf) (h := (halfSmashMap (ContinuousMap.id M) f hf).comp q1)
        (hf := hq1) (hg := hhm) (hh := hhh) (fun _ => rfl) m z
      have hR := topRelCohomologyMap_comp_eq_t
        (A := (Set.univ : Set M) ×ˢ ({y₁} : Set Y₁)) (B := (Set.univ : Set M) ×ˢ ({y₂} : Set Y₂)) (C := {halfSmashBasepoint M Y₂ y₂})
        (f := ContinuousMap.prodMap (ContinuousMap.id M) f) (g := q2) (h := (halfSmashMap (ContinuousMap.id M) f hf).comp q1)
        (hf := hpf) (hg := hq2) (hh := hhh) hcomp_eq m z
      exact hL.trans hR.symm
    have he2 : halfSmashRelCohEquiv M c₂ m (reducedCohomologyEquivTopRel _ _ m (e2 v)) = relKunnethMap M Y₂ y₂ m v := by
      dsimp only [e2, halfSmashKunnethEquiv, LinearEquiv.trans_apply]; simp
    have he1 : halfSmashRelCohEquiv M c₁ m (reducedCohomologyEquivTopRel _ _ m (e1 (diag v))) = relKunnethMap M Y₁ y₁ m (diag v) := by
      dsimp only [e1, halfSmashKunnethEquiv, LinearEquiv.trans_apply]; simp
    rw [hl _, he2, he1]
    simp only [relKunnethMap, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, map_sum,
      LinearEquiv.coe_toLinearMap]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [topRelCohomologyMap_cast_eq]; congr 1
    dsimp only [diag]
    induction v i using TensorProduct.induction_on with
    | zero => simp
    | tmul a b => simpa using relCrossProd_natural_right f hf a b
    | add x y hx hy => simp [map_add, hx, hy]
  have hfun : (reducedCohomologyMap (topSSetMap (halfSmashMap (ContinuousMap.id M) f hf))
      (topSSetMap_topPt _ (halfSmashMap_basepoint _ _ _)) m : _ → _) = e1 ∘ diag ∘ e2.symm :=
    funext fun y => by simpa [LinearEquiv.apply_symm_apply] using hcomm (e2.symm y)
  rw [hfun]; exact e1.bijective.comp (hdiag_bij.comp e2.symm.bijective)

private lemma mspin_structMap_reducedCoh_bijective (k : ℕ) (hk : 8 ≤ k) (j : ℕ) (hj : j < k + 9) :
    Function.Bijective (reducedCohomologyMap (topSSetMap (mspinSpectrum.structMap k))
      (topSSetMap_topPt _ (mspinSpectrum.structMap_base k)) j) := by
  let θk := mspinSpectrumData.theta k
  let θk1 := mspinSpectrumData.theta (k + 1)
  have : CompactSpace (mspinSpectrum.space k) := (mtheta_compact_t2 θk).1
  have : T2Space (mspinSpectrum.space k) := (mtheta_compact_t2 θk).2
  let ck : PointedCollar (mspinSpectrum.space k) (mspinSpectrum.base k) :=
    thomPointedCollar θk.tautBundle θk.continuous_norm
  by_cases hjk : k + 1 ≤ j
  · obtain ⟨d, rfl⟩ : ∃ d, j = d + k + 1 := ⟨j - (k + 1), by omega⟩
    have hms := mspin_seqLoopCohStep_bijective k hk d (by omega)
    have hcs := coneSuspCohMap_bijective ck (d + k)
    have hfac : (reducedCohomologyMap (topSSetMap (mspinSpectrum.structMap k))
        (topSSetMap_topPt _ (mspinSpectrum.structMap_base k)) (d + k + 1) : _ → _) =
        (LinearEquiv.ofBijective _ hcs).symm ∘
          seqLoopCohStep (singSpectrum mspinSpectrum).space (singSpectrum mspinSpectrum).base
            (singSpectrum mspinSpectrum).structMap (singSpectrum mspinSpectrum).structMap_base d k ∘
          gradCast (by omega : d + k + 1 = d + (k + 1)) := funext fun y =>
      hcs.1 <|
        ((seqLoopCohStep_singSpectrum_eq mspinSpectrum d k (gradCast (by omega : d + k + 1 = d + (k + 1)) y)).trans <|
          congrArg (coneSuspCohMap (mspinSpectrum.space k) (mspinSpectrum.base k) (d + k)) <|
            congrArg (reducedCohomologyMap (topSSetMap (mspinSpectrum.structMap k))
              (topSSetMap_topPt _ (mspinSpectrum.structMap_base k)) (d + k + 1)) <|
              gradCast_trans _ _ y).symm.trans
        ((LinearEquiv.ofBijective _ hcs).apply_symm_apply _).symm
    rw [hfac]; exact (LinearEquiv.ofBijective _ hcs).symm.bijective.comp (hms.comp (gradCast _).bijective)
  · have hsub1 : Subsingleton (ReducedCohomology (topSSet (mspinSpectrum.space (k + 1)))
        (topPt (mspinSpectrum.base (k + 1))) j) := mtheta_reducedCoh_lt_subsingleton θk1 (by omega)
    have hsub2 : Subsingleton (ReducedCohomology (topSSet (ReducedSuspension (mspinSpectrum.space k) (mspinSpectrum.base k)))
        (topPt (suspBasepoint (mspinSpectrum.base k))) j) := by
      cases j with
      | zero => exact susp_reducedCoh_zero_subsingleton (mspinSpectrum.space k) (mspinSpectrum.base k)
      | succ j' =>
        have : Subsingleton (ReducedCohomology (topSSet (mspinSpectrum.space k)) (topPt (mspinSpectrum.base k)) j') :=
          mtheta_reducedCoh_lt_subsingleton θk (by omega : j' < k)
        exact (LinearEquiv.ofBijective _ (coneSuspCohMap_bijective ck j')).toEquiv.subsingleton
    exact ⟨fun _ _ _ => hsub1.elim _ _, fun y => ⟨0, hsub2.elim _ y⟩⟩

lemma hpSmashMSpin_seqLoopCohStep_bijective (n k : ℕ) (hk : 8 ≤ k) (t : ℕ) (ht : t < 8) :
    Function.Bijective (seqLoopCohStep (singSpectrum (hpSmashMSpinSpectrum n)).space
      (singSpectrum (hpSmashMSpinSpectrum n)).base (singSpectrum (hpSmashMSpinSpectrum n)).structMap
      (singSpectrum (hpSmashMSpinSpectrum n)).structMap_base t k) := by
  let M := QuatProjManifold n
  let θk := mspinSpectrumData.theta k
  let θk1 := mspinSpectrumData.theta (k + 1)
  have : CompactSpace (mspinSpectrum.space k) := (mtheta_compact_t2 θk).1
  have : T2Space (mspinSpectrum.space k) := (mtheta_compact_t2 θk).2
  have : CompactSpace (mspinSpectrum.space (k + 1)) := (mtheta_compact_t2 θk1).1
  have : T2Space (mspinSpectrum.space (k + 1)) := (mtheta_compact_t2 θk1).2
  have : T2Space (ReducedSuspension (mspinSpectrum.space k) (mspinSpectrum.base k)) :=
    t2Space_of_collapseClosed
      ((isClosed_singleton.preimage continuous_fst).union
        ((isClosed_singleton.preimage continuous_snd).union (isClosed_singleton.preimage continuous_snd)))
      (fun _ _ => Iff.rfl)
  have : CompactSpace (ReducedSuspension (mspinSpectrum.space k) (mspinSpectrum.base k)) :=
    inferInstanceAs (CompactSpace (Quotient _))
  let ck : PointedCollar (mspinSpectrum.space k) (mspinSpectrum.base k) :=
    thomPointedCollar θk.tautBundle θk.continuous_norm
  let ck1 : PointedCollar (mspinSpectrum.space (k + 1)) (mspinSpectrum.base (k + 1)) :=
    thomPointedCollar θk1.tautBundle θk1.continuous_norm
  have : T2Space (HalfSmash M (mspinSpectrum.space k) (mspinSpectrum.base k)) :=
    t2Space_of_collapseClosed (s := halfSmashSetoid M (mspinSpectrum.space k) (mspinSpectrum.base k))
      (A := Set.ofPred (isHalfSmashBase (mspinSpectrum.base k)))
      (isClosed_sum_iff.mpr ⟨isClosed_singleton.preimage continuous_snd, isClosed_univ⟩) (fun _ _ => Iff.rfl)
  have hstep_eq : (seqLoopCohStep (singSpectrum (hpSmashMSpinSpectrum n)).space
      (singSpectrum (hpSmashMSpinSpectrum n)).base (singSpectrum (hpSmashMSpinSpectrum n)).structMap
      (singSpectrum (hpSmashMSpinSpectrum n)).structMap_base t k : _ → _) =
      coneSuspCohMap (HalfSmash M (mspinSpectrum.space k) (mspinSpectrum.base k))
          (halfSmashBasepoint M (mspinSpectrum.space k) (mspinSpectrum.base k)) (t + k) ∘
        reducedCohomologyMap (topSSetMap (suspHalfSmashToHalfSmashSusp M (mspinSpectrum.space k) (mspinSpectrum.base k)))
          (topSSetMap_topPt (suspHalfSmashToHalfSmashSusp M (mspinSpectrum.space k) (mspinSpectrum.base k))
            (x₀ := suspBasepoint (halfSmashBasepoint M (mspinSpectrum.space k) (mspinSpectrum.base k)))
            (y₀ := halfSmashBasepoint M (ReducedSuspension (mspinSpectrum.space k) (mspinSpectrum.base k))
              (suspBasepoint (mspinSpectrum.base k))) rfl) (t + k + 1) ∘
        reducedCohomologyMap (topSSetMap (halfSmashMap (ContinuousMap.id M) (mspinSpectrum.structMap k) (mspinSpectrum.structMap_base k)))
          (topSSetMap_topPt _ (halfSmashMap_basepoint _ _ _)) (t + k + 1) ∘
        gradCast (by omega) := funext fun x =>
    (seqLoopCohStep_singSpectrum_eq (hpSmashMSpinSpectrum n) t k x).trans <|
      congrArg (coneSuspCohMap _ _ (t + k))
        (halfSmashSpectrum_structMap_reducedCoh M mspinSpectrum k (t + k + 1) (gradCast (by omega) x))
  rw [hstep_eq]
  exact (coneSuspCohMap_bijective (halfSmashPointedCollar M ck) (t + k)).comp
    ((suspHalfSmash_reducedCoh_bijective M (mspinSpectrum.space k) (mspinSpectrum.base k) (t + k + 1)).comp
      ((halfSmashMap_kunneth_bijective (4 * n) (suspPointedCollar ck) ck1 (mspinSpectrum.structMap k)
          (mspinSpectrum.structMap_base k) (t + k + 1)
          (fun j hj => mspin_structMap_reducedCoh_bijective k hk j (by omega))).comp (gradCast _).bijective))

lemma hpSmashMSpin_eval8_bijective (n t : ℕ) (ht : t < 8) :
    Function.Bijective ((spectrumEvalAHom (hpSmashMSpinSpectrum n) 8).toFun t) :=
  (reducedCohomologyEquivTopRel _ _ (t + 8)).bijective.comp
    (seqLoopCoh_eval_bijective_of_eventually_bijective t 8 fun k hk => hpSmashMSpin_seqLoopCohStep_bijective n k hk t ht)

/-- Direct-sum `𝒜(1)`-module `𝔽₂ ⊕ Σ⁴ 𝔽₂` modeling `H^*((ℍℙ^n)_+ ∧ MSpin; 𝔽₂)` below degree `8`. -/
abbrev hpA1Mod : GradedA1Module := directSumA1 trivialA1Module (suspend 4 trivialA1Module)

lemma tensor_subsingleton_of_left_or_right {U V : Type} [AddCommGroup U] [Module (ZMod 2) U]
    [AddCommGroup V] [Module (ZMod 2) V] (h : Subsingleton U ∨ Subsingleton V) : Subsingleton (U ⊗[ZMod 2] V) :=
  ⟨fun a b => by
    have hz : ∀ z : U ⊗[ZMod 2] V, z = 0 := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => rfl
      | tmul u v =>
        rcases h with hU | hV
        · rw [Subsingleton.elim u 0, TensorProduct.zero_tmul]
        · rw [Subsingleton.elim v 0, TensorProduct.tmul_zero]
      | add _ _ hx hy => rw [hx, hy, add_zero]
    rw [hz a, hz b]⟩

lemma hpSmash_rhs_bijective {Y : Type} [TopologicalSpace Y] (y₀ : Y) (n t : ℕ)
    (hsub_other : ∀ i : Fin (t + 8 + 1), i ≠ ⟨0, Nat.zero_lt_succ _⟩ → ¬ (i = ⟨4, by omega⟩ ∧ 4 ≤ t) →
      Subsingleton (topCohomology (QuatProjManifold n) i.1 ⊗[ZMod 2] ReducedCohomology (topSSet Y) (topPt y₀) (t + 8 - i.1)))
    (e0 : (a1Compl t ⊗[ZMod 2] hpA1Mod.carrier (t - t)) ≃ₗ[ZMod 2]
      topCohomology (QuatProjManifold n) 0 ⊗[ZMod 2] ReducedCohomology (topSSet Y) (topPt y₀) (t + 8 - 0))
    (e4 : ∀ (_ : 4 ≤ t), (a1Compl (t - 4) ⊗[ZMod 2] hpA1Mod.carrier (t - (t - 4))) ≃ₗ[ZMod 2]
      topCohomology (QuatProjManifold n) 4 ⊗[ZMod 2] ReducedCohomology (topSSet Y) (topPt y₀) (t + 8 - 4)) :
    Function.Bijective (fun (y : InduceCarrier hpA1Mod t) (i : Fin (t + 8 + 1)) =>
      (if hi0 : i = ⟨0, Nat.zero_lt_succ _⟩ then hi0 ▸ e0 (y ⟨t, Nat.lt_succ_self t⟩)
       else if hi4 : i = ⟨4, by omega⟩ ∧ 4 ≤ t then hi4.1 ▸ e4 hi4.2 (y ⟨t - 4, Nat.lt_succ_of_le (Nat.sub_le t 4)⟩)
       else 0 : topCohomology (QuatProjManifold n) i.1 ⊗[ZMod 2] ReducedCohomology (topSSet Y) (topPt y₀) (t + 8 - i.1))) := by
  let i0 : Fin (t + 8 + 1) := ⟨0, Nat.zero_lt_succ _⟩
  let i4 : Fin (t + 8 + 1) := ⟨4, by omega⟩
  have hi04 : i0 ≠ i4 := fun h => by have : (0 : ℕ) = 4 := congrArg Fin.val h; omega
  have hx_zero : ∀ (x : InduceCarrier hpA1Mod t) (r : Fin (t + 1)), r.1 ≠ t → ¬ (4 ≤ t ∧ r.1 = t - 4) →
      x r = (0 : a1Compl r.1 ⊗[ZMod 2] hpA1Mod.carrier (t - r.1)) := fun x r hrt hr4 =>
    @Subsingleton.elim _ (tensor_subsingleton_of_left_or_right (Or.inr ⟨fun _ _ => Prod.ext
      (funext fun ⟨h0⟩ => False.elim (hrt (by have := r.isLt; omega)))
      (funext fun ⟨hge⟩ => funext fun ⟨h4⟩ => False.elim (hr4 ⟨by omega, by omega⟩))⟩)) (x r)
      (0 : a1Compl r.1 ⊗[ZMod 2] hpA1Mod.carrier (t - r.1))
  refine ⟨fun x₁ x₂ h => funext fun r => ?_, fun y => ?_⟩
  · by_cases hrt : r.1 = t
    · obtain rfl : r = ⟨t, Nat.lt_succ_self t⟩ := Fin.ext hrt
      have h0 := congrFun h i0; dsimp only at h0; rw [dif_pos rfl, dif_pos rfl] at h0; exact e0.injective h0
    · by_cases h4t : 4 ≤ t ∧ r.1 = t - 4
      · obtain ⟨h4t, hr4⟩ := h4t; obtain rfl : r = ⟨t - 4, Nat.lt_succ_of_le (Nat.sub_le t 4)⟩ := Fin.ext hr4
        have h4 := congrFun h i4; dsimp only at h4
        rw [dif_neg hi04.symm, dif_neg hi04.symm, dif_pos ⟨rfl, h4t⟩, dif_pos ⟨rfl, h4t⟩] at h4
        exact (e4 h4t).injective h4
      · rw [hx_zero x₁ r hrt h4t, hx_zero x₂ r hrt h4t]
  · let v0 := e0.symm (y i0)
    by_cases h4t : 4 ≤ t
    · let v4 := (e4 h4t).symm (y i4)
      refine ⟨induceSingleVec hpA1Mod t le_rfl v0 + induceSingleVec hpA1Mod (t - 4) (Nat.sub_le t 4) v4, funext fun i => ?_⟩
      dsimp only
      by_cases hi0 : i = i0
      · rw [dif_pos hi0]; subst hi0
        have hx0 : (induceSingleVec hpA1Mod t le_rfl v0 + induceSingleVec hpA1Mod (t - 4) (Nat.sub_le t 4) v4) ⟨t, Nat.lt_succ_self t⟩ = v0 := by
          change induceSingleVec hpA1Mod t le_rfl v0 ⟨t, Nat.lt_succ_self t⟩ + induceSingleVec hpA1Mod (t - 4) _ v4 ⟨t, Nat.lt_succ_self t⟩ = _
          rw [induceSingleVec_apply_same, induceSingleVec_apply_ne hpA1Mod _ _ _ (show t ≠ t - 4 by omega), add_zero]
        rw [hx0]; exact e0.apply_symm_apply _
      · rw [dif_neg hi0]
        by_cases hi4 : i = i4
        · rw [dif_pos ⟨hi4, h4t⟩]; subst hi4
          have hx4 : (induceSingleVec hpA1Mod t le_rfl v0 + induceSingleVec hpA1Mod (t - 4) (Nat.sub_le t 4) v4) ⟨t - 4, Nat.lt_succ_of_le (Nat.sub_le t 4)⟩ = v4 := by
            change induceSingleVec hpA1Mod t le_rfl v0 ⟨t - 4, Nat.lt_succ_of_le (Nat.sub_le t 4)⟩ + induceSingleVec hpA1Mod (t - 4) _ v4 ⟨t - 4, Nat.lt_succ_of_le (Nat.sub_le t 4)⟩ = _
            rw [induceSingleVec_apply_ne hpA1Mod _ _ _ (show t - 4 ≠ t by omega), induceSingleVec_apply_same, zero_add]
          rw [hx4]; exact (e4 h4t).apply_symm_apply _
        · rw [dif_neg (fun h => hi4 h.1)]; exact @Subsingleton.elim _ (hsub_other i hi0 (fun h => hi4 h.1)) _ _
    · refine ⟨induceSingleVec hpA1Mod t le_rfl v0, funext fun i => ?_⟩
      dsimp only
      by_cases hi0 : i = i0
      · rw [dif_pos hi0]; subst hi0; rw [induceSingleVec_apply_same]; exact e0.apply_symm_apply _
      · rw [dif_neg hi0, dif_neg (fun h => h4t h.2)]; exact @Subsingleton.elim _ (hsub_other i hi0 (fun h => h4t h.2)) _ _

end SymmetryPhysics.Topology.GeometricBordism.HPnMSpinCoh
