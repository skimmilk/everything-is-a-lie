/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.ModPKZLow

/-!
# Eilenberg-Restricted Serre Spectral Sequence and Odd-Primary `K(ℤ, 3)` Cohomology

Provides the multiplicative spectral sequence tools and the `K(ℤ, 3)` base step for odd-primary
`K(ℤ, m)` cohomology:

1. **Multiplicative page helpers (`pageIso_eMul`, `dPage_eMul`, `dPage_inj_of_span_one_ne_zero`,
   `base_subsingleton_of_acyclic_diff_zero`):** general Leibniz rule on `E_r` and vanishing criteria.
2. **Restricted Eilenberg path–loop fibration (`eilenbergPullbackTriv`, `emPathEilenbergProj`):**
   pulls back `emPathTrivialFibration ℤ m` over `eilenbergSub (K(ℤ, m + 1)) b₀ (m + 1)`, inheriting
   trivial mod-`p` monodromy and vanishing of `E_1^{r, q}` for all `0 < r < m + 1`.
3. **Odd-primary `K(ℤ, 3)` vanishing (`kz3_modP_vanish`):** for every odd prime `p`,
   `H^q(K(ℤ, 3); 𝔽_p) = 0` for `q ∈ {1, 2, 4, 5, 6, 9}` (via `d_3(ι_2^r) = r c · ι_3 ⊗ ι_2^{r-1}`
   for `r = 1, 2, 4`).
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
open scoped SSet.modelCategoryQuillen BigOperators Classical TensorProduct
open SymmetryPhysics.Topology.GeometricBordism.KanHomotopy
open SymmetryPhysics.Topology.GeometricBordism.SimplicialHurewicz
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEMLoop
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEMPathSerre
open SymmetryPhysics.Topology.GeometricBordism.KanLoopPi
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.ModPTopology
open SymmetryPhysics.Topology.GeometricBordism.ModPFilteredDGASS
open SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
open SymmetryPhysics.Topology.GeometricBordism.KanFibrationTriv
open SymmetryPhysics.Topology.GeometricBordism.SerreE2Edge
open SymmetryPhysics.Topology.GeometricBordism.TransgressionSS
open SymmetryPhysics.Topology.GeometricBordism.ModPSerre

namespace SymmetryPhysics.Topology.GeometricBordism.ModPKZ

/-! ### 1. Multiplicative Page Helpers and Eilenberg Pullback Trivialization -/

section Helpers

variable (p : ℕ)

private local instance (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    AddCommGroup (ModPNormRelCohomology p S A n) := Submodule.Quotient.addCommGroup _
private local instance (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    Module (ZMod p) (ModPNormRelCohomology p S A n) := Submodule.Quotient.module _

lemma pageIso_eMul_cast {C : FilteredModPDGA p} {r s₁ q₁ s₂ q₂ s q : ℕ} (hr : 2 ≤ r)
    (hs : s₁ + s₂ = s) (hq : q₁ + q₂ = q)
    {h1i : ∀ t, 2 ≤ t → t < r → ∀ x ∈ C.incomingRange t s₁ (s₁ + q₁), x = 0}
    {h1d : ∀ t, 2 ≤ t → t < r → ∀ y : C.Page t s₁ (s₁ + q₁), C.diff t s₁ (s₁ + q₁) y = 0}
    {h2i : ∀ t, 2 ≤ t → t < r → ∀ x ∈ C.incomingRange t s₂ (s₂ + q₂), x = 0}
    {h2d : ∀ t, 2 ≤ t → t < r → ∀ y : C.Page t s₂ (s₂ + q₂), C.diff t s₂ (s₂ + q₂) y = 0}
    {h12i : ∀ t, 2 ≤ t → t < r → ∀ x ∈ C.incomingRange t s (s + q), x = 0}
    {h12d : ∀ t, 2 ≤ t → t < r → ∀ y : C.Page t s (s + q), C.diff t s (s + q) y = 0}
    (x : C.E r s₁ q₁) (y : C.E r s₂ q₂) :
    C.pageIsoOfRange hr s (s + q) h12i h12d (C.pageCast r hs (by omega : (s₁ + s₂) + (q₁ + q₂) = s + q) (C.eMul r x y)) =
      C.pageCast 2 hs (by omega : (s₁ + s₂) + (q₁ + q₂) = s + q)
        (C.eMul 2 (C.pageIsoOfRange hr s₁ (s₁ + q₁) h1i h1d x) (C.pageIsoOfRange hr s₂ (s₂ + q₂) h2i h2d y)) := by
  subst hs; subst hq
  refine Quotient.inductionOn' x fun z₁ => Quotient.inductionOn' y fun z₂ => ?_
  change C.pageIsoOfRange hr _ _ h12i h12d (C.pageCast r rfl rfl (C.pageCast r rfl (by omega)
    (C.pageMul r (C.pageMk r s₁ (s₁ + q₁) z₁) (C.pageMk r s₂ (s₂ + q₂) z₂)))) =
    C.pageCast 2 rfl rfl (C.pageCast 2 rfl (by omega) (C.pageMul 2 (C.pageIsoOfRange hr s₁ (s₁ + q₁) h1i h1d (C.pageMk r s₁ (s₁ + q₁) z₁))
      (C.pageIsoOfRange hr s₂ (s₂ + q₂) h2i h2d (C.pageMk r s₂ (s₂ + q₂) z₂))))
  rw [C.pageMul_mk, C.pageCast_mk, C.pageCast_mk, C.pageIsoOfRange_mk, C.pageIsoOfRange_mk, C.pageIsoOfRange_mk, C.pageMul_mk, C.pageCast_mk, C.pageCast_mk]

lemma dPage_eMul {C : FilteredModPDGA p} {r s₁ q₁ s₂ q₂ : ℕ}
    (hr1 : r ≤ q₁ + 1) (hr2 : r ≤ q₂ + 1) (hr12 : r ≤ q₁ + q₂ + 1) (x : C.E r s₁ q₁) (y : C.E r s₂ q₂) :
    C.dPage r (s₁ + s₂) (q₁ + q₂) hr12 (C.eMul r x y) =
      C.pageCast r (by omega) (by omega) (C.eMul r (C.dPage r s₁ q₁ hr1 x) y) +
      (-1 : ZMod p) ^ (s₁ + q₁) • C.pageCast r (by omega) (by omega) (C.eMul r x (C.dPage r s₂ q₂ hr2 y)) := by
  refine Quotient.inductionOn' x fun z₁ => Quotient.inductionOn' y fun z₂ => ?_
  have hleib := C.diff_pageMul r (C.pageMk r s₁ (s₁ + q₁) z₁) (C.pageMk r s₂ (s₂ + q₂) z₂)
  simp only [C.pageMul_mk, C.diff_mk, C.pageCast_mk] at hleib
  have hcast := congrArg (C.pageCast r rfl (by omega : (s₁ + q₁) + (s₂ + q₂) + 1 = (s₁ + s₂ + r) + (q₁ + q₂ + 1 - r))) hleib
  rw [map_add, map_smul, C.pageCast_mk, C.pageCast_mk] at hcast
  have hcastR := C.pageCast_mk r (rfl : s₁ + s₂ + r = s₁ + s₂ + r) (by omega : (s₁ + q₁) + (s₂ + q₂) + 1 = (s₁ + s₂ + r) + (q₁ + q₂ + 1 - r))
    ⟨C.castA (by omega : (s₁ + q₁) + (s₂ + q₂ + 1) = (s₁ + q₁) + (s₂ + q₂) + 1) (C.mul z₁.1 (C.d (s₂ + q₂) z₂.1)),
      C.castA_mem_Z (by omega) (by
        have h : s₁ + (s₂ + r) = s₁ + s₂ + r := (Nat.add_assoc s₁ s₂ r).symm
        rw [← h]; exact C.mul_mem_Z z₁.2 (C.d_mem_Z z₂.2))⟩
  replace hcast := hcast.trans (congrArg (fun u => _ + (-1 : ZMod p) ^ (s₁ + q₁) • u) hcastR)
  change C.dPage r (s₁ + s₂) (q₁ + q₂) hr12 (C.eMul r (C.pageMk r s₁ (s₁ + q₁) z₁) (C.pageMk r s₂ (s₂ + q₂) z₂)) =
    C.pageCast r (by omega) (by omega) (C.eMul r (C.dPage r s₁ q₁ hr1 (C.pageMk r s₁ (s₁ + q₁) z₁)) (C.pageMk r s₂ (s₂ + q₂) z₂)) +
    (-1 : ZMod p) ^ (s₁ + q₁) • C.pageCast r (by omega) (by omega) (C.eMul r (C.pageMk r s₁ (s₁ + q₁) z₁) (C.dPage r s₂ q₂ hr2 (C.pageMk r s₂ (s₂ + q₂) z₂)))
  simp only [FilteredModPDGA.dPage, FilteredModPDGA.eMul, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
    LinearEquiv.coe_toLinearMap, C.pageMul_mk, C.diff_mk, C.pageCast_mk]
  refine Eq.trans ?_ (hcast.trans ?_)
  · congr 1; apply Subtype.ext; dsimp only; rw [C.castA_d, C.castA_trans]
  · congr 1
    · congr 1; apply Subtype.ext; dsimp only; rw [C.castA_trans, C.castA_trans]; exact (castA_mul p _ rfl _ (C.d _ z₁.1) z₂.1).symm
    · congr 2; apply Subtype.ext; dsimp only; rw [C.castA_trans, C.castA_trans]; exact (castA_mul p rfl _ _ z₁.1 (C.d _ z₂.1)).symm

lemma dPage_eMul_zero {C : FilteredModPDGA p} {r q₁ q₂ q : ℕ} (hq : q₁ + q₂ = q)
    (hr1 : r ≤ q₁ + 1) (hr2 : r ≤ q₂ + 1) (hr : r ≤ q + 1) (x : C.E r 0 q₁) (y : C.E r 0 q₂) :
    C.dPage r 0 q hr (C.pageCast r (rfl : 0 + 0 = 0) (by omega : (0 + 0) + (q₁ + q₂) = 0 + q) (C.eMul r x y)) =
      C.pageCast r (by omega : (0 + r) + 0 = 0 + r) (by omega : ((0 + r) + 0) + ((q₁ + 1 - r) + q₂) = (0 + r) + (q + 1 - r))
        (C.eMul r (C.dPage r 0 q₁ hr1 x) y) +
      (-1 : ZMod p) ^ q₁ • C.pageCast r (by omega : 0 + (0 + r) = 0 + r) (by omega : (0 + (0 + r)) + (q₁ + (q₂ + 1 - r)) = (0 + r) + (q + 1 - r))
        (C.eMul r x (C.dPage r 0 q₂ hr2 y)) := by
  subst hq; rw [pageCast_self p rfl rfl]; simpa only [Nat.zero_add] using dPage_eMul p hr1 hr2 hr x y

lemma emPath_E_succ_subsingleton_of_inj {C : FilteredModPDGA p} {t s q : ℕ}
    (hinj : Function.Injective (C.diff t s (s + q))) : Subsingleton (C.E (t + 1) s q) := by
  have hker : Subsingleton (LinearMap.ker (C.diff t s (s + q))) := ⟨fun a b => Subtype.ext (hinj (a.2.trans b.2.symm))⟩
  let S := Submodule.comap (LinearMap.ker (C.diff t s (s + q))).subtype (C.incomingRange t s (s + q))
  have : Subsingleton (LinearMap.ker (C.diff t s (s + q)) ⧸ S) :=
    ⟨fun a b => Submodule.Quotient.induction_on S a fun u => Submodule.Quotient.induction_on S b fun v =>
      (Submodule.Quotient.eq S).mpr (by rw [hker.elim u v, sub_self]; exact S.zero_mem)⟩
  exact (C.pageSuccEquiv t s (s + q)).toEquiv.subsingleton

lemma dPage_inj_of_span_one_ne_zero {C : FilteredModPDGA p} {r s q : ℕ} (hr : r ≤ q + 1)
    [Fact (Nat.Prime p)] (v : C.E r s q) (hspan : ∀ u : C.E r s q, ∃ c : ZMod p, u = c • v)
    (hne : C.dPage r s q hr v ≠ 0) : Function.Injective (C.diff r s (s + q)) := by
  rw [← LinearMap.ker_eq_bot, eq_bot_iff]; intro x hx; obtain ⟨c, rfl⟩ := hspan x
  have h0 : C.dPage r s q hr (c • v) = 0 := by
    change C.pageCast r rfl (by omega) (C.diff r s (s + q) (c • v)) = 0; rw [LinearMap.mem_ker.mp hx, map_zero]
  rw [map_smul, smul_eq_zero] at h0; rcases h0 with rfl | h0
  · simp
  · exact absurd h0 hne

lemma base_subsingleton_of_acyclic_diff_zero {C : FilteredModPDGA p} {n : ℕ} (hn : 2 ≤ n)
    (hH : Subsingleton (C.Cohomology n))
    (hinc : ∀ t, 2 ≤ t → t ≤ n → ∀ y : C.Page t (n - t) (n - 1), C.diff t (n - t) (n - 1) y = 0) :
    Subsingleton (C.E 2 n 0) := by
  have hconv := C.convergenceEquiv (r := n + 1) (s := n) (q := 0) (by omega) (by omega)
  have hAG : Subsingleton (C.AssocGraded n 0) := ⟨fun a b => Submodule.Quotient.induction_on _ a fun u =>
    Submodule.Quotient.induction_on _ b fun v => congrArg _ (Subtype.ext (hH.elim u.1 v.1))⟩
  have hiso := C.pageIsoOfRange (by omega : 2 ≤ n + 1) n (n + 0)
    (fun t ht htn x hx => by
      unfold FilteredModPDGA.incomingRange at hx
      split_ifs at hx with hts
      · rcases hx with ⟨w, rfl⟩; change C.pageCast t _ _ (C.diff t (n - t) (n - 1) w) = 0
        rw [hinc t ht (by omega) w, map_zero]
      · exact hx)
    (fun t _ _ => emPath_outgoing_zero_of_sub p (page_subsingleton_of_lt p (by omega)))
  exact hiso.toEquiv.subsingleton_congr.mp (hconv.toEquiv.subsingleton_congr.mpr hAG)

/-- Restrict a `SimplexTrivialFibration pMap F` along `eilenbergSub B b₀ m`. -/
def eilenbergPullbackTriv {E B F : SSet.{0}} {pMap : E ⟶ B} (T : SimplexTrivialFibration pMap F)
    (b₀ : B _⦋0⦌) (m : ℕ) : SimplexTrivialFibration (eilenbergPullbackProj pMap b₀ m) F where
  triv {r} b :=
    { hom :=
        { app := fun q => TypeCat.ofHom fun w => (T.triv b.1).hom.app q ⟨(w.1.1.1, w.1.2), congrArg Subtype.val w.2⟩
          naturality := fun q₁ q₂ f => by
            ext w; exact ConcreteCategory.congr_hom ((T.triv b.1).hom.naturality f) ⟨(w.1.1.1, w.1.2), congrArg Subtype.val w.2⟩ }
      inv :=
        { app := fun q => TypeCat.ofHom fun z =>
            let u := (T.triv b.1).inv.app q z
            ⟨(⟨u.1.1, by change pMap.app q u.1.1 ∈ (eilenbergSub B b₀ m).obj q; rw [u.2]; exact (eilenbergSub B b₀ m).map _ b.2⟩, u.1.2), Subtype.ext u.2⟩
          naturality := fun q₁ q₂ f => by
            ext z; apply Subtype.ext; apply Prod.ext
            · apply Subtype.ext; exact congrArg (fun v => v.1.1) (ConcreteCategory.congr_hom ((T.triv b.1).inv.naturality f) z)
            · exact congrArg (fun v => v.1.2) (ConcreteCategory.congr_hom ((T.triv b.1).inv.naturality f) z) }
      hom_inv_id := by
        apply NatTrans.ext; funext q; ext w; apply Subtype.ext; apply Prod.ext
        · apply Subtype.ext; exact congrArg (fun v => v.1.1) (ConcreteCategory.congr_hom (NatTrans.congr_app (T.triv b.1).hom_inv_id q) ⟨(w.1.1.1, w.1.2), congrArg Subtype.val w.2⟩)
        · exact congrArg (fun v => v.1.2) (ConcreteCategory.congr_hom (NatTrans.congr_app (T.triv b.1).hom_inv_id q) ⟨(w.1.1.1, w.1.2), congrArg Subtype.val w.2⟩)
      inv_hom_id := by
        apply NatTrans.ext; funext q; ext z; exact ConcreteCategory.congr_hom (NatTrans.congr_app (T.triv b.1).inv_hom_id q) z }
  triv_fst {r} b := by
    apply NatTrans.ext; funext q; ext w
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (T.triv_fst b.1) q) ⟨(w.1.1.1, w.1.2), congrArg Subtype.val w.2⟩

lemma hasTrivialModPMonodromyAt_eilenbergPullback {E B F : SSet.{0}} {pMap : E ⟶ B}
    (T : SimplexTrivialFibration pMap F) (b₀ : B _⦋0⦌) (m q : ℕ) (hT : HasTrivialModPMonodromyAt p T q) :
    HasTrivialModPMonodromyAt p (eilenbergPullbackTriv T b₀ m) q :=
  fun r n b ι => hT r n b.1 ι

/-- Restricted path–loop fibration over `eilenbergSub (K(ℤ, m + 1)) b₀ (m + 1)`. -/
def emPathEilenbergProj (m : ℕ) := eilenbergPullbackProj (emPathFibration ℤ m) (simplicialEMBase ℤ (m + 1)) (m + 1)

def emPathEilenbergTriv (m : ℕ) : SimplexTrivialFibration (emPathEilenbergProj m) (simplicialEM ℤ m) :=
  eilenbergPullbackTriv (emPathTrivialFibration ℤ m) (simplicialEMBase ℤ (m + 1)) (m + 1)

lemma emPathEilenberg_E1_vanish_lt {m r : ℕ} (hr0 : 0 < r) (hrm : r < m + 1) (q : ℕ) :
    Subsingleton ((modPSerreDGA p (emPathEilenbergProj m)).E 1 r q) := by
  have hempty : IsEmpty ((eilenbergSub (simplicialEM ℤ (m + 1)) (simplicialEMBase ℤ (m + 1)) (m + 1) : SSet.{0}).nonDegenerate r) :=
    ⟨fun ⟨σ, hσ⟩ => hσ <| by
      have hconst : σ = constSimplex (eilenbergSubBase (simplicialEM ℤ (m + 1)) (simplicialEMBase ℤ (m + 1)) (m + 1)) r :=
        Subtype.ext (eilenbergSub_eq_const_of_lt hrm σ.2)
      rw [hconst]; exact ⟨0, hr0, ⦋r⦌.const ⦋0⦌ 0, _, rfl⟩⟩
  exact (modPE1PullbackEquiv p (emPathEilenbergProj m) r (r + q)).toEquiv.subsingleton

lemma emPathEilenberg_E2_vanish_fiber {m r q : ℕ} (hF : Subsingleton (ModPCohomology p (simplicialEM ℤ m) q)) :
    Subsingleton ((modPSerreDGA p (emPathEilenbergProj m)).E 2 r q) := by
  have : Subsingleton (ModPNormCohomology p (simplicialEM ℤ m) q) := (modPNormCohomologyEquiv p _ q).toEquiv.subsingleton_congr.mpr hF
  exact (modPSerreDGA p (emPathEilenbergProj m)).subsingleton_E_of_page ((modPE1FunEquiv p (emPathEilenbergTriv m) r q).toEquiv.subsingleton) 2 (by omega)

lemma emPathEilenberg_total_subsingleton {m n : ℕ} (hn : 1 ≤ n) :
    Subsingleton ((modPSerreDGA p (emPathEilenbergProj m)).Cohomology n) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have : HomotopicalAlgebra.Fibration (emPathFibration ℤ m) := fibration_emPathFibration ℤ m
  have e := eilenbergPullback_modPCohomologyEquiv p (emPathFibration ℤ m) (simplicialEMBase ℤ (m + 1)) (m + 1)
    (fun j hj => kanPi_simplicialEM_ne ℤ (by omega)) (k + 1)
  exact (modPNormCohomologyEquiv p _ (k + 1)).toEquiv.subsingleton_congr.mpr
    (e.toEquiv.subsingleton_congr.mp (emPath_modP_contractible p ℤ m k))

variable [Fact (Nat.Prime p)]

lemma two_ne_zero_zmodP (hp2 : p ≠ 2) : (2 : ZMod p) ≠ 0 := by
  intro h; rcases (Nat.dvd_prime Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)) with h1 | h2
  · exact (Fact.out (p := Nat.Prime p)).ne_one h1
  · exact hp2 h2

lemma four_ne_zero_zmodP (hp2 : p ≠ 2) : (4 : ZMod p) ≠ 0 := by
  rw [show (4 : ZMod p) = 2 * 2 by ring]; exact mul_ne_zero (two_ne_zero_zmodP p hp2) (two_ne_zero_zmodP p hp2)

lemma finite_of_subsingleton {V : Type*} [AddCommGroup V] [Module (ZMod p) V] [Subsingleton V] : Module.Finite (ZMod p) V :=
  Module.Finite.of_surjective (0 : ZMod p →ₗ[ZMod p] V) fun v => ⟨0, Subsingleton.elim _ v⟩

lemma finite_of_span_one {V : Type*} [AddCommGroup V] [Module (ZMod p) V] (v : V) (hspan : ∀ u : V, ∃ c : ZMod p, u = c • v) :
    Module.Finite (ZMod p) V :=
  Module.Finite.of_surjective ({ toFun := fun c => c • v, map_add' := fun _ _ => add_smul _ _ _, map_smul' := fun _ _ => mul_smul _ _ _ } : ZMod p →ₗ[ZMod p] V)
    fun u => by obtain ⟨c, rfl⟩ := hspan u; exact ⟨c, rfl⟩

def emPathEilenberg_base_equiv_E2 {m r : ℕ} (hm : 1 ≤ m) [Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ m) 0)] :
    (modPSerreDGA p (emPathEilenbergProj m)).E 2 r 0 ≃ₗ[ZMod p] ModPCohomology p (simplicialEM ℤ (m + 1)) r :=
  (modPSerreE2EquivGen p (emPathEilenbergTriv m) r 0 (hasTrivialModPMonodromyAt_eilenbergPullback p _ _ _ 0 (hasTrivialModPMonodromyAt_emPathFibration p ℤ m hm 0))).trans <|
    (TensorProduct.congr (eilenbergBase_modPCohomologyEquiv p (simplicialEMBase ℤ (m + 1)) (m + 1) (fun _ hj => kanPi_simplicialEM_ne ℤ (by omega)) r).symm
      (em_modP_H0_equiv p ℤ m hm)).trans (TensorProduct.rid (ZMod p) _)

lemma emPathEilenberg_base_vanish {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    (hinc : ∀ t, 2 ≤ t → t ≤ n → Subsingleton ((modPSerreDGA p (emPathEilenbergProj m)).E t (n - t) (t - 1))) :
    Subsingleton (ModPCohomology p (simplicialEM ℤ (m + 1)) n) := by
  have : Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ m) 0) :=
    finite_of_equiv_zmod p ((modPNormCohomologyEquiv p _ 0).trans (em_modP_H0_equiv p ℤ m hm))
  exact (emPathEilenberg_base_equiv_E2 p hm).toEquiv.subsingleton_congr.mp
    ((modPSerreDGA p (emPathEilenbergProj m)).base_subsingleton_of_acyclic hn (emPathEilenberg_total_subsingleton p (by omega)) hinc)

lemma emPath_base_vanish {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n)
    (hinc : ∀ t, 2 ≤ t → t ≤ n → Subsingleton ((modPSerreDGA p (emPathFibration ℤ m)).E t (n - t) (t - 1))) :
    Subsingleton (ModPCohomology p (simplicialEM ℤ (m + 1)) n) := by
  have : Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ m) 0) :=
    finite_of_equiv_zmod p ((modPNormCohomologyEquiv p _ 0).trans (em_modP_H0_equiv p ℤ m hm))
  exact (emPath_base_equiv_E2 p hm).toEquiv.subsingleton_congr.mp
    ((modPSerreDGA p (emPathFibration ℤ m)).base_subsingleton_of_acyclic hn (emPath_total_subsingleton p (by omega)) hinc)

end Helpers

/-! ### 2. Odd-Primary Cohomology of `K(ℤ, 3)` -/

section KZ3

variable (p : ℕ) [Fact (Nat.Prime p)]

private local instance kz2_norm_finite (q : ℕ) : Module.Finite (ZMod p) (ModPNormCohomology p (simplicialEM ℤ 2) q) := by
  rcases Nat.even_or_odd' q with ⟨k, rfl | rfl⟩
  · have : Module.Finite (ZMod p) (ModPCohomology p (simplicialEM ℤ 2) (2 * k)) :=
      finite_of_span_one p (kz2Pow p k) ((kz2_modP_cohomology p).2 k).2
    exact Module.Finite.equiv (modPNormCohomologyEquiv p _ (2 * k)).symm
  · have : Subsingleton (ModPNormCohomology p (simplicialEM ℤ 2) (2 * k + 1)) :=
      (modPNormCohomologyEquiv p _ _).toEquiv.subsingleton_congr.mpr ((kz2_modP_cohomology p).1 k)
    exact finite_of_subsingleton p

private lemma kz3_E2_sub_of_odd_q (r k : ℕ) :
    Subsingleton ((modPSerreDGA p (emPathFibration ℤ 2)).E 2 r (2 * k + 1)) :=
  emPath_E2_subsingleton_of_fiber p ((kz2_modP_cohomology p).1 k)

private def kz3_E3_to_E2_zero (k : ℕ) :
    (modPSerreDGA p (emPathFibration ℤ 2)).E 3 0 (2 * k) ≃ₗ[ZMod p] (modPSerreDGA p (emPathFibration ℤ 2)).E 2 0 (2 * k) :=
  (modPSerreDGA p (emPathFibration ℤ 2)).pageIsoOfRange (by omega : 2 ≤ 3) 0 (0 + 2 * k)
    (fun t ht _ => emPath_incoming_zero_of_sub p fun h => absurd h (by omega))
    (fun t ht ht3 => by
      obtain rfl : t = 2 := by omega
      exact emPath_outgoing_zero_of_sub p (by
        cases k with
        | zero => exact page_subsingleton_of_lt p (by omega)
        | succ k' =>
          exact ((modPSerreDGA p (emPathFibration ℤ 2)).pageCast 2 rfl (by omega : 0 + 2 * (k' + 1) + 1 = (0 + 2) + (2 * k' + 1))).toEquiv.subsingleton_congr.mpr
            (kz3_E2_sub_of_odd_q p 2 k')))

private def kz3_E3_to_E2_three (k : ℕ) :
    (modPSerreDGA p (emPathFibration ℤ 2)).E 3 3 (2 * k) ≃ₗ[ZMod p] (modPSerreDGA p (emPathFibration ℤ 2)).E 2 3 (2 * k) :=
  (modPSerreDGA p (emPathFibration ℤ 2)).pageIsoOfRange (by omega : 2 ≤ 3) 3 (3 + 2 * k)
    (fun t ht ht3 => by
      obtain rfl : t = 2 := by omega
      exact emPath_incoming_zero_of_sub p fun _ =>
        ((modPSerreDGA p (emPathFibration ℤ 2)).pageCast 2 rfl (by omega : 3 + 2 * k - 1 = (3 - 2) + (2 * k + 1))).toEquiv.subsingleton_congr.mpr
          (kz3_E2_sub_of_odd_q p 1 k))
    (fun t ht ht3 => by
      obtain rfl : t = 2 := by omega
      exact emPath_outgoing_zero_of_sub p (by
        cases k with
        | zero => exact page_subsingleton_of_lt p (by omega)
        | succ k' =>
          exact ((modPSerreDGA p (emPathFibration ℤ 2)).pageCast 2 rfl (by omega : 3 + 2 * (k' + 1) + 1 = (3 + 2) + (2 * k' + 1))).toEquiv.subsingleton_congr.mpr
            (kz3_E2_sub_of_odd_q p 5 k')))

private lemma kz3_zero_eMul (k : ℕ)
    (u : (modPSerreDGA p (emPathFibration ℤ 2)).E 3 0 (2 * (k + 1)))
    (v : (modPSerreDGA p (emPathFibration ℤ 2)).E 3 0 (2 * (0 + 1))) :
    kz3_E3_to_E2_zero p (k + 2) ((modPSerreDGA p (emPathFibration ℤ 2)).pageCast 3 (rfl : 0 + 0 = 0) (by omega)
      ((modPSerreDGA p (emPathFibration ℤ 2)).eMul 3 u v)) =
      (modPSerreDGA p (emPathFibration ℤ 2)).pageCast 2 (rfl : 0 + 0 = 0) (by omega)
        ((modPSerreDGA p (emPathFibration ℤ 2)).eMul 2 (kz3_E3_to_E2_zero p (k + 1) u) (kz3_E3_to_E2_zero p (0 + 1) v)) :=
  pageIso_eMul_cast p (by omega) rfl (by omega : 2 * (k + 1) + 2 * (0 + 1) = 2 * (k + 2)) u v

private lemma kz3_three_left_eMul (k : ℕ)
    (u : (modPSerreDGA p (emPathFibration ℤ 2)).E 3 3 (2 * k))
    (v : (modPSerreDGA p (emPathFibration ℤ 2)).E 3 0 (2 * (0 + 1))) :
    kz3_E3_to_E2_three p (k + 1) ((modPSerreDGA p (emPathFibration ℤ 2)).pageCast 3 (rfl : 3 + 0 = 3) (by omega)
      ((modPSerreDGA p (emPathFibration ℤ 2)).eMul 3 u v)) =
      (modPSerreDGA p (emPathFibration ℤ 2)).pageCast 2 (rfl : 3 + 0 = 3) (by omega)
        ((modPSerreDGA p (emPathFibration ℤ 2)).eMul 2 (kz3_E3_to_E2_three p k u) (kz3_E3_to_E2_zero p (0 + 1) v)) :=
  pageIso_eMul_cast p (by omega) rfl (by omega : 2 * k + 2 * (0 + 1) = 2 * (k + 1)) u v

private lemma kz3_three_right_eMul (k : ℕ)
    (u : (modPSerreDGA p (emPathFibration ℤ 2)).E 3 0 (2 * (k + 1)))
    (v : (modPSerreDGA p (emPathFibration ℤ 2)).E 3 3 (2 * 0)) :
    kz3_E3_to_E2_three p (k + 1) ((modPSerreDGA p (emPathFibration ℤ 2)).pageCast 3 (Nat.zero_add 3) (by omega)
      ((modPSerreDGA p (emPathFibration ℤ 2)).eMul 3 u v)) =
      (modPSerreDGA p (emPathFibration ℤ 2)).pageCast 2 (Nat.zero_add 3) (by omega)
        ((modPSerreDGA p (emPathFibration ℤ 2)).eMul 2 (kz3_E3_to_E2_zero p (k + 1) u) (kz3_E3_to_E2_three p 0 v)) :=
  pageIso_eMul_cast p (by omega) (Nat.zero_add 3) (by omega : 2 * (k + 1) + 2 * 0 = 2 * (k + 1)) u v

private lemma kz3_d3_step_T2 (c₀ : ZMod p) (k : ℕ)
    (hd1 : kz3_E3_to_E2_three p 0 ((modPSerreDGA p (emPathFibration ℤ 2)).dPage 3 0 (2 * (0 + 1)) (by omega)
      ((kz3_E3_to_E2_zero p (0 + 1)).symm ((modPSerreE2EquivGen p (emPathTrivialFibration ℤ 2) 0 (2 * (0 + 1))
        (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * (0 + 1)))).symm (modPCohomologyOne p _ ⊗ₜ kz2Pow p (0 + 1))))) =
      (modPSerreE2EquivGen p (emPathTrivialFibration ℤ 2) 3 (2 * 0)
        (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * 0))).symm ((c₀ • kzGen p 3 (by omega)) ⊗ₜ kz2Pow p 0)) :
    let C := modPSerreDGA p (emPathFibration ℤ 2)
    let x := (kz3_E3_to_E2_zero p (k + 1)).symm ((modPSerreE2EquivGen p (emPathTrivialFibration ℤ 2) 0 (2 * (k + 1))
      (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * (k + 1)))).symm (modPCohomologyOne p _ ⊗ₜ kz2Pow p (k + 1)))
    let y := (kz3_E3_to_E2_zero p (0 + 1)).symm ((modPSerreE2EquivGen p (emPathTrivialFibration ℤ 2) 0 (2 * (0 + 1))
      (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * (0 + 1)))).symm (modPCohomologyOne p _ ⊗ₜ kz2Pow p (0 + 1)))
    kz3_E3_to_E2_three p (k + 1) (C.pageCast 3 (by omega) (by omega) (C.eMul 3 x (C.dPage 3 0 (2 * (0 + 1)) (by omega) y))) =
      (modPSerreE2EquivGen p (emPathTrivialFibration ℤ 2) 3 (2 * (k + 1))
        (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * (k + 1)))).symm ((c₀ • kzGen p 3 (by omega)) ⊗ₜ kz2Pow p (k + 1)) := by
  intro C x y
  have hp := kz3_three_right_eMul p k x (C.dPage 3 0 (2 * (0 + 1)) (by omega) y)
  have hx' : kz3_E3_to_E2_zero p (k + 1) x = (modPSerreE2EquivGen p (emPathTrivialFibration ℤ 2) 0 (2 * (k + 1))
      (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * (k + 1)))).symm (modPCohomologyOne p _ ⊗ₜ kz2Pow p (k + 1)) :=
    LinearEquiv.apply_symm_apply _ _
  have hdy : kz3_E3_to_E2_three p 0 (C.dPage 3 0 (2 * (0 + 1)) (by omega) y) =
      (modPSerreE2EquivGen p (emPathTrivialFibration ℤ 2) 3 (2 * 0) (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * 0))).symm
        ((c₀ • kzGen p 3 (by omega)) ⊗ₜ kz2Pow p 0) := hd1
  rw [hx', hdy] at hp
  have hm := eMul_E2_symm_cast p (emPathTrivialFibration ℤ 2) 0 (2 * (k + 1)) 3 (2 * 0) 3 (2 * (k + 1)) (Nat.zero_add 3) (by omega)
    (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * (k + 1)))
    (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * 0))
    (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * (k + 1)))
    (modPCohomologyOne p _) (kz2Pow p (k + 1)) (c₀ • kzGen p 3 (by omega)) (kz2Pow p 0)
  have h1 : modPCohomologyCast p (simplicialEM ℤ 3) (Nat.zero_add 3)
      (modPCup p (simplicialEM ℤ 3) (modPCohomologyOne p _) (c₀ • kzGen p 3 (by omega))) = c₀ • kzGen p 3 (by omega) :=
    modPCup_one_left p _ _
  have h2 : modPCohomologyCast p (simplicialEM ℤ 2) (by omega)
      (modPCup p (simplicialEM ℤ 2) (kz2Pow p (k + 1)) (kz2Pow p 0)) = kz2Pow p (k + 1) := by
    change modPCohomologyCast p _ _ (modPCup p _ (kz2Pow p (k + 1)) (modPCohomologyOne p _)) = _
    rw [modPCup_one_right, modPCohomologyCast_rfl]
  rw [h1, h2, show (-1 : ZMod p) ^ (0 * (2 * 0)) = 1 by ring, one_smul] at hm
  exact hp.trans hm

private lemma kz3_d3_pow (c₀ : ZMod p)
    (hd1 : kz3_E3_to_E2_three p 0 ((modPSerreDGA p (emPathFibration ℤ 2)).dPage 3 0 (2 * (0 + 1)) (by omega)
      ((kz3_E3_to_E2_zero p (0 + 1)).symm ((modPSerreE2EquivGen p (emPathTrivialFibration ℤ 2) 0 (2 * (0 + 1))
        (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * (0 + 1)))).symm (modPCohomologyOne p _ ⊗ₜ kz2Pow p (0 + 1))))) =
      (modPSerreE2EquivGen p (emPathTrivialFibration ℤ 2) 3 (2 * 0)
        (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * 0))).symm ((c₀ • kzGen p 3 (by omega)) ⊗ₜ kz2Pow p 0)) :
    ∀ k : ℕ, kz3_E3_to_E2_three p k ((modPSerreDGA p (emPathFibration ℤ 2)).dPage 3 0 (2 * (k + 1)) (by omega)
      ((kz3_E3_to_E2_zero p (k + 1)).symm ((modPSerreE2EquivGen p (emPathTrivialFibration ℤ 2) 0 (2 * (k + 1))
        (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * (k + 1)))).symm (modPCohomologyOne p _ ⊗ₜ kz2Pow p (k + 1))))) =
      ((k + 1 : ℕ) : ZMod p) • (modPSerreE2EquivGen p (emPathTrivialFibration ℤ 2) 3 (2 * k)
        (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * k))).symm ((c₀ • kzGen p 3 (by omega)) ⊗ₜ kz2Pow p k) := by
  intro k; induction k with
  | zero => rw [show ((0 + 1 : ℕ) : ZMod p) = 1 by simp, one_smul]; exact hd1
  | succ k ih =>
    let C := modPSerreDGA p (emPathFibration ℤ 2)
    set x := (kz3_E3_to_E2_zero p (k + 1)).symm ((modPSerreE2EquivGen p (emPathTrivialFibration ℤ 2) 0 (2 * (k + 1))
      (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * (k + 1)))).symm (modPCohomologyOne p _ ⊗ₜ kz2Pow p (k + 1))) with hx_def
    set y := (kz3_E3_to_E2_zero p (0 + 1)).symm ((modPSerreE2EquivGen p (emPathTrivialFibration ℤ 2) 0 (2 * (0 + 1))
      (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * (0 + 1)))).symm (modPCohomologyOne p _ ⊗ₜ kz2Pow p (0 + 1))) with hy_def
    have hx' : kz3_E3_to_E2_zero p (k + 1) x = (modPSerreE2EquivGen p (emPathTrivialFibration ℤ 2) 0 (2 * (k + 1))
        (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * (k + 1)))).symm (modPCohomologyOne p _ ⊗ₜ kz2Pow p (k + 1)) := by
      rw [hx_def, LinearEquiv.apply_symm_apply]
    have hy' : kz3_E3_to_E2_zero p (0 + 1) y = (modPSerreE2EquivGen p (emPathTrivialFibration ℤ 2) 0 (2 * (0 + 1))
        (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * (0 + 1)))).symm (modPCohomologyOne p _ ⊗ₜ kz2Pow p (0 + 1)) := by
      rw [hy_def, LinearEquiv.apply_symm_apply]
    have hxy : C.pageCast 3 (rfl : 0 + 0 = 0) (by omega) (C.eMul 3 x y) =
        (kz3_E3_to_E2_zero p (k + 2)).symm ((modPSerreE2EquivGen p (emPathTrivialFibration ℤ 2) 0 (2 * (k + 2))
          (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * (k + 2)))).symm (modPCohomologyOne p _ ⊗ₜ kz2Pow p (k + 2))) := by
      apply (kz3_E3_to_E2_zero p (k + 2)).injective; rw [LinearEquiv.apply_symm_apply]
      have hp := kz3_zero_eMul p k x y
      rw [hx', hy'] at hp
      have hm := eMul_E2_symm_cast p (emPathTrivialFibration ℤ 2) 0 (2 * (k + 1)) 0 (2 * (0 + 1)) 0 (2 * (k + 2)) rfl (by omega)
        (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * (k + 1)))
        (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * (0 + 1)))
        (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * (k + 2)))
        (modPCohomologyOne p _) (kz2Pow p (k + 1)) (modPCohomologyOne p _) (kz2Pow p (0 + 1))
      rw [modPCup_one_right, modPCohomologyCast_rfl, modPCohomologyCast_rfl, zero_mul, pow_zero, one_smul] at hm
      have hcup : modPCup p (simplicialEM ℤ 2) (kz2Pow p (k + 1)) (kz2Pow p (0 + 1)) = kz2Pow p (k + 2) := by
        have h1 : modPCup p (simplicialEM ℤ 2) (modPCohomologyOne p _) (kzGen p 2 (by omega)) = kzGen p 2 (by omega) :=
          (modPCohomologyCast_rfl p _ _).symm.trans (modPCup_one_left p _ _)
        change modPCup p _ (kz2Pow p (k + 1)) (modPCup p _ (modPCohomologyOne p _) (kzGen p 2 (by omega))) = _
        rw [h1]; rfl
      rw [hcup] at hm; exact hp.trans hm
    have hleib := dPage_eMul_zero p (C := C) (r := 3) (q₁ := 2 * (k + 1)) (q₂ := 2 * (0 + 1)) (q := 2 * (k + 2)) (by omega) (by omega) (by omega) (by omega) x y
    rw [hxy] at hleib
    have hsign : (-1 : ZMod p) ^ (2 * (k + 1)) = 1 := by rw [pow_mul, show (-1 : ZMod p) ^ 2 = 1 by ring, one_pow]
    rw [hsign, one_smul] at hleib
    have hap := congrArg (kz3_E3_to_E2_three p (k + 1)) hleib
    rw [map_add] at hap
    have hT1 : kz3_E3_to_E2_three p (k + 1) (C.pageCast 3 (by omega) (by omega) (C.eMul 3 (C.dPage 3 0 (2 * (k + 1)) (by omega) x) y)) =
        ((k + 1 : ℕ) : ZMod p) • (modPSerreE2EquivGen p (emPathTrivialFibration ℤ 2) 3 (2 * (k + 1))
          (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * (k + 1)))).symm ((c₀ • kzGen p 3 (by omega)) ⊗ₜ kz2Pow p (k + 1)) := by
      have hp := kz3_three_left_eMul p k (C.dPage 3 0 (2 * (k + 1)) (by omega) x) y
      have hdx : kz3_E3_to_E2_three p k (C.dPage 3 0 (2 * (k + 1)) (by omega) x) =
          ((k + 1 : ℕ) : ZMod p) • (modPSerreE2EquivGen p (emPathTrivialFibration ℤ 2) 3 (2 * k)
            (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * k))).symm ((c₀ • kzGen p 3 (by omega)) ⊗ₜ kz2Pow p k) := by
        rw [hx_def]; exact ih
      rw [hdx, hy', LinearMap.map_smul, LinearMap.smul_apply, LinearEquiv.map_smul] at hp
      have hm := eMul_E2_symm_cast p (emPathTrivialFibration ℤ 2) 3 (2 * k) 0 (2 * (0 + 1)) 3 (2 * (k + 1)) rfl (by omega)
        (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * k))
        (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * (0 + 1)))
        (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * (k + 1)))
        (c₀ • kzGen p 3 (by omega)) (kz2Pow p k) (modPCohomologyOne p _) (kz2Pow p (0 + 1))
      rw [modPCup_one_right, modPCohomologyCast_rfl, modPCohomologyCast_rfl,
        show (-1 : ZMod p) ^ (3 * (2 * (0 + 1))) = 1 by ring, one_smul] at hm
      have hcup : modPCup p (simplicialEM ℤ 2) (kz2Pow p k) (kz2Pow p (0 + 1)) = kz2Pow p (k + 1) := by
        have h1 : modPCup p (simplicialEM ℤ 2) (modPCohomologyOne p _) (kzGen p 2 (by omega)) = kzGen p 2 (by omega) :=
          (modPCohomologyCast_rfl p _ _).symm.trans (modPCup_one_left p _ _)
        change modPCup p _ (kz2Pow p k) (modPCup p _ (modPCohomologyOne p _) (kzGen p 2 (by omega))) = _
        rw [h1]; rfl
      rw [hcup] at hm; exact hp.trans (congrArg _ hm)
    have hT2 : kz3_E3_to_E2_three p (k + 1) (C.pageCast 3 (by omega) (by omega) (C.eMul 3 x (C.dPage 3 0 (2 * (0 + 1)) (by omega) y))) =
        (modPSerreE2EquivGen p (emPathTrivialFibration ℤ 2) 3 (2 * (k + 1))
          (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * (k + 1)))).symm ((c₀ • kzGen p 3 (by omega)) ⊗ₜ kz2Pow p (k + 1)) := by
      rw [hx_def, hy_def]; exact kz3_d3_step_T2 p c₀ k hd1
    rw [hT1, hT2] at hap; rw [hap, show ((k + 1 + 1 : ℕ) : ZMod p) = ((k + 1 : ℕ) : ZMod p) + 1 by push_cast; ring, add_smul, one_smul]

/-- For every odd prime `p`, `H^q(K(ℤ, 3); 𝔽_p) = 0` at `q ∈ {1, 2, 4, 5, 6, 9}`. -/
theorem kz3_modP_vanish (hp2 : p ≠ 2) :
    Subsingleton (ModPCohomology p (simplicialEM ℤ 3) 1) ∧
    Subsingleton (ModPCohomology p (simplicialEM ℤ 3) 2) ∧
    Subsingleton (ModPCohomology p (simplicialEM ℤ 3) 4) ∧
    Subsingleton (ModPCohomology p (simplicialEM ℤ 3) 5) ∧
    Subsingleton (ModPCohomology p (simplicialEM ℤ 3) 6) ∧
    Subsingleton (ModPCohomology p (simplicialEM ℤ 3) 9) := by
  let C := modPSerreDGA p (emPathFibration ℤ 2)
  have h1 : Subsingleton (ModPCohomology p (simplicialEM ℤ 3) 1) := em_modP_vanish_lt p ℤ (by omega) (by omega)
  have h2 : Subsingleton (ModPCohomology p (simplicialEM ℤ 3) 2) := em_modP_vanish_lt p ℤ (by omega) (by omega)
  have h4 : Subsingleton (ModPCohomology p (simplicialEM ℤ 3) 4) := emPath_base_vanish p (m := 2) (by omega) (by omega) fun t ht htn => by
    have : t = 2 ∨ t = 3 ∨ t = 4 := by omega
    rcases this with rfl | rfl | rfl
    · exact kz3_E2_sub_of_odd_q p 2 0
    · exact C.subsingleton_E_of_page (emPath_E2_subsingleton_of_base p (m := 2) (q := 2) (by omega) h1) 3 (by omega)
    · exact C.subsingleton_E_of_page (kz3_E2_sub_of_odd_q p 0 1) 4 (by omega)
  let x1 := (kz3_E3_to_E2_zero p (0 + 1)).symm ((modPSerreE2EquivGen p (emPathTrivialFibration ℤ 2) 0 (2 * (0 + 1)) (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * (0 + 1)))).symm (modPCohomologyOne p _ ⊗ₜ kz2Pow p (0 + 1)))
  let c₀ : ZMod p := kz_modP_Hm_equiv p 3 (by omega) (emPath_base_equiv_E2 p (m := 2) (r := 3) (by omega) (kz3_E3_to_E2_three p 0 (C.dPage 3 0 (2 * (0 + 1)) (by omega) x1)))
  have hbase3 : ∀ v : ModPCohomology p (simplicialEM ℤ 3) 3,
      emPath_base_equiv_E2 p (m := 2) (r := 3) (by omega)
        ((modPSerreE2EquivGen p (emPathTrivialFibration ℤ 2) 3 (2 * 0) (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * 0))).symm (v ⊗ₜ kz2Pow p 0)) = v :=
    fun v => emPath_base_equiv_E2_symm_tmul p (m := 2) (r := 3) (by omega) v
  have hd1 : kz3_E3_to_E2_three p 0 (C.dPage 3 0 (2 * (0 + 1)) (by omega) x1) =
      (modPSerreE2EquivGen p (emPathTrivialFibration ℤ 2) 3 (2 * 0) (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * 0))).symm ((c₀ • kzGen p 3 (by omega)) ⊗ₜ kz2Pow p 0) := by
    apply (emPath_base_equiv_E2 p (m := 2) (r := 3) (by omega)).injective; apply (kz_modP_Hm_equiv p 3 (by omega)).injective
    rw [hbase3, map_smul]; change c₀ = c₀ • (kz_modP_Hm_equiv p 3 (by omega) ((kz_modP_Hm_equiv p 3 (by omega)).symm 1))
    rw [LinearEquiv.apply_symm_apply, smul_eq_mul, mul_one]
  have hspan0 : ∀ k (u : C.E 3 0 (2 * k)), ∃ c : ZMod p, u = c • (kz3_E3_to_E2_zero p k).symm
      ((modPSerreE2EquivGen p (emPathTrivialFibration ℤ 2) 0 (2 * k) (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * k))).symm (modPCohomologyOne p _ ⊗ₜ kz2Pow p k)) := fun k u => by
    have h1' : ∀ z : ModPCohomology p (simplicialEM ℤ 3) 0 ⊗[ZMod p] ModPCohomology p (simplicialEM ℤ 2) (2 * k),
        ∃ c : ZMod p, z = c • (modPCohomologyOne p _ ⊗ₜ kz2Pow p k) := fun z =>
      TensorProduct.induction_on z ⟨0, by simp⟩
        (fun a b => by
          have ha : a = (em_modP_H0_equiv p ℤ 3 (by omega) a) • modPCohomologyOne p _ := (em_modP_H0_equiv p ℤ 3 (by omega)).injective (by simp [em_modP_H0_equiv_one])
          obtain ⟨cb, rfl⟩ := ((kz2_modP_cohomology p).2 k).2 b
          rw [ha]; exact ⟨em_modP_H0_equiv p ℤ 3 (by omega) a * cb, by simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul, mul_comm]⟩)
        (fun _ _ ⟨c₁, h1⟩ ⟨c₂, h2⟩ => ⟨c₁ + c₂, by rw [h1, h2, add_smul]⟩)
    obtain ⟨c, hc⟩ := h1' (modPSerreE2EquivGen p (emPathTrivialFibration ℤ 2) 0 (2 * k) (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * k)) (kz3_E3_to_E2_zero p k u))
    exact ⟨c, (kz3_E3_to_E2_zero p k).injective ((modPSerreE2EquivGen p (emPathTrivialFibration ℤ 2) 0 (2 * k) (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * k))).injective
      (by rw [hc, map_smul, map_smul, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]))⟩
  have hc₀ : c₀ ≠ 0 := by
    intro h0
    have hsurj := C.diff_to_base_surjective_of_acyclic (n := 3) (r₀ := 3) (by omega) (by omega) (emPath_total_subsingleton p (by omega))
      (fun t ht htn hne => by rcases (show t = 2 by omega) with rfl; exact kz3_E2_sub_of_odd_q p 1 0)
    obtain ⟨w, hw⟩ := hsurj ((kz3_E3_to_E2_three p 0).symm ((modPSerreE2EquivGen p (emPathTrivialFibration ℤ 2) 3 (2 * 0) (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * 0))).symm (kzGen p 3 (by omega) ⊗ₜ kz2Pow p 0)))
    obtain ⟨c, hc⟩ := hspan0 (0 + 1) w
    have hdw0 : C.dPage 3 0 (2 * (0 + 1)) (by omega) x1 = 0 := (kz3_E3_to_E2_three p 0).injective (by rw [hd1, h0, zero_smul, TensorProduct.zero_tmul, map_zero, map_zero])
    have hw0 : C.pageCast 3 rfl rfl (C.diff 3 0 2 w) = 0 := by
      have : C.pageCast 3 rfl rfl (C.diff 3 0 2 w) = C.dPage 3 0 (2 * (0 + 1)) (by omega) w := rfl
      rw [this, hc, map_smul, hdw0, smul_zero]
    have hgen0 : kzGen p 3 (by omega) = 0 := by
      have := congrArg (emPath_base_equiv_E2 p (m := 2) (r := 3) (by omega)) (congrArg (kz3_E3_to_E2_three p 0) (hw.symm.trans hw0))
      rw [LinearEquiv.apply_symm_apply, hbase3, map_zero, map_zero] at this; exact this
    exact kzGen_ne_zero p 3 (by omega) hgen0
  have hpow := kz3_d3_pow p c₀ hd1
  have hE4_04 : Subsingleton (C.E 4 0 4) := emPath_E_succ_subsingleton_of_inj p (dPage_inj_of_span_one_ne_zero p (r := 3) (s := 0) (q := 2 * (1 + 1)) (by omega) _ (hspan0 (1 + 1)) (fun h0 => by
    have h2 := (congrArg (kz3_E3_to_E2_three p 1) h0).symm.trans (hpow 1)
    have h2' := congrArg (modPSerreE2EquivGen p (emPathTrivialFibration ℤ 2) 3 (2 * 1) (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * 1))) h2
    rw [map_zero, map_zero, map_smul, LinearEquiv.apply_symm_apply, ← TensorProduct.smul_tmul', smul_smul] at h2'
    exact tmul_ne_zero_zmodP p (smul_ne_zero (mul_ne_zero (by simpa using two_ne_zero_zmodP p hp2) hc₀) (kzGen_ne_zero p 3 (by omega))) ((kz2_modP_cohomology p).2 1).1 h2'.symm))
  have h5 : Subsingleton (ModPCohomology p (simplicialEM ℤ 3) 5) := emPath_base_vanish p (m := 2) (by omega) (by omega) fun t ht htn => by
    have : t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 := by omega
    rcases this with rfl | rfl | rfl | rfl
    · exact kz3_E2_sub_of_odd_q p 3 0
    · exact C.subsingleton_E_of_page (emPath_E2_subsingleton_of_base p (m := 2) (q := 2) (by omega) h2) 3 (by omega)
    · exact C.subsingleton_E_of_page (kz3_E2_sub_of_odd_q p 1 1) 4 (by omega)
    · exact C.subsingleton_E_of_page hE4_04 5 (by omega)
  have hdiff32_zero : ∀ y : C.Page 3 3 5, C.diff 3 3 5 y = 0 := fun y => by
    have hspan32 : ∀ z : ModPCohomology p (simplicialEM ℤ 3) 3 ⊗[ZMod p] ModPCohomology p (simplicialEM ℤ 2) (2 * 1),
        ∃ c : ZMod p, z = c • ((c₀ • kzGen p 3 (by omega)) ⊗ₜ kz2Pow p 1) := fun z =>
      TensorProduct.induction_on z ⟨0, by simp⟩
        (fun a b => by
          have ha : a = (kz_modP_Hm_equiv p 3 (by omega) a) • kzGen p 3 (by omega) := (kz_modP_Hm_equiv p 3 (by omega)).injective (by simp [kzGen])
          obtain ⟨cb, rfl⟩ := ((kz2_modP_cohomology p).2 1).2 b
          rw [ha]; refine ⟨kz_modP_Hm_equiv p 3 (by omega) a * cb * c₀⁻¹, ?_⟩
          simp only [TensorProduct.tmul_smul, TensorProduct.smul_tmul', smul_smul]; congr 2; field_simp [hc₀])
        (fun _ _ ⟨c₁, h1⟩ ⟨c₂, h2⟩ => ⟨c₁ + c₂, by rw [h1, h2, add_smul]⟩)
    obtain ⟨c, hc⟩ := hspan32 (modPSerreE2EquivGen p (emPathTrivialFibration ℤ 2) 3 (2 * 1) (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * 1)) (kz3_E3_to_E2_three p 1 y))
    let w0 := (kz3_E3_to_E2_zero p (1 + 1)).symm ((modPSerreE2EquivGen p (emPathTrivialFibration ℤ 2) 0 (2 * (1 + 1)) (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * (1 + 1)))).symm (modPCohomologyOne p _ ⊗ₜ kz2Pow p (1 + 1)))
    have hdw : C.diff 3 0 4 ((c * (2 : ZMod p)⁻¹) • w0) = y := by
      apply (kz3_E3_to_E2_three p 1).injective; apply (modPSerreE2EquivGen p (emPathTrivialFibration ℤ 2) 3 (2 * 1) (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * 1))).injective
      rw [hc]; have h2 := congrArg (modPSerreE2EquivGen p (emPathTrivialFibration ℤ 2) 3 (2 * 1) (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * 1))) (hpow 1)
      rw [map_smul, LinearEquiv.apply_symm_apply] at h2
      have hstep : modPSerreE2EquivGen p (emPathTrivialFibration ℤ 2) 3 (2 * 1) (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * 1))
          (kz3_E3_to_E2_three p 1 (C.dPage 3 0 (2 * (1 + 1)) (by omega) ((c * (2 : ZMod p)⁻¹) • w0))) =
          c • ((c₀ • kzGen p 3 (by omega)) ⊗ₜ[ZMod p] kz2Pow p 1) := by
        rw [map_smul, map_smul, map_smul, h2, smul_smul]; congr 1
        have h2ne := two_ne_zero_zmodP p hp2; norm_num; field_simp [h2ne]
      exact hstep
    rw [← hdw]; refine Quotient.inductionOn' ((c * (2 : ZMod p)⁻¹) • w0) fun z => ?_
    change C.diff 3 3 5 (C.diff 3 0 4 (C.pageMk 3 0 4 z)) = 0
    rw [C.diff_mk, C.diff_mk, C.pageMk_eq_zero_iff]; change C.d 5 (C.d 4 z.1) ∈ _; rw [C.d_d]; exact (C.denom 3 6 6).zero_mem
  have h6 : Subsingleton (ModPCohomology p (simplicialEM ℤ 3) 6) :=
    (emPath_base_equiv_E2 p (m := 2) (r := 6) (by omega)).toEquiv.subsingleton_congr.mp <|
      base_subsingleton_of_acyclic_diff_zero p (by omega) (emPath_total_subsingleton p (by omega)) fun t ht htn y => by
        have : t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl
        · rw [(kz3_E2_sub_of_odd_q p 4 0).elim y 0, map_zero]
        · exact hdiff32_zero y
        · rw [(C.subsingleton_E_of_page (kz3_E2_sub_of_odd_q p 2 1) 4 (by omega)).elim y 0, map_zero]
        · rw [(C.subsingleton_E_of_page (emPath_E2_subsingleton_of_base p (m := 2) (q := 4) (by omega) h1) 5 (by omega)).elim y 0, map_zero]
        · rw [(C.subsingleton_E_of_page (kz3_E2_sub_of_odd_q p 0 2) 6 (by omega)).elim y 0, map_zero]
  have hE4_08 : Subsingleton (C.E 4 0 8) := emPath_E_succ_subsingleton_of_inj p (dPage_inj_of_span_one_ne_zero p (r := 3) (s := 0) (q := 2 * (3 + 1)) (by omega) _ (hspan0 (3 + 1)) (fun h0 => by
    have h4' := (congrArg (kz3_E3_to_E2_three p 3) h0).symm.trans (hpow 3)
    have h4'' := congrArg (modPSerreE2EquivGen p (emPathTrivialFibration ℤ 2) 3 (2 * 3) (hasTrivialModPMonodromyAt_emPathFibration p ℤ 2 (by omega) (2 * 3))) h4'
    rw [map_zero, map_zero, map_smul, LinearEquiv.apply_symm_apply, ← TensorProduct.smul_tmul', smul_smul] at h4''
    exact tmul_ne_zero_zmodP p (smul_ne_zero (mul_ne_zero (by simpa using four_ne_zero_zmodP p hp2) hc₀) (kzGen_ne_zero p 3 (by omega))) ((kz2_modP_cohomology p).2 3).1 h4''.symm))
  have h9 : Subsingleton (ModPCohomology p (simplicialEM ℤ 3) 9) := emPath_base_vanish p (m := 2) (by omega) (by omega) fun t ht htn => by
    have : t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 ∨ t = 8 ∨ t = 9 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact kz3_E2_sub_of_odd_q p 7 0
    · exact C.subsingleton_E_of_page (emPath_E2_subsingleton_of_base p (m := 2) (q := 2) (by omega) h6) 3 (by omega)
    · exact C.subsingleton_E_of_page (kz3_E2_sub_of_odd_q p 5 1) 4 (by omega)
    · exact C.subsingleton_E_of_page (emPath_E2_subsingleton_of_base p (m := 2) (q := 4) (by omega) h4) 5 (by omega)
    · exact C.subsingleton_E_of_page (kz3_E2_sub_of_odd_q p 3 2) 6 (by omega)
    · exact C.subsingleton_E_of_page (emPath_E2_subsingleton_of_base p (m := 2) (q := 6) (by omega) h2) 7 (by omega)
    · exact C.subsingleton_E_of_page (kz3_E2_sub_of_odd_q p 1 3) 8 (by omega)
    · exact C.subsingleton_E_of_page hE4_08 9 (by omega)
  exact ⟨h1, h2, h4, h5, h6, h9⟩

/-- Concrete non-vacuous sanity check at `p = 3`: `H^3(K(ℤ, 3); 𝔽_3)` is nontrivial while
`H^9(K(ℤ, 3); 𝔽_3) = 0`. -/
theorem modPKZMid_sanity :
    kzGen 3 3 (by omega) ≠ 0 ∧ Subsingleton (ModPCohomology 3 (simplicialEM ℤ 3) 9) :=
  ⟨kzGen_ne_zero 3 3 (by omega), (kz3_modP_vanish 3 (by decide)).2.2.2.2.2⟩

end KZ3

end SymmetryPhysics.Topology.GeometricBordism.ModPKZ
