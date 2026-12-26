/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.ModPSerreEdge
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.KanSpectrumHofib

/-!
# Mod-`p` Serre Exact Sequence for Kan Fibrations

Establishes the mod-`p` cohomology Serre exact sequence (`modPSerreTransgression`,
`modPSerre_exact_at_total`, `modPSerre_exact_at_fiber`, `modPSerre_exact_at_base`),
the acyclic-fiber isomorphism (`modPCohomology_iso_of_fiber_acyclic`), and the homotopy-fiber
specialization (`kanHofibR_modP_serre_exact`) for Kan fibrations over simply connected bases.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
open scoped SSet.modelCategoryQuillen BigOperators Classical
open SymmetryPhysics.Topology.GeometricBordism.KanHomotopy
open SymmetryPhysics.Topology.GeometricBordism.SimplicialHurewicz
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.ModPTopology
open SymmetryPhysics.Topology.GeometricBordism.ModPFilteredDGASS
open SymmetryPhysics.Topology.GeometricBordism.SimplicialSerre
open SymmetryPhysics.Topology.GeometricBordism.KanFibrationTriv
open SymmetryPhysics.Topology.GeometricBordism.SerreE2Edge
open SymmetryPhysics.Topology.GeometricBordism.TransgressionSS
open SymmetryPhysics.Topology.GeometricBordism.KanSpectrumHofib
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEM
open SymmetryPhysics.Topology.GeometricBordism.SimplicialEMLoop
open SymmetryPhysics.Topology.GeometricBordism.KanLoopPi

namespace SymmetryPhysics.Topology.GeometricBordism.ModPSerre

variable (p : ℕ)

private local instance (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    AddCommGroup (ModPNormRelCohomology p S A n) := Submodule.Quotient.addCommGroup _
private local instance (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    Module (ZMod p) (ModPNormRelCohomology p S A n) := Submodule.Quotient.module _

private lemma eilenbergSub_reduced' {B : SSet.{0}} (b₀ : B _⦋0⦌) (m : ℕ) :
    ∀ j < m, ∀ σ : (eilenbergSub B b₀ m : SSet.{0}) _⦋j⦌, σ = constSimplex (eilenbergSubBase B b₀ m) j :=
  fun _ hj σ => Subtype.ext (eilenbergSub_eq_const_of_lt hj σ.2)

private lemma eilenbergSub_zero_unique' {B : SSet.{0}} (b₀ : B _⦋0⦌) {m : ℕ} (hm : 2 ≤ m)
    (v : (eilenbergSub B b₀ m : SSet.{0}) _⦋0⦌) : v = eilenbergSubBase B b₀ m :=
  (eilenbergSub_reduced' b₀ m 0 (by omega) v).trans <| by
    change (eilenbergSub B b₀ m : SSet.{0}).map (⦋0⦌.const ⦋0⦌ 0).op _ = _
    rw [show ⦋0⦌.const ⦋0⦌ 0 = 𝟙 ⦋0⦌ from by ext a; exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.2)).symm, op_id]
    exact ConcreteCategory.congr_hom ((eilenbergSub B b₀ m : SSet.{0}).map_id (op ⦋0⦌)) _

private lemma kanPi_subsingleton_of_iso' {X Y : SSet.{0}} [KanComplex X] [KanComplex Y]
    (e : X ≅ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌} (hxy : e.hom.app (op ⦋0⦌) x₀ = y₀)
    {n : ℕ} (hY : Subsingleton (kanPi Y y₀ n)) : Subsingleton (kanPi X x₀ n) := ⟨fun a b => by
  have hyx : e.inv.app (op ⦋0⦌) y₀ = x₀ := by rw [← hxy]; exact ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋0⦌)) x₀
  have h1 := congrArg (kanPiMap e.inv hyx n) (hY.elim (kanPiMap e.hom hxy n a) (kanPiMap e.hom hxy n b))
  rw [← kanPiMap_comp, ← kanPiMap_comp] at h1
  have h2 : kanPiMap (𝟙 X) rfl n a = kanPiMap (𝟙 X) rfl n b := by simpa [e.hom_inv_id] using h1
  rwa [kanPiMap_id, kanPiMap_id] at h2⟩

private lemma modPE1_vanish_of_lt_m {E' B' : SSet.{0}} (p' : E' ⟶ B') {b₀' : B' _⦋0⦌} {m r : ℕ}
    (hred : ∀ k < m, ∀ σ : B' _⦋k⦌, σ = constSimplex b₀' k) (hr0 : 0 < r) (hrm : r < m) (q : ℕ) :
    Subsingleton ((modPSerreDGA p p').E 1 r q) := by
  have hempty : IsEmpty (B'.nonDegenerate r) := ⟨fun ⟨σ, hσ⟩ => hσ <| by rw [hred r hrm σ]; exact ⟨0, hr0, ⦋r⦌.const ⦋0⦌ 0, b₀', rfl⟩⟩
  exact (modPE1PullbackEquiv p p' r (r + q)).toEquiv.subsingleton

private lemma modPE1_vanish_of_fiber_vanish {E' B' : SSet.{0}} (p' : E' ⟶ B') [HomotopicalAlgebra.Fibration p']
    {b₀' : B' _⦋0⦌} (hB0 : ∀ v : B' _⦋0⦌, v = b₀') {q : ℕ}
    (hFq : Subsingleton (ModPCohomology p (kanFiber p' b₀' : SSet.{0}) q)) (r : ℕ) :
    Subsingleton ((modPSerreDGA p p').E 1 r q) := by
  have hN : Subsingleton (ModPNormCohomology p (kanFiber p' b₀' : SSet.{0}) q) := (modPNormCohomologyEquiv p _ q).toEquiv.subsingleton
  have hpi : ∀ b : B'.nonDegenerate r, Subsingleton (ModPNormRelCohomology p (simplexPullback p' b.1) (pullbackBoundary p' b.1) (r + q)) :=
    fun b => (simplexPullback_modPRelEquiv p p' hB0 b.1 q).toEquiv.subsingleton
  exact (modPE1PullbackEquiv p p' r (r + q)).toEquiv.subsingleton

private lemma modPE2_vanish_eilenberg {E B : SSet.{0}} [KanComplex B] (pMap : E ⟶ B)
    [HomotopicalAlgebra.Fibration pMap] (b₀ : B _⦋0⦌) {m n : ℕ} (hm : 2 ≤ m)
    (hF : ∀ q, 0 < q → q < n → Subsingleton (ModPCohomology p (kanFiber pMap b₀ : SSet.{0}) q))
    (r q : ℕ) (hr : 0 < r) (hq : 0 < q) (hrq : r + q < m + n) :
    Subsingleton ((modPSerreDGA p (eilenbergPullbackProj pMap b₀ m)).E 2 r q) := by
  let p' := eilenbergPullbackProj pMap b₀ m
  have hF' : ∀ q', 0 < q' → q' < n → Subsingleton (ModPCohomology p (kanFiber p' (eilenbergSubBase B b₀ m) : SSet.{0}) q') :=
    fun q' hq0 hqn => (modPCohomologyEquivOfIso p (eilenbergPullback_fiberIso pMap b₀ m) q').toEquiv.subsingleton_congr.mp (hF q' hq0 hqn)
  have h1 : Subsingleton ((modPSerreDGA p p').E 1 r q) :=
    if hrm : r < m then modPE1_vanish_of_lt_m p p' (eilenbergSub_reduced' b₀ m) hr hrm q
    else modPE1_vanish_of_fiber_vanish p p' (eilenbergSub_zero_unique' b₀ hm) (hF' q hq (by omega)) r
  have hsub : Subsingleton (LinearMap.ker ((modPSerreDGA p p').diff 1 r (r + q))) := ⟨fun a b => Subtype.ext (h1.elim a.1 b.1)⟩
  let S := Submodule.comap (LinearMap.ker ((modPSerreDGA p p').diff 1 r (r + q))).subtype ((modPSerreDGA p p').incomingRange 1 r (r + q))
  have : Subsingleton (LinearMap.ker ((modPSerreDGA p p').diff 1 r (r + q)) ⧸ S) :=
    ⟨fun a b => Submodule.Quotient.induction_on S a fun u => Submodule.Quotient.induction_on S b fun v =>
      (Submodule.Quotient.eq S).mpr (by rw [hsub.elim u v, sub_self]; exact S.zero_mem)⟩
  exact ((modPSerreDGA p p').pageSuccEquiv 1 r (r + q)).toEquiv.subsingleton

private lemma modPSerreBaseEdge_eval_one {E' B' : SSet.{0}} (p' : E' ⟶ B') [HomotopicalAlgebra.Fibration p']
    {b₀' : B' _⦋0⦌} (hB0 : ∀ v : B' _⦋0⦌, v = b₀')
    (f₀ : (kanFiber p' b₀' : SSet.{0}) _⦋0⦌) (hF0 : Subsingleton (kanPi (kanFiber p' b₀') f₀ 0))
    {s : ℕ} (b : B'.nonDegenerate s) :
    h0EvalEquiv p f₀ (modP_h0_eq_smul_one_of_connected p f₀ hF0)
      (simplexPullback_modPRelEquiv p p' hB0 b.1 0
        (modPNormRelCohomologyMap p (A₁ := pullbackBoundary p' b.1) (A₂ := SSet.boundary s)
          (simplexPullbackProj p' b.1) (fun _ _ h => h) s
          (modPNormRelCohomologyMk p Δ[s] (SSet.boundary s) s ⟨modPOmegaCochain p s, modPOmegaCochain_cocycle p s⟩))) = 1 := by
  let isoF := simplexPullback_fiber_iso p' hB0 b.1
  have hcomm : ∀ {m n : ℕ} (h : m = n) (x : ModPNormRelCohomology p Δ[s] (SSet.boundary s) m),
      kanFibration_over_simplex_modPRelEquiv p (simplexPullbackProj p' b.1) n
        (modPNormRelCohomologyCast p _ _ h (modPNormRelCohomologyMap p (A₁ := pullbackBoundary p' b.1) (A₂ := SSet.boundary s)
          (simplexPullbackProj p' b.1) (fun _ _ h => h) m x)) =
        modPNormRelCohomologyCast p _ _ h (modPNormRelCohomologyMap p
          (A₁ := modPProdSubcomplex (SSet.boundary s) _) (A₂ := SSet.boundary s) (fst Δ[s] _) (fun _ _ h => h) m x) := by
    rintro _ _ rfl x; exact kanFibration_over_simplex_modPRelEquiv_proj p (simplexPullbackProj p' b.1) _ x
  have hstep : kanFibration_over_simplex_modPRelEquiv p (simplexPullbackProj p' b.1) (0 + s)
      (modPNormRelCohomologyCast p _ _ (Nat.add_comm s 0)
        (modPNormRelCohomologyMap p (A₁ := pullbackBoundary p' b.1) (A₂ := SSet.boundary s)
          (simplexPullbackProj p' b.1) (fun _ _ h => h) s
          (modPNormRelCohomologyMk p Δ[s] (SSet.boundary s) s ⟨modPOmegaCochain p s, modPOmegaCochain_cocycle p s⟩))) =
      modPCrossOmegaEquiv p s 0 _ ((modPNormCohomologyEquiv p _ 0).symm (modPCohomologyOne p _)) :=
    (hcomm (Nat.add_comm s 0) _).trans (crossOmega_one_eq p _ s)
  change modPEvalAtBasepoint p f₀ (modPNormCohomologyEquiv p _ 0 ((modPNormCohomologyEquiv p _ 0).symm
    (modPCohomologyMap p isoF.inv 0 (modPNormCohomologyEquiv p _ 0 ((modPCrossOmegaEquiv p s 0 _).symm
      (kanFibration_over_simplex_modPRelEquiv p (simplexPullbackProj p' b.1) (0 + s)
        (modPNormRelCohomologyCast p _ _ (Nat.add_comm s 0)
          (modPNormRelCohomologyMap p (A₁ := pullbackBoundary p' b.1) (A₂ := SSet.boundary s)
            (simplexPullbackProj p' b.1) (fun _ _ h => h) s
            (modPNormRelCohomologyMk p Δ[s] (SSet.boundary s) s ⟨modPOmegaCochain p s, modPOmegaCochain_cocycle p s⟩))))))))) = 1
  rw [hstep, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]; rfl

private lemma modPSerreBaseEdgeMap_bijective_kan {E' B' : SSet.{0}} (p' : E' ⟶ B') [HomotopicalAlgebra.Fibration p']
    {b₀' : B' _⦋0⦌} (hB0 : ∀ v : B' _⦋0⦌, v = b₀')
    (f₀ : (kanFiber p' b₀' : SSet.{0}) _⦋0⦌) (hF0 : Subsingleton (kanPi (kanFiber p' b₀') f₀ 0)) (r : ℕ) :
    Function.Bijective (modPSerreBaseEdgeMap p p' 2 r le_rfl) :=
  modPSerreBaseEdgeMap_bijective_of_e1Bij p p' (fun s => by
    let eEval : ∀ b : B'.nonDegenerate s, ModPNormRelCohomology p (simplexPullback p' b.1) (pullbackBoundary p' b.1) (s + 0) ≃ₗ[ZMod p] ZMod p := fun b =>
      (simplexPullback_modPRelEquiv p p' hB0 b.1 0).trans (h0EvalEquiv p f₀ (modP_h0_eq_smul_one_of_connected p f₀ hF0))
    let Φ : (modPSerreDGA p p').E 1 s 0 ≃ₗ[ZMod p] (B'.nonDegenerate s → ZMod p) :=
      (modPE1PullbackEquiv p p' s (s + 0)).trans (LinearEquiv.piCongrRight eEval)
    suffices hcomp : ⇑Φ ∘ ⇑(modPE1BaseMap p p' s) = ⇑(modPNormCochainND p B' s) by
      exact (Function.Bijective.of_comp_iff' Φ.bijective _).mp (hcomp ▸ (modPNormCochainND p B' s).bijective)
    funext α; funext b
    change eEval b (modPE1PullbackEquiv p p' s (s + 0) (modPE1BaseMap p p' s α) b) = α.1 b.1
    rw [modPE1Pullback_baseMap, map_smul]; change α.1 b.1 * eEval b _ = α.1 b.1
    rw [show eEval b _ = 1 from modPSerreBaseEdge_eval_one p p' hB0 f₀ hF0 b, mul_one]) r

private lemma modPSerreFiberEdgeMap_bijective_kan {E' B' : SSet.{0}} (p' : E' ⟶ B') {b₀' : B' _⦋0⦌} {m : ℕ}
    (hm : 2 ≤ m) (hred : ∀ k < m, ∀ σ : B' _⦋k⦌, σ = constSimplex b₀' k) (q : ℕ) :
    Function.Bijective (modPSerreFiberEdgeMap p p' b₀' q) := by
  have hE11 : Subsingleton ((modPSerreDGA p p').E 1 1 q) := modPE1_vanish_of_lt_m p p' hred (by omega) (by omega) q
  have hB0 : ∀ v : B' _⦋0⦌, v = b₀' := fun v => (hred 0 (by omega) v).trans (by
    change B'.map (⦋0⦌.const ⦋0⦌ 0).op b₀' = b₀'
    rw [show ⦋0⦌.const ⦋0⦌ 0 = 𝟙 ⦋0⦌ from by ext a; exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.2)).symm, op_id]
    exact ConcreteCategory.congr_hom (B'.map_id (op ⦋0⦌)) b₀')
  let b0nd : B'.nonDegenerate 0 := ⟨b₀', mem_nonDegenerate_zero B' b₀'⟩
  have huniq : ∀ b : B'.nonDegenerate 0, b = b0nd := fun b => Subtype.ext (hB0 b.1)
  let isoFib : simplexPullback p' b₀' ≅ (fiberSubcomplex p' b₀' : SSet.{0}) :=
    { hom := { app := fun r => TypeCat.ofHom fun x => ⟨x.1.1, (Subcomplex.mem_ofSimplex_obj_iff b₀' _).mpr ⟨stdSimplex.objEquiv x.1.2, x.2.symm⟩⟩
               naturality := fun _ _ _ => rfl }
      inv := { app := fun r => TypeCat.ofHom fun y => ⟨(y.1, stdSimplex.objEquiv.symm (r.unop.const ⦋0⦌ 0)), by
                 rcases (Subcomplex.mem_ofSimplex_obj_iff b₀' _).mp y.2 with ⟨φ, hφ⟩
                 rw [← hφ, show φ = r.unop.const ⦋0⦌ 0 from by ext a; exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (φ.toOrderHom a).2)]; rfl⟩
               naturality := fun _ _ _ => by ext y; apply Subtype.ext; exact Prod.ext rfl (stdSimplex.objEquiv.injective (by ext a; rfl)) }
      hom_inv_id := by ext r x; apply Subtype.ext; exact Prod.ext rfl (stdSimplex.objEquiv.injective (by ext a; exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((stdSimplex.objEquiv x.1.2).toOrderHom a).2)).symm))
      inv_hom_id := by ext _ _; rfl }
  have hbd_empty : ∀ (k : ℕ) (x : (simplexPullback p' b₀') _⦋k⦌), x ∉ (pullbackBoundary p' b₀').obj (op ⦋k⦌) := fun k x hx => by
    have hx' : x.1.2 ∈ (SSet.boundary 0).obj (op ⦋k⦌) := hx
    rw [SSet.mem_boundary_iff_notMem_range] at hx'; rcases hx' with ⟨j, hj⟩; exact hj ⟨0, Fin.ext (by omega)⟩
  let eRel : ModPNormRelCohomology p (simplexPullback p' b₀') (pullbackBoundary p' b₀') q ≃ₗ[ZMod p]
      ModPNormCohomology p (fiberSubcomplex p' b₀' : SSet.{0}) q :=
    LinearEquiv.ofLinearMap
      (Submodule.mapQ _ _
        { toFun := fun c => ⟨modPNormCochainMap p isoFib.inv q c.1.1, by
            change modPNormCoboundary p _ q _ = 0
            rw [← modPNormCochainMap_coboundary, show modPNormCoboundary p _ q c.1.1 = 0 from congrArg Subtype.val c.2, map_zero]⟩
          map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
          map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
        (by cases q with | zero => simp [modPNormRelCoboundaries, modPNormCoboundaries] | succ k => rintro _ ⟨β, rfl⟩; exact ⟨modPNormCochainMap p isoFib.inv k β.1, Subtype.ext (modPNormCochainMap_coboundary p isoFib.inv k β.1).symm⟩))
      (Submodule.mapQ _ _
        { toFun := fun c => ⟨⟨modPNormCochainMap p isoFib.hom q c.1, fun σ h => absurd h (hbd_empty q σ)⟩,
            Subtype.ext (by change modPNormCoboundary p _ q (modPNormCochainMap p isoFib.hom q c.1) = 0; rw [← modPNormCochainMap_coboundary, show modPNormCoboundary p _ q c.1 = 0 from c.2, map_zero])⟩
          map_add' := fun _ _ => Subtype.ext (Subtype.ext (map_add _ _ _))
          map_smul' := fun _ _ => Subtype.ext (Subtype.ext (map_smul _ _ _)) }
        (by cases q with | zero => simp [modPNormRelCoboundaries, modPNormCoboundaries] | succ k => rintro _ ⟨β, rfl⟩; exact ⟨⟨modPNormCochainMap p isoFib.hom k β, fun σ h => absurd h (hbd_empty k σ)⟩, Subtype.ext (Subtype.ext (modPNormCochainMap_coboundary p isoFib.hom k β).symm)⟩))
      (LinearMap.ext fun x => Quotient.inductionOn' x fun c => congrArg (modPNormCohomologyMk p _ q) <| Subtype.ext <| Subtype.ext <| funext fun σ => by
        change c.1.1 ((isoFib.inv ≫ isoFib.hom).app (op ⦋q⦌) σ) = c.1.1 σ; rw [isoFib.inv_hom_id]; rfl)
      (LinearMap.ext fun x => Quotient.inductionOn' x fun c => congrArg (modPNormRelCohomologyMk p _ _ q) <| Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ =>
        congrArg c.1.1.1 (ConcreteCategory.congr_hom (NatTrans.congr_app isoFib.hom_inv_id (op ⦋q⦌)) σ))
  let eE2E1 : (modPSerreDGA p p').Page 2 0 q ≃ₗ[ZMod p] (modPSerreDGA p p').Page 1 0 q :=
    ((modPSerreDGA p p').pageSuccEquiv 1 0 q).trans <|
      LinearEquiv.ofBijective ((LinearMap.ker ((modPSerreDGA p p').diff 1 0 q)).subtype.comp <|
          Submodule.liftQ _ LinearMap.id (fun ⟨x, _⟩ hx => Subtype.ext <| by
            change x ∈ (modPSerreDGA p p').incomingRange 1 0 q at hx; unfold FilteredModPDGA.incomingRange at hx
            rw [dif_neg (by omega), Submodule.mem_bot] at hx; exact hx))
        ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx => Quotient.inductionOn' x (fun ⟨y, _⟩ hy => by have hy0 : y = 0 := hy; subst hy0; exact Submodule.zero_mem _) hx),
         fun y => ⟨Submodule.Quotient.mk ⟨y, by rw [LinearMap.mem_ker]; exact ((modPSerreDGA p p').pageCast 1 (Nat.zero_add 1) (by omega : q + 1 = 1 + q)).injective (hE11.elim _ _)⟩, rfl⟩⟩
  let eAll := eE2E1.trans ((modPE1PullbackEquiv p p' 0 q).trans
    ((LinearEquiv.ofBijective (LinearMap.proj b0nd) ⟨fun _ _ h => funext fun b => by rw [huniq b]; exact h,
      fun v => ⟨fun b => (huniq b).symm ▸ v, by simp⟩⟩).trans (eRel.trans (modPNormCohomologyEquiv p _ q))))
  have heq : (modPSerreFiberEdgeMap p p' b₀' q : _ → _) = eAll := funext fun x => Quotient.inductionOn' x fun _ => rfl
  rw [heq]; exact eAll.bijective

private def eilenbergModPFiberEdgeEquiv {E B : SSet.{0}} (pMap : E ⟶ B) (b₀ : B _⦋0⦌) {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    (modPSerreDGA p (eilenbergPullbackProj pMap b₀ m)).Page 2 0 k ≃ₗ[ZMod p]
      ModPCohomology p (fiberSubcomplex (eilenbergPullbackProj pMap b₀ m) (eilenbergSubBase B b₀ m) : SSet.{0}) k :=
  LinearEquiv.ofBijective (modPSerreFiberEdgeMap p (eilenbergPullbackProj pMap b₀ m) (eilenbergSubBase B b₀ m) k)
    (modPSerreFiberEdgeMap_bijective_kan p _ hm (eilenbergSub_reduced' b₀ m) k)

private def eilenbergModPBaseEdgeEquiv {E B : SSet.{0}} (pMap : E ⟶ B) [HomotopicalAlgebra.Fibration pMap]
    (b₀ : B _⦋0⦌) {m : ℕ} (hm : 2 ≤ m) (f₀ : (kanFiber pMap b₀ : SSet.{0}) _⦋0⦌)
    (hF0 : Subsingleton (kanPi (kanFiber pMap b₀) f₀ 0)) (k : ℕ) :
    ModPCohomology p (eilenbergSub B b₀ m : SSet.{0}) k ≃ₗ[ZMod p]
      (modPSerreDGA p (eilenbergPullbackProj pMap b₀ m)).E 2 k 0 := by
  let isoK := eilenbergPullback_fiberIso pMap b₀ m
  haveI : KanComplex (fiberSubcomplex (eilenbergPullbackProj pMap b₀ m) (eilenbergSubBase B b₀ m) : SSet.{0}) :=
    inferInstanceAs (KanComplex (kanFiber (eilenbergPullbackProj pMap b₀ m) (eilenbergSubBase B b₀ m) : SSet.{0}))
  haveI : KanComplex (fiberSubcomplex pMap b₀ : SSet.{0}) := inferInstanceAs (KanComplex (kanFiber pMap b₀ : SSet.{0}))
  exact LinearEquiv.ofBijective (modPSerreBaseEdgeMap p (eilenbergPullbackProj pMap b₀ m) 2 k le_rfl)
    (modPSerreBaseEdgeMap_bijective_kan p _ (eilenbergSub_zero_unique' b₀ hm) (isoK.inv.app (op ⦋0⦌) f₀)
      (kanPi_subsingleton_of_iso' isoK (by change (isoK.inv ≫ isoK.hom).app (op ⦋0⦌) f₀ = f₀; rw [isoK.inv_hom_id]; rfl) hF0) k)

private lemma baseEdge_comp_modPBaseEdge {E' B' : SSet.{0}} (p' : E' ⟶ B') (k : ℕ) (y : ModPCohomology p B' k) :
    modPNormCohomologyEquiv p E' k ((modPSerreDGA p p').baseEdge k (modPSerreBaseEdgeMap p p' 2 k le_rfl y)) =
      modPCohomologyMap p p' k y := by
  obtain ⟨w, rfl⟩ := (modPNormCohomologyEquiv p B' k).surjective y
  refine Submodule.Quotient.induction_on _ w fun η => ?_
  have hbase : modPSerreBaseEdgeMap p p' 2 k le_rfl (modPNormCohomologyEquiv p B' k (modPNormCohomologyMk p B' k η)) =
      (modPSerreDGA p p').pageMk 2 k k ⟨modPNormCochainMap p p' k η.1, modPNormCochainMap_mem_baseFilt p p' k η.1, by
        change modPNormCoboundary p E' k (modPNormCochainMap p p' k η.1) ∈ modPBaseFilt p p' (k + 2) (k + 1)
        rw [← modPNormCochainMap_coboundary, show modPNormCoboundary p B' k η.1 = 0 from η.2, map_zero]; exact (modPBaseFilt p p' _ _).zero_mem⟩ := by
    unfold modPSerreBaseEdgeMap; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]; rfl
  change modPNormCohomologyEquiv p E' k ((modPSerreDGA p p').baseEdge k
    (modPSerreBaseEdgeMap p p' 2 k le_rfl (modPNormCohomologyEquiv p B' k (modPNormCohomologyMk p B' k η)))) =
    modPCohomologyMap p p' k (modPNormCohomologyEquiv p B' k (modPNormCohomologyMk p B' k η))
  rw [hbase]; rfl

/-- **Mod-`p` Serre Transgression:** `τ : H^k(F; 𝔽_p) →ₗ H^{k+1}(B; 𝔽_p)` for `1 ≤ k`, `k + 1 < m + n`. -/
def modPSerreTransgression {E B : SSet.{0}} [KanComplex B] (pMap : E ⟶ B) [HomotopicalAlgebra.Fibration pMap]
    (b₀ : B _⦋0⦌) {m n : ℕ} (hm : 2 ≤ m) (hB : ∀ j < m, Subsingleton (kanPi B b₀ j))
    (f₀ : (kanFiber pMap b₀ : SSet.{0}) _⦋0⦌) (hF0 : Subsingleton (kanPi (kanFiber pMap b₀) f₀ 0))
    (hF : ∀ q, 0 < q → q < n → Subsingleton (ModPCohomology p (kanFiber pMap b₀ : SSet.{0}) q))
    {k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 < m + n) :
    ModPCohomology p (fiberSubcomplex pMap b₀ : SSet.{0}) k →ₗ[ZMod p] ModPCohomology p B (k + 1) :=
  (eilenbergBase_modPCohomologyEquiv p b₀ m hB (k + 1)).symm.toLinearMap.comp <|
    (eilenbergModPBaseEdgeEquiv p pMap b₀ hm f₀ hF0 (k + 1)).symm.toLinearMap.comp <|
      ((modPSerreDGA p (eilenbergPullbackProj pMap b₀ m)).dgaTransgression hk
        (fun r q hr hq h => modPE2_vanish_eilenberg p pMap b₀ hm hF r q hr hq (by omega))
        (fun r q hr hq h => modPE2_vanish_eilenberg p pMap b₀ hm hF r q hr hq (by omega))).comp <|
        (eilenbergModPFiberEdgeEquiv p pMap b₀ hm k).symm.toLinearMap.comp (modPCohomologyEquivOfIso p (eilenbergPullback_fiberIso pMap b₀ m) k).toLinearMap

section MainSerre

variable {E B : SSet.{0}} [KanComplex B] (pMap : E ⟶ B) [HomotopicalAlgebra.Fibration pMap]
  (b₀ : B _⦋0⦌) {m n : ℕ} (hm : 2 ≤ m) (hB : ∀ j < m, Subsingleton (kanPi B b₀ j))
  (f₀ : (kanFiber pMap b₀ : SSet.{0}) _⦋0⦌) (hF0 : Subsingleton (kanPi (kanFiber pMap b₀) f₀ 0))
  (hF : ∀ q, 0 < q → q < n → Subsingleton (ModPCohomology p (kanFiber pMap b₀ : SSet.{0}) q))

include hm hB f₀ hF0 hF

/-- **Mod-`p` Serre exactness at `H^k(E; 𝔽_p)`:** `im(p^*) = ker(i^*)` for `1 ≤ k < m + n`. -/
theorem modPSerre_exact_at_total {k : ℕ} (hk : 1 ≤ k) (hkn : k < m + n) :
    LinearMap.range (modPCohomologyMap p pMap k) =
      LinearMap.ker (modPCohomologyMap p (fiberSubcomplex pMap b₀).ι k) := by
  let p' := eilenbergPullbackProj pMap b₀ m; let b₀' := eilenbergSubBase B b₀ m
  let eE := eilenbergPullback_modPCohomologyEquiv p pMap b₀ m hB k; let eB := eilenbergBase_modPCohomologyEquiv p b₀ m hB k
  let eN : (modPSerreDGA p p').Cohomology k ≃ₗ[ZMod p] ModPCohomology p (eilenbergPullback pMap b₀ m : SSet.{0}) k :=
    modPNormCohomologyEquiv p (eilenbergPullback pMap b₀ m : SSet.{0}) k
  let eFiso := modPCohomologyEquivOfIso p (eilenbergPullback_fiberIso pMap b₀ m) k
  let eFib := eilenbergModPFiberEdgeEquiv p pMap b₀ hm k; let eBas := eilenbergModPBaseEdgeEquiv p pMap b₀ hm f₀ hF0 k
  have hdga := (modPSerreDGA p p').dga_exact_at_total hk (fun r hr hrk => modPE2_vanish_eilenberg p pMap b₀ hm hF r (k - r) hr (by omega) (by omega))
  have hfib_comm : ∀ x, modPSerreFiberEdgeMap p p' b₀' k ((modPSerreDGA p p').fiberEdge k x) =
      modPCohomologyMap p (fiberSubcomplex p' b₀').ι k (eN x) := fun x => Submodule.Quotient.induction_on _ x fun _ => rfl
  ext x; constructor
  · rintro ⟨y, rfl⟩
    have hpE : eE (modPCohomologyMap p pMap k y) = modPCohomologyMap p p' k (eB y) := Submodule.Quotient.induction_on _ y fun _ => rfl
    have hmem : (modPSerreDGA p p').baseEdge k (eBas (eB y)) = eN.symm (eE (modPCohomologyMap p pMap k y)) :=
      eN.injective (by rw [LinearEquiv.apply_symm_apply, hpE]; exact baseEdge_comp_modPBaseEdge p p' k (eB y))
    have hker : (modPSerreDGA p p').fiberEdge k (eN.symm (eE (modPCohomologyMap p pMap k y))) = 0 := by
      have : eN.symm (eE (modPCohomologyMap p pMap k y)) ∈ LinearMap.range ((modPSerreDGA p p').baseEdge k) := ⟨eBas (eB y), hmem⟩
      rw [hdga] at this; exact this
    have hfi := (congrArg (modPSerreFiberEdgeMap p p' b₀' k) hker).trans (map_zero _)
    rw [hfib_comm, LinearEquiv.apply_symm_apply] at hfi
    rw [LinearMap.mem_ker]; apply eFiso.injective; rw [map_zero]
    exact (show eFiso (modPCohomologyMap p (fiberSubcomplex pMap b₀).ι k (modPCohomologyMap p pMap k y)) =
      modPCohomologyMap p (fiberSubcomplex p' b₀').ι k (eE (modPCohomologyMap p pMap k y)) from Submodule.Quotient.induction_on _ y fun _ => rfl).trans hfi
  · intro hx; rw [LinearMap.mem_ker] at hx
    have hfi : modPSerreFiberEdgeMap p p' b₀' k ((modPSerreDGA p p').fiberEdge k (eN.symm (eE x))) = 0 := by
      rw [hfib_comm, LinearEquiv.apply_symm_apply,
        show modPCohomologyMap p (fiberSubcomplex p' b₀').ι k (eE x) = eFiso (modPCohomologyMap p (fiberSubcomplex pMap b₀).ι k x) from Submodule.Quotient.induction_on _ x fun _ => rfl, hx, map_zero]
    have hker : eN.symm (eE x) ∈ LinearMap.ker ((modPSerreDGA p p').fiberEdge k) := eFib.injective (hfi.trans (map_zero _).symm)
    rw [← hdga] at hker; rcases hker with ⟨z, hz⟩; obtain ⟨y', rfl⟩ := eBas.surjective z
    refine ⟨eB.symm y', eE.injective ?_⟩
    have hpE : eE (modPCohomologyMap p pMap k (eB.symm y')) = modPCohomologyMap p p' k y' := by
      rw [show eE (modPCohomologyMap p pMap k (eB.symm y')) = modPCohomologyMap p p' k (eB (eB.symm y')) from Submodule.Quotient.induction_on _ (eB.symm y') fun _ => rfl, LinearEquiv.apply_symm_apply]
    rw [hpE, ← baseEdge_comp_modPBaseEdge p p' k y']; exact (congrArg eN hz).trans (eN.apply_symm_apply _)

/-- **Mod-`p` Serre exactness at `H^k(F; 𝔽_p)`:** `im(i^*) = ker(τ)` for `1 ≤ k`, `k + 1 < m + n`. -/
theorem modPSerre_exact_at_fiber {k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 < m + n) :
    LinearMap.range (modPCohomologyMap p (fiberSubcomplex pMap b₀).ι k) =
      LinearMap.ker (modPSerreTransgression p pMap b₀ hm hB f₀ hF0 hF hk hkn) := by
  let p' := eilenbergPullbackProj pMap b₀ m; let b₀' := eilenbergSubBase B b₀ m
  let eE := eilenbergPullback_modPCohomologyEquiv p pMap b₀ m hB k; let eB := eilenbergBase_modPCohomologyEquiv p b₀ m hB (k + 1)
  let eN : (modPSerreDGA p p').Cohomology k ≃ₗ[ZMod p] ModPCohomology p (eilenbergPullback pMap b₀ m : SSet.{0}) k :=
    modPNormCohomologyEquiv p (eilenbergPullback pMap b₀ m : SSet.{0}) k
  let eFiso := modPCohomologyEquivOfIso p (eilenbergPullback_fiberIso pMap b₀ m) k
  let eFib := eilenbergModPFiberEdgeEquiv p pMap b₀ hm k; let eBas := eilenbergModPBaseEdgeEquiv p pMap b₀ hm f₀ hF0 (k + 1)
  let hvanK := fun r q hr hq (h : r + q = k) => modPE2_vanish_eilenberg p pMap b₀ hm hF r q hr hq (by omega)
  let hvanK1 := fun r q hr hq (h : r + q = k + 1) => modPE2_vanish_eilenberg p pMap b₀ hm hF r q hr hq (by omega)
  have hdga := (modPSerreDGA p p').dga_exact_at_fiber hk hvanK hvanK1
  have hfib_comm : ∀ x, modPSerreFiberEdgeMap p p' b₀' k ((modPSerreDGA p p').fiberEdge k x) =
      modPCohomologyMap p (fiberSubcomplex p' b₀').ι k (eN x) := fun x => Submodule.Quotient.induction_on _ x fun _ => rfl
  ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker]
  have hker_iff : modPSerreTransgression p pMap b₀ hm hB f₀ hF0 hF hk hkn x = 0 ↔
      eFib.symm (eFiso x) ∈ LinearMap.ker ((modPSerreDGA p p').dgaTransgression hk hvanK hvanK1) := by
    change eB.symm (eBas.symm ((modPSerreDGA p p').dgaTransgression hk hvanK hvanK1 (eFib.symm (eFiso x)))) = 0 ↔ _
    simp only [LinearEquiv.map_eq_zero_iff, LinearMap.mem_ker]
  rw [hker_iff, ← hdga, LinearMap.mem_range]; constructor
  · rintro ⟨u, rfl⟩; refine ⟨eN.symm (eE u), eFib.injective ?_⟩
    rw [LinearEquiv.apply_symm_apply]; change modPSerreFiberEdgeMap p p' b₀' k ((modPSerreDGA p p').fiberEdge k (eN.symm (eE u))) = _
    rw [hfib_comm, LinearEquiv.apply_symm_apply]; exact Submodule.Quotient.induction_on _ u fun _ => rfl
  · rintro ⟨w, hw⟩; refine ⟨eE.symm (eN w), eFiso.injective ?_⟩
    have h1 : modPSerreFiberEdgeMap p p' b₀' k ((modPSerreDGA p p').fiberEdge k w) = eFiso x := by
      have := congrArg eFib hw; rwa [LinearEquiv.apply_symm_apply] at this
    rw [hfib_comm] at h1
    rw [show eFiso (modPCohomologyMap p (fiberSubcomplex pMap b₀).ι k (eE.symm (eN w))) =
      modPCohomologyMap p (fiberSubcomplex p' b₀').ι k (eE (eE.symm (eN w))) from Submodule.Quotient.induction_on _ (eE.symm (eN w)) fun _ => rfl,
      LinearEquiv.apply_symm_apply, h1]

/-- **Mod-`p` Serre exactness at `H^{k+1}(B; 𝔽_p)`:** `ker(p^*) = im(τ)` for `1 ≤ k`, `k + 1 < m + n`. -/
theorem modPSerre_exact_at_base {k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 < m + n) :
    LinearMap.ker (modPCohomologyMap p pMap (k + 1)) =
      LinearMap.range (modPSerreTransgression p pMap b₀ hm hB f₀ hF0 hF hk hkn) := by
  let p' := eilenbergPullbackProj pMap b₀ m
  let eE := eilenbergPullback_modPCohomologyEquiv p pMap b₀ m hB (k + 1); let eB := eilenbergBase_modPCohomologyEquiv p b₀ m hB (k + 1)
  let eN : (modPSerreDGA p p').Cohomology (k + 1) ≃ₗ[ZMod p] ModPCohomology p (eilenbergPullback pMap b₀ m : SSet.{0}) (k + 1) :=
    modPNormCohomologyEquiv p (eilenbergPullback pMap b₀ m : SSet.{0}) (k + 1)
  let eFiso := modPCohomologyEquivOfIso p (eilenbergPullback_fiberIso pMap b₀ m) k
  let eFib := eilenbergModPFiberEdgeEquiv p pMap b₀ hm k; let eBas := eilenbergModPBaseEdgeEquiv p pMap b₀ hm f₀ hF0 (k + 1)
  let hvanK := fun r q hr hq (h : r + q = k) => modPE2_vanish_eilenberg p pMap b₀ hm hF r q hr hq (by omega)
  let hvanK1 := fun r q hr hq (h : r + q = k + 1) => modPE2_vanish_eilenberg p pMap b₀ hm hF r q hr hq (by omega)
  have hdga := (modPSerreDGA p p').dga_exact_at_base hk hvanK hvanK1
  ext y; simp only [LinearMap.mem_ker, LinearMap.mem_range]
  have hp_iff : modPCohomologyMap p pMap (k + 1) y = 0 ↔ eBas (eB y) ∈ LinearMap.ker ((modPSerreDGA p p').baseEdge (k + 1)) := by
    rw [LinearMap.mem_ker]
    have h1 : eN ((modPSerreDGA p p').baseEdge (k + 1) (eBas (eB y))) = eE (modPCohomologyMap p pMap (k + 1) y) :=
      (baseEdge_comp_modPBaseEdge p p' (k + 1) (eB y)).trans (Submodule.Quotient.induction_on _ y fun _ => rfl)
    rw [← eE.map_eq_zero_iff, ← h1, eN.map_eq_zero_iff]
  rw [hp_iff, hdga, LinearMap.mem_range]; constructor
  · rintro ⟨z, hz⟩; refine ⟨eFiso.symm (eFib z), eB.injective (eBas.injective ?_)⟩
    change eBas (eB (eB.symm (eBas.symm ((modPSerreDGA p p').dgaTransgression hk hvanK hvanK1 (eFib.symm (eFiso (eFiso.symm (eFib z)))))))) = _
    simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]; exact hz
  · rintro ⟨x, rfl⟩; refine ⟨eFib.symm (eFiso x), ?_⟩
    change (modPSerreDGA p p').dgaTransgression hk hvanK hvanK1 (eFib.symm (eFiso x)) =
      eBas (eB (eB.symm (eBas.symm ((modPSerreDGA p p').dgaTransgression hk hvanK hvanK1 (eFib.symm (eFiso x))))))
    simp only [LinearEquiv.apply_symm_apply]

end MainSerre

/-- **Mod-`p` Acyclic-Fiber Isomorphism (Kan Fibration):** over a simply connected base `B`, if the
fiber `F` is connected with `H^q(F; 𝔽_p) = 0` for all `q > 0`, then `p^* : H^k(B; 𝔽_p) →ₗ H^k(E; 𝔽_p)`
is bijective for every `k ≥ 1`. -/
theorem modPCohomology_iso_of_fiber_acyclic {E B : SSet.{0}} [KanComplex B] (pMap : E ⟶ B)
    [HomotopicalAlgebra.Fibration pMap] (b₀ : B _⦋0⦌) (hB : ∀ j < 2, Subsingleton (kanPi B b₀ j))
    (f₀ : (kanFiber pMap b₀ : SSet.{0}) _⦋0⦌) (hF0 : Subsingleton (kanPi (kanFiber pMap b₀) f₀ 0))
    (hF : ∀ q, 0 < q → Subsingleton (ModPCohomology p (kanFiber pMap b₀ : SSet.{0}) q))
    {k : ℕ} (hk : 1 ≤ k) : Function.Bijective (modPCohomologyMap p pMap k) := by
  have hsurj : Function.Surjective (modPCohomologyMap p pMap k) := fun x => by
    have hx : x ∈ LinearMap.ker (modPCohomologyMap p (fiberSubcomplex pMap b₀).ι k) := by rw [LinearMap.mem_ker]; exact (hF k hk).elim _ 0
    rw [← modPSerre_exact_at_total p pMap b₀ le_rfl hB f₀ hF0 (fun q hq _ => hF q hq) hk (n := k) (by omega)] at hx; exact hx
  refine ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun y hy => ?_), hsurj⟩
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero =>
      exact ((modPCohomologyEquivSimp p B 1).toEquiv.subsingleton_congr.mpr
        (hurewicz_cohomology_vanish (ZMod p) b₀ (by omega) (by omega) hB)).elim y 0
    | succ k'' =>
      rw [modPSerre_exact_at_base p pMap b₀ le_rfl hB f₀ hF0 (fun q hq _ => hF q hq) (k := k'' + 1) (by omega) (n := k'' + 2) (by omega)] at hy
      rcases hy with ⟨x, rfl⟩
      have hx0 : x = (0 : ModPCohomology p (fiberSubcomplex pMap b₀ : SSet.{0}) (k'' + 1)) := (hF (k'' + 1) (by omega)).elim x 0
      rw [hx0, map_zero]; exact Submodule.zero_mem _

/-- **Mod-`p` Serre Exact Sequence for `kanHofibR f y₀`:** exact sequence
`H^k(X; 𝔽_p) → H^k(kanHofibR f y₀; 𝔽_p) → H^k(Ω_R Y; 𝔽_p) --τ--> H^{k+1}(X; 𝔽_p)`
for `1 ≤ k`, `k + 1 < m + n`. -/
theorem kanHofibR_modP_serre_exact {X Y : SSet.{0}} [KanComplex X] [KanComplex Y]
    (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌} (hfx : f.app (op ⦋0⦌) x₀ = y₀)
    {m n : ℕ} (hm : 2 ≤ m) (hX : ∀ j < m, Subsingleton (kanPi X x₀ j))
    (hL0 : Subsingleton (kanPi (kanLoopSpaceR Y y₀) (kanLoopRBase Y y₀) 0))
    (hL : ∀ q, 0 < q → q < n → Subsingleton (ModPCohomology p (kanLoopSpaceR Y y₀) q))
    {k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 < m + n) :
    ∃ τ : ModPCohomology p (kanLoopSpaceR Y y₀) k →ₗ[ZMod p] ModPCohomology p X (k + 1),
      LinearMap.range (modPCohomologyMap p (kanHofibRProj f y₀) k) =
        LinearMap.ker (modPCohomologyMap p (kanHofibRFiberIncl f hfx) k) ∧
      LinearMap.range (modPCohomologyMap p (kanHofibRFiberIncl f hfx) k) = LinearMap.ker τ ∧
      LinearMap.ker (modPCohomologyMap p (kanHofibRProj f y₀) (k + 1)) = LinearMap.range τ := by
  let iso := kanLoopRIsoHofibRFiber f hfx
  let f₀ : (kanFiber (kanHofibRProj f y₀) x₀ : SSet.{0}) _⦋0⦌ := iso.hom.app (op ⦋0⦌) (kanLoopRBase Y y₀)
  have hF0 : Subsingleton (kanPi (kanFiber (kanHofibRProj f y₀) x₀) f₀ 0) :=
    kanPi_subsingleton_of_iso' iso.symm (by change (iso.hom ≫ iso.inv).app (op ⦋0⦌) (kanLoopRBase Y y₀) = _; rw [iso.hom_inv_id]; rfl) hL0
  have hF : ∀ q, 0 < q → q < n → Subsingleton (ModPCohomology p (kanFiber (kanHofibRProj f y₀) x₀ : SSet.{0}) q) :=
    fun q hq0 hqn => (modPCohomologyEquivOfIso p iso q).toEquiv.subsingleton_congr.mpr (hL q hq0 hqn)
  let eL : ModPCohomology p (fiberSubcomplex (kanHofibRProj f y₀) x₀ : SSet.{0}) k ≃ₗ[ZMod p]
      ModPCohomology p (kanLoopSpaceR Y y₀) k := modPCohomologyEquivOfIso p iso k
  have hcomp_incl : modPCohomologyMap p (kanHofibRFiberIncl f hfx) k =
      eL.toLinearMap.comp (modPCohomologyMap p (fiberSubcomplex (kanHofibRProj f y₀) x₀).ι k) :=
    LinearMap.ext fun u => Submodule.Quotient.induction_on _ u fun _ => rfl
  let τ₀ := modPSerreTransgression p (kanHofibRProj f y₀) x₀ hm hX f₀ hF0 hF hk hkn
  refine ⟨τ₀.comp eL.symm.toLinearMap, ?_, ?_, ?_⟩
  · rw [modPSerre_exact_at_total p (kanHofibRProj f y₀) x₀ hm hX f₀ hF0 hF hk (by omega), hcomp_incl]; ext u; simp [LinearMap.mem_ker]
  · rw [hcomp_incl, LinearMap.range_comp, modPSerre_exact_at_fiber p (kanHofibRProj f y₀) x₀ hm hX f₀ hF0 hF hk hkn]
    ext v; simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.comp_apply, LinearEquiv.coe_coe]
    exact ⟨fun ⟨u, hu, huv⟩ => by rw [← huv, LinearEquiv.symm_apply_apply]; exact hu, fun hv => ⟨eL.symm v, hv, LinearEquiv.apply_symm_apply _ _⟩⟩
  · rw [modPSerre_exact_at_base p (kanHofibRProj f y₀) x₀ hm hX f₀ hF0 hF hk hkn]
    ext y; simp only [LinearMap.mem_range]
    exact ⟨fun ⟨u, hu⟩ => ⟨eL u, by change τ₀ (eL.symm (eL u)) = y; rw [LinearEquiv.symm_apply_apply]; exact hu⟩,
      fun ⟨v, hv⟩ => ⟨eL.symm v, hv⟩⟩

/-- Non-vacuous sanity check: `modPCohomology_iso_of_fiber_acyclic` gives a mod-`3` cohomology
bijection for `fst : K(ℤ/3, 2) ⊗ Δ[0] ⟶ K(ℤ/3, 2)` in every degree `k ≥ 1`. -/
theorem modPSerreExact_sanity (k : ℕ) (hk : 1 ≤ k) :
    Function.Bijective (modPCohomologyMap 3 (fst (SimplicialEM.simplicialEM (ZMod 3) 2) (Δ[0] : SSet.{0})) k) := by
  let B := SimplicialEM.simplicialEM (ZMod 3) 2; let b₀ := SimplicialEM.simplicialEMBase (ZMod 3) 2
  let d₀ : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  have hsub0 : ∀ (r : ℕ) (x y : (Δ[0] : SSet.{0}) _⦋r⦌), x = y := fun _ x y => stdSimplex.objEquiv.injective (by
    ext a; exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((stdSimplex.objEquiv x).toOrderHom a).2)).trans
      (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((stdSimplex.objEquiv y).toOrderHom a).2)).symm)
  have : HomotopicalAlgebra.Fibration (fst B (Δ[0] : SSet.{0})) := by
    rw [modelCategoryQuillen.fibration_iff]; rintro _ _ _ h
    simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at h; obtain ⟨r, ⟨i⟩⟩ := h
    refine ⟨fun {u v} huv => ⟨⟨⟨lift v (SSet.const d₀), CartesianMonoidalCategory.hom_ext _ _ (by rw [Category.assoc, lift_fst]; exact huv.w.symm) (by ext), by simp⟩⟩⟩⟩
  have hB : ∀ j < 2, Subsingleton (kanPi B b₀ j) := fun _ hj => kanPi_simplicialEM_ne (ZMod 3) (by omega)
  let f₀ : (kanFiber (fst B (Δ[0] : SSet.{0})) b₀ : SSet.{0}) _⦋0⦌ := ⟨(b₀, d₀), (Subcomplex.mem_ofSimplex_obj_iff b₀ _).mpr ⟨𝟙 ⦋0⦌, rfl⟩⟩
  have hFpi : ∀ j, Subsingleton (kanPi (kanFiber (fst B (Δ[0] : SSet.{0})) b₀) f₀ j) := fun j => ⟨fun a b => by
    dsimp only [kanPi] at a b; obtain ⟨s, rfl⟩ := Quot.exists_rep a; obtain ⟨t, rfl⟩ := Quot.exists_rep b
    congr 1; apply RelativeMorphism.ext; ext q x; apply Subtype.ext; refine Prod.ext ?_ (hsub0 _ _ _)
    rcases (Subcomplex.mem_ofSimplex_obj_iff b₀ _).mp (s.map.app q x).2 with ⟨φx, hφx⟩
    rcases (Subcomplex.mem_ofSimplex_obj_iff b₀ _).mp (t.map.app q x).2 with ⟨φy, hφy⟩
    have hφ : φx = φy := by ext a; exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (φx.toOrderHom a).2)).trans (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (φy.toOrderHom a).2)).symm
    change (fst B (Δ[0] : SSet.{0})).app _ (s.map.app q x).1 = (fst B (Δ[0] : SSet.{0})).app _ (t.map.app q x).1; rw [← hφx, ← hφy, hφ]⟩
  exact modPCohomology_iso_of_fiber_acyclic 3 (fst B (Δ[0] : SSet.{0})) b₀ hB f₀ (hFpi 0) (fun q hq =>
    (modPCohomologyEquivSimp 3 _ q).toEquiv.subsingleton_congr.mpr (hurewicz_cohomology_vanish (ZMod 3) f₀ hq (Nat.lt_succ_self q) (fun j _ => hFpi j))) hk

end SymmetryPhysics.Topology.GeometricBordism.ModPSerre
