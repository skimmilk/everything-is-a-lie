/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.OddPrimaryAndFiniteType.ModPSerreE2
import SymmetryPhysics.Topology.GeometricBordism.SpectralSequencesAndAdams.SerreE2EdgeMaps

/-!
# Mod-`p` Serre Edge Maps and Simplex-Trivial Acyclic-Fiber Isomorphism

Constructs the mod-`p` Eilenberg pullback equivalences, fiberwise homotopy triviality over `Δ[r]`,
Serre base and fiber edge maps (`modPSerreBaseEdgeMap`, `modPSerreFiberEdgeMap`), and proves
`modPCohomology_iso_of_simplexTrivial_fiber_acyclic`: for any `SimplexTrivialFibration pMap F`
whose fiber `F` has `H^0(F; 𝔽_p) ≃ 𝔽_p` and `H^q(F; 𝔽_p) = 0` for `0 < q < D`,
`pMap^* : H^d(B; 𝔽_p) →ₗ H^d(E; 𝔽_p)` is bijective for every `d < D`.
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

namespace SymmetryPhysics.Topology.GeometricBordism.ModPSerre

variable (p : ℕ)

private local instance (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    AddCommGroup (ModPNormRelCohomology p S A n) := Submodule.Quotient.addCommGroup _
private local instance (S : SSet.{0}) (A : S.Subcomplex) (n : ℕ) :
    Module (ZMod p) (ModPNormRelCohomology p S A n) := Submodule.Quotient.module _

/-! ### 1. Retraction, Fiberwise Triviality, and Edge Maps -/

def modPCohomologyEquivOfRetract {A X : SSet.{0}} (i : A ⟶ X) (r : X ⟶ A)
    (H : X ⊗ Δ[1] ⟶ X) (hir : i ≫ r = 𝟙 A) (hH0 : ι₀ ≫ H = 𝟙 X) (hH1 : ι₁ ≫ H = r ≫ i) (k : ℕ) :
    ModPCohomology p X k ≃ₗ[ZMod p] ModPCohomology p A k :=
  LinearEquiv.ofLinearMap (modPCohomologyMap p i k) (modPCohomologyMap p r k)
    (by rw [← modPCohomologyMap_comp, hir, modPCohomologyMap_id])
    (by
      rw [← modPCohomologyMap_comp]
      exact (modPCohomologyMap_eq_of_homotopy p { h := H, h₀ := hH0, h₁ := hH1, rel := by ext q ⟨⟨_, hx⟩, _⟩; exact hx.elim } k).symm.trans
        (modPCohomologyMap_id p X k))

/-- Cohomology isomorphism `H^k(E; 𝔽_p) ≃ₗ H^k(eilenbergPullback pMap b₀ m; 𝔽_p)`. -/
def eilenbergPullback_modPCohomologyEquiv {E B : SSet.{0}} [KanComplex B] (pMap : E ⟶ B)
    [HomotopicalAlgebra.Fibration pMap] (b₀ : B _⦋0⦌) (m : ℕ)
    (hconn : ∀ k < m, Subsingleton (kanPi B b₀ k)) (k : ℕ) :
    ModPCohomology p E k ≃ₗ[ZMod p] ModPCohomology p (eilenbergPullback pMap b₀ m : SSet.{0}) k :=
  let hex := eilenbergPullbackRetract pMap b₀ m hconn
  modPCohomologyEquivOfRetract p (eilenbergPullback pMap b₀ m).ι hex.choose hex.choose_spec.choose
    hex.choose_spec.choose_spec.choose_spec.choose_spec.1
    hex.choose_spec.choose_spec.choose_spec.choose_spec.2.1
    hex.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1 k

/-- Cohomology isomorphism `H^k(B; 𝔽_p) ≃ₗ H^k(eilenbergSub B b₀ m; 𝔽_p)`. -/
def eilenbergBase_modPCohomologyEquiv {B : SSet.{0}} [KanComplex B] (b₀ : B _⦋0⦌) (m : ℕ)
    (hconn : ∀ k < m, Subsingleton (kanPi B b₀ k)) (k : ℕ) :
    ModPCohomology p B k ≃ₗ[ZMod p] ModPCohomology p (eilenbergSub B b₀ m : SSet.{0}) k :=
  let hex := eilenbergRetract b₀ m hconn
  modPCohomologyEquivOfRetract p (eilenbergSub B b₀ m).ι hex.choose hex.choose_spec.choose
    hex.choose_spec.choose_spec.1 hex.choose_spec.choose_spec.2.1 hex.choose_spec.choose_spec.2.2.1 k

/-- On a connected Kan complex `F`, every `0`-cohomology class is a multiple of `modPCohomologyOne`. -/
lemma modP_h0_eq_smul_one_of_connected {F : SSet.{0}} [KanComplex F] (f₀ : F _⦋0⦌)
    (h0 : Subsingleton (kanPi F f₀ 0)) (u : ModPCohomology p F 0) :
    u = modPEvalAtBasepoint p f₀ u • modPCohomologyOne p F := by
  refine Quotient.inductionOn' u fun c => congrArg (modPCohomologyMk p F 0) <| Subtype.ext <| funext fun v => ?_
  let s : F.PtSimplex 0 f₀ := { map := SSet.yonedaEquiv.symm v, comm := boundary.hom_ext₀ }
  obtain ⟨R⟩ := kanPiMk_eq_iff.mp (h0.elim (kanPiMk RelativeMorphism.const) (kanPiMk s))
  have hd := congrFun c.2 (SSet.yonedaEquiv R.map)
  rw [modPCoboundary_apply, Fin.sum_univ_two] at hd
  have hd0 : F.δ 0 (SSet.yonedaEquiv R.map) = f₀ := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, show (0 : Fin 2) = (Fin.last 0).castSucc from rfl, R.δ_castSucc_map]
    exact SSet.yonedaEquiv_const f₀
  have hd1 : F.δ 1 (SSet.yonedaEquiv R.map) = v := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, show (1 : Fin 2) = (Fin.last 0).succ from rfl, R.δ_succ_map]
    exact SSet.yonedaEquiv.apply_symm_apply v
  simp only [hd0, hd1, Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul, Pi.zero_apply] at hd
  change c.1 v = c.1 f₀ * 1; rw [mul_one]; linear_combination -hd

def kanFibration_over_simplex_modPRelEquiv {X : SSet.{0}} {r : ℕ} (q : X ⟶ Δ[r])
    [HomotopicalAlgebra.Fibration q] (k : ℕ) :
    let F := kanFiber q (lastVertex r)
    ModPNormRelCohomology p X ((SSet.boundary r).preimage q) k ≃ₗ[ZMod p]
      ModPNormRelCohomology p (Δ[r] ⊗ (F : SSet.{0})) (modPProdSubcomplex (SSet.boundary r) (F : SSet.{0})) k :=
  let F := kanFiber q (lastVertex r)
  let hex := kanFibration_over_simplex_homotopyEquiv q
  let φ := hex.choose; let ψ := hex.choose_spec.choose
  let H₁ := hex.choose_spec.choose_spec.choose; let H₂ := hex.choose_spec.choose_spec.choose_spec.choose
  have hφq := hex.choose_spec.choose_spec.choose_spec.choose_spec.1
  have hψfst := hex.choose_spec.choose_spec.choose_spec.choose_spec.2.1
  have hH₁0 := hex.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1
  have hH₁1 := hex.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.1
  have hH₁fst := hex.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.1
  have hH₂0 := hex.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.1
  have hH₂1 := hex.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.1
  have hH₂q := hex.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2.2.2.2
  have hφ_bd : ∀ m (σ : (Δ[r] ⊗ (F : SSet.{0})) _⦋m⦌), σ ∈ (modPProdSubcomplex (SSet.boundary r) (F : SSet.{0})).obj (op ⦋m⦌) →
      φ.app (op ⦋m⦌) σ ∈ ((SSet.boundary r).preimage q).obj (op ⦋m⦌) := fun m σ hσ => by
    change q.app (op ⦋m⦌) (φ.app (op ⦋m⦌) σ) ∈ (SSet.boundary r).obj (op ⦋m⦌)
    rw [show q.app (op ⦋m⦌) (φ.app (op ⦋m⦌) σ) = σ.1 from ConcreteCategory.congr_hom (NatTrans.congr_app hφq (op ⦋m⦌)) σ]; exact hσ
  have hψ_bd : ∀ m (σ : X _⦋m⦌), σ ∈ ((SSet.boundary r).preimage q).obj (op ⦋m⦌) →
      ψ.app (op ⦋m⦌) σ ∈ (modPProdSubcomplex (SSet.boundary r) (F : SSet.{0})).obj (op ⦋m⦌) := fun m σ hσ => by
    change (ψ.app (op ⦋m⦌) σ).1 ∈ (SSet.boundary r).obj (op ⦋m⦌)
    have h1 : (ψ.app (op ⦋m⦌) σ).1 = q.app (op ⦋m⦌) σ := by have h := ConcreteCategory.congr_hom (NatTrans.congr_app hψfst (op ⦋m⦌)) σ; exact h
    rw [h1]; exact hσ
  LinearEquiv.ofLinearMap (modPNormRelCohomologyMap p φ hφ_bd k) (modPNormRelCohomologyMap p ψ hψ_bd k)
    (by
      have hcomp : (modPNormRelCohomologyMap p φ hφ_bd k).comp (modPNormRelCohomologyMap p ψ hψ_bd k) =
          modPNormRelCohomologyMap p (φ ≫ ψ) (fun m σ hσ => hψ_bd m _ (hφ_bd m σ hσ)) k :=
        LinearMap.ext fun x => Quotient.inductionOn' x fun _ => rfl
      rw [hcomp]
      refine (modPNormRelCohomologyMap_eq_of_homotopy p (A₁ := modPProdSubcomplex (SSet.boundary r) (F : SSet.{0}))
        (A₂ := modPProdSubcomplex (SSet.boundary r) (F : SSet.{0})) _ (fun _ _ h => h) H₁ hH₁0 hH₁1 (fun m σ hσ => ?_) k).trans
        (LinearMap.ext fun x => Quotient.inductionOn' x fun _ => rfl)
      change (H₁.app (op ⦋m⦌) σ).1 ∈ (SSet.boundary r).obj (op ⦋m⦌)
      have h1 : (H₁.app (op ⦋m⦌) σ).1 = σ.1.1 := by have h := ConcreteCategory.congr_hom (NatTrans.congr_app hH₁fst (op ⦋m⦌)) σ; exact h
      rw [h1]; exact hσ)
    (by
      have hcomp : (modPNormRelCohomologyMap p ψ hψ_bd k).comp (modPNormRelCohomologyMap p φ hφ_bd k) =
          modPNormRelCohomologyMap p (ψ ≫ φ) (fun m σ hσ => hφ_bd m _ (hψ_bd m σ hσ)) k :=
        LinearMap.ext fun x => Quotient.inductionOn' x fun _ => rfl
      rw [hcomp]
      refine (modPNormRelCohomologyMap_eq_of_homotopy p (A₁ := (SSet.boundary r).preimage q)
        (A₂ := (SSet.boundary r).preimage q) (fun _ _ h => h) _ H₂ hH₂0 hH₂1 (fun m σ hσ => ?_) k).symm.trans
        (LinearMap.ext fun x => Quotient.inductionOn' x fun _ => rfl)
      change q.app (op ⦋m⦌) (H₂.app (op ⦋m⦌) σ) ∈ (SSet.boundary r).obj (op ⦋m⦌)
      rw [show q.app (op ⦋m⦌) (H₂.app (op ⦋m⦌) σ) = q.app (op ⦋m⦌) σ.1 from ConcreteCategory.congr_hom (NatTrans.congr_app hH₂q (op ⦋m⦌)) σ]; exact hσ)

lemma kanFibration_over_simplex_modPRelEquiv_proj {X : SSet.{0}} {r : ℕ} (q : X ⟶ Δ[r])
    [HomotopicalAlgebra.Fibration q] (k : ℕ) (x : ModPNormRelCohomology p Δ[r] (SSet.boundary r) k) :
    kanFibration_over_simplex_modPRelEquiv p q k
      (modPNormRelCohomologyMap p (A₁ := (SSet.boundary r).preimage q) (A₂ := SSet.boundary r) q (fun _ _ h => h) k x) =
      modPNormRelCohomologyMap p (A₁ := modPProdSubcomplex (SSet.boundary r) (kanFiber q (lastVertex r) : SSet.{0}))
        (A₂ := SSet.boundary r) (fst Δ[r] (kanFiber q (lastVertex r) : SSet.{0})) (fun _ _ h => h) k x := by
  have hφq := (kanFibration_over_simplex_homotopyEquiv q).choose_spec.choose_spec.choose_spec.choose_spec.1
  refine Quotient.inductionOn' x fun c => congrArg (modPNormRelCohomologyMk p _ _ k)
    (Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => ?_)
  change c.1.1.1 (q.app (op ⦋k⦌) ((kanFibration_over_simplex_homotopyEquiv q).choose.app (op ⦋k⦌) σ)) = c.1.1.1 σ.1
  rw [show q.app (op ⦋k⦌) ((kanFibration_over_simplex_homotopyEquiv q).choose.app (op ⦋k⦌) σ) = σ.1 from
    ConcreteCategory.congr_hom (NatTrans.congr_app hφq (op ⦋k⦌)) σ]

def simplexPullback_modPRelEquiv {E B : SSet.{0}} (pMap : E ⟶ B) [HomotopicalAlgebra.Fibration pMap]
    {b₀ : B _⦋0⦌} (hB0 : ∀ v : B _⦋0⦌, v = b₀) {r : ℕ} (b : B _⦋r⦌) (q : ℕ) :
    ModPNormRelCohomology p (simplexPullback pMap b) (pullbackBoundary pMap b) (r + q) ≃ₗ[ZMod p]
      ModPNormCohomology p (kanFiber pMap b₀ : SSet.{0}) q :=
  let isoF := simplexPullback_fiber_iso pMap hB0 b
  ((modPNormRelCohomologyCast p _ _ (Nat.add_comm r q)).trans
    (kanFibration_over_simplex_modPRelEquiv p (simplexPullbackProj pMap b) (q + r))).trans <|
    (modPCrossOmegaEquiv p r q _).symm.trans <|
      (modPNormCohomologyEquiv p _ q).trans <|
        (modPCohomologyEquivOfIso p isoF.symm q).trans (modPNormCohomologyEquiv p _ q).symm

lemma modPNormCochainMap_mem_baseFilt {E B : SSet.{0}} (pMap : E ⟶ B) (k : ℕ)
    (α : ModPNormCochain p B k) : modPNormCochainMap p pMap k α ∈ modPBaseFilt p pMap k k :=
  fun σ ⟨m, hm, φ, τ, hτ⟩ => by
    change α.1 (pMap.app (op ⦋k⦌) σ) = 0; rw [hτ]; exact α.2 _ ⟨m, hm, φ, τ, rfl⟩

/-- Base edge map `H^k(B; 𝔽_p) →ₗ E_r^{k, 0}` (`r ≥ 2`). -/
def modPSerreBaseEdgeMap {E B : SSet.{0}} (pMap : E ⟶ B) (r k : ℕ) (hr : 2 ≤ r) :
    ModPCohomology p B k →ₗ[ZMod p] (modPSerreDGA p pMap).E r k 0 :=
  (Submodule.liftQ (modPNormCoboundaries p B k)
    { toFun := fun η => (modPSerreDGA p pMap).pageMk r k (k + 0)
        ⟨modPNormCochainMap p pMap k η.1, modPNormCochainMap_mem_baseFilt p pMap k η.1, by
          change modPNormCoboundary p E k (modPNormCochainMap p pMap k η.1) ∈ modPBaseFilt p pMap (k + r) (k + 1)
          rw [← modPNormCochainMap_coboundary, show modPNormCoboundary p B k η.1 = 0 from η.2, map_zero]
          exact (modPBaseFilt p pMap _ _).zero_mem⟩
      map_add' := fun _ _ => by rw [← map_add]; congr 1
      map_smul' := fun c _ => by change (modPSerreDGA p pMap).pageMk r k _ _ = c • _; rw [← map_smul]; congr 1 }
    (fun η hη => by
      change (modPSerreDGA p pMap).pageMk r k (k + 0) _ = 0
      rw [(modPSerreDGA p pMap).pageMk_eq_zero_iff]
      cases r with
      | zero => omega
      | succ r' =>
        cases k with
        | zero =>
          rw [modPNormCoboundaries, Submodule.mem_bot] at hη
          change modPNormCochainMap p pMap 0 η.1 ∈ _
          rw [hη, ZeroMemClass.coe_zero, map_zero]; exact ((modPSerreDGA p pMap).denom _ _ _).zero_mem
        | succ k' =>
          rcases hη with ⟨β, hβ⟩
          refine Submodule.mem_sup_right ⟨modPNormCochainMap_mem_baseFilt p pMap (k' + 1) η.1,
            modPNormCochainMap p pMap k' β, ?_, ?_⟩
          · refine fun σ ⟨m, hm, φ, τ, hτ⟩ => ?_
            have hmlt : m < k' := by omega
            change β.1 (pMap.app (op ⦋k'⦌) σ) = 0; rw [hτ]; exact β.2 _ ⟨m, hmlt, φ, τ, rfl⟩
          · change modPNormCoboundary p E k' (modPNormCochainMap p pMap k' β) = modPNormCochainMap p pMap (k' + 1) η.1
            rw [← modPNormCochainMap_coboundary]; exact congrArg (modPNormCochainMap p pMap (k' + 1)) (congrArg Subtype.val hβ))).comp
    (modPNormCohomologyEquiv p B k).symm.toLinearMap

/-- Fiber edge map `Page 2 0 q →ₗ H^q(F; 𝔽_p)`. -/
def modPSerreFiberEdgeMap {E B : SSet.{0}} (pMap : E ⟶ B) (b₀ : B _⦋0⦌) (q : ℕ) :
    (modPSerreDGA p pMap).Page 2 0 q →ₗ[ZMod p] ModPCohomology p (fiberSubcomplex pMap b₀ : SSet.{0}) q :=
  (modPNormCohomologyEquiv p (fiberSubcomplex pMap b₀ : SSet.{0}) q).toLinearMap.comp <|
    Submodule.liftQ ((modPSerreDGA p pMap).denomInZ 2 0 q)
      ({ toFun := fun α => modPNormCohomologyMk p _ q ⟨modPNormCochainMap p (fiberSubcomplex pMap b₀).ι q α.1, by
          let α' : ModPNormCochain p E q := α.1
          change modPNormCoboundary p _ q (modPNormCochainMap p (fiberSubcomplex pMap b₀).ι q α') = 0
          rw [← modPNormCochainMap_coboundary]
          refine Subtype.ext <| funext fun σ => α.2.2 _ ⟨0, by omega, (⦋q + 1⦌.const ⦋0⦌ 0), b₀, ?_⟩
          rcases (Subcomplex.mem_ofSimplex_obj_iff b₀ _).mp σ.2 with ⟨φ, hφ⟩
          have hφ0 : φ = ⦋q + 1⦌.const ⦋0⦌ 0 := by ext a; exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (φ.toOrderHom a).2)
          exact hφ.symm.trans (congrArg (fun ψ => B.map ψ.op b₀) hφ0)⟩
         map_add' := fun α₁ α₂ => by
          let a₁ : ModPNormCochain p E q := α₁.1; let a₂ : ModPNormCochain p E q := α₂.1
          change modPNormCohomologyMk p _ q ⟨modPNormCochainMap p _ q (a₁ + a₂), _⟩ =
            modPNormCohomologyMk p _ q ⟨modPNormCochainMap p _ q a₁, _⟩ + modPNormCohomologyMk p _ q ⟨modPNormCochainMap p _ q a₂, _⟩
          rw [← map_add]; congr 1
         map_smul' := fun c α => by
          let a : ModPNormCochain p E q := α.1
          change modPNormCohomologyMk p _ q ⟨modPNormCochainMap p _ q (c • a), _⟩ =
            c • modPNormCohomologyMk p _ q ⟨modPNormCochainMap p _ q a, _⟩
          rw [← map_smul]; congr 1 } : (modPSerreDGA p pMap).Z 2 0 q →ₗ[ZMod p] _)
      (by
        rintro ⟨x, hx⟩ hmem; rw [LinearMap.mem_ker]; rcases Submodule.mem_sup.mp hmem with ⟨u, hu, b, hb, hub⟩
        let x' : ModPNormCochain p E q := x; let u' : ModPNormCochain p E q := u; let b' : ModPNormCochain p E q := b
        have hub' : x' = u' + b' := hub.symm
        have hu0 : modPNormCochainMap p (fiberSubcomplex pMap b₀).ι q u' = 0 := Subtype.ext <| funext fun σ => by
          rcases (Subcomplex.mem_ofSimplex_obj_iff b₀ _).mp σ.2 with ⟨φ, hφ⟩
          exact hu.1 _ ⟨0, by omega, φ, b₀, hφ.symm⟩
        cases q with
        | zero =>
          rw [FilteredModPDGA.B, Submodule.mem_bot] at hb
          have hx0 : modPNormCochainMap p (fiberSubcomplex pMap b₀).ι 0 x' = 0 := by
            rw [hub', show b' = 0 from hb, add_zero]; exact hu0
          exact (congrArg (modPNormCohomologyMk p _ 0) (Subtype.ext hx0)).trans (map_zero _)
        | succ q' =>
          rcases hb with ⟨_, β, _, hβ⟩
          let β' : ModPNormCochain p E q' := β
          change modPNormCohomologyMk p _ (q' + 1) ⟨modPNormCochainMap p (fiberSubcomplex pMap b₀).ι (q' + 1) x', _⟩ = 0
          refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨modPNormCochainMap p (fiberSubcomplex pMap b₀).ι q' β', Subtype.ext ?_⟩
          change modPNormCoboundary p _ q' (modPNormCochainMap p (fiberSubcomplex pMap b₀).ι q' β') =
            modPNormCochainMap p (fiberSubcomplex pMap b₀).ι (q' + 1) x'
          rw [← modPNormCochainMap_coboundary, hub', map_add, hu0, zero_add]; exact congrArg (modPNormCochainMap p _ (q' + 1)) hβ)

def modPE1BaseMap {E B : SSet.{0}} (pMap : E ⟶ B) (r : ℕ) :
    ModPNormCochain p B r →ₗ[ZMod p] (modPSerreDGA p pMap).E 1 r 0 where
  toFun α := (modPSerreDGA p pMap).pageMk 1 r (r + 0)
    ⟨modPNormCochainMap p pMap r α, modPNormCochainMap_mem_baseFilt p pMap r α, by
      change modPNormCoboundary p E r (modPNormCochainMap p pMap r α) ∈ modPBaseFilt p pMap (r + 1) (r + 1)
      rw [← modPNormCochainMap_coboundary]; exact modPNormCochainMap_mem_baseFilt p pMap (r + 1) _⟩
  map_add' _ _ := by rw [← map_add]; congr 1
  map_smul' c _ := by change (modPSerreDGA p pMap).pageMk 1 r (r + 0) _ = c • _; rw [← map_smul]; congr 1

lemma modPE1BaseMap_d {E B : SSet.{0}} (pMap : E ⟶ B) (r : ℕ) (α : ModPNormCochain p B r) :
    (modPSerreDGA p pMap).dPage 1 r 0 (Nat.le_add_left 1 0) (modPE1BaseMap p pMap r α) =
      modPE1BaseMap p pMap (r + 1) (modPNormCoboundary p B r α) := by
  change (modPSerreDGA p pMap).pageCast 1 rfl (by omega : (r + 0) + 1 = (r + 1) + 0)
    ((modPSerreDGA p pMap).diff 1 r (r + 0) ((modPSerreDGA p pMap).pageMk 1 r (r + 0) _)) =
    (modPSerreDGA p pMap).pageMk 1 (r + 1) ((r + 1) + 0) _
  rw [(modPSerreDGA p pMap).diff_mk, (modPSerreDGA p pMap).pageCast_mk]
  congr 1; apply Subtype.ext; exact (modPNormCochainMap_coboundary p pMap r α).symm

private lemma strictMono_bij_fin {n : ℕ} (f : Fin n → Fin n) (hm : Monotone f) (hs : Function.Surjective f) (i : Fin n) : f i = i := by
  have hbij : Function.Bijective f := ⟨Finite.injective_iff_surjective.mpr hs, hs⟩
  have hsm := hm.strictMono_of_injective hbij.1
  have hle : ∀ j : Fin n, j.1 ≤ (f j).1 := fun ⟨k, hk⟩ => by
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have h1 : k ≤ (f ⟨k, Nat.lt_of_succ_lt hk⟩).1 := ih (Nat.lt_of_succ_lt hk)
      have h2 : (f ⟨k, Nat.lt_of_succ_lt hk⟩).1 < (f ⟨k + 1, hk⟩).1 := hsm (show (⟨k, _⟩ : Fin n) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
      change k + 1 ≤ (f ⟨k + 1, hk⟩).1; omega
  have hsum : ∑ j : Fin n, j.1 = ∑ j : Fin n, (f j).1 := (Fintype.sum_equiv (Equiv.ofBijective f hbij) (fun j => (f j).1) (fun j => j.1) (fun _ => rfl)).symm
  exact Fin.ext ((Finset.sum_eq_sum_iff_of_le (fun j _ => hle j)).mp hsum i (Finset.mem_univ i)).symm

def modPNormCochainND (B : SSet.{0}) (r : ℕ) :
    ModPNormCochain p B r ≃ₗ[ZMod p] (B.nonDegenerate r → ZMod p) :=
  LinearEquiv.ofBijective { toFun := fun α b => α.1 b.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    ⟨fun α β h => Subtype.ext <| funext fun σ => by
        by_cases hnd : σ ∈ B.nonDegenerate r
        · exact congrFun h ⟨σ, hnd⟩
        · have hdeg : σ ∈ B.degenerate r := by simpa [SSet.nonDegenerate] using hnd
          rw [α.2 σ hdeg, β.2 σ hdeg],
     fun f => ⟨⟨fun σ => if h : σ ∈ B.nonDegenerate r then f ⟨σ, h⟩ else 0, fun σ hdeg => by dsimp; rw [dif_neg (fun h => h hdeg)]⟩,
      funext fun b => dif_pos b.2⟩⟩

lemma modPE1Pullback_baseMap {E B : SSet.{0}} (pMap : E ⟶ B) (r : ℕ) (α : ModPNormCochain p B r) (b : B.nonDegenerate r) :
    modPE1PullbackEquiv p pMap r (r + 0) (modPE1BaseMap p pMap r α) b =
      (α.1 b.1) • modPNormRelCohomologyMap p (A₁ := pullbackBoundary pMap b.1) (A₂ := SSet.boundary r)
        (simplexPullbackProj pMap b.1) (fun _ _ h => h) r
        (modPNormRelCohomologyMk p Δ[r] (SSet.boundary r) r ⟨modPOmegaCochain p r, modPOmegaCochain_cocycle p r⟩) := by
  change modPNormRelCohomologyMk p _ _ r _ =
    (α.1 b.1) • modPNormRelCohomologyMap p (A₁ := pullbackBoundary pMap b.1) (A₂ := SSet.boundary r)
      (simplexPullbackProj pMap b.1) (fun _ _ h => h) r
      (modPNormRelCohomologyMk p Δ[r] (SSet.boundary r) r ⟨modPOmegaCochain p r, modPOmegaCochain_cocycle p r⟩)
  rw [← map_smul, ← map_smul]
  refine congrArg (modPNormRelCohomologyMk p _ _ r) (Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun x => ?_)
  have hx2 : pMap.app (op ⦋r⦌) x.1.1 = B.map (stdSimplex.objEquiv x.1.2).op b.1 := x.2
  change α.1 (pMap.app (op ⦋r⦌) x.1.1) = α.1 b.1 * (if x.1.2 = stdSimplex.objEquiv.symm (𝟙 ⦋r⦌) then 1 else 0)
  rw [hx2]; split_ifs with hx
  · rw [hx, Equiv.apply_symm_apply, show (𝟙 ⦋r⦌).op = 𝟙 (op ⦋r⦌) from rfl, B.map_id, mul_one]; rfl
  · rw [mul_zero]; refine α.2 _ ?_
    have hns : ¬Function.Surjective (stdSimplex.objEquiv x.1.2).toOrderHom := fun hs => hx <|
      stdSimplex.objEquiv.injective (by rw [Equiv.apply_symm_apply]; ext i; exact congrArg Fin.val (strictMono_bij_fin _ (stdSimplex.objEquiv x.1.2).toOrderHom.monotone hs i))
    have hbd : x.1.2 ∈ (SSet.boundary r).obj (op ⦋r⦌) := by
      rw [SSet.mem_boundary_iff_notMem_range]; simp only [Function.Surjective, not_forall, not_exists] at hns
      rcases hns with ⟨j, hj⟩; exact ⟨j, fun ⟨i, hi⟩ => hj i hi⟩
    rcases boundary_factors_lt hbd with ⟨m, hm, φ, ι, hfac⟩
    rw [← hfac, op_comp, B.map_comp]; exact ⟨m, hm, φ, B.map ι.op b.1, rfl⟩

lemma modPSerreBaseEdgeMap_bijective_of_e1Bij {E B : SSet.{0}} (pMap : E ⟶ B)
    (hbij : ∀ r, Function.Bijective (modPE1BaseMap p pMap r)) (r : ℕ) :
    Function.Bijective (modPSerreBaseEdgeMap p pMap 2 r le_rfl) := by
  let C := modPSerreDGA p pMap
  have hker : ∀ y : C.E 1 r 0, y ∈ LinearMap.ker (C.diff 1 r (r + 0)) ↔ C.dPage 1 r 0 (by omega) y = 0 := fun y => by
    simp only [LinearMap.mem_ker, FilteredModPDGA.dPage, LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.map_eq_zero_iff]
  have hserre_mk : ∀ (α : modPNormCocycles p B r),
      modPSerreBaseEdgeMap p pMap 2 r le_rfl (modPNormCohomologyEquiv p B r (modPNormCohomologyMk p B r α)) =
        C.pageMk 2 r (r + 0) ⟨modPNormCochainMap p pMap r α.1, modPNormCochainMap_mem_baseFilt p pMap r α.1, by
          change modPNormCoboundary p E r (modPNormCochainMap p pMap r α.1) ∈ modPBaseFilt p pMap (r + 2) (r + 1)
          rw [← modPNormCochainMap_coboundary, show modPNormCoboundary p B r α.1 = 0 from α.2, map_zero]; exact (modPBaseFilt p pMap _ _).zero_mem⟩ := fun α => by
    unfold modPSerreBaseEdgeMap; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]; rfl
  refine ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx => ?_), fun z => ?_⟩
  · obtain ⟨w, rfl⟩ := (modPNormCohomologyEquiv p B r).surjective x
    refine Quotient.inductionOn' w (fun α hα => ?_) hx
    change modPSerreBaseEdgeMap p pMap 2 r le_rfl (modPNormCohomologyEquiv p B r (modPNormCohomologyMk p B r α)) = 0 at hα
    rw [hserre_mk] at hα
    have hps := (congrArg (C.pageSuccEquiv 1 r (r + 0)) hα).trans (map_zero _)
    rw [C.pageSuccEquiv_mk] at hps
    have hmem : modPE1BaseMap p pMap r α.1 ∈ C.incomingRange 1 r (r + 0) :=
      Submodule.mem_comap.mp ((Submodule.Quotient.mk_eq_zero
        (Submodule.comap (C.diff 1 r (r + 0)).ker.subtype (C.incomingRange 1 r (r + 0)))).mp hps)
    change modPNormCohomologyEquiv p B r (modPNormCohomologyMk p B r α) = 0
    rw [map_eq_zero_iff _ (modPNormCohomologyEquiv p B r).injective, modPNormCohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    cases r with
    | zero =>
      unfold FilteredModPDGA.incomingRange at hmem; rw [dif_neg (by omega), Submodule.mem_bot] at hmem
      rw [modPNormCoboundaries, Submodule.mem_bot]; exact Subtype.ext ((hbij 0).1 (hmem.trans (map_zero _).symm))
    | succ r' =>
      unfold FilteredModPDGA.incomingRange at hmem; rw [dif_pos (by omega)] at hmem; rcases hmem with ⟨w, hw⟩
      obtain ⟨β, hβ⟩ := (hbij r').2 (C.pageCast 1 (by omega) (by omega) w)
      have hu : C.dPage 1 r' 0 (Nat.le_add_left 1 0) (modPE1BaseMap p pMap r' β) = modPE1BaseMap p pMap (r' + 1) α.1 := by
        rw [hβ, ← hw]; refine Quotient.inductionOn' w fun z => ?_
        change C.pageCast 1 rfl (by omega : (r' + 0) + 1 = (r' + 1) + 0)
            (C.diff 1 r' (r' + 0) (C.pageCast 1 (by omega : r' + 1 - 1 = r') (by omega : r' + 1 + 0 - 1 = r' + 0) (C.pageMk 1 _ _ z))) =
          C.pageCast 1 (by omega : r' + 1 - 1 + 1 = r' + 1) (by omega : r' + 1 + 0 - 1 + 1 = r' + 1 + 0)
            (C.diff 1 (r' + 1 - 1) (r' + 1 + 0 - 1) (C.pageMk 1 _ _ z))
        rw [C.pageCast_mk, C.diff_mk, C.pageCast_mk, C.diff_mk, C.pageCast_mk]; rfl
      rw [modPE1BaseMap_d] at hu; exact ⟨β, Subtype.ext ((hbij (r' + 1)).1 hu)⟩
  · obtain ⟨⟨y, hy⟩, hzy⟩ := Quotient.exists_rep (C.pageSuccEquiv 1 r (r + 0) z)
    obtain ⟨α, rfl⟩ := (hbij r).2 y
    have hα : modPNormCoboundary p B r α = 0 := (hbij (r + 1)).1 (by rw [← modPE1BaseMap_d, (hker _).mp hy, map_zero])
    refine ⟨modPNormCohomologyEquiv p B r (modPNormCohomologyMk p B r ⟨α, hα⟩), (C.pageSuccEquiv 1 r (r + 0)).injective ?_⟩
    rw [hserre_mk, C.pageSuccEquiv_mk]; exact hzy

lemma crossOmega_one_eq (F : SSet.{0}) (r : ℕ) :
    modPNormRelCohomologyCast p (Δ[r] ⊗ F) (modPProdSubcomplex (SSet.boundary r) F) (Nat.zero_add r).symm
      (modPNormRelCohomologyMap p (A₁ := modPProdSubcomplex (SSet.boundary r) F) (A₂ := SSet.boundary r)
        (fst Δ[r] F) (fun _ _ h => h) r (modPNormRelCohomologyMk p Δ[r] (SSet.boundary r) r ⟨modPOmegaCochain p r, modPOmegaCochain_cocycle p r⟩)) =
      modPCrossOmegaEquiv p r 0 F ((modPNormCohomologyEquiv p F 0).symm (modPCohomologyOne p F)) := by
  have hone : (modPNormCohomologyEquiv p F 0).symm (modPCohomologyOne p F) =
      modPNormCohomologyMk p F 0 ⟨⟨modPCochainOne p F, fun _ ⟨_, hm, _⟩ => (Nat.not_lt_zero _ hm).elim⟩, Subtype.ext (modPCoboundary_one p F)⟩ := by
    apply (modPNormCohomologyEquiv p F 0).injective; rw [LinearEquiv.apply_symm_apply]; rfl
  rw [hone]
  have hcast : ∀ {m n : ℕ} (h : m = n) (c : modPNormRelCocycles p (Δ[r] ⊗ F) (modPProdSubcomplex (SSet.boundary r) F) m),
      modPNormRelCohomologyCast p (Δ[r] ⊗ F) (modPProdSubcomplex (SSet.boundary r) F) h (modPNormRelCohomologyMk p _ _ m c) =
        modPNormRelCohomologyMk p _ _ n ⟨⟨⟨modPCochainCast p _ h c.1.1.1, modPCochainCast_mem_norm p _ h c.1.1.2⟩,
          by subst h; intro σ hσ; change modPCochainCast p _ rfl c.1.1.1 σ = 0; rw [modPCochainCast_refl]; exact c.1.2 σ hσ⟩,
          by subst h; exact Subtype.ext <| Subtype.ext <| by change modPCoboundary p _ _ (modPCochainCast p _ rfl c.1.1.1) = 0; rw [modPCochainCast_refl]; exact congrArg (fun z => z.1.1) c.2⟩ := by
    rintro _ _ rfl c; change modPNormRelCohomologyMk p _ _ _ c = _
    congr 1; apply Subtype.ext; apply Subtype.ext; apply Subtype.ext; exact (modPCochainCast_refl p _ _ _).symm
  refine (hcast (Nat.zero_add r).symm _).trans <| congrArg (modPNormRelCohomologyMk p _ _ (0 + r))
    (Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => ?_)
  change modPCochainCast p (Δ[r] ⊗ F) (Nat.zero_add r).symm (fun y => (modPOmegaCochain p r).1.1 y.1) σ =
    1 * (modPOmegaCochain p r).1.1 (((Δ[r] ⊗ F).map (backFace 0 r).op σ).1)
  rw [one_mul]
  exact (show ∀ {m : ℕ} (h : r = m) (w : (Δ[r] ⊗ F) _⦋m⦌) (f : ⦋r⦌ ⟶ ⦋m⦌) (_ : ∀ i : Fin (r + 1), (f.toOrderHom i).1 = i.1),
      modPCochainCast p (Δ[r] ⊗ F) h (fun y => (modPOmegaCochain p r).1.1 y.1) w = (modPOmegaCochain p r).1.1 (((Δ[r] ⊗ F).map f.op w).1) by
    rintro _ rfl w f hf; rw [modPCochainCast_refl, show f = 𝟙 ⦋r⦌ from by ext i; exact hf i, show (𝟙 ⦋r⦌).op = 𝟙 (op ⦋r⦌) from rfl]
    exact congrArg (fun z => (modPOmegaCochain p r).1.1 z.1) (ConcreteCategory.congr_hom ((Δ[r] ⊗ F).map_id (op ⦋r⦌)) w).symm)
    (Nat.zero_add r).symm σ (backFace 0 r) (fun _ => Nat.zero_add _)

def h0EvalEquiv {F : SSet.{0}} (f₀ : F _⦋0⦌) (hF0 : ∀ u : ModPCohomology p F 0, u = modPEvalAtBasepoint p f₀ u • modPCohomologyOne p F) :
    ModPNormCohomology p F 0 ≃ₗ[ZMod p] ZMod p :=
  LinearEquiv.ofBijective ((modPEvalAtBasepoint p f₀).comp (modPNormCohomologyEquiv p F 0).toLinearMap)
    ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx => (modPNormCohomologyEquiv p F 0).injective <| by
        rw [map_zero, hF0 (modPNormCohomologyEquiv p F 0 x), show modPEvalAtBasepoint p f₀ (modPNormCohomologyEquiv p F 0 x) = 0 from hx, zero_smul]),
     fun c => ⟨c • (modPNormCohomologyEquiv p F 0).symm (modPCohomologyOne p F), by
       change modPEvalAtBasepoint p f₀ (modPNormCohomologyEquiv p F 0 (c • (modPNormCohomologyEquiv p F 0).symm (modPCohomologyOne p F))) = c
       rw [map_smul, LinearEquiv.apply_symm_apply, map_smul]; change c * 1 = c; rw [mul_one]⟩⟩

/-! ### 2. Acyclic-Fiber Isomorphism for Simplex-Trivial Fibrations -/

private lemma modPTrivRel_symm_cast_omega {E B F : SSet.{0}} {pMap : E ⟶ B}
    (T : SimplexTrivialFibration pMap F) {r : ℕ} (b : B _⦋r⦌) :
    (modPTrivRelCohomologyEquiv p T b (0 + r)).symm
      (modPNormRelCohomologyCast p _ _ (Nat.add_comm r 0)
        (modPNormRelCohomologyMap p (A₁ := pullbackBoundary pMap b) (A₂ := SSet.boundary r)
          (simplexPullbackProj pMap b) (fun _ _ h => h) r
          (modPNormRelCohomologyMk p Δ[r] (SSet.boundary r) r ⟨modPOmegaCochain p r, modPOmegaCochain_cocycle p r⟩))) =
      modPNormRelCohomologyCast p (Δ[r] ⊗ F) (modPProdSubcomplex (SSet.boundary r) F) (Nat.zero_add r).symm
        (modPNormRelCohomologyMap p (A₁ := modPProdSubcomplex (SSet.boundary r) F) (A₂ := SSet.boundary r)
          (fst Δ[r] F) (fun _ _ h => h) r
          (modPNormRelCohomologyMk p Δ[r] (SSet.boundary r) r ⟨modPOmegaCochain p r, modPOmegaCochain_cocycle p r⟩)) := by
  apply (modPTrivRelCohomologyEquiv p T b (0 + r)).injective; rw [LinearEquiv.apply_symm_apply]
  have hcomm : (T.triv b).hom ≫ fst Δ[r] F = simplexPullbackProj pMap b := by
    apply NatTrans.ext; funext q'; ext σ; exact triv_hom_fst T b q' σ
  have hnat : ∀ {m n : ℕ} (h : m = n) (x : ModPNormRelCohomology p Δ[r] (SSet.boundary r) m),
      modPNormRelCohomologyCast p _ _ h (modPNormRelCohomologyMap p (A₁ := pullbackBoundary pMap b) (A₂ := SSet.boundary r)
          (simplexPullbackProj pMap b) (fun _ _ h => h) m x) =
        modPTrivRelCohomologyEquiv p T b n (modPNormRelCohomologyCast p (Δ[r] ⊗ F) (modPProdSubcomplex (SSet.boundary r) F) h
          (modPNormRelCohomologyMap p (A₁ := modPProdSubcomplex (SSet.boundary r) F) (A₂ := SSet.boundary r)
            (fst Δ[r] F) (fun _ _ h => h) m x)) := by
    rintro _ _ rfl x; refine Quotient.inductionOn' x fun c =>
      congrArg (modPNormRelCohomologyMk p _ _ _) (Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => ?_)
    change c.1.1.1 ((simplexPullbackProj pMap b).app _ σ) = c.1.1.1 (((T.triv b).hom ≫ fst Δ[r] F).app _ σ)
    rw [hcomm]
  exact hnat (Nat.add_comm r 0) _

private lemma modPE1BaseMap_bijective_of_simplexTrivial {E B F : SSet.{0}} {pMap : E ⟶ B}
    (T : SimplexTrivialFibration pMap F) (f₀ : F _⦋0⦌)
    (hF0 : ∀ u : ModPCohomology p F 0, u = modPEvalAtBasepoint p f₀ u • modPCohomologyOne p F) (r : ℕ) :
    Function.Bijective (modPE1BaseMap p pMap r) := by
  let Φ : (modPSerreDGA p pMap).E 1 r 0 ≃ₗ[ZMod p] (B.nonDegenerate r → ZMod p) :=
    (modPE1FunEquiv p T r 0).trans (LinearEquiv.piCongrRight fun _ => h0EvalEquiv p f₀ hF0)
  suffices hcomp : ⇑Φ ∘ ⇑(modPE1BaseMap p pMap r) = ⇑(modPNormCochainND p B r) by
    exact (Function.Bijective.of_comp_iff' Φ.bijective _).mp (hcomp ▸ (modPNormCochainND p B r).bijective)
  funext α; funext b
  change h0EvalEquiv p f₀ hF0 ((modPCrossOmegaEquiv p r 0 F).symm ((modPTrivRelCohomologyEquiv p T b.1 (0 + r)).symm
    (modPNormRelCohomologyCast p _ _ (Nat.add_comm r 0) (modPE1PullbackEquiv p pMap r (r + 0) (modPE1BaseMap p pMap r α) b)))) = α.1 b.1
  rw [modPE1Pullback_baseMap, map_smul, map_smul, map_smul, map_smul, modPTrivRel_symm_cast_omega, crossOmega_one_eq, LinearEquiv.symm_apply_apply]
  change α.1 b.1 * modPEvalAtBasepoint p f₀ (modPNormCohomologyEquiv p F 0 ((modPNormCohomologyEquiv p F 0).symm (modPCohomologyOne p F))) = α.1 b.1
  rw [LinearEquiv.apply_symm_apply]; change α.1 b.1 * 1 = α.1 b.1; rw [mul_one]

/-- **Acyclic-Fiber Isomorphism for `SimplexTrivialFibration`:** if `T : SimplexTrivialFibration pMap F`
has connected fiber `F` (`∀ u ∈ H^0(F; 𝔽_p), u = eval f₀ u • 1`) with `H^q(F; 𝔽_p) = 0` for
`0 < q < D`, then `pMap^* : H^d(B; 𝔽_p) →ₗ H^d(E; 𝔽_p)` is bijective for every `d < D`. -/
theorem modPCohomology_iso_of_simplexTrivial_fiber_acyclic {E B F : SSet.{0}} {pMap : E ⟶ B}
    (T : SimplexTrivialFibration pMap F) (f₀ : F _⦋0⦌)
    (hF0 : ∀ u : ModPCohomology p F 0, u = modPEvalAtBasepoint p f₀ u • modPCohomologyOne p F)
    {D : ℕ} (hF : ∀ q, 0 < q → q < D → Subsingleton (ModPCohomology p F q))
    {d : ℕ} (hd : d < D) : Function.Bijective (modPCohomologyMap p pMap d) := by
  let C := modPSerreDGA p pMap
  have hE2_base : Function.Bijective (modPSerreBaseEdgeMap p pMap 2 d le_rfl) :=
    modPSerreBaseEdgeMap_bijective_of_e1Bij p pMap (modPE1BaseMap_bijective_of_simplexTrivial p T f₀ hF0) d
  have hE2_van : ∀ r q, 0 < q → q < D → Subsingleton (C.E 2 r q) := fun r q hq0 hqD => by
    have hF' : Subsingleton (ModPNormCohomology p F q) := (modPNormCohomologyEquiv p F q).toEquiv.subsingleton_congr.mpr (hF q hq0 hqD)
    have h1 : Subsingleton (C.E 1 r q) := (modPE1FunEquiv p T r q).toEquiv.subsingleton
    have hsub : Subsingleton (LinearMap.ker (C.diff 1 r (r + q))) := ⟨fun a b => Subtype.ext (h1.elim a.1 b.1)⟩
    let S := Submodule.comap (LinearMap.ker (C.diff 1 r (r + q))).subtype (C.incomingRange 1 r (r + q))
    have : Subsingleton (LinearMap.ker (C.diff 1 r (r + q)) ⧸ S) :=
      ⟨fun a b => Submodule.Quotient.induction_on S a fun u => Submodule.Quotient.induction_on S b fun v =>
        (Submodule.Quotient.eq S).mpr (by rw [hsub.elim u v, sub_self]; exact S.zero_mem)⟩
    exact (C.pageSuccEquiv 1 r (r + q)).toEquiv.subsingleton
  have hcomp : modPCohomologyMap p pMap d =
      ((modPNormCohomologyEquiv p E d).toLinearMap.comp (C.baseEdge d)).comp (modPSerreBaseEdgeMap p pMap 2 d le_rfl) := by
    refine LinearMap.ext fun y => ?_; obtain ⟨w, rfl⟩ := (modPNormCohomologyEquiv p B d).surjective y
    refine Submodule.Quotient.induction_on _ w fun η => ?_
    have hbase : modPSerreBaseEdgeMap p pMap 2 d le_rfl (modPNormCohomologyEquiv p B d (modPNormCohomologyMk p B d η)) =
        C.pageMk 2 d (d + 0) ⟨modPNormCochainMap p pMap d η.1, modPNormCochainMap_mem_baseFilt p pMap d η.1, by
          change modPNormCoboundary p E d (modPNormCochainMap p pMap d η.1) ∈ modPBaseFilt p pMap (d + 2) (d + 1)
          rw [← modPNormCochainMap_coboundary, show modPNormCoboundary p B d η.1 = 0 from η.2, map_zero]; exact (modPBaseFilt p pMap _ _).zero_mem⟩ := by
      unfold modPSerreBaseEdgeMap; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]; rfl
    change modPCohomologyMap p pMap d (modPNormCohomologyEquiv p B d (modPNormCohomologyMk p B d η)) =
      modPNormCohomologyEquiv p E d (C.baseEdge d (modPSerreBaseEdgeMap p pMap 2 d le_rfl (modPNormCohomologyEquiv p B d (modPNormCohomologyMk p B d η))))
    rw [hbase]; rfl
  rw [hcomp]
  have hbase_bij : Function.Bijective (C.baseEdge d) := by
    cases d with
    | zero =>
      refine ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun z hz => ?_), fun x => ?_⟩
      · refine Quotient.inductionOn' z (fun c hc => ?_) hz
        have h0 : c.1 = 0 := by
          have hc' := (Submodule.Quotient.mk_eq_zero _).mp hc
          rw [FilteredModPDGA.coboundaries, Submodule.mem_bot] at hc'; exact congrArg Subtype.val hc'
        rw [Submodule.mem_bot, show (Quotient.mk'' c : C.Page 2 0 0) = C.pageMk 2 0 0 c from rfl, C.pageMk_eq_zero_iff, h0]
        exact (C.denom 2 0 0).zero_mem
      · refine Quotient.inductionOn' x fun α => ⟨C.pageMk 2 0 0 ⟨α.1, by simp [C.F_zero], by
          change C.d 0 α.1 ∈ C.F (0 + 2) 1; rw [show C.d 0 α.1 = 0 from α.2]; exact (C.F _ _).zero_mem⟩, rfl⟩
    | succ d' =>
      have hsurj : Function.Surjective (C.baseEdge (d' + 1)) := fun x => by
        have htot := C.dga_exact_at_total (by omega : 1 ≤ d' + 1) (fun r hr hrk => hE2_van r (d' + 1 - r) (by omega) (by omega))
        have hfib0 : Subsingleton (C.Page 2 0 (d' + 1)) :=
          (C.pageCast 2 rfl (Nat.zero_add (d' + 1))).toEquiv.subsingleton_congr.mp (hE2_van 0 (d' + 1) (by omega) hd)
        have hx : x ∈ LinearMap.ker (C.fiberEdge (d' + 1)) := by rw [LinearMap.mem_ker]; exact hfib0.elim _ 0
        rw [← htot] at hx; exact hx
      refine ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun z hz => ?_), hsurj⟩
      cases d' with
      | zero =>
        refine Quotient.inductionOn' z (fun c hc => ?_) hz
        rcases (Submodule.Quotient.mk_eq_zero _).mp hc with ⟨β, hβ⟩
        rw [Submodule.mem_bot, show (Quotient.mk'' c : C.Page 2 1 1) = C.pageMk 2 1 1 c from rfl, C.pageMk_eq_zero_iff]
        exact Submodule.mem_sup_right ⟨c.2.1, β, by simp [C.F_zero], congrArg Subtype.val hβ⟩
      | succ d'' =>
        have hbas := C.dga_exact_at_base (k := d'' + 1) (by omega)
          (fun r q _ hq hrq => hE2_van r q hq (by omega)) (fun r q _ hq hrq => hE2_van r q hq (by omega))
        rw [hbas] at hz; rcases hz with ⟨w, rfl⟩
        have hw0 : w = 0 := ((C.pageCast 2 rfl (Nat.zero_add (d'' + 1))).toEquiv.subsingleton_congr.mp
          (hE2_van 0 (d'' + 1) (by omega) (by omega))).elim w 0
        rw [hw0, map_zero]; exact Submodule.zero_mem _
  exact ((modPNormCohomologyEquiv p E d).bijective.comp hbase_bij).comp hE2_base

/-- Non-vacuous sanity check: `modPCohomology_iso_of_simplexTrivial_fiber_acyclic` gives a
mod-`3` cohomology bijection for `fst : Δ[0] ⊗ Δ[0] ⟶ Δ[0]` in degree `0`. -/
theorem modPSerreEdge_sanity :
    Function.Bijective (modPCohomologyMap 3 (fst (Δ[0] : SSet.{0}) (Δ[0] : SSet.{0})) 0) := by
  let d₀ : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  exact modPCohomology_iso_of_simplexTrivial_fiber_acyclic 3 (prodTrivialFibration Δ[0] Δ[0]) d₀
    (fun u => Quotient.inductionOn' u fun c => congrArg (modPCohomologyMk 3 Δ[0] 0) <| Subtype.ext <| funext fun v => by
      have hv : v = d₀ := stdSimplex.objEquiv.injective (by ext a; exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((stdSimplex.objEquiv v).toOrderHom a).2)).trans (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((stdSimplex.objEquiv d₀).toOrderHom a).2)).symm)
      change c.1 v = c.1 d₀ * 1; rw [hv, mul_one])
    (D := 1) (fun _ h1 h2 => by omega) (by omega)

end SymmetryPhysics.Topology.GeometricBordism.ModPSerre
