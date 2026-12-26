/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.RationalHomotopy.RationalFilteredDGASerre
import SymmetryPhysics.Topology.GeometricBordism.RationalHomotopy.RationalSerreE2AndExact
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.Mod2WhiteheadTwoTorsion

/-!
# Rational Serre `E_2` Edge Isomorphisms Over Reduced Bases

Provides the rational cohomology retraction onto the Eilenberg subcomplex, fiberwise rational
cohomology triviality over `Δ[r]`, and the rational `E_2` base and fiber edge isomorphisms for
any Kan fibration `p : E ⟶ B`:

1. `ratCohomologyEquivOfIso`, `eilenbergPullback_ratCohomologyEquiv`,
   `eilenbergBase_ratCohomologyEquiv`, `ratKanFibration_over_simplex_relCohomologyEquiv`.
2. `ratH0_eq_smul_one_of_connected`, `ratE1_vanish_of_lt_m`, `ratE1_vanish_of_fiber_vanish`.
3. `ratSerreBaseEdgeMap`, `ratSerreFiberEdgeMap`, `ratSerreBaseEdgeMap_bijective`,
   `ratSerreFiberEdgeMap_bijective`, `ratE2_vanish_eilenbergPullback`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
open scoped SSet.modelCategoryQuillen BigOperators Classical
open SymmetryPhysics.Topology.GeometricBordism
open KanHomotopy SimplicialHurewicz SimplicialEM SimplicialEMLoop KanLoop KanLoopPi
open RationalTopology RationalFilteredDGA RationalSerre
open SimplicialSerre KanFibrationTriv SerreE2Edge KanSpectrumHofib Mod2Whitehead
open TransgressionSS Mod2CapProduct

namespace SymmetryPhysics.Topology.GeometricBordism.RationalSerreExact

/-! ### 1. Simplex Homotopy Triviality and Eilenberg Pullback Retraction over `ℚ` -/

/-- Rational cohomology equivalence induced by an isomorphism of simplicial sets. -/
def ratCohomologyEquivOfIso {X Y : SSet.{0}} (e : X ≅ Y) (k : ℕ) :
    RatCohomology Y k ≃ₗ[ℚ] RatCohomology X k :=
  LinearEquiv.ofLinearMap (ratCohomologyMap e.hom k) (ratCohomologyMap e.inv k)
    (LinearMap.ext fun u => Submodule.Quotient.induction_on _ u fun c => by
      change ratCohomologyMk _ k _ = ratCohomologyMk _ k c; congr 1; apply Subtype.ext; funext σ
      exact congrArg c.1 (ConcreteCategory.congr_hom (NatTrans.congr_app e.hom_inv_id (op ⦋k⦌)) σ))
    (LinearMap.ext fun u => Submodule.Quotient.induction_on _ u fun c => by
      change ratCohomologyMk _ k _ = ratCohomologyMk _ k c; congr 1; apply Subtype.ext; funext σ
      exact congrArg c.1 (ConcreteCategory.congr_hom (NatTrans.congr_app e.inv_hom_id (op ⦋k⦌)) σ))

private def ratCohomologyEquivOfRetract {A X : SSet.{0}} (i : A ⟶ X) (r : X ⟶ A)
    (H : X ⊗ Δ[1] ⟶ X) (hir : i ≫ r = 𝟙 A) (hH0 : ι₀ ≫ H = 𝟙 X) (hH1 : ι₁ ≫ H = r ≫ i) (k : ℕ) :
    RatCohomology X k ≃ₗ[ℚ] RatCohomology A k :=
  LinearEquiv.ofLinearMap (ratCohomologyMap i k) (ratCohomologyMap r k)
    (by rw [← ratCohomologyMap_comp, hir, ratCohomologyMap_id])
    (by rw [← ratCohomologyMap_comp]
        exact (ratCohomologyMap_eq_of_homotopy { h := H, h₀ := hH0, h₁ := hH1, rel := by ext q ⟨⟨_, hx⟩, _⟩; exact hx.elim } k).symm.trans (ratCohomologyMap_id X k))

/-- Rational cohomology equivalence `H^k(E; ℚ) ≃ₗ[ℚ] H^k(eilenbergPullback p b₀ m; ℚ)`. -/
def eilenbergPullback_ratCohomologyEquiv {E B : SSet.{0}} [KanComplex B] (p : E ⟶ B)
    [HomotopicalAlgebra.Fibration p] (b₀ : B _⦋0⦌) (m : ℕ) (hconn : ∀ k < m, Subsingleton (kanPi B b₀ k)) (k : ℕ) :
    RatCohomology E k ≃ₗ[ℚ] RatCohomology (eilenbergPullback p b₀ m : SSet.{0}) k :=
  let hex := eilenbergPullbackRetract p b₀ m hconn
  ratCohomologyEquivOfRetract (eilenbergPullback p b₀ m).ι hex.choose hex.choose_spec.choose
    hex.choose_spec.choose_spec.choose_spec.choose_spec.1
    hex.choose_spec.choose_spec.choose_spec.choose_spec.2.1
    hex.choose_spec.choose_spec.choose_spec.choose_spec.2.2.1 k

/-- Rational cohomology equivalence `H^k(B; ℚ) ≃ₗ[ℚ] H^k(eilenbergSub B b₀ m; ℚ)`. -/
def eilenbergBase_ratCohomologyEquiv {B : SSet.{0}} [KanComplex B] (b₀ : B _⦋0⦌) (m : ℕ)
    (hconn : ∀ k < m, Subsingleton (kanPi B b₀ k)) (k : ℕ) :
    RatCohomology B k ≃ₗ[ℚ] RatCohomology (eilenbergSub B b₀ m : SSet.{0}) k :=
  let hex := eilenbergRetract b₀ m hconn
  ratCohomologyEquivOfRetract (eilenbergSub B b₀ m).ι hex.choose hex.choose_spec.choose
    hex.choose_spec.choose_spec.1 hex.choose_spec.choose_spec.2.1 hex.choose_spec.choose_spec.2.2.1 k

/-- Rational relative cohomology equivalence over `Δ[r]` for any Kan fibration `q : X ⟶ Δ[r]`. -/
def ratKanFibration_over_simplex_relCohomologyEquiv {X : SSet.{0}} {r : ℕ} (q : X ⟶ Δ[r])
    [HomotopicalAlgebra.Fibration q] (n : ℕ) :
    RatNormRelCohomology X ((SSet.boundary r).preimage q) n ≃ₗ[ℚ]
      RatNormRelCohomology (Δ[r] ⊗ (kanFiber q (lastVertex r) : SSet.{0}))
        (prodSubcomplex (SSet.boundary r) (kanFiber q (lastVertex r) : SSet.{0})) n := by
  let F := (kanFiber q (lastVertex r) : SSet.{0})
  let hex := kanFibration_over_simplex_homotopyEquiv q
  let φ : Δ[r] ⊗ F ⟶ X := hex.choose; let ψ : X ⟶ Δ[r] ⊗ F := hex.choose_spec.choose
  let H₁ : (Δ[r] ⊗ F) ⊗ Δ[1] ⟶ Δ[r] ⊗ F := hex.choose_spec.choose_spec.choose
  let H₂ : X ⊗ Δ[1] ⟶ X := hex.choose_spec.choose_spec.choose_spec.choose
  have hspec := hex.choose_spec.choose_spec.choose_spec.choose_spec
  have hφq : φ ≫ q = fst Δ[r] F := hspec.1
  have hψf : ψ ≫ fst Δ[r] F = q := hspec.2.1
  have hφb : ∀ k (σ : (Δ[r] ⊗ F) _⦋k⦌), σ ∈ (prodSubcomplex (SSet.boundary r) F).obj (op ⦋k⦌) →
      φ.app (op ⦋k⦌) σ ∈ ((SSet.boundary r).preimage q).obj (op ⦋k⦌) := fun k σ hσ => by
    change q.app (op ⦋k⦌) (φ.app (op ⦋k⦌) σ) ∈ (SSet.boundary r).obj (op ⦋k⦌)
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hφq (op ⦋k⦌)) σ
    change q.app (op ⦋k⦌) (φ.app (op ⦋k⦌) σ) = σ.1 at h; rw [h]; exact hσ
  have hψb : ∀ k (σ : X _⦋k⦌), σ ∈ ((SSet.boundary r).preimage q).obj (op ⦋k⦌) →
      ψ.app (op ⦋k⦌) σ ∈ (prodSubcomplex (SSet.boundary r) F).obj (op ⦋k⦌) := fun k σ hσ => by
    change (ψ.app (op ⦋k⦌) σ).1 ∈ (SSet.boundary r).obj (op ⦋k⦌)
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hψf (op ⦋k⦌)) σ
    change (ψ.app (op ⦋k⦌) σ).1 = q.app (op ⦋k⦌) σ at h; rw [h]; exact hσ
  have hH1b : ∀ k (σ : ((Δ[r] ⊗ F) ⊗ Δ[1]) _⦋k⦌), σ ∈ (prodSubcomplex (prodSubcomplex (SSet.boundary r) F) Δ[1]).obj (op ⦋k⦌) →
      H₁.app (op ⦋k⦌) σ ∈ (prodSubcomplex (SSet.boundary r) F).obj (op ⦋k⦌) := fun k σ hσ => by
    change (H₁.app (op ⦋k⦌) σ).1 ∈ (SSet.boundary r).obj (op ⦋k⦌)
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hspec.2.2.2.2.1 (op ⦋k⦌)) σ
    change (H₁.app (op ⦋k⦌) σ).1 = σ.1.1 at h; rw [h]; exact hσ
  have hH2b : ∀ k (σ : (X ⊗ Δ[1]) _⦋k⦌), σ ∈ (prodSubcomplex ((SSet.boundary r).preimage q) Δ[1]).obj (op ⦋k⦌) →
      H₂.app (op ⦋k⦌) σ ∈ ((SSet.boundary r).preimage q).obj (op ⦋k⦌) := fun k σ hσ => by
    change q.app (op ⦋k⦌) (H₂.app (op ⦋k⦌) σ) ∈ (SSet.boundary r).obj (op ⦋k⦌)
    have h := ConcreteCategory.congr_hom (NatTrans.congr_app hspec.2.2.2.2.2.2.2 (op ⦋k⦌)) σ
    change q.app (op ⦋k⦌) (H₂.app (op ⦋k⦌) σ) = q.app (op ⦋k⦌) σ.1 at h; rw [h]; exact hσ
  refine LinearEquiv.ofLinearMap (ratNormRelCohomologyMap φ hφb n) (ratNormRelCohomologyMap ψ hψb n) ?_ ?_
  · have hcomp : (ratNormRelCohomologyMap φ hφb n).comp (ratNormRelCohomologyMap ψ hψb n) =
        ratNormRelCohomologyMap (φ ≫ ψ) (fun k σ hσ => hψb k _ (hφb k σ hσ)) n :=
      LinearMap.ext fun u => Quotient.inductionOn' u fun _ => rfl
    rw [hcomp]
    exact (ratNormRelCohomologyMap_eq_of_homotopy (A := prodSubcomplex (SSet.boundary r) F)
      (B := prodSubcomplex (SSet.boundary r) F) (f := φ ≫ ψ) (g := 𝟙 (Δ[r] ⊗ F))
      (fun k σ hσ => hψb k _ (hφb k σ hσ)) (fun _ _ h => h) H₁ hspec.2.2.1 hspec.2.2.2.1 hH1b n).trans
      (LinearMap.ext fun u => Quotient.inductionOn' u fun _ => rfl)
  · have hcomp : (ratNormRelCohomologyMap ψ hψb n).comp (ratNormRelCohomologyMap φ hφb n) =
        ratNormRelCohomologyMap (ψ ≫ φ) (fun k σ hσ => hφb k _ (hψb k σ hσ)) n :=
      LinearMap.ext fun u => Quotient.inductionOn' u fun _ => rfl
    rw [hcomp]
    exact (ratNormRelCohomologyMap_eq_of_homotopy (A := (SSet.boundary r).preimage q)
      (B := (SSet.boundary r).preimage q) (f := 𝟙 X) (g := ψ ≫ φ)
      (fun _ _ h => h) (fun k σ hσ => hφb k _ (hψb k σ hσ)) H₂ hspec.2.2.2.2.2.1 hspec.2.2.2.2.2.2.1 hH2b n).symm.trans
      (LinearMap.ext fun u => Quotient.inductionOn' u fun _ => rfl)

private lemma ratKanFibration_over_simplex_relCohomologyEquiv_proj {X : SSet.{0}} {r : ℕ} (q : X ⟶ Δ[r])
    [HomotopicalAlgebra.Fibration q] (n : ℕ) (x : RatNormRelCohomology Δ[r] (SSet.boundary r) n) :
    ratKanFibration_over_simplex_relCohomologyEquiv q n
      (ratNormRelCohomologyMap (A₁ := (SSet.boundary r).preimage q) (A₂ := SSet.boundary r) q (fun _ _ h => h) n x) =
      ratNormRelCohomologyMap (A₁ := prodSubcomplex (SSet.boundary r) (kanFiber q (lastVertex r) : SSet.{0}))
        (A₂ := SSet.boundary r) (fst Δ[r] _) (fun _ _ h => h) n x := by
  refine Quotient.inductionOn' x fun c => congrArg (ratNormRelCohomologyMk _ _ n) <| Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => ?_
  have hφq := (kanFibration_over_simplex_homotopyEquiv q).choose_spec.choose_spec.choose_spec.choose_spec.1
  exact congrArg c.1.1.1 (ConcreteCategory.congr_hom (NatTrans.congr_app hφq (op ⦋n⦌)) σ)

/-! ### 2. `E_1` Vanishing and Rational `E_2` Edge Isomorphisms Over Reduced Bases -/

private def ratEvalAtBasepoint {S : SSet.{0}} (s₀ : S _⦋0⦌) : RatCohomology S 0 →ₗ[ℚ] ℚ :=
  Submodule.liftQ (ratCoboundaries S 0)
    { toFun := fun c => c.1 s₀, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
    (fun c hc => by rw [ratCoboundaries, Submodule.mem_bot] at hc; rw [hc]; rfl)

lemma ratH0_eq_smul_one_of_connected {F : SSet.{0}} [KanComplex F] (f₀ : F _⦋0⦌)
    (h0 : Subsingleton (kanPi F f₀ 0)) (u : RatCohomology F 0) :
    u = ratEvalAtBasepoint f₀ u • ratCohomologyOne F := by
  refine Quotient.inductionOn' u fun c => congrArg (ratCohomologyMk F 0) <| Subtype.ext <| funext fun v => ?_
  let s : F.PtSimplex 0 f₀ := { map := SSet.yonedaEquiv.symm v, comm := boundary.hom_ext₀ }
  obtain ⟨R⟩ := kanPiMk_eq_iff.mp (h0.elim (kanPiMk RelativeMorphism.const) (kanPiMk s))
  have hd := congrFun c.2 (SSet.yonedaEquiv R.map)
  rw [ratCoboundary_apply, Fin.sum_univ_two] at hd
  have hd0 : F.δ 0 (SSet.yonedaEquiv R.map) = f₀ := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, show (0 : Fin 2) = (Fin.last 0).castSucc from rfl, R.δ_castSucc_map]
    exact SSet.yonedaEquiv_const f₀
  have hd1 : F.δ 1 (SSet.yonedaEquiv R.map) = v := by
    rw [← stdSimplex.yonedaEquiv_δ_comp, show (1 : Fin 2) = (Fin.last 0).succ from rfl, R.δ_succ_map]
    exact SSet.yonedaEquiv.apply_symm_apply v
  rw [hd0, hd1] at hd; simp only [Fin.val_zero, Fin.val_one, pow_zero, pow_one, one_mul, neg_mul] at hd
  have hd' : c.1 f₀ + -c.1 v = 0 := hd
  change c.1 v = c.1 f₀ * 1; linarith

private lemma ratE1_vanish_of_lt_m {E' B' : SSet.{0}} (p' : E' ⟶ B') {b₀' : B' _⦋0⦌} {m r : ℕ}
    (hred : ∀ k < m, ∀ σ : B' _⦋k⦌, σ = constSimplex b₀' k) (hr0 : 0 < r) (hrm : r < m) (q : ℕ) :
    Subsingleton ((ratSerreDGA p').E 1 r q) := by
  have hempty : IsEmpty (B'.nonDegenerate r) := ⟨fun ⟨σ, hσ⟩ => hσ <| by
    rw [hred r hrm σ]; exact ⟨0, hr0, ⦋r⦌.const ⦋0⦌ 0, b₀', rfl⟩⟩
  exact (ratE1PullbackEquiv p' r (r + q)).toEquiv.subsingleton

private lemma ratE1_vanish_of_fiber_vanish {E' B' : SSet.{0}} (p' : E' ⟶ B') [HomotopicalAlgebra.Fibration p']
    {b₀' : B' _⦋0⦌} (hB0 : ∀ v : B' _⦋0⦌, v = b₀') {q : ℕ}
    (hFq : Subsingleton (RatCohomology (kanFiber p' b₀' : SSet.{0}) q)) (r : ℕ) :
    Subsingleton ((ratSerreDGA p').E 1 r q) := by
  have hpi : ∀ b : B'.nonDegenerate r,
      Subsingleton (RatNormRelCohomology (simplexPullback p' b.1) (pullbackBoundary p' b.1) (r + q)) := fun b => by
    let isoF := simplexPullback_fiber_iso p' hB0 b.1
    have hFsub : Subsingleton (RatNormCohomology (kanFiber (simplexPullbackProj p' b.1) (lastVertex r) : SSet.{0}) q) :=
      (ratNormCohomologyEquiv _ q).toEquiv.subsingleton_congr.mpr
        ((ratCohomologyEquivOfIso isoF q).toEquiv.subsingleton_congr.mp hFq)
    have e := (ratKanFibration_over_simplex_relCohomologyEquiv (simplexPullbackProj p' b.1) (r + q)).trans
      ((ratNormRelCohomologyCast _ _ (Nat.add_comm r q)).trans (ratCrossOmegaEquiv r q _).symm)
    exact e.toEquiv.subsingleton_congr.mpr hFsub
  exact (ratE1PullbackEquiv p' r (r + q)).toEquiv.subsingleton

/-- Rational base-edge map `H^r(B'; ℚ) →ₗ[ℚ] (ratSerreDGA p').E 2 r 0`. -/
def ratSerreBaseEdgeMap {E' B' : SSet.{0}} (p' : E' ⟶ B') (r : ℕ) :
    RatCohomology B' r →ₗ[ℚ] (ratSerreDGA p').E 2 r 0 :=
  (ratBaseClassEr p' 2 r le_rfl).comp (ratNormCohomologyEquiv B' r).symm.toLinearMap

/-- Rational fiber-edge map `(ratSerreDGA p').Page 2 0 q →ₗ[ℚ] H^q(fiberSubcomplex p' b₀'; ℚ)`. -/
def ratSerreFiberEdgeMap {E' B' : SSet.{0}} (p' : E' ⟶ B') (b₀' : B' _⦋0⦌) (q : ℕ) :
    (ratSerreDGA p').Page 2 0 q →ₗ[ℚ] RatCohomology (fiberSubcomplex p' b₀' : SSet.{0}) q :=
  (ratNormCohomologyEquiv _ q).toLinearMap.comp <|
    Submodule.liftQ ((ratSerreDGA p').denomInZ 2 0 q)
      ({ toFun := fun α => ratNormCohomologyMk _ q ⟨ratNormCochainMap (fiberSubcomplex p' b₀').ι q α.1, Subtype.ext <| funext fun σ => by
          change (ratCoboundary _ q (ratCochainMap (fiberSubcomplex p' b₀').ι q α.1.1)) σ = 0
          rw [← ratCochainMap_coboundary]; change (ratCoboundary E' q α.1.1) σ.1 = 0
          rcases (Subcomplex.mem_ofSimplex_obj_iff b₀' _).mp σ.2 with ⟨φ, hφ⟩
          exact α.2.2 σ.1 ⟨0, by omega, φ, b₀', hφ.symm⟩⟩
         map_add' := fun _ _ => by rw [← map_add]; congr 1
         map_smul' := fun c _ => by simp only [RingHom.id_apply]; rw [← map_smul]; congr 1 } :
        (ratSerreDGA p').Z 2 0 q →ₗ[ℚ] RatNormCohomology (fiberSubcomplex p' b₀' : SSet.{0}) q)
      (fun α hα => by
        rcases Submodule.mem_sup.mp hα with ⟨z, hz, u, hu, hzu⟩
        have hz0 : ratNormCochainMap (fiberSubcomplex p' b₀').ι q z = 0 := Subtype.ext <| funext fun σ => by
          rcases (Subcomplex.mem_ofSimplex_obj_iff b₀' _).mp σ.2 with ⟨φ, hφ⟩
          exact hz.1 σ.1 ⟨0, by omega, φ, b₀', hφ.symm⟩
        apply (Submodule.Quotient.mk_eq_zero _).mpr
        cases q with
        | zero =>
          rw [FilteredRatDGA.B, Submodule.mem_bot] at hu; rw [hu, add_zero] at hzu
          have hαz : (α.1 : RatNormCochain E' 0) = z := hzu.symm
          rw [ratNormCoboundaries, Submodule.mem_bot]; exact Subtype.ext (by change ratNormCochainMap _ 0 α.1 = 0; rw [hαz, hz0])
        | succ m =>
          rcases hu with ⟨_, β, _, rfl⟩
          let z' : RatNormCochain E' (m + 1) := z; let β' : RatNormCochain E' m := β
          have hαz : (α.1 : RatNormCochain E' (m + 1)) = z' + ratNormCoboundary E' m β' := hzu.symm
          refine ⟨ratNormCochainMap (fiberSubcomplex p' b₀').ι m β', Subtype.ext ?_⟩
          change ratNormCoboundary _ m (ratNormCochainMap _ m β') = ratNormCochainMap _ (m + 1) α.1
          rw [← ratNormCochainMap_coboundary, hαz, map_add, hz0, zero_add])

private lemma ratE1BaseMap_bijective {E' B' : SSet.{0}} (p' : E' ⟶ B') [HomotopicalAlgebra.Fibration p']
    {b₀' : B' _⦋0⦌} (hB0 : ∀ v : B' _⦋0⦌, v = b₀')
    (f₀ : (kanFiber p' b₀' : SSet.{0}) _⦋0⦌) (hF0 : Subsingleton (kanPi (kanFiber p' b₀') f₀ 0)) (r : ℕ) :
    let e1Base : RatNormCochain B' r →ₗ[ℚ] (ratSerreDGA p').E 1 r 0 :=
      { toFun := fun α => (ratSerreDGA p').pageMk 1 r (r + 0) ⟨ratNormCochainMap p' r α, ratNormCochainMap_mem_baseFilt p' r α, by
          change ratNormCoboundary E' r (ratNormCochainMap p' r α) ∈ ratBaseFilt p' (r + 1) (r + 1)
          rw [← ratNormCochainMap_coboundary]; exact ratNormCochainMap_mem_baseFilt p' (r + 1) _⟩
        map_add' := fun _ _ => by rw [← map_add]; congr 1
        map_smul' := fun c _ => by change _ = c • _; rw [← map_smul]; congr 1 }
    Function.Bijective e1Base := by
  intro e1Base
  let evalB : ∀ b : B'.nonDegenerate r, RatNormRelCohomology (simplexPullback p' b.1) (pullbackBoundary p' b.1) (r + 0) ≃ₗ[ℚ] ℚ := fun b =>
    let isoF := simplexPullback_fiber_iso p' hB0 b.1
    let e0 := (ratKanFibration_over_simplex_relCohomologyEquiv (simplexPullbackProj p' b.1) r).trans
      ((ratNormRelCohomologyCast _ _ (Nat.zero_add r).symm).trans (ratCrossOmegaEquiv r 0 _).symm)
    let f₀b : (kanFiber (simplexPullbackProj p' b.1) (lastVertex r) : SSet.{0}) _⦋0⦌ := isoF.inv.app (op ⦋0⦌) f₀
    have hFb0 : ∀ u : RatCohomology (kanFiber (simplexPullbackProj p' b.1) (lastVertex r) : SSet.{0}) 0,
        u = ratEvalAtBasepoint f₀b u • ratCohomologyOne _ := fun u => by
      let u' := ratCohomologyMap isoF.inv 0 u
      have hu' := ratH0_eq_smul_one_of_connected f₀ hF0 u'
      have hback : ratCohomologyMap isoF.hom 0 u' = u := (ratCohomologyEquivOfIso isoF 0).apply_symm_apply u
      have h1 : ratCohomologyMap isoF.hom 0 (ratCohomologyOne _) = ratCohomologyOne _ := rfl
      have hev : ratEvalAtBasepoint f₀ u' = ratEvalAtBasepoint f₀b u := by
        dsimp only [u', f₀b]; exact Quotient.inductionOn' u fun _ => rfl
      calc u = ratCohomologyMap isoF.hom 0 u' := hback.symm
        _ = ratCohomologyMap isoF.hom 0 (ratEvalAtBasepoint f₀ u' • ratCohomologyOne _) := by rw [← hu']
        _ = ratEvalAtBasepoint f₀b u • ratCohomologyOne _ := by rw [map_smul, h1, hev]
    e0.trans (LinearEquiv.ofBijective ((ratEvalAtBasepoint f₀b).comp (ratNormCohomologyEquiv _ 0).toLinearMap)
      ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx => (ratNormCohomologyEquiv _ 0).injective (by
          rw [map_zero, hFb0 (ratNormCohomologyEquiv _ 0 x), show ratEvalAtBasepoint f₀b (ratNormCohomologyEquiv _ 0 x) = 0 from hx, zero_smul])),
       fun c => ⟨c • (ratNormCohomologyEquiv _ 0).symm (ratCohomologyOne _), by
         change ratEvalAtBasepoint f₀b (ratNormCohomologyEquiv _ 0 (c • (ratNormCohomologyEquiv _ 0).symm (ratCohomologyOne _))) = c
         rw [map_smul, LinearEquiv.apply_symm_apply, map_smul]; change c * 1 = c; rw [mul_one]⟩⟩)
  let Φ : (ratSerreDGA p').E 1 r 0 ≃ₗ[ℚ] (B'.nonDegenerate r → ℚ) :=
    (ratE1PullbackEquiv p' r (r + 0)).trans (LinearEquiv.piCongrRight evalB)
  let ndEquiv : RatNormCochain B' r ≃ₗ[ℚ] (B'.nonDegenerate r → ℚ) :=
    LinearEquiv.ofBijective { toFun := fun α b => α.1 b.1, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
      ⟨fun α β h => Subtype.ext <| funext fun σ => by
          by_cases hnd : σ ∈ B'.nonDegenerate r
          · exact congrFun h ⟨σ, hnd⟩
          · rw [α.2 σ (by simpa [SSet.nonDegenerate] using hnd), β.2 σ (by simpa [SSet.nonDegenerate] using hnd)],
       fun f => ⟨⟨fun σ => if h : σ ∈ B'.nonDegenerate r then f ⟨σ, h⟩ else 0,
          fun σ hdeg => by dsimp only; rw [dif_neg fun hnd => hnd hdeg]⟩, funext fun b => dif_pos b.2⟩⟩
  suffices hcomp : (Φ : _ → _) ∘ e1Base = ndEquiv from
    (Function.Bijective.of_comp_iff' Φ.bijective _).mp (hcomp ▸ ndEquiv.bijective)
  funext α; funext b
  have hpb : ratE1PullbackEquiv p' r (r + 0) (e1Base α) b =
      (α.1 b.1) • ratNormRelCohomologyMap (A₁ := pullbackBoundary p' b.1) (A₂ := SSet.boundary r)
        (simplexPullbackProj p' b.1) (fun _ _ h => h) r
        (ratNormRelCohomologyMk Δ[r] (SSet.boundary r) r ⟨ratOmegaCochain r, ratOmegaCochain_cocycle r⟩) := by
    change ratE1PullbackEquiv p' r (r + 0) ((ratSerreDGA p').pageMk 1 r (r + 0) _) b = _
    rw [ratE1PullbackEquiv_mk, ← map_smul, ← map_smul]
    refine congrArg (ratNormRelCohomologyMk _ _ r) (Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun x => ?_)
    have hx2 : p'.app (op ⦋r⦌) x.1.1 = B'.map (stdSimplex.objEquiv x.1.2).op b.1 := x.2
    change α.1 (p'.app (op ⦋r⦌) x.1.1) = α.1 b.1 * (if x.1.2 = stdSimplex.objEquiv.symm (𝟙 ⦋r⦌) then 1 else 0)
    rw [hx2]; split_ifs with hx
    · rw [hx, Equiv.apply_symm_apply, show (𝟙 ⦋r⦌).op = 𝟙 (op ⦋r⦌) from rfl, B'.map_id, mul_one]; rfl
    · rw [mul_zero]; refine α.2 _ ?_
      have hbd : x.1.2 ∈ (SSet.boundary r).obj (op ⦋r⦌) := by
        by_contra hnb; rw [SSet.mem_boundary_iff_notMem_range] at hnb; push Not at hnb
        apply hx; apply stdSimplex.objEquiv.injective; rw [Equiv.apply_symm_apply]; ext i
        have hbij : Function.Bijective (stdSimplex.objEquiv x.1.2).toOrderHom := ⟨Finite.injective_iff_surjective.mpr hnb, hnb⟩
        have hsm := (stdSimplex.objEquiv x.1.2).toOrderHom.monotone.strictMono_of_injective hbij.1
        have hle : ∀ j : Fin (r + 1), j.1 ≤ ((stdSimplex.objEquiv x.1.2).toOrderHom j).1 := fun ⟨k, hk⟩ => by
          induction k with
          | zero => exact Nat.zero_le _
          | succ k ih =>
            have h1 : k ≤ ((stdSimplex.objEquiv x.1.2).toOrderHom ⟨k, Nat.lt_of_succ_lt hk⟩).1 := ih (Nat.lt_of_succ_lt hk)
            have h2 : ((stdSimplex.objEquiv x.1.2).toOrderHom ⟨k, Nat.lt_of_succ_lt hk⟩).1 <
                ((stdSimplex.objEquiv x.1.2).toOrderHom ⟨k + 1, hk⟩).1 :=
              hsm (show (⟨k, Nat.lt_of_succ_lt hk⟩ : Fin (r + 1)) < ⟨k + 1, hk⟩ from Nat.lt_succ_self k)
            change k + 1 ≤ _; omega
        have hsum : ∑ j : Fin (r + 1), j.1 = ∑ j : Fin (r + 1), ((stdSimplex.objEquiv x.1.2).toOrderHom j).1 :=
          (Fintype.sum_equiv (Equiv.ofBijective _ hbij) (fun j => ((stdSimplex.objEquiv x.1.2).toOrderHom j).1) (fun j => j.1) (fun _ => rfl)).symm
        exact ((Finset.sum_eq_sum_iff_of_le fun j _ => hle j).mp hsum i (Finset.mem_univ i)).symm
      rcases boundary_factors_lt hbd with ⟨m, hm, φ, ι, hfac⟩
      rw [← hfac, op_comp, B'.map_comp]; exact ⟨m, hm, φ, B'.map ι.op b.1, rfl⟩
  have hω : evalB b (ratNormRelCohomologyMap (simplexPullbackProj p' b.1) (fun _ _ h => h) r
      (ratNormRelCohomologyMk Δ[r] (SSet.boundary r) r ⟨ratOmegaCochain r, ratOmegaCochain_cocycle r⟩)) = 1 := by
    let Fb : SSet.{0} := (kanFiber (simplexPullbackProj p' b.1) (lastVertex r) : SSet.{0})
    change ratEvalAtBasepoint _ (ratNormCohomologyEquiv Fb 0 ((ratCrossOmegaEquiv r 0 Fb).symm
      (ratNormRelCohomologyCast (Δ[r] ⊗ Fb) (prodSubcomplex (SSet.boundary r) Fb) (Nat.zero_add r).symm
        (ratKanFibration_over_simplex_relCohomologyEquiv (simplexPullbackProj p' b.1) r
          (ratNormRelCohomologyMap (simplexPullbackProj p' b.1) (fun _ _ h => h) r
            (ratNormRelCohomologyMk Δ[r] (SSet.boundary r) r ⟨ratOmegaCochain r, ratOmegaCochain_cocycle r⟩)))))) = 1
    rw [ratKanFibration_over_simplex_relCohomologyEquiv_proj]
    have hone : (ratNormCohomologyEquiv Fb 0).symm (ratCohomologyOne Fb) =
        ratNormCohomologyMk Fb 0 ⟨⟨fun _ => 1, fun _ ⟨_, hm, _⟩ => (Nat.not_lt_zero _ hm).elim⟩,
          Subtype.ext (ratCoboundary_one Fb)⟩ := by
      apply (ratNormCohomologyEquiv Fb 0).injective; rw [LinearEquiv.apply_symm_apply]; rfl
    have hcross : ratNormRelCohomologyCast (Δ[r] ⊗ Fb) (prodSubcomplex (SSet.boundary r) Fb) (Nat.zero_add r).symm
        (ratNormRelCohomologyMap (fst Δ[r] Fb) (fun _ _ h => h) r (ratNormRelCohomologyMk Δ[r] (SSet.boundary r) r ⟨ratOmegaCochain r, ratOmegaCochain_cocycle r⟩)) =
        ratCrossOmegaEquiv r 0 Fb ((ratNormCohomologyEquiv Fb 0).symm (ratCohomologyOne Fb)) := by
      rw [hone]
      refine (show ∀ (N : ℕ) (hN : r = N) (u : ratNormRelCocycles (Δ[r] ⊗ Fb) (prodSubcomplex (SSet.boundary r) Fb) N),
          ratCochainCast (Δ[r] ⊗ Fb) hN (fun y => (ratOmegaCochain r).1.1 y.1) = u.1.1.1 →
          ratNormRelCohomologyCast _ _ hN (ratNormRelCohomologyMap (fst Δ[r] Fb) (fun _ _ h => h) r
            (ratNormRelCohomologyMk Δ[r] (SSet.boundary r) r ⟨ratOmegaCochain r, ratOmegaCochain_cocycle r⟩)) = ratNormRelCohomologyMk _ _ N u by
        rintro _ rfl u hu; rw [ratCochainCast_refl] at hu; exact congrArg (ratNormRelCohomologyMk _ _ _) (Subtype.ext (Subtype.ext (Subtype.ext hu))))
        (0 + r) (Nat.zero_add r).symm _ (funext fun σ => by
          change ratCochainCast (Δ[r] ⊗ Fb) (Nat.zero_add r).symm (fun y => (ratOmegaCochain r).1.1 y.1) σ =
            1 * (ratOmegaCochain r).1.1 (((Δ[r] ⊗ Fb).map (backFace 0 r).op σ).1)
          rw [one_mul]
          exact (show ∀ (N : ℕ) (h : r = N) (w : (Δ[r] ⊗ Fb) _⦋N⦌) (f : ⦋r⦌ ⟶ ⦋N⦌) (_ : ∀ i : Fin (r + 1), (f.toOrderHom i).1 = i.1),
              ratCochainCast (Δ[r] ⊗ Fb) h (fun y => (ratOmegaCochain r).1.1 y.1) w = (ratOmegaCochain r).1.1 (((Δ[r] ⊗ Fb).map f.op w).1) by
            rintro _ rfl w f hf; rw [ratCochainCast_refl, show f = 𝟙 ⦋r⦌ from by ext i; exact hf i, show (𝟙 ⦋r⦌).op = 𝟙 (op ⦋r⦌) from rfl]
            exact congrArg (fun z => (ratOmegaCochain r).1.1 z.1) (ConcreteCategory.congr_hom ((Δ[r] ⊗ Fb).map_id (op ⦋r⦌)) w).symm)
            (0 + r) (Nat.zero_add r).symm σ (backFace 0 r) (fun _ => Nat.zero_add _))
    rw [hcross, LinearEquiv.symm_apply_apply, LinearEquiv.apply_symm_apply]; rfl
  change evalB b (ratE1PullbackEquiv p' r (r + 0) (e1Base α) b) = α.1 b.1
  rw [hpb, map_smul, hω, smul_eq_mul, mul_one]

/-- `ratSerreBaseEdgeMap p' r : H^r(B'; ℚ) →ₗ[ℚ] (ratSerreDGA p').E 2 r 0` is bijective for every `r`. -/
theorem ratSerreBaseEdgeMap_bijective {E' B' : SSet.{0}} (p' : E' ⟶ B') [HomotopicalAlgebra.Fibration p']
    {b₀' : B' _⦋0⦌} (hB0 : ∀ v : B' _⦋0⦌, v = b₀')
    (f₀ : (kanFiber p' b₀' : SSet.{0}) _⦋0⦌) (hF0 : Subsingleton (kanPi (kanFiber p' b₀') f₀ 0)) (r : ℕ) :
    Function.Bijective (ratSerreBaseEdgeMap p' r) := by
  let e1Base : ∀ k, RatNormCochain B' k →ₗ[ℚ] (ratSerreDGA p').E 1 k 0 := fun k =>
    { toFun := fun α => (ratSerreDGA p').pageMk 1 k (k + 0) ⟨ratNormCochainMap p' k α, ratNormCochainMap_mem_baseFilt p' k α, by
        change ratNormCoboundary E' k (ratNormCochainMap p' k α) ∈ ratBaseFilt p' (k + 1) (k + 1)
        rw [← ratNormCochainMap_coboundary]; exact ratNormCochainMap_mem_baseFilt p' (k + 1) _⟩
      map_add' := fun _ _ => by rw [← map_add]; congr 1
      map_smul' := fun c _ => by change _ = c • _; rw [← map_smul]; congr 1 }
  have hbij := fun k => ratE1BaseMap_bijective p' hB0 f₀ hF0 k
  have hd_comm : ∀ k α, (ratSerreDGA p').diff 1 k (k + 0) (e1Base k α) =
      (ratSerreDGA p').pageCast 1 (p₁ := k + 1) (p₂ := k + 1) rfl (by omega : (k + 1) + 0 = (k + 0) + 1)
        (e1Base (k + 1) (ratNormCoboundary B' k α)) := fun k α => by
    change (ratSerreDGA p').diff 1 k (k + 0) ((ratSerreDGA p').pageMk 1 k (k + 0) _) =
      (ratSerreDGA p').pageCast 1 rfl _ ((ratSerreDGA p').pageMk 1 (k + 1) ((k + 1) + 0) _)
    rw [(ratSerreDGA p').diff_mk, (ratSerreDGA p').pageCast_mk]
    congr 1; exact Subtype.ext (ratNormCochainMap_coboundary p' k α).symm
  have hbase_mk : ∀ α : ratNormCocycles B' r, ratSerreBaseEdgeMap p' r (ratNormCohomologyEquiv B' r (ratNormCohomologyMk B' r α)) =
      (ratSerreDGA p').pageMk 2 r (r + 0) ⟨ratNormCochainMap p' r α.1, ratNormCochainMap_mem_baseFilt p' r α.1, by
        change ratNormCoboundary E' r (ratNormCochainMap p' r α.1) ∈ ratBaseFilt p' (r + 2) (r + 1)
        rw [← ratNormCochainMap_coboundary, show ratNormCoboundary B' r α.1 = 0 from α.2, map_zero]; exact (ratBaseFilt _ _ _).zero_mem⟩ := fun α => by
    unfold ratSerreBaseEdgeMap; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]; rfl
  refine ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx => ?_), fun z => ?_⟩
  · obtain ⟨w, rfl⟩ := (ratNormCohomologyEquiv B' r).surjective x
    refine Quotient.inductionOn' w (fun α hα => ?_) hx
    change ratSerreBaseEdgeMap p' r (ratNormCohomologyEquiv B' r (ratNormCohomologyMk B' r α)) = 0 at hα
    rw [hbase_mk] at hα
    have hps := (congrArg ((ratSerreDGA p').pageSuccEquiv 1 r (r + 0)) hα).trans (map_zero _)
    rw [FilteredRatDGA.pageSuccEquiv_mk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hps
    have hmem : e1Base r α.1 ∈ (ratSerreDGA p').incomingRange 1 r (r + 0) := hps
    change ratNormCohomologyEquiv B' r (ratNormCohomologyMk B' r α) = 0
    rw [map_eq_zero_iff _ (ratNormCohomologyEquiv B' r).injective, ratNormCohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    cases r with
    | zero =>
      unfold FilteredRatDGA.incomingRange at hmem; rw [dif_neg (by omega), Submodule.mem_bot] at hmem
      rw [ratNormCoboundaries, Submodule.mem_bot]; exact Subtype.ext ((hbij 0).1 (hmem.trans (map_zero _).symm))
    | succ r' =>
      unfold FilteredRatDGA.incomingRange at hmem; rw [dif_pos (by omega)] at hmem; rcases hmem with ⟨u, hu⟩
      let u' : (ratSerreDGA p').E 1 r' 0 := (ratSerreDGA p').pageCast 1 (by omega) (by omega) u
      have hu' : (ratSerreDGA p').diff 1 r' (r' + 0) u' =
          (ratSerreDGA p').pageCast 1 (p₁ := r' + 1) (p₂ := r' + 1) rfl (by omega : (r' + 1) + 0 = (r' + 0) + 1) (e1Base (r' + 1) α.1) := by
        have hpd : ∀ (p₁ p₂ n₁ n₂ : ℕ) (hp : p₁ = p₂) (hn : n₁ = n₂) (v : (ratSerreDGA p').Page 1 p₁ n₁),
            (ratSerreDGA p').diff 1 p₂ n₂ ((ratSerreDGA p').pageCast 1 hp hn v) =
              (ratSerreDGA p').pageCast 1 (congrArg (· + 1) hp) (congrArg (· + 1) hn) ((ratSerreDGA p').diff 1 p₁ n₁ v) := by rintro _ _ _ _ rfl rfl _; rfl
        have hpt : ∀ (p₁ p₂ p₃ n₁ n₂ n₃ : ℕ) (hp1 : p₁ = p₂) (hn1 : n₁ = n₂) (hp2 : p₂ = p₃) (hn2 : n₂ = n₃) (v : (ratSerreDGA p').Page 1 p₁ n₁),
            (ratSerreDGA p').pageCast 1 hp2 hn2 ((ratSerreDGA p').pageCast 1 hp1 hn1 v) = (ratSerreDGA p').pageCast 1 (hp1.trans hp2) (hn1.trans hn2) v := by
          rintro _ _ _ _ _ _ rfl rfl rfl rfl _; rfl
        apply ((ratSerreDGA p').pageCast 1 (p₁ := r' + 1) (p₂ := r' + 1) rfl (by omega : (r' + 0) + 1 = (r' + 1) + 0)).injective
        change (ratSerreDGA p').pageCast 1 rfl _ ((ratSerreDGA p').diff 1 r' (r' + 0) ((ratSerreDGA p').pageCast 1 (by omega) (by omega) u)) = _
        rw [hpd, hpt, hpt]; exact hu
      obtain ⟨β, hβ⟩ := (hbij r').2 u'
      have hβ' : (ratSerreDGA p').pageCast 1 (p₁ := r' + 1) (p₂ := r' + 1) rfl (by omega : (r' + 1) + 0 = (r' + 0) + 1)
          (e1Base (r' + 1) (ratNormCoboundary B' r' β)) =
          (ratSerreDGA p').pageCast 1 (p₁ := r' + 1) (p₂ := r' + 1) rfl (by omega : (r' + 1) + 0 = (r' + 0) + 1) (e1Base (r' + 1) α.1) := by
        rw [← hd_comm r' β, hβ]; exact hu'
      exact ⟨β, Subtype.ext ((hbij (r' + 1)).1 (((ratSerreDGA p').pageCast 1 (p₁ := r' + 1) (p₂ := r' + 1) rfl _).injective hβ'))⟩
  · obtain ⟨⟨y, hy⟩, hzy⟩ := Quotient.exists_rep ((ratSerreDGA p').pageSuccEquiv 1 r (r + 0) z)
    obtain ⟨α, rfl⟩ := (hbij r).2 y
    have hα : ratNormCoboundary B' r α = 0 := (hbij (r + 1)).1 (((ratSerreDGA p').pageCast 1 (p₁ := r + 1) (p₂ := r + 1) rfl _).injective (by
      rw [← hd_comm, show (ratSerreDGA p').diff 1 r (r + 0) (e1Base r α) = 0 from hy, map_zero, map_zero]))
    refine ⟨ratNormCohomologyEquiv B' r (ratNormCohomologyMk B' r ⟨α, hα⟩), ((ratSerreDGA p').pageSuccEquiv 1 r (r + 0)).injective ?_⟩
    rw [hbase_mk, FilteredRatDGA.pageSuccEquiv_mk]; exact hzy

/-- `ratSerreFiberEdgeMap p' b₀' q : (ratSerreDGA p').Page 2 0 q →ₗ[ℚ] H^q(F; ℚ)` is bijective when `B'` is `1`-reduced. -/
theorem ratSerreFiberEdgeMap_bijective {E' B' : SSet.{0}} (p' : E' ⟶ B') {b₀' : B' _⦋0⦌} {m : ℕ}
    (hm : 2 ≤ m) (hred : ∀ k < m, ∀ σ : B' _⦋k⦌, σ = constSimplex b₀' k) (q : ℕ) :
    Function.Bijective (ratSerreFiberEdgeMap p' b₀' q) := by
  have hE11 : Subsingleton ((ratSerreDGA p').E 1 1 q) := ratE1_vanish_of_lt_m p' hred (by omega) (by omega) q
  have hB0 : ∀ v : B' _⦋0⦌, v = b₀' := fun v => (hred 0 (by omega) v).trans (by
    change B'.map (⦋0⦌.const ⦋0⦌ 0).op b₀' = b₀'
    rw [show ⦋0⦌.const ⦋0⦌ 0 = 𝟙 ⦋0⦌ from by ext a; exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.2)).symm, op_id]
    exact ConcreteCategory.congr_hom (B'.map_id (op ⦋0⦌)) b₀')
  let b0nd : B'.nonDegenerate 0 := ⟨b₀', mem_nonDegenerate_zero B' b₀'⟩
  have huniq : ∀ b : B'.nonDegenerate 0, b = b0nd := fun b => Subtype.ext (hB0 b.1)
  let isoFib : simplexPullback p' b₀' ≅ (fiberSubcomplex p' b₀' : SSet.{0}) :=
    { hom := { app := fun _ => TypeCat.ofHom fun x => ⟨x.1.1, (Subcomplex.mem_ofSimplex_obj_iff b₀' _).mpr ⟨stdSimplex.objEquiv x.1.2, x.2.symm⟩⟩
               naturality := fun _ _ _ => rfl }
      inv := { app := fun r => TypeCat.ofHom fun y => ⟨(y.1, stdSimplex.objEquiv.symm (r.unop.const ⦋0⦌ 0)), by
                 rcases (Subcomplex.mem_ofSimplex_obj_iff b₀' _).mp y.2 with ⟨φ, hφ⟩
                 rw [← hφ, show φ = r.unop.const ⦋0⦌ 0 from by ext a; exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (φ.toOrderHom a).2)]; rfl⟩
               naturality := fun _ _ _ => by ext y; apply Subtype.ext; exact Prod.ext rfl (stdSimplex.objEquiv.injective (by ext a; rfl)) }
      hom_inv_id := by ext _ x; apply Subtype.ext; refine Prod.ext rfl (stdSimplex.objEquiv.injective ?_); ext a; exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((stdSimplex.objEquiv x.1.2).toOrderHom a).2)).symm
      inv_hom_id := by ext _ _; rfl }
  have hbd_empty : ∀ (k : ℕ) (x : (simplexPullback p' b₀') _⦋k⦌), x ∉ (pullbackBoundary p' b₀').obj (op ⦋k⦌) := fun _ x hx => by
    have hx' : x.1.2 ∈ (SSet.boundary 0).obj (op ⦋_⦌) := hx; rw [SSet.mem_boundary_iff_notMem_range] at hx'; rcases hx' with ⟨j, hj⟩
    exact hj ⟨0, Fin.ext (by omega)⟩
  let fCoc : ratNormRelCocycles (simplexPullback p' b₀') (pullbackBoundary p' b₀') q →ₗ[ℚ] ratNormCocycles (fiberSubcomplex p' b₀' : SSet.{0}) q :=
    { toFun := fun c => ⟨ratNormCochainMap isoFib.inv q c.1.1, by
        change ratNormCoboundary _ q (ratNormCochainMap isoFib.inv q c.1.1) = 0
        rw [← ratNormCochainMap_coboundary, show ratNormCoboundary _ q c.1.1 = 0 from congrArg Subtype.val c.2, map_zero]⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _), map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  let gCoc : ratNormCocycles (fiberSubcomplex p' b₀' : SSet.{0}) q →ₗ[ℚ] ratNormRelCocycles (simplexPullback p' b₀') (pullbackBoundary p' b₀') q :=
    { toFun := fun c => ⟨⟨ratNormCochainMap isoFib.hom q c.1, fun σ h => absurd h (hbd_empty q σ)⟩, Subtype.ext <| by
        change ratNormCoboundary _ q (ratNormCochainMap isoFib.hom q c.1) = 0
        rw [← ratNormCochainMap_coboundary, show ratNormCoboundary _ q c.1 = 0 from c.2, map_zero]⟩
      map_add' := fun _ _ => Subtype.ext (Subtype.ext (map_add _ _ _)), map_smul' := fun _ _ => Subtype.ext (Subtype.ext (map_smul _ _ _)) }
  let eRel : RatNormRelCohomology (simplexPullback p' b₀') (pullbackBoundary p' b₀') q ≃ₗ[ℚ] RatNormCohomology (fiberSubcomplex p' b₀' : SSet.{0}) q :=
    LinearEquiv.ofLinearMap
      (Submodule.mapQ (ratNormRelCoboundaries _ _ q) (ratNormCoboundaries _ q) fCoc (by
        cases q with
        | zero => simp [ratNormRelCoboundaries, ratNormCoboundaries]
        | succ k => rintro _ ⟨β, rfl⟩; exact ⟨ratNormCochainMap isoFib.inv k β.1, Subtype.ext (ratNormCochainMap_coboundary isoFib.inv k β.1).symm⟩))
      (Submodule.mapQ (ratNormCoboundaries _ q) (ratNormRelCoboundaries _ _ q) gCoc (by
        cases q with
        | zero => simp [ratNormRelCoboundaries, ratNormCoboundaries]
        | succ k => rintro _ ⟨β, rfl⟩; exact ⟨⟨ratNormCochainMap isoFib.hom k β, fun σ h => absurd h (hbd_empty k σ)⟩,
                      Subtype.ext (Subtype.ext (ratNormCochainMap_coboundary isoFib.hom k β).symm)⟩))
      (LinearMap.ext fun x => Quotient.inductionOn' x fun c => congrArg (ratNormCohomologyMk _ q) <| Subtype.ext <| Subtype.ext <| funext fun σ => by
        change c.1.1 ((isoFib.inv ≫ isoFib.hom).app (op ⦋q⦌) σ) = c.1.1 σ; rw [isoFib.inv_hom_id]; rfl)
      (LinearMap.ext fun x => Quotient.inductionOn' x fun c => congrArg (ratNormRelCohomologyMk _ _ q) <| Subtype.ext <| Subtype.ext <| Subtype.ext <| funext fun σ => by
        change c.1.1.1 ((isoFib.hom ≫ isoFib.inv).app (op ⦋q⦌) σ) = c.1.1.1 σ
        exact congrArg c.1.1.1 (ConcreteCategory.congr_hom (NatTrans.congr_app isoFib.hom_inv_id (op ⦋q⦌)) σ))
  let eE2E1 : (ratSerreDGA p').Page 2 0 q ≃ₗ[ℚ] (ratSerreDGA p').Page 1 0 q :=
    ((ratSerreDGA p').pageSuccEquiv 1 0 q).trans <| LinearEquiv.ofBijective
      ((LinearMap.ker ((ratSerreDGA p').diff 1 0 q)).subtype.comp <| Submodule.liftQ _ LinearMap.id (fun ⟨x, _⟩ hx => Subtype.ext <| by
        change x ∈ (ratSerreDGA p').incomingRange 1 0 q at hx; unfold FilteredRatDGA.incomingRange at hx
        rw [dif_neg (by omega), Submodule.mem_bot] at hx; exact hx))
      ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx => Quotient.inductionOn' x (fun ⟨y, _⟩ hy => by
          have hy0 : y = 0 := hy; subst hy0; exact Submodule.zero_mem _) hx),
       fun y => ⟨Submodule.Quotient.mk ⟨y, by
         rw [LinearMap.mem_ker]
         exact ((ratSerreDGA p').pageCast 1 (Nat.zero_add 1) (by omega : q + 1 = 1 + q)).injective
           (hE11.elim _ ((ratSerreDGA p').pageCast 1 (Nat.zero_add 1) (by omega : q + 1 = 1 + q) 0))⟩, rfl⟩⟩
  let eAll := eE2E1.trans ((ratE1PullbackEquiv p' 0 q).trans
    ((LinearEquiv.ofBijective (LinearMap.proj b0nd) ⟨fun f g h => funext fun b => by rw [huniq b]; exact h,
      fun v => ⟨fun b => (huniq b).symm ▸ v, by simp⟩⟩).trans (eRel.trans (ratNormCohomologyEquiv _ q))))
  have heq : (ratSerreFiberEdgeMap p' b₀' q : _ → _) = eAll := funext fun x => Quotient.inductionOn' x fun α => by
    change ratSerreFiberEdgeMap p' b₀' q ((ratSerreDGA p').pageMk 2 0 q α) = eAll ((ratSerreDGA p').pageMk 2 0 q α)
    have hL : ratSerreFiberEdgeMap p' b₀' q ((ratSerreDGA p').pageMk 2 0 q α) =
        ratNormCohomologyEquiv _ q (ratNormCohomologyMk _ q ⟨ratNormCochainMap (fiberSubcomplex p' b₀').ι q α.1, _⟩) := rfl
    have hR : eAll ((ratSerreDGA p').pageMk 2 0 q α) =
        ratNormCohomologyEquiv _ q (eRel (ratE1PullbackEquiv p' 0 q (eE2E1 ((ratSerreDGA p').pageMk 2 0 q α)) b0nd)) := rfl
    have h1 : eE2E1 ((ratSerreDGA p').pageMk 2 0 q α) = (ratSerreDGA p').pageMk 1 0 q ⟨α.1, (ratSerreDGA p').Z_antitone_r (by omega) 0 q α.2⟩ := rfl
    rw [hL, hR, h1, ratE1PullbackEquiv_mk]; rfl
  rw [heq]; exact eAll.bijective

lemma eilenbergSub_reduced' {B : SSet.{0}} (b₀ : B _⦋0⦌) (m : ℕ) :
    ∀ j < m, ∀ σ : (eilenbergSub B b₀ m : SSet.{0}) _⦋j⦌, σ = constSimplex (eilenbergSubBase B b₀ m) j :=
  fun _ hj σ => Subtype.ext (eilenbergSub_eq_const_of_lt hj σ.2)

lemma eilenbergSub_zero_unique' {B : SSet.{0}} (b₀ : B _⦋0⦌) {m : ℕ} (hm : 2 ≤ m)
    (v : (eilenbergSub B b₀ m : SSet.{0}) _⦋0⦌) : v = eilenbergSubBase B b₀ m :=
  (eilenbergSub_reduced' b₀ m 0 (by omega) v).trans <| by
    change (eilenbergSub B b₀ m : SSet.{0}).map (⦋0⦌.const ⦋0⦌ 0).op _ = _
    rw [show ⦋0⦌.const ⦋0⦌ 0 = 𝟙 ⦋0⦌ from by ext a; exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ a.2)).symm, op_id]
    exact ConcreteCategory.congr_hom ((eilenbergSub B b₀ m : SSet.{0}).map_id (op ⦋0⦌)) _

/-- Vanishing of `E_2^{r, q}` in the Serre range for `eilenbergPullbackProj p b₀ m`. -/
theorem ratE2_vanish_eilenbergPullback {E B : SSet.{0}} [KanComplex B] (p : E ⟶ B)
    [HomotopicalAlgebra.Fibration p] (b₀ : B _⦋0⦌) {m n : ℕ} (hm : 2 ≤ m)
    (hF : ∀ q, 0 < q → q < n → Subsingleton (RatCohomology (kanFiber p b₀ : SSet.{0}) q))
    (r q : ℕ) (hr : 0 < r) (hq : 0 < q) (hrq : r + q < m + n) :
    Subsingleton ((ratSerreDGA (eilenbergPullbackProj p b₀ m)).E 2 r q) := by
  let p' := eilenbergPullbackProj p b₀ m
  have hF' : ∀ q', 0 < q' → q' < n → Subsingleton (RatCohomology (kanFiber p' (eilenbergSubBase B b₀ m) : SSet.{0}) q') :=
    fun q' hq0 hqn => (ratCohomologyEquivOfIso (eilenbergPullback_fiberIso p b₀ m) q').toEquiv.subsingleton_congr.mp (hF q' hq0 hqn)
  have h1 : Subsingleton ((ratSerreDGA p').E 1 r q) :=
    if hrm : r < m then ratE1_vanish_of_lt_m p' (eilenbergSub_reduced' b₀ m) hr hrm q
    else ratE1_vanish_of_fiber_vanish p' (eilenbergSub_zero_unique' b₀ hm) (hF' q hq (by omega)) r
  have hsub : Subsingleton (LinearMap.ker ((ratSerreDGA p').diff 1 r (r + q))) := ⟨fun a b => Subtype.ext (h1.elim a.1 b.1)⟩
  let S := Submodule.comap (LinearMap.ker ((ratSerreDGA p').diff 1 r (r + q))).subtype ((ratSerreDGA p').incomingRange 1 r (r + q))
  have : Subsingleton (LinearMap.ker ((ratSerreDGA p').diff 1 r (r + q)) ⧸ S) :=
    ⟨fun a b => Submodule.Quotient.induction_on S a fun u => Submodule.Quotient.induction_on S b fun v =>
      (Submodule.Quotient.eq S).mpr (by rw [hsub.elim u v, sub_self]; exact S.zero_mem)⟩
  exact ((ratSerreDGA p').pageSuccEquiv 1 r (r + q)).toEquiv.subsingleton

/-- Non-vacuous sanity check: `ratSerreBaseEdgeMap` is bijective on `fst Δ[0] Δ[0]`. -/
theorem rationalSerreEdges_sanity (r : ℕ) :
    Function.Bijective (ratSerreBaseEdgeMap (fst (Δ[0] : SSet.{0}) (Δ[0] : SSet.{0})) r) := by
  let d₀ : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  have h0 : ∀ v : (Δ[0] : SSet.{0}) _⦋0⦌, v = d₀ := fun v => stdSimplex.objEquiv.injective (by
    ext a; exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((stdSimplex.objEquiv v).toOrderHom a).2)).trans
      (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((stdSimplex.objEquiv d₀).toOrderHom a).2)).symm)
  have hsub : ∀ (k : ℕ) (x y : (Δ[0] : SSet.{0}) _⦋k⦌), x = y := fun _ x y => stdSimplex.objEquiv.injective (by
    ext a; exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((stdSimplex.objEquiv x).toOrderHom a).2)).trans
      (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((stdSimplex.objEquiv y).toOrderHom a).2)).symm)
  have : HomotopicalAlgebra.Fibration (fst (Δ[0] : SSet.{0}) (Δ[0] : SSet.{0})) := by
    rw [modelCategoryQuillen.fibration_iff]; rintro _ _ _ h
    simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at h; obtain ⟨k, ⟨i⟩⟩ := h
    refine ⟨fun {u v} huv => ⟨⟨⟨lift v (SSet.const d₀), CartesianMonoidalCategory.hom_ext _ _ (by rw [Category.assoc, lift_fst]; exact huv.w.symm) (by ext), by simp⟩⟩⟩⟩
  let f₀ : (kanFiber (fst (Δ[0] : SSet.{0}) (Δ[0] : SSet.{0})) d₀ : SSet.{0}) _⦋0⦌ :=
    ⟨(d₀, d₀), (Subcomplex.mem_ofSimplex_obj_iff d₀ _).mpr ⟨𝟙 ⦋0⦌, rfl⟩⟩
  have hF0 : Subsingleton (kanPi (kanFiber (fst (Δ[0] : SSet.{0}) (Δ[0] : SSet.{0})) d₀) f₀ 0) := ⟨fun a b => by
    dsimp only [kanPi] at a b; obtain ⟨s, rfl⟩ := Quot.exists_rep a; obtain ⟨t, rfl⟩ := Quot.exists_rep b
    congr 1; apply RelativeMorphism.ext; ext k x; exact Subtype.ext (Prod.ext (hsub _ _ _) (hsub _ _ _))⟩
  exact ratSerreBaseEdgeMap_bijective (fst (Δ[0] : SSet.{0}) (Δ[0] : SSet.{0})) h0 f₀ hF0 r

end SymmetryPhysics.Topology.GeometricBordism.RationalSerreExact
