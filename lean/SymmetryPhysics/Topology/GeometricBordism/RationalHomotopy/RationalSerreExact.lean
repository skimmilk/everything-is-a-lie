/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.RationalHomotopy.RationalSerreEdges

/-!
# Rational Serre Exact Sequence and Acyclic-Fiber Isomorphism for Kan Fibrations

Establishes the rational cohomology Serre exact sequence, transgression naturality, acyclic-fiber
isomorphism, and rational homotopy-fiber vanishing for any Kan fibration `p : E ⟶ B` over an
`(m - 1)`-connected Kan complex `B` (`m ≥ 2`) with connected fiber `F = kanFiber p b₀`:

1. `ratSerreTransgression`, `ratSerre_exact_at_total`, `ratSerre_exact_at_fiber`,
   `ratSerre_exact_at_base`.
2. `ratSerreTransgression_natural`: direct page-map naturality of transgression along any
   commuting square of Kan fibrations.
3. `ratCohomology_iso_of_fiber_acyclic`, `kanLoopSpaceR_ratCohomology_vanish_of_acyclic`,
   `kanHofibR_ratCohomology_vanish_of_cohomologyMap_bijective`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory SSet
open scoped SSet.modelCategoryQuillen BigOperators Classical
open SymmetryPhysics.Topology.GeometricBordism
open KanHomotopy SimplicialHurewicz SimplicialEM SimplicialEMLoop KanLoop KanLoopPi
open RationalTopology RationalFilteredDGA RationalFilteredDGA.FilteredRatDGA RationalSerre
open SimplicialSerre KanFibrationTriv SerreE2Edge KanSpectrumHofib Mod2Whitehead TransgressionSS

namespace SymmetryPhysics.Topology.GeometricBordism.RationalSerreExact

private def ratEilenbergFiberEdgeEquiv {E B : SSet.{0}} (p : E ⟶ B) (b₀ : B _⦋0⦌) {m : ℕ} (hm : 2 ≤ m) (k : ℕ) :
    (ratSerreDGA (eilenbergPullbackProj p b₀ m)).Page 2 0 k ≃ₗ[ℚ]
      RatCohomology (fiberSubcomplex (eilenbergPullbackProj p b₀ m) (eilenbergSubBase B b₀ m) : SSet.{0}) k :=
  LinearEquiv.ofBijective (ratSerreFiberEdgeMap (eilenbergPullbackProj p b₀ m) (eilenbergSubBase B b₀ m) k)
    (ratSerreFiberEdgeMap_bijective _ hm (eilenbergSub_reduced' b₀ m) k)

private def ratEilenbergBaseEdgeEquiv {E B : SSet.{0}} (p : E ⟶ B) [HomotopicalAlgebra.Fibration p]
    (b₀ : B _⦋0⦌) {m : ℕ} (hm : 2 ≤ m) (f₀ : (kanFiber p b₀ : SSet.{0}) _⦋0⦌)
    (hF0 : Subsingleton (kanPi (kanFiber p b₀) f₀ 0)) (k : ℕ) :
    RatCohomology (eilenbergSub B b₀ m : SSet.{0}) k ≃ₗ[ℚ] (ratSerreDGA (eilenbergPullbackProj p b₀ m)).E 2 k 0 :=
  let isoK : (kanFiber (eilenbergPullbackProj p b₀ m) (eilenbergSubBase B b₀ m) : SSet.{0}) ≅ (kanFiber p b₀ : SSet.{0}) :=
    eilenbergPullback_fiberIso p b₀ m
  LinearEquiv.ofBijective (ratSerreBaseEdgeMap (eilenbergPullbackProj p b₀ m) k)
    (ratSerreBaseEdgeMap_bijective _ (eilenbergSub_zero_unique' b₀ hm) (isoK.inv.app (op ⦋0⦌) f₀)
      (kanPi_subsingleton_of_iso isoK (by change (isoK.inv ≫ isoK.hom).app (op ⦋0⦌) f₀ = f₀; rw [isoK.inv_hom_id]; rfl) hF0) k)

private lemma ratBaseEdge_comp_serreBaseEdge {E' B' : SSet.{0}} (p' : E' ⟶ B') (k : ℕ) (y : RatCohomology B' k) :
    ratNormCohomologyEquiv E' k ((ratSerreDGA p').baseEdge k (ratSerreBaseEdgeMap p' k y)) = ratCohomologyMap p' k y := by
  obtain ⟨w, rfl⟩ := (ratNormCohomologyEquiv B' k).surjective y
  refine Submodule.Quotient.induction_on _ w fun η => ?_
  have hbase : ratSerreBaseEdgeMap p' k (ratNormCohomologyEquiv B' k (ratNormCohomologyMk B' k η)) =
      (ratSerreDGA p').pageMk 2 k k ⟨ratNormCochainMap p' k η.1, ratNormCochainMap_mem_baseFilt p' k η.1, by
        change ratNormCoboundary E' k (ratNormCochainMap p' k η.1) ∈ ratBaseFilt p' (k + 2) (k + 1)
        rw [← ratNormCochainMap_coboundary, show ratNormCoboundary B' k η.1 = 0 from η.2, map_zero]; exact (ratBaseFilt _ _ _).zero_mem⟩ := by
    unfold ratSerreBaseEdgeMap; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]; rfl
  change ratNormCohomologyEquiv E' k ((ratSerreDGA p').baseEdge k (ratSerreBaseEdgeMap p' k (ratNormCohomologyEquiv B' k (ratNormCohomologyMk B' k η)))) = _
  rw [hbase, FilteredRatDGA.baseEdge_mk]; rfl

private lemma ratSerreFiberEdge_comp_fiberEdge {E' B' : SSet.{0}} (p' : E' ⟶ B') (b₀' : B' _⦋0⦌) (k : ℕ)
    (x : RatNormCohomology E' k) :
    ratSerreFiberEdgeMap p' b₀' k ((ratSerreDGA p').fiberEdge k x) =
      ratCohomologyMap (fiberSubcomplex p' b₀').ι k (ratNormCohomologyEquiv E' k x) :=
  Submodule.Quotient.induction_on _ x fun _ => rfl

/-- **Rational Serre Transgression:** `τ : H^k(F; ℚ) →ₗ[ℚ] H^{k+1}(B; ℚ)` for `1 ≤ k`, `k + 1 < m + n`. -/
def ratSerreTransgression {E B : SSet.{0}} [KanComplex B] (p : E ⟶ B) [HomotopicalAlgebra.Fibration p]
    (b₀ : B _⦋0⦌) {m n : ℕ} (hm : 2 ≤ m) (hB : ∀ j < m, Subsingleton (kanPi B b₀ j))
    (f₀ : (kanFiber p b₀ : SSet.{0}) _⦋0⦌) (hF0 : Subsingleton (kanPi (kanFiber p b₀) f₀ 0))
    (hF : ∀ q, 0 < q → q < n → Subsingleton (RatCohomology (kanFiber p b₀ : SSet.{0}) q))
    {k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 < m + n) :
    RatCohomology (fiberSubcomplex p b₀ : SSet.{0}) k →ₗ[ℚ] RatCohomology B (k + 1) :=
  (eilenbergBase_ratCohomologyEquiv b₀ m hB (k + 1)).symm.toLinearMap.comp <|
    (ratEilenbergBaseEdgeEquiv p b₀ hm f₀ hF0 (k + 1)).symm.toLinearMap.comp <|
      (dgaTransgression (ratSerreDGA (eilenbergPullbackProj p b₀ m)) hk
        (fun r q hr hq _ => ratE2_vanish_eilenbergPullback p b₀ hm hF r q hr hq (by omega))
        (fun r q hr hq _ => ratE2_vanish_eilenbergPullback p b₀ hm hF r q hr hq (by omega))).comp <|
        (ratEilenbergFiberEdgeEquiv p b₀ hm k).symm.toLinearMap.comp (ratCohomologyEquivOfIso (eilenbergPullback_fiberIso p b₀ m) k).toLinearMap

section Exactness

variable {E B : SSet.{0}} [KanComplex B] (p : E ⟶ B) [HomotopicalAlgebra.Fibration p]
  (b₀ : B _⦋0⦌) {m n : ℕ} (hm : 2 ≤ m) (hB : ∀ j < m, Subsingleton (kanPi B b₀ j))
  (f₀ : (kanFiber p b₀ : SSet.{0}) _⦋0⦌) (hF0 : Subsingleton (kanPi (kanFiber p b₀) f₀ 0))
  (hF : ∀ q, 0 < q → q < n → Subsingleton (RatCohomology (kanFiber p b₀ : SSet.{0}) q))

include hm hB f₀ hF0 hF

/-- **Rational Serre exactness at `H^k(E; ℚ)`:** `im(p^*) = ker(i^*)` for `1 ≤ k < m + n`. -/
theorem ratSerre_exact_at_total {k : ℕ} (hk : 1 ≤ k) (hkn : k < m + n) :
    LinearMap.range (ratCohomologyMap p k) = LinearMap.ker (ratCohomologyMap (fiberSubcomplex p b₀).ι k) := by
  let p' := eilenbergPullbackProj p b₀ m; let b₀' := eilenbergSubBase B b₀ m
  let eE := eilenbergPullback_ratCohomologyEquiv p b₀ m hB k; let eB := eilenbergBase_ratCohomologyEquiv b₀ m hB k
  let eN := ratNormCohomologyEquiv (eilenbergPullback p b₀ m : SSet.{0}) k
  let eFiso := ratCohomologyEquivOfIso (eilenbergPullback_fiberIso p b₀ m) k
  let eFib := ratEilenbergFiberEdgeEquiv p b₀ hm k; let eBas := ratEilenbergBaseEdgeEquiv p b₀ hm f₀ hF0 k
  have hdga := dga_exact_at_total (ratSerreDGA p') hk (fun r hr hrk => ratE2_vanish_eilenbergPullback p b₀ hm hF r (k - r) hr (by omega) (by omega))
  ext x; constructor
  · rintro ⟨y, rfl⟩
    have hpE : eE (ratCohomologyMap p k y) = ratCohomologyMap p' k (eB y) := Submodule.Quotient.induction_on _ y fun _ => rfl
    have hmem : ((ratSerreDGA p').baseEdge k) (eBas (eB y)) = eN.symm (eE (ratCohomologyMap p k y)) :=
      eN.injective (by rw [LinearEquiv.apply_symm_apply, hpE]; exact ratBaseEdge_comp_serreBaseEdge p' k (eB y))
    have hker : (ratSerreDGA p').fiberEdge k (eN.symm (eE (ratCohomologyMap p k y))) = 0 := by
      have : eN.symm (eE (ratCohomologyMap p k y)) ∈ LinearMap.range ((ratSerreDGA p').baseEdge k) := ⟨eBas (eB y), hmem⟩
      rw [hdga] at this; exact this
    have hfi := (congrArg (ratSerreFiberEdgeMap p' b₀' k) hker).trans (map_zero _)
    rw [ratSerreFiberEdge_comp_fiberEdge, LinearEquiv.apply_symm_apply] at hfi
    rw [LinearMap.mem_ker]; apply eFiso.injective; rw [map_zero]
    exact (show eFiso (ratCohomologyMap (fiberSubcomplex p b₀).ι k (ratCohomologyMap p k y)) =
      ratCohomologyMap (fiberSubcomplex p' b₀').ι k (eE (ratCohomologyMap p k y)) from Submodule.Quotient.induction_on _ y fun _ => rfl).trans hfi
  · intro hx; rw [LinearMap.mem_ker] at hx
    have hfi : ratSerreFiberEdgeMap p' b₀' k ((ratSerreDGA p').fiberEdge k (eN.symm (eE x))) = 0 := by
      rw [ratSerreFiberEdge_comp_fiberEdge, LinearEquiv.apply_symm_apply,
        show ratCohomologyMap (fiberSubcomplex p' b₀').ι k (eE x) = eFiso (ratCohomologyMap (fiberSubcomplex p b₀).ι k x) from
          Submodule.Quotient.induction_on _ x fun _ => rfl, hx, map_zero]
    have hker : eN.symm (eE x) ∈ LinearMap.ker ((ratSerreDGA p').fiberEdge k) := eFib.injective (hfi.trans (map_zero _).symm)
    rw [← hdga] at hker; rcases hker with ⟨z, hz⟩; obtain ⟨y', rfl⟩ := eBas.surjective z
    refine ⟨eB.symm y', eE.injective ?_⟩
    have hpE : eE (ratCohomologyMap p k (eB.symm y')) = ratCohomologyMap p' k y' := by
      have h1 : eE (ratCohomologyMap p k (eB.symm y')) = ratCohomologyMap p' k (eB (eB.symm y')) := Submodule.Quotient.induction_on _ (eB.symm y') fun _ => rfl
      rw [h1, LinearEquiv.apply_symm_apply]
    rw [hpE, ← ratBaseEdge_comp_serreBaseEdge p' k y']; exact (congrArg eN hz).trans (eN.apply_symm_apply _)

/-- **Rational Serre exactness at `H^k(F; ℚ)`:** `im(i^*) = ker(τ)` for `1 ≤ k`, `k + 1 < m + n`. -/
theorem ratSerre_exact_at_fiber {k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 < m + n) :
    LinearMap.range (ratCohomologyMap (fiberSubcomplex p b₀).ι k) = LinearMap.ker (ratSerreTransgression p b₀ hm hB f₀ hF0 hF hk hkn) := by
  let p' := eilenbergPullbackProj p b₀ m; let b₀' := eilenbergSubBase B b₀ m
  let eE := eilenbergPullback_ratCohomologyEquiv p b₀ m hB k; let eB := eilenbergBase_ratCohomologyEquiv b₀ m hB (k + 1)
  let eN := ratNormCohomologyEquiv (eilenbergPullback p b₀ m : SSet.{0}) k
  let eFiso := ratCohomologyEquivOfIso (eilenbergPullback_fiberIso p b₀ m) k
  let eFib := ratEilenbergFiberEdgeEquiv p b₀ hm k; let eBas := ratEilenbergBaseEdgeEquiv p b₀ hm f₀ hF0 (k + 1)
  let hvanK := fun r q hr hq (_ : r + q = k) => ratE2_vanish_eilenbergPullback p b₀ hm hF r q hr hq (by omega)
  let hvanK1 := fun r q hr hq (_ : r + q = k + 1) => ratE2_vanish_eilenbergPullback p b₀ hm hF r q hr hq (by omega)
  have hdga := dga_exact_at_fiber (ratSerreDGA p') hk hvanK hvanK1
  ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker]
  have hker_iff : ratSerreTransgression p b₀ hm hB f₀ hF0 hF hk hkn x = 0 ↔
      eFib.symm (eFiso x) ∈ LinearMap.ker (dgaTransgression (ratSerreDGA p') hk hvanK hvanK1) := by
    change eB.symm (eBas.symm (dgaTransgression (ratSerreDGA p') hk hvanK hvanK1 (eFib.symm (eFiso x)))) = 0 ↔ _
    simp only [LinearEquiv.map_eq_zero_iff, LinearMap.mem_ker]
  rw [hker_iff, ← hdga, LinearMap.mem_range]; constructor
  · rintro ⟨u, rfl⟩; refine ⟨eN.symm (eE u), eFib.injective ?_⟩
    rw [LinearEquiv.apply_symm_apply]; change ratSerreFiberEdgeMap p' b₀' k ((ratSerreDGA p').fiberEdge k (eN.symm (eE u))) = _
    rw [ratSerreFiberEdge_comp_fiberEdge, LinearEquiv.apply_symm_apply]; exact Submodule.Quotient.induction_on _ u fun _ => rfl
  · rintro ⟨w, hw⟩; refine ⟨eE.symm (eN w), eFiso.injective ?_⟩
    have h1 : ratCohomologyMap (fiberSubcomplex p' b₀').ι k (eN w) = eFiso x :=
      (ratSerreFiberEdge_comp_fiberEdge p' b₀' k w).symm.trans (by have := congrArg eFib hw; rwa [LinearEquiv.apply_symm_apply] at this)
    have h2 : eFiso (ratCohomologyMap (fiberSubcomplex p b₀).ι k (eE.symm (eN w))) =
        ratCohomologyMap (fiberSubcomplex p' b₀').ι k (eE (eE.symm (eN w))) := Submodule.Quotient.induction_on _ (eE.symm (eN w)) fun _ => rfl
    rw [h2, LinearEquiv.apply_symm_apply, h1]

/-- **Rational Serre exactness at `H^{k+1}(B; ℚ)`:** `ker(p^*) = im(τ)` for `1 ≤ k`, `k + 1 < m + n`. -/
theorem ratSerre_exact_at_base {k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 < m + n) :
    LinearMap.ker (ratCohomologyMap p (k + 1)) = LinearMap.range (ratSerreTransgression p b₀ hm hB f₀ hF0 hF hk hkn) := by
  let p' := eilenbergPullbackProj p b₀ m
  let eE := eilenbergPullback_ratCohomologyEquiv p b₀ m hB (k + 1); let eB := eilenbergBase_ratCohomologyEquiv b₀ m hB (k + 1)
  let eN := ratNormCohomologyEquiv (eilenbergPullback p b₀ m : SSet.{0}) (k + 1)
  let eFiso := ratCohomologyEquivOfIso (eilenbergPullback_fiberIso p b₀ m) k
  let eFib := ratEilenbergFiberEdgeEquiv p b₀ hm k; let eBas := ratEilenbergBaseEdgeEquiv p b₀ hm f₀ hF0 (k + 1)
  let hvanK := fun r q hr hq (_ : r + q = k) => ratE2_vanish_eilenbergPullback p b₀ hm hF r q hr hq (by omega)
  let hvanK1 := fun r q hr hq (_ : r + q = k + 1) => ratE2_vanish_eilenbergPullback p b₀ hm hF r q hr hq (by omega)
  have hdga := dga_exact_at_base (ratSerreDGA p') hk hvanK hvanK1
  ext y; simp only [LinearMap.mem_ker, LinearMap.mem_range]
  have hp_iff : ratCohomologyMap p (k + 1) y = 0 ↔ eBas (eB y) ∈ LinearMap.ker ((ratSerreDGA p').baseEdge (k + 1)) := by
    rw [LinearMap.mem_ker]
    have h1 : eN ((ratSerreDGA p').baseEdge (k + 1) (eBas (eB y))) = eE (ratCohomologyMap p (k + 1) y) :=
      (ratBaseEdge_comp_serreBaseEdge p' (k + 1) (eB y)).trans (Submodule.Quotient.induction_on _ y fun _ => rfl)
    rw [← eE.map_eq_zero_iff, ← h1]
    exact eN.map_eq_zero_iff (x := ((ratSerreDGA p').baseEdge (k + 1) (eBas (eB y)) : RatNormCohomology _ (k + 1)))
  rw [hp_iff, hdga, LinearMap.mem_range]; constructor
  · rintro ⟨z, hz⟩; refine ⟨eFiso.symm (eFib z), eB.injective (eBas.injective ?_)⟩
    change eBas (eB (eB.symm (eBas.symm (dgaTransgression (ratSerreDGA p') hk hvanK hvanK1 (eFib.symm (eFiso (eFiso.symm (eFib z)))))))) = _
    simp only [LinearEquiv.apply_symm_apply, LinearEquiv.symm_apply_apply]; exact hz
  · rintro ⟨x, rfl⟩; refine ⟨eFib.symm (eFiso x), ?_⟩
    change dgaTransgression (ratSerreDGA p') hk hvanK hvanK1 (eFib.symm (eFiso x)) =
      eBas (eB (eB.symm (eBas.symm (dgaTransgression (ratSerreDGA p') hk hvanK hvanK1 (eFib.symm (eFiso x))))))
    simp only [LinearEquiv.apply_symm_apply]

end Exactness

/-- **Naturality of `ratSerreTransgression`** along any commuting square of Kan fibrations. -/
theorem ratSerreTransgression_natural {E₁ B₁ E₂ B₂ : SSet.{0}} [KanComplex B₁] [KanComplex B₂]
    {p₁ : E₁ ⟶ B₁} {p₂ : E₂ ⟶ B₂} [HomotopicalAlgebra.Fibration p₁] [HomotopicalAlgebra.Fibration p₂]
    (fE : E₁ ⟶ E₂) (fB : B₁ ⟶ B₂) (hcomm : fE ≫ p₂ = p₁ ≫ fB)
    {b₁ : B₁ _⦋0⦌} {b₂ : B₂ _⦋0⦌} (hb : fB.app (op ⦋0⦌) b₁ = b₂)
    (fF : (fiberSubcomplex p₁ b₁ : SSet.{0}) ⟶ (fiberSubcomplex p₂ b₂ : SSet.{0}))
    (hfF : fF ≫ (fiberSubcomplex p₂ b₂).ι = (fiberSubcomplex p₁ b₁).ι ≫ fE)
    {m n : ℕ} (hm : 2 ≤ m)
    (hB₁ : ∀ j < m, Subsingleton (kanPi B₁ b₁ j)) (hB₂ : ∀ j < m, Subsingleton (kanPi B₂ b₂ j))
    (f₀₁ : (kanFiber p₁ b₁ : SSet.{0}) _⦋0⦌) (hF0₁ : Subsingleton (kanPi (kanFiber p₁ b₁) f₀₁ 0))
    (f₀₂ : (kanFiber p₂ b₂ : SSet.{0}) _⦋0⦌) (hF0₂ : Subsingleton (kanPi (kanFiber p₂ b₂) f₀₂ 0))
    (hF₁ : ∀ q, 0 < q → q < n → Subsingleton (RatCohomology (kanFiber p₁ b₁ : SSet.{0}) q))
    (hF₂ : ∀ q, 0 < q → q < n → Subsingleton (RatCohomology (kanFiber p₂ b₂ : SSet.{0}) q))
    {k : ℕ} (hk : 1 ≤ k) (hkn : k + 1 < m + n) (x : RatCohomology (fiberSubcomplex p₂ b₂ : SSet.{0}) k) :
    ratSerreTransgression p₁ b₁ hm hB₁ f₀₁ hF0₁ hF₁ hk hkn (ratCohomologyMap fF k x) =
      ratCohomologyMap fB (k + 1) (ratSerreTransgression p₂ b₂ hm hB₂ f₀₂ hF0₂ hF₂ hk hkn x) := by
  let p₁' := eilenbergPullbackProj p₁ b₁ m; let p₂' := eilenbergPullbackProj p₂ b₂ m
  let fB' : (eilenbergSub B₁ b₁ m : SSet.{0}) ⟶ (eilenbergSub B₂ b₂ m : SSet.{0}) :=
    Subcomplex.lift ((eilenbergSub B₁ b₁ m).ι ≫ fB) (by
      rintro ⟨⟨d⟩⟩ _ ⟨σ, rfl⟩; intro j hj φ
      have h1 : B₂.map φ.op (fB.app (op ⦋d⦌) σ.1) = fB.app (op ⦋j⦌) (B₁.map φ.op σ.1) :=
        (ConcreteCategory.congr_hom (fB.naturality φ.op) σ.1).symm
      have h2 : fB.app (op ⦋j⦌) (constSimplex b₁ j) = constSimplex b₂ j := by
        rw [← hb]; exact ConcreteCategory.congr_hom (fB.naturality (⦋j⦌.const ⦋0⦌ 0).op) b₁
      change B₂.map φ.op (fB.app (op ⦋d⦌) σ.1) = constSimplex b₂ j
      rw [h1, σ.2 j hj φ, h2])
  let fE' : (eilenbergPullback p₁ b₁ m : SSet.{0}) ⟶ (eilenbergPullback p₂ b₂ m : SSet.{0}) :=
    Subcomplex.lift ((eilenbergPullback p₁ b₁ m).ι ≫ fE) (by
      rintro ⟨⟨d⟩⟩ _ ⟨σ, rfl⟩
      have h1 : p₂.app (op ⦋d⦌) (fE.app (op ⦋d⦌) σ.1) = fB.app (op ⦋d⦌) (p₁.app (op ⦋d⦌) σ.1) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hcomm (op ⦋d⦌)) σ.1
      change p₂.app (op ⦋d⦌) (fE.app (op ⦋d⦌) σ.1) ∈ (eilenbergSub B₂ b₂ m).obj (op ⦋d⦌)
      rw [h1]; exact (fB'.app (op ⦋d⦌) ⟨p₁.app (op ⦋d⦌) σ.1, σ.2⟩).2)
  have hcomm' : fE' ≫ p₂' = p₁' ≫ fB' := by
    dsimp only [p₁', p₂']
    rw [← cancel_mono (eilenbergSub B₂ b₂ m).ι, Category.assoc, eilenbergPullbackProj_comm, ← Category.assoc,
      Subcomplex.lift_ι, Category.assoc, hcomm, Category.assoc, Subcomplex.lift_ι, ← Category.assoc, ← Category.assoc, eilenbergPullbackProj_comm]
  have hfilt : ∀ r d (α : RatNormCochain (eilenbergPullback p₂ b₂ m : SSet.{0}) d),
      α ∈ ratBaseFilt p₂' r d → ratNormCochainMap fE' d α ∈ ratBaseFilt p₁' r d := fun r d α hα σ ⟨j, hj, φ, τ, hτ⟩ => by
    have h1 : p₂'.app (op ⦋d⦌) (fE'.app (op ⦋d⦌) σ) = fB'.app (op ⦋d⦌) (p₁'.app (op ⦋d⦌) σ) :=
      ConcreteCategory.congr_hom (NatTrans.congr_app hcomm' (op ⦋d⦌)) σ
    have h2 : fB'.app (op ⦋d⦌) ((eilenbergSub B₁ b₁ m : SSet.{0}).map φ.op τ) = (eilenbergSub B₂ b₂ m : SSet.{0}).map φ.op (fB'.app (op ⦋j⦌) τ) :=
      ConcreteCategory.congr_hom (fB'.naturality φ.op) τ
    exact hα (fE'.app (op ⦋d⦌) σ) ⟨j, hj, φ, fB'.app (op ⦋j⦌) τ, by rw [h1, hτ, h2]⟩
  have hmapZ : ∀ r p d (z : (ratSerreDGA p₂').Z r p d), ratNormCochainMap fE' d z.1 ∈ (ratSerreDGA p₁').Z r p d := fun r p d z => by
    let z' : RatNormCochain (eilenbergPullback p₂ b₂ m : SSet.{0}) d := z.1
    refine ⟨hfilt p d z' z.2.1, ?_⟩
    change ratNormCoboundary _ d (ratNormCochainMap fE' d z') ∈ ratBaseFilt p₁' (p + r) (d + 1)
    rw [← ratNormCochainMap_coboundary]; exact hfilt (p + r) (d + 1) _ z.2.2
  let mapPage : ∀ r p d, (ratSerreDGA p₂').Page r p d →ₗ[ℚ] (ratSerreDGA p₁').Page r p d := fun r p d =>
    Submodule.liftQ ((ratSerreDGA p₂').denomInZ r p d)
      ({ toFun := fun z => (ratSerreDGA p₁').pageMk r p d ⟨ratNormCochainMap fE' d z.1, hmapZ r p d z⟩
         map_add' := fun _ _ => by rw [← map_add]; congr 1
         map_smul' := fun c _ => by simp only [RingHom.id_apply]; rw [← map_smul]; congr 1 } :
        (ratSerreDGA p₂').Z r p d →ₗ[ℚ] (ratSerreDGA p₁').Page r p d)
      (fun z hz => by
        change (ratSerreDGA p₁').pageMk r p d _ = 0; rw [FilteredRatDGA.pageMk_eq_zero_iff]
        change z.1 ∈ (ratSerreDGA p₂').denom r p d at hz
        cases r with
        | zero => exact hfilt (p + 1) d z.1 hz
        | succ r' =>
          unfold FilteredRatDGA.denom at hz ⊢
          rcases Submodule.mem_sup.mp hz with ⟨u, hu, b, hb, hzu⟩
          let u' : RatNormCochain _ d := u; let b' : RatNormCochain _ d := b
          have hz_eq : (z.1 : RatNormCochain _ d) = u' + b' := hzu.symm
          have hZ : (ratNormCochainMap fE' d u' : (ratSerreDGA p₁').A d) ∈ (ratSerreDGA p₁').Z r' (p + 1) d := hmapZ r' (p + 1) d ⟨u, hu⟩
          have hB : (ratNormCochainMap fE' d b' : (ratSerreDGA p₁').A d) ∈ (ratSerreDGA p₁').B r' p d := by
            cases d with
            | zero =>
              have hb0 : b' = 0 := by
                change b ∈ (⊥ : Submodule ℚ ((ratSerreDGA p₂').A 0)) at hb
                exact (Submodule.mem_bot ℚ).mp hb
              rw [hb0, map_zero]; exact (FilteredRatDGA.B _ _ _ _).zero_mem
            | succ m' =>
              rcases hb with ⟨hbF, w, hw, hwb⟩; let w' : RatNormCochain _ m' := w
              have hb'' : b' = ratNormCoboundary _ m' w' := hwb.symm
              exact ⟨hb'' ▸ hfilt p (m' + 1) _ (hwb ▸ hbF), ratNormCochainMap fE' m' w', hfilt (p - r') m' w' hw, by
                rw [hb'']; exact (ratNormCochainMap_coboundary fE' m' w').symm⟩
          have hz_add : (ratNormCochainMap fE' d z.1 : (ratSerreDGA p₁').A d) =
              (ratNormCochainMap fE' d u' : (ratSerreDGA p₁').A d) + (ratNormCochainMap fE' d b' : (ratSerreDGA p₁').A d) := by
            rw [hz_eq, map_add]
          change (ratNormCochainMap fE' d z.1 : (ratSerreDGA p₁').A d) ∈ (ratSerreDGA p₁').Z r' (p + 1) d ⊔ (ratSerreDGA p₁').B r' p d
          rw [hz_add]; exact Submodule.add_mem_sup (M := (ratSerreDGA p₁').A d) hZ hB)
  let hvanK₁ := fun r q hr hq (_ : r + q = k) => ratE2_vanish_eilenbergPullback p₁ b₁ hm hF₁ r q hr hq (by omega)
  let hvanK1₁ := fun r q hr hq (_ : r + q = k + 1) => ratE2_vanish_eilenbergPullback p₁ b₁ hm hF₁ r q hr hq (by omega)
  let hvanK₂ := fun r q hr hq (_ : r + q = k) => ratE2_vanish_eilenbergPullback p₂ b₂ hm hF₂ r q hr hq (by omega)
  let hvanK1₂ := fun r q hr hq (_ : r + q = k + 1) => ratE2_vanish_eilenbergPullback p₂ b₂ hm hF₂ r q hr hq (by omega)
  let eF₂ := fiberPageEquiv (ratSerreDGA p₂') hk hvanK1₂; let eB₂ := basePageEquiv (ratSerreDGA p₂') hk hvanK₂
  let eF₁ := fiberPageEquiv (ratSerreDGA p₁') hk hvanK1₁; let eB₁ := basePageEquiv (ratSerreDGA p₁') hk hvanK₁
  let eFib₁ := ratEilenbergFiberEdgeEquiv p₁ b₁ hm k; let eFib₂ := ratEilenbergFiberEdgeEquiv p₂ b₂ hm k
  let eBas₁ := ratEilenbergBaseEdgeEquiv p₁ b₁ hm f₀₁ hF0₁ (k + 1); let eBas₂ := ratEilenbergBaseEdgeEquiv p₂ b₂ hm f₀₂ hF0₂ (k + 1)
  obtain ⟨α, hα⟩ := Quotient.exists_rep (eF₂.symm (eFib₂.symm (ratCohomologyEquivOfIso (eilenbergPullback_fiberIso p₂ b₂ m) k x)))
  change (ratSerreDGA p₂').pageMk (k + 1) 0 k α = _ at hα
  have hαF₁ : eF₁.symm (eFib₁.symm (ratCohomologyEquivOfIso (eilenbergPullback_fiberIso p₁ b₁ m) k (ratCohomologyMap fF k x))) =
      (ratSerreDGA p₁').pageMk (k + 1) 0 k ⟨ratNormCochainMap fE' k α.1, hmapZ (k + 1) 0 k α⟩ := by
    apply eF₁.injective; rw [LinearEquiv.apply_symm_apply, fiberPageEquiv_mk]; apply eFib₁.injective; rw [LinearEquiv.apply_symm_apply]
    have hα₂ : eFib₂ (eF₂ ((ratSerreDGA p₂').pageMk (k + 1) 0 k α)) = ratCohomologyEquivOfIso (eilenbergPullback_fiberIso p₂ b₂ m) k x := by
      rw [hα, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
    rw [fiberPageEquiv_mk] at hα₂
    have hfF' : (eilenbergPullback_fiberIso p₁ b₁ m).hom ≫ fF =
        ((eilenbergPullback_fiberIso p₁ b₁ m).hom ≫ fF ≫ (eilenbergPullback_fiberIso p₂ b₂ m).inv) ≫ (eilenbergPullback_fiberIso p₂ b₂ m).hom := by
      simp [Category.assoc]
    have hcompF : ratCohomologyMap (eilenbergPullback_fiberIso p₁ b₁ m).hom k (ratCohomologyMap fF k x) =
        ratCohomologyMap ((eilenbergPullback_fiberIso p₁ b₁ m).hom ≫ fF ≫ (eilenbergPullback_fiberIso p₂ b₂ m).inv) k
          (ratCohomologyEquivOfIso (eilenbergPullback_fiberIso p₂ b₂ m) k x) := by
      change (ratCohomologyMap (eilenbergPullback_fiberIso p₁ b₁ m).hom k ∘ₗ ratCohomologyMap fF k) x =
        (ratCohomologyMap ((eilenbergPullback_fiberIso p₁ b₁ m).hom ≫ fF ≫ (eilenbergPullback_fiberIso p₂ b₂ m).inv) k ∘ₗ
          ratCohomologyMap (eilenbergPullback_fiberIso p₂ b₂ m).hom k) x
      rw [← ratCohomologyMap_comp, ← ratCohomologyMap_comp, ← hfF']
    change ratCohomologyMap (eilenbergPullback_fiberIso p₁ b₁ m).hom k (ratCohomologyMap fF k x) = _
    rw [hcompF, ← hα₂]
    refine congrArg (ratCohomologyMk _ k) (Subtype.ext <| funext fun σ => ?_)
    have h1 : fE.app (op ⦋k⦌) σ.1.1 = (fF.app (op ⦋k⦌) ((eilenbergPullback_fiberIso p₁ b₁ m).hom.app (op ⦋k⦌) σ)).1 :=
      (ConcreteCategory.congr_hom (NatTrans.congr_app hfF (op ⦋k⦌)) ((eilenbergPullback_fiberIso p₁ b₁ m).hom.app (op ⦋k⦌) σ)).symm
    exact congrArg α.1.1 (Subtype.ext h1.symm)
  have htr_eq : eBas₁ (ratCohomologyMap fB' (k + 1) (eBas₂.symm (dgaTransgression (ratSerreDGA p₂') hk hvanK₂ hvanK1₂
        (eFib₂.symm (ratCohomologyEquivOfIso (eilenbergPullback_fiberIso p₂ b₂ m) k x))))) =
      dgaTransgression (ratSerreDGA p₁') hk hvanK₁ hvanK1₁ (eFib₁.symm (ratCohomologyEquivOfIso (eilenbergPullback_fiberIso p₁ b₁ m) k (ratCohomologyMap fF k x))) := by
    have hbase_nat : ∀ y, mapPage 2 (k + 1) (k + 1) (eBas₂ y) = eBas₁ (ratCohomologyMap fB' (k + 1) y) := fun y => by
      obtain ⟨w, rfl⟩ := (ratNormCohomologyEquiv _ (k + 1)).surjective y
      refine Submodule.Quotient.induction_on _ w fun η => ?_
      have h2 : eBas₂ (ratNormCohomologyEquiv _ (k + 1) (ratNormCohomologyMk _ (k + 1) η)) =
          (ratSerreDGA p₂').pageMk 2 (k + 1) (k + 1) ⟨ratNormCochainMap p₂' (k + 1) η.1, ratNormCochainMap_mem_baseFilt p₂' (k + 1) η.1, by
            change ratNormCoboundary _ (k + 1) (ratNormCochainMap p₂' (k + 1) η.1) ∈ ratBaseFilt p₂' ((k + 1) + 2) (k + 1 + 1)
            rw [← ratNormCochainMap_coboundary, show ratNormCoboundary _ (k + 1) η.1 = 0 from η.2, map_zero]; exact (ratBaseFilt _ _ _).zero_mem⟩ := by
        change ratSerreBaseEdgeMap p₂' (k + 1) _ = _; unfold ratSerreBaseEdgeMap; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]; rfl
      have h1 : eBas₁ (ratCohomologyMap fB' (k + 1) (ratNormCohomologyEquiv _ (k + 1) (ratNormCohomologyMk _ (k + 1) η))) =
          (ratSerreDGA p₁').pageMk 2 (k + 1) (k + 1) ⟨ratNormCochainMap p₁' (k + 1) (ratNormCochainMap fB' (k + 1) η.1),
            ratNormCochainMap_mem_baseFilt p₁' (k + 1) _, by
            change ratNormCoboundary _ (k + 1) _ ∈ ratBaseFilt p₁' ((k + 1) + 2) (k + 1 + 1)
            rw [← ratNormCochainMap_coboundary, ← ratNormCochainMap_coboundary, show ratNormCoboundary _ (k + 1) η.1 = 0 from η.2, map_zero, map_zero]
            exact (ratBaseFilt _ _ _).zero_mem⟩ := by
        have hm : ratCohomologyMap fB' (k + 1) (ratNormCohomologyEquiv _ (k + 1) (ratNormCohomologyMk _ (k + 1) η)) =
            ratNormCohomologyEquiv _ (k + 1) (ratNormCohomologyMk _ (k + 1) ⟨ratNormCochainMap fB' (k + 1) η.1, by
              change ratNormCoboundary _ (k + 1) _ = 0; rw [← ratNormCochainMap_coboundary, show ratNormCoboundary _ (k + 1) η.1 = 0 from η.2, map_zero]⟩) := rfl
        rw [hm]; change ratSerreBaseEdgeMap p₁' (k + 1) _ = _; unfold ratSerreBaseEdgeMap; simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]; rfl
      change mapPage 2 (k + 1) (k + 1) (eBas₂ (ratNormCohomologyEquiv _ (k + 1) (ratNormCohomologyMk _ (k + 1) η))) =
        eBas₁ (ratCohomologyMap fB' (k + 1) (ratNormCohomologyEquiv _ (k + 1) (ratNormCohomologyMk _ (k + 1) η)))
      rw [h2, h1]
      change (ratSerreDGA p₁').pageMk 2 (k + 1) (k + 1) _ = (ratSerreDGA p₁').pageMk 2 (k + 1) (k + 1) _
      congr 1; apply Subtype.ext; apply Subtype.ext; funext σ
      exact congrArg η.1.1 (ConcreteCategory.congr_hom (NatTrans.congr_app hcomm' (op ⦋k + 1⦌)) σ)
    rw [← hbase_nat, eBas₂.apply_symm_apply]
    change mapPage 2 (k + 1) (k + 1) (eB₂ ((ratSerreDGA p₂').pageCast (k + 1) (Nat.zero_add (k + 1)) rfl
      ((ratSerreDGA p₂').diff (k + 1) 0 k (eF₂.symm (eFib₂.symm _))))) =
      eB₁ ((ratSerreDGA p₁').pageCast (k + 1) (Nat.zero_add (k + 1)) rfl ((ratSerreDGA p₁').diff (k + 1) 0 k (eF₁.symm (eFib₁.symm _))))
    rw [← hα, hαF₁, (ratSerreDGA p₂').diff_mk, (ratSerreDGA p₂').pageCast_mk, basePageEquiv_mk,
      (ratSerreDGA p₁').diff_mk, (ratSerreDGA p₁').pageCast_mk, basePageEquiv_mk]
    change (ratSerreDGA p₁').pageMk 2 (k + 1) (k + 1) _ = (ratSerreDGA p₁').pageMk 2 (k + 1) (k + 1) _
    congr 1; apply Subtype.ext; exact ratNormCochainMap_coboundary fE' k α.1
  apply (eilenbergBase_ratCohomologyEquiv b₁ m hB₁ (k + 1)).injective
  have hcompB : eilenbergBase_ratCohomologyEquiv b₁ m hB₁ (k + 1) (ratCohomologyMap fB (k + 1)
      (ratSerreTransgression p₂ b₂ hm hB₂ f₀₂ hF0₂ hF₂ hk hkn x)) =
      ratCohomologyMap fB' (k + 1) (eilenbergBase_ratCohomologyEquiv b₂ m hB₂ (k + 1)
        (ratSerreTransgression p₂ b₂ hm hB₂ f₀₂ hF0₂ hF₂ hk hkn x)) := by
    change (ratCohomologyMap (eilenbergSub B₁ b₁ m).ι (k + 1) ∘ₗ ratCohomologyMap fB (k + 1)) _ =
      (ratCohomologyMap fB' (k + 1) ∘ₗ ratCohomologyMap (eilenbergSub B₂ b₂ m).ι (k + 1)) _
    rw [← ratCohomologyMap_comp, ← ratCohomologyMap_comp, Subcomplex.lift_ι]
  rw [hcompB]; change (eilenbergBase_ratCohomologyEquiv b₁ m hB₁ (k + 1)) ((eilenbergBase_ratCohomologyEquiv b₁ m hB₁ (k + 1)).symm _) =
    ratCohomologyMap fB' (k + 1) ((eilenbergBase_ratCohomologyEquiv b₂ m hB₂ (k + 1)) ((eilenbergBase_ratCohomologyEquiv b₂ m hB₂ (k + 1)).symm _))
  rw [LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
  apply eBas₁.injective
  change eBas₁ (eBas₁.symm _) = eBas₁ (ratCohomologyMap fB' (k + 1) (eBas₂.symm _))
  rw [eBas₁.apply_symm_apply]; exact htr_eq.symm

/-- **Rational Acyclic-Fiber Isomorphism:** if `B` is simply connected and `F = kanFiber p b₀` is
connected with `H^q(F; ℚ) = 0` for all `q > 0`, then `p^* : H^k(B; ℚ) →ₗ[ℚ] H^k(E; ℚ)` is
bijective for every `k ≥ 1`. -/
theorem ratCohomology_iso_of_fiber_acyclic {E B : SSet.{0}} [KanComplex B] (p : E ⟶ B)
    [HomotopicalAlgebra.Fibration p] (b₀ : B _⦋0⦌) (hB : ∀ j < 2, Subsingleton (kanPi B b₀ j))
    (f₀ : (kanFiber p b₀ : SSet.{0}) _⦋0⦌) (hF0 : Subsingleton (kanPi (kanFiber p b₀) f₀ 0))
    (hF : ∀ q, 0 < q → Subsingleton (RatCohomology (kanFiber p b₀ : SSet.{0}) q))
    {k : ℕ} (hk : 1 ≤ k) : Function.Bijective (ratCohomologyMap p k) := by
  have hsurj : Function.Surjective (ratCohomologyMap p k) := fun x => by
    have hx : x ∈ LinearMap.ker (ratCohomologyMap (fiberSubcomplex p b₀).ι k) := by rw [LinearMap.mem_ker]; exact (hF k hk).elim _ 0
    rw [← ratSerre_exact_at_total p b₀ le_rfl hB f₀ hF0 (fun q hq _ => hF q hq) hk (n := k) (by omega)] at hx; exact hx
  refine ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun y hy => ?_), hsurj⟩
  cases k with
  | zero => omega
  | succ k' =>
    cases k' with
    | zero =>
      exact ((ratCohomologyEquivSimp B 1).toEquiv.subsingleton_congr.mpr
        (hurewicz_cohomology_vanish ℚ b₀ (by omega) (by omega) hB)).elim y 0
    | succ k'' =>
      rw [ratSerre_exact_at_base p b₀ le_rfl hB f₀ hF0 (fun q hq _ => hF q hq) (k := k'' + 1) (by omega) (n := k'' + 2) (by omega)] at hy
      rcases hy with ⟨x, rfl⟩
      have hx0 : x = 0 := (hF (k'' + 1) (by omega)).elim x 0
      rw [hx0, map_zero]; exact Submodule.zero_mem _

/-- If `B` is simply connected and rationally acyclic (`H^q(B; ℚ) = 0` for all `q > 0`), then
`Ω_R(B, b₀)` is also rationally acyclic. -/
theorem kanLoopSpaceR_ratCohomology_vanish_of_acyclic {B : SSet.{0}} [KanComplex B] (b₀ : B _⦋0⦌)
    (hB : ∀ j < 2, Subsingleton (kanPi B b₀ j)) (hBcoh : ∀ q > 0, Subsingleton (RatCohomology B q)) :
    ∀ q > 0, Subsingleton (RatCohomology (kanLoopSpaceR B b₀) q) := by
  have hL0 : Subsingleton (kanPi (kanLoopSpaceR B b₀) (kanLoopRBase B b₀) 0) := kanLoopSpaceR_connected b₀ (hB 1 (by omega))
  intro q; induction q using Nat.strongRecOn with
  | ind q ih =>
    intro hq
    have hP0 : Subsingleton (RatCohomology (kanPathSpaceR B b₀) q) :=
      (ratCohomologyEquivSimp _ q).toEquiv.subsingleton_congr.mpr
        (hurewicz_cohomology_vanish ℚ (kanPathRBase B b₀) hq (Nat.lt_succ_self q) (fun j _ => kanPathSpaceR_pi_subsingleton B b₀ j))
    let τ := ratSerreTransgression (kanPathProjR B b₀) b₀ le_rfl hB (kanLoopRBase B b₀) hL0 (fun r hr hrq => ih r hrq hr) hq (n := q) (by omega)
    have hex := ratSerre_exact_at_fiber (kanPathProjR B b₀) b₀ le_rfl hB (kanLoopRBase B b₀) hL0 (fun r hr hrq => ih r hrq hr) hq (n := q) (by omega)
    have h0 : ∀ u : RatCohomology (fiberSubcomplex (kanPathProjR B b₀) b₀ : SSet.{0}) q, u = 0 := fun u => by
      have hu : u ∈ LinearMap.ker τ := by rw [LinearMap.mem_ker]; exact (hBcoh (q + 1) (by omega)).elim _ 0
      rw [← hex] at hu; rcases hu with ⟨w, rfl⟩; rw [hP0.elim w 0, map_zero]
    exact ⟨fun a b => (h0 a).trans (h0 b).symm⟩

/-- **Rational cohomology vanishing of `kanHofibR f y₀` in the Serre range:** if `X, Y` are
`(k - 1)`-connected (`k ≥ 2`) and `f^* : H^d(Y; ℚ) →ₗ[ℚ] H^d(X; ℚ)` is surjective for `2 ≤ d ≤ N`
and injective for `2 ≤ d ≤ N + 1` (with `N + 1 < 2 * k - 1`), then `H^d(kanHofibR f y₀; ℚ) = 0`
for all `1 ≤ d ≤ N`. -/
theorem kanHofibR_ratCohomology_vanish_of_cohomologyMap_bijective {X Y : SSet.{0}} [KanComplex X] [KanComplex Y]
    (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌} (hfx : f.app (op ⦋0⦌) x₀ = y₀)
    {k N : ℕ} (hk : 2 ≤ k) (hX : ∀ j < k, Subsingleton (kanPi X x₀ j))
    (hY : ∀ j < k, Subsingleton (kanPi Y y₀ j)) (hN : N + 1 < 2 * k - 1)
    (hsurj : ∀ d, 2 ≤ d → d ≤ N → Function.Surjective (ratCohomologyMap f d))
    (hinj : ∀ d, 2 ≤ d → d ≤ N + 1 → Function.Injective (ratCohomologyMap f d)) :
    ∀ d, 1 ≤ d → d ≤ N → Subsingleton (RatCohomology (kanHofibR f y₀) d) := by
  have hLpi : ∀ j < k - 1, Subsingleton (kanPi (kanLoopSpaceR Y y₀) (kanLoopRBase Y y₀) j) := fun j hj => by
    cases j with
    | zero => exact kanLoopSpaceR_connected y₀ (hY 1 (by omega))
    | succ j' => exact (kanLoopRPiMulEquiv Y y₀ j').toEquiv.subsingleton_congr.mpr (hY (j' + 2) (by omega))
  have hL0 := hLpi 0 (by omega)
  have hLcoh : ∀ q, 0 < q → q < k - 1 → Subsingleton (RatCohomology (kanLoopSpaceR Y y₀) q) := fun q hq0 hqk =>
    (ratCohomologyEquivSimp _ q).toEquiv.subsingleton_congr.mpr (hurewicz_cohomology_vanish ℚ (kanLoopRBase Y y₀) hq0 hqk hLpi)
  let pP := kanPathProjR Y y₀; let pH := kanHofibRProj f y₀; let iso := kanLoopRIsoHofibRFiber f hfx
  have : HomotopicalAlgebra.Fibration (kanHofibRProj f y₀) := fibration_kanHofibRProj f y₀
  have : HomotopicalAlgebra.Fibration pH := fibration_kanHofibRProj f y₀
  let f₀H : (kanFiber pH x₀ : SSet.{0}) _⦋0⦌ := iso.hom.app (op ⦋0⦌) (kanLoopRBase Y y₀)
  have hFH0 : Subsingleton (kanPi (kanFiber pH x₀) f₀H 0) :=
    kanPi_subsingleton_of_iso iso.symm (ConcreteCategory.congr_hom (NatTrans.congr_app iso.hom_inv_id (op ⦋0⦌)) _) hL0
  have hFH : ∀ q, 0 < q → q < k - 1 → Subsingleton (RatCohomology (kanFiber pH x₀ : SSet.{0}) q) := fun q hq0 hqk =>
    (ratCohomologyEquivOfIso iso q).toEquiv.subsingleton_congr.mpr (hLcoh q hq0 hqk)
  have hPcoh : ∀ q, 0 < q → Subsingleton (RatCohomology (kanPathSpaceR Y y₀) q) := fun q hq =>
    (ratCohomologyEquivSimp _ q).toEquiv.subsingleton_congr.mpr
      (hurewicz_cohomology_vanish ℚ (kanPathRBase Y y₀) hq (Nat.lt_succ_self q) (fun j _ => kanPathSpaceR_pi_subsingleton Y y₀ j))
  have hτ_nat : ∀ (d : ℕ) (hd1 : 1 ≤ d) (hdN : d ≤ N),
      let τP := ratSerreTransgression pP y₀ hk hY (kanLoopRBase Y y₀) hL0 hLcoh hd1 (by omega)
      let τH := ratSerreTransgression pH x₀ hk hX f₀H hFH0 hFH hd1 (by omega)
      Function.Bijective τP ∧ ∀ u, τH (ratCohomologyMap iso.inv d u) = ratCohomologyMap f (d + 1) (τP u) := fun d hd1 hdN => by
    let τP := ratSerreTransgression pP y₀ hk hY (kanLoopRBase Y y₀) hL0 hLcoh hd1 (by omega)
    let τH := ratSerreTransgression pH x₀ hk hX f₀H hFH0 hFH hd1 (by omega)
    refine ⟨⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun u hu => by
        rw [← ratSerre_exact_at_fiber pP y₀ hk hY (kanLoopRBase Y y₀) hL0 hLcoh hd1 (by omega)] at hu
        rcases hu with ⟨w, rfl⟩; rw [(hPcoh d hd1).elim w 0, map_zero]; exact Submodule.zero_mem _),
      fun y => by
        have hy : y ∈ LinearMap.ker (ratCohomologyMap pP (d + 1)) := by rw [LinearMap.mem_ker]; exact (hPcoh (d + 1) (by omega)).elim _ 0
        rw [ratSerre_exact_at_base pP y₀ hk hY (kanLoopRBase Y y₀) hL0 hLcoh hd1 (by omega)] at hy; exact hy⟩,
      fun u => @ratSerreTransgression_natural _ _ _ _ _ _ pH pP (fibration_kanHofibRProj f y₀) inferInstance
        (ssetPullbackSnd f pP) f (by ext q z; exact z.2.symm) _ _ hfx iso.inv rfl _ _ hk hX hY f₀H hFH0 (kanLoopRBase Y y₀) hL0 hFH hLcoh d hd1 (by omega) u⟩
  intro d hd1 hdN
  let τH := ratSerreTransgression pH x₀ hk hX f₀H hFH0 hFH hd1 (by omega)
  have hτH_inj : Function.Injective τH := by
    obtain ⟨hτP_bij, hnat⟩ := hτ_nat d hd1 hdN; intro a b hab
    let eI := ratCohomologyEquivOfIso iso d
    have h1 := hnat (eI a); have h2 := hnat (eI b)
    rw [show ratCohomologyMap iso.inv d (eI a) = a from eI.symm_apply_apply a] at h1
    rw [show ratCohomologyMap iso.inv d (eI b) = b from eI.symm_apply_apply b] at h2
    exact eI.injective (hτP_bij.1 (hinj (d + 1) (by omega) (by omega) (h1.symm.trans (hab.trans h2))))
  have hpH_surj : Function.Surjective (ratCohomologyMap pH d) := fun w => by
    have hw : w ∈ LinearMap.ker (ratCohomologyMap (fiberSubcomplex pH x₀).ι d) := by
      rw [LinearMap.mem_ker]; apply hτH_inj; rw [map_zero]
      have hmem : ratCohomologyMap (fiberSubcomplex pH x₀).ι d w ∈ LinearMap.range (ratCohomologyMap (fiberSubcomplex pH x₀).ι d) := ⟨w, rfl⟩
      rw [ratSerre_exact_at_fiber pH x₀ hk hX f₀H hFH0 hFH hd1 (by omega)] at hmem; exact hmem
    rw [← ratSerre_exact_at_total pH x₀ hk hX f₀H hFH0 hFH hd1 (by omega)] at hw; exact hw
  have hpH_zero : ∀ y, ratCohomologyMap pH d y = 0 := fun y => by
    cases d with
    | zero => omega
    | succ d' =>
      cases d' with
      | zero =>
        have hX1 : Subsingleton (RatCohomology X 1) := (ratCohomologyEquivSimp X 1).toEquiv.subsingleton_congr.mpr (hurewicz_cohomology_vanish ℚ x₀ (by omega) (by omega) hX)
        rw [hX1.elim y 0, map_zero]
      | succ d'' =>
        obtain ⟨hτP_bij, hnat⟩ := hτ_nat (d'' + 1) (by omega) (by omega)
        obtain ⟨z, hz⟩ := hsurj (d'' + 2) (by omega) hdN y; obtain ⟨u, hu⟩ := hτP_bij.2 z
        have hy : y ∈ LinearMap.range (ratSerreTransgression pH x₀ hk hX f₀H hFH0 hFH (k := d'' + 1) (by omega) (by omega)) :=
          ⟨ratCohomologyMap iso.inv (d'' + 1) u, by rw [hnat u, hu, hz]⟩
        rw [← ratSerre_exact_at_base pH x₀ hk hX f₀H hFH0 hFH (k := d'' + 1) (by omega) (by omega)] at hy; exact hy
  refine ⟨fun a b => ?_⟩
  obtain ⟨y₁, rfl⟩ := hpH_surj a; obtain ⟨y₂, rfl⟩ := hpH_surj b; rw [hpH_zero y₁, hpH_zero y₂]

/-- Non-vacuous sanity check: `ratCohomology_iso_of_fiber_acyclic` gives an isomorphism
`H^k(K(ℤ, 2); ℚ) ≃ₗ[ℚ] H^k(K(ℤ, 2) ⊗ Δ[0]; ℚ)` for all `k ≥ 1`. -/
theorem rationalSerreExact_sanity (k : ℕ) (hk : 1 ≤ k) :
    Function.Bijective (ratCohomologyMap (fst (simplicialEM ℤ 2) (Δ[0] : SSet.{0})) k) := by
  let B := simplicialEM ℤ 2; let b₀ := simplicialEMBase ℤ 2
  let d₀ : (Δ[0] : SSet.{0}) _⦋0⦌ := stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)
  have hsub0 : ∀ (r : ℕ) (x y : (Δ[0] : SSet.{0}) _⦋r⦌), x = y := fun _ x y => stdSimplex.objEquiv.injective (by
    ext a; exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((stdSimplex.objEquiv x).toOrderHom a).2)).trans
      (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ ((stdSimplex.objEquiv y).toOrderHom a).2)).symm)
  have : HomotopicalAlgebra.Fibration (fst B (Δ[0] : SSet.{0})) := by
    rw [modelCategoryQuillen.fibration_iff]; rintro _ _ _ h
    simp only [modelCategoryQuillen.J, MorphismProperty.iSup_iff] at h; obtain ⟨r, ⟨i⟩⟩ := h
    refine ⟨fun {u v} huv => ⟨⟨⟨lift v (SSet.const d₀), CartesianMonoidalCategory.hom_ext _ _ (by rw [Category.assoc, lift_fst]; exact huv.w.symm) (by ext), by simp⟩⟩⟩⟩
  have hB : ∀ j < 2, Subsingleton (kanPi B b₀ j) := fun _ hj => kanPi_simplicialEM_ne ℤ (by omega)
  let f₀ : (kanFiber (fst B (Δ[0] : SSet.{0})) b₀ : SSet.{0}) _⦋0⦌ := ⟨(b₀, d₀), (Subcomplex.mem_ofSimplex_obj_iff b₀ _).mpr ⟨𝟙 ⦋0⦌, rfl⟩⟩
  have hFsub : ∀ (r : ℕ) (x y : (kanFiber (fst B (Δ[0] : SSet.{0})) b₀ : SSet.{0}) _⦋r⦌), x = y := fun _ x y => by
    apply Subtype.ext; refine Prod.ext ?_ (hsub0 _ _ _)
    rcases (Subcomplex.mem_ofSimplex_obj_iff b₀ _).mp x.2 with ⟨φx, hφx⟩
    rcases (Subcomplex.mem_ofSimplex_obj_iff b₀ _).mp y.2 with ⟨φy, hφy⟩
    have hφ : φx = φy := by ext a; exact (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (φx.toOrderHom a).2)).trans (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (φy.toOrderHom a).2)).symm
    change (fst B (Δ[0] : SSet.{0})).app _ x.1 = (fst B (Δ[0] : SSet.{0})).app _ y.1; rw [← hφx, ← hφy, hφ]
  have hFpi : ∀ j, Subsingleton (kanPi (kanFiber (fst B (Δ[0] : SSet.{0})) b₀) f₀ j) := fun j => ⟨fun a b => by
    dsimp only [kanPi] at a b; obtain ⟨s, rfl⟩ := Quot.exists_rep a; obtain ⟨t, rfl⟩ := Quot.exists_rep b
    congr 1; apply RelativeMorphism.ext; ext q x; exact hFsub _ _ _⟩
  exact ratCohomology_iso_of_fiber_acyclic (fst B (Δ[0] : SSet.{0})) b₀ hB f₀ (hFpi 0)
    (fun q hq => (ratCohomologyEquivSimp _ q).toEquiv.subsingleton_congr.mpr (hurewicz_cohomology_vanish ℚ f₀ hq (Nat.lt_succ_self q) fun j _ => hFpi j)) hk

end SymmetryPhysics.Topology.GeometricBordism.RationalSerreExact
