/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.Mod2WhiteheadTwoTorsion
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.KanSpectrumGenEM

/-!
# Right Loop Cohomology Suspension, Mittag–Leffler Exactness, and Shift Spectra

Core infrastructure for the stable mod-2 cohomology long exact sequence of `KanSpectrum` fiber
sequences:
1. Right loop cohomology suspension (`reducedToMod2`, `loopCohomologyMapR`,
   `loopCohomologyMapR_isTransgression`, `loopCohomologyMapR_bijective`,
   `loopCohomologyMapR_comm_step`).
2. Projective-limit exactness (`extendTail`, `compat_eq_of_ge`, `invLimit_exact_of_finite`,
   `finite_of_zmod2_exact`) and the `AHom` builder (`aHomOfActSq`).
3. Shift spectrum (`shiftSpectrum`, `shiftSpectrumMap`), linear connectivity
   (`HasLinearConnectivity`, `hasLinearConnectivity_shift_hofib`), and the suspension `AHom`
   (`suspendToShiftHom`, `suspendToShiftHom_bijective_of_pos`).
-/

noncomputable section

open CategoryTheory Opposite Simplicial HomotopicalAlgebra SSet
open scoped SSet.modelCategoryQuillen BigOperators Classical
open SymmetryPhysics.Topology.GeometricBordism KanHomotopy SimplicialHurewicz SimplicialEM
  SimplicialEMLoop KanLoop KanLoopPi Mod2CapProduct NormalizedCochains SteenrodCupI TransgressionSS
  KanSpectrumHofib KanSpectra KanSpectrumGenEM ReducedSSetCohomology SpectrumCohomology
  SerreE2Edge SerreExact Mod2Whitehead

namespace SymmetryPhysics.Topology.GeometricBordism.KanSpectrumCohomologyLES

/-! ### 1. Right Loop Cohomology Suspension and Transgression Identification -/

section RightLoopSuspension

/-- Canonical map `H̃^m(X, x₀; 𝔽₂) →ₗ H^m(X; 𝔽₂)` into `Mod2CapProduct.Cohomology`. -/
def reducedToMod2 (X : SSet.{0}) (x₀ : X _⦋0⦌) (m : ℕ) :
    ReducedCohomology X x₀ m →ₗ[ZMod 2] Mod2CapProduct.Cohomology X m :=
  (ssetCohomologyEquiv X m).symm.toLinearMap.comp (reducedToAbs X x₀ m)

lemma reducedToMod2_injective (X : SSet.{0}) (x₀ : X _⦋0⦌) (m : ℕ) :
    Function.Injective (reducedToMod2 X x₀ m) :=
  (ssetCohomologyEquiv X m).symm.injective.comp (reducedToAbs_injective X x₀ m)

lemma reducedToMod2_bijective_of_pos (X : SSet.{0}) (x₀ : X _⦋0⦌) {m : ℕ} (hm : 1 ≤ m) :
    Function.Bijective (reducedToMod2 X x₀ m) := by
  refine ⟨reducedToMod2_injective X x₀ m, fun u => ?_⟩
  obtain ⟨c, hc⟩ := (normCohomologyEquiv X m).surjective u
  refine Quotient.inductionOn' c (fun α hα => ?_) hc
  have hcoc : α.1.1 ∈ SimplicialOrderFaces.Cocycle (ofSSet X) m := by
    change SimplicialOrderFaces.coboundary (ssetToFaceComplex X) m α.1.1 = 0
    rw [coboundary_sset_eq]; exact congrArg Subtype.val α.2
  refine ⟨reducedCohomologyMk X x₀ m ⟨α.1.1, α.1.2 _ ⟨0, by omega, toZero ⦋m⦌, x₀, rfl⟩, hcoc⟩, ?_⟩
  change (ssetCohomologyEquiv X m).symm (reducedToAbs X x₀ m _) = u; rw [reducedToAbs_mk]; exact hα

lemma reducedToMod2_natural {X Y : SSet.{0}} (f : X ⟶ Y) {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    (hf : f.app (op ⦋0⦌) x₀ = y₀) (m : ℕ) (x : ReducedCohomology Y y₀ m) :
    reducedToMod2 X x₀ m (reducedCohomologyMap f hf m x) = Mod2CapProduct.cohomologyMap f m (reducedToMod2 Y y₀ m x) :=
  Submodule.Quotient.induction_on _ x fun _ => rfl

lemma reducedToMod2_sq (X : SSet.{0}) (x₀ : X _⦋0⦌) (m k : ℕ) (x : ReducedCohomology X x₀ m) :
    reducedToMod2 X x₀ (m + k) (reducedSq X x₀ m k x) = ssetSq X m k (reducedToMod2 X x₀ m x) := by
  unfold reducedToMod2 ssetSq; simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, LinearEquiv.apply_symm_apply]; rw [reducedToAbs_reducedSq]

lemma reducedToMod2_gradCast (X : SSet.{0}) (x₀ : X _⦋0⦌) {m₁ m₂ : ℕ} (h : m₁ = m₂) (x : ReducedCohomology X x₀ m₁) :
    reducedToMod2 X x₀ m₂ (gradCast (M := ReducedCohomology X x₀) h x) = TransgressionSS.cohomologyCast X h (reducedToMod2 X x₀ m₁ x) := by subst h; rfl

/-- Cochain-level right loop suspension `C̃^{m+1}(Y, y₀) →ₗ C̃^m(Ω_R Y, *)`. -/
def loopCochainR (Y : SSet.{0}) (y₀ : Y _⦋0⦌) (m : ℕ) :
    ReducedCochain Y y₀ (m + 1) →ₗ[ZMod 2] ReducedCochain (kanLoopSpaceR Y y₀) (kanLoopRBase Y y₀) m where
  toFun α := ⟨fun σ => α.1 σ.1.1, by
    change α.1 (Y.map (shiftMapR (toZero ⦋m⦌)).op (KanLoop.constSimplex Y y₀ ⦋1⦌)) = 0
    rw [constSimplex_map]; exact α.2⟩
  map_add' _ _ := rfl; map_smul' _ _ := rfl

lemma loopCochainR_coboundary (Y : SSet.{0}) (y₀ : Y _⦋0⦌) (m : ℕ) (α : ReducedCochain Y y₀ (m + 1)) :
    SimplicialOrderFaces.coboundary (ofSSet (kanLoopSpaceR Y y₀)) m (loopCochainR Y y₀ m α).1 =
      (loopCochainR Y y₀ (m + 1) ⟨SimplicialOrderFaces.coboundary (ofSSet Y) (m + 1) α.1,
        coboundary_mem_reduced α.2⟩).1 := by
  funext τ
  change (∑ j : Fin (m + 2), α.1 (Y.map (shiftMapR (SimplexCategory.δ j)).op τ.1.1)) =
    ∑ r : Fin (m + 3), α.1 (Y.δ r τ.1.1)
  conv_rhs => rw [Fin.sum_univ_castSucc]
  have hτ : faceLast τ.1.1 = KanLoop.constSimplex Y y₀ ⦋m + 1⦌ :=
    (kanFiber_mem_iff (kanPathProjR Y y₀) y₀ _).mp τ.2
  rw [show α.1 (Y.δ (Fin.last (m + 2)) τ.1.1) = 0 from by change α.1 (faceLast τ.1.1) = 0; rw [hτ]; exact α.2, add_zero]
  exact Finset.sum_congr rfl fun j _ => by rw [shiftMapR_δ]; rfl

private def loopCocycleR (Y : SSet.{0}) (y₀ : Y _⦋0⦌) (m : ℕ) :
    ReducedCocycle Y y₀ (m + 1) →ₗ[ZMod 2] ReducedCocycle (kanLoopSpaceR Y y₀) (kanLoopRBase Y y₀) m where
  toFun α := ⟨(loopCochainR Y y₀ m ⟨α.1, α.2.1⟩).1, (loopCochainR Y y₀ m ⟨α.1, α.2.1⟩).2, by
    change SimplicialOrderFaces.coboundary (ofSSet (kanLoopSpaceR Y y₀)) m _ = 0
    rw [loopCochainR_coboundary]; funext τ
    exact congrFun (show SimplicialOrderFaces.coboundary (ofSSet Y) (m + 1) α.1 = 0 from α.2.2) τ.1.1⟩
  map_add' _ _ := Subtype.ext rfl; map_smul' _ _ := Subtype.ext rfl

/-- Right loop cohomology suspension `H̃^{m+1}(Y, y₀; 𝔽₂) →ₗ H̃^m(Ω_R Y, *; 𝔽₂)`. -/
def loopCohomologyMapR (Y : SSet.{0}) (y₀ : Y _⦋0⦌) (m : ℕ) :
    ReducedCohomology Y y₀ (m + 1) →ₗ[ZMod 2] ReducedCohomology (kanLoopSpaceR Y y₀) (kanLoopRBase Y y₀) m :=
  Submodule.liftQ (ReducedCoboundaryInCocycle Y y₀ (m + 1))
    ((reducedCohomologyMk (kanLoopSpaceR Y y₀) (kanLoopRBase Y y₀) m).comp (loopCocycleR Y y₀ m)) fun α hα => by
      rw [LinearMap.mem_ker]; rw [ReducedCoboundaryInCocycle, LinearMap.mem_range] at hα
      rcases hα with ⟨β, hβ⟩; change reducedCohomologyMk _ _ m _ = 0
      rw [reducedCohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      cases m with
      | zero =>
        rw [ReducedCoboundaryInCocycle, Submodule.mem_bot]; apply Subtype.ext; funext τ; change α.1 τ.1.1 = 0
        have hβτ : ∑ i : Fin 2, β.1 (Y.δ i τ.1.1) = α.1 τ.1.1 := congrFun (congrArg Subtype.val hβ) τ.1.1
        rw [Fin.sum_univ_two] at hβτ; rw [← hβτ]
        have hd0 : Y.δ 0 τ.1.1 = KanLoop.constSimplex Y y₀ ⦋0⦌ := by
          have h0 : fromLast ⦋0⦌ = SimplexCategory.δ (0 : Fin 2) := by ext a; fin_cases a; rfl
          have hv := τ.1.2; rw [vertexLast, h0] at hv; exact hv.trans (constSimplex_zero Y y₀).symm
        have hd1 : Y.δ 1 τ.1.1 = KanLoop.constSimplex Y y₀ ⦋0⦌ :=
          (kanFiber_mem_iff (kanPathProjR Y y₀) y₀ _).mp τ.2
        rw [hd0, hd1, β.2, add_zero]
      | succ m' =>
        rw [ReducedCoboundaryInCocycle, LinearMap.mem_range]; refine ⟨loopCochainR Y y₀ m' β, Subtype.ext ?_⟩
        change SimplicialOrderFaces.coboundary (ofSSet (kanLoopSpaceR Y y₀)) m' _ = _
        rw [loopCochainR_coboundary]; funext τ; exact congrFun (congrArg Subtype.val hβ) τ.1.1

/-- Cochain-level transgression: `loopCohomologyMapR Y y₀ m x` transgresses to `x` along `P_R Y ⟶ Y`. -/
theorem loopCohomologyMapR_isTransgression (Y : SSet.{0}) (y₀ : Y _⦋0⦌) (m : ℕ)
    (x : ReducedCohomology Y y₀ (m + 1)) :
    IsTransgression (kanPathProjR Y y₀) y₀ m
      (reducedToMod2 (kanLoopSpaceR Y y₀) (kanLoopRBase Y y₀) m (loopCohomologyMapR Y y₀ m x))
      (reducedToMod2 Y y₀ (m + 1) x) := by
  refine Submodule.Quotient.induction_on _ x fun α => ?_; unfold IsTransgression
  have hα_coc : α.1 ∈ Mod2CapProduct.cocycles Y (m + 1) := by
    change Mod2CapProduct.coboundary Y (m + 1) α.1 = 0; rw [← coboundary_sset_eq]; exact α.2.2
  have hα_rel : α.1 ∈ relCochains Y (basepointSubcomplex Y y₀) (m + 1) := funext fun σ => by
    change α.1 σ.1 = 0; rw [congrArg Subtype.val (basepointSubcomplex_eq_simplex Y y₀ (m + 1) σ)]; exact α.2.1
  have hsymm : (relToAbsBasepointEquiv Y y₀ m).symm (reducedToMod2 Y y₀ (m + 1) (Submodule.Quotient.mk α)) =
      relCohomologyMk Y (basepointSubcomplex Y y₀) (m + 1) ⟨α.1, hα_rel, hα_coc⟩ :=
    (relToAbsBasepointEquiv Y y₀ m).injective (by rw [LinearEquiv.apply_symm_apply]; rfl)
  change coboundaryConnect (kanPathSpaceR Y y₀) (fiberSubcomplex (kanPathProjR Y y₀) y₀) m
      (cohomologyMk _ m ⟨(loopCochainR Y y₀ m ⟨α.1, α.2.1⟩).1, _⟩) =
    pairRelMap (kanPathProjR Y y₀) (fun _ _ h => h) (m + 1)
      ((relToAbsBasepointEquiv Y y₀ m).symm (reducedToMod2 Y y₀ (m + 1) (Submodule.Quotient.mk α)))
  rw [hsymm]
  change relCohomologyMk (kanPathSpaceR Y y₀) (fiberSubcomplex (kanPathProjR Y y₀) y₀) (m + 1) _ =
    relCohomologyMk (kanPathSpaceR Y y₀) (fiberSubcomplex (kanPathProjR Y y₀) y₀) (m + 1) _
  rw [← sub_eq_zero, ← map_sub, relCohomologyMk, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  let ζ : Mod2Cochain (kanPathSpaceR Y y₀) m :=
    extendZero (kanPathSpaceR Y y₀) (fiberSubcomplex (kanPathProjR Y y₀) y₀) m
      (loopCochainR Y y₀ m ⟨α.1, α.2.1⟩).1 + fun γ => α.1 γ.1
  refine ⟨⟨ζ, funext fun γ => ?_⟩, Subtype.ext (funext fun γ => ?_)⟩
  · change extendZero (kanPathSpaceR Y y₀) (fiberSubcomplex (kanPathProjR Y y₀) y₀) m
      (loopCochainR Y y₀ m ⟨α.1, α.2.1⟩).1 γ.1 + α.1 γ.1.1 = 0
    simp only [extendZero, LinearMap.coe_mk, AddHom.coe_mk, dif_pos γ.2]; exact zmod2_add_self (α.1 γ.1.1)
  · change Mod2CapProduct.coboundary (kanPathSpaceR Y y₀) m ζ γ =
      Mod2CapProduct.coboundary (kanPathSpaceR Y y₀) m
        (extendZero _ _ m (loopCochainR Y y₀ m ⟨α.1, α.2.1⟩).1) γ - α.1 (faceLast γ.1)
    rw [map_add, Pi.add_apply, zmod2_sub_eq_add]; congr 1
    have h0 : Mod2CapProduct.coboundary Y (m + 1) α.1 γ.1 = 0 := congrFun hα_coc γ.1
    rw [Mod2CapProduct.coboundary_apply, Fin.sum_univ_castSucc] at h0
    have hsum : Mod2CapProduct.coboundary (kanPathSpaceR Y y₀) m (fun γ => α.1 γ.1) γ =
        ∑ j : Fin (m + 2), α.1 (Y.δ j.castSucc γ.1) := by
      rw [Mod2CapProduct.coboundary_apply]
      exact Finset.sum_congr rfl fun j _ => by change α.1 (Y.map (shiftMapR (SimplexCategory.δ j)).op γ.1) = _; rw [shiftMapR_δ]; rfl
    rw [hsum]; exact CharTwo.add_eq_zero.mp h0

/-- In the Serre range `1 ≤ m`, `m + 1 < 2 * k - 1`, `loopCohomologyMapR Y y₀ m` is bijective. -/
theorem loopCohomologyMapR_bijective {Y : SSet.{0}} [KanComplex Y] (y₀ : Y _⦋0⦌)
    {k m : ℕ} (hk : 2 ≤ k) (hY : ∀ j < k, Subsingleton (kanPi Y y₀ j))
    (hm1 : 1 ≤ m) (hmk : m + 1 < 2 * k - 1) :
    Function.Bijective (loopCohomologyMapR Y y₀ m) := by
  have hLpi : ∀ j < k - 1, Subsingleton (kanPi (kanLoopSpaceR Y y₀) (kanLoopRBase Y y₀) j) := fun j hj => by
    cases j with
    | zero => exact kanLoopSpaceR_connected y₀ (hY 1 (by omega))
    | succ j' => exact (kanLoopRPiMulEquiv Y y₀ j').toEquiv.subsingleton_congr.mpr (hY (j' + 2) (by omega))
  have hLcoh : ∀ q, 0 < q → q < k - 1 → Subsingleton (Mod2CapProduct.Cohomology (kanLoopSpaceR Y y₀) q) :=
    fun q hq0 hqk => (simpCohomologyZMod2Equiv _ q).toEquiv.subsingleton_congr.mp
      (hurewicz_cohomology_vanish (ZMod 2) (kanLoopRBase Y y₀) hq0 hqk hLpi)
  have hPcoh : ∀ q, 0 < q → Subsingleton (Mod2CapProduct.Cohomology (kanPathSpaceR Y y₀) q) := fun q hq =>
    (simpCohomologyZMod2Equiv _ q).toEquiv.subsingleton_congr.mp
      (hurewicz_cohomology_vanish (ZMod 2) (kanPathRBase Y y₀) hq (Nat.lt_succ_self q)
        (fun j _ => kanPathSpaceR_pi_subsingleton Y y₀ j))
  let τP := serreTransgression (kanPathProjR Y y₀) y₀ hk hY (kanLoopRBase Y y₀) (hLpi 0 (by omega)) hLcoh hm1 (by omega)
  have hτP_bij : Function.Bijective τP := by
    refine ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun u hu => ?_), fun y => ?_⟩
    · rw [← serre_exact_at_fiber (kanPathProjR Y y₀) y₀ hk hY (kanLoopRBase Y y₀) (hLpi 0 (by omega)) hLcoh hm1 (by omega)] at hu
      rcases hu with ⟨w, rfl⟩; rw [(hPcoh m hm1).elim w 0, map_zero]; exact Submodule.zero_mem _
    · have hy : y ∈ LinearMap.ker (Mod2CapProduct.cohomologyMap (kanPathProjR Y y₀) (m + 1)) := by
        rw [LinearMap.mem_ker]; exact (hPcoh (m + 1) (by omega)).elim _ 0
      rw [serre_exact_at_base (kanPathProjR Y y₀) y₀ hk hY (kanLoopRBase Y y₀) (hLpi 0 (by omega)) hLcoh hm1 (by omega)] at hy; exact hy
  have hcomp : ∀ x, τP (reducedToMod2 (kanLoopSpaceR Y y₀) (kanLoopRBase Y y₀) m (loopCohomologyMapR Y y₀ m x)) =
      reducedToMod2 Y y₀ (m + 1) x := fun x =>
    (serreTransgression_unique (kanPathProjR Y y₀) y₀ hk hY (kanLoopRBase Y y₀) (hLpi 0 (by omega)) hLcoh hm1 (by omega)
      (loopCohomologyMapR_isTransgression Y y₀ m x)).symm
  have h1 := reducedToMod2_bijective_of_pos Y y₀ (show 1 ≤ m + 1 by omega)
  have h2 := reducedToMod2_bijective_of_pos (kanLoopSpaceR Y y₀) (kanLoopRBase Y y₀) hm1
  refine ⟨fun a b hab => h1.1 (by rw [← hcomp a, ← hcomp b, hab]), fun y => ?_⟩
  obtain ⟨x, hx⟩ := h1.2 (τP (reducedToMod2 (kanLoopSpaceR Y y₀) (kanLoopRBase Y y₀) m y))
  exact ⟨x, h2.1 (hτP_bij.1 ((hcomp x).trans hx))⟩

/-- Strict compatibility of `loopCohomologyMapR` with `kanHofibRStructMap` and `loopCohomologyMap`. -/
lemma loopCohomologyMapR_comm_step {X Y X' Y' : SSet.{0}} {x₀ : X _⦋0⦌} {y₀ : Y _⦋0⦌}
    {x₀' : X' _⦋0⦌} {y₀' : Y' _⦋0⦌} (f : X ⟶ Y) (hf : f.app (op ⦋0⦌) x₀ = y₀)
    (f' : X' ⟶ Y') (hf' : f'.app (op ⦋0⦌) x₀' = y₀')
    (σX : X ⟶ kanLoopSpace X' x₀') (hσX : σX.app (op ⦋0⦌) x₀ = kanLoopBase X' x₀')
    (σY : Y ⟶ kanLoopSpace Y' y₀') (hσY : σY.app (op ⦋0⦌) y₀ = kanLoopBase Y' y₀')
    (hcomm : σX ≫ kanLoopMap f' hf' = f ≫ σY) (m : ℕ)
    (c : ReducedCohomology (kanHofibR f' y₀') (kanHofibRBase f' hf') (m + 1))
    (u : ReducedCohomology Y' y₀' (m + 2))
    (hcu : reducedCohomologyMap (kanHofibRFiberIncl f' hf')
        (by apply Subtype.ext; exact Prod.ext (constSimplex_zero X' x₀') rfl) (m + 1) c =
      loopCohomologyMapR Y' y₀' (m + 1) u) :
    reducedCohomologyMap (kanHofibRFiberIncl f hf)
      (by apply Subtype.ext; exact Prod.ext (constSimplex_zero X x₀) rfl) m
      (reducedCohomologyMap (kanHofibRStructMap f f' hf' σX σY hσY hcomm)
        (kanHofibRStructMap_base f hf f' hf' σX hσX σY hσY hcomm) m
        (loopCohomologyMap (kanHofibR f' y₀') (kanHofibRBase f' hf') m c)) =
    loopCohomologyMapR Y y₀ m (reducedCohomologyMap σY hσY (m + 1) (loopCohomologyMap Y' y₀' (m + 1) u)) := by
  let gR : kanLoopSpaceR Y y₀ ⟶ kanLoopSpace (kanLoopSpaceR Y' y₀') (kanLoopRBase Y' y₀') :=
    { app := fun q => TypeCat.ofHom fun τ =>
        let γ' := (kanPathSpaceRMap σY hσY ≫ kanPathRLoopComm Y' y₀').app q τ.1
        ⟨⟨γ'.1, (kanFiber_mem_iff (kanPathProjR Y' y₀') y₀' _).mpr (by
            have h3 := congrArg Subtype.val (ConcreteCategory.congr_hom
              (NatTrans.congr_app (kanPathRLoopComm_proj Y' y₀') q) ((kanPathSpaceRMap σY hσY).app q τ.1))
            have hnat := ConcreteCategory.congr_hom (σY.naturality (SimplexCategory.δ (Fin.last (q.unop.len + 1))).op) τ.1.1
            have h2 := congrArg (σY.app q) ((kanFiber_mem_iff (kanPathProjR Y y₀) y₀ _).mp τ.2)
            have h0 := ConcreteCategory.congr_hom (σY.naturality (toZero q.unop).op) y₀
            have hc : (σY.app q (KanLoop.constSimplex Y y₀ q.unop)).1 = KanLoop.constSimplex Y' y₀' (shiftObj q.unop) :=
              (congrArg Subtype.val (h0.trans (congrArg ((kanLoopSpace Y' y₀').map (toZero q.unop).op) hσY))).trans
                (constSimplex_map Y' y₀' _)
            exact h3.trans ((congrArg Subtype.val hnat).symm.trans ((congrArg Subtype.val h2).trans hc)))⟩,
          Subtype.ext γ'.2.1, Subtype.ext γ'.2.2⟩
      naturality := fun _ _ φ => by
        ext τ; apply Subtype.ext; apply Subtype.ext
        exact congrArg (fun z : (kanLoopSpace (kanPathSpaceR Y' y₀') (kanPathRBase Y' y₀')).obj _ => z.1)
          (ConcreteCategory.congr_hom ((kanPathSpaceRMap σY hσY ≫ kanPathRLoopComm Y' y₀').naturality φ) τ.1) }
  have hgR0 : gR.app (op ⦋0⦌) (kanLoopRBase Y y₀) = kanLoopBase (kanLoopSpaceR Y' y₀') (kanLoopRBase Y' y₀') := by
    apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
    exact (congrArg Subtype.val ((ConcreteCategory.congr_hom (σY.naturality (toZero ⦋1⦌).op) y₀).trans
      (congrArg ((kanLoopSpace Y' y₀').map (toZero ⦋1⦌).op) hσY))).trans (by
      change Y'.map (shiftMap (toZero ⦋1⦌)).op (KanLoop.constSimplex Y' y₀' ⦋1⦌) =
        Y'.map (shiftMapR (toZero ⦋1⦌)).op (KanLoop.constSimplex Y' y₀' ⦋1⦌)
      rw [constSimplex_map, constSimplex_map])
  have hsq : kanHofibRFiberIncl f hf ≫ kanHofibRStructMap f f' hf' σX σY hσY hcomm =
      gR ≫ kanLoopMap (kanHofibRFiberIncl f' hf') (by apply Subtype.ext; exact Prod.ext (constSimplex_zero X' x₀') rfl) := by
    ext q τ; apply Subtype.ext; apply Subtype.ext; refine Prod.ext ?_ rfl
    have h0 := ConcreteCategory.congr_hom (σX.naturality (toZero q.unop).op) x₀
    exact (congrArg Subtype.val (h0.trans (congrArg ((kanLoopSpace X' x₀').map (toZero q.unop).op) hσX))).trans
      (constSimplex_map X' x₀' _)
  have hL : reducedCohomologyMap (kanHofibRFiberIncl f hf) (by apply Subtype.ext; exact Prod.ext (constSimplex_zero X x₀) rfl) m
      (reducedCohomologyMap (kanHofibRStructMap f f' hf' σX σY hσY hcomm)
        (kanHofibRStructMap_base f hf f' hf' σX hσX σY hσY hcomm) m
        (loopCohomologyMap (kanHofibR f' y₀') (kanHofibRBase f' hf') m c)) =
      reducedCohomologyMap gR hgR0 m (loopCohomologyMap (kanLoopSpaceR Y' y₀') (kanLoopRBase Y' y₀') m
        (reducedCohomologyMap (kanHofibRFiberIncl f' hf') (by apply Subtype.ext; exact Prod.ext (constSimplex_zero X' x₀') rfl) (m + 1) c)) :=
    Submodule.Quotient.induction_on _ c fun α => congrArg (reducedCohomologyMk _ _ m) (Subtype.ext (funext fun τ =>
      congrArg α.1 (congrArg (fun z : (kanLoopSpace (kanHofibR f' y₀') (kanHofibRBase f' hf')) _⦋m⦌ => z.1)
        (ConcreteCategory.congr_hom (NatTrans.congr_app hsq (op ⦋m⦌)) τ))))
  rw [hL, hcu]
  exact Submodule.Quotient.induction_on _ u fun α =>
    congrArg (reducedCohomologyMk (kanLoopSpaceR Y y₀) (kanLoopRBase Y y₀) m) (Subtype.ext (funext fun _ => rfl))

end RightLoopSuspension

/-! ### 2. Projective-Limit Exactness and `AHom` Builder -/

section ProjectiveLimitExact

/-- Extend a tail `(c n)_{n ≥ R}` downward to a full sequence `∀ n, M n` via `step`. -/
def extendTail (R : ℕ) : ∀ {M : ℕ → Type} [∀ n, AddCommGroup (M n)] [∀ n, Module (ZMod 2) (M n)],
    (∀ n, M (n + 1) →ₗ[ZMod 2] M n) → (∀ n, R ≤ n → M n) → ∀ n, M n :=
  Nat.rec (motive := fun R => ∀ {M : ℕ → Type} [∀ n, AddCommGroup (M n)] [∀ n, Module (ZMod 2) (M n)],
      (∀ n, M (n + 1) →ₗ[ZMod 2] M n) → (∀ n, R ≤ n → M n) → ∀ n, M n)
    (fun _ c n => c n (Nat.zero_le n))
    (fun _ ih {M} _ _ step c n =>
      let f' := ih (M := fun k => M (k + 1)) (fun k => step (k + 1))
        (fun k hk => c (k + 1) (Nat.succ_le_succ hk))
      Nat.casesOn (motive := fun k => M k) n (step 0 (f' 0)) f') R

lemma extendTail_of_ge (R : ℕ) : ∀ {M : ℕ → Type} [∀ n, AddCommGroup (M n)] [∀ n, Module (ZMod 2) (M n)]
    (step : ∀ n, M (n + 1) →ₗ[ZMod 2] M n) (c : ∀ n, R ≤ n → M n) (n : ℕ) (hn : R ≤ n), extendTail R step c n = c n hn := by
  induction R with
  | zero => intro _ _ _ _ _ _ _; rfl
  | succ R ih => intro M _ _ step c n hn; cases n with
    | zero => exact absurd hn (Nat.not_succ_le_zero R)
    | succ n => exact ih (fun k => step (k + 1)) (fun k hk => c (k + 1) (Nat.succ_le_succ hk)) n (Nat.le_of_succ_le_succ hn)

lemma extendTail_compat (R : ℕ) : ∀ {M : ℕ → Type} [∀ n, AddCommGroup (M n)] [∀ n, Module (ZMod 2) (M n)]
    (step : ∀ n, M (n + 1) →ₗ[ZMod 2] M n) (c : ∀ n, R ≤ n → M n),
    (∀ n (hn : R ≤ n), step n (c (n + 1) (Nat.le_succ_of_le hn)) = c n hn) →
    ∀ n, step n (extendTail R step c (n + 1)) = extendTail R step c n := by
  induction R with
  | zero => intro _ _ _ _ _ hc n; exact hc n (Nat.zero_le n)
  | succ R ih => intro M _ _ step c hc n; cases n with
    | zero => rfl
    | succ n => exact ih (M := fun k => M (k + 1)) (fun k => step (k + 1)) (fun k hk => c (k + 1) (Nat.succ_le_succ hk)) (fun k hk => hc (k + 1) (Nat.succ_le_succ hk)) n

lemma extendTail_add (R : ℕ) : ∀ {M : ℕ → Type} [∀ n, AddCommGroup (M n)] [∀ n, Module (ZMod 2) (M n)]
    (step : ∀ n, M (n + 1) →ₗ[ZMod 2] M n) (c₁ c₂ : ∀ n, R ≤ n → M n) (n : ℕ),
    extendTail R step (fun k hk => c₁ k hk + c₂ k hk) n = extendTail R step c₁ n + extendTail R step c₂ n := by
  induction R with
  | zero => intro _ _ _ _ _ _ _; rfl
  | succ R ih => intro M _ _ step c₁ c₂ n; cases n with
    | zero => change step 0 (extendTail R (M := fun k => M (k + 1)) (fun k => step (k + 1)) _ 0) = _; rw [ih (M := fun k => M (k + 1)) (fun k => step (k + 1)) _ _ 0, map_add]; rfl
    | succ n => exact ih (M := fun k => M (k + 1)) (fun k => step (k + 1)) _ _ n

lemma extendTail_smul (R : ℕ) : ∀ {M : ℕ → Type} [∀ n, AddCommGroup (M n)] [∀ n, Module (ZMod 2) (M n)]
    (step : ∀ n, M (n + 1) →ₗ[ZMod 2] M n) (r : ZMod 2) (c : ∀ n, R ≤ n → M n) (n : ℕ),
    extendTail R step (fun k hk => r • c k hk) n = r • extendTail R step c n := by
  induction R with
  | zero => intro _ _ _ _ _ _ _; rfl
  | succ R ih => intro M _ _ step r c n; cases n with
    | zero => change step 0 (extendTail R (M := fun k => M (k + 1)) (fun k => step (k + 1)) _ 0) = _; rw [ih (M := fun k => M (k + 1)) (fun k => step (k + 1)) r _ 0, map_smul]; rfl
    | succ n => exact ih (M := fun k => M (k + 1)) (fun k => step (k + 1)) r _ n

lemma compat_eq_of_ge {M : ℕ → Type} [∀ n, AddCommGroup (M n)] [∀ n, Module (ZMod 2) (M n)]
    (step : ∀ n, M (n + 1) →ₗ[ZMod 2] M n) {f g : ∀ n, M n}
    (hf : ∀ n, step n (f (n + 1)) = f n) (hg : ∀ n, step n (g (n + 1)) = g n)
    (R : ℕ) (hge : ∀ n ≥ R, f n = g n) : ∀ n, f n = g n := by
  have hstep : ∀ d n, n + d = R → f n = g n := fun d => by
    induction d with
    | zero => intro n hn; exact hge n (by omega)
    | succ d ih => intro n hn; rw [← hf n, ← hg n, ih (n + 1) (by omega)]
  intro n; by_cases h : R ≤ n
  · exact hge n h
  · exact hstep (R - n) n (by omega)

private def iterProj {M : ℕ → Type} (step : ∀ n, M (n + 1) → M n) (r k : ℕ) : M (r + k) → M r :=
  match k with
  | 0 => id
  | k + 1 => fun x => iterProj step r k (step (r + k) x)

private lemma iterProj_step {M : ℕ → Type} (step : ∀ n, M (n + 1) → M n) (r : ℕ) :
    ∀ (k : ℕ) (x : M (r + (k + 1))),
      step r (iterProj step (r + 1) k (cast (congrArg M (by omega)) x)) = iterProj step r (k + 1) x := by
  intro k; induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro x
    have hstep : ∀ {a b : ℕ} (h : a = b) (z : M (a + 1)),
        cast (congrArg M h) (step a z) = step b (cast (congrArg M (congrArg (· + 1) h)) z) := by rintro _ _ rfl _; rfl
    change step r (iterProj step (r + 1) k (step (r + 1 + k) (cast (congrArg M (by omega)) x))) =
      iterProj step r (k + 1) (step (r + (k + 1)) x)
    rw [← hstep (show r + (k + 1) = r + 1 + k by omega) x]; exact ih (step (r + (k + 1)) x)

/-- Mittag–Leffler exactness for projective systems of finite `𝔽₂`-vector spaces. -/
theorem invLimit_exact_of_finite {A B C : ℕ → Type}
    [∀ n, AddCommGroup (A n)] [∀ n, Module (ZMod 2) (A n)]
    [∀ n, AddCommGroup (B n)] [∀ n, Module (ZMod 2) (B n)]
    [∀ n, AddCommGroup (C n)] [∀ n, Module (ZMod 2) (C n)]
    (sA : ∀ n, A (n + 1) →ₗ[ZMod 2] A n) (sB : ∀ n, B (n + 1) →ₗ[ZMod 2] B n)
    (R₀ : ℕ) (u : ∀ n, R₀ ≤ n → A n →ₗ[ZMod 2] B n) (v : ∀ n, R₀ ≤ n → B n →ₗ[ZMod 2] C n)
    (hu : ∀ n (hn : R₀ ≤ n) a, u n hn (sA n a) = sB n (u (n + 1) (Nat.le_succ_of_le hn) a))
    (hex : ∀ n (hn : R₀ ≤ n), LinearMap.range (u n hn) = LinearMap.ker (v n hn))
    (hfin : ∀ n ≥ R₀, Finite (A n))
    (b : ∀ n, B n) (hb : ∀ n, sB n (b (n + 1)) = b n)
    (hv : ∀ n (hn : R₀ ≤ n), v n hn (b n) = 0) :
    ∃ a : ∀ n, A n, (∀ n, sA n (a (n + 1)) = a n) ∧ ∀ n (hn : R₀ ≤ n), u n hn (a n) = b n := by
  have hb_iter : ∀ r k, iterProj (fun n => sB n) r k (b (r + k)) = b r := fun r k => by
    induction k with | zero => rfl | succ k ih => exact (congrArg _ (hb (r + k))).trans ih
  have hu_iter : ∀ r (hr : R₀ ≤ r) k (x : A (r + k)),
      u r hr (iterProj (fun n => sA n) r k x) = iterProj (fun n => sB n) r k (u (r + k) (by omega) x) := by
    intro r hr k; induction k with
    | zero => intro _; rfl
    | succ k ih => intro x; exact (ih (sA (r + k) x)).trans (congrArg _ (hu (r + k) (by omega) x))
  let P : ∀ r, R₀ ≤ r → Set (A r) := fun r hr => { x | u r hr x = b r }
  have hP_ne : ∀ r (hr : R₀ ≤ r), (P r hr).Nonempty := fun r hr => by
    have hmem : b r ∈ LinearMap.ker (v r hr) := hv r hr; rw [← hex r hr] at hmem; exact hmem
  let I : ∀ r, R₀ ≤ r → ℕ → Set (A r) := fun r hr k => iterProj (fun n => sA n) r k '' P (r + k) (by omega)
  have hI_anti : ∀ r (hr : R₀ ≤ r) {k₁ k₂}, k₁ ≤ k₂ → I r hr k₂ ⊆ I r hr k₁ := fun r hr {k₁ k₂} h =>
    Nat.le_induction (Set.Subset.refl _) (fun m _ ih _ ⟨x, hx, heq⟩ =>
      ih ⟨sA (r + m) x, by
        have hx' : u (r + m + 1) (by omega) x = b (r + m + 1) := hx
        change u (r + m) (by omega) (sA (r + m) x) = b (r + m)
        rw [hu (r + m) (by omega) x, hx', hb], heq⟩) k₂ h
  have hI_stab : ∀ r (hr : R₀ ≤ r), ∃ K, ∀ k ≥ K, I r hr k = I r hr K := fun r hr => by
    have : Finite (A r) := hfin r hr
    let f : ℕ → ℕ := fun k => (Set.toFinite (I r hr k)).toFinset.card
    obtain ⟨K₀, hK₀⟩ := Nat.find_spec (⟨f 0, ⟨0, rfl⟩⟩ : ∃ m, ∃ k, f k = m)
    refine ⟨K₀, fun k hk => ?_⟩
    have hsub : (Set.toFinite (I r hr k)).toFinset ⊆ (Set.toFinite (I r hr K₀)).toFinset := fun x hx =>
      (Set.Finite.mem_toFinset _).mpr (hI_anti r hr hk ((Set.Finite.mem_toFinset _).mp hx))
    have hle : f K₀ ≤ f k := by rw [hK₀]; exact Nat.find_min' (⟨f 0, ⟨0, rfl⟩⟩ : ∃ m, ∃ k, f k = m) ⟨k, rfl⟩
    have heq := Finset.eq_of_subset_of_card_le hsub hle
    ext x; rw [← Set.Finite.mem_toFinset (Set.toFinite (I r hr k)),
      ← Set.Finite.mem_toFinset (Set.toFinite (I r hr K₀)), heq]
  let K : ∀ r, R₀ ≤ r → ℕ := fun r hr => (hI_stab r hr).choose
  let J : ∀ r, R₀ ≤ r → Set (A r) := fun r hr => I r hr (K r hr)
  have hJ_ne : ∀ r (hr : R₀ ≤ r), (J r hr).Nonempty := fun r hr => (hP_ne (r + K r hr) (by omega)).image _
  have hcastP : ∀ {a b' : ℕ} (h : a = b') (ha : R₀ ≤ a) (hb' : R₀ ≤ b') (w : A a),
      u a ha w = b a → u b' hb' (cast (congrArg A h) w) = b b' := by rintro _ _ rfl _ _ _ hw; exact hw
  have hJ_surj : ∀ r (hr : R₀ ≤ r), ∀ x ∈ J r hr, ∃ y ∈ J (r + 1) (Nat.le_succ_of_le hr), sA r y = x := by
    intro r hr x hx; change x ∈ I r hr (K r hr) at hx
    let m' := max (K r hr) (K (r + 1) (Nat.le_succ_of_le hr))
    rw [← (hI_stab r hr).choose_spec (m' + 1) (Nat.le_succ_of_le (le_max_left _ _))] at hx
    rcases hx with ⟨z, hz, rfl⟩
    refine ⟨iterProj (fun n => sA n) (r + 1) m' (cast (congrArg A (by omega)) z), ?_, iterProj_step (fun n => sA n) r m' z⟩
    change _ ∈ I (r + 1) (Nat.le_succ_of_le hr) (K (r + 1) (Nat.le_succ_of_le hr))
    rw [← (hI_stab (r + 1) (Nat.le_succ_of_le hr)).choose_spec m' (le_max_right _ _)]
    exact ⟨cast (congrArg A (by omega)) z, hcastP (by omega) (by omega) (by omega) z hz, rfl⟩
  let seq : ∀ t, { x : A (R₀ + t) // x ∈ J (R₀ + t) (Nat.le_add_right R₀ t) } := fun t =>
    Nat.rec ⟨(hJ_ne R₀ le_rfl).some, (hJ_ne R₀ le_rfl).some_mem⟩
      (fun t' acc => ⟨(hJ_surj _ (Nat.le_add_right R₀ t') acc.1 acc.2).choose,
        (hJ_surj _ (Nat.le_add_right R₀ t') acc.1 acc.2).choose_spec.1⟩) t
  let tail : ∀ n, R₀ ≤ n → A n := fun n hn => cast (congrArg A (Nat.add_sub_of_le hn)) (seq (n - R₀)).1
  have htail_compat : ∀ n (hn : R₀ ≤ n), sA n (tail (n + 1) (Nat.le_succ_of_le hn)) = tail n hn := fun n hn => by
    have hstep_cast : ∀ {a b' : ℕ} (h : a = b') (z : A (a + 1)),
        sA b' (cast (congrArg A (congrArg (· + 1) h)) z) = cast (congrArg A h) (sA a z) := by rintro _ _ rfl _; rfl
    have h1 : tail (n + 1) (Nat.le_succ_of_le hn) =
        cast (congrArg A (congrArg (· + 1) (Nat.add_sub_of_le hn))) (seq ((n - R₀) + 1)).1 := by
      have : ∀ {s₁ s₂ : ℕ} (_ : s₁ = s₂) (e1 : R₀ + s₁ = n + 1) (e2 : R₀ + s₂ = n + 1),
          cast (congrArg A e1) (seq s₁).1 = cast (congrArg A e2) (seq s₂).1 := by rintro _ _ rfl _ _; rfl
      exact this (s₁ := n + 1 - R₀) (s₂ := (n - R₀) + 1) (by omega)
        (Nat.add_sub_of_le (Nat.le_succ_of_le hn)) (congrArg (· + 1) (Nat.add_sub_of_le hn))
    rw [h1, hstep_cast (Nat.add_sub_of_le hn)]
    exact congrArg (cast (congrArg A (Nat.add_sub_of_le hn)))
      (hJ_surj _ (Nat.le_add_right R₀ (n - R₀)) (seq (n - R₀)).1 (seq (n - R₀)).2).choose_spec.2
  exact ⟨extendTail R₀ sA tail, extendTail_compat R₀ sA tail htail_compat, fun n hn => by
    rw [extendTail_of_ge R₀ sA tail n hn]
    rcases (seq (n - R₀)).2 with ⟨z, hz, hzeq⟩
    exact hcastP (Nat.add_sub_of_le hn) (Nat.le_add_right R₀ (n - R₀)) hn _
      (by rw [← hzeq, hu_iter _ (Nat.le_add_right R₀ (n - R₀)) _ z, hz, hb_iter])⟩

/-- Exactness `A →ₗ B →ₗ C` over `𝔽₂` with finite-dimensional `A, C` implies `Finite B`. -/
lemma finite_of_zmod2_exact {A B C : Type} [AddCommGroup A] [Module (ZMod 2) A]
    [AddCommGroup B] [Module (ZMod 2) B] [AddCommGroup C] [Module (ZMod 2) C]
    [Module.Finite (ZMod 2) A] [Module.Finite (ZMod 2) C]
    (u : A →ₗ[ZMod 2] B) (v : B →ₗ[ZMod 2] C) (hex : LinearMap.range u = LinearMap.ker v) : Finite B := by
  have : Module.Finite (ZMod 2) (LinearMap.ker v) :=
    hex ▸ Module.Finite.of_surjective (LinearMap.rangeRestrict u) (fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩)
  have : Module.Finite (ZMod 2) (B ⧸ LinearMap.ker v) := Module.Finite.equiv (LinearMap.quotKerEquivRange v).symm
  have : Module.Finite (ZMod 2) B := Module.Finite.of_submodule_quotient (LinearMap.ker v)
  exact Module.finite_of_finite (ZMod 2)

/-- Build an `AHom` from a degree-preserving linear map commuting with all `actSq k q`. -/
def aHomOfActSq {M N : GradedAModule} (f : ∀ t, M.carrier t →ₗ[ZMod 2] N.carrier t)
    (hf : ∀ k q x, f (q + k) (M.actSq k q x) = N.actSq k q (f q x)) : AHom M N where
  toFun := f
  map_actA p q a x := by
    have hcast : ∀ {t₁ t₂ : ℕ} (h : t₁ = t₂) (y : M.carrier t₁), f t₂ (M.castDeg h y) = N.castDeg h (f t₁ y) := by rintro _ _ rfl _; rfl
    rcases a with ⟨u, hu⟩
    induction hu using Submodule.span_induction generalizing q with
    | mem v hv =>
      rcases hv with ⟨I, rfl, rfl⟩
      induction I generalizing q with
      | nil => exact (congrArg (f (q + 0)) (M.actA_one q x)).trans (N.actA_one q (f q x)).symm
      | cons k rest ih =>
        have hM := M.actA_mul_cast k rest.sum q ⟨sqGen k, sqGen_mem_steenrodDeg k⟩ ⟨sqMonomial rest, sqMonomial_mem_steenrodDeg rest⟩ x
        have hN := N.actA_mul_cast k rest.sum q ⟨sqGen k, sqGen_mem_steenrodDeg k⟩ ⟨sqMonomial rest, sqMonomial_mem_steenrodDeg rest⟩ (f q x)
        change f (q + (k + rest.sum)) (M.actA (k + rest.sum) q ⟨sqGen k * sqMonomial rest, _⟩ x) =
          N.actA (k + rest.sum) q ⟨sqGen k * sqMonomial rest, _⟩ (f q x)
        rw [hM, hN, hcast]; congr 1; exact (hf k (q + rest.sum) _).trans (congrArg (N.actSq k (q + rest.sum)) (ih q x))
    | zero => change f (q + p) (M.actA p q 0 x) = N.actA p q 0 (f q x); simp
    | add u v hu hv ihu ihv =>
      change f (q + p) (M.actA p q (⟨u, hu⟩ + ⟨v, hv⟩) x) = N.actA p q (⟨u, hu⟩ + ⟨v, hv⟩) (f q x)
      simp only [map_add, LinearMap.add_apply]; rw [ihu q x, ihv q x]
    | smul c u hu ihu =>
      change f (q + p) (M.actA p q (c • ⟨u, hu⟩) x) = N.actA p q (c • ⟨u, hu⟩) (f q x)
      simp only [map_smul, LinearMap.smul_apply]; rw [ihu q x]

end ProjectiveLimitExact

/-! ### 3. Shift Spectrum, Linear Connectivity, and Suspension Bridge -/

section ShiftAndSuspend

/-- Shift a Kan spectrum up by one level: `(shiftSpectrum E)_r := E_{r+1}`. -/
def shiftSpectrum (E : KanSpectrum) : KanSpectrum where
  space n := E.space (n + 1); kan n := E.kan (n + 1); base n := E.base (n + 1)
  structMap n := E.structMap (n + 1); structMap_base n := E.structMap_base (n + 1)

/-- Shifted map of Kan spectra induced by `f : E → F`. -/
def shiftSpectrumMap {E F : KanSpectrum} (f : KanSpectrumMap E F) :
    KanSpectrumMap (shiftSpectrum E) (shiftSpectrum F) where
  level n := f.level (n + 1); level_base n := f.level_base (n + 1); comm n := f.comm (n + 1)

/-- A `KanSpectrum` has linear connectivity with shift `c` if `E_n` is `(n - c - 1)`-connected. -/
def HasLinearConnectivity (E : KanSpectrum) (c : ℕ) : Prop :=
  ∀ n j, j + c < n → Subsingleton (kanPi (E.space n) (E.base n) j)

/-- `shiftSpectrum (kanSpectrumHofib f)` preserves linear connectivity `max cE cF`
(in particular, stays connective when `cE = cF = 0`). -/
theorem hasLinearConnectivity_shift_hofib {E F : KanSpectrum} (f : KanSpectrumMap E F) {cE cF : ℕ}
    (hE : HasLinearConnectivity E cE) (hF : HasLinearConnectivity F cF) :
    HasLinearConnectivity (shiftSpectrum (kanSpectrumHofib f)) (max cE cF) := by
  intro n j hj; cases j with
  | zero =>
    exact kanHofibR_connected (f.level (n + 1)) (f.level_base (n + 1))
      (hE (n + 1) 0 (by omega)) (kanLoopSpaceR_connected (F.base (n + 1)) (hF (n + 1) 1 (by omega)))
  | succ j' =>
    have hconst : ∀ a : kanPi ((shiftSpectrum (kanSpectrumHofib f)).space n)
        ((shiftSpectrum (kanSpectrumHofib f)).base n) (j' + 1), a = 1 := fun a => by
      obtain ⟨y, rfl⟩ := (kanHofibR_exact_at_hofib (f.level (n + 1)) (f.level_base (n + 1)) j' a).mp
        ((hE (n + 1) (j' + 1) (by omega)).elim _ 1)
      rw [(hF (n + 1) (j' + 2) (by omega)).elim y 1, map_one]; rfl
    exact ⟨fun a b => (hconst a).trans (hconst b).symm⟩

private lemma structLoop_cast (E : KanSpectrum) (r : ℕ) {a b : ℕ} (hab : a = b)
    (z : ReducedCohomology (E.space (r + 1)) (E.base (r + 1)) (a + 1)) :
    reducedCohomologyMap (E.structMap r) (E.structMap_base r) b
      (loopCohomologyMap (E.space (r + 1)) (E.base (r + 1)) b (gradCast (congrArg (· + 1) hab) z)) =
    gradCast hab (reducedCohomologyMap (E.structMap r) (E.structMap_base r) a
      (loopCohomologyMap (E.space (r + 1)) (E.base (r + 1)) a z)) := by subst hab; rfl

private def suspendToShiftFun (E : KanSpectrum) (d : ℕ) :
    (suspendA 1 (kanSpectrumMod2Cohomology E)).carrier d →ₗ[ZMod 2]
      (kanSpectrumMod2Cohomology (shiftSpectrum E)).carrier d :=
  if hd : 1 ≤ d then
    { toFun := fun u =>
        ⟨fun r => gradCast (M := ReducedCohomology (E.space (r + 1)) (E.base (r + 1)))
            (show (d - 1) + (r + 1) = d + r by omega) ((u ⟨hd⟩).1 (r + 1)),
         fun r => by
          change reducedCohomologyMap (E.structMap (r + 1)) (E.structMap_base (r + 1)) (d + r)
            (loopCohomologyMap (E.space (r + 2)) (E.base (r + 2)) (d + r)
              (gradCast (show d + (r + 1) = d + r + 1 by omega)
                (gradCast (show (d - 1) + (r + 2) = d + (r + 1) by omega) ((u ⟨hd⟩).1 (r + 2))))) = _
          rw [gradCast_trans]
          have h1 := structLoop_cast E (r + 1) (show (d - 1) + (r + 1) = d + r by omega)
            (gradCast (show (d - 1) + (r + 2) = (d - 1) + (r + 1) + 1 by omega) ((u ⟨hd⟩).1 (r + 2)))
          rw [gradCast_trans] at h1; exact h1.trans (congrArg _ ((u ⟨hd⟩).2 (r + 1)))⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _)
      map_smul' := fun c _ => Subtype.ext (funext fun _ => map_smul _ c _) }
  else 0

/-- Canonical `AHom` from `Σ H^*(E; 𝔽₂)` to `H^*(shiftSpectrum E; 𝔽₂)`, bijective in degrees `d ≥ 1`. -/
def suspendToShiftHom (E : KanSpectrum) :
    AHom (suspendA 1 (kanSpectrumMod2Cohomology E)) (kanSpectrumMod2Cohomology (shiftSpectrum E)) :=
  aHomOfActSq (suspendToShiftFun E) fun k q u => by
    by_cases hq : 1 ≤ q
    · have hqk : 1 ≤ q + k := by omega
      apply Subtype.ext; funext r
      have hcast_carr : ∀ {d₁ d₂ : ℕ} (hd : d₁ = d₂) (c : (kanSpectrumMod2Cohomology E).carrier d₁),
          ((kanSpectrumMod2Cohomology E).castDeg hd c).1 (r + 1) =
            gradCast (M := ReducedCohomology (E.space (r + 1)) (E.base (r + 1))) (congrArg (· + (r + 1)) hd) (c.1 (r + 1)) := by
        rintro _ _ rfl _; rfl
      have hsq_cast : ∀ {m₁ m₂ : ℕ} (hm : m₁ = m₂) (z : ReducedCohomology (E.space (r + 1)) (E.base (r + 1)) m₁),
          reducedSq (E.space (r + 1)) (E.base (r + 1)) m₂ k (gradCast hm z) =
            gradCast (congrArg (· + k) hm) (reducedSq (E.space (r + 1)) (E.base (r + 1)) m₁ k z) := by rintro _ _ rfl _; rfl
      have hsqS : (kanSpectrumMod2Cohomology (shiftSpectrum E)).actSq k q (suspendToShiftFun E q u) =
          seqLoopSq (shiftSpectrum E).space (shiftSpectrum E).base (shiftSpectrum E).structMap
            (shiftSpectrum E).structMap_base q k (suspendToShiftFun E q u) := gradedAModuleOfSq_actSq _ _ _ _ k q _
      have hsqE : (kanSpectrumMod2Cohomology E).actSq k (q - 1) (u ⟨hq⟩) =
          seqLoopSq E.space E.base E.structMap E.structMap_base (q - 1) k (u ⟨hq⟩) := gradedAModuleOfSq_actSq _ _ _ _ k (q - 1) _
      rw [hsqS]; simp only [suspendToShiftFun, dif_pos hqk, dif_pos hq]
      change gradCast (show (q + k - 1) + (r + 1) = (q + k) + r by omega)
        ((if h : 1 ≤ q then (kanSpectrumMod2Cohomology E).castDeg (by omega)
            ((kanSpectrumMod2Cohomology E).actSq k (q - 1) (u ⟨h⟩)) else 0).1 (r + 1)) =
        gradCast (show (q + r) + k = (q + k) + r by omega)
          (reducedSq (E.space (r + 1)) (E.base (r + 1)) (q + r) k
            (gradCast (show (q - 1) + (r + 1) = q + r by omega) ((u ⟨hq⟩).1 (r + 1))))
      rw [dif_pos hq, hcast_carr, hsqE, hsq_cast]
      change gradCast _ (gradCast _ (gradCast _ _)) = gradCast _ (gradCast _ _)
      rw [gradCast_trans, gradCast_trans, gradCast_trans]
    · have hu0 : u = 0 := funext fun h => absurd h.down hq
      rw [hu0, map_zero, map_zero, map_zero]; exact (map_zero _).symm

/-- `suspendToShiftHom E` is bijective in every positive degree `d ≥ 1`. -/
theorem suspendToShiftHom_bijective_of_pos (E : KanSpectrum) {d : ℕ} (hd : 1 ≤ d) :
    Function.Bijective ((suspendToShiftHom E).toFun d) := by
  let stepE := seqLoopCohStep E.space E.base E.structMap E.structMap_base (d - 1)
  refine ⟨fun u v huv => funext fun h => Subtype.ext (funext <|
      compat_eq_of_ge stepE (fun n => (u h).2 n) (fun n => (v h).2 n) 1 fun r hr => ?_), fun c => ?_⟩
  · obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have hval := congrFun (congrArg Subtype.val huv) r'
    change (suspendToShiftFun E d u).1 r' = (suspendToShiftFun E d v).1 r' at hval
    simp only [suspendToShiftFun, dif_pos hd] at hval
    exact (gradCast (M := ReducedCohomology (E.space (r' + 1)) (E.base (r' + 1))) (by omega)).injective hval
  · let tail : ∀ r, 1 ≤ r → ReducedCohomology (E.space r) (E.base r) ((d - 1) + r) := fun r hr =>
      gradCast (M := fun k => ReducedCohomology (E.space k) (E.base k) ((d - 1) + k)) (show r - 1 + 1 = r by omega)
        (gradCast (M := ReducedCohomology (E.space (r - 1 + 1)) (E.base (r - 1 + 1)))
          (show d + (r - 1) = (d - 1) + (r - 1 + 1) by omega) (c.1 (r - 1)))
    have htc : ∀ r (hr : 1 ≤ r), stepE r (tail (r + 1) (Nat.le_succ_of_le hr)) = tail r hr := fun r hr => by
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      let c1 : ReducedCohomology (E.space (r' + 2)) (E.base (r' + 2)) (d + (r' + 1)) := c.1 (r' + 1)
      change reducedCohomologyMap (E.structMap (r' + 1)) (E.structMap_base (r' + 1)) ((d - 1) + (r' + 1))
        (loopCohomologyMap (E.space (r' + 2)) (E.base (r' + 2)) ((d - 1) + (r' + 1))
          (gradCast (show (d - 1) + (r' + 2) = (d - 1) + (r' + 1) + 1 by omega)
            (gradCast (show d + (r' + 1) = (d - 1) + (r' + 2) by omega) c1))) =
        gradCast (show d + r' = (d - 1) + (r' + 1) by omega) (c.1 r')
      rw [gradCast_trans]
      have h1 := structLoop_cast E (r' + 1) (show d + r' = (d - 1) + (r' + 1) by omega)
        (gradCast (show d + (r' + 1) = d + r' + 1 by omega) c1)
      rw [gradCast_trans] at h1; exact h1.trans (congrArg _ (c.2 r'))
    refine ⟨fun _ => ⟨extendTail 1 stepE tail, fun n => extendTail_compat 1 stepE tail htc n⟩, Subtype.ext (funext fun r => ?_)⟩
    change (suspendToShiftFun E d _).1 r = c.1 r; simp only [suspendToShiftFun, dif_pos hd]
    change gradCast (show (d - 1) + (r + 1) = d + r by omega) (extendTail 1 stepE tail (r + 1)) = c.1 r
    rw [extendTail_of_ge 1 stepE tail (r + 1) (by omega)]
    exact gradCast_trans (show d + r = (d - 1) + (r + 1) by omega) (show (d - 1) + (r + 1) = d + r by omega) (c.1 r)

/-- Concrete sanity check: `loopCohomologyMapR` on `K(𝔽₂, 3)` is bijective in degree `2`. -/
theorem kanSpectrumCohomologyCore_sanity :
    Function.Bijective (loopCohomologyMapR (simplicialEM (ZMod 2) 3) (simplicialEMBase (ZMod 2) 3) 2) :=
  loopCohomologyMapR_bijective (simplicialEMBase (ZMod 2) 3) (k := 3) (m := 2) (by omega)
    (fun _ hj => kanPi_simplicialEM_ne (ZMod 2) (by omega)) (by omega) (by omega)

end ShiftAndSuspend

end SymmetryPhysics.Topology.GeometricBordism.KanSpectrumCohomologyLES
