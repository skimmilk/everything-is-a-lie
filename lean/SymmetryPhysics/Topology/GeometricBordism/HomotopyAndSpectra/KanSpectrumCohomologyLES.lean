/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.KanSpectrumCohomologyCore

/-!
# Stable Mod-2 Cohomology Long Exact Sequence of `KanSpectrum` Fiber Sequences

Constructs the connecting `AHom`s and proves the full three-position stable mod-2 cohomology
long exact sequence for any `KanSpectrumMap f : E ⟶ F` between linearly connected `KanSpectrum`s
with levelwise finite-dimensional mod-2 cohomology:
1. Connecting `AHom`s (`serreThreshold`, `kanSpectrumHofibDeltaShift`, `kanSpectrumHofibDelta`)
   commuting with the full mod-2 Steenrod algebra `𝒜`.
2. Full 3-position stable mod-2 cohomology LES (`kanSpectrumCohomology_exact_at_source`,
   `kanSpectrumCohomology_exact_at_hofib_shift`, `kanSpectrumCohomology_exact_at_target_shift`,
   `kanSpectrumCohomology_exact_at_hofib`, `kanSpectrumCohomology_exact_at_target`).
3. Adams-step short exact sequence splitting (`kanSpectrumCohomology_adams_ses`) in every degree
   `d : ℕ` (including `d = 0`).
-/

noncomputable section

open CategoryTheory Opposite Simplicial HomotopicalAlgebra SSet
open scoped SSet.modelCategoryQuillen BigOperators Classical
open SymmetryPhysics.Topology.GeometricBordism KanHomotopy SimplicialHurewicz SimplicialEM
  SimplicialEMLoop KanLoop KanLoopPi Mod2CapProduct NormalizedCochains SteenrodCupI TransgressionSS
  KanSpectrumHofib KanSpectra KanSpectrumGenEM ReducedSSetCohomology SpectrumCohomology
  SerreE2Edge SerreExact Mod2Whitehead

namespace SymmetryPhysics.Topology.GeometricBordism.KanSpectrumCohomologyLES

/-! ### 1. Levelwise Connecting Maps and Connecting `AHom`s -/

section ConnectingAHoms

/-- Threshold index `r` above which the Serre range holds at level `r + 1` in degrees `d + r`,
`d + (r + 1)`, and `d + (r + 2)`. -/
def serreThreshold (cE cF d : ℕ) : ℕ := max (d + 2 * max cE cF + 4) (max cE cF + 2)

private lemma levelLoopPath_vanish {Y : SSet.{0}} [KanComplex Y] (y₀ : Y _⦋0⦌) {k : ℕ}
    (hk : 2 ≤ k) (hY : ∀ j < k, Subsingleton (kanPi Y y₀ j)) :
    (∀ j < k - 1, Subsingleton (kanPi (kanLoopSpaceR Y y₀) (kanLoopRBase Y y₀) j)) ∧
    (∀ q, 0 < q → q < k - 1 → Subsingleton (Mod2CapProduct.Cohomology (kanLoopSpaceR Y y₀) q)) ∧
    (∀ q, 0 < q → Subsingleton (Mod2CapProduct.Cohomology (kanPathSpaceR Y y₀) q)) := by
  have hLpi : ∀ j < k - 1, Subsingleton (kanPi (kanLoopSpaceR Y y₀) (kanLoopRBase Y y₀) j) := fun j hj => by
    cases j with
    | zero => exact kanLoopSpaceR_connected y₀ (hY 1 (by omega))
    | succ j' => exact (kanLoopRPiMulEquiv Y y₀ j').toEquiv.subsingleton_congr.mpr (hY (j' + 2) (by omega))
  exact ⟨hLpi, fun q hq0 hqk => (simpCohomologyZMod2Equiv _ q).toEquiv.subsingleton_congr.mp
      (hurewicz_cohomology_vanish (ZMod 2) (kanLoopRBase Y y₀) hq0 hqk hLpi),
    fun q hq => (simpCohomologyZMod2Equiv _ q).toEquiv.subsingleton_congr.mp
      (hurewicz_cohomology_vanish (ZMod 2) (kanPathRBase Y y₀) hq (Nat.lt_succ_self q) (fun j _ => kanPathSpaceR_pi_subsingleton Y y₀ j))⟩

private def levelLoopEquiv {F : KanSpectrum} {cE cF : ℕ} (hF : HasLinearConnectivity F cF) (d r : ℕ) (hr : serreThreshold cE cF d ≤ r) :
    ReducedCohomology (F.space (r + 1)) (F.base (r + 1)) (d + (r + 1)) ≃ₗ[ZMod 2]
      ReducedCohomology (kanLoopSpaceR (F.space (r + 1)) (F.base (r + 1))) (kanLoopRBase (F.space (r + 1)) (F.base (r + 1))) (d + r) :=
  LinearEquiv.ofBijective (loopCohomologyMapR (F.space (r + 1)) (F.base (r + 1)) (d + r))
    (loopCohomologyMapR_bijective (F.base (r + 1)) (k := (r + 1) - max cE cF) (m := d + r)
      (by unfold serreThreshold at hr; omega) (fun j hj => hF (r + 1) j (by omega)) (by unfold serreThreshold at hr; omega) (by unfold serreThreshold at hr; omega))

private lemma hofibRFiberIncl_base {E F : KanSpectrum} (f : KanSpectrumMap E F) (r : ℕ) :
    (kanHofibRFiberIncl (f.level r) (f.level_base r)).app (op ⦋0⦌) (kanLoopRBase (F.space r) (F.base r)) = kanHofibRBase (f.level r) (f.level_base r) :=
  Subtype.ext (Prod.ext (constSimplex_zero (E.space r) (E.base r)) rfl)

private def levelDelta {E F : KanSpectrum} (f : KanSpectrumMap E F) (cE : ℕ) {cF : ℕ}
    (hF : HasLinearConnectivity F cF) (d r : ℕ) (hr : serreThreshold cE cF d ≤ r) :
    ReducedCohomology ((kanSpectrumHofib f).space (r + 1)) ((kanSpectrumHofib f).base (r + 1)) (d + r) →ₗ[ZMod 2]
      ReducedCohomology (F.space (r + 1)) (F.base (r + 1)) (d + (r + 1)) :=
  (levelLoopEquiv (cE := cE) hF d r hr).symm.toLinearMap.comp
    (reducedCohomologyMap (kanHofibRFiberIncl (f.level (r + 1)) (f.level_base (r + 1))) (hofibRFiberIncl_base f (r + 1)) (d + r))

private lemma levelDelta_spec {E F : KanSpectrum} (f : KanSpectrumMap E F) (cE : ℕ) {cF : ℕ}
    (hF : HasLinearConnectivity F cF) (d r : ℕ) (hr : serreThreshold cE cF d ≤ r)
    (x : ReducedCohomology ((kanSpectrumHofib f).space (r + 1)) ((kanSpectrumHofib f).base (r + 1)) (d + r)) :
    loopCohomologyMapR (F.space (r + 1)) (F.base (r + 1)) (d + r) (levelDelta f cE hF d r hr x) =
      reducedCohomologyMap (kanHofibRFiberIncl (f.level (r + 1)) (f.level_base (r + 1))) (hofibRFiberIncl_base f (r + 1)) (d + r) x :=
  (levelLoopEquiv (cE := cE) hF d r hr).apply_symm_apply _

private lemma levelDelta_exact {E F : KanSpectrum} (f : KanSpectrumMap E F) {cE cF : ℕ}
    (hE : HasLinearConnectivity E cE) (hF : HasLinearConnectivity F cF)
    (d r : ℕ) (hr : serreThreshold cE cF d ≤ r) :
    let p := kanSpectrumHofibProj f
    LinearMap.range (reducedCohomologyMap (f.level (r + 1)) (f.level_base (r + 1)) (d + (r + 1))) =
      LinearMap.ker (reducedCohomologyMap (p.level (r + 1)) (p.level_base (r + 1)) (d + (r + 1))) ∧
    LinearMap.range (reducedCohomologyMap (p.level (r + 1)) (p.level_base (r + 1)) (d + r)) =
      LinearMap.ker (levelDelta f cE hF d r hr) ∧
    LinearMap.range (levelDelta f cE hF d r hr) =
      LinearMap.ker (reducedCohomologyMap (f.level (r + 1)) (f.level_base (r + 1)) (d + (r + 1))) := by
  intro p; let H := kanSpectrumHofib f; let k := (r + 1) - max cE cF
  have hk : 2 ≤ k := by unfold k serreThreshold at *; omega
  have hEr : ∀ j < k, Subsingleton (kanPi (E.space (r + 1)) (E.base (r + 1)) j) := fun j hj => hE (r + 1) j (by omega)
  have hFr : ∀ j < k, Subsingleton (kanPi (F.space (r + 1)) (F.base (r + 1)) j) := fun j hj => hF (r + 1) j (by omega)
  have ⟨hLpi, hLcoh, _⟩ := levelLoopPath_vanish (F.base (r + 1)) hk hFr
  have : Fibration (p.level (r + 1)) := inferInstanceAs (Fibration (kanHofibRProj (f.level (r + 1)) (F.base (r + 1))))
  let iso := kanLoopRIsoHofibRFiber (f.level (r + 1)) (f.level_base (r + 1))
  let f₀H : (kanFiber (p.level (r + 1)) (E.base (r + 1)) : SSet.{0}) _⦋0⦌ :=
    iso.hom.app (op ⦋0⦌) (kanLoopRBase (F.space (r + 1)) (F.base (r + 1)))
  have hFH0 : Subsingleton (kanPi (kanFiber (p.level (r + 1)) (E.base (r + 1))) f₀H 0) :=
    kanPi_subsingleton_of_iso iso.symm (ConcreteCategory.congr_hom (NatTrans.congr_app iso.hom_inv_id (op ⦋0⦌)) _) (hLpi 0 (by omega))
  have hFH : ∀ q, 0 < q → q < k - 1 → Subsingleton (Mod2CapProduct.Cohomology (kanFiber (p.level (r + 1)) (E.base (r + 1)) : SSet.{0}) q) :=
    fun q hq0 hqk => (cohomologyEquivOfIso iso q).toEquiv.subsingleton_congr.mpr (hLcoh q hq0 hqk)
  have hm1 : 1 ≤ d + r := by unfold serreThreshold at hr; omega
  have hmk : d + r + 1 < 2 * k - 1 := by unfold k serreThreshold at *; omega
  let eLoop := levelLoopEquiv (cE := cE) hF d r hr
  let τH := serreTransgression (p.level (r + 1)) (E.base (r + 1)) hk hEr f₀H hFH0 hFH hm1 (by omega)
  have hnat : ∀ y : ReducedCohomology (F.space (r + 1)) (F.base (r + 1)) (d + (r + 1)),
      τH (Mod2CapProduct.cohomologyMap iso.inv (d + r) (reducedToMod2 _ _ (d + r) (eLoop y))) =
      reducedToMod2 (E.space (r + 1)) (E.base (r + 1)) (d + (r + 1))
        (reducedCohomologyMap (f.level (r + 1)) (f.level_base (r + 1)) (d + (r + 1)) y) := fun y => by
    have htrH := isTransgression_natural (p₁ := p.level (r + 1)) (p₂ := kanPathProjR (F.space (r + 1)) (F.base (r + 1)))
      (ssetPullbackSnd (f.level (r + 1)) (kanPathProjR (F.space (r + 1)) (F.base (r + 1)))) (f.level (r + 1))
      (by ext q z; exact z.2.symm) (f.level_base (r + 1)) iso.inv rfl
      (loopCohomologyMapR_isTransgression (F.space (r + 1)) (F.base (r + 1)) (d + r) y)
    rw [reducedToMod2_natural]
    exact (serreTransgression_unique (p.level (r + 1)) (E.base (r + 1)) hk hEr f₀H hFH0 hFH hm1 (by omega) htrH).symm
  have hredE := reducedToMod2_bijective_of_pos (E.space (r + 1)) (E.base (r + 1)) (show 1 ≤ d + (r + 1) by omega)
  have hredH := reducedToMod2_bijective_of_pos (H.space (r + 1)) (H.base (r + 1)) hm1
  have hredL := reducedToMod2_bijective_of_pos (kanLoopSpaceR (F.space (r + 1)) (F.base (r + 1))) (kanLoopRBase (F.space (r + 1)) (F.base (r + 1))) hm1
  have hfib_nat : ∀ w : ReducedCohomology (H.space (r + 1)) (H.base (r + 1)) (d + r),
      reducedToMod2 (kanLoopSpaceR (F.space (r + 1)) (F.base (r + 1))) (kanLoopRBase (F.space (r + 1)) (F.base (r + 1))) (d + r)
        (reducedCohomologyMap (kanHofibRFiberIncl (f.level (r + 1)) (f.level_base (r + 1))) (hofibRFiberIncl_base f (r + 1)) (d + r) w) =
      Mod2CapProduct.cohomologyMap iso.hom (d + r) (Mod2CapProduct.cohomologyMap (fiberSubcomplex (p.level (r + 1)) (E.base (r + 1))).ι (d + r)
        (reducedToMod2 (H.space (r + 1)) (H.base (r + 1)) (d + r) w)) := fun w =>
    (reducedToMod2_natural (kanHofibRFiberIncl (f.level (r + 1)) (f.level_base (r + 1))) (hofibRFiberIncl_base f (r + 1)) (d + r) w).trans
      (Quotient.inductionOn' (reducedToMod2 (H.space (r + 1)) (H.base (r + 1)) (d + r) w) fun _ => rfl)
  refine ⟨?_, ?_, ?_⟩
  · ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker]
    have hker : reducedCohomologyMap (p.level (r + 1)) (p.level_base (r + 1)) (d + (r + 1)) x = 0 ↔
        reducedToMod2 (E.space (r + 1)) (E.base (r + 1)) (d + r + 1) x ∈ LinearMap.ker (Mod2CapProduct.cohomologyMap (p.level (r + 1)) (d + r + 1)) := by
      rw [LinearMap.mem_ker, ← reducedToMod2_natural (p.level (r + 1)) (p.level_base (r + 1)) (d + r + 1) x]
      exact ⟨fun h => (congrArg (reducedToMod2 _ _ (d + r + 1)) h).trans (map_zero _), fun h => reducedToMod2_injective _ _ _ (h.trans (map_zero _).symm)⟩
    rw [hker, serre_exact_at_base (p.level (r + 1)) (E.base (r + 1)) hk hEr f₀H hFH0 hFH hm1 (by omega)]
    refine ⟨fun ⟨y, hy⟩ => hy ▸ ⟨Mod2CapProduct.cohomologyMap iso.inv (d + r) (reducedToMod2 _ _ (d + r) (eLoop y)), hnat y⟩, fun ⟨u, hu⟩ => ?_⟩
    obtain ⟨u', hu'⟩ := hredL.2 (Mod2CapProduct.cohomologyMap iso.hom (d + r) u)
    obtain ⟨y, rfl⟩ := eLoop.surjective u'
    exact ⟨y, hredE.1 ((hnat y).symm.trans (hu' ▸ (congrArg τH ((cohomologyEquivOfIso iso (d + r)).symm_apply_apply u)).trans hu))⟩
  · ext w; simp only [LinearMap.mem_range]
    have hker : w ∈ LinearMap.ker (levelDelta f cE hF d r hr) ↔
        reducedToMod2 (H.space (r + 1)) (H.base (r + 1)) (d + r) w ∈ LinearMap.ker (Mod2CapProduct.cohomologyMap (fiberSubcomplex (p.level (r + 1)) (E.base (r + 1))).ι (d + r)) := by
      rw [LinearMap.mem_ker, LinearMap.mem_ker, ← eLoop.map_eq_zero_iff]
      change loopCohomologyMapR (F.space (r + 1)) (F.base (r + 1)) (d + r) (levelDelta f cE hF d r hr w) = 0 ↔ _
      rw [levelDelta_spec f cE hF d r hr w, ← (LinearEquiv.ofBijective _ hredL).map_eq_zero_iff]
      change reducedToMod2 _ _ (d + r) (reducedCohomologyMap (kanHofibRFiberIncl (f.level (r + 1)) (f.level_base (r + 1))) (hofibRFiberIncl_base f (r + 1)) (d + r) w) = 0 ↔ _
      rw [hfib_nat w]; exact (cohomologyEquivOfIso iso (d + r)).map_eq_zero_iff
    rw [hker, ← serre_exact_at_total (p.level (r + 1)) (E.base (r + 1)) hk hEr f₀H hFH0 hFH hm1 (by omega)]
    exact ⟨fun ⟨x, hx⟩ => hx ▸ ⟨reducedToMod2 (E.space (r + 1)) (E.base (r + 1)) (d + r) x, (reducedToMod2_natural _ _ _ x).symm⟩,
      fun ⟨x', hx'⟩ => let ⟨x, hx⟩ := (reducedToMod2_bijective_of_pos (E.space (r + 1)) (E.base (r + 1)) hm1).2 x'
        ⟨x, hredH.1 ((reducedToMod2_natural _ _ _ x).trans (hx.symm ▸ hx'))⟩⟩
  · ext y; simp only [LinearMap.mem_range, LinearMap.mem_ker]
    have hker : reducedCohomologyMap (f.level (r + 1)) (f.level_base (r + 1)) (d + (r + 1)) y = 0 ↔
        Mod2CapProduct.cohomologyMap iso.inv (d + r) (reducedToMod2 _ _ (d + r) (eLoop y)) ∈ LinearMap.ker τH := by
      change _ = 0 ↔ τH _ = 0; rw [hnat y]
      exact ⟨fun h => (congrArg (reducedToMod2 _ _ (d + (r + 1))) h).trans (map_zero _), fun h => hredE.1 (h.trans (map_zero _).symm)⟩
    rw [hker, ← serre_exact_at_fiber (p.level (r + 1)) (E.base (r + 1)) hk hEr f₀H hFH0 hFH hm1 (by omega)]
    refine ⟨fun ⟨w, hw⟩ => hw ▸ ⟨reducedToMod2 (H.space (r + 1)) (H.base (r + 1)) (d + r) w,
        ((congrArg (fun z => Mod2CapProduct.cohomologyMap iso.inv (d + r) (reducedToMod2 _ _ (d + r) z)) (levelDelta_spec f cE hF d r hr w)).trans
          ((congrArg (Mod2CapProduct.cohomologyMap iso.inv (d + r)) (hfib_nat w)).trans ((cohomologyEquivOfIso iso (d + r)).symm_apply_apply _))).symm⟩,
      fun ⟨w', hw'⟩ => let ⟨w, hw⟩ := hredH.2 w'
        ⟨w, eLoop.injective (hredL.1 ((cohomologyEquivOfIso iso (d + r)).symm.injective
          ((congrArg (fun z => Mod2CapProduct.cohomologyMap iso.inv (d + r) (reducedToMod2 _ _ (d + r) z)) (levelDelta_spec f cE hF d r hr w)).trans
            ((congrArg (Mod2CapProduct.cohomologyMap iso.inv (d + r)) (hfib_nat w)).trans
              (((cohomologyEquivOfIso iso (d + r)).symm_apply_apply _).trans (hw.symm ▸ hw'))))))⟩⟩

private lemma levelDelta_sq {E F : KanSpectrum} (f : KanSpectrumMap E F) (cE : ℕ) {cF : ℕ}
    (hF : HasLinearConnectivity F cF) (d k r : ℕ) (hr : serreThreshold cE cF (d + k) ≤ r)
    (w : ReducedCohomology ((kanSpectrumHofib f).space (r + 1)) ((kanSpectrumHofib f).base (r + 1)) (d + r)) :
    levelDelta f cE hF (d + k) r hr (gradCast (by omega) (reducedSq _ _ (d + r) k w)) =
      gradCast (by omega) (reducedSq (F.space (r + 1)) (F.base (r + 1)) (d + (r + 1)) k
        (levelDelta f cE hF d r (by unfold serreThreshold at hr ⊢; omega) w)) := by
  have hr_d : serreThreshold cE cF d ≤ r := by unfold serreThreshold at hr ⊢; omega
  apply (levelLoopEquiv (cE := cE) hF (d + k) r hr).injective; apply reducedToMod2_injective
  let k0 := (r + 1) - max cE cF
  have hk0 : 2 ≤ k0 := by unfold k0 serreThreshold at *; omega
  have hFr : ∀ j < k0, Subsingleton (kanPi (F.space (r + 1)) (F.base (r + 1)) j) := fun j hj => hF (r + 1) j (by omega)
  have ⟨hLpi, hLcoh, hPcoh⟩ := levelLoopPath_vanish (F.base (r + 1)) hk0 hFr
  have hm1 : 1 ≤ (d + k) + r := by unfold serreThreshold at hr; omega
  have hmk : (d + k) + r + 1 < 2 * k0 - 1 := by unfold k0 serreThreshold at *; omega
  let τP := serreTransgression (kanPathProjR (F.space (r + 1)) (F.base (r + 1))) (F.base (r + 1))
    hk0 hFr (kanLoopRBase (F.space (r + 1)) (F.base (r + 1))) (hLpi 0 (by omega)) hLcoh hm1 (by omega)
  have hτP_inj : Function.Injective τP := LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun u hu => by
    rw [← serre_exact_at_fiber (kanPathProjR (F.space (r + 1)) (F.base (r + 1))) (F.base (r + 1))
      hk0 hFr (kanLoopRBase (F.space (r + 1)) (F.base (r + 1))) (hLpi 0 (by omega)) hLcoh hm1 (by omega)] at hu
    rcases hu with ⟨z, rfl⟩; rw [(hPcoh _ hm1).elim z 0, map_zero]; exact Submodule.zero_mem _)
  apply hτP_inj
  have htr2 := loopCohomologyMapR_isTransgression (F.space (r + 1)) (F.base (r + 1)) ((d + k) + r)
    (gradCast (by omega) (reducedSq (F.space (r + 1)) (F.base (r + 1)) (d + (r + 1)) k (levelDelta f cE hF d r hr_d w)))
  have hR := serreTransgression_unique (kanPathProjR (F.space (r + 1)) (F.base (r + 1))) (F.base (r + 1))
    hk0 hFr (kanLoopRBase (F.space (r + 1)) (F.base (r + 1))) (hLpi 0 (by omega)) hLcoh hm1 (by omega) htr2
  have htrSq := (loopCohomologyMapR_isTransgression (F.space (r + 1)) (F.base (r + 1)) (d + r) (levelDelta f cE hF d r hr_d w)).sq k
  have hL_eq : (d + r) + k = (d + k) + r := by omega
  have hL_tr : IsTransgression (kanPathProjR (F.space (r + 1)) (F.base (r + 1))) (F.base (r + 1)) ((d + k) + r)
      (reducedToMod2 (kanLoopSpaceR (F.space (r + 1)) (F.base (r + 1))) (kanLoopRBase (F.space (r + 1)) (F.base (r + 1))) ((d + k) + r)
        (loopCohomologyMapR (F.space (r + 1)) (F.base (r + 1)) ((d + k) + r)
          (levelDelta f cE hF (d + k) r hr (gradCast hL_eq (reducedSq _ _ (d + r) k w)))))
      (reducedToMod2 (F.space (r + 1)) (F.base (r + 1)) ((d + k) + (r + 1))
        (gradCast (by omega) (reducedSq (F.space (r + 1)) (F.base (r + 1)) (d + (r + 1)) k (levelDelta f cE hF d r hr_d w)))) := by
    have hmc : ∀ {a b : ℕ} (h : a = b) (z : ReducedCohomology ((kanSpectrumHofib f).space (r + 1)) ((kanSpectrumHofib f).base (r + 1)) a),
        reducedCohomologyMap (kanHofibRFiberIncl (f.level (r + 1)) (f.level_base (r + 1))) (hofibRFiberIncl_base f (r + 1)) b (gradCast h z) =
          gradCast h (reducedCohomologyMap (kanHofibRFiberIncl (f.level (r + 1)) (f.level_base (r + 1))) (hofibRFiberIncl_base f (r + 1)) a z) := by
      rintro _ _ rfl _; rfl
    have hLHS : reducedToMod2 (kanLoopSpaceR (F.space (r + 1)) (F.base (r + 1))) (kanLoopRBase (F.space (r + 1)) (F.base (r + 1))) ((d + k) + r)
        (loopCohomologyMapR (F.space (r + 1)) (F.base (r + 1)) ((d + k) + r)
          (levelDelta f cE hF (d + k) r hr (gradCast hL_eq (reducedSq _ _ (d + r) k w)))) =
        TransgressionSS.cohomologyCast _ hL_eq (ssetSq _ (d + r) k
          (reducedToMod2 _ _ (d + r) (loopCohomologyMapR (F.space (r + 1)) (F.base (r + 1)) (d + r) (levelDelta f cE hF d r hr_d w)))) := by
      rw [levelDelta_spec f cE hF (d + k) r hr]
      have h1 : reducedCohomologyMap (kanHofibRFiberIncl (f.level (r + 1)) (f.level_base (r + 1))) (hofibRFiberIncl_base f (r + 1)) ((d + k) + r)
          (gradCast hL_eq (reducedSq ((kanSpectrumHofib f).space (r + 1)) ((kanSpectrumHofib f).base (r + 1)) (d + r) k w)) =
        gradCast hL_eq (reducedSq _ _ (d + r) k (loopCohomologyMapR (F.space (r + 1)) (F.base (r + 1)) (d + r) (levelDelta f cE hF d r hr_d w))) := by
        rw [hmc hL_eq, levelDelta_spec f cE hF d r hr_d w]; congr 1
        exact reducedCohomologyMap_sq (kanHofibRFiberIncl (f.level (r + 1)) (f.level_base (r + 1))) (hofibRFiberIncl_base f (r + 1)) (d + r) k w
      exact (congrArg (reducedToMod2 _ _ ((d + k) + r)) h1).trans
        ((reducedToMod2_gradCast _ _ hL_eq _).trans (congrArg _ (reducedToMod2_sq _ _ (d + r) k _)))
    rw [hLHS, reducedToMod2_gradCast, reducedToMod2_sq]
    have hcastTr : ∀ {q₁ q₂ : ℕ} (hq : q₁ = q₂)
        (x : Mod2CapProduct.Cohomology (kanLoopSpaceR (F.space (r + 1)) (F.base (r + 1))) q₁)
        (y : Mod2CapProduct.Cohomology (F.space (r + 1)) (q₁ + 1)),
        IsTransgression (kanPathProjR (F.space (r + 1)) (F.base (r + 1))) (F.base (r + 1)) q₁ x y →
        IsTransgression (kanPathProjR (F.space (r + 1)) (F.base (r + 1))) (F.base (r + 1)) q₂
          (TransgressionSS.cohomologyCast _ hq x) (TransgressionSS.cohomologyCast _ (congrArg (· + 1) hq) y) := by
      rintro _ _ rfl _ _ h; exact h
    have h1 := hcastTr hL_eq _ _ htrSq
    have hcast_trans : ∀ {a b c : ℕ} (h1 : a = b) (h2 : b = c) (z : Mod2CapProduct.Cohomology (F.space (r + 1)) a),
        TransgressionSS.cohomologyCast (F.space (r + 1)) h2 (TransgressionSS.cohomologyCast (F.space (r + 1)) h1 z) =
          TransgressionSS.cohomologyCast (F.space (r + 1)) (h1.trans h2) z := by rintro _ _ _ rfl rfl _; rfl
    rw [hcast_trans] at h1; exact h1
  exact (serreTransgression_unique (kanPathProjR (F.space (r + 1)) (F.base (r + 1))) (F.base (r + 1))
    hk0 hFr (kanLoopRBase (F.space (r + 1)) (F.base (r + 1))) (hLpi 0 (by omega)) hLcoh hm1 (by omega) hL_tr).symm.trans hR

private lemma levelDelta_compat {E F : KanSpectrum} (f : KanSpectrumMap E F) (cE : ℕ) {cF : ℕ}
    (hF : HasLinearConnectivity F cF) (d r : ℕ) (hr : serreThreshold cE cF d ≤ r)
    (c : ReducedCohomology ((kanSpectrumHofib f).space (r + 2)) ((kanSpectrumHofib f).base (r + 2)) (d + (r + 1))) :
    seqLoopCohStep F.space F.base F.structMap F.structMap_base d (r + 1)
        (levelDelta f cE hF d (r + 1) (Nat.le_succ_of_le hr) c) =
      levelDelta f cE hF d r hr
        (seqLoopCohStep (shiftSpectrum (kanSpectrumHofib f)).space (shiftSpectrum (kanSpectrumHofib f)).base
          (shiftSpectrum (kanSpectrumHofib f)).structMap (shiftSpectrum (kanSpectrumHofib f)).structMap_base d r c) := by
  apply (levelLoopEquiv (cE := cE) hF d r hr).injective
  have hspecR := levelDelta_spec f cE hF d r hr (seqLoopCohStep (shiftSpectrum (kanSpectrumHofib f)).space
    (shiftSpectrum (kanSpectrumHofib f)).base (shiftSpectrum (kanSpectrumHofib f)).structMap
    (shiftSpectrum (kanSpectrumHofib f)).structMap_base d r c)
  have hspecL := levelDelta_spec f cE hF d (r + 1) (Nat.le_succ_of_le hr) c
  have hcomm := loopCohomologyMapR_comm_step (f.level (r + 1)) (f.level_base (r + 1))
    (f.level (r + 2)) (f.level_base (r + 2)) (E.structMap (r + 1)) (E.structMap_base (r + 1))
    (F.structMap (r + 1)) (F.structMap_base (r + 1)) (f.comm (r + 1)) (d + r) c
    (levelDelta f cE hF d (r + 1) (Nat.le_succ_of_le hr) c) hspecL.symm
  exact hcomm.symm.trans hspecR.symm

private def deltaShiftTail {E F : KanSpectrum} (f : KanSpectrumMap E F) (cE : ℕ) {cF : ℕ}
    (hF : HasLinearConnectivity F cF) (d : ℕ)
    (c : (kanSpectrumMod2Cohomology (shiftSpectrum (kanSpectrumHofib f))).carrier d) :
    ∀ r, serreThreshold cE cF d + 1 ≤ r → ReducedCohomology (F.space r) (F.base r) (d + r) :=
  fun r hr => match r, hr with
    | 0, hr => absurd hr (Nat.not_succ_le_zero _)
    | r' + 1, hr => levelDelta f cE hF d r' (Nat.le_of_succ_le_succ hr) (c.1 r')

/-- Degree-0 connecting `AHom` `δ_shift : H^*(shiftSpectrum (hofib f); 𝔽₂) → H^*(F; 𝔽₂)`
commuting with the full mod-2 Steenrod algebra `𝒜` (valid in every degree `d : ℕ`, including `0`). -/
def kanSpectrumHofibDeltaShift {E F : KanSpectrum} (f : KanSpectrumMap E F) {cE cF : ℕ}
    (hE : HasLinearConnectivity E cE) (hF : HasLinearConnectivity F cF) :
    AHom (kanSpectrumMod2Cohomology (shiftSpectrum (kanSpectrumHofib f))) (kanSpectrumMod2Cohomology F) :=
  let _ := hE
  let stepF (d : ℕ) := seqLoopCohStep F.space F.base F.structMap F.structMap_base d
  let toFunD (d : ℕ) : (kanSpectrumMod2Cohomology (shiftSpectrum (kanSpectrumHofib f))).carrier d →ₗ[ZMod 2]
      (kanSpectrumMod2Cohomology F).carrier d :=
    { toFun := fun c =>
        ⟨extendTail (serreThreshold cE cF d + 1) (stepF d) (deltaShiftTail f cE hF d c), fun n =>
          extendTail_compat (serreThreshold cE cF d + 1) (stepF d) (deltaShiftTail f cE hF d c) (fun r hr =>
            match r, hr with
            | 0, hr => absurd hr (Nat.not_succ_le_zero _)
            | r' + 1, hr => (levelDelta_compat f cE hF d r' (Nat.le_of_succ_le_succ hr) (c.1 (r' + 1))).trans
                (congrArg (levelDelta f cE hF d r' (Nat.le_of_succ_le_succ hr)) (c.2 r'))) n⟩
      map_add' := fun c₁ c₂ => Subtype.ext (funext fun n => by
        have h : deltaShiftTail f cE hF d (c₁ + c₂) = fun r hr => deltaShiftTail f cE hF d c₁ r hr + deltaShiftTail f cE hF d c₂ r hr :=
          funext fun r => funext fun hr => Nat.casesOn r (fun hr => absurd hr (Nat.not_succ_le_zero _))
            (fun r' hr => (levelDelta f cE hF d r' (Nat.le_of_succ_le_succ hr)).map_add (c₁.1 r') (c₂.1 r')) hr
        change extendTail _ (stepF d) (deltaShiftTail f cE hF d (c₁ + c₂)) n = _
        rw [h]; exact extendTail_add _ (stepF d) (deltaShiftTail f cE hF d c₁) (deltaShiftTail f cE hF d c₂) n)
      map_smul' := fun s c => Subtype.ext (funext fun n => by
        have h : deltaShiftTail f cE hF d (s • c) = fun r hr => s • deltaShiftTail f cE hF d c r hr :=
          funext fun r => funext fun hr => Nat.casesOn r (fun hr => absurd hr (Nat.not_succ_le_zero _))
            (fun r' hr => (levelDelta f cE hF d r' (Nat.le_of_succ_le_succ hr)).map_smul s (c.1 r')) hr
        change extendTail _ (stepF d) (deltaShiftTail f cE hF d (s • c)) n = _
        rw [h]; exact extendTail_smul _ (stepF d) s (deltaShiftTail f cE hF d c) n) }
  aHomOfActSq toFunD fun k q c => by
    have hsqH : (kanSpectrumMod2Cohomology (shiftSpectrum (kanSpectrumHofib f))).actSq k q c =
        seqLoopSq (shiftSpectrum (kanSpectrumHofib f)).space (shiftSpectrum (kanSpectrumHofib f)).base
          (shiftSpectrum (kanSpectrumHofib f)).structMap (shiftSpectrum (kanSpectrumHofib f)).structMap_base q k c := gradedAModuleOfSq_actSq _ _ _ _ k q c
    have hsqF : (kanSpectrumMod2Cohomology F).actSq k q (toFunD q c) =
        seqLoopSq F.space F.base F.structMap F.structMap_base q k (toFunD q c) := gradedAModuleOfSq_actSq _ _ _ _ k q (toFunD q c)
    rw [hsqH, hsqF]; apply Subtype.ext; funext n
    refine compat_eq_of_ge (stepF (q + k)) (fun m => (toFunD (q + k) _).2 m)
      (fun m => (seqLoopSq F.space F.base F.structMap F.structMap_base q k (toFunD q c)).2 m) (serreThreshold cE cF (q + k) + 1) (fun r hr => ?_) n
    obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
    have hr_q : serreThreshold cE cF q + 1 ≤ r' + 1 := by unfold serreThreshold at hr ⊢; omega
    change extendTail (serreThreshold cE cF (q + k) + 1) (stepF (q + k)) (deltaShiftTail f cE hF (q + k) (seqLoopSq _ _ _ _ q k c)) (r' + 1) =
      gradCast (show (q + (r' + 1)) + k = (q + k) + (r' + 1) by omega)
        (reducedSq (F.space (r' + 1)) (F.base (r' + 1)) (q + (r' + 1)) k (extendTail (serreThreshold cE cF q + 1) (stepF q) (deltaShiftTail f cE hF q c) (r' + 1)))
    rw [extendTail_of_ge _ _ _ (r' + 1) hr, extendTail_of_ge _ _ _ (r' + 1) hr_q]
    exact levelDelta_sq f cE hF q k r' (Nat.le_of_succ_le_succ hr) (c.1 r')

private lemma kanSpectrumHofibDeltaShift_apply_of_ge {E F : KanSpectrum} (f : KanSpectrumMap E F)
    {cE cF : ℕ} (hE : HasLinearConnectivity E cE) (hF : HasLinearConnectivity F cF) (d n : ℕ) (hn : serreThreshold cE cF d ≤ n)
    (w : (kanSpectrumMod2Cohomology (shiftSpectrum (kanSpectrumHofib f))).carrier d) :
    ((kanSpectrumHofibDeltaShift f hE hF).toFun d w).1 (n + 1) = levelDelta f cE hF d n hn (w.1 n) := by
  unfold kanSpectrumHofibDeltaShift aHomOfActSq
  exact extendTail_of_ge (M := fun k => ReducedCohomology (F.space k) (F.base k) (d + k))
    (serreThreshold cE cF d + 1) (seqLoopCohStep F.space F.base F.structMap F.structMap_base d) (deltaShiftTail f cE hF d w) (n + 1) (Nat.succ_le_succ hn)
lemma kanSpectrumHofibDeltaShift_loop_spec {E F : KanSpectrum} (f : KanSpectrumMap E F) {cE cF : ℕ} (hE : HasLinearConnectivity E cE) (hF : HasLinearConnectivity F cF) (d n : ℕ) (hn : serreThreshold cE cF d ≤ n) (w : (kanSpectrumMod2Cohomology (shiftSpectrum (kanSpectrumHofib f))).carrier d) :
    loopCohomologyMapR (F.space (n + 1)) (F.base (n + 1)) (d + n) (((kanSpectrumHofibDeltaShift f hE hF).toFun d w).1 (n + 1)) = reducedCohomologyMap (kanHofibRFiberIncl (f.level (n + 1)) (f.level_base (n + 1))) (by apply Subtype.ext; exact Prod.ext (KanLoop.constSimplex_zero _ _) rfl) (d + n) (w.1 n) := by
  rw [kanSpectrumHofibDeltaShift_apply_of_ge f hE hF d n hn w]; exact levelDelta_spec f cE hF d n hn (w.1 n)
/-- Degree-`+1` connecting `AHom` `δ : Σ H^*(hofib f; 𝔽₂) → H^*(F; 𝔽₂)` commuting with `𝒜`. -/
def kanSpectrumHofibDelta {E F : KanSpectrum} (f : KanSpectrumMap E F) {cE cF : ℕ}
    (hE : HasLinearConnectivity E cE) (hF : HasLinearConnectivity F cF) :
    AHom (suspendA 1 (kanSpectrumMod2Cohomology (kanSpectrumHofib f))) (kanSpectrumMod2Cohomology F) :=
  (kanSpectrumHofibDeltaShift f hE hF).comp (suspendToShiftHom (kanSpectrumHofib f))

end ConnectingAHoms

/-! ### 2. Full 3-Position Stable Mod-2 Cohomology LES and Adams-Step Splitting -/

section StableLES

private def shiftStep (X : KanSpectrum) (d n : ℕ) :
    ReducedCohomology (X.space (n + 2)) (X.base (n + 2)) (d + (n + 1)) →ₗ[ZMod 2]
      ReducedCohomology (X.space (n + 1)) (X.base (n + 1)) (d + n) :=
  seqLoopCohStep (shiftSpectrum X).space (shiftSpectrum X).base (shiftSpectrum X).structMap (shiftSpectrum X).structMap_base d n

private lemma reducedCohomologyMap_seqLoopCohStep {A B : KanSpectrum} (g : KanSpectrumMap A B)
    (d n : ℕ) (a : ReducedCohomology (B.space (n + 1)) (B.base (n + 1)) (d + (n + 1))) :
    reducedCohomologyMap (g.level n) (g.level_base n) (d + n)
        (seqLoopCohStep B.space B.base B.structMap B.structMap_base d n a) =
      seqLoopCohStep A.space A.base A.structMap A.structMap_base d n
        (reducedCohomologyMap (g.level (n + 1)) (g.level_base (n + 1)) (d + (n + 1)) a) := by
  have hcomp_map : ∀ {X Y Z : SSet.{0}} (g₁ : X ⟶ Y) (g₂ : Y ⟶ Z) {a₀ b₀ c₀}
      (hg₁ : g₁.app (op ⦋0⦌) a₀ = b₀) (hg₂ : g₂.app (op ⦋0⦌) b₀ = c₀) (m : ℕ) (z : ReducedCohomology Z c₀ m),
      reducedCohomologyMap g₁ hg₁ m (reducedCohomologyMap g₂ hg₂ m z) =
        reducedCohomologyMap (g₁ ≫ g₂) (by change g₂.app _ (g₁.app _ a₀) = _; rw [hg₁, hg₂]) m z := by
    intro _ _ _ _ _ _ _ _ _ _ _ z; exact Submodule.Quotient.induction_on _ z fun _ => rfl
  have hloop_nat : ∀ (m : ℕ) (z : ReducedCohomology (B.space (n + 1)) (B.base (n + 1)) (m + 1)),
      reducedCohomologyMap (kanLoopMap (g.level (n + 1)) (g.level_base (n + 1)))
        (by apply Subtype.ext; exact map_constSimplex (g.level (n + 1)) (g.level_base (n + 1)) 1) m
        (loopCohomologyMap (B.space (n + 1)) (B.base (n + 1)) m z) =
      loopCohomologyMap (A.space (n + 1)) (A.base (n + 1)) m
        (reducedCohomologyMap (g.level (n + 1)) (g.level_base (n + 1)) (m + 1) z) :=
    fun _ z => Submodule.Quotient.induction_on _ z fun _ => rfl
  change reducedCohomologyMap (g.level n) (g.level_base n) (d + n)
      (reducedCohomologyMap (B.structMap n) (B.structMap_base n) (d + n)
        (loopCohomologyMap (B.space (n + 1)) (B.base (n + 1)) (d + n) a)) =
    reducedCohomologyMap (A.structMap n) (A.structMap_base n) (d + n)
      (loopCohomologyMap (A.space (n + 1)) (A.base (n + 1)) (d + n)
        (reducedCohomologyMap (g.level (n + 1)) (g.level_base (n + 1)) (d + n + 1) a))
  rw [← hloop_nat (d + n) a]
  refine (hcomp_map (g.level n) (B.structMap n) (g.level_base n) (B.structMap_base n) (d + n) _).trans ?_
  refine Eq.trans ?_ (hcomp_map (A.structMap n) (kanLoopMap (g.level (n + 1)) (g.level_base (n + 1)))
    (A.structMap_base n) (by apply Subtype.ext; exact map_constSimplex (g.level (n + 1)) (g.level_base (n + 1)) 1) (d + n) _).symm
  have heq_f : ∀ {g₁ g₂ : A.space n ⟶ kanLoopSpace (B.space (n + 1)) (B.base (n + 1))} (_ : g₁ = g₂)
      {hg₁ : g₁.app (op ⦋0⦌) (A.base n) = kanLoopBase (B.space (n + 1)) (B.base (n + 1))}
      {hg₂ : g₂.app (op ⦋0⦌) (A.base n) = kanLoopBase (B.space (n + 1)) (B.base (n + 1))}
      (z : ReducedCohomology (kanLoopSpace (B.space (n + 1)) (B.base (n + 1))) (kanLoopBase (B.space (n + 1)) (B.base (n + 1))) (d + n)),
      reducedCohomologyMap g₁ hg₁ (d + n) z = reducedCohomologyMap g₂ hg₂ (d + n) z := by rintro _ _ rfl _ _ _; rfl
  exact heq_f (g.comm n).symm _

variable {E F : KanSpectrum} (f : KanSpectrumMap E F) {cE cF : ℕ}
  (hE : HasLinearConnectivity E cE) (hF : HasLinearConnectivity F cF)

include hE hF in
/-- **Exactness at `H^d(E; 𝔽₂)`:** `im(f^*) = ker(p^*)` for every `d : ℕ`. -/
theorem kanSpectrumCohomology_exact_at_source
    (hfinF : ∀ r q, q < 2 * (r + 2) → Module.Finite (ZMod 2) (ReducedCohomology (F.space (r + 2)) (F.base (r + 2)) q)) (d : ℕ) :
    LinearMap.range ((kanSpectrumMod2CohomologyMap f).toFun d) =
      LinearMap.ker ((kanSpectrumMod2CohomologyMap (kanSpectrumHofibProj f)).toFun d) := by
  ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker]; constructor
  · rintro ⟨y, rfl⟩; apply Subtype.ext; funext r
    refine compat_eq_of_ge (seqLoopCohStep (kanSpectrumHofib f).space (kanSpectrumHofib f).base
      (kanSpectrumHofib f).structMap (kanSpectrumHofib f).structMap_base d)
      (fun n => (((kanSpectrumMod2CohomologyMap (kanSpectrumHofibProj f)).toFun d ((kanSpectrumMod2CohomologyMap f).toFun d y)).2 n))
      (fun _ => map_zero _) (serreThreshold cE cF d + 1) (fun n hn => ?_) r
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    have hmem : reducedCohomologyMap (f.level (n' + 1)) (f.level_base (n' + 1)) (d + (n' + 1)) (y.1 (n' + 1)) ∈
        LinearMap.range (reducedCohomologyMap (f.level (n' + 1)) (f.level_base (n' + 1)) (d + (n' + 1))) := ⟨y.1 (n' + 1), rfl⟩
    rw [(levelDelta_exact f hE hF d n' (by omega)).1] at hmem; exact hmem
  · intro hx; let R := serreThreshold cE cF d + 1
    obtain ⟨y, hy, hfy⟩ := invLimit_exact_of_finite
      (A := fun n => ReducedCohomology (F.space n) (F.base n) (d + n))
      (B := fun n => ReducedCohomology (E.space n) (E.base n) (d + n))
      (C := fun n => ReducedCohomology ((kanSpectrumHofib f).space n) ((kanSpectrumHofib f).base n) (d + n))
      (seqLoopCohStep F.space F.base F.structMap F.structMap_base d)
      (seqLoopCohStep E.space E.base E.structMap E.structMap_base d) R
      (fun n _ => reducedCohomologyMap (f.level n) (f.level_base n) (d + n))
      (fun n _ => reducedCohomologyMap ((kanSpectrumHofibProj f).level n) ((kanSpectrumHofibProj f).level_base n) (d + n))
      (fun n _ a => reducedCohomologyMap_seqLoopCohStep f d n a)
      (fun n hn => by obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩; exact (levelDelta_exact f hE hF d n' (by omega)).1)
      (fun n hn => by obtain ⟨r', rfl⟩ : ∃ r', n = r' + 2 := ⟨n - 2, by dsimp only [R, serreThreshold] at hn; omega⟩; have := hfinF r' (d + (r' + 2)) (by dsimp only [R, serreThreshold] at hn; omega); exact Module.finite_of_finite (ZMod 2))
      x.1 (fun n => x.2 n) (fun n _ => by change reducedCohomologyMap _ _ _ (x.1 n) = 0; exact congrFun (congrArg Subtype.val hx) n)
    refine ⟨⟨y, fun n => hy n⟩, Subtype.ext (funext <| compat_eq_of_ge
      (seqLoopCohStep E.space E.base E.structMap E.structMap_base d)
      (fun n => ((kanSpectrumMod2CohomologyMap f).toFun d ⟨y, fun m => hy m⟩).2 n) (fun n => x.2 n) R hfy)⟩

/-- **Exactness at `H^d(shiftSpectrum (hofib f); 𝔽₂)`:** `im(p_shift^*) = ker(δ_shift)` for every `d : ℕ`. -/
theorem kanSpectrumCohomology_exact_at_hofib_shift
    (hfinE : ∀ r q, q < 2 * (r + 2) → Module.Finite (ZMod 2) (ReducedCohomology (E.space (r + 2)) (E.base (r + 2)) q)) (d : ℕ) :
    LinearMap.range ((kanSpectrumMod2CohomologyMap (shiftSpectrumMap (kanSpectrumHofibProj f))).toFun d) =
      LinearMap.ker ((kanSpectrumHofibDeltaShift f hE hF).toFun d) := by
  let p := kanSpectrumHofibProj f
  ext w; simp only [LinearMap.mem_range, LinearMap.mem_ker]; constructor
  · rintro ⟨x, rfl⟩; apply Subtype.ext; funext r
    refine compat_eq_of_ge (seqLoopCohStep F.space F.base F.structMap F.structMap_base d)
      (fun n => ((kanSpectrumHofibDeltaShift f hE hF).toFun d _).2 n) (fun _ => map_zero _)
      (serreThreshold cE cF d + 1) (fun n hn => ?_) r
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    rw [kanSpectrumHofibDeltaShift_apply_of_ge f hE hF d n' (Nat.le_of_succ_le_succ hn)]
    have hmem : reducedCohomologyMap (p.level (n' + 1)) (p.level_base (n' + 1)) (d + n') (x.1 n') ∈
        LinearMap.range (reducedCohomologyMap (p.level (n' + 1)) (p.level_base (n' + 1)) (d + n')) := ⟨x.1 n', rfl⟩
    rw [(levelDelta_exact f hE hF d n' (Nat.le_of_succ_le_succ hn)).2.1] at hmem; exact hmem
  · intro hw; let R := serreThreshold cE cF d
    obtain ⟨x, hx, hpx⟩ := invLimit_exact_of_finite
      (A := fun n => ReducedCohomology (E.space (n + 1)) (E.base (n + 1)) (d + n))
      (B := fun n => ReducedCohomology ((kanSpectrumHofib f).space (n + 1)) ((kanSpectrumHofib f).base (n + 1)) (d + n))
      (C := fun n => ReducedCohomology (F.space (n + 1)) (F.base (n + 1)) (d + (n + 1)))
      (shiftStep E d) (shiftStep (kanSpectrumHofib f) d) R
      (fun n _ => reducedCohomologyMap (p.level (n + 1)) (p.level_base (n + 1)) (d + n))
      (fun n hn => levelDelta f cE hF d n hn)
      (fun n _ a => reducedCohomologyMap_seqLoopCohStep (shiftSpectrumMap p) d n a)
      (fun n hn => (levelDelta_exact f hE hF d n hn).2.1)
      (fun n hn => by obtain ⟨r', hr'⟩ : ∃ r', n = r' + 1 := ⟨n - 1, by dsimp only [R, serreThreshold] at hn; omega⟩; subst hr'; have := hfinE r' (d + (r' + 1)) (by dsimp only [R, serreThreshold] at hn; omega); exact Module.finite_of_finite (ZMod 2))
      w.1 (fun n => w.2 n) (fun n hn => by
        rw [← kanSpectrumHofibDeltaShift_apply_of_ge f hE hF d n hn w]
        exact congrFun (congrArg Subtype.val hw) (n + 1))
    refine ⟨⟨x, fun n => hx n⟩, Subtype.ext (funext <| compat_eq_of_ge (shiftStep (kanSpectrumHofib f) d)
      (fun n => ((kanSpectrumMod2CohomologyMap (shiftSpectrumMap p)).toFun d ⟨x, fun m => hx m⟩).2 n) (fun n => w.2 n) R hpx)⟩

/-- **Exactness at `H^d(F; 𝔽₂)` via `shiftSpectrum`:** `im(δ_shift) = ker(f^*)` for every `d : ℕ`. -/
theorem kanSpectrumCohomology_exact_at_target_shift
    (hfinE : ∀ r q, q < 2 * (r + 2) → Module.Finite (ZMod 2) (ReducedCohomology (E.space (r + 2)) (E.base (r + 2)) q))
    (hfinF : ∀ r q, q < 2 * (r + 2) → Module.Finite (ZMod 2) (ReducedCohomology (F.space (r + 2)) (F.base (r + 2)) q)) (d : ℕ) :
    LinearMap.range ((kanSpectrumHofibDeltaShift f hE hF).toFun d) =
      LinearMap.ker ((kanSpectrumMod2CohomologyMap f).toFun d) := by
  let p := kanSpectrumHofibProj f
  ext y; simp only [LinearMap.mem_range, LinearMap.mem_ker]; constructor
  · rintro ⟨w, rfl⟩; apply Subtype.ext; funext r
    refine compat_eq_of_ge (seqLoopCohStep E.space E.base E.structMap E.structMap_base d)
      (fun n => ((kanSpectrumMod2CohomologyMap f).toFun d _).2 n) (fun _ => map_zero _)
      (serreThreshold cE cF d + 1) (fun n hn => ?_) r
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    change reducedCohomologyMap (f.level (n' + 1)) (f.level_base (n' + 1)) (d + (n' + 1))
      (((kanSpectrumHofibDeltaShift f hE hF).toFun d w).1 (n' + 1)) = 0
    rw [kanSpectrumHofibDeltaShift_apply_of_ge f hE hF d n' (Nat.le_of_succ_le_succ hn)]
    have hmem : levelDelta f cE hF d n' (Nat.le_of_succ_le_succ hn) (w.1 n') ∈
        LinearMap.range (levelDelta f cE hF d n' (Nat.le_of_succ_le_succ hn)) := ⟨_, rfl⟩
    rw [(levelDelta_exact f hE hF d n' (Nat.le_of_succ_le_succ hn)).2.2] at hmem; exact hmem
  · intro hy; let R := serreThreshold cE cF d
    have hfinH : ∀ n ≥ R, Finite (ReducedCohomology ((kanSpectrumHofib f).space (n + 1)) ((kanSpectrumHofib f).base (n + 1)) (d + n)) := fun n hn => by
      obtain ⟨r', rfl⟩ : ∃ r', n = r' + 1 := ⟨n - 1, by dsimp only [R, serreThreshold] at hn; omega⟩
      have := hfinE r' (d + (r' + 1)) (by dsimp only [R, serreThreshold] at hn; omega)
      have := hfinF r' (d + (r' + 2)) (by dsimp only [R, serreThreshold] at hn; omega)
      exact finite_of_zmod2_exact (reducedCohomologyMap (p.level (r' + 2)) (p.level_base (r' + 2)) (d + (r' + 1))) (levelDelta f cE hF d (r' + 1) hn) (levelDelta_exact f hE hF d (r' + 1) hn).2.1
    obtain ⟨w, hw, hδw⟩ := invLimit_exact_of_finite
      (A := fun n => ReducedCohomology ((kanSpectrumHofib f).space (n + 1)) ((kanSpectrumHofib f).base (n + 1)) (d + n))
      (B := fun n => ReducedCohomology (F.space (n + 1)) (F.base (n + 1)) (d + (n + 1)))
      (C := fun n => ReducedCohomology (E.space (n + 1)) (E.base (n + 1)) (d + (n + 1)))
      (shiftStep (kanSpectrumHofib f) d) (fun n => seqLoopCohStep F.space F.base F.structMap F.structMap_base d (n + 1)) R
      (fun n hn => levelDelta f cE hF d n hn)
      (fun n _ => reducedCohomologyMap (f.level (n + 1)) (f.level_base (n + 1)) (d + (n + 1)))
      (fun n hn a => (levelDelta_compat f cE hF d n hn a).symm)
      (fun n hn => (levelDelta_exact f hE hF d n hn).2.2)
      hfinH (fun n => y.1 (n + 1)) (fun n => y.2 (n + 1))
      (fun n _ => by change reducedCohomologyMap _ _ _ (y.1 (n + 1)) = 0; exact congrFun (congrArg Subtype.val hy) (n + 1))
    refine ⟨⟨w, fun n => hw n⟩, Subtype.ext (funext <| compat_eq_of_ge
      (seqLoopCohStep F.space F.base F.structMap F.structMap_base d)
      (fun n => ((kanSpectrumHofibDeltaShift f hE hF).toFun d ⟨w, fun m => hw m⟩).2 n) (fun n => y.2 n) (R + 1) fun n hn => ?_)⟩
    obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    exact (kanSpectrumHofibDeltaShift_apply_of_ge f hE hF d n' (Nat.le_of_succ_le_succ hn) ⟨w, fun m => hw m⟩).trans
      (hδw n' (Nat.le_of_succ_le_succ hn))

private def suspendIn (M : GradedAModule) (d : ℕ) : M.carrier d →ₗ[ZMod 2] (suspendA 1 M).carrier (d + 1) where
  toFun w _ := w; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- **Exactness at `H^d(hofib f; 𝔽₂)` (unshifted):** `im(p^*) = ker(δ_{d+1} ∘ susp)` for every `d : ℕ`. -/
theorem kanSpectrumCohomology_exact_at_hofib
    (hfinE : ∀ r q, q < 2 * (r + 2) → Module.Finite (ZMod 2) (ReducedCohomology (E.space (r + 2)) (E.base (r + 2)) q)) (d : ℕ) :
    LinearMap.range ((kanSpectrumMod2CohomologyMap (kanSpectrumHofibProj f)).toFun d) =
      LinearMap.ker (((kanSpectrumHofibDelta f hE hF).toFun (d + 1)).comp (suspendIn (kanSpectrumMod2Cohomology (kanSpectrumHofib f)) d)) := by
  let eH := LinearEquiv.ofBijective ((suspendToShiftHom (kanSpectrumHofib f)).toFun (d + 1)) (suspendToShiftHom_bijective_of_pos (kanSpectrumHofib f) (Nat.succ_pos d))
  let eE := LinearEquiv.ofBijective ((suspendToShiftHom E).toFun (d + 1)) (suspendToShiftHom_bijective_of_pos E (Nat.succ_pos d))
  have hcomm : ∀ x : (kanSpectrumMod2Cohomology E).carrier d,
      eH (suspendIn (kanSpectrumMod2Cohomology (kanSpectrumHofib f)) d ((kanSpectrumMod2CohomologyMap (kanSpectrumHofibProj f)).toFun d x)) =
        (kanSpectrumMod2CohomologyMap (shiftSpectrumMap (kanSpectrumHofibProj f))).toFun (d + 1) (eE (suspendIn (kanSpectrumMod2Cohomology E) d x)) :=
    fun x => Subtype.ext (funext fun r => by
      have hm : ∀ {a b : ℕ} (h : a = b) (z : ReducedCohomology (E.space (r + 1)) (E.base (r + 1)) a),
          gradCast h (reducedCohomologyMap ((kanSpectrumHofibProj f).level (r + 1)) ((kanSpectrumHofibProj f).level_base (r + 1)) a z) =
          reducedCohomologyMap ((kanSpectrumHofibProj f).level (r + 1)) ((kanSpectrumHofibProj f).level_base (r + 1)) b (gradCast h z) := by rintro _ _ rfl _; rfl
      change gradCast _ (reducedCohomologyMap _ _ _ (x.1 (r + 1))) = reducedCohomologyMap _ _ _ (gradCast _ (x.1 (r + 1))); exact hm _ (x.1 (r + 1)))
  ext w; simp only [LinearMap.mem_range, LinearMap.mem_ker, LinearMap.comp_apply]
  have hker : (kanSpectrumHofibDelta f hE hF).toFun (d + 1) (suspendIn _ d w) = 0 ↔
      eH (suspendIn _ d w) ∈ LinearMap.ker ((kanSpectrumHofibDeltaShift f hE hF).toFun (d + 1)) := Iff.rfl
  rw [hker, ← kanSpectrumCohomology_exact_at_hofib_shift f hE hF hfinE (d + 1), LinearMap.mem_range]
  refine ⟨fun ⟨x, hx⟩ => hx ▸ ⟨eE (suspendIn _ d x), (hcomm x).symm⟩, fun ⟨x', hx'⟩ => ?_⟩
  obtain ⟨u, rfl⟩ := eE.surjective x'
  refine ⟨u ⟨Nat.succ_pos d⟩, ?_⟩
  have hu : suspendIn (kanSpectrumMod2Cohomology E) d (u ⟨Nat.succ_pos d⟩) = u := funext fun _ => rfl
  exact congrFun (eH.injective ((hcomm (u ⟨Nat.succ_pos d⟩)).trans (by rw [hu]; exact hx'))) ⟨Nat.succ_pos d⟩

/-- **Exactness at `H^{d+1}(F; 𝔽₂)` (unshifted):** `im(δ_{d+1}) = ker(f^*)` for every `d : ℕ`. -/
theorem kanSpectrumCohomology_exact_at_target
    (hfinE : ∀ r q, q < 2 * (r + 2) → Module.Finite (ZMod 2) (ReducedCohomology (E.space (r + 2)) (E.base (r + 2)) q))
    (hfinF : ∀ r q, q < 2 * (r + 2) → Module.Finite (ZMod 2) (ReducedCohomology (F.space (r + 2)) (F.base (r + 2)) q)) (d : ℕ) :
    LinearMap.range ((kanSpectrumHofibDelta f hE hF).toFun (d + 1)) =
      LinearMap.ker ((kanSpectrumMod2CohomologyMap f).toFun (d + 1)) := by
  have hsurj := (suspendToShiftHom_bijective_of_pos (kanSpectrumHofib f) (Nat.succ_pos d)).2
  rw [← kanSpectrumCohomology_exact_at_target_shift f hE hF hfinE hfinF (d + 1)]
  ext y; simp only [LinearMap.mem_range]
  exact ⟨fun ⟨u, hu⟩ => ⟨(suspendToShiftHom (kanSpectrumHofib f)).toFun (d + 1) u, hu⟩,
    fun ⟨w, hw⟩ => let ⟨u, hu⟩ := hsurj w; ⟨u, by change (kanSpectrumHofibDeltaShift f hE hF).toFun (d + 1) ((suspendToShiftHom _).toFun (d + 1) u) = y; rw [hu, hw]⟩⟩

/-- **Adams-step short exact sequence splitting:** for connective `E` (`HasLinearConnectivity E 0`),
linearly connected `F`, finite-type levelwise mod-2 cohomology, and degreewise surjective `f^*`,
`0 → H^*(shiftSpectrum (hofib f); 𝔽₂) --δ_shift--> H^*(F; 𝔽₂) --f^*--> H^*(E; 𝔽₂) → 0`
is exact in every degree `d : ℕ` (including `d = 0`), and `p^* = 0`. -/
theorem kanSpectrumCohomology_adams_ses {E F : KanSpectrum} (f : KanSpectrumMap E F) {cF : ℕ}
    (hE : HasLinearConnectivity E 0) (hF : HasLinearConnectivity F cF)
    (hfinE : ∀ r q, q < 2 * (r + 2) → Module.Finite (ZMod 2) (ReducedCohomology (E.space (r + 2)) (E.base (r + 2)) q))
    (hfinF : ∀ r q, q < 2 * (r + 2) → Module.Finite (ZMod 2) (ReducedCohomology (F.space (r + 2)) (F.base (r + 2)) q))
    (hsurj : ∀ d, Function.Surjective ((kanSpectrumMod2CohomologyMap f).toFun d)) (d : ℕ) :
    Function.Injective ((kanSpectrumHofibDeltaShift f hE hF).toFun d) ∧
    LinearMap.range ((kanSpectrumHofibDeltaShift f hE hF).toFun d) = LinearMap.ker ((kanSpectrumMod2CohomologyMap f).toFun d) ∧
    Function.Surjective ((kanSpectrumMod2CohomologyMap f).toFun d) ∧
    (kanSpectrumMod2CohomologyMap (kanSpectrumHofibProj f)).toFun d = 0 := by
  have hp0 : ∀ m, (kanSpectrumMod2CohomologyMap (kanSpectrumHofibProj f)).toFun m = 0 := fun m => LinearMap.ext fun x => by
    obtain ⟨y, rfl⟩ := hsurj m x
    have hmem : (kanSpectrumMod2CohomologyMap f).toFun m y ∈ LinearMap.range ((kanSpectrumMod2CohomologyMap f).toFun m) := ⟨y, rfl⟩
    rw [kanSpectrumCohomology_exact_at_source f hE hF hfinF m] at hmem; exact hmem
  have hinj : Function.Injective ((kanSpectrumHofibDeltaShift f hE hF).toFun d) := by
    rw [← LinearMap.ker_eq_bot, ← kanSpectrumCohomology_exact_at_hofib_shift f hE hF hfinE d, eq_bot_iff]
    rintro w ⟨x, rfl⟩; rw [Submodule.mem_bot]
    cases d with
    | zero =>
      apply Subtype.ext; funext r
      have hE0 : Subsingleton (ReducedCohomology (E.space (r + 1)) (E.base (r + 1)) (0 + r)) := by
        cases r with
        | zero =>
          refine ⟨fun a b => reducedToMod2_injective (E.space 1) (E.base 1) 0 ?_⟩
          have h0 : ∀ u : ReducedCohomology (E.space 1) (E.base 1) 0, reducedToMod2 (E.space 1) (E.base 1) 0 u = 0 := fun u => by
            have hc := h0_eq_smul_one_of_connected (E.base 1) (hE 1 0 (by omega)) (reducedToMod2 (E.space 1) (E.base 1) 0 u)
            have heval : SimplicialSerre.evalAtBasepoint (E.base 1) (reducedToMod2 (E.space 1) (E.base 1) 0 u) = 0 :=
              Submodule.Quotient.induction_on _ u fun α => (congrArg α.1 (constSimplex_zero (E.space 1) (E.base 1)).symm).trans α.2.1
            rw [hc, heval, zero_smul]
          exact (h0 a).trans (h0 b).symm
        | succ r' =>
          have hM : Subsingleton (Mod2CapProduct.Cohomology (E.space (r' + 2)) (0 + (r' + 1))) :=
            (simpCohomologyZMod2Equiv _ (0 + (r' + 1))).toEquiv.subsingleton_congr.mp
              (hurewicz_cohomology_vanish (ZMod 2) (E.base (r' + 2)) (m := r' + 2) (by omega) (by omega) (fun j hj => hE (r' + 2) j (by omega)))
          exact ⟨fun a b => reducedToMod2_injective _ _ _ (hM.elim _ _)⟩
      change reducedCohomologyMap ((kanSpectrumHofibProj f).level (r + 1)) ((kanSpectrumHofibProj f).level_base (r + 1)) (0 + r) (x.1 r) = 0
      rw [hE0.elim (x.1 r) 0, map_zero]
    | succ d' =>
      let eE := LinearEquiv.ofBijective ((suspendToShiftHom E).toFun (d' + 1)) (suspendToShiftHom_bijective_of_pos E (Nat.succ_pos d'))
      obtain ⟨u, rfl⟩ := eE.surjective x
      have hu : (fun _ : PLift (1 ≤ d' + 1) => u ⟨Nat.succ_pos d'⟩) = u := funext fun _ => rfl
      rw [← hu]
      have hcomm : (kanSpectrumMod2CohomologyMap (shiftSpectrumMap (kanSpectrumHofibProj f))).toFun (d' + 1) (eE (fun _ => u ⟨Nat.succ_pos d'⟩)) =
          (suspendToShiftHom (kanSpectrumHofib f)).toFun (d' + 1) (fun _ => (kanSpectrumMod2CohomologyMap (kanSpectrumHofibProj f)).toFun d' (u ⟨Nat.succ_pos d'⟩)) :=
        Subtype.ext (funext fun r => by
          have hm : ∀ {a b : ℕ} (h : a = b) (z : ReducedCohomology (E.space (r + 1)) (E.base (r + 1)) a),
              reducedCohomologyMap ((kanSpectrumHofibProj f).level (r + 1)) ((kanSpectrumHofibProj f).level_base (r + 1)) b (gradCast h z) =
              gradCast h (reducedCohomologyMap ((kanSpectrumHofibProj f).level (r + 1)) ((kanSpectrumHofibProj f).level_base (r + 1)) a z) := by rintro _ _ rfl _; rfl
          change reducedCohomologyMap _ _ _ (gradCast _ _) = gradCast _ (reducedCohomologyMap _ _ _ _); exact hm _ _)
      rw [hcomm, hp0 d', LinearMap.zero_apply]; exact map_zero _
  exact ⟨hinj, kanSpectrumCohomology_exact_at_target_shift f hE hF hfinE hfinF d, hsurj d, hp0 d⟩

/-- Concrete non-vacuous sanity check: `kanSpectrumCohomology_adams_ses` applied to
`KanSpectrumMap.id pointKanSpectrum` yields an injective `δ_shift` and vanishing `p^*`. -/
theorem kanSpectrumCohomologyLES_sanity (d : ℕ) :
    let f := KanSpectrumMap.id pointKanSpectrum
    have hpt : HasLinearConnectivity pointKanSpectrum 0 := fun n j _ => ⟨fun a b => by
      dsimp only [kanPi] at a b; obtain ⟨s, rfl⟩ := Quot.exists_rep a; obtain ⟨t, rfl⟩ := Quot.exists_rep b
      congr 1; apply RelativeMorphism.ext; ext q _; apply Subtype.ext; funext _; exact Subsingleton.elim _ _⟩
    Function.Injective ((kanSpectrumHofibDeltaShift f hpt hpt).toFun d) ∧
    (kanSpectrumMod2CohomologyMap (kanSpectrumHofibProj f)).toFun d = 0 := by
  let f := KanSpectrumMap.id pointKanSpectrum
  have hpt : HasLinearConnectivity pointKanSpectrum 0 := fun n j _ => ⟨fun a b => by
    dsimp only [kanPi] at a b; obtain ⟨s, rfl⟩ := Quot.exists_rep a; obtain ⟨t, rfl⟩ := Quot.exists_rep b
    congr 1; apply RelativeMorphism.ext; ext q _; apply Subtype.ext; funext _; exact Subsingleton.elim _ _⟩
  have hfin : ∀ r q, Module.Finite (ZMod 2) (ReducedCohomology (pointKanSpectrum.space r) (pointKanSpectrum.base r) q) := fun r q => by
    have : Unique ((pointKanSpectrum.space r) _⦋q⦌) :=
      ⟨⟨KanLoop.constSimplex (pointKanSpectrum.space r) (pointKanSpectrum.base r) ⦋q⦌⟩, fun a => Subtype.ext (funext fun _ => Subsingleton.elim _ _)⟩
    have : Finite (ReducedCocycle (pointKanSpectrum.space r) (pointKanSpectrum.base r) q) := Subtype.finite
    have : Finite (ReducedCohomology (pointKanSpectrum.space r) (pointKanSpectrum.base r) q) := Finite.of_surjective _ (Submodule.mkQ_surjective _)
    let _ : Fintype (ReducedCohomology (pointKanSpectrum.space r) (pointKanSpectrum.base r) q) := Fintype.ofFinite _
    exact Module.Finite.of_surjective (Finsupp.linearCombination (ZMod 2) id) fun x => ⟨Finsupp.single x 1, by simp⟩
  have hsurj : ∀ m, Function.Surjective ((kanSpectrumMod2CohomologyMap f).toFun m) := fun m x =>
    ⟨x, Subtype.ext (funext fun r => by change reducedCohomologyMap (𝟙 _) rfl _ (x.1 r) = x.1 r; exact Submodule.Quotient.induction_on _ (x.1 r) fun _ => rfl)⟩
  have h := kanSpectrumCohomology_adams_ses f hpt hpt (fun r q _ => hfin (r + 2) q) (fun r q _ => hfin (r + 2) q) hsurj d; exact ⟨h.1, h.2.2.2⟩

end StableLES

end SymmetryPhysics.Topology.GeometricBordism.KanSpectrumCohomologyLES
