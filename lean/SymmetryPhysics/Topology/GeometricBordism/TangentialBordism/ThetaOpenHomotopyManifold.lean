/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaZeroPreimage

/-!
# Open Zero-Preimage Manifold of a Collared Transverse Homotopy

Given a collared, ball-supported homotopy `G : ℝ × ℝ^{n+k} → HalfSmash X (Mθ θ)` between two
transverse maps `h₀, h₁` whose `MO`-projection is transverse to `zeroSection k N` on `[0, 1] × ℝ^{n+k}`,
constructs the smooth `(n + 1)`-dimensional open zero-section preimage manifold
`CollaredThetaHomotopyData.OpenPreimage` together with:

1. Coordinate equivalences `assocIso` and `snocSwapEquiv`.
2. `extendCollaredTransverse`: extends `TransverseZeroData` from `[0, 1] × ℝ^m` to
   `(-1/16, 1 + 1/16) × ℝ^m`.
3. `chartedSpaceOpenPreimage`, `isManifold_openPreimage`, immersion embedding, compact `[0, 1]`-slab,
   smooth collar diffeomorphisms `mkCollar`, target/classifying maps `F_U`, `B_U`, and the normal
   differential family `A_W`.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped Manifold ContDiff RealInnerProductSpace unitInterval Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.Transversality
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Collar Extension of Transversality Data -/

/-- Extend `TransverseZeroData` on `[0, 1] × ℝ^m` to `(-1/16, 1 + 1/16) × ℝ^m` for a collared homotopy. -/
def extendCollaredTransverse {m k N : ℕ} {h₀ h₁ : BallSupportedMO m k N}
    (T₀ : TransverseZeroData h₀.toContinuousMap Set.univ)
    (T₁ : TransverseZeroData h₁.toContinuousMap Set.univ)
    {GO : C(ℝ × EuclideanSpace ℝ (Fin m), MO k N)}
    (hGL : ∀ t x, t ≤ 1 / 16 → GO (t, x) = h₀.toContinuousMap x)
    (hGR : ∀ t x, 15 / 16 ≤ t → GO (t, x) = h₁.toContinuousMap x)
    (TG : TransverseZeroData GO (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)) :
    TransverseZeroData GO (Set.Ioo (-1 / 16 : ℝ) (1 + 1 / 16) ×ˢ Set.univ) := by
  let WL : Set (ℝ × EuclideanSpace ℝ (Fin m)) := {p | p.1 < 1 / 16} ∩ Prod.snd ⁻¹' T₀.nbhd
  let WM : Set (ℝ × EuclideanSpace ℝ (Fin m)) := {p | 0 < p.1 ∧ p.1 < 1} ∩ TG.nbhd
  let WR : Set (ℝ × EuclideanSpace ℝ (Fin m)) := {p | 15 / 16 < p.1} ∩ Prod.snd ⁻¹' T₁.nbhd
  let W : Set (ℝ × EuclideanSpace ℝ (Fin m)) := WL ∪ WM ∪ WR
  have hWL_open : IsOpen WL := (isOpen_lt continuous_fst continuous_const).inter (T₀.isOpen_nbhd.preimage continuous_snd)
  have hWM_open : IsOpen WM := ((isOpen_lt continuous_const continuous_fst).inter (isOpen_lt continuous_fst continuous_const)).inter TG.isOpen_nbhd
  have hWR_open : IsOpen WR := (isOpen_lt continuous_const continuous_fst).inter (T₁.isOpen_nbhd.preimage continuous_snd)
  have hW_maps : ∀ p ∈ W, GO p ∈ openDiskMO k N 1 := by
    rintro ⟨t, x⟩ ((⟨ht, hx⟩ | ⟨_, hx⟩) | ⟨ht, hx⟩)
    · rw [hGL t x ht.le]; exact T₀.mapsTo_openDisk hx
    · exact TG.mapsTo_openDisk hx
    · rw [hGR t x ht.le]; exact T₁.mapsTo_openDisk hx
  have hagreeL : ∀ p (hp : p ∈ WL), liftOpenDisk (hW_maps p (Or.inl (Or.inl hp))) =
      ⟨Bundle.TotalSpace.mk (T₀.baseProj p.2 hp.2) ⟨T₀.fiberVec p.2, T₀.fiberVec_mem p.2 hp.2⟩, T₀.fiberVec_norm_lt p.2 hp.2⟩ :=
    fun p hp => ((isOpenEmbedding_openDiskToMO k N).injective (by
      rw [openDiskToMO_liftOpenDisk, openDiskToMO_liftOpenDisk, hGL p.1 p.2 hp.1.le])).trans
      (liftOpenDisk_of_smoothNearZero T₀.toSmoothNearZeroData hp.2)
  have hagreeM : ∀ p (hp : p ∈ WM), liftOpenDisk (hW_maps p (Or.inl (Or.inr hp))) =
      ⟨Bundle.TotalSpace.mk (TG.baseProj p hp.2) ⟨TG.fiberVec p, TG.fiberVec_mem p hp.2⟩, TG.fiberVec_norm_lt p hp.2⟩ :=
    fun p hp => liftOpenDisk_of_smoothNearZero TG.toSmoothNearZeroData hp.2
  have hagreeR : ∀ p (hp : p ∈ WR), liftOpenDisk (hW_maps p (Or.inr hp)) =
      ⟨Bundle.TotalSpace.mk (T₁.baseProj p.2 hp.2) ⟨T₁.fiberVec p.2, T₁.fiberVec_mem p.2 hp.2⟩, T₁.fiberVec_norm_lt p.2 hp.2⟩ :=
    fun p hp => ((isOpenEmbedding_openDiskToMO k N).injective (by
      rw [openDiskToMO_liftOpenDisk, openDiskToMO_liftOpenDisk, hGR p.1 p.2 hp.1.le])).trans
      (liftOpenDisk_of_smoothNearZero T₁.toSmoothNearZeroData hp.2)
  let baseP : ∀ p ∈ W, Grassmannian k N := fun p hp => (liftOpenDisk (hW_maps p hp)).1.1
  let baseE : ℝ × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (N * N)) :=
    fun p => if hp : p ∈ W then grEmbed k N (baseP p hp) else 0
  let fibV : ℝ × EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin N) :=
    fun p => if hp : p ∈ W then (liftOpenDisk (hW_maps p hp)).1.2.1 else 0
  have hzero_sub : (Set.Ioo (-1 / 16 : ℝ) (1 + 1 / 16) ×ˢ Set.univ) ∩ GO ⁻¹' zeroSection k N ⊆ W := by
    rintro ⟨t, x⟩ ⟨_, hz⟩
    by_cases h1 : t < 1 / 16
    · exact Or.inl (Or.inl ⟨h1, T₀.zero_subset ⟨mem_univ _, by change GO (t, x) ∈ zeroSection k N at hz; rwa [hGL t x h1.le] at hz⟩⟩)
    · by_cases h2 : 15 / 16 < t
      · exact Or.inr ⟨h2, T₁.zero_subset ⟨mem_univ _, by change GO (t, x) ∈ zeroSection k N at hz; rwa [hGR t x h2.le] at hz⟩⟩
      · exact Or.inl (Or.inr ⟨⟨by linarith, by linarith⟩, TG.zero_subset ⟨⟨⟨by linarith, by linarith⟩, mem_univ _⟩, hz⟩⟩)
  refine
    { nbhd := W, isOpen_nbhd := (hWL_open.union hWM_open).union hWR_open, zero_subset := hzero_sub
      baseProj := baseP, baseEmb := baseE, fiberVec := fibV
      baseEmb_eq := fun _ hp => dif_pos hp
      eq_mkMO := fun p hp => by dsimp only [fibV]; rw [dif_pos hp]; exact (mkMO_liftOpenDisk (hW_maps p hp)).symm
      fiberVec_mem := fun p hp => by dsimp only [fibV]; rw [dif_pos hp]; exact (liftOpenDisk (hW_maps p hp)).1.2.2
      fiberVec_norm_lt := fun p hp => by dsimp only [fibV]; rw [dif_pos hp]; exact (liftOpenDisk (hW_maps p hp)).2
      contDiffOn_base := fun p hp => by
        rcases hp with (hL | hM) | hR
        · exact (((T₀.contDiffOn_base.contDiffAt (T₀.isOpen_nbhd.mem_nhds hL.2)).comp p contDiffAt_snd).congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (hWL_open.mem_nhds hL) fun q hq => by
              change (if hp : q ∈ W then grEmbed k N (baseP q hp) else 0) = T₀.baseEmb q.2
              rw [dif_pos (show q ∈ W from Or.inl (Or.inl hq))]; dsimp only [baseP]
              rw [congrArg (fun d : OpenDiskBundle k N => d.1.1) (hagreeL q hq), T₀.baseEmb_eq q.2 hq.2])).contDiffWithinAt
        · exact ((TG.contDiffOn_base.contDiffAt (TG.isOpen_nbhd.mem_nhds hM.2)).congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (hWM_open.mem_nhds hM) fun q hq => by
              change (if hp : q ∈ W then grEmbed k N (baseP q hp) else 0) = TG.baseEmb q
              rw [dif_pos (show q ∈ W from Or.inl (Or.inr hq))]; dsimp only [baseP]
              rw [congrArg (fun d : OpenDiskBundle k N => d.1.1) (hagreeM q hq), TG.baseEmb_eq q hq.2])).contDiffWithinAt
        · exact (((T₁.contDiffOn_base.contDiffAt (T₁.isOpen_nbhd.mem_nhds hR.2)).comp p contDiffAt_snd).congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (hWR_open.mem_nhds hR) fun q hq => by
              change (if hp : q ∈ W then grEmbed k N (baseP q hp) else 0) = T₁.baseEmb q.2
              rw [dif_pos (show q ∈ W from Or.inr hq)]; dsimp only [baseP]
              rw [congrArg (fun d : OpenDiskBundle k N => d.1.1) (hagreeR q hq), T₁.baseEmb_eq q.2 hq.2])).contDiffWithinAt
      contDiffOn_fiber := fun p hp => by
        rcases hp with (hL | hM) | hR
        · exact (((T₀.contDiffOn_fiber.contDiffAt (T₀.isOpen_nbhd.mem_nhds hL.2)).comp p contDiffAt_snd).congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (hWL_open.mem_nhds hL) fun q hq => by
              dsimp only [fibV]; rw [dif_pos (show q ∈ W from Or.inl (Or.inl hq))]
              exact congrArg (fun d : OpenDiskBundle k N => (tautEmbed k N d.1).2) (hagreeL q hq))).contDiffWithinAt
        · exact ((TG.contDiffOn_fiber.contDiffAt (TG.isOpen_nbhd.mem_nhds hM.2)).congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (hWM_open.mem_nhds hM) fun q hq => by
              dsimp only [fibV]; rw [dif_pos (show q ∈ W from Or.inl (Or.inr hq))]
              exact congrArg (fun d : OpenDiskBundle k N => (tautEmbed k N d.1).2) (hagreeM q hq))).contDiffWithinAt
        · exact (((T₁.contDiffOn_fiber.contDiffAt (T₁.isOpen_nbhd.mem_nhds hR.2)).comp p contDiffAt_snd).congr_of_eventuallyEq
            (Filter.eventuallyEq_of_mem (hWR_open.mem_nhds hR) fun q hq => by
              dsimp only [fibV]; rw [dif_pos (show q ∈ W from Or.inr hq)]
              exact congrArg (fun d : OpenDiskBundle k N => (tautEmbed k N d.1).2) (hagreeR q hq))).contDiffWithinAt
      transverse := fun p hpS hpz => by
        have hpW : p ∈ W := hzero_sub ⟨hpS, hpz⟩
        refine ⟨hpW, fun hv0 e he w => ?_⟩
        have hstep : ∀ {h_s : BallSupportedMO m k N} (T_s : TransverseZeroData h_s.toContinuousMap Set.univ)
            {U_s : Set (ℝ × EuclideanSpace ℝ (Fin m))} (hU_open : IsOpen U_s) (hpU : p ∈ U_s)
            (hU_sub : U_s ⊆ W) (hU_nbhd : ∀ q ∈ U_s, q.2 ∈ T_s.nbhd) (hGs : GO p = h_s.toContinuousMap p.2)
            (hAg : ∀ q (hq : q ∈ U_s), liftOpenDisk (hW_maps q (hU_sub hq)) =
              ⟨Bundle.TotalSpace.mk (T_s.baseProj q.2 (hU_nbhd q hq))
                ⟨T_s.fiberVec q.2, T_s.fiberVec_mem q.2 (hU_nbhd q hq)⟩, T_s.fiberVec_norm_lt q.2 (hU_nbhd q hq)⟩),
            ∃ v, fderiv ℝ (tautProjCLM e ∘ fibV) p v = w := fun {_} T_s {_} hU_open hpU hU_sub hU_nbhd hGs hAg => by
          have hPe : T_s.baseProj p.2 (hU_nbhd p hpU) ∈ grChartSource e := by
            have heq := congrArg (fun d : OpenDiskBundle k N => d.1.1) (hAg p hpU)
            change (liftOpenDisk (hW_maps p (hU_sub hpU))).1.1 = T_s.baseProj p.2 (hU_nbhd p hpU) at heq
            rw [← heq]; exact he
          have hv0' : T_s.fiberVec p.2 = 0 := by
            have := congrArg (fun d : OpenDiskBundle k N => (tautEmbed k N d.1).2) (hAg p hpU)
            change (if hp : p ∈ W then (liftOpenDisk (hW_maps p hp)).1.2.1 else 0) = 0 at hv0
            rw [dif_pos (hU_sub hpU)] at hv0; exact this.symm.trans hv0
          obtain ⟨u, hu⟩ := (T_s.transverse p.2 (mem_univ _) (by rwa [← hGs])).2 hv0' e hPe w
          have hev : (tautProjCLM e ∘ fibV) =ᶠ[𝓝 p] ((tautProjCLM e ∘ T_s.fiberVec) ∘ Prod.snd) :=
            Filter.eventuallyEq_of_mem (hU_open.mem_nhds hpU) fun q hq => congrArg (tautProjCLM e) <| by
              dsimp only [fibV]; rw [dif_pos (hU_sub hq)]
              exact congrArg (fun d : OpenDiskBundle k N => (tautEmbed k N d.1).2) (hAg q hq)
          have hd : DifferentiableAt ℝ (tautProjCLM e ∘ T_s.fiberVec) p.2 :=
            (((tautProjCLM e).contDiff.comp_contDiffOn T_s.contDiffOn_fiber).contDiffAt
              (T_s.isOpen_nbhd.mem_nhds (hU_nbhd p hpU))).differentiableAt (by simp)
          exact ⟨(0, u), by rw [hev.fderiv_eq, (hd.hasFDerivAt.comp p hasFDerivAt_snd).fderiv]; simpa using hu⟩
        rcases hpW with (hL | hM) | hR
        · exact hstep T₀ hWL_open hL (fun _ h => Or.inl (Or.inl h)) (fun _ h => h.2) (hGL p.1 p.2 hL.1.le) hagreeL
        · have hpW' : p ∈ W := Or.inl (Or.inr hM)
          have hPe : TG.baseProj p hM.2 ∈ grChartSource e := by
            have heq := congrArg (fun d : OpenDiskBundle k N => d.1.1) (hagreeM p hM)
            change (liftOpenDisk (hW_maps p hpW')).1.1 = TG.baseProj p hM.2 at heq; rw [← heq]; exact he
          have hv0' : TG.fiberVec p = 0 := by
            have := congrArg (fun d : OpenDiskBundle k N => (tautEmbed k N d.1).2) (hagreeM p hM)
            change (if hp : p ∈ W then (liftOpenDisk (hW_maps p hp)).1.2.1 else 0) = 0 at hv0
            rw [dif_pos hpW'] at hv0; exact this.symm.trans hv0
          obtain ⟨u, hu⟩ := (TG.transverse p ⟨⟨hM.1.1.le, hM.1.2.le⟩, mem_univ _⟩ hpz).2 hv0' e hPe w
          have hev : (tautProjCLM e ∘ fibV) =ᶠ[𝓝 p] (tautProjCLM e ∘ TG.fiberVec) :=
            Filter.eventuallyEq_of_mem (hWM_open.mem_nhds hM) fun q hq => congrArg (tautProjCLM e) <| by
              dsimp only [fibV]; rw [dif_pos (show q ∈ W from Or.inl (Or.inr hq))]
              exact congrArg (fun d : OpenDiskBundle k N => (tautEmbed k N d.1).2) (hagreeM q hq)
          exact ⟨u, by rw [hev.fderiv_eq]; exact hu⟩
        · exact hstep T₁ hWR_open hR (fun _ h => Or.inr h) (fun _ h => h.2) (hGR p.1 p.2 hR.1.le) hagreeR }

/-! ### 3. Bundled Open Preimage Manifold of a Collared Transverse Homotopy -/

/-- Bundled data of a collared, ball-supported transverse homotopy between two `BallSupportedTheta`
maps `h₀, h₁`. -/
structure CollaredThetaHomotopyData (n k N : ℕ) (θ : TangentialStructure k N) (X : Type*)
    [TopologicalSpace X] where
  h₀ : BallSupportedTheta (n + k) k N θ X
  h₁ : BallSupportedTheta (n + k) k N θ X
  T₀ : TransverseZeroData h₀.toMO.toContinuousMap Set.univ
  T₁ : TransverseZeroData h₁.toMO.toContinuousMap Set.univ
  R : ℝ
  G : C(ℝ × EuclideanSpace ℝ (Fin (n + k)), HalfSmash X (Mθ θ) (mthetaBase θ))
  hGL : ∀ t x, t ≤ 1 / 16 → G (t, x) = h₀.toContinuousMap x
  hGR : ∀ t x, 15 / 16 ≤ t → G (t, x) = h₁.toContinuousMap x
  hGRball : ∀ t x, x ∉ Metric.ball (0 : EuclideanSpace ℝ (Fin (n + k))) R →
    G (t, x) = halfSmashBasepoint X (Mθ θ) (mthetaBase θ)
  TG : TransverseZeroData ((halfSmashToMO X θ).comp G) (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ)

namespace CollaredThetaHomotopyData

variable {n k N : ℕ} {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
variable (D : CollaredThetaHomotopyData n k N θ X)

def GO : C(ℝ × EuclideanSpace ℝ (Fin (n + k)), MO k N) := (halfSmashToMO X θ).comp D.G

lemma hGOL (t : ℝ) (x : EuclideanSpace ℝ (Fin (n + k))) (ht : t ≤ 1 / 16) :
    D.GO (t, x) = D.h₀.toMO.toContinuousMap x := by
  change halfSmashToMO X θ (D.G (t, x)) = halfSmashToMO X θ (D.h₀.toContinuousMap x)
  rw [D.hGL t x ht]

lemma hGOR (t : ℝ) (x : EuclideanSpace ℝ (Fin (n + k))) (ht : 15 / 16 ≤ t) :
    D.GO (t, x) = D.h₁.toMO.toContinuousMap x := by
  change halfSmashToMO X θ (D.G (t, x)) = halfSmashToMO X θ (D.h₁.toContinuousMap x)
  rw [D.hGR t x ht]

def Dext : TransverseZeroData D.GO (Set.Ioo (-1 / 16 : ℝ) (1 + 1 / 16) ×ˢ Set.univ) :=
  extendCollaredTransverse D.T₀ D.T₁ D.hGOL D.hGOR D.TG

def openDomain (_ : CollaredThetaHomotopyData n k N θ X) : Set (EuclideanSpace ℝ (Fin (n + k + 1))) :=
  snocSwapEquiv (n + k) ⁻¹' (Set.Ioo (-1 / 32 : ℝ) (1 + 1 / 32) ×ˢ Set.univ)

lemma openDomain_subset (D : CollaredThetaHomotopyData n k N θ X) :
    D.openDomain ⊆ snocSwapEquiv (n + k) ⁻¹' (Set.Ioo (-1 / 16 : ℝ) (1 + 1 / 16) ×ˢ Set.univ) :=
  fun _ hz => ⟨⟨by linarith [hz.1.1], by linarith [hz.1.2]⟩, mem_univ _⟩

/-- The open zero-section preimage `{z ∈ (-1/32, 1 + 1/32) × ℝ^{n+k} | GO (sw z) ∈ zeroSection}`. -/
abbrev OpenPreimage : Type :=
  {z : EuclideanSpace ℝ (Fin (n + k + 1)) // z ∈ D.openDomain ∧ D.GO (snocSwapEquiv (n + k) z) ∈ zeroSection k N}

private def chartOpen (e : Fin k ⊕ Fin (N - k) ≃ Fin N) : Set (EuclideanSpace ℝ (Fin (n + k + 1))) :=
  D.openDomain ∩ snocSwapEquiv (n + k) ⁻¹' zeroChartOpen D.Dext.toSmoothNearZeroData e

private lemma isOpen_chartOpen (e : Fin k ⊕ Fin (N - k) ≃ Fin N) : IsOpen (D.chartOpen e) :=
  ((isOpen_Ioo.prod isOpen_univ).preimage (snocSwapEquiv (n + k)).continuous).inter
    ((isOpen_zeroChartOpen D.Dext.toSmoothNearZeroData e).preimage (snocSwapEquiv (n + k)).continuous)

private lemma exists_chart (z₀ : D.OpenPreimage) :
    ∃ e : Fin k ⊕ Fin (N - k) ≃ Fin N,
      Nonempty (SubmersionChartData (n + k + 1) k
        ((tautProjCLM e ∘ D.Dext.fiberVec) ∘ snocSwapEquiv (n + k)) (D.chartOpen e) z₀.1) := by
  have hzD : snocSwapEquiv (n + k) z₀.1 ∈ D.Dext.nbhd := D.Dext.zero_subset ⟨D.openDomain_subset z₀.2.1, z₀.2.2⟩
  obtain ⟨e, he⟩ := grChart_exists_mem (D.Dext.baseProj (snocSwapEquiv (n + k) z₀.1) hzD)
  have hzU : z₀.1 ∈ D.chartOpen e := ⟨z₀.2.1, (mem_zeroChartOpen_iff D.Dext.toSmoothNearZeroData hzD).mpr he⟩
  have hcd : ContDiffOn ℝ ∞ ((tautProjCLM e ∘ D.Dext.fiberVec) ∘ snocSwapEquiv (n + k)) (D.chartOpen e) :=
    (contDiffOn_tautProj_fiberVec D.Dext.toSmoothNearZeroData e).comp (snocSwapEquiv (n + k)).contDiff.contDiffOn
      fun _ hz => hz.2
  have hsurj0 : Surjective (fderiv ℝ (tautProjCLM e ∘ D.Dext.fiberVec) (snocSwapEquiv (n + k) z₀.1)) :=
    (D.Dext.transverse (snocSwapEquiv (n + k) z₀.1) (D.openDomain_subset z₀.2.1) z₀.2.2).2
      ((D.Dext.mem_zeroSection_iff hzD).mp z₀.2.2) e he
  have hdiff : DifferentiableAt ℝ (tautProjCLM e ∘ D.Dext.fiberVec) (snocSwapEquiv (n + k) z₀.1) :=
    ((contDiffOn_tautProj_fiberVec D.Dext.toSmoothNearZeroData e).contDiffAt
      ((isOpen_zeroChartOpen D.Dext.toSmoothNearZeroData e).mem_nhds
        ((mem_zeroChartOpen_iff D.Dext.toSmoothNearZeroData hzD).mpr he))).differentiableAt (by simp)
  have hsurj : Surjective (fderiv ℝ ((tautProjCLM e ∘ D.Dext.fiberVec) ∘ snocSwapEquiv (n + k)) z₀.1) := by
    rw [(hdiff.hasFDerivAt.comp z₀.1 (snocSwapEquiv (n + k)).toContinuousLinearMap.hasFDerivAt).fderiv]
    exact hsurj0.comp (snocSwapEquiv (n + k)).surjective
  exact ⟨e, exists_submersionChartData (by omega : k ≤ n + k + 1) (D.isOpen_chartOpen e) hcd hzU hsurj⟩

private def eqSub (n k : ℕ) : EuclideanSpace ℝ (Fin ((n + k + 1) - k)) ≃L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  ((EuclideanSpace.equiv _ ℝ).toLinearEquiv.trans
    ((LinearEquiv.piCongrLeft' ℝ (fun _ => ℝ) (finCongr (by omega : (n + k + 1) - k = n + 1))).trans
      (EuclideanSpace.equiv _ ℝ).symm.toLinearEquiv)).toContinuousLinearEquiv

private def mkChart (z₀ : D.OpenPreimage) (e : Fin k ⊕ Fin (N - k) ≃ Fin N)
    (d : SubmersionChartData (n + k + 1) k
      ((tautProjCLM e ∘ D.Dext.fiberVec) ∘ snocSwapEquiv (n + k)) (D.chartOpen e) z₀.1) :
    OpenPartialHomeomorph D.OpenPreimage (EuclideanSpace ℝ (Fin (n + 1))) where
  toFun z := eqSub n k (d.ψ z.1).1
  invFun u :=
    if hu : ((eqSub n k).symm u, (0 : EuclideanSpace ℝ (Fin k))) ∈ d.ψ.target then
      ⟨d.ψ.symm ((eqSub n k).symm u, 0), (d.source_subset (d.ψ.map_target hu)).1, by
        rw [mem_zeroSection_iff_tautProjCLM_eq_zero D.Dext.toSmoothNearZeroData (d.source_subset (d.ψ.map_target hu)).2]
        have h1 := d.eq_pair (d.ψ.symm ((eqSub n k).symm u, 0)) (d.ψ.map_target hu)
        rw [d.ψ.right_inv hu] at h1; exact (congrArg Prod.snd h1).symm⟩
    else z₀
  source := {z : D.OpenPreimage | z.1 ∈ d.ψ.source}
  target := {u | ((eqSub n k).symm u, (0 : EuclideanSpace ℝ (Fin k))) ∈ d.ψ.target}
  map_source' z hz := by
    have hfz : ((tautProjCLM e ∘ D.Dext.fiberVec) ∘ snocSwapEquiv (n + k)) z.1 = 0 :=
      (mem_zeroSection_iff_tautProjCLM_eq_zero D.Dext.toSmoothNearZeroData (d.source_subset hz).2).mp z.2.2
    have hpair : d.ψ z.1 = ((d.ψ z.1).1, 0) := Prod.ext rfl (by rw [d.eq_pair z.1 hz]; exact hfz)
    change ((eqSub n k).symm (eqSub n k (d.ψ z.1).1), 0) ∈ d.ψ.target
    rw [(eqSub n k).symm_apply_apply, ← hpair]; exact d.ψ.map_source hz
  map_target' u hu := by
    have hu' : ((eqSub n k).symm u, (0 : EuclideanSpace ℝ (Fin k))) ∈ d.ψ.target := hu
    change (if _ : _ then _ else z₀).1 ∈ d.ψ.source; rw [dif_pos hu']; exact d.ψ.map_target hu'
  left_inv' z hz := by
    have hfz : ((tautProjCLM e ∘ D.Dext.fiberVec) ∘ snocSwapEquiv (n + k)) z.1 = 0 :=
      (mem_zeroSection_iff_tautProjCLM_eq_zero D.Dext.toSmoothNearZeroData (d.source_subset hz).2).mp z.2.2
    have hpair : d.ψ z.1 = ((d.ψ z.1).1, 0) := Prod.ext rfl (by rw [d.eq_pair z.1 hz]; exact hfz)
    have hm : ((eqSub n k).symm (eqSub n k (d.ψ z.1).1), 0) ∈ d.ψ.target := by
      rw [(eqSub n k).symm_apply_apply, ← hpair]; exact d.ψ.map_source hz
    apply Subtype.ext; change (if _ : _ then _ else z₀).1 = z.1; rw [dif_pos hm]
    change d.ψ.symm ((eqSub n k).symm (eqSub n k (d.ψ z.1).1), 0) = z.1
    rw [(eqSub n k).symm_apply_apply, ← hpair, d.ψ.left_inv hz]
  right_inv' u hu := by
    have hu' : ((eqSub n k).symm u, (0 : EuclideanSpace ℝ (Fin k))) ∈ d.ψ.target := hu
    change eqSub n k (d.ψ (if _ : _ then _ else z₀).1).1 = u; rw [dif_pos hu']
    have h1 := congrArg Prod.fst (d.ψ.right_inv hu')
    change eqSub n k (d.ψ (d.ψ.symm ((eqSub n k).symm u, 0))).1 = u
    rw [h1, (eqSub n k).apply_symm_apply]
  open_source := d.ψ.open_source.preimage continuous_subtype_val
  open_target := d.ψ.open_target.preimage ((eqSub n k).symm.continuous.prodMk continuous_const)
  continuousOn_toFun := (eqSub n k).continuous.comp_continuousOn
    (continuous_fst.comp_continuousOn (d.ψ.continuousOn_toFun.comp continuous_subtype_val.continuousOn fun _ hz => hz))
  continuousOn_invFun := continuousOn_iff_continuous_domRestrict.mpr <| continuous_induced_rng.mpr <|
    (d.ψ.continuousOn_invFun.comp_continuous (((eqSub n k).symm.continuous.comp continuous_subtype_val).prodMk continuous_const)
      fun u => u.2).congr fun u => by
        have hu' : ((eqSub n k).symm u.1, (0 : EuclideanSpace ℝ (Fin k))) ∈ d.ψ.target := u.2
        change d.ψ.symm ((eqSub n k).symm u.1, 0) = (if _ : _ then _ else z₀).1; rw [dif_pos hu']

@[instance_reducible]
def chartedSpaceOpenPreimage : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) D.OpenPreimage where
  atlas := {φ | ∃ z₀ e d, φ = D.mkChart z₀ e d}
  chartAt z₀ := D.mkChart z₀ (D.exists_chart z₀).choose (Classical.choice (D.exists_chart z₀).choose_spec)
  mem_chart_source z₀ := (Classical.choice (D.exists_chart z₀).choose_spec).mem_source
  chart_mem_atlas z₀ := ⟨z₀, _, _, rfl⟩

attribute [local instance] chartedSpaceOpenPreimage

lemma isManifold_openPreimage : IsManifold (𝓡 (n + 1)) ∞ D.OpenPreimage := by
  refine isManifold_of_contDiffOn (𝓡 (n + 1)) ∞ D.OpenPreimage ?_
  rintro _ _ ⟨z₁, e₁, d₁, rfl⟩ ⟨z₂, e₂, d₂, rfl⟩
  have hg : ContDiffOn ℝ ∞ (fun u => eqSub n k (d₂.π (d₁.ψ.symm ((eqSub n k).symm u, 0))))
      (D.mkChart z₁ e₁ d₁).target :=
    (eqSub n k).contDiff.comp_contDiffOn (d₂.π.contDiff.comp_contDiffOn
      (d₁.contDiffOn_symm.comp ((eqSub n k).symm.contDiff.prodMk contDiff_const).contDiffOn fun _ hu => hu))
  refine hg.congr_mono (fun u hu => ?_) (fun u hu => (by simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hu :
      u ∈ ((D.mkChart z₁ e₁ d₁).symm.trans (D.mkChart z₂ e₂ d₂)).source).1)
  have hu' : u ∈ ((D.mkChart z₁ e₁ d₁).symm.trans (D.mkChart z₂ e₂ d₂)).source := by
    simpa [modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm] using hu
  have hsv : ((D.mkChart z₁ e₁ d₁).symm u).1 = d₁.ψ.symm ((eqSub n k).symm u, 0) := by
    have hu1 : ((eqSub n k).symm u, (0 : EuclideanSpace ℝ (Fin k))) ∈ d₁.ψ.target := hu'.1
    change (if _ : _ then _ else z₁).1 = _; rw [dif_pos hu1]
  change eqSub n k (d₂.ψ ((D.mkChart z₁ e₁ d₁).symm u).1).1 = _
  rw [hsv]; exact congrArg (eqSub n k) (congrArg Prod.fst (d₂.eq_pair _ (hsv ▸ hu'.2)))

attribute [local instance] isManifold_openPreimage

lemma contMDiff_openPreimage_val :
    ContMDiff (𝓡 (n + 1)) (𝓡 (n + k + 1)) ∞ (Subtype.val : D.OpenPreimage → EuclideanSpace ℝ (Fin (n + k + 1))) := by
  intro z₀; rw [contMDiffAt_iff]; refine ⟨continuous_subtype_val.continuousAt, ?_⟩
  let d := Classical.choice (D.exists_chart z₀).choose_spec
  let c := D.mkChart z₀ (D.exists_chart z₀).choose d
  have htgt := c.open_target.mem_nhds (c.map_source d.mem_source)
  refine (((d.contDiffOn_symm.comp ((eqSub n k).symm.contDiff.prodMk contDiff_const).contDiffOn
    fun _ hu => hu).contDiffAt htgt).congr_of_eventuallyEq ?_).contDiffWithinAt
  filter_upwards [htgt] with u hu
  have hu1 : ((eqSub n k).symm u, (0 : EuclideanSpace ℝ (Fin k))) ∈ d.ψ.target := hu
  change (if _ : ((eqSub n k).symm u, (0 : EuclideanSpace ℝ (Fin k))) ∈ d.ψ.target then _ else z₀).1 =
    d.ψ.symm ((eqSub n k).symm u, 0)
  rw [dif_pos hu1]; rfl

lemma mfderiv_openPreimage_val_injective (z₀ : D.OpenPreimage) :
    Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1))
      (Subtype.val : D.OpenPreimage → EuclideanSpace ℝ (Fin (n + k + 1))) z₀) := by
  let d := Classical.choice (D.exists_chart z₀).choose_spec
  let c := D.mkChart z₀ (D.exists_chart z₀).choose d
  let L : EuclideanSpace ℝ (Fin (n + k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (eqSub n k).toContinuousLinearMap.comp d.π
  have hcomp_eq : (fun u => L (c.symm u).1) =ᶠ[𝓝 (c z₀)] id := by
    filter_upwards [c.open_target.mem_nhds (c.map_source d.mem_source)] with u hu
    have hu1 : ((eqSub n k).symm u, (0 : EuclideanSpace ℝ (Fin k))) ∈ d.ψ.target := hu
    have hsv : (c.symm u).1 = d.ψ.symm ((eqSub n k).symm u, 0) := by
      change (if _ : _ then _ else z₀).1 = _; rw [dif_pos hu1]
    rw [hsv]; have h1 := congrArg Prod.fst (d.eq_pair _ (d.ψ.map_target hu)); rw [d.ψ.right_inv hu] at h1
    dsimp only at h1
    change eqSub n k (d.π (d.ψ.symm ((eqSub n k).symm u, 0))) = u; rw [← h1, (eqSub n k).apply_symm_apply]
  have hfd_val : HasFDerivAt (fun u => (c.symm u).1)
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) (Subtype.val : D.OpenPreimage → EuclideanSpace ℝ (Fin (n + k + 1))) z₀) (c z₀) :=
    ((D.contMDiff_openPreimage_val z₀).mdifferentiableAt (by simp)).hasMFDerivAt.2.hasFDerivAt
      (by simp [modelWithCornersSelf_coe] : range (𝓡 (n + 1)) ∈ 𝓝 (extChartAt (𝓡 (n + 1)) z₀ z₀))
  have hcomp_fd := ((L.hasFDerivAt.comp (c z₀) hfd_val).congr_of_eventuallyEq hcomp_eq.symm).unique (hasFDerivAt_id _)
  intro u v huv
  exact (congrArg (fun M => M u) hcomp_fd).symm.trans ((congrArg L huv).trans (congrArg (fun M => M v) hcomp_fd))

lemma contMDiff_to_openPreimage {m' : ℕ} {M' : Type*} [TopologicalSpace M']
    [ChartedSpace (EuclideanSpace ℝ (Fin m')) M'] [IsManifold (𝓡 m') ∞ M']
    {f : M' → D.OpenPreimage}
    (hval : ContMDiff (𝓡 m') (𝓡 (n + k + 1)) ∞ (fun y => (f y).1)) :
    ContMDiff (𝓡 m') (𝓡 (n + 1)) ∞ f := by
  intro x₀; rw [contMDiffAt_iff]; refine ⟨(continuous_induced_rng.mpr hval.continuous).continuousAt, ?_⟩
  let d := Classical.choice (D.exists_chart (f x₀)).choose_spec
  let L : EuclideanSpace ℝ (Fin (n + k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
    (eqSub n k).toContinuousLinearMap.comp d.π
  have hcd_w : ContDiffAt ℝ ∞ (writtenInExtChartAt (𝓡 m') (𝓡 (n + k + 1)) x₀ (fun y => (f y).1))
      (extChartAt (𝓡 m') x₀ x₀) := by
    simpa [modelWithCornersSelf_coe, range_id] using (contMDiffAt_iff.mp (hval x₀)).2.contDiffAt (by simp)
  have hmem_src : writtenInExtChartAt (𝓡 m') (𝓡 (n + k + 1)) x₀ (fun y => (f y).1)
      (extChartAt (𝓡 m') x₀ x₀) ∈ d.ψ.source := by
    have h1 : writtenInExtChartAt (𝓡 m') (𝓡 (n + k + 1)) x₀ (fun y => (f y).1) (extChartAt (𝓡 m') x₀ x₀) = (f x₀).1 := by
      simp [writtenInExtChartAt, extChartAt, (chartAt _ x₀).left_inv (mem_chart_source _ x₀), chartAt_self_eq]
    rw [h1]; exact d.mem_source
  have hev : writtenInExtChartAt (𝓡 m') (𝓡 (n + 1)) x₀ f =ᶠ[𝓝 (extChartAt (𝓡 m') x₀ x₀)]
      (L ∘ writtenInExtChartAt (𝓡 m') (𝓡 (n + k + 1)) x₀ (fun y => (f y).1)) := by
    filter_upwards [hcd_w.continuousAt.preimage_mem_nhds (d.ψ.open_source.mem_nhds hmem_src)] with u hu
    exact congrArg (eqSub n k) (congrArg Prod.fst (d.eq_pair _ hu))
  exact ((L.contDiff.contDiffAt.comp _ hcd_w).congr_of_eventuallyEq hev).contDiffWithinAt

def slabSet : Set D.OpenPreimage :=
  {z | 0 ≤ z.1 (Fin.last (n + k)) ∧ z.1 (Fin.last (n + k)) ≤ 1}

lemma isCompact_slabSet : IsCompact D.slabSet := by
  let S_amb : Set (EuclideanSpace ℝ (Fin (n + k + 1))) :=
    {z | D.GO (snocSwapEquiv (n + k) z) ∈ zeroSection k N ∧ 0 ≤ z (Fin.last (n + k)) ∧ z (Fin.last (n + k)) ≤ 1}
  have hS_sub : S_amb ⊆ snocSwapEquiv (n + k) ⁻¹' (Set.Icc (0 : ℝ) 1 ×ˢ Metric.closedBall 0 D.R) := by
    rintro z ⟨hz, h0, h1⟩; refine ⟨⟨h0, h1⟩, ?_⟩; by_contra hball
    have hb : D.GO (snocSwapEquiv (n + k) z) = moBase k N := by
      change halfSmashToMO X θ (D.G (snocSwapEquiv (n + k) z)) = moBase k N
      rw [D.hGRball _ _ fun hb => hball (Metric.ball_subset_closedBall hb), halfSmashToMO_basepoint]
    rw [hb] at hz; rcases hz with ⟨P, hP⟩
    have h0' : ‖(0 : TautFiber k N P)‖ = 1 := (thomMk_eq_basepoint_iff _).mp hP.symm; simp at h0'
  have hS_comp : IsCompact S_amb :=
    (((snocSwapEquiv (n + k)).toHomeomorph.isCompact_preimage).mpr
      (isCompact_Icc.prod (isCompact_closedBall 0 D.R))).of_isClosed_subset
      (((isClosed_zeroSection k N).preimage (D.GO.continuous.comp (snocSwapEquiv (n + k)).continuous)).inter
        ((isClosed_le continuous_const (EuclideanSpace.proj (Fin.last (n + k))).continuous).inter
          (isClosed_le (EuclideanSpace.proj (Fin.last (n + k))).continuous continuous_const))) hS_sub
  have himg : Subtype.val '' D.slabSet = S_amb := by
    ext z; refine ⟨fun ⟨w, hw, heq⟩ => heq ▸ ⟨w.2.2, hw⟩, fun ⟨hz, h0, h1⟩ => ?_⟩
    have hsw1 : (snocSwapEquiv (n + k) z).1 = z (Fin.last (n + k)) := rfl
    exact ⟨⟨z, ⟨⟨by rw [hsw1]; linarith, by rw [hsw1]; linarith⟩, mem_univ _⟩, hz⟩, ⟨h0, h1⟩, rfl⟩
  exact Topology.IsInducing.subtypeVal.isCompact_iff.mpr (himg ▸ hS_comp)

/-- Smooth collar diffeomorphism `ZeroPreimage h_s × (a, b) ≃ O_U` on any interval `(a, b) ⊆ (-1/32, 1 + 1/32)`
where `D.G` is constant in the time coordinate and equals `h_s`. -/
def mkCollar {h_s : BallSupportedTheta (n + k) k N θ X}
    (T_s : TransverseZeroData h_s.toMO.toContinuousMap Set.univ) (a b : ℝ)
    (hab : ∀ r ∈ Set.Ioo a b, -1 / 32 < r ∧ r < 1 + 1 / 32)
    (hGs : ∀ r ∈ Set.Ioo a b, ∀ x, D.G (r, x) = h_s.toContinuousMap x)
    (O_U : TopologicalSpace.Opens D.OpenPreimage)
    (hO_iff : ∀ z : D.OpenPreimage, z ∈ O_U ↔ z.1 (Fin.last (n + k)) ∈ Set.Ioo a b) :
    letI := chartedSpaceZeroPreimage h_s.toMO T_s
    Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1))
      (ZeroPreimage h_s.toMO × (⟨Set.Ioo a b, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ)) O_U ∞ := by
  let _ := chartedSpaceZeroPreimage h_s.toMO T_s; have _ := isManifold_zeroPreimage h_s.toMO T_s
  let toU : ZeroPreimage h_s.toMO × (⟨Set.Ioo a b, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) → O_U :=
    fun p => ⟨⟨snocVec (n + k) (p.1.1, p.2.1),
      ⟨⟨by simpa [snocSwapEquiv] using hab p.2.1 p.2.2, mem_univ _⟩, by
        change halfSmashToMO X θ (D.G (snocSwapEquiv (n + k) (snocVec (n + k) (p.1.1, p.2.1)))) ∈ zeroSection k N
        have hsw : snocSwapEquiv (n + k) (snocVec (n + k) (p.1.1, p.2.1)) = (p.2.1, p.1.1) := by simp [snocSwapEquiv]
        rw [hsw, hGs p.2.1 p.2.2 p.1.1]; exact p.1.2⟩⟩, (hO_iff _).mpr (by simp)⟩
  let invU : O_U → ZeroPreimage h_s.toMO × (⟨Set.Ioo a b, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) :=
    fun z => (⟨projVec (Nat.le_succ (n + k)) z.1.1, by
        have hz : D.GO (snocSwapEquiv (n + k) z.1.1) ∈ zeroSection k N := z.1.2.2
        have hr : z.1.1 (Fin.last (n + k)) ∈ Set.Ioo a b := (hO_iff z.1).mp z.2
        change halfSmashToMO X θ (D.G (z.1.1 (Fin.last (n + k)), projVec (Nat.le_succ (n + k)) z.1.1)) ∈ _ at hz
        rwa [hGs _ hr] at hz⟩, ⟨z.1.1 (Fin.last (n + k)), (hO_iff z.1).mp z.2⟩)
  refine
    { toEquiv :=
        { toFun := toU, invFun := invU
          left_inv := fun ⟨x, r⟩ => Prod.ext (Subtype.ext (by simp [toU, invU])) (Subtype.ext (by simp [toU, invU]))
          right_inv := fun z => Subtype.ext (Subtype.ext ((snocVec (n + k)).apply_symm_apply z.1.1)) }
      contMDiff_toFun := by
        change ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ∞ toU
        refine contMDiff_opens_mk ?_
        let J_op : TopologicalSpace.Opens ℝ := ⟨Set.Ioo a b, isOpen_Ioo⟩
        let e_prod : Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1))
            (ZeroPreimage h_s.toMO × J_op) (ProdOpen (ZeroPreimage h_s.toMO) J_op) ∞ := ProdOpen.diffeo
        have h1 : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (fun q : ProdOpen (ZeroPreimage h_s.toMO) J_op => (toU (e_prod.symm q)).1) :=
          D.contMDiff_to_openPreimage (((snocVec (n + k)).contDiff.contMDiff.comp
            (((contMDiff_zeroPreimage_val h_s.toMO T_s).comp contMDiff_fst).prodMk_space
              (contMDiff_subtype_val.comp contMDiff_snd))).comp e_prod.symm.contMDiff)
        exact (h1.comp e_prod.contMDiff).congr fun p => by simp [e_prod]
      contMDiff_invFun := by
        refine ContMDiff.prodMk ?_ (contMDiff_opens_mk
          ((EuclideanSpace.proj (Fin.last (n + k))).contDiff.contMDiff.comp (D.contMDiff_openPreimage_val.comp contMDiff_subtype_val)))
        intro z₀; rw [contMDiffAt_iff]
        have hproj_cd : ContMDiff (𝓡 (n + 1)) (𝓡 (n + k)) ∞ (fun z : O_U => projVec (Nat.le_succ (n + k)) z.1.1) :=
          (projVec (Nat.le_succ (n + k))).contDiff.contMDiff.comp (D.contMDiff_openPreimage_val.comp contMDiff_subtype_val)
        refine ⟨(hproj_cd.continuous.subtype_mk _).continuousAt, ?_⟩
        let c := Classical.choice (exists_zeroPreimageChartData h_s.toMO T_s (invU z₀).1)
        let L : EuclideanSpace ℝ (Fin (n + k)) →L[ℝ] EuclideanSpace ℝ (Fin n) := (euclidAddSubEquiv n k).toContinuousLinearMap.comp c.d.π
        have hcd_w : ContDiffAt ℝ ∞ (writtenInExtChartAt (𝓡 (n + 1)) (𝓡 (n + k)) z₀ (fun z : O_U => projVec (Nat.le_succ (n + k)) z.1.1))
            (extChartAt (𝓡 (n + 1)) z₀ z₀) := by
          simpa [modelWithCornersSelf_coe, range_id] using (contMDiffAt_iff.mp (hproj_cd z₀)).2.contDiffAt (by simp)
        have hmem_src : writtenInExtChartAt (𝓡 (n + 1)) (𝓡 (n + k)) z₀ (fun z : O_U => projVec (Nat.le_succ (n + k)) z.1.1)
            (extChartAt (𝓡 (n + 1)) z₀ z₀) ∈ c.d.ψ.source := by
          have h1 : writtenInExtChartAt (𝓡 (n + 1)) (𝓡 (n + k)) z₀ (fun z : O_U => projVec (Nat.le_succ (n + k)) z.1.1)
              (extChartAt (𝓡 (n + 1)) z₀ z₀) = (invU z₀).1.1 := by
            simp [writtenInExtChartAt, extChartAt, (chartAt _ z₀).left_inv (mem_chart_source _ z₀),
              invU, chartAt_self_eq]
          rw [h1]; exact c.d.mem_source
        have hev : writtenInExtChartAt (𝓡 (n + 1)) (𝓡 n) z₀ (fun z => (invU z).1) =ᶠ[𝓝 (extChartAt (𝓡 (n + 1)) z₀ z₀)]
            (L ∘ writtenInExtChartAt (𝓡 (n + 1)) (𝓡 (n + k)) z₀ (fun z : O_U => projVec (Nat.le_succ (n + k)) z.1.1)) := by
          filter_upwards [hcd_w.continuousAt.preimage_mem_nhds (c.d.ψ.open_source.mem_nhds hmem_src)] with u hu
          exact congrArg (euclidAddSubEquiv n k) (congrArg Prod.fst (c.d.eq_pair _ hu))
        exact ((L.contDiff.contDiffAt.comp _ hcd_w).congr_of_eventuallyEq hev).contDiffWithinAt }

lemma openPreimage_ne_base (z : D.OpenPreimage) :
    D.G (snocSwapEquiv (n + k) z.1) ≠ halfSmashBasepoint X (Mθ θ) (mthetaBase θ) :=
  (halfSmashToMO_mem_openDiskMO_iff (D.G (snocSwapEquiv (n + k) z.1))).mp
    (zeroSection_subset_openDiskMO zero_lt_one z.2.2)

private lemma continuous_openPreimage_lift :
    Continuous (fun z : D.OpenPreimage => liftHalfSmashOpen (D.openPreimage_ne_base z)) :=
  (isOpenEmbedding_openDiskToHalfSmash θ).continuous_iff.mpr <| by
    have heq : openDiskToHalfSmash X θ ∘ (fun z : D.OpenPreimage => liftHalfSmashOpen (D.openPreimage_ne_base z)) =
        fun z => D.G (snocSwapEquiv (n + k) z.1) := funext fun z => openDiskToHalfSmash_liftHalfSmashOpen _
    rw [heq]; exact D.G.continuous.comp ((snocSwapEquiv (n + k)).continuous.comp continuous_subtype_val)

def F_U : C(D.OpenPreimage, X) :=
  ⟨fun z => (liftHalfSmashOpen (D.openPreimage_ne_base z)).1, continuous_fst.comp D.continuous_openPreimage_lift⟩

def B_U : C(D.OpenPreimage, θ.B) :=
  ⟨fun z => (liftHalfSmashOpen (D.openPreimage_ne_base z)).2.1.1,
    (Pullback.continuous_proj _ _ θ.map).comp (continuous_subtype_val.comp (continuous_snd.comp D.continuous_openPreimage_lift))⟩

lemma B_U_map (z : D.OpenPreimage) :
    θ.map (D.B_U z) = D.Dext.baseProj (snocSwapEquiv (n + k) z.1)
      (D.Dext.zero_subset ⟨D.openDomain_subset z.2.1, z.2.2⟩) := by
  have hzD := D.Dext.zero_subset ⟨D.openDomain_subset z.2.1, z.2.2⟩
  have h1 := liftOpenDisk_halfSmashToMO (D.openPreimage_ne_base z)
  have h2 := liftOpenDisk_of_smoothNearZero D.Dext.toSmoothNearZeroData hzD
  have hmid : liftOpenDisk ((halfSmashToMO_mem_openDiskMO_iff (D.G (snocSwapEquiv (n + k) z.1))).mpr
      (D.openPreimage_ne_base z)) = liftOpenDisk (D.Dext.mapsTo_openDisk hzD) :=
    (isOpenEmbedding_openDiskToMO k N).injective (by rw [openDiskToMO_liftOpenDisk, openDiskToMO_liftOpenDisk]; rfl)
  exact congrArg (fun p : OpenDiskBundle k N => p.1.1) (h1.symm.trans (hmid.trans h2))

/-- Reassociated ambient embedding `D.OpenPreimage → ℝ^{(n + 1) + k}`. -/
def E_a (z : D.OpenPreimage) : EuclideanSpace ℝ (Fin ((n + 1) + k)) := assocIso n k z.1

lemma contMDiff_E_a : ContMDiff (𝓡 (n + 1)) (𝓡 ((n + 1) + k)) ∞ D.E_a :=
  (assocIso n k).toContinuousLinearEquiv.contDiff.contMDiff.comp D.contMDiff_openPreimage_val

private lemma mfderiv_E_a_apply (z : D.OpenPreimage) (t : TangentSpace (𝓡 (n + 1)) z) :
    (mfderiv (𝓡 (n + 1)) (𝓡 ((n + 1) + k)) D.E_a z t : EuclideanSpace ℝ (Fin ((n + 1) + k))) =
      assocIso n k (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) Subtype.val z t : EuclideanSpace ℝ (Fin (n + k + 1))) := by
  have hmf := ((assocIso n k).toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt.comp z
    ((D.contMDiff_openPreimage_val z).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
  exact DFunLike.congr_fun hmf t

lemma mfderiv_E_a_injective (z : D.OpenPreimage) :
    Injective (mfderiv (𝓡 (n + 1)) (𝓡 ((n + 1) + k)) D.E_a z) := fun t₁ t₂ h => by
  have h1 : assocIso n k (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) Subtype.val z t₁ : EuclideanSpace ℝ (Fin (n + k + 1))) =
      assocIso n k (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) Subtype.val z t₂ : EuclideanSpace ℝ (Fin (n + k + 1))) := by
    rw [← D.mfderiv_E_a_apply z t₁, ← D.mfderiv_E_a_apply z t₂]; exact h
  exact D.mfderiv_openPreimage_val_injective z ((assocIso n k).injective h1)

lemma mem_normalSubspace_E_a_iff (z : D.OpenPreimage) (v : EuclideanSpace ℝ (Fin ((n + 1) + k))) :
    v ∈ normalSubspace (n + 1) D.E_a z ↔ (assocIso n k).symm v ∈ normalSubspace (n + 1) Subtype.val z := by
  rw [normalSubspace, Submodule.mem_orthogonal, normalSubspace, Submodule.mem_orthogonal]
  refine ⟨fun hv w ⟨t, ht⟩ => ?_, fun hv w ⟨t, ht⟩ => ?_⟩
  · have h0 := hv _ ⟨t, rfl⟩
    let tv : EuclideanSpace ℝ (Fin ((n + 1) + k)) := mfderiv (𝓡 (n + 1)) (𝓡 ((n + 1) + k)) D.E_a z t
    let sv : EuclideanSpace ℝ (Fin (n + k + 1)) := mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) Subtype.val z t
    change ⟪tv, v⟫ = 0 at h0; change sv = w at ht
    have htv : tv = assocIso n k sv := D.mfderiv_E_a_apply z t
    rw [htv, ht, ← (assocIso n k).symm.inner_map_map, (assocIso n k).symm_apply_apply] at h0
    exact h0
  · rw [← ht]
    let tv : EuclideanSpace ℝ (Fin ((n + 1) + k)) := mfderiv (𝓡 (n + 1)) (𝓡 ((n + 1) + k)) D.E_a z t
    let sv : EuclideanSpace ℝ (Fin (n + k + 1)) := mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) Subtype.val z t
    change ⟪tv, v⟫ = 0
    have htv : tv = assocIso n k sv := D.mfderiv_E_a_apply z t
    rw [htv, ← (assocIso n k).symm.inner_map_map, (assocIso n k).symm_apply_apply]
    exact hv _ ⟨t, rfl⟩

/-- Normal fiber differential family `A_W : D.OpenPreimage → (ℝ^{(n+1)+k} →L ℝ^N)`. -/
def A_W (z : D.OpenPreimage) : EuclideanSpace ℝ (Fin ((n + 1) + k)) →L[ℝ] EuclideanSpace ℝ (Fin N) :=
  (fderiv ℝ (D.Dext.fiberVec ∘ snocSwapEquiv (n + k)) z.1).comp
    (assocIso n k).symm.toContinuousLinearEquiv.toContinuousLinearMap

lemma contMDiff_A_W : ContMDiff (𝓡 (n + 1))
    𝓘(ℝ, EuclideanSpace ℝ (Fin ((n + 1) + k)) →L[ℝ] EuclideanSpace ℝ (Fin N)) ∞ D.A_W := by
  have hfd_cd : ContDiffOn ℝ ∞ (fun z => fderiv ℝ (D.Dext.fiberVec ∘ snocSwapEquiv (n + k)) z)
      (snocSwapEquiv (n + k) ⁻¹' D.Dext.nbhd) :=
    (D.Dext.contDiffOn_fiber.comp (snocSwapEquiv (n + k)).contDiff.contDiffOn (mapsTo_preimage _ _)).fderiv_of_isOpen
      (m := ∞) (D.Dext.isOpen_nbhd.preimage (snocSwapEquiv (n + k)).continuous) (by simp)
  have hcomp_clm : ContDiff ℝ ∞ (fun L : EuclideanSpace ℝ (Fin (n + k + 1)) →L[ℝ] EuclideanSpace ℝ (Fin N) =>
      L.comp (assocIso n k).symm.toContinuousLinearEquiv.toContinuousLinearMap) :=
    ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin ((n + 1) + k)))
      (EuclideanSpace ℝ (Fin (n + k + 1))) (EuclideanSpace ℝ (Fin N))).flip
      (assocIso n k).symm.toContinuousLinearEquiv.toContinuousLinearMap).contDiff
  intro z₀
  exact (hcomp_clm.contDiffAt.comp z₀.1 (hfd_cd.contDiffAt
    ((D.Dext.isOpen_nbhd.preimage (snocSwapEquiv (n + k)).continuous).mem_nhds
      (D.Dext.zero_subset ⟨D.openDomain_subset z₀.2.1, z₀.2.2⟩)))).contMDiffAt.comp
    z₀ (D.contMDiff_openPreimage_val z₀)

lemma A_W_tangent_eq_zero (z : D.OpenPreimage) {u : EuclideanSpace ℝ (Fin ((n + 1) + k))}
    (hu : u ∈ tangentSubspace (n + 1) D.E_a z) : D.A_W z u = 0 := by
  rcases hu with ⟨t, rfl⟩
  let d := Classical.choice (D.exists_chart z).choose_spec; let c := D.mkChart z (D.exists_chart z).choose d
  have hu' : (assocIso n k).symm (mfderiv (𝓡 (n + 1)) (𝓡 ((n + 1) + k)) D.E_a z t) =
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) Subtype.val z t : EuclideanSpace ℝ (Fin (n + k + 1))) := by
    rw [D.mfderiv_E_a_apply z t]; exact (assocIso n k).symm_apply_apply _
  change fderiv ℝ (D.Dext.fiberVec ∘ snocSwapEquiv (n + k)) z.1 ((assocIso n k).symm (mfderiv (𝓡 (n + 1)) (𝓡 ((n + 1) + k)) D.E_a z t)) = 0; rw [hu']
  let L0 : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + k + 1)) :=
    mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) Subtype.val z
  have hval_fd : HasFDerivAt (fun w => (c.symm w).1) L0 (c z) :=
    ((D.contMDiff_openPreimage_val z).mdifferentiableAt (by simp)).hasMFDerivAt.2.hasFDerivAt
      (by simp [modelWithCornersSelf_coe] : range (𝓡 (n + 1)) ∈ 𝓝 (extChartAt (𝓡 (n + 1)) z z))
  have hfib_diff : DifferentiableAt ℝ (D.Dext.fiberVec ∘ snocSwapEquiv (n + k)) z.1 :=
    ((D.Dext.contDiffOn_fiber.comp (snocSwapEquiv (n + k)).contDiff.contDiffOn (mapsTo_preimage _ _)).contDiffAt
      ((D.Dext.isOpen_nbhd.preimage (snocSwapEquiv (n + k)).continuous).mem_nhds
        (D.Dext.zero_subset ⟨D.openDomain_subset z.2.1, z.2.2⟩))).differentiableAt (by simp)
  have hcomp_zero : ((D.Dext.fiberVec ∘ snocSwapEquiv (n + k)) ∘ (fun w => (c.symm w).1)) =ᶠ[𝓝 (c z)] 0 := by
    filter_upwards [c.open_target.mem_nhds (c.map_source d.mem_source)] with w hw
    exact (D.Dext.mem_zeroSection_iff (D.Dext.zero_subset ⟨D.openDomain_subset (c.symm w).2.1, (c.symm w).2.2⟩)).mp (c.symm w).2.2
  have hfib_at : HasFDerivAt (D.Dext.fiberVec ∘ snocSwapEquiv (n + k))
      (fderiv ℝ (D.Dext.fiberVec ∘ snocSwapEquiv (n + k)) z.1) (c.symm (c z)).1 := by
    rw [c.left_inv d.mem_source]; exact hfib_diff.hasFDerivAt
  exact congrArg (fun M : EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin N) => M t)
    (((hfib_at.comp (c z) hval_fd).congr_of_eventuallyEq hcomp_zero.symm).unique (hasFDerivAt_const 0 (c z)))

end CollaredThetaHomotopyData

end SymmetryPhysics.Topology.GeometricBordism.Theta
