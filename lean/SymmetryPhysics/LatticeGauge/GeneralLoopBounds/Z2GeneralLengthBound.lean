/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.GeneralLoopBounds.Z2CocycleLocalization
import SymmetryPhysics.LatticeGauge.GeneralLoopBounds.Z2GeneralAreaLaw
import SymmetryPhysics.LatticeGauge.GeneralLoopBounds.RectAreaBenchmarks
import SymmetryPhysics.LatticeGauge.Z2Deconfinement.Z2D4PerimeterLaw

/-!
# General-Loop Large-`β` Length Bound for 4D Pure `ℤ₂` Lattice Gauge Theory

Proves a universal large-`β` exponential length lower bound for **EVERY** finite closed mod-2
1-chain `J : ClosedChainZ2` (including arbitrary non-planar, linked, and disconnected
multi-component loops) in 4D pure `ℤ₂` Wilson lattice gauge theory:

1. `z2BulkWilson_general_length_bound`: for every `β` with `(2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1`
   and every `J : ClosedChainZ2`,
   `Real.exp (-z2LengthCoeff β * (J.1.support.card : ℝ)) ≤ z2BulkWilson β J ≤ 1`,
   with `0 < z2LengthCoeff β` (`z2LengthCoeff_pos`) and `Tendsto z2LengthCoeff atTop (𝓝 0)`
   (`tendsto_z2LengthCoeff_zero`).
2. `z2BulkWilson_general_length_bound_rect`: specializing to `rectChainZ2 v₀ R T` recovers the
   exact `2(R + T)` perimeter scaling (with `2^28` replacing the planar-rectangle `2^24` factor
   of `Z2Deconfinement.deconfPerimCoeff` due to the 4D bounding-box anchor scan vs 2D transverse
   slab scan).
-/

open scoped Real BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.GeneralLoopBounds

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.Z2D4 SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.Z2D4Bulk SymmetryPhysics.LatticeGauge.Z2Deconfinement
open SymmetryPhysics.LatticeGauge.PolymerCluster SymmetryPhysics.LatticeGauge.LatticeFreeEnergy
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

noncomputable section

/-! ### 1. General-Loop Low-Temperature Polymer Ratio -/

private lemma cube_biUnion_inj {Γ₁ Γ₂ : Finset CubeClusterZ4}
    (h₁ : IsCompatible incompatCube Γ₁) (h₂ : IsCompatible incompatCube Γ₂)
    (hEq : Γ₁.biUnion CubeClusterZ4.plaqs = Γ₂.biUnion CubeClusterZ4.plaqs) : Γ₁ = Γ₂ := by
  have hSub : ∀ {A B : Finset CubeClusterZ4}, IsCompatible incompatCube A → IsCompatible incompatCube B →
      A.biUnion CubeClusterZ4.plaqs = B.biUnion CubeClusterZ4.plaqs → A ⊆ B := fun {A B} hA hB hAB γ₁ hγ₁ => by
    rcases γ₁.nonempty with ⟨p₀, hp₀⟩
    rcases Finset.mem_biUnion.mp (hAB ▸ Finset.mem_biUnion.mpr ⟨γ₁, hγ₁, hp₀⟩) with ⟨γ₂, hγ₂, hp₀γ₂⟩
    have hWalk : ∀ {C D : Finset CubeClusterZ4} {a b : CubeClusterZ4}, IsCompatible incompatCube D →
        C.biUnion CubeClusterZ4.plaqs = D.biUnion CubeClusterZ4.plaqs → a ∈ C → b ∈ D → p₀ ∈ b.plaqs →
        ∀ {q}, Relation.ReflTransGen (cubeAdjInZ4 a.plaqs) p₀ q → q ∈ b.plaqs := by
      intro C D a b hD hCD ha hb hp0b q hP; induction hP with
      | refl => exact hp0b
      | @tail x y _ hxy ih =>
        rcases Finset.mem_biUnion.mp (hCD ▸ Finset.mem_biUnion.mpr ⟨a, ha, hxy.2.1⟩) with ⟨b', hb', hyb'⟩
        exact (Classical.byContradiction fun hne => hD b hb b' hb' hne ⟨x, ih, y, hyb', hxy.2.2⟩ : b = b') ▸ hyb'
    exact CubeClusterZ4.ext (Finset.Subset.antisymm (fun q hq => hWalk hB hAB hγ₁ hγ₂ hp₀γ₂ (γ₁.connected p₀ hp₀ q hq))
      (fun q hq => hWalk hA hAB.symm hγ₂ hγ₁ hp₀ (γ₂.connected p₀ hp₀γ₂ q hq))) ▸ hγ₂
  exact Finset.Subset.antisymm (hSub h₁ h₂ hEq) (hSub h₂ h₁ hEq.symm)

private lemma cube_decomp_surj {lo : SiteZ4} {L : Fin 4 → ℕ} {ω : Finset PlaqZ4}
    (hω : ω ∈ closedCocyclesInBox lo L) :
    ∃ Γ ∈ (cocyclePolymers lo L).powerset.filter (IsCompatible incompatCube),
      Γ.biUnion CubeClusterZ4.plaqs = ω := by
  classical
  rcases Finset.mem_filter.mp hω with ⟨hSubPow, hCl⟩; have hSub := Finset.mem_powerset.mp hSubPow
  let comp (p : PlaqZ4) : Finset PlaqZ4 := ω.filter (fun q => Relation.ReflTransGen (cubeAdjInZ4 ω) p q)
  have hCompMem : ∀ p ∈ ω, p ∈ comp p := fun p hp => Finset.mem_filter.mpr ⟨hp, .refl⟩
  have hCompConn : ∀ p ∈ ω, IsCubeConnectedZ4 (comp p) := fun p _ a ha b hb => by
    have hLift : ∀ {x y}, x ∈ comp p → Relation.ReflTransGen (cubeAdjInZ4 ω) x y →
        Relation.ReflTransGen (cubeAdjInZ4 (comp p)) x y := by
      intro x y hx hxy; induction hxy with
      | refl => exact .refl
      | @tail u v huv hstep ih =>
        exact ih.tail ⟨Finset.mem_filter.mpr ⟨hstep.1, (Finset.mem_filter.mp hx).2.trans huv⟩,
          Finset.mem_filter.mpr ⟨hstep.2.1, (Finset.mem_filter.mp hx).2.trans (huv.tail hstep)⟩, hstep.2.2⟩
    exact hLift ha ((cubeReach_symm (Finset.mem_filter.mp ha).2).trans (Finset.mem_filter.mp hb).2)
  have hCompClosed : ∀ p ∈ ω, ∀ c : Cube3Z4, cube3InBox lo L c → coboundaryZ4 (comp p) c = 0 := fun p _ c hc => by
    by_cases hHit : ∃ a ∈ comp p, a ∈ cube3FacesZ4 c
    · rcases hHit with ⟨a, ha, hac⟩
      have hRest : coboundaryZ4 (ω \ comp p) c = 0 := Finset.sum_eq_zero fun b hb => by
        simp [show b ∉ ω \ comp p from fun hb' => (Finset.mem_sdiff.mp hb').2
          (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hb').1,
            (Finset.mem_filter.mp ha).2.tail ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_sdiff.mp hb').1,
              sharesCubeZ4_iff.mpr ⟨c, hac, hb⟩⟩⟩)]
      have hC0 := hCl c hc
      rw [← Finset.union_sdiff_of_subset (Finset.filter_subset (fun q => Relation.ReflTransGen (cubeAdjInZ4 ω) p q) ω),
        coboundaryZ4_disjoint_union disjoint_sdiff_self_right, hRest, add_zero] at hC0; exact hC0
    · exact Finset.sum_eq_zero fun a ha => by simp [show a ∉ comp p from fun hac => hHit ⟨a, hac, ha⟩]
  let mkPoly : {p : PlaqZ4 // p ∈ ω} → CubeClusterZ4 := fun x => ⟨comp x.1, ⟨x.1, hCompMem x.1 x.2⟩, hCompConn x.1 x.2⟩
  let Γ : Finset CubeClusterZ4 := ω.attach.image mkPoly
  refine ⟨Γ, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun γ hγ => ?_, fun γ₁ h₁ γ₂ h₂ hne hInc => ?_⟩, ?_⟩
  · rcases Finset.mem_image.mp hγ with ⟨⟨p, hp⟩, _, rfl⟩
    exact mem_cocyclePolymers_iff.mpr ⟨(Finset.filter_subset _ ω).trans hSub, hCompClosed p hp⟩
  · rcases Finset.mem_image.mp h₁ with ⟨⟨p₁, _⟩, _, rfl⟩; rcases Finset.mem_image.mp h₂ with ⟨⟨p₂, _⟩, _, rfl⟩
    rcases hInc with ⟨a, ha, b, hb, hs⟩
    have hp12 : Relation.ReflTransGen (cubeAdjInZ4 ω) p₁ p₂ :=
      ((Finset.mem_filter.mp ha).2.tail ⟨(Finset.mem_filter.mp ha).1, (Finset.mem_filter.mp hb).1, hs⟩).trans
        (cubeReach_symm (Finset.mem_filter.mp hb).2)
    exact hne (CubeClusterZ4.ext (by
      ext q; dsimp only [mkPoly, comp]; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hq, h1q⟩ => ⟨hq, (cubeReach_symm hp12).trans h1q⟩, fun ⟨hq, h2q⟩ => ⟨hq, hp12.trans h2q⟩⟩))
  · ext q; simp only [Γ, Finset.mem_biUnion, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
    exact ⟨fun ⟨_, ⟨p, _, rfl⟩, hq⟩ => (Finset.mem_filter.mp hq).1, fun hq => ⟨mkPoly ⟨q, hq⟩, ⟨q, hq, rfl⟩, hCompMem q hq⟩⟩

private lemma closedCocyclesInBox_sum_eq_polymerZR' (lo : SiteZ4) (L : Fin 4 → ℕ)
    (f : Finset PlaqZ4 → ℝ) (hEmpty : f ∅ = 1)
    (hDisj : ∀ A B : Finset PlaqZ4, Disjoint A B → f (A ∪ B) = f A * f B) :
    (∑ ω ∈ closedCocyclesInBox lo L, f ω) =
      polymerZR incompatCube (fun γ => f γ.plaqs) (cocyclePolymers lo L) := by
  classical
  have hDisjComp : ∀ {Γ : Finset CubeClusterZ4}, IsCompatible incompatCube Γ →
      (Γ : Set CubeClusterZ4).PairwiseDisjoint CubeClusterZ4.plaqs := fun h γ₁ h₁ γ₂ h₂ hne =>
    Finset.disjoint_left.mpr fun p hp1 hp2 => h γ₁ h₁ γ₂ h₂ hne ⟨p, hp1, p, hp2, sharesCubeZ4_refl p⟩
  have hBiUnion : ∀ (Γ : Finset CubeClusterZ4), (Γ : Set CubeClusterZ4).PairwiseDisjoint CubeClusterZ4.plaqs →
      f (Γ.biUnion CubeClusterZ4.plaqs) = ∏ γ ∈ Γ, f γ.plaqs := by
    intro Γ; induction Γ using Finset.induction_on with
    | empty => intro _; simp [hEmpty]
    | insert γ Γ hγΓ ih =>
      intro hP
      have hD : Disjoint γ.plaqs (Γ.biUnion CubeClusterZ4.plaqs) := Finset.disjoint_left.mpr fun p hp1 hp2 => by
        rcases Finset.mem_biUnion.mp hp2 with ⟨γ', hγ', hp2'⟩
        exact Finset.disjoint_left.mp (hP (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hγ') (fun h => hγΓ (h ▸ hγ'))) hp1 hp2'
      rw [Finset.biUnion_insert, Finset.prod_insert hγΓ, hDisj _ _ hD,
        ih (fun a ha b hb hne => hP (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hne)]
  unfold polymerZR
  refine (Finset.sum_bij (fun Γ _ => Γ.biUnion CubeClusterZ4.plaqs) ?_ ?_ ?_ ?_).symm
  · intro Γ hΓ; rcases Finset.mem_filter.mp hΓ with ⟨hSub, hComp⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun p hp => ?_, fun c hc => ?_⟩
    · rcases Finset.mem_biUnion.mp hp with ⟨γ, hγ, hpγ⟩
      exact (mem_cocyclePolymers_iff.mp (Finset.mem_powerset.mp hSub hγ)).1 hpγ
    · have hCobDisj : ∀ (Δ : Finset CubeClusterZ4), Δ ⊆ cocyclePolymers lo L →
          (Δ : Set CubeClusterZ4).PairwiseDisjoint CubeClusterZ4.plaqs → coboundaryZ4 (Δ.biUnion CubeClusterZ4.plaqs) c = 0 := by
        intro Δ; induction Δ using Finset.induction_on with
        | empty => intro _ _; simp [coboundaryZ4]
        | insert γ Δ hγΔ ih =>
          intro hSubΔ hPΔ
          have hD : Disjoint γ.plaqs (Δ.biUnion CubeClusterZ4.plaqs) := Finset.disjoint_left.mpr fun p hp1 hp2 => by
            rcases Finset.mem_biUnion.mp hp2 with ⟨γ', hγ', hp2'⟩
            exact Finset.disjoint_left.mp (hPΔ (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem hγ') (fun h => hγΔ (h ▸ hγ'))) hp1 hp2'
          rw [Finset.biUnion_insert, coboundaryZ4_disjoint_union hD,
            (mem_cocyclePolymers_iff.mp (hSubΔ (Finset.mem_insert_self _ _))).2 c hc,
            ih (fun x hx => hSubΔ (Finset.mem_insert_of_mem hx))
              (fun a ha b hb hne => hPΔ (Finset.mem_insert_of_mem ha) (Finset.mem_insert_of_mem hb) hne), add_zero]
      exact hCobDisj Γ (Finset.mem_powerset.mp hSub) (hDisjComp hComp)
  · intro _ h₁ _ h₂ hEq; exact cube_biUnion_inj (Finset.mem_filter.mp h₁).2 (Finset.mem_filter.mp h₂).2 hEq
  · intro ω hω; rcases cube_decomp_surj hω with ⟨Γ, hΓ, hEq⟩; exact ⟨Γ, hΓ, hEq⟩
  · intro Γ hΓ; exact (hBiUnion Γ (hDisjComp (Finset.mem_filter.mp hΓ).2)).symm

private lemma isClosed2Cocycle4D_iff_map' (lo : SiteZ4) (L : Fin 4 → ℕ) (ω : Finset (Z2D4.Plaq4D L)) :
    IsClosed2Cocycle4D (indicator4D ω) ↔
      ∀ c : Cube3Z4, cube3InBox lo L c → coboundaryZ4 (ω.map (shiftedEmbedPlaq4D lo)) c = 0 := by
  have hIndEq : ∀ (μ ν : Fin 4) (hlt : μ < ν) (v : Site4D L) (hμ : (v μ).1 < L μ) (hν : (v ν).1 < L ν),
      indicator4D ω ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩ =
        if (⟨(μ, ν), hlt⟩, shiftSiteZ4 lo (embedSite4D v)) ∈ ω.map (shiftedEmbedPlaq4D lo) then (1 : ZMod 2) else 0 := by
    intro μ ν hlt v hμ hν; unfold indicator4D
    have hMem : ((⟨(μ, ν), hlt⟩, shiftSiteZ4 lo (embedSite4D v)) : PlaqZ4) ∈ ω.map (shiftedEmbedPlaq4D lo) ↔
        (⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩ : Z2D4.Plaq4D L) ∈ ω := by
      simp only [Finset.mem_map]
      exact ⟨fun ⟨p, hp, hEq⟩ => by
          have hEq' : shiftedEmbedPlaq4D lo p = shiftedEmbedPlaq4D lo ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩ := hEq
          exact (shiftedEmbedPlaq4D lo).injective hEq' ▸ hp,
        fun hp => ⟨⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩, hp, rfl⟩⟩
    exact if_congr hMem.symm rfl rfl
  have hStepEq : ∀ (v : Site4D L) (α : Fin 4) (hα : (v α).1 < L α),
      shiftSiteZ4 lo (embedSite4D (stepSite v α hα)) = stepZ4 (shiftSiteZ4 lo (embedSite4D v)) α := fun v α hα => by
    funext ρ; by_cases hρ : ρ = α
    · subst hρ; simp [shiftSiteZ4, embedSite4D, stepSite, stepZ4]; omega
    · simp [shiftSiteZ4, embedSite4D, stepSite, stepZ4, Function.update_of_ne hρ]
  have hSix : ∀ {σ μ ν ρ : Fin 4} (_ : cube3Dirs σ = (μ, ν, ρ)) (hμν : μ < ν) (hνρ : ν < ρ)
      (v : Site4D L) (hμ : (v μ).1 < L μ) (hν : (v ν).1 < L ν) (hρ : (v ρ).1 < L ρ),
      coboundaryZ4 (ω.map (shiftedEmbedPlaq4D lo)) (σ, shiftSiteZ4 lo (embedSite4D v)) =
        indicator4D ω ⟨μ, ν, ⟨v, hμν, hμ, hν⟩⟩ + indicator4D ω ⟨μ, ν, ⟨stepSite v ρ hρ, hμν, by simp [stepSite, ne_of_lt (lt_trans hμν hνρ), hμ], by simp [stepSite, ne_of_lt hνρ, hν]⟩⟩ +
        indicator4D ω ⟨μ, ρ, ⟨v, lt_trans hμν hνρ, hμ, hρ⟩⟩ + indicator4D ω ⟨μ, ρ, ⟨stepSite v ν hν, lt_trans hμν hνρ, by simp [stepSite, ne_of_lt hμν, hμ], by simp [stepSite, ne_of_gt hνρ, hρ]⟩⟩ +
        indicator4D ω ⟨ν, ρ, ⟨v, hνρ, hν, hρ⟩⟩ + indicator4D ω ⟨ν, ρ, ⟨stepSite v μ hμ, hνρ, by simp [stepSite, ne_of_gt hμν, hν], by simp [stepSite, ne_of_gt (lt_trans hμν hνρ), hρ]⟩⟩ := by
    intro σ μ ν ρ hDir hμν hνρ v hμ hν hρ
    fin_cases σ <;> simp [cube3Dirs] at hDir <;> rcases hDir with ⟨rfl, rfl, rfl⟩ <;>
    · rw [coboundaryZ4_eq_six]; simp only [cube3Dirs]
      rw [hIndEq _ _ hμν v hμ hν,
          hIndEq _ _ hμν (stepSite v _ hρ) (by simp [stepSite, ne_of_lt (lt_trans hμν hνρ), hμ]) (by simp [stepSite, ne_of_lt hνρ, hν]),
          hIndEq _ _ (lt_trans hμν hνρ) v hμ hρ,
          hIndEq _ _ (lt_trans hμν hνρ) (stepSite v _ hν) (by simp [stepSite, ne_of_lt hμν, hμ]) (by simp [stepSite, ne_of_gt hνρ, hρ]),
          hIndEq _ _ hνρ v hν hρ,
          hIndEq _ _ hνρ (stepSite v _ hμ) (by simp [stepSite, ne_of_gt hμν, hν]) (by simp [stepSite, ne_of_gt (lt_trans hμν hνρ), hρ]),
          hStepEq, hStepEq, hStepEq]; rfl
  constructor
  · intro hCl ⟨σ, v⟩ hIn
    rcases cube3InBox_iff.mp hIn with ⟨hLo, hLeσ, hHi⟩
    dsimp only at hLo hLeσ hHi
    let w : Site4D L := fun α => ⟨(v α - lo α).toNat, by
      have := hLo α; by_cases hα : α = σ; (subst hα; omega); have := hHi α hα; omega⟩
    have hw : shiftSiteZ4 lo (embedSite4D w) = v := funext fun α => by simp only [shiftSiteZ4, embedSite4D, w]; have := hLo α; omega
    have hLt : ∀ α : Fin 4, α ≠ σ → (w α).1 < L α := fun α hne => by simp only [w]; have := hLo α; have := hHi α hne; omega
    rw [← hw]; fin_cases σ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hLt ⊢
    · rw [hSix (σ := 0) rfl (by decide) (by decide) w (hLt 1 (by decide)) (hLt 2 (by decide)) (hLt 3 (by decide))]
      exact hCl (by decide) (by decide) w (hLt 1 (by decide)) (hLt 2 (by decide)) (hLt 3 (by decide))
    · rw [hSix (σ := 1) rfl (by decide) (by decide) w (hLt 0 (by decide)) (hLt 2 (by decide)) (hLt 3 (by decide))]
      exact hCl (by decide) (by decide) w (hLt 0 (by decide)) (hLt 2 (by decide)) (hLt 3 (by decide))
    · rw [hSix (σ := 2) rfl (by decide) (by decide) w (hLt 0 (by decide)) (hLt 1 (by decide)) (hLt 3 (by decide))]
      exact hCl (by decide) (by decide) w (hLt 0 (by decide)) (hLt 1 (by decide)) (hLt 3 (by decide))
    · rw [hSix (σ := 3) rfl (by decide) (by decide) w (hLt 0 (by decide)) (hLt 1 (by decide)) (hLt 2 (by decide))]
      exact hCl (by decide) (by decide) w (hLt 0 (by decide)) (hLt 1 (by decide)) (hLt 2 (by decide))
  · intro hZ μ ν ρ hμν hνρ v hμ hν hρ
    have hCube : ∀ σ : Fin 4, cube3Dirs σ = (μ, ν, ρ) → cube3InBox lo L (σ, shiftSiteZ4 lo (embedSite4D v)) := fun σ hEq => by
      rw [cube3InBox_iff]
      refine ⟨fun α => by simp [shiftSiteZ4, embedSite4D], by simp [shiftSiteZ4, embedSite4D]; have := (v σ).2; omega,
        fun α hne => by fin_cases σ <;> simp [cube3Dirs] at hEq <;> rcases hEq with ⟨rfl, rfl, rfl⟩ <;>
          fin_cases α <;> simp at hne <;> simp [shiftSiteZ4, embedSite4D] <;> omega⟩
    fin_cases μ <;> fin_cases ν <;> fin_cases ρ <;> dsimp only at * <;>
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at * <;>
      try (exfalso; revert hμν hνρ; decide)
    · rw [← hSix (σ := 3) rfl hμν hνρ v hμ hν hρ]; exact hZ _ (hCube 3 rfl)
    · rw [← hSix (σ := 2) rfl hμν hνρ v hμ hν hρ]; exact hZ _ (hCube 2 rfl)
    · rw [← hSix (σ := 1) rfl hμν hνρ v hμ hν hρ]; exact hZ _ (hCube 1 rfl)
    · rw [← hSix (σ := 0) rfl hμν hνρ v hμ hν hρ]; exact hZ _ (hCube 0 rfl)

/-- Express `z2ChainBoxExpect lo L J.1 β` as a low-temperature cocycle polymer ratio for ANY
closed mod-2 1-chain `J` and any spanning surface `S₀ ⊆ shiftedBoxPlaqs lo L`. -/
theorem z2ChainBoxExpect_eq_polymerZR_ratio (lo : SiteZ4) (L : Fin 4 → ℕ)
    {J : ClosedChainZ2} (hIn : ChainInBoxZ2 lo L J.1)
    {S₀ : Finset PlaqZ4} (hS₀Sub : S₀ ⊆ shiftedBoxPlaqs lo L)
    (hS₀B : ∀ e : LinkZ4, boundaryZ4 S₀ e = J.1 e) (β : ℝ) :
    z2ChainBoxExpect lo L J.1 β =
      polymerZR incompatCube (lowTempWilsonActivity S₀ β) (cocyclePolymers lo L) /
      polymerZR incompatCube (lowTempActivity β) (cocyclePolymers lo L) := by
  classical
  let A : Finset (Z2D4.Plaq4D L) := Finset.univ.filter fun p => shiftedEmbedPlaq4D lo p ∈ S₀
  have hAMap : A.map (shiftedEmbedPlaq4D lo) = S₀ := by
    ext q; simp only [Finset.mem_map, A, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨_, hp, hEq⟩ => hEq ▸ hp, fun hq => by
      have hq' := hS₀Sub hq; rw [shiftedBoxPlaqs_eq_map] at hq'
      rcases Finset.mem_map.mp hq' with ⟨p, _, rfl⟩; exact ⟨p, hq, rfl⟩⟩
  have hABound : ∀ e : Link4D L, boundary4D A e = if e ∈ restrictChainZ2 lo L J.1 then 1 else 0 := fun e => by
    rw [← boundaryZ4_shiftedMap_embedLink lo A e, hAMap, hS₀B]
    simp only [restrictChainZ2, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases z2_cases (J.1 (shiftedEmbedLink4D lo e)) with h | h <;> simp [h]
  rw [z2ChainBoxExpect_eq_wilsonSurfaceExpect4D lo L hIn hABound β, wilsonSurfaceExpect4D_eq_cocycle_ratio]
  have hSumBij : ∀ (f : Finset PlaqZ4 → ℝ),
      (∑ ω ∈ closedCocycles4D L, f (ω.map (shiftedEmbedPlaq4D lo))) = ∑ ω ∈ closedCocyclesInBox lo L, f ω := fun f => by
    refine Finset.sum_bij (fun ω _ => ω.map (shiftedEmbedPlaq4D lo)) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro ω hω
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, (isClosed2Cocycle4D_iff_map' lo L ω).mp (Finset.mem_filter.mp hω).2⟩
      rw [shiftedBoxPlaqs_eq_map]; exact Finset.map_subset_map.mpr (Finset.subset_univ ω)
    · intro ω₁ _ ω₂ _ hEq; ext p
      simpa [Finset.mem_map] using congrArg (fun S : Finset PlaqZ4 => shiftedEmbedPlaq4D lo p ∈ S) hEq
    · intro ω hω; rcases Finset.mem_filter.mp hω with ⟨hSub, hCl⟩
      let X : Finset (Z2D4.Plaq4D L) := Finset.univ.filter (fun p => shiftedEmbedPlaq4D lo p ∈ ω)
      have hMap : X.map (shiftedEmbedPlaq4D lo) = ω := by
        ext q; simp only [X, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨p, hp, hEq⟩ => hEq ▸ hp, fun hq => by
          have hq' := Finset.mem_powerset.mp hSub hq; rw [shiftedBoxPlaqs_eq_map] at hq'
          rcases Finset.mem_map.mp hq' with ⟨p, _, rfl⟩; exact ⟨p, hq, rfl⟩⟩
      exact ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isClosed2Cocycle4D_iff_map' lo L X).mpr (hMap.symm ▸ hCl)⟩, hMap⟩
  have hCoc : (∑ ω ∈ closedCocycles4D L, z2Spin (∑ _p ∈ ω ∩ A, (1 : ZMod 2)) * (Real.exp (-2 * β)) ^ ω.card) /
      (∑ ω ∈ closedCocycles4D L, (Real.exp (-2 * β)) ^ ω.card) =
      (∑ ω ∈ closedCocyclesInBox lo L, z2Spin (∑ _p ∈ ω ∩ S₀, (1 : ZMod 2)) * (Real.exp (-2 * β)) ^ ω.card) /
      (∑ ω ∈ closedCocyclesInBox lo L, (Real.exp (-2 * β)) ^ ω.card) := by
    congr 1
    · rw [← hSumBij]; exact Finset.sum_congr rfl fun ω _ => by
        rw [Finset.card_map, ← hAMap, ← Finset.map_inter, Finset.sum_map]
    · rw [← hSumBij]; exact Finset.sum_congr rfl fun ω _ => by rw [Finset.card_map]
  rw [hCoc]
  have hNum := closedCocyclesInBox_sum_eq_polymerZR' lo L
    (fun ω => z2Spin (∑ _p ∈ ω ∩ S₀, (1 : ZMod 2)) * (Real.exp (-2 * β)) ^ ω.card)
    (by simp [z2Spin_zero])
    (fun X Y hXY => by
      have hDI : Disjoint (X ∩ S₀) (Y ∩ S₀) :=
        Finset.disjoint_left.mpr fun p h1 h2 => Finset.disjoint_left.mp hXY (Finset.mem_inter.mp h1).1 (Finset.mem_inter.mp h2).1
      rw [Finset.union_inter_distrib_right, Finset.sum_union hDI, z2Spin_add, Finset.card_union_of_disjoint hXY, pow_add]; ring)
  have hDen := closedCocyclesInBox_sum_eq_polymerZR' lo L (fun ω => (Real.exp (-2 * β)) ^ ω.card)
    (by simp) (fun X Y hXY => by rw [Finset.card_union_of_disjoint hXY, pow_add])
  rw [hNum, hDen]; rfl

/-! ### 2. General-Loop Length Coefficient & Infinite-Volume Length Lower Bound -/

/-- Universal large-`β` general-loop length coefficient for 4D pure `ℤ₂` LGT, strictly positive
for `2^34 * exp(-2β) < 1` and vanishing as `β → ∞`. -/
def z2LengthCoeff (β : ℝ) : ℝ :=
  24 * ((2 : ℝ) ^ 28 * Real.exp 1 * Real.exp (-2 * β)) /
    (1 - (2 : ℝ) ^ 28 * Real.exp 1 * Real.exp (-2 * β))

lemma z2LengthCoeff_bounds {β : ℝ} (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1) :
    (2 : ℝ) ^ 28 * Real.exp 1 * Real.exp (-2 * β) < 1 / 16 ∧ 0 < z2LengthCoeff β := by
  have heβ : 0 < Real.exp (-2 * β) := Real.exp_pos _
  have he4 := exp_one_le_four
  have hq : (2 : ℝ) ^ 28 * Real.exp 1 * Real.exp (-2 * β) < 1 / 16 := by
    have h1 : (2 : ℝ) ^ 28 * Real.exp 1 * Real.exp (-2 * β) ≤ (2 : ℝ) ^ 30 * Real.exp (-2 * β) := by
      calc _ ≤ (2 : ℝ) ^ 28 * 4 * Real.exp (-2 * β) := by nlinarith
        _ = (2 : ℝ) ^ 30 * Real.exp (-2 * β) := by norm_num
    nlinarith [show (2 : ℝ) ^ 34 = 16 * (2 : ℝ) ^ 30 by norm_num]
  exact ⟨hq, div_pos (by positivity) (by linarith)⟩

lemma z2LengthCoeff_pos {β : ℝ} (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1) :
    0 < z2LengthCoeff β := (z2LengthCoeff_bounds hLarge).2

theorem tendsto_z2LengthCoeff_zero : Tendsto z2LengthCoeff atTop (𝓝 0) := by
  have hExp : Tendsto (fun β : ℝ => Real.exp (-2 * β)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) tendsto_id)
  have hQ : Tendsto (fun β : ℝ => (2 : ℝ) ^ 28 * Real.exp 1 * Real.exp (-2 * β)) atTop (𝓝 0) := by
    simpa using hExp.const_mul ((2 : ℝ) ^ 28 * Real.exp 1)
  have hNum : Tendsto (fun β : ℝ => 24 * ((2 : ℝ) ^ 28 * Real.exp 1 * Real.exp (-2 * β))) atTop (𝓝 0) := by
    simpa using hQ.const_mul 24
  have hDen : Tendsto (fun β : ℝ => 1 - (2 : ℝ) ^ 28 * Real.exp 1 * Real.exp (-2 * β)) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hQ
  have hDiv : Tendsto (fun β : ℝ =>
      (24 * ((2 : ℝ) ^ 28 * Real.exp 1 * Real.exp (-2 * β))) /
      (1 - (2 : ℝ) ^ 28 * Real.exp 1 * Real.exp (-2 * β))) atTop (𝓝 (0 / 1)) :=
    hNum.div hDen one_ne_zero
  unfold z2LengthCoeff
  simpa only [zero_div] using hDiv

private lemma two_mul_add_one_pow4_le (m : ℕ) (hm : 1 ≤ m) : (2 * m + 1) ^ 4 ≤ (2 ^ 8) ^ m := by
  have hLin : ∀ k : ℕ, 1 ≤ k → 2 * k + 1 ≤ 4 ^ k := by
    intro k; induction k with
    | zero => intro h; omega
    | succ k ih =>
      intro _; rcases Nat.eq_zero_or_pos k with rfl | hk
      · norm_num
      · have := ih hk; rw [pow_succ]; omega
  calc (2 * m + 1) ^ 4 ≤ (4 ^ m) ^ 4 := Nat.pow_le_pow_left (hLin m hm) 4
    _ = (2 ^ 8) ^ m := by rw [← pow_mul, ← pow_mul, show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]; congr 1; ring

private def ballPlaqsZ4 (x : SiteZ4) (m : ℕ) : Finset PlaqZ4 :=
  let I (ρ : Fin 4) := Finset.Icc (x ρ - (m : ℤ)) (x ρ + (m : ℤ))
  ((Finset.univ : Finset DirPair4) ×ˢ (I 0 ×ˢ I 1 ×ˢ I 2 ×ˢ I 3)).image fun t =>
    (t.1, fun ρ => match ρ with | ⟨0, _⟩ => t.2.1 | ⟨1, _⟩ => t.2.2.1 | ⟨2, _⟩ => t.2.2.2.1 | ⟨3, _⟩ => t.2.2.2.2)

private lemma mem_ballPlaqsZ4 {x : SiteZ4} {m : ℕ} {p : PlaqZ4}
    (h : ∀ ρ : Fin 4, x ρ - (m : ℤ) ≤ p.2 ρ ∧ p.2 ρ ≤ x ρ + (m : ℤ)) : p ∈ ballPlaqsZ4 x m := by
  refine Finset.mem_image.mpr ⟨(p.1, p.2 0, p.2 1, p.2 2, p.2 3), ?_, ?_⟩
  · exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (h 0),
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (h 1), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (h 2),
        Finset.mem_Icc.mpr (h 3)⟩⟩⟩⟩
  · exact Prod.ext rfl (funext fun ρ => by fin_cases ρ <;> rfl)

private lemma card_ballPlaqsZ4_le (x : SiteZ4) (m : ℕ) : (ballPlaqsZ4 x m).card ≤ 6 * (2 * m + 1) ^ 4 := by
  have hDir : (Finset.univ : Finset DirPair4).card = 6 := by decide
  have hI : ∀ ρ : Fin 4, (Finset.Icc (x ρ - (m : ℤ)) (x ρ + (m : ℤ))).card = 2 * m + 1 := fun ρ => by simp; omega
  refine Finset.card_image_le.trans ?_
  rw [Finset.card_product, hDir, Finset.card_product, Finset.card_product, Finset.card_product,
    hI 0, hI 1, hI 2, hI 3]; ring_nf; exact le_rfl

private lemma sum_S1_le {lo : SiteZ4} {L : Fin 4 → ℕ} {J : ClosedChainZ2} {S₀ : Finset PlaqZ4}
    (hS₀B : ∀ e : LinkZ4, boundaryZ4 S₀ e = J.1 e) {β : ℝ} (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1)
    (S1 : Finset CubeClusterZ4)
    (hS1Mem : ∀ γ ∈ S1, γ ∈ cocyclePolymers lo L ∧ (∑ _p ∈ γ.plaqs ∩ S₀, (1 : ZMod 2)) = 1 ∧
      ∀ c : Cube3Z4, coboundaryZ4 γ.plaqs c = 0) :
    (∑ γ ∈ S1, lowTempActivity β γ * Real.exp (aLow γ)) ≤
      (z2LengthCoeff β / 2) * (J.1.support.card : ℝ) := by
  classical
  set eβ := Real.exp (-2 * β) with heβ
  set q1 := (2 : ℝ) ^ 28 * Real.exp 1 * eβ with hq1_def
  have ⟨hq1, _⟩ := z2LengthCoeff_bounds hLarge
  have hq1_nn : 0 ≤ q1 := by positivity
  set N := (shiftedBoxPlaqs lo L).card
  have hGroup : (∑ γ ∈ S1, lowTempActivity β γ * Real.exp (aLow γ)) =
      ∑ m ∈ Finset.Icc 1 N, ((S1.filter (fun γ => γ.plaqs.card = m)).card : ℝ) * (Real.exp 1 * eβ) ^ m := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun γ : CubeClusterZ4 => γ.plaqs.card) (t := Finset.Icc 1 N)]
    · refine Finset.sum_congr rfl fun m _ => ?_
      have hTerm : ∀ γ ∈ S1.filter (fun γ => γ.plaqs.card = m),
          lowTempActivity β γ * Real.exp (aLow γ) = (Real.exp 1 * eβ) ^ m := fun γ hγ => by
        rw [lowTempActivity, aLow, (Finset.mem_filter.mp hγ).2, mul_pow,
          mul_comm (Real.exp 1 ^ m), ← Real.exp_nat_mul (1 : ℝ) m, mul_one]
      rw [Finset.sum_congr rfl hTerm, Finset.sum_const, nsmul_eq_mul]
    · intro γ hγ; exact Finset.mem_Icc.mpr ⟨Finset.card_pos.mpr γ.nonempty,
        Finset.card_le_card (mem_cocyclePolymers_iff.mp (hS1Mem γ hγ).1).1⟩
  have hCount1 : ∀ m ∈ Finset.Icc 1 N, (S1.filter (fun γ => γ.plaqs.card = m)).card ≤ 12 * J.1.support.card * (2 ^ 28) ^ m := fun m hm => by
    have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
    set Anchors := J.1.support.biUnion fun e => ballPlaqsZ4 e.2 m
    have hAnch : Anchors.card ≤ J.1.support.card * (6 * (2 * m + 1) ^ 4) :=
      Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun e _ => card_ballPlaqsZ4_le e.2 m).trans (by simp))
    have hMaps : ∀ γ ∈ S1.filter (fun γ => γ.plaqs.card = m),
        γ.plaqs ∈ Anchors.biUnion (fun p => cubeFrontierClusters (shiftedBoxPlaqs lo L) {p} m) := fun γ hγ => by
      rcases Finset.mem_filter.mp hγ with ⟨hS1m, hCard⟩
      rcases hS1Mem γ hS1m with ⟨hΛm, hOdd, hAllCl⟩
      obtain ⟨e, heJ, hBall⟩ := odd_globally_closed_meets_loop hS₀B hAllCl hOdd
      rcases γ.nonempty with ⟨p, hpγ⟩
      have hpA : p ∈ Anchors := Finset.mem_biUnion.mpr ⟨e, heJ, mem_ballPlaqsZ4 (by rw [← hCard]; exact hBall p hpγ)⟩
      exact Finset.mem_biUnion.mpr ⟨p, hpA, mem_cubeFrontierClusters_iff.mpr
        ⟨(mem_cocyclePolymers_iff.mp hΛm).1, hCard,
          fun q hq => ⟨p, hpγ, Finset.mem_singleton_self p, γ.connected p hpγ q hq⟩⟩⟩
    calc (S1.filter (fun γ => γ.plaqs.card = m)).card
        ≤ (Anchors.biUnion (fun p => cubeFrontierClusters (shiftedBoxPlaqs lo L) {p} m)).card :=
          Finset.card_le_card_of_injOn CubeClusterZ4.plaqs hMaps (fun _ _ _ _ h => CubeClusterZ4.ext h)
      _ ≤ ∑ p ∈ Anchors, (cubeFrontierClusters (shiftedBoxPlaqs lo L) {p} m).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ Anchors, 2 * (2 ^ 20) ^ m := Finset.sum_le_sum fun p _ => by
          simpa using card_cubeFrontierClusters_le (shiftedBoxPlaqs lo L) m {p}
      _ = Anchors.card * (2 * (2 ^ 20) ^ m) := by simp
      _ ≤ (J.1.support.card * (6 * (2 * m + 1) ^ 4)) * (2 * (2 ^ 20) ^ m) := Nat.mul_le_mul_right _ hAnch
      _ = 12 * J.1.support.card * ((2 * m + 1) ^ 4 * (2 ^ 20) ^ m) := by ring
      _ ≤ 12 * J.1.support.card * ((2 ^ 8) ^ m * (2 ^ 20) ^ m) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (two_mul_add_one_pow4_le m hm1))
      _ = 12 * J.1.support.card * (2 ^ 28) ^ m := by rw [← mul_pow, ← pow_add]
  rw [hGroup]
  calc _ ≤ ∑ m ∈ Finset.Icc 1 N, (12 * (J.1.support.card : ℝ)) * q1 ^ m := Finset.sum_le_sum fun m hm => by
        have hC : ((S1.filter (fun γ => γ.plaqs.card = m)).card : ℝ) ≤ 12 * (J.1.support.card : ℝ) * ((2 : ℝ) ^ 28) ^ m := by
          have hNat : ((S1.filter (fun γ => γ.plaqs.card = m)).card : ℝ) ≤
              ((12 * J.1.support.card * (2 ^ 28) ^ m : ℕ) : ℝ) := Nat.cast_le.mpr (hCount1 m hm)
          simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hNat
        calc _ ≤ (12 * (J.1.support.card : ℝ) * ((2 : ℝ) ^ 28) ^ m) * (Real.exp 1 * eβ) ^ m :=
              mul_le_mul_of_nonneg_right hC (by positivity)
          _ = (12 * (J.1.support.card : ℝ)) * q1 ^ m := by
              rw [mul_assoc, ← mul_pow, show (2 : ℝ) ^ 28 * (Real.exp 1 * eβ) = q1 by rw [hq1_def, mul_assoc]]
    _ = (12 * (J.1.support.card : ℝ)) * ∑ m ∈ Finset.Icc 1 N, q1 ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ (12 * (J.1.support.card : ℝ)) * (q1 ^ 1 / (1 - q1)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Icc_le hq1_nn (by linarith) 1 N) (by positivity)
    _ = (z2LengthCoeff β / 2) * (J.1.support.card : ℝ) := by
        have hC1 : z2LengthCoeff β = 24 * q1 / (1 - q1) := by rw [z2LengthCoeff, ← heβ, ← hq1_def]
        rw [hC1, pow_one]; ring

private lemma sum_S2_le {lo : SiteZ4} {L : Fin 4 → ℕ} {S₀ : Finset PlaqZ4}
    {β : ℝ} (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1) (M : ℕ)
    (S2 : Finset CubeClusterZ4)
    (hS2Mem : ∀ γ ∈ S2, γ ∈ cocyclePolymers lo L ∧ (∑ _p ∈ γ.plaqs ∩ S₀, (1 : ZMod 2)) = 1 ∧ M ≤ γ.plaqs.card) :
    (∑ γ ∈ S2, lowTempActivity β γ * Real.exp (aLow γ)) ≤
      (deconfTransPrefactor β / 2) * (S₀.card : ℝ) * (deconfTransRate β) ^ M := by
  classical
  set eβ := Real.exp (-2 * β) with heβ
  set q2 := deconfTransRate β with hq2_def
  have ⟨_, hq2, _, _, hq2Pos⟩ := deconf_window_bounds hLarge
  set N := (shiftedBoxPlaqs lo L).card
  have hGroup : (∑ γ ∈ S2, lowTempActivity β γ * Real.exp (aLow γ)) =
      ∑ m ∈ Finset.Icc M N, ((S2.filter (fun γ => γ.plaqs.card = m)).card : ℝ) * (Real.exp 1 * eβ) ^ m := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun γ : CubeClusterZ4 => γ.plaqs.card) (t := Finset.Icc M N)]
    · refine Finset.sum_congr rfl fun m _ => ?_
      have hTerm : ∀ γ ∈ S2.filter (fun γ => γ.plaqs.card = m),
          lowTempActivity β γ * Real.exp (aLow γ) = (Real.exp 1 * eβ) ^ m := fun γ hγ => by
        rw [lowTempActivity, aLow, (Finset.mem_filter.mp hγ).2, mul_pow,
          mul_comm (Real.exp 1 ^ m), ← Real.exp_nat_mul (1 : ℝ) m, mul_one]
      rw [Finset.sum_congr rfl hTerm, Finset.sum_const, nsmul_eq_mul]
    · intro γ hγ; exact Finset.mem_Icc.mpr ⟨(hS2Mem γ hγ).2.2,
        Finset.card_le_card (mem_cocyclePolymers_iff.mp (hS2Mem γ hγ).1).1⟩
  have hCount2 : ∀ m : ℕ, (S2.filter (fun γ => γ.plaqs.card = m)).card ≤ 2 * S₀.card * (2 ^ 20) ^ m := fun m => by
    have hMaps : ∀ γ ∈ S2.filter (fun γ => γ.plaqs.card = m),
        γ.plaqs ∈ S₀.biUnion (fun p => cubeFrontierClusters (shiftedBoxPlaqs lo L) {p} m) := fun γ hγ => by
      rcases Finset.mem_filter.mp hγ with ⟨hS2m, hCard⟩
      rcases hS2Mem γ hS2m with ⟨hΛm, hOdd, _⟩
      have hNe : (γ.plaqs ∩ S₀).Nonempty := by
        by_contra hE; rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.sum_empty] at hOdd; exact zero_ne_one hOdd
      rcases hNe with ⟨p, hp⟩; rcases Finset.mem_inter.mp hp with ⟨hpγ, hpS⟩
      exact Finset.mem_biUnion.mpr ⟨p, hpS, mem_cubeFrontierClusters_iff.mpr
        ⟨(mem_cocyclePolymers_iff.mp hΛm).1, hCard,
          fun q hq => ⟨p, hpγ, Finset.mem_singleton_self p, γ.connected p hpγ q hq⟩⟩⟩
    calc (S2.filter (fun γ => γ.plaqs.card = m)).card
        ≤ (S₀.biUnion (fun p => cubeFrontierClusters (shiftedBoxPlaqs lo L) {p} m)).card :=
          Finset.card_le_card_of_injOn CubeClusterZ4.plaqs hMaps (fun _ _ _ _ h => CubeClusterZ4.ext h)
      _ ≤ ∑ p ∈ S₀, (cubeFrontierClusters (shiftedBoxPlaqs lo L) {p} m).card := Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ S₀, 2 * (2 ^ 20) ^ m := Finset.sum_le_sum fun p _ => by
          simpa using card_cubeFrontierClusters_le (shiftedBoxPlaqs lo L) m {p}
      _ = 2 * S₀.card * (2 ^ 20) ^ m := by simp; ring
  rw [hGroup]
  calc _ ≤ ∑ m ∈ Finset.Icc M N, (2 * (S₀.card : ℝ)) * q2 ^ m := Finset.sum_le_sum fun m _ => by
        have hC : ((S2.filter (fun γ => γ.plaqs.card = m)).card : ℝ) ≤ 2 * (S₀.card : ℝ) * ((2 : ℝ) ^ 20) ^ m := by
          have hNat : ((S2.filter (fun γ => γ.plaqs.card = m)).card : ℝ) ≤
              ((2 * S₀.card * (2 ^ 20) ^ m : ℕ) : ℝ) := Nat.cast_le.mpr (hCount2 m)
          simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hNat
        calc _ ≤ (2 * (S₀.card : ℝ) * ((2 : ℝ) ^ 20) ^ m) * (Real.exp 1 * eβ) ^ m :=
              mul_le_mul_of_nonneg_right hC (by positivity)
          _ = (2 * (S₀.card : ℝ)) * q2 ^ m := by
              rw [mul_assoc, ← mul_pow, show (2 : ℝ) ^ 20 * (Real.exp 1 * eβ) = q2 by rw [hq2_def, deconfTransRate, heβ, mul_assoc]]
    _ = (2 * (S₀.card : ℝ)) * ∑ m ∈ Finset.Icc M N, q2 ^ m := (Finset.mul_sum _ _ _).symm
    _ ≤ (2 * (S₀.card : ℝ)) * (q2 ^ M / (1 - q2)) :=
        mul_le_mul_of_nonneg_left (geom_sum_Icc_le hq2Pos.le (by linarith) M N) (by positivity)
    _ = (deconfTransPrefactor β / 2) * (S₀.card : ℝ) * q2 ^ M := by
        have hC2 : deconfTransPrefactor β = 4 / (1 - q2) := by rw [deconfTransPrefactor, ← hq2_def]
        rw [hC2]; ring

/-- **Infinite-Volume General-Loop Large-`β` Length Bound for 4D Pure `ℤ₂`:**
For EVERY `β` with `2^34 * exp(-2β) < 1` and EVERY finite closed mod-2 1-chain `J : ClosedChainZ2`
(arbitrary non-planar, linked, or disconnected multi-component loops),
`exp(-z2LengthCoeff β * |J.1.support|) ≤ z2BulkWilson β J ≤ 1`. -/
theorem z2BulkWilson_general_length_bound {β : ℝ} (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1)
    (J : ClosedChainZ2) :
    Real.exp (-z2LengthCoeff β * (J.1.support.card : ℝ)) ≤ z2BulkWilson β J ∧
    z2BulkWilson β J ≤ 1 := by
  classical
  have hβPos : 0 < β := by
    by_contra hLe; push Not at hLe
    have h1 : (1 : ℝ) ≤ Real.exp (-2 * β) := Real.one_le_exp (by linarith)
    have : (2 : ℝ) ^ 34 * 1 ≤ (2 : ℝ) ^ 34 * Real.exp (-2 * β) := mul_le_mul_of_nonneg_left h1 (by positivity)
    linarith [show (1 : ℝ) < (2 : ℝ) ^ 34 by norm_num]
  refine ⟨?_, (z2BulkWilson_bounds J hβPos.le).2⟩
  obtain ⟨lo₀, L₀, hIn₀⟩ := exists_box_containing_chain J.1
  obtain ⟨S₀, hS₀Sub₀, hS₀B⟩ := exists_spanning_surface_Z2_in_box hIn₀
  let R₀ : ℕ := S₀.sup fun p => (Finset.univ : Finset (Fin 4)).sup fun α => (p.2 α).natAbs
  have hS₀Rad : ∀ p ∈ S₀, ∀ α : Fin 4, -(R₀ : ℤ) ≤ p.2 α ∧ p.2 α ≤ (R₀ : ℤ) := fun p hp α => by
    have h1 : (p.2 α).natAbs ≤ R₀ :=
      le_trans (Finset.le_sup (f := fun α : Fin 4 => (p.2 α).natAbs) (Finset.mem_univ α))
        (Finset.le_sup (f := fun p : PlaqZ4 => (Finset.univ : Finset (Fin 4)).sup fun α => (p.2 α).natAbs) hp)
    rcases Int.natAbs_eq (p.2 α) with h | h <;> omega
  set q2 := deconfTransRate β
  have ⟨_, hq2, _, _, hq2Pos⟩ := deconf_window_bounds hLarge
  have hEv : ∀ᶠ n : ℕ in atTop,
      Real.exp (-z2LengthCoeff β * (J.1.support.card : ℝ) -
        deconfTransPrefactor β * (S₀.card : ℝ) * q2 ^ (n - (R₀ + 1))) ≤
      z2ChainBoxExpect (centeredBox n).lo (centeredBox n).L J.1 β := by
    filter_upwards [isExhaustionZ4_centeredBox.eventually_boxLe lo₀ L₀, eventually_ge_atTop (R₀ + 2)] with n hLe hnR
    set lo := (centeredBox n).lo; set L := (centeredBox n).L
    have hIn : ChainInBoxZ2 lo L J.1 := chainInBoxZ2_mono hLe hIn₀
    have hS₀Sub : S₀ ⊆ shiftedBoxPlaqs lo L := fun p hp => by
      have h0 := mem_shiftedBoxPlaqs_iff.mp (hS₀Sub₀ hp)
      exact mem_shiftedBoxPlaqs_iff.mpr fun α => ⟨le_trans (hLe α).1 (h0 α).1, le_trans (h0 α).2 (hLe α).2⟩
    rw [z2ChainBoxExpect_eq_polymerZR_ratio lo L hIn hS₀Sub hS₀B β]
    set Λ := cocyclePolymers lo L
    set S := Λ.filter (fun γ => (∑ _p ∈ γ.plaqs ∩ S₀, (1 : ZMod 2)) = 1)
    have hKP := koteckyPreissCond_lowTemp lo L hLarge (abs_lowTempActivity β)
    have hAgree : ∀ γ ∈ Λ \ S, lowTempWilsonActivity S₀ β γ = lowTempActivity β γ := fun γ hγ => by
      have hNot1 : (∑ _p ∈ γ.plaqs ∩ S₀, (1 : ZMod 2)) ≠ 1 := fun h1 =>
        (Finset.mem_sdiff.mp hγ).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hγ).1, h1⟩)
      simp [lowTempWilsonActivity, lowTempActivity, (z2_cases _).resolve_right hNot1, z2Spin_zero]
    have hRatio := polymerZR_ratio_ge_of_agree_outside incompatCube_refl incompatCube_symm
      (Finset.filter_subset _ Λ) hAgree (fun γ _ => by rw [abs_lowTempWilsonActivity, abs_lowTempActivity]) hKP
    refine le_trans (Real.exp_le_exp.mpr ?_) hRatio
    set S1 := S.filter (fun γ => ∀ c : Cube3Z4, coboundaryZ4 γ.plaqs c = 0)
    set S2 := S.filter (fun γ => n - (R₀ + 1) ≤ γ.plaqs.card)
    have hSsub : S ⊆ S1 ∪ S2 := fun γ hγ => by
      by_cases hAll : ∀ c : Cube3Z4, coboundaryZ4 γ.plaqs c = 0
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hγ, hAll⟩)
      · refine Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hγ, ?_⟩)
        push Not at hAll; obtain ⟨c, hcNe⟩ := hAll
        have hΛγ := (Finset.mem_filter.mp hγ).1
        have hNotIn : ¬ cube3InBox lo L c := fun hInC => hcNe ((mem_cocyclePolymers_iff.mp hΛγ).2 c hInC)
        obtain ⟨p₁, hp₁c, hp₁γ⟩ : ∃ p₁ ∈ cube3FacesZ4 c, p₁ ∈ γ.plaqs := by
          by_contra hNo; push Not at hNo; exact hcNe (Finset.sum_eq_zero fun p hp => if_neg (hNo p hp))
        obtain ⟨q₁, hq₁c, hq₁Out⟩ : ∃ q₁ ∈ cube3FacesZ4 c, q₁ ∉ shiftedBoxPlaqs lo L := by
          by_contra hNo; push Not at hNo; exact hNotIn (fun q hq => hNo q hq)
        have hStepPQ := plaqSite_step_of_sharesCube (sharesCubeZ4_iff.mpr ⟨c, hp₁c, hq₁c⟩)
        have hNotAll : ¬ ∀ α : Fin 4, lo α ≤ plaqLoZ4 q₁ α ∧ plaqHiZ4 q₁ α ≤ lo α + (L α : ℤ) :=
          fun h => hq₁Out (mem_shiftedBoxPlaqs_iff.mpr h)
        push Not at hNotAll; obtain ⟨α, hα⟩ := hNotAll
        have hOdd := (Finset.mem_filter.mp hγ).2
        have hNeInt : (γ.plaqs ∩ S₀).Nonempty := by
          by_contra hE; rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.sum_empty] at hOdd; exact zero_ne_one hOdd
        obtain ⟨r, hrInt⟩ := hNeInt; rcases Finset.mem_inter.mp hrInt with ⟨hrγ, hrS₀⟩
        have hDist := cubeConnected_coord_dist_le α γ.plaqs.card γ.plaqs rfl hrγ (γ.connected r hrγ p₁ hp₁γ)
        have hRad := hS₀Rad r hrS₀ α; have hPQ := hStepPQ α
        have hLoQ : plaqLoZ4 q₁ α = q₁.2 α := rfl
        have hHiQ : plaqHiZ4 q₁ α ≤ q₁.2 α + 1 := by unfold plaqHiZ4; split_ifs <;> omega
        have hBoxLo : lo α = -(n : ℤ) := rfl
        have hBoxHi : lo α + (L α : ℤ) = (n : ℤ) := by dsimp only [lo, L, centeredBox]; omega
        by_cases hLeft : lo α ≤ plaqLoZ4 q₁ α
        · have hRight := hα hLeft; omega
        · omega
    have hSplit : (∑ γ ∈ S, |lowTempActivity β γ| * Real.exp (aLow γ)) ≤
        (∑ γ ∈ S1, lowTempActivity β γ * Real.exp (aLow γ)) +
        (∑ γ ∈ S2, lowTempActivity β γ * Real.exp (aLow γ)) := by
      simp_rw [abs_lowTempActivity]
      have hUI := Finset.sum_union_inter (s₁ := S1) (s₂ := S2) (f := fun γ => lowTempActivity β γ * Real.exp (aLow γ))
      have hInt : 0 ≤ ∑ γ ∈ S1 ∩ S2, lowTempActivity β γ * Real.exp (aLow γ) :=
        Finset.sum_nonneg fun _ _ => by unfold lowTempActivity; positivity
      exact (Finset.sum_le_sum_of_subset_of_nonneg hSsub fun _ _ _ => by unfold lowTempActivity; positivity).trans (by linarith)
    have hS1 := sum_S1_le (lo := lo) (L := L) hS₀B hLarge S1 fun γ hγ =>
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1,
       (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2, (Finset.mem_filter.mp hγ).2⟩
    have hS2 := sum_S2_le (lo := lo) (L := L) (S₀ := S₀) hLarge (n - (R₀ + 1)) S2 fun γ hγ =>
      ⟨(Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).1,
       (Finset.mem_filter.mp (Finset.mem_filter.mp hγ).1).2, (Finset.mem_filter.mp hγ).2⟩
    linarith
  have hPow0 : Tendsto (fun n : ℕ => q2 ^ (n - (R₀ + 1))) atTop (𝓝 0) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq2Pos.le (by linarith)).comp (tendsto_sub_atTop_nat (R₀ + 1))
  have hLhsLim : Tendsto (fun n : ℕ =>
      Real.exp (-z2LengthCoeff β * (J.1.support.card : ℝ) -
        deconfTransPrefactor β * (S₀.card : ℝ) * q2 ^ (n - (R₀ + 1))))
      atTop (𝓝 (Real.exp (-z2LengthCoeff β * (J.1.support.card : ℝ)))) := by
    have hSub : Tendsto (fun n : ℕ =>
        -z2LengthCoeff β * (J.1.support.card : ℝ) -
          deconfTransPrefactor β * (S₀.card : ℝ) * q2 ^ (n - (R₀ + 1)))
        atTop (𝓝 (-z2LengthCoeff β * (J.1.support.card : ℝ))) := by
      simpa using tendsto_const_nhds.sub (hPow0.const_mul (deconfTransPrefactor β * (S₀.card : ℝ)))
    exact (Real.continuous_exp.tendsto _).comp hSub
  exact le_of_tendsto_of_tendsto hLhsLim (tendsto_z2ChainBoxExpect_centeredBox J hβPos.le) hEv

/-- **Comparison with Rectangular `Z2Deconfinement` Perimeter Law:**
On any planar `R × T` rectangle (`1 ≤ R`, `1 ≤ T`), `z2BulkWilson_general_length_bound` gives
the exact `2(R + T)` perimeter scaling with `z2LengthCoeff β → 0` as `β → ∞`. -/
theorem z2BulkWilson_general_length_bound_rect (v₀ : SiteZ4) {R T : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T)
    {β : ℝ} (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1) :
    Real.exp (-z2LengthCoeff β * (2 * (R + T : ℝ))) ≤ z2BulkWilson β (rectChainZ2 v₀ R T) ∧
    z2BulkWilson β (rectChainZ2 v₀ R T) ≤ 1 := by
  have h := z2BulkWilson_general_length_bound hLarge (rectChainZ2 v₀ R T)
  rw [card_support_rectChainZ2 v₀ hR hT] at h
  simpa [Nat.cast_mul, Nat.cast_add] using h

end
end SymmetryPhysics.LatticeGauge.GeneralLoopBounds
