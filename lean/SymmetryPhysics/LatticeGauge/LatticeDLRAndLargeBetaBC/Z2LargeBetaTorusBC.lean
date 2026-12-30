/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC.Z2LargeBetaTorusTail

/-!
# Large-`β` 4D `ℤ₂` Periodic 4-Torus `T⁴(L)` vs Free BC Decay & Convergence

Compares periodic 4-torus `T⁴(L)` Wilson-loop expectations (summing over all link configurations
including all `2^4 = 16` flat holonomy sectors) with free-BC expectations in the large-`β`
deconfined polymer window `(2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1`, proving exponential decay and
convergence to `z2BulkWilson β J` for every `J : ClosedChainZ2` and every `L k → ∞`.
-/

open scoped Real ENNReal BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC

open MeasureTheory SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.Z2Deconfinement
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
open SymmetryPhysics.LatticeGauge.GeneralLoopBounds
open SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
open SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb
open SymmetryPhysics.LatticeGauge.SU2D4Bulk (IsBoxExhaustion)

noncomputable section

private lemma torus_interior_embedding_facts {L : ℕ} [NeZero L] (hL : 6 ≤ L)
    {S₀ : Finset PlaqZ4} (hS₀Sub : S₀ ⊆ shiftedBoxPlaqs (torusCenterLo L) (torusInnerBoxL L))
    (β : ℝ) :
    let lo := torusCenterLo L
    let Lbox := torusInnerBoxL L
    let S₀_T : Finset (TorusPlaq4D L) := S₀.image (embZ4PlaqToTorus L)
    let A_box := (cocyclePolymers lo Lbox).filter fun γ => 1 ≤ clusterBoxDist lo Lbox γ
    let A_T : Finset (TorusCubeCluster L) := A_box.image (embClusterToTorus L)
    A_T ⊆ torusCocyclePolymers L ∧
    S₀_T.card = S₀.card ∧
    (∀ p ∈ S₀, torusPlaqSeamDist L (embZ4PlaqToTorus L p) = plaqBoxMarginZ4 lo Lbox p) ∧
    (∀ γT ∈ torusCocyclePolymers L \ A_T, torusClusterSeamDist L γT = 0) ∧
    (polymerZR (incompatTorusCube L) (torusLowTempWilsonActivity S₀_T β) A_T /
        polymerZR (incompatTorusCube L) (torusLowTempActivity β) A_T =
      polymerZR incompatCube (lowTempWilsonActivity S₀ β) A_box /
        polymerZR incompatCube (lowTempActivity β) A_box) := by
  classical
  intro lo Lbox S₀_T A_box A_T
  have hEmbVal : ∀ p ∈ shiftedBoxPlaqs lo Lbox, ∀ ρ : Fin 4,
      ((embZ4PlaqToTorus L p).2 ρ).val = (p.2 ρ - lo ρ).toNat ∧
      (p.2 ρ - lo ρ).toNat ≤ L - 2 ∧
      torusPlaqSeamDist L (embZ4PlaqToTorus L p) = plaqBoxMarginZ4 lo Lbox p := fun p hp ρ => by
    have hBox : ∀ σ : Fin 4, 0 ≤ p.2 σ - lo σ ∧ p.2 σ - lo σ ≤ (L : ℤ) - 2 := fun σ => by
      have hB := mem_shiftedBoxPlaqs_iff.mp hp σ
      unfold plaqLoZ4 plaqHiZ4 at hB; dsimp only [lo, Lbox, torusCenterLo, torusInnerBoxL] at hB ⊢
      split_ifs at hB <;> omega
    have hVal : ∀ σ : Fin 4, ((embZ4PlaqToTorus L p).2 σ).val = (p.2 σ - lo σ).toNat := fun σ => by
      have hB := hBox σ; dsimp only [embZ4PlaqToTorus, lo, torusCenterLo] at hB ⊢
      have hEq : (p.2 σ + ((L / 2 : ℕ) : ℤ) : ℤ) = (((p.2 σ - -((L / 2 : ℕ) : ℤ)).toNat : ℕ) : ℤ) := by omega
      rw [hEq, Int.cast_natCast, ZMod.val_natCast_of_lt (by omega)]
    refine ⟨hVal ρ, by have := hBox ρ; omega, ?_⟩
    unfold torusPlaqSeamDist plaqBoxMarginZ4
    refine Finset.inf'_congr Finset.univ_nonempty rfl fun σ _ => ?_
    have hV := hVal σ; have hB := hBox σ
    dsimp only [lo, Lbox, torusCenterLo, torusInnerBoxL] at hV hB ⊢
    rw [hV]; congr 1; omega
  have hEmbInjBox : Set.InjOn (embZ4PlaqToTorus L) (shiftedBoxPlaqs lo Lbox) := fun p₁ h1 p₂ h2 hEq => by
    refine Prod.ext (congrArg (Prod.fst : TorusPlaq4D L → _) hEq) (funext fun ρ => ?_)
    have hv1 := (hEmbVal p₁ h1 ρ).1; have hv2 := (hEmbVal p₂ h2 ρ).1
    have hBox1 := mem_shiftedBoxPlaqs_iff.mp h1 ρ; have hBox2 := mem_shiftedBoxPlaqs_iff.mp h2 ρ
    have hvEq : ((embZ4PlaqToTorus L p₁).2 ρ).val = ((embZ4PlaqToTorus L p₂).2 ρ).val := by rw [hEq]
    unfold plaqLoZ4 plaqHiZ4 at hBox1 hBox2; omega
  have hBoxMarg : ∀ γ ∈ A_box, ∀ p ∈ γ.plaqs, ∀ ρ : Fin 4,
      2 ≤ ((embZ4PlaqToTorus L p).2 ρ).val ∧ ((embZ4PlaqToTorus L p).2 ρ).val + 5 ≤ L := fun γ hγ p hp ρ => by
    have hPos : 1 ≤ clusterBoxDist lo Lbox γ := (Finset.mem_filter.mp hγ).2
    have hInP := (mem_cocyclePolymers_iff.mp (Finset.mem_filter.mp hγ).1).1 hp
    have hM2 : 2 ≤ plaqBoxMarginZ4 lo Lbox p := by
      have : 2 ≤ γ.plaqs.inf' γ.nonempty (plaqBoxMarginZ4 lo Lbox) := by unfold clusterBoxDist at hPos; omega
      exact this.trans (Finset.inf'_le _ hp)
    have hMin := hM2.trans (Finset.inf'_le (f := fun σ : Fin 4 =>
      min (p.2 σ - lo σ).toNat (lo σ + (Lbox σ : ℤ) - 1 - p.2 σ).toNat) (Finset.mem_univ ρ))
    have hv := (hEmbVal p hInP ρ).1
    dsimp only [lo, Lbox, torusCenterLo, torusInnerBoxL] at hMin hv ⊢; omega
  have hClustInj : Set.InjOn (embClusterToTorus L) A_box := fun γ₁ h1 γ₂ h2 hEq => by
    refine CubeClusterZ4.ext ?_
    have hPlEq : γ₁.plaqs.image (embZ4PlaqToTorus L) = γ₂.plaqs.image (embZ4PlaqToTorus L) :=
      congrArg TorusCubeCluster.plaqs hEq
    have hSub1 := (mem_cocyclePolymers_iff.mp (Finset.mem_filter.mp h1).1).1
    have hSub2 := (mem_cocyclePolymers_iff.mp (Finset.mem_filter.mp h2).1).1
    ext p; constructor
    · intro hp1
      rcases Finset.mem_image.mp (hPlEq ▸ Finset.mem_image_of_mem _ hp1) with ⟨q, hq2, hqEq⟩
      exact (hEmbInjBox (hSub2 hq2) (hSub1 hp1) hqEq) ▸ hq2
    · intro hp2
      rcases Finset.mem_image.mp (hPlEq.symm ▸ Finset.mem_image_of_mem _ hp2) with ⟨q, hq1, hqEq⟩
      exact (hEmbInjBox (hSub1 hq1) (hSub2 hp2) hqEq) ▸ hq1
  have hClustIncompat : ∀ γ₁ ∈ A_box, ∀ γ₂ ∈ A_box,
      incompatTorusCube L (embClusterToTorus L γ₁) (embClusterToTorus L γ₂) ↔ incompatCube γ₁ γ₂ := fun γ₁ h1 γ₂ h2 => by
    constructor
    · rintro ⟨q₁, hq₁, q₂, hq₂, hSh⟩
      rcases Finset.mem_image.mp hq₁ with ⟨p₁, hp₁, rfl⟩; rcases Finset.mem_image.mp hq₂ with ⟨p₂, hp₂, rfl⟩
      rcases torusSharesCube_iff.mp hSh with ⟨cT, hc1, hc2⟩
      have hLC : ∀ ρ, 1 ≤ (cT.2 ρ).val ∧ (cT.2 ρ).val + 5 ≤ L := fun ρ =>
        torusCube_coord_range_of_face hc1 (hBoxMarg γ₁ h1 p₁ hp₁ ρ)
      let cZ4 : Cube3Z4 := (cT.1, fun ρ => ((cT.2 ρ).val : ℤ) + lo ρ)
      have hFaceSub := torusCubeFaces_lift_sub_box hLC
      have hImgF := torusCubeFaces_image_emb cT
      have hLiftMem : ∀ p ∈ shiftedBoxPlaqs lo Lbox, embZ4PlaqToTorus L p ∈ torusCube3Faces L cT → p ∈ cube3FacesZ4 cZ4 := by
        intro p hp hpc; rw [← hImgF] at hpc; rcases Finset.mem_image.mp hpc with ⟨r, hr, hrEq⟩
        exact (hEmbInjBox (hFaceSub hr) hp hrEq) ▸ hr
      exact ⟨p₁, hp₁, p₂, hp₂, sharesCubeZ4_iff.mpr ⟨cZ4,
        hLiftMem p₁ ((mem_cocyclePolymers_iff.mp (Finset.mem_filter.mp h1).1).1 hp₁) hc1,
        hLiftMem p₂ ((mem_cocyclePolymers_iff.mp (Finset.mem_filter.mp h2).1).1 hp₂) hc2⟩⟩
    · rintro ⟨p₁, hp₁, p₂, hp₂, hSh⟩
      rcases sharesCubeZ4_iff.mp hSh with ⟨c, h1c, h2c⟩
      let cT : TorusCube3 L := (c.1, fun ρ => ((c.2 ρ + ((L / 2 : ℕ) : ℤ) : ℤ) : ZMod L))
      have hFace : ∀ {r : PlaqZ4}, r ∈ cube3FacesZ4 c → embZ4PlaqToTorus L r ∈ torusCube3Faces L cT := fun {r} hr => by
        rcases c with ⟨σ, v⟩
        have hStep : ∀ α : Fin 4,
            (fun ρ => (((stepZ4 v α ρ : ℤ) + ((L / 2 : ℕ) : ℤ) : ℤ) : ZMod L)) =
            torusStep L (fun ρ => ((v ρ + ((L / 2 : ℕ) : ℤ) : ℤ) : ZMod L)) α := fun α => funext fun ρ => by
          unfold stepZ4 torusStep; by_cases h : ρ = α
          · subst h; simp only [Function.update_self, ↓reduceIte, Int.cast_add, Int.cast_one, Int.cast_natCast]; ring
          · simp only [Function.update_of_ne h, if_neg h, Int.cast_add, Int.cast_natCast, add_zero]
        fin_cases σ <;> dsimp only [cube3FacesZ4, torusCube3Faces, cube3Dirs, cT, embZ4PlaqToTorus] at hr ⊢ <;>
          simp only [Finset.mem_insert, Finset.mem_singleton] at hr ⊢ <;>
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [hStep, true_or, or_true]
      exact ⟨embZ4PlaqToTorus L p₁, Finset.mem_image_of_mem _ hp₁, embZ4PlaqToTorus L p₂, Finset.mem_image_of_mem _ hp₂,
        torusSharesCube_iff.mpr ⟨cT, hFace h1c, hFace h2c⟩⟩
  have hATSub : A_T ⊆ torusCocyclePolymers L := fun γT hγT => by
    rcases Finset.mem_image.mp hγT with ⟨γ, hγ, rfl⟩
    have hGlob := (mem_coldCocyclePolymers_iff.mp
      (mem_coldCocyclePolymers_of_clusterBoxDist_pos (Finset.mem_filter.mp hγ).1 (Finset.mem_filter.mp hγ).2)).2.2
    refine mem_torusCocyclePolymers_iff.mpr fun cT => ?_
    by_cases hHit : ∃ q ∈ (embClusterToTorus L γ).plaqs, q ∈ torusCube3Faces L cT
    · rcases hHit with ⟨q₀, hq₀, hq₀c⟩; rcases Finset.mem_image.mp hq₀ with ⟨p₀, hp₀, rfl⟩
      have hLC : ∀ ρ, 1 ≤ (cT.2 ρ).val ∧ (cT.2 ρ).val + 5 ≤ L := fun ρ =>
        torusCube_coord_range_of_face hq₀c (hBoxMarg γ hγ p₀ hp₀ ρ)
      let cZ4 : Cube3Z4 := (cT.1, fun ρ => ((cT.2 ρ).val : ℤ) + lo ρ)
      have hFaceSub := torusCubeFaces_lift_sub_box hLC
      have hImgFace := torusCubeFaces_image_emb cT
      unfold torusCoboundary
      rw [← hImgFace, Finset.sum_image (fun x hx y hy hEq => hEmbInjBox (hFaceSub hx) (hFaceSub hy) hEq)]
      have hIff : ∀ r ∈ cube3FacesZ4 cZ4, embZ4PlaqToTorus L r ∈ (embClusterToTorus L γ).plaqs ↔ r ∈ γ.plaqs := fun r hr =>
        ⟨fun hM => by rcases Finset.mem_image.mp hM with ⟨s, hsγ, hsEq⟩
                      exact (hEmbInjBox ((mem_cocyclePolymers_iff.mp (Finset.mem_filter.mp hγ).1).1 hsγ) (hFaceSub hr) hsEq) ▸ hsγ,
         Finset.mem_image_of_mem _⟩
      exact (Finset.sum_congr rfl fun r hr => if_congr (hIff r hr) rfl rfl).trans (hGlob cZ4)
    · exact Finset.sum_eq_zero fun q hq => by simp [show q ∉ (embClusterToTorus L γ).plaqs from fun h => hHit ⟨q, h, hq⟩]
  have hAct0 : ∀ γ ∈ A_box, torusLowTempActivity β (embClusterToTorus L γ) = lowTempActivity β γ := fun γ hγ => by
    unfold torusLowTempActivity lowTempActivity embClusterToTorus
    rw [Finset.card_image_of_injOn (hEmbInjBox.mono (mem_cocyclePolymers_iff.mp (Finset.mem_filter.mp hγ).1).1)]
  have hActW : ∀ γ ∈ A_box, torusLowTempWilsonActivity S₀_T β (embClusterToTorus L γ) =
      lowTempWilsonActivity S₀ β γ := fun γ hγ => by
    unfold torusLowTempWilsonActivity lowTempWilsonActivity
    have hSubγ := (mem_cocyclePolymers_iff.mp (Finset.mem_filter.mp hγ).1).1
    have hInter : (embClusterToTorus L γ).plaqs ∩ S₀_T = (γ.plaqs ∩ S₀).image (embZ4PlaqToTorus L) := by
      ext q; simp only [embClusterToTorus, S₀_T, Finset.mem_inter, Finset.mem_image]
      exact ⟨fun ⟨⟨p₁, hp₁, h1⟩, ⟨p₂, hp₂, h2⟩⟩ => ⟨p₁, ⟨hp₁, (hEmbInjBox (hS₀Sub hp₂) (hSubγ hp₁) (h2.trans h1.symm)) ▸ hp₂⟩, h1⟩,
             fun ⟨p, ⟨hp1, hp2⟩, h1⟩ => ⟨⟨p, hp1, h1⟩, ⟨p, hp2, h1⟩⟩⟩
    rw [hInter, Finset.sum_image (fun x hx y hy hEq => hEmbInjBox (hSubγ (Finset.mem_inter.mp hx).1)
      (hSubγ (Finset.mem_inter.mp hy).1) hEq)]
    dsimp only [embClusterToTorus]
    rw [Finset.card_image_of_injOn (hEmbInjBox.mono hSubγ)]
  have hRatioEq : polymerZR (incompatTorusCube L) (torusLowTempWilsonActivity S₀_T β) A_T /
      polymerZR (incompatTorusCube L) (torusLowTempActivity β) A_T =
      polymerZR incompatCube (lowTempWilsonActivity S₀ β) A_box /
      polymerZR incompatCube (lowTempActivity β) A_box := by
    rw [polymerZR_image_eq (embClusterToTorus L) hClustInj hClustIncompat hActW,
        polymerZR_image_eq (embClusterToTorus L) hClustInj hClustIncompat hAct0]
  -- Every `γT ∈ torusCocyclePolymers L \ A_T` has `torusClusterSeamDist L γT = 0`
  have hZeroT : ∀ γT ∈ torusCocyclePolymers L \ A_T, torusClusterSeamDist L γT = 0 := fun γT hγT => by
    by_contra hne; have hPos : 1 ≤ torusClusterSeamDist L γT := Nat.pos_of_ne_zero hne
    have hγTRange : ∀ q ∈ γT.plaqs, ∀ ρ : Fin 4, 2 ≤ (q.2 ρ).val ∧ (q.2 ρ).val + 5 ≤ L := fun q hq ρ => by
      have h2 : 2 ≤ torusPlaqSeamDist L q := by
        have : 2 ≤ γT.plaqs.inf' γT.nonempty (torusPlaqSeamDist L) := by unfold torusClusterSeamDist at hPos; omega
        exact this.trans (Finset.inf'_le _ hq)
      have hM := h2.trans (Finset.inf'_le (f := fun σ : Fin 4 => min (q.2 σ).val (L - 3 - (q.2 σ).val)) (Finset.mem_univ ρ))
      omega
    let liftP : TorusPlaq4D L → PlaqZ4 := fun q => (q.1, fun ρ => ((q.2 ρ).val : ℤ) + lo ρ)
    have hEmbLift : ∀ q, embZ4PlaqToTorus L (liftP q) = q := fun q =>
      Prod.ext rfl (funext fun ρ => by dsimp only [embZ4PlaqToTorus, liftP, lo, torusCenterLo]
                                       rw [neg_add_cancel_right, Int.cast_natCast, ZMod.natCast_zmod_val])
    have hLiftBox : ∀ q ∈ γT.plaqs, liftP q ∈ shiftedBoxPlaqs lo Lbox ∧ 2 ≤ plaqBoxMarginZ4 lo Lbox (liftP q) := fun q hq => by
      have hIn : liftP q ∈ shiftedBoxPlaqs lo Lbox := by
        rw [mem_shiftedBoxPlaqs_iff]; intro ρ; have := hγTRange q hq ρ
        unfold plaqLoZ4 plaqHiZ4; dsimp only [liftP, lo, Lbox, torusCenterLo, torusInnerBoxL]; split_ifs <;> omega
      refine ⟨hIn, ?_⟩
      rw [← (hEmbVal (liftP q) hIn 0).2.2, hEmbLift]
      have : 2 ≤ γT.plaqs.inf' γT.nonempty (torusPlaqSeamDist L) := by unfold torusClusterSeamDist at hPos; omega
      exact this.trans (Finset.inf'_le _ hq)
    have hLiftConn : IsCubeConnectedZ4 (γT.plaqs.image liftP) := fun p₁ hp₁ p₂ hp₂ => by
      rcases Finset.mem_image.mp hp₁ with ⟨q₁, hq₁, rfl⟩; rcases Finset.mem_image.mp hp₂ with ⟨q₂, hq₂, rfl⟩
      have hWalk : ∀ {x y : TorusPlaq4D L}, Relation.ReflTransGen (torusCubeAdjIn L γT.plaqs) x y →
          Relation.ReflTransGen (cubeAdjInZ4 (γT.plaqs.image liftP)) (liftP x) (liftP y) := by
        intro x y hP; induction hP with
        | refl => exact .refl
        | @tail a b _ hab ih =>
          refine ih.tail ⟨Finset.mem_image_of_mem _ hab.1, Finset.mem_image_of_mem _ hab.2.1, ?_⟩
          rcases torusSharesCube_iff.mp hab.2.2 with ⟨cT, ha, hb⟩
          have hLC := fun ρ => torusCube_coord_range_of_face ha (hγTRange a hab.1 ρ)
          let cZ4 : Cube3Z4 := (cT.1, fun ρ => ((cT.2 ρ).val : ℤ) + lo ρ)
          have hFaceSub := torusCubeFaces_lift_sub_box hLC; have hImgF := torusCubeFaces_image_emb cT
          have hLiftIn : ∀ q ∈ γT.plaqs, q ∈ torusCube3Faces L cT → liftP q ∈ cube3FacesZ4 cZ4 := fun q hq hqc => by
            rw [← hImgF] at hqc; rcases Finset.mem_image.mp hqc with ⟨r, hr, hrEq⟩
            exact (hEmbInjBox (hFaceSub hr) (hLiftBox q hq).1 (hrEq.trans (hEmbLift q).symm)) ▸ hr
          exact sharesCubeZ4_iff.mpr ⟨cZ4, hLiftIn a hab.1 ha, hLiftIn b hab.2.1 hb⟩
      exact hWalk (γT.connected q₁ hq₁ q₂ hq₂)
    let γZ4 : CubeClusterZ4 := ⟨γT.plaqs.image liftP, γT.nonempty.image _, hLiftConn⟩
    have hγZ4A : γZ4 ∈ A_box := by
      refine Finset.mem_filter.mpr ⟨mem_cocyclePolymers_iff.mpr ⟨fun p hp => by
        rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩; exact (hLiftBox q hq).1, fun c hc => ?_⟩, ?_⟩
      · by_cases hHit : ∃ p ∈ γZ4.plaqs, p ∈ cube3FacesZ4 c
        · rcases hHit with ⟨p₀, hp₀, hp₀c⟩
          let cT : TorusCube3 L := (c.1, fun ρ => ((c.2 ρ + ((L / 2 : ℕ) : ℤ) : ℤ) : ZMod L))
          have hImgC : (cube3FacesZ4 c).image (embZ4PlaqToTorus L) = torusCube3Faces L cT := by
            rcases c with ⟨σ, v⟩
            have hStep : ∀ α : Fin 4,
                (fun ρ => (((stepZ4 v α ρ : ℤ) + ((L / 2 : ℕ) : ℤ) : ℤ) : ZMod L)) =
                torusStep L (fun ρ => ((v ρ + ((L / 2 : ℕ) : ℤ) : ℤ) : ZMod L)) α := fun α => funext fun ρ => by
              unfold stepZ4 torusStep; by_cases h : ρ = α
              · subst h; simp only [Function.update_self, ↓reduceIte, Int.cast_add, Int.cast_one, Int.cast_natCast]; ring
              · simp only [Function.update_of_ne h, if_neg h, Int.cast_add, Int.cast_natCast, add_zero]
            unfold cube3FacesZ4 torusCube3Faces cT embZ4PlaqToTorus
            simp only [Finset.image_insert, Finset.image_singleton, hStep]
          have hIff : ∀ r ∈ cube3FacesZ4 c, r ∈ γZ4.plaqs ↔ embZ4PlaqToTorus L r ∈ γT.plaqs := fun r hr =>
            ⟨fun hM => by rcases Finset.mem_image.mp hM with ⟨q, hq, rfl⟩; rwa [hEmbLift],
             fun hM => Finset.mem_image.mpr ⟨embZ4PlaqToTorus L r, hM,
               hEmbInjBox (hLiftBox _ hM).1 (hc hr) (hEmbLift _)⟩⟩
          unfold coboundaryZ4
          rw [Finset.sum_congr rfl fun r hr => if_congr (hIff r hr) rfl rfl,
              ← Finset.sum_image (f := fun q : TorusPlaq4D L => if q ∈ γT.plaqs then (1 : ZMod 2) else 0)
                (fun x hx y hy hEq => hEmbInjBox (hc hx) (hc hy) hEq), hImgC]
          exact mem_torusCocyclePolymers_iff.mp (Finset.mem_sdiff.mp hγT).1 cT
        · exact Finset.sum_eq_zero fun r hr => by simp [show r ∉ γZ4.plaqs from fun h => hHit ⟨r, h, hr⟩]
      · unfold clusterBoxDist
        have hGe2 : 2 ≤ γZ4.plaqs.inf' γZ4.nonempty (plaqBoxMarginZ4 lo Lbox) :=
          Finset.le_inf' _ _ fun p hp => by rcases Finset.mem_image.mp hp with ⟨q, hq, rfl⟩; exact (hLiftBox q hq).2
        omega
    have hEqγ : embClusterToTorus L γZ4 = γT := TorusCubeCluster.ext (by
      ext q; simp only [embClusterToTorus, γZ4, Finset.mem_image]
      exact ⟨fun ⟨_, ⟨r, hr, rfl⟩, hEq⟩ => by rw [← hEq, hEmbLift]; exact hr,
             fun hq => ⟨liftP q, ⟨q, hq, rfl⟩, hEmbLift q⟩⟩)
    exact (Finset.mem_sdiff.mp hγT).2 (Finset.mem_image.mpr ⟨γZ4, hγZ4A, hEqγ⟩)
  exact ⟨hATSub, Finset.card_image_of_injOn (hEmbInjBox.mono hS₀Sub),
    fun p hp => (hEmbVal p (hS₀Sub hp) 0).2.2, hZeroT, hRatioEq⟩

/-- **Large-`β` Periodic `T⁴(L)` vs Free-BC Exponential Difference Bound (All Flat Sectors Included):**
For `6 ≤ L`, `(2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1`, and any `J : ClosedChainZ2` with spanning surface
`S₀ ⊆ shiftedBoxPlaqs (torusCenterLo L) (torusInnerBoxL L)` at margin `d`:
`|z2LocalTorusExpect L β (z2WilsonLoopObs J.1) - z2LocalBoxExpectFree (torusCenterLo L) (torusInnerBoxL L) β (z2WilsonLoopObs J.1)| ≤
  3 * (exp (13 * L^4 * (deconfTransRate β) ^ ((L - 3) / 2)) - 1) +
  12 * |S₀| * exp (4 * |S₀|) * exp (-(d - 1))`. -/
theorem z2_largeBeta_torus_diff_free_le {L : ℕ} [NeZero L] (hL : 6 ≤ L) {β : ℝ}
    (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1)
    {J : ClosedChainZ2} (hIn : ChainInBoxZ2 (torusCenterLo L) (torusInnerBoxL L) J.1)
    {S₀ : Finset PlaqZ4} (hS₀Sub : S₀ ⊆ shiftedBoxPlaqs (torusCenterLo L) (torusInnerBoxL L))
    (hS₀B : ∀ e : LinkZ4, boundaryZ4 S₀ e = J.1 e)
    {d : ℕ} (hS₀Marg : ∀ p ∈ S₀, d ≤ plaqBoxMarginZ4 (torusCenterLo L) (torusInnerBoxL L) p) :
    |z2LocalTorusExpect L β (z2WilsonLoopObs J.1) -
      z2LocalBoxExpectFree (torusCenterLo L) (torusInnerBoxL L) β (z2WilsonLoopObs J.1)| ≤
      3 * (Real.exp (13 * (L : ℝ) ^ 4 * (deconfTransRate β) ^ ((L - 3) / 2)) - 1) +
      12 * (S₀.card : ℝ) * Real.exp (4 * (S₀.card : ℝ)) * Real.exp (-((d - 1 : ℕ) : ℝ)) := by
  classical
  set lo := torusCenterLo L; set Lbox := torusInnerBoxL L
  set S₀_T : Finset (TorusPlaq4D L) := S₀.image (embZ4PlaqToTorus L)
  set A_box := (cocyclePolymers lo Lbox).filter fun γ => 1 ≤ clusterBoxDist lo Lbox γ
  set A_T : Finset (TorusCubeCluster L) := A_box.image (embClusterToTorus L)
  obtain ⟨hATSub, hCardS0, hSeamS0, hZeroT, hRatioEq⟩ := torus_interior_embedding_facts hL hS₀Sub β
  have hDiffT : |polymerZR (incompatTorusCube L) (torusLowTempWilsonActivity S₀_T β) (torusCocyclePolymers L) /
      polymerZR (incompatTorusCube L) (torusLowTempActivity β) (torusCocyclePolymers L) -
      polymerZR (incompatTorusCube L) (torusLowTempWilsonActivity S₀_T β) A_T /
      polymerZR (incompatTorusCube L) (torusLowTempActivity β) A_T| ≤
      6 * (S₀.card : ℝ) * Real.exp (4 * (S₀.card : ℝ)) * Real.exp (-((d - 1 : ℕ) : ℝ)) := by
    set B := torusCocyclePolymers L
    set S := B.filter fun γ => (∑ _p ∈ γ.plaqs ∩ S₀_T, (1 : ZMod 2)) = 1
    exact polymerZR_wilson_ratio_diff_le (incompatTorusCube_refl L) (incompatTorusCube_symm L)
      hATSub (Finset.filter_subset _ _)
      (fun γ hγ => by
        have hNotOdd : (∑ _p ∈ γ.plaqs ∩ S₀_T, (1 : ZMod 2)) ≠ 1 := fun h =>
          (Finset.mem_sdiff.mp hγ).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hγ).1, h⟩)
        have h0 := (z2_cases _).resolve_right hNotOdd
        unfold torusLowTempWilsonActivity torusLowTempActivity; rw [h0, z2Spin_zero, one_mul])
      (fun γ _ => by
        unfold torusLowTempWilsonActivity torusLowTempActivity
        rw [abs_mul, abs_of_nonneg (pow_nonneg (Real.exp_nonneg _) _)]
        rcases z2_cases (∑ _p ∈ γ.plaqs ∩ S₀_T, (1 : ZMod 2)) with h | h <;> simp [z2Spin, h])
      (koteckyPreissDecayCond_torusLowTemp L hLarge fun γ => abs_of_nonneg (by unfold torusLowTempActivity; positivity))
      (fun γ _ => Finset.card_pos.mpr γ.nonempty)
      (fun γ _ => by unfold aTorusLow; linarith)
      hZeroT (fun _ _ _ _ hInc => torusClusterSeamDist_tri hL hInc)
      (Nat.cast_nonneg _)
      (fun γ hγ => by
        have hOdd := (Finset.mem_filter.mp hγ).2
        have hNe : (γ.plaqs ∩ S₀_T).Nonempty := by
          by_contra hE; rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.sum_empty] at hOdd; exact zero_ne_one hOdd
        obtain ⟨q, hq⟩ := hNe; rcases Finset.mem_inter.mp hq with ⟨hqγ, hqS⟩
        rcases Finset.mem_image.mp hqS with ⟨p, hpS, rfl⟩
        obtain ⟨r, hr, hrEq⟩ := Finset.exists_mem_eq_inf' γ.nonempty (torusPlaqSeamDist L)
        have hM : d ≤ torusPlaqSeamDist L (embZ4PlaqToTorus L p) := by
          rw [hSeamS0 p hpS]; exact hS₀Marg p hpS
        have hPR := torusPlaqSeamDist_connected_le hL γ.plaqs.card γ.plaqs rfl hqγ (γ.connected _ hqγ r hr)
        have hCardP : 1 ≤ γ.plaqs.card := Finset.card_pos.mpr γ.nonempty
        unfold torusClusterSeamDist; rw [hrEq]; omega)
      (fun _ _ => le_rfl)
      (by
        rw [← hCardS0, Finset.sum_congr rfl fun γ _ => by
          rw [abs_of_nonneg (show 0 ≤ torusLowTempActivity β γ by unfold torusLowTempActivity; positivity)]]
        exact sum_odd_torusLowTemp_exp3_le L S₀_T hLarge)
  have hDiffBox : |polymerZR incompatCube (lowTempWilsonActivity S₀ β) (cocyclePolymers lo Lbox) /
      polymerZR incompatCube (lowTempActivity β) (cocyclePolymers lo Lbox) -
      polymerZR incompatCube (lowTempWilsonActivity S₀ β) A_box /
      polymerZR incompatCube (lowTempActivity β) A_box| ≤
      6 * (S₀.card : ℝ) * Real.exp (4 * (S₀.card : ℝ)) * Real.exp (-((d - 1 : ℕ) : ℝ)) := by
    set B := cocyclePolymers lo Lbox
    set S := B.filter fun γ => (∑ _p ∈ γ.plaqs ∩ S₀, (1 : ZMod 2)) = 1
    exact polymerZR_wilson_ratio_diff_le incompatCube_refl incompatCube_symm
      (Finset.filter_subset _ _) (Finset.filter_subset _ _)
      (fun γ hγ => by
        have hNotOdd : (∑ _p ∈ γ.plaqs ∩ S₀, (1 : ZMod 2)) ≠ 1 := fun h =>
          (Finset.mem_sdiff.mp hγ).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hγ).1, h⟩)
        have h0 := (z2_cases _).resolve_right hNotOdd
        unfold lowTempWilsonActivity lowTempActivity; rw [h0, z2Spin_zero, one_mul])
      (fun γ _ => by rw [abs_lowTempWilsonActivity, abs_lowTempActivity])
      (koteckyPreissDecayCond_lowTemp lo Lbox hLarge fun _ => abs_lowTempActivity _ _)
      (fun γ _ => Finset.card_pos.mpr γ.nonempty)
      (fun γ _ => by unfold aLow; linarith)
      (fun γ hγ => by
        by_contra hne
        exact (Finset.mem_sdiff.mp hγ).2 (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hγ).1, Nat.pos_of_ne_zero hne⟩))
      (fun _ _ _ _ hInc => clusterBoxDist_tri lo Lbox hInc)
      (Nat.cast_nonneg _)
      (fun γ hγ => by
        have hOdd := (Finset.mem_filter.mp hγ).2
        have hNe : (γ.plaqs ∩ S₀).Nonempty := by
          by_contra hE; rw [Finset.not_nonempty_iff_eq_empty.mp hE, Finset.sum_empty] at hOdd; exact zero_ne_one hOdd
        obtain ⟨p, hp⟩ := hNe; rcases Finset.mem_inter.mp hp with ⟨hpγ, hpS⟩
        obtain ⟨r, hr, hrEq⟩ := Finset.exists_mem_eq_inf' γ.nonempty (plaqBoxMarginZ4 lo Lbox)
        have hMp := hS₀Marg p hpS; have hPR := plaqBoxMarginZ4_le_add_dist lo Lbox p r
        have hDpr : plaqDistZ4 p r ≤ γ.plaqs.card - 1 :=
          Finset.sup_le fun ρ _ => cubeConnected_coord_dist_le_pred ρ γ.plaqs.card γ.plaqs rfl hpγ (γ.connected p hpγ r hr)
        unfold clusterBoxDist; rw [hrEq]; omega)
      (fun _ _ => le_rfl)
      (by simpa only [abs_lowTempActivity] using sum_odd_lowTemp_exp3_le lo Lbox S₀ hLarge)
  have hTail := torus_im_ratio_diff_polymerZR_le hL hLarge S₀_T
  rw [z2LocalTorusExpect_eq_im_ratio (by omega : 4 ≤ L) hS₀Sub hS₀B β,
      z2LocalBoxExpectFree_wilsonLoop_eq hIn β,
      z2ChainBoxExpect_eq_polymerZR_ratio lo Lbox hIn hS₀Sub hS₀B β]
  set R_im := (∑ ω ∈ torusImPlaqs L, z2Spin (∑ _p ∈ ω ∩ S₀_T, (1 : ZMod 2)) * (Real.exp (-2 * β)) ^ ω.card) /
      (∑ ω ∈ torusImPlaqs L, (Real.exp (-2 * β)) ^ ω.card)
  set R_T := polymerZR (incompatTorusCube L) (torusLowTempWilsonActivity S₀_T β) (torusCocyclePolymers L) /
      polymerZR (incompatTorusCube L) (torusLowTempActivity β) (torusCocyclePolymers L)
  set R_AT := polymerZR (incompatTorusCube L) (torusLowTempWilsonActivity S₀_T β) A_T /
      polymerZR (incompatTorusCube L) (torusLowTempActivity β) A_T
  set R_box := polymerZR incompatCube (lowTempWilsonActivity S₀ β) (cocyclePolymers lo Lbox) /
      polymerZR incompatCube (lowTempActivity β) (cocyclePolymers lo Lbox)
  have hDiffBox' : |R_AT - R_box| ≤ 6 * (S₀.card : ℝ) * Real.exp (4 * (S₀.card : ℝ)) * Real.exp (-((d - 1 : ℕ) : ℝ)) := by
    rw [show R_AT = polymerZR incompatCube (lowTempWilsonActivity S₀ β) A_box /
        polymerZR incompatCube (lowTempActivity β) A_box from hRatioEq, abs_sub_comm]
    exact hDiffBox
  calc |R_im - R_box|
      ≤ |R_im - R_T| + |R_T - R_box| := abs_sub_le _ _ _
    _ ≤ |R_im - R_T| + (|R_T - R_AT| + |R_AT - R_box|) := add_le_add le_rfl (abs_sub_le _ _ _)
    _ ≤ 3 * (Real.exp (13 * (L : ℝ) ^ 4 * (deconfTransRate β) ^ ((L - 3) / 2)) - 1) +
        (6 * (S₀.card : ℝ) * Real.exp (4 * (S₀.card : ℝ)) * Real.exp (-((d - 1 : ℕ) : ℝ)) +
         6 * (S₀.card : ℝ) * Real.exp (4 * (S₀.card : ℝ)) * Real.exp (-((d - 1 : ℕ) : ℝ))) :=
        add_le_add hTail (add_le_add hDiffT hDiffBox')
    _ = 3 * (Real.exp (13 * (L : ℝ) ^ 4 * (deconfTransRate β) ^ ((L - 3) / 2)) - 1) +
        12 * (S₀.card : ℝ) * Real.exp (4 * (S₀.card : ℝ)) * Real.exp (-((d - 1 : ℕ) : ℝ)) := by ring

/-- **Large-`β` Periodic `T⁴(L_k)` Convergence to `z2BulkWilson β J` (All Flat Sectors Included):**
For every `J : ClosedChainZ2`, every `β` with `(2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1`, and every
sequence `L : ℕ → ℕ` with `L k → ∞`, the periodic 4-torus expectation converges to `z2BulkWilson β J`. -/
theorem z2_largeBeta_torus_tendsto {β : ℝ} (hLarge : (2 : ℝ) ^ 34 * Real.exp (-2 * β) < 1)
    {L : ℕ → ℕ} [∀ k, NeZero (L k)] (hL : Tendsto L atTop atTop) (J : ClosedChainZ2) :
    Tendsto (fun k => z2LocalTorusExpect (L k) β (z2WilsonLoopObs J.1))
      atTop (𝓝 (z2BulkWilson β J)) := by
  have hExh : IsBoxExhaustion (fun k => torusCenterLo (L k)) (fun k => torusInnerBoxL (L k)) := by
    refine ⟨fun ρ => tendsto_atBot.mpr fun b => ?_, fun ρ => tendsto_atTop.mpr fun b => ?_⟩
    · filter_upwards [tendsto_atTop.mp hL (2 * (-b).toNat + 2)] with k hk
      simp only [torusCenterLo]; omega
    · filter_upwards [tendsto_atTop.mp hL (2 * b.toNat + 6)] with k hk
      simp only [torusCenterLo, torusInnerBoxL]; omega
  have hFree := (z2_largeBeta_free_and_coldBC_tendsto hLarge hExh J).1
  obtain ⟨lo₀, L₀, hIn₀⟩ := exists_box_containing_chain J.1
  obtain ⟨S₀, hS₀Sub₀, hS₀B⟩ := exists_spanning_surface_Z2_in_box hIn₀
  have ⟨_, hq2Lt, _, _, hq2Pos⟩ := deconf_window_bounds hLarge
  -- Show `13 * (L k)^4 * q₂^((L k - 3)/2) → 0`
  have hTailZero : Tendsto (fun k =>
      3 * (Real.exp (13 * (L k : ℝ) ^ 4 * (deconfTransRate β) ^ ((L k - 3) / 2)) - 1)) atTop (𝓝 0) := by
    have hPowZero : Tendsto (fun n : ℕ => 13 * (n : ℝ) ^ 4 * (deconfTransRate β) ^ ((n - 3) / 2)) atTop (𝓝 0) := by
      have hHalf : (deconfTransRate β) < 1 / 2 := lt_trans hq2Lt (by norm_num)
      have hLogNeg : Real.log (deconfTransRate β) < 0 := Real.log_neg hq2Pos (by linarith)
      set c := -Real.log (deconfTransRate β) / 16
      have hcPos : 0 < c := div_pos (neg_pos.mpr hLogNeg) (by norm_num)
      refine squeeze_zero_norm' (a := fun n : ℕ => 13 * (n : ℝ) ^ 4 * Real.exp (-4 * c * (n : ℝ)) *
          Real.exp (8 * c * 4)) ?_ ?_
      · filter_upwards [Filter.eventually_ge_atTop 6] with n hn
        rw [Real.norm_of_nonneg (by positivity)]
        have hPow : (deconfTransRate β) ^ ((n - 3) / 2) =
            Real.exp (((((n - 3) / 2 : ℕ) : ℝ)) * Real.log (deconfTransRate β)) := by
          rw [← Real.rpow_natCast, Real.rpow_def_of_pos hq2Pos, mul_comm]
        rw [hPow, mul_assoc (13 * (n : ℝ) ^ 4), ← Real.exp_add]
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
        have hGe : (n : ℝ) / 2 - 2 ≤ (((n - 3) / 2 : ℕ) : ℝ) := by
          have : n ≤ 2 * ((n - 3) / 2) + 4 := by omega
          have : (n : ℝ) ≤ 2 * (((n - 3) / 2 : ℕ) : ℝ) + 4 := by exact_mod_cast this
          linarith
        dsimp only [c]; nlinarith
      · have hExpDom : Tendsto (fun n : ℕ => (n : ℝ) ^ 4 * Real.exp (-4 * c * (n : ℝ))) atTop (𝓝 0) := by
          refine squeeze_zero_norm' (a := fun n : ℕ => (c ^ 4)⁻¹ * Real.exp (-c * (n : ℝ)) * 24) ?_ ?_
          · filter_upwards [Filter.eventually_ge_atTop 0] with n _
            rw [Real.norm_of_nonneg (by positivity)]
            have hE : (c * (n : ℝ)) ^ 4 ≤ 24 * Real.exp (c * (n : ℝ)) := by
              have hS := Real.sum_le_exp_of_nonneg (show 0 ≤ c * (n : ℝ) by positivity) 5
              simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hS
              have h0 : 0 ≤ (1 : ℝ) + c * (n : ℝ) + (c * (n : ℝ)) ^ 2 / 2 + (c * (n : ℝ)) ^ 3 / 6 := by positivity
              norm_num at hS; linarith
            have hMul : (n : ℝ) ^ 4 ≤ (c ^ 4)⁻¹ * (24 * Real.exp (c * (n : ℝ))) := by
              have : (n : ℝ) ^ 4 = (c ^ 4)⁻¹ * (c * (n : ℝ)) ^ 4 := by field_simp [hcPos.ne']
              rw [this]; exact mul_le_mul_of_nonneg_left hE (by positivity)
            calc (n : ℝ) ^ 4 * Real.exp (-4 * c * (n : ℝ))
                ≤ ((c ^ 4)⁻¹ * (24 * Real.exp (c * (n : ℝ)))) * Real.exp (-4 * c * (n : ℝ)) :=
                  mul_le_mul_of_nonneg_right hMul (Real.exp_nonneg _)
              _ = (c ^ 4)⁻¹ * (Real.exp (c * (n : ℝ)) * Real.exp (-4 * c * (n : ℝ))) * 24 := by ring
              _ = (c ^ 4)⁻¹ * Real.exp (-3 * c * (n : ℝ)) * 24 := by
                  rw [← Real.exp_add]; congr 3; ring
              _ ≤ (c ^ 4)⁻¹ * Real.exp (-c * (n : ℝ)) * 24 := by gcongr; nlinarith
          · have h1 : Tendsto (fun n : ℕ => -c * (n : ℝ)) atTop atBot :=
              (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_lt_zero.mpr hcPos))
            simpa [mul_zero] using ((Real.tendsto_exp_atBot.comp h1).const_mul ((c ^ 4)⁻¹)).mul_const 24
        simpa [mul_zero, mul_assoc] using (hExpDom.const_mul 13).mul_const (Real.exp (8 * c * 4))
    have hComp := hPowZero.comp hL
    have hExp := (Real.continuous_exp.tendsto 0).comp hComp
    simpa [Real.exp_zero] using (hExp.sub_const 1).const_mul 3
  rw [Metric.tendsto_atTop]; intro δ hδ
  have hExpZ : Tendsto (fun d : ℕ => 12 * (S₀.card : ℝ) * Real.exp (4 * (S₀.card : ℝ)) * Real.exp (-((d - 1 : ℕ) : ℝ)))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun d : ℕ => -((d - 1 : ℕ) : ℝ)) atTop atBot :=
      tendsto_neg_atTop_atBot.comp (tendsto_natCast_atTop_atTop.comp (tendsto_sub_atTop_nat 1))
    simpa [mul_zero] using (Real.tendsto_exp_atBot.comp h1).const_mul (12 * (S₀.card : ℝ) * Real.exp (4 * (S₀.card : ℝ)))
  obtain ⟨d, hd⟩ := Filter.eventually_atTop.mp (hExpZ.eventually (gt_mem_nhds (by linarith : 0 < δ / 3)))
  let loB : SiteZ4 := fun ρ => lo₀ ρ - (d : ℤ) - 2
  let LB : Fin 4 → ℕ := fun ρ => L₀ ρ + 2 * d + 5
  have hEvBox : ∀ᶠ k in atTop, 6 ≤ L k ∧ ChainInBoxZ2 (torusCenterLo (L k)) (torusInnerBoxL (L k)) J.1 ∧
      S₀ ⊆ shiftedBoxPlaqs (torusCenterLo (L k)) (torusInnerBoxL (L k)) ∧
      ∀ p ∈ S₀, d ≤ plaqBoxMarginZ4 (torusCenterLo (L k)) (torusInnerBoxL (L k)) p := by
    have hLo := fun ρ => (tendsto_atBot.mp (hExh.1 ρ)) (loB ρ)
    have hHi := fun ρ => (tendsto_atTop.mp (hExh.2 ρ)) (loB ρ + (LB ρ : ℤ))
    filter_upwards [tendsto_atTop.mp hL 6, hLo 0, hLo 1, hLo 2, hLo 3, hHi 0, hHi 1, hHi 2, hHi 3] with
      k hk6 l0 l1 l2 l3 u0 u1 u2 u3
    have hLeB : BoxLe loB LB (torusCenterLo (L k)) (torusInnerBoxL (L k)) := fun ρ => by
      fin_cases ρ <;> exact ⟨by assumption, by assumption⟩
    have hLe0 : BoxLe lo₀ L₀ (torusCenterLo (L k)) (torusInnerBoxL (L k)) := fun ρ => by
      have := hLeB ρ; dsimp only [loB, LB] at this; omega
    refine ⟨hk6, chainInBoxZ2_mono hLe0 hIn₀, fun p hp => by
        have h0 := mem_shiftedBoxPlaqs_iff.mp (hS₀Sub₀ hp)
        exact mem_shiftedBoxPlaqs_iff.mpr fun ρ => ⟨le_trans (hLe0 ρ).1 (h0 ρ).1, le_trans (h0 ρ).2 (hLe0 ρ).2⟩,
      fun p hp => Finset.le_inf' _ _ fun ρ _ => ?_⟩
    have h0 := mem_shiftedBoxPlaqs_iff.mp (hS₀Sub₀ hp) ρ
    have hB := hLeB ρ; dsimp only [loB, LB] at hB
    unfold plaqLoZ4 plaqHiZ4 at h0; split_ifs at h0 <;> omega
  obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp hEvBox
  obtain ⟨K₂, hK₂⟩ := Filter.eventually_atTop.mp (hTailZero.eventually (gt_mem_nhds (by linarith : 0 < δ / 3)))
  obtain ⟨K₃, hK₃⟩ := Metric.tendsto_atTop.mp hFree (δ / 3) (by linarith)
  refine ⟨max K₁ (max K₂ K₃), fun k hk => ?_⟩
  obtain ⟨hk6, hInk, hS₀k, hMk⟩ := hK₁ k (le_trans (le_max_left _ _) hk)
  have h1 := z2_largeBeta_torus_diff_free_le hk6 hLarge hInk hS₀k hS₀B hMk
  have h2 := hK₂ k (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hk)
  have h3 := hK₃ k (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hk)
  rw [Real.dist_eq] at h3 ⊢
  linarith [hd d le_rfl,
    abs_sub_le (z2LocalTorusExpect (L k) β (z2WilsonLoopObs J.1))
      (z2LocalBoxExpectFree (torusCenterLo (L k)) (torusInnerBoxL (L k)) β (z2WilsonLoopObs J.1))
      (z2BulkWilson β J)]

end
end SymmetryPhysics.LatticeGauge.LatticeDLRAndLargeBetaBC