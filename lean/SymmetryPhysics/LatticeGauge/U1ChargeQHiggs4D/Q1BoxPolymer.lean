/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D.Q1BoxBridge

/-!
# Finite-Box Marginalization & Ambient Polymer Partition-Function Factorization

Completes the bridge from the finite-box `U(1)` charge-1 Villain–Higgs model on `Lplus1 L` to
the ambient `ℤ⁴` polymer system `u1Q1PolymerSystem β κ`:

1. **Marginalization (`integral_prod_plaqAngle4D_eq_z4`):** For every `S : Finset (Plaq4D' L)`
   and every continuous `g : U1 → ℝ`, reduces `∫ ∏_{p ∈ S} g((d₁ U)_p) d(μLinkCfg (μU1Higgs κ) L)`
   to the exact ambient integral over `plaqSetLinksZ4 (S.map embedPlaq4D) → U1`.
2. **Exact Finite-Box Polymer Factorization (`u1Charge1UnitaryZ_eq_polymerZR`):**
   `u1ChargeQUnitaryZ (Lplus1 L) 1 β κ = Z₁(κ)^|Link4D L| * hatVillainR(β, 0)^|Plaq4D L| * polymerZR`.
-/

open scoped BigOperators Real Topology NNReal ENNReal
open Set Metric Filter Complex MeasureTheory

namespace SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D

open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.Z2D4
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy
open SymmetryPhysics.LatticeGauge.FradkinShenkerAnalyticity
open SymmetryPhysics.LatticeGauge.LatticeSymmetryAndGap
open SymmetryPhysics.LatticeGauge.SU2D4Coupled
open SymmetryPhysics.LatticeGauge.U1D4Strong
open SymmetryPhysics.LatticeGauge.U1Coulomb

noncomputable section

private lemma exists_preimage_embedLink4D {L : Fin 4 → ℕ} {B : Finset (Link4D L)} {E : Finset LinkZ4}
    (hEeq : E = B.map embedLink4D) (y : E) : ∃ e ∈ B, embedLink4D e = y.1 :=
  Finset.mem_map.mp (hEeq ▸ y.2)

private def embedLinkSubEquiv {L : Fin 4 → ℕ} (B : Finset (Link4D L)) (E : Finset LinkZ4)
    (hEeq : E = B.map embedLink4D) :
    Subtype (fun e : Link4D L => decide (e ∈ B) = true) ≃ E where
  toFun x := ⟨embedLink4D x.1, hEeq ▸ Finset.mem_map.mpr ⟨x.1, decide_eq_true_iff.mp x.2, rfl⟩⟩
  invFun y :=
    ⟨Classical.choose (exists_preimage_embedLink4D hEeq y),
     decide_eq_true_iff.mpr (Classical.choose_spec (exists_preimage_embedLink4D hEeq y)).1⟩
  left_inv x := by
    apply Subtype.ext; dsimp only
    exact embedLink4D.injective (Classical.choose_spec (exists_preimage_embedLink4D hEeq
      ⟨embedLink4D x.1, hEeq ▸ Finset.mem_map.mpr ⟨x.1, decide_eq_true_iff.mp x.2, rfl⟩⟩)).2
  right_inv y := by
    apply Subtype.ext; dsimp only
    exact (Classical.choose_spec (exists_preimage_embedLink4D hEeq y)).2

/-- Marginalization of any plaquette-product integral over `μLinkCfg (μU1Higgs κ) L` to its ambient
support `plaqSetLinksZ4 (S.map embedPlaq4D)`. -/
theorem integral_prod_plaqAngle4D_eq_z4 {L : Fin 4 → ℕ} (κ : ℝ) (S : Finset (Plaq4D' L))
    (g : U1 → ℝ) (hgCont : Continuous g) :
    ∫ U : LinkCfg U1 L, (∏ p ∈ S, g (plaqAngle4D U p)) ∂(μLinkCfg (μU1Higgs κ) L) =
      ((z1HiggsR κ) ^ (plaqSetLinksZ4 (S.map embedPlaq4D)).card)⁻¹ *
        ∫ A : plaqSetLinksZ4 (S.map embedPlaq4D) → U1,
          (∏ q ∈ S.map embedPlaq4D, g (plaqAngleZ4 (extLinkCfg A) q)) *
            (∏ e : plaqSetLinksZ4 (S.map embedPlaq4D), Real.exp (κ * u1Cos (A e)))
          ∂(μLinkSetZ4 (plaqSetLinksZ4 (S.map embedPlaq4D))) := by
  classical
  set B : Finset (Link4D L) := plaqSetEdges S
  set E : Finset LinkZ4 := plaqSetLinksZ4 (S.map embedPlaq4D)
  have hEeq : E = B.map embedLink4D := by
    ext e; simp only [E, plaqSetLinksZ4, B, plaqSetEdges, Finset.mem_biUnion, Finset.mem_map]
    constructor
    · rintro ⟨_, ⟨p, hp, rfl⟩, he⟩
      rw [embedPlaq4D_edges, Finset.mem_map] at he
      rcases he with ⟨e₀, he₀, rfl⟩; exact ⟨e₀, ⟨p, hp, he₀⟩, rfl⟩
    · rintro ⟨e₀, ⟨p, hp, he₀⟩, rfl⟩
      exact ⟨embedPlaq4D p, ⟨p, hp, rfl⟩, by rw [embedPlaq4D_edges]; exact Finset.mem_map.mpr ⟨e₀, he₀, rfl⟩⟩
  let pred : Link4D L → Prop := fun e => decide (e ∈ B) = true
  let eqv := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : Link4D L => U1) pred
  have hmp1 := measurePreserving_piEquivPiSubtypeProd (fun _ : Link4D L => μU1Higgs κ) pred
  let eB : Subtype pred ≃ E := embedLinkSubEquiv B E hEeq
  have hmp2 : MeasurePreserving (MeasurableEquiv.piCongrLeft (fun _ : E => U1) eB)
      (Measure.pi fun _ : Subtype pred => μU1Higgs κ) (Measure.pi fun _ : E => μU1Higgs κ) :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ : E => μU1Higgs κ) eB
  have hLinkMatch : ∀ (U : LinkCfg U1 L) (e : Link4D L) (he : e ∈ B),
      extLinkCfg (MeasurableEquiv.piCongrLeft (fun _ : E => U1) eB (eqv U).1) (embedLink4D e) = U e := fun U e he => by
    have heE : embedLink4D e ∈ E := hEeq ▸ Finset.mem_map.mpr ⟨e, he, rfl⟩
    simp only [extLinkCfg, dif_pos heE]
    have hEq := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : E => U1) eB (eqv U).1 ⟨e, decide_eq_true_iff.mpr he⟩
    have hEVal : eB ⟨e, decide_eq_true_iff.mpr he⟩ = ⟨embedLink4D e, heE⟩ := rfl
    rw [← hEVal, hEq]; rfl
  have hAngleMatch : ∀ (U : LinkCfg U1 L) (p : Plaq4D' L), p ∈ S →
      plaqAngleZ4 (extLinkCfg (MeasurableEquiv.piCongrLeft (fun _ : E => U1) eB (eqv U).1)) (embedPlaq4D p) =
        plaqAngle4D U p := fun U p hp => by
    rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
    have hMem : ∀ e ∈ plaq4DEdges (⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩ : Z2D4.Plaq4D L), e ∈ B := fun e he =>
      Finset.mem_biUnion.mpr ⟨⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩, hp, he⟩
    have hStepEq : ∀ (α : Fin 4) (hα : (v α).1 < L α),
        stepZ4 (embedSite4D v) α = embedSite4D (stepSite v α hα) := fun α hα => by
      funext ρ; by_cases h : ρ = α
      · subst h; simp [stepZ4, embedSite4D, stepSite]
      · simp [stepZ4, embedSite4D, stepSite, h]
    unfold plaqAngleZ4 plaqAngle4D
    simp only [embedPlaq4D_fst, embedPlaq4D_snd, hStepEq μ hμ, hStepEq ν hν]
    have h1 := hLinkMatch U ⟨μ, ⟨v, hμ⟩⟩ (hMem _ (by simp [plaq4DEdges]))
    have h2 := hLinkMatch U ⟨ν, ⟨stepSite v μ hμ, by simpa [stepSite, ne_of_gt hlt] using hν⟩⟩ (hMem _ (by simp [plaq4DEdges]))
    have h3 := hLinkMatch U ⟨μ, ⟨stepSite v ν hν, by simpa [stepSite, ne_of_lt hlt] using hμ⟩⟩ (hMem _ (by simp [plaq4DEdges]))
    have h4 := hLinkMatch U ⟨ν, ⟨v, hν⟩⟩ (hMem _ (by simp [plaq4DEdges]))
    simp only [embedLink4D_eq] at h1 h2 h3 h4
    rw [h1, h2, h3, h4]
  let F : (E → U1) → ℝ := fun A => ∏ q ∈ S.map embedPlaq4D, g (plaqAngleZ4 (extLinkCfg A) q)
  have hFCont : Continuous F := continuous_finsetProd _ fun q _ => hgCont.comp (continuous_plaqAngle4D_z4_dummy q)
  have hEqF : ∀ U : LinkCfg U1 L, (∏ p ∈ S, g (plaqAngle4D U p)) =
      F (MeasurableEquiv.piCongrLeft (fun _ : E => U1) eB (eqv U).1) := fun U => by
    dsimp only [F]; rw [Finset.prod_map]
    exact Finset.prod_congr rfl fun p hp => (congrArg g (hAngleMatch U p hp)).symm
  have hStep1 : ∫ U : LinkCfg U1 L, (∏ p ∈ S, g (plaqAngle4D U p)) ∂(μLinkCfg (μU1Higgs κ) L) =
      ∫ A : E → U1, F A ∂(Measure.pi fun _ : E => μU1Higgs κ) := by
    simp_rw [hEqF]; unfold μLinkCfg
    rw [hmp1.integral_comp' (g := fun z => F (MeasurableEquiv.piCongrLeft (fun _ : E => U1) eB z.1)),
      integral_prod (fun z => F (MeasurableEquiv.piCongrLeft (fun _ : E => U1) eB z.1))
        ((hFCont.comp (continuous_pi fun y => by
          have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : E => U1) eB
          have hEv : (fun z : (Subtype pred → U1) × ({e // ¬ pred e} → U1) =>
              MeasurableEquiv.piCongrLeft (fun _ : E => U1) eB z.1 y) =
              fun z => z.1 (eB.symm y) := funext fun z => by
            have := h z.1 (eB.symm y); rwa [eB.apply_symm_apply] at this
          rw [hEv]; exact (continuous_apply _).comp continuous_fst)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _))]
    simp only [integral_const, probReal_univ, one_smul]
    exact hmp2.integral_comp' (g := F)
  rw [hStep1, integral_pi_μU1Higgs κ F, Fintype.card_coe]
  unfold μLinkSetZ4; congr 1
  exact integral_congr_ae (Filter.Eventually.of_forall fun A => by dsimp only [F]; ring)
where
  continuous_plaqAngle4D_z4_dummy {E : Finset LinkZ4} (q : PlaqZ4) := continuous_plaqAngleZ4_ext (E := E) q

private lemma shIff4D {L : Fin 4 → ℕ} (p q : Plaq4D' L) :
    sharesLinkZ4 (embedPlaq4D p) (embedPlaq4D q) ↔ plaqSharesEdge4D p q := by
  simp only [sharesLinkZ4, plaqSharesEdge4D, embedPlaq4D_edges, Finset.mem_map]
  exact ⟨fun ⟨_, ⟨e₁, h₁, rfl⟩, ⟨e₂, h₂, hEq⟩⟩ => ⟨e₁, h₁, embedLink4D.injective hEq ▸ h₂⟩,
    fun ⟨e, h₁, h₂⟩ => ⟨embedLink4D e, ⟨e, h₁, rfl⟩, ⟨e, h₂, rfl⟩⟩⟩

private lemma connEmb4D {L : Fin 4 → ℕ} (S : Finset (Plaq4D' L)) :
    IsLinkConnectedZ4 (S.map embedPlaq4D) ↔ IsLinkConnected4D S := by
  constructor
  · intro hC p hp q hq
    have hPath := hC (embedPlaq4D p) (Finset.mem_map.mpr ⟨p, hp, rfl⟩) (embedPlaq4D q) (Finset.mem_map.mpr ⟨q, hq, rfl⟩)
    have hPull : ∀ {x y : PlaqZ4}, Relation.ReflTransGen (adjInZ4 (S.map embedPlaq4D)) x y →
        ∀ (a b : Plaq4D' L), embedPlaq4D a = x → embedPlaq4D b = y → Relation.ReflTransGen (adjIn4D S) a b := by
      intro x y hP; induction hP with
      | refl => intro a b ha hb; rw [embedPlaq4D.injective (ha.trans hb.symm)]
      | @tail u v _ huv ih =>
        intro a b ha hb
        rcases Finset.mem_map.mp huv.1 with ⟨u₀, hu₀, rfl⟩
        rcases Finset.mem_map.mp huv.2.1 with ⟨v₀, hv₀, rfl⟩
        have hbv : b = v₀ := embedPlaq4D.injective hb
        exact hbv ▸ (ih a u₀ ha rfl).tail ⟨hu₀, hv₀, (shIff4D u₀ v₀).mp huv.2.2⟩
    exact hPull hPath p q rfl rfl
  · intro hC x hx y hy
    rcases Finset.mem_map.mp hx with ⟨p, hp, rfl⟩; rcases Finset.mem_map.mp hy with ⟨q, hq, rfl⟩
    have hPush : ∀ {a b : Plaq4D' L}, Relation.ReflTransGen (adjIn4D S) a b →
        Relation.ReflTransGen (adjInZ4 (S.map embedPlaq4D)) (embedPlaq4D a) (embedPlaq4D b) := by
      intro a b hP; induction hP with
      | refl => exact .refl
      | @tail u v _ huv ih =>
        exact ih.tail ⟨Finset.mem_map.mpr ⟨u, huv.1, rfl⟩, Finset.mem_map.mpr ⟨v, huv.2.1, rfl⟩, (shIff4D u v).mpr huv.2.2⟩
    exact hPush (hC p hp q hq)

private def pullCluster4D (L : Fin 4 → ℕ) (δ : PlaqClusterZ4) : Finset (Plaq4D' L) :=
  Finset.univ.filter fun p : Plaq4D' L => embedPlaq4D p ∈ δ.plaqs

private lemma map_pullCluster4D {L : Fin 4 → ℕ} {δ : PlaqClusterZ4} (hδ : δ ∈ clustersIn (boxPlaqs L)) :
    (pullCluster4D L δ).map embedPlaq4D = δ.plaqs := by
  ext q; simp only [pullCluster4D, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨p, hp, hEq⟩ => hEq ▸ hp, fun hq => by
    rcases Finset.mem_map.mp (mem_clustersIn_iff.mp hδ hq) with ⟨p, _, rfl⟩; exact ⟨p, hq, rfl⟩⟩

private lemma polymerZR_congr_of_equiv {P₁ P₂ : Type*} [DecidableEq P₁] [DecidableEq P₂]
    {r₁ : P₁ → P₁ → Prop} {r₂ : P₂ → P₂ → Prop} [DecidableRel r₁] [DecidableRel r₂]
    {z₁ : P₁ → ℝ} {z₂ : P₂ → ℝ} {Λ₁ : Finset P₁} {Λ₂ : Finset P₂}
    (f : P₂ → P₁) (g : P₁ → P₂)
    (hf : ∀ b ∈ Λ₂, f b ∈ Λ₁) (hg : ∀ a ∈ Λ₁, g a ∈ Λ₂)
    (hfg : ∀ b ∈ Λ₂, g (f b) = b) (hgf : ∀ a ∈ Λ₁, f (g a) = a)
    (hr : ∀ b₁ ∈ Λ₂, ∀ b₂ ∈ Λ₂, r₁ (f b₁) (f b₂) ↔ r₂ b₁ b₂)
    (hz : ∀ b ∈ Λ₂, z₁ (f b) = z₂ b) :
    polymerZR r₁ z₁ Λ₁ = polymerZR r₂ z₂ Λ₂ := by
  unfold polymerZR
  refine (Finset.sum_nbij' (fun Δ => Δ.image f) (fun Γ => Γ.image g) ?_ ?_ ?_ ?_ ?_).symm
  · intro Δ hΔ; rcases Finset.mem_filter.mp hΔ with ⟨hSub, hComp⟩
    have hSub' : Δ ⊆ Λ₂ := Finset.mem_powerset.mp hSub
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun a ha => ?_, ?_⟩
    · rcases Finset.mem_image.mp ha with ⟨b, hb, rfl⟩; exact hf b (hSub' hb)
    · intro a₁ h₁ a₂ h₂ hne hInc
      rcases Finset.mem_image.mp h₁ with ⟨b₁, hb₁, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨b₂, hb₂, rfl⟩
      exact hComp b₁ hb₁ b₂ hb₂ (fun h => hne (by rw [h])) ((hr b₁ (hSub' hb₁) b₂ (hSub' hb₂)).mp hInc)
  · intro Γ hΓ; rcases Finset.mem_filter.mp hΓ with ⟨hSub, hComp⟩
    have hSub' : Γ ⊆ Λ₁ := Finset.mem_powerset.mp hSub
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun b hb => ?_, ?_⟩
    · rcases Finset.mem_image.mp hb with ⟨a, ha, rfl⟩; exact hg a (hSub' ha)
    · intro b₁ h₁ b₂ h₂ hne hInc
      rcases Finset.mem_image.mp h₁ with ⟨a₁, ha₁, rfl⟩
      rcases Finset.mem_image.mp h₂ with ⟨a₂, ha₂, rfl⟩
      have hInc' : r₁ a₁ a₂ := by
        rw [← hgf a₁ (hSub' ha₁), ← hgf a₂ (hSub' ha₂)]
        exact (hr _ (hg a₁ (hSub' ha₁)) _ (hg a₂ (hSub' ha₂))).mpr hInc
      exact hComp a₁ ha₁ a₂ ha₂ (fun h => hne (by rw [h])) hInc'
  · intro Δ hΔ
    have hSub' : Δ ⊆ Λ₂ := Finset.mem_powerset.mp (Finset.mem_filter.mp hΔ).1
    ext b; simp only [Finset.mem_image]; constructor
    · rintro ⟨_, ⟨b', hb', rfl⟩, hEq⟩; rw [hfg b' (hSub' hb')] at hEq; exact hEq ▸ hb'
    · intro hb; exact ⟨f b, ⟨b, hb, rfl⟩, hfg b (hSub' hb)⟩
  · intro Γ hΓ
    have hSub' : Γ ⊆ Λ₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1
    ext a; simp only [Finset.mem_image]; constructor
    · rintro ⟨_, ⟨a', ha', rfl⟩, hEq⟩; rw [hgf a' (hSub' ha')] at hEq; exact hEq ▸ ha'
    · intro ha; exact ⟨g a, ⟨a, ha, rfl⟩, hgf a (hSub' ha)⟩
  · intro Δ hΔ
    have hSub' : Δ ⊆ Λ₂ := Finset.mem_powerset.mp (Finset.mem_filter.mp hΔ).1
    rw [Finset.prod_image fun b₁ h₁ b₂ h₂ hEq => by
      have := congrArg g hEq; rwa [hfg b₁ (hSub' h₁), hfg b₂ (hSub' h₂)] at this]
    exact Finset.prod_congr rfl fun b hb => (hz b (hSub' hb)).symm

private lemma polymerZR_box4D_eq_clustersIn (L : Fin 4 → ℕ)
    (z₁ : Finset (Plaq4D' L) → ℝ) (z₂ : PlaqClusterZ4 → ℝ)
    (hEqAct : ∀ (γ : Finset (Plaq4D' L)) (δ : PlaqClusterZ4), δ.plaqs = γ.map embedPlaq4D → z₁ γ = z₂ δ) :
    polymerZR (@incompat4D L) z₁ (PolymerBox4D L) = polymerZR incompatPlaq z₂ (clustersIn (boxPlaqs L)) := by
  classical
  let g : Finset (Plaq4D' L) → PlaqClusterZ4 := fun γ =>
    if h : γ ∈ PolymerBox4D L then
      ⟨γ.map embedPlaq4D, (mem_PolymerBox4D.mp h).1.map, (connEmb4D γ).mpr (mem_PolymerBox4D.mp h).2⟩
    else ⟨{((⟨(0, 1), by decide⟩ : DirPair4), 0)}, Finset.singleton_nonempty _, fun _ ha _ hb => by
      rw [Finset.mem_singleton.mp ha, Finset.mem_singleton.mp hb]⟩
  have hPullBox : ∀ δ ∈ clustersIn (boxPlaqs L), pullCluster4D L δ ∈ PolymerBox4D L := fun δ hδ => by
    rw [mem_PolymerBox4D]; have hMP := map_pullCluster4D hδ
    refine ⟨?_, (connEmb4D _).mp (hMP.symm ▸ δ.connected)⟩
    obtain ⟨q, hq⟩ := δ.nonempty
    rw [← hMP, Finset.mem_map] at hq; rcases hq with ⟨p, hp, _⟩; exact ⟨p, hp⟩
  refine polymerZR_congr_of_equiv (pullCluster4D L) g hPullBox
    (fun γ hγ => by
      dsimp only [g]; rw [dif_pos hγ]
      exact mem_clustersIn_iff.mpr fun q hq => by
        rcases Finset.mem_map.mp hq with ⟨p, _, rfl⟩; exact Finset.mem_map.mpr ⟨p, Finset.mem_univ _, rfl⟩)
    (fun δ hδ => by
      dsimp only [g]; rw [dif_pos (hPullBox δ hδ)]
      exact PlaqClusterZ4.ext (map_pullCluster4D hδ))
    (fun γ hγ => by
      dsimp only [g]; rw [dif_pos hγ]; ext p; simp [pullCluster4D])
    (fun δ₁ h₁ δ₂ h₂ => by
      have hm1 := map_pullCluster4D h₁; have hm2 := map_pullCluster4D h₂
      constructor
      · intro hI; rcases hI with hEq | ⟨p, hp, q, hq, hSh⟩
        · have hδ : δ₁ = δ₂ := PlaqClusterZ4.ext (by rw [← hm1, ← hm2, hEq]); subst hδ; exact incompatPlaq_refl _
        · exact ⟨embedPlaq4D p, hm1 ▸ Finset.mem_map.mpr ⟨p, hp, rfl⟩,
            embedPlaq4D q, hm2 ▸ Finset.mem_map.mpr ⟨q, hq, rfl⟩, (shIff4D p q).mpr hSh⟩
      · rintro ⟨x, hx, y, hy, hSh⟩
        rw [← hm1, Finset.mem_map] at hx; rw [← hm2, Finset.mem_map] at hy
        rcases hx with ⟨p, hp, rfl⟩; rcases hy with ⟨q, hq, rfl⟩
        exact Or.inr ⟨p, hp, q, hq, (shIff4D p q).mp hSh⟩)
    (fun δ hδ => hEqAct (pullCluster4D L δ) δ (map_pullCluster4D hδ).symm)

/-- **Exact Finite-Box Polymer Factorization of `u1ChargeQUnitaryZ (Lplus1 L) 1 β κ`:**
`Z_unitary(L+1, 1, β, κ) = Z₁(κ)^|Link4D L| * hatVillainR(β, 0)^|Plaq4D L| * polymerZR incompatPlaq (zU1R β κ) (boxPolymers 0 L)`. -/
theorem u1Charge1UnitaryZ_eq_polymerZR (L : Fin 4 → ℕ) (β κ : ℝ) :
    u1ChargeQUnitaryZ (Lplus1 L) 1 β κ =
      (z1HiggsR κ) ^ Fintype.card (Link4D L) * (hatVillainR β 0) ^ Fintype.card (Z2D4.Plaq4D L) *
        polymerZR (u1Q1PolymerSystem β κ).incompat (u1Q1PolymerSystem β κ).zR
          ((u1Q1PolymerSystem β κ).boxPolymers 0 L) := by
  rw [u1Charge1UnitaryZ_eq_ppZ]; congr 1
  have hZ := congrArg Complex.re (ppZ_eq_polymerZ (μU1Higgs κ) (etaPlaq4D L β)
    (continuous_etaPlaq4D L β) (etaPlaq4D_dep L β))
  rw [Complex.ofReal_re] at hZ
  have hPolyReal : (polymerZ (@incompat4D L) (ppActivityC (μU1Higgs κ) (etaPlaq4D L β)) (PolymerBox4D L)).re =
      polymerZR (@incompat4D L) (ppActivity (μU1Higgs κ) (etaPlaq4D L β)) (PolymerBox4D L) := by
    have hEq := polymerZR_ofReal (incompat := @incompat4D L) (ppActivity (μU1Higgs κ) (etaPlaq4D L β)) (PolymerBox4D L)
    rw [show polymerZ (@incompat4D L) (ppActivityC (μU1Higgs κ) (etaPlaq4D L β)) (PolymerBox4D L) =
        ((polymerZR (@incompat4D L) (ppActivity (μU1Higgs κ) (etaPlaq4D L β)) (PolymerBox4D L) : ℝ) : ℂ) from hEq.symm,
      Complex.ofReal_re]
  rw [hZ, hPolyReal]
  have hBox0 : shiftedBoxPlaqs 0 L = boxPlaqs L := by
    ext p; simp only [shiftedBoxPlaqs, Finset.mem_map, shiftPlaqZ4_apply]
    have hId : ∀ q : PlaqZ4, (q.1, shiftSiteZ4 0 q.2) = q := fun q => Prod.ext rfl (funext fun _ => by simp [shiftSiteZ4])
    simp [hId]
  change polymerZR (@incompat4D L) (ppActivity (μU1Higgs κ) (etaPlaq4D L β)) (PolymerBox4D L) =
    polymerZR incompatPlaq (zU1R β κ) (clustersIn (shiftedBoxPlaqs 0 L))
  rw [hBox0]
  exact polymerZR_box4D_eq_clustersIn L _ _ fun γ δ hδ => by
    unfold ppActivity etaPlaq4D zU1R
    rw [hδ]
    exact integral_prod_plaqAngle4D_eq_z4 κ γ (etaVillainR β)
      (((continuous_hatVillainR β).div_const _).sub continuous_const)

end
end SymmetryPhysics.LatticeGauge.U1ChargeQHiggs4D
