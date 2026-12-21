/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.FradkinShenker.SUNNonCrossing

/-!
# `SU(N)` Super-Polymer Expansion & Entrywise-Conjugation Reality

Constructs the non-crossing super-polymer representation of the 4D `SU(N)` (`N ≥ 2`) fundamental
gauge–Higgs Wilson loop expectation `wilsonExpectProca4D`:
1. **Entrywise Conjugation Automorphism (`suNConj`, `measurePreserving_suNConj_tilted`)**:
   proves that entrywise complex conjugation preserves `CompactSU N`, Haar measure, single-link
   Higgs weights, and plaquette perturbations while conjugating Wilson traces, ensuring every
   super-polymer activity `superActivityC` is strictly real (`superActivityC_eq_ofReal`).
2. **Non-Crossing Super-Polymer Bijection (`SuperBox`, `superIncompat`, `superComponents`,
   `superComponents_mem_valid`, `biUnion_superComponents`, `superComponents_biUnion`)**:
   merges crossing plaquette clusters into pairwise link-disjoint and pairwise non-crossing
   super-polymers.
3. **Uniform Activity Bound & Exact Two-Ratio Formula (`abs_superActivity_le`,
   `wilsonExpectProca4D_eq_superRatio`)**: proves `|z̃(S)| ≤ ((e^{2β} - 1) / λ_fund(N, κ)^4)^|S|`,
   exact untouched-polymer matching `SuperBox \ SuperTouchB = PolymerBox \ TouchB`, and the exact
   factorized numerator expansion.
-/

namespace EverythingIsALie.LatticeGauge.FradkinShenkerSUN
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SUND4 EverythingIsALie.LatticeGauge.SUNTemporal
open EverythingIsALie.LatticeGauge.SUND4Coupled EverythingIsALie.LatticeGauge.PolymerCluster
open EverythingIsALie.LatticeGauge.Z2D4 MeasureTheory
open SU2D4Coupled (PolymerBox4D incompat4D incompat4D_refl incompat4D_symm
  plaqSetEdges plaqSharesEdge4D_refl components4D components4D_mem_valid
  biUnion_components4D components4D_biUnion mem_PolymerBox4D)
noncomputable section

private abbrev Plaq4D' (L : Fin 4 → ℕ) := Z2D4.Plaq4D L

section SuperPolymerExpansion
variable {L : Fin 4 → ℕ}

/-! ### 1. Entrywise Complex Conjugation on `CompactSU N` & Measure Preservation -/

/-- Entrywise complex conjugation automorphism on `CompactSU N`. -/
def suNConj {N : ℕ} (u : CompactSU N) : CompactSU N :=
  ⟨u.1.map (starRingEnd ℂ), by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · ext i j; simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.map_apply, Complex.star_def, Matrix.one_apply]
      have h := congrFun (congrFun u.2.1.1 i) j; simp only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Matrix.one_apply] at h
      have hconj := congrArg (starRingEnd ℂ) h; simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] at hconj
      convert hconj using 1
      · exact Finset.sum_congr rfl fun k _ => by simp
      · split_ifs <;> simp
    · ext i j; simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.map_apply, Complex.star_def, Matrix.one_apply]
      have h := congrFun (congrFun u.2.1.2 i) j; simp only [Matrix.mul_apply, Matrix.star_apply, Complex.star_def, Matrix.one_apply] at h
      have hconj := congrArg (starRingEnd ℂ) h; simp only [map_sum, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply] at hconj
      convert hconj using 1
      · exact Finset.sum_congr rfl fun k _ => by simp
      · split_ifs <;> simp
    · change Matrix.det (u.1.map (starRingEnd ℂ)) = 1
      rw [show u.1.map (starRingEnd ℂ) = (starRingEnd ℂ).mapMatrix u.1 from rfl,
        ← RingHom.map_det (starRingEnd ℂ) u.1, show u.1.det = 1 from u.2.2, map_one]⟩

lemma suNConj_mul {N : ℕ} (u v : CompactSU N) : suNConj (u * v) = suNConj u * suNConj v := by
  apply Subtype.ext; ext i j; change ((u.1 * v.1).map (starRingEnd ℂ)) i j = ((u.1.map (starRingEnd ℂ)) * (v.1.map (starRingEnd ℂ))) i j
  simp [Matrix.mul_apply, map_sum, map_mul]

lemma suNConj_inv {N : ℕ} (u : CompactSU N) : suNConj u⁻¹ = (suNConj u)⁻¹ := by
  apply Subtype.ext; ext i j; change (star u.1).map (starRingEnd ℂ) i j = star (u.1.map (starRingEnd ℂ)) i j
  simp [Matrix.star_apply]

lemma suNConj_invol {N : ℕ} (u : CompactSU N) : suNConj (suNConj u) = u := by
  apply Subtype.ext; ext i j; simp [suNConj]

lemma continuous_suNConj (N : ℕ) : Continuous (@suNConj N) :=
  Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => Complex.continuous_conj.comp (continuous_suN_entry N i j)) _

lemma suNReTr_suNConj {N : ℕ} (u : CompactSU N) : suNReTr N (suNConj u) = suNReTr N u := by
  rw [suNReTr_eq_sum_diag, suNReTr_eq_sum_diag]; exact Finset.sum_congr rfl fun i _ => by simp [suNConj]

lemma measurePreserving_suNConj_tilted {N : ℕ} (κ : ℝ) :
    MeasurePreserving (@suNConj N) (tiltedLinkMeasure N κ) (tiltedLinkMeasure N κ) := by
  have hHaar : Measure.map (@suNConj N) (suNHaarMeasure N) = suNHaarMeasure N := by
    let μ := Measure.map (@suNConj N) (suNHaarMeasure N)
    have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map (continuous_suNConj N).measurable.aemeasurable
    have : Measure.IsMulLeftInvariant μ := ⟨fun V => by
      have hc : (fun g : CompactSU N => V * g) ∘ suNConj = suNConj ∘ (fun g => suNConj V * g) :=
        funext fun g => by simp [suNConj_mul, suNConj_invol]
      simp only [μ, Measure.map_map (continuous_const_mul V).measurable (continuous_suNConj N).measurable, hc]
      rw [← Measure.map_map (continuous_suNConj N).measurable (continuous_const_mul (suNConj V)).measurable,
        (measurePreserving_mul_left (suNHaarMeasure N) (suNConj V)).map_eq]⟩
    have : Measure.IsHaarMeasure μ := Measure.isHaarMeasure_of_isCompact_nonempty_interior μ Set.univ isCompact_univ (by simp [Set.univ_nonempty]) (by simp) (by simp)
    exact suNHaarMeasure_unique N μ
  have hm := (continuous_suNConj N).measurable
  refine ⟨hm, ?_⟩; ext s hs
  rw [Measure.map_apply hm hs, tiltedLinkMeasure, densityLinkMeasure, withDensity_apply _ (hm hs), withDensity_apply _ hs,
    ← lintegral_indicator (hm hs), ← lintegral_indicator hs]
  let e : CompactSU N ≃ᵐ CompactSU N := ⟨⟨suNConj, suNConj, suNConj_invol, suNConj_invol⟩, hm, hm⟩
  have hcomp := (⟨hm, hHaar⟩ : MeasurePreserving e (suNHaarMeasure N) (suNHaarMeasure N)).lintegral_comp_emb e.measurableEmbedding
    (s.indicator (fun v => ENNReal.ofReal (linkWeight N κ v / linkPartition N κ)))
  rw [← hcomp]; refine lintegral_congr fun u => ?_
  change (suNConj ⁻¹' s).indicator (fun v => ENNReal.ofReal (linkWeight N κ v / linkPartition N κ)) u =
    s.indicator (fun v => ENNReal.ofReal (linkWeight N κ v / linkPartition N κ)) (suNConj u)
  by_cases hu : suNConj u ∈ s
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (show u ∈ suNConj ⁻¹' s from hu)]
    simp only [linkWeight, suNReTr_suNConj]
  · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (show u ∉ suNConj ⁻¹' s from hu)]

private lemma orientedListProd_suNConj {N : ℕ} (U : Config4D N L) :
    ∀ ls : List (Link4D L × Bool), orientedListProd (fun e => suNConj (U e)) ls = (orientedListProd U ls).map (starRingEnd ℂ)
  | [] => by ext i j; simp only [orientedListProd, Matrix.map_apply, Matrix.one_apply]; split_ifs <;> simp
  | a :: rest => by
    rw [orientedListProd, orientedListProd, orientedListProd_suNConj U rest]
    have h1 : orientedLinkMat (fun e => suNConj (U e)) a = (orientedLinkMat U a).map (starRingEnd ℂ) := by
      unfold orientedLinkMat; split_ifs; (rfl); rw [← suNConj_inv]; rfl
    rw [h1]; ext i j; simp [Matrix.mul_apply, map_sum, map_mul]

private lemma plaqHol4D_suNConj {N : ℕ} (U : Config4D N L) (p : Plaq4D' L) :
    plaqHol4D N (fun e => suNConj (U e)) p = suNConj (plaqHol4D N U p) := by
  simp only [plaqHol4D, suNConj_mul, suNConj_inv]

/-! ### 2. Non-Crossing Super-Polymers & Exact Decomposition Bijection -/

/-- Crossing relation between two plaquette clusters on the loop `ls`. -/
def crossRel (ls : List (Link4D L × Bool)) (γ₁ γ₂ : Finset (Plaq4D' L)) : Prop :=
  Crosses (touchedIdx ls (plaqSetEdges γ₁)) (touchedIdx ls (plaqSetEdges γ₂))
instance instDecidableCrossRel (ls : List (Link4D L × Bool)) : DecidableRel (crossRel ls) := fun _ _ => by unfold crossRel; infer_instance
lemma crossRel_symm {ls : List (Link4D L × Bool)} {γ₁ γ₂ : Finset (Plaq4D' L)} (h : crossRel ls γ₁ γ₂) : crossRel ls γ₂ γ₁ := crosses_symm h

/-- Non-crossing super-polymers: nonempty plaquette sets whose `components4D` are `crossRel`-connected. -/
def SuperBox (L : Fin 4 → ℕ) (ls : List (Link4D L × Bool)) : Finset (Finset (Plaq4D' L)) := by
  classical exact (Finset.univ : Finset (Plaq4D' L)).powerset.filter fun S =>
    S.Nonempty ∧ ∀ γ₁ ∈ components4D S, ∀ γ₂ ∈ components4D S,
      Relation.ReflTransGen (fun A B => A ∈ components4D S ∧ B ∈ components4D S ∧ crossRel ls A B) γ₁ γ₂

def superIncompat (ls : List (Link4D L × Bool)) (S₁ S₂ : Finset (Plaq4D' L)) : Prop :=
  incompat4D S₁ S₂ ∨ crossRel ls S₁ S₂
instance instDecidableSuperIncompat (ls : List (Link4D L × Bool)) : DecidableRel (superIncompat ls) := fun _ _ => by unfold superIncompat; infer_instance
instance instDecidablePredIsCompatibleSuper (ls : List (Link4D L × Bool)) : DecidablePred (IsCompatible (superIncompat ls)) := instDecidableIsCompatible (superIncompat ls)
lemma superIncompat_refl (ls : List (Link4D L × Bool)) (S : Finset (Plaq4D' L)) : superIncompat ls S S := Or.inl (incompat4D_refl S)
lemma superIncompat_symm (ls : List (Link4D L × Bool)) (S₁ S₂ : Finset (Plaq4D' L)) (h : superIncompat ls S₁ S₂) : superIncompat ls S₂ S₁ :=
  h.elim (fun h => Or.inl (incompat4D_symm _ _ h)) (fun h => Or.inr (crosses_symm h))

def crossComp (ls : List (Link4D L × Bool)) (Γ : Finset (Finset (Plaq4D' L))) (γ : Finset (Plaq4D' L)) : Finset (Finset (Plaq4D' L)) := by
  classical exact Γ.filter fun γ' => Relation.ReflTransGen (fun A B => A ∈ Γ ∧ B ∈ Γ ∧ crossRel ls A B) γ γ'

def superComponents (ls : List (Link4D L × Bool)) (S : Finset (Plaq4D' L)) : Finset (Finset (Plaq4D' L)) := by
  classical exact ((components4D S).image (crossComp ls (components4D S))).image (fun 𝒞 => 𝒞.biUnion id)

lemma touchedIdx_biUnion (ls : List (Link4D L × Bool)) {α : Type*} [DecidableEq α] (𝒞 : Finset α) (E : α → Finset (Link4D L)) :
    touchedIdx ls (𝒞.biUnion E) = 𝒞.biUnion (fun γ => touchedIdx ls (E γ)) := by
  ext r; simp only [touchedIdx, Finset.mem_filter, Finset.mem_biUnion]; constructor
  · rintro ⟨hr, hlt, ⟨γ, hγ, he⟩⟩; exact ⟨γ, hγ, hr, hlt, he⟩
  · rintro ⟨γ, hγ, hr, hlt, he⟩; exact ⟨hr, hlt, γ, hγ, he⟩

lemma plaqSetEdges_biUnion (𝒞 : Finset (Finset (Plaq4D' L))) :
    plaqSetEdges (𝒞.biUnion id) = 𝒞.biUnion plaqSetEdges := by
  ext e; simp only [plaqSetEdges, Finset.mem_biUnion, id_eq]
  exact ⟨fun ⟨p, ⟨γ, hγ, hp⟩, he⟩ => ⟨γ, hγ, p, hp, he⟩, fun ⟨γ, hγ, p, hp, he⟩ => ⟨p, ⟨γ, hγ, hp⟩, he⟩⟩

private lemma rtg_cross_symm {ls : List (Link4D L × Bool)} {Γ : Finset (Finset (Plaq4D' L))} {a b : Finset (Plaq4D' L)}
    (h : Relation.ReflTransGen (fun A B => A ∈ Γ ∧ B ∈ Γ ∧ crossRel ls A B) a b) :
    Relation.ReflTransGen (fun A B => A ∈ Γ ∧ B ∈ Γ ∧ crossRel ls A B) b a := by
  induction h with | refl => exact .refl | @tail x y _ hxy ih => exact (Relation.ReflTransGen.single ⟨hxy.2.1, hxy.1, crossRel_symm hxy.2.2⟩).trans ih

lemma superComponents_mem_valid (ls : List (Link4D L × Bool)) (S : Finset (Plaq4D' L)) :
    superComponents ls S ∈ (SuperBox L ls).powerset.filter (IsCompatible (superIncompat ls)) := by
  classical
  set Γ₀ := components4D S; have hΓ₀ := components4D_mem_valid S
  have hSubBox : Γ₀ ⊆ PolymerBox4D L := Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ₀).1
  have hCompΓ₀ : IsCompatible (@incompat4D L) Γ₀ := (Finset.mem_filter.mp hΓ₀).2
  have hCC_comp : ∀ γ ∈ Γ₀, components4D ((crossComp ls Γ₀ γ).biUnion id) = crossComp ls Γ₀ γ := fun γ _ =>
    components4D_biUnion (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ((Finset.filter_subset _ _).trans hSubBox),
      fun a ha b hb hne => hCompΓ₀ a (Finset.filter_subset _ _ ha) b (Finset.filter_subset _ _ hb) hne⟩)
  refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun T hT => ?_, fun T₁ h₁ T₂ h₂ hne hinc => ?_⟩
  · rcases Finset.mem_image.mp hT with ⟨𝒞, h𝒞, rfl⟩; rcases Finset.mem_image.mp h𝒞 with ⟨γ, hγ, rfl⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_, ?_⟩
    · obtain ⟨p, hp⟩ := (mem_PolymerBox4D.mp (hSubBox hγ)).1
      exact ⟨p, Finset.mem_biUnion.mpr ⟨γ, Finset.mem_filter.mpr ⟨hγ, .refl⟩, hp⟩⟩
    · rw [hCC_comp γ hγ]; intro A hA B hB
      have hLift : ∀ {x y}, Relation.ReflTransGen (fun P Q => P ∈ Γ₀ ∧ Q ∈ Γ₀ ∧ crossRel ls P Q) γ x →
          Relation.ReflTransGen (fun P Q => P ∈ Γ₀ ∧ Q ∈ Γ₀ ∧ crossRel ls P Q) x y →
          Relation.ReflTransGen (fun P Q => P ∈ crossComp ls Γ₀ γ ∧ Q ∈ crossComp ls Γ₀ γ ∧ crossRel ls P Q) x y := fun hγx hxy => by
        induction hxy with
        | refl => exact .refl
        | @tail u v hxu huv ih => exact ih.tail ⟨Finset.mem_filter.mpr ⟨huv.1, hγx.trans hxu⟩, Finset.mem_filter.mpr ⟨huv.2.1, (hγx.trans hxu).tail huv⟩, huv.2.2⟩
      exact hLift (Finset.mem_filter.mp hA).2 ((rtg_cross_symm (Finset.mem_filter.mp hA).2).trans (Finset.mem_filter.mp hB).2)
  · rcases Finset.mem_image.mp h₁ with ⟨𝒞₁, h𝒞₁, rfl⟩; rcases Finset.mem_image.mp h𝒞₁ with ⟨γ₁, hγ₁, rfl⟩
    rcases Finset.mem_image.mp h₂ with ⟨𝒞₂, h𝒞₂, rfl⟩; rcases Finset.mem_image.mp h𝒞₂ with ⟨γ₂, hγ₂, rfl⟩
    have hNotReach : ¬ Relation.ReflTransGen (fun A B => A ∈ Γ₀ ∧ B ∈ Γ₀ ∧ crossRel ls A B) γ₁ γ₂ := fun h12 => by
      have hCCeq : crossComp ls Γ₀ γ₁ = crossComp ls Γ₀ γ₂ := by
        ext x; simp only [crossComp, Finset.mem_filter]
        exact ⟨fun ⟨hx, h⟩ => ⟨hx, (rtg_cross_symm h12).trans h⟩, fun ⟨hx, h⟩ => ⟨hx, h12.trans h⟩⟩
      exact hne (congrArg (fun 𝒞 => 𝒞.biUnion id) hCCeq)
    have hDisjC : ∀ A ∈ crossComp ls Γ₀ γ₁, ∀ B ∈ crossComp ls Γ₀ γ₂, A ≠ B := fun A hA B hB hEq => by
      subst hEq; exact hNotReach ((Finset.mem_filter.mp hA).2.trans (rtg_cross_symm (Finset.mem_filter.mp hB).2))
    have hNotInc : ¬ incompat4D ((crossComp ls Γ₀ γ₁).biUnion id) ((crossComp ls Γ₀ γ₂).biUnion id) := by
      rintro (hEq | ⟨p, hp, q, hq, hSh⟩)
      · exact hne hEq
      · rcases Finset.mem_biUnion.mp hp with ⟨A, hA, hpA⟩; rcases Finset.mem_biUnion.mp hq with ⟨B, hB, hqB⟩
        exact hCompΓ₀ A (Finset.filter_subset _ _ hA) B (Finset.filter_subset _ _ hB) (hDisjC A hA B hB) (Or.inr ⟨p, hpA, q, hqB, hSh⟩)
    rcases hinc with hInc | hCr
    · exact hNotInc hInc
    · have hConn : ∀ γ ∈ Γ₀, ∀ A ∈ crossComp ls Γ₀ γ, ∀ B ∈ crossComp ls Γ₀ γ,
          Relation.ReflTransGen (fun X Y => X ∈ crossComp ls Γ₀ γ ∧ Y ∈ crossComp ls Γ₀ γ ∧ crossRel ls X Y) A B := fun γ hγ A hA B hB => by
        have hLift : ∀ {x y}, Relation.ReflTransGen (fun P Q => P ∈ Γ₀ ∧ Q ∈ Γ₀ ∧ crossRel ls P Q) γ x →
            Relation.ReflTransGen (fun P Q => P ∈ Γ₀ ∧ Q ∈ Γ₀ ∧ crossRel ls P Q) x y →
            Relation.ReflTransGen (fun P Q => P ∈ crossComp ls Γ₀ γ ∧ Q ∈ crossComp ls Γ₀ γ ∧ crossRel ls P Q) x y := fun hγx hxy => by
          induction hxy with | refl => exact .refl | @tail u v hxu huv ih => exact ih.tail ⟨Finset.mem_filter.mpr ⟨huv.1, hγx.trans hxu⟩, Finset.mem_filter.mpr ⟨huv.2.1, (hγx.trans hxu).tail huv⟩, huv.2.2⟩
        exact hLift (Finset.mem_filter.mp hA).2 ((rtg_cross_symm (Finset.mem_filter.mp hA).2).trans (Finset.mem_filter.mp hB).2)
      have hDisjT : ∀ A ∈ crossComp ls Γ₀ γ₁, ∀ B ∈ crossComp ls Γ₀ γ₂, Disjoint (touchedIdx ls (plaqSetEdges A)) (touchedIdx ls (plaqSetEdges B)) :=
        fun A hA B hB => Finset.disjoint_left.mpr fun r hr1 hr2 => by
          rcases (Finset.mem_filter.mp hr1).2 with ⟨_, he1⟩; rcases (Finset.mem_filter.mp hr2).2 with ⟨_, he2⟩
          rcases Finset.mem_biUnion.mp he1 with ⟨p, hp, hep⟩; rcases Finset.mem_biUnion.mp he2 with ⟨q, hq, heq⟩
          exact hCompΓ₀ A (Finset.filter_subset _ _ hA) B (Finset.filter_subset _ _ hB) (hDisjC A hA B hB) (Or.inr ⟨p, hp, q, hq, ⟨_, hep, heq⟩⟩)
      rw [crossRel, plaqSetEdges_biUnion, plaqSetEdges_biUnion, touchedIdx_biUnion, touchedIdx_biUnion] at hCr
      rw [crosses_biUnion_iff _ _ (hConn γ₁ hγ₁) _ (fun A hA => Finset.disjoint_right.mpr fun r hr hA' => by
        rcases Finset.mem_biUnion.mp hr with ⟨B, hB, hrB⟩; exact Finset.disjoint_left.mp (hDisjT A hA B hB) hA' hrB)] at hCr
      rcases hCr with ⟨A, hA, hCrA⟩
      have hCrA' := crosses_symm hCrA
      rw [crosses_biUnion_iff _ _ (hConn γ₂ hγ₂) _ (fun B hB => (hDisjT A hA B hB).symm)] at hCrA'
      rcases hCrA' with ⟨B, hB, hCrBA⟩
      exact hNotReach (((Finset.mem_filter.mp hA).2.tail ⟨(Finset.filter_subset _ _ hA), (Finset.filter_subset _ _ hB), crosses_symm hCrBA⟩).trans (rtg_cross_symm (Finset.mem_filter.mp hB).2))

lemma biUnion_superComponents (ls : List (Link4D L × Bool)) (S : Finset (Plaq4D' L)) :
    (superComponents ls S).biUnion id = S := by
  classical
  ext p; simp only [superComponents, Finset.mem_biUnion, Finset.mem_image, id_eq]; constructor
  · rintro ⟨_, ⟨_, ⟨γ, _, rfl⟩, rfl⟩, hp⟩
    rcases Finset.mem_biUnion.mp hp with ⟨γ', hγ', hp'⟩
    rw [← biUnion_components4D S]; exact Finset.mem_biUnion.mpr ⟨γ', Finset.filter_subset _ _ hγ', hp'⟩
  · intro hp; rw [← biUnion_components4D S] at hp; rcases Finset.mem_biUnion.mp hp with ⟨γ, hγ, hpγ⟩
    exact ⟨(crossComp ls (components4D S) γ).biUnion id, ⟨crossComp ls (components4D S) γ, ⟨γ, hγ, rfl⟩, rfl⟩,
      Finset.mem_biUnion.mpr ⟨γ, Finset.mem_filter.mpr ⟨hγ, .refl⟩, hpγ⟩⟩

lemma superComponents_biUnion {ls : List (Link4D L × Bool)} {Ξ : Finset (Finset (Plaq4D' L))}
    (hΞ : Ξ ∈ (SuperBox L ls).powerset.filter (IsCompatible (superIncompat ls))) :
    superComponents ls (Ξ.biUnion id) = Ξ := by
  classical
  rcases Finset.mem_filter.mp hΞ with ⟨hSub, hComp⟩; rw [Finset.mem_powerset] at hSub
  set Γ_all := Ξ.biUnion components4D
  have hΓ_valid : Γ_all ∈ (PolymerBox4D L).powerset.filter (IsCompatible (@incompat4D L)) := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun γ hγ => ?_, fun γ₁ h₁ γ₂ h₂ hne hinc => ?_⟩
    · rcases Finset.mem_biUnion.mp hγ with ⟨T, _, hγT⟩; exact Finset.mem_powerset.mp (Finset.mem_filter.mp (components4D_mem_valid T)).1 hγT
    · rcases Finset.mem_biUnion.mp h₁ with ⟨T₁, hT₁, hγ₁⟩; rcases Finset.mem_biUnion.mp h₂ with ⟨T₂, hT₂, hγ₂⟩
      by_cases hEq : T₁ = T₂
      · subst hEq; exact (Finset.mem_filter.mp (components4D_mem_valid T₁)).2 γ₁ hγ₁ γ₂ hγ₂ hne hinc
      · rcases hinc with rfl | ⟨p, hp, q, hq, hSh⟩; (exact hne rfl)
        exact hComp T₁ hT₁ T₂ hT₂ hEq (Or.inl (Or.inr ⟨p, by rw [← biUnion_components4D T₁]; exact Finset.mem_biUnion.mpr ⟨γ₁, hγ₁, hp⟩,
          q, by rw [← biUnion_components4D T₂]; exact Finset.mem_biUnion.mpr ⟨γ₂, hγ₂, hq⟩, hSh⟩))
  have hCompS : components4D (Ξ.biUnion id) = Γ_all := by
    have hU : Γ_all.biUnion id = Ξ.biUnion id := by
      ext p; simp only [Γ_all, Finset.mem_biUnion, id_eq]; constructor
      · rintro ⟨γ, ⟨T, hT, hγT⟩, hp⟩; exact ⟨T, hT, by rw [← biUnion_components4D T]; exact Finset.mem_biUnion.mpr ⟨γ, hγT, hp⟩⟩
      · rintro ⟨T, hT, hp⟩; rw [← biUnion_components4D T] at hp; rcases Finset.mem_biUnion.mp hp with ⟨γ, hγT, hpγ⟩; exact ⟨γ, ⟨T, hT, hγT⟩, hpγ⟩
    rw [← hU, components4D_biUnion hΓ_valid]
  have hStep : ∀ {T}, T ∈ Ξ → ∀ {A B}, A ∈ components4D T →
      Relation.ReflTransGen (fun X Y => X ∈ Γ_all ∧ Y ∈ Γ_all ∧ crossRel ls X Y) A B → B ∈ components4D T := fun {T} hT {A B} hA hAB => by
    induction hAB with
    | refl => exact hA
    | @tail X Y _ hXY ih =>
      rcases Finset.mem_biUnion.mp hXY.2.1 with ⟨T', hT', hYT'⟩
      by_cases hEq : T = T'; (exact hEq ▸ hYT')
      have hSub1 : touchedIdx ls (plaqSetEdges X) ⊆ touchedIdx ls (plaqSetEdges T) := fun r hr => by
        rcases Finset.mem_filter.mp hr with ⟨hRg, hlt, he⟩
        exact Finset.mem_filter.mpr ⟨hRg, hlt, Finset.biUnion_subset_biUnion_of_subset_left _
          (fun p hp => by rw [← biUnion_components4D T]; exact Finset.mem_biUnion.mpr ⟨X, ih, hp⟩) he⟩
      have hSub2 : touchedIdx ls (plaqSetEdges Y) ⊆ touchedIdx ls (plaqSetEdges T') := fun r hr => by
        rcases Finset.mem_filter.mp hr with ⟨hRg, hlt, he⟩
        exact Finset.mem_filter.mpr ⟨hRg, hlt, Finset.biUnion_subset_biUnion_of_subset_left _
          (fun p hp => by rw [← biUnion_components4D T']; exact Finset.mem_biUnion.mpr ⟨Y, hYT', hp⟩) he⟩
      exact absurd (Or.inr (crosses_mono hSub1 hSub2 hXY.2.2)) (hComp T hT T' hT' hEq)
  have hCCEq : ∀ {T}, T ∈ Ξ → ∀ A ∈ components4D T, crossComp ls Γ_all A = components4D T := fun {T} hT A hA => by
    ext B; simp only [crossComp, Finset.mem_filter]; refine ⟨fun ⟨_, hAB⟩ => hStep hT hA hAB, fun hB => ⟨Finset.mem_biUnion.mpr ⟨T, hT, hB⟩, ?_⟩⟩
    have hLift : ∀ {Y}, Relation.ReflTransGen (fun P Q => P ∈ components4D T ∧ Q ∈ components4D T ∧ crossRel ls P Q) A Y →
        Relation.ReflTransGen (fun P Q => P ∈ Γ_all ∧ Q ∈ Γ_all ∧ crossRel ls P Q) A Y := fun h => by
      induction h with | refl => exact .refl | @tail P Q _ hPQ ih => exact ih.tail ⟨Finset.mem_biUnion.mpr ⟨T, hT, hPQ.1⟩, Finset.mem_biUnion.mpr ⟨T, hT, hPQ.2.1⟩, hPQ.2.2⟩
    exact hLift ((Finset.mem_filter.mp (hSub hT)).2.2 A hA B hB)
  ext T; simp only [superComponents, hCompS, Finset.mem_image]; constructor
  · rintro ⟨_, ⟨A, hA, rfl⟩, rfl⟩; rcases Finset.mem_biUnion.mp hA with ⟨T', hT', hAT'⟩
    rwa [hCCEq hT' A hAT', biUnion_components4D T']
  · intro hT; obtain ⟨p, hp⟩ := (Finset.mem_filter.mp (hSub hT)).2.1
    rw [← biUnion_components4D T] at hp; rcases Finset.mem_biUnion.mp hp with ⟨A, hAT, _⟩
    exact ⟨crossComp ls Γ_all A, ⟨A, Finset.mem_biUnion.mpr ⟨T, hT, hAT⟩, rfl⟩, by rw [hCCEq hT A hAT, biUnion_components4D T]⟩

/-! ### 3. Super-Polymer Activity, Reality, Uniform Bound & Exact Two-Ratio Expansion -/

/-- Super-polymer activity `z̃(S)` for a super-polymer `S ⊆ Plaq4D' L`. -/
def superActivityC (N : ℕ) (β κ : ℝ) (ls : List (Link4D L × Bool)) (S : Finset (Plaq4D' L)) : ℂ :=
  ((fundEigenvalue N κ : ℂ) ^ (touchedIdx ls (plaqSetEdges S)).card)⁻¹ *
    ∫ U, ((1 : ℂ) / (N : ℂ)) * (orientedListProd U (sublistOfFinset ls (touchedIdx ls (plaqSetEdges S)))).trace *
      ((∏ p ∈ S, plaqPerturb N β (plaqHol4D N U p) : ℝ) : ℂ) ∂(μProdLink4D N L (tiltedLinkMeasure N κ))

def superActivity (N : ℕ) (β κ : ℝ) (ls : List (Link4D L × Bool)) (S : Finset (Plaq4D' L)) : ℝ :=
  (superActivityC N β κ ls S).re

/-- Reality of `superActivityC`: complex conjugation preserves `CompactSU N` Haar measure, link weight, and plaquette perturbations. -/
theorem superActivityC_eq_ofReal (N : ℕ) (β κ : ℝ) (ls : List (Link4D L × Bool)) (S : Finset (Plaq4D' L)) :
    superActivityC N β κ ls S = (superActivity N β κ ls S : ℂ) := by
  set μ := μProdLink4D N L (tiltedLinkMeasure N κ)
  set I : ℂ := ∫ U, ((1 : ℂ) / (N : ℂ)) * (orientedListProd U (sublistOfFinset ls (touchedIdx ls (plaqSetEdges S)))).trace *
    ((∏ p ∈ S, plaqPerturb N β (plaqHol4D N U p) : ℝ) : ℂ) ∂μ
  let eC : Config4D N L ≃ᵐ Config4D N L :=
    ⟨⟨fun U e => suNConj (U e), fun U e => suNConj (U e), fun U => funext fun e => suNConj_invol (U e), fun U => funext fun e => suNConj_invol (U e)⟩,
      measurable_pi_lambda _ fun e => (continuous_suNConj N).measurable.comp (measurable_pi_apply e),
      measurable_pi_lambda _ fun e => (continuous_suNConj N).measurable.comp (measurable_pi_apply e)⟩
  have hmp : MeasurePreserving eC μ μ := measurePreserving_pi _ _ fun _ => measurePreserving_suNConj_tilted κ
  have hIconj : starRingEnd ℂ I = I := by
    rw [show starRingEnd ℂ I = ∫ U, starRingEnd ℂ (((1 : ℂ) / (N : ℂ)) * (orientedListProd U (sublistOfFinset ls (touchedIdx ls (plaqSetEdges S)))).trace *
        ((∏ p ∈ S, plaqPerturb N β (plaqHol4D N U p) : ℝ) : ℂ)) ∂μ from integral_conj.symm, ← hmp.integral_comp']
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    have hP : ∏ p ∈ S, plaqPerturb N β (plaqHol4D N (eC U) p) = ∏ p ∈ S, plaqPerturb N β (plaqHol4D N U p) :=
      Finset.prod_congr rfl fun p _ => by simp only [eC, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, plaqHol4D_suNConj, plaqPerturb, linkWeight, suNReTr_suNConj]
    have hTr : (orientedListProd (eC U) (sublistOfFinset ls (touchedIdx ls (plaqSetEdges S)))).trace =
        starRingEnd ℂ (orientedListProd U (sublistOfFinset ls (touchedIdx ls (plaqSetEdges S)))).trace := by
      change (orientedListProd (fun e => suNConj (U e)) _).trace = _
      rw [orientedListProd_suNConj, Matrix.trace, Matrix.trace]; simp [Matrix.diag, map_sum]
    dsimp only; rw [map_mul, map_mul, map_div₀, map_one, Complex.conj_natCast, Complex.conj_ofReal, hTr, Complex.conj_conj, hP]
  have hIreal : I = (I.re : ℂ) := Complex.ext rfl (by simp only [Complex.ofReal_im]; have := congrArg Complex.im hIconj; simp at this; linarith)
  have hSC : superActivityC N β κ ls S = (((fundEigenvalue N κ ^ (touchedIdx ls (plaqSetEdges S)).card)⁻¹ * I.re : ℝ) : ℂ) := by
    change ((fundEigenvalue N κ : ℂ) ^ (touchedIdx ls (plaqSetEdges S)).card)⁻¹ * I = _
    rw [hIreal, ← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [superActivity, hSC, Complex.ofReal_re]

/-- Uniform super-polymer activity bound `|z̃(S)| ≤ ((e^{2β} - 1) / λ_fund(N, κ)^4)^|S|`. -/
theorem abs_superActivity_le {N : ℕ} (hN : 2 ≤ N) {β κ : ℝ} (hβ : 0 ≤ β) (hκ : 0 < κ)
    (ls : List (Link4D L × Bool)) (hnd : (ls.map Prod.fst).Nodup) (S : Finset (Plaq4D' L)) :
    |superActivity N β κ ls S| ≤ ((Real.exp (2 * β) - 1) / (fundEigenvalue N κ) ^ 4) ^ S.card := by
  have hbd := fundEigenvalue_bounds hN hκ
  have hlamP : 0 < fundEigenvalue N κ := hbd.1
  have hlamLe : fundEigenvalue N κ ≤ 1 := (lt_of_le_of_lt hbd.2.1 hbd.2.2).le
  set μ := μProdLink4D N L (tiltedLinkMeasure N κ)
  have hTrLe : ∀ U : Config4D N L, ∀ l : List (Link4D L × Bool), ‖((1 : ℂ) / (N : ℂ)) * (orientedListProd U l).trace‖ ≤ 1 := fun U l => by
    have hEx : ∃ g : CompactSU N, g.1 = orientedListProd U l := by
      induction l with
      | nil => exact ⟨1, rfl⟩
      | cons a rest ih =>
        rcases ih with ⟨g, hg⟩; rw [orientedListProd]; unfold orientedLinkMat; split_ifs
        · exact ⟨U a.1 * g, by simp [hg]⟩
        · exact ⟨(U a.1)⁻¹ * g, by simp [hg]⟩
    rcases hEx with ⟨g, hg⟩; rw [← hg, norm_mul, one_div, norm_inv, Complex.norm_natCast]
    have htr : ‖g.1.trace‖ ≤ (N : ℝ) := (norm_sum_le _ _).trans (by
      calc ∑ i : Fin N, ‖g.1 i i‖ ≤ ∑ _i : Fin N, (1 : ℝ) := Finset.sum_le_sum fun i _ => norm_suN_entry_le_one N g i i
        _ = (N : ℝ) := by simp)
    rw [inv_mul_le_iff₀ (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < N), mul_one]; exact htr
  have hIntNorm : ‖∫ U, ((1 : ℂ) / (N : ℂ)) * (orientedListProd U (sublistOfFinset ls (touchedIdx ls (plaqSetEdges S)))).trace *
      ((∏ p ∈ S, plaqPerturb N β (plaqHol4D N U p) : ℝ) : ℂ) ∂μ‖ ≤ (Real.exp (2 * β) - 1) ^ S.card := by
    have hcont : Continuous (fun U : Config4D N L => ((1 : ℂ) / (N : ℂ)) * (orientedListProd U (sublistOfFinset ls (touchedIdx ls (plaqSetEdges S)))).trace *
        ((∏ p ∈ S, plaqPerturb N β (plaqHol4D N U p) : ℝ) : ℂ)) :=
      (continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_orientedListProd N _ i i)).mul
        (Complex.continuous_ofReal.comp (continuous_finsetProd _ fun p _ => (continuous_plaqPerturb N β).comp (continuous_plaqHol4D N p)))
    calc ‖∫ U, ((1 : ℂ) / (N : ℂ)) * (orientedListProd U (sublistOfFinset ls (touchedIdx ls (plaqSetEdges S)))).trace *
          ((∏ p ∈ S, plaqPerturb N β (plaqHol4D N U p) : ℝ) : ℂ) ∂μ‖
        ≤ ∫ U, ‖((1 : ℂ) / (N : ℂ)) * (orientedListProd U (sublistOfFinset ls (touchedIdx ls (plaqSetEdges S)))).trace *
          ((∏ p ∈ S, plaqPerturb N β (plaqHol4D N U p) : ℝ) : ℂ)‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ _U, (Real.exp (2 * β) - 1) ^ S.card ∂μ := integral_mono
          (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).norm (integrable_const _) fun U => by
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
            calc ‖((1 : ℂ) / (N : ℂ)) * (orientedListProd U _).trace‖ * ∏ p ∈ S, |plaqPerturb N β (plaqHol4D N U p)|
                ≤ 1 * ∏ _p ∈ S, (Real.exp (2 * β) - 1) := mul_le_mul (hTrLe U _)
                  (Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p _ => abs_plaqPerturb_le N hβ _) (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one
              _ = (Real.exp (2 * β) - 1) ^ S.card := by simp
      _ = (Real.exp (2 * β) - 1) ^ S.card := by simp
  have hCardT : (touchedIdx ls (plaqSetEdges S)).card ≤ 4 * S.card := by
    have hInj : (touchedIdx ls (plaqSetEdges S)).card ≤ (plaqSetEdges S).card := by
      rw [← Finset.card_attach]
      refine Finset.card_le_card_of_injOn (fun r => (ls[r.1]'((Finset.mem_filter.mp r.2).2.1)).1)
        (fun r _ => (Finset.mem_filter.mp r.2).2.2) (fun r₁ _ r₂ _ hEq => Subtype.ext ?_)
      have hlt₁ := (Finset.mem_filter.mp r₁.2).2.1; have hlt₂ := (Finset.mem_filter.mp r₂.2).2.1
      have h1 : (ls.map Prod.fst)[r₁.1]'(by simpa using hlt₁) = (ls.map Prod.fst)[r₂.1]'(by simpa using hlt₂) := by simp [hEq]
      exact congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨r₁.1, by simpa using hlt₁⟩) (a₂ := ⟨r₂.1, by simpa using hlt₂⟩) h1)
    calc (touchedIdx ls (plaqSetEdges S)).card ≤ (plaqSetEdges S).card := hInj
      _ ≤ ∑ p ∈ S, (plaq4DEdges p).card := Finset.card_biUnion_le
      _ = 4 * S.card := by simp [SU2D4Coupled.card_plaq4DEdges, mul_comm]
  have hPowGe : (fundEigenvalue N κ) ^ (4 * S.card) ≤ (fundEigenvalue N κ) ^ (touchedIdx ls (plaqSetEdges S)).card :=
    pow_le_pow_of_le_one hlamP.le hlamLe hCardT
  have hEqAbs : |superActivity N β κ ls S| = ‖superActivityC N β κ ls S‖ := by
    rw [superActivityC_eq_ofReal N β κ ls S, Complex.norm_real, Real.norm_eq_abs]
  rw [hEqAbs, superActivityC, norm_mul, norm_inv, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlamP]
  calc ((fundEigenvalue N κ) ^ (touchedIdx ls (plaqSetEdges S)).card)⁻¹ * ‖_‖
      ≤ ((fundEigenvalue N κ) ^ (4 * S.card))⁻¹ * (Real.exp (2 * β) - 1) ^ S.card :=
        mul_le_mul (inv_anti₀ (pow_pos hlamP _) hPowGe) hIntNorm (norm_nonneg _) (inv_nonneg.mpr (pow_nonneg hlamP.le _))
    _ = ((Real.exp (2 * β) - 1) / (fundEigenvalue N κ) ^ 4) ^ S.card := by rw [div_pow, ← pow_mul, div_eq_inv_mul]

/-- Untouched-polymer matching: on clusters disjoint from `ls`, `SuperBox` coincides with `PolymerBox4D`
and `superActivityC` coincides with `polymerActivity4DC_prod`. -/
lemma polymerZ_superBox_sdiff_eq {N : ℕ} (hN : 2 ≤ N) (L : Fin 4 → ℕ) (β κ : ℝ)
    (ls : List (Link4D L × Bool)) :
    polymerZ (superIncompat ls) (superActivityC N β κ ls)
      (SuperBox L ls \ (SuperBox L ls).filter fun S => (touchedIdx ls (plaqSetEdges S)).Nonempty) =
    polymerZ (@incompat4D L) (polymerActivity4DC_prod N (tiltedLinkMeasure N κ) β)
      (PolymerBox4D L \ (PolymerBox4D L).filter fun γ => (touchedIdx ls (plaqSetEdges γ)).Nonempty) := by
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  set SuperTouchB := (SuperBox L ls).filter fun S => (touchedIdx ls (plaqSetEdges S)).Nonempty
  set TouchB := (PolymerBox4D L).filter fun γ => (touchedIdx ls (plaqSetEdges γ)).Nonempty
  have hSetEq : SuperBox L ls \ SuperTouchB = PolymerBox4D L \ TouchB := by
    ext S; constructor
    · intro hS; rcases Finset.mem_sdiff.mp hS with ⟨hSB, hNotST⟩
      have hTEmp : touchedIdx ls (plaqSetEdges S) = ∅ := by
        by_contra hNe; exact hNotST (Finset.mem_filter.mpr ⟨hSB, Finset.nonempty_iff_ne_empty.mpr hNe⟩)
      have hSB' : S.Nonempty ∧ ∀ γ₁ ∈ components4D S, ∀ γ₂ ∈ components4D S,
          Relation.ReflTransGen (fun A B => A ∈ components4D S ∧ B ∈ components4D S ∧ crossRel ls A B) γ₁ γ₂ := by
        classical exact (Finset.mem_filter.mp hSB).2
      rcases hSB' with ⟨hNe, hConn⟩
      have hOne : ∀ γ₁ ∈ components4D S, ∀ γ₂ ∈ components4D S, γ₁ = γ₂ := fun γ₁ h₁ γ₂ h₂ => by
        cases hConn γ₁ h₁ γ₂ h₂ with
        | refl => rfl
        | tail _ hAB =>
          have hSub : touchedIdx ls (plaqSetEdges γ₂) ⊆ touchedIdx ls (plaqSetEdges S) := fun r hr => by
            rcases Finset.mem_filter.mp hr with ⟨hRg, hlt, he⟩
            exact Finset.mem_filter.mpr ⟨hRg, hlt, Finset.biUnion_subset_biUnion_of_subset_left _
              (fun p hp => by rw [← biUnion_components4D S]; exact Finset.mem_biUnion.mpr ⟨γ₂, h₂, hp⟩) he⟩
          have hSub0 : touchedIdx ls (plaqSetEdges γ₂) = ∅ := Finset.subset_empty.mp (hTEmp ▸ hSub)
          have hCr := hAB.2.2; rw [crossRel, hSub0] at hCr; exact absurd hCr (not_crosses_empty_right _)
      obtain ⟨p, hp⟩ := hNe; rw [← biUnion_components4D S] at hp; rcases Finset.mem_biUnion.mp hp with ⟨γ₀, hγ₀, _⟩
      have hSEq : S = γ₀ := by
        rw [← biUnion_components4D S]; ext q; simp only [Finset.mem_biUnion, id_eq]
        exact ⟨fun ⟨γ, hγ, hq⟩ => hOne γ hγ γ₀ hγ₀ ▸ hq, fun hq => ⟨γ₀, hγ₀, hq⟩⟩
      refine Finset.mem_sdiff.mpr ⟨hSEq ▸ Finset.mem_powerset.mp (Finset.mem_filter.mp (components4D_mem_valid S)).1 hγ₀, fun hTB => ?_⟩
      rcases (Finset.mem_filter.mp hTB).2 with ⟨r, hr⟩; rw [hTEmp] at hr; exact Finset.notMem_empty r hr
    · intro hS; rcases Finset.mem_sdiff.mp hS with ⟨hBox, hNotTB⟩
      have hTEmp : touchedIdx ls (plaqSetEdges S) = ∅ := by
        by_contra hNe; exact hNotTB (Finset.mem_filter.mpr ⟨hBox, Finset.nonempty_iff_ne_empty.mpr hNe⟩)
      have hSingle : components4D S = {S} := by
        have h := components4D_biUnion (Γ := {S}) (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (by simp [hBox]), fun a ha b hb hne => absurd (by simp at ha hb; rw [ha, hb]) hne⟩)
        simpa using h
      have hInSB : S ∈ SuperBox L ls := by
        classical exact Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), (mem_PolymerBox4D.mp hBox).1,
          fun a ha b hb => by rw [hSingle] at ha hb; simp at ha hb; rw [ha, hb]⟩
      refine Finset.mem_sdiff.mpr ⟨hInSB, fun hST => ?_⟩
      rcases (Finset.mem_filter.mp hST).2 with ⟨r, hr⟩; rw [hTEmp] at hr; exact Finset.notMem_empty r hr
  have hNotTB : ∀ γ ∈ PolymerBox4D L \ TouchB, touchedIdx ls (plaqSetEdges γ) = ∅ := fun γ hγ => by
    rcases Finset.mem_sdiff.mp hγ with ⟨h1, h2⟩
    dsimp only [TouchB] at h2; rw [Finset.mem_filter] at h2
    by_contra hNe; exact h2 ⟨h1, Finset.nonempty_iff_ne_empty.mpr hNe⟩
  rw [hSetEq, polymerZ, polymerZ]
  have hCompEq : ∀ Γ ∈ (PolymerBox4D L \ TouchB).powerset, IsCompatible (superIncompat ls) Γ ↔ IsCompatible (@incompat4D L) Γ := fun Γ hΓ => by
    refine ⟨fun h a ha b hb hne hinc => h a ha b hb hne (Or.inl hinc), fun h a ha b hb hne hinc => ?_⟩
    rcases hinc with hinc | hCr; (exact h a ha b hb hne hinc)
    rw [crossRel, hNotTB b (Finset.mem_powerset.mp hΓ hb)] at hCr; exact not_crosses_empty_right _ hCr
  rw [Finset.filter_congr hCompEq]; refine Finset.sum_congr rfl fun Γ hΓ => Finset.prod_congr rfl fun γ hγ => ?_
  have hEmp : touchedIdx ls (plaqSetEdges γ) = ∅ := hNotTB γ (Finset.mem_powerset.mp (Finset.mem_filter.mp hΓ).1 hγ)
  have hSub0 : sublistOfFinset ls ∅ = [] := by simp [sublistOfFinset]
  simp only [superActivityC, hEmp, Finset.card_empty, pow_zero, inv_one, one_mul, hSub0, orientedListProd, Matrix.trace_one, Fintype.card_fin]
  simp_rw [show ((1 : ℂ) / (N : ℂ)) * (N : ℂ) = 1 by field_simp [hN0], one_mul]
  rw [polymerActivity4DC_prod, polymerActivity4D_prod]; exact integral_ofReal

/-- Exact super-polymer expansion of the numerator and untouched-polymer matching (`SuperBox \ SuperTouchB = PolymerBox \ TouchB`). -/
theorem wilsonExpectProca4D_eq_superRatio {N : ℕ} (hN : 2 ≤ N) (L : Fin 4 → ℕ)
    {R T : ℕ} (hR1 : 1 ≤ R) (hT1 : 1 ≤ T) (hR : R ≤ L 0) (hT : T ≤ L 3) (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1))
    {β κ : ℝ} (hκ : 0 < κ) :
    let ls := rectLoopList4D hR hT y₀ z₀
    let SuperTouchB := (SuperBox L ls).filter fun S => (touchedIdx ls (plaqSetEdges S)).Nonempty
    let TouchB := (PolymerBox4D L).filter fun γ => (touchedIdx ls (plaqSetEdges γ)).Nonempty
    polymerZ (superIncompat ls) (superActivityC N β κ ls) (SuperBox L ls \ SuperTouchB) =
      polymerZ (@incompat4D L) (polymerActivity4DC_prod N (tiltedLinkMeasure N κ) β) (PolymerBox4D L \ TouchB) ∧
    (∫ U, wilsonLoop4D N hR hT y₀ z₀ U * (boltzmann4D N β U : ℂ) ∂(μProdLink4D N L (tiltedLinkMeasure N κ))) =
      ((linkPartition N β : ℂ) ^ Fintype.card (Plaq4D' L)) * ((fundEigenvalue N κ : ℂ) ^ (2 * (R + T))) *
        polymerZ (superIncompat ls) (superActivityC N β κ ls) (SuperBox L ls) := by
  intro ls _ _
  have hlam : fundEigenvalue N κ ≠ 0 := (fundEigenvalue_bounds hN hκ).1.ne'
  refine ⟨polymerZ_superBox_sdiff_eq hN L β κ ls, ?_⟩
  set μ := μProdLink4D N L (tiltedLinkMeasure N κ)
  have hExp : ∀ U : Config4D N L, wilsonLoop4D N hR hT y₀ z₀ U * (boltzmann4D N β U : ℂ) =
      ((linkPartition N β : ℂ) ^ Fintype.card (Plaq4D' L)) *
        ∑ S ∈ (Finset.univ : Finset (Plaq4D' L)).powerset,
          ((1 : ℂ) / (N : ℂ)) * (orientedListProd U ls).trace * ((∏ p ∈ S, plaqPerturb N β (plaqHol4D N U p) : ℝ) : ℂ) := fun U => by
    have hB : (boltzmann4D N β U : ℂ) = ((linkPartition N β : ℂ) ^ Fintype.card (Plaq4D' L)) *
        ∑ S ∈ (Finset.univ : Finset (Plaq4D' L)).powerset, ((∏ p ∈ S, plaqPerturb N β (plaqHol4D N U p) : ℝ) : ℂ) := by
      rw [boltzmann4D_eq_linkPartition_mul_sum, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_sum]
    rw [hB, wilsonLoop4D, rectLoopHol4D_eq_orientedListProd, ← mul_assoc,
      mul_comm (((1 : ℂ) / (N : ℂ)) * (orientedListProd U ls).trace), mul_assoc, Finset.mul_sum]
  simp_rw [hExp]
  rw [integral_const_mul, integral_finsetSum (Finset.univ : Finset (Plaq4D' L)).powerset
    (f := fun S U => ((1 : ℂ) / (N : ℂ)) * (orientedListProd U ls).trace * ((∏ p ∈ S, plaqPerturb N β (plaqHol4D N U p) : ℝ) : ℂ)) fun S _ =>
    ((continuous_const.mul (continuous_finsetSum _ fun i _ => continuous_orientedListProd N _ i i)).mul
      (Complex.continuous_ofReal.comp (continuous_finsetProd _ fun p _ => (continuous_plaqPerturb N β).comp (continuous_plaqHol4D N p)))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  rw [mul_assoc]; congr 1; rw [polymerZ, Finset.mul_sum]
  refine Finset.sum_nbij' (superComponents ls) (fun Ξ => Ξ.biUnion id)
    (fun S _ => superComponents_mem_valid ls S) (fun _ _ => Finset.mem_powerset.mpr (Finset.subset_univ _))
    (fun S _ => biUnion_superComponents ls S) (fun Ξ hΞ => superComponents_biUnion hΞ) fun S _ => ?_
  set Ξ := superComponents ls S; have hΞ := superComponents_mem_valid ls S
  have hCompΞ := (Finset.mem_filter.mp hΞ).2
  have hDisjPlaq : Set.PairwiseDisjoint (Ξ : Set (Finset (Plaq4D' L))) id := fun T₁ h₁ T₂ h₂ hne =>
    Finset.disjoint_left.mpr fun p hp1 hp2 => hCompΞ T₁ h₁ T₂ h₂ hne (Or.inl (Or.inr ⟨p, hp1, p, hp2, SU2D4Coupled.plaqSharesEdge4D_refl p⟩))
  have hProdS : ∀ U : Config4D N L, ((∏ p ∈ S, plaqPerturb N β (plaqHol4D N U p) : ℝ) : ℂ) =
      ∏ T ∈ Ξ, ((∏ p ∈ T, plaqPerturb N β (plaqHol4D N U p) : ℝ) : ℂ) := fun U => by
    rw [← biUnion_superComponents ls S, Finset.prod_biUnion hDisjPlaq, Complex.ofReal_prod]; rfl
  simp_rw [hProdS]
  have hNC := integral_trace_orientedListProd_nonCrossing hN κ hlam ls (rectLoopList4D_links_nodup hR1 hT1 hR hT y₀ z₀)
    Ξ plaqSetEdges (fun T U => ∏ p ∈ T, plaqPerturb N β (plaqHol4D N U p))
    (fun T _ => continuous_finsetProd _ fun p _ => (continuous_plaqPerturb N β).comp (continuous_plaqHol4D N p))
    (fun T _ U V hUV => Finset.prod_congr rfl fun p hp => congrArg (plaqPerturb N β) (plaqHol4D_eq_of_eq_on_edges fun e he => hUV e (Finset.mem_biUnion.mpr ⟨p, hp, he⟩)))
    (fun T _ h U => Finset.prod_congr rfl fun p _ => by
      change plaqPerturb N β (plaqHol4D N (gaugeAct4D N (fun _ => h) U) p) = plaqPerturb N β (plaqHol4D N U p)
      rw [plaqHol4D_gaugeAct, plaqPerturb_conj])
    (fun T₁ h₁ T₂ h₂ hne => Finset.disjoint_left.mpr fun e he1 he2 => by
      rcases Finset.mem_biUnion.mp he1 with ⟨p, hp, hep⟩; rcases Finset.mem_biUnion.mp he2 with ⟨q, hq, heq⟩
      exact hCompΞ T₁ h₁ T₂ h₂ hne (Or.inl (Or.inr ⟨p, hp, q, hq, ⟨e, hep, heq⟩⟩)))
    (fun T₁ h₁ T₂ h₂ hne hCr => hCompΞ T₁ h₁ T₂ h₂ hne (Or.inr hCr))
  rw [show ls.length = 2 * (R + T) from rectLoopList4D_length hR hT y₀ z₀] at hNC
  exact hNC

end SuperPolymerExpansion

/-! ### 4. Rectangle Loop Crossing Locality (`L¹` Metric on `(x, t)`-Plane) -/

section RectCrossingLocality
variable {L : Fin 4 → ℕ}

def d1_03 (p q : ℕ × ℕ) : ℕ := Int.natAbs ((p.1 : ℤ) - q.1) + Int.natAbs ((p.2 : ℤ) - q.2)
lemma d1_03_symm (p q : ℕ × ℕ) : d1_03 p q = d1_03 q p := by unfold d1_03; omega
lemma d1_03_triangle (p q r : ℕ × ℕ) : d1_03 p r ≤ d1_03 p q + d1_03 q r := by unfold d1_03; omega

def rectLoopCoord03 (R T r : ℕ) : ℕ × ℕ :=
  if r < R then (r, 0) else if r < R + T then (R, r - R)
  else if r < 2 * R + T then (2 * R + T - 1 - r, T) else (0, 2 * R + 2 * T - 1 - r)
private def rectContCoord (R T r : ℕ) : ℕ × ℕ :=
  if r < R then (r, 0) else if r < R + T then (R, r - R)
  else if r < 2 * R + T then (2 * R + T - r, T) else (0, 2 * R + 2 * T - r)
private lemma d1_03_rectLoopCoord_cont (R T r : ℕ) (hr : r < 2 * (R + T)) :
    d1_03 (rectLoopCoord03 R T r) (rectContCoord R T r) ≤ 1 := by
  unfold d1_03 rectLoopCoord03 rectContCoord; split_ifs <;> omega

theorem rectLoopCoord03_crossing_d1_le {R T a c b d : ℕ} (hac : a < c) (hcb : c < b) (hbd : b < d)
    (hd : d < 2 * (R + T)) :
    d1_03 (rectLoopCoord03 R T a) (rectLoopCoord03 R T c) ≤
      d1_03 (rectLoopCoord03 R T a) (rectLoopCoord03 R T b) + d1_03 (rectLoopCoord03 R T c) (rectLoopCoord03 R T d) + 6 := by
  have hCont : d1_03 (rectContCoord R T a) (rectContCoord R T c) ≤
      d1_03 (rectContCoord R T a) (rectContCoord R T b) + d1_03 (rectContCoord R T c) (rectContCoord R T d) := by
    unfold d1_03 rectContCoord; split_ifs <;> omega
  have h1 := d1_03_rectLoopCoord_cont R T a (by omega); have h2 := d1_03_rectLoopCoord_cont R T c (by omega)
  have h3 := d1_03_rectLoopCoord_cont R T b (by omega); have h4 := d1_03_rectLoopCoord_cont R T d (by omega)
  have t1 := d1_03_triangle (rectLoopCoord03 R T a) (rectContCoord R T a) (rectLoopCoord03 R T c)
  have t2 := d1_03_triangle (rectContCoord R T a) (rectContCoord R T c) (rectLoopCoord03 R T c)
  have t3 := d1_03_triangle (rectContCoord R T a) (rectLoopCoord03 R T a) (rectContCoord R T b)
  have t4 := d1_03_triangle (rectLoopCoord03 R T a) (rectLoopCoord03 R T b) (rectContCoord R T b)
  have t5 := d1_03_triangle (rectContCoord R T c) (rectLoopCoord03 R T c) (rectContCoord R T d)
  have t6 := d1_03_triangle (rectLoopCoord03 R T c) (rectLoopCoord03 R T d) (rectContCoord R T d)
  have s1 := d1_03_symm (rectContCoord R T a) (rectLoopCoord03 R T a)
  have s2 := d1_03_symm (rectContCoord R T c) (rectLoopCoord03 R T c); omega

lemma rectLoopList4D_getElem_coord03 {R T : ℕ} (hR : R ≤ L 0) (hT : T ≤ L 3)
    (y₀ : Fin (L 1 + 1)) (z₀ : Fin (L 2 + 1)) (r : ℕ) (hr : r < (rectLoopList4D hR hT y₀ z₀).length) :
    ((((rectLoopList4D hR hT y₀ z₀)[r]'hr).1.2.1 0).1, (((rectLoopList4D hR hT y₀ z₀)[r]'hr).1.2.1 3).1) =
      rectLoopCoord03 R T r := by
  have hr2 : r < 2 * (R + T) := by rwa [rectLoopList4D_length] at hr
  simp only [rectLoopList4D, rectLoopCoord03] at hr ⊢
  by_cases h1 : r < R
  · rw [if_pos h1, List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
      List.getElem_append_left (by simp; omega), List.getElem_map]; simp [SU2D4Coupled.rectLink0, SU2D4Coupled.site03]
  · rw [if_neg h1]; by_cases h2 : r < R + T
    · rw [if_pos h2, List.getElem_append_left (by simp; omega), List.getElem_append_left (by simp; omega),
        List.getElem_append_right (by simp; omega), List.getElem_map]; simp [SU2D4Coupled.rectLink3, SU2D4Coupled.site03]
    · rw [if_neg h2]; by_cases h3 : r < 2 * R + T
      · rw [if_pos h3, List.getElem_append_left (by simp; omega), List.getElem_append_right (by simp; omega),
          List.getElem_map, List.getElem_reverse]; simp [SU2D4Coupled.rectLink0, SU2D4Coupled.site03]; omega
      · rw [if_neg h3, List.getElem_append_right (by simp; omega), List.getElem_map, List.getElem_reverse]
        simp [SU2D4Coupled.rectLink3, SU2D4Coupled.site03]; omega

theorem card_rectLoop_ball_le (R T : ℕ) (p₀ : ℕ × ℕ) (D : ℕ) :
    ((Finset.range (2 * (R + T))).filter (fun r => d1_03 p₀ (rectLoopCoord03 R T r) ≤ D)).card ≤ 4 * (2 * D + 1) := by
  let S0 := (Finset.range (2 * (R + T))).filter (fun r => r < R ∧ d1_03 p₀ (rectLoopCoord03 R T r) ≤ D)
  let S1 := (Finset.range (2 * (R + T))).filter (fun r => R ≤ r ∧ r < R + T ∧ d1_03 p₀ (rectLoopCoord03 R T r) ≤ D)
  let S2 := (Finset.range (2 * (R + T))).filter (fun r => R + T ≤ r ∧ r < 2 * R + T ∧ d1_03 p₀ (rectLoopCoord03 R T r) ≤ D)
  let S3 := (Finset.range (2 * (R + T))).filter (fun r => 2 * R + T ≤ r ∧ d1_03 p₀ (rectLoopCoord03 R T r) ≤ D)
  have hSub : (Finset.range (2 * (R + T))).filter (fun r => d1_03 p₀ (rectLoopCoord03 R T r) ≤ D) ⊆ S0 ∪ S1 ∪ S2 ∪ S3 := fun r hr => by
    rcases Finset.mem_filter.mp hr with ⟨hRg, hD⟩; simp only [Finset.mem_union, Finset.mem_filter, S0, S1, S2, S3]
    by_cases h1 : r < R; (exact Or.inl (Or.inl (Or.inl ⟨hRg, h1, hD⟩)))
    by_cases h2 : r < R + T; (exact Or.inl (Or.inl (Or.inr ⟨hRg, by omega, h2, hD⟩)))
    by_cases h3 : r < 2 * R + T; (exact Or.inl (Or.inr ⟨hRg, by omega, h3, hD⟩))
    exact Or.inr ⟨hRg, by omega, hD⟩
  have hIcc : ∀ k : ℕ, (Finset.Icc (k - D) (k + D)).card ≤ 2 * D + 1 := fun k => by rw [Nat.card_Icc]; omega
  have hS0 : S0.card ≤ 2 * D + 1 := (Finset.card_le_card fun r hr => by
    rcases Finset.mem_filter.mp hr with ⟨_, h1, hD⟩; simp only [rectLoopCoord03, if_pos h1, d1_03] at hD; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩).trans (hIcc p₀.1)
  have hS1 : S1.card ≤ 2 * D + 1 := (Finset.card_le_card_of_injOn (fun r => r - R)
    (fun r hr => by dsimp only; rcases Finset.mem_filter.mp hr with ⟨_, h1, h2, hD⟩; simp only [rectLoopCoord03, if_neg (show ¬ r < R by omega), if_pos h2, d1_03] at hD; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun r₁ h₁ r₂ h₂ hEq => by dsimp only at hEq; rcases Finset.mem_filter.mp h₁ with ⟨_, h1a, _, _⟩; rcases Finset.mem_filter.mp h₂ with ⟨_, h2a, _, _⟩; omega)).trans (hIcc p₀.2)
  have hS2 : S2.card ≤ 2 * D + 1 := (Finset.card_le_card_of_injOn (fun r => 2 * R + T - 1 - r)
    (fun r hr => by dsimp only; rcases Finset.mem_filter.mp hr with ⟨_, h1, h2, hD⟩; simp only [rectLoopCoord03, if_neg (show ¬ r < R by omega), if_neg (show ¬ r < R + T by omega), if_pos h2, d1_03] at hD; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun r₁ h₁ r₂ h₂ hEq => by dsimp only at hEq; rcases Finset.mem_filter.mp h₁ with ⟨_, _, h1b, _⟩; rcases Finset.mem_filter.mp h₂ with ⟨_, _, h2b, _⟩; omega)).trans (hIcc p₀.1)
  have hS3 : S3.card ≤ 2 * D + 1 := (Finset.card_le_card_of_injOn (fun r => 2 * R + 2 * T - 1 - r)
    (fun r hr => by dsimp only; rcases Finset.mem_filter.mp hr with ⟨hRg, h1, hD⟩; rw [Finset.mem_range] at hRg; simp only [rectLoopCoord03, if_neg (show ¬ r < R by omega), if_neg (show ¬ r < R + T by omega), if_neg (show ¬ r < 2 * R + T by omega), d1_03] at hD; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩)
    (fun r₁ h₁ r₂ h₂ hEq => by dsimp only at hEq; rcases Finset.mem_filter.mp h₁ with ⟨hR1, _, _⟩; rcases Finset.mem_filter.mp h₂ with ⟨hR2, _, _⟩; rw [Finset.mem_range] at hR1 hR2; omega)).trans (hIcc p₀.2)
  have hU1 := Finset.card_union_le (S0 ∪ S1 ∪ S2) S3; have hU2 := Finset.card_union_le (S0 ∪ S1) S2; have hU3 := Finset.card_union_le S0 S1
  exact (Finset.card_le_card hSub).trans (by omega)

end RectCrossingLocality
end
end EverythingIsALie.LatticeGauge.FradkinShenkerSUN
