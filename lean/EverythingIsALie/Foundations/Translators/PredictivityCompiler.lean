/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Foundations.Parameters.Parameter
import EverythingIsALie.Foundations.Parameters.ParameterBridge
import EverythingIsALie.Foundations.Parameters.A1SharpMassBound
import EverythingIsALie.Foundations.Parameters.ElectroweakAndFlavorParameters
import EverythingIsALie.Foundations.Parameters.CosmologyAndAxionParameters
import EverythingIsALie.Foundations.Parameters.StandardModelFullParameterCount

/-!
# Certified Model Menu with Exact Independent-Sector Composition

A certified model menu with exact independent-sector composition on `Parameter.lean` and
`ParameterBridge.lean` (not a general Lagrangian-to-observables compiler):
1. Product reindexing (`prodSector`), projection witnesses (`HasProjNhds`, `hasProjNhds_of_hasStrictFDerivAt`),
   and exact additivity laws (`paramsOn_prod_le`, `paramsOn_prod_eq`, `testedParamsOn_prod_eq`,
   `testedPredictionsOn_prod_eq`, `futurePredictionsOn_prod_eq`, `predictionsOn_prod_eq`).
2. Composable `CertifiedSector m_t m_f` where `compose` combines independent sectors with no shared dials;
   shared-parameter coupling bounds (`coupledSectorMap_predictionsOn_ge`) and Occam shrinkage
   (`compiled_occam_box_fraction_le`) are proved separately in Section 3.
3. Executable `ModelSpec` menu (`compileReport`) and soundness `compileReport_sound` over 13 hand-built
   SM, GUT, neutrino (tested `(Δm²₂₁, Δm²₃₁, sin²θ₁₂, sin²θ₂₃, sin²θ₁₃)` vs. future `(m₁, δ, α₂₁, α₃₁)`),
   inflation, and axion sectors, composed benchmarks, and unconstrained counterexamples.
-/

open MeasureTheory Set Filter Topology EverythingIsALie.Data
open scoped Matrix
namespace EverythingIsALie.Foundations.Translators
open EverythingIsALie.Foundations.Parameters
noncomputable section

/-! ## 1. Coordinate Reindexing and Projection-Neighborhood Witnesses -/

def splitObsL (a b : ℕ) : Obs (a + b) →L[ℝ] Obs a × Obs b :=
  (ContinuousLinearMap.pi fun i : Fin a => ContinuousLinearMap.proj (Fin.castAdd b i)).prod (ContinuousLinearMap.pi fun j : Fin b => ContinuousLinearMap.proj (Fin.natAdd a j))
def joinObsL (a b : ℕ) : Obs a × Obs b →L[ℝ] Obs (a + b) :=
  ContinuousLinearMap.pi fun k : Fin (a + b) => if h : k.1 < a then (ContinuousLinearMap.proj (⟨k.1, h⟩ : Fin a)).comp (ContinuousLinearMap.fst ℝ (Obs a) (Obs b))
    else (ContinuousLinearMap.proj (⟨k.1 - a, by omega⟩ : Fin b)).comp (ContinuousLinearMap.snd ℝ (Obs a) (Obs b))
theorem splitObsL_joinObsL (a b : ℕ) (p : Obs a × Obs b) : splitObsL a b (joinObsL a b p) = p := by ext i <;> simp [splitObsL, joinObsL]
theorem joinObsL_splitObsL (a b : ℕ) (y : Obs (a + b)) : joinObsL a b (splitObsL a b y) = y := by
  funext k; by_cases h : k.1 < a; · simp [joinObsL, splitObsL, h]
  · simp [joinObsL, splitObsL, h]; exact congrArg y (Fin.ext (by dsimp; omega))
def prodObs {a b : ℕ} (S₁ : Set (Obs a)) (S₂ : Set (Obs b)) : Set (Obs (a + b)) := splitObsL a b ⁻¹' (S₁ ×ˢ S₂)
theorem paramDim_prodObs_le {a b : ℕ} (S₁ : Set (Obs a)) (S₂ : Set (Obs b)) : paramDim (prodObs S₁ S₂) ≤ paramDim S₁ + paramDim S₂ := paramDim_prod_le S₁ S₂
/-- Canonical split `Obs ((t₁ + t₂) + (f₁ + f₂)) →L[ℝ] Obs (t₁ + f₁) × Obs (t₂ + f₂)` preserving tested/future blocks. -/
def splitSectorL (t₁ f₁ t₂ f₂ : ℕ) : Obs ((t₁ + t₂) + (f₁ + f₂)) →L[ℝ] Obs (t₁ + f₁) × Obs (t₂ + f₂) :=
  (ContinuousLinearMap.pi fun i : Fin (t₁ + f₁) => if h : i.1 < t₁ then ContinuousLinearMap.proj ⟨i.1, by omega⟩ else ContinuousLinearMap.proj ⟨t₁ + t₂ + (i.1 - t₁), by omega⟩).prod
  (ContinuousLinearMap.pi fun j : Fin (t₂ + f₂) => if h : j.1 < t₂ then ContinuousLinearMap.proj ⟨t₁ + j.1, by omega⟩ else ContinuousLinearMap.proj ⟨t₁ + t₂ + f₁ + (j.1 - t₂), by omega⟩)
def joinSectorL (t₁ f₁ t₂ f₂ : ℕ) : Obs (t₁ + f₁) × Obs (t₂ + f₂) →L[ℝ] Obs ((t₁ + t₂) + (f₁ + f₂)) :=
  ContinuousLinearMap.pi fun k : Fin ((t₁ + t₂) + (f₁ + f₂)) =>
    if h₁ : k.1 < t₁ then (ContinuousLinearMap.proj (⟨k.1, by omega⟩ : Fin (t₁ + f₁))).comp (ContinuousLinearMap.fst ℝ _ _)
    else if h₂ : k.1 < t₁ + t₂ then (ContinuousLinearMap.proj (⟨k.1 - t₁, by omega⟩ : Fin (t₂ + f₂))).comp (ContinuousLinearMap.snd ℝ _ _)
    else if h₃ : k.1 < t₁ + t₂ + f₁ then (ContinuousLinearMap.proj (⟨t₁ + (k.1 - (t₁ + t₂)), by omega⟩ : Fin (t₁ + f₁))).comp (ContinuousLinearMap.fst ℝ _ _)
    else (ContinuousLinearMap.proj (⟨t₂ + (k.1 - (t₁ + t₂ + f₁)), by omega⟩ : Fin (t₂ + f₂))).comp (ContinuousLinearMap.snd ℝ _ _)
theorem splitSectorL_joinSectorL (t₁ f₁ t₂ f₂ : ℕ) (p : Obs (t₁ + f₁) × Obs (t₂ + f₂)) : splitSectorL t₁ f₁ t₂ f₂ (joinSectorL t₁ f₁ t₂ f₂ p) = p := by
  ext i
  · by_cases h : i.1 < t₁; · simp [splitSectorL, joinSectorL, h]
    · have ⟨h1, h2, h3⟩ : ¬ t₁ + t₂ + (i.1 - t₁) < t₁ ∧ ¬ t₁ + t₂ + (i.1 - t₁) < t₁ + t₂ ∧ t₁ + t₂ + (i.1 - t₁) < t₁ + t₂ + f₁ := by omega
      simp [splitSectorL, joinSectorL, h, h1, h2, h3]; exact congrArg p.1 (Fin.ext (by dsimp; omega))
  · by_cases h : i.1 < t₂
    · have ⟨h1, h2⟩ : ¬ t₁ + i.1 < t₁ ∧ t₁ + i.1 < t₁ + t₂ := (by omega); simp [splitSectorL, joinSectorL, h, h1, h2]
    · have ⟨h1, h2, h3⟩ : ¬ t₁ + t₂ + f₁ + (i.1 - t₂) < t₁ ∧ ¬ t₁ + t₂ + f₁ + (i.1 - t₂) < t₁ + t₂ ∧ ¬ t₁ + t₂ + f₁ + (i.1 - t₂) < t₁ + t₂ + f₁ := by omega
      simp [splitSectorL, joinSectorL, h, h1, h2, h3]; exact congrArg p.2 (Fin.ext (by dsimp; omega))
theorem joinSectorL_splitSectorL (t₁ f₁ t₂ f₂ : ℕ) (y : Obs ((t₁ + t₂) + (f₁ + f₂))) : joinSectorL t₁ f₁ t₂ f₂ (splitSectorL t₁ f₁ t₂ f₂ y) = y := by
  funext k; by_cases h₁ : k.1 < t₁; · simp [joinSectorL, splitSectorL, h₁]
  · by_cases h₂ : k.1 < t₁ + t₂
    · simp [joinSectorL, splitSectorL, h₁, h₂, show k.1 - t₁ < t₂ by omega]; exact congrArg y (Fin.ext (by dsimp; omega))
    · by_cases h₃ : k.1 < t₁ + t₂ + f₁
      · simp [joinSectorL, splitSectorL, h₁, h₂, h₃, show ¬ t₁ + (k.1 - (t₁ + t₂)) < t₁ by omega]; exact congrArg y (Fin.ext (by dsimp; omega))
      · simp [joinSectorL, splitSectorL, h₁, h₂, h₃, show ¬ t₂ + (k.1 - (t₁ + t₂ + f₁)) < t₂ by omega]; exact congrArg y (Fin.ext (by dsimp; omega))
/-- Independent product of two split-observable sectors inside `Obs ((t₁ + t₂) + (f₁ + f₂))`. -/
def prodSector {t₁ f₁ t₂ f₂ : ℕ} (S₁ : Set (Obs (t₁ + f₁))) (S₂ : Set (Obs (t₂ + f₂))) : Set (Obs ((t₁ + t₂) + (f₁ + f₂))) := splitSectorL t₁ f₁ t₂ f₂ ⁻¹' (S₁ ×ˢ S₂)
theorem testedProj_joinSectorL (t₁ f₁ t₂ f₂ : ℕ) (p : Obs (t₁ + f₁) × Obs (t₂ + f₂)) :
    testedProj (t₁ + t₂) (f₁ + f₂) (joinSectorL t₁ f₁ t₂ f₂ p) = joinObsL t₁ t₂ (testedProj t₁ f₁ p.1, testedProj t₂ f₂ p.2) := by
  funext k; by_cases h : k.1 < t₁ <;> simp [testedProj, joinSectorL, joinObsL, h, k.isLt]
theorem testedProj_image_prodSector {t₁ f₁ t₂ f₂ : ℕ} (S₁ : Set (Obs (t₁ + f₁))) (S₂ : Set (Obs (t₂ + f₂))) :
    testedProj (t₁ + t₂) (f₁ + f₂) '' prodSector S₁ S₂ = prodObs (testedProj t₁ f₁ '' S₁) (testedProj t₂ f₂ '' S₂) := by
  ext w; constructor
  · rintro ⟨y, hy, rfl⟩
    have hEq := testedProj_joinSectorL t₁ f₁ t₂ f₂ (splitSectorL t₁ f₁ t₂ f₂ y); rw [joinSectorL_splitSectorL] at hEq
    change splitObsL t₁ t₂ (testedProj (t₁ + t₂) (f₁ + f₂) y) ∈ (testedProj t₁ f₁ '' S₁) ×ˢ (testedProj t₂ f₂ '' S₂)
    rw [hEq, splitObsL_joinObsL]; exact ⟨⟨(splitSectorL t₁ f₁ t₂ f₂ y).1, hy.1, rfl⟩, ⟨(splitSectorL t₁ f₁ t₂ f₂ y).2, hy.2, rfl⟩⟩
  · rintro ⟨⟨y₁, hy₁, hw₁⟩, ⟨y₂, hy₂, hw₂⟩⟩
    exact ⟨joinSectorL t₁ f₁ t₂ f₂ (y₁, y₂), by change splitSectorL _ _ _ _ (joinSectorL _ _ _ _ _) ∈ S₁ ×ˢ S₂; rw [splitSectorL_joinSectorL]; exact ⟨hy₁, hy₂⟩,
      by rw [testedProj_joinSectorL, hw₁, hw₂]; exact joinObsL_splitObsL t₁ t₂ w⟩
/-- `S ⊆ Obs n` admits a differentiable projection onto a neighborhood in `Obs d`. -/
def HasProjNhds {n : ℕ} (S : Set (Obs n)) (d : ℕ) : Prop := ∃ (π : Obs n → Obs d) (w : Obs d), Differentiable ℝ π ∧ π '' S ∈ 𝓝 w
theorem HasProjNhds.le_paramDim {n d : ℕ} {S : Set (Obs n)} (h : HasProjNhds S d) : d ≤ paramDim S :=
  let ⟨_, _, hπ, hw⟩ := h; (paramDim_eq_of_mem_nhds hw).symm.trans_le (paramDim_image_le S hπ)
theorem hasProjNhds_zero_of_nonempty {n : ℕ} {S : Set (Obs n)} (hS : S.Nonempty) : HasProjNhds S 0 := by
  refine ⟨fun _ i => Fin.elim0 i, fun i => Fin.elim0 i, differentiable_pi.mpr fun i => Fin.elim0 i, ?_⟩
  have hu : (fun _ : Obs n => (fun i : Fin 0 => Fin.elim0 i : Obs 0)) '' S = univ :=
    eq_univ_of_forall fun (_ : Obs 0) => let ⟨x, hx⟩ := hS; ⟨x, hx, funext fun i => Fin.elim0 i⟩
  rw [hu]; exact univ_mem
theorem hasProjNhds_of_mem_nhds {n : ℕ} {S : Set (Obs n)} {y : Obs n} (h : S ∈ 𝓝 y) : HasProjNhds S n := ⟨id, y, differentiable_id, by simpa using h⟩
theorem hasProjNhds_testedProj_of_mem_nhds {m k : ℕ} {S : Set (Obs (m + k))} {y : Obs (m + k)} (h : S ∈ 𝓝 y) : HasProjNhds (testedProj m k '' S) m := by
  let ι : Obs m → Obs (m + k) := fun w => joinObsL m k (w, futureProj m k y)
  have hS : S ∈ 𝓝 (ι (testedProj m k y)) := (show ι (testedProj m k y) = y by have hs : splitObsL m k y = (testedProj m k y, futureProj m k y) := (by ext i <;> rfl); simpa [ι, hs] using joinObsL_splitObsL m k y).symm ▸ h
  exact hasProjNhds_of_mem_nhds (y := testedProj m k y) <| Filter.mem_of_superset (((joinObsL m k).continuous.comp (continuous_id.prodMk continuous_const)).continuousAt.preimage_mem_nhds hS) fun w hw => ⟨ι w, hw, funext fun i => by simp [ι, testedProj, joinObsL, i.isLt]⟩
theorem HasProjNhds.of_testedProj {m k d : ℕ} {S : Set (Obs (m + k))} (h : HasProjNhds (testedProj m k '' S) d) : HasProjNhds S d :=
  let ⟨π, w, hπ, hw⟩ := h; ⟨π ∘ testedProj m k, w, hπ.comp (testedProj_differentiable m k), by rwa [image_comp]⟩
/-- Regular Jacobian rank lower bound yields a `HasProjNhds` witness via the inverse function theorem. -/
theorem hasProjNhds_of_hasStrictFDerivAt {n p : ℕ} {f : (Fin p → ℝ) → Obs n} {f' : (Fin p → ℝ) →L[ℝ] Obs n}
    {x : Fin p → ℝ} {U : Set (Fin p → ℝ)} (hf : HasStrictFDerivAt f f' x) (hU : U ∈ 𝓝 x) :
    HasProjNhds (f '' U) (Module.finrank ℝ (LinearMap.range (f' : (Fin p → ℝ) →ₗ[ℝ] Obs n))) := by
  set V := LinearMap.range (f' : (Fin p → ℝ) →ₗ[ℝ] Obs n); set k := Module.finrank ℝ V
  obtain ⟨g, hg⟩ := LinearMap.exists_leftInverse_of_injective V.subtype V.ker_subtype
  let e : V ≃ₗ[ℝ] (Fin k → ℝ) := (Module.finBasis ℝ V).equivFun; let π : Obs n →L[ℝ] (Fin k → ℝ) := LinearMap.toContinuousLinearMap (e.toLinearMap ∘ₗ g)
  have hsurj : LinearMap.range ((π.comp f' : (Fin p → ℝ) →L[ℝ] (Fin k → ℝ)) : (Fin p → ℝ) →ₗ[ℝ] (Fin k → ℝ)) = ⊤ := by
    rw [LinearMap.range_eq_top]; intro y; obtain ⟨z, hz⟩ := (e.symm y).2; refine ⟨z, ?_⟩
    have hgz : g (f' z) = e.symm y := by rw [show f' z = (e.symm y : Obs n) from hz]; simpa using LinearMap.congr_fun hg (e.symm y)
    simp [π, hgz]
  exact ⟨π, π (f x), π.differentiable, by rw [← image_comp]; exact (π.hasStrictFDerivAt.comp x hf).map_nhds_eq_of_surj hsurj ▸ image_mem_map hU⟩
theorem HasProjNhds.prod_obs {a b d₁ d₂ : ℕ} {S₁ : Set (Obs a)} {S₂ : Set (Obs b)} (h₁ : HasProjNhds S₁ d₁) (h₂ : HasProjNhds S₂ d₂) :
    HasProjNhds (prodObs S₁ S₂) (d₁ + d₂) := by
  rcases h₁ with ⟨π₁, w₁, hπ₁, hw₁⟩; rcases h₂ with ⟨π₂, w₂, hπ₂, hw₂⟩
  let π : Obs (a + b) → Obs (d₁ + d₂) := fun y => joinObsL d₁ d₂ (π₁ (splitObsL a b y).1, π₂ (splitObsL a b y).2)
  have hπ : Differentiable ℝ π := (joinObsL d₁ d₂).differentiable.comp <|
    (hπ₁.comp ((ContinuousLinearMap.fst ℝ _ _).comp (splitObsL a b)).differentiable).prodMk (hπ₂.comp ((ContinuousLinearMap.snd ℝ _ _).comp (splitObsL a b)).differentiable)
  have hpre : splitObsL d₁ d₂ ⁻¹' ((π₁ '' S₁) ×ˢ (π₂ '' S₂)) ∈ 𝓝 (joinObsL d₁ d₂ (w₁, w₂)) :=
    (splitObsL d₁ d₂).continuous.continuousAt.preimage_mem_nhds (by rw [splitObsL_joinObsL, nhds_prod_eq]; exact prod_mem_prod hw₁ hw₂)
  exact ⟨π, joinObsL d₁ d₂ (w₁, w₂), hπ, Filter.mem_of_superset hpre fun z ⟨⟨y₁, hy₁, hz₁⟩, ⟨y₂, hy₂, hz₂⟩⟩ =>
    ⟨joinObsL a b (y₁, y₂), by change splitObsL a b (joinObsL a b _) ∈ S₁ ×ˢ S₂; rw [splitObsL_joinObsL]; exact ⟨hy₁, hy₂⟩,
     by dsimp only [π]; rw [splitObsL_joinObsL, hz₁, hz₂]; exact joinObsL_splitObsL d₁ d₂ z⟩⟩
theorem HasProjNhds.prod_sector {t₁ f₁ t₂ f₂ d₁ d₂ : ℕ} {S₁ : Set (Obs (t₁ + f₁))} {S₂ : Set (Obs (t₂ + f₂))}
    (h₁ : HasProjNhds S₁ d₁) (h₂ : HasProjNhds S₂ d₂) : HasProjNhds (prodSector S₁ S₂) (d₁ + d₂) := by
  rcases h₁.prod_obs h₂ with ⟨π, w, hπ, hw⟩
  let Φ : Obs ((t₁ + t₂) + (f₁ + f₂)) →L[ℝ] Obs ((t₁ + f₁) + (t₂ + f₂)) := (joinObsL (t₁ + f₁) (t₂ + f₂)).comp (splitSectorL t₁ f₁ t₂ f₂)
  have himg : Φ '' prodSector S₁ S₂ = prodObs S₁ S₂ := by
    ext z; exact ⟨by rintro ⟨y, hy, rfl⟩; change splitObsL _ _ (joinObsL _ _ _) ∈ S₁ ×ˢ S₂; rw [splitObsL_joinObsL]; exact hy,
      fun hz => ⟨joinSectorL t₁ f₁ t₂ f₂ (splitObsL (t₁ + f₁) (t₂ + f₂) z),
        by change splitSectorL _ _ _ _ (joinSectorL _ _ _ _ _) ∈ S₁ ×ˢ S₂; rw [splitSectorL_joinSectorL]; exact hz,
        by dsimp only [Φ, ContinuousLinearMap.comp_apply]; rw [splitSectorL_joinSectorL, joinObsL_splitObsL]⟩⟩
  exact ⟨π ∘ Φ, w, hπ.comp Φ.differentiable, by rw [image_comp, himg]; exact hw⟩

/-! ## 2. Exact Product Laws and Composable `CertifiedSector` -/

theorem paramsOn_prod_le {t₁ f₁ t₂ f₂ : ℕ} (S₁ : Set (Obs (t₁ + f₁))) (S₂ : Set (Obs (t₂ + f₂))) :
    paramsOn id (prodSector S₁ S₂) ≤ paramsOn id S₁ + paramsOn id S₂ := by
  let Ψ : Obs ((t₁ + f₁) + (t₂ + f₂)) →L[ℝ] Obs ((t₁ + t₂) + (f₁ + f₂)) := (joinSectorL t₁ f₁ t₂ f₂).comp (splitObsL (t₁ + f₁) (t₂ + f₂))
  have hsub : prodSector S₁ S₂ ⊆ Ψ '' prodObs S₁ S₂ := fun y hy =>
    ⟨joinObsL (t₁ + f₁) (t₂ + f₂) (splitSectorL t₁ f₁ t₂ f₂ y),
      by change splitObsL _ _ (joinObsL _ _ _) ∈ S₁ ×ˢ S₂; rw [splitObsL_joinObsL]; exact hy,
      by dsimp only [Ψ, ContinuousLinearMap.comp_apply]; rw [splitObsL_joinObsL, joinSectorL_splitSectorL]⟩
  simpa [paramsOn] using (paramDim_mono hsub).trans ((paramDim_image_le _ Ψ.differentiable).trans (paramDim_prodObs_le S₁ S₂))
theorem paramsOn_prod_eq {t₁ f₁ t₂ f₂ : ℕ} {S₁ : Set (Obs (t₁ + f₁))} {S₂ : Set (Obs (t₂ + f₂))}
    (h₁ : HasProjNhds S₁ (paramsOn id S₁)) (h₂ : HasProjNhds S₂ (paramsOn id S₂)) :
    paramsOn id (prodSector S₁ S₂) = paramsOn id S₁ + paramsOn id S₂ :=
  le_antisymm (paramsOn_prod_le S₁ S₂) (by simpa [paramsOn] using (h₁.prod_sector h₂).le_paramDim)
theorem testedParamsOn_prod_eq {t₁ f₁ t₂ f₂ : ℕ} {S₁ : Set (Obs (t₁ + f₁))} {S₂ : Set (Obs (t₂ + f₂))}
    (h₁ : HasProjNhds (testedProj t₁ f₁ '' S₁) (testedParamsOn t₁ f₁ id S₁))
    (h₂ : HasProjNhds (testedProj t₂ f₂ '' S₂) (testedParamsOn t₂ f₂ id S₂)) :
    testedParamsOn (t₁ + t₂) (f₁ + f₂) id (prodSector S₁ S₂) = testedParamsOn t₁ f₁ id S₁ + testedParamsOn t₂ f₂ id S₂ := by
  have himg : (testedProj (t₁ + t₂) (f₁ + f₂) ∘ id) '' prodSector S₁ S₂ = prodObs (testedProj t₁ f₁ '' S₁) (testedProj t₂ f₂ '' S₂) := by simpa using testedProj_image_prodSector S₁ S₂
  unfold testedParamsOn paramsOn; rw [himg]; exact le_antisymm (paramDim_prodObs_le _ _) (h₁.prod_obs h₂).le_paramDim
theorem testedPredictionsOn_prod_eq {t₁ f₁ t₂ f₂ : ℕ} {S₁ : Set (Obs (t₁ + f₁))} {S₂ : Set (Obs (t₂ + f₂))}
    (h₁ : HasProjNhds (testedProj t₁ f₁ '' S₁) (testedParamsOn t₁ f₁ id S₁))
    (h₂ : HasProjNhds (testedProj t₂ f₂ '' S₂) (testedParamsOn t₂ f₂ id S₂)) :
    testedPredictionsOn (t₁ + t₂) (f₁ + f₂) id (prodSector S₁ S₂) = testedPredictionsOn t₁ f₁ id S₁ + testedPredictionsOn t₂ f₂ id S₂ := by
  have ht := testedParamsOn_prod_eq h₁ h₂; have hb₁ : testedParamsOn t₁ f₁ id S₁ ≤ t₁ := paramDim_le _; have hb₂ : testedParamsOn t₂ f₂ id S₂ ≤ t₂ := paramDim_le _
  unfold testedPredictionsOn predictionsOn testedParamsOn at *; omega
theorem futurePredictionsOn_prod_eq {t₁ f₁ t₂ f₂ : ℕ} {S₁ : Set (Obs (t₁ + f₁))} {S₂ : Set (Obs (t₂ + f₂))}
    (htot₁ : HasProjNhds S₁ (paramsOn id S₁)) (htot₂ : HasProjNhds S₂ (paramsOn id S₂))
    (htst₁ : HasProjNhds (testedProj t₁ f₁ '' S₁) (testedParamsOn t₁ f₁ id S₁)) (htst₂ : HasProjNhds (testedProj t₂ f₂ '' S₂) (testedParamsOn t₂ f₂ id S₂)) :
    futurePredictionsOn (t₁ + t₂) (f₁ + f₂) id (prodSector S₁ S₂) = futurePredictionsOn t₁ f₁ id S₁ + futurePredictionsOn t₂ f₂ id S₂ := by
  have hp := paramsOn_prod_eq htot₁ htot₂; have ht := testedParamsOn_prod_eq htst₁ htst₂
  have h1a := testedParamsOn_le_paramsOn t₁ f₁ id S₁; have h1b := paramsOn_le_testedParamsOn_add t₁ f₁ id S₁; have h1c : testedParamsOn t₁ f₁ id S₁ ≤ t₁ := paramDim_le _
  have h2a := testedParamsOn_le_paramsOn t₂ f₂ id S₂; have h2b := paramsOn_le_testedParamsOn_add t₂ f₂ id S₂; have h2c : testedParamsOn t₂ f₂ id S₂ ≤ t₂ := paramDim_le _
  unfold futurePredictionsOn testedPredictionsOn predictionsOn testedParamsOn at *; omega
theorem predictionsOn_prod_eq {t₁ f₁ t₂ f₂ : ℕ} {S₁ : Set (Obs (t₁ + f₁))} {S₂ : Set (Obs (t₂ + f₂))}
    (htot₁ : HasProjNhds S₁ (paramsOn id S₁)) (htot₂ : HasProjNhds S₂ (paramsOn id S₂)) :
    predictionsOn id (prodSector S₁ S₂) = predictionsOn id S₁ + predictionsOn id S₂ := by
  have hp := paramsOn_prod_eq htot₁ htot₂; have hb₁ : paramsOn id S₁ ≤ t₁ + f₁ := paramDim_le _; have hb₂ : paramsOn id S₂ ≤ t₂ + f₂ := paramDim_le _
  unfold predictionsOn at *; omega
/-- Output-side certified sector: an outcome set in `Obs (m_t + m_f)` with proved `paramsOn` and `testedParamsOn`. -/
structure CertifiedSector (m_t m_f : ℕ) where
  outcomeSet : Set (Obs (m_t + m_f))
  d_total : ℕ
  d_tested : ℕ
  paramDim_eq : paramsOn id outcomeSet = d_total
  testedParamDim_eq : testedParamsOn m_t m_f id outcomeSet = d_tested
  total_proj_nhds : HasProjNhds outcomeSet d_total
  tested_proj_nhds : HasProjNhds (testedProj m_t m_f '' outcomeSet) d_tested
def CertifiedSector.compose {t₁ f₁ t₂ f₂ : ℕ} (A : CertifiedSector t₁ f₁) (B : CertifiedSector t₂ f₂) : CertifiedSector (t₁ + t₂) (f₁ + f₂) where
  outcomeSet := prodSector A.outcomeSet B.outcomeSet
  d_total := A.d_total + B.d_total
  d_tested := A.d_tested + B.d_tested
  paramDim_eq := by rw [paramsOn_prod_eq (A.paramDim_eq.symm ▸ A.total_proj_nhds) (B.paramDim_eq.symm ▸ B.total_proj_nhds), A.paramDim_eq, B.paramDim_eq]
  testedParamDim_eq := by rw [testedParamsOn_prod_eq (A.testedParamDim_eq.symm ▸ A.tested_proj_nhds) (B.testedParamDim_eq.symm ▸ B.tested_proj_nhds), A.testedParamDim_eq, B.testedParamDim_eq]
  total_proj_nhds := A.total_proj_nhds.prod_sector B.total_proj_nhds
  tested_proj_nhds := by rw [testedProj_image_prodSector]; exact A.tested_proj_nhds.prod_obs B.tested_proj_nhds

/-! ## 3. Shared-Parameter Coupling Bound and Multi-Sector Occam Shrinkage -/

theorem paramsOn_shared_dials_le {α : Type*} {n₁ n₂ d₁ d₂ c : ℕ} {f : α → Obs (n₁ + n₂)} {D : Set α}
    {s : Set (Fin (d₁ + d₂ - c) → ℝ)} (g : (Fin (d₁ + d₂ - c) → ℝ) → Obs (n₁ + n₂))
    (hg : DifferentiableOn ℝ g s) (h : α → (Fin (d₁ + d₂ - c) → ℝ)) (hD : Set.MapsTo h D s) (hf : ∀ x ∈ D, f x = g (h x)) :
    paramsOn f D ≤ d₁ + d₂ - c := by
  have heq : f '' D = (g ∘ h) '' D := by ext y; exact ⟨by rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, (hf x hx).symm⟩, by rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, hf x hx⟩⟩
  simpa [paramsOn, heq] using paramsOn_le_of_factorOn g hg h hD
theorem predictionsOn_shared_dials_ge {α : Type*} {n₁ n₂ d₁ d₂ c : ℕ} (hc : c ≤ d₁ + d₂) (hd : d₁ + d₂ ≤ n₁ + n₂)
    {f : α → Obs (n₁ + n₂)} {D : Set α} {s : Set (Fin (d₁ + d₂ - c) → ℝ)} (g : (Fin (d₁ + d₂ - c) → ℝ) → Obs (n₁ + n₂))
    (hg : DifferentiableOn ℝ g s) (h : α → (Fin (d₁ + d₂ - c) → ℝ)) (hD : Set.MapsTo h D s) (hf : ∀ x ∈ D, f x = g (h x)) :
    ((n₁ + n₂) - (d₁ + d₂)) + c ≤ predictionsOn f D := by
  have := paramsOn_shared_dials_le g hg h hD hf; unfold predictionsOn; omega
def coupledSectorMap {p₁ p₂ c n₁ n₂ : ℕ} (f₁ : (Fin (p₁ + c) → ℝ) → Obs n₁) (f₂ : (Fin (p₂ + c) → ℝ) → Obs n₂)
    (z : Fin (p₁ + p₂ + c) → ℝ) : Obs (n₁ + n₂) :=
  joinObsL n₁ n₂ (f₁ (fun i => if h : i.1 < p₁ then z ⟨i.1, by omega⟩ else z ⟨p₁ + p₂ + (i.1 - p₁), by omega⟩),
    f₂ (fun j => if h : j.1 < p₂ then z ⟨p₁ + j.1, by omega⟩ else z ⟨p₁ + p₂ + (j.1 - p₂), by omega⟩))
theorem coupledSectorMap_predictionsOn_ge {p₁ p₂ c n₁ n₂ : ℕ} (hd : (p₁ + c) + (p₂ + c) ≤ n₁ + n₂)
    {f₁ : (Fin (p₁ + c) → ℝ) → Obs n₁} {f₂ : (Fin (p₂ + c) → ℝ) → Obs n₂}
    {D₁ : Set (Fin (p₁ + c) → ℝ)} {D₂ : Set (Fin (p₂ + c) → ℝ)} {D : Set (Fin (p₁ + p₂ + c) → ℝ)}
    (hf₁ : DifferentiableOn ℝ f₁ D₁) (hf₂ : DifferentiableOn ℝ f₂ D₂)
    (hD₁ : ∀ z ∈ D, (fun i : Fin (p₁ + c) => if h : i.1 < p₁ then z ⟨i.1, by omega⟩ else z ⟨p₁ + p₂ + (i.1 - p₁), by omega⟩) ∈ D₁)
    (hD₂ : ∀ z ∈ D, (fun j : Fin (p₂ + c) => if h : j.1 < p₂ then z ⟨p₁ + j.1, by omega⟩ else z ⟨p₁ + p₂ + (j.1 - p₂), by omega⟩) ∈ D₂) :
    paramsOn (coupledSectorMap f₁ f₂) D ≤ (p₁ + c) + (p₂ + c) - c ∧ ((n₁ + n₂) - ((p₁ + c) + (p₂ + c))) + c ≤ predictionsOn (coupledSectorMap f₁ f₂) D := by
  let L₁ : (Fin (p₁ + p₂ + c) → ℝ) →L[ℝ] (Fin (p₁ + c) → ℝ) := ContinuousLinearMap.pi fun i => if h : i.1 < p₁ then ContinuousLinearMap.proj ⟨i.1, by omega⟩ else ContinuousLinearMap.proj ⟨p₁ + p₂ + (i.1 - p₁), by omega⟩
  let L₂ : (Fin (p₁ + p₂ + c) → ℝ) →L[ℝ] (Fin (p₂ + c) → ℝ) := ContinuousLinearMap.pi fun j => if h : j.1 < p₂ then ContinuousLinearMap.proj ⟨p₁ + j.1, by omega⟩ else ContinuousLinearMap.proj ⟨p₁ + p₂ + (j.1 - p₂), by omega⟩
  have hL₁ : ∀ z, L₁ z = fun i : Fin (p₁ + c) => if h : i.1 < p₁ then z ⟨i.1, by omega⟩ else z ⟨p₁ + p₂ + (i.1 - p₁), by omega⟩ := fun z => funext fun i => by dsimp [L₁]; split_ifs <;> rfl
  have hL₂ : ∀ z, L₂ z = fun j : Fin (p₂ + c) => if h : j.1 < p₂ then z ⟨p₁ + j.1, by omega⟩ else z ⟨p₁ + p₂ + (j.1 - p₂), by omega⟩ := fun z => funext fun j => by dsimp [L₂]; split_ifs <;> rfl
  have hDiff : DifferentiableOn ℝ (coupledSectorMap f₁ f₂) D := by
    rw [show coupledSectorMap f₁ f₂ = fun z => joinObsL n₁ n₂ (f₁ (L₁ z), f₂ (L₂ z)) from funext fun z => by simp [coupledSectorMap, hL₁, hL₂]]
    exact (joinObsL n₁ n₂).differentiable.comp_differentiableOn ((hf₁.comp L₁.differentiableOn fun z hz => hL₁ z ▸ hD₁ z hz).prodMk (hf₂.comp L₂.differentiableOn fun z hz => hL₂ z ▸ hD₂ z hz))
  have hPar : paramsOn (coupledSectorMap f₁ f₂) D ≤ p₁ + p₂ + c := paramsOn_le_of_factorOn _ hDiff id fun _ hx => hx
  exact ⟨by omega, by unfold predictionsOn; omega⟩
def prodSectorMap {r₁ r₂ t₁ f₁ t₂ f₂ : ℕ} (g₁ : (Fin r₁ → ℝ) → Obs (t₁ + f₁)) (g₂ : (Fin r₂ → ℝ) → Obs (t₂ + f₂))
    (z : Fin (r₁ + r₂) → ℝ) : Obs ((t₁ + t₂) + (f₁ + f₂)) := joinSectorL t₁ f₁ t₂ f₂ (g₁ (splitObsL r₁ r₂ z).1, g₂ (splitObsL r₁ r₂ z).2)
theorem lipschitzOnWith_prodSectorMap {r₁ r₂ t₁ f₁ t₂ f₂ : ℕ} {x₁ : Fin r₁ → ℝ} {x₂ : Fin r₂ → ℝ} {R : ℝ} {K₁ K₂ : NNReal}
    {g₁ : (Fin r₁ → ℝ) → Obs (t₁ + f₁)} {g₂ : (Fin r₂ → ℝ) → Obs (t₂ + f₂)}
    (hg₁ : LipschitzOnWith K₁ g₁ (Metric.closedBall x₁ R)) (hg₂ : LipschitzOnWith K₂ g₂ (Metric.closedBall x₂ R)) :
    LipschitzOnWith (max K₁ K₂) (prodSectorMap g₁ g₂) (Metric.closedBall (joinObsL r₁ r₂ (x₁, x₂)) R) := by
  have hd₁ : ∀ u v : Fin (r₁ + r₂) → ℝ, dist (splitObsL r₁ r₂ u).1 (splitObsL r₁ r₂ v).1 ≤ dist u v := fun u v => (dist_pi_le_iff dist_nonneg).2 fun i => dist_le_pi_dist u v (Fin.castAdd r₂ i)
  have hd₂ : ∀ u v : Fin (r₁ + r₂) → ℝ, dist (splitObsL r₁ r₂ u).2 (splitObsL r₁ r₂ v).2 ≤ dist u v := fun u v => (dist_pi_le_iff dist_nonneg).2 fun j => dist_le_pi_dist u v (Fin.natAdd r₁ j)
  refine lipschitzOnWith_iff_dist_le_mul.2 fun u hu v hv => ?_
  have hm₁ : ∀ z ∈ Metric.closedBall (joinObsL r₁ r₂ (x₁, x₂)) R, (splitObsL r₁ r₂ z).1 ∈ Metric.closedBall x₁ R := fun z hz => by have h := hd₁ z (joinObsL r₁ r₂ (x₁, x₂)); rw [splitObsL_joinObsL] at h; exact h.trans (Metric.mem_closedBall.mp hz)
  have hm₂ : ∀ z ∈ Metric.closedBall (joinObsL r₁ r₂ (x₁, x₂)) R, (splitObsL r₁ r₂ z).2 ∈ Metric.closedBall x₂ R := fun z hz => by have h := hd₂ z (joinObsL r₁ r₂ (x₁, x₂)); rw [splitObsL_joinObsL] at h; exact h.trans (Metric.mem_closedBall.mp hz)
  have h1 := (hg₁.dist_le_mul _ (hm₁ u hu) _ (hm₁ v hv)).trans (mul_le_mul_of_nonneg_left (hd₁ u v) K₁.coe_nonneg)
  have h2 := (hg₂.dist_le_mul _ (hm₂ u hu) _ (hm₂ v hv)).trans (mul_le_mul_of_nonneg_left (hd₂ u v) K₂.coe_nonneg)
  have hK₁ : (K₁ : ℝ) ≤ ((max K₁ K₂ : NNReal) : ℝ) := by exact_mod_cast le_max_left K₁ K₂
  have hK₂ : (K₂ : ℝ) ≤ ((max K₁ K₂ : NNReal) : ℝ) := by exact_mod_cast le_max_right K₁ K₂
  refine (dist_pi_le_iff (by positivity)).2 fun k => ?_; dsimp [prodSectorMap, joinSectorL]; split_ifs
  all_goals first | exact (dist_le_pi_dist _ _ _).trans (h1.trans (mul_le_mul_of_nonneg_right hK₁ dist_nonneg)) | exact (dist_le_pi_dist _ _ _).trans (h2.trans (mul_le_mul_of_nonneg_right hK₂ dist_nonneg))
/-- **Multi-Sector Occam Volume-Shrinkage Theorem:** any `K`-Lipschitz box parametrization
of `S : CertifiedSector m_t m_f` with `P = P_tested + P_future` fills at most `C · ε^P` of `closedBall y₀ Δ`. -/
theorem compiled_occam_box_fraction_le {m_t m_f : ℕ} (S : CertifiedSector m_t m_f)
    (y₀ : Obs (m_t + m_f)) {Δ : ℝ} (hΔ : 0 < Δ) (x₀ : Fin S.d_total → ℝ) {R : ℝ} (hR : 0 < R)
    {K : NNReal} {g : (Fin S.d_total → ℝ) → Obs (m_t + m_f)} (hg : LipschitzOnWith K g (Metric.closedBall x₀ R))
    {ε : ℝ} (hε : 0 < ε) (hεR : ε ≤ R) :
    let P_t := testedPredictionsOn m_t m_f id S.outcomeSet; let P_f := futurePredictionsOn m_t m_f id S.outcomeSet
    volume (Metric.closedBall y₀ Δ ∩ Metric.thickening ε (g '' Metric.closedBall x₀ R)) / volume (Metric.closedBall y₀ Δ) ≤
      ENNReal.ofReal ((2 ^ (m_t + m_f) * (((K : ℝ) + 2) * R / Δ) ^ S.d_total / Δ ^ (P_t + P_f)) * ε ^ (P_t + P_f)) := by
  have hdle : S.d_total ≤ m_t + m_f := S.paramDim_eq ▸ by simpa [paramsOn] using paramDim_le S.outcomeSet
  have hP : m_t + m_f - S.d_total = testedPredictionsOn m_t m_f id S.outcomeSet + futurePredictionsOn m_t m_f id S.outcomeSet := by
    rw [← predictionsOn_eq_tested_add_future m_t m_f id S.outcomeSet]; unfold predictionsOn; rw [S.paramDim_eq]
  exact (occam_box_fraction_le_pow_codim (n := m_t + m_f) (r := S.d_total) hdle y₀ hΔ x₀ hR hg hε hεR).trans_eq <| congrArg ENNReal.ofReal (by rw [hP, div_pow]; ring)

/-! ## 4. Certified Output-Side Sectors for Real Physics Models -/

private lemma isOpen_and' {α : Type*} [TopologicalSpace α] {P Q : α → Prop} (hP : IsOpen {x | P x}) (hQ : IsOpen {x | Q x}) : IsOpen {x | P x ∧ Q x} := hP.inter hQ
private lemma isOpen_pos (p : ℕ) : IsOpen (D_Pos p) := by rw [show D_Pos p = ⋂ i : Fin p, {z : Obs p | 0 < z i} by ext z; simp [D_Pos]]; exact isOpen_iInter_of_finite fun i => isOpen_lt continuous_const (continuous_apply i)
private lemma nhds_pos1 : ({w : Obs 1 | 0 < w 0} : Set (Obs 1)) ∈ 𝓝 (![1] : Obs 1) := (isOpen_lt continuous_const (continuous_apply 0)).mem_nhds (by simp)
private lemma diffCoordProj {n r : ℕ} (idx : Fin r → Fin n) : Differentiable ℝ (fun y : Obs n => fun i : Fin r => y (idx i)) := differentiable_pi.mpr fun i => (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) (idx i)).differentiable
private lemma paramsOn_id_img {α : Type*} {n : ℕ} (f : α → Obs n) (D : Set α) : paramsOn id (f '' D) = paramsOn f D := by simp [paramsOn]
private lemma testedParamsOn_id_img {α : Type*} (m k : ℕ) (f : α → Obs (m + k)) (D : Set α) : testedParamsOn m k id (f '' D) = testedParamsOn m k f D := by simp only [testedParamsOn, paramsOn, Function.comp_id, Set.image_comp]
private lemma testedParamsOn_zero_id {m : ℕ} (S : Set (Obs (m + 0))) : testedParamsOn m 0 id S = paramsOn id S := by unfold testedParamsOn; rw [show testedProj m 0 = id from funext fun _ => funext fun _ => rfl]; rfl
private def certOfTestedEq {m_t m_f d : ℕ} (S : Set (Obs (m_t + m_f))) (hpar : paramsOn id S = d) (htst : testedParamsOn m_t m_f id S = d) (hnhds : HasProjNhds (testedProj m_t m_f '' S) d) : CertifiedSector m_t m_f := ⟨S, d, d, hpar, htst, hnhds.of_testedProj, hnhds⟩
private def certOfOpen {m_t m_f : ℕ} (S : Set (Obs (m_t + m_f))) {y₀ : Obs (m_t + m_f)} (hmem : S ∈ 𝓝 y₀) : CertifiedSector m_t m_f :=
  let htstN := hasProjNhds_testedProj_of_mem_nhds hmem
  ⟨S, m_t + m_f, m_t, paramDim_eq_of_mem_nhds (by simpa using hmem), le_antisymm (paramDim_le _) (by simpa [testedParamsOn, paramsOn, image_comp] using htstN.le_paramDim), hasProjNhds_of_mem_nhds hmem, htstN⟩
def sectorSMGauge : CertifiedSector 3 0 :=
  certOfOpen PDG2024MeasuredGaugeBox (y₀ := ![12793 / 100, 23129 / 100000, 847 / 100]) <|
    (isOpen_and' (isOpen_lt continuous_const (continuous_apply 0)) <| isOpen_and' (isOpen_lt (continuous_apply 0) continuous_const) <| isOpen_and' (isOpen_lt continuous_const (continuous_apply 1)) <|
      isOpen_and' (isOpen_lt (continuous_apply 1) continuous_const) <| isOpen_and' (isOpen_lt continuous_const (continuous_apply 2)) (isOpen_lt (continuous_apply 2) continuous_const)).mem_nhds (by simp; norm_num)
def sectorSMBosonic : CertifiedSector 7 1 := by
  let U : Set (Obs 5) := {z | 0 < z 0 ∧ 0 < z 1 ∧ 0 < z 2 ∧ z 2 < 1 ∧ 0 < z 3 ∧ 0 < z 4}
  have hOpenU : IsOpen U := isOpen_and' (isOpen_lt continuous_const (continuous_apply 0)) <| isOpen_and' (isOpen_lt continuous_const (continuous_apply 1)) <| isOpen_and' (isOpen_lt continuous_const (continuous_apply 2)) <| isOpen_and' (isOpen_lt (continuous_apply 2) continuous_const) <| isOpen_and' (isOpen_lt continuous_const (continuous_apply 3)) (isOpen_lt continuous_const (continuous_apply 4))
  exact certOfTestedEq (smBosonicMap '' D_SM_Bosonic) ((paramsOn_id_img _ _).trans smBosonic_exact_counts.1) ((testedParamsOn_id_img _ _ _ _).trans smBosonic_exact_counts.2.1)
    ⟨fun y i => y (![(0 : Fin 7), 1, 2, 5, 6] i), ![1, 1, 1 / 2, 1, 1], diffCoordProj _, Filter.mem_of_superset (hOpenU.mem_nhds (by simp [U]; norm_num)) fun z ⟨hz0, hz1, hz2, hz2lt, hz3, hz4⟩ => by
      have h1z2 : 0 < 1 - z 2 := sub_pos.mpr hz2lt; have hpi : 0 < 4 * Real.pi := by positivity
      let x : Fin 5 → ℝ := ![Real.sqrt (4 * Real.pi * z 0), Real.sqrt (z 1 / z 2), Real.sqrt (z 1 / (1 - z 2)), Real.sqrt (z 3), z 4 / (2 * z 3)]
      refine ⟨testedProj 7 1 (smBosonicMap x), ⟨smBosonicMap x, ⟨x, fun i => by fin_cases i <;> simp [x] <;> positivity, rfl⟩, rfl⟩, funext fun i => ?_⟩
      have hs0 := Real.sq_sqrt (show 0 ≤ 4 * Real.pi * z 0 by positivity); have hs1 := Real.sq_sqrt (show 0 ≤ z 1 / z 2 by positivity); have hs2 := Real.sq_sqrt (show 0 ≤ z 1 / (1 - z 2) by positivity); have hs3 := Real.sq_sqrt hz3.le
      fin_cases i <;> dsimp [testedProj, smBosonicMap, x] <;> first | (rw [hs0]; field_simp [hpi.ne']) | (rw [hs1, hs2]; field_simp [hz1.ne', hz2.ne', h1z2.ne']; ring) | exact hs3 | (rw [hs3]; field_simp [hz3.ne'])⟩
def sectorSMYukawa : CertifiedSector 14 5 :=
  certOfTestedEq (smYukawaMap 9 '' D_Pos 10) ((paramsOn_id_img _ _).trans smYukawaChargedFermions_exact_counts.1) ((testedParamsOn_id_img _ _ _ _).trans smYukawaChargedFermions_exact_counts.2.1)
    ⟨fun y i => y ⟨i.1, by omega⟩, fun _ => 1, diffCoordProj _, Filter.mem_of_superset ((isOpen_pos 10).mem_nhds fun _ => zero_lt_one) fun z hz => by
      let x : Fin 10 → ℝ := fun i => if i = 0 then Real.sqrt (z 0) else Real.sqrt (2 * z i / z 0)
      refine ⟨testedProj 14 5 (smYukawaMap 9 x), ⟨smYukawaMap 9 x, ⟨x, fun i => by dsimp [x]; split_ifs; exact Real.sqrt_pos.mpr (hz 0); exact Real.sqrt_pos.mpr (div_pos (by linarith [hz i]) (hz 0)), rfl⟩, rfl⟩, funext fun i => ?_⟩
      by_cases hi : i = 0; · subst hi; simp [testedProj, smYukawaMap, x, Real.sq_sqrt (hz 0).le]
      · have hz0 := hz 0; have hne : i.1 ≠ 0 := fun h => hi (Fin.ext h)
        change (if h0 : i.1 = 0 then x 0 ^ 2 else if h1 : i.1 < 10 then x ⟨i.1, h1⟩ ^ 2 * x 0 ^ 2 / 2 else x ⟨i.1 - 9, by omega⟩ ^ 2) = z i
        rw [dif_neg hne, dif_pos i.isLt]; change x i ^ 2 * x 0 ^ 2 / 2 = z i; simp only [x, hi, ↓reduceIte, Real.sq_sqrt (show 0 ≤ 2 * z i / z 0 by have := hz i; positivity), Real.sq_sqrt hz0.le]; field_simp [hz0.ne']⟩
def sectorSU5Gauge : CertifiedSector 3 0 := by
  let π : Obs 3 → Obs 2 := fun y i => y (![(0 : Fin 3), 2] i); let inv : Obs 2 → Fin 2 → ℝ := fun z => ![(21 / 67 : ℝ) * z 0 + (11 / 67 : ℝ) * z 1, (3 / 67 : ℝ) * z 0 - (8 / 67 : ℝ) * z 1]
  have hinvC : Continuous inv := continuous_pi fun i => by fin_cases i <;> dsimp [inv] <;> fun_prop
  have hOpenD : IsOpen D_SU5 := isOpen_and' (isOpen_lt continuous_const ((continuous_apply 0).add (continuous_const.mul (continuous_apply 1)))) <| isOpen_and' (isOpen_lt continuous_const ((continuous_apply 0).sub (continuous_const.mul (continuous_apply 1)))) (isOpen_lt continuous_const ((continuous_apply 0).sub (continuous_const.mul (continuous_apply 1))))
  have hpar := (paramsOn_id_img su5MeasuredMap D_SU5).trans su5_measured_exact_params_volume_and_falsification.1
  exact certOfTestedEq (su5MeasuredMap '' D_SU5) hpar (by rw [testedParamsOn_zero_id, hpar])
    ⟨π, π (su5MeasuredMap ![25, 2]), diffCoordProj _, Filter.mem_of_superset ((hOpenD.preimage hinvC).mem_nhds (by
      have hEq : inv (π (su5MeasuredMap ![25, 2])) = ![25, 2] := funext fun i => by fin_cases i <;> simp [inv, π, su5MeasuredMap] <;> norm_num
      change inv (π (su5MeasuredMap ![25, 2])) ∈ D_SU5; rw [hEq]; simp [D_SU5]; norm_num))
      fun z hz => ⟨testedProj 3 0 (su5MeasuredMap (inv z)), ⟨su5MeasuredMap (inv z), ⟨inv z, hz, rfl⟩, rfl⟩, funext fun i => by fin_cases i <;> simp [π, testedProj, su5MeasuredMap, inv] <;> ring⟩⟩
private def certYuk3First3 (f : (Fin 3 → ℝ) → Obs (6 + 0)) (hpar : paramsOn f D_Yuk3 = 3) (hfirst : ∀ x : Fin 3 → ℝ, (fun i : Fin 3 => f x (![(0 : Fin 6), 1, 2] i)) = x) : CertifiedSector 6 0 := by
  have hEq : D_Yuk3 = D_Pos 3 := by ext x; simp [D_Yuk3, D_Pos, Fin.forall_fin_succ]
  have hpar' := (paramsOn_id_img f D_Yuk3).trans hpar
  exact certOfTestedEq (f '' D_Yuk3) hpar' (by rw [testedParamsOn_zero_id, hpar']) ⟨fun y i => y (![(0 : Fin 6), 1, 2] i), fun _ => 1, diffCoordProj _, Filter.mem_of_superset ((isOpen_pos 3).mem_nhds fun _ => zero_lt_one) fun z hz => ⟨testedProj 6 0 (f z), ⟨f z, ⟨z, hEq ▸ hz, rfl⟩, rfl⟩, hfirst z⟩⟩
def sectorSU5MinYukawa : CertifiedSector 6 0 := certYuk3First3 su5MinimalMassMap su5_minimal_mass_unification_falsified.1 fun _ => funext fun i => by fin_cases i <;> rfl
def sectorGeorgiJarlskog : CertifiedSector 6 0 := certYuk3First3 su5GeorgiJarlskogMassMap su5_georgi_jarlskog_tree_level_tension.1 fun _ => funext fun i => by fin_cases i <;> rfl

/-- Smooth physical neutrino observable map `(m₁, m₂, m₃, θ₁₂, θ₂₃, θ₁₃, δ, α₂₁, α₃₁) ↦`
`(Δm²₂₁, Δm²₃₁, sin²θ₁₂, sin²θ₂₃, sin²θ₁₃ | m₁, δ, α₂₁, α₃₁)`. -/
def nuOscPhysMap (y : Obs 9) : Obs (5 + 4) := ![y 1 ^ 2 - y 0 ^ 2, y 2 ^ 2 - y 0 ^ 2, Real.sin (y 3) ^ 2, Real.sin (y 4) ^ 2, Real.sin (y 5) ^ 2, y 0, y 6, y 7, y 8]
def nuOscPhysInv (z : Obs (5 + 4)) : Obs 9 := ![z 5, Real.sqrt (z 5 ^ 2 + z 0), Real.sqrt (z 5 ^ 2 + z 1), Real.arcsin (Real.sqrt (z 2)), Real.arcsin (Real.sqrt (z 3)), Real.arcsin (Real.sqrt (z 4)), z 6, z 7, z 8]
def A1OscObsLocus : Set (Obs (5 + 4)) := nuOscPhysMap '' A1PhysicalLocus
def UnconstrainedMajoranaOscLocus : Set (Obs (5 + 4)) := nuOscPhysMap '' A1PhysRegion
private lemma nuOscPhysMap_differentiable : Differentiable ℝ nuOscPhysMap := differentiable_pi.mpr fun i => by fin_cases i <;> dsimp [nuOscPhysMap] <;> fun_prop
private lemma nuOscPhysInv_continuous : Continuous nuOscPhysInv := continuous_pi fun i => by fin_cases i <;> dsimp [nuOscPhysInv] <;> fun_prop
private lemma sin_ioo_aux {θ : ℝ} (h1 : 0 < θ) (h2 : θ < Real.pi / 2) :
    0 < Real.sin θ ∧ 0 < Real.cos θ ∧ Real.sin θ ^ 2 < 1 ∧ Real.arcsin (Real.sqrt (Real.sin θ ^ 2)) = θ := by
  have hs := Real.sin_pos_of_pos_of_lt_pi h1 (by linarith [Real.pi_pos]); have hc := Real.cos_pos_of_mem_Ioo ⟨by linarith, h2⟩
  exact ⟨hs, hc, by nlinarith [Real.cos_sq_add_sin_sq θ], by rw [Real.sqrt_sq hs.le, Real.arcsin_sin (by linarith) h2.le]⟩
private lemma sqrt_arcsin_aux {s : ℝ} (h1 : 0 < s) (h2 : s < 1) :
    Real.sin (Real.arcsin (Real.sqrt s)) = Real.sqrt s ∧ Real.cos (Real.arcsin (Real.sqrt s)) = Real.sqrt (1 - s) ∧
    Real.sin (Real.arcsin (Real.sqrt s)) ^ 2 = s ∧ Real.cos (Real.arcsin (Real.sqrt s)) ^ 2 = 1 - s := by
  have h1' := Real.sin_arcsin (by linarith [Real.sqrt_nonneg s]) (Real.sqrt_le_one.mpr h2.le); have h2' : Real.cos (Real.arcsin (Real.sqrt s)) = Real.sqrt (1 - s) := by rw [Real.cos_arcsin, Real.sq_sqrt h1.le]
  exact ⟨h1', h2', by rw [h1', Real.sq_sqrt h1.le], by rw [h2', Real.sq_sqrt (sub_pos.mpr h2).le]⟩
private def a1OscA (z : Obs 5) : ℝ := (1 - z 4) ^ 2 * (1 - z 3)
private def a1OscB (z : Obs 5) : ℝ := z 4 * (z 3 + (1 - z 3) * z 4)
private def a1OscM1Sq (z : Obs 5) : ℝ := (z 1 * a1OscB z - z 0 * z 2 * a1OscA z) / (a1OscA z - a1OscB z)
private def a1OscD (z : Obs 5) : ℝ := 2 * Real.sqrt (z 2) * Real.sqrt (1 - z 2) * Real.sqrt (z 3) * Real.sqrt (1 - z 3) * Real.sqrt (z 4)
private def a1OscCosD (z : Obs 5) : ℝ := (z 2 * z 3 + (1 - z 2) * (1 - z 3) * z 4 - a1OscM1Sq z * (1 - z 2) * a1OscA z / ((a1OscM1Sq z + z 1) * z 4)) / a1OscD z
private def a1OscToFree (z : Obs 5) : Obs 5 := ![Real.sqrt (a1OscM1Sq z), Real.arcsin (Real.sqrt (z 2)), Real.arcsin (Real.sqrt (z 3)), Real.arcsin (Real.sqrt (z 4)), -Real.arccos (a1OscCosD z)]
private lemma a1_solve_zero_and_ev : (∀ w : Obs 5, a1Solve w ∈ A1PhysRegion → a1MEE (a1Solve w) = 0 ∧ a1MEMu (a1Solve w) = 0) ∧ ∀ᶠ w in 𝓝 a1DR2FreeWitness, a1Solve w ∈ A1PhysRegion := by
  have hReg0 : a1Solve a1DR2FreeWitness ∈ A1PhysRegion := a1_desi_dr2_surviving_witness_and_window_cut.1.1
  have hden : ∀ w : Obs 5, a1Solve w ∈ A1PhysRegion → pmnsU2 (w 1) (w 3) ≠ 0 ∧ pmnsU3 (w 3) (w 4) ≠ 0 ∧ pmnsU2 (w 1) (w 3) * pmnsV3 (w 2) (w 3) - pmnsU3 (w 3) (w 4) * pmnsV2 (w 1) (w 2) (w 3) (w 4) ≠ 0 :=
    fun w hw => ⟨fun h => norm_pos_iff.mp hw.2.1 (by simp [a1Z2, h]), fun h => norm_pos_iff.mp hw.2.2.1 (by simp [a1Z3, h]), fun h => norm_pos_iff.mp hw.2.1 (by simp [a1Z2, h])⟩
  have hcis_id : ∀ z : ℂ, (‖z‖ : ℂ) * cis z.arg = z := fun z => by
    by_cases hz : z = 0; · simp [hz]
    · apply Complex.ext <;> simp [cis, Complex.cos_arg hz, Complex.sin_arg z, mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hz)]
  refine ⟨fun w hw => by
    have ⟨hu2, hu3, hdet⟩ := hden w hw; set u1 := pmnsU1 (w 1) (w 3); set u2 := pmnsU2 (w 1) (w 3); set u3 := pmnsU3 (w 3) (w 4)
    set v1 := pmnsV1 (w 1) (w 2) (w 3) (w 4); set v2 := pmnsV2 (w 1) (w 2) (w 3) (w 4); set v3 := pmnsV3 (w 2) (w 3); set D := u2 * v3 - u3 * v2
    exact ⟨by change u1 ^ 2 * (w 0 : ℂ) + u2 ^ 2 * ((‖a1Z2 w‖ : ℂ) * cis (a1Z2 w).arg) + u3 ^ 2 * ((‖a1Z3 w‖ : ℂ) * cis (a1Z3 w).arg) = 0; rw [hcis_id, hcis_id]; change u1 ^ 2 * (w 0 : ℂ) + u2 ^ 2 * ((w 0 : ℂ) * u1 * (u3 * v1 - u1 * v3) / (u2 * D)) + u3 ^ 2 * ((w 0 : ℂ) * u1 * (u1 * v2 - u2 * v1) / (u3 * D)) = 0; field_simp [hu2, hu3, hdet]; simp only [D]; ring,
           by change u1 * v1 * (w 0 : ℂ) + u2 * v2 * ((‖a1Z2 w‖ : ℂ) * cis (a1Z2 w).arg) + u3 * v3 * ((‖a1Z3 w‖ : ℂ) * cis (a1Z3 w).arg) = 0; rw [hcis_id, hcis_id]; change u1 * v1 * (w 0 : ℂ) + u2 * v2 * ((w 0 : ℂ) * u1 * (u3 * v1 - u1 * v3) / (u2 * D)) + u3 * v3 * ((w 0 : ℂ) * u1 * (u1 * v2 - u2 * v1) / (u3 * D)) = 0; field_simp [hu2, hu3, hdet]; simp only [D]; ring⟩, ?_⟩
  have ⟨hu2, hu3, hdet⟩ := hden a1DR2FreeWitness hReg0
  have hcu1 : Continuous (fun w : Obs 5 => pmnsU1 (w 1) (w 3)) := by unfold pmnsU1; fun_prop
  have hcu2 : Continuous (fun w : Obs 5 => pmnsU2 (w 1) (w 3)) := by unfold pmnsU2; fun_prop
  have hcu3 : Continuous (fun w : Obs 5 => pmnsU3 (w 3) (w 4)) := by unfold pmnsU3 cis; fun_prop
  have hcv1 : Continuous (fun w : Obs 5 => pmnsV1 (w 1) (w 2) (w 3) (w 4)) := by unfold pmnsV1 cis; fun_prop
  have hcv2 : Continuous (fun w : Obs 5 => pmnsV2 (w 1) (w 2) (w 3) (w 4)) := by unfold pmnsV2 cis; fun_prop
  have hcv3 : Continuous (fun w : Obs 5 => pmnsV3 (w 2) (w 3)) := by unfold pmnsV3; fun_prop
  have hz2c : ContinuousAt (fun w => ‖a1Z2 w‖) a1DR2FreeWitness := continuous_norm.continuousAt.comp <| (((Complex.continuous_ofReal.comp (continuous_apply 0)).mul hcu1).mul ((hcu3.mul hcv1).sub (hcu1.mul hcv3))).continuousAt.div (hcu2.mul ((hcu2.mul hcv3).sub (hcu3.mul hcv2))).continuousAt (mul_ne_zero hu2 hdet)
  have hz3c : ContinuousAt (fun w => ‖a1Z3 w‖) a1DR2FreeWitness := continuous_norm.continuousAt.comp <| (((Complex.continuous_ofReal.comp (continuous_apply 0)).mul hcu1).mul ((hcu1.mul hcv2).sub (hcu2.mul hcv1))).continuousAt.div (hcu3.mul ((hcu2.mul hcv3).sub (hcu3.mul hcv2))).continuousAt (mul_ne_zero hu3 hdet)
  have hA : ContinuousAt (fun w : Obs 5 => ![w 0, ‖a1Z2 w‖, ‖a1Z3 w‖, w 1, w 2, w 3, w 4, 0, 0]) a1DR2FreeWitness := continuousAt_pi.mpr fun i => by fin_cases i <;> first | exact (continuous_apply _).continuousAt | exact hz2c | exact hz3c | exact continuousAt_const
  exact (hA.eventually (isOpen_a1PhysRegion.mem_nhds (by simpa [A1PhysRegion, a1Solve] using hReg0))).mono fun w hw => by simpa [A1PhysRegion, a1Solve] using hw
private lemma a1_osc_tested_mem_nhds_of (y₀ : Obs 9) (hReg0 : y₀ ∈ A1PhysRegion) (hMEE0 : a1MEE y₀ = 0) (hMEMu0 : a1MEMu y₀ = 0)
    (h4u : Real.sin (y₀ 4) ^ 2 ≤ 585 / 1000) (h5u : Real.sin (y₀ 5) ^ 2 ≤ 241 / 10000) (hcd0_in : -1 < Real.cos (y₀ 6) ∧ Real.cos (y₀ 6) < 1)
    (hy6 : -Real.arccos (Real.cos (y₀ 6)) = y₀ 6) (hzero : ∀ w : Obs 5, a1Solve w ∈ A1PhysRegion → a1MEE (a1Solve w) = 0 ∧ a1MEMu (a1Solve w) = 0)
    (hSolveEv : ∀ᶠ w in 𝓝 (a1Proj5 y₀), a1Solve w ∈ A1PhysRegion) : testedProj 5 4 '' A1OscObsLocus ∈ 𝓝 (testedProj 5 4 (nuOscPhysMap y₀)) := by
  set z₀ := testedProj 5 4 (nuOscPhysMap y₀); have h12 := sin_ioo_aux hReg0.2.2.2.1 hReg0.2.2.2.2.1; have h23 := sin_ioo_aux hReg0.2.2.2.2.2.1 hReg0.2.2.2.2.2.2.1; have h13 := sin_ioo_aux hReg0.2.2.2.2.2.2.2.1 hReg0.2.2.2.2.2.2.2.2.1
  have hz0 : z₀ 0 = y₀ 1 ^ 2 - y₀ 0 ^ 2 ∧ z₀ 1 = y₀ 2 ^ 2 - y₀ 0 ^ 2 ∧ z₀ 2 = Real.sin (y₀ 3) ^ 2 ∧ z₀ 3 = Real.sin (y₀ 4) ^ 2 ∧ z₀ 4 = Real.sin (y₀ 5) ^ 2 := ⟨rfl, rfl, rfl, rfl, rfl⟩
  have hc12sq : 1 - z₀ 2 = Real.cos (y₀ 3) ^ 2 := by rw [hz0.2.2.1]; linarith [Real.cos_sq_add_sin_sq (y₀ 3)]
  have hc23sq : 1 - z₀ 3 = Real.cos (y₀ 4) ^ 2 := by rw [hz0.2.2.2.1]; linarith [Real.cos_sq_add_sin_sq (y₀ 4)]
  have hc13sq : 1 - z₀ 4 = Real.cos (y₀ 5) ^ 2 := by rw [hz0.2.2.2.2]; linarith [Real.cos_sq_add_sin_sq (y₀ 5)]
  have hA0 : a1OscA z₀ = Real.cos (y₀ 5) ^ 4 * Real.cos (y₀ 4) ^ 2 := by unfold a1OscA; rw [hc13sq, hc23sq]; ring
  have hB0 : a1OscB z₀ = Real.sin (y₀ 5) ^ 2 * (Real.sin (y₀ 4) ^ 2 + Real.cos (y₀ 4) ^ 2 * Real.sin (y₀ 5) ^ 2) := by unfold a1OscB; rw [hc23sq, hz0.2.2.2.1, hz0.2.2.2.2]
  have hAB0 : 0 < a1OscA z₀ - a1OscB z₀ := by
    have h4u' : z₀ 3 ≤ 585 / 1000 := h4u; have h5u' : z₀ 4 ≤ 241 / 10000 := h5u; have h4l : 0 ≤ z₀ 3 := hz0.2.2.2.1 ▸ sq_nonneg _; have h5l : 0 ≤ z₀ 4 := hz0.2.2.2.2 ▸ sq_nonneg _
    have hA_lo : (97 / 100 : ℝ) ^ 2 * (4 / 10) ≤ a1OscA z₀ := mul_le_mul (pow_le_pow_left₀ (by norm_num) (by linarith) 2) (by linarith) (by norm_num) (sq_nonneg _)
    have h1 : z₀ 3 + (1 - z₀ 3) * z₀ 4 ≤ 1 := by linarith [mul_le_of_le_one_right (show 0 ≤ 1 - z₀ 3 by linarith) (show z₀ 4 ≤ 1 by linarith)]
    have hB_hi : a1OscB z₀ ≤ 241 / 10000 := (mul_le_mul_of_nonneg_left h1 h5l).trans (by linarith)
    linarith
  have hm1sq0 : a1OscM1Sq z₀ = y₀ 0 ^ 2 := by unfold a1OscM1Sq; rw [div_eq_iff hAB0.ne', hA0, hB0, hz0.1, hz0.2.1, hz0.2.2.1]; linear_combination -(a1_exact_m1_sq_identity hMEE0 hMEMu0)
  have hm3sq0 : a1OscM1Sq z₀ + z₀ 1 = y₀ 2 ^ 2 := by rw [hm1sq0, hz0.2.1]; ring
  have hD0 : a1OscD z₀ = 2 * Real.sin (y₀ 3) * Real.cos (y₀ 3) * Real.sin (y₀ 4) * Real.cos (y₀ 4) * Real.sin (y₀ 5) := by unfold a1OscD; rw [hc12sq, hc23sq, hz0.2.2.1, hz0.2.2.2.1, hz0.2.2.2.2, Real.sqrt_sq h12.1.le, Real.sqrt_sq h12.2.1.le, Real.sqrt_sq h23.1.le, Real.sqrt_sq h23.2.1.le, Real.sqrt_sq h13.1.le]
  have hD0pos : 0 < a1OscD z₀ := by rw [hD0]; have := h12.1; have := h12.2.1; have := h23.1; have := h23.2.1; have := h13.1; positivity
  have hcd0 : a1OscCosD z₀ = Real.cos (y₀ 6) := by
    have hm3p := hReg0.2.2.1; have hs13p := h13.1; unfold a1OscCosD; rw [div_eq_iff hD0pos.ne', hD0, hm3sq0, hm1sq0, hA0, hc12sq, hc23sq, hz0.2.2.1, hz0.2.2.2.1, hz0.2.2.2.2]
    have hden' : y₀ 2 ^ 2 * Real.sin (y₀ 5) ^ 2 ≠ 0 := by positivity
    field_simp [hden']; linear_combination -(a1_eq1_normSq hMEE0 hMEMu0)
  have hOscAt : a1OscToFree z₀ = a1Proj5 y₀ := funext fun i => by fin_cases i <;> dsimp [a1OscToFree, a1Proj5] <;> first | (rw [hm1sq0, Real.sqrt_sq hReg0.1.le]) | exact h12.2.2.2 | exact h23.2.2.2 | exact h13.2.2.2 | (rw [hcd0, hy6])
  have hc : ∀ i : Fin 5, Continuous (fun z : Obs 5 => z i) := continuous_apply
  have hAc : Continuous a1OscA := by unfold a1OscA; fun_prop
  have hBc : Continuous a1OscB := by unfold a1OscB; fun_prop
  have hDc : Continuous a1OscD := by unfold a1OscD; fun_prop
  have hm1c : ContinuousAt a1OscM1Sq z₀ := (((hc 1).mul hBc).sub (((hc 0).mul (hc 2)).mul hAc)).continuousAt.div (hAc.sub hBc).continuousAt hAB0.ne'
  have hcdc : ContinuousAt a1OscCosD z₀ := by
    unfold a1OscCosD
    exact ((((hc 2).mul (hc 3)).add ((((continuous_const (y := (1 : ℝ))).sub (hc 2)).mul ((continuous_const (y := (1 : ℝ))).sub (hc 3))).mul (hc 4))).continuousAt.sub
      (((hm1c.mul ((continuous_const (y := (1 : ℝ))).sub (hc 2)).continuousAt).mul hAc.continuousAt).div ((hm1c.add (hc 1).continuousAt).mul (hc 4).continuousAt)
        (by change (a1OscM1Sq z₀ + z₀ 1) * z₀ 4 ≠ 0; rw [hm3sq0, hz0.2.2.2.2]; have := hReg0.2.2.1; have := h13.1; positivity))).div hDc.continuousAt hD0pos.ne'
  have hOscCont : ContinuousAt a1OscToFree z₀ := continuousAt_pi.mpr fun i => by
    fin_cases i <;> dsimp [a1OscToFree] <;> first | exact Real.continuous_sqrt.continuousAt.comp hm1c | exact (Real.continuous_arccos.continuousAt.comp hcdc).neg | exact (Real.continuous_arcsin.comp (Real.continuous_sqrt.comp (hc _))).continuousAt
  have hEv : ∀ᶠ z in 𝓝 z₀, (0 < z 2 ∧ z 2 < 1) ∧ (0 < z 3 ∧ z 3 < 1) ∧ (0 < z 4 ∧ z 4 < 1) ∧ 0 < a1OscA z - a1OscB z ∧ 0 < a1OscM1Sq z ∧ 0 < a1OscM1Sq z + z 1 ∧ (-1 < a1OscCosD z ∧ a1OscCosD z < 1) ∧ a1Solve (a1OscToFree z) ∈ A1PhysRegion :=
    (((hc 2).continuousAt.eventually (Ioo_mem_nhds (by change 0 < z₀ 2; rw [hz0.2.2.1]; exact sq_pos_of_pos h12.1) h12.2.2.1)).and <|
     ((hc 3).continuousAt.eventually (Ioo_mem_nhds (by change 0 < z₀ 3; rw [hz0.2.2.2.1]; exact sq_pos_of_pos h23.1) h23.2.2.1)).and <|
     ((hc 4).continuousAt.eventually (Ioo_mem_nhds (by change 0 < z₀ 4; rw [hz0.2.2.2.2]; exact sq_pos_of_pos h13.1) h13.2.2.1)).and <|
     ((hAc.sub hBc).continuousAt.eventually (Ioi_mem_nhds hAB0)).and <| (hm1c.eventually (Ioi_mem_nhds (by rw [hm1sq0]; exact sq_pos_of_pos hReg0.1))).and <|
     ((hm1c.add (hc 1).continuousAt).eventually (Ioi_mem_nhds (by change 0 < a1OscM1Sq z₀ + z₀ 1; rw [hm3sq0]; exact sq_pos_of_pos hReg0.2.2.1))).and <|
     (hcdc.eventually (Ioo_mem_nhds (hcd0.symm ▸ hcd0_in.1) (hcd0.symm ▸ hcd0_in.2))).and <| hOscCont.eventually (hOscAt.symm ▸ hSolveEv))
  exact hEv.mono fun z ⟨⟨hz2l, hz2u⟩, ⟨hz3l, hz3u⟩, ⟨hz4l, hz4u⟩, hAB, hm1, hm3, hcd, hReg⟩ => by
    set y := a1Solve (a1OscToFree z); have hEE : a1MEE y = 0 := (hzero _ hReg).1; have hEMu : a1MEMu y = 0 := (hzero _ hReg).2
    have hs12 : Real.sin (y 3) = Real.sqrt (z 2) ∧ Real.cos (y 3) = Real.sqrt (1 - z 2) ∧ Real.sin (y 3) ^ 2 = z 2 ∧ Real.cos (y 3) ^ 2 = 1 - z 2 := sqrt_arcsin_aux hz2l hz2u
    have hs23 : Real.sin (y 4) = Real.sqrt (z 3) ∧ Real.cos (y 4) = Real.sqrt (1 - z 3) ∧ Real.sin (y 4) ^ 2 = z 3 ∧ Real.cos (y 4) ^ 2 = 1 - z 3 := sqrt_arcsin_aux hz3l hz3u
    have hs13 : Real.sin (y 5) = Real.sqrt (z 4) ∧ Real.cos (y 5) = Real.sqrt (1 - z 4) ∧ Real.sin (y 5) ^ 2 = z 4 ∧ Real.cos (y 5) ^ 2 = 1 - z 4 := sqrt_arcsin_aux hz4l hz4u
    have h1z2 : 0 < 1 - z 2 := sub_pos.mpr hz2u; have h1z3 : 0 < 1 - z 3 := sub_pos.mpr hz3u; have h1z4 : 0 < 1 - z 4 := sub_pos.mpr hz4u
    have hApos : 0 < a1OscA z := by unfold a1OscA; positivity
    have hDpos : 0 < a1OscD z := by unfold a1OscD; positivity
    have hy0sq : y 0 ^ 2 = a1OscM1Sq z := Real.sq_sqrt hm1.le; have hcos6 : Real.cos (y 6) = a1OscCosD z := by change Real.cos (-Real.arccos (a1OscCosD z)) = _; rw [Real.cos_neg, Real.cos_arccos hcd.1.le hcd.2.le]
    have hAeq : Real.cos (y 5) ^ 4 * Real.cos (y 4) ^ 2 = a1OscA z := by rw [show Real.cos (y 5) ^ 4 = (Real.cos (y 5) ^ 2) ^ 2 by ring, hs13.2.2.2, hs23.2.2.2]; rfl
    have hBeq : Real.sin (y 5) ^ 2 * (Real.sin (y 4) ^ 2 + Real.cos (y 4) ^ 2 * Real.sin (y 5) ^ 2) = a1OscB z := by rw [hs13.2.2.1, hs23.2.2.1, hs23.2.2.2]; rfl
    have hdm31 : y 2 ^ 2 - y 0 ^ 2 = z 1 := by
      have heq1 := a1_eq1_normSq hEE hEMu; have hnum : 0 < a1OscM1Sq z * (1 - z 2) * a1OscA z := by positivity
      have hterm : 2 * Real.sin (y 3) * Real.cos (y 3) * Real.sin (y 4) * Real.cos (y 4) * Real.sin (y 5) * Real.cos (y 6) = z 2 * z 3 + (1 - z 2) * (1 - z 3) * z 4 - a1OscM1Sq z * (1 - z 2) * a1OscA z / ((a1OscM1Sq z + z 1) * z 4) := by rw [hcos6, hs12.1, hs12.2.1, hs23.1, hs23.2.1, hs13.1]; exact mul_div_cancel₀ _ hDpos.ne'
      have h1 : y 0 ^ 2 * (Real.cos (y 3) ^ 2 * Real.cos (y 5) ^ 4 * Real.cos (y 4) ^ 2) = a1OscM1Sq z * (1 - z 2) * a1OscA z := by rw [hy0sq, hs12.2.2.2, ← hAeq]; ring
      have h2 : y 2 ^ 2 * Real.sin (y 5) ^ 2 * (Real.sin (y 3) ^ 2 * Real.sin (y 4) ^ 2 + Real.cos (y 3) ^ 2 * Real.cos (y 4) ^ 2 * Real.sin (y 5) ^ 2 - 2 * Real.sin (y 3) * Real.cos (y 3) * Real.sin (y 4) * Real.cos (y 4) * Real.sin (y 5) * Real.cos (y 6)) = (a1OscM1Sq z * (1 - z 2) * a1OscA z * y 2 ^ 2) / (a1OscM1Sq z + z 1) := by rw [hs12.2.2.1, hs12.2.2.2, hs23.2.2.1, hs23.2.2.2, hs13.2.2.1, hterm]; field_simp [hm3.ne', hz4l.ne']; ring
      have hmid : a1OscM1Sq z * (1 - z 2) * a1OscA z * (a1OscM1Sq z + z 1) = a1OscM1Sq z * (1 - z 2) * a1OscA z * y 2 ^ 2 := (eq_div_iff hm3.ne').mp (by linarith)
      have := mul_left_cancel₀ hnum.ne' hmid; linarith
    have hdm21 : y 1 ^ 2 - y 0 ^ 2 = z 0 := by
      have hid := a1_exact_m1_sq_identity hEE hEMu; rw [hAeq, hBeq, hdm31, hs12.2.2.1] at hid
      have hlhs : a1OscM1Sq z * (a1OscA z - a1OscB z) = z 1 * a1OscB z - z 0 * z 2 * a1OscA z := div_mul_cancel₀ _ hAB.ne'
      exact mul_right_cancel₀ (mul_pos hz2l hApos).ne' (by linear_combination hid - hlhs - (y 1 ^ 2 - y 0 ^ 2) * z 2 * hAeq - (a1OscA z - a1OscB z) * hy0sq)
    exact ⟨nuOscPhysMap y, ⟨y, ⟨hReg, funext fun i => by fin_cases i <;> simp [a1ConstraintMap, hEE, hEMu]⟩, rfl⟩,
      funext fun i => by fin_cases i <;> dsimp [testedProj, nuOscPhysMap] <;> first | exact hdm21 | exact hdm31 | exact hs12.2.2.1 | exact hs23.2.2.1 | exact hs13.2.2.1⟩
private lemma a1_osc_tested_mem_nhds : testedProj 5 4 '' A1OscObsLocus ∈ 𝓝 (testedProj 5 4 (nuOscPhysMap a1DR2PhysWitness)) := by
  have ⟨hzero, hSolveEv⟩ := a1_solve_zero_and_ev; have hReg0 := a1_desi_dr2_surviving_witness_and_window_cut.1.1; have ⟨hMEE0, hMEMu0⟩ := hzero _ hReg0
  have hcos6 : Real.cos (a1DR2PhysWitness 6) = 5 / 13 := by change Real.cos (-Real.arcsin (12 / 13)) = 5 / 13; rw [Real.cos_neg, Real.cos_arcsin, show (1 - (12 / 13 : ℝ) ^ 2) = (5 / 13) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  exact a1_osc_tested_mem_nhds_of a1DR2PhysWitness hReg0 hMEE0 hMEMu0 a1_desi_dr2_surviving_witness_and_window_cut.2.1.2.2.2.2.1.2 a1_desi_dr2_surviving_witness_and_window_cut.2.1.2.2.2.2.2.1.2 ⟨by linarith, by linarith⟩
    (by change -Real.arccos (Real.cos (-Real.arcsin (12 / 13))) = -Real.arcsin (12 / 13); rw [Real.cos_neg, Real.arccos_cos (Real.arcsin_nonneg.mpr (by norm_num)) (by linarith [Real.arcsin_le_pi_div_two (12 / 13), Real.pi_pos])]) hzero hSolveEv
def sectorTwoZeroA1 : CertifiedSector 5 4 :=
  let htst : testedParamsOn 5 4 id A1OscObsLocus = 5 := by unfold testedParamsOn paramsOn; rw [Function.comp_id]; exact paramDim_eq_of_mem_nhds a1_osc_tested_mem_nhds
  certOfTestedEq A1OscObsLocus (le_antisymm (by unfold paramsOn A1OscObsLocus; rw [image_id]; exact (paramDim_image_le A1PhysicalLocus nuOscPhysMap_differentiable).trans a1_physical_locus_exact_params_and_volume.1.le)
    (le_trans (le_of_eq htst.symm) (testedParamsOn_le_paramsOn 5 4 id A1OscObsLocus))) htst (hasProjNhds_of_mem_nhds a1_osc_tested_mem_nhds)
private lemma uncon_majorana_mem_nhds : UnconstrainedMajoranaOscLocus ∈ 𝓝 (nuOscPhysMap a1DR2PhysWitness) := by
  set y₀ := a1DR2PhysWitness; set z₀ := nuOscPhysMap y₀; have hReg0 : y₀ ∈ A1PhysRegion := a1_desi_dr2_surviving_witness_and_window_cut.1.1
  have h12 := sin_ioo_aux hReg0.2.2.2.1 hReg0.2.2.2.2.1; have h23 := sin_ioo_aux hReg0.2.2.2.2.2.1 hReg0.2.2.2.2.2.2.1; have h13 := sin_ioo_aux hReg0.2.2.2.2.2.2.2.1 hReg0.2.2.2.2.2.2.2.2.1
  have hinv0 : nuOscPhysInv z₀ = y₀ := funext fun j => by
    fin_cases j <;> dsimp [nuOscPhysInv, z₀, nuOscPhysMap] <;>
      first | rfl | exact h12.2.2.2 | exact h23.2.2.2 | exact h13.2.2.2 | (rw [show y₀ 0 ^ 2 + (y₀ 1 ^ 2 - y₀ 0 ^ 2) = y₀ 1 ^ 2 by ring, Real.sqrt_sq hReg0.2.1.le]) | (rw [show y₀ 0 ^ 2 + (y₀ 2 ^ 2 - y₀ 0 ^ 2) = y₀ 2 ^ 2 by ring, Real.sqrt_sq hReg0.2.2.1.le])
  have hp : ∀ i : Fin (5 + 4), Continuous (fun z : Obs (5 + 4) => z i) := continuous_apply
  have hEv : ∀ᶠ z in 𝓝 z₀, 0 < z 5 ^ 2 + z 0 ∧ 0 < z 5 ^ 2 + z 1 ∧ (0 < z 2 ∧ z 2 < 1) ∧ (0 < z 3 ∧ z 3 < 1) ∧ (0 < z 4 ∧ z 4 < 1) ∧ nuOscPhysInv z ∈ A1PhysRegion :=
    ((((hp 5).pow 2).add (hp 0)).continuousAt.eventually (Ioi_mem_nhds (by change 0 < y₀ 0 ^ 2 + (y₀ 1 ^ 2 - y₀ 0 ^ 2); linarith [sq_pos_of_pos hReg0.2.1]))).and <|
    ((((hp 5).pow 2).add (hp 1)).continuousAt.eventually (Ioi_mem_nhds (by change 0 < y₀ 0 ^ 2 + (y₀ 2 ^ 2 - y₀ 0 ^ 2); linarith [sq_pos_of_pos hReg0.2.2.1]))).and <|
    ((hp 2).continuousAt.eventually (Ioo_mem_nhds (sq_pos_of_pos h12.1) h12.2.2.1)).and <| ((hp 3).continuousAt.eventually (Ioo_mem_nhds (sq_pos_of_pos h23.1) h23.2.2.1)).and <|
    ((hp 4).continuousAt.eventually (Ioo_mem_nhds (sq_pos_of_pos h13.1) h13.2.2.1)).and <| nuOscPhysInv_continuous.continuousAt.eventually (hinv0.symm ▸ isOpen_a1PhysRegion.mem_nhds hReg0)
  exact hEv.mono fun z ⟨h0, h1, h2, h3, h4, hR⟩ => ⟨nuOscPhysInv z, hR, funext fun i => by
    fin_cases i <;> dsimp [nuOscPhysMap, nuOscPhysInv] <;>
      first | rfl | (rw [Real.sq_sqrt h0.le]; ring) | (rw [Real.sq_sqrt h1.le]; ring) | exact (sqrt_arcsin_aux h2.1 h2.2).2.2.1 | exact (sqrt_arcsin_aux h3.1 h3.2).2.2.1 | exact (sqrt_arcsin_aux h4.1 h4.2).2.2.1⟩
def sectorUnconstrainedMajorana : CertifiedSector 5 4 := certOfOpen UnconstrainedMajoranaOscLocus uncon_majorana_mem_nhds
def sectorStarobinskyTwoParam : CertifiedSector 2 1 := by
  have hCore := starobinsky_twoParam_tested_future 1 zero_lt_one
  have hOpen : IsOpen {w : Obs 2 | 0 < w 0 ∧ 0 < w 1 ∧ w 1 < 1} := isOpen_and' (isOpen_lt continuous_const (continuous_apply 0)) <| isOpen_and' (isOpen_lt continuous_const (continuous_apply 1)) (isOpen_lt (continuous_apply 1) continuous_const)
  exact certOfTestedEq (starobinskyMap 1 '' D_Star) ((paramsOn_id_img _ _).trans hCore.1) ((testedParamsOn_id_img _ _ _ _).trans hCore.2.1)
    (hasProjNhds_of_mem_nhds (y := (![1, 1 / 2] : Obs 2)) <| Filter.mem_of_superset (hOpen.mem_nhds (by simp; norm_num)) fun w ⟨hw0, hw1, hw1lt⟩ => by
      set Ne : ℝ := 2 / (1 - w 1); have h1w : 0 < 1 - w 1 := by linarith
      have hNe2 : 2 < Ne := by dsimp [Ne]; rw [lt_div_iff₀ h1w]; linarith
      have hNe0 : 0 < Ne := by linarith
      set M : ℝ := Real.sqrt (w 0) / Ne
      exact ⟨starobinskyMap 1 ![M, Ne], ⟨![M, Ne], ⟨div_pos (Real.sqrt_pos.mpr hw0) hNe0, hNe2⟩, rfl⟩, funext fun i => by fin_cases i <;> dsimp [testedProj, starobinskyMap] <;> first | (dsimp [M]; rw [div_pow, Real.sq_sqrt hw0.le]; field_simp [hNe0.ne']) | (dsimp [Ne]; field_simp [h1w.ne']; ring)⟩)
def sectorStarobinskyFixedNe : CertifiedSector 2 1 := by
  have hCore := starobinsky_fixedNe_tested_future 1 zero_lt_one
  exact certOfTestedEq (starobinskyFixedMap 1 '' D_StarFixed) ((paramsOn_id_img _ _).trans hCore.1) ((testedParamsOn_id_img _ _ _ _).trans hCore.2.1)
    ⟨testedProj 1 1, ![1], testedProj_differentiable 1 1, Filter.mem_of_superset nhds_pos1 fun w hw0 => by
      have hw0' : 0 < w 0 := hw0; set M : ℝ := Real.sqrt (w 0) / 55
      exact ⟨testedProj 2 1 (starobinskyFixedMap 1 ![M]), ⟨starobinskyFixedMap 1 ![M], ⟨![M], div_pos (Real.sqrt_pos.mpr hw0') (by norm_num), rfl⟩, rfl⟩, funext fun i => by fin_cases i; change 1 * M ^ 2 * (55 : ℝ) ^ 2 = w 0; dsimp [M]; rw [div_pow, Real.sq_sqrt hw0'.le]; field_simp⟩⟩
def sectorPQAxion : CertifiedSector 1 2 := by
  have hCore := pqAxion_oneParam_tested_future 1 1 zero_lt_one
  exact ⟨pqAxionMap 1 1 '' D_Axion, 1, 0, (paramsOn_id_img _ _).trans hCore.1, (testedParamsOn_id_img _ _ _ _).trans hCore.2.1,
    ⟨fun y _ => y 1, ![1], diffCoordProj _, Filter.mem_of_superset nhds_pos1 fun w hw0 => by have hw0' : 0 < w 0 := hw0; exact ⟨pqAxionMap 1 1 ![1 / w 0], ⟨![1 / w 0], div_pos zero_lt_one hw0', rfl⟩, funext fun i => by fin_cases i; change 1 / (1 / w 0) = w 0; field_simp [hw0'.ne']⟩⟩,
    hasProjNhds_zero_of_nonempty ⟨testedProj 1 2 (pqAxionMap 1 1 ![1]), ⟨pqAxionMap 1 1 ![1], ⟨![1], by simp [D_Axion], rfl⟩, rfl⟩⟩⟩
def sectorPQAxionBand : CertifiedSector 1 2 := by
  have hCore := pqAxionBand_twoParam_tested_future 1 1 zero_lt_one one_ne_zero
  exact ⟨pqAxionBandMap 1 1 '' D_AxionBand, 2, 0, (paramsOn_id_img _ _).trans hCore.1, (testedParamsOn_id_img _ _ _ _).trans hCore.2.1,
    ⟨futureProj 1 2, ![1, 0], futureProj_differentiable 1 2, Filter.mem_of_superset ((isOpen_lt continuous_const (continuous_apply 0)).mem_nhds (by simp) : ({w : Obs 2 | 0 < w 0} : Set (Obs 2)) ∈ 𝓝 (![1, 0] : Obs 2)) fun w hw0 => by
      have hw0' : 0 < w 0 := hw0; set fa : ℝ := 1 / w 0; set en : ℝ := w 1 * fa + 192 / 100
      exact ⟨pqAxionBandMap 1 1 ![fa, en], ⟨![fa, en], div_pos zero_lt_one hw0', rfl⟩, funext fun i => by fin_cases i <;> dsimp [futureProj, pqAxionBandMap, fa, en] <;> (field_simp [hw0'.ne']; try ring)⟩⟩,
    hasProjNhds_zero_of_nonempty ⟨testedProj 1 2 (pqAxionBandMap 1 1 ![1, 0]), ⟨pqAxionBandMap 1 1 ![1, 0], ⟨![1, 0], by simp [D_AxionBand], rfl⟩, rfl⟩⟩⟩
def sectorALPUnconstrained : CertifiedSector 1 2 :=
  certOfOpen (alpUnconstrainedMap '' D_ALP) (y₀ := ![0, 1, 0]) <| by
    rw [show alpUnconstrainedMap = id from funext fun p => funext fun i => by fin_cases i <;> rfl, image_id]
    exact (isOpen_and' (isOpen_lt continuous_const (continuous_apply 0)) <| isOpen_and' (isOpen_lt (continuous_apply 0) continuous_const) (isOpen_lt continuous_const (continuous_apply 1))).mem_nhds (by simp)

/-! ## 5. Executable `ModelSpec` Menu and Soundness Theorem -/

inductive ModelSpec : Type
  | smGauge | smBosonic | smYukawa | su5Gauge | su5MinYukawa | georgiJarlskog | twoZeroA1 | starobinskyTwoParam | starobinskyFixedNe | pqAxion | pqAxionBand | unconstrainedMajorana | alpUnconstrained | compose (left right : ModelSpec)
  deriving DecidableEq, Repr
def ModelSpec.testedObs : ModelSpec → ℕ
  | .smGauge => 3 | .smBosonic => 7 | .smYukawa => 14 | .su5Gauge => 3 | .su5MinYukawa => 6 | .georgiJarlskog => 6 | .twoZeroA1 => 5
  | .starobinskyTwoParam => 2 | .starobinskyFixedNe => 2 | .pqAxion => 1 | .pqAxionBand => 1 | .unconstrainedMajorana => 5 | .alpUnconstrained => 1 | .compose a b => a.testedObs + b.testedObs
def ModelSpec.futureObs : ModelSpec → ℕ
  | .smGauge => 0 | .smBosonic => 1 | .smYukawa => 5 | .su5Gauge => 0 | .su5MinYukawa => 0 | .georgiJarlskog => 0 | .twoZeroA1 => 4
  | .starobinskyTwoParam => 1 | .starobinskyFixedNe => 1 | .pqAxion => 2 | .pqAxionBand => 2 | .unconstrainedMajorana => 4 | .alpUnconstrained => 2 | .compose a b => a.futureObs + b.futureObs
def ModelSpec.toSector : (s : ModelSpec) → CertifiedSector s.testedObs s.futureObs
  | .smGauge => sectorSMGauge | .smBosonic => sectorSMBosonic | .smYukawa => sectorSMYukawa | .su5Gauge => sectorSU5Gauge | .su5MinYukawa => sectorSU5MinYukawa | .georgiJarlskog => sectorGeorgiJarlskog | .twoZeroA1 => sectorTwoZeroA1
  | .starobinskyTwoParam => sectorStarobinskyTwoParam | .starobinskyFixedNe => sectorStarobinskyFixedNe | .pqAxion => sectorPQAxion | .pqAxionBand => sectorPQAxionBand | .unconstrainedMajorana => sectorUnconstrainedMajorana | .alpUnconstrained => sectorALPUnconstrained | .compose a b => a.toSector.compose b.toSector
def ModelSpec.denote (s : ModelSpec) : Set (Obs (s.testedObs + s.futureObs)) := s.toSector.outcomeSet
structure PredictivityReport where
  testedObs : ℕ
  futureObs : ℕ
  dials : ℕ
  testedDials : ℕ
  testedPredictions : ℕ
  futurePredictions : ℕ
  totalPredictions : ℕ
  deriving DecidableEq, Repr
def PredictivityReport.mkAtomic (t f d dt : ℕ) : PredictivityReport := ⟨t, f, d, dt, t - dt, f - (d - dt), (t + f) - d⟩
def PredictivityReport.compose (r₁ r₂ : PredictivityReport) : PredictivityReport :=
  ⟨r₁.testedObs + r₂.testedObs, r₁.futureObs + r₂.futureObs, r₁.dials + r₂.dials, r₁.testedDials + r₂.testedDials, r₁.testedPredictions + r₂.testedPredictions, r₁.futurePredictions + r₂.futurePredictions, r₁.totalPredictions + r₂.totalPredictions⟩
def compileReport : ModelSpec → PredictivityReport
  | .smGauge => .mkAtomic 3 0 3 3 | .smBosonic => .mkAtomic 7 1 5 5 | .smYukawa => .mkAtomic 14 5 10 10 | .su5Gauge => .mkAtomic 3 0 2 2 | .su5MinYukawa => .mkAtomic 6 0 3 3 | .georgiJarlskog => .mkAtomic 6 0 3 3 | .twoZeroA1 => .mkAtomic 5 4 5 5
  | .starobinskyTwoParam => .mkAtomic 2 1 2 2 | .starobinskyFixedNe => .mkAtomic 2 1 1 1 | .pqAxion => .mkAtomic 1 2 1 0 | .pqAxionBand => .mkAtomic 1 2 2 0 | .unconstrainedMajorana => .mkAtomic 5 4 9 5 | .alpUnconstrained => .mkAtomic 1 2 3 1 | .compose a b => (compileReport a).compose (compileReport b)
private lemma compileReport_sound_atomic (s : ModelSpec) (h : compileReport s = .mkAtomic s.testedObs s.futureObs s.toSector.d_total s.toSector.d_tested) :
    (compileReport s).testedObs = s.testedObs ∧ (compileReport s).futureObs = s.futureObs ∧ (compileReport s).dials = paramsOn id s.denote ∧
    (compileReport s).testedDials = testedParamsOn s.testedObs s.futureObs id s.denote ∧ (compileReport s).testedPredictions = testedPredictionsOn s.testedObs s.futureObs id s.denote ∧
    (compileReport s).futurePredictions = futurePredictionsOn s.testedObs s.futureObs id s.denote ∧ (compileReport s).totalPredictions = predictionsOn id s.denote := by
  rw [h]; have hpar := s.toSector.paramDim_eq; have htst := s.toSector.testedParamDim_eq; have ⟨htp, hfp⟩ := futurePredictionsOn_eq_of_exact hpar htst; have htot := predictionsOn_eq_tested_add_future _ _ id s.toSector.outcomeSet
  have h1 : s.toSector.d_tested ≤ s.toSector.d_total := hpar ▸ htst ▸ testedParamsOn_le_paramsOn _ _ id _; have h2 : s.toSector.d_total ≤ s.toSector.d_tested + s.futureObs := hpar ▸ htst ▸ paramsOn_le_testedParamsOn_add _ _ id _; have h3 : s.toSector.d_tested ≤ s.testedObs := htst ▸ paramDim_le _
  exact ⟨rfl, rfl, hpar.symm, htst.symm, htp.symm, hfp.symm, by dsimp [PredictivityReport.mkAtomic, ModelSpec.denote]; rw [htot, htp, hfp]; omega⟩
/-- **Menu Soundness Theorem:** every field of `compileReport s` equals the exact output-side
dimension or prediction count of `s.denote` in `Parameter.lean`; `compose` denotes independent sectors sharing no dials. -/
theorem compileReport_sound (s : ModelSpec) :
    (compileReport s).testedObs = s.testedObs ∧ (compileReport s).futureObs = s.futureObs ∧ (compileReport s).dials = paramsOn id s.denote ∧
    (compileReport s).testedDials = testedParamsOn s.testedObs s.futureObs id s.denote ∧ (compileReport s).testedPredictions = testedPredictionsOn s.testedObs s.futureObs id s.denote ∧
    (compileReport s).futurePredictions = futurePredictionsOn s.testedObs s.futureObs id s.denote ∧ (compileReport s).totalPredictions = predictionsOn id s.denote := by
  induction s with
  | compose a b iha ihb =>
    rcases iha with ⟨ht1, hf1, hd1, hdt1, htp1, hfp1, htot1⟩; rcases ihb with ⟨ht2, hf2, hd2, hdt2, htp2, hfp2, htot2⟩
    have ha : HasProjNhds a.denote (paramsOn id a.denote) := a.toSector.paramDim_eq.symm ▸ a.toSector.total_proj_nhds; have hb : HasProjNhds b.denote (paramsOn id b.denote) := b.toSector.paramDim_eq.symm ▸ b.toSector.total_proj_nhds
    have hat : HasProjNhds (testedProj a.testedObs a.futureObs '' a.denote) (testedParamsOn a.testedObs a.futureObs id a.denote) := a.toSector.testedParamDim_eq.symm ▸ a.toSector.tested_proj_nhds; have hbt : HasProjNhds (testedProj b.testedObs b.futureObs '' b.denote) (testedParamsOn b.testedObs b.futureObs id b.denote) := b.toSector.testedParamDim_eq.symm ▸ b.toSector.tested_proj_nhds
    exact ⟨by simp [compileReport, PredictivityReport.compose, ModelSpec.testedObs, ht1, ht2], by simp [compileReport, PredictivityReport.compose, ModelSpec.futureObs, hf1, hf2],
      by change (compileReport a).dials + (compileReport b).dials = paramsOn id (prodSector a.denote b.denote); rw [hd1, hd2, paramsOn_prod_eq ha hb],
      by change (compileReport a).testedDials + (compileReport b).testedDials = testedParamsOn _ _ id (prodSector a.denote b.denote); rw [hdt1, hdt2, testedParamsOn_prod_eq hat hbt],
      by change (compileReport a).testedPredictions + (compileReport b).testedPredictions = testedPredictionsOn _ _ id (prodSector a.denote b.denote); rw [htp1, htp2, testedPredictionsOn_prod_eq hat hbt],
      by change (compileReport a).futurePredictions + (compileReport b).futurePredictions = futurePredictionsOn _ _ id (prodSector a.denote b.denote); rw [hfp1, hfp2, futurePredictionsOn_prod_eq ha hb hat hbt],
      by change (compileReport a).totalPredictions + (compileReport b).totalPredictions = predictionsOn id (prodSector a.denote b.denote); rw [htot1, htot2, predictionsOn_prod_eq ha hb]⟩
  | _ => exact compileReport_sound_atomic _ rfl
theorem compileReport_volume_zero (s : ModelSpec) (h : 0 < (compileReport s).totalPredictions) : volume s.denote = 0 := by
  have h0 := volume_image_eq_zero_of_predictionsOn_pos ((compileReport_sound s).2.2.2.2.2.2 ▸ h); rwa [image_id] at h0

/-! ## 6. Concrete Composed Benchmark Models and Counterexamples -/

def benchmarkSMBosonicYukawa : ModelSpec := .compose .smBosonic .smYukawa
def benchmarkSU5Minimal : ModelSpec := .compose .su5Gauge .su5MinYukawa
def benchmarkSMPlusA1 : ModelSpec := .compose .smGauge .twoZeroA1
def benchmarkSMPlusA1StarobinskyAxion : ModelSpec := .compose .smGauge (.compose .twoZeroA1 (.compose .starobinskyTwoParam .pqAxion))
def benchmarkSMUnconstrainedMajoranaALP : ModelSpec := .compose .smGauge (.compose .unconstrainedMajorana .alpUnconstrained)
/-- **Certified Benchmark Suite:** every count is evaluated by `compileReport` on independent-sector
compositions and certified against `testedPredictionsOn`, `futurePredictionsOn`, `predictionsOn`, and `volume = 0`. -/
theorem compiled_benchmarks_certified :
    (0 < testedPredictionsOn benchmarkSMBosonicYukawa.testedObs benchmarkSMBosonicYukawa.futureObs id benchmarkSMBosonicYukawa.denote ∧
      testedPredictionsOn benchmarkSMBosonicYukawa.testedObs benchmarkSMBosonicYukawa.futureObs id benchmarkSMBosonicYukawa.denote = 6 ∧
      futurePredictionsOn benchmarkSMBosonicYukawa.testedObs benchmarkSMBosonicYukawa.futureObs id benchmarkSMBosonicYukawa.denote = 6 ∧ volume benchmarkSMBosonicYukawa.denote = 0) ∧
    (testedPredictionsOn benchmarkSU5Minimal.testedObs benchmarkSU5Minimal.futureObs id benchmarkSU5Minimal.denote = 4 ∧
      futurePredictionsOn benchmarkSU5Minimal.testedObs benchmarkSU5Minimal.futureObs id benchmarkSU5Minimal.denote = 0 ∧ volume benchmarkSU5Minimal.denote = 0) ∧
    (testedPredictionsOn benchmarkSMPlusA1.testedObs benchmarkSMPlusA1.futureObs id benchmarkSMPlusA1.denote = 0 ∧
      futurePredictionsOn benchmarkSMPlusA1.testedObs benchmarkSMPlusA1.futureObs id benchmarkSMPlusA1.denote = 4 ∧ volume benchmarkSMPlusA1.denote = 0) ∧
    (testedPredictionsOn benchmarkSMPlusA1StarobinskyAxion.testedObs benchmarkSMPlusA1StarobinskyAxion.futureObs id benchmarkSMPlusA1StarobinskyAxion.denote = 1 ∧
      futurePredictionsOn benchmarkSMPlusA1StarobinskyAxion.testedObs benchmarkSMPlusA1StarobinskyAxion.futureObs id benchmarkSMPlusA1StarobinskyAxion.denote = 6 ∧
      predictionsOn id benchmarkSMPlusA1StarobinskyAxion.denote = 7 ∧ volume benchmarkSMPlusA1StarobinskyAxion.denote = 0) ∧
    (testedPredictionsOn benchmarkSMUnconstrainedMajoranaALP.testedObs benchmarkSMUnconstrainedMajoranaALP.futureObs id benchmarkSMUnconstrainedMajoranaALP.denote = 0 ∧
      futurePredictionsOn benchmarkSMUnconstrainedMajoranaALP.testedObs benchmarkSMUnconstrainedMajoranaALP.futureObs id benchmarkSMUnconstrainedMajoranaALP.denote = 0 ∧
      predictionsOn id benchmarkSMUnconstrainedMajoranaALP.denote = 0) := by
  have h1 := compileReport_sound benchmarkSMBosonicYukawa; have h2 := compileReport_sound benchmarkSU5Minimal; have h3 := compileReport_sound benchmarkSMPlusA1
  have h4 := compileReport_sound benchmarkSMPlusA1StarobinskyAxion; have h5 := compileReport_sound benchmarkSMUnconstrainedMajoranaALP
  exact ⟨⟨h1.2.2.2.2.1 ▸ by decide, h1.2.2.2.2.1.symm, h1.2.2.2.2.2.1.symm, compileReport_volume_zero _ (by decide)⟩, ⟨h2.2.2.2.2.1.symm, h2.2.2.2.2.2.1.symm, compileReport_volume_zero _ (by decide)⟩,
    ⟨h3.2.2.2.2.1.symm, h3.2.2.2.2.2.1.symm, compileReport_volume_zero _ (by decide)⟩, ⟨h4.2.2.2.2.1.symm, h4.2.2.2.2.2.1.symm, h4.2.2.2.2.2.2.symm, compileReport_volume_zero _ (by decide)⟩, ⟨h5.2.2.2.2.1.symm, h5.2.2.2.2.2.1.symm, h5.2.2.2.2.2.2.symm⟩⟩
/-- **Sanity-Check Counterexamples:** dropping the PQ axion constraint (`pqAxion → alpUnconstrained`)
or the `A₁` two-zero texture (`twoZeroA1 → unconstrainedMajorana`) strictly lowers `compileReport`'s `totalPredictions` (and `predictionsOn`) to `0`. -/
theorem dropping_constraint_lowers_predictions_to_zero :
    ((compileReport .alpUnconstrained).totalPredictions = 0 ∧ (compileReport .alpUnconstrained).totalPredictions < (compileReport .pqAxion).totalPredictions ∧ predictionsOn id ModelSpec.alpUnconstrained.denote = 0) ∧
    ((compileReport .unconstrainedMajorana).totalPredictions = 0 ∧ (compileReport .unconstrainedMajorana).totalPredictions < (compileReport .twoZeroA1).totalPredictions ∧ predictionsOn id ModelSpec.unconstrainedMajorana.denote = 0) ∧
    ((compileReport benchmarkSMUnconstrainedMajoranaALP).totalPredictions = 0 ∧ (compileReport benchmarkSMUnconstrainedMajoranaALP).totalPredictions < (compileReport benchmarkSMPlusA1StarobinskyAxion).totalPredictions) :=
  ⟨⟨rfl, by decide, (compileReport_sound .alpUnconstrained).2.2.2.2.2.2 ▸ rfl⟩, ⟨rfl, by decide, (compileReport_sound .unconstrainedMajorana).2.2.2.2.2.2 ▸ rfl⟩, ⟨rfl, by decide⟩⟩

end
end EverythingIsALie.Foundations.Translators