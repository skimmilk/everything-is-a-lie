/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.SUN.D4BulkCorrelator
import EverythingIsALie.LatticeGauge.SUN.D4TransferKernel

/-!
# Site-Plane Time Reflection & Finite-Volume OS Reflection Positivity on Centered Cubes `[-n, n]⁴`

Establishes exact finite-volume Osterwalder–Schrader (OS) reflection positivity across the `t = 0`
site hyperplane on centered cubes `centeredBox n = [-n, n]⁴` for coupled 4D pure `SU(N)` Yang–Mills
lattice gauge theory for all `N : ℕ`, `n : ℕ`, and `β : ℝ`:

1. **Ambient & Centered-Cube Site-Plane Reflection (`t ↦ -t`):** Defines `timeReflectSite`,
   `timeReflectLink`, `timeReflectPlaq`, `PosTimePlaqZ4`, and `refPosPlaq01` (a `t = 0` spatial
   plaquette fixed by `timeReflectPlaq`), together with the measure- and Boltzmann-preserving
   centered-cube configuration reflection `reflectConfigCube`, proving exact reflection invariance
   `plaqExpectBulkSUN_reflectCube` and OS symmetry `twoPlaqExpectBulkSUN_reflect_symm`.
2. **Site-Plane Factorization (`boltzmann4D_site_split`):** Across `t = 0`, no plaquette crosses
   the reflection hyperplane: every plaquette belongs to `{t = 0}` (`W0 u0 > 0`), `{t ≥ 0}`
   (`Wpos u0 uP`), or `{t ≤ 0}` (bijectively reflected to `Wpos u0 uM`), yielding
   `boltzmann4D N β (mergeSiteCube u0 uP uM) = W0 u0 * Wpos u0 uP * Wpos u0 uM`.
3. **Finite-Volume OS Reflection Positivity (`os_reflection_positivity_cube`):** Proves exact
   positivity of both uncentered (`twoPlaqExpectBulkSUN`) and centered connected
   (`connPlaqCorrBulkSUN`) quadratic forms for arbitrary finite linear combinations of positive-time
   plaquettes inside `centeredBox n`.
-/

namespace EverythingIsALie.LatticeGauge.SUND4OSBulk
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SUND4 EverythingIsALie.LatticeGauge.SUNTemporal
open EverythingIsALie.LatticeGauge.Z2D4 Filter Topology MeasureTheory EverythingIsALie.LatticeGauge.SUND4Coupled
open EverythingIsALie.LatticeGauge.SUND4Bulk
open EverythingIsALie.LatticeGauge.SU2D4Bulk
  (BoxZ4 centeredBox embedSiteZ4 embedPlaqZ4 embedPlaqZ4_fst embedPlaqZ4_snd boxPlaqsZ4)
open EverythingIsALie.LatticeGauge.Z2D4Thermo (SiteZ4 LinkZ4 PlaqZ4)
noncomputable section

/-! ### 1. Ambient Site-Plane Time Reflection & Centered-Cube Reflection Symmetry -/
/-- Ambient site reflection across the `t = 0` hyperplane (`t ↦ -t`). -/
def timeReflectSite (v : SiteZ4) : SiteZ4 := Function.update v 3 (-(v 3))
/-- Ambient link reflection across `t = 0` (temporal links `[t, t+1]` reflect to `[-t-1, -t]`). -/
def timeReflectLink (e : LinkZ4) : LinkZ4 :=
  if e.1 = 3 then (3, Function.update e.2 3 (-(e.2 3) - 1)) else (e.1, timeReflectSite e.2)
/-- Ambient plaquette reflection across `t = 0` (`t ↦ -t` on spatial plaquettes, `t ↦ -t - 1` on temporal). -/
def timeReflectPlaq (p : PlaqZ4) : PlaqZ4 :=
  if p.1.1.2 = 3 then (p.1, Function.update p.2 3 (-(p.2 3) - 1)) else (p.1, timeReflectSite p.2)
lemma timeReflectSite_invol (v : SiteZ4) : timeReflectSite (timeReflectSite v) = v := by
  funext ρ; by_cases h : ρ = 3 <;> simp [timeReflectSite, h]
lemma timeReflectPlaq_invol (p : PlaqZ4) : timeReflectPlaq (timeReflectPlaq p) = p := by
  unfold timeReflectPlaq; split_ifs with h
  · exact Prod.ext rfl (funext fun ρ => by by_cases h3 : ρ = 3 <;> simp [h3])
  · exact Prod.ext rfl (timeReflectSite_invol p.2)
/-- Positive-time ambient plaquettes (`t ≥ 0`), including `t = 0` spatial plaquettes fixed by `timeReflectPlaq`. -/
def isPosTimePlaq (p : PlaqZ4) : Prop := 0 ≤ p.2 3
abbrev PosTimePlaqZ4 : Type := { p : PlaqZ4 // isPosTimePlaq p }
def refPosPlaq01 : PosTimePlaqZ4 := ⟨(⟨(0, 1), by decide⟩, 0), le_rfl⟩
lemma timeReflectPlaq_refPosPlaq01 : timeReflectPlaq refPosPlaq01.1 = refPosPlaq01.1 := by
  unfold timeReflectPlaq refPosPlaq01 timeReflectSite
  rw [if_neg (by decide : (1 : Fin 4) ≠ 3)]
  exact Prod.ext rfl (funext fun ρ => by by_cases h : ρ = 3 <;> simp [h])

private lemma ne3_of_lt {μ ν : Fin 4} (hlt : μ < ν) : μ ≠ 3 := fun h => by subst h; exact absurd hlt (not_lt.mpr (Fin.le_last ν))
private lemma cube_site_le {n : ℕ} (v : Site4D (centeredBox n).L) (ρ : Fin 4) : (v ρ).1 ≤ 2 * n := by have h := (v ρ).2; simp [centeredBox] at h; omega
def refSiteCube {n : ℕ} (v : Site4D (centeredBox n).L) : Site4D (centeredBox n).L := Function.update v 3 ⟨2 * n - (v 3).1, by simp [centeredBox]⟩
lemma refSiteCube_3 {n : ℕ} (v : Site4D (centeredBox n).L) : (refSiteCube v 3).1 = 2 * n - (v 3).1 := by unfold refSiteCube; rw [Function.update_self]
lemma refSiteCube_ne {n : ℕ} (v : Site4D (centeredBox n).L) {ρ : Fin 4} (h : ρ ≠ 3) : refSiteCube v ρ = v ρ := Function.update_of_ne h _ v
private lemma refSiteCube_invol {n : ℕ} (v : Site4D (centeredBox n).L) : refSiteCube (refSiteCube v) = v := by
  have hle := cube_site_le v 3; funext ρ; by_cases h3 : ρ = 3
  · subst h3; apply Fin.ext; simp only [refSiteCube_3]; omega
  · simp [refSiteCube_ne, h3]
def refTimeBaseCube {n : ℕ} (v : Site4D (centeredBox n).L) (ht : (v 3).1 < (centeredBox n).L 3) : Site4D (centeredBox n).L :=
  Function.update v 3 ⟨2 * n - 1 - (v 3).1, by have : (v 3).1 < 2 * n := ht; simp [centeredBox]; omega⟩
lemma refTimeBaseCube_3 {n : ℕ} (v : Site4D (centeredBox n).L) (ht : (v 3).1 < (centeredBox n).L 3) :
    (refTimeBaseCube v ht 3).1 = 2 * n - 1 - (v 3).1 := by unfold refTimeBaseCube; rw [Function.update_self]
lemma refTimeBaseCube_ne {n : ℕ} (v : Site4D (centeredBox n).L) (ht : (v 3).1 < (centeredBox n).L 3) {ρ : Fin 4} (h : ρ ≠ 3) :
    refTimeBaseCube v ht ρ = v ρ := Function.update_of_ne h _ v
private lemma refTimeBaseCube_lt {n : ℕ} (v : Site4D (centeredBox n).L) (ht : (v 3).1 < (centeredBox n).L 3) :
    (refTimeBaseCube v ht 3).1 < (centeredBox n).L 3 := by
  have : (v 3).1 < 2 * n := ht; rw [refTimeBaseCube_3]; show 2 * n - 1 - (v 3).1 < 2 * n; omega
private lemma refTimeBaseCube_invol {n : ℕ} (v : Site4D (centeredBox n).L) (ht : (v 3).1 < (centeredBox n).L 3) :
    refTimeBaseCube (refTimeBaseCube v ht) (refTimeBaseCube_lt v ht) = v := by
  have : (v 3).1 < 2 * n := ht; funext ρ; by_cases h3 : ρ = 3
  · subst h3; apply Fin.ext; simp only [refTimeBaseCube_3]; omega
  · simp [refTimeBaseCube_ne, h3]
private lemma refSiteCube_step_ne {n : ℕ} (v : Site4D (centeredBox n).L) {μ : Fin 4} (hμ3 : μ ≠ 3) (hμ : (v μ).1 < (centeredBox n).L μ) :
    refSiteCube (stepSite v μ hμ) = stepSite (refSiteCube v) μ (by simpa [refSiteCube_ne, hμ3] using hμ) := by
  funext ρ; by_cases h3 : ρ = 3
  · subst h3; apply Fin.ext; simp [refSiteCube_3, stepSite, hμ3.symm]
  · by_cases hρ : ρ = μ
    · subst hρ; apply Fin.ext; simp [refSiteCube_ne, stepSite, h3]
    · simp [refSiteCube_ne, stepSite, hρ, h3]
private lemma refTimeBaseCube_step_ne {n : ℕ} (v : Site4D (centeredBox n).L) {μ : Fin 4} (hμ3 : μ ≠ 3)
    (hμ : (v μ).1 < (centeredBox n).L μ) (ht : (v 3).1 < (centeredBox n).L 3) :
    refTimeBaseCube (stepSite v μ hμ) (by simpa [stepSite, hμ3.symm] using ht) =
      stepSite (refTimeBaseCube v ht) μ (by simpa [refTimeBaseCube_ne, hμ3] using hμ) := by
  funext ρ; by_cases h3 : ρ = 3
  · subst h3; apply Fin.ext; simp [refTimeBaseCube_3, stepSite, hμ3.symm]
  · by_cases hρ : ρ = μ
    · subst hρ; apply Fin.ext; simp [refTimeBaseCube_ne, stepSite, h3]
    · simp [refTimeBaseCube_ne, stepSite, hρ, h3]
private lemma refSiteCube_eq_step_time {n : ℕ} (v : Site4D (centeredBox n).L) (ht : (v 3).1 < (centeredBox n).L 3) :
    refSiteCube v = stepSite (refTimeBaseCube v ht) 3 (refTimeBaseCube_lt v ht) ∧ refSiteCube (stepSite v 3 ht) = refTimeBaseCube v ht := by
  have ht' : (v 3).1 < 2 * n := ht
  refine ⟨funext fun ρ => ?_, funext fun ρ => ?_⟩ <;> by_cases h3 : ρ = 3
  · subst h3; apply Fin.ext; simp only [refSiteCube_3, stepSite, Function.update_self, refTimeBaseCube_3]; omega
  · simp [stepSite, refSiteCube_ne, refTimeBaseCube_ne, h3]
  · subst h3; apply Fin.ext; simp only [refSiteCube_3, stepSite, Function.update_self, refTimeBaseCube_3]; omega
  · simp [stepSite, refSiteCube_ne, refTimeBaseCube_ne, h3]
private lemma link4D_ext_cube {L : Fin 4 → ℕ} {e₁ e₂ : Link4D L} (h1 : e₁.1 = e₂.1) (h2 : e₁.2.1 = e₂.2.1) : e₁ = e₂ := by
  rcases e₁ with ⟨a, ⟨v, _⟩⟩; rcases e₂ with ⟨b, ⟨w, _⟩⟩; dsimp at h1 h2; subst h1; subst h2; rfl
def refLinkCube {n : ℕ} (e : Link4D (centeredBox n).L) : Link4D (centeredBox n).L :=
  if h3 : e.1 = 3 then ⟨3, ⟨refTimeBaseCube e.2.1 (h3 ▸ e.2.2), refTimeBaseCube_lt e.2.1 (h3 ▸ e.2.2)⟩⟩
  else ⟨e.1, ⟨refSiteCube e.2.1, by simpa [refSiteCube_ne, h3] using e.2.2⟩⟩
lemma refLinkCube_3 {n : ℕ} {v : Site4D (centeredBox n).L} {ht : (v 3).1 < (centeredBox n).L 3} :
    refLinkCube ⟨3, ⟨v, ht⟩⟩ = ⟨3, ⟨refTimeBaseCube v ht, refTimeBaseCube_lt v ht⟩⟩ := by unfold refLinkCube; rw [dif_pos rfl]
lemma refLinkCube_sp {n : ℕ} {μ : Fin 4} (h3 : μ ≠ 3) {v : Site4D (centeredBox n).L} {hμ : (v μ).1 < (centeredBox n).L μ} :
    refLinkCube ⟨μ, ⟨v, hμ⟩⟩ = ⟨μ, ⟨refSiteCube v, by simpa [refSiteCube_ne, h3] using hμ⟩⟩ := by unfold refLinkCube; rw [dif_neg h3]
private lemma refLinkCube_fst {n : ℕ} (e : Link4D (centeredBox n).L) : (refLinkCube e).1 = e.1 := by
  rcases e with ⟨μ, ⟨v, hμ⟩⟩; by_cases h3 : μ = 3
  · subst h3; rw [refLinkCube_3]
  · rw [refLinkCube_sp h3]
private lemma refLinkCube_invol {n : ℕ} (e : Link4D (centeredBox n).L) : refLinkCube (refLinkCube e) = e := by
  rcases e with ⟨μ, ⟨v, hμ⟩⟩; by_cases h3 : μ = 3
  · subst h3; rw [refLinkCube_3, refLinkCube_3]; exact link4D_ext_cube rfl (refTimeBaseCube_invol v hμ)
  · rw [refLinkCube_sp h3, refLinkCube_sp h3]; exact link4D_ext_cube rfl (refSiteCube_invol v)
private def refLinkCubeEquiv {n : ℕ} : Link4D (centeredBox n).L ≃ Link4D (centeredBox n).L :=
  ⟨refLinkCube, refLinkCube, refLinkCube_invol, refLinkCube_invol⟩

private def refPlaqCube {n : ℕ} : Z2D4.Plaq4D (centeredBox n).L → Z2D4.Plaq4D (centeredBox n).L
  | ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩ =>
    if h3 : ν = 3 then
      let ht : (v 3).1 < (centeredBox n).L 3 := h3 ▸ hν
      ⟨μ, ν, ⟨refTimeBaseCube v ht, hlt, by simpa [refTimeBaseCube_ne, ne3_of_lt hlt] using hμ,
        Eq.ndrec (motive := fun k => (refTimeBaseCube v ht k).1 < (centeredBox n).L k) (refTimeBaseCube_lt v ht) h3.symm⟩⟩
    else
      ⟨μ, ν, ⟨refSiteCube v, hlt, by simpa [refSiteCube_ne, ne3_of_lt hlt] using hμ, by simpa [refSiteCube_ne, h3] using hν⟩⟩
private lemma refPlaqCube_3 {n : ℕ} {μ : Fin 4} {v : Site4D (centeredBox n).L}
    {hp : μ < 3 ∧ (v μ).1 < (centeredBox n).L μ ∧ (v 3).1 < (centeredBox n).L 3} :
    refPlaqCube ⟨μ, 3, ⟨v, hp⟩⟩ =
      ⟨μ, 3, ⟨refTimeBaseCube v hp.2.2, hp.1, by simpa [refTimeBaseCube_ne, ne3_of_lt hp.1] using hp.2.1, refTimeBaseCube_lt v hp.2.2⟩⟩ := by
  rcases hp with ⟨hlt, hμ, hν⟩; unfold refPlaqCube; dsimp only; rw [dif_pos rfl]
private lemma refPlaqCube_sp {n : ℕ} {μ ν : Fin 4} (h3 : ν ≠ 3) {v : Site4D (centeredBox n).L}
    {hp : μ < ν ∧ (v μ).1 < (centeredBox n).L μ ∧ (v ν).1 < (centeredBox n).L ν} :
    refPlaqCube ⟨μ, ν, ⟨v, hp⟩⟩ =
      ⟨μ, ν, ⟨refSiteCube v, hp.1, by simpa [refSiteCube_ne, ne3_of_lt hp.1] using hp.2.1, by simpa [refSiteCube_ne, h3] using hp.2.2⟩⟩ := by
  rcases hp with ⟨hlt, hμ, hν⟩; unfold refPlaqCube; dsimp only; rw [dif_neg h3]
private lemma refPlaqCube_invol {n : ℕ} (p : Z2D4.Plaq4D (centeredBox n).L) : refPlaqCube (refPlaqCube p) = p := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩
  have hExt : ∀ {v1 v2 : Site4D (centeredBox n).L} {p1 p2},
      v1 = v2 → (⟨μ, ν, ⟨v1, p1⟩⟩ : Z2D4.Plaq4D (centeredBox n).L) = ⟨μ, ν, ⟨v2, p2⟩⟩ := by rintro _ _ _ _ rfl; rfl
  by_cases h3 : ν = 3
  · subst h3; simp only [refPlaqCube_3]; exact hExt (refTimeBaseCube_invol v hν)
  · simp only [refPlaqCube_sp h3]; exact hExt (refSiteCube_invol v)
private def refPlaqCubeEquiv {n : ℕ} : Z2D4.Plaq4D (centeredBox n).L ≃ Z2D4.Plaq4D (centeredBox n).L :=
  ⟨refPlaqCube, refPlaqCube, refPlaqCube_invol, refPlaqCube_invol⟩
private lemma embedPlaqZ4_refPlaqCube {n : ℕ} (p : Z2D4.Plaq4D (centeredBox n).L) :
    embedPlaqZ4 (centeredBox n).lo (refPlaqCube p) = timeReflectPlaq (embedPlaqZ4 (centeredBox n).lo p) := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; unfold timeReflectPlaq; simp only [embedPlaqZ4_fst]
  by_cases h3 : ν = 3
  · subst h3; simp only [refPlaqCube_3, ↓reduceIte]
    refine Prod.ext rfl (funext fun ρ => ?_); rw [embedPlaqZ4_snd, embedPlaqZ4_snd]
    by_cases hρ : ρ = 3
    · subst hρ; simp only [Function.update_self, embedSiteZ4, centeredBox, refTimeBaseCube_3]; have : (v 3).1 < 2 * n := hν; omega
    · simp only [Function.update_of_ne hρ, embedSiteZ4, refTimeBaseCube_ne v hν hρ]
  · simp only [refPlaqCube_sp h3, h3, ↓reduceIte]
    refine Prod.ext rfl (funext fun ρ => ?_); rw [embedPlaqZ4_snd, embedPlaqZ4_snd]
    by_cases hρ : ρ = 3
    · subst hρ; simp only [timeReflectSite, Function.update_self, embedSiteZ4, centeredBox, refSiteCube_3]; have := cube_site_le v 3; omega
    · simp only [timeReflectSite, Function.update_of_ne hρ, embedSiteZ4, refSiteCube_ne v hρ]

/-- Site-plane time reflection on 4D `SU(N)` link configurations on `centeredBox n`. -/
def reflectConfigCube {N n : ℕ} (U : Config4D N (centeredBox n).L) : Config4D N (centeredBox n).L :=
  fun e => if e.1 = 3 then (U (refLinkCube e))⁻¹ else U (refLinkCube e)
lemma reflectConfigCube_invol {N n : ℕ} (U : Config4D N (centeredBox n).L) : reflectConfigCube (reflectConfigCube U) = U := by
  funext e; simp only [reflectConfigCube, refLinkCube_fst, refLinkCube_invol]; split_ifs <;> simp
private lemma reflectConfigCube_continuous {N n : ℕ} : Continuous (reflectConfigCube (N := N) (n := n)) :=
  continuous_pi fun e => by unfold reflectConfigCube; split_ifs; exact (continuous_apply _).inv; exact continuous_apply _
def reflectConfigCubeEquiv {N n : ℕ} : Config4D N (centeredBox n).L ≃ᵐ Config4D N (centeredBox n).L :=
  ⟨⟨reflectConfigCube, reflectConfigCube, reflectConfigCube_invol, reflectConfigCube_invol⟩,
    reflectConfigCube_continuous.measurable, reflectConfigCube_continuous.measurable⟩

private lemma suNReTr_plaq_reflectCube {N n : ℕ} (U : Config4D N (centeredBox n).L) (p : Z2D4.Plaq4D (centeredBox n).L) :
    suNReTr N (plaqHol4D N (reflectConfigCube U) p) = suNReTr N (plaqHol4D N U (refPlaqCube p)) := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; have hμ3 : μ ≠ 3 := ne3_of_lt hlt
  by_cases h3 : ν = 3
  · subst h3; simp only [refPlaqCube_3]; let v' := refTimeBaseCube v hν; have hv't := refTimeBaseCube_lt v hν
    have hv'μ : (v' μ).1 < (centeredBox n).L μ := by simpa [v', refTimeBaseCube_ne, hμ3] using hμ
    have hL1 : reflectConfigCube U (SU2D4Coupled.plaqEdge1 ⟨μ, 3, ⟨v, hlt, hμ, hν⟩⟩) = U (SU2D4Coupled.plaqEdge3 ⟨μ, 3, ⟨v', hlt, hv'μ, hv't⟩⟩) := by
      change (if μ = 3 then _ else U (refLinkCube ⟨μ, ⟨v, hμ⟩⟩)) = _; rw [if_neg hμ3, refLinkCube_sp hμ3]; exact congrArg U (link4D_ext_cube rfl (refSiteCube_eq_step_time v hν).1)
    have hL2 : reflectConfigCube U (SU2D4Coupled.plaqEdge2 ⟨μ, 3, ⟨v, hlt, hμ, hν⟩⟩) = (U (SU2D4Coupled.plaqEdge2 ⟨μ, 3, ⟨v', hlt, hv'μ, hv't⟩⟩))⁻¹ := by
      change (if (3 : Fin 4) = 3 then (U (refLinkCube ⟨3, ⟨stepSite v μ hμ, _⟩⟩))⁻¹ else _) = _; rw [if_pos rfl, refLinkCube_3]; exact congrArg (fun e => (U e)⁻¹) (link4D_ext_cube rfl (refTimeBaseCube_step_ne v hμ3 hμ hν))
    have hL3 : reflectConfigCube U (SU2D4Coupled.plaqEdge3 ⟨μ, 3, ⟨v, hlt, hμ, hν⟩⟩) = U (SU2D4Coupled.plaqEdge1 ⟨μ, 3, ⟨v', hlt, hv'μ, hv't⟩⟩) := by
      change (if μ = 3 then _ else U (refLinkCube ⟨μ, ⟨stepSite v 3 hν, _⟩⟩)) = _; rw [if_neg hμ3, refLinkCube_sp hμ3]; exact congrArg U (link4D_ext_cube rfl (refSiteCube_eq_step_time v hν).2)
    have hL4 : reflectConfigCube U (SU2D4Coupled.plaqEdge4 ⟨μ, 3, ⟨v, hlt, hμ, hν⟩⟩) = (U (SU2D4Coupled.plaqEdge4 ⟨μ, 3, ⟨v', hlt, hv'μ, hv't⟩⟩))⁻¹ := by
      change (if (3 : Fin 4) = 3 then (U (refLinkCube ⟨3, ⟨v, hν⟩⟩))⁻¹ else _) = _; rw [if_pos rfl, refLinkCube_3]; rfl
    dsimp only [plaqHol4D]; rw [hL1, hL2, hL3, hL4, inv_inv,
      show ∀ a b c d : CompactSU N, c * b⁻¹ * a⁻¹ * d = d⁻¹ * (a * b * c⁻¹ * d⁻¹)⁻¹ * (d⁻¹)⁻¹ by intros; group, suNReTr_conj, suNReTr_inv]
  · simp only [refPlaqCube_sp h3]; let v' := refSiteCube v
    have hv'μ : (v' μ).1 < (centeredBox n).L μ := by simpa [v', refSiteCube_ne, hμ3] using hμ
    have hv'ν : (v' ν).1 < (centeredBox n).L ν := by simpa [v', refSiteCube_ne, h3] using hν
    have hL1 : reflectConfigCube U (SU2D4Coupled.plaqEdge1 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) = U (SU2D4Coupled.plaqEdge1 ⟨μ, ν, ⟨v', hlt, hv'μ, hv'ν⟩⟩) := by
      change (if μ = 3 then _ else U (refLinkCube ⟨μ, ⟨v, hμ⟩⟩)) = _; rw [if_neg hμ3, refLinkCube_sp hμ3]; rfl
    have hL2 : reflectConfigCube U (SU2D4Coupled.plaqEdge2 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) = U (SU2D4Coupled.plaqEdge2 ⟨μ, ν, ⟨v', hlt, hv'μ, hv'ν⟩⟩) := by
      change (if ν = 3 then _ else U (refLinkCube ⟨ν, ⟨stepSite v μ hμ, _⟩⟩)) = _; rw [if_neg h3, refLinkCube_sp h3]; exact congrArg U (link4D_ext_cube rfl (refSiteCube_step_ne v hμ3 hμ))
    have hL3 : reflectConfigCube U (SU2D4Coupled.plaqEdge3 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) = U (SU2D4Coupled.plaqEdge3 ⟨μ, ν, ⟨v', hlt, hv'μ, hv'ν⟩⟩) := by
      change (if μ = 3 then _ else U (refLinkCube ⟨μ, ⟨stepSite v ν hν, _⟩⟩)) = _; rw [if_neg hμ3, refLinkCube_sp hμ3]; exact congrArg U (link4D_ext_cube rfl (refSiteCube_step_ne v h3 hν))
    have hL4 : reflectConfigCube U (SU2D4Coupled.plaqEdge4 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) = U (SU2D4Coupled.plaqEdge4 ⟨μ, ν, ⟨v', hlt, hv'μ, hv'ν⟩⟩) := by
      change (if ν = 3 then _ else U (refLinkCube ⟨ν, ⟨v, hν⟩⟩)) = _; rw [if_neg h3, refLinkCube_sp h3]; rfl
    dsimp only [plaqHol4D]; rw [hL1, hL2, hL3, hL4]
lemma boltzmann4D_reflectCube {N n : ℕ} (β : ℝ) (U : Config4D N (centeredBox n).L) :
    boltzmann4D N β (reflectConfigCube U) = boltzmann4D N β U := by
  unfold boltzmann4D linkWeight; simp_rw [suNReTr_plaq_reflectCube]
  exact Equiv.prod_comp refPlaqCubeEquiv (fun p => Real.exp ((β / (N : ℝ)) * suNReTr N (plaqHol4D N U p)))
lemma measurePreserving_reflectConfigCube {N n : ℕ} :
    MeasurePreserving (reflectConfigCubeEquiv (N := N) (n := n)) (μConfig4D N (centeredBox n).L) (μConfig4D N (centeredBox n).L) := by
  refine ⟨reflectConfigCubeEquiv.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply reflectConfigCubeEquiv.measurable (MeasurableSet.univ_pi hs)]
  have hpre : reflectConfigCubeEquiv (N := N) (n := n) ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun e => if e.1 = 3 then Inv.inv ⁻¹' s (refLinkCube e) else s (refLinkCube e)) := by
    ext U; simp only [reflectConfigCubeEquiv, MeasurableEquiv.coe_mk, Equiv.coe_fn_mk, Set.mem_preimage, Set.mem_univ_pi, reflectConfigCube]
    exact ⟨fun h e => by have h' := h (refLinkCube e); rw [refLinkCube_fst, refLinkCube_invol] at h'; split_ifs at h' ⊢ <;> exact h',
      fun h e => by have h' := h (refLinkCube e); rw [refLinkCube_fst, refLinkCube_invol] at h'; split_ifs at h' ⊢ <;> exact h'⟩
  rw [hpre, μConfig4D, Measure.pi_pi]
  simp_rw [show ∀ e : Link4D (centeredBox n).L,
      suNHaarMeasure N (if e.1 = 3 then Inv.inv ⁻¹' s (refLinkCube e) else s (refLinkCube e)) = suNHaarMeasure N (s (refLinkCube e)) from
    fun e => by split_ifs; exact (measurePreserving_inv_suN N).measure_preimage (hs _).nullMeasurableSet; rfl]
  exact Equiv.prod_comp refLinkCubeEquiv (fun e => suNHaarMeasure N (s e))
lemma plaqObsZ4_reflectCube {N n : ℕ} (U : Config4D N (centeredBox n).L) {p : PlaqZ4}
    (hp : p ∈ boxPlaqsZ4 (centeredBox n).lo (centeredBox n).L) :
    plaqObsZ4 N p (extendBoxSUN (centeredBox n).lo (reflectConfigCube U)) =
      plaqObsZ4 N (timeReflectPlaq p) (extendBoxSUN (centeredBox n).lo U) := by
  rcases Finset.mem_map.mp hp with ⟨q, _, rfl⟩
  rw [← embedPlaqZ4_refPlaqCube, plaqObsZ4_extendBoxSUN, plaqObsZ4_extendBoxSUN, SUND4Gap.plaqObs4D, SUND4Gap.plaqObs4D]
  exact congrArg (· / (N : ℝ)) (suNReTr_plaq_reflectCube U q)
lemma timeReflectPlaq_mem_cube {n : ℕ} {p : PlaqZ4} (hp : p ∈ boxPlaqsZ4 (centeredBox n).lo (centeredBox n).L) :
    timeReflectPlaq p ∈ boxPlaqsZ4 (centeredBox n).lo (centeredBox n).L := by
  rcases Finset.mem_map.mp hp with ⟨q, _, rfl⟩
  rw [← embedPlaqZ4_refPlaqCube]; exact Finset.mem_map_of_mem _ (Finset.mem_univ _)
theorem plaqExpectBulkSUN_reflectCube (N n : ℕ) {p : PlaqZ4}
    (hp : p ∈ boxPlaqsZ4 (centeredBox n).lo (centeredBox n).L) (β : ℝ) :
    plaqExpectBulkSUN N (centeredBox n) (timeReflectPlaq p) β = plaqExpectBulkSUN N (centeredBox n) p β := by
  have hp' := timeReflectPlaq_mem_cube hp; unfold plaqExpectBulkSUN obsExpectBulkSUN
  rw [if_pos (Finset.singleton_subset_iff.mpr hp'), if_pos (Finset.singleton_subset_iff.mpr hp)]
  refine congrArg (· / SUND4Coupled.partitionFn4D N (centeredBox n).L β) ?_; symm
  rw [← (measurePreserving_reflectConfigCube (N := N) (n := n)).integral_comp'
    (g := fun U => plaqObsZ4 N p (extendBoxSUN (centeredBox n).lo U) * boltzmann4D N β U)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  change plaqObsZ4 N p (extendBoxSUN (centeredBox n).lo (reflectConfigCube U)) * boltzmann4D N β (reflectConfigCube U) = _
  rw [plaqObsZ4_reflectCube U hp, boltzmann4D_reflectCube]
theorem twoPlaqExpectBulkSUN_reflect_symm (N n : ℕ) {p q : PlaqZ4}
    (hp : p ∈ boxPlaqsZ4 (centeredBox n).lo (centeredBox n).L) (hq : q ∈ boxPlaqsZ4 (centeredBox n).lo (centeredBox n).L) (β : ℝ) :
    twoPlaqExpectBulkSUN N (centeredBox n) (timeReflectPlaq p) q β = twoPlaqExpectBulkSUN N (centeredBox n) (timeReflectPlaq q) p β := by
  have hp' := timeReflectPlaq_mem_cube hp; have hq' := timeReflectPlaq_mem_cube hq; unfold twoPlaqExpectBulkSUN obsExpectBulkSUN
  rw [if_pos (Finset.insert_subset_iff.mpr ⟨hp', Finset.singleton_subset_iff.mpr hq⟩),
    if_pos (Finset.insert_subset_iff.mpr ⟨hq', Finset.singleton_subset_iff.mpr hp⟩)]
  refine congrArg (· / SUND4Coupled.partitionFn4D N (centeredBox n).L β) ?_
  rw [← (measurePreserving_reflectConfigCube (N := N) (n := n)).integral_comp'
    (g := fun U => (plaqObsZ4 N (timeReflectPlaq p) (extendBoxSUN (centeredBox n).lo U) *
      plaqObsZ4 N q (extendBoxSUN (centeredBox n).lo U)) * boltzmann4D N β U)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  change (plaqObsZ4 N (timeReflectPlaq p) (extendBoxSUN (centeredBox n).lo (reflectConfigCube U)) *
    plaqObsZ4 N q (extendBoxSUN (centeredBox n).lo (reflectConfigCube U))) * boltzmann4D N β (reflectConfigCube U) = _
  rw [plaqObsZ4_reflectCube U hp', timeReflectPlaq_invol, plaqObsZ4_reflectCube U hq, boltzmann4D_reflectCube, mul_comm (plaqObsZ4 N p _)]

/-! ### 2. Site-Plane Factorization & Finite-Volume OS Reflection Positivity on `centeredBox n` -/

section SiteSplitCube
variable {N n : ℕ}
def isZeroLinkCube (e : Link4D (centeredBox n).L) : Prop := e.1 ≠ 3 ∧ (e.2.1 3).1 = n
def isPosLinkCube (e : Link4D (centeredBox n).L) : Prop := (e.1 ≠ 3 ∧ n < (e.2.1 3).1) ∨ (e.1 = 3 ∧ n ≤ (e.2.1 3).1)
def isNegLinkCube (e : Link4D (centeredBox n).L) : Prop := (e.2.1 3).1 < n
private instance : DecidablePred (isZeroLinkCube (n := n)) := fun _ => inferInstanceAs (Decidable (_ ∧ _))
private instance : DecidablePred (isPosLinkCube (n := n)) := fun _ => inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))
private instance : DecidablePred (isNegLinkCube (n := n)) := fun _ => inferInstanceAs (Decidable (_ < _))

private lemma isPosLinkCube_ref_iff (e : Link4D (centeredBox n).L) : isPosLinkCube (refLinkCube e) ↔ isNegLinkCube e := by
  rcases e with ⟨μ, ⟨v, hμ⟩⟩; by_cases h3 : μ = 3
  · subst h3; have ht : (v 3).1 < 2 * n := hμ; rw [refLinkCube_3]
    simp only [isPosLinkCube, isNegLinkCube, refTimeBaseCube_3, ne_eq, not_true_eq_false, false_and, true_and, false_or]; omega
  · have ht := cube_site_le v 3; rw [refLinkCube_sp h3]
    simp only [isPosLinkCube, isNegLinkCube, refSiteCube_3, h3, ne_eq, not_false_eq_true, true_and, false_and, or_false]; omega
private lemma isNegLinkCube_ref_iff (e : Link4D (centeredBox n).L) : isNegLinkCube (refLinkCube e) ↔ isPosLinkCube e := by
  have h := isPosLinkCube_ref_iff (refLinkCube e); rw [refLinkCube_invol] at h; exact h.symm
private lemma isZeroLinkCube_ref_eq {e : Link4D (centeredBox n).L} (h : isZeroLinkCube e) : refLinkCube e = e := by
  rcases e with ⟨μ, ⟨v, hμ⟩⟩; rcases h with ⟨h3, ht⟩; dsimp at h3 ht; rw [refLinkCube_sp h3]
  refine link4D_ext_cube rfl (funext fun ρ => ?_); by_cases hρ : ρ = 3
  · subst hρ; apply Fin.ext; simp only [refSiteCube_3]; omega
  · simp [refSiteCube_ne, hρ]
private lemma isNegLinkCube_of_not {e : Link4D (centeredBox n).L} (h0 : ¬ isZeroLinkCube e) (hP : ¬ isPosLinkCube e) : isNegLinkCube e := by
  unfold isZeroLinkCube at h0; unfold isPosLinkCube at hP; unfold isNegLinkCube; by_cases h3 : e.1 = 3 <;> omega
abbrev ZeroLinkCube (n : ℕ) := { e : Link4D (centeredBox n).L // isZeroLinkCube e }
abbrev PosLinkCube (n : ℕ) := { e : Link4D (centeredBox n).L // isPosLinkCube e }
abbrev ZeroConfigCube (N n : ℕ) := ZeroLinkCube n → CompactSU N
abbrev PosConfigCube (N n : ℕ) := PosLinkCube n → CompactSU N
private def muZeroCube (N n : ℕ) : Measure (ZeroConfigCube N n) := Measure.pi fun _ => suNHaarMeasure N
private def muPosCube (N n : ℕ) : Measure (PosConfigCube N n) := Measure.pi fun _ => suNHaarMeasure N
private instance : IsProbabilityMeasure (muZeroCube N n) := by unfold muZeroCube; infer_instance
private instance : IsProbabilityMeasure (muPosCube N n) := by unfold muPosCube; infer_instance
def mergeSiteCube (u0 : ZeroConfigCube N n) (uP uM : PosConfigCube N n) : Config4D N (centeredBox n).L := fun e =>
  if h0 : isZeroLinkCube e then u0 ⟨e, h0⟩
  else if hP : isPosLinkCube e then uP ⟨e, hP⟩
  else let g := uM ⟨refLinkCube e, (isPosLinkCube_ref_iff e).mpr (isNegLinkCube_of_not h0 hP)⟩; if e.1 = 3 then g⁻¹ else g
private lemma mergeSiteCube_zero (u0 : ZeroConfigCube N n) (uP uM : PosConfigCube N n) {e : Link4D (centeredBox n).L} (h0 : isZeroLinkCube e) :
    mergeSiteCube u0 uP uM e = u0 ⟨e, h0⟩ := by rw [mergeSiteCube, dif_pos h0]
private lemma mergeSiteCube_pos (u0 : ZeroConfigCube N n) (uP uM : PosConfigCube N n) {e : Link4D (centeredBox n).L} (hP : isPosLinkCube e) :
    mergeSiteCube u0 uP uM e = uP ⟨e, hP⟩ := by
  rw [mergeSiteCube, dif_neg (fun ⟨h3, ht⟩ => by rcases hP with ⟨_, hlt⟩ | ⟨heq, _⟩; omega; exact h3 heq), dif_pos hP]
private lemma mergeSiteCube_neg (u0 : ZeroConfigCube N n) (uP uM : PosConfigCube N n) {e : Link4D (centeredBox n).L} (hN : isNegLinkCube e) :
    mergeSiteCube u0 uP uM e = if e.1 = 3 then (uM ⟨refLinkCube e, (isPosLinkCube_ref_iff e).mpr hN⟩)⁻¹ else uM ⟨refLinkCube e, (isPosLinkCube_ref_iff e).mpr hN⟩ := by
  rw [mergeSiteCube, dif_neg (fun ⟨_, ht⟩ => by unfold isNegLinkCube at hN; omega),
    dif_neg (fun hP => by unfold isNegLinkCube at hN; rcases hP with ⟨_, hlt⟩ | ⟨_, hle⟩ <;> omega)]
private lemma mergeSiteCube_cont : Continuous (fun t : ZeroConfigCube N n × PosConfigCube N n × PosConfigCube N n => mergeSiteCube t.1 t.2.1 t.2.2) :=
  continuous_pi fun e => by
    unfold mergeSiteCube; split_ifs
    · exact (continuous_apply _).comp continuous_fst
    · exact (continuous_apply _).comp (continuous_fst.comp continuous_snd)
    · exact ((continuous_apply _).comp (continuous_snd.comp continuous_snd)).inv
    · exact (continuous_apply _).comp (continuous_snd.comp continuous_snd)
private lemma reflect_mergeSiteCube (u0 : ZeroConfigCube N n) (uP uM : PosConfigCube N n) :
    reflectConfigCube (mergeSiteCube u0 uP uM) = mergeSiteCube u0 uM uP := by
  funext e; simp only [reflectConfigCube]; by_cases h0 : isZeroLinkCube e
  · rw [isZeroLinkCube_ref_eq h0, mergeSiteCube_zero _ _ _ h0, mergeSiteCube_zero _ _ _ h0, if_neg h0.1]
  · by_cases hP : isPosLinkCube e
    · have hN := (isNegLinkCube_ref_iff e).mpr hP
      rw [mergeSiteCube_neg _ _ _ hN, mergeSiteCube_pos _ _ _ hP, refLinkCube_fst,
        show (⟨refLinkCube (refLinkCube e), (isPosLinkCube_ref_iff _).mpr hN⟩ : PosLinkCube n) = ⟨e, hP⟩ from Subtype.ext (refLinkCube_invol e)]
      split_ifs <;> simp
    · have hN := isNegLinkCube_of_not h0 hP
      rw [mergeSiteCube_pos _ _ _ ((isPosLinkCube_ref_iff e).mpr hN), mergeSiteCube_neg _ _ _ hN]
private def linkSplitCube : (ZeroLinkCube n ⊕ PosLinkCube n ⊕ PosLinkCube n) ≃ Link4D (centeredBox n).L where
  toFun | .inl e => e.1 | .inr (.inl e) => e.1 | .inr (.inr e) => refLinkCube e.1
  invFun e := if h0 : isZeroLinkCube e then .inl ⟨e, h0⟩ else if hP : isPosLinkCube e then .inr (.inl ⟨e, hP⟩)
    else .inr (.inr ⟨refLinkCube e, (isPosLinkCube_ref_iff e).mpr (isNegLinkCube_of_not h0 hP)⟩)
  left_inv
    | .inl ⟨e, h0⟩ => by dsimp only; rw [dif_pos h0]
    | .inr (.inl ⟨e, hP⟩) => by dsimp only; rw [dif_neg (fun ⟨h3, ht⟩ => by rcases hP with ⟨_, hlt⟩ | ⟨heq, _⟩; omega; exact h3 heq), dif_pos hP]
    | .inr (.inr ⟨e, hP⟩) => by
        have hN := (isNegLinkCube_ref_iff e).mpr hP; dsimp only
        rw [dif_neg (fun ⟨_, ht⟩ => by unfold isNegLinkCube at hN; omega),
          dif_neg (fun h => by unfold isNegLinkCube at hN; rcases h with ⟨_, hlt⟩ | ⟨_, hle⟩ <;> omega)]
        exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (refLinkCube_invol e))
  right_inv e := by
    dsimp only; by_cases h0 : isZeroLinkCube e
    · rw [dif_pos h0]
    · by_cases hP : isPosLinkCube e
      · rw [dif_neg h0, dif_pos hP]
      · rw [dif_neg h0, dif_neg hP]; exact refLinkCube_invol e
private lemma measurePreserving_mergeSiteCube :
    MeasurePreserving (fun t : ZeroConfigCube N n × PosConfigCube N n × PosConfigCube N n => mergeSiteCube t.1 t.2.1 t.2.2)
      ((muZeroCube N n).prod ((muPosCube N n).prod (muPosCube N n))) (μConfig4D N (centeredBox n).L) := by
  have hm := (mergeSiteCube_cont (N := N) (n := n)).measurable; refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let sM : PosLinkCube n → Set (CompactSU N) := fun e => if e.1.1 = 3 then Inv.inv ⁻¹' s (refLinkCube e.1) else s (refLinkCube e.1)
  have hpre : (fun t : ZeroConfigCube N n × PosConfigCube N n × PosConfigCube N n => mergeSiteCube t.1 t.2.1 t.2.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi fun e : ZeroLinkCube n => s e.1) ×ˢ ((Set.univ.pi fun e : PosLinkCube n => s e.1) ×ˢ (Set.univ.pi sM)) := by
    ext ⟨u0, uP, uM⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, sM]
    refine ⟨fun h => ⟨fun e => by simpa [mergeSiteCube_zero _ _ _ e.2] using h e.1, fun e => by simpa [mergeSiteCube_pos _ _ _ e.2] using h e.1, fun e => ?_⟩, fun ⟨h0, hP, hM⟩ e => ?_⟩
    · have hN := (isNegLinkCube_ref_iff e.1).mpr e.2; have h' := h (refLinkCube e.1)
      rw [mergeSiteCube_neg _ _ _ hN, refLinkCube_fst, show (⟨refLinkCube (refLinkCube e.1), (isPosLinkCube_ref_iff _).mpr hN⟩ : PosLinkCube n) = e from Subtype.ext (refLinkCube_invol e.1)] at h'
      split_ifs at h' ⊢ <;> exact h'
    · by_cases hz : isZeroLinkCube e
      · rw [mergeSiteCube_zero _ _ _ hz]; exact h0 ⟨e, hz⟩
      · by_cases hp : isPosLinkCube e
        · rw [mergeSiteCube_pos _ _ _ hp]; exact hP ⟨e, hp⟩
        · have hN := isNegLinkCube_of_not hz hp; rw [mergeSiteCube_neg _ _ _ hN]
          have h' := hM ⟨refLinkCube e, (isPosLinkCube_ref_iff e).mpr hN⟩
          rw [refLinkCube_fst, refLinkCube_invol] at h'; split_ifs at h' ⊢ <;> exact h'
  rw [hpre, Measure.prod_prod, Measure.prod_prod, muZeroCube, muPosCube, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
  have hsM : ∀ e : PosLinkCube n, suNHaarMeasure N (sM e) = suNHaarMeasure N (s (refLinkCube e.1)) := fun e => by
    dsimp only [sM]; split_ifs; exact (measurePreserving_inv_suN N).measure_preimage (hs _).nullMeasurableSet; rfl
  simp_rw [hsM]; rw [← Equiv.prod_comp (linkSplitCube (n := n)) (fun e => suNHaarMeasure N (s e)),
    Fintype.prod_sum_type, Fintype.prod_sum_type]; rfl
private def isZeroPlaqCube (p : Z2D4.Plaq4D (centeredBox n).L) : Prop := p.2.1 ≠ 3 ∧ (p.2.2.1 3).1 = n
private def isPosPlaqCube (p : Z2D4.Plaq4D (centeredBox n).L) : Prop := (p.2.1 ≠ 3 ∧ n < (p.2.2.1 3).1) ∨ (p.2.1 = 3 ∧ n ≤ (p.2.2.1 3).1)
private def isNegPlaqCube (p : Z2D4.Plaq4D (centeredBox n).L) : Prop := (p.2.2.1 3).1 < n
private instance : DecidablePred (isZeroPlaqCube (n := n)) := fun _ => inferInstanceAs (Decidable (_ ∧ _))
private instance : DecidablePred (isPosPlaqCube (n := n)) := fun _ => inferInstanceAs (Decidable ((_ ∧ _) ∨ (_ ∧ _)))
private instance : DecidablePred (isNegPlaqCube (n := n)) := fun _ => inferInstanceAs (Decidable (_ < _))
private lemma isNegPlaqCube_ref_iff (p : Z2D4.Plaq4D (centeredBox n).L) : isNegPlaqCube (refPlaqCube p) ↔ isPosPlaqCube p := by
  rcases p with ⟨μ, ν, ⟨v, hp⟩⟩; by_cases h3 : ν = 3
  · subst h3; have : (v 3).1 < 2 * n := hp.2.2; rw [refPlaqCube_3]
    simp only [isNegPlaqCube, isPosPlaqCube, refTimeBaseCube_3, ne_eq, not_true_eq_false, false_and, true_and, false_or]; omega
  · have := cube_site_le v 3; rw [refPlaqCube_sp h3]
    simp only [isNegPlaqCube, isPosPlaqCube, refSiteCube_3, h3, ne_eq, not_false_eq_true, true_and, false_and, or_false]; omega
private lemma plaqHol4D_eq_of_zeroPlaq {u0 : ZeroConfigCube N n} {uP1 uP2 uM1 uM2 : PosConfigCube N n}
    {p : Z2D4.Plaq4D (centeredBox n).L} (hp : isZeroPlaqCube p) :
    plaqHol4D N (mergeSiteCube u0 uP1 uM1) p = plaqHol4D N (mergeSiteCube u0 uP2 uM2) p := by
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; rcases hp with ⟨hν3, ht⟩; dsimp at hν3 ht; have hμ3 := ne3_of_lt hlt
  have h1 : isZeroLinkCube (SU2D4Coupled.plaqEdge1 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) := ⟨hμ3, ht⟩
  have h2 : isZeroLinkCube (SU2D4Coupled.plaqEdge2 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) := ⟨hν3, by simp [SU2D4Coupled.plaqEdge2, stepSite, Ne.symm hμ3, ht]⟩
  have h3 : isZeroLinkCube (SU2D4Coupled.plaqEdge3 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) := ⟨hμ3, by simp [SU2D4Coupled.plaqEdge3, stepSite, Ne.symm hν3, ht]⟩
  have h4 : isZeroLinkCube (SU2D4Coupled.plaqEdge4 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) := ⟨hν3, ht⟩
  dsimp only [plaqHol4D]; rw [mergeSiteCube_zero _ _ _ h1, mergeSiteCube_zero _ _ _ h1, mergeSiteCube_zero _ _ _ h2, mergeSiteCube_zero _ _ _ h2,
    mergeSiteCube_zero _ _ _ h3, mergeSiteCube_zero _ _ _ h3, mergeSiteCube_zero _ _ _ h4, mergeSiteCube_zero _ _ _ h4]
lemma plaqHol4D_eq_of_nonnegPlaq {u0 : ZeroConfigCube N n} {uP uM1 uM2 : PosConfigCube N n}
    {p : Z2D4.Plaq4D (centeredBox n).L} (ht : n ≤ (p.2.2.1 3).1) :
    plaqHol4D N (mergeSiteCube u0 uP uM1) p = plaqHol4D N (mergeSiteCube u0 uP uM2) p := by
  have hEq : ∀ e : Link4D (centeredBox n).L, ¬ isNegLinkCube e → mergeSiteCube u0 uP uM1 e = mergeSiteCube u0 uP uM2 e := fun e hnot => by
    by_cases h0 : isZeroLinkCube e
    · rw [mergeSiteCube_zero _ _ _ h0, mergeSiteCube_zero _ _ _ h0]
    · by_cases hP : isPosLinkCube e
      · rw [mergeSiteCube_pos _ _ _ hP, mergeSiteCube_pos _ _ _ hP]
      · exact absurd (isNegLinkCube_of_not h0 hP) hnot
  rcases p with ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩; dsimp at ht; have hμ3 := ne3_of_lt hlt
  have h3not : ¬ isNegLinkCube (SU2D4Coupled.plaqEdge3 ⟨μ, ν, ⟨v, hlt, hμ, hν⟩⟩) := by
    unfold isNegLinkCube; show ¬ (stepSite v ν hν 3).1 < n
    by_cases h3 : ν = 3
    · subst h3; simp [stepSite]; omega
    · simp [stepSite, Ne.symm h3]; omega
  dsimp only [plaqHol4D]
  rw [hEq _ (by unfold isNegLinkCube; exact not_lt.mpr ht),
    hEq _ (by unfold isNegLinkCube; show ¬ (stepSite v μ hμ 3).1 < n; simp [stepSite, Ne.symm hμ3]; omega),
    hEq _ h3not, hEq _ (by unfold isNegLinkCube; exact not_lt.mpr ht)]

private lemma continuous_linkWeight_plaq {L : Fin 4 → ℕ} (β : ℝ) (p : Z2D4.Plaq4D L) :
    Continuous (fun U : Config4D N L => linkWeight N β (plaqHol4D N U p)) :=
  Real.continuous_exp.comp (continuous_const.mul ((suNReTr_continuous N).comp
    ((((continuous_apply (SU2D4Coupled.plaqEdge1 p)).mul (continuous_apply (SU2D4Coupled.plaqEdge2 p))).mul
      (continuous_apply (SU2D4Coupled.plaqEdge3 p)).inv).mul (continuous_apply (SU2D4Coupled.plaqEdge4 p)).inv)))
lemma continuous_boltzmann4D_cube (β : ℝ) : Continuous (boltzmann4D (L := (centeredBox n).L) N β) :=
  continuous_finsetProd _ fun p _ => continuous_linkWeight_plaq β p

private lemma boltzmann4D_site_split (β : ℝ) :
    ∃ (W0 : ZeroConfigCube N n → ℝ) (Wpos : ZeroConfigCube N n → PosConfigCube N n → ℝ),
      (∀ u0, 0 < W0 u0) ∧ Continuous W0 ∧ Continuous (fun q : ZeroConfigCube N n × PosConfigCube N n => Wpos q.1 q.2) ∧
      ∀ u0 uP uM, boltzmann4D N β (mergeSiteCube u0 uP uM) = W0 u0 * Wpos u0 uP * Wpos u0 uM := by
  let S0 := (Finset.univ : Finset (Z2D4.Plaq4D (centeredBox n).L)).filter isZeroPlaqCube
  let SP := (Finset.univ : Finset (Z2D4.Plaq4D (centeredBox n).L)).filter isPosPlaqCube
  let SM := (Finset.univ : Finset (Z2D4.Plaq4D (centeredBox n).L)).filter isNegPlaqCube
  let W0 : ZeroConfigCube N n → ℝ := fun u0 => ∏ p ∈ S0, linkWeight N β (plaqHol4D N (mergeSiteCube u0 (fun _ => 1) (fun _ => 1)) p)
  let Wpos : ZeroConfigCube N n → PosConfigCube N n → ℝ := fun u0 uP => ∏ p ∈ SP, linkWeight N β (plaqHol4D N (mergeSiteCube u0 uP (fun _ => 1)) p)
  refine ⟨W0, Wpos, fun u0 => Finset.prod_pos fun p _ => Real.exp_pos _,
    continuous_finsetProd _ fun p _ => (continuous_linkWeight_plaq β p).comp
      (mergeSiteCube_cont.comp (continuous_id.prodMk (continuous_const (y := fun _ => (1 : CompactSU N)) |>.prodMk (continuous_const (y := fun _ => (1 : CompactSU N)))))),
    continuous_finsetProd _ fun p _ => (continuous_linkWeight_plaq β p).comp
      (mergeSiteCube_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk (continuous_const (y := fun _ => (1 : CompactSU N)))))),
    fun u0 uP uM => ?_⟩
  unfold boltzmann4D
  have hPart : (Finset.univ : Finset (Z2D4.Plaq4D (centeredBox n).L)) = S0 ∪ (SP ∪ SM) := by
    ext p; simp only [S0, SP, SM, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
    unfold isZeroPlaqCube isPosPlaqCube isNegPlaqCube; by_cases h3 : p.2.1 = 3 <;> omega
  have hD1 : Disjoint S0 (SP ∪ SM) := Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [S0, SP, SM, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with ⟨h3, ht⟩; rcases h2 with (⟨_, hlt⟩ | ⟨heq, _⟩) | hlt; omega; exact h3 heq; unfold isNegPlaqCube at hlt; omega
  have hD2 : Disjoint SP SM := Finset.disjoint_left.mpr fun p h1 h2 => by
    simp only [SP, SM, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    unfold isNegPlaqCube at h2; rcases h1 with ⟨_, hlt⟩ | ⟨_, hle⟩ <;> omega
  rw [hPart, Finset.prod_union hD1, Finset.prod_union hD2, ← mul_assoc]
  have hP0 : ∏ p ∈ S0, linkWeight N β (plaqHol4D N (mergeSiteCube u0 uP uM) p) = W0 u0 :=
    Finset.prod_congr rfl fun p hp => by rw [plaqHol4D_eq_of_zeroPlaq (Finset.mem_filter.mp hp).2]
  have hPP : ∏ p ∈ SP, linkWeight N β (plaqHol4D N (mergeSiteCube u0 uP uM) p) = Wpos u0 uP :=
    Finset.prod_congr rfl fun p hp => by
      have hge : n ≤ (p.2.2.1 3).1 := by rcases (Finset.mem_filter.mp hp).2 with ⟨_, hlt⟩ | ⟨_, hle⟩ <;> omega
      rw [plaqHol4D_eq_of_nonnegPlaq hge]
  have hPM : ∏ p ∈ SM, linkWeight N β (plaqHol4D N (mergeSiteCube u0 uP uM) p) = Wpos u0 uM := by
    refine Finset.prod_bij (fun p _ => refPlaqCube p) (fun p hp => ?_) (fun p₁ _ p₂ _ h => by simpa [refPlaqCube_invol] using congrArg refPlaqCube h)
      (fun q hq => ⟨refPlaqCube q, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isNegPlaqCube_ref_iff q).mpr (Finset.mem_filter.mp hq).2⟩, refPlaqCube_invol q⟩)
      (fun p hp => ?_)
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (isNegPlaqCube_ref_iff (refPlaqCube p)).mp (by rw [refPlaqCube_invol]; exact (Finset.mem_filter.mp hp).2)⟩
    · have hge : n ≤ ((refPlaqCube p).2.2.1 3).1 := by
        have hP := (isNegPlaqCube_ref_iff (refPlaqCube p)).mp (by rw [refPlaqCube_invol]; exact (Finset.mem_filter.mp hp).2)
        rcases hP with ⟨_, hlt⟩ | ⟨_, hle⟩ <;> omega
      unfold linkWeight
      rw [← plaqHol4D_eq_of_nonnegPlaq (uM1 := uP) (uM2 := fun _ => 1) hge, ← reflect_mergeSiteCube, suNReTr_plaq_reflectCube]
  rw [hP0, hPP, hPM]
lemma site_os_reflection_positivity_cube (β : ℝ) {F : Config4D N (centeredBox n).L → ℝ} (hCont : Continuous F)
    (hDep : ∀ u0 uP uM1 uM2, F (mergeSiteCube u0 uP uM1) = F (mergeSiteCube u0 uP uM2)) :
    0 ≤ ∫ U, F (reflectConfigCube U) * F U * boltzmann4D N β U ∂(μConfig4D N (centeredBox n).L) := by
  obtain ⟨W0, Wpos, hW0pos, hW0c, hWpc, hSplit⟩ := boltzmann4D_site_split (N := N) (n := n) β
  let f : ZeroConfigCube N n → PosConfigCube N n → ℝ := fun u0 uP => F (mergeSiteCube u0 uP (fun _ => 1))
  have hfc : Continuous (fun q : ZeroConfigCube N n × PosConfigCube N n => f q.1 q.2) :=
    hCont.comp (mergeSiteCube_cont.comp (continuous_fst.prodMk (continuous_snd.prodMk (continuous_const (y := fun _ => (1 : CompactSU N))))))
  have hGint : Integrable (fun t : ZeroConfigCube N n × PosConfigCube N n × PosConfigCube N n =>
      W0 t.1 * ((f t.1 t.2.1 * Wpos t.1 t.2.1) * (f t.1 t.2.2 * Wpos t.1 t.2.2)))
      ((muZeroCube N n).prod ((muPosCube N n).prod (muPosCube N n))) :=
    ((hW0c.comp continuous_fst).mul (((hfc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).mul
      (hWpc.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))).mul
      ((hfc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).mul
      (hWpc.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hMap := (measurePreserving_mergeSiteCube (N := N) (n := n)).map_eq
  rw [← hMap, integral_map (f := fun U => F (reflectConfigCube U) * F U * boltzmann4D N β U)
    (mergeSiteCube_cont (N := N) (n := n)).measurable.aemeasurable
    (((hCont.comp reflectConfigCube_continuous).mul hCont).mul (continuous_boltzmann4D_cube β)).aestronglyMeasurable]
  have hEq : ∀ t : ZeroConfigCube N n × PosConfigCube N n × PosConfigCube N n,
      F (reflectConfigCube (mergeSiteCube t.1 t.2.1 t.2.2)) * F (mergeSiteCube t.1 t.2.1 t.2.2) * boltzmann4D N β (mergeSiteCube t.1 t.2.1 t.2.2) =
        W0 t.1 * ((f t.1 t.2.1 * Wpos t.1 t.2.1) * (f t.1 t.2.2 * Wpos t.1 t.2.2)) := fun ⟨u0, uP, uM⟩ => by
    rw [reflect_mergeSiteCube, hDep u0 uM uP (fun _ => 1), hDep u0 uP uM (fun _ => 1), hSplit]; dsimp only [f]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall hEq), integral_prod _ hGint]
  refine integral_nonneg fun u0 => ?_
  have hIn : Integrable (fun q : PosConfigCube N n × PosConfigCube N n => (f u0 q.1 * Wpos u0 q.1) * (f u0 q.2 * Wpos u0 q.2))
      ((muPosCube N n).prod (muPosCube N n)) :=
    (((hfc.comp (continuous_const.prodMk continuous_fst)).mul (hWpc.comp (continuous_const.prodMk continuous_fst))).mul
      ((hfc.comp (continuous_const.prodMk continuous_snd)).mul (hWpc.comp (continuous_const.prodMk continuous_snd)))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  dsimp only; rw [integral_const_mul, integral_prod _ hIn]; simp_rw [integral_const_mul]; rw [integral_mul_const, ← sq]
  exact mul_nonneg (hW0pos u0).le (sq_nonneg _)

/-- **Finite-Volume Site-Plane OS Reflection Positivity on `centeredBox n`:** holds for ALL
`N : ℕ`, `n : ℕ`, and `β : ℝ` on arbitrary finite linear combinations of positive-time plaquettes
inside `centeredBox n` (both uncentered `twoPlaqExpectBulkSUN` and connected `connPlaqCorrBulkSUN`). -/
theorem os_reflection_positivity_cube {ι : Type*} (s : Finset ι) (p : ι → PosTimePlaqZ4) (c : ι → ℝ) (β : ℝ)
    (hIn : ∀ i ∈ s, (p i).1 ∈ boxPlaqsZ4 (centeredBox n).lo (centeredBox n).L) :
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * twoPlaqExpectBulkSUN N (centeredBox n) (timeReflectPlaq (p i).1) (p j).1 β ∧
    0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j * connPlaqCorrBulkSUN N (centeredBox n) (timeReflectPlaq (p i).1) (p j).1 β := by
  have hZpos : 0 < SUND4Coupled.partitionFn4D N (centeredBox n).L β := SUND4Coupled.partitionFn4D_pos N (centeredBox n).L β
  have hObsDep : ∀ i ∈ s, ∀ u0 uP uM1 uM2,
      plaqObsZ4 N (p i).1 (extendBoxSUN (centeredBox n).lo (mergeSiteCube u0 uP uM1)) =
        plaqObsZ4 N (p i).1 (extendBoxSUN (centeredBox n).lo (mergeSiteCube u0 uP uM2)) := fun i hi u0 uP uM1 uM2 => by
    rcases Finset.mem_map.mp (hIn i hi) with ⟨q, _, hq⟩
    have hge : n ≤ (q.2.2.1 3).1 := by
      have h0 : (0 : ℤ) ≤ (p i).1.2 3 := (p i).2
      rw [← hq, embedPlaqZ4_snd] at h0; simp only [embedSiteZ4, centeredBox] at h0; omega
    rw [← hq, plaqObsZ4_extendBoxSUN, plaqObsZ4_extendBoxSUN, SUND4Gap.plaqObs4D, SUND4Gap.plaqObs4D, plaqHol4D_eq_of_nonnegPlaq hge]
  have hObsCont : ∀ q : PlaqZ4, Continuous (fun U : Config4D N (centeredBox n).L => plaqObsZ4 N q (extendBoxSUN (centeredBox n).lo U)) :=
    fun q => ((suNReTr_continuous N).comp (continuous_plaqHolSUNZ4_extendBoxSUN _ q)).div_const _
  have hBcont := continuous_boltzmann4D_cube (N := N) (n := n) β
  have hInt : ∀ (a : ι → ℝ) (i j : ι), Integrable (fun U : Config4D N (centeredBox n).L =>
      (c i * (plaqObsZ4 N (timeReflectPlaq (p i).1) (extendBoxSUN (centeredBox n).lo U) - a i)) *
      (c j * (plaqObsZ4 N (p j).1 (extendBoxSUN (centeredBox n).lo U) - a j)) * boltzmann4D N β U) (μConfig4D N (centeredBox n).L) := fun a i j =>
    (((continuous_const.mul ((hObsCont _).sub continuous_const)).mul (continuous_const.mul ((hObsCont _).sub continuous_const))).mul hBcont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hStep : ∀ a : ι → ℝ, 0 ≤ ∑ i ∈ s, ∑ j ∈ s, c i * c j *
      ((∫ U, (plaqObsZ4 N (timeReflectPlaq (p i).1) (extendBoxSUN (centeredBox n).lo U) - a i) *
        (plaqObsZ4 N (p j).1 (extendBoxSUN (centeredBox n).lo U) - a j) * boltzmann4D N β U ∂(μConfig4D N (centeredBox n).L)) /
        SUND4Coupled.partitionFn4D N (centeredBox n).L β) := fun a => by
    let F : Config4D N (centeredBox n).L → ℝ := fun U => ∑ i ∈ s, c i * (plaqObsZ4 N (p i).1 (extendBoxSUN (centeredBox n).lo U) - a i)
    have hNonneg := div_nonneg (site_os_reflection_positivity_cube (N := N) (n := n) (F := F) β
      (continuous_finsetSum _ fun i _ => continuous_const.mul ((hObsCont _).sub continuous_const))
      (fun u0 uP uM1 uM2 => Finset.sum_congr rfl fun i hi => by rw [hObsDep i hi u0 uP uM1 uM2])) hZpos.le
    have hExpand : ∫ U, F (reflectConfigCube U) * F U * boltzmann4D N β U ∂(μConfig4D N (centeredBox n).L) =
        ∑ i ∈ s, ∑ j ∈ s, c i * c j * ∫ U, (plaqObsZ4 N (timeReflectPlaq (p i).1) (extendBoxSUN (centeredBox n).lo U) - a i) *
          (plaqObsZ4 N (p j).1 (extendBoxSUN (centeredBox n).lo U) - a j) * boltzmann4D N β U ∂(μConfig4D N (centeredBox n).L) := by
      have hPt : ∀ U, F (reflectConfigCube U) * F U * boltzmann4D N β U =
          ∑ i ∈ s, ∑ j ∈ s, (c i * (plaqObsZ4 N (timeReflectPlaq (p i).1) (extendBoxSUN (centeredBox n).lo U) - a i)) *
            (c j * (plaqObsZ4 N (p j).1 (extendBoxSUN (centeredBox n).lo U) - a j)) * boltzmann4D N β U := fun U => by
        have hFref : F (reflectConfigCube U) = ∑ i ∈ s, c i * (plaqObsZ4 N (timeReflectPlaq (p i).1) (extendBoxSUN (centeredBox n).lo U) - a i) :=
          Finset.sum_congr rfl fun i hi => by rw [plaqObsZ4_reflectCube U (hIn i hi)]
        rw [hFref, Finset.sum_mul, Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [integral_congr_ae (Filter.Eventually.of_forall hPt),
        integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hInt a i j]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [integral_finsetSum _ fun j _ => hInt a i j]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun U => by ring)
    rw [hExpand, Finset.sum_div] at hNonneg
    refine hNonneg.trans_eq (Finset.sum_congr rfl fun i _ => ?_); rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _ => by ring
  refine ⟨?_, ?_⟩
  · refine (hStep (fun _ => 0)).trans_eq (Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => ?_)
    have hSub : ({timeReflectPlaq (p i).1, (p j).1} : Finset PlaqZ4) ⊆ boxPlaqsZ4 (centeredBox n).lo (centeredBox n).L :=
      Finset.insert_subset_iff.mpr ⟨timeReflectPlaq_mem_cube (hIn i hi), Finset.singleton_subset_iff.mpr (hIn j hj)⟩
    unfold twoPlaqExpectBulkSUN obsExpectBulkSUN; rw [if_pos hSub]; simp only [sub_zero]
  · refine (hStep (fun i => plaqExpectBulkSUN N (centeredBox n) (p i).1 β)).trans_eq
      (Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun j hj => congrArg (c i * c j * ·) ?_)
    set m_i := plaqExpectBulkSUN N (centeredBox n) (p i).1 β; set m_j := plaqExpectBulkSUN N (centeredBox n) (p j).1 β
    have hSub1 : ({timeReflectPlaq (p i).1} : Finset PlaqZ4) ⊆ boxPlaqsZ4 (centeredBox n).lo (centeredBox n).L := Finset.singleton_subset_iff.mpr (timeReflectPlaq_mem_cube (hIn i hi))
    have hSub2 : ({(p j).1} : Finset PlaqZ4) ⊆ boxPlaqsZ4 (centeredBox n).lo (centeredBox n).L := Finset.singleton_subset_iff.mpr (hIn j hj)
    have hSub12 : ({timeReflectPlaq (p i).1, (p j).1} : Finset PlaqZ4) ⊆ boxPlaqsZ4 (centeredBox n).lo (centeredBox n).L := Finset.insert_subset_iff.mpr ⟨timeReflectPlaq_mem_cube (hIn i hi), hSub2⟩
    let f12 : Config4D N (centeredBox n).L → ℝ := fun U => (plaqObsZ4 N (timeReflectPlaq (p i).1) (extendBoxSUN (centeredBox n).lo U) * plaqObsZ4 N (p j).1 (extendBoxSUN (centeredBox n).lo U)) * boltzmann4D N β U
    let f1 : Config4D N (centeredBox n).L → ℝ := fun U => plaqObsZ4 N (timeReflectPlaq (p i).1) (extendBoxSUN (centeredBox n).lo U) * boltzmann4D N β U
    let f2 : Config4D N (centeredBox n).L → ℝ := fun U => plaqObsZ4 N (p j).1 (extendBoxSUN (centeredBox n).lo U) * boltzmann4D N β U
    have hE1 : (∫ U, f1 U ∂(μConfig4D N (centeredBox n).L)) / SUND4Coupled.partitionFn4D N (centeredBox n).L β = m_i := by
      unfold m_i; rw [← plaqExpectBulkSUN_reflectCube N n (hIn i hi) β]; unfold plaqExpectBulkSUN obsExpectBulkSUN; rw [if_pos hSub1]
    have hE2 : (∫ U, f2 U ∂(μConfig4D N (centeredBox n).L)) / SUND4Coupled.partitionFn4D N (centeredBox n).L β = m_j := by unfold m_j plaqExpectBulkSUN obsExpectBulkSUN; rw [if_pos hSub2]
    have hE12 : (∫ U, f12 U ∂(μConfig4D N (centeredBox n).L)) / SUND4Coupled.partitionFn4D N (centeredBox n).L β = twoPlaqExpectBulkSUN N (centeredBox n) (timeReflectPlaq (p i).1) (p j).1 β := by
      unfold twoPlaqExpectBulkSUN obsExpectBulkSUN; rw [if_pos hSub12]
    have hI12 : Integrable f12 (μConfig4D N (centeredBox n).L) := (((hObsCont (timeReflectPlaq (p i).1)).mul (hObsCont (p j).1)).mul hBcont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hI1 : Integrable f1 (μConfig4D N (centeredBox n).L) := ((hObsCont (timeReflectPlaq (p i).1)).mul hBcont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hI2 : Integrable f2 (μConfig4D N (centeredBox n).L) := ((hObsCont (p j).1).mul hBcont).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hIZ : Integrable (boltzmann4D (L := (centeredBox n).L) N β) (μConfig4D N (centeredBox n).L) := hBcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hSplitInt : ∫ U, (plaqObsZ4 N (timeReflectPlaq (p i).1) (extendBoxSUN (centeredBox n).lo U) - m_i) *
        (plaqObsZ4 N (p j).1 (extendBoxSUN (centeredBox n).lo U) - m_j) * boltzmann4D N β U ∂(μConfig4D N (centeredBox n).L) =
        (∫ U, f12 U ∂(μConfig4D N (centeredBox n).L)) - m_j * (∫ U, f1 U ∂(μConfig4D N (centeredBox n).L)) -
        m_i * (∫ U, f2 U ∂(μConfig4D N (centeredBox n).L)) + m_i * m_j * SUND4Coupled.partitionFn4D N (centeredBox n).L β := by
      have hPt : ∀ U : Config4D N (centeredBox n).L, (plaqObsZ4 N (timeReflectPlaq (p i).1) (extendBoxSUN (centeredBox n).lo U) - m_i) *
          (plaqObsZ4 N (p j).1 (extendBoxSUN (centeredBox n).lo U) - m_j) * boltzmann4D N β U =
          (((f12 - fun U => m_j * f1 U) - fun U => m_i * f2 U) U) + (m_i * m_j) * boltzmann4D N β U := fun U => by simp only [Pi.sub_apply, f12, f1, f2]; ring
      rw [integral_congr_ae (Filter.Eventually.of_forall hPt),
        integral_add ((hI12.sub (hI1.const_mul m_j)).sub (hI2.const_mul m_i)) (hIZ.const_mul (m_i * m_j)),
        show ∫ U, ((f12 - fun U => m_j * f1 U) - fun U => m_i * f2 U) U ∂(μConfig4D N (centeredBox n).L) =
          (∫ U, (f12 - fun U => m_j * f1 U) U ∂(μConfig4D N (centeredBox n).L)) - ∫ U, m_i * f2 U ∂(μConfig4D N (centeredBox n).L) from
            integral_sub (hI12.sub (hI1.const_mul m_j)) (hI2.const_mul m_i),
        show ∫ U, (f12 - fun U => m_j * f1 U) U ∂(μConfig4D N (centeredBox n).L) =
          (∫ U, f12 U ∂(μConfig4D N (centeredBox n).L)) - ∫ U, m_j * f1 U ∂(μConfig4D N (centeredBox n).L) from
            integral_sub hI12 (hI1.const_mul m_j),
        integral_const_mul, integral_const_mul, integral_const_mul]; rfl
    rw [hSplitInt, add_div, sub_div, sub_div, mul_div_assoc, mul_div_assoc, mul_div_cancel_right₀ _ hZpos.ne', hE12, hE1, hE2]
    unfold connPlaqCorrBulkSUN; rw [plaqExpectBulkSUN_reflectCube N n (hIn i hi) β]; ring
end SiteSplitCube
end
end EverythingIsALie.LatticeGauge.SUND4OSBulk
