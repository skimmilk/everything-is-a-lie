/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.SUN.D4TransferKernel

/-!
# All-Rank 4D Finite-Volume `SU(N)` Lattice Osterwalder–Schrader Reflection Positivity

Generalizes the 4D finite-volume `SU(2)` Osterwalder–Schrader reflection-positivity theorem
(`LatticeSU2D4ReflectionPositivity`) to **every `CompactSU N`** (`N : ℕ`, in particular `N ≥ 2`
and `SU(3)` QCD) on the symmetric 4D slab `symL4 Lx Ly Lz T = ![Lx, Ly, Lz, 2 * T + 1]`:

1. **4D `SU(N)` Product Haar Measure & Wilson Action:** `SUNConfig4D N L`, `suNConfigMeasure4D N L`,
   `suNGaugeAct4D`, `plaqSUN_4D`, `wilsonActionSUN_4D`, `wilsonBoltzmannSUN_4D N β`, gauge
   invariance, and strict positivity of the partition function `partitionFnSUN4D_pos`.
2. **Link-Plane Reflection & Temporal-Gauge Factorization:** `reflectConfigSUN4D`,
   `wilsonBoltzmannSUN_4D_reflect`, `measurePreserving_reflectConfigSUN4D`, `mergeConfigSUN4D`,
   and exact positive-half / crossing-plaquette splitting `wilsonBoltzmannSUN_4D_split`.
3. **All-Rank 4D `SU(N)` OS Reflection Positivity:** `osExpectSUN_4D N β`, symmetry
   `osExpectSUN_4D_symm`, normalization `osExpectSUN_4D_const_one`, and
   `suN_4d_os_reflection_positivity`: `0 ≤ osExpectSUN_4D N β F F` for every `N : ℕ`, every
   `β ≥ 0`, and every continuous observable `F` supported strictly on `t ≥ T + 1`.

**Scope boundary:** Strictly finite 4D lattices `symL4 Lx Ly Lz T`. The 4D thermodynamic limit,
continuum scaling `β → ∞`, infinite-volume OS reconstruction, and 4D Yang–Mills mass gap remain open.
-/

namespace EverythingIsALie.LatticeGauge.SUND4
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open EverythingIsALie.LatticeGauge EverythingIsALie.LatticeGauge.SU2D4 EverythingIsALie.Lie MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

/-! ### 1. 4D `SU(N)` Product Haar Measure, Plaquette Holonomy & Wilson Boltzmann Weight -/

abbrev SUNConfig4D (N : ℕ) (L : Fin 4 → ℕ) := SU2Link4D L → CompactSU N

/-- Normalized 4D product Haar probability measure on `SU(N)` link configurations. -/
def suNConfigMeasure4D (N : ℕ) (L : Fin 4 → ℕ) : Measure (SUNConfig4D N L) :=
  Measure.pi (fun _ : SU2Link4D L => suNHaarMeasure N)

instance instIsProbabilityMeasure_suNConfigMeasure4D (N : ℕ) (L : Fin 4 → ℕ) :
    IsProbabilityMeasure (suNConfigMeasure4D N L) := by unfold suNConfigMeasure4D; infer_instance

def suNGaugeAct4D {N : ℕ} {L : Fin 4 → ℕ} (g : Site4D L → CompactSU N) (U : SUNConfig4D N L) :
    SUNConfig4D N L := fun e => g (linkSrc4D e) * U e * (g (linkDst4D e))⁻¹

def plaqSUN_4D {N : ℕ} {L : Fin 4 → ℕ} (U : SUNConfig4D N L) (p : Plaq4D L) : CompactSU N :=
  let μ := p.1.1.1; let ν := p.1.1.2; let hμν : μ < ν := p.1.2
  let v := p.2.1; let hμ : (v μ).1 < L μ := p.2.2.1; let hν : (v ν).1 < L ν := p.2.2.2
  U (mkLink4D v μ hμ) * U (mkLink4D (step4D v μ hμ) ν (by rw [step4D_apply_ne v hμ (ne_of_gt hμν)]; exact hν)) *
  (U (mkLink4D (step4D v ν hν) μ (by rw [step4D_apply_ne v hν (ne_of_lt hμν)]; exact hμ)))⁻¹ * (U (mkLink4D v ν hν))⁻¹

theorem plaqSUN_4D_continuous {N : ℕ} {L : Fin 4 → ℕ} (p : Plaq4D L) :
    Continuous (fun U : SUNConfig4D N L => plaqSUN_4D U p) := by
  rcases p with ⟨⟨⟨μ, ν⟩, hμν⟩, ⟨v, hμ, hν⟩⟩
  let e1 : SU2Link4D L := mkLink4D v μ hμ; let e2 : SU2Link4D L := mkLink4D (step4D v μ hμ) ν (by rw [step4D_apply_ne v hμ (ne_of_gt hμν)]; exact hν)
  let e3 : SU2Link4D L := mkLink4D (step4D v ν hν) μ (by rw [step4D_apply_ne v hν (ne_of_lt hμν)]; exact hμ); let e4 : SU2Link4D L := mkLink4D v ν hν
  change Continuous (fun U : SUNConfig4D N L => U e1 * U e2 * (U e3)⁻¹ * (U e4)⁻¹)
  exact (((continuous_apply e1).mul (continuous_apply e2)).mul (continuous_apply e3).inv).mul (continuous_apply e4).inv

theorem plaqSUN_4D_gauge_covariant {N : ℕ} {L : Fin 4 → ℕ} (g : Site4D L → CompactSU N) (U : SUNConfig4D N L) (p : Plaq4D L) :
    plaqSUN_4D (suNGaugeAct4D g U) p = g (plaqBase4D p) * plaqSUN_4D U p * (g (plaqBase4D p))⁻¹ := by
  rcases p with ⟨⟨⟨μ, ν⟩, hμν⟩, ⟨v, hμ, hν⟩⟩
  simp only [plaqSUN_4D, plaqBase4D, suNGaugeAct4D, linkSrc4D, linkDst4D, mkLink4D]; rw [step4D_comm v (ne_of_lt hμν) hμ hν]; group

def wilsonActionSUN_4D (N : ℕ) {L : Fin 4 → ℕ} (U : SUNConfig4D N L) : ℝ := ∑ p : Plaq4D L, suNReTr N (plaqSUN_4D U p)
def wilsonBoltzmannSUN_4D (N : ℕ) {L : Fin 4 → ℕ} (β : ℝ) (U : SUNConfig4D N L) : ℝ := Real.exp (β * wilsonActionSUN_4D N U)
def partitionFnSUN4D (N : ℕ) (L : Fin 4 → ℕ) (β : ℝ) : ℝ := ∫ U, wilsonBoltzmannSUN_4D N β U ∂(suNConfigMeasure4D N L)
theorem wilsonBoltzmannSUN_4D_pos (N : ℕ) {L : Fin 4 → ℕ} (β : ℝ) (U : SUNConfig4D N L) : 0 < wilsonBoltzmannSUN_4D N β U := Real.exp_pos _
theorem wilsonBoltzmannSUN_4D_continuous (N : ℕ) {L : Fin 4 → ℕ} (β : ℝ) : Continuous (wilsonBoltzmannSUN_4D (L := L) N β) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ => (suNReTr_continuous N).comp (plaqSUN_4D_continuous p)))
theorem wilsonBoltzmannSUN_4D_gauge_invariant (N : ℕ) {L : Fin 4 → ℕ} (β : ℝ) (g : Site4D L → CompactSU N) (U : SUNConfig4D N L) :
    wilsonBoltzmannSUN_4D N β (suNGaugeAct4D g U) = wilsonBoltzmannSUN_4D N β U := by
  simp only [wilsonBoltzmannSUN_4D, wilsonActionSUN_4D, plaqSUN_4D_gauge_covariant, suNReTr_conj]

/-- Strict positivity of the 4D `SU(N)` partition function `Z_N(L, β) > 0`. -/
theorem partitionFnSUN4D_pos (N : ℕ) (L : Fin 4 → ℕ) (β : ℝ) : 0 < partitionFnSUN4D N L β := by
  have hge : ∀ U : SUNConfig4D N L, Real.exp (-(|β| * ((N : ℝ) * (Fintype.card (Plaq4D L) : ℝ)))) ≤ wilsonBoltzmannSUN_4D N β U := fun U => by
    apply Real.exp_le_exp.mpr
    have hsum : |wilsonActionSUN_4D N U| ≤ (N : ℝ) * (Fintype.card (Plaq4D L) : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ => abs_suNReTr_le N (plaqSUN_4D U p)).trans_eq (by simp [mul_comm]))
    have hmul : |β * wilsonActionSUN_4D N U| ≤ |β| * ((N : ℝ) * (Fintype.card (Plaq4D L) : ℝ)) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left hsum (abs_nonneg β)
    linarith [(abs_le.mp hmul).1]
  exact lt_of_lt_of_le (Real.exp_pos _) <|
    (show Real.exp (-(|β| * ((N : ℝ) * (Fintype.card (Plaq4D L) : ℝ)))) = ∫ _U : SUNConfig4D N L, _ ∂(suNConfigMeasure4D N L) by simp).trans_le
      (integral_mono (integrable_const _) (integrable_of_continuous_compact (wilsonBoltzmannSUN_4D_continuous N β)) hge)

/-! ### 2. Link-Plane Reflection, Temporal-Gauge Splitting & OS Reflection Positivity -/

private lemma mp_pi_coordwise_suN {N : ℕ} {α : Type*} [Fintype α] (φ : α → CompactSU N → CompactSU N)
    (hφ : ∀ a, MeasurePreserving (φ a) (suNHaarMeasure N) (suNHaarMeasure N)) :
    MeasurePreserving (fun (U : α → CompactSU N) a => φ a (U a))
      (Measure.pi fun _ : α => suNHaarMeasure N) (Measure.pi fun _ : α => suNHaarMeasure N) := by
  have hm : Measurable (fun (U : α → CompactSU N) a => φ a (U a)) := measurable_pi_lambda _ fun a => (hφ a).measurable.comp (measurable_pi_apply a)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),
    show (fun (U : α → CompactSU N) a => φ a (U a)) ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun a => φ a ⁻¹' s a) from by ext U; simp [Set.mem_pi], Measure.pi_pi]
  exact Finset.prod_congr rfl fun a _ => (hφ a).measure_preimage (hs a).nullMeasurableSet

section ReflectionPositivitySUN4D
variable {N Lx Ly Lz T : ℕ}

private lemma ne3_lt {μ ν : Fin 4} (hlt : μ < ν) : μ ≠ 3 := fun h => by subst h; exact absurd hlt (not_lt.mpr (Fin.le_last ν))
private lemma site_t_le (v : Site4D (symL4 Lx Ly Lz T)) : (v 3).1 ≤ 2 * T + 1 := by have h : (v 3).1 < 2 * T + 2 := (v 3).2; omega
private lemma refSite_3 (v : Site4D (symL4 Lx Ly Lz T)) : (reflectSite4D v 3).1 = 2 * T + 1 - (v 3).1 := by unfold reflectSite4D; rw [Function.update_self]
private lemma refSite_ne (v : Site4D (symL4 Lx Ly Lz T)) {μ : Fin 4} (h : μ ≠ 3) : reflectSite4D v μ = v μ := Function.update_of_ne h _ v
private lemma refEdge_3 (v : Site4D (symL4 Lx Ly Lz T)) (ht : (v 3).1 < symL4 Lx Ly Lz T 3) : (reflectTimeEdge4D v ht 3).1 = 2 * T - (v 3).1 := by unfold reflectTimeEdge4D; rw [Function.update_self]
private lemma refEdge_ne (v : Site4D (symL4 Lx Ly Lz T)) (ht : (v 3).1 < symL4 Lx Ly Lz T 3) {μ : Fin 4} (h : μ ≠ 3) : reflectTimeEdge4D v ht μ = v μ := Function.update_of_ne h _ v
private lemma refEdge_lt (v : Site4D (symL4 Lx Ly Lz T)) (ht : (v 3).1 < symL4 Lx Ly Lz T 3) : (reflectTimeEdge4D v ht 3).1 < symL4 Lx Ly Lz T 3 := by
  have ht' : (v 3).1 < 2 * T + 1 := ht; rw [refEdge_3]; show 2 * T - (v 3).1 < 2 * T + 1; omega
private lemma refEdge_invol (v : Site4D (symL4 Lx Ly Lz T)) (ht : (v 3).1 < symL4 Lx Ly Lz T 3) : reflectTimeEdge4D (reflectTimeEdge4D v ht) (refEdge_lt v ht) = v := by
  have ht' : (v 3).1 < 2 * T + 1 := ht; funext ρ; by_cases h : ρ = 3
  · subst h; apply Fin.ext; simp only [refEdge_3]; omega
  · simp [refEdge_ne, h]
private lemma refSite_step_ne (v : Site4D (symL4 Lx Ly Lz T)) {μ : Fin 4} (hμ3 : μ ≠ 3) (hμ : (v μ).1 < symL4 Lx Ly Lz T μ) :
    reflectSite4D (step4D v μ hμ) = step4D (reflectSite4D v) μ (by simpa [refSite_ne, hμ3] using hμ) := by
  funext ρ; by_cases h3 : ρ = 3
  · subst h3; apply Fin.ext; simp [refSite_3, step4D_apply_ne _ _ hμ3.symm]
  · by_cases hρ : ρ = μ
    · subst hρ; apply Fin.ext; simp [refSite_ne, step4D_apply_self, h3]
    · simp [refSite_ne, step4D_apply_ne _ _ hρ, h3]
private lemma refEdge_step_ne (v : Site4D (symL4 Lx Ly Lz T)) {μ : Fin 4} (hμ3 : μ ≠ 3) (hμ : (v μ).1 < symL4 Lx Ly Lz T μ) (hν : (v 3).1 < symL4 Lx Ly Lz T 3) :
    reflectTimeEdge4D (step4D v μ hμ) (by rw [step4D_apply_ne _ _ hμ3.symm]; exact hν) = step4D (reflectTimeEdge4D v hν) μ (by simpa [refEdge_ne, hμ3] using hμ) := by
  funext ρ; by_cases h3 : ρ = 3
  · subst h3; apply Fin.ext; simp [refEdge_3, step4D_apply_ne _ _ hμ3.symm]
  · by_cases hρ : ρ = μ
    · subst hρ; apply Fin.ext; simp [refEdge_ne, step4D_apply_self, h3]
    · simp [refEdge_ne, step4D_apply_ne _ _ hρ, h3]
private lemma refSite_eq_step_time (v : Site4D (symL4 Lx Ly Lz T)) (ht : (v 3).1 < symL4 Lx Ly Lz T 3) :
    reflectSite4D v = step4D (reflectTimeEdge4D v ht) 3 (refEdge_lt v ht) ∧ reflectSite4D (step4D v 3 ht) = reflectTimeEdge4D v ht := by
  have ht' : (v 3).1 < 2 * T + 1 := ht; refine ⟨funext fun ρ => ?_, funext fun ρ => ?_⟩ <;> by_cases h3 : ρ = 3
  · subst h3; apply Fin.ext; simp only [refSite_3, step4D_apply_self, refEdge_3]; omega
  · simp [step4D_apply_ne _ _ h3, refSite_ne, refEdge_ne, h3]
  · subst h3; apply Fin.ext; simp only [refSite_3, step4D_apply_self, refEdge_3]; omega
  · simp [step4D_apply_ne _ _ h3, refSite_ne, refEdge_ne, h3]

private def refLinkFun (e : SU2Link4D (symL4 Lx Ly Lz T)) : SU2Link4D (symL4 Lx Ly Lz T) :=
  if h3 : e.1 = 3 then ⟨3, ⟨reflectTimeEdge4D e.2.1 (h3 ▸ e.2.2), refEdge_lt e.2.1 (h3 ▸ e.2.2)⟩⟩ else ⟨e.1, ⟨reflectSite4D e.2.1, by simpa [refSite_ne, h3] using e.2.2⟩⟩
private lemma refLinkFun_3 {v : Site4D (symL4 Lx Ly Lz T)} {ht : (v 3).1 < symL4 Lx Ly Lz T 3} : refLinkFun ⟨3, ⟨v, ht⟩⟩ = ⟨3, ⟨reflectTimeEdge4D v ht, refEdge_lt v ht⟩⟩ := by unfold refLinkFun; rw [dif_pos rfl]
private lemma refLinkFun_sp {μ : Fin 4} (h3 : μ ≠ 3) {v : Site4D (symL4 Lx Ly Lz T)} {hμ : (v μ).1 < symL4 Lx Ly Lz T μ} : refLinkFun ⟨μ, ⟨v, hμ⟩⟩ = ⟨μ, ⟨reflectSite4D v, by simpa [refSite_ne, h3] using hμ⟩⟩ := by unfold refLinkFun; rw [dif_neg h3]
private lemma refLinkFun_invol (e : SU2Link4D (symL4 Lx Ly Lz T)) : refLinkFun (refLinkFun e) = e := by
  rcases e with ⟨μ, ⟨v, hμ⟩⟩; by_cases h3 : μ = 3
  · subst h3; rw [refLinkFun_3, refLinkFun_3]; exact mkLink4D_congr (refEdge_invol v hμ) 3 _ _
  · rw [refLinkFun_sp h3, refLinkFun_sp h3]; exact mkLink4D_congr (reflectSite4D_invol v) μ _ _
private def refLinkE : SU2Link4D (symL4 Lx Ly Lz T) ≃ SU2Link4D (symL4 Lx Ly Lz T) := ⟨refLinkFun, refLinkFun, refLinkFun_invol, refLinkFun_invol⟩
@[simp] private lemma refLinkE_invol (e : SU2Link4D (symL4 Lx Ly Lz T)) : refLinkE (refLinkE e) = e := refLinkE.left_inv e
private lemma refLinkE_3 {v : Site4D (symL4 Lx Ly Lz T)} {ht : (v 3).1 < symL4 Lx Ly Lz T 3} : refLinkE ⟨3, ⟨v, ht⟩⟩ = ⟨3, ⟨reflectTimeEdge4D v ht, refEdge_lt v ht⟩⟩ := refLinkFun_3
private lemma refLinkE_sp {μ : Fin 4} (h3 : μ ≠ 3) {v : Site4D (symL4 Lx Ly Lz T)} {hμ : (v μ).1 < symL4 Lx Ly Lz T μ} : refLinkE ⟨μ, ⟨v, hμ⟩⟩ = ⟨μ, ⟨reflectSite4D v, by simpa [refSite_ne, h3] using hμ⟩⟩ := refLinkFun_sp h3
@[simp] private lemma refLinkE_fst (e : SU2Link4D (symL4 Lx Ly Lz T)) : (refLinkE e).1 = e.1 := by
  rcases e with ⟨μ, ⟨v, hμ⟩⟩; by_cases h3 : μ = 3
  · subst h3; rw [refLinkE_3]
  · rw [refLinkE_sp h3]

private def refPlaqFun : Plaq4D (symL4 Lx Ly Lz T) → Plaq4D (symL4 Lx Ly Lz T)
  | ⟨⟨(μ, ν), hμν⟩, ⟨v, hμ, hν⟩⟩ =>
    if h3 : ν = 3 then let hν' : (v 3).1 < symL4 Lx Ly Lz T 3 := h3 ▸ hν
      ⟨⟨(μ, ν), hμν⟩, ⟨reflectTimeEdge4D v hν', by simpa [refEdge_ne, ne3_lt hμν] using hμ, h3 ▸ refEdge_lt v hν'⟩⟩
    else ⟨⟨(μ, ν), hμν⟩, ⟨reflectSite4D v, by simpa [refSite_ne, ne3_lt hμν] using hμ, by simpa [refSite_ne, h3] using hν⟩⟩
private lemma refPlaqFun_invol (p : Plaq4D (symL4 Lx Ly Lz T)) : refPlaqFun (refPlaqFun p) = p := by
  rcases p with ⟨⟨⟨μ, ν⟩, hμν⟩, ⟨v, hμ, hν⟩⟩; dsimp only at hμ hν; by_cases h3 : ν = 3
  · subst h3
    have hs : ∀ (w : Site4D (symL4 Lx Ly Lz T)) (hw1 : (w μ).1 < symL4 Lx Ly Lz T μ) (hw2 : (w 3).1 < symL4 Lx Ly Lz T 3),
        refPlaqFun ⟨⟨(μ, 3), hμν⟩, ⟨w, hw1, hw2⟩⟩ = ⟨⟨(μ, 3), hμν⟩, ⟨reflectTimeEdge4D w hw2, by simpa [refEdge_ne, ne3_lt hμν] using hw1, refEdge_lt w hw2⟩⟩ :=
      fun _ _ _ => by unfold refPlaqFun; dsimp only; rw [dif_pos rfl]
    rw [hs v hμ hν, hs (reflectTimeEdge4D v hν) (by simpa [refEdge_ne, ne3_lt hμν] using hμ) (refEdge_lt v hν)]; exact Sigma.ext rfl (heq_of_eq (Subtype.ext (refEdge_invol v hν)))
  · have hs : ∀ (w : Site4D (symL4 Lx Ly Lz T)) (hw1 : (w μ).1 < symL4 Lx Ly Lz T μ) (hw2 : (w ν).1 < symL4 Lx Ly Lz T ν),
        refPlaqFun ⟨⟨(μ, ν), hμν⟩, ⟨w, hw1, hw2⟩⟩ = ⟨⟨(μ, ν), hμν⟩, ⟨reflectSite4D w, by simpa [refSite_ne, ne3_lt hμν] using hw1, by simpa [refSite_ne, h3] using hw2⟩⟩ :=
      fun _ _ _ => by unfold refPlaqFun; dsimp only; rw [dif_neg h3]
    rw [hs v hμ hν, hs (reflectSite4D v) (by simpa [refSite_ne, ne3_lt hμν] using hμ) (by simpa [refSite_ne, h3] using hν)]; exact Sigma.ext rfl (heq_of_eq (Subtype.ext (reflectSite4D_invol v)))
private def refPlaqE : Plaq4D (symL4 Lx Ly Lz T) ≃ Plaq4D (symL4 Lx Ly Lz T) := ⟨refPlaqFun, refPlaqFun, refPlaqFun_invol, refPlaqFun_invol⟩
private lemma refPlaqE_invol (p : Plaq4D (symL4 Lx Ly Lz T)) : refPlaqE (refPlaqE p) = p := refPlaqE.left_inv p

/-- Link-plane time reflection on 4D `SU(N)` link configurations. -/
def reflectConfigSUN4D (U : SUNConfig4D N (symL4 Lx Ly Lz T)) : SUNConfig4D N (symL4 Lx Ly Lz T) :=
  fun e => if e.1 = 3 then (U (refLinkE e))⁻¹ else U (refLinkE e)
@[simp] theorem reflectConfigSUN4D_invol (U : SUNConfig4D N (symL4 Lx Ly Lz T)) : reflectConfigSUN4D (reflectConfigSUN4D U) = U := by
  funext e; simp only [reflectConfigSUN4D, refLinkE_fst, refLinkE_invol]; split_ifs <;> simp
theorem reflectConfigSUN4D_continuous : Continuous (reflectConfigSUN4D (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)) :=
  continuous_pi fun e => by unfold reflectConfigSUN4D; split_ifs; exact (continuous_apply _).inv; exact continuous_apply _

private lemma suNReTr_plaq_reflect (U : SUNConfig4D N (symL4 Lx Ly Lz T)) (p : Plaq4D (symL4 Lx Ly Lz T)) :
    suNReTr N (plaqSUN_4D (reflectConfigSUN4D U) p) = suNReTr N (plaqSUN_4D U (refPlaqE p)) := by
  rcases p with ⟨⟨⟨μ, ν⟩, hμν⟩, ⟨v, hμ, hν⟩⟩; dsimp only at hμ hν; have hμ3 : μ ≠ 3 := ne3_lt hμν
  by_cases h3 : ν = 3
  · subst h3; change suNReTr N (plaqSUN_4D (reflectConfigSUN4D U) _) = suNReTr N (plaqSUN_4D U (refPlaqFun _)); simp only [refPlaqFun, ↓reduceDIte]
    have hL1 : reflectConfigSUN4D U (mkLink4D v μ hμ) = U (mkLink4D (step4D (reflectTimeEdge4D v hν) 3 (refEdge_lt v hν)) μ (by rw [step4D_apply_ne _ _ hμ3]; simpa [refEdge_ne, hμ3] using hμ)) := by
      simp only [reflectConfigSUN4D, mkLink4D, hμ3, ↓reduceIte, refLinkE_sp hμ3]; exact congrArg U (mkLink4D_congr (refSite_eq_step_time v hν).1 μ _ _)
    have hL2 : reflectConfigSUN4D U (mkLink4D (step4D v μ hμ) 3 (by rw [step4D_apply_ne _ _ hμ3.symm]; exact hν)) = (U (mkLink4D (step4D (reflectTimeEdge4D v hν) μ (by simpa [refEdge_ne, hμ3] using hμ)) 3 (by rw [step4D_apply_ne _ _ hμ3.symm]; exact refEdge_lt v hν)))⁻¹ := by
      simp only [reflectConfigSUN4D, mkLink4D, ↓reduceIte, refLinkE_3]; exact congrArg (fun e => (U e)⁻¹) (mkLink4D_congr (refEdge_step_ne v hμ3 hμ hν) 3 _ _)
    have hL3 : reflectConfigSUN4D U (mkLink4D (step4D v 3 hν) μ (by rw [step4D_apply_ne _ _ hμ3]; exact hμ)) = U (mkLink4D (reflectTimeEdge4D v hν) μ (by simpa [refEdge_ne, hμ3] using hμ)) := by
      simp only [reflectConfigSUN4D, mkLink4D, hμ3, ↓reduceIte, refLinkE_sp hμ3]; exact congrArg U (mkLink4D_congr (refSite_eq_step_time v hν).2 μ _ _)
    have hL4 : reflectConfigSUN4D U (mkLink4D v 3 hν) = (U (mkLink4D (reflectTimeEdge4D v hν) 3 (refEdge_lt v hν)))⁻¹ := by simp only [reflectConfigSUN4D, mkLink4D, ↓reduceIte, refLinkE_3]
    dsimp only [plaqSUN_4D]; rw [hL1, hL2, hL3, hL4, inv_inv]
    set a := U (mkLink4D (reflectTimeEdge4D v hν) μ _); set b := U (mkLink4D (step4D (reflectTimeEdge4D v hν) μ _) 3 _)
    set c := U (mkLink4D (step4D (reflectTimeEdge4D v hν) 3 _) μ _); set d := U (mkLink4D (reflectTimeEdge4D v hν) 3 _)
    rw [show c * b⁻¹ * a⁻¹ * d = d⁻¹ * (a * b * c⁻¹ * d⁻¹)⁻¹ * (d⁻¹)⁻¹ by group, suNReTr_conj, suNReTr_inv]
  · change suNReTr N (plaqSUN_4D (reflectConfigSUN4D U) _) = suNReTr N (plaqSUN_4D U (refPlaqFun _))
    simp only [refPlaqFun, h3, ↓reduceDIte]; dsimp only [plaqSUN_4D]
    simp only [reflectConfigSUN4D, mkLink4D, hμ3, h3, ↓reduceIte, refLinkE_sp hμ3, refLinkE_sp h3]
    congr 1; congr 1
    · congr 1
      · congr 1; exact congrArg U (mkLink4D_congr (refSite_step_ne v hμ3 hμ) ν _ _)
      · exact congrArg (fun e => (U e)⁻¹) (mkLink4D_congr (refSite_step_ne v h3 hν) μ _ _)

theorem wilsonBoltzmannSUN_4D_reflect (β : ℝ) (U : SUNConfig4D N (symL4 Lx Ly Lz T)) : wilsonBoltzmannSUN_4D N β (reflectConfigSUN4D U) = wilsonBoltzmannSUN_4D N β U := by
  simp only [wilsonBoltzmannSUN_4D, wilsonActionSUN_4D, suNReTr_plaq_reflect]; rw [Equiv.sum_comp refPlaqE (fun p => suNReTr N (plaqSUN_4D U p))]

theorem measurePreserving_reflectConfigSUN4D :
    MeasurePreserving (reflectConfigSUN4D (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T))
      (suNConfigMeasure4D N (symL4 Lx Ly Lz T)) (suNConfigMeasure4D N (symL4 Lx Ly Lz T)) := by
  have hm := (reflectConfigSUN4D_continuous (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)).measurable; refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),
    show reflectConfigSUN4D ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun e => if e.1 = 3 then Inv.inv ⁻¹' s (refLinkE e) else s (refLinkE e)) from by
      ext U; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, reflectConfigSUN4D]
      exact ⟨fun h e => by have h' := h (refLinkE e); rw [refLinkE_fst, refLinkE_invol] at h'; split_ifs at h' ⊢ <;> exact h',
        fun h e => by have h' := h (refLinkE e); rw [refLinkE_fst, refLinkE_invol] at h'; split_ifs at h' ⊢ <;> exact h'⟩, suNConfigMeasure4D, Measure.pi_pi]
  simp_rw [show ∀ e : SU2Link4D (symL4 Lx Ly Lz T), suNHaarMeasure N (if e.1 = 3 then Inv.inv ⁻¹' s (refLinkE e) else s (refLinkE e)) = suNHaarMeasure N (s (refLinkE e)) from
    fun e => by split_ifs; exact (measurePreserving_inv_suN N).measure_preimage (hs _).nullMeasurableSet; rfl]
  exact Equiv.prod_comp refLinkE (fun e => suNHaarMeasure N (s e))

abbrev CrossConfigSUN4D (N Lx Ly Lz T : ℕ) := CrossLink4D Lx Ly Lz T → CompactSU N
abbrev PosConfigSUN4D (N Lx Ly Lz T : ℕ) := PosLink4D Lx Ly Lz T → CompactSU N
def muCrossSUN4D (N Lx Ly Lz T : ℕ) : Measure (CrossConfigSUN4D N Lx Ly Lz T) := Measure.pi fun _ => suNHaarMeasure N
def muPosSUN4D (N Lx Ly Lz T : ℕ) : Measure (PosConfigSUN4D N Lx Ly Lz T) := Measure.pi fun _ => suNHaarMeasure N
instance : IsProbabilityMeasure (muCrossSUN4D N Lx Ly Lz T) := by unfold muCrossSUN4D; infer_instance
instance : IsProbabilityMeasure (muPosSUN4D N Lx Ly Lz T) := by unfold muPosSUN4D; infer_instance

private lemma isPosLink_ref_iff (e : SU2Link4D (symL4 Lx Ly Lz T)) : isPosLink4D (refLinkE e) ↔ isNegLink4D e := by
  rcases e with ⟨μ, ⟨v, hμ⟩⟩; by_cases h3 : μ = 3
  · subst h3; have ht : (v 3).1 < 2 * T + 1 := hμ; rw [refLinkE_3]; simp only [isPosLink4D, isNegLink4D, refEdge_3, ne_eq, not_true_eq_false, false_and, true_and, false_or]; omega
  · have ht := site_t_le v; rw [refLinkE_sp h3]; simp only [isPosLink4D, isNegLink4D, refSite_3, h3, ne_eq, not_false_eq_true, true_and, false_and, or_false]; omega
private lemma isNegLink_ref_iff (e : SU2Link4D (symL4 Lx Ly Lz T)) : isNegLink4D (refLinkE e) ↔ isPosLink4D e := by have h := isPosLink_ref_iff (refLinkE e); rw [refLinkE_invol] at h; exact h.symm
private lemma isCrossLink_ref_eq {e : SU2Link4D (symL4 Lx Ly Lz T)} (h : isCrossLink4D e) : refLinkE e = e := by
  rcases e with ⟨μ, ⟨v, hμ⟩⟩; rcases h with ⟨h3, ht⟩; dsimp at h3 ht; subst h3; rw [refLinkE_3]
  refine mkLink4D_congr (funext fun ρ => ?_) 3 _ _; by_cases hρ : ρ = 3
  · subst hρ; apply Fin.ext; simp only [refEdge_3]; omega
  · simp [refEdge_ne, hρ]
private lemma isNegOfNot {e : SU2Link4D (symL4 Lx Ly Lz T)} (hc : ¬ isCrossLink4D e) (hp : ¬ isPosLink4D e) : isNegLink4D e := by by_cases h3 : e.1 = 3 <;> [right; left] <;> refine ⟨h3, by omega⟩

def mergeConfigSUN4D (uC : CrossConfigSUN4D N Lx Ly Lz T) (uP uM : PosConfigSUN4D N Lx Ly Lz T) : SUNConfig4D N (symL4 Lx Ly Lz T) := fun e =>
  if hc : isCrossLink4D e then uC ⟨e, hc⟩ else if hp : isPosLink4D e then uP ⟨e, hp⟩
  else let v := uM ⟨refLinkE e, (isPosLink_ref_iff e).mpr (isNegOfNot hc hp)⟩; if e.1 = 3 then v⁻¹ else v

private lemma mergeSUN_cross (uC : CrossConfigSUN4D N Lx Ly Lz T) (uP uM : PosConfigSUN4D N Lx Ly Lz T) {e : SU2Link4D (symL4 Lx Ly Lz T)} (hc : isCrossLink4D e) : mergeConfigSUN4D uC uP uM e = uC ⟨e, hc⟩ := by rw [mergeConfigSUN4D, dif_pos hc]
private lemma mergeSUN_pos (uC : CrossConfigSUN4D N Lx Ly Lz T) (uP uM : PosConfigSUN4D N Lx Ly Lz T) {e : SU2Link4D (symL4 Lx Ly Lz T)} (hp : isPosLink4D e) : mergeConfigSUN4D uC uP uM e = uP ⟨e, hp⟩ := by rw [mergeConfigSUN4D, dif_neg (fun h => by rcases h with ⟨_, ht⟩; omega), dif_pos hp]
private lemma mergeSUN_neg (uC : CrossConfigSUN4D N Lx Ly Lz T) (uP uM : PosConfigSUN4D N Lx Ly Lz T) {e : SU2Link4D (symL4 Lx Ly Lz T)} (hn : isNegLink4D e) :
    mergeConfigSUN4D uC uP uM e = if e.1 = 3 then (uM ⟨refLinkE e, (isPosLink_ref_iff e).mpr hn⟩)⁻¹ else uM ⟨refLinkE e, (isPosLink_ref_iff e).mpr hn⟩ := by
  rw [mergeConfigSUN4D, dif_neg (fun ⟨h3, ht⟩ => by rcases hn with ⟨hne, _⟩ | ⟨_, hlt⟩; exact hne h3; omega), dif_neg (fun hp => by rcases hn with ⟨_, hle⟩ | ⟨_, hlt⟩ <;> omega)]
private lemma mergeSUN_cont : Continuous (fun t : CrossConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T => mergeConfigSUN4D t.1 t.2.1 t.2.2) :=
  continuous_pi fun e => by
    unfold mergeConfigSUN4D; split_ifs
    · exact (continuous_apply _).comp continuous_fst
    · exact (continuous_apply _).comp (continuous_fst.comp continuous_snd)
    · exact ((continuous_apply _).comp (continuous_snd.comp continuous_snd)).inv
    · exact (continuous_apply _).comp (continuous_snd.comp continuous_snd)
private lemma mergeSUN_pos_cont : Continuous (fun uP : PosConfigSUN4D N Lx Ly Lz T => mergeConfigSUN4D (fun _ => 1) uP (fun _ => 1)) :=
  show Continuous ((fun t : CrossConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T => mergeConfigSUN4D t.1 t.2.1 t.2.2) ∘ fun uP => (fun _ => 1, uP, fun _ => 1)) from
    mergeSUN_cont.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
private lemma reflect_mergeSUN (uC : CrossConfigSUN4D N Lx Ly Lz T) (uP uM : PosConfigSUN4D N Lx Ly Lz T) :
    reflectConfigSUN4D (mergeConfigSUN4D uC uP uM) = mergeConfigSUN4D (fun e => (uC e)⁻¹) uM uP := by
  funext e; simp only [reflectConfigSUN4D]; by_cases hc : isCrossLink4D e
  · rw [isCrossLink_ref_eq hc, mergeSUN_cross _ _ _ hc, mergeSUN_cross _ _ _ hc, if_pos hc.1]
  · by_cases hp : isPosLink4D e
    · have hn := (isNegLink_ref_iff e).mpr hp
      rw [mergeSUN_neg _ _ _ hn, mergeSUN_pos _ _ _ hp, refLinkE_fst, show (⟨refLinkE (refLinkE e), (isPosLink_ref_iff _).mpr hn⟩ : PosLink4D _ _ _ _) = ⟨e, hp⟩ from Subtype.ext (refLinkE_invol e)]; split_ifs <;> simp
    · have hn := isNegOfNot hc hp; rw [mergeSUN_pos _ _ _ ((isPosLink_ref_iff e).mpr hn), mergeSUN_neg _ _ _ hn]

private def linkSplitSUN : (CrossLink4D Lx Ly Lz T ⊕ PosLink4D Lx Ly Lz T ⊕ PosLink4D Lx Ly Lz T) ≃ SU2Link4D (symL4 Lx Ly Lz T) where
  toFun | .inl e => e.1 | .inr (.inl e) => e.1 | .inr (.inr e) => refLinkE e.1
  invFun e := if hc : isCrossLink4D e then .inl ⟨e, hc⟩ else if hp : isPosLink4D e then .inr (.inl ⟨e, hp⟩) else .inr (.inr ⟨refLinkE e, (isPosLink_ref_iff e).mpr (isNegOfNot hc hp)⟩)
  left_inv
    | .inl ⟨e, hc⟩ => by dsimp only; rw [dif_pos hc]
    | .inr (.inl ⟨e, hp⟩) => by dsimp only; rw [dif_neg (fun ⟨_, ht⟩ => by omega), dif_pos hp]
    | .inr (.inr ⟨e, hp⟩) => by
        have hn := (isNegLink_ref_iff e).mpr hp; dsimp only
        rw [dif_neg (fun ⟨h3, ht⟩ => by rcases hn with ⟨hne, _⟩ | ⟨_, hlt⟩; exact hne h3; omega), dif_neg (fun h => by rcases hn with ⟨_, hle⟩ | ⟨_, hlt⟩ <;> omega)]
        exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (refLinkE_invol e))
  right_inv e := by
    dsimp only; by_cases hc : isCrossLink4D e
    · rw [dif_pos hc]
    · by_cases hp : isPosLink4D e
      · rw [dif_neg hc, dif_pos hp]
      · rw [dif_neg hc, dif_neg hp]; exact refLinkE_invol e

private lemma mp_mergeSUN :
    MeasurePreserving (fun t : CrossConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T => mergeConfigSUN4D t.1 t.2.1 t.2.2)
      ((muCrossSUN4D N Lx Ly Lz T).prod ((muPosSUN4D N Lx Ly Lz T).prod (muPosSUN4D N Lx Ly Lz T))) (suNConfigMeasure4D N (symL4 Lx Ly Lz T)) := by
  have hm := (mergeSUN_cont (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)).measurable; refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let sM : PosLink4D Lx Ly Lz T → Set (CompactSU N) := fun e => if e.1.1 = 3 then Inv.inv ⁻¹' s (refLinkE e.1) else s (refLinkE e.1)
  have hpre : (fun t : CrossConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T => mergeConfigSUN4D t.1 t.2.1 t.2.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi fun e : CrossLink4D Lx Ly Lz T => s e.1) ×ˢ ((Set.univ.pi fun e : PosLink4D Lx Ly Lz T => s e.1) ×ˢ (Set.univ.pi sM)) := by
    ext ⟨uC, uP, uM⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, sM]
    refine ⟨fun h => ⟨fun e => by simpa [mergeSUN_cross _ _ _ e.2] using h e.1, fun e => by simpa [mergeSUN_pos _ _ _ e.2] using h e.1, fun e => ?_⟩, fun ⟨hC, hP, hM⟩ e => ?_⟩
    · have hn := (isNegLink_ref_iff e.1).mpr e.2; have h' := h (refLinkE e.1)
      rw [mergeSUN_neg _ _ _ hn, refLinkE_fst, show (⟨refLinkE (refLinkE e.1), (isPosLink_ref_iff _).mpr hn⟩ : PosLink4D _ _ _ _) = e from Subtype.ext (refLinkE_invol e.1)] at h'; split_ifs at h' ⊢ <;> exact h'
    · by_cases hc : isCrossLink4D e
      · rw [mergeSUN_cross _ _ _ hc]; exact hC ⟨e, hc⟩
      · by_cases hp : isPosLink4D e
        · rw [mergeSUN_pos _ _ _ hp]; exact hP ⟨e, hp⟩
        · have hn := isNegOfNot hc hp; rw [mergeSUN_neg _ _ _ hn]; have h' := hM ⟨refLinkE e, (isPosLink_ref_iff e).mpr hn⟩; rw [refLinkE_fst, refLinkE_invol] at h'; split_ifs at h' ⊢ <;> exact h'
  rw [hpre, Measure.prod_prod, Measure.prod_prod, muCrossSUN4D, muPosSUN4D, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
  simp_rw [show ∀ e : PosLink4D Lx Ly Lz T, suNHaarMeasure N (sM e) = suNHaarMeasure N (s (refLinkE e.1)) from
    fun e => by simp only [sM]; split_ifs; exact (measurePreserving_inv_suN N).measure_preimage (hs _).nullMeasurableSet; rfl]
  rw [← Equiv.prod_comp (linkSplitSUN (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)), Fintype.prod_sum_type, Fintype.prod_sum_type]; rfl

private lemma isPosPlaq_ref_iff (p : Plaq4D (symL4 Lx Ly Lz T)) : isPosPlaq4D (refPlaqE p) ↔ isNegPlaq4D p := by
  rcases p with ⟨⟨⟨μ, ν⟩, hμν⟩, ⟨v, hμ, hν⟩⟩; dsimp only at hμ hν; by_cases h3 : ν = 3
  · subst h3; have ht : (v 3).1 < 2 * T + 1 := hν; change isPosPlaq4D (refPlaqFun _) ↔ _; unfold refPlaqFun; dsimp only; rw [dif_pos rfl]
    simp only [isPosPlaq4D, isNegPlaq4D, refEdge_3, ne_eq, not_true_eq_false, false_and, true_and, false_or]; omega
  · have ht := site_t_le v; change isPosPlaq4D (refPlaqFun _) ↔ _; unfold refPlaqFun; dsimp only; rw [dif_neg h3]
    simp only [isPosPlaq4D, isNegPlaq4D, refSite_3, h3, ne_eq, not_false_eq_true, true_and, false_and, or_false]; omega
private lemma isNegPlaq_ref_iff (p : Plaq4D (symL4 Lx Ly Lz T)) : isNegPlaq4D (refPlaqE p) ↔ isPosPlaq4D p := by
  have h := isPosPlaq_ref_iff (refPlaqE p); rw [refPlaqE_invol] at h; exact h.symm
private lemma plaqSUN_congr_pos {U₁ U₂ : SUNConfig4D N (symL4 Lx Ly Lz T)} (h : ∀ e, isPosLink4D e → U₁ e = U₂ e) {p : Plaq4D (symL4 Lx Ly Lz T)} (hp : isPosPlaq4D p) :
    plaqSUN_4D U₁ p = plaqSUN_4D U₂ p := by
  rcases p with ⟨⟨⟨μ, ν⟩, hμν⟩, ⟨v, hμ, hν⟩⟩; dsimp only at hμ hν; have hμ3 : μ ≠ 3 := ne3_lt hμν; have ht : T + 1 ≤ (v 3).1 := hp
  have hp2 : isPosLink4D (mkLink4D (step4D v μ hμ) ν (by rw [step4D_apply_ne _ _ (ne_of_gt hμν)]; exact hν)) := by show T + 1 ≤ (step4D v μ hμ 3).1; rw [step4D_apply_ne _ _ hμ3.symm]; exact ht
  have hp3 : isPosLink4D (mkLink4D (step4D v ν hν) μ (by rw [step4D_apply_ne _ _ (ne_of_lt hμν)]; exact hμ)) := by
    show T + 1 ≤ (step4D v ν hν 3).1; by_cases hν3 : ν = 3
    · subst hν3; simp [step4D_apply_self]; omega
    · rw [step4D_apply_ne _ _ (Ne.symm hν3)]; exact ht
  dsimp only [plaqSUN_4D]; rw [h _ ht, h _ hp2, h _ hp3, h _ ht]

def posActionSUN4D (uP : PosConfigSUN4D N Lx Ly Lz T) : ℝ := ∑ p : Plaq4D (symL4 Lx Ly Lz T), if isPosPlaq4D p then suNReTr N (plaqSUN_4D (mergeConfigSUN4D (fun _ => 1) uP (fun _ => 1)) p) else 0
def posWeightSUN4D (β : ℝ) (uP : PosConfigSUN4D N Lx Ly Lz T) : ℝ := Real.exp (β * posActionSUN4D uP)
private def gaugePosSUN (g : CrossConfigSUN4D N Lx Ly Lz T) (u : PosConfigSUN4D N Lx Ly Lz T) : PosConfigSUN4D N Lx Ly Lz T :=
  fun e => g (crossLinkOf (linkSrc4D e.1)) * u e * (g (crossLinkOf (linkDst4D e.1)))⁻¹
private lemma posWeightSUN_cont (β : ℝ) : Continuous (posWeightSUN4D (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) β) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ => by
    split_ifs
    · exact (suNReTr_continuous N).comp ((plaqSUN_4D_continuous p).comp mergeSUN_pos_cont)
    · exact continuous_const))
private lemma plaqSUN_merge_cross (uC : CrossConfigSUN4D N Lx Ly Lz T) (uP uM : PosConfigSUN4D N Lx Ly Lz T) (p : CrossPlaq4D Lx Ly Lz T) :
    plaqSUN_4D (mergeConfigSUN4D uC uP uM) p.1 = uM (crossPlaqTopLink p) * uC (crossPlaqRightLink p) * (uP (crossPlaqTopLink p))⁻¹ * (uC (crossPlaqLeftLink p))⁻¹ := by
  rcases p with ⟨⟨⟨⟨μ, ν⟩, hμν⟩, ⟨v, hμ, hν⟩⟩, ⟨hν3, ht⟩⟩; dsimp only at hν3 ht; subst hν3; have hμ3 : μ ≠ 3 := ne3_lt hμν
  have hn1 : isNegLink4D (mkLink4D v μ hμ) := Or.inl ⟨hμ3, by show (v 3).1 ≤ T; omega⟩
  have hL : isCrossLink4D (mkLink4D v 3 hν) := ⟨rfl, ht⟩
  have hR : isCrossLink4D (mkLink4D (step4D v μ hμ) 3 (by rw [step4D_apply_ne _ _ hμ3.symm]; exact hν)) := ⟨rfl, by simp [mkLink4D, step4D_apply_ne _ _ hμ3.symm, ht]⟩
  have hT : isPosLink4D (mkLink4D (step4D v 3 hν) μ (by rw [step4D_apply_ne _ _ hμ3]; exact hμ)) := by show T + 1 ≤ (step4D v 3 hν 3).1; rw [step4D_apply_self]; dsimp; omega
  have hTop : refLinkE (mkLink4D v μ hμ) = (crossPlaqTopLink ⟨⟨⟨(μ, 3), hμν⟩, ⟨v, hμ, hν⟩⟩, ⟨rfl, ht⟩⟩).1 := by
    rw [mkLink4D, refLinkE_sp hμ3]; refine mkLink4D_congr (funext fun ρ => ?_) μ _ _; by_cases hρ : ρ = 3
    · subst hρ; apply Fin.ext; simp [step4D_apply_self, refSite_3, ht]; omega
    · simp [step4D_apply_ne _ _ hρ, refSite_ne, hρ]
  dsimp only [plaqSUN_4D]; rw [mergeSUN_neg _ _ _ hn1, mergeSUN_cross _ _ _ hR, mergeSUN_pos _ _ _ hT, mergeSUN_cross _ _ _ hL]; simp only [mkLink4D, hμ3, ↓reduceIte]
  rw [show (⟨refLinkE ⟨μ, ⟨v, hμ⟩⟩, (isPosLink_ref_iff _).mpr hn1⟩ : PosLink4D _ _ _ _) = crossPlaqTopLink ⟨⟨⟨(μ, 3), hμν⟩, ⟨v, hμ, hν⟩⟩, ⟨rfl, ht⟩⟩ from Subtype.ext hTop]; rfl

theorem wilsonBoltzmannSUN_4D_split (β : ℝ) (uC : CrossConfigSUN4D N Lx Ly Lz T) (uP uM : PosConfigSUN4D N Lx Ly Lz T) :
    wilsonBoltzmannSUN_4D N β (mergeConfigSUN4D uC uP uM) = posWeightSUN4D β uP * posWeightSUN4D β uM *
      ∏ p : CrossPlaq4D Lx Ly Lz T, Real.exp (β * suNReTr N (uM (crossPlaqTopLink p) * uC (crossPlaqRightLink p) * (uP (crossPlaqTopLink p))⁻¹ * (uC (crossPlaqLeftLink p))⁻¹)) := by
  have hAct : wilsonActionSUN_4D N (mergeConfigSUN4D uC uP uM) = posActionSUN4D uP + posActionSUN4D uM +
      ∑ p : CrossPlaq4D Lx Ly Lz T, suNReTr N (uM (crossPlaqTopLink p) * uC (crossPlaqRightLink p) * (uP (crossPlaqTopLink p))⁻¹ * (uC (crossPlaqLeftLink p))⁻¹) := by
    unfold wilsonActionSUN_4D
    have hTri : (∑ p : Plaq4D (symL4 Lx Ly Lz T), suNReTr N (plaqSUN_4D (mergeConfigSUN4D uC uP uM) p)) =
        (∑ p, if isCrossPlaq4D p then suNReTr N (plaqSUN_4D (mergeConfigSUN4D uC uP uM) p) else 0) +
        (∑ p, if isPosPlaq4D p then suNReTr N (plaqSUN_4D (mergeConfigSUN4D uC uP uM) p) else 0) +
        (∑ p, if isNegPlaq4D p then suNReTr N (plaqSUN_4D (mergeConfigSUN4D uC uP uM) p) else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun p _ => ?_; dsimp only [isCrossPlaq4D, isPosPlaq4D, isNegPlaq4D]
      by_cases h3 : p.1.1.2 = 3
      · rcases lt_trichotomy (p.2.1 3).1 T with hlt | heq | hgt
        · simp [h3, hlt, show (p.2.1 3).1 ≠ T by omega, show ¬ T + 1 ≤ (p.2.1 3).1 by omega]
        · simp [h3, heq]
        · simp [h3, show (p.2.1 3).1 ≠ T by omega, show T + 1 ≤ (p.2.1 3).1 by omega, show ¬ (p.2.1 3).1 < T by omega]
      · by_cases hle : (p.2.1 3).1 ≤ T <;> [simp [h3, hle, show ¬ T + 1 ≤ (p.2.1 3).1 by omega]; simp [h3, hle, show T + 1 ≤ (p.2.1 3).1 by omega]]
    have hPos : (∑ p, if isPosPlaq4D p then suNReTr N (plaqSUN_4D (mergeConfigSUN4D uC uP uM) p) else 0) = posActionSUN4D uP :=
      Finset.sum_congr rfl fun p _ => by
        split_ifs with hp
        · rw [plaqSUN_congr_pos (U₂ := mergeConfigSUN4D (fun _ => 1) uP (fun _ => 1)) (fun e he => by rw [mergeSUN_pos _ _ _ he, mergeSUN_pos _ _ _ he]) hp]
        · rfl
    have hNeg : (∑ p, if isNegPlaq4D p then suNReTr N (plaqSUN_4D (mergeConfigSUN4D uC uP uM) p) else 0) = posActionSUN4D uM := by
      rw [← Equiv.sum_comp (refPlaqE (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T))]; refine Finset.sum_congr rfl fun p _ => ?_; simp only [isNegPlaq_ref_iff]
      split_ifs with hp
      · rw [← suNReTr_plaq_reflect, reflect_mergeSUN, plaqSUN_congr_pos (U₂ := mergeConfigSUN4D (fun _ => 1) uM (fun _ => 1)) (fun e he => by rw [mergeSUN_pos _ _ _ he, mergeSUN_pos _ _ _ he]) hp]
      · rfl
    have hCross : (∑ p, if isCrossPlaq4D p then suNReTr N (plaqSUN_4D (mergeConfigSUN4D uC uP uM) p) else 0) =
        ∑ p : CrossPlaq4D Lx Ly Lz T, suNReTr N (uM (crossPlaqTopLink p) * uC (crossPlaqRightLink p) * (uP (crossPlaqTopLink p))⁻¹ * (uC (crossPlaqLeftLink p))⁻¹) := by
      rw [← Finset.sum_filter]; symm; rw [Finset.sum_subtype (Finset.univ.filter isCrossPlaq4D) (p := isCrossPlaq4D) (fun _ => by simp)]
      exact Finset.sum_congr rfl fun p _ => by rw [plaqSUN_merge_cross]
    rw [hTri, hPos, hNeg, hCross]; ring
  rw [wilsonBoltzmannSUN_4D, hAct, ← Real.exp_sum, ← Finset.mul_sum, posWeightSUN4D, posWeightSUN4D, mul_add, mul_add, Real.exp_add, Real.exp_add]

private lemma crossPlaq_gauge_trace_suN (g h : CrossConfigSUN4D N Lx Ly Lz T) (uP uM : PosConfigSUN4D N Lx Ly Lz T) (p : CrossPlaq4D Lx Ly Lz T) :
    suNReTr N (uM (crossPlaqTopLink p) * ((g (crossPlaqRightLink p))⁻¹ * h (crossPlaqRightLink p)) * (uP (crossPlaqTopLink p))⁻¹ * ((g (crossPlaqLeftLink p))⁻¹ * h (crossPlaqLeftLink p))⁻¹) =
    suNReTr N (gaugePosSUN g uM (crossPlaqTopLink p) * (gaugePosSUN h uP (crossPlaqTopLink p))⁻¹) := by
  have hμ3 : p.1.1.1.1 ≠ 3 := ne3_lt p.1.1.2
  have hSrc : crossLinkOf (linkSrc4D (crossPlaqTopLink p).1) = crossPlaqLeftLink p := by
    apply Subtype.ext; refine mkLink4D_congr (funext fun ρ => ?_) 3 _ _; by_cases hρ : ρ = 3
    · subst hρ; apply Fin.ext; simp [p.2.2]
    · simp only [Function.update_of_ne hρ, linkSrc4D, crossPlaqTopLink, mkLink4D, step4D_apply_ne _ _ hρ]
  have hDst : crossLinkOf (linkDst4D (crossPlaqTopLink p).1) = crossPlaqRightLink p := by
    apply Subtype.ext; refine mkLink4D_congr (funext fun ρ => ?_) 3 _ _; by_cases hρ : ρ = 3
    · subst hρ; apply Fin.ext; simp [step4D_apply_ne _ _ hμ3.symm, p.2.2]
    · simp only [Function.update_of_ne hρ, linkDst4D, crossPlaqTopLink, mkLink4D]; by_cases hρμ : ρ = p.1.1.1.1
      · subst hρμ; apply Fin.ext; simp only [step4D, Function.update_self, Function.update_of_ne hμ3]
      · simp only [step4D, Function.update_of_ne hρμ, Function.update_of_ne hρ]
  simp only [gaugePosSUN, hSrc, hDst]; set gl := g (crossPlaqLeftLink p); rw [← suNReTr_conj N gl]; congr 1; group

def SupportedInPosHalfSUN4D (F : SUNConfig4D N (symL4 Lx Ly Lz T) → ℝ) : Prop :=
  ∀ uC₁ uC₂ uP uM₁ uM₂, F (mergeConfigSUN4D uC₁ uP uM₁) = F (mergeConfigSUN4D uC₂ uP uM₂)
def osExpectSUN_4D (N : ℕ) (β : ℝ) (F G : SUNConfig4D N (symL4 Lx Ly Lz T) → ℝ) : ℝ :=
  (∫ U, wilsonBoltzmannSUN_4D N β U * F (reflectConfigSUN4D U) * G U ∂(suNConfigMeasure4D N (symL4 Lx Ly Lz T))) / partitionFnSUN4D N (symL4 Lx Ly Lz T) β
theorem osExpectSUN_4D_symm (N : ℕ) (β : ℝ) {F G : SUNConfig4D N (symL4 Lx Ly Lz T) → ℝ} (hF : Continuous F) (hG : Continuous G) :
    osExpectSUN_4D N β F G = osExpectSUN_4D N β G F := by
  unfold osExpectSUN_4D; congr 1
  have hc : Continuous (fun U : SUNConfig4D N (symL4 Lx Ly Lz T) => wilsonBoltzmannSUN_4D N β U * F (reflectConfigSUN4D U) * G U) :=
    ((wilsonBoltzmannSUN_4D_continuous N β).mul (hF.comp reflectConfigSUN4D_continuous)).mul hG
  rw [← mp_integral_comp (measurePreserving_reflectConfigSUN4D (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)) hc]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only; rw [wilsonBoltzmannSUN_4D_reflect, reflectConfigSUN4D_invol]; ring)
theorem osExpectSUN_4D_const_one (N : ℕ) (β : ℝ) : osExpectSUN_4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) N β (fun _ => 1) (fun _ => 1) = 1 := by
  unfold osExpectSUN_4D; simp only [mul_one]; exact div_self (ne_of_gt (partitionFnSUN4D_pos N (symL4 Lx Ly Lz T) β))

private lemma cont_param_suN {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [FirstCountableTopology X] [CompactSpace X] [CompactSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasure μ] {f : X → Y → ℝ}
    (hf : Continuous (fun p : X × Y => f p.1 p.2)) : Continuous (fun x => ∫ y, f x y ∂μ) := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact continuous_of_dominated (fun _ => (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun x => Filter.Eventually.of_forall fun y => hB (x, y) (Set.mem_univ _)) (integrable_const B) (Filter.Eventually.of_forall fun _ => hf.comp (continuous_id.prodMk continuous_const))

/-- **All-Rank 4D Non-Abelian `SU(N)` Osterwalder–Schrader Reflection Positivity** for every `N : ℕ`,
every `β ≥ 0`, and every continuous observable `F` supported strictly on `t ≥ T + 1`. -/
theorem suN_4d_os_reflection_positivity (N : ℕ) {β : ℝ} (hβ : 0 ≤ β) {F : SUNConfig4D N (symL4 Lx Ly Lz T) → ℝ}
    (hF_cont : Continuous F) (hF_supp : SupportedInPosHalfSUN4D F) : 0 ≤ osExpectSUN_4D N β F F := by
  refine div_nonneg ?_ (partitionFnSUN4D_pos N (symL4 Lx Ly Lz T) β).le
  set μC := muCrossSUN4D N Lx Ly Lz T; set μP := muPosSUN4D N Lx Ly Lz T
  have hobs_cont : Continuous (fun U : SUNConfig4D N (symL4 Lx Ly Lz T) => wilsonBoltzmannSUN_4D N β U * F (reflectConfigSUN4D U) * F U) :=
    ((wilsonBoltzmannSUN_4D_continuous N β).mul (hF_cont.comp reflectConfigSUN4D_continuous)).mul hF_cont
  have hraw_cont : Continuous (fun t : CrossConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T =>
      wilsonBoltzmannSUN_4D N β (mergeConfigSUN4D t.1 t.2.1 t.2.2) * F (reflectConfigSUN4D (mergeConfigSUN4D t.1 t.2.1 t.2.2)) * F (mergeConfigSUN4D t.1 t.2.1 t.2.2)) := hobs_cont.comp mergeSUN_cont
  let inner : CrossConfigSUN4D N Lx Ly Lz T → ℝ := fun uC =>
    ∫ p : PosConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T,
      wilsonBoltzmannSUN_4D N β (mergeConfigSUN4D uC p.1 p.2) * F (reflectConfigSUN4D (mergeConfigSUN4D uC p.1 p.2)) * F (mergeConfigSUN4D uC p.1 p.2) ∂(μP.prod μP)
  have hstep1 : (∫ U, wilsonBoltzmannSUN_4D N β U * F (reflectConfigSUN4D U) * F U ∂(suNConfigMeasure4D N (symL4 Lx Ly Lz T))) =
      ∫ g, ∫ h, inner (fun e => (g e)⁻¹ * h e) ∂μC ∂μC := by
    rw [← mp_integral_comp (mp_mergeSUN (N := N) (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)) hobs_cont, integral_prod _ (integrable_of_continuous_compact hraw_cont)]
    have hconst : ∀ g : CrossConfigSUN4D N Lx Ly Lz T, (∫ h, inner (fun e => (g e)⁻¹ * h e) ∂μC) = ∫ uC, inner uC ∂μC := fun g =>
      mp_integral_comp (mp_pi_coordwise_suN (fun (e : CrossLink4D Lx Ly Lz T) u => (g e)⁻¹ * u) fun e => measurePreserving_mul_left (suNHaarMeasure N) (g e)⁻¹) (cont_param_suN hraw_cont)
    simp_rw [hconst]; simp [inner, μC, μP]
  let fPos : PosConfigSUN4D N Lx Ly Lz T → ℝ := fun uP => F (mergeConfigSUN4D (fun _ => 1) uP (fun _ => 1))
  let K4 : PosConfigSUN4D N Lx Ly Lz T → PosConfigSUN4D N Lx Ly Lz T → ℝ := fun wM wP =>
    Real.exp (β * ∑ a : CrossPlaq4D Lx Ly Lz T × (Fin N × Fin N × Bool), suNEntryCoord N (wM (crossPlaqTopLink a.1)) a.2 * suNEntryCoord N (wP (crossPlaqTopLink a.1)) a.2)
  have hK4_eq : ∀ wM wP, (∏ p : CrossPlaq4D Lx Ly Lz T, Real.exp (β * suNReTr N (wM (crossPlaqTopLink p) * (wP (crossPlaqTopLink p))⁻¹))) = K4 wM wP := fun wM wP => by
    rw [← Real.exp_sum]; dsimp only [K4]; congr 1; simp_rw [suNReTr_mul_inv_eq_coord_sum, ← Finset.mul_sum, Fintype.sum_prod_type]
  have hgp_cont : ∀ {X : Type} [TopologicalSpace X] {g : X → CrossConfigSUN4D N Lx Ly Lz T} {w : X → PosConfigSUN4D N Lx Ly Lz T},
      Continuous g → Continuous w → Continuous (fun x => gaugePosSUN (fun e => (g x e)⁻¹) (w x)) := fun hg hw =>
    continuous_pi fun e => ((((continuous_apply _).comp hg).inv).mul ((continuous_apply e).comp hw)).mul (((continuous_apply _).comp hg).inv.inv)
  let G4 : (CrossConfigSUN4D N Lx Ly Lz T × CrossConfigSUN4D N Lx Ly Lz T) × (PosConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T) → ℝ := fun p =>
    (posWeightSUN4D β p.2.1 * fPos (gaugePosSUN (fun e => (p.1.1 e)⁻¹) p.2.1)) * (posWeightSUN4D β p.2.2 * fPos (gaugePosSUN (fun e => (p.1.2 e)⁻¹) p.2.2)) * K4 p.2.1 p.2.2
  have hKc : Continuous (fun p : PosConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T => K4 p.1 p.2) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun a _ =>
      ((continuous_suNEntryCoord N a.2).comp ((continuous_apply (crossPlaqTopLink a.1)).comp continuous_fst)).mul
      ((continuous_suNEntryCoord N a.2).comp ((continuous_apply (crossPlaqTopLink a.1)).comp continuous_snd))))
  have hG4_cont : Continuous G4 :=
    ((((posWeightSUN_cont β).comp (continuous_fst.comp continuous_snd)).mul (hF_cont.comp (mergeSUN_pos_cont.comp (hgp_cont (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd))))).mul
     (((posWeightSUN_cont β).comp (continuous_snd.comp continuous_snd)).mul (hF_cont.comp (mergeSUN_pos_cont.comp (hgp_cont (continuous_snd.comp continuous_fst) (continuous_snd.comp continuous_snd)))))).mul (hKc.comp continuous_snd)
  have hG4_int : Integrable G4 ((μC.prod μC).prod (μP.prod μP)) := integrable_of_continuous_compact hG4_cont
  have hposAct_g : ∀ (g : CrossConfigSUN4D N Lx Ly Lz T) (u : PosConfigSUN4D N Lx Ly Lz T), posActionSUN4D (gaugePosSUN g u) = posActionSUN4D u := fun g u => by
    let g4 : Site4D (symL4 Lx Ly Lz T) → CompactSU N := fun v => g (crossLinkOf v); refine Finset.sum_congr rfl fun p _ => ?_; split_ifs with hp
    · rw [plaqSUN_congr_pos (U₂ := suNGaugeAct4D g4 (mergeConfigSUN4D (fun _ => 1) u (fun _ => 1))) (fun e he => by rw [suNGaugeAct4D, mergeSUN_pos _ _ _ he, mergeSUN_pos _ _ _ he]; rfl) hp, plaqSUN_4D_gauge_covariant, suNReTr_conj]
    · rfl
  have hshift : ∀ g h : CrossConfigSUN4D N Lx Ly Lz T, inner (fun e => (g e)⁻¹ * h e) = ∫ w, G4 ((g, h), w) ∂(μP.prod μP) := fun g h => by
    have hmpG : ∀ k : CrossConfigSUN4D N Lx Ly Lz T, MeasurePreserving (gaugePosSUN k) μP μP := fun k =>
      mp_pi_coordwise_suN (fun (e : PosLink4D Lx Ly Lz T) u => k (crossLinkOf (linkSrc4D e.1)) * u * (k (crossLinkOf (linkDst4D e.1)))⁻¹) fun _ => measurePreserving_left_right_mul_suN N _ _
    have hprod_mp := ((hmpG (fun e => (h e)⁻¹)).prod (hmpG (fun e => (g e)⁻¹))).comp (Measure.measurePreserving_swap (μ := μP) (ν := μP))
    have hraw_slice : Continuous (fun p : PosConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T =>
        wilsonBoltzmannSUN_4D N β (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) p.1 p.2) * F (reflectConfigSUN4D (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) p.1 p.2)) * F (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) p.1 p.2)) :=
      hobs_cont.comp (show Continuous ((fun t : CrossConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T × PosConfigSUN4D N Lx Ly Lz T => mergeConfigSUN4D t.1 t.2.1 t.2.2) ∘ fun p => (fun e => (g e)⁻¹ * h e, p)) from mergeSUN_cont.comp (continuous_const.prodMk continuous_id))
    dsimp only [inner]; rw [← mp_integral_comp hprod_mp hraw_slice]; refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨wM, wP⟩ => ?_)
    set uM := gaugePosSUN (fun e => (g e)⁻¹) wM; set uP := gaugePosSUN (fun e => (h e)⁻¹) wP
    have hinv : ∀ (k : CrossConfigSUN4D N Lx Ly Lz T) (u : PosConfigSUN4D N Lx Ly Lz T), gaugePosSUN k (gaugePosSUN (fun e => (k e)⁻¹) u) = u := fun k u => by funext e; simp only [gaugePosSUN]; group
    change wilsonBoltzmannSUN_4D N β (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) uP uM) * F (reflectConfigSUN4D (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) uP uM)) * F (mergeConfigSUN4D (fun e => (g e)⁻¹ * h e) uP uM) = (posWeightSUN4D β wM * fPos uM) * (posWeightSUN4D β wP * fPos uP) * K4 wM wP
    rw [wilsonBoltzmannSUN_4D_split, reflect_mergeSUN, hF_supp (fun e => ((g e)⁻¹ * h e)⁻¹) (fun _ => 1) uM uP (fun _ => 1), hF_supp (fun e => (g e)⁻¹ * h e) (fun _ => 1) uP uM (fun _ => 1),
      show posWeightSUN4D β uM = posWeightSUN4D β wM from by simp only [uM, posWeightSUN4D, hposAct_g], show posWeightSUN4D β uP = posWeightSUN4D β wP from by simp only [uP, posWeightSUN4D, hposAct_g],
      show (∏ p : CrossPlaq4D Lx Ly Lz T, Real.exp (β * suNReTr N (uM (crossPlaqTopLink p) * ((g (crossPlaqRightLink p))⁻¹ * h (crossPlaqRightLink p)) * (uP (crossPlaqTopLink p))⁻¹ * ((g (crossPlaqLeftLink p))⁻¹ * h (crossPlaqLeftLink p))⁻¹))) = K4 wM wP from by
        rw [← hK4_eq]; exact Finset.prod_congr rfl fun p _ => by rw [crossPlaq_gauge_trace_suN]; simp only [uM, uP, hinv]]
    dsimp only [fPos]; ring
  let osAvg : PosConfigSUN4D N Lx Ly Lz T → ℝ := fun w => ∫ g, fPos (gaugePosSUN (fun e => (g e)⁻¹) w) ∂μC
  have hnum : (∫ U, wilsonBoltzmannSUN_4D N β U * F (reflectConfigSUN4D U) * F U ∂(suNConfigMeasure4D N (symL4 Lx Ly Lz T))) =
      ∫ wM, ∫ wP, (posWeightSUN4D β wM * osAvg wM) * (posWeightSUN4D β wP * osAvg wP) * K4 wM wP ∂μP ∂μP := by
    rw [hstep1]; simp_rw [hshift]; rw [← integral_prod (fun gh => ∫ w, G4 (gh, w) ∂(μP.prod μP)) hG4_int.integral_prod_left, integral_integral_swap hG4_int, integral_prod _ hG4_int.integral_prod_right]
    refine integral_congr_ae (Filter.Eventually.of_forall fun wM => integral_congr_ae (Filter.Eventually.of_forall fun wP => ?_))
    dsimp only [G4, osAvg]
    rw [integral_mul_const, integral_prod_mul (μ := μC) (ν := μC) (fun g => posWeightSUN4D β wM * fPos (gaugePosSUN (fun e => (g e)⁻¹) wM)) (fun h => posWeightSUN4D β wP * fPos (gaugePosSUN (fun e => (h e)⁻¹) wP)), integral_const_mul, integral_const_mul]
  rw [hnum]
  exact exp_inner_pos_def_integral hβ ((posWeightSUN_cont β).mul (cont_param_suN (hF_cont.comp (mergeSUN_pos_cont.comp (hgp_cont continuous_snd continuous_fst)))))
    (fun a => (continuous_suNEntryCoord N a.2).comp (continuous_apply (crossPlaqTopLink a.1))) (fun w a => abs_suNEntryCoord_le_one N (w (crossPlaqTopLink a.1)) a.2)

end ReflectionPositivitySUN4D
end
end EverythingIsALie.LatticeGauge.SUND4
