/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.TachyonicMackey.TachyonicSU11Lift
import SymmetryPhysics.Spacetime.Wigner.TachyonicMackey.TachyonicDirectIntegral

/-!
# Tachyonic Unitary Cocycle Reduction, Fiberwise Gauge Conjugation & Irreducibility Inheritance

1. **Unitary-Operator Measurable Cocycle Reduction on `SL(2, ℂ) = T_μ · SU(1, 1)`
   (`tachyonic_unitary_cocycle_reduction`):** Reduces any strongly continuous unitary-operator
   `SL(2, ℂ)` cocycle on `TachyonicInducedL2 μ K` (for arbitrary separable `K`) via a
   SOT-measurable unitary gauge field `u : TachyonChart → (K ≃ₗᵢ[ℂ] K)` to a strongly continuous
   unitary `SU(1, 1)` representation `ρ₀ : SU11 →* (K ≃ₗᵢ[ℂ] K)`. Covers the entire one-sheeted
   hyperboloid `T_μ` via `sl2TachyonMeasure` without any two-orbit Borel obstruction.
2. **Fiberwise Gauge Unitary (`gaugeMulOpTachyon`, `gaugeMulLIETachyon`) & Gauge Conjugation
   (`tachyonic_cocycle_gauge_conjugation`):** Conjugates `U'` into the exact Mackey-induced form
   `wignerTachyonicInducedRep μ hμ` while commuting with `tachyonIndMulOp`.
3. **Irreducibility Inheritance (`su11_rep_irreducible_of_tachyonic_cocycle`):** Transfers
   topological irreducibility of `U'` on `TachyonicInducedL2 μ K` to `ρ₀` on `K`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
open SymmetryPhysics.Spacetime.Wigner.TachyonicMackey
open Complex Matrix MeasureTheory Function Filter TopologicalSpace
open scoped Matrix InnerProductSpace ENNReal Topology TachyonicMackey
noncomputable section

namespace TachyonicMackey

/-! ### Section 1: Non-Abelian Tachyonic Unitary Cocycle Reduction -/

section TachyonicCocycleRed
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [SeparableSpace K]

private lemma measurePreserving_reassoc_sl2_su11 (μ : ℝ) (hμ : 0 < μ) :
    MeasurePreserving (fun p : SL2C × (SU11 × SL2C) => (p.2.1, (p.1, p.2.2)))
      ((sl2TachyonMeasure μ hμ).prod (su11HaarSub.prod (sl2TachyonMeasure μ hμ)))
      (su11HaarSub.prod ((sl2TachyonMeasure μ hμ).prod (sl2TachyonMeasure μ hμ))) := by
  have : SigmaFinite (sl2TachyonMeasure μ hμ) := sigmaFinite_sl2TachyonMeasure μ hμ
  let μS := sl2TachyonMeasure μ hμ
  simpa [Function.comp_def, MeasurableEquiv.prodAssoc, Equiv.prodAssoc] using
    (measurePreserving_prodAssoc su11HaarSub μS μS).comp
      (((Measure.measurePreserving_swap (μ := μS) (ν := su11HaarSub)).prod (MeasurePreserving.id μS)).comp
        (measurePreserving_prodAssoc μS su11HaarSub μS).symm)

private lemma measurePreserving_reassoc_su11_tachyon (μ : ℝ) :
    MeasurePreserving (fun p : SU11 × (TachyonChart × SU11) => ((p.2.1, p.1), p.2.2))
      (su11HaarSub.prod ((lorentzTachyonicMeasure μ).prod su11HaarSub))
      (((lorentzTachyonicMeasure μ).prod su11HaarSub).prod su11HaarSub) := by
  let ν := lorentzTachyonicMeasure μ
  simpa [Function.comp_def, MeasurableEquiv.prodAssoc, Equiv.prodAssoc] using
    ((Measure.measurePreserving_swap (μ := su11HaarSub) (ν := ν)).prod (MeasurePreserving.id su11HaarSub)).comp
      (measurePreserving_prodAssoc su11HaarSub ν su11HaarSub).symm

private lemma qmp_prod_left_tm {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α → α} (hf : Measure.QuasiMeasurePreserving f μ μ) :
    Measure.QuasiMeasurePreserving (fun p : α × β => (f p.1, p.2)) (μ.prod ν) (μ.prod ν) :=
  ⟨hf.measurable.prodMap measurable_id, by
    rw [show (fun p : α × β => (f p.1, p.2)) = Prod.map f id from rfl,
      ← Measure.map_prod_map μ ν hf.measurable measurable_id, Measure.map_id]
    exact hf.absolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl⟩

lemma wignerTachyonicInducedRep_coeFn (μ : ℝ) (hμ : 0 < μ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ρ : SU11 →* (E →ₗᵢ[ℂ] E)) (hρ_cont : ∀ v : E, Continuous fun h : SU11 => ρ h v)
    (g : PoincareCover) (ψ : TachyonicInducedL2 μ E) :
    (wignerTachyonicInducedRep μ hμ ρ hρ_cont g ψ : TachyonChart → E) =ᵐ[lorentzTachyonicMeasure μ]
      fun x => Complex.exp (I * (minkDot g.trans (tachyonVec μ x) : ℂ)) •
        ρ (tachyonCocycle μ hμ g.rot x) (ψ (boostTachyon μ g.rot⁻¹ x)) :=
  wignerTachyonicInducedOp_coeFn μ hμ ρ hρ_cont g ψ

private lemma tachyonChartOfSL2C_mul_su11 {μ : ℝ} (hμ : 0 < μ) (C : SL2C) (h : SU11) :
    tachyonChartOfSL2C μ (C * h.1) = tachyonChartOfSL2C μ C := by
  unfold tachyonChartOfSL2C
  rw [sl2Act_mul, (stabilizer_tachyonic_eq_SU11 hμ.ne' h.1).mpr h.2]

private lemma tachyonPolarInv_fst_eq {μ : ℝ} (hμ : 0 < μ) {C : SL2C}
    (h0 : (sl2Act C (tachyonicRep μ)) 0 ≠ 0) :
    (tachyonPolarInv μ hμ C).1 = tachyonChartOfSL2C μ C := by
  simp [tachyonPolarInv, dif_pos h0]

private lemma tachyonCocycle_mul_ae {μ : ℝ} (hμ : 0 < μ) (A B : SL2C) :
    ∀ᵐ x ∂(lorentzTachyonicMeasure μ),
      tachyonCocycle μ hμ (A * B) x =
        tachyonCocycle μ hμ A x * tachyonCocycle μ hμ B (boostTachyon μ A⁻¹ x) := by
  filter_upwards [ae_boostTachyon_good μ A⁻¹, ae_boostTachyon_good μ (A * B)⁻¹] with x hg1 hg12
  obtain ⟨h1_ext, hvec1, _⟩ := boostTachyon_good_spec hg1.1 hg1.2
  have hact_eq : sl2Act B⁻¹ (tachyonVec μ (boostTachyon μ A⁻¹ x)) = sl2Act (A * B)⁻¹ (tachyonVec μ x) := by
    rw [hvec1, ← sl2Act_mul, _root_.mul_inv_rev]
  have h2_good : (sl2Act B⁻¹ (tachyonVec μ (boostTachyon μ A⁻¹ x))) 0 ≠ 0 := hact_eq.symm ▸ hg12.2
  have hbt_mul : boostTachyon μ (A * B)⁻¹ x = boostTachyon μ B⁻¹ (boostTachyon μ A⁻¹ x) := by
    set y := boostTachyon μ A⁻¹ x
    unfold boostTachyon; rw [if_pos hg12.1, if_pos hg12.2, if_pos h1_ext, if_pos h2_good, hact_eq]
  apply Subtype.ext
  have hc12 : x.2 ∈ tachyonExt μ ∧ (sl2Act (A * B)⁻¹ (tachyonVec μ x)) 0 ≠ 0 := hg12
  have hc1 : x.2 ∈ tachyonExt μ ∧ (sl2Act A⁻¹ (tachyonVec μ x)) 0 ≠ 0 := hg1
  have hc2 : (boostTachyon μ A⁻¹ x).2 ∈ tachyonExt μ ∧
      (sl2Act B⁻¹ (tachyonVec μ (boostTachyon μ A⁻¹ x))) 0 ≠ 0 := ⟨h1_ext, h2_good⟩
  unfold tachyonCocycle; rw [dif_pos hc12, dif_pos hc1, dif_pos hc2, Subgroup.coe_mul]
  change (tachyonSection μ hμ x)⁻¹ * (A * B) * tachyonSection μ hμ (boostTachyon μ (A * B)⁻¹ x) =
    ((tachyonSection μ hμ x)⁻¹ * A * tachyonSection μ hμ (boostTachyon μ A⁻¹ x)) *
      ((tachyonSection μ hμ (boostTachyon μ A⁻¹ x))⁻¹ * B * tachyonSection μ hμ (boostTachyon μ B⁻¹ (boostTachyon μ A⁻¹ x)))
  rw [hbt_mul]; group

private lemma factor_sl2_unitary_by_su11 {μ : ℝ} (hμ : 0 < μ)
    {F : SL2C → (K ≃ₗᵢ[ℂ] K)} (hF_sm : ∀ w : K, StronglyMeasurable fun C : SL2C => F C w)
    {ρ₀ : SU11 →* (K ≃ₗᵢ[ℂ] K)} (hρ₀_cont : ∀ w : K, Continuous fun h : SU11 => ρ₀ h w)
    (hF_ρ₀ : ∀ᵐ h ∂su11HaarSub, ∀ᵐ D ∂(sl2TachyonMeasure μ hμ), F (D * h.1) = (ρ₀ h)⁻¹ * F D) :
    ∃ u : TachyonChart → (K ≃ₗᵢ[ℂ] K), (∀ w : K, StronglyMeasurable fun x => u x w) ∧
      ∀ᵐ C ∂(sl2TachyonMeasure μ hμ),
        F C = (ρ₀ (tachyonPolarInv μ hμ C).2)⁻¹ * (u (tachyonPolarInv μ hμ C).1)⁻¹ := by
  let ν := lorentzTachyonicMeasure μ
  let H : SL2C → (K ≃ₗᵢ[ℂ] K) := fun C => ρ₀ (tachyonPolarInv μ hμ C).2 * F C
  have hH_sm : ∀ w : K, StronglyMeasurable fun C : SL2C => H C w :=
    stronglyMeasurable_unitary_mul
      (fun w => (hρ₀_cont w).stronglyMeasurable.comp_measurable (measurable_snd.comp (measurable_tachyonPolarInv μ hμ)))
      hF_sm
  have hH_right : ∀ᵐ h ∂su11HaarSub, ∀ᵐ p ∂(ν.prod su11HaarSub),
      H (tachyonPolar μ hμ (p.1, p.2 * h)) = H (tachyonPolar μ hμ p) := by
    refine hF_ρ₀.mono fun h hh => ?_
    filter_upwards [(measurePreserving_tachyonPolar μ hμ).quasiMeasurePreserving.ae hh,
      (Measure.quasiMeasurePreserving_fst (μ := ν) (ν := su11HaarSub)).ae (ae_mem_tachyonExt μ)] with p hp hp_ext
    rcases p with ⟨x, g⟩
    have hp' : F (tachyonPolar μ hμ (x, g * h)) = (ρ₀ h)⁻¹ * F (tachyonPolar μ hμ (x, g)) := by
      rw [← tachyonPolar_mul_right]; exact hp
    change ρ₀ (tachyonPolarInv μ hμ (tachyonPolar μ hμ (x, g * h))).2 * F (tachyonPolar μ hμ (x, g * h)) =
      ρ₀ (tachyonPolarInv μ hμ (tachyonPolar μ hμ (x, g))).2 * F (tachyonPolar μ hμ (x, g))
    rw [tachyonPolarInv_tachyonPolar hμ hp_ext (g * h), tachyonPolarInv_tachyonPolar hμ hp_ext g, hp',
      map_mul, mul_assoc, ← mul_assoc (ρ₀ h), mul_inv_cancel, one_mul]
  have hS1_m : MeasurableSet {x : SU11 × (TachyonChart × SU11) |
      H (tachyonPolar μ hμ (x.2.1, x.2.2 * x.1)) = H (tachyonPolar μ hμ x.2)} :=
    measurableSet_unitary_eq
      (fun w => (hH_sm w).comp_measurable ((measurable_tachyonPolar μ hμ).comp
        ((measurable_fst.comp measurable_snd).prodMk ((measurable_snd.comp measurable_snd).mul measurable_fst))))
      (fun w => (hH_sm w).comp_measurable ((measurable_tachyonPolar μ hμ).comp measurable_snd))
  have hH_swap : ∀ᵐ p ∂(ν.prod su11HaarSub), ∀ᵐ w ∂su11HaarSub,
      H (tachyonPolar μ hμ (p.1, w)) = H (tachyonPolar μ hμ p) :=
    ((Measure.ae_ae_comm (μ := su11HaarSub) (ν := ν.prod su11HaarSub) hS1_m).mp hH_right).mono fun p hp =>
      ((measurePreserving_mul_left su11HaarSub p.2⁻¹).quasiMeasurePreserving.ae hp).mono fun w hw => by
        have hw' : H (tachyonPolar μ hμ (p.1, p.2 * (p.2⁻¹ * w))) = H (tachyonPolar μ hμ p) := hw
        rwa [mul_inv_cancel_left] at hw'
  have hS2_m : MeasurableSet {x : (TachyonChart × SU11) × SU11 |
      H (tachyonPolar μ hμ (x.1.1, x.2)) = H (tachyonPolar μ hμ x.1)} :=
    measurableSet_unitary_eq
      (fun w => (hH_sm w).comp_measurable ((measurable_tachyonPolar μ hμ).comp
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd)))
      (fun w => (hH_sm w).comp_measurable ((measurable_tachyonPolar μ hμ).comp measurable_fst))
  obtain ⟨h₀, hh₀⟩ := (Measure.ae_ae_of_ae_prod ((measurePreserving_reassoc_su11_tachyon μ).quasiMeasurePreserving.ae
    ((Measure.ae_prod_iff_ae_ae hS2_m).mpr hH_swap))).exists
  let u : TachyonChart → (K ≃ₗᵢ[ℂ] K) := fun x => (H (tachyonPolar μ hμ (x, h₀)))⁻¹
  refine ⟨u, stronglyMeasurable_unitary_inv (fun w => (hH_sm w).comp_measurable
    ((measurable_tachyonPolar μ hμ).comp (measurable_id.prodMk measurable_const))), ?_⟩
  filter_upwards [(measurePreserving_tachyonPolarInv μ hμ).quasiMeasurePreserving.ae hh₀,
    ae_sl2TachyonMeasure_good μ hμ] with C hC hgood
  have hC' : H (tachyonPolar μ hμ (tachyonPolarInv μ hμ C)) = H (tachyonPolar μ hμ ((tachyonPolarInv μ hμ C).1, h₀)) := hC
  rw [tachyonPolar_tachyonPolarInv hμ hgood.1] at hC'
  have hHC : ρ₀ (tachyonPolarInv μ hμ C).2 * F C = (u (tachyonPolarInv μ hμ C).1)⁻¹ := by
    dsimp [u]; rw [inv_inv]; exact hC'
  rw [← hHC, inv_mul_cancel_left]

private lemma extract_su11_rep_from_sl2 {μ : ℝ} (hμ : 0 < μ)
    {αm : SL2C × TachyonChart → (K ≃ₗᵢ[ℂ] K)} {F : SL2C → (K ≃ₗᵢ[ℂ] K)}
    (hF_sm : ∀ w : K, StronglyMeasurable fun C : SL2C => F C w)
    (hF_rel : ∀ᵐ p ∂((sl2TachyonMeasure μ hμ).prod (sl2TachyonMeasure μ hμ)),
      αm (p.2, tachyonChartOfSL2C μ p.1) = (F p.1)⁻¹ * F (p.2⁻¹ * p.1)) :
    ∃ (ρ₀ : SU11 →* (K ≃ₗᵢ[ℂ] K)) (u : TachyonChart → (K ≃ₗᵢ[ℂ] K)),
      (∀ v : K, Continuous fun h : SU11 => ρ₀ h v) ∧ (∀ v : K, StronglyMeasurable fun x => u x v) ∧
      (∀ᵐ C ∂(sl2TachyonMeasure μ hμ),
        F C = (ρ₀ (tachyonPolarInv μ hμ C).2)⁻¹ * (u (tachyonPolarInv μ hμ C).1)⁻¹) := by
  let μS := sl2TachyonMeasure μ hμ
  have : SigmaFinite μS := sigmaFinite_sl2TachyonMeasure μ hμ
  have : NeZero μS := neZero_sl2TachyonMeasure μ hμ
  have : Measure.IsMulLeftInvariant μS := isMulLeftInvariant_sl2TachyonMeasure μ hμ
  let G : SL2C → SU11 → (K ≃ₗᵢ[ℂ] K) := fun D h => F (D * h.1) * (F D)⁻¹
  have hG_inv (h : SU11) : ∀ᵐ p ∂(μS.prod μS), G p.2 h = G p.1 h := by
    have hboth : ∀ᵐ p ∂(μS.prod μS), G (p.2⁻¹ * p.1) h = G p.1 h := by
      filter_upwards [hF_rel, (qmp_prod_left_tm (ν := μS) (measurePreserving_mul_right_su11 μ hμ h).quasiMeasurePreserving).ae hF_rel] with p h1 h2
      rw [tachyonChartOfSL2C_mul_su11 hμ] at h2
      have heq : (F p.1)⁻¹ * F (p.2⁻¹ * p.1) = (F (p.1 * h.1))⁻¹ * F (p.2⁻¹ * (p.1 * h.1)) := h1.symm.trans h2
      dsimp [G]; rw [mul_assoc]
      calc F (p.2⁻¹ * (p.1 * h.1)) * (F (p.2⁻¹ * p.1))⁻¹
          = F (p.1 * h.1) * ((F (p.1 * h.1))⁻¹ * F (p.2⁻¹ * (p.1 * h.1))) * (F (p.2⁻¹ * p.1))⁻¹ := by rw [mul_inv_cancel_left]
        _ = F (p.1 * h.1) * ((F p.1)⁻¹ * F (p.2⁻¹ * p.1)) * (F (p.2⁻¹ * p.1))⁻¹ := by rw [← heq]
        _ = F (p.1 * h.1) * (F p.1)⁻¹ := by rw [mul_assoc, mul_inv_cancel_right]
    have hGh_sm := stronglyMeasurable_unitary_mul (fun w => (hF_sm w).comp_measurable (continuous_mul_const h.1).measurable)
      (stronglyMeasurable_unitary_inv hF_sm)
    have hmeas_G : MeasurableSet {p : SL2C × SL2C | G p.2 h = G p.1 h} :=
      measurableSet_unitary_eq (fun w => (hGh_sm w).comp_measurable measurable_snd) (fun w => (hGh_sm w).comp_measurable measurable_fst)
    refine (Measure.ae_prod_iff_ae_ae hmeas_G).mpr ((Measure.ae_ae_of_ae_prod hboth).mono fun C hC =>
      (((measurePreserving_mul_left μS C).quasiMeasurePreserving.comp (quasiMeasurePreserving_inv μS)).ae hC).mono fun D hD => ?_)
    have hsimp : (C * D⁻¹)⁻¹ * C = D := by rw [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    change G ((C * D⁻¹)⁻¹ * C) h = G C h at hD; rwa [hsimp] at hD
  have hSG_m : MeasurableSet {p : SU11 × (SL2C × SL2C) | G p.2.2 p.1 = G p.2.1 p.1} := measurableSet_unitary_eq
    (stronglyMeasurable_unitary_mul
      (fun w => (hF_sm w).comp_measurable ((measurable_snd.comp measurable_snd).mul (measurable_subtype_coe.comp measurable_fst)))
      (fun w => (stronglyMeasurable_unitary_inv hF_sm w).comp_measurable (measurable_snd.comp measurable_snd)))
    (stronglyMeasurable_unitary_mul
      (fun w => (hF_sm w).comp_measurable ((measurable_fst.comp measurable_snd).mul (measurable_subtype_coe.comp measurable_fst)))
      (fun w => (stronglyMeasurable_unitary_inv hF_sm w).comp_measurable (measurable_fst.comp measurable_snd)))
  obtain ⟨C₀, hC₀⟩ := (Measure.ae_ae_of_ae_prod ((measurePreserving_reassoc_sl2_su11 μ hμ).quasiMeasurePreserving.ae
    ((Measure.ae_prod_iff_ae_ae hSG_m).mpr (ae_of_all _ hG_inv)))).exists
  let ρ : SU11 → (K ≃ₗᵢ[ℂ] K) := fun h => (G C₀ h)⁻¹
  have hρ_sm : ∀ w : K, StronglyMeasurable fun h : SU11 => ρ h w :=
    stronglyMeasurable_unitary_inv (stronglyMeasurable_unitary_mul
      (fun w => (hF_sm w).comp_measurable (measurable_const.mul measurable_subtype_coe)) fun _ => stronglyMeasurable_const)
  have hF_ρ : ∀ᵐ h ∂su11HaarSub, ∀ᵐ D ∂μS, F (D * h.1) = (ρ h)⁻¹ * F D :=
    (Measure.ae_ae_of_ae_prod hC₀).mono fun h hh => hh.mono fun D hD => by
      have : F (D * h.1) * (F D)⁻¹ = (ρ h)⁻¹ := by dsimp [ρ]; rw [inv_inv]; exact hD
      rw [← this, mul_assoc, inv_mul_cancel, mul_one]
  have hρ_hom : ∀ᵐ p ∂(su11HaarSub.prod su11HaarSub), ρ (p.1 * p.2) = ρ p.1 * ρ p.2 := by
    filter_upwards [(quasiMeasurePreserving_mul (μ := su11HaarSub) (ν := su11HaarSub)).ae hF_ρ,
      (Measure.quasiMeasurePreserving_fst (μ := su11HaarSub) (ν := su11HaarSub)).ae hF_ρ,
      (Measure.quasiMeasurePreserving_snd (μ := su11HaarSub) (ν := su11HaarSub)).ae hF_ρ] with p hpm hp1 hp2
    obtain ⟨D, hDm, hD1, hD2⟩ := (hpm.and (hp1.and ((measurePreserving_mul_right_su11 μ hμ p.1).quasiMeasurePreserving.ae hp2))).exists
    exact inv_injective (mul_right_cancel (b := F D) (calc
      (ρ (p.1 * p.2))⁻¹ * F D = F (D * (p.1.1 * p.2.1)) := hDm.symm
      _ = F ((D * p.1.1) * p.2.1) := by rw [mul_assoc]
      _ = (ρ p.2)⁻¹ * F (D * p.1.1) := hD2
      _ = (ρ p.2)⁻¹ * ((ρ p.1)⁻¹ * F D) := by rw [hD1]
      _ = (ρ p.1 * ρ p.2)⁻¹ * F D := by rw [_root_.mul_inv_rev, mul_assoc]))
  obtain ⟨ρ₀, hρ_ae, hρ₀_cont⟩ := su11_ae_hom_unitary_continuous hρ_sm hρ_hom
  obtain ⟨u, hu_sm, hF_eq_u⟩ := factor_sl2_unitary_by_su11 hμ hF_sm hρ₀_cont (by
    filter_upwards [hF_ρ, hρ_ae] with h hh hρh; exact hh.mono fun D hD => by rwa [← hρh])
  exact ⟨ρ₀, u, hρ₀_cont, hu_sm, hF_eq_u⟩

omit [CompleteSpace K] [SeparableSpace K] in
private lemma tachyon_good_ae_of_factor {μ : ℝ} (hμ : 0 < μ)
    {α : SL2C → TachyonChart → (K ≃ₗᵢ[ℂ] K)} {αm : SL2C × TachyonChart → (K ≃ₗᵢ[ℂ] K)}
    (hαm_eq : ∀ A : SL2C, ∀ᵐ x ∂(lorentzTachyonicMeasure μ), αm (A, x) = α A x)
    {F : SL2C → (K ≃ₗᵢ[ℂ] K)} {ρ₀ : SU11 →* (K ≃ₗᵢ[ℂ] K)} {u : TachyonChart → (K ≃ₗᵢ[ℂ] K)}
    (hF_rel : ∀ᵐ p ∂((sl2TachyonMeasure μ hμ).prod (sl2TachyonMeasure μ hμ)),
      αm (p.2, tachyonChartOfSL2C μ p.1) = (F p.1)⁻¹ * F (p.2⁻¹ * p.1))
    (hF_eq_u : ∀ᵐ C ∂(sl2TachyonMeasure μ hμ),
      F C = (ρ₀ (tachyonPolarInv μ hμ C).2)⁻¹ * (u (tachyonPolarInv μ hμ C).1)⁻¹) :
    ∀ᵐ B ∂(sl2TachyonMeasure μ hμ), ∀ᵐ x ∂(lorentzTachyonicMeasure μ),
      α B x = u x * ρ₀ (tachyonCocycle μ hμ B x) * (u (boostTachyon μ B⁻¹ x))⁻¹ := by
  have : BorelSpace SL2C := Subtype.borelSpace _
  let ν := lorentzTachyonicMeasure μ; let μS := sl2TachyonMeasure μ hμ
  have : SigmaFinite μS := sigmaFinite_sl2TachyonMeasure μ hμ
  have : Measure.IsMulLeftInvariant μS := isMulLeftInvariant_sl2TachyonMeasure μ hμ
  refine (Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := μS) (ν := μS)).quasiMeasurePreserving.ae hF_rel)).mono fun B hB => ?_
  have hC_both : ∀ᵐ C ∂μS, αm (B, tachyonChartOfSL2C μ C) =
      u (tachyonChartOfSL2C μ C) * ρ₀ (tachyonCocycle μ hμ B (tachyonChartOfSL2C μ C)) *
        (u (boostTachyon μ B⁻¹ (tachyonChartOfSL2C μ C)))⁻¹ := by
    filter_upwards [hB, hF_eq_u, (measurePreserving_mul_left μS B⁻¹).quasiMeasurePreserving.ae hF_eq_u,
      ae_sl2TachyonMeasure_good μ hμ, (measurePreserving_mul_left μS B⁻¹).quasiMeasurePreserving.ae (ae_sl2TachyonMeasure_good μ hμ)] with C h1 h2 h3 hCg hBCg
    simp only [Prod.swap_prod_mk] at h1
    set x := tachyonChartOfSL2C μ C; set r := (tachyonPolarInv μ hμ C).2
    have hCx : (tachyonPolarInv μ hμ C).1 = x := tachyonPolarInv_fst_eq hμ hCg.1
    have hx_ext : x.2 ∈ tachyonExt μ := hCx ▸ hCg.2
    have hC_pol : tachyonPolar μ hμ (x, r) = C := by
      have hpol := tachyonPolar_tachyonPolarInv hμ hCg.1; rwa [show tachyonPolarInv μ hμ C = (x, r) from Prod.ext hCx rfl] at hpol
    have hx_vec : tachyonVec μ x = sl2Act C (tachyonicRep μ) := by
      rw [← hC_pol, tachyonPolar, sl2Act_mul, (stabilizer_tachyonic_eq_SU11 hμ.ne' r.1).mpr r.2, tachyonSection_spec hμ hx_ext]
    have hx_b0 : (sl2Act B⁻¹ (tachyonVec μ x)) 0 ≠ 0 := by rw [hx_vec, ← sl2Act_mul]; exact hBCg.1
    have hBC_pol : B⁻¹ * C = tachyonPolar μ hμ (boostTachyon μ B⁻¹ x, tachyonCocycle μ hμ B⁻¹ (boostTachyon μ B⁻¹ x) * r) := by
      conv_lhs => rw [← hC_pol]; exact tachyonPolar_mul_left hμ B⁻¹ hx_ext hx_b0 r
    have hx1_ext : (boostTachyon μ B⁻¹ x).2 ∈ tachyonExt μ := (boostTachyon_good_spec hx_ext hx_b0).1
    have hBC_inv : tachyonPolarInv μ hμ (B⁻¹ * C) =
        (boostTachyon μ B⁻¹ x, tachyonCocycle μ hμ B⁻¹ (boostTachyon μ B⁻¹ x) * r) := by
      rw [hBC_pol, tachyonPolarInv_tachyonPolar hμ hx1_ext]
    have hBC_fst : (tachyonPolarInv μ hμ (B⁻¹ * C)).1 = boostTachyon μ B⁻¹ x := congr_arg Prod.fst hBC_inv
    have hBC_snd : (tachyonPolarInv μ hμ (B⁻¹ * C)).2 = tachyonCocycle μ hμ B⁻¹ (boostTachyon μ B⁻¹ x) * r := congr_arg Prod.snd hBC_inv
    rw [h1, h2, h3, hCx, hBC_fst, hBC_snd, _root_.mul_inv_rev, inv_inv, inv_inv,
      map_mul, _root_.mul_inv_rev, ← map_inv ρ₀ (tachyonCocycle μ hμ B⁻¹ (boostTachyon μ B⁻¹ x)),
      tachyonCocycle_inv_eq hμ B hx_ext hx_b0]
    simp only [mul_assoc, mul_inv_cancel_left]
  have hprod_ae : ∀ᵐ p ∂(ν.prod su11HaarSub), p.1.2 ∈ tachyonExt μ →
      αm (B, p.1) = u p.1 * ρ₀ (tachyonCocycle μ hμ B p.1) * (u (boostTachyon μ B⁻¹ p.1))⁻¹ :=
    ((measurePreserving_tachyonPolar μ hμ).quasiMeasurePreserving.ae hC_both).mono fun p hp hp_ext => by
      have hch : tachyonChartOfSL2C μ (tachyonPolar μ hμ p) = p.1 := by
        have hinv := tachyonPolarInv_tachyonPolar hμ hp_ext p.2
        have h0 : (sl2Act (tachyonPolar μ hμ p) (tachyonicRep μ)) 0 ≠ 0 := by
          rw [tachyonPolar, sl2Act_mul, (stabilizer_tachyonic_eq_SU11 hμ.ne' p.2.1).mpr p.2.2,
            tachyonSection_spec hμ hp_ext]
          exact mul_ne_zero (tachyonSign_ne_zero p.1.1) (tachyonEnergy_pos hp_ext).ne'
        rw [← tachyonPolarInv_fst_eq hμ h0, hinv]
      rwa [hch] at hp
  have hx_ae : ∀ᵐ x ∂ν, αm (B, x) = u x * ρ₀ (tachyonCocycle μ hμ B x) * (u (boostTachyon μ B⁻¹ x))⁻¹ :=
    ((ae_mem_tachyonExt μ).and (Measure.ae_ae_of_ae_prod hprod_ae)).mono fun x ⟨hx_ext, hx⟩ => hx.exists.choose_spec hx_ext
  filter_upwards [hαm_eq B, hx_ae] with x h1 h2; exact h1.symm.trans h2

omit [CompleteSpace K] in
private lemma tachyon_cocycle_base_exists {μ : ℝ} (hμ : 0 < μ)
    {αm : SL2C × TachyonChart → (K ≃ₗᵢ[ℂ] K)}
    (hαm_sm : ∀ v : K, StronglyMeasurable fun p => αm p v)
    (hαm_coc : ∀ A B : SL2C, ∀ᵐ x ∂(lorentzTachyonicMeasure μ),
      αm (A * B, x) = αm (A, x) * αm (B, boostTachyon μ A⁻¹ x)) :
    ∃ x₀ : TachyonChart, x₀.2 ∈ tachyonExt μ ∧
      ∀ᵐ p ∂((sl2TachyonMeasure μ hμ).prod (sl2TachyonMeasure μ hμ)),
        αm (p.1 * p.2, x₀) = αm (p.1, x₀) * αm (p.2, boostTachyon μ p.1⁻¹ x₀) := by
  let ν := lorentzTachyonicMeasure μ; let μS := sl2TachyonMeasure μ hμ
  have : SigmaFinite μS := sigmaFinite_sl2TachyonMeasure μ hμ
  have : SigmaFinite ν := lorentzTachyonicMeasure_sigmaFinite μ
  have : NeZero ν := ⟨fun h0 => (tachyonSheetBall_measure hμ true).1.ne' (by
    change ν ({true} ×ˢ tachyonBall μ) = 0; rw [h0]; rfl)⟩
  have hmul_m : Measurable fun p : (SL2C × SL2C) × TachyonChart => p.1.1 * p.1.2 :=
    (measurable_fst.comp measurable_fst).mul (measurable_snd.comp measurable_fst)
  have hinv_m : Measurable fun p : (SL2C × SL2C) × TachyonChart => p.1.1⁻¹ :=
    (measurable_fst.comp measurable_fst).inv
  have hbt_m1 := (measurable_boostTachyon_joint μ).comp (hinv_m.prodMk (measurable_snd : Measurable fun p : (SL2C × SL2C) × TachyonChart => p.2))
  have hbt_m : Measurable fun p : (SL2C × SL2C) × TachyonChart => boostTachyon μ p.1.1⁻¹ p.2 := hbt_m1
  let P : (SL2C × SL2C) → TachyonChart → Prop := fun q x =>
    αm (q.1 * q.2, x) = αm (q.1, x) * αm (q.2, boostTachyon μ q.1⁻¹ x)
  have hScoc_m : MeasurableSet {p : (SL2C × SL2C) × TachyonChart | P p.1 p.2} :=
    measurableSet_unitary_eq
      (fun v => (hαm_sm v).comp_measurable (hmul_m.prodMk measurable_snd))
      (stronglyMeasurable_unitary_mul
        (fun v => (hαm_sm v).comp_measurable ((measurable_fst.comp measurable_fst).prodMk measurable_snd))
        (fun v => (hαm_sm v).comp_measurable ((measurable_snd.comp measurable_fst).prodMk hbt_m)))
  have hcomm : ∀ᵐ x ∂ν, ∀ᵐ q ∂(μS.prod μS), P q x :=
    (Measure.ae_ae_comm (p := P) (μ := μS.prod μS) (ν := ν) hScoc_m).mp (ae_of_all _ fun q => hαm_coc q.1 q.2)
  exact ((ae_mem_tachyonExt μ).and hcomm).exists

omit [CompleteSpace K] [SeparableSpace K] in
private lemma tachyon_good_mul {μ : ℝ} (hμ : 0 < μ)
    {α : SL2C → TachyonChart → (K ≃ₗᵢ[ℂ] K)}
    (hα_coc : ∀ A B, ∀ᵐ x ∂(lorentzTachyonicMeasure μ), α (A * B) x = α A x * α B (boostTachyon μ A⁻¹ x))
    {ρ₀ : SU11 →* (K ≃ₗᵢ[ℂ] K)} {u : TachyonChart → (K ≃ₗᵢ[ℂ] K)}
    {A B : SL2C}
    (hA : ∀ᵐ x ∂(lorentzTachyonicMeasure μ), α A x = u x * ρ₀ (tachyonCocycle μ hμ A x) * (u (boostTachyon μ A⁻¹ x))⁻¹)
    (hB : ∀ᵐ x ∂(lorentzTachyonicMeasure μ), α B x = u x * ρ₀ (tachyonCocycle μ hμ B x) * (u (boostTachyon μ B⁻¹ x))⁻¹) :
    ∀ᵐ x ∂(lorentzTachyonicMeasure μ),
      α (A * B) x = u x * ρ₀ (tachyonCocycle μ hμ (A * B) x) * (u (boostTachyon μ (A * B)⁻¹ x))⁻¹ := by
  filter_upwards [hα_coc A B, hA, (measurePreserving_boostTachyon μ A⁻¹).quasiMeasurePreserving.ae_eq_comp hB,
    tachyonCocycle_mul_ae hμ A B, ae_boostTachyon_good μ A⁻¹, ae_boostTachyon_good μ (A * B)⁻¹] with x hc ha hb hcoc hg1 hg12
  simp only [Function.comp_apply] at hb
  obtain ⟨h1_ext, hvec1, _⟩ := boostTachyon_good_spec hg1.1 hg1.2
  have hact_eq : sl2Act B⁻¹ (tachyonVec μ (boostTachyon μ A⁻¹ x)) = sl2Act (A * B)⁻¹ (tachyonVec μ x) := by
    rw [hvec1, ← sl2Act_mul, _root_.mul_inv_rev]
  have hbt_mul : boostTachyon μ (A * B)⁻¹ x = boostTachyon μ B⁻¹ (boostTachyon μ A⁻¹ x) := by
    set y := boostTachyon μ A⁻¹ x
    unfold boostTachyon; rw [if_pos hg12.1, if_pos hg12.2, if_pos h1_ext, if_pos (hact_eq.symm ▸ hg12.2), hact_eq]
  rw [hc, ha, hb, hcoc, hbt_mul, map_mul]
  simp only [mul_assoc, inv_mul_cancel_left]

/-- **Unitary-Operator Measurable Cocycle Reduction on `SL(2, ℂ) = T_μ · SU(1, 1)`:** For ANY
separable complex Hilbert space `K` and any `μ > 0`, every strongly continuous unitary-operator
`SL(2, ℂ)` cocycle `α` on `TachyonicInducedL2 μ K` reduces via a SOT-measurable unitary gauge
field `u : TachyonChart → (K ≃ₗᵢ[ℂ] K)` to a strongly continuous unitary `SU(1, 1)`
representation `ρ₀ : SU11 →* (K ≃ₗᵢ[ℂ] K)`. -/
theorem tachyonic_unitary_cocycle_reduction {μ : ℝ} (hμ : 0 < μ)
    {U' : PoincareCover →* (TachyonicInducedL2 μ K →ₗᵢ[ℂ] TachyonicInducedL2 μ K)}
    (hU'_cont : ∀ φ, Continuous fun A : SL2C => U' (poincareRot A) φ)
    {α : SL2C → TachyonChart → (K ≃ₗᵢ[ℂ] K)}
    (hU'_rot : ∀ A φ, U' (poincareRot A) φ =ᵐ[lorentzTachyonicMeasure μ] fun x => α A x (φ (boostTachyon μ A⁻¹ x)))
    (hα_coc : ∀ A B, ∀ᵐ x ∂(lorentzTachyonicMeasure μ), α (A * B) x = α A x * α B (boostTachyon μ A⁻¹ x)) :
    ∃ (ρ₀ : SU11 →* (K ≃ₗᵢ[ℂ] K)) (u : TachyonChart → (K ≃ₗᵢ[ℂ] K)),
      (∀ v : K, Continuous fun h : SU11 => ρ₀ h v) ∧ (∀ v : K, StronglyMeasurable fun x => u x v) ∧
      (∀ A : SL2C, ∀ᵐ x ∂(lorentzTachyonicMeasure μ),
        α A x = u x * ρ₀ (tachyonCocycle μ hμ A x) * (u (boostTachyon μ A⁻¹ x))⁻¹) := by
  have : BorelSpace SL2C := Subtype.borelSpace _
  let ν := lorentzTachyonicMeasure μ; let μS := sl2TachyonMeasure μ hμ
  have : SigmaFinite μS := sigmaFinite_sl2TachyonMeasure μ hμ
  have : NeZero μS := neZero_sl2TachyonMeasure μ hμ
  have : Measure.IsMulLeftInvariant μS := isMulLeftInvariant_sl2TachyonMeasure μ hμ
  obtain ⟨αm, hαm_sm, hαm_eq⟩ := exists_joint_measurable_unitary_cocycle_tachyon hU'_cont hU'_rot
  have hαm_coc (A B : SL2C) : ∀ᵐ x ∂ν, αm (A * B, x) = αm (A, x) * αm (B, boostTachyon μ A⁻¹ x) := by
    filter_upwards [hαm_eq (A * B), hαm_eq A, hα_coc A B,
      (measurePreserving_boostTachyon μ A⁻¹).quasiMeasurePreserving.ae_eq_comp (hαm_eq B)] with x h1 h2 h3 h4
    simp only [Function.comp_apply] at h4; rw [h1, h2, h4, h3]
  obtain ⟨x₀, hx₀_ext, hx₀⟩ := tachyon_cocycle_base_exists hμ hαm_sm hαm_coc
  let b₀ : SL2C := tachyonSection μ hμ x₀
  let F : SL2C → (K ≃ₗᵢ[ℂ] K) := fun C => αm (b₀ * C⁻¹, x₀)
  have hF_sm (v : K) : StronglyMeasurable fun C : SL2C => F C v :=
    (hαm_sm v).comp_measurable ((continuous_const.mul continuous_inv).measurable.prodMk measurable_const)
  have hqmp_inv : Measure.QuasiMeasurePreserving (fun C : SL2C => b₀ * C⁻¹) μS μS :=
    (measurePreserving_mul_left μS b₀).quasiMeasurePreserving.comp (quasiMeasurePreserving_inv μS)
  have hF_rel : ∀ᵐ p ∂(μS.prod μS), αm (p.2, tachyonChartOfSL2C μ p.1) = (F p.1)⁻¹ * F (p.2⁻¹ * p.1) := by
    have h1 := (qmp_prod_left_tm (ν := μS) hqmp_inv).ae hx₀
    have h2 := (Measure.quasiMeasurePreserving_fst (μ := μS) (ν := μS)).ae (ae_sl2TachyonMeasure_good μ hμ)
    exact (h1.and h2).mono fun p ⟨hp, hgood⟩ => by
      have hact_eq : sl2Act (b₀ * p.1⁻¹)⁻¹ (tachyonVec μ x₀) = sl2Act p.1 (tachyonicRep μ) := by
        rw [_root_.mul_inv_rev, inv_inv, ← tachyonSection_spec hμ hx₀_ext, ← sl2Act_mul, inv_mul_cancel_right]
      have hact : boostTachyon μ (b₀ * p.1⁻¹)⁻¹ x₀ = tachyonChartOfSL2C μ p.1 := by
        unfold boostTachyon tachyonChartOfSL2C
        rw [if_pos hx₀_ext, hact_eq, if_pos hgood.1, if_pos hgood.1]
      have hp' : αm (b₀ * p.1⁻¹ * p.2, x₀) = αm (b₀ * p.1⁻¹, x₀) * αm (p.2, boostTachyon μ (b₀ * p.1⁻¹)⁻¹ x₀) := hp
      rw [hact] at hp'; dsimp [F]
      rw [show b₀ * (p.2⁻¹ * p.1)⁻¹ = b₀ * p.1⁻¹ * p.2 by rw [_root_.mul_inv_rev, inv_inv, mul_assoc], hp', inv_mul_cancel_left]
  obtain ⟨ρ₀, u, hρ₀_cont, hu_sm, hF_eq_u⟩ := extract_su11_rep_from_sl2 hμ hF_sm hF_rel
  have hGood_ae := tachyon_good_ae_of_factor hμ hαm_eq hF_rel hF_eq_u
  refine ⟨ρ₀, u, hρ₀_cont, hu_sm, fun A => ?_⟩
  obtain ⟨B, hB, hAB⟩ := (hGood_ae.and
    (((measurePreserving_mul_left μS A).quasiMeasurePreserving.comp (quasiMeasurePreserving_inv μS)).ae hGood_ae)).exists
  have hEq : A = A * B⁻¹ * B := by group
  rw [hEq]; exact tachyon_good_mul hμ hα_coc hAB hB

end TachyonicCocycleRed
end TachyonicMackey
end
end SymmetryPhysics.Spacetime.Wigner
