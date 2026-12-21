/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.MackeyMasslessMeasure
import EverythingIsALie.Spacetime.Wigner.L2Inequivalence

/-!
# Unconditional Massless Cocycle Reduction and Cyclic Massless Mackey Converse

1. **Jointly Measurable Massless Cocycle Representative (`exists_joint_measurable_cocycle_null`):**
   From strong continuity of a `Circle`-cocycle representation `U'` on `WignerMasslessL2`, extracts
   a jointly measurable representative `αm : SL2C × (Fin 3 → ℝ) → Circle` agreeing with `α A`
   `lorentzNullMeasure`-almost everywhere for every `A : SL2C`.
2. **Measurable Cocycle Reduction on the Future Light Cone (`massless_cocycle_reduction`):** Using
   the exact left-`SL(2, ℂ)`-invariant light-cone measure `sl2NullMeasure` and
   `iso2_ae_hom_circle_classification`, proves that every strongly continuous `Circle`-valued
   `SL(2, ℂ)` cocycle on `WignerMasslessL2` is cohomologous to `(masslessLittleGroupRot A q) ^ k`
   for a unique integer `k : ℤ` (helicity `k/2`).
3. **Unconditional Cyclic Massless Mackey Converse (`mackey_converse_cyclic_massless_unconditional`):**
   Every nontrivial strongly continuous unitary Poincaré representation `U` with a covariant
   momentum PVM `P` concentrated on `momentumOrbit masslessRep` and a PVM-cyclic vector `ψ₀` is
   unitarily equivalent to `(wignerMasslessL2Rep k, wignerMasslessL2PVM k)` for a unique `k : ℤ`,
   with no cocycle-normalization hypothesis.
4. **Concrete Non-Vacuity Check (`mackey_converse_cyclic_massless_unconditional_sanity`):**
   Instantiates the unconditional theorem on `(wignerMasslessL2Rep k, wignerMasslessL2PVM k)` with
   cyclic vector `nullWavepacket`.
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex Matrix MeasureTheory Function Filter TopologicalSpace MackeyPolar MackeyMassless
open scoped Matrix InnerProductSpace ENNReal Topology MackeyPolar MackeyMassless
noncomputable section

/-! ### Section 1: Massless Little-Group Rotation Cocycle & Jointly Measurable Representative -/

/-- The `Circle`-valued massless little-group rotation cocycle `wignerPhaseCircle A (A⁻¹ p(q))`
(set to `1` at `q = 0`). -/
def masslessLittleGroupRot (A : SL2C) (q : Fin 3 → ℝ) : Circle :=
  if hq : q = 0 then 1
  else wignerPhaseCircle A (lightConeChart (boostSpatialNull A⁻¹ q) (boostSpatialNull_ne_zero A⁻¹ hq))

private lemma masslessLittleGroupRot_mul (A B : SL2C) {q : Fin 3 → ℝ} (hq : q ≠ 0) :
    masslessLittleGroupRot (A * B) q = masslessLittleGroupRot A q * masslessLittleGroupRot B (boostSpatialNull A⁻¹ q) := by
  have hq1 := boostSpatialNull_ne_zero A⁻¹ hq; have hq2 := boostSpatialNull_ne_zero B⁻¹ hq1
  have hpt : boostSpatialNull (A * B)⁻¹ q = boostSpatialNull B⁻¹ (boostSpatialNull A⁻¹ q) := by
    rw [_root_.mul_inv_rev, boostSpatialNull_mul]; rfl
  set p := lightConeChart q hq; set p1 := sl2ActLightCone A⁻¹ p; set p2 := sl2ActLightCone B⁻¹ p1
  have hc1 : lightConeChart (boostSpatialNull A⁻¹ q) hq1 = p1 := lightConeChart_boostSpatialNull A⁻¹ hq
  have hc2 : lightConeChart (boostSpatialNull B⁻¹ (boostSpatialNull A⁻¹ q)) hq2 = p2 := by
    rw [lightConeChart_boostSpatialNull B⁻¹ hq1, hc1]
  have hc12 : lightConeChart (boostSpatialNull (A * B)⁻¹ q) (boostSpatialNull_ne_zero (A * B)⁻¹ hq) = p2 := by
    simp_rw [hpt]; exact hc2
  have hp1_eq : sl2ActLightCone B p2 = p1 := by simp only [p2, ← sl2ActLightCone_mul, mul_inv_cancel, sl2ActLightCone_one]
  simp only [masslessLittleGroupRot, hq, hq1, ↓reduceDIte]
  rw [hc12, hc1, hc2, wignerPhaseCircle_mul, hp1_eq]

private lemma masslessWignerISO2_inv_angle (B : SL2C) {q : Fin 3 → ℝ} (hq : q ≠ 0) :
    (masslessWignerISO2 B⁻¹ (lightConeChart q hq)).angle = (masslessLittleGroupRot B q)⁻¹ := by
  have hq1 := boostSpatialNull_ne_zero B⁻¹ hq
  set p := lightConeChart q hq; set p1 := lightConeChart (boostSpatialNull B⁻¹ q) hq1
  have hp1 : sl2ActLightCone B p1 = p := by
    rw [show p1 = sl2ActLightCone B⁻¹ p from lightConeChart_boostSpatialNull B⁻¹ hq,
      ← sl2ActLightCone_mul, mul_inv_cancel, sl2ActLightCone_one]
  have hprod : masslessWignerISO2 B⁻¹ p * masslessWignerISO2 B p1 = 1 := iso2ToSL2C_injective (by
    rw [map_mul, map_one, iso2ToSL2C_masslessWignerISO2, iso2ToSL2C_masslessWignerISO2,
      ← hp1, ← masslessWigner_mul, inv_mul_cancel, masslessWigner_one])
  simp only [masslessLittleGroupRot, hq, ↓reduceDIte]
  exact eq_inv_of_mul_eq_one_left (congr_arg ISO2.angle hprod)

private def projectToCircleNull (z : ℂ) : Circle :=
  if hz : ‖z‖ = 1 then ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩ else 1
private lemma projectToCircleNull_coe (c : Circle) : projectToCircleNull (c : ℂ) = c :=
  Subtype.ext (by simp only [projectToCircleNull, Circle.norm_coe, ↓reduceDIte])
private lemma measurable_projectToCircleNull_val : Measurable fun z : ℂ => (projectToCircleNull z : ℂ) := by
  have heq : (fun z : ℂ => (projectToCircleNull z : ℂ)) = Set.piecewise {z : ℂ | ‖z‖ = 1} (fun z => z) (fun _ => (1 : ℂ)) :=
    funext fun z => by by_cases hz : ‖z‖ = 1 <;> simp [projectToCircleNull, Set.piecewise, hz]
  rw [heq]; exact Measurable.piecewise (isClosed_eq continuous_norm continuous_const).measurableSet measurable_id measurable_const
private lemma measurable_circle_inv_val_null {X : Type*} [MeasurableSpace X] {f : X → Circle}
    (hf : Measurable fun x => (f x : ℂ)) : Measurable fun x => ((f x)⁻¹ : ℂ) := by
  have heq : (fun x => ((f x)⁻¹ : ℂ)) = fun x => starRingEnd ℂ (f x : ℂ) := funext fun x => Circle.coe_inv_eq_conj (f x)
  rw [heq]; exact Complex.continuous_conj.measurable.comp hf
private lemma measurable_circle_zpow_val {X : Type*} [MeasurableSpace X] (k : ℤ) {f : X → Circle}
    (hf : Measurable fun x => (f x : ℂ)) : Measurable fun x => ((f x ^ k : Circle) : ℂ) := by
  have heq : (fun x => ((f x ^ k : Circle) : ℂ)) = fun x => (f x : ℂ) ^ k := funext fun x => Circle.coe_zpow (f x) k
  rw [heq]; cases k with
  | ofNat n => exact hf.pow_const n
  | negSucc n => simp only [zpow_negSucc]; exact (hf.pow_const (n + 1)).inv

private lemma exists_joint_measurable_cocycle_null
    {U' : PoincareCover →* (WignerMasslessL2 →ₗᵢ[ℂ] WignerMasslessL2)}
    (hU'_cont : ∀ φ, Continuous fun A : SL2C => U' (poincareRot A) φ)
    {α : SL2C → (Fin 3 → ℝ) → Circle}
    (hU'_rot : ∀ A φ, U' (poincareRot A) φ =ᵐ[lorentzNullMeasure] fun q => (α A q : ℂ) * φ (boostSpatialNull A⁻¹ q)) :
    ∃ αm : SL2C × (Fin 3 → ℝ) → Circle,
      Measurable (fun p => (αm p : ℂ)) ∧ ∀ A : SL2C, ∀ᵐ q ∂lorentzNullMeasure, αm (A, q) = α A q := by
  obtain ⟨F, hF_m, hF_ae⟩ := continuous_lp_joint_measurable (hU'_cont nullWavepacket)
  have hg_shift_m : Measurable fun p : SL2C × (Fin 3 → ℝ) => nullWaveFn (boostSpatialNull p.1⁻¹ p.2) :=
    (continuous_nullWaveFn.comp
      (continuous_boostSpatialNull_joint.comp ((continuous_inv.comp continuous_fst).prodMk continuous_snd))).measurable
  let raw : SL2C × (Fin 3 → ℝ) → ℂ := fun p => F p / nullWaveFn (boostSpatialNull p.1⁻¹ p.2)
  let αm : SL2C × (Fin 3 → ℝ) → Circle := fun p => projectToCircleNull (raw p)
  refine ⟨αm, measurable_projectToCircleNull_val.comp (hF_m.div hg_shift_m), fun A => ?_⟩
  filter_upwards [hF_ae A, hU'_rot A nullWavepacket, ae_ne_zero_null,
    (measurePreserving_boostSpatialNull A⁻¹).quasiMeasurePreserving.ae_eq_comp nullWaveFn_memLp.coeFn_toLp] with q h1 h2 hq0 h3
  simp only [Function.comp_apply] at h3
  have hne : nullWaveFn (boostSpatialNull A⁻¹ q) ≠ 0 := by
    simp only [nullWaveFn]
    exact Complex.ofReal_ne_zero.mpr (mul_pos (lightConeEnergy_pos (boostSpatialNull_ne_zero A⁻¹ hq0)) (Real.exp_pos _)).ne'
  have hraw_eq : raw (A, q) = (α A q : ℂ) := by
    dsimp [raw]; rw [h1, h2, show nullWavepacket (boostSpatialNull A⁻¹ q) = nullWaveFn (boostSpatialNull A⁻¹ q) from h3,
      mul_div_cancel_right₀ _ hne]
  dsimp [αm]; rw [hraw_eq, projectToCircleNull_coe]

/-! ### Section 2: Product Reassociation & Massless Cocycle Reduction Helpers -/

private lemma measurePreserving_reassoc_sl2_iso2 :
    MeasurePreserving (fun p : SL2C × (ISO2 × SL2C) => (p.2.1, (p.1, p.2.2)))
      (sl2NullMeasure.prod (iso2Haar.prod sl2NullMeasure))
      (iso2Haar.prod (sl2NullMeasure.prod sl2NullMeasure)) := by
  have : SigmaFinite sl2NullMeasure := sigmaFinite_sl2NullMeasure; let μS := sl2NullMeasure
  have h1 : MeasurePreserving (fun p : (SL2C × ISO2) × SL2C => ((p.1.2, p.1.1), p.2))
      ((μS.prod iso2Haar).prod μS) ((iso2Haar.prod μS).prod μS) :=
    (Measure.measurePreserving_swap (μ := μS) (ν := iso2Haar)).prod (MeasurePreserving.id μS)
  simpa [Function.comp_def, MeasurableEquiv.prodAssoc, Equiv.prodAssoc] using
    (measurePreserving_prodAssoc iso2Haar μS μS).comp (h1.comp (measurePreserving_prodAssoc μS iso2Haar μS).symm)

private lemma measurePreserving_reassoc_iso2_mom :
    MeasurePreserving (fun p : ISO2 × ((Fin 3 → ℝ) × ISO2) => ((p.2.1, p.1), p.2.2))
      (iso2Haar.prod (lorentzNullMeasure.prod iso2Haar))
      ((lorentzNullMeasure.prod iso2Haar).prod iso2Haar) := by
  let μ := lorentzNullMeasure
  have h1 : MeasurePreserving (fun p : (ISO2 × (Fin 3 → ℝ)) × ISO2 => ((p.1.2, p.1.1), p.2))
      ((iso2Haar.prod μ).prod iso2Haar) ((μ.prod iso2Haar).prod iso2Haar) :=
    (Measure.measurePreserving_swap (μ := iso2Haar) (ν := μ)).prod (MeasurePreserving.id iso2Haar)
  simpa [Function.comp_def, MeasurableEquiv.prodAssoc, Equiv.prodAssoc] using
    h1.comp (measurePreserving_prodAssoc iso2Haar μ iso2Haar).symm

private lemma qmp_prod_left_null {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α → α} (hf : Measure.QuasiMeasurePreserving f μ μ) :
    Measure.QuasiMeasurePreserving (fun p : α × β => (f p.1, p.2)) (μ.prod ν) (μ.prod ν) :=
  ⟨hf.measurable.prodMap measurable_id, by
    rw [show (fun p : α × β => (f p.1, p.2)) = Prod.map f id from rfl,
      ← Measure.map_prod_map μ ν hf.measurable measurable_id, Measure.map_id]
    exact hf.absolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl⟩

private lemma cocycle_shift_to_sl2_fn_null
    {αm : SL2C × (Fin 3 → ℝ) → Circle} (hαm_m : Measurable fun p => (αm p : ℂ))
    (hαm_coc : ∀ A B, ∀ᵐ q ∂lorentzNullMeasure, αm (A * B, q) = αm (A, q) * αm (B, boostSpatialNull A⁻¹ q)) :
    ∃ F : SL2C → Circle, Measurable (fun C => (F C : ℂ)) ∧
      ∀ᵐ p ∂(sl2NullMeasure.prod sl2NullMeasure),
        αm (p.2, boostSpatialNull p.1 nullBaseSpatial) = (F p.1)⁻¹ * F (p.2⁻¹ * p.1) := by
  let μ := lorentzNullMeasure; let μS := sl2NullMeasure
  have : SigmaFinite μS := sigmaFinite_sl2NullMeasure; have : NeZero μS := neZero_sl2NullMeasure
  have : Measure.IsMulLeftInvariant μS := isMulLeftInvariant_sl2NullMeasure
  have : NeZero μ := ⟨fun h0 => lorentzNullMeasure_nullShell1_pos.ne' (by change μ (nullShell 1) = 0; rw [h0]; rfl)⟩
  let Scoc : Set ((SL2C × SL2C) × (Fin 3 → ℝ)) :=
    {p | αm (p.1.1 * p.1.2, p.2) = αm (p.1.1, p.2) * αm (p.1.2, boostSpatialNull p.1.1⁻¹ p.2)}
  have hScoc_m : MeasurableSet Scoc := by
    have hL : Measurable fun p : (SL2C × SL2C) × (Fin 3 → ℝ) => (αm (p.1.1 * p.1.2, p.2) : ℂ) :=
      hαm_m.comp ((continuous_mul.comp continuous_fst).prodMk continuous_snd).measurable
    have hA : Measurable fun p : (SL2C × SL2C) × (Fin 3 → ℝ) => (αm (p.1.1, p.2) : ℂ) :=
      hαm_m.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd).measurable
    have hB : Measurable fun p : (SL2C × SL2C) × (Fin 3 → ℝ) => (αm (p.1.2, boostSpatialNull p.1.1⁻¹ p.2) : ℂ) :=
      hαm_m.comp ((continuous_snd.comp continuous_fst).prodMk
        (continuous_boostSpatialNull_joint.comp ((continuous_inv.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd))).measurable
    have heq : Scoc = {p | (αm (p.1.1 * p.1.2, p.2) : ℂ) =
        (αm (p.1.1, p.2) : ℂ) * (αm (p.1.2, boostSpatialNull p.1.1⁻¹ p.2) : ℂ)} := by
      ext p; exact ⟨fun h => congr_arg (fun c : Circle => (c : ℂ)) h, fun h => Subtype.ext h⟩
    rw [heq]; exact measurableSet_eq_fun hL (hA.mul hB)
  obtain ⟨q₀, hq₀_ne, hq₀⟩ := (ae_ne_zero_null.and ((Measure.ae_ae_comm (μ := μS.prod μS) (ν := μ) hScoc_m).mp
    (ae_of_all _ fun p => hαm_coc p.1 p.2))).exists
  let b₀ : SL2C := masslessBoost (lightConeChart q₀ hq₀_ne)
  have hb₀_base : boostSpatialNull b₀ nullBaseSpatial = q₀ := by
    simp only [boostSpatialNull, nullBaseSpatial_ne_zero, ↓reduceDIte]
    rw [lightConeChart_nullBaseSpatial, sl2ActLightCone_masslessBoost, spatialOfLightCone_lightConeChart]
  let F : SL2C → Circle := fun C => αm (b₀ * C⁻¹, q₀)
  have hF_m : Measurable fun C => (F C : ℂ) := hαm_m.comp (((continuous_const.mul continuous_inv).prodMk continuous_const).measurable)
  have hqmp_shift : Measure.QuasiMeasurePreserving (fun p : SL2C × SL2C => (b₀ * p.1⁻¹, p.2)) (μS.prod μS) (μS.prod μS) :=
    qmp_prod_left_null ((measurePreserving_mul_left μS b₀).quasiMeasurePreserving.comp (quasiMeasurePreserving_inv μS))
  refine ⟨F, hF_m, (hqmp_shift.ae hq₀).mono fun p hp => ?_⟩
  have hact : boostSpatialNull (b₀ * p.1⁻¹)⁻¹ q₀ = boostSpatialNull p.1 nullBaseSpatial := by
    rw [← hb₀_base, ← Function.comp_apply (f := boostSpatialNull _), ← boostSpatialNull_mul, _root_.mul_inv_rev, inv_inv,
      mul_assoc, inv_mul_cancel, mul_one]
  have hp' : αm (b₀ * p.1⁻¹ * p.2, q₀) = αm (b₀ * p.1⁻¹, q₀) * αm (p.2, boostSpatialNull (b₀ * p.1⁻¹)⁻¹ q₀) := hp
  rw [hact] at hp'; dsimp [F]; rw [show b₀ * (p.2⁻¹ * p.1)⁻¹ = b₀ * p.1⁻¹ * p.2 by rw [_root_.mul_inv_rev, inv_inv, mul_assoc],
    hp', inv_mul_cancel_left]

private lemma sl2_fn_right_iso2_equivariant
    {αm : SL2C × (Fin 3 → ℝ) → Circle} {F : SL2C → Circle} (hF_m : Measurable fun C => (F C : ℂ))
    (hF_rel : ∀ᵐ p ∂(sl2NullMeasure.prod sl2NullMeasure),
      αm (p.2, boostSpatialNull p.1 nullBaseSpatial) = (F p.1)⁻¹ * F (p.2⁻¹ * p.1)) :
    ∃ k' : ℤ, ∀ᵐ h ∂iso2Haar, ∀ᵐ D ∂sl2NullMeasure, F (D * iso2ToSL2C h) = F D * h.angle ^ k' := by
  let μS := sl2NullMeasure
  have : SigmaFinite μS := sigmaFinite_sl2NullMeasure; have : NeZero μS := neZero_sl2NullMeasure
  have : Measure.IsMulLeftInvariant μS := isMulLeftInvariant_sl2NullMeasure
  let G : SL2C → ISO2 → Circle := fun D h => F (D * iso2ToSL2C h) * (F D)⁻¹
  have hG_inv (h : ISO2) : ∀ᵐ p ∂(μS.prod μS), G p.2 h = G p.1 h := by
    have hshift_h := qmp_prod_left_null (ν := μS) (measurePreserving_mul_right_iso2 h).quasiMeasurePreserving
    have hboth : ∀ᵐ p ∂(μS.prod μS), G (p.2⁻¹ * p.1) h = G p.1 h := by
      filter_upwards [hF_rel, hshift_h.ae hF_rel] with p h1 h2
      rw [boostSpatialNull_mul, Function.comp_apply, boostSpatialNull_iso2_base h] at h2
      have heq := h1.symm.trans h2
      dsimp [G]; rw [mul_assoc]
      calc F (p.2⁻¹ * (p.1 * iso2ToSL2C h)) * (F (p.2⁻¹ * p.1))⁻¹
          = F (p.1 * iso2ToSL2C h) * ((F (p.1 * iso2ToSL2C h))⁻¹ * F (p.2⁻¹ * (p.1 * iso2ToSL2C h))) * (F (p.2⁻¹ * p.1))⁻¹ := by rw [mul_inv_cancel_left]
        _ = F (p.1 * iso2ToSL2C h) * ((F p.1)⁻¹ * F (p.2⁻¹ * p.1)) * (F (p.2⁻¹ * p.1))⁻¹ := by rw [← heq]
        _ = F (p.1 * iso2ToSL2C h) * (F p.1)⁻¹ := by rw [mul_assoc, mul_inv_cancel_right]
    have hGh_m : Measurable fun D : SL2C => (G D h : ℂ) :=
      (hF_m.comp (continuous_mul_const (iso2ToSL2C h)).measurable).mul (measurable_circle_inv_val_null hF_m)
    have hmeas_G : MeasurableSet {p : SL2C × SL2C | G p.2 h = G p.1 h} := by
      have heq : {p : SL2C × SL2C | G p.2 h = G p.1 h} = {p : SL2C × SL2C | (G p.2 h : ℂ) = (G p.1 h : ℂ)} := by
        ext p; exact ⟨fun h => congr_arg (fun c : Circle => (c : ℂ)) h, fun h => Subtype.ext h⟩
      rw [heq]; exact measurableSet_eq_fun (hGh_m.comp measurable_snd) (hGh_m.comp measurable_fst)
    refine (Measure.ae_prod_iff_ae_ae hmeas_G).mpr ((Measure.ae_ae_of_ae_prod hboth).mono fun C hC => ?_)
    have hqmp_C := (measurePreserving_mul_left μS C).quasiMeasurePreserving.comp (quasiMeasurePreserving_inv μS)
    refine (hqmp_C.ae hC).mono fun D hD => ?_
    have hsimp : (C * D⁻¹)⁻¹ * C = D := by rw [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    change G ((C * D⁻¹)⁻¹ * C) h = G C h at hD; rwa [hsimp] at hD
  let SG : Set (ISO2 × (SL2C × SL2C)) := {p | G p.2.2 p.1 = G p.2.1 p.1}
  have hSG_m : MeasurableSet SG := by
    have hL : Measurable fun p : ISO2 × (SL2C × SL2C) => (G p.2.2 p.1 : ℂ) :=
      (hF_m.comp ((continuous_snd.comp continuous_snd).mul (continuous_iso2ToSL2C.comp continuous_fst)).measurable).mul
        ((measurable_circle_inv_val_null hF_m).comp (measurable_snd.comp measurable_snd))
    have hA : Measurable fun p : ISO2 × (SL2C × SL2C) => (G p.2.1 p.1 : ℂ) :=
      (hF_m.comp ((continuous_fst.comp continuous_snd).mul (continuous_iso2ToSL2C.comp continuous_fst)).measurable).mul
        ((measurable_circle_inv_val_null hF_m).comp (measurable_fst.comp measurable_snd))
    have heq : SG = {p : ISO2 × (SL2C × SL2C) | (G p.2.2 p.1 : ℂ) = (G p.2.1 p.1 : ℂ)} := by
      ext p; exact ⟨fun h => congr_arg (fun c : Circle => (c : ℂ)) h, fun h => Subtype.ext h⟩
    rw [heq]; exact measurableSet_eq_fun hL hA
  obtain ⟨C₀, hC₀⟩ := (Measure.ae_ae_of_ae_prod (measurePreserving_reassoc_sl2_iso2.quasiMeasurePreserving.ae
    ((Measure.ae_prod_iff_ae_ae hSG_m).mpr (ae_of_all _ hG_inv)))).exists
  let χ : ISO2 → Circle := fun h => G C₀ h
  have hχ_m : Measurable fun h => (χ h : ℂ) := (hF_m.comp ((continuous_const.mul continuous_iso2ToSL2C).measurable)).mul measurable_const
  have hF_χ : ∀ᵐ h ∂iso2Haar, ∀ᵐ D ∂μS, F (D * iso2ToSL2C h) = F D * χ h :=
    (Measure.ae_ae_of_ae_prod hC₀).mono fun h hh => hh.mono fun D hD => by
      have : F (D * iso2ToSL2C h) * (F D)⁻¹ = χ h := hD
      rw [← inv_mul_cancel_right (F (D * iso2ToSL2C h)) (F D), this, mul_comm]
  have hχ_hom : ∀ᵐ p ∂(iso2Haar.prod iso2Haar), χ (p.1 * p.2) = χ p.1 * χ p.2 := by
    have hmul := (quasiMeasurePreserving_mul (μ := iso2Haar) (ν := iso2Haar)).ae hF_χ
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := iso2Haar) (ν := iso2Haar)).ae hF_χ
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := iso2Haar) (ν := iso2Haar)).ae hF_χ
    filter_upwards [hmul, h1, h2] with p hpm hp1 hp2
    obtain ⟨D, hDm, hD1, hD2⟩ := (hpm.and (hp1.and ((measurePreserving_mul_right_iso2 p.1).quasiMeasurePreserving.ae hp2))).exists
    exact mul_left_cancel (calc F D * χ (p.1 * p.2) = F (D * (iso2ToSL2C p.1 * iso2ToSL2C p.2)) := by rw [← map_mul]; exact hDm.symm
      _ = F ((D * iso2ToSL2C p.1) * iso2ToSL2C p.2) := by rw [mul_assoc]
      _ = F (D * iso2ToSL2C p.1) * χ p.2 := hD2
      _ = (F D * χ p.1) * χ p.2 := by rw [hD1]
      _ = F D * (χ p.1 * χ p.2) := by rw [mul_assoc])
  obtain ⟨k', hk', _⟩ := iso2_ae_hom_circle_classification hχ_m hχ_hom
  exact ⟨k', (hF_χ.and hk').mono fun h ⟨hh, hk⟩ => hh.mono fun D hD => by simpa [hk] using hD⟩

private lemma factor_sl2_fn_by_iso2 {k' : ℤ}
    {F : SL2C → Circle} (hF_m : Measurable fun C => (F C : ℂ))
    (hF_eqv : ∀ᵐ h ∂iso2Haar, ∀ᵐ D ∂sl2NullMeasure, F (D * iso2ToSL2C h) = F D * h.angle ^ k') :
    ∃ u : (Fin 3 → ℝ) → Circle, Measurable (fun q => (u q : ℂ)) ∧
      ∀ᵐ C ∂sl2NullMeasure, F C = (u (boostSpatialNull C nullBaseSpatial))⁻¹ * (masslessWignerISO2 C masslessBase).angle ^ k' := by
  let μ := lorentzNullMeasure
  have hF_right : ∀ᵐ h ∂iso2Haar, ∀ᵐ p ∂(μ.prod iso2Haar), F (nullPolar (p.1, p.2 * h)) = F (nullPolar p) * h.angle ^ k' :=
    hF_eqv.mono fun h hh => (measurePreserving_nullPolar.quasiMeasurePreserving.ae hh).mono fun ⟨q, g⟩ hp => by
      simpa [nullPolar_mul_right_iso2] using hp
  have hS1_m : MeasurableSet {x : ISO2 × ((Fin 3 → ℝ) × ISO2) |
      F (nullPolar (x.2.1, x.2.2 * x.1)) = F (nullPolar x.2) * x.1.angle ^ k'} := by
    have hL : Measurable fun x : ISO2 × ((Fin 3 → ℝ) × ISO2) => (F (nullPolar (x.2.1, x.2.2 * x.1)) : ℂ) :=
      hF_m.comp (measurable_nullPolar.comp ((measurable_fst.comp measurable_snd).prodMk ((measurable_snd.comp measurable_snd).mul measurable_fst)))
    have hA : Measurable fun x : ISO2 × ((Fin 3 → ℝ) × ISO2) => (F (nullPolar x.2) : ℂ) := hF_m.comp (measurable_nullPolar.comp measurable_snd)
    have hB : Measurable fun x : ISO2 × ((Fin 3 → ℝ) × ISO2) => ((x.1.angle ^ k' : Circle) : ℂ) :=
      measurable_circle_zpow_val k' (continuous_subtype_val.comp (continuous_iso2_angle.comp continuous_fst)).measurable
    have heq : {x : ISO2 × ((Fin 3 → ℝ) × ISO2) | F (nullPolar (x.2.1, x.2.2 * x.1)) = F (nullPolar x.2) * x.1.angle ^ k'} =
        {x | (F (nullPolar (x.2.1, x.2.2 * x.1)) : ℂ) = (F (nullPolar x.2) : ℂ) * ((x.1.angle ^ k' : Circle) : ℂ)} := by
      ext x; exact ⟨fun h => by simpa using congr_arg (fun c : Circle => (c : ℂ)) h, fun h => Subtype.ext h⟩
    rw [heq]; exact measurableSet_eq_fun hL (hA.mul hB)
  have hF_swap : ∀ᵐ p ∂(μ.prod iso2Haar), ∀ᵐ w ∂iso2Haar,
      F (nullPolar p) * (p.2.angle ^ k')⁻¹ = F (nullPolar (p.1, w)) * (w.angle ^ k')⁻¹ := by
    refine ((Measure.ae_ae_comm (μ := iso2Haar) (ν := μ.prod iso2Haar) hS1_m).mp hF_right).mono fun p hp => ?_
    refine ((measurePreserving_mul_left iso2Haar p.2⁻¹).quasiMeasurePreserving.ae hp).mono fun w hw => ?_
    have hw' : F (nullPolar (p.1, w)) = F (nullPolar p) * (p.2⁻¹ * w).angle ^ k' := by simpa [mul_inv_cancel_left] using hw
    have hang : (p.2⁻¹ * w).angle ^ k' = (p.2.angle ^ k')⁻¹ * w.angle ^ k' := by
      change (p.2.angle⁻¹ * w.angle) ^ k' = _; rw [mul_zpow, _root_.inv_zpow]
    rw [hw', hang]; group
  have hS2_m : MeasurableSet {x : ((Fin 3 → ℝ) × ISO2) × ISO2 |
      F (nullPolar x.1) * (x.1.2.angle ^ k')⁻¹ = F (nullPolar (x.1.1, x.2)) * (x.2.angle ^ k')⁻¹} := by
    have hL : Measurable fun x : ((Fin 3 → ℝ) × ISO2) × ISO2 => ((F (nullPolar x.1) * (x.1.2.angle ^ k')⁻¹ : Circle) : ℂ) :=
      (hF_m.comp (measurable_nullPolar.comp measurable_fst)).mul
        (measurable_circle_inv_val_null (measurable_circle_zpow_val k' (continuous_subtype_val.comp (continuous_iso2_angle.comp (continuous_snd.comp continuous_fst))).measurable))
    have hA : Measurable fun x : ((Fin 3 → ℝ) × ISO2) × ISO2 => ((F (nullPolar (x.1.1, x.2)) * (x.2.angle ^ k')⁻¹ : Circle) : ℂ) :=
      (hF_m.comp (measurable_nullPolar.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul
        (measurable_circle_inv_val_null (measurable_circle_zpow_val k' (continuous_subtype_val.comp (continuous_iso2_angle.comp continuous_snd)).measurable))
    have heq : {x : ((Fin 3 → ℝ) × ISO2) × ISO2 |
        F (nullPolar x.1) * (x.1.2.angle ^ k')⁻¹ = F (nullPolar (x.1.1, x.2)) * (x.2.angle ^ k')⁻¹} =
        {x | ((F (nullPolar x.1) * (x.1.2.angle ^ k')⁻¹ : Circle) : ℂ) = ((F (nullPolar (x.1.1, x.2)) * (x.2.angle ^ k')⁻¹ : Circle) : ℂ)} := by
      ext x; exact ⟨fun h => congr_arg (fun c : Circle => (c : ℂ)) h, fun h => Subtype.ext h⟩
    rw [heq]; exact measurableSet_eq_fun hL hA
  have hw₀_ae : ∀ᵐ w₀ ∂iso2Haar, ∀ᵐ p ∂(μ.prod iso2Haar),
      F (nullPolar p) * (p.2.angle ^ k')⁻¹ = F (nullPolar (p.1, w₀)) * (w₀.angle ^ k')⁻¹ :=
    (Measure.ae_ae_of_ae_prod (measurePreserving_reassoc_iso2_mom.quasiMeasurePreserving.ae
      ((Measure.ae_prod_iff_ae_ae hS2_m).mpr hF_swap))).mono fun w₀ hw => hw.mono fun p hp => hp.symm
  obtain ⟨w₀, hw₀⟩ := hw₀_ae.exists
  let u : (Fin 3 → ℝ) → Circle := fun q => (F (nullPolar (q, w₀)) * (w₀.angle ^ k')⁻¹)⁻¹
  have hu_m : Measurable fun q => (u q : ℂ) :=
    measurable_circle_inv_val_null ((hF_m.comp (measurable_nullPolar.comp (measurable_id.prodMk measurable_const))).mul measurable_const)
  refine ⟨u, hu_m, (measurePreserving_nullPolarInv.quasiMeasurePreserving.ae hw₀).mono fun C hC => ?_⟩
  rw [nullPolar_nullPolarInv] at hC
  change F C * ((masslessWignerISO2 C masslessBase).angle ^ k')⁻¹ =
    F (nullPolar (boostSpatialNull C nullBaseSpatial, w₀)) * (w₀.angle ^ k')⁻¹ at hC
  dsimp [u]; rw [inv_inv]
  calc F C = (F C * ((masslessWignerISO2 C masslessBase).angle ^ k')⁻¹) * (masslessWignerISO2 C masslessBase).angle ^ k' := by group
    _ = _ := by rw [hC]

private lemma masslessWignerISO2_nullPolar {q : Fin 3 → ℝ} (hq : q ≠ 0) (h : ISO2) :
    masslessWignerISO2 (nullPolar (q, h)) masslessBase = h :=
  congr_arg Prod.snd (nullPolarInv_nullPolar hq h)

private lemma massless_cocycle_helicity_unique {k₁ k₂ : ℤ}
    {u₁ u₂ : (Fin 3 → ℝ) → Circle} (hu₁ : Measurable fun q => (u₁ q : ℂ)) (hu₂ : Measurable fun q => (u₂ q : ℂ))
    (hrel : ∀ A : SL2C, ∀ᵐ q ∂lorentzNullMeasure,
      u₁ q * (u₁ (boostSpatialNull A⁻¹ q))⁻¹ * (masslessLittleGroupRot A q) ^ k₁ =
      u₂ q * (u₂ (boostSpatialNull A⁻¹ q))⁻¹ * (masslessLittleGroupRot A q) ^ k₂) : k₁ = k₂ := by
  have : SigmaFinite sl2NullMeasure := sigmaFinite_sl2NullMeasure
  have : NeZero sl2NullMeasure := neZero_sl2NullMeasure
  have : Measure.IsMulLeftInvariant sl2NullMeasure := isMulLeftInvariant_sl2NullMeasure
  have : NeZero lorentzNullMeasure := ⟨fun h0 => lorentzNullMeasure_nullShell1_pos.ne' (by rw [h0]; rfl)⟩
  let v : (Fin 3 → ℝ) → Circle := fun q => u₁ q * (u₂ q)⁻¹
  have hv_m : Measurable fun q => (v q : ℂ) := hu₁.mul (measurable_circle_inv_val_null hu₂)
  let d : ℤ := k₁ - k₂
  let H : SL2C → Circle := fun C => (v (boostSpatialNull C nullBaseSpatial))⁻¹ * (masslessWignerISO2 C masslessBase).angle ^ (-d)
  have hH_m : Measurable fun C => (H C : ℂ) :=
    (measurable_circle_inv_val_null (hv_m.comp (measurable_fst.comp measurable_nullPolarInv))).mul
      (measurable_circle_zpow_val (-d) ((continuous_subtype_val.comp continuous_iso2_angle).measurable.comp (measurable_snd.comp measurable_nullPolarInv)))
  have hH_inv (A : SL2C) : ∀ᵐ C ∂sl2NullMeasure, H (A⁻¹ * C) = H C := by
    have hprod : ∀ᵐ p ∂(lorentzNullMeasure.prod iso2Haar), H (A⁻¹ * nullPolar p) = H (nullPolar p) := by
      have hq_ae : ∀ᵐ q ∂lorentzNullMeasure, q ≠ 0 ∧ v q * (v (boostSpatialNull A⁻¹ q))⁻¹ * (masslessLittleGroupRot A q) ^ d = 1 :=
        (ae_ne_zero_null.and (hrel A)).mono fun q ⟨hq0, hq⟩ => ⟨hq0, by
          have h1 : (masslessLittleGroupRot A q) ^ d = (masslessLittleGroupRot A q) ^ k₁ * ((masslessLittleGroupRot A q) ^ k₂)⁻¹ := _root_.zpow_sub _ k₁ k₂
          have halg (a₁ a₂ b₁ b₂ c₁ c₂ : Circle) (h : a₁ * b₁⁻¹ * c₁ = a₂ * b₂⁻¹ * c₂) :
              (a₁ * a₂⁻¹) * (b₁ * b₂⁻¹)⁻¹ * (c₁ * c₂⁻¹) = 1 := by
            have h' : (a₁ * b₁⁻¹ * c₁) * (a₂ * b₂⁻¹ * c₂)⁻¹ = 1 := by rw [h, mul_inv_cancel]
            rw [← h']; simp only [mul_inv, inv_inv]; ac_rfl
          dsimp [v]; rw [h1]; exact halg _ _ _ _ _ _ hq⟩
      refine ((Measure.quasiMeasurePreserving_fst (μ := lorentzNullMeasure) (ν := iso2Haar)).ae hq_ae).mono fun p ⟨hq0, hq⟩ => ?_
      rcases p with ⟨q, g⟩
      have hq1 := boostSpatialNull_ne_zero A⁻¹ hq0
      dsimp only [H]
      rw [nullPolar_mul_left A⁻¹ hq0 g, boostSpatialNull_nullPolar hq0 g, masslessWignerISO2_nullPolar hq0 g,
        boostSpatialNull_nullPolar hq1 _, masslessWignerISO2_nullPolar hq1 _]
      have hang : (masslessWignerISO2 A⁻¹ (lightConeChart q hq0) * g).angle ^ (-d) = (masslessLittleGroupRot A q) ^ d * g.angle ^ (-d) := by
        change ((masslessWignerISO2 A⁻¹ (lightConeChart q hq0)).angle * g.angle) ^ (-d) = _
        rw [mul_zpow, masslessWignerISO2_inv_angle A hq0, _root_.inv_zpow, _root_.zpow_neg, inv_inv]
      rw [hang]
      calc (v (boostSpatialNull A⁻¹ q))⁻¹ * ((masslessLittleGroupRot A q) ^ d * g.angle ^ (-d))
          = (v q)⁻¹ * (v q * (v (boostSpatialNull A⁻¹ q))⁻¹ * (masslessLittleGroupRot A q) ^ d) * g.angle ^ (-d) := by
              rw [← mul_assoc (v q)⁻¹, inv_mul_cancel_left, mul_assoc]
        _ = (v q)⁻¹ * g.angle ^ (-d) := by rw [hq, mul_one]
    exact (measurePreserving_nullPolarInv.quasiMeasurePreserving.ae hprod).mono fun C hC => by simpa [nullPolar_nullPolarInv] using hC
  have hmeas_H : MeasurableSet {p : SL2C × SL2C | H (p.1⁻¹ * p.2) = H p.2} := by
    have heq : {p : SL2C × SL2C | H (p.1⁻¹ * p.2) = H p.2} = {p | (H (p.1⁻¹ * p.2) : ℂ) = (H p.2 : ℂ)} := by
      ext p; exact ⟨fun h => congr_arg (fun c : Circle => (c : ℂ)) h, fun h => Subtype.ext h⟩
    rw [heq]; exact measurableSet_eq_fun (hH_m.comp ((continuous_inv.comp continuous_fst).mul continuous_snd).measurable) (hH_m.comp measurable_snd)
  obtain ⟨C₀, hC₀⟩ := ((Measure.ae_ae_comm (μ := sl2NullMeasure) (ν := sl2NullMeasure) hmeas_H).mp (ae_of_all _ hH_inv)).exists
  have hH_const : ∀ᵐ D ∂sl2NullMeasure, H D = H C₀ := by
    refine (((measurePreserving_mul_left sl2NullMeasure C₀).quasiMeasurePreserving.comp (quasiMeasurePreserving_inv sl2NullMeasure)).ae hC₀).mono fun D hD => ?_
    have hsimp : (C₀ * D⁻¹)⁻¹ * C₀ = D := by rw [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    change H ((C₀ * D⁻¹)⁻¹ * C₀) = H C₀ at hD; rwa [hsimp] at hD
  have hprod_c : ∀ᵐ p ∂(lorentzNullMeasure.prod iso2Haar), p.1 ≠ 0 → (v p.1)⁻¹ * p.2.angle ^ (-d) = H C₀ :=
    (measurePreserving_nullPolar.quasiMeasurePreserving.ae hH_const).mono fun p hp hq0 => by
      rcases p with ⟨q, g⟩; dsimp only [H] at hp; rwa [boostSpatialNull_nullPolar hq0 g, masslessWignerISO2_nullPolar hq0 g] at hp
  obtain ⟨q₀, hq₀_ne, hq₀⟩ := (ae_ne_zero_null.and (Measure.ae_ae_of_ae_prod hprod_c)).exists
  have hh_const : ∀ᵐ h ∂iso2Haar, h.angle ^ (-d) = v q₀ * H C₀ :=
    hq₀.mono fun h hh => by
      have h1 : (v q₀)⁻¹ * h.angle ^ (-d) = H C₀ := hh hq₀_ne
      rw [← mul_inv_cancel_left (v q₀) (h.angle ^ (-d)), h1]
  have hu_const : ∀ᵐ u ∂circleHaar, u ^ (-d) = v q₀ * H C₀ :=
    (Measure.ae_ae_of_ae_prod (measurePreserving_iso2Homeo.quasiMeasurePreserving.ae hh_const)).mono fun u hu => hu.exists.choose_spec
  have hu_one (u₀ : Circle) : u₀ ^ (-d) = 1 := by
    obtain ⟨u, hu1, hu2⟩ := (hu_const.and ((measurePreserving_mul_left circleHaar u₀).quasiMeasurePreserving.ae hu_const)).exists
    rw [mul_zpow, hu1] at hu2; exact mul_right_cancel (hu2.trans (one_mul _).symm)
  obtain ⟨k₀, _, huniq⟩ := circle_aemeasurable_hom_eq_zpow (1 : Circle →* Circle) measurable_const.aemeasurable
  have h0 : (-d) = 0 := (huniq (-d) fun u => (hu_one u).symm).trans (huniq 0 fun u => by simp).symm
  omega

/-! ### Section 3: Massless Cocycle Reduction & Unconditional Cyclic Massless Mackey Converse -/

/-- **Measurable Cocycle Reduction on the Future Light Cone:** Every strongly continuous
`Circle`-valued `SL(2, ℂ)` cocycle on `WignerMasslessL2` is cohomologous to the helicity-`k/2`
massless cocycle `(masslessLittleGroupRot A q) ^ k` for a unique integer `k : ℤ`. -/
theorem massless_cocycle_reduction
    {U' : PoincareCover →* (WignerMasslessL2 →ₗᵢ[ℂ] WignerMasslessL2)}
    (hU'_cont : ∀ φ, Continuous fun A : SL2C => U' (poincareRot A) φ)
    {α : SL2C → (Fin 3 → ℝ) → Circle}
    (hU'_rot : ∀ A φ, U' (poincareRot A) φ =ᵐ[lorentzNullMeasure] fun q => (α A q : ℂ) * φ (boostSpatialNull A⁻¹ q))
    (hα_coc : ∀ A B, ∀ᵐ q ∂lorentzNullMeasure, α (A * B) q = α A q * α B (boostSpatialNull A⁻¹ q)) :
    ∃! k : ℤ, ∃ u : (Fin 3 → ℝ) → Circle, Measurable (fun q => (u q : ℂ)) ∧
      ∀ A : SL2C, ∀ᵐ q ∂lorentzNullMeasure,
        α A q = u q * (u (boostSpatialNull A⁻¹ q))⁻¹ * (masslessLittleGroupRot A q) ^ k := by
  have : SigmaFinite sl2NullMeasure := sigmaFinite_sl2NullMeasure
  have : NeZero sl2NullMeasure := neZero_sl2NullMeasure
  have : Measure.IsMulLeftInvariant sl2NullMeasure := isMulLeftInvariant_sl2NullMeasure
  obtain ⟨αm, hαm_m, hαm_eq⟩ := exists_joint_measurable_cocycle_null hU'_cont hU'_rot
  have hαm_coc (A B : SL2C) : ∀ᵐ q ∂lorentzNullMeasure, αm (A * B, q) = αm (A, q) * αm (B, boostSpatialNull A⁻¹ q) := by
    filter_upwards [hαm_eq (A * B), hαm_eq A, hα_coc A B,
      (measurePreserving_boostSpatialNull A⁻¹).quasiMeasurePreserving.ae_eq_comp (hαm_eq B)] with q h1 h2 h3 h4
    simp only [Function.comp_apply] at h4; rw [h1, h2, h4, h3]
  obtain ⟨F, hF_m, hF_rel⟩ := cocycle_shift_to_sl2_fn_null hαm_m hαm_coc
  obtain ⟨k', hF_eqv⟩ := sl2_fn_right_iso2_equivariant hF_m hF_rel
  obtain ⟨u, hu_m, hF_eq_u⟩ := factor_sl2_fn_by_iso2 hF_m hF_eqv
  let k : ℤ := -k'
  let Good : Set SL2C := {A | ∀ᵐ q ∂lorentzNullMeasure, α A q = u q * (u (boostSpatialNull A⁻¹ q))⁻¹ * (masslessLittleGroupRot A q) ^ k}
  have hGood_ae : ∀ᵐ B ∂sl2NullMeasure, B ∈ Good := by
    have hF_rel_swap : ∀ᵐ B ∂sl2NullMeasure, ∀ᵐ C ∂sl2NullMeasure, αm (B, boostSpatialNull C nullBaseSpatial) = (F C)⁻¹ * F (B⁻¹ * C) :=
      Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := sl2NullMeasure) (ν := sl2NullMeasure)).quasiMeasurePreserving.ae hF_rel)
    refine hF_rel_swap.mono fun B hB => ?_
    have hC_both : ∀ᵐ C ∂sl2NullMeasure,
        αm (B, boostSpatialNull C nullBaseSpatial) =
          u (boostSpatialNull C nullBaseSpatial) * (u (boostSpatialNull (B⁻¹ * C) nullBaseSpatial))⁻¹ *
            ((masslessWignerISO2 C masslessBase).angle ^ k')⁻¹ * (masslessWignerISO2 (B⁻¹ * C) masslessBase).angle ^ k' := by
      filter_upwards [hB, hF_eq_u, (measurePreserving_mul_left sl2NullMeasure B⁻¹).quasiMeasurePreserving.ae hF_eq_u] with C h1 h2 h3
      rw [h1, h2, h3, mul_inv, inv_inv]
      have hrw (a b c d : Circle) : a * b⁻¹ * (c⁻¹ * d) = a * c⁻¹ * b⁻¹ * d := by ac_rfl
      exact hrw _ _ _ _
    have hprod_ae : ∀ᵐ p ∂(lorentzNullMeasure.prod iso2Haar), p.1 ≠ 0 →
        αm (B, p.1) = u p.1 * (u (boostSpatialNull B⁻¹ p.1))⁻¹ * (masslessLittleGroupRot B p.1) ^ k := by
      refine (measurePreserving_nullPolar.quasiMeasurePreserving.ae hC_both).mono fun p hp hq0 => ?_
      rcases p with ⟨q, g⟩
      have hq1 := boostSpatialNull_ne_zero B⁻¹ hq0
      rw [nullPolar_mul_left B⁻¹ hq0 g, boostSpatialNull_nullPolar hq0 g, masslessWignerISO2_nullPolar hq0 g,
        boostSpatialNull_nullPolar hq1 _, masslessWignerISO2_nullPolar hq1 _] at hp
      have hang : ((g.angle ^ k')⁻¹ * (masslessWignerISO2 B⁻¹ (lightConeChart q hq0) * g).angle ^ k') =
          (masslessLittleGroupRot B q) ^ k := by
        change (g.angle ^ k')⁻¹ * ((masslessWignerISO2 B⁻¹ (lightConeChart q hq0)).angle * g.angle) ^ k' = _
        rw [mul_zpow, masslessWignerISO2_inv_angle B hq0, _root_.inv_zpow]
        dsimp [k]; rw [_root_.zpow_neg, mul_comm (masslessLittleGroupRot B q ^ k')⁻¹, ← mul_assoc, inv_mul_cancel, one_mul]
      rw [hp, mul_assoc (u q * (u (boostSpatialNull B⁻¹ q))⁻¹), hang]
    have hq_ae : ∀ᵐ q ∂lorentzNullMeasure, αm (B, q) = u q * (u (boostSpatialNull B⁻¹ q))⁻¹ * (masslessLittleGroupRot B q) ^ k :=
      (ae_ne_zero_null.and (Measure.ae_ae_of_ae_prod hprod_ae)).mono fun q ⟨hq0, hq⟩ => hq.exists.choose_spec hq0
    filter_upwards [hαm_eq B, hq_ae] with q h1 h2; exact h1.symm.trans h2
  have hGood_mul {A B : SL2C} (hA : A ∈ Good) (hB : B ∈ Good) : A * B ∈ Good := by
    filter_upwards [ae_ne_zero_null, hα_coc A B, hA, (measurePreserving_boostSpatialNull A⁻¹).quasiMeasurePreserving.ae_eq_comp hB] with q hq0 hc ha hb
    simp only [Function.comp_apply] at hb
    rw [hc, ha, hb, _root_.mul_inv_rev, boostSpatialNull_mul, Function.comp_apply, masslessLittleGroupRot_mul A B hq0, mul_zpow]
    have hcan (a b c d e : Circle) : a * b⁻¹ * c * (b * d⁻¹ * e) = a * d⁻¹ * (c * e) := by
      calc a * b⁻¹ * c * (b * d⁻¹ * e) = (b⁻¹ * b) * (a * d⁻¹ * (c * e)) := by ac_rfl
        _ = a * d⁻¹ * (c * e) := by rw [inv_mul_cancel, one_mul]
    exact hcan _ _ _ _ _
  have hcob (A : SL2C) : ∀ᵐ q ∂lorentzNullMeasure, α A q = u q * (u (boostSpatialNull A⁻¹ q))⁻¹ * (masslessLittleGroupRot A q) ^ k := by
    obtain ⟨B, hB, hAB⟩ := (hGood_ae.and (((measurePreserving_mul_left sl2NullMeasure A).quasiMeasurePreserving.comp (quasiMeasurePreserving_inv sl2NullMeasure)).ae hGood_ae)).exists
    rw [show A = A * B⁻¹ * B by group]; exact hGood_mul hAB hB
  refine ⟨k, ⟨u, hu_m, hcob⟩, fun k₂ ⟨u₂, hu₂_m, hcob₂⟩ => ?_⟩
  exact massless_cocycle_helicity_unique hu₂_m hu_m fun A => ((hcob₂ A).and (hcob A)).mono fun q ⟨h1, h2⟩ => h1.symm.trans h2

/-- **Unconditional Cyclic (Multiplicity-1) Massless Mackey Converse:** Every nontrivial strongly
continuous unitary representation `U : PoincareCover →* (H →ₗᵢ[ℂ] H)` with a covariant momentum
PVM `P : CovariantMomentumPVM U` concentrated on `momentumOrbit masslessRep` and a PVM-cyclic
vector `ψ₀` is unitarily equivalent to `(wignerMasslessL2Rep k, wignerMasslessL2PVM k)` for a
unique integer `k : ℤ` (helicity `k/2`), with no cocycle-normalization assumption. -/
theorem mackey_converse_cyclic_massless_unconditional
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (P : CovariantMomentumPVM U)
    (hU_cont : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ)
    (horb : P.E (momentumOrbit masslessRep) = 1)
    {ψ₀ : H} (hcyc : IsPVMCyclic P.toMomentumPVM ψ₀) :
    ∃! k : ℤ, Nonempty { W₀ : H ≃ₗᵢ[ℂ] WignerMasslessL2 // IsSystemEquiv P (wignerMasslessL2PVM k) W₀ } := by
  let μ := lorentzNullMeasure
  obtain ⟨W, U', α, hW_U, hW_P, hU'_trans, _, hU'_rot, hα_coc⟩ := mackey_converse_cyclic_massless P hU_cont horb hcyc
  have hU'_cont (φ : WignerMasslessL2) : Continuous fun A : SL2C => U' (poincareRot A) φ := by
    have heq : (fun A : SL2C => U' (poincareRot A) φ) = fun A => W (U (poincareRot A) (W.symm φ)) :=
      funext fun A => by rw [hW_U, W.apply_symm_apply]
    rw [heq]; exact W.continuous.comp (hU_cont (W.symm φ))
  obtain ⟨k, ⟨u, hu_m, hcob⟩, _⟩ := massless_cocycle_reduction hU'_cont hU'_rot hα_coc
  have hmem_u (f : (Fin 3 → ℝ) → Circle) (hf : Measurable fun q => (f q : ℂ)) (φ : WignerMasslessL2) :
      MemLp (fun q => (f q : ℂ) * φ q) 2 μ :=
    ⟨hf.aestronglyMeasurable.mul (Lp.aestronglyMeasurable φ),
     by rw [eLpNorm_congr_norm_ae (g := φ) (ae_of_all _ fun q => by rw [norm_mul, Circle.norm_coe, one_mul])]; exact Lp.eLpNorm_lt_top φ⟩
  let uinv : (Fin 3 → ℝ) → Circle := fun q => (u q)⁻¹
  have hu_mul_inv (q : Fin 3 → ℝ) : (u q : ℂ) * (uinv q : ℂ) = 1 := by
    change ((u q * (u q)⁻¹ : Circle) : ℂ) = 1; rw [mul_inv_cancel]; rfl
  have hu_inv_mul (q : Fin 3 → ℝ) : (uinv q : ℂ) * (u q : ℂ) = 1 := by rw [mul_comm, hu_mul_inv]
  have hu_inv_m : Measurable fun q => (uinv q : ℂ) := measurable_circle_inv_val_null hu_m
  let Gu : WignerMasslessL2 ≃ₗᵢ[ℂ] WignerMasslessL2 :=
    { toLinearEquiv :=
        { toFun := fun φ => (hmem_u uinv hu_inv_m φ).toLp _, invFun := fun φ => (hmem_u u hu_m φ).toLp _
          map_add' := fun φ₁ φ₂ => Lp.ext (by
            filter_upwards [(hmem_u uinv hu_inv_m (φ₁ + φ₂)).coeFn_toLp, (hmem_u uinv hu_inv_m φ₁).coeFn_toLp,
              (hmem_u uinv hu_inv_m φ₂).coeFn_toLp, Lp.coeFn_add φ₁ φ₂,
              Lp.coeFn_add ((hmem_u uinv hu_inv_m φ₁).toLp _) ((hmem_u uinv hu_inv_m φ₂).toLp _)] with q h12 h1 h2 ha1 ha2
            rw [h12, ha2, Pi.add_apply, h1, h2, ha1, Pi.add_apply, mul_add])
          map_smul' := fun c φ => Lp.ext (by
            filter_upwards [(hmem_u uinv hu_inv_m (c • φ)).coeFn_toLp, (hmem_u uinv hu_inv_m φ).coeFn_toLp,
              Lp.coeFn_smul c φ, Lp.coeFn_smul c ((hmem_u uinv hu_inv_m φ).toLp _)] with q h1 h2 hs1 hs2
            rw [h1, RingHom.id_apply, hs2, Pi.smul_apply, h2, hs1, Pi.smul_apply]; simp only [smul_eq_mul]; ring)
          left_inv := fun φ => Lp.ext (by
            filter_upwards [(hmem_u u hu_m ((hmem_u uinv hu_inv_m φ).toLp _)).coeFn_toLp, (hmem_u uinv hu_inv_m φ).coeFn_toLp] with q h1 h2
            rw [h1, h2, ← mul_assoc, hu_mul_inv, one_mul])
          right_inv := fun φ => Lp.ext (by
            filter_upwards [(hmem_u uinv hu_inv_m ((hmem_u u hu_m φ).toLp _)).coeFn_toLp, (hmem_u u hu_m φ).coeFn_toLp] with q h1 h2
            rw [h1, h2, ← mul_assoc, hu_inv_mul, one_mul]) }
      norm_map' := fun φ => by
        change ‖(hmem_u uinv hu_inv_m φ).toLp _‖ = ‖φ‖
        rw [Lp.norm_toLp, Lp.norm_def, eLpNorm_congr_norm_ae (g := φ) (ae_of_all _ fun q => by rw [norm_mul, Circle.norm_coe, one_mul])] }
  let W₀ : H ≃ₗᵢ[ℂ] WignerMasslessL2 := W.trans Gu
  have hW₀_equiv : IsSystemEquiv P (wignerMasslessL2PVM k) W₀ :=
    ⟨fun g => ContinuousLinearMap.ext fun ψ => by
      let φ := W ψ; let χ1 := U' (poincareRot g.rot) φ
      have hrot_ae : Gu χ1 =ᵐ[μ] fun q => ((masslessLittleGroupRot g.rot q ^ k : Circle) : ℂ) * (Gu φ) (boostSpatialNull g.rot⁻¹ q) := by
        filter_upwards [(hmem_u uinv hu_inv_m χ1).coeFn_toLp, hU'_rot g.rot φ, hcob g.rot,
          (measurePreserving_boostSpatialNull g.rot⁻¹).quasiMeasurePreserving.ae_eq_comp (hmem_u uinv hu_inv_m φ).coeFn_toLp] with q h1 h2 hc h3
        simp only [Function.comp_apply] at h3
        change ((hmem_u uinv hu_inv_m χ1).toLp _) q = _ * ((hmem_u uinv hu_inv_m φ).toLp _) (boostSpatialNull g.rot⁻¹ q)
        rw [h1, h2, h3, hc]
        change (uinv q : ℂ) * ((((u q : ℂ) * (uinv (boostSpatialNull g.rot⁻¹ q) : ℂ)) * ((masslessLittleGroupRot g.rot q ^ k : Circle) : ℂ)) * φ (boostSpatialNull g.rot⁻¹ q)) = _
        calc (uinv q : ℂ) * ((((u q : ℂ) * (uinv (boostSpatialNull g.rot⁻¹ q) : ℂ)) * ((masslessLittleGroupRot g.rot q ^ k : Circle) : ℂ)) * φ (boostSpatialNull g.rot⁻¹ q))
            = ((uinv q : ℂ) * (u q : ℂ)) * (((masslessLittleGroupRot g.rot q ^ k : Circle) : ℂ) * ((uinv (boostSpatialNull g.rot⁻¹ q) : ℂ) * φ (boostSpatialNull g.rot⁻¹ q))) := by ring
          _ = _ := by rw [hu_inv_mul, one_mul]
      have htrans_ae : Gu (U' (poincareTrans g.trans) χ1) =ᵐ[μ] fun q => Complex.exp (I * (minkDot g.trans (lightConeVec q) : ℂ)) * (Gu χ1) q := by
        filter_upwards [(hmem_u uinv hu_inv_m (U' (poincareTrans g.trans) χ1)).coeFn_toLp, hU'_trans g.trans χ1,
          (hmem_u uinv hu_inv_m χ1).coeFn_toLp] with q h1 h2 h3
        change ((hmem_u uinv hu_inv_m (U' (poincareTrans g.trans) χ1)).toLp _) q = Complex.exp _ * ((hmem_u uinv hu_inv_m χ1).toLp _) q
        rw [h1, h2, h3]; ring
      have hL : W₀ (U g ψ) = Gu (U' (poincareTrans g.trans) χ1) := by
        have hg : U g ψ = U (poincareTrans g.trans) (U (poincareRot g.rot) ψ) := by
          conv_lhs => rw [poincare_decomp g, map_mul]
          rfl
        rw [hg]; simp [W₀, χ1, φ, hW_U]
      change W₀ (U g ψ) = wignerMasslessL2Op k g (W₀ ψ); rw [hL]; apply Lp.ext
      filter_upwards [htrans_ae, hrot_ae, wignerMasslessL2Op_coeFn k g (W₀ ψ), ae_ne_zero_null] with q h1 h2 h3 hq0
      rw [h1, h2, h3]; simp only [wignerMasslessMultiplier, masslessLittleGroupRot, hq0, ↓reduceDIte, lightConeChart]
      change Complex.exp _ * (_ * (Gu φ) _) = _ * (Gu φ) _; ring,
     fun s hs => ContinuousLinearMap.ext fun ψ => Lp.ext (by
      have hts := continuous_lightConeVec.measurable hs
      have h1 : W (P.E s ψ) = indMulOp (E := ℂ) μ (lightConeVec ⁻¹' s) (W ψ) :=
        congr_arg (fun L : H →L[ℂ] WignerMasslessL2 => L ψ) (hW_P s hs)
      have hPVM_eq : (wignerMasslessL2PVM k).E s (W₀ ψ) =ᵐ[μ] (lightConeVec ⁻¹' s).indicator (W₀ ψ) :=
        indMulOp_coeFn (E := ℂ) hts (W₀ ψ)
      filter_upwards [(hmem_u uinv hu_inv_m (W (P.E s ψ))).coeFn_toLp, indMulOp_coeFn hts (W ψ),
        hPVM_eq, (hmem_u uinv hu_inv_m (W ψ)).coeFn_toLp] with q ha hb hc hd
      change ((hmem_u uinv hu_inv_m (W (P.E s ψ))).toLp _) q = ((wignerMasslessL2PVM k).E s (W₀ ψ)) q
      rw [ha, h1, hb, hc]; by_cases hq : q ∈ lightConeVec ⁻¹' s
      · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq]; change _ = ((hmem_u uinv hu_inv_m (W ψ)).toLp _) q; rw [hd]
      · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq, mul_zero])⟩
  refine ⟨k, ⟨⟨W₀, hW₀_equiv⟩⟩, fun k' ⟨⟨W', hW'⟩⟩ => ?_⟩
  let e : MasslessEquiv k' k :=
    { toEquiv := W'.symm.trans W₀
      intertwine := fun g φ => by
        have h1 := congr_arg (fun L => L (W'.symm φ)) (hW'.1 g)
        have h2 := congr_arg (fun L => L (W'.symm φ)) (hW₀_equiv.1 g)
        change W' (U g (W'.symm φ)) = wignerMasslessL2Rep k' g (W' (W'.symm φ)) at h1
        change W₀ (U g (W'.symm φ)) = wignerMasslessL2Rep k g (W₀ (W'.symm φ)) at h2
        rw [W'.apply_symm_apply] at h1
        change W₀ (W'.symm (wignerMasslessL2Rep k' g φ)) = wignerMasslessL2Rep k g (W₀ (W'.symm φ))
        rw [← h1, W'.symm_apply_apply, h2] }
  exact massless_l2_equiv_imp_helicity_eq e

/-- Explicit witness form of `mackey_converse_cyclic_massless_unconditional`. -/
theorem mackey_converse_cyclic_massless_unconditional_exists
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (P : CovariantMomentumPVM U)
    (hU_cont : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ)
    (horb : P.E (momentumOrbit masslessRep) = 1)
    {ψ₀ : H} (hcyc : IsPVMCyclic P.toMomentumPVM ψ₀) :
    ∃ (k : ℤ) (W₀ : H ≃ₗᵢ[ℂ] WignerMasslessL2), IsSystemEquiv P (wignerMasslessL2PVM k) W₀ := by
  obtain ⟨k, ⟨⟨W₀, hW₀⟩⟩, _⟩ := mackey_converse_cyclic_massless_unconditional P hU_cont horb hcyc
  exact ⟨k, W₀, hW₀⟩

/-- **Concrete Non-Vacuity Check:** Instantiates `mackey_converse_cyclic_massless_unconditional`
on the concrete helicity-`k/2` massless Wigner system `(wignerMasslessL2Rep k, wignerMasslessL2PVM k)`
with cyclic vector `nullWavepacket`, confirming uniqueness at `j = k`. -/
theorem mackey_converse_cyclic_massless_unconditional_sanity (k : ℤ) :
    (∃! j : ℤ, Nonempty { W₀ : WignerMasslessL2 ≃ₗᵢ[ℂ] WignerMasslessL2 //
      IsSystemEquiv (wignerMasslessL2PVM k) (wignerMasslessL2PVM j) W₀ }) ∧
    Nonempty { W₀ : WignerMasslessL2 ≃ₗᵢ[ℂ] WignerMasslessL2 //
      IsSystemEquiv (wignerMasslessL2PVM k) (wignerMasslessL2PVM k) W₀ } := by
  have : Nontrivial WignerMasslessL2 := ⟨⟨nullWavepacket, 0, nullWavepacket_ne_zero⟩⟩
  refine ⟨mackey_converse_cyclic_massless_unconditional (wignerMasslessL2PVM k)
    (wignerMasslessL2Rep_boost_continuous k) (wignerMasslessL2PVM_orbit k)
    (wignerMasslessL2PVM_isPVMCyclic k),
    ⟨⟨LinearIsometryEquiv.refl ℂ WignerMasslessL2,
      fun _ => ContinuousLinearMap.ext fun _ => rfl,
      fun _ _ => ContinuousLinearMap.ext fun _ => rfl⟩⟩⟩

end
end EverythingIsALie.Spacetime.Wigner