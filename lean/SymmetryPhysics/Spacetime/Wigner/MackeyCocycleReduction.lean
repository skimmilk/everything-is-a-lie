/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.MackeyIwasawaMeasure

/-!
# Unconditional Measurable Cocycle Reduction and Cyclic Massive Mackey Converse

1. **Jointly Measurable Cocycle Representative (`exists_joint_measurable_cocycle`):** From strong
   continuity of a `Circle`-cocycle representation `U'` on `Lp ℂ 2 (lorentzInvMeasure m)`, extracts
   a jointly measurable representative `αm : SL2C × (Fin 3 → ℝ) → Circle` agreeing with `α A`
   almost everywhere for every `A : SL2C`.
2. **Measurable Cocycle Reduction on the Massive Orbit (`massive_cocycle_reduction`):** Using the
   exact left-`SL(2, ℂ)`-invariant polar measure `sl2Measure hm` and almost-everywhere `SU(2)`
   homomorphism triviality (`su2_ae_hom_circle_trivial`), proves that every strongly continuous
   `Circle`-valued `SL(2, ℂ)` cocycle on `Lp ℂ 2 (lorentzInvMeasure m)` (`m > 0`) is a measurable
   coboundary `α A q = u q * (u (boostSpatial hm A⁻¹ q))⁻¹` for every `A : SL2C` and a.e. `q`.
3. **Unconditional Cyclic Massive Mackey Converse (`mackey_converse_cyclic_massive_unconditional`):**
   Every nontrivial strongly continuous unitary Poincaré representation `U` with a covariant
   momentum PVM `P` concentrated on `momentumOrbit (massiveRep m)` (`m > 0`) and a PVM-cyclic
   vector `ψ₀` is unitarily equivalent to the spin-0 massive Wigner system
   `(wignerMassiveL2Rep hm 0, wignerMassiveL2PVM hm 0)`, with no cocycle-normalization hypothesis.
4. **Concrete Non-Vacuity Check (`mackey_converse_cyclic_massive_unconditional_sanity`):**
   Instantiates the unconditional theorem on `(wignerMassiveL2Rep hm 0, wignerMassiveL2PVM hm 0)`.

**Scope boundary:** This module proves the unconditional cyclic (multiplicity-1) massive Mackey
converse by discharging measurable cocycle reduction on `SL(2, ℂ) = H_m⁺ · SU(2)`. General
higher-multiplicity direct-integral decomposition is proved downstream in
`MackeyMultiplicity.lean` / `MackeyDirectIntegral.lean`, massless cocycle reduction in
`MackeyMasslessCocycleReduction.lean`, and SNAG existence of the covariant momentum PVM `P` in
`SNAGExistence.lean`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix MeasureTheory Function Filter TopologicalSpace MackeyPolar
open scoped Matrix InnerProductSpace ENNReal Topology MackeyPolar
noncomputable section

/-! ### Section 1: Jointly Measurable Cocycle Representative -/

private def projectToCircle (z : ℂ) : Circle :=
  if hz : ‖z‖ = 1 then ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩ else 1

private lemma projectToCircle_coe_circle (c : Circle) : projectToCircle (c : ℂ) = c :=
  Subtype.ext (by simp only [projectToCircle, Circle.norm_coe, ↓reduceDIte])

private lemma measurable_projectToCircle_val : Measurable fun z : ℂ => (projectToCircle z : ℂ) := by
  have heq : (fun z : ℂ => (projectToCircle z : ℂ)) =
      Set.piecewise {z : ℂ | ‖z‖ = 1} (fun z => z) (fun _ => (1 : ℂ)) := funext fun z => by
    by_cases hz : ‖z‖ = 1 <;> simp [projectToCircle, Set.piecewise, hz]
  rw [heq]
  exact Measurable.piecewise (isClosed_eq continuous_norm continuous_const).measurableSet measurable_id measurable_const

private lemma measurable_circle_inv_val {X : Type*} [MeasurableSpace X] {f : X → Circle}
    (hf : Measurable fun x => (f x : ℂ)) : Measurable fun x => ((f x)⁻¹ : ℂ) := by
  have heq : (fun x => ((f x)⁻¹ : ℂ)) = fun x => starRingEnd ℂ (f x : ℂ) :=
    funext fun x => Circle.coe_inv_eq_conj (f x)
  rw [heq]; exact Complex.continuous_conj.measurable.comp hf

private lemma exists_joint_measurable_cocycle {m : ℝ} (hm : 0 < m)
    {U' : PoincareCover →* (Lp ℂ 2 (lorentzInvMeasure m) →ₗᵢ[ℂ] Lp ℂ 2 (lorentzInvMeasure m))}
    (hU'_cont : ∀ φ, Continuous fun A : SL2C => U' (poincareRot A) φ)
    {α : SL2C → (Fin 3 → ℝ) → Circle}
    (hU'_rot : ∀ A φ, U' (poincareRot A) φ =ᵐ[lorentzInvMeasure m] fun q => (α A q : ℂ) * φ (boostSpatial hm A⁻¹ q)) :
    ∃ αm : SL2C × (Fin 3 → ℝ) → Circle,
      Measurable (fun p => (αm p : ℂ)) ∧ ∀ A : SL2C, ∀ᵐ q ∂lorentzInvMeasure m, αm (A, q) = α A q := by
  let μ := lorentzInvMeasure m
  let gR : (Fin 3 → ℝ) → ℝ := fun q => Real.exp (-(∑ i : Fin 3, q i ^ 2))
  let gC : (Fin 3 → ℝ) → ℂ := fun q => (gR q : ℂ)
  have hgR_cont : Continuous gR :=
    Real.continuous_exp.comp (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2).neg
  have hgC_mem : MemLp gC 2 μ := by
    have hnorm : ∀ q, ‖gC q‖ = ‖gaussianWaveFn q‖ := fun q => by
      rw [gaussianWaveFn_norm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    refine ⟨(Complex.continuous_ofReal.comp hgR_cont).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_congr_norm_ae (ae_of_all _ hnorm)]
    exact (gaussianWaveFn_memLp hm).2
  let ψg : Lp ℂ 2 μ := hgC_mem.toLp gC
  obtain ⟨F, hF_m, hF_ae⟩ := continuous_lp_joint_measurable (hU'_cont ψg)
  have hg_shift_m : Measurable fun p : SL2C × (Fin 3 → ℝ) => gC (boostSpatial hm p.1⁻¹ p.2) :=
    ((Complex.continuous_ofReal.comp hgR_cont).comp
      ((continuous_boostSpatial_joint hm).comp ((continuous_inv.comp continuous_fst).prodMk continuous_snd))).measurable
  let raw : SL2C × (Fin 3 → ℝ) → ℂ := fun p => F p / gC (boostSpatial hm p.1⁻¹ p.2)
  have hraw_m : Measurable raw := hF_m.div hg_shift_m
  let αm : SL2C × (Fin 3 → ℝ) → Circle := fun p => projectToCircle (raw p)
  refine ⟨αm, measurable_projectToCircle_val.comp hraw_m, fun A => ?_⟩
  filter_upwards [hF_ae A, hU'_rot A ψg,
    (measurePreserving_boostSpatial hm A⁻¹).quasiMeasurePreserving.ae_eq_comp hgC_mem.coeFn_toLp] with q h1 h2 h3
  simp only [Function.comp_apply] at h3
  have hne : gC (boostSpatial hm A⁻¹ q) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  have hraw_eq : raw (A, q) = (α A q : ℂ) := by
    dsimp [raw]; rw [h1, h2, h3, mul_div_cancel_right₀ _ hne]
  dsimp [αm]; rw [hraw_eq, projectToCircle_coe_circle]

/-! ### Section 2: Product Reassociation & Mackey Cocycle Reduction Helpers -/

private lemma measurePreserving_reassoc_sl2_su2 {m : ℝ} (hm : 0 < m) :
    MeasurePreserving (fun p : SL2C × (SU2 × SL2C) => (p.2.1, (p.1, p.2.2)))
      ((sl2Measure hm).prod (su2Haar.prod (sl2Measure hm)))
      (su2Haar.prod ((sl2Measure hm).prod (sl2Measure hm))) := by
  have : SigmaFinite (sl2Measure hm) := sigmaFinite_sl2Measure hm
  let μS := sl2Measure hm
  have h1 : MeasurePreserving (fun p : (SL2C × SU2) × SL2C => ((p.1.2, p.1.1), p.2))
      ((μS.prod su2Haar).prod μS) ((su2Haar.prod μS).prod μS) :=
    (Measure.measurePreserving_swap (μ := μS) (ν := su2Haar)).prod (MeasurePreserving.id μS)
  have h2 := (measurePreserving_prodAssoc su2Haar μS μS).comp
    (h1.comp (measurePreserving_prodAssoc μS su2Haar μS).symm)
  simpa [Function.comp_def, MeasurableEquiv.prodAssoc, Equiv.prodAssoc] using h2

private lemma measurePreserving_reassoc_su2_mom (m : ℝ) :
    MeasurePreserving (fun p : SU2 × ((Fin 3 → ℝ) × SU2) => ((p.2.1, p.1), p.2.2))
      (su2Haar.prod ((lorentzInvMeasure m).prod su2Haar))
      (((lorentzInvMeasure m).prod su2Haar).prod su2Haar) := by
  let μ := lorentzInvMeasure m
  have h1 : MeasurePreserving (fun p : (SU2 × (Fin 3 → ℝ)) × SU2 => ((p.1.2, p.1.1), p.2))
      ((su2Haar.prod μ).prod su2Haar) ((μ.prod su2Haar).prod su2Haar) :=
    (Measure.measurePreserving_swap (μ := su2Haar) (ν := μ)).prod (MeasurePreserving.id su2Haar)
  have h2 := h1.comp (measurePreserving_prodAssoc su2Haar μ su2Haar).symm
  simpa [Function.comp_def, MeasurableEquiv.prodAssoc, Equiv.prodAssoc] using h2

private lemma qmp_prod_left {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SFinite μ] [SFinite ν]
    {f : α → α} (hf : Measure.QuasiMeasurePreserving f μ μ) :
    Measure.QuasiMeasurePreserving (fun p : α × β => (f p.1, p.2)) (μ.prod ν) (μ.prod ν) :=
  ⟨hf.measurable.prodMap measurable_id, by
    rw [show (fun p : α × β => (f p.1, p.2)) = Prod.map f id from rfl,
      ← Measure.map_prod_map μ ν hf.measurable measurable_id, Measure.map_id]
    exact hf.absolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl⟩

private lemma cocycle_shift_to_sl2_fn {m : ℝ} (hm : 0 < m)
    {αm : SL2C × (Fin 3 → ℝ) → Circle} (hαm_m : Measurable fun p => (αm p : ℂ))
    (hαm_coc : ∀ A B, ∀ᵐ q ∂lorentzInvMeasure m, αm (A * B, q) = αm (A, q) * αm (B, boostSpatial hm A⁻¹ q)) :
    ∃ F : SL2C → Circle, Measurable (fun C => (F C : ℂ)) ∧
      ∀ᵐ p ∂((sl2Measure hm).prod (sl2Measure hm)),
        αm (p.2, boostSpatial hm p.1 0) = (F p.1)⁻¹ * F (p.2⁻¹ * p.1) := by
  let μ := lorentzInvMeasure m
  let μS := sl2Measure hm
  have : SigmaFinite μS := sigmaFinite_sl2Measure hm
  have : NeZero μS := neZero_sl2Measure hm
  have : Measure.IsMulLeftInvariant μS := isMulLeftInvariant_sl2Measure hm
  have : NeZero μ := ⟨lorentzInvMeasure_ne_zero hm⟩
  let Scoc : Set ((SL2C × SL2C) × (Fin 3 → ℝ)) :=
    {p | αm (p.1.1 * p.1.2, p.2) = αm (p.1.1, p.2) * αm (p.1.2, boostSpatial hm p.1.1⁻¹ p.2)}
  have hScoc_m : MeasurableSet Scoc := by
    have hL : Measurable fun p : (SL2C × SL2C) × (Fin 3 → ℝ) => (αm (p.1.1 * p.1.2, p.2) : ℂ) :=
      hαm_m.comp ((continuous_mul.comp continuous_fst).prodMk continuous_snd).measurable
    have hR1 : Measurable fun p : (SL2C × SL2C) × (Fin 3 → ℝ) => (αm (p.1.1, p.2) : ℂ) :=
      hαm_m.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd).measurable
    have hR2 : Measurable fun p : (SL2C × SL2C) × (Fin 3 → ℝ) => (αm (p.1.2, boostSpatial hm p.1.1⁻¹ p.2) : ℂ) :=
      hαm_m.comp ((continuous_snd.comp continuous_fst).prodMk
        ((continuous_boostSpatial_joint hm).comp ((continuous_inv.comp (continuous_fst.comp continuous_fst)).prodMk continuous_snd))).measurable
    have heq : Scoc = {p | (αm (p.1.1 * p.1.2, p.2) : ℂ) =
        (αm (p.1.1, p.2) : ℂ) * (αm (p.1.2, boostSpatial hm p.1.1⁻¹ p.2) : ℂ)} := by
      ext p; exact ⟨fun h => congr_arg (fun c : Circle => (c : ℂ)) h, fun h => Subtype.ext h⟩
    rw [heq]; exact measurableSet_eq_fun hL (hR1.mul hR2)
  have hq₀_ae : ∀ᵐ q ∂μ, ∀ᵐ p ∂(μS.prod μS), (p, q) ∈ Scoc :=
    (Measure.ae_ae_comm (μ := μS.prod μS) (ν := μ) hScoc_m).mp (ae_of_all _ fun p => hαm_coc p.1 p.2)
  obtain ⟨q₀, hq₀⟩ := hq₀_ae.exists
  let b₀ : SL2C := massiveBoost hm (massShellChart hm q₀)
  have hb₀_zero : boostSpatial hm b₀ 0 = q₀ := by
    rw [boostSpatial, massShellChart_zero_eq_restPoint hm, sl2ActMassShell_massiveBoost hm, spatialOfMassShell_massShellChart hm]
  let F : SL2C → Circle := fun C => αm (b₀ * C⁻¹, q₀)
  have hF_m : Measurable fun C => (F C : ℂ) :=
    hαm_m.comp (((continuous_const.mul continuous_inv).prodMk continuous_const).measurable)
  have hqmp_shift : Measure.QuasiMeasurePreserving (fun p : SL2C × SL2C => (b₀ * p.1⁻¹, p.2)) (μS.prod μS) (μS.prod μS) :=
    qmp_prod_left ((measurePreserving_mul_left μS b₀).quasiMeasurePreserving.comp (quasiMeasurePreserving_inv μS))
  refine ⟨F, hF_m, (hqmp_shift.ae hq₀).mono fun p hp => ?_⟩
  have hact : boostSpatial hm (b₀ * p.1⁻¹)⁻¹ q₀ = boostSpatial hm p.1 0 := by
    rw [← hb₀_zero, ← Function.comp_apply (f := boostSpatial hm _), ← boostSpatial_mul, _root_.mul_inv_rev, inv_inv,
      mul_assoc, inv_mul_cancel, mul_one]
  have harg : b₀ * (p.2⁻¹ * p.1)⁻¹ = b₀ * p.1⁻¹ * p.2 := by
    rw [_root_.mul_inv_rev, inv_inv, mul_assoc]
  have hp' : αm (b₀ * p.1⁻¹ * p.2, q₀) = αm (b₀ * p.1⁻¹, q₀) * αm (p.2, boostSpatial hm (b₀ * p.1⁻¹)⁻¹ q₀) := hp
  rw [hact] at hp'
  dsimp [F]; rw [harg, hp', inv_mul_cancel_left]

private lemma sl2_fn_right_su2_invariant {m : ℝ} (hm : 0 < m)
    {αm : SL2C × (Fin 3 → ℝ) → Circle} {F : SL2C → Circle} (hF_m : Measurable fun C => (F C : ℂ))
    (hF_rel : ∀ᵐ p ∂((sl2Measure hm).prod (sl2Measure hm)),
      αm (p.2, boostSpatial hm p.1 0) = (F p.1)⁻¹ * F (p.2⁻¹ * p.1)) :
    ∀ᵐ v ∂su2Haar, ∀ᵐ D ∂sl2Measure hm, F (D * v.1) = F D := by
  let μS := sl2Measure hm
  have : SigmaFinite μS := sigmaFinite_sl2Measure hm
  have : NeZero μS := neZero_sl2Measure hm
  have : Measure.IsMulLeftInvariant μS := isMulLeftInvariant_sl2Measure hm
  let G : SL2C → SU2 → Circle := fun D v => F (D * v.1) * (F D)⁻¹
  have hG_inv (v : SU2) : ∀ᵐ p ∂(μS.prod μS), G p.2 v = G p.1 v := by
    have hshift_v : Measure.QuasiMeasurePreserving (fun p : SL2C × SL2C => (p.1 * v.1, p.2)) (μS.prod μS) (μS.prod μS) :=
      qmp_prod_left (quasiMeasurePreserving_mul_right μS v.1)
    have hboth : ∀ᵐ p ∂(μS.prod μS), G (p.2⁻¹ * p.1) v = G p.1 v := by
      filter_upwards [hF_rel, hshift_v.ae hF_rel] with p h1 h2
      have hact : boostSpatial hm (p.1 * v.1) 0 = boostSpatial hm p.1 0 := by
        rw [boostSpatial_mul, Function.comp_apply, boostSpatial_su2_zero hm v]
      rw [hact] at h2
      have heq : (F p.1)⁻¹ * F (p.2⁻¹ * p.1) = (F (p.1 * v.1))⁻¹ * F (p.2⁻¹ * (p.1 * v.1)) := h1.symm.trans h2
      dsimp [G]; rw [mul_assoc]
      calc F (p.2⁻¹ * (p.1 * v.1)) * (F (p.2⁻¹ * p.1))⁻¹
          = F (p.1 * v.1) * ((F (p.1 * v.1))⁻¹ * F (p.2⁻¹ * (p.1 * v.1))) * (F (p.2⁻¹ * p.1))⁻¹ := by
              rw [mul_inv_cancel_left]
        _ = F (p.1 * v.1) * ((F p.1)⁻¹ * F (p.2⁻¹ * p.1)) * (F (p.2⁻¹ * p.1))⁻¹ := by rw [← heq]
        _ = F (p.1 * v.1) * (F p.1)⁻¹ := by rw [mul_assoc, mul_inv_cancel_right]
    have hGv_m : Measurable fun D : SL2C => (G D v : ℂ) :=
      (hF_m.comp (continuous_mul_const v.1).measurable).mul (measurable_circle_inv_val hF_m)
    have hmeas_G : MeasurableSet {p : SL2C × SL2C | G p.2 v = G p.1 v} := by
      have heq : {p : SL2C × SL2C | G p.2 v = G p.1 v} =
          {p : SL2C × SL2C | (G p.2 v : ℂ) = (G p.1 v : ℂ)} := by
        ext p; exact ⟨fun h => congr_arg (fun c : Circle => (c : ℂ)) h, fun h => Subtype.ext h⟩
      rw [heq]; exact measurableSet_eq_fun (hGv_m.comp measurable_snd) (hGv_m.comp measurable_fst)
    refine (Measure.ae_prod_iff_ae_ae hmeas_G).mpr ((Measure.ae_ae_of_ae_prod hboth).mono fun C hC => ?_)
    have hqmp_C := (measurePreserving_mul_left μS C).quasiMeasurePreserving.comp (quasiMeasurePreserving_inv μS)
    refine (hqmp_C.ae hC).mono fun D hD => ?_
    have hsimp : (C * D⁻¹)⁻¹ * C = D := by rw [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
    change G ((C * D⁻¹)⁻¹ * C) v = G C v at hD
    rwa [hsimp] at hD
  let SG : Set (SU2 × (SL2C × SL2C)) := {p | G p.2.2 p.1 = G p.2.1 p.1}
  have hSG_m : MeasurableSet SG := by
    have hL : Measurable fun p : SU2 × (SL2C × SL2C) => (G p.2.2 p.1 : ℂ) :=
      (hF_m.comp ((continuous_snd.comp continuous_snd).mul (continuous_subtype_val.comp continuous_fst)).measurable).mul
        ((measurable_circle_inv_val hF_m).comp (measurable_snd.comp measurable_snd))
    have hR : Measurable fun p : SU2 × (SL2C × SL2C) => (G p.2.1 p.1 : ℂ) :=
      (hF_m.comp ((continuous_fst.comp continuous_snd).mul (continuous_subtype_val.comp continuous_fst)).measurable).mul
        ((measurable_circle_inv_val hF_m).comp (measurable_fst.comp measurable_snd))
    have heq : SG = {p : SU2 × (SL2C × SL2C) | (G p.2.2 p.1 : ℂ) = (G p.2.1 p.1 : ℂ)} := by
      ext p; exact ⟨fun h => congr_arg (fun c : Circle => (c : ℂ)) h, fun h => Subtype.ext h⟩
    rw [heq]; exact measurableSet_eq_fun hL hR
  have hC₀_ae : ∀ᵐ C ∂μS, ∀ᵐ p ∂(su2Haar.prod μS), G p.2 p.1 = G C p.1 :=
    Measure.ae_ae_of_ae_prod ((measurePreserving_reassoc_sl2_su2 hm).quasiMeasurePreserving.ae
      ((Measure.ae_prod_iff_ae_ae hSG_m).mpr (ae_of_all _ hG_inv)))
  obtain ⟨C₀, hC₀⟩ := hC₀_ae.exists
  let χ : SU2 → Circle := fun v => G C₀ v
  have hF_χ : ∀ᵐ v ∂su2Haar, ∀ᵐ D ∂μS, F (D * v.1) = F D * χ v :=
    (Measure.ae_ae_of_ae_prod hC₀).mono fun v hv => hv.mono fun D hD => by
      have : F (D * v.1) * (F D)⁻¹ = χ v := hD
      rw [← inv_mul_cancel_right (F (D * v.1)) (F D), this, mul_comm]
  have hχ_hom : ∀ᵐ p ∂(su2Haar.prod su2Haar), χ (p.1 * p.2) = χ p.1 * χ p.2 := by
    have hmul := (quasiMeasurePreserving_mul (μ := su2Haar) (ν := su2Haar)).ae hF_χ
    have h1 := (Measure.quasiMeasurePreserving_fst (μ := su2Haar) (ν := su2Haar)).ae hF_χ
    have h2 := (Measure.quasiMeasurePreserving_snd (μ := su2Haar) (ν := su2Haar)).ae hF_χ
    filter_upwards [hmul, h1, h2] with p hpm hp1 hp2
    have hp2' := (quasiMeasurePreserving_mul_right μS p.1.1).ae hp2
    obtain ⟨D, hDm, hD1, hD2⟩ := (hpm.and (hp1.and hp2')).exists
    exact mul_left_cancel (calc F D * χ (p.1 * p.2) = F (D * (p.1.1 * p.2.1)) := hDm.symm
      _ = F ((D * p.1.1) * p.2.1) := by rw [mul_assoc]
      _ = F (D * p.1.1) * χ p.2 := hD2
      _ = (F D * χ p.1) * χ p.2 := by rw [hD1]
      _ = F D * (χ p.1 * χ p.2) := by rw [mul_assoc])
  have hχ_one : ∀ᵐ v ∂su2Haar, χ v = 1 := su2_ae_hom_circle_trivial su2Haar hχ_hom
  filter_upwards [hF_χ, hχ_one] with v hv h1
  exact hv.mono fun D hD => by simpa [h1] using hD

private lemma factor_sl2_fn_by_su2 {m : ℝ} (hm : 0 < m)
    {F : SL2C → Circle} (hF_m : Measurable fun C => (F C : ℂ))
    (hF_inv : ∀ᵐ v ∂su2Haar, ∀ᵐ D ∂sl2Measure hm, F (D * v.1) = F D) :
    ∃ u : (Fin 3 → ℝ) → Circle, Measurable (fun q => (u q : ℂ)) ∧
      ∀ᵐ C ∂sl2Measure hm, F C = (u (boostSpatial hm C 0))⁻¹ := by
  let μ := lorentzInvMeasure m
  have hF_right : ∀ᵐ v ∂su2Haar, ∀ᵐ p ∂(μ.prod su2Haar),
      F (polarEquiv hm (p.1, p.2 * v)) = F (polarEquiv hm p) :=
    hF_inv.mono fun v hv => ((measurePreserving_polarEquiv hm).quasiMeasurePreserving.ae hv).mono fun p hp => by
      simpa [polarEquiv_mul_right_su2 hm] using hp
  have hS1_m : MeasurableSet {x : SU2 × ((Fin 3 → ℝ) × SU2) |
      F (polarEquiv hm (x.2.1, x.2.2 * x.1)) = F (polarEquiv hm x.2)} := by
    have hL : Measurable fun x : SU2 × ((Fin 3 → ℝ) × SU2) => (F (polarEquiv hm (x.2.1, x.2.2 * x.1)) : ℂ) :=
      hF_m.comp ((polarEquiv hm).continuous.comp
        ((continuous_fst.comp continuous_snd).prodMk ((continuous_snd.comp continuous_snd).mul continuous_fst))).measurable
    have hR : Measurable fun x : SU2 × ((Fin 3 → ℝ) × SU2) => (F (polarEquiv hm x.2) : ℂ) :=
      hF_m.comp ((polarEquiv hm).continuous.comp continuous_snd).measurable
    have heq : {x : SU2 × ((Fin 3 → ℝ) × SU2) | F (polarEquiv hm (x.2.1, x.2.2 * x.1)) = F (polarEquiv hm x.2)} =
        {x | (F (polarEquiv hm (x.2.1, x.2.2 * x.1)) : ℂ) = (F (polarEquiv hm x.2) : ℂ)} := by
      ext x; exact ⟨fun h => congr_arg (fun c : Circle => (c : ℂ)) h, fun h => Subtype.ext h⟩
    rw [heq]; exact measurableSet_eq_fun hL hR
  have hF_swap : ∀ᵐ p ∂(μ.prod su2Haar), ∀ᵐ w ∂su2Haar, F (polarEquiv hm (p.1, w)) = F (polarEquiv hm p) := by
    refine ((Measure.ae_ae_comm (μ := su2Haar) (ν := μ.prod su2Haar) hS1_m).mp hF_right).mono fun p hp => ?_
    refine ((measurePreserving_mul_left su2Haar p.2⁻¹).quasiMeasurePreserving.ae hp).mono fun w hw => ?_
    simpa [mul_inv_cancel_left] using hw
  have hS2_m : MeasurableSet {x : ((Fin 3 → ℝ) × SU2) × SU2 |
      F (polarEquiv hm (x.1.1, x.2)) = F (polarEquiv hm x.1)} := by
    have hL : Measurable fun x : ((Fin 3 → ℝ) × SU2) × SU2 => (F (polarEquiv hm (x.1.1, x.2)) : ℂ) :=
      hF_m.comp ((polarEquiv hm).continuous.comp ((continuous_fst.comp continuous_fst).prodMk continuous_snd)).measurable
    have hR : Measurable fun x : ((Fin 3 → ℝ) × SU2) × SU2 => (F (polarEquiv hm x.1) : ℂ) :=
      hF_m.comp ((polarEquiv hm).continuous.comp continuous_fst).measurable
    have heq : {x : ((Fin 3 → ℝ) × SU2) × SU2 | F (polarEquiv hm (x.1.1, x.2)) = F (polarEquiv hm x.1)} =
        {x | (F (polarEquiv hm (x.1.1, x.2)) : ℂ) = (F (polarEquiv hm x.1) : ℂ)} := by
      ext x; exact ⟨fun h => congr_arg (fun c : Circle => (c : ℂ)) h, fun h => Subtype.ext h⟩
    rw [heq]; exact measurableSet_eq_fun hL hR
  have hu₀_ae : ∀ᵐ u₀ ∂su2Haar, ∀ᵐ p ∂(μ.prod su2Haar), F (polarEquiv hm p) = F (polarEquiv hm (p.1, u₀)) :=
    Measure.ae_ae_of_ae_prod ((measurePreserving_reassoc_su2_mom m).quasiMeasurePreserving.ae
      ((Measure.ae_prod_iff_ae_ae hS2_m).mpr hF_swap))
  obtain ⟨u₀, hu₀⟩ := hu₀_ae.exists
  let u : (Fin 3 → ℝ) → Circle := fun q => (F (polarEquiv hm (q, u₀)))⁻¹
  have hu_m : Measurable fun q => (u q : ℂ) :=
    measurable_circle_inv_val (hF_m.comp ((polarEquiv hm).continuous.measurable.comp (measurable_id.prodMk measurable_const)))
  refine ⟨u, hu_m, ((measurePreserving_polarEquiv_symm hm).quasiMeasurePreserving.ae hu₀).mono fun C hC => ?_⟩
  have hpol : polarEquiv hm ((polarEquiv hm).symm C) = C := (polarEquiv hm).apply_symm_apply C
  rw [hpol, polarEquiv_symm_fst hm] at hC
  dsimp [u]; rw [inv_inv]; exact hC

/-! ### Section 3: Measurable Cocycle Reduction & Unconditional Massive Mackey Converse -/

/-- **Measurable Cocycle Reduction on the Massive Orbit:** Every strongly continuous
`Circle`-valued `SL(2, ℂ)` cocycle on `Lp ℂ 2 (lorentzInvMeasure m)` (`m > 0`) is a measurable
coboundary `α A q = u q * (u (boostSpatial hm A⁻¹ q))⁻¹` for every `A : SL2C` and a.e. `q`. -/
theorem massive_cocycle_reduction {m : ℝ} (hm : 0 < m)
    {U' : PoincareCover →* (Lp ℂ 2 (lorentzInvMeasure m) →ₗᵢ[ℂ] Lp ℂ 2 (lorentzInvMeasure m))}
    (hU'_cont : ∀ φ, Continuous fun A : SL2C => U' (poincareRot A) φ)
    {α : SL2C → (Fin 3 → ℝ) → Circle}
    (hU'_rot : ∀ A φ, U' (poincareRot A) φ =ᵐ[lorentzInvMeasure m] fun q => (α A q : ℂ) * φ (boostSpatial hm A⁻¹ q))
    (hα_coc : ∀ A B, ∀ᵐ q ∂lorentzInvMeasure m, α (A * B) q = α A q * α B (boostSpatial hm A⁻¹ q)) :
    ∃ u : (Fin 3 → ℝ) → Circle, Measurable (fun q => (u q : ℂ)) ∧
      ∀ A : SL2C, ∀ᵐ q ∂lorentzInvMeasure m, α A q = u q * (u (boostSpatial hm A⁻¹ q))⁻¹ := by
  let μ := lorentzInvMeasure m
  let μS := sl2Measure hm
  have : SigmaFinite μS := sigmaFinite_sl2Measure hm
  have : NeZero μS := neZero_sl2Measure hm
  have : Measure.IsMulLeftInvariant μS := isMulLeftInvariant_sl2Measure hm
  obtain ⟨αm, hαm_m, hαm_eq⟩ := exists_joint_measurable_cocycle hm hU'_cont hU'_rot
  have hαm_coc (A B : SL2C) : ∀ᵐ q ∂μ, αm (A * B, q) = αm (A, q) * αm (B, boostSpatial hm A⁻¹ q) := by
    filter_upwards [hαm_eq (A * B), hαm_eq A, hα_coc A B,
      (measurePreserving_boostSpatial hm A⁻¹).quasiMeasurePreserving.ae_eq_comp (hαm_eq B)] with q h1 h2 h3 h4
    simp only [Function.comp_apply] at h4; rw [h1, h2, h4, h3]
  obtain ⟨F, hF_m, hF_rel⟩ := cocycle_shift_to_sl2_fn hm hαm_m hαm_coc
  have hF_inv := sl2_fn_right_su2_invariant hm hF_m hF_rel
  obtain ⟨u, hu_m, hF_eq_u⟩ := factor_sl2_fn_by_su2 hm hF_m hF_inv
  let Good : Set SL2C := {A | ∀ᵐ q ∂μ, α A q = u q * (u (boostSpatial hm A⁻¹ q))⁻¹}
  have hGood_ae : ∀ᵐ B ∂μS, B ∈ Good := by
    have hF_rel_swap : ∀ᵐ B ∂μS, ∀ᵐ C ∂μS, αm (B, boostSpatial hm C 0) = (F C)⁻¹ * F (B⁻¹ * C) :=
      Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := μS) (ν := μS)).quasiMeasurePreserving.ae hF_rel)
    refine hF_rel_swap.mono fun B hB => ?_
    have hC_both : ∀ᵐ C ∂μS,
        αm (B, boostSpatial hm C 0) = u (boostSpatial hm C 0) * (u (boostSpatial hm B⁻¹ (boostSpatial hm C 0)))⁻¹ := by
      filter_upwards [hB, hF_eq_u, (measurePreserving_mul_left μS B⁻¹).quasiMeasurePreserving.ae hF_eq_u] with C h1 h2 h3
      rw [h1, h2, h3, inv_inv, boostSpatial_mul, Function.comp_apply]
    have hprod_ae : ∀ᵐ p ∂(μ.prod su2Haar), αm (B, p.1) = u p.1 * (u (boostSpatial hm B⁻¹ p.1))⁻¹ :=
      ((measurePreserving_polarEquiv hm).quasiMeasurePreserving.ae hC_both).mono fun p hp => by
        simpa [boostSpatial_polarEquiv_zero hm] using hp
    have hq_ae : ∀ᵐ q ∂μ, αm (B, q) = u q * (u (boostSpatial hm B⁻¹ q))⁻¹ :=
      (Measure.ae_ae_of_ae_prod hprod_ae).mono fun q hq => hq.exists.choose_spec
    filter_upwards [hαm_eq B, hq_ae] with q h1 h2; exact h1.symm.trans h2
  have hGood_mul {A B : SL2C} (hA : A ∈ Good) (hB : B ∈ Good) : A * B ∈ Good := by
    filter_upwards [hα_coc A B, hA, (measurePreserving_boostSpatial hm A⁻¹).quasiMeasurePreserving.ae_eq_comp hB] with q hc ha hb
    simp only [Function.comp_apply] at hb
    rw [hc, ha, hb, _root_.mul_inv_rev, boostSpatial_mul, Function.comp_apply]
    group
  refine ⟨u, hu_m, fun A => ?_⟩
  have hshiftA : ∀ᵐ B ∂μS, A * B⁻¹ ∈ Good :=
    ((measurePreserving_mul_left μS A).quasiMeasurePreserving.comp (quasiMeasurePreserving_inv μS)).ae hGood_ae
  obtain ⟨B, hB, hAB⟩ := (hGood_ae.and hshiftA).exists
  have hmem : A ∈ Good := by
    rw [show A = A * B⁻¹ * B by group]; exact hGood_mul hAB hB
  exact hmem

/-- **Unconditional Cyclic (Multiplicity-1) Massive Mackey Converse (`m > 0`):** Every nontrivial
strongly continuous unitary representation `U : PoincareCover →* (H →ₗᵢ[ℂ] H)` with a covariant
momentum PVM `P : CovariantMomentumPVM U` concentrated on `momentumOrbit (massiveRep m)` and a
PVM-cyclic vector `ψ₀` is unitarily equivalent to the spin-0 massive Wigner system
`(wignerMassiveL2Rep hm 0, wignerMassiveL2PVM hm 0)`, with no cocycle-normalization assumption. -/
theorem mackey_converse_cyclic_massive_unconditional
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (P : CovariantMomentumPVM U)
    (hU_cont : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ)
    {m : ℝ} (hm : 0 < m) (horb : P.E (momentumOrbit (massiveRep m)) = 1)
    {ψ₀ : H} (hcyc : IsPVMCyclic P.toMomentumPVM ψ₀) :
    ∃ W₀ : H ≃ₗᵢ[ℂ] WignerMassiveL2 m 0, IsSystemEquiv P (wignerMassiveL2PVM hm 0) W₀ := by
  obtain ⟨W, U', α, hW_U, hW_P, hU'_trans, _, hU'_rot, hα_coc⟩ :=
    mackey_converse_cyclic_massive P hU_cont hm horb hcyc
  have hU'_cont (φ : Lp ℂ 2 (lorentzInvMeasure m)) : Continuous fun A : SL2C => U' (poincareRot A) φ := by
    have heq : (fun A : SL2C => U' (poincareRot A) φ) = fun A => W (U (poincareRot A) (W.symm φ)) :=
      funext fun A => by rw [hW_U, W.apply_symm_apply]
    rw [heq]; exact W.continuous.comp (hU_cont (W.symm φ))
  obtain ⟨u, hu_m, hcob⟩ := massive_cocycle_reduction hm hU'_cont hU'_rot hα_coc
  exact mackey_converse_massive_spin0_of_su2_character P hm W U' α hW_U hW_P hU'_trans hU'_rot u hu_m 1
    (fun A => (hcob A).mono fun q hq => by simpa using hq)

/-- **Concrete Non-Vacuity Check:** Instantiates `mackey_converse_cyclic_massive_unconditional` on
the concrete spin-0 massive Wigner system `(wignerMassiveL2Rep hm 0, wignerMassiveL2PVM hm 0)` with
cyclic vector `gaussianWavepacket hm`. -/
theorem mackey_converse_cyclic_massive_unconditional_sanity {m : ℝ} (hm : 0 < m) :
    ∃ W₀ : WignerMassiveL2 m 0 ≃ₗᵢ[ℂ] WignerMassiveL2 m 0,
      IsSystemEquiv (wignerMassiveL2PVM hm 0) (wignerMassiveL2PVM hm 0) W₀ := by
  have : Nontrivial (WignerMassiveL2 m 0) := ⟨⟨gaussianWavepacket hm, 0, gaussianWavepacket_ne_zero hm⟩⟩
  exact mackey_converse_cyclic_massive_unconditional (wignerMassiveL2PVM hm 0)
    (wignerMassiveL2Rep_boost_continuous hm 0) hm (wignerMassiveL2PVM_orbit hm 0)
    (wignerMassiveL2PVM_spin0_isPVMCyclic hm)

end
end SymmetryPhysics.Spacetime.Wigner