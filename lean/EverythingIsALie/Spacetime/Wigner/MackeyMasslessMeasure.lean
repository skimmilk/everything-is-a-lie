/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.MackeyIwasawaMeasure
import EverythingIsALie.Spacetime.Wigner.ContinuousSpinL2

/-!
# Light-Cone `ISO(2)` Measure on `SL(2, ℂ)` and `ISO(2)` A.E.-Homomorphism Classification

1. **Bi-Invariant Haar Measure on `ISO(2)` (`iso2Homeo`, `circleHaar`, `iso2Haar`):** Establishes
   the homeomorphism `Circle × ℂ ≃ₜ ISO2`, topological group structure on `ISO2`, probability Haar
   measure `circleHaar` pushed forward from `CircleHaar` via `AddCircle.toCircle`, and the nonzero
   σ-finite left- and right-invariant Haar measure `iso2Haar` on `ISO2`.
2. **Light-Cone Polar Decomposition & Left-Invariant `SL(2, ℂ)` Measure (`nullPolar`,
   `sl2NullMeasure`):** Constructs the measurable bijection `(q, h) ↦ masslessBoost q * iso2ToSL2C h`
   between `(ℝ³ \ {0}) × ISO2` and `SL2C` and proves that pushing forward `lorentzNullMeasure × iso2Haar`
   yields a nonzero σ-finite exact left-`SL(2, ℂ)`-invariant and right-`ISO(2)`-invariant measure
   `sl2NullMeasure`.
3. **Classification of Measurable `ISO(2) → Circle` A.E.-Homomorphisms
   (`iso2_ae_hom_circle_classification`):** Combines Weil extension on `(ISO2, iso2Haar)`,
   commutator vanishing on `iso2Trans`, and Fourier-basis rigidity of `AEMeasurable` characters
   `Circle →* Circle` to prove every measurable a.e.-homomorphism `χ : ISO2 → Circle` agrees a.e.
   with `g ↦ g.angle ^ k` for a unique integer `k : ℤ`.
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex Matrix MeasureTheory Function Filter TopologicalSpace MackeyPolar
open scoped Matrix InnerProductSpace ENNReal Topology MackeyPolar
noncomputable section

/-! ### Section 1: `ISO(2)` Topological Group & Bi-Invariant Haar Measure -/

namespace MackeyMassless

scoped instance instMeasurableSpaceCircle : MeasurableSpace Circle := borel Circle
scoped instance instBorelSpaceCircle : BorelSpace Circle := ⟨rfl⟩
scoped instance instMeasurableSpaceISO2 : MeasurableSpace ISO2 := borel ISO2
scoped instance instBorelSpaceISO2 : BorelSpace ISO2 := ⟨rfl⟩

private lemma isInducing_iso2Coord : Topology.IsInducing (fun g : ISO2 => ((g.angle : ℂ), g.trans)) := ⟨rfl⟩
lemma continuous_iso2_angle : Continuous ISO2.angle :=
  Topology.IsInducing.subtypeVal.continuous_iff.mpr (continuous_fst.comp isInducing_iso2Coord.continuous)
lemma continuous_iso2_trans : Continuous ISO2.trans :=
  continuous_snd.comp isInducing_iso2Coord.continuous

/-- Homeomorphism `Circle × ℂ ≃ₜ ISO2` sending `(u, w) ↦ ⟨u, w⟩`. -/
def iso2Homeo : Circle × ℂ ≃ₜ ISO2 where
  toFun p := ⟨p.1, p.2⟩
  invFun g := (g.angle, g.trans)
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := isInducing_iso2Coord.continuous_iff.mpr
    ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  continuous_invFun := continuous_iso2_angle.prodMk continuous_iso2_trans

scoped instance instIsTopologicalGroupISO2 : IsTopologicalGroup ISO2 where
  continuous_mul := isInducing_iso2Coord.continuous_iff.mpr (by
    have ha1 : Continuous fun p : ISO2 × ISO2 => (p.1.angle : ℂ) :=
      continuous_subtype_val.comp (continuous_iso2_angle.comp continuous_fst)
    have ha2 : Continuous fun p : ISO2 × ISO2 => (p.2.angle : ℂ) :=
      continuous_subtype_val.comp (continuous_iso2_angle.comp continuous_snd)
    have ht1 : Continuous fun p : ISO2 × ISO2 => p.1.trans := continuous_iso2_trans.comp continuous_fst
    have ht2 : Continuous fun p : ISO2 × ISO2 => p.2.trans := continuous_iso2_trans.comp continuous_snd
    exact (ha1.mul ha2).prodMk (ht1.add ((ha1.pow 2).mul ht2)))
  continuous_inv := isInducing_iso2Coord.continuous_iff.mpr (by
    have ha_inv : Continuous fun g : ISO2 => ((g.angle⁻¹ : Circle) : ℂ) := by
      simp_rw [Circle.coe_inv_eq_conj]
      exact Complex.continuous_conj.comp (continuous_subtype_val.comp continuous_iso2_angle)
    exact ha_inv.prodMk (((ha_inv.pow 2).neg).mul continuous_iso2_trans))

lemma continuous_iso2ToSL2C : Continuous iso2ToSL2C := by
  refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
  have ha : Continuous fun g : ISO2 => (g.angle : ℂ) := continuous_subtype_val.comp continuous_iso2_angle
  have ha_inv : Continuous fun g : ISO2 => (g.angle : ℂ)⁻¹ := ha.inv₀ fun g => Circle.coe_ne_zero g.angle
  fin_cases i <;> fin_cases j <;> simp only [Matrix.of_apply, Matrix.cons_val']
  · exact ha
  · exact continuous_iso2_trans.mul ha_inv
  · exact continuous_const
  · exact ha_inv

private lemma toCircle_eq_hc' (θ : AddCircle (2 * Real.pi)) :
    AddCircle.toCircle θ = AddCircle.homeomorphCircle' θ := by
  induction θ using QuotientAddGroup.induction_on with
  | H x => rw [AddCircle.toCircle_apply_mk, AddCircle.homeomorphCircle'_apply_mk, div_self Real.two_pi_pos.ne', one_mul]

/-- Normalized Haar probability measure on `Circle`, pushed forward from `CircleHaar`. -/
def circleHaar : Measure Circle := Measure.map AddCircle.toCircle CircleHaar
lemma measurePreserving_toCircle : MeasurePreserving AddCircle.toCircle CircleHaar circleHaar :=
  ⟨AddCircle.continuous_toCircle.measurable, rfl⟩
scoped instance instIsProbabilityMeasureCircleHaar : IsProbabilityMeasure circleHaar :=
  Measure.isProbabilityMeasure_map AddCircle.continuous_toCircle.measurable.aemeasurable

scoped instance instIsMulLeftInvariantCircleHaar : Measure.IsMulLeftInvariant circleHaar := by
  refine ⟨fun u => ?_⟩
  let α : AddCircle (2 * Real.pi) := AddCircle.homeomorphCircle'.symm u
  have hα : AddCircle.toCircle α = u := by rw [toCircle_eq_hc']; exact AddCircle.homeomorphCircle'.apply_symm_apply u
  have hcomp : (fun v : Circle => u * v) ∘ AddCircle.toCircle = AddCircle.toCircle ∘ (fun θ => α + θ) :=
    funext fun θ => by simp [Function.comp_apply, AddCircle.toCircle_add, hα]
  rw [circleHaar, Measure.map_map (continuous_const_mul u).measurable AddCircle.continuous_toCircle.measurable,
    hcomp, ← Measure.map_map AddCircle.continuous_toCircle.measurable (continuous_const_add α).measurable,
    (measurePreserving_add_left CircleHaar α).map_eq]

scoped instance instIsMulRightInvariantCircleHaar : Measure.IsMulRightInvariant circleHaar :=
  ⟨fun u => by simpa only [mul_comm] using (instIsMulLeftInvariantCircleHaar.map_mul_left_eq_self u)⟩

private lemma measurePreserving_complex_mul_circle (c : Circle) :
    MeasurePreserving (fun z : ℂ => (c : ℂ) * z) (volume : Measure ℂ) (volume : Measure ℂ) := by
  let L : ℂ ≃ₗᵢ[ℝ] ℂ :=
    { toFun := fun z => (c : ℂ) * z
      invFun := fun z => ((c⁻¹ : Circle) : ℂ) * z
      map_add' := fun x y => mul_add _ x y
      map_smul' := fun r z => by simp [Complex.real_smul]; ring
      left_inv := fun z => by dsimp only; rw [← mul_assoc, ← Circle.coe_mul, inv_mul_cancel, Circle.coe_one, one_mul]
      right_inv := fun z => by dsimp only; rw [← mul_assoc, ← Circle.coe_mul, mul_inv_cancel, Circle.coe_one, one_mul]
      norm_map' := fun z => by change ‖(c : ℂ) * z‖ = ‖z‖; rw [norm_mul, Circle.norm_coe, one_mul] }
  exact L.measurePreserving

/-- Bi-invariant σ-finite Haar measure on `ISO(2)` built from `circleHaar × volume`. -/
def iso2Haar : Measure ISO2 := Measure.map iso2Homeo (circleHaar.prod (volume : Measure ℂ))
lemma measurePreserving_iso2Homeo : MeasurePreserving iso2Homeo (circleHaar.prod (volume : Measure ℂ)) iso2Haar :=
  ⟨iso2Homeo.continuous.measurable, rfl⟩
lemma measurePreserving_iso2Homeo_symm : MeasurePreserving iso2Homeo.symm iso2Haar (circleHaar.prod (volume : Measure ℂ)) :=
  ⟨iso2Homeo.symm.continuous.measurable, by
    rw [iso2Haar, Measure.map_map iso2Homeo.symm.continuous.measurable iso2Homeo.continuous.measurable]
    simp [Homeomorph.symm_comp_self]⟩

scoped instance instSigmaFiniteISO2Haar : SigmaFinite iso2Haar := by
  refine ⟨⟨{
    set := fun n => iso2Homeo.symm ⁻¹' (Set.univ ×ˢ Metric.ball (0 : ℂ) (n + 1 : ℝ))
    set_mem := fun _ => trivial
    finite := fun n => by
      have hm : MeasurableSet ((Set.univ : Set Circle) ×ˢ Metric.ball (0 : ℂ) (n + 1 : ℝ)) :=
        MeasurableSet.univ.prod measurableSet_ball
      rw [measurePreserving_iso2Homeo_symm.measure_preimage hm.nullMeasurableSet, Measure.prod_prod,
        measure_univ, one_mul]
      exact measure_ball_lt_top
    spanning := Set.eq_univ_of_forall fun g => Set.mem_iUnion.mpr (by
      obtain ⟨n, hn⟩ := exists_nat_gt (dist g.trans (0 : ℂ))
      exact ⟨n, trivial, Metric.mem_ball.mpr (hn.trans (lt_add_one _))⟩) }⟩⟩

scoped instance instNeZeroISO2Haar : NeZero iso2Haar := ⟨by
  intro h0; have h1 : iso2Haar Set.univ = 0 := by rw [h0]; rfl
  rw [iso2Haar, Measure.map_apply iso2Homeo.continuous.measurable MeasurableSet.univ, Set.preimage_univ,
    show (Set.univ : Set (Circle × ℂ)) = Set.univ ×ˢ Set.univ from Set.univ_prod_univ.symm,
    Measure.prod_prod, measure_univ, one_mul] at h1
  exact (Measure.measure_univ_ne_zero.mpr (NeZero.ne (volume : Measure ℂ))) h1⟩

scoped instance instIsMulLeftInvariantISO2Haar : Measure.IsMulLeftInvariant iso2Haar := by
  refine ⟨fun h => ?_⟩
  let T : Circle × ℂ → Circle × ℂ := Prod.map (fun u => h.angle * u) (fun w => h.trans + (h.angle : ℂ) ^ 2 * w)
  have hmp2 : MeasurePreserving (fun w : ℂ => h.trans + (h.angle : ℂ) ^ 2 * w) volume volume := by
    have hcomp := (measurePreserving_add_left (volume : Measure ℂ) h.trans).comp
      (measurePreserving_complex_mul_circle (h.angle ^ 2))
    simpa [Function.comp_def, Circle.coe_pow] using hcomp
  have hT_mp : MeasurePreserving T (circleHaar.prod volume) (circleHaar.prod volume) :=
    (measurePreserving_mul_left circleHaar h.angle).prod hmp2
  have hcomp : (fun g : ISO2 => h * g) ∘ iso2Homeo = iso2Homeo ∘ T := funext fun ⟨_, _⟩ => ISO2.ext rfl rfl
  rw [iso2Haar, Measure.map_map (continuous_const_mul h).measurable iso2Homeo.continuous.measurable,
    hcomp, ← Measure.map_map iso2Homeo.continuous.measurable hT_mp.measurable, hT_mp.map_eq]

scoped instance instIsMulRightInvariantISO2Haar : Measure.IsMulRightInvariant iso2Haar := by
  refine ⟨fun h => ?_⟩
  let T : Circle × ℂ → Circle × ℂ := fun p => (p.1 * h.angle, p.2 + (p.1 : ℂ) ^ 2 * h.trans)
  have hT_cont : Continuous T :=
    (continuous_fst.mul continuous_const).prodMk
      (continuous_snd.add (((continuous_subtype_val.comp continuous_fst).pow 2).mul continuous_const))
  have hT_mp : Measure.map T (circleHaar.prod (volume : Measure ℂ)) = circleHaar.prod (volume : Measure ℂ) := by
    refine Measure.ext fun S hS => ?_
    rw [Measure.map_apply hT_cont.measurable hS, Measure.prod_apply (hT_cont.measurable hS), Measure.prod_apply hS]
    have hinner (u : Circle) :
        (volume : Measure ℂ) (Prod.mk u ⁻¹' (T ⁻¹' S)) = (volume : Measure ℂ) (Prod.mk (u * h.angle) ⁻¹' S) := by
      have hset : Prod.mk u ⁻¹' (T ⁻¹' S) =
          (fun w : ℂ => w + (u : ℂ) ^ 2 * h.trans) ⁻¹' (Prod.mk (u * h.angle) ⁻¹' S) := rfl
      rw [hset, measure_preimage_add_right]
    simp_rw [hinner]
    exact (measurePreserving_mul_right circleHaar h.angle).lintegral_comp (measurable_measure_prodMk_left hS)
  have hcomp : (fun g : ISO2 => g * h) ∘ iso2Homeo = iso2Homeo ∘ T := funext fun ⟨_, _⟩ => ISO2.ext rfl rfl
  rw [iso2Haar, Measure.map_map (continuous_mul_const h).measurable iso2Homeo.continuous.measurable,
    hcomp, ← Measure.map_map iso2Homeo.continuous.measurable hT_cont.measurable, hT_mp]

/-! ### Section 2: Light-Cone Polar Decomposition & Left-Invariant `SL(2, ℂ)` Measure -/

/-- Spatial coordinates `(0, 0, 1)` of the standard massless base momentum `masslessRep = (1, 0, 0, 1)`. -/
def nullBaseSpatial : Fin 3 → ℝ := ![0, 0, 1]
lemma nullBaseSpatial_ne_zero : nullBaseSpatial ≠ 0 := fun h => by have := congr_fun h 2; simp [nullBaseSpatial] at this
lemma lightConeChart_nullBaseSpatial : lightConeChart nullBaseSpatial nullBaseSpatial_ne_zero = masslessBase := by
  apply Subtype.ext; ext μ; fin_cases μ
  · change lightConeEnergy nullBaseSpatial = masslessRep 0
    simp [lightConeEnergy, nullBaseSpatial, masslessRep, Fin.sum_univ_three]
  · simp [lightConeChart, lightConeVec, nullBaseSpatial, masslessBase, masslessRep]
  · simp [lightConeChart, lightConeVec, nullBaseSpatial, masslessBase, masslessRep]
  · simp [lightConeChart, lightConeVec, nullBaseSpatial, masslessBase, masslessRep]
lemma sl2ActLightCone_masslessBoost (p : LightConePos) : sl2ActLightCone (masslessBoost p) masslessBase = p :=
  Subtype.ext (sl2Act_masslessBoost p)
lemma sl2ActLightCone_iso2_base (h : ISO2) : sl2ActLightCone (iso2ToSL2C h) masslessBase = masslessBase := by
  apply Subtype.ext; have hmem : iso2ToSL2C h ∈ Set.range iso2ToSL2C := ⟨h, rfl⟩; rw [iso2ToSL2C_range] at hmem; exact hmem
lemma boostSpatialNull_iso2_base (h : ISO2) : boostSpatialNull (iso2ToSL2C h) nullBaseSpatial = nullBaseSpatial := by
  simp only [boostSpatialNull, nullBaseSpatial_ne_zero, ↓reduceDIte]
  rw [lightConeChart_nullBaseSpatial, sl2ActLightCone_iso2_base, ← lightConeChart_nullBaseSpatial, spatialOfLightCone_lightConeChart]

/-- Global measurable massless boost section `ℝ³ → SL(2, ℂ)` (set to `1` at `0`). -/
def nullBoostSL2 (q : Fin 3 → ℝ) : SL2C := if hq : q = 0 then 1 else masslessBoost (lightConeChart q hq)
private def sl2ToFn (A : SL2C) : Fin 2 → Fin 2 → ℂ := fun i j => A.1 i j

private lemma measurable_of_isInducing {X α β : Type*} [MeasurableSpace X]
    [TopologicalSpace α] [mα : MeasurableSpace α] [hB : BorelSpace α]
    [TopologicalSpace β] [MeasurableSpace β] [BorelSpace β]
    {g : α → β} (hg : Topology.IsInducing g) {f : X → α} (hf : Measurable (g ∘ f)) : Measurable f := by
  have hme : mα = borel α := hB.measurable_eq; subst hme
  refine measurable_generateFrom fun s hs => ?_; obtain ⟨t, ht, rfl⟩ := hg.isOpen_iff.mp hs; exact hf ht.measurableSet

private lemma measurable_sl2_iff {X : Type*} [MeasurableSpace X] {f : X → SL2C} :
    Measurable f ↔ ∀ i j : Fin 2, Measurable fun x => (f x).1 i j := by
  have hemb : Topology.IsInducing sl2ToFn := Topology.IsInducing.subtypeVal
  have hcont_ij (i j : Fin 2) : Continuous fun A : SL2C => A.1 i j :=
    (continuous_apply (A := fun _ : Fin 2 => ℂ) j).comp ((continuous_apply (A := fun _ : Fin 2 => Fin 2 → ℂ) i).comp hemb.continuous)
  exact ⟨fun hf i j => (hcont_ij i j).measurable.comp hf,
    fun hij => measurable_of_isInducing hemb (measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => hij i j)⟩

private lemma measurable_circle_of_val {X : Type*} [MeasurableSpace X] {f : X → Circle}
    (hf : Measurable fun x => (f x : ℂ)) : Measurable f :=
  measurable_of_isInducing (mα := instMeasurableSpaceCircle) (hB := instBorelSpaceCircle)
    (g := fun u : Circle => (u : ℂ)) Topology.IsInducing.subtypeVal hf

lemma measurable_nullBoostSL2 : Measurable nullBoostSL2 := by
  classical
  rw [measurable_sl2_iff]; intro i j
  have hE : Measurable lightConeEnergy := continuous_lightConeEnergy.measurable
  have hq (k : Fin 3) : Measurable fun q : Fin 3 → ℝ => q k := (continuous_apply k).measurable
  have hα : Measurable fun q : Fin 3 → ℝ => (Real.sqrt ((lightConeEnergy q + q 2) / 2) : ℂ) :=
    Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp ((hE.add (hq 2)).div_const 2))
  have hβ : Measurable fun q : Fin 3 → ℝ => (Real.sqrt (lightConeEnergy q) : ℂ) :=
    Complex.continuous_ofReal.measurable.comp (Real.continuous_sqrt.measurable.comp hE)
  have heq : (fun q => (nullBoostSL2 q).1 i j) = fun q => if q = 0 then (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
      else if q ∈ nullOpen then
        (!![(Real.sqrt ((lightConeEnergy q + q 2) / 2) : ℂ), 0;
          ((q 0 : ℂ) + (q 1 : ℂ) * I) / (2 * (Real.sqrt ((lightConeEnergy q + q 2) / 2) : ℂ)),
          (Real.sqrt ((lightConeEnergy q + q 2) / 2) : ℂ)⁻¹] : Matrix (Fin 2) (Fin 2) ℂ) i j
      else (!![(0 : ℂ), (Real.sqrt (lightConeEnergy q) : ℂ)⁻¹; -(Real.sqrt (lightConeEnergy q) : ℂ), 0] : Matrix (Fin 2) (Fin 2) ℂ) i j := by
    funext q; by_cases hq0 : q = 0
    · simp only [nullBoostSL2, hq0, ↓reduceDIte, ↓reduceIte]; rfl
    · by_cases hqo : q ∈ nullOpen
      · have hpos : 0 < lightConeEnergy q + q 2 := hqo
        simp only [nullBoostSL2, hq0, hqo, ↓reduceDIte, ↓reduceIte, masslessBoost, lightConeChart, lightConeVec,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hpos]
      · have hnpos : ¬ (0 < lightConeEnergy q + q 2) := hqo
        simp only [nullBoostSL2, hq0, hqo, ↓reduceDIte, ↓reduceIte, masslessBoost, lightConeChart, lightConeVec,
          Matrix.cons_val_zero, Matrix.cons_val, hnpos]
  rw [heq]; refine Measurable.ite (measurableSet_singleton 0) measurable_const (Measurable.ite isOpen_nullOpen.measurableSet ?_ ?_)
  · fin_cases i <;> fin_cases j <;> [exact hα; exact measurable_const;
      exact ((Complex.continuous_ofReal.measurable.comp (hq 0)).add ((Complex.continuous_ofReal.measurable.comp (hq 1)).mul measurable_const)).div (measurable_const.mul hα);
      exact hα.inv]
  · fin_cases i <;> fin_cases j <;> [exact measurable_const; exact hβ.inv; exact hβ.neg; exact measurable_const]

/-- Light-cone polar map `(q, h) ↦ nullBoostSL2 q * iso2ToSL2C h` and its inverse. -/
def nullPolar (p : (Fin 3 → ℝ) × ISO2) : SL2C := nullBoostSL2 p.1 * iso2ToSL2C p.2
def nullPolarInv (A : SL2C) : (Fin 3 → ℝ) × ISO2 := (boostSpatialNull A nullBaseSpatial, masslessWignerISO2 A masslessBase)

lemma nullPolar_nullPolarInv (A : SL2C) : nullPolar (nullPolarInv A) = A := by
  have hne := boostSpatialNull_ne_zero A nullBaseSpatial_ne_zero
  have hch : lightConeChart (boostSpatialNull A nullBaseSpatial) hne = sl2ActLightCone A masslessBase := by
    rw [lightConeChart_boostSpatialNull A nullBaseSpatial_ne_zero, lightConeChart_nullBaseSpatial]
  change nullBoostSL2 (boostSpatialNull A nullBaseSpatial) * iso2ToSL2C (masslessWignerISO2 A masslessBase) = A
  simp only [nullBoostSL2, hne, ↓reduceDIte, hch, iso2ToSL2C_masslessWignerISO2, masslessWigner, masslessBoost_base, mul_one]; group

lemma nullPolarInv_nullPolar {q : Fin 3 → ℝ} (hq : q ≠ 0) (h : ISO2) : nullPolarInv (nullPolar (q, h)) = (q, h) := by
  have hact : sl2ActLightCone (nullPolar (q, h)) masslessBase = lightConeChart q hq := by
    simp only [nullPolar, nullBoostSL2, hq, ↓reduceDIte, sl2ActLightCone_mul, sl2ActLightCone_iso2_base, sl2ActLightCone_masslessBoost]
  refine Prod.ext ?_ (iso2ToSL2C_injective ?_)
  · change boostSpatialNull (nullPolar (q, h)) nullBaseSpatial = q
    simp only [boostSpatialNull, nullBaseSpatial_ne_zero, ↓reduceDIte]
    rw [lightConeChart_nullBaseSpatial, hact, spatialOfLightCone_lightConeChart]
  · change iso2ToSL2C (masslessWignerISO2 (nullPolar (q, h)) masslessBase) = iso2ToSL2C h
    rw [iso2ToSL2C_masslessWignerISO2, masslessWigner, hact, masslessBoost_base, mul_one]
    simp only [nullPolar, nullBoostSL2, hq, ↓reduceDIte]; group

lemma boostSpatialNull_nullPolar {q : Fin 3 → ℝ} (hq : q ≠ 0) (h : ISO2) :
    boostSpatialNull (nullPolar (q, h)) nullBaseSpatial = q := congr_arg Prod.fst (nullPolarInv_nullPolar hq h)

lemma nullPolar_mul_left (A : SL2C) {q : Fin 3 → ℝ} (hq : q ≠ 0) (h : ISO2) :
    A * nullPolar (q, h) = nullPolar (boostSpatialNull A q, masslessWignerISO2 A (lightConeChart q hq) * h) := by
  have hAq := boostSpatialNull_ne_zero A hq
  simp only [nullPolar, nullBoostSL2, hq, hAq, ↓reduceDIte, map_mul, iso2ToSL2C_masslessWignerISO2,
    lightConeChart_boostSpatialNull A hq, masslessWigner]; group

lemma nullPolar_mul_right_iso2 (q : Fin 3 → ℝ) (h₁ h₂ : ISO2) :
    nullPolar (q, h₁) * iso2ToSL2C h₂ = nullPolar (q, h₁ * h₂) := by simp only [nullPolar, map_mul, mul_assoc]

lemma measurable_nullPolar : Measurable nullPolar :=
  (measurable_nullBoostSL2.comp measurable_fst).mul (continuous_iso2ToSL2C.measurable.comp measurable_snd)

private lemma measurable_masslessWigner_base : Measurable fun A : SL2C => masslessWigner A masslessBase := by
  have heq : (fun A : SL2C => masslessWigner A masslessBase) = fun A => (nullBoostSL2 (boostSpatialNull A nullBaseSpatial))⁻¹ * A :=
    funext fun A => by
      have hne := boostSpatialNull_ne_zero A nullBaseSpatial_ne_zero
      have hch : lightConeChart (boostSpatialNull A nullBaseSpatial) hne = sl2ActLightCone A masslessBase := by
        rw [lightConeChart_boostSpatialNull A nullBaseSpatial_ne_zero, lightConeChart_nullBaseSpatial]
      simp only [masslessWigner, masslessBoost_base, mul_one, nullBoostSL2, hne, ↓reduceDIte, hch]
  rw [heq]
  exact (measurable_nullBoostSL2.comp (continuous_boostSpatialNull_joint.comp (continuous_id.prodMk continuous_const)).measurable).inv.mul measurable_id

lemma measurable_nullPolarInv : Measurable nullPolarInv := by
  have h1 : Measurable fun A : SL2C => boostSpatialNull A nullBaseSpatial :=
    (continuous_boostSpatialNull_joint.comp (continuous_id.prodMk continuous_const)).measurable
  have h00 : Measurable fun A : SL2C => wignerPhase A masslessBase := measurable_sl2_iff.mp measurable_masslessWigner_base 0 0
  have h01 : Measurable fun A : SL2C => (masslessWigner A masslessBase).1 0 1 := measurable_sl2_iff.mp measurable_masslessWigner_base 0 1
  exact h1.prodMk (iso2Homeo.continuous.measurable.comp ((measurable_circle_of_val h00).prodMk (h01.mul h00)))

/-- Exact left-`SL(2, ℂ)`-invariant and right-`ISO(2)`-invariant σ-finite measure on `SL(2, ℂ)`
built from `lorentzNullMeasure × iso2Haar` via `nullPolar`. -/
def sl2NullMeasure : Measure SL2C := Measure.map nullPolar (lorentzNullMeasure.prod iso2Haar)
lemma measurePreserving_nullPolar : MeasurePreserving nullPolar (lorentzNullMeasure.prod iso2Haar) sl2NullMeasure :=
  ⟨measurable_nullPolar, rfl⟩
lemma measurePreserving_nullPolarInv : MeasurePreserving nullPolarInv sl2NullMeasure (lorentzNullMeasure.prod iso2Haar) := by
  refine ⟨measurable_nullPolarInv, ?_⟩
  rw [sl2NullMeasure, Measure.map_map measurable_nullPolarInv measurable_nullPolar]
  have hae : nullPolarInv ∘ nullPolar =ᵐ[lorentzNullMeasure.prod iso2Haar] id :=
    ((Measure.quasiMeasurePreserving_fst (μ := lorentzNullMeasure) (ν := iso2Haar)).ae ae_ne_zero_null).mono
      fun p hp => nullPolarInv_nullPolar hp p.2
  rw [Measure.map_congr hae, Measure.map_id]

lemma sigmaFinite_sl2NullMeasure : SigmaFinite sl2NullMeasure := by
  let isoBall : ℕ → Set ISO2 := fun n => iso2Homeo.symm ⁻¹' (Set.univ ×ˢ Metric.ball (0 : ℂ) (n + 1 : ℝ))
  have hiso_m (n : ℕ) : MeasurableSet (isoBall n) := iso2Homeo.symm.continuous.measurable (MeasurableSet.univ.prod measurableSet_ball)
  have hiso_fin (n : ℕ) : iso2Haar (isoBall n) < ∞ := by
    rw [measurePreserving_iso2Homeo_symm.measure_preimage (MeasurableSet.univ.prod measurableSet_ball).nullMeasurableSet,
      Measure.prod_prod, measure_univ, one_mul]; exact measure_ball_lt_top
  refine ⟨⟨{
    set := fun n => nullPolarInv ⁻¹' (nullShell n ×ˢ isoBall n)
    set_mem := fun _ => trivial
    finite := fun n => by
      have hm : MeasurableSet (nullShell n ×ˢ isoBall n) := (measurableSet_nullShell n).prod (hiso_m n)
      rw [measurePreserving_nullPolarInv.measure_preimage hm.nullMeasurableSet, Measure.prod_prod]
      exact ENNReal.mul_lt_top (lorentzNullMeasure_nullShell_lt_top n) (hiso_fin n)
    spanning := Set.eq_univ_of_forall fun A => Set.mem_iUnion.mpr (by
      have hq0 := boostSpatialNull_ne_zero A nullBaseSpatial_ne_zero
      have hEpos := lightConeEnergy_pos hq0
      obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / lightConeEnergy (boostSpatialNull A nullBaseSpatial))
      obtain ⟨N₂, hN₂⟩ := exists_nat_gt (lightConeEnergy (boostSpatialNull A nullBaseSpatial))
      obtain ⟨N₃, hN₃⟩ := exists_nat_gt (dist (masslessWignerISO2 A masslessBase).trans (0 : ℂ))
      let n := max (max N₁ N₂) N₃
      refine ⟨n, ⟨?_, ?_⟩, trivial, Metric.mem_ball.mpr ?_⟩
      · change 1 / ((n : ℝ) + 1) ≤ lightConeEnergy (boostSpatialNull A nullBaseSpatial)
        rw [div_le_iff₀ (by positivity)]; rw [div_lt_iff₀ hEpos] at hN₁
        have hle : (N₁ : ℝ) ≤ (n : ℝ) := by exact_mod_cast (le_max_left N₁ N₂).trans (le_max_left _ N₃)
        nlinarith
      · exact hN₂.le.trans (by exact_mod_cast ((le_max_right N₁ N₂).trans (le_max_left _ N₃)).trans (Nat.le_succ _))
      · exact hN₃.trans_le (by exact_mod_cast (le_max_right (max N₁ N₂) N₃).trans (Nat.le_succ _))) }⟩⟩

lemma neZero_sl2NullMeasure : NeZero sl2NullMeasure := ⟨by
  intro h0; have huniv : sl2NullMeasure Set.univ = 0 := by rw [h0]; rfl
  rw [sl2NullMeasure, Measure.map_apply measurable_nullPolar MeasurableSet.univ, Set.preimage_univ,
    show (Set.univ : Set ((Fin 3 → ℝ) × ISO2)) = Set.univ ×ˢ Set.univ from Set.univ_prod_univ.symm, Measure.prod_prod] at huniv
  exact (mul_ne_zero (lorentzNullMeasure_nullShell1_pos.trans_le (measure_mono (Set.subset_univ _))).ne'
    (Measure.measure_univ_ne_zero.mpr (NeZero.ne iso2Haar))) huniv⟩

lemma isMulLeftInvariant_sl2NullMeasure : Measure.IsMulLeftInvariant sl2NullMeasure := by
  refine ⟨fun A => ?_⟩
  let wA : (Fin 3 → ℝ) → ISO2 := fun q => if hq : q = 0 then 1 else masslessWignerISO2 A (lightConeChart q hq)
  have hwA_m : Measurable wA := by
    let raw : (Fin 3 → ℝ) → SL2C := fun q => (nullBoostSL2 (boostSpatialNull A q))⁻¹ * A * nullBoostSL2 q
    have hraw_m : Measurable raw :=
      ((measurable_nullBoostSL2.comp (continuous_boostSpatialNull A).measurable).inv.mul measurable_const).mul measurable_nullBoostSL2
    have hraw_eq : ∀ {q : Fin 3 → ℝ} (hq : q ≠ 0), raw q = masslessWigner A (lightConeChart q hq) := fun {q} hq => by
      have hAq := boostSpatialNull_ne_zero A hq
      simp only [raw, nullBoostSL2, hq, hAq, ↓reduceDIte, lightConeChart_boostSpatialNull A hq, masslessWigner]
    have h00 : Measurable fun q => (raw q).1 0 0 := measurable_sl2_iff.mp hraw_m 0 0
    have h01 : Measurable fun q => (raw q).1 0 1 := measurable_sl2_iff.mp hraw_m 0 1
    let projC : ℂ → Circle := fun z => if hz : ‖z‖ = 1 then ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩ else 1
    have hproj_m : Measurable projC := measurable_circle_of_val (by
      have heq : (fun z : ℂ => (projC z : ℂ)) = Set.piecewise {z : ℂ | ‖z‖ = 1} id (fun _ => (1 : ℂ)) :=
        funext fun z => by by_cases hz : ‖z‖ = 1 <;> simp [projC, Set.piecewise, hz]
      rw [heq]; exact Measurable.piecewise (isClosed_eq continuous_norm continuous_const).measurableSet measurable_id measurable_const)
    have hwA_eq : wA = fun q => if q = 0 then 1 else iso2Homeo (projC ((raw q).1 0 0), (raw q).1 0 1 * (raw q).1 0 0) :=
      funext fun q => by
        by_cases hq : q = 0
        · simp [wA, hq]
        · simp only [wA, hq, ↓reduceDIte, ↓reduceIte]
          have hnorm : ‖(raw q).1 0 0‖ = 1 := by rw [hraw_eq hq]; exact wignerPhase_norm A (lightConeChart q hq)
          refine ISO2.ext (Subtype.ext ?_) ?_
          · change wignerPhase A (lightConeChart q hq) = (projC ((raw q).1 0 0) : ℂ)
            simp only [projC, hnorm, ↓reduceDIte]; rw [hraw_eq hq]; rfl
          · change (masslessWigner A (lightConeChart q hq)).1 0 1 * wignerPhase A (lightConeChart q hq) = (raw q).1 0 1 * (raw q).1 0 0
            rw [hraw_eq hq]; rfl
    rw [hwA_eq]; exact Measurable.ite (measurableSet_singleton 0) measurable_const
      (iso2Homeo.continuous.measurable.comp ((hproj_m.comp h00).prodMk (h01.mul h00)))
  let T : (Fin 3 → ℝ) × ISO2 → (Fin 3 → ℝ) × ISO2 := fun p => (boostSpatialNull A p.1, wA p.1 * p.2)
  have hT_m : Measurable T := ((continuous_boostSpatialNull A).measurable.comp measurable_fst).prodMk ((hwA_m.comp measurable_fst).mul measurable_snd)
  have hT_mp : Measure.map T (lorentzNullMeasure.prod iso2Haar) = lorentzNullMeasure.prod iso2Haar := by
    refine Measure.ext fun S hS => ?_
    rw [Measure.map_apply hT_m hS, Measure.prod_apply (hT_m hS), Measure.prod_apply hS]
    have hinner (q : Fin 3 → ℝ) : iso2Haar (Prod.mk q ⁻¹' (T ⁻¹' S)) = iso2Haar (Prod.mk (boostSpatialNull A q) ⁻¹' S) := by
      have hset : Prod.mk q ⁻¹' (T ⁻¹' S) = (fun h : ISO2 => wA q * h) ⁻¹' (Prod.mk (boostSpatialNull A q) ⁻¹' S) := rfl
      rw [hset, measure_preimage_mul]
    simp_rw [hinner]; exact (measurePreserving_boostSpatialNull A).lintegral_comp (measurable_measure_prodMk_left hS)
  have hcomp_ae : (fun B : SL2C => A * B) ∘ nullPolar =ᵐ[lorentzNullMeasure.prod iso2Haar] nullPolar ∘ T :=
    ((Measure.quasiMeasurePreserving_fst (μ := lorentzNullMeasure) (ν := iso2Haar)).ae ae_ne_zero_null).mono
      fun p hp => by simp only [Function.comp_apply, T, wA, hp, ↓reduceDIte]; exact nullPolar_mul_left A hp p.2
  rw [sl2NullMeasure, Measure.map_map (continuous_const_mul A).measurable measurable_nullPolar,
    Measure.map_congr hcomp_ae, ← Measure.map_map measurable_nullPolar hT_m, hT_mp]

lemma measurePreserving_mul_right_iso2 (h : ISO2) :
    MeasurePreserving (fun C : SL2C => C * iso2ToSL2C h) sl2NullMeasure sl2NullMeasure := by
  refine ⟨(continuous_mul_const (iso2ToSL2C h)).measurable, ?_⟩
  have hmp := (MeasurePreserving.id lorentzNullMeasure).prod (measurePreserving_mul_right iso2Haar h)
  have hcomp : (fun C : SL2C => C * iso2ToSL2C h) ∘ nullPolar = nullPolar ∘ Prod.map id (fun g : ISO2 => g * h) :=
    funext fun ⟨q, g⟩ => nullPolar_mul_right_iso2 q g h
  rw [sl2NullMeasure, Measure.map_map (continuous_mul_const (iso2ToSL2C h)).measurable measurable_nullPolar,
    hcomp, ← Measure.map_map measurable_nullPolar hmp.measurable, hmp.map_eq]

end MackeyMassless

/-! ### Section 3: Classification of Measurable `ISO(2) → Circle` A.E.-Homomorphisms -/

open MackeyMassless
open scoped MackeyMassless

/-- Every group homomorphism `χ₀ : ISO2 →* Circle` vanishes on all `ISO(2)` translations
because `[ISO(2), ISO(2)]` contains `iso2Trans w` for every `w : ℂ`. -/
theorem iso2_hom_circle_trivial_on_trans (χ₀ : ISO2 →* Circle) (w : ℂ) : χ₀ (iso2Trans w) = 1 := by
  let iC : Circle := ⟨I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩
  have hcomm : iso2Trans w = iso2Rot iC * iso2Trans (-w / 2) * (iso2Rot iC)⁻¹ * (iso2Trans (-w / 2))⁻¹ := by
    apply ISO2.ext
    · change (1 : Circle) = iC * 1 * iC⁻¹ * 1⁻¹; group
    · change w = ((0 + (iC : ℂ) ^ 2 * (-w / 2)) + ((iC * 1 : Circle) : ℂ) ^ 2 * (-((iC⁻¹ : Circle) : ℂ) ^ 2 * 0)) +
        ((iC * 1 * iC⁻¹ : Circle) : ℂ) ^ 2 * (-((1⁻¹ : Circle) : ℂ) ^ 2 * (-w / 2))
      have hi2 : (iC : ℂ) ^ 2 = -1 := by change I ^ 2 = -1; exact Complex.I_sq
      have h1 : ((iC * 1 * iC⁻¹ : Circle) : ℂ) = 1 := by rw [mul_one, mul_inv_cancel, Circle.coe_one]
      rw [hi2, h1]; simp; ring
  rw [hcomm, map_mul, map_mul, map_mul, map_inv, map_inv,
    mul_comm (χ₀ (iso2Rot iC)), mul_assoc (χ₀ (iso2Trans (-w / 2))), mul_inv_cancel, mul_one, mul_inv_cancel]

/-- Every `circleHaar`-almost-everywhere measurable group homomorphism `ψ : Circle →* Circle` is
an integer power `u ↦ u ^ k` for a unique `k : ℤ`. -/
theorem circle_aemeasurable_hom_eq_zpow (ψ : Circle →* Circle)
    (hψ : AEMeasurable (fun u : Circle => (ψ u : ℂ)) circleHaar) :
    ∃! k : ℤ, ∀ u : Circle, ψ u = u ^ k := by
  have : Fact (0 < 2 * Real.pi) := ⟨Real.two_pi_pos⟩
  let f : AddCircle (2 * Real.pi) → ℂ := fun θ => (ψ (AddCircle.toCircle θ) : ℂ)
  have hf_mem : MemLp f 2 CircleHaar :=
    ⟨(hψ.comp_quasiMeasurePreserving measurePreserving_toCircle.quasiMeasurePreserving).aestronglyMeasurable, by
      rw [eLpNorm_congr_norm_ae (g := fun _ : AddCircle (2 * Real.pi) => (1 : ℂ)) (ae_of_all _ fun θ => by simp [f, Circle.norm_coe])]
      exact (memLp_const (1 : ℂ)).eLpNorm_lt_top⟩
  let v : Lp ℂ 2 CircleHaar := hf_mem.toLp f
  have hv_ne : v ≠ 0 := by
    intro h0; have hsq : ‖v‖ ^ 2 = 1 := by
      have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) v v)
      rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) v v)] at hi; simp only [inner_self_eq_norm_sq] at hi
      rw [hi, integral_congr_ae (hf_mem.coeFn_toLp.mono fun θ hθ => by change ‖(hf_mem.toLp f) θ‖ ^ 2 = 1; rw [hθ]; simp [f, Circle.norm_coe])]; simp
    rw [h0, norm_zero] at hsq; norm_num at hsq
  let B := @fourierBasis (2 * Real.pi) ⟨Real.two_pi_pos⟩
  obtain ⟨n, hn_ne⟩ : ∃ n : ℤ, B.repr v n ≠ 0 := by
    by_contra hall; push Not at hall
    exact hv_ne ((HilbertBasis.hasSum_repr B v).unique (by simp [hall, hasSum_zero] : HasSum (fun m : ℤ => B.repr v m • B m) 0))
  have hcoeff : B.repr v n = ∫ θ, starRingEnd ℂ (fourier (T := 2 * Real.pi) n θ) * f θ ∂CircleHaar := by
    rw [HilbertBasis.repr_apply_apply, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [coeFn_fourierLp (T := 2 * Real.pi) 2 n, hf_mem.coeFn_toLp] with θ h1 h2
    change ⟪B n θ, v θ⟫_ℂ = _; rw [show B n = fourierLp (T := 2 * Real.pi) 2 n from by simp [B], h1, h2, RCLike.inner_apply, mul_comm]
  have hf_eq (α : AddCircle (2 * Real.pi)) : f α = fourier (T := 2 * Real.pi) n α := by
    have hmul : B.repr v n * f α = fourier (T := 2 * Real.pi) n α * B.repr v n := by
      rw [hcoeff, ← integral_mul_const, ← integral_const_mul]
      have h1 : ∫ θ, starRingEnd ℂ (fourier (T := 2 * Real.pi) n θ) * f θ * f α ∂CircleHaar =
          ∫ θ, starRingEnd ℂ (fourier (T := 2 * Real.pi) n θ) * f (θ + α) ∂CircleHaar :=
        integral_congr_ae (ae_of_all _ fun θ => by dsimp [f]; rw [AddCircle.toCircle_add, map_mul, Circle.coe_mul, mul_assoc])
      rw [h1, ← integral_add_right_eq_self (fun θ => starRingEnd ℂ (fourier (T := 2 * Real.pi) n θ) * f (θ + α)) (-α)]
      refine integral_congr_ae (ae_of_all _ fun φ => ?_); dsimp only
      have hphi : φ + -α + α = φ := by abel
      have hfour : starRingEnd ℂ (fourier (T := 2 * Real.pi) n (φ + -α)) =
          fourier (T := 2 * Real.pi) n α * starRingEnd ℂ (fourier (T := 2 * Real.pi) n φ) := by
        simp only [fourier_apply, smul_add, smul_neg, AddCircle.toCircle_add, AddCircle.toCircle_neg,
          Circle.coe_mul, map_mul, Circle.coe_inv_eq_conj, RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
      rw [hphi, hfour, mul_assoc]
    exact mul_left_cancel₀ hn_ne (hmul.trans (mul_comm _ _))
  have hψ_eq (u : Circle) : ψ u = u ^ n := by
    let α : AddCircle (2 * Real.pi) := AddCircle.homeomorphCircle'.symm u
    have hα : AddCircle.toCircle α = u := by rw [toCircle_eq_hc']; exact AddCircle.homeomorphCircle'.apply_symm_apply u
    apply Subtype.ext; have h := hf_eq α; simp only [f, fourier_apply, AddCircle.toCircle_zsmul, hα] at h; exact h
  refine ⟨n, hψ_eq, fun m hm => ?_⟩
  have hBm : B m = B n := Lp.ext (by
    filter_upwards [coeFn_fourierLp (T := 2 * Real.pi) 2 m, coeFn_fourierLp (T := 2 * Real.pi) 2 n] with θ h1 h2
    rw [show B m = fourierLp (T := 2 * Real.pi) 2 m from by simp [B], show B n = fourierLp (T := 2 * Real.pi) 2 n from by simp [B],
      h1, h2, fourier_apply, fourier_apply, AddCircle.toCircle_zsmul, AddCircle.toCircle_zsmul]
    exact congr_arg Subtype.val ((hm (AddCircle.toCircle θ)).symm.trans (hψ_eq (AddCircle.toCircle θ))))
  by_contra hne; have h0 : ⟪B m, B n⟫_ℂ = 0 := B.orthonormal.2 hne
  rw [hBm, inner_self_eq_norm_sq_to_K, B.orthonormal.1 n] at h0; norm_num at h0

/-- **Classification of Measurable `ISO(2) → Circle` A.E.-Homomorphisms:** Any measurable map
`χ : ISO2 → Circle` satisfying `χ (h₁ * h₂) = χ h₁ * χ h₂` for `(iso2Haar × iso2Haar)`-almost
every `(h₁, h₂)` agrees `iso2Haar`-almost everywhere with `g ↦ g.angle ^ k` for a unique `k : ℤ`. -/
theorem iso2_ae_hom_circle_classification {χ : ISO2 → Circle}
    (hχ_m : Measurable fun g => (χ g : ℂ))
    (hχ : ∀ᵐ p ∂(iso2Haar.prod iso2Haar), χ (p.1 * p.2) = χ p.1 * χ p.2) :
    ∃! k : ℤ, ∀ᵐ g ∂iso2Haar, χ g = g.angle ^ k := by
  let E : Set ISO2 := {h₁ : ISO2 | ∀ᵐ h₂ ∂iso2Haar, χ (h₁ * h₂) = χ h₁ * χ h₂}
  have hE_ae : ∀ᵐ h₁ ∂iso2Haar, h₁ ∈ E := Measure.ae_ae_of_ae_prod hχ
  have hshift (g : ISO2) : ∀ᵐ x ∂iso2Haar, g * x ∈ E := (measurePreserving_mul_left iso2Haar g).quasiMeasurePreserving.ae hE_ae
  have hex (g : ISO2) : ∃ x : ISO2, x ∈ E ∧ g * x ∈ E := (hE_ae.and (hshift g)).exists
  have hwd (g x₁ x₂ : ISO2) (hx₁ : x₁ ∈ E) (hgx₁ : g * x₁ ∈ E) (hx₂ : x₂ ∈ E) (hgx₂ : g * x₂ ∈ E) :
      χ (g * x₁) * (χ x₁)⁻¹ = χ (g * x₂) * (χ x₂)⁻¹ := by
    have hx₁' : ∀ᵐ v ∂iso2Haar, χ (x₁ * v) = χ x₁ * χ v := hx₁
    have hgx₁' : ∀ᵐ v ∂iso2Haar, χ (g * x₁ * v) = χ (g * x₁) * χ v := hgx₁
    have h2 := (measurePreserving_mul_left iso2Haar (x₂⁻¹ * x₁)).quasiMeasurePreserving.ae hx₂
    have hg2 := (measurePreserving_mul_left iso2Haar (x₂⁻¹ * x₁)).quasiMeasurePreserving.ae hgx₂
    obtain ⟨y, hy1, hgy1, hy2, hgy2⟩ := (hx₁'.and (hgx₁'.and (h2.and hg2))).exists
    rw [show x₂ * (x₂⁻¹ * x₁ * y) = x₁ * y by group] at hy2
    rw [show g * x₂ * (x₂⁻¹ * x₁ * y) = g * x₁ * y by group] at hgy2
    calc χ (g * x₁) * (χ x₁)⁻¹ = (χ (g * x₁) * χ y) * (χ x₁ * χ y)⁻¹ := by group
      _ = χ (g * x₁ * y) * (χ (x₁ * y))⁻¹ := by rw [← hgy1, ← hy1]
      _ = (χ (g * x₂) * χ (x₂⁻¹ * x₁ * y)) * (χ x₂ * χ (x₂⁻¹ * x₁ * y))⁻¹ := by rw [hgy2, hy2]
      _ = χ (g * x₂) * (χ x₂)⁻¹ := by group
  let χ₀Fun (g : ISO2) : Circle := χ (g * (hex g).choose) * (χ (hex g).choose)⁻¹
  have hχ₀_eq (g x : ISO2) (hx : x ∈ E) (hgx : g * x ∈ E) : χ₀Fun g = χ (g * x) * (χ x)⁻¹ :=
    hwd g (hex g).choose x (hex g).choose_spec.1 (hex g).choose_spec.2 hx hgx
  let χ₀ : ISO2 →* Circle :=
    { toFun := χ₀Fun
      map_one' := by obtain ⟨x, hx⟩ := hE_ae.exists; rw [hχ₀_eq 1 x hx (by simpa using hx), one_mul, mul_inv_cancel]
      map_mul' := fun g₁ g₂ => by
        obtain ⟨x, hx, hg₂x, hg₁₂x⟩ := (hE_ae.and ((hshift g₂).and (hshift (g₁ * g₂)))).exists
        rw [hχ₀_eq (g₁ * g₂) x hx hg₁₂x, hχ₀_eq g₁ (g₂ * x) hg₂x (by simpa [mul_assoc] using hg₁₂x), hχ₀_eq g₂ x hx hg₂x, mul_assoc]; group }
  have hχ_ae_χ₀ : ∀ᵐ g ∂iso2Haar, χ g = χ₀ g := hE_ae.mono fun g hg => by
    obtain ⟨x, hx, hgx, hmul⟩ := (hE_ae.and ((hshift g).and hg)).exists
    change χ g = χ₀Fun g; rw [hχ₀_eq g x hx hgx, hmul, mul_inv_cancel_right]
  let ψ : Circle →* Circle :=
    { toFun := fun u => χ₀ (iso2Rot u), map_one' := χ₀.map_one, map_mul' := fun u₁ u₂ => by rw [iso2Rot_mul, map_mul] }
  have hχ₀_angle (g : ISO2) : χ₀ g = ψ g.angle := by
    conv_lhs => rw [iso2_decomp g]
    rw [map_mul, iso2_hom_circle_trivial_on_trans χ₀ g.trans, one_mul]; rfl
  have hprod_ae : ∀ᵐ p ∂(circleHaar.prod (volume : Measure ℂ)), χ (iso2Homeo p) = ψ p.1 :=
    (measurePreserving_iso2Homeo.quasiMeasurePreserving.ae hχ_ae_χ₀).mono fun p hp => hp.trans (hχ₀_angle _)
  obtain ⟨w₀, hw₀⟩ := (Measure.ae_ae_of_ae_prod ((Measure.measurePreserving_swap (μ := volume) (ν := circleHaar)).quasiMeasurePreserving.ae hprod_ae)).exists
  have hψ_aem : AEMeasurable (fun u : Circle => (ψ u : ℂ)) circleHaar :=
    ⟨fun u => (χ (iso2Homeo (u, w₀)) : ℂ),
     hχ_m.comp (iso2Homeo.continuous.measurable.comp (measurable_id.prodMk measurable_const)),
     hw₀.mono fun u hu => congr_arg Subtype.val hu.symm⟩
  obtain ⟨k, hk, hk_uniq⟩ := circle_aemeasurable_hom_eq_zpow ψ hψ_aem
  refine ⟨k, hχ_ae_χ₀.mono fun g hg => hg.trans ((hχ₀_angle g).trans (hk g.angle)), fun m hm => hk_uniq m fun u₀ => ?_⟩
  have hdiff : ∀ᵐ g ∂iso2Haar, g.angle ^ m = g.angle ^ k :=
    (hm.and (hχ_ae_χ₀.mono fun g hg => hg.trans ((hχ₀_angle g).trans (hk g.angle)))).mono fun g ⟨h1, h2⟩ => h1.symm.trans h2
  have hu_ae : ∀ᵐ u ∂circleHaar, u ^ m = u ^ k :=
    (Measure.ae_ae_of_ae_prod (measurePreserving_iso2Homeo.quasiMeasurePreserving.ae hdiff)).mono fun u hu => hu.exists.choose_spec
  obtain ⟨u, hu1, hu2⟩ := (hu_ae.and ((measurePreserving_mul_left circleHaar u₀).quasiMeasurePreserving.ae hu_ae)).exists
  rw [mul_zpow, mul_zpow, hu1] at hu2; exact (hk u₀).trans (mul_right_cancel hu2).symm

end
end EverythingIsALie.Spacetime.Wigner