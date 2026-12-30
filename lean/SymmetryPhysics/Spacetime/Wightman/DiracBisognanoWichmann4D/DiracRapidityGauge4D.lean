/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D.DiracWedgeGeometry4D
import SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D.RapiditySpectral4D

/-!
# Finite-Fiber `L²` Slicing & Rapidity-Adapted Spinor Gauge `diracRapidityGauge`

Constructs the unitary slicing of `Lp ℂ 2 (diracModeMeasure m)` into `4` copies of
`Lp ℂ 2 (onShellMeasure m)` and the fiberwise `SU(2)` rapidity-adapted spinor gauge
`diracRapidityGauge hm`, which decouples the 1-particle `(0, 1)`-boosts completely and maps
`diracWedgeConjOneParticle hm` (`J₁ = Z₁ Θ₁ piRotX1₁`) to a single off-diagonal spin/particle flip:

1. **Finite-Fiber Slicing (`lpCountProdEquiv`, `diracSliceEquiv`):**
   Generic `L²(count × ν) ≃ₗᵢ[ℂ] PiLp 2 (ι → L²(ν))` specialized to `DiracModeIdx`.
2. **Rapidity-Adapted `SU(2)` Gauge (`rapidityGaugeRot`, `diracRapidityGauge`):**
   Proves exact boost decoupling (`rapidityGaugeRot_boost`), constant `piRotX1` spin matrix
   `rotX1PiSU2` (`rapidityGaugeRot_rotX1Pi`), and constructs the unitary gauge `diracRapidityGauge`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Matrix
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal Matrix

noncomputable section

/-! ### Section 1: Generic Finite-Fiber `L²` Slicing & `diracSliceEquiv` -/

lemma ae_count_prod_iff {ι Y : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν] {P : ι × Y → Prop} :
    (∀ᵐ p ∂((Measure.count : Measure ι).prod ν), P p) ↔ ∀ i : ι, ∀ᵐ y ∂ν, P (i, y) := by
  constructor
  · intro h i
    have h0 := Measure.prod_prod (μ := (Measure.count : Measure ι)) (ν := ν) ({i} : Set ι) {y | ¬ P (i, y)}
    have hle : ((Measure.count : Measure ι).prod ν) (({i} : Set ι) ×ˢ {y | ¬ P (i, y)}) = 0 :=
      measure_mono_null (fun p hp => by rcases hp with ⟨rfl, hy⟩; exact hy) (ae_iff.mp h)
    rw [h0, Measure.count_singleton, one_mul] at hle; exact ae_iff.mpr hle
  · intro h; rw [ae_iff]
    refine measure_mono_null (t := ⋃ i : ι, ({i} : Set ι) ×ˢ {y | ¬ P (i, y)})
      (fun p hp => Set.mem_iUnion.mpr ⟨p.1, rfl, hp⟩) (measure_iUnion_null fun i => ?_)
    rw [Measure.prod_prod, Measure.count_singleton, one_mul]; exact ae_iff.mp (h i)

lemma ae_diracMode_slice {m : ℝ} {P : DiracModeIdx → Prop}
    (h : ∀ᵐ x ∂(diracModeMeasure m), P x) (b : Bool) (s : Fin 2) :
    ∀ᵐ q ∂(onShellMeasure m), P (b, s, q) :=
  (ae_count_prod_iff.mp ((ae_count_prod_iff.mp h) b)) s

private lemma memLp_slice_count {ι Y : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν] (f : Lp ℂ 2 ((Measure.count : Measure ι).prod ν)) (i : ι) :
    MemLp (fun y : Y => f (i, y)) 2 ν := by
  have hint : Integrable (fun p : ι × Y => ‖f p‖ ^ 2) ((Measure.count : Measure ι).prod ν) :=
    (Lp.memLp f).norm.integrable_sq
  have h1 := (integrable_prod_iff hint.aestronglyMeasurable).mp hint
  have hi : Integrable (fun y : Y => ‖f (i, y)‖ ^ 2) ν := by
    by_contra hnot
    have h0 : (Measure.count : Measure ι) ({i} : Set ι) = 0 :=
      measure_mono_null (Set.singleton_subset_iff.mpr hnot) (ae_iff.mp h1.1)
    simp at h0
  have haesm : AEStronglyMeasurable (fun y : Y => f (i, y)) ν := by
    obtain ⟨g, hgm, hgae⟩ := Lp.aestronglyMeasurable f
    exact ⟨fun y => g (i, y), hgm.comp_measurable (measurable_const.prodMk measurable_id), (ae_count_prod_iff.mp hgae) i⟩
  exact (memLp_two_iff_integrable_sq_norm haesm).mpr hi

private lemma memLp_reassemble_count {ι Y : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν] (g : PiLp 2 (fun _ : ι => Lp ℂ 2 ν)) :
    MemLp (fun p : ι × Y => g p.1 p.2) 2 ((Measure.count : Measure ι).prod ν) := by
  have haesm : AEStronglyMeasurable (fun p : ι × Y => g p.1 p.2) ((Measure.count : Measure ι).prod ν) := by
    refine ⟨fun p => (Lp.aestronglyMeasurable (g p.1)).mk (g p.1) p.2, ?_,
      ae_count_prod_iff.mpr fun i => (Lp.aestronglyMeasurable (g i)).ae_eq_mk⟩
    let F : ι → ι × Y → ℂ := fun i p => if p.1 = i then (Lp.aestronglyMeasurable (g i)).mk (g i) p.2 else 0
    have hsum : (fun p : ι × Y => (Lp.aestronglyMeasurable (g p.1)).mk (g p.1) p.2) = ∑ i : ι, F i :=
      funext fun p => by rw [Finset.sum_apply, Finset.sum_eq_single p.1 (fun i _ hi => by simp [F, hi.symm]) (by simp)]; simp [F]
    rw [hsum]
    exact Finset.stronglyMeasurable_sum Finset.univ fun i _ =>
      StronglyMeasurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
        ((Lp.aestronglyMeasurable (g i)).stronglyMeasurable_mk.comp_measurable measurable_snd) stronglyMeasurable_const
  refine (memLp_two_iff_integrable_sq_norm haesm).mpr ?_
  exact (integrable_prod_iff (haesm.norm.pow 2)).mpr ⟨ae_of_all _ fun i => (Lp.memLp (g i)).norm.integrable_sq, Integrable.of_finite⟩

/-- Unitary equivalence `L²(count × ν) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : ι => L²(ν))` for finite discrete `ι`. -/
def lpCountProdEquiv (ι : Type*) [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) [SigmaFinite ν] :
    Lp ℂ 2 ((Measure.count : Measure ι).prod ν) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : ι => Lp ℂ 2 ν) where
  toFun f := WithLp.toLp 2 fun i => (memLp_slice_count f i).toLp _
  invFun g := (memLp_reassemble_count g).toLp _
  map_add' f₁ f₂ := by
    ext i : 1; apply Lp.ext
    filter_upwards [(memLp_slice_count (f₁ + f₂) i).coeFn_toLp,
      Lp.coeFn_add ((memLp_slice_count f₁ i).toLp _) ((memLp_slice_count f₂ i).toLp _),
      (memLp_slice_count f₁ i).coeFn_toLp, (memLp_slice_count f₂ i).coeFn_toLp,
      (ae_count_prod_iff.mp (Lp.coeFn_add f₁ f₂)) i] with y h12 ha h1 h2 hfa
    change ((memLp_slice_count (f₁ + f₂) i).toLp _) y = ((memLp_slice_count f₁ i).toLp _ + (memLp_slice_count f₂ i).toLp _) y
    rw [h12, ha, Pi.add_apply, h1, h2, hfa]; rfl
  map_smul' c f := by
    ext i : 1; apply Lp.ext
    filter_upwards [(memLp_slice_count (c • f) i).coeFn_toLp,
      Lp.coeFn_smul c ((memLp_slice_count f i).toLp _), (memLp_slice_count f i).coeFn_toLp,
      (ae_count_prod_iff.mp (Lp.coeFn_smul c f)) i] with y h1 hs h2 hfc
    change ((memLp_slice_count (c • f) i).toLp _) y = (c • (memLp_slice_count f i).toLp _) y
    rw [h1, hs, Pi.smul_apply, h2, hfc]; rfl
  left_inv f := Lp.ext <| by
    have hslice := (ae_count_prod_iff (P := fun p => ((memLp_slice_count f p.1).toLp _ : Y → ℂ) p.2 = f p)).mpr
      fun i => (memLp_slice_count f i).coeFn_toLp
    filter_upwards [(memLp_reassemble_count (WithLp.toLp 2 fun i => (memLp_slice_count f i).toLp _)).coeFn_toLp, hslice] with p hp1 hp2
    exact hp1.trans hp2
  right_inv g := by
    ext i : 1; apply Lp.ext
    filter_upwards [(memLp_slice_count ((memLp_reassemble_count g).toLp _) i).coeFn_toLp,
      (ae_count_prod_iff.mp (memLp_reassemble_count g).coeFn_toLp) i] with y h1 h2
    exact h1.trans h2
  norm_map' f := by
    change ‖(WithLp.toLp 2 fun i => (memLp_slice_count f i).toLp _ : PiLp 2 (fun _ : ι => Lp ℂ 2 ν))‖ = ‖f‖
    have hsq : ‖(WithLp.toLp 2 fun i => (memLp_slice_count f i).toLp _ : PiLp 2 (fun _ : ι => Lp ℂ 2 ν))‖ ^ 2 = ‖f‖ ^ 2 := by
      rw [PiLp.norm_sq_eq_of_L2, lp_norm_sq_eq_integral_dirac f,
        integral_prod _ (Lp.memLp f).norm.integrable_sq, integral_fintype Integrable.of_finite]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
      rw [lp_norm_sq_eq_integral_dirac ((memLp_slice_count f i).toLp _)]
      exact integral_congr_ae ((memLp_slice_count f i).coeFn_toLp.mono fun y hy => by dsimp only; rw [hy])
    nlinarith [norm_nonneg (WithLp.toLp 2 fun i => (memLp_slice_count f i).toLp _ : PiLp 2 (fun _ : ι => Lp ℂ 2 ν)), norm_nonneg f]

lemma lpCountProdEquiv_coeFn {ι Y : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν]
    (f : Lp ℂ 2 ((Measure.count : Measure ι).prod ν)) (i : ι) :
    (lpCountProdEquiv ι ν f i : Y → ℂ) =ᵐ[ν] fun y => f (i, y) := (memLp_slice_count f i).coeFn_toLp

lemma lpCountProdEquiv_symm_coeFn {ι Y : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν]
    (g : PiLp 2 (fun _ : ι => Lp ℂ 2 ν)) :
    ((lpCountProdEquiv ι ν).symm g : ι × Y → ℂ) =ᵐ[(Measure.count : Measure ι).prod ν] fun p => g p.1 p.2 :=
  (memLp_reassemble_count g).coeFn_toLp

/-- Measurable equivalence `DiracModeIdx ≃ᵐ (Bool × Fin 2) × (Fin 3 → ℝ)` preserving `diracModeMeasure m`. -/
def diracModeAssoc : DiracModeIdx ≃ᵐ (Bool × Fin 2) × (Fin 3 → ℝ) where
  toFun x := ((x.1, x.2.1), x.2.2)
  invFun y := (y.1.1, y.1.2, y.2)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun := (measurable_fst.prodMk (measurable_fst.comp measurable_snd)).prodMk (measurable_snd.comp measurable_snd)
  measurable_invFun := (measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)

lemma measurePreserving_diracModeAssoc (m : ℝ) :
    MeasurePreserving diracModeAssoc (diracModeMeasure m)
      ((Measure.count : Measure (Bool × Fin 2)).prod (onShellMeasure m)) := by
  refine ⟨diracModeAssoc.measurable, (Measure.prod_eq fun s t _ ht => ?_).symm⟩
  have hfin : s.Finite := Set.toFinite s
  rw [Measure.map_apply diracModeAssoc.measurable (MeasurableSet.of_discrete.prod ht),
    Measure.count_apply_finite _ hfin]
  have hunion : diracModeAssoc ⁻¹' (s ×ˢ t) = ⋃ p ∈ hfin.toFinset, ({p.1} : Set Bool) ×ˢ (({p.2} : Set (Fin 2)) ×ˢ t) := by
    ext ⟨b, s', q⟩; simp [diracModeAssoc]
  rw [hunion, measure_biUnion_finset (fun a _ b _ h => Set.disjoint_left.mpr fun x ha hb =>
      h (Prod.ext ((Set.mem_singleton_iff.mp ha.1).symm.trans (Set.mem_singleton_iff.mp hb.1))
        ((Set.mem_singleton_iff.mp ha.2.1).symm.trans (Set.mem_singleton_iff.mp hb.2.1))))
    (fun _ _ => MeasurableSet.of_discrete.prod (MeasurableSet.of_discrete.prod ht))]
  have hterm (p : Bool × Fin 2) : diracModeMeasure m (({p.1} : Set Bool) ×ˢ (({p.2} : Set (Fin 2)) ×ˢ t)) = onShellMeasure m t := by
    unfold diracModeMeasure; rw [Measure.prod_prod, Measure.prod_prod, Measure.count_singleton, Measure.count_singleton, one_mul, one_mul]
  simp_rw [hterm, Finset.sum_const, nsmul_eq_mul]

/-- Unitary slicing `L²(diracModeMeasure m) ≃ₗᵢ[ℂ] PiLp 2 (Bool × Fin 2 → L²(onShellMeasure m))`. -/
def diracSliceEquiv (m : ℝ) :
    Lp ℂ 2 (diracModeMeasure m) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Bool × Fin 2 => Lp ℂ 2 (onShellMeasure m)) :=
  let eq1 : Lp ℂ 2 (diracModeMeasure m) ≃ₗᵢ[ℂ]
      Lp ℂ 2 ((Measure.count : Measure (Bool × Fin 2)).prod (onShellMeasure m)) :=
    { toFun := Lp.compMeasurePreservingₗᵢ ℂ diracModeAssoc.symm (measurePreserving_diracModeAssoc m).symm
      invFun := Lp.compMeasurePreservingₗᵢ ℂ diracModeAssoc (measurePreserving_diracModeAssoc m)
      map_add' := map_add _, map_smul' := map_smul _
      left_inv := fun f => Lp.ext (by
        filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving diracModeAssoc.symm (measurePreserving_diracModeAssoc m).symm f) (measurePreserving_diracModeAssoc m),
          (measurePreserving_diracModeAssoc m).quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving f (measurePreserving_diracModeAssoc m).symm)] with x h1 h2
        change (Lp.compMeasurePreserving diracModeAssoc (measurePreserving_diracModeAssoc m) (Lp.compMeasurePreserving diracModeAssoc.symm (measurePreserving_diracModeAssoc m).symm f)) x = f x
        rw [h1, Function.comp_apply, h2, Function.comp_apply, diracModeAssoc.symm_apply_apply])
      right_inv := fun g => Lp.ext (by
        filter_upwards [Lp.coeFn_compMeasurePreserving (Lp.compMeasurePreserving diracModeAssoc (measurePreserving_diracModeAssoc m) g) (measurePreserving_diracModeAssoc m).symm,
          (measurePreserving_diracModeAssoc m).symm.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving g (measurePreserving_diracModeAssoc m))] with x h1 h2
        change (Lp.compMeasurePreserving diracModeAssoc.symm (measurePreserving_diracModeAssoc m).symm (Lp.compMeasurePreserving diracModeAssoc (measurePreserving_diracModeAssoc m) g)) x = g x
        rw [h1, Function.comp_apply, h2, Function.comp_apply, diracModeAssoc.apply_symm_apply])
      norm_map' := (Lp.compMeasurePreservingₗᵢ ℂ diracModeAssoc.symm (measurePreserving_diracModeAssoc m).symm).norm_map }
  eq1.trans (lpCountProdEquiv (Bool × Fin 2) (onShellMeasure m))

lemma diracSliceEquiv_coeFn (m : ℝ) (ψ : Lp ℂ 2 (diracModeMeasure m)) (b : Bool) (s : Fin 2) :
    (diracSliceEquiv m ψ (b, s) : (Fin 3 → ℝ) → ℂ) =ᵐ[onShellMeasure m] fun q => ψ (b, s, q) := by
  let ψ' := Lp.compMeasurePreservingₗᵢ ℂ diracModeAssoc.symm (measurePreserving_diracModeAssoc m).symm ψ
  filter_upwards [lpCountProdEquiv_coeFn ψ' (b, s),
    (ae_count_prod_iff.mp (Lp.coeFn_compMeasurePreserving ψ (measurePreserving_diracModeAssoc m).symm)) (b, s)] with q h1 h2
  exact h1.trans h2

lemma diracSliceEquiv_symm_coeFn (m : ℝ) (g : PiLp 2 (fun _ : Bool × Fin 2 => Lp ℂ 2 (onShellMeasure m))) :
    ((diracSliceEquiv m).symm g : DiracModeIdx → ℂ) =ᵐ[diracModeMeasure m] fun x => g (x.1, x.2.1) x.2.2 := by
  filter_upwards [Lp.coeFn_compMeasurePreserving ((lpCountProdEquiv (Bool × Fin 2) (onShellMeasure m)).symm g) (measurePreserving_diracModeAssoc m),
    (measurePreserving_diracModeAssoc m).quasiMeasurePreserving.ae (lpCountProdEquiv_symm_coeFn g)] with x h1 h2
  exact h1.trans h2

/-! ### Section 2: Rapidity-Adapted Spinor Gauge `diracRapidityGauge` -/

/-- Rapidity `η(q) = arsinh(q₀ / m_⊥(q₁, q₂))` and transverse momentum `q_⊥ = (0, q₁, q₂)`. -/
def rapidityOfMom (m : ℝ) (q : Fin 3 → ℝ) : ℝ := momToRapidity m q 0
def transMom (q : Fin 3 → ℝ) : Fin 3 → ℝ := ![0, q 1, q 2]

lemma continuous_rapidityOfMom {m : ℝ} (hm : 0 < m) : Continuous (rapidityOfMom m) :=
  (EuclideanSpace.proj 0).continuous.comp (continuous_momToRapidity hm)
lemma continuous_transMom : Continuous transMom :=
  continuous_pi fun i => by fin_cases i; exact continuous_const; exact continuous_apply 1; exact continuous_apply 2
lemma transMom_rapidityToMom (m : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    transMom (rapidityToMom m v) = ![0, v 1, v 2] := by ext i; fin_cases i <;> rfl

lemma sl2Act_boost01_transMom {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    sl2Act (boost01SL2C (rapidityOfMom m q)) (onShellFourMom hm (transMom q)) = onShellFourMom hm q := by
  have hω : omegaMass m (transMom q) = transMass m (q 1) (q 2) := by
    have h := omegaMass_rapidityToMom hm (WithLp.toLp 2 ![0, q 1, q 2])
    have heq : rapidityToMom m (WithLp.toLp 2 ![0, q 1, q 2]) = transMom q := by ext i; fin_cases i <;> simp [rapidityToMom, transMom]
    rw [heq] at h; simpa using h
  have hrap : rapidityToMom m (momToRapidity m q) = q := rapidityToMom_momToRapidity hm q
  have hωq : omegaMass m q = transMass m (q 1) (q 2) * Real.cosh (rapidityOfMom m q) := by
    have h := omegaMass_rapidityToMom hm (momToRapidity m q)
    rw [hrap] at h; exact h
  have hq0 : q 0 = transMass m (q 1) (q 2) * Real.sinh (rapidityOfMom m q) := congr_fun hrap.symm 0
  rw [sl2Act_boost01SL2C]
  ext μ; fin_cases μ
  · change onShellFourMom hm (transMom q) 0 * Real.cosh (rapidityOfMom m q) +
      onShellFourMom hm (transMom q) 1 * Real.sinh (rapidityOfMom m q) = onShellFourMom hm q 0
    rw [onShellFourMom_zero, onShellFourMom_one, onShellFourMom_zero, hω, hωq]; simp [transMom]
  · change onShellFourMom hm (transMom q) 0 * Real.sinh (rapidityOfMom m q) +
      onShellFourMom hm (transMom q) 1 * Real.cosh (rapidityOfMom m q) = onShellFourMom hm q 1
    rw [onShellFourMom_zero, onShellFourMom_one, onShellFourMom_one, hω, hq0]; simp [transMom]
  · simp [onShellFourMom_two, transMom]
  · simp [onShellFourMom_three, transMom]

/-- Rapidity-adapted `SL(2, ℂ)` boost `L_rap(q) = boost01(η(q)) * massiveBoost(p(q_⊥))` and
exact `SU(2)` gauge rotation `W_rap(q) = massiveBoost(p(q))⁻¹ * L_rap(q)`. -/
def rapidityAdaptedBoost {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) : SL2C :=
  boost01SL2C (rapidityOfMom m q) * massiveBoost hm (massShellChart hm (transMom q))

def rapidityGaugeRot {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) : SU2 :=
  wignerRotSU2 hm (boost01SL2C (rapidityOfMom m q)) (massShellChart hm (transMom q))

lemma rapidityGaugeRot_eq {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    (rapidityGaugeRot hm q).1 = (massiveBoost hm (massShellChart hm q))⁻¹ * rapidityAdaptedBoost hm q := by
  have hchart : sl2ActMassShell (boost01SL2C (rapidityOfMom m q)) (massShellChart hm (transMom q)) = massShellChart hm q :=
    Subtype.ext (sl2Act_boost01_transMom hm q)
  change (massiveBoost hm (sl2ActMassShell (boost01SL2C (rapidityOfMom m q)) (massShellChart hm (transMom q))))⁻¹ *
      boost01SL2C (rapidityOfMom m q) * massiveBoost hm (massShellChart hm (transMom q)) = _
  rw [hchart, rapidityAdaptedBoost, mul_assoc]

lemma rapidityOfMom_boostSpatial {m : ℝ} (hm : 0 < m) (t : ℝ) (q : Fin 3 → ℝ) :
    rapidityOfMom m (boostSpatial hm (boost01SL2C t)⁻¹ q) = rapidityOfMom m q - t ∧
    transMom (boostSpatial hm (boost01SL2C t)⁻¹ q) = transMom q := by
  set v := momToRapidity m q
  have hq : q = rapidityToMom m v := (rapidityToMom_momToRapidity hm q).symm
  have hsh : boostSpatial hm (boost01SL2C t)⁻¹ (rapidityToMom m v) =
      rapidityToMom m (WithLp.toLp 2 ![v 0 - t, v 1, v 2]) := by
    rw [boost01SL2C_inv]
    have hact := sl2Act_boost01SL2C (-t) (onShellFourMom hm (rapidityToMom m v))
    have hω := omegaMass_rapidityToMom hm v
    ext i; fin_cases i
    · change (sl2Act (boost01SL2C (-t)) (onShellFourMom hm (rapidityToMom m v))) 1 = transMass m (v 1) (v 2) * Real.sinh (v 0 - t)
      rw [hact, Matrix.cons_val_one, onShellFourMom_zero, hω, onShellFourMom_one]
      simp only [rapidityToMom, Matrix.cons_val_zero, Real.sinh_sub, Real.sinh_neg, Real.cosh_neg]; ring
    · change (sl2Act (boost01SL2C (-t)) (onShellFourMom hm (rapidityToMom m v))) 2 = v 1; rw [hact]; simp [rapidityToMom]
    · change (sl2Act (boost01SL2C (-t)) (onShellFourMom hm (rapidityToMom m v))) 3 = v 2; rw [hact]; simp [rapidityToMom]
  rw [hq, hsh]; constructor
  · unfold rapidityOfMom; rw [momToRapidity_rapidityToMom hm, momToRapidity_rapidityToMom hm]; rfl
  · ext i; fin_cases i <;> simp [transMom, rapidityToMom]

private lemma diracWignerRot_val {m : ℝ} (hm : 0 < m) (A : SL2C) (q : Fin 3 → ℝ) :
    (diracWignerRot hm A q).1 = (massiveBoost hm (massShellChart hm q))⁻¹ * A *
      massiveBoost hm (massShellChart hm (boostSpatial hm A⁻¹ q)) := by
  have hch : sl2ActMassShell A (massShellChart hm (boostSpatial hm A⁻¹ q)) = massShellChart hm q := by
    apply Subtype.ext; change sl2Act A (onShellFourMom hm (boostSpatial hm A⁻¹ q)) = onShellFourMom hm q
    unfold onShellFourMom boostSpatial; rw [massShellChart_spatialOfMassShell]
    change sl2Act A (sl2Act A⁻¹ _) = _; rw [← sl2Act_mul, mul_inv_cancel, sl2Act_one]
  change (massiveBoost hm (sl2ActMassShell _ _))⁻¹ * _ * _ = _; rw [hch]

/-- **Exact Boost Decoupling:** In the rapidity-adapted gauge, the `(0, 1)`-boost Wigner rotation is `1`. -/
theorem rapidityGaugeRot_boost {m : ℝ} (hm : 0 < m) (t : ℝ) (q : Fin 3 → ℝ) :
    (rapidityGaugeRot hm q)⁻¹ * diracWignerRot hm (boost01SL2C t) q *
      rapidityGaugeRot hm (boostSpatial hm (boost01SL2C t)⁻¹ q) = 1 := by
  apply Subtype.ext; apply Subtype.ext
  obtain ⟨hrap, htr⟩ := rapidityOfMom_boostSpatial hm t q
  have hsub : (boost01SL2C (rapidityOfMom m q))⁻¹ * boost01SL2C t * boost01SL2C (rapidityOfMom m q - t) = 1 := by
    rw [boost01SL2C_inv, ← boost01SL2C_add, ← boost01SL2C_add,
      show -rapidityOfMom m q + t + (rapidityOfMom m q - t) = 0 by ring, boost01SL2C_zero]
  have hprod : (rapidityGaugeRot hm q)⁻¹.1 * (diracWignerRot hm (boost01SL2C t) q).1 *
      (rapidityGaugeRot hm (boostSpatial hm (boost01SL2C t)⁻¹ q)).1 = 1 := by
    change (rapidityGaugeRot hm q).1⁻¹ * _ * _ = _
    rw [rapidityGaugeRot_eq hm q, rapidityGaugeRot_eq hm _, diracWignerRot_val hm]
    unfold rapidityAdaptedBoost; rw [hrap, htr]
    calc _ = (massiveBoost hm (massShellChart hm (transMom q)))⁻¹ *
            ((boost01SL2C (rapidityOfMom m q))⁻¹ * boost01SL2C t * boost01SL2C (rapidityOfMom m q - t)) *
            massiveBoost hm (massShellChart hm (transMom q)) := by group
      _ = 1 := by rw [hsub, mul_one, inv_mul_cancel]
  exact congr_arg Subtype.val hprod

/-- `rotX1PiSL2C` viewed as an element of `SU(2)`. -/
def rotX1PiSU2 : SU2 :=
  ⟨rotX1PiSL2C, by ext i j; fin_cases i <;> fin_cases j <;> simp [rotX1PiSL2C, Matrix.mul_apply, Fin.sum_univ_two, conjTranspose_apply]⟩

lemma rotX1Pi_conj_massiveBoost {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    rotX1PiSL2C * massiveBoost hm (massShellChart hm (boostSpatial hm rotX1PiSL2C⁻¹ q)) * rotX1PiSL2C⁻¹ =
      massiveBoost hm (massShellChart hm q) := by
  apply Subtype.ext
  have hinv_mat : rotX1PiSL2C⁻¹.1 = -rotX1PiSL2C.1 := congr_arg Subtype.val rotX1PiSL2C_inv
  have hinv : rotX1PiSL2C⁻¹.1 = rotX1PiSL2C.1ᴴ := by
    rw [hinv_mat]; ext i j; fin_cases i <;> fin_cases j <;> simp [rotX1PiSL2C, conjTranspose_apply]
  have hact : sl2Act rotX1PiSL2C (massShellChart hm (boostSpatial hm rotX1PiSL2C⁻¹ q)).1 = (massShellChart hm q).1 := by
    change sl2Act rotX1PiSL2C (onShellFourMom hm (boostSpatial hm rotX1PiSL2C⁻¹ q)) = onShellFourMom hm q
    unfold onShellFourMom boostSpatial; rw [massShellChart_spatialOfMassShell]
    change sl2Act rotX1PiSL2C (sl2Act rotX1PiSL2C⁻¹ _) = _; rw [← sl2Act_mul, mul_inv_cancel, sl2Act_one]
  have h0 : (massShellChart hm (boostSpatial hm rotX1PiSL2C⁻¹ q)).1 0 = (massShellChart hm q).1 0 := by
    rw [← hact, sl2Act_rotX1PiSL2C]; rfl
  have hR_unit : rotX1PiSL2C.1 * rotX1PiSL2C.1ᴴ = 1 := rotX1PiSU2.2
  change rotX1PiSL2C.1 * (massiveBoost hm _).1 * rotX1PiSL2C⁻¹.1 = (massiveBoost hm _).1
  rw [hinv]; unfold massiveBoost
  change rotX1PiSL2C.1 * ((Real.sqrt (2 * m * ((massShellChart hm _).1 0 + m)) : ℂ)⁻¹ •
      (pauliMat (massShellChart hm _).1 + (m : ℂ) • 1)) * rotX1PiSL2C.1ᴴ =
    (Real.sqrt (2 * m * ((massShellChart hm q).1 0 + m)) : ℂ)⁻¹ • (pauliMat (massShellChart hm q).1 + (m : ℂ) • 1)
  rw [h0, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, ← pauliMat_sl2Act, hact,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hR_unit]

/-- **Exact `piRotX1` Gauge Identity:** In the rapidity-adapted gauge, `piRotX1` has constant spin matrix `rotX1PiSU2`. -/
theorem rapidityGaugeRot_rotX1Pi {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    (rapidityGaugeRot hm q)⁻¹ * diracWignerRot hm rotX1PiSL2C q *
      rapidityGaugeRot hm (boostSpatial hm rotX1PiSL2C⁻¹ q) = rotX1PiSU2 := by
  apply Subtype.ext; apply Subtype.ext
  have hrap : rapidityOfMom m (boostSpatial hm rotX1PiSL2C⁻¹ q) = rapidityOfMom m q := by
    rw [boostSpatial_rotX1PiSL2C_inv hm]; unfold rapidityOfMom momToRapidity transMass; simp
  have htr : transMom (boostSpatial hm rotX1PiSL2C⁻¹ q) = boostSpatial hm rotX1PiSL2C⁻¹ (transMom q) := by
    rw [boostSpatial_rotX1PiSL2C_inv hm, boostSpatial_rotX1PiSL2C_inv hm]; ext i; fin_cases i <;> simp [transMom]
  have hcomm : (boost01SL2C (rapidityOfMom m q))⁻¹ * rotX1PiSL2C * boost01SL2C (rapidityOfMom m q) = rotX1PiSL2C := by
    rw [boost01SL2C_inv, ← rotX1PiSL2C_comm_boost01SL2C, mul_assoc, ← boost01SL2C_add, neg_add_cancel, boost01SL2C_zero, mul_one]
  have hmb : (massiveBoost hm (massShellChart hm (transMom q)))⁻¹ * rotX1PiSL2C *
      massiveBoost hm (massShellChart hm (boostSpatial hm rotX1PiSL2C⁻¹ (transMom q))) = rotX1PiSL2C := by
    rw [← rotX1Pi_conj_massiveBoost hm (transMom q)]; group
  have hprod : (rapidityGaugeRot hm q)⁻¹.1 * (diracWignerRot hm rotX1PiSL2C q).1 *
      (rapidityGaugeRot hm (boostSpatial hm rotX1PiSL2C⁻¹ q)).1 = rotX1PiSL2C := by
    change (rapidityGaugeRot hm q).1⁻¹ * _ * _ = _
    rw [rapidityGaugeRot_eq hm q, rapidityGaugeRot_eq hm _, diracWignerRot_val hm]
    unfold rapidityAdaptedBoost; rw [hrap, htr]
    calc _ = (massiveBoost hm (massShellChart hm (transMom q)))⁻¹ *
            ((boost01SL2C (rapidityOfMom m q))⁻¹ * rotX1PiSL2C * boost01SL2C (rapidityOfMom m q)) *
            massiveBoost hm (massShellChart hm (boostSpatial hm rotX1PiSL2C⁻¹ (transMom q))) := by group
      _ = rotX1PiSL2C := by rw [hcomm, hmb]
  exact congr_arg Subtype.val hprod

lemma continuous_rapidityGaugeRot_val {m : ℝ} (hm : 0 < m) :
    Continuous fun q : Fin 3 → ℝ => (rapidityGaugeRot hm q).1.1 := by
  have h1 : ∀ q, (rapidityGaugeRot hm q).1.1 =
      ((massiveBoost hm (massShellChart hm q))⁻¹).1 * (boost01SL2C (rapidityOfMom m q)).1 *
        (massiveBoost hm (massShellChart hm (transMom q))).1 := fun q => by
    rw [rapidityGaugeRot_eq hm q, rapidityAdaptedBoost]; exact (Matrix.mul_assoc _ _ _).symm
  simp_rw [h1]
  have hmb : Continuous fun q : Fin 3 → ℝ => (massiveBoost hm (massShellChart hm q)).1 := by
    have hcomp (μ : Fin 4) : Continuous fun q : Fin 3 → ℝ => (massShellChart hm q).1 μ :=
      (continuous_apply μ).comp (continuous_onShellFourMom hm)
    have hden : Continuous fun q : Fin 3 → ℝ => (Real.sqrt (2 * m * ((massShellChart hm q).1 0 + m)) : ℂ)⁻¹ :=
      (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.mul ((hcomp 0).add continuous_const)))).inv₀
        fun q => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos (by positivity) (add_pos (massShellChart hm q).2.2 hm))).ne'
    have hpauli : Continuous fun q : Fin 3 → ℝ => pauliMat (massShellChart hm q).1 :=
      continuous_pi fun i => continuous_pi fun j => by
        fin_cases i <;> fin_cases j
        · exact Complex.continuous_ofReal.comp ((hcomp 0).add (hcomp 3))
        · exact (Complex.continuous_ofReal.comp (hcomp 1)).sub ((Complex.continuous_ofReal.comp (hcomp 2)).mul continuous_const)
        · exact (Complex.continuous_ofReal.comp (hcomp 1)).add ((Complex.continuous_ofReal.comp (hcomp 2)).mul continuous_const)
        · exact Complex.continuous_ofReal.comp ((hcomp 0).sub (hcomp 3))
    exact hden.smul (hpauli.add continuous_const)
  have hent (r c : Fin 2) : Continuous fun q : Fin 3 → ℝ => (massiveBoost hm (massShellChart hm q)).1 r c :=
    (continuous_apply c).comp ((continuous_apply r).comp hmb)
  have hinv : Continuous fun q : Fin 3 → ℝ => ((massiveBoost hm (massShellChart hm q))⁻¹).1 := by
    have hsl (B : SL2C) : (B⁻¹).1 = Matrix.adjugate B.1 := by
      have hB : B.1 * Matrix.adjugate B.1 = 1 := by rw [Matrix.mul_adjugate, B.2, one_smul]
      calc (B⁻¹).1 = ((B⁻¹).1 * B.1) * Matrix.adjugate B.1 := by rw [Matrix.mul_assoc, hB, Matrix.mul_one]
        _ = Matrix.adjugate B.1 := by rw [show (B⁻¹).1 * B.1 = 1 from congr_arg Subtype.val (inv_mul_cancel B), Matrix.one_mul]
    simp_rw [hsl]; refine continuous_pi fun i => continuous_pi fun j => ?_; fin_cases i <;> fin_cases j
    · exact (hent 1 1).congr fun _ => by simp [Matrix.adjugate_fin_two]
    · exact (hent 0 1).neg.congr fun _ => by simp [Matrix.adjugate_fin_two]
    · exact (hent 1 0).neg.congr fun _ => by simp [Matrix.adjugate_fin_two]
    · exact (hent 0 0).congr fun _ => by simp [Matrix.adjugate_fin_two]
  have hbst : Continuous fun q : Fin 3 → ℝ => (boost01SL2C (rapidityOfMom m q)).1 :=
    continuous_pi fun i => continuous_pi fun j => by
      fin_cases i <;> fin_cases j <;>
        exact Complex.continuous_ofReal.comp (by first | exact Real.continuous_cosh.comp ((continuous_rapidityOfMom hm).div_const 2) | exact Real.continuous_sinh.comp ((continuous_rapidityOfMom hm).div_const 2))
  exact (hinv.mul hbst).mul (hmb.comp continuous_transMom)

/-! ### Section 3: Unitary Rapidity Gauge `diracRapidityGauge` & Exact Intertwining -/

private def fiberSU2Raw {m : ℝ} (W : (Fin 3 → ℝ) → SU2) (ψ : Lp ℂ 2 (diracModeMeasure m)) (x : DiracModeIdx) : ℂ :=
  ∑ s' : Fin 2, wignerSpinHalfMat x.1 (W x.2.2) x.2.1 s' * ψ (x.1, s', x.2.2)

private lemma fiberSU2Raw_memLp {m : ℝ} (hm : 0 < m) (W : (Fin 3 → ℝ) → SU2)
    (hWc : Continuous fun q => (W q).1.1) (ψ : Lp ℂ 2 (diracModeMeasure m)) :
    MemLp (fiberSU2Raw W ψ) 2 (diracModeMeasure m) := by
  have hrew : fiberSU2Raw W ψ = fun x => ∑ t : Fin 2, wignerSpinHalfMat x.1 (W x.2.2) x.2.1 (x.2.1 + t) *
      ψ (diracModeShift hm 1 t x) := funext fun x => by
    unfold fiberSU2Raw
    let e : Fin 2 ≃ Fin 2 := ⟨fun t => x.2.1 + t, fun s' => s' - x.2.1, fun t => add_sub_cancel_left _ _, fun s' => add_sub_cancel _ _⟩
    rw [← Equiv.sum_comp e]; exact Finset.sum_congr rfl fun t _ => by simp [e, diracModeShift, boostSpatial_one]
  rw [hrew]; refine memLp_finsetSum Finset.univ fun t _ => ?_
  have hc : Continuous fun x : DiracModeIdx => wignerSpinHalfMat x.1 (W x.2.2) x.2.1 (x.2.1 + t) := by
    rw [continuous_iff_continuousAt]; intro ⟨b, s, q⟩
    have h1 : Continuous fun q' => wignerSpinHalfMat b (W q') s (s + t) := by
      have hM := (continuous_apply (s + t)).comp ((continuous_apply s).comp hWc)
      cases b; exact hM; exact Complex.continuous_conj.comp hM
    exact (h1.comp (continuous_snd.comp continuous_snd)).continuousAt.congr
      (Filter.eventually_of_mem (((isOpen_discrete {b}).prod ((isOpen_discrete {s}).prod isOpen_univ)).mem_nhds ⟨rfl, rfl, trivial⟩)
        fun ⟨b', s', q'⟩ ⟨hb, hs, _⟩ => by rw [Set.mem_singleton_iff] at hb hs; subst hb hs; rfl)
  have hψ := (Lp.memLp ψ).comp_measurePreserving (measurePreserving_diracModeShift hm 1 t)
  refine hψ.norm.mono' (hc.aestronglyMeasurable.mul hψ.1) (ae_of_all _ fun x => ?_)
  rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) (norm_wignerSpinHalfMat_entry_le_one _ _ _ _)

private lemma integrable_count_slice {ι Y : Type*} [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    [MeasurableSpace Y] {ν : Measure Y} [SigmaFinite ν] {f : ι × Y → ℝ}
    (hf : Integrable f ((Measure.count : Measure ι).prod ν)) (i : ι) : Integrable (fun y => f (i, y)) ν := by
  by_contra hnot
  have h0 : (Measure.count : Measure ι) ({i} : Set ι) = 0 :=
    measure_mono_null (Set.singleton_subset_iff.mpr hnot) (ae_iff.mp ((integrable_prod_iff hf.aestronglyMeasurable).mp hf).1)
  simp at h0

private lemma fiberSU2_norm_sq {m : ℝ} (hm : 0 < m) (W : (Fin 3 → ℝ) → SU2)
    (hWc : Continuous fun q => (W q).1.1) (ψ : Lp ℂ 2 (diracModeMeasure m)) :
    ‖(fiberSU2Raw_memLp hm W hWc ψ).toLp _‖ ^ 2 = ‖ψ‖ ^ 2 := by
  have hL : ‖(fiberSU2Raw_memLp hm W hWc ψ).toLp _‖ ^ 2 = ∫ x, ‖fiberSU2Raw W ψ x‖ ^ 2 ∂(diracModeMeasure m) :=
    (lp_norm_sq_eq_integral_dirac _).trans (integral_congr_ae ((fiberSU2Raw_memLp hm W hWc ψ).coeFn_toLp.mono fun x hx => by dsimp only; rw [hx]))
  have hR : ‖ψ‖ ^ 2 = ∫ x, ‖ψ x‖ ^ 2 ∂(diracModeMeasure m) := lp_norm_sq_eq_integral_dirac ψ
  have hL_int : Integrable (fun x : Bool × Fin 2 × (Fin 3 → ℝ) => ‖fiberSU2Raw W ψ x‖ ^ 2)
      ((Measure.count : Measure Bool).prod ((Measure.count : Measure (Fin 2)).prod (onShellMeasure m))) :=
    (fiberSU2Raw_memLp hm W hWc ψ).norm.integrable_sq
  have hR_int : Integrable (fun x : Bool × Fin 2 × (Fin 3 → ℝ) => ‖ψ x‖ ^ 2)
      ((Measure.count : Measure Bool).prod ((Measure.count : Measure (Fin 2)).prod (onShellMeasure m))) :=
    (Lp.memLp ψ).norm.integrable_sq
  rw [hL, hR]
  change ∫ x : Bool × Fin 2 × (Fin 3 → ℝ), ‖fiberSU2Raw W ψ x‖ ^ 2 ∂((Measure.count : Measure Bool).prod ((Measure.count : Measure (Fin 2)).prod (onShellMeasure m))) =
    ∫ x : Bool × Fin 2 × (Fin 3 → ℝ), ‖ψ x‖ ^ 2 ∂((Measure.count : Measure Bool).prod ((Measure.count : Measure (Fin 2)).prod (onShellMeasure m)))
  rw [integral_prod _ hL_int, integral_fintype Integrable.of_finite,
    integral_prod _ hR_int, integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  have hprodL := integrable_count_slice hL_int b
  have hprodR := integrable_count_slice hR_int b
  rw [integral_prod _ hprodL, integral_fintype Integrable.of_finite,
    integral_prod _ hprodR, integral_fintype Integrable.of_finite]
  simp only [Measure.real, Measure.count_singleton, ENNReal.toReal_one, one_smul]
  rw [← integral_finsetSum Finset.univ (fun s _ => integrable_count_slice hprodL s),
    ← integral_finsetSum Finset.univ (fun s _ => integrable_count_slice hprodR s)]
  refine integral_congr_ae (ae_of_all _ fun q => Complex.ofReal_injective ?_); push_cast
  let U : Matrix (Fin 2) (Fin 2) ℂ := wignerSpinHalfMat b (W q)
  have hU : Uᴴ * U = 1 := wignerSpinHalfMat_conjTranspose_mul b (W q)
  have hsq (z : ℂ) : (‖z‖ : ℂ) ^ 2 = star z * z := by rw [Complex.star_def, Complex.conj_mul']
  unfold fiberSU2Raw; simp_rw [hsq]
  have hexp (s : Fin 2) : star (∑ s', wignerSpinHalfMat b (W q) s s' * ψ (b, s', q)) *
        (∑ s'', wignerSpinHalfMat b (W q) s s'' * ψ (b, s'', q)) =
      ∑ s', ∑ s'', (star (ψ (b, s', q)) * ψ (b, s'', q)) * (star (U s s') * U s s'') := by
    rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun s' _ => ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun s'' _ => by rw [star_mul]; ring
  simp_rw [hexp]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s' _ => ?_; rw [Finset.sum_comm]
  have horth (s'' : Fin 2) : ∑ s : Fin 2, (star (ψ (b, s', q)) * ψ (b, s'', q)) * (star (U s s') * U s s'') =
      (star (ψ (b, s', q)) * ψ (b, s'', q)) * (if s' = s'' then 1 else 0) := by
    rw [← Finset.mul_sum]; congr 1
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using congr_fun (congr_fun hU s') s''
  simp_rw [horth]; rw [Finset.sum_eq_single s' (fun s'' _ hne => by simp [hne.symm]) (by simp)]; simp

private lemma continuous_su2_inv {W : (Fin 3 → ℝ) → SU2} (hWc : Continuous fun q => (W q).1.1) :
    Continuous fun q => ((W q)⁻¹).1.1 := by
  have hct (q : Fin 3 → ℝ) : ((W q)⁻¹).1.1 = (W q).1.1ᴴ := by
    have h1 : (W q).1.1ᴴ * (W q).1.1 = 1 := mul_eq_one_comm.mp (W q).2
    have h2 : (W q).1.1 * ((W q)⁻¹).1.1 = 1 := congr_arg (fun U : SU2 => U.1.1) (mul_inv_cancel (W q))
    calc ((W q)⁻¹).1.1 = ((W q).1.1ᴴ * (W q).1.1) * ((W q)⁻¹).1.1 := by rw [h1, Matrix.one_mul]
      _ = (W q).1.1ᴴ := by rw [Matrix.mul_assoc, h2, Matrix.mul_one]
  simp_rw [hct]
  exact continuous_pi fun i => continuous_pi fun j =>
    Complex.continuous_conj.comp ((continuous_apply i).comp ((continuous_apply j).comp hWc))

private lemma fiberSU2_comp_inv {m : ℝ} (hm : 0 < m) (W₁ W₂ : (Fin 3 → ℝ) → SU2)
    (h1c : Continuous fun q => (W₁ q).1.1) (h2c : Continuous fun q => (W₂ q).1.1)
    (hinv : ∀ q, W₁ q * W₂ q = 1) (ψ : Lp ℂ 2 (diracModeMeasure m)) :
    (fiberSU2Raw_memLp hm W₁ h1c ((fiberSU2Raw_memLp hm W₂ h2c ψ).toLp _)).toLp _ = ψ := Lp.ext <| by
  let g := (fiberSU2Raw_memLp hm W₂ h2c ψ).toLp _
  have hs (t : Fin 2) : ∀ᵐ x ∂(diracModeMeasure m), g (diracModeShift hm 1 t x) = fiberSU2Raw W₂ ψ (diracModeShift hm 1 t x) :=
    (measurePreserving_diracModeShift hm 1 t).quasiMeasurePreserving.ae (fiberSU2Raw_memLp hm W₂ h2c ψ).coeFn_toLp
  filter_upwards [(fiberSU2Raw_memLp hm W₁ h1c g).coeFn_toLp, ae_all_iff.mpr hs] with x h1 h2
  change ((fiberSU2Raw_memLp hm W₁ h1c g).toLp _) x = ψ x; rw [h1]; unfold fiberSU2Raw
  have h2' (s' : Fin 2) : g (x.1, s', x.2.2) = ∑ s'' : Fin 2, wignerSpinHalfMat x.1 (W₂ x.2.2) s' s'' * ψ (x.1, s'', x.2.2) := by
    have h := h2 (s' - x.2.1); rwa [show diracModeShift hm 1 (s' - x.2.1) x = (x.1, s', x.2.2) by simp [diracModeShift, boostSpatial_one]] at h
  simp_rw [h2', Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
  have hmul (s'' : Fin 2) : ∑ s' : Fin 2, wignerSpinHalfMat x.1 (W₁ x.2.2) x.2.1 s' * wignerSpinHalfMat x.1 (W₂ x.2.2) s' s'' * ψ (x.1, s'', x.2.2) =
      (if x.2.1 = s'' then 1 else 0) * ψ (x.1, s'', x.2.2) := by
    rw [← Finset.sum_mul]; congr 1
    have h1' : (wignerSpinHalfMat x.1 (W₁ x.2.2) * wignerSpinHalfMat x.1 (W₂ x.2.2)) x.2.1 s'' =
        (1 : Matrix (Fin 2) (Fin 2) ℂ) x.2.1 s'' := by
      rw [← wignerSpinHalfMat_mul, hinv, wignerSpinHalfMat_one]
    simpa only [Matrix.mul_apply, Matrix.one_apply] using h1'
  simp_rw [hmul]; rw [Finset.sum_eq_single x.2.1 (fun s'' _ hne => by simp [hne.symm]) (by simp)]; simp

private def fiberSU2Unitary {m : ℝ} (hm : 0 < m) (W : (Fin 3 → ℝ) → SU2)
    (hWc : Continuous fun q => (W q).1.1) :
    Lp ℂ 2 (diracModeMeasure m) ≃ₗᵢ[ℂ] Lp ℂ 2 (diracModeMeasure m) where
  toFun ψ := (fiberSU2Raw_memLp hm W hWc ψ).toLp _
  invFun ψ := (fiberSU2Raw_memLp hm (fun q => (W q)⁻¹) (continuous_su2_inv hWc) ψ).toLp _
  map_add' ψ₁ ψ₂ := Lp.ext <| by
    have hs (t : Fin 2) := (measurePreserving_diracModeShift hm 1 t).quasiMeasurePreserving.ae (Lp.coeFn_add ψ₁ ψ₂)
    filter_upwards [(fiberSU2Raw_memLp hm W hWc (ψ₁ + ψ₂)).coeFn_toLp,
      Lp.coeFn_add ((fiberSU2Raw_memLp hm W hWc ψ₁).toLp _) ((fiberSU2Raw_memLp hm W hWc ψ₂).toLp _),
      (fiberSU2Raw_memLp hm W hWc ψ₁).coeFn_toLp, (fiberSU2Raw_memLp hm W hWc ψ₂).coeFn_toLp, ae_all_iff.mpr hs] with x h12 ha h1 h2 hfa
    change ((fiberSU2Raw_memLp hm W hWc (ψ₁ + ψ₂)).toLp _) x = _
    rw [h12, ha, Pi.add_apply, h1, h2]; unfold fiberSU2Raw; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun s' _ => ?_
    have hpt : (ψ₁ + ψ₂) (x.1, s', x.2.2) = ψ₁ (x.1, s', x.2.2) + ψ₂ (x.1, s', x.2.2) := by
      have h := hfa (s' - x.2.1); rwa [show diracModeShift hm 1 (s' - x.2.1) x = (x.1, s', x.2.2) by simp [diracModeShift, boostSpatial_one]] at h
    rw [hpt, mul_add]
  map_smul' c ψ := Lp.ext <| by
    have hs (t : Fin 2) := (measurePreserving_diracModeShift hm 1 t).quasiMeasurePreserving.ae (Lp.coeFn_smul c ψ)
    filter_upwards [(fiberSU2Raw_memLp hm W hWc (c • ψ)).coeFn_toLp,
      Lp.coeFn_smul c ((fiberSU2Raw_memLp hm W hWc ψ).toLp _), (fiberSU2Raw_memLp hm W hWc ψ).coeFn_toLp, ae_all_iff.mpr hs] with x h1 hs' h2 hfc
    change ((fiberSU2Raw_memLp hm W hWc (c • ψ)).toLp _) x = _
    simp only [RingHom.id_apply]; rw [h1, hs', Pi.smul_apply, h2, smul_eq_mul]; unfold fiberSU2Raw; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s' _ => ?_
    have hpt : (c • ψ) (x.1, s', x.2.2) = c * ψ (x.1, s', x.2.2) := by
      have h := hfc (s' - x.2.1); rwa [show diracModeShift hm 1 (s' - x.2.1) x = (x.1, s', x.2.2) by simp [diracModeShift, boostSpatial_one]] at h
    rw [hpt]; ring
  left_inv ψ := fiberSU2_comp_inv hm _ _ (continuous_su2_inv hWc) hWc (fun q => inv_mul_cancel (W q)) ψ
  right_inv ψ := fiberSU2_comp_inv hm _ _ hWc (continuous_su2_inv hWc) (fun q => mul_inv_cancel (W q)) ψ
  norm_map' ψ := by
    change ‖(fiberSU2Raw_memLp hm W hWc ψ).toLp _‖ = ‖ψ‖
    have hsq := fiberSU2_norm_sq hm W hWc ψ; nlinarith [norm_nonneg ((fiberSU2Raw_memLp hm W hWc ψ).toLp _), norm_nonneg ψ]

lemma star_wignerSpinHalfMat_not (b : Bool) (U : SU2) (i j : Fin 2) :
    star (wignerSpinHalfMat (!b) U i j) = wignerSpinHalfMat b U i j := by
  cases b <;> simp [wignerSpinHalfMat]

/-- Unitary rapidity-adapted spinor gauge transformation `U_gauge` on `Lp ℂ 2 (diracModeMeasure m)`. -/
def diracRapidityGauge {m : ℝ} (hm : 0 < m) :
    Lp ℂ 2 (diracModeMeasure m) ≃ₗᵢ[ℂ] Lp ℂ 2 (diracModeMeasure m) :=
  fiberSU2Unitary hm (fun q => (rapidityGaugeRot hm q)⁻¹) (continuous_su2_inv (continuous_rapidityGaugeRot_val hm))

lemma diracRapidityGauge_coeFn {m : ℝ} (hm : 0 < m) (ψ : Lp ℂ 2 (diracModeMeasure m)) :
    (diracRapidityGauge hm ψ : DiracModeIdx → ℂ) =ᵐ[diracModeMeasure m]
      fun x => ∑ s' : Fin 2, wignerSpinHalfMat x.1 (rapidityGaugeRot hm x.2.2)⁻¹ x.2.1 s' * ψ (x.1, s', x.2.2) :=
  (fiberSU2Raw_memLp hm (fun q => (rapidityGaugeRot hm q)⁻¹) (continuous_su2_inv (continuous_rapidityGaugeRot_val hm)) ψ).coeFn_toLp

end
end SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D
