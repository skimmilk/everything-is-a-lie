/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.LatticeToContinuum.LatticeToContinuumHDCore
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletGreenBridge

/-!
# Lattice Cell Decomposition, Rotated-Square Change of Variables, and Elementary Green Bounds

Provides the geometric and discrete-to-continuum cell-sum primitives for `dirSquare θ a L`:

1. **Lattice Cells (`latCell`, `latCellUnion`):** exact correspondence between discrete Riemann sums
   `δ² ∑_{z ∈ Λ} F z` (and `δ⁴ ∑_{z, w ∈ Λ} F z w`) and Lebesgue integrals over disjoint `δ × δ`
   half-open cells.
2. **Rotated-Square Volume & Change of Variables (`volume_rotSquare`, `integral_dirSquare_eq_unitSquare`,
   `integral_dirSquare_prod_eq_unitSquare`, `volume_latCells_diff_rotSquare_le`):** exact `O(δ)`
   measure bounds on the symmetric difference between `latCellUnion δ (latticeSites δ Ω)` and `Ω`.
3. **Elementary Uniform Lattice Green Bounds (`freeLatticeGreen_le_diag`,
   `freeLatticeGreen_zero_le_rpow`, `latticeDirichletGreen_sum_le`)** and Riemann-sum convergence
   (`tendsto_latSum_continuous`).
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Classical
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-! ### 1. Disjoint `δ × δ` Lattice Cells and Exact Cell-Sum Identities -/

/-- Half-open `δ × δ` lattice cell `[δ z₁, δ(z₁ + 1)) × [δ z₂, δ(z₂ + 1))` associated to `z ∈ ℤ²`. -/
def latCell (δ : ℝ) (z : ℤ × ℤ) : Set (ℝ × ℝ) :=
  Set.Ico (δ * (z.1 : ℝ)) (δ * ((z.1 : ℝ) + 1)) ×ˢ Set.Ico (δ * (z.2 : ℝ)) (δ * ((z.2 : ℝ) + 1))

/-- Union of `δ × δ` cells over a finite set of lattice sites `Λ ⊆ ℤ²`. -/
def latCellUnion (δ : ℝ) (Λ : Finset (ℤ × ℤ)) : Set (ℝ × ℝ) :=
  ⋃ z ∈ Λ, latCell δ z

theorem measurableSet_latCell (δ : ℝ) (z : ℤ × ℤ) : MeasurableSet (latCell δ z) :=
  measurableSet_Ico.prod measurableSet_Ico

theorem measurableSet_latCellUnion (δ : ℝ) (Λ : Finset (ℤ × ℤ)) : MeasurableSet (latCellUnion δ Λ) :=
  Finset.measurableSet_biUnion Λ fun z _ => measurableSet_latCell δ z

theorem mem_latCell_iff_latticeFloor {δ : ℝ} (hδ : 0 < δ) {z : ℤ × ℤ} {x : ℝ × ℝ} :
    x ∈ latCell δ z ↔ latticeFloor δ x = z := by
  have h1 : ∀ (t : ℝ) (k : ℤ), t ∈ Set.Ico (δ * (k : ℝ)) (δ * ((k : ℝ) + 1)) ↔ ⌊t / δ⌋ = k := fun t k => by
    rw [Set.mem_Ico, Int.floor_eq_iff, le_div_iff₀ hδ, div_lt_iff₀ hδ, mul_comm _ δ, mul_comm _ δ]
  simp only [latCell, Set.mem_prod, latticeFloor, Prod.ext_iff, h1]

theorem mem_latCellUnion_iff {δ : ℝ} (hδ : 0 < δ) {Λ : Finset (ℤ × ℤ)} {x : ℝ × ℝ} :
    x ∈ latCellUnion δ Λ ↔ latticeFloor δ x ∈ Λ := by
  simp only [latCellUnion, Set.mem_iUnion, mem_latCell_iff_latticeFloor hδ]
  exact ⟨fun ⟨z, hz, heq⟩ => heq ▸ hz, fun h => ⟨latticeFloor δ x, h, rfl⟩⟩

theorem disjoint_latCell {δ : ℝ} (hδ : 0 < δ) {z₁ z₂ : ℤ × ℤ} (hne : z₁ ≠ z₂) :
    Disjoint (latCell δ z₁) (latCell δ z₂) :=
  Set.disjoint_left.mpr fun _ h1 h2 => hne (((mem_latCell_iff_latticeFloor hδ).mp h1).symm.trans
    ((mem_latCell_iff_latticeFloor hδ).mp h2))

theorem volume_latCell {δ : ℝ} (hδ : 0 < δ) (z : ℤ × ℤ) :
    volume (latCell δ z) = ENNReal.ofReal (δ ^ 2) := by
  unfold latCell
  rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ico, Real.volume_Ico,
    show δ * ((z.1 : ℝ) + 1) - δ * (z.1 : ℝ) = δ by ring,
    show δ * ((z.2 : ℝ) + 1) - δ * (z.2 : ℝ) = δ by ring, ← ENNReal.ofReal_mul hδ.le, sq]

theorem mul_sum_eq_setIntegral_latCell {δ : ℝ} (hδ : 0 < δ) (Λ : Finset (ℤ × ℤ)) (F : ℤ × ℤ → ℝ) :
    δ ^ 2 * ∑ z ∈ Λ, F z = ∫ x in latCellUnion δ Λ, F (latticeFloor δ x) := by
  have hint : ∀ z ∈ Λ, IntegrableOn (fun x => F (latticeFloor δ x)) (latCell δ z) volume := fun z _ => by
    have heq : Set.EqOn (fun x => F (latticeFloor δ x)) (fun _ => F z) (latCell δ z) := fun x hx =>
      congrArg F ((mem_latCell_iff_latticeFloor hδ).mp hx)
    exact (integrableOn_const (by rw [volume_latCell hδ z]; exact ENNReal.ofReal_ne_top)).congr_fun heq.symm
      (measurableSet_latCell δ z)
  have hdisj : Set.PairwiseDisjoint (Λ : Set (ℤ × ℤ)) (latCell δ) := fun _ _ _ _ hne => disjoint_latCell hδ hne
  rw [latCellUnion, integral_biUnion_finset Λ (fun z _ => measurableSet_latCell δ z) hdisj hint, Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  have heq : Set.EqOn (fun x => F (latticeFloor δ x)) (fun _ => F z) (latCell δ z) := fun x hx =>
    congrArg F ((mem_latCell_iff_latticeFloor hδ).mp hx)
  rw [setIntegral_congr_fun (measurableSet_latCell δ z) heq, setIntegral_const, Measure.real_def,
    volume_latCell hδ z, ENNReal.toReal_ofReal (sq_nonneg δ), smul_eq_mul]

theorem mul_sum_sum_eq_setIntegral_latCell_prod {δ : ℝ} (hδ : 0 < δ) (Λ : Finset (ℤ × ℤ))
    (F : ℤ × ℤ → ℤ × ℤ → ℝ) :
    δ ^ 4 * ∑ z ∈ Λ, ∑ w ∈ Λ, F z w =
      ∫ xy in latCellUnion δ Λ ×ˢ latCellUnion δ Λ, F (latticeFloor δ xy.1) (latticeFloor δ xy.2) := by
  have hmeas : Measurable (latticeFloor δ) :=
    (Int.measurable_floor.comp (measurable_fst.div_const _)).prodMk (Int.measurable_floor.comp (measurable_snd.div_const _))
  have hint_prod : IntegrableOn (fun xy : (ℝ × ℝ) × (ℝ × ℝ) => F (latticeFloor δ xy.1) (latticeFloor δ xy.2))
      (latCellUnion δ Λ ×ˢ latCellUnion δ Λ) volume := by
    have hfin : volume (latCellUnion δ Λ ×ˢ latCellUnion δ Λ) ≠ ⊤ := by
      have h1 : volume (latCellUnion δ Λ) ≠ ⊤ := by
        rw [latCellUnion, measure_biUnion_finset (fun _ _ _ _ hne => disjoint_latCell hδ hne)
          (fun z _ => measurableSet_latCell δ z)]
        exact (ENNReal.sum_lt_top.mpr fun z _ => by rw [volume_latCell hδ z]; exact ENNReal.ofReal_lt_top).ne
      rw [Measure.volume_eq_prod, Measure.prod_prod]
      exact ENNReal.mul_ne_top h1 h1
    by_cases hΛ : Λ.Nonempty
    · refine (integrableOn_const (C := (Λ ×ˢ Λ).sup' (hΛ.product hΛ) (fun p => |F p.1 p.2|)) hfin).mono'
        (((measurable_of_countable (Function.uncurry F)).comp ((hmeas.comp measurable_fst).prodMk (hmeas.comp measurable_snd))).aestronglyMeasurable)
        ((ae_restrict_mem ((measurableSet_latCellUnion δ Λ).prod (measurableSet_latCellUnion δ Λ))).mono fun xy hxy => ?_)
      rw [Real.norm_eq_abs]
      have hmem_p : (latticeFloor δ xy.1, latticeFloor δ xy.2) ∈ Λ ×ˢ Λ :=
        Finset.mem_product.mpr ⟨(mem_latCellUnion_iff hδ).mp hxy.1, (mem_latCellUnion_iff hδ).mp hxy.2⟩
      exact Finset.le_sup' (f := fun p : (ℤ × ℤ) × (ℤ × ℤ) => |F p.1 p.2|) hmem_p
    · rw [Finset.not_nonempty_iff_eq_empty.mp hΛ]
      simp [latCellUnion]
  unfold IntegrableOn at hint_prod
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hint_prod ⊢
  rw [integral_prod _ hint_prod]
  have hinner : ∀ x : ℝ × ℝ, ∫ y in latCellUnion δ Λ, F (latticeFloor δ x) (latticeFloor δ y) =
      δ ^ 2 * ∑ w ∈ Λ, F (latticeFloor δ x) w := fun x => (mul_sum_eq_setIntegral_latCell hδ Λ (F (latticeFloor δ x))).symm
  simp_rw [hinner, integral_const_mul, ← mul_sum_eq_setIntegral_latCell hδ Λ (fun z => ∑ w ∈ Λ, F z w)]
  ring

/-! ### 2. Rotated-Square Volume, Change of Variables, and Boundary-Strip Measure Bounds -/

theorem volume_openSquare {L : ℝ} (hL : 0 ≤ L) : volume (openSquare L) = ENNReal.ofReal (L ^ 2) := by
  have heq : openSquare L = Set.Ioo (0 : ℝ) L ×ˢ Set.Ioo (0 : ℝ) L := by
    ext u; simp [openSquare, and_assoc]
  rw [heq, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Ioo, sub_zero,
    ← ENNReal.ofReal_mul hL, sq]

theorem volume_rotSquare (θ : ℝ) (c : ℝ × ℝ) {L : ℝ} (hL : 0 ≤ L) :
    volume (rotSquare θ c L) = ENNReal.ofReal (L ^ 2) := by
  unfold rotSquare
  have hmp := measurePreserving_euclidIsom θ c
  have himg : euclidIsom θ c '' openSquare L = euclidIsomMeasurableEquiv θ c '' openSquare L := rfl
  have hmeas_open : MeasurableSet (openSquare L) := by
    rw [show openSquare L = Set.Ioo (0 : ℝ) L ×ˢ Set.Ioo (0 : ℝ) L by ext u; simp [openSquare, and_assoc]]
    exact isOpen_Ioo.measurableSet.prod isOpen_Ioo.measurableSet
  rw [himg, (euclidIsomMeasurableEquiv θ c).image_eq_preimage_symm]
  have hmp_symm : MeasurePreserving (euclidIsomMeasurableEquiv θ c).symm volume volume :=
    hmp.symm (euclidIsomMeasurableEquiv θ c)
  rw [hmp_symm.measure_preimage hmeas_open.nullMeasurableSet, volume_openSquare hL]

theorem volume_dirSquare (θ : ℝ) (a : ℝ × ℝ) {L : ℝ} (hL : 0 ≤ L) :
    volume (dirSquare θ a L) = ENNReal.ofReal (L ^ 2) := by
  rw [dirSquare_eq_rotSquare]; exact volume_rotSquare θ (dirSquareCorner θ a L) hL

/-- Exact change of variables `∫_{dirSquare θ a L} F x dx = L² ∫_{unitSquare} F (unitToDirSquare θ a L u) du`. -/
theorem integral_dirSquare_eq_unitSquare (θ : ℝ) (a : ℝ × ℝ) {L : ℝ} (hL : 0 < L) (F : ℝ × ℝ → ℝ) :
    ∫ x in dirSquare θ a L, F x = L ^ 2 * ∫ u in unitSquare, F (unitToDirSquare θ a L u) := by
  have hmp := measurePreserving_euclidIsom θ a
  rw [dirSquare, hmp.setIntegral_image_emb (euclidIsomMeasurableEquiv θ a).measurableEmbedding]
  have hcent : ∫ z in centeredOpenSquare L, F (euclidIsom θ a z) =
      ∫ z : ℝ × ℝ, (centeredOpenSquare L).indicator (fun z => F (euclidIsom θ a z)) z :=
    (integral_indicator (isOpen_centeredOpenSquare L).measurableSet).symm
  rw [hcent]
  let g : ℝ × ℝ → ℝ := (centeredOpenSquare L).indicator (fun z => F (euclidIsom θ a z))
  have hcomp : ∫ z : ℝ × ℝ, g z = L ^ 2 * ∫ u : ℝ × ℝ, g (L * (u.1 - 1 / 2), L * (u.2 - 1 / 2)) := by
    have hscale : ∫ z : ℝ × ℝ, g z = L ^ 2 * ∫ w : ℝ × ℝ, g (L * w.1, L * w.2) := by
      have hlin := Measure.integral_comp_smul (μ := (volume : Measure (ℝ × ℝ))) g L
      have hsmul : (fun w : ℝ × ℝ => g (L • w)) = fun w => g (L * w.1, L * w.2) := funext fun _ => rfl
      rw [hsmul, Module.finrank_prod, Module.finrank_self, show (1 + 1 : ℕ) = 2 by rfl,
        abs_of_pos (inv_pos.mpr (sq_pos_of_pos hL)), smul_eq_mul] at hlin
      calc ∫ z : ℝ × ℝ, g z = L ^ 2 * ((L ^ 2)⁻¹ * ∫ z : ℝ × ℝ, g z) := by field_simp [hL.ne']
        _ = L ^ 2 * ∫ w : ℝ × ℝ, g (L * w.1, L * w.2) := by rw [← hlin]
    rw [hscale]
    congr 1
    have htr := integral_add_right_eq_self (μ := (volume : Measure (ℝ × ℝ)))
      (f := fun u : ℝ × ℝ => g (L * u.1, L * u.2)) (-(1 / 2 : ℝ), -(1 / 2 : ℝ))
    rw [← htr]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp [sub_eq_add_neg]
  rw [hcomp]
  have hind : (fun u : ℝ × ℝ => g (L * (u.1 - 1 / 2), L * (u.2 - 1 / 2))) =
      unitOpenSquare.indicator (fun u => F (unitToDirSquare θ a L u)) := funext fun u => by
    dsimp only [g, unitToDirSquare]
    have hmem : (L * (u.1 - 1 / 2), L * (u.2 - 1 / 2)) ∈ centeredOpenSquare L ↔ u ∈ unitOpenSquare := by
      simp only [centeredOpenSquare, unitOpenSquare, Set.mem_prod, Set.mem_Ioo]
      constructor <;> rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ <;> exact ⟨⟨by nlinarith, by nlinarith⟩, ⟨by nlinarith, by nlinarith⟩⟩
    by_cases hu : u ∈ unitOpenSquare
    · rw [Set.indicator_of_mem (hmem.mpr hu), Set.indicator_of_mem hu]
    · rw [Set.indicator_of_notMem (mt hmem.mp hu), Set.indicator_of_notMem hu]
  rw [hind]
  change L ^ 2 * ∫ u : ℝ × ℝ, unitOpenSquare.indicator (fun u => F (unitToDirSquare θ a L u)) u = _
  rw [integral_indicator (show MeasurableSet unitOpenSquare from (isOpen_Ioo.prod isOpen_Ioo).measurableSet)]
  congr 1
  have hae : (unitOpenSquare : Set (ℝ × ℝ)) =ᵐ[volume] unitSquare := by
    refine Filter.EventuallyEq.symm (ae_eq_set.mpr ⟨?_, ?_⟩)
    · have hsub : unitOpenSquare ⊆ unitSquare := Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
      rw [measure_sdiff hsub (isOpen_Ioo.prod isOpen_Ioo).nullMeasurableSet
        (by rw [show unitOpenSquare = openSquare 1 by ext u; simp [unitOpenSquare, openSquare, and_assoc],
          volume_openSquare zero_le_one]; exact ENNReal.ofReal_ne_top),
        volume_unitSquare, show unitOpenSquare = openSquare 1 by ext u; simp [unitOpenSquare, openSquare, and_assoc],
        volume_openSquare zero_le_one]
      norm_num
    · have hsub : unitOpenSquare ⊆ unitSquare := Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self
      rw [Set.sdiff_eq_empty.mpr hsub, measure_empty]
  exact setIntegral_congr_set hae

/-- Product change of variables `∬_{Ω × Ω} F x y = L⁴ ∬_{U × U} F (Φ⁻¹ u) (Φ⁻¹ v)`. -/
theorem integral_dirSquare_prod_eq_unitSquare (θ : ℝ) (a : ℝ × ℝ) {L : ℝ} (hL : 0 < L)
    {F : (ℝ × ℝ) × (ℝ × ℝ) → ℝ}
    (hF : IntegrableOn F (dirSquare θ a L ×ˢ dirSquare θ a L) volume) :
    ∫ xy in dirSquare θ a L ×ˢ dirSquare θ a L, F xy =
      L ^ 4 * ∫ uv in unitSquare ×ˢ unitSquare, F (unitToDirSquare θ a L uv.1, unitToDirSquare θ a L uv.2) := by
  have hF_u : IntegrableOn (fun uv : (ℝ × ℝ) × (ℝ × ℝ) => F (unitToDirSquare θ a L uv.1, unitToDirSquare θ a L uv.2))
      (unitSquare ×ˢ unitSquare) volume := by
    let Φ : (ℝ × ℝ) ≃ᵐ (ℝ × ℝ) :=
      { toFun := unitToDirSquare θ a L
        invFun := dirSquareToUnit θ a L
        left_inv := dirSquareToUnit_unitToDirSquare θ a hL.ne'
        right_inv := unitToDirSquare_dirSquareToUnit θ a hL.ne'
        measurable_toFun := ((euclidIsomHomeomorph θ a).continuous.comp
          ((continuous_const.mul (continuous_fst.sub continuous_const)).prodMk
            (continuous_const.mul (continuous_snd.sub continuous_const)))).measurable
        measurable_invFun := by
          unfold dirSquareToUnit
          have h1 : Continuous (fun x : ℝ × ℝ => rot2D (-θ) (x.1 - a.1, x.2 - a.2)) :=
            (rot2DHomeomorph (-θ)).continuous.comp ((continuous_fst.sub continuous_const).prodMk (continuous_snd.sub continuous_const))
          exact (((continuous_fst.comp h1).div_const L).add continuous_const |>.prodMk
            (((continuous_snd.comp h1).div_const L).add continuous_const)).measurable }
    have hmap : Measure.map Φ (volume.restrict unitSquare) = ENNReal.ofReal (L ^ 2)⁻¹ • volume.restrict (dirSquare θ a L) := by
      refine Measure.ext fun s hs => ?_
      rw [Measure.map_apply Φ.measurable hs, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply hs,
        Measure.restrict_apply (Φ.measurable hs)]
      have h1 := integral_dirSquare_eq_unitSquare θ a hL (s.indicator (fun _ => (1 : ℝ)))
      rw [setIntegral_indicator hs, setIntegral_const, Measure.real_def, smul_eq_mul, mul_one] at h1
      have h2 : (fun u : ℝ × ℝ => s.indicator (fun _ => (1 : ℝ)) (unitToDirSquare θ a L u)) =
          (Φ ⁻¹' s).indicator (fun _ => (1 : ℝ)) := funext fun u => by
        change s.indicator (fun _ => (1 : ℝ)) (Φ u) = (Φ ⁻¹' s).indicator (fun _ => (1 : ℝ)) u
        by_cases hu : Φ u ∈ s <;> simp [hu]
      rw [h2, setIntegral_indicator (Φ.measurable hs), setIntegral_const, Measure.real_def, smul_eq_mul, mul_one] at h1
      have hfin1 : volume (s ∩ dirSquare θ a L) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (by rw [volume_dirSquare θ a hL.le]; exact ENNReal.ofReal_lt_top)).ne
      have hfin2 : volume (Φ ⁻¹' s ∩ unitSquare) ≠ ⊤ :=
        (lt_of_le_of_lt (measure_mono Set.inter_subset_right) (by rw [volume_unitSquare]; exact ENNReal.one_lt_top)).ne
      rw [Set.inter_comm (dirSquare θ a L) s, Set.inter_comm unitSquare (Φ ⁻¹' s)] at h1
      rw [← ENNReal.ofReal_toReal hfin2, ← ENNReal.ofReal_toReal hfin1, ← ENNReal.ofReal_mul (by positivity)]
      congr 1; rw [h1]; field_simp [hL.ne']
    have hmap2 : Measure.map (Prod.map Φ Φ) ((volume.restrict unitSquare).prod (volume.restrict unitSquare)) =
        (ENNReal.ofReal (L ^ 2)⁻¹ * ENNReal.ofReal (L ^ 2)⁻¹) •
          ((volume.restrict (dirSquare θ a L)).prod (volume.restrict (dirSquare θ a L))) := by
      rw [← Measure.map_prod_map _ _ Φ.measurable Φ.measurable, hmap,
        Measure.prod_smul_left, Measure.prod_smul_right, smul_smul]
    have hFi : Integrable F ((volume.restrict (dirSquare θ a L)).prod (volume.restrict (dirSquare θ a L))) := by
      rwa [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hFi_smul : Integrable F (Measure.map (Prod.map Φ Φ) ((volume.restrict unitSquare).prod (volume.restrict unitSquare))) := by
      rw [hmap2, ← ENNReal.ofReal_mul (by positivity)]
      exact hFi.smul_measure ENNReal.ofReal_ne_top
    have hcomp := (integrable_map_measure hFi_smul.aestronglyMeasurable (Φ.measurable.prodMap Φ.measurable).aemeasurable).mp hFi_smul
    rwa [Measure.prod_restrict, ← Measure.volume_eq_prod] at hcomp
  unfold IntegrableOn at hF hF_u
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict] at hF hF_u
  change ∫ xy, F xy ∂(volume.restrict (dirSquare θ a L ×ˢ dirSquare θ a L)) =
    L ^ 4 * ∫ uv, F (unitToDirSquare θ a L uv.1, unitToDirSquare θ a L uv.2) ∂(volume.restrict (unitSquare ×ˢ unitSquare))
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, ← Measure.prod_restrict,
    integral_prod _ hF, integral_prod _ hF_u]
  simp_rw [integral_dirSquare_eq_unitSquare θ a hL, integral_const_mul]
  ring

/-- `O(δ)` measure bounds on `S_δ \ Ω` and `Ω \ S_δ` for `Ω = rotSquare θ c L` and `0 < δ ≤ L / 4`. -/
theorem volume_latCells_diff_rotSquare_le (θ : ℝ) (c : ℝ × ℝ) {L δ : ℝ} (hL : 0 < L)
    (hδ : 0 < δ) (hδL : δ ≤ L / 4) :
    volume (latCellUnion δ (latticeSites δ (rotSquare θ c L)) \ rotSquare θ c L) ≤
        ENNReal.ofReal (8 * L * δ + 16 * δ ^ 2) ∧
      volume (rotSquare θ c L \ latCellUnion δ (latticeSites δ (rotSquare θ c L))) ≤
        ENNReal.ofReal (8 * L * δ) := by
  let Ω := rotSquare θ c L
  let S := latCellUnion δ (latticeSites δ Ω)
  have hΩb : Bornology.IsBounded Ω := isBounded_rotSquare θ c L
  have hdist : ∀ x : ℝ × ℝ,
      |((euclidIsomInv θ c x).1 - (euclidIsomInv θ c (latticeScale δ (latticeFloor δ x))).1)| ≤ 2 * δ ∧
      |((euclidIsomInv θ c x).2 - (euclidIsomInv θ c (latticeScale δ (latticeFloor δ x))).2)| ≤ 2 * δ := fun x => by
    have hnorm := euclidNorm2D_sub_latticeScale_floor_le hδ x
    have hsub : ((euclidIsomInv θ c x).1 - (euclidIsomInv θ c (latticeScale δ (latticeFloor δ x))).1,
        (euclidIsomInv θ c x).2 - (euclidIsomInv θ c (latticeScale δ (latticeFloor δ x))).2) =
        rot2D (-θ) (x.1 - (latticeScale δ (latticeFloor δ x)).1, x.2 - (latticeScale δ (latticeFloor δ x)).2) := by
      unfold euclidIsomInv rot2D; ext <;> dsimp only <;> ring
    have hsq : ((euclidIsomInv θ c x).1 - (euclidIsomInv θ c (latticeScale δ (latticeFloor δ x))).1) ^ 2 +
        ((euclidIsomInv θ c x).2 - (euclidIsomInv θ c (latticeScale δ (latticeFloor δ x))).2) ^ 2 ≤ 2 * δ ^ 2 := by
      have hr := rot2D_sq_norm (-θ) (x.1 - (latticeScale δ (latticeFloor δ x)).1, x.2 - (latticeScale δ (latticeFloor δ x)).2)
      rw [← hsub] at hr
      have hsq2 : (euclidNorm2D (x.1 - (latticeScale δ (latticeFloor δ x)).1,
          x.2 - (latticeScale δ (latticeFloor δ x)).2)) ^ 2 ≤ (Real.sqrt 2 * δ) ^ 2 :=
        pow_le_pow_left₀ (euclidNorm2D_nonneg _) hnorm 2
      rw [euclidNorm2D_sq, mul_pow, Real.sq_sqrt (by norm_num)] at hsq2
      linarith
    have hle1 : |((euclidIsomInv θ c x).1 - (euclidIsomInv θ c (latticeScale δ (latticeFloor δ x))).1)| ≤ 2 * δ := by
      rw [← Real.sqrt_sq_eq_abs, show (2 * δ) = Real.sqrt (4 * δ ^ 2) by
        rw [show 4 * δ ^ 2 = (2 * δ) ^ 2 by ring, Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (by nlinarith [hsq, sq_nonneg ((euclidIsomInv θ c x).2 -
        (euclidIsomInv θ c (latticeScale δ (latticeFloor δ x))).2), sq_nonneg δ])
    have hle2 : |((euclidIsomInv θ c x).2 - (euclidIsomInv θ c (latticeScale δ (latticeFloor δ x))).2)| ≤ 2 * δ := by
      rw [← Real.sqrt_sq_eq_abs, show (2 * δ) = Real.sqrt (4 * δ ^ 2) by
        rw [show 4 * δ ^ 2 = (2 * δ) ^ 2 by ring, Real.sqrt_sq (by positivity)]]
      exact Real.sqrt_le_sqrt (by nlinarith [hsq, sq_nonneg ((euclidIsomInv θ c x).1 -
        (euclidIsomInv θ c (latticeScale δ (latticeFloor δ x))).1), sq_nonneg δ])
    exact ⟨hle1, hle2⟩
  let Ωext := rotSquare θ (euclidIsom θ c (-2 * δ, -2 * δ)) (L + 4 * δ)
  let Ωint := rotSquare θ (euclidIsom θ c (2 * δ, 2 * δ)) (L - 4 * δ)
  have hinv_shift : ∀ (d : ℝ) (x : ℝ × ℝ),
      euclidIsomInv θ (euclidIsom θ c (d, d)) x = ((euclidIsomInv θ c x).1 - d, (euclidIsomInv θ c x).2 - d) := fun d x => by
    unfold euclidIsomInv euclidIsom
    have hsub : (x.1 - ((rot2D θ (d, d)).1 + c.1), x.2 - ((rot2D θ (d, d)).2 + c.2)) =
        ((x.1 - c.1) - (rot2D θ (d, d)).1, (x.2 - c.2) - (rot2D θ (d, d)).2) := by ext <;> ring
    rw [hsub]
    have hlin := (rot2DLinearMap (-θ)).map_sub (x.1 - c.1, x.2 - c.2) (rot2D θ (d, d))
    change rot2D (-θ) ((x.1 - c.1, x.2 - c.2) - rot2D θ (d, d)) = _
    rw [show rot2D (-θ) ((x.1 - c.1, x.2 - c.2) - rot2D θ (d, d)) =
      rot2D (-θ) (x.1 - c.1, x.2 - c.2) - rot2D (-θ) (rot2D θ (d, d)) from hlin, rot2D_neg_rot2D]
    rfl
  have hS_sub : S ⊆ Ωext := fun x hx => by
    have hfl := (mem_latticeSites hδ hΩb).mp ((mem_latCellUnion_iff hδ).mp hx)
    have hu := (mem_rotSquare_iff θ c L _).mp hfl
    obtain ⟨hd1, hd2⟩ := hdist x
    rw [abs_le] at hd1 hd2
    rw [mem_rotSquare_iff, hinv_shift]
    exact ⟨by linarith [hu.1], by linarith [hu.2.1], by linarith [hu.2.2.1], by linarith [hu.2.2.2]⟩
  have hΩ_sub_ext : Ω ⊆ Ωext := fun x hx => by
    have hu := (mem_rotSquare_iff θ c L x).mp hx
    rw [mem_rotSquare_iff, hinv_shift]
    exact ⟨by linarith [hu.1], by linarith [hu.2.1], by linarith [hu.2.2.1], by linarith [hu.2.2.2]⟩
  have hint_sub_S : Ωint ⊆ S := fun x hx => by
    rw [mem_rotSquare_iff, hinv_shift] at hx
    obtain ⟨hd1, hd2⟩ := hdist x
    rw [abs_le] at hd1 hd2
    rw [mem_latCellUnion_iff hδ, mem_latticeSites hδ hΩb, mem_rotSquare_iff]
    exact ⟨by linarith [hx.1], by linarith [hx.2.1], by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩
  have hint_sub_Ω : Ωint ⊆ Ω := fun x hx => by
    rw [mem_rotSquare_iff, hinv_shift] at hx
    rw [mem_rotSquare_iff]
    exact ⟨by linarith [hx.1], by linarith [hx.2.1], by linarith [hx.2.2.1], by linarith [hx.2.2.2]⟩
  constructor
  · calc volume (S \ Ω) ≤ volume (Ωext \ Ω) := measure_mono (Set.sdiff_subset_sdiff_left hS_sub)
      _ = volume Ωext - volume Ω := measure_sdiff hΩ_sub_ext (isOpen_rotSquare θ c L).nullMeasurableSet
            (by rw [volume_rotSquare θ c hL.le]; exact ENNReal.ofReal_ne_top)
      _ = ENNReal.ofReal ((L + 4 * δ) ^ 2) - ENNReal.ofReal (L ^ 2) := by
            rw [volume_rotSquare θ _ (by linarith), volume_rotSquare θ _ hL.le]
      _ = ENNReal.ofReal (8 * L * δ + 16 * δ ^ 2) := by
            rw [← ENNReal.ofReal_sub _ (sq_nonneg L)]; congr 1; ring
  · calc volume (Ω \ S) ≤ volume (Ω \ Ωint) := measure_mono (Set.sdiff_subset_sdiff_right hint_sub_S)
      _ = volume Ω - volume Ωint := measure_sdiff hint_sub_Ω (isOpen_rotSquare _ _ _).nullMeasurableSet
            (by rw [volume_rotSquare _ _ (by linarith)]; exact ENNReal.ofReal_ne_top)
      _ = ENNReal.ofReal (L ^ 2) - ENNReal.ofReal ((L - 4 * δ) ^ 2) := by
            rw [volume_rotSquare θ _ hL.le, volume_rotSquare _ _ (by linarith)]
      _ = ENNReal.ofReal (8 * L * δ - 16 * δ ^ 2) := by
            rw [← ENNReal.ofReal_sub _ (sq_nonneg _)]; congr 1; ring
      _ ≤ ENNReal.ofReal (8 * L * δ) := ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg δ])

/-! ### 3. Elementary Uniform Lattice Green Bounds and Riemann-Sum Convergence -/

theorem freeLatticeGreen_le_diag {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m) (z : ℤ × ℤ) :
    freeLatticeGreen δ m z ≤ freeLatticeGreen δ m (0 : ℤ × ℤ) := by
  rw [freeLatticeGreen_eq_integral_heat1D hδ hm z, freeLatticeGreen_eq_integral_heat1D hδ hm 0]
  refine setIntegral_mono_on (integrableOn_latticeHeatProd hδ hm z) (integrableOn_latticeHeatProd hδ hm 0)
    measurableSet_Ioi fun t ht => ?_
  have hle : ∀ n : ℤ, |latticeHeat1D δ t n| ≤ latticeHeat1D δ t 0 := fun n => by
    unfold latticeHeat1D
    rw [abs_mul, abs_of_pos (by positivity)]
    refine mul_le_mul_of_nonneg_left ((intervalIntegral.abs_integral_le_integral_abs (by linarith [Real.pi_pos])).trans
      (intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
        ((by fun_prop : Continuous _).abs.intervalIntegrable _ _) ((by fun_prop : Continuous _).intervalIntegrable _ _)
        fun k _ => by
          rw [abs_mul, abs_of_pos (Real.exp_pos _), Int.cast_zero, zero_mul, Real.cos_zero, one_mul]
          exact mul_le_of_le_one_left (Real.exp_pos _).le (Real.abs_cos_le_one _))) (by positivity)
  have h12 : latticeHeat1D δ t z.1 * latticeHeat1D δ t z.2 ≤ latticeHeat1D δ t 0 * latticeHeat1D δ t 0 :=
    (le_abs_self _).trans (by
      rw [abs_mul]
      exact mul_le_mul (hle z.1) (hle z.2) (abs_nonneg _) ((abs_nonneg _).trans (hle 0)))
  simp only [Prod.fst_zero, Prod.snd_zero]
  rw [mul_assoc, mul_assoc]
  exact mul_le_mul_of_nonneg_left h12 (Real.exp_pos _).le

theorem freeLatticeGreen_zero_le_rpow {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m) :
    freeLatticeGreen δ m (0 : ℤ × ℤ) ≤ freeGreenLogConst m * (1 + 8 * δ ^ (-(1 : ℝ) / 8)) :=
  (freeLatticeGreen_zero_le_log hδ hm).trans
    (mul_le_mul_of_nonneg_left (by linarith [max_zero_neg_log_le_rpow hδ]) (freeGreenLogConst_pos m).le)

/-- Uniform `L¹` row-sum bound for the discrete Dirichlet Green function:
`δ² ∑_{w ∈ Λ} G_{δ, Λ}(z, w) ≤ m⁻²`. -/
theorem latticeDirichletGreen_sum_le {δ m : ℝ} (hδ : 0 < δ) (hm : 0 < m)
    (Λ : Finset (ℤ × ℤ)) (z : ℤ × ℤ) :
    δ ^ 2 * ∑ w ∈ Λ, latticeDirichletGreen δ m Λ z w ≤ (m ^ 2)⁻¹ := by
  have hwalk_sum : ∀ n : ℕ, ∑ w ∈ Λ, walkCount Λ n z w ≤ (4 : ℝ) ^ n := fun n => by
    induction n generalizing z with
    | zero =>
      simp only [walkCount, pow_zero]
      by_cases hz : z ∈ Λ
      · rw [Finset.sum_eq_single z (fun w _ hw => by simp [Ne.symm hw]) (fun h => absurd hz h), if_pos ⟨hz, rfl⟩]
      · exact (Finset.sum_eq_zero fun w _ => if_neg fun h => hz h.1).le.trans zero_le_one
    | succ k ih =>
      by_cases hz : z ∈ Λ
      · have hrew : ∀ w ∈ Λ, walkCount Λ (k + 1) z w = ∑ e ∈ nnDirs, walkCount Λ k (z + e) w := fun w _ => by
          simp [walkCount, hz]
        rw [Finset.sum_congr rfl hrew, Finset.sum_comm]
        calc ∑ e ∈ nnDirs, ∑ w ∈ Λ, walkCount Λ k (z + e) w
            ≤ ∑ _e ∈ nnDirs, (4 : ℝ) ^ k := Finset.sum_le_sum fun e _ => ih (z + e)
          _ = (4 : ℝ) ^ (k + 1) := by rw [Finset.sum_const, card_nnDirs, nsmul_eq_mul, pow_succ']; norm_num
      · exact (Finset.sum_eq_zero fun w _ => by simp [walkCount, hz]).le.trans (by positivity)
  have h4pos : 0 < 4 + δ ^ 2 * m ^ 2 := by positivity
  have hratio : 4 * (4 + δ ^ 2 * m ^ 2)⁻¹ < 1 := by
    rw [← div_eq_mul_inv, div_lt_one h4pos]; linarith [mul_pos (sq_pos_of_pos hδ) (sq_pos_of_pos hm)]
  have htsum_geom : ∑' n : ℕ, (4 + δ ^ 2 * m ^ 2)⁻¹ ^ (n + 1) * (4 : ℝ) ^ n = (δ ^ 2 * m ^ 2)⁻¹ := by
    have hrew : (fun n : ℕ => (4 + δ ^ 2 * m ^ 2)⁻¹ ^ (n + 1) * (4 : ℝ) ^ n) =
        fun n => (4 + δ ^ 2 * m ^ 2)⁻¹ * (4 * (4 + δ ^ 2 * m ^ 2)⁻¹) ^ n := funext fun n => by
      rw [pow_succ', mul_pow]; ring
    rw [hrew, tsum_mul_left, tsum_geometric_of_lt_one (by positivity) hratio]
    have h1 : 1 - 4 * (4 + δ ^ 2 * m ^ 2)⁻¹ = (δ ^ 2 * m ^ 2) * (4 + δ ^ 2 * m ^ 2)⁻¹ := by
      field_simp [h4pos.ne']; ring
    rw [h1]; field_simp [h4pos.ne', hδ.ne', hm.ne']
  have hsum_ge : Summable (fun n : ℕ => (4 + δ ^ 2 * m ^ 2)⁻¹ ^ (n + 1) * (4 : ℝ) ^ n) := by
    have hrew : (fun n : ℕ => (4 + δ ^ 2 * m ^ 2)⁻¹ ^ (n + 1) * (4 : ℝ) ^ n) =
        fun n => (4 + δ ^ 2 * m ^ 2)⁻¹ * (4 * (4 + δ ^ 2 * m ^ 2)⁻¹) ^ n := funext fun n => by
      rw [pow_succ', mul_pow]; ring
    rw [hrew]; exact (summable_geometric_of_lt_one (by positivity) hratio).mul_left _
  have hsum_le : ∑ w ∈ Λ, latticeDirichletGreen δ m Λ z w ≤ (δ ^ 2 * m ^ 2)⁻¹ := by
    unfold latticeDirichletGreen
    rw [← Summable.tsum_finsetSum (fun w _ => summable_walkCount_term hδ hm Λ z w), ← htsum_geom]
    refine Summable.tsum_le_tsum (fun n => ?_)
      (summable_sum fun w _ => summable_walkCount_term hδ hm Λ z w) hsum_ge
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (hwalk_sum n) (by positivity)
  calc δ ^ 2 * ∑ w ∈ Λ, latticeDirichletGreen δ m Λ z w
      ≤ δ ^ 2 * (δ ^ 2 * m ^ 2)⁻¹ := mul_le_mul_of_nonneg_left hsum_le (sq_nonneg δ)
    _ = (m ^ 2)⁻¹ := by field_simp [hδ.ne', hm.ne']

/-- Discrete Riemann-sum convergence for any continuous `g : ℝ × ℝ → ℝ` on `Ω = rotSquare θ c L`. -/
theorem tendsto_latSum_continuous (θ : ℝ) (c : ℝ × ℝ) {L : ℝ} (hL : 0 < L)
    {g : ℝ × ℝ → ℝ} (hg : Continuous g)
    {δ : ℕ → ℝ} (hδ_pos : ∀ r, 0 < δ r) (hδ0 : Tendsto δ atTop (nhds 0)) :
    Tendsto (fun r => (δ r) ^ 2 * ∑ z ∈ latticeSites (δ r) (rotSquare θ c L), g (latticeScale (δ r) z))
      atTop (nhds (∫ x in rotSquare θ c L, g x)) := by
  let Ω := rotSquare θ c L
  have hΩb : Bornology.IsBounded Ω := isBounded_rotSquare θ c L
  obtain ⟨R, hR⟩ := hΩb.subset_closedBall (0 : ℝ × ℝ)
  have hcomp : IsCompact (Metric.closedBall (0 : ℝ × ℝ) (R + 4)) := isCompact_closedBall _ _
  obtain ⟨M, hM⟩ := hcomp.exists_bound_of_continuousOn hg.continuousOn
  set M0 : ℝ := max M 0
  have hM0_nn : 0 ≤ M0 := le_max_right _ _
  have hΩ_int : IntegrableOn g Ω volume :=
    hg.continuousOn.integrableOn_compact (isCompact_closedBall (0 : ℝ × ℝ) (R + 4)) |>.mono_set
      (hR.trans (Metric.closedBall_subset_closedBall (by linarith)))
  have hfl_conv : Tendsto (fun r => ∫ x in Ω, g (latticeScale (δ r) (latticeFloor (δ r) x)))
      atTop (nhds (∫ x in Ω, g x)) := by
    have hΩfin : volume Ω ≠ ⊤ := by rw [volume_rotSquare θ c hL.le]; exact ENNReal.ofReal_ne_top
    have hev_small : ∀ᶠ r in atTop, δ r ≤ 1 := hδ0.eventually (ge_mem_nhds zero_lt_one)
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M0)
      (Eventually.of_forall fun r => (hg.measurable.comp ((measurable_of_countable (latticeScale (δ r))).comp
        ((Int.measurable_floor.comp (measurable_fst.div_const _)).prodMk
          (Int.measurable_floor.comp (measurable_snd.div_const _))))).aestronglyMeasurable)
      (hev_small.mono fun r hr => (ae_restrict_mem (isOpen_rotSquare θ c L).measurableSet).mono fun x hx => ?_)
      (integrableOn_const hΩfin) (Eventually.of_forall fun x => hg.continuousAt.tendsto.comp (tendsto_latticeScale_floor hδ_pos hδ0 x))
    have hball : latticeScale (δ r) (latticeFloor (δ r) x) ∈ Metric.closedBall (0 : ℝ × ℝ) (R + 4) := by
      have hxR : dist x (0 : ℝ × ℝ) ≤ R := Metric.mem_closedBall.mp (hR hx)
      have hdist_fl : dist (latticeScale (δ r) (latticeFloor (δ r) x)) x ≤ 2 := by
        have h1 := euclidNorm2D_sub_latticeScale_floor_le (hδ_pos r) x
        have hsq2 : Real.sqrt 2 * δ r ≤ 2 := by
          have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
          nlinarith [hδ_pos r]
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
        have he1 : |(latticeScale (δ r) (latticeFloor (δ r) x)).1 - x.1| ≤ euclidNorm2D
            (x.1 - (latticeScale (δ r) (latticeFloor (δ r) x)).1, x.2 - (latticeScale (δ r) (latticeFloor (δ r) x)).2) := by
          rw [abs_sub_comm, ← Real.sqrt_sq_eq_abs]; unfold euclidNorm2D
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (x.2 - (latticeScale (δ r) (latticeFloor (δ r) x)).2)])
        have he2 : |(latticeScale (δ r) (latticeFloor (δ r) x)).2 - x.2| ≤ euclidNorm2D
            (x.1 - (latticeScale (δ r) (latticeFloor (δ r) x)).1, x.2 - (latticeScale (δ r) (latticeFloor (δ r) x)).2) := by
          rw [abs_sub_comm, ← Real.sqrt_sq_eq_abs]; unfold euclidNorm2D
          exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (x.1 - (latticeScale (δ r) (latticeFloor (δ r) x)).1)])
        exact max_le (he1.trans (h1.trans hsq2)) (he2.trans (h1.trans hsq2))
      exact Metric.mem_closedBall.mpr ((dist_triangle _ x _).trans (by linarith))
    exact (hM _ hball).trans (le_max_left _ _)
  have hdiff_zero : Tendsto (fun r => (δ r) ^ 2 * ∑ z ∈ latticeSites (δ r) Ω, g (latticeScale (δ r) z) -
      ∫ x in Ω, g (latticeScale (δ r) (latticeFloor (δ r) x))) atTop (nhds 0) := by
    have hev : ∀ᶠ r in atTop, |(δ r) ^ 2 * ∑ z ∈ latticeSites (δ r) Ω, g (latticeScale (δ r) z) -
        ∫ x in Ω, g (latticeScale (δ r) (latticeFloor (δ r) x))| ≤
        M0 * (16 * L * δ r + 16 * (δ r) ^ 2) := by
      filter_upwards [hδ0.eventually (ge_mem_nhds (show 0 < min (L / 4) 1 by positivity))] with r hr
      have hrL : δ r ≤ L / 4 := hr.trans (min_le_left _ _)
      have hr1 : δ r ≤ 1 := hr.trans (min_le_right _ _)
      let S := latCellUnion (δ r) (latticeSites (δ r) Ω)
      let f_r : ℝ × ℝ → ℝ := fun x => g (latticeScale (δ r) (latticeFloor (δ r) x))
      rw [mul_sum_eq_setIntegral_latCell (hδ_pos r) (latticeSites (δ r) Ω) (fun z => g (latticeScale (δ r) z))]
      have hmeas_fr : Measurable f_r :=
        hg.measurable.comp ((measurable_of_countable (latticeScale (δ r))).comp
          ((Int.measurable_floor.comp (measurable_fst.div_const _)).prodMk
            (Int.measurable_floor.comp (measurable_snd.div_const _))))
      have hbd_SU : ∀ x ∈ S ∪ Ω, |f_r x| ≤ M0 := fun x hx => by
        have hball : latticeScale (δ r) (latticeFloor (δ r) x) ∈ Metric.closedBall (0 : ℝ × ℝ) (R + 4) := by
          rcases hx with hS | hΩ
          · exact Metric.closedBall_subset_closedBall (by linarith) (hR ((mem_latticeSites (hδ_pos r) hΩb).mp ((mem_latCellUnion_iff (hδ_pos r)).mp hS)))
          · have hxR : dist x (0 : ℝ × ℝ) ≤ R := Metric.mem_closedBall.mp (hR hΩ)
            have h1 := euclidNorm2D_sub_latticeScale_floor_le (hδ_pos r) x
            have hsq2 : Real.sqrt 2 * δ r ≤ 2 := by
              have hs2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
              nlinarith [hδ_pos r]
            have hdist_fl : dist (latticeScale (δ r) (latticeFloor (δ r) x)) x ≤ 2 := by
              rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
              refine max_le ?_ ?_
              · rw [abs_sub_comm, ← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt (by linarith [sq_nonneg (x.2 - (latticeScale (δ r) (latticeFloor (δ r) x)).2)])).trans (h1.trans hsq2)
              · rw [abs_sub_comm, ← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt (by linarith [sq_nonneg (x.1 - (latticeScale (δ r) (latticeFloor (δ r) x)).1)])).trans (h1.trans hsq2)
            exact Metric.mem_closedBall.mpr ((dist_triangle _ x _).trans (by linarith))
        exact (by simpa [Real.norm_eq_abs] using hM _ hball : |f_r x| ≤ M).trans (le_max_left M 0)
      have hvol := volume_latCells_diff_rotSquare_le θ c hL (hδ_pos r) hrL
      have hfin_S : volume S ≠ ⊤ := by
        rw [show S = (S ∩ Ω) ∪ (S \ Ω) by ext x; by_cases h : x ∈ Ω <;> simp]
        exact (lt_of_le_of_lt (measure_union_le _ _) (ENNReal.add_lt_top.mpr
          ⟨lt_of_le_of_lt (measure_mono Set.inter_subset_right) (by rw [volume_rotSquare θ c hL.le]; exact ENNReal.ofReal_lt_top),
           lt_of_le_of_lt hvol.1 ENNReal.ofReal_lt_top⟩)).ne
      have hfin_Ω : volume Ω ≠ ⊤ := by rw [volume_rotSquare θ c hL.le]; exact ENNReal.ofReal_ne_top
      have hint_S : IntegrableOn f_r S volume :=
        (integrableOn_const (C := M0) hfin_S).mono' hmeas_fr.aestronglyMeasurable
          ((ae_restrict_mem (measurableSet_latCellUnion _ _)).mono fun x hx => by
            rw [Real.norm_eq_abs]; exact hbd_SU x (Or.inl hx))
      have hint_Ω : IntegrableOn f_r Ω volume :=
        (integrableOn_const (C := M0) hfin_Ω).mono' hmeas_fr.aestronglyMeasurable
          ((ae_restrict_mem (isOpen_rotSquare θ c L).measurableSet).mono fun x hx => by
            rw [Real.norm_eq_abs]; exact hbd_SU x (Or.inr hx))
      have hsplitS : ∫ x in S, f_r x = (∫ x in S ∩ Ω, f_r x) + ∫ x in S \ Ω, f_r x := by
        rw [← setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2)
          ((measurableSet_latCellUnion _ _).diff (isOpen_rotSquare θ c L).measurableSet)
          (hint_S.mono_set Set.inter_subset_left) (hint_S.mono_set Set.sdiff_subset), Set.inter_union_sdiff]
      have hsplitΩ : ∫ x in Ω, f_r x = (∫ x in S ∩ Ω, f_r x) + ∫ x in Ω \ S, f_r x := by
        rw [← setIntegral_union (Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.1)
          ((isOpen_rotSquare θ c L).measurableSet.diff (measurableSet_latCellUnion _ _))
          (hint_Ω.mono_set Set.inter_subset_right) (hint_Ω.mono_set Set.sdiff_subset),
          Set.inter_comm S Ω, Set.inter_union_sdiff]
      rw [hsplitS, hsplitΩ, add_sub_add_left_eq_sub]
      have hb1 : |∫ x in S \ Ω, f_r x| ≤ M0 * (8 * L * δ r + 16 * (δ r) ^ 2) := by
        calc |∫ x in S \ Ω, f_r x|
            ≤ ∫ x in S \ Ω, |f_r x| := abs_integral_le_integral_abs
          _ ≤ ∫ _x in S \ Ω, M0 := setIntegral_mono_on (hint_S.mono_set Set.sdiff_subset).abs
              (integrableOn_const (lt_of_le_of_lt hvol.1 ENNReal.ofReal_lt_top).ne)
              ((measurableSet_latCellUnion _ _).diff (isOpen_rotSquare θ c L).measurableSet)
              fun x hx => hbd_SU x (Or.inl hx.1)
          _ = M0 * (volume (S \ Ω)).toReal := by rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
          _ ≤ M0 * (8 * L * δ r + 16 * (δ r) ^ 2) := mul_le_mul_of_nonneg_left
              ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol.1).trans_eq
                (ENNReal.toReal_ofReal (by positivity [hδ_pos r]))) hM0_nn
      have hb2 : |∫ x in Ω \ S, f_r x| ≤ M0 * (8 * L * δ r) := by
        calc |∫ x in Ω \ S, f_r x|
            ≤ ∫ x in Ω \ S, |f_r x| := abs_integral_le_integral_abs
          _ ≤ ∫ _x in Ω \ S, M0 := setIntegral_mono_on (hint_Ω.mono_set Set.sdiff_subset).abs
              (integrableOn_const (lt_of_le_of_lt hvol.2 ENNReal.ofReal_lt_top).ne)
              ((isOpen_rotSquare θ c L).measurableSet.diff (measurableSet_latCellUnion _ _))
              fun x hx => hbd_SU x (Or.inr hx.1)
          _ = M0 * (volume (Ω \ S)).toReal := by rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_comm]
          _ ≤ M0 * (8 * L * δ r) := mul_le_mul_of_nonneg_left
              ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hvol.2).trans_eq
                (ENNReal.toReal_ofReal (by positivity [hδ_pos r]))) hM0_nn
      exact (abs_sub _ _).trans (by linarith)
    refine squeeze_zero_norm' hev ?_
    have hlim : Tendsto (fun r => M0 * (16 * L * δ r + 16 * (δ r) ^ 2)) atTop (nhds 0) := by
      simpa using ((hδ0.const_mul (16 * L)).add ((hδ0.pow 2).const_mul 16)).const_mul M0
    exact hlim
  simpa using hdiff_zero.add hfl_conv

end

end SymmetryPhysics.QFT2D.Phi42D
