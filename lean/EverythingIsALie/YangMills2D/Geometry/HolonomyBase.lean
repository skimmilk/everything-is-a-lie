/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Geometry.SU2MigdalWitten

/-!
# Base Definitions, Heat-Kernel Calculus, and Gauge Invariance for Continuum 2D `SU(2)` Yang–Mills

Provides the foundational definitions and measure-theoretic lemmas for the Driver–Gross–King–
Sengupta–Lévy continuum 2D `SU(2)` Yang–Mills holonomy measure on finite oriented edge/face graphs:

1. **Heat-kernel class-function calculus:** conjugation and inversion invariance of `heatKernel`,
   exact shifted character integral `∫ K_A(V) χ_j(U V) dμ(V) = exp(-A C₂(j/2)) χ_j(U)`, single-loop
   character moments `∫ K_A(U) χ_j(U) dμ(U) = (j + 1) exp(-A C₂(j/2))`, Haar normalization
   `∫ K_A(U X) dμ(X) = 1`, and chord convolution
   `∫ K_{A₁}(U X⁻¹) K_{A₂}(X V) dμ(X) = K_{A₁ + A₂}(U V)`.
2. **Product Haar measure invariance and coordinate marginalization** on `Fin E → CompactSU 2`.
3. **Continuum holonomy measure on `PlanarGraphYM` and exact gauge invariance:** unnormalized
   density `ym2DDensity`, expectation functional `ym2DIntegral`, closed-loop conjugation law under
   vertex gauge transformations `gaugeAct`, and exact invariance
   `ym2DIntegral Γ (fun g => Φ (gaugeAct Γ h g)) = ym2DIntegral Γ Φ`.
-/

namespace EverythingIsALie.YangMills2D.HolonomyMeasure
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SU2Temporal
open EverythingIsALie.LatticeGauge.LatticeSU2CharacterExpansion
open EverythingIsALie.YangMills2D.SU2 MeasureTheory
noncomputable section

/-! ### 1. Heat-Kernel Class-Function Identities and Character Moments -/

lemma heatKernel_conj (t : ℝ) (U V : CompactSU 2) :
    heatKernel t (V * U * V⁻¹) = heatKernel t U := by
  unfold heatKernel; simp_rw [su2CharOnGroup_conj]

lemma heatKernel_inv (t : ℝ) (U : CompactSU 2) :
    heatKernel t U⁻¹ = heatKernel t U := by
  unfold heatKernel; simp_rw [su2CharOnGroup_inv]

lemma heatKernel_mul_comm (t : ℝ) (U V : CompactSU 2) :
    heatKernel t (U * V) = heatKernel t (V * U) := by
  have h := heatKernel_conj t (U * V) U⁻¹
  rw [show U⁻¹ * (U * V) * U⁻¹⁻¹ = V * U by group] at h; exact h.symm

/-- **Shifted heat-kernel character integral on `CompactSU 2`:**
`∫_{SU(2)} K_A(V) χ_j(U V) dμ(V) = exp(-A C₂(j/2)) χ_j(U)` for all `A > 0`, `j : ℕ`, `U ∈ SU(2)`. -/
theorem integral_heatKernel_mul_char_shift {A : ℝ} (hA : 0 < A) (j : ℕ) (U : CompactSU 2) :
    ∫ V, heatKernel A V * su2CharOnGroup j (U * V) ∂su2HaarMeasure =
      Real.exp (-A * su2Casimir j) * su2CharOnGroup j U := by
  let G : ℕ → CompactSU 2 → ℝ := fun n V =>
    ((n : ℝ) + 1) * Real.exp (-A * su2Casimir n) * su2CharOnGroup n V * su2CharOnGroup j (U * V)
  have hG_int : ∀ n, Integrable (G n) su2HaarMeasure := fun n =>
    ((continuous_const.mul (continuous_su2CharOnGroup n)).mul
      ((continuous_su2CharOnGroup j).comp (continuous_const.mul continuous_id))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hhi := hasSum_integral_of_summable_integral_norm hG_int <|
    Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) (fun n => by
      calc ∫ V, ‖G n V‖ ∂su2HaarMeasure
          ≤ ∫ _V, ((j : ℝ) + 1) * (((n : ℝ) + 1) ^ 2 * Real.exp (-A * su2Casimir n)) ∂su2HaarMeasure :=
            integral_mono (hG_int n).norm (integrable_const _) fun V => by
              simp only [G, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1),
                abs_of_pos (Real.exp_pos _)]
              have hch : |su2CharOnGroup n V| * |su2CharOnGroup j (U * V)| ≤ ((n : ℝ) + 1) * ((j : ℝ) + 1) :=
                mul_le_mul (abs_su2CharOnGroup_le n V) (abs_su2CharOnGroup_le j (U * V))
                  (abs_nonneg _) (by positivity)
              calc ((n : ℝ) + 1) * Real.exp (-A * su2Casimir n) * |su2CharOnGroup n V| * |su2CharOnGroup j (U * V)|
                  = (((n : ℝ) + 1) * Real.exp (-A * su2Casimir n)) *
                      (|su2CharOnGroup n V| * |su2CharOnGroup j (U * V)|) := by ring
                _ ≤ (((n : ℝ) + 1) * Real.exp (-A * su2Casimir n)) * (((n : ℝ) + 1) * ((j : ℝ) + 1)) :=
                    mul_le_mul_of_nonneg_left hch (by positivity)
                _ = ((j : ℝ) + 1) * (((n : ℝ) + 1) ^ 2 * Real.exp (-A * su2Casimir n)) := by ring
        _ = ((j : ℝ) + 1) * (((n : ℝ) + 1) ^ 2 * Real.exp (-A * su2Casimir n)) := by simp)
      ((summable_sq_weight_heatKernel hA).mul_left ((j : ℝ) + 1))
  rw [show (∫ V, ∑' n, G n V ∂su2HaarMeasure) = ∫ V, heatKernel A V * su2CharOnGroup j (U * V) ∂su2HaarMeasure from
    integral_congr_ae (Filter.Eventually.of_forall fun V => ((hasSum_heatKernel hA V).mul_right _).tsum_eq)] at hhi
  have heval : ∀ n : ℕ, (if n = j then Real.exp (-A * su2Casimir j) * su2CharOnGroup j U else 0) =
      ∫ V, G n V ∂su2HaarMeasure := fun n => by
    symm
    have hrew : G n = fun V => (((n : ℝ) + 1) * Real.exp (-A * su2Casimir n)) *
        (su2CharOnGroup j (U * V) * su2CharOnGroup n (V⁻¹ * 1)) := funext fun V => by
      simp only [G, mul_one, su2CharOnGroup_inv]; ring
    rw [hrew, integral_const_mul, integral_su2CharOnGroup_conv j n U 1]
    by_cases hnj : n = j
    · subst hnj; have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      simp only [ite_true, mul_one]; field_simp [hn]
    · simp [hnj, Ne.symm hnj]
  exact (hhi.congr_fun heval).unique (hasSum_ite_eq j _)

/-- **Exact continuum single-loop Wilson expectation on `ℝ²`:**
`∫_{SU(2)} K_A(U) χ_j(U) dμ(U) = (j + 1) exp(-A C₂(j/2))` for every `A > 0` and `j : ℕ`. -/
theorem integral_heatKernel_mul_char {A : ℝ} (hA : 0 < A) (j : ℕ) :
    ∫ U, heatKernel A U * su2CharOnGroup j U ∂su2HaarMeasure =
      ((j : ℝ) + 1) * Real.exp (-A * su2Casimir j) := by
  have h := integral_heatKernel_mul_char_shift hA j 1
  simp only [one_mul, su2CharOnGroup_one_unit] at h; rw [h, mul_comm]

/-- Exact Haar normalization `∫_{SU(2)} K_A(U) dμ(U) = 1` for every `A > 0`. -/
theorem integral_heatKernel {A : ℝ} (hA : 0 < A) :
    ∫ U, heatKernel A U ∂su2HaarMeasure = 1 := by
  simpa [su2CharOnGroup_zero, su2Casimir] using integral_heatKernel_mul_char hA 0

theorem integral_heatKernel_mul_left {A : ℝ} (hA : 0 < A) (U : CompactSU 2) :
    ∫ X, heatKernel A (U * X) ∂su2HaarMeasure = 1 := by
  rw [integral_mul_left_eq_self (μ := su2HaarMeasure) (heatKernel A) U, integral_heatKernel hA]

theorem integral_heatKernel_mul_inv {A : ℝ} (hA : 0 < A) (U : CompactSU 2) :
    ∫ X, heatKernel A (U * X⁻¹) ∂su2HaarMeasure = 1 := by
  rw [integral_su2_inv (fun X => heatKernel A (U * X))
    ((continuous_heatKernel hA).comp (continuous_const.mul continuous_id)),
    integral_heatKernel_mul_left hA U]

/-- **Exact chord-gluing convolution identity for the 2D `SU(2)` heat kernel:**
`∫_{SU(2)} K_{A₁}(U X⁻¹) K_{A₂}(X V) dμ(X) = K_{A₁ + A₂}(U V)` for all `A₁, A₂ > 0`. -/
theorem integral_heatKernel_chord {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (U V : CompactSU 2) :
    ∫ X, heatKernel A₁ (U * X⁻¹) * heatKernel A₂ (X * V) ∂su2HaarMeasure =
      heatKernel (A₁ + A₂) (U * V) := by
  rw [← integral_mul_right_eq_self (μ := su2HaarMeasure)
      (fun X => heatKernel A₁ (U * X⁻¹) * heatKernel A₂ (X * V)) V⁻¹]
  have hrew : (fun X : CompactSU 2 => heatKernel A₁ (U * (X * V⁻¹)⁻¹) * heatKernel A₂ (X * V⁻¹ * V)) =
      fun X => heatKernel A₁ ((U * V) * X⁻¹) * heatKernel A₂ X := funext fun X => by
    rw [show U * (X * V⁻¹)⁻¹ = (U * V) * X⁻¹ by group, show X * V⁻¹ * V = X by group]
  rw [hrew, su2Conv_heatKernel hA₁ hA₂ (U * V)]

/-! ### 2. Product Haar Measure Invariance and Coordinate Marginalization -/

lemma measurePreserving_pi_mul_lr {n : ℕ} (L R : Fin n → CompactSU 2) :
    MeasurePreserving (fun g : Fin n → CompactSU 2 => fun e => L e * g e * R e)
      (Measure.pi fun _ => su2HaarMeasure) (Measure.pi fun _ => su2HaarMeasure) := by
  let f : (Fin n → CompactSU 2) → (Fin n → CompactSU 2) := fun g e => L e * g e * R e
  have hf_cont : Continuous f :=
    continuous_pi fun e => (continuous_const.mul (continuous_apply e)).mul continuous_const
  refine ⟨hf_cont.measurable, ?_⟩
  symm; refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply hf_cont.measurable (MeasurableSet.univ_pi hs)]
  have hpre : f ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun e => (fun x : CompactSU 2 => L e * x * R e) ⁻¹' s e) := by
    ext g; simp [f]
  rw [hpre, Measure.pi_pi]
  refine Finset.prod_congr rfl fun e _ => ?_
  have hcoord : MeasurePreserving (fun x : CompactSU 2 => L e * x * R e) su2HaarMeasure su2HaarMeasure :=
    (MeasureTheory.measurePreserving_mul_right su2HaarMeasure (R e)).comp
      (MeasureTheory.measurePreserving_mul_left su2HaarMeasure (L e))
  exact hcoord.measure_preimage (hs e).nullMeasurableSet

lemma integral_pi_mul_lr {n : ℕ} (L R : Fin n → CompactSU 2) (Φ : (Fin n → CompactSU 2) → ℝ) :
    ∫ g : Fin n → CompactSU 2, Φ (fun e => L e * g e * R e) ∂(Measure.pi fun _ => su2HaarMeasure) =
      ∫ g : Fin n → CompactSU 2, Φ g ∂(Measure.pi fun _ => su2HaarMeasure) := by
  let eEquiv : (Fin n → CompactSU 2) ≃ᵐ (Fin n → CompactSU 2) :=
    { toFun := fun g e => L e * g e * R e
      invFun := fun g e => (L e)⁻¹ * g e * (R e)⁻¹
      left_inv := fun g => funext fun e => by group
      right_inv := fun g => funext fun e => by group
      measurable_toFun := (continuous_pi fun e => (continuous_const.mul (continuous_apply e)).mul continuous_const).measurable
      measurable_invFun := (continuous_pi fun e => (continuous_const.mul (continuous_apply e)).mul continuous_const).measurable }
  have hmp : MeasurePreserving eEquiv (Measure.pi fun _ => su2HaarMeasure)
      (Measure.pi fun _ => su2HaarMeasure) := measurePreserving_pi_mul_lr L R
  exact hmp.integral_comp' Φ

/-- Append a single link variable `X` at the final edge index `Fin.last n`. -/
def snocSU2 {n : ℕ} (g : Fin n → CompactSU 2) (X : CompactSU 2) : Fin (n + 1) → CompactSU 2 :=
  Fin.snoc (α := fun _ => CompactSU 2) g X

@[simp] lemma snocSU2_last {n : ℕ} (g : Fin n → CompactSU 2) (X : CompactSU 2) :
    snocSU2 g X (Fin.last n) = X :=
  @Fin.snoc_last n (fun _ => CompactSU 2) X g

@[simp] lemma snocSU2_castSucc {n : ℕ} (g : Fin n → CompactSU 2) (X : CompactSU 2) (e : Fin n) :
    snocSU2 g X e.castSucc = g e :=
  @Fin.snoc_castSucc n (fun _ => CompactSU 2) X g e

lemma continuous_snocSU2 {n : ℕ} :
    Continuous (fun p : (Fin n → CompactSU 2) × CompactSU 2 => snocSU2 p.1 p.2) :=
  continuous_pi fun i => Fin.lastCases (by simp only [snocSU2_last]; exact continuous_snd)
    (fun j => by simp only [snocSU2_castSucc]; exact (continuous_apply j).comp continuous_fst) i

private lemma continuous_integral_su2 {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    [CompactSpace X] {F : X × CompactSU 2 → ℝ} (hF : Continuous F) :
    Continuous (fun x : X => ∫ y : CompactSU 2, F (x, y) ∂su2HaarMeasure) := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hF.continuousOn
  refine continuous_of_dominated (bound := fun _ => M)
    (fun x => (hF.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun x => Filter.Eventually.of_forall fun y => hM (x, y) (Set.mem_univ _))
    (integrable_const _) (Filter.Eventually.of_forall fun y => hF.comp (continuous_id.prodMk continuous_const))

lemma integral_pi_fin_succ_last {n : ℕ} {H : (Fin (n + 1) → CompactSU 2) → ℝ}
    (hH : Continuous H) :
    ∫ g' : Fin (n + 1) → CompactSU 2, H g' ∂(Measure.pi fun _ => su2HaarMeasure) =
      ∫ g : Fin n → CompactSU 2, (∫ X : CompactSU 2, H (snocSU2 g X) ∂su2HaarMeasure)
        ∂(Measure.pi fun _ => su2HaarMeasure) := by
  let e : (Fin (n + 1) → CompactSU 2) ≃ᵐ CompactSU 2 × (Fin n → CompactSU 2) :=
    MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => CompactSU 2) (Fin.last n)
  have he_mp : MeasurePreserving e (Measure.pi fun _ : Fin (n + 1) => su2HaarMeasure)
      (su2HaarMeasure.prod (Measure.pi fun _ : Fin n => su2HaarMeasure)) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => su2HaarMeasure) (Fin.last n)
  let φ : CompactSU 2 × (Fin n → CompactSU 2) → ℝ := fun p => H (snocSU2 p.2 p.1)
  have hφ_cont : Continuous φ := hH.comp (continuous_snocSU2.comp (continuous_snd.prodMk continuous_fst))
  have hrew : ∀ g' : Fin (n + 1) → CompactSU 2, H g' = φ (e g') := fun g' => by
    dsimp only [φ, e, MeasurableEquiv.piFinSuccAbove]; congr 1
    exact funext fun i => Fin.lastCases (by simp) (fun j => by simp [Fin.init]) i
  rw [show (∫ g', H g' ∂(Measure.pi fun _ => su2HaarMeasure)) =
      ∫ g', φ (e g') ∂(Measure.pi fun _ => su2HaarMeasure) from
      integral_congr_ae (Filter.Eventually.of_forall hrew),
    he_mp.integral_comp' φ,
    integral_prod φ (hφ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    integral_integral_swap (hφ_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))]

lemma integral_pi_fin_one {H : (Fin 1 → CompactSU 2) → ℝ} (hH : Continuous H) :
    ∫ g : Fin 1 → CompactSU 2, H g ∂(Measure.pi fun _ => su2HaarMeasure) =
      ∫ U : CompactSU 2, H ![U] ∂su2HaarMeasure := by
  rw [integral_pi_fin_succ_last hH]
  have hinner : ∀ (g₀ : Fin 0 → CompactSU 2) (U : CompactSU 2), snocSU2 g₀ U = ![U] :=
    fun g₀ U => funext fun i => by fin_cases i; exact snocSU2_last g₀ U
  simp_rw [hinner, integral_const]; simp

lemma integral_pi_fin_two {H : (Fin 2 → CompactSU 2) → ℝ} (hH : Continuous H) :
    ∫ g : Fin 2 → CompactSU 2, H g ∂(Measure.pi fun _ => su2HaarMeasure) =
      ∫ U₁ : CompactSU 2, (∫ U₂ : CompactSU 2, H ![U₁, U₂] ∂su2HaarMeasure) ∂su2HaarMeasure := by
  rw [integral_pi_fin_succ_last hH]
  have hcont1 : Continuous (fun g : Fin 1 → CompactSU 2 => ∫ X : CompactSU 2, H (snocSU2 g X) ∂su2HaarMeasure) :=
    continuous_integral_su2 (F := fun p => H (snocSU2 p.1 p.2)) (hH.comp continuous_snocSU2)
  rw [integral_pi_fin_one (H := fun g => ∫ X : CompactSU 2, H (snocSU2 g X) ∂su2HaarMeasure) hcont1]
  have hpair : ∀ U₁ U₂ : CompactSU 2, snocSU2 ![U₁] U₂ = ![U₁, U₂] :=
    fun U₁ U₂ => funext fun i => by
      fin_cases i
      · exact snocSU2_castSucc ![U₁] U₂ 0
      · exact snocSU2_last ![U₁] U₂
  simp_rw [hpair]

/-! ### 3. Continuum Holonomy Measure on `PlanarGraphYM` and Exact Gauge Invariance -/

/-- A finite oriented edge/face graph with `V` vertices, `E` edges, and `F` bounded faces equipped
with positive continuum areas for 2D `SU(2)` Yang–Mills theory. Each face boundary is specified as
an oriented list of edge traversals `(e, true)` (`src e → tgt e`) or `(e, false)` (`tgt e → src e`). -/
structure PlanarGraphYM (V E F : ℕ) where
  src : Fin E → Fin V
  tgt : Fin E → Fin V
  area : Fin F → ℝ
  area_pos : ∀ f : Fin F, 0 < area f
  faceWord : Fin F → List (Fin E × Bool)

/-- Starting vertex of an oriented edge traversal `s = (e, dir)`. -/
def stepSrc {V E F : ℕ} (Γ : PlanarGraphYM V E F) (s : Fin E × Bool) : Fin V :=
  if s.2 then Γ.src s.1 else Γ.tgt s.1

/-- Ending vertex of an oriented edge traversal `s = (e, dir)`. -/
def stepTgt {V E F : ℕ} (Γ : PlanarGraphYM V E F) (s : Fin E × Bool) : Fin V :=
  if s.2 then Γ.tgt s.1 else Γ.src s.1

/-- Holonomy of a single oriented edge traversal `s = (e, dir)` under link configuration `g`. -/
def stepHol {E : ℕ} (g : Fin E → CompactSU 2) (s : Fin E × Bool) : CompactSU 2 :=
  if s.2 then g s.1 else (g s.1)⁻¹

/-- Holonomy along an oriented edge path `w : List (Fin E × Bool)` under link configuration `g`. -/
def pathHol {E : ℕ} (g : Fin E → CompactSU 2) : List (Fin E × Bool) → CompactSU 2
  | [] => 1
  | s :: w => stepHol g s * pathHol g w

lemma pathHol_append {E : ℕ} (g : Fin E → CompactSU 2) (w₁ w₂ : List (Fin E × Bool)) :
    pathHol g (w₁ ++ w₂) = pathHol g w₁ * pathHol g w₂ := by
  induction w₁ with
  | nil => simp [pathHol]
  | cons s w ih => simp [pathHol, ih, mul_assoc]

lemma continuous_stepHol {E : ℕ} (s : Fin E × Bool) :
    Continuous (fun g : Fin E → CompactSU 2 => stepHol g s) := by
  rcases s with ⟨e, dir⟩; cases dir
  · exact (continuous_apply e).inv
  · exact continuous_apply e

lemma continuous_pathHol {E : ℕ} (w : List (Fin E × Bool)) :
    Continuous (fun g : Fin E → CompactSU 2 => pathHol g w) := by
  induction w with
  | nil => exact continuous_const
  | cons s w ih => exact (continuous_stepHol s).mul ih

/-- Unnormalized continuum 2D `SU(2)` Yang–Mills density on link configurations of `Γ`:
`ym2DDensity Γ g = ∏ f : Fin F, heatKernel (Γ.area f) (pathHol g (Γ.faceWord f))`. -/
def ym2DDensity {V E F : ℕ} (Γ : PlanarGraphYM V E F) (g : Fin E → CompactSU 2) : ℝ :=
  ∏ f : Fin F, heatKernel (Γ.area f) (pathHol g (Γ.faceWord f))

lemma continuous_ym2DDensity {V E F : ℕ} (Γ : PlanarGraphYM V E F) : Continuous (ym2DDensity Γ) :=
  continuous_finsetProd _ fun f _ =>
    (continuous_heatKernel (Γ.area_pos f)).comp (continuous_pathHol (Γ.faceWord f))

/-- Continuum 2D `SU(2)` Yang–Mills expectation functional on `Γ` against product Haar measure. -/
def ym2DIntegral {V E F : ℕ} (Γ : PlanarGraphYM V E F) (Φ : (Fin E → CompactSU 2) → ℝ) : ℝ :=
  ∫ g : Fin E → CompactSU 2, ym2DDensity Γ g * Φ g ∂(Measure.pi fun _ => su2HaarMeasure)

/-- Predicate asserting that `w` is an oriented path from vertex `v₀` to vertex `v₁` in `Γ`. -/
def IsPathFromTo {V E F : ℕ} (Γ : PlanarGraphYM V E F) : Fin V → Fin V → List (Fin E × Bool) → Prop
  | v₀, v₁, [] => v₀ = v₁
  | v₀, v₁, s :: w => stepSrc Γ s = v₀ ∧ IsPathFromTo Γ (stepTgt Γ s) v₁ w

/-- Predicate asserting that `w` is a closed oriented loop based at vertex `v₀` in `Γ`. -/
def IsClosedPath {V E F : ℕ} (Γ : PlanarGraphYM V E F) (v₀ : Fin V) (w : List (Fin E × Bool)) : Prop :=
  IsPathFromTo Γ v₀ v₀ w

/-- Vertex gauge transformation `h : Fin V → CompactSU 2` acting on link configurations by
`(gaugeAct Γ h g) e = h (Γ.src e) * g e * (h (Γ.tgt e))⁻¹`. -/
def gaugeAct {V E F : ℕ} (Γ : PlanarGraphYM V E F) (h : Fin V → CompactSU 2)
    (g : Fin E → CompactSU 2) (e : Fin E) : CompactSU 2 :=
  h (Γ.src e) * g e * (h (Γ.tgt e))⁻¹

lemma stepHol_gaugeAct {V E F : ℕ} (Γ : PlanarGraphYM V E F) (h : Fin V → CompactSU 2)
    (g : Fin E → CompactSU 2) (s : Fin E × Bool) :
    stepHol (gaugeAct Γ h g) s = h (stepSrc Γ s) * stepHol g s * (h (stepTgt Γ s))⁻¹ := by
  rcases s with ⟨e, dir⟩
  cases dir
  · simp [stepHol, stepSrc, stepTgt, gaugeAct]; group
  · simp [stepHol, stepSrc, stepTgt, gaugeAct]

/-- Endpoint transformation law for path holonomies under a vertex gauge transformation. -/
theorem pathHol_gaugeAct {V E F : ℕ} (Γ : PlanarGraphYM V E F) (h : Fin V → CompactSU 2)
    (g : Fin E → CompactSU 2) :
    ∀ {v₀ v₁ : Fin V} {w : List (Fin E × Bool)},
      IsPathFromTo Γ v₀ v₁ w → pathHol (gaugeAct Γ h g) w = h v₀ * pathHol g w * (h v₁)⁻¹
  | v₀, v₁, [], hw => by rw [show v₀ = v₁ from hw]; simp [pathHol]
  | v₀, v₁, s :: w, ⟨hs, hw⟩ => by
    rw [pathHol, pathHol, stepHol_gaugeAct, pathHol_gaugeAct Γ h g hw, hs]; group

/-- Closed-loop conjugation law: for any closed loop `w` based at `v₀`,
`pathHol (gaugeAct Γ h g) w = h v₀ * pathHol g w * (h v₀)⁻¹`. -/
theorem pathHol_gaugeAct_closed {V E F : ℕ} (Γ : PlanarGraphYM V E F) (h : Fin V → CompactSU 2)
    (g : Fin E → CompactSU 2) {v₀ : Fin V} {w : List (Fin E × Bool)} (hw : IsClosedPath Γ v₀ w) :
    pathHol (gaugeAct Γ h g) w = h v₀ * pathHol g w * (h v₀)⁻¹ :=
  pathHol_gaugeAct Γ h g hw

/-- Exact pointwise gauge invariance of `ym2DDensity` when every face boundary is a closed loop. -/
theorem ym2DDensity_gauge_invariant {V E F : ℕ} (Γ : PlanarGraphYM V E F)
    (hclosed : ∀ f : Fin F, ∃ v₀ : Fin V, IsClosedPath Γ v₀ (Γ.faceWord f))
    (h : Fin V → CompactSU 2) (g : Fin E → CompactSU 2) :
    ym2DDensity Γ (gaugeAct Γ h g) = ym2DDensity Γ g := by
  unfold ym2DDensity
  refine Finset.prod_congr rfl fun f _ => ?_
  obtain ⟨v₀, hv₀⟩ := hclosed f
  rw [pathHol_gaugeAct_closed Γ h g hv₀, heatKernel_conj]

/-- **Exact Continuum Gauge Invariance of `ym2DIntegral`:**
for every closed-face graph `Γ`, vertex gauge transformation `h`, and observable `Φ`,
`ym2DIntegral Γ (fun g => Φ (gaugeAct Γ h g)) = ym2DIntegral Γ Φ`. -/
theorem ym2DIntegral_gauge_invariant {V E F : ℕ} (Γ : PlanarGraphYM V E F)
    (hclosed : ∀ f : Fin F, ∃ v₀ : Fin V, IsClosedPath Γ v₀ (Γ.faceWord f))
    (h : Fin V → CompactSU 2) (Φ : (Fin E → CompactSU 2) → ℝ) :
    ym2DIntegral Γ (fun g => Φ (gaugeAct Γ h g)) = ym2DIntegral Γ Φ := by
  unfold ym2DIntegral
  have hrew : (fun g : Fin E → CompactSU 2 => ym2DDensity Γ g * Φ (gaugeAct Γ h g)) =
      fun g => ym2DDensity Γ (gaugeAct Γ h g) * Φ (gaugeAct Γ h g) :=
    funext fun g => by rw [ym2DDensity_gauge_invariant Γ hclosed h g]
  rw [hrew]
  exact integral_pi_mul_lr (fun e => h (Γ.src e)) (fun e => (h (Γ.tgt e))⁻¹)
    (fun g => ym2DDensity Γ g * Φ g)

end
end EverythingIsALie.YangMills2D.HolonomyMeasure
