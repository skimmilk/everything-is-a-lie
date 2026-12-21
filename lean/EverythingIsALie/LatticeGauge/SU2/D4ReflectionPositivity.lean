/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.LatticeGauge.SU2.D4Bianchi
import EverythingIsALie.CompactLie.Classical.SU2HaarWeylIntegration
import Mathlib.MeasureTheory.Constructions.Pi

/-!
# 4D Finite-Volume `SU(2)` Lattice Haar Measure & Osterwalder–Schrader Reflection Positivity

Finite-volume 4D non-Abelian `SU(2)` Wilson lattice gauge theory on the normalized product Haar
probability measure `su2ConfigMeasure4D`:
1. **4D `SU(2)` product Haar measure** (`su2ConfigMeasure4D`) on `SU2Link4D L → CompactSU 2`,
   trace-preserving `su2QToCompactSU2 : SU2Q ≃* CompactSU 2`, gauge invariance, and `partitionFn4D_pos`.
2. **Crossing-plaquette positive-definite kernel** `exp((β / 2) Re Tr(V W⁻¹)) =
   exp(β ⟨mat2ToE4 V, mat2ToE4 W⟩)` for `β ≥ 0` (finite-sum and compact probability integral forms).
3. **Exact 4D `SU(2)` Osterwalder–Schrader link-plane reflection positivity** across `t = T → T + 1`
   of `symL4 Lx Ly Lz T = ![Lx, Ly, Lz, 2 * T + 1]`: reflection invariance of Haar measure and
   Boltzmann weight, exact temporal-gauge factorization, and `0 ≤ osExpectSU2_4D β F F` for every
   continuous observable `F` supported strictly on `t ≥ T + 1` (`β ≥ 0`).

**Scope boundary:** Strictly finite 4D lattices. The 4D thermodynamic limit, continuum limit
`β → ∞`, infinite-volume OS reconstruction, and 4D Yang–Mills mass gap remain open.
-/

namespace EverythingIsALie.LatticeGauge.SU2D4
open EverythingIsALie.CompactLie
open EverythingIsALie.LatticeGauge EverythingIsALie.Lie MeasureTheory
open scoped BigOperators Matrix Real InnerProductSpace
noncomputable section

private abbrev E4 := EuclideanSpace ℝ (Fin 4)
instance instSecondCountableCompactSU2 : SecondCountableTopology (CompactSU 2) := su2EquivS3.isInducing.secondCountableTopology

/-! ### 1. `SU(2)` Trace, `SU2Q ≃* CompactSU 2`, & 4D Product Haar Measure -/

def su2TraceM (U : CompactSU 2) : ℝ := (U.1.trace).re
theorem e4ToMat2_mat2ToE4_su2 (U : CompactSU 2) : e4ToMat2 (mat2ToE4 U.1) = U.1 := congrArg Subtype.val (su2EquivS3.left_inv U)
private lemma norm_mat2ToE4_su2 (U : CompactSU 2) : ‖mat2ToE4 U.1‖ = 1 := mem_sphere_zero_iff_norm.mp (su2EquivS3 U).2
private lemma abs_mat2ToE4_le_one (U : CompactSU 2) (i : Fin 4) : |mat2ToE4 U.1 i| ≤ 1 := by have h1 := PiLp.norm_apply_le (mat2ToE4 U.1) i; rwa [Real.norm_eq_abs, norm_mat2ToE4_su2] at h1
private lemma continuous_mat2ToE4_coord (i : Fin 4) : Continuous (fun U : CompactSU 2 => mat2ToE4 U.1 i) := (PiLp.continuous_apply 2 (fun _ : Fin 4 => ℝ) i).comp (mat2ToE4.continuous_of_finiteDimensional.comp continuous_subtype_val)
theorem continuous_su2_entry (i j : Fin 2) : Continuous (fun U : CompactSU 2 => U.1 i j) := (continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)
theorem su2TraceM_eq_two_re (U : CompactSU 2) : su2TraceM U = 2 * (U.1 0 0).re := by
  have hU := e4ToMat2_mat2ToE4_su2 U; unfold su2TraceM; conv_lhs => rw [← hU]
  simp [Matrix.trace, Fin.sum_univ_two, e4ToMat2, mat2ToE4]; ring
theorem su2TraceM_continuous : Continuous su2TraceM := by rw [show su2TraceM = fun U => 2 * (U.1 0 0).re from funext su2TraceM_eq_two_re]; exact continuous_const.mul (Complex.continuous_re.comp (continuous_su2_entry 0 0))
theorem su2TraceM_one : su2TraceM 1 = 2 := by rw [su2TraceM_eq_two_re]; simp
theorem su2TraceM_inv (U : CompactSU 2) : su2TraceM U⁻¹ = su2TraceM U := by rw [su2TraceM_eq_two_re, su2TraceM_eq_two_re]; change 2 * ((star U.1) 0 0).re = _; simp [Matrix.star_apply]
theorem su2TraceM_conj (h U : CompactSU 2) : su2TraceM (h * U * h⁻¹) = su2TraceM U := by unfold su2TraceM; change ((h.1 * U.1 * h⁻¹.1).trace).re = _; rw [Matrix.trace_mul_cycle, show h⁻¹.1 * h.1 = 1 from h.2.1.1, Matrix.one_mul]
theorem su2TraceM_mul_inv_eq_two_inner (V W : CompactSU 2) :
    su2TraceM (V * W⁻¹) = 2 * ∑ i : Fin 4, mat2ToE4 V.1 i * mat2ToE4 W.1 i := by
  rw [su2TraceM_eq_two_re]; change 2 * ((V.1 * star W.1) 0 0).re = _; rw [← e4ToMat2_mat2ToE4_su2 V, ← e4ToMat2_mat2ToE4_su2 W]
  simp [Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_four, e4ToMat2, mat2ToE4, Matrix.star_apply, Complex.mul_re]; ring

theorem su2HaarMeasure_map_inv : Measure.map Inv.inv su2HaarMeasure = su2HaarMeasure := by
  let μ : Measure (CompactSU 2) := Measure.map Inv.inv su2HaarMeasure
  have : IsProbabilityMeasure μ := Measure.isProbabilityMeasure_map continuous_inv.measurable.aemeasurable
  have : Measure.IsMulLeftInvariant μ := ⟨fun V => by
    have hc : (fun g : CompactSU 2 => V * g) ∘ Inv.inv = Inv.inv ∘ (fun g => g * V⁻¹) := funext fun g => by simp [mul_inv_rev]
    simp only [μ, Measure.map_map (continuous_const_mul V).measurable continuous_inv.measurable, hc]
    rw [← Measure.map_map continuous_inv.measurable (continuous_mul_const V⁻¹).measurable, (measurePreserving_mul_right su2HaarMeasure V⁻¹).map_eq]⟩
  have : Measure.IsHaarMeasure μ := Measure.isHaarMeasure_of_isCompact_nonempty_interior μ Set.univ isCompact_univ (by simp [Set.univ_nonempty]) (by simp) (by simp)
  exact su2HaarMeasure_unique μ
theorem measurePreserving_inv_su2 : MeasurePreserving (Inv.inv : CompactSU 2 → CompactSU 2) su2HaarMeasure su2HaarMeasure := ⟨continuous_inv.measurable, su2HaarMeasure_map_inv⟩
theorem measurePreserving_left_right_mul_su2 (a b : CompactSU 2) : MeasurePreserving (fun u : CompactSU 2 => a * u * b) su2HaarMeasure su2HaarMeasure :=
  (measurePreserving_mul_right su2HaarMeasure b).comp (measurePreserving_mul_left su2HaarMeasure a)

/-- Explicit trace-preserving group isomorphism `SU2Q ≃* CompactSU 2`. -/
def su2QToCompactSU2 : SU2Q ≃* CompactSU 2 where
  toFun q := ⟨e4ToMat2 (WithLp.toLp 2 ![q.val.re, q.val.imI, q.val.imJ, q.val.imK]), by
    have hsq : ‖(WithLp.toLp 2 ![q.val.re, q.val.imI, q.val.imJ, q.val.imK] : E4)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [Fin.sum_univ_four, Real.norm_eq_abs, sq_abs]; exact q.norm_sq_coords
    exact (s3ToSU2 ⟨_, mem_sphere_zero_iff_norm.mpr (by nlinarith [norm_nonneg (WithLp.toLp 2 ![q.val.re, q.val.imI, q.val.imJ, q.val.imK] : E4)])⟩).2⟩
  invFun U := let q : Quaternion ℝ := ⟨mat2ToE4 U.1 0, mat2ToE4 U.1 1, mat2ToE4 U.1 2, mat2ToE4 U.1 3⟩
    ⟨q, by rw [Quaternion.normSq_def']; have hsq : ‖mat2ToE4 U.1‖ ^ 2 = 1 := by rw [norm_mat2ToE4_su2]; norm_num
           rw [EuclideanSpace.norm_sq_eq] at hsq; simpa [q, Fin.sum_univ_four, Real.norm_eq_abs, sq_abs] using hsq⟩
  left_inv q := by apply SU2Q.ext; apply Quaternion.ext <;> simp [mat2ToE4, e4ToMat2]
  right_inv U := by apply Subtype.ext; dsimp only; rw [show WithLp.toLp 2 ![mat2ToE4 U.1 0, mat2ToE4 U.1 1, mat2ToE4 U.1 2, mat2ToE4 U.1 3] = mat2ToE4 U.1 from by ext i; fin_cases i <;> rfl, e4ToMat2_mat2ToE4_su2]
  map_mul' p q := by apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;> simp [e4ToMat2, Matrix.mul_apply, Fin.sum_univ_two] <;> ring
theorem su2TraceM_su2QToCompactSU2 (q : SU2Q) : su2TraceM (su2QToCompactSU2 q) = su2Trace q := by rw [su2TraceM_eq_two_re]; simp [su2QToCompactSU2, e4ToMat2, su2Trace]

abbrev SU2Config4D (L : Fin 4 → ℕ) := SU2Link4D L → CompactSU 2
def su2ConfigMeasure4D (L : Fin 4 → ℕ) : Measure (SU2Config4D L) := Measure.pi (fun _ : SU2Link4D L => su2HaarMeasure)
instance instIsProbabilityMeasure_su2ConfigMeasure4D (L : Fin 4 → ℕ) : IsProbabilityMeasure (su2ConfigMeasure4D L) := by unfold su2ConfigMeasure4D; infer_instance
def su2GaugeActM4D {L : Fin 4 → ℕ} (g : Site4D L → CompactSU 2) (U : SU2Config4D L) : SU2Config4D L := fun e => g (linkSrc4D e) * U e * (g (linkDst4D e))⁻¹
def plaqSU2M_4D {L : Fin 4 → ℕ} (U : SU2Config4D L) (p : Plaq4D L) : CompactSU 2 :=
  let μ := p.1.1.1; let ν := p.1.1.2; let hμν : μ < ν := p.1.2; let v := p.2.1; let hμ : (v μ).1 < L μ := p.2.2.1; let hν : (v ν).1 < L ν := p.2.2.2
  U (mkLink4D v μ hμ) * U (mkLink4D (step4D v μ hμ) ν (by rw [step4D_apply_ne v hμ (ne_of_gt hμν)]; exact hν)) *
  (U (mkLink4D (step4D v ν hν) μ (by rw [step4D_apply_ne v hν (ne_of_lt hμν)]; exact hμ)))⁻¹ * (U (mkLink4D v ν hν))⁻¹
theorem plaqSU2M_4D_continuous {L : Fin 4 → ℕ} (p : Plaq4D L) : Continuous (fun U : SU2Config4D L => plaqSU2M_4D U p) := by
  rcases p with ⟨⟨⟨μ, ν⟩, hμν⟩, ⟨v, hμ, hν⟩⟩
  let e1 : SU2Link4D L := mkLink4D v μ hμ; let e2 : SU2Link4D L := mkLink4D (step4D v μ hμ) ν (by rw [step4D_apply_ne v hμ (ne_of_gt hμν)]; exact hν)
  let e3 : SU2Link4D L := mkLink4D (step4D v ν hν) μ (by rw [step4D_apply_ne v hν (ne_of_lt hμν)]; exact hμ); let e4 : SU2Link4D L := mkLink4D v ν hν
  change Continuous (fun U : SU2Config4D L => U e1 * U e2 * (U e3)⁻¹ * (U e4)⁻¹)
  exact (((continuous_apply e1).mul (continuous_apply e2)).mul (continuous_apply e3).inv).mul (continuous_apply e4).inv
theorem plaqSU2M_4D_gauge_covariant {L : Fin 4 → ℕ} (g : Site4D L → CompactSU 2) (U : SU2Config4D L) (p : Plaq4D L) :
    plaqSU2M_4D (su2GaugeActM4D g U) p = g (plaqBase4D p) * plaqSU2M_4D U p * (g (plaqBase4D p))⁻¹ := by
  rcases p with ⟨⟨⟨μ, ν⟩, hμν⟩, ⟨v, hμ, hν⟩⟩; simp only [plaqSU2M_4D, plaqBase4D, su2GaugeActM4D, linkSrc4D, linkDst4D, mkLink4D]; rw [step4D_comm v (ne_of_lt hμν) hμ hν]; group
def wilsonActionSU2M_4D {L : Fin 4 → ℕ} (U : SU2Config4D L) : ℝ := ∑ p : Plaq4D L, su2TraceM (plaqSU2M_4D U p)
def wilsonBoltzmannSU2M_4D {L : Fin 4 → ℕ} (β : ℝ) (U : SU2Config4D L) : ℝ := Real.exp ((β / 2) * wilsonActionSU2M_4D U)
def partitionFn4D (L : Fin 4 → ℕ) (β : ℝ) : ℝ := ∫ U, wilsonBoltzmannSU2M_4D β U ∂(su2ConfigMeasure4D L)
theorem wilsonBoltzmannSU2M_4D_pos {L : Fin 4 → ℕ} (β : ℝ) (U : SU2Config4D L) : 0 < wilsonBoltzmannSU2M_4D β U := Real.exp_pos _
theorem wilsonBoltzmannSU2M_4D_continuous {L : Fin 4 → ℕ} (β : ℝ) : Continuous (wilsonBoltzmannSU2M_4D (L := L) β) := Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ => su2TraceM_continuous.comp (plaqSU2M_4D_continuous p)))
theorem wilsonBoltzmannSU2M_4D_gauge_invariant {L : Fin 4 → ℕ} (β : ℝ) (g : Site4D L → CompactSU 2) (U : SU2Config4D L) : wilsonBoltzmannSU2M_4D β (su2GaugeActM4D g U) = wilsonBoltzmannSU2M_4D β U := by simp only [wilsonBoltzmannSU2M_4D, wilsonActionSU2M_4D, plaqSU2M_4D_gauge_covariant, su2TraceM_conj]
theorem integrable_of_continuous_compact {X E : Type*} [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure X} [IsFiniteMeasure μ] {f : X → E} (hf : Continuous f) : Integrable f μ :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)
theorem mp_integral_comp {α β E : Type*} [TopologicalSpace α] [TopologicalSpace β] [SecondCountableTopology β] [MeasurableSpace α]
    [MeasurableSpace β] [BorelSpace α] [BorelSpace β] [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} {ν : Measure β}
    {f : α → β} (hmp : MeasurePreserving f μ ν) {g : β → E} (hg : Continuous g) : ∫ x, g (f x) ∂μ = ∫ y, g y ∂ν := by
  rw [← hmp.map_eq, integral_map hmp.measurable.aemeasurable hg.aestronglyMeasurable]
/-- Strict positivity of the 4D `SU(2)` partition function `Z(L, β) > 0`. -/
theorem partitionFn4D_pos (L : Fin 4 → ℕ) (β : ℝ) : 0 < partitionFn4D L β := by
  have hge : ∀ U : SU2Config4D L, Real.exp (-(|β| * Fintype.card (Plaq4D L))) ≤ wilsonBoltzmannSU2M_4D β U := fun U => by
    apply Real.exp_le_exp.mpr
    have htr : ∀ p : Plaq4D L, |su2TraceM (plaqSU2M_4D U p)| ≤ 2 := fun p => by
      rw [su2TraceM_eq_two_re, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      simpa [mat2ToE4] using mul_le_mul_of_nonneg_left (abs_mat2ToE4_le_one (plaqSU2M_4D U p) 0) (by norm_num : (0 : ℝ) ≤ 2)
    have hsum : |wilsonActionSU2M_4D U| ≤ 2 * (Fintype.card (Plaq4D L) : ℝ) :=
      (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun p _ => htr p).trans_eq (by simp [mul_comm]))
    have hmul : |(β / 2) * wilsonActionSU2M_4D U| ≤ |β| * (Fintype.card (Plaq4D L) : ℝ) := by
      rw [abs_mul, abs_div, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; nlinarith [abs_nonneg β]
    linarith [(abs_le.mp hmul).1]
  exact lt_of_lt_of_le (Real.exp_pos _) <|
    (show Real.exp (-(|β| * Fintype.card (Plaq4D L))) = ∫ _U : SU2Config4D L, _ ∂(su2ConfigMeasure4D L) by simp).trans_le
      (integral_mono (integrable_const _) (integrable_of_continuous_compact (wilsonBoltzmannSU2M_4D_continuous β)) hge)

/-! ### 2. Crossing-Plaquette Positive-Definite Kernel Lemma -/

private lemma hasSum_real_exp (x : ℝ) : HasSum (fun n : ℕ => x ^ n / (n.factorial : ℝ)) (Real.exp x) := by rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp x
private lemma sum_pow_eq_sum_prod {ι : Type*} [Fintype ι] (x y : ι → ℝ) (n : ℕ) :
    (∑ i : ι, x i * y i) ^ n = ∑ f : Fin n → ι, (∏ k : Fin n, x (f k)) * (∏ k : Fin n, y (f k)) := by
  rw [Fintype.sum_pow]; exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib
theorem exp_inner_pos_def_sum {ι : Type*} [Fintype ι] {k : ℕ} {β : ℝ} (hβ : 0 ≤ β) (c : Fin k → ℝ) (x : Fin k → ι → ℝ) :
    0 ≤ ∑ a : Fin k, ∑ b : Fin k, c a * c b * Real.exp (β * ∑ i : ι, x a i * x b i) := by
  have hterm : ∀ a b : Fin k, HasSum (fun n : ℕ => c a * c b * ((β ^ n / (n.factorial : ℝ)) * (∑ i : ι, x a i * x b i) ^ n))
      (c a * c b * Real.exp (β * ∑ i : ι, x a i * x b i)) := fun a b =>
    ((hasSum_real_exp (β * ∑ i : ι, x a i * x b i)).mul_left (c a * c b)).congr_fun fun n => by rw [mul_pow]; ring
  refine (hasSum_sum fun a (_ : a ∈ Finset.univ) => hasSum_sum fun b (_ : b ∈ Finset.univ) => hterm a b).nonneg fun n => ?_
  have hrew : (∑ a : Fin k, ∑ b : Fin k, c a * c b * ((β ^ n / (n.factorial : ℝ)) * (∑ i : ι, x a i * x b i) ^ n)) =
      (β ^ n / (n.factorial : ℝ)) * ∑ f : Fin n → ι, (∑ a : Fin k, c a * ∏ j : Fin n, x a (f j)) ^ 2 := by
    calc _ = ∑ a, ∑ f : Fin n → ι, ∑ b, c a * c b * ((β ^ n / (n.factorial : ℝ)) * ((∏ j, x a (f j)) * ∏ j, x b (f j))) :=
            Finset.sum_congr rfl fun a _ => by rw [← Finset.sum_comm]; exact Finset.sum_congr rfl fun b _ => by rw [sum_pow_eq_sum_prod, Finset.mul_sum, Finset.mul_sum]
      _ = ∑ f : Fin n → ι, (β ^ n / (n.factorial : ℝ)) * ((∑ a, c a * ∏ j, x a (f j)) * (∑ b, c b * ∏ j, x b (f j))) := by
            rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun f _ => by rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hrew]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
/-- **Crossing-Plaquette Positive-Definite Kernel on `CompactSU 2`** for `β ≥ 0`. -/
theorem su2_crossing_kernel_pos_def_sum {k : ℕ} {β : ℝ} (hβ : 0 ≤ β) (c : Fin k → ℝ) (V : Fin k → CompactSU 2) :
    0 ≤ ∑ a : Fin k, ∑ b : Fin k, c a * c b * Real.exp ((β / 2) * su2TraceM (V a * (V b)⁻¹)) := by
  simp_rw [show ∀ a b : Fin k, (β / 2) * su2TraceM (V a * (V b)⁻¹) = β * ∑ i : Fin 4, mat2ToE4 (V a).1 i * mat2ToE4 (V b).1 i from fun a b => by rw [su2TraceM_mul_inv_eq_two_inner]; ring]
  exact exp_inner_pos_def_sum hβ c (fun a i => mat2ToE4 (V a).1 i)
theorem exp_inner_pos_def_integral {Ω : Type*} [TopologicalSpace Ω] [CompactSpace Ω] [SecondCountableTopology Ω]
    [MeasurableSpace Ω] [BorelSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] {ι : Type*} [Fintype ι]
    {β : ℝ} (hβ : 0 ≤ β) {Φ : Ω → ℝ} (hΦ : Continuous Φ) {Ψ : Ω → ι → ℝ} (hΨ : ∀ i, Continuous (fun w => Ψ w i))
    (hΨ_bound : ∀ w i, |Ψ w i| ≤ 1) :
    0 ≤ ∫ w₁, ∫ w₂, Φ w₁ * Φ w₂ * Real.exp (β * ∑ i : ι, Ψ w₁ i * Ψ w₂ i) ∂μ ∂μ := by
  let S : Ω × Ω → ℝ := fun p => ∑ i : ι, Ψ p.1 i * Ψ p.2 i; let K : Ω × Ω → ℝ := fun p => Φ p.1 * Φ p.2 * Real.exp (β * S p)
  have hS_cont : Continuous S := continuous_finsetSum _ fun i _ => ((hΨ i).comp continuous_fst).mul ((hΨ i).comp continuous_snd)
  rw [← integral_prod K (integrable_of_continuous_compact (((hΦ.comp continuous_fst).mul (hΦ.comp continuous_snd)).mul (Real.continuous_exp.comp (continuous_const.mul hS_cont))))]
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn hΦ.continuousOn; set M' := max M 0
  have hΦ_le : ∀ w, |Φ w| ≤ M' := fun w => by have h := hM w (Set.mem_univ w); rw [Real.norm_eq_abs] at h; exact h.trans (le_max_left M 0)
  have hS_le : ∀ p : Ω × Ω, |S p| ≤ (Fintype.card ι : ℝ) := fun p => by
    calc |∑ i : ι, Ψ p.1 i * Ψ p.2 i| ≤ ∑ i : ι, |Ψ p.1 i * Ψ p.2 i| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : ι, (1 : ℝ) := Finset.sum_le_sum fun i _ => by rw [abs_mul]; nlinarith [hΨ_bound p.1 i, hΨ_bound p.2 i, abs_nonneg (Ψ p.1 i), abs_nonneg (Ψ p.2 i)]
      _ = (Fintype.card ι : ℝ) := by simp
  let f : ℕ → Ω × Ω → ℝ := fun n p => Φ p.1 * Φ p.2 * ((β ^ n / (n.factorial : ℝ)) * (S p) ^ n)
  have hf_int : ∀ n, Integrable (f n) (μ.prod μ) := fun n =>
    integrable_of_continuous_compact (((hΦ.comp continuous_fst).mul (hΦ.comp continuous_snd)).mul (continuous_const.mul (hS_cont.pow n)))
  have hbound : ∀ n p, ‖f n p‖ ≤ M' ^ 2 * ((β * (Fintype.card ι : ℝ)) ^ n / (n.factorial : ℝ)) := fun n p => by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_pow, abs_of_nonneg (div_nonneg (pow_nonneg hβ n) (Nat.cast_nonneg _)), mul_pow, ← div_mul_eq_mul_div]
    exact mul_le_mul (by rw [sq]; exact mul_le_mul (hΦ_le p.1) (hΦ_le p.2) (abs_nonneg _) (le_max_right M 0))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hS_le p) n) (by positivity)) (by positivity) (sq_nonneg M')
  have hne_top : (∑' n, ∫⁻ p, ‖f n p‖ₑ ∂(μ.prod μ)) ≠ ⊤ := by
    simp_rw [← ofReal_integral_norm_eq_lintegral_enorm (hf_int _)]
    exact (Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun n => (integral_mono (hf_int n).norm (integrable_const _) (hbound n)).trans_eq (by simp))
      ((Real.summable_pow_div_factorial (β * (Fintype.card ι : ℝ))).mul_left (M' ^ 2))).tsum_ofReal_ne_top
  rw [show K = fun p => ∑' n, f n p from funext fun p => (((hasSum_real_exp (β * S p)).mul_left (Φ p.1 * Φ p.2)).congr_fun fun n => by simp only [f, mul_pow]; ring).tsum_eq.symm,
    integral_tsum (fun n => (hf_int n).aestronglyMeasurable) hne_top]
  refine tsum_nonneg fun n => ?_
  rw [show f n = fun p => (β ^ n / (n.factorial : ℝ)) * ∑ g : Fin n → ι, (Φ p.1 * ∏ k : Fin n, Ψ p.1 (g k)) * (Φ p.2 * ∏ k : Fin n, Ψ p.2 (g k)) from
      funext fun p => by simp only [f, S, sum_pow_eq_sum_prod, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring,
    integral_const_mul, integral_finsetSum]
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun g _ => by
      rw [integral_prod_mul (μ := μ) (ν := μ) (fun w => Φ w * ∏ k : Fin n, Ψ w (g k)) (fun w => Φ w * ∏ k : Fin n, Ψ w (g k))]; exact mul_self_nonneg _)
  · intro g _; exact integrable_of_continuous_compact (((hΦ.comp continuous_fst).mul (continuous_finsetProd _ fun k _ => (hΨ (g k)).comp continuous_fst)).mul
      ((hΦ.comp continuous_snd).mul (continuous_finsetProd _ fun k _ => (hΨ (g k)).comp continuous_snd)))

/-! ### 3. 4D `SU(2)` Link-Plane Reflection, Temporal-Gauge Factorization & OS Reflection Positivity -/

private lemma measurePreserving_pi_coordwise {α : Type*} [Fintype α] (φ : α → CompactSU 2 → CompactSU 2)
    (hφ : ∀ a, MeasurePreserving (φ a) su2HaarMeasure su2HaarMeasure) :
    MeasurePreserving (fun (U : α → CompactSU 2) a => φ a (U a)) (Measure.pi fun _ : α => su2HaarMeasure) (Measure.pi fun _ : α => su2HaarMeasure) := by
  have hm : Measurable (fun (U : α → CompactSU 2) a => φ a (U a)) := measurable_pi_lambda _ fun a => (hφ a).measurable.comp (measurable_pi_apply a)
  refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),
    show (fun (U : α → CompactSU 2) a => φ a (U a)) ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun a => φ a ⁻¹' s a) from by ext U; simp [Set.mem_pi], Measure.pi_pi]
  exact Finset.prod_congr rfl fun a _ => (hφ a).measure_preimage (hs a).nullMeasurableSet

def symL4 (Lx Ly Lz T : ℕ) : Fin 4 → ℕ := ![Lx, Ly, Lz, 2 * T + 1]
section LinkReflection4D
variable {Lx Ly Lz T : ℕ}
private lemma fin4_ne_three_of_lt {μ ν : Fin 4} (hlt : μ < ν) : μ ≠ 3 := fun h => by subst h; exact absurd hlt (not_lt.mpr (Fin.le_last ν))
private lemma site4D_t_le (v : Site4D (symL4 Lx Ly Lz T)) : (v 3).1 ≤ 2 * T + 1 := by have h : (v 3).1 < 2 * T + 2 := (v 3).2; omega
def reflectSite4D (v : Site4D (symL4 Lx Ly Lz T)) : Site4D (symL4 Lx Ly Lz T) := Function.update v 3 ⟨2 * T + 1 - (v 3).1, by show 2 * T + 1 - (v 3).1 < 2 * T + 2; omega⟩
def reflectTimeEdge4D (v : Site4D (symL4 Lx Ly Lz T)) (_ht : (v 3).1 < symL4 Lx Ly Lz T 3) : Site4D (symL4 Lx Ly Lz T) := Function.update v 3 ⟨2 * T - (v 3).1, by show 2 * T - (v 3).1 < 2 * T + 2; omega⟩
private lemma reflectSite4D_three (v : Site4D (symL4 Lx Ly Lz T)) : (reflectSite4D v 3).1 = 2 * T + 1 - (v 3).1 := by unfold reflectSite4D; rw [Function.update_self]
private lemma reflectSite4D_ne (v : Site4D (symL4 Lx Ly Lz T)) {μ : Fin 4} (h : μ ≠ 3) : reflectSite4D v μ = v μ := Function.update_of_ne h _ v
private lemma reflectTimeEdge4D_three (v : Site4D (symL4 Lx Ly Lz T)) (ht : (v 3).1 < symL4 Lx Ly Lz T 3) : (reflectTimeEdge4D v ht 3).1 = 2 * T - (v 3).1 := by unfold reflectTimeEdge4D; rw [Function.update_self]
private lemma reflectTimeEdge4D_ne (v : Site4D (symL4 Lx Ly Lz T)) (ht : (v 3).1 < symL4 Lx Ly Lz T 3) {μ : Fin 4} (h : μ ≠ 3) : reflectTimeEdge4D v ht μ = v μ := Function.update_of_ne h _ v
private lemma reflectTimeEdge4D_lt (v : Site4D (symL4 Lx Ly Lz T)) (ht : (v 3).1 < symL4 Lx Ly Lz T 3) : (reflectTimeEdge4D v ht 3).1 < symL4 Lx Ly Lz T 3 := by have ht' : (v 3).1 < 2 * T + 1 := ht; rw [reflectTimeEdge4D_three]; show 2 * T - (v 3).1 < 2 * T + 1; omega
@[simp] theorem reflectSite4D_invol (v : Site4D (symL4 Lx Ly Lz T)) : reflectSite4D (reflectSite4D v) = v := by
  funext ρ; by_cases h : ρ = 3
  · subst h; apply Fin.ext; simp only [reflectSite4D_three]; have := site4D_t_le v; omega
  · simp [reflectSite4D_ne, h]
private lemma reflectTimeEdge4D_invol (v : Site4D (symL4 Lx Ly Lz T)) (ht : (v 3).1 < symL4 Lx Ly Lz T 3) : reflectTimeEdge4D (reflectTimeEdge4D v ht) (reflectTimeEdge4D_lt v ht) = v := by
  have ht' : (v 3).1 < 2 * T + 1 := ht; funext ρ; by_cases h : ρ = 3
  · subst h; apply Fin.ext; simp only [reflectTimeEdge4D_three]; omega
  · simp [reflectTimeEdge4D_ne, h]
private lemma reflectSite4D_step_ne (v : Site4D (symL4 Lx Ly Lz T)) {μ : Fin 4} (hμ3 : μ ≠ 3) (hμ : (v μ).1 < symL4 Lx Ly Lz T μ) :
    reflectSite4D (step4D v μ hμ) = step4D (reflectSite4D v) μ (by simpa [reflectSite4D_ne, hμ3] using hμ) := by
  funext ρ; by_cases h3 : ρ = 3
  · subst h3; apply Fin.ext; simp [reflectSite4D_three, step4D_apply_ne _ _ hμ3.symm]
  · by_cases hρ : ρ = μ
    · subst hρ; apply Fin.ext; simp [reflectSite4D_ne, step4D_apply_self, h3]
    · simp [reflectSite4D_ne, step4D_apply_ne _ _ hρ, h3]
private lemma reflectTimeEdge4D_step_ne (v : Site4D (symL4 Lx Ly Lz T)) {μ : Fin 4} (hμ3 : μ ≠ 3) (hμ : (v μ).1 < symL4 Lx Ly Lz T μ) (hν : (v 3).1 < symL4 Lx Ly Lz T 3) :
    reflectTimeEdge4D (step4D v μ hμ) (by rw [step4D_apply_ne _ _ hμ3.symm]; exact hν) = step4D (reflectTimeEdge4D v hν) μ (by simpa [reflectTimeEdge4D_ne, hμ3] using hμ) := by
  funext ρ; by_cases h3 : ρ = 3
  · subst h3; apply Fin.ext; simp [reflectTimeEdge4D_three, step4D_apply_ne _ _ hμ3.symm]
  · by_cases hρ : ρ = μ
    · subst hρ; apply Fin.ext; simp [reflectTimeEdge4D_ne, step4D_apply_self, h3]
    · simp [reflectTimeEdge4D_ne, step4D_apply_ne _ _ hρ, h3]
private lemma reflectSite4D_eq_step_time (v : Site4D (symL4 Lx Ly Lz T)) (ht : (v 3).1 < symL4 Lx Ly Lz T 3) :
    reflectSite4D v = step4D (reflectTimeEdge4D v ht) 3 (reflectTimeEdge4D_lt v ht) ∧ reflectSite4D (step4D v 3 ht) = reflectTimeEdge4D v ht := by
  have ht' : (v 3).1 < 2 * T + 1 := ht; refine ⟨funext fun ρ => ?_, funext fun ρ => ?_⟩ <;> by_cases h3 : ρ = 3
  · subst h3; apply Fin.ext; simp only [reflectSite4D_three, step4D_apply_self, reflectTimeEdge4D_three]; omega
  · simp [step4D_apply_ne _ _ h3, reflectSite4D_ne, reflectTimeEdge4D_ne, h3]
  · subst h3; apply Fin.ext; simp only [reflectSite4D_three, step4D_apply_self, reflectTimeEdge4D_three]; omega
  · simp [step4D_apply_ne _ _ h3, reflectSite4D_ne, reflectTimeEdge4D_ne, h3]

private def reflectLink4DFun (e : SU2Link4D (symL4 Lx Ly Lz T)) : SU2Link4D (symL4 Lx Ly Lz T) :=
  if h3 : e.1 = 3 then ⟨3, ⟨reflectTimeEdge4D e.2.1 (h3 ▸ e.2.2), reflectTimeEdge4D_lt e.2.1 (h3 ▸ e.2.2)⟩⟩ else ⟨e.1, ⟨reflectSite4D e.2.1, by simpa [reflectSite4D_ne, h3] using e.2.2⟩⟩
private lemma reflectLink4DFun_three {v : Site4D (symL4 Lx Ly Lz T)} {ht : (v 3).1 < symL4 Lx Ly Lz T 3} : reflectLink4DFun ⟨3, ⟨v, ht⟩⟩ = ⟨3, ⟨reflectTimeEdge4D v ht, reflectTimeEdge4D_lt v ht⟩⟩ := by unfold reflectLink4DFun; rw [dif_pos rfl]
private lemma reflectLink4DFun_spatial {μ : Fin 4} (h3 : μ ≠ 3) {v : Site4D (symL4 Lx Ly Lz T)} {hμ : (v μ).1 < symL4 Lx Ly Lz T μ} : reflectLink4DFun ⟨μ, ⟨v, hμ⟩⟩ = ⟨μ, ⟨reflectSite4D v, by simpa [reflectSite4D_ne, h3] using hμ⟩⟩ := by unfold reflectLink4DFun; rw [dif_neg h3]
private lemma reflectLink4DFun_invol (e : SU2Link4D (symL4 Lx Ly Lz T)) : reflectLink4DFun (reflectLink4DFun e) = e := by
  rcases e with ⟨μ, ⟨v, hμ⟩⟩; by_cases h3 : μ = 3
  · subst h3; rw [reflectLink4DFun_three, reflectLink4DFun_three]; exact mkLink4D_congr (reflectTimeEdge4D_invol v hμ) 3 _ _
  · rw [reflectLink4DFun_spatial h3, reflectLink4DFun_spatial h3]; exact mkLink4D_congr (reflectSite4D_invol v) μ _ _
def reflectLink4D : SU2Link4D (symL4 Lx Ly Lz T) ≃ SU2Link4D (symL4 Lx Ly Lz T) := ⟨reflectLink4DFun, reflectLink4DFun, reflectLink4DFun_invol, reflectLink4DFun_invol⟩
@[simp] theorem reflectLink4D_invol (e : SU2Link4D (symL4 Lx Ly Lz T)) : reflectLink4D (reflectLink4D e) = e := reflectLink4D.left_inv e
private lemma reflectLink4D_three {v : Site4D (symL4 Lx Ly Lz T)} {ht : (v 3).1 < symL4 Lx Ly Lz T 3} : reflectLink4D ⟨3, ⟨v, ht⟩⟩ = ⟨3, ⟨reflectTimeEdge4D v ht, reflectTimeEdge4D_lt v ht⟩⟩ := reflectLink4DFun_three
private lemma reflectLink4D_spatial {μ : Fin 4} (h3 : μ ≠ 3) {v : Site4D (symL4 Lx Ly Lz T)} {hμ : (v μ).1 < symL4 Lx Ly Lz T μ} : reflectLink4D ⟨μ, ⟨v, hμ⟩⟩ = ⟨μ, ⟨reflectSite4D v, by simpa [reflectSite4D_ne, h3] using hμ⟩⟩ := reflectLink4DFun_spatial h3
@[simp] private lemma reflectLink4D_fst (e : SU2Link4D (symL4 Lx Ly Lz T)) : (reflectLink4D e).1 = e.1 := by
  rcases e with ⟨μ, ⟨v, hμ⟩⟩; by_cases h3 : μ = 3
  · subst h3; rw [reflectLink4D_three]
  · rw [reflectLink4D_spatial h3]

private def reflectPlaq4DFun : Plaq4D (symL4 Lx Ly Lz T) → Plaq4D (symL4 Lx Ly Lz T)
  | ⟨⟨(μ, ν), hμν⟩, ⟨v, hμ, hν⟩⟩ => if h3 : ν = 3 then let hν' : (v 3).1 < symL4 Lx Ly Lz T 3 := h3 ▸ hν
      ⟨⟨(μ, ν), hμν⟩, ⟨reflectTimeEdge4D v hν', by simpa [reflectTimeEdge4D_ne, fin4_ne_three_of_lt hμν] using hμ, h3 ▸ reflectTimeEdge4D_lt v hν'⟩⟩
    else ⟨⟨(μ, ν), hμν⟩, ⟨reflectSite4D v, by simpa [reflectSite4D_ne, fin4_ne_three_of_lt hμν] using hμ, by simpa [reflectSite4D_ne, h3] using hν⟩⟩
private lemma reflectPlaq4DFun_invol (p : Plaq4D (symL4 Lx Ly Lz T)) : reflectPlaq4DFun (reflectPlaq4DFun p) = p := by
  rcases p with ⟨⟨⟨μ, ν⟩, hμν⟩, ⟨v, hμ, hν⟩⟩; dsimp only at hμ hν; by_cases h3 : ν = 3
  · subst h3; have hstep : ∀ (w : Site4D (symL4 Lx Ly Lz T)) (hw1 : (w μ).1 < symL4 Lx Ly Lz T μ) (hw2 : (w 3).1 < symL4 Lx Ly Lz T 3), reflectPlaq4DFun ⟨⟨(μ, 3), hμν⟩, ⟨w, hw1, hw2⟩⟩ = ⟨⟨(μ, 3), hμν⟩, ⟨reflectTimeEdge4D w hw2, by simpa [reflectTimeEdge4D_ne, fin4_ne_three_of_lt hμν] using hw1, reflectTimeEdge4D_lt w hw2⟩⟩ := fun _ _ _ => by unfold reflectPlaq4DFun; dsimp only; rw [dif_pos rfl]
    rw [hstep v hμ hν, hstep (reflectTimeEdge4D v hν) (by simpa [reflectTimeEdge4D_ne, fin4_ne_three_of_lt hμν] using hμ) (reflectTimeEdge4D_lt v hν)]; exact Sigma.ext rfl (heq_of_eq (Subtype.ext (reflectTimeEdge4D_invol v hν)))
  · have hstep : ∀ (w : Site4D (symL4 Lx Ly Lz T)) (hw1 : (w μ).1 < symL4 Lx Ly Lz T μ) (hw2 : (w ν).1 < symL4 Lx Ly Lz T ν), reflectPlaq4DFun ⟨⟨(μ, ν), hμν⟩, ⟨w, hw1, hw2⟩⟩ = ⟨⟨(μ, ν), hμν⟩, ⟨reflectSite4D w, by simpa [reflectSite4D_ne, fin4_ne_three_of_lt hμν] using hw1, by simpa [reflectSite4D_ne, h3] using hw2⟩⟩ := fun _ _ _ => by unfold reflectPlaq4DFun; dsimp only; rw [dif_neg h3]
    rw [hstep v hμ hν, hstep (reflectSite4D v) (by simpa [reflectSite4D_ne, fin4_ne_three_of_lt hμν] using hμ) (by simpa [reflectSite4D_ne, h3] using hν)]; exact Sigma.ext rfl (heq_of_eq (Subtype.ext (reflectSite4D_invol v)))
def reflectPlaq4D : Plaq4D (symL4 Lx Ly Lz T) ≃ Plaq4D (symL4 Lx Ly Lz T) := ⟨reflectPlaq4DFun, reflectPlaq4DFun, reflectPlaq4DFun_invol, reflectPlaq4DFun_invol⟩
def reflectConfig4D (U : SU2Config4D (symL4 Lx Ly Lz T)) : SU2Config4D (symL4 Lx Ly Lz T) := fun e => if e.1 = 3 then (U (reflectLink4D e))⁻¹ else U (reflectLink4D e)
@[simp] theorem reflectConfig4D_invol (U : SU2Config4D (symL4 Lx Ly Lz T)) : reflectConfig4D (reflectConfig4D U) = U := by
  funext e; simp only [reflectConfig4D, reflectLink4D_fst, reflectLink4D_invol]; split_ifs <;> simp
theorem reflectConfig4D_continuous : Continuous (reflectConfig4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)) :=
  continuous_pi fun e => by unfold reflectConfig4D; split_ifs; exact (continuous_apply _).inv; exact continuous_apply _

theorem su2TraceM_plaqSU2M_4D_reflect (U : SU2Config4D (symL4 Lx Ly Lz T)) (p : Plaq4D (symL4 Lx Ly Lz T)) :
    su2TraceM (plaqSU2M_4D (reflectConfig4D U) p) = su2TraceM (plaqSU2M_4D U (reflectPlaq4D p)) := by
  rcases p with ⟨⟨⟨μ, ν⟩, hμν⟩, ⟨v, hμ, hν⟩⟩; dsimp only at hμ hν; have hμ3 : μ ≠ 3 := fin4_ne_three_of_lt hμν
  by_cases h3 : ν = 3
  · subst h3; change su2TraceM (plaqSU2M_4D (reflectConfig4D U) _) = su2TraceM (plaqSU2M_4D U (reflectPlaq4DFun _)); simp only [reflectPlaq4DFun, ↓reduceDIte]
    have hL1 : reflectConfig4D U (mkLink4D v μ hμ) = U (mkLink4D (step4D (reflectTimeEdge4D v hν) 3 (reflectTimeEdge4D_lt v hν)) μ (by rw [step4D_apply_ne _ _ hμ3]; simpa [reflectTimeEdge4D_ne, hμ3] using hμ)) := by
      simp only [reflectConfig4D, mkLink4D, hμ3, ↓reduceIte, reflectLink4D_spatial hμ3]; exact congrArg U (mkLink4D_congr (reflectSite4D_eq_step_time v hν).1 μ _ _)
    have hL2 : reflectConfig4D U (mkLink4D (step4D v μ hμ) 3 (by rw [step4D_apply_ne _ _ hμ3.symm]; exact hν)) = (U (mkLink4D (step4D (reflectTimeEdge4D v hν) μ (by simpa [reflectTimeEdge4D_ne, hμ3] using hμ)) 3 (by rw [step4D_apply_ne _ _ hμ3.symm]; exact reflectTimeEdge4D_lt v hν)))⁻¹ := by
      simp only [reflectConfig4D, mkLink4D, ↓reduceIte, reflectLink4D_three]; exact congrArg (fun e => (U e)⁻¹) (mkLink4D_congr (reflectTimeEdge4D_step_ne v hμ3 hμ hν) 3 _ _)
    have hL3 : reflectConfig4D U (mkLink4D (step4D v 3 hν) μ (by rw [step4D_apply_ne _ _ hμ3]; exact hμ)) = U (mkLink4D (reflectTimeEdge4D v hν) μ (by simpa [reflectTimeEdge4D_ne, hμ3] using hμ)) := by
      simp only [reflectConfig4D, mkLink4D, hμ3, ↓reduceIte, reflectLink4D_spatial hμ3]; exact congrArg U (mkLink4D_congr (reflectSite4D_eq_step_time v hν).2 μ _ _)
    have hL4 : reflectConfig4D U (mkLink4D v 3 hν) = (U (mkLink4D (reflectTimeEdge4D v hν) 3 (reflectTimeEdge4D_lt v hν)))⁻¹ := by simp only [reflectConfig4D, mkLink4D, ↓reduceIte, reflectLink4D_three]
    dsimp only [plaqSU2M_4D]; rw [hL1, hL2, hL3, hL4, inv_inv]
    set a := U (mkLink4D (reflectTimeEdge4D v hν) μ _); set b := U (mkLink4D (step4D (reflectTimeEdge4D v hν) μ _) 3 _)
    set c := U (mkLink4D (step4D (reflectTimeEdge4D v hν) 3 _) μ _); set d := U (mkLink4D (reflectTimeEdge4D v hν) 3 _)
    rw [show c * b⁻¹ * a⁻¹ * d = d⁻¹ * (a * b * c⁻¹ * d⁻¹)⁻¹ * (d⁻¹)⁻¹ by group, su2TraceM_conj, su2TraceM_inv]
  · change su2TraceM (plaqSU2M_4D (reflectConfig4D U) _) = su2TraceM (plaqSU2M_4D U (reflectPlaq4DFun _))
    simp only [reflectPlaq4DFun, h3, ↓reduceDIte]; dsimp only [plaqSU2M_4D]
    simp only [reflectConfig4D, mkLink4D, hμ3, h3, ↓reduceIte, reflectLink4D_spatial hμ3, reflectLink4D_spatial h3]
    congr 1; congr 1
    · congr 1
      · congr 1; exact congrArg U (mkLink4D_congr (reflectSite4D_step_ne v hμ3 hμ) ν _ _)
      · exact congrArg (fun e => (U e)⁻¹) (mkLink4D_congr (reflectSite4D_step_ne v h3 hν) μ _ _)
theorem wilsonBoltzmannSU2M_4D_reflect (β : ℝ) (U : SU2Config4D (symL4 Lx Ly Lz T)) : wilsonBoltzmannSU2M_4D β (reflectConfig4D U) = wilsonBoltzmannSU2M_4D β U := by
  simp only [wilsonBoltzmannSU2M_4D, wilsonActionSU2M_4D, su2TraceM_plaqSU2M_4D_reflect]; rw [Equiv.sum_comp reflectPlaq4D (fun p => su2TraceM (plaqSU2M_4D U p))]
theorem measurePreserving_reflectConfig4D :
    MeasurePreserving (reflectConfig4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T))
      (su2ConfigMeasure4D (symL4 Lx Ly Lz T)) (su2ConfigMeasure4D (symL4 Lx Ly Lz T)) := by
  have hm := (reflectConfig4D_continuous (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)).measurable; refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs),
    show reflectConfig4D ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun e => if e.1 = 3 then Inv.inv ⁻¹' s (reflectLink4D e) else s (reflectLink4D e)) from by
      ext U; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, reflectConfig4D]
      exact ⟨fun h e => by have h' := h (reflectLink4D e); rw [reflectLink4D_fst, reflectLink4D_invol] at h'; split_ifs at h' ⊢ <;> exact h',
        fun h e => by have h' := h (reflectLink4D e); rw [reflectLink4D_fst, reflectLink4D_invol] at h'; split_ifs at h' ⊢ <;> exact h'⟩, su2ConfigMeasure4D, Measure.pi_pi]
  simp_rw [show ∀ e : SU2Link4D (symL4 Lx Ly Lz T), su2HaarMeasure (if e.1 = 3 then Inv.inv ⁻¹' s (reflectLink4D e) else s (reflectLink4D e)) = su2HaarMeasure (s (reflectLink4D e)) from
    fun e => by split_ifs; exact measurePreserving_inv_su2.measure_preimage (hs _).nullMeasurableSet; rfl]
  exact Equiv.prod_comp reflectLink4D (fun e => su2HaarMeasure (s e))

abbrev isCrossLink4D (e : SU2Link4D (symL4 Lx Ly Lz T)) : Prop := e.1 = 3 ∧ (e.2.1 3).1 = T
abbrev isPosLink4D (e : SU2Link4D (symL4 Lx Ly Lz T)) : Prop := T + 1 ≤ (e.2.1 3).1
abbrev isNegLink4D (e : SU2Link4D (symL4 Lx Ly Lz T)) : Prop := (e.1 ≠ 3 ∧ (e.2.1 3).1 ≤ T) ∨ (e.1 = 3 ∧ (e.2.1 3).1 < T)
private lemma isCrossLink4D_not_pos {e : SU2Link4D (symL4 Lx Ly Lz T)} (h : isCrossLink4D e) : ¬ isPosLink4D e := by rcases h with ⟨_, ht⟩; omega
private lemma isCrossLink4D_not_neg {e : SU2Link4D (symL4 Lx Ly Lz T)} (h : isCrossLink4D e) : ¬ isNegLink4D e := by rcases h with ⟨h3, ht⟩; rintro (⟨hne, _⟩ | ⟨_, hlt⟩) <;> [exact hne h3; omega]
private lemma isPosLink4D_not_neg {e : SU2Link4D (symL4 Lx Ly Lz T)} (h : isPosLink4D e) : ¬ isNegLink4D e := by rintro (⟨_, hle⟩ | ⟨_, hlt⟩) <;> omega
private lemma isNegLink4D_of_not_cross_not_pos {e : SU2Link4D (symL4 Lx Ly Lz T)} (hc : ¬ isCrossLink4D e) (hp : ¬ isPosLink4D e) : isNegLink4D e := by by_cases h3 : e.1 = 3 <;> [right; left] <;> refine ⟨h3, by omega⟩
private lemma isCrossLink4D_reflect_eq {e : SU2Link4D (symL4 Lx Ly Lz T)} (h : isCrossLink4D e) : reflectLink4D e = e := by
  rcases e with ⟨μ, ⟨v, hμ⟩⟩; rcases h with ⟨h3, ht⟩; dsimp at h3 ht; subst h3; rw [reflectLink4D_three]
  refine mkLink4D_congr (funext fun ρ => ?_) 3 _ _; by_cases hρ : ρ = 3
  · subst hρ; apply Fin.ext; simp only [reflectTimeEdge4D_three]; omega
  · simp [reflectTimeEdge4D_ne, hρ]
private lemma isPosLink4D_reflect_iff (e : SU2Link4D (symL4 Lx Ly Lz T)) : isPosLink4D (reflectLink4D e) ↔ isNegLink4D e := by
  rcases e with ⟨μ, ⟨v, hμ⟩⟩; by_cases h3 : μ = 3
  · subst h3; have ht : (v 3).1 < 2 * T + 1 := hμ; rw [reflectLink4D_three]; simp only [isPosLink4D, isNegLink4D, reflectTimeEdge4D_three, ne_eq, not_true_eq_false, false_and, true_and, false_or]; omega
  · have ht := site4D_t_le v; rw [reflectLink4D_spatial h3]; simp only [isPosLink4D, isNegLink4D, reflectSite4D_three, h3, ne_eq, not_false_eq_true, true_and, false_and, or_false]; omega
private lemma isNegLink4D_reflect_iff (e : SU2Link4D (symL4 Lx Ly Lz T)) : isNegLink4D (reflectLink4D e) ↔ isPosLink4D e := by have h := isPosLink4D_reflect_iff (reflectLink4D e); rw [reflectLink4D_invol] at h; exact h.symm
abbrev CrossLink4D (Lx Ly Lz T : ℕ) := { e : SU2Link4D (symL4 Lx Ly Lz T) // isCrossLink4D e }
abbrev PosLink4D (Lx Ly Lz T : ℕ) := { e : SU2Link4D (symL4 Lx Ly Lz T) // isPosLink4D e }
abbrev CrossConfig4D (Lx Ly Lz T : ℕ) := CrossLink4D Lx Ly Lz T → CompactSU 2
abbrev PosConfig4D (Lx Ly Lz T : ℕ) := PosLink4D Lx Ly Lz T → CompactSU 2
def muCross4D (Lx Ly Lz T : ℕ) : Measure (CrossConfig4D Lx Ly Lz T) := Measure.pi fun _ : CrossLink4D Lx Ly Lz T => su2HaarMeasure
def muPos4D (Lx Ly Lz T : ℕ) : Measure (PosConfig4D Lx Ly Lz T) := Measure.pi fun _ : PosLink4D Lx Ly Lz T => su2HaarMeasure
instance : IsProbabilityMeasure (muCross4D Lx Ly Lz T) := by unfold muCross4D; infer_instance
instance : IsProbabilityMeasure (muPos4D Lx Ly Lz T) := by unfold muPos4D; infer_instance

def mergeConfig4D (uC : CrossConfig4D Lx Ly Lz T) (uP uM : PosConfig4D Lx Ly Lz T) : SU2Config4D (symL4 Lx Ly Lz T) := fun e =>
  if hc : isCrossLink4D e then uC ⟨e, hc⟩ else if hp : isPosLink4D e then uP ⟨e, hp⟩
  else let v := uM ⟨reflectLink4D e, (isPosLink4D_reflect_iff e).mpr (isNegLink4D_of_not_cross_not_pos hc hp)⟩; if e.1 = 3 then v⁻¹ else v
private lemma mergeConfig4D_cross (uC : CrossConfig4D Lx Ly Lz T) (uP uM : PosConfig4D Lx Ly Lz T) {e : SU2Link4D (symL4 Lx Ly Lz T)} (hc : isCrossLink4D e) : mergeConfig4D uC uP uM e = uC ⟨e, hc⟩ := by rw [mergeConfig4D, dif_pos hc]
private lemma mergeConfig4D_pos (uC : CrossConfig4D Lx Ly Lz T) (uP uM : PosConfig4D Lx Ly Lz T) {e : SU2Link4D (symL4 Lx Ly Lz T)} (hp : isPosLink4D e) : mergeConfig4D uC uP uM e = uP ⟨e, hp⟩ := by rw [mergeConfig4D, dif_neg (fun h => isCrossLink4D_not_pos h hp), dif_pos hp]
private lemma mergeConfig4D_neg (uC : CrossConfig4D Lx Ly Lz T) (uP uM : PosConfig4D Lx Ly Lz T) {e : SU2Link4D (symL4 Lx Ly Lz T)} (hn : isNegLink4D e) :
    mergeConfig4D uC uP uM e = if e.1 = 3 then (uM ⟨reflectLink4D e, (isPosLink4D_reflect_iff e).mpr hn⟩)⁻¹ else uM ⟨reflectLink4D e, (isPosLink4D_reflect_iff e).mpr hn⟩ := by
  rw [mergeConfig4D, dif_neg (fun h => isCrossLink4D_not_neg h hn), dif_neg (fun h => isPosLink4D_not_neg h hn)]
theorem mergeConfig4D_continuous : Continuous (fun t : CrossConfig4D Lx Ly Lz T × PosConfig4D Lx Ly Lz T × PosConfig4D Lx Ly Lz T => mergeConfig4D t.1 t.2.1 t.2.2) :=
  continuous_pi fun e => by
    unfold mergeConfig4D; split_ifs
    · exact (continuous_apply _).comp continuous_fst
    · exact (continuous_apply _).comp (continuous_fst.comp continuous_snd)
    · exact ((continuous_apply _).comp (continuous_snd.comp continuous_snd)).inv
    · exact (continuous_apply _).comp (continuous_snd.comp continuous_snd)
private lemma mergeConfig4D_pos_continuous : Continuous (fun uP : PosConfig4D Lx Ly Lz T => mergeConfig4D (fun _ => 1) uP (fun _ => 1)) :=
  show Continuous ((fun t : CrossConfig4D Lx Ly Lz T × PosConfig4D Lx Ly Lz T × PosConfig4D Lx Ly Lz T => mergeConfig4D t.1 t.2.1 t.2.2) ∘ fun uP => (fun _ => 1, uP, fun _ => 1)) from
    (mergeConfig4D_continuous (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)).comp (continuous_const.prodMk (continuous_id.prodMk continuous_const))
theorem reflectConfig4D_mergeConfig4D (uC : CrossConfig4D Lx Ly Lz T) (uP uM : PosConfig4D Lx Ly Lz T) :
    reflectConfig4D (mergeConfig4D uC uP uM) = mergeConfig4D (fun e => (uC e)⁻¹) uM uP := by
  funext e; simp only [reflectConfig4D]; by_cases hc : isCrossLink4D e
  · rw [isCrossLink4D_reflect_eq hc, mergeConfig4D_cross _ _ _ hc, mergeConfig4D_cross _ _ _ hc, if_pos hc.1]
  · by_cases hp : isPosLink4D e
    · have hn := (isNegLink4D_reflect_iff e).mpr hp
      rw [mergeConfig4D_neg _ _ _ hn, mergeConfig4D_pos _ _ _ hp, reflectLink4D_fst, show (⟨reflectLink4D (reflectLink4D e), (isPosLink4D_reflect_iff _).mpr hn⟩ : PosLink4D _ _ _ _) = ⟨e, hp⟩ from Subtype.ext (reflectLink4D_invol e)]; split_ifs <;> simp
    · have hn := isNegLink4D_of_not_cross_not_pos hc hp; rw [mergeConfig4D_pos _ _ _ ((isPosLink4D_reflect_iff e).mpr hn), mergeConfig4D_neg _ _ _ hn]

private def linkSplitEquiv4D : (CrossLink4D Lx Ly Lz T ⊕ PosLink4D Lx Ly Lz T ⊕ PosLink4D Lx Ly Lz T) ≃ SU2Link4D (symL4 Lx Ly Lz T) where
  toFun | .inl e => e.1 | .inr (.inl e) => e.1 | .inr (.inr e) => reflectLink4D e.1
  invFun e := if hc : isCrossLink4D e then .inl ⟨e, hc⟩ else if hp : isPosLink4D e then .inr (.inl ⟨e, hp⟩) else .inr (.inr ⟨reflectLink4D e, (isPosLink4D_reflect_iff e).mpr (isNegLink4D_of_not_cross_not_pos hc hp)⟩)
  left_inv
    | .inl ⟨e, hc⟩ => by dsimp only; rw [dif_pos hc]
    | .inr (.inl ⟨e, hp⟩) => by dsimp only; rw [dif_neg (fun h => isCrossLink4D_not_pos h hp), dif_pos hp]
    | .inr (.inr ⟨e, hp⟩) => by have hn := (isNegLink4D_reflect_iff e).mpr hp; dsimp only; rw [dif_neg (fun h => isCrossLink4D_not_neg h hn), dif_neg (fun h => isPosLink4D_not_neg h hn)]; exact congrArg (Sum.inr ∘ Sum.inr) (Subtype.ext (reflectLink4D_invol e))
  right_inv e := by
    dsimp only; by_cases hc : isCrossLink4D e
    · rw [dif_pos hc]
    · by_cases hp : isPosLink4D e
      · rw [dif_neg hc, dif_pos hp]
      · rw [dif_neg hc, dif_neg hp]; exact reflectLink4D_invol e
theorem measurePreserving_mergeConfig4D :
    MeasurePreserving (fun t : CrossConfig4D Lx Ly Lz T × PosConfig4D Lx Ly Lz T × PosConfig4D Lx Ly Lz T => mergeConfig4D t.1 t.2.1 t.2.2)
      ((muCross4D Lx Ly Lz T).prod ((muPos4D Lx Ly Lz T).prod (muPos4D Lx Ly Lz T))) (su2ConfigMeasure4D (symL4 Lx Ly Lz T)) := by
  have hm := (mergeConfig4D_continuous (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)).measurable; refine ⟨hm, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply hm (MeasurableSet.univ_pi hs)]
  let sM : PosLink4D Lx Ly Lz T → Set (CompactSU 2) := fun e => if e.1.1 = 3 then Inv.inv ⁻¹' s (reflectLink4D e.1) else s (reflectLink4D e.1)
  have hpre : (fun t : CrossConfig4D Lx Ly Lz T × PosConfig4D Lx Ly Lz T × PosConfig4D Lx Ly Lz T => mergeConfig4D t.1 t.2.1 t.2.2) ⁻¹' (Set.univ.pi s) =
      (Set.univ.pi fun e : CrossLink4D Lx Ly Lz T => s e.1) ×ˢ ((Set.univ.pi fun e : PosLink4D Lx Ly Lz T => s e.1) ×ˢ (Set.univ.pi sM)) := by
    ext ⟨uC, uP, uM⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_prod, sM]
    refine ⟨fun h => ⟨fun e => by simpa [mergeConfig4D_cross _ _ _ e.2] using h e.1, fun e => by simpa [mergeConfig4D_pos _ _ _ e.2] using h e.1, fun e => ?_⟩, fun ⟨hC, hP, hM⟩ e => ?_⟩
    · have hn := (isNegLink4D_reflect_iff e.1).mpr e.2; have h' := h (reflectLink4D e.1)
      rw [mergeConfig4D_neg _ _ _ hn, reflectLink4D_fst, show (⟨reflectLink4D (reflectLink4D e.1), (isPosLink4D_reflect_iff _).mpr hn⟩ : PosLink4D _ _ _ _) = e from Subtype.ext (reflectLink4D_invol e.1)] at h'; split_ifs at h' ⊢ <;> exact h'
    · by_cases hc : isCrossLink4D e
      · rw [mergeConfig4D_cross _ _ _ hc]; exact hC ⟨e, hc⟩
      · by_cases hp : isPosLink4D e
        · rw [mergeConfig4D_pos _ _ _ hp]; exact hP ⟨e, hp⟩
        · have hn := isNegLink4D_of_not_cross_not_pos hc hp; rw [mergeConfig4D_neg _ _ _ hn]
          have h' := hM ⟨reflectLink4D e, (isPosLink4D_reflect_iff e).mpr hn⟩; rw [reflectLink4D_fst, reflectLink4D_invol] at h'; split_ifs at h' ⊢ <;> exact h'
  rw [hpre, Measure.prod_prod, Measure.prod_prod, muCross4D, muPos4D, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
  simp_rw [show ∀ e : PosLink4D Lx Ly Lz T, su2HaarMeasure (sM e) = su2HaarMeasure (s (reflectLink4D e.1)) from
    fun e => by simp only [sM]; split_ifs; exact measurePreserving_inv_su2.measure_preimage (hs _).nullMeasurableSet; rfl]
  rw [← Equiv.prod_comp (linkSplitEquiv4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)), Fintype.prod_sum_type, Fintype.prod_sum_type]; rfl

abbrev isCrossPlaq4D (p : Plaq4D (symL4 Lx Ly Lz T)) : Prop := p.1.1.2 = 3 ∧ (p.2.1 3).1 = T
abbrev isPosPlaq4D (p : Plaq4D (symL4 Lx Ly Lz T)) : Prop := T + 1 ≤ (p.2.1 3).1
abbrev isNegPlaq4D (p : Plaq4D (symL4 Lx Ly Lz T)) : Prop := (p.1.1.2 ≠ 3 ∧ (p.2.1 3).1 ≤ T) ∨ (p.1.1.2 = 3 ∧ (p.2.1 3).1 < T)
abbrev CrossPlaq4D (Lx Ly Lz T : ℕ) := { p : Plaq4D (symL4 Lx Ly Lz T) // isCrossPlaq4D p }
private lemma isPosPlaq4D_reflect_iff (p : Plaq4D (symL4 Lx Ly Lz T)) : isPosPlaq4D (reflectPlaq4D p) ↔ isNegPlaq4D p := by
  rcases p with ⟨⟨⟨μ, ν⟩, hμν⟩, ⟨v, hμ, hν⟩⟩; dsimp only at hμ hν; by_cases h3 : ν = 3
  · subst h3; have ht : (v 3).1 < 2 * T + 1 := hν; change isPosPlaq4D (reflectPlaq4DFun _) ↔ _; unfold reflectPlaq4DFun; dsimp only; rw [dif_pos rfl]
    simp only [isPosPlaq4D, isNegPlaq4D, reflectTimeEdge4D_three, ne_eq, not_true_eq_false, false_and, true_and, false_or]; omega
  · have ht := site4D_t_le v; change isPosPlaq4D (reflectPlaq4DFun _) ↔ _; unfold reflectPlaq4DFun; dsimp only; rw [dif_neg h3]
    simp only [isPosPlaq4D, isNegPlaq4D, reflectSite4D_three, h3, ne_eq, not_false_eq_true, true_and, false_and, or_false]; omega
private lemma isNegPlaq4D_reflect_iff (p : Plaq4D (symL4 Lx Ly Lz T)) : isNegPlaq4D (reflectPlaq4D p) ↔ isPosPlaq4D p := by
  have h := isPosPlaq4D_reflect_iff (reflectPlaq4D p); have hi : reflectPlaq4D (reflectPlaq4D p) = p := reflectPlaq4D.left_inv p; rw [hi] at h; exact h.symm
private lemma plaq4D_trichotomy_sum (f : Plaq4D (symL4 Lx Ly Lz T) → ℝ) (p : Plaq4D (symL4 Lx Ly Lz T)) :
    f p = (if isCrossPlaq4D p then f p else 0) + (if isPosPlaq4D p then f p else 0) + (if isNegPlaq4D p then f p else 0) := by
  dsimp only [isCrossPlaq4D, isPosPlaq4D, isNegPlaq4D]; by_cases h3 : p.1.1.2 = 3
  · rcases lt_trichotomy (p.2.1 3).1 T with hlt | heq | hgt
    · simp [h3, hlt, show (p.2.1 3).1 ≠ T by omega, show ¬ T + 1 ≤ (p.2.1 3).1 by omega]
    · simp [h3, heq]
    · simp [h3, show (p.2.1 3).1 ≠ T by omega, show T + 1 ≤ (p.2.1 3).1 by omega, show ¬ (p.2.1 3).1 < T by omega]
  · by_cases hle : (p.2.1 3).1 ≤ T <;> [simp [h3, hle, show ¬ T + 1 ≤ (p.2.1 3).1 by omega]; simp [h3, hle, show T + 1 ≤ (p.2.1 3).1 by omega]]
private lemma plaqSU2M_4D_congr_pos {U₁ U₂ : SU2Config4D (symL4 Lx Ly Lz T)} (h : ∀ e, isPosLink4D e → U₁ e = U₂ e) {p : Plaq4D (symL4 Lx Ly Lz T)} (hp : isPosPlaq4D p) :
    plaqSU2M_4D U₁ p = plaqSU2M_4D U₂ p := by
  rcases p with ⟨⟨⟨μ, ν⟩, hμν⟩, ⟨v, hμ, hν⟩⟩; dsimp only at hμ hν; have hμ3 : μ ≠ 3 := fin4_ne_three_of_lt hμν; have ht : T + 1 ≤ (v 3).1 := hp
  have hp2 : isPosLink4D (mkLink4D (step4D v μ hμ) ν (by rw [step4D_apply_ne _ _ (ne_of_gt hμν)]; exact hν)) := by show T + 1 ≤ (step4D v μ hμ 3).1; rw [step4D_apply_ne _ _ hμ3.symm]; exact ht
  have hp3 : isPosLink4D (mkLink4D (step4D v ν hν) μ (by rw [step4D_apply_ne _ _ (ne_of_lt hμν)]; exact hμ)) := by
    show T + 1 ≤ (step4D v ν hν 3).1; by_cases hν3 : ν = 3
    · subst hν3; simp [step4D_apply_self]; omega
    · rw [step4D_apply_ne _ _ (Ne.symm hν3)]; exact ht
  dsimp only [plaqSU2M_4D]; rw [h _ ht, h _ hp2, h _ hp3, h _ ht]

def posAction4D (uP : PosConfig4D Lx Ly Lz T) : ℝ := ∑ p : Plaq4D (symL4 Lx Ly Lz T), if isPosPlaq4D p then su2TraceM (plaqSU2M_4D (mergeConfig4D (fun _ => 1) uP (fun _ => 1)) p) else 0
def posWeight4D (β : ℝ) (uP : PosConfig4D Lx Ly Lz T) : ℝ := Real.exp ((β / 2) * posAction4D uP)
theorem posWeight4D_continuous (β : ℝ) : Continuous (posWeight4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) β) :=
  Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ => by
    split_ifs
    · exact su2TraceM_continuous.comp ((plaqSU2M_4D_continuous p).comp mergeConfig4D_pos_continuous)
    · exact continuous_const))
private lemma crossPlaq_t_lt (p : CrossPlaq4D Lx Ly Lz T) : (p.1.2.1 3).1 < symL4 Lx Ly Lz T 3 := by rw [p.2.2]; show T < 2 * T + 1; omega
def crossPlaqTopLink (p : CrossPlaq4D Lx Ly Lz T) : PosLink4D Lx Ly Lz T :=
  ⟨mkLink4D (step4D p.1.2.1 3 (crossPlaq_t_lt p)) p.1.1.1.1 (by rw [step4D_apply_ne _ _ (fin4_ne_three_of_lt p.1.1.2)]; exact p.1.2.2.1),
   by show T + 1 ≤ (step4D p.1.2.1 3 (crossPlaq_t_lt p) 3).1; rw [step4D_apply_self]; dsimp; rw [p.2.2]⟩
def crossPlaqLeftLink (p : CrossPlaq4D Lx Ly Lz T) : CrossLink4D Lx Ly Lz T := ⟨mkLink4D p.1.2.1 3 (crossPlaq_t_lt p), ⟨rfl, p.2.2⟩⟩
def crossPlaqRightLink (p : CrossPlaq4D Lx Ly Lz T) : CrossLink4D Lx Ly Lz T :=
  ⟨mkLink4D (step4D p.1.2.1 p.1.1.1.1 p.1.2.2.1) 3 (by rw [step4D_apply_ne _ _ (fin4_ne_three_of_lt p.1.1.2).symm]; exact crossPlaq_t_lt p),
   ⟨rfl, by simp [mkLink4D, step4D_apply_ne _ _ (fin4_ne_three_of_lt p.1.1.2).symm, p.2.2]⟩⟩
private lemma plaqSU2M_4D_merge_cross (uC : CrossConfig4D Lx Ly Lz T) (uP uM : PosConfig4D Lx Ly Lz T) (p : CrossPlaq4D Lx Ly Lz T) :
    plaqSU2M_4D (mergeConfig4D uC uP uM) p.1 = uM (crossPlaqTopLink p) * uC (crossPlaqRightLink p) * (uP (crossPlaqTopLink p))⁻¹ * (uC (crossPlaqLeftLink p))⁻¹ := by
  rcases p with ⟨⟨⟨⟨μ, ν⟩, hμν⟩, ⟨v, hμ, hν⟩⟩, ⟨hν3, ht⟩⟩; dsimp only at hν3 ht; subst hν3; have hμ3 : μ ≠ 3 := fin4_ne_three_of_lt hμν
  have hn1 : isNegLink4D (mkLink4D v μ hμ) := Or.inl ⟨hμ3, by show (v 3).1 ≤ T; omega⟩
  have hL : isCrossLink4D (mkLink4D v 3 hν) := ⟨rfl, ht⟩
  have hR : isCrossLink4D (mkLink4D (step4D v μ hμ) 3 (by rw [step4D_apply_ne _ _ hμ3.symm]; exact hν)) := ⟨rfl, by simp [mkLink4D, step4D_apply_ne _ _ hμ3.symm, ht]⟩
  have hT : isPosLink4D (mkLink4D (step4D v 3 hν) μ (by rw [step4D_apply_ne _ _ hμ3]; exact hμ)) := by show T + 1 ≤ (step4D v 3 hν 3).1; rw [step4D_apply_self]; dsimp; omega
  have hTop : reflectLink4D (mkLink4D v μ hμ) = (crossPlaqTopLink ⟨⟨⟨(μ, 3), hμν⟩, ⟨v, hμ, hν⟩⟩, ⟨rfl, ht⟩⟩).1 := by
    rw [mkLink4D, reflectLink4D_spatial hμ3]; refine mkLink4D_congr (funext fun ρ => ?_) μ _ _
    by_cases hρ : ρ = 3
    · subst hρ; apply Fin.ext; simp [step4D_apply_self, reflectSite4D_three, ht]; omega
    · simp [step4D_apply_ne _ _ hρ, reflectSite4D_ne, hρ]
  dsimp only [plaqSU2M_4D]; rw [mergeConfig4D_neg _ _ _ hn1, mergeConfig4D_cross _ _ _ hR, mergeConfig4D_pos _ _ _ hT, mergeConfig4D_cross _ _ _ hL]; simp only [mkLink4D, hμ3, ↓reduceIte]
  rw [show (⟨reflectLink4D ⟨μ, ⟨v, hμ⟩⟩, (isPosLink4D_reflect_iff _).mpr hn1⟩ : PosLink4D _ _ _ _) = crossPlaqTopLink ⟨⟨⟨(μ, 3), hμν⟩, ⟨v, hμ, hν⟩⟩, ⟨rfl, ht⟩⟩ from Subtype.ext hTop]; rfl

theorem wilsonBoltzmannSU2M_4D_split (β : ℝ) (uC : CrossConfig4D Lx Ly Lz T) (uP uM : PosConfig4D Lx Ly Lz T) :
    wilsonBoltzmannSU2M_4D β (mergeConfig4D uC uP uM) = posWeight4D β uP * posWeight4D β uM *
      ∏ p : CrossPlaq4D Lx Ly Lz T, Real.exp ((β / 2) * su2TraceM (uM (crossPlaqTopLink p) * uC (crossPlaqRightLink p) * (uP (crossPlaqTopLink p))⁻¹ * (uC (crossPlaqLeftLink p))⁻¹)) := by
  have hAct : wilsonActionSU2M_4D (mergeConfig4D uC uP uM) = posAction4D uP + posAction4D uM +
      ∑ p : CrossPlaq4D Lx Ly Lz T, su2TraceM (uM (crossPlaqTopLink p) * uC (crossPlaqRightLink p) * (uP (crossPlaqTopLink p))⁻¹ * (uC (crossPlaqLeftLink p))⁻¹) := by
    unfold wilsonActionSU2M_4D
    have hTri : (∑ p : Plaq4D (symL4 Lx Ly Lz T), su2TraceM (plaqSU2M_4D (mergeConfig4D uC uP uM) p)) =
        (∑ p, if isCrossPlaq4D p then su2TraceM (plaqSU2M_4D (mergeConfig4D uC uP uM) p) else 0) +
        (∑ p, if isPosPlaq4D p then su2TraceM (plaqSU2M_4D (mergeConfig4D uC uP uM) p) else 0) +
        (∑ p, if isNegPlaq4D p then su2TraceM (plaqSU2M_4D (mergeConfig4D uC uP uM) p) else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun p _ => plaq4D_trichotomy_sum (fun q => su2TraceM (plaqSU2M_4D (mergeConfig4D uC uP uM) q)) p
    have hPos : (∑ p, if isPosPlaq4D p then su2TraceM (plaqSU2M_4D (mergeConfig4D uC uP uM) p) else 0) = posAction4D uP :=
      Finset.sum_congr rfl fun p _ => by
        split_ifs with hp
        · rw [plaqSU2M_4D_congr_pos (U₂ := mergeConfig4D (fun _ => 1) uP (fun _ => 1)) (fun e he => by rw [mergeConfig4D_pos _ _ _ he, mergeConfig4D_pos _ _ _ he]) hp]
        · rfl
    have hNeg : (∑ p, if isNegPlaq4D p then su2TraceM (plaqSU2M_4D (mergeConfig4D uC uP uM) p) else 0) = posAction4D uM := by
      rw [← Equiv.sum_comp (reflectPlaq4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T))]; refine Finset.sum_congr rfl fun p _ => ?_; simp only [isNegPlaq4D_reflect_iff]
      split_ifs with hp
      · rw [← su2TraceM_plaqSU2M_4D_reflect, reflectConfig4D_mergeConfig4D, plaqSU2M_4D_congr_pos (U₂ := mergeConfig4D (fun _ => 1) uM (fun _ => 1)) (fun e he => by rw [mergeConfig4D_pos _ _ _ he, mergeConfig4D_pos _ _ _ he]) hp]
      · rfl
    have hCross : (∑ p, if isCrossPlaq4D p then su2TraceM (plaqSU2M_4D (mergeConfig4D uC uP uM) p) else 0) =
        ∑ p : CrossPlaq4D Lx Ly Lz T, su2TraceM (uM (crossPlaqTopLink p) * uC (crossPlaqRightLink p) * (uP (crossPlaqTopLink p))⁻¹ * (uC (crossPlaqLeftLink p))⁻¹) := by
      rw [← Finset.sum_filter]; symm; rw [Finset.sum_subtype (Finset.univ.filter isCrossPlaq4D) (p := isCrossPlaq4D) (fun _ => by simp) (fun p => su2TraceM (plaqSU2M_4D (mergeConfig4D uC uP uM) p))]
      exact Finset.sum_congr rfl fun p _ => by rw [plaqSU2M_4D_merge_cross]
    rw [hTri, hPos, hNeg, hCross]; ring
  rw [wilsonBoltzmannSU2M_4D, hAct, ← Real.exp_sum, ← Finset.mul_sum, posWeight4D, posWeight4D, mul_add, mul_add, Real.exp_add, Real.exp_add]
theorem wilsonBoltzmannSU2M_4D_temporal_gauge_factorization (β : ℝ) (uP uM : PosConfig4D Lx Ly Lz T) :
    wilsonBoltzmannSU2M_4D β (mergeConfig4D (fun _ => 1) uP uM) = posWeight4D β uP * posWeight4D β uM *
      ∏ p : CrossPlaq4D Lx Ly Lz T, Real.exp ((β / 2) * su2TraceM (uP (crossPlaqTopLink p) * (uM (crossPlaqTopLink p))⁻¹)) := by
  rw [wilsonBoltzmannSU2M_4D_split]; congr 1; exact Finset.prod_congr rfl fun p _ => by rw [mul_one, inv_one, mul_one, ← su2TraceM_inv, mul_inv_rev, inv_inv]

def crossLinkOf (v : Site4D (symL4 Lx Ly Lz T)) : CrossLink4D Lx Ly Lz T :=
  ⟨mkLink4D (Function.update v 3 ⟨T, by show T < 2 * T + 2; omega⟩) 3 (by simp only [Function.update_self]; show T < 2 * T + 1; omega), ⟨rfl, by simp [mkLink4D]⟩⟩
def spatialGaugeActPos (g : CrossConfig4D Lx Ly Lz T) (u : PosConfig4D Lx Ly Lz T) : PosConfig4D Lx Ly Lz T := fun e => g (crossLinkOf (linkSrc4D e.1)) * u e * (g (crossLinkOf (linkDst4D e.1)))⁻¹
private lemma spatialGaugeActPos_inv (g : CrossConfig4D Lx Ly Lz T) (u : PosConfig4D Lx Ly Lz T) : spatialGaugeActPos g (spatialGaugeActPos (fun e => (g e)⁻¹) u) = u := by funext e; simp only [spatialGaugeActPos]; group
private lemma spatialGaugeActPos_inv_continuous {X : Type*} [TopologicalSpace X] {g : X → CrossConfig4D Lx Ly Lz T} {w : X → PosConfig4D Lx Ly Lz T} (hg : Continuous g) (hw : Continuous w) :
    Continuous (fun x => spatialGaugeActPos (fun e => (g x e)⁻¹) (w x)) :=
  continuous_pi fun e => ((((continuous_apply _).comp hg).inv).mul ((continuous_apply e).comp hw)).mul (((continuous_apply _).comp hg).inv.inv)
private lemma measurePreserving_spatialGaugeActPos (g : CrossConfig4D Lx Ly Lz T) : MeasurePreserving (spatialGaugeActPos g) (muPos4D Lx Ly Lz T) (muPos4D Lx Ly Lz T) :=
  measurePreserving_pi_coordwise (fun (e : PosLink4D Lx Ly Lz T) u => g (crossLinkOf (linkSrc4D e.1)) * u * (g (crossLinkOf (linkDst4D e.1)))⁻¹) fun _ => measurePreserving_left_right_mul_su2 _ _
private lemma posAction4D_spatialGaugeActPos (g : CrossConfig4D Lx Ly Lz T) (u : PosConfig4D Lx Ly Lz T) : posAction4D (spatialGaugeActPos g u) = posAction4D u := by
  let g4 : Site4D (symL4 Lx Ly Lz T) → CompactSU 2 := fun v => g (crossLinkOf v); refine Finset.sum_congr rfl fun p _ => ?_; split_ifs with hp
  · rw [plaqSU2M_4D_congr_pos (U₂ := su2GaugeActM4D g4 (mergeConfig4D (fun _ => 1) u (fun _ => 1))) (fun e he => by rw [su2GaugeActM4D, mergeConfig4D_pos _ _ _ he, mergeConfig4D_pos _ _ _ he]; rfl) hp, plaqSU2M_4D_gauge_covariant, su2TraceM_conj]
  · rfl
private lemma crossPlaq_gauge_trace (g h : CrossConfig4D Lx Ly Lz T) (uP uM : PosConfig4D Lx Ly Lz T) (p : CrossPlaq4D Lx Ly Lz T) :
    su2TraceM (uM (crossPlaqTopLink p) * ((g (crossPlaqRightLink p))⁻¹ * h (crossPlaqRightLink p)) * (uP (crossPlaqTopLink p))⁻¹ * ((g (crossPlaqLeftLink p))⁻¹ * h (crossPlaqLeftLink p))⁻¹) =
    su2TraceM (spatialGaugeActPos g uM (crossPlaqTopLink p) * (spatialGaugeActPos h uP (crossPlaqTopLink p))⁻¹) := by
  have hμ3 : p.1.1.1.1 ≠ 3 := fin4_ne_three_of_lt p.1.1.2
  have hSrc : crossLinkOf (linkSrc4D (crossPlaqTopLink p).1) = crossPlaqLeftLink p := by
    apply Subtype.ext; refine mkLink4D_congr (funext fun ρ => ?_) 3 _ _; by_cases hρ : ρ = 3
    · subst hρ; apply Fin.ext; simp [p.2.2]
    · simp only [Function.update_of_ne hρ, linkSrc4D, crossPlaqTopLink, mkLink4D, step4D_apply_ne _ _ hρ]
  have hDst : crossLinkOf (linkDst4D (crossPlaqTopLink p).1) = crossPlaqRightLink p := by
    apply Subtype.ext; refine mkLink4D_congr (funext fun ρ => ?_) 3 _ _; by_cases hρ : ρ = 3
    · subst hρ; apply Fin.ext; simp [step4D_apply_ne _ _ hμ3.symm, p.2.2]
    · simp only [Function.update_of_ne hρ, linkDst4D, crossPlaqTopLink, mkLink4D]
      by_cases hρμ : ρ = p.1.1.1.1
      · subst hρμ; apply Fin.ext; simp only [step4D, Function.update_self, Function.update_of_ne hμ3]
      · simp only [step4D, Function.update_of_ne hρμ, Function.update_of_ne hρ]
  simp only [spatialGaugeActPos, hSrc, hDst]; set gl := g (crossPlaqLeftLink p); rw [← su2TraceM_conj gl]; congr 1; group

def SupportedInPosHalf4D (F : SU2Config4D (symL4 Lx Ly Lz T) → ℝ) : Prop := ∀ uC₁ uC₂ uP uM₁ uM₂, F (mergeConfig4D uC₁ uP uM₁) = F (mergeConfig4D uC₂ uP uM₂)
def osExpectSU2_4D (β : ℝ) (F G : SU2Config4D (symL4 Lx Ly Lz T) → ℝ) : ℝ :=
  (∫ U, wilsonBoltzmannSU2M_4D β U * F (reflectConfig4D U) * G U ∂(su2ConfigMeasure4D (symL4 Lx Ly Lz T))) / partitionFn4D (symL4 Lx Ly Lz T) β
theorem osExpectSU2_4D_symm (β : ℝ) {F G : SU2Config4D (symL4 Lx Ly Lz T) → ℝ} (hF : Continuous F) (hG : Continuous G) : osExpectSU2_4D β F G = osExpectSU2_4D β G F := by
  unfold osExpectSU2_4D; congr 1
  have hc : Continuous (fun U : SU2Config4D (symL4 Lx Ly Lz T) => wilsonBoltzmannSU2M_4D β U * F (reflectConfig4D U) * G U) := ((wilsonBoltzmannSU2M_4D_continuous β).mul (hF.comp reflectConfig4D_continuous)).mul hG
  rw [← mp_integral_comp (measurePreserving_reflectConfig4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)) hc]
  exact integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only; rw [wilsonBoltzmannSU2M_4D_reflect, reflectConfig4D_invol]; ring)
theorem osExpectSU2_4D_const_one (β : ℝ) : osExpectSU2_4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T) β (fun _ => 1) (fun _ => 1) = 1 := by
  unfold osExpectSU2_4D; simp only [mul_one]; exact div_self (ne_of_gt (partitionFn4D_pos (symL4 Lx Ly Lz T) β))
private lemma continuous_parametric_compact {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [FirstCountableTopology X] [CompactSpace X] [CompactSpace Y]
    [SecondCountableTopology Y] [MeasurableSpace Y] [BorelSpace Y] {μ : Measure Y} [IsFiniteMeasure μ] {f : X → Y → ℝ} (hf : Continuous (fun p : X × Y => f p.1 p.2)) : Continuous (fun x => ∫ y, f x y ∂μ) := by
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hf.continuousOn
  exact continuous_of_dominated (fun _ => (hf.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (fun x => Filter.Eventually.of_forall fun y => hB (x, y) (Set.mem_univ _)) (integrable_const B) (Filter.Eventually.of_forall fun _ => hf.comp (continuous_id.prodMk continuous_const))
private def crossKernel4D (β : ℝ) (wM wP : PosConfig4D Lx Ly Lz T) : ℝ :=
  Real.exp (β * ∑ a : CrossPlaq4D Lx Ly Lz T × Fin 4, mat2ToE4 (wM (crossPlaqTopLink a.1)).1 a.2 * mat2ToE4 (wP (crossPlaqTopLink a.1)).1 a.2)
private lemma crossKernel4D_eq_prod (β : ℝ) (wM wP : PosConfig4D Lx Ly Lz T) :
    (∏ p : CrossPlaq4D Lx Ly Lz T, Real.exp ((β / 2) * su2TraceM (wM (crossPlaqTopLink p) * (wP (crossPlaqTopLink p))⁻¹))) = crossKernel4D β wM wP := by
  rw [← Real.exp_sum]; unfold crossKernel4D; congr 1
  simp_rw [su2TraceM_mul_inv_eq_two_inner, show ∀ x : ℝ, (β / 2) * (2 * x) = β * x from fun _ => by ring, ← Finset.mul_sum, Fintype.sum_prod_type]
private def osPosAvg (F : SU2Config4D (symL4 Lx Ly Lz T) → ℝ) (w : PosConfig4D Lx Ly Lz T) : ℝ :=
  ∫ g, F (mergeConfig4D (fun _ => 1) (spatialGaugeActPos (fun e => (g e)⁻¹) w) (fun _ => 1)) ∂(muCross4D Lx Ly Lz T)

/-- **4D Non-Abelian `SU(2)` Osterwalder–Schrader Reflection Positivity** for every `β ≥ 0` and every
continuous observable `F` supported strictly on the positive-time half-lattice (`t ≥ T + 1`). -/
theorem su2_4d_os_reflection_positivity {β : ℝ} (hβ : 0 ≤ β) {F : SU2Config4D (symL4 Lx Ly Lz T) → ℝ} (hF_cont : Continuous F) (hF_supp : SupportedInPosHalf4D F) :
    0 ≤ osExpectSU2_4D β F F := by
  refine div_nonneg ?_ (partitionFn4D_pos (symL4 Lx Ly Lz T) β).le
  set μC := muCross4D Lx Ly Lz T; set μP := muPos4D Lx Ly Lz T
  have hobs_cont : Continuous (fun U : SU2Config4D (symL4 Lx Ly Lz T) => wilsonBoltzmannSU2M_4D β U * F (reflectConfig4D U) * F U) := ((wilsonBoltzmannSU2M_4D_continuous β).mul (hF_cont.comp reflectConfig4D_continuous)).mul hF_cont
  have hraw_cont : Continuous (fun t : CrossConfig4D Lx Ly Lz T × PosConfig4D Lx Ly Lz T × PosConfig4D Lx Ly Lz T => wilsonBoltzmannSU2M_4D β (mergeConfig4D t.1 t.2.1 t.2.2) * F (reflectConfig4D (mergeConfig4D t.1 t.2.1 t.2.2)) * F (mergeConfig4D t.1 t.2.1 t.2.2)) := hobs_cont.comp mergeConfig4D_continuous
  let inner : CrossConfig4D Lx Ly Lz T → ℝ := fun uC => ∫ p : PosConfig4D Lx Ly Lz T × PosConfig4D Lx Ly Lz T, wilsonBoltzmannSU2M_4D β (mergeConfig4D uC p.1 p.2) * F (reflectConfig4D (mergeConfig4D uC p.1 p.2)) * F (mergeConfig4D uC p.1 p.2) ∂(μP.prod μP)
  have hstep1 : (∫ U, wilsonBoltzmannSU2M_4D β U * F (reflectConfig4D U) * F U ∂(su2ConfigMeasure4D (symL4 Lx Ly Lz T))) = ∫ g, ∫ h, inner (fun e => (g e)⁻¹ * h e) ∂μC ∂μC := by
    rw [← mp_integral_comp (measurePreserving_mergeConfig4D (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)) hobs_cont, integral_prod _ (integrable_of_continuous_compact hraw_cont)]
    have hconst : ∀ g : CrossConfig4D Lx Ly Lz T, (∫ h, inner (fun e => (g e)⁻¹ * h e) ∂μC) = ∫ uC, inner uC ∂μC := fun g =>
      mp_integral_comp (measurePreserving_pi_coordwise (fun (e : CrossLink4D Lx Ly Lz T) u => (g e)⁻¹ * u) fun e => measurePreserving_mul_left su2HaarMeasure (g e)⁻¹) (continuous_parametric_compact hraw_cont)
    simp_rw [hconst]; simp [inner, μC, μP]
  let fPos : PosConfig4D Lx Ly Lz T → ℝ := fun uP => F (mergeConfig4D (fun _ => 1) uP (fun _ => 1))
  let G4 : (CrossConfig4D Lx Ly Lz T × CrossConfig4D Lx Ly Lz T) × (PosConfig4D Lx Ly Lz T × PosConfig4D Lx Ly Lz T) → ℝ := fun p =>
    (posWeight4D β p.2.1 * fPos (spatialGaugeActPos (fun e => (p.1.1 e)⁻¹) p.2.1)) * (posWeight4D β p.2.2 * fPos (spatialGaugeActPos (fun e => (p.1.2 e)⁻¹) p.2.2)) * crossKernel4D β p.2.1 p.2.2
  have hKc : Continuous (fun p : PosConfig4D Lx Ly Lz T × PosConfig4D Lx Ly Lz T => crossKernel4D β p.1 p.2) :=
    Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun a _ => ((continuous_mat2ToE4_coord a.2).comp ((continuous_apply (crossPlaqTopLink a.1)).comp continuous_fst)).mul ((continuous_mat2ToE4_coord a.2).comp ((continuous_apply (crossPlaqTopLink a.1)).comp continuous_snd))))
  have hG4_int : Integrable G4 ((μC.prod μC).prod (μP.prod μP)) := integrable_of_continuous_compact <|
    ((((posWeight4D_continuous β).comp (continuous_fst.comp continuous_snd)).mul (hF_cont.comp ((mergeConfig4D_pos_continuous (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)).comp (spatialGaugeActPos_inv_continuous (continuous_fst.comp continuous_fst) (continuous_fst.comp continuous_snd))))).mul
     (((posWeight4D_continuous β).comp (continuous_snd.comp continuous_snd)).mul (hF_cont.comp ((mergeConfig4D_pos_continuous (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)).comp (spatialGaugeActPos_inv_continuous (continuous_snd.comp continuous_fst) (continuous_snd.comp continuous_snd)))))).mul (hKc.comp continuous_snd)
  have hshift : ∀ g h : CrossConfig4D Lx Ly Lz T, inner (fun e => (g e)⁻¹ * h e) = ∫ w, G4 ((g, h), w) ∂(μP.prod μP) := fun g h => by
    have hprod_mp := ((measurePreserving_spatialGaugeActPos (fun e => (h e)⁻¹)).prod (measurePreserving_spatialGaugeActPos (fun e => (g e)⁻¹))).comp (Measure.measurePreserving_swap (μ := muPos4D Lx Ly Lz T) (ν := muPos4D Lx Ly Lz T))
    have hraw_slice : Continuous (fun p : PosConfig4D Lx Ly Lz T × PosConfig4D Lx Ly Lz T => wilsonBoltzmannSU2M_4D β (mergeConfig4D (fun e => (g e)⁻¹ * h e) p.1 p.2) * F (reflectConfig4D (mergeConfig4D (fun e => (g e)⁻¹ * h e) p.1 p.2)) * F (mergeConfig4D (fun e => (g e)⁻¹ * h e) p.1 p.2)) :=
      hobs_cont.comp (show Continuous ((fun t : CrossConfig4D Lx Ly Lz T × PosConfig4D Lx Ly Lz T × PosConfig4D Lx Ly Lz T => mergeConfig4D t.1 t.2.1 t.2.2) ∘ fun p => (fun e => (g e)⁻¹ * h e, p)) from (mergeConfig4D_continuous (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)).comp (continuous_const.prodMk continuous_id))
    dsimp only [inner]; rw [← mp_integral_comp hprod_mp hraw_slice]; refine integral_congr_ae (Filter.Eventually.of_forall fun ⟨wM, wP⟩ => ?_)
    set uM := spatialGaugeActPos (fun e => (g e)⁻¹) wM; set uP := spatialGaugeActPos (fun e => (h e)⁻¹) wP
    change wilsonBoltzmannSU2M_4D β (mergeConfig4D (fun e => (g e)⁻¹ * h e) uP uM) * F (reflectConfig4D (mergeConfig4D (fun e => (g e)⁻¹ * h e) uP uM)) * F (mergeConfig4D (fun e => (g e)⁻¹ * h e) uP uM) = (posWeight4D β wM * fPos uM) * (posWeight4D β wP * fPos uP) * crossKernel4D β wM wP
    rw [wilsonBoltzmannSU2M_4D_split, reflectConfig4D_mergeConfig4D, hF_supp (fun e => ((g e)⁻¹ * h e)⁻¹) (fun _ => 1) uM uP (fun _ => 1), hF_supp (fun e => (g e)⁻¹ * h e) (fun _ => 1) uP uM (fun _ => 1),
      show posWeight4D β uM = posWeight4D β wM from by simp only [uM, posWeight4D, posAction4D_spatialGaugeActPos], show posWeight4D β uP = posWeight4D β wP from by simp only [uP, posWeight4D, posAction4D_spatialGaugeActPos],
      show (∏ p : CrossPlaq4D Lx Ly Lz T, Real.exp ((β / 2) * su2TraceM (uM (crossPlaqTopLink p) * ((g (crossPlaqRightLink p))⁻¹ * h (crossPlaqRightLink p)) * (uP (crossPlaqTopLink p))⁻¹ * ((g (crossPlaqLeftLink p))⁻¹ * h (crossPlaqLeftLink p))⁻¹))) = crossKernel4D β wM wP from by
        rw [← crossKernel4D_eq_prod]; exact Finset.prod_congr rfl fun p _ => by rw [crossPlaq_gauge_trace]; simp only [uM, uP, spatialGaugeActPos_inv]]
    dsimp only [fPos]; ring
  have hnum : (∫ U, wilsonBoltzmannSU2M_4D β U * F (reflectConfig4D U) * F U ∂(su2ConfigMeasure4D (symL4 Lx Ly Lz T))) =
      ∫ wM, ∫ wP, (posWeight4D β wM * osPosAvg F wM) * (posWeight4D β wP * osPosAvg F wP) * crossKernel4D β wM wP ∂μP ∂μP := by
    rw [hstep1]; simp_rw [hshift]; rw [← integral_prod (fun gh => ∫ w, G4 (gh, w) ∂(μP.prod μP)) hG4_int.integral_prod_left, integral_integral_swap hG4_int, integral_prod _ hG4_int.integral_prod_right]
    refine integral_congr_ae (Filter.Eventually.of_forall fun wM => integral_congr_ae (Filter.Eventually.of_forall fun wP => ?_))
    dsimp only [G4]; rw [integral_mul_const, integral_prod_mul (μ := μC) (ν := μC) (fun g => posWeight4D β wM * fPos (spatialGaugeActPos (fun e => (g e)⁻¹) wM)) (fun h => posWeight4D β wP * fPos (spatialGaugeActPos (fun e => (h e)⁻¹) wP)), integral_const_mul, integral_const_mul]; rfl
  rw [hnum]
  exact exp_inner_pos_def_integral hβ ((posWeight4D_continuous β).mul (continuous_parametric_compact (hF_cont.comp ((mergeConfig4D_pos_continuous (Lx := Lx) (Ly := Ly) (Lz := Lz) (T := T)).comp (spatialGaugeActPos_inv_continuous continuous_snd continuous_fst)))))
    (fun a => (continuous_mat2ToE4_coord a.2).comp (continuous_apply (crossPlaqTopLink a.1))) (fun w a => abs_mat2ToE4_le_one (w (crossPlaqTopLink a.1)) a.2)

end LinkReflection4D
end
end EverythingIsALie.LatticeGauge.SU2D4
