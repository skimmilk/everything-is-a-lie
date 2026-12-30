/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.DirichletOSTrig

/-!
# Continuum Dirichlet Free GFF Positive-Time `L²` Closure and OS Reflection Positivity

Constructs the `L²`-closed positive-time observable algebra `InDirPosTimeL2Closure` for the
continuum 2D massive Dirichlet GFF on `(0, 1)²`:

1. **Free Dirichlet GFF OS Reflection Positivity (`free_dir_gff_os_reflection_positivity`):**
   extends `free_dir_gff_os_reflection_positivity_trig` to all `G ∈ InDirPosTimeL2Closure m hm`.
2. **Algebraic and Nonlinear Closure (`inDirPosTimeL2Closure_add`, `_smul`, `_mul_of_bounded`,
   `_comp_lipschitz_bdd`, `_phiDirPos`, `inDirPosTimeL2Closure_mul_of_memLp_four`):**
   proves closure under linear combinations, bounded products, bounded globally Lipschitz maps,
   smeared fields `phiDirPos m hm f`, and products of `L⁴` positive-time observables.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

/-- The `L²(gffMeasure (2 * m))` closure of positive-time Dirichlet trigonometric polynomials. -/
def InDirPosTimeL2Closure (m : ℝ) (hm : 0 < m) (G : GFFSample → ℝ) : Prop :=
  MemLp G 2 (gffMeasure (2 * m) (by positivity)) ∧
  ∀ ε : ℝ, 0 < ε → ∃ H : GFFSample → ℝ, IsDirPosTimeTrig m hm H ∧
    ∫ ω, (G ω - H ω) ^ 2 ∂gffMeasure (2 * m) (by positivity) < ε ^ 2

theorem inDirPosTimeL2Closure_of_trig (m : ℝ) (hm : 0 < m) {H : GFFSample → ℝ} (hH : IsDirPosTimeTrig m hm H) :
    InDirPosTimeL2Closure m hm H := by
  have ⟨hmH, ⟨B, hB⟩, _⟩ := hH
  exact ⟨MemLp.of_bound hmH.aestronglyMeasurable B (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hB ω),
    fun ε hε => ⟨H, hH, by simpa using sq_pos_of_pos hε⟩⟩

theorem inDirPosTimeL2Closure_ae_eq (m : ℝ) (hm : 0 < m) {G₁ G₂ : GFFSample → ℝ}
    (h1 : InDirPosTimeL2Closure m hm G₁) (hae : G₁ =ᵐ[gffMeasure (2 * m) (by positivity)] G₂) :
    InDirPosTimeL2Closure m hm G₂ :=
  ⟨h1.1.ae_eq hae, fun ε hε => by
    obtain ⟨H, hT, hlt⟩ := h1.2 ε hε
    have heq : ∫ ω, (G₂ ω - H ω) ^ 2 ∂gffMeasure (2 * m) (by positivity) =
        ∫ ω, (G₁ ω - H ω) ^ 2 ∂gffMeasure (2 * m) (by positivity) :=
      integral_congr_ae (hae.symm.mono fun ω hω => by dsimp only; rw [hω])
    exact ⟨H, hT, heq ▸ hlt⟩⟩

theorem inDirPosTimeL2Closure_of_approx (m : ℝ) (hm : 0 < m) {G : GFFSample → ℝ}
    (hG : MemLp G 2 (gffMeasure (2 * m) (by positivity)))
    (happrox : ∀ ε : ℝ, 0 < ε → ∃ F : GFFSample → ℝ, InDirPosTimeL2Closure m hm F ∧
      ∫ ω, (G ω - F ω) ^ 2 ∂gffMeasure (2 * m) (by positivity) < ε ^ 2) :
    InDirPosTimeL2Closure m hm G := by
  let μ := gffMeasure (2 * m) (by positivity)
  refine ⟨hG, fun ε hε => ?_⟩
  obtain ⟨F, ⟨hF_mem, hF_ap⟩, hGF⟩ := happrox (ε / 2) (half_pos hε)
  obtain ⟨H, hH_trig, hFH⟩ := hF_ap (ε / 2) (half_pos hε)
  refine ⟨H, hH_trig, ?_⟩
  have hH_mem : MemLp H 2 μ := (inDirPosTimeL2Closure_of_trig m hm hH_trig).1
  have hi1 : Integrable (fun ω => (G ω - F ω) ^ 2) μ := (hG.sub hF_mem).integrable_sq
  have hi2 : Integrable (fun ω => (F ω - H ω) ^ 2) μ := (hF_mem.sub hH_mem).integrable_sq
  have hi0 : Integrable (fun ω => (G ω - H ω) ^ 2) μ := (hG.sub hH_mem).integrable_sq
  have hle : ∫ ω, (G ω - H ω) ^ 2 ∂μ ≤ 2 * (∫ ω, (G ω - F ω) ^ 2 ∂μ + ∫ ω, (F ω - H ω) ^ 2 ∂μ) := by
    rw [← integral_add hi1 hi2, ← integral_const_mul]
    exact integral_mono hi0 ((hi1.add hi2).const_mul 2)
      fun ω => by dsimp only [Pi.add_apply]; nlinarith [sq_nonneg ((G ω - F ω) - (F ω - H ω))]
  nlinarith

/-- **Free Continuum Dirichlet GFF OS Reflection Positivity on `InDirPosTimeL2Closure`:**
`0 ≤ E[G(dirTimeReflect ω) * G(ω)]`. -/
theorem free_dir_gff_os_reflection_positivity (m : ℝ) (hm : 0 < m) {G : GFFSample → ℝ}
    (hG : InDirPosTimeL2Closure m hm G) :
    0 ≤ ∫ ω, G (dirTimeReflect ω) * G ω ∂gffMeasure (2 * m) (by positivity) := by
  let μ := gffMeasure (2 * m) (by positivity)
  obtain ⟨hG_mem, hG_ap⟩ := hG
  have hG_tr : MemLp (fun ω => G (dirTimeReflect ω)) 2 μ := hG_mem.comp_measurePreserving (measurePreserving_dirTimeReflect m hm)
  by_contra hneg; push Not at hneg
  set I := ∫ ω, G (dirTimeReflect ω) * G ω ∂μ
  set N := Real.sqrt (∫ ω, (G ω) ^ 2 ∂μ)
  have hN : 0 ≤ N := Real.sqrt_nonneg _
  set δ := min 1 ((-I) / (4 * (N + 1)))
  have hδ : 0 < δ := lt_min zero_lt_one (div_pos (by linarith) (by linarith))
  obtain ⟨H, hH_trig, hGH⟩ := hG_ap δ hδ
  have hH_mem : MemLp H 2 μ := (inDirPosTimeL2Closure_of_trig m hm hH_trig).1
  have hH_tr : MemLp (fun ω => H (dirTimeReflect ω)) 2 μ := hH_mem.comp_measurePreserving (measurePreserving_dirTimeReflect m hm)
  have hnorm_eq : ∀ {X : GFFSample → ℝ} (hX : MemLp X 2 μ), ‖hX.toLp X‖ = Real.sqrt (∫ ω, (X ω) ^ 2 ∂μ) := fun {X} hX => by
    have hsq : ‖hX.toLp X‖ ^ 2 = ∫ ω, (X ω) ^ 2 ∂μ := by
      rw [← real_inner_self_eq_norm_sq, L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hX.coeFn_toLp] with ω hx; rw [hx, RCLike.inner_apply, conj_trivial, sq]
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hcs : ∀ {A B : GFFSample → ℝ}, MemLp A 2 μ → MemLp B 2 μ →
      |∫ ω, A ω * B ω ∂μ| ≤ Real.sqrt (∫ ω, (A ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (B ω) ^ 2 ∂μ) := fun {A B} hA hB => by
    have h1 := abs_real_inner_le_norm (hA.toLp A) (hB.toLp B)
    have hl : inner ℝ (hA.toLp A) (hB.toLp B) = ∫ ω, A ω * B ω ∂μ := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [hA.coeFn_toLp, hB.coeFn_toLp] with ω ha hb; rw [ha, hb, RCLike.inner_apply, conj_trivial, mul_comm]
    rwa [hl, hnorm_eq hA, hnorm_eq hB] at h1
  have htr_eq : ∀ {X : GFFSample → ℝ}, MemLp X 2 μ → ∫ ω, (X (dirTimeReflect ω)) ^ 2 ∂μ = ∫ ω, (X ω) ^ 2 ∂μ := fun hX => by
    have h := integral_map (measurePreserving_dirTimeReflect m hm).measurable.aemeasurable
      (by rw [(measurePreserving_dirTimeReflect m hm).map_eq]; exact hX.1.pow 2)
    rw [(measurePreserving_dirTimeReflect m hm).map_eq] at h; exact h.symm
  have hi_h1 : Integrable (fun ω => (H (dirTimeReflect ω) - G (dirTimeReflect ω)) * H ω) μ :=
    ((hH_tr.sub hG_tr).integrable_mul hH_mem).congr (Eventually.of_forall fun _ => rfl)
  have hi_h2 : Integrable (fun ω => G (dirTimeReflect ω) * (H ω - G ω)) μ :=
    (hG_tr.integrable_mul (hH_mem.sub hG_mem)).congr (Eventually.of_forall fun _ => rfl)
  have hi_HH : Integrable (fun ω => H (dirTimeReflect ω) * H ω) μ :=
    (hH_tr.integrable_mul hH_mem).congr (Eventually.of_forall fun _ => rfl)
  have hi_GG : Integrable (fun ω => G (dirTimeReflect ω) * G ω) μ :=
    (hG_tr.integrable_mul hG_mem).congr (Eventually.of_forall fun _ => rfl)
  have hsplit : ∫ ω, H (dirTimeReflect ω) * H ω ∂μ - I =
      (∫ ω, (H (dirTimeReflect ω) - G (dirTimeReflect ω)) * H ω ∂μ) +
      (∫ ω, G (dirTimeReflect ω) * (H ω - G ω) ∂μ) := by
    rw [← integral_add hi_h1 hi_h2, ← integral_sub hi_HH hi_GG]
    exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
  have hD_sq : ∫ ω, (H ω - G ω) ^ 2 ∂μ < δ ^ 2 := by
    convert hGH using 1; exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
  have hD_norm : Real.sqrt (∫ ω, (H ω - G ω) ^ 2 ∂μ) ≤ δ := (Real.sqrt_le_sqrt hD_sq.le).trans (by rw [Real.sqrt_sq hδ.le])
  have hH_norm : Real.sqrt (∫ ω, (H ω) ^ 2 ∂μ) ≤ N + δ := by
    have hD_mem : MemLp (fun ω => H ω - G ω) 2 μ := hH_mem.sub hG_mem
    have h1 : ‖hH_mem.toLp H‖ ≤ ‖hG_mem.toLp G‖ + ‖hD_mem.toLp (fun ω => H ω - G ω)‖ := by
      have heq : hH_mem.toLp H = hG_mem.toLp G + hD_mem.toLp (fun ω => H ω - G ω) := by
        apply Lp.ext; filter_upwards [hH_mem.coeFn_toLp, Lp.coeFn_add (hG_mem.toLp G) (hD_mem.toLp (fun ω => H ω - G ω)),
          hG_mem.coeFn_toLp, hD_mem.coeFn_toLp] with ω h1 h2 h3 h4; rw [h1, h2, Pi.add_apply, h3, h4]; ring
      rw [heq]; exact norm_add_le _ _
    rw [hnorm_eq hH_mem, hnorm_eq hG_mem, hnorm_eq hD_mem] at h1; linarith
  have hb1 : |∫ ω, (H (dirTimeReflect ω) - G (dirTimeReflect ω)) * H ω ∂μ| ≤ δ * (N + δ) := by
    calc _ ≤ Real.sqrt (∫ ω, (H (dirTimeReflect ω) - G (dirTimeReflect ω)) ^ 2 ∂μ) * Real.sqrt (∫ ω, (H ω) ^ 2 ∂μ) := hcs (hH_tr.sub hG_tr) hH_mem
      _ = Real.sqrt (∫ ω, (H ω - G ω) ^ 2 ∂μ) * Real.sqrt (∫ ω, (H ω) ^ 2 ∂μ) := by rw [htr_eq (X := fun ω => H ω - G ω) (hH_mem.sub hG_mem)]
      _ ≤ δ * (N + δ) := mul_le_mul hD_norm hH_norm (Real.sqrt_nonneg _) hδ.le
  have hb2 : |∫ ω, G (dirTimeReflect ω) * (H ω - G ω) ∂μ| ≤ N * δ := by
    calc _ ≤ Real.sqrt (∫ ω, (G (dirTimeReflect ω)) ^ 2 ∂μ) * Real.sqrt (∫ ω, (H ω - G ω) ^ 2 ∂μ) := hcs hG_tr (hH_mem.sub hG_mem)
      _ = N * Real.sqrt (∫ ω, (H ω - G ω) ^ 2 ∂μ) := by rw [htr_eq hG_mem]
      _ ≤ N * δ := mul_le_mul_of_nonneg_left hD_norm hN
  have hpos := free_dir_gff_os_reflection_positivity_trig m hm hH_trig
  have hdiff : ∫ ω, H (dirTimeReflect ω) * H ω ∂μ - I ≤ δ * (2 * N + δ) := by
    have := (le_abs_self _).trans (hsplit ▸ (abs_add_le _ _).trans (add_le_add hb1 hb2)); linarith
  have hδ1 : δ ≤ 1 := min_le_left _ _
  have hδ2 : δ * (4 * (N + 1)) ≤ -I := (le_div_iff₀ (by linarith)).mp (min_le_right _ _)
  nlinarith

theorem inDirPosTimeL2Closure_add (m : ℝ) (hm : 0 < m) {G₁ G₂ : GFFSample → ℝ}
    (h₁ : InDirPosTimeL2Closure m hm G₁) (h₂ : InDirPosTimeL2Closure m hm G₂) :
    InDirPosTimeL2Closure m hm (fun ω => G₁ ω + G₂ ω) := by
  let μ := gffMeasure (2 * m) (by positivity)
  refine ⟨h₁.1.add h₂.1, fun ε hε => ?_⟩
  obtain ⟨H₁, hT1, hE1⟩ := h₁.2 (ε / 2) (half_pos hε)
  obtain ⟨H₂, hT2, hE2⟩ := h₂.2 (ε / 2) (half_pos hε)
  refine ⟨fun ω => H₁ ω + H₂ ω, isDirPosTimeTrig_add m hm hT1 hT2, ?_⟩
  have hH1 := (inDirPosTimeL2Closure_of_trig m hm hT1).1
  have hH2 := (inDirPosTimeL2Closure_of_trig m hm hT2).1
  have hi1 : Integrable (fun ω => (G₁ ω - H₁ ω) ^ 2) μ := (h₁.1.sub hH1).integrable_sq
  have hi2 : Integrable (fun ω => (G₂ ω - H₂ ω) ^ 2) μ := (h₂.1.sub hH2).integrable_sq
  have hi0 : Integrable (fun ω => ((G₁ ω + G₂ ω) - (H₁ ω + H₂ ω)) ^ 2) μ := ((h₁.1.add h₂.1).sub (hH1.add hH2)).integrable_sq
  have hle : ∫ ω, ((G₁ ω + G₂ ω) - (H₁ ω + H₂ ω)) ^ 2 ∂μ ≤ 2 * (∫ ω, (G₁ ω - H₁ ω) ^ 2 ∂μ + ∫ ω, (G₂ ω - H₂ ω) ^ 2 ∂μ) := by
    rw [← integral_add hi1 hi2, ← integral_const_mul]
    exact integral_mono hi0 ((hi1.add hi2).const_mul 2)
      fun ω => by dsimp only [Pi.add_apply]; nlinarith [sq_nonneg ((G₁ ω - H₁ ω) - (G₂ ω - H₂ ω))]
  nlinarith

theorem inDirPosTimeL2Closure_smul (m : ℝ) (hm : 0 < m) (a : ℝ) {G : GFFSample → ℝ}
    (h : InDirPosTimeL2Closure m hm G) :
    InDirPosTimeL2Closure m hm (fun ω => a * G ω) := by
  let μ := gffMeasure (2 * m) (by positivity)
  refine ⟨h.1.const_mul a, fun ε hε => ?_⟩
  obtain ⟨H, hT, hE⟩ := h.2 (ε / (|a| + 1)) (div_pos hε (by positivity))
  refine ⟨fun ω => a * H ω, isDirPosTimeTrig_smul m hm a hT, ?_⟩
  have h1 : ∫ ω, (a * G ω - a * H ω) ^ 2 ∂μ = a ^ 2 * ∫ ω, (G ω - H ω) ^ 2 ∂μ := by
    rw [← integral_const_mul]; exact integral_congr_ae (Eventually.of_forall fun _ => by ring)
  rw [h1]
  have hle : a ^ 2 ≤ (|a| + 1) ^ 2 := by rw [← sq_abs a]; exact pow_le_pow_left₀ (abs_nonneg _) (by linarith) 2
  calc a ^ 2 * ∫ ω, (G ω - H ω) ^ 2 ∂μ ≤ (|a| + 1) ^ 2 * ∫ ω, (G ω - H ω) ^ 2 ∂μ :=
        mul_le_mul_of_nonneg_right hle (integral_nonneg fun _ => sq_nonneg _)
    _ < (|a| + 1) ^ 2 * (ε / (|a| + 1)) ^ 2 := mul_lt_mul_of_pos_left hE (by positivity)
    _ = ε ^ 2 := by rw [div_pow]; field_simp [(by positivity : |a| + 1 ≠ 0)]

theorem inDirPosTimeL2Closure_mul_of_bounded (m : ℝ) (hm : 0 < m) {G₁ G₂ : GFFSample → ℝ}
    (h₁ : InDirPosTimeL2Closure m hm G₁) (h₂ : InDirPosTimeL2Closure m hm G₂)
    {B₂ : ℝ} (hB2 : ∀ ω, |G₂ ω| ≤ B₂) :
    InDirPosTimeL2Closure m hm (fun ω => G₁ ω * G₂ ω) := by
  let μ := gffMeasure (2 * m) (by positivity)
  have hB2_nn : 0 ≤ B₂ := (abs_nonneg (G₂ (fun _ => 0))).trans (hB2 _)
  have hmem_prod : MemLp (fun ω => G₁ ω * G₂ ω) 2 μ :=
    (h₁.1.norm.const_mul B₂).mono' (h₁.1.aestronglyMeasurable.mul h₂.1.aestronglyMeasurable)
      (Eventually.of_forall fun ω => by simp only [Real.norm_eq_abs, abs_mul]; rw [mul_comm]; exact mul_le_mul_of_nonneg_right (hB2 ω) (abs_nonneg _))
  refine inDirPosTimeL2Closure_of_approx m hm hmem_prod fun ε hε => ?_
  obtain ⟨H₁, hT1, hE1⟩ := h₁.2 (ε / (B₂ + 1)) (div_pos hε (by linarith))
  have ⟨_, ⟨B₁, hB1⟩, _⟩ := hT1
  have hB1_nn : 0 ≤ B₁ := (abs_nonneg (H₁ (fun _ => 0))).trans (hB1 _)
  have hH1_mem := (inDirPosTimeL2Closure_of_trig m hm hT1).1
  have hH1G2_mem : MemLp (fun ω => H₁ ω * G₂ ω) 2 μ :=
    (h₂.1.norm.const_mul B₁).mono' (hH1_mem.aestronglyMeasurable.mul h₂.1.aestronglyMeasurable)
      (Eventually.of_forall fun ω => by simp only [Real.norm_eq_abs, abs_mul]; exact mul_le_mul_of_nonneg_right (hB1 ω) (abs_nonneg _))
  have hH1G2 : InDirPosTimeL2Closure m hm (fun ω => H₁ ω * G₂ ω) := ⟨hH1G2_mem, fun δ hδ => by
    obtain ⟨H₂, hT2, hE2⟩ := h₂.2 (δ / (B₁ + 1)) (div_pos hδ (by linarith))
    refine ⟨fun ω => H₁ ω * H₂ ω, isDirPosTimeTrig_mul m hm hT1 hT2, ?_⟩
    have hH2_mem := (inDirPosTimeL2Closure_of_trig m hm hT2).1
    have hprod2 := (inDirPosTimeL2Closure_of_trig m hm (isDirPosTimeTrig_mul m hm hT1 hT2)).1
    have hi_sub : Integrable (fun ω => (H₁ ω * G₂ ω - H₁ ω * H₂ ω) ^ 2) μ := (hH1G2_mem.sub hprod2).integrable_sq
    have hi_g : Integrable (fun ω => (G₂ ω - H₂ ω) ^ 2) μ := (h₂.1.sub hH2_mem).integrable_sq
    have hle : ∫ ω, (H₁ ω * G₂ ω - H₁ ω * H₂ ω) ^ 2 ∂μ ≤ (B₁ + 1) ^ 2 * ∫ ω, (G₂ ω - H₂ ω) ^ 2 ∂μ := by
      rw [← integral_const_mul]; refine integral_mono hi_sub (hi_g.const_mul _) fun ω => by
        rw [show (H₁ ω * G₂ ω - H₁ ω * H₂ ω) ^ 2 = (H₁ ω) ^ 2 * (G₂ ω - H₂ ω) ^ 2 by ring]
        exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((hB1 ω).trans (by linarith)) 2) (sq_nonneg _)
    calc _ ≤ (B₁ + 1) ^ 2 * ∫ ω, (G₂ ω - H₂ ω) ^ 2 ∂μ := hle
      _ < (B₁ + 1) ^ 2 * (δ / (B₁ + 1)) ^ 2 := mul_lt_mul_of_pos_left hE2 (by positivity)
      _ = δ ^ 2 := by rw [div_pow]; field_simp [(by positivity : B₁ + 1 ≠ 0)]⟩
  refine ⟨fun ω => H₁ ω * G₂ ω, hH1G2, ?_⟩
  have hi_sub : Integrable (fun ω => (G₁ ω * G₂ ω - H₁ ω * G₂ ω) ^ 2) μ := (hmem_prod.sub hH1G2_mem).integrable_sq
  have hi_g : Integrable (fun ω => (G₁ ω - H₁ ω) ^ 2) μ := (h₁.1.sub hH1_mem).integrable_sq
  have hle : ∫ ω, (G₁ ω * G₂ ω - H₁ ω * G₂ ω) ^ 2 ∂μ ≤ (B₂ + 1) ^ 2 * ∫ ω, (G₁ ω - H₁ ω) ^ 2 ∂μ := by
    rw [← integral_const_mul]; refine integral_mono hi_sub (hi_g.const_mul _) fun ω => by
      rw [show (G₁ ω * G₂ ω - H₁ ω * G₂ ω) ^ 2 = (G₂ ω) ^ 2 * (G₁ ω - H₁ ω) ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right (by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ((hB2 ω).trans (by linarith)) 2) (sq_nonneg _)
  calc _ ≤ (B₂ + 1) ^ 2 * ∫ ω, (G₁ ω - H₁ ω) ^ 2 ∂μ := hle
    _ < (B₂ + 1) ^ 2 * (ε / (B₂ + 1)) ^ 2 := mul_lt_mul_of_pos_left hE1 (by positivity)
    _ = ε ^ 2 := by rw [div_pow]; field_simp [(by positivity : B₂ + 1 ≠ 0)]

theorem inDirPosTimeL2Closure_comp_lipschitz_bdd (m : ℝ) (hm : 0 < m) {G : GFFSample → ℝ}
    (hG : InDirPosTimeL2Closure m hm G) {ψ : ℝ → ℝ} {L M : ℝ} (hL : 0 ≤ L)
    (hlip : ∀ x y, |ψ x - ψ y| ≤ L * |x - y|) (hbdd : ∀ x, |ψ x| ≤ M) :
    InDirPosTimeL2Closure m hm (fun ω => ψ (G ω)) := by
  let μ := gffMeasure (2 * m) (by positivity)
  have hψ_cont : Continuous ψ := continuous_iff_continuousAt.mpr fun x =>
    Metric.continuousAt_iff.mpr fun ε hε => ⟨ε / (L + 1), div_pos hε (by linarith), fun y hy => by
      rw [Real.dist_eq] at hy ⊢
      exact (hlip y x).trans_lt (by
        calc L * |y - x| ≤ (L + 1) * |y - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
          _ < (L + 1) * (ε / (L + 1)) := mul_lt_mul_of_pos_left hy (by linarith)
          _ = ε := by field_simp [(by linarith : L + 1 ≠ 0)])⟩
  have hmem : MemLp (fun ω => ψ (G ω)) 2 μ :=
    MemLp.of_bound (hψ_cont.comp_aestronglyMeasurable hG.1.aestronglyMeasurable) M
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hbdd (G ω))
  refine ⟨hmem, fun ε hε => ?_⟩
  obtain ⟨H, hT, hGH⟩ := hG.2 (ε / (2 * (L + 1))) (div_pos hε (by linarith))
  have ⟨_, ⟨B, hB⟩, _⟩ := hT
  obtain ⟨P, hP⟩ := exists_polynomial_near_of_continuousOn (-B) B ψ hψ_cont.continuousOn (ε / 4) (by linarith)
  refine ⟨fun ω => P.eval (H ω), isDirPosTimeTrig_eval_poly m hm hT P, ?_⟩
  have hH_mem := (inDirPosTimeL2Closure_of_trig m hm hT).1
  have hψH_mem : MemLp (fun ω => ψ (H ω)) 2 μ :=
    MemLp.of_bound (hψ_cont.comp_aestronglyMeasurable hH_mem.aestronglyMeasurable) M
      (Eventually.of_forall fun ω => by simpa [Real.norm_eq_abs] using hbdd (H ω))
  have hPH_mem := (inDirPosTimeL2Closure_of_trig m hm (isDirPosTimeTrig_eval_poly m hm hT P)).1
  have hi1 : Integrable (fun ω => (ψ (G ω) - ψ (H ω)) ^ 2) μ := (hmem.sub hψH_mem).integrable_sq
  have hi2 : Integrable (fun ω => (ψ (H ω) - P.eval (H ω)) ^ 2) μ := (hψH_mem.sub hPH_mem).integrable_sq
  have hi0 : Integrable (fun ω => (ψ (G ω) - P.eval (H ω)) ^ 2) μ := (hmem.sub hPH_mem).integrable_sq
  have hiGH : Integrable (fun ω => (G ω - H ω) ^ 2) μ := (hG.1.sub hH_mem).integrable_sq
  have h1 : ∫ ω, (ψ (G ω) - ψ (H ω)) ^ 2 ∂μ ≤ (L + 1) ^ 2 * ∫ ω, (G ω - H ω) ^ 2 ∂μ := by
    rw [← integral_const_mul]; exact integral_mono hi1 (hiGH.const_mul _) fun ω => by
      have hab := (hlip (G ω) (H ω)).trans (mul_le_mul_of_nonneg_right (by linarith : L ≤ L + 1) (abs_nonneg _))
      simpa [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hab 2
  have h2 : ∫ ω, (ψ (H ω) - P.eval (H ω)) ^ 2 ∂μ ≤ (ε / 4) ^ 2 := by
    calc _ ≤ ∫ _ω, (ε / 4) ^ 2 ∂μ := integral_mono hi2 (integrable_const _) fun ω => by
            rw [← sq_abs, abs_sub_comm]; exact pow_le_pow_left₀ (abs_nonneg _) (hP (H ω) (abs_le.mp (hB ω))).le 2
      _ = (ε / 4) ^ 2 := by simp
  have htot : ∫ ω, (ψ (G ω) - P.eval (H ω)) ^ 2 ∂μ ≤ 2 * (∫ ω, (ψ (G ω) - ψ (H ω)) ^ 2 ∂μ + ∫ ω, (ψ (H ω) - P.eval (H ω)) ^ 2 ∂μ) := by
    rw [← integral_add hi1 hi2, ← integral_const_mul]
    exact integral_mono hi0 ((hi1.add hi2).const_mul 2)
      fun ω => by dsimp only [Pi.add_apply]; nlinarith [sq_nonneg ((ψ (G ω) - ψ (H ω)) - (ψ (H ω) - P.eval (H ω)))]
  have h1_lt : (L + 1) ^ 2 * ∫ ω, (G ω - H ω) ^ 2 ∂μ < (ε / 2) ^ 2 := by
    calc _ < (L + 1) ^ 2 * (ε / (2 * (L + 1))) ^ 2 := mul_lt_mul_of_pos_left hGH (by positivity)
      _ = (ε / 2) ^ 2 := by rw [div_pow, div_pow, mul_pow]; field_simp [(by positivity : L + 1 ≠ 0)]
  nlinarith [sq_pos_of_pos hε]

theorem inDirPosTimeL2Closure_phiDirPos (m : ℝ) (hm : 0 < m) (f : DirPosTimeTest) :
    InDirPosTimeL2Closure m hm (phiDirPos m hm f) := by
  let μ := gffMeasure (2 * m) (by positivity)
  have hφ_mem : MemLp (phiDirPos m hm f) 2 μ := memLp_phiDirUnit_all m hm f.measurable f.integrable f.integrable_sq 2 (by simp)
  refine ⟨hφ_mem, fun ε hε => ?_⟩
  let hseq : ℕ → GFFSample → ℝ := fun n ω => ((n : ℝ) + 1) * Real.sin ((((n : ℝ) + 1)⁻¹) * phiDirPos m hm f ω)
  have htrig : ∀ n : ℕ, IsDirPosTimeTrig m hm (hseq n) := fun n =>
    isDirPosTimeTrig_smul m hm ((n : ℝ) + 1) (isDirPosTimeTrig_sin_smul m hm (((n : ℝ) + 1)⁻¹) f)
  have hpt : ∀ ω, Tendsto (fun n : ℕ => (phiDirPos m hm f ω - hseq n ω) ^ 2) atTop (𝓝 0) := fun ω => by
    have hsin : Tendsto (fun n : ℕ => hseq n ω) atTop (𝓝 (phiDirPos m hm f ω)) := by
      set x := phiDirPos m hm f ω; by_cases hx : x = 0
      · simp [hseq, show phiDirPos m hm f ω = 0 from hx, hx]
      · have hd := (Real.hasDerivAt_sin 0).tendsto_slope_zero
        have harg : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹ * x) atTop (nhdsWithin 0 {(0 : ℝ)}ᶜ) :=
          tendsto_nhdsWithin_iff.mpr ⟨by simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).mul_const x,
            Eventually.of_forall fun n => mul_ne_zero (inv_ne_zero (by positivity)) hx⟩
        have hcomp := (hd.comp harg).mul_const x
        simp only [Real.cos_zero, one_mul] at hcomp
        refine hcomp.congr fun n => ?_
        simp only [Function.comp_apply, zero_add, Real.sin_zero, sub_zero, smul_eq_mul, hseq]
        have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
        change (((n : ℝ) + 1)⁻¹ * x)⁻¹ * Real.sin (((n : ℝ) + 1)⁻¹ * x) * x = ((n : ℝ) + 1) * Real.sin (((n : ℝ) + 1)⁻¹ * x)
        field_simp [hn, hx]
    simpa [sub_self] using ((tendsto_const_nhds (x := phiDirPos m hm f ω)).sub hsin).pow 2
  have hdom : Tendsto (fun n : ℕ => ∫ ω, (phiDirPos m hm f ω - hseq n ω) ^ 2 ∂μ) atTop (𝓝 0) := by
    simpa using tendsto_integral_of_dominated_convergence (fun ω => 4 * (phiDirPos m hm f ω) ^ 2)
      (fun n => (hφ_mem.aestronglyMeasurable.sub (inDirPosTimeL2Closure_of_trig m hm (htrig n)).1.aestronglyMeasurable).pow 2)
      (hφ_mem.integrable_sq.const_mul 4) (fun n => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        have hsin_le : |hseq n ω| ≤ |phiDirPos m hm f ω| := by
          dsimp only [hseq]; rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
          calc ((n : ℝ) + 1) * |Real.sin ((((n : ℝ) + 1)⁻¹) * phiDirPos m hm f ω)|
              ≤ ((n : ℝ) + 1) * |(((n : ℝ) + 1)⁻¹) * phiDirPos m hm f ω| := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := _)) (by positivity)
            _ = |phiDirPos m hm f ω| := by rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < ((n : ℝ) + 1)⁻¹), ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
        have hdiff : |phiDirPos m hm f ω - hseq n ω| ≤ 2 * |phiDirPos m hm f ω| := (abs_sub _ _).trans (by linarith)
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hdiff 2
        rw [sq_abs, mul_pow, sq_abs] at hsq; norm_num at hsq; exact hsq) (Eventually.of_forall hpt)
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hdom (ε ^ 2) (sq_pos_of_pos hε)
  have hlt := hn n le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hlt
  exact ⟨hseq n, htrig n, hlt⟩

/-- Product of two `L⁴` observables in `InDirPosTimeL2Closure` stays in `InDirPosTimeL2Closure`
(via 1-Lipschitz truncation `max (-n) (min n ·)` and Dominated Convergence). -/
theorem inDirPosTimeL2Closure_mul_of_memLp_four (m : ℝ) (hm : 0 < m) {F G : GFFSample → ℝ}
    (hF : InDirPosTimeL2Closure m hm F) (hG : InDirPosTimeL2Closure m hm G)
    (hF4 : MemLp F 4 (gffMeasure (2 * m) (by positivity)))
    (hG4 : MemLp G 4 (gffMeasure (2 * m) (by positivity))) :
    InDirPosTimeL2Closure m hm (fun ω => F ω * G ω) := by
  let μ := gffMeasure (2 * m) (by positivity)
  have hFG2 : MemLp (fun ω => F ω * G ω) 2 μ := by
    have hht : ENNReal.HolderTriple 4 4 2 := ⟨by
      have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
      rw [h4, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by simp)), ← two_mul, ← mul_assoc,
        ENNReal.mul_inv_cancel (by norm_num) (by simp), one_mul]⟩
    exact (hG4.mul' hF4 (r := 2)).ae_eq (Eventually.of_forall fun _ => rfl)
  refine inDirPosTimeL2Closure_of_approx m hm hFG2 fun ε hε => ?_
  let trunc : ℕ → ℝ → ℝ := fun n x => max (-(n : ℝ)) (min (n : ℝ) x)
  have htrunc_lip : ∀ (n : ℕ) (x y : ℝ), |trunc n x - trunc n y| ≤ 1 * |x - y| := fun n x y => by
    rw [one_mul]; dsimp only [trunc]
    exact (abs_max_sub_max_le_max _ _ _ _).trans (by
      rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]
      exact (abs_min_sub_min_le_max _ _ _ _).trans (by rw [sub_self, abs_zero, max_eq_right (abs_nonneg _)]))
  have htrunc_bd : ∀ (n : ℕ) (x : ℝ), |trunc n x| ≤ (n : ℝ) := fun n x => by
    dsimp only [trunc]; rw [abs_le]
    exact ⟨le_max_left _ _, max_le (by linarith [Nat.cast_nonneg (α := ℝ) n]) (min_le_left _ _)⟩
  have htrunc_abs : ∀ (n : ℕ) (x : ℝ), |trunc n x| ≤ |x| := fun n x => by
    dsimp only [trunc]; rw [abs_le]
    exact ⟨le_max_iff.mpr (by by_cases hx : -(n : ℝ) ≤ x; exact Or.inr (le_min (by linarith [abs_nonneg x, Nat.cast_nonneg (α := ℝ) n]) (neg_abs_le x)); exact Or.inl (by linarith [neg_abs_le x])),
      max_le (by linarith [abs_nonneg x, Nat.cast_nonneg (α := ℝ) n]) ((min_le_right _ _).trans (le_abs_self x))⟩
  have hGn : ∀ n : ℕ, InDirPosTimeL2Closure m hm (fun ω => F ω * trunc n (G ω)) := fun n =>
    inDirPosTimeL2Closure_mul_of_bounded m hm hF
      (inDirPosTimeL2Closure_comp_lipschitz_bdd m hm hG zero_le_one (htrunc_lip n) (htrunc_bd n))
      fun ω => htrunc_bd n (G ω)
  have hdom : Tendsto (fun n : ℕ => ∫ ω, (F ω * G ω - F ω * trunc n (G ω)) ^ 2 ∂μ) atTop (𝓝 0) := by
    have hpt : ∀ ω, Tendsto (fun n : ℕ => (F ω * G ω - F ω * trunc n (G ω)) ^ 2) atTop (𝓝 0) := fun ω => by
      refine tendsto_const_nhds.congr' ((eventually_ge_atTop ⌈|G ω|⌉₊).mono fun n hn => ?_)
      have hle : |G ω| ≤ (n : ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast hn)
      have hteq : trunc n (G ω) = G ω := by
        dsimp only [trunc]; rw [min_eq_right (abs_le.mp hle).2, max_eq_right (abs_le.mp hle).1]
      dsimp only; rw [hteq, sub_self, zero_pow two_ne_zero]
    simpa using tendsto_integral_of_dominated_convergence (fun ω => 4 * (F ω * G ω) ^ 2)
      (fun n => (hFG2.aestronglyMeasurable.sub (hGn n).1.aestronglyMeasurable).pow 2)
      (hFG2.integrable_sq.const_mul 4) (fun n => Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        dsimp only [Pi.pow_apply, Pi.sub_apply]
        rw [show (F ω * G ω - F ω * trunc n (G ω)) ^ 2 = (F ω) ^ 2 * (G ω - trunc n (G ω)) ^ 2 by ring,
          mul_pow, ← mul_assoc, mul_comm 4 ((F ω) ^ 2), mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have h1 : |G ω - trunc n (G ω)| ≤ 2 * |G ω| := (abs_sub _ _).trans (by linarith [htrunc_abs n (G ω)])
        have hsq := pow_le_pow_left₀ (abs_nonneg _) h1 2
        rw [sq_abs, mul_pow, sq_abs] at hsq; linarith) (Eventually.of_forall hpt)
  obtain ⟨n, hn⟩ := Metric.tendsto_atTop.mp hdom (ε ^ 2) (sq_pos_of_pos hε)
  have hlt := hn n le_rfl
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hlt
  exact ⟨fun ω => F ω * trunc n (G ω), hGn n, hlt⟩

end

end SymmetryPhysics.QFT2D.Phi42D
