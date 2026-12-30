/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.DoubleWellAction
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.NeumannParseval
import SymmetryPhysics.QFT2D.Phi42D.GFFAndTorus.NeumannNelson
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Single-Unit-Square Neumann GFF Bounds for Double-Well `φ⁴₂`

Proves the two single-unit-square Neumann GFF exponential bounds at fixed rescaled mass
`m₀ = 1/32` (`a ∈ (1/2, 2]`, `b̃ ∈ [a, a + 1/1024]`, `σ ≥ 2`, `λ̃ = a / (2 σ²)`, `c̃ = a σ² / 2`),
strictly uniform in the cosine cutoff `K : ℕ` and with explicit `σ`-independent prefactors:

1. **All-Cells `2 Ũ` Neumann Nelson Bound (`neu_dw_nelson_2_le`):**
   `∫ exp (-2 * (λ̃ V₄ - b̃ V₂ + c̃)) ∂gffMeasure (2 m₀) ≤ neuDwNelsonConst * exp ((1/300) σ²)`.
2. **All-Cells Barrier Bound (`neu_barrier_bound_le`):** with `s = (3/2) a`,
   `∫ exp (-(λ̃ V₄ - b̃ V₂ + c̃) + s (σ²/4 - (2 ω(0,0))²)) ∂gffMeasure (2 m₀) ≤ neuBarrierConst * exp (-(1/16) σ²)`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Single-Cell Bound 1: Uniform `2 Ũ` Neumann Nelson Estimate -/

/-- Uniform logarithmic constant for `2 Ũ + (1/300) σ²` on a single Neumann unit cell at `m₀ = 1/32`. -/
def neuDwLogConst : ℝ :=
  12 * (4 * (((2 * (1 / 32 : ℝ)) ^ 2)⁻¹ + 2 / Real.pi ^ 2 + 1)) ^ 2 +
    12 * (4 * (((2 * (1 / 32 : ℝ)) ^ 2)⁻¹ + 2 / Real.pi ^ 2 + 1)) ^ 2 + 1

/-- Uniform 4th-chaos `L²`-tail constant for `2 Ũ` on a single Neumann unit cell at `m₀ = 1/32`. -/
def neuDwTailConst : ℝ :=
  max (2 * (256 * wickConvConst (2 * (1 / 32 : ℝ)) 4 + 576 * wickConvConst (2 * (1 / 32 : ℝ)) 2)) 1

/-- Uniform single-cell Neumann Nelson prefactor `C_nel_dw` (independent of `σ, a, b̃, K`). -/
def neuDwNelsonConst : ℝ := nelsonExpBound neuDwLogConst neuDwTailConst 1

private lemma two_mul_rescaleMass_pos : 0 < 2 * (1 / 32 : ℝ) := by norm_num

private lemma isModePoly_subset_mono {S₁ S₂ : Finset (ℤ × ℤ)} {d₁ d₂ : ℕ}
    (h0 : (0, 0) ∈ S₁) (hS : S₁ ⊆ S₂) (hd : d₁ ≤ d₂) {F : GFFSample → ℝ} (hF : IsModePoly S₁ d₁ F) :
    IsModePoly S₂ d₂ F := by
  classical
  obtain ⟨I, coeffs, hdeg, heq⟩ := hF
  let ext : (S₁ → ℕ) → (S₂ → ℕ) := fun α k => if hk : k.1 ∈ S₁ then α ⟨k.1, hk⟩ else 0
  have hext_inj : Function.Injective ext := fun α β h => funext fun k => by
    have := congrFun h ⟨k.1, hS k.2⟩
    simpa [ext, k.2] using this
  have hsum : ∀ α : S₁ → ℕ, ∑ k : S₂, ext α k = ∑ k : S₁, α k := fun α => by
    have h1 : ∑ k : S₂, ext α k = ∑ k ∈ (Finset.univ : Finset S₂).filter (fun k => k.1 ∈ S₁), ext α k := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hk => ?_
      have hnot : k.1 ∉ S₁ := fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [ext, hnot]
    rw [h1]
    refine Finset.sum_nbij (fun k : S₂ => if hk : k.1 ∈ S₁ then (⟨k.1, hk⟩ : S₁) else ⟨(0, 0), h0⟩)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
      (fun a ha b hb h => by
        have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
        simp only [dif_pos ha', dif_pos hb', Subtype.mk.injEq] at h; exact Subtype.ext h)
      (fun k _ => ⟨⟨k.1, hS k.2⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩), by simp [k.2]⟩)
      (fun k hk => by have hk' := (Finset.mem_filter.mp hk).2; simp [ext, hk'])
  have hprod : ∀ (α : S₁ → ℕ) (ω : GFFSample), ∏ k : S₂, (ω k.1) ^ (ext α k) = ∏ k : S₁, (ω k.1) ^ (α k) := fun α ω => by
    have h1 : ∏ k : S₂, (ω k.1) ^ (ext α k) = ∏ k ∈ (Finset.univ : Finset S₂).filter (fun k => k.1 ∈ S₁), (ω k.1) ^ (ext α k) := by
      symm; refine Finset.prod_subset (Finset.filter_subset _ _) fun k _ hk => ?_
      have hnot : k.1 ∉ S₁ := fun h => hk (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      simp [ext, hnot]
    rw [h1]
    refine Finset.prod_nbij (fun k : S₂ => if hk : k.1 ∈ S₁ then (⟨k.1, hk⟩ : S₁) else ⟨(0, 0), h0⟩)
      (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
      (fun a ha b hb h => by
        have ha' := (Finset.mem_filter.mp ha).2; have hb' := (Finset.mem_filter.mp hb).2
        simp only [dif_pos ha', dif_pos hb', Subtype.mk.injEq] at h; exact Subtype.ext h)
      (fun k _ => ⟨⟨k.1, hS k.2⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩), by simp [k.2]⟩)
      (fun k hk => by have hk' := (Finset.mem_filter.mp hk).2; simp [ext, hk'])
  refine ⟨I.image ext, fun β => if h : ∃ α ∈ I, ext α = β then coeffs h.choose else 0, ?_, fun ω => ?_⟩
  · intro β hβ; obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hβ; rw [hsum]; exact (hdeg α hα).trans hd
  · rw [heq ω, Finset.sum_image (fun a _ b _ h => hext_inj h)]
    refine Finset.sum_congr rfl fun α hα => ?_
    have hex : ∃ a ∈ I, ext a = ext α := ⟨α, hα, rfl⟩
    dsimp only; rw [dif_pos hex, hext_inj hex.choose_spec.2, hprod]

theorem neuDwNelsonConst_pos : 0 < neuDwNelsonConst := by
  unfold neuDwNelsonConst nelsonExpBound
  exact lt_of_lt_of_le (Real.exp_pos _) (le_add_of_nonneg_right (tsum_nonneg fun _ => by positivity))

/-- **Single-Cell Bound 1 (`2 Ũ` Neumann Nelson Bound):**
at `m₀ = 1/32`, for any `σ ≥ 2`, `a ∈ (1/2, 2]`, `b̃ ∈ [a, a + 1/1024]`, `λ̃ = a / (2 σ²)`,
`c̃ = a σ² / 2`, and every cosine cutoff `K : ℕ`,
`∫ exp (-2 * (λ̃ V_{Neu, K}^{(4)} - b̃ V_{Neu, K}^{(2)} + c̃)) ∂gffMeasure (2 m₀) ≤ neuDwNelsonConst * exp ((1/300) σ²)`. -/
theorem neu_dw_nelson_2_le {σ a bTilde : ℝ} (hσ : 2 ≤ σ) (ha_lo : 1 / 2 < a) (ha_hi : a ≤ 2)
    (hb_lo : a ≤ bTilde) (hb_hi : bTilde ≤ a + 1 / 1024) (K : ℕ) :
    let m₀ : ℝ := 1 / 32
    let lamTilde : ℝ := a / (2 * σ ^ 2)
    let cTilde : ℝ := a * σ ^ 2 / 2
    Integrable (fun ω => Real.exp (-(2 * (lamTilde * neuWick m₀ K 4 (fun _ => 1) ω -
        bTilde * neuWick m₀ K 2 (fun _ => 1) ω + cTilde)))) (gffMeasure (2 * m₀) two_mul_rescaleMass_pos) ∧
    ∫ ω, Real.exp (-(2 * (lamTilde * neuWick m₀ K 4 (fun _ => 1) ω -
        bTilde * neuWick m₀ K 2 (fun _ => 1) ω + cTilde))) ∂gffMeasure (2 * m₀) two_mul_rescaleMass_pos ≤
      neuDwNelsonConst * Real.exp ((1 / 300 : ℝ) * σ ^ 2) := by
  intro m₀ lamTilde cTilde
  have h2m₀ : 0 < 2 * m₀ := two_mul_rescaleMass_pos
  have hm₀ : 0 < m₀ := by norm_num [m₀]
  have hlamT_pos : 0 < lamTilde := by dsimp [lamTilde]; positivity
  have h2lamT_le1 : 2 * lamTilde ≤ 1 := by
    dsimp [lamTilde]; rw [mul_div_assoc', div_le_one (by positivity)]; nlinarith
  have hbT_pos : 0 < bTilde := by linarith
  have hbT_le3 : bTilde ≤ 3 := by linarith
  let F : ℕ → GFFSample → ℝ := fun r ω =>
    2 * (lamTilde * neuWick m₀ r 4 (fun _ => 1) ω - bTilde * neuWick m₀ r 2 (fun _ => 1) ω + cTilde) + (1 / 300 : ℝ) * σ ^ 2
  have hF_meas : ∀ r, Measurable (F r) := fun r => by
    have hm_w : ∀ d, Measurable (neuWick m₀ r d (fun _ => 1)) := fun d => by
      obtain ⟨I, coeffs, _, he⟩ := isModePoly_neuWick m₀ r d (g := fun _ => 1) measurable_const (fun _ _ => by simp)
      rw [show neuWick m₀ r d (fun _ => 1) = fun ω => ∑ α ∈ I, coeffs α * ∏ k : natBox2D r, (ω k.1) ^ (α k) from funext he]
      exact Finset.measurable_sum I fun β _ =>
        measurable_const.mul (Finset.measurable_prod _ fun k _ => (measurable_pi_apply k.1).pow_const (β k))
    exact ((((hm_w 4).const_mul lamTilde).sub ((hm_w 2).const_mul bTilde)).add measurable_const).const_mul 2 |>.add measurable_const
  -- Pointwise lower bound `-(neuDwLogConst * (1 + log (r + 1))²) ≤ F r ω`
  have hlog : ∀ (r : ℕ) (ω : GFFSample), -(neuDwLogConst * (1 + Real.log ((r : ℝ) + 1)) ^ 2) ≤ F r ω := fun r ω => by
    have hlog_nn : 0 ≤ Real.log ((r : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) r])
    have hL1 : 1 ≤ 1 + Real.log ((r : ℝ) + 1) := by linarith
    have hLsq : 1 ≤ (1 + Real.log ((r : ℝ) + 1)) ^ 2 := by nlinarith
    set K0 : ℝ := ((2 * m₀) ^ 2)⁻¹ + 2 / Real.pi ^ 2 + 1
    have hK01 : 1 ≤ K0 := by dsimp [K0]; linarith [inv_nonneg.mpr (sq_nonneg (2 * m₀)), div_nonneg (by norm_num : (0 : ℝ) ≤ 2) (sq_nonneg Real.pi)]
    have hv_le : ∀ x, neuVar m₀ r x ≤ (4 * K0) * (1 + Real.log ((r : ℝ) + 1)) := fun x => by
      have h1 := neuVar_le_four_gffVar m₀ hm₀ r x
      have h2 := gffVar_le_log (2 * m₀) h2m₀ r
      have hterm0 : ((2 * m₀) ^ 2)⁻¹ ≤ ((2 * m₀) ^ 2)⁻¹ * (1 + Real.log ((r : ℝ) + 1)) := by
        nlinarith [inv_nonneg.mpr (sq_nonneg (2 * m₀))]
      have h3 : gffVar (2 * m₀) r ≤ K0 * (1 + Real.log ((r : ℝ) + 1)) := by
        dsimp only [K0]; linarith
      linarith
    have hquad_margin : bTilde ^ 2 / (2 * lamTilde) - 2 * cTilde ≤ (1 / 300 : ℝ) * σ ^ 2 := by
      have heq : bTilde ^ 2 / (2 * lamTilde) - 2 * cTilde = (bTilde ^ 2 / a - a) * σ ^ 2 := by
        dsimp [lamTilde, cTilde]; field_simp [(by linarith : a ≠ 0), (by linarith : σ ≠ 0)]
      rw [heq]; refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg σ)
      rw [sub_le_iff_le_add, div_le_iff₀ (by linarith)]
      nlinarith
    have hpt : ∀ x ∈ unitSquare, -(neuDwLogConst * (1 + Real.log ((r : ℝ) + 1)) ^ 2) ≤
        2 * (lamTilde * wickPoly 4 (neuVar m₀ r x) (phiNeu r ω x) -
          bTilde * wickPoly 2 (neuVar m₀ r x) (phiNeu r ω x) + cTilde) + (1 / 300 : ℝ) * σ ^ 2 := fun x _ => by
      set v := neuVar m₀ r x
      have hv_nn : 0 ≤ v := neuVar_nonneg hm₀ r x
      have hbase := wickPoly_four_two_ge hlamT_pos bTilde v (phiNeu r ω x)
      have hv1 := hv_le x
      have h4K1 : 1 ≤ 4 * K0 := by linarith
      have hv_sq : v ≤ (4 * K0) ^ 2 * (1 + Real.log ((r : ℝ) + 1)) ^ 2 := by
        have : 1 ≤ 4 * K0 * (1 + Real.log ((r : ℝ) + 1)) := one_le_mul_of_one_le_of_one_le h4K1 hL1
        nlinarith
      have hv2_sq : v ^ 2 ≤ (4 * K0) ^ 2 * (1 + Real.log ((r : ℝ) + 1)) ^ 2 := by
        have := pow_le_pow_left₀ hv_nn hv1 2; rwa [mul_pow] at this
      have h1 : 12 * lamTilde * v ^ 2 ≤ 12 * ((4 * K0) ^ 2 * (1 + Real.log ((r : ℝ) + 1)) ^ 2) := by
        nlinarith [sq_nonneg v]
      have h2 : 4 * bTilde * v ≤ 12 * ((4 * K0) ^ 2 * (1 + Real.log ((r : ℝ) + 1)) ^ 2) := by
        nlinarith
      have h3 : 2 * (bTilde ^ 2 / (4 * lamTilde)) = bTilde ^ 2 / (2 * lamTilde) := by ring
      have hKeq : neuDwLogConst = 12 * (4 * K0) ^ 2 + 12 * (4 * K0) ^ 2 + 1 := rfl
      rw [hKeq]; linarith
    have hcont : ∀ d, Continuous fun x : ℝ × ℝ => wickPoly d (neuVar m₀ r x) (phiNeu r ω x) := fun d =>
      (continuous_wickPoly_twoArg d).comp ((continuous_neuVar m₀ r).prodMk
        (continuous_finsetSum _ fun k _ => (continuous_const.mul (continuous_cos2D _)).mul continuous_const))
    have hi4 : IntegrableOn (fun x => lamTilde * wickPoly 4 (neuVar m₀ r x) (phiNeu r ω x)) unitSquare volume :=
      (continuous_const.mul (hcont 4)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hi2 : IntegrableOn (fun x => bTilde * wickPoly 2 (neuVar m₀ r x) (phiNeu r ω x)) unitSquare volume :=
      (continuous_const.mul (hcont 2)).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
    have hrew : F r ω = ∫ x in unitSquare, (2 * (lamTilde * wickPoly 4 (neuVar m₀ r x) (phiNeu r ω x) -
        bTilde * wickPoly 2 (neuVar m₀ r x) (phiNeu r ω x) + cTilde) + (1 / 300 : ℝ) * σ ^ 2) := by
      have hi42 : IntegrableOn (fun x => lamTilde * wickPoly 4 (neuVar m₀ r x) (phiNeu r ω x) -
          bTilde * wickPoly 2 (neuVar m₀ r x) (phiNeu r ω x)) unitSquare volume := hi4.sub hi2
      have hi42c : IntegrableOn (fun x => lamTilde * wickPoly 4 (neuVar m₀ r x) (phiNeu r ω x) -
          bTilde * wickPoly 2 (neuVar m₀ r x) (phiNeu r ω x) + cTilde) unitSquare volume :=
        hi42.add (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top))
      rw [integral_add (hi42c.const_mul 2) (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)),
        integral_const_mul, integral_add hi42 (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)),
        integral_sub hi4 hi2, integral_const_mul, integral_const_mul, setIntegral_const, setIntegral_const,
        Measure.real_def, volume_unitSquare, ENNReal.toReal_one, smul_eq_mul, smul_eq_mul, one_mul, one_mul]
      dsimp only [F]; unfold neuWick; simp
    rw [hrew]
    calc -(neuDwLogConst * (1 + Real.log ((r : ℝ) + 1)) ^ 2)
        = ∫ _x in unitSquare, -(neuDwLogConst * (1 + Real.log ((r : ℝ) + 1)) ^ 2) := by simp [Measure.real_def]
      _ ≤ ∫ x in unitSquare, _ :=
          setIntegral_mono_on (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top))
            ((((hi4.sub hi2).add (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top))).const_mul 2).add
              (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)))
            measurableSet_unitSquare hpt
  -- 4th-chaos hypercontractivity for `F K - F r` (`r ≤ K`)
  have hsub_hc : ∀ (r : ℕ), r ≤ K → ∀ (p : ℕ), 1 ≤ p →
      Integrable (fun ω => (F K ω - F r ω) ^ (2 * p)) (gffMeasure (2 * m₀) h2m₀) ∧
      ∫ ω, (F K ω - F r ω) ^ (2 * p) ∂gffMeasure (2 * m₀) h2m₀ ≤
        ((2 * (p : ℝ) - 1) ^ 4 * (neuDwTailConst * ((r : ℝ) + 1)⁻¹)) ^ p := fun r hrK p hp => by
    let D : GFFSample → ℝ := fun ω => F K ω - F r ω
    have hD_eq : ∀ ω, D ω = (2 * lamTilde) * (neuWick m₀ K 4 (fun _ => 1) ω - neuWick m₀ r 4 (fun _ => 1) ω) -
        (2 * bTilde) * (neuWick m₀ K 2 (fun _ => 1) ω - neuWick m₀ r 2 (fun _ => 1) ω) := fun ω => by
      dsimp only [D, F]; ring
    have hdiff_mem : ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp D q (gffMeasure (2 * m₀) h2m₀) := fun q hq => by
      have hm4 := (memLp_neuWick m₀ hm₀ K 4 (g := fun _ => 1) measurable_const (fun _ _ => by simp) q hq).sub
        (memLp_neuWick m₀ hm₀ r 4 (g := fun _ => 1) measurable_const (fun _ _ => by simp) q hq)
      have hm2 := (memLp_neuWick m₀ hm₀ K 2 (g := fun _ => 1) measurable_const (fun _ _ => by simp) q hq).sub
        (memLp_neuWick m₀ hm₀ r 2 (g := fun _ => 1) measurable_const (fun _ _ => by simp) q hq)
      exact ((hm4.const_mul (2 * lamTilde)).sub (hm2.const_mul (2 * bTilde))).ae_eq
        (Eventually.of_forall fun ω => (hD_eq ω).symm)
    refine ⟨memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all hdiff_mem (2 * p) 1 (by simp)), ?_⟩
    have hpoly4K := isModePoly_neuWick m₀ K 4 (g := fun _ => 1) measurable_const (fun _ _ => by simp)
    have hnat_mono : natBox2D r ⊆ natBox2D K := fun k hk => by
      simp only [natBox2D, Finset.mem_product, Finset.mem_Icc] at hk ⊢
      exact ⟨⟨hk.1.1, hk.1.2.trans (by exact_mod_cast hrK)⟩, ⟨hk.2.1, hk.2.2.trans (by exact_mod_cast hrK)⟩⟩
    have h0r : (0, 0) ∈ natBox2D r := by simp [natBox2D]
    have h0K : (0, 0) ∈ natBox2D K := by simp [natBox2D]
    have hpoly4r : IsModePoly (natBox2D K) 4 (neuWick m₀ r 4 (fun _ => 1)) :=
      isModePoly_subset_mono h0r hnat_mono le_rfl (isModePoly_neuWick m₀ r 4 (g := fun _ => 1) measurable_const (fun _ _ => by simp))
    have hpoly2K : IsModePoly (natBox2D K) 4 (neuWick m₀ K 2 (fun _ => 1)) :=
      isModePoly_subset_mono h0K Finset.Subset.rfl (by omega) (isModePoly_neuWick m₀ K 2 (g := fun _ => 1) measurable_const (fun _ _ => by simp))
    have hpoly2r : IsModePoly (natBox2D K) 4 (neuWick m₀ r 2 (fun _ => 1)) :=
      isModePoly_subset_mono h0r hnat_mono (by omega) (isModePoly_neuWick m₀ r 2 (g := fun _ => 1) measurable_const (fun _ _ => by simp))
    have hpoly4sub := isModePoly_linear_comb 1 (-1) hpoly4K hpoly4r
    have hpoly2sub := isModePoly_linear_comb 1 (-1) hpoly2K hpoly2r
    have hpolyD : IsModePoly (natBox2D K) 4 D := by
      have hc := isModePoly_linear_comb (2 * lamTilde) (-(2 * bTilde)) hpoly4sub hpoly2sub
      exact ⟨hc.choose, hc.choose_spec.choose, hc.choose_spec.choose_spec.1, fun ω => by
        rw [← hc.choose_spec.choose_spec.2 ω, hD_eq ω]; ring⟩
    have hhc := gff_hypercontractivity_modePoly (2 * m₀) h2m₀ (natBox2D K) 4 p hp hpolyD
    dsimp only [D] at hhc
    have hL2_4 := integral_neuWick_sub_sq_le m₀ hm₀ hrK (by omega : 1 ≤ 4) (g := fun _ => 1) measurable_const (fun _ _ => by simp)
    have hL2_2 := integral_neuWick_sub_sq_le m₀ hm₀ hrK (by omega : 1 ≤ 2) (g := fun _ => 1) measurable_const (fun _ _ => by simp)
    have hm4 := (memLp_neuWick m₀ hm₀ K 4 (g := fun _ => 1) measurable_const (fun _ _ => by simp) 2 (by simp)).sub
      (memLp_neuWick m₀ hm₀ r 4 (g := fun _ => 1) measurable_const (fun _ _ => by simp) 2 (by simp))
    have hm2 := (memLp_neuWick m₀ hm₀ K 2 (g := fun _ => 1) measurable_const (fun _ _ => by simp) 2 (by simp)).sub
      (memLp_neuWick m₀ hm₀ r 2 (g := fun _ => 1) measurable_const (fun _ _ => by simp) 2 (by simp))
    have hL2 : ∫ ω, (D ω) ^ 2 ∂gffMeasure (2 * m₀) h2m₀ ≤ neuDwTailConst * ((r : ℝ) + 1)⁻¹ := by
      have hptD : ∀ ω, (D ω) ^ 2 ≤ 2 * (2 * lamTilde) ^ 2 * (neuWick m₀ K 4 (fun _ => 1) ω - neuWick m₀ r 4 (fun _ => 1) ω) ^ 2 +
          2 * (2 * bTilde) ^ 2 * (neuWick m₀ K 2 (fun _ => 1) ω - neuWick m₀ r 2 (fun _ => 1) ω) ^ 2 := fun ω => by
        rw [hD_eq ω]
        nlinarith [sq_nonneg ((2 * lamTilde) * (neuWick m₀ K 4 (fun _ => 1) ω - neuWick m₀ r 4 (fun _ => 1) ω) +
          (2 * bTilde) * (neuWick m₀ K 2 (fun _ => 1) ω - neuWick m₀ r 2 (fun _ => 1) ω))]
      have hmono := integral_mono (hdiff_mem 2 (by simp)).integrable_sq
        ((hm4.integrable_sq.const_mul (2 * (2 * lamTilde) ^ 2)).add (hm2.integrable_sq.const_mul (2 * (2 * bTilde) ^ 2))) hptD
      dsimp only [Pi.add_apply] at hmono
      rw [integral_add (hm4.integrable_sq.const_mul _) (hm2.integrable_sq.const_mul _),
        integral_const_mul, integral_const_mul] at hmono
      dsimp only [Pi.sub_apply] at hmono
      have h4_sq : (2 * lamTilde) ^ 2 ≤ 1 := by nlinarith
      have h2_sq : (2 * bTilde) ^ 2 ≤ 36 := by nlinarith
      have htail : 2 * (256 * wickConvConst (2 * m₀) 4 + 576 * wickConvConst (2 * m₀) 2) ≤ neuDwTailConst := le_max_left _ _
      have hwc4 := wickConvConst_nonneg (2 * m₀) h2m₀ 4
      have hwc2 := wickConvConst_nonneg (2 * m₀) h2m₀ 2
      have hinv : 0 ≤ ((r : ℝ) + 1)⁻¹ := by positivity
      have h4_bd : 2 * (2 * lamTilde) ^ 2 * ∫ ω, ((neuWick m₀ K 4 (fun _ => 1) - neuWick m₀ r 4 (fun _ => 1)) ω) ^ 2 ∂gffMeasure (2 * m₀) h2m₀ ≤
          2 * 256 * wickConvConst (2 * m₀) 4 * ((r : ℝ) + 1)⁻¹ := by
        have hnn : 0 ≤ ∫ ω, ((neuWick m₀ K 4 (fun _ => 1) - neuWick m₀ r 4 (fun _ => 1)) ω) ^ 2 ∂gffMeasure (2 * m₀) h2m₀ :=
          integral_nonneg fun _ => sq_nonneg _
        have h1 : (2 * lamTilde) ^ 2 * ∫ ω, ((neuWick m₀ K 4 (fun _ => 1) - neuWick m₀ r 4 (fun _ => 1)) ω) ^ 2 ∂gffMeasure (2 * m₀) h2m₀ ≤
            1 * (4 ^ 4 * wickConvConst (2 * m₀) 4 * ((r : ℝ) + 1)⁻¹) :=
          mul_le_mul h4_sq hL2_4 hnn zero_le_one
        linarith
      have h2_bd : 2 * (2 * bTilde) ^ 2 * ∫ ω, ((neuWick m₀ K 2 (fun _ => 1) - neuWick m₀ r 2 (fun _ => 1)) ω) ^ 2 ∂gffMeasure (2 * m₀) h2m₀ ≤
          2 * 576 * wickConvConst (2 * m₀) 2 * ((r : ℝ) + 1)⁻¹ := by
        have hnn : 0 ≤ ∫ ω, ((neuWick m₀ K 2 (fun _ => 1) - neuWick m₀ r 2 (fun _ => 1)) ω) ^ 2 ∂gffMeasure (2 * m₀) h2m₀ :=
          integral_nonneg fun _ => sq_nonneg _
        have h1 : (2 * bTilde) ^ 2 * ∫ ω, ((neuWick m₀ K 2 (fun _ => 1) - neuWick m₀ r 2 (fun _ => 1)) ω) ^ 2 ∂gffMeasure (2 * m₀) h2m₀ ≤
            36 * (4 ^ 2 * wickConvConst (2 * m₀) 2 * ((r : ℝ) + 1)⁻¹) :=
          mul_le_mul h2_sq hL2_2 hnn (by norm_num)
        linarith
      have hcomb : (2 * (256 * wickConvConst (2 * m₀) 4 + 576 * wickConvConst (2 * m₀) 2)) * ((r : ℝ) + 1)⁻¹ ≤
          neuDwTailConst * ((r : ℝ) + 1)⁻¹ := mul_le_mul_of_nonneg_right htail hinv
      dsimp only [Pi.sub_apply] at h4_bd h2_bd
      calc ∫ ω, D ω ^ 2 ∂gffMeasure (2 * m₀) h2m₀
          ≤ 2 * (2 * lamTilde) ^ 2 * ∫ a, (neuWick m₀ K 4 (fun _ => 1) a - neuWick m₀ r 4 (fun _ => 1) a) ^ 2 ∂gffMeasure (2 * m₀) h2m₀ +
            2 * (2 * bTilde) ^ 2 * ∫ a, (neuWick m₀ K 2 (fun _ => 1) a - neuWick m₀ r 2 (fun _ => 1) a) ^ 2 ∂gffMeasure (2 * m₀) h2m₀ := hmono
        _ ≤ 2 * 256 * wickConvConst (2 * m₀) 4 * ((r : ℝ) + 1)⁻¹ +
            2 * 576 * wickConvConst (2 * m₀) 2 * ((r : ℝ) + 1)⁻¹ := add_le_add h4_bd h2_bd
        _ = 2 * (256 * wickConvConst (2 * m₀) 4 + 576 * wickConvConst (2 * m₀) 2) * ((r : ℝ) + 1)⁻¹ := by ring
        _ ≤ neuDwTailConst * ((r : ℝ) + 1)⁻¹ := hcomb
    exact hhc.trans (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_left hL2 (by positivity)) p)
  have hLog_pos : 0 < neuDwLogConst := by unfold neuDwLogConst; positivity
  have habs := nelson_exp_integrable_abstract (2 * m₀) h2m₀ hLog_pos
    (le_max_right _ _ : 1 ≤ neuDwTailConst) (hF_meas K)
    (fun r => by
      by_cases hrK : r ≤ K
      · exact ⟨F r, hlog r, hsub_hc r hrK⟩
      · exact ⟨F K, fun ω => (hlog K ω).trans' (neg_le_neg (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ (by linarith [Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) K] : (1 : ℝ) ≤ (K : ℝ) + 1)])
            (show 1 + Real.log ((K : ℝ) + 1) ≤ 1 + Real.log ((r : ℝ) + 1) by
              linarith [Real.log_le_log (by positivity : (0 : ℝ) < (K : ℝ) + 1)
                (show (K : ℝ) + 1 ≤ (r : ℝ) + 1 by exact_mod_cast (by omega : K + 1 ≤ r + 1))]) 2)
          hLog_pos.le)),
        fun p hp => by
          have hp0 : 2 * p ≠ 0 := by omega
          have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
          have htail_nn : (0 : ℝ) ≤ neuDwTailConst := le_trans zero_le_one (le_max_right _ _)
          refine ⟨by simp [hp0], by simp only [sub_self, zero_pow hp0, integral_zero]; exact pow_nonneg (mul_nonneg (pow_nonneg (by linarith) 4) (mul_nonneg htail_nn (by positivity))) p⟩⟩)
    zero_le_one
  have hshift : ∀ ω, Real.exp (-(2 * (lamTilde * neuWick m₀ K 4 (fun _ => 1) ω -
      bTilde * neuWick m₀ K 2 (fun _ => 1) ω + cTilde))) =
      Real.exp ((1 / 300 : ℝ) * σ ^ 2) * Real.exp (-(1 : ℝ) * F K ω) := fun ω => by
    rw [← Real.exp_add]; congr 1; dsimp only [F]; ring
  simp_rw [hshift]
  refine ⟨habs.1.const_mul _, ?_⟩
  rw [integral_const_mul, mul_comm]
  exact mul_le_mul_of_nonneg_right habs.2 (Real.exp_pos _).le

/-! ### 3. Single-Cell Bound 2: Neumann Barrier Estimate `neu_barrier_bound_le` -/

private lemma integral_exp_quad_1d_le {lam b : ℝ} (hlam : 9 < lam) (hb0 : 0 ≤ b) (hb : 4 * b / lam ≤ 9 / 10) :
    let v : ℝ≥0 := ((4 * lam)⁻¹).toNNReal
    Integrable (fun x : ℝ => Real.exp (2 * b * (4 * x ^ 2 - lam⁻¹))) (gaussianReal 0 v) ∧
      ∫ x : ℝ, Real.exp (2 * b * (4 * x ^ 2 - lam⁻¹)) ∂gaussianReal 0 v ≤ Real.exp (5 * (4 * b / lam) ^ 2) := by
  intro v
  have hlampos : 0 < lam := by linarith
  have hv_eq : (v : ℝ) = (4 * lam)⁻¹ := Real.coe_toNNReal _ (by positivity)
  have hv_pos : (0 : ℝ) < (v : ℝ) := by rw [hv_eq]; positivity
  set u : ℝ := 4 * b / lam
  have hu0 : 0 ≤ u := by positivity
  have h1u_pos : 0 < 1 - u := by linarith
  let v' : ℝ≥0 := ((4 * lam * (1 - u))⁻¹).toNNReal
  have hv'_eq : (v' : ℝ) = (4 * lam * (1 - u))⁻¹ := Real.coe_toNNReal _ (by positivity)
  have hv'_ne : v' ≠ 0 := by
    intro h; have : (v' : ℝ) = 0 := by rw [h]; simp
    rw [hv'_eq] at this; linarith [show 0 < (4 * lam * (1 - u))⁻¹ by positivity]
  have hv_ne : v ≠ 0 := by
    intro h; have : (v : ℝ) = 0 := by rw [h]; simp
    linarith
  have hpdf : ∀ x : ℝ, gaussianPDFReal 0 v x * Real.exp (2 * b * (4 * x ^ 2 - lam⁻¹)) =
      (Real.exp (-u / 2) / Real.sqrt (1 - u)) * gaussianPDFReal 0 v' x := fun x => by
    simp only [gaussianPDFReal_def, hv_eq, hv'_eq, sub_zero]
    have hsq : (Real.sqrt (2 * Real.pi * (4 * lam)⁻¹))⁻¹ =
        (Real.sqrt (1 - u))⁻¹ * (Real.sqrt (2 * Real.pi * (4 * lam * (1 - u))⁻¹))⁻¹ := by
      have h1 : 2 * Real.pi * (4 * lam * (1 - u))⁻¹ = (2 * Real.pi * (4 * lam)⁻¹) * (1 - u)⁻¹ := by
        rw [mul_inv]; ring
      rw [h1, Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi * (4 * lam)⁻¹), Real.sqrt_inv,
        mul_inv (Real.sqrt (2 * Real.pi * (4 * lam)⁻¹)) (Real.sqrt (1 - u))⁻¹, inv_inv,
        mul_comm (Real.sqrt (2 * Real.pi * (4 * lam)⁻¹))⁻¹,
        ← mul_assoc, inv_mul_cancel₀ (Real.sqrt_pos.mpr h1u_pos).ne', one_mul]
    have hexp : Real.exp (-x ^ 2 / (2 * (4 * lam)⁻¹)) * Real.exp (2 * b * (4 * x ^ 2 - lam⁻¹)) =
        Real.exp (-u / 2) * Real.exp (-x ^ 2 / (2 * (4 * lam * (1 - u))⁻¹)) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1
      dsimp only [u]; field_simp [hlampos.ne', h1u_pos.ne']; ring
    rw [hsq]; linear_combination (Real.sqrt (1 - u))⁻¹ * (Real.sqrt (2 * Real.pi * (4 * lam * (1 - u))⁻¹))⁻¹ * hexp
  have hint_rhs : Integrable (fun x : ℝ => (Real.exp (-u / 2) / Real.sqrt (1 - u)) * gaussianPDFReal 0 v' x) volume :=
    (integrable_gaussianPDFReal 0 v').const_mul _
  have hint : Integrable (fun x : ℝ => Real.exp (2 * b * (4 * x ^ 2 - lam⁻¹))) (gaussianReal 0 v) := by
    rw [gaussianReal_of_var_ne_zero 0 hv_ne,
      integrable_withDensity_iff (measurable_gaussianPDF 0 v)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine hint_rhs.congr (Eventually.of_forall fun x => ?_)
    dsimp only; unfold gaussianPDF; rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), mul_comm (Real.exp _), hpdf x]
  refine ⟨hint, ?_⟩
  have heval : ∫ x : ℝ, Real.exp (2 * b * (4 * x ^ 2 - lam⁻¹)) ∂gaussianReal 0 v = Real.exp (-u / 2) / Real.sqrt (1 - u) := by
    rw [gaussianReal_of_var_ne_zero 0 hv_ne,
      integral_withDensity_eq_integral_toReal_smul (measurable_gaussianPDF 0 v)
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have hcongr : ∀ x : ℝ, (gaussianPDF 0 v x).toReal • Real.exp (2 * b * (4 * x ^ 2 - lam⁻¹)) =
        (Real.exp (-u / 2) / Real.sqrt (1 - u)) * gaussianPDFReal 0 v' x := fun x => by
      unfold gaussianPDF; rw [ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _), smul_eq_mul, hpdf x]
    simp_rw [hcongr]; rw [integral_const_mul, integral_gaussianPDFReal_eq_one (μ := 0) hv'_ne, mul_one]
  rw [heval]
  have hsq_le : (Real.exp (-u / 2) / Real.sqrt (1 - u)) ^ 2 ≤ (Real.exp (5 * u ^ 2)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt h1u_pos.le, ← Real.exp_nat_mul, ← Real.exp_nat_mul, div_le_iff₀ h1u_pos]
    have h1 := Real.add_one_le_exp (u + 10 * u ^ 2)
    have hpoly : 1 ≤ (1 - u) * (u + 10 * u ^ 2 + 1) := by nlinarith [sq_nonneg u]
    have hmul : 1 ≤ (1 - u) * Real.exp (u + 10 * u ^ 2) :=
      hpoly.trans (mul_le_mul_of_nonneg_left h1 h1u_pos.le)
    have he1 : Real.exp ((2 : ℕ) * (-u / 2)) = Real.exp (-u) := by congr 1; push_cast; ring
    have he2 : Real.exp ((2 : ℕ) * (5 * u ^ 2)) = Real.exp (10 * u ^ 2) := by congr 1; push_cast; ring
    rw [he1, he2]
    have h2 := mul_le_mul_of_nonneg_left hmul (Real.exp_pos (-u)).le
    rw [mul_one, ← mul_assoc, mul_comm (Real.exp (-u)) (1 - u), mul_assoc, ← Real.exp_add] at h2
    have h3 : Real.exp (-u) ≤ (1 - u) * Real.exp (10 * u ^ 2) := by
      simpa [show -u + (u + 10 * u ^ 2) = 10 * u ^ 2 by ring] using h2
    linarith [mul_comm (1 - u) (Real.exp (10 * u ^ 2))]
  nlinarith [Real.exp_pos (-u / 2), Real.sqrt_pos.mpr h1u_pos, Real.exp_pos (5 * u ^ 2),
    div_nonneg (Real.exp_pos (-u / 2)).le (Real.sqrt_pos.mpr h1u_pos).le]

/-- Uniform convergent upper bound on `∑'_{n : ℕ × ℕ} (neuEig (1/32) n)⁻²`. -/
def neuQuadSumConst : ℝ := ∑' n : ℕ × ℕ, (neuEig (1 / 32 : ℝ) n)⁻¹ ^ 2

theorem summable_neuEig_inv_sq : Summable fun n : ℕ × ℕ => (neuEig (1 / 32 : ℝ) n)⁻¹ ^ 2 := by
  have h1d : Summable fun k : ℕ => ((1 / 32 : ℝ) ^ 2 / 2 + Real.pi ^ 2 * (k : ℝ) ^ 2)⁻¹ := by
    rw [← summable_nat_add_iff 1]
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      (((Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).comp_injective
        (add_left_injective 1)).mul_left (Real.pi ^ 2)⁻¹)
    have hpos : (0 : ℝ) < Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2 := by positivity
    calc ((1 / 32 : ℝ) ^ 2 / 2 + Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2)⁻¹
        ≤ (Real.pi ^ 2 * ((k + 1 : ℕ) : ℝ) ^ 2)⁻¹ := inv_anti₀ hpos (by linarith [sq_nonneg (1 / 32 : ℝ)])
      _ = (Real.pi ^ 2)⁻¹ * (1 / ((k + 1 : ℕ) : ℝ) ^ 2) := by rw [one_div, mul_inv]
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun n => ?_)
    ((h1d.mul_of_nonneg h1d (fun _ => by positivity) (fun _ => by positivity)).mul_left (1 / 4 : ℝ))
  have ha : 0 < (1 / 32 : ℝ) ^ 2 / 2 + Real.pi ^ 2 * (n.1 : ℝ) ^ 2 := by positivity
  have hb : 0 < (1 / 32 : ℝ) ^ 2 / 2 + Real.pi ^ 2 * (n.2 : ℝ) ^ 2 := by positivity
  have ham : 4 * (((1 / 32 : ℝ) ^ 2 / 2 + Real.pi ^ 2 * (n.1 : ℝ) ^ 2) *
      ((1 / 32 : ℝ) ^ 2 / 2 + Real.pi ^ 2 * (n.2 : ℝ) ^ 2)) ≤ (neuEig (1 / 32 : ℝ) n) ^ 2 := by
    unfold neuEig; nlinarith [sq_nonneg (Real.pi ^ 2 * (n.1 : ℝ) ^ 2 - Real.pi ^ 2 * (n.2 : ℝ) ^ 2)]
  rw [inv_pow]
  calc ((neuEig (1 / 32 : ℝ) n) ^ 2)⁻¹
      ≤ (4 * (((1 / 32 : ℝ) ^ 2 / 2 + Real.pi ^ 2 * (n.1 : ℝ) ^ 2) *
          ((1 / 32 : ℝ) ^ 2 / 2 + Real.pi ^ 2 * (n.2 : ℝ) ^ 2)))⁻¹ := inv_anti₀ (by positivity) ham
    _ = (1 / 4 : ℝ) * (((1 / 32 : ℝ) ^ 2 / 2 + Real.pi ^ 2 * (n.1 : ℝ) ^ 2)⁻¹ *
          ((1 / 32 : ℝ) ^ 2 / 2 + Real.pi ^ 2 * (n.2 : ℝ) ^ 2)⁻¹) := by field_simp [ha.ne', hb.ne']

/-- Uniform single-cell Neumann barrier prefactor `C_bar` (independent of `σ, a, b̃, K`). -/
def neuBarrierConst : ℝ :=
  Real.sqrt (1 + neuExpBound (1 / 32 : ℝ) 1 0) * Real.sqrt (Real.exp (720 * neuQuadSumConst))

theorem neuBarrierConst_pos : 0 < neuBarrierConst :=
  mul_pos (Real.sqrt_pos.mpr (by linarith [neuExpBound_pos (1 / 32 : ℝ) 1 0]))
    (Real.sqrt_pos.mpr (Real.exp_pos _))

/-- **Single-Cell Bound 2 (Neumann Barrier Estimate):**
at `m₀ = 1/32`, for any `σ ≥ 2`, `a ∈ (1/2, 2]`, `b̃ ∈ [a, a + 1/1024]`, `λ̃ = a / (2 σ²)`,
`c̃ = a σ² / 2`, `s = (3/2) a`, and every cosine cutoff `K : ℕ`,
`∫ exp (-(λ̃ V_{Neu, K}^{(4)} - b̃ V_{Neu, K}^{(2)} + c̃) + s (σ²/4 - (2 ω(0,0))²)) ∂gffMeasure (2 m₀) ≤ neuBarrierConst * exp (-(1/16) σ²)`. -/
theorem neu_barrier_bound_le {σ a bTilde : ℝ} (hσ : 2 ≤ σ) (ha_lo : 1 / 2 < a) (ha_hi : a ≤ 2)
    (hb_lo : a ≤ bTilde) (hb_hi : bTilde ≤ a + 1 / 1024) (K : ℕ) :
    let m₀ : ℝ := 1 / 32
    let lamTilde : ℝ := a / (2 * σ ^ 2)
    let cTilde : ℝ := a * σ ^ 2 / 2
    let s : ℝ := (3 / 2 : ℝ) * a
    Integrable (fun ω => Real.exp (-(lamTilde * neuWick m₀ K 4 (fun _ => 1) ω -
        bTilde * neuWick m₀ K 2 (fun _ => 1) ω + cTilde) + s * (σ ^ 2 / 4 - (2 * ω (0, 0)) ^ 2)))
      (gffMeasure (2 * m₀) two_mul_rescaleMass_pos) ∧
    ∫ ω, Real.exp (-(lamTilde * neuWick m₀ K 4 (fun _ => 1) ω -
        bTilde * neuWick m₀ K 2 (fun _ => 1) ω + cTilde) + s * (σ ^ 2 / 4 - (2 * ω (0, 0)) ^ 2))
      ∂gffMeasure (2 * m₀) two_mul_rescaleMass_pos ≤ neuBarrierConst * Real.exp (-(1 / 16 : ℝ) * σ ^ 2) := by
  intro m₀ lamTilde cTilde s
  have h2m₀ : 0 < 2 * m₀ := two_mul_rescaleMass_pos
  have hm₀ : 0 < m₀ := by norm_num [m₀]
  have hbT_pos : 0 < bTilde := by linarith
  let μ := gffMeasure (2 * m₀) h2m₀
  have h2lamT_nn : 0 ≤ 2 * lamTilde := by dsimp [lamTilde]; positivity
  have h2lamT_le1 : 2 * lamTilde ≤ 1 := by
    dsimp [lamTilde]; rw [mul_div_assoc', div_le_one (by positivity)]; nlinarith
  -- Factor 1: `A ω := exp (-lamTilde * V₄)` in `L²(μ)` with `∫ A² ≤ 1 + neuExpBound (1/8) 1 0`
  let A : GFFSample → ℝ := fun ω => Real.exp (-lamTilde * neuWick m₀ K 4 (fun _ => 1) ω)
  have hm_w4 : Measurable (neuWick m₀ K 4 (fun _ => 1)) := by
    obtain ⟨I, coeffs, _, he⟩ := isModePoly_neuWick m₀ K 4 (g := fun _ => 1) measurable_const (fun _ _ => by simp)
    rw [show neuWick m₀ K 4 (fun _ => 1) = fun ω => ∑ α ∈ I, coeffs α * ∏ k : natBox2D K, (ω k.1) ^ (α k) from funext he]
    exact Finset.measurable_sum I fun β _ =>
      measurable_const.mul (Finset.measurable_prod _ fun k _ => (measurable_pi_apply k.1).pow_const (β k))
  have hA_sq_pt : ∀ ω, (A ω) ^ 2 ≤ 1 + Real.exp (-neuWick m₀ K 4 (fun _ => 1) ω) := fun ω => by
    dsimp only [A]; rw [← Real.exp_nat_mul, show (2 : ℕ) * (-lamTilde * neuWick m₀ K 4 (fun _ => 1) ω) =
      -(2 * lamTilde) * neuWick m₀ K 4 (fun _ => 1) ω by push_cast; ring]
    rcases le_total 0 (neuWick m₀ K 4 (fun _ => 1) ω) with hw | hw
    · exact (Real.exp_le_one_iff.mpr (by nlinarith)).trans (le_add_of_nonneg_right (Real.exp_pos _).le)
    · exact (Real.exp_le_exp.mpr (by nlinarith)).trans (le_add_of_nonneg_left zero_le_one)
  have hneu1 := integrable_exp_neuQuarticCubic_uniform m₀ hm₀ (lam := 1) zero_lt_one (β := 0) K (g := fun _ => 0) measurable_const (fun _ _ => by norm_num)
  simp only [one_mul, zero_mul, sub_zero] at hneu1
  have hA_L2 : MemLp A 2 μ :=
    (memLp_two_iff_integrable_sq (Real.continuous_exp.measurable.comp (measurable_const.mul hm_w4)).aestronglyMeasurable).mpr
      (((integrable_const (1 : ℝ)).add hneu1.1).mono'
        ((Real.continuous_exp.measurable.comp (measurable_const.mul hm_w4)).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hA_sq_pt ω))
  have hA_sq : ∫ ω, (A ω) ^ 2 ∂μ ≤ 1 + neuExpBound m₀ 1 0 :=
    (integral_mono hA_L2.integrable_sq ((integrable_const (1 : ℝ)).add hneu1.1) hA_sq_pt).trans (by
      dsimp only [Pi.add_apply]
      rw [integral_add (integrable_const (1 : ℝ)) hneu1.1, integral_const]; simp; linarith [hneu1.2])
  -- Factor 2: `B ω := exp (bTilde * V₂ - s * (2 ω(0,0))²)` in `L²(μ)` with `∫ B² ≤ exp (720 * neuQuadSumConst)`
  let B : GFFSample → ℝ := fun ω => Real.exp (bTilde * neuWick m₀ K 2 (fun _ => 1) ω - s * (2 * ω (0, 0)) ^ 2)
  let nz := (natBox2D K).erase (0, 0)
  have h0mem : ((0 : ℤ), (0 : ℤ)) ∈ natBox2D K := by simp [natBox2D]
  have hB_sq_le : ∀ ω, (B ω) ^ 2 ≤ ∏ k ∈ nz, Real.exp (2 * bTilde * (4 * (ω k) ^ 2 - (neuEig m₀ (k.1.toNat, k.2.toNat))⁻¹)) := fun ω => by
    dsimp only [B]; rw [← Real.exp_nat_mul, ← Real.exp_sum, neuWick_two_eq_sum, ← Finset.add_sum_erase _ _ h0mem]
    refine Real.exp_le_exp.mpr ?_
    have hms : 2 * bTilde * ∑ k ∈ nz, (4 * (ω k) ^ 2 - (neuEig m₀ (k.1.toNat, k.2.toNat))⁻¹) =
        ∑ k ∈ nz, 2 * bTilde * (4 * (ω k) ^ 2 - (neuEig m₀ (k.1.toNat, k.2.toNat))⁻¹) := Finset.mul_sum _ _ _
    rw [show (2 : ℕ) * (bTilde * ((4 * (ω (0, 0)) ^ 2 - (neuEig m₀ ((0 : ℤ).toNat, (0 : ℤ).toNat))⁻¹) +
        ∑ k ∈ nz, (4 * (ω k) ^ 2 - (neuEig m₀ (k.1.toNat, k.2.toNat))⁻¹)) - s * (2 * ω (0, 0)) ^ 2) =
        8 * (bTilde - s) * (ω (0, 0)) ^ 2 - 2 * bTilde * (neuEig m₀ (0, 0))⁻¹ +
        ∑ k ∈ nz, 2 * bTilde * (4 * (ω k) ^ 2 - (neuEig m₀ (k.1.toNat, k.2.toNat))⁻¹) by
          rw [← hms]; push_cast; ring]
    have hneg : 8 * (bTilde - s) * (ω (0, 0)) ^ 2 ≤ 0 := by
      have : bTilde - s ≤ 0 := by dsimp [s]; linarith
      nlinarith [sq_nonneg (ω (0, 0))]
    have hneg2 : 0 ≤ 2 * bTilde * (neuEig m₀ (0, 0))⁻¹ := by
      have hne0 := neuEig_pos hm₀ (0, 0); positivity
    linarith
  have hnz_eig : ∀ k ∈ nz, 9 < neuEig m₀ (k.1.toNat, k.2.toNat) := fun k hk => by
    have hne := Finset.ne_of_mem_erase hk
    have hmem := Finset.mem_of_mem_erase hk
    simp only [natBox2D, Finset.mem_product, Finset.mem_Icc] at hmem
    have h1 : 1 ≤ k.1.toNat ^ 2 + k.2.toNat ^ 2 := by
      by_contra h0; push Not at h0
      have h10 : k.1.toNat = 0 := by nlinarith
      have h20 : k.2.toNat = 0 := by nlinarith
      exact hne (Prod.ext (by omega) (by omega))
    have hpi : (9 : ℝ) < Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
    have h1r : (1 : ℝ) ≤ (k.1.toNat : ℝ) ^ 2 + (k.2.toNat : ℝ) ^ 2 := by exact_mod_cast h1
    unfold neuEig; nlinarith [sq_nonneg m₀]
  have hnz_u : ∀ k ∈ nz, 4 * bTilde / neuEig m₀ (k.1.toNat, k.2.toNat) ≤ 9 / 10 := fun k hk => by
    have h9 := hnz_eig k hk
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  have hvar_eq : ∀ k ∈ nz, gffModeVar (2 * m₀) h2m₀ k = ((4 * neuEig m₀ (k.1.toNat, k.2.toNat))⁻¹).toNNReal := fun k hk => by
    have hmem := Finset.mem_of_mem_erase hk
    simp only [natBox2D, Finset.mem_product, Finset.mem_Icc] at hmem
    have hne_pos : 0 < neuEig m₀ (k.1.toNat, k.2.toNat) := neuEig_pos hm₀ _
    ext; show (gffEig (2 * m₀) k)⁻¹ = _
    rw [Real.coe_toNNReal _ (by positivity)]
    congr 1; unfold gffEig neuEig
    have h1 : (k.1 : ℝ) = ((k.1.toNat : ℕ) : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hmem.1.1).symm
    have h2 : (k.2 : ℝ) = ((k.2.toNat : ℕ) : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hmem.2.1).symm
    rw [h1, h2]; ring
  let P : (nz → ℝ) → ℝ := fun z => ∏ k : nz, Real.exp (2 * bTilde * (4 * (z k) ^ 2 - (neuEig m₀ (k.1.1.toNat, k.1.2.toNat))⁻¹))
  have hmap_nz : μ.map (Finset.restrict nz) = Measure.pi fun k : nz => gaussianReal 0 (gffModeVar (2 * m₀) h2m₀ k.1) := by
    simpa [μ, gffMeasure] using Measure.infinitePi_map_restrict (I := nz) (μ := fun k => gaussianReal 0 (gffModeVar (2 * m₀) h2m₀ k))
  have hP_int_pi : Integrable P (Measure.pi fun k : nz => gaussianReal 0 (gffModeVar (2 * m₀) h2m₀ k.1)) :=
    Integrable.fintype_prod (f := fun (k : nz) (x : ℝ) =>
        Real.exp (2 * bTilde * (4 * x ^ 2 - (neuEig m₀ (k.1.1.toNat, k.1.2.toNat))⁻¹)))
      (μ := fun k : nz => gaussianReal 0 (gffModeVar (2 * m₀) h2m₀ k.1))
      fun k : nz => by
        rw [hvar_eq k.1 k.2]
        exact (integral_exp_quad_1d_le (hnz_eig k.1 k.2) (by linarith) (hnz_u k.1 k.2)).1
  have hP_meas : Measurable P := Finset.measurable_prod Finset.univ fun k _ =>
    Real.continuous_exp.measurable.comp (measurable_const.mul ((measurable_const.mul ((measurable_pi_apply k).pow_const 2)).sub measurable_const))
  have hP_int : Integrable (fun ω => ∏ k ∈ nz, Real.exp (2 * bTilde * (4 * (ω k) ^ 2 - (neuEig m₀ (k.1.toNat, k.2.toNat))⁻¹))) μ := by
    have heq : (fun ω : GFFSample => ∏ k ∈ nz, Real.exp (2 * bTilde * (4 * (ω k) ^ 2 - (neuEig m₀ (k.1.toNat, k.2.toNat))⁻¹))) =
        P ∘ Finset.restrict nz := funext fun ω => by dsimp only [P, Function.comp_apply]; exact (Finset.prod_attach nz _).symm
    rw [heq]
    have hP_map : Integrable P (μ.map (Finset.restrict nz)) := by rw [hmap_nz]; exact hP_int_pi
    exact (integrable_map_measure hP_meas.aestronglyMeasurable (Finset.measurable_restrict nz).aemeasurable).mp hP_map
  have hP_bd : ∫ ω, (∏ k ∈ nz, Real.exp (2 * bTilde * (4 * (ω k) ^ 2 - (neuEig m₀ (k.1.toNat, k.2.toNat))⁻¹))) ∂μ ≤
      Real.exp (720 * neuQuadSumConst) := by
    have heq : (fun ω : GFFSample => ∏ k ∈ nz, Real.exp (2 * bTilde * (4 * (ω k) ^ 2 - (neuEig m₀ (k.1.toNat, k.2.toNat))⁻¹))) =
        fun ω => P (Finset.restrict nz ω) := funext fun ω => by dsimp only [P]; exact (Finset.prod_attach nz _).symm
    have hpush : ∫ ω, P (Finset.restrict nz ω) ∂μ = ∫ z, P z ∂(Measure.pi fun k : nz => gaussianReal 0 (gffModeVar (2 * m₀) h2m₀ k.1)) := by
      rw [← hmap_nz]; exact (integral_map (Finset.measurable_restrict nz).aemeasurable hP_meas.aestronglyMeasurable).symm
    rw [heq, hpush]
    change ∫ z : nz → ℝ, (∏ k : nz, Real.exp (2 * bTilde * (4 * (z k) ^ 2 - (neuEig m₀ (k.1.1.toNat, k.1.2.toNat))⁻¹)))
      ∂(Measure.pi fun k : nz => gaussianReal 0 (gffModeVar (2 * m₀) h2m₀ k.1)) ≤ _
    rw [integral_fintype_prod_eq_prod (E := fun _ => ℝ)
        (f := fun (k : nz) (x : ℝ) => Real.exp (2 * bTilde * (4 * x ^ 2 - (neuEig m₀ (k.1.1.toNat, k.1.2.toNat))⁻¹)))]
    have hprod_le : ∏ k : nz, ∫ x : ℝ, Real.exp (2 * bTilde * (4 * x ^ 2 - (neuEig m₀ (k.1.1.toNat, k.1.2.toNat))⁻¹))
        ∂gaussianReal 0 (gffModeVar (2 * m₀) h2m₀ k.1) ≤
        ∏ k : nz, Real.exp (5 * (4 * bTilde / neuEig m₀ (k.1.1.toNat, k.1.2.toNat)) ^ 2) :=
      Finset.prod_le_prod (fun k _ => integral_nonneg fun _ => (Real.exp_pos _).le) fun k _ => by
        rw [hvar_eq k.1 k.2]; exact (integral_exp_quad_1d_le (hnz_eig k.1 k.2) (by linarith) (hnz_u k.1 k.2)).2
    refine hprod_le.trans ?_
    rw [← Real.exp_sum]; apply Real.exp_le_exp.mpr
    let img : Finset (ℕ × ℕ) := nz.image fun k => (k.1.toNat, k.2.toNat)
    have hsum1 : ∑ k : nz, 5 * (4 * bTilde / neuEig m₀ (k.1.1.toNat, k.1.2.toNat)) ^ 2 ≤
        720 * ∑ n ∈ img, (neuEig m₀ n)⁻¹ ^ 2 := by
      rw [Finset.mul_sum, Finset.sum_image (by
        intro a ha b hb heq
        have ha' := Finset.mem_of_mem_erase ha; have hb' := Finset.mem_of_mem_erase hb
        simp only [natBox2D, Finset.mem_product, Finset.mem_Icc] at ha' hb'
        rcases Prod.mk.inj heq with ⟨h1, h2⟩
        exact Prod.ext (by omega) (by omega)), ← Finset.sum_attach nz]
      refine Finset.sum_le_sum fun k _ => ?_
      rw [div_eq_mul_inv, mul_pow, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      nlinarith
    exact hsum1.trans (mul_le_mul_of_nonneg_left
      (summable_neuEig_inv_sq.sum_le_tsum img fun _ _ => sq_nonneg _) (by norm_num))
  have hm_w2 : Measurable (neuWick m₀ K 2 (fun _ => 1)) := by
    rw [show neuWick m₀ K 2 (fun _ => 1) = fun ω => ∑ k ∈ natBox2D K, (4 * (ω k) ^ 2 - (neuEig m₀ (k.1.toNat, k.2.toNat))⁻¹) from
      funext (neuWick_two_eq_sum m₀ K)]
    exact Finset.measurable_sum _ fun k _ => (measurable_const.mul ((measurable_pi_apply k).pow_const 2)).sub measurable_const
  have hB_meas : Measurable B :=
    Real.continuous_exp.measurable.comp ((measurable_const.mul hm_w2).sub
      (measurable_const.mul ((measurable_const.mul (measurable_pi_apply (0, 0))).pow_const 2)))
  have hB_L2 : MemLp B 2 μ :=
    (memLp_two_iff_integrable_sq hB_meas.aestronglyMeasurable).mpr
      (hP_int.mono' (hB_meas.pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun ω => by rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; exact hB_sq_le ω))
  have hB_sq : ∫ ω, (B ω) ^ 2 ∂μ ≤ Real.exp (720 * neuQuadSumConst) :=
    (integral_mono hB_L2.integrable_sq hP_int hB_sq_le).trans hP_bd
  -- Combine `A` and `B` via Cauchy–Schwarz and deterministic `-cTilde + s σ² / 4 ≤ -(1/16) σ²`
  have hrew : (fun ω => Real.exp (-(lamTilde * neuWick m₀ K 4 (fun _ => 1) ω -
      bTilde * neuWick m₀ K 2 (fun _ => 1) ω + cTilde) + s * (σ ^ 2 / 4 - (2 * ω (0, 0)) ^ 2))) =
      fun ω => Real.exp (-cTilde + s * σ ^ 2 / 4) * (A ω * B ω) := funext fun ω => by
    dsimp only [A, B]; rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
  rw [hrew]
  refine ⟨(hA_L2.integrable_mul hB_L2).const_mul _, ?_⟩
  rw [integral_const_mul]
  have hcs : ∫ ω, A ω * B ω ∂μ ≤ neuBarrierConst := by
    have hinner := abs_real_inner_le_norm (hA_L2.toLp _) (hB_L2.toLp _)
    rw [show inner ℝ (hA_L2.toLp _) (hB_L2.toLp _) = ∫ ω, A ω * B ω ∂μ by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [hA_L2.coeFn_toLp, hB_L2.coeFn_toLp] with ω h1 h2; rw [h1, h2, RCLike.inner_apply, conj_trivial, mul_comm],
      show ‖hA_L2.toLp _‖ = Real.sqrt (∫ ω, (A ω) ^ 2 ∂μ) by
        rw [norm_eq_sqrt_real_inner, L2.inner_def]; congr 1; refine integral_congr_ae ?_
        filter_upwards [hA_L2.coeFn_toLp] with ω h1; rw [h1, RCLike.inner_apply, conj_trivial, sq],
      show ‖hB_L2.toLp _‖ = Real.sqrt (∫ ω, (B ω) ^ 2 ∂μ) by
        rw [norm_eq_sqrt_real_inner, L2.inner_def]; congr 1; refine integral_congr_ae ?_
        filter_upwards [hB_L2.coeFn_toLp] with ω h1; rw [h1, RCLike.inner_apply, conj_trivial, sq]] at hinner
    exact ((le_abs_self _).trans hinner).trans
      (mul_le_mul (Real.sqrt_le_sqrt hA_sq) (Real.sqrt_le_sqrt hB_sq) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  have hexp_le : Real.exp (-cTilde + s * σ ^ 2 / 4) ≤ Real.exp (-(1 / 16 : ℝ) * σ ^ 2) :=
    Real.exp_le_exp.mpr (by dsimp [cTilde, s]; nlinarith [sq_nonneg σ])
  rw [mul_comm]
  exact mul_le_mul hcs hexp_le (Real.exp_pos _).le neuBarrierConst_pos.le

end

end SymmetryPhysics.QFT2D.Phi42D
