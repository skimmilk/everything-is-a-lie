/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.TachyonicMackey.TachyonicPolarMeasure
import SymmetryPhysics.Spacetime.Wigner.MackeyUnitaryCocycle

/-!
# `SU(1, 1)` A.E.-Homomorphism Lift & Jointly SOT-Measurable Tachyonic Cocycle Extraction

1. **Positive Continuous `L²` Weight on `SU(1, 1)` (`su11Weight`, `integrable_su11Weight_sq`):**
   Constructs a strictly positive continuous weight in `L²(SU11, su11HaarSub)` from a compact
   exhaustion of `SU(1, 1)`.
2. **Non-Abelian `SU(1, 1)` A.E.-Homomorphism Lift & Automatic Strong Continuity
   (`su11_ae_hom_unitary_continuous`):** Every SOT-measurable `ρ : SU11 → (K ≃ₗᵢ[ℂ] K)` on a
   separable complex Hilbert space `K` satisfying `ρ (h₁ * h₂) = ρ h₁ * ρ h₂` a.e. agrees a.e.
   with a strongly continuous unitary representation `ρ₀ : SU11 →* (K ≃ₗᵢ[ℂ] K)`.
3. **Jointly SOT-Measurable Tachyonic Cocycle Extraction
   (`exists_joint_measurable_unitary_cocycle_tachyon`):** Extracts a jointly SOT-measurable
   representative `αm : SL2C × TachyonChart → (K ≃ₗᵢ[ℂ] K)` for any strongly continuous unitary
   cocycle on `TachyonicInducedL2 μ K`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
open SymmetryPhysics.Spacetime.Wigner.TachyonicMackey
open Complex Matrix MeasureTheory Function Filter TopologicalSpace
open scoped Matrix InnerProductSpace ENNReal Topology TachyonicMackey Classical
noncomputable section

namespace TachyonicMackey

section SU11Lift
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [SeparableSpace K]

/-! ### Section 1: Positive Continuous `L²` Weight on `SU(1, 1)` -/

private def normSU11 (g : SU11) : ℝ := ∑ i : Fin 2, ∑ j : Fin 2, ‖g.1.1 i j‖

private lemma continuous_normSU11 : Continuous normSU11 :=
  continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
    continuous_norm.comp ((continuous_apply j).comp ((continuous_apply i).comp
      isClosedEmbedding_su11ToMat2.continuous))

private lemma normSU11_nonneg (g : SU11) : 0 ≤ normSU11 g :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => norm_nonneg _

private def su11CompactBall (n : ℕ) : Set SU11 := {g : SU11 | normSU11 g ≤ (n + 1 : ℝ)}

private lemma isCompact_su11CompactBall (n : ℕ) : IsCompact (su11CompactBall n) := by
  let B : Set Mat2 := {M | ∀ i j : Fin 2, M i j ∈ Metric.closedBall (0 : ℂ) (n + 1 : ℝ)}
  have hB_comp : IsCompact B := by
    have heq : B = Set.univ.pi fun _ : Fin 2 => Set.univ.pi fun _ : Fin 2 => Metric.closedBall (0 : ℂ) (n + 1 : ℝ) := by
      ext M; simp [B]
    rw [heq]; exact isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) (n + 1 : ℝ)
  have hcl : IsClosed ((fun g : SU11 => matOfSL2C g.1) '' su11CompactBall n) :=
    isClosedEmbedding_su11ToMat2.isClosedMap _ (isClosed_le continuous_normSU11 continuous_const)
  have hsub : (fun g : SU11 => matOfSL2C g.1) '' su11CompactBall n ⊆ B := by
    rintro _ ⟨g, hg, rfl⟩ i j
    rw [Metric.mem_closedBall, dist_zero_right]
    have h1 : ‖g.1.1 i j‖ ≤ ∑ j' : Fin 2, ‖g.1.1 i j'‖ :=
      Finset.single_le_sum (fun j' _ => norm_nonneg (g.1.1 i j')) (Finset.mem_univ j)
    have h2 : ∑ j' : Fin 2, ‖g.1.1 i j'‖ ≤ normSU11 g :=
      Finset.single_le_sum (fun i' _ => Finset.sum_nonneg fun j' _ => norm_nonneg (g.1.1 i' j')) (Finset.mem_univ i)
    exact (h1.trans h2).trans hg
  exact isClosedEmbedding_su11ToMat2.isInducing.isCompact_iff.mpr (hB_comp.of_isClosed_subset hcl hsub)

private def su11Bump (n : ℕ) (g : SU11) : ℝ := max 0 (min 1 ((n + 2 : ℝ) - normSU11 g))

private lemma continuous_su11Bump (n : ℕ) : Continuous (su11Bump n) :=
  continuous_const.max (continuous_const.min (continuous_const.sub continuous_normSU11))

private lemma su11Bump_nonneg (n : ℕ) (g : SU11) : 0 ≤ su11Bump n g := le_max_left _ _
private lemma su11Bump_le_one (n : ℕ) (g : SU11) : su11Bump n g ≤ 1 := max_le zero_le_one (min_le_left _ _)

private lemma su11Bump_eq_zero_of_not_mem (n : ℕ) {g : SU11} (hg : g ∉ su11CompactBall (n + 1)) :
    su11Bump n g = 0 := by
  have hgt : (n + 2 : ℝ) < normSU11 g := by
    change ¬ normSU11 g ≤ ((n + 1 : ℕ) + 1 : ℝ) at hg; push_cast at hg; linarith
  have hlt : (n + 2 : ℝ) - normSU11 g ≤ 0 := by linarith
  exact max_eq_left ((min_le_right _ _).trans hlt)

private lemma su11Bump_eq_one_of_mem (n : ℕ) {g : SU11} (hg : g ∈ su11CompactBall n) :
    su11Bump n g = 1 := by
  have hge : 1 ≤ (n + 2 : ℝ) - normSU11 g := by change normSU11 g ≤ (n + 1 : ℝ) at hg; linarith
  simp only [su11Bump, min_eq_left hge, max_eq_right zero_le_one]

private def su11Coeff (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) ^ (n + 1) / (1 + (su11HaarSub (su11CompactBall (n + 1))).toReal)

private lemma su11Coeff_pos (n : ℕ) : 0 < su11Coeff n := by
  unfold su11Coeff; positivity

private lemma su11Coeff_le_half_pow (n : ℕ) : su11Coeff n ≤ (1 / 2 : ℝ) ^ (n + 1) := by
  unfold su11Coeff
  exact div_le_self (by positivity) (by linarith [ENNReal.toReal_nonneg (a := su11HaarSub (su11CompactBall (n + 1)))])

private def su11Weight (g : SU11) : ℝ := ∑' n : ℕ, su11Coeff n * su11Bump n g

private lemma summable_half_pow : Summable fun n : ℕ => (1 / 2 : ℝ) ^ (n + 1) :=
  (summable_geometric_of_lt_one (by norm_num) (by norm_num)).comp_injective Nat.succ_injective

private lemma summable_su11Weight_terms (g : SU11) : Summable fun n : ℕ => su11Coeff n * su11Bump n g :=
  summable_half_pow.of_nonneg_of_le (fun n => mul_nonneg (su11Coeff_pos n).le (su11Bump_nonneg n g))
    (fun n => (mul_le_of_le_one_right (su11Coeff_pos n).le (su11Bump_le_one n g)).trans (su11Coeff_le_half_pow n))

private lemma continuous_su11Weight : Continuous su11Weight :=
  continuous_tsum (fun n => continuous_const.mul (continuous_su11Bump n)) summable_half_pow fun n g => by
    rw [Real.norm_of_nonneg (mul_nonneg (su11Coeff_pos n).le (su11Bump_nonneg n g))]
    exact (mul_le_of_le_one_right (su11Coeff_pos n).le (su11Bump_le_one n g)).trans (su11Coeff_le_half_pow n)

private lemma su11Weight_pos (g : SU11) : 0 < su11Weight g := by
  obtain ⟨n, hn⟩ := exists_nat_ge (normSU11 g)
  have hg : g ∈ su11CompactBall n := hn.trans (by linarith)
  have hle : su11Coeff n * su11Bump n g ≤ su11Weight g :=
    (summable_su11Weight_terms g).le_tsum n fun m _ => mul_nonneg (su11Coeff_pos m).le (su11Bump_nonneg m g)
  rw [su11Bump_eq_one_of_mem n hg, mul_one] at hle
  exact (su11Coeff_pos n).trans_le hle

private lemma su11Weight_le_one (g : SU11) : su11Weight g ≤ 1 := by
  have h1 : su11Weight g ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) :=
    (summable_su11Weight_terms g).tsum_le_tsum
      (fun n => (mul_le_of_le_one_right (su11Coeff_pos n).le (su11Bump_le_one n g)).trans (su11Coeff_le_half_pow n))
      summable_half_pow
  have h2 : ∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1) = 1 := by
    simp_rw [pow_succ', tsum_mul_left, tsum_geometric_two]; norm_num
  exact h1.trans_eq h2

private lemma integrable_su11Weight_sq : Integrable (fun g : SU11 => su11Weight g ^ 2) su11HaarSub := by
  refine ⟨(continuous_su11Weight.pow 2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hle_lint : ∫⁻ g : SU11, ‖su11Weight g ^ 2‖ₑ ∂su11HaarSub ≤ ∫⁻ g : SU11, ENNReal.ofReal (su11Weight g) ∂su11HaarSub := by
    refine lintegral_mono fun g => ?_
    rw [← ofReal_norm, Real.norm_of_nonneg (sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (by nlinarith [su11Weight_pos g, su11Weight_le_one g])
  refine hle_lint.trans_lt ?_
  have htsum (g : SU11) : ENNReal.ofReal (su11Weight g) = ∑' n : ℕ, ENNReal.ofReal (su11Coeff n * su11Bump n g) :=
    ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (su11Coeff_pos n).le (su11Bump_nonneg n g))
      (summable_su11Weight_terms g)
  simp_rw [htsum]
  rw [lintegral_tsum (f := fun n g => ENNReal.ofReal (su11Coeff n * su11Bump n g))
    fun n => ((continuous_const.mul (continuous_su11Bump n)).measurable.ennreal_ofReal).aemeasurable]
  have hterm (n : ℕ) : ∫⁻ g : SU11, ENNReal.ofReal (su11Coeff n * su11Bump n g) ∂su11HaarSub ≤
      ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := by
    have hpt (g : SU11) : ENNReal.ofReal (su11Coeff n * su11Bump n g) ≤
        (su11CompactBall (n + 1)).indicator (fun _ => ENNReal.ofReal (su11Coeff n)) g := by
      by_cases hg : g ∈ su11CompactBall (n + 1)
      · rw [Set.indicator_of_mem hg]
        exact ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (su11Coeff_pos n).le (su11Bump_le_one n g))
      · rw [Set.indicator_of_notMem hg, su11Bump_eq_zero_of_not_mem n hg, mul_zero, ENNReal.ofReal_zero]
    calc ∫⁻ g : SU11, ENNReal.ofReal (su11Coeff n * su11Bump n g) ∂su11HaarSub
        ≤ ∫⁻ g : SU11, (su11CompactBall (n + 1)).indicator (fun _ => ENNReal.ofReal (su11Coeff n)) g ∂su11HaarSub :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (su11Coeff n) * su11HaarSub (su11CompactBall (n + 1)) := by
          rw [lintegral_indicator (isCompact_su11CompactBall (n + 1)).isClosed.measurableSet,
            setLIntegral_const]
      _ ≤ ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := by
          have hfin : su11HaarSub (su11CompactBall (n + 1)) ≠ ∞ := (isCompact_su11CompactBall (n + 1)).measure_lt_top.ne
          rw [← ENNReal.ofReal_toReal hfin, ← ENNReal.ofReal_mul (su11Coeff_pos n).le]
          refine ENNReal.ofReal_le_ofReal ?_
          unfold su11Coeff
          have hpos : 0 < 1 + (su11HaarSub (su11CompactBall (n + 1))).toReal := by
            linarith [ENNReal.toReal_nonneg (a := su11HaarSub (su11CompactBall (n + 1)))]
          rw [div_mul_eq_mul_div, div_le_iff₀ hpos]
          nlinarith [ENNReal.toReal_nonneg (a := su11HaarSub (su11CompactBall (n + 1))), pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (n + 1)]
  calc ∑' n : ℕ, ∫⁻ g : SU11, ENNReal.ofReal (su11Coeff n * su11Bump n g) ∂su11HaarSub
      ≤ ∑' n : ℕ, ENNReal.ofReal ((1 / 2 : ℝ) ^ (n + 1)) := ENNReal.tsum_le_tsum hterm
    _ = ENNReal.ofReal (∑' n : ℕ, (1 / 2 : ℝ) ^ (n + 1)) :=
        (ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity) summable_half_pow).symm
    _ < ∞ := ENNReal.ofReal_lt_top

/-! ### Section 2: Non-Abelian `SU(1, 1)` A.E.-Homomorphism Lift & Strong Continuity -/

/-- **Non-Abelian `SU(1, 1)` A.E.-Homomorphism Lift & Automatic Strong Continuity:** Every
SOT-measurable map `ρ : SU11 → (K ≃ₗᵢ[ℂ] K)` on a separable complex Hilbert space `K` satisfying
`ρ (h₁ * h₂) = ρ h₁ * ρ h₂` a.e. agrees a.e. with a strongly continuous unitary representation
`ρ₀ : SU11 →* (K ≃ₗᵢ[ℂ] K)`. -/
theorem su11_ae_hom_unitary_continuous
    {ρ : SU11 → (K ≃ₗᵢ[ℂ] K)} (hρ_sm : ∀ v : K, StronglyMeasurable fun h : SU11 => ρ h v)
    (hρ_hom : ∀ᵐ p ∂(su11HaarSub.prod su11HaarSub), ρ (p.1 * p.2) = ρ p.1 * ρ p.2) :
    ∃ ρ₀ : SU11 →* (K ≃ₗᵢ[ℂ] K),
      (∀ᵐ h ∂su11HaarSub, ρ h = ρ₀ h) ∧ (∀ v : K, Continuous fun h : SU11 => ρ₀ h v) := by
  have : Nonempty K := ⟨0⟩
  have : su11HaarSub.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let E : Set SU11 := {u : SU11 | ∀ᵐ v ∂su11HaarSub, ρ (u * v) = ρ u * ρ v}
  have hE_ae : ∀ᵐ u ∂su11HaarSub, u ∈ E := Measure.ae_ae_of_ae_prod hρ_hom
  have hshift (g : SU11) : ∀ᵐ x ∂su11HaarSub, g * x ∈ E :=
    (measurePreserving_mul_left su11HaarSub g).quasiMeasurePreserving.ae hE_ae
  have hex (g : SU11) : ∃ x : SU11, x ∈ E ∧ g * x ∈ E := (hE_ae.and (hshift g)).exists
  have hwd (g x₁ x₂ : SU11) (hx₁ : x₁ ∈ E) (hgx₁ : g * x₁ ∈ E) (hx₂ : x₂ ∈ E) (hgx₂ : g * x₂ ∈ E) :
      ρ (g * x₁) * (ρ x₁)⁻¹ = ρ (g * x₂) * (ρ x₂)⁻¹ := by
    have hx₁' : ∀ᵐ v ∂su11HaarSub, ρ (x₁ * v) = ρ x₁ * ρ v := hx₁
    have hgx₁' : ∀ᵐ v ∂su11HaarSub, ρ (g * x₁ * v) = ρ (g * x₁) * ρ v := hgx₁
    have h2 := (measurePreserving_mul_left su11HaarSub (x₂⁻¹ * x₁)).quasiMeasurePreserving.ae hx₂
    have hg2 := (measurePreserving_mul_left su11HaarSub (x₂⁻¹ * x₁)).quasiMeasurePreserving.ae hgx₂
    obtain ⟨y, hy1, hgy1, hy2, hgy2⟩ := (hx₁'.and (hgx₁'.and (h2.and hg2))).exists
    rw [show x₂ * (x₂⁻¹ * x₁ * y) = x₁ * y by group] at hy2
    rw [show g * x₂ * (x₂⁻¹ * x₁ * y) = g * x₁ * y by group] at hgy2
    calc ρ (g * x₁) * (ρ x₁)⁻¹ = (ρ (g * x₁) * ρ y) * (ρ x₁ * ρ y)⁻¹ := by group
      _ = ρ (g * x₁ * y) * (ρ (x₁ * y))⁻¹ := by rw [← hgy1, ← hy1]
      _ = (ρ (g * x₂) * ρ (x₂⁻¹ * x₁ * y)) * (ρ x₂ * ρ (x₂⁻¹ * x₁ * y))⁻¹ := by rw [hgy2, hy2]
      _ = ρ (g * x₂) * (ρ x₂)⁻¹ := by group
  let ρ₀Fun (g : SU11) : K ≃ₗᵢ[ℂ] K := ρ (g * (hex g).choose) * (ρ (hex g).choose)⁻¹
  have hρ₀_eq (g x : SU11) (hx : x ∈ E) (hgx : g * x ∈ E) : ρ₀Fun g = ρ (g * x) * (ρ x)⁻¹ :=
    hwd g (hex g).choose x (hex g).choose_spec.1 (hex g).choose_spec.2 hx hgx
  let ρ₀ : SU11 →* (K ≃ₗᵢ[ℂ] K) :=
    { toFun := ρ₀Fun
      map_one' := by obtain ⟨x, hx⟩ := hE_ae.exists; rw [hρ₀_eq 1 x hx (by simpa using hx), one_mul, mul_inv_cancel]
      map_mul' := fun g₁ g₂ => by
        obtain ⟨x, hx, hg₂x, hg₁₂x⟩ := (hE_ae.and ((hshift g₂).and (hshift (g₁ * g₂)))).exists
        rw [hρ₀_eq (g₁ * g₂) x hx hg₁₂x, hρ₀_eq g₁ (g₂ * x) hg₂x (by simpa [mul_assoc] using hg₁₂x),
          hρ₀_eq g₂ x hx hg₂x, mul_assoc]; group }
  have hρ_ae : ∀ᵐ h ∂su11HaarSub, ρ h = ρ₀ h := hE_ae.mono fun g hg => by
    obtain ⟨x, hx, hgx, hmul⟩ := (hE_ae.and ((hshift g).and hg)).exists
    change ρ g = ρ₀Fun g; rw [hρ₀_eq g x hx hgx, hmul, mul_inv_cancel_right]
  have hρ₀_aem (v : K) : AEStronglyMeasurable (fun h : SU11 => ρ₀ h v) su11HaarSub :=
    (hρ_sm v).aestronglyMeasurable.congr (hρ_ae.mono fun h hh => by dsimp only; rw [hh])
  let Vc : Submodule ℂ K :=
    { carrier := {w : K | Continuous fun g : SU11 => ρ₀ g w}
      add_mem' := fun {a b} ha hb => by change Continuous fun g : SU11 => ρ₀ g (a + b); simp_rw [map_add]; exact ha.add hb
      zero_mem' := by change Continuous fun g : SU11 => ρ₀ g 0; simp_rw [map_zero]; exact continuous_const
      smul_mem' := fun c {a} ha => by change Continuous fun g : SU11 => ρ₀ g (c • a); simp_rw [map_smul]; exact continuous_const.smul ha }
  have hVc_closed : IsClosed (Vc : Set K) := isSeqClosed_iff_isClosed.mp fun u w hu hlim => by
    have hunif : TendstoUniformly (fun n (g : SU11) => ρ₀ g (u n)) (fun g : SU11 => ρ₀ g w) atTop :=
      Metric.tendstoUniformly_iff.mpr fun ε hε => by
        obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hlim ε hε
        refine Filter.eventually_atTop.mpr ⟨N, fun n hn g => ?_⟩
        rw [dist_eq_norm, ← map_sub, (ρ₀ g).norm_map, ← dist_eq_norm, dist_comm]; exact hN n hn
    exact hunif.continuous (Filter.Eventually.of_forall fun n => hu n).frequently
  have hint_cc {f : SU11 → ℂ} (hf_supp : HasCompactSupport f) (hf_cont : Continuous f) (v : K) (g : SU11) :
      Integrable (fun h : SU11 => f (g⁻¹ * h) • ρ₀ h v) su11HaarSub := by
    obtain ⟨C, hC⟩ := hf_supp.exists_bound_of_continuous hf_cont
    let Kg : Set SU11 := (g * ·) '' tsupport f
    have hKg_comp : IsCompact Kg := hf_supp.image (continuous_const_mul g)
    have hdom : Integrable (Kg.indicator fun _ => C * ‖v‖) su11HaarSub :=
      (integrableOn_const (hs := hKg_comp.measure_lt_top.ne)).integrable_indicator hKg_comp.isClosed.measurableSet
    refine hdom.mono' ((hf_cont.comp (continuous_const.mul continuous_id)).aestronglyMeasurable.smul (hρ₀_aem v)) (ae_of_all _ fun h => ?_)
    rw [norm_smul, (ρ₀ h).norm_map]
    by_cases hh : h ∈ Kg
    · rw [Set.indicator_of_mem hh]; exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg v)
    · rw [Set.indicator_of_notMem hh]
      have h0 : f (g⁻¹ * h) = 0 := image_eq_zero_of_notMem_tsupport fun hm => hh ⟨g⁻¹ * h, hm, mul_inv_cancel_left g h⟩
      simp [h0]
  have hconv_mem {f : SU11 → ℂ} (hf_supp : HasCompactSupport f) (hf_cont : Continuous f) (v : K) :
      (∫ h : SU11, f h • ρ₀ h v ∂su11HaarSub) ∈ Vc := by
    obtain ⟨C, hC⟩ := hf_supp.exists_bound_of_continuous hf_cont
    have hact (g : SU11) : ρ₀ g (∫ h : SU11, f h • ρ₀ h v ∂su11HaarSub) = ∫ h : SU11, f (g⁻¹ * h) • ρ₀ h v ∂su11HaarSub := by
      have hcomm := (ρ₀ g).toLinearIsometry.toContinuousLinearMap.integral_comp_comm (by simpa using hint_cc hf_supp hf_cont v 1)
      change ∫ h : SU11, ρ₀ g (f h • ρ₀ h v) ∂su11HaarSub = ρ₀ g (∫ h : SU11, f h • ρ₀ h v ∂su11HaarSub) at hcomm
      rw [← hcomm, ← integral_mul_left_eq_self (fun h : SU11 => f (g⁻¹ * h) • ρ₀ h v) g]
      refine integral_congr_ae (ae_of_all _ fun h => ?_); dsimp only; rw [inv_mul_cancel_left, map_smul]; congr 1; rw [map_mul]; rfl
    change Continuous fun g : SU11 => ρ₀ g (∫ h : SU11, f h • ρ₀ h v ∂su11HaarSub); simp_rw [hact]
    refine continuous_iff_seqContinuous.mpr fun g g₀ hg => ?_
    let K' : Set SU11 := (fun p : SU11 × SU11 => p.1 * p.2) '' (insert g₀ (Set.range g) ×ˢ tsupport f)
    have hK'_comp : IsCompact K' := (hg.isCompact_insert_range.prod hf_supp).image continuous_mul
    have hdom : Integrable (K'.indicator fun _ => C * ‖v‖) su11HaarSub :=
      (integrableOn_const (hs := hK'_comp.measure_lt_top.ne)).integrable_indicator hK'_comp.isClosed.measurableSet
    refine tendsto_integral_of_dominated_convergence (K'.indicator fun _ => C * ‖v‖)
      (fun n => (hint_cc hf_supp hf_cont v (g n)).aestronglyMeasurable) hdom (fun n => ae_of_all _ fun h => ?_)
      (ae_of_all _ fun h => ((hf_cont.comp (continuous_inv.mul continuous_const)).tendsto g₀ |>.comp hg).smul tendsto_const_nhds)
    rw [norm_smul, (ρ₀ h).norm_map]
    by_cases hh : h ∈ K'
    · rw [Set.indicator_of_mem hh]; exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg v)
    · rw [Set.indicator_of_notMem hh]
      have h0 : f ((g n)⁻¹ * h) = 0 := image_eq_zero_of_notMem_tsupport fun hm =>
        hh ⟨(g n, (g n)⁻¹ * h), ⟨Set.mem_insert_of_mem g₀ ⟨n, rfl⟩, hm⟩, mul_inv_cancel_left (g n) h⟩
      simp [h0]
  have : CompleteSpace Vc := hVc_closed.completeSpace_coe
  have : Vc.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace Vc
  have hVc_orth : Vcᗮ = ⊥ := by
    rw [eq_bot_iff]; intro u hu
    have hae_inner (v : K) : ∀ᵐ h ∂su11HaarSub, ⟪u, ρ₀ h v⟫_ℂ = 0 := by
      let φ : SU11 → ℂ := fun h => (su11Weight h : ℂ) * ⟪u, ρ₀ h v⟫_ℂ
      have hφ_aem : AEStronglyMeasurable φ su11HaarSub :=
        (Complex.continuous_ofReal.comp continuous_su11Weight).aestronglyMeasurable.mul
          ((continuous_inner (𝕜 := ℂ)).comp_aestronglyMeasurable (aestronglyMeasurable_const.prodMk (hρ₀_aem v)))
      have hφ_mem : MemLp φ 2 su11HaarSub := (memLp_two_iff_integrable_sq_norm hφ_aem).mpr (by
        refine (integrable_su11Weight_sq.const_mul ((‖u‖ * ‖v‖) ^ 2)).mono' (hφ_aem.norm.pow 2) (ae_of_all _ fun h => ?_)
        rw [Real.norm_of_nonneg (sq_nonneg _), norm_mul, Complex.norm_real, Real.norm_of_nonneg (su11Weight_pos h).le,
          mul_pow, mul_comm (su11Weight h ^ 2)]
        have hle : ‖⟪u, ρ₀ h v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ := by simpa [(ρ₀ h).norm_map] using norm_inner_le_norm u (ρ₀ h v)
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hle 2) (sq_nonneg _))
      have horth_cc {g : SU11 → ℂ} (hg_supp : HasCompactSupport g) (hg_cont : Continuous g) (hg_mem : MemLp g 2 su11HaarSub) :
          ⟪hg_mem.toLp g, hφ_mem.toLp φ⟫_ℂ = 0 := by
        let gρ : SU11 → ℂ := fun h => star (g h) * (su11Weight h : ℂ)
        have hgρ_supp : HasCompactSupport gρ := (hg_supp.comp_left (star_zero ℂ)).mul_right
        have hgρ_cont : Continuous gρ := (continuous_star.comp hg_cont).mul (Complex.continuous_ofReal.comp continuous_su11Weight)
        have h0 : ⟪u, ∫ h : SU11, gρ h • ρ₀ h v ∂su11HaarSub⟫_ℂ = 0 :=
          Submodule.inner_left_of_mem_orthogonal (hconv_mem hgρ_supp hgρ_cont v) hu
        have hcomm := (innerSL ℂ u).integral_comp_comm (by simpa using hint_cc hgρ_supp hgρ_cont v 1)
        simp only [innerSL_apply_apply, inner_smul_right] at hcomm
        rw [L2.inner_def, ← h0, ← hcomm]; refine integral_congr_ae ?_
        filter_upwards [hg_mem.coeFn_toLp, hφ_mem.coeFn_toLp] with h h1 h2
        rw [h1, h2]; simp only [RCLike.inner_apply, Complex.star_def, gρ, φ]; ring
      have hlp0 : hφ_mem.toLp φ = 0 := by
        by_contra hne
        have hpos : 0 < ‖hφ_mem.toLp φ‖ := norm_pos_iff.mpr hne
        obtain ⟨g, hg_supp, hg_dist, hg_cont, hg_mem⟩ :=
          (Lp.memLp (hφ_mem.toLp φ)).exists_hasCompactSupport_eLpNorm_sub_le (by simp)
            (ENNReal.ofReal_pos.mpr (half_pos hpos)).ne'
        have hdist : ‖hφ_mem.toLp φ - hg_mem.toLp g‖ ≤ ‖hφ_mem.toLp φ‖ / 2 := by
          have hnorm : ‖hφ_mem.toLp φ - hg_mem.toLp g‖ = (eLpNorm ((hφ_mem.toLp φ : SU11 → ℂ) - g) 2 su11HaarSub).toReal := by
            rw [Lp.norm_def]; congr 1; refine eLpNorm_congr_ae ?_
            filter_upwards [Lp.coeFn_sub (hφ_mem.toLp φ) (hg_mem.toLp g), hg_mem.coeFn_toLp] with h hsub hg; rw [hsub, Pi.sub_apply, hg]; rfl
          rw [hnorm]; exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hg_dist).trans_eq (ENNReal.toReal_ofReal (half_pos hpos).le)
        have hsq : ‖hφ_mem.toLp φ‖ ^ 2 ≤ (‖hφ_mem.toLp φ‖ / 2) * ‖hφ_mem.toLp φ‖ := by
          have hi : ⟪hφ_mem.toLp φ, hφ_mem.toLp φ⟫_ℂ = ⟪hφ_mem.toLp φ - hg_mem.toLp g, hφ_mem.toLp φ⟫_ℂ := by
            rw [inner_sub_left, horth_cc hg_supp hg_cont hg_mem, sub_zero]
          have hnorm_sq : ‖hφ_mem.toLp φ‖ ^ 2 = ‖⟪hφ_mem.toLp φ, hφ_mem.toLp φ⟫_ℂ‖ := by
            rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
          rw [hnorm_sq, hi]; exact (norm_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hdist (norm_nonneg _))
        nlinarith
      filter_upwards [hφ_mem.coeFn_toLp, Lp.coeFn_zero ℂ 2 su11HaarSub] with h h1 h2
      rw [hlp0] at h1
      exact (mul_eq_zero.mp (h1.symm.trans h2)).resolve_left (Complex.ofReal_ne_zero.mpr (su11Weight_pos h).ne')
    obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq K
    obtain ⟨h₀, hh₀⟩ := (ae_all_iff.mpr fun n => hae_inner (d n)).exists
    have hall : (fun w : K => ⟪u, ρ₀ h₀ w⟫_ℂ) = 0 :=
      hd.equalizer (Continuous.inner continuous_const (ρ₀ h₀).continuous) continuous_const (funext hh₀)
    simpa [(ρ₀ h₀).apply_symm_apply] using congr_fun hall ((ρ₀ h₀).symm u)
  have hVc_top : Vc = ⊤ := by rw [← Vc.orthogonal_orthogonal, hVc_orth, Submodule.bot_orthogonal_eq_top]
  exact ⟨ρ₀, hρ_ae, fun v => show v ∈ Vc by rw [hVc_top]; trivial⟩

/-! ### Section 3: Strictly Positive `L²` Wave Function & Jointly Measurable Tachyonic Cocycle -/

/-- Strictly positive measurable `L²` wave function on `(TachyonChart, lorentzTachyonicMeasure μ)`. -/
def tachyonPosWaveFn (μ : ℝ) (x : TachyonChart) : ℂ :=
  if x.2 ∈ tachyonExt μ then
    ((Real.sqrt (tachyonEnergy μ x.2) * Real.exp (-(∑ i : Fin 3, x.2 i ^ 2)) : ℝ) : ℂ)
  else 0

lemma measurable_tachyonPosWaveFn (μ : ℝ) : Measurable (tachyonPosWaveFn μ) := by
  have hcont : Continuous fun x : TachyonChart =>
      ((Real.sqrt (tachyonEnergy μ x.2) * Real.exp (-(∑ i : Fin 3, x.2 i ^ 2)) : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((Real.continuous_sqrt.comp ((continuous_tachyonEnergy μ).comp continuous_snd)).mul
      (Real.continuous_exp.comp (continuous_finsetSum _ fun i _ => ((continuous_apply i).comp continuous_snd).pow 2).neg))
  exact Measurable.ite ((isOpen_tachyonExt μ).preimage continuous_snd).measurableSet hcont.measurable measurable_const

lemma tachyonPosWaveFn_ne_zero {μ : ℝ} {x : TachyonChart} (hx : x.2 ∈ tachyonExt μ) :
    tachyonPosWaveFn μ x ≠ 0 := by
  simp only [tachyonPosWaveFn, if_pos hx]
  exact Complex.ofReal_ne_zero.mpr (mul_pos (Real.sqrt_pos.mpr (tachyonEnergy_pos hx)) (Real.exp_pos _)).ne'

lemma tachyonPosWaveFn_memLp (μ : ℝ) :
    MemLp (tachyonPosWaveFn μ) 2 (lorentzTachyonicMeasure μ) := by
  refine (memLp_two_iff_integrable_sq_norm (measurable_tachyonPosWaveFn μ).aestronglyMeasurable).mpr ?_
  have hint_gauss : Integrable (fun q : Fin 3 → ℝ => (1 / 2 : ℝ) * Real.exp (-2 * ∑ i : Fin 3, q i ^ 2)) (volume : Measure (Fin 3 → ℝ)) := by
    have h1 := integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 2)
    have hprod : Integrable (fun q : Fin 3 → ℝ => ∏ i : Fin 3, Real.exp (-2 * q i ^ 2)) (volume : Measure (Fin 3 → ℝ)) :=
      Integrable.fintype_prod (f := fun (_ : Fin 3) (t : ℝ) => Real.exp (-2 * t ^ 2)) fun _ => h1
    refine (hprod.const_mul (1 / 2 : ℝ)).congr (ae_of_all _ fun q => ?_)
    dsimp only; rw [← Real.exp_sum]; congr 2; rw [Finset.mul_sum]
  refine ⟨((measurable_tachyonPosWaveFn μ).norm.pow_const 2).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral, lorentzTachyonicMeasure, lintegral_prod _ ((((measurable_tachyonPosWaveFn μ).norm.pow_const 2).enorm).aemeasurable)]
  simp only [lintegral_count, tsum_fintype, Fintype.sum_bool]
  have hdens_m : Measurable fun q : Fin 3 → ℝ => ENNReal.ofReal (invTachyonDensity μ q) :=
    (Measurable.ite (isOpen_tachyonExt μ).measurableSet
      (measurable_const.div (measurable_const.mul (continuous_tachyonEnergy μ).measurable))
      measurable_const).ennreal_ofReal
  have hsheet (b : Bool) : ∫⁻ q : Fin 3 → ℝ, ‖‖tachyonPosWaveFn μ (b, q)‖ ^ 2‖ₑ ∂(tachyonSpatialMeasure μ) < ∞ := by
    rw [tachyonSpatialMeasure, lintegral_withDensity_eq_lintegral_mul _ hdens_m
      (g := fun q => ‖‖tachyonPosWaveFn μ (b, q)‖ ^ 2‖ₑ)
      (((measurable_tachyonPosWaveFn μ).comp (measurable_const.prodMk measurable_id)).norm.pow_const 2).enorm]
    have hle : ∫⁻ q : Fin 3 → ℝ, ENNReal.ofReal (invTachyonDensity μ q) * ‖‖tachyonPosWaveFn μ (b, q)‖ ^ 2‖ₑ ∂volume ≤
        ∫⁻ q : Fin 3 → ℝ, ENNReal.ofReal ((1 / 2 : ℝ) * Real.exp (-2 * ∑ i : Fin 3, q i ^ 2)) ∂volume := by
      refine lintegral_mono fun q => ?_
      by_cases hq : q ∈ tachyonExt μ
      · have hpos := tachyonEnergy_pos hq
        have hq' : μ ^ 2 < ∑ i : Fin 3, q i ^ 2 := hq
        rw [invTachyonDensity, if_pos hq', tachyonPosWaveFn, if_pos hq, ← ofReal_norm,
          Real.norm_of_nonneg (sq_nonneg _), Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le),
          mul_pow, Real.sq_sqrt hpos.le, ← Real.exp_nat_mul, ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
        have hne : tachyonEnergy μ q ≠ 0 := hpos.ne'
        field_simp [hne]; push_cast; rfl
      · simp [tachyonPosWaveFn, if_neg hq]
    refine hle.trans_lt ?_
    have hfin := hint_gauss.2
    rw [HasFiniteIntegral] at hfin
    refine (lintegral_mono fun q => ?_).trans_lt hfin
    rw [← ofReal_norm, Real.norm_of_nonneg (mul_nonneg (by norm_num) (Real.exp_pos _).le)]
  exact ENNReal.add_lt_top.mpr ⟨hsheet true, hsheet false⟩

/-- Joint measurability of `boostTachyon μ : SL2C × TachyonChart → TachyonChart`. -/
lemma measurable_boostTachyon_joint (μ : ℝ) :
    Measurable fun p : SL2C × TachyonChart => boostTachyon μ p.1 p.2 := by
  have hvec : Continuous fun x : TachyonChart => tachyonVec μ x := continuous_pi fun j => by
    fin_cases j
    · exact ((continuous_of_discreteTopology (f := tachyonSign)).comp continuous_fst).mul
        ((continuous_tachyonEnergy μ).comp continuous_snd)
    · exact (continuous_apply (0 : Fin 3)).comp continuous_snd
    · exact (continuous_apply (1 : Fin 3)).comp continuous_snd
    · exact (continuous_apply (2 : Fin 3)).comp continuous_snd
  have hact : Continuous fun p : SL2C × TachyonChart => sl2Act p.1 (tachyonVec μ p.2) :=
    continuous_pi fun i => by
      have heq : (fun p : SL2C × TachyonChart => sl2Act p.1 (tachyonVec μ p.2) i) =
          fun p => ∑ j : Fin 4, lorentzMat p.1 i j * tachyonVec μ p.2 j :=
        funext fun p => by rw [← lorentzMat_mulVec_eq_sl2Act]; rfl
      rw [heq]; exact continuous_finsetSum _ fun j _ =>
        (((continuous_apply j).comp ((continuous_apply i).comp (continuous_lorentzMat.comp continuous_fst))).mul
          ((continuous_apply j).comp (hvec.comp continuous_snd)))
  have h0 : Measurable fun p : SL2C × TachyonChart => (sl2Act p.1 (tachyonVec μ p.2)) 0 :=
    (measurable_pi_apply 0).comp hact.measurable
  have hdec : Measurable fun p : SL2C × TachyonChart => decide (0 < (sl2Act p.1 (tachyonVec μ p.2)) 0) := fun s _ => by
    have hm : MeasurableSet {p : SL2C × TachyonChart | 0 < (sl2Act p.1 (tachyonVec μ p.2)) 0} :=
      measurableSet_lt measurable_const h0
    by_cases ht : true ∈ s <;> by_cases hf' : false ∈ s
    · convert MeasurableSet.univ; ext p; simp only [Set.mem_preimage, Set.mem_univ, iff_true]; cases decide (0 < (sl2Act p.1 (tachyonVec μ p.2)) 0) <;> assumption
    · convert hm; ext p; by_cases h : 0 < (sl2Act p.1 (tachyonVec μ p.2)) 0 <;> simp [h, ht, hf']
    · convert hm.compl; ext p; by_cases h : 0 < (sl2Act p.1 (tachyonVec μ p.2)) 0 <;> simp [h, ht, hf']
    · convert MeasurableSet.empty; ext p; by_cases h : 0 < (sl2Act p.1 (tachyonVec μ p.2)) 0 <;> simp [h, ht, hf']
  have hinner : Measurable fun p : SL2C × TachyonChart =>
      if (sl2Act p.1 (tachyonVec μ p.2)) 0 ≠ 0 then
        (decide (0 < (sl2Act p.1 (tachyonVec μ p.2)) 0), fun i : Fin 3 => (sl2Act p.1 (tachyonVec μ p.2)) i.succ)
      else (p.2.1, 0) :=
    Measurable.ite (isOpen_ne.measurableSet.preimage h0)
      (hdec.prodMk (measurable_pi_lambda _ fun i : Fin 3 => (measurable_pi_apply i.succ).comp hact.measurable))
      ((measurable_fst.comp measurable_snd).prodMk measurable_const)
  exact Measurable.ite (((isOpen_tachyonExt μ).preimage (continuous_snd.comp continuous_snd)).measurableSet)
    hinner ((measurable_fst.comp measurable_snd).prodMk measurable_const)

/-- **Jointly SOT-Measurable Tachyonic Cocycle Representative:** For any separable complex Hilbert
space `K`, extracts a jointly SOT-measurable unitary cocycle `αm : SL2C × TachyonChart → (K ≃ₗᵢ[ℂ] K)`
agreeing with `α A` almost everywhere for every `A : SL2C`. -/
theorem exists_joint_measurable_unitary_cocycle_tachyon {μ : ℝ}
    {U' : PoincareCover →* (TachyonicInducedL2 μ K →ₗᵢ[ℂ] TachyonicInducedL2 μ K)}
    (hU'_cont : ∀ φ, Continuous fun A : SL2C => U' (poincareRot A) φ)
    {α : SL2C → TachyonChart → (K ≃ₗᵢ[ℂ] K)}
    (hU'_rot : ∀ A φ, U' (poincareRot A) φ =ᵐ[lorentzTachyonicMeasure μ] fun x => α A x (φ (boostTachyon μ A⁻¹ x))) :
    ∃ αm : SL2C × TachyonChart → (K ≃ₗᵢ[ℂ] K),
      (∀ v : K, StronglyMeasurable fun p => αm p v) ∧
      ∀ A : SL2C, ∀ᵐ x ∂(lorentzTachyonicMeasure μ), αm (A, x) = α A x := by
  classical
  have : BorelSpace SL2C := Subtype.borelSpace _
  let ν := lorentzTachyonicMeasure μ; obtain ⟨w, b, _⟩ := exists_hilbertBasis ℂ K
  have : Countable w := countable_of_orthonormal b.orthonormal; let _ : Encodable w := Encodable.ofCountable w
  have hwave (i : w) : MemLp (fun x => tachyonPosWaveFn μ x • b i) 2 ν := by
    refine ⟨((measurable_tachyonPosWaveFn μ).stronglyMeasurable.smul stronglyMeasurable_const).aestronglyMeasurable, ?_⟩
    rw [eLpNorm_congr_norm_ae (g := tachyonPosWaveFn μ) (ae_of_all _ fun x => by rw [norm_smul, b.orthonormal.1 i, mul_one])]
    exact (tachyonPosWaveFn_memLp μ).2
  have hex_V (i : w) : ∃ Vi : SL2C × TachyonChart → K, StronglyMeasurable Vi ∧
      ∀ A : SL2C, ∀ᵐ x ∂ν, Vi (A, x) = α A x (b i) := by
    obtain ⟨F, hF_sm, hF_ae⟩ := continuous_lp_joint_measurable_hilb (hU'_cont ((hwave i).toLp _))
    have hden_sm : StronglyMeasurable fun p : SL2C × TachyonChart => (tachyonPosWaveFn μ (boostTachyon μ p.1⁻¹ p.2))⁻¹ :=
      ((measurable_tachyonPosWaveFn μ).comp ((measurable_boostTachyon_joint μ).comp
        ((continuous_inv.comp continuous_fst).measurable.prodMk measurable_snd))).inv.stronglyMeasurable
    refine ⟨fun p => (tachyonPosWaveFn μ (boostTachyon μ p.1⁻¹ p.2))⁻¹ • F p, hden_sm.smul hF_sm, fun A => ?_⟩
    filter_upwards [hF_ae A, hU'_rot A ((hwave i).toLp _), ae_boostTachyon_good μ A⁻¹,
      (measurePreserving_boostTachyon μ A⁻¹).quasiMeasurePreserving.ae_eq_comp (hwave i).coeFn_toLp] with x h1 h2 hgood h3
    simp only [Function.comp_apply] at h3
    have hne : tachyonPosWaveFn μ (boostTachyon μ A⁻¹ x) ≠ 0 :=
      tachyonPosWaveFn_ne_zero (boostTachyon_good_spec hgood.1 hgood.2).1
    rw [h1, h2, h3, map_smul, smul_smul, inv_mul_cancel₀ hne, one_smul]
  choose V hV_sm hV_ae using hex_V
  let Good : Set (SL2C × TachyonChart) :=
    {p | (∀ i j : w, ⟪V i p, V j p⟫_ℂ = if i = j then 1 else 0) ∧ ∀ j : w, ∑' i : w, ‖⟪V i p, b j⟫_ℂ‖ₑ ^ 2 = 1}
  have hGood_m : MeasurableSet Good := by
    refine (?_ : MeasurableSet {p | ∀ i j : w, ⟪V i p, V j p⟫_ℂ = if i = j then 1 else 0}).inter
      (?_ : MeasurableSet {p | ∀ j : w, ∑' i : w, ‖⟪V i p, b j⟫_ℂ‖ₑ ^ 2 = 1})
    · rw [show {p | ∀ i j : w, ⟪V i p, V j p⟫_ℂ = if i = j then 1 else 0} = ⋂ i : w, ⋂ j : w, {p | ⟪V i p, V j p⟫_ℂ = if i = j then 1 else 0} by ext p; simp]
      exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun j =>
        measurableSet_eq_fun ((continuous_inner (𝕜 := ℂ)).comp_stronglyMeasurable ((hV_sm i).prodMk (hV_sm j))).measurable measurable_const
    · rw [show {p | ∀ j : w, ∑' i : w, ‖⟪V i p, b j⟫_ℂ‖ₑ ^ 2 = 1} = ⋂ j : w, {p | ∑' i : w, ‖⟪V i p, b j⟫_ℂ‖ₑ ^ 2 = 1} by ext p; simp]
      exact MeasurableSet.iInter fun j => measurableSet_eq_fun
        (Measurable.tsum fun i => (((continuous_inner (𝕜 := ℂ)).comp_stronglyMeasurable ((hV_sm i).prodMk stronglyMeasurable_const)).enorm).pow_const 2) measurable_const
  let bp (p : SL2C × TachyonChart) (hp : p ∈ Good) : HilbertBasis w ℂ K :=
    HilbertBasis.mk (orthonormal_iff_ite.mpr hp.1) (orthonormal_complete_of_parseval b (orthonormal_iff_ite.mpr hp.1) hp.2)
  let αm : SL2C × TachyonChart → (K ≃ₗᵢ[ℂ] K) := fun p => if hp : p ∈ Good then b.repr.trans (bp p hp).repr.symm else 1
  have hαm_on_good (p : SL2C × TachyonChart) (hp : p ∈ Good) (v : K) : HasSum (fun i : w => b.repr v i • V i p) (αm p v) := by
    have h1 : αm p v = (bp p hp).repr.symm (b.repr v) := by simp [αm, hp]
    refine ((bp p hp).hasSum_repr (αm p v)).congr_fun fun i => ?_
    rw [h1, (bp p hp).repr.apply_symm_apply, congr_fun (HilbertBasis.coe_mk (orthonormal_iff_ite.mpr hp.1) _) i]
  refine ⟨αm, fun v => ?_, fun A => ?_⟩
  · let part : ℕ → SL2C × TachyonChart → K := fun N p =>
      if p ∈ Good then ∑ n ∈ Finset.range N, Option.elim (Encodable.decode₂ w n) 0 fun i => b.repr v i • V i p else v
    have hpart_sm (N : ℕ) : StronglyMeasurable (part N) :=
      StronglyMeasurable.ite hGood_m (Finset.stronglyMeasurable_fun_sum (Finset.range N) fun n _ => by
        cases Encodable.decode₂ w n with | none => exact stronglyMeasurable_const | some i => exact stronglyMeasurable_const.smul (hV_sm i))
        stronglyMeasurable_const
    refine stronglyMeasurable_of_tendsto atTop hpart_sm (tendsto_pi_nhds.mpr fun p => ?_)
    by_cases hp : p ∈ Good
    · simp only [part, if_pos hp]; exact hasSum_encodable_tendsto (hαm_on_good p hp v)
    · simp only [part, if_neg hp, αm, dif_neg hp, LinearIsometryEquiv.coe_one, id_eq]; exact tendsto_const_nhds
  · filter_upwards [ae_all_iff.mpr fun i => hV_ae i A] with x hx
    have hgood : (A, x) ∈ Good := by
      refine ⟨fun i j => by rw [hx i, hx j, (α A x).inner_map_map]; exact orthonormal_iff_ite.mp b.orthonormal i j, fun j => ?_⟩
      have hi (i : w) : ⟪b i, (α A x).symm (b j)⟫_ℂ = ⟪V i (A, x), b j⟫_ℂ := by
        rw [hx i]; conv_lhs => rw [← (α A x).inner_map_map (b i) ((α A x).symm (b j)), (α A x).apply_symm_apply]
      rw [parseval_tsum_enorm b ((α A x).symm (b j)) hi, (α A x).symm.norm_map, b.orthonormal.1 j]; simp
    refine LinearIsometryEquiv.ext fun v => (hαm_on_good (A, x) hgood v).unique
      (((b.hasSum_repr v).map (α A x).toLinearIsometry.toContinuousLinearMap (α A x).continuous).congr_fun fun i => by simp [hx i])

end SU11Lift
end TachyonicMackey
end
end SymmetryPhysics.Spacetime.Wigner
