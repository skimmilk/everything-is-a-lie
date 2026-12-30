/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D.DiracRapiditySpectral4D
import SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D.PolarUniqueness4D

/-!
# 1-Particle Dirac Antilinear Polar-Decomposition Uniqueness

Constructs the 1-particle Dirac resolvent family `diracResolvent1 hm s hs = (δ₁ + s²)⁻¹` on
`Lp ℂ 2 (diracModeMeasure m)` and proves uniqueness of the antilinear polar decomposition
`J' ∘ B = J₁ ∘ δ₁^{1/2}` (`diracOneParticle_polar_unique`) via the Balakrishnan integral
formula from `PolarUniqueness4D`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal

noncomputable section

private lemma continuous_deltaOneHalfWeight : Continuous deltaOneHalfWeight := by
  unfold deltaOneHalfWeight; fun_prop

private lemma memLp_diracResolvent1_slice {m : ℝ} (hm : 0 < m) (s : ℝ) (hs : 0 < s)
    (φ : Lp ℂ 2 (diracModeMeasure m)) (bs : Bool × Fin 2) :
    MemLp (fun ξ : EuclideanSpace ℝ (Fin 3) =>
      (((deltaOneHalfWeight ξ ^ 2 + s ^ 2)⁻¹ : ℝ) : ℂ) * diracRapidityFourier1 hm φ bs ξ) 2 volume := by
  have hc : Continuous fun ξ : EuclideanSpace ℝ (Fin 3) => (((deltaOneHalfWeight ξ ^ 2 + s ^ 2)⁻¹ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp ((continuous_deltaOneHalfWeight.pow 2 |>.add continuous_const).inv₀ fun ξ =>
      ne_of_gt (add_pos (sq_pos_of_pos (deltaOneHalfWeight_pos ξ)) (sq_pos_of_pos hs)))
  refine ((Lp.memLp (diracRapidityFourier1 hm φ bs)).norm.const_mul (s⁻¹ ^ 2)).mono'
    (hc.aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) (ae_of_all _ fun ξ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by have := deltaOneHalfWeight_pos ξ; positivity)]
  exact mul_le_mul_of_nonneg_right
    (by rw [inv_pow]; exact inv_anti₀ (sq_pos_of_pos hs) (le_add_of_nonneg_left (sq_nonneg _))) (norm_nonneg _)

private def diracResolvent1 {m : ℝ} (hm : 0 < m) (s : ℝ) (hs : 0 < s) (φ : Lp ℂ 2 (diracModeMeasure m)) :
    Lp ℂ 2 (diracModeMeasure m) :=
  (diracRapidityFourier1 hm).symm (WithLp.toLp 2 fun bs => (memLp_diracResolvent1_slice hm s hs φ bs).toLp _)

private lemma diracResolvent1_coeFn {m : ℝ} (hm : 0 < m) (s : ℝ) (hs : 0 < s)
    (φ : Lp ℂ 2 (diracModeMeasure m)) (bs : Bool × Fin 2) :
    (diracRapidityFourier1 hm (diracResolvent1 hm s hs φ) bs : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      fun ξ => (((deltaOneHalfWeight ξ ^ 2 + s ^ 2)⁻¹ : ℝ) : ℂ) * diracRapidityFourier1 hm φ bs ξ := by
  unfold diracResolvent1; rw [(diracRapidityFourier1 hm).apply_symm_apply]
  exact (memLp_diracResolvent1_slice hm s hs φ bs).coeFn_toLp

private lemma diracDeltaOneHalf_trunc {m : ℝ} (hm : 0 < m) (φ : Lp ℂ 2 (diracModeMeasure m)) (R : ℝ) :
    ∃ u : Lp ℂ 2 (diracModeMeasure m), ∃ hu1 : u ∈ diracDeltaOneHalfDomain hm,
      diracDeltaOneHalf hm ⟨u, hu1⟩ ∈ diracDeltaOneHalfDomain hm ∧
      ∀ bs : Bool × Fin 2, (diracRapidityFourier1 hm u bs : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
        Set.indicator {ξ' : EuclideanSpace ℝ (Fin 3) | |ξ' 0| ≤ R} (diracRapidityFourier1 hm φ bs) := by
  let S : Set (EuclideanSpace ℝ (Fin 3)) := {ξ' | |ξ' 0| ≤ R}
  have hSm : MeasurableSet S := measurableSet_le ((EuclideanSpace.proj 0).continuous.abs.measurable) measurable_const
  have hmem_ind (bs : Bool × Fin 2) : MemLp (S.indicator (diracRapidityFourier1 hm φ bs)) 2 volume :=
    (Lp.memLp (diracRapidityFourier1 hm φ bs)).indicator hSm
  let u := (diracRapidityFourier1 hm).symm (WithLp.toLp 2 fun bs => (hmem_ind bs).toLp _)
  have hucoe (bs : Bool × Fin 2) : (diracRapidityFourier1 hm u bs : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume]
      S.indicator (diracRapidityFourier1 hm φ bs) := by
    dsimp only [u]; rw [(diracRapidityFourier1 hm).apply_symm_apply]; exact (hmem_ind bs).coeFn_toLp
  have hbd (k : ℕ) (bs : Bool × Fin 2) :
      MemLp (fun ξ => (deltaOneHalfWeight ξ : ℂ) ^ k * diracRapidityFourier1 hm u bs ξ) 2 volume := by
    refine ((Lp.memLp (diracRapidityFourier1 hm φ bs)).norm.const_mul ((Real.exp (2 * Real.pi ^ 2 * |R|)) ^ k)).mono'
      (((Complex.continuous_ofReal.comp continuous_deltaOneHalfWeight).pow k).aestronglyMeasurable.mul
        (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [hucoe bs] with ξ hξ
    rw [hξ, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (deltaOneHalfWeight_pos ξ).le]
    by_cases hS : ξ ∈ S
    · rw [Set.indicator_of_mem hS]
      have hle : deltaOneHalfWeight ξ ≤ Real.exp (2 * Real.pi ^ 2 * |R|) := by
        unfold deltaOneHalfWeight; apply Real.exp_le_exp.mpr
        nlinarith [le_abs_self (ξ 0), hS.trans (le_abs_self R), sq_nonneg Real.pi]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (deltaOneHalfWeight_pos ξ).le hle k) (norm_nonneg _)
    · rw [Set.indicator_of_notMem hS, norm_zero, mul_zero]; positivity
  have hu1 : u ∈ diracDeltaOneHalfDomain hm := fun bs => by
    change MemLp (fun ξ => (deltaOneHalfWeight ξ : ℂ) * diracRapidityFourier1 hm u bs ξ) 2 volume
    simpa only [pow_one] using hbd 1 bs
  have hu2 : diracDeltaOneHalf hm ⟨u, hu1⟩ ∈ diracDeltaOneHalfDomain hm := fun bs => by
    change MemLp (fun ξ => (deltaOneHalfWeight ξ : ℂ) * diracRapidityFourier1 hm (diracDeltaOneHalf hm ⟨u, hu1⟩) bs ξ) 2 volume
    refine (hbd 2 bs).ae_eq ?_
    filter_upwards [diracRapidityFourier1_deltaOneHalf hm ⟨u, hu1⟩ bs] with ξ hξ; rw [hξ]; ring
  exact ⟨u, hu1, hu2, hucoe⟩

private lemma diracDeltaOneHalf_core {m : ℝ} (hm : 0 < m) {χ η : Lp ℂ 2 (diracModeMeasure m)}
    (hadj : ∀ u : diracDeltaOneHalfDomain hm, diracDeltaOneHalf hm u ∈ diracDeltaOneHalfDomain hm →
      ⟪diracDeltaOneHalf hm u, χ⟫_ℂ = ⟪u.1, η⟫_ℂ) :
    ∃ hχ : χ ∈ diracDeltaOneHalfDomain hm, diracDeltaOneHalf hm ⟨χ, hχ⟩ = η := by
  have hae (bs : Bool × Fin 2) : (fun ξ => (deltaOneHalfWeight ξ : ℂ) * diracRapidityFourier1 hm χ bs ξ) =ᵐ[volume]
      diracRapidityFourier1 hm η bs := by
    have hball (R : ℕ) : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))),
        |ξ 0| ≤ (R : ℝ) → (deltaOneHalfWeight ξ : ℂ) * diracRapidityFourier1 hm χ bs ξ = diracRapidityFourier1 hm η bs ξ := by
      let S : Set (EuclideanSpace ℝ (Fin 3)) := {ξ' | |ξ' 0| ≤ (R : ℝ)}
      have hSm : MeasurableSet S := measurableSet_le ((EuclideanSpace.proj 0).continuous.abs.measurable) measurable_const
      have hdiff_mem : MemLp (S.indicator fun ξ => (deltaOneHalfWeight ξ : ℂ) * diracRapidityFourier1 hm χ bs ξ -
          diracRapidityFourier1 hm η bs ξ) 2 volume := by
        have h1 : MemLp (S.indicator fun ξ => (deltaOneHalfWeight ξ : ℂ) * diracRapidityFourier1 hm χ bs ξ) 2 volume := by
          refine ((Lp.memLp (diracRapidityFourier1 hm χ bs)).norm.const_mul (Real.exp (2 * Real.pi ^ 2 * |(R : ℝ)|))).mono'
            (((Complex.continuous_ofReal.comp continuous_deltaOneHalfWeight).aestronglyMeasurable.mul
              (Lp.aestronglyMeasurable _)).indicator hSm) (ae_of_all _ fun ξ => ?_)
          by_cases hS : ξ ∈ S
          · rw [Set.indicator_of_mem hS, norm_mul, Complex.norm_real, Real.norm_of_nonneg (deltaOneHalfWeight_pos ξ).le]
            refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
            unfold deltaOneHalfWeight; apply Real.exp_le_exp.mpr
            nlinarith [le_abs_self (ξ 0), hS.trans (le_abs_self (R : ℝ)), sq_nonneg Real.pi]
          · rw [Set.indicator_of_notMem hS, norm_zero]; positivity
        exact (h1.sub ((Lp.memLp (diracRapidityFourier1 hm η bs)).indicator hSm)).ae_eq
          (ae_of_all _ fun ξ => by by_cases hS : ξ ∈ S <;> simp [hS])
      let d := hdiff_mem.toLp _
      let w := (diracRapidityFourier1 hm).symm (WithLp.toLp 2 fun bs' => if bs' = bs then d else 0)
      have hw_bs : diracRapidityFourier1 hm w bs = d := by
        dsimp only [w]; rw [(diracRapidityFourier1 hm).apply_symm_apply]; simp
      have hw_ne (bs' : Bool × Fin 2) (hne : bs' ≠ bs) : diracRapidityFourier1 hm w bs' = 0 := by
        dsimp only [w]; rw [(diracRapidityFourier1 hm).apply_symm_apply]; simp [hne]
      have hbd_w (k : ℕ) (bs' : Bool × Fin 2) :
          MemLp (fun ξ => (deltaOneHalfWeight ξ : ℂ) ^ k * diracRapidityFourier1 hm w bs' ξ) 2 volume := by
        by_cases hbs' : bs' = bs
        · subst hbs'; rw [hw_bs]
          refine ((Lp.memLp d).norm.const_mul ((Real.exp (2 * Real.pi ^ 2 * |(R : ℝ)|)) ^ k)).mono'
            (((Complex.continuous_ofReal.comp continuous_deltaOneHalfWeight).pow k).aestronglyMeasurable.mul
              (Lp.aestronglyMeasurable d)) ?_
          filter_upwards [hdiff_mem.coeFn_toLp] with ξ hξ
          change ‖(deltaOneHalfWeight ξ : ℂ) ^ k * d ξ‖ ≤ _
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg (deltaOneHalfWeight_pos ξ).le]
          by_cases hS : ξ ∈ S
          · have hle : deltaOneHalfWeight ξ ≤ Real.exp (2 * Real.pi ^ 2 * |(R : ℝ)|) := by
              unfold deltaOneHalfWeight; apply Real.exp_le_exp.mpr
              nlinarith [le_abs_self (ξ 0), hS.trans (le_abs_self (R : ℝ)), sq_nonneg Real.pi]
            exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (deltaOneHalfWeight_pos ξ).le hle k) (norm_nonneg _)
          · have hd0 : d ξ = 0 := by rw [hξ, Set.indicator_of_notMem hS]
            rw [hd0, norm_zero, mul_zero]; positivity
        · rw [hw_ne bs' hbs']
          exact (MemLp.zero (p := 2) (μ := volume)).ae_eq
            ((Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))).mono fun ξ hξ => by dsimp only; rw [hξ, Pi.zero_apply, mul_zero])
      have hw1 : w ∈ diracDeltaOneHalfDomain hm := fun bs' => by
        change MemLp (fun ξ => (deltaOneHalfWeight ξ : ℂ) * diracRapidityFourier1 hm w bs' ξ) 2 volume
        simpa only [pow_one] using hbd_w 1 bs'
      have hw2 : diracDeltaOneHalf hm ⟨w, hw1⟩ ∈ diracDeltaOneHalfDomain hm := fun bs' => by
        change MemLp (fun ξ => (deltaOneHalfWeight ξ : ℂ) * diracRapidityFourier1 hm (diracDeltaOneHalf hm ⟨w, hw1⟩) bs' ξ) 2 volume
        refine (hbd_w 2 bs').ae_eq ?_
        filter_upwards [diracRapidityFourier1_deltaOneHalf hm ⟨w, hw1⟩ bs'] with ξ hξ; rw [hξ]; ring
      have hδother (bs' : Bool × Fin 2) (hne : bs' ≠ bs) :
          diracRapidityFourier1 hm (diracDeltaOneHalf hm ⟨w, hw1⟩) bs' = 0 := Lp.ext <| by
        filter_upwards [diracRapidityFourier1_deltaOneHalf hm ⟨w, hw1⟩ bs',
          Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))] with ξ h1 h2
        rw [h1, hw_ne bs' hne, h2, Pi.zero_apply, mul_zero]
      have hself0 : ⟪w, w⟫_ℂ = 0 := by
        have hinner : ⟪diracDeltaOneHalf hm ⟨w, hw1⟩, χ⟫_ℂ - ⟪w, η⟫_ℂ = 0 := sub_eq_zero.mpr (hadj ⟨w, hw1⟩ hw2)
        rw [← (diracRapidityFourier1 hm).inner_map_map, ← (diracRapidityFourier1 hm).inner_map_map w,
          PiLp.inner_apply, PiLp.inner_apply,
          Finset.sum_eq_single bs (fun bs' _ hne => by rw [hδother bs' hne, inner_zero_left]) (by simp),
          Finset.sum_eq_single bs (fun bs' _ hne => by rw [hw_ne bs' hne, inner_zero_left]) (by simp)] at hinner
        rw [← (diracRapidityFourier1 hm).inner_map_map, PiLp.inner_apply,
          Finset.sum_eq_single bs (fun bs' _ hne => by rw [hw_ne bs' hne, inner_zero_left]) (by simp), hw_bs]
        rw [L2.inner_def, L2.inner_def, ← integral_sub (L2.integrable_inner _ _) (L2.integrable_inner _ _)] at hinner
        rw [L2.inner_def]
        refine (integral_congr_ae ?_).trans hinner
        filter_upwards [hdiff_mem.coeFn_toLp, diracRapidityFourier1_deltaOneHalf hm ⟨w, hw1⟩ bs] with ξ hd hδ
        rw [hw_bs] at hδ ⊢; change ⟪d ξ, d ξ⟫_ℂ = _
        rw [hδ]; by_cases hS : ξ ∈ S
        · have hd_val : d ξ = (deltaOneHalfWeight ξ : ℂ) * diracRapidityFourier1 hm χ bs ξ - diracRapidityFourier1 hm η bs ξ := by
            rw [hd, Set.indicator_of_mem hS]
          simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal, hd_val]
          ring
        · have hd0 : d ξ = 0 := by rw [hd, Set.indicator_of_notMem hS]
          simp [hd0]
      have hw0 : w = 0 := (inner_self_eq_zero (𝕜 := ℂ)).mp hself0
      have hlp0 : d = 0 := by
        have h := congr_arg (fun z => diracRapidityFourier1 hm z bs) hw0
        rw [hw_bs, map_zero] at h; exact h
      filter_upwards [hdiff_mem.coeFn_toLp, Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))] with ξ h1 h2 hS
      have hS' : ξ ∈ S := hS
      change d ξ = _ at h1; rw [hlp0, h2, Pi.zero_apply, Set.indicator_of_mem hS'] at h1; exact sub_eq_zero.mp h1.symm
    filter_upwards [ae_all_iff.mpr hball] with ξ hξ
    obtain ⟨R, hR⟩ := exists_nat_ge |ξ 0|; exact hξ R hR
  have hχ : χ ∈ diracDeltaOneHalfDomain hm := fun bs => (Lp.memLp (diracRapidityFourier1 hm η bs)).ae_eq (hae bs).symm
  refine ⟨hχ, (diracRapidityFourier1 hm).injective ?_⟩
  ext bs : 1; apply Lp.ext
  filter_upwards [diracRapidityFourier1_deltaOneHalf hm ⟨χ, hχ⟩ bs, hae bs] with ξ h1 h2; exact h1.trans h2

private lemma diracResolvent1_inv {m : ℝ} (hm : 0 < m) (s : ℝ) (hs : 0 < s) (φ : Lp ℂ 2 (diracModeMeasure m)) :
    ∃ h1 : diracResolvent1 hm s hs φ ∈ diracDeltaOneHalfDomain hm,
      ∃ h2 : diracDeltaOneHalf hm ⟨diracResolvent1 hm s hs φ, h1⟩ ∈ diracDeltaOneHalfDomain hm,
        diracDeltaOneHalf hm ⟨diracDeltaOneHalf hm ⟨diracResolvent1 hm s hs φ, h1⟩, h2⟩ +
          ((s ^ 2 : ℝ) : ℂ) • diracResolvent1 hm s hs φ = φ := by
  have h1 : diracResolvent1 hm s hs φ ∈ diracDeltaOneHalfDomain hm := fun bs => by
    change MemLp (fun ξ => (deltaOneHalfWeight ξ : ℂ) * diracRapidityFourier1 hm (diracResolvent1 hm s hs φ) bs ξ) 2 volume
    have hbd (ξ : EuclideanSpace ℝ (Fin 3)) : deltaOneHalfWeight ξ * (deltaOneHalfWeight ξ ^ 2 + s ^ 2)⁻¹ ≤ (2 * s)⁻¹ := by
      have hw := deltaOneHalfWeight_pos ξ
      rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm, ← div_le_iff₀ (by positivity), div_inv_eq_mul]
      nlinarith [sq_nonneg (deltaOneHalfWeight ξ - s)]
    refine ((Lp.memLp (diracRapidityFourier1 hm φ bs)).norm.const_mul (2 * s)⁻¹).mono'
      ((Complex.continuous_ofReal.comp continuous_deltaOneHalfWeight).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [diracResolvent1_coeFn hm s hs φ bs] with ξ hξ
    rw [hξ, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (deltaOneHalfWeight_pos ξ).le, Real.norm_of_nonneg (by have := deltaOneHalfWeight_pos ξ; positivity), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hbd ξ) (norm_nonneg _)
  have h2 : diracDeltaOneHalf hm ⟨diracResolvent1 hm s hs φ, h1⟩ ∈ diracDeltaOneHalfDomain hm := fun bs => by
    change MemLp (fun ξ => (deltaOneHalfWeight ξ : ℂ) * diracRapidityFourier1 hm (diracDeltaOneHalf hm ⟨_, h1⟩) bs ξ) 2 volume
    refine (Lp.memLp (diracRapidityFourier1 hm φ bs)).norm.mono'
      ((Complex.continuous_ofReal.comp continuous_deltaOneHalfWeight).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _)) ?_
    filter_upwards [diracRapidityFourier1_deltaOneHalf hm ⟨_, h1⟩ bs, diracResolvent1_coeFn hm s hs φ bs] with ξ hδ hξ
    rw [hδ, hξ, norm_mul, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
      Real.norm_of_nonneg (deltaOneHalfWeight_pos ξ).le,
      Real.norm_of_nonneg (by have := deltaOneHalfWeight_pos ξ; positivity)]
    have hle : deltaOneHalfWeight ξ * (deltaOneHalfWeight ξ * (deltaOneHalfWeight ξ ^ 2 + s ^ 2)⁻¹) ≤ 1 := by
      rw [← mul_assoc, ← sq, ← div_eq_mul_inv, div_le_one (by have := deltaOneHalfWeight_pos ξ; positivity)]
      exact le_add_of_nonneg_right (sq_nonneg s)
    calc _ = (deltaOneHalfWeight ξ * (deltaOneHalfWeight ξ * (deltaOneHalfWeight ξ ^ 2 + s ^ 2)⁻¹)) * ‖diracRapidityFourier1 hm φ bs ξ‖ := by ring
      _ ≤ 1 * ‖diracRapidityFourier1 hm φ bs ξ‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      _ = _ := one_mul _
  refine ⟨h1, h2, (diracRapidityFourier1 hm).injective ?_⟩
  ext bs : 1; rw [map_add, map_smul, PiLp.add_apply, PiLp.smul_apply]; apply Lp.ext
  filter_upwards [Lp.coeFn_add (diracRapidityFourier1 hm (diracDeltaOneHalf hm ⟨_, h2⟩) bs)
      (((s ^ 2 : ℝ) : ℂ) • diracRapidityFourier1 hm (diracResolvent1 hm s hs φ) bs),
    Lp.coeFn_smul ((s ^ 2 : ℝ) : ℂ) (diracRapidityFourier1 hm (diracResolvent1 hm s hs φ) bs),
    diracRapidityFourier1_deltaOneHalf hm ⟨_, h2⟩ bs, diracRapidityFourier1_deltaOneHalf hm ⟨_, h1⟩ bs,
    diracResolvent1_coeFn hm s hs φ bs] with ξ hadd hsm hδ2 hδ1 hres
  rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hδ2, hδ1, hres]
  have hpos : ((deltaOneHalfWeight ξ ^ 2 + s ^ 2 : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ne_of_gt (add_pos (sq_pos_of_pos (deltaOneHalfWeight_pos ξ)) (sq_pos_of_pos hs)))
  push_cast at hpos ⊢; field_simp [hpos]

private lemma diracResolvent1_balakrishnan {m : ℝ} (hm : 0 < m) (u : diracDeltaOneHalfDomain hm)
    (hu2 : diracDeltaOneHalf hm u ∈ diracDeltaOneHalfDomain hm) (w : Lp ℂ 2 (diracModeMeasure m)) :
    ((2 / Real.pi : ℝ) : ℂ) * ∫ s : ℝ in Set.Ioi 0,
        (if hs : 0 < s then ⟪w, diracResolvent1 hm s hs (diracDeltaOneHalf hm ⟨_, hu2⟩)⟫_ℂ else 0) =
      ⟪w, diracDeltaOneHalf hm u⟫_ℂ := by
  rw [← (diracRapidityFourier1 hm).inner_map_map w, PiLp.inner_apply]
  let fbs (bs : Bool × Fin 2) (s : ℝ) : ℂ :=
    if hs : 0 < s then ⟪diracRapidityFourier1 hm w bs,
      diracRapidityFourier1 hm (diracResolvent1 hm s hs (diracDeltaOneHalf hm ⟨_, hu2⟩)) bs⟫_ℂ else 0
  have hterm (s : ℝ) : (if hs : 0 < s then ⟪w, diracResolvent1 hm s hs (diracDeltaOneHalf hm ⟨_, hu2⟩)⟫_ℂ else 0) =
      ∑ bs : Bool × Fin 2, fbs bs s := by
    dsimp only [fbs]
    split_ifs with hs; · rw [← (diracRapidityFourier1 hm).inner_map_map, PiLp.inner_apply]
    · simp
  have hbs_eq (bs : Bool × Fin 2) :
      ((2 / Real.pi : ℝ) : ℂ) * ∫ s in Set.Ioi (0 : ℝ), fbs bs s =
        ⟪diracRapidityFourier1 hm w bs, diracRapidityFourier1 hm (diracDeltaOneHalf hm u) bs⟫_ℂ ∧
      IntegrableOn (fbs bs) (Set.Ioi 0) volume := by
    let F : ℝ × EuclideanSpace ℝ (Fin 3) → ℂ := fun p =>
      ((deltaOneHalfWeight p.2 ^ 2 / (deltaOneHalfWeight p.2 ^ 2 + p.1 ^ 2) : ℝ) : ℂ) *
        ⟪diracRapidityFourier1 hm w bs p.2, diracRapidityFourier1 hm u.1 bs p.2⟫_ℂ
    have hF_meas : AEStronglyMeasurable F ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
      have hc : Continuous fun p : ℝ × EuclideanSpace ℝ (Fin 3) =>
          ((deltaOneHalfWeight p.2 ^ 2 / (deltaOneHalfWeight p.2 ^ 2 + p.1 ^ 2) : ℝ) : ℂ) :=
        Complex.continuous_ofReal.comp (((continuous_deltaOneHalfWeight.comp continuous_snd).pow 2).div
          (((continuous_deltaOneHalfWeight.comp continuous_snd).pow 2).add (continuous_fst.pow 2)) fun p => by
            have := deltaOneHalfWeight_pos p.2; positivity)
      have hi : AEStronglyMeasurable (fun ξ => ⟪diracRapidityFourier1 hm w bs ξ, diracRapidityFourier1 hm u.1 bs ξ⟫_ℂ) volume :=
        (L2.integrable_inner (diracRapidityFourier1 hm w bs) (diracRapidityFourier1 hm u.1 bs)).aestronglyMeasurable
      exact hc.aestronglyMeasurable.mul (hi.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)
    have hF_int : Integrable F ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
      rw [integrable_prod_iff' hF_meas]; refine ⟨ae_of_all _ fun ξ => ?_, ?_⟩
      · exact ((integrableOn_Ioi_sq_div_sq_add_sq (deltaOneHalfWeight_pos ξ)).ofReal).mul_const
          ⟪diracRapidityFourier1 hm w bs ξ, diracRapidityFourier1 hm u.1 bs ξ⟫_ℂ
      · have hnorm (ξ : EuclideanSpace ℝ (Fin 3)) : ∫ s in Set.Ioi (0 : ℝ), ‖F (s, ξ)‖ =
            Real.pi / 2 * (deltaOneHalfWeight ξ * ‖⟪diracRapidityFourier1 hm w bs ξ, diracRapidityFourier1 hm u.1 bs ξ⟫_ℂ‖) := by
          have h1 : (fun s : ℝ => ‖F (s, ξ)‖) = fun s => (deltaOneHalfWeight ξ ^ 2 / (deltaOneHalfWeight ξ ^ 2 + s ^ 2)) *
              ‖⟪diracRapidityFourier1 hm w bs ξ, diracRapidityFourier1 hm u.1 bs ξ⟫_ℂ‖ := funext fun s => by
            dsimp only [F]; rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (by have := deltaOneHalfWeight_pos ξ; positivity)]
          rw [h1, integral_mul_const, integral_Ioi_sq_div_sq_add_sq (deltaOneHalfWeight_pos ξ)]; ring
        simp_rw [hnorm]; refine ((L2.integrable_inner (𝕜 := ℂ) (diracRapidityFourier1 hm w bs)
          (diracRapidityFourier1 hm (diracDeltaOneHalf hm u) bs)).norm.const_mul (Real.pi / 2)).congr ?_
        filter_upwards [diracRapidityFourier1_deltaOneHalf hm u bs] with ξ hξ
        rw [hξ, show ⟪diracRapidityFourier1 hm w bs ξ, (deltaOneHalfWeight ξ : ℂ) * diracRapidityFourier1 hm u.1 bs ξ⟫_ℂ =
          (deltaOneHalfWeight ξ : ℂ) * ⟪diracRapidityFourier1 hm w bs ξ, diracRapidityFourier1 hm u.1 bs ξ⟫_ℂ by
            simp only [RCLike.inner_apply]; ring,
          norm_mul, Complex.norm_real, Real.norm_of_nonneg (deltaOneHalfWeight_pos ξ).le]
    have hslice_eq : ∀ s ∈ Set.Ioi (0 : ℝ), fbs bs s = ∫ ξ, F (s, ξ) := fun s hs => by
      dsimp only [fbs]
      rw [dif_pos (Set.mem_Ioi.mp hs), L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [diracResolvent1_coeFn hm s (Set.mem_Ioi.mp hs) (diracDeltaOneHalf hm ⟨_, hu2⟩) bs,
        diracRapidityFourier1_deltaOneHalf hm ⟨_, hu2⟩ bs, diracRapidityFourier1_deltaOneHalf hm u bs] with ξ h1 h2 h3
      rw [h1, h2, h3]
      simp only [F, RCLike.inner_apply, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_pow, Complex.ofReal_add]
      ring
    have hint_s : IntegrableOn (fbs bs) (Set.Ioi 0) volume := by
      have hae : (fun s => ∫ ξ, F (s, ξ)) =ᵐ[volume.restrict (Set.Ioi (0 : ℝ))] fbs bs :=
        (ae_restrict_mem measurableSet_Ioi).mono fun s hs => (hslice_eq s hs).symm
      exact hF_int.integral_prod_left.congr hae
    refine ⟨?_, hint_s⟩
    rw [setIntegral_congr_fun measurableSet_Ioi hslice_eq, integral_integral_swap hF_int, L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [diracRapidityFourier1_deltaOneHalf hm u bs] with ξ hξ
    have hlin : ∫ s in Set.Ioi (0 : ℝ), F (s, ξ) =
        ((∫ s in Set.Ioi (0 : ℝ), deltaOneHalfWeight ξ ^ 2 / (deltaOneHalfWeight ξ ^ 2 + s ^ 2) : ℝ) : ℂ) *
          ⟪diracRapidityFourier1 hm w bs ξ, diracRapidityFourier1 hm u.1 bs ξ⟫_ℂ := by
      dsimp only [F]; rw [integral_mul_const]
      congr 1
      exact Complex.ofRealCLM.integral_comp_comm (integrableOn_Ioi_sq_div_sq_add_sq (deltaOneHalfWeight_pos ξ))
    rw [hlin, integral_Ioi_sq_div_sq_add_sq (deltaOneHalfWeight_pos ξ), hξ]
    simp only [RCLike.inner_apply]; push_cast; field_simp [Real.pi_ne_zero]
  calc ((2 / Real.pi : ℝ) : ℂ) * ∫ s : ℝ in Set.Ioi 0,
        (if hs : 0 < s then ⟪w, diracResolvent1 hm s hs (diracDeltaOneHalf hm ⟨_, hu2⟩)⟫_ℂ else 0)
      = ((2 / Real.pi : ℝ) : ℂ) * ∫ s in Set.Ioi (0 : ℝ), ∑ bs : Bool × Fin 2, fbs bs s := by
          congr 1; exact integral_congr_ae (ae_of_all _ hterm)
    _ = ((2 / Real.pi : ℝ) : ℂ) * ∑ bs : Bool × Fin 2, ∫ s in Set.Ioi (0 : ℝ), fbs bs s := by
          congr 1; exact integral_finsetSum Finset.univ fun bs _ => (hbs_eq bs).2
    _ = ∑ bs : Bool × Fin 2, ((2 / Real.pi : ℝ) : ℂ) * ∫ s in Set.Ioi (0 : ℝ), fbs bs s := Finset.mul_sum _ _ _
    _ = ∑ bs : Bool × Fin 2, ⟪diracRapidityFourier1 hm w bs, diracRapidityFourier1 hm (diracDeltaOneHalf hm u) bs⟫_ℂ :=
          Finset.sum_congr rfl fun bs _ => (hbs_eq bs).1

/-- **1-Particle Antilinear Polar-Decomposition Uniqueness:**
Any positive self-adjoint `B` on `diracDeltaOneHalfDomain hm` and antiunitary `J'` satisfying
`J' (B ψ) = J₁ (δ₁^{1/2} ψ)` on `diracDeltaOneHalfDomain hm` must satisfy `B = δ₁^{1/2}` and `J' = J₁`. -/
theorem diracOneParticle_polar_unique {m : ℝ} (hm : 0 < m)
    (B : diracDeltaOneHalfDomain hm →ₗ[ℂ] Lp ℂ 2 (diracModeMeasure m))
    (J' : Lp ℂ 2 (diracModeMeasure m) ≃ₗᵢ⋆[ℂ] Lp ℂ 2 (diracModeMeasure m))
    (hB_symm : ∀ u v : diracDeltaOneHalfDomain hm, ⟪B u, v.1⟫_ℂ = ⟪u.1, B v⟫_ℂ)
    (hB_pos : ∀ u : diracDeltaOneHalfDomain hm, 0 ≤ (⟪u.1, B u⟫_ℂ).re ∧ (⟪u.1, B u⟫_ℂ).im = 0)
    (hB_sa : ∀ {χ η : Lp ℂ 2 (diracModeMeasure m)},
      (∀ u : diracDeltaOneHalfDomain hm, ⟪B u, χ⟫_ℂ = ⟪u.1, η⟫_ℂ) →
      ∃ hχ : χ ∈ diracDeltaOneHalfDomain hm, B ⟨χ, hχ⟩ = η)
    (hpol : ∀ u : diracDeltaOneHalfDomain hm, J' (B u) = diracWedgeConjOneParticle hm (diracDeltaOneHalf hm u)) :
    (∀ u : diracDeltaOneHalfDomain hm, B u = diracDeltaOneHalf hm u) ∧
    (∀ φ : Lp ℂ 2 (diracModeMeasure m), J' φ = diracWedgeConjOneParticle hm φ) := by
  refine antilinear_polar_decomposition_unique (diracDeltaOneHalf hm) B (diracWedgeConjOneParticle hm) J'
    (diracDeltaOneHalf_symm hm) (diracDeltaOneHalf_nonneg hm) (diracDeltaOneHalf_strict hm) (diracDeltaOneHalf_core hm)
    hB_symm hB_pos hB_sa hpol (diracResolvent1 hm) ?_ (diracResolvent1_inv hm) ?_ (diracResolvent1_balakrishnan hm) ?_ ?_
  · intro s hs φ ψ
    rw [← (diracRapidityFourier1 hm).inner_map_map, ← (diracRapidityFourier1 hm).inner_map_map φ, PiLp.inner_apply, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun bs _ => ?_
    rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [diracResolvent1_coeFn hm s hs φ bs, diracResolvent1_coeFn hm s hs ψ bs] with ξ h1 h2
    rw [h1, h2]; simp only [RCLike.inner_apply, map_mul, Complex.conj_ofReal]; ring
  · intro s hs u hu2 h1 h2
    apply (diracRapidityFourier1 hm).injective; ext bs : 1; apply Lp.ext
    filter_upwards [diracRapidityFourier1_deltaOneHalf hm ⟨_, h2⟩ bs, diracRapidityFourier1_deltaOneHalf hm ⟨_, h1⟩ bs,
      diracResolvent1_coeFn hm s hs u.1 bs, diracResolvent1_coeFn hm s hs (diracDeltaOneHalf hm ⟨_, hu2⟩) bs,
      diracRapidityFourier1_deltaOneHalf hm ⟨_, hu2⟩ bs, diracRapidityFourier1_deltaOneHalf hm u bs] with ξ ha hb hc hd he hf
    rw [ha, hb, hc, hd, he, hf]; ring
  · intro v hv
    refine (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
    rw [← (diracRapidityFourier1 hm).inner_map_map, PiLp.inner_apply]; refine Finset.sum_eq_zero fun bs _ => ?_
    have hae0 : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))), diracRapidityFourier1 hm v bs ξ = 0 := by
      have hball (R : ℕ) : ∀ᵐ ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))), |ξ 0| ≤ (R : ℝ) → diracRapidityFourier1 hm v bs ξ = 0 := by
        obtain ⟨u, hu1, hu2, hucoe⟩ := diracDeltaOneHalf_trunc hm v (R : ℝ)
        have h0 := hv ⟨u, hu1⟩ hu2; rw [← (diracRapidityFourier1 hm).inner_map_map, PiLp.inner_apply] at h0
        let SR : Set (EuclideanSpace ℝ (Fin 3)) := {ξ' | |ξ' 0| ≤ (R : ℝ)}
        have hint_bs (bs' : Bool × Fin 2) : Integrable (fun ξ : EuclideanSpace ℝ (Fin 3) =>
            if |ξ 0| ≤ (R : ℝ) then ‖diracRapidityFourier1 hm v bs' ξ‖ ^ 2 else 0) volume :=
          (((Lp.memLp (diracRapidityFourier1 hm v bs')).norm.integrable_sq).indicator
            (measurableSet_le ((EuclideanSpace.proj 0).continuous.abs.measurable) measurable_const : MeasurableSet SR)).congr
            (ae_of_all _ fun ξ => by by_cases hS : |ξ 0| ≤ (R : ℝ) <;> simp [Set.indicator, hS])
        have hre : ∫ ξ : EuclideanSpace ℝ (Fin 3), ∑ bs' : Bool × Fin 2,
            (if |ξ 0| ≤ (R : ℝ) then ‖diracRapidityFourier1 hm v bs' ξ‖ ^ 2 else 0) = 0 := by
          have h1 := congr_arg Complex.re h0; rw [Complex.zero_re, Complex.re_sum] at h1
          have hterm (bs' : Bool × Fin 2) : (⟪diracRapidityFourier1 hm u bs', diracRapidityFourier1 hm v bs'⟫_ℂ).re =
              ∫ ξ, if |ξ 0| ≤ (R : ℝ) then ‖diracRapidityFourier1 hm v bs' ξ‖ ^ 2 else 0 := by
            rw [L2.inner_def, ← RCLike.re_eq_complex_re, ← integral_re (L2.integrable_inner _ _)]
            refine integral_congr_ae ((hucoe bs').mono fun ξ hξ => ?_)
            change (⟪diracRapidityFourier1 hm u bs' ξ, diracRapidityFourier1 hm v bs' ξ⟫_ℂ).re = _
            rw [hξ]; dsimp only; by_cases hS : ξ ∈ SR
            · have hS' : |ξ 0| ≤ (R : ℝ) := hS
              rw [Set.indicator_of_mem hS, if_pos hS', RCLike.inner_apply, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
            · have hS' : ¬ |ξ 0| ≤ (R : ℝ) := hS
              rw [Set.indicator_of_notMem hS, if_neg hS', inner_zero_left, Complex.zero_re]
          simp_rw [hterm] at h1; rw [integral_finsetSum Finset.univ fun bs' _ => hint_bs bs']; exact h1
        have hae := (integral_eq_zero_iff_of_nonneg (fun ξ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
          (integrable_finsetSum Finset.univ fun bs' _ => hint_bs bs')).mp hre
        exact hae.mono fun ξ hξ hS => by
          have h0' := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => by split_ifs <;> positivity).mp hξ bs (Finset.mem_univ bs)
          rw [if_pos hS] at h0'; exact norm_eq_zero.mp (sq_eq_zero_iff.mp h0')
      filter_upwards [ae_all_iff.mpr hball] with ξ hξ; obtain ⟨R, hR⟩ := exists_nat_ge |ξ 0|; exact hξ R hR
    have h0 : diracRapidityFourier1 hm v bs = 0 := Lp.ext <| by
      filter_upwards [hae0, Lp.coeFn_zero ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))] with ξ h1 h2; exact h1.trans h2.symm
    rw [h0, inner_zero_left]
  · intro v hv
    obtain ⟨hv1, hv0⟩ := diracDeltaOneHalf_selfAdjoint hm (χ := v) (η := 0) fun u => by rw [hv u, inner_zero_right]
    exact diracDeltaOneHalf_strict hm ⟨v, hv1⟩ (by rw [hv0, inner_zero_right, Complex.zero_re])

end
end SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D
