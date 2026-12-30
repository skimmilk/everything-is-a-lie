/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D.DiracFockResolvent4D
import SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D.PolarUniqueness4D

/-!
# Full Fermionic Fock-Space Antilinear Polar-Decomposition Uniqueness

Establishes the Balakrishnan square-root identity for `diracFockResolvent hm s hs = (Δ + s² I)⁻¹`
on `FermionicFockHilbert m` and proves full Fock-space antilinear polar-decomposition uniqueness
(`diracFock_polar_unique`) via `antilinear_polar_decomposition_unique`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Set
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Balakrishnan Integral Formula on `FermionicFockHilbert m` -/

private lemma continuous_balakrishnan_kernel (n : ℕ) :
    Continuous fun p : ℝ × E3N n =>
      ((fockWeight n p.2 ^ 2 / (fockWeight n p.2 ^ 2 + p.1 ^ 2) : ℝ) : ℂ) :=
  Complex.continuous_ofReal.comp (((continuous_fockWeight n).comp continuous_snd |>.pow 2).div
    ((((continuous_fockWeight n).comp continuous_snd).pow 2).add (continuous_fst.pow 2)) fun p =>
      ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_pos (fockWeight_pos n p.2)) (sq_nonneg p.1)))

private lemma balakrishnan_norm_row {n : ℕ} (z : ℂ) (ξ : E3N n) :
    (∫ s in Set.Ioi (0 : ℝ), ‖((fockWeight n ξ ^ 2 / (fockWeight n ξ ^ 2 + s ^ 2) : ℝ) : ℂ) * z‖) =
      Real.pi / 2 * (fockWeight n ξ * ‖z‖) := by
  have h1 : (fun s : ℝ => ‖((fockWeight n ξ ^ 2 / (fockWeight n ξ ^ 2 + s ^ 2) : ℝ) : ℂ) * z‖) =
      fun s => (fockWeight n ξ ^ 2 / (fockWeight n ξ ^ 2 + s ^ 2)) * ‖z‖ := funext fun s => by
    rw [Complex.norm_mul, Complex.norm_real, Real.norm_of_nonneg (by have := fockWeight_pos n ξ; positivity)]
  rw [h1, integral_mul_const, integral_Ioi_sq_div_sq_add_sq (fockWeight_pos n ξ)]; ring

private lemma L2_norm_mul_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f g : Lp ℂ 2 μ) :
    (∫ x, ‖f x‖ * ‖g x‖ ∂μ) ≤ ‖f‖ * ‖g‖ := by
  have ha := (Lp.memLp f).norm
  have hb := (Lp.memLp g).norm
  have h1 := norm_inner_le_norm (𝕜 := ℝ) (ha.toLp _) (hb.toLp _)
  have hL : ⟪ha.toLp _, hb.toLp _⟫_ℝ = ∫ x, ‖f x‖ * ‖g x‖ ∂μ := by
    rw [L2.inner_def]; refine integral_congr_ae ?_
    filter_upwards [ha.coeFn_toLp, hb.coeFn_toLp] with x h1' h2'
    rw [h1', h2', real_inner_eq_re_inner]; simp [mul_comm]
  have hn1 : ‖ha.toLp _‖ = ‖f‖ := by rw [Lp.norm_toLp, Lp.norm_def]; exact congr_arg ENNReal.toReal (eLpNorm_norm _)
  have hn2 : ‖hb.toLp _‖ = ‖g‖ := by rw [Lp.norm_toLp, Lp.norm_def]; exact congr_arg ENNReal.toReal (eLpNorm_norm _)
  rw [hL, hn1, hn2, Real.norm_of_nonneg (integral_nonneg fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))] at h1
  exact h1

private def balakrishnanF {n : ℕ} (f g : Lp ℂ 2 (volume : Measure (E3N n))) (s : ℝ) (ξ : E3N n) : ℂ :=
  ((fockWeight n ξ ^ 2 / (fockWeight n ξ ^ 2 + s ^ 2) : ℝ) : ℂ) * ⟪f ξ, g ξ⟫_ℂ

private lemma balakrishnanF_aestronglyMeasurable {n : ℕ} (f g : Lp ℂ 2 (volume : Measure (E3N n))) :
    AEStronglyMeasurable (Function.uncurry (balakrishnanF f g)) ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) :=
  (continuous_balakrishnan_kernel n).aestronglyMeasurable.mul
    ((L2.integrable_inner (𝕜 := ℂ) f g).aestronglyMeasurable.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd)

private lemma balakrishnanF_integrable {n : ℕ} (f g gδ : Lp ℂ 2 (volume : Measure (E3N n)))
    (hgδ : (gδ : E3N n → ℂ) =ᵐ[volume] fun ξ => (fockWeight n ξ : ℂ) * g ξ) :
    Integrable (Function.uncurry (balakrishnanF f g)) ((volume.restrict (Set.Ioi (0 : ℝ))).prod volume) := by
  rw [integrable_prod_iff' (balakrishnanF_aestronglyMeasurable f g)]
  refine ⟨ae_of_all _ fun ξ =>
    ((integrableOn_Ioi_sq_div_sq_add_sq (fockWeight_pos n ξ)).ofReal).mul_const (⟪f ξ, g ξ⟫_ℂ), ?_⟩
  have hrow : (fun ξ : E3N n => ∫ s in Set.Ioi (0 : ℝ), ‖Function.uncurry (balakrishnanF f g) (s, ξ)‖) =
      fun ξ => Real.pi / 2 * (fockWeight n ξ * ‖⟪f ξ, g ξ⟫_ℂ‖) :=
    funext fun ξ => balakrishnan_norm_row (⟪f ξ, g ξ⟫_ℂ) ξ
  rw [hrow]
  refine ((L2.integrable_inner (𝕜 := ℂ) f gδ).norm.const_mul (Real.pi / 2)).congr ?_
  filter_upwards [hgδ] with ξ hξ
  rw [hξ, show ⟪f ξ, (fockWeight n ξ : ℂ) * g ξ⟫_ℂ = (fockWeight n ξ : ℂ) * ⟪f ξ, g ξ⟫_ℂ by
    simp only [RCLike.inner_apply]; ring, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (fockWeight_pos n ξ).le]

private lemma balakrishnan_abstract_bs {n : ℕ} (f g gδ : Lp ℂ 2 (volume : Measure (E3N n)))
    (hgδ : (gδ : E3N n → ℂ) =ᵐ[volume] fun ξ => (fockWeight n ξ : ℂ) * g ξ)
    (fbs : ℝ → ℂ) (hslice : ∀ s ∈ Set.Ioi (0 : ℝ), fbs s = ∫ ξ, balakrishnanF f g s ξ) :
    ((2 / Real.pi : ℝ) : ℂ) * ∫ s in Set.Ioi (0 : ℝ), fbs s = ⟪f, gδ⟫_ℂ ∧
    IntegrableOn fbs (Set.Ioi 0) volume ∧
    ∫ s in Set.Ioi (0 : ℝ), ‖fbs s‖ ≤ (Real.pi / 2) * (‖f‖ * ‖gδ‖) := by
  have hF_int := balakrishnanF_integrable f g gδ hgδ
  have hint_s : IntegrableOn fbs (Set.Ioi 0) volume :=
    hF_int.integral_prod_left.congr ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => (hslice s hs).symm)
  refine ⟨?_, hint_s, ?_⟩
  · rw [setIntegral_congr_fun measurableSet_Ioi hslice, integral_integral_swap hF_int, L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [hgδ] with ξ hξ
    have hlin : ∫ s in Set.Ioi (0 : ℝ), balakrishnanF f g s ξ =
        ((∫ s in Set.Ioi (0 : ℝ), fockWeight n ξ ^ 2 / (fockWeight n ξ ^ 2 + s ^ 2) : ℝ) : ℂ) * ⟪f ξ, g ξ⟫_ℂ := by
      unfold balakrishnanF; rw [integral_mul_const]
      congr 1; exact Complex.ofRealCLM.integral_comp_comm (integrableOn_Ioi_sq_div_sq_add_sq (fockWeight_pos n ξ))
    rw [hlin, integral_Ioi_sq_div_sq_add_sq (fockWeight_pos n ξ), hξ]
    simp only [RCLike.inner_apply]; push_cast; field_simp [Real.pi_ne_zero]
  · have hle1 : ∫ s in Set.Ioi (0 : ℝ), ‖fbs s‖ ≤ ∫ s in Set.Ioi (0 : ℝ), ∫ ξ, ‖balakrishnanF f g s ξ‖ :=
      integral_mono_ae hint_s.norm hF_int.norm.integral_prod_left
        ((ae_restrict_mem measurableSet_Ioi).mono fun s hs => by
          dsimp only; rw [hslice s hs]; exact norm_integral_le_integral_norm _)
    rw [integral_integral_swap hF_int.norm] at hle1
    have hrow : (∫ ξ : E3N n, ∫ s in Set.Ioi (0 : ℝ), ‖balakrishnanF f g s ξ‖) =
        ∫ ξ : E3N n, Real.pi / 2 * (fockWeight n ξ * ‖⟪f ξ, g ξ⟫_ℂ‖) :=
      integral_congr_ae (ae_of_all _ fun ξ => balakrishnan_norm_row (⟪f ξ, g ξ⟫_ℂ) ξ)
    have heq : (∫ ξ : E3N n, Real.pi / 2 * (fockWeight n ξ * ‖⟪f ξ, g ξ⟫_ℂ‖)) =
        Real.pi / 2 * ∫ ξ : E3N n, ‖f ξ‖ * ‖gδ ξ‖ := by
      rw [integral_const_mul]; congr 1; refine integral_congr_ae ?_
      filter_upwards [hgδ] with ξ hξ
      rw [hξ, RCLike.inner_apply, norm_mul, norm_mul, Complex.norm_conj,
        Complex.norm_real, Real.norm_of_nonneg (fockWeight_pos n ξ).le]; ring
    rw [hrow, heq] at hle1
    exact hle1.trans (mul_le_mul_of_nonneg_left (L2_norm_mul_integral_le f gδ) (by positivity))

private lemma diracSectorResolvent_balakrishnan_bs {m : ℝ} (hm : 0 < m) (n : ℕ)
    (v : diracSectorDeltaHalfDomain hm n) (hv2 : diracSectorDeltaHalf hm n v ∈ diracSectorDeltaHalfDomain hm n)
    (wn : SectorLp (diracModeMeasure m) false n) (bs : Fin n → Bool × Fin 2) :
    let fbs : ℝ → ℂ := fun s =>
      if hs : 0 < s then ⟪diracRapidityFourierN hm n wn.1 bs,
        diracRapidityFourierN hm n (diracSectorResolvent hm n s hs (diracSectorDeltaHalf hm n ⟨diracSectorDeltaHalf hm n v, hv2⟩)).1 bs⟫_ℂ else 0
    ((2 / Real.pi : ℝ) : ℂ) * ∫ s in Set.Ioi (0 : ℝ), fbs s =
      ⟪diracRapidityFourierN hm n wn.1 bs, diracRapidityFourierN hm n (diracSectorDeltaHalf hm n v).1 bs⟫_ℂ ∧
    IntegrableOn fbs (Set.Ioi 0) volume ∧
    ∫ s in Set.Ioi (0 : ℝ), ‖fbs s‖ ≤ (Real.pi / 2) * (‖diracRapidityFourierN hm n wn.1 bs‖ *
      ‖diracRapidityFourierN hm n (diracSectorDeltaHalf hm n v).1 bs‖) :=
  balakrishnan_abstract_bs
    (diracRapidityFourierN hm n wn.1 bs)
    (diracRapidityFourierN hm n v.1.1 bs)
    (diracRapidityFourierN hm n (diracSectorDeltaHalf hm n v).1 bs)
    (diracRapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) v bs)
    _ fun s hs => by
      dsimp only; rw [dif_pos (Set.mem_Ioi.mp hs), L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [diracRapidityFourierN_sectorResolvent hm n s (Set.mem_Ioi.mp hs) _ bs,
        diracRapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) ⟨_, hv2⟩ bs,
        diracRapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) v bs] with ξ h1 h2 h3
      rw [h1, h2, h3]
      simp only [balakrishnanF, RCLike.inner_apply, div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv,
        Complex.ofReal_pow, Complex.ofReal_add]; ring

private lemma diracSectorResolvent_balakrishnan {m : ℝ} (hm : 0 < m) (n : ℕ)
    (v : diracSectorDeltaHalfDomain hm n) (hv2 : diracSectorDeltaHalf hm n v ∈ diracSectorDeltaHalfDomain hm n)
    (wn : SectorLp (diracModeMeasure m) false n) :
    let gsec : ℝ → ℂ := fun s =>
      if hs : 0 < s then ⟪wn, diracSectorResolvent hm n s hs (diracSectorDeltaHalf hm n ⟨diracSectorDeltaHalf hm n v, hv2⟩)⟫_ℂ else 0
    ((2 / Real.pi : ℝ) : ℂ) * ∫ s in Set.Ioi (0 : ℝ), gsec s = ⟪wn, diracSectorDeltaHalf hm n v⟫_ℂ ∧
    (∫⁻ s in Set.Ioi (0 : ℝ), ‖gsec s‖ₑ) ≤ ENNReal.ofReal ((Real.pi / 2) * (‖wn‖ * ‖diracSectorDeltaHalf hm n v‖)) ∧
    AEStronglyMeasurable gsec (volume.restrict (Set.Ioi 0)) := by
  intro gsec
  let fbs (bs : Fin n → Bool × Fin 2) (s : ℝ) : ℂ :=
    if hs : 0 < s then ⟪diracRapidityFourierN hm n wn.1 bs,
      diracRapidityFourierN hm n (diracSectorResolvent hm n s hs (diracSectorDeltaHalf hm n ⟨diracSectorDeltaHalf hm n v, hv2⟩)).1 bs⟫_ℂ else 0
  have hterm (s : ℝ) : gsec s = ∑ bs : Fin n → Bool × Fin 2, fbs bs s := by
    dsimp only [gsec, fbs]; split_ifs with hs
    · change ⟪wn.1, (diracSectorResolvent hm n s hs (diracSectorDeltaHalf hm n ⟨diracSectorDeltaHalf hm n v, hv2⟩)).1⟫_ℂ = _
      rw [← (diracRapidityFourierN hm n).inner_map_map, PiLp.inner_apply]
    · simp
  have hbs (bs : Fin n → Bool × Fin 2) := diracSectorResolvent_balakrishnan_bs hm n v hv2 wn bs
  have hg_int : IntegrableOn gsec (Set.Ioi 0) volume :=
    (integrable_finsetSum Finset.univ fun bs _ => (hbs bs).2.1).congr (ae_of_all _ fun s => (hterm s).symm)
  refine ⟨?_, ?_, hg_int.aestronglyMeasurable⟩
  · change ((2 / Real.pi : ℝ) : ℂ) * ∫ s in Set.Ioi (0 : ℝ), gsec s = ⟪wn.1, (diracSectorDeltaHalf hm n v).1⟫_ℂ
    rw [← (diracRapidityFourierN hm n).inner_map_map, PiLp.inner_apply]
    calc ((2 / Real.pi : ℝ) : ℂ) * ∫ s in Set.Ioi (0 : ℝ), gsec s
        = ((2 / Real.pi : ℝ) : ℂ) * ∫ s in Set.Ioi (0 : ℝ), ∑ bs, fbs bs s := by congr 1; exact integral_congr_ae (ae_of_all _ hterm)
      _ = ((2 / Real.pi : ℝ) : ℂ) * ∑ bs, ∫ s in Set.Ioi (0 : ℝ), fbs bs s := by congr 1; exact integral_finsetSum Finset.univ fun bs _ => (hbs bs).2.1
      _ = ∑ bs, ((2 / Real.pi : ℝ) : ℂ) * ∫ s in Set.Ioi (0 : ℝ), fbs bs s := Finset.mul_sum _ _ _
      _ = _ := Finset.sum_congr rfl fun bs _ => (hbs bs).1
  · rw [← ofReal_integral_norm_eq_lintegral_enorm hg_int]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : ∫ s in Set.Ioi (0 : ℝ), ‖gsec s‖ ≤ ∑ bs : Fin n → Bool × Fin 2, ∫ s in Set.Ioi (0 : ℝ), ‖fbs bs s‖ := by
      rw [← integral_finsetSum Finset.univ fun bs _ => (hbs bs).2.1.norm]
      exact integral_mono hg_int.norm (integrable_finsetSum Finset.univ fun bs _ => (hbs bs).2.1.norm) fun s => by
        rw [hterm s]; exact norm_sum_le _ _
    refine h1.trans ((Finset.sum_le_sum fun bs _ => (hbs bs).2.2).trans ?_)
    rw [← Finset.mul_sum]; refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun bs : Fin n → Bool × Fin 2 => ‖diracRapidityFourierN hm n wn.1 bs‖)
      (fun bs => ‖diracRapidityFourierN hm n (diracSectorDeltaHalf hm n v).1 bs‖)
    have hn1 : ∑ bs, ‖diracRapidityFourierN hm n wn.1 bs‖ ^ 2 = ‖wn‖ ^ 2 := by
      rw [← PiLp.norm_sq_eq_of_L2, (diracRapidityFourierN hm n).norm_map]; rfl
    have hn2 : ∑ bs, ‖diracRapidityFourierN hm n (diracSectorDeltaHalf hm n v).1 bs‖ ^ 2 = ‖diracSectorDeltaHalf hm n v‖ ^ 2 := by
      rw [← PiLp.norm_sq_eq_of_L2, (diracRapidityFourierN hm n).norm_map]; rfl
    rw [hn1, hn2] at hcs
    nlinarith [Finset.sum_nonneg fun bs (_ : bs ∈ Finset.univ) => mul_nonneg (norm_nonneg (diracRapidityFourierN hm n wn.1 bs))
      (norm_nonneg (diracRapidityFourierN hm n (diracSectorDeltaHalf hm n v).1 bs)),
      mul_nonneg (norm_nonneg wn) (norm_nonneg (diracSectorDeltaHalf hm n v))]

private lemma diracFockResolvent_balakrishnan {m : ℝ} (hm : 0 < m)
    (u : diracFockDeltaHalfDomain hm) (hu2 : diracFockDeltaHalf hm u ∈ diracFockDeltaHalfDomain hm)
    (w : FermionicFockHilbert m) :
    ((2 / Real.pi : ℝ) : ℂ) * ∫ s : ℝ in Set.Ioi 0,
        (if hs : 0 < s then ⟪w, diracFockResolvent hm s hs (diracFockDeltaHalf hm ⟨_, hu2⟩)⟫_ℂ else 0) =
      ⟪w, diracFockDeltaHalf hm u⟫_ℂ := by
  let gsec (n : ℕ) (s : ℝ) : ℂ :=
    if hs : 0 < s then ⟪w n, diracSectorResolvent hm n s hs (diracSectorDeltaHalf hm n ⟨diracSectorDeltaHalf hm n ⟨u.1 n, u.2.1 n⟩, hu2.1 n⟩)⟫_ℂ else 0
  have hsec (n : ℕ) := diracSectorResolvent_balakrishnan hm n ⟨u.1 n, u.2.1 n⟩ (hu2.1 n) (w n)
  have htsum_eq (s : ℝ) : (if hs : 0 < s then ⟪w, diracFockResolvent hm s hs (diracFockDeltaHalf hm ⟨_, hu2⟩)⟫_ℂ else 0) =
      ∑' n : ℕ, gsec n s := by
    dsimp only [gsec]; split_ifs with hs
    · exact lp.inner_eq_tsum (𝕜 := ℂ) w (diracFockResolvent hm s hs (diracFockDeltaHalf hm ⟨_, hu2⟩))
    · simp
  have hlint_ne : (∑' n : ℕ, ∫⁻ s in Set.Ioi (0 : ℝ), ‖gsec n s‖ₑ) ≠ ⊤ := by
    have hcoeff : Summable fun n : ℕ => (Real.pi / 2) * (‖w n‖ * ‖diracFockDeltaHalf hm u n‖) :=
      (((fermionicFockHilbert_summable_norm_sq m w).add (fermionicFockHilbert_summable_norm_sq m (diracFockDeltaHalf hm u))).of_nonneg_of_le
        (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        fun n => by nlinarith [sq_nonneg (‖w n‖ - ‖diracFockDeltaHalf hm u n‖)]).mul_left (Real.pi / 2)
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top (by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hcoeff]
      exact ENNReal.tsum_le_tsum fun n => (hsec n).2.1)
  exact (congr_arg (((2 / Real.pi : ℝ) : ℂ) * ·)
    ((integral_congr_ae (ae_of_all _ htsum_eq)).trans (integral_tsum (fun n => (hsec n).2.2) hlint_ne))).trans <|
    tsum_mul_left.symm.trans <| (tsum_congr fun n => (hsec n).1).trans (lp.inner_eq_tsum (𝕜 := ℂ) w (diracFockDeltaHalf hm u)).symm

/-! ### Section 2: Full Fermionic Fock-Space Antilinear Polar-Decomposition Uniqueness -/

/-- **Full Fermionic Fock-Space Antilinear Polar-Decomposition Uniqueness:**
Any positive self-adjoint `B` on `diracFockDeltaHalfDomain hm` and antiunitary `J'` satisfying
`J' (B Φ) = J (Δ^{1/2} Φ)` on `diracFockDeltaHalfDomain hm` must satisfy `B = Δ^{1/2}` and `J' = J`. -/
theorem diracFock_polar_unique {m : ℝ} (hm : 0 < m)
    (B : diracFockDeltaHalfDomain hm →ₗ[ℂ] FermionicFockHilbert m)
    (J' : FermionicFockHilbert m ≃ₗᵢ⋆[ℂ] FermionicFockHilbert m)
    (hB_symm : ∀ u v : diracFockDeltaHalfDomain hm, ⟪B u, v.1⟫_ℂ = ⟪u.1, B v⟫_ℂ)
    (hB_pos : ∀ u : diracFockDeltaHalfDomain hm, 0 ≤ (⟪u.1, B u⟫_ℂ).re)
    (hB_sa : ∀ {χ η : FermionicFockHilbert m},
      (∀ u : diracFockDeltaHalfDomain hm, ⟪B u, χ⟫_ℂ = ⟪u.1, η⟫_ℂ) →
      ∃ hχ : χ ∈ diracFockDeltaHalfDomain hm, B ⟨χ, hχ⟩ = η)
    (hpol : ∀ u : diracFockDeltaHalfDomain hm, J' (B u) = diracWedgeConjFock hm (diracFockDeltaHalf hm u)) :
    (∀ u : diracFockDeltaHalfDomain hm, B u = diracFockDeltaHalf hm u) ∧
    (∀ Ψ : FermionicFockHilbert m, J' Ψ = diracWedgeConjFock hm Ψ) :=
  antilinear_polar_decomposition_unique
    (diracFockDeltaHalf hm) B (diracWedgeConjFock hm) J'
    (diracFockDeltaHalf_symm hm)
    (fun u => ⟨diracFockDeltaHalf_nonneg hm u,
      Complex.conj_eq_iff_im.mp ((inner_conj_symm (diracFockDeltaHalf hm u) u.1).trans
        (diracFockDeltaHalf_symm hm u u))⟩)
    (diracFockDeltaHalf_strict hm)
    (diracFockDeltaHalf_core hm)
    hB_symm
    (fun u => ⟨hB_pos u, Complex.conj_eq_iff_im.mp ((inner_conj_symm (B u) u.1).trans (hB_symm u u))⟩)
    hB_sa hpol
    (diracFockResolvent hm)
    (diracFockResolvent_symm hm)
    (diracFockResolvent_inv hm)
    (diracFockResolvent_comm_Asq hm)
    (diracFockResolvent_balakrishnan hm)
    (fun v hv => by
      obtain ⟨h0, heq⟩ := diracFockDeltaHalf_core hm (χ := 0) (η := v) fun u hu2 =>
        (inner_zero_right (diracFockDeltaHalf hm u)).trans (hv u hu2).symm
      exact heq.symm.trans ((congr_arg (diracFockDeltaHalf hm) (Subtype.ext rfl : (⟨0, h0⟩ : diracFockDeltaHalfDomain hm) = 0)).trans (map_zero _)))
    (fun v hv => by
      obtain ⟨hvD, heq⟩ := diracFockDeltaHalf_selfAdjoint hm (y := v) (z := 0) fun u =>
        (hv u).trans (inner_zero_right u.1).symm
      exact congr_arg Subtype.val (diracFockDeltaHalf_injective hm (heq.trans (map_zero _).symm)))

end
end SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D
