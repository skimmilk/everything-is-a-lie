/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.YangMills2DWittenSymplecticVolume
import EverythingIsALie.Lie.GaussianPoissonSummation
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Analysis.Calculus.SmoothSeries

/-!
# Atiyah–Bott / Goldman Symplectic Form, Exact `ℂℙⁿ` Fubini–Study Volume, and `T²` / `S²` Non-Abelian Localization

Establishes the geometric symplectic foundation and genus-`0, 1` instanton localization formulas
for 2D `SU(2)` Yang–Mills theory:

1. **Atiyah–Bott / Goldman symplectic form on `H¹(Σ_g; ℝ)` and `H¹(Σ_g; 𝔰𝔲(2))`:**
   skew-symmetry, non-degeneracy, and exact `O(3) ⊇ SO(3)` adjoint invariance.
2. **Exact `2n`-dimensional Fubini–Study symplectic volume of `ℂℙⁿ` (`n ≥ 1`):**
   evaluated via layer-cake integration and the 1D change of variables `t = u^{n+1}` on `(0, 1)` to
   `1 / n!`, specializing at `n = 3` (the Narasimhan–Ramanan (1969) model `ℂℙ³` of untwisted `ℳ₂(SU(2))`)
   to `1 / 6 = wittenSymplecticVolume 2`.
3. **Exact non-Abelian localization / instanton expansions on `T²` (`g = 1`) and `S²` (`g = 0`):**
   exact Poisson-summed instanton representations of `heatKernelPartition 1 A` and
   `heatKernelPartition 0 A` for every `A > 0` over all `U(1) ⊂ SU(2)` Yang–Mills critical points
   with classical action `4π² k² / A`.
-/

namespace EverythingIsALie.Bridge.YangMills2DWittenLocalization

open scoped Matrix Real ENNReal BigOperators
open Filter Topology MeasureTheory
open EverythingIsALie.Bridge.YangMills2DSU2
open EverythingIsALie.Bridge.YangMills2DWittenSymplecticVolume
open EverythingIsALie.Lie.VanDerBlij

noncomputable section

/-! ### 1. Atiyah–Bott / Goldman Symplectic Form on `H¹(Σ_g; ℝ)` and `H¹(Σ_g; 𝔰𝔲(2))` -/

/-- Canonical Atiyah–Bott / Goldman skew-symmetric bilinear form on `H¹(Σ_g; ℝ) ≅ (ℝ × ℝ)^g`. -/
def atiyahBottForm (g : ℕ) (X Y : Fin g → ℝ × ℝ) : ℝ :=
  ∑ i : Fin g, ((X i).1 * (Y i).2 - (X i).2 * (Y i).1)

/-- Canonical Atiyah–Bott / Goldman skew-symmetric bilinear form on
`H¹(Σ_g; 𝔰𝔲(2)) ≅ (ℝ³ × ℝ³)^g` using the adjoint-invariant inner product on `𝔰𝔲(2) ≅ ℝ³`. -/
def atiyahBottSU2Form (g : ℕ) (X Y : Fin g → (Fin 3 → ℝ) × (Fin 3 → ℝ)) : ℝ :=
  ∑ i : Fin g, (dotProduct (X i).1 (Y i).2 - dotProduct (X i).2 (Y i).1)

theorem atiyahBottForm_skew (g : ℕ) (X Y : Fin g → ℝ × ℝ) :
    atiyahBottForm g Y X = -atiyahBottForm g X Y := by
  unfold atiyahBottForm
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem atiyahBottForm_self (g : ℕ) (X : Fin g → ℝ × ℝ) :
    atiyahBottForm g X X = 0 := by
  unfold atiyahBottForm
  exact Finset.sum_eq_zero fun _ _ => by ring

theorem atiyahBottForm_nondegenerate (g : ℕ) (X : Fin g → ℝ × ℝ)
    (hX : ∀ Y, atiyahBottForm g X Y = 0) : X = 0 := by
  funext i
  have h1 : (X i).1 = 0 := by
    have hY := hX (fun j => if j = i then (0, 1) else (0, 0))
    simp only [atiyahBottForm] at hY
    rw [Finset.sum_eq_single i] at hY
    · simpa using hY
    · intro j _ hji; simp [hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  have h2 : (X i).2 = 0 := by
    have hY := hX (fun j => if j = i then (1, 0) else (0, 0))
    simp only [atiyahBottForm] at hY
    rw [Finset.sum_eq_single i] at hY
    · simpa using hY
    · intro j _ hji; simp [hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  exact Prod.ext h1 h2

theorem atiyahBottSU2Form_skew (g : ℕ) (X Y : Fin g → (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    atiyahBottSU2Form g Y X = -atiyahBottSU2Form g X Y := by
  unfold atiyahBottSU2Form
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [dotProduct_comm (Y i).1 (X i).2, dotProduct_comm (Y i).2 (X i).1]; ring

theorem atiyahBottSU2Form_self (g : ℕ) (X : Fin g → (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    atiyahBottSU2Form g X X = 0 := by
  unfold atiyahBottSU2Form
  exact Finset.sum_eq_zero fun i _ => by rw [dotProduct_comm (X i).1 (X i).2]; ring

theorem atiyahBottSU2Form_nondegenerate (g : ℕ) (X : Fin g → (Fin 3 → ℝ) × (Fin 3 → ℝ))
    (hX : ∀ Y, atiyahBottSU2Form g X Y = 0) : X = 0 := by
  funext i
  apply Prod.ext
  · funext a
    have hY := hX (fun j => if j = i then (0, Pi.single a 1) else (0, 0))
    simp only [atiyahBottSU2Form] at hY
    rw [Finset.sum_eq_single i] at hY
    · simpa [dotProduct_single] using hY
    · intro j _ hji; simp [hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  · funext a
    have hY := hX (fun j => if j = i then (Pi.single a 1, 0) else (0, 0))
    simp only [atiyahBottSU2Form] at hY
    rw [Finset.sum_eq_single i] at hY
    · simpa [dotProduct_single] using hY
    · intro j _ hji; simp [hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim

/-- Exact `O(3) ⊇ SO(3)` adjoint invariance of the Atiyah–Bott / Goldman symplectic form on
`H¹(Σ_g; 𝔰𝔲(2))`. -/
theorem atiyahBottSU2Form_adjoint_inv (g : ℕ) (R : Matrix (Fin 3) (Fin 3) ℝ)
    (hR : R ∈ Matrix.orthogonalGroup (Fin 3) ℝ)
    (X Y : Fin g → (Fin 3 → ℝ) × (Fin 3 → ℝ)) :
    atiyahBottSU2Form g (fun i => (R *ᵥ (X i).1, R *ᵥ (X i).2))
      (fun i => (R *ᵥ (Y i).1, R *ᵥ (Y i).2)) = atiyahBottSU2Form g X Y := by
  have hRtR : Rᵀ * R = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hR
  have hdot : ∀ u v : Fin 3 → ℝ, dotProduct (R *ᵥ u) (R *ᵥ v) = dotProduct u v := fun u v => by
    rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec, hRtR,
      Matrix.one_mulVec]
  unfold atiyahBottSU2Form
  exact Finset.sum_congr rfl fun i _ => by rw [hdot, hdot]

/-! ### 2. Exact `2n`-Dimensional Fubini–Study Symplectic Volume of `ℂℙⁿ` -/

/-- Affine-chart Fubini–Study symplectic volume of `ℂℙⁿ` normalized by `∫_{ℂℙ¹} ω_FS = 1`. -/
def cpNFubiniStudyVolume (n : ℕ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin (2 * n)), (1 / (Real.pi ^ n * (1 + ‖x‖ ^ 2) ^ (n + 1)))

/-- Fubini–Study symplectic volume of `ℂℙ³` (the Narasimhan–Ramanan (1969) model of untwisted `ℳ₂(SU(2))`). -/
def cp3FubiniStudyVolume : ℝ := cpNFubiniStudyVolume 3

/-- **Exact `2n`-Dimensional Fubini–Study Symplectic Volume of `ℂℙⁿ` (`n ≥ 1`):**
evaluated via layer-cake integration and the 1D substitution `t = u^{n+1}` on `(0, 1)`. -/
theorem integral_cpN_fubiniStudy_volume {n : ℕ} (hn : 1 ≤ n) :
    ∫ x : EuclideanSpace ℝ (Fin (2 * n)),
      (1 / (Real.pi ^ n * (1 + ‖x‖ ^ 2) ^ (n + 1))) = 1 / (n.factorial : ℝ) := by
  have : Nonempty (Fin (2 * n)) := ⟨⟨0, by omega⟩⟩
  let f : EuclideanSpace ℝ (Fin (2 * n)) → ℝ := fun x => 1 / (1 + ‖x‖ ^ 2) ^ (n + 1)
  have hf_cont : Continuous f :=
    continuous_const.div ((continuous_const.add (continuous_norm.pow 2)).pow (n + 1))
      fun x => pow_ne_zero _ (by positivity)
  have hf_nn : 0 ≤ᵐ[volume] f := Filter.Eventually.of_forall fun x => by simp only [f]; positivity
  let c : ℝ := Real.pi ^ n / (n.factorial : ℝ)
  have hc_nn : 0 ≤ c := by positivity
  have hsuper_ge : ∀ t : ℝ, 1 ≤ t → {x : EuclideanSpace ℝ (Fin (2 * n)) | t < f x} = ∅ := by
    intro t ht; ext x
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt, f]
    have hge1 : (1 : ℝ) ≤ (1 + ‖x‖ ^ 2) ^ (n + 1) := one_le_pow₀ (by linarith [sq_nonneg ‖x‖])
    exact ((div_le_one (by positivity)).mpr hge1).trans ht
  have hsuper_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      {x : EuclideanSpace ℝ (Fin (2 * n)) | t < f x} =
        Metric.ball (0 : EuclideanSpace ℝ (Fin (2 * n)))
          (Real.sqrt (t⁻¹ ^ (1 / ((n : ℝ) + 1)) - 1)) := by
    intro t ht
    have hinv_gt : 1 < t⁻¹ := (one_lt_inv₀ ht.1).mpr ht.2
    have hpow_rpow : (t⁻¹ ^ (1 / ((n : ℝ) + 1))) ^ (n + 1) = t⁻¹ := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ t⁻¹)]
      have hexp : (1 / ((n : ℝ) + 1)) * ((n + 1 : ℕ) : ℝ) = 1 := by
        push_cast; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
      rw [hexp, Real.rpow_one]
    ext x
    simp only [Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right, f]
    have hden_pos : (0 : ℝ) < (1 + ‖x‖ ^ 2) ^ (n + 1) := pow_pos (by positivity) _
    constructor
    · intro hlt
      rw [one_div] at hlt
      have h1 : (1 + ‖x‖ ^ 2) ^ (n + 1) < t⁻¹ := (lt_inv_comm₀ hden_pos ht.1).mpr hlt
      have h2 : 1 + ‖x‖ ^ 2 < t⁻¹ ^ (1 / ((n : ℝ) + 1)) := by
        by_contra hge; push Not at hge
        have hpow := pow_le_pow_left₀ (by positivity) hge (n + 1)
        rw [hpow_rpow] at hpow; linarith
      exact (Real.lt_sqrt (norm_nonneg x)).mpr (by linarith)
    · intro hlt
      have hsq : ‖x‖ ^ 2 < t⁻¹ ^ (1 / ((n : ℝ) + 1)) - 1 := (Real.lt_sqrt (norm_nonneg x)).mp hlt
      have hpow : (1 + ‖x‖ ^ 2) ^ (n + 1) < t⁻¹ := by
        rw [← hpow_rpow]
        exact pow_lt_pow_left₀ (by linarith) (by positivity) (Nat.succ_ne_zero n)
      rw [one_div]
      exact (lt_inv_comm₀ hden_pos ht.1).mp hpow
  have hvol_Ioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      volume {x : EuclideanSpace ℝ (Fin (2 * n)) | t < f x} =
        ENNReal.ofReal (c * (t⁻¹ ^ (1 / ((n : ℝ) + 1)) - 1) ^ n) := by
    intro t ht
    rw [hsuper_Ioo t ht, EuclideanSpace.volume_ball]
    have hinv_gt : 1 < t⁻¹ := (one_lt_inv₀ ht.1).mpr ht.2
    have hsub_nn : 0 ≤ t⁻¹ ^ (1 / ((n : ℝ) + 1)) - 1 :=
      sub_nonneg.mpr (Real.one_lt_rpow hinv_gt (by positivity)).le
    rw [Fintype.card_fin, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
      ← ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg _) _)]
    congr 1
    have hsqrt_pow : (Real.sqrt (t⁻¹ ^ (1 / ((n : ℝ) + 1)) - 1)) ^ (2 * n) =
        (t⁻¹ ^ (1 / ((n : ℝ) + 1)) - 1) ^ n := by
      rw [pow_mul, Real.sq_sqrt hsub_nn]
    have hpi_pow : (Real.sqrt Real.pi) ^ (2 * n) = Real.pi ^ n := by
      rw [pow_mul, Real.sq_sqrt Real.pi_pos.le]
    have hgam : Real.Gamma (((2 * n : ℕ) : ℝ) / 2 + 1) = (n.factorial : ℝ) := by
      rw [show ((2 * n : ℕ) : ℝ) / 2 + 1 = (n : ℝ) + 1 by push_cast; ring,
        Real.Gamma_nat_eq_factorial]
    rw [hsqrt_pow, hpi_pow, hgam]; simp only [c]; ring
  have hlint_eq : ∫⁻ x : EuclideanSpace ℝ (Fin (2 * n)), ENNReal.ofReal (f x) =
      ENNReal.ofReal c := by
    rw [MeasureTheory.lintegral_eq_lintegral_meas_lt volume hf_nn hf_cont.aemeasurable]
    have hrest : ∫⁻ t in Set.Ioi (0 : ℝ), volume {x : EuclideanSpace ℝ (Fin (2 * n)) | t < f x} =
        ∫⁻ t in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal (c * (t⁻¹ ^ (1 / ((n : ℝ) + 1)) - 1) ^ n) := by
      rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_indicator measurableSet_Ioo]
      refine lintegral_congr fun t => ?_
      by_cases ht1 : t ∈ Set.Ioo (0 : ℝ) 1
      · simp [Set.indicator_of_mem ht1, Set.indicator_of_mem (Set.mem_Ioi.mpr ht1.1),
          hvol_Ioo t ht1]
      · rw [Set.indicator_of_notMem ht1]
        by_cases ht0 : 0 < t
        · have hge1 : 1 ≤ t := by by_contra hlt; push Not at hlt; exact ht1 ⟨ht0, hlt⟩
          simp [Set.indicator_of_mem (Set.mem_Ioi.mpr ht0), hsuper_ge t hge1]
        · simp [Set.indicator_of_notMem (show t ∉ Set.Ioi (0 : ℝ) from ht0)]
    rw [hrest]
    let φ : ℝ → ℝ := fun u => u ^ (n + 1)
    have himg : φ '' Set.Ioo (0 : ℝ) 1 = Set.Ioo (0 : ℝ) 1 := by
      ext t; constructor
      · rintro ⟨u, ⟨hu0, hu1⟩, rfl⟩
        exact ⟨pow_pos hu0 _, pow_lt_one₀ hu0.le hu1 (Nat.succ_ne_zero n)⟩
      · rintro ⟨ht0, ht1⟩
        refine ⟨t ^ (1 / ((n : ℝ) + 1)),
          ⟨Real.rpow_pos_of_pos ht0 _, Real.rpow_lt_one ht0.le ht1 (by positivity)⟩, ?_⟩
        dsimp only [φ]
        rw [← Real.rpow_natCast, ← Real.rpow_mul ht0.le]
        have hexp : (1 / ((n : ℝ) + 1)) * ((n + 1 : ℕ) : ℝ) = 1 := by
          push_cast; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
        rw [hexp, Real.rpow_one]
    have hinj : Set.InjOn φ (Set.Ioo (0 : ℝ) 1) := fun u hu v hv huv => by
      dsimp only [φ] at huv
      rcases lt_trichotomy u v with hlt | rfl | hgt
      · exact absurd huv (ne_of_lt (pow_lt_pow_left₀ hlt hu.1.le (Nat.succ_ne_zero n)))
      · rfl
      · exact absurd huv (ne_of_gt (pow_lt_pow_left₀ hgt hv.1.le (Nat.succ_ne_zero n)))
    have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivWithinAt φ (((n + 1 : ℕ) : ℝ) * u ^ n) (Set.Ioo (0 : ℝ) 1) u := fun u _ =>
      (hasDerivAt_pow (n + 1) u).hasDerivWithinAt
    rw [← himg, MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo
      hderiv hinj]
    have hcongr : ∫⁻ u in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal |((n + 1 : ℕ) : ℝ) * u ^ n| *
          ENNReal.ofReal (c * ((φ u)⁻¹ ^ (1 / ((n : ℝ) + 1)) - 1) ^ n) =
        ∫⁻ u in Set.Ioo (0 : ℝ) 1, ENNReal.ofReal (c * (((n : ℝ) + 1) * (1 - u) ^ n)) := by
      refine setLIntegral_congr_fun measurableSet_Ioo fun u hu => ?_
      have hu0 : 0 < u := hu.1
      have hφinv : (φ u)⁻¹ ^ (1 / ((n : ℝ) + 1)) = u⁻¹ := by
        dsimp only [φ]
        rw [← inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (inv_nonneg.mpr hu0.le)]
        have hexp : ((n + 1 : ℕ) : ℝ) * (1 / ((n : ℝ) + 1)) = 1 := by
          push_cast; field_simp [show (n : ℝ) + 1 ≠ 0 by positivity]
        rw [hexp, Real.rpow_one]
      rw [hφinv, abs_of_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) * u ^ n),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      have hfactor : u ^ n * (u⁻¹ - 1) ^ n = (1 - u) ^ n := by
        rw [← mul_pow, mul_sub, mul_inv_cancel₀ hu0.ne', mul_one]
      push_cast
      calc ((n : ℝ) + 1) * u ^ n * (c * (u⁻¹ - 1) ^ n)
          = c * (((n : ℝ) + 1) * (u ^ n * (u⁻¹ - 1) ^ n)) := by ring
        _ = c * (((n : ℝ) + 1) * (1 - u) ^ n) := by rw [hfactor]
    rw [hcongr]
    have hcont_g : Continuous (fun u : ℝ => c * (((n : ℝ) + 1) * (1 - u) ^ n)) := by fun_prop
    have hnn_g : ∀ u ∈ Set.Icc (0 : ℝ) 1, 0 ≤ c * (((n : ℝ) + 1) * (1 - u) ^ n) := fun u hu => by
      have : 0 ≤ 1 - u := sub_nonneg.mpr hu.2; positivity
    have hftc : (∫ u in (0 : ℝ)..1, c * (((n : ℝ) + 1) * (1 - u) ^ n)) = c := by
      have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
          HasDerivAt (fun x : ℝ => -c * (1 - x) ^ (n + 1))
            (c * (((n : ℝ) + 1) * (1 - u) ^ n)) u := fun u _ => by
        have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) u := (hasDerivAt_id u).const_sub (1 : ℝ)
        exact ((h1.pow (n + 1)).const_mul (-c)).congr_deriv (by push_cast; ring)
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hcont_g.intervalIntegrable 0 1)]
      simp
    have hIoo_eq_Ioc : (volume.restrict (Set.Ioo (0 : ℝ) 1)) = volume.restrict (Set.Ioc (0 : ℝ) 1) :=
      Measure.restrict_congr_set Ioo_ae_eq_Ioc
    rw [hIoo_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal
      hcont_g.integrableOn_Ioc
      ((ae_restrict_iff' measurableSet_Ioc).mpr (Filter.Eventually.of_forall fun u hu =>
        hnn_g u ⟨hu.1.le, hu.2⟩)),
      ← intervalIntegral.integral_of_le zero_le_one, hftc]
  have hf_int_val : ∫ x : EuclideanSpace ℝ (Fin (2 * n)), f x = c := by
    rw [MeasureTheory.integral_eq_lintegral_of_nonneg_ae hf_nn hf_cont.aestronglyMeasurable,
      hlint_eq, ENNReal.toReal_ofReal hc_nn]
  have hrew : (fun x : EuclideanSpace ℝ (Fin (2 * n)) =>
      1 / (Real.pi ^ n * (1 + ‖x‖ ^ 2) ^ (n + 1))) = fun x => (1 / Real.pi ^ n) * f x := by
    funext x; simp only [f, one_div_mul_one_div]
  rw [hrew, integral_const_mul, hf_int_val]
  have hpi_ne : Real.pi ^ n ≠ 0 := pow_ne_zero _ Real.pi_ne_zero
  simp only [c]; field_simp [hpi_ne]

/-- Exact Fubini–Study symplectic volume of `ℂℙ³`: `1 / 6`, matching Witten's genus-2 `SU(2)`
symplectic volume `wittenSymplecticVolume 2`. -/
theorem cp3FubiniStudyVolume_eq_wittenSymplecticVolume_two :
    cp3FubiniStudyVolume = 1 / 6 ∧ cp3FubiniStudyVolume = wittenSymplecticVolume 2 := by
  have h3 : cp3FubiniStudyVolume = 1 / 6 := by
    unfold cp3FubiniStudyVolume cpNFubiniStudyVolume
    rw [integral_cpN_fubiniStudy_volume (by omega : 1 ≤ 3)]
    norm_num [Nat.factorial]
  exact ⟨h3, h3.trans wittenSymplecticVolume_two.symm⟩

/-! ### 3. Exact Non-Abelian Localization / Instanton Expansion on `T²` (`g = 1`) and `S²` (`g = 0`) -/

lemma summable_exp_neg_A_int_sq {A : ℝ} (hA : 0 < A) :
    Summable (fun m : ℤ => Real.exp (-A * (m : ℝ) ^ 2 / 4)) := by
  refine (summable_exp_neg_mul_int_sq (by positivity : 0 < A / 4)).congr fun m => ?_
  congr 1; ring

lemma summable_exp_neg_instanton_int_sq {A : ℝ} (hA : 0 < A) :
    Summable (fun k : ℤ => Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / A)) := by
  refine (summable_exp_neg_mul_int_sq (by positivity : 0 < 4 * Real.pi ^ 2 / A)).congr fun k => ?_
  congr 1; ring

lemma tsum_int_even_split {f : ℤ → ℝ} (hf : Summable f)
    (heven : ∀ n : ℕ, f (-(n + 1 : ℕ)) = f (n + 1 : ℕ)) :
    (∑' m : ℤ, f m) = f 0 + 2 * ∑' n : ℕ, f (n + 1 : ℕ) := by
  let eInt : (Unit ⊕ ℕ) ⊕ ℕ ≃ ℤ :=
    { toFun := fun o => match o with
        | Sum.inl (Sum.inl ()) => 0
        | Sum.inl (Sum.inr n) => (n + 1 : ℕ)
        | Sum.inr n => -(n + 1 : ℕ)
      invFun := fun m => match m with
        | Int.ofNat 0 => Sum.inl (Sum.inl ())
        | Int.ofNat (n + 1) => Sum.inl (Sum.inr n)
        | Int.negSucc n => Sum.inr n
      left_inv := fun o => by rcases o with (⟨⟩ | n) | n <;> rfl
      right_inv := fun m => by rcases m with (_ | n) | n <;> rfl }
  have hs1 : Summable (f ∘ eInt) := eInt.summable_iff.mpr hf
  have hsL : Summable ((f ∘ eInt) ∘ Sum.inl) := hs1.comp_injective Sum.inl_injective
  have hsR : Summable ((f ∘ eInt) ∘ Sum.inr) := hs1.comp_injective Sum.inr_injective
  have hsL1 : Summable (((f ∘ eInt) ∘ Sum.inl) ∘ Sum.inl) := hsL.comp_injective Sum.inl_injective
  have hsL2 : Summable (((f ∘ eInt) ∘ Sum.inl) ∘ Sum.inr) := hsL.comp_injective Sum.inr_injective
  rw [← eInt.tsum_eq]
  change (∑' c : (Unit ⊕ ℕ) ⊕ ℕ, (f ∘ eInt) c) = _
  rw [hsL.tsum_sum hsR]
  change (∑' x : Unit ⊕ ℕ, ((f ∘ eInt) ∘ Sum.inl) x) + _ = _
  rw [hsL1.tsum_sum hsL2]
  simp only [Function.comp_apply, eInt, Equiv.coe_fn_mk, tsum_fintype, Fintype.sum_unique]
  rw [tsum_congr heven]; ring

/-- Exact real 1D theta Poisson summation identity for `A > 0`:
`∑' m : ℤ, exp(-A m² / 4) = √(4π / A) ∑' k : ℤ, exp(-4π² k² / A)`. -/
theorem theta_poisson_real {A : ℝ} (hA : 0 < A) :
    (∑' m : ℤ, Real.exp (-A * (m : ℝ) ^ 2 / 4)) =
      Real.sqrt (4 * Real.pi / A) * ∑' k : ℤ, Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / A) := by
  have ha_pos : 0 < A / (4 * Real.pi) := by positivity
  have ha : 0 < ((A / (4 * Real.pi) : ℝ) : ℂ).re := by rw [Complex.ofReal_re]; exact ha_pos
  have hq := Complex.tsum_exp_neg_quadratic ha 0
  have hpiC : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have hAC : (A : ℂ) ≠ 0 := by exact_mod_cast hA.ne'
  have hpow : 1 / ((A / (4 * Real.pi) : ℝ) : ℂ) ^ (1 / 2 : ℂ) =
      (Real.sqrt (4 * Real.pi / A) : ℂ) := by
    rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow ha_pos.le, ← Real.sqrt_eq_rpow,
      ← Complex.ofReal_one, ← Complex.ofReal_div]
    congr 1
    rw [Real.sqrt_div hA.le, Real.sqrt_div (by positivity), one_div_div]
  have hLHS : (∑' m : ℤ, Complex.exp (-Real.pi * ((A / (4 * Real.pi) : ℝ) : ℂ) * (m : ℂ) ^ 2 +
      2 * Real.pi * 0 * (m : ℂ))) = ((∑' m : ℤ, Real.exp (-A * (m : ℝ) ^ 2 / 4) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun m => ?_
    rw [Complex.ofReal_exp]; congr 1; push_cast; field_simp [hpiC]; ring
  have hRHS : (∑' k : ℤ, Complex.exp (-Real.pi / ((A / (4 * Real.pi) : ℝ) : ℂ) *
      ((k : ℂ) + Complex.I * 0) ^ 2)) =
      ((∑' k : ℤ, Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / A) : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    refine tsum_congr fun k => ?_
    rw [Complex.ofReal_exp]; congr 1; push_cast; field_simp [hpiC, hAC]; ring
  rw [hLHS, hRHS, hpow, ← Complex.ofReal_mul] at hq
  exact Complex.ofReal_injective hq

/-- **Exact Non-Abelian Localization / Instanton Expansion on the Torus `T²` (`g = 1`):**
for every area `A > 0`,
`Z_HK(1, A) = (1/2) e^{A/4} (√(4π / A) ∑_{k ∈ ℤ} e^{-4π² k² / A} - 1)`. -/
theorem witten_localization_T2 {A : ℝ} (hA : 0 < A) :
    heatKernelPartition 1 A =
      (1 / 2 : ℝ) * Real.exp (A / 4) *
        (Real.sqrt (4 * Real.pi / A) *
          (∑' k : ℤ, Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / A)) - 1) := by
  have hZ : heatKernelPartition 1 A =
      Real.exp (A / 4) * ∑' n : ℕ, Real.exp (-A * ((n : ℝ) + 1) ^ 2 / 4) := by
    rw [← (hasSum_heatKernelPartition 1 hA).tsum_eq, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [show (2 - 2 * ((1 : ℕ) : ℤ)) = 0 by norm_num, zpow_zero, one_mul, ← Real.exp_add]
    congr 1; unfold su2Casimir; ring
  have hsplit := tsum_int_even_split (summable_exp_neg_A_int_sq hA) fun n => by
    simp only [Int.cast_neg, Int.cast_natCast, neg_sq]
  push_cast at hsplit
  simp only [zero_pow two_ne_zero, mul_zero, zero_div, Real.exp_zero] at hsplit
  rw [hZ, ← theta_poisson_real hA, hsplit]; ring

private lemma sq_mul_exp_neg_le {c : ℝ} (hc : 0 < c) (x : ℝ) :
    x ^ 2 * Real.exp (-2 * c * x ^ 2) ≤ (1 / c) * Real.exp (-c * x ^ 2) := by
  have h1 : c * x ^ 2 ≤ Real.exp (c * x ^ 2) := by linarith [Real.add_one_le_exp (c * x ^ 2)]
  have h2 : c * x ^ 2 * Real.exp (-2 * c * x ^ 2) ≤ Real.exp (-c * x ^ 2) := by
    calc c * x ^ 2 * Real.exp (-2 * c * x ^ 2)
        ≤ Real.exp (c * x ^ 2) * Real.exp (-2 * c * x ^ 2) :=
          mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = Real.exp (-c * x ^ 2) := by rw [← Real.exp_add]; congr 1; ring
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc]; linarith

/-- **Exact Non-Abelian Localization / Instanton Expansion on the Sphere `S²` (`g = 0`):**
differentiating the 1D theta Poisson identity with respect to `A > 0` expresses `Z_HK(0, A)` as
the exact sum over the trivial flat connection (`k = 0`) and all unstable `U(1) ⊂ SU(2)`
Yang–Mills critical points of magnetic flux `k ≠ 0` and classical action `4π² k² / A`. -/
theorem witten_localization_S2 {A : ℝ} (hA : 0 < A) :
    heatKernelPartition 0 A =
      Real.exp (A / 4) * Real.sqrt (4 * Real.pi / A ^ 3) *
        ∑' k : ℤ, (1 - 8 * Real.pi ^ 2 * (k : ℝ) ^ 2 / A) *
          Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / A) := by
  let I : Set ℝ := Set.Ioo (A / 2) (2 * A)
  have hI_open : IsOpen I := isOpen_Ioo
  have hI_pre : IsPreconnected I := (convex_Ioo _ _).isPreconnected
  have hA_mem : A ∈ I := ⟨by linarith, by linarith⟩
  have hd_lhs : HasDerivAt (fun t : ℝ => ∑' m : ℤ, Real.exp (-t * (m : ℝ) ^ 2 / 4))
      (∑' m : ℤ, (-((m : ℝ) ^ 2 / 4)) * Real.exp (-A * (m : ℝ) ^ 2 / 4)) A := by
    have hu : Summable (fun m : ℤ => (4 / A) * Real.exp (-(A / 16) * (m : ℝ) ^ 2)) :=
      (summable_exp_neg_mul_int_sq (by positivity : 0 < A / 16)).mul_left (4 / A)
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (m : ℤ) (t : ℝ) => Real.exp (-t * (m : ℝ) ^ 2 / 4))
      (g' := fun (m : ℤ) (t : ℝ) => (-((m : ℝ) ^ 2 / 4)) * Real.exp (-t * (m : ℝ) ^ 2 / 4))
      hu hI_open hI_pre (fun m t _ => ?_) (fun m t ht => ?_)
      hA_mem (summable_exp_neg_A_int_sq hA) hA_mem
    · have hlin : HasDerivAt (fun s : ℝ => -s * (m : ℝ) ^ 2 / 4) (-((m : ℝ) ^ 2 / 4)) t :=
        (((hasDerivAt_id t).neg.mul_const ((m : ℝ) ^ 2)).div_const 4).congr_deriv (by ring)
      exact hlin.exp.congr_deriv (by ring)
    · rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) ^ 2 / 4),
        abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-t * (m : ℝ) ^ 2 / 4) ≤ Real.exp (-2 * (A / 16) * (m : ℝ) ^ 2) :=
        Real.exp_le_exp.mpr (by nlinarith [ht.1, sq_nonneg (m : ℝ)])
      have hsq := sq_mul_exp_neg_le (by positivity : 0 < A / 16) (m : ℝ)
      calc (m : ℝ) ^ 2 / 4 * Real.exp (-t * (m : ℝ) ^ 2 / 4)
          ≤ (1 / 4) * ((m : ℝ) ^ 2 * Real.exp (-2 * (A / 16) * (m : ℝ) ^ 2)) := by
            linarith [mul_le_mul_of_nonneg_left hexp (sq_nonneg (m : ℝ))]
        _ ≤ (1 / 4) * ((1 / (A / 16)) * Real.exp (-(A / 16) * (m : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq (by norm_num)
        _ = (4 / A) * Real.exp (-(A / 16) * (m : ℝ) ^ 2) := by field_simp [hA.ne']; ring
  have hd_sum_rhs : HasDerivAt (fun t : ℝ => ∑' k : ℤ, Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / t))
      (∑' k : ℤ, (4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / A ^ 2) *
        Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / A)) A := by
    have hu : Summable (fun k : ℤ => (16 / A) * Real.exp (-(Real.pi ^ 2 / A) * (k : ℝ) ^ 2)) :=
      (summable_exp_neg_mul_int_sq (by positivity : 0 < Real.pi ^ 2 / A)).mul_left (16 / A)
    refine hasDerivAt_tsum_of_isPreconnected
      (g := fun (k : ℤ) (t : ℝ) => Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / t))
      (g' := fun (k : ℤ) (t : ℝ) =>
        (4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / t ^ 2) * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / t))
      hu hI_open hI_pre (fun k t ht => ?_) (fun k t ht => ?_)
      hA_mem (summable_exp_neg_instanton_int_sq hA) hA_mem
    · have ht0 : t ≠ 0 := (lt_trans (by positivity) ht.1).ne'
      have hdiv : HasDerivAt (fun s : ℝ => (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2) / s)
          (4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / t ^ 2) t :=
        (((hasDerivAt_inv ht0).const_mul (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2)).congr_deriv (by ring)).congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun s => by dsimp only; rw [div_eq_mul_inv])
      exact hdiv.exp.congr_deriv (by ring)
    · have ht_pos : 0 < t := lt_trans (by positivity) ht.1
      rw [Real.norm_eq_abs, abs_mul,
        abs_of_nonneg (by positivity : 0 ≤ 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / t ^ 2),
        abs_of_pos (Real.exp_pos _)]
      have hinv2 : 1 / t ^ 2 ≤ 4 / A ^ 2 := by
        rw [div_le_div_iff₀ (sq_pos_of_pos ht_pos) (sq_pos_of_pos hA)]; nlinarith [ht.1]
      have hexp : Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / t) ≤
          Real.exp (-2 * (Real.pi ^ 2 / A) * (k : ℝ) ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hlt : 2 / A ≤ 4 / t := by rw [div_le_div_iff₀ hA ht_pos]; linarith [ht.2]
        have hmul := mul_le_mul_of_nonneg_right hlt (by positivity : 0 ≤ Real.pi ^ 2 * (k : ℝ) ^ 2)
        linarith [show -4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / t = -(4 / t * (Real.pi ^ 2 * (k : ℝ) ^ 2)) by ring,
          show -2 * (Real.pi ^ 2 / A) * (k : ℝ) ^ 2 = -(2 / A * (Real.pi ^ 2 * (k : ℝ) ^ 2)) by ring]
      have hsq := sq_mul_exp_neg_le (by positivity : 0 < Real.pi ^ 2 / A) (k : ℝ)
      have h1 : 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / t ^ 2 ≤ (16 * Real.pi ^ 2 / A ^ 2) * (k : ℝ) ^ 2 := by
        have := mul_le_mul_of_nonneg_left hinv2 (by positivity : 0 ≤ 4 * Real.pi ^ 2 * (k : ℝ) ^ 2)
        linarith [show 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (1 / t ^ 2) =
            4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / t ^ 2 by ring,
          show 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 * (4 / A ^ 2) =
            (16 * Real.pi ^ 2 / A ^ 2) * (k : ℝ) ^ 2 by ring]
      calc 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / t ^ 2 * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / t)
          ≤ (16 * Real.pi ^ 2 / A ^ 2) *
              ((k : ℝ) ^ 2 * Real.exp (-2 * (Real.pi ^ 2 / A) * (k : ℝ) ^ 2)) := by
            have := mul_le_mul h1 hexp (Real.exp_pos _).le (by positivity)
            linarith [show (16 * Real.pi ^ 2 / A ^ 2) * (k : ℝ) ^ 2 *
                Real.exp (-2 * (Real.pi ^ 2 / A) * (k : ℝ) ^ 2) =
                (16 * Real.pi ^ 2 / A ^ 2) *
                  ((k : ℝ) ^ 2 * Real.exp (-2 * (Real.pi ^ 2 / A) * (k : ℝ) ^ 2)) by ring]
        _ ≤ (16 * Real.pi ^ 2 / A ^ 2) *
              ((1 / (Real.pi ^ 2 / A)) * Real.exp (-(Real.pi ^ 2 / A) * (k : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hsq (by positivity)
        _ = (16 / A) * Real.exp (-(Real.pi ^ 2 / A) * (k : ℝ) ^ 2) := by
            field_simp [hA.ne', Real.pi_ne_zero]
  have hd_sqrt : HasDerivAt (fun t : ℝ => Real.sqrt (4 * Real.pi / t))
      (-(1 / 2) * Real.sqrt (4 * Real.pi / A ^ 3)) A := by
    have hdiv : HasDerivAt (fun t : ℝ => 4 * Real.pi / t) (-4 * Real.pi / A ^ 2) A :=
      (((hasDerivAt_inv hA.ne').const_mul (4 * Real.pi)).congr_deriv (by ring)).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun s => by dsimp only; rw [div_eq_mul_inv])
    refine ((Real.hasDerivAt_sqrt (by positivity : 4 * Real.pi / A ≠ 0)).comp A hdiv).congr_deriv ?_
    have hmul_sq : Real.sqrt (4 * Real.pi / A ^ 3) * Real.sqrt (4 * Real.pi / A) =
        4 * Real.pi / A ^ 2 := by
      rw [← Real.sqrt_mul (by positivity),
        show (4 * Real.pi / A ^ 3) * (4 * Real.pi / A) = (4 * Real.pi / A ^ 2) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    have hmul_sq2 : A ^ 2 * (Real.sqrt (4 * Real.pi / A ^ 3) * Real.sqrt (4 * Real.pi / A)) =
        4 * Real.pi := by rw [hmul_sq]; field_simp [hA.ne']
    have hsq_ne : Real.sqrt (4 * Real.pi / A) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hsq_ne]; linarith [hmul_sq2]
  have hd_rhs := hd_sqrt.fun_mul hd_sum_rhs
  have heq_nhds : (fun t : ℝ => ∑' m : ℤ, Real.exp (-t * (m : ℝ) ^ 2 / 4)) =ᶠ[nhds A]
      fun t : ℝ => Real.sqrt (4 * Real.pi / t) *
        ∑' k : ℤ, Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / t) := by
    filter_upwards [Ioi_mem_nhds hA] with t ht; exact theta_poisson_real ht
  have hderiv_eq := hd_lhs.unique (hd_rhs.congr_of_eventuallyEq heq_nhds)
  have hsum_k2 : Summable (fun k : ℤ =>
      (8 * Real.pi ^ 2 * (k : ℝ) ^ 2 / A) * Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / A)) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => ?_)
      ((summable_exp_neg_mul_int_sq (by positivity : 0 < 2 * Real.pi ^ 2 / A)).mul_left 4)
    have hsq := sq_mul_exp_neg_le (by positivity : 0 < 2 * Real.pi ^ 2 / A) (k : ℝ)
    rw [show Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / A) =
        Real.exp (-2 * (2 * Real.pi ^ 2 / A) * (k : ℝ) ^ 2) by congr 1; ring]
    calc 8 * Real.pi ^ 2 * (k : ℝ) ^ 2 / A * Real.exp (-2 * (2 * Real.pi ^ 2 / A) * (k : ℝ) ^ 2)
        = (8 * Real.pi ^ 2 / A) *
            ((k : ℝ) ^ 2 * Real.exp (-2 * (2 * Real.pi ^ 2 / A) * (k : ℝ) ^ 2)) := by ring
      _ ≤ (8 * Real.pi ^ 2 / A) *
            ((1 / (2 * Real.pi ^ 2 / A)) * Real.exp (-(2 * Real.pi ^ 2 / A) * (k : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq (by positivity)
      _ = 4 * Real.exp (-(2 * Real.pi ^ 2 / A) * (k : ℝ) ^ 2) := by
          field_simp [hA.ne', Real.pi_ne_zero]; ring
  have hsqrt_rel : Real.sqrt (4 * Real.pi / A) = A * Real.sqrt (4 * Real.pi / A ^ 3) := by
    calc Real.sqrt (4 * Real.pi / A)
        = Real.sqrt (A ^ 2 * (4 * Real.pi / A ^ 3)) := by congr 1; field_simp [hA.ne']
      _ = A * Real.sqrt (4 * Real.pi / A ^ 3) := by rw [Real.sqrt_mul (sq_nonneg A), Real.sqrt_sq hA.le]
  have hrhs_simp :
      -2 * (-(1 / 2) * Real.sqrt (4 * Real.pi / A ^ 3) *
          (∑' k : ℤ, Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / A)) +
        Real.sqrt (4 * Real.pi / A) *
          ∑' k : ℤ, 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / A ^ 2 *
            Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / A)) =
      Real.sqrt (4 * Real.pi / A ^ 3) *
        ∑' k : ℤ, (1 - 8 * Real.pi ^ 2 * (k : ℝ) ^ 2 / A) *
          Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / A) := by
    have hsplit_sub :
        (∑' k : ℤ, (1 - 8 * Real.pi ^ 2 * (k : ℝ) ^ 2 / A) *
          Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / A)) =
        (∑' k : ℤ, Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / A)) -
          ∑' k : ℤ, (8 * Real.pi ^ 2 * (k : ℝ) ^ 2 / A) *
            Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / A) := by
      rw [← (summable_exp_neg_instanton_int_sq hA).tsum_sub hsum_k2]
      exact tsum_congr fun k => by ring
    have hterm2 :
        (2 * A) * (∑' k : ℤ, 4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / A ^ 2 *
            Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / A)) =
          ∑' k : ℤ, (8 * Real.pi ^ 2 * (k : ℝ) ^ 2 / A) *
            Real.exp (-4 * Real.pi ^ 2 * (k : ℝ) ^ 2 / A) := by
      rw [← tsum_mul_left]; exact tsum_congr fun k => by field_simp [hA.ne']; ring
    rw [hsplit_sub, ← hterm2, hsqrt_rel]; ring
  have hsum_m2 : Summable (fun m : ℤ => (-((m : ℝ) ^ 2 / 4)) * Real.exp (-A * (m : ℝ) ^ 2 / 4)) := by
    refine Summable.of_norm_bounded
      ((summable_exp_neg_mul_int_sq (by positivity : 0 < A / 8)).mul_left (2 / A)) fun m => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (by positivity : 0 ≤ (m : ℝ) ^ 2 / 4),
      abs_of_pos (Real.exp_pos _)]
    have hsq := sq_mul_exp_neg_le (by positivity : 0 < A / 8) (m : ℝ)
    rw [show Real.exp (-A * (m : ℝ) ^ 2 / 4) = Real.exp (-2 * (A / 8) * (m : ℝ) ^ 2) by congr 1; ring]
    calc (m : ℝ) ^ 2 / 4 * Real.exp (-2 * (A / 8) * (m : ℝ) ^ 2)
        = (1 / 4) * ((m : ℝ) ^ 2 * Real.exp (-2 * (A / 8) * (m : ℝ) ^ 2)) := by ring
      _ ≤ (1 / 4) * ((1 / (A / 8)) * Real.exp (-(A / 8) * (m : ℝ) ^ 2)) :=
          mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = (2 / A) * Real.exp (-(A / 8) * (m : ℝ) ^ 2) := by field_simp [hA.ne']; ring
  have hlhs_split := tsum_int_even_split hsum_m2 fun n => by
    simp only [Int.cast_neg, Int.cast_natCast, neg_sq]
  push_cast at hlhs_split
  simp only [zero_pow two_ne_zero, zero_div, neg_zero, zero_mul, zero_add] at hlhs_split
  have hZ0 : heatKernelPartition 0 A =
      Real.exp (A / 4) *
        (-2 * ∑' m : ℤ, (-((m : ℝ) ^ 2 / 4)) * Real.exp (-A * (m : ℝ) ^ 2 / 4)) := by
    rw [hlhs_split, ← (hasSum_heatKernelPartition 0 hA).tsum_eq, ← mul_assoc,
      ← tsum_mul_left, ← tsum_mul_left]
    refine tsum_congr fun n => ?_
    rw [show (2 - 2 * ((0 : ℕ) : ℤ)) = ((2 : ℕ) : ℤ) by norm_num, zpow_natCast]
    have hexp : Real.exp (-A * su2Casimir n) =
        Real.exp (A / 4) * Real.exp (-A * ((n : ℝ) + 1) ^ 2 / 4) := by
      rw [← Real.exp_add]; congr 1; unfold su2Casimir; ring
    rw [hexp]; ring
  rw [hZ0, hderiv_eq, hrhs_simp, mul_assoc]

end

end EverythingIsALie.Bridge.YangMills2DWittenLocalization
