/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.SL2Invariance4D

/-!
# Joint Forward-Cone Spectral Support and Poincaré-Invariant Wightman Distributions

Refines the half-space momentum support of `osMomDist4D E m` to the full joint closed forward
light cone `(ClosedForwardCone)^m` using `osMomDist4D_sl2_inv`, and constructs the `n`-point
Poincaré-invariant Minkowski Wightman distributions `osWightmanDist E`:

1. `tendsto_cutBall4D_smul`: Schwartz-topology approximation `cutBall4D m R * ψ → ψ` as `R → ∞`.
2. `exists_sl2_neg_time_of_not_closedForwardCone` and `osWightmanDiff4D_forwardConeSupport`:
   proves `HasForwardConeFourierSupport m (osWightmanDiff4D E m)` by compact cutoff + finite
   smooth partition of unity + `SL(2, ℂ)` invariance + half-space vanishing.
3. `osWightmanDist`: defines `osWightmanDist E 0 := E.S 0` and
   `osWightmanDist E (m + 1) := (osWightmanDiff4D E m).comp (diffMarginal m)`, proving
   `osWightmanDist_norm_zero`, `osWightmanDist_diffLift`, `osWightmanDist_spectral_support`, and
   full `PoincareCover` invariance `osWightmanDist_poincare_inv`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped Matrix BigOperators Classical

noncomputable section

/-! ### Schwartz Approximation by `cutBall4D m R` -/

lemma hasTemperateGrowth_cutBall4D (m R : ℕ) : Function.HasTemperateGrowth (cutBall4D m R) := by
  refine ⟨contDiff_cutBall4D m R, fun n => ?_⟩
  obtain ⟨C, hC_nn, hC⟩ := norm_iteratedFDeriv_cutBall4D_le m n
  exact ⟨0, C, fun x => by simpa [pow_zero, mul_one] using hC R x⟩

/-- Smooth ball cutoffs `cutBall4D m R * ψ` converge to `ψ` in `SchwartzConfig m` as `R → ∞`. -/
lemma tendsto_cutBall4D_smul (m : ℕ) (ψ : SchwartzConfig m) :
    Tendsto (fun R : ℕ => SchwartzMap.smulLeftCLM ℂ (cutBall4D m R) ψ) atTop (𝓝 ψ) := by
  rw [(schwartz_withSeminorms ℂ (Fin m → Momentum) ℂ).tendsto_nhds _ _]
  intro ⟨k, N⟩ r hr
  choose C_cb hC_cb_nn hC_cb using fun i => norm_iteratedFDeriv_cutBall4D_le m i
  let A_tot : ℝ := ∑ i ∈ Finset.range (N + 1), (N.choose i : ℝ) * ((if i = 0 then 1 else 0) + C_cb i) *
    SchwartzMap.seminorm ℂ (k + 1) (N - i) ψ
  have hA_nn : 0 ≤ A_tot := Finset.sum_nonneg fun i _ =>
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> linarith [hC_cb_nn i])) (apply_nonneg _ _)
  obtain ⟨R₀, hR₀⟩ : ∃ R₀ : ℕ, (A_tot + 1) / (2 : ℝ) ^ R₀ * (4 * ((m : ℝ) + 1)) < r := by
    have hlim : Tendsto (fun R : ℕ => (A_tot + 1) / (2 : ℝ) ^ R * (4 * ((m : ℝ) + 1))) atTop (𝓝 0) := by
      have h0 : Tendsto (fun R : ℕ => ((1 / 2 : ℝ) ^ R)) atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
      have h1 := (h0.const_mul (A_tot + 1)).mul_const (4 * ((m : ℝ) + 1))
      simpa [div_eq_mul_inv, inv_pow, one_div] using h1
    exact ((tendsto_order.mp hlim).2 r hr).exists
  refine Filter.eventually_atTop.mpr ⟨R₀, fun R hR => ?_⟩
  have hle : SchwartzMap.seminorm ℂ k N (SchwartzMap.smulLeftCLM ℂ (cutBall4D m R) ψ - ψ) ≤
      (A_tot + 1) / (2 : ℝ) ^ R * (4 * ((m : ℝ) + 1)) := by
    refine SchwartzMap.seminorm_le_bound ℂ k N _ (by positivity) fun x => ?_
    by_cases hx : normSqConfig4D m x < (4 : ℝ) ^ R
    · have hopen : IsOpen {z : Fin m → Momentum | normSqConfig4D m z < (4 : ℝ) ^ R} :=
        isOpen_lt (contDiff_normSqConfig4D m).continuous continuous_const
      have hev : (⇑(SchwartzMap.smulLeftCLM ℂ (cutBall4D m R) ψ - ψ) : (Fin m → Momentum) → ℂ) =ᶠ[𝓝 x]
          fun _ => (0 : ℂ) :=
        Filter.eventually_of_mem (hopen.mem_nhds hx) fun z hz => by
          rw [Set.mem_ofPred_eq] at hz
          rw [_root_.sub_apply, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_cutBall4D m R),
            smul_eq_mul, cutBall4D_eq_one hz.le, one_mul, sub_self]
      rw [(hev.iteratedFDeriv ℝ N).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]; positivity
    · push Not at hx
      have hnx : (2 : ℝ) ^ R ≤ (4 * ((m : ℝ) + 1)) * ‖x‖ := by
        have h1 : normSqConfig4D m x ≤ (4 * ((m : ℝ) + 1)) * ‖x‖ ^ 2 := normSqConfig4D_le_norm_sq m x
        have hsq : ((2 : ℝ) ^ R) ^ 2 ≤ ((4 * ((m : ℝ) + 1)) * ‖x‖) ^ 2 := by
          have h4 : ((2 : ℝ) ^ R) ^ 2 = (4 : ℝ) ^ R := by rw [← pow_mul, mul_comm R 2, pow_mul]; norm_num
          rw [h4, mul_pow]
          have hm1 : 4 * ((m : ℝ) + 1) ≤ (4 * ((m : ℝ) + 1)) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
          have h2 := mul_le_mul_of_nonneg_right hm1 (sq_nonneg ‖x‖)
          linarith
        have h0a : 0 ≤ (2 : ℝ) ^ R := by positivity
        have h0b : 0 ≤ (4 * ((m : ℝ) + 1)) * ‖x‖ := by positivity
        nlinarith
      have hdiff_eq : (⇑(SchwartzMap.smulLeftCLM ℂ (cutBall4D m R) ψ - ψ) : (Fin m → Momentum) → ℂ) =
          fun z => (cutBall4D m R z - 1) * ψ z := funext fun z => by
        rw [_root_.sub_apply, SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_cutBall4D m R),
          smul_eq_mul]; ring
      rw [hdiff_eq]
      have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := N) (N := (⊤ : ℕ∞))
        ((contDiff_cutBall4D m R).sub (contDiff_const (c := (1 : ℂ)))) (ψ.smooth ⊤) x (WithTop.coe_le_coe.mpr le_top)
      have hmul_big : ‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ N (fun z => (cutBall4D m R z - 1) * ψ z) x‖ ≤ A_tot := by
        refine (mul_le_mul_of_nonneg_left hleib (pow_nonneg (norm_nonneg x) (k + 1))).trans ?_
        rw [Finset.mul_sum]; refine Finset.sum_le_sum fun i _ => ?_
        have hdi : ‖iteratedFDeriv ℝ i (fun z => cutBall4D m R z - 1) x‖ ≤ (if i = 0 then 1 else 0) + C_cb i := by
          by_cases hi0 : i = 0
          · subst hi0; simp only [↓reduceIte, norm_iteratedFDeriv_zero]
            have h0 := hC_cb 0 R x; rw [norm_iteratedFDeriv_zero] at h0
            exact (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
          · simp only [if_neg hi0, zero_add]
            have h1 : iteratedFDeriv ℝ i (fun _ : Fin m → Momentum => (1 : ℂ)) x = 0 := by
              rw [iteratedFDeriv_const_of_ne hi0 (1 : ℂ), Pi.zero_apply]
            have h2 := iteratedFDeriv_sub_apply (f := cutBall4D m R) (g := fun _ => (1 : ℂ))
              ((contDiff_cutBall4D m R).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))
              (contDiffAt_const (c := (1 : ℂ))) (x := x) (i := i)
            change ‖iteratedFDeriv ℝ i (cutBall4D m R - fun _ => (1 : ℂ)) x‖ ≤ _
            rw [h2, h1, sub_zero]; exact hC_cb i R x
        have hgi := SchwartzMap.le_seminorm ℂ (k + 1) (N - i) ψ x
        calc ‖x‖ ^ (k + 1) * ((N.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z => cutBall4D m R z - 1) x‖ *
                ‖iteratedFDeriv ℝ (N - i) (⇑ψ) x‖)
            = (N.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun z => cutBall4D m R z - 1) x‖ *
                (‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (N - i) (⇑ψ) x‖) := by ring
          _ ≤ (N.choose i : ℝ) * ((if i = 0 then 1 else 0) + C_cb i) * SchwartzMap.seminorm ℂ (k + 1) (N - i) ψ :=
              mul_le_mul (mul_le_mul_of_nonneg_left hdi (Nat.cast_nonneg _)) hgi (by positivity)
                (mul_nonneg (Nat.cast_nonneg _) (by split_ifs <;> linarith [hC_cb_nn i]))
      have hpos2 : (0 : ℝ) < (2 : ℝ) ^ R := by positivity
      have hpos_m : (0 : ℝ) < 4 * ((m : ℝ) + 1) := by positivity
      have hnx_pos : (2 : ℝ) ^ R / (4 * ((m : ℝ) + 1)) ≤ ‖x‖ := (div_le_iff₀ hpos_m).mpr (by linarith)
      have hdiv_pos : 0 < (2 : ℝ) ^ R / (4 * ((m : ℝ) + 1)) := div_pos hpos2 hpos_m
      have hfin : (2 : ℝ) ^ R / (4 * ((m : ℝ) + 1)) *
            (‖x‖ ^ k * ‖iteratedFDeriv ℝ N (fun z => (cutBall4D m R z - 1) * ψ z) x‖) ≤ A_tot + 1 := by
        calc (2 : ℝ) ^ R / (4 * ((m : ℝ) + 1)) * (‖x‖ ^ k * _)
            ≤ ‖x‖ * (‖x‖ ^ k * _) := mul_le_mul_of_nonneg_right hnx_pos (by positivity)
          _ = ‖x‖ ^ (k + 1) * _ := by rw [pow_succ]; ring
          _ ≤ A_tot := hmul_big
          _ ≤ A_tot + 1 := by linarith
      exact ((le_div_iff₀' hdiv_pos).mpr hfin).trans_eq (by field_simp)
  have hmono : (2 : ℝ) ^ R₀ ≤ (2 : ℝ) ^ R := pow_le_pow_right₀ (by norm_num) hR
  have hdec : (A_tot + 1) / (2 : ℝ) ^ R * (4 * ((m : ℝ) + 1)) ≤ (A_tot + 1) / (2 : ℝ) ^ R₀ * (4 * ((m : ℝ) + 1)) :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_left (by positivity) (by positivity) hmono) (by positivity)
  exact lt_of_le_of_lt (hle.trans hdec) hR₀

/-! ### Forward-Cone Support from `SL(2, ℂ)` Invariance and Half-Space Support -/

/-- Any 4-momentum outside `ClosedForwardCone` can be mapped to strictly negative energy `q 0 < 0`
by some `A ∈ SL(2, ℂ)`. -/
lemma exists_sl2_neg_time_of_not_closedForwardCone {p : Momentum}
    (hp : p ∉ Spacetime.WightmanTube.ClosedForwardCone) :
    ∃ A : SL2C, sl2Act A p 0 < 0 := by
  by_cases hp0 : p 0 < 0
  · exact ⟨1, by simpa [sl2Act_one] using hp0⟩
  · push Not at hp0
    have hq_neg : minkowskiQuad p < 0 := by
      by_contra hnn; push Not at hnn
      exact hp ⟨hp0, hnn⟩
    unfold minkowskiQuad at hq_neg
    let r : ℝ := Real.sqrt (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2)
    have hr_sq : r ^ 2 = p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2 := Real.sq_sqrt (by positivity)
    have hp_lt_r : p 0 < r := by
      have hr_nn : 0 ≤ r := Real.sqrt_nonneg _
      nlinarith
    obtain ⟨U, _, halign⟩ := exists_su2_align_z p
    let t : ℝ := Real.log ((r + p 0) / (r - p 0) + 1)
    have harg_gt1 : 1 < (r + p 0) / (r - p 0) + 1 := by
      have : 0 < (r + p 0) / (r - p 0) := div_pos (by linarith) (by linarith)
      linarith
    have hexp_eq : Real.exp t = (r + p 0) / (r - p 0) + 1 := Real.exp_log (by linarith)
    refine ⟨boostZ (-t) * U, ?_⟩
    rw [sl2Act_mul, halign, sl2Act_boostZ]
    have hsr : Real.sqrt (p 1 ^ 2 + p 2 ^ 2 + p 3 ^ 2) = r := rfl
    simp [hsr, Real.cosh_eq, Real.sinh_eq]
    have hexp_pos : 0 < Real.exp t := Real.exp_pos t
    have hmul : 2 * Real.exp t * ((Real.exp (-t) + Real.exp t) / 2 * p 0 +
        (Real.exp (-t) - Real.exp t) / 2 * r) =
        (p 0 - r) * Real.exp t ^ 2 + (p 0 + r) := by
      have h1 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
      linear_combination (p 0 + r) * h1
    have hneg : (p 0 - r) * Real.exp t ^ 2 + (p 0 + r) < 0 := by
      have hsq_gt : (r + p 0) / (r - p 0) < Real.exp t ^ 2 := by
        have h1 : (r + p 0) / (r - p 0) < Real.exp t := by linarith
        have h2 : Real.exp t < Real.exp t ^ 2 := by nlinarith
        linarith
      have hlt := (div_lt_iff₀ (by linarith : 0 < r - p 0)).mp hsq_gt
      linarith
    nlinarith

/-- Smooth compactly supported Euclidean bump centered at `p₀` with squared radius `r²`. -/
private def localBump4D (m : ℕ) (p₀ : Fin m → Momentum) (r : ℝ) (q : Fin m → Momentum) : ℝ :=
  Real.smoothTransition (1 - normSqConfig4D m (q - p₀) / r ^ 2)

private lemma contDiff_localBump4D (m : ℕ) (p₀ : Fin m → Momentum) (r : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (localBump4D m p₀ r) :=
  (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    (contDiff_const.sub (((contDiff_normSqConfig4D m).comp (contDiff_id.sub contDiff_const)).div_const (r ^ 2)))

private lemma localBump4D_nonneg (m : ℕ) (p₀ : Fin m → Momentum) (r : ℝ) (q : Fin m → Momentum) :
    0 ≤ localBump4D m p₀ r q :=
  Real.smoothTransition.nonneg _

private lemma localBump4D_pos_of_lt {m : ℕ} {p₀ q : Fin m → Momentum} {r : ℝ} (hr : 0 < r)
    (hq : normSqConfig4D m (q - p₀) < r ^ 2) : 0 < localBump4D m p₀ r q :=
  Real.smoothTransition.pos_of_pos (sub_pos.mpr ((div_lt_one (pow_pos hr 2)).mpr hq))

private lemma localBump4D_eq_zero_of_ge {m : ℕ} {p₀ q : Fin m → Momentum} {r : ℝ} (hr : 0 < r)
    (hq : r ^ 2 ≤ normSqConfig4D m (q - p₀)) : localBump4D m p₀ r q = 0 :=
  Real.smoothTransition.zero_of_nonpos (sub_nonpos.mpr ((one_le_div (pow_pos hr 2)).mpr hq))

/-- **Joint Forward-Cone Fourier Support (`HasForwardConeFourierSupport m (osWightmanDiff4D E m)`):**
Every `ψ : SchwartzConfig m` whose support is disjoint from `(ClosedForwardCone)^m` is annihilated
by `osMomDist4D E m`. -/
theorem osWightmanDiff4D_forwardConeSupport (E : OS1975SchwingerSystem4D) (m : ℕ) :
    HasForwardConeFourierSupport m (osWightmanDiff4D E m) := by
  intro ψ hdisj
  change osMomDist4D E m (nPointMinkFourierPosCLE m ((nPointMinkFourierPosCLE m).symm ψ)) = 0
  rw [ContinuousLinearEquiv.apply_symm_apply]
  -- Step 1: reduce to compactly supported `ψ₀` via `cutBall4D m R * ψ → ψ`.
  have hcomp_case (ψ₀ : SchwartzConfig m) (hcomp : HasCompactSupport (ψ₀ : (Fin m → Momentum) → ℂ))
      (hdisj₀ : Disjoint (tsupport (ψ₀ : (Fin m → Momentum) → ℂ)) (ClosedForwardConeConfig m)) :
      osMomDist4D E m ψ₀ = 0 := by
    let K : Set (Fin m → Momentum) := tsupport (ψ₀ : (Fin m → Momentum) → ℂ)
    have hK_comp : IsCompact K := hcomp
    -- Around every `p ∈ K`, find `A_p ∈ SL2C`, `j_p : Fin m`, and `r_p > 0` such that
    -- `sl2Act A_p (q j_p) 0 < 0` on the closed Euclidean ball `{q | normSqConfig4D m (q - p) ≤ r_p ^ 2}`.
    have hloc (p : Fin m → Momentum) (hpK : p ∈ K) :
        ∃ (A : SL2C) (j : Fin m) (r : ℝ), 0 < r ∧
          ∀ q : Fin m → Momentum, normSqConfig4D m (q - p) ≤ r ^ 2 → sl2Act A (q j) 0 < 0 := by
      have hp_not : p ∉ ClosedForwardConeConfig m := Set.disjoint_left.mp hdisj₀ hpK
      unfold ClosedForwardConeConfig at hp_not
      simp only [Set.mem_ofPred_eq, not_forall] at hp_not
      obtain ⟨j, hj⟩ := hp_not
      obtain ⟨A, hA⟩ := exists_sl2_neg_time_of_not_closedForwardCone hj
      have hopen : IsOpen {q : Fin m → Momentum | sl2Act A (q j) 0 < 0} :=
        isOpen_lt (((continuous_apply (0 : Fin 4)).comp (sl2ActCLE A).continuous).comp (continuous_apply j))
          continuous_const
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hopen p hA
      refine ⟨A, j, r / 2, half_pos hr, fun q hq => hball ?_⟩
      rw [Metric.mem_ball, dist_eq_norm]
      have h1 : ‖q - p‖ ^ 2 ≤ normSqConfig4D m (q - p) := by
        have hle (i : Fin m) (μ : Fin 4) : |(q - p) i μ| ^ 2 ≤ normSqConfig4D m (q - p) := by
          rw [sq_abs]; unfold normSqConfig4D
          have h1 : ((q - p) i μ) ^ 2 ≤ ∑ ν : Fin 4, ((q - p) i ν) ^ 2 :=
            Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)
          exact h1.trans (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
            (Finset.mem_univ i))
        have hpi : ‖q - p‖ ≤ Real.sqrt (normSqConfig4D m (q - p)) :=
          (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
            (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun μ => by
              rw [Real.norm_eq_abs]; exact Real.le_sqrt_of_sq_le (hle i μ)
        have hsq := pow_le_pow_left₀ (norm_nonneg _) hpi 2
        have hnn : 0 ≤ normSqConfig4D m (q - p) :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        rwa [Real.sq_sqrt hnn] at hsq
      have hlt : ‖q - p‖ ≤ r / 2 := by nlinarith [norm_nonneg (q - p)]
      linarith
    choose A_p j_p r_p hr_p hball_p using fun p : K => hloc p.1 p.2
    let U (p : K) : Set (Fin m → Momentum) := {q | normSqConfig4D m (q - p.1) < (r_p p) ^ 2}
    have hU_open (p : K) : IsOpen (U p) :=
      isOpen_lt ((contDiff_normSqConfig4D m).continuous.comp (continuous_id.sub continuous_const)) continuous_const
    have hcov : K ⊆ ⋃ p : K, U p := fun q hq =>
      Set.mem_iUnion.mpr ⟨⟨q, hq⟩, by
        change normSqConfig4D m (q - q) < (r_p ⟨q, hq⟩) ^ 2
        rw [sub_self]; simp only [normSqConfig4D, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
          not_false_eq_true, zero_pow, Finset.sum_const_zero]
        exact pow_pos (hr_p ⟨q, hq⟩) 2⟩
    obtain ⟨s, hs_cov⟩ := hK_comp.elim_finite_subcover U hU_open hcov
    let S (q : Fin m → Momentum) : ℝ := ∑ p ∈ s, localBump4D m p.1 (r_p p) q
    have hS_cd : ContDiff ℝ (⊤ : ℕ∞) S :=
      ContDiff.sum fun p _ => contDiff_localBump4D m p.1 (r_p p)
    have hS_pos : ∀ q ∈ K, 0 < S q := fun q hq => by
      have hmem := hs_cov hq
      simp only [Set.mem_iUnion, exists_prop] at hmem
      obtain ⟨p, hps, hqp⟩ := hmem
      have hpos : 0 < localBump4D m p.1 (r_p p) q := localBump4D_pos_of_lt (hr_p p) hqp
      have hle : localBump4D m p.1 (r_p p) q ≤ S q :=
        Finset.single_le_sum (fun x _ => localBump4D_nonneg m x.1 (r_p x) q) hps
      linarith
    -- Construct compactly supported Schwartz partition components `ψ_p = (ρ_p / S) * ψ₀`.
    let partFn (p : K) (q : Fin m → Momentum) : ℂ := ((localBump4D m p.1 (r_p p) q / S q : ℝ) : ℂ) * ψ₀ q
    have hpart_cd (p : K) : ContDiff ℝ (⊤ : ℕ∞) (partFn p) := by
      rw [contDiff_iff_contDiffAt]
      intro q
      by_cases hSq : 0 < S q
      · have hopen : IsOpen {z | 0 < S z} := isOpen_lt continuous_const hS_cd.continuous
        have hinv : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => (S z)⁻¹) q :=
          (contDiffAt_inv (𝕜 := ℝ) (n := (⊤ : ℕ∞)) hSq.ne').comp q hS_cd.contDiffAt
        have hdiv : ContDiffAt ℝ (⊤ : ℕ∞) (fun z => localBump4D m p.1 (r_p p) z / S z) q := by
          simpa only [div_eq_mul_inv] using (contDiff_localBump4D m p.1 (r_p p)).contDiffAt.mul hinv
        exact (Complex.ofRealCLM.contDiff.contDiffAt.comp q hdiv).mul (ψ₀.smooth ⊤).contDiffAt
      · have hqK : q ∉ K := fun hq => hSq (hS_pos q hq)
        have hev : (⇑ψ₀ : (Fin m → Momentum) → ℂ) =ᶠ[𝓝 q] fun _ => (0 : ℂ) :=
          Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hqK) fun z hz =>
            image_eq_zero_of_notMem_tsupport hz
        have hev_p : partFn p =ᶠ[𝓝 q] fun _ => (0 : ℂ) :=
          hev.mono fun z hz => by dsimp only [partFn]; rw [hz, mul_zero]
        exact contDiffAt_const.congr_of_eventuallyEq hev_p
    let ψ_part (p : K) : SchwartzConfig m :=
      { toFun := partFn p
        smooth' := hpart_cd p
        decay' := fun a b => by
          have hcont : Continuous fun q : Fin m → Momentum => ‖q‖ ^ a * ‖iteratedFDeriv ℝ b (partFn p) q‖ :=
            (continuous_norm.pow a).mul ((hpart_cd p).continuous_iteratedFDeriv (m := b) (WithTop.coe_le_coe.mpr le_top)).norm
          obtain ⟨C, hC⟩ := hK_comp.exists_bound_of_continuousOn hcont.continuousOn
          refine ⟨max C 0, fun q => ?_⟩
          by_cases hqK : q ∈ K
          · have h1 : ‖q‖ ^ a * ‖iteratedFDeriv ℝ b (partFn p) q‖ ≤ C := by
              simpa [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg (norm_nonneg q) a) (norm_nonneg _))]
                using hC q hqK
            exact h1.trans (le_max_left C 0)
          · have hev : partFn p =ᶠ[𝓝 q] fun _ => (0 : ℂ) :=
              Filter.eventually_of_mem ((isClosed_tsupport _).isOpen_compl.mem_nhds hqK) fun z hz => by
                dsimp only [partFn]; rw [image_eq_zero_of_notMem_tsupport hz, mul_zero]
            rw [(hev.iteratedFDeriv ℝ b).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
            exact le_max_right C 0 }
    have hsum_eq : ∑ p ∈ s, ψ_part p = ψ₀ := by
      ext q
      rw [_root_.sum_apply]
      by_cases hqK : q ∈ K
      · have hSq : S q ≠ 0 := (hS_pos q hqK).ne'
        change (∑ p ∈ s, ((localBump4D m p.1 (r_p p) q / S q : ℝ) : ℂ) * ψ₀ q) = ψ₀ q
        rw [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.sum_div, div_self hSq,
          Complex.ofReal_one, one_mul]
      · have h0 : ψ₀ q = 0 := image_eq_zero_of_notMem_tsupport hqK
        change (∑ p ∈ s, ((localBump4D m p.1 (r_p p) q / S q : ℝ) : ℂ) * ψ₀ q) = ψ₀ q
        simp [h0]
    have hterm_zero (p : K) : osMomDist4D E m (ψ_part p) = 0 := by
      rw [← osMomDist4D_sl2_inv E m (A_p p) (ψ_part p)]
      refine osMomDist4D_eq_zero_of_disjoint_halfSpace E m ?_
      refine Set.disjoint_left.mpr fun y hy hhalf => ?_
      have hy' : sl2ActConfig (A_p p)⁻¹ y ∈ tsupport (ψ_part p : (Fin m → Momentum) → ℂ) := by
        have hcomp : (⇑(sl2ActSchwartz m (A_p p) (ψ_part p)) : (Fin m → Momentum) → ℂ) =
            (⇑(ψ_part p)) ∘ sl2ActConfig (A_p p)⁻¹ := rfl
        rw [hcomp] at hy
        exact tsupport_comp_subset_preimage (⇑(ψ_part p)) (continuous_sl2ActConfig (A_p p)⁻¹) hy
      have hclosed : IsClosed {q : Fin m → Momentum | normSqConfig4D m (q - p.1) ≤ (r_p p) ^ 2} :=
        isClosed_le ((contDiff_normSqConfig4D m).continuous.comp (continuous_id.sub continuous_const)) continuous_const
      have hsub : Function.support (⇑(ψ_part p)) ⊆ {q | normSqConfig4D m (q - p.1) ≤ (r_p p) ^ 2} := fun q hq => by
        by_contra hgt
        rw [Set.mem_ofPred_eq, not_le] at hgt
        exact hq (by
          change ((localBump4D m p.1 (r_p p) q / S q : ℝ) : ℂ) * ψ₀ q = 0
          rw [localBump4D_eq_zero_of_ge (hr_p p) hgt.le, zero_div, Complex.ofReal_zero, zero_mul])
      have hmem_ball : normSqConfig4D m (sl2ActConfig (A_p p)⁻¹ y - p.1) ≤ (r_p p) ^ 2 :=
        closure_minimal hsub hclosed hy'
      have hneg := hball_p p (sl2ActConfig (A_p p)⁻¹ y) hmem_ball
      change sl2Act (A_p p) (sl2Act (A_p p)⁻¹ (y (j_p p))) 0 < 0 at hneg
      rw [← sl2Act_mul, mul_inv_cancel, sl2Act_one] at hneg
      linarith [hhalf (j_p p)]
    rw [← hsum_eq, map_sum]
    exact Finset.sum_eq_zero fun p _ => hterm_zero p
  -- Step 2: pass to the limit `R → ∞` for arbitrary `ψ`.
  have hlim : Tendsto (fun R : ℕ => osMomDist4D E m (SchwartzMap.smulLeftCLM ℂ (cutBall4D m R) ψ))
      atTop (𝓝 (osMomDist4D E m ψ)) :=
    ((osMomDist4D E m).continuous.tendsto ψ).comp (tendsto_cutBall4D_smul m ψ)
  have hzero_R (R : ℕ) : osMomDist4D E m (SchwartzMap.smulLeftCLM ℂ (cutBall4D m R) ψ) = 0 := by
    refine hcomp_case _ ?_ ?_
    · refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Fin m → Momentum) (2 * (2 : ℝ) ^ R)) fun q hq => ?_
      rw [Metric.mem_closedBall, dist_zero_right]
      by_contra hgt; push Not at hgt
      have hge : 2 * (4 : ℝ) ^ R ≤ normSqConfig4D m q := by
        have hsq : ‖q‖ ^ 2 ≤ normSqConfig4D m q := by
          have hpi : ‖q‖ ≤ Real.sqrt (normSqConfig4D m q) :=
            (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun i =>
              (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun μ => by
                rw [Real.norm_eq_abs]
                refine Real.le_sqrt_of_sq_le ?_
                rw [sq_abs]; unfold normSqConfig4D
                exact (Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ μ)).trans
                  (Finset.single_le_sum (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _) (Finset.mem_univ i))
          have h1 := pow_le_pow_left₀ (norm_nonneg q) hpi 2
          have hnn : 0 ≤ normSqConfig4D m q :=
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
          rwa [Real.sq_sqrt hnn] at h1
        have h4 : (2 * (2 : ℝ) ^ R) ^ 2 = 4 * (4 : ℝ) ^ R := by
          rw [mul_pow, ← pow_mul, mul_comm R 2, pow_mul]; norm_num
        have hsq_gt : (2 * (2 : ℝ) ^ R) ^ 2 < ‖q‖ ^ 2 := by
          have hpos : 0 < 2 * (2 : ℝ) ^ R := by positivity
          nlinarith
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 4) R]
      exact hq (by
        rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_cutBall4D m R), smul_eq_mul,
          cutBall4D_eq_zero hge, zero_mul])
    · refine Set.disjoint_left.mpr fun q hq hcone => Set.disjoint_left.mp hdisj ?_ hcone
      refine closure_minimal (fun z hz => ?_) (isClosed_tsupport _) hq
      exact subset_closure fun h0 => hz (by
        rw [SchwartzMap.smulLeftCLM_apply_apply (hasTemperateGrowth_cutBall4D m R), smul_eq_mul, h0, mul_zero])
  simp_rw [hzero_R] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

/-! ### Full `n`-Point Minkowski Wightman Distributions `osWightmanDist` & Poincaré Invariance -/

/-- Continuous inclusion `SchwartzConfig 0 →L[ℂ] S0Config 0` (since `ZeroAtCoincidences 0 = ⊤`). -/
def s0ConfigZeroCLM : SchwartzConfig 0 →L[ℂ] S0Config 0 where
  toFun Φ := ⟨Φ, mem_zeroAtCoincidences_zero Φ⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := continuous_id.subtype_mk _

/-- Full `n`-point Minkowski Wightman tempered distribution reconstructed from `E`. -/
def osWightmanDist (E : OS1975SchwingerSystem4D) : ∀ n : ℕ, SchwartzConfig n →L[ℂ] ℂ
  | 0 => (E.S 0).comp s0ConfigZeroCLM
  | m + 1 => (osWightmanDiff4D E m).comp (diffMarginal m)

lemma osWightmanDist_norm_zero (E : OS1975SchwingerSystem4D) :
    osWightmanDist E 0 (prodSchwartz Fin.elim0) =
      E.S 0 ⟨prodSchwartz Fin.elim0, mem_zeroAtCoincidences_zero _⟩ := rfl

lemma osWightmanDist_diffLift (E : OS1975SchwingerSystem4D) (m : ℕ) :
    (osWightmanDist E (m + 1)).comp (diffLiftCLM m unitGauss4D) = osWightmanDiff4D E m := by
  ext G
  change osWightmanDiff4D E m (diffMarginal m (diffLift m unitGauss4D G)) = osWightmanDiff4D E m G
  rw [diffMarginal_diffLift, integral_unitGauss4D, one_smul]

theorem osWightmanDist_spectral_support (E : OS1975SchwingerSystem4D) (m : ℕ) :
    HasForwardConeFourierSupport m ((osWightmanDist E (m + 1)).comp (diffLiftCLM m unitGauss4D)) := by
  rw [osWightmanDist_diffLift]
  exact osWightmanDiff4D_forwardConeSupport E m

lemma diffMarginal_transConfigSchwartz {m : ℕ} (a : Momentum) (Φ : SchwartzConfig (m + 1)) :
    diffMarginal m (transConfigSchwartz (m + 1) a Φ) = diffMarginal m Φ := by
  apply (nPointMinkFourierPosCLE m).injective
  ext p
  change nPointMinkFourierPosCLE m ((nPointMinkFourierPosCLE m).symm _) p =
    nPointMinkFourierPosCLE m ((nPointMinkFourierPosCLE m).symm _) p
  rw [ContinuousLinearEquiv.apply_symm_apply, ContinuousLinearEquiv.apply_symm_apply]
  change nPointMinkFourierPosCLE (m + 1) (transConfigSchwartz (m + 1) a Φ) (diffMomCLM m p) =
    nPointMinkFourierPosCLE (m + 1) Φ (diffMomCLM m p)
  rw [nPointMinkFourierPosCLE_apply, nPointMinkFourierPosCLE_apply]
  unfold nPointMinkFourierPos
  have hsh := MeasureTheory.integral_add_right_eq_self (μ := volume)
    (fun x : Fin (m + 1) → Momentum => transConfigSchwartz (m + 1) a Φ x *
      Complex.exp (I * ∑ k : Fin (m + 1), (minkowskiBilin (diffMomCLM m p k) (x k) : ℂ))) (fun _ => a)
  rw [← hsh]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  have hΦ : transConfigSchwartz (m + 1) a Φ (y + fun _ => a) = Φ y := by
    rw [transConfigSchwartz_apply]; congr 1; funext k; simp
  have hsum_a : ∑ k : Fin (m + 1), minkowskiBilin (diffMom m p k) a = 0 := by
    have h := sum_minkowskiBilin_diffMom p (fun _ => a)
    simpa [sub_self, minkowskiBilin, minkDot] using h
  have hexp : ∑ k : Fin (m + 1), (minkowskiBilin (diffMomCLM m p k) ((y + fun _ : Fin (m + 1) => a) k) : ℂ) =
      ∑ k : Fin (m + 1), (minkowskiBilin (diffMomCLM m p k) (y k) : ℂ) := by
    have hlin (k : Fin (m + 1)) :
        minkowskiBilin (diffMom m p k) (y k + a) =
          minkowskiBilin (diffMom m p k) (y k) + minkowskiBilin (diffMom m p k) a := by
      unfold minkowskiBilin minkDot; simp only [Pi.add_apply]; ring
    change ∑ k : Fin (m + 1), (minkowskiBilin (diffMom m p k) (y k + a) : ℂ) = _
    simp_rw [hlin, Complex.ofReal_add, Finset.sum_add_distrib]
    have hsumC : (∑ k : Fin (m + 1), (minkowskiBilin (diffMom m p k) a : ℂ)) = 0 := by
      rw [← Complex.ofReal_sum, hsum_a, Complex.ofReal_zero]
    rw [hsumC, add_zero]; rfl
  rw [hΦ, hexp]

lemma diffMarginal_sl2ActSchwartz {m : ℕ} (A : SL2C) (Φ : SchwartzConfig (m + 1)) :
    diffMarginal m (sl2ActSchwartz (m + 1) A Φ) = sl2ActSchwartz m A (diffMarginal m Φ) := by
  apply (nPointMinkFourierPosCLE m).injective
  rw [nPointMinkFourierPosCLE_sl2ActSchwartz]
  apply SchwartzMap.ext; intro p
  have hl : (nPointMinkFourierPosCLE m (diffMarginal m (sl2ActSchwartz (m + 1) A Φ))) p =
      nPointMinkFourierPosCLE (m + 1) (sl2ActSchwartz (m + 1) A Φ) (diffMomCLM m p) := by
    change nPointMinkFourierPosCLE m ((nPointMinkFourierPosCLE m).symm _) p = _
    rw [ContinuousLinearEquiv.apply_symm_apply]; rfl
  have hr : (sl2ActSchwartz m A (nPointMinkFourierPosCLE m (diffMarginal m Φ))) p =
      nPointMinkFourierPosCLE (m + 1) Φ (diffMomCLM m (sl2ActConfig A⁻¹ p)) := by
    rw [sl2ActSchwartz_apply]
    change nPointMinkFourierPosCLE m ((nPointMinkFourierPosCLE m).symm _) (sl2ActConfig A⁻¹ p) = _
    rw [ContinuousLinearEquiv.apply_symm_apply]; rfl
  rw [hl, hr, nPointMinkFourierPosCLE_sl2ActSchwartz, sl2ActSchwartz_apply]
  refine congrArg (⇑(nPointMinkFourierPosCLE (m + 1) Φ)) (funext fun k => ?_)
  change sl2Act A⁻¹ (diffMom m p k) = diffMom m (sl2ActConfig A⁻¹ p) k
  by_cases h1 : 0 < k.1 <;> by_cases h2 : k.1 < m <;>
    simp [diffMom, h1, h2, sl2ActConfig, sl2Act_zero, sl2Act_neg,
      show ∀ u v : Momentum, sl2Act A⁻¹ (u - v) = sl2Act A⁻¹ u - sl2Act A⁻¹ v from fun u v => by
        rw [sub_eq_add_neg, sl2Act_add, sl2Act_neg, ← sub_eq_add_neg]]

/-- Full `PoincareCover` invariance of `osWightmanDist E n` for every `n : ℕ`. -/
theorem osWightmanDist_poincare_inv (E : OS1975SchwingerSystem4D) {n : ℕ} (g : PoincareCover)
    (Φ : SchwartzConfig n) :
    osWightmanDist E n (poincareConfigSchwartz n g Φ) = osWightmanDist E n Φ := by
  cases n with
  | zero =>
    congr 1; ext x; rw [poincareConfigSchwartz_apply]; congr 1; exact Subsingleton.elim _ _
  | succ m =>
    change osWightmanDiff4D E m (diffMarginal m (transConfigSchwartz (m + 1) g.trans
      (sl2ActSchwartz (m + 1) g.rot Φ))) = osWightmanDiff4D E m (diffMarginal m Φ)
    rw [diffMarginal_transConfigSchwartz, diffMarginal_sl2ActSchwartz, osWightmanDiff4D_sl2_inv]

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
