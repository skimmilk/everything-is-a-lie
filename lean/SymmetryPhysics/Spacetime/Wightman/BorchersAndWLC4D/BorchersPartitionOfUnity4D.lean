/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D.MultiFieldBackground4D

/-!
# Support-Preserving Cutoff & Bilinear Partition of Unity on Spacelike Pairs

Proves that any jointly continuous bilinear form `B : TestFn4D →ₗ[ℂ] TestFn4D →ₗ[ℂ] ℂ` that
vanishes on sufficiently small open balls around every spacelike pair `(y₀, z₀)` vanishes
identically on all `StrictSpacelikeSeparated f g`:

1. Smooth radial cutoff `radCutoffMul` preserving `tsupport` and converging in Schwartz topology
   (`tendsto_radCutoffMul`), reducing general Schwartz functions to compactly supported ones.
2. Smooth cubical partition of unity `compactSupport_eq_finset_sum_smallBall_sub` decomposing any
   compactly supported `g : TestFn4D` into a finite sum of `TestFn4D` pieces supported inside
   `Function.support g ∩ Metric.ball (y k) r`.
3. `strictSpacelike_bilinear_eq_zero_of_local_balls`: combines compact cover + Lebesgue radius +
   radial cutoff approximation.
-/

namespace SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
open Matrix MeasureTheory Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix InnerProductSpace

noncomputable section

private def radCutoff4D (R : ℝ) (x : Momentum) : ℂ :=
  ((Real.smoothTransition (2 - eucNormSq x / (4 * R ^ 2)) : ℝ) : ℂ)

private lemma contDiff_radCutoff4D (R : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (radCutoff4D R) := by
  have heuc : ContDiff ℝ (⊤ : ℕ∞) eucNormSq := by
    unfold eucNormSq
    have hc (μ : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (fun x : Momentum => x μ ^ 2) :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff).pow 2
    exact (((hc 0).add (hc 1)).add (hc 2)).add (hc 3)
  exact Complex.ofRealCLM.contDiff.comp ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp
    (contDiff_const.sub (heuc.div_const (4 * R ^ 2))))

private lemma eucNormSq_ge_norm_sq (x : Momentum) : ‖x‖ ^ 2 ≤ eucNormSq x := by
  have hcoord (μ : Fin 4) : ‖x μ‖ ^ 2 ≤ eucNormSq x := by
    unfold eucNormSq
    fin_cases μ <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Real.norm_eq_abs, sq_abs] <;>
      nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (x 2), sq_nonneg (x 3)]
  have hle : ‖x‖ ≤ Real.sqrt (eucNormSq x) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun μ => Real.le_sqrt_of_sq_le (hcoord μ)
  have hnn : 0 ≤ eucNormSq x := by unfold eucNormSq; positivity
  calc ‖x‖ ^ 2 ≤ (Real.sqrt (eucNormSq x)) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hle 2
    _ = eucNormSq x := Real.sq_sqrt hnn

private lemma eucNormSq_le_four_norm_sq (x : Momentum) : eucNormSq x ≤ 4 * ‖x‖ ^ 2 := by
  have hμ (μ : Fin 4) : x μ ^ 2 ≤ ‖x‖ ^ 2 := by
    have h : |x μ| ≤ ‖x‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm x μ
    rw [← sq_abs (x μ)]; exact pow_le_pow_left₀ (abs_nonneg _) h 2
  unfold eucNormSq; linarith [hμ 0, hμ 1, hμ 2, hμ 3]

private def radCutoffMul {R : ℝ} (hR : 0 < R) (f : TestFn4D) : TestFn4D :=
  HasCompactSupport.toSchwartzMap
    (f := fun x : Momentum => radCutoff4D R x * f x)
    (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Momentum) (3 * R))
      fun x hx => by
        rw [Metric.mem_closedBall, dist_zero_right]; by_contra hlt; push Not at hlt
        have h1 : 9 * R ^ 2 ≤ eucNormSq x := by have := eucNormSq_ge_norm_sq x; nlinarith [norm_nonneg x]
        have h2 : 2 - eucNormSq x / (4 * R ^ 2) ≤ 0 := by
          have : 2 ≤ eucNormSq x / (4 * R ^ 2) := by rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * R ^ 2)]; nlinarith
          linarith
        exact hx (by simp [radCutoff4D, Real.smoothTransition.zero_of_nonpos h2]))
    ((contDiff_radCutoff4D R).mul (f.smooth ⊤))

private lemma tsupport_radCutoffMul_subset {R : ℝ} (hR : 0 < R) (f : TestFn4D) :
    tsupport (radCutoffMul hR f : Momentum → ℂ) ⊆ tsupport (f : Momentum → ℂ) :=
  closure_mono fun x hx hf0 => hx (show radCutoff4D R x * f x = 0 by rw [hf0, mul_zero])

private lemma hasCompactSupport_radCutoffMul {R : ℝ} (hR : 0 < R) (f : TestFn4D) :
    HasCompactSupport (radCutoffMul hR f : Momentum → ℂ) :=
  HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Momentum) (3 * R)) fun x hx => by
    rw [Metric.mem_closedBall, dist_zero_right]; by_contra hlt; push Not at hlt
    have h1 : 9 * R ^ 2 ≤ eucNormSq x := by have := eucNormSq_ge_norm_sq x; nlinarith [norm_nonneg x]
    have h2 : 2 - eucNormSq x / (4 * R ^ 2) ≤ 0 := by
      have : 2 ≤ eucNormSq x / (4 * R ^ 2) := by rw [le_div_iff₀ (by positivity : (0 : ℝ) < 4 * R ^ 2)]; nlinarith
      linarith
    exact hx (show radCutoff4D R x * f x = 0 by simp [radCutoff4D, Real.smoothTransition.zero_of_nonpos h2])

private lemma tendsto_radCutoffMul (f : TestFn4D) :
    Tendsto (fun n : ℕ => radCutoffMul (show (0 : ℝ) < (n : ℝ) + 1 by positivity) f) atTop (𝓝 f) := by
  have hB : ∀ j : ℕ, ∃ B : ℝ, 0 ≤ B ∧ ∀ R : ℝ, 1 ≤ R → ∀ x : Momentum,
      ‖iteratedFDeriv ℝ j (fun y => (1 : ℂ) - radCutoff4D R y) x‖ ≤ B := fun j => by
    have hcomp1 : HasCompactSupport (radCutoff4D 1) :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Momentum) 3) fun x hx => by
        rw [Metric.mem_closedBall, dist_zero_right]; by_contra hlt; push Not at hlt
        have h1 : 9 ≤ eucNormSq x := by have := eucNormSq_ge_norm_sq x; nlinarith [norm_nonneg x]
        have h2 : 2 - eucNormSq x / (4 * 1 ^ 2) ≤ 0 := by linarith
        exact hx (by unfold radCutoff4D; rw [Real.smoothTransition.zero_of_nonpos h2, Complex.ofReal_zero])
    have hcont_j : Continuous fun y : Momentum => ‖iteratedFDeriv ℝ j (radCutoff4D 1) y‖ :=
      ((contDiff_radCutoff4D 1).continuous_iteratedFDeriv (m := j) (WithTop.coe_le_coe.mpr le_top)).norm
    obtain ⟨xM, hM⟩ := hcont_j.exists_forall_ge_of_hasCompactSupport ((hcomp1.iteratedFDeriv j).norm)
    refine ⟨1 + ‖iteratedFDeriv ℝ j (radCutoff4D 1) xM‖, by positivity, fun R hR x => ?_⟩
    have hRpos : 0 < R := by linarith
    cases j with
    | zero =>
      rw [norm_iteratedFDeriv_zero]
      have h0 : 0 ≤ Real.smoothTransition (2 - eucNormSq x / (4 * R ^ 2)) := Real.smoothTransition.nonneg _
      have h1 : Real.smoothTransition (2 - eucNormSq x / (4 * R ^ 2)) ≤ 1 := Real.smoothTransition.le_one _
      rw [show (1 : ℂ) - radCutoff4D R x = ((1 - Real.smoothTransition (2 - eucNormSq x / (4 * R ^ 2)) : ℝ) : ℂ) by
        simp [radCutoff4D], Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith [norm_nonneg (iteratedFDeriv ℝ 0 (radCutoff4D 1) xM)]
    | succ j' =>
      have hsub : iteratedFDeriv ℝ (j' + 1) (fun y => (1 : ℂ) - radCutoff4D R y) x =
          -iteratedFDeriv ℝ (j' + 1) (radCutoff4D R) x := by
        rw [show (fun y : Momentum => (1 : ℂ) - radCutoff4D R y) = (fun _ => (1 : ℂ)) - radCutoff4D R from rfl,
          iteratedFDeriv_sub_apply contDiffAt_const
            ((contDiff_radCutoff4D R).of_le (WithTop.coe_le_coe.mpr le_top)).contDiffAt,
          iteratedFDeriv_const_of_ne (Nat.succ_ne_zero j'), Pi.zero_apply, zero_sub]
      rw [hsub, norm_neg]
      let L : Momentum →L[ℝ] Momentum := R⁻¹ • ContinuousLinearMap.id ℝ Momentum
      have hcomp : radCutoff4D R = radCutoff4D 1 ∘ L := funext fun y => by
        simp only [Function.comp_apply, radCutoff4D, L, eucNormSq, _root_.smul_apply,
          ContinuousLinearMap.id_apply, Pi.smul_apply, smul_eq_mul]
        congr 2; field_simp [hRpos.ne']
      rw [hcomp, L.iteratedFDeriv_comp_right ((contDiff_radCutoff4D 1).of_le (WithTop.coe_le_coe.mpr le_top)) x le_rfl]
      have hLop : ‖L‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
        change ‖R⁻¹ • v‖ ≤ 1 * ‖v‖
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le), one_mul]
        exact mul_le_of_le_one_left (norm_nonneg v) (inv_le_one_of_one_le₀ hR)
      exact ((ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans
        (mul_le_of_le_one_right (norm_nonneg _) (Finset.prod_le_one (fun _ _ => norm_nonneg _) fun _ _ => hLop))).trans
        ((hM (L x)).trans (by linarith))
  rw [(schwartz_withSeminorms ℂ Momentum ℂ).tendsto_nhds_atTop _ f]
  intro ⟨k, m⟩ ε hε
  choose B hB_nn hB_bd using hB
  let K : ℝ := ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * B i * SchwartzMap.seminorm ℂ (k + 1) (m - i) f
  have hK_nn : 0 ≤ K := Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hB_nn i)) (apply_nonneg _ _)
  obtain ⟨N, hN⟩ := exists_nat_gt (K / ε)
  refine ⟨N, fun n hn => ?_⟩
  set R : ℝ := (n : ℝ) + 1
  have hR_ge1 : 1 ≤ R := by dsimp only [R]; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hR_pos : 0 < R := by linarith
  have hsem : SchwartzMap.seminorm ℂ k m (radCutoffMul hR_pos f - f) ≤ K / R := by
    rw [← map_neg_eq_map, neg_sub]
    refine SchwartzMap.seminorm_le_bound ℂ k m _ (div_nonneg hK_nn hR_pos.le) fun x => ?_
    have hfun : (⇑(f - radCutoffMul hR_pos f) : Momentum → ℂ) = fun y => ((1 : ℂ) - radCutoff4D R y) * f y := by
      ext y; change f y - radCutoff4D R y * f y = _; ring
    rw [hfun]
    by_cases hx : ‖x‖ < R
    · have hev : (fun y : Momentum => ((1 : ℂ) - radCutoff4D R y) * f y) =ᶠ[𝓝 x] fun _ => 0 := by
        filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hx] with y hy
        have h1 : eucNormSq y ≤ 4 * R ^ 2 := (eucNormSq_le_four_norm_sq y).trans (by nlinarith [norm_nonneg y])
        have h2 : 1 ≤ 2 - eucNormSq y / (4 * R ^ 2) := by
          have : eucNormSq y / (4 * R ^ 2) ≤ 1 := (div_le_one (by positivity)).mpr h1; linarith
        simp [radCutoff4D, Real.smoothTransition.one_of_one_le h2]
      rw [(hev.iteratedFDeriv ℝ m).self_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply, norm_zero, mul_zero]
      exact div_nonneg hK_nn hR_pos.le
    · push Not at hx
      have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := m) (N := (⊤ : ℕ∞))
        ((contDiff_const (c := (1 : ℂ))).sub (contDiff_radCutoff4D R)) (f.smooth ⊤) x (WithTop.coe_le_coe.mpr le_top)
      have hpow_div : ‖x‖ ^ k ≤ ‖x‖ ^ (k + 1) / R := by
        rw [le_div_iff₀ hR_pos, pow_succ]; exact mul_le_mul_of_nonneg_left hx (pow_nonneg (norm_nonneg x) k)
      calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (fun y => ((1 : ℂ) - radCutoff4D R y) * f y) x‖
          ≤ (‖x‖ ^ (k + 1) / R) * ∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) *
              ‖iteratedFDeriv ℝ i (fun y => (1 : ℂ) - radCutoff4D R y) x‖ * ‖iteratedFDeriv ℝ (m - i) (⇑f) x‖ :=
            mul_le_mul hpow_div hleib (norm_nonneg _) (div_nonneg (pow_nonneg (norm_nonneg x) _) hR_pos.le)
        _ = (∑ i ∈ Finset.range (m + 1), (m.choose i : ℝ) * ‖iteratedFDeriv ℝ i (fun y => (1 : ℂ) - radCutoff4D R y) x‖ *
              (‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (m - i) (⇑f) x‖)) / R := by
            rw [div_mul_eq_mul_div, Finset.mul_sum]; congr 1; exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ K / R := div_le_div_of_nonneg_right (Finset.sum_le_sum fun i _ =>
            mul_le_mul (mul_le_mul_of_nonneg_left (hB_bd i R hR_ge1 x) (Nat.cast_nonneg _))
              (SchwartzMap.le_seminorm ℂ (k + 1) (m - i) f x)
              (mul_nonneg (pow_nonneg (norm_nonneg x) _) (norm_nonneg _))
              (mul_nonneg (Nat.cast_nonneg _) (hB_nn i))) hR_pos.le
  refine hsem.trans_lt ?_; rw [div_lt_iff₀ hR_pos]
  have h1 : K / ε < R := hN.trans (by have : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hn; dsimp only [R]; linarith)
  linarith [(div_lt_iff₀ hε).mp h1]

private lemma compactSupport_eq_finset_sum_smallBall_sub {g : TestFn4D} (hg : HasCompactSupport (⇑g))
    {r : ℝ} (hr : 0 < r) :
    ∃ (ι : Finset (Fin 4 → ℤ)) (y : (Fin 4 → ℤ) → Momentum) (h : (Fin 4 → ℤ) → TestFn4D),
      (∀ k ∈ ι, Function.support (h k) ⊆ Function.support (⇑g) ∩ Metric.ball (y k) r) ∧
      g = ∑ k ∈ ι, h k := by
  obtain ⟨K₀, hK₀⟩ := hg.isBounded.subset_closedBall (0 : Momentum)
  let K : ℝ := max K₀ 1
  have hg_ball : Function.support (⇑g) ⊆ Metric.closedBall (0 : Momentum) K :=
    fun x hx => Metric.closedBall_subset_closedBall (le_max_left K₀ 1) (hK₀ (subset_tsupport _ hx))
  let δ : ℝ := r / 4; have hδ : 0 < δ := by dsimp only [δ]; positivity
  let N : ℕ := Nat.ceil ((K + 2) / δ) + 2
  let I : Finset ℤ := Finset.Icc (-(N : ℤ)) (N : ℤ)
  let b1 : ℝ → ℝ := fun u => Real.smoothTransition (2 - 4 * u ^ 2)
  have hb1_cd : ContDiff ℝ (⊤ : ℕ∞) b1 :=
    (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_const.sub (contDiff_const.mul (contDiff_id.pow 2)))
  let φ : ℤ → ℝ → ℝ := fun j t => b1 (t / δ - (j : ℝ))
  let S : ℝ → ℝ := fun t => ∑ j ∈ I, φ j t
  let D : ℝ → ℝ := fun t => S t + Real.smoothTransition (t ^ 2 - (K + 1) ^ 2)
  have hφ_cd (j : ℤ) : ContDiff ℝ (⊤ : ℕ∞) (φ j) := hb1_cd.comp ((contDiff_id.div_const δ).sub contDiff_const)
  have hD_cd : ContDiff ℝ (⊤ : ℕ∞) D :=
    (ContDiff.sum fun j _ => hφ_cd j).add
      ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp ((contDiff_id.pow 2).sub contDiff_const))
  have hS_ge1 : ∀ t : ℝ, |t| ≤ K + 2 → 1 ≤ S t := fun t ht => by
    let j₀ : ℤ := ⌊t / δ + 1 / 2⌋
    have hj₀_le : (j₀ : ℝ) ≤ t / δ + 1 / 2 := Int.floor_le (t / δ + 1 / 2)
    have hj₀_lt : t / δ + 1 / 2 < (j₀ : ℝ) + 1 := Int.lt_floor_add_one (t / δ + 1 / 2)
    have hdiff : |t / δ - (j₀ : ℝ)| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hj₀_mem : j₀ ∈ I := by
      rw [Finset.mem_Icc]
      have habs : |t / δ| ≤ (K + 2) / δ := by rw [abs_div, abs_of_pos hδ]; exact div_le_div_of_nonneg_right ht hδ.le
      have hN_r : (K + 2) / δ + 2 ≤ (N : ℝ) := by dsimp only [N]; push_cast; linarith [Nat.le_ceil ((K + 2) / δ)]
      exact ⟨by exact_mod_cast (by linarith [(abs_le.mp habs).1] : -(N : ℝ) ≤ (j₀ : ℝ)),
        by exact_mod_cast (by linarith [(abs_le.mp habs).2] : (j₀ : ℝ) ≤ (N : ℝ))⟩
    have h1 : φ j₀ t = 1 := Real.smoothTransition.one_of_one_le (by
      have hsq : (t / δ - (j₀ : ℝ)) ^ 2 ≤ 1 / 4 := by rw [← sq_abs]; nlinarith [abs_nonneg (t / δ - (j₀ : ℝ))]
      linarith)
    calc (1 : ℝ) = φ j₀ t := h1.symm
      _ ≤ ∑ j ∈ I, φ j t := Finset.single_le_sum (f := fun j => φ j t)
          (fun j _ => Real.smoothTransition.nonneg _) hj₀_mem
  have hD_ge1 : ∀ t : ℝ, 1 ≤ D t := fun t => by
    by_cases ht : |t| ≤ K + 2
    · exact (hS_ge1 t ht).trans (le_add_of_nonneg_right (Real.smoothTransition.nonneg _))
    · push Not at ht
      have hsq : (K + 2) ^ 2 ≤ t ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (by linarith [le_max_right K₀ 1]) ht.le 2
      have htr : Real.smoothTransition (t ^ 2 - (K + 1) ^ 2) = 1 :=
        Real.smoothTransition.one_of_one_le (by nlinarith [le_max_right K₀ 1])
      have hS_nn : 0 ≤ S t := Finset.sum_nonneg fun _ _ => Real.smoothTransition.nonneg _
      dsimp only [D]; linarith
  have hD_eq_S : ∀ t : ℝ, |t| ≤ K → D t = S t := fun t ht => by
    have hsq : t ^ 2 ≤ (K + 1) ^ 2 := by rw [← sq_abs t]; exact pow_le_pow_left₀ (abs_nonneg t) (by linarith) 2
    dsimp only [D]; rw [Real.smoothTransition.zero_of_nonpos (by linarith), add_zero]
  let w : ℤ → ℝ → ℝ := fun j t => φ j t / D t
  have hw_cd (j : ℤ) : ContDiff ℝ (⊤ : ℕ∞) (w j) := (hφ_cd j).div hD_cd fun t => (lt_of_lt_of_le zero_lt_one (hD_ge1 t)).ne'
  let ι : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ : Fin 4 => I
  let y : (Fin 4 → ℤ) → Momentum := fun k μ => δ * (k μ : ℝ)
  let rawH : (Fin 4 → ℤ) → Momentum → ℂ := fun k x => ((∏ μ : Fin 4, w (k μ) (x μ) : ℝ) : ℂ) * g x
  have hsupp_raw (k : Fin 4 → ℤ) : Function.support (rawH k) ⊆ Function.support (⇑g) ∩ Metric.ball (y k) r := fun x hx => by
    refine ⟨fun hg0 => hx (by simp [rawH, hg0]), ?_⟩
    rw [Metric.mem_ball, dist_eq_norm, pi_norm_lt_iff hr]; intro μ
    have hprod_ne : (∏ ν : Fin 4, w (k ν) (x ν)) ≠ 0 := fun h0 =>
      hx (by show ((∏ ν : Fin 4, w (k ν) (x ν) : ℝ) : ℂ) * g x = 0; rw [h0, Complex.ofReal_zero, zero_mul])
    have hw_ne : w (k μ) (x μ) ≠ 0 := Finset.prod_ne_zero_iff.mp hprod_ne μ (Finset.mem_univ μ)
    have hφ_ne : b1 (x μ / δ - (k μ : ℝ)) ≠ 0 := fun h0 => hw_ne (by simp [w, φ, h0])
    have hlt : |x μ / δ - (k μ : ℝ)| < 3 / 4 := by
      by_contra hge; push Not at hge
      have hsq : 9 / 16 ≤ (x μ / δ - (k μ : ℝ)) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (x μ / δ - (k μ : ℝ))]
      exact hφ_ne (Real.smoothTransition.zero_of_nonpos (by linarith))
    have hmul : |x μ - y k μ| < (3 / 4) * δ := by
      rw [show x μ - y k μ = δ * (x μ / δ - (k μ : ℝ)) by dsimp only [y]; field_simp [hδ.ne'], abs_mul, abs_of_pos hδ]
      exact (mul_lt_mul_of_pos_left hlt hδ).trans_eq (by ring)
    change |x μ - y k μ| < r; dsimp only [δ] at hmul; linarith
  have hraw_cd (k : Fin 4 → ℤ) : ContDiff ℝ (⊤ : ℕ∞) (rawH k) := by
    have hcoord (μ : Fin 4) : ContDiff ℝ (⊤ : ℕ∞) (fun x : Momentum => w (k μ) (x μ)) :=
      (hw_cd (k μ)).comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 4 => ℝ) μ).contDiff
    have hprod_cd : ContDiff ℝ (⊤ : ℕ∞) (fun x : Momentum => ∏ μ : Fin 4, w (k μ) (x μ)) := by
      rw [show (fun x : Momentum => ∏ μ : Fin 4, w (k μ) (x μ)) =
        fun x => w (k 0) (x 0) * w (k 1) (x 1) * w (k 2) (x 2) * w (k 3) (x 3) from funext fun x => Fin.prod_univ_four _]
      exact (((hcoord 0).mul (hcoord 1)).mul (hcoord 2)).mul (hcoord 3)
    exact (Complex.ofRealCLM.contDiff.comp hprod_cd).mul (g.smooth ⊤)
  let h : (Fin 4 → ℤ) → TestFn4D := fun k =>
    HasCompactSupport.toSchwartzMap
      (HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (y k) r)
        ((hsupp_raw k).trans (Set.inter_subset_right.trans Metric.ball_subset_closedBall))) (hraw_cd k)
  refine ⟨ι, y, h, fun k _ => hsupp_raw k, ?_⟩
  ext x; rw [_root_.sum_apply]
  change g x = ∑ k ∈ ι, ((∏ μ : Fin 4, w (k μ) (x μ) : ℝ) : ℂ) * g x
  rw [← Finset.sum_mul]
  by_cases hgx : g x = 0
  · simp [hgx]
  · have hxK : ‖x‖ ≤ K := by simpa [Metric.mem_closedBall, dist_zero_right] using hg_ball hgx
    have hsum_r : ∑ k ∈ ι, ∏ μ : Fin 4, w (k μ) (x μ) = 1 := by
      rw [(Finset.prod_univ_sum (t := fun _ : Fin 4 => I) (f := fun μ j => w j (x μ))).symm]
      refine Finset.prod_eq_one fun μ _ => ?_
      have hxμ : |x μ| ≤ K := le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x μ) hxK
      dsimp only [w]; rw [← Finset.sum_div]; change S (x μ) / D (x μ) = 1
      rw [← hD_eq_S (x μ) hxμ]; exact div_self (lt_of_lt_of_le zero_lt_one (hD_ge1 (x μ))).ne'
    rw [← Complex.ofReal_sum, hsum_r, Complex.ofReal_one, one_mul]

/-- **Bilinear Small-Ball to Strict-Spacelike Globalization:**
If a jointly continuous bilinear form `B : TestFn4D →ₗ[ℂ] TestFn4D →ₗ[ℂ] ℂ` vanishes on small
open balls around every spacelike pair `(y₀, z₀)`, then `B f g = 0` for ALL `f, g : TestFn4D`
with `StrictSpacelikeSeparated f g`. -/
theorem strictSpacelike_bilinear_eq_zero_of_local_balls
    (B : TestFn4D →ₗ[ℂ] TestFn4D →ₗ[ℂ] ℂ)
    (hB_cont : Continuous fun p : TestFn4D × TestFn4D => B p.1 p.2)
    (hlocal : ∀ y₀ z₀ : Momentum, (y₀ - z₀) ∈ SpacelikeSet →
      ∃ δ > 0, ∀ f g : TestFn4D,
        Function.support f ⊆ Metric.ball y₀ δ → Function.support g ⊆ Metric.ball z₀ δ → B f g = 0)
    {f g : TestFn4D} (hsep : StrictSpacelikeSeparated f g) :
    B f g = 0 := by
  have hcomp_case : ∀ f' g' : TestFn4D, HasCompactSupport (⇑f') → HasCompactSupport (⇑g') →
      StrictSpacelikeSeparated f' g' → B f' g' = 0 := by
    intro f' g' hf' hg' hsep'
    classical
    let K₁ : Set Momentum := tsupport (f' : Momentum → ℂ)
    let K₂ : Set Momentum := tsupport (g' : Momentum → ℂ)
    have hK_comp : IsCompact (K₁ ×ˢ K₂) := hf'.prod hg'
    let U : Momentum × Momentum → Set (Momentum × Momentum) := fun p =>
      if h : (p.1 - p.2) ∈ SpacelikeSet then
        let δ := (hlocal p.1 p.2 h).choose
        Metric.ball p.1 (δ / 2) ×ˢ Metric.ball p.2 (δ / 2)
      else ∅
    have hU_open (p : Momentum × Momentum) : IsOpen (U p) := by
      dsimp only [U]; split_ifs
      · exact Metric.isOpen_ball.prod Metric.isOpen_ball
      · exact isOpen_empty
    have hcover : K₁ ×ˢ K₂ ⊆ ⋃ p ∈ K₁ ×ˢ K₂, U p := fun p hp => by
      refine Set.mem_iUnion₂.mpr ⟨p, hp, ?_⟩
      have hsp : (p.1 - p.2) ∈ SpacelikeSet := hsep' p.1 hp.1 p.2 hp.2
      simp only [U, dif_pos hsp]
      have hδ := (hlocal p.1 p.2 hsp).choose_spec.1
      exact ⟨Metric.mem_ball_self (half_pos hδ), Metric.mem_ball_self (half_pos hδ)⟩
    obtain ⟨t_set, ht_sub_set, ht_fin, ht_cov_set⟩ :=
      hK_comp.elim_finite_subcover_image (fun p _ => hU_open p) hcover
    let t : Finset (Momentum × Momentum) := ht_fin.toFinset
    have ht_sub : ∀ p ∈ t, p ∈ K₁ ×ˢ K₂ := fun p hp => ht_sub_set (ht_fin.mem_toFinset.mp hp)
    have ht_cov : K₁ ×ˢ K₂ ⊆ ⋃ p ∈ t, U p := fun x hx => by
      obtain ⟨p, hp, hxp⟩ := Set.mem_iUnion₂.mp (ht_cov_set hx)
      exact Set.mem_iUnion₂.mpr ⟨p, ht_fin.mem_toFinset.mpr hp, hxp⟩
    by_cases hte : t.Nonempty
    · let rad (p : Momentum × Momentum) : ℝ :=
        if h : (p.1 - p.2) ∈ SpacelikeSet then (hlocal p.1 p.2 h).choose / 4 else 1
      have hrad_pos : ∀ p ∈ t, 0 < rad p := fun p hp => by
        have hsp : (p.1 - p.2) ∈ SpacelikeSet := hsep' p.1 (ht_sub p hp).1 p.2 (ht_sub p hp).2
        simp only [rad, dif_pos hsp]; linarith [(hlocal p.1 p.2 hsp).choose_spec.1]
      let r : ℝ := t.inf' hte rad
      have hr_pos : 0 < r := (Finset.lt_inf'_iff hte).mpr hrad_pos
      obtain ⟨ι₁, y₁, h₁, hsupp₁, hsum₁⟩ := compactSupport_eq_finset_sum_smallBall_sub hf' hr_pos
      obtain ⟨ι₂, y₂, h₂, hsupp₂, hsum₂⟩ := compactSupport_eq_finset_sum_smallBall_sub hg' hr_pos
      rw [hsum₁, hsum₂, map_sum]
      refine Finset.sum_eq_zero fun k₂ hk₂ => ?_
      rw [map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_zero fun k₁ hk₁ => ?_
      by_cases hf0 : h₁ k₁ = 0
      · rw [hf0, map_zero, LinearMap.zero_apply]
      · by_cases hg0 : h₂ k₂ = 0
        · rw [hg0, map_zero]
        · have hex1 : ∃ a : Momentum, h₁ k₁ a ≠ 0 := by
            by_contra hall; push Not at hall; exact hf0 (by ext x; exact hall x)
          have hex2 : ∃ b : Momentum, h₂ k₂ b ≠ 0 := by
            by_contra hall; push Not at hall; exact hg0 (by ext x; exact hall x)
          rcases hex1 with ⟨a, ha⟩; rcases hex2 with ⟨b, hb⟩
          have hab_K : (a, b) ∈ K₁ ×ˢ K₂ :=
            ⟨subset_closure (hsupp₁ k₁ hk₁ ha).1, subset_closure (hsupp₂ k₂ hk₂ hb).1⟩
          obtain ⟨p, hp_t, hab_U⟩ := Set.mem_iUnion₂.mp (ht_cov hab_K)
          have hsp : (p.1 - p.2) ∈ SpacelikeSet := hsep' p.1 (ht_sub p hp_t).1 p.2 (ht_sub p hp_t).2
          simp only [U, dif_pos hsp] at hab_U
          set δ := (hlocal p.1 p.2 hsp).choose
          have hr_le : r ≤ δ / 4 := by
            have h1 : r ≤ rad p := Finset.inf'_le (f := rad) hp_t
            simp only [rad, dif_pos hsp] at h1; exact h1
          refine (hlocal p.1 p.2 hsp).choose_spec.2 (h₁ k₁) (h₂ k₂) (fun x hx => ?_) (fun z hz => ?_)
          · rw [Metric.mem_ball]
            have hxa : dist x a < 2 * r :=
              (dist_triangle x (y₁ k₁) a).trans_lt
                (by linarith [Metric.mem_ball.mp (hsupp₁ k₁ hk₁ hx).2,
                  show dist (y₁ k₁) a < r by rw [dist_comm]; exact Metric.mem_ball.mp (hsupp₁ k₁ hk₁ ha).2])
            have hap : dist a p.1 < δ / 2 := Metric.mem_ball.mp hab_U.1
            linarith [dist_triangle x a p.1]
          · rw [Metric.mem_ball]
            have hzb : dist z b < 2 * r :=
              (dist_triangle z (y₂ k₂) b).trans_lt
                (by linarith [Metric.mem_ball.mp (hsupp₂ k₂ hk₂ hz).2,
                  show dist (y₂ k₂) b < r by rw [dist_comm]; exact Metric.mem_ball.mp (hsupp₂ k₂ hk₂ hb).2])
            have hbp : dist b p.2 < δ / 2 := Metric.mem_ball.mp hab_U.2
            linarith [dist_triangle z b p.2]
    · rw [Finset.not_nonempty_iff_eq_empty] at hte
      rw [hte] at ht_cov
      have hempty : K₁ ×ˢ K₂ = ∅ := Set.subset_eq_empty ht_cov (by simp)
      by_cases hf0 : f' = 0
      · rw [hf0, map_zero, LinearMap.zero_apply]
      · have hex1 : ∃ a, f' a ≠ 0 := by by_contra h; push Not at h; exact hf0 (by ext x; exact h x)
        rcases hex1 with ⟨a, ha⟩
        have hg0 : g' = 0 := by
          ext b; by_contra hb
          exact Set.notMem_empty (a, b) (hempty ▸ ⟨subset_closure ha, subset_closure hb⟩)
        rw [hg0, map_zero]
  have hlim : Tendsto (fun n : ℕ =>
      B (radCutoffMul (show (0 : ℝ) < (n : ℝ) + 1 by positivity) f)
        (radCutoffMul (show (0 : ℝ) < (n : ℝ) + 1 by positivity) g)) atTop (𝓝 (B f g)) :=
    (hB_cont.tendsto (f, g)).comp ((tendsto_radCutoffMul f).prodMk_nhds (tendsto_radCutoffMul g))
  have hzero_n (n : ℕ) : B (radCutoffMul (show (0 : ℝ) < (n : ℝ) + 1 by positivity) f)
      (radCutoffMul (show (0 : ℝ) < (n : ℝ) + 1 by positivity) g) = 0 :=
    hcomp_case _ _ (hasCompactSupport_radCutoffMul _ f) (hasCompactSupport_radCutoffMul _ g)
      fun x hx y hy => hsep x (tsupport_radCutoffMul_subset _ f hx) y (tsupport_radCutoffMul_subset _ g hy)
  exact tendsto_nhds_unique hlim (tendsto_const_nhds.congr fun n => (hzero_n n).symm)

end
end SymmetryPhysics.Spacetime.Wightman.BorchersAndWLC4D
