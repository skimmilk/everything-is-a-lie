/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.DeconvolutionTube

/-!
# Exact Mollifier Convolution Recovery `uncondTube_conv_eq_regTube`

Proves that convolving the unconditional deconvolved tube function `uncondTube hm hlam k` with
the Gevrey mollifier `gevreyScaledBump ε hε` recovers `regTube hm hlam k ε hε` identically on
all of `ForwardTube2D k` for every `ε ∈ (0, 1]`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Topology Classical
open MeasureTheory Filter Complex

noncomputable section

/-! ### 1. Linearity of `lcMultiDeriv` on Finite Sums and Dyadic Partition of Unity -/

private lemma osCoordDeriv_finsetSum {ι α : Type*} [Fintype ι] [DecidableEq ι] (κ : ι)
    (s : Finset α) {f : α → (ι → ℝ) → ℂ} {u : ι → ℝ}
    (hf : ∀ a ∈ s, DifferentiableAt ℝ (f a) u) :
    osCoordDeriv κ (fun v => ∑ a ∈ s, f a v) u = ∑ a ∈ s, osCoordDeriv κ (f a) u := by
  unfold osCoordDeriv
  have hhd : HasFDerivAt (fun v => ∑ a ∈ s, f a v) (∑ a ∈ s, fderiv ℝ (f a) u) u :=
    HasFDerivAt.fun_sum fun a ha => (hf a ha).hasFDerivAt
  rw [hhd.fderiv, FunLike.coe_sum, Finset.sum_apply]

private lemma osCoordDerivIter_finsetSum {ι α : Type*} [Fintype ι] [DecidableEq ι] (κ : ι)
    (s : Finset α) {U : Set (ι → ℝ)} (hU : IsOpen U) :
    ∀ (n : ℕ) {f : α → (ι → ℝ) → ℂ} {u : ι → ℝ}, u ∈ U →
      (∀ a ∈ s, ContDiffOn ℝ (⊤ : ℕ∞) (f a) U) →
      osCoordDerivIter κ n (fun v => ∑ a ∈ s, f a v) u = ∑ a ∈ s, osCoordDerivIter κ n (f a) u
  | 0, _, _, _, _ => by simp [osCoordDerivIter_zero_order]
  | n + 1, f, u, hu, hf => by
    rw [osCoordDerivIter_succ]
    have hev : osCoordDerivIter κ n (fun v => ∑ a ∈ s, f a v) =ᶠ[𝓝 u]
        fun v => ∑ a ∈ s, osCoordDerivIter κ n (f a) v := by
      filter_upwards [hU.mem_nhds hu] with v hv
      exact osCoordDerivIter_finsetSum κ s hU n hv hf
    rw [osCoordDeriv_congr_of_eventuallyEq κ hev, osCoordDeriv_finsetSum κ s (fun a ha =>
      (osCoordDerivIter_contDiffOn κ hU n (hf a ha)).differentiableOn (by simp) |>.differentiableAt (hU.mem_nhds hu))]
    exact Finset.sum_congr rfl fun a _ => (congr_fun (osCoordDerivIter_succ κ n (f a)) u).symm

private lemma lcMultiDeriv_finsetSum {k : ℕ} {α : Type*} (γ : LCIdx k → ℕ)
    (s : Finset α) {f : α → (LCIdx k → ℝ) → ℂ} (hf : ∀ a ∈ s, ContDiff ℝ (⊤ : ℕ∞) (f a))
    (u : LCIdx k → ℝ) :
    lcMultiDeriv γ (fun v => ∑ a ∈ s, f a v) u = ∑ a ∈ s, lcMultiDeriv γ (f a) u := by
  have hlist : ∀ (L : List (LCIdx k)) (v : LCIdx k → ℝ),
      listMultiDeriv L γ (fun w => ∑ a ∈ s, f a w) v = ∑ a ∈ s, listMultiDeriv L γ (f a) v := by
    intro L; induction L with
    | nil => intro v; simp [listMultiDeriv_nil]
    | cons κ tl ih =>
      intro v; rw [listMultiDeriv_cons]
      have hfn : listMultiDeriv tl γ (fun w => ∑ a ∈ s, f a w) = fun w => ∑ a ∈ s, listMultiDeriv tl γ (f a) w :=
        funext ih
      rw [hfn, osCoordDerivIter_finsetSum κ s isOpen_univ (γ κ) (Set.mem_univ v) fun a ha =>
        listMultiDeriv_contDiffOn isOpen_univ tl γ (hf a ha).contDiffOn]
      exact Finset.sum_congr rfl fun a _ => (congr_fun (listMultiDeriv_cons κ tl γ (f a)) v).symm
  exact hlist (lcIdxList k) u

private lemma dyadicShell1D_sum_range (t : ℝ) :
    ∀ N : ℕ, ∑ r ∈ Finset.range (N + 1), dyadicShell1D r t = dyadicCutoff (t / (2 : ℝ) ^ N)
  | 0 => by simp [dyadicShell1D]
  | N + 1 => by
    rw [Finset.sum_range_succ, dyadicShell1D_sum_range t N]
    simp only [dyadicShell1D]; ring

private lemma tsum_lcDiagDeriv_shellCut_exp {k d : ℕ} (z : LCIdx k → ℂ)
    {u : LCIdx k → ℝ} (hu : ∀ ι, 0 ≤ u ι) :
    (∑' r : ℕ, lcDiagDeriv d (fun v => ((shellCut r v : ℝ) : ℂ) *
        Complex.exp (-∑ ι : LCIdx k, z ι * (v ι : ℂ))) u) =
      (∏ ι : LCIdx k, (z ι) ^ d) * Complex.exp (-∑ ι : LCIdx k, z ι * (u ι : ℂ)) := by
  let N₀ : ℕ := Nat.ceil (∑ ι : LCIdx k, u ι) + 2
  have hsum_lt : ∑ ι : LCIdx k, u ι < (2 : ℝ) ^ N₀ := by
    have h1 : ∑ ι : LCIdx k, u ι ≤ (Nat.ceil (∑ ι : LCIdx k, u ι) : ℝ) := Nat.le_ceil _
    have h2 : (N₀ : ℝ) < (2 : ℝ) ^ N₀ := by exact_mod_cast Nat.lt_two_pow_self
    dsimp only [N₀] at h2 ⊢; push_cast at h2 ⊢; linarith
  let V : Set (LCIdx k → ℝ) := {v | (∀ ι : LCIdx k, -1 / 2 < v ι) ∧ (∑ ι : LCIdx k, v ι) < (2 : ℝ) ^ N₀}
  have hV_open : IsOpen V := by
    have heq : V = (⋂ ι : LCIdx k, {v : LCIdx k → ℝ | -1 / 2 < v ι}) ∩
        {v : LCIdx k → ℝ | (∑ ι : LCIdx k, v ι) < (2 : ℝ) ^ N₀} := by ext v; simp [V]
    rw [heq]
    exact (isOpen_iInter_of_finite fun ι : LCIdx k => isOpen_lt continuous_const (continuous_apply ι)).inter
      (isOpen_lt (continuous_finsetSum Finset.univ fun ι _ => continuous_apply ι) continuous_const)
  have huV : u ∈ V := ⟨fun ι => by linarith [hu ι], hsum_lt⟩
  have hzero_gt (r : ℕ) (hr : N₀ + 1 ≤ r) :
      lcDiagDeriv d (fun v => ((shellCut r v : ℝ) : ℂ) *
        Complex.exp (-∑ ι : LCIdx k, z ι * (v ι : ℂ))) u = 0 := by
    have hev : (fun v => ((shellCut r v : ℝ) : ℂ) * Complex.exp (-∑ ι : LCIdx k, z ι * (v ι : ℂ))) =ᶠ[𝓝 u]
        (0 : (LCIdx k → ℝ) → ℂ) := by
      filter_upwards [hV_open.mem_nhds huV] with v hv
      have hsh0 : dyadicShell1D r (∑ ι : LCIdx k, v ι) = 0 := by
        cases r with
        | zero => omega
        | succ r' =>
          have hpow : (2 : ℝ) ^ N₀ ≤ (2 : ℝ) ^ r' := pow_le_pow_right₀ (by norm_num) (by omega)
          have hle1 : (∑ ι : LCIdx k, v ι) / (2 : ℝ) ^ r' ≤ 1 :=
            (div_le_one (by positivity)).mpr (hv.2.le.trans hpow)
          have hle2 : (∑ ι : LCIdx k, v ι) / (2 : ℝ) ^ (r' + 1) ≤ 1 :=
            (div_le_one (by positivity)).mpr (hv.2.le.trans (hpow.trans (by rw [pow_succ]; linarith [pow_pos (by norm_num : (0 : ℝ) < 2) r'])))
          simp [dyadicShell1D, dyadicCutoff_eq_one hle1, dyadicCutoff_eq_one hle2]
      simp [shellCut, hsh0]
    rw [lcDiagDeriv, lcMultiDeriv_congr_of_eventuallyEq _ hev, lcMultiDeriv, listMultiDeriv_zero]; rfl
  rw [tsum_eq_sum (s := Finset.range (N₀ + 1)) fun r hr => hzero_gt r (by simp only [Finset.mem_range, not_lt] at hr; omega)]
  have hcd (r : ℕ) : ContDiff ℝ (⊤ : ℕ∞) (fun v : LCIdx k → ℝ =>
      ((shellCut r v : ℝ) : ℂ) * Complex.exp (-∑ ι : LCIdx k, z ι * (v ι : ℂ))) :=
    (Complex.ofRealCLM.contDiff.comp (shellCut_contDiff k r)).mul
      (Complex.contDiff_exp.comp (ContDiff.sum fun ι _ =>
        contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ ι))).neg)
  unfold lcDiagDeriv
  rw [← lcMultiDeriv_finsetSum (fun _ => d) (Finset.range (N₀ + 1)) (fun r _ => hcd r) u]
  have hev_sum : (fun v => ∑ r ∈ Finset.range (N₀ + 1), ((shellCut r v : ℝ) : ℂ) *
        Complex.exp (-∑ ι : LCIdx k, z ι * (v ι : ℂ))) =ᶠ[𝓝 u]
      fun v => Complex.exp (-∑ ι : LCIdx k, z ι * (v ι : ℂ)) := by
    filter_upwards [hV_open.mem_nhds huV] with v hv
    rw [← Finset.sum_mul, ← Complex.ofReal_sum]
    have hsum1 : ∑ r ∈ Finset.range (N₀ + 1), shellCut r v = 1 := by
      have hsc (r : ℕ) : shellCut r v = dyadicShell1D r (∑ ι : LCIdx k, v ι) :=
        shellCut_eq_dyadic_of_ge fun ι => by linarith [hv.1 ι]
      simp_rw [hsc]
      rw [dyadicShell1D_sum_range]
      exact dyadicCutoff_eq_one ((div_le_one (by positivity)).mpr hv.2.le)
    rw [hsum1, Complex.ofReal_one, one_mul]
  rw [lcMultiDeriv_congr_of_eventuallyEq _ hev_sum]
  exact lcDiagDeriv_exp d z u

/-! ### 2. Shell Kernel Convolution Exchange -/

private lemma lcDiagDeriv_regMultiplier_mul_shellKernel {k d r : ℕ} {ε : ℝ} (hε : 0 < ε)
    (z : LCIdx k → ℂ) (u : LCIdx k → ℝ) :
    ∫ x : Fin (k + 1) → ℝ × ℝ,
        (∏ i : Fin (k + 1), ((gevreyScaledBump ε hε).fn.toFun (x i) : ℂ)) *
          lcDiagDeriv d (shellKernel k r (fun ι => z ι + regShiftLC ε x ι)) u =
      lcDiagDeriv d (fun v => regMultiplier k ε hε v * shellKernel k r z v) u := by
  let Wx : (Fin (k + 1) → ℝ × ℝ) → ℂ := fun x =>
    ∏ i : Fin (k + 1), ((gevreyScaledBump ε hε).fn.toFun (x i) : ℂ)
  have hWx_c : Continuous Wx := continuous_finsetProd Finset.univ fun i _ =>
    Complex.continuous_ofReal.comp ((gevreyScaledBump ε hε).fn.continuous.comp (continuous_apply i))
  have hWx_s : HasCompactSupport Wx :=
    HasCompactSupport.of_support_subset_isCompact
      (isCompact_univ_pi fun _ => (gevreyScaledBump ε hε).fn.hasCompactSupport)
      fun x hx i _ => subset_tsupport _ fun h0 => hx (by
        change (∏ j : Fin (k + 1), ((gevreyScaledBump ε hε).fn.toFun (x j) : ℂ)) = 0
        exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0]))
  have hexp_cd (x : Fin (k + 1) → ℝ × ℝ) :
      ContDiff ℝ (⊤ : ℕ∞) (fun v : LCIdx k → ℝ => Complex.exp (-∑ ι : LCIdx k, regShiftLC ε x ι * (v ι : ℂ))) :=
    Complex.contDiff_exp.comp (ContDiff.sum fun ι _ =>
      contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ ι))).neg
  have hprod_eq (x : Fin (k + 1) → ℝ × ℝ) :
      shellKernel k r (fun ι => z ι + regShiftLC ε x ι) =
        fun v => Complex.exp (-∑ ι : LCIdx k, regShiftLC ε x ι * (v ι : ℂ)) * shellKernel k r z v := by
    funext v; unfold shellKernel
    rw [mul_left_comm, ← Complex.exp_add]; congr 2
    rw [← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun ι _ => by ring
  unfold lcDiagDeriv
  rw [lcMultiDeriv_mul (fun _ => d) isOpen_univ (Set.mem_univ u)
    (regMultiplier_contDiff k hε).contDiffOn (shellKernel_contDiff k r z).contDiffOn]
  have hterm (β : LCIdx k → ℕ) :
      (∏ ι : LCIdx k, (d.choose (β ι) : ℂ)) * lcMultiDeriv β (regMultiplier k ε hε) u *
        lcMultiDeriv (fun ι => d - β ι) (shellKernel k r z) u =
      ∫ x : Fin (k + 1) → ℝ × ℝ, Wx x *
        ((∏ ι : LCIdx k, (d.choose (β ι) : ℂ)) *
          lcMultiDeriv β (fun v => Complex.exp (-∑ ι : LCIdx k, regShiftLC ε x ι * (v ι : ℂ))) u *
          lcMultiDeriv (fun ι => d - β ι) (shellKernel k r z) u) := by
    rw [show regMultiplier k ε hε = fun v => ∫ x : Fin (k + 1) → ℝ × ℝ,
          Wx x * Complex.exp (-∑ ι : LCIdx k, regShiftLC ε x ι * (v ι : ℂ)) from rfl,
      lcMultiDeriv_integral_exp_compact ε hWx_c hWx_s β u, mul_right_comm, ← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only; rw [lcMultiDeriv_exp]; ring
  simp_rw [hterm]
  have hint_β (β : LCIdx k → ℕ) : Integrable (fun x : Fin (k + 1) → ℝ × ℝ => Wx x *
      ((∏ ι : LCIdx k, (d.choose (β ι) : ℂ)) *
        lcMultiDeriv β (fun v => Complex.exp (-∑ ι : LCIdx k, regShiftLC ε x ι * (v ι : ℂ))) u *
        lcMultiDeriv (fun ι => d - β ι) (shellKernel k r z) u)) volume := by
    have hrs (ι : LCIdx k) : Continuous (fun x : Fin (k + 1) → ℝ × ℝ => regShiftLC ε x ι) := by
      rcases ι with ⟨j, b⟩
      cases b <;> unfold regShiftLC tubeToLC <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
    have heq : (fun x : Fin (k + 1) → ℝ × ℝ => Wx x *
        ((∏ ι : LCIdx k, (d.choose (β ι) : ℂ)) *
          lcMultiDeriv β (fun v => Complex.exp (-∑ ι : LCIdx k, regShiftLC ε x ι * (v ι : ℂ))) u *
          lcMultiDeriv (fun ι => d - β ι) (shellKernel k r z) u)) =
        fun x => Wx x * ((∏ ι : LCIdx k, (d.choose (β ι) : ℂ)) *
          ((∏ ι : LCIdx k, (-regShiftLC ε x ι) ^ (β ι)) *
            Complex.exp (-∑ ι : LCIdx k, regShiftLC ε x ι * (u ι : ℂ))) *
          lcMultiDeriv (fun ι => d - β ι) (shellKernel k r z) u) := funext fun x => by rw [lcMultiDeriv_exp]
    rw [heq]
    have hcont : Continuous (fun x : Fin (k + 1) → ℝ × ℝ => Wx x * ((∏ ι : LCIdx k, (d.choose (β ι) : ℂ)) *
        ((∏ ι : LCIdx k, (-regShiftLC ε x ι) ^ (β ι)) *
          Complex.exp (-∑ ι : LCIdx k, regShiftLC ε x ι * (u ι : ℂ))) *
        lcMultiDeriv (fun ι => d - β ι) (shellKernel k r z) u)) :=
      hWx_c.mul (((continuous_const.mul ((continuous_finsetProd Finset.univ fun ι _ => (hrs ι).neg.pow _).mul
        (Complex.continuous_exp.comp (continuous_finsetSum Finset.univ fun ι _ => (hrs ι).mul continuous_const).neg))).mul
        continuous_const))
    exact hcont.integrable_of_hasCompactSupport hWx_s.mul_right
  rw [← integral_finsetSum _ fun β _ => hint_β β]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only
  rw [hprod_eq x, lcMultiDeriv_mul (fun _ => d) isOpen_univ (Set.mem_univ u)
    (hexp_cd x).contDiffOn (shellKernel_contDiff k r z).contDiffOn, Finset.mul_sum]

/-! ### 3. Main Convolution Recovery Theorem `uncondTube_conv_eq_regTube` -/

section ConvRecovery

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

private lemma uncondTubeTerm_conv_eq (k r : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (ζ : Fin k → ℂ × ℂ) :
    ∫ x : Fin (k + 1) → ℝ × ℝ,
        (∏ i : Fin (k + 1), ((gevreyScaledBump ε hε).fn.toFun (x i) : ℂ)) *
          uncondTubeTerm hm hlam k r (regTubeShift ε x ζ) =
      (4 : ℂ) ^ (k * (regTubeBoundP hm hlam k + 2)) *
        ∫ u : LCIdx k → ℝ, regTubeInvLaplace hm hlam k hε u *
          lcDiagDeriv (regTubeBoundP hm hlam k + 2)
            (fun v => ((shellCut r v : ℝ) : ℂ) * Complex.exp (-∑ ι : LCIdx k, tubeToLC ζ ι * (v ι : ℂ))) u := by
  let d := regTubeBoundP hm hlam k + 2
  let Wx : (Fin (k + 1) → ℝ × ℝ) → ℂ := fun x =>
    ∏ i : Fin (k + 1), ((gevreyScaledBump ε hε).fn.toFun (x i) : ℂ)
  let F_r := regTubeInvLaplace hm hlam k (shellEps_pos k r)
  let G (x : Fin (k + 1) → ℝ × ℝ) (u : LCIdx k → ℝ) : ℂ :=
    Wx x * F_r u * lcDiagDeriv d (shellKernel k r (fun ι => tubeToLC ζ ι + regShiftLC ε x ι)) u
  have hG_int : Integrable (Function.uncurry G) (volume.prod volume) := by
    have hrs (ι : LCIdx k) : Continuous (fun x : Fin (k + 1) → ℝ × ℝ => regShiftLC ε x ι) := by
      rcases ι with ⟨j, b⟩
      cases b <;> unfold regShiftLC tubeToLC <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> fun_prop
    have hWx_c : Continuous Wx := continuous_finsetProd Finset.univ fun i _ =>
      Complex.continuous_ofReal.comp ((gevreyScaledBump ε hε).fn.continuous.comp (continuous_apply i))
    have hF_c : Continuous F_r := regTubeInvLaplace_continuous hm hlam k (shellEps_pos k r) (shellEps_le_one k r)
    have hK_c : Continuous (fun p : (Fin (k + 1) → ℝ × ℝ) × (LCIdx k → ℝ) =>
        lcDiagDeriv d (shellKernel k r (fun ι => tubeToLC ζ ι + regShiftLC ε p.1 ι)) p.2) := by
      have heq : (fun p : (Fin (k + 1) → ℝ × ℝ) × (LCIdx k → ℝ) =>
          lcDiagDeriv d (shellKernel k r (fun ι => tubeToLC ζ ι + regShiftLC ε p.1 ι)) p.2) =
          fun p => (∑ β ∈ Fintype.piFinset (fun _ : LCIdx k => Finset.range (d + 1)),
            (∏ ι : LCIdx k, (d.choose (β ι) : ℂ)) * lcMultiDeriv β (shellWeight k r) p.2 *
              (∏ ι : LCIdx k, (-(tubeToLC ζ ι + regShiftLC ε p.1 ι)) ^ (d - β ι))) *
            Complex.exp (-∑ ι : LCIdx k, (tubeToLC ζ ι + regShiftLC ε p.1 ι) * (p.2 ι : ℂ)) :=
        funext fun p => lcDiagDeriv_shellKernel_eq k d r _ p.2
      rw [heq]
      refine (continuous_finsetSum _ fun β _ => ?_).mul
        (Complex.continuous_exp.comp (continuous_finsetSum Finset.univ fun ι _ =>
          (continuous_const.add ((hrs ι).comp continuous_fst)).mul
            (Complex.continuous_ofReal.comp ((continuous_apply ι).comp continuous_snd))).neg)
      have hsw_c : Continuous (lcMultiDeriv β (shellWeight k r)) :=
        continuousOn_univ.mp (lcMultiDeriv_contDiffOn β isOpen_univ (shellWeight_contDiff k r).contDiffOn).continuousOn
      exact (continuous_const.mul (hsw_c.comp continuous_snd)).mul
        (continuous_finsetProd Finset.univ fun ι _ => (continuous_const.add ((hrs ι).comp continuous_fst)).neg.pow _)
    have hG_c : Continuous (Function.uncurry G) :=
      ((hWx_c.comp continuous_fst).mul (hF_c.comp continuous_snd)).mul hK_c
    have hK_x : IsCompact (Set.univ.pi fun _ : Fin (k + 1) => tsupport (gevreyScaledBump ε hε).fn.toFun) :=
      isCompact_univ_pi fun _ => (gevreyScaledBump ε hε).fn.hasCompactSupport
    have hG_cs : HasCompactSupport (Function.uncurry G) :=
      HasCompactSupport.of_support_subset_isCompact (hK_x.prod (shellCut_hasCompactSupport k r)) fun p hp => by
        refine ⟨fun i _ => subset_tsupport _ fun h0 => hp ?_, ?_⟩
        · change Wx p.1 * F_r p.2 * _ = 0
          dsimp only [Wx]
          rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0]), zero_mul, zero_mul]
        · by_contra hnot
          exact hp (by
            change Wx p.1 * F_r p.2 * _ = 0
            rw [lcDiagDeriv_shellKernel_eq_zero_of_notMem_tsupport k d r _ hnot, mul_zero])
    exact hG_c.integrable_of_hasCompactSupport hG_cs
  have hstep1 : ∫ x : Fin (k + 1) → ℝ × ℝ, Wx x * uncondTubeTerm hm hlam k r (regTubeShift ε x ζ) =
      (4 : ℂ) ^ (k * d) * ∫ x : Fin (k + 1) → ℝ × ℝ, ∫ u : LCIdx k → ℝ, G x u := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [uncondTubeTerm]
    rw [mul_left_comm]; congr 1; rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    have hsh : tubeToLC (regTubeShift ε x ζ) = fun ι => tubeToLC ζ ι + regShiftLC ε x ι :=
      funext (tubeToLC_regTubeShift ε x ζ)
    dsimp only [G]; rw [hsh]; ring
  rw [hstep1, integral_integral_swap hG_int]
  have hstep2 : ∫ u : LCIdx k → ℝ, ∫ x : Fin (k + 1) → ℝ × ℝ, G x u =
      ∫ u : LCIdx k → ℝ, F_r u * lcDiagDeriv d (fun v => regMultiplier k ε hε v * shellKernel k r (tubeToLC ζ) v) u := by
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    rw [← lcDiagDeriv_regMultiplier_mul_shellKernel hε (tubeToLC ζ) u, ← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => by dsimp only [G, Wx]; ring)
  rw [hstep2, regTubeInvLaplace_consistency hm hlam k (shellEps_pos k r) (shellEps_le_one k r) hε hε1
    (shellKernel_contDiff k r (tubeToLC ζ)) (shellKernel_hasCompactSupport k r (tubeToLC ζ))]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  dsimp only; congr 2; funext v
  unfold shellKernel
  rw [mul_comm (regMultiplier k (shellEps k r) (shellEps_pos k r) v), mul_right_comm,
    shellWeight_mul_regMultiplier k r v]

/-- **Exact Mollifier Convolution Recovery Theorem:** for ALL `ε ∈ (0, 1]` and ALL `ζ ∈ ForwardTube2D k`,
convolving `uncondTube hm hlam k` with `gevreyScaledBump ε hε` recovers `regTube hm hlam k ε hε ζ`. -/
theorem uncondTube_conv_eq_regTube (k : ℕ) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    {ζ : Fin k → ℂ × ℂ} (hζ : ζ ∈ ForwardTube2D k) :
    ∫ x : Fin (k + 1) → ℝ × ℝ,
        (∏ i : Fin (k + 1), ((gevreyScaledBump ε hε).fn.toFun (x i) : ℂ)) *
          uncondTube hm hlam k (regTubeShift ε x ζ) =
      regTube hm hlam k ε hε ζ := by
  let d := regTubeBoundP hm hlam k + 2
  let M_p := regTubeBoundP hm hlam k + regTubeBoundQ hm hlam k
  let Wx : (Fin (k + 1) → ℝ × ℝ) → ℂ := fun x =>
    ∏ i : Fin (k + 1), ((gevreyScaledBump ε hε).fn.toFun (x i) : ℂ)
  have hz := tubeToLC_mem_rightPolytube hζ
  -- Step 1: Uniform summable bound over `x ∈ supp(Wx)` to swap `∫ x` and `∑' r`
  have hRz_σ_ex : ∃ (Rz σ₀ : ℝ), 0 ≤ Rz ∧ 0 < σ₀ ∧
      ∀ x : Fin (k + 1) → ℝ × ℝ, (∀ i, (gevreyScaledBump ε hε).fn.toFun (x i) ≠ 0) →
        ∀ ι : LCIdx k, ‖tubeToLC (regTubeShift ε x ζ) ι‖ ≤ Rz ∧ σ₀ ≤ (tubeToLC (regTubeShift ε x ζ) ι).re := by
    by_cases hk : k = 0
    · subst hk; exact ⟨0, 1, le_rfl, zero_lt_one, fun _ _ ι => Fin.elim0 ι.1⟩
    · have hne : (Finset.univ : Finset (LCIdx k)).Nonempty := ⟨(⟨0, Nat.pos_of_ne_zero hk⟩, false), Finset.mem_univ _⟩
      let Rz : ℝ := Finset.univ.sup' hne (fun ι => ‖tubeToLC ζ ι‖) + 2
      let σ₀ : ℝ := Finset.univ.inf' hne fun ι => (tubeToLC ζ ι).re
      have hRz_nn : 0 ≤ Rz := by
        dsimp only [Rz]
        have hle := Finset.le_sup' (f := fun κ => ‖tubeToLC ζ κ‖) (Finset.mem_univ (⟨0, Nat.pos_of_ne_zero hk⟩, false))
        linarith [norm_nonneg (tubeToLC ζ (⟨0, Nat.pos_of_ne_zero hk⟩, false))]
      refine ⟨Rz, σ₀, hRz_nn, (Finset.lt_inf'_iff hne).mpr fun ι _ => hz ι, fun x hx ι => ?_⟩
      rw [tubeToLC_regTubeShift]
      have hsh := regShiftLC_bounds hε (fun i => gevreyScaledBump_abs_le_half hε (hx i)) ι
      refine ⟨?_, ?_⟩
      · calc ‖tubeToLC ζ ι + regShiftLC ε x ι‖ ≤ ‖tubeToLC ζ ι‖ + ‖regShiftLC ε x ι‖ := norm_add_le _ _
          _ ≤ Finset.univ.sup' hne (fun κ => ‖tubeToLC ζ κ‖) + 2 :=
              add_le_add (Finset.le_sup' (f := fun κ => ‖tubeToLC ζ κ‖) (Finset.mem_univ ι)) (by linarith [hsh.2.2.2])
      · rw [Complex.add_re]
        linarith [Finset.inf'_le (f := fun κ => (tubeToLC ζ κ).re) (Finset.mem_univ ι), hsh.1]
  obtain ⟨Rz, σ₀, hRz, hσ₀, hshift_bd⟩ := hRz_σ_ex
  obtain ⟨M, hM_sum, hM_nn, hM_bd⟩ := uncondTubeTerm_uniform_summable_bound hm hlam k hRz hσ₀
  have hWx_int : Integrable (fun x : Fin (k + 1) → ℝ × ℝ => ‖Wx x‖) volume :=
    (Integrable.fintype_prod fun _ : Fin (k + 1) =>
      (gevreyScaledBump ε hε).fn.continuous.abs.integrable_of_hasCompactSupport
        ((gevreyScaledBump ε hε).fn.hasCompactSupport.comp_left abs_zero)).congr (ae_of_all _ fun x => by
          dsimp only [Wx]; rw [norm_prod]; exact Finset.prod_congr rfl fun i _ => by rw [Complex.norm_real, Real.norm_eq_abs])
  have hterm_int_x (r : ℕ) : Integrable (fun x : Fin (k + 1) → ℝ × ℝ => Wx x * uncondTubeTerm hm hlam k r (regTubeShift ε x ζ)) volume := by
    have hWx_c : Continuous Wx := continuous_finsetProd Finset.univ fun i _ =>
      Complex.continuous_ofReal.comp ((gevreyScaledBump ε hε).fn.continuous.comp (continuous_apply i))
    have hWx_s : HasCompactSupport Wx :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_univ_pi fun _ => (gevreyScaledBump ε hε).fn.hasCompactSupport)
        fun x hx i _ => subset_tsupport _ fun h0 => hx (by
          change (∏ j : Fin (k + 1), ((gevreyScaledBump ε hε).fn.toFun (x j) : ℂ)) = 0
          exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [h0]))
    exact (hWx_c.mul ((uncondTubeTerm_differentiable hm hlam k r).continuous.comp
      ((regTubeShift_continuous ε).comp (continuous_id.prodMk continuous_const)))).integrable_of_hasCompactSupport
      hWx_s.mul_right
  have hterm_norm_x (r : ℕ) : (∫ x : Fin (k + 1) → ℝ × ℝ, ‖Wx x * uncondTubeTerm hm hlam k r (regTubeShift ε x ζ)‖) ≤
      M r * ∫ x : Fin (k + 1) → ℝ × ℝ, ‖Wx x‖ := by
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (hWx_int.const_mul (M r)) (ae_of_all _ fun x => ?_)
    dsimp only
    by_cases hx : ∀ i : Fin (k + 1), (gevreyScaledBump ε hε).fn.toFun (x i) ≠ 0
    · rw [norm_mul, mul_comm (M r)]; exact mul_le_mul_of_nonneg_left (hM_bd r _ (hshift_bd x hx)) (norm_nonneg _)
    · push Not at hx; rcases hx with ⟨i, hi⟩
      have h0 : Wx x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      simp [h0]
  have hswap1 : (∫ x : Fin (k + 1) → ℝ × ℝ, Wx x * uncondTube hm hlam k (regTubeShift ε x ζ)) =
      ∑' r : ℕ, ∫ x : Fin (k + 1) → ℝ × ℝ, Wx x * uncondTubeTerm hm hlam k r (regTubeShift ε x ζ) := by
    have hhs := hasSum_integral_of_summable_integral_norm hterm_int_x
      (Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _) hterm_norm_x
        (hM_sum.mul_right _))
    rw [hhs.tsum_eq]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [uncondTube]
    by_cases hx : ∀ i : Fin (k + 1), (gevreyScaledBump ε hε).fn.toFun (x i) ≠ 0
    · exact (tsum_mul_left (a := Wx x)).symm
    · push Not at hx; rcases hx with ⟨i, hi⟩
      have h0 : Wx x = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
      simp [h0]
  rw [hswap1]
  have hconv_r (r : ℕ) := uncondTubeTerm_conv_eq hm hlam k r hε hε1 ζ
  simp_rw [show ∀ r, (∫ x : Fin (k + 1) → ℝ × ℝ, Wx x * uncondTubeTerm hm hlam k r (regTubeShift ε x ζ)) = _ from hconv_r]
  -- Step 2: Swap `∑' r` inside `∫ u` using the `≤ 3` overlap bound + `lcMultiDeriv_shellCut_bdd`
  let K_r (r : ℕ) (u : LCIdx k → ℝ) : ℂ :=
    lcDiagDeriv d (fun v => ((shellCut r v : ℝ) : ℂ) * Complex.exp (-∑ ι : LCIdx k, tubeToLC ζ ι * (v ι : ℂ))) u
  let S := Fintype.piFinset (fun _ : LCIdx k => Finset.range (d + 1))
  have hsc_ex (β : LCIdx k → ℕ) := lcMultiDeriv_shellCut_bdd k β
  let B_sc : ℝ := ∑ β ∈ S, (∏ ι : LCIdx k, (d.choose (β ι) : ℝ)) * (hsc_ex β).choose
  have hBsc_nn : 0 ≤ B_sc := Finset.sum_nonneg fun β _ =>
    mul_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (hsc_ex β).choose_spec.1
  have hKr_bd (r : ℕ) (u : LCIdx k → ℝ) (hu : ∀ ι, 0 ≤ u ι) :
      ‖K_r r u‖ ≤ B_sc * (∏ ι : LCIdx k, (1 + ‖tubeToLC ζ ι‖) ^ d) * Real.exp (-∑ ι : LCIdx k, (tubeToLC ζ ι).re * u ι) := by
    have hexp_cd : ContDiff ℝ (⊤ : ℕ∞) (fun v : LCIdx k → ℝ => Complex.exp (-∑ ι : LCIdx k, tubeToLC ζ ι * (v ι : ℂ))) :=
      Complex.contDiff_exp.comp (ContDiff.sum fun ι _ =>
        contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ ι))).neg
    have hsc_cd : ContDiff ℝ (⊤ : ℕ∞) (fun v : LCIdx k → ℝ => ((shellCut r v : ℝ) : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp (shellCut_contDiff k r)
    dsimp only [K_r, lcDiagDeriv]
    rw [lcMultiDeriv_mul (fun _ => d) isOpen_univ (Set.mem_univ u) hsc_cd.contDiffOn hexp_cd.contDiffOn]
    have hre : (-∑ ι : LCIdx k, tubeToLC ζ ι * (u ι : ℂ)).re = -∑ ι : LCIdx k, (tubeToLC ζ ι).re * u ι := by
      rw [Complex.neg_re, Complex.re_sum]; congr 1; exact Finset.sum_congr rfl fun ι _ => by simp
    have hrew : (∑ β ∈ S, (∏ ι : LCIdx k, (d.choose (β ι) : ℂ)) *
          lcMultiDeriv β (fun v => ((shellCut r v : ℝ) : ℂ)) u *
          lcMultiDeriv (fun ι => d - β ι) (fun v => Complex.exp (-∑ ι : LCIdx k, tubeToLC ζ ι * (v ι : ℂ))) u) =
        (∑ β ∈ S, (∏ ι : LCIdx k, (d.choose (β ι) : ℂ)) *
          lcMultiDeriv β (fun v => ((shellCut r v : ℝ) : ℂ)) u *
          (∏ ι : LCIdx k, (-tubeToLC ζ ι) ^ (d - β ι))) *
          Complex.exp (-∑ ι : LCIdx k, tubeToLC ζ ι * (u ι : ℂ)) := by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun β _ => by rw [lcMultiDeriv_exp]; ring
    rw [hrew, norm_mul, Complex.norm_exp, hre]
    refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
    rw [Finset.sum_mul]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ => ?_)
    rw [norm_mul, norm_mul, norm_prod, norm_prod]
    have hch : (∏ ι : LCIdx k, ‖(d.choose (β ι) : ℂ)‖) = ∏ ι : LCIdx k, (d.choose (β ι) : ℝ) :=
      Finset.prod_congr rfl fun ι _ => Complex.norm_natCast _
    have hz_le : (∏ ι : LCIdx k, ‖(-tubeToLC ζ ι) ^ (d - β ι)‖) ≤ ∏ ι : LCIdx k, (1 + ‖tubeToLC ζ ι‖) ^ d :=
      Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun ι _ => by
        rw [norm_pow, norm_neg]
        exact (pow_le_pow_left₀ (norm_nonneg _) (by linarith) _).trans
          (pow_le_pow_right₀ (by linarith [norm_nonneg (tubeToLC ζ ι)]) (Nat.sub_le d (β ι)))
    rw [hch]
    exact mul_le_mul (mul_le_mul_of_nonneg_left ((hsc_ex β).choose_spec.2 r u hu)
      (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _)) hz_le (Finset.prod_nonneg fun _ _ => norm_nonneg _)
      (mul_nonneg (Finset.prod_nonneg fun _ _ => Nat.cast_nonneg _) (hsc_ex β).choose_spec.1)
  have hKr_zero (r : ℕ) {u : LCIdx k → ℝ} (hu : u ∉ tsupport (shellCut (k := k) r)) : K_r r u = 0 := by
    have hopen : IsOpen (tsupport (shellCut (k := k) r))ᶜ := (isClosed_tsupport _).isOpen_compl
    have hev : (fun v => ((shellCut r v : ℝ) : ℂ) * Complex.exp (-∑ ι : LCIdx k, tubeToLC ζ ι * (v ι : ℂ))) =ᶠ[𝓝 u]
        (0 : (LCIdx k → ℝ) → ℂ) := by
      filter_upwards [hopen.mem_nhds hu] with v hv
      simp [image_eq_zero_of_notMem_tsupport hv]
    dsimp only [K_r, lcDiagDeriv]
    rw [lcMultiDeriv_congr_of_eventuallyEq _ hev, lcMultiDeriv, listMultiDeriv_zero]; rfl
  let C_Fε : ℝ := regTubeBoundC hm hlam k * (Real.exp 1 * (2 : ℝ) ^ M_p) ^ (2 * k) * ε⁻¹ ^ regTubeBoundN hm hlam k
  have hCFε_nn : 0 ≤ C_Fε := mul_nonneg (mul_nonneg (le_trans zero_le_one (regTubeBoundC_ge_one hm hlam k)) (by positivity))
    (pow_nonneg (inv_nonneg.mpr hε.le) _)
  let G_u (u : LCIdx k → ℝ) : ℝ :=
    C_Fε * B_sc * (∏ ι : LCIdx k, (1 + ‖tubeToLC ζ ι‖) ^ d) *
      ∏ ι : LCIdx k, if 0 ≤ u ι then (1 + u ι) ^ (M_p + 1) * Real.exp (-(tubeToLC ζ ι).re * u ι) else 0
  have hG_int : Integrable G_u volume :=
    (Integrable.fintype_prod fun ι : LCIdx k => (integrable_orthant_poly_exp_sigma (M_p + 1) (hz ι)).1).const_mul _
  have hterm_u_bd (r : ℕ) (u : LCIdx k → ℝ) :
      ‖regTubeInvLaplace hm hlam k hε u * K_r r u‖ ≤ if u ∈ tsupport (shellCut (k := k) r) then G_u u else 0 := by
    by_cases hts : u ∈ tsupport (shellCut (k := k) r)
    · rw [if_pos hts]
      by_cases hu : ∀ ι, 0 ≤ u ι
      · rw [norm_mul]
        have hF := regTubeInvLaplace_poly_bound hm hlam k hε hε1 hu
        have hK := hKr_bd r u hu
        have hG_eq : G_u u = C_Fε * B_sc * (∏ ι : LCIdx k, (1 + ‖tubeToLC ζ ι‖) ^ d) *
            ((∏ ι : LCIdx k, (1 + u ι) ^ (M_p + 1)) * Real.exp (-∑ ι : LCIdx k, (tubeToLC ζ ι).re * u ι)) := by
          dsimp only [G_u]; congr 1
          rw [Finset.prod_congr rfl fun ι _ => if_pos (hu ι), Finset.prod_mul_distrib, ← Real.exp_sum, ← Finset.sum_neg_distrib]
          congr 2; exact Finset.sum_congr rfl fun ι _ => by ring
        rw [hG_eq]
        have hmul := mul_le_mul hF hK (norm_nonneg _) (mul_nonneg hCFε_nn
          (Finset.prod_nonneg fun ι _ => pow_nonneg (by linarith [hu ι]) _))
        exact hmul.trans_eq (by dsimp only [C_Fε]; ring)
      · push Not at hu; rcases hu with ⟨ι₀, hι₀⟩
        rw [regTubeInvLaplace_eq_zero_of_neg hm hlam k hε hε1 hι₀, zero_mul, norm_zero]
        exact mul_nonneg (mul_nonneg (mul_nonneg hCFε_nn hBsc_nn) (Finset.prod_nonneg fun _ _ => by positivity))
          (Finset.prod_nonneg fun ι _ => by split_ifs <;> positivity)
    · rw [if_neg hts, hKr_zero r hts, mul_zero, norm_zero]
  have hterm_u_int (r : ℕ) : Integrable (fun u : LCIdx k → ℝ => regTubeInvLaplace hm hlam k hε u * K_r r u) volume := by
    have hKr_c : Continuous (K_r r) :=
      continuousOn_univ.mp (lcMultiDeriv_contDiffOn (fun _ => d) isOpen_univ
        ((Complex.ofRealCLM.contDiff.comp (shellCut_contDiff k r)).mul
          (Complex.contDiff_exp.comp (ContDiff.sum fun ι _ =>
            contDiff_const.mul (Complex.ofRealCLM.contDiff.comp (contDiff_apply ℝ ℝ ι))).neg)).contDiffOn).continuousOn
    refine hG_int.mono' ((regTubeInvLaplace_continuous hm hlam k hε hε1).mul hKr_c).aestronglyMeasurable
      (ae_of_all _ fun u => (hterm_u_bd r u).trans (by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (mul_nonneg (mul_nonneg hCFε_nn hBsc_nn) (Finset.prod_nonneg fun _ _ => by positivity))
            (Finset.prod_nonneg fun ι _ => by split_ifs <;> positivity)))
  have hsum_norm_u : Summable (fun r : ℕ => ∫ u : LCIdx k → ℝ, ‖regTubeInvLaplace hm hlam k hε u * K_r r u‖) := by
    refine summable_of_sum_le (c := 3 * ∫ u : LCIdx k → ℝ, G_u u)
      (fun _ => integral_nonneg fun _ => norm_nonneg _) fun S' => ?_
    rw [← integral_finsetSum S' fun r _ => (hterm_u_int r).norm]
    calc (∫ u : LCIdx k → ℝ, ∑ r ∈ S', ‖regTubeInvLaplace hm hlam k hε u * K_r r u‖)
        ≤ ∫ u : LCIdx k → ℝ, 3 * G_u u := by
          refine integral_mono (integrable_finsetSum S' fun r _ => (hterm_u_int r).norm) (hG_int.const_mul 3) fun u => ?_
          let S_u := S'.filter fun r => u ∈ tsupport (shellCut (k := k) r)
          have hcard : S_u.card ≤ 3 := shell_tsupport_overlap_card_le S_u fun r hr => (Finset.mem_filter.mp hr).2
          calc (∑ r ∈ S', ‖regTubeInvLaplace hm hlam k hε u * K_r r u‖)
              ≤ ∑ r ∈ S', if u ∈ tsupport (shellCut (k := k) r) then G_u u else 0 :=
                Finset.sum_le_sum fun r _ => hterm_u_bd r u
            _ = ∑ _r ∈ S_u, G_u u := by
                rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
            _ = (S_u.card : ℝ) * G_u u := by rw [Finset.sum_const, nsmul_eq_mul]
            _ ≤ 3 * G_u u := mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
                (mul_nonneg (mul_nonneg (mul_nonneg hCFε_nn hBsc_nn) (Finset.prod_nonneg fun _ _ => by positivity))
                  (Finset.prod_nonneg fun ι _ => by split_ifs <;> positivity))
      _ = 3 * ∫ u : LCIdx k → ℝ, G_u u := integral_const_mul _ _
  have hswap2 := hasSum_integral_of_summable_integral_norm hterm_u_int hsum_norm_u
  rw [tsum_mul_left, hswap2.tsum_eq]
  have hpt : (∫ u : LCIdx k → ℝ, ∑' r : ℕ, regTubeInvLaplace hm hlam k hε u * K_r r u) =
      (∏ ι : LCIdx k, (tubeToLC ζ ι) ^ d) *
        ∫ u : LCIdx k → ℝ, regTubeInvLaplace hm hlam k hε u * Complex.exp (-∑ ι : LCIdx k, tubeToLC ζ ι * (u ι : ℂ)) := by
    rw [← integral_const_mul]
    refine integral_congr_ae (ae_of_all _ fun u => ?_)
    dsimp only
    by_cases hu : ∀ ι, 0 ≤ u ι
    · rw [tsum_mul_left, tsum_lcDiagDeriv_shellCut_exp (tubeToLC ζ) hu]; ring
    · push Not at hu; rcases hu with ⟨ι₀, hι₀⟩
      have h0 := regTubeInvLaplace_eq_zero_of_neg hm hlam k hε hε1 hι₀
      simp [h0]
  rw [hpt, regTubeInvLaplace_laplace_eq hm hlam k hε hε1 hz, lcToTube_tubeToLC, ← mul_assoc]
  have htube_eq : (4 : ℂ) ^ (k * d) * ∏ ι : LCIdx k, (tubeToLC ζ ι) ^ d = tubeDerivPoly d ζ := by
    rw [← lcToTube_tubeToLC ζ, tubeDerivPoly_lcToTube, lcToTube_tubeToLC]
  have htube_ne : tubeDerivPoly d ζ ≠ 0 := by
    rw [← htube_eq]
    refine mul_ne_zero (pow_ne_zero _ (by norm_num)) (Finset.prod_ne_zero_iff.mpr fun ι _ => ?_)
    exact pow_ne_zero _ fun h0 => by have := congr_arg Complex.re h0; simp at this; linarith [hz ι]
  rw [htube_eq, mul_div_cancel₀ _ htube_ne]

end ConvRecovery

end

end SymmetryPhysics.QFT2D.Phi42D
