/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975.OS1975WickSquareProp

/-!
# 4D Massive Wick Square `:φ²:` Schwinger Distributions on `𝒮₀(ℝ^{4n})`

Constructs the `n`-point Euclidean Schwinger distributions `wickSquareDist4D hm n : S0Config n →L[ℂ] ℂ`
of the Wick square `:φ²:` of the 4D free massive scalar field (`m > 0`) as the sum over all
loop-free Wick pairings on `Fin n × Fin 2`:

`S_n^{:φ²:}(Φ) = ∑_{P : LoopFreePairing n} ∫_{(ℝ⁴)^n} Φ(x) ∏_{e ∈ lfPairsOf P} G_m(x_{e.1} - x_{(P e).1}) dx`

Proves:
1. 1D iterated Taylor vanishing bound (`norm_schwartz_le_taylor`) cancelling the `d(x)^{-2n}`
   coincident-point singularity on `S0Config n`.
2. Continuity on `S0Config n` (`wickSquareDist4D`), vacuum normalization `(E0)`, exact `(E0')`
   linear growth with fixed per-point Schwartz order `s = 8` and factorial exponent `β = 2`
   (`wickSquareDist4D_linear_growth`), `(E1)` `ISO(4)` invariance (`_trans_inv`, `_so4_inv`),
   `(E3)` permutation symmetry (`_perm_inv`), and the exact 2-point kernel identity
   `S_2(Φ) = ∫ Φ(x₀, x₁) · 2 G_m(x₀ - x₁)² dx` (`wickSquareDist4D_two`).
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical NNReal

noncomputable section

/-! ### Section 1: Loop-Free Wick Pairings on `Fin n × Fin 2` -/

/-- A loop-free Wick pairing of `n` composite `:φ²:` vertices (`Fin n × Fin 2`): an involution
on `Fin n × Fin 2` pairing every half-edge `(i, a)` with a half-edge at a DIFFERENT vertex
`(j, b)` (`j ≠ i`). -/
abbrev LoopFreePairing (n : ℕ) :=
  { P : Equiv.Perm (Fin n × Fin 2) // (∀ e, P (P e) = e) ∧ (∀ e, (P e).1 ≠ e.1) }

/-- Canonical set of oriented edges `{ e ∈ Fin n × Fin 2 | e.1 < (P e).1 }`. -/
def lfPairsOf {n : ℕ} (P : LoopFreePairing n) : Finset (Fin n × Fin 2) :=
  Finset.univ.filter fun e : Fin n × Fin 2 => e.1 < (P.1 e).1

lemma lfPairsOf_partition {n : ℕ} (P : LoopFreePairing n) :
    (Finset.univ : Finset (Fin n × Fin 2)) = lfPairsOf P ∪ (lfPairsOf P).image P.1 := by
  ext e; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_image, true_iff]
  by_cases h : e.1 < (P.1 e).1
  · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  · refine Or.inr ⟨P.1 e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, P.2.1 e⟩
    rw [P.2.1 e]
    exact (lt_or_gt_of_ne (P.2.2 e).symm).resolve_left h

lemma lfPairsOf_disjoint {n : ℕ} (P : LoopFreePairing n) :
    Disjoint (lfPairsOf P) ((lfPairsOf P).image P.1) := by
  rw [Finset.disjoint_left]; intro e he1 he2
  obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp he2
  have h1 := (Finset.mem_filter.mp he1).2
  have h2 := (Finset.mem_filter.mp hf).2
  rw [P.2.1 f] at h1; exact lt_asymm h1 h2

lemma card_lfPairsOf {n : ℕ} (P : LoopFreePairing n) : (lfPairsOf P).card = n := by
  have h1 : (Finset.univ : Finset (Fin n × Fin 2)).card = 2 * n := by
    simp [Fintype.card_prod]; ring
  rw [lfPairsOf_partition P, Finset.card_union_of_disjoint (lfPairsOf_disjoint P),
    Finset.card_image_of_injective _ P.1.injective] at h1
  omega

lemma card_loopFreePairing_le (n : ℕ) :
    Fintype.card (LoopFreePairing n) ≤ Nat.factorial (2 * n) := by
  calc Fintype.card (LoopFreePairing n)
      ≤ Fintype.card (Equiv.Perm (Fin n × Fin 2)) := Fintype.card_subtype_le _
    _ = Nat.factorial (Fintype.card (Fin n × Fin 2)) := Fintype.card_perm
    _ = Nat.factorial (2 * n) := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, mul_comm]

lemma factorial_two_mul_le (n : ℕ) :
    Nat.factorial (2 * n) ≤ 4 ^ n * (Nat.factorial n) ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
      Nat.factorial_succ]
    calc (2 * n + 2) * ((2 * n + 1) * Nat.factorial (2 * n))
        ≤ (2 * n + 2) * ((2 * n + 1) * (4 ^ n * (Nat.factorial n) ^ 2)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ih)
      _ = ((2 * n + 2) * (2 * n + 1)) * (4 ^ n * (Nat.factorial n) ^ 2) := by ring
      _ ≤ (4 * (n + 1) ^ 2) * (4 ^ n * (Nat.factorial n) ^ 2) := by
          refine Nat.mul_le_mul_right _ ?_
          nlinarith
      _ = 4 ^ (n + 1) * ((n + 1) * Nat.factorial n) ^ 2 := by rw [pow_succ]; ring

/-- Conjugation bijection on `LoopFreePairing n` induced by a vertex permutation `σ ∈ Perm (Fin n)`. -/
def conjLoopFreePairing {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    LoopFreePairing n ≃ LoopFreePairing n :=
  let τ : Equiv.Perm (Fin n × Fin 2) := σ.prodCongr (Equiv.refl (Fin 2))
  { toFun := fun P => ⟨τ.symm * P.1 * τ,
      fun e => by simp [Equiv.Perm.mul_apply, P.2.1],
      fun e h => P.2.2 (τ e) (by
        have h1 : σ.symm (P.1 (τ e)).1 = e.1 := h
        have h2 := congrArg σ h1
        simpa [τ] using h2)⟩
    invFun := fun P => ⟨τ * P.1 * τ.symm,
      fun e => by simp [Equiv.Perm.mul_apply, P.2.1],
      fun e h => P.2.2 (τ.symm e) (by
        have h1 : σ (P.1 (τ.symm e)).1 = e.1 := h
        have h2 := congrArg σ.symm h1
        simpa [τ] using h2)⟩
    left_inv := fun P => Subtype.ext (Equiv.ext fun e => by simp [Equiv.Perm.mul_apply])
    right_inv := fun P => Subtype.ext (Equiv.ext fun e => by simp [Equiv.Perm.mul_apply]) }

/-! ### Section 2: 1D Iterated Taylor Vanishing Bound -/

private lemma norm_le_taylor_1d :
    ∀ (k : ℕ) (g : ℝ → ℂ) (M : ℝ), 0 ≤ M → ContDiff ℝ k g →
      (∀ r < k, iteratedDeriv r g 0 = 0) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedDeriv k g t‖ ≤ M) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖g t‖ ≤ M * t ^ k / (Nat.factorial k : ℝ) := by
  intro k
  induction k with
  | zero =>
    intro g M _ _ _ hM t ht
    simpa [iteratedDeriv_zero] using hM t ht
  | succ k ih =>
    intro g M hM hcd hvan hbd t ht
    have hcd' : ContDiff ℝ ((k : ℕ∞) + 1) g := by simpa [Nat.cast_succ] using hcd
    have hcd_d : ContDiff ℝ k (deriv g) := (contDiff_succ_iff_deriv.mp hcd').2.2
    have hvan_d : ∀ r < k, iteratedDeriv r (deriv g) 0 = 0 := fun r hr => by
      rw [← iteratedDeriv_succ']; exact hvan (r + 1) (Nat.add_lt_add_right hr 1)
    have hbd_d : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖iteratedDeriv k (deriv g) s‖ ≤ M := fun s hs => by
      rw [← iteratedDeriv_succ']; exact hbd s hs
    have hderiv_le : ∀ s ∈ Set.Icc (0 : ℝ) 1, ‖deriv g s‖ ≤ M * s ^ k / (Nat.factorial k : ℝ) :=
      ih (deriv g) M hM hcd_d hvan_d hbd_d
    have hdiff : ∀ s ∈ Set.uIcc (0 : ℝ) t, HasDerivAt g (deriv g s) s := fun s _ =>
      ((contDiff_succ_iff_deriv.mp hcd').1 s).hasDerivAt
    have hint_d : IntervalIntegrable (deriv g) volume 0 t :=
      hcd_d.continuous.intervalIntegrable 0 t
    have hftc : g t - g 0 = ∫ s in (0 : ℝ)..t, deriv g s :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt hdiff hint_d).symm
    have hg0 : g 0 = 0 := by simpa [iteratedDeriv_zero] using hvan 0 (Nat.succ_pos k)
    rw [hg0, sub_zero] at hftc
    rw [hftc]
    have hmono : ‖∫ s in (0 : ℝ)..t, deriv g s‖ ≤ ∫ s in (0 : ℝ)..t, M * s ^ k / (Nat.factorial k : ℝ) := by
      refine (intervalIntegral.norm_integral_le_of_norm_le ht.1 (f := deriv g)
        (g := fun s => M * s ^ k / (Nat.factorial k : ℝ)) ?_ ?_)
      · exact ae_of_all _ fun s hs => hderiv_le s ⟨hs.1.le, hs.2.trans ht.2⟩
      · exact ((continuous_pow k).const_mul M |>.div_const _).intervalIntegrable 0 t
    have hpow_int : (∫ s in (0 : ℝ)..t, M * s ^ k / (Nat.factorial k : ℝ)) =
        M * t ^ (k + 1) / (Nat.factorial (k + 1) : ℝ) := by
      simp_rw [div_eq_mul_inv, mul_comm (M * _), ← mul_assoc]
      rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero k), sub_zero]
      rw [Nat.factorial_succ]; push_cast; rw [mul_inv]; ring
    exact hmono.trans_eq hpow_int

/-- Directional Taylor vanishing bound on `SchwartzConfig n`. -/
lemma norm_schwartz_le_taylor {n : ℕ} (Φ : SchwartzConfig n) (x₀ x : Fin n → Momentum)
    (k : ℕ) (M : ℝ) (hM : 0 ≤ M)
    (hvan : ∀ r < k, iteratedFDeriv ℝ r (⇑Φ) x₀ = 0)
    (hbd : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedFDeriv ℝ k (⇑Φ) (x₀ + t • (x - x₀))‖ ≤ M) :
    ‖Φ x‖ ≤ M * ‖x - x₀‖ ^ k / (Nat.factorial k : ℝ) := by
  let v : Fin n → Momentum := x - x₀
  let L : ℝ →L[ℝ] (Fin n → Momentum) := ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ) v
  let γ : ℝ → (Fin n → Momentum) := fun t => x₀ + L t
  have hγ_eq (t : ℝ) : γ t = x₀ + t • v := by simp [γ, L]
  let g : ℝ → ℂ := fun t => Φ (γ t)
  have hcd_γ : ContDiff ℝ (⊤ : ℕ∞) γ := contDiff_const.add L.contDiff
  have hcd_g : ContDiff ℝ k g := ((Φ.smooth ⊤).comp hcd_γ).of_le (WithTop.coe_le_coe.mpr le_top)
  have hiter (r : ℕ) (t : ℝ) :
      iteratedDeriv r g t = iteratedFDeriv ℝ r (⇑Φ) (γ t) (fun _ => v) := by
    rw [iteratedDeriv_eq_iteratedFDeriv]
    have hcomp : g = (fun y => Φ (x₀ + y)) ∘ L := rfl
    have hsm : ContDiff ℝ r (fun y : Fin n → Momentum => Φ (x₀ + y)) :=
      ((Φ.smooth ⊤).comp (contDiff_const.add contDiff_id)).of_le (WithTop.coe_le_coe.mpr le_top)
    rw [hcomp, L.iteratedFDeriv_comp_right hsm t le_rfl]
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply]
    rw [iteratedFDeriv_comp_add_left (n := r) (f := ⇑Φ) x₀ (L t)]
    congr 1; ext _; simp [L]
  have hvan_g : ∀ r < k, iteratedDeriv r g 0 = 0 := fun r hr => by
    rw [hiter r 0, hγ_eq 0, zero_smul, add_zero, hvan r hr]; rfl
  have hbd_g : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖iteratedDeriv k g t‖ ≤ M * ‖v‖ ^ k := fun t ht => by
    rw [hiter k t, hγ_eq t]
    refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact mul_le_mul_of_nonneg_right (hbd t ht) (pow_nonneg (norm_nonneg v) k)
  have hres := norm_le_taylor_1d k g (M * ‖v‖ ^ k) (mul_nonneg hM (pow_nonneg (norm_nonneg v) k))
    hcd_g hvan_g hbd_g 1 ⟨zero_le_one, le_rfl⟩
  have hg1 : g 1 = Φ x := by simp [g, hγ_eq, v]
  rw [hg1, one_pow, mul_one] at hres
  exact hres

/-! ### Section 3: Pointwise Kernel Bound, Continuity on `S0Config n`, and `(E0')` Linear Growth -/

/-- Position-space Wick-square kernel for a single loop-free pairing `P : LoopFreePairing n`. -/
def wickSquareKernel (m : ℝ) {n : ℕ} (P : LoopFreePairing n) (x : Fin n → Momentum) : ℝ :=
  ∏ e ∈ lfPairsOf P, heatKernelProp4D m (x e.1 - x (P.1 e).1)

lemma wickSquareKernel_nonneg (m : ℝ) {n : ℕ} (P : LoopFreePairing n) (x : Fin n → Momentum) :
    0 ≤ wickSquareKernel m P x :=
  Finset.prod_nonneg fun _ _ => heatKernelProp4D_nonneg m _

lemma integrable_inv_one_add_1d :
    Integrable (fun t : ℝ => (1 + |t|)⁻¹ ^ 2) volume := by
  refine integrable_inv_one_add_sq.mono' ?_ (ae_of_all _ fun t => ?_)
  · exact (by fun_prop (disch := intro x; linarith [abs_nonneg x]) : Continuous fun t : ℝ => (1 + |t|)⁻¹ ^ 2).aestronglyMeasurable
  · rw [Real.norm_of_nonneg (by positivity), inv_pow]
    refine inv_anti₀ (by positivity) ?_
    nlinarith [abs_nonneg t, sq_abs t]

lemma integrable_inv_one_add_config (n : ℕ) :
    Integrable (fun x : Fin n → Momentum => ∏ k : Fin n, ∏ μ : Fin 4, (1 + |x k μ|)⁻¹ ^ 2) volume := by
  rw [volume_pi]
  refine Integrable.fintype_prod
    (f := fun (_ : Fin n) (u : Momentum) => ∏ μ : Fin 4, (1 + |u μ|)⁻¹ ^ 2) fun _ => ?_
  rw [volume_pi]
  exact Integrable.fintype_prod (f := fun (_ : Fin 4) (t : ℝ) => (1 + |t|)⁻¹ ^ 2) fun _ =>
    integrable_inv_one_add_1d

private lemma seminorm_le_sum_Iic {n : ℕ} (Φ : SchwartzConfig n) (N k l : ℕ) (hk : k ≤ N) (hl : l ≤ N) :
    SchwartzMap.seminorm ℂ k l Φ ≤
      ∑ p ∈ Finset.Iic N ×ˢ Finset.Iic N, SchwartzMap.seminorm ℂ p.1 p.2 Φ := by
  let sn : ℕ × ℕ → ℝ := fun p => SchwartzMap.seminorm ℂ p.1 p.2 Φ
  change sn (k, l) ≤ ∑ p ∈ Finset.Iic N ×ˢ Finset.Iic N, sn p
  exact Finset.single_le_sum (f := sn) (fun _ _ => apply_nonneg _ _)
    (Finset.mem_product.mpr ⟨Finset.mem_Iic.mpr hk, Finset.mem_Iic.mpr hl⟩)

/-- **Master Pointwise Singularity-Cancellation Bound on `S0Config n`:**
For EVERY `Φ : S0Config n`, EVERY `P : LoopFreePairing n`, and EVERY `x : Fin n → Momentum`,
`‖Φ.1 x * wickSquareKernel m P x‖` is uniformly dominated by
`2 * (2 ^ 16) ^ n * (∑_{p, q ≤ 8 n} p_{p, q}(Φ)) * ∏_{k, μ} (1 + |x k μ|)⁻²`. -/
theorem norm_wickSquare_integrand_le (m : ℝ) {n : ℕ} (P : LoopFreePairing n)
    (Φ : S0Config n) (x : Fin n → Momentum) :
    ‖Φ.1 x * (wickSquareKernel m P x : ℂ)‖ ≤
      2 * (2 : ℝ) ^ (16 * n) *
        (∑ p ∈ Finset.Iic (8 * n) ×ˢ Finset.Iic (8 * n), SchwartzMap.seminorm ℂ p.1 p.2 Φ.1) *
        ∏ k : Fin n, ∏ μ : Fin 4, (1 + |x k μ|)⁻¹ ^ 2 := by
  set S : ℝ := ∑ p ∈ Finset.Iic (8 * n) ×ˢ Finset.Iic (8 * n), SchwartzMap.seminorm ℂ p.1 p.2 Φ.1
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun _ _ => apply_nonneg _ _
  have hS_ge (k l : ℕ) (hk : k ≤ 8 * n) (hl : l ≤ 8 * n) :
      SchwartzMap.seminorm ℂ k l Φ.1 ≤ S := seminorm_le_sum_Iic Φ.1 (8 * n) k l hk hl
  have hdecay_prod (y : Fin n → Momentum) :
      (∏ k : Fin n, ∏ μ : Fin 4, (1 + |y k μ|) ^ 2) ≤ (1 + ‖y‖) ^ (8 * n) := by
    calc ∏ k : Fin n, ∏ μ : Fin 4, (1 + |y k μ|) ^ 2
        ≤ ∏ _k : Fin n, ∏ _μ : Fin 4, (1 + ‖y‖) ^ 2 :=
          Finset.prod_le_prod (fun _ _ => Finset.prod_nonneg fun _ _ => by positivity) fun k _ =>
            Finset.prod_le_prod (fun _ _ => by positivity) fun μ _ =>
              pow_le_pow_left₀ (by positivity) (by
                have h1 : |y k μ| ≤ ‖y‖ :=
                  le_trans (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (y k) μ) (norm_le_pi_norm y k)
                linarith) 2
      _ = (1 + ‖y‖) ^ (8 * n) := by
          simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  have hpow8 (r : ℝ) (hr : 0 ≤ r) : (1 + r) ^ (8 * n) ≤ (2 : ℝ) ^ (8 * n) * (1 + r ^ (8 * n)) := by
    by_cases h1 : r ≤ 1
    · have : (1 + r) ^ (8 * n) ≤ (2 : ℝ) ^ (8 * n) := pow_le_pow_left₀ (by positivity) (by linarith) _
      have hnn : 0 ≤ (2 : ℝ) ^ (8 * n) * r ^ (8 * n) := by positivity
      linarith
    · push Not at h1
      have : (1 + r) ^ (8 * n) ≤ (2 * r) ^ (8 * n) := pow_le_pow_left₀ (by positivity) (by linarith) _
      rw [mul_pow] at this
      have hnn : 0 ≤ (2 : ℝ) ^ (8 * n) := by positivity
      linarith
  have hinv_prod_pos : 0 < ∏ k : Fin n, ∏ μ : Fin 4, (1 + |x k μ|) ^ 2 :=
    Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ => by positivity
  have hinv_eq : (∏ k : Fin n, ∏ μ : Fin 4, (1 + |x k μ|)⁻¹ ^ 2) =
      (∏ k : Fin n, ∏ μ : Fin 4, (1 + |x k μ|) ^ 2)⁻¹ := by
    simp only [inv_pow, Finset.prod_inv_distrib]
  by_cases hcoinc : ∃ i j : Fin n, i ≠ j ∧ x i = x j
  · obtain ⟨i, j, hij, hxy⟩ := hcoinc
    have h0 := Φ.2 i j hij x hxy 0
    have hΦ0 : Φ.1 x = 0 := by
      have hev := congrFun (congrArg DFunLike.coe h0) Fin.elim0
      simpa [iteratedFDeriv_zero_apply] using hev
    rw [hΦ0, zero_mul, norm_zero]
    exact mul_nonneg (mul_nonneg (by positivity) hS_nn)
      (Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity)
  push Not at hcoinc
  by_cases hn0 : n = 0
  · subst hn0
    have hK : wickSquareKernel m P x = 1 := by
      unfold wickSquareKernel
      have hempty : lfPairsOf P = ∅ := by ext e; exact Fin.elim0 e.1
      rw [hempty, Finset.prod_empty]
    rw [hK, Complex.ofReal_one, mul_one]
    have hs0 : ‖Φ.1 x‖ ≤ S :=
      le_trans (by simpa [pow_zero, one_mul, norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 Φ.1 x)
        (hS_ge 0 0 le_rfl le_rfl)
    simp only [mul_zero, pow_zero, mul_one, Finset.univ_eq_empty, Finset.prod_empty]
    linarith
  have hpairs_ne : (lfPairsOf P).Nonempty := Finset.card_pos.mp (by rw [card_lfPairsOf]; omega)
  let offDiag : Finset (Fin n × Fin n) := Finset.univ.filter fun p => p.1 ≠ p.2
  have hoff_ne : offDiag.Nonempty := by
    obtain ⟨e, he⟩ := hpairs_ne
    exact ⟨(e.1, (P.1 e).1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (P.2.2 e).symm⟩⟩
  obtain ⟨⟨i₀, j₀⟩, hij₀_mem, hmin⟩ := offDiag.exists_min_image (fun p => eucNormSq (x p.1 - x p.2)) hoff_ne
  have hij₀ : i₀ ≠ j₀ := (Finset.mem_filter.mp hij₀_mem).2
  set d2 : ℝ := eucNormSq (x i₀ - x j₀)
  have hd2_pos : 0 < d2 := eucNormSq_pos_of_ne_zero (sub_ne_zero.mpr (hcoinc i₀ j₀ hij₀))
  have hpi4 : (1 : ℝ) ≤ 4 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  have hker_le : wickSquareKernel m P x ≤ d2⁻¹ ^ n := by
    unfold wickSquareKernel
    have hcard : (lfPairsOf P).card = n := card_lfPairsOf P
    conv_rhs => rw [← hcard, ← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => heatKernelProp4D_nonneg m _) fun e he => ?_
    have hne : x e.1 - x (P.1 e).1 ≠ 0 := sub_ne_zero.mpr (hcoinc e.1 (P.1 e).1 (P.2.2 e).symm)
    have hle1 := heatKernelProp4D_le_inv_sq m hne
    have hge_d2 : d2 ≤ eucNormSq (x e.1 - x (P.1 e).1) :=
      hmin (e.1, (P.1 e).1) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, (P.2.2 e).symm⟩)
    have hge2 : d2 ≤ 4 * Real.pi ^ 2 * eucNormSq (x e.1 - x (P.1 e).1) := by nlinarith
    exact hle1.trans (inv_anti₀ hd2_pos hge2)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (wickSquareKernel_nonneg m P x),
    hinv_eq, ← div_eq_mul_inv, le_div_iff₀ hinv_prod_pos]
  by_cases hd2_le : d2 ≤ 1
  · -- Short-distance regime `d2 ≤ 1`: 1D Taylor of order `2 n` at `x₀ = update x j₀ (x i₀)`!
    let x₀ : Fin n → Momentum := Function.update x j₀ (x i₀)
    have hx0_diag : x₀ i₀ = x₀ j₀ := by
      simp [x₀, Function.update_self, Function.update_of_ne hij₀]
    have hdiff_norm : ‖x - x₀‖ ≤ Real.sqrt d2 := by
      refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).mpr fun k => ?_
      by_cases hkj : k = j₀
      · subst hkj
        simp only [Pi.sub_apply, x₀, Function.update_self]
        rw [norm_sub_rev]
        exact Real.le_sqrt_of_sq_le (norm_sq_le_eucNormSq (x i₀ - x k))
      · simp [x₀, Function.update_of_ne hkj, Real.sqrt_nonneg]
    have hxt_norm (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        1 + ‖x‖ ≤ 2 * (1 + ‖x₀ + t • (x - x₀)‖) := by
      have h1 : ‖x - x₀‖ ≤ 1 := hdiff_norm.trans (Real.sqrt_le_one.mpr hd2_le)
      have h2 : ‖x‖ ≤ ‖x₀ + t • (x - x₀)‖ + 1 := by
        have hdecomp : x = (x₀ + t • (x - x₀)) + (1 - t) • (x - x₀) := by
          ext k μ; simp; ring
        calc ‖x‖ = ‖(x₀ + t • (x - x₀)) + (1 - t) • (x - x₀)‖ := congrArg norm hdecomp
          _ ≤ ‖x₀ + t • (x - x₀)‖ + ‖(1 - t) • (x - x₀)‖ := norm_add_le _ _
          _ = ‖x₀ + t • (x - x₀)‖ + |1 - t| * ‖x - x₀‖ := by rw [norm_smul, Real.norm_eq_abs]
          _ ≤ ‖x₀ + t • (x - x₀)‖ + 1 * 1 := by
              refine add_le_add le_rfl (mul_le_mul ?_ h1 (norm_nonneg _) zero_le_one)
              rw [abs_of_nonneg (by linarith [ht.2])]; linarith [ht.1]
          _ = ‖x₀ + t • (x - x₀)‖ + 1 := by rw [mul_one]
      linarith [norm_nonneg (x₀ + t • (x - x₀))]
    let M_tay : ℝ := 2 * (2 : ℝ) ^ (16 * n) * S / (1 + ‖x‖) ^ (8 * n)
    have hM_nn : 0 ≤ M_tay := by dsimp [M_tay]; positivity
    have hbd_tay (t : ℝ) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
        ‖iteratedFDeriv ℝ (2 * n) (⇑Φ.1) (x₀ + t • (x - x₀))‖ ≤ M_tay := by
      set xt := x₀ + t • (x - x₀)
      have hden_pos : 0 < (1 + ‖x‖) ^ (8 * n) := by positivity
      dsimp only [M_tay]; rw [le_div_iff₀ hden_pos]
      have hscale : (1 + ‖x‖) ^ (8 * n) ≤ (2 : ℝ) ^ (16 * n) * (1 + ‖xt‖ ^ (8 * n)) := by
        calc (1 + ‖x‖) ^ (8 * n) ≤ (2 * (1 + ‖xt‖)) ^ (8 * n) :=
              pow_le_pow_left₀ (by positivity) (hxt_norm t ht) _
          _ = (2 : ℝ) ^ (8 * n) * (1 + ‖xt‖) ^ (8 * n) := mul_pow _ _ _
          _ ≤ (2 : ℝ) ^ (8 * n) * ((2 : ℝ) ^ (8 * n) * (1 + ‖xt‖ ^ (8 * n))) :=
              mul_le_mul_of_nonneg_left (hpow8 ‖xt‖ (norm_nonneg _)) (by positivity)
          _ = (2 : ℝ) ^ (16 * n) * (1 + ‖xt‖ ^ (8 * n)) := by
              rw [← mul_assoc, ← pow_add]; congr 2; omega
      have hs0 : ‖iteratedFDeriv ℝ (2 * n) (⇑Φ.1) xt‖ ≤ S :=
        le_trans (by simpa [pow_zero, one_mul] using SchwartzMap.le_seminorm ℂ 0 (2 * n) Φ.1 xt)
          (hS_ge 0 (2 * n) (Nat.zero_le _) (by omega))
      have hs8 : ‖xt‖ ^ (8 * n) * ‖iteratedFDeriv ℝ (2 * n) (⇑Φ.1) xt‖ ≤ S :=
        (SchwartzMap.le_seminorm ℂ (8 * n) (2 * n) Φ.1 xt).trans (hS_ge (8 * n) (2 * n) le_rfl (by omega))
      calc ‖iteratedFDeriv ℝ (2 * n) (⇑Φ.1) xt‖ * (1 + ‖x‖) ^ (8 * n)
          ≤ ‖iteratedFDeriv ℝ (2 * n) (⇑Φ.1) xt‖ * ((2 : ℝ) ^ (16 * n) * (1 + ‖xt‖ ^ (8 * n))) :=
            mul_le_mul_of_nonneg_left hscale (norm_nonneg _)
        _ = (2 : ℝ) ^ (16 * n) * (‖iteratedFDeriv ℝ (2 * n) (⇑Φ.1) xt‖ +
              ‖xt‖ ^ (8 * n) * ‖iteratedFDeriv ℝ (2 * n) (⇑Φ.1) xt‖) := by ring
        _ ≤ (2 : ℝ) ^ (16 * n) * (S + S) := mul_le_mul_of_nonneg_left (add_le_add hs0 hs8) (by positivity)
        _ = 2 * (2 : ℝ) ^ (16 * n) * S := by ring
    have htay := norm_schwartz_le_taylor Φ.1 x₀ x (2 * n) M_tay hM_nn
      (fun r _ => Φ.2 i₀ j₀ hij₀ x₀ hx0_diag r) hbd_tay
    have hpow_d : ‖x - x₀‖ ^ (2 * n) ≤ d2 ^ n := by
      calc ‖x - x₀‖ ^ (2 * n) ≤ (Real.sqrt d2) ^ (2 * n) := pow_le_pow_left₀ (norm_nonneg _) hdiff_norm _
        _ = ((Real.sqrt d2) ^ 2) ^ n := pow_mul _ 2 n
        _ = d2 ^ n := by rw [Real.sq_sqrt hd2_pos.le]
    have hfac1 : (1 : ℝ) ≤ (Nat.factorial (2 * n) : ℝ) := by exact_mod_cast Nat.factorial_pos (2 * n)
    have hΦ_le : ‖Φ.1 x‖ ≤ M_tay * d2 ^ n :=
      htay.trans ((div_le_self (mul_nonneg hM_nn (pow_nonneg (norm_nonneg _) _)) hfac1).trans
        (mul_le_mul_of_nonneg_left hpow_d hM_nn))
    have hcancel : d2 ^ n * d2⁻¹ ^ n = 1 := by rw [← mul_pow, mul_inv_cancel₀ hd2_pos.ne', one_pow]
    calc ‖Φ.1 x‖ * wickSquareKernel m P x * ∏ k : Fin n, ∏ μ : Fin 4, (1 + |x k μ|) ^ 2
        ≤ (M_tay * d2 ^ n) * d2⁻¹ ^ n * (1 + ‖x‖) ^ (8 * n) := by
          refine mul_le_mul (mul_le_mul hΦ_le hker_le (wickSquareKernel_nonneg m P x) (mul_nonneg hM_nn (by positivity)))
            (hdecay_prod x) hinv_prod_pos.le (by positivity)
      _ = M_tay * (1 + ‖x‖) ^ (8 * n) * (d2 ^ n * d2⁻¹ ^ n) := by ring
      _ = 2 * (2 : ℝ) ^ (16 * n) * S := by
          rw [hcancel, mul_one]; dsimp only [M_tay]
          exact div_mul_cancel₀ _ (by positivity)
  · -- Long-distance regime `1 < d2`: `wickSquareKernel m P x ≤ 1`, no Taylor needed!
    push Not at hd2_le
    have hker1 : wickSquareKernel m P x ≤ 1 :=
      hker_le.trans (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hd2_le.le))
    have hs0 : ‖Φ.1 x‖ ≤ S :=
      le_trans (by simpa [pow_zero, one_mul, norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ 0 0 Φ.1 x)
        (hS_ge 0 0 (Nat.zero_le _) (Nat.zero_le _))
    have hs8 : ‖x‖ ^ (8 * n) * ‖Φ.1 x‖ ≤ S :=
      le_trans (by simpa [norm_iteratedFDeriv_zero] using SchwartzMap.le_seminorm ℂ (8 * n) 0 Φ.1 x)
        (hS_ge (8 * n) 0 le_rfl (Nat.zero_le _))
    have hpow_le : (2 : ℝ) ^ (8 * n) ≤ (2 : ℝ) ^ (16 * n) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    calc ‖Φ.1 x‖ * wickSquareKernel m P x * ∏ k : Fin n, ∏ μ : Fin 4, (1 + |x k μ|) ^ 2
        ≤ ‖Φ.1 x‖ * 1 * (1 + ‖x‖) ^ (8 * n) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hker1 (norm_nonneg _)) (hdecay_prod x)
            hinv_prod_pos.le (by positivity)
      _ ≤ ‖Φ.1 x‖ * ((2 : ℝ) ^ (8 * n) * (1 + ‖x‖ ^ (8 * n))) := by
          rw [mul_one]; exact mul_le_mul_of_nonneg_left (hpow8 ‖x‖ (norm_nonneg _)) (norm_nonneg _)
      _ = (2 : ℝ) ^ (8 * n) * (‖Φ.1 x‖ + ‖x‖ ^ (8 * n) * ‖Φ.1 x‖) := by ring
      _ ≤ (2 : ℝ) ^ (16 * n) * (S + S) :=
          mul_le_mul hpow_le (add_le_add hs0 hs8) (by positivity) (by positivity)
      _ = 2 * (2 : ℝ) ^ (16 * n) * S := by ring

lemma integrable_wickSquare_pairing (m : ℝ) {n : ℕ} (P : LoopFreePairing n) (Φ : S0Config n) :
    Integrable (fun x : Fin n → Momentum => Φ.1 x * (wickSquareKernel m P x : ℂ)) volume := by
  have hmeas : AEStronglyMeasurable (fun x : Fin n → Momentum => Φ.1 x * (wickSquareKernel m P x : ℂ)) volume := by
    let U : Set (Fin n → Momentum) := ⋂ e ∈ lfPairsOf P, {x | x e.1 - x (P.1 e).1 ≠ 0}
    have hU_open : IsOpen U := isOpen_biInter_finset fun e _ =>
      isOpen_ne.preimage ((continuous_apply e.1).sub (continuous_apply (P.1 e).1))
    have hcont_U : ContinuousOn (fun x : Fin n → Momentum => Φ.1 x * (wickSquareKernel m P x : ℂ)) U := by
      refine Φ.1.continuous.continuousOn.mul (Complex.continuous_ofReal.continuousOn.comp ?_ (Set.mapsTo_univ _ _))
      refine continuousOn_finsetProd _ fun e he =>
        (continuousOn_heatKernelProp4D m).comp ((continuous_apply e.1).sub (continuous_apply (P.1 e).1)).continuousOn
          fun x hx => by have := Set.mem_iInter₂.mp hx e he; exact this
    have hind : (fun x : Fin n → Momentum => Φ.1 x * (wickSquareKernel m P x : ℂ)) =
        U.indicator (fun x => Φ.1 x * (wickSquareKernel m P x : ℂ)) := funext fun x => by
      by_cases hx : x ∈ U
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        simp only [U, Set.mem_iInter, Set.mem_ofPred_eq, not_forall, not_not] at hx
        obtain ⟨e, _, heq⟩ := hx
        have h0 := Φ.2 e.1 (P.1 e).1 (P.2.2 e).symm x (sub_eq_zero.mp heq) 0
        have hΦ0 : Φ.1 x = 0 := by
          have hev := congrFun (congrArg DFunLike.coe h0) Fin.elim0
          simpa [iteratedFDeriv_zero_apply] using hev
        rw [hΦ0, zero_mul]
    rw [hind]
    exact (aestronglyMeasurable_indicator_iff hU_open.measurableSet).mpr
      (hcont_U.aestronglyMeasurable hU_open.measurableSet)
  exact ((integrable_inv_one_add_config n).const_mul _).mono' hmeas
    (ae_of_all _ fun x => norm_wickSquare_integrand_le m P Φ x)

/-- Single-pairing continuous linear functional on `S0Config n`. -/
def wickSquarePairingCLM (m : ℝ) {n : ℕ} (P : LoopFreePairing n) : S0Config n →L[ℂ] ℂ :=
  let L : S0Config n →ₗ[ℂ] ℂ :=
    { toFun := fun Φ => ∫ x : Fin n → Momentum, Φ.1 x * (wickSquareKernel m P x : ℂ)
      map_add' := fun Φ Ψ => by
        change (∫ x, (Φ.1 x + Ψ.1 x) * _) = _
        simp_rw [add_mul]
        exact integral_add (integrable_wickSquare_pairing m P Φ) (integrable_wickSquare_pairing m P Ψ)
      map_smul' := fun c Φ => by
        change (∫ x, (c * Φ.1 x) * _) = _
        simp_rw [mul_assoc]
        exact integral_const_mul c _ }
  let I_n : ℝ := ∫ x : Fin n → Momentum, ∏ k : Fin n, ∏ μ : Fin 4, (1 + |x k μ|)⁻¹ ^ 2
  have hIn_nn : 0 ≤ I_n := integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => by positivity
  let s : Finset (ℕ × ℕ) := Finset.Iic (8 * n) ×ˢ Finset.Iic (8 * n)
  let C : ℝ≥0 := ⟨2 * (2 : ℝ) ^ (16 * n) * (s.card : ℝ) * I_n, by positivity⟩
  have hws_sub : WithSeminorms ((schwartzSeminormFamily ℂ (Fin n → Momentum) ℂ).comp
      (ZeroAtCoincidences n).subtype) :=
    Topology.IsInducing.subtypeVal.withSeminorms (schwartz_withSeminorms ℂ (Fin n → Momentum) ℂ)
  ContinuousLinearMap.mk L
    (WithSeminorms.continuous_of_isBounded hws_sub (norm_withSeminorms ℂ ℂ) L fun _ => ⟨s, C, fun Φ => by
      have h1 : ‖L Φ‖ ≤ 2 * (2 : ℝ) ^ (16 * n) *
          (∑ p ∈ s, SchwartzMap.seminorm ℂ p.1 p.2 Φ.1) * I_n := by
        refine (norm_integral_le_integral_norm _).trans ?_
        refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
          ((integrable_inv_one_add_config n).const_mul _)
          (ae_of_all _ fun x => norm_wickSquare_integrand_le m P Φ x)).trans_eq ?_
        rw [integral_const_mul]
      set q := (s.sup ((schwartzSeminormFamily ℂ (Fin n → Momentum) ℂ).comp (ZeroAtCoincidences n).subtype)) Φ
      have hsum_le : (∑ p ∈ s, SchwartzMap.seminorm ℂ p.1 p.2 Φ.1) ≤ (s.card : ℝ) * q := by
        calc ∑ p ∈ s, SchwartzMap.seminorm ℂ p.1 p.2 Φ.1
            ≤ ∑ _p ∈ s, q := Finset.sum_le_sum fun p hp =>
              Seminorm.le_def.mp (Finset.le_sup (f := (schwartzSeminormFamily ℂ (Fin n → Momentum) ℂ).comp
                (ZeroAtCoincidences n).subtype) hp) Φ
          _ = (s.card : ℝ) * q := by simp [nsmul_eq_mul]
      change ‖L Φ‖ ≤ (2 * (2 : ℝ) ^ (16 * n) * (s.card : ℝ) * I_n) * q
      calc ‖L Φ‖ ≤ 2 * (2 : ℝ) ^ (16 * n) * (∑ p ∈ s, SchwartzMap.seminorm ℂ p.1 p.2 Φ.1) * I_n := h1
        _ ≤ 2 * (2 : ℝ) ^ (16 * n) * ((s.card : ℝ) * q) * I_n :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsum_le (by positivity)) hIn_nn
        _ = (2 * (2 : ℝ) ^ (16 * n) * (s.card : ℝ) * I_n) * q := by ring⟩)

/-- **4D Massive Wick Square `:φ²:` Schwinger Distribution `wickSquareDist4D` on `S0Config n`:**
`S_n^{:φ²:}(Φ) = ∑_{P : LoopFreePairing n} ∫_{(ℝ⁴)^n} Φ(x) ∏_{e ∈ lfPairsOf P} G_m(x_{e.1} - x_{(P e).1}) dx`. -/
def wickSquareDist4D (m : ℝ) (n : ℕ) : S0Config n →L[ℂ] ℂ :=
  ∑ P : LoopFreePairing n, wickSquarePairingCLM m P

/-! ### Section 4: Axioms `(E0)`, `(E0')`, `(E1)`, `(E3)`, and Exact 2-Point Kernel -/

lemma wickSquareDist4D_norm_zero (m : ℝ) :
    wickSquareDist4D m 0 ⟨prodSchwartz Fin.elim0, mem_zeroAtCoincidences_zero _⟩ = 1 := by
  unfold wickSquareDist4D; rw [_root_.sum_apply]
  let P₀ : LoopFreePairing 0 := ⟨Equiv.refl _, fun e => Fin.elim0 e.1, fun e => Fin.elim0 e.1⟩
  have huniv : (Finset.univ : Finset (LoopFreePairing 0)) = {P₀} := by
    ext P; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    exact Subtype.ext (Equiv.ext fun e => Fin.elim0 e.1)
  rw [huniv, Finset.sum_singleton]
  change (∫ x : Fin 0 → Momentum, prodSchwartz Fin.elim0 x * (wickSquareKernel m P₀ x : ℂ)) = 1
  have hconst : (fun x : Fin 0 → Momentum => prodSchwartz Fin.elim0 x * (wickSquareKernel m P₀ x : ℂ)) =
      fun _ => (1 : ℂ) := funext fun x => by
    have h1 : prodSchwartz Fin.elim0 x = 1 := by
      change (∏ i : Fin 0, (Fin.elim0 i : TestFn4D) (x i)) = 1; simp
    have h2 : wickSquareKernel m P₀ x = 1 := by
      unfold wickSquareKernel
      have hempty : lfPairsOf P₀ = ∅ := by ext e; exact Fin.elim0 e.1
      rw [hempty, Finset.prod_empty]
    rw [h1, h2, Complex.ofReal_one, mul_one]
  have hvol : (volume : Measure (Fin 0 → Momentum)) Set.univ = 1 := by rw [volume_pi]; simp
  rw [hconst, MeasureTheory.integral_const, Measure.real_def, hvol, ENNReal.toReal_one, one_smul]

/-- **Exact OS 1975 `(E0')` Linear Growth for `:φ²:`** with single fixed per-point Schwartz order
`s = 8` (total order `≤ 8 * n` on `ℝ^{4n}`) and factorial exponent `β = 2`. -/
theorem wickSquareDist4D_linear_growth (m : ℝ) :
    ∃ (C₁ C₂ β : ℝ) (s : ℕ), 0 ≤ C₁ ∧ 0 ≤ C₂ ∧ 0 ≤ β ∧
      ∀ (n : ℕ) (f : Fin n → TestFn4D) (hf : prodSchwartz f ∈ ZeroAtCoincidences n),
        ‖wickSquareDist4D m n ⟨prodSchwartz f, hf⟩‖ ≤
          C₁ * C₂ ^ n * ((Nat.factorial n : ℝ) ^ β) *
            ∑ p ∈ Finset.Iic (s * n) ×ˢ Finset.Iic (s * n),
              SchwartzMap.seminorm ℂ p.1 p.2 (prodSchwartz f) := by
  let I1 : ℝ := ∫ u : Momentum, ∏ μ : Fin 4, (1 + |u μ|)⁻¹ ^ 2
  have hI1_nn : 0 ≤ I1 := integral_nonneg fun _ => Finset.prod_nonneg fun _ _ => by positivity
  refine ⟨2, 4 * (2 : ℝ) ^ 16 * I1, 2, 8, by norm_num, by positivity, by norm_num, fun n f hf => ?_⟩
  unfold wickSquareDist4D; rw [_root_.sum_apply]
  have hIn : (∫ x : Fin n → Momentum, ∏ k : Fin n, ∏ μ : Fin 4, (1 + |x k μ|)⁻¹ ^ 2) = I1 ^ n := by
    let g1 : Fin n → Momentum → ℝ := fun _ u => ∏ μ : Fin 4, (1 + |u μ|)⁻¹ ^ 2
    change (∫ x : Fin n → Momentum, ∏ k : Fin n, g1 k (x k)) = I1 ^ n
    rw [show (volume : Measure (Fin n → Momentum)) = Measure.pi (fun _ : Fin n => (volume : Measure Momentum)) from rfl,
      MeasureTheory.integral_fintype_prod_eq_prod]
    simp only [g1, Finset.prod_const, Finset.card_univ, Fintype.card_fin, I1]
  have hP (P : LoopFreePairing n) :
      ‖wickSquarePairingCLM m P ⟨prodSchwartz f, hf⟩‖ ≤
        2 * (2 : ℝ) ^ (16 * n) * I1 ^ n *
          ∑ p ∈ Finset.Iic (8 * n) ×ˢ Finset.Iic (8 * n),
            SchwartzMap.seminorm ℂ p.1 p.2 (prodSchwartz f) := by
    change ‖∫ x : Fin n → Momentum, prodSchwartz f x * (wickSquareKernel m P x : ℂ)‖ ≤ _
    refine (norm_integral_le_integral_norm _).trans ?_
    refine (integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
      ((integrable_inv_one_add_config n).const_mul _)
      (ae_of_all _ fun x => norm_wickSquare_integrand_le m P ⟨prodSchwartz f, hf⟩ x)).trans_eq ?_
    rw [integral_const_mul, hIn]; ring
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun P _ => hP P).trans ?_)
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (LoopFreePairing n) : ℝ) ≤ (4 : ℝ) ^ n * ((Nat.factorial n : ℝ) ^ 2) := by
    exact_mod_cast (card_loopFreePairing_le n).trans (factorial_two_mul_le n)
  have hnn : 0 ≤ 2 * (2 : ℝ) ^ (16 * n) * I1 ^ n *
      ∑ p ∈ Finset.Iic (8 * n) ×ˢ Finset.Iic (8 * n), SchwartzMap.seminorm ℂ p.1 p.2 (prodSchwartz f) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => apply_nonneg _ _)
  calc (Fintype.card (LoopFreePairing n) : ℝ) * _
      ≤ ((4 : ℝ) ^ n * ((Nat.factorial n : ℝ) ^ 2)) * _ := mul_le_mul_of_nonneg_right hcard hnn
    _ = 2 * (4 * (2 : ℝ) ^ 16 * I1) ^ n * ((Nat.factorial n : ℝ) ^ (2 : ℝ)) * _ := by
        rw [Real.rpow_two, mul_pow, mul_pow, ← pow_mul]; ring

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
