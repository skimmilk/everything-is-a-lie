/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterBBFLin
import SymmetryPhysics.QFT2D.Phi42D.GFFAndTorus.HafnianHolder

/-!
# Multivariate Loopless Gaussian Wick Theorem and Shift Identities

Proves the finite-dimensional multivariate loopless Wick theorem for `gaussianMeasureOfCov C hC`
(for arbitrary PSD covariance `C`, including singular ones) directly from `gaussianMeasureOfCov_stein_ibp`
and `HafnianHolder.sum_matchingWeight_filter_succ`:

1. **Wick polynomial calculus (`wickPoly_recurrence`, `hasDerivAt_wickPoly`, `isSmoothPoly_wickPoly_eval`,
   `coordDeriv_wickPoly_eval`).**
2. **One-step Wick reduction (`gaussianMeasureOfCov_wick_step`):**
   self-contractions cancel identically against the Hermite recurrence `- d₀ * C_{x₀ x₀} * W_{d₀ - 1}`.
3. **Loopless Wick theorem (`gaussianMeasureOfCov_wick_prod_even`, `gaussianMeasureOfCov_wick_prod_odd`):**
   `∫ ∏_v W_{deg v}(C_{x_v x_v}, φ_{x_v}) ∂μ_C` vanishes for odd total leg count and equals the
   loopless Hafnian matching sum over `FPFInvolution k` for even total leg count `2 k`.
4. **Wick variance-shift identities (`wickPoly_shift_0` through `wickPoly_shift_4`).**
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Wick Polynomial Calculus and Smooth Polynomial Bounds -/

theorem wickPoly_recurrence (d : ℕ) (v t : ℝ) :
    wickPoly (d + 1) v t = t * wickPoly d v t - (d : ℝ) * v * wickPoly (d - 1) v t := by
  cases d with
  | zero => simp [wickPoly]
  | succ n => simp [wickPoly]

theorem hasDerivAt_wickPoly (d : ℕ) (v t : ℝ) :
    HasDerivAt (wickPoly d v) ((d : ℝ) * wickPoly (d - 1) v t) t := by
  cases d with
  | zero =>
    simpa [wickPoly] using hasDerivAt_const t (1 : ℝ)
  | succ n =>
    have hfun : wickPoly (n + 1) v = fun x => (wickPolynomial (n + 1) v).eval x :=
      funext fun x => (eval_wickPolynomial (n + 1) v x).symm
    rw [hfun]
    have hd := (wickPolynomial (n + 1) v).hasDerivAt t
    rw [derivative_wickPolynomial n v, Polynomial.eval_mul, Polynomial.eval_C,
      eval_wickPolynomial n v t] at hd
    simpa using hd

theorem contDiff_wickPoly (d : ℕ) (v : ℝ) : ContDiff ℝ (⊤ : ℕ∞) (wickPoly d v) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    match d with
    | 0 => exact contDiff_const
    | 1 => exact contDiff_id
    | n + 2 =>
      have hfn : wickPoly (n + 2) v = fun t => t * wickPoly (n + 1) v t - ((n + 1 : ℕ) : ℝ) * v * wickPoly n v t :=
        funext fun t => rfl
      rw [hfn]
      exact (contDiff_id.mul (ih (n + 1) (by omega))).sub (contDiff_const.mul (ih n (by omega)))

theorem hasPolyBound_wickPoly_eval {ι : Type*} [Fintype ι] (d : ℕ) (v : ℝ) (x : ι) :
    HasPolyBound (fun φ : ι → ℝ => wickPoly d v (φ x)) := by
  obtain ⟨K, hK, hbd⟩ := wickPoly_bound d v
  refine ⟨K, hK, d, fun φ => (hbd (φ x)).trans ?_⟩
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) ?_ d) hK
  have hle : |φ x| ≤ ∑ i : ι, |φ i| :=
    Finset.single_le_sum (fun i _ => abs_nonneg (φ i)) (Finset.mem_univ x)
  unfold polyWeight; linarith

theorem coordDeriv_wickPoly_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ℕ) (v : ℝ) (x y : ι) (φ : ι → ℝ) :
    coordDeriv y (fun ψ : ι → ℝ => wickPoly d v (ψ x)) φ =
      if y = x then (d : ℝ) * wickPoly (d - 1) v (φ x) else 0 := by
  unfold coordDeriv
  have hev : HasFDerivAt (fun ψ : ι → ℝ => ψ x) (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) x) φ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) x).hasFDerivAt
  have hcomp := (hasDerivAt_wickPoly d v (φ x)).comp_hasFDerivAt φ hev
  change fderiv ℝ (wickPoly d v ∘ fun ψ : ι → ℝ => ψ x) φ (Pi.single y 1) = _
  rw [hcomp.fderiv]
  simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  by_cases h : y = x
  · subst h; simp
  · rw [if_neg h, Pi.single_eq_of_ne (Ne.symm h), mul_zero]

theorem isSmoothPoly_wickPoly_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (d : ℕ) (v : ℝ) (x : ι) :
    IsSmoothPoly (fun φ : ι → ℝ => wickPoly d v (φ x)) := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    match d with
    | 0 => exact isSmoothPoly_const 1
    | 1 => exact isSmoothPoly_eval x
    | n + 2 =>
      have hfn : (fun φ : ι → ℝ => wickPoly (n + 2) v (φ x)) =
          fun φ => φ x * wickPoly (n + 1) v (φ x) + (-(((n + 1 : ℕ) : ℝ) * v)) * wickPoly n v (φ x) :=
        funext fun φ => by simp [wickPoly]; ring
      rw [hfn]
      exact ((isSmoothPoly_eval x).mul (ih (n + 1) (by omega))).add
        ((ih n (by omega)).const_mul _)

/-! ### 2. Leg-Indexed Wick Product and One-Step Stein Reduction -/

/-- Number of legs in `Fin L` attached to vertex `v : Fin V`. -/
def legDeg {L V : ℕ} (vert : Fin L → Fin V) (v : Fin V) : ℕ :=
  (Finset.univ.filter fun a : Fin L => vert a = v).card

/-- Order-preserving embedding `Fin m ↪o Fin (m + 2)` omitting `0` and `j` (`j ≠ 0`). -/
def delTwoEmb {m : ℕ} (j : Fin (m + 2)) (hj : j ≠ 0) : Fin m ↪o Fin (m + 2) :=
  (Fin.succAboveOrderEmb (j.pred hj)).trans (Fin.succAboveOrderEmb (0 : Fin (m + 2)))

theorem delTwoEmb_eq_delPairEmb {k : ℕ} (j : Fin (2 * (k + 1))) (hj : j ≠ 0) :
    delTwoEmb j hj = delPairEmb j hj := rfl

private theorem legDeg_delTwoEmb {m V : ℕ} (vert : Fin (m + 2) → Fin V)
    {j : Fin (m + 2)} (hj : j ≠ 0) (hne : vert 0 ≠ vert j) (v : Fin V) :
    legDeg (fun a : Fin m => vert (delTwoEmb j hj a)) v =
      if v = vert 0 then legDeg vert v - 1
      else if v = vert j then legDeg vert v - 1
      else legDeg vert v := by
  have himg_eq : Finset.univ.image (delTwoEmb j hj) = (Finset.univ.erase (0 : Fin (m + 2))).erase j := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨?_, ?_⟩
      · intro h
        have : ((j.pred hj).succAbove a).succ = j := h
        exact Fin.succAbove_ne (j.pred hj) a (Fin.succ_injective _ (this.trans (Fin.succ_pred j hj).symm))
      · exact Fin.succ_ne_zero _
    · rintro ⟨hxj, hx0⟩
      have hne_p : x.pred hx0 ≠ j.pred hj := fun h => hxj (by rw [← Fin.succ_pred x hx0, ← Fin.succ_pred j hj, h])
      obtain ⟨a, ha⟩ := Fin.exists_succAbove_eq hne_p
      exact ⟨a, by simp [delTwoEmb, ha, Fin.succ_pred]⟩
  have hcard_eq : legDeg (fun a : Fin m => vert (delTwoEmb j hj a)) v =
      (((Finset.univ.erase (0 : Fin (m + 2))).erase j).filter fun x => vert x = v).card := by
    unfold legDeg
    rw [← Finset.card_image_of_injective _ (delTwoEmb j hj).injective]
    congr 1; ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ha, rfl⟩
      have hx : delTwoEmb j hj a ∈ (Finset.univ.erase (0 : Fin (m + 2))).erase j := by
        rw [← himg_eq]; exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
      exact ⟨hx, ha⟩
    · rintro ⟨hx, hv⟩
      rw [← himg_eq, Finset.mem_image] at hx
      obtain ⟨a, _, rfl⟩ := hx
      exact ⟨a, hv, rfl⟩
  rw [hcard_eq]
  have hfilt_er : (((Finset.univ.erase (0 : Fin (m + 2))).erase j).filter fun x => vert x = v) =
      (((Finset.univ.filter fun x => vert x = v).erase 0).erase j) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]; tauto
  rw [hfilt_er]
  by_cases hv0 : v = vert 0
  · subst hv0; rw [if_pos rfl]
    have h0m : (0 : Fin (m + 2)) ∈ Finset.univ.filter (fun x : Fin (m + 2) => vert x = vert 0) := by simp
    have hjm : j ∉ (Finset.univ.filter (fun x : Fin (m + 2) => vert x = vert 0)).erase 0 := by
      simp [hne.symm]
    rw [Finset.erase_eq_of_notMem hjm, Finset.card_erase_of_mem h0m]; rfl
  · by_cases hvj : v = vert j
    · subst hvj; rw [if_neg hv0, if_pos rfl]
      have h0m : (0 : Fin (m + 2)) ∉ Finset.univ.filter (fun x : Fin (m + 2) => vert x = vert j) := by
        simp [hne]
      have hjm : j ∈ Finset.univ.filter (fun x : Fin (m + 2) => vert x = vert j) := by simp
      rw [Finset.erase_eq_of_notMem h0m, Finset.card_erase_of_mem hjm]; rfl
    · rw [if_neg hv0, if_neg hvj]
      have h0m : (0 : Fin (m + 2)) ∉ Finset.univ.filter (fun x : Fin (m + 2) => vert x = v) := by
        simp [Ne.symm hv0]
      have hjm : j ∉ Finset.univ.filter (fun x : Fin (m + 2) => vert x = v) := by
        simp [Ne.symm hvj]
      rw [Finset.erase_eq_of_notMem h0m, Finset.erase_eq_of_notMem hjm]; rfl

/-- Exact one-step loopless Wick reduction for `m + 2` legs: self-contractions at `vert 0`
cancel identically against the Hermite recurrence. -/
theorem gaussianMeasureOfCov_wick_step {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (hC : C.PosSemidef) {V m : ℕ}
    (site : Fin V → ι) (vert : Fin (m + 2) → Fin V) :
    ∫ φ, (∏ v : Fin V, wickPoly (legDeg vert v) (C (site v) (site v)) (φ (site v)))
        ∂gaussianMeasureOfCov C hC =
      ∑ j : Fin (m + 2), if hj : j ≠ 0 ∧ vert 0 ≠ vert j then
        C (site (vert 0)) (site (vert j)) *
          ∫ φ, (∏ v : Fin V, wickPoly (legDeg (fun a : Fin m => vert (delTwoEmb j hj.1 a)) v)
              (C (site v) (site v)) (φ (site v)))
            ∂gaussianMeasureOfCov C hC
      else 0 := by
  set v₀ : Fin V := vert 0
  set x₀ : ι := site v₀
  have hdeg0_pos : 1 ≤ legDeg vert v₀ :=
    Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  set d₀ : ℕ := legDeg vert v₀ - 1
  have hd₀_eq : legDeg vert v₀ = d₀ + 1 := (Nat.sub_add_cancel hdeg0_pos).symm
  let G : (ι → ℝ) → ℝ := fun φ =>
    wickPoly d₀ (C x₀ x₀) (φ x₀) *
      ∏ v ∈ Finset.univ.erase v₀, wickPoly (legDeg vert v) (C (site v) (site v)) (φ (site v))
  let H : (ι → ℝ) → ℝ := fun φ =>
    wickPoly (d₀ - 1) (C x₀ x₀) (φ x₀) *
      ∏ v ∈ Finset.univ.erase v₀, wickPoly (legDeg vert v) (C (site v) (site v)) (φ (site v))
  have hG_sp : IsSmoothPoly G :=
    (isSmoothPoly_wickPoly_eval d₀ (C x₀ x₀) x₀).mul
      (IsSmoothPoly.finsetProd (Finset.univ.erase v₀) fun v _ =>
        isSmoothPoly_wickPoly_eval (legDeg vert v) (C (site v) (site v)) (site v))
  have hH_sp : IsSmoothPoly H :=
    (isSmoothPoly_wickPoly_eval (d₀ - 1) (C x₀ x₀) x₀).mul
      (IsSmoothPoly.finsetProd (Finset.univ.erase v₀) fun v _ =>
        isSmoothPoly_wickPoly_eval (legDeg vert v) (C (site v) (site v)) (site v))
  have hrec_fun : (fun φ : ι → ℝ => ∏ v : Fin V, wickPoly (legDeg vert v) (C (site v) (site v)) (φ (site v))) =
      fun φ => φ x₀ * G φ - ((d₀ : ℝ) * C x₀ x₀) * H φ := funext fun φ => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀), hd₀_eq, wickPoly_recurrence]
    dsimp only [G, H, x₀]; ring
  have hI_xG : Integrable (fun φ : ι → ℝ => φ x₀ * G φ) (gaussianMeasureOfCov C hC) := by
    have hsp := (isSmoothPoly_wickPoly_eval 1 0 x₀).mul hG_sp
    have heq : (fun φ : ι → ℝ => wickPoly 1 0 (φ x₀) * G φ) = fun φ => φ x₀ * G φ := rfl
    rw [← heq]; exact HasPolyBound.integrable (hsp.contDiff 0).continuous hsp.hasPolyBound C hC
  have hI_H : Integrable (fun φ : ι → ℝ => ((d₀ : ℝ) * C x₀ x₀) * H φ) (gaussianMeasureOfCov C hC) :=
    (HasPolyBound.integrable (hH_sp.contDiff 0).continuous hH_sp.hasPolyBound C hC).const_mul _
  have hstein := gaussianMeasureOfCov_stein_ibp C hC (hG_sp.contDiff 1) hG_sp.hasPolyBound
    (fun y => (hG_sp.deriv y).hasPolyBound) x₀
  -- Differentiate `G` via product rule: `v₀` term cancels `-(d₀ * C x₀ x₀) * H`!
  have hcd_G : ∀ (y : ι) (φ : ι → ℝ), coordDeriv y G φ =
      (if y = x₀ then (d₀ : ℝ) * H φ else 0) +
      ∑ v ∈ Finset.univ.erase v₀,
        if y = site v then
          (legDeg vert v : ℝ) *
            (wickPoly d₀ (C x₀ x₀) (φ x₀) *
              wickPoly (legDeg vert v - 1) (C (site v) (site v)) (φ (site v)) *
              ∏ u ∈ (Finset.univ.erase v₀).erase v,
                wickPoly (legDeg vert u) (C (site u) (site u)) (φ (site u)))
        else 0 := fun y φ => by
    have h1d : DifferentiableAt ℝ (fun ψ : ι → ℝ => wickPoly d₀ (C x₀ x₀) (ψ x₀)) φ :=
      ((isSmoothPoly_wickPoly_eval d₀ (C x₀ x₀) x₀).contDiff 1).differentiable (by decide) φ
    have h2d : DifferentiableAt ℝ (fun ψ : ι → ℝ =>
        ∏ v ∈ Finset.univ.erase v₀, wickPoly (legDeg vert v) (C (site v) (site v)) (ψ (site v))) φ :=
      ((IsSmoothPoly.finsetProd (Finset.univ.erase v₀) fun v _ =>
        isSmoothPoly_wickPoly_eval (legDeg vert v) (C (site v) (site v)) (site v)).contDiff 1).differentiable (by decide) φ
    dsimp only [G]
    rw [coordDeriv_mul h1d h2d, coordDeriv_wickPoly_eval,
      coordDeriv_finsetProd (Finset.univ.erase v₀) _ y φ (fun v _ =>
        ((isSmoothPoly_wickPoly_eval (legDeg vert v) (C (site v) (site v)) (site v)).contDiff 1).differentiable (by decide) φ),
      Finset.mul_sum]
    congr 1
    · by_cases hy : y = x₀ <;> simp [hy, H, mul_assoc]
    · refine Finset.sum_congr rfl fun v _ => ?_
      rw [coordDeriv_wickPoly_eval]
      by_cases hy : y = site v <;> simp [hy]; ring
  -- Integrate `∑ y, C x₀ y * coordDeriv y G φ` and cancel the `v₀` self-contraction
  have hterm_sp : ∀ v ∈ Finset.univ.erase v₀, IsSmoothPoly (fun φ : ι → ℝ =>
      wickPoly d₀ (C x₀ x₀) (φ x₀) *
        wickPoly (legDeg vert v - 1) (C (site v) (site v)) (φ (site v)) *
        ∏ u ∈ (Finset.univ.erase v₀).erase v,
          wickPoly (legDeg vert u) (C (site u) (site u)) (φ (site u))) := fun v _ =>
    ((isSmoothPoly_wickPoly_eval d₀ (C x₀ x₀) x₀).mul
      (isSmoothPoly_wickPoly_eval (legDeg vert v - 1) (C (site v) (site v)) (site v))).mul
      (IsSmoothPoly.finsetProd ((Finset.univ.erase v₀).erase v) fun u _ =>
        isSmoothPoly_wickPoly_eval (legDeg vert u) (C (site u) (site u)) (site u))
  have hstein_eval : (∑ y : ι, C x₀ y * ∫ φ, coordDeriv y G φ ∂gaussianMeasureOfCov C hC) =
      ((d₀ : ℝ) * C x₀ x₀) * (∫ φ, H φ ∂gaussianMeasureOfCov C hC) +
      ∑ v ∈ Finset.univ.erase v₀, C x₀ (site v) * (legDeg vert v : ℝ) *
        ∫ φ, (wickPoly d₀ (C x₀ x₀) (φ x₀) *
          wickPoly (legDeg vert v - 1) (C (site v) (site v)) (φ (site v)) *
          ∏ u ∈ (Finset.univ.erase v₀).erase v,
            wickPoly (legDeg vert u) (C (site u) (site u)) (φ (site u)))
          ∂gaussianMeasureOfCov C hC := by
    have hint_y : ∀ y : ι, ∫ φ, coordDeriv y G φ ∂gaussianMeasureOfCov C hC =
        (if y = x₀ then (d₀ : ℝ) * ∫ φ, H φ ∂gaussianMeasureOfCov C hC else 0) +
        ∑ v ∈ Finset.univ.erase v₀, if y = site v then
          (legDeg vert v : ℝ) * ∫ φ, (wickPoly d₀ (C x₀ x₀) (φ x₀) *
            wickPoly (legDeg vert v - 1) (C (site v) (site v)) (φ (site v)) *
            ∏ u ∈ (Finset.univ.erase v₀).erase v,
              wickPoly (legDeg vert u) (C (site u) (site u)) (φ (site u)))
            ∂gaussianMeasureOfCov C hC
        else 0 := fun y => by
      simp_rw [hcd_G y]
      have h1i : Integrable (fun φ => if y = x₀ then (d₀ : ℝ) * H φ else 0) (gaussianMeasureOfCov C hC) := by
        by_cases hy : y = x₀
        · simp_rw [if_pos hy]
          exact (HasPolyBound.integrable (hH_sp.contDiff 0).continuous hH_sp.hasPolyBound C hC).const_mul _
        · simp_rw [if_neg hy]; exact integrable_zero _ _ _
      have h2i : ∀ v ∈ Finset.univ.erase v₀, Integrable (fun φ => if y = site v then
            (legDeg vert v : ℝ) * (wickPoly d₀ (C x₀ x₀) (φ x₀) *
              wickPoly (legDeg vert v - 1) (C (site v) (site v)) (φ (site v)) *
              ∏ u ∈ (Finset.univ.erase v₀).erase v,
                wickPoly (legDeg vert u) (C (site u) (site u)) (φ (site u)))
            else 0) (gaussianMeasureOfCov C hC) := fun v hv => by
        by_cases hy : y = site v
        · simp_rw [if_pos hy]
          have hsp := hterm_sp v hv
          exact (HasPolyBound.integrable (hsp.contDiff 0).continuous hsp.hasPolyBound C hC).const_mul _
        · simp_rw [if_neg hy]; exact integrable_zero _ _ _
      rw [integral_add h1i (integrable_finsetSum _ h2i), integral_finsetSum _ h2i]
      congr 1
      · by_cases hy : y = x₀
        · simp_rw [if_pos hy]; exact integral_const_mul _ _
        · simp_rw [if_neg hy]; exact integral_zero _ _
      · refine Finset.sum_congr rfl fun v _ => ?_
        by_cases hy : y = site v
        · simp_rw [if_pos hy]; exact integral_const_mul _ _
        · simp_rw [if_neg hy]; exact integral_zero _ _
    simp_rw [hint_y, mul_add, Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single x₀ (fun y _ hy => by simp [hy]) (fun h => absurd (Finset.mem_univ x₀) h)]
      simp only [↓reduceIte]; ring
    · simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun v _ => ?_
      rw [Finset.sum_eq_single (site v) (fun y _ hy => by simp [hy]) (fun h => absurd (Finset.mem_univ _) h)]
      simp only [↓reduceIte]; ring
  rw [hrec_fun, integral_sub hI_xG hI_H, integral_const_mul, hstein, hstein_eval, add_sub_cancel_left]
  -- Match `∑ v ≠ v₀, C x₀ (site v) * (legDeg vert v) * I_v` to `∑ j, if j ≠ 0 ∧ v₀ ≠ vert j`
  have hprod_del : ∀ (j : Fin (m + 2)) (hj : j ≠ 0) (hne : v₀ ≠ vert j) (φ : ι → ℝ),
      (∏ v : Fin V, wickPoly (legDeg (fun a : Fin m => vert (delTwoEmb j hj a)) v)
          (C (site v) (site v)) (φ (site v))) =
      wickPoly d₀ (C x₀ x₀) (φ x₀) *
        wickPoly (legDeg vert (vert j) - 1) (C (site (vert j)) (site (vert j))) (φ (site (vert j))) *
        ∏ u ∈ (Finset.univ.erase v₀).erase (vert j),
          wickPoly (legDeg vert u) (C (site u) (site u)) (φ (site u)) := fun j hj hne φ => by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀),
      ← Finset.mul_prod_erase (Finset.univ.erase v₀) _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩),
      ← mul_assoc]
    congr 1
    · congr 1
      · rw [legDeg_delTwoEmb vert hj hne v₀, if_pos rfl]
      · rw [legDeg_delTwoEmb vert hj hne (vert j), if_neg hne.symm, if_pos rfl]
    · refine Finset.prod_congr rfl fun u hu => ?_
      have hu1 : u ≠ vert j := (Finset.mem_erase.mp hu).1
      have hu0 : u ≠ v₀ := (Finset.mem_erase.mp (Finset.mem_erase.mp hu).2).1
      rw [legDeg_delTwoEmb vert hj hne u, if_neg hu0, if_neg hu1]
  have hrhs_fib : (∑ j : Fin (m + 2), if hj : j ≠ 0 ∧ v₀ ≠ vert j then
        C x₀ (site (vert j)) *
          ∫ φ, (∏ v : Fin V, wickPoly (legDeg (fun a : Fin m => vert (delTwoEmb j hj.1 a)) v)
              (C (site v) (site v)) (φ (site v)))
            ∂gaussianMeasureOfCov C hC
      else 0) =
      ∑ v ∈ Finset.univ.erase v₀, C x₀ (site v) * (legDeg vert v : ℝ) *
        ∫ φ, (wickPoly d₀ (C x₀ x₀) (φ x₀) *
          wickPoly (legDeg vert v - 1) (C (site v) (site v)) (φ (site v)) *
          ∏ u ∈ (Finset.univ.erase v₀).erase v,
            wickPoly (legDeg vert u) (C (site u) (site u)) (φ (site u)))
          ∂gaussianMeasureOfCov C hC := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := vert) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ v₀)]
    have hv0_zero : (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => vert j = v₀),
        if hj : j ≠ 0 ∧ v₀ ≠ vert j then
          C x₀ (site (vert j)) *
            ∫ φ, (∏ v : Fin V, wickPoly (legDeg (fun a : Fin m => vert (delTwoEmb j hj.1 a)) v)
                (C (site v) (site v)) (φ (site v)))
              ∂gaussianMeasureOfCov C hC
        else 0) = 0 := Finset.sum_eq_zero fun j hj => by
      have hveq : vert j = v₀ := (Finset.mem_filter.mp hj).2
      rw [dif_neg (fun h => h.2 hveq.symm)]
    rw [hv0_zero, zero_add]
    refine Finset.sum_congr rfl fun v hv => ?_
    have hvv₀ : v ≠ v₀ := (Finset.mem_erase.mp hv).1
    have hterm_eq : ∀ j ∈ Finset.univ.filter (fun j : Fin (m + 2) => vert j = v),
        (if hj : j ≠ 0 ∧ v₀ ≠ vert j then
          C x₀ (site (vert j)) *
            ∫ φ, (∏ u : Fin V, wickPoly (legDeg (fun a : Fin m => vert (delTwoEmb j hj.1 a)) u)
                (C (site u) (site u)) (φ (site u)))
              ∂gaussianMeasureOfCov C hC
        else 0) =
        C x₀ (site v) *
          ∫ φ, (wickPoly d₀ (C x₀ x₀) (φ x₀) *
            wickPoly (legDeg vert v - 1) (C (site v) (site v)) (φ (site v)) *
            ∏ u ∈ (Finset.univ.erase v₀).erase v,
              wickPoly (legDeg vert u) (C (site u) (site u)) (φ (site u)))
            ∂gaussianMeasureOfCov C hC := fun j hj => by
      have hveq : vert j = v := (Finset.mem_filter.mp hj).2
      have hj0 : j ≠ 0 := fun h => hvv₀ (hveq.symm.trans (by rw [h]))
      have hne : v₀ ≠ vert j := by rw [hveq]; exact hvv₀.symm
      rw [dif_pos ⟨hj0, hne⟩]
      simp_rw [hprod_del j hj0 hne, hveq]
    rw [Finset.sum_congr rfl hterm_eq, Finset.sum_const, nsmul_eq_mul]
    change (legDeg vert v : ℝ) * (C x₀ (site v) * _) = C x₀ (site v) * (legDeg vert v : ℝ) * _
    ring
  exact hrhs_fib.symm

/-! ### 3. Multivariate Loopless Gaussian Wick Theorem -/

/-- **Loopless Gaussian Wick Theorem (even leg count `2 k`):**
for any PSD covariance `C`, `V` vertices at sites `site`, and `2 k` legs assigned to vertices
`vert : Fin (2 * k) → Fin V`, the Gaussian expectation of the product of Wick polynomials equals
the sum of `matchingWeight` over all loopless perfect matchings (`vert a ≠ vert (σ a)`). -/
theorem gaussianMeasureOfCov_wick_prod_even {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (hC : C.PosSemidef) {V : ℕ} (site : Fin V → ι) :
    ∀ (k : ℕ) (vert : Fin (2 * k) → Fin V),
      ∫ φ, (∏ v : Fin V, wickPoly (legDeg vert v) (C (site v) (site v)) (φ (site v)))
          ∂gaussianMeasureOfCov C hC =
        ∑ σ ∈ Finset.univ.filter (fun σ : FPFInvolution k => ∀ a, vert a ≠ vert (σ.1 a)),
          matchingWeight (fun a b => C (site (vert a)) (site (vert b))) σ
  | 0, vert => by
    have hdeg0 : ∀ v : Fin V, legDeg vert v = 0 := fun v => by
      unfold legDeg; exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun a _ => Fin.elim0 a)
    simp_rw [hdeg0, wickPoly_zero, Finset.prod_const_one]
    have hcard : (Finset.univ.filter (fun σ : FPFInvolution 0 => ∀ a, vert a ≠ vert (σ.1 a))).card = 1 := by
      have : Unique (FPFInvolution 0) :=
        { default := ⟨Equiv.refl _, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
          uniq := fun σ => Subtype.ext (Equiv.ext fun i => Fin.elim0 i) }
      have hfilt : Finset.univ.filter (fun σ : FPFInvolution 0 => ∀ a, vert a ≠ vert (σ.1 a)) = Finset.univ :=
        Finset.filter_true_of_mem fun _ _ a => Fin.elim0 a
      rw [hfilt, Finset.card_univ]; exact Fintype.card_unique
    simp_rw [matchingWeight_zero]
    rw [Finset.sum_const, hcard]
    simp
  | k + 1, vert => by
    rw [gaussianMeasureOfCov_wick_step C hC site vert,
      sum_matchingWeight_filter_succ (P := fun a b => vert a ≠ vert b) (fun _ _ h => h.symm)]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with hj
    · congr 1
      exact gaussianMeasureOfCov_wick_prod_even C hC site k (fun a => vert (delPairEmb j hj.1 a))
    · rfl

/-- **Loopless Gaussian Wick Theorem (odd leg count `2 k + 1`):** vanishes identically. -/
theorem gaussianMeasureOfCov_wick_prod_odd {ι : Type*} [Fintype ι] [DecidableEq ι]
    (C : Matrix ι ι ℝ) (hC : C.PosSemidef) {V : ℕ} (site : Fin V → ι) :
    ∀ (k : ℕ) (vert : Fin (2 * k + 1) → Fin V),
      ∫ φ, (∏ v : Fin V, wickPoly (legDeg vert v) (C (site v) (site v)) (φ (site v)))
          ∂gaussianMeasureOfCov C hC = 0
  | 0, vert => by
    set v₀ : Fin V := vert 0
    have hdeg_v₀ : legDeg vert v₀ = 1 := by
      unfold legDeg
      have : Finset.univ.filter (fun a : Fin 1 => vert a = v₀) = {0} := by
        ext a; simp [Fin.eq_zero a, v₀]
      rw [this, Finset.card_singleton]
    have hdeg_ne : ∀ v : Fin V, v ≠ v₀ → legDeg vert v = 0 := fun v hv => by
      unfold legDeg
      exact Finset.card_eq_zero.mpr (Finset.eq_empty_of_forall_notMem fun a ha =>
        hv ((Finset.mem_filter.mp ha).2.symm.trans (by rw [Fin.eq_zero a])))
    have hfn : (fun φ : ι → ℝ => ∏ v : Fin V, wickPoly (legDeg vert v) (C (site v) (site v)) (φ (site v))) =
        fun φ => φ (site v₀) * (1 : ℝ) := funext fun φ => by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v₀), hdeg_v₀, wickPoly_one]
      have hrest : (∏ v ∈ Finset.univ.erase v₀, wickPoly (legDeg vert v) (C (site v) (site v)) (φ (site v))) = 1 :=
        Finset.prod_eq_one fun v hv => by rw [hdeg_ne v (Finset.mem_erase.mp hv).1, wickPoly_zero]
      rw [hrest]
    rw [hfn, gaussianMeasureOfCov_stein_ibp C hC contDiff_const (isSmoothPoly_const 1).hasPolyBound
      (fun _ => ((isSmoothPoly_const 1).deriv _).hasPolyBound) (site v₀)]
    exact Finset.sum_eq_zero fun y _ => by
      have hcd : coordDeriv y (fun _ : ι → ℝ => (1 : ℝ)) = fun _ => 0 :=
        funext fun φ => by unfold coordDeriv; simp
      rw [hcd, integral_zero, mul_zero]
  | k + 1, vert => by
    rw [gaussianMeasureOfCov_wick_step (m := 2 * k + 1) C hC site vert]
    refine Finset.sum_eq_zero fun j _ => ?_
    split_ifs with hj
    · rw [gaussianMeasureOfCov_wick_prod_odd C hC site k (fun a => vert (delTwoEmb j hj.1 a)), mul_zero]
    · rfl

/-! ### 4. Variance-Shift Identities for `W_0, W_1, W_2, W_3, W_4` -/

theorem wickPoly_shift_0 (v h t : ℝ) : wickPoly 0 (v + h) t = wickPoly 0 v t := rfl
theorem wickPoly_shift_1 (v h t : ℝ) : wickPoly 1 (v + h) t = wickPoly 1 v t := rfl
theorem wickPoly_shift_2 (v h t : ℝ) : wickPoly 2 (v + h) t = wickPoly 2 v t - h := by
  simp [wickPoly_two]; ring
theorem wickPoly_shift_3 (v h t : ℝ) :
    wickPoly 3 (v + h) t = wickPoly 3 v t - 3 * h * wickPoly 1 v t := by
  simp [wickPoly_three, wickPoly_one]; ring
theorem wickPoly_shift_4 (v h t : ℝ) :
    wickPoly 4 (v + h) t = wickPoly 4 v t - 6 * h * wickPoly 2 v t + 3 * h ^ 2 := by
  simp [wickPoly_four, wickPoly_two]; ring

/-- `r`-th derivative of `t ↦ wickPoly 4 c t` (vanishes identically for `r ≥ 5`). -/
def wick4Deriv : ℕ → ℝ → ℝ → ℝ
  | 0, c, t => wickPoly 4 c t
  | 1, c, t => 4 * wickPoly 3 c t
  | 2, c, t => 12 * wickPoly 2 c t
  | 3, c, t => 24 * wickPoly 1 c t
  | 4, _, _ => 24
  | _ + 5, _, _ => 0

theorem hasDerivAt_wick4Deriv (r : ℕ) (c t : ℝ) :
    HasDerivAt (wick4Deriv r c) (wick4Deriv (r + 1) c t) t := by
  match r with
  | 0 =>
    change HasDerivAt (wickPoly 4 c) (4 * wickPoly 3 c t) t
    simpa using hasDerivAt_wickPoly 4 c t
  | 1 =>
    have h := (hasDerivAt_wickPoly 3 c t).const_mul (4 : ℝ)
    have hEq : (4 : ℝ) * ((3 : ℕ) * wickPoly (3 - 1) c t) = 12 * wickPoly 2 c t := by push_cast; ring
    rw [hEq] at h; exact h
  | 2 =>
    have h := (hasDerivAt_wickPoly 2 c t).const_mul (12 : ℝ)
    have hEq : (12 : ℝ) * ((2 : ℕ) * wickPoly (2 - 1) c t) = 24 * wickPoly 1 c t := by push_cast; ring
    rw [hEq] at h; exact h
  | 3 =>
    have h := (hasDerivAt_wickPoly 1 c t).const_mul (24 : ℝ)
    have hEq : (24 : ℝ) * ((1 : ℕ) * wickPoly (1 - 1) c t) = 24 := by norm_num [wickPoly_zero]
    rw [hEq] at h; exact h
  | 4 =>
    change HasDerivAt (fun _ => (24 : ℝ)) 0 t
    exact hasDerivAt_const t (24 : ℝ)
  | _ + 5 =>
    change HasDerivAt (fun _ => (0 : ℝ)) 0 t
    exact hasDerivAt_const t (0 : ℝ)

theorem coordDeriv_wick4Deriv_eval {ι : Type*} [Fintype ι] [DecidableEq ι]
    (r : ℕ) (c : ℝ) (x y : ι) (φ : ι → ℝ) :
    coordDeriv y (fun ψ : ι → ℝ => wick4Deriv r c (ψ x)) φ =
      if y = x then wick4Deriv (r + 1) c (φ x) else 0 := by
  unfold coordDeriv
  have hev : HasFDerivAt (fun ψ : ι → ℝ => ψ x)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) x) φ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) x).hasFDerivAt
  have hcomp := (hasDerivAt_wick4Deriv r c (φ x)).comp_hasFDerivAt φ hev
  change fderiv ℝ (wick4Deriv r c ∘ fun ψ : ι → ℝ => ψ x) φ (Pi.single y 1) = _
  rw [hcomp.fderiv]
  simp only [smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  by_cases h : y = x
  · subst h; simp
  · rw [if_neg h, Pi.single_eq_of_ne (Ne.symm h), mul_zero]

theorem differentiableAt_wick4Deriv_eval {ι : Type*} [Fintype ι]
    (r : ℕ) (c : ℝ) (x : ι) (φ : ι → ℝ) :
    DifferentiableAt ℝ (fun ψ : ι → ℝ => wick4Deriv r c (ψ x)) φ := by
  have hev : HasFDerivAt (fun ψ : ι → ℝ => ψ x)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) x) φ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) x).hasFDerivAt
  exact ((hasDerivAt_wick4Deriv r c (φ x)).comp_hasFDerivAt φ hev).differentiableAt

/-- Coefficient of the `b`-th shifted Wick term (`b = false` unshifted, `b = true` shifted by `h`). -/
def shiftCoeff : ℕ → Bool → ℝ
  | 1, false => 4
  | 1, true => -12
  | 2, false => 12
  | 2, true => -12
  | 3, false => 24
  | 4, false => 24
  | _, _ => 0

/-- Remaining Wick degree of the `b`-th shifted term (`1 ≤ r ≤ 4`). -/
def shiftWickDeg (r : ℕ) (b : Bool) : ℕ :=
  match r, b with
  | 1, false => 3
  | 1, true => 1
  | 2, false => 2
  | 2, true => 0
  | 3, false => 1
  | _, _ => 0

/-- Power of `h` (`0` or `1`) in the `b`-th shifted term (`1 ≤ r ≤ 4`). -/
def shiftHPow (r : ℕ) (b : Bool) : ℕ :=
  match r, b with
  | 1, true => 1
  | 2, true => 1
  | _, _ => 0

theorem abs_shiftCoeff_le (r : ℕ) (b : Bool) : |shiftCoeff r b| ≤ 24 := by
  unfold shiftCoeff; split <;> norm_num

theorem shift_total_deg_le_four {r : ℕ} (hr1 : 1 ≤ r) (hr4 : r ≤ 4) (b : Bool) :
    r + shiftWickDeg r b + shiftHPow r b ≤ 4 := by
  interval_cases r <;> cases b <;> decide

theorem wick4Deriv_shift_split {r : ℕ} (hr1 : 1 ≤ r) (hr4 : r ≤ 4) (v h t : ℝ) :
    wick4Deriv r (v + h) t =
      ∑ b : Bool, shiftCoeff r b * h ^ shiftHPow r b * wickPoly (shiftWickDeg r b) v t := by
  interval_cases r <;>
    simp [wick4Deriv, shiftCoeff, shiftWickDeg, shiftHPow,
      wickPoly_shift_3, wickPoly_shift_2, wickPoly_shift_1, wickPoly_zero] <;> ring

end

end SymmetryPhysics.QFT2D.Phi42D
