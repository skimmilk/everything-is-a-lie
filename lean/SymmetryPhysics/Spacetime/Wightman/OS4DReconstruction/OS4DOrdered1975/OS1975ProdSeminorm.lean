/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAxioms

/-!
# Exact Product-Schwartz Seminorm Lower and Upper Bounds

Establishes the two complementary quantitative seminorm estimates for tensor-product Schwartz
functions `prodSchwartz f : SchwartzConfig n` (`f : Fin n → TestFn4D`):

1. **Exact Lower Bound (`prod_seminorm_le_seminorm_prodSchwartz`):**
   For every `k l : Fin n → ℕ`,
   `∏ i : Fin n, SchwartzMap.seminorm ℂ (k i) (l i) (f i) ≤ SchwartzMap.seminorm ℂ (∑ i, k i) (∑ i, l i) (prodSchwartz f)`.
   This directly yields `prod_sum_seminorm_le_sum_seminorm_prodSchwartz` showing that a per-factor
   seminorm bound of order `s` implies a total-order Schwartz seminorm bound of order `s * n`.
2. **Exact Multi-Index Upper Bound (`seminorm_prodSchwartz_le_sum`):**
   For every `n K L : ℕ` (`0 < n`),
   `SchwartzMap.seminorm ℂ K L (prodSchwartz f) ≤ ∑ j₀ : Fin n, ∑ μ : Fin L → Fin n, ∏ i : Fin n, SchwartzMap.seminorm ℂ (if i = j₀ then K else 0) (Finset.univ.filter (fun r => μ r = i)).card (f i)`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical

noncomputable section

/-! ### Section 1: Lower Bound via Coordinate-Axis `iteratedFDeriv` Evaluation -/

/-- For smooth `φ : E → ℂ`, peeling off the last argument of `iteratedFDeriv ℝ (k + 1) φ z`. -/
private lemma iteratedFDeriv_succ_apply_eval_last {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {φ : E → ℂ} (hφ : ContDiff ℝ (⊤ : ℕ∞) φ) (k : ℕ) (z : E) (w : Fin (k + 1) → E) :
    iteratedFDeriv ℝ (k + 1) φ z w =
      iteratedFDeriv ℝ k (fun y => fderiv ℝ φ y (w (Fin.last k))) z (Fin.init w) := by
  rw [iteratedFDeriv_succ_apply_right]
  let ev : (E →L[ℝ] ℂ) →L[ℝ] ℂ := ContinuousLinearMap.apply ℝ ℂ (w (Fin.last k))
  have hfd : ContDiff ℝ (⊤ : ℕ∞) (fderiv ℝ φ) := hφ.fderiv_right (by simp)
  have hcomp := ev.iteratedFDeriv_comp_left (f := fderiv ℝ φ) (n := k) (x := z)
    (hfd.contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)) (i := k) le_rfl
  exact (congr_arg (fun L => L (Fin.init w)) hcomp).symm

/-- Directional derivative of `x ↦ g₁ (x 0) * g₂ (x ∘ Fin.succ)` along `Fin.cons u 0`. -/
private lemma fderiv_prod_split_head {m : ℕ}
    {g₁ : Momentum → ℂ} (hg₁ : ContDiff ℝ (⊤ : ℕ∞) g₁)
    {g₂ : (Fin m → Momentum) → ℂ} (hg₂ : ContDiff ℝ (⊤ : ℕ∞) g₂)
    (y : Fin (m + 1) → Momentum) (u : Momentum) :
    fderiv ℝ (fun x : Fin (m + 1) → Momentum => g₁ (x 0) * g₂ (fun j => x j.succ)) y (Fin.cons u 0) =
      fderiv ℝ g₁ (y 0) u * g₂ (fun j => y j.succ) := by
  let P0 : (Fin (m + 1) → Momentum) →L[ℝ] Momentum :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => Momentum) 0
  let Ptail : (Fin (m + 1) → Momentum) →L[ℝ] (Fin m → Momentum) :=
    ContinuousLinearMap.pi fun j : Fin m =>
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => Momentum) j.succ
  have h1 : HasFDerivAt (fun x : Fin (m + 1) → Momentum => g₁ (x 0))
      ((fderiv ℝ g₁ (y 0)).comp P0) y :=
    ((hg₁.differentiable (by simp) (y 0)).hasFDerivAt).comp y P0.hasFDerivAt
  have h2 : HasFDerivAt (fun x : Fin (m + 1) → Momentum => g₂ (fun j => x j.succ))
      ((fderiv ℝ g₂ (Ptail y)).comp Ptail) y :=
    ((hg₂.differentiable (by simp) (Ptail y)).hasFDerivAt).comp y Ptail.hasFDerivAt
  have hmul : HasFDerivAt (fun x : Fin (m + 1) → Momentum => g₁ (x 0) * g₂ (fun j => x j.succ)) _ y :=
    h1.mul h2
  rw [hmul.fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, smul_eq_mul]
  have hP0 : P0 (Fin.cons u (0 : Fin m → Momentum)) = u := rfl
  have hPt : Ptail (Fin.cons u (0 : Fin m → Momentum)) = 0 := by
    ext j; simp [Ptail]
  rw [hP0, hPt, map_zero, mul_zero, zero_add, mul_comm]

/-- Evaluating `iteratedFDeriv` of `x ↦ g₁ (x 0) * g₂ (x ∘ Fin.succ)` along `l₂` tail vectors
followed by `l₁` head vectors yields the exact product of the factor `iteratedFDeriv` values. -/
private lemma iteratedFDeriv_prod_split {m l₁ l₂ : ℕ}
    {g₁ : Momentum → ℂ} (hg₁ : ContDiff ℝ (⊤ : ℕ∞) g₁)
    {g₂ : (Fin m → Momentum) → ℂ} (hg₂ : ContDiff ℝ (⊤ : ℕ∞) g₂)
    (x₀ : Momentum) (x' : Fin m → Momentum)
    (v₁ : Fin l₁ → Momentum) (v₂ : Fin l₂ → (Fin m → Momentum)) :
    iteratedFDeriv ℝ (l₂ + l₁)
        (fun x : Fin (m + 1) → Momentum => g₁ (x 0) * g₂ (fun j => x j.succ))
        (Fin.cons x₀ x')
        (Fin.append (fun r => Fin.cons 0 (v₂ r)) (fun r => Fin.cons (v₁ r) 0)) =
      iteratedFDeriv ℝ l₁ g₁ x₀ v₁ * iteratedFDeriv ℝ l₂ g₂ x' v₂ := by
  induction l₁ generalizing g₁ with
  | zero =>
    simp only [Nat.add_zero, iteratedFDeriv_zero_apply]
    have hvec : Fin.append (fun r : Fin l₂ => Fin.cons (α := fun _ => Momentum) (0 : Momentum) (v₂ r))
        (fun r : Fin 0 => Fin.cons (α := fun _ => Momentum) (v₁ r) (0 : Fin m → Momentum)) =
        fun r : Fin l₂ => Fin.cons (α := fun _ => Momentum) 0 (v₂ r) := by
      funext r
      have hr : r = Fin.castAdd 0 r := Fin.ext rfl
      conv_lhs => rw [hr]
      rw [Fin.append_left]
    rw [hvec]
    let e : (Fin m → Momentum) →L[ℝ] (Fin (m + 1) → Momentum) :=
      LinearMap.toContinuousLinearMap
        { toFun := fun y => Fin.cons (α := fun _ => Momentum) 0 y
          map_add' := fun a b => by ext k; refine Fin.cases ?_ ?_ k <;> simp
          map_smul' := fun c a => by ext k; refine Fin.cases ?_ ?_ k <;> simp }
    let F : (Fin (m + 1) → Momentum) → ℂ := fun x => g₁ (x 0) * g₂ (fun j => x j.succ)
    have hF_cd : ContDiff ℝ (⊤ : ℕ∞) F :=
      (hg₁.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => Momentum) 0).contDiff).mul
        (hg₂.comp (ContinuousLinearMap.pi fun j : Fin m =>
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => Momentum) j.succ).contDiff)
    have h1 := ContinuousLinearMap.iteratedFDeriv_comp_right e
      (f := fun z : Fin (m + 1) → Momentum => F (Fin.cons x₀ x' + z)) (n := l₂)
      ((hF_cd.comp (contDiff_const.add contDiff_id)).of_le (WithTop.coe_le_coe.mpr le_top)) (0 : Fin m → Momentum) (i := l₂) le_rfl
    have h1_apply := congr_arg (fun L => L v₂) h1
    simp only [ContinuousMultilinearMap.compContinuousLinearMap_apply] at h1_apply
    have hadd : iteratedFDeriv ℝ l₂ (fun z : Fin (m + 1) → Momentum => F (Fin.cons x₀ x' + z)) (e 0) =
        iteratedFDeriv ℝ l₂ F (Fin.cons x₀ x') := by
      rw [map_zero]
      simpa using iteratedFDeriv_comp_add_left l₂ (Fin.cons (α := fun _ => Momentum) x₀ x') (f := F) (0 : Fin (m + 1) → Momentum)
    rw [hadd] at h1_apply
    have hcomp : ((fun z : Fin (m + 1) → Momentum => F (Fin.cons x₀ x' + z)) ∘ e) =
        fun y => g₁ x₀ • g₂ (x' + y) := by
      funext y
      have h0 : (Fin.cons (α := fun _ => Momentum) x₀ x' + e y) 0 = x₀ := by simp [e]
      have hs : (fun j : Fin m => (Fin.cons (α := fun _ => Momentum) x₀ x' + e y) j.succ) = x' + y := by
        funext j; simp [e]
      change g₁ ((Fin.cons (α := fun _ => Momentum) x₀ x' + e y) 0) *
        g₂ (fun j => (Fin.cons (α := fun _ => Momentum) x₀ x' + e y) j.succ) = _
      rw [h0, hs, smul_eq_mul]
    rw [hcomp] at h1_apply
    have hsm : iteratedFDeriv ℝ l₂ (fun y : Fin m → Momentum => g₁ x₀ • g₂ (x' + y)) 0 v₂ =
        g₁ x₀ * iteratedFDeriv ℝ l₂ g₂ x' v₂ := by
      have hg2_at : ContDiffAt ℝ l₂ (fun y : Fin m → Momentum => g₂ (x' + y)) 0 :=
        (hg₂.comp (contDiff_const.add contDiff_id)).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top)
      have hcs := iteratedFDeriv_const_smul_apply (f := fun y : Fin m → Momentum => g₂ (x' + y))
        (a := g₁ x₀) (x := (0 : Fin m → Momentum)) hg2_at
      rw [show (fun y : Fin m → Momentum => g₁ x₀ • g₂ (x' + y)) =
          g₁ x₀ • (fun y : Fin m → Momentum => g₂ (x' + y)) from rfl, hcs,
        smul_apply, smul_eq_mul]
      congr 1
      simpa using congr_arg (fun L => L v₂) (iteratedFDeriv_comp_add_left (𝕜 := ℝ) l₂ x' (f := g₂) (0 : Fin m → Momentum))
    exact h1_apply.symm.trans hsm
  | succ l₁ ih =>
    let F : (Fin (m + 1) → Momentum) → ℂ := fun x => g₁ (x 0) * g₂ (fun j => x j.succ)
    have hF_cd : ContDiff ℝ (⊤ : ℕ∞) F :=
      (hg₁.comp (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => Momentum) 0).contDiff).mul
        (hg₂.comp (ContinuousLinearMap.pi fun j : Fin m =>
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => Momentum) j.succ).contDiff)
    change iteratedFDeriv ℝ ((l₂ + l₁) + 1) F (Fin.cons x₀ x') _ = _
    rw [iteratedFDeriv_succ_apply_eval_last hF_cd (l₂ + l₁) (Fin.cons x₀ x')]
    have hlast : Fin.append (fun r : Fin l₂ => Fin.cons (α := fun _ => Momentum) (0 : Momentum) (v₂ r))
        (fun r : Fin (l₁ + 1) => Fin.cons (α := fun _ => Momentum) (v₁ r) (0 : Fin m → Momentum)) (Fin.last (l₂ + l₁)) =
        Fin.cons (α := fun _ => Momentum) (v₁ (Fin.last l₁)) 0 := by
      have h : (Fin.last (l₂ + l₁) : Fin (l₂ + (l₁ + 1))) = Fin.natAdd l₂ (Fin.last l₁) :=
        Fin.ext (by simp)
      rw [h, Fin.append_right]
    have hinit : Fin.init (Fin.append (m := l₂) (n := l₁ + 1)
          (fun r : Fin l₂ => Fin.cons (α := fun _ => Momentum) (0 : Momentum) (v₂ r))
          (fun r : Fin (l₁ + 1) => Fin.cons (α := fun _ => Momentum) (v₁ r) (0 : Fin m → Momentum))) =
        Fin.append (m := l₂) (n := l₁)
          (fun r : Fin l₂ => Fin.cons (α := fun _ => Momentum) (0 : Momentum) (v₂ r))
          (fun r : Fin l₁ => Fin.cons (α := fun _ => Momentum) (Fin.init v₁ r) (0 : Fin m → Momentum)) := by
      funext r
      let fA := fun r : Fin l₂ => Fin.cons (α := fun _ => Momentum) (0 : Momentum) (v₂ r)
      let fB := fun r : Fin (l₁ + 1) => Fin.cons (α := fun _ => Momentum) (v₁ r) (0 : Fin m → Momentum)
      let fB' := fun r : Fin l₁ => Fin.cons (α := fun _ => Momentum) (Fin.init v₁ r) (0 : Fin m → Momentum)
      change Fin.append fA fB r.castSucc = Fin.append fA fB' r
      have hr_lt : r.1 < l₂ + l₁ := r.2
      by_cases hr : r.1 < l₂
      · have h1 : r.castSucc = Fin.castAdd (l₁ + 1) ⟨r.1, hr⟩ := Fin.ext rfl
        have h2 : r = Fin.castAdd l₁ ⟨r.1, hr⟩ := Fin.ext rfl
        rw [h1, Fin.append_left]
        conv_rhs => rw [h2]
        rw [Fin.append_left]
      · have hsub : r.1 - l₂ < l₁ := by omega
        have h1 : r.castSucc = Fin.natAdd l₂ (⟨r.1 - l₂, hsub⟩ : Fin l₁).castSucc :=
          Fin.ext (by simp; omega)
        have h2 : r = Fin.natAdd l₂ ⟨r.1 - l₂, hsub⟩ := Fin.ext (by simp; omega)
        rw [h1, Fin.append_right]
        conv_rhs => rw [h2]
        rw [Fin.append_right]
        rfl
    rw [hlast, hinit]
    have hfun : (fun y : Fin (m + 1) → Momentum => fderiv ℝ F y (Fin.cons (α := fun _ => Momentum) (v₁ (Fin.last l₁)) 0)) =
        fun y => fderiv ℝ g₁ (y 0) (v₁ (Fin.last l₁)) * g₂ (fun j => y j.succ) :=
      funext fun y => fderiv_prod_split_head hg₁ hg₂ y (v₁ (Fin.last l₁))
    rw [hfun]
    have hg₁' : ContDiff ℝ (⊤ : ℕ∞) (fun y₀ => fderiv ℝ g₁ y₀ (v₁ (Fin.last l₁))) :=
      (ContinuousLinearMap.apply ℝ ℂ (v₁ (Fin.last l₁))).contDiff.comp (hg₁.fderiv_right (by simp))
    rw [ih hg₁' (Fin.init v₁), iteratedFDeriv_succ_apply_eval_last hg₁ l₁ x₀ v₁]

private lemma norm_fin_cons_zero_right {m : ℕ} (u : Momentum) :
    ‖Fin.cons (α := fun _ => Momentum) u (0 : Fin m → Momentum)‖ = ‖u‖ :=
  le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg u)).mpr fun k =>
      Fin.cases le_rfl (fun _ => by simp) k)
    (by simpa using norm_le_pi_norm (Fin.cons (α := fun _ => Momentum) u (0 : Fin m → Momentum)) 0)

private lemma norm_fin_cons_zero_left {m : ℕ} (v : Fin m → Momentum) :
    ‖Fin.cons (α := fun _ => Momentum) (0 : Momentum) v‖ = ‖v‖ :=
  le_antisymm
    ((pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun k =>
      Fin.cases (by simp) (fun j => norm_le_pi_norm v j) k)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => by
      simpa using norm_le_pi_norm (Fin.cons (α := fun _ => Momentum) (0 : Momentum) v) j.succ)

/-- Pointwise `iteratedFDeriv` lower bound for `prodSchwartz`: the product of factor operator norms
is bounded by the operator norm of `iteratedFDeriv ℝ (∑ i, l i) (prodSchwartz f) x`. -/
lemma prod_norm_iteratedFDeriv_le_prodSchwartz :
    ∀ {n : ℕ} (f : Fin n → TestFn4D) (l : Fin n → ℕ) (x : Fin n → Momentum),
      ∏ i : Fin n, ‖iteratedFDeriv ℝ (l i) (⇑(f i)) (x i)‖ ≤
        ‖iteratedFDeriv ℝ (∑ i : Fin n, l i) (⇑(prodSchwartz f)) x‖
  | 0, f, l, x => by
    rw [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_empty, norm_iteratedFDeriv_zero]
    change (1 : ℝ) ≤ ‖∏ k : Fin 0, f k (x k)‖
    simp
  | n + 1, f, l, x => by
    rw [Fin.prod_univ_succ]
    have hsum : (∑ i : Fin (n + 1), l i) = (∑ j : Fin n, l j.succ) + l 0 := by
      rw [Fin.sum_univ_succ, add_comm]
    let g₂ : (Fin n → Momentum) → ℂ := ⇑(prodSchwartz fun j => f j.succ)
    have hF_eq : (⇑(prodSchwartz f) : (Fin (n + 1) → Momentum) → ℂ) =
        fun y => f 0 (y 0) * g₂ (fun j => y j.succ) :=
      funext fun y => Fin.prod_univ_succ _
    let L₁ := iteratedFDeriv ℝ (l 0) (⇑(f 0)) (x 0)
    let L₂ := iteratedFDeriv ℝ (∑ j : Fin n, l j.succ) g₂ (fun j => x j.succ)
    let Ltot := iteratedFDeriv ℝ ((∑ j : Fin n, l j.succ) + l 0) (⇑(prodSchwartz f)) x
    have hsplit_norm : ‖L₁‖ * ‖L₂‖ ≤ ‖Ltot‖ := by
      by_cases h2 : ‖L₂‖ = 0
      · rw [h2, mul_zero]; exact norm_nonneg _
      have h2_pos : 0 < ‖L₂‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h2)
      rw [← le_div_iff₀ h2_pos]
      refine ContinuousMultilinearMap.opNorm_le_bound (div_nonneg (norm_nonneg _) h2_pos.le) fun v₁ => ?_
      by_cases hval1 : ‖L₁ v₁‖ = 0
      · rw [hval1]; positivity
      have hval1_pos : 0 < ‖L₁ v₁‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hval1)
      rw [div_mul_eq_mul_div, le_div_iff₀ h2_pos, mul_comm ‖L₁ v₁‖ ‖L₂‖, ← le_div_iff₀ hval1_pos]
      refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v₂ => ?_
      rw [div_mul_eq_mul_div, le_div_iff₀ hval1_pos, mul_comm ‖L₂ v₂‖ ‖L₁ v₁‖, ← norm_mul]
      have hcons : Fin.cons (x 0) (fun j : Fin n => x j.succ) = x := Fin.cons_self_tail x
      have hev := iteratedFDeriv_prod_split ((f 0).smooth ⊤)
        ((prodSchwartz fun j => f j.succ).smooth ⊤) (x 0) (fun j => x j.succ) v₁ v₂
      rw [← hF_eq, hcons] at hev
      rw [← hev]
      refine (Ltot.le_opNorm _).trans_eq ?_
      rw [Fin.prod_univ_add]
      have hp2 : (∏ r : Fin (∑ j : Fin n, l j.succ),
          ‖Fin.append (fun r => Fin.cons (α := fun _ => Momentum) (0 : Momentum) (v₂ r))
            (fun r => Fin.cons (α := fun _ => Momentum) (v₁ r) (0 : Fin n → Momentum)) (Fin.castAdd (l 0) r)‖) =
          ∏ r : Fin (∑ j : Fin n, l j.succ), ‖v₂ r‖ :=
        Finset.prod_congr rfl fun r _ => by rw [Fin.append_left, norm_fin_cons_zero_left]
      have hp1 : (∏ r : Fin (l 0),
          ‖Fin.append (fun r => Fin.cons (α := fun _ => Momentum) (0 : Momentum) (v₂ r))
            (fun r => Fin.cons (α := fun _ => Momentum) (v₁ r) (0 : Fin n → Momentum))
            (Fin.natAdd (∑ j : Fin n, l j.succ) r)‖) =
          ∏ r : Fin (l 0), ‖v₁ r‖ :=
        Finset.prod_congr rfl fun r _ => by rw [Fin.append_right, norm_fin_cons_zero_right]
      rw [hp2, hp1]; ring
    have hih := prod_norm_iteratedFDeriv_le_prodSchwartz (fun j => f j.succ) (fun j => l j.succ) (fun j => x j.succ)
    have hnorm_eq : ‖Ltot‖ = ‖iteratedFDeriv ℝ (∑ i : Fin (n + 1), l i) (⇑(prodSchwartz f)) x‖ := by
      dsimp only [Ltot]
      exact congr_arg (fun m => ‖iteratedFDeriv ℝ m (⇑(prodSchwartz f)) x‖) hsum.symm
    calc ‖iteratedFDeriv ℝ (l 0) (⇑(f 0)) (x 0)‖ *
          ∏ j : Fin n, ‖iteratedFDeriv ℝ (l j.succ) (⇑(f j.succ)) (x j.succ)‖
        ≤ ‖L₁‖ * ‖L₂‖ := mul_le_mul_of_nonneg_left hih (norm_nonneg _)
      _ ≤ ‖Ltot‖ := hsplit_norm
      _ = ‖iteratedFDeriv ℝ (∑ i : Fin (n + 1), l i) (⇑(prodSchwartz f)) x‖ := hnorm_eq

/-- **Exact Product-Schwartz Seminorm Lower Bound:**
`∏ i : Fin n, seminorm (k i) (l i) (f i) ≤ seminorm (∑ i, k i) (∑ i, l i) (prodSchwartz f)`. -/
theorem prod_seminorm_le_seminorm_prodSchwartz {n : ℕ} (f : Fin n → TestFn4D)
    (k l : Fin n → ℕ) :
    ∏ i : Fin n, SchwartzMap.seminorm ℂ (k i) (l i) (f i) ≤
      SchwartzMap.seminorm ℂ (∑ i : Fin n, k i) (∑ i : Fin n, l i) (prodSchwartz f) := by
  -- Use `SchwartzMap.seminorm_le_bound` inductively via `le_of_forall_pos_le_add` / `Real.sSup`?
  -- Even simpler: prove for every `x : Fin n → Momentum`,
  -- `∏ i, ‖x i‖^(k i) * ‖iteratedFDeriv (l i) (f i) (x i)‖ ≤ seminorm (∑ k) (∑ l) (prodSchwartz f)`
  -- and take the supremum one coordinate at a time!
  have hpt (x : Fin n → Momentum) :
      ∏ i : Fin n, (‖x i‖ ^ (k i) * ‖iteratedFDeriv ℝ (l i) (⇑(f i)) (x i)‖) ≤
        SchwartzMap.seminorm ℂ (∑ i : Fin n, k i) (∑ i : Fin n, l i) (prodSchwartz f) := by
    rw [Finset.prod_mul_distrib]
    have hpow : (∏ i : Fin n, ‖x i‖ ^ (k i)) ≤ ‖x‖ ^ (∑ i : Fin n, k i) := by
      rw [← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_le_prod (fun _ _ => pow_nonneg (norm_nonneg _) _) fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) (k i)
    calc (∏ i : Fin n, ‖x i‖ ^ (k i)) * (∏ i : Fin n, ‖iteratedFDeriv ℝ (l i) (⇑(f i)) (x i)‖)
        ≤ ‖x‖ ^ (∑ i : Fin n, k i) * ‖iteratedFDeriv ℝ (∑ i : Fin n, l i) (⇑(prodSchwartz f)) x‖ :=
          mul_le_mul hpow (prod_norm_iteratedFDeriv_le_prodSchwartz f l x)
            (Finset.prod_nonneg fun _ _ => norm_nonneg _) (pow_nonneg (norm_nonneg _) _)
      _ ≤ SchwartzMap.seminorm ℂ (∑ i : Fin n, k i) (∑ i : Fin n, l i) (prodSchwartz f) :=
          SchwartzMap.le_seminorm ℂ _ _ (prodSchwartz f) x
  -- Peel coordinates from `Fin n` by induction on a subset `S : Finset (Fin n)`.
  have hind : ∀ (S : Finset (Fin n)) (x : Fin n → Momentum),
      (∏ i ∈ S, SchwartzMap.seminorm ℂ (k i) (l i) (f i)) *
        (∏ i ∈ Sᶜ, (‖x i‖ ^ (k i) * ‖iteratedFDeriv ℝ (l i) (⇑(f i)) (x i)‖)) ≤
        SchwartzMap.seminorm ℂ (∑ i : Fin n, k i) (∑ i : Fin n, l i) (prodSchwartz f) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro x; simp only [Finset.prod_empty, one_mul, Finset.compl_empty]; exact hpt x
    | @insert a s ha ih =>
      intro x
      rw [Finset.prod_insert ha, mul_assoc]
      set R := (∏ i ∈ s, SchwartzMap.seminorm ℂ (k i) (l i) (f i)) *
        (∏ i ∈ (insert a s)ᶜ, (‖x i‖ ^ (k i) * ‖iteratedFDeriv ℝ (l i) (⇑(f i)) (x i)‖))
      have hR_nn : 0 ≤ R := mul_nonneg (Finset.prod_nonneg fun _ _ => apply_nonneg _ _)
        (Finset.prod_nonneg fun _ _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
      by_cases hR0 : R = 0
      · rw [hR0, mul_zero]; exact apply_nonneg _ _
      have hR_pos : 0 < R := lt_of_le_of_ne hR_nn (Ne.symm hR0)
      rw [← le_div_iff₀ hR_pos]
      refine SchwartzMap.seminorm_le_bound ℂ (k a) (l a) (f a) (div_nonneg (apply_nonneg _ _) hR_pos.le) fun xa => ?_
      rw [le_div_iff₀ hR_pos]
      have hcompl : sᶜ = insert a (insert a s)ᶜ := by
        ext i; simp only [Finset.mem_compl, Finset.mem_insert]
        by_cases hia : i = a
        · subst hia; simp [ha]
        · simp [hia]
      have ha_not : a ∉ (insert a s)ᶜ := by simp
      have hstep := ih (Function.update x a xa)
      rw [hcompl, Finset.prod_insert ha_not] at hstep
      have hupd_a : Function.update x a xa a = xa := Function.update_self a xa x
      have hupd_rest : (∏ i ∈ (insert a s)ᶜ,
          ‖Function.update x a xa i‖ ^ (k i) * ‖iteratedFDeriv ℝ (l i) (⇑(f i)) (Function.update x a xa i)‖) =
          ∏ i ∈ (insert a s)ᶜ, (‖x i‖ ^ (k i) * ‖iteratedFDeriv ℝ (l i) (⇑(f i)) (x i)‖) :=
        Finset.prod_congr rfl fun i hi => by
          have hne : i ≠ a := fun h => by subst h; exact ha_not hi
          rw [Function.update_of_ne hne]
      rw [hupd_a, hupd_rest] at hstep
      calc (‖xa‖ ^ (k a) * ‖iteratedFDeriv ℝ (l a) (⇑(f a)) xa‖) * R
          = (∏ i ∈ s, SchwartzMap.seminorm ℂ (k i) (l i) (f i)) *
              ((‖xa‖ ^ (k a) * ‖iteratedFDeriv ℝ (l a) (⇑(f a)) xa‖) *
                ∏ i ∈ (insert a s)ᶜ, (‖x i‖ ^ (k i) * ‖iteratedFDeriv ℝ (l i) (⇑(f i)) (x i)‖)) := by
              dsimp only [R]; ring
        _ ≤ _ := hstep
  simpa using hind Finset.univ 0

/-- **Per-Factor Order `s` Implies Total Order `s * n`:**
`∏ i : Fin n, ∑ p ∈ Iic s ×ˢ Iic s, seminorm p.1 p.2 (f i) ≤ ((s + 1)^2)^n * ∑ p ∈ Iic (s * n) ×ˢ Iic (s * n), seminorm p.1 p.2 (prodSchwartz f)`. -/
theorem prod_sum_seminorm_le_sum_seminorm_prodSchwartz (s n : ℕ) (f : Fin n → TestFn4D) :
    (∏ i : Fin n, ∑ p ∈ Finset.Iic s ×ˢ Finset.Iic s, SchwartzMap.seminorm ℂ p.1 p.2 (f i)) ≤
      (((s + 1) ^ 2 : ℕ) : ℝ) ^ n *
        ∑ p ∈ Finset.Iic (s * n) ×ˢ Finset.Iic (s * n),
          SchwartzMap.seminorm ℂ p.1 p.2 (prodSchwartz f) := by
  let S : Finset (ℕ × ℕ) := Finset.Iic s ×ˢ Finset.Iic s
  rw [Finset.prod_univ_sum]
  have hterm (g : Fin n → ℕ × ℕ) (hg : ∀ i : Fin n, g i ∈ S) :
      (∏ i : Fin n, SchwartzMap.seminorm ℂ (g i).1 (g i).2 (f i)) ≤
        ∑ p ∈ Finset.Iic (s * n) ×ˢ Finset.Iic (s * n),
          SchwartzMap.seminorm ℂ p.1 p.2 (prodSchwartz f) := by
    refine (prod_seminorm_le_seminorm_prodSchwartz f (fun i => (g i).1) (fun i => (g i).2)).trans ?_
    have hmem : (∑ i : Fin n, (g i).1, ∑ i : Fin n, (g i).2) ∈ Finset.Iic (s * n) ×ˢ Finset.Iic (s * n) := by
      rw [Finset.mem_product, Finset.mem_Iic, Finset.mem_Iic]
      constructor
      · calc ∑ i : Fin n, (g i).1 ≤ ∑ _i : Fin n, s :=
            Finset.sum_le_sum fun i _ => Finset.mem_Iic.mp (Finset.mem_product.mp (hg i)).1
          _ = s * n := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
      · calc ∑ i : Fin n, (g i).2 ≤ ∑ _i : Fin n, s :=
            Finset.sum_le_sum fun i _ => Finset.mem_Iic.mp (Finset.mem_product.mp (hg i)).2
          _ = s * n := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]
    exact Finset.single_le_sum (fun p _ => apply_nonneg (SchwartzMap.seminorm ℂ p.1 p.2) (prodSchwartz f)) hmem
  calc ∑ g ∈ Fintype.piFinset (fun _ : Fin n => S), ∏ i : Fin n, SchwartzMap.seminorm ℂ (g i).1 (g i).2 (f i)
      ≤ ∑ _g ∈ Fintype.piFinset (fun _ : Fin n => S),
          ∑ p ∈ Finset.Iic (s * n) ×ˢ Finset.Iic (s * n),
            SchwartzMap.seminorm ℂ p.1 p.2 (prodSchwartz f) :=
        Finset.sum_le_sum fun g hg => hterm g (Fintype.mem_piFinset.mp hg)
    _ = ((Fintype.piFinset (fun _ : Fin n => S)).card : ℝ) *
          ∑ p ∈ Finset.Iic (s * n) ×ˢ Finset.Iic (s * n),
            SchwartzMap.seminorm ℂ p.1 p.2 (prodSchwartz f) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ = (((s + 1) ^ 2 : ℕ) : ℝ) ^ n *
          ∑ p ∈ Finset.Iic (s * n) ×ˢ Finset.Iic (s * n),
            SchwartzMap.seminorm ℂ p.1 p.2 (prodSchwartz f) := by
        congr 1
        rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        have hScard : S.card = (s + 1) ^ 2 := by
          simp [S, Finset.card_product, Nat.card_Iic, sq]
        rw [hScard]; push_cast; rfl

/-! ### Section 2: Exact Multi-Index Upper Bound on `SchwartzMap.seminorm ℂ K L (prodSchwartz f)` -/

/-- Exact combinatorial identity partitioning `μ : Fin L → Fin (n + 1)` by the fiber `μ⁻¹({0})`. -/
private lemma sum_pi_fin_succ_eq_choose_sum {n L : ℕ} (g : Fin (n + 1) → ℕ → ℝ) :
    (∑ μ : Fin L → Fin (n + 1),
        ∏ j : Fin (n + 1), g j (Finset.univ.filter (fun r => μ r = j)).card) =
      ∑ i ∈ Finset.range (L + 1), (L.choose i : ℝ) * g 0 i *
        ∑ ν : Fin (L - i) → Fin n,
          ∏ k : Fin n, g k.succ (Finset.univ.filter (fun r => ν r = k)).card := by
  -- Partition `Fin L → Fin (n + 1)` by `S = {r : Fin L | μ r = 0}`.
  let fiber (μ : Fin L → Fin (n + 1)) : Finset (Fin L) := Finset.univ.filter (fun r => μ r = 0)
  rw [← Finset.sum_fiberwise_of_maps_to (g := fiber) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  -- For each `S : Finset (Fin L)`, biject `{μ | fiber μ = S}` with `Fin (L - S.card) → Fin n`.
  have hS (S : Finset (Fin L)) :
      (∑ μ ∈ Finset.univ.filter (fun μ : Fin L → Fin (n + 1) => fiber μ = S),
        ∏ j : Fin (n + 1), g j (Finset.univ.filter (fun r => μ r = j)).card) =
      g 0 S.card * ∑ ν : Fin (L - S.card) → Fin n,
        ∏ k : Fin n, g k.succ (Finset.univ.filter (fun r => ν r = k)).card := by
    let eS : {r : Fin L // r ∉ S} ≃ Fin (L - S.card) :=
      Fintype.equivFinOfCardEq (by
        have h1 : Fintype.card {r : Fin L // r ∉ S} = Sᶜ.card := by
          rw [Fintype.card_subtype]; congr 1; ext r; simp
        rw [h1, Finset.card_compl, Fintype.card_fin])
    let toNu : {μ : Fin L → Fin (n + 1) // fiber μ = S} ≃ (Fin (L - S.card) → Fin n) :=
      { toFun := fun ⟨μ, hμ⟩ q =>
          have hne : μ (eS.symm q).1 ≠ 0 := by
            intro h0
            have hmem : (eS.symm q).1 ∈ fiber μ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
            rw [hμ] at hmem
            exact (eS.symm q).2 hmem
          (μ (eS.symm q).1).pred hne
        invFun := fun ν =>
          ⟨fun r => if hr : r ∈ S then 0 else (ν (eS ⟨r, hr⟩)).succ, by
            ext r; simp only [fiber, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hr : r ∈ S
            · simp [hr]
            · simp [hr]⟩
        left_inv := fun ⟨μ, hμ⟩ => Subtype.ext <| funext fun r => by
          dsimp only
          by_cases hr : r ∈ S
          · rw [dif_pos hr]
            have := (Finset.mem_filter.mp (hμ.symm ▸ hr)).2
            exact this.symm
          · rw [dif_neg hr]
            simp
        right_inv := fun ν => funext fun q => by
          dsimp only
          have hr : (eS.symm q).1 ∉ S := (eS.symm q).2
          simp [hr] }
    have hcard_eq (μ : {μ : Fin L → Fin (n + 1) // fiber μ = S}) (k : Fin n) :
        (Finset.univ.filter (fun r : Fin L => μ.1 r = k.succ)).card =
          (Finset.univ.filter (fun q : Fin (L - S.card) => toNu μ q = k)).card := by
      refine Finset.card_bij (fun r hr => eS ⟨r, fun hS' => ?_⟩) (fun r hr => ?_) (fun r₁ hr₁ r₂ hr₂ h => ?_) (fun q hq => ?_)
      · have h0 := (Finset.mem_filter.mp (μ.2.symm ▸ hS')).2
        have hks := (Finset.mem_filter.mp hr).2
        exact Fin.succ_ne_zero k (hks.symm.trans h0)
      · rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        simp only [toNu, Equiv.coe_fn_mk, Equiv.symm_apply_apply]
        have hks := (Finset.mem_filter.mp hr).2
        exact Fin.succ_injective _ (by rw [Fin.succ_pred, hks])
      · exact congr_arg Subtype.val (eS.injective h)
      · refine ⟨(eS.symm q).1, ?_, by simp⟩
        rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
        have hq' := (Finset.mem_filter.mp hq).2
        simp only [toNu, Equiv.coe_fn_mk] at hq'
        have hne : μ.1 (eS.symm q).1 ≠ 0 := by
          intro h0
          have hmem : (eS.symm q).1 ∈ fiber μ.1 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
          rw [μ.2] at hmem
          exact (eS.symm q).2 hmem
        calc μ.1 (eS.symm q).1 = (μ.1 (eS.symm q).1 |>.pred hne).succ := (Fin.succ_pred _ hne).symm
          _ = k.succ := congr_arg Fin.succ hq'
    rw [Finset.mul_sum]
    have hsum_sub : (∑ μ ∈ Finset.univ.filter (fun μ : Fin L → Fin (n + 1) => fiber μ = S),
        ∏ j : Fin (n + 1), g j (Finset.univ.filter (fun r => μ r = j)).card) =
        ∑ μ : {μ : Fin L → Fin (n + 1) // fiber μ = S},
          ∏ j : Fin (n + 1), g j (Finset.univ.filter (fun r => μ.1 r = j)).card := by
      simpa using (Finset.sum_subtype (Finset.univ.filter (fun μ : Fin L → Fin (n + 1) => fiber μ = S))
        (p := fun μ => fiber μ = S) (fun μ => by simp)
        (fun μ => ∏ j : Fin (n + 1), g j (Finset.univ.filter (fun r => μ r = j)).card))
    rw [hsum_sub]
    refine Fintype.sum_equiv toNu _ _ fun μ => ?_
    rw [Fin.prod_univ_succ]
    have h0 : (Finset.univ.filter (fun r : Fin L => μ.1 r = 0)).card = S.card := congr_arg Finset.card μ.2
    rw [h0]
    congr 1
    exact Finset.prod_congr rfl fun k _ => congr_arg (g k.succ) (hcard_eq μ k)
  simp_rw [hS]
  -- Group `S : Finset (Fin L)` by `S.card ∈ Finset.range (L + 1)`.
  rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.range (L + 1))
    (fun S _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by simpa using S.card_le_univ)))]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hconst : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin L) => S.card = i),
      g 0 S.card * ∑ ν : Fin (L - S.card) → Fin n,
        ∏ k : Fin n, g k.succ (Finset.univ.filter (fun r => ν r = k)).card =
      g 0 i * ∑ ν : Fin (L - i) → Fin n,
        ∏ k : Fin n, g k.succ (Finset.univ.filter (fun r => ν r = k)).card := fun S hS => by
    rw [(Finset.mem_filter.mp hS).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  congr 2
  have hcard_pow : (Finset.univ.filter (fun S : Finset (Fin L) => S.card = i)).card = L.choose i := by
    have h1 : Finset.univ.filter (fun S : Finset (Fin L) => S.card = i) =
        Finset.powersetCard i (Finset.univ : Finset (Fin L)) := by
      ext S; simp [Finset.mem_powersetCard]
    rw [h1, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  exact_mod_cast hcard_pow

/-- Pointwise multi-index Leibniz bound on `‖iteratedFDeriv ℝ L (prodSchwartz f) x‖`. -/
lemma norm_iteratedFDeriv_prodSchwartz_le_sum :
    ∀ {n L : ℕ} (f : Fin n → TestFn4D) (x : Fin n → Momentum),
      ‖iteratedFDeriv ℝ L (⇑(prodSchwartz f)) x‖ ≤
        ∑ μ : Fin L → Fin n,
          ∏ i : Fin n, ‖iteratedFDeriv ℝ (Finset.univ.filter (fun r => μ r = i)).card (⇑(f i)) (x i)‖
  | 0, L, f, x => by
    have hconst : (⇑(prodSchwartz f) : (Fin 0 → Momentum) → ℂ) = fun _ => (1 : ℂ) := by
      funext y; change (∏ k : Fin 0, f k (y k)) = 1; simp
    rw [hconst]
    cases L with
    | zero =>
      simp only [norm_iteratedFDeriv_zero, norm_one]
      simp
    | succ L =>
      rw [iteratedFDeriv_const_of_ne (Nat.succ_ne_zero L), Pi.zero_apply, norm_zero]
      exact Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => norm_nonneg _
  | n + 1, L, f, x => by
    let P0 : (Fin (n + 1) → Momentum) →L[ℝ] Momentum :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => Momentum) 0
    let Ptail : (Fin (n + 1) → Momentum) →L[ℝ] (Fin n → Momentum) :=
      ContinuousLinearMap.pi fun j : Fin n =>
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) => Momentum) j.succ
    have hP0_norm : ‖P0‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]; exact norm_le_pi_norm v 0
    have hPt_norm : ‖Ptail‖ ≤ 1 := ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v => by
      rw [one_mul]; exact (pi_norm_le_iff_of_nonneg (norm_nonneg v)).mpr fun j => norm_le_pi_norm v j.succ
    have hF_eq : (⇑(prodSchwartz f) : (Fin (n + 1) → Momentum) → ℂ) =
        fun y => (⇑(f 0) ∘ P0) y * (⇑(prodSchwartz fun j => f j.succ) ∘ Ptail) y :=
      funext fun y => Fin.prod_univ_succ _
    have hsm0 : ContDiff ℝ (⊤ : ℕ∞) (⇑(f 0) ∘ P0) := ((f 0).smooth ⊤).comp P0.contDiff
    have hsmt : ContDiff ℝ (⊤ : ℕ∞) (⇑(prodSchwartz fun j => f j.succ) ∘ Ptail) :=
      ((prodSchwartz fun j => f j.succ).smooth ⊤).comp Ptail.contDiff
    rw [hF_eq]
    have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := L) (N := (⊤ : ℕ∞)) hsm0 hsmt x (by exact_mod_cast le_top)
    rw [sum_pi_fin_succ_eq_choose_sum (fun j k => ‖iteratedFDeriv ℝ k (⇑(f j)) (x j)‖)]
    refine hleib.trans (Finset.sum_le_sum fun i _ => ?_)
    have h0 : ‖iteratedFDeriv ℝ i (⇑(f 0) ∘ P0) x‖ ≤ ‖iteratedFDeriv ℝ i (⇑(f 0)) (x 0)‖ := by
      have hcomp := P0.iteratedFDeriv_comp_right (n := i) (((f 0).smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) x (i := i) le_rfl
      rw [hcomp]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hprod : (∏ _ : Fin i, ‖P0‖) ≤ 1 := Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hP0_norm)
      exact mul_le_of_le_one_right (norm_nonneg _) hprod
    have ht : ‖iteratedFDeriv ℝ (L - i) (⇑(prodSchwartz fun j => f j.succ) ∘ Ptail) x‖ ≤
        ‖iteratedFDeriv ℝ (L - i) (⇑(prodSchwartz fun j => f j.succ)) (fun j => x j.succ)‖ := by
      have hcomp := Ptail.iteratedFDeriv_comp_right (n := (L - i : ℕ))
        (((prodSchwartz fun j => f j.succ).smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) x (i := L - i) le_rfl
      rw [hcomp]
      refine (ContinuousMultilinearMap.norm_compContinuousLinearMap_le _ _).trans ?_
      have hprod : (∏ _ : Fin (L - i), ‖Ptail‖) ≤ 1 :=
        Finset.prod_le_one (fun _ _ => norm_nonneg _) (fun _ _ => hPt_norm)
      exact mul_le_of_le_one_right (norm_nonneg _) hprod
    have hih := norm_iteratedFDeriv_prodSchwartz_le_sum (fun j => f j.succ) (fun j => x j.succ) (L := L - i)
    exact mul_le_mul (mul_le_mul_of_nonneg_left h0 (Nat.cast_nonneg _)) (ht.trans hih)
      (norm_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (norm_nonneg _))

/-- **Exact Multi-Index Upper Bound on `SchwartzMap.seminorm ℂ K L (prodSchwartz f)` (`0 < n`):**
Each term places the entire weight order `K` on a single factor `j₀` and distributes the `L`
derivatives across factors according to `μ : Fin L → Fin n`. -/
theorem seminorm_prodSchwartz_le_sum {n : ℕ} (hn : 0 < n) (K L : ℕ) (f : Fin n → TestFn4D) :
    SchwartzMap.seminorm ℂ K L (prodSchwartz f) ≤
      ∑ j₀ : Fin n, ∑ μ : Fin L → Fin n,
        ∏ i : Fin n, SchwartzMap.seminorm ℂ (if i = j₀ then K else 0)
          (Finset.univ.filter (fun r => μ r = i)).card (f i) := by
  refine SchwartzMap.seminorm_le_bound ℂ K L (prodSchwartz f)
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.prod_nonneg fun _ _ => apply_nonneg _ _) fun x => ?_
  have hnormK : ‖x‖ ^ K ≤ ∑ j₀ : Fin n, ‖x j₀‖ ^ K := by
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
    obtain ⟨j₀, _, hj₀⟩ := Finset.exists_max_image Finset.univ (fun j : Fin n => ‖x j‖) hne
    have hle : ‖x‖ ≤ ‖x j₀‖ := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun j => hj₀ j (Finset.mem_univ j)
    exact (pow_le_pow_left₀ (norm_nonneg x) hle K).trans
      (Finset.single_le_sum (fun j _ => pow_nonneg (norm_nonneg (x j)) K) (Finset.mem_univ j₀))
  calc ‖x‖ ^ K * ‖iteratedFDeriv ℝ L (⇑(prodSchwartz f)) x‖
      ≤ (∑ j₀ : Fin n, ‖x j₀‖ ^ K) *
          (∑ μ : Fin L → Fin n, ∏ i : Fin n,
            ‖iteratedFDeriv ℝ (Finset.univ.filter (fun r => μ r = i)).card (⇑(f i)) (x i)‖) :=
        mul_le_mul hnormK (norm_iteratedFDeriv_prodSchwartz_le_sum f x) (norm_nonneg _)
          (Finset.sum_nonneg fun _ _ => pow_nonneg (norm_nonneg _) _)
    _ = ∑ j₀ : Fin n, ∑ μ : Fin L → Fin n,
          ‖x j₀‖ ^ K * ∏ i : Fin n,
            ‖iteratedFDeriv ℝ (Finset.univ.filter (fun r => μ r = i)).card (⇑(f i)) (x i)‖ := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j₀ _ => Finset.mul_sum _ _ _
    _ ≤ ∑ j₀ : Fin n, ∑ μ : Fin L → Fin n,
          ∏ i : Fin n, SchwartzMap.seminorm ℂ (if i = j₀ then K else 0)
            (Finset.univ.filter (fun r => μ r = i)).card (f i) := by
        refine Finset.sum_le_sum fun j₀ _ => Finset.sum_le_sum fun μ _ => ?_
        have hpow_prod : ‖x j₀‖ ^ K = ∏ i : Fin n, ‖x i‖ ^ (if i = j₀ then K else 0) := by
          rw [Finset.prod_eq_single j₀ (fun i _ hne => by simp [hne]) (fun h => absurd (Finset.mem_univ j₀) h)]
          simp
        rw [hpow_prod, ← Finset.prod_mul_distrib]
        exact Finset.prod_le_prod (fun _ _ => mul_nonneg (pow_nonneg (norm_nonneg _) _) (norm_nonneg _))
          fun i _ => SchwartzMap.le_seminorm ℂ _ _ (f i) (x i)

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
