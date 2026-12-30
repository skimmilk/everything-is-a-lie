/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.L2StrongContinuity
import SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder.SchwartzFrechet

/-!
# Strong Continuity of the Poincaré Action on Schwartz Test Functions

Proves that for every Schwartz test function `f : TestFn4D`, the Poincaré pullback
`g ↦ poincareTestAct g f` is continuous as a map `PoincareCover → TestFn4D`
(`continuous_poincareTestAct`, `tendsto_poincareTestAct_one`).

This discharges the test-function continuity ingredient for full strong continuity of the
reconstructed unitary Poincaré representation `g ↦ reconstructedU S g ψ` on `PoincareCover`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
open Filter Topology

noncomputable section

private lemma iteratedFDeriv_sub_schwartz_aux (m : ℕ) (f g : TestFn4D) (x : Momentum) :
    iteratedFDeriv ℝ m (⇑(f - g)) x =
      iteratedFDeriv ℝ m (⇑f) x - iteratedFDeriv ℝ m (⇑g) x := by
  change iteratedFDeriv ℝ m (fun y => f y - g y) x = _
  exact iteratedFDeriv_sub_apply ((f.smooth m).contDiffAt) ((g.smooth m).contDiffAt)

private def sl2ActCLM (A : SL2C) : Momentum →L[ℝ] Momentum :=
  (sl2ActCLE A).toContinuousLinearMap

private lemma lorentzMat_one_eq : lorentzMat 1 = (1 : Matrix (Fin 4) (Fin 4) ℝ) := by
  ext i j
  have h := congrFun (lorentzMat_mulVec_eq_sl2Act 1 (Pi.single j (1 : ℝ))) i
  rw [sl2Act_one] at h
  simpa [Matrix.mulVec, dotProduct, Pi.single_apply, Matrix.one_apply] using h

private lemma opNorm_sl2ActCLM_sub_id_le (A : SL2C) :
    ‖sl2ActCLM A - ContinuousLinearMap.id ℝ Momentum‖ ≤
      ∑ i : Fin 4, ∑ j : Fin 4, |lorentzMat A i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => abs_nonneg _) fun v => ?_
  rw [pi_norm_le_iff_of_nonneg (mul_nonneg (Finset.sum_nonneg fun i _ =>
    Finset.sum_nonneg fun j _ => abs_nonneg _) (norm_nonneg v))]
  intro i
  have hcomp : (sl2ActCLM A - ContinuousLinearMap.id ℝ Momentum) v i =
      ∑ j : Fin 4, (lorentzMat A i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) * v j := by
    change sl2Act A v i - v i = _
    rw [← lorentzMat_mulVec_eq_sl2Act A v, Matrix.mulVec, dotProduct]
    have hvi : v i = ∑ j : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℝ) i j * v j := by
      simp [Matrix.one_apply]
    conv_lhs => rw [hvi]
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hcomp, Real.norm_eq_abs]
  calc |∑ j : Fin 4, (lorentzMat A i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) * v j|
      ≤ ∑ j : Fin 4, |(lorentzMat A i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j) * v j| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin 4, |lorentzMat A i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| * ‖v j‖ := by
        refine Finset.sum_congr rfl fun j _ => by rw [abs_mul, Real.norm_eq_abs]
    _ ≤ ∑ j : Fin 4, |lorentzMat A i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| * ‖v‖ :=
        Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left (norm_le_pi_norm v j) (abs_nonneg _)
    _ = (∑ j : Fin 4, |lorentzMat A i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j|) * ‖v‖ :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ (∑ k : Fin 4, ∑ j : Fin 4, |lorentzMat A k j - (1 : Matrix (Fin 4) (Fin 4) ℝ) k j|) * ‖v‖ :=
        mul_le_mul_of_nonneg_right
          (Finset.single_le_sum
            (f := fun k : Fin 4 => ∑ j : Fin 4, |lorentzMat A k j - (1 : Matrix (Fin 4) (Fin 4) ℝ) k j|)
            (fun k _ => Finset.sum_nonneg fun j _ => abs_nonneg _)
            (Finset.mem_univ i))
          (norm_nonneg v)

private lemma tendsto_opNorm_sl2ActCLM_inv_sub_id :
    Tendsto (fun A : SL2C => ‖sl2ActCLM A⁻¹ - ContinuousLinearMap.id ℝ Momentum‖) (𝓝 1) (𝓝 0) := by
  refine squeeze_zero (fun A => norm_nonneg _) (fun A => opNorm_sl2ActCLM_sub_id_le A⁻¹) ?_
  have hcont : Continuous fun A : SL2C =>
      ∑ i : Fin 4, ∑ j : Fin 4, |lorentzMat A⁻¹ i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j| :=
    continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ =>
      continuous_abs.comp (((continuous_apply j).comp ((continuous_apply i).comp
        (continuous_lorentzMat.comp continuous_inv))).sub continuous_const)
  have hval : (∑ i : Fin 4, ∑ j : Fin 4,
      |lorentzMat (1 : SL2C)⁻¹ i j - (1 : Matrix (Fin 4) (Fin 4) ℝ) i j|) = 0 := by
    simp [lorentzMat_one_eq]
  simpa only [hval] using hcont.tendsto 1

private lemma norm_compCLM_sub_self_le {m : ℕ}
    (M : ContinuousMultilinearMap ℝ (fun _ : Fin m => Momentum) ℂ)
    (L : Momentum →L[ℝ] Momentum)
    (hL : ‖L - ContinuousLinearMap.id ℝ Momentum‖ ≤ 1) :
    ‖M.compContinuousLinearMap (fun _ => L) - M‖ ≤
      (m : ℝ) * (2 : ℝ) ^ m * ‖M‖ * ‖L - ContinuousLinearMap.id ℝ Momentum‖ := by
  have hL_norm : ‖L‖ ≤ 2 := by
    have htri : ‖L‖ ≤ ‖L - ContinuousLinearMap.id ℝ Momentum‖ + ‖ContinuousLinearMap.id ℝ Momentum‖ := by
      simpa [sub_add_cancel] using norm_add_le (L - ContinuousLinearMap.id ℝ Momentum)
        (ContinuousLinearMap.id ℝ Momentum)
    have hid : ‖ContinuousLinearMap.id ℝ Momentum‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    linarith
  refine ContinuousMultilinearMap.opNorm_le_bound (by positivity) fun v => ?_
  let w (k : ℕ) : Fin m → Momentum := fun i => if i.1 < k then L (v i) else v i
  have hw0 : w 0 = v := by funext i; simp [w]
  have hwm : w m = fun i => L (v i) := by funext i; simp [w, i.2]
  have htele : M (w m) - M (w 0) = ∑ j ∈ Finset.range m, (M (w (j + 1)) - M (w j)) :=
    (Finset.sum_range_sub (fun k => M (w k)) m).symm
  have hstep (j : ℕ) (hj : j < m) :
      ‖M (w (j + 1)) - M (w j)‖ ≤
        (2 : ℝ) ^ m * ‖M‖ * ‖L - ContinuousLinearMap.id ℝ Momentum‖ * ∏ i : Fin m, ‖v i‖ := by
    let j' : Fin m := ⟨j, hj⟩
    have hupd1 : w (j + 1) = Function.update (w j) j' (L (v j')) := by
      funext i
      by_cases hi : i = j'
      · subst hi; simp [w, j']
      · have hne : i.1 ≠ j := fun h => hi (Fin.ext h)
        have hiff : i.1 < j + 1 ↔ i.1 < j := by omega
        simp [w, hi, hiff]
    have hupd0 : w j = Function.update (w j) j' (v j') := by
      funext i
      by_cases hi : i = j'
      · subst hi; simp [w, j']
      · simp [hi]
    have hdiff : M (w (j + 1)) - M (w j) =
        M (Function.update (w j) j' ((L - ContinuousLinearMap.id ℝ Momentum) (v j'))) := by
      have h1 : M (w (j + 1)) = M (Function.update (w j) j' (L (v j'))) := congrArg M hupd1
      have h0 : M (w j) = M (Function.update (w j) j' (v j')) := congrArg M hupd0
      rw [h1, h0, ← M.map_update_sub]
      rfl
    rw [hdiff]
    have hle := M.le_opNorm (Function.update (w j) j' ((L - ContinuousLinearMap.id ℝ Momentum) (v j')))
    have hprod : ∏ i : Fin m, ‖Function.update (w j) j' ((L - ContinuousLinearMap.id ℝ Momentum) (v j')) i‖ ≤
        (2 : ℝ) ^ m * ‖L - ContinuousLinearMap.id ℝ Momentum‖ * ∏ i : Fin m, ‖v i‖ := by
      have hfac : ∀ i : Fin m,
          ‖Function.update (w j) j' ((L - ContinuousLinearMap.id ℝ Momentum) (v j')) i‖ ≤
            (if i = j' then ‖L - ContinuousLinearMap.id ℝ Momentum‖ else (2 : ℝ)) * ‖v i‖ := fun i => by
        by_cases hi : i = j'
        · subst hi
          simp only [Function.update_self, ↓reduceIte]
          exact (L - ContinuousLinearMap.id ℝ Momentum).le_opNorm (v j')
        · simp only [Function.update_of_ne hi, hi, ↓reduceIte, w]
          split_ifs
          · exact (L.le_opNorm (v i)).trans (mul_le_mul_of_nonneg_right hL_norm (norm_nonneg _))
          · linarith [norm_nonneg (v i)]
      calc ∏ i : Fin m, ‖Function.update (w j) j' ((L - ContinuousLinearMap.id ℝ Momentum) (v j')) i‖
          ≤ ∏ i : Fin m, ((if i = j' then ‖L - ContinuousLinearMap.id ℝ Momentum‖ else (2 : ℝ)) * ‖v i‖) :=
            Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun i _ => hfac i
        _ = (∏ i : Fin m, if i = j' then ‖L - ContinuousLinearMap.id ℝ Momentum‖ else (2 : ℝ)) *
              ∏ i : Fin m, ‖v i‖ := Finset.prod_mul_distrib
        _ ≤ ((2 : ℝ) ^ m * ‖L - ContinuousLinearMap.id ℝ Momentum‖) * ∏ i : Fin m, ‖v i‖ := by
            refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => norm_nonneg _)
            rw [Finset.prod_ite]
            have hsingle : (∏ _i ∈ Finset.univ.filter (fun i : Fin m => i = j'),
                ‖L - ContinuousLinearMap.id ℝ Momentum‖) = ‖L - ContinuousLinearMap.id ℝ Momentum‖ := by
              rw [Finset.filter_eq' Finset.univ j', if_pos (Finset.mem_univ j'), Finset.prod_singleton]
            rw [hsingle, Finset.prod_const, mul_comm]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num) (by
                calc (Finset.univ.filter (fun i : Fin m => ¬i = j')).card
                    ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
                  _ = m := Fintype.card_fin m))
              (norm_nonneg _)
        _ = (2 : ℝ) ^ m * ‖L - ContinuousLinearMap.id ℝ Momentum‖ * ∏ i : Fin m, ‖v i‖ := by ring
    calc ‖M (Function.update (w j) j' ((L - ContinuousLinearMap.id ℝ Momentum) (v j')))‖
        ≤ ‖M‖ * ∏ i : Fin m, ‖Function.update (w j) j' ((L - ContinuousLinearMap.id ℝ Momentum) (v j')) i‖ := hle
      _ ≤ ‖M‖ * ((2 : ℝ) ^ m * ‖L - ContinuousLinearMap.id ℝ Momentum‖ * ∏ i : Fin m, ‖v i‖) :=
          mul_le_mul_of_nonneg_left hprod (norm_nonneg M)
      _ = (2 : ℝ) ^ m * ‖M‖ * ‖L - ContinuousLinearMap.id ℝ Momentum‖ * ∏ i : Fin m, ‖v i‖ := by ring
  change ‖M (fun i => L (v i)) - M v‖ ≤ _
  rw [← hwm, ← hw0, htele]
  calc ‖∑ j ∈ Finset.range m, (M (w (j + 1)) - M (w j))‖
      ≤ ∑ j ∈ Finset.range m, ‖M (w (j + 1)) - M (w j)‖ := norm_sum_le _ _
    _ ≤ ∑ _j ∈ Finset.range m,
          ((2 : ℝ) ^ m * ‖M‖ * ‖L - ContinuousLinearMap.id ℝ Momentum‖ * ∏ i : Fin m, ‖v i‖) :=
        Finset.sum_le_sum fun j hj => hstep j (Finset.mem_range.mp hj)
    _ = (m : ℝ) * (2 : ℝ) ^ m * ‖M‖ * ‖L - ContinuousLinearMap.id ℝ Momentum‖ * ∏ i : Fin m, ‖v i‖ := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring

private lemma seminorm_poincareRot_sub_le (k m : ℕ) (f : TestFn4D) (A : SL2C)
    (hA : ‖sl2ActCLM A⁻¹ - ContinuousLinearMap.id ℝ Momentum‖ ≤ 1 / 2) :
    SchwartzMap.seminorm ℂ k m (poincareTestAct (poincareRot A) f - f) ≤
      ((m : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ k * SchwartzMap.seminorm ℂ k m f +
        (2 : ℝ) ^ (k + 1) * SchwartzMap.seminorm ℂ (k + 1) (m + 1) f) *
        ‖sl2ActCLM A⁻¹ - ContinuousLinearMap.id ℝ Momentum‖ := by
  set L : Momentum →L[ℝ] Momentum := sl2ActCLM A⁻¹
  set δ : ℝ := ‖L - ContinuousLinearMap.id ℝ Momentum‖
  have hδ_nn : 0 ≤ δ := norm_nonneg _
  have hδ1 : δ ≤ 1 := hA.trans (by norm_num)
  let B₁ : ℝ := (m : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ k * SchwartzMap.seminorm ℂ k m f
  let B₂ : ℝ := (2 : ℝ) ^ (k + 1) * SchwartzMap.seminorm ℂ (k + 1) (m + 1) f
  refine SchwartzMap.seminorm_le_bound ℂ k m _ (by positivity) fun x => ?_
  have hrot_eq : (⇑(poincareTestAct (poincareRot A) f) : Momentum → ℂ) = ⇑f ∘ ⇑L := by
    ext y; simp [poincareTestAct_apply, poincareRot, L, sl2ActCLM, sl2ActCLE]
  rw [iteratedFDeriv_sub_schwartz_aux, hrot_eq,
    L.iteratedFDeriv_comp_right (f.smooth m) x le_rfl]
  have htri : ‖(iteratedFDeriv ℝ m (⇑f) (L x)).compContinuousLinearMap (fun _ => L) -
      iteratedFDeriv ℝ m (⇑f) x‖ ≤
      ‖(iteratedFDeriv ℝ m (⇑f) (L x)).compContinuousLinearMap (fun _ => L) -
        iteratedFDeriv ℝ m (⇑f) (L x)‖ +
      ‖iteratedFDeriv ℝ m (⇑f) (L x) - iteratedFDeriv ℝ m (⇑f) x‖ :=
    norm_sub_le_norm_sub_add_norm_sub _ _ _
  have hseg_norm (y : Momentum) (hy : y ∈ segment ℝ x (L x)) : ‖x‖ ≤ 2 * ‖y‖ := by
    rcases hy with ⟨s, t, hs, ht, hst, rfl⟩
    have hyx : s • x + t • L x - x = t • ((L - ContinuousLinearMap.id ℝ Momentum) x) := by
      have h1 : s • x + t • L x - x = (s + t - 1) • x + t • (L x - x) := by
        simp only [sub_smul, add_smul, smul_sub, one_smul]; abel
      rw [h1, hst, sub_self, zero_smul, zero_add]; rfl
    have hdiff_le : ‖s • x + t • L x - x‖ ≤ (1 / 2) * ‖x‖ := by
      rw [hyx, norm_smul, Real.norm_of_nonneg ht]
      have ht1 : t ≤ 1 := by linarith
      calc t * ‖(L - ContinuousLinearMap.id ℝ Momentum) x‖
          ≤ 1 * (δ * ‖x‖) := mul_le_mul ht1 ((L - ContinuousLinearMap.id ℝ Momentum).le_opNorm x)
            (norm_nonneg _) zero_le_one
        _ ≤ (1 / 2) * ‖x‖ := by nlinarith [norm_nonneg x]
    have hle : ‖x‖ ≤ ‖s • x + t • L x‖ + ‖s • x + t • L x - x‖ := by
      have := norm_sub_le (s • x + t • L x) (s • x + t • L x - x)
      simpa [sub_sub_cancel] using this
    linarith
  have hLx_norm : ‖x‖ ≤ 2 * ‖L x‖ := hseg_norm (L x) (right_mem_segment ℝ x (L x))
  have hpart1 : ‖x‖ ^ k * ‖(iteratedFDeriv ℝ m (⇑f) (L x)).compContinuousLinearMap (fun _ => L) -
      iteratedFDeriv ℝ m (⇑f) (L x)‖ ≤ B₁ * δ := by
    have hc := norm_compCLM_sub_self_le (iteratedFDeriv ℝ m (⇑f) (L x)) L hδ1
    have hpow : ‖x‖ ^ k ≤ (2 : ℝ) ^ k * ‖L x‖ ^ k := by
      simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg x) hLx_norm k
    calc ‖x‖ ^ k * ‖(iteratedFDeriv ℝ m (⇑f) (L x)).compContinuousLinearMap (fun _ => L) -
          iteratedFDeriv ℝ m (⇑f) (L x)‖
        ≤ ‖x‖ ^ k * ((m : ℝ) * (2 : ℝ) ^ m * ‖iteratedFDeriv ℝ m (⇑f) (L x)‖ * δ) :=
          mul_le_mul_of_nonneg_left hc (pow_nonneg (norm_nonneg x) k)
      _ = (m : ℝ) * (2 : ℝ) ^ m * (‖x‖ ^ k * ‖iteratedFDeriv ℝ m (⇑f) (L x)‖) * δ := by ring
      _ ≤ (m : ℝ) * (2 : ℝ) ^ m * ((2 : ℝ) ^ k * (‖L x‖ ^ k * ‖iteratedFDeriv ℝ m (⇑f) (L x)‖)) * δ := by
          refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) hδ_nn
          calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (⇑f) (L x)‖
              ≤ ((2 : ℝ) ^ k * ‖L x‖ ^ k) * ‖iteratedFDeriv ℝ m (⇑f) (L x)‖ :=
                mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
            _ = (2 : ℝ) ^ k * (‖L x‖ ^ k * ‖iteratedFDeriv ℝ m (⇑f) (L x)‖) := by ring
      _ ≤ (m : ℝ) * (2 : ℝ) ^ m * ((2 : ℝ) ^ k * SchwartzMap.seminorm ℂ k m f) * δ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ k m f (L x)) (by positivity))
            (by positivity)) hδ_nn
      _ = B₁ * δ := by dsimp only [B₁]; ring
  have hpart2 : ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (⇑f) (L x) - iteratedFDeriv ℝ m (⇑f) x‖ ≤ B₂ * δ := by
    by_cases hx0 : x = 0
    · subst hx0; simp [L.map_zero]; positivity
    · have hxn_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx0
      have hxp_pos : 0 < ‖x‖ ^ (k + 1) := pow_pos hxn_pos (k + 1)
      have hdiff : ∀ y ∈ segment ℝ x (L x), DifferentiableAt ℝ (iteratedFDeriv ℝ m (⇑f)) y :=
        fun y _ => (f.smooth (m + 1)).differentiable_iteratedFDeriv (by exact_mod_cast Nat.lt_succ_self m) y
      have hbound : ∀ y ∈ segment ℝ x (L x),
          ‖fderiv ℝ (iteratedFDeriv ℝ m (⇑f)) y‖ ≤ B₂ / ‖x‖ ^ (k + 1) := by
        intro y hy
        rw [le_div_iff₀ hxp_pos, mul_comm, norm_fderiv_iteratedFDeriv]
        have hpow : ‖x‖ ^ (k + 1) ≤ (2 : ℝ) ^ (k + 1) * ‖y‖ ^ (k + 1) := by
          simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg x) (hseg_norm y hy) (k + 1)
        calc ‖x‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (m + 1) (⇑f) y‖
            ≤ ((2 : ℝ) ^ (k + 1) * ‖y‖ ^ (k + 1)) * ‖iteratedFDeriv ℝ (m + 1) (⇑f) y‖ :=
              mul_le_mul_of_nonneg_right hpow (norm_nonneg _)
          _ = (2 : ℝ) ^ (k + 1) * (‖y‖ ^ (k + 1) * ‖iteratedFDeriv ℝ (m + 1) (⇑f) y‖) := by ring
          _ ≤ B₂ := mul_le_mul_of_nonneg_left (SchwartzMap.le_seminorm ℂ (k + 1) (m + 1) f y) (by positivity)
      have hmvt := (convex_segment x (L x)).norm_image_sub_le_of_norm_fderiv_le hdiff hbound
        (left_mem_segment ℝ x (L x)) (right_mem_segment ℝ x (L x))
      have hstep_norm : ‖L x - x‖ ≤ δ * ‖x‖ := (L - ContinuousLinearMap.id ℝ Momentum).le_opNorm x
      calc ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (⇑f) (L x) - iteratedFDeriv ℝ m (⇑f) x‖
          ≤ ‖x‖ ^ k * (B₂ / ‖x‖ ^ (k + 1) * ‖L x - x‖) :=
            mul_le_mul_of_nonneg_left hmvt (pow_nonneg (norm_nonneg x) k)
        _ ≤ ‖x‖ ^ k * (B₂ / ‖x‖ ^ (k + 1) * (δ * ‖x‖)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep_norm (by positivity))
              (pow_nonneg (norm_nonneg x) k)
        _ = B₂ * δ := by
            rw [pow_succ]; field_simp [hxn_pos.ne']
  calc ‖x‖ ^ k * ‖(iteratedFDeriv ℝ m (⇑f) (L x)).compContinuousLinearMap (fun _ => L) -
        iteratedFDeriv ℝ m (⇑f) x‖
      ≤ ‖x‖ ^ k * (‖(iteratedFDeriv ℝ m (⇑f) (L x)).compContinuousLinearMap (fun _ => L) -
          iteratedFDeriv ℝ m (⇑f) (L x)‖ +
          ‖iteratedFDeriv ℝ m (⇑f) (L x) - iteratedFDeriv ℝ m (⇑f) x‖) :=
        mul_le_mul_of_nonneg_left htri (pow_nonneg (norm_nonneg x) k)
    _ = ‖x‖ ^ k * ‖(iteratedFDeriv ℝ m (⇑f) (L x)).compContinuousLinearMap (fun _ => L) -
          iteratedFDeriv ℝ m (⇑f) (L x)‖ +
        ‖x‖ ^ k * ‖iteratedFDeriv ℝ m (⇑f) (L x) - iteratedFDeriv ℝ m (⇑f) x‖ := mul_add _ _ _
    _ ≤ B₁ * δ + B₂ * δ := add_le_add hpart1 hpart2
    _ = (B₁ + B₂) * δ := by ring

/-- Continuity at `1 ∈ SL2C` of the Lorentz pullback `A ↦ poincareTestAct (poincareRot A) f`. -/
theorem tendsto_poincareTestAct_rot_one (f : TestFn4D) :
    Tendsto (fun A : SL2C => poincareTestAct (poincareRot A) f) (𝓝 1) (𝓝 f) := by
  rw [(schwartz_withSeminorms ℂ Momentum ℂ).tendsto_nhds
    (fun A : SL2C => poincareTestAct (poincareRot A) f) f]
  intro ⟨k, m⟩ ε hε
  let B : ℝ := (m : ℝ) * (2 : ℝ) ^ m * (2 : ℝ) ^ k * SchwartzMap.seminorm ℂ k m f +
    (2 : ℝ) ^ (k + 1) * SchwartzMap.seminorm ℂ (k + 1) (m + 1) f
  have hB_nn : 0 ≤ B := by positivity
  let η : ℝ := min (1 / 2) (ε / (B + 1))
  have hη : 0 < η := lt_min (by norm_num) (div_pos hε (by linarith))
  have hev := tendsto_opNorm_sl2ActCLM_inv_sub_id.eventually (Metric.ball_mem_nhds (0 : ℝ) hη)
  refine hev.mono fun A hA => ?_
  have hlt : ‖sl2ActCLM A⁻¹ - ContinuousLinearMap.id ℝ Momentum‖ < η := by
    simpa [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (norm_nonneg _)] using hA
  have hle12 : ‖sl2ActCLM A⁻¹ - ContinuousLinearMap.id ℝ Momentum‖ ≤ 1 / 2 :=
    hlt.le.trans (min_le_left _ _)
  calc SchwartzMap.seminorm ℂ k m (poincareTestAct (poincareRot A) f - f)
      ≤ B * ‖sl2ActCLM A⁻¹ - ContinuousLinearMap.id ℝ Momentum‖ :=
        seminorm_poincareRot_sub_le k m f A hle12
    _ ≤ (B + 1) * ‖sl2ActCLM A⁻¹ - ContinuousLinearMap.id ℝ Momentum‖ :=
        mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)
    _ < (B + 1) * (ε / (B + 1)) :=
        mul_lt_mul_of_pos_left (hlt.trans_le (min_le_right _ _)) (by linarith)
    _ = ε := mul_div_cancel₀ ε (by linarith)

/-- Continuity at `1 ∈ PoincareCover` of the Poincaré pullback `g ↦ poincareTestAct g f`. -/
theorem tendsto_poincareTestAct_one (f : TestFn4D) :
    Tendsto (fun g : PoincareCover => poincareTestAct g f) (𝓝 1) (𝓝 f) := by
  rw [(schwartz_withSeminorms ℂ Momentum ℂ).tendsto_nhds
    (fun g : PoincareCover => poincareTestAct g f) f]
  intro ⟨k, m⟩ ε hε
  have htrans_small : ∀ᶠ g : PoincareCover in 𝓝 1, ‖g.trans‖ ≤ 1 := by
    have h0 : Tendsto (fun g : PoincareCover => g.trans) (𝓝 1) (𝓝 0) :=
      continuous_poincareCover_trans.tendsto 1
    exact (h0.eventually (Metric.ball_mem_nhds (0 : Momentum) zero_lt_one)).mono fun g hg =>
      (by simpa [Metric.mem_ball, dist_eq_norm] using hg : ‖g.trans‖ < 1).le
  have htrans_f : ∀ᶠ g : PoincareCover in 𝓝 1,
      SchwartzMap.seminorm ℂ k m (poincareTestAct (poincareTrans g.trans) f - f) < ε / 2 := by
    have hcont : Tendsto (fun g : PoincareCover => poincareTestAct (poincareTrans g.trans) f)
        (𝓝 1) (𝓝 f) := by
      have h0 : poincareTestAct (poincareTrans 0) f = f := by
        ext x; simp [poincareTestAct_apply, poincareTrans, sl2Act_one]
      have h1 : (1 : PoincareCover).trans = 0 := rfl
      have ht := ((continuous_poincareTrans_testFn f).comp continuous_poincareCover_trans).tendsto 1
      change Tendsto (fun g : PoincareCover => poincareTestAct (poincareTrans g.trans) f) (𝓝 1)
        (𝓝 (poincareTestAct (poincareTrans (1 : PoincareCover).trans) f)) at ht
      rwa [h1, h0] at ht
    exact ((schwartz_withSeminorms ℂ Momentum ℂ).tendsto_nhds _ _).mp hcont (k, m) (ε / 2) (half_pos hε)
  have hrot_cont : Tendsto (fun g : PoincareCover => poincareTestAct (poincareRot g.rot) f)
      (𝓝 1) (𝓝 f) :=
    (tendsto_poincareTestAct_rot_one f).comp (continuous_poincareCover_rot.tendsto 1)
  have hrot_k : ∀ᶠ g : PoincareCover in 𝓝 1,
      SchwartzMap.seminorm ℂ k m (poincareTestAct (poincareRot g.rot) f - f) <
        ε / (4 * (2 : ℝ) ^ k) :=
    ((schwartz_withSeminorms ℂ Momentum ℂ).tendsto_nhds _ _).mp hrot_cont (k, m)
      (ε / (4 * (2 : ℝ) ^ k)) (by positivity)
  have hrot_0 : ∀ᶠ g : PoincareCover in 𝓝 1,
      SchwartzMap.seminorm ℂ 0 m (poincareTestAct (poincareRot g.rot) f - f) <
        ε / (4 * (2 : ℝ) ^ k) :=
    ((schwartz_withSeminorms ℂ Momentum ℂ).tendsto_nhds _ _).mp hrot_cont (0, m)
      (ε / (4 * (2 : ℝ) ^ k)) (by positivity)
  filter_upwards [htrans_small, htrans_f, hrot_k, hrot_0] with g hg_le hg_tr hg_rk hg_r0
  have hsplit : poincareTestAct g f - f =
      poincareTestAct (poincareTrans g.trans) (poincareTestAct (poincareRot g.rot) f - f) +
        (poincareTestAct (poincareTrans g.trans) f - f) := by
    ext x; simp [poincareTestAct_apply, poincareTrans, poincareRot, sl2Act_one]
  rw [hsplit]
  have htri := map_add_le_add (SchwartzMap.seminorm ℂ k m)
    (poincareTestAct (poincareTrans g.trans) (poincareTestAct (poincareRot g.rot) f - f))
    (poincareTestAct (poincareTrans g.trans) f - f)
  have h1 := seminorm_poincareTrans_le k m g.trans (poincareTestAct (poincareRot g.rot) f - f)
  have hpow1 : ‖g.trans‖ ^ k ≤ 1 := pow_le_one₀ (norm_nonneg _) hg_le
  have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  have hbound1 : SchwartzMap.seminorm ℂ k m
      (poincareTestAct (poincareTrans g.trans) (poincareTestAct (poincareRot g.rot) f - f)) < ε / 2 := by
    calc SchwartzMap.seminorm ℂ k m
          (poincareTestAct (poincareTrans g.trans) (poincareTestAct (poincareRot g.rot) f - f))
        ≤ (2 : ℝ) ^ k * (SchwartzMap.seminorm ℂ k m (poincareTestAct (poincareRot g.rot) f - f) +
            ‖g.trans‖ ^ k * SchwartzMap.seminorm ℂ 0 m (poincareTestAct (poincareRot g.rot) f - f)) := h1
      _ ≤ (2 : ℝ) ^ k * (SchwartzMap.seminorm ℂ k m (poincareTestAct (poincareRot g.rot) f - f) +
            1 * SchwartzMap.seminorm ℂ 0 m (poincareTestAct (poincareRot g.rot) f - f)) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl
            (mul_le_mul_of_nonneg_right hpow1 (apply_nonneg _ _))) h2k_pos.le
      _ < (2 : ℝ) ^ k * (ε / (4 * (2 : ℝ) ^ k) + ε / (4 * (2 : ℝ) ^ k)) := by
          rw [one_mul]
          exact mul_lt_mul_of_pos_left (add_lt_add hg_rk hg_r0) h2k_pos
      _ = ε / 2 := by field_simp [h2k_pos.ne']; ring
  change SchwartzMap.seminorm ℂ k m _ < ε
  linarith

/-- Full continuity of the Poincaré pullback `g ↦ poincareTestAct g f` from `PoincareCover` to `TestFn4D`. -/
theorem continuous_poincareTestAct (f : TestFn4D) :
    Continuous fun g : PoincareCover => poincareTestAct g f := by
  rw [continuous_iff_continuousAt]
  intro g₀
  have hclm : Continuous fun h : TestFn4D => poincareTestAct g₀ h :=
    ((SchwartzMap.compSubConstCLM ℂ g₀.trans).comp
      (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (sl2ActCLE g₀.rot⁻¹))).continuous
  have hcomp : Tendsto (fun g : PoincareCover => poincareTestAct g₀ (poincareTestAct (g₀⁻¹ * g) f))
      (𝓝 g₀) (𝓝 (poincareTestAct g₀ f)) := by
    have hmul : Tendsto (fun g : PoincareCover => g₀⁻¹ * g) (𝓝 g₀) (𝓝 1) := by
      simpa only [inv_mul_cancel] using (continuous_const_mul g₀⁻¹).tendsto g₀
    exact (hclm.tendsto f).comp ((tendsto_poincareTestAct_one f).comp hmul)
  have heq : (fun g : PoincareCover => poincareTestAct g₀ (poincareTestAct (g₀⁻¹ * g) f)) =
      (fun g : PoincareCover => poincareTestAct g f) := by
    funext g; ext x
    simp only [poincareTestAct_apply]
    have hact : sl2Act (g₀⁻¹ * g).rot⁻¹ (sl2Act g₀.rot⁻¹ (x - g₀.trans) - (g₀⁻¹ * g).trans) =
        sl2Act g.rot⁻¹ (x - g.trans) := by
      have h1 : (g₀⁻¹ * g).rot = g₀.rot⁻¹ * g.rot := rfl
      have h2 : (g₀⁻¹ * g).trans = -sl2Act g₀.rot⁻¹ g₀.trans + sl2Act g₀.rot⁻¹ g.trans := by
        change g₀⁻¹.trans + sl2Act g₀⁻¹.rot g.trans = _
        rfl
      rw [h1, mul_inv_rev, inv_inv, h2, sl2Act_mul]
      congr 1
      have hcancel (y : Momentum) : sl2Act g₀.rot (sl2Act g₀.rot⁻¹ y) = y := by
        rw [← sl2Act_mul, mul_inv_cancel, sl2Act_one]
      change sl2ActCLE g₀.rot
        (sl2Act g₀.rot⁻¹ (x - g₀.trans) - (-sl2Act g₀.rot⁻¹ g₀.trans + sl2Act g₀.rot⁻¹ g.trans)) =
        x - g.trans
      rw [map_sub, map_add, map_neg]
      change sl2Act g₀.rot (sl2Act g₀.rot⁻¹ (x - g₀.trans)) -
        (-sl2Act g₀.rot (sl2Act g₀.rot⁻¹ g₀.trans) + sl2Act g₀.rot (sl2Act g₀.rot⁻¹ g.trans)) =
        x - g.trans
      rw [hcancel, hcancel, hcancel]; abel
    rw [hact]
  rw [ContinuousAt]
  simpa only [heq] using hcomp

end
end SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
