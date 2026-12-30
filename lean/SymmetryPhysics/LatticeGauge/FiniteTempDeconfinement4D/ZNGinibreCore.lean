/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.ZNDiracComb

/-!
# Exact `ℤ_N` Ginibre Second Correlation Inequality (`G₂`), Coupling Monotonicity & Pinning

Derives the discrete `ℤ_N` (`N ≥ 1`) Ginibre `G₂` correlation inequality and its two core
consequences on any finite index type `ι` (`a : ι → ZMod N`):
1. `zn_ginibre_G2_cos`: `⟨cos(k·a)⟩ ⟨cos(l·a)⟩ ≤ ⟨cos(k·a) cos(l·a)⟩` for any ferromagnetic
   Boltzmann weight `W(a) = ∏_{α ∈ s} exp(J α * znCos N (∑ i, c α i * a i))` (`J α ≥ 0`).
2. `zn_expect_cos_mono_coupling`: increasing couplings `0 ≤ J₁ α ≤ J₂ α` increases
   `⟨znCos N (∑ i, k i * a i)⟩`.
3. `zn_expect_cos_le_pin_subset`: pinning any subset `S ⊆ ι` of spins to `0` (`a i = 0` for `i ∈ S`)
   increases `⟨znCos N (∑ i, k i * a i)⟩`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D

open scoped BigOperators Real ENNReal
open MeasureTheory Filter
open SymmetryPhysics.LatticeGauge.U1D4Strong
open SymmetryPhysics.LatticeGauge.U1Deconfinement

noncomputable section

/-- Ferromagnetic `ℤ_N` Boltzmann weight `∏_{α ∈ s} exp(J α * cos(2π (c α · a) / N))`. -/
def znFerroWeight {ι κ : Type*} [Fintype ι] (N : ℕ) (s : Finset κ)
    (J : κ → ℝ) (c : κ → ι → ℤ) (a : ι → ZMod N) : ℝ :=
  ∏ α ∈ s, Real.exp (J α * znCos N (∑ i : ι, (c α i : ZMod N) * a i))

lemma znFerroWeight_pos {ι κ : Type*} [Fintype ι] (N : ℕ) (s : Finset κ)
    (J : κ → ℝ) (c : κ → ι → ℤ) (a : ι → ZMod N) : 0 < znFerroWeight N s J c a :=
  Finset.prod_pos fun _ _ => Real.exp_pos _

/-- **Exact `ℤ_N` Ginibre Second Correlation Inequality (`G₂`):**
For every `N ≥ 1`, finite index sets `ι, κ`, couplings `J α ≥ 0`, and integer linear forms `c, k, l`,
`⟨cos(k·a)⟩ ⟨cos(l·a)⟩ ≤ ⟨cos(k·a) cos(l·a)⟩`. -/
theorem zn_ginibre_G2_cos {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (N : ℕ) [NeZero N] (s : Finset κ) {J : κ → ℝ} (hJ : ∀ α ∈ s, 0 ≤ J α)
    (c : κ → ι → ℤ) (k l : ι → ℤ) :
    (∑ a : ι → ZMod N, znCos N (∑ i, (k i : ZMod N) * a i) * znFerroWeight N s J c a) *
      (∑ a : ι → ZMod N, znCos N (∑ i, (l i : ZMod N) * a i) * znFerroWeight N s J c a) ≤
    (∑ a : ι → ZMod N, znFerroWeight N s J c a) *
      (∑ a : ι → ZMod N, znCos N (∑ i, (k i : ZMod N) * a i) *
        znCos N (∑ i, (l i : ZMod N) * a i) * znFerroWeight N s J c a) := by
  let W : U1Torus ι → ℝ := fun θ =>
    ∏ α ∈ s, Real.exp (J α * u1Cos (∑ i : ι, (c α i) • θ i))
  have hW : IsGinibreWeight W := by
    refine isGinibreWeight_finset_prod s _ fun α hα => ?_
    let Lα : U1Torus ι →+ U1 :=
      { toFun := fun θ => ∑ i : ι, (c α i) • θ i
        map_zero' := by simp
        map_add' := fun u v => by simp [smul_add, Finset.sum_add_distrib] }
    have hLα : Continuous Lα :=
      continuous_finsetSum _ fun i _ => (continuous_zsmul (c α i)).comp (continuous_apply i)
    exact isGinibreWeight_exp_cos_comp (hJ α hα) Lα hLα
  let K : ℕ → U1Torus ι → ℝ := fun M θ => ∏ i : ι, expCosComb1 N M (θ i)
  have hKM : ∀ M : ℕ, IsGinibreWeight (K M) := fun M => by
    refine isGinibreWeight_finset_prod Finset.univ _ fun i _ => ?_
    let Li : U1Torus ι →+ U1 :=
      { toFun := fun θ => N • θ i, map_zero' := by simp, map_add' := fun u v => by simp [smul_add] }
    exact isGinibreWeight_exp_cos_comp (Nat.cast_nonneg M) Li ((continuous_nsmul N).comp (continuous_apply i))
  have hLimF := tendsto_expCosComb_u1Torus N (fun θ => u1TorusCos k θ * W θ)
    ((continuous_u1TorusCos k).mul hW.1)
  have hLimG := tendsto_expCosComb_u1Torus N (fun θ => u1TorusCos l θ * W θ)
    ((continuous_u1TorusCos l).mul hW.1)
  have hLimW := tendsto_expCosComb_u1Torus N W hW.1
  have hLimFG := tendsto_expCosComb_u1Torus N (fun θ => u1TorusCos k θ * u1TorusCos l θ * W θ)
    (((continuous_u1TorusCos k).mul (continuous_u1TorusCos l)).mul hW.1)
  have hLe := le_of_tendsto_of_tendsto (hLimF.mul hLimG) (hLimW.mul hLimFG)
    (Eventually.of_forall fun M => by
      have hG2 := ginibre_G2_posCos (isGinibreWeight_mul hW (hKM M))
        (isPosCos_u1TorusCos k) (isPosCos_u1TorusCos l)
      have hDiv := div_le_div_of_nonneg_right hG2
        (sq_nonneg (∫ θ : U1Torus ι, K M θ ∂(μU1Torus ι)))
      have hEq1 : (∫ θ, u1TorusCos k θ * (W θ * K M θ) ∂(μU1Torus ι)) =
          ∫ θ, (u1TorusCos k θ * W θ) * K M θ ∂(μU1Torus ι) :=
        integral_congr_ae (Filter.Eventually.of_forall fun θ => by ring)
      have hEq2 : (∫ θ, u1TorusCos l θ * (W θ * K M θ) ∂(μU1Torus ι)) =
          ∫ θ, (u1TorusCos l θ * W θ) * K M θ ∂(μU1Torus ι) :=
        integral_congr_ae (Filter.Eventually.of_forall fun θ => by ring)
      have hEq3 : (∫ θ, u1TorusCos k θ * u1TorusCos l θ * (W θ * K M θ) ∂(μU1Torus ι)) =
          ∫ θ, (u1TorusCos k θ * u1TorusCos l θ * W θ) * K M θ ∂(μU1Torus ι) :=
        integral_congr_ae (Filter.Eventually.of_forall fun θ => by ring)
      rw [hEq1, hEq2, hEq3] at hDiv
      simpa only [sq, mul_div_mul_comm] using hDiv)
  have hWzn : ∀ a : ι → ZMod N, W (fun i => znToU1 N (a i)) = znFerroWeight N s J c a := fun a =>
    Finset.prod_congr rfl fun α _ => by rw [u1Cos_linear_znToU1]
  simp_rw [u1TorusCos_znToU1, hWzn] at hLe
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hPowPos : (0 : ℝ) < (((N : ℝ)⁻¹) ^ Fintype.card ι) ^ 2 := by positivity
  exact le_of_mul_le_mul_left (by nlinarith [hLe]) hPowPos

/-- **Exact `ℤ_N` Coupling Monotonicity:** increasing ferromagnetic couplings `0 ≤ J₁ α ≤ J₂ α`
monotonically increases the expectation of every cosine observable `znCos N (∑ i, k i * a i)`. -/
theorem zn_expect_cos_mono_coupling {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (N : ℕ) [NeZero N] (s : Finset κ) {J₁ J₂ : κ → ℝ}
    (hJ₁ : ∀ α ∈ s, 0 ≤ J₁ α) (hLe : ∀ α ∈ s, J₁ α ≤ J₂ α)
    (c : κ → ι → ℤ) (k : ι → ℤ) :
    (∑ a : ι → ZMod N, znCos N (∑ i, (k i : ZMod N) * a i) * znFerroWeight N s J₁ c a) /
      (∑ a : ι → ZMod N, znFerroWeight N s J₁ c a) ≤
    (∑ a : ι → ZMod N, znCos N (∑ i, (k i : ZMod N) * a i) * znFerroWeight N s J₂ c a) /
      (∑ a : ι → ZMod N, znFerroWeight N s J₂ c a) := by
  let Jt : ℝ → κ → ℝ := fun t α => J₁ α + t * (J₂ α - J₁ α)
  let N_fn : ℝ → ℝ := fun t =>
    ∑ a : ι → ZMod N, znCos N (∑ i, (k i : ZMod N) * a i) * znFerroWeight N s (Jt t) c a
  let D_fn : ℝ → ℝ := fun t => ∑ a : ι → ZMod N, znFerroWeight N s (Jt t) c a
  let f : ℝ → ℝ := fun t => N_fn t / D_fn t
  have hDpos : ∀ t : ℝ, 0 < D_fn t := fun t =>
    Finset.sum_pos (fun a _ => znFerroWeight_pos N s (Jt t) c a) Finset.univ_nonempty
  have hW_deriv : ∀ (t : ℝ) (a : ι → ZMod N),
      HasDerivAt (fun u => znFerroWeight N s (Jt u) c a)
        ((∑ α ∈ s, (J₂ α - J₁ α) * znCos N (∑ i, (c α i : ZMod N) * a i)) *
          znFerroWeight N s (Jt t) c a) t := fun t a => by
    have hEq : (fun u => znFerroWeight N s (Jt u) c a) =
        fun u => Real.exp (∑ α ∈ s, Jt u α * znCos N (∑ i, (c α i : ZMod N) * a i)) :=
      funext fun u => by unfold znFerroWeight; rw [Real.exp_sum]
    rw [hEq]
    have hSumD : HasDerivAt (fun u => ∑ α ∈ s, Jt u α * znCos N (∑ i, (c α i : ZMod N) * a i))
        (∑ α ∈ s, (J₂ α - J₁ α) * znCos N (∑ i, (c α i : ZMod N) * a i)) t := by
      refine HasDerivAt.fun_sum fun α _ => ?_
      have h1 : HasDerivAt (fun u => J₁ α + u * (J₂ α - J₁ α)) (J₂ α - J₁ α) t := by
        have h := ((hasDerivAt_id' t).mul_const (J₂ α - J₁ α)).const_add (J₁ α)
        rwa [one_mul] at h
      exact h1.mul_const _
    have hExp := hSumD.exp
    have hVal : Real.exp (∑ α ∈ s, Jt t α * znCos N (∑ i, (c α i : ZMod N) * a i)) =
        znFerroWeight N s (Jt t) c a := (congrFun hEq t).symm
    rw [hVal, mul_comm] at hExp
    exact hExp
  have hN_deriv : ∀ t : ℝ, HasDerivAt N_fn
      (∑ a : ι → ZMod N, znCos N (∑ i, (k i : ZMod N) * a i) *
        ((∑ α ∈ s, (J₂ α - J₁ α) * znCos N (∑ i, (c α i : ZMod N) * a i)) *
          znFerroWeight N s (Jt t) c a)) t := fun t =>
    HasDerivAt.fun_sum fun a _ => (hW_deriv t a).const_mul _
  have hD_deriv : ∀ t : ℝ, HasDerivAt D_fn
      (∑ a : ι → ZMod N,
        ((∑ α ∈ s, (J₂ α - J₁ α) * znCos N (∑ i, (c α i : ZMod N) * a i)) *
          znFerroWeight N s (Jt t) c a)) t := fun t =>
    HasDerivAt.fun_sum fun a _ => hW_deriv t a
  have hf_mono : MonotoneOn f (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1) ?_ ?_ ?_
    · exact fun t _ =>
        (((hN_deriv t).div (hD_deriv t) (ne_of_gt (hDpos t))).continuousAt).continuousWithinAt
    · exact fun t _ =>
        ((hN_deriv t).div (hD_deriv t) (ne_of_gt (hDpos t))).differentiableAt.differentiableWithinAt
    · intro t ht
      have hDiv := (hN_deriv t).div (hD_deriv t) (ne_of_gt (hDpos t))
      have hDeriv : deriv f t = _ := hDiv.deriv
      rw [hDeriv]
      refine div_nonneg ?_ (sq_nonneg _)
      have hJt_nn : ∀ α ∈ s, 0 ≤ Jt t α := fun α hα => by
        have ht0 : 0 ≤ t := (interior_subset ht).1
        have := hJ₁ α hα; have := hLe α hα
        dsimp only [Jt]; nlinarith
      have hSplitNum :
          (∑ a : ι → ZMod N, znCos N (∑ i, (k i : ZMod N) * a i) *
            ((∑ α ∈ s, (J₂ α - J₁ α) * znCos N (∑ i, (c α i : ZMod N) * a i)) *
              znFerroWeight N s (Jt t) c a)) * D_fn t -
          N_fn t * (∑ a : ι → ZMod N,
            ((∑ α ∈ s, (J₂ α - J₁ α) * znCos N (∑ i, (c α i : ZMod N) * a i)) *
              znFerroWeight N s (Jt t) c a)) =
          ∑ α ∈ s, (J₂ α - J₁ α) *
            (D_fn t * (∑ a : ι → ZMod N, znCos N (∑ i, (k i : ZMod N) * a i) *
                znCos N (∑ i, (c α i : ZMod N) * a i) * znFerroWeight N s (Jt t) c a) -
              N_fn t * (∑ a : ι → ZMod N, znCos N (∑ i, (c α i : ZMod N) * a i) *
                znFerroWeight N s (Jt t) c a)) := by
        have h1 : ∑ a : ι → ZMod N, znCos N (∑ i, (k i : ZMod N) * a i) *
            ((∑ α ∈ s, (J₂ α - J₁ α) * znCos N (∑ i, (c α i : ZMod N) * a i)) *
              znFerroWeight N s (Jt t) c a) =
            ∑ α ∈ s, (J₂ α - J₁ α) * ∑ a : ι → ZMod N,
              znCos N (∑ i, (k i : ZMod N) * a i) * znCos N (∑ i, (c α i : ZMod N) * a i) *
                znFerroWeight N s (Jt t) c a := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun a _ => by ring
        have h2 : ∑ a : ι → ZMod N,
            ((∑ α ∈ s, (J₂ α - J₁ α) * znCos N (∑ i, (c α i : ZMod N) * a i)) *
              znFerroWeight N s (Jt t) c a) =
            ∑ α ∈ s, (J₂ α - J₁ α) * ∑ a : ι → ZMod N,
              znCos N (∑ i, (c α i : ZMod N) * a i) * znFerroWeight N s (Jt t) c a := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun α _ => Finset.sum_congr rfl fun a _ => by ring
        rw [h1, h2, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun α _ => by ring
      rw [hSplitNum]
      refine Finset.sum_nonneg fun α hα => mul_nonneg (sub_nonneg.mpr (hLe α hα)) ?_
      have hG2 := zn_ginibre_G2_cos N s hJt_nn c k (c α)
      dsimp only [D_fn, N_fn]; linarith
  have hRes := hf_mono (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  have hJ0 : Jt 0 = J₁ := by funext α; simp [Jt]
  have hJ1 : Jt 1 = J₂ := by funext α; simp [Jt]
  simpa only [f, N_fn, D_fn, hJ0, hJ1] using hRes

/-- **Exact `ℤ_N` Pinning Monotonicity:** restricting the ensemble to configurations with
`a i = 0` for all `i ∈ S` monotonically increases `⟨znCos N (∑ i, k i * a i)⟩`. -/
theorem zn_expect_cos_le_pin_subset {ι κ : Type*} [Fintype ι] [DecidableEq ι] [DecidableEq κ]
    (N : ℕ) [NeZero N] (hN : 2 ≤ N) (s : Finset κ) {J : κ → ℝ} (hJ : ∀ α ∈ s, 0 ≤ J α)
    (c : κ → ι → ℤ) (k : ι → ℤ) (S : Finset ι) :
    (∑ a : ι → ZMod N, znCos N (∑ i, (k i : ZMod N) * a i) * znFerroWeight N s J c a) /
      (∑ a : ι → ZMod N, znFerroWeight N s J c a) ≤
    (∑ a ∈ (Finset.univ : Finset (ι → ZMod N)).filter (fun a => ∀ i ∈ S, a i = 0),
        znCos N (∑ i, (k i : ZMod N) * a i) * znFerroWeight N s J c a) /
      (∑ a ∈ (Finset.univ : Finset (ι → ZMod N)).filter (fun a => ∀ i ∈ S, a i = 0),
        znFerroWeight N s J c a) := by
  let extS : Finset (κ ⊕ ι) := s.map ⟨Sum.inl, Sum.inl_injective⟩ ∪ S.map ⟨Sum.inr, Sum.inr_injective⟩
  let cExt : κ ⊕ ι → ι → ℤ
    | Sum.inl α => c α
    | Sum.inr i₀ => fun i => if i = i₀ then 1 else 0
  let J0 : κ ⊕ ι → ℝ
    | Sum.inl α => J α
    | Sum.inr _ => 0
  let Jh : ℝ → κ ⊕ ι → ℝ := fun h x => match x with
    | Sum.inl α => J α
    | Sum.inr _ => h
  have hDisj : Disjoint (s.map ⟨Sum.inl, Sum.inl_injective⟩) (S.map ⟨Sum.inr, Sum.inr_injective⟩) :=
    Finset.disjoint_left.mpr fun x hx1 hx2 => by
      rcases Finset.mem_map.mp hx1 with ⟨_, _, rfl⟩
      rcases Finset.mem_map.mp hx2 with ⟨_, _, h⟩; cases h
  have hW0 : ∀ a : ι → ZMod N, znFerroWeight N extS J0 cExt a = znFerroWeight N s J c a := fun a => by
    unfold znFerroWeight
    rw [Finset.prod_union hDisj, Finset.prod_map, Finset.prod_map]
    simp [J0, cExt]
  have hWh : ∀ (h : ℝ) (a : ι → ZMod N),
      znFerroWeight N extS (Jh h) cExt a * Real.exp (-h * (S.card : ℝ)) =
        znFerroWeight N s J c a *
          ∏ i ∈ S, Real.exp (h * (znCos N (a i) - 1)) := fun h a => by
    unfold znFerroWeight
    rw [Finset.prod_union hDisj, Finset.prod_map, Finset.prod_map, mul_assoc]
    congr 1
    · rw [← Real.exp_sum, ← Real.exp_sum, ← Real.exp_add]
      congr 1
      have h1 : ∀ i ∈ S, (∑ j : ι, (cExt (Sum.inr i) j : ZMod N) * a j) = a i := fun i _ => by
        simp [cExt]
      calc (∑ i ∈ S, Jh h (Sum.inr i) * znCos N (∑ j : ι, (cExt (Sum.inr i) j : ZMod N) * a j)) +
              (-h * (S.card : ℝ))
          = (∑ i ∈ S, h * znCos N (a i)) - ∑ _i ∈ S, h := by
            have hS : (∑ i ∈ S, Jh h (Sum.inr i) * znCos N (∑ j : ι, (cExt (Sum.inr i) j : ZMod N) * a j)) =
                ∑ i ∈ S, h * znCos N (a i) :=
              Finset.sum_congr rfl fun i hi => by dsimp only [Jh]; rw [h1 i hi]
            rw [hS, Finset.sum_const, nsmul_eq_mul]; ring
        _ = ∑ i ∈ S, h * (znCos N (a i) - 1) := by
            rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  have hMonoH : ∀ h : ℝ, 0 ≤ h →
      (∑ a : ι → ZMod N, znCos N (∑ i, (k i : ZMod N) * a i) * znFerroWeight N s J c a) /
        (∑ a : ι → ZMod N, znFerroWeight N s J c a) ≤
      (∑ a : ι → ZMod N, znCos N (∑ i, (k i : ZMod N) * a i) *
          (znFerroWeight N s J c a * ∏ i ∈ S, Real.exp (h * (znCos N (a i) - 1)))) /
        (∑ a : ι → ZMod N,
          (znFerroWeight N s J c a * ∏ i ∈ S, Real.exp (h * (znCos N (a i) - 1)))) := fun h hh => by
    have h1 := zn_expect_cos_mono_coupling N extS (J₁ := J0) (J₂ := Jh h)
      (fun x hx => by
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · rcases Finset.mem_map.mp hx1 with ⟨α, hα, rfl⟩; exact hJ α hα
        · rcases Finset.mem_map.mp hx2 with ⟨i, _, rfl⟩; exact le_refl 0)
      (fun x hx => by
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · rcases Finset.mem_map.mp hx1 with ⟨α, _, rfl⟩; exact le_refl _
        · rcases Finset.mem_map.mp hx2 with ⟨i, _, rfl⟩; exact hh) cExt k
    simp_rw [hW0] at h1
    refine h1.trans_eq ?_
    have hPos : Real.exp (-h * (S.card : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
    rw [← mul_div_mul_right _ _ hPos, Finset.sum_mul, Finset.sum_mul]
    congr 1
    · exact Finset.sum_congr rfl fun a _ => by rw [mul_assoc, hWh]
    · exact Finset.sum_congr rfl fun a _ => hWh h a
  have hTermLim : ∀ a : ι → ZMod N,
      Tendsto (fun h : ℝ => ∏ i ∈ S, Real.exp (h * (znCos N (a i) - 1))) atTop
        (nhds (if ∀ i ∈ S, a i = 0 then (1 : ℝ) else 0)) := fun a => by
    split_ifs with ha
    · have hEq : (fun h : ℝ => ∏ i ∈ S, Real.exp (h * (znCos N (a i) - 1))) = fun _ => 1 :=
        funext fun h => Finset.prod_eq_one fun i hi => by
          rw [ha i hi, znCos_zero, sub_self, mul_zero, Real.exp_zero]
      rw [hEq]; exact tendsto_const_nhds
    · push Not at ha; rcases ha with ⟨i₀, hi₀, hai₀⟩
      have hNeg : znCos N (a i₀) - 1 < 0 := by
        linarith [znCos_le_cos_two_pi_div hN hai₀, one_sub_cos_two_pi_div_pos hN]
      have hAllLe : ∀ (h : ℝ), 0 ≤ h →
          ∏ i ∈ S, Real.exp (h * (znCos N (a i) - 1)) ≤ Real.exp (h * (znCos N (a i₀) - 1)) := fun h hh => by
        rw [← Finset.mul_prod_erase S _ hi₀]
        have hRest : ∏ i ∈ S.erase i₀, Real.exp (h * (znCos N (a i) - 1)) ≤ 1 :=
          Finset.prod_le_one (fun _ _ => (Real.exp_pos _).le) fun i _ =>
            Real.exp_le_one_iff.mpr (mul_nonpos_of_nonneg_of_nonpos hh (by
              have := (abs_le.mp (Real.abs_cos_le_one (znAngle N (a i)))).2; unfold znCos; linarith))
        nlinarith [Real.exp_pos (h * (znCos N (a i₀) - 1))]
      have hTend0 : Tendsto (fun h : ℝ => Real.exp (h * (znCos N (a i₀) - 1))) atTop (nhds 0) :=
        Real.tendsto_exp_atBot.comp (Tendsto.atTop_mul_const_of_neg hNeg tendsto_id)
      exact squeeze_zero' (Eventually.of_forall fun h => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)
        (eventually_atTop.mpr ⟨0, hAllLe⟩) hTend0
  have hNumLim : Tendsto (fun h : ℝ =>
      ∑ a : ι → ZMod N, znCos N (∑ i, (k i : ZMod N) * a i) *
        (znFerroWeight N s J c a * ∏ i ∈ S, Real.exp (h * (znCos N (a i) - 1)))) atTop
      (nhds (∑ a ∈ Finset.univ.filter (fun a : ι → ZMod N => ∀ i ∈ S, a i = 0),
        znCos N (∑ i, (k i : ZMod N) * a i) * znFerroWeight N s J c a)) := by
    rw [Finset.sum_filter]
    refine tendsto_finsetSum _ fun a _ => ?_
    have h1 := ((hTermLim a).const_mul (znFerroWeight N s J c a)).const_mul
      (znCos N (∑ i, (k i : ZMod N) * a i))
    split_ifs at h1 ⊢ <;> simpa [mul_one, mul_zero] using h1
  have hDenLim : Tendsto (fun h : ℝ =>
      ∑ a : ι → ZMod N, znFerroWeight N s J c a * ∏ i ∈ S, Real.exp (h * (znCos N (a i) - 1))) atTop
      (nhds (∑ a ∈ Finset.univ.filter (fun a : ι → ZMod N => ∀ i ∈ S, a i = 0),
        znFerroWeight N s J c a)) := by
    rw [Finset.sum_filter]
    refine tendsto_finsetSum _ fun a _ => ?_
    have h1 := (hTermLim a).const_mul (znFerroWeight N s J c a)
    split_ifs at h1 ⊢ <;> simpa [mul_one, mul_zero] using h1
  have hPinPos : 0 < ∑ a ∈ Finset.univ.filter (fun a : ι → ZMod N => ∀ i ∈ S, a i = 0),
      znFerroWeight N s J c a :=
    Finset.sum_pos (fun a _ => znFerroWeight_pos N s J c a)
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ _ => rfl⟩⟩
  exact ge_of_tendsto (hNumLim.div hDenLim (ne_of_gt hPinPos)) (eventually_atTop.mpr ⟨0, hMonoH⟩)

end

end SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
