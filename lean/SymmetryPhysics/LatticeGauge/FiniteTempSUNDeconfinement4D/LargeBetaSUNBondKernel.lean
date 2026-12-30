/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.Chessboard3D
import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.SUNHaarCovering
import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.SUNCommutatorPacking

/-!
# Temporal-Gauge `SU(N)` Bond Kernel: Positivity, Step-Difference Map & Exact Ring Integral

Defines `bondKernel Nτ N βt W₁ W₂` on a single spatial bond at `β_s = 0` and proves:
1. `bondKernel_pos`, `bondKernel_symm`, and `bondKernel_cauchy_schwarz` (via `V_k = A_k B_k⁻¹`
   Haar doubling and `exp_inner_pos_def_integral`);
2. `stepDiffEquiv` and `mp_stepDiffEquiv` (measure-preserving triangular change of variables);
3. `integral_bondKernel_eq` (`∫ W₂, bondKernel Nτ N βt W₁ W₂ ∂μ_Haar = (linkPartition N βt) ^ N_τ`).
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge.SU2D4
open SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
open MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

/-! ### 1. Product Haar Measure on `Fin Nτ → CompactSU N` and `bondKernel` -/

/-- Normalized product Haar probability measure on `Fin Nτ → CompactSU N`. -/
def μFinSU (Nτ N : ℕ) : Measure (Fin Nτ → CompactSU N) :=
  Measure.pi fun _ => suNHaarMeasure N

instance instIsProbμFinSU (Nτ N : ℕ) : IsProbabilityMeasure (μFinSU Nτ N) := by
  unfold μFinSU; infer_instance

private lemma group_bond_symm_step {G : Type*} [Group G] (a b : G) :
    (b⁻¹ * (a⁻¹)⁻¹)⁻¹ = b⁻¹ * (b * a⁻¹) * (b⁻¹)⁻¹ := by group

private lemma group_bond_symm_close {G : Type*} [Group G] (w1 w2 v0 vn : G) :
    (w1 * v0⁻¹ * w2⁻¹ * (vn⁻¹)⁻¹)⁻¹ = vn⁻¹ * (w2 * v0 * w1⁻¹ * vn⁻¹) * (vn⁻¹)⁻¹ := by group

private lemma group_bond_double_step {G : Type*} [Group G] (a0 a1 b0 b1 : G) :
    (a1 * b1⁻¹) * (a0 * b0⁻¹)⁻¹ = a0 * ((a0⁻¹ * a1) * (b0⁻¹ * b1)⁻¹) * a0⁻¹ := by group

private lemma group_bond_double_close {G : Type*} [Group G] (w1 w2 a0 an b0 bn : G) :
    w1 * (a0 * b0⁻¹) * w2⁻¹ * (an * bn⁻¹)⁻¹ =
      an * ((an⁻¹ * w1 * a0) * (bn⁻¹ * w2 * b0)⁻¹) * an⁻¹ := by group

private lemma group_step_diff_close {G : Type*} [Group G] (w1 w2 u0 p : G) :
    w1 * u0 * w2⁻¹ * (p * u0)⁻¹ = w1 * u0 * w2⁻¹ * u0⁻¹ * p⁻¹ := by group

/-- Temporal-gauge spatial-bond kernel `K_{N_τ}(W₁, W₂)` at `β_s = 0`. -/
def bondKernel (Nτ N : ℕ) [NeZero Nτ] (βt : ℝ) (W₁ W₂ : CompactSU N) : ℝ :=
  ∫ V : Fin Nτ → CompactSU N,
    (∏ k : Fin (Nτ - 1), linkWeight N βt (V ⟨k.1 + 1, by omega⟩ * (V ⟨k.1, by omega⟩)⁻¹)) *
      linkWeight N βt (W₁ * V ⟨0, Nat.pos_of_ne_zero (NeZero.ne Nτ)⟩ * W₂⁻¹ *
        (V ⟨Nτ - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne Nτ)) (by norm_num)⟩)⁻¹)
    ∂(μFinSU Nτ N)

lemma continuous_suN_mul_pair (N : ℕ) :
    Continuous (fun p : CompactSU N × CompactSU N => p.1 * p.2) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_matrix fun i j => ?_
  change Continuous fun p : CompactSU N × CompactSU N => ∑ k : Fin N, p.1.1 i k * p.2.1 k j
  exact continuous_finsetSum _ fun k _ =>
    ((continuous_suN_entry N i k).comp continuous_fst).mul ((continuous_suN_entry N k j).comp continuous_snd)

lemma continuous_suN_inv (N : ℕ) : Continuous (fun U : CompactSU N => U⁻¹) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_matrix fun i j => ?_
  change Continuous fun U : CompactSU N => star (U.1 j i)
  exact Complex.continuous_conj.comp (continuous_suN_entry N j i)

lemma continuous_suN_mul_const (N : ℕ) (b : CompactSU N) :
    Continuous (fun U : CompactSU N => U * b) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_matrix fun i j => ?_
  change Continuous fun U : CompactSU N => ∑ k : Fin N, U.1 i k * b.1 k j
  exact continuous_finsetSum _ fun k _ => (continuous_suN_entry N i k).mul continuous_const

lemma continuous_suN_const_mul (N : ℕ) (a : CompactSU N) :
    Continuous (fun U : CompactSU N => a * U) := by
  refine Continuous.subtype_mk ?_ _
  refine continuous_matrix fun i j => ?_
  change Continuous fun U : CompactSU N => ∑ k : Fin N, a.1 i k * U.1 k j
  exact continuous_finsetSum _ fun k _ => continuous_const.mul (continuous_suN_entry N k j)

/-- Coordinatewise right multiplication `MeasurableEquiv` on `Fin Nτ → CompactSU N`. -/
def shiftRightFinEquiv (Nτ N : ℕ) (B : Fin Nτ → CompactSU N) :
    (Fin Nτ → CompactSU N) ≃ᵐ (Fin Nτ → CompactSU N) where
  toFun A k := A k * (B k)⁻¹
  invFun A k := A k * B k
  left_inv A := funext fun k => inv_mul_cancel_right (A k) (B k)
  right_inv A := funext fun k => mul_inv_cancel_right (A k) (B k)
  measurable_toFun := measurable_pi_lambda _ fun k =>
    (continuous_suN_mul_const N (B k)⁻¹).measurable.comp (measurable_pi_apply k)
  measurable_invFun := measurable_pi_lambda _ fun k =>
    (continuous_suN_mul_const N (B k)).measurable.comp (measurable_pi_apply k)

lemma mp_shiftRightFinEquiv (Nτ N : ℕ) (B : Fin Nτ → CompactSU N) :
    MeasurePreserving (shiftRightFinEquiv Nτ N B) (μFinSU Nτ N) (μFinSU Nτ N) := by
  refine ⟨(shiftRightFinEquiv Nτ N B).measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (shiftRightFinEquiv Nτ N B).measurable (MeasurableSet.univ_pi hs)]
  have hPre : shiftRightFinEquiv Nτ N B ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun k => (fun g => g * (B k)⁻¹) ⁻¹' s k) := by
    ext A; simp [shiftRightFinEquiv, Set.mem_pi]
  rw [hPre]; dsimp only [μFinSU]; rw [Measure.pi_pi]
  exact Finset.prod_congr rfl fun k _ =>
    (measurePreserving_mul_right (suNHaarMeasure N) (B k)⁻¹).measure_preimage (hs k).nullMeasurableSet

lemma continuous_suN_mul {X : Type*} [TopologicalSpace X] {N : ℕ} {f g : X → CompactSU N}
    (hf : Continuous f) (hg : Continuous g) : Continuous (fun x => f x * g x) :=
  (continuous_suN_mul_pair N).comp (hf.prodMk hg)

lemma continuous_suN_inv_comp {X : Type*} [TopologicalSpace X] {N : ℕ} {f : X → CompactSU N}
    (hf : Continuous f) : Continuous (fun x => (f x)⁻¹) :=
  (continuous_suN_inv N).comp hf

lemma bondKernel_pos (Nτ N : ℕ) [NeZero Nτ] (βt : ℝ) (W₁ W₂ : CompactSU N) :
    0 < bondKernel Nτ N βt W₁ W₂ := by
  have hNτ : 0 < Nτ := Nat.pos_of_ne_zero (NeZero.ne Nτ)
  let c : ℝ := Real.exp (-((Nτ : ℝ) * |βt|))
  have hc_pos : 0 < c := Real.exp_pos _
  have hbd : ∀ U : CompactSU N, Real.exp (-|βt|) ≤ linkWeight N βt U := fun U => by
    unfold linkWeight; refine Real.exp_le_exp.mpr ?_
    by_cases hN0 : N = 0
    · subst hN0; simp [neg_nonpos.mpr (abs_nonneg βt)]
    · have htr := abs_suNReTr_le N U
      have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hN0
      have h1 : |βt / (N : ℝ) * suNReTr N U| ≤ |βt| := by
        rw [abs_mul, abs_div, abs_of_pos hNpos]
        calc |βt| / (N : ℝ) * |suNReTr N U| ≤ |βt| / (N : ℝ) * (N : ℝ) :=
              mul_le_mul_of_nonneg_left htr (by positivity)
          _ = |βt| := div_mul_cancel₀ _ hNpos.ne'
      linarith [(abs_le.mp h1).1]
  have hInt : Integrable (fun V : Fin Nτ → CompactSU N =>
      (∏ k : Fin (Nτ - 1), linkWeight N βt (V ⟨k.1 + 1, by omega⟩ * (V ⟨k.1, by omega⟩)⁻¹)) *
        linkWeight N βt (W₁ * V ⟨0, hNτ⟩ * W₂⁻¹ * (V ⟨Nτ - 1, by omega⟩)⁻¹)) (μFinSU Nτ N) := by
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    refine (continuous_finsetProd _ fun k _ => (continuous_linkWeight N βt).comp <|
      continuous_suN_mul (continuous_apply (⟨k.1 + 1, by omega⟩ : Fin Nτ))
        (continuous_suN_inv_comp (continuous_apply (⟨k.1, by omega⟩ : Fin Nτ)))).mul ?_
    refine (continuous_linkWeight N βt).comp ?_
    exact continuous_suN_mul
      ((continuous_suN_mul_const N W₂⁻¹).comp ((continuous_suN_const_mul N W₁).comp
        (continuous_apply (⟨0, hNτ⟩ : Fin Nτ))))
      (continuous_suN_inv_comp (continuous_apply (⟨Nτ - 1, by omega⟩ : Fin Nτ)))
  have hle : c ≤ bondKernel Nτ N βt W₁ W₂ := by
    calc c = ∫ _V : Fin Nτ → CompactSU N, c ∂(μFinSU Nτ N) := by simp
      _ ≤ bondKernel Nτ N βt W₁ W₂ := integral_mono (integrable_const c) hInt fun V => by
        have h1 : (∏ _k : Fin (Nτ - 1), Real.exp (-|βt|)) * Real.exp (-|βt|) ≤
            (∏ k : Fin (Nτ - 1), linkWeight N βt (V ⟨k.1 + 1, by omega⟩ * (V ⟨k.1, by omega⟩)⁻¹)) *
              linkWeight N βt (W₁ * V ⟨0, hNτ⟩ * W₂⁻¹ * (V ⟨Nτ - 1, by omega⟩)⁻¹) :=
          mul_le_mul (Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun _ _ => hbd _)
            (hbd _) (Real.exp_pos _).le (Finset.prod_nonneg fun _ _ => (linkWeight_pos _ _ _).le)
        refine le_trans ?_ h1
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul, ← Real.exp_add]
        dsimp only [c]; refine Real.exp_le_exp.mpr ?_
        have hsub : ((Nτ - 1 : ℕ) : ℝ) + 1 = (Nτ : ℝ) := by
          rw [Nat.cast_sub (by omega : 1 ≤ Nτ), Nat.cast_one]; ring
        rw [← hsub]; ring_nf; linarith
  exact lt_of_lt_of_le hc_pos hle

lemma bondKernel_symm (Nτ N : ℕ) [NeZero Nτ] (βt : ℝ) (W₁ W₂ : CompactSU N) :
    bondKernel Nτ N βt W₁ W₂ = bondKernel Nτ N βt W₂ W₁ := by
  have hNτ : 0 < Nτ := Nat.pos_of_ne_zero (NeZero.ne Nτ)
  let invV : (Fin Nτ → CompactSU N) ≃ᵐ (Fin Nτ → CompactSU N) :=
    { toFun := fun V k => (V k)⁻¹
      invFun := fun V k => (V k)⁻¹
      left_inv := fun V => funext fun k => inv_inv (V k)
      right_inv := fun V => funext fun k => inv_inv (V k)
      measurable_toFun := measurable_pi_lambda _ fun k => (continuous_suN_inv N).measurable.comp (measurable_pi_apply k)
      measurable_invFun := measurable_pi_lambda _ fun k => (continuous_suN_inv N).measurable.comp (measurable_pi_apply k) }
  have hmp : MeasurePreserving invV (μFinSU Nτ N) (μFinSU Nτ N) := by
    refine ⟨invV.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply invV.measurable (MeasurableSet.univ_pi hs),
      show invV ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun k => Inv.inv ⁻¹' s k) from by ext V; simp [invV, Set.mem_pi]]
    dsimp only [μFinSU]; rw [Measure.pi_pi]
    exact Finset.prod_congr rfl fun k _ =>
      (measurePreserving_inv_suN N).measure_preimage (hs k).nullMeasurableSet
  unfold bondKernel
  rw [← hmp.integral_comp' (g := fun V =>
    (∏ k : Fin (Nτ - 1), linkWeight N βt (V ⟨k.1 + 1, by omega⟩ * (V ⟨k.1, by omega⟩)⁻¹)) *
      linkWeight N βt (W₁ * V ⟨0, hNτ⟩ * W₂⁻¹ * (V ⟨Nτ - 1, by omega⟩)⁻¹))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun V => ?_)
  have hinvV : ∀ k, invV V k = (V k)⁻¹ := fun _ => rfl
  simp_rw [hinvV]
  congr 1
  · refine Finset.prod_congr rfl fun k _ => ?_
    rw [← linkWeight_inv, group_bond_symm_step, linkWeight_conj]
  · rw [← linkWeight_inv, group_bond_symm_close, linkWeight_conj]

/-! ### 2. Positive-Semidefinite Cauchy–Schwarz for `bondKernel` -/

/-- **Exact Positive-Semidefinite Cauchy–Schwarz Inequality for `bondKernel`:**
for every `N_τ ≥ 1`, `N : ℕ`, `β_t ≥ 0`, and `W₁, W₂ ∈ CompactSU N`,
`bondKernel Nτ N βt W₁ W₂ ^ 2 ≤ bondKernel Nτ N βt W₁ W₁ * bondKernel Nτ N βt W₂ W₂`. -/
theorem bondKernel_cauchy_schwarz {Nτ N : ℕ} [NeZero Nτ] {βt : ℝ} (hβt : 0 ≤ βt)
    (W₁ W₂ : CompactSU N) :
    (bondKernel Nτ N βt W₁ W₂) ^ 2 ≤
      bondKernel Nτ N βt W₁ W₁ * bondKernel Nτ N βt W₂ W₂ := by
  have hNτ : 0 < Nτ := Nat.pos_of_ne_zero (NeZero.ne Nτ)
  let hmul := continuous_suN_mul_pair N
  let hinv := continuous_suN_inv N
  -- Express `bondKernel Nτ N βt U₁ U₂` as a doubled integral `∫ A, ∫ B, exp((βt / N) * ⟨Φ(U₁, A), Φ(U₂, B)⟩)`
  let stepMat (U : CompactSU N) (A : Fin Nτ → CompactSU N) (k : Fin Nτ) : CompactSU N :=
    if h : k.1 + 1 < Nτ then (A k)⁻¹ * A ⟨k.1 + 1, h⟩
    else (A k)⁻¹ * U * A ⟨0, hNτ⟩
  have hDouble : ∀ U₁ U₂ : CompactSU N,
      bondKernel Nτ N βt U₁ U₂ =
        ∫ A : Fin Nτ → CompactSU N, ∫ B : Fin Nτ → CompactSU N,
          Real.exp ((βt / (N : ℝ)) * ∑ p : Fin Nτ × (Fin N × Fin N × Bool),
            suNEntryCoord N (stepMat U₁ A p.1) p.2 * suNEntryCoord N (stepMat U₂ B p.1) p.2)
          ∂(μFinSU Nτ N) ∂(μFinSU Nτ N) := fun U₁ U₂ => by
    have hInner : ∀ B : Fin Nτ → CompactSU N,
        bondKernel Nτ N βt U₁ U₂ =
          ∫ A : Fin Nτ → CompactSU N,
            Real.exp ((βt / (N : ℝ)) * ∑ p : Fin Nτ × (Fin N × Fin N × Bool),
              suNEntryCoord N (stepMat U₁ A p.1) p.2 * suNEntryCoord N (stepMat U₂ B p.1) p.2)
            ∂(μFinSU Nτ N) := fun B => by
      unfold bondKernel
      rw [← (mp_shiftRightFinEquiv Nτ N B).integral_comp' (g := fun V =>
        (∏ k : Fin (Nτ - 1), linkWeight N βt (V ⟨k.1 + 1, by omega⟩ * (V ⟨k.1, by omega⟩)⁻¹)) *
          linkWeight N βt (U₁ * V ⟨0, hNτ⟩ * U₂⁻¹ * (V ⟨Nτ - 1, by omega⟩)⁻¹))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun A => ?_)
      have hshiftB : ∀ k, shiftRightFinEquiv Nτ N B A k = A k * (B k)⁻¹ := fun _ => rfl
      simp_rw [hshiftB]
      have hStepEq : ∀ k : Fin (Nτ - 1),
          linkWeight N βt ((A ⟨k.1 + 1, by omega⟩ * (B ⟨k.1 + 1, by omega⟩)⁻¹) *
            (A ⟨k.1, by omega⟩ * (B ⟨k.1, by omega⟩)⁻¹)⁻¹) =
          linkWeight N βt (stepMat U₁ A ⟨k.1, by omega⟩ * (stepMat U₂ B ⟨k.1, by omega⟩)⁻¹) := fun k => by
        rw [group_bond_double_step, linkWeight_conj]
        have hlt : (⟨k.1, by omega⟩ : Fin Nτ).1 + 1 < Nτ := by dsimp; omega
        simp [stepMat, hlt]
      have hCloseEq :
          linkWeight N βt (U₁ * (A ⟨0, hNτ⟩ * (B ⟨0, hNτ⟩)⁻¹) * U₂⁻¹ *
            (A ⟨Nτ - 1, by omega⟩ * (B ⟨Nτ - 1, by omega⟩)⁻¹)⁻¹) =
          linkWeight N βt (stepMat U₁ A ⟨Nτ - 1, by omega⟩ * (stepMat U₂ B ⟨Nτ - 1, by omega⟩)⁻¹) := by
        rw [group_bond_double_close, linkWeight_conj]
        have hnot : ¬ ((⟨Nτ - 1, by omega⟩ : Fin Nτ).1 + 1 < Nτ) := by dsimp; omega
        simp [stepMat, hnot]
      rw [hCloseEq, Finset.prod_congr rfl fun k _ => hStepEq k]
      have hProdAll : (∏ k : Fin (Nτ - 1),
            linkWeight N βt (stepMat U₁ A ⟨k.1, by omega⟩ * (stepMat U₂ B ⟨k.1, by omega⟩)⁻¹)) *
          linkWeight N βt (stepMat U₁ A ⟨Nτ - 1, by omega⟩ * (stepMat U₂ B ⟨Nτ - 1, by omega⟩)⁻¹) =
          ∏ k : Fin Nτ, linkWeight N βt (stepMat U₁ A k * (stepMat U₂ B k)⁻¹) := by
        let g : Fin Nτ → ℝ := fun k => linkWeight N βt (stepMat U₁ A k * (stepMat U₂ B k)⁻¹)
        change (∏ k : Fin (Nτ - 1), g ⟨k.1, by omega⟩) * g ⟨Nτ - 1, by omega⟩ = ∏ k : Fin Nτ, g k
        have hLast : ∀ (n : ℕ) (hn : 0 < n) (fn : Fin n → ℝ),
            (∏ k : Fin (n - 1), fn ⟨k.1, by omega⟩) * fn ⟨n - 1, by omega⟩ = ∏ k : Fin n, fn k := by
          intro n hn fn
          cases n with
          | zero => omega
          | succ m =>
            rw [Fin.prod_univ_castSucc]
            congr 1
        exact hLast Nτ hNτ g
      rw [hProdAll]
      simp only [linkWeight, ← Real.exp_sum, ← Finset.mul_sum]
      rw [Fintype.sum_prod_type]
      congr 2
      exact Finset.sum_congr rfl fun k _ => suNReTr_mul_inv_eq_coord_sum N _ _
    have hAvg : bondKernel Nτ N βt U₁ U₂ = ∫ _B : Fin Nτ → CompactSU N, bondKernel Nτ N βt U₁ U₂ ∂(μFinSU Nτ N) := by
      simp
    rw [hAvg, integral_congr_ae (Filter.Eventually.of_forall hInner)]
    refine integral_integral_swap ?_
    refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
    refine Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ => ?_))
    have hContStep : ∀ U : CompactSU N, Continuous (fun A : Fin Nτ → CompactSU N => stepMat U A p.1) := fun U => by
      dsimp only [stepMat]; split_ifs with hlt
      · exact hmul.comp ((hinv.comp (continuous_apply p.1)).prodMk
          (continuous_apply (⟨p.1.1 + 1, hlt⟩ : Fin Nτ)))
      · exact hmul.comp ((hmul.comp ((hinv.comp (continuous_apply p.1)).prodMk continuous_const)).prodMk
          (continuous_apply (⟨0, hNτ⟩ : Fin Nτ)))
    exact ((continuous_suNEntryCoord N p.2).comp ((hContStep U₁).comp continuous_snd)).mul
      ((continuous_suNEntryCoord N p.2).comp ((hContStep U₂).comp continuous_fst))
  -- Apply `exp_inner_pos_def_integral` on `Bool × (Fin Nτ → CompactSU N)`
  let μB : Measure Bool := (1 / 2 : ENNReal) • Measure.dirac false + (1 / 2 : ENNReal) • Measure.dirac true
  have : IsProbabilityMeasure μB := ⟨by
    simp only [μB, Measure.add_apply, Measure.smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
      Set.indicator_univ, Pi.one_apply, smul_eq_mul, mul_one]
    rw [← two_mul, one_div, ENNReal.mul_inv_cancel (by norm_num) (by norm_num)]⟩
  let μX : Measure (Bool × (Fin Nτ → CompactSU N)) := μB.prod (μFinSU Nτ N)
  have hQuad : ∀ t : ℝ,
      0 ≤ bondKernel Nτ N βt W₁ W₁ + 2 * t * bondKernel Nτ N βt W₁ W₂ + t ^ 2 * bondKernel Nτ N βt W₂ W₂ := fun t => by
    let f : Bool × (Fin Nτ → CompactSU N) → ℝ := fun x => if x.1 then t else 1
    let φ : Bool × (Fin Nτ → CompactSU N) → Fin Nτ × (Fin N × Fin N × Bool) → ℝ := fun x p =>
      suNEntryCoord N (stepMat (if x.1 then W₂ else W₁) x.2 p.1) p.2
    have hfCont : Continuous f := (continuous_of_discreteTopology (f := fun b : Bool => if b then t else 1)).comp continuous_fst
    have hφCont : ∀ p, Continuous (fun x => φ x p) := fun p => by
      refine (continuous_suNEntryCoord N p.2).comp ?_
      have hWcont : Continuous (fun x : Bool × (Fin Nτ → CompactSU N) => if x.1 then W₂ else W₁) :=
        (continuous_of_discreteTopology (f := fun b : Bool => if b then W₂ else W₁)).comp continuous_fst
      dsimp only [stepMat]; split_ifs with hlt
      · exact hmul.comp ((hinv.comp ((continuous_apply p.1).comp continuous_snd)).prodMk
          ((continuous_apply (⟨p.1.1 + 1, hlt⟩ : Fin Nτ)).comp continuous_snd))
      · exact hmul.comp ((hmul.comp ((hinv.comp ((continuous_apply p.1).comp continuous_snd)).prodMk hWcont)).prodMk
          ((continuous_apply (⟨0, hNτ⟩ : Fin Nτ)).comp continuous_snd))
    have hPos := exp_inner_pos_def_integral (μ := μX) (β := βt / (N : ℝ)) (by positivity)
      hfCont hφCont (fun x p => abs_suNEntryCoord_le_one N _ p.2)
    have hEvalB : ∀ g : Bool → ℝ, ∫ b : Bool, g b ∂μB = (1 / 2 : ℝ) * g false + (1 / 2 : ℝ) * g true := fun g => by
      have hint1 : Integrable g ((1 / 2 : ENNReal) • Measure.dirac false) :=
        (integrable_dirac (by simp)).smul_measure (by norm_num)
      have hint2 : Integrable g ((1 / 2 : ENNReal) • Measure.dirac true) :=
        (integrable_dirac (by simp)).smul_measure (by norm_num)
      rw [show μB = (1 / 2 : ENNReal) • Measure.dirac false + (1 / 2 : ENNReal) • Measure.dirac true from rfl,
        integral_add_measure hint1 hint2, integral_smul_measure, integral_smul_measure,
        integral_dirac, integral_dirac]
      simp
    have hIntProd : ∀ b₁ b₂ : Bool,
        ∫ A : Fin Nτ → CompactSU N, ∫ B : Fin Nτ → CompactSU N,
          f (b₁, A) * f (b₂, B) * Real.exp ((βt / (N : ℝ)) * ∑ p, φ (b₁, A) p * φ (b₂, B) p)
          ∂(μFinSU Nτ N) ∂(μFinSU Nτ N) =
        (if b₁ then t else 1) * (if b₂ then t else 1) *
          bondKernel Nτ N βt (if b₁ then W₂ else W₁) (if b₂ then W₂ else W₁) := fun b₁ b₂ => by
      have hPull : ∀ A : Fin Nτ → CompactSU N,
          (∫ B : Fin Nτ → CompactSU N,
            f (b₁, A) * f (b₂, B) * Real.exp ((βt / (N : ℝ)) * ∑ p, φ (b₁, A) p * φ (b₂, B) p) ∂(μFinSU Nτ N)) =
          ((if b₁ then t else 1) * (if b₂ then t else 1)) *
            ∫ B : Fin Nτ → CompactSU N, Real.exp ((βt / (N : ℝ)) * ∑ p, φ (b₁, A) p * φ (b₂, B) p) ∂(μFinSU Nτ N) :=
        fun A => by
          dsimp only [f]
          exact integral_const_mul (r := ((if b₁ then t else 1) * (if b₂ then t else 1))) _
      simp_rw [hPull, integral_const_mul]
      dsimp only [φ]
      congr 1
      exact (hDouble (if b₁ then W₂ else W₁) (if b₂ then W₂ else W₁)).symm
    have hIntXY : ∀ x : Bool × (Fin Nτ → CompactSU N),
        Integrable (fun y : Bool × (Fin Nτ → CompactSU N) =>
          f x * f y * Real.exp ((βt / (N : ℝ)) * ∑ p, φ x p * φ y p)) μX := fun x =>
      Continuous.integrable_of_hasCompactSupport
        ((continuous_const.mul hfCont).mul (Real.continuous_exp.comp
          (continuous_const.mul (continuous_finsetSum _ fun p _ => continuous_const.mul (hφCont p)))))
        (HasCompactSupport.of_compactSpace _)
    have hIntOuter : Integrable (fun x : Bool × (Fin Nτ → CompactSU N) =>
        ∫ y : Bool × (Fin Nτ → CompactSU N),
          f x * f y * Real.exp ((βt / (N : ℝ)) * ∑ p, φ x p * φ y p) ∂μX) μX := by
      refine Continuous.integrable_of_hasCompactSupport ?_ (HasCompactSupport.of_compactSpace _)
      have hContJoint : Continuous (fun z : (Bool × (Fin Nτ → CompactSU N)) × (Bool × (Fin Nτ → CompactSU N)) =>
          f z.1 * f z.2 * Real.exp ((βt / (N : ℝ)) * ∑ p, φ z.1 p * φ z.2 p)) :=
        ((hfCont.comp continuous_fst).mul (hfCont.comp continuous_snd)).mul
          (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ =>
            ((hφCont p).comp continuous_fst).mul ((hφCont p).comp continuous_snd))))
      obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn hContJoint.continuousOn
      refine continuous_of_dominated (bound := fun _ => max C 0)
        (fun x => (hIntXY x).aestronglyMeasurable)
        (fun x => Filter.Eventually.of_forall fun y =>
          (hC (x, y) (Set.mem_univ _)).trans (le_max_left _ _))
        (integrable_const _) (Filter.Eventually.of_forall fun y =>
          ((hfCont.mul continuous_const).mul (Real.continuous_exp.comp
            (continuous_const.mul (continuous_finsetSum _ fun p _ => (hφCont p).mul continuous_const)))))
    have hLHS : (∫ x, ∫ y, f x * f y * Real.exp ((βt / (N : ℝ)) * ∑ p, φ x p * φ y p) ∂μX ∂μX) =
        (1 / 4 : ℝ) * (bondKernel Nτ N βt W₁ W₁ + 2 * t * bondKernel Nτ N βt W₁ W₂ +
          t ^ 2 * bondKernel Nτ N βt W₂ W₂) := by
      rw [show μX = μB.prod (μFinSU Nτ N) from rfl, integral_prod _ hIntOuter]
      simp_rw [hEvalB]
      have hSplitB : ∀ b₁ : Bool,
          (∫ A, ∫ y, f (b₁, A) * f y * Real.exp ((βt / (N : ℝ)) * ∑ p, φ (b₁, A) p * φ y p) ∂μX ∂(μFinSU Nτ N)) =
          (1 / 2 : ℝ) * ((if b₁ then t else 1) * 1 * bondKernel Nτ N βt (if b₁ then W₂ else W₁) W₁) +
          (1 / 2 : ℝ) * ((if b₁ then t else 1) * t * bondKernel Nτ N βt (if b₁ then W₂ else W₁) W₂) := fun b₁ => by
        have hEach : ∀ A : Fin Nτ → CompactSU N,
            (∫ y, f (b₁, A) * f y * Real.exp ((βt / (N : ℝ)) * ∑ p, φ (b₁, A) p * φ y p) ∂μX) =
            (1 / 2 : ℝ) * (∫ B, f (b₁, A) * f (false, B) *
                Real.exp ((βt / (N : ℝ)) * ∑ p, φ (b₁, A) p * φ (false, B) p) ∂(μFinSU Nτ N)) +
            (1 / 2 : ℝ) * (∫ B, f (b₁, A) * f (true, B) *
                Real.exp ((βt / (N : ℝ)) * ∑ p, φ (b₁, A) p * φ (true, B) p) ∂(μFinSU Nτ N)) := fun A => by
          rw [show μX = μB.prod (μFinSU Nτ N) from rfl, integral_prod _ (hIntXY (b₁, A)), hEvalB]
        simp_rw [hEach]
        have hI : ∀ b₂ : Bool, Integrable (fun A : Fin Nτ → CompactSU N =>
            ∫ B, f (b₁, A) * f (b₂, B) * Real.exp ((βt / (N : ℝ)) * ∑ p, φ (b₁, A) p * φ (b₂, B) p)
              ∂(μFinSU Nτ N)) (μFinSU Nτ N) := fun b₂ => by
          have hJ : Continuous (fun z : (Fin Nτ → CompactSU N) × (Fin Nτ → CompactSU N) =>
              f (b₁, z.1) * f (b₂, z.2) * Real.exp ((βt / (N : ℝ)) * ∑ p, φ (b₁, z.1) p * φ (b₂, z.2) p)) :=
            ((hfCont.comp (continuous_const.prodMk continuous_fst)).mul
              (hfCont.comp (continuous_const.prodMk continuous_snd))).mul
              (Real.continuous_exp.comp (continuous_const.mul (continuous_finsetSum _ fun p _ =>
                ((hφCont p).comp (continuous_const.prodMk continuous_fst)).mul
                  ((hφCont p).comp (continuous_const.prodMk continuous_snd)))))
          exact (Continuous.integrable_of_hasCompactSupport hJ (HasCompactSupport.of_compactSpace _)).integral_prod_left
        rw [integral_add ((hI false).const_mul _) ((hI true).const_mul _),
          integral_const_mul, integral_const_mul, hIntProd b₁ false, hIntProd b₁ true]
        simp
      rw [hSplitB false, hSplitB true]
      simp only [Bool.false_eq_true, ↓reduceIte, bondKernel_symm Nτ N βt W₂ W₁]; ring
    rw [hLHS] at hPos; linarith
  have hCpos : 0 < bondKernel Nτ N βt W₂ W₂ := bondKernel_pos Nτ N βt W₂ W₂
  have h1 := hQuad (-bondKernel Nτ N βt W₁ W₂ / bondKernel Nτ N βt W₂ W₂)
  have h2 : bondKernel Nτ N βt W₁ W₁ + 2 * (-bondKernel Nτ N βt W₁ W₂ / bondKernel Nτ N βt W₂ W₂) *
      bondKernel Nτ N βt W₁ W₂ + (-bondKernel Nτ N βt W₁ W₂ / bondKernel Nτ N βt W₂ W₂) ^ 2 *
      bondKernel Nτ N βt W₂ W₂ =
      (bondKernel Nτ N βt W₁ W₁ * bondKernel Nτ N βt W₂ W₂ - (bondKernel Nτ N βt W₁ W₂) ^ 2) /
        bondKernel Nτ N βt W₂ W₂ := by field_simp [hCpos.ne']; ring
  rw [h2] at h1
  have h3 := mul_nonneg h1 hCpos.le
  rw [div_mul_cancel₀ _ hCpos.ne'] at h3
  linarith

/-! ### 3. Triangular Step-Difference Change of Variables, Exact Ring Integral & Bounds -/

/-- Ordered prefix product `U_k * ⋯ * U_1 * U_0` on `Fin Nτ → CompactSU N`. -/
def stepPrefixProd {Nτ N : ℕ} (U : Fin Nτ → CompactSU N) : ∀ k : ℕ, k < Nτ → CompactSU N
  | 0, h => U ⟨0, h⟩
  | k + 1, h => U ⟨k + 1, h⟩ * stepPrefixProd U k (by omega)

/-- Pure step product `U_k * ⋯ * U_1` (excluding `U_0`) on `Fin Nτ → CompactSU N`. -/
def stepPureProd {Nτ N : ℕ} (U : Fin Nτ → CompactSU N) : ∀ k : ℕ, k < Nτ → CompactSU N
  | 0, _ => 1
  | k + 1, h => U ⟨k + 1, h⟩ * stepPureProd U k (by omega)

lemma stepPrefixProd_eq_pure_mul {Nτ N : ℕ} (U : Fin Nτ → CompactSU N) :
    ∀ (k : ℕ) (hk : k < Nτ), stepPrefixProd U k hk = stepPureProd U k hk * U ⟨0, by omega⟩
  | 0, _ => by simp [stepPrefixProd, stepPureProd]
  | k + 1, h => by simp [stepPrefixProd, stepPureProd, stepPrefixProd_eq_pure_mul U k (by omega), mul_assoc]

lemma continuous_stepPrefixProd {Nτ N : ℕ} :
    ∀ (k : ℕ) (hk : k < Nτ), Continuous (fun U : Fin Nτ → CompactSU N => stepPrefixProd U k hk)
  | 0, h => continuous_apply (⟨0, h⟩ : Fin Nτ)
  | k + 1, h => (continuous_suN_mul_pair N).comp
      ((continuous_apply (⟨k + 1, h⟩ : Fin Nτ)).prodMk (continuous_stepPrefixProd k (by omega)))

/-- Measure-preserving triangular change of variables `(U_0, U_1, ..., U_{N_τ - 1}) ↦ V_k = U_k ⋯ U_1 U_0`. -/
def stepDiffEquiv (Nτ N : ℕ) : (Fin Nτ → CompactSU N) ≃ᵐ (Fin Nτ → CompactSU N) where
  toFun U k := stepPrefixProd U k.1 k.2
  invFun V k := if h : k.1 = 0 then V k else V k * (V ⟨k.1 - 1, by omega⟩)⁻¹
  left_inv U := funext fun ⟨k, hk⟩ => by
    cases k with
    | zero => rfl
    | succ j =>
      change stepPrefixProd U (j + 1) hk * (stepPrefixProd U j (by omega))⁻¹ = U ⟨j + 1, hk⟩
      exact mul_inv_cancel_right _ _
  right_inv V := funext fun ⟨k, hk⟩ => by
    induction k with
    | zero => rfl
    | succ j ih =>
      have hprev : stepPrefixProd (fun i : Fin Nτ => if h : i.1 = 0 then V i else V i * (V ⟨i.1 - 1, by omega⟩)⁻¹)
          j (by omega) = V ⟨j, by omega⟩ := ih (by omega)
      change (V ⟨j + 1, hk⟩ * (V ⟨j, by omega⟩)⁻¹) *
        stepPrefixProd (fun i : Fin Nτ => if h : i.1 = 0 then V i else V i * (V ⟨i.1 - 1, by omega⟩)⁻¹)
          j (by omega) = V ⟨j + 1, hk⟩
      rw [hprev, inv_mul_cancel_right]
  measurable_toFun := measurable_pi_lambda _ fun k => (continuous_stepPrefixProd k.1 k.2).measurable
  measurable_invFun := measurable_pi_lambda _ fun k => by
    change Measurable fun V : Fin Nτ → CompactSU N =>
      if h : k.1 = 0 then V k else V k * (V ⟨k.1 - 1, by omega⟩)⁻¹
    by_cases hk : k.1 = 0
    · simp only [dif_pos hk]; exact measurable_pi_apply k
    · simp only [dif_neg hk]
      exact (continuous_suN_mul (continuous_apply k)
        (continuous_suN_inv_comp (continuous_apply (⟨k.1 - 1, by omega⟩ : Fin Nτ)))).measurable

lemma mp_stepDiffEquiv : ∀ (Nτ N : ℕ), MeasurePreserving (stepDiffEquiv Nτ N) (μFinSU Nτ N) (μFinSU Nτ N)
  | 0, N => by
    refine ⟨(stepDiffEquiv 0 N).measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply (stepDiffEquiv 0 N).measurable (MeasurableSet.univ_pi hs)]
    have hpre : stepDiffEquiv 0 N ⁻¹' Set.univ.pi s = Set.univ := by ext U; simp [Set.mem_pi]
    rw [hpre, measure_univ]; simp
  | m + 1, N => by
    refine ⟨(stepDiffEquiv (m + 1) N).measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
    let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => CompactSU N) (Fin.last m)
    have hmpSplit : MeasurePreserving split (μFinSU (m + 1) N) ((suNHaarMeasure N).prod (μFinSU m N)) := by
      dsimp only [split, μFinSU]
      exact measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => suNHaarMeasure N) (Fin.last m)
    let T_head : (Fin m → CompactSU N) → (Fin m → CompactSU N) := stepDiffEquiv m N
    let tailBase : (Fin m → CompactSU N) → CompactSU N := fun U =>
      if h : 0 < m then stepPrefixProd U (m - 1) (by omega) else 1
    let F : CompactSU N × (Fin m → CompactSU N) → CompactSU N × (Fin m → CompactSU N) :=
      fun ⟨u, U⟩ => (u * tailBase U, T_head U)
    have hSplit1 : ∀ V : Fin (m + 1) → CompactSU N, (split V).1 = V (Fin.last m) := fun _ => rfl
    have hSplit2 : ∀ (V : Fin (m + 1) → CompactSU N) (j : Fin m), (split V).2 j = V j.castSucc := fun V j => by
      simp [split]; rfl
    have hStepEq : ∀ (n : ℕ) (V : Fin n → CompactSU N) (j : Fin n),
        stepDiffEquiv n N V j = stepPrefixProd V j.1 j.2 := fun _ _ _ => rfl
    have hComm : split ∘ stepDiffEquiv (m + 1) N = F ∘ split := funext fun U => by
      refine Prod.ext ?_ (funext fun j => ?_)
      · dsimp only [Function.comp_apply, F]
        rw [hSplit1, hSplit1, hStepEq]
        cases m with
        | zero => simp [stepPrefixProd, tailBase]
        | succ r =>
          simp only [Fin.val_last, stepPrefixProd, tailBase, Nat.succ_pos', ↓reduceDIte, Nat.add_sub_cancel]
          congr 1
          have hPrefEq : ∀ (k : ℕ) (hk : k < r + 1),
              stepPrefixProd U k (by omega) = stepPrefixProd (split U).2 k hk := by
            intro k; induction k with
            | zero => intro _; exact (hSplit2 U ⟨0, by omega⟩).symm
            | succ t iht => intro ht; simp only [stepPrefixProd, iht (by omega), hSplit2]; rfl
          exact hPrefEq r (by omega)
      · dsimp only [Function.comp_apply, F, T_head]
        rw [hSplit2, hStepEq, hStepEq]
        have hPrefEq : ∀ (k : ℕ) (hk : k < m),
            stepPrefixProd U k (by omega) = stepPrefixProd (split U).2 k hk := by
          intro k; induction k with
          | zero => intro _; exact (hSplit2 U ⟨0, by omega⟩).symm
          | succ t iht => intro ht; simp only [stepPrefixProd, iht (by omega), hSplit2]; rfl
        exact hPrefEq j.1 j.2
    have hMeasF : Measurable F := by
      have hTail : Measurable tailBase := by
        dsimp only [tailBase]; split_ifs
        · exact (continuous_stepPrefixProd (m - 1) (by omega)).measurable
        · exact measurable_const
      exact ((continuous_suN_mul_pair N).measurable.comp (measurable_fst.prodMk (hTail.comp measurable_snd))).prodMk
        ((stepDiffEquiv m N).measurable.comp measurable_snd)
    have hmpF : MeasurePreserving F ((suNHaarMeasure N).prod (μFinSU m N)) ((suNHaarMeasure N).prod (μFinSU m N)) := by
      refine ⟨hMeasF, (Measure.prod_eq fun A B hA hB => ?_).symm⟩
      rw [Measure.map_apply hMeasF (hA.prod hB), Measure.prod_apply_symm (hMeasF (hA.prod hB)),
        ← (mp_stepDiffEquiv m N).measure_preimage hB.nullMeasurableSet]
      have hSlice : ∀ U : Fin m → CompactSU N,
          suNHaarMeasure N ((fun u : CompactSU N => (u, U)) ⁻¹' (F ⁻¹' (A ×ˢ B))) =
          (T_head ⁻¹' B).indicator (fun _ => suNHaarMeasure N A) U := fun U => by
        by_cases hU : U ∈ T_head ⁻¹' B
        · have hU' : T_head U ∈ B := hU
          rw [Set.indicator_of_mem hU]
          have hEq : ((fun u : CompactSU N => (u, U)) ⁻¹' (F ⁻¹' (A ×ˢ B))) = (fun u => u * tailBase U) ⁻¹' A := by
            ext u; simp [F, hU']
          rw [hEq, (measurePreserving_mul_right (suNHaarMeasure N) (tailBase U)).measure_preimage hA.nullMeasurableSet]
        · have hU' : T_head U ∉ B := hU
          rw [Set.indicator_of_notMem hU]
          have hEq : ((fun u : CompactSU N => (u, U)) ⁻¹' (F ⁻¹' (A ×ˢ B))) = ∅ := by
            ext u; simp [F, hU']
          rw [hEq, measure_empty]
      simp_rw [hSlice]
      rw [lintegral_indicator ((stepDiffEquiv m N).measurable hB), lintegral_const,
        Measure.restrict_apply_univ, mul_comm]
    have hMapSplit : Measure.map split (Measure.map (stepDiffEquiv (m + 1) N) (μFinSU (m + 1) N)) =
        Measure.map split (μFinSU (m + 1) N) := by
      rw [Measure.map_map split.measurable (stepDiffEquiv (m + 1) N).measurable, hComm,
        ← Measure.map_map hMeasF split.measurable, hmpSplit.map_eq, hmpF.map_eq]
    have hEqM : Measure.map (stepDiffEquiv (m + 1) N) (μFinSU (m + 1) N) = μFinSU (m + 1) N := by
      have h1 := congrArg (Measure.map split.symm) hMapSplit
      rwa [Measure.map_map split.symm.measurable split.measurable,
        Measure.map_map split.symm.measurable split.measurable,
        show (split.symm ∘ split : (Fin (m + 1) → CompactSU N) → _) = id from funext fun _ => split.left_inv _,
        Measure.map_id, Measure.map_id] at h1
    rw [hEqM]; dsimp only [μFinSU]; rw [Measure.pi_pi]

/-- Step-difference representation of `bondKernel Nτ N βt W₁ W₂`. -/
lemma bondKernel_eq_stepDiff (Nτ N : ℕ) [NeZero Nτ] (βt : ℝ) (W₁ W₂ : CompactSU N) :
    bondKernel Nτ N βt W₁ W₂ =
      ∫ U : Fin Nτ → CompactSU N,
        (∏ k : Fin (Nτ - 1), linkWeight N βt (U ⟨k.1 + 1, by omega⟩)) *
          linkWeight N βt (W₁ * U ⟨0, Nat.pos_of_ne_zero (NeZero.ne Nτ)⟩ * W₂⁻¹ *
            (U ⟨0, Nat.pos_of_ne_zero (NeZero.ne Nτ)⟩)⁻¹ *
            (stepPureProd U (Nτ - 1) (Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne Nτ)) (by norm_num)))⁻¹)
        ∂(μFinSU Nτ N) := by
  have hNτ : 0 < Nτ := Nat.pos_of_ne_zero (NeZero.ne Nτ)
  unfold bondKernel
  rw [← (mp_stepDiffEquiv Nτ N).integral_comp' (g := fun V =>
    (∏ k : Fin (Nτ - 1), linkWeight N βt (V ⟨k.1 + 1, by omega⟩ * (V ⟨k.1, by omega⟩)⁻¹)) *
      linkWeight N βt (W₁ * V ⟨0, hNτ⟩ * W₂⁻¹ * (V ⟨Nτ - 1, by omega⟩)⁻¹))]
  refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
  have hstep : ∀ k, stepDiffEquiv Nτ N U k = stepPrefixProd U k.1 k.2 := fun _ => rfl
  simp_rw [hstep]
  congr 1
  · refine Finset.prod_congr rfl fun k _ => ?_
    simp [stepPrefixProd, mul_inv_cancel_right]
  · rw [show stepPrefixProd U 0 hNτ = U ⟨0, hNτ⟩ from rfl,
      stepPrefixProd_eq_pure_mul U (Nτ - 1) _, group_step_diff_close]

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
