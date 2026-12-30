/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.LargeBetaSUNComparison

/-!
# 1D Open-Chain and Periodic-Ring Integral Bounds for `bondKernel`

Establishes the exact open-chain integral of consecutive `bondKernel` factors on `SU(N)` and
deduces the `2 * M`-site periodic-ring upper bound used along axis `0` in the large-`β_t`
even-sublattice estimate.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
open MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

private def finToZMod2M (M : ℕ) [NeZero M] : Fin (2 * M) ≃ ZMod (2 * M) where
  toFun k := (k.1 : ZMod (2 * M))
  invFun j := ⟨j.val, ZMod.val_lt j⟩
  left_inv k := Fin.ext (ZMod.val_natCast_of_lt k.isLt)
  right_inv j := ZMod.natCast_zmod_val j

private def zmod2MPiEquiv (M N : ℕ) [NeZero M] :
    (ZMod (2 * M) → CompactSU N) ≃ᵐ (Fin (2 * M) → CompactSU N) where
  toFun v k := v (finToZMod2M M k)
  invFun v j := v ((finToZMod2M M).symm j)
  left_inv v := funext fun j => by simp
  right_inv v := funext fun k => by simp
  measurable_toFun := measurable_pi_lambda _ fun k => measurable_pi_apply (finToZMod2M M k)
  measurable_invFun := measurable_pi_lambda _ fun j => measurable_pi_apply ((finToZMod2M M).symm j)

private lemma mp_zmod2MPiEquiv_symm (M N : ℕ) [NeZero M] :
    MeasurePreserving (zmod2MPiEquiv M N).symm
      (Measure.pi fun _ : Fin (2 * M) => suNHaarMeasure N)
      (Measure.pi fun _ : ZMod (2 * M) => suNHaarMeasure N) := by
  refine ⟨(zmod2MPiEquiv M N).symm.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [Measure.map_apply (zmod2MPiEquiv M N).symm.measurable (MeasurableSet.univ_pi hs)]
  have hPre : (zmod2MPiEquiv M N).symm ⁻¹' (Set.univ.pi s) =
      Set.univ.pi (fun k => s (finToZMod2M M k)) := by
    ext v
    simp only [Set.mem_preimage, Set.mem_univ_pi, zmod2MPiEquiv, MeasurableEquiv.symm_mk,
      MeasurableEquiv.coe_mk]
    exact ⟨fun h k => by simpa using h (finToZMod2M M k),
      fun h j => by simpa using h ((finToZMod2M M).symm j)⟩
  rw [hPre, Measure.pi_pi]
  exact Fintype.prod_equiv (finToZMod2M M) (fun k => suNHaarMeasure N (s (finToZMod2M M k)))
    (fun j => suNHaarMeasure N (s j)) fun _ => rfl

/-- Uniform pointwise upper bound `bondKernel Nτ N βt A B ≤ exp(|βt|)^Nτ`. -/
lemma bondKernel_le_exp_abs {Nτ N : ℕ} [NeZero Nτ] (βt : ℝ) (A B : CompactSU N) :
    bondKernel Nτ N βt A B ≤ Real.exp (|βt|) ^ Nτ := by
  have hNτ : 0 < Nτ := Nat.pos_of_ne_zero (NeZero.ne Nτ)
  unfold bondKernel
  have hPtK : ∀ V : Fin Nτ → CompactSU N,
      (∏ k : Fin (Nτ - 1), linkWeight N βt (V ⟨k.1 + 1, by omega⟩ * (V ⟨k.1, by omega⟩)⁻¹)) *
        linkWeight N βt (A * V ⟨0, hNτ⟩ * B⁻¹ * (V ⟨Nτ - 1, by omega⟩)⁻¹) ≤
      Real.exp (|βt|) ^ Nτ := fun V => by
    have hStep : (∏ k : Fin (Nτ - 1), linkWeight N βt (V ⟨k.1 + 1, by omega⟩ * (V ⟨k.1, by omega⟩)⁻¹)) ≤
        Real.exp (|βt|) ^ (Nτ - 1) :=
      (Finset.prod_le_prod (fun _ _ => (linkWeight_pos _ _ _).le) fun _ _ =>
        (linkWeight_abs_bounds N βt _).2).trans_eq (by simp)
    refine (mul_le_mul hStep (linkWeight_abs_bounds N βt _).2 (linkWeight_pos _ _ _).le (by positivity)).trans_eq ?_
    rw [← pow_succ, Nat.sub_add_cancel hNτ]
  have hIntK : Integrable (fun V : Fin Nτ → CompactSU N =>
      (∏ k : Fin (Nτ - 1), linkWeight N βt (V ⟨k.1 + 1, by omega⟩ * (V ⟨k.1, by omega⟩)⁻¹)) *
        linkWeight N βt (A * V ⟨0, hNτ⟩ * B⁻¹ * (V ⟨Nτ - 1, by omega⟩)⁻¹)) (μFinSU Nτ N) := by
    refine Integrable.mono' (integrable_const (Real.exp (|βt|) ^ Nτ)) ?_
      (Filter.Eventually.of_forall fun V => by
        rw [Real.norm_of_nonneg (mul_nonneg (Finset.prod_nonneg fun _ _ => (linkWeight_pos _ _ _).le)
          (linkWeight_pos _ _ _).le)]
        exact hPtK V)
    exact ((continuous_finsetProd _ fun k _ => (continuous_linkWeight N βt).comp <|
      continuous_suN_mul (continuous_apply (⟨k.1 + 1, by omega⟩ : Fin Nτ))
        (continuous_suN_inv_comp (continuous_apply (⟨k.1, by omega⟩ : Fin Nτ)))).mul <|
      (continuous_linkWeight N βt).comp <| continuous_suN_mul
        ((continuous_suN_mul_const N B⁻¹).comp ((continuous_suN_const_mul N A).comp
          (continuous_apply (⟨0, hNτ⟩ : Fin Nτ))))
        (continuous_suN_inv_comp (continuous_apply (⟨Nτ - 1, by omega⟩ : Fin Nτ)))).aestronglyMeasurable
  exact (integral_mono hIntK (integrable_const _) hPtK).trans_eq (by simp [μFinSU])

/-- Exact open-chain integral of `m` consecutive `bondKernel` factors on `Fin (m + 1) → CompactSU N`. -/
lemma integral_openChain_bondKernel {Nτ N : ℕ} [NeZero Nτ] (βt : ℝ) :
    ∀ m : ℕ,
      (∫ v : Fin (m + 1) → CompactSU N,
        ∏ j : Fin m, bondKernel Nτ N βt (v j.castSucc) (v j.succ)
        ∂(Measure.pi fun _ : Fin (m + 1) => suNHaarMeasure N)) =
      ((linkPartition N βt) ^ Nτ) ^ m
  | 0 => by simp
  | m + 1 => by
    let split := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 2) => CompactSU N) (Fin.last (m + 1))
    have hmpSplit : MeasurePreserving split
        (Measure.pi fun _ : Fin (m + 2) => suNHaarMeasure N)
        ((suNHaarMeasure N).prod (Measure.pi fun _ : Fin (m + 1) => suNHaarMeasure N)) :=
      measurePreserving_piFinSuccAbove (fun _ : Fin (m + 2) => suNHaarMeasure N) (Fin.last (m + 1))
    let f (v : Fin (m + 2) → CompactSU N) : ℝ :=
      ∏ j : Fin (m + 1), bondKernel Nτ N βt (v j.castSucc) (v j.succ)
    rw [← hmpSplit.symm.integral_comp' (g := f)]
    have hEval : ∀ p : CompactSU N × (Fin (m + 1) → CompactSU N),
        f (split.symm p) =
          (∏ j : Fin m, bondKernel Nτ N βt (p.2 j.castSucc) (p.2 j.succ)) *
            bondKernel Nτ N βt (p.2 (Fin.last m)) p.1 := fun p => by
      dsimp only [f]; rw [Fin.prod_univ_castSucc]
      have hHead : ∀ k : Fin (m + 1), split.symm p k.castSucc = p.2 k := fun k => by
        rw [← Fin.succAbove_last]
        exact Fin.insertNth_apply_succAbove (α := fun _ => CompactSU N) (Fin.last (m + 1)) p.1 p.2 k
      have hLast : split.symm p (Fin.last (m + 1)) = p.1 :=
        congrArg Prod.fst (split.right_inv p)
      refine congrArg₂ (· * ·)
        (Finset.prod_congr rfl fun j _ => by
          rw [hHead j.castSucc, show j.castSucc.succ = j.succ.castSucc from rfl, hHead j.succ]) ?_
      rw [hHead (Fin.last m), show (Fin.last m).succ = Fin.last (m + 1) from rfl, hLast]
    have hJointCont : Continuous (fun p : CompactSU N × (Fin (m + 1) → CompactSU N) =>
        f (split.symm p)) := by
      simp_rw [hEval]
      exact (continuous_finsetProd _ fun j _ => continuous_bondKernel_comp βt
        ((continuous_apply j.castSucc).comp continuous_snd)
        ((continuous_apply j.succ).comp continuous_snd)).mul
        (continuous_bondKernel_comp βt ((continuous_apply (Fin.last m)).comp continuous_snd) continuous_fst)
    have hJointInt : Integrable (fun p : CompactSU N × (Fin (m + 1) → CompactSU N) =>
        f (split.symm p))
        ((suNHaarMeasure N).prod (Measure.pi fun _ : Fin (m + 1) => suNHaarMeasure N)) := by
      refine Integrable.mono' (integrable_const ((Real.exp (|βt|) ^ Nτ) ^ (m + 1)))
        hJointCont.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
      rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => (bondKernel_pos Nτ N βt _ _).le)]
      calc f (split.symm p)
          ≤ ∏ _j : Fin (m + 1), Real.exp (|βt|) ^ Nτ :=
            Finset.prod_le_prod (fun _ _ => (bondKernel_pos Nτ N βt _ _).le) fun _ _ =>
              bondKernel_le_exp_abs βt _ _
        _ = (Real.exp (|βt|) ^ Nτ) ^ (m + 1) := by simp
    rw [integral_prod_symm _ hJointInt]
    simp_rw [hEval, integral_const_mul, integral_bondKernel_eq, integral_mul_const,
      integral_openChain_bondKernel βt m, pow_succ]

/-- 1D ring integral bound of length `2 * M` (`M ≥ 1`): drops the closing bond via
`bondKernel_le_general` and integrates the remaining open chain via `integral_openChain_bondKernel`. -/
theorem integral_ring_bondKernel_le {Nτ M N : ℕ} [NeZero Nτ] [NeZero M] (hN : 2 ≤ N)
    {βt : ℝ} (hβt : 0 < βt) :
    (∫ v : ZMod (2 * M) → CompactSU N,
      ∏ j : ZMod (2 * M), bondKernel Nτ N βt (v j) (v (j + 1))
      ∂(Measure.pi fun _ : ZMod (2 * M) => suNHaarMeasure N)) ≤
    (max (suNLinkIntegralConst N) 1) ^ (2 * M * Nτ) *
      βt ^ (-((((2 * M * Nτ - 1) * (N * N - 1) : ℕ) : ℝ) / 2)) *
      Real.exp ((2 * M : ℕ) * (Nτ : ℝ) * βt) := by
  have hMpos : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hNτ : 0 < Nτ := Nat.pos_of_ne_zero (NeZero.ne Nτ)
  have h2M : 0 < 2 * M := by omega
  rw [← (mp_zmod2MPiEquiv_symm M N).integral_comp'
    (g := fun v => ∏ j : ZMod (2 * M), bondKernel Nτ N βt (v j) (v (j + 1)))]
  set m : ℕ := 2 * M - 1
  have hm : m + 1 = 2 * M := Nat.sub_add_cancel h2M
  let gGen : ℝ := (suNLinkIntegralConst N) ^ (Nτ - 1) *
    βt ^ (-((((Nτ - 1) * (N * N - 1) : ℕ) : ℝ) / 2)) * Real.exp ((Nτ : ℝ) * βt)
  have hBound : ∀ v : Fin (2 * M) → CompactSU N,
      (∏ j : ZMod (2 * M), bondKernel Nτ N βt ((zmod2MPiEquiv M N).symm v j)
          ((zmod2MPiEquiv M N).symm v (j + 1))) ≤
        (∏ j : Fin m, bondKernel Nτ N βt (v ⟨j.1, by omega⟩) (v ⟨j.1 + 1, by omega⟩)) * gGen := fun v => by
    rw [← Fintype.prod_equiv (finToZMod2M M)
      (fun k => bondKernel Nτ N βt ((zmod2MPiEquiv M N).symm v (finToZMod2M M k))
        ((zmod2MPiEquiv M N).symm v (finToZMod2M M k + 1)))
      (fun j => bondKernel Nτ N βt ((zmod2MPiEquiv M N).symm v j)
        ((zmod2MPiEquiv M N).symm v (j + 1))) (fun _ => rfl)]
    have hSplit : ∀ (n : ℕ) (hn : 0 < n) (f : Fin n → ℝ),
        (∏ k : Fin n, f k) = (∏ k : Fin (n - 1), f ⟨k.1, by omega⟩) * f ⟨n - 1, by omega⟩ := by
      intro n hn f; cases n with
      | zero => omega
      | succ r => rw [Fin.prod_univ_castSucc]; congr 1
    rw [hSplit (2 * M) h2M]
    refine mul_le_mul (le_of_eq (Finset.prod_congr rfl fun j _ => ?_))
      (bondKernel_le_general hN hβt _ _) (bondKernel_pos Nτ N βt _ _).le
      (Finset.prod_nonneg fun _ _ => (bondKernel_pos Nτ N βt _ _).le)
    have h1 : (zmod2MPiEquiv M N).symm v (finToZMod2M M ⟨j.1, by omega⟩) = v ⟨j.1, by omega⟩ := by
      simp [zmod2MPiEquiv]
    have h2 : (zmod2MPiEquiv M N).symm v (finToZMod2M M ⟨j.1, by omega⟩ + 1) =
        v ⟨j.1 + 1, by omega⟩ := by
      have hEq : finToZMod2M M ⟨j.1, by omega⟩ + 1 = finToZMod2M M ⟨j.1 + 1, by omega⟩ := by
        simp [finToZMod2M]
      rw [hEq]; simp [zmod2MPiEquiv]
    rw [h1, h2]
  have hIntL : Integrable (fun v : Fin (2 * M) → CompactSU N =>
      ∏ j : ZMod (2 * M), bondKernel Nτ N βt ((zmod2MPiEquiv M N).symm v j)
        ((zmod2MPiEquiv M N).symm v (j + 1)))
      (Measure.pi fun _ : Fin (2 * M) => suNHaarMeasure N) := by
    refine Integrable.mono' (integrable_const ((Real.exp (|βt|) ^ Nτ) ^ (2 * M)))
      (continuous_finsetProd _ fun j _ => continuous_bondKernel_comp βt
        (continuous_apply ((finToZMod2M M).symm j))
        (continuous_apply ((finToZMod2M M).symm (j + 1)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => (bondKernel_pos Nτ N βt _ _).le)]
    calc _ ≤ ∏ _j : ZMod (2 * M), Real.exp (|βt|) ^ Nτ :=
          Finset.prod_le_prod (fun _ _ => (bondKernel_pos Nτ N βt _ _).le) fun _ _ =>
            bondKernel_le_exp_abs βt _ _
      _ = (Real.exp (|βt|) ^ Nτ) ^ (2 * M) := by simp [ZMod.card]
  have hIntR : Integrable (fun v : Fin (2 * M) → CompactSU N =>
      (∏ j : Fin m, bondKernel Nτ N βt (v ⟨j.1, by omega⟩) (v ⟨j.1 + 1, by omega⟩)) * gGen)
      (Measure.pi fun _ : Fin (2 * M) => suNHaarMeasure N) := by
    refine (Integrable.mono' (integrable_const ((Real.exp (|βt|) ^ Nτ) ^ m))
      (continuous_finsetProd _ fun j _ => continuous_bondKernel_comp βt
        (continuous_apply (⟨j.1, by omega⟩ : Fin (2 * M)))
        (continuous_apply (⟨j.1 + 1, by omega⟩ : Fin (2 * M)))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun v => ?_)).mul_const _
    rw [Real.norm_of_nonneg (Finset.prod_nonneg fun _ _ => (bondKernel_pos Nτ N βt _ _).le)]
    calc _ ≤ ∏ _j : Fin m, Real.exp (|βt|) ^ Nτ :=
          Finset.prod_le_prod (fun _ _ => (bondKernel_pos Nτ N βt _ _).le) fun _ _ =>
            bondKernel_le_exp_abs βt _ _
      _ = (Real.exp (|βt|) ^ Nτ) ^ m := by simp
  have hMono := integral_mono hIntL hIntR hBound
  rw [integral_mul_const] at hMono
  have hOpen : (∫ v : Fin (2 * M) → CompactSU N,
      ∏ j : Fin m, bondKernel Nτ N βt (v ⟨j.1, by omega⟩) (v ⟨j.1 + 1, by omega⟩)
      ∂(Measure.pi fun _ : Fin (2 * M) => suNHaarMeasure N)) = ((linkPartition N βt) ^ Nτ) ^ m := by
    have hF : ∀ (n : ℕ) (hn : n = m + 1),
        (∫ v : Fin n → CompactSU N,
          ∏ j : Fin m, bondKernel Nτ N βt (v ⟨j.1, by omega⟩) (v ⟨j.1 + 1, by omega⟩)
          ∂(Measure.pi fun _ : Fin n => suNHaarMeasure N)) = ((linkPartition N βt) ^ Nτ) ^ m := by
      rintro _ rfl
      exact integral_openChain_bondKernel βt m
    exact hF (2 * M) hm.symm
  rw [hOpen] at hMono
  have hLP := linkPartition_le hN hβt
  have hLP_nn : 0 ≤ linkPartition N βt := integral_nonneg fun _ => (linkWeight_pos _ _ _).le
  have hLP_pow : ((linkPartition N βt) ^ Nτ) ^ m ≤
      ((suNLinkIntegralConst N * βt ^ (-(((N * N - 1 : ℕ) : ℝ) / 2)) * Real.exp βt) ^ Nτ) ^ m :=
    pow_le_pow_left₀ (pow_nonneg hLP_nn _) (pow_le_pow_left₀ hLP_nn hLP _) _
  have hgGen_nn : 0 ≤ gGen := by have := suNLinkIntegralConst_pos hN; positivity
  refine hMono.trans ((mul_le_mul_of_nonneg_right hLP_pow hgGen_nn).trans ?_)
  dsimp only [gGen]
  rw [← pow_mul, mul_pow, mul_pow, ← Real.rpow_natCast (βt ^ _), ← Real.rpow_mul hβt.le,
    ← Real.exp_nat_mul]
  have hC1 : (suNLinkIntegralConst N) ^ (Nτ * m) * (suNLinkIntegralConst N) ^ (Nτ - 1) ≤
      (max (suNLinkIntegralConst N) 1) ^ (2 * M * Nτ) := by
    rw [← pow_add]
    have hExpLe : Nτ * m + (Nτ - 1) ≤ 2 * M * Nτ := by
      have hMul : Nτ * m + Nτ = 2 * M * Nτ := by
        calc Nτ * m + Nτ = Nτ * (m + 1) := by ring
          _ = 2 * M * Nτ := by rw [hm, mul_comm]
      omega
    calc (suNLinkIntegralConst N) ^ (Nτ * m + (Nτ - 1))
        ≤ (max (suNLinkIntegralConst N) 1) ^ (Nτ * m + (Nτ - 1)) :=
          pow_le_pow_left₀ (suNLinkIntegralConst_pos hN).le (le_max_left _ _) _
      _ ≤ (max (suNLinkIntegralConst N) 1) ^ (2 * M * Nτ) :=
          pow_le_pow_right₀ (le_max_right _ _) hExpLe
  have hBeta : βt ^ (-(((N * N - 1 : ℕ) : ℝ) / 2) * ((Nτ * m : ℕ) : ℝ)) *
      βt ^ (-((((Nτ - 1) * (N * N - 1) : ℕ) : ℝ) / 2)) =
      βt ^ (-((((2 * M * Nτ - 1) * (N * N - 1) : ℕ) : ℝ) / 2)) := by
    rw [← Real.rpow_add hβt]; congr 1
    have hNat : Nτ * m + (Nτ - 1) = 2 * M * Nτ - 1 := by
      have hMul : Nτ * m + Nτ = 2 * M * Nτ := by
        calc Nτ * m + Nτ = Nτ * (m + 1) := by ring
          _ = 2 * M * Nτ := by rw [hm, mul_comm]
      omega
    have hCast : ((Nτ : ℝ) * (m : ℝ)) + ((Nτ - 1 : ℕ) : ℝ) = ((2 * M * Nτ - 1 : ℕ) : ℝ) := by
      have h0 : ((Nτ * m : ℕ) : ℝ) + ((Nτ - 1 : ℕ) : ℝ) = ((2 * M * Nτ - 1 : ℕ) : ℝ) := by
        exact_mod_cast hNat
      rw [Nat.cast_mul] at h0; exact h0
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, ← hCast]; ring
  have hExp : Real.exp (((Nτ * m : ℕ) : ℝ) * βt) * Real.exp ((Nτ : ℝ) * βt) =
      Real.exp ((2 * M : ℕ) * (Nτ : ℝ) * βt) := by
    rw [← Real.exp_add]; congr 1
    have hNat : Nτ * m + Nτ = 2 * M * Nτ := by
      have hMul : Nτ * m + Nτ = Nτ * (m + 1) := by ring
      rw [hMul, hm, mul_comm]
    have hCast : ((Nτ * m : ℕ) : ℝ) + (Nτ : ℝ) = ((2 * M : ℕ) : ℝ) * (Nτ : ℝ) := by
      rw [← Nat.cast_mul]; exact_mod_cast hNat
    nlinarith
  calc (suNLinkIntegralConst N) ^ (Nτ * m) *
          βt ^ (-(((N * N - 1 : ℕ) : ℝ) / 2) * ((Nτ * m : ℕ) : ℝ)) *
          Real.exp (((Nτ * m : ℕ) : ℝ) * βt) *
        ((suNLinkIntegralConst N) ^ (Nτ - 1) *
          βt ^ (-((((Nτ - 1) * (N * N - 1) : ℕ) : ℝ) / 2)) * Real.exp ((Nτ : ℝ) * βt))
      = ((suNLinkIntegralConst N) ^ (Nτ * m) * (suNLinkIntegralConst N) ^ (Nτ - 1)) *
        (βt ^ (-(((N * N - 1 : ℕ) : ℝ) / 2) * ((Nτ * m : ℕ) : ℝ)) *
          βt ^ (-((((Nτ - 1) * (N * N - 1) : ℕ) : ℝ) / 2))) *
        (Real.exp (((Nτ * m : ℕ) : ℝ) * βt) * Real.exp ((Nτ : ℝ) * βt)) := by ring
    _ ≤ (max (suNLinkIntegralConst N) 1) ^ (2 * M * Nτ) *
        βt ^ (-((((2 * M * Nτ - 1) * (N * N - 1) : ℕ) : ℝ) / 2)) *
        Real.exp ((2 * M : ℕ) * (Nτ : ℝ) * βt) := by
        rw [hBeta, hExp]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hC1 (Real.rpow_pos_of_pos hβt _).le) (Real.exp_pos _).le

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
