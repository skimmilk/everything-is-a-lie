/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.GeneralizedSymmetries.SpinChains.CompactBosonNarainBase

/-!
# 2D Compact Boson `ℤ_N` Momentum Gauging and Non-Invertible Self-Duality at `R = √N`

Building directly on `CompactBosonNarainBase` and `MaxwellSDuality4Manifold`, this module proves:

1. **`ℤ_N` Momentum-Twisted Partition Function & Exact `S`-Duality:**
   Coupling the anomaly-free `ℤ_N` momentum symmetry to flat `ℤ_N` torus holonomies
   `(a, b) ∈ ℤ_N × ℤ_N` via `maxwellZTwisted` gives `narainThetaTwisted` and
   `compactBosonZTwisted`, satisfying `Bᵀ Q E = 0` (zero mixed anomaly) and exact `S`-duality
   `Z_CB^{tw}(R, -1 / τ; -b, a) = Z_CB^{tw}(R, τ; a, b)`.
2. **Exact `ℤ_N` Momentum Gauging = Radius Rescaling (`narainTheta_gauging_zN`, `compactBosonZ_gauging_zN`):**
   For every radius `R > 0`, `τ ∈ ℍ`, and integer `N ≥ 1`,
   `(1 / N) ∑_{a, b ∈ ℤ_N} Θ_R^{tw}(τ; a, b) = Θ_{R / N}(τ)` and
   `(1 / N) ∑_{a, b ∈ ℤ_N} Z_CB^{tw}(R, τ; a, b) = Z_CB(R / N, τ)`.
3. **Exact Non-Invertible Self-Duality at `R = √N` (`narainTheta_self_dual_sqrt_N`, `compactBosonZ_self_dual_sqrt_N`):**
   Combining `ℤ_N` gauging (`R ↦ R / N`) with T-duality (`R ↦ 1 / R`) proves that the compact boson
   at `R = √N` is strictly invariant under `ℤ_N` momentum gauging for every `N ≥ 1`.
-/

namespace EverythingIsALie.GeneralizedSymmetries.CompactBoson

open Complex Real EverythingIsALie.GeneralizedSymmetries.MaxwellSDuality EverythingIsALie.Topology.VanDerBlij
open scoped Matrix BigOperators Real

noncomputable section

/-! ### `ℤ_N` Momentum-Twisted Partition Function and Exact `S`-Duality -/

/-- `ℤ_N` momentum-twisted Narain lattice theta function on `T²` with spatial holonomy `a ∈ ℤ_N`
(winding shift `w ↦ w + a / N`) and temporal holonomy `b ∈ ℤ_N` (momentum phase
`exp(2π i n b / N)`), constructed directly via `maxwellZTwisted`. -/
def narainThetaTwisted (R : ℝ) (τ : UHP) (N : ℕ) (a b : ZMod N) : ℂ :=
  maxwellZTwisted s2xs2Form (narainMetric R) τ
    ![0, (a.val : ℝ) / (N : ℝ)] ![0, (b.val : ℝ) / (N : ℝ)]

/-- `ℤ_N` momentum-twisted full compact boson partition function `Z_CB^{tw}(R, τ; a, b)`. -/
def compactBosonZTwisted (R : ℝ) (τ : UHP) (N : ℕ) (a b : ZMod N) : ℂ :=
  narainThetaTwisted R τ N a b / ((‖ModularForm.eta τ.1‖ ^ 2 : ℝ) : ℂ)

/-- At trivial holonomies `(0, 0)`, `narainThetaTwisted` reduces to `narainTheta`. -/
lemma narainThetaTwisted_zero (R : ℝ) (τ : UHP) (N : ℕ) :
    narainThetaTwisted R τ N 0 0 = narainTheta R τ := by
  unfold narainThetaTwisted narainTheta maxwellZ
  have hz : (![(0 : ℝ), (((0 : ZMod N).val : ℝ) / (N : ℝ))] : Fin 2 → ℝ) = 0 := by
    ext i; fin_cases i <;> simp
  rw [hz]

private lemma maxwellZTwisted_narain_eq_tsum (R : ℝ) (τ : UHP) (x y : ℝ) :
    maxwellZTwisted s2xs2Form (narainMetric R) τ ![0, x] ![0, y] =
      ∑' nw : ℤ × ℤ,
        Complex.exp (-π * quadC (maxwellMat s2xs2Form (narainMetric R) τ)
            ![(nw.1 : ℝ), (nw.2 : ℝ) + x] +
          2 * π * I * (((nw.1 : ℝ) * y : ℝ) : ℂ)) := by
  unfold maxwellZTwisted
  rw [← pairEquivFin2.tsum_eq]
  refine tsum_congr fun nw => ?_
  have hvec : (fun i : Fin 2 => ((pairEquivFin2 nw i : ℤ) : ℝ) + ![0, x] i) =
      ![(nw.1 : ℝ), (nw.2 : ℝ) + x] := by
    ext i; fin_cases i <;> simp [pairEquivFin2]
  have hdot : (![0, y] : Fin 2 → ℝ) ⬝ᵥ
      (latticeReal s2xs2Form *ᵥ ![(nw.1 : ℝ), (nw.2 : ℝ) + x]) = (nw.1 : ℝ) * y := by
    rw [latticeReal_s2xs2Form]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, mul_comm]
  rw [hvec, hdot]

/-- Explicit `ℤ × ℤ` series formula for `narainThetaTwisted`. -/
lemma narainThetaTwisted_eq_tsum (R : ℝ) (τ : UHP) (N : ℕ) (a b : ZMod N) :
    narainThetaTwisted R τ N a b =
      ∑' nw : ℤ × ℤ,
        Complex.exp (-π * quadC (maxwellMat s2xs2Form (narainMetric R) τ)
            ![(nw.1 : ℝ), (nw.2 : ℝ) + (a.val : ℝ) / (N : ℝ)] +
          2 * π * I * (((nw.1 : ℝ) * ((b.val : ℝ) / (N : ℝ)) : ℝ) : ℂ)) :=
  maxwellZTwisted_narain_eq_tsum R τ ((a.val : ℝ) / (N : ℝ)) ((b.val : ℝ) / (N : ℝ))

private lemma maxwellZTwisted_narain_shift_x (R : ℝ) (τ : UHP) (x y : ℝ) (m : ℤ) :
    maxwellZTwisted s2xs2Form (narainMetric R) τ ![0, x + (m : ℝ)] ![0, y] =
      maxwellZTwisted s2xs2Form (narainMetric R) τ ![0, x] ![0, y] := by
  rw [maxwellZTwisted_narain_eq_tsum, maxwellZTwisted_narain_eq_tsum]
  let e : ℤ × ℤ ≃ ℤ × ℤ := Equiv.prodCongr (Equiv.refl ℤ) (Equiv.addRight m)
  conv_rhs => rw [← e.tsum_eq]
  refine tsum_congr fun nw => ?_
  have h1 : (nw.2 : ℝ) + (x + (m : ℝ)) = ((e nw).2 : ℝ) + x := by
    simp [e]; ring
  have h0 : nw.1 = (e nw).1 := rfl
  rw [h0, h1]

private lemma zmod_val_neg_div {N : ℕ} [NeZero N] (b : ZMod N) :
    ∃ m : ℤ, (((-b).val : ℝ) / (N : ℝ)) = -((b.val : ℝ) / (N : ℝ)) + (m : ℝ) := by
  by_cases hb : b = 0
  · subst hb; exact ⟨0, by simp⟩
  · refine ⟨1, ?_⟩
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
    have hlt1 : b.val < N := ZMod.val_lt b
    have hlt2 : (-b).val < N := ZMod.val_lt (-b)
    have hbpos : 0 < b.val := Nat.pos_of_ne_zero fun h0 => hb ((ZMod.val_eq_zero b).mp h0)
    have hsum : (-b).val + b.val = N := by
      have hdiv : N ∣ ((-b).val + b.val) := by
        rw [← ZMod.natCast_eq_zero_iff]
        push_cast; simp
      rcases hdiv with ⟨k, hk⟩
      have hk0 : k ≠ 0 := by intro h0; subst h0; omega
      have hk2 : ¬ (2 ≤ k) := by
        intro h2
        have := Nat.mul_le_mul_left N h2
        omega
      have hk1 : k = 1 := by omega
      subst hk1; omega
    have hreal : ((-b).val : ℝ) + (b.val : ℝ) = (N : ℝ) := by exact_mod_cast hsum
    push_cast
    field_simp [hNpos.ne']
    linarith

/-- **Exact `S`-Duality of the `ℤ_N` Momentum-Twisted Narain Theta Function:**
Because the `ℤ_N` momentum symmetry is anomaly-free (`Bᵀ Q E = 0`), modular `S : τ ↦ -1/τ`
cleanly swaps the spatial and temporal `ℤ_N` holonomies `(a, b) ↦ (-b, a)`. -/
theorem narainThetaTwisted_S_duality {R : ℝ} (hRpos : 0 < R) (τ : UHP) (N : ℕ) [NeZero N]
    (a b : ZMod N) :
    narainThetaTwisted R (sl2Act sl2S τ) N (-b) a =
      (‖τ.1‖ : ℂ) * narainThetaTwisted R τ N a b := by
  have hS := maxwellZTwisted_S_duality s2xs2Form_isSymm s2xs2Form_isUnit_det
    (isHodgeMetric_narainMetric hRpos) τ
    ![0, (a.val : ℝ) / (N : ℝ)] ![0, (b.val : ℝ) / (N : ℝ)]
  have hpair : (![0, (a.val : ℝ) / (N : ℝ)] : Fin 2 → ℝ) ⬝ᵥ
      (latticeReal s2xs2Form *ᵥ ![0, (b.val : ℝ) / (N : ℝ)]) = 0 := by
    rw [latticeReal_s2xs2Form]
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  rw [s2xs2_S_prefactor, hpair, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at hS
  have hneg : (-![0, (b.val : ℝ) / (N : ℝ)] : Fin 2 → ℝ) = ![0, -((b.val : ℝ) / (N : ℝ))] := by
    ext i; fin_cases i <;> simp
  rw [hneg] at hS
  obtain ⟨m, hm⟩ := zmod_val_neg_div b
  unfold narainThetaTwisted
  rw [hm, maxwellZTwisted_narain_shift_x, hS]

/-- Exact `S`-duality of the `ℤ_N`-twisted full compact boson partition function:
`Z_CB^{tw}(R, -1 / τ; -b, a) = Z_CB^{tw}(R, τ; a, b)`. -/
theorem compactBosonZTwisted_S_duality {R : ℝ} (hRpos : 0 < R) (τ : UHP) (N : ℕ) [NeZero N]
    (a b : ZMod N) :
    compactBosonZTwisted R (sl2Act sl2S τ) N (-b) a = compactBosonZTwisted R τ N a b := by
  unfold compactBosonZTwisted
  rw [narainThetaTwisted_S_duality hRpos, norm_eta_sq_S, Complex.ofReal_mul]
  have hτ : (‖τ.1‖ : ℂ) ≠ 0 := by
    refine Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr fun h0 => ?_)
    have := τ.2; simp [h0] at this
  exact mul_div_mul_left _ _ hτ

/-! ### Exact `ℤ_N` Momentum Gauging (`R ↦ R / N`) and Non-Invertible Self-Duality at `R = √N` -/

private def zmodEquivFin (N : ℕ) [NeZero N] : ZMod N ≃ Fin N where
  toFun b := ⟨b.val, ZMod.val_lt b⟩
  invFun j := (j.val : ZMod N)
  left_inv b := ZMod.natCast_zmod_val b
  right_inv j := Fin.ext (ZMod.val_natCast_of_lt j.isLt)

/-- Character orthogonality for `ℤ_N`:
`∑_{b ∈ ℤ_N} exp(2π i n b / N) = N` if `N ∣ n`, and `0` otherwise. -/
private lemma zmod_character_sum (N : ℕ) [NeZero N] (n : ℤ) :
    (∑ b : ZMod N, Complex.exp (2 * π * I * (((n : ℝ) * ((b.val : ℝ) / (N : ℝ)) : ℝ) : ℂ))) =
      if (N : ℤ) ∣ n then (N : ℂ) else 0 := by
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let ζ : ℂ := Complex.exp (2 * π * I * (n : ℂ) / (N : ℂ))
  have hsum_eq :
      (∑ b : ZMod N, Complex.exp (2 * π * I * (((n : ℝ) * ((b.val : ℝ) / (N : ℝ)) : ℝ) : ℂ))) =
        ∑ j ∈ Finset.range N, ζ ^ j := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_equiv (zmodEquivFin N) _ _ fun b => ?_
    simp only [zmodEquivFin, Equiv.coe_fn_mk, ζ, ← Complex.exp_nat_mul]
    congr 1; push_cast; ring
  rw [hsum_eq]
  have hζN : ζ ^ N = 1 := by
    simp only [ζ, ← Complex.exp_nat_mul]
    rw [show (N : ℂ) * (2 * π * I * (n : ℂ) / (N : ℂ)) = (n : ℂ) * (2 * π * I) by
      field_simp [hNc]]
    exact Complex.exp_int_mul_two_pi_mul_I n
  split_ifs with hdiv
  · rcases hdiv with ⟨m, rfl⟩
    have hζ1 : ζ = 1 := by
      simp only [ζ, Int.cast_mul, Int.cast_natCast]
      rw [show 2 * π * I * ((N : ℂ) * (m : ℂ)) / (N : ℂ) = (m : ℂ) * (2 * π * I) by
        field_simp [hNc]]
      exact Complex.exp_int_mul_two_pi_mul_I m
    simp [hζ1]
  · have hζne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      rcases h1 with ⟨k, hk⟩
      have h2pi : (2 * π * I : ℂ) ≠ 0 := by
        have : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
        exact mul_ne_zero (mul_ne_zero two_ne_zero this) Complex.I_ne_zero
      have hnc : (n : ℂ) = ((N : ℤ) * k : ℤ) := by
        have hmul : (2 * π * I) * ((n : ℂ) / (N : ℂ)) = (2 * π * I) * (k : ℂ) := by
          calc (2 * π * I) * ((n : ℂ) / (N : ℂ)) = 2 * π * I * (n : ℂ) / (N : ℂ) := by ring
            _ = (k : ℂ) * (2 * π * I) := hk
            _ = (2 * π * I) * (k : ℂ) := by ring
        have hdiv_eq : (n : ℂ) / (N : ℂ) = (k : ℂ) := mul_left_cancel₀ h2pi hmul
        push_cast
        exact ((div_eq_iff hNc).mp hdiv_eq).trans (mul_comm _ _)
      exact hdiv ⟨k, Int.cast_injective hnc⟩
    rw [geom_sum_eq hζne, hζN, sub_self, zero_div]

/-- Euclidean-division bijection `ZMod N × ℤ ≃ ℤ` mapping `(a, w) ↦ N * w + a.val`. -/
private def zmodProdIntEquiv (N : ℕ) [NeZero N] : ZMod N × ℤ ≃ ℤ where
  toFun aw := (N : ℤ) * aw.2 + (aw.1.val : ℤ)
  invFun k := ((k : ZMod N), k / (N : ℤ))
  left_inv aw := by
    rcases aw with ⟨a, w⟩
    have hN : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr (NeZero.pos N)
    have hlt : (a.val : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr (ZMod.val_lt a)
    have hnn : (0 : ℤ) ≤ (a.val : ℤ) := Int.natCast_nonneg _
    ext
    · simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
        zero_add, ZMod.natCast_zmod_val]
    · simp only
      rw [add_comm, mul_comm (N : ℤ) w, Int.add_mul_ediv_right _ _ hN.ne',
        Int.ediv_eq_zero_of_lt hnn hlt, zero_add]
  right_inv k := by
    dsimp only
    have hN : (0 : ℤ) < (N : ℤ) := Int.natCast_pos.mpr (NeZero.pos N)
    have hrem : (((k : ZMod N).val : ℤ)) = k % (N : ℤ) := by
      have hmod_lt : k % (N : ℤ) < (N : ℤ) := Int.emod_lt_of_pos k hN
      have hmod_nn : 0 ≤ k % (N : ℤ) := Int.emod_nonneg k hN.ne'
      have h1 : (k % (N : ℤ)).toNat < N := by omega
      have h2 : ((k % (N : ℤ)).toNat : ZMod N) = (k : ZMod N) := by
        have hcast : (((k % (N : ℤ)).toNat : ℤ) : ZMod N) = (k % (N : ℤ) : ZMod N) := by
          rw [Int.toNat_of_nonneg hmod_nn]
        rw [← Int.cast_natCast, hcast]
        have hdiv := (Int.mul_ediv_add_emod k (N : ℤ)).symm
        have h3 := congrArg (Int.cast : ℤ → ZMod N) hdiv
        simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
          zero_add] at h3
        exact h3.symm
      rw [← h2, ZMod.val_natCast_of_lt h1, Int.toNat_of_nonneg hmod_nn]
    rw [hrem, Int.mul_ediv_add_emod]

/-- Reindexing a `ℤ × ℤ` sum restricted to `N ∣ nw.1` onto `(N * m, w)`. -/
private lemma tsum_ite_dvd_fst {N : ℕ} [NeZero N] (g : ℤ × ℤ → ℂ) :
    (∑' nw : ℤ × ℤ, if (N : ℤ) ∣ nw.1 then g nw else 0) =
      ∑' mw : ℤ × ℤ, g ((N : ℤ) * mw.1, mw.2) := by
  let φ : ℤ × ℤ → ℤ × ℤ := fun mw => ((N : ℤ) * mw.1, mw.2)
  have hφ_inj : Function.Injective φ := fun a b h => by
    rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
    have hNz : (N : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne N)
    exact Prod.ext (mul_left_cancel₀ hNz h1) h2
  have hsupp : Function.support (fun nw : ℤ × ℤ => if (N : ℤ) ∣ nw.1 then g nw else 0) ⊆
      Set.range φ := by
    intro nw hnw
    by_contra hnr
    apply hnw
    dsimp only
    rw [if_neg]
    rintro ⟨m, hm⟩
    exact hnr ⟨(m, nw.2), Prod.ext hm.symm rfl⟩
  rw [← hφ_inj.tsum_eq hsupp]
  refine tsum_congr fun mw => ?_
  simp only [φ, if_pos (dvd_mul_right (N : ℤ) mw.1)]

/-- **Exact `ℤ_N` Momentum Gauging = Radius Rescaling (`R ↦ R / N`):**
For every radius `R > 0`, modular parameter `τ ∈ ℍ`, and integer `N ≥ 1`, gauging the `ℤ_N`
momentum symmetry rescales the compactification radius from `R` to `R / N`:
`(1 / N) ∑_{a, b ∈ ℤ_N} Θ_R^{tw}(τ; a, b) = Θ_{R / N}(τ)`. -/
theorem narainTheta_gauging_zN {R : ℝ} (hRpos : 0 < R) (τ : UHP) (N : ℕ) [NeZero N] :
    (1 / (N : ℂ)) * ∑ a : ZMod N, ∑ b : ZMod N, narainThetaTwisted R τ N a b =
      narainTheta (R / (N : ℝ)) τ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hNc : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hRne : R ≠ 0 := hRpos.ne'
  have hRNpos : 0 < R / (N : ℝ) := div_pos hRpos hNpos
  let F : ℤ × ℤ → ℂ := fun mk =>
    Complex.exp (-π * quadC (maxwellMat s2xs2Form (narainMetric (R / (N : ℝ))) τ)
      ![(mk.1 : ℝ), (mk.2 : ℝ)])
  have hF_summable : Summable F := by
    simpa [F] using summable_narain_shifted hRNpos τ 0 0 (fun _ => 0)
  have hstep_a : ∀ a : ZMod N,
      (1 / (N : ℂ)) * ∑ b : ZMod N, narainThetaTwisted R τ N a b =
        ∑' mw : ℤ × ℤ, F (mw.1, (N : ℤ) * mw.2 + (a.val : ℤ)) := by
    intro a
    simp_rw [narainThetaTwisted_eq_tsum]
    have hsum_b : ∀ b : ZMod N,
        Summable (fun nw : ℤ × ℤ =>
          Complex.exp (-π * quadC (maxwellMat s2xs2Form (narainMetric R) τ)
              ![(nw.1 : ℝ), (nw.2 : ℝ) + (a.val : ℝ) / (N : ℝ)] +
            2 * π * I * (((nw.1 : ℝ) * ((b.val : ℝ) / (N : ℝ)) : ℝ) : ℂ))) := fun b => by
      simpa using summable_narain_shifted hRpos τ 0 ((a.val : ℝ) / (N : ℝ))
        (fun nw => (nw.1 : ℝ) * ((b.val : ℝ) / (N : ℝ)))
    rw [← Summable.tsum_finsetSum (fun b _ => hsum_b b), ← tsum_mul_left]
    have hinner : ∀ nw : ℤ × ℤ,
        (1 / (N : ℂ)) * ∑ b : ZMod N,
            Complex.exp (-π * quadC (maxwellMat s2xs2Form (narainMetric R) τ)
                ![(nw.1 : ℝ), (nw.2 : ℝ) + (a.val : ℝ) / (N : ℝ)] +
              2 * π * I * (((nw.1 : ℝ) * ((b.val : ℝ) / (N : ℝ)) : ℝ) : ℂ)) =
          if (N : ℤ) ∣ nw.1 then
            Complex.exp (-π * quadC (maxwellMat s2xs2Form (narainMetric R) τ)
              ![(nw.1 : ℝ), (nw.2 : ℝ) + (a.val : ℝ) / (N : ℝ)])
          else 0 := fun nw => by
      simp_rw [Complex.exp_add, ← Finset.mul_sum, zmod_character_sum]
      split_ifs
      · field_simp [hNc]
      · simp
    simp_rw [hinner]
    rw [tsum_ite_dvd_fst]
    refine tsum_congr fun mw => ?_
    dsimp only [F]
    congr 1
    rw [neg_pi_quadC_narain, neg_pi_quadC_narain]
    simp only [Int.cast_mul, Int.cast_natCast, Int.cast_add]
    have hGeq : ((N : ℝ) * (mw.1 : ℝ)) ^ 2 * R⁻¹ ^ 2 +
          ((mw.2 : ℝ) + (a.val : ℝ) / (N : ℝ)) ^ 2 * R ^ 2 =
        (mw.1 : ℝ) ^ 2 * (R / (N : ℝ))⁻¹ ^ 2 +
          ((N : ℝ) * (mw.2 : ℝ) + (a.val : ℝ)) ^ 2 * (R / (N : ℝ)) ^ 2 := by
      field_simp [hRne, hNpos.ne']
    have hQeq : ((N : ℝ) * (mw.1 : ℝ)) * ((mw.2 : ℝ) + (a.val : ℝ) / (N : ℝ)) =
        (mw.1 : ℝ) * ((N : ℝ) * (mw.2 : ℝ) + (a.val : ℝ)) := by
      field_simp [hNpos.ne']
    rw [hGeq, hQeq]
  rw [Finset.mul_sum]
  simp_rw [hstep_a]
  let eOut : ZMod N × (ℤ × ℤ) ≃ ℤ × ℤ :=
    { toFun := fun p => (p.2.1, (N : ℤ) * p.2.2 + (p.1.val : ℤ))
      invFun := fun mk => (((zmodProdIntEquiv N).symm mk.2).1,
        (mk.1, ((zmodProdIntEquiv N).symm mk.2).2))
      left_inv := fun ⟨a, m, w⟩ => by
        have h := (zmodProdIntEquiv N).left_inv (a, w)
        dsimp [zmodProdIntEquiv] at h ⊢
        rcases Prod.ext_iff.mp h with ⟨h1, h2⟩
        exact Prod.ext h1 (Prod.ext rfl h2)
      right_inv := fun ⟨m, k⟩ => by
        have h := (zmodProdIntEquiv N).right_inv k
        dsimp [zmodProdIntEquiv] at h ⊢
        exact Prod.ext rfl h }
  have hsumm_out : Summable (fun p : ZMod N × (ℤ × ℤ) => F (eOut p)) :=
    eOut.summable_iff.mpr hF_summable
  have hLHS : (∑ a : ZMod N, ∑' mw : ℤ × ℤ, F (mw.1, (N : ℤ) * mw.2 + (a.val : ℤ))) =
      ∑' mk : ℤ × ℤ, F mk := by
    have hprod := (hsumm_out.tsum_prod'
      (fun a => hsumm_out.comp_injective (Prod.mk_right_injective a))).trans (tsum_fintype _)
    rw [← eOut.tsum_eq]
    exact hprod.symm
  rw [hLHS, narainTheta, maxwellZ_eq_tsum, ← pairEquivFin2.tsum_eq]
  refine tsum_congr fun mk => ?_
  have hfun : (fun i : Fin 2 => ((pairEquivFin2 mk i : ℤ) : ℝ)) = ![(mk.1 : ℝ), (mk.2 : ℝ)] := by
    ext i; fin_cases i <;> simp [pairEquivFin2]
  rw [hfun]

/-- Full compact boson `ℤ_N` momentum gauging identity:
`(1 / N) ∑_{a, b ∈ ℤ_N} Z_CB^{tw}(R, τ; a, b) = Z_CB(R / N, τ)`. -/
theorem compactBosonZ_gauging_zN {R : ℝ} (hRpos : 0 < R) (τ : UHP) (N : ℕ) [NeZero N] :
    (1 / (N : ℂ)) * ∑ a : ZMod N, ∑ b : ZMod N, compactBosonZTwisted R τ N a b =
      compactBosonZ (R / (N : ℝ)) τ := by
  unfold compactBosonZTwisted compactBosonZ
  simp_rw [← Finset.sum_div, mul_div_assoc']
  rw [narainTheta_gauging_zN hRpos τ N]

/-- **Exact Non-Invertible Self-Duality at `R = √N` (Narain Theta Function):**
For every `N ≥ 1` and `τ ∈ ℍ`, gauging `ℤ_N` momentum symmetry leaves `Θ_{√N}(τ)` invariant,
since `√N / N = 1 / √N` and T-duality maps `1 / √N ↦ √N`. -/
theorem narainTheta_self_dual_sqrt_N (τ : UHP) (N : ℕ) [NeZero N] :
    (1 / (N : ℂ)) * ∑ a : ZMod N, ∑ b : ZMod N, narainThetaTwisted (Real.sqrt N) τ N a b =
      narainTheta (Real.sqrt N) τ := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  have hsqrtPos : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNpos
  rw [narainTheta_gauging_zN hsqrtPos τ N]
  have hdiv : Real.sqrt N / (N : ℝ) = 1 / Real.sqrt N := by
    have hsq : Real.sqrt N * Real.sqrt N = (N : ℝ) := Real.mul_self_sqrt hNpos.le
    field_simp [hNpos.ne', hsqrtPos.ne']
    linarith
  rw [hdiv, narainTheta_t_duality hsqrtPos]

/-- **Exact Non-Invertible Self-Duality at `R = √N` (Full Compact Boson Partition Function):**
For every `N ≥ 1` and `τ ∈ ℍ`, `(1 / N) ∑_{a, b ∈ ℤ_N} Z_CB^{tw}(√N, τ; a, b) = Z_CB(√N, τ)`. -/
theorem compactBosonZ_self_dual_sqrt_N (τ : UHP) (N : ℕ) [NeZero N] :
    (1 / (N : ℂ)) * ∑ a : ZMod N, ∑ b : ZMod N, compactBosonZTwisted (Real.sqrt N) τ N a b =
      compactBosonZ (Real.sqrt N) τ := by
  unfold compactBosonZTwisted compactBosonZ
  simp_rw [← Finset.sum_div, mul_div_assoc']
  rw [narainTheta_self_dual_sqrt_N τ N]

end

end EverythingIsALie.GeneralizedSymmetries.CompactBoson
