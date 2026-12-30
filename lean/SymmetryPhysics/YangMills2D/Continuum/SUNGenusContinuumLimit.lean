/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.Continuum.SUNHigherRepAreaLaw
import SymmetryPhysics.YangMills2D.Geometry.WittenSymplecticVolume

/-!
# All-`N` (`N ≥ 2`) Higher-Representation Continuum Limits, Dynamical Casimir Scaling, Witten Zeta Convergence, and Higher-Genus (`g ≥ 2`) Partition Function Limit

Combines `YangMills2DSUNHigherRepAreaLaw` and `YangMills2DSUNHigherRepLimit` with the Weyl
dimension formula of `YangMills2DSUNCasimirAndWeyl` to establish three main theorems for every
`N ≥ 2`:

1. **Higher-representation continuum string tension, dynamical Casimir scaling, and refined
   rectangular Wilson-loop continuum limit:**
   for every `N ≥ 2` and every `lam : SUNDomPart N`,
   - `suNStringTensionRep N hN lam (N / a²) / a² → suNCasimir N lam.val` as `a → 0⁺`;
   - `suNStringTensionRep N hN lam (N / a²) / suNStringTension N (N / a²) → C₂(lam) / C₂(fund)` as `a → 0⁺`;
   - on refined `(k * Lx) × (k * Ly)` grids with `β_k = N * k² / a₀²`,
     `rectWilsonLoopRepExpectation ... → exp(-suNCasimir N lam.val * (R₀ * T₀ * a₀²))`.
2. **All-`N` (`N ≥ 2`), all-genus (`g ≥ 2`) Witten zeta convergence and zero-area limit:**
   via the adjacent-difference Dynkin lower bound `∏ (m_k + 1) ≤ suNWeylDimReal N lam.val`,
   proves `Summable (fun lam => (suNWeylDimReal N lam.val) ^ (-(2 * (g : ℝ) - 2)))`,
   strict positivity `0 < wittenZetaSUN N g`, exact `N = 2, 3` agreements, and
   `suNMigdalWittenZ N g A → wittenZetaSUN N g` as `A → 0⁺`.
3. **All-`N` (`N ≥ 2`), genus-`g` (`g ≥ 2`) Wilson-action character-series continuum partition function limit:**
   where `suNWilsonPartitionNorm` is defined as the normalized character series
   `∑_λ d_λ^{2-2g} c_λ(N, β)^P` (proved equal to the `2g`-handle Haar integral of `P`-fold Wilson
   plaquette convolutions for `P ≥ N²`, `β > 0` in `SUNWilsonHaarLimit.lean`),
   `Tendsto (fun P : ℕ => suNWilsonPartitionNorm N hN g P (N * P / A)) atTop (nhds (suNMigdalWittenZ N g A))`
   for every `A > 0` by dominated convergence against `wittenZetaSUN N g`.
-/

namespace SymmetryPhysics.YangMills2D.SUN
open SymmetryPhysics.Lie.Representations
open SymmetryPhysics.Lie.Anomalies
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.CompactLie

open scoped BigOperators Matrix Real ENNReal
open MeasureTheory Filter Topology
open SymmetryPhysics.Lie SymmetryPhysics.LatticeGauge.SUND4 SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.YangMills2D.GrossWittenWadia SymmetryPhysics.YangMills2D.SU2
open SymmetryPhysics.YangMills2D.WittenSymplecticVolume

noncomputable section

/-! ### 1. Higher-Representation String Tension, Dynamical Casimir Scaling & Loop Continuum Limit -/

/-- Representation-`lam` lattice string tension `σ_lam(N, β) = -log(c_lam(N, β))`. -/
def suNStringTensionRep (N : ℕ) (hN : 2 ≤ N) (lam : SUNDomPart N) (β : ℝ) : ℝ :=
  -Real.log (suNPlaqCharRatioReal N hN lam β)

/-- **Exact All-`N`, All-Representation Continuum String-Tension Limit:**
for every `N ≥ 2` and every dominant representation `lam : SUNDomPart N`,
`suNStringTensionRep N hN lam (N / a²) / a² → suNCasimir N lam.val` as `a → 0⁺`. -/
theorem tendsto_suN_stringTensionRep_continuum {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) :
    Tendsto (fun a : ℝ => suNStringTensionRep N hN lam ((N : ℝ) / a ^ 2) / a ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (suNCasimir N lam.val)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsq_zero : Tendsto (fun a : ℝ => a ^ 2) (nhdsWithin 0 (Set.Ioi 0)) (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using ((continuous_pow 2).tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (eventually_of_mem self_mem_nhdsWithin fun a (ha : 0 < a) => sq_pos_of_pos ha)
  have hβ_top : Tendsto (fun a : ℝ => (N : ℝ) / a ^ 2) (nhdsWithin 0 (Set.Ioi 0)) atTop :=
    (Tendsto.const_mul_atTop hNpos (tendsto_inv_nhdsGT_zero.comp hsq_zero)).congr fun a => by
      simp [div_eq_mul_inv]
  have hr_lim : Tendsto (fun a : ℝ => suNPlaqCharRatioReal N hN lam ((N : ℝ) / a ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) :=
    (tendsto_suN_plaqCharRatio_one hN lam).comp hβ_top
  have h1m_lim : Tendsto (fun a : ℝ => (1 - suNPlaqCharRatioReal N hN lam ((N : ℝ) / a ^ 2)) / a ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (suNCasimir N lam.val)) :=
    ((tendsto_suN_plaqCharRatio_asymp hN lam).comp hβ_top).congr' <| by
      filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
      dsimp only [Function.comp_apply]; field_simp [hNpos.ne', ha.ne']
  have hhi : Tendsto (fun a : ℝ =>
      ((1 - suNPlaqCharRatioReal N hN lam ((N : ℝ) / a ^ 2)) / a ^ 2) /
        suNPlaqCharRatioReal N hN lam ((N : ℝ) / a ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (suNCasimir N lam.val)) := by
    have h := h1m_lim.div hr_lim one_ne_zero; rwa [div_one] at h
  have hpos : ∀ᶠ a : ℝ in nhdsWithin 0 (Set.Ioi 0),
      0 < suNPlaqCharRatioReal N hN lam ((N : ℝ) / a ^ 2) :=
    hr_lim.eventually (Ioi_mem_nhds one_pos)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1m_lim hhi ?_ ?_
  · filter_upwards [self_mem_nhdsWithin, hpos] with a (ha : 0 < a) hr
    unfold suNStringTensionRep
    exact div_le_div_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos hr]) (sq_nonneg a)
  · filter_upwards [self_mem_nhdsWithin, hpos] with a (ha : 0 < a) hr
    unfold suNStringTensionRep
    set r := suNPlaqCharRatioReal N hN lam ((N : ℝ) / a ^ 2)
    have hlog := Real.one_sub_inv_le_log_of_pos hr
    have heq : (1 - r) / a ^ 2 / r = -(1 - r⁻¹) / a ^ 2 := by field_simp [hr.ne', ha.ne']; ring
    rw [heq]; exact div_le_div_of_nonneg_right (by linarith) (sq_nonneg a)

/-- **Exact All-`N`, All-Representation Dynamical Casimir Scaling in the Continuum Limit:**
for every `N ≥ 2` and every dominant representation `lam : SUNDomPart N`,
`σ_lam(N, N/a²) / σ_fund(N, N/a²) → C₂(lam) / C₂(fund)` as `a → 0⁺`. -/
theorem tendsto_suN_casimirScaling_continuum {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) :
    Tendsto (fun a : ℝ =>
        suNStringTensionRep N hN lam ((N : ℝ) / a ^ 2) / suNStringTension N ((N : ℝ) / a ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (suNCasimir N lam.val / suNCasimir N (fundPart N))) := by
  have hcf_pos : 0 < suNCasimir N (fundPart N) := by
    rw [suNCasimir_fund hN]
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact div_pos (by nlinarith) (by positivity)
  have hfund : Tendsto (fun a : ℝ => suNStringTension N ((N : ℝ) / a ^ 2) / a ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (suNCasimir N (fundPart N))) := by
    rw [suNCasimir_fund hN]; exact tendsto_suN_stringTension_continuum hN
  refine ((tendsto_suN_stringTensionRep_continuum hN lam).div hfund hcf_pos.ne').congr' ?_
  filter_upwards [self_mem_nhdsWithin] with a (ha : 0 < a)
  exact div_div_div_cancel_right₀ (pow_ne_zero 2 ha.ne') _ _

/-- Adjoint dynamical Casimir scaling `σ_adj / σ_fund → 2 N² / (N² - 1)` for every `N ≥ 2`. -/
theorem tendsto_suN_casimirScaling_adj {N : ℕ} (hN : 2 ≤ N) :
    Tendsto (fun a : ℝ =>
        suNStringTensionRep N hN (adjDomPart hN) ((N : ℝ) / a ^ 2) /
          suNStringTension N ((N : ℝ) / a ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 * (N : ℝ) ^ 2 / ((N : ℝ) ^ 2 - 1))) := by
  simpa [adjDomPart, suN_casimir_scaling_adj hN] using
    tendsto_suN_casimirScaling_continuum hN (adjDomPart hN)

/-- Antisymmetric `k`-box dynamical Casimir scaling `σ_{Λ^k} / σ_fund → k(N - k) / (N - 1)`. -/
theorem tendsto_suN_casimirScaling_antisym {N k : ℕ} (hN : 2 ≤ N) (hk : k < N) :
    Tendsto (fun a : ℝ =>
        suNStringTensionRep N hN (antisymDomPart hk) ((N : ℝ) / a ^ 2) /
          suNStringTension N ((N : ℝ) / a ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ((k : ℝ) * ((N : ℝ) - (k : ℝ)) / ((N : ℝ) - 1))) := by
  simpa [antisymDomPart, suN_casimir_scaling_antisym hN (le_of_lt hk)] using
    tendsto_suN_casimirScaling_continuum hN (antisymDomPart hk)

/-- **Exact All-`N`, All-Representation Refined Rectangular Wilson-Loop Continuum Limit:**
on any refined open grid `(k * Lx) × (k * Ly)` with lattice spacing `a_k = a₀ / k → 0`,
`⟨W^{(lam)}_{(k R₀) × (k T₀)}⟩(N k² / a₀²) → exp(-suNCasimir N lam.val * (R₀ T₀ a₀²))`. -/
theorem tendsto_suN_rectWilsonLoopRep_continuum {N Lx Ly x₀ y₀ R₀ T₀ : ℕ} (hN : 2 ≤ N)
    (hx : x₀ + R₀ ≤ Lx) (hy : y₀ + T₀ ≤ Ly) (lam : SUNDomPart N) {a₀ : ℝ} (ha₀ : 0 < a₀) :
    Tendsto
      (fun k : ℕ => rectWilsonLoopRepExpectation hN (k * Lx) (k * Ly) (k * x₀) (k * y₀) (k * R₀) (k * T₀)
        (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left k hx)
        (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left k hy) lam ((N : ℝ) * (k : ℝ) ^ 2 / a₀ ^ 2))
      atTop (nhds ((Real.exp (-suNCasimir N lam.val * ((R₀ : ℝ) * (T₀ : ℝ) * a₀ ^ 2)) : ℝ) : ℂ)) := by
  have hak : Tendsto (fun k : ℕ => a₀ / (k : ℝ)) atTop (nhdsWithin 0 (Set.Ioi 0)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul a₀)
      (eventually_atTop.mpr ⟨1, fun k hk => div_pos ha₀ (Nat.cast_pos.mpr (by omega))⟩)
  have hβ_top : Tendsto (fun k : ℕ => (N : ℝ) * (k : ℝ) ^ 2 / a₀ ^ 2) atTop atTop := by
    have hsq : Tendsto (fun k : ℕ => ((k : ℝ) ^ 2)) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).comp (tendsto_natCast_atTop_atTop (R := ℝ))
    exact (hsq.const_mul_atTop (by positivity : (0 : ℝ) < (N : ℝ))).atTop_div_const (sq_pos_of_pos ha₀)
  have hr_pos : ∀ᶠ k : ℕ in atTop,
      0 < suNPlaqCharRatioReal N hN lam ((N : ℝ) * (k : ℝ) ^ 2 / a₀ ^ 2) :=
    ((tendsto_suN_plaqCharRatio_one hN lam).comp hβ_top).eventually (Ioi_mem_nhds one_pos)
  have hc := (Complex.continuous_ofReal.tendsto _).comp <| (Real.continuous_exp.tendsto _).comp <|
    (((tendsto_suN_stringTensionRep_continuum hN lam).comp hak).neg).mul_const
      ((R₀ : ℝ) * (T₀ : ℝ) * a₀ ^ 2)
  refine hc.congr' ?_
  filter_upwards [eventually_ge_atTop 1, hr_pos] with k hk hr
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hβ_eq : (N : ℝ) / (a₀ / (k : ℝ)) ^ 2 = (N : ℝ) * (k : ℝ) ^ 2 / a₀ ^ 2 := by
    field_simp [ha₀.ne', hk_pos.ne']
  dsimp only [Function.comp_apply]
  rw [rectWilsonLoopRepExpectation_eq_pow, suNPlaqCharRatio_eq_ofReal, ← Complex.ofReal_pow]
  congr 1; rw [hβ_eq, suNStringTensionRep, neg_div, neg_neg]
  rw [show ((Real.log (suNPlaqCharRatioReal N hN lam ((N : ℝ) * (k : ℝ) ^ 2 / a₀ ^ 2))) /
      (a₀ / (k : ℝ)) ^ 2) * ((R₀ : ℝ) * (T₀ : ℝ) * a₀ ^ 2) =
      (((k * R₀ * (k * T₀) : ℕ) : ℝ)) *
        Real.log (suNPlaqCharRatioReal N hN lam ((N : ℝ) * (k : ℝ) ^ 2 / a₀ ^ 2)) by
      push_cast; field_simp [ha₀.ne', hk_pos.ne'],
    Real.exp_nat_mul, Real.exp_log hr]

/-! ### 2. All-`N` (`N ≥ 2`) Witten Zeta Convergence and Zero-Area Limit (`g ≥ 2`) -/

/-- Explicit bijection `(Fin (N - 1) → ℕ) ≃ SUNDomPart N` via adjacent Dynkin differences
`m_k = lam k - lam (k + 1)`. -/
def suNDomPartDynkinEquiv {N : ℕ} (hN : 2 ≤ N) : (Fin (N - 1) → ℕ) ≃ SUNDomPart N where
  toFun m :=
    { val := fun i => ∑ k : Fin (N - 1), if i.1 ≤ k.1 then m k else 0
      antitone a b hab := Finset.sum_le_sum fun k _ => by
        split_ifs with h1 h2
        · exact le_rfl
        · exact absurd (le_trans (show a.1 ≤ b.1 from hab) h1) h2
        · exact Nat.zero_le _
        · exact le_rfl
      last_zero _ := Finset.sum_eq_zero fun k _ => if_neg (by dsimp; omega) }
  invFun lam := fun k => lam.val ⟨k.1, by omega⟩ - lam.val ⟨k.1 + 1, by omega⟩
  left_inv m := by
    funext k; dsimp only
    have hsplit : (∑ r : Fin (N - 1), if k.1 ≤ r.1 then m r else 0) =
        m k + ∑ r : Fin (N - 1), if k.1 + 1 ≤ r.1 then m r else 0 := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), if_pos le_rfl]
      congr 1
      rw [← Finset.add_sum_erase _ (fun r : Fin (N - 1) => if k.1 + 1 ≤ r.1 then m r else 0)
        (Finset.mem_univ k), if_neg (by omega), zero_add]
      refine Finset.sum_congr rfl fun r hr => ?_
      have hrk : r.1 ≠ k.1 := fun h => (Finset.mem_erase.mp hr).1 (Fin.ext h)
      by_cases h : k.1 ≤ r.1
      · rw [if_pos h, if_pos (by omega)]
      · rw [if_neg h, if_neg (by omega)]
    omega
  right_inv lam := by
    have hrec : ∀ d : ℕ, ∀ (i : Fin N), N - 1 - i.1 = d →
        (∑ k : Fin (N - 1), if i.1 ≤ k.1 then lam.val ⟨k.1, by omega⟩ - lam.val ⟨k.1 + 1, by omega⟩ else 0) =
          lam.val i := by
      intro d; induction d with
      | zero =>
        intro i hi
        have hi_eq : i = ⟨N - 1, by omega⟩ := Fin.ext (by dsimp; omega)
        rw [hi_eq, lam.last_zero (by omega)]
        exact Finset.sum_eq_zero fun k _ => if_neg (by dsimp; omega)
      | succ d ih =>
        intro i hi
        let k₀ : Fin (N - 1) := ⟨i.1, by omega⟩
        let i' : Fin N := ⟨i.1 + 1, by omega⟩
        have hstep : (∑ k : Fin (N - 1), if i.1 ≤ k.1 then lam.val ⟨k.1, by omega⟩ - lam.val ⟨k.1 + 1, by omega⟩ else 0) =
            (lam.val i - lam.val i') +
              ∑ k : Fin (N - 1), if i'.1 ≤ k.1 then lam.val ⟨k.1, by omega⟩ - lam.val ⟨k.1 + 1, by omega⟩ else 0 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), if_pos le_rfl]
          congr 1
          rw [← Finset.add_sum_erase _ (fun k : Fin (N - 1) =>
              if i'.1 ≤ k.1 then lam.val ⟨k.1, by omega⟩ - lam.val ⟨k.1 + 1, by omega⟩ else 0)
            (Finset.mem_univ k₀), if_neg (by dsimp [k₀, i']; omega), zero_add]
          refine Finset.sum_congr rfl fun k hk => ?_
          have hkk : k.1 ≠ i.1 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
          by_cases h : i.1 ≤ k.1
          · rw [if_pos h, if_pos (by dsimp [i']; omega)]
          · rw [if_neg h, if_neg (by dsimp [i']; omega)]
        rw [hstep, ih i' (by dsimp [i']; omega)]
        have hle : lam.val i' ≤ lam.val i := lam.antitone (show i ≤ i' by change i.1 ≤ i.1 + 1; omega)
        omega
    ext i; exact hrec (N - 1 - i.1) i rfl

/-- Universal all-`N` (`N ≥ 2`) Weyl dimension lower bound: keeping only the `N - 1` adjacent
root factors `j = i + 1` in the Weyl dimension formula yields
`∏ k : Fin (N - 1), (lam k - lam (k + 1) + 1) ≤ suNWeylDimReal N lam.val`. -/
theorem prod_dynkin_succ_le_suNWeylDimReal {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) :
    (∏ k : Fin (N - 1), ((lam.val ⟨k.1, by omega⟩ - lam.val ⟨k.1 + 1, by omega⟩ + 1 : ℕ) : ℝ)) ≤
      suNWeylDimReal N lam.val := by
  unfold suNWeylDimReal
  let f : Fin N → Fin N → ℝ := fun i j =>
    if i.1 < j.1 then ((lam.val i : ℝ) - (lam.val j : ℝ) + ((j.1 : ℝ) - (i.1 : ℝ))) / ((j.1 : ℝ) - (i.1 : ℝ)) else 1
  have hf_ge1 (i j : Fin N) : 1 ≤ f i j := by
    dsimp only [f]; split_ifs with hij
    · have hji : (0 : ℝ) < (j.1 : ℝ) - (i.1 : ℝ) := by
        have : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij; linarith
      have hlam : (lam.val j : ℝ) ≤ (lam.val i : ℝ) := Nat.cast_le.mpr (lam.antitone (le_of_lt hij))
      rw [one_le_div hji]; linarith
    · exact le_rfl
  let rowLB (i : Fin N) : ℝ :=
    if h : i.1 < N - 1 then ((lam.val i - lam.val ⟨i.1 + 1, by omega⟩ + 1 : ℕ) : ℝ) else 1
  have hrow_le (i : Fin N) : rowLB i ≤ ∏ j : Fin N, f i j := by
    dsimp only [rowLB]; split_ifs with hi
    · let j₀ : Fin N := ⟨i.1 + 1, by omega⟩
      have hj0 : f i j₀ = ((lam.val i - lam.val j₀ + 1 : ℕ) : ℝ) := by
        have hlt : i.1 < j₀.1 := by dsimp [j₀]; omega
        have hle : lam.val j₀ ≤ lam.val i := lam.antitone (le_of_lt hlt)
        dsimp only [f]; rw [if_pos hlt]
        have hdiff : (j₀.1 : ℝ) - (i.1 : ℝ) = 1 := by dsimp [j₀]; push_cast; ring
        rw [hdiff, div_one, Nat.cast_add, Nat.cast_one, Nat.cast_sub hle]
      rw [← hj0, ← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
      exact le_mul_of_one_le_right (le_trans zero_le_one (hf_ge1 i j₀))
        (Finset.one_le_prod fun j _ => hf_ge1 i j)
    · exact Finset.one_le_prod fun j _ => hf_ge1 i j
  have hprod_row : (∏ k : Fin (N - 1), ((lam.val ⟨k.1, by omega⟩ - lam.val ⟨k.1 + 1, by omega⟩ + 1 : ℕ) : ℝ)) =
      ∏ i : Fin N, rowLB i := by
    let last : Fin N := ⟨N - 1, by omega⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ last),
      show rowLB last = 1 by dsimp [rowLB, last]; rw [dif_neg (by omega)], one_mul]
    refine Finset.prod_bij (fun k _ => (⟨k.1, by omega⟩ : Fin N))
      (fun k _ => Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [last] at this; omega,
        Finset.mem_univ _⟩)
      (fun _ _ _ _ h => Fin.ext (by have := congrArg Fin.val h; exact this))
      (fun i hi => by
        have hne : i.1 ≠ N - 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
        exact ⟨⟨i.1, by omega⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun k _ => by dsimp [rowLB]; rw [dif_pos k.2])
  rw [hprod_row]
  exact Finset.prod_le_prod (fun i _ => by dsimp [rowLB]; split_ifs <;> positivity) (fun i _ => hrow_le i)

private lemma summable_one_div_succ_sq :
    Summable (fun n : ℕ => 1 / ((n : ℝ) + 1) ^ 2) :=
  ((Real.summable_one_div_nat_pow.mpr one_lt_two).comp_injective Nat.succ_injective).congr
    fun n => by rw [Function.comp_apply, Nat.cast_succ]

private lemma summable_fin_prod_inv_sq (d : ℕ) :
    Summable (fun m : Fin d → ℕ => ∏ k : Fin d, (1 / ((m k : ℝ) + 1) ^ 2)) := by
  induction d with
  | zero => exact Summable.of_finite
  | succ d ih =>
    have hnn : ∀ p : ℕ × (Fin d → ℕ),
        0 ≤ (1 / ((p.1 : ℝ) + 1) ^ 2) * (∏ k : Fin d, 1 / ((p.2 k : ℝ) + 1) ^ 2) := fun p =>
      mul_nonneg (one_div_nonneg.mpr (sq_nonneg _))
        (Finset.prod_nonneg fun _ _ => one_div_nonneg.mpr (sq_nonneg _))
    have hprod : Summable (fun p : ℕ × (Fin d → ℕ) =>
        (1 / ((p.1 : ℝ) + 1) ^ 2) * (∏ k : Fin d, 1 / ((p.2 k : ℝ) + 1) ^ 2)) := by
      rw [summable_prod_of_nonneg hnn]
      refine ⟨fun n => ih.mul_left (1 / ((n : ℝ) + 1) ^ 2), ?_⟩
      simp_rw [tsum_mul_left]
      exact summable_one_div_succ_sq.mul_right _
    have hinj : Function.Injective (fun m : Fin (d + 1) → ℕ => (m 0, fun k : Fin d => m k.succ)) := by
      intro m₁ m₂ h
      exact funext fun i => Fin.cases (congrArg Prod.fst h) (fun k => congrFun (congrArg Prod.snd h) k) i
    exact (hprod.comp_injective hinj).congr fun m =>
      (Fin.prod_univ_succ (fun k : Fin (d + 1) => 1 / ((m k : ℝ) + 1) ^ 2)).symm

/-- All-`N` zero-area Witten zeta function `ζ_{SU(N)}(2g - 2) = ∑' lam, d_lam^{-(2g - 2)}`. -/
def wittenZetaSUN (N g : ℕ) : ℝ :=
  ∑' lam : SUNDomPart N, 1 / (suNWeylDimReal N lam.val) ^ (2 * g - 2)

/-- **Unconditional All-`N` (`N ≥ 2`), All-Genus (`g ≥ 2`) Witten Zeta Summability:**
`∑' lam : SUNDomPart N, 1 / (suNWeylDimReal N lam.val) ^ (2g - 2) < ∞`. -/
theorem summable_wittenZetaSUN {N g : ℕ} (hN : 2 ≤ N) (hg : 2 ≤ g) :
    Summable (fun lam : SUNDomPart N => 1 / (suNWeylDimReal N lam.val) ^ (2 * g - 2)) := by
  rw [← (suNDomPartDynkinEquiv hN).summable_iff]
  refine Summable.of_nonneg_of_le
    (fun m => one_div_nonneg.mpr (pow_nonneg (suNWeylDimReal_pos (suNDomPartDynkinEquiv hN m).antitone).le _))
    (fun m => ?_) (summable_fin_prod_inv_sq (N - 1))
  dsimp only [Function.comp_apply]
  have hlb := prod_dynkin_succ_le_suNWeylDimReal hN (suNDomPartDynkinEquiv hN m)
  have heq : (∏ k : Fin (N - 1), (((suNDomPartDynkinEquiv hN m).val ⟨k.1, by omega⟩ -
      (suNDomPartDynkinEquiv hN m).val ⟨k.1 + 1, by omega⟩ + 1 : ℕ) : ℝ)) =
      ∏ k : Fin (N - 1), ((m k : ℝ) + 1) := by
    refine Finset.prod_congr rfl fun k _ => ?_
    have hli : (suNDomPartDynkinEquiv hN m).val ⟨k.1, by omega⟩ -
        (suNDomPartDynkinEquiv hN m).val ⟨k.1 + 1, by omega⟩ = m k :=
      congrFun ((suNDomPartDynkinEquiv hN).left_inv m) k
    rw [hli]; push_cast; rfl
  rw [heq] at hlb
  have hprod_ge1 : (1 : ℝ) ≤ ∏ k : Fin (N - 1), ((m k : ℝ) + 1) :=
    Finset.one_le_prod fun k _ => by linarith [Nat.cast_nonneg (α := ℝ) (m k)]
  have hpow : (∏ k : Fin (N - 1), ((m k : ℝ) + 1)) ^ 2 ≤
      (suNWeylDimReal N (suNDomPartDynkinEquiv hN m).val) ^ (2 * g - 2) :=
    (pow_le_pow_right₀ hprod_ge1 (by omega : 2 ≤ 2 * g - 2)).trans
      (pow_le_pow_left₀ (by linarith) hlb _)
  have hrhs : (∏ k : Fin (N - 1), 1 / ((m k : ℝ) + 1) ^ 2) =
      1 / (∏ k : Fin (N - 1), ((m k : ℝ) + 1)) ^ 2 := by
    rw [Finset.prod_div_distrib, Finset.prod_const_one, ← Finset.prod_pow]
  rw [hrhs]
  exact one_div_le_one_div_of_le (pow_pos (by linarith) 2) hpow

/-- Equivalent real-power (`rpow`) form of all-`N` (`N ≥ 2`), all-genus (`g ≥ 2`) Witten zeta
summability: `Summable (fun lam => (suNWeylDimReal N lam.val) ^ (-(2 * (g : ℝ) - 2)))`. -/
theorem summable_wittenZetaSUN_rpow {N g : ℕ} (hN : 2 ≤ N) (hg : 2 ≤ g) :
    Summable (fun lam : SUNDomPart N => (suNWeylDimReal N lam.val) ^ (-(2 * (g : ℝ) - 2))) :=
  (summable_wittenZetaSUN hN hg).congr fun lam => by
    have hd : 0 < suNWeylDimReal N lam.val := suNWeylDimReal_pos lam.antitone
    rw [show -(2 * (g : ℝ) - 2) = -(((2 * g - 2 : ℕ) : ℝ)) by
        rw [Nat.cast_sub (by omega)]; push_cast; ring,
      Real.rpow_neg hd.le, Real.rpow_natCast, one_div]

/-- Strict positivity `0 < wittenZetaSUN N g` (in fact `1 ≤ wittenZetaSUN N g`) for `N ≥ 2, g ≥ 2`. -/
theorem wittenZetaSUN_pos {N g : ℕ} (hN : 2 ≤ N) (hg : 2 ≤ g) : 0 < wittenZetaSUN N g := by
  have h1 : (1 : ℝ) ≤ wittenZetaSUN N g := by
    rw [show (1 : ℝ) = 1 / (suNWeylDimReal N (0 : SUNDomPart N).val) ^ (2 * g - 2) by
      simp [suNWeylDimReal_zero]]
    exact (summable_wittenZetaSUN hN hg).le_tsum (0 : SUNDomPart N) fun lam _ =>
      one_div_nonneg.mpr (pow_nonneg (suNWeylDimReal_pos lam.antitone).le _)
  linarith

theorem wittenZetaSUN_two_eq (g : ℕ) : wittenZetaSUN 2 g = wittenModuliVolume g := by
  unfold wittenZetaSUN wittenModuliVolume
  rw [← su2DomPartEquiv.tsum_eq]
  exact tsum_congr fun n => by simp [suNWeylDimReal_two]

theorem wittenZetaSUN_three_eq (g : ℕ) : wittenZetaSUN 3 g = wittenZetaSU3 g := rfl

/-- **All-`N` (`N ≥ 2`), All-Genus (`g ≥ 2`) Zero-Area Witten Zeta Limit:**
`suNMigdalWittenZ N g A → wittenZetaSUN N g` as `A → 0⁺`. -/
theorem tendsto_suN_migdalWittenZ_zero_area {N g : ℕ} (hN : 2 ≤ N) (hg : 2 ≤ g) :
    Tendsto (fun A : ℝ => suNMigdalWittenZ N g A)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (wittenZetaSUN N g)) := by
  have hzpow (lam : SUNDomPart N) :
      (suNWeylDimReal N lam.val) ^ (2 - 2 * (g : ℤ)) = 1 / (suNWeylDimReal N lam.val) ^ (2 * g - 2) := by
    rw [show (2 - 2 * (g : ℤ)) = -((2 * g - 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, one_div]
  refine tendsto_tsum_of_dominated_convergence (summable_wittenZetaSUN hN hg) (fun lam => ?_) ?_
  · have hcont : Continuous (fun A : ℝ => suNMigdalWittenTerm N g A lam.val) := by
      unfold suNMigdalWittenTerm; fun_prop
    rw [← show suNMigdalWittenTerm N g 0 lam.val = 1 / (suNWeylDimReal N lam.val) ^ (2 * g - 2) by
      simp [suNMigdalWittenTerm, hzpow lam]]
    exact hcont.continuousWithinAt
  · filter_upwards [self_mem_nhdsWithin] with A (hA : 0 < A) lam
    have hd_pos : 0 < suNWeylDimReal N lam.val := suNWeylDimReal_pos lam.antitone
    simp only [suNMigdalWittenTerm, hzpow lam, Real.norm_eq_abs, abs_mul,
      abs_of_pos (one_div_pos.mpr (pow_pos hd_pos _)), abs_of_pos (Real.exp_pos _)]
    exact mul_le_of_le_one_right (one_div_nonneg.mpr (pow_nonneg hd_pos.le _))
      (Real.exp_le_one_iff.mpr (by nlinarith [suNCasimir_nonneg hN lam]))

/-! ### 3. All-`N` (`N ≥ 2`), Genus-`g` (`g ≥ 2`) Wilson-to-Continuum Partition Function Limit -/

/-- Normalized genus-`g`, `P`-plaquette 2D `SU(N)` Wilson character-expansion partition function:
`Z_{g, P}^{norm}(N, β) = ∑' lam : SUNDomPart N, d_lam^{2 - 2g} * (c_lam(N, β)) ^ P`. -/
def suNWilsonPartitionNorm (N : ℕ) (hN : 2 ≤ N) (g P : ℕ) (β : ℝ) : ℝ :=
  ∑' lam : SUNDomPart N, (suNWeylDimReal N lam.val) ^ (2 - 2 * (g : ℤ)) *
    (suNPlaqCharRatioReal N hN lam β) ^ P

/-- Unconditional summability of `suNWilsonPartitionNorm` for every `N ≥ 2`, `g ≥ 2`, `P`, `β`. -/
theorem summable_suNWilsonPartitionNorm {N g : ℕ} (hN : 2 ≤ N) (hg : 2 ≤ g) (P : ℕ) (β : ℝ) :
    Summable (fun lam : SUNDomPart N =>
      (suNWeylDimReal N lam.val) ^ (2 - 2 * (g : ℤ)) * (suNPlaqCharRatioReal N hN lam β) ^ P) := by
  refine Summable.of_norm_bounded (summable_wittenZetaSUN hN hg) fun lam => ?_
  have hd_pos : 0 < suNWeylDimReal N lam.val := suNWeylDimReal_pos lam.antitone
  have hzpow : (suNWeylDimReal N lam.val) ^ (2 - 2 * (g : ℤ)) =
      1 / (suNWeylDimReal N lam.val) ^ (2 * g - 2) := by
    rw [show (2 - 2 * (g : ℤ)) = -((2 * g - 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, one_div]
  rw [hzpow, Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr (pow_pos hd_pos _)), abs_pow]
  exact mul_le_of_le_one_right (one_div_nonneg.mpr (pow_nonneg hd_pos.le _))
    (pow_le_one₀ (abs_nonneg _) (abs_suNPlaqCharRatioReal_le_one hN lam β))

/-- **Exact All-`N` (`N ≥ 2`), Genus-`g` (`g ≥ 2`) Wilson-Action Character-Series Continuum Limit:**
for every `N ≥ 2`, every genus `g ≥ 2`, and every continuum area `A > 0`, the normalized character
series satisfies `suNWilsonPartitionNorm N hN g P (N * P / A) → suNMigdalWittenZ N g A` as `P → ∞`. -/
theorem tendsto_suN_wilsonPartition_continuum {N g : ℕ} (hN : 2 ≤ N) (hg : 2 ≤ g)
    {A : ℝ} (hA : 0 < A) :
    Tendsto (fun P : ℕ => suNWilsonPartitionNorm N hN g P ((N : ℝ) * (P : ℝ) / A))
      atTop (nhds (suNMigdalWittenZ N g A)) := by
  have hzpow (lam : SUNDomPart N) :
      (suNWeylDimReal N lam.val) ^ (2 - 2 * (g : ℤ)) = 1 / (suNWeylDimReal N lam.val) ^ (2 * g - 2) := by
    rw [show (2 - 2 * (g : ℤ)) = -((2 * g - 2 : ℕ) : ℤ) by omega, zpow_neg, zpow_natCast, one_div]
  refine tendsto_tsum_of_dominated_convergence (summable_wittenZetaSUN hN hg) (fun lam => ?_) ?_
  · exact (tendsto_suN_plaqCharRatio_pow_exp hN lam hA).const_mul _
  · refine Eventually.of_forall fun P lam => ?_
    have hd_pos : 0 < suNWeylDimReal N lam.val := suNWeylDimReal_pos lam.antitone
    rw [hzpow lam, Real.norm_eq_abs, abs_mul, abs_of_pos (one_div_pos.mpr (pow_pos hd_pos _)), abs_pow]
    exact mul_le_of_le_one_right (one_div_nonneg.mpr (pow_nonneg hd_pos.le _))
      (pow_le_one₀ (abs_nonneg _) (abs_suNPlaqCharRatioReal_le_one hN lam _))

/-- Concrete `SU(2)` and `SU(3)` non-vacuity checks: adjoint string tensions (`2`, `3`),
dynamical adjoint Casimir scaling ratios (`8/3`, `9/4`), `wittenZetaSUN 2 2 = π² / 6`, and
`wittenZetaSUN 3 g = wittenZetaSU3 g`. -/
theorem su2_su3_higher_rep_and_genus_benchmarks (g : ℕ) :
    Tendsto (fun a : ℝ => suNStringTensionRep 2 (by decide) (adjDomPart (by decide)) (2 / a ^ 2) / a ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (2 : ℝ)) ∧
    Tendsto (fun a : ℝ => suNStringTensionRep 3 (by decide) (adjDomPart (by decide)) (3 / a ^ 2) / a ^ 2)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (3 : ℝ)) ∧
    Tendsto (fun a : ℝ =>
        suNStringTensionRep 2 (by decide) (adjDomPart (by decide)) (2 / a ^ 2) /
          suNStringTension 2 (2 / a ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (8 / 3 : ℝ)) ∧
    Tendsto (fun a : ℝ =>
        suNStringTensionRep 3 (by decide) (adjDomPart (by decide)) (3 / a ^ 2) /
          suNStringTension 3 (3 / a ^ 2))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds (9 / 4 : ℝ)) ∧
    wittenZetaSUN 2 2 = Real.pi ^ 2 / 6 ∧
    wittenZetaSUN 3 g = wittenZetaSU3 g := by
  have h2a := tendsto_suN_stringTensionRep_continuum (N := 2) (by decide) (adjDomPart (by decide))
  have h3a := tendsto_suN_stringTensionRep_continuum (N := 3) (by decide) (adjDomPart (by decide))
  have h2c := tendsto_suN_casimirScaling_adj (N := 2) (by decide)
  have h3c := tendsto_suN_casimirScaling_adj (N := 3) (by decide)
  rw [show (adjDomPart (by decide : 2 ≤ 2)).val = adjPart 2 from rfl, suNCasimir_adj (by decide)] at h2a
  rw [show (adjDomPart (by decide : 2 ≤ 3)).val = adjPart 3 from rfl, suNCasimir_adj (by decide)] at h3a
  norm_num at h2a h3a h2c h3c
  exact ⟨h2a, h3a, h2c, h3c, by rw [wittenZetaSUN_two_eq, wittenModuliVolume_two], rfl⟩

/-- **Master Theorem for All-`N` (`N ≥ 2`) Higher-Representation and Higher-Genus (`g ≥ 2`)
2D `SU(N)` Continuum Limits:**
packages the exact `β → ∞` plaquette character ratio asymptotic, higher-representation string
tension limit, dynamical Casimir scaling, exact higher-representation refined rectangular
Wilson-loop continuum limit, all-`N` Witten zeta convergence and zero-area limit, and the exact
all-`N`, genus-`g` (`g ≥ 2`) continuum limit of the Wilson-action character series
`suNWilsonPartitionNorm`. -/
theorem yang_mills_2d_suN_higher_rep_and_genus_master {N : ℕ} (hN : 2 ≤ N) :
    (∀ lam : SUNDomPart N,
      Tendsto (fun β : ℝ => (β / (N : ℝ)) * (1 - suNPlaqCharRatioReal N hN lam β))
        atTop (nhds (suNCasimir N lam.val))) ∧
    (∀ lam : SUNDomPart N,
      Tendsto (fun a : ℝ => suNStringTensionRep N hN lam ((N : ℝ) / a ^ 2) / a ^ 2)
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (suNCasimir N lam.val))) ∧
    (∀ lam : SUNDomPart N,
      Tendsto (fun a : ℝ =>
          suNStringTensionRep N hN lam ((N : ℝ) / a ^ 2) / suNStringTension N ((N : ℝ) / a ^ 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (suNCasimir N lam.val / suNCasimir N (fundPart N)))) ∧
    (∀ {Lx Ly x₀ y₀ R₀ T₀ : ℕ} (hx : x₀ + R₀ ≤ Lx) (hy : y₀ + T₀ ≤ Ly) (lam : SUNDomPart N)
        {a₀ : ℝ} (ha₀ : 0 < a₀),
      Tendsto
        (fun k : ℕ => rectWilsonLoopRepExpectation hN (k * Lx) (k * Ly) (k * x₀) (k * y₀) (k * R₀) (k * T₀)
          (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left k hx)
          (by rw [← Nat.mul_add]; exact Nat.mul_le_mul_left k hy) lam ((N : ℝ) * (k : ℝ) ^ 2 / a₀ ^ 2))
        atTop (nhds ((Real.exp (-suNCasimir N lam.val * ((R₀ : ℝ) * (T₀ : ℝ) * a₀ ^ 2)) : ℝ) : ℂ))) ∧
    (∀ {g : ℕ}, 2 ≤ g →
      Summable (fun lam : SUNDomPart N => (suNWeylDimReal N lam.val) ^ (-(2 * (g : ℝ) - 2))) ∧
      0 < wittenZetaSUN N g ∧
      Tendsto (fun A : ℝ => suNMigdalWittenZ N g A) (nhdsWithin 0 (Set.Ioi 0)) (nhds (wittenZetaSUN N g))) ∧
    (∀ {g : ℕ} (_ : 2 ≤ g) {A : ℝ}, 0 < A →
      Tendsto (fun P : ℕ => suNWilsonPartitionNorm N hN g P ((N : ℝ) * (P : ℝ) / A))
        atTop (nhds (suNMigdalWittenZ N g A))) :=
  ⟨fun lam => tendsto_suN_plaqCharRatio_asymp hN lam,
   fun lam => tendsto_suN_stringTensionRep_continuum hN lam,
   fun lam => tendsto_suN_casimirScaling_continuum hN lam,
   fun {_ _ _ _ _ _} hx hy lam {_} ha₀ => tendsto_suN_rectWilsonLoopRep_continuum hN hx hy lam ha₀,
   fun {_} hg => ⟨summable_wittenZetaSUN_rpow hN hg, wittenZetaSUN_pos hN hg,
     tendsto_suN_migdalWittenZ_zero_area hN hg⟩,
   fun {_} hg {_} hA => tendsto_suN_wilsonPartition_continuum hN hg hA⟩

end
end SymmetryPhysics.YangMills2D.SUN
