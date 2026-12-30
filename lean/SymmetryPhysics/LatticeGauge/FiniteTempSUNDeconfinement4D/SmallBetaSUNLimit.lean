/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.SmallBetaSUNMetricBound
import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.SmallBetaSUNConfinement
import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.SmallBetaSUNPeriodic
import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.SmallBetaTorusEmbed

/-!
# Local Cluster-Expansion Truncation Bounds at Small `β`

Provides the graph-abstract local truncation machinery on the small-`β` `SU(N)` polymer cluster
expansion (`max β_t β_s ≤ sunBetaConf`), used downstream by `SmallBetaSUNThermo.lean`,
`SmallBetaSUNShift.lean`, and `SmallBetaSUNPerLimit.lean`:
1. `sunInnerTrunc`, `sunInnerErr`, `tendsto_sunInnerErr_zero`: finite-radius local cluster
   truncation and explicit exponentially decaying error bound.
2. `sunExpect_sub_innerTrunc_le`: distance from any finite-volume active-link expectation to its
   radius-`R_mid` local truncation.
3. `sunInnerTrunc_eq_of_local_iso`: equality of local truncations across two volumes sharing an
   isomorphic inner ball of plaquettes and matching link integrals.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUND4Coupled
open SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
open MeasureTheory Filter
open scoped BigOperators Real Classical

noncomputable section

/-! ### 1. Inner-Ball Truncated Sum, Error Decay, and Local Isomorphism -/

/-- Inner-ball truncated cluster sum using only plaquettes with `baseDist p ≤ R_mid` and
boundary clusters with `C₀.card ≤ R_cut`. -/
def sunInnerTrunc {Plaq : Type*} [DecidableEq Plaq]
    (nbrs : Plaq → Finset Plaq) (P PF : Finset Plaq) (baseDist : Plaq → ℕ)
    (R_cut R_mid : ℕ) (I z : Finset Plaq → ℂ) : ℂ :=
  let P_in := P.filter fun p => baseDist p ≤ R_mid
  let Λ_in := sunPolymers nbrs P_in
  ∑ C₀ ∈ (sunBdryClusters nbrs P_in PF).filter (fun C₀ => C₀.card ≤ R_cut),
    I C₀ * (polymerZ (sunIncompat nbrs) z (Λ_in \ sunExclPolys nbrs P_in PF C₀) /
      polymerZ (sunIncompat nbrs) z Λ_in)

/-- Explicit error bound between the full cluster expectation and `sunInnerTrunc`. -/
def sunInnerErr (k R_cut D : ℕ) : ℝ :=
  (2 : ℝ) ^ (2 * k + 1) * (1 / 2 : ℝ) ^ (R_cut + 1) +
  (2 : ℝ) ^ (2 * k + 1) *
    ((2 : ℝ) ^ (k + R_cut) * (Real.exp (((k : ℝ) + (R_cut : ℝ)) / 2 * Real.exp (-(D : ℝ))) - 1) +
     ((k : ℝ) + (R_cut : ℝ)) * Real.exp (((k : ℝ) + (R_cut : ℝ)) / 2) *
       Real.exp (-(1 / 2 : ℝ) * (D : ℝ)))

private lemma tendsto_nat_mul_exp_neg {c : ℝ} (hc : 0 < c) :
    Tendsto (fun R : ℕ => (R : ℝ) * Real.exp (-c * (R : ℝ))) atTop (nhds 0) := by
  have hbase : Real.exp (-(c / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hpow : Tendsto (fun R : ℕ => (2 / c) * (Real.exp (-(c / 2))) ^ R) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le hbase).const_mul (2 / c)
  refine squeeze_zero (fun R => by positivity) (fun R => ?_) hpow
  rw [← Real.exp_nat_mul]
  have h1 : (c / 2) * (R : ℝ) ≤ Real.exp ((c / 2) * (R : ℝ)) := by
    linarith [Real.add_one_le_exp ((c / 2) * (R : ℝ))]
  have h2 : (R : ℝ) ≤ (2 / c) * Real.exp ((c / 2) * (R : ℝ)) := by
    have := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 / c)
    have hEq : (2 / c) * ((c / 2) * (R : ℝ)) = (R : ℝ) := by field_simp [hc.ne']
    linarith
  calc (R : ℝ) * Real.exp (-c * (R : ℝ))
      ≤ ((2 / c) * Real.exp ((c / 2) * (R : ℝ))) * Real.exp (-c * (R : ℝ)) :=
        mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    _ = (2 / c) * Real.exp ((R : ℝ) * -(c / 2)) := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring

private lemma tendsto_add_mul_exp_neg (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Tendsto (fun R : ℕ => ((k : ℝ) + (R : ℝ)) * Real.exp (-c * (R : ℝ))) atTop (nhds 0) := by
  have h1 : Tendsto (fun R : ℕ => (k : ℝ) * Real.exp (-c * (R : ℝ))) atTop (nhds 0) := by
    have h0 : Tendsto (fun R : ℕ => (Real.exp (-c)) ^ R) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith))
    have hEq : (fun R : ℕ => (k : ℝ) * Real.exp (-c * (R : ℝ))) = fun R => (k : ℝ) * (Real.exp (-c)) ^ R :=
      funext fun R => by rw [← Real.exp_nat_mul]; congr 2; ring
    rw [hEq]; simpa using h0.const_mul (k : ℝ)
  simpa [add_mul] using h1.add (tendsto_nat_mul_exp_neg hc)

lemma tendsto_sunInnerErr_zero (k : ℕ) :
    Tendsto (fun R : ℕ => sunInnerErr k R (5 * R + 2)) atTop (nhds 0) := by
  have hT1 : Tendsto (fun R : ℕ => (2 : ℝ) ^ (2 * k + 1) * (1 / 2 : ℝ) ^ (R + 1)) atTop (nhds 0) := by
    have hpow : Tendsto (fun R : ℕ => (1 / 2 : ℝ) ^ (R + 1)) atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)
    simpa using hpow.const_mul ((2 : ℝ) ^ (2 * k + 1))
  have hT3 : Tendsto (fun R : ℕ =>
      ((k : ℝ) + (R : ℝ)) * Real.exp (((k : ℝ) + (R : ℝ)) / 2) *
        Real.exp (-(1 / 2 : ℝ) * ((5 * R + 2 : ℕ) : ℝ))) atTop (nhds 0) := by
    have hEq : (fun R : ℕ => ((k : ℝ) + (R : ℝ)) * Real.exp (((k : ℝ) + (R : ℝ)) / 2) *
        Real.exp (-(1 / 2 : ℝ) * ((5 * R + 2 : ℕ) : ℝ))) =
        fun R : ℕ => Real.exp ((k : ℝ) / 2 - 1) * (((k : ℝ) + (R : ℝ)) * Real.exp (-2 * (R : ℝ))) := funext fun R => by
      push_cast; rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]; congr 2; ring
    rw [hEq]; simpa using (tendsto_add_mul_exp_neg k (by norm_num : (0 : ℝ) < 2)).const_mul _
  have hT2 : Tendsto (fun R : ℕ =>
      (2 : ℝ) ^ (k + R) * (Real.exp (((k : ℝ) + (R : ℝ)) / 2 * Real.exp (-((5 * R + 2 : ℕ) : ℝ))) - 1))
      atTop (nhds 0) := by
    let u : ℕ → ℝ := fun R => ((k : ℝ) + (R : ℝ)) / 2 * Real.exp (-((5 * R + 2 : ℕ) : ℝ))
    have hu0 : Tendsto u atTop (nhds 0) := by
      have hEq : u = fun R : ℕ => (Real.exp (-2) / 2) * (((k : ℝ) + (R : ℝ)) * Real.exp (-5 * (R : ℝ))) := funext fun R => by
        dsimp only [u]; push_cast
        rw [show -((5 : ℝ) * (R : ℝ) + 2) = -2 + -5 * (R : ℝ) by ring, Real.exp_add]; ring
      rw [hEq]; simpa using (tendsto_add_mul_exp_neg k (by norm_num : (0 : ℝ) < 5)).const_mul _
    have hEv : ∀ᶠ R in atTop, u R ≤ 1 / 2 :=
      ((tendsto_order.mp hu0).2 (1 / 2) (by norm_num)).mono fun _ h => h.le
    have hDom : Tendsto (fun R : ℕ => (2 : ℝ) ^ k * (((k : ℝ) + (R : ℝ)) * Real.exp (-4 * (R : ℝ)))) atTop (nhds 0) := by
      simpa using (tendsto_add_mul_exp_neg k (by norm_num : (0 : ℝ) < 4)).const_mul ((2 : ℝ) ^ k)
    refine squeeze_zero' (Eventually.of_forall fun R => by
        refine mul_nonneg (by positivity) ?_
        have huNN : 0 ≤ u R := by dsimp only [u]; positivity
        linarith [Real.add_one_le_exp (u R)])
      (hEv.mono fun R hR => ?_) hDom
    have hExpLe : Real.exp (u R) - 1 ≤ 2 * u R := by
      have h1 : 1 - u R ≤ Real.exp (-u R) := by linarith [Real.add_one_le_exp (-u R)]
      rw [Real.exp_neg] at h1
      have hpos : 0 < 1 - u R := by linarith
      have h2 : Real.exp (u R) ≤ (1 - u R)⁻¹ := by
        rw [← inv_inv (Real.exp (u R))]
        exact inv_anti₀ hpos h1
      have h3 : (1 - u R)⁻¹ - 1 ≤ 2 * u R := by
        have hEq : (1 - u R)⁻¹ - 1 = u R / (1 - u R) := by field_simp [hpos.ne']; ring
        rw [hEq, div_le_iff₀ hpos]
        have huNN : 0 ≤ u R := by dsimp only [u]; positivity
        nlinarith
      linarith
    have h2e : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have h2R : (2 : ℝ) ^ R ≤ Real.exp (R : ℝ) := by
      rw [show (R : ℝ) = (R : ℝ) * 1 by ring, Real.exp_nat_mul]
      exact pow_le_pow_left₀ (by norm_num) h2e R
    have he2 : Real.exp (-2 : ℝ) ≤ 1 := Real.exp_le_one_iff.mpr (by norm_num)
    calc (2 : ℝ) ^ (k + R) * (Real.exp (u R) - 1)
        ≤ (2 : ℝ) ^ (k + R) * (2 * u R) := mul_le_mul_of_nonneg_left hExpLe (by positivity)
      _ = (2 : ℝ) ^ k * (((k : ℝ) + (R : ℝ)) * ((2 : ℝ) ^ R * Real.exp (-((5 * R + 2 : ℕ) : ℝ)))) := by
          dsimp only [u]; rw [pow_add]; ring
      _ ≤ (2 : ℝ) ^ k * (((k : ℝ) + (R : ℝ)) * (Real.exp (R : ℝ) * Real.exp (-((5 * R + 2 : ℕ) : ℝ)))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right h2R (Real.exp_pos _).le) (by positivity)) (by positivity)
      _ ≤ (2 : ℝ) ^ k * (((k : ℝ) + (R : ℝ)) * Real.exp (-4 * (R : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
          rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_; push_cast; linarith
  unfold sunInnerErr
  simpa using hT1.add ((hT2.add hT3).const_mul ((2 : ℝ) ^ (2 * k + 1)))

private lemma geom_tail_le_two_mul {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1 / 2) (a b : ℕ) :
    ∑ m ∈ Finset.Icc a b, q ^ m ≤ 2 * q ^ a := by
  by_cases hab : b < a
  · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity
  · push Not at hab
    have hshift : ∑ m ∈ Finset.Icc a b, q ^ m = q ^ a * ∑ k ∈ Finset.range (b - a + 1), q ^ k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun m _ => m - a)
        (fun m hm => Finset.mem_range.mpr (by rcases Finset.mem_Icc.mp hm with ⟨h1, h2⟩; omega))
        (fun m₁ hm₁ m₂ hm₂ h => by rcases Finset.mem_Icc.mp hm₁ with ⟨_, _⟩; rcases Finset.mem_Icc.mp hm₂ with ⟨_, _⟩; omega)
        (fun k hk => ⟨a + k, Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hk; omega⟩, by omega⟩)
        (fun m hm => by rw [← pow_add, Nat.add_sub_of_le (Finset.mem_Icc.mp hm).1])
    rw [hshift, mul_comm (2 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq0 a)
    have hgeom : (1 - q) * ∑ k ∈ Finset.range (b - a + 1), q ^ k = 1 - q ^ (b - a + 1) := by
      have := geom_sum_mul_neg q (b - a + 1); linarith
    have hpos : (1 / 2 : ℝ) ≤ 1 - q := by linarith
    have hqpow : 0 ≤ q ^ (b - a + 1) := pow_nonneg hq0 _
    nlinarith

/-- **Polymorphic Inner-Ball Truncation Estimate:** for any finite lattice domain `(E, P, PF)`
with `0 ≤ β_p ≤ β ≤ sunBetaConf`, `‖F‖ ≤ 1`, and `R_src + R_cut + 1 ≤ R_mid`, the exact cluster
expectation differs from `sunInnerTrunc` by at most `sunInnerErr PF.card R_cut (R_mid - (R_src + R_cut))`. -/
theorem sunExpect_sub_innerTrunc_le {Link Plaq : Type*} [DecidableEq Link] [DecidableEq Plaq] {N : ℕ}
    (E : Finset Link) (P PF : Finset Plaq) (_hPFsub : PF ⊆ P)
    (plaqLinks : Plaq → Finset Link) (nbrs : Plaq → Finset Plaq)
    (hSymm : ∀ p q, q ∈ nbrs p ↔ p ∈ nbrs q) (hDeg : ∀ p, (nbrs p).card ≤ 24)
    (hAdj : ∀ p q, q ≠ p → (∃ e, e ∈ plaqLinks p ∧ e ∈ plaqLinks q) → q ∈ nbrs p)
    (baseDist : Plaq → ℕ) (hAdjDist : ∀ p q, q ∈ nbrs p → baseDist q ≤ baseDist p + 1)
    {R_src R_cut R_mid : ℕ} (hPFdist : ∀ p ∈ PF, baseDist p ≤ R_src) (hRad : R_src + R_cut + 1 ≤ R_mid)
    (plaqHol : (Link → CompactSU N) → Plaq → CompactSU N)
    (hPlaqDep : ∀ p U V, (∀ e ∈ plaqLinks p, U e = V e) → plaqHol U p = plaqHol V p)
    (ext : ({ e : Link // e ∈ E } → CompactSU N) → (Link → CompactSU N))
    (hExtDep : ∀ U V e, (he : e ∈ E) → U ⟨e, he⟩ = V ⟨e, he⟩ → ext U e = ext V e)
    (hExtConst : ∀ U V e, e ∉ E → ext U e = ext V e)
    (hExtCont : ∀ e, Continuous (fun U : { l : Link // l ∈ E } → CompactSU N => ext U e))
    (hHolCont : ∀ p, Continuous (fun U : { l : Link // l ∈ E } → CompactSU N => plaqHol (ext U) p))
    (betaOf : Plaq → ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ sunBetaConf)
    (hBeta : ∀ p ∈ P, 0 ≤ betaOf p ∧ betaOf p ≤ β)
    (F : (Link → CompactSU N) → ℂ) (LF : Finset Link)
    (hFCont : Continuous (fun U : { l : Link // l ∈ E } → CompactSU N => F (ext U)))
    (hFNorm : ∀ U, ‖F (ext U)‖ ≤ 1)
    (hFDep : ∀ U V, (∀ e ∈ LF, U e = V e) → F U = F V)
    (hPFcov : ∀ p ∈ P, ∀ e ∈ plaqLinks p, e ∈ LF → p ∈ PF) :
    let pert : Plaq → ({ e : Link // e ∈ E } → CompactSU N) → ℝ :=
      fun p U => plaqPerturb N (betaOf p) (plaqHol (ext U) p)
    let I : Finset Plaq → ℂ := fun C₀ => ∫ U, F (ext U) * (∏ p ∈ C₀, (pert p U : ℂ)) ∂(μActiveLinks N E)
    let z : Finset Plaq → ℂ := fun γ => ((∫ U, (∏ p ∈ γ, pert p U) ∂(μActiveLinks N E) : ℝ) : ℂ)
    ‖(∫ U, ((∏ p ∈ P, linkWeight N (betaOf p) (plaqHol (ext U) p) : ℝ) : ℂ) * F (ext U)
        ∂(μActiveLinks N E)) /
      ((∫ U, (∏ p ∈ P, linkWeight N (betaOf p) (plaqHol (ext U) p)) ∂(μActiveLinks N E) : ℝ) : ℂ) -
      sunInnerTrunc nbrs P PF baseDist R_cut R_mid I z‖ ≤
      sunInnerErr PF.card R_cut (R_mid - (R_src + R_cut)) := by
  intro pert I z
  obtain ⟨hzBound, hExp⟩ := sunExpect_polymer_expansion_and_decay E P PF plaqLinks nbrs hSymm hDeg hAdj
    plaqHol hPlaqDep ext hExtDep hExtConst hExtCont hHolCont betaOf hβ0 hβ1 hBeta F LF hFCont hFDep hPFcov
  rw [hExp]
  let P_in := P.filter fun p => baseDist p ≤ R_mid
  let Λ := sunPolymers nbrs P
  let Λ_in := sunPolymers nbrs P_in
  have hHeadEq : (sunBdryClusters nbrs P PF).filter (fun C₀ => C₀.card ≤ R_cut) =
      (sunBdryClusters nbrs P_in PF).filter (fun C₀ => C₀.card ≤ R_cut) := by
    ext C₀; simp only [Finset.mem_filter, sunBdryClusters, Finset.mem_powerset]
    constructor
    · rintro ⟨⟨hSub, hReach⟩, hCard⟩
      refine ⟨⟨fun p hp => Finset.mem_filter.mpr ⟨hSub hp, ?_⟩, hReach⟩, hCard⟩
      have := sunBdryCluster_dist_le hAdjDist (Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hSub, hReach⟩)
        hPFdist p hp
      omega
    · rintro ⟨⟨hSub, hReach⟩, hCard⟩
      exact ⟨⟨hSub.trans (Finset.filter_subset _ _), hReach⟩, hCard⟩
  set ε : ℝ := Real.exp (2 * β) - 1
  have hε0 : 0 ≤ ε := by
    have : (1 : ℝ) ≤ Real.exp (2 * β) := by simpa using Real.exp_le_exp.mpr (by linarith : (0 : ℝ) ≤ 2 * β)
    linarith
  have hIBound : ∀ C₀ ∈ sunBdryClusters nbrs P PF, ‖I C₀‖ ≤ ε ^ C₀.card := fun C₀ hC₀ => by
    have hSubP : C₀ ⊆ P := Finset.mem_powerset.mp (Finset.mem_filter.mp hC₀).1
    have hint : Integrable (fun U => F (ext U) * ∏ p ∈ C₀, (pert p U : ℂ)) (μActiveLinks N E) :=
      integrable_pi_suN (hFCont.mul (continuous_finsetProd C₀ fun p _ =>
        Complex.continuous_ofReal.comp ((continuous_plaqPerturb N (betaOf p)).comp (hHolCont p))))
    calc ‖I C₀‖ ≤ ∫ U, ‖F (ext U) * (∏ p ∈ C₀, (pert p U : ℂ))‖ ∂(μActiveLinks N E) :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ _U, ε ^ C₀.card ∂(μActiveLinks N E) :=
          integral_mono hint.norm (integrable_const _) fun U => by
            rw [norm_mul, norm_prod]
            refine (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ => norm_nonneg _) (hFNorm U)).trans ?_
            rw [← Finset.prod_const]
            exact Finset.prod_le_prod (fun _ _ => norm_nonneg _) fun p hp => by
              rw [Complex.norm_real, Real.norm_eq_abs]
              have hb := hBeta p (hSubP hp)
              have hex := Real.exp_le_exp.mpr (by linarith : 2 * betaOf p ≤ 2 * β)
              exact (abs_plaqPerturb_le N hb.1 _).trans (by dsimp only [ε]; linarith)
      _ = ε ^ C₀.card := by simp
  let Head := (sunBdryClusters nbrs P PF).filter fun C₀ => C₀.card ≤ R_cut
  let Tail := (sunBdryClusters nbrs P PF).filter fun C₀ => ¬ (C₀.card ≤ R_cut)
  have hSplitSum :
      (∑ C₀ ∈ sunBdryClusters nbrs P PF,
          I C₀ * (polymerZ (sunIncompat nbrs) z (Λ \ sunExclPolys nbrs P PF C₀) / polymerZ (sunIncompat nbrs) z Λ)) -
        sunInnerTrunc nbrs P PF baseDist R_cut R_mid I z =
      (∑ C₀ ∈ Tail, I C₀ * (polymerZ (sunIncompat nbrs) z (Λ \ sunExclPolys nbrs P PF C₀) / polymerZ (sunIncompat nbrs) z Λ)) +
      (∑ C₀ ∈ Head, I C₀ *
        (polymerZ (sunIncompat nbrs) z (Λ \ sunExclPolys nbrs P PF C₀) / polymerZ (sunIncompat nbrs) z Λ -
         polymerZ (sunIncompat nbrs) z (Λ_in \ sunExclPolys nbrs P_in PF C₀) / polymerZ (sunIncompat nbrs) z Λ_in)) := by
    unfold sunInnerTrunc; dsimp only
    rw [← hHeadEq, ← Finset.sum_filter_add_sum_filter_not (sunBdryClusters nbrs P PF) (fun C₀ => C₀.card ≤ R_cut)]
    simp only [Head, Tail, P_in, Λ, Λ_in, mul_sub, Finset.sum_sub_distrib]; ring
  rw [hSplitSum]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · -- Tail bound: `C₀.card ≥ R_cut + 1`
    have hPart : ∑ C₀ ∈ Tail, ‖I C₀ * (polymerZ (sunIncompat nbrs) z (Λ \ sunExclPolys nbrs P PF C₀) /
          polymerZ (sunIncompat nbrs) z Λ)‖ =
        ∑ m ∈ Finset.Icc (R_cut + 1) P.card, ∑ C₀ ∈ Tail.filter (fun C₀ => C₀.card = m),
          ‖I C₀ * (polymerZ (sunIncompat nbrs) z (Λ \ sunExclPolys nbrs P PF C₀) /
            polymerZ (sunIncompat nbrs) z Λ)‖ := by
      rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc (R_cut + 1) P.card)]
      intro C₀ hC₀; rcases Finset.mem_filter.mp hC₀ with ⟨hB, hGt⟩
      exact Finset.mem_Icc.mpr ⟨by omega, Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp hB).1)⟩
    refine (norm_sum_le _ _).trans ?_; rw [hPart]
    have hTerm : ∀ m ∈ Finset.Icc (R_cut + 1) P.card,
        ∑ C₀ ∈ Tail.filter (fun C₀ => C₀.card = m),
          ‖I C₀ * (polymerZ (sunIncompat nbrs) z (Λ \ sunExclPolys nbrs P PF C₀) /
            polymerZ (sunIncompat nbrs) z Λ)‖ ≤ (2 : ℝ) ^ (2 * PF.card) * (sunQConf β) ^ m := fun m _ => by
      have hSubFC : Tail.filter (fun C₀ => C₀.card = m) ⊆ frontierClusters nbrs P PF m := fun C₀ hC₀ => by
        rcases Finset.mem_filter.mp hC₀ with ⟨hT, hm⟩
        rcases Finset.mem_filter.mp (Finset.mem_filter.mp hT).1 with ⟨hSubP, hReach⟩
        exact mem_frontierClusters_iff.mpr ⟨Finset.mem_powerset.mp hSubP, hm, hReach⟩
      have hCard := (Finset.card_le_card hSubFC).trans (card_frontierClusters_le hDeg P m PF)
      calc ∑ C₀ ∈ Tail.filter (fun C₀ => C₀.card = m), _
          ≤ ∑ _C₀ ∈ Tail.filter (fun C₀ => C₀.card = m), ε ^ m * ((2 : ℝ) ^ PF.card * (2 : ℝ) ^ m) :=
            Finset.sum_le_sum fun C₀ hC₀ => by
              rcases Finset.mem_filter.mp hC₀ with ⟨hT, hm⟩
              rw [norm_mul, ← hm]
              exact mul_le_mul (hIBound C₀ (Finset.mem_filter.mp hT).1)
                (sunPolymerZ_excl_ratio_le hSymm hDeg P PF C₀ z hβ0 hβ1 hzBound) (norm_nonneg _) (pow_nonneg hε0 _)
        _ ≤ ((2 ^ PF.card * (2 ^ 24) ^ m : ℕ) : ℝ) * (ε ^ m * ((2 : ℝ) ^ PF.card * (2 : ℝ) ^ m)) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (by positivity)
        _ = (2 : ℝ) ^ (2 * PF.card) * (sunQConf β) ^ m := by
            unfold sunQConf; push_cast
            rw [show (2 : ℝ) ^ (2 * PF.card) = (2 : ℝ) ^ PF.card * (2 : ℝ) ^ PF.card by rw [two_mul, pow_add],
              mul_pow, show (2 ^ 25 : ℝ) ^ m = (2 ^ 24 : ℝ) ^ m * (2 : ℝ) ^ m by rw [← mul_pow]; norm_num]; ring
    have hqLeHalf : sunQConf β ≤ 1 / 2 := (sunQConf_le_of_le_sunBetaConf hβ1).trans (by norm_num)
    calc ∑ m ∈ Finset.Icc (R_cut + 1) P.card, _
        ≤ (2 : ℝ) ^ (2 * PF.card) * ∑ m ∈ Finset.Icc (R_cut + 1) P.card, (sunQConf β) ^ m := by
          rw [Finset.mul_sum]; exact Finset.sum_le_sum hTerm
      _ ≤ (2 : ℝ) ^ (2 * PF.card) * (2 * (sunQConf β) ^ (R_cut + 1)) :=
          mul_le_mul_of_nonneg_left (geom_tail_le_two_mul (sunQConf_nonneg hβ0) hqLeHalf _ _) (by positivity)
      _ ≤ (2 : ℝ) ^ (2 * PF.card) * (2 * (1 / 2 : ℝ) ^ (R_cut + 1)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (sunQConf_nonneg hβ0) hqLeHalf _) (by norm_num)) (by positivity)
      _ = (2 : ℝ) ^ (2 * PF.card + 1) * (1 / 2 : ℝ) ^ (R_cut + 1) := by rw [pow_succ]; ring
  · -- Head bound: uniform ratio difference via `sunPolymerRatio_inner_diff_le`
    set D := R_mid - (R_src + R_cut)
    set errHead : ℝ :=
      (2 : ℝ) ^ (PF.card + R_cut) * (Real.exp (((PF.card : ℝ) + (R_cut : ℝ)) / 2 * Real.exp (-(D : ℝ))) - 1) +
      ((PF.card : ℝ) + (R_cut : ℝ)) * Real.exp (((PF.card : ℝ) + (R_cut : ℝ)) / 2) *
        Real.exp (-(1 / 2 : ℝ) * (D : ℝ))
    have hDiffLe : ∀ C₀ ∈ Head,
        ‖polymerZ (sunIncompat nbrs) z (Λ \ sunExclPolys nbrs P PF C₀) / polymerZ (sunIncompat nbrs) z Λ -
         polymerZ (sunIncompat nbrs) z (Λ_in \ sunExclPolys nbrs P_in PF C₀) / polymerZ (sunIncompat nbrs) z Λ_in‖ ≤
        errHead := fun C₀ hC₀ => by
      rcases Finset.mem_filter.mp hC₀ with ⟨hB, hCard⟩
      have hC₀dist : ∀ p ∈ C₀, baseDist p ≤ R_src + R_cut := fun p hp => by
        have := sunBdryCluster_dist_le hAdjDist hB hPFdist p hp; omega
      have hM := sunPolymerRatio_inner_diff_le hSymm hDeg hAdjDist P PF C₀ z hβ0 hβ1 hzBound
        (R₁ := R_src + R_cut) (R_mid := R_mid)
        (fun p hp => (hPFdist p hp).trans (Nat.le_add_right _ _)) hC₀dist hRad
      refine hM.trans (add_le_add ?_ ?_)
      · have hCardR : (C₀.card : ℝ) ≤ (R_cut : ℝ) := by exact_mod_cast hCard
        refine mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
          (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)) 1)
          (by have : 0 ≤ ((PF.card : ℝ) + (C₀.card : ℝ)) / 2 * Real.exp (-(D : ℝ)) := by positivity
              linarith [Real.add_one_le_exp (((PF.card : ℝ) + (C₀.card : ℝ)) / 2 * Real.exp (-(D : ℝ)))])
          (by positivity)
      · have hCardR : (C₀.card : ℝ) ≤ (R_cut : ℝ) := by exact_mod_cast hCard
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity))
          (Real.exp_pos _).le
    have hHeadSumI : ∑ C₀ ∈ Head, ‖I C₀‖ ≤ (2 : ℝ) ^ (2 * PF.card + 1) := by
      have hPart : ∑ C₀ ∈ Head, ‖I C₀‖ =
          ∑ m ∈ Finset.Icc 0 P.card, ∑ C₀ ∈ Head.filter (fun C₀ => C₀.card = m), ‖I C₀‖ := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card) (t := Finset.Icc 0 P.card)]
        intro C₀ hC₀; exact Finset.mem_Icc.mpr ⟨Nat.zero_le _,
          Finset.card_le_card (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hC₀).1).1)⟩
      rw [hPart]
      have hEach : ∀ m ∈ Finset.Icc 0 P.card,
          ∑ C₀ ∈ Head.filter (fun C₀ => C₀.card = m), ‖I C₀‖ ≤ (2 : ℝ) ^ (2 * PF.card) * (sunQConf β) ^ m := fun m _ => by
        have hSubFC : Head.filter (fun C₀ => C₀.card = m) ⊆ frontierClusters nbrs P PF m := fun C₀ hC₀ => by
          rcases Finset.mem_filter.mp hC₀ with ⟨hH, hm⟩
          rcases Finset.mem_filter.mp (Finset.mem_filter.mp hH).1 with ⟨hSubP, hReach⟩
          exact mem_frontierClusters_iff.mpr ⟨Finset.mem_powerset.mp hSubP, hm, hReach⟩
        have hCard := (Finset.card_le_card hSubFC).trans (card_frontierClusters_le hDeg P m PF)
        calc ∑ C₀ ∈ Head.filter (fun C₀ => C₀.card = m), ‖I C₀‖
            ≤ ∑ _C₀ ∈ Head.filter (fun C₀ => C₀.card = m), ε ^ m :=
              Finset.sum_le_sum fun C₀ hC₀ => by
                rcases Finset.mem_filter.mp hC₀ with ⟨hH, hm⟩
                rw [← hm]; exact hIBound C₀ (Finset.mem_filter.mp hH).1
          _ ≤ ((2 ^ PF.card * (2 ^ 24) ^ m : ℕ) : ℝ) * ε ^ m := by
              simp only [Finset.sum_const, nsmul_eq_mul]
              exact mul_le_mul_of_nonneg_right (by exact_mod_cast hCard) (pow_nonneg hε0 _)
          _ ≤ (2 : ℝ) ^ (2 * PF.card) * (sunQConf β) ^ m := by
              unfold sunQConf
              have hCast24 : ((2 ^ PF.card * (2 ^ 24) ^ m : ℕ) : ℝ) = (2 : ℝ) ^ PF.card * (2 ^ 24 : ℝ) ^ m := by
                simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
              rw [hCast24]
              have h1 : (2 : ℝ) ^ PF.card ≤ (2 : ℝ) ^ (2 * PF.card) :=
                pow_le_pow_right₀ (by norm_num) (by omega)
              have h2 : ((2 ^ 24 : ℝ) * ε) ^ m ≤ ((2 ^ 25 : ℝ) * ε) ^ m :=
                pow_le_pow_left₀ (by positivity) (by nlinarith) m
              calc (2 : ℝ) ^ PF.card * (2 ^ 24 : ℝ) ^ m * ε ^ m
                  = (2 : ℝ) ^ PF.card * ((2 ^ 24 : ℝ) * ε) ^ m := by rw [mul_pow]; ring
                _ ≤ (2 : ℝ) ^ (2 * PF.card) * ((2 ^ 25 : ℝ) * ε) ^ m :=
                    mul_le_mul h1 h2 (by positivity) (by positivity)
      calc ∑ m ∈ Finset.Icc 0 P.card, ∑ C₀ ∈ Head.filter (fun C₀ => C₀.card = m), ‖I C₀‖
          ≤ (2 : ℝ) ^ (2 * PF.card) * ∑ m ∈ Finset.Icc 0 P.card, (sunQConf β) ^ m := by
            rw [Finset.mul_sum]; exact Finset.sum_le_sum hEach
        _ ≤ (2 : ℝ) ^ (2 * PF.card) * (2 * (sunQConf β) ^ 0) :=
            mul_le_mul_of_nonneg_left (geom_tail_le_two_mul (sunQConf_nonneg hβ0)
              ((sunQConf_le_of_le_sunBetaConf hβ1).trans (by norm_num)) 0 P.card) (by positivity)
        _ = (2 : ℝ) ^ (2 * PF.card + 1) := by rw [pow_zero, mul_one, pow_succ]
    have hErrNN : 0 ≤ errHead := by
      dsimp only [errHead]
      have h1 : 0 ≤ Real.exp (((PF.card : ℝ) + (R_cut : ℝ)) / 2 * Real.exp (-(D : ℝ))) - 1 := by
        have : 0 ≤ ((PF.card : ℝ) + (R_cut : ℝ)) / 2 * Real.exp (-(D : ℝ)) := by positivity
        linarith [Real.add_one_le_exp (((PF.card : ℝ) + (R_cut : ℝ)) / 2 * Real.exp (-(D : ℝ)))]
      positivity
    calc ‖∑ C₀ ∈ Head, I C₀ * _‖
        ≤ ∑ C₀ ∈ Head, ‖I C₀‖ * errHead := (norm_sum_le _ _).trans <|
          Finset.sum_le_sum fun C₀ hC₀ => by
            rw [norm_mul]; exact mul_le_mul_of_nonneg_left (hDiffLe C₀ hC₀) (norm_nonneg _)
      _ = (∑ C₀ ∈ Head, ‖I C₀‖) * errHead := (Finset.sum_mul _ _ _).symm
      _ ≤ (2 : ℝ) ^ (2 * PF.card + 1) * errHead := mul_le_mul_of_nonneg_right hHeadSumI hErrNN

/-- Exact invariance of `sunInnerTrunc` under a local adjacency-, activity-, and observable-preserving
bijection `φP` between inner plaquette balls `P_in₁` and `P_in₂`. -/
lemma sunInnerTrunc_eq_of_local_iso {Plaq₁ Plaq₂ : Type*} [DecidableEq Plaq₁] [DecidableEq Plaq₂]
    {nbrs₁ : Plaq₁ → Finset Plaq₁} {nbrs₂ : Plaq₂ → Finset Plaq₂}
    {P₁ PF₁ : Finset Plaq₁} {P₂ PF₂ : Finset Plaq₂}
    {baseDist₁ : Plaq₁ → ℕ} {baseDist₂ : Plaq₂ → ℕ}
    {R_cut R_mid : ℕ} {I₁ z₁ : Finset Plaq₁ → ℂ} {I₂ z₂ : Finset Plaq₂ → ℂ}
    (φP : Plaq₁ → Plaq₂)
    (hInj : Set.InjOn φP ((P₁.filter fun p => baseDist₁ p ≤ R_mid) : Set Plaq₁))
    (hImgP : (P₁.filter fun p => baseDist₁ p ≤ R_mid).image φP = P₂.filter fun p => baseDist₂ p ≤ R_mid)
    (hPF₁ : PF₁ ⊆ P₁.filter fun p => baseDist₁ p ≤ R_mid)
    (hImgPF : PF₁.image φP = PF₂)
    (hNbr : ∀ p ∈ P₁.filter fun p => baseDist₁ p ≤ R_mid,
      ∀ q ∈ P₁.filter fun p => baseDist₁ p ≤ R_mid, φP q ∈ nbrs₂ (φP p) ↔ q ∈ nbrs₁ p)
    (hI : ∀ C₀ ⊆ P₁.filter fun p => baseDist₁ p ≤ R_mid, I₂ (C₀.image φP) = I₁ C₀)
    (hZ : ∀ γ ⊆ P₁.filter fun p => baseDist₁ p ≤ R_mid, z₂ (γ.image φP) = z₁ γ) :
    sunInnerTrunc nbrs₁ P₁ PF₁ baseDist₁ R_cut R_mid I₁ z₁ =
      sunInnerTrunc nbrs₂ P₂ PF₂ baseDist₂ R_cut R_mid I₂ z₂ := by
  let P_in₁ := P₁.filter fun p => baseDist₁ p ≤ R_mid
  let P_in₂ := P₂.filter fun p => baseDist₂ p ≤ R_mid
  let Λ₁ := sunPolymers nbrs₁ P_in₁
  let Λ₂ := sunPolymers nbrs₂ P_in₂
  have hΛimg : Λ₁.image (fun γ => γ.image φP) = Λ₂ := by
    dsimp only [Λ₁, Λ₂, P_in₂]; rw [← hImgP]; exact (sunPolymers_image_eq P_in₁ φP hInj hNbr).symm
  have hPolyInj : Set.InjOn (fun γ : Finset Plaq₁ => γ.image φP) (Λ₁ : Set (Finset Plaq₁)) := by
    intro γ₁ hγ₁ γ₂ hγ₂ hEq
    change γ₁.image φP = γ₂.image φP at hEq
    have h1 : γ₁ ⊆ P_in₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hγ₁).1
    have h2 : γ₂ ⊆ P_in₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hγ₂).1
    ext p; constructor <;> intro hp
    · have : φP p ∈ γ₂.image φP := hEq ▸ Finset.mem_image_of_mem φP hp
      rcases Finset.mem_image.mp this with ⟨q, hq, hqp⟩
      exact (hInj (h2 hq) (h1 hp) hqp) ▸ hq
    · have : φP p ∈ γ₁.image φP := hEq.symm ▸ Finset.mem_image_of_mem φP hp
      rcases Finset.mem_image.mp this with ⟨q, hq, hqp⟩
      exact (hInj (h1 hq) (h2 hp) hqp) ▸ hq
  have hIncEq : ∀ γ₁ ∈ Λ₁, ∀ γ₂ ∈ Λ₁,
      sunIncompat nbrs₂ (γ₁.image φP) (γ₂.image φP) ↔ sunIncompat nbrs₁ γ₁ γ₂ := fun γ₁ hγ₁ γ₂ hγ₂ => by
    have h1 : γ₁ ⊆ P_in₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hγ₁).1
    have h2 : γ₂ ⊆ P_in₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hγ₂).1
    constructor
    · rintro (hEq | ⟨a, ha, b, hb, hab⟩)
      · exact Or.inl (hPolyInj hγ₁ hγ₂ hEq)
      · rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
        rcases Finset.mem_image.mp hb with ⟨q, hq, rfl⟩
        rcases hab with hEq | hAdj
        · exact Or.inr ⟨p, hp, q, hq, Or.inl (hInj (h1 hp) (h2 hq) hEq)⟩
        · exact Or.inr ⟨p, hp, q, hq, Or.inr ((hNbr p (h1 hp) q (h2 hq)).mp hAdj)⟩
    · rintro (rfl | ⟨p, hp, q, hq, hpq⟩)
      · exact Or.inl rfl
      · rcases hpq with rfl | hAdj
        · exact Or.inr ⟨φP p, Finset.mem_image_of_mem φP hp, φP p, Finset.mem_image_of_mem φP hq, Or.inl rfl⟩
        · exact Or.inr ⟨φP p, Finset.mem_image_of_mem φP hp, φP q, Finset.mem_image_of_mem φP hq,
            Or.inr ((hNbr p (h1 hp) q (h2 hq)).mpr hAdj)⟩
  have hZden : polymerZ (sunIncompat nbrs₂) z₂ Λ₂ = polymerZ (sunIncompat nbrs₁) z₁ Λ₁ := by
    rw [← hΛimg]
    exact polymerZ_image_eq z₁ z₂ (fun γ => γ.image φP) Λ₁ hPolyInj hIncEq
      (fun γ hγ => hZ γ (Finset.mem_powerset.mp (Finset.mem_filter.mp hγ).1))
  unfold sunInnerTrunc
  refine Finset.sum_bij (fun C₀ _ => C₀.image φP) ?_ ?_ ?_ ?_
  · intro C₀ hC₀
    rcases Finset.mem_filter.mp hC₀ with ⟨hB, hCard⟩
    rcases Finset.mem_filter.mp hB with ⟨hSub, hReach⟩
    have hSub' : C₀ ⊆ P_in₁ := Finset.mem_powerset.mp hSub
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (hImgP ▸ Finset.image_subset_image hSub'), fun a ha => ?_⟩,
      by rw [Finset.card_image_of_injOn (hInj.mono hSub')]; exact hCard⟩
    rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
    rcases hReach p hp with ⟨q, hqC, hqPF, hPath⟩
    refine ⟨φP q, Finset.mem_image_of_mem φP hqC, hImgPF ▸ Finset.mem_image_of_mem φP hqPF, ?_⟩
    induction hPath with
    | refl => exact .refl
    | @tail c d _ hcd ih =>
      exact (ih hcd.1 (Finset.mem_image_of_mem φP hcd.1)).tail
        ⟨Finset.mem_image_of_mem φP hcd.1, Finset.mem_image_of_mem φP hcd.2.1,
          (hNbr c (hSub' hcd.1) d (hSub' hcd.2.1)).mpr hcd.2.2⟩
  · intro C₁ hC₁ C₂ hC₂ hEq
    have h1 : C₁ ⊆ P_in₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hC₁).1).1
    have h2 : C₂ ⊆ P_in₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hC₂).1).1
    ext p; constructor <;> intro hp
    · have : φP p ∈ C₂.image φP := hEq ▸ Finset.mem_image_of_mem φP hp
      rcases Finset.mem_image.mp this with ⟨q, hq, hqp⟩
      exact (hInj (h2 hq) (h1 hp) hqp) ▸ hq
    · have : φP p ∈ C₁.image φP := hEq.symm ▸ Finset.mem_image_of_mem φP hp
      rcases Finset.mem_image.mp this with ⟨q, hq, hqp⟩
      exact (hInj (h1 hq) (h2 hp) hqp) ▸ hq
  · intro D hD
    rcases Finset.mem_filter.mp hD with ⟨hB, hCard⟩
    rcases Finset.mem_filter.mp hB with ⟨hSub, hReach⟩
    have hSub' : D ⊆ P_in₁.image φP := hImgP ▸ Finset.mem_powerset.mp hSub
    let C₀ : Finset Plaq₁ := P_in₁.filter fun p => φP p ∈ D
    have hC₀sub : C₀ ⊆ P_in₁ := Finset.filter_subset _ _
    have hImgC₀ : C₀.image φP = D := by
      ext y; simp only [C₀, Finset.mem_image, Finset.mem_filter]
      exact ⟨fun ⟨p, ⟨_, hp⟩, hpy⟩ => hpy ▸ hp, fun hy => by
        rcases Finset.mem_image.mp (hSub' hy) with ⟨p, hp, rfl⟩; exact ⟨p, ⟨hp, hy⟩, rfl⟩⟩
    refine ⟨C₀, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hC₀sub, fun p hp => ?_⟩,
      by rw [← Finset.card_image_of_injOn (hInj.mono hC₀sub), hImgC₀]; exact hCard⟩, hImgC₀⟩
    rcases hReach (φP p) (hImgC₀ ▸ Finset.mem_image_of_mem φP hp) with ⟨b, hbD, hbPF, hPath⟩
    rw [← hImgPF] at hbPF
    rcases Finset.mem_image.mp hbPF with ⟨q, hqPF, rfl⟩
    have hqC : q ∈ C₀ := Finset.mem_filter.mpr ⟨hPF₁ hqPF, hbD⟩
    have hLift : ∀ x y, Relation.ReflTransGen (adjIn nbrs₂ D) x y →
        ∀ u ∈ C₀, φP u = x → ∃ v ∈ C₀, φP v = y ∧ Relation.ReflTransGen (adjIn nbrs₁ C₀) u v := by
      intro x y hP; induction hP with
      | refl => intro u hu hEq; exact ⟨u, hu, hEq, .refl⟩
      | tail _ hbc ih =>
        intro u hu hEq
        rcases ih u hu hEq with ⟨r, hr, rfl, hur⟩
        rcases Finset.mem_image.mp (hImgC₀.symm ▸ hbc.2.1) with ⟨r', hr', rfl⟩
        exact ⟨r', hr', rfl, hur.tail ⟨hr, hr', (hNbr r (hC₀sub hr) r' (hC₀sub hr')).mp hbc.2.2⟩⟩
    rcases hLift (φP q) (φP p) hPath q hqC rfl with ⟨v, hv, hvp, hqv⟩
    exact ⟨q, hqC, hqPF, (hInj (hC₀sub hv) (hC₀sub hp) hvp) ▸ hqv⟩
  · intro C₀ hC₀
    have hSub : C₀ ⊆ P_in₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hC₀).1).1
    have hExclImg : (Λ₁ \ sunExclPolys nbrs₁ P_in₁ PF₁ C₀).image (fun γ => γ.image φP) =
        Λ₂ \ sunExclPolys nbrs₂ P_in₂ PF₂ (C₀.image φP) := by
      ext δ; rw [Finset.mem_image]
      simp only [Finset.mem_sdiff, sunExclPolys, Finset.mem_filter]
      constructor
      · rintro ⟨γ, ⟨hγΛ, hNotEx⟩, rfl⟩
        have hγSub : γ ⊆ P_in₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hγΛ).1
        have hγΛ₂ : γ.image φP ∈ Λ₂ := hΛimg ▸ Finset.mem_image_of_mem (fun γ => γ.image φP) hγΛ
        refine ⟨hγΛ₂, fun ⟨_, hTouch⟩ => hNotEx ⟨hγΛ, ?_⟩⟩
        rcases hTouch with ⟨a, ha, haPF⟩ | ⟨a, ha, b, hb, hab⟩
        · rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
          rw [← hImgPF] at haPF; rcases Finset.mem_image.mp haPF with ⟨q, hq, hqp⟩
          exact Or.inl ⟨p, hp, (hInj (hPF₁ hq) (hγSub hp) hqp) ▸ hq⟩
        · rcases Finset.mem_image.mp ha with ⟨p, hp, rfl⟩
          rcases Finset.mem_image.mp hb with ⟨q, hq, rfl⟩
          rcases hab with hEq | hAdj
          · exact Or.inr ⟨p, hp, q, hq, Or.inl (hInj (hγSub hp) (hSub hq) hEq)⟩
          · exact Or.inr ⟨p, hp, q, hq, Or.inr ((hNbr p (hγSub hp) q (hSub hq)).mp hAdj)⟩
      · rintro ⟨hδΛ, hNotEx⟩
        rw [← hΛimg] at hδΛ; rcases Finset.mem_image.mp hδΛ with ⟨γ, hγΛ, rfl⟩
        have hγSub : γ ⊆ P_in₁ := Finset.mem_powerset.mp (Finset.mem_filter.mp hγΛ).1
        have hγΛ₂ : γ.image φP ∈ Λ₂ := hΛimg ▸ Finset.mem_image_of_mem (fun γ => γ.image φP) hγΛ
        refine ⟨γ, ⟨hγΛ, fun ⟨_, hTouch⟩ => hNotEx ⟨hγΛ₂, ?_⟩⟩, rfl⟩
        rcases hTouch with ⟨p, hp, hpPF⟩ | ⟨p, hp, q, hq, hpq⟩
        · exact Or.inl ⟨φP p, Finset.mem_image_of_mem φP hp, hImgPF ▸ Finset.mem_image_of_mem φP hpPF⟩
        · rcases hpq with rfl | hAdj
          · exact Or.inr ⟨φP p, Finset.mem_image_of_mem φP hp, φP p, Finset.mem_image_of_mem φP hq, Or.inl rfl⟩
          · exact Or.inr ⟨φP p, Finset.mem_image_of_mem φP hp, φP q, Finset.mem_image_of_mem φP hq,
              Or.inr ((hNbr p (hγSub hp) q (hSub hq)).mpr hAdj)⟩
    have hZnum : polymerZ (sunIncompat nbrs₂) z₂ (Λ₂ \ sunExclPolys nbrs₂ P_in₂ PF₂ (C₀.image φP)) =
        polymerZ (sunIncompat nbrs₁) z₁ (Λ₁ \ sunExclPolys nbrs₁ P_in₁ PF₁ C₀) := by
      rw [← hExclImg]
      exact polymerZ_image_eq z₁ z₂ (fun γ => γ.image φP) _
        (hPolyInj.mono Finset.sdiff_subset)
        (fun a ha b hb => hIncEq a (Finset.sdiff_subset ha) b (Finset.sdiff_subset hb))
        (fun γ hγ => hZ γ (Finset.mem_powerset.mp (Finset.mem_filter.mp (Finset.sdiff_subset hγ)).1))
    dsimp only [P_in₁, P_in₂, Λ₁, Λ₂] at hZnum hZden ⊢
    rw [hI C₀ hSub, hZnum, hZden]

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
