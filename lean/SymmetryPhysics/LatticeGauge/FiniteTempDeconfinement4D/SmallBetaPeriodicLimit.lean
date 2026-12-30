/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.SmallBetaTorusBijections
import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.SmallBetaConfinement

/-!
# Periodic-BC Infinite-Volume Limit of the Small-`β` Polyakov-Loop Correlator

Proves that in the small-`β` confined regime (`0 ≤ β ≤ betaConf N`), the periodic-spatial-BC
Polyakov-loop two-point correlator `⟨P(x) P(y)†⟩_{per, L}` on `S¹_{N_τ} × (ℤ/Lℤ)³` converges as
`L → ∞` to the exact same infinite-volume correlator `freePolyakovTwoPtInf Nτ N β x y` obtained
from free spatial boundary conditions:
1. `perExpect_sub_freeExpect_smallBeta_tendsto_zero`: `‖⟨P(x) P(y)†⟩_{per, L} - ⟨P(x) P(y)†⟩_{free, L}‖ → 0`.
2. `tendsto_perExpect_polyakovTwoPt_smallBeta`: `Tendsto` along `L + 1 → ∞` to
   `freePolyakovTwoPtInf Nτ N β x y`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D

open scoped BigOperators Real
open Filter
open SymmetryPhysics.LatticeGauge.PolymerCluster

noncomputable section

private lemma tendsto_poly_mul_pow_sqrt_zero :
    Tendsto (fun L : ℕ => ((2 * L + 1 : ℕ) : ℝ) ^ 3 * (9 / 1024 : ℝ) ^ (Nat.sqrt L + 1))
      atTop (nhds 0) := by
  have hBase : Tendsto (fun m : ℕ => (27 : ℝ) * ((m : ℝ) ^ 6 * (9 / 1024 : ℝ) ^ m)) atTop (nhds 0) := by
    have h1 : Tendsto (fun m : ℕ => (m : ℝ) ^ 6 * (9 / 1024 : ℝ) ^ m) atTop (nhds 0) := by
      have hLog : 0 < -Real.log (9 / 1024 : ℝ) := by
        have := Real.log_neg (by norm_num : (0 : ℝ) < 9 / 1024) (by norm_num : (9 / 1024 : ℝ) < 1)
        linarith
      have hExp := (Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 6).comp
        (tendsto_natCast_atTop_atTop.atTop_mul_const hLog)
      have hScaled := hExp.div_const ((-Real.log (9 / 1024 : ℝ)) ^ 6)
      rw [zero_div] at hScaled
      refine hScaled.congr fun m => ?_
      simp only [Function.comp_apply]
      have hPow : Real.exp (-((m : ℝ) * -Real.log (9 / 1024 : ℝ))) = (9 / 1024 : ℝ) ^ m := by
        rw [show -((m : ℝ) * -Real.log (9 / 1024 : ℝ)) = (m : ℝ) * Real.log (9 / 1024 : ℝ) by ring,
          Real.exp_nat_mul, Real.exp_log (by norm_num)]
      rw [mul_pow, hPow]; field_simp [hLog.ne']
    simpa using h1.const_mul (27 : ℝ)
  have hSqrt : Tendsto (fun L : ℕ => Nat.sqrt L + 1) atTop atTop :=
    tendsto_atTop_atTop.mpr fun b => ⟨b * b, fun L hL => by have := Nat.le_sqrt.mpr hL; omega⟩
  refine squeeze_zero (fun _ => by positivity) (fun L => ?_) (hBase.comp hSqrt)
  simp only [Function.comp_apply]
  have hSq : L < (Nat.sqrt L + 1) * (Nat.sqrt L + 1) := Nat.lt_succ_sqrt L
  have hNat : 2 * L + 1 ≤ 3 * (Nat.sqrt L + 1) ^ 2 := by nlinarith
  have h1 : ((2 * L + 1 : ℕ) : ℝ) ≤ 3 * ((Nat.sqrt L + 1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hNat
  have h2 : ((2 * L + 1 : ℕ) : ℝ) ^ 3 ≤ 27 * ((Nat.sqrt L + 1 : ℕ) : ℝ) ^ 6 := by
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 3
    linarith [show (3 * ((Nat.sqrt L + 1 : ℕ) : ℝ) ^ 2) ^ 3 = 27 * ((Nat.sqrt L + 1 : ℕ) : ℝ) ^ 6 by ring]
  have hPos : 0 ≤ (9 / 1024 : ℝ) ^ (Nat.sqrt L + 1) := by positivity
  nlinarith

private lemma freeExpect_twoPt_polymer_eq {Nτ L N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    (β : ℝ) (x y : SpatialSite) :
    let PJf := (polyakovPlaqs Nτ x ∪ polyakovPlaqs Nτ y) ∩ boxPlaqs Nτ L
    let Λf := closedPolys ftPlaqNbrs (boxPlaqs Nτ L) (freeBoxLinks Nτ L) plaqCoeff N
    let Of := openClusters ftPlaqNbrs (boxPlaqs Nτ L) (freeBoxLinks Nτ L) plaqCoeff PJf N
      (fun e => ((polyakovCoeff x e - polyakovCoeff y e : ℤ) : ZMod N))
    freeExpect Nτ L N β (fun A => polyakovLoop A x * starRingEnd ℂ (polyakovLoop A y)) =
      ∑ κ₀ ∈ Of, surfActivity N β κ₀ *
        (polymerZ (surfIncompat ftPlaqNbrs) (surfActivity N β) (Λf \ exclPolys ftPlaqNbrs Λf PJf κ₀) /
          polymerZ (surfIncompat ftPlaqNbrs) (surfActivity N β) Λf) := by
  classical
  intro PJf Λf Of
  rw [freeExpect_polyakovTwoPt_char_expansion hN β x y,
    charSum_eq_open_mul_polymerZ hN β ftPlaqNbrs (fun _ _ => ftPlaqNbrs_symm)
      (freeBoxLinks Nτ L) (boxPlaqs Nτ L) plaqCoeff
      (fun _ _ _ _ hne ⟨_, _, h1, h2⟩ => mem_ftPlaqNbrs_of_shared_link hne h1 h2)
      PJf (fun e => ((polyakovCoeff x e - polyakovCoeff y e : ℤ) : ZMod N)) (by
        intro e _ hJe p hpB hpe
        refine Finset.mem_inter.mpr ⟨?_, hpB⟩
        have hpL := (mem_ftLinkPlaqs_iff p e).mpr (mem_ftPlaqLinks_of_plaqCoeff_ne_zero hpe)
        cases e with
        | space _ _ _ => simp [polyakovCoeff] at hJe
        | time t z =>
          by_cases hzx : z = x
          · subst hzx; exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hpL⟩)
          · by_cases hzy : z = y
            · subst hzy; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hpL⟩)
            · simp [polyakovCoeff, hzx, hzy] at hJe),
    charDen_eq_polymerZ hN β ftPlaqNbrs (fun _ _ => ftPlaqNbrs_symm)
      (freeBoxLinks Nτ L) (boxPlaqs Nτ L) plaqCoeff
      (fun _ _ _ _ hne ⟨_, _, h1, h2⟩ => mem_ftPlaqNbrs_of_shared_link hne h1 h2),
    Finset.sum_div]
  exact Finset.sum_congr rfl fun _ _ => by rw [mul_div_assoc]

private lemma perExpect_twoPt_polymer_eq {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] [NeZero N] (hN : 2 ≤ N)
    (β : ℝ) (x y : SpatialSite) :
    let PJp := torusPolyakovPlaqs Nτ L (projSiteTorus L x) ∪ torusPolyakovPlaqs Nτ L (projSiteTorus L y)
    let Λp := closedPolys torusPlaqNbrs (Finset.univ : Finset (TorusPlaq Nτ L))
      (Finset.univ : Finset (TorusLink Nτ L)) torusPlaqCoeff N
    let Op := openClusters torusPlaqNbrs (Finset.univ : Finset (TorusPlaq Nτ L))
      (Finset.univ : Finset (TorusLink Nτ L)) torusPlaqCoeff PJp N
      (fun e => ((torusPolyakovCoeff (projSiteTorus L x) e -
        torusPolyakovCoeff (projSiteTorus L y) e : ℤ) : ZMod N))
    perExpect Nτ L N β (fun A => torusPolyakovLoop A (projSiteTorus L x) *
      starRingEnd ℂ (torusPolyakovLoop A (projSiteTorus L y))) =
      ∑ κ₀ ∈ Op, surfActivity N β κ₀ *
        (polymerZ (surfIncompat torusPlaqNbrs) (surfActivity N β) (Λp \ exclPolys torusPlaqNbrs Λp PJp κ₀) /
          polymerZ (surfIncompat torusPlaqNbrs) (surfActivity N β) Λp) := by
  classical
  intro PJp Λp Op
  rw [perExpect_polyakovTwoPt_char_expansion hN β (projSiteTorus L x) (projSiteTorus L y)]
  have hKbij : ∀ (P : (TorusPlaq Nτ L → ZMod N) → Prop) {iP : DecidablePred P}
      (Q : ({ p : TorusPlaq Nτ L // p ∈ Finset.univ } → ZMod N) → Prop) {iQ : DecidablePred Q}
      {fQ : Fintype ({ p : TorusPlaq Nτ L // p ∈ Finset.univ } → ZMod N)}
      {fS : Fintype { p : TorusPlaq Nτ L // p ∈ Finset.univ }},
      (∀ κ, P (fun p => κ ⟨p, Finset.mem_univ p⟩) ↔ Q κ) →
      (∑ κ ∈ @Finset.filter _ P iP Finset.univ, ∏ p : TorusPlaq Nτ L, (znPlaqRatio N β (κ p) : ℂ)) =
      ∑ κ ∈ @Finset.filter _ Q iQ (@Finset.univ _ fQ),
        ∏ p ∈ @Finset.univ _ fS, (znPlaqRatio N β (κ p) : ℂ) := by
    intro P iP Q iQ fQ fS hPQ
    refine Finset.sum_bij (fun κ _ p => κ p.1)
      (fun κ hκ => by simp only [Finset.mem_filter] at hκ ⊢; exact ⟨fQ.complete _, (hPQ _).mp hκ.2⟩)
      (fun _ _ _ _ h => funext fun p => congrFun h ⟨p, Finset.mem_univ p⟩)
      (fun κ hκ => ⟨fun p => κ ⟨p, Finset.mem_univ p⟩,
        by simp only [Finset.mem_filter] at hκ ⊢; exact ⟨Finset.mem_univ _, (hPQ κ).mpr hκ.2⟩, rfl⟩)
      (fun κ _ => Finset.prod_bij (fun p _ => ⟨p, Finset.mem_univ p⟩) (fun _ _ => fS.complete _)
        (fun _ _ _ _ h => congrArg Subtype.val h) (fun ⟨p, _⟩ _ => ⟨p, Finset.mem_univ _, rfl⟩)
        (fun _ _ => rfl))
  trans ((∑ κ₀ ∈ Op, surfActivity N β κ₀ *
      polymerZ (surfIncompat torusPlaqNbrs) (surfActivity N β) (Λp \ exclPolys torusPlaqNbrs Λp PJp κ₀)) /
      polymerZ (surfIncompat torusPlaqNbrs) (surfActivity N β) Λp)
  · rw [← charSum_eq_open_mul_polymerZ hN β torusPlaqNbrs (fun _ _ => torusPlaqNbrs_symm)
        (Finset.univ : Finset (TorusLink Nτ L)) (Finset.univ : Finset (TorusPlaq Nτ L)) torusPlaqCoeff
        (fun p _ q _ hne ⟨e, _, h1, h2⟩ => mem_torusPlaqNbrs_iff.mpr
          ⟨hne, e, mem_torusPlaqLinks_of_coeff_ne_zero h1, mem_torusPlaqLinks_of_coeff_ne_zero h2⟩)
        PJp (fun e => ((torusPolyakovCoeff (projSiteTorus L x) e -
          torusPolyakovCoeff (projSiteTorus L y) e : ℤ) : ZMod N)) (by
          intro e _ hJe p _ hpe
          have hpL := (mem_torusLinkPlaqs_iff p e).mpr (mem_torusPlaqLinks_of_coeff_ne_zero hpe)
          cases e with
          | space _ _ _ => simp [torusPolyakovCoeff] at hJe
          | time t z =>
            by_cases hzx : z = projSiteTorus L x
            · subst hzx; exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hpL⟩)
            · by_cases hzy : z = projSiteTorus L y
              · subst hzy; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hpL⟩)
              · simp [torusPolyakovCoeff, hzx, hzy] at hJe),
      ← charDen_eq_polymerZ hN β torusPlaqNbrs (fun _ _ => torusPlaqNbrs_symm)
        (Finset.univ : Finset (TorusLink Nτ L)) (Finset.univ : Finset (TorusPlaq Nτ L)) torusPlaqCoeff
        (fun p _ q _ hne ⟨e, _, h1, h2⟩ => mem_torusPlaqNbrs_iff.mpr
          ⟨hne, e, mem_torusPlaqLinks_of_coeff_ne_zero h1, mem_torusPlaqLinks_of_coeff_ne_zero h2⟩)]
    refine congrArg₂ (· / ·) ?_ ?_
    · refine hKbij _ _ fun κ => forall_congr' fun e => by
        simp only [Finset.mem_univ, true_implies]
        have hS : (∑ p : TorusPlaq Nτ L, (torusPlaqCoeff p e : ZMod N) * κ ⟨p, Finset.mem_univ p⟩) =
            ∑ p ∈ @Finset.univ _ _, (torusPlaqCoeff p.1 e : ZMod N) * κ p :=
          Finset.sum_bij (fun p _ => ⟨p, Finset.mem_univ p⟩) (fun _ _ => Fintype.complete _)
            (fun _ _ _ _ h => congrArg Subtype.val h) (fun ⟨p, _⟩ _ => ⟨p, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        rw [hS]
    · refine hKbij _ _ fun κ => forall_congr' fun e => by
        simp only [Finset.mem_univ, true_implies]
        have hS : (∑ p : TorusPlaq Nτ L, (torusPlaqCoeff p e : ZMod N) * κ ⟨p, Finset.mem_univ p⟩) =
            ∑ p ∈ @Finset.univ _ _, (torusPlaqCoeff p.1 e : ZMod N) * κ p :=
          Finset.sum_bij (fun p _ => ⟨p, Finset.mem_univ p⟩) (fun _ _ => Fintype.complete _)
            (fun _ _ _ _ h => congrArg Subtype.val h) (fun ⟨p, _⟩ _ => ⟨p, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        rw [hS]
  · rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun _ _ => by rw [mul_div_assoc]

private lemma single_cluster_ratio_diff_le {Nτ L N : ℕ} [NeZero Nτ] [NeZero L] [NeZero N]
    (hN : 2 ≤ N) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaConf N) {x y : SpatialSite}
    {Mcut K k0 : ℕ} {ε Cbulk : ℝ} (hCbulkPos : 0 < Cbulk)
    (hKpos : 1 ≤ K)
    (hRadL : max (linfDist3 x 0) (linfDist3 y 0) + Mcut + 3 ≤ L)
    (hTwoRad : 2 * (max (linfDist3 x 0) (linfDist3 y 0) + Mcut + 3) < L)
    (hMidGe : max (linfDist3 x 0) (linfDist3 y 0) + 1 + Mcut + K ≤ L / 4)
    (hSepK : (max (linfDist3 x 0) (linfDist3 y 0) + 1 + Mcut + K) / K + k0 < (L / 4) / K)
    (hMidL : L / 4 + 1 ≤ L) (hTwoMid : 2 * (L / 4 + 1) < L)
    (hSmallBase : Real.exp (24 * (Nτ : ℝ) * (((2 * L + 1 : ℕ) : ℝ) ^ 3 * (9 / 1024 : ℝ) ^ (K + 1))) - 1 ≤
      min (1 / 2 : ℝ) (ε / (4 * Cbulk * (8 * (2 : ℝ) ^ (12 * Nτ) * Real.exp (Mcut : ℝ)))))
    (hk0 : 4 * ((12 * Nτ : ℝ) * (1 / 2) + (Mcut : ℝ)) *
      Real.exp ((12 * Nτ : ℝ) * (1 / 2) + (Mcut : ℝ)) * Real.exp (-(1 / 2 : ℝ) * (k0 : ℝ)) ≤ ε / (4 * Cbulk))
    {κ₀ : SurfPoly (FTPlaq Nτ) N} (hLtM : κ₀.card < Mcut)
    (hD0 : ∀ p ∈ surfSupp κ₀, ftPlaqBaseDist p ≤ max (linfDist3 x 0) (linfDist3 y 0) + 1 + Mcut)
    (hV0 : IsValidSurf (boxPlaqs Nτ (max (linfDist3 x 0) (linfDist3 y 0) + 1 + Mcut + 1)) κ₀) :
    let PJf := (polyakovPlaqs Nτ x ∪ polyakovPlaqs Nτ y) ∩ boxPlaqs Nτ L
    let PJp := torusPolyakovPlaqs Nτ L (projSiteTorus L x) ∪ torusPolyakovPlaqs Nτ L (projSiteTorus L y)
    let Λf := closedPolys ftPlaqNbrs (boxPlaqs Nτ L) (freeBoxLinks Nτ L) plaqCoeff N
    let Λp := closedPolys torusPlaqNbrs (Finset.univ : Finset (TorusPlaq Nτ L))
      (Finset.univ : Finset (TorusLink Nτ L)) torusPlaqCoeff N
    ‖surfActivity N β (mapSurf (projPlaqTorus L) κ₀) *
        (polymerZ (surfIncompat torusPlaqNbrs) (surfActivity N β)
          (Λp \ exclPolys torusPlaqNbrs Λp PJp (mapSurf (projPlaqTorus L) κ₀)) /
          polymerZ (surfIncompat torusPlaqNbrs) (surfActivity N β) Λp) -
      surfActivity N β κ₀ *
        (polymerZ (surfIncompat ftPlaqNbrs) (surfActivity N β)
          (Λf \ exclPolys ftPlaqNbrs Λf PJf κ₀) /
          polymerZ (surfIncompat ftPlaqNbrs) (surfActivity N β) Λf)‖ ≤ ε / (2 * Cbulk) := by
  classical
  intro PJf PJp Λf Λp
  set radBase := max (linfDist3 x 0) (linfDist3 y 0) + 1
  set radOpen := radBase + Mcut
  set radMid := L / 4
  set Ctrunc : ℝ := 8 * (2 : ℝ) ^ (12 * Nτ) * Real.exp (Mcut : ℝ)
  set Cbox : ℝ := 4 * ((12 * Nτ : ℝ) * (1 / 2) + (Mcut : ℝ)) *
    Real.exp ((12 * Nτ : ℝ) * (1 / 2) + (Mcut : ℝ))
  have hInjOpenR := projPlaqTorus_injOn_boxPlaqs (Nτ := Nτ) (L := L) (R := radOpen + 1) (by omega)
  have hActEq := mapSurf_card_and_activity β (projPlaqTorus L) hInjOpenR hV0
  rw [hActEq.2, ← mul_sub, norm_mul]
  have hActLe1 : ‖surfActivity N β κ₀‖ ≤ 1 := by
    have h1 := norm_surfActivity_le hN hβ0 hV0
    have h2 : Real.exp β - 1 ≤ 1 := (exp_sub_one_le_of_le_betaConf hN hβ1).trans (by
      have hNm1 : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N - 1)
      rw [div_le_one (by positivity)]; nlinarith)
    exact h1.trans (pow_le_one₀ (by linarith [Real.one_le_exp hβ0]) h2)
  have hPJf_card : PJf.card ≤ 12 * Nτ :=
    (Finset.card_le_card Finset.inter_subset_left).trans ((Finset.card_union_le _ _).trans (by
      have := card_polyakovPlaqs_le Nτ x; have := card_polyakovPlaqs_le Nτ y; omega))
  have hPJp_card : PJp.card ≤ 12 * Nτ :=
    (Finset.card_union_le _ _).trans (by
      have := card_torusPolyakovPlaqs_le Nτ L (projSiteTorus L x)
      have := card_torusPolyakovPlaqs_le Nτ L (projSiteTorus L y); omega)
  have hCardF_real : 4 * ((boxPlaqs Nτ L).card : ℝ) * (9 / 1024 : ℝ) ^ (K + 1) ≤
      24 * (Nτ : ℝ) * (((2 * L + 1 : ℕ) : ℝ) ^ 3 * (9 / 1024 : ℝ) ^ (K + 1)) := by
    have hC : ((boxPlaqs Nτ L).card : ℝ) ≤ 6 * (Nτ : ℝ) * ((2 * L + 1 : ℕ) : ℝ) ^ 3 := by
      exact_mod_cast card_boxPlaqs_le Nτ L
    have hP : 0 ≤ (9 / 1024 : ℝ) ^ (K + 1) := by positivity
    nlinarith
  have hCardP_real : 4 * (((Finset.univ : Finset (TorusPlaq Nτ L)).card : ℕ) : ℝ) * (9 / 1024 : ℝ) ^ (K + 1) ≤
      24 * (Nτ : ℝ) * (((2 * L + 1 : ℕ) : ℝ) ^ 3 * (9 / 1024 : ℝ) ^ (K + 1)) := by
    have hC : (((Finset.univ : Finset (TorusPlaq Nτ L)).card : ℕ) : ℝ) ≤ 6 * (Nτ : ℝ) * ((2 * L + 1 : ℕ) : ℝ) ^ 3 := by
      exact_mod_cast card_torusPlaq_le Nτ L
    have hP : 0 ≤ (9 / 1024 : ℝ) ^ (K + 1) := by positivity
    nlinarith
  have hV0L : IsValidSurf (boxPlaqs Nτ L) κ₀ :=
    ⟨fun z hz => ⟨boxPlaqs_mono (by omega) (hV0.1 z hz).1, (hV0.1 z hz).2⟩, hV0.2⟩
  have hV0P : IsValidSurf (Finset.univ : Finset (TorusPlaq Nτ L)) (mapSurf (projPlaqTorus L) κ₀) :=
    ⟨fun z hz => by rcases Finset.mem_image.mp hz with ⟨w, hw, rfl⟩; exact ⟨Finset.mem_univ _, (hV0.1 w hw).2⟩,
     fun a ha b hb hEq => by
       rcases Finset.mem_image.mp ha with ⟨w₁, hw₁, rfl⟩
       rcases Finset.mem_image.mp hb with ⟨w₂, hw₂, rfl⟩
       exact hV0.2 w₁ hw₁ w₂ hw₂ (hInjOpenR (hV0.1 w₁ hw₁).1 (hV0.1 w₂ hw₂).1 hEq)⟩
  have hTruncF := polymerRatio_trunc_diff_le hN hβ0 hβ1 ftPlaqNbrs (fun _ _ => ftPlaqNbrs_symm)
    card_ftPlaqNbrs_le_24 (boxPlaqs Nτ L) (freeBoxLinks Nτ L) plaqCoeff PJf hV0L K
    ((sub_le_sub_right (Real.exp_le_exp.mpr hCardF_real) 1).trans (hSmallBase.trans (min_le_left _ _)))
  have hTruncP := polymerRatio_trunc_diff_le hN hβ0 hβ1 torusPlaqNbrs (fun _ _ => torusPlaqNbrs_symm)
    card_torusPlaqNbrs_le_24 (Finset.univ : Finset (TorusPlaq Nτ L)) (Finset.univ : Finset (TorusLink Nτ L))
    torusPlaqCoeff PJp hV0P K
    ((sub_le_sub_right (Real.exp_le_exp.mpr hCardP_real) 1).trans (hSmallBase.trans (min_le_left _ _)))
  have hxB : x ∈ spatialBox (max (linfDist3 x 0) (linfDist3 y 0)) := mem_spatialBox_of_linfDist3_le (le_max_left _ _)
  have hyB : y ∈ spatialBox (max (linfDist3 x 0) (linfDist3 y 0)) := mem_spatialBox_of_linfDist3_le (le_max_right _ _)
  have hPJfRad : ∀ p ∈ PJf, ftPlaqBaseDist p ≤ radOpen := fun p hp => by
    have hIn : p ∈ boxPlaqs Nτ radBase := by
      rcases Finset.mem_union.mp (Finset.mem_inter.mp hp).1 with h1 | h2
      · exact polyakovPlaqs_subset_boxPlaqs hxB h1
      · exact polyakovPlaqs_subset_boxPlaqs hyB h2
    have hLeBase : ftPlaqBaseDist p ≤ radBase := by
      cases p with
      | temp t w i =>
        unfold ftPlaqBaseDist ftPlaqBase linfDist3
        exact Finset.sup_le fun j _ => by have := mem_spatialBox_iff.mp (mem_boxPlaqs_temp.mp hIn).1 j; simp; omega
      | space t w pl =>
        unfold ftPlaqBaseDist ftPlaqBase linfDist3
        exact Finset.sup_le fun j _ => by have := mem_spatialBox_iff.mp (mem_boxPlaqs_space.mp hIn).1 j; simp; omega
    omega
  have hPJpRad : ∀ q ∈ PJp, torusPlaqBaseDist q ≤ radOpen := fun q hq => by
    have hImg : (polyakovPlaqs Nτ x ∪ polyakovPlaqs Nτ y).image (projPlaqTorus L) = PJp := by
      rw [Finset.image_union, projPlaqTorus_polyakovPlaqs, projPlaqTorus_polyakovPlaqs]
    rcases Finset.mem_image.mp (hImg.symm ▸ hq) with ⟨p, hp, rfl⟩
    have hIn : p ∈ boxPlaqs Nτ radBase := by
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact polyakovPlaqs_subset_boxPlaqs hxB h1
      · exact polyakovPlaqs_subset_boxPlaqs hyB h2
    rw [torusPlaqBaseDist_projPlaqTorus hIn (by omega)]
    exact hPJfRad p (Finset.mem_inter.mpr ⟨hp, boxPlaqs_mono (by omega) hIn⟩)
  have hK0pRad : ∀ q ∈ surfSupp (mapSurf (projPlaqTorus L) κ₀), torusPlaqBaseDist q ≤ radOpen := by
    rw [surfSupp_mapSurf]; intro q hq
    rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rcases Finset.mem_image.mp hp with ⟨z, hz, rfl⟩
    rw [torusPlaqBaseDist_projPlaqTorus (hV0.1 z hz).1 (by omega)]
    exact hD0 z.1 hp
  have hBoxF := polymerRatio_box_diff_le hN hβ0 hβ1 ftPlaqNbrs (fun _ _ => ftPlaqNbrs_symm)
    card_ftPlaqNbrs_le_24 ftPlaqBaseDist (fun _ _ h => ftPlaqBaseDist_adj_le h)
    (boxPlaqs Nτ L) (freeBoxLinks Nτ L) plaqCoeff PJf hV0L radOpen radMid K k0 hKpos
    hPJfRad hD0 hMidGe hSepK
  have hBoxP := polymerRatio_box_diff_le hN hβ0 hβ1 torusPlaqNbrs (fun _ _ => torusPlaqNbrs_symm)
    card_torusPlaqNbrs_le_24 torusPlaqBaseDist (fun _ _ h => torusPlaqBaseDist_adj_le h)
    (Finset.univ : Finset (TorusPlaq Nτ L)) (Finset.univ : Finset (TorusLink Nτ L)) torusPlaqCoeff
    PJp hV0P radOpen radMid K k0 hKpos hPJpRad hK0pRad hMidGe hSepK
  have hMidEq := polymerRatio_inner_free_eq_per (Nτ := Nτ) (L := L) (N := N) β
    (x := x) (y := y) (radOpen := radOpen) (radMid := radMid) (K := K)
    ⟨by omega, by omega⟩ hMidGe hMidL hTwoMid hV0
  have hTruncBound : ∀ (cP cK cVol : ℕ), cP ≤ 12 * Nτ → cK ≤ Mcut →
      4 * (cVol : ℝ) * (9 / 1024 : ℝ) ^ (K + 1) ≤
        24 * (Nτ : ℝ) * (((2 * L + 1 : ℕ) : ℝ) ^ 3 * (9 / 1024 : ℝ) ^ (K + 1)) →
      4 * (2 : ℝ) ^ cP * Real.exp (cK : ℝ) * (Real.exp (4 * (cVol : ℝ) * (9 / 1024 : ℝ) ^ (K + 1)) - 1) ≤
        ε / (8 * Cbulk) := by
    intro cP cK cVol hcP hcK hcVol
    have hExpLe : Real.exp (4 * (cVol : ℝ) * (9 / 1024 : ℝ) ^ (K + 1)) - 1 ≤ ε / (4 * Cbulk * Ctrunc) :=
      (sub_le_sub_right (Real.exp_le_exp.mpr hcVol) 1).trans (hSmallBase.trans (min_le_right _ _))
    have hCoef : 4 * (2 : ℝ) ^ cP * Real.exp (cK : ℝ) ≤ Ctrunc / 2 := by
      have h1 : (2 : ℝ) ^ cP ≤ (2 : ℝ) ^ (12 * Nτ) := pow_le_pow_right₀ (by norm_num) hcP
      have h2 : Real.exp (cK : ℝ) ≤ Real.exp (Mcut : ℝ) := Real.exp_le_exp.mpr (by exact_mod_cast hcK)
      have := mul_le_mul h1 h2 (Real.exp_nonneg _) (by positivity)
      simp only [Ctrunc]; linarith
    calc _ ≤ (Ctrunc / 2) * (ε / (4 * Cbulk * Ctrunc)) :=
          mul_le_mul hCoef hExpLe (by linarith [Real.one_le_exp (by positivity : (0 : ℝ) ≤ 4 * (cVol : ℝ) * (9 / 1024 : ℝ) ^ (K + 1))]) (by positivity)
      _ = ε / (8 * Cbulk) := by field_simp [hCbulkPos.ne', (show 0 < Ctrunc by positivity).ne']; ring
  have hBoxBound : ∀ (cP cK : ℕ), cP ≤ 12 * Nτ → cK ≤ Mcut →
      2 * Real.exp (-(1 / 2 : ℝ) * (k0 : ℝ)) * ((cP : ℝ) * (1 / 2) + (cK : ℝ)) *
        Real.exp ((cP : ℝ) * (1 / 2) + (cK : ℝ)) ≤ ε / (8 * Cbulk) := by
    intro cP cK hcP hcK
    have hA : (cP : ℝ) * (1 / 2) + (cK : ℝ) ≤ (12 * Nτ : ℝ) * (1 / 2) + (Mcut : ℝ) := by
      have h1 : (cP : ℝ) ≤ (12 * Nτ : ℝ) := by exact_mod_cast hcP
      have h2 : (cK : ℝ) ≤ (Mcut : ℝ) := by exact_mod_cast hcK
      linarith
    have hM := mul_le_mul hA (Real.exp_le_exp.mpr hA) (Real.exp_nonneg _) (by positivity)
    have hE := Real.exp_nonneg (-(1 / 2 : ℝ) * (k0 : ℝ))
    have hLe : 2 * Real.exp (-(1 / 2 : ℝ) * (k0 : ℝ)) * ((cP : ℝ) * (1 / 2) + (cK : ℝ)) *
        Real.exp ((cP : ℝ) * (1 / 2) + (cK : ℝ)) ≤ (Cbox / 2) * Real.exp (-(1 / 2 : ℝ) * (k0 : ℝ)) := by
      simp only [Cbox]; nlinarith
    have hHalfEq : (ε / (4 * Cbulk)) / 2 = ε / (8 * Cbulk) := by field_simp [hCbulkPos.ne']; ring
    linarith [hk0]
  rw [hActEq.1] at hTruncP hBoxP
  have hTF := hTruncF.trans (hTruncBound PJf.card κ₀.card (boxPlaqs Nτ L).card hPJf_card hLtM.le hCardF_real)
  have hTP := hTruncP.trans (hTruncBound PJp.card κ₀.card (Finset.univ : Finset (TorusPlaq Nτ L)).card hPJp_card hLtM.le hCardP_real)
  have hBF := hBoxF.trans (hBoxBound PJf.card κ₀.card hPJf_card hLtM.le)
  have hBP := hBoxP.trans (hBoxBound PJp.card κ₀.card hPJp_card hLtM.le)
  set a := polymerZ (surfIncompat torusPlaqNbrs) (surfActivity N β)
    (Λp \ exclPolys torusPlaqNbrs Λp PJp (mapSurf (projPlaqTorus L) κ₀)) /
    polymerZ (surfIncompat torusPlaqNbrs) (surfActivity N β) Λp
  set b := polymerZ (surfIncompat torusPlaqNbrs) (surfActivity N β)
    (Λp.filter (·.card ≤ K) \ exclPolys torusPlaqNbrs (Λp.filter (·.card ≤ K)) PJp (mapSurf (projPlaqTorus L) κ₀)) /
    polymerZ (surfIncompat torusPlaqNbrs) (surfActivity N β) (Λp.filter (·.card ≤ K))
  set c := polymerZ (surfIncompat torusPlaqNbrs) (surfActivity N β)
    ((Λp.filter (·.card ≤ K)).filter (fun γ => (surfSupp γ).sup torusPlaqBaseDist ≤ radMid) \
      exclPolys torusPlaqNbrs (Λp.filter (·.card ≤ K)) PJp (mapSurf (projPlaqTorus L) κ₀)) /
    polymerZ (surfIncompat torusPlaqNbrs) (surfActivity N β)
      ((Λp.filter (·.card ≤ K)).filter (fun γ => (surfSupp γ).sup torusPlaqBaseDist ≤ radMid))
  set d := polymerZ (surfIncompat ftPlaqNbrs) (surfActivity N β)
    (Λf.filter (·.card ≤ K) \ exclPolys ftPlaqNbrs (Λf.filter (·.card ≤ K)) PJf κ₀) /
    polymerZ (surfIncompat ftPlaqNbrs) (surfActivity N β) (Λf.filter (·.card ≤ K))
  set e := polymerZ (surfIncompat ftPlaqNbrs) (surfActivity N β)
    (Λf \ exclPolys ftPlaqNbrs Λf PJf κ₀) /
    polymerZ (surfIncompat ftPlaqNbrs) (surfActivity N β) Λf
  have hDiff4 : ‖a - e‖ ≤ ε / (2 * Cbulk) := by
    have h1 : ‖a - e‖ ≤ ‖a - b‖ + ‖b - c‖ + ‖d - c‖ + ‖e - d‖ := by
      calc ‖a - e‖ = ‖((a - b) + (b - c)) + (-(d - c) + -(e - d))‖ := by ring_nf
        _ ≤ ‖(a - b) + (b - c)‖ + ‖-(d - c) + -(e - d)‖ := norm_add_le _ _
        _ ≤ (‖a - b‖ + ‖b - c‖) + (‖-(d - c)‖ + ‖-(e - d)‖) := add_le_add (norm_add_le _ _) (norm_add_le _ _)
        _ = ‖a - b‖ + ‖b - c‖ + ‖d - c‖ + ‖e - d‖ := by rw [norm_neg, norm_neg]; ring
    have hdc : ‖d - c‖ ≤ ε / (8 * Cbulk) := by
      have hCeq : c = polymerZ (surfIncompat ftPlaqNbrs) (surfActivity N β)
          ((Λf.filter (·.card ≤ K)).filter (fun γ => (surfSupp γ).sup ftPlaqBaseDist ≤ radMid) \
            exclPolys ftPlaqNbrs (Λf.filter (·.card ≤ K)) PJf κ₀) /
          polymerZ (surfIncompat ftPlaqNbrs) (surfActivity N β)
            ((Λf.filter (·.card ≤ K)).filter (fun γ => (surfSupp γ).sup ftPlaqBaseDist ≤ radMid)) := hMidEq
      rw [hCeq]; exact hBF
    have h4eq : 4 * (ε / (8 * Cbulk)) = ε / (2 * Cbulk) := by field_simp [hCbulkPos.ne']; ring
    linarith
  calc ‖surfActivity N β κ₀‖ * ‖a - e‖ ≤ 1 * (ε / (2 * Cbulk)) :=
        mul_le_mul hActLe1 hDiff4 (norm_nonneg _) zero_le_one
    _ = ε / (2 * Cbulk) := one_mul _

/-- Difference between periodic-BC and free-BC Polyakov-loop two-point correlators vanishes as
`L → ∞` in the small-`β` regime (`0 ≤ β ≤ betaConf N`). -/
theorem perExpect_sub_freeExpect_smallBeta_tendsto_zero {Nτ N : ℕ} [NeZero Nτ] [NeZero N]
    (hN : 2 ≤ N) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaConf N) (x y : SpatialSite) :
    ∀ ε > 0, ∃ L₀ : ℕ, ∀ L : ℕ, [NeZero L] → L₀ ≤ L →
      ‖perExpect Nτ L N β (fun A =>
          torusPolyakovLoop A (projSiteTorus L x) *
            starRingEnd ℂ (torusPolyakovLoop A (projSiteTorus L y))) -
        freeExpect Nτ L N β (fun A =>
          polyakovLoop A x * starRingEnd ℂ (polyakovLoop A y))‖ < ε := by
  classical
  intro ε hε
  have hHalfLim : Tendsto (fun m : ℕ => (2 : ℝ) ^ (24 * Nτ + 1) * (1 / 2 : ℝ) ^ m) atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).const_mul ((2 : ℝ) ^ (24 * Nτ + 1))
  obtain ⟨Mcut, hMcut⟩ := ((tendsto_order.mp hHalfLim).2 (ε / 4) (by linarith)).exists
  set radBase := max (linfDist3 x 0) (linfDist3 y 0) + 1
  set radOpen := radBase + Mcut
  set Cbulk : ℝ := (((boxPlaqs Nτ (radOpen + 1) ×ˢ
      ((Finset.univ : Finset (ZMod N)).erase 0)).powerset.card : ℕ) : ℝ) + 1
  have hCbulkPos : 0 < Cbulk := by positivity
  set Ctrunc : ℝ := 8 * (2 : ℝ) ^ (12 * Nτ) * Real.exp (Mcut : ℝ)
  set Cbox : ℝ := 4 * ((12 * Nτ : ℝ) * (1 / 2) + (Mcut : ℝ)) *
    Real.exp ((12 * Nτ : ℝ) * (1 / 2) + (Mcut : ℝ))
  have hErrLim : Tendsto (fun L : ℕ => Real.exp (24 * (Nτ : ℝ) *
      (((2 * L + 1 : ℕ) : ℝ) ^ 3 * (9 / 1024 : ℝ) ^ (Nat.sqrt L + 1))) - 1) atTop (nhds 0) := by
    have h0 : Tendsto (fun L : ℕ => 24 * (Nτ : ℝ) *
        (((2 * L + 1 : ℕ) : ℝ) ^ 3 * (9 / 1024 : ℝ) ^ (Nat.sqrt L + 1))) atTop (nhds 0) := by
      simpa using tendsto_poly_mul_pow_sqrt_zero.const_mul (24 * (Nτ : ℝ))
    simpa using (Real.continuous_exp.continuousAt.tendsto.comp h0).sub_const 1
  have hTarget1 : 0 < min (1 / 2 : ℝ) (ε / (4 * Cbulk * Ctrunc)) := lt_min (by norm_num) (by positivity)
  obtain ⟨L1, hL1⟩ := eventually_atTop.mp ((tendsto_order.mp hErrLim).2 _ hTarget1)
  have hBoxLim : Tendsto (fun k : ℕ => Cbox * Real.exp (-(1 / 2 : ℝ) * (k : ℝ))) atTop (nhds 0) := by
    have hExp : Tendsto (fun k : ℕ => (Real.exp (-(1 / 2 : ℝ))) ^ k) atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one (Real.exp_nonneg _)
        (Real.exp_lt_one_iff.mpr (by norm_num))
    simpa [← Real.exp_nat_mul, mul_comm] using hExp.const_mul Cbox
  obtain ⟨k0, hk0⟩ := ((tendsto_order.mp hBoxLim).2 (ε / (4 * Cbulk)) (by positivity)).exists
  let L0 := max L1 (max (16 * (radOpen + k0 + 6) ^ 2 + 100) (4 * (radOpen + 6)))
  refine ⟨L0, fun L _ hLL0 => ?_⟩
  have hL_ge_L1 : L1 ≤ L := le_trans (le_max_left _ _) hLL0
  have hL_big : 16 * (radOpen + k0 + 6) ^ 2 + 100 ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hLL0
  set K := Nat.sqrt L
  have hKpos : 1 ≤ K := Nat.le_sqrt.mpr (by omega)
  have hKge : 4 * (radOpen + k0 + 6) ≤ K := Nat.le_sqrt.mpr (by nlinarith)
  have hKsq : K * K ≤ L := Nat.sqrt_le L
  have hMidGe : radOpen + K ≤ L / 4 := by
    have h4 : 4 * (radOpen + K) ≤ K * K := by nlinarith
    omega
  have hSepK : (radOpen + K) / K + k0 < (L / 4) / K := by
    have h1 : (radOpen + K) / K ≤ 2 :=
      Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega))
    have h2 : k0 + 3 ≤ (L / 4) / K := by
      refine (Nat.le_div_iff_mul_le (by omega)).mpr ?_
      have hK4 : 4 * (k0 + 3) + 4 ≤ K := by omega
      have : (k0 + 3) * K * 4 + 4 ≤ K * K := by nlinarith
      omega
    omega
  have hRadL : max (linfDist3 x 0) (linfDist3 y 0) + Mcut + 3 ≤ L := by omega
  have hTwoRad : 2 * (max (linfDist3 x 0) (linfDist3 y 0) + Mcut + 3) < L := by omega
  have hMidL : L / 4 + 1 ≤ L := by omega
  have hTwoMid : 2 * (L / 4 + 1) < L := by omega
  set PJf := (polyakovPlaqs Nτ x ∪ polyakovPlaqs Nτ y) ∩ boxPlaqs Nτ L
  set PJp := torusPolyakovPlaqs Nτ L (projSiteTorus L x) ∪ torusPolyakovPlaqs Nτ L (projSiteTorus L y)
  set Λf := closedPolys ftPlaqNbrs (boxPlaqs Nτ L) (freeBoxLinks Nτ L) plaqCoeff N
  set Λp := closedPolys torusPlaqNbrs (Finset.univ : Finset (TorusPlaq Nτ L))
    (Finset.univ : Finset (TorusLink Nτ L)) torusPlaqCoeff N
  set Of := openClusters ftPlaqNbrs (boxPlaqs Nτ L) (freeBoxLinks Nτ L) plaqCoeff PJf N
    (fun e => ((polyakovCoeff x e - polyakovCoeff y e : ℤ) : ZMod N))
  set Op := openClusters torusPlaqNbrs (Finset.univ : Finset (TorusPlaq Nτ L))
    (Finset.univ : Finset (TorusLink Nτ L)) torusPlaqCoeff PJp N
    (fun e => ((torusPolyakovCoeff (projSiteTorus L x) e -
      torusPolyakovCoeff (projSiteTorus L y) e : ℤ) : ZMod N))
  have hPJf_card : PJf.card ≤ 12 * Nτ :=
    (Finset.card_le_card Finset.inter_subset_left).trans ((Finset.card_union_le _ _).trans (by
      have := card_polyakovPlaqs_le Nτ x; have := card_polyakovPlaqs_le Nτ y; omega))
  have hPJp_card : PJp.card ≤ 12 * Nτ :=
    (Finset.card_union_le _ _).trans (by
      have := card_torusPolyakovPlaqs_le Nτ L (projSiteTorus L x)
      have := card_torusPolyakovPlaqs_le Nτ L (projSiteTorus L y); omega)
  rw [perExpect_twoPt_polymer_eq hN β x y, freeExpect_twoPt_polymer_eq hN β x y]
  have hSplitF : ∀ f : SurfPoly (FTPlaq Nτ) N → ℂ,
      ∑ κ₀ ∈ Of, f κ₀ = (∑ κ₀ ∈ Of.filter (·.card < Mcut), f κ₀) + ∑ κ₀ ∈ Of.filter (Mcut ≤ ·.card), f κ₀ :=
    fun f => by
      rw [← Finset.sum_filter_add_sum_filter_not Of (fun κ₀ => κ₀.card < Mcut)]
      congr 1; refine Finset.sum_congr (by ext κ₀; simp [not_lt]) fun _ _ => rfl
  have hSplitP : ∀ f : SurfPoly (TorusPlaq Nτ L) N → ℂ,
      ∑ κ₀ ∈ Op, f κ₀ = (∑ κ₀ ∈ Op.filter (·.card < Mcut), f κ₀) + ∑ κ₀ ∈ Op.filter (Mcut ≤ ·.card), f κ₀ :=
    fun f => by
      rw [← Finset.sum_filter_add_sum_filter_not Op (fun κ₀ => κ₀.card < Mcut)]
      congr 1; refine Finset.sum_congr (by ext κ₀; simp [not_lt]) fun _ _ => rfl
  rw [hSplitF, hSplitP]
  have hTailF : ‖∑ κ₀ ∈ Of.filter (Mcut ≤ ·.card), surfActivity N β κ₀ *
      (polymerZ (surfIncompat ftPlaqNbrs) (surfActivity N β) (Λf \ exclPolys ftPlaqNbrs Λf PJf κ₀) /
        polymerZ (surfIncompat ftPlaqNbrs) (surfActivity N β) Λf)‖ < ε / 4 := by
    have h1 := openClusters_tail_sum_le hN hβ0 hβ1 ftPlaqNbrs (fun _ _ => ftPlaqNbrs_symm)
      card_ftPlaqNbrs_le_24 (freeBoxLinks Nτ L) (boxPlaqs Nτ L) plaqCoeff PJf
      (fun e => ((polyakovCoeff x e - polyakovCoeff y e : ℤ) : ZMod N)) Mcut
    have h2 : (2 : ℝ) ^ (2 * PJf.card + 1) * (qConf N β) ^ Mcut ≤ (2 : ℝ) ^ (24 * Nτ + 1) * (1 / 2 : ℝ) ^ Mcut :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
        (pow_le_pow_left₀ (qConf_nonneg N hβ0) (qConf_le_half hN hβ1) Mcut)
        (pow_nonneg (qConf_nonneg N hβ0) Mcut) (by positivity)
    linarith
  have hTailP : ‖∑ κ₀ ∈ Op.filter (Mcut ≤ ·.card), surfActivity N β κ₀ *
      (polymerZ (surfIncompat torusPlaqNbrs) (surfActivity N β) (Λp \ exclPolys torusPlaqNbrs Λp PJp κ₀) /
        polymerZ (surfIncompat torusPlaqNbrs) (surfActivity N β) Λp)‖ < ε / 4 := by
    have h1 := openClusters_tail_sum_le hN hβ0 hβ1 torusPlaqNbrs (fun _ _ => torusPlaqNbrs_symm)
      card_torusPlaqNbrs_le_24 (Finset.univ : Finset (TorusLink Nτ L)) (Finset.univ : Finset (TorusPlaq Nτ L))
      torusPlaqCoeff PJp (fun e => ((torusPolyakovCoeff (projSiteTorus L x) e -
        torusPolyakovCoeff (projSiteTorus L y) e : ℤ) : ZMod N)) Mcut
    have h2 : (2 : ℝ) ^ (2 * PJp.card + 1) * (qConf N β) ^ Mcut ≤ (2 : ℝ) ^ (24 * Nτ + 1) * (1 / 2 : ℝ) ^ Mcut :=
      mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
        (pow_le_pow_left₀ (qConf_nonneg N hβ0) (qConf_le_half hN hβ1) Mcut)
        (pow_nonneg (qConf_nonneg N hβ0) Mcut) (by positivity)
    linarith
  rcases openClusters_bulk_bijection (Nτ := Nτ) (L := L) (N := N) (x := x) (y := y) (Mcut := Mcut)
    hRadL hTwoRad with ⟨hBulkImg, hBulkInj, hBulkBound⟩
  have hCardBulk : ((Of.filter (·.card < Mcut)).card : ℝ) < Cbulk := by
    have hSub : Of.filter (·.card < Mcut) ⊆
        (boxPlaqs Nτ (radOpen + 1) ×ˢ ((Finset.univ : Finset (ZMod N)).erase 0)).powerset := fun κ₀ hκ₀ => by
      have hV := (hBulkBound κ₀ hκ₀).2
      exact Finset.mem_powerset.mpr fun z hz => Finset.mem_product.mpr
        ⟨(hV.1 z hz).1, Finset.mem_erase.mpr ⟨(hV.1 z hz).2, Finset.mem_univ _⟩⟩
    have hR : ((Of.filter (·.card < Mcut)).card : ℝ) ≤
        (((boxPlaqs Nτ (radOpen + 1) ×ˢ ((Finset.univ : Finset (ZMod N)).erase 0)).powerset.card : ℕ) : ℝ) := by
      exact_mod_cast Finset.card_le_card hSub
    linarith
  have hBulkDiff : ‖(∑ κ₀ ∈ Op.filter (·.card < Mcut), surfActivity N β κ₀ *
      (polymerZ (surfIncompat torusPlaqNbrs) (surfActivity N β) (Λp \ exclPolys torusPlaqNbrs Λp PJp κ₀) /
        polymerZ (surfIncompat torusPlaqNbrs) (surfActivity N β) Λp)) -
      (∑ κ₀ ∈ Of.filter (·.card < Mcut), surfActivity N β κ₀ *
      (polymerZ (surfIncompat ftPlaqNbrs) (surfActivity N β) (Λf \ exclPolys ftPlaqNbrs Λf PJf κ₀) /
        polymerZ (surfIncompat ftPlaqNbrs) (surfActivity N β) Λf))‖ < ε / 2 := by
    have hSumImg : (∑ κ₀ ∈ Op.filter (·.card < Mcut), surfActivity N β κ₀ *
        (polymerZ (surfIncompat torusPlaqNbrs) (surfActivity N β) (Λp \ exclPolys torusPlaqNbrs Λp PJp κ₀) /
          polymerZ (surfIncompat torusPlaqNbrs) (surfActivity N β) Λp)) =
        ∑ κ₀ ∈ Of.filter (·.card < Mcut), surfActivity N β (mapSurf (projPlaqTorus L) κ₀) *
        (polymerZ (surfIncompat torusPlaqNbrs) (surfActivity N β)
          (Λp \ exclPolys torusPlaqNbrs Λp PJp (mapSurf (projPlaqTorus L) κ₀)) /
          polymerZ (surfIncompat torusPlaqNbrs) (surfActivity N β) Λp) := by
      rw [← hBulkImg, Finset.sum_image (fun a ha b hb h => hBulkInj ha hb h)]
    rw [hSumImg, ← Finset.sum_sub_distrib]
    calc ‖∑ κ₀ ∈ Of.filter (·.card < Mcut), _‖
        ≤ ∑ κ₀ ∈ Of.filter (·.card < Mcut), _ := norm_sum_le _ _
      _ ≤ ∑ _κ₀ ∈ Of.filter (·.card < Mcut), (ε / (2 * Cbulk)) :=
          Finset.sum_le_sum fun κ₀ hκ₀ =>
            single_cluster_ratio_diff_le hN hβ0 hβ1 hCbulkPos hKpos hRadL hTwoRad hMidGe hSepK
              hMidL hTwoMid (hL1 L hL_ge_L1).le hk0.le (Finset.mem_filter.mp hκ₀).2
              (hBulkBound κ₀ hκ₀).1 (hBulkBound κ₀ hκ₀).2
      _ = ((Of.filter (·.card < Mcut)).card : ℝ) * (ε / (2 * Cbulk)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ < Cbulk * (ε / (2 * Cbulk)) := mul_lt_mul_of_pos_right hCardBulk (by positivity)
      _ = ε / 2 := by field_simp [hCbulkPos.ne']
  set bp := ∑ κ₀ ∈ Op.filter (·.card < Mcut), surfActivity N β κ₀ *
    (polymerZ (surfIncompat torusPlaqNbrs) (surfActivity N β) (Λp \ exclPolys torusPlaqNbrs Λp PJp κ₀) /
      polymerZ (surfIncompat torusPlaqNbrs) (surfActivity N β) Λp)
  set tp := ∑ κ₀ ∈ Op.filter (Mcut ≤ ·.card), surfActivity N β κ₀ *
    (polymerZ (surfIncompat torusPlaqNbrs) (surfActivity N β) (Λp \ exclPolys torusPlaqNbrs Λp PJp κ₀) /
      polymerZ (surfIncompat torusPlaqNbrs) (surfActivity N β) Λp)
  set bf := ∑ κ₀ ∈ Of.filter (·.card < Mcut), surfActivity N β κ₀ *
    (polymerZ (surfIncompat ftPlaqNbrs) (surfActivity N β) (Λf \ exclPolys ftPlaqNbrs Λf PJf κ₀) /
      polymerZ (surfIncompat ftPlaqNbrs) (surfActivity N β) Λf)
  set tf := ∑ κ₀ ∈ Of.filter (Mcut ≤ ·.card), surfActivity N β κ₀ *
    (polymerZ (surfIncompat ftPlaqNbrs) (surfActivity N β) (Λf \ exclPolys ftPlaqNbrs Λf PJf κ₀) /
      polymerZ (surfIncompat ftPlaqNbrs) (surfActivity N β) Λf)
  have hTri : ‖(bp + tp) - (bf + tf)‖ ≤ ‖bp - bf‖ + ‖tp‖ + ‖tf‖ := by
    calc ‖(bp + tp) - (bf + tf)‖ = ‖(bp - bf) + (tp - tf)‖ := by ring_nf
      _ ≤ ‖bp - bf‖ + ‖tp - tf‖ := norm_add_le _ _
      _ ≤ ‖bp - bf‖ + (‖tp‖ + ‖tf‖) := add_le_add le_rfl (norm_sub_le _ _)
      _ = ‖bp - bf‖ + ‖tp‖ + ‖tf‖ := by ring
  linarith

/-- **Headline Theorem (Periodic-BC Infinite-Volume Limit at Small `β`):**
for EVERY `N_τ ≥ 1`, `N ≥ 2`, `0 ≤ β ≤ betaConf N`, and `x, y ∈ ℤ³`, the periodic-BC Polyakov-loop
two-point correlator converges as `L → ∞` to the exact same infinite-volume limit
`freePolyakovTwoPtInf Nτ N β x y` as free spatial boundary conditions. -/
theorem tendsto_perExpect_polyakovTwoPt_smallBeta {Nτ N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β ≤ betaConf N) (x y : SpatialSite) :
    Tendsto
      (fun L : ℕ =>
        perExpect Nτ (L + 1) N β (fun A =>
          torusPolyakovLoop A (projSiteTorus (L + 1) x) *
            starRingEnd ℂ (torusPolyakovLoop A (projSiteTorus (L + 1) y))))
      atTop (nhds (freePolyakovTwoPtInf Nτ N β x y)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨L1, hL1⟩ := perExpect_sub_freeExpect_smallBeta_tendsto_zero (Nτ := Nτ) (N := N)
    hN hβ0 hβ1 x y (ε / 2) (by linarith)
  have hFreeLim := (tendsto_freeExpect_polyakovTwoPt (Nτ := Nτ) (N := N) hβ0 x y).comp
    (tendsto_add_atTop_nat 1)
  obtain ⟨L2, hL2⟩ := (Metric.tendsto_atTop.mp hFreeLim) (ε / 2) (by linarith)
  refine ⟨max L1 L2, fun L hL => ?_⟩
  have h1 := hL1 (L + 1) (by omega)
  have h2 := hL2 L (le_trans (le_max_right _ _) hL)
  simp only [Function.comp_apply, dist_eq_norm] at h2 ⊢
  calc ‖perExpect Nτ (L + 1) N β _ - freePolyakovTwoPtInf Nτ N β x y‖
      = ‖(perExpect Nτ (L + 1) N β _ - freeExpect Nτ (L + 1) N β _) +
          (freeExpect Nτ (L + 1) N β _ - freePolyakovTwoPtInf Nτ N β x y)‖ := by ring_nf
    _ ≤ ‖perExpect Nτ (L + 1) N β _ - freeExpect Nτ (L + 1) N β _‖ +
          ‖freeExpect Nτ (L + 1) N β _ - freePolyakovTwoPtInf Nτ N β x y‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := by ring

end

end SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
