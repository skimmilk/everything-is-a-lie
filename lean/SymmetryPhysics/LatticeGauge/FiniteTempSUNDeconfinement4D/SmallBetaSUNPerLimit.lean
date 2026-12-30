/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.SmallBetaSUNThermo

/-!
# Periodic-BC Convergence to the Same Small-`β` Infinite-Volume Limit

Proves `tendsto_sunPerExpect_polyakovTwoPt_smallBeta`: for all `N ≥ 2`, `N_τ ≥ 1`,
`0 ≤ β_t, β_s` with `max β_t β_s ≤ sunBetaConf`, and `x, y ∈ ℤ³`, the periodic-BC Polyakov
two-point correlators on `S¹_{N_τ} × (ZMod (L + 1))³` converge as `L → ∞` to the exact same
`ℤ³`-translation-invariant limit `sunFreePolyakovTwoPtInf Nτ N βt βs x y`.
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

private def extendTorusLim {Nτ L N : ℕ} [NeZero Nτ] [NeZero L]
    (U : { e : TorusLink Nτ L // e ∈ (Finset.univ : Finset (TorusLink Nτ L)) } → CompactSU N) :
    SUNTorusConfig Nτ L N :=
  fun e => U ⟨e, Finset.mem_univ e⟩

private lemma sunPerExpect_eq_activeLinks' {Nτ L N : ℕ} [NeZero Nτ] [NeZero L]
    (βt βs : ℝ) (F : SUNTorusConfig Nτ L N → ℂ) :
    sunPerExpect Nτ L N βt βs F =
      (∫ U : { e : TorusLink Nτ L // e ∈ (Finset.univ : Finset (TorusLink Nτ L)) } → CompactSU N,
        ((∏ p ∈ (Finset.univ : Finset (TorusPlaq Nτ L)),
            linkWeight N (torusPlaqBeta βt βs p) (sunTorusPlaqHol (extendTorusLim U) p) : ℝ) : ℂ) *
          F (extendTorusLim U) ∂(μActiveLinks N (Finset.univ : Finset (TorusLink Nτ L)))) /
      ((∫ U : { e : TorusLink Nτ L // e ∈ (Finset.univ : Finset (TorusLink Nτ L)) } → CompactSU N,
          ∏ p ∈ (Finset.univ : Finset (TorusPlaq Nτ L)),
            linkWeight N (torusPlaqBeta βt βs p) (sunTorusPlaqHol (extendTorusLim U) p)
          ∂(μActiveLinks N (Finset.univ : Finset (TorusLink Nτ L))) : ℝ) : ℂ) := by
  let eqv : SUNTorusConfig Nτ L N ≃ᵐ
      ({ e : TorusLink Nτ L // e ∈ (Finset.univ : Finset (TorusLink Nτ L)) } → CompactSU N) :=
    { toFun := fun U e => U e.1
      invFun := extendTorusLim
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      measurable_toFun := measurable_pi_lambda _ fun e => measurable_pi_apply e.1
      measurable_invFun := measurable_pi_lambda _ fun e =>
        measurable_pi_apply (⟨e, Finset.mem_univ e⟩ : { l : TorusLink Nτ L // l ∈ Finset.univ }) }
  have hmpEqv : MeasurePreserving eqv.symm (μActiveLinks N Finset.univ) (μSUNTorus Nτ L N) := by
    refine ⟨eqv.symm.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply eqv.symm.measurable (MeasurableSet.univ_pi hs),
      show eqv.symm ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun e : { l : TorusLink Nτ L // l ∈ Finset.univ } => s e.1)
        from by ext U; simp only [Set.mem_preimage, Set.mem_univ_pi]; exact ⟨fun h e => h e.1, fun h e => h ⟨e, Finset.mem_univ e⟩⟩]
    dsimp only [μActiveLinks]; rw [Measure.pi_pi]
    exact Fintype.prod_equiv (Equiv.subtypeUnivEquiv fun _ => Finset.mem_univ _) _ _ fun _ => rfl
  unfold sunPerExpect sunPerZ
  rw [← hmpEqv.integral_comp' (g := fun U => (sunTorusAnisoWeight N βt βs U : ℂ) * F U),
    ← hmpEqv.integral_comp' (g := sunTorusAnisoWeight N βt βs)]
  rfl

private lemma sunTorusPlaqHol_eq_of_eq_on_links' {Nτ L N : ℕ} (p : TorusPlaq Nτ L)
    {U V : SUNTorusConfig Nτ L N} (h : ∀ e ∈ torusPlaqLinks p, U e = V e) :
    sunTorusPlaqHol U p = sunTorusPlaqHol V p := by
  cases p with
  | temp t x i =>
    simp only [sunTorusPlaqHol]
    rw [h _ (by simp [torusPlaqLinks]), h _ (by simp [torusPlaqLinks]),
      h _ (by simp [torusPlaqLinks]), h _ (by simp [torusPlaqLinks])]
  | space t x pl =>
    simp only [sunTorusPlaqHol]
    rw [h _ (by simp [torusPlaqLinks]), h _ (by simp [torusPlaqLinks]),
      h _ (by simp [torusPlaqLinks]), h _ (by simp [torusPlaqLinks])]

private lemma sunPlaqHol_eq_of_eq_on_ftLinks' {Nτ N : ℕ} (p : FTPlaq Nτ)
    {U V : FTLink Nτ → CompactSU N} (h : ∀ e ∈ ftPlaqLinks p, U e = V e) :
    sunPlaqHol U p = sunPlaqHol V p := by
  cases p with
  | temp t x i =>
    simp only [sunPlaqHol]
    rw [h _ (by simp [ftPlaqLinks]), h _ (by simp [ftPlaqLinks]),
      h _ (by simp [ftPlaqLinks]), h _ (by simp [ftPlaqLinks])]
  | space t x pl =>
    simp only [sunPlaqHol]
    rw [h _ (by simp [ftPlaqLinks]), h _ (by simp [ftPlaqLinks]),
      h _ (by simp [ftPlaqLinks]), h _ (by simp [ftPlaqLinks])]

private lemma freeBoxLinks_of_mem_boxPlaqs' {Nτ L : ℕ} [NeZero Nτ] {p : FTPlaq Nτ}
    (hp : p ∈ boxPlaqs Nτ L) {e : FTLink Nτ} (he : e ∈ ftPlaqLinks p) : e ∈ freeBoxLinks Nτ L := by
  cases p with
  | temp t x i =>
    rcases mem_boxPlaqs_temp.mp hp with ⟨hx, hxi⟩
    simp only [ftPlaqLinks, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact mem_freeBoxLinks_time.mpr hx
    · exact mem_freeBoxLinks_space.mpr ⟨hx, hxi⟩
    · exact mem_freeBoxLinks_time.mpr hxi
    · exact mem_freeBoxLinks_space.mpr ⟨hx, hxi⟩
  | space t x pl =>
    rcases mem_boxPlaqs_space.mp hp with ⟨hx, hx1, hx2, hx12⟩
    simp only [ftPlaqLinks, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact mem_freeBoxLinks_space.mpr ⟨hx, hx1⟩
    · exact mem_freeBoxLinks_space.mpr ⟨hx1, hx12⟩
    · exact mem_freeBoxLinks_space.mpr ⟨hx2, by rw [step3_comm]; exact hx12⟩
    · exact mem_freeBoxLinks_space.mpr ⟨hx, hx2⟩

private lemma projLinkTorus_injOn_freeBoxLinks {Nτ L R : ℕ} [NeZero Nτ] (hLR : 2 * R < L) :
    Set.InjOn (projLinkTorus L : FTLink Nτ → TorusLink Nτ L) (freeBoxLinks Nτ R : Set (FTLink Nτ)) := by
  intro e₁ he₁ e₂ he₂ hEq
  cases e₁ with
  | time t₁ z₁ =>
    cases e₂ with
    | space _ _ _ => simp [projLinkTorus] at hEq
    | time t₂ z₂ =>
      simp only [projLinkTorus, TorusLink.time.injEq] at hEq
      rw [hEq.1, projSiteTorus_injOn_spatialBox hLR (mem_freeBoxLinks_time.mp he₁) (mem_freeBoxLinks_time.mp he₂) hEq.2]
  | space t₁ z₁ i₁ =>
    cases e₂ with
    | time _ _ => simp [projLinkTorus] at hEq
    | space t₂ z₂ i₂ =>
      simp only [projLinkTorus, TorusLink.space.injEq] at hEq
      rw [hEq.1, projSiteTorus_injOn_spatialBox hLR (mem_freeBoxLinks_space.mp he₁).1
        (mem_freeBoxLinks_space.mp he₂).1 hEq.2.1, hEq.2.2]

private lemma sunInnerErr_mono_k' {k₁ k₂ R_cut D : ℕ} (hk : k₁ ≤ k₂) :
    sunInnerErr k₁ R_cut D ≤ sunInnerErr k₂ R_cut D := by
  unfold sunInnerErr
  have hkR : (k₁ : ℝ) ≤ (k₂ : ℝ) := by exact_mod_cast hk
  have hExp1 : 0 ≤ Real.exp (((k₁ : ℝ) + (R_cut : ℝ)) / 2 * Real.exp (-(D : ℝ))) - 1 := by
    have : 0 ≤ ((k₁ : ℝ) + (R_cut : ℝ)) / 2 * Real.exp (-(D : ℝ)) := by positivity
    linarith [Real.add_one_le_exp (((k₁ : ℝ) + (R_cut : ℝ)) / 2 * Real.exp (-(D : ℝ)))]
  refine add_le_add (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity))
    (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
      (add_le_add
        (mul_le_mul (pow_le_pow_right₀ (by norm_num) (by omega))
          (sub_le_sub_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le)) 1)
          hExp1 (by positivity))
        (mul_le_mul_of_nonneg_right
          (mul_le_mul (by linarith) (Real.exp_le_exp.mpr (by linarith)) (Real.exp_pos _).le (by positivity))
          (Real.exp_pos _).le))
      (by positivity) (by positivity))

private lemma polyakovPlaqs_dist_le' {Nτ : ℕ} [NeZero Nτ] (x : SpatialSite) {p : FTPlaq Nτ}
    (hp : p ∈ polyakovPlaqs Nτ x) : ftPlaqBaseDist p ≤ linfDist3 x 0 + 1 := by
  rcases Finset.mem_biUnion.mp hp with ⟨t, _, hpt⟩
  have hUn : ∀ k : Fin 3, linfDist3 (unstep3 x k) 0 ≤ linfDist3 x 0 + 1 := fun k => by
    unfold linfDist3; refine Finset.sup_le fun j _ => ?_
    have hj : (x j - (0 : SpatialSite) j).natAbs ≤ Finset.univ.sup fun i : Fin 3 => (x i - (0 : SpatialSite) i).natAbs :=
      Finset.le_sup (f := fun i : Fin 3 => (x i - (0 : SpatialSite) i).natAbs) (Finset.mem_univ j)
    by_cases hjk : j = k
    · subst hjk; simp only [unstep3, Function.update_self, Pi.zero_apply, sub_zero] at hj ⊢; omega
    · simp only [unstep3, Function.update_of_ne hjk, Pi.zero_apply, sub_zero] at hj ⊢; omega
  simp only [ftLinkPlaqs, Finset.mem_insert, Finset.mem_singleton] at hpt
  rcases hpt with rfl | rfl | rfl | rfl | rfl | rfl
  · exact Nat.le_succ _
  · exact Nat.le_succ _
  · exact Nat.le_succ _
  · exact hUn 0
  · exact hUn 1
  · exact hUn 2

private lemma ftPlaqBaseDist_adj_le' {Nτ : ℕ} [NeZero Nτ] {p q : FTPlaq Nτ}
    (hAdj : q ∈ ftPlaqNbrs p) : ftPlaqBaseDist q ≤ ftPlaqBaseDist p + 1 := by
  let L : ℕ := 2 * (max (ftPlaqBaseDist p) (ftPlaqBaseDist q) + 2) + 1
  have : NeZero L := ⟨by omega⟩
  have hpB := mem_boxPlaqs_of_ftPlaqBaseDist_le (le_max_left (ftPlaqBaseDist p) (ftPlaqBaseDist q))
  have hqB := mem_boxPlaqs_of_ftPlaqBaseDist_le (le_max_right (ftPlaqBaseDist p) (ftPlaqBaseDist q))
  have hLR : 2 * (max (ftPlaqBaseDist p) (ftPlaqBaseDist q) + 1) < L := by dsimp only [L]; omega
  have hTAdj := (projPlaqTorus_nbrs_iff hpB hqB hLR).mpr hAdj
  have hDist := torusPlaqBaseDist_adj_le hTAdj
  rwa [torusPlaqBaseDist_projPlaqTorus hpB hLR, torusPlaqBaseDist_projPlaqTorus hqB hLR] at hDist

/-- **Periodic-BC Convergence to the Same Small-`β` Infinite-Volume Limit:**
for all `N ≥ 2, N_τ ≥ 1`, `0 ≤ β_t, β_s` with `max β_t β_s ≤ sunBetaConf`, and `x, y ∈ ℤ³`,
`⟨P(x) P(y)†⟩_{per, L + 1} → sunFreePolyakovTwoPtInf Nτ N βt βs x y` as `L → ∞`. -/
theorem tendsto_sunPerExpect_polyakovTwoPt_smallBeta {Nτ N : ℕ} [NeZero Nτ] [NeZero N] (hN : 2 ≤ N)
    {βt βs : ℝ} (hβt : 0 ≤ βt) (hβs : 0 ≤ βs) (hMax : max βt βs ≤ sunBetaConf)
    (x y : SpatialSite) :
    Tendsto (fun L : ℕ =>
      sunPerExpect Nτ (L + 1) N βt βs
        (fun U => sunTorusPolyakovLoop N U (projSiteTorus (L + 1) x) *
          starRingEnd ℂ (sunTorusPolyakovLoop N U (projSiteTorus (L + 1) y))))
      atTop (nhds (sunFreePolyakovTwoPtInf Nτ N βt βs x y)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨R_cut, hRcut⟩ := eventually_atTop.mp
    ((tendsto_order.mp (tendsto_sunInnerErr_zero (12 * Nτ))).2 (ε / 3) (by linarith))
  have hErrSmall : sunInnerErr (12 * Nτ) R_cut (5 * R_cut + 2) < ε / 3 := hRcut R_cut le_rfl
  obtain ⟨L_free0, hFreeClose⟩ := Metric.tendsto_atTop.mp
    (tendsto_sunFreeExpect_polyakovTwoPt (Nτ := Nτ) hN hβt hβs hMax x y) (ε / 3) (by linarith)
  let R_src : ℕ := max (linfDist3 x 0) (linfDist3 y 0) + 1
  let R_mid : ℕ := max (R_src + 6 * R_cut + 2) L_free0
  let L_box : ℕ := R_mid + 1
  have hFreeLbox : dist (sunFreeExpect Nτ L_box N βt βs
      (fun U => sunPolyakovLoop N U x * starRingEnd ℂ (sunPolyakovLoop N U y)))
      (sunFreePolyakovTwoPtInf Nτ N βt βs x y) < ε / 3 := hFreeClose L_box (by omega)
  refine ⟨2 * (R_mid + 2), fun L hL => ?_⟩
  let M : ℕ := L + 1
  have : NeZero M := ⟨Nat.succ_ne_zero L⟩
  have hLR : 2 * L_box < M := by dsimp only [M, L_box]; omega
  -- Free-BC inner-ball truncation on `boxPlaqs Nτ L_box`
  let PF_f : Finset (FTPlaq Nτ) := polyakovPlaqs Nτ x ∪ polyakovPlaqs Nτ y
  let LF_f : Finset (FTLink Nτ) :=
    (Finset.univ : Finset (ZMod Nτ)).image (fun t => FTLink.time t x) ∪
    (Finset.univ : Finset (ZMod Nτ)).image (fun t => FTLink.time t y)
  have hPFf_dist : ∀ p ∈ PF_f, ftPlaqBaseDist p ≤ R_src := fun p hp => by
    rcases Finset.mem_union.mp hp with hx | hy
    · exact (polyakovPlaqs_dist_le' x hx).trans (by dsimp only [R_src]; omega)
    · exact (polyakovPlaqs_dist_le' y hy).trans (by dsimp only [R_src]; omega)
  have hPFf_sub : PF_f ⊆ boxPlaqs Nτ L_box := fun p hp =>
    boxPlaqs_mono (by dsimp only [L_box, R_mid]; omega : R_src + 1 ≤ L_box)
      (mem_boxPlaqs_of_ftPlaqBaseDist_le (hPFf_dist p hp))
  have hPFf_card : PF_f.card ≤ 12 * Nτ :=
    (Finset.card_union_le _ _).trans (by linarith [card_polyakovPlaqs_le Nτ x, card_polyakovPlaqs_le Nτ y])
  have hFreeTrunc := (sunExpect_sub_innerTrunc_le (R_cut := R_cut) (R_mid := R_mid)
    (freeBoxLinks Nτ L_box) (boxPlaqs Nτ L_box) PF_f hPFf_sub
    ftPlaqLinks ftPlaqNbrs (fun _ _ => ftPlaqNbrs_symm) card_ftPlaqNbrs_le_24
    (fun _ _ hne ⟨e, h1, h2⟩ => mem_ftPlaqNbrs_iff.mpr ⟨hne, e, h1, h2⟩)
    ftPlaqBaseDist (fun _ _ => ftPlaqBaseDist_adj_le') hPFf_dist (by omega)
    sunPlaqHol (fun p _ _ h => sunPlaqHol_eq_of_eq_on_ftLinks' p h)
    extendSUNFree (fun _ _ e he hEq => by simp [extendSUNFree, he, hEq])
    (fun _ _ e he => by simp [extendSUNFree, he])
    continuous_extendSUNFree_apply
    (fun p => continuous_sunPlaqHol_of extendSUNFree continuous_extendSUNFree_apply p)
    (ftPlaqBeta βt βs) (le_max_of_le_left hβt) hMax
    (fun p _ => by cases p <;> simp [ftPlaqBeta, hβt, hβs])
    (fun U => sunPolyakovLoop N U x * starRingEnd ℂ (sunPolyakovLoop N U y)) LF_f
    ((continuous_sunPolyakovLoop_of extendSUNFree continuous_extendSUNFree_apply x).mul
      (Complex.continuous_conj.comp (continuous_sunPolyakovLoop_of extendSUNFree continuous_extendSUNFree_apply y)))
    (fun U => by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_one₀ (norm_sunPolyakovLoop_le_one (by omega) _ x) (norm_nonneg _)
        (norm_sunPolyakovLoop_le_one (by omega) _ y))
    (fun U V hUV => by
      have hxH : sunPolyakovHol U x = sunPolyakovHol V x :=
        prodPath_congr fun k => hUV _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
      have hyH : sunPolyakovHol U y = sunPolyakovHol V y :=
        prodPath_congr fun k => hUV _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
      simp only [sunPolyakovLoop, hxH, hyH])
    (fun p _ e hep heLF => by
      have hpL : p ∈ ftLinkPlaqs e := (mem_ftLinkPlaqs_iff p e).mpr hep
      rcases Finset.mem_union.mp heLF with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨t, _, rfl⟩
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hpL⟩)
      · rcases Finset.mem_image.mp h2 with ⟨t, _, rfl⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hpL⟩))).trans
    (sunInnerErr_mono_k' hPFf_card)
  -- Periodic-BC inner-ball truncation on `S¹_{N_τ} × (ZMod M)³`
  let PF_p : Finset (TorusPlaq Nτ M) :=
    torusPolyakovPlaqs Nτ M (projSiteTorus M x) ∪ torusPolyakovPlaqs Nτ M (projSiteTorus M y)
  let LF_p : Finset (TorusLink Nτ M) :=
    (Finset.univ : Finset (ZMod Nτ)).image (fun t => TorusLink.time t (projSiteTorus M x)) ∪
    (Finset.univ : Finset (ZMod Nτ)).image (fun t => TorusLink.time t (projSiteTorus M y))
  have hPFimg : PF_f.image (projPlaqTorus M) = PF_p := by
    simp only [PF_f, PF_p, Finset.image_union, projPlaqTorus_polyakovPlaqs]
  have hPFp_dist : ∀ q ∈ PF_p, torusPlaqBaseDist q ≤ R_src := fun q hq => by
    rw [← hPFimg] at hq; rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
    rw [torusPlaqBaseDist_projPlaqTorus (hPFf_sub hp) hLR]; exact hPFf_dist p hp
  have hPFp_card : PF_p.card ≤ 12 * Nτ := by rw [← hPFimg]; exact (Finset.card_image_le).trans hPFf_card
  have hContExt : Continuous (extendTorusLim (Nτ := Nτ) (L := M) (N := N)) :=
    continuous_pi fun e => continuous_apply (⟨e, Finset.mem_univ e⟩ : { l : TorusLink Nτ M // l ∈ Finset.univ })
  have hPerTrunc := (sunExpect_sub_innerTrunc_le (R_cut := R_cut) (R_mid := R_mid)
    (Finset.univ : Finset (TorusLink Nτ M))
    (Finset.univ : Finset (TorusPlaq Nτ M)) PF_p (Finset.subset_univ _)
    torusPlaqLinks torusPlaqNbrs (fun _ _ => torusPlaqNbrs_symm) card_torusPlaqNbrs_le_24
    (fun _ _ hne ⟨e, h1, h2⟩ => mem_torusPlaqNbrs_iff.mpr ⟨hne, e, h1, h2⟩)
    torusPlaqBaseDist (fun _ _ => torusPlaqBaseDist_adj_le) hPFp_dist (by omega)
    sunTorusPlaqHol (fun p _ _ h => sunTorusPlaqHol_eq_of_eq_on_links' p h)
    extendTorusLim (fun _ _ _ _ hEq => hEq) (fun _ _ e he => (he (Finset.mem_univ e)).elim)
    (fun e => (continuous_apply e).comp hContExt)
    (fun p => (continuous_sunTorusPlaqHol p).comp hContExt)
    (torusPlaqBeta βt βs) (le_max_of_le_left hβt) hMax
    (fun p _ => by cases p <;> simp [torusPlaqBeta, hβt, hβs])
    (fun U => sunTorusPolyakovLoop N U (projSiteTorus M x) * starRingEnd ℂ (sunTorusPolyakovLoop N U (projSiteTorus M y))) LF_p
    (((continuous_sunTorusPolyakovLoop N (projSiteTorus M x)).comp hContExt).mul
      (Complex.continuous_conj.comp ((continuous_sunTorusPolyakovLoop N (projSiteTorus M y)).comp hContExt)))
    (fun U => by
      rw [norm_mul, Complex.norm_conj]
      exact mul_le_one₀ (norm_sunTorusPolyakovLoop_le_one (by omega) _ _) (norm_nonneg _)
        (norm_sunTorusPolyakovLoop_le_one (by omega) _ _))
    (fun U V hUV => by
      have hxH : sunTorusPolyakovHol U (projSiteTorus M x) = sunTorusPolyakovHol V (projSiteTorus M x) :=
        prodPath_congr fun k => hUV _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
      have hyH : sunTorusPolyakovHol U (projSiteTorus M y) = sunTorusPolyakovHol V (projSiteTorus M y) :=
        prodPath_congr fun k => hUV _ (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩))
      simp only [sunTorusPolyakovLoop, hxH, hyH])
    (fun p _ e hep heLF => by
      have hpL : p ∈ torusLinkPlaqs e := (mem_torusLinkPlaqs_iff p e).mpr hep
      rcases Finset.mem_union.mp heLF with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨t, _, rfl⟩
        exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hpL⟩)
      · rcases Finset.mem_image.mp h2 with ⟨t, _, rfl⟩
        exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨t, Finset.mem_univ t, hpL⟩))).trans
    (sunInnerErr_mono_k' hPFp_card)
  -- Local isomorphism via `projPlaqTorus M` and `projLinkTorus M`
  have hPinImg : ((boxPlaqs Nτ L_box).filter fun p => ftPlaqBaseDist p ≤ R_mid).image (projPlaqTorus M) =
      (Finset.univ : Finset (TorusPlaq Nτ M)).filter fun q => torusPlaqBaseDist q ≤ R_mid := by
    ext q; simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨p, ⟨hpB, hd⟩, rfl⟩
      rwa [torusPlaqBaseDist_projPlaqTorus hpB hLR]
    · intro hd
      refine ⟨liftPlaq M q, ⟨liftPlaq_mem_boxPlaqs hd, ?_⟩, projPlaqTorus_liftPlaq q⟩
      have h1 := torusPlaqBaseDist_projPlaqTorus (liftPlaq_mem_boxPlaqs hd) hLR
      rw [projPlaqTorus_liftPlaq] at h1
      exact h1 ▸ hd
  have hLFsub : LF_f ⊆ freeBoxLinks Nτ L_box := fun e he => by
    have hB : ∀ z, linfDist3 z 0 ≤ L_box → z ∈ spatialBox L_box := fun z hz =>
      mem_spatialBox_iff.mpr fun j => by
        have := Finset.le_sup (f := fun k : Fin 3 => (z k - (0 : SpatialSite) k).natAbs) (Finset.mem_univ j)
        change (z j - 0).natAbs ≤ linfDist3 z 0 at this; omega
    rcases Finset.mem_union.mp he with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨t, _, rfl⟩; exact mem_freeBoxLinks_time.mpr (hB x (by dsimp only [L_box, R_mid, R_src]; omega))
    · rcases Finset.mem_image.mp h2 with ⟨t, _, rfl⟩; exact mem_freeBoxLinks_time.mpr (hB y (by dsimp only [L_box, R_mid, R_src]; omega))
  have hTruncEq :
      sunInnerTrunc ftPlaqNbrs (boxPlaqs Nτ L_box) PF_f ftPlaqBaseDist R_cut R_mid
        (fun C₀ => ∫ U : SUNFreeConfig Nτ L_box N,
          (sunPolyakovLoop N (extendSUNFree U) x * starRingEnd ℂ (sunPolyakovLoop N (extendSUNFree U) y)) *
            (∏ p ∈ C₀, (plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree U) p) : ℂ))
          ∂(μActiveLinks N (freeBoxLinks Nτ L_box)))
        (fun γ => ((∫ U : SUNFreeConfig Nτ L_box N,
          (∏ p ∈ γ, plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree U) p))
          ∂(μActiveLinks N (freeBoxLinks Nτ L_box)) : ℝ) : ℂ)) =
      sunInnerTrunc torusPlaqNbrs (Finset.univ : Finset (TorusPlaq Nτ M)) PF_p torusPlaqBaseDist R_cut R_mid
        (fun C₀ => ∫ U : { e : TorusLink Nτ M // e ∈ (Finset.univ : Finset (TorusLink Nτ M)) } → CompactSU N,
          (sunTorusPolyakovLoop N (extendTorusLim U) (projSiteTorus M x) *
            starRingEnd ℂ (sunTorusPolyakovLoop N (extendTorusLim U) (projSiteTorus M y))) *
            (∏ p ∈ C₀, (plaqPerturb N (torusPlaqBeta βt βs p) (sunTorusPlaqHol (extendTorusLim U) p) : ℂ))
          ∂(μActiveLinks N (Finset.univ : Finset (TorusLink Nτ M))))
        (fun γ => ((∫ U : { e : TorusLink Nτ M // e ∈ (Finset.univ : Finset (TorusLink Nτ M)) } → CompactSU N,
          (∏ p ∈ γ, plaqPerturb N (torusPlaqBeta βt βs p) (sunTorusPlaqHol (extendTorusLim U) p))
          ∂(μActiveLinks N (Finset.univ : Finset (TorusLink Nτ M))) : ℝ) : ℂ)) :=
    sunInnerTrunc_eq_of_local_iso (projPlaqTorus M)
    (fun a ha b hb h => projPlaqTorus_injOn_boxPlaqs hLR (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1 h)
    hPinImg
    (fun p hp => Finset.mem_filter.mpr ⟨hPFf_sub hp, (hPFf_dist p hp).trans (by dsimp only [R_mid]; omega)⟩)
    hPFimg
    (fun p hp q hq => projPlaqTorus_nbrs_iff (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 hLR)
    (fun C₀ hC₀ => (sunActiveLinks_integral_eq_of_inj (Finset.Subset.refl (freeBoxLinks Nτ L_box)) (projLinkTorus M)
      (projLinkTorus_injOn_freeBoxLinks hLR) (fun _ _ => Finset.mem_univ _)
      (fun U V hUV => by
        have hEq : U = V := funext fun e => hUV e.1 e.2
        rw [hEq])
      (fun U V hUV => by
        have hL : ∀ z, (∀ t : ZMod Nτ, FTLink.time t z ∈ freeBoxLinks Nτ L_box) →
            sunTorusPolyakovLoop N (extendTorusLim U) (projSiteTorus M z) =
              sunTorusPolyakovLoop N (extendTorusLim V) (projSiteTorus M z) := fun z hz => by
          unfold sunTorusPolyakovLoop sunTorusPolyakovHol
          exact congrArg (fun g : CompactSU N => ((1 : ℂ) / (N : ℂ)) * g.1.trace)
            (prodPath_congr fun k => hUV _ (hz (k.1 : ZMod Nτ)))
        have hxEq := hL x (fun t => hLFsub (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)))
        have hyEq := hL y (fun t => hLFsub (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)))
        have hProdEq : (∏ q ∈ C₀.image (projPlaqTorus M),
              (plaqPerturb N (torusPlaqBeta βt βs q) (sunTorusPlaqHol (extendTorusLim U) q) : ℂ)) =
            ∏ q ∈ C₀.image (projPlaqTorus M),
              (plaqPerturb N (torusPlaqBeta βt βs q) (sunTorusPlaqHol (extendTorusLim V) q) : ℂ) :=
          Finset.prod_congr rfl fun q hq => by
            rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
            exact congrArg (fun g : CompactSU N => (plaqPerturb N (torusPlaqBeta βt βs (projPlaqTorus M p)) g : ℂ))
              (sunTorusPlaqHol_eq_of_eq_on_links' (projPlaqTorus M p) fun e' he' => by
                rw [← projLinkTorus_plLink_eq] at he'; rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
                exact hUV e (freeBoxLinks_of_mem_boxPlaqs' (Finset.mem_filter.mp (hC₀ hp)).1 he))
        rw [hxEq, hyEq, hProdEq])
      (fun U V hUV => by
        have hL : ∀ z, (∀ t : ZMod Nτ, FTLink.time t z ∈ freeBoxLinks Nτ L_box) →
            sunPolyakovLoop N (extendSUNFree U) z =
              sunTorusPolyakovLoop N (extendTorusLim V) (projSiteTorus M z) := fun z hz => by
          unfold sunPolyakovLoop sunTorusPolyakovLoop sunPolyakovHol sunTorusPolyakovHol
          refine congrArg (fun g : CompactSU N => ((1 : ℂ) / (N : ℂ)) * g.1.trace) (prodPath_congr fun k => by
            have he := hz (k.1 : ZMod Nτ)
            simp only [extendSUNFree, he, ↓reduceDIte]; exact hUV _ he)
        have hxEq := hL x (fun t => hLFsub (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)))
        have hyEq := hL y (fun t => hLFsub (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, Finset.mem_univ _, rfl⟩)))
        have hProdEq : (∏ p ∈ C₀, (plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree U) p) : ℂ)) =
            ∏ q ∈ C₀.image (projPlaqTorus M),
              (plaqPerturb N (torusPlaqBeta βt βs q) (sunTorusPlaqHol (extendTorusLim V) q) : ℂ) := by
          rw [Finset.prod_image (fun a ha b hb h => projPlaqTorus_injOn_boxPlaqs hLR
            (Finset.mem_filter.mp (hC₀ ha)).1 (Finset.mem_filter.mp (hC₀ hb)).1 h)]
          refine Finset.prod_congr rfl fun p hp => ?_
          have hBetaEq : torusPlaqBeta βt βs (projPlaqTorus M p) = ftPlaqBeta βt βs p := by cases p <;> rfl
          rw [hBetaEq]
          refine congrArg (fun g : CompactSU N => (plaqPerturb N (ftPlaqBeta βt βs p) g : ℂ)) ?_
          have hLinkEq : ∀ e ∈ ftPlaqLinks p, extendSUNFree U e = extendTorusLim V (projLinkTorus M e) := fun e he => by
            have heB := freeBoxLinks_of_mem_boxPlaqs' (Finset.mem_filter.mp (hC₀ hp)).1 he
            simp only [extendSUNFree, heB, ↓reduceDIte]; exact hUV e heB
          cases p with
          | temp t z i =>
            simp only [sunPlaqHol, sunTorusPlaqHol, projPlaqTorus, ← projSiteTorus_step3]
            rw [hLinkEq _ (by simp [ftPlaqLinks]), hLinkEq _ (by simp [ftPlaqLinks]),
              hLinkEq _ (by simp [ftPlaqLinks]), hLinkEq _ (by simp [ftPlaqLinks])]; rfl
          | space t z pl =>
            simp only [sunPlaqHol, sunTorusPlaqHol, projPlaqTorus, ← projSiteTorus_step3]
            rw [hLinkEq _ (by simp [ftPlaqLinks]), hLinkEq _ (by simp [ftPlaqLinks]),
              hLinkEq _ (by simp [ftPlaqLinks]), hLinkEq _ (by simp [ftPlaqLinks])]; rfl
        rw [hxEq, hyEq, hProdEq])).symm)
    (fun γ hγ => congrArg Complex.ofReal <| (sunActiveLinks_integral_eq_of_inj (Finset.Subset.refl (freeBoxLinks Nτ L_box))
      (projLinkTorus M) (projLinkTorus_injOn_freeBoxLinks hLR) (fun _ _ => Finset.mem_univ _)
      (fun U V hUV => by have hEq : U = V := funext fun e => hUV e.1 e.2; rw [hEq])
      (fun U V hUV => Finset.prod_congr rfl fun q hq => by
        rcases Finset.mem_image.mp hq with ⟨p, hp, rfl⟩
        exact congrArg (plaqPerturb N (torusPlaqBeta βt βs (projPlaqTorus M p)))
          (sunTorusPlaqHol_eq_of_eq_on_links' (projPlaqTorus M p) fun e' he' => by
            rw [← projLinkTorus_plLink_eq] at he'; rcases Finset.mem_image.mp he' with ⟨e, he, rfl⟩
            exact hUV e (freeBoxLinks_of_mem_boxPlaqs' (Finset.mem_filter.mp (hγ hp)).1 he)))
      (fun U V hUV => by
        rw [Finset.prod_image (fun a ha b hb h => projPlaqTorus_injOn_boxPlaqs hLR
          (Finset.mem_filter.mp (hγ ha)).1 (Finset.mem_filter.mp (hγ hb)).1 h)]
        refine Finset.prod_congr rfl fun p hp => ?_
        have hBetaEq : torusPlaqBeta βt βs (projPlaqTorus M p) = ftPlaqBeta βt βs p := by cases p <;> rfl
        rw [hBetaEq]
        refine congrArg (plaqPerturb N (ftPlaqBeta βt βs p)) ?_
        have hLinkEq : ∀ e ∈ ftPlaqLinks p, extendSUNFree U e = extendTorusLim V (projLinkTorus M e) := fun e he => by
          have heB := freeBoxLinks_of_mem_boxPlaqs' (Finset.mem_filter.mp (hγ hp)).1 he
          simp only [extendSUNFree, heB, ↓reduceDIte]; exact hUV e heB
        cases p with
        | temp t z i =>
          simp only [sunPlaqHol, sunTorusPlaqHol, projPlaqTorus, ← projSiteTorus_step3]
          rw [hLinkEq _ (by simp [ftPlaqLinks]), hLinkEq _ (by simp [ftPlaqLinks]),
            hLinkEq _ (by simp [ftPlaqLinks]), hLinkEq _ (by simp [ftPlaqLinks])]; rfl
        | space t z pl =>
          simp only [sunPlaqHol, sunTorusPlaqHol, projPlaqTorus, ← projSiteTorus_step3]
          rw [hLinkEq _ (by simp [ftPlaqLinks]), hLinkEq _ (by simp [ftPlaqLinks]),
            hLinkEq _ (by simp [ftPlaqLinks]), hLinkEq _ (by simp [ftPlaqLinks])]; rfl)).symm)
  -- Assemble the 3-way triangle inequality: `Per → Trunc ← Free(L_box) → Inf`
  have hDge : 5 * R_cut + 2 ≤ R_mid - (R_src + R_cut) := by dsimp only [R_mid]; omega
  have hErrMonoD : sunInnerErr (12 * Nτ) R_cut (R_mid - (R_src + R_cut)) ≤ sunInnerErr (12 * Nτ) R_cut (5 * R_cut + 2) := by
    unfold sunInnerErr
    have hD_R : ((5 * R_cut + 2 : ℕ) : ℝ) ≤ ((R_mid - (R_src + R_cut) : ℕ) : ℝ) := by exact_mod_cast hDge
    refine add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (sub_le_sub_right (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))) 1) (by positivity))
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith)) (by positivity))) (by positivity))
  have hPerClose : ‖sunPerExpect Nτ M N βt βs
      (fun U => sunTorusPolyakovLoop N U (projSiteTorus M x) * starRingEnd ℂ (sunTorusPolyakovLoop N U (projSiteTorus M y))) -
      sunFreeExpect Nτ L_box N βt βs
        (fun U => sunPolyakovLoop N U x * starRingEnd ℂ (sunPolyakovLoop N U y))‖ < 2 * (ε / 3) := by
    dsimp only at hFreeTrunc hPerTrunc
    rw [← sunPerExpect_eq_activeLinks' (F := fun U => sunTorusPolyakovLoop N U (projSiteTorus M x) *
      starRingEnd ℂ (sunTorusPolyakovLoop N U (projSiteTorus M y)))] at hPerTrunc
    set mid : ℂ := sunInnerTrunc ftPlaqNbrs (boxPlaqs Nτ L_box) PF_f ftPlaqBaseDist R_cut R_mid
      (fun C₀ => ∫ U : SUNFreeConfig Nτ L_box N,
        (sunPolyakovLoop N (extendSUNFree U) x * starRingEnd ℂ (sunPolyakovLoop N (extendSUNFree U) y)) *
          (∏ p ∈ C₀, (plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree U) p) : ℂ))
        ∂(μActiveLinks N (freeBoxLinks Nτ L_box)))
      (fun γ => ((∫ U : SUNFreeConfig Nτ L_box N,
        (∏ p ∈ γ, plaqPerturb N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree U) p))
        ∂(μActiveLinks N (freeBoxLinks Nτ L_box)) : ℝ) : ℂ))
    have hF : ‖sunFreeExpect Nτ L_box N βt βs (fun U => sunPolyakovLoop N U x * starRingEnd ℂ (sunPolyakovLoop N U y)) -
        mid‖ < ε / 3 := by
      have hFreeEq : sunFreeExpect Nτ L_box N βt βs
          (fun U => sunPolyakovLoop N U x * starRingEnd ℂ (sunPolyakovLoop N U y)) =
          (∫ U : { e : FTLink Nτ // e ∈ freeBoxLinks Nτ L_box } → CompactSU N,
            ((∏ p ∈ boxPlaqs Nτ L_box, linkWeight N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree U) p) : ℝ) : ℂ) *
              (sunPolyakovLoop N (extendSUNFree U) x * starRingEnd ℂ (sunPolyakovLoop N (extendSUNFree U) y))
            ∂(μActiveLinks N (freeBoxLinks Nτ L_box))) /
          ((∫ U : { e : FTLink Nτ // e ∈ freeBoxLinks Nτ L_box } → CompactSU N,
            ∏ p ∈ boxPlaqs Nτ L_box, linkWeight N (ftPlaqBeta βt βs p) (sunPlaqHol (extendSUNFree U) p)
            ∂(μActiveLinks N (freeBoxLinks Nτ L_box)) : ℝ) : ℂ) := rfl
      rw [hFreeEq]
      exact lt_of_le_of_lt (hFreeTrunc.trans hErrMonoD) hErrSmall
    have hP : ‖sunPerExpect Nτ M N βt βs
        (fun U => sunTorusPolyakovLoop N U (projSiteTorus M x) * starRingEnd ℂ (sunTorusPolyakovLoop N U (projSiteTorus M y))) -
        mid‖ < ε / 3 := by
      rw [hTruncEq]; exact lt_of_le_of_lt (hPerTrunc.trans hErrMonoD) hErrSmall
    have htri := norm_sub_le_norm_sub_add_norm_sub
      (sunPerExpect Nτ M N βt βs (fun U => sunTorusPolyakovLoop N U (projSiteTorus M x) * starRingEnd ℂ (sunTorusPolyakovLoop N U (projSiteTorus M y))))
      mid
      (sunFreeExpect Nτ L_box N βt βs (fun U => sunPolyakovLoop N U x * starRingEnd ℂ (sunPolyakovLoop N U y)))
    rw [norm_sub_rev] at hF
    linarith
  rw [dist_eq_norm] at hFreeLbox ⊢
  have htri := norm_sub_le_norm_sub_add_norm_sub
    (sunPerExpect Nτ M N βt βs (fun U => sunTorusPolyakovLoop N U (projSiteTorus M x) * starRingEnd ℂ (sunTorusPolyakovLoop N U (projSiteTorus M y))))
    (sunFreeExpect Nτ L_box N βt βs (fun U => sunPolyakovLoop N U x * starRingEnd ℂ (sunPolyakovLoop N U y)))
    (sunFreePolyakovTwoPtInf Nτ N βt βs x y)
  linarith

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
