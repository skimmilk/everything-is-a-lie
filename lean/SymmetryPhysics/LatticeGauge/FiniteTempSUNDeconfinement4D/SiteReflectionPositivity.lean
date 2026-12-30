/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.SmallBetaAdjacency
import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.TorusSymmetries

/-!
# Site-Plane Reflection Positivity on `S¹_{N_τ} × (ZMod (2 * M))³`

Establishes exact site-plane Osterwalder–Schrader reflection positivity (`siteRP_nonneg`) and the
associated Cauchy–Schwarz inequality (`siteRP_cauchy_schwarz`) along all three spatial axes
`a : Fin 3` for the 4D finite-temperature continuous `SU(N)` anisotropic Wilson measure on the
even periodic 3-torus `S¹_{N_τ} × (ZMod (2 * M))³` (`M ≥ 1`, `N_τ ≥ 1`, arbitrary `β_t, β_s ∈ ℝ`).
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal
open SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
open MeasureTheory
open scoped BigOperators Real Classical

noncomputable section

private lemma siteReflectLink_invol {Nτ L : ℕ} (a : Fin 3) (e : TorusLink Nτ L) :
    siteReflectLink a (siteReflectLink a e) = e := (siteReflectLink a).left_inv e

private lemma siteReflectPlaq_invol {Nτ L : ℕ} (a : Fin 3) (p : TorusPlaq Nτ L) :
    siteReflectPlaq a (siteReflectPlaq a p) = p := (siteReflectPlaq a).left_inv p

private lemma sunTorusPlaqHol_eq_on_links {Nτ L N : ℕ} (p : TorusPlaq Nτ L)
    (U V : SUNTorusConfig Nτ L N) (h : ∀ e ∈ torusPlaqLinks p, U e = V e) :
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

private lemma prod_invol_split {α : Type*} [Fintype α] [DecidableEq α]
    (r : α ≃ α) (hInvol : ∀ p, r (r p) = p)
    (B P : α → Prop) [DecidablePred B] [DecidablePred P]
    (hFix : ∀ p, B p → r p = p)
    (hNotBP : ∀ p, P p → ¬ B p)
    (hSwap : ∀ p, ¬ B p → (P p ↔ ¬ P (r p)))
    (w : α → ℝ) :
    (∏ p : α, w p) =
      (∏ p ∈ (Finset.univ : Finset α).filter B, w p) *
      (∏ p ∈ (Finset.univ : Finset α).filter P, w p) *
      (∏ p ∈ (Finset.univ : Finset α).filter P, w (r p)) := by
  let Pb := (Finset.univ : Finset α).filter B
  let Pp := (Finset.univ : Finset α).filter P
  let Pm := Pp.image r
  have hPart : ∀ p : α, (p ∈ Pb ∧ p ∉ Pp ∧ p ∉ Pm) ∨ (p ∈ Pp ∧ p ∉ Pb ∧ p ∉ Pm) ∨
      (p ∈ Pm ∧ p ∉ Pb ∧ p ∉ Pp) := fun p => by
    by_cases hb : B p
    · left; refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩,
        fun hp => hNotBP p (Finset.mem_filter.mp hp).2 hb, fun hm => ?_⟩
      rcases Finset.mem_image.mp hm with ⟨q, hq, hqp⟩
      have hqb : B q := by
        have hq' := congrArg r hqp; rw [hInvol, hFix p hb] at hq'; exact hq' ▸ hb
      exact hNotBP q (Finset.mem_filter.mp hq).2 hqb
    · by_cases hp : P p
      · right; left; refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩,
          fun h => hb (Finset.mem_filter.mp h).2, fun hm => ?_⟩
        rcases Finset.mem_image.mp hm with ⟨q, hq, hqp⟩
        have hq' : r p = q := by rw [← hqp, hInvol]
        exact ((hSwap p hb).mp hp) (hq' ▸ (Finset.mem_filter.mp hq).2)
      · right; right
        have hrp : P (r p) := not_not.mp fun h => hp ((hSwap p hb).mpr h)
        exact ⟨Finset.mem_image.mpr ⟨r p, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrp⟩, hInvol p⟩,
          fun h => hb (Finset.mem_filter.mp h).2, fun h => hp (Finset.mem_filter.mp h).2⟩
  have hU : (Finset.univ : Finset α) = Pb ∪ (Pp ∪ Pm) := by
    ext p; simp only [Finset.mem_univ, Finset.mem_union, true_iff]
    rcases hPart p with ⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨h, _, _⟩ <;> [ exact Or.inl h; exact Or.inr (Or.inl h); exact Or.inr (Or.inr h) ]
  have hD1 : Disjoint Pb (Pp ∪ Pm) := Finset.disjoint_left.mpr fun p h1 h2 => by
    rcases hPart p with ⟨_, hnp, hnm⟩ | ⟨_, hnb, _⟩ | ⟨_, hnb, _⟩
    · rcases Finset.mem_union.mp h2 with hp | hm <;> [ exact hnp hp; exact hnm hm ]
    · exact hnb h1
    · exact hnb h1
  have hD2 : Disjoint Pp Pm := Finset.disjoint_left.mpr fun p h1 h2 => by
    rcases hPart p with ⟨_, hnp, _⟩ | ⟨_, _, hnm⟩ | ⟨_, _, hnp⟩ <;> [ exact hnp h1; exact hnm h2; exact hnp h1 ]
  rw [show (∏ p : α, w p) = ∏ p ∈ Pb ∪ (Pp ∪ Pm), w p from by rw [← hU],
    Finset.prod_union hD1, Finset.prod_union hD2, ← mul_assoc]
  congr 1; exact Finset.prod_image fun _ _ _ _ h => r.injective h

/-- Exact three-way factorization of the 4D anisotropic Wilson Boltzmann weight across the
site-plane reflection hyperplanes `{x_a = 0} ∪ {x_a = M}` (zero crossing plaquettes). -/
lemma sunTorusAnisoWeight_siteReflect_split {Nτ M N : ℕ} [NeZero Nτ] [NeZero (2 * M)] (hM : 1 ≤ M) (a : Fin 3)
    (βt βs : ℝ) (U : SUNTorusConfig Nτ (2 * M) N) :
    sunTorusAnisoWeight N βt βs U =
      (∏ p ∈ (Finset.univ : Finset (TorusPlaq Nτ (2 * M))).filter (plaqOnReflectPlane a),
        linkWeight N (torusPlaqBeta βt βs p) (sunTorusPlaqHol U p)) *
      (∏ p ∈ (Finset.univ : Finset (TorusPlaq Nτ (2 * M))).filter (plaqInOpenPosHalf a),
        linkWeight N (torusPlaqBeta βt βs p) (sunTorusPlaqHol U p)) *
      (∏ p ∈ (Finset.univ : Finset (TorusPlaq Nτ (2 * M))).filter (plaqInOpenPosHalf a),
        linkWeight N (torusPlaqBeta βt βs p) (sunTorusPlaqHol (siteReflectConfig a U) p)) := by
  have hPswap : ∀ q : TorusPlaq Nτ (2 * M), ¬ plaqOnReflectPlane a q →
      (plaqInOpenPosHalf a q ↔ ¬ plaqInOpenPosHalf a (siteReflectPlaq a q)) := fun q hnq => by
    cases q with
    | temp t x i =>
      by_cases hi : i = a
      · subst hi; simp only [plaqInOpenPosHalf, siteReflectPlaq, Equiv.coe_fn_mk, ↓reduceIte,
          reflectSite1, stepTorus, Function.update_self]
        have := zmod_neg_add_one_val_2M hM (x i); omega
      · simp only [plaqOnReflectPlane, plaqInOpenPosHalf, siteReflectPlaq, Equiv.coe_fn_mk, hi,
          ↓reduceIte, ne_eq, not_false_eq_true, true_and, reflectSite1, Function.update_self] at hnq ⊢
        rcases zmod_neg_val_2M hM (x a) with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, _, h3, h4⟩ <;> omega
    | space t x pl =>
      by_cases h12 : pl.dir1 = a ∨ pl.dir2 = a
      · simp only [plaqInOpenPosHalf, siteReflectPlaq, Equiv.coe_fn_mk, h12, ↓reduceIte,
          reflectSite1, stepTorus, Function.update_self]
        have := zmod_neg_add_one_val_2M hM (x a); omega
      · push Not at h12
        simp only [plaqOnReflectPlane, plaqInOpenPosHalf, siteReflectPlaq, Equiv.coe_fn_mk,
          h12.1, h12.2, or_self, ↓reduceIte, ne_eq, not_false_eq_true, true_and, reflectSite1,
          Function.update_self] at hnq ⊢
        rcases zmod_neg_val_2M hM (x a) with ⟨_, h2⟩ | ⟨_, h2⟩ | ⟨h1, h2, h3, _⟩ | ⟨h1, _, h3, h4⟩ <;> omega
  have hPfix : ∀ q : TorusPlaq Nτ (2 * M), plaqOnReflectPlane a q → siteReflectPlaq a q = q := fun q hq => by
    have hneg : ∀ u : ZMod (2 * M), u.val = 0 ∨ u.val = M → -u = u := fun u hu => by
      rcases zmod_neg_val_2M hM u with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨_, h2, _, _⟩ | ⟨h1, _, _, _⟩
      · exact ZMod.val_injective (2 * M) (by omega)
      · exact ZMod.val_injective (2 * M) (by omega)
      · omega
      · omega
    cases q with
    | temp t x i =>
      rcases hq with ⟨hia, hx⟩
      simp only [siteReflectPlaq, Equiv.coe_fn_mk, hia, ↓reduceIte, TorusPlaq.temp.injEq, true_and, and_true]
      funext j; unfold reflectSite1; by_cases hj : j = a
      · subst hj; simp [hneg _ hx]
      · simp [hj]
    | space t x pl =>
      rcases hq with ⟨h1, h2, hx⟩
      simp only [siteReflectPlaq, Equiv.coe_fn_mk, h1, h2, or_self, ↓reduceIte, TorusPlaq.space.injEq, true_and, and_true]
      funext j; unfold reflectSite1; by_cases hj : j = a
      · subst hj; simp [hneg _ hx]
      · simp [hj]
  have hNotOnOfPos : ∀ q : TorusPlaq Nτ (2 * M), plaqInOpenPosHalf a q → ¬ plaqOnReflectPlane a q := fun q hq hb => by
    cases q with
    | temp t x i => rcases hb with ⟨hi, h | h⟩ <;> simp [plaqInOpenPosHalf, hi, h] at hq
    | space t x pl => rcases hb with ⟨h1, h2, h | h⟩ <;> simp [plaqInOpenPosHalf, h1, h2, h] at hq
  unfold sunTorusAnisoWeight
  rw [prod_invol_split (siteReflectPlaq a) (siteReflectPlaq_invol a)
    (plaqOnReflectPlane a) (plaqInOpenPosHalf a) hPfix hNotOnOfPos hPswap]
  congr 1
  exact Finset.prod_congr rfl fun p _ => (linkWeight_siteReflectPlaq a βt βs U p).symm

/-- **Exact Site-Plane Reflection Positivity on `S¹_{N_τ} × (ZMod (2 * M))³`:**
for every `N_τ ≥ 1`, `M ≥ 1`, `N : ℕ`, axis `a : Fin 3`, arbitrary couplings `β_t, β_s ∈ ℝ`,
and every bounded measurable observable `F` depending only on links in the closed positive half
`0 ≤ x_a ≤ M`, `0 ≤ 𝔼_{per}[F · (F ∘ siteReflectConfig a)]`. -/
theorem siteRP_nonneg {Nτ M N : ℕ} [NeZero Nτ] (hM : 1 ≤ M) (a : Fin 3) (βt βs : ℝ)
    {F : SUNTorusConfig Nτ (2 * M) N → ℝ} (hFm : Measurable F) {B : ℝ} (hFb : ∀ U, |F U| ≤ B)
    (hFsup : ∀ U V, (∀ e, linkInClosedPosHalf a e → U e = V e) → F U = F V) :
    haveI : NeZero (2 * M) := ⟨by omega⟩
    0 ≤ sunPerExpectR Nτ (2 * M) N βt βs (fun U => F U * F (siteReflectConfig a U)) := by
  have : NeZero (2 * M) := ⟨by omega⟩
  unfold sunPerExpectR
  refine div_nonneg ?_ (sunPerZ_pos Nτ (2 * M) N βt βs).le
  let E_b : TorusLink Nτ (2 * M) → Prop := linkOnReflectPlane a
  let E_p : TorusLink Nτ (2 * M) → Prop := linkInOpenPosHalf a
  let E_m : TorusLink Nτ (2 * M) → Prop := fun e => ¬ linkInClosedPosHalf a e
  have hDisj : ∀ e, (E_b e ∧ ¬ E_p e ∧ ¬ E_m e) ∨ (E_p e ∧ ¬ E_b e ∧ ¬ E_m e) ∨ (E_m e ∧ ¬ E_b e ∧ ¬ E_p e) := fun e => by
    by_cases hb : E_b e
    · left; refine ⟨hb, fun hp => hp.2 hb, fun hm => hm ?_⟩
      cases e with
      | time _ x => rcases hb with h | h <;> simp [linkInClosedPosHalf, h]
      | space _ x i => rcases hb with ⟨hi, h | h⟩ <;> simp [linkInClosedPosHalf, hi, h]
    · by_cases hp : linkInClosedPosHalf a e
      · right; left; exact ⟨⟨hp, hb⟩, hb, not_not.mpr hp⟩
      · right; right; exact ⟨hp, hb, fun h => hp h.1⟩
  let refPos : { e // E_p e } ≃ { e // E_m e } :=
    { toFun := fun ⟨e, he⟩ => ⟨siteReflectLink a e, (siteReflectLink_swaps_halves hM a e he.2).mp he⟩
      invFun := fun ⟨e, he⟩ => ⟨siteReflectLink a e, by
        have hnb : ¬ E_b e := fun hb => by
          rcases hDisj e with ⟨_, _, hnm⟩ | ⟨_, hnb', _⟩ | ⟨_, hnb', _⟩
          · exact hnm he
          · exact hnb' hb
          · exact hnb' hb
        have hnb' : ¬ E_b (siteReflectLink a e) := fun hb => by
          have := siteReflectLink_fixed_on_plane hM a hb
          rw [siteReflectLink_invol] at this
          exact hnb (this ▸ hb)
        exact (siteReflectLink_swaps_halves hM a (siteReflectLink a e) hnb').mpr
          (by rw [siteReflectLink_invol]; exact he)⟩
      left_inv := fun ⟨e, _⟩ => Subtype.ext ((siteReflectLink a).left_inv e)
      right_inv := fun ⟨e, _⟩ => Subtype.ext ((siteReflectLink a).right_inv e) }
  let invFlag : TorusLink Nτ (2 * M) → Bool := fun e =>
    match e with | .time _ _ => false | .space _ _ i => decide (i = a)
  have hInvRefl : ∀ e, invFlag (siteReflectLink a e) = invFlag e := fun e => by
    cases e with
    | time _ _ => rfl
    | space _ _ i => by_cases h : i = a <;> simp [invFlag, siteReflectLink, h]
  have hSR_val : ∀ (U : SUNTorusConfig Nτ (2 * M) N) (e : TorusLink Nτ (2 * M)),
      siteReflectConfig a U e = if invFlag e then (U (siteReflectLink a e))⁻¹ else U (siteReflectLink a e) :=
    fun U e => by
      cases e with
      | time _ _ => rfl
      | space _ _ i => by_cases h : i = a <;> simp [invFlag, siteReflectConfig_apply, siteReflectLink, h]
  let merge : ({ e // E_b e } → CompactSU N) × ({ e // E_p e } → CompactSU N) × ({ e // E_p e } → CompactSU N) →
      SUNTorusConfig Nτ (2 * M) N := fun ⟨Ub, Up, Um⟩ e =>
    if hb : E_b e then Ub ⟨e, hb⟩
    else if hp : E_p e then Up ⟨e, hp⟩
    else
      let e' : { l // E_p l } := refPos.symm ⟨e, by
        rcases hDisj e with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
        · exact (hb h1).elim
        · exact (hp h1).elim
        · exact h1⟩
      if invFlag e then (Um e')⁻¹ else Um e'
  let split : SUNTorusConfig Nτ (2 * M) N →
      ({ e // E_b e } → CompactSU N) × ({ e // E_p e } → CompactSU N) × ({ e // E_p e } → CompactSU N) :=
    fun U =>
      (fun e => U e.1, fun e => U e.1, fun e => siteReflectConfig a U e.1)
  have hLeft : ∀ U, merge (split U) = U := fun U => funext fun e => by
    dsimp only [merge, split]
    by_cases hb : E_b e
    · simp [hb]
    · by_cases hp : E_p e
      · simp [hb, hp]
      · simp only [dif_neg hb, dif_neg hp]
        have h1 : (refPos.symm ⟨e, by
            rcases hDisj e with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
            · exact (hb h1).elim
            · exact (hp h1).elim
            · exact h1⟩).1 = siteReflectLink a e := rfl
        rw [h1, hSR_val, hInvRefl, siteReflectLink_invol]
        by_cases hi : invFlag e = true <;> simp [hi]
  have hRight : ∀ z, split (merge z) = z := fun ⟨Ub, Up, Um⟩ => by
    refine Prod.ext (funext fun ⟨e, he⟩ => by simp [split, merge, he])
      (Prod.ext (funext fun ⟨e, he⟩ => by
        have hnb : ¬ E_b e := he.2
        change merge (Ub, Up, Um) e = Up ⟨e, he⟩
        simp only [merge, dif_neg hnb, dif_pos he]) (funext fun ⟨e, he⟩ => ?_))
    have hme : E_m (siteReflectLink a e) := (refPos ⟨e, he⟩).2
    have hnb : ¬ E_b (siteReflectLink a e) := by
      rcases hDisj (siteReflectLink a e) with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h2, _⟩
      · exact (h1 hme).elim
      · exact (h1 hme).elim
      · exact h2
    have hnp : ¬ E_p (siteReflectLink a e) := by
      rcases hDisj (siteReflectLink a e) with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, h2⟩
      · exact (h1 hme).elim
      · exact (h1 hme).elim
      · exact h2
    have hsym : refPos.symm ⟨siteReflectLink a e, hme⟩ = ⟨e, he⟩ := refPos.left_inv ⟨e, he⟩
    dsimp only [split]; rw [hSR_val]; dsimp only [merge]
    rw [dif_neg hnb, dif_neg hnp, hInvRefl, hsym]
    by_cases hi : invFlag e = true <;> simp [hi]
  let μb := Measure.pi fun _ : { e // E_b e } => suNHaarMeasure N
  let μp := Measure.pi fun _ : { e // E_p e } => suNHaarMeasure N
  let me : SUNTorusConfig Nτ (2 * M) N ≃ᵐ
      ({ e // E_b e } → CompactSU N) × ({ e // E_p e } → CompactSU N) × ({ e // E_p e } → CompactSU N) :=
    { toFun := split
      invFun := merge
      left_inv := hLeft
      right_inv := hRight
      measurable_toFun :=
        (measurable_pi_lambda _ fun e => measurable_pi_apply e.1).prodMk
          ((measurable_pi_lambda _ fun e => measurable_pi_apply e.1).prodMk
            (measurable_pi_lambda _ fun e => (measurable_pi_apply e.1).comp (siteReflectConfig a).measurable))
      measurable_invFun := measurable_pi_lambda _ fun e => by
        show Measurable fun z : ({ l // E_b l } → CompactSU N) × ({ l // E_p l } → CompactSU N) × ({ l // E_p l } → CompactSU N) => merge z e
        by_cases hb : E_b e
        · simp only [merge, dif_pos hb]; exact (measurable_pi_apply (⟨e, hb⟩ : { l // E_b l })).comp measurable_fst
        · by_cases hp : E_p e
          · simp only [merge, dif_neg hb, dif_pos hp]; exact (measurable_pi_apply (⟨e, hp⟩ : { l // E_p l })).comp (measurable_fst.comp measurable_snd)
          · simp only [merge, dif_neg hb, dif_neg hp]
            by_cases hi : invFlag e = true
            · simp only [hi, ↓reduceIte]
              exact continuous_inv.measurable.comp ((measurable_pi_apply _).comp (measurable_snd.comp measurable_snd))
            · simp only [hi, Bool.false_eq_true, ↓reduceIte]
              exact (measurable_pi_apply _).comp (measurable_snd.comp measurable_snd) }
  have hmp : MeasurePreserving me.symm (μb.prod (μp.prod μp)) (μSUNTorus Nτ (2 * M) N) := by
    refine ⟨me.symm.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply me.symm.measurable (MeasurableSet.univ_pi hs)]
    let sb : { e // E_b e } → Set (CompactSU N) := fun e => s e.1
    let sp : { e // E_p e } → Set (CompactSU N) := fun e => s e.1
    let sm : { e // E_p e } → Set (CompactSU N) := fun e =>
      if invFlag e.1 then Inv.inv ⁻¹' s (refPos e).1 else s (refPos e).1
    have hpre : me.symm ⁻¹' (Set.univ.pi s) =
        (Set.univ.pi sb) ×ˢ ((Set.univ.pi sp) ×ˢ (Set.univ.pi sm)) := by
      ext ⟨Ub, Up, Um⟩; simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ_pi, sb, sp, sm]
      constructor
      · intro h; refine ⟨fun e => by simpa [me, merge, e.2] using h e.1,
          fun e => by
            have hnb : ¬ E_b e.1 := e.2.2
            have h1 : me.symm (Ub, Up, Um) e.1 = Up e := by
              change merge (Ub, Up, Um) e.1 = Up e
              simp only [merge, dif_neg hnb, dif_pos e.2]
            simpa [h1] using h e.1, fun e => ?_⟩
        have hme := (refPos e).2
        have hnb : ¬ E_b (refPos e).1 := by
          rcases hDisj (refPos e).1 with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨_, h2, _⟩
          · exact (h1 hme).elim
          · exact (h1 hme).elim
          · exact h2
        have hnp : ¬ E_p (refPos e).1 := by
          rcases hDisj (refPos e).1 with ⟨_, _, h1⟩ | ⟨_, _, h1⟩ | ⟨_, _, h2⟩
          · exact (h1 hme).elim
          · exact (h1 hme).elim
          · exact h2
        have h3 : merge (Ub, Up, Um) (refPos e).1 ∈ s (refPos e).1 := h (refPos e).1
        have hsym : refPos.symm ⟨(refPos e).1, hme⟩ = e := refPos.left_inv e
        simp only [merge, dif_neg hnb, dif_neg hnp, hsym] at h3
        have hif : invFlag (refPos e).1 = invFlag e.1 := hInvRefl e.1
        rw [hif] at h3
        by_cases hi : invFlag e.1 = true <;> simpa [hi] using h3
      · rintro ⟨hb', hp', hm'⟩ e
        change merge (Ub, Up, Um) e ∈ s e
        by_cases hb : E_b e
        · simp only [merge, dif_pos hb]; exact hb' ⟨e, hb⟩
        · by_cases hp : E_p e
          · simp only [merge, dif_neg hb, dif_pos hp]; exact hp' ⟨e, hp⟩
          · have hme : E_m e := by
              rcases hDisj e with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
              · exact (hb h1).elim
              · exact (hp h1).elim
              · exact h1
            have h3 := hm' (refPos.symm ⟨e, hme⟩)
            have h4 : (refPos (refPos.symm ⟨e, hme⟩)).1 = e := congrArg Subtype.val (refPos.apply_symm_apply _)
            have hif : invFlag (refPos.symm ⟨e, hme⟩).1 = invFlag e := by
              rw [← hInvRefl]; exact congrArg invFlag h4
            simp only [merge, dif_neg hb, dif_neg hp]
            rw [h4, hif] at h3
            by_cases hi : invFlag e = true <;> simpa [hi] using h3
    rw [hpre, Measure.prod_prod, Measure.prod_prod, Measure.pi_pi, Measure.pi_pi, Measure.pi_pi]
    have hsm : ∀ e : { e // E_p e }, suNHaarMeasure N (sm e) = suNHaarMeasure N (s (refPos e).1) := fun e => by
      dsimp only [sm]; split_ifs
      · exact (measurePreserving_inv_suN N).measure_preimage (hs _).nullMeasurableSet
      · rfl
    simp_rw [hsm]
    have hpart : (Finset.univ : Finset (TorusLink Nτ (2 * M))) =
        Finset.univ.filter E_b ∪ (Finset.univ.filter E_p ∪ Finset.univ.filter E_m) := by
      ext e; simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and, true_iff]
      rcases hDisj e with ⟨h1, _, _⟩ | ⟨h1, _, _⟩ | ⟨h1, _, _⟩
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
    have hD1 : Disjoint (Finset.univ.filter E_b) (Finset.univ.filter E_p ∪ Finset.univ.filter E_m) :=
      Finset.disjoint_left.mpr fun e h1 h2 => by
        rcases Finset.mem_union.mp h2 with h2 | h2
        · exact (Finset.mem_filter.mp h2).2.2 (Finset.mem_filter.mp h1).2
        · rcases hDisj e with ⟨_, _, hnm⟩ | ⟨_, hnb, _⟩ | ⟨_, hnb, _⟩
          · exact hnm (Finset.mem_filter.mp h2).2
          · exact hnb (Finset.mem_filter.mp h1).2
          · exact hnb (Finset.mem_filter.mp h1).2
    have hD2 : Disjoint (Finset.univ.filter E_p) (Finset.univ.filter E_m) :=
      Finset.disjoint_left.mpr fun e h1 h2 => (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2.1
    conv_rhs => rw [hpart, Finset.prod_union hD1, Finset.prod_union hD2]
    congr 1
    · exact (Finset.prod_subtype (Finset.univ.filter E_b) (p := E_b) (fun _ => by simp)
        fun e => suNHaarMeasure N (s e)).symm
    · congr 1
      · exact (Finset.prod_subtype (Finset.univ.filter E_p) (p := E_p) (fun _ => by simp)
          fun e => suNHaarMeasure N (s e)).symm
      · rw [Equiv.prod_comp refPos (fun e : { l // E_m l } => suNHaarMeasure N (s e.1))]
        exact (Finset.prod_subtype (Finset.univ.filter E_m) (p := E_m) (fun _ => by simp)
          fun e => suNHaarMeasure N (s e)).symm
  let Pb := (Finset.univ : Finset (TorusPlaq Nτ (2 * M))).filter (plaqOnReflectPlane a)
  let Pp := (Finset.univ : Finset (TorusPlaq Nτ (2 * M))).filter (plaqInOpenPosHalf a)
  let gPos : ({ e // E_b e } → CompactSU N) → ({ e // E_p e } → CompactSU N) → ℝ := fun Ub Up =>
    F (merge (Ub, Up, fun _ => 1)) *
      ∏ p ∈ Pp, linkWeight N (torusPlaqBeta βt βs p) (sunTorusPlaqHol (merge (Ub, Up, fun _ => 1)) p)
  let wb : ({ e // E_b e } → CompactSU N) → ℝ := fun Ub =>
    ∏ p ∈ Pb, linkWeight N (torusPlaqBeta βt βs p) (sunTorusPlaqHol (merge (Ub, fun _ => 1, fun _ => 1)) p)
  have hReflectSwap : ∀ Ub Up Um, siteReflectConfig a (merge (Ub, Up, Um)) = merge (Ub, Um, Up) := fun Ub Up Um => by
    apply me.injective; change split (siteReflectConfig a (merge (Ub, Up, Um))) = split (merge (Ub, Um, Up))
    rw [hRight (Ub, Um, Up)]; refine Prod.ext (funext fun ⟨e, he⟩ => ?_)
      (Prod.ext (funext fun ⟨e, he⟩ => ?_) (funext fun ⟨e, he⟩ => ?_))
    · have hfix := siteReflectLink_fixed_on_plane hM a he
      have hU : siteReflectConfig a (merge (Ub, Up, Um)) e = merge (Ub, Up, Um) e := by
        cases e with
        | time t x =>
          have hx : reflectSite1 a x = x := by simpa [siteReflectLink] using hfix
          simp [siteReflectConfig_apply, hx]
        | space t x i =>
          rcases he with ⟨hia, _⟩
          have hx : reflectSite1 a x = x := by simpa [siteReflectLink, hia] using hfix
          simp [siteReflectConfig_apply, hia, hx]
      simp [split, hU, merge, he]
    · have h2 := congrArg (fun z => z.2.2 ⟨e, he⟩) (hRight (Ub, Up, Um))
      simpa [split] using h2
    · change siteReflectConfig a (siteReflectConfig a (merge (Ub, Up, Um))) e = Up ⟨e, he⟩
      rw [siteReflectConfig_invol]
      have hnb : ¬ E_b e := he.2
      simp only [merge, dif_neg hnb, dif_pos he]
  have hPlaqInClosedPos : ∀ p ∈ Pp, ∀ e ∈ torusPlaqLinks p, linkInClosedPosHalf a e := fun p hp e he => by
    have hp' := (Finset.mem_filter.mp hp).2
    have hstep : ∀ (x : TorusSite (2 * M)), (x a).val < M → (stepTorus x a a).val ≤ M := fun x hx => by
      have h1 : (1 : ZMod (2 * M)).val = 1 := by rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
      simp only [stepTorus, Function.update_self, ZMod.val_add, h1]
      rw [Nat.mod_eq_of_lt (by omega)]; omega
    cases p with
    | temp t x i =>
      simp only [torusPlaqLinks, Finset.mem_insert, Finset.mem_singleton] at he
      by_cases hi : i = a
      · subst hi; simp only [plaqInOpenPosHalf, ↓reduceIte] at hp'
        rcases he with rfl | rfl | rfl | rfl
        · exact hp'.le
        · simp [linkInClosedPosHalf, hp']
        · exact hstep x hp'
        · simp [linkInClosedPosHalf, hp']
      · simp only [plaqInOpenPosHalf, hi, ↓reduceIte] at hp'
        rcases he with rfl | rfl | rfl | rfl <;> simp [linkInClosedPosHalf, hi, stepTorus, Ne.symm hi, hp'.2.le]
    | space t x pl =>
      simp only [torusPlaqLinks, Finset.mem_insert, Finset.mem_singleton] at he
      by_cases h1 : pl.dir1 = a
      · have h2 : pl.dir2 ≠ a := by cases pl <;> simp [SpatialPlane.dir1, SpatialPlane.dir2] at h1 ⊢ <;> omega
        simp only [plaqInOpenPosHalf, h1, true_or, ↓reduceIte] at hp'
        rcases he with rfl | rfl | rfl | rfl
        · simp [linkInClosedPosHalf, h1, hp']
        · simp [linkInClosedPosHalf, h2, h1, hstep x hp']
        · simp [linkInClosedPosHalf, h1, stepTorus, h2.symm, hp']
        · simp [linkInClosedPosHalf, h2, hp'.le]
      · by_cases h2 : pl.dir2 = a
        · simp only [plaqInOpenPosHalf, h2, or_true, ↓reduceIte] at hp'
          rcases he with rfl | rfl | rfl | rfl
          · simp [linkInClosedPosHalf, h1, hp'.le]
          · simp [linkInClosedPosHalf, h2, stepTorus, Ne.symm h1, hp']
          · simp [linkInClosedPosHalf, h1, h2, hstep x hp']
          · simp [linkInClosedPosHalf, h2, hp']
        · simp only [plaqInOpenPosHalf, h1, h2, or_self, ↓reduceIte] at hp'
          rcases he with rfl | rfl | rfl | rfl <;>
            simp [linkInClosedPosHalf, h1, h2, stepTorus, Ne.symm h1, Ne.symm h2, hp'.2.le]
  have hPlaqOnPlane : ∀ p ∈ Pb, ∀ e ∈ torusPlaqLinks p, E_b e := fun p hp e he => by
    have hp' := (Finset.mem_filter.mp hp).2
    cases p with
    | temp t x i =>
      rcases hp' with ⟨hi, hx⟩
      simp only [torusPlaqLinks, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;>
        simp only [E_b, linkOnReflectPlane, hi, ne_eq, not_false_eq_true, true_and, stepTorus,
          Function.update_of_ne (Ne.symm hi), hx]
    | space t x pl =>
      rcases hp' with ⟨h1, h2, hx⟩
      simp only [torusPlaqLinks, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;>
        simp only [E_b, linkOnReflectPlane, h1, h2, ne_eq, not_false_eq_true, true_and, stepTorus,
          Function.update_of_ne (Ne.symm h1), Function.update_of_ne (Ne.symm h2), hx]
  have hFactor : ∀ Ub Up Um,
      sunTorusAnisoWeight N βt βs (merge (Ub, Up, Um)) *
        (F (merge (Ub, Up, Um)) * F (siteReflectConfig a (merge (Ub, Up, Um)))) =
        wb Ub * (gPos Ub Up * gPos Ub Um) := fun Ub Up Um => by
    rw [sunTorusAnisoWeight_siteReflect_split hM a βt βs, hReflectSwap]
    have hEqClose : ∀ (V₁ V₂ : _), ∀ e, linkInClosedPosHalf a e →
        merge (Ub, V₁, V₂) e = merge (Ub, V₁, fun _ => 1) e := fun V₁ V₂ e he => by
      by_cases hb : E_b e
      · simp [merge, hb]
      · simp [merge, hb, show E_p e from ⟨he, hb⟩]
    have hEqPlane : ∀ (V₁ V₂ : _), ∀ e, E_b e →
        merge (Ub, V₁, V₂) e = merge (Ub, fun _ => 1, fun _ => 1) e := fun V₁ V₂ e he => by
      simp [merge, he]
    have hF1 : F (merge (Ub, Up, Um)) = F (merge (Ub, Up, fun _ => 1)) := hFsup _ _ (hEqClose Up Um)
    have hF2 : F (merge (Ub, Um, Up)) = F (merge (Ub, Um, fun _ => 1)) := hFsup _ _ (hEqClose Um Up)
    have hWb : ∏ p ∈ Pb, linkWeight N (torusPlaqBeta βt βs p) (sunTorusPlaqHol (merge (Ub, Up, Um)) p) = wb Ub :=
      Finset.prod_congr rfl fun p hp => congrArg (linkWeight N _)
        (sunTorusPlaqHol_eq_on_links p _ _ fun e he => hEqPlane Up Um e (hPlaqOnPlane p hp e he))
    have hWp : ∀ V₁ V₂,
        ∏ p ∈ Pp, linkWeight N (torusPlaqBeta βt βs p) (sunTorusPlaqHol (merge (Ub, V₁, V₂)) p) =
          ∏ p ∈ Pp, linkWeight N (torusPlaqBeta βt βs p) (sunTorusPlaqHol (merge (Ub, V₁, fun _ => 1)) p) :=
      fun V₁ V₂ => Finset.prod_congr rfl fun p hp => congrArg (linkWeight N _)
        (sunTorusPlaqHol_eq_on_links p _ _ fun e he => hEqClose V₁ V₂ e (hPlaqInClosedPos p hp e he))
    rw [hWb, hWp Up Um, hWp Um Up, hF1, hF2]; dsimp only [gPos]; ring
  rw [← hmp.integral_comp' (g := fun U => sunTorusAnisoWeight N βt βs U * (F U * F (siteReflectConfig a U)))]
  have hInt : Integrable (fun z : ({ e // E_b e } → CompactSU N) × ({ e // E_p e } → CompactSU N) × ({ e // E_p e } → CompactSU N) =>
      wb z.1 * (gPos z.1 z.2.1 * gPos z.1 z.2.2)) (μb.prod (μp.prod μp)) := by
    have hMeas : Measurable (fun z : ({ e // E_b e } → CompactSU N) × ({ e // E_p e } → CompactSU N) × ({ e // E_p e } → CompactSU N) =>
        wb z.1 * (gPos z.1 z.2.1 * gPos z.1 z.2.2)) := by
      have hEq : (fun z : ({ e // E_b e } → CompactSU N) × ({ e // E_p e } → CompactSU N) × ({ e // E_p e } → CompactSU N) =>
            wb z.1 * (gPos z.1 z.2.1 * gPos z.1 z.2.2)) =
          fun z => sunTorusAnisoWeight N βt βs (me.symm z) * (F (me.symm z) * F (siteReflectConfig a (me.symm z))) :=
        funext fun ⟨Ub, Up, Um⟩ => (hFactor Ub Up Um).symm
      rw [hEq]
      exact ((continuous_sunTorusAnisoWeight N βt βs).measurable.comp me.symm.measurable).mul
        ((hFm.comp me.symm.measurable).mul (hFm.comp ((siteReflectConfig a).measurable.comp me.symm.measurable)))
    obtain ⟨Wmax, hWmax⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_sunTorusAnisoWeight (Nτ := Nτ) (L := 2 * M) N βt βs).continuousOn
    refine Integrable.of_bound hMeas.aestronglyMeasurable (max Wmax 0 * (max B 0) ^ 2)
      (Filter.Eventually.of_forall fun ⟨Ub, Up, Um⟩ => ?_)
    rw [← hFactor Ub Up Um, Real.norm_eq_abs, abs_mul, abs_mul, sq]
    have h1 : |sunTorusAnisoWeight N βt βs (merge (Ub, Up, Um))| ≤ max Wmax 0 :=
      (show |sunTorusAnisoWeight N βt βs (merge (Ub, Up, Um))| ≤ Wmax by
        simpa [Real.norm_eq_abs] using hWmax _ (Set.mem_univ _)).trans (le_max_left _ _)
    exact mul_le_mul h1
      (mul_le_mul ((hFb _).trans (le_max_left _ _)) ((hFb _).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _))
      (by positivity) (le_max_right _ _)
  rw [show (∫ z, sunTorusAnisoWeight N βt βs (me.symm z) *
        (F (me.symm z) * F (siteReflectConfig a (me.symm z))) ∂(μb.prod (μp.prod μp))) =
      ∫ z, wb z.1 * (gPos z.1 z.2.1 * gPos z.1 z.2.2) ∂(μb.prod (μp.prod μp)) from
    integral_congr_ae (Filter.Eventually.of_forall fun ⟨Ub, Up, Um⟩ => hFactor Ub Up Um),
    integral_prod _ hInt]
  refine integral_nonneg fun Ub => ?_
  change 0 ≤ ∫ y : ({ e // E_p e } → CompactSU N) × ({ e // E_p e } → CompactSU N),
      wb Ub * (gPos Ub y.1 * gPos Ub y.2) ∂(μp.prod μp)
  rw [integral_const_mul, integral_prod_mul (f := gPos Ub) (g := gPos Ub)]
  exact mul_nonneg (Finset.prod_nonneg fun _ _ => (linkWeight_pos _ _ _).le) (mul_self_nonneg _)

/-- **Site-Plane Reflection-Positivity Cauchy–Schwarz Inequality:**
for all bounded measurable `F, G` supported in the closed positive half `0 ≤ x_a ≤ M`,
`𝔼[F · (G ∘ r_a)]² ≤ 𝔼[F · (F ∘ r_a)] · 𝔼[G · (G ∘ r_a)]`. -/
theorem siteRP_cauchy_schwarz {Nτ M N : ℕ} [NeZero Nτ] (hM : 1 ≤ M) (a : Fin 3) (βt βs : ℝ)
    {F G : SUNTorusConfig Nτ (2 * M) N → ℝ} (hFm : Measurable F) (hGm : Measurable G)
    {BF BG : ℝ} (hFb : ∀ U, |F U| ≤ BF) (hGb : ∀ U, |G U| ≤ BG)
    (hFsup : ∀ U V, (∀ e, linkInClosedPosHalf a e → U e = V e) → F U = F V)
    (hGsup : ∀ U V, (∀ e, linkInClosedPosHalf a e → U e = V e) → G U = G V) :
    haveI : NeZero (2 * M) := ⟨by omega⟩
    (sunPerExpectR Nτ (2 * M) N βt βs (fun U => F U * G (siteReflectConfig a U))) ^ 2 ≤
      sunPerExpectR Nτ (2 * M) N βt βs (fun U => F U * F (siteReflectConfig a U)) *
      sunPerExpectR Nτ (2 * M) N βt βs (fun U => G U * G (siteReflectConfig a U)) := by
  have : NeZero (2 * M) := ⟨by omega⟩
  set A := sunPerExpectR Nτ (2 * M) N βt βs (fun U => F U * F (siteReflectConfig a U))
  set B := sunPerExpectR Nτ (2 * M) N βt βs (fun U => F U * G (siteReflectConfig a U))
  set C := sunPerExpectR Nτ (2 * M) N βt βs (fun U => G U * G (siteReflectConfig a U))
  have hSym : sunPerExpectR Nτ (2 * M) N βt βs (fun U => G U * F (siteReflectConfig a U)) = B := by
    unfold B sunPerExpectR; congr 1
    rw [← (mp_siteReflectConfig (Nτ := Nτ) (L := 2 * M) (N := N) a).integral_comp'
      (g := fun U => sunTorusAnisoWeight N βt βs U * (F U * G (siteReflectConfig a U)))]
    refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
    dsimp only; rw [sunTorusAnisoWeight_siteReflect, siteReflectConfig_invol]; ring
  have hQuad : ∀ t : ℝ, 0 ≤ A + 2 * t * B + t ^ 2 * C := fun t => by
    have hnn := siteRP_nonneg hM a βt βs (F := fun U => F U + t * G U)
      (hFm.add (measurable_const.mul hGm)) (B := max BF 0 + |t| * max BG 0)
      (fun U => (abs_add_le _ _).trans (add_le_add ((hFb U).trans (le_max_left _ _))
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left ((hGb U).trans (le_max_left _ _)) (abs_nonneg _))))
      (fun U V h => by rw [hFsup U V h, hGsup U V h])
    obtain ⟨Wmax, hWmax⟩ := isCompact_univ.exists_bound_of_continuousOn
      (continuous_sunTorusAnisoWeight (Nτ := Nτ) (L := 2 * M) N βt βs).continuousOn
    have hInt : ∀ (H₁ H₂ : SUNTorusConfig Nτ (2 * M) N → ℝ), Measurable H₁ → Measurable H₂ →
        (∃ M₁, ∀ U, |H₁ U| ≤ M₁) → (∃ M₂, ∀ U, |H₂ U| ≤ M₂) →
        Integrable (fun U => sunTorusAnisoWeight N βt βs U * (H₁ U * H₂ (siteReflectConfig a U))) (μSUNTorus Nτ (2 * M) N) :=
      fun H₁ H₂ hm1 hm2 ⟨M₁, h1⟩ ⟨M₂, h2⟩ =>
        Integrable.of_bound
          (((continuous_sunTorusAnisoWeight N βt βs).measurable).mul
            (hm1.mul (hm2.comp (siteReflectConfig a).measurable))).aestronglyMeasurable
          (max Wmax 0 * (max M₁ 0 * max M₂ 0))
          (Filter.Eventually.of_forall fun U => by
            rw [Real.norm_eq_abs, abs_mul, abs_mul]
            have hW : |sunTorusAnisoWeight N βt βs U| ≤ max Wmax 0 :=
              le_trans (by simpa [Real.norm_eq_abs] using hWmax U (Set.mem_univ _)) (le_max_left _ _)
            exact mul_le_mul hW
              (mul_le_mul ((h1 U).trans (le_max_left _ _)) ((h2 _).trans (le_max_left _ _)) (abs_nonneg _) (le_max_right _ _))
              (by positivity) (le_max_right _ _))
    have hIntFF := hInt F F hFm hFm ⟨BF, hFb⟩ ⟨BF, hFb⟩
    have hIntFG := hInt F G hFm hGm ⟨BF, hFb⟩ ⟨BG, hGb⟩
    have hIntGF := hInt G F hGm hFm ⟨BG, hGb⟩ ⟨BF, hFb⟩
    have hIntGG := hInt G G hGm hGm ⟨BG, hGb⟩ ⟨BG, hGb⟩
    have hExp : sunPerExpectR Nτ (2 * M) N βt βs
        (fun U => (F U + t * G U) * (F (siteReflectConfig a U) + t * G (siteReflectConfig a U))) =
        A + 2 * t * B + t ^ 2 * C := by
      let fFF := fun U => sunTorusAnisoWeight N βt βs U * (F U * F (siteReflectConfig a U))
      let fFG := fun U => t * (sunTorusAnisoWeight N βt βs U * (F U * G (siteReflectConfig a U)))
      let fGF := fun U => t * (sunTorusAnisoWeight N βt βs U * (G U * F (siteReflectConfig a U)))
      let fGG := fun U => t ^ 2 * (sunTorusAnisoWeight N βt βs U * (G U * G (siteReflectConfig a U)))
      unfold sunPerExpectR
      rw [show (fun U => sunTorusAnisoWeight N βt βs U *
            ((F U + t * G U) * (F (siteReflectConfig a U) + t * G (siteReflectConfig a U)))) =
          fun U => (fFF U + fFG U) + (fGF U + fGG U) from funext fun U => by dsimp only [fFF, fFG, fGF, fGG]; ring]
      have h1 := integral_add (hIntFF.add (hIntFG.const_mul t)) ((hIntGF.const_mul t).add (hIntGG.const_mul (t ^ 2)))
      have h2 := integral_add hIntFF (hIntFG.const_mul t)
      have h3 := integral_add (hIntGF.const_mul t) (hIntGG.const_mul (t ^ 2))
      simp only [Pi.add_apply] at h1 h2 h3
      change (∫ U, (fFF U + fFG U) + (fGF U + fGG U) ∂(μSUNTorus Nτ (2 * M) N)) / sunPerZ Nτ (2 * M) N βt βs = _
      rw [h1, h2, h3]; simp only [integral_const_mul]
      have hZ : sunPerZ Nτ (2 * M) N βt βs ≠ 0 := (sunPerZ_pos Nτ (2 * M) N βt βs).ne'
      have hGF := hSym; simp only [A, B, C, sunPerExpectR] at hGF ⊢; field_simp [hZ] at hGF ⊢; rw [hGF]; ring
    rwa [hExp] at hnn
  by_cases hC : C = 0
  · have hB0 : B = 0 := by
      by_contra hBne; have h1 := hQuad (-(A + 1) / (2 * B)); rw [hC, mul_zero, add_zero] at h1
      have h2 : 2 * (-(A + 1) / (2 * B)) * B = -(A + 1) := by field_simp [hBne]
      linarith
    rw [hB0, hC]; norm_num
  · have hCpos : 0 < C := lt_of_le_of_ne (siteRP_nonneg hM a βt βs hGm hGb hGsup) (Ne.symm hC)
    have h1 := hQuad (-B / C)
    rw [show A + 2 * (-B / C) * B + (-B / C) ^ 2 * C = (A * C - B ^ 2) / C by field_simp [hCpos.ne']; ring] at h1
    have h3 : 0 ≤ A * C - B ^ 2 := by have := mul_nonneg h1 hCpos.le; rwa [div_mul_cancel₀ _ hCpos.ne'] at this
    linarith

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
