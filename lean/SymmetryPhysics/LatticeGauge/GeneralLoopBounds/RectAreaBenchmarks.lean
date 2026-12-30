/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.GeneralLoopBounds.MinimalSpanningArea

/-!
# Exact Minimal Spanning-Surface Areas & Loop Lengths for Rectangular Wilson Loops

Evaluates `minSpanAreaZ2`, `minSpanAreaZ4`, support cardinality, and `ℓ¹` current length on
rectangular Wilson loops in `ℤ⁴`:

1. `minSpanAreaZ2_rectChainZ2`: `minSpanAreaZ2 (rectChainZ2 v₀ R T) = R * T`.
2. `minSpanAreaZ4_rectCurrentZ4`: `minSpanAreaZ4 (rectCurrentZ4 v₀ q R T) = q.natAbs * R * T`.
3. `card_support_rectChainZ2`: `(rectChainZ2 v₀ R T).1.support.card = 2 * (R + T)` (`1 ≤ R, T`).
4. `l1NormCurrent_rectCurrentZ4`: `l1NormCurrent (rectCurrentZ4 v₀ q R T).1 = q.natAbs * (2 * R + 2 * T)` (`1 ≤ R, T`).
-/

namespace SymmetryPhysics.LatticeGauge.GeneralLoopBounds

open scoped BigOperators
open SymmetryPhysics.LatticeGauge.Z2D4Thermo SymmetryPhysics.LatticeGauge.Z2D4Bulk
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

noncomputable section

/-- Exact minimal spanning-surface area of the `(0, 1)`-plane `R × T` rectangle in `ℤ₂`:
`minSpanAreaZ2 (rectChainZ2 v₀ R T) = R * T`. -/
theorem minSpanAreaZ2_rectChainZ2 (v₀ : SiteZ4) (R T : ℕ) :
    minSpanAreaZ2 (rectChainZ2 v₀ R T) = R * T := by
  have hB_rect : ∀ e : LinkZ4, boundaryZ4 (rectPlaqAtZ4 v₀ R T) e = (rectChainZ2 v₀ R T).1 e := fun e => by
    have hInj : Set.InjOn (fun xy : Fin R × Fin T => ((⟨(0, 1), by decide⟩, rectSiteZ4 v₀ xy.1.1 xy.2.1) : PlaqZ4))
        (Finset.univ : Finset (Fin R × Fin T)) := fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hEq => by
      have hs := congrArg Prod.snd hEq; have h0 := congrFun hs 0; have h1 := congrFun hs 1
      simp [rectSiteZ4] at h0 h1; exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
    rw [boundaryZ4, rectPlaqAtZ4, Finset.sum_image (fun x hx y hy h => hInj hx hy h)]
    unfold rectChainZ2; rw [AddSubgroup.val_finsetSum, Finsupp.finsetSum_apply]
    refine Finset.sum_congr rfl fun ab _ => ?_
    have hSite : rectSiteZ4 v₀ ab.1.1 ab.2.1 = fun ρ =>
        if ρ = 0 then v₀ 0 + (ab.1.1 : ℤ) else if ρ = 1 then v₀ 1 + (ab.2.1 : ℤ) else v₀ ρ := by
      funext ρ; fin_cases ρ <;> rfl
    rw [hSite]; exact (plaqChainZ2Raw_apply _ e).symm
  have hLe : minSpanAreaZ2 (rectChainZ2 v₀ R T) ≤ R * T :=
    (minSpanAreaZ2_le hB_rect).trans (Finset.card_image_le.trans (by simp))
  refine le_antisymm hLe ?_
  obtain ⟨S, hS, hCard⟩ := exists_min_spanning_surface_Z2 (rectChainZ2 v₀ R T)
  rw [← hCard]
  have hHit : ∀ ab : Fin R × Fin T, ∃ p ∈ S, p.1 = ⟨(0, 1), by decide⟩ ∧
      p.2 0 = v₀ 0 + (ab.1.1 : ℤ) ∧ p.2 1 = v₀ 1 + (ab.2.1 : ℤ) := by
    intro ⟨a, b⟩
    let f : LinkZ4 → ZMod 2 := fun e =>
      if e.1 = 0 ∧ e.2 0 = v₀ 0 + (a.1 : ℤ) ∧ e.2 1 ≤ v₀ 1 + (b.1 : ℤ) then 1 else 0
    have hSumPlaq : ∀ p : PlaqZ4, (∑ e ∈ plaqEdgesZ4 p, f e) =
        if p.1 = ⟨(0, 1), by decide⟩ ∧ p.2 0 = v₀ 0 + (a.1 : ℤ) ∧ p.2 1 = v₀ 1 + (b.1 : ℤ) then 1 else 0 := fun p => by
      rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, x⟩
      have hne : μ ≠ ν := ne_of_lt hlt
      have hD : ∀ {c d : Fin 4} {u w : SiteZ4}, c ≠ d → (c, u) ≠ (d, w) := fun h hEq => h (congrArg Prod.fst hEq)
      have h13 : (μ, x) ≠ (μ, stepZ4 x ν) := fun h => (stepZ4_ne_self x ν).symm (congrArg Prod.snd h)
      have h24 : (ν, stepZ4 x μ) ≠ (ν, x) := fun h => stepZ4_ne_self x μ (congrArg Prod.snd h)
      unfold plaqEdgesZ4
      rw [Finset.sum_insert (by simp [hD hne, h13]), Finset.sum_insert (by simp [hD hne.symm, h24]),
          Finset.sum_insert (by simp [hD hne]), Finset.sum_singleton]
      fin_cases μ <;> fin_cases ν <;> dsimp only at hlt ⊢ <;>
        try (exfalso; revert hlt; decide)
      · simp only [f, stepZ4]
        by_cases hx0 : x 0 = v₀ 0 + (a.1 : ℤ)
        · rcases lt_trichotomy (x 1) (v₀ 1 + (b.1 : ℤ)) with h1 | h2 | h3
          · simp [hx0, h1.le, show x 1 + 1 ≤ v₀ 1 + (b.1 : ℤ) by omega, h1.ne, zmod2_add_self]
          · simp [hx0, h2]
          · simp [hx0, show ¬ x 1 ≤ v₀ 1 + (b.1 : ℤ) by omega, show ¬ x 1 + 1 ≤ v₀ 1 + (b.1 : ℤ) by omega, h3.ne']
        · simp [hx0]
      all_goals
        simp only [f, stepZ4]
        try simp [zmod2_add_self]
    have hPair : ∀ Tset : Finset PlaqZ4, (∑ p ∈ Tset, ∑ e ∈ plaqEdgesZ4 p, f e) =
        ∑ e ∈ Tset.biUnion plaqEdgesZ4, boundaryZ4 Tset e * f e := fun Tset => by
      have h1 : (∑ p ∈ Tset, ∑ e ∈ plaqEdgesZ4 p, f e) =
          ∑ p ∈ Tset, ∑ e ∈ Tset.biUnion plaqEdgesZ4, (if e ∈ plaqEdgesZ4 p then (1 : ZMod 2) else 0) * f e :=
        Finset.sum_congr rfl fun p hp => by
          rw [← Finset.sum_subset (Finset.subset_biUnion_of_mem plaqEdgesZ4 hp) (fun e _ he => by simp [he])]
          exact Finset.sum_congr rfl fun e he => by simp [he]
      rw [h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun e _ => by rw [boundaryZ4, Finset.sum_mul]
    have hEqS : (∑ p ∈ S, ∑ e ∈ plaqEdgesZ4 p, f e) = ∑ p ∈ rectPlaqAtZ4 v₀ R T, ∑ e ∈ plaqEdgesZ4 p, f e := by
      let U := S.biUnion plaqEdgesZ4 ∪ (rectPlaqAtZ4 v₀ R T).biUnion plaqEdgesZ4
      have hLift : ∀ Tset : Finset PlaqZ4, Tset.biUnion plaqEdgesZ4 ⊆ U →
          (∑ e ∈ Tset.biUnion plaqEdgesZ4, boundaryZ4 Tset e * f e) = ∑ e ∈ U, boundaryZ4 Tset e * f e := fun Tset hSub =>
        Finset.sum_subset hSub fun e _ he => by
          have h0 : boundaryZ4 Tset e = 0 := Finset.sum_eq_zero fun p hp => by
            simp [show e ∉ plaqEdgesZ4 p from fun hpe => he (Finset.mem_biUnion.mpr ⟨p, hp, hpe⟩)]
          rw [h0, zero_mul]
      rw [hPair S, hPair (rectPlaqAtZ4 v₀ R T), hLift S Finset.subset_union_left,
        hLift (rectPlaqAtZ4 v₀ R T) Finset.subset_union_right]
      exact Finset.sum_congr rfl fun e _ => by rw [hS e, hB_rect e]
    simp_rw [hSumPlaq] at hEqS
    have hRHS1 : (∑ p ∈ rectPlaqAtZ4 v₀ R T,
        if p.1 = ⟨(0, 1), by decide⟩ ∧ p.2 0 = v₀ 0 + (a.1 : ℤ) ∧ p.2 1 = v₀ 1 + (b.1 : ℤ) then (1 : ZMod 2) else 0) = 1 := by
      let p₀ : PlaqZ4 := (⟨(0, 1), by decide⟩, rectSiteZ4 v₀ a.1 b.1)
      have hp₀ : p₀ ∈ rectPlaqAtZ4 v₀ R T := Finset.mem_image.mpr ⟨(a, b), Finset.mem_univ _, rfl⟩
      rw [Finset.sum_eq_single p₀]
      · simp [p₀, rectSiteZ4]
      · intro p hp hne; refine if_neg fun h => hne ?_
        rcases Finset.mem_image.mp hp with ⟨⟨a', b'⟩, _, rfl⟩
        simp only [rectSiteZ4] at h
        have ha' : a'.1 = a.1 := by omega
        have hb' : b'.1 = b.1 := by omega
        simp [p₀, ha', hb']
      · intro h; exact absurd hp₀ h
    rw [hRHS1] at hEqS
    by_contra hNo; push Not at hNo
    have hLHS0 : (∑ p ∈ S, if p.1 = ⟨(0, 1), by decide⟩ ∧ p.2 0 = v₀ 0 + (a.1 : ℤ) ∧ p.2 1 = v₀ 1 + (b.1 : ℤ) then (1 : ZMod 2) else 0) = 0 :=
      Finset.sum_eq_zero fun p hp => if_neg fun h => hNo p hp h.1 h.2.1 h.2.2
    rw [hLHS0] at hEqS; exact zero_ne_one hEqS
  choose g hg using hHit
  have hInj : Set.InjOn g (Finset.univ : Finset (Fin R × Fin T)) := fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hEq => by
    have h1 := hg (a₁, b₁); have h2 := hg (a₂, b₂); rw [hEq] at h1
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  simpa [Fintype.card_prod] using Finset.card_le_card_of_injOn g (fun ab _ => (hg ab).1) hInj

/-- Exact minimal spanning-surface `ℓ¹` area of the `(0, 3)`-plane `R × T` rectangle of charge `q`:
`minSpanAreaZ4 (rectCurrentZ4 v₀ q R T) = q.natAbs * R * T`. -/
theorem minSpanAreaZ4_rectCurrentZ4 (v₀ : SiteZ4) (q : ℤ) (R T : ℕ) :
    minSpanAreaZ4 (rectCurrentZ4 v₀ q R T) = q.natAbs * R * T := by
  let rectS : Current2Z4 := ∑ ab : Fin R × Fin T,
    Finsupp.single ((⟨(0, 3), by decide⟩, fun ρ =>
      if ρ = 0 then v₀ 0 + (ab.1.1 : ℤ) else if ρ = 3 then v₀ 3 + (ab.2.1 : ℤ) else v₀ ρ) : PlaqZ4) q
  have hB : boundaryCurrent2Z4 rectS = (rectCurrentZ4 v₀ q R T).1 := by
    unfold rectS rectCurrentZ4; rw [map_sum]
    simp only [boundaryCurrent2Z4_single, AddSubgroup.coe_zsmul, AddSubgroup.val_finsetSum, Finset.smul_sum]
    rfl
  have hAreaRect : l1AreaCurrent2 rectS ≤ q.natAbs * R * T := by
    have hTri : ∀ (s : Finset (Fin R × Fin T)),
        l1AreaCurrent2 (∑ ab ∈ s, Finsupp.single ((⟨(0, 3), by decide⟩, fun ρ =>
          if ρ = 0 then v₀ 0 + (ab.1.1 : ℤ) else if ρ = 3 then v₀ 3 + (ab.2.1 : ℤ) else v₀ ρ) : PlaqZ4) q) ≤
        s.card * q.natAbs := fun s => by
      induction s using Finset.induction_on with
      | empty => simp [l1AreaCurrent2]
      | insert ab s hab ih =>
        rw [Finset.sum_insert hab, Finset.card_insert_of_notMem hab]
        have hSubA : ∀ x y : Current2Z4, l1AreaCurrent2 (x + y) ≤ l1AreaCurrent2 x + l1AreaCurrent2 y := fun x y => by
          unfold l1AreaCurrent2
          have h1 := (Finset.sum_le_sum_of_subset (Finsupp.support_add (g₁ := x) (g₂ := y))).trans
            (Finset.sum_le_sum fun p _ => Int.natAbs_add_le (x p) (y p))
          rw [Finset.sum_add_distrib,
            ← Finset.sum_subset Finset.subset_union_left (fun p _ hp => by simp [Finsupp.notMem_support_iff.mp hp]),
            ← Finset.sum_subset Finset.subset_union_right (fun p _ hp => by simp [Finsupp.notMem_support_iff.mp hp])] at h1
          exact h1
        have hSing : l1AreaCurrent2 (Finsupp.single ((⟨(0, 3), by decide⟩, fun ρ =>
            if ρ = 0 then v₀ 0 + (ab.1.1 : ℤ) else if ρ = 3 then v₀ 3 + (ab.2.1 : ℤ) else v₀ ρ) : PlaqZ4) q) ≤ q.natAbs := by
          unfold l1AreaCurrent2
          exact (Finset.sum_le_sum_of_subset Finsupp.support_single_subset).trans (by simp)
        exact (hSubA _ _).trans (by nlinarith)
    have := hTri Finset.univ; simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at this
    calc l1AreaCurrent2 rectS ≤ R * T * q.natAbs := this
      _ = q.natAbs * R * T := by ring
  refine le_antisymm ((minSpanAreaZ4_le hB).trans hAreaRect) ?_
  obtain ⟨S, hS, hArea⟩ := exists_min_spanning_current2_Z4 (rectCurrentZ4 v₀ q R T)
  rw [← hArea]
  let fiber : Fin R × Fin T → Finset PlaqZ4 := fun ab =>
    S.support.filter fun p => p.1 = ⟨(0, 3), by decide⟩ ∧
      p.2 0 = v₀ 0 + (ab.1.1 : ℤ) ∧ p.2 3 = v₀ 3 + (ab.2.1 : ℤ)
  have hFiberGe : ∀ ab : Fin R × Fin T, q.natAbs ≤ ∑ p ∈ fiber ab, (S p).natAbs := by
    intro ⟨a, b⟩
    let f : LinkZ4 → ℤ := fun e =>
      if e.1 = 0 ∧ e.2 0 = v₀ 0 + (a.1 : ℤ) ∧ e.2 3 ≤ v₀ 3 + (b.1 : ℤ) then 1 else 0
    have hPlaqPair : ∀ p : PlaqZ4, (∑ e ∈ (plaqCurrentRaw p).support, plaqCurrentRaw p e * f e) =
        if p.1 = ⟨(0, 3), by decide⟩ ∧ p.2 0 = v₀ 0 + (a.1 : ℤ) ∧ p.2 3 = v₀ 3 + (b.1 : ℤ) then 1 else 0 := fun p => by
      rcases p with ⟨⟨⟨μ, ν⟩, hlt⟩, x⟩
      have hSub : (plaqCurrentRaw (⟨(μ, ν), hlt⟩, x)).support ⊆ plaqEdgesZ4 (⟨(μ, ν), hlt⟩, x) := fun e he => by
        have hne := Finsupp.mem_support_iff.mp he; unfold plaqCurrentRaw at hne
        simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply] at hne
        unfold plaqEdgesZ4; simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hNot; push Not at hNot; simp [hNot.1.symm, hNot.2.1.symm, hNot.2.2.1.symm, hNot.2.2.2.symm] at hne
      rw [Finset.sum_subset hSub (fun e _ he => by simp [Finsupp.notMem_support_iff.mp he])]
      have hne : μ ≠ ν := ne_of_lt hlt
      have hD : ∀ {c d : Fin 4} {u w : SiteZ4}, c ≠ d → (c, u) ≠ (d, w) := fun h hEq => h (congrArg Prod.fst hEq)
      have h13 : (μ, x) ≠ (μ, stepZ4 x ν) := fun h => (stepZ4_ne_self x ν).symm (congrArg Prod.snd h)
      have h24 : (ν, stepZ4 x μ) ≠ (ν, x) := fun h => stepZ4_ne_self x μ (congrArg Prod.snd h)
      unfold plaqEdgesZ4
      rw [Finset.sum_insert (by simp [hD hne, h13]), Finset.sum_insert (by simp [hD hne.symm, h24]),
          Finset.sum_insert (by simp [hD hne]), Finset.sum_singleton]
      simp only [plaqCurrentRaw, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply,
        hD hne, hD hne.symm, h13, h13.symm, h24, h24.symm, ↓reduceIte, add_zero, sub_zero, zero_add, zero_sub]
      fin_cases μ <;> fin_cases ν <;>
        first
        | (exfalso; exact absurd hlt (by decide))
        | dsimp only
      · simp [f, stepZ4]; split_ifs <;> ring
      · simp [f, stepZ4]; split_ifs <;> ring
      · simp only [f, stepZ4]
        by_cases hx0 : x 0 = v₀ 0 + (a.1 : ℤ)
        · rcases lt_trichotomy (x 3) (v₀ 3 + (b.1 : ℤ)) with h1 | h2 | h3
          · simp [hx0, h1.le, show x 3 + 1 ≤ v₀ 3 + (b.1 : ℤ) by omega, h1.ne]
          · simp [hx0, h2]
          · simp [hx0, show ¬ x 3 ≤ v₀ 3 + (b.1 : ℤ) by omega, show ¬ x 3 + 1 ≤ v₀ 3 + (b.1 : ℤ) by omega, h3.ne']
        · simp [hx0]
      all_goals simp [f]
    have hDot : ∀ K : Current2Z4,
        (∑ p ∈ K.support, K p * (if p.1 = ⟨(0, 3), by decide⟩ ∧ p.2 0 = v₀ 0 + (a.1 : ℤ) ∧ p.2 3 = v₀ 3 + (b.1 : ℤ) then 1 else 0)) =
        ∑ e ∈ (boundaryCurrent2Z4 K).support, boundaryCurrent2Z4 K e * f e := fun K => by
      let U := K.support.biUnion (fun p => (plaqCurrentRaw p).support)
      have hSubB : (boundaryCurrent2Z4 K).support ⊆ U := fun e he => by
        have hne := Finsupp.mem_support_iff.mp he; rw [boundaryCurrent2Z4_apply] at hne
        obtain ⟨p, hp, hneP⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        exact Finset.mem_biUnion.mpr ⟨p, hp, Finsupp.mem_support_iff.mpr (right_ne_zero_of_mul hneP)⟩
      rw [Finset.sum_subset hSubB (fun e _ he => by simp [Finsupp.notMem_support_iff.mp he])]
      simp_rw [← hPlaqPair, Finset.mul_sum]
      calc ∑ p ∈ K.support, ∑ e ∈ (plaqCurrentRaw p).support, K p * (plaqCurrentRaw p e * f e)
          = ∑ p ∈ K.support, ∑ e ∈ U, K p * (plaqCurrentRaw p e * f e) :=
            Finset.sum_congr rfl fun p hp => Finset.sum_subset (Finset.subset_biUnion_of_mem (fun q => (plaqCurrentRaw q).support) hp)
              (fun e _ he => by simp [Finsupp.notMem_support_iff.mp he])
        _ = ∑ e ∈ U, ∑ p ∈ K.support, K p * (plaqCurrentRaw p e * f e) := Finset.sum_comm
        _ = ∑ e ∈ U, boundaryCurrent2Z4 K e * f e := Finset.sum_congr rfl fun e _ => by
            rw [boundaryCurrent2Z4_apply, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
    have hEq : (∑ p ∈ S.support, S p * (if p.1 = ⟨(0, 3), by decide⟩ ∧ p.2 0 = v₀ 0 + (a.1 : ℤ) ∧ p.2 3 = v₀ 3 + (b.1 : ℤ) then 1 else 0)) =
        (∑ p ∈ rectS.support, rectS p * (if p.1 = ⟨(0, 3), by decide⟩ ∧ p.2 0 = v₀ 0 + (a.1 : ℤ) ∧ p.2 3 = v₀ 3 + (b.1 : ℤ) then 1 else 0)) := by
      rw [hDot S, hDot rectS, hS, hB]
    have hLHS : (∑ p ∈ S.support, S p * (if p.1 = ⟨(0, 3), by decide⟩ ∧ p.2 0 = v₀ 0 + (a.1 : ℤ) ∧ p.2 3 = v₀ 3 + (b.1 : ℤ) then 1 else 0)) =
        ∑ p ∈ fiber (a, b), S p := by
      dsimp only [fiber]; rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
    have hRHS : (∑ p ∈ rectS.support, rectS p * (if p.1 = ⟨(0, 3), by decide⟩ ∧ p.2 0 = v₀ 0 + (a.1 : ℤ) ∧ p.2 3 = v₀ 3 + (b.1 : ℤ) then 1 else 0)) = q := by
      let p₀ : PlaqZ4 := (⟨(0, 3), by decide⟩, fun ρ => if ρ = 0 then v₀ 0 + (a.1 : ℤ) else if ρ = 3 then v₀ 3 + (b.1 : ℤ) else v₀ ρ)
      have hVal : rectS p₀ = q := by
        unfold rectS; rw [Finsupp.finsetSum_apply, Finset.sum_eq_single (a, b)]
        · simp [p₀]
        · intro ab' _ hne; refine Finsupp.single_eq_of_ne fun h => hne ?_
          have hs := congrArg Prod.snd h; have h0 := congrFun hs 0; have h3 := congrFun hs 3
          simp [p₀] at h0 h3
          exact Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega))
        · intro h; exact absurd (Finset.mem_univ (a, b)) h
      have hOnly : ∀ p ∈ rectS.support, p.1 = ⟨(0, 3), by decide⟩ ∧ p.2 0 = v₀ 0 + (a.1 : ℤ) ∧ p.2 3 = v₀ 3 + (b.1 : ℤ) → p = p₀ := fun p hp h => by
        have hne := Finsupp.mem_support_iff.mp hp; unfold rectS at hne; rw [Finsupp.finsetSum_apply] at hne
        obtain ⟨⟨a', b'⟩, _, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        rw [Finsupp.single_apply] at hne'
        have hp' : (⟨(0, 3), by decide⟩, fun ρ => if ρ = 0 then v₀ 0 + (a'.1 : ℤ) else if ρ = 3 then v₀ 3 + (b'.1 : ℤ) else v₀ ρ) = p := by
          by_contra hneq; exact hne' (if_neg hneq)
        rw [← hp'] at h ⊢
        have h0 : a'.1 = a.1 := by have := h.2.1; simp at this; omega
        have h3 : b'.1 = b.1 := by have := h.2.2; simp at this; omega
        exact Prod.ext rfl (funext fun ρ => by fin_cases ρ <;> simp [p₀, h0, h3])
      by_cases hp₀ : p₀ ∈ rectS.support
      · rw [Finset.sum_eq_single p₀]
        · simp [p₀, hVal]
        · intro p hp hne; simp [show ¬ (p.1 = ⟨(0, 3), by decide⟩ ∧ p.2 0 = v₀ 0 + (a.1 : ℤ) ∧ p.2 3 = v₀ 3 + (b.1 : ℤ)) from fun h => hne (hOnly p hp h)]
        · intro h; exact absurd hp₀ h
      · have hq0 : q = 0 := by rw [← hVal]; exact Finsupp.notMem_support_iff.mp hp₀
        rw [hq0]; exact Finset.sum_eq_zero fun p hp => by
          have : ¬ (p.1 = ⟨(0, 3), by decide⟩ ∧ p.2 0 = v₀ 0 + (a.1 : ℤ) ∧ p.2 3 = v₀ 3 + (b.1 : ℤ)) := fun h => hp₀ (hOnly p hp h ▸ hp)
          simp [this]
    rw [hLHS, hRHS] at hEq
    rw [← hEq]
    have hNatAbsSum : ∀ (s : Finset PlaqZ4), (∑ p ∈ s, S p).natAbs ≤ ∑ p ∈ s, (S p).natAbs := fun s => by
      induction s using Finset.induction_on with
      | empty => simp
      | insert p s hp ih => rw [Finset.sum_insert hp, Finset.sum_insert hp]; exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)
    exact hNatAbsSum (fiber (a, b))
  have hDisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin R × Fin T)) fiber := fun ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ hne =>
    Finset.disjoint_left.mpr fun p h1 h2 => hne <| by
      have c1 := (Finset.mem_filter.mp h1).2; have c2 := (Finset.mem_filter.mp h2).2
      exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
  calc q.natAbs * R * T = ∑ _ab : Fin R × Fin T, q.natAbs := by simp [Fintype.card_prod]; ring
    _ ≤ ∑ ab : Fin R × Fin T, ∑ p ∈ fiber ab, (S p).natAbs := Finset.sum_le_sum fun ab _ => hFiberGe ab
    _ = ∑ p ∈ (Finset.univ : Finset (Fin R × Fin T)).biUnion fiber, (S p).natAbs := (Finset.sum_biUnion hDisj).symm
    _ ≤ l1AreaCurrent2 S := Finset.sum_le_sum_of_subset (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)

/-- Exact support length of `rectChainZ2 v₀ R T` (`1 ≤ R, T`): `2 * (R + T)`. -/
theorem card_support_rectChainZ2 (v₀ : SiteZ4) {R T : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T) :
    (rectChainZ2 v₀ R T).1.support.card = 2 * (R + T) := by
  let S0b : Finset LinkZ4 := (Finset.univ : Finset (Fin R)).image fun a => (0, rectSiteZ4 v₀ a.1 0)
  let S0t : Finset LinkZ4 := (Finset.univ : Finset (Fin R)).image fun a => (0, rectSiteZ4 v₀ a.1 T)
  let S1l : Finset LinkZ4 := (Finset.univ : Finset (Fin T)).image fun b => (1, rectSiteZ4 v₀ 0 b.1)
  let S1r : Finset LinkZ4 := (Finset.univ : Finset (Fin T)).image fun b => (1, rectSiteZ4 v₀ R b.1)
  have hApply : ∀ e : LinkZ4, (rectChainZ2 v₀ R T).1 e =
      if e ∈ (S0b ∪ S0t) ∪ (S1l ∪ S1r) then 1 else 0 := by
    intro ⟨μ, x⟩
    unfold rectChainZ2; rw [AddSubgroup.val_finsetSum, Finsupp.finsetSum_apply, Fintype.sum_prod_type]
    have hP : ∀ (a : Fin R) (b : Fin T),
        (plaqChainZ2 (⟨(0, 1), by decide⟩, fun ρ =>
          if ρ = 0 then v₀ 0 + (a.1 : ℤ) else if ρ = 1 then v₀ 1 + (b.1 : ℤ) else v₀ ρ)).1 (μ, x) =
        (if μ = 0 ∧ x 0 = v₀ 0 + (a.1 : ℤ) ∧ x 1 = v₀ 1 + (b.1 : ℤ) ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 then 1 else 0) +
        (if μ = 1 ∧ x 0 = v₀ 0 + (a.1 : ℤ) + 1 ∧ x 1 = v₀ 1 + (b.1 : ℤ) ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 then 1 else 0) +
        (if μ = 0 ∧ x 0 = v₀ 0 + (a.1 : ℤ) ∧ x 1 = v₀ 1 + (b.1 : ℤ) + 1 ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 then 1 else 0) +
        (if μ = 1 ∧ x 0 = v₀ 0 + (a.1 : ℤ) ∧ x 1 = v₀ 1 + (b.1 : ℤ) ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 then 1 else 0) := by
      intro a b; change plaqChainZ2Raw _ (μ, x) = _; unfold plaqChainZ2Raw
      simp only [Finsupp.add_apply, Finsupp.single_apply, Prod.mk.injEq]
      have hEqV : ∀ c0 c1 : ℤ,
          (fun ρ : Fin 4 => if ρ = 0 then c0 else if ρ = 1 then c1 else v₀ ρ) = x ↔
          x 0 = c0 ∧ x 1 = c1 ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 := fun c0 c1 =>
        ⟨fun h => ⟨(congrFun h 0).symm, (congrFun h 1).symm, (congrFun h 2).symm, (congrFun h 3).symm⟩,
         fun ⟨h0, h1, h2, h3⟩ => funext fun ρ => by fin_cases ρ <;> simp [h0, h1, h2, h3]⟩
      have hS0 : stepZ4 (fun ρ : Fin 4 => if ρ = 0 then v₀ 0 + (a.1 : ℤ) else if ρ = 1 then v₀ 1 + (b.1 : ℤ) else v₀ ρ) 0 =
          fun ρ => if ρ = 0 then v₀ 0 + (a.1 : ℤ) + 1 else if ρ = 1 then v₀ 1 + (b.1 : ℤ) else v₀ ρ := by
        funext ρ; fin_cases ρ <;> simp [stepZ4]
      have hS1 : stepZ4 (fun ρ : Fin 4 => if ρ = 0 then v₀ 0 + (a.1 : ℤ) else if ρ = 1 then v₀ 1 + (b.1 : ℤ) else v₀ ρ) 1 =
          fun ρ => if ρ = 0 then v₀ 0 + (a.1 : ℤ) else if ρ = 1 then v₀ 1 + (b.1 : ℤ) + 1 else v₀ ρ := by
        funext ρ; fin_cases ρ <;> simp [stepZ4]
      rw [hS0, hS1]; simp only [eq_comm (a := (0 : Fin 4)), eq_comm (a := (1 : Fin 4)), hEqV]
    simp_rw [hP]
    have hTelZ2 : ∀ (n : ℕ) (g : ℕ → ZMod 2), (∑ k : Fin n, (g k.1 + g (k.1 + 1))) = g 0 + g n := fun n g => by
      rw [Fin.sum_univ_eq_sum_range (fun k => g k + g (k + 1))]
      induction n with
      | zero => simp [zmod2_add_self]
      | succ m ih =>
        rw [Finset.sum_range_succ, ih]
        calc g 0 + g m + (g m + g (m + 1)) = g 0 + (g m + g m) + g (m + 1) := by ring
          _ = g 0 + g (m + 1) := by rw [zmod2_add_self, add_zero]
    have hMem0b : ((μ, x) ∈ S0b) ↔ μ = 0 ∧ v₀ 0 ≤ x 0 ∧ x 0 < v₀ 0 + (R : ℤ) ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 := by
      simp only [S0b, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨a, hμ, hv⟩; refine ⟨hμ.symm, ?_, ?_, ?_, ?_, ?_⟩ <;>
          [have := congrFun hv 0; have := congrFun hv 0; have := congrFun hv 1; have := congrFun hv 2; have := congrFun hv 3] <;>
          simp [rectSiteZ4] at this <;> omega
      · rintro ⟨rfl, h0a, h0b, h1, h2, h3⟩
        exact ⟨⟨(x 0 - v₀ 0).toNat, by omega⟩, rfl, funext fun ρ => by fin_cases ρ <;> simp [rectSiteZ4, h1, h2, h3]; omega⟩
    have hMem0t : ((μ, x) ∈ S0t) ↔ μ = 0 ∧ v₀ 0 ≤ x 0 ∧ x 0 < v₀ 0 + (R : ℤ) ∧ x 1 = v₀ 1 + (T : ℤ) ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 := by
      simp only [S0t, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨a, hμ, hv⟩; refine ⟨hμ.symm, ?_, ?_, ?_, ?_, ?_⟩ <;>
          [have := congrFun hv 0; have := congrFun hv 0; have := congrFun hv 1; have := congrFun hv 2; have := congrFun hv 3] <;>
          simp [rectSiteZ4] at this <;> omega
      · rintro ⟨rfl, h0a, h0b, h1, h2, h3⟩
        exact ⟨⟨(x 0 - v₀ 0).toNat, by omega⟩, rfl, funext fun ρ => by fin_cases ρ <;> simp [rectSiteZ4, h1, h2, h3]; omega⟩
    have hMem1l : ((μ, x) ∈ S1l) ↔ μ = 1 ∧ x 0 = v₀ 0 ∧ v₀ 1 ≤ x 1 ∧ x 1 < v₀ 1 + (T : ℤ) ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 := by
      simp only [S1l, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨b, hμ, hv⟩; refine ⟨hμ.symm, ?_, ?_, ?_, ?_, ?_⟩ <;>
          [have := congrFun hv 0; have := congrFun hv 1; have := congrFun hv 1; have := congrFun hv 2; have := congrFun hv 3] <;>
          simp [rectSiteZ4] at this <;> omega
      · rintro ⟨rfl, h0, h1a, h1b, h2, h3⟩
        exact ⟨⟨(x 1 - v₀ 1).toNat, by omega⟩, rfl, funext fun ρ => by fin_cases ρ <;> simp [rectSiteZ4, h0, h2, h3]; omega⟩
    have hMem1r : ((μ, x) ∈ S1r) ↔ μ = 1 ∧ x 0 = v₀ 0 + (R : ℤ) ∧ v₀ 1 ≤ x 1 ∧ x 1 < v₀ 1 + (T : ℤ) ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 := by
      simp only [S1r, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
      constructor
      · rintro ⟨b, hμ, hv⟩; refine ⟨hμ.symm, ?_, ?_, ?_, ?_, ?_⟩ <;>
          [have := congrFun hv 0; have := congrFun hv 1; have := congrFun hv 1; have := congrFun hv 2; have := congrFun hv 3] <;>
          simp [rectSiteZ4] at this <;> omega
      · rintro ⟨rfl, h0, h1a, h1b, h2, h3⟩
        exact ⟨⟨(x 1 - v₀ 1).toNat, by omega⟩, rfl, funext fun ρ => by fin_cases ρ <;> simp [rectSiteZ4, h0, h2, h3]; omega⟩
    by_cases h0 : μ = 0
    · subst h0
      simp only [Finset.mem_union, hMem0b, hMem0t, hMem1l, hMem1r, show (0 : Fin 4) ≠ 1 by decide,
        false_and, true_and, or_false, ↓reduceIte, add_zero]
      have hInner : ∀ a : Fin R, (∑ b : Fin T,
          ((if x 0 = v₀ 0 + (a.1 : ℤ) ∧ x 1 = v₀ 1 + (b.1 : ℤ) ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 then (1 : ZMod 2) else 0) +
           (if x 0 = v₀ 0 + (a.1 : ℤ) ∧ x 1 = v₀ 1 + (b.1 : ℤ) + 1 ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 then 1 else 0))) =
          (if x 0 = v₀ 0 + (a.1 : ℤ) ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 then 1 else 0) +
          (if x 0 = v₀ 0 + (a.1 : ℤ) ∧ x 1 = v₀ 1 + (T : ℤ) ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 then 1 else 0) := fun a => by
        simpa [add_assoc] using hTelZ2 T (fun k => if x 0 = v₀ 0 + (a.1 : ℤ) ∧ x 1 = v₀ 1 + (k : ℤ) ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 then 1 else 0)
      simp_rw [hInner]; rw [Finset.sum_add_distrib]
      have hPick : ∀ c1 : ℤ, (∑ a : Fin R, if x 0 = v₀ 0 + (a.1 : ℤ) ∧ x 1 = c1 ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 then (1 : ZMod 2) else 0) =
          if v₀ 0 ≤ x 0 ∧ x 0 < v₀ 0 + (R : ℤ) ∧ x 1 = c1 ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 then 1 else 0 := fun c1 => by
        by_cases hc : v₀ 0 ≤ x 0 ∧ x 0 < v₀ 0 + (R : ℤ) ∧ x 1 = c1 ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3
        · rw [if_pos hc, Finset.sum_eq_single (⟨(x 0 - v₀ 0).toNat, by omega⟩ : Fin R)]
          · simp [hc.2.2]; omega
          · intro a _ ha; exact if_neg fun h => ha (Fin.ext (by have := h.1; dsimp only; omega))
          · intro h; exact absurd (Finset.mem_univ _) h
        · rw [if_neg hc]; exact Finset.sum_eq_zero fun a _ => if_neg fun h => hc ⟨by omega, by omega, h.2⟩
      rw [hPick (v₀ 1), hPick (v₀ 1 + (T : ℤ))]
      by_cases hc1 : v₀ 0 ≤ x 0 ∧ x 0 < v₀ 0 + (R : ℤ) ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3
      · simp [hc1, show T ≠ 0 by omega]
      · by_cases hc2 : v₀ 0 ≤ x 0 ∧ x 0 < v₀ 0 + (R : ℤ) ∧ x 1 = v₀ 1 + (T : ℤ) ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3
        · simp [hc2, show T ≠ 0 by omega]
        · simp [hc1, hc2]
    · by_cases h1 : μ = 1
      · subst h1
        simp only [Finset.mem_union, hMem0b, hMem0t, hMem1l, hMem1r, show (1 : Fin 4) ≠ 0 by decide,
          false_and, true_and, false_or, ↓reduceIte, add_zero, zero_add]
        rw [Finset.sum_comm]
        have hInner : ∀ b : Fin T, (∑ a : Fin R,
            ((if x 0 = v₀ 0 + (a.1 : ℤ) + 1 ∧ x 1 = v₀ 1 + (b.1 : ℤ) ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 then (1 : ZMod 2) else 0) +
             (if x 0 = v₀ 0 + (a.1 : ℤ) ∧ x 1 = v₀ 1 + (b.1 : ℤ) ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 then 1 else 0))) =
            (if x 0 = v₀ 0 ∧ x 1 = v₀ 1 + (b.1 : ℤ) ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 then 1 else 0) +
            (if x 0 = v₀ 0 + (R : ℤ) ∧ x 1 = v₀ 1 + (b.1 : ℤ) ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 then 1 else 0) := fun b => by
          have h := hTelZ2 R (fun k => if x 0 = v₀ 0 + (k : ℤ) ∧ x 1 = v₀ 1 + (b.1 : ℤ) ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 then 1 else 0)
          convert h using 1
          · exact Finset.sum_congr rfl fun a _ => by
              rw [add_comm]
              have hEqA : v₀ 0 + ((a.1 + 1 : ℕ) : ℤ) = v₀ 0 + (a.1 : ℤ) + 1 := by push_cast; ring
              rw [hEqA]
          · simp
        simp_rw [hInner]; rw [Finset.sum_add_distrib]
        have hPick : ∀ c0 : ℤ, (∑ b : Fin T, if x 0 = c0 ∧ x 1 = v₀ 1 + (b.1 : ℤ) ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 then (1 : ZMod 2) else 0) =
            if x 0 = c0 ∧ v₀ 1 ≤ x 1 ∧ x 1 < v₀ 1 + (T : ℤ) ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 then 1 else 0 := fun c0 => by
          by_cases hc : x 0 = c0 ∧ v₀ 1 ≤ x 1 ∧ x 1 < v₀ 1 + (T : ℤ) ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3
          · rw [if_pos hc, Finset.sum_eq_single (⟨(x 1 - v₀ 1).toNat, by omega⟩ : Fin T)]
            · simp [hc.1, hc.2.2.2]; omega
            · intro b _ hb; exact if_neg fun h => hb (Fin.ext (by have := h.2.1; dsimp only; omega))
            · intro h; exact absurd (Finset.mem_univ _) h
          · rw [if_neg hc]; exact Finset.sum_eq_zero fun b _ => if_neg fun h => hc ⟨h.1, by omega, by omega, h.2.2⟩
        rw [hPick (v₀ 0), hPick (v₀ 0 + (R : ℤ))]
        by_cases hc1 : x 0 = v₀ 0 ∧ v₀ 1 ≤ x 1 ∧ x 1 < v₀ 1 + (T : ℤ) ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3
        · simp [hc1, show R ≠ 0 by omega]
        · by_cases hc2 : x 0 = v₀ 0 + (R : ℤ) ∧ v₀ 1 ≤ x 1 ∧ x 1 < v₀ 1 + (T : ℤ) ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3
          · simp [hc2, show R ≠ 0 by omega]
          · simp [hc1, hc2]
      · simp [Finset.mem_union, hMem0b, hMem0t, hMem1l, hMem1r, h0, h1]
  have hSupp : (rectChainZ2 v₀ R T).1.support = (S0b ∪ S0t) ∪ (S1l ∪ S1r) := by
    ext e; rw [Finsupp.mem_support_iff, hApply e]; split_ifs with h
    · exact iff_of_true (by decide) h
    · exact iff_of_false (by decide) h
  have hD0 : Disjoint S0b S0t := Finset.disjoint_left.mpr fun e h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨a1, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨a2, _, hEq⟩
    have := congrFun (congrArg Prod.snd hEq) 1; simp [rectSiteZ4] at this; omega
  have hD1 : Disjoint S1l S1r := Finset.disjoint_left.mpr fun e h1 h2 => by
    rcases Finset.mem_image.mp h1 with ⟨b1, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨b2, _, hEq⟩
    have := congrFun (congrArg Prod.snd hEq) 0; simp [rectSiteZ4] at this; omega
  have hD01 : Disjoint (S0b ∪ S0t) (S1l ∪ S1r) := Finset.disjoint_left.mpr fun e h1 h2 => by
    have he0 : e.1 = 0 := by rcases Finset.mem_union.mp h1 with h | h <;> rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩ <;> rfl
    have he1 : e.1 = 1 := by rcases Finset.mem_union.mp h2 with h | h <;> rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩ <;> rfl
    exact absurd (he0.symm.trans he1) (by decide)
  have hCard0b : S0b.card = R := by
    rw [Finset.card_image_of_injective _ fun a1 a2 h => Fin.ext (by have := congrFun (congrArg Prod.snd h) 0; simp [rectSiteZ4] at this; omega)]; simp
  have hCard0t : S0t.card = R := by
    rw [Finset.card_image_of_injective _ fun a1 a2 h => Fin.ext (by have := congrFun (congrArg Prod.snd h) 0; simp [rectSiteZ4] at this; omega)]; simp
  have hCard1l : S1l.card = T := by
    rw [Finset.card_image_of_injective _ fun b1 b2 h => Fin.ext (by have := congrFun (congrArg Prod.snd h) 1; simp [rectSiteZ4] at this; omega)]; simp
  have hCard1r : S1r.card = T := by
    rw [Finset.card_image_of_injective _ fun b1 b2 h => Fin.ext (by have := congrFun (congrArg Prod.snd h) 1; simp [rectSiteZ4] at this; omega)]; simp
  rw [hSupp, Finset.card_union_of_disjoint hD01, Finset.card_union_of_disjoint hD0,
    Finset.card_union_of_disjoint hD1, hCard0b, hCard0t, hCard1l, hCard1r]; omega

/-- Exact `ℓ¹` length of `rectCurrentZ4 v₀ q R T` (`1 ≤ R, T`): `q.natAbs * (2 * R + 2 * T)`. -/
theorem l1NormCurrent_rectCurrentZ4 (v₀ : SiteZ4) (q : ℤ) {R T : ℕ} (hR : 1 ≤ R) (hT : 1 ≤ T) :
    l1NormCurrent (rectCurrentZ4 v₀ q R T).1 = q.natAbs * (2 * R + 2 * T) := by
  by_cases hq : q = 0
  · subst hq; simp [rectCurrentZ4, l1NormCurrent]
  · let mk0 : ℤ → Fin R → LinkZ4 := fun c3 a => (0, fun ρ => if ρ = 0 then v₀ 0 + (a.1 : ℤ) else if ρ = 3 then c3 else v₀ ρ)
    let mk3 : ℤ → Fin T → LinkZ4 := fun c0 b => (3, fun ρ => if ρ = 0 then c0 else if ρ = 3 then v₀ 3 + (b.1 : ℤ) else v₀ ρ)
    let S0b := (Finset.univ : Finset (Fin R)).image (mk0 (v₀ 3))
    let S0t := (Finset.univ : Finset (Fin R)).image (mk0 (v₀ 3 + (T : ℤ)))
    let S3r := (Finset.univ : Finset (Fin T)).image (mk3 (v₀ 0 + (R : ℤ)))
    let S3l := (Finset.univ : Finset (Fin T)).image (mk3 (v₀ 0))
    have hSupp : (rectCurrentZ4 v₀ q R T).1.support = (S0b ∪ S0t) ∪ (S3r ∪ S3l) := by
      ext ⟨μ, x⟩
      rw [Finsupp.mem_support_iff, rectCurrentZ4_apply v₀ q R T hR hT]
      simp only [Finset.mem_union, S0b, S0t, S3r, S3l, Finset.mem_image, Finset.mem_univ, true_and,
        mk0, mk3, Prod.mk.injEq]
      have hI0 : ∀ c3 : ℤ, (∃ a : Fin R, (0 : Fin 4) = μ ∧ (fun ρ => if ρ = 0 then v₀ 0 + (a.1 : ℤ) else if ρ = 3 then c3 else v₀ ρ) = x) ↔
          μ = 0 ∧ v₀ 0 ≤ x 0 ∧ x 0 < v₀ 0 + (R : ℤ) ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ x 3 = c3 := fun c3 => by
        constructor
        · rintro ⟨a, hμ, hv⟩; refine ⟨hμ.symm, ?_, ?_, ?_, ?_, ?_⟩ <;>
            [have := congrFun hv 0; have := congrFun hv 0; have := congrFun hv 1; have := congrFun hv 2; have := congrFun hv 3] <;>
            simp at this <;> omega
        · rintro ⟨rfl, h0a, h0b, h1, h2, h3⟩; refine ⟨⟨(x 0 - v₀ 0).toNat, by omega⟩, rfl, funext fun ρ => ?_⟩
          fin_cases ρ <;> simp [h1, h2, h3]; omega
      have hI3 : ∀ c0 : ℤ, (∃ b : Fin T, (3 : Fin 4) = μ ∧ (fun ρ => if ρ = 0 then c0 else if ρ = 3 then v₀ 3 + (b.1 : ℤ) else v₀ ρ) = x) ↔
          μ = 3 ∧ x 0 = c0 ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ v₀ 3 ≤ x 3 ∧ x 3 < v₀ 3 + (T : ℤ) := fun c0 => by
        constructor
        · rintro ⟨b, hμ, hv⟩; refine ⟨hμ.symm, ?_, ?_, ?_, ?_, ?_⟩ <;>
            [have := congrFun hv 0; have := congrFun hv 1; have := congrFun hv 2; have := congrFun hv 3; have := congrFun hv 3] <;>
            simp at this <;> omega
        · rintro ⟨rfl, h0, h1, h2, h3a, h3b⟩; refine ⟨⟨(x 3 - v₀ 3).toNat, by omega⟩, rfl, funext fun ρ => ?_⟩
          fin_cases ρ <;> simp [h0, h1, h2]; omega
      rw [hI0, hI0, hI3, hI3]
      by_cases h0 : μ = 0
      · subst h0; simp only [↓reduceIte, show (0 : Fin 4) ≠ 3 by decide, true_and, false_and, or_false]
        by_cases c1 : v₀ 0 ≤ x 0 ∧ x 0 < v₀ 0 + (R : ℤ) ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3
        · simp [hq, c1]
        · by_cases c2 : v₀ 0 ≤ x 0 ∧ x 0 < v₀ 0 + (R : ℤ) ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ x 3 = v₀ 3 + (T : ℤ)
          · simp [hq, c2, show T ≠ 0 by omega]
          · simp [c1, c2]
      · by_cases h3 : μ = 3
        · subst h3; simp only [h0, ↓reduceIte, true_and, false_and, false_or]
          by_cases c1 : x 0 = v₀ 0 + (R : ℤ) ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ v₀ 3 ≤ x 3 ∧ x 3 < v₀ 3 + (T : ℤ)
          · simp [hq, c1]
          · by_cases c2 : x 0 = v₀ 0 ∧ x 1 = v₀ 1 ∧ x 2 = v₀ 2 ∧ v₀ 3 ≤ x 3 ∧ x 3 < v₀ 3 + (T : ℤ)
            · simp [hq, c2, show R ≠ 0 by omega]
            · simp [c1, c2]
        · simp [h0, h3]
    have hVal : ∀ e ∈ (rectCurrentZ4 v₀ q R T).1.support, ((rectCurrentZ4 v₀ q R T).1 e).natAbs = q.natAbs := fun e he => by
      have hne := Finsupp.mem_support_iff.mp he
      rw [rectCurrentZ4_apply v₀ q R T hR hT] at hne ⊢
      split_ifs at hne ⊢ <;> simp_all
    have hD0 : Disjoint S0b S0t := Finset.disjoint_left.mpr fun e h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨a1, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨a2, _, hEq⟩
      have := congrFun (congrArg Prod.snd hEq) 3; simp [mk0] at this; omega
    have hD3 : Disjoint S3r S3l := Finset.disjoint_left.mpr fun e h1 h2 => by
      rcases Finset.mem_image.mp h1 with ⟨b1, _, rfl⟩; rcases Finset.mem_image.mp h2 with ⟨b2, _, hEq⟩
      have := congrFun (congrArg Prod.snd hEq) 0; simp [mk3] at this; omega
    have hD03 : Disjoint (S0b ∪ S0t) (S3r ∪ S3l) := Finset.disjoint_left.mpr fun e h1 h2 => by
      have he0 : e.1 = 0 := by rcases Finset.mem_union.mp h1 with h | h <;> rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩ <;> rfl
      have he3 : e.1 = 3 := by rcases Finset.mem_union.mp h2 with h | h <;> rcases Finset.mem_image.mp h with ⟨_, _, rfl⟩ <;> rfl
      exact absurd (he0.symm.trans he3) (by decide)
    have hC0 : ∀ c3, ((Finset.univ : Finset (Fin R)).image (mk0 c3)).card = R := fun c3 => by
      rw [Finset.card_image_of_injective _ fun a1 a2 h => Fin.ext (by have := congrFun (congrArg Prod.snd h) 0; simp [mk0] at this; omega)]; simp
    have hC3 : ∀ c0, ((Finset.univ : Finset (Fin T)).image (mk3 c0)).card = T := fun c0 => by
      rw [Finset.card_image_of_injective _ fun b1 b2 h => Fin.ext (by have := congrFun (congrArg Prod.snd h) 3; simp [mk3] at this; omega)]; simp
    unfold l1NormCurrent
    rw [Finset.sum_congr rfl hVal, Finset.sum_const, smul_eq_mul, hSupp,
      Finset.card_union_of_disjoint hD03, Finset.card_union_of_disjoint hD0,
      Finset.card_union_of_disjoint hD3, hC0, hC0, hC3, hC3]; ring

end
end SymmetryPhysics.LatticeGauge.GeneralLoopBounds
