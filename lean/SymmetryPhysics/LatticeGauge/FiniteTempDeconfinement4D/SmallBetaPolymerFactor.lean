/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.SmallBetaPolymers

/-!
# Exact Open-Cluster / Closed-Polymer Factorization of `ℤ_N` Character Sums

Establishes the exact bijection `charSum_eq_open_mul_polymerZ` factoring any Gauss-law-constrained
`ℤ_N` character sum into open source clusters times compatible closed surface polymers
(`PolymerCluster.polymerZ`), and its zero-source corollary `charDen_eq_polymerZ`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D

open scoped BigOperators Real
open SymmetryPhysics.LatticeGauge.PolymerCluster

noncomputable section

section Factorization

variable {Plaq Link : Type*} [DecidableEq Plaq]

private def mkSurfFn {N : ℕ} (f : Plaq → ZMod N) (S : Finset Plaq) : SurfPoly Plaq N :=
  S.image fun p => (p, f p)

private def surfValOf {N : ℕ} (γ : SurfPoly Plaq N) (p : Plaq) : ZMod N :=
  ∑ x ∈ γ.filter (fun x => x.1 = p), x.2

/-- **Exact Open-Cluster / Closed-Polymer Factorization Theorem:**
every Gauss-law-constrained character sum factors identically into open clusters touching `P_J`
times `PolymerCluster.polymerZ` on `Λ \ exclPolys nbrs Λ P_J κ₀`. -/
theorem charSum_eq_open_mul_polymerZ {N : ℕ} [NeZero N] (hN : 2 ≤ N) (β : ℝ)
    (nbrs : Plaq → Finset Plaq) (hSymm : ∀ p q, q ∈ nbrs p ↔ p ∈ nbrs q)
    (Lfree : Finset Link) (Pset : Finset Plaq) (inc : Plaq → Link → ℤ)
    (hAdj : ∀ p ∈ Pset, ∀ q ∈ Pset, q ≠ p → (∃ e ∈ Lfree, inc p e ≠ 0 ∧ inc q e ≠ 0) → q ∈ nbrs p)
    (P_J : Finset Plaq) (J : Link → ZMod N)
    (hPJ : ∀ e ∈ Lfree, J e ≠ 0 → ∀ p ∈ Pset, inc p e ≠ 0 → p ∈ P_J) :
    let Λ := closedPolys nbrs Pset Lfree inc N
    (∑ κ ∈ (Finset.univ : Finset ({ p // p ∈ Pset } → ZMod N)).filter
          (fun κ => ∀ e ∈ Lfree, (∑ p : { p // p ∈ Pset }, (inc p.1 e : ZMod N) * κ p) + J e = 0),
        ∏ p : { p // p ∈ Pset }, (znPlaqRatio N β (κ p) : ℂ)) =
    ∑ κ₀ ∈ openClusters nbrs Pset Lfree inc P_J N J,
      surfActivity N β κ₀ *
        polymerZ (surfIncompat nbrs) (surfActivity N β) (Λ \ exclPolys nbrs Λ P_J κ₀) := by
  classical
  intro Λ
  let Ω := (Finset.univ : Finset ({ p // p ∈ Pset } → ZMod N)).filter
    (fun κ => ∀ e ∈ Lfree, (∑ p : { p // p ∈ Pset }, (inc p.1 e : ZMod N) * κ p) + J e = 0)
  let O := openClusters nbrs Pset Lfree inc P_J N J
  let Pairs := O.sigma fun κ₀ => (Λ \ exclPolys nbrs Λ P_J κ₀).powerset.filter (IsCompatible (surfIncompat nbrs))
  let extK (κ : { p // p ∈ Pset } → ZMod N) (p : Plaq) : ZMod N := if h : p ∈ Pset then κ ⟨p, h⟩ else 0
  let suppK (κ : { p // p ∈ Pset } → ZMod N) : Finset Plaq := Pset.filter fun p => extK κ p ≠ 0
  let compK (κ : { p // p ∈ Pset } → ZMod N) (p₀ : Plaq) : Finset Plaq :=
    (suppK κ).filter fun p => Relation.ReflTransGen (adjIn nbrs (suppK κ)) p₀ p
  let openSupp (κ : { p // p ∈ Pset } → ZMod N) : Finset Plaq :=
    (suppK κ).filter fun p => ∃ r ∈ suppK κ, r ∈ P_J ∧ Relation.ReflTransGen (adjIn nbrs (suppK κ)) r p
  let toPair (κ : { p // p ∈ Pset } → ZMod N) :
      Sigma (fun _ : SurfPoly Plaq N => Finset (SurfPoly Plaq N)) :=
    ⟨mkSurfFn (extK κ) (openSupp κ), ((suppK κ) \ openSupp κ).image fun p => mkSurfFn (extK κ) (compK κ p)⟩
  let fromPair (pair : Sigma (fun _ : SurfPoly Plaq N => Finset (SurfPoly Plaq N))) :
      { p // p ∈ Pset } → ZMod N :=
    fun p => surfValOf pair.1 p.1 + ∑ γ ∈ pair.2, surfValOf γ p.1
  have hRHS : (∑ κ₀ ∈ O, surfActivity N β κ₀ *
        polymerZ (surfIncompat nbrs) (surfActivity N β) (Λ \ exclPolys nbrs Λ P_J κ₀)) =
      ∑ pair ∈ Pairs, surfActivity N β pair.1 * ∏ γ ∈ pair.2, surfActivity N β γ := by
    unfold Pairs polymerZ; rw [Finset.sum_sigma]
    exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
  rw [hRHS]
  -- Basic `surfValOf` and `mkSurfFn` lemmas
  have hValValid : ∀ {γ : SurfPoly Plaq N}, IsValidSurf Pset γ → ∀ x ∈ γ, surfValOf γ x.1 = x.2 := by
    intro γ hV x hx; unfold surfValOf
    rw [Finset.sum_eq_single x]
    · intro y hy hne
      have h1 := (Finset.mem_filter.mp hy).2
      exact (hne (Prod.ext h1 (hV.2 y (Finset.mem_filter.mp hy).1 x hx h1))).elim
    · intro hnot; exact (hnot (Finset.mem_filter.mpr ⟨hx, rfl⟩)).elim
  have hValNotMem : ∀ {γ : SurfPoly Plaq N} {p : Plaq}, p ∉ surfSupp γ → surfValOf γ p = 0 := by
    intro γ p hp; unfold surfValOf; refine Finset.sum_eq_zero fun x hx => ?_
    exfalso; exact hp (Finset.mem_image.mpr ⟨x, (Finset.mem_filter.mp hx).1, (Finset.mem_filter.mp hx).2⟩)
  have hRTG_symm : ∀ (S : Finset Plaq) {a b},
      Relation.ReflTransGen (adjIn nbrs S) a b → Relation.ReflTransGen (adjIn nbrs S) b a := by
    intro S a b h; induction h with
    | refl => exact .refl
    | tail _ hbc ih => exact (Relation.ReflTransGen.single ⟨hbc.2.1, hbc.1, (hSymm _ _).mp hbc.2.2⟩).trans ih
  have hMkSupp : ∀ (f : Plaq → ZMod N) (S : Finset Plaq), surfSupp (mkSurfFn f S) = S := fun f S => by
    ext p; simp [surfSupp, mkSurfFn]
  have hMkValid : ∀ (κ : { p // p ∈ Pset } → ZMod N) {S : Finset Plaq}, S ⊆ suppK κ →
      IsValidSurf Pset (mkSurfFn (extK κ) S) := fun κ S hS => by
    refine ⟨fun x hx => ?_, fun x hx y hy hEq => ?_⟩
    · rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
      exact Finset.mem_filter.mp (hS hp)
    · rcases Finset.mem_image.mp hx with ⟨p₁, _, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨p₂, _, rfl⟩
      dsimp only at hEq; rw [hEq]
  have hMkSum : ∀ (f : Plaq → ZMod N) (S : Finset Plaq) (g : Plaq → ZMod N → ZMod N),
      (∑ x ∈ mkSurfFn f S, g x.1 x.2) = ∑ p ∈ S, g p (f p) := fun f S g =>
    Finset.sum_image (fun _ _ _ _ h => congrArg Prod.fst h)
  have hMkProd : ∀ (f : Plaq → ZMod N) (S : Finset Plaq),
      surfActivity N β (mkSurfFn f S) = ∏ p ∈ S, (znPlaqRatio N β (f p) : ℂ) := fun f S =>
    Finset.prod_image (fun _ _ _ _ h => congrArg Prod.fst h)
  have hSumK_eq : ∀ (κ : { p // p ∈ Pset } → ZMod N) (e : Link),
      (∑ p : { p // p ∈ Pset }, (inc p.1 e : ZMod N) * κ p) =
      ∑ p ∈ suppK κ, (inc p e : ZMod N) * extK κ p := fun κ e => by
    calc (∑ p : { p // p ∈ Pset }, (inc p.1 e : ZMod N) * κ p)
        = ∑ p ∈ Pset, (inc p e : ZMod N) * extK κ p := by
          rw [← Finset.sum_coe_sort Pset (fun p => (inc p e : ZMod N) * extK κ p)]
          exact Finset.sum_congr rfl fun ⟨p, hp⟩ _ => by simp [extK, hp]
      _ = ∑ p ∈ suppK κ, (inc p e : ZMod N) * extK κ p := by
          symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun p hpP hpNot => ?_
          have h0 : extK κ p = 0 := by
            by_contra hnz; exact hpNot (Finset.mem_filter.mpr ⟨hpP, hnz⟩)
          simp [h0]
  have hProdK_eq : ∀ (κ : { p // p ∈ Pset } → ZMod N),
      (∏ p : { p // p ∈ Pset }, (znPlaqRatio N β (κ p) : ℂ)) =
      ∏ p ∈ suppK κ, (znPlaqRatio N β (extK κ p) : ℂ) := fun κ => by
    calc (∏ p : { p // p ∈ Pset }, (znPlaqRatio N β (κ p) : ℂ))
        = ∏ p ∈ Pset, (znPlaqRatio N β (extK κ p) : ℂ) := by
          rw [← Finset.prod_coe_sort Pset (fun p => (znPlaqRatio N β (extK κ p) : ℂ))]
          exact Finset.prod_congr rfl fun ⟨p, hp⟩ _ => by simp [extK, hp]
      _ = ∏ p ∈ suppK κ, (znPlaqRatio N β (extK κ p) : ℂ) := by
          symm; refine Finset.prod_subset (Finset.filter_subset _ _) fun p hpP hpNot => ?_
          have h0 : extK κ p = 0 := by
            by_contra hnz; exact hpNot (Finset.mem_filter.mpr ⟨hpP, hnz⟩)
          simp [h0, znPlaqRatio_zero hN β]
  -- Bijection proof
  refine Finset.sum_nbij' toPair fromPair ?_ ?_ ?_ ?_ ?_
  · -- (1) `toPair κ ∈ Pairs`
    intro κ hκ
    have hG := (Finset.mem_filter.mp hκ).2
    have hOpenSub : openSupp κ ⊆ suppK κ := Finset.filter_subset _ _
    have hSuppSub : suppK κ ⊆ Pset := Finset.filter_subset _ _
    have hOpenClosed : ∀ p ∈ openSupp κ, ∀ q ∈ suppK κ, q ∈ nbrs p → q ∈ openSupp κ := by
      intro p hp q hq hpq
      rcases Finset.mem_filter.mp hp with ⟨hpS, r, hrS, hrPJ, hrp⟩
      exact Finset.mem_filter.mpr ⟨hq, r, hrS, hrPJ, hrp.tail ⟨hpS, hq, hpq⟩⟩
    have hNoCross : ∀ (U : Finset Plaq), U ⊆ suppK κ →
        (∀ p ∈ U, ∀ q ∈ suppK κ, q ∈ nbrs p → q ∈ U) →
        ∀ e ∈ Lfree, (∀ p ∈ U, inc p e = 0) ∨ (∀ p ∈ suppK κ \ U, inc p e = 0) := by
      intro U hU hCl e he
      by_contra hBoth; push Not at hBoth
      rcases hBoth with ⟨⟨p, hpU, hpe⟩, ⟨q, hqOut, hqe⟩⟩
      rcases Finset.mem_sdiff.mp hqOut with ⟨hqS, hqNotU⟩
      exact hqNotU (hCl p hpU q hqS (hAdj p (hSuppSub (hU hpU)) q (hSuppSub hqS) (fun h => hqNotU (h ▸ hpU)) ⟨e, he, hpe, hqe⟩))
    have hOpenMem : (toPair κ).1 ∈ O := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun x hx => ?_, hMkValid κ hOpenSub, ?_, ?_⟩
      · have hv := (hMkValid κ hOpenSub).1 x hx
        exact Finset.mem_product.mpr ⟨hv.1, Finset.mem_erase.mpr ⟨hv.2, Finset.mem_univ _⟩⟩
      · intro p hp; rw [hMkSupp] at hp ⊢
        rcases (Finset.mem_filter.mp hp).2 with ⟨r, hrS, hrPJ, hPath⟩
        have hrO : r ∈ openSupp κ := Finset.mem_filter.mpr ⟨hrS, r, hrS, hrPJ, .refl⟩
        have hLift : ∀ {b}, Relation.ReflTransGen (adjIn nbrs (suppK κ)) r b →
            Relation.ReflTransGen (adjIn nbrs (openSupp κ)) r b := by
          intro b hP; induction hP with
          | refl => exact .refl
          | @tail a c hpa hac ih =>
            exact ih.tail ⟨Finset.mem_filter.mpr ⟨hac.1, r, hrS, hrPJ, hpa⟩,
              Finset.mem_filter.mpr ⟨hac.2.1, r, hrS, hrPJ, hpa.tail hac⟩, hac.2.2⟩
        exact ⟨r, hrO, hrPJ, hLift hPath⟩
      · intro e he
        dsimp only [toPair]
        rw [hMkSum (extK κ) (openSupp κ) (fun p a => (inc p e : ZMod N) * a)]
        have hGe := hG e he; rw [hSumK_eq, ← Finset.union_sdiff_of_subset hOpenSub,
          Finset.sum_union Finset.disjoint_sdiff] at hGe
        rcases hNoCross (openSupp κ) hOpenSub hOpenClosed e he with hIn0 | hOut0
        · by_cases hJ0 : J e = 0
          · rw [Finset.sum_eq_zero fun p hp => by simp [hIn0 p hp], hJ0, add_zero]
          · have hOut0' : ∀ p ∈ suppK κ \ openSupp κ, inc p e = 0 := fun p hp => by
              by_contra hpe
              have hpS := (Finset.mem_sdiff.mp hp).1
              have hpPJ := hPJ e he hJ0 p (hSuppSub hpS) hpe
              exact (Finset.mem_sdiff.mp hp).2 (Finset.mem_filter.mpr ⟨hpS, p, hpS, hpPJ, .refl⟩)
            rw [Finset.sum_eq_zero (s := suppK κ \ openSupp κ) fun p hp => by simp [hOut0' p hp], add_zero] at hGe
            exact hGe
        · rw [Finset.sum_eq_zero (s := suppK κ \ openSupp κ) fun p hp => by simp [hOut0 p hp], add_zero] at hGe
          exact hGe
    refine Finset.mem_sigma.mpr ⟨hOpenMem, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_, ?_⟩⟩
    · intro γ hγ
      rcases Finset.mem_image.mp hγ with ⟨p₀, hp₀Out, rfl⟩
      rcases Finset.mem_sdiff.mp hp₀Out with ⟨hp₀S, hp₀NotO⟩
      have hCompSub : compK κ p₀ ⊆ suppK κ := Finset.filter_subset _ _
      have hCompClosed : ∀ p ∈ compK κ p₀, ∀ q ∈ suppK κ, q ∈ nbrs p → q ∈ compK κ p₀ := by
        intro p hp q hq hpq
        exact Finset.mem_filter.mpr ⟨hq, (Finset.mem_filter.mp hp).2.tail ⟨(Finset.mem_filter.mp hp).1, hq, hpq⟩⟩
      have hCompDisjOpen : ∀ p ∈ compK κ p₀, p ∉ openSupp κ := fun p hp hpO => by
        rcases (Finset.mem_filter.mp hpO).2 with ⟨r, hrS, hrPJ, hrp⟩
        exact hp₀NotO (Finset.mem_filter.mpr ⟨hp₀S, r, hrS, hrPJ, hrp.trans (hRTG_symm _ (Finset.mem_filter.mp hp).2)⟩)
      have hInΛ : mkSurfFn (extK κ) (compK κ p₀) ∈ Λ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun x hx => ?_,
          ⟨(p₀, extK κ p₀), Finset.mem_image.mpr ⟨p₀, Finset.mem_filter.mpr ⟨hp₀S, .refl⟩, rfl⟩⟩,
          hMkValid κ hCompSub, ?_, ?_⟩
        · have hv := (hMkValid κ hCompSub).1 x hx
          exact Finset.mem_product.mpr ⟨hv.1, Finset.mem_erase.mpr ⟨hv.2, Finset.mem_univ _⟩⟩
        · intro p hp q hq; rw [hMkSupp] at hp hq ⊢
          have hPath : Relation.ReflTransGen (adjIn nbrs (suppK κ)) p q :=
            (hRTG_symm _ (Finset.mem_filter.mp hp).2).trans (Finset.mem_filter.mp hq).2
          have hLift : ∀ {b}, Relation.ReflTransGen (adjIn nbrs (suppK κ)) p b →
              Relation.ReflTransGen (adjIn nbrs (compK κ p₀)) p b := by
            intro b hP; induction hP with
            | refl => exact .refl
            | @tail a c hpa hac ih =>
              have haC : a ∈ compK κ p₀ := Finset.mem_filter.mpr ⟨hac.1, (Finset.mem_filter.mp hp).2.trans hpa⟩
              have hcC : c ∈ compK κ p₀ := Finset.mem_filter.mpr ⟨hac.2.1, ((Finset.mem_filter.mp hp).2.trans hpa).tail hac⟩
              exact ih.tail ⟨haC, hcC, hac.2.2⟩
          exact hLift hPath
        · intro e he
          rw [hMkSum (extK κ) (compK κ p₀) (fun p a => (inc p e : ZMod N) * a)]
          rcases hNoCross (compK κ p₀) hCompSub hCompClosed e he with hIn0 | hOut0
          · exact Finset.sum_eq_zero fun p hp => by simp [hIn0 p hp]
          · have hGe := hG e he; rw [hSumK_eq, ← Finset.union_sdiff_of_subset hCompSub,
              Finset.sum_union Finset.disjoint_sdiff] at hGe
            have hJ0 : J e = 0 := by
              by_contra hnz
              have hIn0' : ∀ p ∈ compK κ p₀, inc p e = 0 := fun p hp => by
                by_contra hpe
                have hpS := hCompSub hp
                exact hCompDisjOpen p hp (Finset.mem_filter.mpr ⟨hpS, p, hpS, hPJ e he hnz p (hSuppSub hpS) hpe, .refl⟩)
              -- If `inc p e = 0` on `compK` and also on `suppK \ compK`, then `J e = 0` from `hGe`!
              rw [Finset.sum_eq_zero (s := compK κ p₀) fun p hp => by simp [hIn0' p hp],
                Finset.sum_eq_zero (s := suppK κ \ compK κ p₀) fun p hp => by simp [hOut0 p hp], zero_add, zero_add] at hGe
              exact hnz hGe
            rw [Finset.sum_eq_zero (s := suppK κ \ compK κ p₀) fun p hp => by simp [hOut0 p hp], add_zero, hJ0, add_zero] at hGe
            exact hGe
      refine Finset.mem_sdiff.mpr ⟨hInΛ, fun hExcl => ?_⟩
      rcases (Finset.mem_filter.mp hExcl).2 with ⟨q, hq, hqPJ⟩ | ⟨p₁, hp1, p₂, hp2, hEq | hAdjP⟩
      · rw [hMkSupp] at hq
        exact hCompDisjOpen q hq (Finset.mem_filter.mpr ⟨hCompSub hq, q, hCompSub hq, hqPJ, .refl⟩)
      · rw [hMkSupp] at hp1 hp2; exact hCompDisjOpen p₂ hp2 (hEq ▸ hp1)
      · rw [hMkSupp] at hp1 hp2
        exact hCompDisjOpen p₂ hp2 (hOpenClosed p₁ hp1 p₂ (hCompSub hp2) hAdjP)
    · -- Pairwise compatibility of distinct components
      intro γ₁ hγ₁ γ₂ hγ₂ hne hInc
      rcases hInc with rfl | ⟨p₁, hp1, p₂, hp2, hEq | hAdjP⟩
      · exact hne rfl
      · rcases Finset.mem_image.mp hγ₁ with ⟨q₁, hq1, rfl⟩
        rcases Finset.mem_image.mp hγ₂ with ⟨q₂, hq2, rfl⟩
        rw [hMkSupp] at hp1 hp2; subst hEq
        have hEqComp : compK κ q₁ = compK κ q₂ := by
          ext p; simp only [compK, Finset.mem_filter]
          have h12 : Relation.ReflTransGen (adjIn nbrs (suppK κ)) q₁ q₂ :=
            (Finset.mem_filter.mp hp1).2.trans (hRTG_symm _ (Finset.mem_filter.mp hp2).2)
          exact ⟨fun ⟨hp, h1p⟩ => ⟨hp, (hRTG_symm _ h12).trans h1p⟩,
            fun ⟨hp, h2p⟩ => ⟨hp, h12.trans h2p⟩⟩
        exact hne (by rw [hEqComp])
      · rcases Finset.mem_image.mp hγ₁ with ⟨q₁, _, rfl⟩
        rcases Finset.mem_image.mp hγ₂ with ⟨q₂, _, rfl⟩
        rw [hMkSupp] at hp1 hp2
        have h12 : Relation.ReflTransGen (adjIn nbrs (suppK κ)) q₁ q₂ :=
          ((Finset.mem_filter.mp hp1).2.tail ⟨(Finset.mem_filter.mp hp1).1, (Finset.mem_filter.mp hp2).1, hAdjP⟩).trans
            (hRTG_symm _ (Finset.mem_filter.mp hp2).2)
        have hEqComp : compK κ q₁ = compK κ q₂ := by
          ext p; simp only [compK, Finset.mem_filter]
          exact ⟨fun ⟨hp, h1p⟩ => ⟨hp, (hRTG_symm _ h12).trans h1p⟩,
            fun ⟨hp, h2p⟩ => ⟨hp, h12.trans h2p⟩⟩
        exact hne (by rw [hEqComp])
  · -- (2) `fromPair pair ∈ Ω`
    rintro ⟨κ₀, Γ⟩ hP
    rcases Finset.mem_sigma.mp hP with ⟨hκ₀O, hΓ⟩
    rcases Finset.mem_filter.mp hκ₀O with ⟨_, hV0, _, hG0⟩
    rcases Finset.mem_filter.mp hΓ with ⟨hΓPow, _⟩
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun e he => ?_⟩
    have hValSum : ∀ (γ : SurfPoly Plaq N), IsValidSurf Pset γ →
        (∑ p : { p // p ∈ Pset }, (inc p.1 e : ZMod N) * surfValOf γ p.1) =
        ∑ x ∈ γ, (inc x.1 e : ZMod N) * x.2 := fun γ hV => by
      rw [Finset.sum_coe_sort Pset (fun p => (inc p e : ZMod N) * surfValOf γ p)]
      have hSub : surfSupp γ ⊆ Pset := fun p hp => by
        rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩; exact (hV.1 x hx).1
      rw [← Finset.sum_subset hSub (fun p _ hpNot => by simp [hValNotMem hpNot])]
      symm
      refine Finset.sum_bij (fun x _ => x.1) (fun x hx => Finset.mem_image.mpr ⟨x, hx, rfl⟩)
        (fun x₁ hx₁ x₂ hx₂ h => Prod.ext h (hV.2 x₁ hx₁ x₂ hx₂ h))
        (fun p hp => by rcases Finset.mem_image.mp hp with ⟨x, hx, rfl⟩; exact ⟨x, hx, rfl⟩)
        (fun x hx => by rw [hValValid hV x hx])
    have hSplit : (∑ p : { p // p ∈ Pset }, (inc p.1 e : ZMod N) * fromPair ⟨κ₀, Γ⟩ p) =
        (∑ p : { p // p ∈ Pset }, (inc p.1 e : ZMod N) * surfValOf κ₀ p.1) +
        ∑ γ ∈ Γ, ∑ p : { p // p ∈ Pset }, (inc p.1 e : ZMod N) * surfValOf γ p.1 := by
      simp only [fromPair, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; exact Finset.sum_comm
    rw [hSplit, hValSum κ₀ hV0]
    have hEach0 : ∀ γ ∈ Γ, (∑ p : { p // p ∈ Pset }, (inc p.1 e : ZMod N) * surfValOf γ p.1) = 0 := fun γ hγ => by
      have hγΛ := (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hΓPow hγ)).1
      rcases Finset.mem_filter.mp hγΛ with ⟨_, _, hVγ, _, hGγ⟩
      rw [hValSum γ hVγ]; exact hGγ e he
    rw [Finset.sum_eq_zero hEach0, add_zero]; exact hG0 e he
  · -- (3) `fromPair (toPair κ) = κ`
    intro κ hκ; funext ⟨p, hpP⟩
    dsimp only [fromPair, toPair]
    by_cases hpS : p ∈ suppK κ
    · by_cases hpO : p ∈ openSupp κ
      · have h1 : surfValOf (mkSurfFn (extK κ) (openSupp κ)) p = extK κ p :=
          hValValid (hMkValid κ (Finset.filter_subset _ _)) (p, extK κ p)
            (Finset.mem_image.mpr ⟨p, hpO, rfl⟩)
        have h2 : ∑ γ ∈ ((suppK κ) \ openSupp κ).image (fun q => mkSurfFn (extK κ) (compK κ q)),
            surfValOf γ p = 0 := Finset.sum_eq_zero fun γ hγ => by
          rcases Finset.mem_image.mp hγ with ⟨q, hqOut, rfl⟩
          refine hValNotMem fun hpC => ?_
          rw [hMkSupp] at hpC
          rcases (Finset.mem_filter.mp hpO).2 with ⟨r, hrS, hrPJ, hrp⟩
          exact (Finset.mem_sdiff.mp hqOut).2
            (Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hqOut).1, r, hrS, hrPJ,
              hrp.trans (hRTG_symm _ (Finset.mem_filter.mp hpC).2)⟩)
        rw [h1, h2, add_zero]; simp [extK, hpP]
      · have h1 : surfValOf (mkSurfFn (extK κ) (openSupp κ)) p = 0 :=
          hValNotMem (by rw [hMkSupp]; exact hpO)
        have hMem : mkSurfFn (extK κ) (compK κ p) ∈
            ((suppK κ) \ openSupp κ).image (fun q => mkSurfFn (extK κ) (compK κ q)) :=
          Finset.mem_image.mpr ⟨p, Finset.mem_sdiff.mpr ⟨hpS, hpO⟩, rfl⟩
        rw [h1, zero_add, Finset.sum_eq_single (mkSurfFn (extK κ) (compK κ p))]
        · have hVal : surfValOf (mkSurfFn (extK κ) (compK κ p)) p = extK κ p :=
            hValValid (hMkValid κ (Finset.filter_subset _ _)) (p, extK κ p)
              (Finset.mem_image.mpr ⟨p, Finset.mem_filter.mpr ⟨hpS, Relation.ReflTransGen.refl⟩, rfl⟩)
          simpa [extK, hpP] using hVal
        · intro γ hγ hne
          rcases Finset.mem_image.mp hγ with ⟨q, _, rfl⟩
          refine hValNotMem fun hpC => ?_
          rw [hMkSupp] at hpC
          have hEqC : compK κ q = compK κ p := by
            ext u; simp only [compK, Finset.mem_filter]
            exact ⟨fun ⟨hu, hqu⟩ => ⟨hu, (hRTG_symm _ (Finset.mem_filter.mp hpC).2).trans hqu⟩,
              fun ⟨hu, hpu⟩ => ⟨hu, (Finset.mem_filter.mp hpC).2.trans hpu⟩⟩
          exact hne (by rw [hEqC])
        · intro hnot; exact (hnot hMem).elim
    · have h0 : extK κ p = 0 := by by_contra hnz; exact hpS (Finset.mem_filter.mpr ⟨hpP, hnz⟩)
      have h1 : surfValOf (mkSurfFn (extK κ) (openSupp κ)) p = 0 :=
        hValNotMem (by rw [hMkSupp]; exact fun h => hpS (Finset.filter_subset _ _ h))
      have h2 : ∑ γ ∈ ((suppK κ) \ openSupp κ).image (fun q => mkSurfFn (extK κ) (compK κ q)),
          surfValOf γ p = 0 := Finset.sum_eq_zero fun γ hγ => by
        rcases Finset.mem_image.mp hγ with ⟨q, _, rfl⟩
        exact hValNotMem (by rw [hMkSupp]; exact fun h => hpS (Finset.filter_subset _ _ h))
      rw [h1, h2, add_zero]; simpa [extK, hpP] using h0.symm
  · -- (4) `toPair (fromPair pair) = pair`
    rintro ⟨κ₀, Γ⟩ hP
    rcases Finset.mem_sigma.mp hP with ⟨hκ₀O, hΓ⟩
    rcases Finset.mem_filter.mp hκ₀O with ⟨_, hV0, hReach0, _⟩
    rcases Finset.mem_filter.mp hΓ with ⟨hΓPow, hΓComp⟩
    set κ := fromPair ⟨κ₀, Γ⟩
    -- Disjointness of supports of `κ₀` and all `γ ∈ Γ`, plus disjointness of `γ ∈ Γ` from `P_J`
    have hDisjPJ : ∀ γ ∈ Γ, ∀ q ∈ surfSupp γ, q ∉ P_J := fun γ hγ q hq hqPJ => by
      have hM := Finset.mem_sdiff.mp (Finset.mem_powerset.mp hΓPow hγ)
      exact hM.2 (Finset.mem_filter.mpr ⟨hM.1, Or.inl ⟨q, hq, hqPJ⟩⟩)
    have hDisj0 : ∀ γ ∈ Γ, ∀ p ∈ surfSupp κ₀, ∀ q ∈ surfSupp γ, p ≠ q ∧ q ∉ nbrs p := fun γ hγ p hp q hq => by
      have hM := Finset.mem_sdiff.mp (Finset.mem_powerset.mp hΓPow hγ)
      refine ⟨fun hEq => hM.2 (Finset.mem_filter.mpr ⟨hM.1, Or.inr ⟨p, hp, q, hq, Or.inl hEq⟩⟩),
        fun hAdjP => hM.2 (Finset.mem_filter.mpr ⟨hM.1, Or.inr ⟨p, hp, q, hq, Or.inr hAdjP⟩⟩)⟩
    have hDisjΓ : ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ ≠ γ₂ → ∀ p ∈ surfSupp γ₁, ∀ q ∈ surfSupp γ₂,
        p ≠ q ∧ q ∉ nbrs p := fun γ₁ h1 γ₂ h2 hne p hp q hq => by
      have hNot := hΓComp γ₁ h1 γ₂ h2 hne
      exact ⟨fun hEq => hNot (Or.inr ⟨p, hp, q, hq, Or.inl hEq⟩),
        fun hAdjP => hNot (Or.inr ⟨p, hp, q, hq, Or.inr hAdjP⟩)⟩
    have hExtVal0 : ∀ x ∈ κ₀, extK κ x.1 = x.2 := fun x hx => by
      have hpP := (hV0.1 x hx).1
      have hxS : x.1 ∈ surfSupp κ₀ := Finset.mem_image.mpr ⟨x, hx, rfl⟩
      simp only [extK, dif_pos hpP, κ, fromPair]
      rw [hValValid hV0 x hx, Finset.sum_eq_zero fun γ hγ =>
        hValNotMem fun hmem => (hDisj0 γ hγ x.1 hxS x.1 hmem).1 rfl, add_zero]
    have hExtValΓ : ∀ γ ∈ Γ, ∀ x ∈ γ, extK κ x.1 = x.2 := fun γ hγ x hx => by
      have hγΛ := (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hΓPow hγ)).1
      have hVγ := (Finset.mem_filter.mp hγΛ).2.2.1
      have hpP := (hVγ.1 x hx).1
      have hxS : x.1 ∈ surfSupp γ := Finset.mem_image.mpr ⟨x, hx, rfl⟩
      simp only [extK, dif_pos hpP, κ, fromPair]
      rw [hValNotMem fun hmem => (hDisj0 γ hγ x.1 hmem x.1 hxS).1 rfl, zero_add,
        Finset.sum_eq_single γ]
      · exact hValValid hVγ x hx
      · intro γ' hγ' hne
        exact hValNotMem fun hmem => (hDisjΓ γ hγ γ' hγ' hne.symm x.1 hxS x.1 hmem).1 rfl
      · intro hnot; exact (hnot hγ).elim
    have hSuppEq : suppK κ = surfSupp κ₀ ∪ Γ.biUnion surfSupp := by
      ext p; simp only [suppK, Finset.mem_filter, Finset.mem_union, Finset.mem_biUnion]
      constructor
      · rintro ⟨hpP, hnz⟩
        by_cases h0 : p ∈ surfSupp κ₀
        · exact Or.inl h0
        · right; by_contra hNone; push Not at hNone
          apply hnz; simp only [extK, dif_pos hpP, κ, fromPair]
          rw [hValNotMem h0, Finset.sum_eq_zero fun γ hγ => hValNotMem (hNone γ hγ), add_zero]
      · rintro (h0 | ⟨γ, hγ, hpγ⟩)
        · rcases Finset.mem_image.mp h0 with ⟨x, hx, rfl⟩
          exact ⟨(hV0.1 x hx).1, by rw [hExtVal0 x hx]; exact (hV0.1 x hx).2⟩
        · have hγΛ := (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hΓPow hγ)).1
          have hVγ := (Finset.mem_filter.mp hγΛ).2.2.1
          rcases Finset.mem_image.mp hpγ with ⟨x, hx, rfl⟩
          exact ⟨(hVγ.1 x hx).1, by rw [hExtValΓ γ hγ x hx]; exact (hVγ.1 x hx).2⟩
    -- Any path in `suppK κ` starting in `surfSupp κ₀` stays in `surfSupp κ₀`, and starting in `surfSupp γ` stays in `surfSupp γ`
    have hStay0 : ∀ {a b}, a ∈ surfSupp κ₀ → Relation.ReflTransGen (adjIn nbrs (suppK κ)) a b → b ∈ surfSupp κ₀ := by
      intro a b ha hPath; induction hPath with
      | refl => exact ha
      | @tail u v _ huv ih =>
        have hvS := huv.2.1; rw [hSuppEq, Finset.mem_union, Finset.mem_biUnion] at hvS
        rcases hvS with hv0 | ⟨γ, hγ, hvγ⟩
        · exact hv0
        · exfalso; exact (hDisj0 γ hγ u ih v hvγ).2 huv.2.2
    have hStayΓ : ∀ γ ∈ Γ, ∀ {a b}, a ∈ surfSupp γ →
        Relation.ReflTransGen (adjIn nbrs (suppK κ)) a b → b ∈ surfSupp γ := by
      intro γ hγ a b ha hPath; induction hPath with
      | refl => exact ha
      | @tail u v _ huv ih =>
        have hvS := huv.2.1; rw [hSuppEq, Finset.mem_union, Finset.mem_biUnion] at hvS
        rcases hvS with hv0 | ⟨γ', hγ', hvγ'⟩
        · exfalso; exact (hDisj0 γ hγ v hv0 u ih).2 ((hSymm _ _).mp huv.2.2)
        · by_cases hEq : γ' = γ
          · exact hEq ▸ hvγ'
          · exfalso; exact (hDisjΓ γ hγ γ' hγ' (Ne.symm hEq) u ih v hvγ').2 huv.2.2
    have hOpenEq : openSupp κ = surfSupp κ₀ := by
      ext p; constructor
      · intro hp; rcases Finset.mem_filter.mp hp with ⟨_, r, hrS, hrPJ, hrp⟩
        rw [hSuppEq, Finset.mem_union, Finset.mem_biUnion] at hrS
        rcases hrS with hr0 | ⟨γ, hγ, hrγ⟩
        · exact hStay0 hr0 hrp
        · exact (hDisjPJ γ hγ r hrγ hrPJ).elim
      · intro hp0
        rcases hReach0 p hp0 with ⟨r, hr0, hrPJ, hrp⟩
        have hSub0 : surfSupp κ₀ ⊆ suppK κ := by rw [hSuppEq]; exact Finset.subset_union_left
        have hLift : ∀ {b}, Relation.ReflTransGen (adjIn nbrs (surfSupp κ₀)) r b →
            Relation.ReflTransGen (adjIn nbrs (suppK κ)) r b := by
          intro b hP; induction hP with
          | refl => exact .refl
          | @tail a c _ hac ih => exact ih.tail ⟨hSub0 hac.1, hSub0 hac.2.1, hac.2.2⟩
        exact Finset.mem_filter.mpr ⟨hSub0 hp0, r, hSub0 hr0, hrPJ, hLift hrp⟩
    have hFst : mkSurfFn (extK κ) (openSupp κ) = κ₀ := by
      rw [hOpenEq]; ext ⟨p, a⟩
      simp only [mkSurfFn, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨q, hq0, rfl, rfl⟩
        rcases Finset.mem_image.mp hq0 with ⟨x, hx, rfl⟩
        rw [hExtVal0 x hx]; exact hx
      · intro hx; exact ⟨p, Finset.mem_image.mpr ⟨(p, a), hx, rfl⟩, rfl, hExtVal0 (p, a) hx⟩
    have hCompEq : ∀ γ ∈ Γ, ∀ p ∈ surfSupp γ, compK κ p = surfSupp γ := fun γ hγ p hpγ => by
      have hγΛ := (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hΓPow hγ)).1
      have hConn := (Finset.mem_filter.mp hγΛ).2.2.2.1
      have hSubγ : surfSupp γ ⊆ suppK κ := fun q hq => by
        rw [hSuppEq]; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨γ, hγ, hq⟩)
      ext q; constructor
      · intro hq; exact hStayΓ γ hγ hpγ (Finset.mem_filter.mp hq).2
      · intro hqγ
        have hLift : ∀ {b}, Relation.ReflTransGen (adjIn nbrs (surfSupp γ)) p b →
            Relation.ReflTransGen (adjIn nbrs (suppK κ)) p b := by
          intro b hP; induction hP with
          | refl => exact .refl
          | @tail a c _ hac ih => exact ih.tail ⟨hSubγ hac.1, hSubγ hac.2.1, hac.2.2⟩
        exact Finset.mem_filter.mpr ⟨hSubγ hqγ, hLift (hConn p hpγ q hqγ)⟩
    have hSnd : ((suppK κ) \ openSupp κ).image (fun p => mkSurfFn (extK κ) (compK κ p)) = Γ := by
      ext γ; simp only [Finset.mem_image, Finset.mem_sdiff, hOpenEq]
      constructor
      · rintro ⟨p, ⟨hpS, hpNot0⟩, rfl⟩
        rw [hSuppEq, Finset.mem_union, Finset.mem_biUnion] at hpS
        rcases hpS with hp0 | ⟨γ', hγ', hpγ'⟩
        · exact (hpNot0 hp0).elim
        · rw [hCompEq γ' hγ' p hpγ']
          have hEqγ : mkSurfFn (extK κ) (surfSupp γ') = γ' := by
            ext ⟨q, a⟩; simp only [mkSurfFn, Finset.mem_image, Prod.mk.injEq]
            constructor
            · rintro ⟨r, hr, rfl, rfl⟩
              rcases Finset.mem_image.mp hr with ⟨x, hx, rfl⟩
              rw [hExtValΓ γ' hγ' x hx]; exact hx
            · intro hx; exact ⟨q, Finset.mem_image.mpr ⟨(q, a), hx, rfl⟩, rfl, hExtValΓ γ' hγ' (q, a) hx⟩
          rw [hEqγ]; exact hγ'
      · intro hγ
        have hγΛ := (Finset.mem_sdiff.mp (Finset.mem_powerset.mp hΓPow hγ)).1
        rcases (Finset.mem_filter.mp hγΛ).2.1 with ⟨x, hx⟩
        have hxS : x.1 ∈ surfSupp γ := Finset.mem_image.mpr ⟨x, hx, rfl⟩
        have hxNot0 : x.1 ∉ surfSupp κ₀ := fun h0 => (hDisj0 γ hγ x.1 h0 x.1 hxS).1 rfl
        have hxInK : x.1 ∈ suppK κ := by
          rw [hSuppEq]; exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨γ, hγ, hxS⟩)
        refine ⟨x.1, ⟨hxInK, hxNot0⟩, ?_⟩
        rw [hCompEq γ hγ x.1 hxS]
        ext ⟨q, a⟩; simp only [mkSurfFn, Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨r, hr, rfl, rfl⟩
          rcases Finset.mem_image.mp hr with ⟨y, hy, rfl⟩
          rw [hExtValΓ γ hγ y hy]; exact hy
        · intro hy; exact ⟨q, Finset.mem_image.mpr ⟨(q, a), hy, rfl⟩, rfl, hExtValΓ γ hγ (q, a) hy⟩
    exact Sigma.ext hFst (heq_of_eq hSnd)
  · -- (5) Weight preservation
    intro κ hκ
    rw [hProdK_eq]
    dsimp only [toPair]
    rw [hMkProd]
    have hOpenSub : openSupp κ ⊆ suppK κ := Finset.filter_subset _ _
    conv_lhs => rw [← Finset.union_sdiff_of_subset hOpenSub, Finset.prod_union Finset.disjoint_sdiff]
    congr 1
    set R := suppK κ \ openSupp κ
    have hPart : R = (R.image (compK κ)).biUnion id := by
      ext p; simp only [Finset.mem_biUnion, Finset.mem_image, id_eq]
      constructor
      · intro hpR; exact ⟨compK κ p, ⟨p, hpR, rfl⟩, Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hpR).1, .refl⟩⟩
      · rintro ⟨C, ⟨q, hqR, rfl⟩, hpC⟩
        have hpS := (Finset.mem_filter.mp hpC).1
        refine Finset.mem_sdiff.mpr ⟨hpS, fun hpO => (Finset.mem_sdiff.mp hqR).2 ?_⟩
        rcases (Finset.mem_filter.mp hpO).2 with ⟨r, hrS, hrPJ, hrp⟩
        exact Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp hqR).1, r, hrS, hrPJ,
          hrp.trans (hRTG_symm _ (Finset.mem_filter.mp hpC).2)⟩
    have hPairDisj : (R.image (compK κ) : Set (Finset Plaq)).PairwiseDisjoint id := by
      intro C₁ hC₁ C₂ hC₂ hne
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hC₁) with ⟨q₁, _, rfl⟩
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hC₂) with ⟨q₂, _, rfl⟩
      refine Finset.disjoint_left.mpr fun p hp1 hp2 => hne ?_
      have h12 : Relation.ReflTransGen (adjIn nbrs (suppK κ)) q₁ q₂ :=
        (Finset.mem_filter.mp hp1).2.trans (hRTG_symm _ (Finset.mem_filter.mp hp2).2)
      ext u; simp only [compK, Finset.mem_filter]
      exact ⟨fun ⟨hu, h1u⟩ => ⟨hu, (hRTG_symm _ h12).trans h1u⟩,
        fun ⟨hu, h2u⟩ => ⟨hu, h12.trans h2u⟩⟩
    conv_lhs => rw [hPart, Finset.prod_biUnion hPairDisj]
    symm
    refine Finset.prod_bij (fun γ _ => surfSupp γ)
      (fun γ hγ => by
        rcases Finset.mem_image.mp hγ with ⟨p, hpR, rfl⟩
        rw [hMkSupp]; exact Finset.mem_image.mpr ⟨p, hpR, rfl⟩)
      (fun γ₁ hγ₁ γ₂ hγ₂ hEq => by
        rcases Finset.mem_image.mp hγ₁ with ⟨p₁, _, rfl⟩
        rcases Finset.mem_image.mp hγ₂ with ⟨p₂, _, rfl⟩
        rw [hMkSupp, hMkSupp] at hEq; rw [hEq])
      (fun C hC => by
        rcases Finset.mem_image.mp hC with ⟨p, hpR, rfl⟩
        exact ⟨mkSurfFn (extK κ) (compK κ p), Finset.mem_image.mpr ⟨p, hpR, rfl⟩, hMkSupp _ _⟩)
      (fun γ hγ => by
        rcases Finset.mem_image.mp hγ with ⟨p, _, rfl⟩
        rw [hMkProd, hMkSupp]; rfl)

/-- Zero-source corollary: the character-expansion denominator equals `PolymerCluster.polymerZ`. -/
theorem charDen_eq_polymerZ {N : ℕ} [NeZero N] (hN : 2 ≤ N) (β : ℝ)
    (nbrs : Plaq → Finset Plaq) (hSymm : ∀ p q, q ∈ nbrs p ↔ p ∈ nbrs q)
    (Lfree : Finset Link) (Pset : Finset Plaq) (inc : Plaq → Link → ℤ)
    (hAdj : ∀ p ∈ Pset, ∀ q ∈ Pset, q ≠ p → (∃ e ∈ Lfree, inc p e ≠ 0 ∧ inc q e ≠ 0) → q ∈ nbrs p) :
    (∑ κ ∈ (Finset.univ : Finset ({ p // p ∈ Pset } → ZMod N)).filter
          (fun κ => ∀ e ∈ Lfree, (∑ p : { p // p ∈ Pset }, (inc p.1 e : ZMod N) * κ p) = 0),
        ∏ p : { p // p ∈ Pset }, (znPlaqRatio N β (κ p) : ℂ)) =
    polymerZ (surfIncompat nbrs) (surfActivity N β) (closedPolys nbrs Pset Lfree inc N) := by
  have h0 := charSum_eq_open_mul_polymerZ (N := N) hN β nbrs hSymm Lfree Pset inc hAdj ∅ (fun _ => 0)
    (fun _ _ h0 => (h0 rfl).elim)
  simp only [add_zero] at h0
  rw [h0]
  have hOpenEmpty : openClusters nbrs Pset Lfree inc ∅ N (fun _ => 0) = {∅} := by
    ext κ₀; simp only [openClusters, Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton]
    constructor
    · rintro ⟨_, _, hReach, _⟩
      by_contra hne
      rcases Finset.nonempty_iff_ne_empty.mpr hne with ⟨x, hx⟩
      rcases hReach x.1 (Finset.mem_image.mpr ⟨x, hx, rfl⟩) with ⟨r, _, hrE, _⟩
      exact Finset.notMem_empty r hrE
    · rintro rfl
      refine ⟨Finset.empty_subset _, ⟨fun _ h => absurd h (Finset.notMem_empty _),
        fun _ h => absurd h (Finset.notMem_empty _)⟩,
        fun p hp => by simp [surfSupp] at hp, fun _ _ => by simp⟩
  have hExclEmpty : exclPolys nbrs (closedPolys nbrs Pset Lfree inc N) ∅ ∅ = ∅ := by
    ext γ; simp [exclPolys, surfSupp]
  rw [hOpenEmpty, Finset.sum_singleton, hExclEmpty, Finset.sdiff_empty]
  simp [surfActivity]

end Factorization

end

end SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
