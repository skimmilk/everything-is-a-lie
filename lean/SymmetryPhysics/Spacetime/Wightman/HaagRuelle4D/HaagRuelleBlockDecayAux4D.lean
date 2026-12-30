/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D.HaagRuelleIntegralEst4D

/-!
# Exact Evaluation of 1-Point and 2-Point Truncated Block Integrals

Evaluates `truncatedBlockIntegral` explicitly for singleton blocks (`|S| = 1`) and pair blocks
(`|S| = 2`, `a < b₀`), expressing them in terms of vacuum expectation values and 1-particle inner
products of the convolved field operators `B(h * G)`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open MeasureTheory Filter Topology Metric Complex
open scoped InnerProductSpace ENNReal

noncomputable section

private lemma subsetList_pairwise_lt {k : ℕ} (S : Finset (Fin k)) :
    (subsetList S).Pairwise (· < ·) := by
  unfold subsetList
  exact (List.pairwise_lt_finRange k).filter _

private lemma mem_subsetList_iff {k : ℕ} (S : Finset (Fin k)) (j : Fin k) :
    j ∈ subsetList S ↔ j ∈ S := by
  simp [subsetList]

private lemma subsetList_singleton {k : ℕ} (a : Fin k) : subsetList ({a} : Finset (Fin k)) = [a] := by
  have hp := subsetList_pairwise_lt ({a} : Finset (Fin k))
  have hm := mem_subsetList_iff ({a} : Finset (Fin k))
  cases hL : subsetList ({a} : Finset (Fin k)) with
  | nil => exact absurd ((hm a).mpr (Finset.mem_singleton_self a)) (by simp [hL])
  | cons x xs =>
    have hx : x = a := Finset.mem_singleton.mp ((hm x).mp (by simp [hL]))
    subst hx
    cases xs with
    | nil => rfl
    | cons y ys =>
      rw [hL] at hp
      have hlt : x < y := (List.pairwise_cons.mp hp).1 y (List.mem_cons_self ..)
      have hy : y = x := Finset.mem_singleton.mp ((hm y).mp (by simp [hL]))
      exact absurd hy hlt.ne'

private lemma subsetList_pair {k : ℕ} {a b₀ : Fin k} (hab : a < b₀) :
    subsetList ({a, b₀} : Finset (Fin k)) = [a, b₀] := by
  have hp := subsetList_pairwise_lt ({a, b₀} : Finset (Fin k))
  have hm := mem_subsetList_iff ({a, b₀} : Finset (Fin k))
  cases hL : subsetList ({a, b₀} : Finset (Fin k)) with
  | nil => exact absurd ((hm a).mpr (Finset.mem_insert_self a {b₀})) (by simp [hL])
  | cons x xs =>
    cases xs with
    | nil =>
      have ha : a = x := by simpa [hL] using (hm a).mpr (Finset.mem_insert_self a {b₀})
      have hb : b₀ = x := by simpa [hL] using (hm b₀).mpr (Finset.mem_insert_of_mem (Finset.mem_singleton_self b₀))
      exact absurd (ha.trans hb.symm) hab.ne
    | cons y ys =>
      rw [hL] at hp
      have hxy : x < y := (List.pairwise_cons.mp hp).1 y (List.mem_cons_self ..)
      have hx_mem : x = a ∨ x = b₀ := by simpa using (hm x).mp (by simp [hL])
      have hy_mem : y = a ∨ y = b₀ := by simpa using (hm y).mp (by simp [hL])
      have hxa : x = a := hx_mem.resolve_right fun hx => by
        subst hx; rcases hy_mem with rfl | rfl; exact (lt_asymm hab hxy).elim; exact (lt_irrefl _ hxy).elim
      have hyb : y = b₀ := hy_mem.resolve_left fun hy => by subst hxa; subst hy; exact (lt_irrefl _ hxy).elim
      subst x; subst y
      cases ys with
      | nil => rfl
      | cons z zs =>
        have hbz : b₀ < z := (List.pairwise_cons.mp (List.pairwise_cons.mp hp).2).1 z (List.mem_cons_self ..)
        have hz_mem : z = a ∨ z = b₀ := by simpa using (hm z).mp (by simp [hL])
        rcases hz_mem with rfl | rfl
        · exact (lt_asymm hab hbz).elim
        · exact (lt_irrefl _ hbz).elim

/-- Explicit evaluation of a singleton truncated block integral (`|S| = 1`). -/
theorem truncatedBlockIntegral_singleton {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {k : ℕ} (b : Fin k → Bool) (α : Fin k → Fin d)
    (h G : Fin k → TestFn4D) (a : Fin k) :
    truncatedBlockIntegral F.toPureWightmanField4D b α h G {a} =
      ⟪F.Ω, (pureFieldOrAdj F.toPureWightmanField4D (b a) (α a) (schwartzConv4D (h a) (G a))
        ⟨F.Ω, F.Ω_mem_domain⟩ : H)⟫_ℂ := by
  have hconv := word_schwartzConv4D_eq_integral F (k := 1) (fun _ => b a) (fun _ => α a)
    (fun _ => h a) (fun _ => G a) ⟨F.Ω, F.Ω_mem_domain⟩
  simp only [List.ofFn_succ, List.ofFn_zero, evalPureStarWord, Fin.prod_univ_one] at hconv
  rw [hconv]
  let eIdx : {j : Fin k // j ∈ ({a} : Finset (Fin k))} ≃ Fin 1 :=
    ⟨fun _ => (0 : Fin 1), fun _ => ⟨a, Finset.mem_singleton_self a⟩,
     fun j => Subtype.ext (Finset.mem_singleton.mp j.2).symm, fun _ => Subsingleton.elim _ _⟩
  let e1 : ({j : Fin k // j ∈ ({a} : Finset (Fin k))} → Momentum) ≃ᵐ (Fin 1 → Momentum) :=
    MeasurableEquiv.piCongrLeft (fun _ => Momentum) eIdx
  have hmp : MeasurePreserving e1 volume volume :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ => (volume : Measure Momentum)) eIdx
  have he1 (x : {j : Fin k // j ∈ ({a} : Finset (Fin k))} → Momentum) :
      e1 x 0 = x ⟨a, Finset.mem_singleton_self a⟩ :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Momentum) eIdx x ⟨a, Finset.mem_singleton_self a⟩
  unfold truncatedBlockIntegral
  rw [← hmp.integral_comp' (g := fun y : Fin 1 → Momentum =>
    G a (y 0) * ⟪F.Ω, (pureFieldOrAdj F.toPureWightmanField4D (b a) (α a)
      (poincareTestAct (poincareTrans (y 0)) (h a)) ⟨F.Ω, F.Ω_mem_domain⟩ : H)⟫_ℂ)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  have hprod : (∏ j : {j : Fin k // j ∈ ({a} : Finset (Fin k))}, G j.1 (x j)) =
      G a (x ⟨a, Finset.mem_singleton_self a⟩) :=
    Fintype.prod_eq_single ⟨a, Finset.mem_singleton_self a⟩
      fun j hj => (hj (Subtype.ext (Finset.mem_singleton.mp j.2))).elim
  have htr : truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig x) {a} =
      ⟪F.Ω, (pureFieldOrAdj F.toPureWightmanField4D (b a) (α a)
        (poincareTestAct (poincareTrans (x ⟨a, Finset.mem_singleton_self a⟩)) (h a))
        ⟨F.Ω, F.Ω_mem_domain⟩ : H)⟫_ℂ := by
    rw [truncatedExpect_singleton]
    unfold subsetWordExpect wordVacExpect
    rw [subsetList_singleton]; simp [evalPureStarWord, extendBlockConfig]
  dsimp only; rw [hprod, htr, he1 x]

/-- Explicit evaluation of a pair truncated block integral (`|S| = 2`, `a < b₀`). -/
theorem truncatedBlockIntegral_pair {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : StandardWightmanField4D ρ H) {k : ℕ} (b : Fin k → Bool) (α : Fin k → Fin d)
    (h G : Fin k → TestFn4D) {a b₀ : Fin k} (hab : a < b₀) :
    truncatedBlockIntegral F.toPureWightmanField4D b α h G {a, b₀} =
      ⟪(pureFieldOrAdj F.toPureWightmanField4D (!(b a)) (α a) (conjTestFn (schwartzConv4D (h a) (G a)))
        ⟨F.Ω, F.Ω_mem_domain⟩ : H),
       (pureFieldOrAdj F.toPureWightmanField4D (b b₀) (α b₀) (schwartzConv4D (h b₀) (G b₀))
        ⟨F.Ω, F.Ω_mem_domain⟩ : H)⟫_ℂ -
      truncatedBlockIntegral F.toPureWightmanField4D b α h G {a} *
      truncatedBlockIntegral F.toPureWightmanField4D b α h G {b₀} := by
  classical
  have hne : a ≠ b₀ := hab.ne
  let S : Finset (Fin k) := {a, b₀}
  have hS_ne : S.Nonempty := ⟨a, Finset.mem_insert_self a {b₀}⟩
  have hmin : S.min' hS_ne = a := le_antisymm (Finset.min'_le S a (Finset.mem_insert_self a {b₀}))
    (Finset.le_min' S hS_ne a fun y hy => by
      rcases Finset.mem_insert.mp hy with rfl | h2; exact le_rfl; exact (Finset.mem_singleton.mp h2 ▸ hab.le))
  have hfilt : S.powerset.filter (fun I => S.min' hS_ne ∈ I ∧ I ≠ S) = {{a}} := by
    ext I; simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_singleton, hmin]
    constructor
    · rintro ⟨hIS, haI, hneS⟩
      refine Finset.Subset.antisymm (fun y hy => ?_) (Finset.singleton_subset_iff.mpr haI)
      rcases Finset.mem_insert.mp (hIS hy) with rfl | hyb
      · exact Finset.mem_singleton_self y
      · have hyb' : y = b₀ := Finset.mem_singleton.mp hyb
        exfalso; apply hneS; refine Finset.Subset.antisymm hIS fun z hz => ?_
        rcases Finset.mem_insert.mp hz with rfl | hzb; exact haI; exact (Finset.mem_singleton.mp hzb ▸ hyb' ▸ hy)
    · rintro rfl; refine ⟨Finset.singleton_subset_iff.mpr (Finset.mem_insert_self a {b₀}), Finset.mem_singleton_self a, ?_⟩
      intro heq; exact hne (Finset.mem_singleton.mp (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b₀))).symm
  have hsdiff : S \ {a} = {b₀} := by
    ext y; simp only [S, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨fun ⟨h1, h2⟩ => h1.resolve_left h2, fun h => ⟨Or.inr h, h ▸ hne.symm⟩⟩
  have hW2 : ⟪(pureFieldOrAdj F.toPureWightmanField4D (!(b a)) (α a) (conjTestFn (schwartzConv4D (h a) (G a)))
        ⟨F.Ω, F.Ω_mem_domain⟩ : H),
      (pureFieldOrAdj F.toPureWightmanField4D (b b₀) (α b₀) (schwartzConv4D (h b₀) (G b₀))
        ⟨F.Ω, F.Ω_mem_domain⟩ : H)⟫_ℂ =
      ∫ x : {j : Fin k // j ∈ S} → Momentum,
        (∏ j : {j : Fin k // j ∈ S}, G j.1 (x j)) *
          subsetWordExpect F.toPureWightmanField4D b α h (extendBlockConfig x) S := by
    have hadj : ⟪(pureFieldOrAdj F.toPureWightmanField4D (!(b a)) (α a) (conjTestFn (schwartzConv4D (h a) (G a)))
          ⟨F.Ω, F.Ω_mem_domain⟩ : H),
        (pureFieldOrAdj F.toPureWightmanField4D (b b₀) (α b₀) (schwartzConv4D (h b₀) (G b₀))
          ⟨F.Ω, F.Ω_mem_domain⟩ : H)⟫_ℂ =
        ⟪F.Ω, (evalPureStarWord F.toPureWightmanField4D
          (List.ofFn fun i : Fin 2 => (![b a, b b₀] i, ![α a, α b₀] i,
            schwartzConv4D (![h a, h b₀] i) (![G a, G b₀] i))) : H)⟫_ℂ := by
      simp only [List.ofFn_succ, List.ofFn_zero, evalPureStarWord, Matrix.cons_val_zero,
        Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      cases hba : b a
      · have h2 := F.field_adj_inner (α a) (schwartzConv4D (h a) (G a))
          (pureFieldOrAdj F.toPureWightmanField4D (b b₀) (α b₀) (schwartzConv4D (h b₀) (G b₀)) ⟨F.Ω, F.Ω_mem_domain⟩)
          ⟨F.Ω, F.Ω_mem_domain⟩
        change ⟪(F.fieldAdj (α a) (conjTestFn (schwartzConv4D (h a) (G a))) ⟨F.Ω, F.Ω_mem_domain⟩ : H), _⟫_ℂ =
          ⟪F.Ω, (F.field (α a) (schwartzConv4D (h a) (G a)) _ : H)⟫_ℂ
        rw [← inner_conj_symm, ← h2, inner_conj_symm]
      · have hcc : conjTestFn (conjTestFn (schwartzConv4D (h a) (G a))) = schwartzConv4D (h a) (G a) := by
          ext z; simp [conjTestFn_apply]
        have h2 := F.field_adj_inner (α a) (conjTestFn (schwartzConv4D (h a) (G a)))
          ⟨F.Ω, F.Ω_mem_domain⟩
          (pureFieldOrAdj F.toPureWightmanField4D (b b₀) (α b₀) (schwartzConv4D (h b₀) (G b₀)) ⟨F.Ω, F.Ω_mem_domain⟩)
        rw [hcc] at h2; exact h2
    rw [hadj, word_schwartzConv4D_eq_integral F ![b a, b b₀] ![α a, α b₀] ![h a, h b₀] ![G a, G b₀] ⟨F.Ω, F.Ω_mem_domain⟩]
    let e2Idx : {j : Fin k // j ∈ S} ≃ Fin 2 :=
      ⟨fun j => if j.1 = a then 0 else 1,
       fun i => if i = 0 then ⟨a, Finset.mem_insert_self a {b₀}⟩ else ⟨b₀, Finset.mem_insert_of_mem (Finset.mem_singleton_self b₀)⟩,
       fun j => by
         rcases Finset.mem_insert.mp j.2 with h1 | h2
         · ext; simp [h1]
         · have h2' := Finset.mem_singleton.mp h2; ext; simp [h2', hne.symm],
       fun i => by fin_cases i <;> simp [hne.symm]⟩
    let e2 : ({j : Fin k // j ∈ S} → Momentum) ≃ᵐ (Fin 2 → Momentum) :=
      MeasurableEquiv.piCongrLeft (fun _ => Momentum) e2Idx
    have hmp2 : MeasurePreserving e2 volume volume :=
      MeasureTheory.measurePreserving_piCongrLeft (fun _ => (volume : Measure Momentum)) e2Idx
    have he2_0 (x : {j : Fin k // j ∈ S} → Momentum) : e2 x 0 = x ⟨a, Finset.mem_insert_self a {b₀}⟩ := by
      have h1 := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Momentum) e2Idx x ⟨a, Finset.mem_insert_self a {b₀}⟩
      simpa [e2, e2Idx] using h1
    have he2_1 (x : {j : Fin k // j ∈ S} → Momentum) :
        e2 x 1 = x ⟨b₀, Finset.mem_insert_of_mem (Finset.mem_singleton_self b₀)⟩ := by
      have h1 := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Momentum) e2Idx x
        ⟨b₀, Finset.mem_insert_of_mem (Finset.mem_singleton_self b₀)⟩
      simpa [e2, e2Idx, hne.symm] using h1
    rw [← hmp2.integral_comp']
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    have hprod2 : (∏ i : Fin 2, ![G a, G b₀] i (e2 x i)) = ∏ j : {j : Fin k // j ∈ S}, G j.1 (x j) := by
      rw [Fin.prod_univ_two]
      have hsub_prod : (∏ j : {j : Fin k // j ∈ S}, G j.1 (x j)) =
          G a (x ⟨a, Finset.mem_insert_self a {b₀}⟩) * G b₀ (x ⟨b₀, Finset.mem_insert_of_mem (Finset.mem_singleton_self b₀)⟩) := by
        let gG : Fin k → ℂ := fun j => if hj : j ∈ S then G j (x ⟨j, hj⟩) else 1
        have h1 : (∏ j : {j : Fin k // j ∈ S}, G j.1 (x j)) = ∏ j ∈ S, gG j := by
          rw [← Finset.prod_attach S gG]; exact Finset.prod_congr rfl fun j _ => by simp only [gG, dif_pos j.2]
        rw [h1, Finset.prod_pair hne]; simp [gG, S]
      rw [hsub_prod, he2_0 x, he2_1 x]; rfl
    dsimp only; rw [hprod2]; congr 1
    unfold subsetWordExpect wordVacExpect
    rw [subsetList_pair hab]
    simp only [List.ofFn_succ, List.ofFn_zero, List.map_cons, List.map_nil, evalPureStarWord,
      Matrix.cons_val_zero, Fin.succ_zero_eq_one, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      he2_0 x, he2_1 x]
    have hxa : extendBlockConfig x a = x ⟨a, Finset.mem_insert_self a {b₀}⟩ := by
      simp [extendBlockConfig, S]
    have hxb : extendBlockConfig x b₀ = x ⟨b₀, Finset.mem_insert_of_mem (Finset.mem_singleton_self b₀)⟩ := by
      simp [extendBlockConfig, S]
    rw [hxa, hxb]
  have hdisj_ab : Disjoint ({a} : Finset (Fin k)) {b₀} := Finset.disjoint_singleton.mpr hne
  have hunion_ab : ({a} : Finset (Fin k)) ∪ {b₀} = S := by ext y; simp [S]
  let eUIdx : {j : Fin k // j ∈ S} ≃ {j : Fin k // j ∈ ({a} : Finset (Fin k)) ∪ {b₀}} :=
    Equiv.subtypeEquivRight fun j => by rw [hunion_ab]
  let eU : ({j : Fin k // j ∈ S} → Momentum) ≃ᵐ ({j : Fin k // j ∈ ({a} : Finset (Fin k)) ∪ {b₀}} → Momentum) :=
    MeasurableEquiv.piCongrLeft (fun _ => Momentum) eUIdx
  have hmpU : MeasurePreserving eU volume volume :=
    MeasureTheory.measurePreserving_piCongrLeft (fun _ => (volume : Measure Momentum)) eUIdx
  have heU (x : {j : Fin k // j ∈ S} → Momentum) (j : Fin k)
      (hj1 : j ∈ ({a} : Finset (Fin k)) ∪ {b₀}) (hj2 : j ∈ S) :
      eU x ⟨j, hj1⟩ = x ⟨j, hj2⟩ :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Momentum) eUIdx x ⟨j, hj2⟩
  obtain ⟨hprod_int, hprod_eq⟩ := integrable_and_integral_pi_disjoint_union hdisj_ab
    (fun x₁ => (∏ j : {j : Fin k // j ∈ ({a} : Finset (Fin k))}, G j.1 (x₁ j)) *
      truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig x₁) {a})
    (fun x₂ => (∏ j : {j : Fin k // j ∈ ({b₀} : Finset (Fin k))}, G j.1 (x₂ j)) *
      truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig x₂) {b₀})
    (integrable_truncatedBlock F b α h G {a}) (integrable_truncatedBlock F b α h G {b₀})
  have hprod_S_int : Integrable (fun x : {j : Fin k // j ∈ S} → Momentum =>
      ((∏ j : {j : Fin k // j ∈ ({a} : Finset (Fin k))}, G j.1 (eU x ⟨j.1, Finset.mem_union_left _ j.2⟩)) *
        truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig (fun j => eU x ⟨j.1, Finset.mem_union_left _ j.2⟩)) {a}) *
      ((∏ j : {j : Fin k // j ∈ ({b₀} : Finset (Fin k))}, G j.1 (eU x ⟨j.1, Finset.mem_union_right _ j.2⟩)) *
        truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig (fun j => eU x ⟨j.1, Finset.mem_union_right _ j.2⟩)) {b₀})) volume :=
    hmpU.integrable_comp_of_integrable hprod_int
  have hprod_S_eq : (∫ x : {j : Fin k // j ∈ S} → Momentum,
      ((∏ j : {j : Fin k // j ∈ ({a} : Finset (Fin k))}, G j.1 (eU x ⟨j.1, Finset.mem_union_left _ j.2⟩)) *
        truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig (fun j => eU x ⟨j.1, Finset.mem_union_left _ j.2⟩)) {a}) *
      ((∏ j : {j : Fin k // j ∈ ({b₀} : Finset (Fin k))}, G j.1 (eU x ⟨j.1, Finset.mem_union_right _ j.2⟩)) *
        truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig (fun j => eU x ⟨j.1, Finset.mem_union_right _ j.2⟩)) {b₀})) =
      truncatedBlockIntegral F.toPureWightmanField4D b α h G {a} *
      truncatedBlockIntegral F.toPureWightmanField4D b α h G {b₀} := by
    rw [hmpU.integral_comp' (g := fun y =>
      ((∏ j : {j : Fin k // j ∈ ({a} : Finset (Fin k))}, G j.1 (y ⟨j.1, Finset.mem_union_left _ j.2⟩)) *
        truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig (fun j => y ⟨j.1, Finset.mem_union_left _ j.2⟩)) {a}) *
      ((∏ j : {j : Fin k // j ∈ ({b₀} : Finset (Fin k))}, G j.1 (y ⟨j.1, Finset.mem_union_right _ j.2⟩)) *
        truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig (fun j => y ⟨j.1, Finset.mem_union_right _ j.2⟩)) {b₀})),
      hprod_eq]; rfl
  have hadd_pt (x : {j : Fin k // j ∈ S} → Momentum) :
      (∏ j : {j : Fin k // j ∈ S}, G j.1 (x j)) * subsetWordExpect F.toPureWightmanField4D b α h (extendBlockConfig x) S =
      (∏ j : {j : Fin k // j ∈ S}, G j.1 (x j)) * truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig x) S +
      ((∏ j : {j : Fin k // j ∈ ({a} : Finset (Fin k))}, G j.1 (eU x ⟨j.1, Finset.mem_union_left _ j.2⟩)) *
        truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig (fun j => eU x ⟨j.1, Finset.mem_union_left _ j.2⟩)) {a}) *
      ((∏ j : {j : Fin k // j ∈ ({b₀} : Finset (Fin k))}, G j.1 (eU x ⟨j.1, Finset.mem_union_right _ j.2⟩)) *
        truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig (fun j => eU x ⟨j.1, Finset.mem_union_right _ j.2⟩)) {b₀}) := by
    rw [truncatedExpect_nonempty F.toPureWightmanField4D b α h _ hS_ne, hfilt, Finset.sum_singleton, hsdiff,
      ← truncatedExpect_singleton F.toPureWightmanField4D b α h _ b₀]
    have hprod_ab : (∏ j : {j : Fin k // j ∈ S}, G j.1 (x j)) =
        (∏ j : {j : Fin k // j ∈ ({a} : Finset (Fin k))}, G j.1 (eU x ⟨j.1, Finset.mem_union_left _ j.2⟩)) *
        (∏ j : {j : Fin k // j ∈ ({b₀} : Finset (Fin k))}, G j.1 (eU x ⟨j.1, Finset.mem_union_right _ j.2⟩)) := by
      let gG : Fin k → ℂ := fun j => if hj : j ∈ S then G j (x ⟨j, hj⟩) else 1
      have h1 : (∏ j : {j : Fin k // j ∈ S}, G j.1 (x j)) = ∏ j ∈ S, gG j := by
        rw [← Finset.prod_attach S gG]; exact Finset.prod_congr rfl fun j _ => by simp only [gG, dif_pos j.2]
      have h2 : (∏ j : {j : Fin k // j ∈ ({a} : Finset (Fin k))}, G j.1 (eU x ⟨j.1, Finset.mem_union_left _ j.2⟩)) =
          G a (x ⟨a, Finset.mem_insert_self a {b₀}⟩) := by
        rw [Fintype.prod_eq_single ⟨a, Finset.mem_singleton_self a⟩
          fun j hj => (hj (Subtype.ext (Finset.mem_singleton.mp j.2))).elim]
        exact congr_arg (G a) (heU x a _ _)
      have h3 : (∏ j : {j : Fin k // j ∈ ({b₀} : Finset (Fin k))}, G j.1 (eU x ⟨j.1, Finset.mem_union_right _ j.2⟩)) =
          G b₀ (x ⟨b₀, Finset.mem_insert_of_mem (Finset.mem_singleton_self b₀)⟩) := by
        rw [Fintype.prod_eq_single ⟨b₀, Finset.mem_singleton_self b₀⟩
          fun j hj => (hj (Subtype.ext (Finset.mem_singleton.mp j.2))).elim]
        exact congr_arg (G b₀) (heU x b₀ _ _)
      rw [h1, Finset.prod_pair hne, h2, h3]; simp [gG, S]
    have hTa : truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig x) {a} =
        truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig (fun j => eU x ⟨j.1, Finset.mem_union_left _ j.2⟩)) {a} :=
      truncatedExpect_congr_on _ _ _ _ fun j hj => by
        have hm : j ∈ S := Finset.mem_insert.mpr (Or.inl (Finset.mem_singleton.mp hj))
        simp only [extendBlockConfig, dif_pos hm, dif_pos hj, heU x j _ hm]
    have hTb : truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig x) {b₀} =
        truncatedExpect F.toPureWightmanField4D b α h (extendBlockConfig (fun j => eU x ⟨j.1, Finset.mem_union_right _ j.2⟩)) {b₀} :=
      truncatedExpect_congr_on _ _ _ _ fun j hj => by
        have hm : j ∈ S := Finset.mem_insert_of_mem hj
        simp only [extendBlockConfig, dif_pos hm, dif_pos hj, heU x j _ hm]
    rw [mul_sub, hTa, hTb, hprod_ab]; ring
  rw [hW2]; simp_rw [hadd_pt]
  rw [integral_add (integrable_truncatedBlock F b α h G S) hprod_S_int, hprod_S_eq]
  change _ = (truncatedBlockIntegral F.toPureWightmanField4D b α h G S + _) - _; ring

end
end SymmetryPhysics.Spacetime.Wightman.HaagRuelle4D
