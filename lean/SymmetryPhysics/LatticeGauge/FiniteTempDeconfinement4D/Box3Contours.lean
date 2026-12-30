/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D.Box3Poincare

/-!
# Plaquette-Connected 3D Contours & 3-Leg Cube-Injection Isoperimetry on `[0, M)^3`

Provides the combinatorial contour and isoperimetry machinery on `[0, M)^3` for large-`β` Peierls
deconfinement:
1. `box3EdgeNbrs`, `box3EdgeNbrs_symm`, `card_box3EdgeNbrs_le_12`: symmetric plaquette-adjacency
   graph on `Box3Edge M` of degree `≤ 12`.
2. `box3Comp`, `isBox3Cocycle_restrict_comp`, `exists_separating_comp`: restricting `box3Grad σ`
   to any plaquette-connected component `Γ` yields a 1-cocycle, and if `σ x ≠ σ y` then some
   component `Γ` already separates `x` and `y`.
3. `box3Dist`, `exists_edge_near_of_spin_ne`: 3-leg cube-injection isoperimetry proving that if
   `σ x ≠ σ y`, then `supp(box3Grad σ)` contains an edge within `ℓ_∞`-distance `≤ |supp(dσ)|` of
   either `x` or `y` (uniformly in `M`).
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D

open scoped BigOperators

section Box3Contours

/-- Plaquettes in `[0, M)^3` incident to a given edge `e`. -/
def incidentBox3Plaqs {M : ℕ} (e : Box3Edge M) : Finset (Box3Plaq M) :=
  Finset.univ.filter fun p => e ∈ p.edges

/-- Symmetric plaquette-adjacency neighborhood of an edge in `[0, M)^3`. -/
def box3EdgeNbrs {M : ℕ} (e : Box3Edge M) : Finset (Box3Edge M) :=
  (incidentBox3Plaqs e).biUnion fun p => p.edges.erase e

lemma mem_box3EdgeNbrs_iff {M : ℕ} {e₁ e₂ : Box3Edge M} :
    e₂ ∈ box3EdgeNbrs e₁ ↔ e₂ ≠ e₁ ∧ ∃ p : Box3Plaq M, e₁ ∈ p.edges ∧ e₂ ∈ p.edges := by
  simp only [box3EdgeNbrs, incidentBox3Plaqs, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and, Finset.mem_erase]
  exact ⟨fun ⟨p, h1, hne, h2⟩ => ⟨hne, p, h1, h2⟩, fun ⟨hne, p, h1, h2⟩ => ⟨p, h1, hne, h2⟩⟩

lemma box3EdgeNbrs_symm {M : ℕ} {e₁ e₂ : Box3Edge M} :
    e₂ ∈ box3EdgeNbrs e₁ ↔ e₁ ∈ box3EdgeNbrs e₂ := by
  simp only [mem_box3EdgeNbrs_iff]
  exact ⟨fun ⟨hne, p, h1, h2⟩ => ⟨hne.symm, p, h2, h1⟩,
    fun ⟨hne, p, h2, h1⟩ => ⟨hne.symm, p, h1, h2⟩⟩

/-- Each edge of `[0, M)^3` lies on at most `4` plaquettes. -/
lemma card_incidentBox3Plaqs_le_4 {M : ℕ} (e : Box3Edge M) :
    (incidentBox3Plaqs e).card ≤ 4 := by
  let otherDir : { p : Box3Plaq M // p ∈ incidentBox3Plaqs e } →
      { j : Fin 3 // j ≠ e.1.2 } × Bool := fun ⟨p, _⟩ =>
    if h1 : p.1.2.1 = e.1.2 then
      (⟨p.1.2.2, by rw [← h1]; exact p.2.1.ne'⟩, decide (p.1.1 = e.1.1))
    else
      (⟨p.1.2.1, h1⟩, decide (p.1.1 = e.1.1))
  have hDirEq : ∀ p : Box3Plaq M, e ∈ p.edges → p.1.2.1 = e.1.2 ∨ p.1.2.2 = e.1.2 := fun p hp => by
    simp only [Box3Plaq.edges, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h | h | h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hBaseEq : ∀ p : Box3Plaq M, e ∈ p.edges →
      (p.1.1 = e.1.1) ∨
      (p.1.2.1 = e.1.2 ∧ box3Step p.1.1 p.1.2.2 p.2.2.2 = e.1.1) ∨
      (p.1.2.2 = e.1.2 ∧ box3Step p.1.1 p.1.2.1 p.2.2.1 = e.1.1) := fun p hp => by
    simp only [Box3Plaq.edges, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with h | h | h | h <;> rw [h]
    · exact Or.inl rfl
    · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inl rfl
  have hInj : Function.Injective otherDir := fun ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ hEq => by
    have hM1 : e ∈ p₁.edges := (Finset.mem_filter.mp hp₁).2
    have hM2 : e ∈ p₂.edges := (Finset.mem_filter.mp hp₂).2
    have hDirs : p₁.1.2 = p₂.1.2 := by
      have hO := congrArg (fun q => q.1.1) hEq
      dsimp only [otherDir] at hO
      split_ifs at hO with h1 h2 h2
      · dsimp only at hO; exact Prod.ext (h1.trans h2.symm) hO
      · dsimp only at hO; exfalso
        have h2' : p₂.1.2.2 = e.1.2 := (hDirEq p₂ hM2).resolve_left h2
        have hlt1 := p₁.2.1; have hlt2 := p₂.2.1
        rw [h1] at hlt1; rw [h2', ← hO] at hlt2; exact lt_asymm hlt1 hlt2
      · dsimp only at hO; exfalso
        have h1' : p₁.1.2.2 = e.1.2 := (hDirEq p₁ hM1).resolve_left h1
        have hlt1 := p₁.2.1; have hlt2 := p₂.2.1
        rw [h2] at hlt2; rw [h1', hO] at hlt1; exact lt_asymm hlt1 hlt2
      · dsimp only at hO
        have h1' : p₁.1.2.2 = e.1.2 := (hDirEq p₁ hM1).resolve_left h1
        have h2' : p₂.1.2.2 = e.1.2 := (hDirEq p₂ hM2).resolve_left h2
        exact Prod.ext hO (h1'.trans h2'.symm)
    have hBool : decide (p₁.1.1 = e.1.1) = decide (p₂.1.1 = e.1.1) := by
      have hB := congrArg Prod.snd hEq
      dsimp only [otherDir] at hB
      split_ifs at hB <;> exact hB
    have hSite : p₁.1.1 = p₂.1.1 := by
      by_cases h1 : p₁.1.1 = e.1.1
      · have h2 : p₂.1.1 = e.1.1 := of_decide_eq_true (hBool.symm.trans (decide_eq_true h1))
        exact h1.trans h2.symm
      · have h2 : p₂.1.1 ≠ e.1.1 := fun hc => h1 (of_decide_eq_true (hBool.trans (decide_eq_true hc)))
        have hS1 := (hBaseEq p₁ hM1).resolve_left h1
        have hS2 := (hBaseEq p₂ hM2).resolve_left h2
        have hStepInj : ∀ (s₁ s₂ : Box3Site M) (k₁ k₂ : Fin 3) (hk1 : (s₁ k₁).val + 1 < M) (hk2 : (s₂ k₂).val + 1 < M),
            k₁ = k₂ → box3Step s₁ k₁ hk1 = box3Step s₂ k₂ hk2 → s₁ = s₂ := fun s₁ s₂ k₁ k₂ hk1 hk2 hk h => by
          subst hk
          funext l; by_cases hlk : l = k₁
          · subst hlk
            have := congrArg Fin.val (congrFun h l)
            simp only [box3Step_apply_self] at this
            exact Fin.ext (by omega)
          · have := congrFun h l
            simpa [box3Step_apply_ne, hlk] using this
        rcases hS1 with ⟨ha1, hb1⟩ | ⟨ha1, hb1⟩ <;> rcases hS2 with ⟨ha2, hb2⟩ | ⟨ha2, hb2⟩
        · exact hStepInj _ _ _ _ p₁.2.2.2 p₂.2.2.2 (congrArg Prod.snd hDirs) (hb1.trans hb2.symm)
        · exfalso; have := congrArg Prod.fst hDirs; rw [ha1, ← ha2] at this; exact p₂.2.1.ne' this
        · exfalso; have := congrArg Prod.fst hDirs; rw [ha2, ← ha1] at this; exact p₁.2.1.ne this
        · exact hStepInj _ _ _ _ p₁.2.2.1 p₂.2.2.1 (congrArg Prod.fst hDirs) (hb1.trans hb2.symm)
    exact Subtype.ext (Subtype.ext (Prod.ext hSite hDirs))
  calc (incidentBox3Plaqs e).card = Fintype.card { p : Box3Plaq M // p ∈ incidentBox3Plaqs e } :=
        (Fintype.card_coe _).symm
    _ ≤ Fintype.card ({ j : Fin 3 // j ≠ e.1.2 } × Bool) := Fintype.card_le_of_injective otherDir hInj
    _ = 4 := by
      rw [Fintype.card_prod, Fintype.card_bool]
      have h2 : Fintype.card { j : Fin 3 // j ≠ e.1.2 } = 2 := by
        have hF : ∀ d : Fin 3, (Finset.univ.filter (fun j : Fin 3 => j ≠ d)).card = 2 := by
          intro d; fin_cases d <;> decide
        simpa [Fintype.card_subtype] using hF e.1.2
      rw [h2]

/-- **Degree bound (`D ≤ 12`):** every edge of `[0, M)^3` has at most `12` plaquette-adjacent neighbors. -/
lemma card_box3EdgeNbrs_le_12 {M : ℕ} (e : Box3Edge M) : (box3EdgeNbrs e).card ≤ 12 := by
  calc (box3EdgeNbrs e).card
      ≤ ∑ p ∈ incidentBox3Plaqs e, (p.edges.erase e).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ incidentBox3Plaqs e, 3 := Finset.sum_le_sum fun p hp => by
        have hm : e ∈ p.edges := (Finset.mem_filter.mp hp).2
        have hc : p.edges.card ≤ 4 := by
          unfold Box3Plaq.edges
          exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ
            ((Finset.card_insert_le _ _).trans (Nat.succ_le_succ
              ((Finset.card_insert_le _ _).trans (by simp)))))
        rw [Finset.card_erase_of_mem hm]; omega
    _ = (incidentBox3Plaqs e).card * 3 := by simp
    _ ≤ 4 * 3 := Nat.mul_le_mul_right 3 (card_incidentBox3Plaqs_le_4 e)

/-- Support of `box3Grad σ` in `[0, M)^3`. -/
def box3GradSupp {M N : ℕ} (σ : Box3Site M → ZMod N) : Finset (Box3Edge M) :=
  Finset.univ.filter fun e => box3Grad σ e ≠ 0

/-- Plaquette-connected component of an edge `e₀` inside `S`. -/
noncomputable def box3Comp {M : ℕ} (S : Finset (Box3Edge M)) (e₀ : Box3Edge M) : Finset (Box3Edge M) := by
  classical
  exact S.filter fun e => Relation.ReflTransGen (adjIn box3EdgeNbrs S) e₀ e

lemma mem_box3Comp_iff {M : ℕ} {S : Finset (Box3Edge M)} {e₀ e : Box3Edge M} :
    e ∈ box3Comp S e₀ ↔ e ∈ S ∧ Relation.ReflTransGen (adjIn box3EdgeNbrs S) e₀ e := by
  classical simp [box3Comp]

lemma adjIn_box3EdgeNbrs_symm {M : ℕ} {S : Finset (Box3Edge M)} {a b : Box3Edge M}
    (h : adjIn box3EdgeNbrs S a b) : adjIn box3EdgeNbrs S b a :=
  ⟨h.2.1, h.1, box3EdgeNbrs_symm.mp h.2.2⟩

lemma reflTransGen_box3_symm {M : ℕ} {S : Finset (Box3Edge M)} {a b : Box3Edge M}
    (h : Relation.ReflTransGen (adjIn box3EdgeNbrs S) a b) :
    Relation.ReflTransGen (adjIn box3EdgeNbrs S) b a := by
  induction h with
  | refl => exact .refl
  | tail _ hbc ih => exact (Relation.ReflTransGen.single (adjIn_box3EdgeNbrs_symm hbc)).trans ih

lemma box3Comp_eq_of_mem {M : ℕ} {S : Finset (Box3Edge M)} {e₁ e₂ : Box3Edge M}
    (h : e₂ ∈ box3Comp S e₁) : box3Comp S e₂ = box3Comp S e₁ := by
  ext e; simp only [mem_box3Comp_iff]
  have h12 := (mem_box3Comp_iff.mp h).2
  exact ⟨fun ⟨he, h2e⟩ => ⟨he, h12.trans h2e⟩,
    fun ⟨he, h1e⟩ => ⟨he, (reflTransGen_box3_symm h12).trans h1e⟩⟩

/-- Restriction of a 1-cocycle `box3Grad σ` to a plaquette-connected component `Γ` of its support
is STILL a 1-cocycle. -/
lemma isBox3Cocycle_restrict_comp {M N : ℕ} (σ : Box3Site M → ZMod N) {e₀ : Box3Edge M}
    (_he₀ : e₀ ∈ box3GradSupp σ) :
    IsBox3Cocycle (fun e => if e ∈ box3Comp (box3GradSupp σ) e₀ then box3Grad σ e else 0) := by
  set S := box3GradSupp σ
  set Γ := box3Comp S e₀
  intro p
  by_cases hHit : ∃ e ∈ p.edges, e ∈ Γ
  · rcases hHit with ⟨e₁, he1p, he1Γ⟩
    have hAgree : ∀ e ∈ p.edges,
        (if e ∈ Γ then box3Grad σ e else 0) = box3Grad σ e := fun e hep => by
      by_cases h0 : box3Grad σ e = 0
      · simp [h0]
      · have heS : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩
        have heΓ : e ∈ Γ := by
          by_cases hEq : e = e₁
          · exact hEq ▸ he1Γ
          · have hAdj : e ∈ box3EdgeNbrs e₁ := mem_box3EdgeNbrs_iff.mpr ⟨hEq, p, he1p, hep⟩
            have h1 := mem_box3Comp_iff.mp he1Γ
            exact mem_box3Comp_iff.mpr ⟨heS, h1.2.tail ⟨h1.1, heS, hAdj⟩⟩
        simp [heΓ]
    unfold box3Curl; dsimp only
    rw [hAgree p.e1 (by simp [Box3Plaq.edges]), hAgree p.e2 (by simp [Box3Plaq.edges]),
      hAgree p.e3 (by simp [Box3Plaq.edges]), hAgree p.e4 (by simp [Box3Plaq.edges])]
    exact box3Curl_box3Grad σ p
  · push Not at hHit
    unfold box3Curl; dsimp only
    rw [if_neg (hHit p.e1 (by simp [Box3Plaq.edges])), if_neg (hHit p.e2 (by simp [Box3Plaq.edges])),
      if_neg (hHit p.e3 (by simp [Box3Plaq.edges])), if_neg (hHit p.e4 (by simp [Box3Plaq.edges]))]
    ring

/-- If `σ x ≠ σ y`, there is a plaquette-connected component `Γ` of `box3GradSupp σ` whose
restricted cocycle potential `σ_Γ` already separates `x` and `y` (`σ_Γ x ≠ σ_Γ y`). -/
theorem exists_separating_comp {M N : ℕ} [NeZero M] (σ : Box3Site M → ZMod N)
    {x y : Box3Site M} (hxy : σ x ≠ σ y) :
    ∃ e₀ ∈ box3GradSupp σ,
      let Γ := box3Comp (box3GradSupp σ) e₀
      let cΓ : Box3Edge M → ZMod N := fun e => if e ∈ Γ then box3Grad σ e else 0
      box3Integrate cΓ x ≠ box3Integrate cΓ y := by
  classical
  set S := box3GradSupp σ
  let comps : Finset (Finset (Box3Edge M)) := S.image (box3Comp S)
  let cOf : Finset (Box3Edge M) → Box3Edge M → ZMod N :=
    fun Γ e => if e ∈ Γ then box3Grad σ e else 0
  have hSumGrad : ∀ e : Box3Edge M, box3Grad σ e = ∑ Γ ∈ comps, cOf Γ e := fun e => by
    by_cases he : e ∈ S
    · have hMem : box3Comp S e ∈ comps := Finset.mem_image.mpr ⟨e, he, rfl⟩
      rw [Finset.sum_eq_single (box3Comp S e)]
      · have hSelf : e ∈ box3Comp S e := mem_box3Comp_iff.mpr ⟨he, .refl⟩
        simp [cOf, hSelf]
      · intro Γ hΓ hne
        simp only [cOf, ite_eq_right_iff]
        intro heΓ
        rcases Finset.mem_image.mp hΓ with ⟨e', _, rfl⟩
        exact (hne (box3Comp_eq_of_mem heΓ).symm).elim
      · intro hAbs; exact (hAbs hMem).elim
    · have h0 : box3Grad σ e = 0 := by
        by_contra hnz; exact he (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩)
      rw [h0]; symm
      exact Finset.sum_eq_zero fun Γ _ => by simp [cOf, h0]
  have hSumInt : ∀ s : Box3Site M,
      box3Integrate (box3Grad σ) s = ∑ Γ ∈ comps, box3Integrate (cOf Γ) s := fun s => by
    unfold box3Integrate box3IntegrateCoords
    simp_rw [hSumGrad]
    simp only [Finset.sum_add_distrib]
    congr 1; congr 1
    · exact Finset.sum_comm
    · exact Finset.sum_comm
    · exact Finset.sum_comm
  have hNe : box3Integrate (box3Grad σ) x ≠ box3Integrate (box3Grad σ) y := by
    rw [box3Integrate_box3Grad, box3Integrate_box3Grad]
    intro hEq; exact hxy (sub_left_inj.mp hEq)
  rw [hSumInt x, hSumInt y] at hNe
  by_contra hAll; push Not at hAll
  apply hNe
  refine Finset.sum_congr rfl fun Γ hΓ => ?_
  rcases Finset.mem_image.mp hΓ with ⟨e₀, he₀, rfl⟩
  exact not_not.mp (hAll e₀ he₀)

end Box3Contours

/-! ### 3. 3-Leg Cube-Injection Isoperimetry on `[0, M)^3` -/

section CubeIsoperimetry

/-- Absolute distance between two natural numbers. -/
def natDist (a b : ℕ) : ℕ := Int.natAbs ((a : ℤ) - (b : ℤ))

/-- `ℓ_∞` distance on `[0, M)^3`. -/
def box3Dist {M : ℕ} (s t : Box3Site M) : ℕ :=
  max (max (natDist (s 0).val (t 0).val) (natDist (s 1).val (t 1).val))
    (natDist (s 2).val (t 2).val)

lemma box3Dist_coord_le {M : ℕ} (s t : Box3Site M) (i : Fin 3) :
    natDist (s i).val (t i).val ≤ box3Dist s t := by
  unfold box3Dist; fin_cases i
  · exact le_trans (le_max_left _ _) (le_max_left _ _)
  · exact le_trans (le_max_right _ _) (le_max_left _ _)
  · exact le_max_right _ _

lemma box3Dist_lt_M {M : ℕ} (s t : Box3Site M) : box3Dist s t < M := by
  unfold box3Dist natDist
  have h0 := (s 0).isLt; have h0' := (t 0).isLt
  have h1 := (s 1).isLt; have h1' := (t 1).isLt
  have h2 := (s 2).isLt; have h2' := (t 2).isLt
  simp only [max_lt_iff]
  omega

/-- Along any 1D axis-aligned segment where `σ` changes value, some edge in that direction lies
in `box3GradSupp σ` and shares the other two coordinates. -/
private lemma exists_edge_on_1d_seg {M N : ℕ} (σ : Box3Site M → ZMod N) (s : Box3Site M)
    (i : Fin 3) (a b : Fin M)
    (hne : σ (Function.update s i a) ≠ σ (Function.update s i b)) :
    ∃ e ∈ box3GradSupp σ, e.1.2 = i ∧ ∀ j : Fin 3, j ≠ i → e.1.1 j = s j := by
  by_contra hNo; push Not at hNo
  apply hne
  rcases le_total a.val b.val with hab | hba
  · exact (box3_eq_of_grad_zero_seg σ s i hab b.isLt fun t ht1 ht2 => by
      by_contra hnz
      have hMem : ⟨(Function.update s i ⟨t, lt_trans ht2 b.isLt⟩, i), by
          dsimp only; rw [Function.update_self]; exact lt_of_le_of_lt ht2 b.isLt⟩ ∈ box3GradSupp σ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
      rcases hNo _ hMem rfl with ⟨j, hji, hNe⟩
      exact hNe (by simp [hji])).symm
  · exact box3_eq_of_grad_zero_seg σ s i hba a.isLt fun t ht1 ht2 => by
      by_contra hnz
      have hMem : ⟨(Function.update s i ⟨t, lt_trans ht2 a.isLt⟩, i), by
          dsimp only; rw [Function.update_self]; exact lt_of_le_of_lt ht2 a.isLt⟩ ∈ box3GradSupp σ :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
      rcases hNo _ hMem rfl with ⟨j, hji, hNe⟩
      exact hNe (by simp [hji])

/-- **3-Leg Cube-Injection Isoperimetry (`∀ M, σ, x, y`):**
if `σ x ≠ σ y`, then `Γ := box3GradSupp σ` contains at least one edge whose source lies within
`ℓ_∞`-distance `≤ Γ.card` of either `x` or `y`. -/
theorem exists_edge_near_of_spin_ne {M N : ℕ} (σ : Box3Site M → ZMod N)
    {x y : Box3Site M} (hxy : σ x ≠ σ y) :
    ∃ e ∈ box3GradSupp σ,
      box3Dist x e.src ≤ (box3GradSupp σ).card ∨ box3Dist y e.src ≤ (box3GradSupp σ).card := by
  classical
  set Γ := box3GradSupp σ
  have hMpos : 0 < M := lt_of_le_of_lt (Nat.zero_le _) (x 0).isLt
  have : NeZero M := ⟨Nat.pos_iff_ne_zero.mp hMpos⟩
  have hΓne : Γ.Nonempty := by
    by_contra hEmp
    rw [Finset.not_nonempty_iff_eq_empty] at hEmp
    have hZero : ∀ e : Box3Edge M, box3Grad σ e = 0 := fun e => by
      by_contra hnz
      have : e ∈ Γ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
      rw [hEmp] at this; exact Finset.notMem_empty e this
    exact hxy ((box3_const_of_grad_zero hZero x).trans (box3_const_of_grad_zero hZero y).symm)
  by_contra hFar; push Not at hFar
  set r : ℕ := Γ.card + 1
  rcases hΓne with ⟨e₀, he₀⟩
  have hrLeM : r ≤ M := by
    have h1 := (hFar e₀ he₀).1
    have h2 := box3Dist_lt_M x e₀.src
    omega
  let a : Fin 3 → ℕ := fun i => min (x i).val (M - r)
  let b : Fin 3 → ℕ := fun i => min (y i).val (M - r)
  have haLt : ∀ (i : Fin 3) (δ : Fin r), a i + δ.val < M := fun i δ => by
    have := δ.isLt; simp only [a]; omega
  have hbLt : ∀ (i : Fin 3) (δ : Fin r), b i + δ.val < M := fun i δ => by
    have := δ.isLt; simp only [b]; omega
  let u : (Fin 3 → Fin r) → Box3Site M := fun δ i => ⟨a i + (δ i).val, haLt i (δ i)⟩
  let v : (Fin 3 → Fin r) → Box3Site M := fun δ i => ⟨b i + (δ i).val, hbLt i (δ i)⟩
  have hConstCube : ∀ (c : Box3Site M) (base : Fin 3 → ℕ)
      (hBase : ∀ i, base i = min (c i).val (M - r))
      (hClear : ∀ e ∈ Γ, r ≤ box3Dist c e.src) (s : Box3Site M),
      (∀ i, base i ≤ (s i).val ∧ (s i).val < base i + r) → σ s = σ c := by
    intro c base hBase hClear s hs
    have hInCube : ∀ (w : Box3Site M), (∀ i, base i ≤ (w i).val ∧ (w i).val < base i + r) →
        box3Dist c w < r := fun w hw => by
      have hCoord : ∀ i, natDist (c i).val (w i).val < r := fun i => by
        have h1 := hw i; have h2 := hBase i; have h3 := (c i).isLt
        unfold natDist; omega
      unfold box3Dist; simp only [max_lt_iff]
      exact ⟨⟨hCoord 0, hCoord 1⟩, hCoord 2⟩
    have hStepEq : ∀ (w : Box3Site M) (i : Fin 3) (t : Fin M),
        (∀ j, base j ≤ (w j).val ∧ (w j).val < base j + r) →
        (base i ≤ t.val ∧ t.val < base i + r) →
        σ (Function.update w i t) = σ w := fun w i t hw ht => by
      by_contra hne
      rcases le_total (w i).val t.val with hle | hge
      · apply hne
        simpa only [Function.update_eq_self] using
          box3_eq_of_grad_zero_seg σ w i hle t.isLt fun k hk1 hk2 => by
            by_contra hnz
            have hMem : ⟨(Function.update w i ⟨k, lt_trans hk2 t.isLt⟩, i), by
                dsimp only; rw [Function.update_self]; exact lt_of_le_of_lt hk2 t.isLt⟩ ∈ Γ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
            have hDist := hInCube (Function.update w i ⟨k, lt_trans hk2 t.isLt⟩) fun j => by
              by_cases hji : j = i
              · subst hji; simp; have := hw j; omega
              · simp [hji]; exact hw j
            exact not_lt_of_ge (hClear _ hMem) hDist
      · apply hne; symm
        simpa only [Function.update_eq_self] using
          box3_eq_of_grad_zero_seg σ w i hge (w i).isLt fun k hk1 hk2 => by
            by_contra hnz
            have hMem : ⟨(Function.update w i ⟨k, lt_trans hk2 (w i).isLt⟩, i), by
                dsimp only; rw [Function.update_self]; exact lt_of_le_of_lt hk2 (w i).isLt⟩ ∈ Γ :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnz⟩
            have hDist := hInCube (Function.update w i ⟨k, lt_trans hk2 (w i).isLt⟩) fun j => by
              by_cases hji : j = i
              · subst hji; simp; have := hw j; omega
              · simp [hji]; exact hw j
            exact not_lt_of_ge (hClear _ hMem) hDist
    have hcIn : ∀ i, base i ≤ (c i).val ∧ (c i).val < base i + r := fun i => by
      have := hBase i; have := (c i).isLt; omega
    have h0 := hStepEq s 0 (c 0) hs (hcIn 0)
    have hs1 : ∀ j, base j ≤ (Function.update s 0 (c 0) j).val ∧ (Function.update s 0 (c 0) j).val < base j + r :=
      fun j => by by_cases hj : j = 0 <;> simp [hj, hs, hcIn]
    have h1 := hStepEq (Function.update s 0 (c 0)) 1 (c 1) hs1 (hcIn 1)
    have hs2 : ∀ j, base j ≤ (Function.update (Function.update s 0 (c 0)) 1 (c 1) j).val ∧
        (Function.update (Function.update s 0 (c 0)) 1 (c 1) j).val < base j + r :=
      fun j => by by_cases h0j : j = 0 <;> by_cases h1j : j = 1 <;> simp [h0j, h1j, hs, hcIn]
    have h2 := hStepEq (Function.update (Function.update s 0 (c 0)) 1 (c 1)) 2 (c 2) hs2 (hcIn 2)
    have hEnd : Function.update (Function.update (Function.update s 0 (c 0)) 1 (c 1)) 2 (c 2) = c := by
      funext j; fin_cases j <;> rfl
    rw [← h0, ← h1, ← h2, hEnd]
  have hPick : ∀ δ : Fin 3 → Fin r,
      ∃ e ∈ Γ,
        (e.1.2 = 0 ∧ e.1.1 1 = u δ 1 ∧ e.1.1 2 = u δ 2) ∨
        (e.1.2 = 1 ∧ e.1.1 0 = v δ 0 ∧ e.1.1 2 = u δ 2) ∨
        (e.1.2 = 2 ∧ e.1.1 0 = v δ 0 ∧ e.1.1 1 = v δ 1) := fun δ => by
    have hu : σ (u δ) = σ x := hConstCube x a (fun _ => rfl) (fun e he => (hFar e he).1) (u δ)
      (fun i => ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (δ i).isLt _⟩)
    have hv : σ (v δ) = σ y := hConstCube y b (fun _ => rfl) (fun e he => (hFar e he).2) (v δ)
      (fun i => ⟨Nat.le_add_right _ _, Nat.add_lt_add_left (δ i).isLt _⟩)
    let w1 : Box3Site M := mkBox3Site (v δ 0) (u δ 1) (u δ 2)
    let w2 : Box3Site M := mkBox3Site (v δ 0) (v δ 1) (u δ 2)
    by_cases h01 : σ (u δ) ≠ σ w1
    · have h01' : σ (Function.update w1 0 (u δ 0)) ≠ σ (Function.update w1 0 (v δ 0)) := by
        have huEq : Function.update w1 0 (u δ 0) = u δ := by funext j; fin_cases j <;> rfl
        have hw1Eq : Function.update w1 0 (v δ 0) = w1 := by funext j; fin_cases j <;> rfl
        rwa [huEq, hw1Eq]
      rcases exists_edge_on_1d_seg σ w1 0 (u δ 0) (v δ 0) h01' with ⟨e, heΓ, hdir, hOth⟩
      exact ⟨e, heΓ, Or.inl ⟨hdir, hOth 1 (by decide), hOth 2 (by decide)⟩⟩
    · push Not at h01
      by_cases h12 : σ w1 ≠ σ w2
      · have h12' : σ (Function.update w2 1 (u δ 1)) ≠ σ (Function.update w2 1 (v δ 1)) := by
          have hw1Eq : Function.update w2 1 (u δ 1) = w1 := by funext j; fin_cases j <;> rfl
          have hw2Eq : Function.update w2 1 (v δ 1) = w2 := by funext j; fin_cases j <;> rfl
          rwa [hw1Eq, hw2Eq]
        rcases exists_edge_on_1d_seg σ w2 1 (u δ 1) (v δ 1) h12' with ⟨e, heΓ, hdir, hOth⟩
        exact ⟨e, heΓ, Or.inr (Or.inl ⟨hdir, hOth 0 (by decide), hOth 2 (by decide)⟩)⟩
      · push Not at h12
        have h23 : σ w2 ≠ σ (v δ) := by rw [← h12, ← h01, hu, hv]; exact hxy
        have h23' : σ (Function.update (v δ) 2 (u δ 2)) ≠ σ (Function.update (v δ) 2 (v δ 2)) := by
          have hw2Eq : Function.update (v δ) 2 (u δ 2) = w2 := by funext j; fin_cases j <;> rfl
          have hvEq : Function.update (v δ) 2 (v δ 2) = v δ := by funext j; fin_cases j <;> rfl
          rwa [hw2Eq, hvEq]
        rcases exists_edge_on_1d_seg σ (v δ) 2 (u δ 2) (v δ 2) h23' with ⟨e, heΓ, hdir, hOth⟩
        exact ⟨e, heΓ, Or.inr (Or.inr ⟨hdir, hOth 0 (by decide), hOth 1 (by decide)⟩)⟩
  choose f hfΓ hfCoord using hPick
  have hFiberLe : ∀ e ∈ Γ, (Finset.univ.filter (fun δ : Fin 3 → Fin r => f δ = e)).card ≤ r := fun e _ => by
    have hInj : Set.InjOn (fun δ : Fin 3 → Fin r => δ e.1.2)
        (Finset.univ.filter (fun δ : Fin 3 → Fin r => f δ = e)) := by
      intro δ₁ hδ₁ δ₂ hδ₂ hSame
      have h1 := (Finset.mem_filter.mp hδ₁).2
      have h2 := (Finset.mem_filter.mp hδ₂).2
      have hc1 := hfCoord δ₁; rw [h1] at hc1
      have hc2 := hfCoord δ₂; rw [h2] at hc2
      have hFromU : ∀ (k : Fin 3), u δ₁ k = u δ₂ k → δ₁ k = δ₂ k := fun k h => by
        have hv : a k + (δ₁ k).val = a k + (δ₂ k).val := congrArg Fin.val h
        exact Fin.ext (Nat.add_left_cancel hv)
      have hFromV : ∀ (k : Fin 3), v δ₁ k = v δ₂ k → δ₁ k = δ₂ k := fun k h => by
        have hv : b k + (δ₁ k).val = b k + (δ₂ k).val := congrArg Fin.val h
        exact Fin.ext (Nat.add_left_cancel hv)
      funext j
      by_cases hje : j = e.1.2
      · subst hje; exact hSame
      · rcases hc1 with ⟨hd1, ha1, hb1⟩ | ⟨hd1, ha1, hb1⟩ | ⟨hd1, ha1, hb1⟩ <;>
        rcases hc2 with ⟨hd2, ha2, hb2⟩ | ⟨hd2, ha2, hb2⟩ | ⟨hd2, ha2, hb2⟩
        all_goals try (rw [hd1] at hd2; exact absurd hd2 (by decide))
        · rw [hd1] at hje; fin_cases j
          · exact absurd rfl hje
          · exact hFromU 1 (ha1.symm.trans ha2)
          · exact hFromU 2 (hb1.symm.trans hb2)
        · rw [hd1] at hje; fin_cases j
          · exact hFromV 0 (ha1.symm.trans ha2)
          · exact absurd rfl hje
          · exact hFromU 2 (hb1.symm.trans hb2)
        · rw [hd1] at hje; fin_cases j
          · exact hFromV 0 (ha1.symm.trans ha2)
          · exact hFromV 1 (hb1.symm.trans hb2)
          · exact absurd rfl hje
    calc (Finset.univ.filter (fun δ : Fin 3 → Fin r => f δ = e)).card
        ≤ (Finset.univ : Finset (Fin r)).card :=
          Finset.card_le_card_of_injOn (fun δ => δ e.1.2) (fun _ _ => Finset.mem_univ _) hInj
      _ = r := by simp
  have hCardCube : (Finset.univ : Finset (Fin 3 → Fin r)).card = r ^ 3 := by
    simp [Fintype.card_pi, Finset.prod_const]
  have hCount : r ^ 3 ≤ Γ.card * r := by
    calc r ^ 3 = (Finset.univ : Finset (Fin 3 → Fin r)).card := hCardCube.symm
      _ = ∑ e ∈ Γ, (Finset.univ.filter (fun δ : Fin 3 → Fin r => f δ = e)).card := by
          rw [Finset.card_eq_sum_card_fiberwise (f := f) (fun δ _ => hfΓ δ)]
      _ ≤ ∑ _e ∈ Γ, r := Finset.sum_le_sum hFiberLe
      _ = Γ.card * r := by simp
  have hGt : Γ.card * r < r ^ 3 := by
    have hr1 : 1 ≤ r := by omega
    have hlt : Γ.card < r := Nat.lt_succ_self Γ.card
    rw [show r ^ 3 = r * r * r by ring]
    have : r * r ≤ r * r * r := Nat.le_mul_of_pos_right _ (by omega)
    nlinarith
  exact not_lt_of_ge hCount hGt

end CubeIsoperimetry

end SymmetryPhysics.LatticeGauge.FiniteTempDeconfinement4D
