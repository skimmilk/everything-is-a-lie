/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicTopology.SimplicialSet.TopAdj
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.KanHomotopyGroups
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.PointedHomotopyCore

/-!
# Kan Complex Property of Singular Sets and Recursive Stick-Breaking

Establishes the topological-to-simplicial building blocks for singular simplicial sets
`TopCat.toSSet.obj X`:

1. `topCat_toSSet_kanComplex`: explicit zero-division horn retraction `hornRetract i` on
   `stdSimplex ℝ (Fin (k + 2))` proving `SSet.KanComplex (TopCat.toSSet.obj X)` for every
   `X : TopCat.{0}`.
2. `stickBreak m : I^(Fin m) → stdSimplex ℝ (Fin (m + 1))` and its continuous interior inverse
   `stickBreakInv m`: recursive stick-breaking map collapsing `∂I^m` into `∂Δ^m` and mapping
   `(0, 1)^m` bijectively onto `simplexInterior m`.
3. `stickBreakLiftProd` and `stickBreakLift`: compactness-based lifts of boundary-constant maps
   and homotopies `(I^m × T, ∂I^m × T) → (X, x₀)` to `(Δ^m × T, ∂Δ^m × T) → (X, x₀)`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial Set Filter Topology
open scoped unitInterval Topology Topology.Homotopy BigOperators
open SymmetryPhysics.Topology.GeometricBordism.KanHomotopy
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups

namespace SymmetryPhysics.Topology.GeometricBordism.SingKan

/-! ### 1. Explicit Horn Retraction and `SSet.KanComplex (TopCat.toSSet.obj X)` -/

section SingKanComplex

/-- Drop coordinate `j` from a point `y ∈ stdSimplex ℝ (Fin (k + 2))` satisfying `y j = 0`. -/
def dropZeroCoord {k : ℕ} (j : Fin (k + 2)) (y : stdSimplex ℝ (Fin (k + 2))) (hy : y.1 j = 0) :
    stdSimplex ℝ (Fin (k + 1)) :=
  ⟨fun a => y.1 (j.succAbove a), fun _ => y.2.1 _, by
    have hsum : y.1 j + ∑ a : Fin (k + 1), y.1 (j.succAbove a) = 1 :=
      (Fin.sum_univ_succAbove y.1 j).symm.trans y.2.2
    linarith⟩

lemma stdSimplex_map_succAbove_self {k : ℕ} (j : Fin (k + 2)) (z : stdSimplex ℝ (Fin (k + 1))) :
    (stdSimplex.map j.succAbove z).1 j = 0 := by
  change FunOnFinite.linearMap ℝ ℝ j.succAbove z.1 j = 0
  rw [FunOnFinite.linearMap_apply_apply]
  exact Finset.sum_eq_zero fun a ha => absurd (Finset.mem_filter.mp ha).2 (Fin.succAbove_ne j a)

lemma stdSimplex_map_succAbove_succAbove {k : ℕ} (j : Fin (k + 2)) (z : stdSimplex ℝ (Fin (k + 1)))
    (a : Fin (k + 1)) :
    (stdSimplex.map j.succAbove z).1 (j.succAbove a) = z.1 a := by
  change FunOnFinite.linearMap ℝ ℝ j.succAbove z.1 (j.succAbove a) = z.1 a
  rw [FunOnFinite.linearMap_apply_apply]
  have hfilt : Finset.univ.filter (fun b : Fin (k + 1) => j.succAbove b = j.succAbove a) = {a} := by
    ext b; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    exact ⟨fun hb => Fin.succAbove_right_injective hb, fun hb => hb ▸ rfl⟩
  rw [hfilt, Finset.sum_singleton]

lemma map_succAbove_dropZeroCoord {k : ℕ} (j : Fin (k + 2)) (y : stdSimplex ℝ (Fin (k + 2))) (hy : y.1 j = 0) :
    stdSimplex.map j.succAbove (dropZeroCoord j y hy) = y := by
  apply Subtype.ext; funext r
  by_cases h : r = j
  · subst h; exact (stdSimplex_map_succAbove_self r _).trans hy.symm
  · obtain ⟨a, rfl⟩ := Fin.exists_succAbove_eq h
    exact stdSimplex_map_succAbove_succAbove j (dropZeroCoord j y hy) a

lemma dropZeroCoord_map_succAbove {k : ℕ} (j : Fin (k + 2)) (z : stdSimplex ℝ (Fin (k + 1))) :
    dropZeroCoord j (stdSimplex.map j.succAbove z) (stdSimplex_map_succAbove_self j z) = z := by
  apply Subtype.ext; funext a; exact stdSimplex_map_succAbove_succAbove j z a

private lemma continuous_finset_inf' {α ι : Type*} [TopologicalSpace α] [DecidableEq ι]
    (s : Finset ι) (hs : s.Nonempty) (f : ι → α → ℝ) (hf : ∀ l ∈ s, Continuous (f l)) :
    Continuous (fun x => s.inf' hs (fun l => f l x)) := by
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a t hat ih =>
    by_cases ht : t.Nonempty
    · have heq : (fun x => (insert a t).inf' hs (fun l => f l x)) =
          fun x => min (f a x) (t.inf' ht (fun l => f l x)) := funext fun x => Finset.inf'_insert ht _
      rw [heq]
      exact (hf a (Finset.mem_insert_self a t)).min (ih ht fun l hl => hf l (Finset.mem_insert_of_mem hl))
    · rw [Finset.not_nonempty_iff_eq_empty] at ht; subst ht
      simpa using hf a (Finset.mem_singleton_self a)

/-- Zero-division continuous horn retraction `Δ^{k+1} → Δ^{k+1}` onto the topological horn `H_{k+1, i}`:
`r_i(x)_j = x_j - m` for `j ≠ i` and `r_i(x)_i = x_i + (k + 1) m`, where `m = min_{l ≠ i} x_l`. -/
def hornRetract {k : ℕ} (i : Fin (k + 2)) :
    C(stdSimplex ℝ (Fin (k + 2)), stdSimplex ℝ (Fin (k + 2))) :=
  let s : Finset (Fin (k + 2)) := Finset.univ.erase i
  have hs : s.Nonempty := Finset.card_pos.mp (by simp [s, Finset.card_erase_of_mem])
  let m : stdSimplex ℝ (Fin (k + 2)) → ℝ := fun x => s.inf' hs (fun l => x.1 l)
  have hm_nonneg : ∀ x, 0 ≤ m x := fun x => (Finset.le_inf'_iff hs (f := fun l => x.1 l)).mpr fun l _ => x.2.1 l
  have hm_le : ∀ x l, l ≠ i → m x ≤ x.1 l := fun x l hl =>
    Finset.inf'_le (fun l => x.1 l) (Finset.mem_erase.mpr ⟨hl, Finset.mem_univ l⟩)
  have hm_cont : Continuous m :=
    continuous_finset_inf' s hs (fun l (x : stdSimplex ℝ (Fin (k + 2))) => x.1 l) fun l _ =>
      (continuous_apply l).comp continuous_subtype_val
  ⟨fun (x : stdSimplex ℝ (Fin (k + 2))) => ⟨fun j => if j = i then x.1 i + (k + 1 : ℝ) * m x else x.1 j - m x,
    fun j => by
      dsimp only
      split_ifs with h
      · exact add_nonneg (x.2.1 i) (mul_nonneg (by positivity) (hm_nonneg x))
      · linarith [hm_le x j h],
    by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), if_pos rfl]
      have hsum : (∑ j ∈ s, (if j = i then x.1 i + (k + 1 : ℝ) * m x else x.1 j - m x)) =
          (∑ j ∈ s, x.1 j) - (k + 1 : ℝ) * m x := by
        rw [Finset.sum_congr rfl (fun j hj => if_neg (Finset.mem_erase.mp hj).1),
          Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
        have hscard : (s.card : ℝ) = (k + 1 : ℝ) := by simp [s, Finset.card_erase_of_mem]
        rw [hscard]
      change x.1 i + (k + 1 : ℝ) * m x + (∑ j ∈ s, _) = 1
      rw [hsum]
      have htot := x.2.2; rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at htot; linarith⟩,
   Continuous.subtype_mk (continuous_pi fun j => by
     split_ifs
     · exact ((continuous_apply i).comp continuous_subtype_val).add (continuous_const.mul hm_cont)
     · exact ((continuous_apply j).comp continuous_subtype_val).sub hm_cont) _⟩

lemma hornRetract_mem_horn {k : ℕ} (i : Fin (k + 2)) (x : stdSimplex ℝ (Fin (k + 2))) :
    ∃ j : Fin (k + 2), j ≠ i ∧ (hornRetract i x).1 j = 0 := by
  let s : Finset (Fin (k + 2)) := Finset.univ.erase i
  have hs : s.Nonempty := Finset.card_pos.mp (by simp [s, Finset.card_erase_of_mem])
  obtain ⟨j, hjs, hjmin⟩ := Finset.exists_mem_eq_inf' hs (fun l => x.1 l)
  have hji : j ≠ i := (Finset.mem_erase.mp hjs).1
  refine ⟨j, hji, ?_⟩
  dsimp only [hornRetract, ContinuousMap.coe_mk]
  rw [if_neg hji, ← hjmin, sub_self]

lemma hornRetract_of_zero {k : ℕ} (i j : Fin (k + 2)) (hj : j ≠ i)
    (x : stdSimplex ℝ (Fin (k + 2))) (hx : x.1 j = 0) :
    hornRetract i x = x := by
  let s : Finset (Fin (k + 2)) := Finset.univ.erase i
  have hs : s.Nonempty := Finset.card_pos.mp (by simp [s, Finset.card_erase_of_mem])
  have hm0 : s.inf' hs (fun l => x.1 l) = 0 := le_antisymm
    (le_trans (Finset.inf'_le (fun l => x.1 l) (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)) (le_of_eq hx))
    ((Finset.le_inf'_iff hs (f := fun l => x.1 l)).mpr fun l _ => x.2.1 l)
  apply Subtype.ext; funext r
  dsimp only [hornRetract, ContinuousMap.coe_mk]
  rw [hm0]; split_ifs with h <;> [subst h; skip] <;> ring

private lemma fin_val_succAbove {n : ℕ} (p : Fin (n + 1)) (x : Fin n) :
    (p.succAbove x).1 = if x.1 < p.1 then x.1 else x.1 + 1 := by
  unfold Fin.succAbove
  split_ifs with h1 h2 h2 <;> simp_all [Fin.lt_def]

private lemma delta_overlap_stdSimplex {k : ℕ} {j₁ j₂ : Fin (k + 3)} (hne : j₁ ≠ j₂)
    (y : stdSimplex ℝ (Fin (k + 3))) (hy1 : y.1 j₁ = 0) (hy2 : y.1 j₂ = 0) :
    ∃ (a₁ a₂ : Fin (k + 2)) (z : stdSimplex ℝ (Fin (k + 1))),
      j₁.succAbove a₁ = j₂ ∧ j₂.succAbove a₂ = j₁ ∧
      dropZeroCoord j₁ y hy1 = stdSimplex.map a₁.succAbove z ∧
      dropZeroCoord j₂ y hy2 = stdSimplex.map a₂.succAbove z := by
  obtain ⟨a₁, ha₁⟩ := Fin.exists_succAbove_eq hne.symm
  obtain ⟨a₂, ha₂⟩ := Fin.exists_succAbove_eq hne
  have h1z : (dropZeroCoord j₁ y hy1).1 a₁ = 0 := by change y.1 (j₁.succAbove a₁) = 0; rw [ha₁, hy2]
  let z := dropZeroCoord a₁ (dropZeroCoord j₁ y hy1) h1z
  refine ⟨a₁, a₂, z, ha₁, ha₂, (map_succAbove_dropZeroCoord a₁ _ h1z).symm, ?_⟩
  apply Subtype.ext; funext b
  change y.1 (j₂.succAbove b) = (stdSimplex.map a₂.succAbove z).1 b
  by_cases hb : b = a₂
  · subst hb; rw [stdSimplex_map_succAbove_self, ha₂, hy1]
  · obtain ⟨c, rfl⟩ := Fin.exists_succAbove_eq hb
    rw [stdSimplex_map_succAbove_succAbove]
    change y.1 (j₂.succAbove (a₂.succAbove c)) = y.1 (j₁.succAbove (a₁.succAbove c))
    have hcomm : j₂.succAbove (a₂.succAbove c) = j₁.succAbove (a₁.succAbove c) := by
      have h1 := congrArg Fin.val ha₁
      have h2 := congrArg Fin.val ha₂
      apply Fin.ext
      simp only [fin_val_succAbove] at h1 h2 ⊢
      split_ifs at h1 h2 ⊢ <;> omega
    rw [hcomm]

/-- Every singular simplicial set `TopCat.toSSet.obj X` is a Kan complex. -/
instance topCat_toSSet_kanComplex (X : TopCat.{0}) : SSet.KanComplex (TopCat.toSSet.obj X) := by
  rw [SSet.KanComplex.iff]
  intro k i f hf
  let fTop : ∀ j : Fin (k + 2), j ≠ i → C(stdSimplex ℝ (Fin (k + 1)), X) := fun j hj =>
    TopCat.toSSetObjEquiv X (op ⦋k⦌) (SSet.yonedaEquiv (f j hj))
  have hcompat : ∀ (j₁ j₂ : Fin (k + 2)) (h1 : j₁ ≠ i) (h2 : j₂ ≠ i)
      (y : stdSimplex ℝ (Fin (k + 2))) (hy1 : y.1 j₁ = 0) (hy2 : y.1 j₂ = 0),
      fTop j₁ h1 (dropZeroCoord j₁ y hy1) = fTop j₂ h2 (dropZeroCoord j₂ y hy2) := by
    intro j₁ j₂ h1 h2 y hy1 hy2
    by_cases heq : j₁ = j₂
    · subst heq; rfl
    · cases k with
      | zero =>
        exfalso; have hsum := y.2.2; rw [Fin.sum_univ_two] at hsum
        fin_cases j₁ <;> fin_cases j₂ <;> simp_all
      | succ k' =>
        obtain ⟨a₁, a₂, z, ha₁, ha₂, hz1, hz2⟩ := delta_overlap_stdSimplex heq y hy1 hy2
        rw [hz1, hz2]
        have hcomm : SSet.stdSimplex.δ a₁ ≫ f j₁ h1 = SSet.stdSimplex.δ a₂ ≫ f j₂ h2 := by
          rcases lt_or_gt_of_ne heq with hlt | hgt
          · have ha1 : a₁ = j₂.pred (Fin.ne_zero_of_lt hlt) := by
              apply Fin.succAbove_right_injective (p := j₁)
              rw [ha₁, Fin.succAbove_of_le_castSucc _ _ (by change j₁.1 ≤ j₂.1 - 1; omega), Fin.succ_pred]
            have ha2 : a₂ = j₁.castPred (Fin.ne_last_of_lt hlt) := by
              apply Fin.succAbove_right_injective (p := j₂)
              rw [ha₂, Fin.succAbove_of_castSucc_lt _ _ (by change j₁.1 < j₂.1; exact hlt), Fin.castSucc_castPred]
            rw [ha1, ha2]; exact hf j₁ j₂ h1 h2 hlt
          · have ha2 : a₂ = j₁.pred (Fin.ne_zero_of_lt hgt) := by
              apply Fin.succAbove_right_injective (p := j₂)
              rw [ha₂, Fin.succAbove_of_le_castSucc _ _ (by change j₂.1 ≤ j₁.1 - 1; omega), Fin.succ_pred]
            have ha1 : a₁ = j₂.castPred (Fin.ne_last_of_lt hgt) := by
              apply Fin.succAbove_right_injective (p := j₁)
              rw [ha₁, Fin.succAbove_of_castSucc_lt _ _ (by change j₂.1 < j₁.1; exact hgt), Fin.castSucc_castPred]
            rw [ha1, ha2]; exact (hf j₂ j₁ h2 h1 hgt).symm
        have hval := congrArg (fun g => TopCat.toSSetObjEquiv X (op ⦋k'⦌) (SSet.yonedaEquiv g) z) hcomm
        simpa [fTop, SSet.stdSimplex.yonedaEquiv_δ_comp, TopCat.toSSetObjEquiv_δ_apply] using hval
  let gFun : stdSimplex ℝ (Fin (k + 2)) → X := fun x =>
    let y := hornRetract i x
    let h := hornRetract_mem_horn i x
    fTop h.choose h.choose_spec.1 (dropZeroCoord h.choose y h.choose_spec.2)
  have hg_eq : ∀ (x : stdSimplex ℝ (Fin (k + 2))) (j : Fin (k + 2)) (hj : j ≠ i)
      (h0 : (hornRetract i x).1 j = 0),
      gFun x = fTop j hj (dropZeroCoord j (hornRetract i x) h0) := fun x j hj h0 =>
    hcompat _ j _ hj (hornRetract i x) _ h0
  have hg_cont : Continuous gFun := by
    rw [continuous_iff_isClosed]
    intro C hC
    let F : Fin (k + 2) → Set (stdSimplex ℝ (Fin (k + 2))) := fun j => {x | (hornRetract i x).1 j = 0}
    have hunion : gFun ⁻¹' C = ⋃ (j : {j : Fin (k + 2) // j ≠ i}), F j.1 ∩ gFun ⁻¹' C := by
      ext x; simp only [mem_iUnion, mem_inter_iff, mem_preimage]
      exact ⟨fun hx => let ⟨j, hj, h0⟩ := hornRetract_mem_horn i x; ⟨⟨j, hj⟩, h0, hx⟩, fun ⟨_, _, hx⟩ => hx⟩
    rw [hunion]
    refine isClosed_iUnion_of_finite fun ⟨j, hj⟩ => ?_
    have hFj_closed : IsClosed (F j) :=
      isClosed_eq (((continuous_apply j).comp continuous_subtype_val).comp (hornRetract i).continuous) continuous_const
    let dropCont : C(F j, stdSimplex ℝ (Fin (k + 1))) :=
      ⟨fun x => dropZeroCoord j (hornRetract i x.1) x.2,
       Continuous.subtype_mk (continuous_pi fun a =>
         ((continuous_apply (j.succAbove a)).comp continuous_subtype_val).comp
           ((hornRetract i).continuous.comp continuous_subtype_val)) _⟩
    have hpre : ((fTop j hj).comp dropCont) ⁻¹' C = Subtype.val ⁻¹' (F j ∩ gFun ⁻¹' C) := by
      ext ⟨x, hx⟩; simp only [mem_preimage, ContinuousMap.comp_apply, mem_inter_iff]
      exact ⟨fun h => ⟨hx, by rwa [hg_eq x j hj hx]⟩, fun ⟨_, h⟩ => by rwa [hg_eq x j hj hx] at h⟩
    have hsub : IsClosed (((fTop j hj).comp dropCont) ⁻¹' C) := hC.preimage ((fTop j hj).comp dropCont).continuous
    rw [hpre] at hsub
    obtain ⟨T, hT, hTeq⟩ := isClosed_induced_iff.mp hsub
    have heq : F j ∩ gFun ⁻¹' C = F j ∩ T := by
      ext x; constructor
      · rintro ⟨hx, hgx⟩
        have hmem : (⟨x, hx⟩ : F j) ∈ Subtype.val ⁻¹' T := by rw [hTeq]; exact ⟨hx, hgx⟩
        exact ⟨hx, hmem⟩
      · rintro ⟨hx, hTx⟩
        have hmem : (⟨x, hx⟩ : F j) ∈ Subtype.val ⁻¹' (F j ∩ gFun ⁻¹' C) := by rw [← hTeq]; exact hTx
        exact hmem
    rw [heq]; exact hFj_closed.inter hT
  refine ⟨SSet.yonedaEquiv.symm ((TopCat.toSSetObjEquiv X (op ⦋k + 1⦌)).symm ⟨gFun, hg_cont⟩), fun j hj => ?_⟩
  apply SSet.yonedaEquiv.injective; apply (TopCat.toSSetObjEquiv X (op ⦋k⦌)).injective
  rw [SSet.stdSimplex.yonedaEquiv_δ_comp, Equiv.apply_symm_apply]
  ext z; rw [TopCat.toSSetObjEquiv_δ_apply, Equiv.apply_symm_apply]
  change gFun (stdSimplex.map j.succAbove z) = fTop j hj z
  have h0 : (stdSimplex.map j.succAbove z).1 j = 0 := stdSimplex_map_succAbove_self j z
  have hr := hornRetract_of_zero i j hj _ h0
  rw [hg_eq _ j hj (by rw [hr]; exact h0)]
  congr 1; apply Subtype.ext; funext a
  change (hornRetract i (stdSimplex.map j.succAbove z)).1 (j.succAbove a) = z.1 a
  rw [hr, stdSimplex_map_succAbove_succAbove]

end SingKanComplex

/-! ### 2. Recursive Stick-Breaking Map `Φ_m : I^m → Δ^m` and Compactness Lifts -/

section StickBreaking

/-- Recursive stick-breaking map `Φ_m : I^(Fin m) → stdSimplex ℝ (Fin (m + 1))`.
At step `m → m + 1`, coordinate `0` is `s (Fin.last m)` and coordinate `a.succ` is
`(1 - s (Fin.last m)) * (Φ_m (s|_m)) a`. -/
def stickBreak (m : ℕ) : C(I^(Fin m), stdSimplex ℝ (Fin (m + 1))) :=
  match m with
  | 0 => ⟨fun _ => ⟨fun _ => 1, fun _ => zero_le_one, by simp⟩, continuous_const⟩
  | m + 1 =>
    ⟨fun s =>
      let t0 : ℝ := s (Fin.last m)
      let rest := stickBreak m (fun i : Fin m => s i.castSucc)
      ⟨Fin.cases t0 (fun a => (1 - t0) * rest.1 a),
       fun r => Fin.cases (s (Fin.last m)).2.1
         (fun a => mul_nonneg (sub_nonneg.mpr (s (Fin.last m)).2.2) (rest.2.1 a)) r,
       by rw [Fin.sum_univ_succ]; simp only [Fin.cases_zero, Fin.cases_succ, ← Finset.mul_sum, rest.2.2, mul_one]; ring⟩,
     Continuous.subtype_mk (continuous_pi fun r => Fin.cases
       (continuous_subtype_val.comp (continuous_apply (Fin.last m)))
       (fun a => (continuous_const.sub (continuous_subtype_val.comp (continuous_apply (Fin.last m)))).mul
         (((continuous_apply a).comp continuous_subtype_val).comp
           ((stickBreak m).continuous.comp (continuous_pi fun i => continuous_apply i.castSucc)))) r) _⟩

@[simp] lemma stickBreak_succ_zero {m : ℕ} (s : I^(Fin (m + 1))) :
    (stickBreak (m + 1) s).1 0 = (s (Fin.last m) : ℝ) := rfl

@[simp] lemma stickBreak_succ_succ {m : ℕ} (s : I^(Fin (m + 1))) (a : Fin (m + 1)) :
    (stickBreak (m + 1) s).1 a.succ = (1 - (s (Fin.last m) : ℝ)) * (stickBreak m (fun i => s i.castSucc)).1 a := rfl

/-- Interior of `stdSimplex ℝ (Fin (m + 1))`: all coordinates strictly positive. -/
def simplexInterior (m : ℕ) : Set (stdSimplex ℝ (Fin (m + 1))) :=
  Set.ofPred fun t => ∀ j : Fin (m + 1), 0 < t.1 j

lemma isOpen_simplexInterior (m : ℕ) : IsOpen (simplexInterior m) := by
  have heq : simplexInterior m = ⋂ j : Fin (m + 1), Set.ofPred (fun t : stdSimplex ℝ (Fin (m + 1)) => 0 < t.1 j) := by
    ext t; simp [simplexInterior]
  rw [heq]; exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const ((continuous_apply j).comp continuous_subtype_val)

lemma stickBreak_mem_boundary_of_cubeBoundary {m : ℕ} (s : I^(Fin m)) (hs : s ∈ Cube.boundary (Fin m)) :
    stickBreak m s ∉ simplexInterior m := by
  induction m with
  | zero => rcases hs with ⟨i, _⟩; exact Fin.elim0 i
  | succ m ih =>
    intro hint; rcases hs with ⟨r, hr⟩
    refine Fin.lastCases (fun hlast => ?_) (fun i hi => ?_) r hr
    · rcases hlast with h0 | h1
      · have := hint 0; rw [stickBreak_succ_zero, h0] at this; exact lt_irrefl 0 this
      · have := hint (0 : Fin (m + 1)).succ; rw [stickBreak_succ_succ, h1] at this; norm_num at this
    · refine ih (fun j => s j.castSucc) ⟨i, hi⟩ fun a => ?_
      have ha := hint a.succ; rw [stickBreak_succ_succ] at ha
      exact pos_of_mul_pos_right ha (sub_nonneg.mpr (s (Fin.last m)).2.2)

lemma stickBreak_mem_interior_iff {m : ℕ} (s : I^(Fin m)) :
    stickBreak m s ∈ simplexInterior m ↔ s ∉ Cube.boundary (Fin m) := by
  constructor
  · intro h hbd; exact stickBreak_mem_boundary_of_cubeBoundary s hbd h
  · induction m with
    | zero => intro _ j; fin_cases j; exact zero_lt_one
    | succ m ih =>
      intro hnb r
      have hlast0 : (s (Fin.last m) : ℝ) ≠ 0 := fun h => hnb ⟨Fin.last m, Or.inl (Subtype.ext h)⟩
      have hlast1 : (s (Fin.last m) : ℝ) ≠ 1 := fun h => hnb ⟨Fin.last m, Or.inr (Subtype.ext h)⟩
      have hpos0 : 0 < (s (Fin.last m) : ℝ) := lt_of_le_of_ne (s (Fin.last m)).2.1 hlast0.symm
      have hpos1 : 0 < 1 - (s (Fin.last m) : ℝ) := sub_pos.mpr (lt_of_le_of_ne (s (Fin.last m)).2.2 hlast1)
      have hnb' : (fun i : Fin m => s i.castSucc) ∉ Cube.boundary (Fin m) := fun ⟨i, hi⟩ => hnb ⟨i.castSucc, hi⟩
      refine Fin.cases hpos0 (fun a => mul_pos hpos1 (ih _ hnb' a)) r

private def simplexInteriorTail (m : ℕ) : C(simplexInterior (m + 1), simplexInterior m) :=
  ⟨fun t =>
    have hpos : 0 < 1 - t.1.1 0 := by
      have hsum := t.1.2.2; rw [Fin.sum_univ_succ] at hsum
      have htail : 0 < ∑ a : Fin (m + 1), t.1.1 a.succ :=
        Finset.sum_pos (fun a _ => t.2 a.succ) ⟨0, Finset.mem_univ 0⟩
      linarith
    ⟨⟨fun a => t.1.1 a.succ / (1 - t.1.1 0), fun a => div_nonneg (t.1.2.1 a.succ) (le_of_lt hpos),
      by simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
         have hsum := t.1.2.2; rw [Fin.sum_univ_succ] at hsum
         rw [show (∑ a : Fin (m + 1), t.1.1 a.succ) = 1 - t.1.1 0 by linarith,
           mul_inv_cancel₀ (ne_of_gt hpos)]⟩,
     fun a => div_pos (t.2 a.succ) hpos⟩,
   Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun a =>
     (((continuous_apply a.succ).comp continuous_subtype_val).comp continuous_subtype_val).div
       (continuous_const.sub (((continuous_apply 0).comp continuous_subtype_val).comp continuous_subtype_val))
       fun t => by
         change 1 - t.1.1 0 ≠ 0
         have hsum := t.1.2.2; rw [Fin.sum_univ_succ] at hsum
         have htail : 0 < ∑ a : Fin (m + 1), t.1.1 a.succ :=
           Finset.sum_pos (fun a _ => t.2 a.succ) ⟨0, Finset.mem_univ 0⟩
         linarith) _) _⟩

/-- Continuous interior inverse `Ψ_m : simplexInterior m → I^(Fin m)`. -/
def stickBreakInv (m : ℕ) : C(simplexInterior m, I^(Fin m)) :=
  match m with
  | 0 => ⟨fun _ => Fin.elim0, continuous_pi fun i => Fin.elim0 i⟩
  | m + 1 =>
    ⟨fun t => Fin.lastCases (motive := fun _ => I) ⟨t.1.1 0, t.1.2.1 0, by
        have hsum := t.1.2.2; rw [Fin.sum_univ_succ] at hsum
        have : 0 ≤ ∑ a : Fin (m + 1), t.1.1 a.succ := Finset.sum_nonneg fun a _ => t.1.2.1 a.succ
        linarith⟩ (fun i => stickBreakInv m (simplexInteriorTail m t) i),
     continuous_pi fun r => by
       refine Fin.lastCases ?_ (fun i => ?_) r
       · simp only [Fin.lastCases_last]
         have hcont0 : Continuous (fun t : simplexInterior (m + 1) => t.1.1 0) :=
           ((continuous_apply (0 : Fin (m + 2))).comp continuous_subtype_val).comp continuous_subtype_val
         exact hcont0.subtype_mk _
       · simp only [Fin.lastCases_castSucc]
         exact (continuous_apply i).comp ((stickBreakInv m).continuous.comp (simplexInteriorTail m).continuous)⟩

lemma stickBreak_inv_right {m : ℕ} (t : simplexInterior m) : stickBreak m (stickBreakInv m t) = t.1 := by
  induction m with
  | zero => apply Subtype.ext; funext j; fin_cases j; have := t.1.2.2; simp at this; exact this.symm
  | succ m ih =>
    apply Subtype.ext; funext r
    refine Fin.cases (by simp [stickBreak_succ_zero, stickBreakInv]) (fun a => ?_) r
    rw [stickBreak_succ_succ]
    have hlast : (stickBreakInv (m + 1) t (Fin.last m) : ℝ) = t.1.1 0 := by simp [stickBreakInv]
    have hrest : (fun i : Fin m => stickBreakInv (m + 1) t i.castSucc) = stickBreakInv m (simplexInteriorTail m t) :=
      funext fun i => by simp [stickBreakInv]
    rw [hlast, hrest, ih]
    have hpos : 0 < 1 - t.1.1 0 := by
      have hsum := t.1.2.2; rw [Fin.sum_univ_succ] at hsum
      have htail : 0 < ∑ a : Fin (m + 1), t.1.1 a.succ :=
        Finset.sum_pos (fun a _ => t.2 a.succ) ⟨0, Finset.mem_univ 0⟩
      linarith
    change (1 - t.1.1 0) * (t.1.1 a.succ / (1 - t.1.1 0)) = t.1.1 a.succ
    exact mul_div_cancel₀ _ (ne_of_gt hpos)

lemma stickBreak_inv_left {m : ℕ} (s : I^(Fin m)) (hs : stickBreak m s ∈ simplexInterior m) :
    stickBreakInv m ⟨stickBreak m s, hs⟩ = s := by
  induction m with
  | zero => funext i; exact Fin.elim0 i
  | succ m ih =>
    funext r
    refine Fin.lastCases (Subtype.ext (by simp [stickBreakInv])) (fun i => ?_) r
    simp only [stickBreakInv, ContinuousMap.coe_mk, Fin.lastCases_castSucc]
    have hnb : (fun j : Fin m => s j.castSucc) ∉ Cube.boundary (Fin m) :=
      fun ⟨j, hj⟩ => (stickBreak_mem_interior_iff s).mp hs ⟨j.castSucc, hj⟩
    have hs' := (stickBreak_mem_interior_iff (fun j : Fin m => s j.castSucc)).mpr hnb
    have h1 : 1 - (s (Fin.last m) : ℝ) ≠ 0 := by
      have hne : (s (Fin.last m) : ℝ) ≠ 1 := fun h => (stickBreak_mem_interior_iff s).mp hs ⟨Fin.last m, Or.inr (Subtype.ext h)⟩
      exact sub_ne_zero.mpr (Ne.symm hne)
    have htail_eq : simplexInteriorTail m ⟨stickBreak (m + 1) s, hs⟩ =
        ⟨stickBreak m (fun j : Fin m => s j.castSucc), hs'⟩ := by
      apply Subtype.ext; apply Subtype.ext; funext a
      change (1 - (s (Fin.last m) : ℝ)) * (stickBreak m (fun j => s j.castSucc)).1 a / (1 - (s (Fin.last m) : ℝ)) = _
      exact mul_div_cancel_left₀ _ h1
    rw [htail_eq, ih _ hs']

/-- Compactness-based lift of a boundary-constant map `p : ((I^m) × T) → X` along `stickBreak m × id_T`
to a continuous map `(Δ^m × T) → X` constant on `∂Δ^m × T`. -/
def stickBreakLiftProd {m : ℕ} {T X : Type*} [TopologicalSpace T] [TopologicalSpace X] {x₀ : X}
    (p : C((I^(Fin m)) × T, X)) (hp : ∀ s ∈ Cube.boundary (Fin m), ∀ τ : T, p (s, τ) = x₀) :
    C(stdSimplex ℝ (Fin (m + 1)) × T, X) := by
  classical
  let f : stdSimplex ℝ (Fin (m + 1)) × T → X := fun q =>
    if h : q.1 ∈ simplexInterior m then p (stickBreakInv m ⟨q.1, h⟩, q.2) else x₀
  refine ⟨f, ?_⟩
  rw [continuous_iff_continuousAt]
  intro ⟨t, τ⟩
  by_cases ht : t ∈ simplexInterior m
  · rw [ContinuousAt]; intro U hU
    show f ⁻¹' U ∈ 𝓝 (t, τ)
    let g : C(simplexInterior m × T, X) :=
      ⟨fun q => p (stickBreakInv m q.1, q.2),
       p.continuous.comp (((stickBreakInv m).continuous.comp continuous_fst).prodMk continuous_snd)⟩
    have hgU : g ⁻¹' U ∈ 𝓝 (⟨t, ht⟩, τ) := g.continuous.continuousAt (by simpa [f, ht, g] using hU)
    rw [nhds_prod_eq, Filter.mem_prod_iff] at hgU
    rcases hgU with ⟨A, hA, B, hB, hAB⟩
    rw [nhds_induced] at hA
    rcases hA with ⟨A', hA', hA'sub⟩
    refine Filter.mem_of_superset (prod_mem_nhds (Filter.inter_mem hA' ((isOpen_simplexInterior m).mem_nhds ht)) hB) ?_
    rintro ⟨t', τ'⟩ ⟨⟨htA', ht'⟩, hτB⟩
    show f (t', τ') ∈ U; simp only [f, dif_pos ht']
    exact hAB (show ((⟨t', ht'⟩ : simplexInterior m), τ') ∈ A ×ˢ B from ⟨hA'sub htA', hτB⟩)
  · rw [ContinuousAt]; intro U hU
    show f ⁻¹' U ∈ 𝓝 (t, τ)
    obtain ⟨U₀, hU₀sub, hU₀open, hx0U₀⟩ := mem_nhds_iff.mp hU
    have hx0U₀' : x₀ ∈ U₀ := by simpa [f, dif_neg ht] using hx0U₀
    have hopenP : IsOpen (p ⁻¹' U₀) := hU₀open.preimage p.continuous
    have hcomp_bd : IsCompact (Cube.boundary (Fin m)) := by
      have hcl : IsClosed (Cube.boundary (Fin m)) := by
        have : Cube.boundary (Fin m) =
            ⋃ i : Fin m, (Set.ofPred (fun s : I^(Fin m) => s i = 0) ∪ Set.ofPred (fun s => s i = 1)) := by
          ext s; simp [Cube.boundary]
        rw [this]
        exact isClosed_iUnion_of_finite fun i =>
          (isClosed_eq (continuous_apply i) continuous_const).union (isClosed_eq (continuous_apply i) continuous_const)
      exact hcl.isCompact
    obtain ⟨V, W, hVopen, hWopen, hbdV, hτW, hVW⟩ :=
      generalized_tube_lemma hcomp_bd (isCompact_singleton (x := τ)) hopenP (by
        rintro ⟨s, τ'⟩ ⟨hs, hτ'⟩
        have hτeq : τ' = τ := mem_singleton_iff.mp hτ'
        change p (s, τ') ∈ U₀; rw [hτeq, hp s hs τ]; exact hx0U₀')
    have hPhiK_closed : IsClosed (stickBreak m '' Vᶜ) :=
      (hVopen.isClosed_compl.isCompact.image (stickBreak m).continuous).isClosed
    have ht_not : t ∉ stickBreak m '' Vᶜ := by
      rintro ⟨s, hsV, rfl⟩
      exact ht ((stickBreak_mem_interior_iff s).mpr fun hbd => hsV (hbdV hbd))
    refine Filter.mem_of_superset (prod_mem_nhds (hPhiK_closed.isOpen_compl.mem_nhds ht_not)
      (hWopen.mem_nhds (hτW rfl))) ?_
    rintro ⟨t', τ'⟩ ⟨ht', hτ'⟩
    show f (t', τ') ∈ U; apply hU₀sub
    by_cases ht'i : t' ∈ simplexInterior m
    · simp only [f, dif_pos ht'i]
      have hsV : stickBreakInv m ⟨t', ht'i⟩ ∈ V := by
        by_contra hnot
        exact ht' ⟨stickBreakInv m ⟨t', ht'i⟩, hnot, stickBreak_inv_right ⟨t', ht'i⟩⟩
      exact hVW ⟨hsV, hτ'⟩
    · simp only [f, dif_neg ht'i]; exact hx0U₀'

lemma stickBreakLiftProd_comp {m : ℕ} {T X : Type*} [TopologicalSpace T] [TopologicalSpace X] {x₀ : X}
    (p : C((I^(Fin m)) × T, X)) (hp : ∀ s ∈ Cube.boundary (Fin m), ∀ τ : T, p (s, τ) = x₀)
    (s : I^(Fin m)) (τ : T) :
    stickBreakLiftProd p hp (stickBreak m s, τ) = p (s, τ) := by
  dsimp only [stickBreakLiftProd, ContinuousMap.coe_mk]
  split_ifs with h
  · rw [stickBreak_inv_left s h]
  · exact (hp s (by by_contra hnb; exact h ((stickBreak_mem_interior_iff s).mpr hnb)) τ).symm

/-- Lift a generalized loop `p : Ω^(Fin m) X x₀` to a continuous map `Δ^m → X` vanishing on `∂Δ^m`. -/
def stickBreakLift {m : ℕ} {X : Type*} [TopologicalSpace X] {x₀ : X} (p : Ω^ (Fin m) X x₀) :
    C(stdSimplex ℝ (Fin (m + 1)), X) :=
  (stickBreakLiftProd (T := PUnit.{1}) (p.1.comp ContinuousMap.fst) (fun s hs _ => p.2 s hs)).comp
    ⟨fun t => (t, PUnit.unit), continuous_id.prodMk continuous_const⟩

lemma stickBreakLift_boundary {m : ℕ} {X : Type*} [TopologicalSpace X] {x₀ : X} (p : Ω^ (Fin m) X x₀)
    (t : stdSimplex ℝ (Fin (m + 1))) (ht : t ∉ simplexInterior m) : stickBreakLift p t = x₀ := by
  dsimp only [stickBreakLift, stickBreakLiftProd, ContinuousMap.comp_apply, ContinuousMap.coe_mk]
  rw [dif_neg ht]

lemma stickBreakLift_comp_stickBreak {m : ℕ} {X : Type*} [TopologicalSpace X] {x₀ : X}
    (p : Ω^ (Fin m) X x₀) (s : I^(Fin m)) : stickBreakLift p (stickBreak m s) = p s :=
  stickBreakLiftProd_comp (T := PUnit.{1}) (p.1.comp ContinuousMap.fst) (fun s hs _ => p.2 s hs) s PUnit.unit

/-- Concrete sanity check: `Sing(PUnit)` is a Kan complex and `stickBreak 1` sends `1/2` into `simplexInterior 1`. -/
theorem singKanComplex_sanity :
    SSet.KanComplex (TopCat.toSSet.obj (TopCat.of PUnit.{1})) ∧
    stickBreak 1 (fun _ => ⟨1 / 2, by norm_num, by norm_num⟩) ∈ simplexInterior 1 :=
  ⟨topCat_toSSet_kanComplex (TopCat.of PUnit.{1}),
   (stickBreak_mem_interior_iff (fun _ : Fin 1 => (⟨1 / 2, by norm_num, by norm_num⟩ : I))).mpr fun ⟨i, hi⟩ => by
     fin_cases i; rcases hi with h | h <;> have h' := congrArg Subtype.val h <;> norm_num at h'⟩

end StickBreaking

end SymmetryPhysics.Topology.GeometricBordism.SingKan
