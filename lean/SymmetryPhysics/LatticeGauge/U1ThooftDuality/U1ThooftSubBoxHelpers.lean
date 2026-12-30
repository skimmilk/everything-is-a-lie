/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1ThooftDuality.U1ThooftObservable

/-!
# Local Sub-Box Dual Poincaré Vanishing & Dependent Complex Fubini Product

Shared helpers for the small-`β` plaquette polymer expansion and large-`β` monopole polymer
factorization on the free-boundary 4D cubical box `Λ_L`:

1. **Local Sub-Box Dual Poincaré Vanishing (`bDot_eq_zero_of_bd2_zero_on_subbox`):**
   If `m ∈ ker(d₁*)` is supported inside a sub-box `∏_μ [lo_μ, hi_μ] ⊆ Λ_L` on which `d₂ f = 0`,
   contracting `f` on the sub-box via `Box4DPoincare.bd_poincareH_of_closed` forces `⟨m, f⟩ = 0`.
2. **Dependent Complex Fubini Product (`prod_tsum_dep_complex'`):**
   Exact factorization `∏_{i ∈ s} ∑'_{x : α i} f i x = ∑'_{g : (i : s) → α i} ∏_{i : s} f i (g i)`.
-/

open scoped Real ENNReal BigOperators Topology

namespace SymmetryPhysics.LatticeGauge.U1ThooftDuality

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1Coulomb

noncomputable section

/-! ### 1. Local Sub-Box Dual Poincaré Vanishing -/

section LocalSubBoxPoincare

/-- Side lengths `hi μ - lo μ + 1` of the sub-box `∏_μ [lo μ, hi μ] ⊆ Λ_L`. -/
def subL (lo hi : Fin 4 → ℕ) : Fin 4 → ℕ := fun μ => hi μ - lo μ + 1

instance instNeZeroSubL (lo hi : Fin 4 → ℕ) (ν : Fin 4) : NeZero (subL lo hi ν) :=
  ⟨by unfold subL; omega⟩

/-- Predicate stating that a `k`-cell `c : BoxCell L k` lies inside the closed sub-box `∏ [lo, hi]`. -/
def inSubBox {L : Fin 4 → ℕ} (lo hi : Fin 4 → ℕ) {k : ℕ} (c : BoxCell L k) : Prop :=
  ∀ μ : Fin 4, lo μ ≤ (c.1.2 μ).val ∧
    (if μ ∈ c.1.1.1 then (c.1.2 μ).val + 1 ≤ hi μ else (c.1.2 μ).val ≤ hi μ)

/-- Canonical shift embedding `BoxCell (subL lo hi) k → BoxCell L k` into `∏ [lo, hi] ⊆ Λ_L`. -/
def embSubBox {L : Fin 4 → ℕ} (lo hi : Fin 4 → ℕ) (hB : ∀ μ, lo μ ≤ hi μ ∧ hi μ < L μ) {k : ℕ}
    (c : BoxCell (subL lo hi) k) : BoxCell L k :=
  ⟨(c.1.1, fun μ => ⟨lo μ + (c.1.2 μ).val, by
      have h1 := (c.1.2 μ).isLt; have h2 := hB μ; unfold subL at h1; omega⟩),
   fun μ hμ => by
      have h1 := c.2 μ hμ; have h2 := hB μ; unfold subL at h1; dsimp only; omega⟩

lemma embSubBox_injective {L : Fin 4 → ℕ} (lo hi : Fin 4 → ℕ) (hB : ∀ μ, lo μ ≤ hi μ ∧ hi μ < L μ)
    {k : ℕ} : Function.Injective (@embSubBox L lo hi hB k) := fun c₁ c₂ h =>
  boxCell_ext (congrArg (fun x : BoxCell L k => x.1.1.1) h) fun μ => by
    have hμ := congrArg (fun x : BoxCell L k => (x.1.2 μ).val) h
    dsimp only [embSubBox] at hμ; omega

lemma embSubBox_mem_inSubBox {L : Fin 4 → ℕ} (lo hi : Fin 4 → ℕ)
    (hB : ∀ μ, lo μ ≤ hi μ ∧ hi μ < L μ) {k : ℕ} (c : BoxCell (subL lo hi) k) :
    inSubBox lo hi (embSubBox lo hi hB c) := fun μ => by
  have h1 := (c.1.2 μ).isLt; have h0 := (hB μ).1; unfold subL at h1
  refine ⟨by dsimp [embSubBox]; omega, ?_⟩
  split_ifs with hμ
  · have h2 := c.2 μ hμ; unfold subL at h2; dsimp [embSubBox]; omega
  · dsimp [embSubBox]; omega

lemma exists_embSubBox_of_inSubBox {L : Fin 4 → ℕ} {lo hi : Fin 4 → ℕ}
    (hB : ∀ μ, lo μ ≤ hi μ ∧ hi μ < L μ) {k : ℕ} {c : BoxCell L k} (hc : inSubBox lo hi c) :
    ∃ c' : BoxCell (subL lo hi) k, embSubBox lo hi hB c' = c := by
  refine ⟨⟨(c.1.1, fun μ => ⟨(c.1.2 μ).val - lo μ, by
      have h := hc μ; unfold subL; split_ifs at h <;> omega⟩), fun μ hμ => by
      have h := hc μ; rw [if_pos hμ] at h; unfold subL; dsimp only; omega⟩, ?_⟩
  exact boxCell_ext rfl fun μ => by have h := (hc μ).1; dsimp [embSubBox]; omega

lemma bd_comp_embSubBox {L : Fin 4 → ℕ} (lo hi : Fin 4 → ℕ)
    (hB : ∀ μ, lo μ ≤ hi μ ∧ hi μ < L μ) (k : ℕ) (f : BCochain ℝ L k)
    (c : BoxCell (subL lo hi) (k + 1)) :
    bd ℝ (subL lo hi) k (fun x => f (embSubBox lo hi hB x)) c =
      bd ℝ L k f (embSubBox lo hi hB c) := by
  simp only [bd, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases hμ : μ ∈ c.1.1.1
  · have hμ' : μ ∈ (embSubBox lo hi hB c).1.1.1 := hμ
    rw [dif_pos hμ, dif_pos hμ']
    have hP : embSubBox lo hi hB (boxFacePlus c μ hμ) = boxFacePlus (embSubBox lo hi hB c) μ hμ' :=
      boxCell_ext rfl fun ρ => by
        by_cases hρ : ρ = μ
        · subst hρ; simp [embSubBox, boxFacePlus, boxStep]; omega
        · simp [embSubBox, boxFacePlus, boxStep, hρ]
    have hM : embSubBox lo hi hB (boxFaceMinus c μ hμ) = boxFaceMinus (embSubBox lo hi hB c) μ hμ' :=
      boxCell_ext rfl fun ρ => by simp [embSubBox, boxFaceMinus]
    rw [hP, hM]; rfl
  · have hμ' : μ ∉ (embSubBox lo hi hB c).1.1.1 := hμ
    rw [dif_neg hμ, dif_neg hμ']

lemma bdAdj1_comp_embSubBox_of_supp {L : Fin 4 → ℕ} (lo hi : Fin 4 → ℕ)
    (hB : ∀ μ, lo μ ≤ hi μ ∧ hi μ < L μ) {m : BCochain ℤ L 2}
    (hSupp : ∀ p : BoxCell L 2, m p ≠ 0 → inSubBox lo hi p)
    (e : BoxCell (subL lo hi) 1) :
    bdAdj ℤ (subL lo hi) 1 (fun p => m (embSubBox lo hi hB p)) e =
      bdAdj ℤ L 1 m (embSubBox lo hi hB e) := by
  simp only [bdAdj, LinearMap.coe_mk, AddHom.coe_mk]
  refine Finset.sum_congr rfl fun μ _ => ?_
  by_cases hμ : μ ∉ e.1.1.1
  · have hμ' : μ ∉ (embSubBox lo hi hB e).1.1.1 := hμ
    rw [dif_pos hμ, dif_pos hμ']
    have hBack : (if hpos : 0 < (e.1.2 μ).val then m (embSubBox lo hi hB (boxCofaceBack e μ hμ hpos)) else 0) =
        if hpos : 0 < ((embSubBox lo hi hB e).1.2 μ).val then
          m (boxCofaceBack (embSubBox lo hi hB e) μ hμ' hpos) else 0 := by
      by_cases hp1 : 0 < (e.1.2 μ).val
      · have hp2 : 0 < ((embSubBox lo hi hB e).1.2 μ).val := by dsimp [embSubBox]; omega
        rw [dif_pos hp1, dif_pos hp2]
        congr 1; exact boxCell_ext rfl fun ρ => by
          by_cases hρ : ρ = μ
          · subst hρ; simp [embSubBox, boxCofaceBack, boxStepBack]; omega
          · simp [embSubBox, boxCofaceBack, boxStepBack, hρ]
      · rw [dif_neg hp1]; split_ifs with hp2
        · symm; by_contra hne
          have hIn := (hSupp _ hne μ).1
          simp only [boxCofaceBack, boxStepBack, embSubBox] at hIn hp2
          rw [Function.update_self] at hIn; dsimp only at hIn; omega
        · rfl
    have hFwd : (if hlt : (e.1.2 μ).val + 1 < subL lo hi μ then m (embSubBox lo hi hB (boxCofaceFwd e μ hμ hlt)) else 0) =
        if hlt : ((embSubBox lo hi hB e).1.2 μ).val + 1 < L μ then
          m (boxCofaceFwd (embSubBox lo hi hB e) μ hμ' hlt) else 0 := by
      by_cases hl1 : (e.1.2 μ).val + 1 < subL lo hi μ
      · have hl2 : ((embSubBox lo hi hB e).1.2 μ).val + 1 < L μ := by
          have := hB μ; unfold subL at hl1; dsimp [embSubBox]; omega
        rw [dif_pos hl1, dif_pos hl2]; rfl
      · rw [dif_neg hl1]; split_ifs with hl2
        · symm; by_contra hne
          have hIn := (hSupp _ hne μ).2
          have hMem : μ ∈ (boxCofaceFwd (embSubBox lo hi hB e) μ hμ' hl2).1.1.1 :=
            Finset.mem_insert_self μ _
          rw [if_pos hMem] at hIn
          simp only [boxCofaceFwd, embSubBox] at hIn
          have h0 := (hB μ).1; unfold subL at hl1; omega
        · rfl
    rw [hBack, hFwd]; rfl
  · have hμ' : ¬ μ ∉ (embSubBox lo hi hB e).1.1.1 := hμ
    rw [dif_neg hμ, dif_neg hμ']

/-- **Local Sub-Box Dual Poincaré Vanishing:**
If `m ∈ ker(d₁*)` is supported in `∏ [lo, hi] ⊆ Λ_L` and `d₂ f = 0` on every 3-cell inside
`∏ [lo, hi]`, then `⟨m, f⟩ = 0` identically. -/
theorem bDot_eq_zero_of_bd2_zero_on_subbox {L : Fin 4 → ℕ} {lo hi : Fin 4 → ℕ}
    (hB : ∀ μ, lo μ ≤ hi μ ∧ hi μ < L μ) {m : BCochain ℤ L 2} (hClosed : bdAdj ℤ L 1 m = 0)
    (hSupp : ∀ p : BoxCell L 2, m p ≠ 0 → inSubBox lo hi p) {f : BCochain ℝ L 2}
    (hZero : ∀ c : BoxCell L 3, inSubBox lo hi c → bd ℝ L 2 f c = 0) :
    bDot ℝ (fun p => (m p : ℝ)) f = 0 := by
  let fSub : BCochain ℝ (subL lo hi) 2 := fun p => f (embSubBox lo hi hB p)
  let mSub : BCochain ℤ (subL lo hi) 2 := fun p => m (embSubBox lo hi hB p)
  have hfClosed : bd ℝ (subL lo hi) 2 fSub = 0 := by
    ext c; rw [Pi.zero_apply, bd_comp_embSubBox lo hi hB 2 f c]
    exact hZero _ (embSubBox_mem_inSubBox lo hi hB c)
  have hmClosed : bdAdj ℤ (subL lo hi) 1 mSub = 0 := by
    ext e; rw [Pi.zero_apply, bdAdj1_comp_embSubBox_of_supp lo hi hB hSupp e, hClosed, Pi.zero_apply]
  have hmClosedR : bdAdj ℝ (subL lo hi) 1 (fun p => (mSub p : ℝ)) = 0 := by
    ext e; rw [Pi.zero_apply]
    have hCast : bdAdj ℝ (subL lo hi) 1 (fun p => (mSub p : ℝ)) e = (bdAdj ℤ (subL lo hi) 1 mSub e : ℝ) := by
      simp only [bdAdj, LinearMap.coe_mk, AddHom.coe_mk, Int.cast_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_; split_ifs <;> push_cast <;> ring
    rw [hCast, hmClosed, Pi.zero_apply, Int.cast_zero]
  have hfExact : bd ℝ (subL lo hi) 1 (poincareH ℝ (subL lo hi) 1 fSub) = fSub :=
    bd_poincareH_of_closed ℝ (subL lo hi) hfClosed
  have hDotEq : bDot ℝ (fun p => (m p : ℝ)) f = bDot ℝ (fun p => (mSub p : ℝ)) fSub := by
    unfold bDot
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image (embSubBox lo hi hB)))]
    · rw [Finset.sum_image fun _ _ _ _ h => embSubBox_injective lo hi hB h]
    · intro p _ hpNot
      have hm0 : m p = 0 := by
        by_contra hne
        obtain ⟨p', hp'⟩ := exists_embSubBox_of_inSubBox hB (hSupp p hne)
        exact hpNot (Finset.mem_image.mpr ⟨p', Finset.mem_univ _, hp'⟩)
      simp [hm0]
  rw [hDotEq, ← hfExact, bDot_comm, bDot_bd_eq_bdAdj, hmClosedR]
  unfold bDot; simp

end LocalSubBoxPoincare

/-! ### 2. Dependent Complex Fubini Product Helper -/

section DepProdTsum

private def insertPiEquiv' {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    {a : ι} {s : Finset ι} (ha : a ∉ s) :
    α a × ((i : ↥s) → α i.1) ≃ ((i : ↥(insert a s)) → α i.1) where
  toFun p i := if h : i.1 = a then h.symm ▸ p.1 else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
  invFun h := (h ⟨a, Finset.mem_insert_self a s⟩, fun i => h ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
  left_inv p := Prod.ext (dif_pos rfl) (funext fun ⟨i, hi⟩ => by
    have hne : i ≠ a := fun h => ha (h ▸ hi); exact dif_neg hne)
  right_inv h := funext fun ⟨i, hi⟩ => by
    by_cases hEq : i = a
    · subst hEq; exact dif_pos rfl
    · exact dif_neg hEq

/-- Dependent complex product-of-`tsum` factorization over a finite set `s`. -/
lemma prod_tsum_dep_complex' {ι : Type*} [DecidableEq ι] {α : ι → Type*}
    (s : Finset ι) (f : (i : ι) → α i → ℂ)
    (hf : ∀ i ∈ s, Summable (fun x => ‖f i x‖)) :
    Summable (fun g : (i : s) → α i.1 => ‖∏ i : s, f i.1 (g i)‖) ∧
    (∏ i ∈ s, ∑' x : α i, f i x) = ∑' g : (i : s) → α i.1, ∏ i : s, f i.1 (g i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨summable_of_hasFiniteSupport (Set.toFinite _), ?_⟩
    let e0 : Unit ≃ ((i : (∅ : Finset ι)) → α i.1) :=
      ⟨fun _ i => absurd i.2 (Finset.notMem_empty _), fun _ => (), fun _ => rfl,
       fun g => funext fun i => absurd i.2 (Finset.notMem_empty _)⟩
    rw [← e0.tsum_eq, tsum_fintype]; simp
  | @insert a s ha ih =>
    have hfa : Summable (fun x => ‖f a x‖) := hf a (Finset.mem_insert_self a s)
    obtain ⟨hSnorm, hEqS⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    let embS : ↥s ↪ ↥(insert a s) :=
      ⟨fun i => ⟨i.1, Finset.mem_insert_of_mem i.2⟩,
       fun _ _ h => Subtype.ext (congrArg (fun z : ↥(insert a s) => z.1) h)⟩
    have hProdEq : ∀ p : α a × ((i : ↥s) → α i.1),
        (∏ i : ↥(insert a s), f i.1 (insertPiEquiv' ha p i)) = f a p.1 * ∏ i : ↥s, f i.1 (p.2 i) := fun ⟨x, g⟩ => by
      have hIns : (Finset.univ : Finset ↥(insert a s)) =
          insert ⟨a, Finset.mem_insert_self a s⟩ ((Finset.univ : Finset ↥s).map embS) := by
        ext ⟨i, hi⟩
        simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, embS, Subtype.mk.injEq, true_and, true_iff]
        rcases Finset.mem_insert.mp hi with rfl | hs
        · left; rfl
        · right; exact ⟨⟨i, hs⟩, rfl⟩
      have hNotMem : (⟨a, Finset.mem_insert_self a s⟩ : ↥(insert a s)) ∉
          ((Finset.univ : Finset ↥s).map embS) := by
        simp only [Finset.mem_map, Finset.mem_univ, true_and, embS, not_exists]
        intro i hi; have hEq : i.1 = a := congrArg Subtype.val hi; exact ha (hEq ▸ i.2)
      rw [hIns, Finset.prod_insert hNotMem, Finset.prod_map]
      congr 1
      · change f a (insertPiEquiv' ha (x, g) ⟨a, Finset.mem_insert_self a s⟩) = f a x
        simp [insertPiEquiv']
      · refine Finset.prod_congr rfl fun i _ => ?_
        have hne : i.1 ≠ a := fun h => ha (h ▸ i.2)
        change f i.1 (insertPiEquiv' ha (x, g) ⟨i.1, Finset.mem_insert_of_mem i.2⟩) = f i.1 (g i)
        simp [insertPiEquiv', hne]
    have hProdNorm : Summable (fun p : α a × ((i : ↥s) → α i.1) => ‖f a p.1‖ * ‖∏ i : ↥s, f i.1 (p.2 i)‖) := by
      refine summable_of_sum_le (fun _ => mul_nonneg (norm_nonneg _) (norm_nonneg _))
        (c := (∑' x : α a, ‖f a x‖) * ∑' g : (i : ↥s) → α i.1, ‖∏ i : ↥s, f i.1 (g i)‖) fun F => ?_
      calc ∑ p ∈ F, ‖f a p.1‖ * ‖∏ i : ↥s, f i.1 (p.2 i)‖
          ≤ ∑ p ∈ F.image Prod.fst ×ˢ F.image Prod.snd, ‖f a p.1‖ * ‖∏ i : ↥s, f i.1 (p.2 i)‖ :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => Finset.mem_product.mpr
              ⟨Finset.mem_image.mpr ⟨p, hp, rfl⟩, Finset.mem_image.mpr ⟨p, hp, rfl⟩⟩)
              fun _ _ _ => mul_nonneg (norm_nonneg _) (norm_nonneg _)
        _ = (∑ x ∈ F.image Prod.fst, ‖f a x‖) * ∑ g ∈ F.image Prod.snd, ‖∏ i : ↥s, f i.1 (g i)‖ := by
            rw [Finset.sum_product, Finset.sum_mul_sum]
        _ ≤ _ := mul_le_mul (hfa.sum_le_tsum _ fun _ _ => norm_nonneg _)
            (hSnorm.sum_le_tsum _ fun _ _ => norm_nonneg _)
            (Finset.sum_nonneg fun _ _ => norm_nonneg _) (tsum_nonneg fun _ => norm_nonneg _)
    have hProdC : Summable (fun p : α a × ((i : ↥s) → α i.1) => f a p.1 * ∏ i : ↥s, f i.1 (p.2 i)) :=
      Summable.of_norm (hProdNorm.congr fun p => (norm_mul _ _).symm)
    refine ⟨(hProdNorm.comp_injective (insertPiEquiv' ha).symm.injective).congr fun g => ?_, ?_⟩
    · dsimp only [Function.comp_apply]
      rw [← norm_mul, ← hProdEq ((insertPiEquiv' ha).symm g), (insertPiEquiv' ha).apply_symm_apply]
    · rw [Finset.prod_insert ha, hEqS, (Summable.of_norm hfa).tsum_mul_tsum (Summable.of_norm hSnorm) hProdC,
        ← (insertPiEquiv' ha).tsum_eq]
      exact tsum_congr fun p => (hProdEq p).symm

end DepProdTsum

end
end SymmetryPhysics.LatticeGauge.U1ThooftDuality
