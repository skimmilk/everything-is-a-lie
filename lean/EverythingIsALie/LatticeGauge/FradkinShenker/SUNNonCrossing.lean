/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.LatticeGauge.FradkinShenker.SUNAdjointAreaLaw

/-!
# Non-Crossing `SU(N)` Matrix-Product Factorization

Provides the non-crossing partition combinatorics and exact `SU(N)` (`N ≥ 2`) matrix-product
factorization needed for the coupled 4D `SU(N)` gauge–Higgs super-polymer cluster expansion:
1. **Non-Crossing Combinatorics (`Crosses`, `crosses_biUnion_iff`, `exists_innermost_block`)**:
   crossing transitivity over crossing-connected unions and existence of an innermost block.
2. **Exact Non-Crossing Matrix-Product Factorization (`suN_comm_eq_scalar`,
   `integral_trace_orientedListProd_nonCrossing`)**: under `μProdLink4D N L (tiltedLinkMeasure N κ)`,
   any pairwise link-disjoint, global-conjugation-invariant, pairwise non-crossing family of
   real observables factorizes the fundamental Wilson loop trace into an exact product of scalars.
-/

namespace EverythingIsALie.LatticeGauge.FradkinShenkerSUN
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie
open scoped Matrix Real ENNReal BigOperators
open EverythingIsALie.Lie EverythingIsALie.LatticeGauge.SUND4 EverythingIsALie.LatticeGauge.SUNTemporal
open EverythingIsALie.LatticeGauge.SUND4Coupled EverythingIsALie.LatticeGauge.PolymerCluster
open EverythingIsALie.LatticeGauge.Z2D4 MeasureTheory
noncomputable section

/-! ### 1. Non-Crossing Partitions & Exact Matrix-Product Factorization -/

section NonCrossingMatrixFactor

def Crosses (I J : Finset ℕ) : Prop :=
  ∃ a ∈ I, ∃ b ∈ I, ∃ c ∈ J, ∃ d ∈ J, (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b)

instance instDecidableCrosses : DecidableRel Crosses := fun I J => by unfold Crosses; infer_instance
lemma crosses_symm {I J : Finset ℕ} (h : Crosses I J) : Crosses J I := by
  rcases h with ⟨a, ha, b, hb, c, hc, d, hd, h1 | h2⟩
  · exact ⟨c, hc, d, hd, a, ha, b, hb, Or.inr h1⟩
  · exact ⟨c, hc, d, hd, a, ha, b, hb, Or.inl h2⟩
lemma not_crosses_empty_right (I : Finset ℕ) : ¬ Crosses I ∅ := by rintro ⟨_, _, _, _, c, hc, _⟩; simp at hc
lemma crosses_mono {I I' J J' : Finset ℕ} (hI : I ⊆ I') (hJ : J ⊆ J') (h : Crosses I J) : Crosses I' J' := by
  rcases h with ⟨a, ha, b, hb, c, hc, d, hd, hord⟩; exact ⟨a, hI ha, b, hI hb, c, hJ hc, d, hJ hd, hord⟩

/-- **Transitivity of Non-Crossing over Crossing-Connected Unions.** -/
theorem crosses_biUnion_iff {α : Type*} [DecidableEq α] (𝒞 : Finset α) (T : α → Finset ℕ)
    (hConn : ∀ A ∈ 𝒞, ∀ B ∈ 𝒞, Relation.ReflTransGen (fun X Y => X ∈ 𝒞 ∧ Y ∈ 𝒞 ∧ Crosses (T X) (T Y)) A B)
    (D : Finset ℕ) (hDisj : ∀ A ∈ 𝒞, Disjoint (T A) D) :
    Crosses (𝒞.biUnion T) D ↔ ∃ A ∈ 𝒞, Crosses (T A) D := by
  refine ⟨fun hCr => ?_, fun ⟨A, hA, h⟩ => crosses_mono (Finset.subset_biUnion_of_mem T hA) Finset.Subset.rfl h⟩
  by_contra hNo; push Not at hNo
  have hAlt : ∃ c ∈ D, ∃ d ∈ D, c < d ∧ (∃ x ∈ 𝒞.biUnion T, c < x ∧ x < d) ∧ (∃ y ∈ 𝒞.biUnion T, y < c ∨ d < y) := by
    rcases hCr with ⟨a, ha, b, hb, c, hc, d, hd, ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩⟩
    · exact ⟨c, hc, d, hd, by omega, ⟨b, hb, h2, h3⟩, ⟨a, ha, Or.inl h1⟩⟩
    · exact ⟨c, hc, d, hd, by omega, ⟨a, ha, h1, h2⟩, ⟨b, hb, Or.inr h3⟩⟩
  rcases hAlt with ⟨c, hc, d, hd, hcd, ⟨x, hx, hcx, hxd⟩, ⟨y, hy, hyOut⟩⟩
  rcases Finset.mem_biUnion.mp hx with ⟨A₀, hA₀, hxA₀⟩; rcases Finset.mem_biUnion.mp hy with ⟨B₀, hB₀, hyB₀⟩
  have hSide : ∀ A ∈ 𝒞, (∀ z ∈ T A, c < z ∧ z < d) ∨ (∀ z ∈ T A, z < c ∨ d < z) := fun A hA => by
    by_contra hBoth; push Not at hBoth; rcases hBoth with ⟨⟨u, hu, huBad⟩, ⟨v, hv, hvBad⟩⟩
    have huc : u ≠ c := fun h => Finset.disjoint_left.mp (hDisj A hA) hu (h ▸ hc)
    have hud : u ≠ d := fun h => Finset.disjoint_left.mp (hDisj A hA) hu (h ▸ hd)
    have hvc : v ≠ c := fun h => Finset.disjoint_left.mp (hDisj A hA) hv (h ▸ hc)
    have hvd : v ≠ d := fun h => Finset.disjoint_left.mp (hDisj A hA) hv (h ▸ hd)
    have hvIn : c < v ∧ v < d := by omega
    rcases (by omega : u < c ∨ d < u) with huc' | hdu'
    · exact hNo A hA ⟨u, hu, v, hv, c, hc, d, hd, Or.inl ⟨huc', hvIn.1, hvIn.2⟩⟩
    · exact hNo A hA ⟨v, hv, u, hu, c, hc, d, hd, Or.inr ⟨hvIn.1, hvIn.2, hdu'⟩⟩
  have hA₀In : ∀ z ∈ T A₀, c < z ∧ z < d := (hSide A₀ hA₀).resolve_right fun h => by have := h x hxA₀; omega
  have hPres : ∀ {X Y}, Relation.ReflTransGen (fun P Q => P ∈ 𝒞 ∧ Q ∈ 𝒞 ∧ Crosses (T P) (T Q)) X Y →
      (∀ z ∈ T X, c < z ∧ z < d) → ∀ z ∈ T Y, c < z ∧ z < d := fun hp => by
    induction hp with
    | refl => exact id
    | @tail P Q _ hPQ ih =>
      intro hIn; have hPIn := ih hIn
      refine (hSide Q hPQ.2.1).resolve_right fun hQOut => ?_
      rcases hPQ.2.2 with ⟨a, ha, b, hb, u, hu, v, hv, h1 | h2⟩ <;>
        (have := hPIn a ha; have := hPIn b hb; have := hQOut u hu; have := hQOut v hv; omega)
  have hB₀In := hPres (hConn A₀ hA₀ B₀ hB₀) hA₀In y hyB₀; omega

theorem exists_innermost_block {α : Type*} [DecidableEq α] (Γ : Finset α) (hNe : Γ.Nonempty)
    (T : α → Finset ℕ) (hTne : ∀ γ ∈ Γ, (T γ).Nonempty)
    (hDisj : ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ ≠ γ₂ → Disjoint (T γ₁) (T γ₂))
    (hNC : ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ ≠ γ₂ → ¬ Crosses (T γ₁) (T γ₂)) :
    ∃ γ₀ ∈ Γ, ∃ h₀ : (T γ₀).Nonempty,
      ∀ γ ∈ Γ, γ ≠ γ₀ → ∀ r ∈ T γ, r < (T γ₀).min' h₀ ∨ (T γ₀).max' h₀ < r := by
  let span : α → ℕ := fun γ => if h : (T γ).Nonempty then (T γ).max' h - (T γ).min' h else 0
  obtain ⟨γ₀, hγ₀, hMin⟩ := Finset.exists_min_image Γ span hNe; have h₀ : (T γ₀).Nonempty := hTne γ₀ hγ₀
  refine ⟨γ₀, hγ₀, h₀, fun γ hγ hne r hr => ?_⟩; by_contra hIn
  have hne1 : r ≠ (T γ₀).min' h₀ := fun h => Finset.disjoint_left.mp (hDisj γ hγ γ₀ hγ₀ hne) hr (h ▸ Finset.min'_mem _ h₀)
  have hne2 : r ≠ (T γ₀).max' h₀ := fun h => Finset.disjoint_left.mp (hDisj γ hγ γ₀ hγ₀ hne) hr (h ▸ Finset.max'_mem _ h₀)
  have hrMid : (T γ₀).min' h₀ < r ∧ r < (T γ₀).max' h₀ := by omega
  have hAllIn : ∀ z ∈ T γ, (T γ₀).min' h₀ < z ∧ z < (T γ₀).max' h₀ := fun z hz => by
    have hzc1 : z ≠ (T γ₀).min' h₀ := fun h => Finset.disjoint_left.mp (hDisj γ hγ γ₀ hγ₀ hne) hz (h ▸ Finset.min'_mem _ h₀)
    have hzc2 : z ≠ (T γ₀).max' h₀ := fun h => Finset.disjoint_left.mp (hDisj γ hγ γ₀ hγ₀ hne) hz (h ▸ Finset.max'_mem _ h₀)
    by_contra hOut
    rcases (by omega : z < (T γ₀).min' h₀ ∨ (T γ₀).max' h₀ < z) with hL | hR
    · exact hNC γ₀ hγ₀ γ hγ hne.symm ⟨_, Finset.min'_mem _ h₀, _, Finset.max'_mem _ h₀, z, hz, r, hr, Or.inr ⟨hL, hrMid.1, hrMid.2⟩⟩
    · exact hNC γ₀ hγ₀ γ hγ hne.symm ⟨_, Finset.min'_mem _ h₀, _, Finset.max'_mem _ h₀, r, hr, z, hz, Or.inl ⟨hrMid.1, hrMid.2, hR⟩⟩
  have hγNe : (T γ).Nonempty := hTne γ hγ
  have h1 := hAllIn _ (Finset.min'_mem _ hγNe); have h2 := hAllIn _ (Finset.max'_mem _ hγNe)
  have hle := hMin γ hγ; simp only [span, dif_pos hγNe, dif_pos h₀] at hle; omega

theorem suN_comm_eq_scalar {N : ℕ} (hN : 2 ≤ N) (M : Matrix (Fin N) (Fin N) ℂ)
    (hcomm : ∀ h : CompactSU N, h.1 * M = M * h.1) :
    M = (M.trace / (N : ℂ)) • (1 : Matrix (Fin N) (Fin N) ℂ) := by
  have hoff : ∀ i j : Fin N, i ≠ j → M i j = 0 := fun i j hij => by
    let D := suNBlock i j hij Complex.I 0 (by simp)
    have h := congrFun (congrFun (hcomm D) i) j; simp only [Matrix.mul_apply] at h
    rw [Finset.sum_eq_single i (fun k _ hki => by simp [D, suNBlock, hki, Ne.symm hki, hij]) (fun hm => absurd (Finset.mem_univ _) hm),
      Finset.sum_eq_single j (fun k _ hkj => by simp [D, suNBlock, hkj, hij.symm]) (fun hm => absurd (Finset.mem_univ _) hm)] at h
    simp only [D, suNBlock, Matrix.of_apply, and_self, ↓reduceIte, hij.symm, and_false, false_and, Complex.star_def, Complex.conj_I] at h
    exact (mul_eq_zero.mp (show (2 * Complex.I) * M i j = 0 by linear_combination h)).resolve_left (mul_ne_zero two_ne_zero Complex.I_ne_zero)
  have hdiag : ∀ i j : Fin N, M i i = M j j := fun i j => by
    by_cases hij : i = j; (subst hij; rfl)
    let R := suNBlock i j hij 0 1 (by simp)
    have h := congrFun (congrFun (hcomm R) i) j; simp only [Matrix.mul_apply] at h
    rw [Finset.sum_eq_single j (fun k _ hkj => by by_cases hki : k = i; (subst hki; simp [R, suNBlock]); simp [R, suNBlock, hkj, hki, Ne.symm hki, hij])
        (fun hm => absurd (Finset.mem_univ _) hm),
      Finset.sum_eq_single i (fun k _ hki => by by_cases hkj : k = j; (subst hkj; simp [R, suNBlock, Ne.symm hij]); simp [R, suNBlock, hki, hkj, Ne.symm hij])
        (fun hm => absurd (Finset.mem_univ _) hm)] at h
    have hRij : R.1 i j = 1 := by simp [R, suNBlock, Ne.symm hij]
    rw [hRij, one_mul, mul_one] at h; exact h.symm
  have h0 : Fin N := ⟨0, by omega⟩; have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have htr : M.trace = (N : ℂ) * M h0 h0 := by
    simp only [Matrix.trace, Matrix.diag_apply, hdiag _ h0, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ext i j; by_cases hij : i = j
  · subst hij; rw [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, htr, mul_div_cancel_left₀ _ hN0, hdiag i h0]
  · simp [hij, hoff i j hij]

section LoopFactorization
variable {L : Fin 4 → ℕ}

def sublistOfFinset {α : Type*} (ls : List α) (R : Finset ℕ) : List α :=
  (ls.zipIdx.filter (fun p => p.2 ∈ R)).map Prod.fst
def touchedIdx (ls : List (Link4D L × Bool)) (E : Finset (Link4D L)) : Finset ℕ :=
  (Finset.range ls.length).filter (fun r => ∃ h : r < ls.length, (ls[r]'h).1 ∈ E)

private lemma ico_zero_eq_range (n : ℕ) : Finset.Ico 0 n = Finset.range n := by ext x; simp

lemma sublistOfFinset_range {α : Type*} (ls : List α) : sublistOfFinset ls (Finset.range ls.length) = ls := by
  have hfilt : ∀ (l : List α) (k : ℕ), ((l.zipIdx k).filter (fun p => p.2 ∈ Finset.Ico k (k + l.length))).map Prod.fst = l := fun l => by
    induction l with
    | nil => intro k; simp
    | cons x xs ih =>
      intro k; simp only [List.zipIdx_cons, List.filter_cons, List.length_cons]
      have hk : k ∈ Finset.Ico k (k + (xs.length + 1)) := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
      simp only [decide_eq_true hk, ↓reduceIte, List.map_cons]; congr 1
      have hsub : (xs.zipIdx (k + 1)).filter (fun p => decide (p.2 ∈ Finset.Ico k (k + (xs.length + 1)))) =
          (xs.zipIdx (k + 1)).filter (fun p => decide (p.2 ∈ Finset.Ico (k + 1) (k + 1 + xs.length))) :=
        List.filter_congr fun p hp => by have := List.mem_zipIdx hp; simp only [decide_eq_decide, Finset.mem_Ico]; omega
      rw [hsub]; exact ih (k + 1)
  simpa [sublistOfFinset, ico_zero_eq_range] using hfilt ls 0

lemma sublistOfFinset_split_lt {α : Type*} (ls : List α) (R : Finset ℕ) (a : ℕ) :
    sublistOfFinset ls R = sublistOfFinset ls (R.filter (· < a)) ++ sublistOfFinset ls (R.filter (a ≤ ·)) := by
  have hgen : ∀ (l : List α) (k : ℕ), ((l.zipIdx k).filter (fun p => p.2 ∈ R)).map Prod.fst =
      ((l.zipIdx k).filter (fun p => p.2 ∈ R.filter (· < a))).map Prod.fst ++
      ((l.zipIdx k).filter (fun p => p.2 ∈ R.filter (a ≤ ·))).map Prod.fst := fun l => by
    induction l with
    | nil => intro k; simp
    | cons x xs ih =>
      intro k; simp only [List.zipIdx_cons, List.filter_cons, Finset.mem_filter]
      by_cases hkR : k ∈ R
      · by_cases hka : k < a
        · simp [hkR, hka, show ¬ a ≤ k by omega, ih (k + 1)]
        · have hAllGe : (xs.zipIdx (k + 1)).filter (fun p => decide (p.2 ∈ R) && decide (p.2 < a)) = [] :=
            List.filter_eq_nil_iff.mpr fun p hp => by have := List.mem_zipIdx hp; simp only [Bool.and_eq_true, decide_eq_true_eq, not_and]; omega
          simp [hkR, hka, show a ≤ k by omega, ih (k + 1), hAllGe]
      · simp [hkR, ih (k + 1)]
  exact hgen ls 0

lemma sublistOfFinset_mem_iff {α : Type*} (ls : List α) (R : Finset ℕ) (x : α) :
    x ∈ sublistOfFinset ls R ↔ ∃ r ∈ R, ∃ h : r < ls.length, ls[r]'h = x := by
  have hgen : ∀ (l : List α) (k : ℕ), x ∈ ((l.zipIdx k).filter (fun p => p.2 ∈ R)).map Prod.fst ↔
      ∃ j : ℕ, k + j ∈ R ∧ ∃ h : j < l.length, l[j]'h = x := fun l => by
    induction l with
    | nil => intro k; simp
    | cons y ys ih =>
      intro k; simp only [List.zipIdx_cons, List.filter_cons]
      by_cases hk : k ∈ R
      · simp only [decide_eq_true hk, ↓reduceIte, List.map_cons, List.mem_cons, ih (k + 1)]
        refine ⟨?_, ?_⟩
        · rintro (rfl | ⟨j, hjR, hjLt, rfl⟩)
          · exact ⟨0, by simpa using hk, by simp, rfl⟩
          · exact ⟨j + 1, by rwa [show k + (j + 1) = k + 1 + j by omega], by simp [hjLt], rfl⟩
        · rintro ⟨j, hjR, hjLt, rfl⟩; cases j with
          | zero => exact Or.inl rfl
          | succ j => exact Or.inr ⟨j, by rwa [show k + 1 + j = k + (j + 1) by omega], by simp at hjLt; exact hjLt, rfl⟩
      · simp only [decide_eq_false hk, Bool.false_eq_true, ↓reduceIte, ih (k + 1)]
        constructor
        · rintro ⟨j, hjR, hjLt, rfl⟩
          exact ⟨j + 1, by rwa [show k + (j + 1) = k + 1 + j by omega], by simp [hjLt], rfl⟩
        · rintro ⟨j, hjR, hjLt, rfl⟩; cases j with
          | zero => simp at hjR; exact absurd hjR hk
          | succ j => exact ⟨j, by rwa [show k + 1 + j = k + (j + 1) by omega], by simp at hjLt; exact hjLt, rfl⟩
  simpa [sublistOfFinset] using hgen ls 0

lemma sublistOfFinset_length {α : Type*} (ls : List α) {R : Finset ℕ} (hR : R ⊆ Finset.range ls.length) :
    (sublistOfFinset ls R).length = R.card := by
  have hgen : ∀ (l : List α) (k : ℕ) (S : Finset ℕ), S ⊆ Finset.Ico k (k + l.length) →
      ((l.zipIdx k).filter (fun p => p.2 ∈ S)).length = S.card := fun l => by
    induction l with
    | nil => intro k S hS; simp at hS; simp [hS]
    | cons x xs ih =>
      intro k S hS; simp only [List.zipIdx_cons, List.filter_cons]
      have hSub : S.erase k ⊆ Finset.Ico (k + 1) (k + 1 + xs.length) := fun r hr => by
        rcases Finset.mem_erase.mp hr with ⟨hne, hrS⟩; have := Finset.mem_Ico.mp (hS hrS); simp only [List.length_cons] at this
        exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have hEq : (xs.zipIdx (k + 1)).filter (fun p => decide (p.2 ∈ S)) = (xs.zipIdx (k + 1)).filter (fun p => decide (p.2 ∈ S.erase k)) :=
        List.filter_congr fun p hp => by
          have := List.mem_zipIdx hp
          simp only [Finset.mem_erase, show p.2 ≠ k by omega, ne_eq, not_false_eq_true, true_and]
      by_cases hk : k ∈ S
      · simp only [decide_eq_true hk, ↓reduceIte, List.length_cons, hEq, ih (k + 1) (S.erase k) hSub, Finset.card_erase_add_one hk]
      · simp only [decide_eq_false hk, Bool.false_eq_true, ↓reduceIte, hEq, ih (k + 1) (S.erase k) hSub, Finset.erase_eq_of_notMem hk]
  simpa [sublistOfFinset, ico_zero_eq_range] using hgen ls 0 R (by simpa [ico_zero_eq_range] using hR)

lemma sublistOfFinset_links_nodup (ls : List (Link4D L × Bool)) (hnd : (ls.map Prod.fst).Nodup) (R : Finset ℕ) :
    ((sublistOfFinset ls R).map Prod.fst).Nodup := by
  have hsub : List.Sublist (sublistOfFinset ls R) ls := by
    have h1 : List.Sublist (ls.zipIdx.filter (fun p => p.2 ∈ R)) ls.zipIdx := List.filter_sublist
    simpa [sublistOfFinset] using h1.map Prod.fst
  exact hnd.sublist (hsub.map Prod.fst)

lemma measurePreserving_conj_tilted {N : ℕ} (κ : ℝ) (h : CompactSU N) :
    MeasurePreserving (fun u : CompactSU N => h * u * h⁻¹) (tiltedLinkMeasure N κ) (tiltedLinkMeasure N κ) := by
  have hm : Measurable (fun u : CompactSU N => h * u * h⁻¹) := ((continuous_const.mul continuous_id).mul continuous_const).measurable
  refine ⟨hm, ?_⟩; ext s hs
  rw [Measure.map_apply hm hs, tiltedLinkMeasure, densityLinkMeasure, withDensity_apply _ (hm hs), withDensity_apply _ hs,
    ← lintegral_indicator (hm hs), ← lintegral_indicator hs]
  have hcomp := (measurePreserving_left_right_mul_suN N h h⁻¹).lintegral_comp_emb
    ((MeasurableEquiv.mulLeft h).trans (MeasurableEquiv.mulRight h⁻¹)).measurableEmbedding
    (s.indicator (fun v => ENNReal.ofReal (linkWeight N κ v / linkPartition N κ)))
  rw [← hcomp]; refine lintegral_congr fun u => ?_
  by_cases hu : h * u * h⁻¹ ∈ s
  · rw [Set.indicator_of_mem hu, Set.indicator_of_mem (show u ∈ (fun u => h * u * h⁻¹) ⁻¹' s from hu), linkWeight_conj]
  · rw [Set.indicator_of_notMem hu, Set.indicator_of_notMem (show u ∉ (fun u => h * u * h⁻¹) ⁻¹' s from hu)]

lemma orientedListProd_conj {N : ℕ} (h : CompactSU N) (U : Config4D N L) :
    ∀ ls : List (Link4D L × Bool), orientedListProd (fun e => h * U e * h⁻¹) ls = h.1 * orientedListProd U ls * h⁻¹.1
  | [] => by simp [orientedListProd, show h.1 * h⁻¹.1 = 1 from h.2.1.2]
  | a :: rest => by
    rw [orientedListProd, orientedListProd, orientedListProd_conj h U rest]
    have h1 : orientedLinkMat (fun e => h * U e * h⁻¹) a = h.1 * orientedLinkMat U a * h⁻¹.1 := by
      unfold orientedLinkMat; split_ifs
      · rfl
      · change (h * U a.1 * h⁻¹)⁻¹.1 = h.1 * (U a.1)⁻¹.1 * h⁻¹.1
        rw [show (h * U a.1 * h⁻¹)⁻¹ = h * (U a.1)⁻¹ * h⁻¹ by group]; rfl
    rw [h1]; simp only [Matrix.mul_assoc]
    rw [show h⁻¹.1 * (h.1 * (orientedListProd U rest * h⁻¹.1)) = (h⁻¹.1 * h.1) * (orientedListProd U rest * h⁻¹.1) by simp [Matrix.mul_assoc],
      show h⁻¹.1 * h.1 = 1 from h.2.1.1, Matrix.one_mul]

lemma integral_orientedListProd_mul_eq_scalar {N : ℕ} (hN : 2 ≤ N) (κ : ℝ)
    (ls : List (Link4D L × Bool)) {F : Config4D N L → ℝ} (hFcont : Continuous F)
    (hConj : ∀ (h : CompactSU N) U, F (fun e => h * U e * h⁻¹) = F U) (i j : Fin N) :
    ∫ U, orientedListProd U ls i j * (F U : ℂ) ∂(μProdLink4D N L (tiltedLinkMeasure N κ)) =
      (((1 : ℂ) / (N : ℂ)) * ∫ U, (orientedListProd U ls).trace * (F U : ℂ) ∂(μProdLink4D N L (tiltedLinkMeasure N κ))) *
        (1 : Matrix (Fin N) (Fin N) ℂ) i j := by
  set μ := μProdLink4D N L (tiltedLinkMeasure N κ)
  let M : Matrix (Fin N) (Fin N) ℂ := Matrix.of fun a b => ∫ U, orientedListProd U ls a b * (F U : ℂ) ∂μ
  have hint : ∀ a b : Fin N, Integrable (fun U => orientedListProd U ls a b * (F U : ℂ)) μ := fun a b =>
    ((continuous_orientedListProd N ls a b).mul (Complex.continuous_ofReal.comp hFcont)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hcomm : ∀ h : CompactSU N, h.1 * M = M * h.1 := fun h => by
    have hconjM : h.1 * M * h⁻¹.1 = M := by
      ext r c; simp only [Matrix.mul_apply, M, Matrix.of_apply]
      simp_rw [show ∀ a : Fin N, (∑ b, h.1 r b * ∫ U, orientedListProd U ls b a * (F U : ℂ) ∂μ) * h⁻¹.1 a c =
          ∫ U, (∑ b, h.1 r b * (orientedListProd U ls b a * (F U : ℂ)) * h⁻¹.1 a c) ∂μ from fun a => by
        rw [Finset.sum_mul, integral_finsetSum _ fun b _ => ((hint b a).const_mul _).mul_const _]
        exact Finset.sum_congr rfl fun b _ => by rw [← integral_const_mul, ← integral_mul_const]]
      rw [← integral_finsetSum _ fun a _ => integrable_finsetSum _ fun b _ => ((hint b a).const_mul _).mul_const _]
      let eConj : Config4D N L ≃ᵐ Config4D N L :=
        { toFun := fun U e => h * U e * h⁻¹, invFun := fun U e => h⁻¹ * U e * h,
          left_inv := fun U => funext fun e => by group, right_inv := fun U => funext fun e => by group,
          measurable_toFun := measurable_pi_lambda _ fun e => (((continuous_const.mul continuous_id).mul continuous_const).measurable).comp (measurable_pi_apply e),
          measurable_invFun := measurable_pi_lambda _ fun e => (((continuous_const.mul continuous_id).mul continuous_const).measurable).comp (measurable_pi_apply e) }
      have hmp : MeasurePreserving eConj μ μ := measurePreserving_pi _ _ fun _ => measurePreserving_conj_tilted κ h
      rw [← hmp.integral_comp' (g := fun U => orientedListProd U ls r c * (F U : ℂ))]
      refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
      change _ = orientedListProd (fun e => h * U e * h⁻¹) ls r c * (F (fun e => h * U e * h⁻¹) : ℂ)
      rw [orientedListProd_conj h U ls, hConj h U, Matrix.mul_apply]; simp only [Matrix.mul_apply, Finset.sum_mul]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    calc h.1 * M = (h.1 * M) * (h⁻¹.1 * h.1) := by rw [show h⁻¹.1 * h.1 = 1 from h.2.1.1, Matrix.mul_one]
      _ = (h.1 * M * h⁻¹.1) * h.1 := by simp only [Matrix.mul_assoc]
      _ = M * h.1 := by rw [hconjM]
  have htr : M.trace = ∫ U, (orientedListProd U ls).trace * (F U : ℂ) ∂μ := by
    simp only [Matrix.trace, Matrix.diag_apply, M, Matrix.of_apply]
    rw [← integral_finsetSum _ fun a _ => hint a a]
    exact integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only; rw [Finset.sum_mul])
  have hij := congrFun (congrFun (suN_comm_eq_scalar hN M hcomm) i) j
  simp only [M, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, htr, one_div] at hij ⊢
  rw [div_eq_inv_mul] at hij; exact hij

lemma integral_sublist_strip_untouched {N : ℕ} (hN : 2 ≤ N) (κ : ℝ)
    (ls : List (Link4D L × Bool)) (hnd : (ls.map Prod.fst).Nodup)
    (E : Finset (Link4D L)) {F : Config4D N L → ℝ} (hFcont : Continuous F)
    (hDep : ∀ U V, (∀ e ∈ E, U e = V e) → F U = F V) :
    ∀ (R : Finset ℕ), R ⊆ Finset.range ls.length → ∀ i j : Fin N,
      ∫ U, orientedListProd U (sublistOfFinset ls R) i j * (F U : ℂ) ∂(μProdLink4D N L (tiltedLinkMeasure N κ)) =
        ((fundEigenvalue N κ : ℂ) ^ (R \ touchedIdx ls E).card) *
          ∫ U, orientedListProd U (sublistOfFinset ls (R ∩ touchedIdx ls E)) i j * (F U : ℂ)
            ∂(μProdLink4D N L (tiltedLinkMeasure N κ)) := by
  intro R
  induction hK : (R \ touchedIdx ls E).card using Nat.strong_induction_on generalizing R with
  | _ k ih =>
    intro hR i j
    by_cases hEmp : R \ touchedIdx ls E = ∅
    · rw [← hK, hEmp, Finset.card_empty, pow_zero, one_mul, Finset.inter_eq_left.mpr (Finset.sdiff_eq_empty_iff_subset.mp hEmp)]
    · obtain ⟨r₀, hr₀⟩ := Finset.nonempty_iff_ne_empty.mpr hEmp
      rcases Finset.mem_sdiff.mp hr₀ with ⟨hr₀R, hr₀NotT⟩
      have hr₀Lt : r₀ < ls.length := Finset.mem_range.mp (hR hr₀R)
      let e₀ := (ls[r₀]'hr₀Lt).1
      have he₀NotE : e₀ ∉ E := fun he => hr₀NotT (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hr₀Lt, hr₀Lt, he⟩)
      set R_L := R.filter (· < r₀); set R_ge := R.filter (r₀ ≤ ·); set R_gt := R.filter (r₀ < ·)
      have hEqMid : R_ge.filter (· < r₀ + 1) = {r₀} := by ext r; simp only [R_ge, Finset.mem_filter, Finset.mem_singleton]; exact ⟨fun ⟨⟨_, h1⟩, h2⟩ => by omega, fun h => by subst h; exact ⟨⟨hr₀R, le_rfl⟩, by omega⟩⟩
      have hEqGt : R_ge.filter (r₀ + 1 ≤ ·) = R_gt := by ext r; simp only [R_ge, R_gt, Finset.mem_filter]; exact ⟨fun ⟨⟨hr, _⟩, h⟩ => ⟨hr, by omega⟩, fun ⟨hr, h⟩ => ⟨⟨hr, by omega⟩, by omega⟩⟩
      have hSing : sublistOfFinset ls {r₀} = [ls[r₀]'hr₀Lt] := by
        have hlen := sublistOfFinset_length ls (R := {r₀}) (by simp [Finset.mem_range.mpr hr₀Lt]); simp only [Finset.card_singleton] at hlen
        cases hL : sublistOfFinset ls {r₀} with
        | nil => simp [hL] at hlen
        | cons x xs =>
          simp only [hL, List.length_cons, Nat.succ.injEq, List.length_eq_zero_iff] at hlen; subst hlen
          rcases (sublistOfFinset_mem_iff ls {r₀} x).mp (by rw [hL]; simp) with ⟨r, hr, hlt, rfl⟩
          have hrEq : r = r₀ := Finset.mem_singleton.mp hr; subst hrEq; rfl
      have hR_erase : sublistOfFinset ls (R.erase r₀) = sublistOfFinset ls R_L ++ sublistOfFinset ls R_gt := by
        rw [sublistOfFinset_split_lt ls (R.erase r₀) r₀]; congr 1
        · congr 1; ext r; simp only [R_L, Finset.mem_filter, Finset.mem_erase]; exact ⟨fun ⟨⟨_, hr⟩, h⟩ => ⟨hr, h⟩, fun ⟨hr, h⟩ => ⟨⟨by omega, hr⟩, h⟩⟩
        · congr 1; ext r; simp only [R_gt, Finset.mem_filter, Finset.mem_erase]; exact ⟨fun ⟨⟨hne, hr⟩, h⟩ => ⟨hr, by omega⟩, fun ⟨hr, h⟩ => ⟨⟨by omega, hr⟩, by omega⟩⟩
      have hSplitAll : ∀ U : Config4D N L, orientedListProd U (sublistOfFinset ls R) =
          orientedListProd U (sublistOfFinset ls R_L) * (orientedLinkMat U (ls[r₀]'hr₀Lt) * orientedListProd U (sublistOfFinset ls R_gt)) := fun U => by
        rw [sublistOfFinset_split_lt ls R r₀, show R.filter (· < r₀) = R_L from rfl, show R.filter (r₀ ≤ ·) = R_ge from rfl,
          sublistOfFinset_split_lt ls R_ge (r₀ + 1), hEqMid, hEqGt, hSing, orientedListProd_append, orientedListProd_append]
        simp only [orientedListProd, Matrix.mul_one]
      have hDisjE₀ : ∀ s ∈ sublistOfFinset ls (R.erase r₀), s.1 ≠ e₀ := fun s hs hEq => by
        rcases (sublistOfFinset_mem_iff ls (R.erase r₀) s).mp hs with ⟨r, hr, hlt, rfl⟩
        have h1 : (ls.map Prod.fst)[r]'(by simpa using hlt) = (ls.map Prod.fst)[r₀]'(by simpa using hr₀Lt) := by simp [e₀, hEq]
        exact (Finset.mem_erase.mp hr).1 (congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨r, by simpa using hlt⟩) (a₂ := ⟨r₀, by simpa using hr₀Lt⟩) h1))
      have hStep : ∫ U, orientedListProd U (sublistOfFinset ls R) i j * (F U : ℂ) ∂(μProdLink4D N L (tiltedLinkMeasure N κ)) =
          (fundEigenvalue N κ : ℂ) * ∫ U, orientedListProd U (sublistOfFinset ls (R.erase r₀)) i j * (F U : ℂ) ∂(μProdLink4D N L (tiltedLinkMeasure N κ)) := by
        set μ := μProdLink4D N L (tiltedLinkMeasure N κ)
        have hExpand : ∀ U : Config4D N L, orientedListProd U (sublistOfFinset ls R) i j * (F U : ℂ) =
            ∑ a : Fin N, ∑ b : Fin N, orientedLinkMat U (ls[r₀]'hr₀Lt) a b *
              (orientedListProd U (sublistOfFinset ls R_L) i a * orientedListProd U (sublistOfFinset ls R_gt) b j * (F U : ℂ)) := fun U => by
          rw [hSplitAll U, Matrix.mul_apply, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => ?_; rw [Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun b _ => by ring
        have hIntAB : ∀ a b : Fin N, Integrable (fun U => orientedLinkMat U (ls[r₀]'hr₀Lt) a b *
            (orientedListProd U (sublistOfFinset ls R_L) i a * orientedListProd U (sublistOfFinset ls R_gt) b j * (F U : ℂ))) μ := fun a b =>
          ((continuous_orientedLinkMat N _ a b).mul (((continuous_orientedListProd N _ i a).mul (continuous_orientedListProd N _ b j)).mul
            (Complex.continuous_ofReal.comp hFcont))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        simp_rw [hExpand]
        rw [integral_finsetSum Finset.univ (f := fun a U => ∑ b : Fin N, orientedLinkMat U (ls[r₀]'hr₀Lt) a b *
            (orientedListProd U (sublistOfFinset ls R_L) i a * orientedListProd U (sublistOfFinset ls R_gt) b j * (F U : ℂ)))
            fun a _ => integrable_finsetSum _ fun b _ => hIntAB a b]
        have hIn : ∀ a : Fin N, ∫ U, (∑ b : Fin N, orientedLinkMat U (ls[r₀]'hr₀Lt) a b *
              (orientedListProd U (sublistOfFinset ls R_L) i a * orientedListProd U (sublistOfFinset ls R_gt) b j * (F U : ℂ))) ∂μ =
            (fundEigenvalue N κ : ℂ) * ∫ U, orientedListProd U (sublistOfFinset ls R_L) i a * orientedListProd U (sublistOfFinset ls R_gt) a j * (F U : ℂ) ∂μ := fun a => by
          rw [integral_finsetSum Finset.univ (f := fun b U => orientedLinkMat U (ls[r₀]'hr₀Lt) a b *
            (orientedListProd U (sublistOfFinset ls R_L) i a * orientedListProd U (sublistOfFinset ls R_gt) b j * (F U : ℂ))) fun b _ => hIntAB a b]
          have hPair : ∀ b : Fin N, ∫ U, orientedLinkMat U (ls[r₀]'hr₀Lt) a b *
                (orientedListProd U (sublistOfFinset ls R_L) i a * orientedListProd U (sublistOfFinset ls R_gt) b j * (F U : ℂ)) ∂μ =
              ((fundEigenvalue N κ : ℂ) * (1 : Matrix (Fin N) (Fin N) ℂ) a b) *
                ∫ U, orientedListProd U (sublistOfFinset ls R_L) i a * orientedListProd U (sublistOfFinset ls R_gt) b j * (F U : ℂ) ∂μ := fun b => by
            rw [integral_mul_of_disjoint_linkDeps_prod ({e₀} : Finset (Link4D L))
              (fun U V hUV => by simp [orientedLinkMat, e₀, hUV e₀ (Finset.mem_singleton_self e₀)])
              (fun U V hUV => by
                rw [orientedListProd_eq_of_eq_on (ls := sublistOfFinset ls R_L) fun s hs => hUV s.1 (by simp only [Finset.mem_singleton]; exact hDisjE₀ s (by rw [hR_erase]; exact List.mem_append_left _ hs)),
                  orientedListProd_eq_of_eq_on (ls := sublistOfFinset ls R_gt) fun s hs => hUV s.1 (by simp only [Finset.mem_singleton]; exact hDisjE₀ s (by rw [hR_erase]; exact List.mem_append_right _ hs)),
                  hDep U V fun e he => hUV e (by simp only [Finset.mem_singleton]; intro hEq; exact he₀NotE (hEq ▸ he))])]
            congr 1; cases hb : (ls[r₀]'hr₀Lt).2
            · simp only [orientedLinkMat, hb, Bool.false_eq_true, ↓reduceIte]
              rw [integral_singleLink_tilted (f := fun u : CompactSU N => u⁻¹.1 a b) L κ e₀ ((continuous_suN_entry N a b).comp continuous_inv), integral_tiltedLink_inv_entry hN κ a b]
            · simp only [orientedLinkMat, hb, ↓reduceIte]
              rw [integral_singleLink_tilted (f := fun u : CompactSU N => u.1 a b) L κ e₀ (continuous_suN_entry N a b), integral_tiltedLink_entry hN κ a b]
          simp_rw [hPair]; rw [Finset.sum_eq_single a (fun b _ hba => by simp [Ne.symm hba]) (fun hm => absurd (Finset.mem_univ _) hm)]
          simp [Matrix.one_apply_eq]
        simp_rw [hIn, ← Finset.mul_sum]
        rw [← integral_finsetSum Finset.univ (f := fun a U => orientedListProd U (sublistOfFinset ls R_L) i a * orientedListProd U (sublistOfFinset ls R_gt) a j * (F U : ℂ)) fun a _ =>
          (((continuous_orientedListProd N _ i a).mul (continuous_orientedListProd N _ a j)).mul (Complex.continuous_ofReal.comp hFcont)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
        congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun U => ?_)
        dsimp only; rw [hR_erase, orientedListProd_append, Matrix.mul_apply, Finset.sum_mul]
      have hSdiffEq : R.erase r₀ \ touchedIdx ls E = (R \ touchedIdx ls E).erase r₀ := by ext r; simp only [Finset.mem_sdiff, Finset.mem_erase]; tauto
      have hInterEq : R.erase r₀ ∩ touchedIdx ls E = R ∩ touchedIdx ls E := by
        ext r; simp only [Finset.mem_inter, Finset.mem_erase]; exact ⟨fun ⟨⟨_, hr⟩, ht⟩ => ⟨hr, ht⟩, fun ⟨hr, ht⟩ => ⟨⟨fun h => hr₀NotT (h ▸ ht), hr⟩, ht⟩⟩
      rw [hStep, ih (R.erase r₀ \ touchedIdx ls E).card (by rw [hSdiffEq, ← hK]; exact Finset.card_erase_lt_of_mem hr₀) (R.erase r₀) rfl
        ((Finset.erase_subset r₀ R).trans hR) i j, hSdiffEq, hInterEq, ← mul_assoc, ← pow_succ', Finset.card_erase_add_one hr₀, hK]

/-- **Exact Non-Crossing Matrix-Product Factorization Theorem (`∀ N ≥ 2`).** -/
theorem integral_trace_orientedListProd_nonCrossing {N : ℕ} (hN : 2 ≤ N) (κ : ℝ) (hlam : fundEigenvalue N κ ≠ 0)
    (ls : List (Link4D L × Bool)) (hnd : (ls.map Prod.fst).Nodup)
    {ι : Type*} [DecidableEq ι] (Γ : Finset ι) (E : ι → Finset (Link4D L)) (F : ι → Config4D N L → ℝ)
    (hCont : ∀ γ ∈ Γ, Continuous (F γ)) (hDep : ∀ γ ∈ Γ, ∀ U V, (∀ e ∈ E γ, U e = V e) → F γ U = F γ V)
    (hConj : ∀ γ ∈ Γ, ∀ (h : CompactSU N) U, F γ (fun e => h * U e * h⁻¹) = F γ U)
    (hDisj : ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ ≠ γ₂ → Disjoint (E γ₁) (E γ₂))
    (hNC : ∀ γ₁ ∈ Γ, ∀ γ₂ ∈ Γ, γ₁ ≠ γ₂ → ¬ Crosses (touchedIdx ls (E γ₁)) (touchedIdx ls (E γ₂))) :
    ∫ U, ((1 : ℂ) / (N : ℂ)) * (orientedListProd U ls).trace * (∏ γ ∈ Γ, (F γ U : ℂ)) ∂(μProdLink4D N L (tiltedLinkMeasure N κ)) =
      ((fundEigenvalue N κ : ℂ) ^ ls.length) *
        ∏ γ ∈ Γ, ((fundEigenvalue N κ : ℂ) ^ (touchedIdx ls (E γ)).card)⁻¹ *
          ∫ U, ((1 : ℂ) / (N : ℂ)) * (orientedListProd U (sublistOfFinset ls (touchedIdx ls (E γ)))).trace * (F γ U : ℂ)
            ∂(μProdLink4D N L (tiltedLinkMeasure N κ)) := by
  set μ := μProdLink4D N L (tiltedLinkMeasure N κ); set lamC : ℂ := (fundEigenvalue N κ : ℂ)
  have hlamC : lamC ≠ 0 := Complex.ofReal_ne_zero.mpr hlam
  have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let act : ι → ℂ := fun γ => (lamC ^ (touchedIdx ls (E γ)).card)⁻¹ *
    ∫ U, ((1 : ℂ) / (N : ℂ)) * (orientedListProd U (sublistOfFinset ls (touchedIdx ls (E γ)))).trace * (F γ U : ℂ) ∂μ
  have hMat : ∀ (k : ℕ) (Γ' : Finset ι), Γ'.card = k → Γ' ⊆ Γ → ∀ (R : Finset ℕ), R ⊆ Finset.range ls.length →
      (∀ γ ∈ Γ', touchedIdx ls (E γ) ⊆ R) → ∀ i j : Fin N,
        ∫ U, orientedListProd U (sublistOfFinset ls R) i j * (∏ γ ∈ Γ', (F γ U : ℂ)) ∂μ =
          (lamC ^ R.card * ∏ γ ∈ Γ', act γ) * (1 : Matrix (Fin N) (Fin N) ℂ) i j := fun k => by
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro Γ' hk hΓ' R hR hTR i j
      by_cases hEmpty : Γ' = ∅
      · subst hEmpty; simp only [Finset.prod_empty, mul_one]
        rw [integral_orientedListProd_tilted hN κ _ (sublistOfFinset_links_nodup ls hnd R) i j, sublistOfFinset_length ls hR]
      · by_cases hHasEmpty : ∃ γ₀ ∈ Γ', touchedIdx ls (E γ₀) = ∅
        · rcases hHasEmpty with ⟨γ₀, hγ₀, hT0⟩
          have hDisjR : ∀ s ∈ sublistOfFinset ls R, s.1 ∉ E γ₀ := fun s hs he => by
            rcases (sublistOfFinset_mem_iff ls R s).mp hs with ⟨r, _, hlt, rfl⟩
            have : r ∈ touchedIdx ls (E γ₀) := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hlt, he⟩
            rw [hT0] at this; exact Finset.notMem_empty r this
          simp_rw [show ∀ U : Config4D N L, orientedListProd U (sublistOfFinset ls R) i j * (∏ γ ∈ Γ', (F γ U : ℂ)) =
              (F γ₀ U : ℂ) * (orientedListProd U (sublistOfFinset ls R) i j * ∏ γ ∈ Γ'.erase γ₀, (F γ U : ℂ)) from fun U => by
            rw [← Finset.mul_prod_erase Γ' _ hγ₀]; ring]
          rw [integral_mul_of_disjoint_linkDeps_prod (E γ₀) (fun U V hUV => congrArg _ (hDep γ₀ (hΓ' hγ₀) U V hUV))
            (fun U V hUV => congrArg₂ (· * ·) (congrFun (congrFun (orientedListProd_eq_of_eq_on fun s hs => hUV s.1 (hDisjR s hs)) i) j)
              (Finset.prod_congr rfl fun γ hγ => congrArg _ (hDep γ (hΓ' (Finset.mem_of_mem_erase hγ)) U V fun e he =>
                hUV e (Finset.disjoint_right.mp (hDisj γ₀ (hΓ' hγ₀) γ (hΓ' (Finset.mem_of_mem_erase hγ)) (Finset.ne_of_mem_erase hγ).symm) he)))),
            ih (Γ'.erase γ₀).card (hk ▸ Finset.card_erase_lt_of_mem hγ₀) (Γ'.erase γ₀) rfl ((Finset.erase_subset γ₀ Γ').trans hΓ') R hR
              (fun γ hγ => hTR γ (Finset.mem_of_mem_erase hγ)) i j, ← Finset.mul_prod_erase Γ' act hγ₀]
          have hSub0 : sublistOfFinset ls ∅ = [] := by simp [sublistOfFinset]
          have hact0 : act γ₀ = ∫ U, (F γ₀ U : ℂ) ∂μ := by
            simp only [act, hT0, Finset.card_empty, pow_zero, inv_one, one_mul, hSub0, orientedListProd, Matrix.trace_one, Fintype.card_fin]
            simp_rw [show ((1 : ℂ) / (N : ℂ)) * (N : ℂ) = 1 by field_simp [hN0], one_mul]
          rw [hact0]; ring
        · push Not at hHasEmpty
          have hDisjT : ∀ γ₁ ∈ Γ', ∀ γ₂ ∈ Γ', γ₁ ≠ γ₂ → Disjoint (touchedIdx ls (E γ₁)) (touchedIdx ls (E γ₂)) :=
            fun γ₁ h₁ γ₂ h₂ hne => Finset.disjoint_left.mpr fun r hr1 hr2 => by
              rcases (Finset.mem_filter.mp hr1).2 with ⟨_, hE1⟩; rcases (Finset.mem_filter.mp hr2).2 with ⟨_, hE2⟩
              exact Finset.disjoint_left.mp (hDisj γ₁ (hΓ' h₁) γ₂ (hΓ' h₂) hne) hE1 hE2
          obtain ⟨γ₀, hγ₀, h₀, hInner⟩ := exists_innermost_block Γ' (Finset.nonempty_iff_ne_empty.mpr hEmpty)
            (fun γ => touchedIdx ls (E γ)) hHasEmpty hDisjT (fun γ₁ h₁ γ₂ h₂ hne => hNC γ₁ (hΓ' h₁) γ₂ (hΓ' h₂) hne)
          set a₀ := (touchedIdx ls (E γ₀)).min' h₀; set b₀ := (touchedIdx ls (E γ₀)).max' h₀
          have hab : a₀ ≤ b₀ := Finset.min'_le _ _ (Finset.max'_mem _ h₀)
          set R_L := R.filter (· < a₀); set R_ge := R.filter (a₀ ≤ ·); set R_M := R_ge.filter (· < b₀ + 1); set R_R := R_ge.filter (b₀ + 1 ≤ ·)
          have hR_M_sub : R_M ⊆ R := (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
          have hR_rem : R \ R_M = R_L ∪ R_R := by ext r; simp only [Finset.mem_sdiff, Finset.mem_union, R_L, R_M, R_R, R_ge, Finset.mem_filter]; by_cases hr : r ∈ R <;> simp [hr]; omega
          have hT0_in_M : touchedIdx ls (E γ₀) ⊆ R_M := fun r hr =>
            Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hTR γ₀ hγ₀ hr, Finset.min'_le _ r hr⟩, Nat.lt_succ_of_le (Finset.le_max' _ r hr)⟩
          have hSplitR : ∀ U : Config4D N L, orientedListProd U (sublistOfFinset ls R) =
              orientedListProd U (sublistOfFinset ls R_L) * orientedListProd U (sublistOfFinset ls R_M) * orientedListProd U (sublistOfFinset ls R_R) := fun U => by
            rw [sublistOfFinset_split_lt ls R a₀, show R.filter (· < a₀) = R_L from rfl, show R.filter (a₀ ≤ ·) = R_ge from rfl,
              sublistOfFinset_split_lt ls R_ge (b₀ + 1), orientedListProd_append, orientedListProd_append, Matrix.mul_assoc]
          have hSplitRem : sublistOfFinset ls (R \ R_M) = sublistOfFinset ls R_L ++ sublistOfFinset ls R_R := by
            rw [sublistOfFinset_split_lt ls (R \ R_M) a₀]; congr 1
            · congr 1; ext r; simp only [hR_rem, Finset.mem_filter, Finset.mem_union, R_L, R_R, R_ge]; by_cases hr : r ∈ R <;> simp [hr]; omega
            · congr 1; ext r; simp only [hR_rem, Finset.mem_filter, Finset.mem_union, R_L, R_R, R_ge]; by_cases hr : r ∈ R <;> simp [hr]; omega
          set S₀ : Finset (Link4D L) := E γ₀ ∪ (sublistOfFinset ls R_M).toFinset.image Prod.fst
          have hDepRest : ∀ U V : Config4D N L, (∀ e ∉ S₀, U e = V e) →
              ∀ a b : Fin N, orientedListProd U (sublistOfFinset ls R_L) i a * orientedListProd U (sublistOfFinset ls R_R) b j * (∏ γ ∈ Γ'.erase γ₀, (F γ U : ℂ)) =
                orientedListProd V (sublistOfFinset ls R_L) i a * orientedListProd V (sublistOfFinset ls R_R) b j * (∏ γ ∈ Γ'.erase γ₀, (F γ V : ℂ)) := fun U V hUV a b => by
            have hNotS0 : ∀ r ∈ R \ R_M, ∀ hlt : r < ls.length, (ls[r]'hlt).1 ∉ S₀ := fun r hr hlt hmem => by
              rcases Finset.mem_union.mp hmem with hE0 | hM
              · exact (Finset.mem_sdiff.mp hr).2 (hT0_in_M (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hlt, hE0⟩))
              · rcases Finset.mem_image.mp hM with ⟨s, hs, hEq⟩
                rcases (sublistOfFinset_mem_iff ls R_M s).mp (List.mem_toFinset.mp hs) with ⟨r', hr', hlt', rfl⟩
                have h1 : (ls.map Prod.fst)[r']'(by simpa using hlt') = (ls.map Prod.fst)[r]'(by simpa using hlt) := by simp [hEq]
                have hrr' : r' = r := congrArg Fin.val ((List.nodup_iff_injective_getElem.mp hnd) (a₁ := ⟨r', by simpa using hlt'⟩) (a₂ := ⟨r, by simpa using hlt⟩) h1)
                exact (Finset.mem_sdiff.mp hr).2 (hrr' ▸ hr')
            rw [orientedListProd_eq_of_eq_on (ls := sublistOfFinset ls R_L) fun s hs => by
                rcases (sublistOfFinset_mem_iff ls R_L s).mp hs with ⟨r, hr, hlt, rfl⟩; exact hUV _ (hNotS0 r (by rw [hR_rem]; exact Finset.mem_union_left _ hr) hlt),
              orientedListProd_eq_of_eq_on (ls := sublistOfFinset ls R_R) fun s hs => by
                rcases (sublistOfFinset_mem_iff ls R_R s).mp hs with ⟨r, hr, hlt, rfl⟩; exact hUV _ (hNotS0 r (by rw [hR_rem]; exact Finset.mem_union_right _ hr) hlt),
              Finset.prod_congr rfl fun γ hγ => congrArg _ (hDep γ (hΓ' (Finset.mem_of_mem_erase hγ)) U V fun e he => hUV e fun hmem => by
                rcases Finset.mem_union.mp hmem with hE0 | hM
                · exact Finset.disjoint_left.mp (hDisj γ₀ (hΓ' hγ₀) γ (hΓ' (Finset.mem_of_mem_erase hγ)) (Finset.ne_of_mem_erase hγ).symm) hE0 he
                · rcases Finset.mem_image.mp hM with ⟨s, hs, rfl⟩
                  rcases (sublistOfFinset_mem_iff ls R_M s).mp (List.mem_toFinset.mp hs) with ⟨r, hrM, hlt, rfl⟩
                  have hOut := hInner γ (Finset.mem_of_mem_erase hγ) (Finset.ne_of_mem_erase hγ) r (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hlt, he⟩)
                  simp only [R_M, R_ge, Finset.mem_filter] at hrM; omega)]
          have hM_eval : ∀ a b : Fin N, ∫ U, orientedListProd U (sublistOfFinset ls R_M) a b * (F γ₀ U : ℂ) ∂μ =
              (lamC ^ R_M.card * act γ₀) * (1 : Matrix (Fin N) (Fin N) ℂ) a b := fun a b => by
            rw [integral_sublist_strip_untouched hN κ ls hnd (E γ₀) (hCont γ₀ (hΓ' hγ₀)) (hDep γ₀ (hΓ' hγ₀)) R_M (hR_M_sub.trans hR) a b,
              Finset.inter_eq_right.mpr hT0_in_M,
              integral_orientedListProd_mul_eq_scalar hN κ _ (hCont γ₀ (hΓ' hγ₀)) (hConj γ₀ (hΓ' hγ₀)) a b]
            have hPow : lamC ^ (R_M \ touchedIdx ls (E γ₀)).card * lamC ^ (touchedIdx ls (E γ₀)).card = lamC ^ R_M.card := by
              rw [← pow_add, Finset.card_sdiff_add_card_eq_card hT0_in_M]
            have hInt : ((1 : ℂ) / (N : ℂ)) * ∫ U, (orientedListProd U (sublistOfFinset ls (touchedIdx ls (E γ₀)))).trace * (F γ₀ U : ℂ) ∂μ =
                ∫ U, ((1 : ℂ) / (N : ℂ)) * (orientedListProd U (sublistOfFinset ls (touchedIdx ls (E γ₀)))).trace * (F γ₀ U : ℂ) ∂μ := by
              rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun U => by ring)
            rw [hInt]; simp only [act]; rw [← mul_assoc]; congr 1
            rw [← hPow, mul_assoc]; congr 1
            rw [mul_inv_cancel_left₀ (pow_ne_zero _ hlamC)]
          have hExpand : ∀ U : Config4D N L, orientedListProd U (sublistOfFinset ls R) i j * (∏ γ ∈ Γ', (F γ U : ℂ)) =
              ∑ a : Fin N, ∑ b : Fin N, (orientedListProd U (sublistOfFinset ls R_M) a b * (F γ₀ U : ℂ)) *
                (orientedListProd U (sublistOfFinset ls R_L) i a * orientedListProd U (sublistOfFinset ls R_R) b j * (∏ γ ∈ Γ'.erase γ₀, (F γ U : ℂ))) := fun U => by
            rw [hSplitR U, ← Finset.mul_prod_erase Γ' _ hγ₀, Matrix.mul_apply]
            have h1 : (∑ x : Fin N, (orientedListProd U (sublistOfFinset ls R_L) * orientedListProd U (sublistOfFinset ls R_M)) i x * orientedListProd U (sublistOfFinset ls R_R) x j) * ((F γ₀ U : ℂ) * ∏ γ ∈ Γ'.erase γ₀, (F γ U : ℂ)) =
                ∑ b : Fin N, ∑ a : Fin N, (orientedListProd U (sublistOfFinset ls R_M) a b * (F γ₀ U : ℂ)) * (orientedListProd U (sublistOfFinset ls R_L) i a * orientedListProd U (sublistOfFinset ls R_R) b j * (∏ γ ∈ Γ'.erase γ₀, (F γ U : ℂ))) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun b _ => ?_; rw [Matrix.mul_apply, Finset.sum_mul, Finset.sum_mul]
              exact Finset.sum_congr rfl fun a _ => by ring
            rw [h1, Finset.sum_comm]
          have hIntTerm : ∀ a b : Fin N, Integrable (fun U => (orientedListProd U (sublistOfFinset ls R_M) a b * (F γ₀ U : ℂ)) *
              (orientedListProd U (sublistOfFinset ls R_L) i a * orientedListProd U (sublistOfFinset ls R_R) b j * (∏ γ ∈ Γ'.erase γ₀, (F γ U : ℂ)))) μ := fun a b =>
            (((continuous_orientedListProd N _ a b).mul (Complex.continuous_ofReal.comp (hCont γ₀ (hΓ' hγ₀)))).mul
              (((continuous_orientedListProd N _ i a).mul (continuous_orientedListProd N _ b j)).mul
                (continuous_finsetProd _ fun γ hγ => Complex.continuous_ofReal.comp (hCont γ (hΓ' (Finset.mem_of_mem_erase hγ)))))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
          simp_rw [hExpand]
          rw [integral_finsetSum Finset.univ (f := fun a U => ∑ b : Fin N, (orientedListProd U (sublistOfFinset ls R_M) a b * (F γ₀ U : ℂ)) *
              (orientedListProd U (sublistOfFinset ls R_L) i a * orientedListProd U (sublistOfFinset ls R_R) b j * (∏ γ ∈ Γ'.erase γ₀, (F γ U : ℂ))))
            fun a _ => integrable_finsetSum _ fun b _ => hIntTerm a b]
          have hIn : ∀ a : Fin N, ∫ U, (∑ b : Fin N, (orientedListProd U (sublistOfFinset ls R_M) a b * (F γ₀ U : ℂ)) *
                (orientedListProd U (sublistOfFinset ls R_L) i a * orientedListProd U (sublistOfFinset ls R_R) b j * (∏ γ ∈ Γ'.erase γ₀, (F γ U : ℂ)))) ∂μ =
              (lamC ^ R_M.card * act γ₀) * ∫ U, orientedListProd U (sublistOfFinset ls R_L) i a * orientedListProd U (sublistOfFinset ls R_R) a j * (∏ γ ∈ Γ'.erase γ₀, (F γ U : ℂ)) ∂μ := fun a => by
            rw [integral_finsetSum Finset.univ (f := fun b U => (orientedListProd U (sublistOfFinset ls R_M) a b * (F γ₀ U : ℂ)) *
                (orientedListProd U (sublistOfFinset ls R_L) i a * orientedListProd U (sublistOfFinset ls R_R) b j * (∏ γ ∈ Γ'.erase γ₀, (F γ U : ℂ)))) fun b _ => hIntTerm a b]
            have hFac : ∀ b : Fin N, ∫ U, (orientedListProd U (sublistOfFinset ls R_M) a b * (F γ₀ U : ℂ)) *
                  (orientedListProd U (sublistOfFinset ls R_L) i a * orientedListProd U (sublistOfFinset ls R_R) b j * (∏ γ ∈ Γ'.erase γ₀, (F γ U : ℂ))) ∂μ =
                ((lamC ^ R_M.card * act γ₀) * (1 : Matrix (Fin N) (Fin N) ℂ) a b) *
                  ∫ U, orientedListProd U (sublistOfFinset ls R_L) i a * orientedListProd U (sublistOfFinset ls R_R) b j * (∏ γ ∈ Γ'.erase γ₀, (F γ U : ℂ)) ∂μ := fun b => by
              rw [integral_mul_of_disjoint_linkDeps_prod S₀
                (fun U V hUV => congrArg₂ (· * ·) (congrFun (congrFun (orientedListProd_eq_of_eq_on fun s hs => hUV s.1 (Finset.mem_union_right _ (Finset.mem_image.mpr ⟨s, List.mem_toFinset.mpr hs, rfl⟩))) a) b)
                  (congrArg _ (hDep γ₀ (hΓ' hγ₀) U V fun e he => hUV e (Finset.mem_union_left _ he))))
                (fun U V hUV => hDepRest U V hUV a b), hM_eval a b]
            simp_rw [hFac]; rw [Finset.sum_eq_single a (fun b _ hba => by simp [Ne.symm hba]) (fun hm => absurd (Finset.mem_univ _) hm)]
            simp [Matrix.one_apply_eq]
          simp_rw [hIn, ← Finset.mul_sum]
          rw [← integral_finsetSum Finset.univ (f := fun a U => orientedListProd U (sublistOfFinset ls R_L) i a * orientedListProd U (sublistOfFinset ls R_R) a j * (∏ γ ∈ Γ'.erase γ₀, (F γ U : ℂ))) fun a _ =>
            (((continuous_orientedListProd N _ i a).mul (continuous_orientedListProd N _ a j)).mul
              (continuous_finsetProd _ fun γ hγ => Complex.continuous_ofReal.comp (hCont γ (hΓ' (Finset.mem_of_mem_erase hγ))))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
          have hMerge : (∫ U, (∑ a : Fin N, orientedListProd U (sublistOfFinset ls R_L) i a * orientedListProd U (sublistOfFinset ls R_R) a j * (∏ γ ∈ Γ'.erase γ₀, (F γ U : ℂ))) ∂μ) =
              ∫ U, orientedListProd U (sublistOfFinset ls (R \ R_M)) i j * (∏ γ ∈ Γ'.erase γ₀, (F γ U : ℂ)) ∂μ :=
            integral_congr_ae (Filter.Eventually.of_forall fun U => by dsimp only; rw [hSplitRem, orientedListProd_append, Matrix.mul_apply, Finset.sum_mul])
          rw [hMerge, ih (Γ'.erase γ₀).card (hk ▸ Finset.card_erase_lt_of_mem hγ₀) (Γ'.erase γ₀) rfl ((Finset.erase_subset γ₀ Γ').trans hΓ') (R \ R_M)
            (Finset.sdiff_subset.trans hR) (fun γ hγ r hr => Finset.mem_sdiff.mpr ⟨hTR γ (Finset.mem_of_mem_erase hγ) hr, fun hrM => by
              have hOut := hInner γ (Finset.mem_of_mem_erase hγ) (Finset.ne_of_mem_erase hγ) r hr
              simp only [R_M, R_ge, Finset.mem_filter] at hrM; omega⟩) i j, ← Finset.mul_prod_erase Γ' act hγ₀]
          have hCard : (R \ R_M).card + R_M.card = R.card := Finset.card_sdiff_add_card_eq_card hR_M_sub
          rw [← hCard, pow_add]; ring
  have hTr : ∀ U : Config4D N L, ((1 : ℂ) / (N : ℂ)) * (orientedListProd U ls).trace * (∏ γ ∈ Γ, (F γ U : ℂ)) =
      ((1 : ℂ) / (N : ℂ)) * ∑ i : Fin N, orientedListProd U (sublistOfFinset ls (Finset.range ls.length)) i i * (∏ γ ∈ Γ, (F γ U : ℂ)) := fun U => by
    simp only [sublistOfFinset_range, Matrix.trace, Matrix.diag_apply, Finset.sum_mul, mul_assoc]
  simp_rw [hTr]
  rw [integral_const_mul, integral_finsetSum Finset.univ (f := fun i U => orientedListProd U (sublistOfFinset ls (Finset.range ls.length)) i i * (∏ γ ∈ Γ, (F γ U : ℂ))) fun i _ =>
    ((continuous_orientedListProd N _ i i).mul (continuous_finsetProd _ fun γ hγ => Complex.continuous_ofReal.comp (hCont γ hγ))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  simp_rw [hMat Γ.card Γ rfl Finset.Subset.rfl (Finset.range ls.length) Finset.Subset.rfl (fun γ _ => Finset.filter_subset _ _),
    Finset.card_range, Matrix.one_apply_eq, mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← mul_assoc, show ((1 : ℂ) / (N : ℂ)) * (N : ℂ) = 1 by field_simp [hN0], one_mul]

end LoopFactorization
end NonCrossingMatrixFactor
end
end EverythingIsALie.LatticeGauge.FradkinShenkerSUN
