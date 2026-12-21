/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.SpKConjugacy
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# All-Rank Compact `Sp(k)` Jacobi–Trudi Class Characters and Stone–Weierstrass Density

Completes the all-rank (`k ≥ 1`) conjugacy and class-function density infrastructure on
`CompactSp k` on top of `CompactSpKConjugacy`:
1. Stone–Weierstrass uniform approximation of continuous class functions by polynomials in the
   `k` real-valued elementary symmetric class functions `spKElemSymm k r`.
2. All-rank Jacobi–Trudi class characters `spKClassChar k lam` (Fulton–Harris 24.22) and the
   all-rank Weyl numerator identity `spKWeylDenom_mul_spKClassChar`.
3. Chebyshev–Vandermonde non-vanishing of `spWeylDenom k`, universal `spAlt` straightening,
   full-group `spKElemSymm` Pieri expansion, Stone–Weierstrass uniform approximation by dominant
   class characters `spK_class_function_uniform_approx_by_chars`, concrete sanity checks, and
   `compact_spK_conjugacy_and_density_master`.
-/

namespace EverythingIsALie.CompactLie
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.Lie
open scoped Matrix BigOperators ENNReal Topology
open MeasureTheory TopologicalSpace
noncomputable section

/-! ### 1. Stone–Weierstrass Uniform Approximation by Elementary Symmetric Polynomials -/

private def spKElemMap (k : ℕ) (U : CompactSp k) : Fin k → ℂ := fun r => spKElemSymm k r U
private abbrev spKElemRange (k : ℕ) : Set (Fin k → ℂ) := Set.range (spKElemMap k)
private instance compactSpace_spKElemRange (k : ℕ) : CompactSpace (spKElemRange k) := isCompact_iff_compactSpace.mp (isCompact_range (continuous_pi (continuous_spKElemSymm k)))
private def spElemCoord (k : ℕ) (r : Fin k) : C(spKElemRange k, ℂ) := ⟨fun z => z.1 r, (continuous_apply r).comp continuous_subtype_val⟩
private def spElemMonomial (k : ℕ) (α : Fin k → ℕ) : C(spKElemRange k, ℂ) := ∏ r : Fin k, spElemCoord k r ^ α r
private abbrev spElemPolySubmodule (k : ℕ) : Submodule ℂ C(spKElemRange k, ℂ) := Submodule.span ℂ (Set.range (spElemMonomial k))
private def spElemPolyStarSubalgebra (k : ℕ) : StarSubalgebra ℂ C(spKElemRange k, ℂ) where
  carrier := spElemPolySubmodule k; add_mem' := Submodule.add_mem _; zero_mem' := Submodule.zero_mem _
  mul_mem' {x y} hx hy := by
    refine Submodule.span_induction (p := fun x _ => x * y ∈ spElemPolySubmodule k) ?_ (by simp) (fun _ _ _ _ hu hv => by rw [add_mul]; exact Submodule.add_mem _ hu hv) (fun c _ _ hu => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu) hx
    rintro _ ⟨α, rfl⟩; refine Submodule.span_induction (p := fun y _ => spElemMonomial k α * y ∈ spElemPolySubmodule k) ?_ (by simp) (fun _ _ _ _ hu hv => by rw [mul_add]; exact Submodule.add_mem _ hu hv) (fun c _ _ hu => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu) hy
    rintro _ ⟨β, rfl⟩; rw [show spElemMonomial k α * spElemMonomial k β = spElemMonomial k (α + β) by ext z; simp only [spElemMonomial, ContinuousMap.mul_apply, ContinuousMap.coe_prod, Finset.prod_apply, ContinuousMap.pow_apply, Pi.add_apply, pow_add, Finset.prod_mul_distrib]]
    exact Submodule.subset_span ⟨α + β, rfl⟩
  one_mem' := by rw [show (1 : C(spKElemRange k, ℂ)) = spElemMonomial k 0 by ext z; simp [spElemMonomial]]; exact Submodule.subset_span ⟨0, rfl⟩
  algebraMap_mem' c := by rw [show (algebraMap ℂ C(spKElemRange k, ℂ)) c = c • spElemMonomial k 0 by ext z; simp [spElemMonomial]]; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩)
  star_mem' {x} hx := by
    refine Submodule.span_induction (p := fun x _ => star x ∈ spElemPolySubmodule k) ?_ (by simp) (fun _ _ _ _ hu hv => by rw [star_add]; exact Submodule.add_mem _ hu hv) (fun c _ _ hu => by rw [star_smul]; exact Submodule.smul_mem _ (star c) hu) hx
    rintro _ ⟨α, rfl⟩; rw [show star (spElemMonomial k α) = spElemMonomial k α by ext ⟨z, U, rfl⟩; simp only [spElemMonomial, spElemCoord, spKElemMap, ContinuousMap.star_apply, ContinuousMap.coe_prod, Finset.prod_apply, ContinuousMap.pow_apply, ContinuousMap.coe_mk, star_prod, star_pow, spKElemSymm_star]]
    exact Submodule.subset_span ⟨α, rfl⟩

/-- **Stone–Weierstrass Uniform Approximation by Elementary Symmetric Polynomials on `CompactSp k`.** -/
theorem spK_class_function_uniform_approx_by_elemSymm (k : ℕ) (f : CompactSp k → ℂ) (hcont : Continuous f)
    (hclass : ∀ g h, f (h * g * h⁻¹) = f g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (Fin k → ℕ)) (c : (Fin k → ℕ) → ℂ), ∀ U : CompactSp k, ‖f U - ∑ α ∈ S, c α * ∏ r : Fin k, (spKElemSymm k r U) ^ (α r)‖ < ε := by
  let π : CompactSp k → spKElemRange k := fun U => ⟨spKElemMap k U, ⟨U, rfl⟩⟩
  have hπ_cont : Continuous π := (continuous_pi (continuous_spKElemSymm k)).subtype_mk _
  have hπ_quot : Topology.IsQuotientMap π := hπ_cont.isClosedMap.isQuotientMap hπ_cont fun z => ⟨z.2.choose, Subtype.ext z.2.choose_spec⟩
  let fbar : spKElemRange k → ℂ := fun z => f z.2.choose
  have hfbar_comp : ∀ U : CompactSp k, fbar (π U) = f U := fun U => by
    obtain ⟨V, hV⟩ := (spK_conj_iff_charpoly_eq k U (π U).2.choose).mpr ((spKElemSymm_eq_iff_charpoly_eq k U (π U).2.choose).mp fun r => (congrFun (π U).2.choose_spec r).symm)
    change f (π U).2.choose = f U; rw [← hV, hclass]
  let F : C(spKElemRange k, ℂ) := ⟨fbar, hπ_quot.continuous_iff.mpr (by simpa [Function.comp_def, hfbar_comp] using hcont)⟩
  have hsep : (spElemPolyStarSubalgebra k).SeparatesPoints := fun x y hxy => by
    obtain ⟨r, hr⟩ := Function.ne_iff.mp (fun h => hxy (Subtype.ext h)); refine ⟨spElemCoord k r, ⟨spElemCoord k r, ?_, rfl⟩, hr⟩; show spElemCoord k r ∈ spElemPolySubmodule k
    rw [show spElemCoord k r = spElemMonomial k (Pi.single r 1) by ext z; simp only [spElemMonomial, ContinuousMap.coe_prod, Finset.prod_apply, ContinuousMap.pow_apply]; rw [Finset.prod_eq_single r (fun j _ hjr => by simp [Pi.single_eq_of_ne hjr]) (fun h => (h (Finset.mem_univ _)).elim)]; simp]
    exact Submodule.subset_span ⟨Pi.single r 1, rfl⟩
  obtain ⟨g, hg_mem, hg_dist⟩ := Metric.mem_closure_iff.mp (show F ∈ (spElemPolyStarSubalgebra k).topologicalClosure from
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints (spElemPolyStarSubalgebra k) hsep).symm ▸ trivial) ε hε
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (show g ∈ spElemPolySubmodule k from hg_mem); refine ⟨c.support, fun α => c α, fun U => ?_⟩
  rw [show (∑ α ∈ c.support, c α * ∏ r : Fin k, (spKElemSymm k r U) ^ (α r)) = g (π U) by
      simpa [Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, spElemMonomial, spElemCoord, spKElemMap, π] using congrArg (fun φ : C(spKElemRange k, ℂ) => φ (π U)) hc, ← hfbar_comp U]
  exact lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm (F - g) (π U)) (by rwa [← dist_eq_norm])

/-! ### 2. All-Rank Jacobi–Trudi Class Characters and Weyl Numerator Identity -/

/-- Complete homogeneous symmetric eigenvalue functions `h_r(U)` on `CompactSp k`. -/
def spKCompleteHomog (k : ℕ) (U : CompactSp k) : ℕ → ℂ
  | 0 => 1
  | r + 1 => ∑ j : Fin (r + 1), (-1 : ℂ) ^ j.1 * spKElemSymmNat k U (j.1 + 1) * spKCompleteHomog k U (r - j.1)
private def spKCompleteHomogInt (k : ℕ) (U : CompactSp k) (m : ℤ) : ℂ := if 0 ≤ m then spKCompleteHomog k U m.toNat else 0
private lemma spKCompleteHomog_conj (k : ℕ) (V U : CompactSp k) : ∀ r : ℕ, spKCompleteHomog k (V * U * V⁻¹) r = spKCompleteHomog k U r
  | 0 => by simp [spKCompleteHomog]
  | r + 1 => by simp only [spKCompleteHomog, spKElemSymmNat_conj]; exact Finset.sum_congr rfl fun (j : Fin (r + 1)) _ => by rw [spKCompleteHomog_conj k V U (r - j.1)]
private lemma continuous_spKCompleteHomog (k : ℕ) : ∀ r : ℕ, Continuous (fun U : CompactSp k => spKCompleteHomog k U r)
  | 0 => by simp [spKCompleteHomog]; exact continuous_const
  | r + 1 => by simp only [spKCompleteHomog]; exact continuous_finsetSum _ fun (j : Fin (r + 1)) _ => (continuous_const.mul (continuous_spKElemSymmNat k (j.1 + 1))).mul (continuous_spKCompleteHomog k (r - j.1))
private lemma spKCompleteHomog_recurrence (k : ℕ) (U : CompactSp k) (r : ℕ) :
    ∑ m ∈ Finset.range (2 * k + 1), (-1 : ℂ) ^ m * spKElemSymmNat k U m * spKCompleteHomogInt k U ((r + 1 : ℤ) - (m : ℤ)) = 0 := by
  let term : ℕ → ℂ := fun m => (-1 : ℂ) ^ m * spKElemSymmNat k U m * spKCompleteHomogInt k U ((r + 1 : ℤ) - (m : ℤ)); let M : ℕ := max (2 * k) (r + 1)
  have hsum_eq : ∑ m ∈ Finset.range (2 * k + 1), term m = ∑ m ∈ Finset.range (r + 2), term m :=
    (Finset.sum_subset (Finset.range_mono (by omega : 2 * k + 1 ≤ M + 1)) fun m _ hnot => by have : 2 * k < m := (by simp only [Finset.mem_range, not_lt] at hnot; omega); simp [term, spKElemSymmNat, show ¬ m ≤ 2 * k by omega]).trans
    (Finset.sum_subset (Finset.range_mono (by omega : r + 2 ≤ M + 1)) fun m _ hnot => by have : r + 1 < m := (by simp only [Finset.mem_range, not_lt] at hnot; omega); unfold term spKCompleteHomogInt; rw [if_neg (by omega), mul_zero]).symm
  change ∑ m ∈ Finset.range (2 * k + 1), term m = 0; rw [hsum_eq, Finset.sum_range_succ']
  have he0 : spKElemSymmNat k U 0 = 1 := by simp only [spKElemSymmNat, Nat.zero_le, ↓reduceIte, pow_zero, one_mul, Nat.sub_zero]; have hm := (Matrix.charpoly_monic U.1.1).leadingCoeff; rwa [Polynomial.leadingCoeff, show U.1.1.charpoly.natDegree = 2 * k by simp [Matrix.charpoly_natDegree_eq_dim, Fintype.card_sum, two_mul]] at hm
  rw [show term 0 = spKCompleteHomog k U (r + 1) by unfold term spKCompleteHomogInt; rw [if_pos (by omega), he0]; simp, ← Fin.sum_univ_eq_sum_range,
    show (∑ j : Fin (r + 1), term (j.1 + 1)) = -spKCompleteHomog k U (r + 1) by rw [spKCompleteHomog, ← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun j _ => by unfold term spKCompleteHomogInt; rw [if_pos (by omega), show ((r + 1 : ℤ) - ((j.1 + 1 : ℕ) : ℤ)).toNat = r - j.1 by omega, pow_succ]; ring, neg_add_cancel]

/-- **All-Rank Jacobi–Trudi Class Character** on `CompactSp k` (Fulton–Harris 24.22):
`det_{0 ≤ i, j < k} (if j = 0 then h_{lam_i - i}(U) else h_{lam_i - i + j}(U) + h_{lam_i - i - j}(U))`. -/
def spKClassChar (k : ℕ) (lam : Fin k → ℕ) (U : CompactSp k) : ℂ :=
  (Matrix.of fun i j : Fin k =>
    if j.1 = 0 then spKCompleteHomogInt k U ((lam i : ℤ) - (i.1 : ℤ))
    else spKCompleteHomogInt k U ((lam i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)) +
      spKCompleteHomogInt k U ((lam i : ℤ) - (i.1 : ℤ) - (j.1 : ℤ))).det

theorem spKClassChar_conj (k : ℕ) (lam : Fin k → ℕ) (V U : CompactSp k) : spKClassChar k lam (V * U * V⁻¹) = spKClassChar k lam U := by
  unfold spKClassChar; congr 1; ext i j; simp only [Matrix.of_apply, spKCompleteHomogInt, spKCompleteHomog_conj]
theorem continuous_spKClassChar (k : ℕ) (lam : Fin k → ℕ) : Continuous (spKClassChar k lam) := by
  have hcInt (m : ℤ) : Continuous (fun U : CompactSp k => spKCompleteHomogInt k U m) :=
    if hm : 0 ≤ m then by simp only [spKCompleteHomogInt, hm, ↓reduceIte]; exact continuous_spKCompleteHomog k m.toNat
    else by simp only [spKCompleteHomogInt, hm, ↓reduceIte]; exact continuous_const
  unfold spKClassChar; simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact continuous_finsetSum _ fun σ _ => continuous_const.mul <| continuous_finsetProd _ fun j _ =>
    if hj : j.1 = 0 then by simp only [Matrix.of_apply, hj, ↓reduceIte]; exact hcInt _
    else by simp only [Matrix.of_apply, hj, ↓reduceIte]; exact (hcInt _).add (hcInt _)
theorem spKClassChar_zero (k : ℕ) (U : CompactSp k) : spKClassChar k 0 U = 1 := by
  unfold spKClassChar; simp only [Pi.zero_apply, Nat.cast_zero]
  have hut : (Matrix.of fun i j : Fin k => if j.1 = 0 then spKCompleteHomogInt k U ((0 : ℤ) - (i.1 : ℤ)) else spKCompleteHomogInt k U ((0 : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)) + spKCompleteHomogInt k U ((0 : ℤ) - (i.1 : ℤ) - (j.1 : ℤ))).BlockTriangular id := fun i j hij => by
    have hji : j.1 < i.1 := hij; change (if j.1 = 0 then _ else _) = 0
    by_cases hj : j.1 = 0; { simp only [hj, ↓reduceIte, spKCompleteHomogInt]; rw [if_neg (by omega)] }; { simp only [hj, ↓reduceIte, spKCompleteHomogInt]; rw [if_neg (by omega), if_neg (by omega), add_zero] }
  rw [Matrix.det_of_isUpperTriangular hut]; exact Finset.prod_eq_one fun i _ => by
    change (if i.1 = 0 then _ else _) = 1; by_cases hi : i.1 = 0; { simp [hi, spKCompleteHomogInt, spKCompleteHomog] }
    · simp only [hi, ↓reduceIte, spKCompleteHomogInt, show (0 : ℤ) - (i.1 : ℤ) + (i.1 : ℤ) = 0 by ring, le_refl, Int.toNat_zero, spKCompleteHomog, if_neg (by omega : ¬ (0 : ℤ) ≤ (0 : ℤ) - (i.1 : ℤ) - (i.1 : ℤ)), add_zero]

/-- **All-Rank Weyl Numerator Identity for `spKClassChar`:**
`spWeylDenom k θ * spKClassChar k lam (spKTorus k θ) = spWeylAlt k (fun i => lam i + (k - i.1)) θ`. -/
theorem spKWeylDenom_mul_spKClassChar (k : ℕ) (lam : Fin k → ℕ) (θ : Fin k → ℝ) :
    spWeylDenom k θ * spKClassChar k lam (spKTorus k θ) = spWeylAlt k (fun i => lam i + (k - i.1)) θ := by
  by_cases hk : k = 0
  · subst hk; simp [spWeylDenom, spWeylAlt, spAlt, spKClassChar, signedPermSign]
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
  let U := spKTorus k θ
  let Tr (r : Fin k) : Finset (SpIdx k) := (Finset.univ.erase r).image Sum.inl ∪ (Finset.univ.erase r).image Sum.inr
  let e' (r : Fin k) (p : ℕ) : ℂ := spFinsetElemSymm (Tr r) (spTorusDiag k θ) p
  have hTr_card (r : Fin k) : (Tr r).card = 2 * (k - 1) := by
    have hd : Disjoint ((Finset.univ.erase r).image Sum.inl : Finset (SpIdx k)) ((Finset.univ.erase r).image Sum.inr) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => by obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin, two_mul]
  have he'_rel (r : Fin k) (p : ℕ) : spKElemSymmNat k U (p + 2) = e' r (p + 2) + (eSp 1 (θ r) + eSp (-1) (θ r)) * e' r (p + 1) + e' r p := by
    have hinl : Sum.inl r ∉ Tr r := by simp [Tr]
    have hinr : Sum.inr r ∉ insert (Sum.inl r) (Tr r) := by simp [Tr]
    have huniv : insert (Sum.inr r) (insert (Sum.inl r) (Tr r)) = Finset.univ := by ext a; rcases a with i | i <;> by_cases h : i = r <;> simp [Tr, h]
    rw [spKElemSymmNat_torus, ← huniv, spFinsetElemSymm_insert hinr, spFinsetElemSymm_insert hinl, spFinsetElemSymm_insert hinl]
    have hprod : eSp (-1) (θ r) * eSp 1 (θ r) = 1 := by rw [eSp_mul]; simp [eSp]
    change e' r (p + 2) + eSp 1 (θ r) * e' r (p + 1) + eSp (-1) (θ r) * (e' r (p + 1) + eSp 1 (θ r) * e' r p) = _
    linear_combination e' r p * hprod
  have he'_rel1 (r : Fin k) : spKElemSymmNat k U 1 = e' r 1 + (eSp 1 (θ r) + eSp (-1) (θ r)) := by
    have hinl : Sum.inl r ∉ Tr r := by simp [Tr]
    have hinr : Sum.inr r ∉ insert (Sum.inl r) (Tr r) := by simp [Tr]
    have huniv : insert (Sum.inr r) (insert (Sum.inl r) (Tr r)) = Finset.univ := by ext a; rcases a with i | i <;> by_cases h : i = r <;> simp [Tr, h]
    rw [spKElemSymmNat_torus, ← huniv, spFinsetElemSymm_insert hinr, spFinsetElemSymm_insert hinl]
    change e' r 1 + eSp 1 (θ r) * e' r 0 + eSp (-1) (θ r) * spFinsetElemSymm (insert (Sum.inl r) (Tr r)) (spTorusDiag k θ) 0 = _
    rw [show e' r 0 = 1 by simp [e', spFinsetElemSymm], show spFinsetElemSymm (insert (Sum.inl r) (Tr r)) (spTorusDiag k θ) 0 = 1 by simp [spFinsetElemSymm]]; ring
  have hA_val (r : Fin k) : ∀ n : ℕ, (eSp 1 (θ r) - eSp (-1) (θ r)) *
      (∑ p ∈ Finset.range (2 * k - 1), (-1 : ℂ) ^ p * e' r p * spKCompleteHomogInt k U ((n : ℤ) - 1 - (p : ℤ))) = eSp n (θ r) - eSp (-(n : ℤ)) (θ r) := by
    let A (n : ℕ) : ℂ := ∑ p ∈ Finset.range (2 * k - 1), (-1 : ℂ) ^ p * e' r p * spKCompleteHomogInt k U ((n : ℤ) - 1 - (p : ℤ))
    have hA0 : A 0 = 0 := Finset.sum_eq_zero fun p _ => by unfold spKCompleteHomogInt; rw [if_neg (by omega), mul_zero]
    have hA1 : A 1 = 1 := by
      rw [show A 1 = ∑ p ∈ Finset.range (2 * k - 1), if p = 0 then (1 : ℂ) else 0 from Finset.sum_congr rfl fun p _ => by
        by_cases hp : p = 0; · subst hp; simp [e', spFinsetElemSymm, spKCompleteHomogInt, spKCompleteHomog]
        · unfold spKCompleteHomogInt; rw [if_neg (by omega), mul_zero, if_neg hp]]
      simp [show 0 < 2 * k - 1 by omega]
    have hA_rec (n : ℕ) : A (n + 2) - (eSp 1 (θ r) + eSp (-1) (θ r)) * A (n + 1) + A n = 0 := by
      have he'0 (p : ℕ) (hp : 2 * k - 2 < p) : e' r p = 0 := by
        simp [e', spFinsetElemSymm, Finset.powersetCard_eq_empty.mpr (show (Tr r).card < p by rw [hTr_card]; omega)]
      have h1 : A (n + 2) = ∑ p ∈ Finset.range (2 * k + 1), (-1 : ℂ) ^ p * e' r p * spKCompleteHomogInt k U ((n + 1 : ℤ) - (p : ℤ)) := by
        rw [show 2 * k + 1 = (2 * k - 1) + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ, he'0 _ (by omega), he'0 _ (by omega)]
        simp only [A, mul_zero, zero_mul, add_zero]; exact Finset.sum_congr rfl fun p _ => by congr 2; push_cast; ring
      have h2 : -(eSp 1 (θ r) + eSp (-1) (θ r)) * A (n + 1) = ∑ p ∈ Finset.range (2 * k + 1), if p = 0 then 0 else (-1 : ℂ) ^ p * ((eSp 1 (θ r) + eSp (-1) (θ r)) * e' r (p - 1)) * spKCompleteHomogInt k U ((n + 1 : ℤ) - (p : ℤ)) := by
        rw [Finset.sum_range_succ']; simp only [↓reduceIte, add_zero, Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        rw [show 2 * k = (2 * k - 1) + 1 by omega, Finset.sum_range_succ, he'0 (2 * k - 1) (by omega), mul_zero, mul_zero, zero_mul, add_zero, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by rw [show ((n + 1 : ℕ) : ℤ) - 1 - (p : ℤ) = (n + 1 : ℤ) - ((p + 1 : ℕ) : ℤ) by push_cast; ring, pow_succ]; ring
      have h3 : A n = ∑ p ∈ Finset.range (2 * k + 1), if p < 2 then 0 else (-1 : ℂ) ^ p * e' r (p - 2) * spKCompleteHomogInt k U ((n + 1 : ℤ) - (p : ℤ)) := by
        rw [show 2 * k + 1 = (2 * k - 1) + 1 + 1 by omega, Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [Nat.zero_lt_two, show (0 + 1 : ℕ) < 2 by omega, ↓reduceIte, add_zero, A]
        exact Finset.sum_congr rfl fun p _ => by
          rw [if_neg (by omega), show p + 1 + 1 - 2 = p by omega, show (n + 1 : ℤ) - ((p + 1 + 1 : ℕ) : ℤ) = (n : ℤ) - 1 - (p : ℤ) by push_cast; ring, pow_succ, pow_succ]; ring
      rw [show A (n + 2) - (eSp 1 (θ r) + eSp (-1) (θ r)) * A (n + 1) + A n = A (n + 2) + (-(eSp 1 (θ r) + eSp (-1) (θ r)) * A (n + 1)) + A n by ring, h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      convert spKCompleteHomog_recurrence k U n using 1; refine Finset.sum_congr rfl fun p _ => ?_
      cases p with
      | zero => have he0 : spKElemSymmNat k U 0 = 1 := by change spKElemSymmNat k (spKTorus k θ) 0 = 1; rw [spKElemSymmNat_torus]; simp [spFinsetElemSymm]
                have h0 : e' r 0 = 1 := by simp [e', spFinsetElemSymm]
                simp only [↓reduceIte, Nat.zero_lt_two, pow_zero, one_mul, add_zero, he0, h0]
      | succ p => cases p with
        | zero => have h0 : e' r 0 = 1 := by simp [e', spFinsetElemSymm]
                  simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, show (0 + 1 : ℕ) < 2 by omega, add_zero, Nat.sub_self, h0, mul_one]
                  rw [he'_rel1 r]; ring
        | succ p => simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, show ¬(p + 1 + 1 < 2) by omega, show p + 1 + 1 - 1 = p + 1 by omega, show p + 1 + 1 - 2 = p by omega]
                    rw [he'_rel r p]; ring
    intro n; induction n using Nat.strong_induction_on with | h n ih =>
    cases n with
    | zero => rw [show ∑ p ∈ Finset.range (2 * k - 1), _ = A 0 from rfl, hA0]; simp
    | succ n => cases n with
      | zero => rw [show ∑ p ∈ Finset.range (2 * k - 1), _ = A 1 from rfl, hA1]; simp
      | succ n =>
        have h1 := ih (n + 1) (by omega); have h0 := ih n (by omega)
        have hstep : (eSp 1 (θ r) + eSp (-1) (θ r)) * (eSp ((n + 1 : ℕ) : ℤ) (θ r) - eSp (-((n + 1 : ℕ) : ℤ)) (θ r)) - (eSp (n : ℤ) (θ r) - eSp (-(n : ℤ)) (θ r)) = eSp ((n + 2 : ℕ) : ℤ) (θ r) - eSp (-((n + 2 : ℕ) : ℤ)) (θ r) := by
          have ha := eSp_mul 1 ((n + 1 : ℕ) : ℤ) (θ r); have hb := eSp_mul 1 (-((n + 1 : ℕ) : ℤ)) (θ r)
          have hc := eSp_mul (-1) ((n + 1 : ℕ) : ℤ) (θ r); have hd := eSp_mul (-1) (-((n + 1 : ℕ) : ℤ)) (θ r)
          rw [show (1 : ℤ) + ((n + 1 : ℕ) : ℤ) = ((n + 2 : ℕ) : ℤ) by push_cast; ring] at ha
          rw [show (1 : ℤ) + -((n + 1 : ℕ) : ℤ) = -(n : ℤ) by push_cast; ring] at hb
          rw [show (-1 : ℤ) + ((n + 1 : ℕ) : ℤ) = (n : ℤ) by push_cast; ring] at hc
          rw [show (-1 : ℤ) + -((n + 1 : ℕ) : ℤ) = -((n + 2 : ℕ) : ℤ) by push_cast; ring] at hd
          linear_combination ha - hb + hc - hd
        change (eSp 1 (θ r) - eSp (-1) (θ r)) * A (n + 2) = _
        linear_combination (eSp 1 (θ r) - eSp (-1) (θ r)) * hA_rec n + (eSp 1 (θ r) + eSp (-1) (θ r)) * h1 - h0 + hstep
  let E : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun j r => (-1 : ℂ) ^ (k - 1 - j.1) * e' r (k - 1 - j.1) * (eSp 1 (θ r) - eSp (-1) (θ r))
  have hMmulE (μ : Fin k → ℕ) : ((Matrix.of fun i j : Fin k => if j.1 = 0 then spKCompleteHomogInt k U ((μ i : ℤ) - (i.1 : ℤ)) else spKCompleteHomogInt k U ((μ i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)) + spKCompleteHomogInt k U ((μ i : ℤ) - (i.1 : ℤ) - (j.1 : ℤ))) * E).det =
      spWeylAlt k (fun i => μ i + (k - i.1)) θ := by
    have hprod : (Matrix.of fun i j : Fin k => if j.1 = 0 then spKCompleteHomogInt k U ((μ i : ℤ) - (i.1 : ℤ)) else spKCompleteHomogInt k U ((μ i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)) + spKCompleteHomogInt k U ((μ i : ℤ) - (i.1 : ℤ) - (j.1 : ℤ))) * E =
        Matrix.of fun i r : Fin k => eSp ((μ i + (k - i.1) : ℕ) : ℤ) (θ r) - eSp (-((μ i + (k - i.1) : ℕ) : ℤ)) (θ r) := by
      ext i r; simp only [Matrix.mul_apply, Matrix.of_apply, E]; rw [← hA_val r (μ i + (k - i.1)), Finset.mul_sum]
      have hpal (j : Fin k) : (-1 : ℂ) ^ (k - 1 + j.1) * e' r (k - 1 + j.1) = (-1 : ℂ) ^ (k - 1 - j.1) * e' r (k - 1 - j.1) := by
        have h1 : (-1 : ℂ) ^ (k - 1 + j.1) = (-1 : ℂ) ^ (k - 1 - j.1) := by rw [show k - 1 + j.1 = (k - 1 - j.1) + 2 * j.1 by omega, pow_add, pow_mul]; norm_num
        have h2 : e' r (k - 1 + j.1) = e' r (k - 1 - j.1) := by
          have hp := (spFinsetElemSymm_symm_palin (Finset.univ.erase r) θ (k - 1 - j.1) (by rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]; omega)).1
          rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin, show 2 * (k - 1) - (k - 1 - j.1) = k - 1 + j.1 by omega] at hp; exact hp
        rw [h1, h2]
      let g (p : ℕ) : ℂ := (eSp 1 (θ r) - eSp (-1) (θ r)) * ((-1 : ℂ) ^ p * e' r p * spKCompleteHomogInt k U (((μ i + (k - i.1) : ℕ) : ℤ) - 1 - (p : ℤ)))
      change _ = ∑ p ∈ Finset.range (2 * k - 1), g p
      have hsplit : ∑ p ∈ Finset.range (2 * k - 1), g p = g (k - 1) + ∑ j ∈ (Finset.univ : Finset (Fin k)).erase ⟨0, hk1⟩, (g (k - 1 - j.1) + g (k - 1 + j.1)) := by
        rw [show 2 * k - 1 = k + (k - 1) by omega, Finset.sum_range_add,
          show ∑ x ∈ Finset.range k, g x = ∑ x ∈ Finset.range (k - 1), g x + g (k - 1) by rw [← Finset.sum_range_succ, Nat.sub_add_cancel hk1],
          add_comm _ (g (k - 1)), add_assoc]; congr 1
        rw [Finset.sum_add_distrib]; congr 1
        · refine Finset.sum_bij (fun p _ => ⟨k - 1 - p, by omega⟩) (fun p hp => Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff]; rw [Finset.mem_range] at hp; omega, Finset.mem_univ _⟩)
            (fun p₁ hp₁ p₂ hp₂ h => by rw [Finset.mem_range] at hp₁ hp₂; have := congrArg Fin.val h; dsimp at this; omega)
            (fun j hj => ⟨k - 1 - j.1, Finset.mem_range.mpr (by have : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h); omega), Fin.ext (by dsimp; omega)⟩)
            (fun p hp => by rw [Finset.mem_range] at hp; dsimp; rw [show k - 1 - (k - 1 - p) = p by omega])
        · refine Finset.sum_bij (fun p hp => ⟨p + 1, by rw [Finset.mem_range] at hp; omega⟩) (fun p _ => Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩)
            (fun _ _ _ _ h => by have := congrArg Fin.val h; dsimp at this; omega)
            (fun j hj => ⟨j.1 - 1, Finset.mem_range.mpr (by have : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h); omega), Fin.ext (by have : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h); dsimp; omega)⟩)
            (fun p _ => by dsimp; rw [show k + p = k - 1 + (p + 1) by omega])
      rw [hsplit, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hk1⟩ : Fin k))]; congr 1
      · simp only [↓reduceIte, Nat.sub_zero, g]; rw [show (((μ i + (k - i.1) : ℕ) : ℤ) - 1 - ((k - 1 : ℕ) : ℤ)) = (μ i : ℤ) - (i.1 : ℤ) by omega]; ring
      · refine Finset.sum_congr rfl fun j hj => ?_; have hj0 : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        simp only [hj0, ↓reduceIte, g, hpal j]
        rw [show (((μ i + (k - i.1) : ℕ) : ℤ) - 1 - ((k - 1 - j.1 : ℕ) : ℤ)) = (μ i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ) by omega,
          show (((μ i + (k - i.1) : ℕ) : ℤ) - 1 - ((k - 1 + j.1 : ℕ) : ℤ)) = (μ i : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) by omega]; ring
    rw [hprod, ← Matrix.det_transpose, spWeylAlt, spAlt_eq_det]; rfl
  have hE_det : E.det = spWeylDenom k θ := by
    have h0 := hMmulE 0; rw [Matrix.det_mul, show (Matrix.of fun i j : Fin k => if j.1 = 0 then spKCompleteHomogInt k U (((0 : Fin k → ℕ) i : ℤ) - (i.1 : ℤ)) else spKCompleteHomogInt k U (((0 : Fin k → ℕ) i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)) + spKCompleteHomogInt k U (((0 : Fin k → ℕ) i : ℤ) - (i.1 : ℤ) - (j.1 : ℤ))).det = 1 from spKClassChar_zero k U, one_mul] at h0
    rw [spWeylDenom]; exact h0.trans (congrArg (fun s => spWeylAlt k s θ) (funext fun i => by simp [spRhoWeight]))
  unfold spKClassChar; rw [← hE_det, mul_comm, ← Matrix.det_mul]; exact hMmulE lam

/-! ### 3. Chebyshev–Vandermonde Non-Vanishing, `spAlt` Straightening, Pieri Rule, and Character Density -/

private def chebyU : ℕ → Polynomial ℂ | 0 => 1 | 1 => Polynomial.X | n + 2 => Polynomial.X * chebyU (n + 1) - chebyU n
private lemma chebyU_spec (n : ℕ) : (chebyU n).Monic ∧ (chebyU n).natDegree = n := by
  induction n using Nat.strong_induction_on with | h n ih =>
  cases n with | zero => simp [chebyU] | succ n => cases n with | zero => simp [chebyU] | succ n =>
    obtain ⟨hm1, hd1⟩ := ih (n + 1) (by omega); obtain ⟨hm0, hd0⟩ := ih n (by omega)
    have hdeg1 : (Polynomial.X * chebyU (n + 1)).natDegree = n + 2 := by rw [Polynomial.natDegree_X_mul hm1.ne_zero, hd1]
    have hlt : (chebyU n).natDegree < (Polynomial.X * chebyU (n + 1)).natDegree := by omega
    exact ⟨by unfold chebyU; exact (Polynomial.monic_X.mul hm1).sub_of_left (Polynomial.degree_lt_degree hlt), by unfold chebyU; rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hdeg1]⟩
private lemma chebyU_eval_eSp (n : ℕ) (t : ℝ) :
    (eSp 1 t - eSp (-1) t) * (chebyU n).eval (eSp 1 t + eSp (-1) t) = eSp ((n + 1 : ℕ) : ℤ) t - eSp (-((n + 1 : ℕ) : ℤ)) t := by
  induction n using Nat.strong_induction_on with | h n ih =>
  cases n with | zero => simp [chebyU] | succ n => cases n with
    | zero => simp only [chebyU, Polynomial.eval_X]; linear_combination (by rw [eSp_mul]; congr 1 : eSp 1 t * eSp 1 t = eSp ((0 + 1 + 1 : ℕ) : ℤ) t) - (by rw [eSp_mul]; congr 1 : eSp (-1) t * eSp (-1) t = eSp (-((0 + 1 + 1 : ℕ) : ℤ)) t)
    | succ n =>
      have h1 := ih (n + 1) (by omega); have h0 := ih n (by omega); simp only [chebyU, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
      have ha := eSp_mul 1 ((n + 1 + 1 : ℕ) : ℤ) t; have hb := eSp_mul 1 (-((n + 1 + 1 : ℕ) : ℤ)) t
      have hc := eSp_mul (-1) ((n + 1 + 1 : ℕ) : ℤ) t; have hd := eSp_mul (-1) (-((n + 1 + 1 : ℕ) : ℤ)) t
      rw [show (1 : ℤ) + ((n + 1 + 1 : ℕ) : ℤ) = ((n + 1 + 1 + 1 : ℕ) : ℤ) by push_cast; ring] at ha; rw [show (1 : ℤ) + -((n + 1 + 1 : ℕ) : ℤ) = -((n + 1 : ℕ) : ℤ) by push_cast; ring] at hb
      rw [show (-1 : ℤ) + ((n + 1 + 1 : ℕ) : ℤ) = ((n + 1 : ℕ) : ℤ) by push_cast; ring] at hc; rw [show (-1 : ℤ) + -((n + 1 + 1 : ℕ) : ℤ) = -((n + 1 + 1 + 1 : ℕ) : ℤ) by push_cast; ring] at hd
      linear_combination (eSp 1 t + eSp (-1) t) * h1 - h0 + ha - hb + hc - hd
private lemma spWeylDenom_eq_vandermonde (k : ℕ) (θ : Fin k → ℝ) :
    spWeylDenom k θ = ((Equiv.Perm.sign (Fin.revPerm (n := k)) : ℤ) : ℂ) * (∏ i : Fin k, (eSp 1 (θ i) - eSp (-1) (θ i))) * (Matrix.of fun i j : Fin k => (eSp 1 (θ i) + eSp (-1) (θ i)) ^ j.1).det := by
  let c : Fin k → ℂ := fun i => eSp 1 (θ i) + eSp (-1) (θ i); let T : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => (chebyU j.1).coeff i.1
  have hTdet : T.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular (show T.BlockTriangular id from fun i j hij => Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(chebyU_spec j.1).2]; exact hij))]
    exact Finset.prod_eq_one fun i _ => by have hm := (chebyU_spec i.1).1.leadingCoeff; rwa [Polynomial.leadingCoeff, (chebyU_spec i.1).2] at hm
  let V : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => c i ^ j.1; let M : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun i => eSp 1 (θ i) - eSp (-1) (θ i)) * (V * T)
  have hM_eq : Matrix.of (fun i j : Fin k => eSp (spRhoWeight k j) (θ i) - eSp (-(spRhoWeight k j : ℤ)) (θ i)) = M.submatrix id Fin.revPerm := by
    ext i j; simp only [Matrix.submatrix_apply, id_eq, M]; rw [Matrix.diagonal_mul]; simp only [Matrix.mul_apply, V, Matrix.of_apply, T]
    have hpoly : ∑ l : Fin k, c i ^ l.1 * (chebyU (Fin.revPerm j).1).coeff l.1 = (chebyU (Fin.revPerm j).1).eval (c i) := by
      rw [Polynomial.eval_eq_sum_range' (lt_of_eq_of_lt (chebyU_spec _).2 (Fin.revPerm j).2), ← Fin.sum_univ_eq_sum_range]; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hpoly, chebyU_eval_eSp]; simp [spRhoWeight, Fin.val_rev]; congr 2 <;> omega
  rw [spWeylDenom, spWeylAlt, spAlt_eq_det, hM_eq, Matrix.det_permute', Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hTdet, mul_one]; ring
private lemma vandermonde_det_ne_zero {k : ℕ} (c : Fin k → ℂ) (hinj : Function.Injective c) : (Matrix.of fun i j : Fin k => c i ^ j.1).det ≠ 0 := by
  intro hdet; obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet; let P : Polynomial ℂ := ∑ j : Fin k, Polynomial.C (w j) * Polynomial.X ^ j.1
  have hPcoeff (j : Fin k) : P.coeff j.1 = w j := by simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]; rw [Finset.sum_eq_single j (fun l _ hlj => if_neg (fun h => hlj (Fin.ext h.symm))) (fun h => (h (Finset.mem_univ j)).elim), if_pos rfl]
  have hPne : P ≠ 0 := fun h0 => hw_ne (funext fun j => by rw [← hPcoeff j, h0, Polynomial.coeff_zero]; rfl)
  have hPdeg : P.natDegree < k := by
    by_contra hge; push Not at hge; have hc := Polynomial.leadingCoeff_ne_zero.mpr hPne; rw [Polynomial.leadingCoeff] at hc
    refine hc ?_; simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]; exact Finset.sum_eq_zero fun j _ => if_neg (ne_of_gt (lt_of_lt_of_le j.2 hge))
  have hsub : (Finset.univ.image c).val ≤ P.roots := by
    rw [Multiset.le_iff_subset (Finset.nodup _)]; intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_def.mpr hx)
    rw [Polynomial.mem_roots hPne, Polynomial.IsRoot.def, Polynomial.eval_finsetSum]
    simpa only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, mul_comm (w _)] using (show ∑ j : Fin k, c i ^ j.1 * w j = 0 by simpa [Matrix.mulVec, dotProduct] using congrFun hw0 i)
  have hcard : k ≤ P.roots.card := by calc k = (Finset.univ.image c).card := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    _ ≤ P.roots.card := Multiset.card_le_card hsub
  have := Polynomial.card_roots' P; omega

private lemma eq_zero_of_spWeylDenom_mul_eq_zero (k : ℕ) {G : (Fin k → ℝ) → ℂ} (hG : Continuous G)
    (h0 : ∀ θ, spWeylDenom k θ * G θ = 0) (θ : Fin k → ℝ) : G θ = 0 := by
  have hexp (a b : ℝ) (hb : b ≠ 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), Complex.exp (((a + t * b : ℝ) : ℂ) * Complex.I) ≠ 1 := by
    by_cases h1 : Complex.exp ((a : ℂ) * Complex.I) = 1
    · filter_upwards [Ioo_mem_nhdsGT (div_pos (by positivity : (0 : ℝ) < 2 * Real.pi) (abs_pos.mpr hb))] with t ht heq
      have htb : Complex.exp (((t * b : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [show ((a + t * b : ℝ) : ℂ) * Complex.I = (a : ℂ) * Complex.I + ((t * b : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_add, h1, one_mul] at heq; exact heq
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp htb
      have hreal : t * b = (m : ℝ) * (2 * Real.pi) := by exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero (by push_cast at hm ⊢; linear_combination hm : ((t * b : ℝ) : ℂ) * Complex.I = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I)
      have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs (fun hm0 => by rw [hm0, Int.cast_zero, zero_mul] at hreal; exact mul_ne_zero ht.1.ne' hb hreal)
      have hlt : |t * b| < 2 * Real.pi := by rw [abs_mul, abs_of_pos ht.1]; exact (lt_div_iff₀ (abs_pos.mpr hb)).mp ht.2
      have hge : 2 * Real.pi ≤ |t * b| := by rw [hreal, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]; nlinarith [Real.pi_pos]
      linarith
    · have hcont : Continuous (fun t : ℝ => Complex.exp (((a + t * b : ℝ) : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.add (continuous_id.mul continuous_const))).mul continuous_const)
      exact nhdsWithin_le_nhds (hcont.continuousAt.eventually_ne (by simpa using h1))
  let v : Fin k → ℝ := fun i => (i.1 : ℝ) + 1
  have hdiag : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i : Fin k, eSp 1 ((θ + t • v) i) - eSp (-1) ((θ + t • v) i) ≠ 0 := by
    refine Filter.eventually_all.mpr fun i => (hexp (2 * θ i) (2 * v i) (by positivity)).mono fun t ht heq => ht ?_
    have hmul : eSp 1 ((θ + t • v) i) * eSp 1 ((θ + t • v) i) = 1 :=
      calc eSp 1 ((θ + t • v) i) * eSp 1 ((θ + t • v) i) = eSp 1 ((θ + t • v) i) * eSp (-1) ((θ + t • v) i) := by rw [sub_eq_zero.mp heq]
        _ = 1 := by rw [eSp_mul]; simp [eSp]
    rw [eSp_mul] at hmul; convert hmul using 2; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  have hpair : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p : Fin k × Fin k, p.1 < p.2 → (eSp 1 ((θ + t • v) p.2) + eSp (-1) ((θ + t • v) p.2)) - (eSp 1 ((θ + t • v) p.1) + eSp (-1) ((θ + t • v) p.1)) ≠ 0 := by
    refine Filter.eventually_all.mpr fun ⟨i, j⟩ => if hij : i < j then ?_ else Filter.Eventually.of_forall fun _ h => absurd h hij
    have hsub : v j - v i ≠ 0 := by have hlt : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij; dsimp [v]; linarith
    have hadd : v j + v i ≠ 0 := by dsimp [v]; positivity
    filter_upwards [hexp (θ j - θ i) (v j - v i) hsub, hexp (θ j + θ i) (v j + v i) hadd] with t h1 h2 _ heq
    set x := (θ + t • v) j; set y := (θ + t • v) i
    have hfac : (eSp 1 x + eSp (-1) x) - (eSp 1 y + eSp (-1) y) = eSp 1 y * (eSp 1 (x - y) - 1) * (1 - eSp (-1) (x + y)) := by
      have ha : eSp 1 y * eSp 1 (x - y) = eSp 1 x := by unfold eSp; rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hb : eSp 1 y * eSp (-1) (x + y) = eSp (-1) x := by unfold eSp; rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hc : eSp 1 (x - y) * eSp (-1) (x + y) = eSp (-2) y := by unfold eSp; rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hd : eSp 1 y * eSp (-2) y = eSp (-1) y := by rw [eSp_mul]; congr 1
      calc eSp 1 x + eSp (-1) x - (eSp 1 y + eSp (-1) y) = eSp 1 y * eSp 1 (x - y) + eSp 1 y * eSp (-1) (x + y) - eSp 1 y - eSp 1 y * (eSp 1 (x - y) * eSp (-1) (x + y)) := by rw [ha, hb, hc, hd]; ring
        _ = eSp 1 y * (eSp 1 (x - y) - 1) * (1 - eSp (-1) (x + y)) := by ring
    rw [hfac] at heq
    rcases mul_eq_zero.mp heq with hL | hR
    · rcases mul_eq_zero.mp hL with h0' | h0'; · exact Complex.exp_ne_zero _ h0'
      · exact h1 (by convert sub_eq_zero.mp h0' using 2; simp only [x, y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring)
    · have hs := congrArg star (sub_eq_zero.mp hR).symm; rw [star_eSp, star_one] at hs
      exact h2 (by convert hs using 2; simp only [x, y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring)
  have hG0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), G (θ + t • v) = 0 := by
    filter_upwards [hdiag, hpair] with t hd hp
    have hden : spWeylDenom k (θ + t • v) ≠ 0 := by
      rw [spWeylDenom_eq_vandermonde]
      refine mul_ne_zero (mul_ne_zero (by rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := k))) with h | h <;> simp [h])
        (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)) (vandermonde_det_ne_zero _ fun i j hij => ?_)
      rcases lt_trichotomy i j with h | h | h
      · exact (hp (i, j) h (sub_eq_zero.mpr hij.symm)).elim
      · exact h
      · exact (hp (j, i) h (sub_eq_zero.mpr hij)).elim
    exact (mul_eq_zero.mp (h0 (θ + t • v))).resolve_left hden
  have hc : Continuous (fun t : ℝ => G (θ + t • v)) := hG.comp (continuous_const.add (continuous_id.smul continuous_const))
  exact tendsto_nhds_unique (by simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' (hG0.mono fun _ h => h.symm))

private lemma spAlt_straighten (k : ℕ) (v : Fin k → ℤ) :
    ∃ (c : ℂ) (lam : Fin k → ℕ), Antitone lam ∧ ∀ θ : Fin k → ℝ, spAlt k v θ = c * spWeylAlt k (fun i => lam i + (k - i.1)) θ := by
  by_cases hz : ∃ i : Fin k, v i = 0
  · obtain ⟨i, hi⟩ := hz; exact ⟨0, 0, antitone_const, fun θ => by rw [zero_mul, spAlt_eq_det]; exact Matrix.det_eq_zero_of_column_eq_zero i fun _ => by simp [hi]⟩
  push Not at hz
  by_cases hdup : ∃ i j : Fin k, i ≠ j ∧ |v i| = |v j|
  · obtain ⟨i, j, hij, habs⟩ := hdup; refine ⟨0, 0, antitone_const, fun θ => ?_⟩; rw [zero_mul, spAlt_eq_det]
    rcases abs_eq_abs.mp habs with h | h
    · exact Matrix.det_zero_of_column_eq hij fun l => by simp [h]
    · let M : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun l r => eSp (v r) (θ l) - eSp (-v r) (θ l)
      have hcol : M.submatrix id id = M.updateCol i ((-1 : ℂ) • fun l => M l j) := by
        ext l r; by_cases hr : r = i; · subst hr; simp [M, h]
        · simp [M, hr]
      have h0 : M.det = 0 := by rw [← Matrix.submatrix_id_id M, hcol, Matrix.det_updateCol_smul, Matrix.det_zero_of_column_eq hij (by simp [Matrix.updateCol_self, Matrix.updateCol_ne hij.symm]), mul_zero]
      exact h0
  push Not at hdup
  have hinj : Function.Injective (fun i : Fin k => (|v i|).toNat) := fun i j hij => by
    by_contra hne
    have h1 := Int.toNat_of_nonneg (abs_nonneg (v i)); have h2 := Int.toNat_of_nonneg (abs_nonneg (v j))
    dsimp only at hij; exact hdup i j hne (by omega)
  let S : Finset ℕ := Finset.univ.image fun i : Fin k => (|v i|).toNat
  have hScard : S.card = k := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let e : Fin k ≃o S := S.orderIsoOfFin hScard
  let s : Fin k → ℕ := fun i => (e (Fin.rev i)).1
  have hs_sa : StrictAnti s := fun i j hij => e.strictMono (Fin.lt_def.mpr (by simp [Fin.val_rev]; have : i.1 < j.1 := hij; omega))
  have hs_pos (i : Fin k) : 1 ≤ s i := by
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp (e (Fin.rev i)).2
    have hpos : 0 < |v r| := abs_pos.mpr (hz r); have ht := Int.toNat_of_nonneg (abs_nonneg (v r)); dsimp [s]; omega
  have hs_ge (i : Fin k) : k - i.1 ≤ s i := by
    have hstep : ∀ d : ℕ, ∀ i : Fin k, i.1 + d = k - 1 → d + 1 ≤ s i := fun d => by
      induction d with
      | zero => intro i _; exact hs_pos i
      | succ d ih => intro i hi; have h1 := hs_sa (show i < ⟨i.1 + 1, by omega⟩ from Nat.lt_succ_self i.1); have h2 := ih ⟨i.1 + 1, by omega⟩ (by dsimp; omega); omega
    have := hstep (k - 1 - i.1) i (by omega); omega
  let lam : Fin k → ℕ := fun i => s i - (k - i.1)
  have hlam_anti : Antitone lam := fun i j hij => by
    have hstep : ∀ d : ℕ, ∀ i j : Fin k, i.1 + d = j.1 → lam j ≤ lam i := fun d => by
      induction d with
      | zero => intro i j hij'; rw [Fin.ext hij']
      | succ d ih => intro i j hij'; let m : Fin k := ⟨i.1 + d, by omega⟩; have h1 := hs_sa (show m < j from Fin.lt_def.mpr (by dsimp [m]; omega)); have h2 := ih i m rfl; have hgm := hs_ge m; have hgj := hs_ge j; dsimp [lam, m] at h1 h2 hgm hgj ⊢; omega
    exact hstep (j.1 - i.1) i j (by omega)
  have hlam_eq (i : Fin k) : lam i + (k - i.1) = s i := Nat.sub_add_cancel (hs_ge i)
  let f : Fin k → Fin k := fun j => Fin.rev (e.symm ⟨(|v j|).toNat, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
  have hf_inj : Function.Injective f := fun i j h => hinj (by simpa [f, Subtype.ext_iff] using congrArg (fun x => (e (Fin.rev x)).1) h)
  let π : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hπ (j : Fin k) : (|v j|).toNat = s (π j) := by simp [s, π, f]
  classical
  let ε : Fin k → ℂ := fun j => if v j < 0 then -1 else 1
  refine ⟨((Equiv.Perm.sign π : ℤ) : ℂ) * (∏ j : Fin k, ε j), lam, hlam_anti, fun θ => ?_⟩
  rw [spAlt_eq_det, spWeylAlt, spAlt_eq_det]
  let Ms : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => eSp ((lam j + (k - j.1) : ℕ) : ℤ) (θ i) - eSp (-((lam j + (k - j.1) : ℕ) : ℤ)) (θ i)
  have hMeq : Matrix.of (fun i j : Fin k => eSp (v j) (θ i) - eSp (-v j) (θ i)) = Ms.submatrix id π * Matrix.diagonal ε := by
    ext i j; rw [Matrix.mul_diagonal]; simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Ms, hlam_eq]
    have hval := hπ j; have ht := Int.toNat_of_nonneg (abs_nonneg (v j))
    by_cases hlt : v j < 0
    · have ha := abs_of_neg hlt; have heq : (s (π j) : ℤ) = -v j := by omega
      simp [ε, hlt, heq]
    · have ha := abs_of_nonneg (not_lt.mp hlt); have heq : (s (π j) : ℤ) = v j := by omega
      simp [ε, hlt, heq]
  rw [hMeq, Matrix.det_mul, Matrix.det_permute', Matrix.det_diagonal]; change _ = (((Equiv.Perm.sign π : ℤ) : ℂ) * ∏ j, ε j) * Ms.det; ring

private lemma spK_elemSymm_pieri_alt (k : ℕ) (m : ℕ) (v : Fin k → ℤ) (θ : Fin k → ℝ) :
    spAlt k v θ * spKElemSymmNat k (spKTorus k θ) m =
      ∑ J ∈ (Finset.univ : Finset (SpIdx k)).powersetCard m,
        spAlt k (fun i => v i + (if Sum.inl i ∈ J then (1 : ℤ) else 0) - (if Sum.inr i ∈ J then 1 else 0)) θ := by
  rw [spKElemSymmNat_torus]; unfold spAlt spFinsetElemSymm; rw [Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_; rw [mul_assoc, Finset.mul_sum, Finset.mul_sum]
  let wAct : SpIdx k ≃ SpIdx k :=
    { toFun := fun a => match a with | Sum.inl i => if w.2 i then Sum.inr (w.1 i) else Sum.inl (w.1 i) | Sum.inr i => if w.2 i then Sum.inl (w.1 i) else Sum.inr (w.1 i)
      invFun := fun a => match a with | Sum.inl r => if w.2 (w.1.symm r) then Sum.inr (w.1.symm r) else Sum.inl (w.1.symm r) | Sum.inr r => if w.2 (w.1.symm r) then Sum.inl (w.1.symm r) else Sum.inr (w.1.symm r)
      left_inv := fun a => by rcases a with i | i <;> cases h : w.2 i <;> simp [h]
      right_inv := fun a => by rcases a with r | r <;> cases h : w.2 (w.1.symm r) <;> simp [h] }
  refine Finset.sum_bij (fun I _ => I.image wAct) ?_ (fun _ _ _ _ h => Finset.image_injective wAct.injective h) ?_ ?_
  · intro I hI; rw [Finset.mem_powersetCard] at hI ⊢; exact ⟨Finset.subset_univ _, (Finset.card_image_of_injective _ wAct.injective).trans hI.2⟩
  · intro J hJ; refine ⟨J.image wAct.symm, ?_, by ext a; simp only [Finset.mem_image]; exact ⟨fun ⟨b, ⟨c, hc, hcb⟩, hba⟩ => by rw [← hba, ← hcb, wAct.apply_symm_apply]; exact hc, fun ha => ⟨wAct.symm a, ⟨a, ha, rfl⟩, wAct.apply_symm_apply a⟩⟩⟩
    rw [Finset.mem_powersetCard] at hJ ⊢; exact ⟨Finset.subset_univ _, (Finset.card_image_of_injective _ wAct.symm.injective).trans hJ.2⟩
  · intro I _; congr 1
    rw [show (∏ a ∈ I, spTorusDiag k θ a) = ∏ a : SpIdx k, if a ∈ I then spTorusDiag k θ a else 1 by rw [Finset.prod_ite_mem, Finset.univ_inter], Fintype.prod_sum_type, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    have hmem (a : SpIdx k) : a ∈ I.image wAct ↔ wAct.symm a ∈ I :=
      ⟨fun h => by obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h; simpa using hb, fun h => Finset.mem_image.mpr ⟨wAct.symm a, h, wAct.apply_symm_apply a⟩⟩
    refine Finset.prod_congr rfl fun i _ => ?_
    have hL : Sum.inl (w.1 i) ∈ I.image wAct ↔ (if w.2 i then Sum.inr i ∈ I else Sum.inl i ∈ I) := by rw [hmem]; cases hb : w.2 i <;> simp [wAct, hb]
    have hR : Sum.inr (w.1 i) ∈ I.image wAct ↔ (if w.2 i then Sum.inl i ∈ I else Sum.inr i ∈ I) := by rw [hmem]; cases hb : w.2 i <;> simp [wAct, hb]
    have hterm (b1 b2 : Bool) (n : ℤ) : eSp n (θ i) * (if b1 then eSp 1 (θ i) else 1) * (if b2 then eSp (-1) (θ i) else 1) = eSp (n + (if b1 then 1 else 0) - (if b2 then 1 else 0)) (θ i) := by
      cases b1 <;> cases b2 <;> simp only [↓reduceIte, Bool.false_eq_true, mul_one, eSp_mul] <;> congr 1 <;> ring
    have hI1 : (if Sum.inl i ∈ I then spTorusDiag k θ (Sum.inl i) else 1) = if decide (Sum.inl i ∈ I) then eSp 1 (θ i) else 1 := by by_cases h : Sum.inl i ∈ I <;> simp [h, spTorusDiag]
    have hI2 : (if Sum.inr i ∈ I then spTorusDiag k θ (Sum.inr i) else 1) = if decide (Sum.inr i ∈ I) then eSp (-1) (θ i) else 1 := by by_cases h : Sum.inr i ∈ I <;> simp [h, spTorusDiag]
    rw [hI1, hI2, ← mul_assoc]; change eSp (signedFreq k w v i) (θ i) * _ * _ = eSp _ (θ i); rw [hterm]
    congr 1; cases hb : w.2 i <;> simp only [signedFreq, hb, ↓reduceIte, Bool.false_eq_true, hL, hR] <;>
      by_cases h1 : Sum.inl i ∈ I <;> by_cases h2 : Sum.inr i ∈ I <;> simp [h1, h2] <;> ring

private abbrev SpDomPart (k : ℕ) := {lam : Fin k → ℕ // Antitone lam}
private abbrev spKCharSpan (k : ℕ) : Submodule ℂ (CompactSp k → ℂ) := Submodule.span ℂ (Set.range fun lam : SpDomPart k => spKClassChar k lam.1)

private lemma spKCharSpan_mul_elemSymm (k : ℕ) (r : Fin k) {h : CompactSp k → ℂ} (hh : h ∈ spKCharSpan k) :
    (fun U => h U * spKElemSymm k r U) ∈ spKCharSpan k := by
  refine Submodule.span_induction (p := fun h _ => (fun U => h U * spKElemSymm k r U) ∈ spKCharSpan k) ?_
    (by rw [show (fun U => (0 : CompactSp k → ℂ) U * spKElemSymm k r U) = 0 from funext fun _ => zero_mul _]; exact Submodule.zero_mem _)
    (fun f g _ _ hf hg => by rw [show (fun U => (f + g) U * spKElemSymm k r U) = (fun U => f U * spKElemSymm k r U) + (fun U => g U * spKElemSymm k r U) from funext fun _ => add_mul _ _ _]; exact Submodule.add_mem _ hf hg)
    (fun c f _ hf => by rw [show (fun U => (c • f) U * spKElemSymm k r U) = c • (fun U => f U * spKElemSymm k r U) from funext fun U => mul_assoc c (f U) (spKElemSymm k r U)]; exact Submodule.smul_mem _ c hf) hh
  rintro _ ⟨⟨μ, _⟩, rfl⟩
  let vJ (J : Finset (SpIdx k)) (i : Fin k) : ℤ := ((μ i + (k - i.1) : ℕ) : ℤ) + (if Sum.inl i ∈ J then 1 else 0) - (if Sum.inr i ∈ J then 1 else 0)
  let cJ (J : Finset (SpIdx k)) : ℂ := (spAlt_straighten k (vJ J)).choose; let lamJ (J : Finset (SpIdx k)) : Fin k → ℕ := (spAlt_straighten k (vJ J)).choose_spec.choose
  have hlamJ_anti (J : Finset (SpIdx k)) : Antitone (lamJ J) := (spAlt_straighten k (vJ J)).choose_spec.choose_spec.1
  have hlamJ_eq (J : Finset (SpIdx k)) (θ : Fin k → ℝ) : spAlt k (vJ J) θ = cJ J * spWeylAlt k (fun i => lamJ J i + (k - i.1)) θ := (spAlt_straighten k (vJ J)).choose_spec.choose_spec.2 θ
  let Ps : Finset (Finset (SpIdx k)) := (Finset.univ : Finset (SpIdx k)).powersetCard (r.1 + 1)
  have hpieri_torus (θ : Fin k → ℝ) : spKClassChar k μ (spKTorus k θ) * spKElemSymm k r (spKTorus k θ) = ∑ J ∈ Ps, cJ J * spKClassChar k (lamJ J) (spKTorus k θ) := by
    have hG : Continuous (fun φ : Fin k → ℝ => spKClassChar k μ (spKTorus k φ) * spKElemSymm k r (spKTorus k φ) - ∑ J ∈ Ps, cJ J * spKClassChar k (lamJ J) (spKTorus k φ)) :=
      (((continuous_spKClassChar k μ).comp (continuous_spKTorus k)).mul ((continuous_spKElemSymm k r).comp (continuous_spKTorus k))).sub (continuous_finsetSum _ fun J _ => continuous_const.mul ((continuous_spKClassChar k (lamJ J)).comp (continuous_spKTorus k)))
    refine sub_eq_zero.mp (eq_zero_of_spWeylDenom_mul_eq_zero k hG (fun φ => ?_) θ)
    rw [mul_sub, ← mul_assoc, spKWeylDenom_mul_spKClassChar k μ φ, spKElemSymm_eq_nat, spWeylAlt, spK_elemSymm_pieri_alt, Finset.mul_sum]
    refine sub_eq_zero.mpr (Finset.sum_congr rfl fun J _ => ?_); rw [hlamJ_eq J φ, ← spKWeylDenom_mul_spKClassChar k (lamJ J) φ]; ring
  rw [show (fun U : CompactSp k => spKClassChar k μ U * spKElemSymm k r U) = ∑ J ∈ Ps, cJ J • spKClassChar k (lamJ J) from funext fun U => by
    obtain ⟨V, θ, hV⟩ := spK_exists_conj_torus k U; rw [← spKClassChar_conj k μ V U, ← spKElemSymm_conj k r V U, hV, hpieri_torus θ, Finset.sum_apply]
    exact Finset.sum_congr rfl fun J _ => by simp only [Pi.smul_apply, smul_eq_mul]; rw [← hV, spKClassChar_conj]]
  exact Submodule.sum_mem _ fun J _ => Submodule.smul_mem _ (cJ J) (Submodule.subset_span ⟨⟨lamJ J, hlamJ_anti J⟩, rfl⟩)

private lemma spKCharSpan_elemMonomial (k : ℕ) (α : Fin k → ℕ) : (fun U : CompactSp k => ∏ r : Fin k, (spKElemSymm k r U) ^ (α r)) ∈ spKCharSpan k := by
  suffices h : ∀ d : ℕ, ∀ α : Fin k → ℕ, (∑ r : Fin k, α r) = d → (fun U : CompactSp k => ∏ r : Fin k, (spKElemSymm k r U) ^ (α r)) ∈ spKCharSpan k from h _ α rfl
  intro d; induction d with
  | zero => intro α hα; have h0 : ∀ r, α r = 0 := fun r => Nat.eq_zero_of_le_zero <| by have := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r); omega
            rw [show (fun U : CompactSp k => ∏ r : Fin k, (spKElemSymm k r U) ^ (α r)) = spKClassChar k 0 from funext fun U => by simp [h0, spKClassChar_zero]]; exact Submodule.subset_span ⟨⟨0, antitone_const⟩, rfl⟩
  | succ d ih =>
      intro α hα; have hex : ∃ r₀ : Fin k, 0 < α r₀ := by by_contra hno; push Not at hno; have : ∑ r : Fin k, α r = 0 := Finset.sum_eq_zero fun r _ => Nat.le_zero.mp (hno r); omega
      obtain ⟨r₀, hr₀⟩ := hex; let α' : Fin k → ℕ := Function.update α r₀ (α r₀ - 1)
      have hr₀' : α' r₀ = α r₀ - 1 := Function.update_self r₀ (α r₀ - 1) α
      have hsum' : ∑ r : Fin k, α' r = d := by
        have h1 := Finset.add_sum_erase Finset.univ α (Finset.mem_univ r₀); have h2 := Finset.add_sum_erase Finset.univ α' (Finset.mem_univ r₀)
        rw [Finset.sum_congr rfl (fun r hr => Function.update_of_ne (Finset.mem_erase.mp hr).1 _ _), hr₀'] at h2; omega
      rw [show (fun U : CompactSp k => ∏ r : Fin k, (spKElemSymm k r U) ^ (α r)) = fun U => (∏ r : Fin k, (spKElemSymm k r U) ^ (α' r)) * spKElemSymm k r₀ U from funext fun U => by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀)]
        have hp : ∏ r ∈ Finset.univ.erase r₀, spKElemSymm k r U ^ α' r = ∏ r ∈ Finset.univ.erase r₀, spKElemSymm k r U ^ α r :=
          Finset.prod_congr rfl fun r hr => by rw [show α' r = α r from Function.update_of_ne (Finset.mem_erase.mp hr).1 _ _]
        rw [hp, hr₀', show spKElemSymm k r₀ U ^ α r₀ = spKElemSymm k r₀ U ^ (α r₀ - 1) * spKElemSymm k r₀ U by conv_lhs => rw [show α r₀ = (α r₀ - 1) + 1 by omega]; exact pow_succ _ _]; ring]
      exact spKCharSpan_mul_elemSymm k r₀ (ih α' hsum')

/-- **Stone–Weierstrass Uniform Approximation by `Sp(k)` Class Characters:**
every continuous class function `f : CompactSp k → ℂ` can be uniformly approximated within any `ε > 0`
by a finite `ℂ`-linear combination of dominant `spKClassChar k lam`. -/
theorem spK_class_function_uniform_approx_by_chars (k : ℕ) (f : CompactSp k → ℂ) (hcont : Continuous f)
    (hclass : ∀ g h, f (h * g * h⁻¹) = f g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset {lam : Fin k → ℕ // Antitone lam}) (c : {lam : Fin k → ℕ // Antitone lam} → ℂ),
      ∀ U : CompactSp k, ‖f U - ∑ lam ∈ S, c lam * spKClassChar k lam.1 U‖ < ε := by
  obtain ⟨T, a, hT⟩ := spK_class_function_uniform_approx_by_elemSymm k f hcont hclass hε
  have hmem : (fun U : CompactSp k => ∑ α ∈ T, a α * ∏ r : Fin k, (spKElemSymm k r U) ^ (α r)) ∈ spKCharSpan k := by
    rw [show (fun U : CompactSp k => ∑ α ∈ T, a α * ∏ r : Fin k, (spKElemSymm k r U) ^ (α r)) = ∑ α ∈ T, a α • (fun U : CompactSp k => ∏ r : Fin k, (spKElemSymm k r U) ^ (α r)) from funext fun U => by simp [Finset.sum_apply]]
    exact Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ (a α) (spKCharSpan_elemMonomial k α)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem; refine ⟨c.support, fun lam => c lam, fun U => ?_⟩
  rw [show (∑ lam ∈ c.support, c lam * spKClassChar k lam.1 U) = ∑ α ∈ T, a α * ∏ r : Fin k, (spKElemSymm k r U) ^ (α r) by simpa [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc U]
  exact hT U

/-! ### 4. Sanity Checks and Master Summary Theorem -/

/-- Non-vacuity and separation sanity checks for `CompactSp k` (`k ≥ 1`, plus concrete `k = 1, 2, 3`). -/
theorem compact_spK_conjugacy_and_density_sanity {k : ℕ} (hk : 1 ≤ k) :
    spKHaarMeasure k Set.univ = 1 ∧ spKClassChar k 0 1 = 1 ∧
    ¬ (∃ V : CompactSp k, V * spKTorus k (fun _ => Real.pi) * V⁻¹ = 1) ∧
    spKClassChar 1 ![1] 1 = 2 ∧ spKClassChar 2 ![1, 0] 1 = 4 ∧ spKClassChar 3 ![1, 0, 0] 1 = 6 := by
  have h1 (m : ℕ) : (1 : CompactSp m) = spKTorus m 0 := Subtype.ext <| Subtype.ext <| by
    change (1 : Matrix (SpIdx m) (SpIdx m) ℂ) = Matrix.diagonal (spTorusDiag m 0)
    ext a b; rcases a with i | i <;> rcases b with j | j <;> by_cases h : i = j <;> simp [h, spTorusDiag, Matrix.one_apply]
    exacts [(show eSp 1 0 = 1 by simp [eSp]).symm, (show eSp (-1) 0 = 1 by simp [eSp]).symm]
  have he1 (m : ℕ) (hm : 1 ≤ m) (θ : Fin m → ℝ) : spKElemSymm m ⟨0, hm⟩ (spKTorus m θ) = ∑ i : Fin m, 2 * (Real.cos (θ i) : ℂ) := by
    rw [spKElemSymm_eq_nat, spKElemSymmNat_torus]; unfold spFinsetElemSymm; rw [Finset.powersetCard_one, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton, Fintype.sum_sum_type, spTorusDiag, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => eSp_add_inv_eq_cos (θ i)
  have hfund1 (m : ℕ) (hm : 1 ≤ m) : spKClassChar m (fun i => if i.1 = 0 then 1 else 0) 1 = (2 * m : ℂ) := by
    have hUT : (Matrix.of fun i j : Fin m => if j.1 = 0 then spKCompleteHomogInt m 1 (((if i.1 = 0 then 1 else 0 : ℕ) : ℤ) - (i.1 : ℤ)) else spKCompleteHomogInt m 1 (((if i.1 = 0 then 1 else 0 : ℕ) : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)) + spKCompleteHomogInt m 1 (((if i.1 = 0 then 1 else 0 : ℕ) : ℤ) - (i.1 : ℤ) - (j.1 : ℤ))).BlockTriangular id := fun i j hij => by
      have hji : j.1 < i.1 := hij; have hi0 : i.1 ≠ 0 := by omega
      change (if j.1 = 0 then _ else _) = 0; simp only [hi0, ↓reduceIte, Nat.cast_zero]
      by_cases hj : j.1 = 0; { simp only [hj, ↓reduceIte, spKCompleteHomogInt]; rw [if_neg (by omega)] }; { simp only [hj, ↓reduceIte, spKCompleteHomogInt]; rw [if_neg (by omega), if_neg (by omega), add_zero] }
    unfold spKClassChar; rw [Matrix.det_of_isUpperTriangular hUT, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, hm⟩ : Fin m)),
      Finset.prod_eq_one fun i hi => by
        have hi0 : i.1 ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h); change (if i.1 = 0 then _ else _) = 1
        simp only [hi0, ↓reduceIte, Nat.cast_zero, zero_sub, neg_add_cancel, spKCompleteHomogInt, le_refl, Int.toNat_zero, spKCompleteHomog, if_neg (by omega : ¬ (0 : ℤ) ≤ -(i.1 : ℤ) - (i.1 : ℤ)), add_zero], mul_one]
    change spKCompleteHomogInt m 1 (((1 : ℕ) : ℤ) - (0 : ℤ)) = (2 * m : ℂ)
    simp only [Nat.cast_one, sub_zero, spKCompleteHomogInt, zero_le_one, ↓reduceIte, Int.toNat_one, spKCompleteHomog]
    rw [Fin.sum_univ_one]; simp only [Fin.val_zero, pow_zero, one_mul, Nat.sub_self, spKCompleteHomog, mul_one, zero_add]
    rw [← spKElemSymm_eq_nat m ⟨0, hm⟩, h1 m, he1 m hm 0]; simp [mul_comm]
  refine ⟨measure_univ, spKClassChar_zero k 1, ?_, ?_, ?_, ?_⟩
  · rw [spK_conj_iff_charpoly_eq]; intro hcp
    have h0 : spKElemSymm k ⟨0, hk⟩ (spKTorus k (fun _ => Real.pi)) = spKElemSymm k ⟨0, hk⟩ (spKTorus k 0) := by rw [← h1 k]; simp [spKElemSymm, hcp]
    rw [he1 k hk, he1 k hk] at h0; simp only [Real.cos_pi, Pi.zero_apply, Real.cos_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h0
    push_cast at h0; exact absurd (mul_left_cancel₀ (Nat.cast_ne_zero.mpr (by omega) : (k : ℂ) ≠ 0) (by linear_combination h0 : (k : ℂ) * (-2) = (k : ℂ) * 2)) (by norm_num)
  · convert hfund1 1 (by omega) using 2 <;> [funext i; norm_num]; fin_cases i; rfl
  · convert hfund1 2 (by omega) using 2 <;> [funext i; norm_num]; fin_cases i <;> rfl
  · convert hfund1 3 (by omega) using 2 <;> [funext i; norm_num]; fin_cases i <;> rfl

/-- Master summary theorem for all-rank compact `Sp(k)` Haar measure uniqueness, maximal-torus
conjugacy, characteristic-polynomial conjugacy separation, real elementary symmetric functions,
Jacobi–Trudi Weyl numerator identity, and Stone–Weierstrass uniform character density. -/
theorem compact_spK_conjugacy_and_density_master (k : ℕ) :
    (∀ μ : Measure (CompactSp k), [Measure.IsHaarMeasure μ] → [IsProbabilityMeasure μ] → μ = spKHaarMeasure k) ∧
    (∀ U : CompactSp k, ∃ (V : CompactSp k) (θ : Fin k → ℝ), V * U * V⁻¹ = spKTorus k θ) ∧
    (∀ U W : CompactSp k, (∃ V : CompactSp k, V * U * V⁻¹ = W) ↔ U.1.1.charpoly = W.1.1.charpoly) ∧
    (∀ (r : Fin k) (U : CompactSp k), star (spKElemSymm k r U) = spKElemSymm k r U) ∧
    (∀ (lam : Fin k → ℕ) (θ : Fin k → ℝ), spWeylDenom k θ * spKClassChar k lam (spKTorus k θ) = spWeylAlt k (fun i => lam i + (k - i.1)) θ) ∧
    (∀ (f : CompactSp k → ℂ), Continuous f → (∀ g h, f (h * g * h⁻¹) = f g) → ∀ {ε : ℝ}, 0 < ε →
      ∃ (S : Finset {lam : Fin k → ℕ // Antitone lam}) (c : {lam : Fin k → ℕ // Antitone lam} → ℂ),
        ∀ U : CompactSp k, ‖f U - ∑ lam ∈ S, c lam * spKClassChar k lam.1 U‖ < ε) :=
  ⟨fun μ _ _ => spKHaarMeasure_unique k μ, spK_exists_conj_torus k, spK_conj_iff_charpoly_eq k,
    spKElemSymm_star k, spKWeylDenom_mul_spKClassChar k, fun f hcont hclass {_} hε => spK_class_function_uniform_approx_by_chars k f hcont hclass hε⟩

end
end EverythingIsALie.CompactLie