/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.SOOddWeylSeparation
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# All-Rank Compact `SO(2k + 1)` Elementary Symmetric Density and Jacobi–Trudi Characters

Establishes:
1. Stone–Weierstrass uniform approximation by elementary symmetric eigenvalue polynomials
   `soOdd_class_function_uniform_approx_by_elemSymm`.
2. Complete homogeneous symmetric eigenvalue functions `soOddCompleteHomog`, all-rank Jacobi–Trudi
   `SO(2k + 1)` class characters `soOddClassChar k lam` (Fulton–Harris Theorem 24.28), and the
   exact Weyl numerator identity `soOddWeylDenom_mul_soOddClassChar`.
-/

namespace EverythingIsALie.CompactLie
open scoped Matrix BigOperators Topology
open MeasureTheory TopologicalSpace
noncomputable section

/-! ### 1. Stone–Weierstrass Density of Elementary Symmetric Polynomials on `CompactSO (2 * k + 1)` -/

private def soOddElemMap (k : ℕ) (g : CompactSO (2 * k + 1)) : Fin k → ℂ := fun r => soOddElemSymm k r g
private abbrev soOddElemRange (k : ℕ) : Set (Fin k → ℂ) := Set.range (soOddElemMap k)
private instance compactSpace_soOddElemRange (k : ℕ) : CompactSpace (soOddElemRange k) :=
  isCompact_iff_compactSpace.mp (isCompact_range (continuous_pi (continuous_soOddElemSymm k)))
private def soOddElemCoord (k : ℕ) (r : Fin k) : C(soOddElemRange k, ℂ) := ⟨fun z => z.1 r, (continuous_apply r).comp continuous_subtype_val⟩
private def soOddElemMonomial (k : ℕ) (α : Fin k → ℕ) : C(soOddElemRange k, ℂ) := ∏ r : Fin k, soOddElemCoord k r ^ α r
private abbrev soOddElemPolySubmodule (k : ℕ) : Submodule ℂ C(soOddElemRange k, ℂ) := Submodule.span ℂ (Set.range (soOddElemMonomial k))

private def soOddElemPolyStarSubalgebra (k : ℕ) : StarSubalgebra ℂ C(soOddElemRange k, ℂ) where
  carrier := soOddElemPolySubmodule k
  mul_mem' {x y} hx hy := by
    refine Submodule.span_induction (p := fun x _ => x * y ∈ soOddElemPolySubmodule k) ?_ (by simp)
      (fun _ _ _ _ hu hv => by rw [add_mul]; exact Submodule.add_mem _ hu hv)
      (fun c _ _ hu => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu) hx
    rintro _ ⟨α, rfl⟩
    refine Submodule.span_induction (p := fun y _ => soOddElemMonomial k α * y ∈ soOddElemPolySubmodule k) ?_ (by simp)
      (fun _ _ _ _ hu hv => by rw [mul_add]; exact Submodule.add_mem _ hu hv)
      (fun c _ _ hu => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu) hy
    rintro _ ⟨β, rfl⟩
    rw [show soOddElemMonomial k α * soOddElemMonomial k β = soOddElemMonomial k (α + β) by
      ext z; simp only [soOddElemMonomial, ContinuousMap.mul_apply, ContinuousMap.coe_prod, Finset.prod_apply,
        ContinuousMap.pow_apply, Pi.add_apply, pow_add, Finset.prod_mul_distrib]]
    exact Submodule.subset_span ⟨α + β, rfl⟩
  one_mem' := by rw [show (1 : C(soOddElemRange k, ℂ)) = soOddElemMonomial k 0 by ext z; simp [soOddElemMonomial]]; exact Submodule.subset_span ⟨0, rfl⟩
  add_mem' := Submodule.add_mem _; zero_mem' := Submodule.zero_mem _
  algebraMap_mem' c := by rw [show (algebraMap ℂ C(soOddElemRange k, ℂ)) c = c • soOddElemMonomial k 0 by ext z; simp [soOddElemMonomial]]; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩)
  star_mem' {x} hx := by
    refine Submodule.span_induction (p := fun x _ => star x ∈ soOddElemPolySubmodule k) ?_ (by simp)
      (fun _ _ _ _ hu hv => by rw [star_add]; exact Submodule.add_mem _ hu hv)
      (fun c _ _ hu => by rw [star_smul]; exact Submodule.smul_mem _ (star c) hu) hx
    rintro _ ⟨α, rfl⟩
    rw [show star (soOddElemMonomial k α) = soOddElemMonomial k α by
      ext ⟨z, g, rfl⟩; simp only [soOddElemMonomial, soOddElemCoord, soOddElemMap, ContinuousMap.star_apply,
        ContinuousMap.coe_prod, Finset.prod_apply, ContinuousMap.pow_apply, ContinuousMap.coe_mk, star_prod, star_pow, soOddElemSymm_star]]
    exact Submodule.subset_span ⟨α, rfl⟩

/-- **Stone–Weierstrass Uniform Approximation by Elementary Symmetric Polynomials on `CompactSO (2 * k + 1)`.** -/
theorem soOdd_class_function_uniform_approx_by_elemSymm (k : ℕ) (f : CompactSO (2 * k + 1) → ℂ)
    (hcont : Continuous f) (hclass : ∀ g h, f (h * g * h⁻¹) = f g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (Fin k → ℕ)) (c : (Fin k → ℕ) → ℂ),
      ∀ g : CompactSO (2 * k + 1), ‖f g - ∑ α ∈ S, c α * ∏ r : Fin k, (soOddElemSymm k r g) ^ (α r)‖ < ε := by
  let π : CompactSO (2 * k + 1) → soOddElemRange k := fun g => ⟨soOddElemMap k g, ⟨g, rfl⟩⟩
  have hπ_cont : Continuous π := (continuous_pi (continuous_soOddElemSymm k)).subtype_mk _
  have hπ_quot : Topology.IsQuotientMap π := hπ_cont.isClosedMap.isQuotientMap hπ_cont fun z => ⟨z.2.choose, Subtype.ext z.2.choose_spec⟩
  let fbar : soOddElemRange k → ℂ := fun z => f z.2.choose
  have hfbar_comp : ∀ g : CompactSO (2 * k + 1), fbar (π g) = f g := fun g => by
    obtain ⟨h, hh⟩ := (soOdd_conj_iff_charpoly_eq k g (π g).2.choose).mpr
      ((soOddElemSymm_eq_iff_charpoly_eq k g (π g).2.choose).mp fun r => (congrFun (π g).2.choose_spec r).symm)
    change f (π g).2.choose = f g; rw [← hh, hclass]
  let F : C(soOddElemRange k, ℂ) := ⟨fbar, hπ_quot.continuous_iff.mpr (by simpa [Function.comp_def, hfbar_comp] using hcont)⟩
  have hsep : (soOddElemPolyStarSubalgebra k).SeparatesPoints := fun x y hxy => by
    obtain ⟨r, hr⟩ := Function.ne_iff.mp (fun h => hxy (Subtype.ext h))
    refine ⟨soOddElemCoord k r, ⟨soOddElemCoord k r, ?_, rfl⟩, hr⟩; show soOddElemCoord k r ∈ soOddElemPolySubmodule k
    rw [show soOddElemCoord k r = soOddElemMonomial k (Pi.single r 1) by
      ext z; simp only [soOddElemMonomial, ContinuousMap.coe_prod, Finset.prod_apply, ContinuousMap.pow_apply]
      rw [Finset.prod_eq_single r (fun j _ hjr => by simp [Pi.single_eq_of_ne hjr]) (fun h => (h (Finset.mem_univ _)).elim)]; simp]
    exact Submodule.subset_span ⟨Pi.single r 1, rfl⟩
  obtain ⟨q, hq_mem, hq_dist⟩ := Metric.mem_closure_iff.mp (show F ∈ (soOddElemPolyStarSubalgebra k).topologicalClosure from
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints (soOddElemPolyStarSubalgebra k) hsep).symm ▸ trivial) ε hε
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (show q ∈ soOddElemPolySubmodule k from hq_mem)
  refine ⟨c.support, fun α => c α, fun g => ?_⟩
  rw [show (∑ α ∈ c.support, c α * ∏ r : Fin k, (soOddElemSymm k r g) ^ (α r)) = q (π g) by
      simpa [Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul,
        soOddElemMonomial, soOddElemCoord, soOddElemMap, π] using congrArg (fun φ : C(soOddElemRange k, ℂ) => φ (π g)) hc,
    ← hfbar_comp g]
  exact lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm (F - q) (π g)) (by rwa [← dist_eq_norm])

/-! ### 2. All-Rank Jacobi–Trudi `SO(2k + 1)` Class Characters and Weyl Numerator Identity -/

/-- Complete homogeneous symmetric eigenvalue functions `h_r(g)` on `CompactSO (2 * k + 1)`. -/
def soOddCompleteHomog (k : ℕ) (g : CompactSO (2 * k + 1)) : ℕ → ℂ
  | 0 => 1
  | r + 1 => ∑ j : Fin (r + 1), (-1 : ℂ) ^ j.1 * soOddElemSymmNat k g (j.1 + 1) * soOddCompleteHomog k g (r - j.1)
def soOddCompleteHomogInt (k : ℕ) (g : CompactSO (2 * k + 1)) (m : ℤ) : ℂ := if 0 ≤ m then soOddCompleteHomog k g m.toNat else 0
private lemma soOddCompleteHomog_conj (k : ℕ) (h g : CompactSO (2 * k + 1)) : ∀ r : ℕ, soOddCompleteHomog k (h * g * h⁻¹) r = soOddCompleteHomog k g r
  | 0 => by simp [soOddCompleteHomog]
  | r + 1 => by simp only [soOddCompleteHomog, soOddElemSymmNat_conj]; exact Finset.sum_congr rfl fun (j : Fin (r + 1)) _ => by rw [soOddCompleteHomog_conj k h g (r - j.1)]
private lemma continuous_soOddCompleteHomog (k : ℕ) : ∀ r : ℕ, Continuous (fun g : CompactSO (2 * k + 1) => soOddCompleteHomog k g r)
  | 0 => by simp [soOddCompleteHomog]; exact continuous_const
  | r + 1 => by simp only [soOddCompleteHomog]; exact continuous_finsetSum _ fun (j : Fin (r + 1)) _ => (continuous_const.mul (continuous_soOddElemSymmNat k (j.1 + 1))).mul (continuous_soOddCompleteHomog k (r - j.1))

private lemma soOddCompleteHomog_recurrence (k : ℕ) (g : CompactSO (2 * k + 1)) (r : ℕ) :
    ∑ m ∈ Finset.range (2 * k + 2), (-1 : ℂ) ^ m * soOddElemSymmNat k g m * soOddCompleteHomogInt k g ((r + 1 : ℤ) - (m : ℤ)) = 0 := by
  let term : ℕ → ℂ := fun m => (-1 : ℂ) ^ m * soOddElemSymmNat k g m * soOddCompleteHomogInt k g ((r + 1 : ℤ) - (m : ℤ))
  let M : ℕ := max (2 * k + 1) (r + 1)
  have hsum_eq : ∑ m ∈ Finset.range (2 * k + 2), term m = ∑ m ∈ Finset.range (r + 2), term m :=
    (Finset.sum_subset (Finset.range_mono (by omega : 2 * k + 2 ≤ M + 1)) fun m _ hnot => by
      have : 2 * k + 1 < m := by simp only [Finset.mem_range, not_lt] at hnot; omega
      simp [term, soOddElemSymmNat, show ¬ m ≤ 2 * k + 1 by omega]).trans
    (Finset.sum_subset (Finset.range_mono (by omega : r + 2 ≤ M + 1)) fun m _ hnot => by
      have : r + 1 < m := by simp only [Finset.mem_range, not_lt] at hnot; omega
      unfold term soOddCompleteHomogInt; rw [if_neg (by omega), mul_zero]).symm
  change ∑ m ∈ Finset.range (2 * k + 2), term m = 0; rw [hsum_eq, Finset.sum_range_succ']
  have he0 : soOddElemSymmNat k g 0 = 1 := by
    simp only [soOddElemSymmNat, Nat.zero_le, ↓reduceIte, pow_zero, one_mul, Nat.sub_zero]
    have hm := (Matrix.charpoly_monic g.1.1).leadingCoeff
    rw [Polynomial.leadingCoeff, show g.1.1.charpoly.natDegree = 2 * k + 1 by simp [Matrix.charpoly_natDegree_eq_dim]] at hm
    simp [hm]
  rw [show term 0 = soOddCompleteHomog k g (r + 1) by unfold term soOddCompleteHomogInt; rw [if_pos (by omega), he0]; simp,
    ← Fin.sum_univ_eq_sum_range,
    show (∑ j : Fin (r + 1), term (j.1 + 1)) = -soOddCompleteHomog k g (r + 1) by
      rw [soOddCompleteHomog, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by
        unfold term soOddCompleteHomogInt; rw [if_pos (by omega), show ((r + 1 : ℤ) - ((j.1 + 1 : ℕ) : ℤ)).toNat = r - j.1 by omega, pow_succ]; ring,
    neg_add_cancel]

/-- **All-Rank Jacobi–Trudi `SO(2k + 1)` Class Character** (Fulton–Harris Theorem 24.28):
`det_{0 ≤ i, j < k} (h_{lam_i - i + j}(g) - h_{lam_i - i - j - 2}(g))`. -/
def soOddClassChar (k : ℕ) (lam : Fin k → ℕ) (g : CompactSO (2 * k + 1)) : ℂ :=
  (Matrix.of fun i j : Fin k =>
    soOddCompleteHomogInt k g ((lam i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)) -
    soOddCompleteHomogInt k g ((lam i : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) - 2)).det

theorem soOddClassChar_conj (k : ℕ) (lam : Fin k → ℕ) (h g : CompactSO (2 * k + 1)) :
    soOddClassChar k lam (h * g * h⁻¹) = soOddClassChar k lam g := by
  unfold soOddClassChar; congr 1; ext i j; simp only [Matrix.of_apply, soOddCompleteHomogInt, soOddCompleteHomog_conj]

theorem continuous_soOddClassChar (k : ℕ) (lam : Fin k → ℕ) : Continuous (soOddClassChar k lam) := by
  have hcInt (m : ℤ) : Continuous (fun g : CompactSO (2 * k + 1) => soOddCompleteHomogInt k g m) :=
    if hm : 0 ≤ m then by simp only [soOddCompleteHomogInt, hm, ↓reduceIte]; exact continuous_soOddCompleteHomog k m.toNat
    else by simp only [soOddCompleteHomogInt, hm, ↓reduceIte]; exact continuous_const
  unfold soOddClassChar; simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact continuous_finsetSum _ fun σ _ => continuous_const.mul <| continuous_finsetProd _ fun j _ => (hcInt _).sub (hcInt _)

theorem soOddClassChar_zero (k : ℕ) (g : CompactSO (2 * k + 1)) : soOddClassChar k 0 g = 1 := by
  unfold soOddClassChar
  have hut : (Matrix.of fun i j : Fin k => soOddCompleteHomogInt k g (((0 : Fin k → ℕ) i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)) -
      soOddCompleteHomogInt k g (((0 : Fin k → ℕ) i : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) - 2)).BlockTriangular id := fun i j hij => by
    change soOddCompleteHomogInt k g _ - soOddCompleteHomogInt k g _ = 0; have : j.1 < i.1 := hij
    simp only [Pi.zero_apply, Nat.cast_zero, soOddCompleteHomogInt,
      if_neg (by omega : ¬ (0 : ℤ) ≤ 0 - (i.1 : ℤ) + (j.1 : ℤ)),
      if_neg (by omega : ¬ (0 : ℤ) ≤ 0 - (i.1 : ℤ) - (j.1 : ℤ) - 2), sub_self]
  rw [Matrix.det_of_isUpperTriangular hut]
  exact Finset.prod_eq_one fun i _ => by
    simp only [Matrix.of_apply, Pi.zero_apply, Nat.cast_zero, soOddCompleteHomogInt,
      show (0 : ℤ) - (i.1 : ℤ) + (i.1 : ℤ) = 0 by ring, le_refl, ↓reduceIte, Int.toNat_zero,
      soOddCompleteHomog, if_neg (by omega : ¬ (0 : ℤ) ≤ 0 - (i.1 : ℤ) - (i.1 : ℤ) - 2), sub_zero]

/-- **All-Rank Weyl Numerator Identity for `soOddClassChar`:**
`soOddWeylDenom k θ * soOddClassChar k lam (soOddTorus k θ) = soOddWeylAlt k (fun i => lam i + soOddRhoWeight k i) θ`. -/
theorem soOddWeylDenom_mul_soOddClassChar (k : ℕ) (lam : Fin k → ℕ) (θ : Fin k → ℝ) :
    soOddWeylDenom k θ * soOddClassChar k lam (soOddTorus k θ) =
      soOddWeylAlt k (fun i => lam i + soOddRhoWeight k i) θ := by
  by_cases hk : k = 0
  · subst hk; simp [soOddWeylDenom, soOddWeylAlt, spAlt, soOddClassChar, signedPermSign]
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
  let x := soOddEigVal k θ; let g := soOddTorus k θ
  let Tfull : Finset (SOOddEigIdx k) := (Finset.univ : Finset (Fin k)).image (Sum.inl ∘ Sum.inl) ∪ (Finset.univ : Finset (Fin k)).image (Sum.inl ∘ Sum.inr)
  let Tr (r : Fin k) : Finset (SOOddEigIdx k) := (Finset.univ.erase r).image (Sum.inl ∘ Sum.inl) ∪ (Finset.univ.erase r).image (Sum.inl ∘ Sum.inr)
  let f (p : ℕ) : ℂ := soFinsetElemSymm Tfull x p
  let e' (r : Fin k) (p : ℕ) : ℂ := soFinsetElemSymm (Tr r) x p
  have hTfull_card : Tfull.card = 2 * k := by
    have hd : Disjoint ((Finset.univ : Finset (Fin k)).image (Sum.inl ∘ Sum.inl : Fin k → SOOddEigIdx k)) ((Finset.univ : Finset (Fin k)).image (Sum.inl ∘ Sum.inr)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => by obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ (Sum.inl_injective.comp Sum.inl_injective),
      Finset.card_image_of_injective _ (Sum.inl_injective.comp Sum.inr_injective), Finset.card_univ, Fintype.card_fin, two_mul]
  have hTr_card (r : Fin k) : (Tr r).card = 2 * (k - 1) := by
    have hd : Disjoint ((Finset.univ.erase r).image (Sum.inl ∘ Sum.inl : Fin k → SOOddEigIdx k)) ((Finset.univ.erase r).image (Sum.inl ∘ Sum.inr)) :=
      Finset.disjoint_left.mpr fun _ h1 h2 => by obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
    rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ (Sum.inl_injective.comp Sum.inl_injective),
      Finset.card_image_of_injective _ (Sum.inl_injective.comp Sum.inr_injective), Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin, two_mul]
  have hf_rel (p : ℕ) : soOddElemSymmNat k g (p + 1) = f (p + 1) + f p := by
    have hnot : (Sum.inr () : SOOddEigIdx k) ∉ Tfull := by simp [Tfull]
    have huniv : insert (Sum.inr () : SOOddEigIdx k) Tfull = Finset.univ := by ext a; rcases a with (i | i) | u <;> simp [Tfull]
    rw [soOddElemSymmNat_torus, ← huniv, soFinsetElemSymm_insert hnot]; simp [f, x, soOddEigVal]
  have he'_rel (r : Fin k) (p : ℕ) : f (p + 2) = e' r (p + 2) + (eSO 1 (θ r) + eSO (-1) (θ r)) * e' r (p + 1) + e' r p := by
    have hinl : (Sum.inl (Sum.inl r) : SOOddEigIdx k) ∉ Tr r := by simp [Tr]
    have hinr : (Sum.inl (Sum.inr r) : SOOddEigIdx k) ∉ insert (Sum.inl (Sum.inl r)) (Tr r) := by simp [Tr]
    have hT : insert (Sum.inl (Sum.inr r)) (insert (Sum.inl (Sum.inl r)) (Tr r)) = Tfull := by
      ext a; rcases a with (i | i) | u
      · by_cases h : i = r <;> simp [Tfull, Tr, h]
      · by_cases h : i = r <;> simp [Tfull, Tr, h]
      · simp [Tfull, Tr]
    have hprod : eSO (-1) (θ r) * eSO 1 (θ r) = 1 := by rw [eSO_mul]; simp [eSO]
    rw [show f (p + 2) = soFinsetElemSymm (insert (Sum.inl (Sum.inr r)) (insert (Sum.inl (Sum.inl r)) (Tr r))) x (p + 2) by rw [hT],
      soFinsetElemSymm_insert hinr, soFinsetElemSymm_insert hinl, soFinsetElemSymm_insert hinl]
    unfold e'; simp only [x, soOddEigVal]; linear_combination soFinsetElemSymm (Tr r) x p * hprod
  have he'_rel1 (r : Fin k) : f 1 = e' r 1 + (eSO 1 (θ r) + eSO (-1) (θ r)) := by
    have hinl : (Sum.inl (Sum.inl r) : SOOddEigIdx k) ∉ Tr r := by simp [Tr]
    have hinr : (Sum.inl (Sum.inr r) : SOOddEigIdx k) ∉ insert (Sum.inl (Sum.inl r)) (Tr r) := by simp [Tr]
    have hT : insert (Sum.inl (Sum.inr r)) (insert (Sum.inl (Sum.inl r)) (Tr r)) = Tfull := by
      ext a; rcases a with (i | i) | u
      · by_cases h : i = r <;> simp [Tfull, Tr, h]
      · by_cases h : i = r <;> simp [Tfull, Tr, h]
      · simp [Tfull, Tr]
    rw [show f 1 = soFinsetElemSymm (insert (Sum.inl (Sum.inr r)) (insert (Sum.inl (Sum.inl r)) (Tr r))) x 1 by rw [hT],
      soFinsetElemSymm_insert hinr, soFinsetElemSymm_insert hinl]
    simp [e', soFinsetElemSymm, x, soOddEigVal]; ring
  let hDiff (m : ℤ) : ℂ := soOddCompleteHomogInt k g m - soOddCompleteHomogInt k g (m - 2)
  let S (m : ℕ) : ℂ := ∑ p ∈ Finset.range (2 * k + 1), (-1 : ℂ) ^ p * f p * soOddCompleteHomogInt k g ((m : ℤ) - (p : ℤ))
  have hS_step (m : ℕ) : S (m + 1) - S m = 0 := by
    have hf0 : f (2 * k + 1) = 0 := by simp [f, soFinsetElemSymm, Finset.powersetCard_eq_empty.mpr (show Tfull.card < 2 * k + 1 by omega)]
    have h1 : S (m + 1) = ∑ q ∈ Finset.range (2 * k + 2), (-1 : ℂ) ^ q * f q * soOddCompleteHomogInt k g ((m + 1 : ℤ) - (q : ℤ)) := by
      rw [Finset.sum_range_succ, hf0]; simp [S]
    have h2 : -S m = ∑ q ∈ Finset.range (2 * k + 2), if q = 0 then 0 else (-1 : ℂ) ^ q * f (q - 1) * soOddCompleteHomogInt k g ((m + 1 : ℤ) - (q : ℤ)) := by
      rw [Finset.sum_range_succ']; simp only [↓reduceIte, add_zero, Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false, S, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun p _ => by rw [show (m + 1 : ℤ) - ((p + 1 : ℕ) : ℤ) = (m : ℤ) - (p : ℤ) by push_cast; ring, pow_succ]; ring
    rw [sub_eq_add_neg, h1, h2, ← Finset.sum_add_distrib]
    convert soOddCompleteHomog_recurrence k g m using 1; refine Finset.sum_congr rfl fun q _ => ?_
    cases q with
    | zero => have he0 : soOddElemSymmNat k g 0 = 1 := by rw [soOddElemSymmNat_torus]; simp [soFinsetElemSymm]
              simp [he0, f, soFinsetElemSymm]
    | succ q => simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel, hf_rel]; ring
  have hA_val (r : Fin k) : ∀ n : ℕ, (eSO 1 (θ r / 2) - eSO (-1) (θ r / 2)) *
      (∑ p ∈ Finset.range (2 * k - 1), (-1 : ℂ) ^ p * e' r p * hDiff ((n : ℤ) - (p : ℤ))) =
      eSO (2 * (n : ℤ) + 1) (θ r / 2) - eSO (-(2 * (n : ℤ) + 1)) (θ r / 2) := by
    let A (n : ℕ) : ℂ := ∑ p ∈ Finset.range (2 * k - 1), (-1 : ℂ) ^ p * e' r p * hDiff ((n : ℤ) - (p : ℤ))
    have hA0 : A 0 = 1 := by
      rw [show A 0 = ∑ p ∈ Finset.range (2 * k - 1), if p = 0 then (1 : ℂ) else 0 from Finset.sum_congr rfl fun p _ => by
        by_cases hp : p = 0
        · subst hp; simp [e', soFinsetElemSymm, hDiff, soOddCompleteHomogInt, soOddCompleteHomog]
        · simp only [hDiff, soOddCompleteHomogInt, Nat.cast_zero,
            if_neg (by omega : ¬ (0 : ℤ) ≤ 0 - (p : ℤ)),
            if_neg (by omega : ¬ (0 : ℤ) ≤ 0 - (p : ℤ) - 2), sub_self, mul_zero, hp, ↓reduceIte]]
      simp [show 0 < 2 * k - 1 by omega]
    have hA1 : A 1 = 1 + eSO 1 (θ r) + eSO (-1) (θ r) := by
      have hh1 : soOddCompleteHomog k g 1 = 1 + e' r 1 + (eSO 1 (θ r) + eSO (-1) (θ r)) := by
        unfold soOddCompleteHomog; rw [Fin.sum_univ_one]
        simp only [Fin.val_zero, pow_zero, one_mul, Nat.sub_self, zero_add, soOddCompleteHomog, mul_one]
        rw [hf_rel 0, he'_rel1 r]; simp [f, soFinsetElemSymm]; ring
      by_cases hk2 : k = 1
      · subst hk2; have he'1 : e' r 1 = 0 := by simp [e', soFinsetElemSymm, Finset.powersetCard_eq_empty.mpr (show (Tr r).card < 1 by rw [hTr_card]; omega)]
        dsimp only [A]; rw [show 2 * 1 - 1 = 1 by rfl, Finset.sum_range_one]
        simp only [pow_zero, one_mul, Nat.cast_zero, sub_zero, Nat.cast_one,
          hDiff, soOddCompleteHomogInt, zero_le_one, ↓reduceIte, Int.toNat_one,
          show ¬ (0 : ℤ) ≤ (1 : ℤ) - 2 by norm_num, sub_zero, hh1, he'1]
        simp [e', soFinsetElemSymm]; ring
      · have hrange : 2 * k - 1 = (2 * k - 3) + 1 + 1 := by omega
        dsimp only [A]
        rw [hrange, Finset.sum_range_succ', Finset.sum_range_succ',
          Finset.sum_eq_zero (fun p _ => by
            simp only [hDiff, soOddCompleteHomogInt, Nat.cast_one,
              if_neg (by omega : ¬ (0 : ℤ) ≤ 1 - ((p + 1 + 1 : ℕ) : ℤ)),
              if_neg (by omega : ¬ (0 : ℤ) ≤ 1 - ((p + 1 + 1 : ℕ) : ℤ) - 2), sub_self, mul_zero])]
        simp only [zero_add, pow_zero, one_mul, pow_one, neg_mul, Nat.cast_zero, sub_zero, Nat.cast_one, sub_self,
          e', soFinsetElemSymm, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty,
          hDiff, soOddCompleteHomogInt, zero_le_one, le_refl, ↓reduceIte, Int.toNat_one, Int.toNat_zero,
          show ¬ (0 : ℤ) ≤ (1 : ℤ) - 2 by norm_num, show ¬ (0 : ℤ) ≤ (0 : ℤ) - 2 by norm_num, sub_zero, soOddCompleteHomog, hh1]
        ring
    have hA_rec (n : ℕ) : A (n + 2) - (eSO 1 (θ r) + eSO (-1) (θ r)) * A (n + 1) + A n = 0 := by
      have he'0 (p : ℕ) (hp : 2 * k - 2 < p) : e' r p = 0 := by
        simp [e', soFinsetElemSymm, Finset.powersetCard_eq_empty.mpr (show (Tr r).card < p by rw [hTr_card]; omega)]
      have h1 : A (n + 2) = ∑ p ∈ Finset.range (2 * k + 1), (-1 : ℂ) ^ p * e' r p * hDiff ((n + 2 : ℤ) - (p : ℤ)) := by
        rw [show 2 * k + 1 = (2 * k - 1) + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ, he'0 _ (by omega), he'0 _ (by omega)]
        simp only [A, mul_zero, zero_mul, add_zero, Nat.cast_add, Nat.cast_ofNat]
      have h2 : -(eSO 1 (θ r) + eSO (-1) (θ r)) * A (n + 1) = ∑ p ∈ Finset.range (2 * k + 1), if p = 0 then 0 else (-1 : ℂ) ^ p * ((eSO 1 (θ r) + eSO (-1) (θ r)) * e' r (p - 1)) * hDiff ((n + 2 : ℤ) - (p : ℤ)) := by
        rw [Finset.sum_range_succ']; simp only [↓reduceIte, add_zero, Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        rw [show 2 * k = (2 * k - 1) + 1 by omega, Finset.sum_range_succ, he'0 (2 * k - 1) (by omega), mul_zero, mul_zero, zero_mul, add_zero, Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => by rw [show ((n + 1 : ℕ) : ℤ) - (p : ℤ) = (n + 2 : ℤ) - ((p + 1 : ℕ) : ℤ) by push_cast; ring, pow_succ]; ring
      have h3 : A n = ∑ p ∈ Finset.range (2 * k + 1), if p < 2 then 0 else (-1 : ℂ) ^ p * e' r (p - 2) * hDiff ((n + 2 : ℤ) - (p : ℤ)) := by
        rw [Finset.sum_range_succ', show 2 * k = (2 * k - 1) + 1 by omega, Finset.sum_range_succ']
        simp only [zero_add, Nat.zero_lt_two, Nat.one_lt_two, ↓reduceIte, add_zero, A]
        exact Finset.sum_congr rfl fun p _ => by rw [if_neg (by omega), show p + 1 + 1 - 2 = p by omega, show (n + 2 : ℤ) - ((p + 1 + 1 : ℕ) : ℤ) = (n : ℤ) - (p : ℤ) by push_cast; ring, pow_succ, pow_succ]; ring
      have hSn : S (n + 2) - S n = 0 := by linear_combination hS_step (n + 1) + hS_step n
      rw [show A (n + 2) - (eSO 1 (θ r) + eSO (-1) (θ r)) * A (n + 1) + A n = A (n + 2) + (-(eSO 1 (θ r) + eSO (-1) (θ r)) * A (n + 1)) + A n by ring,
        h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      have hSn_eq : ∑ p ∈ Finset.range (2 * k + 1), (-1 : ℂ) ^ p * f p * hDiff ((n + 2 : ℤ) - (p : ℤ)) = S (n + 2) - S n := by
        simp only [S, hDiff, mul_sub, Finset.sum_sub_distrib]; congr 1
        exact Finset.sum_congr rfl fun p _ => by congr 2; ring
      trans (S (n + 2) - S n); swap; exact hSn
      rw [← hSn_eq]; refine Finset.sum_congr rfl fun p _ => ?_
      cases p with
      | zero => simp [f, e', soFinsetElemSymm]
      | succ p => cases p with
        | zero =>
          have hrel1 := he'_rel1 r
          simp only [zero_add, one_ne_zero, ↓reduceIte, Nat.one_lt_two, Nat.sub_self, pow_one, add_zero]
          rw [hrel1]; simp [e', soFinsetElemSymm]; ring
        | succ p =>
          have hrel := he'_rel r p
          simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, show ¬(p + 1 + 1 < 2) by omega,
            show p + 1 + 1 - 1 = p + 1 by omega, show p + 1 + 1 - 2 = p by omega]
          rw [hrel]; ring
    have he2 (m : ℤ) : eSO m (θ r) = eSO (2 * m) (θ r / 2) := by unfold eSO; congr 1; push_cast; ring
    intro n; induction n using Nat.strong_induction_on with | h n ih =>
    cases n with
    | zero => rw [show ∑ p ∈ Finset.range (2 * k - 1), _ = A 0 from rfl, hA0]; simp
    | succ n => cases n with
      | zero =>
        rw [show ∑ p ∈ Finset.range (2 * k - 1), _ = A 1 from rfl, hA1, he2 1, he2 (-1)]
        have ha := eSO_mul 1 2 (θ r / 2); have hb := eSO_mul 1 (-2) (θ r / 2); have hc := eSO_mul (-1) 2 (θ r / 2); have hd := eSO_mul (-1) (-2) (θ r / 2)
        norm_num at ha hb hc hd ⊢; linear_combination ha + hb - hc - hd
      | succ n =>
        have h1 := ih (n + 1) (by omega); have h0 := ih n (by omega)
        have hstep : (eSO 2 (θ r / 2) + eSO (-2) (θ r / 2)) * (eSO (2 * (n + 1 : ℕ) + 1) (θ r / 2) - eSO (-(2 * (n + 1 : ℕ) + 1 : ℤ)) (θ r / 2)) -
            (eSO (2 * (n : ℕ) + 1) (θ r / 2) - eSO (-(2 * (n : ℕ) + 1 : ℤ)) (θ r / 2)) =
            eSO (2 * (n + 2 : ℕ) + 1) (θ r / 2) - eSO (-(2 * (n + 2 : ℕ) + 1 : ℤ)) (θ r / 2) := by
          have ha := eSO_mul 2 (2 * (n + 1 : ℕ) + 1) (θ r / 2); have hb := eSO_mul 2 (-(2 * (n + 1 : ℕ) + 1 : ℤ)) (θ r / 2)
          have hc := eSO_mul (-2) (2 * (n + 1 : ℕ) + 1) (θ r / 2); have hd := eSO_mul (-2) (-(2 * (n + 1 : ℕ) + 1 : ℤ)) (θ r / 2)
          rw [show (2 : ℤ) + (2 * (n + 1 : ℕ) + 1) = 2 * ((n + 2 : ℕ) : ℤ) + 1 by push_cast; ring] at ha
          rw [show (2 : ℤ) + -(2 * (n + 1 : ℕ) + 1 : ℤ) = -(2 * (n : ℕ) + 1 : ℤ) by push_cast; ring] at hb
          rw [show (-2 : ℤ) + (2 * (n + 1 : ℕ) + 1) = 2 * (n : ℕ) + 1 by push_cast; ring] at hc
          rw [show (-2 : ℤ) + -(2 * (n + 1 : ℕ) + 1 : ℤ) = -(2 * ((n + 2 : ℕ) : ℤ) + 1) by push_cast; ring] at hd
          linear_combination ha - hb + hc - hd
        change (eSO 1 (θ r / 2) - eSO (-1) (θ r / 2)) * A (n + 2) = _
        have hrec := hA_rec n; rw [he2 1, he2 (-1)] at hrec; norm_num at hrec
        linear_combination (eSO 1 (θ r / 2) - eSO (-1) (θ r / 2)) * hrec + (eSO 2 (θ r / 2) + eSO (-2) (θ r / 2)) * h1 - h0 + hstep
  let U : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun a b => if a.1 = b.1 then 1 else if a.1 + 2 = b.1 then -1 else 0
  have hU_det : U.det = 1 := by
    have hut : U.BlockTriangular id := fun i j hij => by have : j.1 < i.1 := hij; simp [U, show i.1 ≠ j.1 by omega, show i.1 + 2 ≠ j.1 by omega]
    rw [Matrix.det_of_isUpperTriangular hut]; exact Finset.prod_eq_one fun i _ => by simp [U]
  let E : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun j r => (-1 : ℂ) ^ (k - 1 - j.1) * e' r (k - 1 - j.1) * (eSO 1 (θ r / 2) - eSO (-1) (θ r / 2))
  have hMmulE (μ : Fin k → ℕ) : ((Matrix.of fun i j : Fin k => soOddCompleteHomogInt k g ((μ i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)) -
      soOddCompleteHomogInt k g ((μ i : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) - 2)) * (U * E)).det =
      soOddWeylAlt k (fun i => μ i + soOddRhoWeight k i) θ := by
    let M2 : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => soOddCompleteHomogInt k g ((μ i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)) - soOddCompleteHomogInt k g ((μ i : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) - 2)
    let M1 : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => if j.1 = 0 then hDiff ((μ i : ℤ) - (i.1 : ℤ)) else hDiff ((μ i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)) + hDiff ((μ i : ℤ) - (i.1 : ℤ) - (j.1 : ℤ))
    have hM2U : M2 * U = M1 := by
      ext i j; rw [Matrix.mul_apply]
      by_cases hj0 : j.1 = 0
      · rw [Finset.sum_eq_single j (fun a _ ha => by simp [U, show a.1 ≠ j.1 from fun h => ha (Fin.ext h), show a.1 + 2 ≠ j.1 by omega]) (fun h => (h (Finset.mem_univ _)).elim)]
        simp [U, M2, M1, hj0, hDiff]
      · by_cases hj1 : j.1 = 1
        · rw [Finset.sum_eq_single j (fun a _ ha => by simp [U, show a.1 ≠ j.1 from fun h => ha (Fin.ext h), show a.1 + 2 ≠ j.1 by omega]) (fun h => (h (Finset.mem_univ _)).elim)]
          simp only [U, ↓reduceIte, mul_one, M2, M1, Matrix.of_apply, hj1, one_ne_zero, hDiff, Nat.cast_one]
          rw [show (μ i : ℤ) - (i.1 : ℤ) + 1 - 2 = (μ i : ℤ) - (i.1 : ℤ) - 1 by ring]; ring
        · let jm2 : Fin k := ⟨j.1 - 2, by omega⟩
          have hne : j ≠ jm2 := fun h => by have := congrArg Fin.val h; dsimp [jm2] at this; omega
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ jm2⟩),
            Finset.sum_eq_zero (fun a ha => by
              have ha1 : a.1 ≠ j.1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Fin.ext h)
              have ha2 : a.1 + 2 ≠ j.1 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext (by dsimp [jm2]; omega))
              simp [U, ha1, ha2]), add_zero]
          simp only [U, ↓reduceIte, mul_one, show jm2.1 ≠ j.1 by dsimp [jm2]; omega, show jm2.1 + 2 = j.1 by dsimp [jm2]; omega, mul_neg_one, M2, M1, Matrix.of_apply, hj0, hDiff, jm2]
          rw [show (μ i : ℤ) - (i.1 : ℤ) + ((j.1 - 2 : ℕ) : ℤ) = (μ i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ) - 2 by omega,
            show (μ i : ℤ) - (i.1 : ℤ) - ((j.1 - 2 : ℕ) : ℤ) - 2 = (μ i : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) by omega]; ring
    have hprod : M1 * E = Matrix.of fun i r : Fin k => eSO (2 * ((μ i + soOddRhoWeight k i : ℕ) : ℤ) + 1) (θ r / 2) - eSO (-(2 * ((μ i + soOddRhoWeight k i : ℕ) : ℤ) + 1)) (θ r / 2) := by
      ext i r; simp only [Matrix.mul_apply, Matrix.of_apply, E, M1]; rw [← hA_val r (μ i + soOddRhoWeight k i), Finset.mul_sum]
      have hpal (j : Fin k) : (-1 : ℂ) ^ (k - 1 + j.1) * e' r (k - 1 + j.1) = (-1 : ℂ) ^ (k - 1 - j.1) * e' r (k - 1 - j.1) := by
        have h1 : (-1 : ℂ) ^ (k - 1 + j.1) = (-1 : ℂ) ^ (k - 1 - j.1) := by rw [show k - 1 + j.1 = (k - 1 - j.1) + 2 * j.1 by omega, pow_add, pow_mul]; norm_num
        have h2 : e' r (k - 1 + j.1) = e' r (k - 1 - j.1) := by
          have hp := soFinsetElemSymm_pair_palin (Finset.univ.erase r) θ (k - 1 - j.1) (by rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]; omega)
          rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin, show 2 * (k - 1) - (k - 1 - j.1) = k - 1 + j.1 by omega] at hp; exact hp
        rw [h1, h2]
      let q (p : ℕ) : ℂ := (eSO 1 (θ r / 2) - eSO (-1) (θ r / 2)) * ((-1 : ℂ) ^ p * e' r p * hDiff (((μ i + soOddRhoWeight k i : ℕ) : ℤ) - (p : ℤ)))
      change _ = ∑ p ∈ Finset.range (2 * k - 1), q p
      have hsplit : ∑ p ∈ Finset.range (2 * k - 1), q p = q (k - 1) + ∑ j ∈ (Finset.univ : Finset (Fin k)).erase ⟨0, hk1⟩, (q (k - 1 - j.1) + q (k - 1 + j.1)) := by
        rw [show 2 * k - 1 = ((k - 1) + 1) + (k - 1) by omega, Finset.sum_range_add, Finset.sum_range_succ, add_comm _ (q (k - 1)), add_assoc]; congr 1
        rw [Finset.sum_add_distrib]; congr 1
        · refine Finset.sum_bij (fun p _ => ⟨k - 1 - p, by omega⟩) (fun p hp => Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff]; rw [Finset.mem_range] at hp; omega, Finset.mem_univ _⟩)
            (fun p₁ hp₁ p₂ hp₂ h => by rw [Finset.mem_range] at hp₁ hp₂; have := congrArg Fin.val h; dsimp at this; omega)
            (fun j hj => ⟨k - 1 - j.1, Finset.mem_range.mpr (by have : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h); omega), Fin.ext (by dsimp; omega)⟩)
            (fun p hp => by rw [Finset.mem_range] at hp; dsimp; rw [show k - 1 - (k - 1 - p) = p by omega])
        · refine Finset.sum_bij (fun p hp => ⟨p + 1, by rw [Finset.mem_range] at hp; omega⟩) (fun p _ => Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩)
            (fun _ _ _ _ h => by have := congrArg Fin.val h; dsimp at this; omega)
            (fun j hj => ⟨j.1 - 1, Finset.mem_range.mpr (by have : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h); omega), Fin.ext (by have : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h); dsimp; omega)⟩)
            (fun p _ => by dsimp; rw [show k - 1 + 1 + p = k - 1 + (p + 1) by omega])
      rw [hsplit, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hk1⟩ : Fin k))]; congr 1
      · simp only [↓reduceIte, Nat.sub_zero, q]; rw [show (((μ i + soOddRhoWeight k i : ℕ) : ℤ) - ((k - 1 : ℕ) : ℤ)) = (μ i : ℤ) - (i.1 : ℤ) by unfold soOddRhoWeight; omega]; ring
      · refine Finset.sum_congr rfl fun j hj => ?_; have hj0 : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        simp only [hj0, ↓reduceIte, q, hpal j]
        rw [show (((μ i + soOddRhoWeight k i : ℕ) : ℤ) - ((k - 1 - j.1 : ℕ) : ℤ)) = (μ i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ) by unfold soOddRhoWeight; omega,
          show (((μ i + soOddRhoWeight k i : ℕ) : ℤ) - ((k - 1 + j.1 : ℕ) : ℤ)) = (μ i : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) by unfold soOddRhoWeight; omega]; ring
    rw [show M2 * (U * E) = M1 * E by rw [← Matrix.mul_assoc, hM2U], hprod, ← Matrix.det_transpose, soOddWeylAlt, spAlt_eq_det]; rfl
  have hUE_det : (U * E).det = soOddWeylDenom k θ := by
    have h0 := hMmulE 0; rw [Matrix.det_mul] at h0
    have h0det : (Matrix.of fun i j : Fin k => soOddCompleteHomogInt k g (((0 : Fin k → ℕ) i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)) -
        soOddCompleteHomogInt k g (((0 : Fin k → ℕ) i : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) - 2)).det = 1 := soOddClassChar_zero k g
    rw [h0det, one_mul] at h0
    rw [soOddWeylDenom]; exact h0.trans (congrArg (fun s => soOddWeylAlt k s θ) (funext fun i => by simp))
  unfold soOddClassChar; rw [← hUE_det, mul_comm, ← Matrix.det_mul]; exact hMmulE lam

end
end EverythingIsALie.CompactLie