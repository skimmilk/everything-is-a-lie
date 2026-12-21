/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.SOEvenWeylSeparation
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# All-Rank Compact `SO(2k)` Stone–Weierstrass Density and Jacobi–Trudi Class Characters

Establishes:
1. Stone–Weierstrass uniform approximation of continuous `CompactSO (2 * k)` class functions by
   polynomials in `soEvenElemSymm k r` (`r : Fin k`) and `soEvenPfaffian k`.
2. Complete homogeneous symmetric eigenvalue functions `soEvenCompleteHomog`, the symmetrized
   `O(2k)`-type determinant `soEvenSymChar`, and the `C_k`-type determinant `soEvenSpChar`, together
   with the exact `D_k`/`C_k` Weyl denominator factorization
   `spWeylDenom k θ = soEvenWeylDenom k θ * ((-i)^k * soEvenPfaffian k (soEvenTorus k θ))`.
3. Dominant `D_k` weights `SOEvenDomWeight`, all-rank `SO(2k)` class characters `soEvenClassChar`,
   and the exact Weyl numerator identity `soEvenWeylDenom_mul_soEvenClassChar`.
-/

namespace EverythingIsALie.CompactLie
open scoped Matrix BigOperators Topology
open MeasureTheory TopologicalSpace
noncomputable section

/-! ### 1. Stone–Weierstrass Uniform Approximation by `soEvenElemSymm` and `soEvenPfaffian` -/

private def soEvenInvMap (k : ℕ) (g : CompactSO (2 * k)) : Fin (k + 1) → ℂ := fun j => if h : j.1 < k then soEvenElemSymm k ⟨j.1, h⟩ g else (soEvenPfaffian k g : ℂ)
private lemma continuous_soEvenInvMap (k : ℕ) : Continuous (soEvenInvMap k) := continuous_pi fun j => by
  by_cases h : j.1 < k; · simp only [soEvenInvMap, h, ↓reduceDIte]; exact continuous_soEvenElemSymm k ⟨j.1, h⟩
  · simp only [soEvenInvMap, h, ↓reduceDIte]; exact Complex.continuous_ofReal.comp (continuous_soEvenPfaffian k)
private lemma soEvenInvMap_star (k : ℕ) (g : CompactSO (2 * k)) (j : Fin (k + 1)) : star (soEvenInvMap k g j) = soEvenInvMap k g j := by
  by_cases h : j.1 < k; · simp only [soEvenInvMap, h, ↓reduceDIte, soEvenElemSymm_star]
  · simp only [soEvenInvMap, h, ↓reduceDIte, Complex.star_def, Complex.conj_ofReal]
private abbrev soEvenInvRange (k : ℕ) : Set (Fin (k + 1) → ℂ) := Set.range (soEvenInvMap k)
private instance compactSpace_soEvenInvRange (k : ℕ) : CompactSpace (soEvenInvRange k) := isCompact_iff_compactSpace.mp (isCompact_range (continuous_soEvenInvMap k))
private def soEvenInvCoord (k : ℕ) (j : Fin (k + 1)) : C(soEvenInvRange k, ℂ) := ⟨fun z => z.1 j, (continuous_apply j).comp continuous_subtype_val⟩
private def soEvenInvMonomial (k : ℕ) (α : Fin (k + 1) → ℕ) : C(soEvenInvRange k, ℂ) := ∏ j : Fin (k + 1), soEvenInvCoord k j ^ α j
private abbrev soEvenInvPolySubmodule (k : ℕ) : Submodule ℂ C(soEvenInvRange k, ℂ) := Submodule.span ℂ (Set.range (soEvenInvMonomial k))

private def soEvenInvPolyStarSubalgebra (k : ℕ) : StarSubalgebra ℂ C(soEvenInvRange k, ℂ) where
  carrier := soEvenInvPolySubmodule k; add_mem' := Submodule.add_mem _; zero_mem' := Submodule.zero_mem _
  mul_mem' {x y} hx hy := by
    refine Submodule.span_induction (p := fun x _ => x * y ∈ soEvenInvPolySubmodule k) ?_ (by simp)
      (fun _ _ _ _ hu hv => by rw [add_mul]; exact Submodule.add_mem _ hu hv)
      (fun c _ _ hu => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu) hx
    rintro _ ⟨α, rfl⟩
    refine Submodule.span_induction (p := fun y _ => soEvenInvMonomial k α * y ∈ soEvenInvPolySubmodule k) ?_ (by simp)
      (fun _ _ _ _ hu hv => by rw [mul_add]; exact Submodule.add_mem _ hu hv)
      (fun c _ _ hu => by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu) hy
    rintro _ ⟨β, rfl⟩
    rw [show soEvenInvMonomial k α * soEvenInvMonomial k β = soEvenInvMonomial k (α + β) by
      ext z; simp only [soEvenInvMonomial, ContinuousMap.mul_apply, ContinuousMap.coe_prod, Finset.prod_apply,
        ContinuousMap.pow_apply, Pi.add_apply, pow_add, Finset.prod_mul_distrib]]
    exact Submodule.subset_span ⟨α + β, rfl⟩
  one_mem' := by rw [show (1 : C(soEvenInvRange k, ℂ)) = soEvenInvMonomial k 0 by ext z; simp [soEvenInvMonomial]]; exact Submodule.subset_span ⟨0, rfl⟩
  algebraMap_mem' c := by rw [show (algebraMap ℂ C(soEvenInvRange k, ℂ)) c = c • soEvenInvMonomial k 0 by ext z; simp [soEvenInvMonomial]]; exact Submodule.smul_mem _ c (Submodule.subset_span ⟨0, rfl⟩)
  star_mem' {x} hx := by
    refine Submodule.span_induction (p := fun x _ => star x ∈ soEvenInvPolySubmodule k) ?_ (by simp)
      (fun _ _ _ _ hu hv => by rw [star_add]; exact Submodule.add_mem _ hu hv)
      (fun c _ _ hu => by rw [star_smul]; exact Submodule.smul_mem _ (star c) hu) hx
    rintro _ ⟨α, rfl⟩
    rw [show star (soEvenInvMonomial k α) = soEvenInvMonomial k α by
      ext ⟨z, g, rfl⟩; simp only [soEvenInvMonomial, soEvenInvCoord, ContinuousMap.star_apply, ContinuousMap.coe_prod,
        Finset.prod_apply, ContinuousMap.pow_apply, ContinuousMap.coe_mk, star_prod, star_pow, soEvenInvMap_star]]
    exact Submodule.subset_span ⟨α, rfl⟩

/-- **Stone–Weierstrass Uniform Approximation by `soEvenElemSymm` and `soEvenPfaffian` on `CompactSO (2 * k)`.** -/
theorem soEven_class_function_uniform_approx_by_elemSymm_pfaffian (k : ℕ) (f : CompactSO (2 * k) → ℂ)
    (hcont : Continuous f) (hclass : ∀ g h, f (h * g * h⁻¹) = f g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset ((Fin k → ℕ) × ℕ)) (c : (Fin k → ℕ) × ℕ → ℂ),
      ∀ g : CompactSO (2 * k),
        ‖f g - ∑ p ∈ S, c p * ((∏ r : Fin k, (soEvenElemSymm k r g) ^ (p.1 r)) * ((soEvenPfaffian k g : ℂ) ^ p.2))‖ < ε := by
  let π : CompactSO (2 * k) → soEvenInvRange k := fun g => ⟨soEvenInvMap k g, ⟨g, rfl⟩⟩
  have hπ_cont : Continuous π := (continuous_soEvenInvMap k).subtype_mk _
  have hπ_quot : Topology.IsQuotientMap π := hπ_cont.isClosedMap.isQuotientMap hπ_cont fun z => ⟨z.2.choose, Subtype.ext z.2.choose_spec⟩
  let fbar : soEvenInvRange k → ℂ := fun z => f z.2.choose
  have hfbar_comp : ∀ g : CompactSO (2 * k), fbar (π g) = f g := fun g => by
    have hinv : soEvenInvMap k g = soEvenInvMap k (π g).2.choose := (π g).2.choose_spec.symm
    have helem : ∀ r : Fin k, soEvenElemSymm k r g = soEvenElemSymm k r (π g).2.choose := fun r => by
      have h := congrFun hinv ⟨r.1, by omega⟩; simpa [soEvenInvMap, r.2] using h
    have hpf : soEvenPfaffian k g = soEvenPfaffian k (π g).2.choose := Complex.ofReal_injective <| by
      have h := congrFun hinv (Fin.last k); simpa [soEvenInvMap] using h
    obtain ⟨h, hh⟩ := (soEven_conj_iff_elemSymm_and_pfaffian_eq k g (π g).2.choose).mpr ⟨helem, hpf⟩
    change f (π g).2.choose = f g; rw [← hh, hclass]
  let F : C(soEvenInvRange k, ℂ) := ⟨fbar, hπ_quot.continuous_iff.mpr (by simpa [Function.comp_def, hfbar_comp] using hcont)⟩
  have hsep : (soEvenInvPolyStarSubalgebra k).SeparatesPoints := fun x y hxy => by
    obtain ⟨j, hj⟩ := Function.ne_iff.mp (fun h => hxy (Subtype.ext h))
    refine ⟨soEvenInvCoord k j, ⟨soEvenInvCoord k j, ?_, rfl⟩, hj⟩; show soEvenInvCoord k j ∈ soEvenInvPolySubmodule k
    rw [show soEvenInvCoord k j = soEvenInvMonomial k (Pi.single j 1) by
      ext z; simp only [soEvenInvMonomial, ContinuousMap.coe_prod, Finset.prod_apply, ContinuousMap.pow_apply]
      rw [Finset.prod_eq_single j (fun l _ hlj => by simp [Pi.single_eq_of_ne hlj]) (fun h => (h (Finset.mem_univ _)).elim)]; simp]
    exact Submodule.subset_span ⟨Pi.single j 1, rfl⟩
  obtain ⟨q, hq_mem, hq_dist⟩ := Metric.mem_closure_iff.mp (show F ∈ (soEvenInvPolyStarSubalgebra k).topologicalClosure from
    (ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints (soEvenInvPolyStarSubalgebra k) hsep).symm ▸ trivial) ε hε
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (show q ∈ soEvenInvPolySubmodule k from hq_mem)
  let splitE : (Fin (k + 1) → ℕ) ≃ (Fin k → ℕ) × ℕ := { toFun := fun α => (Fin.init α, α (Fin.last k)), invFun := fun p => Fin.snoc p.1 p.2, left_inv := fun α => Fin.snoc_init_self α, right_inv := fun ⟨a, b⟩ => Prod.ext (by simp) (by simp) }
  refine ⟨c.support.image splitE, fun p => c (splitE.symm p), fun g => ?_⟩
  have hsum : (∑ p ∈ c.support.image splitE, c (splitE.symm p) * ((∏ r : Fin k, (soEvenElemSymm k r g) ^ (p.1 r)) * ((soEvenPfaffian k g : ℂ) ^ p.2))) = q (π g) := by
    rw [Finset.sum_image (fun _ _ _ _ h => splitE.injective h)]
    have hq := congrArg (fun φ : C(soEvenInvRange k, ℂ) => φ (π g)) hc
    simp only [Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.smul_apply, smul_eq_mul, soEvenInvMonomial, soEvenInvCoord, ContinuousMap.coe_prod, Finset.prod_apply, ContinuousMap.pow_apply, ContinuousMap.coe_mk, π] at hq
    rw [← hq]; refine Finset.sum_congr rfl fun α _ => ?_; rw [splitE.symm_apply_apply, Fin.prod_univ_castSucc]; congr 1; congr 1
    · exact Finset.prod_congr rfl fun (r : Fin k) _ => by simp [soEvenInvMap, r.2, splitE, Fin.init]
    · simp [soEvenInvMap, splitE]
  rw [hsum, ← hfbar_comp g]; exact lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm (F - q) (π g)) (by rwa [← dist_eq_norm])

/-! ### 2. Complete Homogeneous Eigenvalue Functions and `O(2k)` / `C_k` Jacobi–Trudi Determinants -/

/-- Complete homogeneous symmetric eigenvalue functions `h_r(g)` on `CompactSO (2 * k)`. -/
def soEvenCompleteHomog (k : ℕ) (g : CompactSO (2 * k)) : ℕ → ℂ
  | 0 => 1
  | r + 1 => ∑ j : Fin (r + 1), (-1 : ℂ) ^ j.1 * soEvenElemSymmNat k g (j.1 + 1) * soEvenCompleteHomog k g (r - j.1)
def soEvenCompleteHomogInt (k : ℕ) (g : CompactSO (2 * k)) (m : ℤ) : ℂ := if 0 ≤ m then soEvenCompleteHomog k g m.toNat else 0
lemma soEvenCompleteHomog_conj (k : ℕ) (h g : CompactSO (2 * k)) : ∀ r : ℕ, soEvenCompleteHomog k (h * g * h⁻¹) r = soEvenCompleteHomog k g r
  | 0 => by simp [soEvenCompleteHomog]
  | r + 1 => by simp only [soEvenCompleteHomog, soEvenElemSymmNat_conj]; exact Finset.sum_congr rfl fun (j : Fin (r + 1)) _ => by rw [soEvenCompleteHomog_conj k h g (r - j.1)]
lemma continuous_soEvenCompleteHomog (k : ℕ) : ∀ r : ℕ, Continuous (fun g : CompactSO (2 * k) => soEvenCompleteHomog k g r)
  | 0 => by simp [soEvenCompleteHomog]; exact continuous_const
  | r + 1 => by simp only [soEvenCompleteHomog]; exact continuous_finsetSum _ fun (j : Fin (r + 1)) _ => (continuous_const.mul (continuous_soEvenElemSymmNat k (j.1 + 1))).mul (continuous_soEvenCompleteHomog k (r - j.1))

private lemma soEvenCompleteHomog_recurrence (k : ℕ) (g : CompactSO (2 * k)) (r : ℕ) :
    ∑ m ∈ Finset.range (2 * k + 1), (-1 : ℂ) ^ m * soEvenElemSymmNat k g m * soEvenCompleteHomogInt k g ((r + 1 : ℤ) - (m : ℤ)) = 0 := by
  let term : ℕ → ℂ := fun m => (-1 : ℂ) ^ m * soEvenElemSymmNat k g m * soEvenCompleteHomogInt k g ((r + 1 : ℤ) - (m : ℤ))
  let M : ℕ := max (2 * k) (r + 1)
  have hsum_eq : ∑ m ∈ Finset.range (2 * k + 1), term m = ∑ m ∈ Finset.range (r + 2), term m :=
    (Finset.sum_subset (Finset.range_mono (by omega : 2 * k + 1 ≤ M + 1)) fun m _ hnot => by
      have : 2 * k < m := by simp only [Finset.mem_range, not_lt] at hnot; omega
      simp [term, soEvenElemSymmNat, show ¬ m ≤ 2 * k by omega]).trans
    (Finset.sum_subset (Finset.range_mono (by omega : r + 2 ≤ M + 1)) fun m _ hnot => by
      have : r + 1 < m := by simp only [Finset.mem_range, not_lt] at hnot; omega
      unfold term soEvenCompleteHomogInt; rw [if_neg (by omega), mul_zero]).symm
  change ∑ m ∈ Finset.range (2 * k + 1), term m = 0; rw [hsum_eq, Finset.sum_range_succ']
  have he0 : soEvenElemSymmNat k g 0 = 1 := by
    simp only [soEvenElemSymmNat, Nat.zero_le, ↓reduceIte, pow_zero, one_mul, Nat.sub_zero]
    have hm := (Matrix.charpoly_monic g.1.1).leadingCoeff
    rw [Polynomial.leadingCoeff, show g.1.1.charpoly.natDegree = 2 * k by simp [Matrix.charpoly_natDegree_eq_dim]] at hm; simp [hm]
  rw [show term 0 = soEvenCompleteHomog k g (r + 1) by unfold term soEvenCompleteHomogInt; rw [if_pos (by omega), he0]; simp,
    ← Fin.sum_univ_eq_sum_range,
    show (∑ j : Fin (r + 1), term (j.1 + 1)) = -soEvenCompleteHomog k g (r + 1) by
      rw [soEvenCompleteHomog, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by
        unfold term soEvenCompleteHomogInt; rw [if_pos (by omega), show ((r + 1 : ℤ) - ((j.1 + 1 : ℕ) : ℤ)).toNat = r - j.1 by omega, pow_succ]; ring,
    neg_add_cancel]

/-- Symmetrized (`O(2k)`-type) and `C_k`-type Jacobi–Trudi determinants on `CompactSO (2 * k)`. -/
def soEvenSymChar (k : ℕ) (μ : Fin k → ℕ) (g : CompactSO (2 * k)) : ℂ :=
  (Matrix.of fun i j : Fin k => soEvenCompleteHomogInt k g ((μ i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)) - soEvenCompleteHomogInt k g ((μ i : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) - 2)).det
def soEvenSpChar (k : ℕ) (ν : Fin k → ℕ) (g : CompactSO (2 * k)) : ℂ :=
  (Matrix.of fun i j : Fin k => if j.1 = 0 then soEvenCompleteHomogInt k g ((ν i : ℤ) - (i.1 : ℤ))
    else soEvenCompleteHomogInt k g ((ν i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)) + soEvenCompleteHomogInt k g ((ν i : ℤ) - (i.1 : ℤ) - (j.1 : ℤ))).det
lemma soEvenSymChar_conj (k : ℕ) (μ : Fin k → ℕ) (h g : CompactSO (2 * k)) : soEvenSymChar k μ (h * g * h⁻¹) = soEvenSymChar k μ g := by
  unfold soEvenSymChar; congr 1; ext i j; simp only [Matrix.of_apply, soEvenCompleteHomogInt, soEvenCompleteHomog_conj]
lemma soEvenSpChar_conj (k : ℕ) (ν : Fin k → ℕ) (h g : CompactSO (2 * k)) : soEvenSpChar k ν (h * g * h⁻¹) = soEvenSpChar k ν g := by
  unfold soEvenSpChar; congr 1; ext i j; simp only [Matrix.of_apply, soEvenCompleteHomogInt, soEvenCompleteHomog_conj]
lemma continuous_soEvenSymChar (k : ℕ) (μ : Fin k → ℕ) : Continuous (soEvenSymChar k μ) := by
  have hcInt (m : ℤ) : Continuous (fun g : CompactSO (2 * k) => soEvenCompleteHomogInt k g m) :=
    if hm : 0 ≤ m then by simp only [soEvenCompleteHomogInt, hm, ↓reduceIte]; exact continuous_soEvenCompleteHomog k m.toNat
    else by simp only [soEvenCompleteHomogInt, hm, ↓reduceIte]; exact continuous_const
  unfold soEvenSymChar; simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact continuous_finsetSum _ fun σ _ => continuous_const.mul <| continuous_finsetProd _ fun j _ => (hcInt _).sub (hcInt _)
lemma continuous_soEvenSpChar (k : ℕ) (ν : Fin k → ℕ) : Continuous (soEvenSpChar k ν) := by
  have hcInt (m : ℤ) : Continuous (fun g : CompactSO (2 * k) => soEvenCompleteHomogInt k g m) :=
    if hm : 0 ≤ m then by simp only [soEvenCompleteHomogInt, hm, ↓reduceIte]; exact continuous_soEvenCompleteHomog k m.toNat
    else by simp only [soEvenCompleteHomogInt, hm, ↓reduceIte]; exact continuous_const
  unfold soEvenSpChar; simp_rw [Matrix.det_apply, Units.smul_def, zsmul_eq_mul]
  exact continuous_finsetSum _ fun σ _ => continuous_const.mul <| continuous_finsetProd _ fun j _ =>
    if hj : j.1 = 0 then by simp only [Matrix.of_apply, hj, ↓reduceIte]; exact hcInt _
    else by simp only [Matrix.of_apply, hj, ↓reduceIte]; exact (hcInt _).add (hcInt _)
lemma soEvenSymChar_zero (k : ℕ) (g : CompactSO (2 * k)) : soEvenSymChar k 0 g = 1 := by
  unfold soEvenSymChar
  have hut : (Matrix.of fun i j : Fin k => soEvenCompleteHomogInt k g (((0 : Fin k → ℕ) i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)) -
      soEvenCompleteHomogInt k g (((0 : Fin k → ℕ) i : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) - 2)).BlockTriangular id := fun i j hij => by
    change soEvenCompleteHomogInt k g _ - soEvenCompleteHomogInt k g _ = 0; have : j.1 < i.1 := hij
    simp only [Pi.zero_apply, Nat.cast_zero, soEvenCompleteHomogInt, if_neg (by omega : ¬ (0 : ℤ) ≤ 0 - (i.1 : ℤ) + (j.1 : ℤ)),
      if_neg (by omega : ¬ (0 : ℤ) ≤ 0 - (i.1 : ℤ) - (j.1 : ℤ) - 2), sub_self]
  rw [Matrix.det_of_isUpperTriangular hut]
  exact Finset.prod_eq_one fun i _ => by
    simp only [Matrix.of_apply, Pi.zero_apply, Nat.cast_zero, soEvenCompleteHomogInt, show (0 : ℤ) - (i.1 : ℤ) + (i.1 : ℤ) = 0 by ring,
      le_refl, ↓reduceIte, Int.toNat_zero, soEvenCompleteHomog, if_neg (by omega : ¬ (0 : ℤ) ≤ 0 - (i.1 : ℤ) - (i.1 : ℤ) - 2), sub_zero]
lemma soEvenSpChar_zero (k : ℕ) (g : CompactSO (2 * k)) : soEvenSpChar k 0 g = 1 := by
  unfold soEvenSpChar; simp only [Pi.zero_apply, Nat.cast_zero]
  have hut : (Matrix.of fun i j : Fin k => if j.1 = 0 then soEvenCompleteHomogInt k g ((0 : ℤ) - (i.1 : ℤ))
      else soEvenCompleteHomogInt k g ((0 : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)) + soEvenCompleteHomogInt k g ((0 : ℤ) - (i.1 : ℤ) - (j.1 : ℤ))).BlockTriangular id := fun i j hij => by
    have : j.1 < i.1 := hij; change (if j.1 = 0 then _ else _) = 0
    by_cases hj : j.1 = 0; { simp only [hj, ↓reduceIte, soEvenCompleteHomogInt]; rw [if_neg (by omega)] }; { simp only [hj, ↓reduceIte, soEvenCompleteHomogInt]; rw [if_neg (by omega), if_neg (by omega), add_zero] }
  rw [Matrix.det_of_isUpperTriangular hut]; exact Finset.prod_eq_one fun i _ => by
    change (if i.1 = 0 then _ else _) = 1; by_cases hi : i.1 = 0; { simp [hi, soEvenCompleteHomogInt, soEvenCompleteHomog] }
    · simp only [hi, ↓reduceIte, soEvenCompleteHomogInt, show (0 : ℤ) - (i.1 : ℤ) + (i.1 : ℤ) = 0 by ring, le_refl, Int.toNat_zero, soEvenCompleteHomog, if_neg (by omega : ¬ (0 : ℤ) ≤ (0 : ℤ) - (i.1 : ℤ) - (i.1 : ℤ)), add_zero]

/-! ### 3. Coupled `D_k`/`C_k` Matrix Factorization and Weyl Numerator Identities -/

private lemma soEvenAlt_zero_eq_one (v : Fin 0 → ℤ) (θ : Fin 0 → ℝ) : soEvenAlt 0 v θ = 1 := by
  unfold soEvenAlt
  rw [Fintype.sum_eq_single (⟨(1, Fin.elim0), by simp⟩ : EvenSignedPerm 0)
    (fun w hw => absurd (Subtype.ext (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))) hw)]
  simp [signedPermSign]
private lemma spAlt_zero_eq_one (v : Fin 0 → ℤ) (θ : Fin 0 → ℝ) : spAlt 0 v θ = 1 := by
  unfold spAlt
  rw [Fintype.sum_eq_single ((1, Fin.elim0) : SignedPerm 0)
    (fun w hw => absurd (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _)) hw)]
  simp [signedPermSign]

private lemma soEvenWeylDenom_eq_cosHalf_det (k : ℕ) (θ : Fin k → ℝ) :
    soEvenWeylDenom k θ =
      (Matrix.of fun r i : Fin k => if k - 1 - i.1 = 0 then (1 : ℂ) else eSO (k - 1 - i.1 : ℕ) (θ r) + eSO (-((k - 1 - i.1 : ℕ) : ℤ)) (θ r)).det := by
  by_cases hk : k = 0; · subst hk; simp [soEvenWeylDenom, soEvenAlt_zero_eq_one]
  have h2 := two_mul_soEvenAlt_eq_det_add_det k (soEvenRhoWeight k) θ
  have hlast : soEvenRhoWeight k ⟨k - 1, by omega⟩ = 0 := by simp [soEvenRhoWeight]
  have hdet2 : (Matrix.of fun i j : Fin k => eSO (soEvenRhoWeight k j) (θ i) - eSO (-soEvenRhoWeight k j) (θ i)).det = 0 :=
    Matrix.det_eq_zero_of_column_eq_zero ⟨k - 1, by omega⟩ fun i => by simp [hlast]
  change 2 * soEvenWeylDenom k θ = (Matrix.of fun i j : Fin k => eSO (soEvenRhoWeight k j) (θ i) + eSO (-soEvenRhoWeight k j) (θ i)).det +
    (Matrix.of fun i j : Fin k => eSO (soEvenRhoWeight k j) (θ i) - eSO (-soEvenRhoWeight k j) (θ i)).det at h2
  rw [hdet2, add_zero] at h2
  let M : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun r i =>
    if k - 1 - i.1 = 0 then (1 : ℂ) else eSO (k - 1 - i.1 : ℕ) (θ r) + eSO (-((k - 1 - i.1 : ℕ) : ℤ)) (θ r)
  have hcol : (Matrix.of fun r i : Fin k => eSO (soEvenRhoWeight k i) (θ r) + eSO (-soEvenRhoWeight k i) (θ r)) =
      M.updateCol ⟨k - 1, by omega⟩ ((2 : ℂ) • fun r => M r ⟨k - 1, by omega⟩) := by
    ext r i; by_cases hi : i = ⟨k - 1, by omega⟩
    · subst hi; simp [M, soEvenRhoWeight, eSO]; ring
    · have hne : k - 1 - i.1 ≠ 0 := by have : i.1 ≠ k - 1 := fun h => hi (Fin.ext h); omega
      simp [M, hi, hne, soEvenRhoWeight]
  rw [hcol, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self] at h2; exact mul_left_cancel₀ two_ne_zero h2

private def soEvenEPrime (k : ℕ) (θ : Fin k → ℝ) (r : Fin k) (p : ℕ) : ℂ :=
  soFinsetElemSymm ((Finset.univ.erase r).image Sum.inl ∪ (Finset.univ.erase r).image Sum.inr) (soEvenEigVal k θ) p

private lemma soEvenEPrime_card {k : ℕ} (r : Fin k) :
    ((Finset.univ.erase r).image (Sum.inl : Fin k → SOEvenEigIdx k) ∪ (Finset.univ.erase r).image Sum.inr).card = 2 * (k - 1) := by
  have hd : Disjoint ((Finset.univ.erase r).image (Sum.inl : Fin k → SOEvenEigIdx k)) ((Finset.univ.erase r).image Sum.inr) :=
    Finset.disjoint_left.mpr fun _ h1 h2 => by obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp h1; obtain ⟨_, _, h⟩ := Finset.mem_image.mp h2; cases h
  rw [Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin, two_mul]

private lemma soEvenEPrime_rel1 {k : ℕ} (θ : Fin k → ℝ) (r : Fin k) :
    soEvenElemSymmNat k (soEvenTorus k θ) 1 = soEvenEPrime k θ r 1 + (eSO 1 (θ r) + eSO (-1) (θ r)) := by
  let Tr : Finset (SOEvenEigIdx k) := (Finset.univ.erase r).image Sum.inl ∪ (Finset.univ.erase r).image Sum.inr
  have hinl : Sum.inl r ∉ Tr := by simp [Tr]
  have hinr : Sum.inr r ∉ insert (Sum.inl r) Tr := by simp [Tr]
  have huniv : insert (Sum.inr r) (insert (Sum.inl r) Tr) = Finset.univ := by ext a; rcases a with i | i <;> by_cases h : i = r <;> simp [Tr, h]
  rw [soEvenElemSymmNat_torus, ← huniv, soFinsetElemSymm_insert hinr, soFinsetElemSymm_insert hinl]
  change soEvenEPrime k θ r 1 + eSO 1 (θ r) * soEvenEPrime k θ r 0 + eSO (-1) (θ r) * soFinsetElemSymm (insert (Sum.inl r) Tr) (soEvenEigVal k θ) 0 = _
  rw [show soEvenEPrime k θ r 0 = 1 by simp [soEvenEPrime, soFinsetElemSymm], show soFinsetElemSymm (insert (Sum.inl r) Tr) (soEvenEigVal k θ) 0 = 1 by simp [soFinsetElemSymm]]; ring

private lemma soEvenEPrime_eq_zero {k : ℕ} (θ : Fin k → ℝ) (r : Fin k) {p : ℕ} (hp : 2 * (k - 1) < p) :
    soEvenEPrime k θ r p = 0 := by
  simp [soEvenEPrime, soFinsetElemSymm, Finset.powersetCard_eq_empty.mpr (by rw [soEvenEPrime_card r]; exact hp)]

private lemma soEvenEPrime_recFold {k : ℕ} (hk1 : 1 ≤ k) (θ : Fin k → ℝ) (r : Fin k) (F : ℤ → ℂ) (m : ℤ) :
    (∑ p ∈ Finset.range (2 * k - 1), (-1 : ℂ) ^ p * soEvenEPrime k θ r p * F (m - (p : ℤ))) -
      (eSO 1 (θ r) + eSO (-1) (θ r)) * (∑ p ∈ Finset.range (2 * k - 1), (-1 : ℂ) ^ p * soEvenEPrime k θ r p * F (m - 1 - (p : ℤ))) +
      (∑ p ∈ Finset.range (2 * k - 1), (-1 : ℂ) ^ p * soEvenEPrime k θ r p * F (m - 2 - (p : ℤ))) =
    ∑ p ∈ Finset.range (2 * k + 1), (-1 : ℂ) ^ p * soEvenElemSymmNat k (soEvenTorus k θ) p * F (m - (p : ℤ)) := by
  have he'0 (p : ℕ) (hp : 2 * k - 2 < p) : soEvenEPrime k θ r p = 0 := soEvenEPrime_eq_zero θ r (by omega)
  have he'_rel (p : ℕ) : soEvenElemSymmNat k (soEvenTorus k θ) (p + 2) =
      soEvenEPrime k θ r (p + 2) + (eSO 1 (θ r) + eSO (-1) (θ r)) * soEvenEPrime k θ r (p + 1) + soEvenEPrime k θ r p := by
    let Tr : Finset (SOEvenEigIdx k) := (Finset.univ.erase r).image Sum.inl ∪ (Finset.univ.erase r).image Sum.inr
    have hinl : Sum.inl r ∉ Tr := by simp [Tr]
    have hinr : Sum.inr r ∉ insert (Sum.inl r) Tr := by simp [Tr]
    have huniv : insert (Sum.inr r) (insert (Sum.inl r) Tr) = Finset.univ := by ext a; rcases a with i | i <;> by_cases h : i = r <;> simp [Tr, h]
    rw [soEvenElemSymmNat_torus, ← huniv, soFinsetElemSymm_insert hinr, soFinsetElemSymm_insert hinl, soFinsetElemSymm_insert hinl]
    have hprod : eSO (-1) (θ r) * eSO 1 (θ r) = 1 := by rw [eSO_mul]; simp [eSO]
    change soEvenEPrime k θ r (p + 2) + eSO 1 (θ r) * soEvenEPrime k θ r (p + 1) + eSO (-1) (θ r) * (soEvenEPrime k θ r (p + 1) + eSO 1 (θ r) * soEvenEPrime k θ r p) = _
    linear_combination soEvenEPrime k θ r p * hprod
  have h1 : ∑ p ∈ Finset.range (2 * k - 1), (-1 : ℂ) ^ p * soEvenEPrime k θ r p * F (m - (p : ℤ)) = ∑ p ∈ Finset.range (2 * k + 1), (-1 : ℂ) ^ p * soEvenEPrime k θ r p * F (m - (p : ℤ)) := by
    rw [show 2 * k + 1 = (2 * k - 1) + 2 by omega, Finset.sum_range_succ, Finset.sum_range_succ, he'0 _ (by omega), he'0 _ (by omega)]; simp
  have h2 : -(eSO 1 (θ r) + eSO (-1) (θ r)) * (∑ p ∈ Finset.range (2 * k - 1), (-1 : ℂ) ^ p * soEvenEPrime k θ r p * F (m - 1 - (p : ℤ))) = ∑ p ∈ Finset.range (2 * k + 1), if p = 0 then 0 else (-1 : ℂ) ^ p * ((eSO 1 (θ r) + eSO (-1) (θ r)) * soEvenEPrime k θ r (p - 1)) * F (m - (p : ℤ)) := by
    rw [Finset.sum_range_succ']; simp only [↓reduceIte, add_zero, Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false]
    rw [show 2 * k = (2 * k - 1) + 1 by omega, Finset.sum_range_succ, he'0 (2 * k - 1) (by omega), mul_zero, mul_zero, zero_mul, add_zero, Finset.mul_sum]
    exact Finset.sum_congr rfl fun p _ => by rw [show m - 1 - (p : ℤ) = m - ((p + 1 : ℕ) : ℤ) by push_cast; ring, pow_succ]; ring
  have h3 : ∑ p ∈ Finset.range (2 * k - 1), (-1 : ℂ) ^ p * soEvenEPrime k θ r p * F (m - 2 - (p : ℤ)) = ∑ p ∈ Finset.range (2 * k + 1), if p < 2 then 0 else (-1 : ℂ) ^ p * soEvenEPrime k θ r (p - 2) * F (m - (p : ℤ)) := by
    rw [show 2 * k + 1 = (2 * k - 1) + 1 + 1 by omega, Finset.sum_range_succ', Finset.sum_range_succ']; simp only [Nat.zero_lt_two, show (0 + 1 : ℕ) < 2 by omega, ↓reduceIte, add_zero]
    exact Finset.sum_congr rfl fun p _ => by rw [if_neg (by omega), show p + 1 + 1 - 2 = p by omega, show m - ((p + 1 + 1 : ℕ) : ℤ) = m - 2 - (p : ℤ) by push_cast; ring, pow_succ, pow_succ]; ring
  rw [show ∀ a b c : ℂ, a - b + c = a + (-b) + c from fun _ _ _ => by ring, ← neg_mul, h1, h2, h3, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun p _ => ?_
  cases p with
  | zero => simp [show soEvenElemSymmNat k (soEvenTorus k θ) 0 = 1 by rw [soEvenElemSymmNat_torus]; simp [soFinsetElemSymm], soEvenEPrime, soFinsetElemSymm]
  | succ p => cases p with
    | zero => simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, show (0 + 1 : ℕ) < 2 by omega, add_zero, Nat.sub_self, show soEvenEPrime k θ r 0 = 1 by simp [soEvenEPrime, soFinsetElemSymm], mul_one]; rw [soEvenEPrime_rel1]; ring
    | succ p => simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, show ¬(p + 1 + 1 < 2) by omega, show p + 1 + 1 - 1 = p + 1 by omega, show p + 1 + 1 - 2 = p by omega]; rw [he'_rel p]; ring

private lemma soEven_A_val {k : ℕ} (hk1 : 1 ≤ k) (θ : Fin k → ℝ) (r : Fin k) : ∀ n : ℕ,
    (eSO 1 (θ r) - eSO (-1) (θ r)) * (∑ p ∈ Finset.range (2 * k - 1), (-1 : ℂ) ^ p * soEvenEPrime k θ r p * soEvenCompleteHomogInt k (soEvenTorus k θ) ((n : ℤ) - 1 - (p : ℤ))) =
      eSO (n : ℤ) (θ r) - eSO (-(n : ℤ)) (θ r) := by
  let g := soEvenTorus k θ
  let A (n : ℕ) : ℂ := ∑ p ∈ Finset.range (2 * k - 1), (-1 : ℂ) ^ p * soEvenEPrime k θ r p * soEvenCompleteHomogInt k g ((n : ℤ) - 1 - (p : ℤ))
  have hA0 : A 0 = 0 := Finset.sum_eq_zero fun p _ => by unfold soEvenCompleteHomogInt; rw [if_neg (by omega), mul_zero]
  have hA1 : A 1 = 1 := by
    rw [show A 1 = ∑ p ∈ Finset.range (2 * k - 1), if p = 0 then (1 : ℂ) else 0 from Finset.sum_congr rfl fun p _ => by
      by_cases hp : p = 0; · subst hp; simp [soEvenEPrime, soFinsetElemSymm, soEvenCompleteHomogInt, soEvenCompleteHomog]
      · unfold soEvenCompleteHomogInt; rw [if_neg (by omega), mul_zero, if_neg hp]]; simp [show 0 < 2 * k - 1 by omega]
  have hA_rec (n : ℕ) : A (n + 2) - (eSO 1 (θ r) + eSO (-1) (θ r)) * A (n + 1) + A n = 0 := by
    have hf := soEvenEPrime_recFold hk1 θ r (soEvenCompleteHomogInt k g) ((n : ℤ) + 1)
    rw [soEvenCompleteHomog_recurrence k g n] at hf
    have h2 : A (n + 2) = ∑ p ∈ Finset.range (2 * k - 1), (-1 : ℂ) ^ p * soEvenEPrime k θ r p * soEvenCompleteHomogInt k g ((n : ℤ) + 1 - (p : ℤ)) := Finset.sum_congr rfl fun p _ => by congr 2; push_cast; ring
    have h1 : A (n + 1) = ∑ p ∈ Finset.range (2 * k - 1), (-1 : ℂ) ^ p * soEvenEPrime k θ r p * soEvenCompleteHomogInt k g ((n : ℤ) + 1 - 1 - (p : ℤ)) := Finset.sum_congr rfl fun p _ => by congr 2
    have h0 : A n = ∑ p ∈ Finset.range (2 * k - 1), (-1 : ℂ) ^ p * soEvenEPrime k θ r p * soEvenCompleteHomogInt k g ((n : ℤ) + 1 - 2 - (p : ℤ)) := Finset.sum_congr rfl fun p _ => by congr 2; ring
    rw [h2, h1, h0, hf]
  intro n; induction n using Nat.strong_induction_on with | h n ih =>
  cases n with
  | zero => rw [show ∑ p ∈ Finset.range (2 * k - 1), _ = A 0 from rfl, hA0]; simp
  | succ n =>
    cases n with
    | zero => rw [show ∑ p ∈ Finset.range (2 * k - 1), _ = A 1 from rfl, hA1]; simp
    | succ n =>
      have h1 := ih (n + 1) (by omega); have h0 := ih n (by omega)
      have ha := eSO_mul 1 ((n + 1 : ℕ) : ℤ) (θ r); have hb := eSO_mul 1 (-((n + 1 : ℕ) : ℤ)) (θ r); have hc := eSO_mul (-1) ((n + 1 : ℕ) : ℤ) (θ r); have hd := eSO_mul (-1) (-((n + 1 : ℕ) : ℤ)) (θ r)
      rw [show (1 : ℤ) + ((n + 1 : ℕ) : ℤ) = ((n + 2 : ℕ) : ℤ) by push_cast; ring] at ha; rw [show (1 : ℤ) + -((n + 1 : ℕ) : ℤ) = -(n : ℤ) by push_cast; ring] at hb
      rw [show (-1 : ℤ) + ((n + 1 : ℕ) : ℤ) = (n : ℤ) by push_cast; ring] at hc; rw [show (-1 : ℤ) + -((n + 1 : ℕ) : ℤ) = -((n + 2 : ℕ) : ℤ) by push_cast; ring] at hd
      change (eSO 1 (θ r) - eSO (-1) (θ r)) * A (n + 2) = _
      linear_combination (eSO 1 (θ r) - eSO (-1) (θ r)) * hA_rec n + (eSO 1 (θ r) + eSO (-1) (θ r)) * h1 - h0 + ha - hb + hc - hd

private lemma soEven_B_val {k : ℕ} (hk1 : 1 ≤ k) (θ : Fin k → ℝ) (r : Fin k) : ∀ n : ℕ,
    (∑ p ∈ Finset.range (2 * k - 1), (-1 : ℂ) ^ p * soEvenEPrime k θ r p *
      (soEvenCompleteHomogInt k (soEvenTorus k θ) ((n : ℤ) - (p : ℤ)) - soEvenCompleteHomogInt k (soEvenTorus k θ) ((n : ℤ) - (p : ℤ) - 2))) =
      if n = 0 then (1 : ℂ) else eSO (n : ℤ) (θ r) + eSO (-(n : ℤ)) (θ r) := by
  let g := soEvenTorus k θ
  let hDiff (m : ℤ) : ℂ := soEvenCompleteHomogInt k g m - soEvenCompleteHomogInt k g (m - 2)
  let B (n : ℕ) : ℂ := ∑ p ∈ Finset.range (2 * k - 1), (-1 : ℂ) ^ p * soEvenEPrime k θ r p * hDiff ((n : ℤ) - (p : ℤ))
  have hB0 : B 0 = 1 := by
    rw [show B 0 = ∑ p ∈ Finset.range (2 * k - 1), if p = 0 then (1 : ℂ) else 0 from Finset.sum_congr rfl fun p _ => by
      by_cases hp : p = 0; · subst hp; simp [soEvenEPrime, soFinsetElemSymm, hDiff, soEvenCompleteHomogInt, soEvenCompleteHomog]
      · simp only [hDiff, soEvenCompleteHomogInt, Nat.cast_zero, if_neg (by omega : ¬ (0 : ℤ) ≤ 0 - (p : ℤ)), if_neg (by omega : ¬ (0 : ℤ) ≤ 0 - (p : ℤ) - 2), sub_self, mul_zero, hp, ↓reduceIte]]
    simp [show 0 < 2 * k - 1 by omega]
  have hB1 : B 1 = eSO 1 (θ r) + eSO (-1) (θ r) := by
    have hh1 : soEvenCompleteHomog k g 1 = soEvenEPrime k θ r 1 + (eSO 1 (θ r) + eSO (-1) (θ r)) := by
      unfold soEvenCompleteHomog; rw [Fin.sum_univ_one]; simp only [Fin.val_zero, pow_zero, one_mul, Nat.sub_self, zero_add, soEvenCompleteHomog, mul_one]; exact soEvenEPrime_rel1 θ r
    by_cases hk2 : k = 1
    · subst hk2; have he'1 : soEvenEPrime 1 θ r 1 = 0 := soEvenEPrime_eq_zero θ r (by omega)
      dsimp only [B]; rw [show 2 * 1 - 1 = 1 by rfl, Finset.sum_range_one]
      simp only [pow_zero, one_mul, Nat.cast_zero, sub_zero, Nat.cast_one, hDiff, soEvenCompleteHomogInt, zero_le_one, ↓reduceIte, Int.toNat_one, show ¬ (0 : ℤ) ≤ (1 : ℤ) - 2 by norm_num, sub_zero, hh1, he'1]; simp [soEvenEPrime, soFinsetElemSymm]
    · dsimp only [B]; rw [show 2 * k - 1 = (2 * k - 3) + 1 + 1 by omega, Finset.sum_range_succ', Finset.sum_range_succ',
        Finset.sum_eq_zero (fun p _ => by simp only [hDiff, soEvenCompleteHomogInt, Nat.cast_one, if_neg (by omega : ¬ (0 : ℤ) ≤ 1 - ((p + 1 + 1 : ℕ) : ℤ)), if_neg (by omega : ¬ (0 : ℤ) ≤ 1 - ((p + 1 + 1 : ℕ) : ℤ) - 2), sub_self, mul_zero])]
      simp only [zero_add, pow_zero, one_mul, pow_one, neg_mul, Nat.cast_zero, sub_zero, Nat.cast_one, sub_self, soEvenEPrime, soFinsetElemSymm, Finset.powersetCard_zero, Finset.sum_singleton, Finset.prod_empty, hDiff, soEvenCompleteHomogInt, zero_le_one, le_refl, ↓reduceIte, Int.toNat_one, Int.toNat_zero, show ¬ (0 : ℤ) ≤ (1 : ℤ) - 2 by norm_num, show ¬ (0 : ℤ) ≤ (0 : ℤ) - 2 by norm_num, sub_zero, soEvenCompleteHomog, hh1]; ring
  have hB_rec (n : ℕ) : B (n + 2) - (eSO 1 (θ r) + eSO (-1) (θ r)) * B (n + 1) + B n = if n = 0 then -1 else 0 := by
    have hf := soEvenEPrime_recFold hk1 θ r hDiff ((n : ℤ) + 2)
    have h2 : B (n + 2) = ∑ p ∈ Finset.range (2 * k - 1), (-1 : ℂ) ^ p * soEvenEPrime k θ r p * hDiff (((n : ℤ) + 2) - (p : ℤ)) := Finset.sum_congr rfl fun p _ => by congr 2
    have h1 : B (n + 1) = ∑ p ∈ Finset.range (2 * k - 1), (-1 : ℂ) ^ p * soEvenEPrime k θ r p * hDiff (((n : ℤ) + 2) - 1 - (p : ℤ)) := Finset.sum_congr rfl fun p _ => by congr 2; push_cast; ring
    have h0 : B n = ∑ p ∈ Finset.range (2 * k - 1), (-1 : ℂ) ^ p * soEvenEPrime k θ r p * hDiff (((n : ℤ) + 2) - 2 - (p : ℤ)) := Finset.sum_congr rfl fun p _ => by congr 2; ring
    rw [h2, h1, h0, hf]; simp only [hDiff, mul_sub, Finset.sum_sub_distrib]
    have hhi : ∑ p ∈ Finset.range (2 * k + 1), (-1 : ℂ) ^ p * soEvenElemSymmNat k g p * soEvenCompleteHomogInt k g (((n : ℤ) + 2) - (p : ℤ)) = 0 := by
      rw [← soEvenCompleteHomog_recurrence k g (n + 1)]; exact Finset.sum_congr rfl fun p _ => by congr 2
    rw [hhi, zero_sub]
    cases n with
    | zero =>
      simp only [↓reduceIte, Nat.cast_zero, zero_add, neg_inj]
      rw [Finset.sum_eq_single 0 (fun p _ hp => by unfold soEvenCompleteHomogInt; rw [if_neg (by omega), mul_zero]) (fun h => (h (Finset.mem_range.mpr (by omega))).elim)]
      simp [soEvenCompleteHomogInt, soEvenCompleteHomog, show soEvenElemSymmNat k (soEvenTorus k θ) 0 = 1 by rw [soEvenElemSymmNat_torus]; simp [soFinsetElemSymm]]
    | succ m =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, neg_eq_zero]
      rw [← soEvenCompleteHomog_recurrence k g m]; exact Finset.sum_congr rfl fun p _ => by congr 2; push_cast; ring
  intro n; induction n using Nat.strong_induction_on with | h n ih =>
  cases n with
  | zero => simpa [B] using hB0
  | succ n =>
    cases n with
    | zero => simpa [B] using hB1
    | succ n =>
      cases n with
      | zero =>
        have hrec := hB_rec 0; simp only [↓reduceIte, hB0, hB1] at hrec; change B 2 = if 2 = 0 then 1 else eSO (2 : ℤ) (θ r) + eSO (-(2 : ℤ)) (θ r)
        have ha := eSO_mul 1 1 (θ r); have hb := eSO_mul 1 (-1) (θ r); have hc := eSO_mul (-1) (-1) (θ r)
        rw [show (1 : ℤ) + -1 = 0 by norm_num, show eSO 0 (θ r) = 1 by simp [eSO]] at hb
        norm_num at ha hc ⊢; linear_combination hrec + ha + 2 * hb + hc
      | succ m =>
        have h1 := ih (m + 2) (by omega); have h0 := ih (m + 1) (by omega)
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, one_ne_zero, and_false, ↓reduceIte] at h1 h0
        have hrec := hB_rec (m + 1); simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hrec
        have ha := eSO_mul 1 ((m + 2 : ℕ) : ℤ) (θ r); have hb := eSO_mul 1 (-((m + 2 : ℕ) : ℤ)) (θ r); have hc := eSO_mul (-1) ((m + 2 : ℕ) : ℤ) (θ r); have hd := eSO_mul (-1) (-((m + 2 : ℕ) : ℤ)) (θ r)
        rw [show (1 : ℤ) + ((m + 2 : ℕ) : ℤ) = ((m + 3 : ℕ) : ℤ) by push_cast; ring] at ha; rw [show (1 : ℤ) + -((m + 2 : ℕ) : ℤ) = -((m + 1 : ℕ) : ℤ) by push_cast; ring] at hb
        rw [show (-1 : ℤ) + ((m + 2 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) by push_cast; ring] at hc; rw [show (-1 : ℤ) + -((m + 2 : ℕ) : ℤ) = -((m + 3 : ℕ) : ℤ) by push_cast; ring] at hd
        change B (m + 3) = if m + 3 = 0 then 1 else eSO ((m + 3 : ℕ) : ℤ) (θ r) + eSO (-((m + 3 : ℕ) : ℤ)) (θ r)
        simp only [Nat.add_eq_zero_iff, OfNat.ofNat_ne_zero, and_false, ↓reduceIte]; linear_combination hrec + (eSO 1 (θ r) + eSO (-1) (θ r)) * h1 - h0 + ha + hb + hc + hd

/-- Core coupled Jacobi–Trudi and `D_k`/`C_k` factorization theorem on `soEvenTorus k θ`. -/
theorem soEven_coupled_jacobiTrudi (k : ℕ) (μ ν : Fin k → ℕ) (θ : Fin k → ℝ) :
    soEvenWeylDenom k θ * soEvenSymChar k μ (soEvenTorus k θ) =
      (Matrix.of fun r i : Fin k => let n : ℕ := μ i + (k - 1 - i.1); if n = 0 then (1 : ℂ) else eSO (n : ℤ) (θ r) + eSO (-(n : ℤ)) (θ r)).det ∧
    spWeylDenom k θ = soEvenWeylDenom k θ * ((-Complex.I) ^ k * (soEvenPfaffian k (soEvenTorus k θ) : ℂ)) ∧
    soEvenWeylDenom k θ * ((-Complex.I) ^ k * (soEvenPfaffian k (soEvenTorus k θ) : ℂ) * soEvenSpChar k ν (soEvenTorus k θ)) =
      spWeylAlt k (fun i => ν i + (k - i.1)) θ := by
  by_cases hk : k = 0
  · subst hk; simp [soEvenWeylDenom, spWeylDenom, spWeylAlt, soEvenAlt_zero_eq_one, spAlt_zero_eq_one, soEvenSymChar, soEvenSpChar, soEvenPfaffian_torus]
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
  let g := soEvenTorus k θ; let hDiff (m : ℤ) : ℂ := soEvenCompleteHomogInt k g m - soEvenCompleteHomogInt k g (m - 2)
  have hpal (r j : Fin k) : (-1 : ℂ) ^ (k - 1 + j.1) * soEvenEPrime k θ r (k - 1 + j.1) = (-1 : ℂ) ^ (k - 1 - j.1) * soEvenEPrime k θ r (k - 1 - j.1) := by
    have h1 : (-1 : ℂ) ^ (k - 1 + j.1) = (-1 : ℂ) ^ (k - 1 - j.1) := by rw [show k - 1 + j.1 = (k - 1 - j.1) + 2 * j.1 by omega, pow_add, pow_mul]; norm_num
    have h2 : soEvenEPrime k θ r (k - 1 + j.1) = soEvenEPrime k θ r (k - 1 - j.1) := by
      have hp := soEvenFinsetElemSymm_pair_palin (Finset.univ.erase r) θ (k - 1 - j.1) (by rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin]; omega)
      rw [Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ, Fintype.card_fin, show 2 * (k - 1) - (k - 1 - j.1) = k - 1 + j.1 by omega] at hp; exact hp
    rw [h1, h2]
  have hsum_split (q : ℕ → ℂ) : ∑ p ∈ Finset.range (2 * k - 1), q p = q (k - 1) + ∑ j ∈ (Finset.univ : Finset (Fin k)).erase ⟨0, hk1⟩, (q (k - 1 - j.1) + q (k - 1 + j.1)) := by
    rw [show 2 * k - 1 = k + (k - 1) by omega, Finset.sum_range_add, show ∑ x ∈ Finset.range k, q x = ∑ x ∈ Finset.range (k - 1), q x + q (k - 1) by rw [← Finset.sum_range_succ, Nat.sub_add_cancel hk1], add_comm _ (q (k - 1)), add_assoc]; congr 1
    rw [Finset.sum_add_distrib]; congr 1
    · refine Finset.sum_bij (fun p _ => ⟨k - 1 - p, by omega⟩) (fun p hp => Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff]; rw [Finset.mem_range] at hp; omega, Finset.mem_univ _⟩)
        (fun p₁ hp₁ p₂ hp₂ h => by rw [Finset.mem_range] at hp₁ hp₂; have := congrArg Fin.val h; dsimp at this; omega)
        (fun j hj => ⟨k - 1 - j.1, Finset.mem_range.mpr (by have : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h); omega), Fin.ext (by dsimp; omega)⟩)
        (fun p hp => by rw [Finset.mem_range] at hp; dsimp; rw [show k - 1 - (k - 1 - p) = p by omega])
    · refine Finset.sum_bij (fun p hp => ⟨p + 1, by rw [Finset.mem_range] at hp; omega⟩) (fun p _ => Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩)
        (fun _ _ _ _ h => by have := congrArg Fin.val h; dsimp at this; omega)
        (fun j hj => ⟨j.1 - 1, Finset.mem_range.mpr (by have : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h); omega), Fin.ext (by have : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h); dsimp; omega)⟩)
        (fun p _ => by dsimp; rw [show k + p = k - 1 + (p + 1) by omega])
  let U : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun a b => if a.1 = b.1 then 1 else if a.1 + 2 = b.1 then -1 else 0
  have hU_det : U.det = 1 := by
    have hut : U.BlockTriangular id := fun i j hij => by have : j.1 < i.1 := hij; simp [U, show i.1 ≠ j.1 by omega, show i.1 + 2 ≠ j.1 by omega]
    rw [Matrix.det_of_isUpperTriangular hut]; exact Finset.prod_eq_one fun i _ => by simp [U]
  let ED : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun j r => (-1 : ℂ) ^ (k - 1 - j.1) * soEvenEPrime k θ r (k - 1 - j.1)
  let EC : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun j r => (-1 : ℂ) ^ (k - 1 - j.1) * soEvenEPrime k θ r (k - 1 - j.1) * (eSO 1 (θ r) - eSO (-1) (θ r))
  have hEC_eq : EC = ED * Matrix.diagonal (fun r => eSO 1 (θ r) - eSO (-1) (θ r)) := by ext j r; rw [Matrix.mul_diagonal]; rfl
  have hSymMul (μ' : Fin k → ℕ) : ((Matrix.of fun i j : Fin k => soEvenCompleteHomogInt k g ((μ' i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)) -
      soEvenCompleteHomogInt k g ((μ' i : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) - 2)) * (U * ED)).det =
      (Matrix.of fun r i : Fin k => let n : ℕ := μ' i + (k - 1 - i.1); if n = 0 then (1 : ℂ) else eSO (n : ℤ) (θ r) + eSO (-(n : ℤ)) (θ r)).det := by
    let M2 : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => soEvenCompleteHomogInt k g ((μ' i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)) - soEvenCompleteHomogInt k g ((μ' i : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) - 2)
    let M1 : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => if j.1 = 0 then hDiff ((μ' i : ℤ) - (i.1 : ℤ)) else hDiff ((μ' i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)) + hDiff ((μ' i : ℤ) - (i.1 : ℤ) - (j.1 : ℤ))
    have hM2U : M2 * U = M1 := by
      ext i j; rw [Matrix.mul_apply]
      by_cases hj0 : j.1 = 0
      · rw [Finset.sum_eq_single j (fun a _ ha => by simp [U, show a.1 ≠ j.1 from fun h => ha (Fin.ext h), show a.1 + 2 ≠ j.1 by omega]) (fun h => (h (Finset.mem_univ _)).elim)]; simp [U, M2, M1, hj0, hDiff]
      · by_cases hj1 : j.1 = 1
        · rw [Finset.sum_eq_single j (fun a _ ha => by simp [U, show a.1 ≠ j.1 from fun h => ha (Fin.ext h), show a.1 + 2 ≠ j.1 by omega]) (fun h => (h (Finset.mem_univ _)).elim)]
          simp only [U, ↓reduceIte, mul_one, M2, M1, Matrix.of_apply, hj1, one_ne_zero, hDiff, Nat.cast_one]; rw [show (μ' i : ℤ) - (i.1 : ℤ) + 1 - 2 = (μ' i : ℤ) - (i.1 : ℤ) - 1 by ring]; ring
        · let jm2 : Fin k := ⟨j.1 - 2, by omega⟩; have hne : j ≠ jm2 := fun h => by have := congrArg Fin.val h; dsimp [jm2] at this; omega
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ jm2⟩),
            Finset.sum_eq_zero (fun a ha => by have ha1 : a.1 ≠ j.1 := fun h => (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1 (Fin.ext h); have ha2 : a.1 + 2 ≠ j.1 := fun h => (Finset.mem_erase.mp ha).1 (Fin.ext (by dsimp [jm2]; omega)); simp [U, ha1, ha2]), add_zero]
          simp only [U, ↓reduceIte, mul_one, show jm2.1 ≠ j.1 by dsimp [jm2]; omega, show jm2.1 + 2 = j.1 by dsimp [jm2]; omega, mul_neg_one, M2, M1, Matrix.of_apply, hj0, hDiff, jm2]
          rw [show (μ' i : ℤ) - (i.1 : ℤ) + ((j.1 - 2 : ℕ) : ℤ) = (μ' i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ) - 2 by omega, show (μ' i : ℤ) - (i.1 : ℤ) - ((j.1 - 2 : ℕ) : ℤ) - 2 = (μ' i : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) by omega]; ring
    have hprod : M1 * ED = Matrix.of fun i r : Fin k => let n : ℕ := μ' i + (k - 1 - i.1); if n = 0 then (1 : ℂ) else eSO (n : ℤ) (θ r) + eSO (-(n : ℤ)) (θ r) := by
      ext i r; simp only [Matrix.mul_apply, Matrix.of_apply, ED, M1]; rw [← soEven_B_val hk1 θ r (μ' i + (k - 1 - i.1))]
      let q (p : ℕ) : ℂ := (-1 : ℂ) ^ p * soEvenEPrime k θ r p * hDiff (((μ' i + (k - 1 - i.1) : ℕ) : ℤ) - (p : ℤ))
      change _ = ∑ p ∈ Finset.range (2 * k - 1), q p
      rw [hsum_split q, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hk1⟩ : Fin k))]; congr 1
      · simp only [↓reduceIte, Nat.sub_zero, q]; rw [show (((μ' i + (k - 1 - i.1) : ℕ) : ℤ) - ((k - 1 : ℕ) : ℤ)) = (μ' i : ℤ) - (i.1 : ℤ) by omega]; ring
      · refine Finset.sum_congr rfl fun j hj => ?_; have hj0 : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        simp only [hj0, ↓reduceIte, q, hpal r j]
        rw [show (((μ' i + (k - 1 - i.1) : ℕ) : ℤ) - ((k - 1 - j.1 : ℕ) : ℤ)) = (μ' i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ) by omega,
          show (((μ' i + (k - 1 - i.1) : ℕ) : ℤ) - ((k - 1 + j.1 : ℕ) : ℤ)) = (μ' i : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) by omega]; ring
    rw [show M2 * (U * ED) = M1 * ED by rw [← Matrix.mul_assoc, hM2U], hprod, ← Matrix.det_transpose]; rfl
  have hED_det : ED.det = soEvenWeylDenom k θ := by
    have h0 := hSymMul 0; rw [Matrix.det_mul, Matrix.det_mul, hU_det, one_mul] at h0
    have h0det : (Matrix.of fun i j : Fin k => soEvenCompleteHomogInt k g (((0 : Fin k → ℕ) i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)) -
        soEvenCompleteHomogInt k g (((0 : Fin k → ℕ) i : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) - 2)).det = 1 := soEvenSymChar_zero k g
    rw [h0det, one_mul] at h0; rw [soEvenWeylDenom_eq_cosHalf_det]; simpa using h0
  have hSpMul (ν' : Fin k → ℕ) : ((Matrix.of fun i j : Fin k => if j.1 = 0 then soEvenCompleteHomogInt k g ((ν' i : ℤ) - (i.1 : ℤ))
      else soEvenCompleteHomogInt k g ((ν' i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)) + soEvenCompleteHomogInt k g ((ν' i : ℤ) - (i.1 : ℤ) - (j.1 : ℤ))) * EC).det =
      spWeylAlt k (fun i => ν' i + (k - i.1)) θ := by
    have hprod : (Matrix.of fun i j : Fin k => if j.1 = 0 then soEvenCompleteHomogInt k g ((ν' i : ℤ) - (i.1 : ℤ))
        else soEvenCompleteHomogInt k g ((ν' i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)) + soEvenCompleteHomogInt k g ((ν' i : ℤ) - (i.1 : ℤ) - (j.1 : ℤ))) * EC =
        Matrix.of fun i r : Fin k => eSO ((ν' i + (k - i.1) : ℕ) : ℤ) (θ r) - eSO (-((ν' i + (k - i.1) : ℕ) : ℤ)) (θ r) := by
      ext i r; simp only [Matrix.mul_apply, Matrix.of_apply, EC]; rw [← soEven_A_val hk1 θ r (ν' i + (k - i.1)), Finset.mul_sum]
      let q (p : ℕ) : ℂ := (eSO 1 (θ r) - eSO (-1) (θ r)) * ((-1 : ℂ) ^ p * soEvenEPrime k θ r p * soEvenCompleteHomogInt k g (((ν' i + (k - i.1) : ℕ) : ℤ) - 1 - (p : ℤ)))
      change _ = ∑ p ∈ Finset.range (2 * k - 1), q p
      rw [hsum_split q, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨0, hk1⟩ : Fin k))]; congr 1
      · simp only [↓reduceIte, Nat.sub_zero, q]; rw [show (((ν' i + (k - i.1) : ℕ) : ℤ) - 1 - ((k - 1 : ℕ) : ℤ)) = (ν' i : ℤ) - (i.1 : ℤ) by omega]; ring
      · refine Finset.sum_congr rfl fun j hj => ?_; have hj0 : j.1 ≠ 0 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext h)
        simp only [hj0, ↓reduceIte, q, hpal r j]
        rw [show (((ν' i + (k - i.1) : ℕ) : ℤ) - 1 - ((k - 1 - j.1 : ℕ) : ℤ)) = (ν' i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ) by omega,
          show (((ν' i + (k - i.1) : ℕ) : ℤ) - 1 - ((k - 1 + j.1 : ℕ) : ℤ)) = (ν' i : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) by omega]; ring
    rw [hprod, ← Matrix.det_transpose, spWeylAlt, spAlt_eq_det]; rfl
  have hEC_det : EC.det = spWeylDenom k θ := by
    have h0 := hSpMul 0; rw [Matrix.det_mul] at h0
    have h0det : (Matrix.of fun i j : Fin k => if j.1 = 0 then soEvenCompleteHomogInt k g (((0 : Fin k → ℕ) i : ℤ) - (i.1 : ℤ))
      else soEvenCompleteHomogInt k g (((0 : Fin k → ℕ) i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)) + soEvenCompleteHomogInt k g (((0 : Fin k → ℕ) i : ℤ) - (i.1 : ℤ) - (j.1 : ℤ))).det = 1 := soEvenSpChar_zero k g
    rw [h0det, one_mul] at h0; rw [spWeylDenom]; exact h0.trans (congrArg (fun s => spWeylAlt k s θ) (funext fun i => by simp [spRhoWeight]))
  have hfac : spWeylDenom k θ = soEvenWeylDenom k θ * ((-Complex.I) ^ k * (soEvenPfaffian k (soEvenTorus k θ) : ℂ)) := by
    rw [← hEC_det, hEC_eq, Matrix.det_mul, Matrix.det_diagonal, hED_det, soEvenPfaffian_torus_complex]
  refine ⟨?_, hfac, ?_⟩
  · unfold soEvenSymChar; rw [← hED_det, show ED.det = (U * ED).det by rw [Matrix.det_mul, hU_det, one_mul], mul_comm, ← Matrix.det_mul]; exact hSymMul μ
  · rw [← mul_assoc, ← hfac, ← hEC_det]; unfold soEvenSpChar; rw [mul_comm, ← Matrix.det_mul]; exact hSpMul ν

/-! ### 4. Dominant `D_k` Weights and All-Rank `SO(2k)` Class Characters `soEvenClassChar` -/

/-- Dominant `D_k` (`SO(2k)`) integral weight predicate: `lam_0 ≥ ⋯ ≥ lam_{k-2} ≥ |lam_{k-1}|`. -/
def SOEvenDomWeight (k : ℕ) (lam : Fin k → ℤ) : Prop :=
  (∀ i : Fin k, ∀ h : i.1 + 1 < k, lam i ≥ lam ⟨i.1 + 1, h⟩) ∧ (∀ hk : 2 ≤ k, lam ⟨k - 2, by omega⟩ ≥ |lam ⟨k - 1, by omega⟩|)
lemma soEvenDomWeight_zero (k : ℕ) : SOEvenDomWeight k 0 := ⟨fun _ _ => le_refl 0, fun _ => by simp⟩
lemma soEvenDomWeight_antitone {k : ℕ} {lam : Fin k → ℤ} (h : SOEvenDomWeight k lam) : Antitone lam := by
  intro i j hij
  have hstep : ∀ d : ℕ, ∀ a b : Fin k, a.1 + d = b.1 → lam b ≤ lam a := fun d => by
    induction d with
    | zero => intro a b hab; rw [Fin.ext hab]
    | succ d ih => intro a b hab; have h1 := h.1 ⟨a.1 + d, by omega⟩ (show (⟨a.1 + d, by omega⟩ : Fin k).1 + 1 < k by dsimp; omega); rw [show (⟨(⟨a.1 + d, by omega⟩ : Fin k).1 + 1, _⟩ : Fin k) = b from Fin.ext (by dsimp; omega)] at h1; exact le_trans h1 (ih a ⟨a.1 + d, by omega⟩ rfl)
  exact hstep (j.1 - i.1) i j (by omega)

/-- **All-Rank `SO(2k)` Class Character** combining `soEvenSymChar` and Pfaffian-weighted `soEvenSpChar`. -/
def soEvenClassChar (k : ℕ) (lam : Fin k → ℤ) (g : CompactSO (2 * k)) : ℂ :=
  if hk : k = 0 then 1
  else
    let μ : Fin k → ℕ := fun i => (|lam i|).toNat
    let last : ℤ := lam ⟨k - 1, by omega⟩
    if last = 0 then soEvenSymChar k μ g
    else ((1 : ℂ) / 2) * (soEvenSymChar k μ g + (if 0 < last then (1 : ℂ) else -1) * (-Complex.I) ^ k * (soEvenPfaffian k g : ℂ) * soEvenSpChar k (fun i => μ i - 1) g)

theorem soEvenClassChar_conj (k : ℕ) (lam : Fin k → ℤ) (h g : CompactSO (2 * k)) : soEvenClassChar k lam (h * g * h⁻¹) = soEvenClassChar k lam g := by
  unfold soEvenClassChar; split_ifs <;> simp [soEvenSymChar_conj, soEvenSpChar_conj, soEvenPfaffian_conj]
theorem continuous_soEvenClassChar (k : ℕ) (lam : Fin k → ℤ) : Continuous (soEvenClassChar k lam) := by
  unfold soEvenClassChar; by_cases hk : k = 0; · simp only [hk, ↓reduceDIte]; exact continuous_const
  · simp only [hk, ↓reduceDIte]; by_cases hlast : lam ⟨k - 1, by omega⟩ = 0
    · simp only [hlast, ↓reduceIte]; exact continuous_soEvenSymChar k _
    · simp only [hlast, ↓reduceIte]; exact continuous_const.mul ((continuous_soEvenSymChar k _).add ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_soEvenPfaffian k))).mul (continuous_soEvenSpChar k _)))
theorem soEvenClassChar_zero (k : ℕ) (g : CompactSO (2 * k)) : soEvenClassChar k 0 g = 1 := by
  unfold soEvenClassChar; by_cases hk : k = 0; · simp [hk]
  · simp only [hk, ↓reduceDIte, Pi.zero_apply, ↓reduceIte]; rw [show (fun _ : Fin k => (|0| : ℤ).toNat) = (0 : Fin k → ℕ) by ext; simp]; exact soEvenSymChar_zero k g

/-- **All-Rank Weyl Numerator Identity for `soEvenClassChar`:**
`soEvenWeylDenom k θ * soEvenClassChar k lam (soEvenTorus k θ) = soEvenAlt k (fun i => lam i + soEvenRhoWeight k i) θ`. -/
theorem soEvenWeylDenom_mul_soEvenClassChar (k : ℕ) (lam : Fin k → ℤ) (hdom : SOEvenDomWeight k lam) (θ : Fin k → ℝ) :
    soEvenWeylDenom k θ * soEvenClassChar k lam (soEvenTorus k θ) = soEvenAlt k (fun i => lam i + soEvenRhoWeight k i) θ := by
  by_cases hk : k = 0; · subst hk; simp [soEvenClassChar, soEvenWeylDenom, soEvenAlt_zero_eq_one]
  let μ : Fin k → ℕ := fun i => (|lam i|).toNat; let last : ℤ := lam ⟨k - 1, by omega⟩; let v : Fin k → ℤ := fun i => lam i + soEvenRhoWeight k i
  have hnonneg_lt : ∀ i : Fin k, i.1 < k - 1 → 0 ≤ lam i := fun i hi => by
    have hle := soEvenDomWeight_antitone hdom (show i ≤ ⟨k - 2, by omega⟩ from Fin.le_def.mpr (by dsimp; omega))
    have h2 := hdom.2 (by omega); have habs := abs_nonneg (lam ⟨k - 1, by omega⟩); omega
  have hμ_lt : ∀ i : Fin k, i.1 < k - 1 → (μ i : ℤ) = lam i := fun i hi => by have h0 := hnonneg_lt i hi; dsimp [μ]; rw [abs_of_nonneg h0]; omega
  have hμ_ge_last (i : Fin k) : |last| ≤ (μ i : ℤ) := by
    by_cases hi : i.1 < k - 1
    · have hle := soEvenDomWeight_antitone hdom (show i ≤ ⟨k - 2, by omega⟩ from Fin.le_def.mpr (by dsimp; omega))
      rw [hμ_lt i hi]; exact le_trans (hdom.2 (by omega)) hle
    · have heq : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega); rw [heq]; dsimp [μ, last]; omega
  have h2 := two_mul_soEvenAlt_eq_det_add_det k v θ
  change 2 * soEvenAlt k v θ = (Matrix.of fun r i : Fin k => eSO (v i) (θ r) + eSO (-v i) (θ r)).det + (Matrix.of fun r i : Fin k => eSO (v i) (θ r) - eSO (-v i) (θ r)).det at h2
  unfold soEvenClassChar; simp only [hk, ↓reduceDIte]
  by_cases hlast : last = 0
  · simp only [show lam ⟨k - 1, by omega⟩ = 0 from hlast, ↓reduceIte]
    have hcoup := (soEven_coupled_jacobiTrudi k μ 0 θ).1
    have hv_last : v ⟨k - 1, by omega⟩ = 0 := by simp [v, soEvenRhoWeight, show lam ⟨k - 1, by omega⟩ = 0 from hlast]
    have hdet_minus : (Matrix.of fun r i : Fin k => eSO (v i) (θ r) - eSO (-v i) (θ r)).det = 0 :=
      Matrix.det_eq_zero_of_column_eq_zero ⟨k - 1, by omega⟩ fun r => by simp [hv_last]
    rw [hdet_minus, add_zero] at h2
    let M : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun r i => let n : ℕ := μ i + (k - 1 - i.1); if n = 0 then (1 : ℂ) else eSO (n : ℤ) (θ r) + eSO (-(n : ℤ)) (θ r)
    have hcol : (Matrix.of fun r i : Fin k => eSO (v i) (θ r) + eSO (-v i) (θ r)) = M.updateCol ⟨k - 1, by omega⟩ ((2 : ℂ) • fun r => M r ⟨k - 1, by omega⟩) := by
      ext r i; by_cases hi : i = ⟨k - 1, by omega⟩
      · rw [hi]; simp [M, μ, v, soEvenRhoWeight, show lam ⟨k - 1, by omega⟩ = 0 from hlast, eSO]; ring
      · have hilt : i.1 < k - 1 := by have : i.1 ≠ k - 1 := fun h => hi (Fin.ext h); omega
        have hn0 : μ i + (k - 1 - i.1) ≠ 0 := by omega
        have hvi : v i = ((μ i + (k - 1 - i.1) : ℕ) : ℤ) := by dsimp [v, soEvenRhoWeight]; rw [hμ_lt i hilt]
        simp only [Matrix.of_apply, Matrix.updateCol_ne hi, M, hn0, ↓reduceIte, hvi]
    rw [hcol, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self] at h2
    exact mul_left_cancel₀ two_ne_zero (by rw [show 2 * soEvenAlt k (fun i => lam i + soEvenRhoWeight k i) θ = 2 * M.det from h2, ← hcoup])
  · simp only [show lam ⟨k - 1, by omega⟩ ≠ 0 from hlast, ↓reduceIte]
    let ν : Fin k → ℕ := fun i => μ i - 1
    have hμ_pos (i : Fin k) : 1 ≤ μ i := by have := hμ_ge_last i; have : 1 ≤ |last| := Int.one_le_abs hlast; omega
    obtain ⟨hDplus, _, hDminus⟩ := soEven_coupled_jacobiTrudi k μ ν θ
    have hDplus_eq : (Matrix.of fun r i : Fin k => let n : ℕ := μ i + (k - 1 - i.1); if n = 0 then (1 : ℂ) else eSO (n : ℤ) (θ r) + eSO (-(n : ℤ)) (θ r)).det =
        (Matrix.of fun r i : Fin k => eSO (v i) (θ r) + eSO (-v i) (θ r)).det := by
      congr 1; ext r i; simp only [Matrix.of_apply]; rw [if_neg (by have := hμ_pos i; omega : μ i + (k - 1 - i.1) ≠ 0)]
      by_cases hi : i.1 < k - 1
      · have hvi : v i = ((μ i + (k - 1 - i.1) : ℕ) : ℤ) := by dsimp [v, soEvenRhoWeight]; rw [hμ_lt i hi]
        rw [hvi]
      · have heq : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega); rw [heq]; simp only [Nat.sub_self, add_zero, v, soEvenRhoWeight, Int.ofNat_zero, add_zero]
        by_cases hpos : 0 < last; · rw [show (μ ⟨k - 1, by omega⟩ : ℤ) = last by dsimp [μ, last]; rw [abs_of_pos hpos]; omega]
        · have hneg : last < 0 := lt_of_le_of_ne (not_lt.mp hpos) hlast
          rw [show (μ ⟨k - 1, by omega⟩ : ℤ) = -last by dsimp [μ, last]; rw [abs_of_neg hneg]; omega, neg_neg, add_comm]
    have hDminus_eq : (if 0 < last then (1 : ℂ) else -1) * spWeylAlt k (fun i => ν i + (k - i.1)) θ = (Matrix.of fun r i : Fin k => eSO (v i) (θ r) - eSO (-v i) (θ r)).det := by
      rw [spWeylAlt, spAlt_eq_det]
      have hν_eq (i : Fin k) : ((ν i + (k - i.1) : ℕ) : ℤ) = (μ i : ℤ) + soEvenRhoWeight k i := by have hp := hμ_pos i; dsimp [ν, soEvenRhoWeight]; omega
      by_cases hpos : 0 < last
      · rw [if_pos hpos, one_mul]; congr 1; ext r i; simp only [Matrix.of_apply, hν_eq]
        have hvi : (μ i : ℤ) + soEvenRhoWeight k i = v i := by
          by_cases hi : i.1 < k - 1; · dsimp [v]; rw [hμ_lt i hi]
          · have heq : i = ⟨k - 1, by omega⟩ := Fin.ext (by dsimp; omega); rw [heq]; dsimp [v, μ, last] at hpos ⊢; rw [abs_of_pos hpos]; omega
        rw [hvi]
      · have hneg : last < 0 := lt_of_le_of_ne (not_lt.mp hpos) hlast; rw [if_neg hpos]
        let Ms : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun r i => eSO ((μ i : ℤ) + soEvenRhoWeight k i) (θ r) - eSO (-((μ i : ℤ) + soEvenRhoWeight k i)) (θ r)
        have hMeq : (Matrix.of fun r i : Fin k => eSO (v i) (θ r) - eSO (-v i) (θ r)) = Ms.updateCol ⟨k - 1, by omega⟩ ((-1 : ℂ) • fun r => Ms r ⟨k - 1, by omega⟩) := by
          ext r i; by_cases hi : i = ⟨k - 1, by omega⟩
          · rw [hi]; simp only [Matrix.of_apply, Matrix.updateCol_self, Pi.smul_apply, smul_eq_mul, Ms, v, soEvenRhoWeight, Nat.sub_self, Int.ofNat_zero, add_zero]
            rw [show (μ ⟨k - 1, by omega⟩ : ℤ) = -last by dsimp [μ, last]; rw [abs_of_neg hneg]; omega, neg_neg]; ring
          · have hilt : i.1 < k - 1 := by have : i.1 ≠ k - 1 := fun h => hi (Fin.ext h); omega
            simp only [Matrix.of_apply, Matrix.updateCol_ne hi, Ms, v, hμ_lt i hilt]
        rw [hMeq, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]; congr 1; congr 1; ext r i; simp [Ms, hν_eq]
    exact mul_left_cancel₀ two_ne_zero (by rw [show 2 * soEvenAlt k (fun i => lam i + soEvenRhoWeight k i) θ = _ from h2, ← hDplus_eq, ← hDminus_eq, ← hDplus, ← hDminus]; ring)

end
end EverythingIsALie.CompactLie