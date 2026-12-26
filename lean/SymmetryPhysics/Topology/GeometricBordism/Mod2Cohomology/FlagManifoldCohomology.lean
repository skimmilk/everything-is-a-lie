/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.ProjSubbundleLerayHirsch

/-!
# Orthogonal and Partial Flag Manifold Mod-2 Cohomology

Applies `ProjSubbundleLerayHirsch` to real orthogonal flag manifolds `OrthoFlags r N` and partial
flag manifolds `PartialFlags r k N` over `Grassmannian k N`:

1. **Orthogonal flags (`OrthoFlags r N`) and polynomial cohomology (`evalOrthoFlagsDeg_bijective`):**
   `OrthoFlags (r + 1) N → OrthoFlags r N` satisfies Leray–Hirsch with fiber `ℝℙ^{N - r - 1}`,
   identifying `H^m(OrthoFlags r N; 𝔽₂)` with the homogeneous degree-`m` polynomials
   `homogPoly r m ⊆ 𝔽₂[x₁, …, x_r]` for all `m < N - r`.
2. **Partial flags (`PartialFlags r k N`) and unconditional splitting injection:**
   `PartialFlags (r + 1) k N → PartialFlags r k N` satisfies Leray–Hirsch with fiber
   `ℝℙ^{k - r - 1}`, with `PartialFlags 0 k N ≃ₜ Gr_k(ℝ^N)` and
   `PartialFlags k k N ≃ₜ OrthoFlags k N`, yielding unconditional injectivity of
   `orthoFlagsSumProj^* : H^m(Gr_k(ℝ^N); 𝔽₂) → H^m(OrthoFlags k N; 𝔽₂)` in every degree `m`.
-/

noncomputable section

open CategoryTheory Matrix Opposite Simplicial FiberBundle Topology Metric Set Function
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.FlagCohomology

open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.GrassmannianCohomology
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.Mod2CohomologyRing
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

/-! ### 1. Orthogonal Flag Manifolds `OrthoFlags r N` -/

/-- The manifold of `r`-tuples of mutually orthogonal lines in `ℝ^N`. -/
abbrev OrthoFlags (r N : ℕ) : Type :=
  {p : Fin r → Grassmannian 1 N // ∀ i j : Fin r, i ≠ j → (p i).1 * (p j).1 = 0}

instance instCompactSpaceOrthoFlags (r N : ℕ) : CompactSpace (OrthoFlags r N) := by
  have heq : (Set.ofPred fun p : Fin r → Grassmannian 1 N => ∀ i j : Fin r, i ≠ j → (p i).1 * (p j).1 = 0) =
      ⋂ i : Fin r, ⋂ j : Fin r, ⋂ (_ : i ≠ j), Set.ofPred fun p : Fin r → Grassmannian 1 N => (p i).1 * (p j).1 = 0 := by
    ext p; simp
  have hclosed : IsClosed (Set.ofPred fun p : Fin r → Grassmannian 1 N => ∀ i j : Fin r, i ≠ j → (p i).1 * (p j).1 = 0) := by
    rw [heq]; exact isClosed_iInter fun i => isClosed_iInter fun j => isClosed_iInter fun _ =>
      isClosed_eq ((continuous_grassmannian_val.comp (continuous_apply i)).matrix_mul
        (continuous_grassmannian_val.comp (continuous_apply j))) continuous_const
  exact isCompact_iff_compactSpace.mp hclosed.isCompact

/-- Sum-of-projectors map `OrthoFlags r N → Grassmannian r N`. -/
def orthoFlagsSumProj (r N : ℕ) : C(OrthoFlags r N, Grassmannian r N) :=
  ⟨fun p => ⟨∑ i : Fin r, (p.1 i).1, ⟨by simp [Matrix.transpose_sum, fun i => (p.1 i).2.1],
    by
      rw [Finset.sum_mul]
      refine (Finset.sum_congr rfl fun i _ => ?_).trans rfl
      rw [Finset.mul_sum, Finset.sum_eq_single i]
      · exact (p.1 i).2.2.1
      · intro j _ hji; exact p.2 i j hji.symm
      · intro h; exact absurd (Finset.mem_univ _) h,
    by rw [Matrix.trace_sum]; simp [fun i => (p.1 i).2.2.2]⟩⟩,
    (continuous_finsetSum Finset.univ fun i _ =>
      continuous_grassmannian_val.comp ((continuous_apply i).comp continuous_subtype_val)).subtype_mk _⟩

/-- Forget the last line `OrthoFlags (r + 1) N → OrthoFlags r N`. -/
def orthoFlagsDrop (r N : ℕ) : C(OrthoFlags (r + 1) N, OrthoFlags r N) :=
  ⟨fun p => ⟨fun i => p.1 i.castSucc, fun i j hij => p.2 i.castSucc j.castSucc (fun h => hij (Fin.castSucc_injective r h))⟩,
    (continuous_pi fun i => (continuous_apply i.castSucc).comp continuous_subtype_val).subtype_mk _⟩

/-- Coordinate line map `OrthoFlags r N → Grassmannian 1 N`. -/
def orthoFlagsLine (r N : ℕ) (i : Fin r) : C(OrthoFlags r N, Grassmannian 1 N) :=
  ⟨fun p => p.1 i, (continuous_apply i).comp continuous_subtype_val⟩

/-- The `i`-th tautological line class `x_i = w₁(L_i) ∈ H¹(OrthoFlags r N; 𝔽₂)`. -/
def orthoFlagsXi (r N : ℕ) (i : Fin r) : topCohomology (OrthoFlags r N) 1 :=
  Mod2CapProduct.cohomologyMap (topSSetMap (orthoFlagsLine r N i)) 1 (bundleSWClass 1 (TautFiber 1 N) 1)

private lemma orthoFlags_orth_iff_sum {r N : ℕ} (p : OrthoFlags r N) (Q : Grassmannian 1 N) :
    (∀ i : Fin r, (p.1 i).1 * Q.1 = 0) ↔ (1 - (orthoFlagsSumProj r N p).1) * Q.1 = Q.1 := by
  constructor
  · intro h
    rw [sub_mul, Matrix.one_mul, show (orthoFlagsSumProj r N p).1 * Q.1 = 0 from by
      change (∑ i : Fin r, (p.1 i).1) * Q.1 = 0; rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun i _ => h i, sub_zero]
  · intro h i
    have hsum0 : (orthoFlagsSumProj r N p).1 * Q.1 = 0 := by rw [sub_mul, Matrix.one_mul, sub_eq_self] at h; exact h
    have hiP : (p.1 i).1 * (orthoFlagsSumProj r N p).1 = (p.1 i).1 := by
      change (p.1 i).1 * ∑ j : Fin r, (p.1 j).1 = (p.1 i).1
      rw [Finset.mul_sum, Finset.sum_eq_single i (fun j _ hji => p.2 i j hji.symm) (fun h => absurd (Finset.mem_univ _) h)]
      exact (p.1 i).2.2.1
    rw [← hiP, Matrix.mul_assoc, hsum0, Matrix.mul_zero]

/-- `OrthoFlags (r + 1) N` satisfies Leray–Hirsch with fiber `ℝℙ^{N - r - 1}` over `OrthoFlags r N`. -/
theorem orthoFlagsStep_lerayHirsch_bijective {r N : ℕ} (hr : r < N) (m : ℕ) :
    Function.Bijective (realLerayHirschMap (orthoFlagsDrop r N) (orthoFlagsXi (r + 1) N (Fin.last r)) (N - r) m) := by
  have hd : (N - r - 1) + 1 = N - r := by omega
  have hR_mem : ∀ p : OrthoFlags r N,
      (1 - (orthoFlagsSumProj r N p).1)ᵀ = 1 - (orthoFlagsSumProj r N p).1 ∧
      (1 - (orthoFlagsSumProj r N p).1) * (1 - (orthoFlagsSumProj r N p).1) = 1 - (orthoFlagsSumProj r N p).1 ∧
      (1 - (orthoFlagsSumProj r N p).1).trace = ((N - r - 1 + 1 : ℕ) : ℝ) := fun p => by
    have h := (grassmannianCompl (Nat.le_of_lt hr) (orthoFlagsSumProj r N p)).2
    exact ⟨h.1, h.2.1, h.2.2.trans (congrArg Nat.cast hd.symm)⟩
  let R : C(OrthoFlags r N, Grassmannian ((N - r - 1) + 1) N) :=
    ⟨fun p => ⟨1 - (orthoFlagsSumProj r N p).1, hR_mem p⟩,
      (continuous_const.sub (continuous_grassmannian_val.comp (orthoFlagsSumProj r N).continuous)).subtype_mk hR_mem⟩
  let e : OrthoFlags (r + 1) N ≃ₜ ProjSubbundle R :=
    { toFun := fun p => ⟨(orthoFlagsDrop r N p, p.1 (Fin.last r)),
        (orthoFlags_orth_iff_sum (orthoFlagsDrop r N p) (p.1 (Fin.last r))).mp
          fun i => p.2 i.castSucc (Fin.last r) (Fin.castSucc_ne_last i)⟩
      invFun := fun q => ⟨Fin.snoc q.1.1.1 q.1.2, fun i j hij => by
        revert hij; refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j <;> intro hij
        · exact absurd rfl hij
        · rw [Fin.snoc_last, Fin.snoc_castSucc]
          have h0 := (orthoFlags_orth_iff_sum q.1.1 q.1.2).mpr q.2 b
          simpa [Matrix.transpose_mul, (q.1.1.1 b).2.1, q.1.2.2.1] using congrArg Matrix.transpose h0
        · rw [Fin.snoc_castSucc, Fin.snoc_last]; exact (orthoFlags_orth_iff_sum q.1.1 q.1.2).mpr q.2 a
        · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact q.1.1.2 a b fun h => hij (congrArg Fin.castSucc h)⟩
      left_inv := fun p => Subtype.ext (funext fun i =>
        Fin.lastCases (by simp [Fin.snoc_last]) (fun a => by change Fin.snoc (α := fun _ => Grassmannian 1 N) (fun j => p.1 j.castSucc) (p.1 (Fin.last r)) a.castSucc = p.1 a.castSucc; simp [Fin.snoc_castSucc]) i)
      right_inv := fun q => Subtype.ext (Prod.ext (Subtype.ext (funext fun a => by change Fin.snoc (α := fun _ => Grassmannian 1 N) q.1.1.1 q.1.2 a.castSucc = q.1.1.1 a; simp [Fin.snoc_castSucc]))
        (by change Fin.snoc (α := fun _ => Grassmannian 1 N) q.1.1.1 q.1.2 (Fin.last r) = q.1.2; simp [Fin.snoc_last]))
      continuous_toFun := ((orthoFlagsDrop r N).continuous.prodMk (orthoFlagsLine (r + 1) N (Fin.last r)).continuous).subtype_mk _
      continuous_invFun := (continuous_pi fun i => Fin.lastCases
        (by
          have h : (fun q : ProjSubbundle R => Fin.snoc (α := fun _ => Grassmannian 1 N) q.1.1.1 q.1.2 (Fin.last r)) = fun q => q.1.2 :=
            funext fun _ => Fin.snoc_last _ _
          rw [h]; exact continuous_snd.comp continuous_subtype_val)
        (fun a => by
          have h : (fun q : ProjSubbundle R => Fin.snoc (α := fun _ => Grassmannian 1 N) q.1.1.1 q.1.2 a.castSucc) = fun q => q.1.1.1 a :=
            funext fun _ => Fin.snoc_castSucc _ _ a
          rw [h]; exact (continuous_apply a).comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))) i).subtype_mk _ }
  have hbij := rlh_bijective_of_homeo (orthoFlagsDrop r N) (projSubbundleProj R)
    (orthoFlagsXi (r + 1) N (Fin.last r)) (projSubbundleXi R) (Homeomorph.refl _) e (fun _ => rfl)
    (topCohomologyMap_comp_eq_t (f := ⟨e, e.continuous⟩) (g := projSubbundleLine R)
      (h := orthoFlagsLine (r + 1) N (Fin.last r)) (fun _ => rfl) 1 (bundleSWClass 1 (TautFiber 1 N) 1)).symm
    ((N - r - 1) + 1) m (projSubbundle_lerayHirsch_bijective R m)
  exact hd ▸ hbij

/-! ### 2. Homogeneous Polynomial Cohomology of `OrthoFlags r N` -/

/-- Homogeneous degree-`m` polynomials in `r` variables over `𝔽₂`. -/
def homogPoly (r m : ℕ) : Submodule (ZMod 2) (MvPolynomial (Fin r) (ZMod 2)) where
  carrier := Set.ofPred fun P => ∀ d ∈ P.support, ∑ i : Fin r, d i = m
  add_mem' {P Q} hP hQ d hd := (Finset.mem_union.mp (MvPolynomial.support_add hd)).elim (hP d) (hQ d)
  zero_mem' d hd := by simp at hd
  smul_mem' c {P} hP d hd := hP d (MvPolynomial.support_smul hd)

/-- Ring evaluation `MvPolynomial (Fin r) (ZMod 2) →ₐ[ZMod 2] H^*(OrthoFlags r N; 𝔽₂)` sending `X i ↦ x_i`. -/
def evalOrthoFlagsRing (r N : ℕ) :
    MvPolynomial (Fin r) (ZMod 2) →ₐ[ZMod 2] Mod2CohomologyRing (TopCat.of (OrthoFlags r N)) :=
  MvPolynomial.aeval fun i : Fin r => topToRing (OrthoFlags r N) 1 (orthoFlagsXi r N i)

/-- Degree-`m` evaluation `homogPoly r m →ₗ[ZMod 2] H^m(OrthoFlags r N; 𝔽₂)`. -/
def evalOrthoFlagsDeg (r N m : ℕ) :
    homogPoly r m →ₗ[ZMod 2] topCohomology (OrthoFlags r N) m where
  toFun P := (topCohomologyEquivSingular (OrthoFlags r N) m).symm (evalOrthoFlagsRing r N P.1 m)
  map_add' P Q := by simp [map_add, DirectSum.add_apply]
  map_smul' c P := by simp [map_smul, DirectSum.smul_apply]

lemma topToRing_evalOrthoFlagsDeg (r N m : ℕ) (P : homogPoly r m) :
    topToRing (OrthoFlags r N) m (evalOrthoFlagsDeg r N m P) = evalOrthoFlagsRing r N P.1 := by
  have hhom : ∀ (d : Fin r →₀ ℕ) (c : ZMod 2), ∑ i : Fin r, d i = m →
      ∃ y : topCohomology (OrthoFlags r N) m, evalOrthoFlagsRing r N (MvPolynomial.monomial d c) = topToRing (OrthoFlags r N) m y := by
    intro d c hd
    have hprod : ∀ (s : Finset (Fin r)), ∃ y : topCohomology (OrthoFlags r N) (∑ i ∈ s, d i),
        ∏ i ∈ s, topToRing (OrthoFlags r N) 1 (orthoFlagsXi r N i) ^ d i = topToRing (OrthoFlags r N) (∑ i ∈ s, d i) y := by
      intro s; induction s using Finset.induction_on with
      | empty => exact ⟨topCohomologyCast (Finset.sum_empty (f := fun i => d i)).symm (cohomologyOne _),
          by rw [Finset.prod_empty, topToRing_cast, topToRing_one]⟩
      | @insert a s ha ih =>
        rcases ih with ⟨ys, hys⟩
        have hpow : ∀ e : ℕ, topToRing (OrthoFlags r N) 1 (orthoFlagsXi r N a) ^ e =
            topToRing (OrthoFlags r N) e (cupPow1 (orthoFlagsXi r N a) e) := fun e => by
          induction e with
          | zero => rw [pow_zero, cupPow1_zero, topToRing_one]
          | succ e ihe => rw [pow_succ, ihe, topToRing_mul]; rfl
        refine ⟨topCohomologyCast (Finset.sum_insert ha).symm (cup (topSSet _) (cupPow1 (orthoFlagsXi r N a) (d a)) ys), ?_⟩
        rw [Finset.prod_insert ha, topToRing_cast, hpow, hys, topToRing_mul]
    rcases hprod Finset.univ with ⟨y, hy⟩
    refine ⟨c • topCohomologyCast hd y, ?_⟩
    rw [evalOrthoFlagsRing, MvPolynomial.aeval_monomial,
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      hy, map_smul, topToRing_cast, Algebra.smul_def]
  have hP : ∃ y : topCohomology (OrthoFlags r N) m, evalOrthoFlagsRing r N P.1 = topToRing (OrthoFlags r N) m y := by
    rw [P.1.as_sum, map_sum]
    have hterm : ∀ d ∈ P.1.support, ∃ y : topCohomology (OrthoFlags r N) m,
        evalOrthoFlagsRing r N (MvPolynomial.monomial d (MvPolynomial.coeff d P.1)) = topToRing (OrthoFlags r N) m y :=
      fun d hd => hhom d (MvPolynomial.coeff d P.1) (P.2 d hd)
    choose yf hyf using hterm
    exact ⟨∑ d ∈ P.1.support.attach, yf d.1 d.2, by
      rw [map_sum, ← Finset.sum_attach P.1.support]; exact Finset.sum_congr rfl fun d _ => hyf d.1 d.2⟩
  rcases hP with ⟨y, hy⟩
  rw [hy]; apply congrArg (topToRing (OrthoFlags r N) m)
  change (topCohomologyEquivSingular _ m).symm ((evalOrthoFlagsRing r N P.1) m) = y
  rw [hy, topToRing_apply, DirectSum.of_eq_same, LinearEquiv.symm_apply_apply]

private lemma homogPoly_split_equiv (r N m : ℕ) (hm : m < N - (r + 1)) :
    ∃ ePoly : homogPoly (r + 1) m ≃ₗ[ZMod 2] ∀ i : {i : Fin (N - r) // i.1 ≤ m}, homogPoly r (m - i.1),
      ∀ P : homogPoly (r + 1) m,
        P.1 = ∑ i : {i : Fin (N - r) // i.1 ≤ m},
          MvPolynomial.rename Fin.castSucc (ePoly P i).1 * MvPolynomial.X (Fin.last r) ^ i.1.1 := by
  let initExp (d : Fin (r + 1) →₀ ℕ) : Fin r →₀ ℕ := Finsupp.equivFunOnFinite.symm fun a => d a.castSucc
  let snocExp (d : Fin r →₀ ℕ) (j : ℕ) : Fin (r + 1) →₀ ℕ :=
    d.mapDomain Fin.castSucc + Finsupp.single (Fin.last r) j
  have hsnoc_cast : ∀ d j (a : Fin r), snocExp d j a.castSucc = d a := fun d j a => by
    simp [snocExp, Finsupp.mapDomain_apply (Fin.castSucc_injective r), Fin.castSucc_ne_last]
  have hsnoc_last : ∀ d j, snocExp d j (Fin.last r) = j := fun d j => by
    simp only [snocExp, Finsupp.add_apply, Finsupp.single_eq_same]
    rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨a, ha⟩; exact Fin.castSucc_ne_last a ha), zero_add]
  have hsnoc_init : ∀ d, snocExp (initExp d) (d (Fin.last r)) = d := fun d => Finsupp.ext fun i =>
    Fin.lastCases (hsnoc_last _ _) (fun a => hsnoc_cast _ _ a) i
  let splitPoly (P : homogPoly (r + 1) m) (i : {i : Fin (N - r) // i.1 ≤ m}) : homogPoly r (m - i.1) :=
    ⟨∑ d ∈ P.1.support.image initExp, MvPolynomial.monomial d (MvPolynomial.coeff (snocExp d i.1.1) P.1), by
      intro d hd
      rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hd) with ⟨d', _, hdd'⟩
      have hdeq : d = d' := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hdd')
      subst hdeq
      have hc : MvPolynomial.coeff (snocExp d i.1.1) P.1 ≠ 0 := fun h0 => by
        rw [h0, MvPolynomial.monomial_zero] at hdd'; simp at hdd'
      have hsum := P.2 (snocExp d i.1.1) (MvPolynomial.mem_support_iff.mpr hc)
      rw [Fin.sum_univ_castSucc, hsnoc_last] at hsum
      have hcast : ∑ a : Fin r, snocExp d i.1.1 a.castSucc = ∑ a : Fin r, d a :=
        Finset.sum_congr rfl fun a _ => hsnoc_cast d i.1.1 a
      rw [hcast] at hsum; omega⟩
  have hsplit_coeff : ∀ (P : homogPoly (r + 1) m) (i : {i : Fin (N - r) // i.1 ≤ m}) (d : Fin r →₀ ℕ),
      MvPolynomial.coeff d (splitPoly P i).1 = MvPolynomial.coeff (snocExp d i.1.1) P.1 := fun P i d => by
    simp only [splitPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    by_cases hmem : d ∈ P.1.support.image initExp
    · rw [Finset.sum_eq_single d (fun _ _ hne => if_neg hne) (fun h => absurd hmem h), if_pos rfl]
    · rw [Finset.sum_eq_zero fun b hb => if_neg (by rintro rfl; exact hmem hb)]
      symm; by_contra hc
      exact hmem (Finset.mem_image.mpr ⟨snocExp d i.1.1, MvPolynomial.mem_support_iff.mpr hc,
        Finsupp.ext fun a => hsnoc_cast d i.1.1 a⟩)
  let mergePoly (c : ∀ i : {i : Fin (N - r) // i.1 ≤ m}, homogPoly r (m - i.1)) : homogPoly (r + 1) m :=
    ⟨∑ i : {i : Fin (N - r) // i.1 ≤ m},
        MvPolynomial.rename Fin.castSucc (c i).1 * MvPolynomial.X (Fin.last r) ^ i.1.1, by
      intro d hd
      rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hd) with ⟨i, _, hdi⟩
      rw [MvPolynomial.X_pow_eq_monomial] at hdi
      rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hdi) with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
      rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hd₂)]
      have hd1_mem : ∃ e ∈ (c i).1.support, e.mapDomain Fin.castSucc = d₁ := by
        by_contra hnone; push Not at hnone
        exact (MvPolynomial.mem_support_iff.mp hd₁) (MvPolynomial.coeff_rename_eq_zero _ _ _ fun e he => by
          by_contra hc; exact hnone e (MvPolynomial.mem_support_iff.mpr hc) he)
      rcases hd1_mem with ⟨e, he, rfl⟩
      have hesum := (c i).2 e he
      rw [Fin.sum_univ_castSucc]
      have h1 : ∑ a : Fin r, (e.mapDomain Fin.castSucc + Finsupp.single (Fin.last r) i.1.1) a.castSucc = ∑ a : Fin r, e a :=
        Finset.sum_congr rfl fun a _ => hsnoc_cast e i.1.1 a
      have h2 : (e.mapDomain Fin.castSucc + Finsupp.single (Fin.last r) i.1.1) (Fin.last r) = i.1.1 := hsnoc_last e i.1.1
      rw [h1, h2, hesum]; have := i.2; omega⟩
  have hmerge_coeff : ∀ (c : ∀ i : {i : Fin (N - r) // i.1 ≤ m}, homogPoly r (m - i.1)) (d : Fin (r + 1) →₀ ℕ),
      MvPolynomial.coeff d (mergePoly c).1 =
        ∑ i : {i : Fin (N - r) // i.1 ≤ m}, if d (Fin.last r) = i.1.1 then MvPolynomial.coeff (initExp d) (c i).1 else 0 := fun c d => by
    simp only [mergePoly, MvPolynomial.coeff_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial_mul']
    split_ifs with hle hlast hlast
    · have hsub : d - Finsupp.single (Fin.last r) i.1.1 = (initExp d).mapDomain Fin.castSucc := Finsupp.ext fun a =>
        Fin.lastCases (by rw [Finsupp.tsub_apply, Finsupp.single_eq_same, hlast, Nat.sub_self,
          Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨b, hb⟩; exact Fin.castSucc_ne_last b hb)])
          (fun b => by simp [Finsupp.mapDomain_apply (Fin.castSucc_injective r), Fin.castSucc_ne_last, initExp]) a
      rw [hsub, MvPolynomial.coeff_rename_mapDomain _ (Fin.castSucc_injective r), one_mul]
    · rw [MvPolynomial.coeff_rename_eq_zero _ _ _ fun e he => by
        have h0 := congrArg (fun f : Fin (r + 1) →₀ ℕ => f (Fin.last r)) he
        rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨b, hb⟩; exact Fin.castSucc_ne_last b hb),
          Finsupp.tsub_apply, Finsupp.single_eq_same] at h0
        have hle' : i.1.1 ≤ d (Fin.last r) := by simpa using hle (Fin.last r)
        omega, mul_zero]
    · exfalso; exact hle fun a => Fin.lastCases (by simp [hlast]) (fun b => by simp [Fin.castSucc_ne_last]) a
    · rfl
  let ePoly : homogPoly (r + 1) m ≃ₗ[ZMod 2] ∀ i : {i : Fin (N - r) // i.1 ≤ m}, homogPoly r (m - i.1) :=
    { toFun := splitPoly, invFun := mergePoly
      map_add' := fun P Q => funext fun i => Subtype.ext (by ext d; simp [hsplit_coeff, MvPolynomial.coeff_add])
      map_smul' := fun c P => funext fun i => Subtype.ext (by ext d; simp [hsplit_coeff, MvPolynomial.coeff_smul])
      left_inv := fun P => Subtype.ext (by
        ext d; rw [hmerge_coeff]
        by_cases hmem : d ∈ P.1.support
        · have hsum := P.2 d hmem
          have hle : d (Fin.last r) ≤ m := by rw [Fin.sum_univ_castSucc] at hsum; omega
          let i0 : {i : Fin (N - r) // i.1 ≤ m} := ⟨⟨d (Fin.last r), by omega⟩, hle⟩
          rw [Finset.sum_eq_single i0 (fun i _ hne => if_neg fun h => hne (Subtype.ext (Fin.ext h.symm)))
            (fun h => absurd (Finset.mem_univ _) h), if_pos rfl, hsplit_coeff, hsnoc_init]
        · rw [MvPolynomial.notMem_support_iff.mp hmem]; refine Finset.sum_eq_zero fun i _ => ?_
          split_ifs with hlast
          · rw [hsplit_coeff, ← hlast, hsnoc_init, MvPolynomial.notMem_support_iff.mp hmem]
          · rfl)
      right_inv := fun c => funext fun i => Subtype.ext (by
        ext d; rw [hsplit_coeff, hmerge_coeff]
        rw [Finset.sum_eq_single i (fun j _ hji => if_neg fun h => hji (Subtype.ext (Fin.ext (by rw [← h, hsnoc_last]))))
          (fun h => absurd (Finset.mem_univ _) h), if_pos (hsnoc_last d i.1.1)]
        have hinit : initExp (snocExp d i.1.1) = d := Finsupp.ext fun a => hsnoc_cast d i.1.1 a
        rw [hinit]) }
  exact ⟨ePoly, fun P => congrArg Subtype.val (ePoly.symm_apply_apply P).symm⟩

/-- **Polynomial cohomology of orthogonal flag manifolds:** `evalOrthoFlagsDeg r N m` is
bijective for all `m < N - r`. -/
theorem evalOrthoFlagsDeg_bijective (r N m : ℕ) (hm : m < N - r) :
    Function.Bijective (evalOrthoFlagsDeg r N m) := by
  induction r generalizing m with
  | zero =>
    let e0 : OrthoFlags 0 N ≃ₜ PUnit.{1} :=
      ⟨⟨fun _ => PUnit.unit, fun _ => ⟨Fin.elim0, fun i => Fin.elim0 i⟩,
        fun p => Subtype.ext (funext fun i => Fin.elim0 i), fun _ => rfl⟩, continuous_const, continuous_const⟩
    cases m with
    | zero =>
      refine ⟨fun P Q hPQ => ?_, fun y => ?_⟩
      · have h1 := congrArg (topToRing (OrthoFlags 0 N) 0) hPQ
        rw [topToRing_evalOrthoFlagsDeg, topToRing_evalOrthoFlagsDeg] at h1
        have hC : ∀ R : homogPoly 0 0, R.1 = MvPolynomial.C (MvPolynomial.coeff 0 R.1) := fun R => by
          ext d; rw [MvPolynomial.coeff_C, show d = 0 from Finsupp.ext fun i => Fin.elim0 i, if_pos rfl]
        have hP0 := hC P; have hQ0 := hC Q
        rw [hP0, hQ0, evalOrthoFlagsRing, MvPolynomial.aeval_C, MvPolynomial.aeval_C] at h1
        have hne : (1 : Mod2CohomologyRing (TopCat.of (OrthoFlags 0 N))) ≠ 0 := fun h10 => by
          have := congrArg (fun r => (topCohomologyEquivSingular _ 0).symm (r 0)) h10
          rw [← topToRing_one, topToRing_apply, DirectSum.of_eq_same, DirectSum.zero_apply, map_zero,
            LinearEquiv.symm_apply_apply] at this
          exact one_ne_zero (congrFun (congrArg Subtype.val ((Submodule.Quotient.mk_eq_zero _).mp this))
            (((TopCat.of (OrthoFlags 0 N)).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => e0.symm PUnit.unit, continuous_const⟩))
        apply Subtype.ext; rw [hP0, hQ0]; congr 1
        rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (MvPolynomial.coeff 0 P.1) with hP' | hP' <;>
          rcases (by decide : ∀ c : ZMod 2, c = 0 ∨ c = 1) (MvPolynomial.coeff 0 Q.1) with hQ' | hQ'
        · rw [hP', hQ']
        · exfalso; rw [hP', hQ', map_zero, map_one] at h1; exact hne h1.symm
        · exfalso; rw [hP', hQ', map_zero, map_one] at h1; exact hne h1
        · rw [hP', hQ']
      · refine Quotient.inductionOn' y fun α => ?_
        let σ₀ : (topSSet (OrthoFlags 0 N)) _⦋0⦌ :=
          ((TopCat.of (OrthoFlags 0 N)).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => e0.symm PUnit.unit, continuous_const⟩
        refine ⟨⟨MvPolynomial.C (α.1 σ₀), fun d _ => by simp⟩, ?_⟩
        apply topToRing_injective; rw [topToRing_evalOrthoFlagsDeg]
        have hy : (Quotient.mk'' α : topCohomology (OrthoFlags 0 N) 0) = α.1 σ₀ • cohomologyOne (topSSet (OrthoFlags 0 N)) := by
          change cohomologyMk (topSSet (OrthoFlags 0 N)) 0 α = α.1 σ₀ • cohomologyMk (topSSet (OrthoFlags 0 N)) 0 _
          rw [← map_smul]; congr 1; apply Subtype.ext; funext σ
          have hσ : σ = σ₀ := ((TopCat.of (OrthoFlags 0 N)).toSSetObjEquiv (op ⦋0⦌)).injective
            (ContinuousMap.ext fun _ => e0.injective rfl)
          rw [hσ]; change α.1 σ₀ = α.1 σ₀ * 1; rw [mul_one]
        rw [hy, map_smul, topToRing_one, evalOrthoFlagsRing, MvPolynomial.aeval_C, Algebra.algebraMap_eq_smul_one]
    | succ m =>
      have : Subsingleton (homogPoly 0 (m + 1)) := ⟨fun P Q => Subtype.ext (by
        have h0 : ∀ R : homogPoly 0 (m + 1), R.1 = 0 := fun R => MvPolynomial.support_eq_empty.mp
          (Finset.eq_empty_of_forall_notMem fun d hd => by have := R.2 d hd; simp at this)
        rw [h0 P, h0 Q])⟩
      have hsub : Subsingleton (topCohomology (OrthoFlags 0 N) (m + 1)) := by
        have := punit_cohomology_pos_subsingleton m
        exact ⟨fun a b => (topCohomologyHomeoEquiv e0 (m + 1)).symm.injective (Subsingleton.elim _ _)⟩
      exact ⟨fun _ _ _ => Subsingleton.elim _ _, fun y => ⟨0, Subsingleton.elim _ y⟩⟩
  | succ r ih =>
    have hrN : r < N := by omega
    obtain ⟨ePoly, hePoly⟩ := homogPoly_split_equiv r N m hm
    have hcomp : ∀ P : homogPoly (r + 1) m,
        evalOrthoFlagsDeg (r + 1) N m P =
          realLerayHirschMap (orthoFlagsDrop r N) (orthoFlagsXi (r + 1) N (Fin.last r)) (N - r) m
            (fun i => evalOrthoFlagsDeg r N (m - i.1) (ePoly P i)) := fun P => by
      apply topToRing_injective
      rw [topToRing_evalOrthoFlagsDeg, hePoly P, map_sum]
      change _ = topToRing (OrthoFlags (r + 1) N) m (∑ i : {i : Fin (N - r) // i.1 ≤ m}, _)
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, topToRing_cast, ← topToRing_mul, ← topToRing_pullback, topToRing_evalOrthoFlagsDeg]
      have hren : ∀ Q : MvPolynomial (Fin r) (ZMod 2),
          evalOrthoFlagsRing (r + 1) N (MvPolynomial.rename Fin.castSucc Q) =
            pullbackAlgHom (TopCat.ofHom (orthoFlagsDrop r N)) (evalOrthoFlagsRing r N Q) := fun Q => by
        induction Q using MvPolynomial.induction_on with
        | C c => simp [evalOrthoFlagsRing]
        | add a b ha hb => simp [map_add, ha, hb]
        | mul_X a j ha =>
          rw [map_mul, MvPolynomial.rename_X, map_mul, map_mul, ha, map_mul]; congr 1
          simp only [evalOrthoFlagsRing, MvPolynomial.aeval_X]
          rw [topToRing_pullback]
          exact congrArg (topToRing _ 1) (topCohomologyMap_comp_eq_t (f := orthoFlagsDrop r N)
            (g := orthoFlagsLine r N j) (h := orthoFlagsLine (r + 1) N j.castSucc)
            (fun _ => rfl) 1 (bundleSWClass 1 (TautFiber 1 N) 1)).symm
      have hpow : ∀ e : ℕ, evalOrthoFlagsRing (r + 1) N (MvPolynomial.X (Fin.last r)) ^ e =
          topToRing (OrthoFlags (r + 1) N) e (cupPow1 (orthoFlagsXi (r + 1) N (Fin.last r)) e) := fun e => by
        induction e with
        | zero => rw [pow_zero, cupPow1_zero, topToRing_one]
        | succ e ihe =>
          rw [pow_succ, ihe, show evalOrthoFlagsRing (r + 1) N (MvPolynomial.X (Fin.last r)) =
            topToRing _ 1 (orthoFlagsXi (r + 1) N (Fin.last r)) from by simp [evalOrthoFlagsRing], topToRing_mul]; rfl
      rw [hren, hpow]
    have hdiag_bij : Function.Bijective (fun c : ∀ i : {i : Fin (N - r) // i.1 ≤ m}, homogPoly r (m - i.1) =>
        (fun i => evalOrthoFlagsDeg r N (m - i.1) (c i) : RealLerayHirschDom (OrthoFlags r N) (N - r) m)) :=
      ⟨fun c₁ c₂ h => funext fun i => (ih (m - i.1) (by omega)).1 (congrFun h i),
       fun d => ⟨fun i => ((ih (m - i.1) (by omega)).2 (d i)).choose,
         funext fun i => ((ih (m - i.1) (by omega)).2 (d i)).choose_spec⟩⟩
    have hEq : (evalOrthoFlagsDeg (r + 1) N m : homogPoly (r + 1) m → topCohomology (OrthoFlags (r + 1) N) m) =
        (realLerayHirschMap (orthoFlagsDrop r N) (orthoFlagsXi (r + 1) N (Fin.last r)) (N - r) m) ∘
        (fun c => fun i => evalOrthoFlagsDeg r N (m - i.1) (c i)) ∘ ePoly := funext hcomp
    rw [hEq]
    exact (orthoFlagsStep_lerayHirsch_bijective hrN m).comp (hdiag_bij.comp ePoly.bijective)

/-! ### 3. Partial Flags `PartialFlags r k N` over `Grassmannian k N` -/

/-- Partial orthogonal `r`-flags inside a `k`-plane in `ℝ^N`. -/
abbrev PartialFlags (r k N : ℕ) : Type :=
  {p : Grassmannian k N × OrthoFlags r N // ∀ i : Fin r, p.1.1 * (p.2.1 i).1 = (p.2.1 i).1}

instance instCompactSpacePartialFlags (r k N : ℕ) : CompactSpace (PartialFlags r k N) := by
  have heq : (Set.ofPred fun p : Grassmannian k N × OrthoFlags r N => ∀ i : Fin r, p.1.1 * (p.2.1 i).1 = (p.2.1 i).1) =
      ⋂ i : Fin r, Set.ofPred fun p : Grassmannian k N × OrthoFlags r N => p.1.1 * (p.2.1 i).1 = (p.2.1 i).1 := by
    ext p; simp
  have hclosed : IsClosed (Set.ofPred fun p : Grassmannian k N × OrthoFlags r N =>
      ∀ i : Fin r, p.1.1 * (p.2.1 i).1 = (p.2.1 i).1) := by
    rw [heq]; exact isClosed_iInter fun i => isClosed_eq
      ((continuous_grassmannian_val.comp continuous_fst).matrix_mul
        (continuous_grassmannian_val.comp ((orthoFlagsLine r N i).continuous.comp continuous_snd)))
      (continuous_grassmannian_val.comp ((orthoFlagsLine r N i).continuous.comp continuous_snd))
  exact isCompact_iff_compactSpace.mp hclosed.isCompact

/-- Drop the last line in a partial flag `PartialFlags (r + 1) k N → PartialFlags r k N`. -/
def partialFlagsDrop (r k N : ℕ) : C(PartialFlags (r + 1) k N, PartialFlags r k N) :=
  ⟨fun p => ⟨(p.1.1, orthoFlagsDrop r N p.1.2), fun i => p.2 i.castSucc⟩,
    ((continuous_fst.comp continuous_subtype_val).prodMk
      ((orthoFlagsDrop r N).continuous.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _⟩

/-- Projection `PartialFlags r k N → Grassmannian k N`. -/
def partialFlagsBase (r k N : ℕ) : C(PartialFlags r k N, Grassmannian k N) :=
  ⟨fun p => p.1.1, continuous_fst.comp continuous_subtype_val⟩

/-- Last line map `PartialFlags (r + 1) k N → Grassmannian 1 N`. -/
def partialFlagsLastLine (r k N : ℕ) : C(PartialFlags (r + 1) k N, Grassmannian 1 N) :=
  ⟨fun p => p.1.2.1 (Fin.last r),
    (orthoFlagsLine (r + 1) N (Fin.last r)).continuous.comp (continuous_snd.comp continuous_subtype_val)⟩

/-- Last line class `ξ ∈ H¹(PartialFlags (r + 1) k N; 𝔽₂)`. -/
def partialFlagsLastXi (r k N : ℕ) : topCohomology (PartialFlags (r + 1) k N) 1 :=
  Mod2CapProduct.cohomologyMap (topSSetMap (partialFlagsLastLine r k N)) 1 (bundleSWClass 1 (TautFiber 1 N) 1)

/-- `PartialFlags 0 k N ≃ₜ Grassmannian k N`. -/
def partialFlagsZeroHomeo (k N : ℕ) : PartialFlags 0 k N ≃ₜ Grassmannian k N where
  toFun p := p.1.1
  invFun P := ⟨(P, ⟨Fin.elim0, fun i => Fin.elim0 i⟩), fun i => Fin.elim0 i⟩
  left_inv _ := Subtype.ext (Prod.ext rfl (Subtype.ext (funext fun i => Fin.elim0 i)))
  right_inv _ := rfl
  continuous_toFun := continuous_fst.comp continuous_subtype_val
  continuous_invFun := (continuous_id.prodMk continuous_const).subtype_mk _

/-- `PartialFlags k k N ≃ₜ OrthoFlags k N`. -/
def partialFlagsFullHomeo (k N : ℕ) : PartialFlags k k N ≃ₜ OrthoFlags k N where
  toFun p := p.1.2
  invFun q := ⟨(orthoFlagsSumProj k N q, q), fun i => by
    change (∑ j : Fin k, (q.1 j).1) * (q.1 i).1 = (q.1 i).1
    rw [Finset.sum_mul, Finset.sum_eq_single i (fun j _ hji => q.2 j i hji) (fun h => absurd (Finset.mem_univ _) h)]
    exact (q.1 i).2.2.1⟩
  left_inv p := Subtype.ext (Prod.ext (Subtype.ext (by
    have hPS : p.1.1.1 * (orthoFlagsSumProj k N p.1.2).1 = (orthoFlagsSumProj k N p.1.2).1 := by
      change p.1.1.1 * ∑ i : Fin k, (p.1.2.1 i).1 = ∑ i : Fin k, (p.1.2.1 i).1
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => p.2 i
    let hsub := grassmannianSub (le_refl k) p.1.1 (orthoFlagsSumProj k N p.1.2) hPS
    have h0 : hsub.1 = 0 :=
      eq_zero_of_symm_idem_trace_zero hsub.2.1 hsub.2.2.1 (by simpa [Nat.sub_self] using hsub.2.2.2)
    exact (sub_eq_zero.mp h0).symm)) rfl)
  right_inv _ := rfl
  continuous_toFun := continuous_snd.comp continuous_subtype_val
  continuous_invFun := ((orthoFlagsSumProj k N).continuous.prodMk continuous_id).subtype_mk _

/-- Each partial-flag projection `PartialFlags (r + 1) k N → PartialFlags r k N` satisfies
mod-2 Leray–Hirsch with fiber `ℝℙ^{k - r - 1}`. -/
theorem partialFlagsStep_lerayHirsch_bijective {r k N : ℕ} (hr : r < k) (m : ℕ) :
    Function.Bijective (realLerayHirschMap (partialFlagsDrop r k N) (partialFlagsLastXi r k N) (k - r) m) := by
  have hd : (k - r - 1) + 1 = k - r := by omega
  have hPS : ∀ p : PartialFlags r k N, p.1.1.1 * (orthoFlagsSumProj r N p.1.2).1 = (orthoFlagsSumProj r N p.1.2).1 := fun p => by
    change p.1.1.1 * ∑ i : Fin r, (p.1.2.1 i).1 = ∑ i : Fin r, (p.1.2.1 i).1
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => p.2 i
  have hR_mem : ∀ p : PartialFlags r k N,
      (p.1.1.1 - (orthoFlagsSumProj r N p.1.2).1)ᵀ = p.1.1.1 - (orthoFlagsSumProj r N p.1.2).1 ∧
      (p.1.1.1 - (orthoFlagsSumProj r N p.1.2).1) * (p.1.1.1 - (orthoFlagsSumProj r N p.1.2).1) = p.1.1.1 - (orthoFlagsSumProj r N p.1.2).1 ∧
      (p.1.1.1 - (orthoFlagsSumProj r N p.1.2).1).trace = ((k - r - 1 + 1 : ℕ) : ℝ) := fun p => by
    have h := (grassmannianSub (Nat.le_of_lt hr) p.1.1 (orthoFlagsSumProj r N p.1.2) (hPS p)).2
    exact ⟨h.1, h.2.1, h.2.2.trans (congrArg Nat.cast hd.symm)⟩
  let R : C(PartialFlags r k N, Grassmannian ((k - r - 1) + 1) N) :=
    ⟨fun p => ⟨p.1.1.1 - (orthoFlagsSumProj r N p.1.2).1, hR_mem p⟩,
      ((continuous_grassmannian_val.comp (continuous_fst.comp continuous_subtype_val)).sub
        (continuous_grassmannian_val.comp ((orthoFlagsSumProj r N).continuous.comp
          (continuous_snd.comp continuous_subtype_val)))).subtype_mk hR_mem⟩
  have hcond : ∀ (p : PartialFlags r k N) (Q : Grassmannian 1 N),
      (p.1.1.1 * Q.1 = Q.1 ∧ ∀ i : Fin r, (p.1.2.1 i).1 * Q.1 = 0) ↔ (R p).1 * Q.1 = Q.1 := fun p Q => by
    constructor
    · rintro ⟨hPQ, horth⟩
      change (p.1.1.1 - (orthoFlagsSumProj r N p.1.2).1) * Q.1 = Q.1
      rw [sub_mul, hPQ, show (orthoFlagsSumProj r N p.1.2).1 * Q.1 = 0 from by
        change (∑ i : Fin r, (p.1.2.1 i).1) * Q.1 = 0; rw [Finset.sum_mul]; exact Finset.sum_eq_zero fun i _ => horth i, sub_zero]
    · intro hRQ
      change (p.1.1.1 - (orthoFlagsSumProj r N p.1.2).1) * Q.1 = Q.1 at hRQ
      have hPQ : p.1.1.1 * Q.1 = Q.1 := by
        calc p.1.1.1 * Q.1 = p.1.1.1 * ((p.1.1.1 - (orthoFlagsSumProj r N p.1.2).1) * Q.1) := by rw [hRQ]
          _ = (p.1.1.1 * p.1.1.1 - p.1.1.1 * (orthoFlagsSumProj r N p.1.2).1) * Q.1 := by rw [← Matrix.mul_assoc, mul_sub]
          _ = Q.1 := by rw [p.1.1.2.2.1, hPS p, hRQ]
      have hSQ : (orthoFlagsSumProj r N p.1.2).1 * Q.1 = 0 := by rw [sub_mul, hPQ, sub_eq_self] at hRQ; exact hRQ
      exact ⟨hPQ, (orthoFlags_orth_iff_sum p.1.2 Q).mpr (by rw [sub_mul, Matrix.one_mul, hSQ, sub_zero])⟩
  have hinv_orth : ∀ q : ProjSubbundle R, ∀ i j : Fin (r + 1), i ≠ j →
      (Fin.snoc (α := fun _ => Grassmannian 1 N) q.1.1.1.2.1 q.1.2 i).1 *
        (Fin.snoc (α := fun _ => Grassmannian 1 N) q.1.1.1.2.1 q.1.2 j).1 = 0 := fun q i j hij => by
    revert hij; refine Fin.lastCases ?_ (fun a => ?_) i <;> refine Fin.lastCases ?_ (fun b => ?_) j <;> intro hij
    · exact absurd rfl hij
    · rw [Fin.snoc_last, Fin.snoc_castSucc]
      have h0 := ((hcond q.1.1 q.1.2).mpr q.2).2 b
      simpa [Matrix.transpose_mul, (q.1.1.1.2.1 b).2.1, q.1.2.2.1] using congrArg Matrix.transpose h0
    · rw [Fin.snoc_castSucc, Fin.snoc_last]; exact ((hcond q.1.1 q.1.2).mpr q.2).2 a
    · rw [Fin.snoc_castSucc, Fin.snoc_castSucc]; exact q.1.1.1.2.2 a b fun h => hij (congrArg Fin.castSucc h)
  have hinv_sub : ∀ q : ProjSubbundle R, ∀ i : Fin (r + 1),
      q.1.1.1.1.1 * (Fin.snoc (α := fun _ => Grassmannian 1 N) q.1.1.1.2.1 q.1.2 i).1 =
        (Fin.snoc (α := fun _ => Grassmannian 1 N) q.1.1.1.2.1 q.1.2 i).1 := fun q i =>
    Fin.lastCases (by rw [Fin.snoc_last]; exact ((hcond q.1.1 q.1.2).mpr q.2).1)
      (fun a => by rw [Fin.snoc_castSucc]; exact q.1.1.2 a) i
  let e : PartialFlags (r + 1) k N ≃ₜ ProjSubbundle R :=
    { toFun := fun p => ⟨(partialFlagsDrop r k N p, p.1.2.1 (Fin.last r)),
        (hcond (partialFlagsDrop r k N p) (p.1.2.1 (Fin.last r))).mp
          ⟨p.2 (Fin.last r), fun i => p.1.2.2 i.castSucc (Fin.last r) (Fin.castSucc_ne_last i)⟩⟩
      invFun := fun q => ⟨(q.1.1.1.1, ⟨Fin.snoc (α := fun _ => Grassmannian 1 N) q.1.1.1.2.1 q.1.2, hinv_orth q⟩), hinv_sub q⟩
      left_inv := fun p => Subtype.ext (Prod.ext rfl (Subtype.ext (funext fun i =>
        Fin.lastCases (by simp [Fin.snoc_last]) (fun a => by change Fin.snoc (α := fun _ => Grassmannian 1 N) (fun j => p.1.2.1 j.castSucc) (p.1.2.1 (Fin.last r)) a.castSucc = p.1.2.1 a.castSucc; simp [Fin.snoc_castSucc]) i)))
      right_inv := fun q => Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl
        (Subtype.ext (funext fun a => by change Fin.snoc (α := fun _ => Grassmannian 1 N) q.1.1.1.2.1 q.1.2 a.castSucc = q.1.1.1.2.1 a; simp [Fin.snoc_castSucc]))))
        (by change Fin.snoc (α := fun _ => Grassmannian 1 N) q.1.1.1.2.1 q.1.2 (Fin.last r) = q.1.2; simp [Fin.snoc_last]))
      continuous_toFun := ((partialFlagsDrop r k N).continuous.prodMk (partialFlagsLastLine r k N).continuous).subtype_mk _
      continuous_invFun := ((continuous_fst.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val))).prodMk
        ((continuous_pi fun i => Fin.lastCases
          (by
            have h : (fun q : ProjSubbundle R => Fin.snoc (α := fun _ => Grassmannian 1 N) q.1.1.1.2.1 q.1.2 (Fin.last r)) = fun q => q.1.2 :=
              funext fun _ => Fin.snoc_last _ _
            rw [h]; exact continuous_snd.comp continuous_subtype_val)
          (fun a => by
            have h : (fun q : ProjSubbundle R => Fin.snoc (α := fun _ => Grassmannian 1 N) q.1.1.1.2.1 q.1.2 a.castSucc) = fun q => q.1.1.1.2.1 a :=
              funext fun _ => Fin.snoc_castSucc _ _ a
            rw [h]; exact (orthoFlagsLine r N a).continuous.comp
              (continuous_snd.comp (continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)))) i).subtype_mk _)).subtype_mk _ }
  have hbij := rlh_bijective_of_homeo (partialFlagsDrop r k N) (projSubbundleProj R)
    (partialFlagsLastXi r k N) (projSubbundleXi R) (Homeomorph.refl _) e (fun _ => rfl)
    (topCohomologyMap_comp_eq_t (f := ⟨e, e.continuous⟩) (g := projSubbundleLine R)
      (h := partialFlagsLastLine r k N) (fun _ => rfl) 1 (bundleSWClass 1 (TautFiber 1 N) 1)).symm
    ((k - r - 1) + 1) m (projSubbundle_lerayHirsch_bijective R m)
  exact hd ▸ hbij

/-- **Unconditional flag splitting injection:** `orthoFlagsSumProj^* : H^m(Gr_k(ℝ^N); 𝔽₂) → H^m(OrthoFlags k N; 𝔽₂)`
is injective in every degree `m : ℕ`. -/
theorem orthoFlagsSumProj_cohomologyMap_injective (k N m : ℕ) :
    Function.Injective (Mod2CapProduct.cohomologyMap (topSSetMap (orthoFlagsSumProj k N)) m) := by
  have hstep : ∀ r, r ≤ k → Function.Injective (Mod2CapProduct.cohomologyMap (topSSetMap (partialFlagsBase r k N)) m) := by
    intro r; induction r with
    | zero =>
      intro _; exact (topCohomologyHomeoEquiv (partialFlagsZeroHomeo k N) m).injective
    | succ r ih =>
      intro hr a b hab
      have hdrop_inj : Function.Injective (Mod2CapProduct.cohomologyMap (topSSetMap (partialFlagsDrop r k N)) m) :=
        realLerayHirsch_pullback_injective (partialFlagsDrop r k N) (partialFlagsLastXi r k N) (k - r) m
          (by omega) (partialFlagsStep_lerayHirsch_bijective (by omega) m)
      have ha := topCohomologyMap_comp_eq_t (f := partialFlagsDrop r k N) (g := partialFlagsBase r k N)
        (h := partialFlagsBase (r + 1) k N) (fun _ => rfl) m a
      have hb := topCohomologyMap_comp_eq_t (f := partialFlagsDrop r k N) (g := partialFlagsBase r k N)
        (h := partialFlagsBase (r + 1) k N) (fun _ => rfl) m b
      exact ih (by omega) (hdrop_inj (ha.trans (hab.trans hb.symm)))
  intro a b hab
  let eF : C(OrthoFlags k N, PartialFlags k k N) := ⟨(partialFlagsFullHomeo k N).symm, (partialFlagsFullHomeo k N).symm.continuous⟩
  have ha := topCohomologyMap_comp_eq_t (f := eF) (g := partialFlagsBase k k N) (h := orthoFlagsSumProj k N) (fun _ => rfl) m a
  have hb := topCohomologyMap_comp_eq_t (f := eF) (g := partialFlagsBase k k N) (h := orthoFlagsSumProj k N) (fun _ => rfl) m b
  exact hstep k le_rfl ((topCohomologyHomeoEquiv (partialFlagsFullHomeo k N).symm m).injective (ha.trans (hab.trans hb.symm)))

/-- Concrete non-vacuous sanity check: `H²(OrthoFlags 2 5; 𝔽₂)` is isomorphic to the space of
homogeneous degree-2 polynomials in `𝔽₂[x₁, x₂]`. -/
theorem flagManifold_orthoFlags25_sanity :
    Function.Bijective (evalOrthoFlagsDeg 2 5 2) ∧
    Function.Injective (Mod2CapProduct.cohomologyMap (topSSetMap (orthoFlagsSumProj 2 5)) 2) :=
  ⟨evalOrthoFlagsDeg_bijective 2 5 2 (by omega), orthoFlagsSumProj_cohomologyMap_injective 2 5 2⟩

end SymmetryPhysics.Topology.GeometricBordism.FlagCohomology
