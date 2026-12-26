/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Contractible
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralUCT
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.SphereHemisphereCover

/-!
# Integral Homology of Contractible Spaces, Disjoint Sums, and Spheres

Builds on `IntegralUCT` and `SphereHemisphereCover` to prove:
1. `intTopHomologyPUnitZeroEquiv`, `intTopHomology_punit_pos_subsingleton`, and contractible-space
   equivalences `intTopHomology_contractible_zero_equiv`, `intTopHomology_contractible_pos_subsingleton`.
2. Disjoint-sum splittings `intTopHomologySumEquiv` and `intTopCohomologySumEquiv`.
3. Sphere homology and cohomology via hemisphere Mayer–Vietoris suspension induction:
   `intTopHomology_sphere` (`H_0(S^m; ℤ) ≃ ℤ`, `H_m(S^m; ℤ) ≃ ℤ`, `H_k(S^m; ℤ) = 0` for `k ∉ {0, m}`)
   and `intTopCohomology_sphere_ne_subsingleton` (`H^k(S^m; ℤ) = 0` for `k ∉ {0, m}`).
-/

noncomputable section

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology
open scoped BigOperators

/-! ### 1. Algebraic Helper, Point / Contractible Homology, and Disjoint Sums -/

/-- The kernel of any surjective `ℤ`-linear map `g : ℤ × ℤ →ₗ[ℤ] ℤ` is isomorphic to `ℤ`. -/
def kerSurjIntProdEquivInt (g : ℤ × ℤ →ₗ[ℤ] ℤ) (hg : Function.Surjective g) :
    LinearMap.ker g ≃ₗ[ℤ] ℤ := by
  have hcop : IsCoprime (g (1, 0)) (g (0, 1)) := by
    obtain ⟨⟨u, v⟩, huv⟩ := hg 1; refine ⟨u, v, ?_⟩
    have : (u, v) = u • (1, 0) + v • (0, 1) := by ext <;> simp
    rw [this, map_add, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul] at huv; linarith
  let v0 : ℤ × ℤ := (-g (0, 1), g (1, 0))
  have hv0 : g v0 = 0 := by
    have : v0 = (-g (0, 1)) • (1, 0) + (g (1, 0)) • (0, 1) := by ext <;> simp [v0]
    rw [this, map_add, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul]; ring
  exact (LinearEquiv.ofBijective (LinearMap.toSpanSingleton ℤ (LinearMap.ker g) ⟨v0, hv0⟩)
    ⟨fun a b hab => by
      have h1 := congrArg (fun p : LinearMap.ker g => p.1.1) hab
      have h2 := congrArg (fun p : LinearMap.ker g => p.1.2) hab
      simp only [LinearMap.toSpanSingleton_apply, SetLike.val_smul, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, v0] at h1 h2
      rcases hcop with ⟨r, s, hrs⟩
      calc a = a * (r * g (1, 0) + s * g (0, 1)) := by rw [hrs, mul_one]
        _ = r * (a * g (1, 0)) - s * (a * (-g (0, 1))) := by ring
        _ = r * (b * g (1, 0)) - s * (b * (-g (0, 1))) := by rw [h2, h1]
        _ = b * (r * g (1, 0) + s * g (0, 1)) := by ring
        _ = b := by rw [hrs, mul_one],
     fun ⟨⟨x, y⟩, hxy⟩ => by
      have h0 : x * g (1, 0) + y * g (0, 1) = 0 := by
        have : (x, y) = x • (1, 0) + y • (0, 1) := by ext <;> simp
        have hxy' : g (x, y) = 0 := hxy; rw [this, map_add, map_zsmul, map_zsmul, smul_eq_mul, smul_eq_mul] at hxy'; exact hxy'
      rcases hcop with ⟨r, s, hrs⟩
      refine ⟨r * y - s * x, Subtype.ext (Prod.ext ?_ ?_)⟩
      · simp only [LinearMap.toSpanSingleton_apply, SetLike.val_smul, Prod.smul_fst, smul_eq_mul, v0]
        calc (r * y - s * x) * -g (0, 1) = -r * (y * g (0, 1)) + s * x * g (0, 1) := by ring
          _ = -r * (-x * g (1, 0)) + s * x * g (0, 1) := by rw [show y * g (0, 1) = -x * g (1, 0) by linarith]
          _ = x * (r * g (1, 0) + s * g (0, 1)) := by ring
          _ = x := by rw [hrs, mul_one]
      · simp only [LinearMap.toSpanSingleton_apply, SetLike.val_smul, Prod.smul_snd, smul_eq_mul, v0]
        calc (r * y - s * x) * g (1, 0) = r * y * g (1, 0) - s * (x * g (1, 0)) := by ring
          _ = r * y * g (1, 0) - s * (-y * g (0, 1)) := by rw [show x * g (1, 0) = -y * g (0, 1) by linarith]
          _ = y * (r * g (1, 0) + s * g (0, 1)) := by ring
          _ = y := by rw [hrs, mul_one]⟩).symm

/-- `H_0(PUnit; ℤ) ≃ₗ[ℤ] ℤ` sending `[pt0] ↦ 1`. -/
def intTopHomologyPUnitZeroEquiv : IntTopHomology PUnit.{1} 0 ≃ₗ[ℤ] ℤ :=
  LinearEquiv.ofBijective (intHomologyKronecker (topSSet PUnit.{1}) 0 (intCohomologyOne (topSSet PUnit.{1})))
    ⟨(LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun x hx => Quotient.inductionOn' x (fun z hz => by
        let pt0 : (topSSet PUnit.{1}) _⦋0⦌ := ((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => PUnit.unit, continuous_const⟩
        have huniq : ∀ σ : (topSSet PUnit.{1}) _⦋0⦌, σ = pt0 := fun σ => ((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋0⦌)).injective (by ext _)
        have h2 : z.1 = Finsupp.single pt0 (z.1 pt0) := Finsupp.ext fun σ => by rw [huniq σ, Finsupp.single_eq_same]
        have h1 : intKronecker (topSSet PUnit.{1}) 0 (intCochainOne (topSSet PUnit.{1})) z.1 = 0 := hz
        rw [h2, intKronecker_single] at h1
        have hsum : z.1 pt0 = 0 := by simpa [intCochainOne] using h1
        have hz0 : z.1 = 0 := Finsupp.ext fun σ => by rw [huniq σ, hsum]; rfl
        exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨0, Subtype.ext (by change intBoundary _ 0 0 = z.1; rw [map_zero, hz0])⟩) hx),
     fun c => ⟨c • intHomologyMk (topSSet PUnit.{1}) 0 ⟨intSimplexChain _ (((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => PUnit.unit, continuous_const⟩), trivial⟩, by
       rw [map_zsmul]; change c * intKronecker (topSSet PUnit.{1}) 0 (intCochainOne _) (intSimplexChain _ _) = c
       rw [intKronecker_simplex]; simp [intCochainOne]⟩⟩

/-- `H_k(PUnit; ℤ) = 0` for every `k > 0`. -/
lemma intTopHomology_punit_pos_subsingleton (k : ℕ) (hk : 0 < k) : Subsingleton (IntTopHomology PUnit.{1} k) := by
  have huniq : ∀ {m : ℕ} (σ τ : (topSSet PUnit.{1}) _⦋m⦌), σ = τ := fun _ _ => ((TopCat.of PUnit.{1}).toSSetObjEquiv _).injective (by ext _)
  have hsum : ∀ n : ℕ, (∑ i : Fin (n + 1), (-1 : ℤ) ^ i.1) = if Even n then 1 else 0 := fun n => by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc]; simp only [Fin.val_castSucc, Fin.val_last]; rw [ih]
      by_cases h : Even n
      · rw [if_pos h, if_neg (Nat.not_even_iff_odd.mpr (Even.add_one h))]; rcases h with ⟨m, rfl⟩
        rw [show m + m + 1 = 2 * m + 1 by ring, pow_succ, pow_mul]; norm_num
      · rw [if_neg h, if_pos (Odd.add_one (Nat.not_even_iff_odd.mp h))]; rcases Nat.not_even_iff_odd.mp h with ⟨m, rfl⟩
        rw [show 2 * m + 1 + 1 = 2 * (m + 1) by ring, pow_mul]; norm_num
  cases k with
  | zero => exact False.elim (Nat.lt_irrefl 0 hk)
  | succ k' =>
    let pt (m : ℕ) : (topSSet PUnit.{1}) _⦋m⦌ := ((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋m⦌)).symm ⟨fun _ => PUnit.unit, continuous_const⟩
    refine ⟨fun x y => Quotient.inductionOn₂' x y fun a b => ?_⟩
    change intHomologyMk _ (k' + 1) a = intHomologyMk _ (k' + 1) b; rw [← sub_eq_zero, ← map_sub]
    let z := a - b
    have hz_single : z.1 = Finsupp.single (pt (k' + 1)) (z.1 (pt (k' + 1))) :=
      Finsupp.ext fun σ => by rw [huniq σ (pt (k' + 1)), Finsupp.single_eq_same]
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    by_cases he : Even (k' + 1)
    · refine ⟨0, Subtype.ext ?_⟩; change intBoundary (topSSet PUnit.{1}) (k' + 1) 0 = z.1; rw [map_zero]; symm
      have hbd : intBoundary (topSSet PUnit.{1}) k' z.1 = 0 := z.2
      rw [hz_single, intBoundary_single] at hbd
      have hcalc : (∑ i : Fin (k' + 2), Finsupp.single ((topSSet PUnit.{1}).δ i (pt (k' + 1))) ((-1 : ℤ) ^ i.1 * z.1 (pt (k' + 1)))) =
          Finsupp.single (pt k') ((∑ i : Fin (k' + 2), (-1 : ℤ) ^ i.1) * z.1 (pt (k' + 1))) := by
        rw [Finset.sum_mul, Finsupp.single_finsetSum]; exact Finset.sum_congr rfl fun i _ => by rw [huniq ((topSSet PUnit.{1}).δ i (pt (k' + 1))) (pt k')]
      rw [hcalc, hsum (k' + 1), if_pos he, one_mul] at hbd
      have hc0 : z.1 (pt (k' + 1)) = 0 := by have := congrArg (fun f : IntChain _ k' => f (pt k')) hbd; simpa using this
      rw [hz_single, hc0, Finsupp.single_zero]
    · refine ⟨Finsupp.single (pt (k' + 2)) (z.1 (pt (k' + 1))), Subtype.ext ?_⟩
      change intBoundary (topSSet PUnit.{1}) (k' + 1) (Finsupp.single (pt (k' + 2)) (z.1 (pt (k' + 1)))) = z.1
      rw [intBoundary_single]
      have hcalc : (∑ i : Fin (k' + 3), Finsupp.single ((topSSet PUnit.{1}).δ i (pt (k' + 2))) ((-1 : ℤ) ^ i.1 * z.1 (pt (k' + 1)))) =
          Finsupp.single (pt (k' + 1)) ((∑ i : Fin (k' + 3), (-1 : ℤ) ^ i.1) * z.1 (pt (k' + 1))) := by
        rw [Finset.sum_mul, Finsupp.single_finsetSum]; exact Finset.sum_congr rfl fun i _ => by rw [huniq ((topSSet PUnit.{1}).δ i (pt (k' + 2))) (pt (k' + 1))]
      have he2 : Even (k' + 2) := Odd.add_one (Nat.not_even_iff_odd.mp he)
      rw [hcalc, hsum (k' + 2), if_pos he2, one_mul, ← hz_single]

/-- Homotopy equivalence induces bijections on `IntTopHomology`. -/
lemma intTopHomologyMap_bijective_of_homotopyEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) (g : C(Y, X)) (hfg : ContinuousMap.Homotopy (g.comp f) (ContinuousMap.id X))
    (hgf : ContinuousMap.Homotopy (f.comp g) (ContinuousMap.id Y)) (n : ℕ) :
    Function.Bijective (intTopHomologyMap f n) := by
  have hidX : intTopHomologyMap (ContinuousMap.id X) n = LinearMap.id := LinearMap.ext fun z => Quotient.inductionOn' z fun z =>
    congrArg (intHomologyMk _ n) (Subtype.ext (by change intChainMap _ n z.1 = z.1; rw [show topSSetMap (ContinuousMap.id X) = 𝟙 (topSSet X) from TopCat.toSSet.map_id (TopCat.of X), intChainMap_id]))
  have hidY : intTopHomologyMap (ContinuousMap.id Y) n = LinearMap.id := LinearMap.ext fun z => Quotient.inductionOn' z fun z =>
    congrArg (intHomologyMk _ n) (Subtype.ext (by change intChainMap _ n z.1 = z.1; rw [show topSSetMap (ContinuousMap.id Y) = 𝟙 (topSSet Y) from TopCat.toSSet.map_id (TopCat.of Y), intChainMap_id]))
  have hcomp1 : (intTopHomologyMap g n).comp (intTopHomologyMap f n) = LinearMap.id :=
    (intHomologyMap_comp (topSSetMap f) (topSSetMap g) n).symm.trans ((intTopHomologyMap_eq_of_homotopy hfg n).trans hidX)
  have hcomp2 : (intTopHomologyMap f n).comp (intTopHomologyMap g n) = LinearMap.id :=
    (intHomologyMap_comp (topSSetMap g) (topSSetMap f) n).symm.trans ((intTopHomologyMap_eq_of_homotopy hgf n).trans hidY)
  exact Function.bijective_iff_has_inverse.mpr ⟨intTopHomologyMap g n, LinearMap.congr_fun hcomp1, LinearMap.congr_fun hcomp2⟩

/-- Contractible space homology equivalence `IntTopHomology X n ≃ₗ[ℤ] IntTopHomology PUnit.{1} n`. -/
def intTopHomologyContractibleEquiv (X : Type) [TopologicalSpace X] [ContractibleSpace X] (n : ℕ) :
    IntTopHomology X n ≃ₗ[ℤ] IntTopHomology PUnit.{1} n := by
  let f : C(X, PUnit.{1}) := ⟨fun _ => PUnit.unit, continuous_const⟩
  have hbij : Function.Bijective (intTopHomologyMap f n) := by
    obtain ⟨e⟩ := ContractibleSpace.hequiv_unit (X := X)
    obtain ⟨H1⟩ := e.left_inv; obtain ⟨H2⟩ := e.right_inv
    have hf : e.toFun = f := ContinuousMap.ext fun _ => rfl
    exact hf ▸ intTopHomologyMap_bijective_of_homotopyEquiv e.toFun e.invFun H1 H2 n
  exact LinearEquiv.ofBijective (intTopHomologyMap f n) hbij

def intTopHomology_contractible_zero_equiv (X : Type) [TopologicalSpace X] [ContractibleSpace X] :
    IntTopHomology X 0 ≃ₗ[ℤ] ℤ :=
  (intTopHomologyContractibleEquiv X 0).trans intTopHomologyPUnitZeroEquiv

lemma intTopHomology_contractible_pos_subsingleton (X : Type) [TopologicalSpace X] [ContractibleSpace X] (k : ℕ) (hk : 0 < k) :
    Subsingleton (IntTopHomology X k) :=
  (intTopHomologyContractibleEquiv X k).toEquiv.subsingleton_congr.mpr (intTopHomology_punit_pos_subsingleton k hk)

private lemma simplex_sum_conn {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {k : ℕ}
    (σ : (topSSet (X ⊕ Y)) _⦋k⦌) :
    (∀ t, ∃ x, ((TopCat.of (X ⊕ Y)).toSSetObjEquiv (op ⦋k⦌) σ) t = Sum.inl x) ∨
    (∀ t, ∃ y, ((TopCat.of (X ⊕ Y)).toSSetObjEquiv (op ⦋k⦌) σ) t = Sum.inr y) := by
  let f := (TopCat.of (X ⊕ Y)).toSSetObjEquiv (op ⦋k⦌) σ
  have hclopen : IsClopen (f ⁻¹' Set.range Sum.inl) :=
    ⟨isClosed_range_inl.preimage f.continuous, isOpen_range_inl.preimage f.continuous⟩
  rcases isClopen_iff.mp hclopen with hemp | huniv
  · right; intro t
    cases h : f t with
    | inl x =>
      have : t ∈ (∅ : Set _) := hemp ▸ (⟨x, h.symm⟩ : f t ∈ Set.range Sum.inl)
      exact this.elim
    | inr y => exact ⟨y, rfl⟩
  · left; intro t
    have : t ∈ f ⁻¹' Set.range Sum.inl := huniv.symm ▸ Set.mem_univ t
    obtain ⟨x, hx⟩ := this; exact ⟨x, hx.symm⟩

/-- Homology of a disjoint sum `X ⊕ Y` splits as `H_n(X; ℤ) × H_n(Y; ℤ)`. -/
def intTopHomologySumEquiv (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) :
    IntTopHomology (X ⊕ Y) n ≃ₗ[ℤ] IntTopHomology X n × IntTopHomology Y n := by
  classical
  let inlC : C(X, X ⊕ Y) := ⟨Sum.inl, continuous_inl⟩
  let inrC : C(Y, X ⊕ Y) := ⟨Sum.inr, continuous_inr⟩
  let toSum : IntTopHomology X n × IntTopHomology Y n →ₗ[ℤ] IntTopHomology (X ⊕ Y) n :=
    LinearMap.coprod (intTopHomologyMap inlC n) (intTopHomologyMap inrC n)
  let projX (k : ℕ) : IntChain (topSSet (X ⊕ Y)) k →ₗ[ℤ] IntChain (topSSet X) k :=
    Finsupp.lsum ℤ fun σ => if h : ∀ t, ∃ x, ((TopCat.of (X ⊕ Y)).toSSetObjEquiv (op ⦋k⦌) σ) t = Sum.inl x then
      Finsupp.lsingle (R := ℤ) (((TopCat.of X).toSSetObjEquiv (op ⦋k⦌)).symm ⟨fun t => (h t).choose,
        Topology.IsEmbedding.inl.continuous_iff.mpr (by convert ((TopCat.of (X ⊕ Y)).toSSetObjEquiv (op ⦋k⦌) σ).continuous using 1; ext t; exact ((h t).choose_spec).symm)⟩) else 0
  let projY (k : ℕ) : IntChain (topSSet (X ⊕ Y)) k →ₗ[ℤ] IntChain (topSSet Y) k :=
    Finsupp.lsum ℤ fun σ => if h : ∀ t, ∃ y, ((TopCat.of (X ⊕ Y)).toSSetObjEquiv (op ⦋k⦌) σ) t = Sum.inr y then
      Finsupp.lsingle (R := ℤ) (((TopCat.of Y).toSSetObjEquiv (op ⦋k⦌)).symm ⟨fun t => (h t).choose,
        Topology.IsEmbedding.inr.continuous_iff.mpr (by convert ((TopCat.of (X ⊕ Y)).toSSetObjEquiv (op ⦋k⦌) σ).continuous using 1; ext t; exact ((h t).choose_spec).symm)⟩) else 0
  have hdecomp : ∀ k (z : IntChain (topSSet (X ⊕ Y)) k), intChainMap (topSSetMap inlC) k (projX k z) + intChainMap (topSSetMap inrC) k (projY k z) = z := fun k z =>
    Finsupp.induction_linear z (by simp) (fun a b h1 h2 => by
      simp only [map_add]; rw [add_add_add_comm, h1, h2]) fun σ r => by
      dsimp only [projX, projY]; rw [Finsupp.lsum_single, Finsupp.lsum_single]
      rcases simplex_sum_conn σ with hL | hR
      · have hnR : ¬ ∀ t, ∃ y, ((TopCat.of (X ⊕ Y)).toSSetObjEquiv (op ⦋k⦌) σ) t = Sum.inr y := fun h => by
          obtain ⟨x, hx⟩ := hL (stdSimplex.vertex 0); obtain ⟨y, hy⟩ := h (stdSimplex.vertex 0); exact Sum.inl_ne_inr (hx.symm.trans hy)
        rw [dif_pos hL, dif_neg hnR, LinearMap.zero_apply, map_zero, add_zero, Finsupp.lsingle_apply, intChainMap_single]
        congr 1; exact ((TopCat.of (X ⊕ Y)).toSSetObjEquiv (op ⦋k⦌)).injective (by ext t; exact ((hL t).choose_spec).symm)
      · have hnL : ¬ ∀ t, ∃ x, ((TopCat.of (X ⊕ Y)).toSSetObjEquiv (op ⦋k⦌) σ) t = Sum.inl x := fun h => by
          obtain ⟨x, hx⟩ := h (stdSimplex.vertex 0); obtain ⟨y, hy⟩ := hR (stdSimplex.vertex 0); exact Sum.inl_ne_inr (hx.symm.trans hy)
        rw [dif_neg hnL, dif_pos hR, LinearMap.zero_apply, map_zero, zero_add, Finsupp.lsingle_apply, intChainMap_single]
        congr 1; exact ((TopCat.of (X ⊕ Y)).toSSetObjEquiv (op ⦋k⦌)).injective (by ext t; exact ((hR t).choose_spec).symm)
  have hpX_inl : ∀ k (z : IntChain (topSSet X) k), projX k (intChainMap (topSSetMap inlC) k z) = z := fun k z =>
    Finsupp.induction_linear z (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun σ r => by
      rw [intChainMap_single]; dsimp only [projX]; rw [Finsupp.lsum_single, dif_pos (fun t => ⟨_, rfl⟩), Finsupp.lsingle_apply]
      congr 1; exact ((TopCat.of X).toSSetObjEquiv (op ⦋k⦌)).injective (by
        rw [Equiv.apply_symm_apply]; ext t; exact Sum.inl.inj (Classical.choose_spec (show ∃ x, Sum.inl (((TopCat.of X).toSSetObjEquiv (op ⦋k⦌) σ) t) = Sum.inl x from ⟨_, rfl⟩)).symm)
  have hpY_inr : ∀ k (z : IntChain (topSSet Y) k), projY k (intChainMap (topSSetMap inrC) k z) = z := fun k z =>
    Finsupp.induction_linear z (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun σ r => by
      rw [intChainMap_single]; dsimp only [projY]; rw [Finsupp.lsum_single, dif_pos (fun t => ⟨_, rfl⟩), Finsupp.lsingle_apply]
      congr 1; exact ((TopCat.of Y).toSSetObjEquiv (op ⦋k⦌)).injective (by
        rw [Equiv.apply_symm_apply]; ext t; exact Sum.inr.inj (Classical.choose_spec (show ∃ y, Sum.inr (((TopCat.of Y).toSSetObjEquiv (op ⦋k⦌) σ) t) = Sum.inr y from ⟨_, rfl⟩)).symm)
  have hpX_inr : ∀ k (z : IntChain (topSSet Y) k), projX k (intChainMap (topSSetMap inrC) k z) = 0 := fun k z =>
    Finsupp.induction_linear z (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun σ r => by
      rw [intChainMap_single]; dsimp only [projX]; rw [Finsupp.lsum_single, dif_neg (fun h => by obtain ⟨x, hx⟩ := h (stdSimplex.vertex 0); exact Sum.inr_ne_inl hx), LinearMap.zero_apply]
  have hpY_inl : ∀ k (z : IntChain (topSSet X) k), projY k (intChainMap (topSSetMap inlC) k z) = 0 := fun k z =>
    Finsupp.induction_linear z (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun σ r => by
      rw [intChainMap_single]; dsimp only [projY]; rw [Finsupp.lsum_single, dif_neg (fun h => by obtain ⟨y, hy⟩ := h (stdSimplex.vertex 0); exact Sum.inl_ne_inr hy), LinearMap.zero_apply]
  have hpX_bd : ∀ k (z : IntChain (topSSet (X ⊕ Y)) (k + 1)), projX k (intBoundary _ k z) = intBoundary _ k (projX (k + 1) z) := fun k z => by
    conv_lhs => rw [← hdecomp (k + 1) z]
    rw [map_add, ← intChainMap_boundary, ← intChainMap_boundary, map_add, hpX_inl, hpX_inr, add_zero]
  have hpY_bd : ∀ k (z : IntChain (topSSet (X ⊕ Y)) (k + 1)), projY k (intBoundary _ k z) = intBoundary _ k (projY (k + 1) z) := fun k z => by
    conv_lhs => rw [← hdecomp (k + 1) z]
    rw [map_add, ← intChainMap_boundary, ← intChainMap_boundary, map_add, hpY_inl, hpY_inr, zero_add]
  let fromSum : IntTopHomology (X ⊕ Y) n →ₗ[ℤ] IntTopHomology X n × IntTopHomology Y n :=
    Submodule.liftQ _
      { toFun := fun z =>
          (intHomologyMk _ n ⟨projX n z.1, by
              cases n with
              | zero => trivial
              | succ k => change intBoundary _ k _ = 0; rw [← hpX_bd, show intBoundary _ k z.1 = 0 from z.2, map_zero]⟩,
           intHomologyMk _ n ⟨projY n z.1, by
              cases n with
              | zero => trivial
              | succ k => change intBoundary _ k _ = 0; rw [← hpY_bd, show intBoundary _ k z.1 = 0 from z.2, map_zero]⟩)
        map_add' := fun _ _ => Prod.ext (congrArg (intHomologyMk _ n) (Subtype.ext (map_add _ _ _))) (congrArg (intHomologyMk _ n) (Subtype.ext (map_add _ _ _)))
        map_smul' := fun _ _ => Prod.ext (congrArg (intHomologyMk _ n) (Subtype.ext (map_zsmul _ _ _))) (congrArg (intHomologyMk _ n) (Subtype.ext (map_zsmul _ _ _))) }
      (by rintro _ ⟨w, rfl⟩; exact Prod.ext ((Submodule.Quotient.mk_eq_zero _).mpr ⟨projX (n + 1) w, Subtype.ext (hpX_bd n w).symm⟩)
            ((Submodule.Quotient.mk_eq_zero _).mpr ⟨projY (n + 1) w, Subtype.ext (hpY_bd n w).symm⟩))
  exact LinearEquiv.ofLinearMap fromSum toSum
    (LinearMap.ext fun ⟨a, b⟩ => Quotient.inductionOn₂' a b fun a b => Prod.ext
      (congrArg (intHomologyMk _ n) (Subtype.ext (by change projX n (intChainMap (topSSetMap inlC) n a.1 + intChainMap (topSSetMap inrC) n b.1) = a.1; rw [map_add, hpX_inl, hpX_inr, add_zero])))
      (congrArg (intHomologyMk _ n) (Subtype.ext (by change projY n (intChainMap (topSSetMap inlC) n a.1 + intChainMap (topSSetMap inrC) n b.1) = b.1; rw [map_add, hpY_inl, hpY_inr, zero_add]))))
    (LinearMap.ext fun z => Quotient.inductionOn' z fun z => congrArg (intHomologyMk _ n) (Subtype.ext (hdecomp n z.1)))

/-- Cohomology of a disjoint sum `X ⊕ Y` splits as `H^n(X; ℤ) × H^n(Y; ℤ)`. -/
def intTopCohomologySumEquiv (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] (n : ℕ) :
    IntTopCohomology (X ⊕ Y) n ≃ₗ[ℤ] IntTopCohomology X n × IntTopCohomology Y n := by
  classical
  let inlC : C(X, X ⊕ Y) := ⟨Sum.inl, continuous_inl⟩
  let inrC : C(Y, X ⊕ Y) := ⟨Sum.inr, continuous_inr⟩
  let toProd : IntTopCohomology (X ⊕ Y) n →ₗ[ℤ] IntTopCohomology X n × IntTopCohomology Y n :=
    LinearMap.prod (intTopCohomologyMap inlC n) (intTopCohomologyMap inrC n)
  let combine (k : ℕ) (α : IntCochain (topSSet X) k) (β : IntCochain (topSSet Y) k) : IntCochain (topSSet (X ⊕ Y)) k :=
    fun σ => if hL : ∀ t, ∃ x, ((TopCat.of (X ⊕ Y)).toSSetObjEquiv (op ⦋k⦌) σ) t = Sum.inl x then
        α (((TopCat.of X).toSSetObjEquiv (op ⦋k⦌)).symm ⟨fun t => (hL t).choose,
          Topology.IsEmbedding.inl.continuous_iff.mpr (by convert ((TopCat.of (X ⊕ Y)).toSSetObjEquiv (op ⦋k⦌) σ).continuous using 1; ext t; exact ((hL t).choose_spec).symm)⟩)
      else if hR : ∀ t, ∃ y, ((TopCat.of (X ⊕ Y)).toSSetObjEquiv (op ⦋k⦌) σ) t = Sum.inr y then
        β (((TopCat.of Y).toSSetObjEquiv (op ⦋k⦌)).symm ⟨fun t => (hR t).choose,
          Topology.IsEmbedding.inr.continuous_iff.mpr (by convert ((TopCat.of (X ⊕ Y)).toSSetObjEquiv (op ⦋k⦌) σ).continuous using 1; ext t; exact ((hR t).choose_spec).symm)⟩)
      else 0
  have hcomb_inl : ∀ k α β, intCochainMap (topSSetMap inlC) k (combine k α β) = α := fun k α β => funext fun σ => by
    change combine k α β _ = α σ; dsimp only [combine]; rw [dif_pos (fun t => ⟨_, rfl⟩)]
    congr 1; exact ((TopCat.of X).toSSetObjEquiv (op ⦋k⦌)).injective (by
      rw [Equiv.apply_symm_apply]; ext t; exact Sum.inl.inj (Classical.choose_spec (show ∃ x, Sum.inl (((TopCat.of X).toSSetObjEquiv (op ⦋k⦌) σ) t) = Sum.inl x from ⟨_, rfl⟩)).symm)
  have hcomb_inr : ∀ k α β, intCochainMap (topSSetMap inrC) k (combine k α β) = β := fun k α β => funext fun σ => by
    change combine k α β _ = β σ; dsimp only [combine]
    rw [dif_neg (fun h => by obtain ⟨x, hx⟩ := h (stdSimplex.vertex 0); exact Sum.inr_ne_inl hx), dif_pos (fun t => ⟨_, rfl⟩)]
    congr 1; exact ((TopCat.of Y).toSSetObjEquiv (op ⦋k⦌)).injective (by
      rw [Equiv.apply_symm_apply]; ext t; exact Sum.inr.inj (Classical.choose_spec (show ∃ y, Sum.inr (((TopCat.of Y).toSSetObjEquiv (op ⦋k⦌) σ) t) = Sum.inr y from ⟨_, rfl⟩)).symm)
  have hcomb_self : ∀ k (γ : IntCochain (topSSet (X ⊕ Y)) k),
      combine k (intCochainMap (topSSetMap inlC) k γ) (intCochainMap (topSSetMap inrC) k γ) = γ := fun k γ => funext fun σ => by
    dsimp only [combine]; rcases simplex_sum_conn σ with hL | hR
    · rw [dif_pos hL]; change γ _ = γ σ; congr 1
      exact ((TopCat.of (X ⊕ Y)).toSSetObjEquiv (op ⦋k⦌)).injective (by ext t; exact ((hL t).choose_spec).symm)
    · have hnL : ¬ ∀ t, ∃ x, ((TopCat.of (X ⊕ Y)).toSSetObjEquiv (op ⦋k⦌) σ) t = Sum.inl x := fun h => by
        obtain ⟨x, hx⟩ := h (stdSimplex.vertex 0); obtain ⟨y, hy⟩ := hR (stdSimplex.vertex 0); exact Sum.inl_ne_inr (hx.symm.trans hy)
      rw [dif_neg hnL, dif_pos hR]; change γ _ = γ σ; congr 1
      exact ((TopCat.of (X ⊕ Y)).toSSetObjEquiv (op ⦋k⦌)).injective (by ext t; exact ((hR t).choose_spec).symm)
  have hcomb_d : ∀ k α β, intCoboundary (topSSet (X ⊕ Y)) k (combine k α β) =
      combine (k + 1) (intCoboundary (topSSet X) k α) (intCoboundary (topSSet Y) k β) := fun k α β => by
    rw [← hcomb_self (k + 1) (intCoboundary (topSSet (X ⊕ Y)) k (combine k α β)),
      intCochainMap_coboundary, intCochainMap_coboundary, hcomb_inl, hcomb_inr]
  have hcomb_add : ∀ k α₁ α₂ β₁ β₂, combine k (α₁ + α₂) (β₁ + β₂) = combine k α₁ β₁ + combine k α₂ β₂ := fun k α₁ α₂ β₁ β₂ =>
    funext fun σ => by dsimp only [combine, Pi.add_apply]; split_ifs <;> simp
  have hcomb_smul : ∀ k (r : ℤ) α β, combine k (r • α) (r • β) = r • combine k α β := fun k r α β =>
    funext fun σ => by dsimp only [combine, Pi.smul_apply]; split_ifs <;> simp
  let fromProdL : IntTopCohomology X n →ₗ[ℤ] IntTopCohomology (X ⊕ Y) n :=
    Submodule.liftQ _
      { toFun := fun α => intCohomologyMk _ n ⟨combine n α.1 0, by change intCoboundary _ n (combine n α.1 0) = 0; rw [hcomb_d, show intCoboundary _ n α.1 = 0 from α.2, map_zero]; exact funext fun σ => by dsimp [combine]; split_ifs <;> rfl⟩
        map_add' := fun α₁ α₂ => congrArg (intCohomologyMk _ n) (Subtype.ext (by
          change combine n (α₁.1 + α₂.1) 0 = combine n α₁.1 0 + combine n α₂.1 0
          conv_lhs => rw [← add_zero (0 : IntCochain (topSSet Y) n)]
          exact hcomb_add n α₁.1 α₂.1 0 0))
        map_smul' := fun r α => congrArg (intCohomologyMk _ n) (Subtype.ext (by
          change combine n (r • α.1) 0 = r • combine n α.1 0
          conv_lhs => rw [← smul_zero (M := IntCochain (topSSet Y) n) r]
          exact hcomb_smul n r α.1 0)) }
      (by cases n with
          | zero => rintro _ rfl; exact (Submodule.Quotient.mk_eq_zero _).mpr (Subtype.ext (funext fun σ => by dsimp [combine]; split_ifs <;> rfl))
          | succ k => rintro _ ⟨β, rfl⟩; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨combine k β 0, Subtype.ext (by
              change intCoboundary _ k (combine k β 0) = combine (k + 1) (intCoboundary _ k β) 0; rw [hcomb_d, map_zero])⟩)
  let fromProdR : IntTopCohomology Y n →ₗ[ℤ] IntTopCohomology (X ⊕ Y) n :=
    Submodule.liftQ _
      { toFun := fun β => intCohomologyMk _ n ⟨combine n 0 β.1, by change intCoboundary _ n (combine n 0 β.1) = 0; rw [hcomb_d, show intCoboundary _ n β.1 = 0 from β.2, map_zero]; exact funext fun σ => by dsimp [combine]; split_ifs <;> rfl⟩
        map_add' := fun β₁ β₂ => congrArg (intCohomologyMk _ n) (Subtype.ext (by
          change combine n 0 (β₁.1 + β₂.1) = combine n 0 β₁.1 + combine n 0 β₂.1
          conv_lhs => rw [← add_zero (0 : IntCochain (topSSet X) n)]
          exact hcomb_add n 0 0 β₁.1 β₂.1))
        map_smul' := fun r β => congrArg (intCohomologyMk _ n) (Subtype.ext (by
          change combine n 0 (r • β.1) = r • combine n 0 β.1
          conv_lhs => rw [← smul_zero (M := IntCochain (topSSet X) n) r]
          exact hcomb_smul n r 0 β.1)) }
      (by cases n with
          | zero => rintro _ rfl; exact (Submodule.Quotient.mk_eq_zero _).mpr (Subtype.ext (funext fun σ => by dsimp [combine]; split_ifs <;> rfl))
          | succ k => rintro _ ⟨β, rfl⟩; exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨combine k 0 β, Subtype.ext (by
              change intCoboundary _ k (combine k 0 β) = combine (k + 1) 0 (intCoboundary _ k β); rw [hcomb_d, map_zero])⟩)
  exact LinearEquiv.ofLinearMap toProd (LinearMap.coprod fromProdL fromProdR)
    (LinearMap.ext fun ⟨a, b⟩ => Quotient.inductionOn₂' a b fun α β => Prod.ext
      (congrArg (intCohomologyMk _ n) (Subtype.ext (by change intCochainMap _ n (combine n α.1 0 + combine n 0 β.1) = α.1; rw [map_add, hcomb_inl, hcomb_inl, add_zero])))
      (congrArg (intCohomologyMk _ n) (Subtype.ext (by change intCochainMap _ n (combine n α.1 0 + combine n 0 β.1) = β.1; rw [map_add, hcomb_inr, hcomb_inr, zero_add]))))
    (LinearMap.ext fun x => Quotient.inductionOn' x fun γ => congrArg (intCohomologyMk _ n) (Subtype.ext (by
      change combine n (intCochainMap _ n γ.1) 0 + combine n 0 (intCochainMap _ n γ.1) = γ.1
      rw [← hcomb_add, add_zero, zero_add, hcomb_self])))

/-! ### 2. Sphere Homology and Cohomology via Hemisphere Mayer–Vietoris -/

/-- Equator homotopy equivalence: `H_k(U_+ ∩ U_-; ℤ) ≃ₗ[ℤ] H_k(S^n; ℤ)` for `S^{n+1}`. -/
def intHemiInterEquivSphere (n k : ℕ) :
    IntTopHomology ↥(upperHemi n ∩ lowerHemi n) k ≃ₗ[ℤ] IntTopHomology (Sphere n) k := by
  let eqIncl : C(Sphere n, ↥(upperHemi n ∩ lowerHemi n)) :=
    ⟨fun y => ⟨⟨euclidCons 0 y.1, by
        have hy : ‖y.1‖ = 1 := by simpa [unitSphere, Metric.mem_sphere] using y.2
        rw [unitSphere, Metric.mem_sphere, dist_zero_right]
        have hsq : ‖euclidCons 0 y.1‖ ^ 2 = 1 := by rw [norm_sq_euclidCons, hy]; norm_num
        nlinarith [norm_nonneg (euclidCons 0 y.1)]⟩,
      ⟨fun h => by have h0 := congrArg (fun v : Sphere (n + 1) => v.1 0) h; simp [southPole] at h0,
       fun h => by have h0 := congrArg (fun v : Sphere (n + 1) => v.1 0) h; simp [northPole] at h0⟩⟩,
     continuous_induced_rng.mpr (continuous_induced_rng.mpr (continuous_euclidCons.comp (continuous_const.prodMk continuous_subtype_val)))⟩
  have htail_ne : ∀ x : ↥(upperHemi n ∩ lowerHemi n), euclidTail x.1.1 ≠ 0 := fun x h => by
    have hnorm : ‖x.1.1‖ = 1 := by simpa [unitSphere, Metric.mem_sphere] using x.1.2
    have hsq : (x.1.1 0) ^ 2 = 1 := by have := norm_sq_split x.1.1; rw [hnorm, h, norm_zero] at this; linarith
    rcases sq_eq_one_iff.mp hsq with h1 | h1
    · exact x.2.2 (Subtype.ext (by ext i; refine Fin.cases (by simp [northPole, h1]) (fun j => ?_) i
                                   have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v j) h; simpa [northPole] using this))
    · exact x.2.1 (Subtype.ext (by ext i; refine Fin.cases (by simp [southPole, h1]) (fun j => ?_) i
                                   have := congrArg (fun v : EuclideanSpace ℝ (Fin (n + 1)) => v j) h; simpa [southPole] using this))
  let eqRetr : C(↥(upperHemi n ∩ lowerHemi n), Sphere n) :=
    ⟨fun x => ⟨‖euclidTail x.1.1‖⁻¹ • euclidTail x.1.1, by simp [unitSphere, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (htail_ne x))]⟩,
     continuous_induced_rng.mpr (((continuous_norm.comp (continuous_euclidTail.comp (continuous_subtype_val.comp continuous_subtype_val))).inv₀
       (fun x => norm_ne_zero_iff.mpr (htail_ne x))).smul (continuous_euclidTail.comp (continuous_subtype_val.comp continuous_subtype_val)))⟩
  have hv_ne : ∀ p : unitInterval × ↥(upperHemi n ∩ lowerHemi n), euclidCons ((1 - (p.1 : ℝ)) * p.2.1.1 0) (euclidTail p.2.1.1) ≠ 0 := fun p h =>
    htail_ne p.2 (by ext j; simpa using congrArg (fun v : EuclideanSpace ℝ (Fin (n + 2)) => v j.succ) h)
  have h1 : ContinuousMap.Homotopy (eqIncl.comp eqRetr) (ContinuousMap.id _) := ContinuousMap.Homotopy.symm
    { toFun := fun p =>
        let v := euclidCons ((1 - (p.1 : ℝ)) * p.2.1.1 0) (euclidTail p.2.1.1)
        have hvn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr (hv_ne p)
        ⟨⟨‖v‖⁻¹ • v, by simp [unitSphere, norm_smul, inv_mul_cancel₀ hvn]⟩,
         ⟨fun h => htail_ne p.2 (by ext j; have hj := congrArg (fun w : Sphere (n + 1) => w.1 j.succ) h
                                    simp only [southPole, PiLp.smul_apply, smul_eq_mul, euclidCons_succ, v, PiLp.single_apply, Fin.succ_ne_zero, ↓reduceIte] at hj
                                    exact (mul_eq_zero.mp hj).resolve_left (inv_ne_zero hvn)),
          fun h => htail_ne p.2 (by ext j; have hj := congrArg (fun w : Sphere (n + 1) => w.1 j.succ) h
                                    simp only [northPole, PiLp.smul_apply, smul_eq_mul, euclidCons_succ, v, PiLp.single_apply, Fin.succ_ne_zero, ↓reduceIte] at hj
                                    exact (mul_eq_zero.mp hj).resolve_left (inv_ne_zero hvn))⟩⟩
      continuous_toFun := by
        let vFun : unitInterval × ↥(upperHemi n ∩ lowerHemi n) → EuclideanSpace ℝ (Fin (n + 2)) :=
          fun p => euclidCons ((1 - (p.1 : ℝ)) * p.2.1.1 0) (euclidTail p.2.1.1)
        have hvCont : Continuous vFun := continuous_euclidCons.comp
          (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul ((EuclideanSpace.proj (0 : Fin (n + 2))).continuous.comp
            (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)))).prodMk
            (continuous_euclidTail.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))
        exact continuous_induced_rng.mpr (continuous_induced_rng.mpr (((continuous_norm.comp hvCont).inv₀ (fun p => norm_ne_zero_iff.mpr (hv_ne p))).smul hvCont))
      map_zero_left := fun x => by
        have hnorm : ‖x.1.1‖ = 1 := by simpa [unitSphere, Metric.mem_sphere] using x.1.2
        apply Subtype.ext; apply Subtype.ext; simp [hnorm]
      map_one_left := fun x => by
        apply Subtype.ext; apply Subtype.ext; ext i
        have hnorm0 : ‖euclidCons 0 (euclidTail x.1.1)‖ = ‖euclidTail x.1.1‖ := by
          have hsq : ‖euclidCons 0 (euclidTail x.1.1)‖ ^ 2 = ‖euclidTail x.1.1‖ ^ 2 := by rw [norm_sq_euclidCons]; ring
          nlinarith [norm_nonneg (euclidCons 0 (euclidTail x.1.1)), norm_nonneg (euclidTail x.1.1)]
        refine Fin.cases (by dsimp [eqIncl, eqRetr]; simp) (fun j => by dsimp [eqIncl, eqRetr]; simp [hnorm0]) i }
  have h2 : ContinuousMap.Homotopy (eqRetr.comp eqIncl) (ContinuousMap.id _) := by
    have heq : eqRetr.comp eqIncl = ContinuousMap.id _ := ContinuousMap.ext fun y => Subtype.ext (by
      have hy : ‖y.1‖ = 1 := by simpa [unitSphere, Metric.mem_sphere] using y.2
      have htail : euclidTail (euclidCons 0 y.1) = y.1 := by ext i; rfl
      ext j; dsimp [eqIncl, eqRetr]; simp [htail, hy])
    rw [heq]; exact ContinuousMap.Homotopy.refl _
  exact LinearEquiv.ofBijective (intTopHomologyMap eqRetr k) (intTopHomologyMap_bijective_of_homotopyEquiv eqRetr eqIncl h1 h2 k)

/-- Sphere homology over `ℤ`: `H_0(S^0; ℤ) ≃ ℤ × ℤ`, `H_k(S^0; ℤ) = 0` (`k > 0`), and for every
`m ≥ 1`, `H_0(S^m; ℤ) ≃ ℤ`, `H_m(S^m; ℤ) ≃ ℤ`, and `H_k(S^m; ℤ) = 0` for `k ∉ {0, m}`. -/
theorem intTopHomology_sphere (m : ℕ) :
    (m = 0 → Nonempty (IntTopHomology (Sphere 0) 0 ≃ₗ[ℤ] ℤ × ℤ) ∧ ∀ k > 0, Subsingleton (IntTopHomology (Sphere 0) k)) ∧
    (1 ≤ m → Nonempty (IntTopHomology (Sphere m) 0 ≃ₗ[ℤ] ℤ) ∧ Nonempty (IntTopHomology (Sphere m) m ≃ₗ[ℤ] ℤ) ∧
      ∀ k, k ≠ 0 → k ≠ m → Subsingleton (IntTopHomology (Sphere m) k)) := by
  induction m with
  | zero =>
    refine ⟨fun _ => ?_, fun h => (Nat.not_succ_le_zero 0 h).elim⟩
    let eS0 : Sphere 0 ≃ₜ PUnit.{1} ⊕ PUnit.{1} :=
      { toFun := fun x => if 0 < x.1 0 then Sum.inl PUnit.unit else Sum.inr PUnit.unit
        invFun := fun s => s.elim (fun _ => ⟨EuclideanSpace.single 0 1, by simp [unitSphere]⟩) (fun _ => ⟨EuclideanSpace.single 0 (-1), by simp [unitSphere]⟩)
        left_inv := fun x => Subtype.ext (by
          have hnorm : ‖x.1‖ = 1 := by simpa [unitSphere, Metric.mem_sphere] using x.2
          have hsq : (x.1 0) ^ 2 = 1 := by have := EuclideanSpace.norm_sq_eq x.1; rw [hnorm, Fin.sum_univ_one] at this; simpa using this.symm
          ext i; rw [Fin.eq_zero i]
          rcases sq_eq_one_iff.mp hsq with h | h
          · simp [h]
          · simp [h]; norm_num)
        right_inv := fun s => by cases s <;> simp
        continuous_toFun := by
          refine continuous_iff_continuousAt.mpr fun x => ?_
          have hne : x.1 0 ≠ 0 := fun h0 => by
            have hnorm : ‖x.1‖ = 1 := by simpa [unitSphere, Metric.mem_sphere] using x.2
            have := EuclideanSpace.norm_sq_eq x.1; rw [hnorm, Fin.sum_univ_one, h0] at this; norm_num at this
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact continuousAt_const.congr (Filter.EventuallyEq.symm (by
              filter_upwards [(isOpen_Iio.preimage ((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val)).mem_nhds hlt] with y hy
              have hy' : y.1 0 < 0 := hy
              exact if_neg (not_lt.mpr hy'.le)))
          · exact continuousAt_const.congr (Filter.EventuallyEq.symm (by
              filter_upwards [(isOpen_Ioi.preimage ((EuclideanSpace.proj 0).continuous.comp continuous_subtype_val)).mem_nhds hgt] with y hy
              exact if_pos hy))
        continuous_invFun := continuous_sum_dom.mpr ⟨continuous_const, continuous_const⟩ }
    refine ⟨⟨(intTopHomologyEquivOfHomeomorph eS0 0).trans ((intTopHomologySumEquiv PUnit.{1} PUnit.{1} 0).trans
      (intTopHomologyPUnitZeroEquiv.prodCongr intTopHomologyPUnitZeroEquiv))⟩, fun k hk => ?_⟩
    have := intTopHomology_punit_pos_subsingleton k hk
    exact ((intTopHomologyEquivOfHomeomorph eS0 k).trans (intTopHomologySumEquiv PUnit.{1} PUnit.{1} k)).toEquiv.subsingleton_congr.mpr inferInstance
  | succ n ih =>
    refine ⟨fun h => (Nat.succ_ne_zero n h).elim, fun _ => ?_⟩
    let U := upperHemi n; let V := lowerHemi n
    have hU : IsOpen U := isOpen_upperHemi n; have hV : IsOpen V := isOpen_lowerHemi n
    have hUV_univ : U ∪ V = Set.univ := upperHemi_union_lowerHemi n
    let eW : ↥(U ∪ V) ≃ₜ Sphere (n + 1) :=
      { toFun := Subtype.val, invFun := fun x => ⟨x, hUV_univ ▸ Set.mem_univ x⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
        continuous_toFun := continuous_subtype_val, continuous_invFun := continuous_id.subtype_mk _ }
    let hcU : ContractibleSpace ↥U := (upperHemiHomeomorphEuclid n).contractibleSpace
    let hcV : ContractibleSpace ↥V := ((lowerHemiHomeomorphUpperHemi n).trans (upperHemiHomeomorphEuclid n)).contractibleSpace
    let eU0 : IntTopHomology ↥U 0 ≃ₗ[ℤ] ℤ := @intTopHomology_contractible_zero_equiv ↥U _ hcU
    let eV0 : IntTopHomology ↥V 0 ≃ₗ[ℤ] ℤ := @intTopHomology_contractible_zero_equiv ↥V _ hcV
    have hU_pos : ∀ k > 0, Subsingleton (IntTopHomology ↥U k) := fun k hk => @intTopHomology_contractible_pos_subsingleton ↥U _ hcU k hk
    have hV_pos : ∀ k > 0, Subsingleton (IntTopHomology ↥V k) := fun k hk => @intTopHomology_contractible_pos_subsingleton ↥V _ hcV k hk
    have hconn_bij : ∀ k ≥ 1, Function.Bijective (intAbsMVConnecting hU hV k) := fun k hk => by
      have := hU_pos (k + 1) (Nat.succ_pos k); have := hV_pos (k + 1) (Nat.succ_pos k)
      have := hU_pos k hk; have := hV_pos k hk
      refine ⟨LinearMap.ker_eq_bot.mp (by rw [intAbsMV_exact_at_union hU hV k, eq_bot_iff]; rintro _ ⟨ab, rfl⟩; rw [Subsingleton.elim ab 0, map_zero]; rfl),
        fun c => by have hc : c ∈ LinearMap.ker (intAbsMVIncl U V k) := Subsingleton.elim _ _
                    rw [intAbsMV_exact_at_inter hU hV k] at hc; exact hc⟩
    let ptUV : ↥(U ∩ V) := hemiInterBasepoint n
    have haug_comm : ∀ {A B : Type} [TopologicalSpace A] [TopologicalSpace B] (f : C(A, B)) (x : IntTopHomology A 0),
        intHomologyKronecker (topSSet B) 0 (intCohomologyOne (topSSet B)) (intTopHomologyMap f 0 x) =
        intHomologyKronecker (topSSet A) 0 (intCohomologyOne (topSSet A)) x := fun f x =>
      Quotient.inductionOn' x fun z => by
        change intKronecker _ 0 (intCochainOne _) (intChainMap (topSSetMap f) 0 z.1) = intKronecker _ 0 (intCochainOne _) z.1
        rw [intKronecker_chainMap]; rfl
    have heU0_val : ∀ x, eU0 x = intHomologyKronecker (topSSet ↥U) 0 (intCohomologyOne _) x := fun x =>
      haug_comm (⟨fun _ => PUnit.unit, continuous_const⟩ : C(↥U, PUnit.{1})) x
    have heV0_val : ∀ x, eV0 x = intHomologyKronecker (topSSet ↥V) 0 (intCohomologyOne _) x := fun x =>
      haug_comm (⟨fun _ => PUnit.unit, continuous_const⟩ : C(↥V, PUnit.{1})) x
    let augW : IntTopHomology ↥(U ∪ V) 0 →ₗ[ℤ] ℤ := intHomologyKronecker (topSSet ↥(U ∪ V)) 0 (intCohomologyOne _)
    let genUV : IntTopHomology ↥(U ∩ V) 0 := intHomologyMk (topSSet ↥(U ∩ V)) 0
      ⟨intSimplexChain _ (((TopCat.of ↥(U ∩ V)).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => ptUV, continuous_const⟩), trivial⟩
    have hgenUV : intHomologyKronecker (topSSet ↥(U ∩ V)) 0 (intCohomologyOne _) genUV = 1 := by
      change intKronecker (topSSet ↥(U ∩ V)) 0 (intCochainOne _) (intSimplexChain _ _) = 1
      rw [intKronecker_simplex]; rfl
    have hH0 : Nonempty (IntTopHomology (Sphere (n + 1)) 0 ≃ₗ[ℤ] ℤ) := by
      let genW : IntTopHomology ↥(U ∪ V) 0 := intTopHomologyMap (openIncl (Set.inter_subset_left.trans Set.subset_union_left)) 0 genUV
      refine ⟨(intTopHomologyEquivOfHomeomorph eW 0).symm.trans (LinearEquiv.ofBijective augW ⟨LinearMap.ker_eq_bot.mp (eq_bot_iff.mpr fun x hx => ?_),
        fun c => ⟨c • genW, by rw [map_zsmul]; change c * augW genW = c; rw [haug_comm, hgenUV, mul_one]⟩⟩)⟩
      obtain ⟨⟨a, b⟩, rfl⟩ := intAbsMVSum_zero_surjective hU hV x
      have hsub : eU0 a = eV0 b := by
        have h1 : augW (intAbsMVSum U V 0 (a, b)) = 0 := hx
        change intHomologyKronecker _ 0 _ (intTopHomologyMap _ 0 a - intTopHomologyMap _ 0 b) = 0 at h1
        rw [map_sub, haug_comm, haug_comm, ← heU0_val, ← heV0_val] at h1; exact sub_eq_zero.mp h1
      let c0 : IntTopHomology ↥(U ∩ V) 0 := eU0 a • genUV
      have hc0 : intAbsMVIncl U V 0 c0 = (a, b) := Prod.ext
        (eU0.injective (by rw [heU0_val]; change intHomologyKronecker _ 0 _ (intTopHomologyMap _ 0 (eU0 a • genUV)) = eU0 a; rw [map_zsmul, map_zsmul, haug_comm, hgenUV]; simp))
        (eV0.injective (by rw [heV0_val]; change intHomologyKronecker _ 0 _ (intTopHomologyMap _ 0 (eU0 a • genUV)) = eV0 b; rw [map_zsmul, map_zsmul, haug_comm, hgenUV, hsub]; simp))
      rw [← hc0]; exact LinearMap.mem_ker.mp ((intAbsMV_exact_at_prod hU hV 0) ▸ ⟨c0, rfl⟩)
    have hH1_ker : Nonempty (IntTopHomology (Sphere (n + 1)) 1 ≃ₗ[ℤ] LinearMap.ker (intAbsMVIncl U V 0)) := by
      have := hU_pos 1 zero_lt_one; have := hV_pos 1 zero_lt_one
      have hinj : Function.Injective (intAbsMVConnecting hU hV 0) := LinearMap.ker_eq_bot.mp (by
        rw [intAbsMV_exact_at_union hU hV 0, eq_bot_iff]; rintro _ ⟨ab, rfl⟩; rw [Subsingleton.elim ab 0, map_zero]; rfl)
      have hrg : LinearMap.range (intAbsMVConnecting hU hV 0) = LinearMap.ker (intAbsMVIncl U V 0) := (intAbsMV_exact_at_inter hU hV 0).symm
      exact ⟨(intTopHomologyEquivOfHomeomorph eW 1).symm.trans (LinearEquiv.ofBijective
        ((intAbsMVConnecting hU hV 0).codRestrict (LinearMap.ker (intAbsMVIncl U V 0)) fun x => hrg ▸ ⟨x, rfl⟩)
        ⟨fun _ _ h => hinj (congrArg Subtype.val h), fun ⟨y, hy⟩ => by rcases hrg ▸ hy with ⟨x, rfl⟩; exact ⟨x, rfl⟩⟩)⟩
    let augUV : IntTopHomology ↥(U ∩ V) 0 →ₗ[ℤ] ℤ := intHomologyKronecker (topSSet ↥(U ∩ V)) 0 (intCohomologyOne _)
    have haugUV_surj : Function.Surjective augUV := fun c => ⟨c • genUV, by rw [map_zsmul, show augUV genUV = 1 from hgenUV]; simp⟩
    cases n with
    | zero =>
      refine ⟨hH0, ?_, fun k hk0 hk1 => ?_⟩
      · rcases ih.1 rfl with ⟨⟨e0⟩, _⟩
        let eInter : IntTopHomology ↥(U ∩ V) 0 ≃ₗ[ℤ] ℤ × ℤ := (intHemiInterEquivSphere 0 0).trans e0
        have hker_eq : LinearMap.ker (intAbsMVIncl U V 0) = LinearMap.ker augUV := by
          ext c; simp only [LinearMap.mem_ker, intAbsMVIncl, LinearMap.prod_apply]
          rw [Prod.mk_eq_zero, ← eU0.map_eq_zero_iff, ← eV0.map_eq_zero_iff, heU0_val, heV0_val]
          change (intHomologyKronecker _ 0 _ (intTopHomologyMap _ 0 c) = 0 ∧ intHomologyKronecker _ 0 _ (intTopHomologyMap _ 0 c) = 0) ↔ augUV c = 0
          rw [haug_comm, haug_comm]; simp [augUV]
        let g : ℤ × ℤ →ₗ[ℤ] ℤ := augUV.comp eInter.symm.toLinearMap
        rcases hH1_ker with ⟨eH1⟩
        exact ⟨eH1.trans ((LinearEquiv.ofEq _ _ hker_eq).trans ((LinearEquiv.ofBijective
          ((eInter.toLinearMap.comp (LinearMap.ker augUV).subtype).codRestrict (LinearMap.ker g) fun x => by
            change augUV (eInter.symm (eInter x.1)) = 0; rw [eInter.symm_apply_apply]; exact x.2)
          ⟨fun _ _ h => Subtype.ext (eInter.injective (congrArg Subtype.val h)),
           fun ⟨y, hy⟩ => ⟨⟨eInter.symm y, hy⟩, Subtype.ext (eInter.apply_symm_apply y)⟩⟩).trans
          (kerSurjIntProdEquivInt g (haugUV_surj.comp eInter.symm.surjective))))⟩
      · cases k with
        | zero => exact (hk0 rfl).elim
        | succ k' =>
          have hk' : 0 < k' := Nat.pos_of_ne_zero fun h => hk1 (by omega)
          have := (ih.1 rfl).2 k' hk'
          exact ((intTopHomologyEquivOfHomeomorph eW (k' + 1)).symm.trans
            ((LinearEquiv.ofBijective _ (hconn_bij k' hk')).trans (intHemiInterEquivSphere 0 k'))).toEquiv.subsingleton_congr.mpr inferInstance
    | succ m' =>
      rcases ih.2 (Nat.succ_pos m') with ⟨⟨e0⟩, ⟨eTop⟩, hvan⟩
      refine ⟨hH0, ⟨(intTopHomologyEquivOfHomeomorph eW (m' + 2)).symm.trans
        ((LinearEquiv.ofBijective _ (hconn_bij (m' + 1) (Nat.succ_pos m'))).trans ((intHemiInterEquivSphere (m' + 1) (m' + 1)).trans eTop))⟩, fun k hk0 hkm => ?_⟩
      cases k with
      | zero => exact (hk0 rfl).elim
      | succ k' =>
        cases k' with
        | zero =>
          let g : ℤ →ₗ[ℤ] ℤ := augUV.comp ((intHemiInterEquivSphere (m' + 1) 0).trans e0).symm.toLinearMap
          have hg_surj : Function.Surjective g := haugUV_surj.comp ((intHemiInterEquivSphere (m' + 1) 0).trans e0).symm.surjective
          have hg_inj : Function.Injective g := by
            obtain ⟨u, hu⟩ := hg_surj 1
            have hg1 : g 1 ≠ 0 := fun h0 => by
              have hgu : g u = u * g 1 := by rw [← smul_eq_mul, ← map_zsmul]; simp
              rw [h0, mul_zero] at hgu; exact one_ne_zero (hu.symm.trans hgu)
            exact LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun a ha => by
              have h1 : g a = a * g 1 := by rw [← smul_eq_mul, ← map_zsmul]; simp
              exact (mul_eq_zero.mp (h1.symm.trans ha)).resolve_right hg1
          have hker_bot : Subsingleton (LinearMap.ker (intAbsMVIncl U V 0)) := ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ => Subtype.ext <| by
            have ha0 : augUV a = 0 := by have h : intTopHomologyMap (openIncl Set.inter_subset_left) 0 a = 0 := congrArg Prod.fst ha; rw [← eU0.map_eq_zero_iff, heU0_val, haug_comm] at h; exact h
            have hb0 : augUV b = 0 := by have h : intTopHomologyMap (openIncl Set.inter_subset_left) 0 b = 0 := congrArg Prod.fst hb; rw [← eU0.map_eq_zero_iff, heU0_val, haug_comm] at h; exact h
            exact ((intHemiInterEquivSphere (m' + 1) 0).trans e0).injective (hg_inj (by simp [g, ha0, hb0]))⟩
          rcases hH1_ker with ⟨eH1⟩
          exact eH1.toEquiv.subsingleton_congr.mpr hker_bot
        | succ k'' =>
          have := hvan (k'' + 1) (Nat.succ_ne_zero k'') (by omega)
          exact ((intTopHomologyEquivOfHomeomorph eW (k'' + 2)).symm.trans
            ((LinearEquiv.ofBijective _ (hconn_bij (k'' + 1) (Nat.succ_pos k''))).trans (intHemiInterEquivSphere (m' + 1) (k'' + 1)))).toEquiv.subsingleton_congr.mpr inferInstance

/-- Sphere cohomology vanishes in intermediate and above-dimension degrees: for `m ≥ 1` and
`k ∉ {0, m}`, `H^k(S^m; ℤ) = 0`. -/
theorem intTopCohomology_sphere_ne_subsingleton (m : ℕ) (hm : 1 ≤ m) {k : ℕ} (hk0 : k ≠ 0) (hkm : k ≠ m) :
    Subsingleton (IntTopCohomology (Sphere m) k) := by
  cases k with
  | zero => exact (hk0 rfl).elim
  | succ k' =>
    have hprev_free : k' + 1 = 0 ∨ Module.Free ℤ (IntTopRelHomology (Sphere m) ∅ k') := by
      right
      let eEmpty := intTopRelHomologyEmptyEquiv (Sphere m) k'
      rcases (intTopHomology_sphere m).2 hm with ⟨⟨e0⟩, ⟨eTop⟩, hvan⟩
      by_cases h1 : k' = 0
      · subst h1; exact Module.Free.of_equiv (eEmpty.trans e0).symm
      · by_cases h2 : k' = m
        · subst h2; exact Module.Free.of_equiv (eEmpty.trans eTop).symm
        · have := eEmpty.toEquiv.subsingleton_congr.mpr (hvan k' h1 h2)
          exact Module.Free.of_subsingleton ℤ _
    have hbij := intRelKronecker_bijective_of_prev_free (topSSet (Sphere m)) (subspaceSubcomplex (Sphere m) ∅) (k' + 1) hprev_free
    have : Subsingleton (IntTopHomology (Sphere m) (k' + 1)) := ((intTopHomology_sphere m).2 hm).2.2 (k' + 1) hk0 hkm
    have : Subsingleton (IntTopRelHomology (Sphere m) ∅ (k' + 1)) :=
      (intTopRelHomologyEmptyEquiv (Sphere m) (k' + 1)).toEquiv.subsingleton_congr.mpr inferInstance
    have : Subsingleton (IntTopRelCohomology (Sphere m) ∅ (k' + 1)) :=
      (LinearEquiv.ofBijective _ hbij).toEquiv.subsingleton_congr.mpr inferInstance
    let eC : IntTopCohomology (Sphere m) (k' + 1) ≃ₗ[ℤ] IntTopRelCohomology (Sphere m) ∅ (k' + 1) :=
      LinearEquiv.ofBijective
        (Submodule.mapQ _ _ (LinearMap.id.restrict (p := intCocycles _ _) (q := intRelCocycles _ _ _) fun α hα =>
            ⟨(intRelCochains_mem_iff _ _ _).mpr fun σ hσ => (hσ ⟨stdSimplex.vertex 0, rfl⟩).elim, hα⟩)
          (by rintro _ ⟨β, rfl⟩; exact ⟨⟨β, (intRelCochains_mem_iff _ _ _).mpr fun σ hσ => (hσ ⟨stdSimplex.vertex 0, rfl⟩).elim⟩, rfl⟩))
        ⟨(LinearMap.ker_eq_bot.mp <| eq_bot_iff.mpr fun x hx => Quotient.inductionOn' x (fun α hα => by
            rcases (Submodule.Quotient.mk_eq_zero _).mp hα with ⟨β, hβ⟩
            have h1 : intCoboundary (topSSet (Sphere m)) k' β.1 = α.1 := congrArg Subtype.val hβ
            exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨β.1, Subtype.ext h1⟩) hx),
         fun y => Quotient.inductionOn' y fun α => ⟨intCohomologyMk _ (k' + 1) ⟨α.1, α.2.2⟩, rfl⟩⟩
    exact eC.toEquiv.subsingleton_congr.mpr inferInstance

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
