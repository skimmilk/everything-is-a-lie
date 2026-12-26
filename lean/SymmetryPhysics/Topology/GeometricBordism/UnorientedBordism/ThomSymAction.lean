/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.ThomComoduleCore
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodAModules
import Mathlib.RingTheory.MvPolynomial.Symmetric.FundamentalTheorem

/-!
# Twisted Cartan `𝒜`-Action on Symmetric and Stiefel–Whitney Polynomials

Constructs the rank-`k` universal Thom `𝒜`-module on symmetric polynomials `Sym_k ⊆ PolyMod2 k`
and transfers it along `MvPolynomial.esymmAlgEquiv` to Stiefel–Whitney polynomials
`𝔽₂[w₁, …, w_k]`:

1. `thomActionPoly k`: algebra homomorphism `𝒜 →ₐ End(PolyMod2 k)` satisfying
   `thomActionPoly k a f * prodX k = sqPolyAction k a (f * prodX k)` and the exact twisted
   Cartan formula `thomActionPoly_sqGen`:
   `Sq^i(f · U) = (∑_{a+b=i} Sq^a(f) · e_b(x)) · U`.
2. `thomSymAModule k` and `thomSWAModule k`: graded left `𝒜`-modules with explicit `AHom`
   isomorphism `thomSWEquivSym k`.
3. `coeff_sqPolyAction_prod_X_pow`: `k`-fold Cartan evaluation extracting products of
   `thomSeriesPow`.
4. `tupleToExp`: bijection lemmas relating `k`-tuples of exponents to monomials in
   `ThomDualAlg` (`prod_bGen_eq_monomial`, `exists_tuple_of_thomMonoDeg_le`,
   `coeff_eq_of_tupleToExp_eq`).
-/

namespace SymmetryPhysics.Topology.GeometricBordism

open scoped BigOperators TensorProduct

/-! ### Part 1: Twisted Thom `𝒜`-Action on `PolyMod2 k` and `Sym_k` -/

/-- All-ones exponent vector `(1, …, 1) : Fin k →₀ ℕ`. -/
noncomputable def onesExp (k : ℕ) : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun _ => 1

lemma prodX_eq_monomial (k : ℕ) : prodX k = MvPolynomial.monomial (onesExp k) (1 : ZMod 2) := by
  rw [prodX, MvPolynomial.monomial_eq, map_one, one_mul,
    Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  exact Finset.prod_congr rfl fun i _ => by simp [onesExp]

/-- Left inverse to multiplication by `prodX k = x₀ ⋯ x_{k-1}` on `PolyMod2 k`. -/
noncomputable def divProdX (k : ℕ) : PolyMod2 k →ₗ[ZMod 2] PolyMod2 k :=
  (mvMonoBasis (Fin k)).constr (ZMod 2) fun s =>
    if ∀ i : Fin k, 1 ≤ s i then MvPolynomial.monomial (s.mapRange (· - 1) rfl) 1 else 0

lemma divProdX_monomial (k : ℕ) (s : Fin k →₀ ℕ) : divProdX k (MvPolynomial.monomial s 1) =
    if ∀ i : Fin k, 1 ≤ s i then MvPolynomial.monomial (s.mapRange (· - 1) rfl) 1 else 0 := by
  simpa [divProdX] using Module.Basis.constr_basis (mvMonoBasis (Fin k)) (ZMod 2)
    (fun s : Fin k →₀ ℕ => if ∀ i : Fin k, 1 ≤ s i then MvPolynomial.monomial (s.mapRange (· - 1) rfl) 1 else 0) s

lemma divProdX_mul_prodX (k : ℕ) (f : PolyMod2 k) : divProdX k (f * prodX k) = f := by
  conv_lhs => rw [MvPolynomial.as_sum f]; rw [Finset.sum_mul, map_sum]
  conv_rhs => rw [MvPolynomial.as_sum f]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [show MvPolynomial.monomial s (MvPolynomial.coeff s f) = MvPolynomial.coeff s f • MvPolynomial.monomial s 1 by simp [MvPolynomial.smul_monomial],
    Algebra.smul_mul_assoc, map_smul, prodX_eq_monomial, MvPolynomial.monomial_mul, one_mul,
    divProdX_monomial, if_pos (fun i => by simp [onesExp]),
    show (s + onesExp k).mapRange (· - 1) rfl = s from Finsupp.ext fun i => by simp [onesExp],
    MvPolynomial.smul_monomial, smul_eq_mul, mul_one]

private lemma coeff_prod_one_add_X (k : ℕ) (s : Finset (Fin k)) :
    ∀ b : ℕ, (∏ i ∈ s, (1 + Polynomial.X * Polynomial.C (MvPolynomial.X i : PolyMod2 k))).coeff b =
      ∑ t ∈ s.powersetCard b, ∏ i ∈ t, (MvPolynomial.X i : PolyMod2 k) := by
  classical induction s using Finset.induction_on with
  | empty =>
    intro b; cases b with
    | zero => simp
    | succ b' =>
      rw [Finset.powersetCard_eq_empty.mpr (by simp : (∅ : Finset (Fin k)).card < b' + 1)]
      simp [Polynomial.coeff_one]
  | insert a s ha ih =>
    intro b; rw [Finset.prod_insert ha, add_mul, one_mul, Polynomial.coeff_add, mul_assoc]
    cases b with
    | zero => rw [Polynomial.coeff_X_mul_zero, add_zero]; simpa using ih 0
    | succ b' =>
      rw [Polynomial.coeff_X_mul, Polynomial.coeff_C_mul, ih (b' + 1), ih b',
        Finset.powersetCard_succ_insert ha, Finset.sum_union]
      · congr 1
        rw [Finset.mul_sum, Finset.sum_image (fun t₁ ht₁ t₂ ht₂ h => by
          have := congrArg (fun u : Finset (Fin k) => u.erase a) h
          have h1 : a ∉ t₁ := fun ht => ha ((Finset.mem_powersetCard.mp ht₁).1 ht)
          have h2 : a ∉ t₂ := fun ht => ha ((Finset.mem_powersetCard.mp ht₂).1 ht)
          rwa [Finset.erase_insert h1, Finset.erase_insert h2] at this)]
        exact Finset.sum_congr rfl fun t ht =>
          (Finset.prod_insert fun hmem => ha ((Finset.mem_powersetCard.mp ht).1 hmem)).symm
      · rw [Finset.disjoint_left]; intro t ht1 ht2
        rcases Finset.mem_image.mp ht2 with ⟨u, _, rfl⟩
        exact ha ((Finset.mem_powersetCard.mp ht1).1 (Finset.mem_insert_self a u))

/-- Action of `Sq^b` on `prodX k = x₀ ⋯ x_{k-1}`: `Sq^b(U) = e_b(x) · U`. -/
theorem sqPolyOp_prodX (k b : ℕ) :
    sqPolyOp k b (prodX k) = MvPolynomial.esymm (Fin k) (ZMod 2) b * prodX k := by
  rw [sqPolyOp_apply, prodX, map_prod]
  have hfac : ∏ i : Fin k, totalSqPoly k (MvPolynomial.X i) =
      Polynomial.C (prodX k) * ∏ i : Fin k, (1 + Polynomial.X * Polynomial.C (MvPolynomial.X i : PolyMod2 k)) := by
    rw [prodX, map_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    simp only [totalSqPoly, MvPolynomial.aeval_X, pow_two]
    rw [mul_add, mul_one, mul_left_comm, ← map_mul]
  rw [hfac, Polynomial.coeff_C_mul, coeff_prod_one_add_X k Finset.univ b, mul_comm]; rfl

private lemma sqPolyAction_mul_prodX_div (k : ℕ) (a : SteenrodAlgebra) (f : PolyMod2 k) :
    ∃ g : PolyMod2 k, sqPolyAction k a (f * prodX k) = g * prodX k := by
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective (ZMod 2) SteenrodRel a
  induction w using FreeAlgebra.induction generalizing f with
  | grade0 r =>
    refine ⟨r • f, ?_⟩
    change sqPolyAction k (steenrodMk (algebraMap (ZMod 2) FreeSteenrod r)) (f * prodX k) = _
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, map_one,
      Module.End.one_apply, Algebra.smul_mul_assoc]
  | grade1 i =>
    refine ⟨∑ p ∈ Finset.antidiagonal i, sqPolyOp k p.1 f * MvPolynomial.esymm (Fin k) (ZMod 2) p.2, ?_⟩
    change sqPolyAction k (sqGen i) (f * prodX k) = _
    rw [sqPolyAction_sqGen, sqPolyOp_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun p _ => by rw [sqPolyOp_prodX, mul_assoc]
  | add _ _ ih₁ ih₂ =>
    rcases ih₁ f with ⟨g₁, hg₁⟩; rcases ih₂ f with ⟨g₂, hg₂⟩
    exact ⟨g₁ + g₂, by rw [map_add, map_add, LinearMap.add_apply, hg₁, hg₂, add_mul]⟩
  | mul _ _ ih₁ ih₂ =>
    rcases ih₂ f with ⟨g₂, hg₂⟩; rcases ih₁ g₂ with ⟨g₁, hg₁⟩
    exact ⟨g₁, by rw [map_mul (RingQuot.mkAlgHom (ZMod 2) SteenrodRel), map_mul (sqPolyAction k),
      Module.End.mul_apply, hg₂, hg₁]⟩

/-- Twisted Thom `𝒜`-action on `PolyMod2 k`: `(thomActionPoly k a f) * U = a · (f * U)`. -/
noncomputable def thomActionPoly (k : ℕ) :
    SteenrodAlgebra →ₐ[ZMod 2] Module.End (ZMod 2) (PolyMod2 k) where
  toFun a := (divProdX k).comp ((sqPolyAction k a).comp (LinearMap.mulRight (ZMod 2) (prodX k)))
  map_one' := LinearMap.ext fun f => by simp [divProdX_mul_prodX]
  map_mul' a b := LinearMap.ext fun f => by
    change divProdX k (sqPolyAction k (a * b) (f * prodX k)) =
      divProdX k (sqPolyAction k a (divProdX k (sqPolyAction k b (f * prodX k)) * prodX k))
    rcases sqPolyAction_mul_prodX_div k b f with ⟨g, hg⟩
    rw [map_mul (sqPolyAction k), Module.End.mul_apply, hg, divProdX_mul_prodX]
  map_zero' := LinearMap.ext fun f => by simp
  map_add' a b := LinearMap.ext fun f => by simp [map_add]
  commutes' r := LinearMap.ext fun f => by
    change divProdX k (sqPolyAction k (algebraMap (ZMod 2) SteenrodAlgebra r) (f * prodX k)) = r • f
    rw [Algebra.algebraMap_eq_smul_one, map_smul, LinearMap.smul_apply, map_one, Module.End.one_apply,
      map_smul, divProdX_mul_prodX]

theorem thomActionPoly_mul_prodX (k : ℕ) (a : SteenrodAlgebra) (f : PolyMod2 k) :
    thomActionPoly k a f * prodX k = sqPolyAction k a (f * prodX k) := by
  rcases sqPolyAction_mul_prodX_div k a f with ⟨g, hg⟩
  change divProdX k (sqPolyAction k a (f * prodX k)) * prodX k = _
  rw [hg, divProdX_mul_prodX]

/-- **Twisted Cartan Formula:** `Sq^i(f · U) = (∑_{a+b=i} Sq^a(f) · e_b(x)) · U`. -/
theorem thomActionPoly_sqGen (k i : ℕ) (f : PolyMod2 k) :
    thomActionPoly k (sqGen i) f =
      ∑ p ∈ Finset.antidiagonal i, sqPolyOp k p.1 f * MvPolynomial.esymm (Fin k) (ZMod 2) p.2 := by
  change divProdX k (sqPolyAction k (sqGen i) (f * prodX k)) = _
  rw [sqPolyAction_sqGen, sqPolyOp_mul]
  have h : ∑ p ∈ Finset.antidiagonal i, sqPolyOp k p.1 f * sqPolyOp k p.2 (prodX k) =
      (∑ p ∈ Finset.antidiagonal i, sqPolyOp k p.1 f * MvPolynomial.esymm (Fin k) (ZMod 2) p.2) * prodX k := by
    rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun p _ => by rw [sqPolyOp_prodX, mul_assoc]
  rw [h, divProdX_mul_prodX]

lemma sqPolyAction_rename_poly {k₁ k₂ : ℕ} (σ : Fin k₁ → Fin k₂) (a : SteenrodAlgebra) (f : PolyMod2 k₁) :
    sqPolyAction k₂ a (MvPolynomial.rename σ f) = MvPolynomial.rename σ (sqPolyAction k₁ a f) := by
  obtain ⟨w, rfl⟩ := RingQuot.mkAlgHom_surjective (ZMod 2) SteenrodRel a
  induction w using FreeAlgebra.induction generalizing f with
  | grade0 r =>
    change sqPolyAction k₂ (steenrodMk (algebraMap (ZMod 2) FreeSteenrod r)) _ =
      MvPolynomial.rename σ (sqPolyAction k₁ (steenrodMk (algebraMap (ZMod 2) FreeSteenrod r)) f)
    simp [Algebra.algebraMap_eq_smul_one, map_smul]
  | grade1 n =>
    change sqPolyAction k₂ (sqGen n) _ = MvPolynomial.rename σ (sqPolyAction k₁ (sqGen n) f)
    rw [sqPolyAction_sqGen, sqPolyAction_sqGen]
    have hcomp : (totalSqPoly k₂).comp (MvPolynomial.rename σ) = (Polynomial.mapAlgHom (MvPolynomial.rename σ)).comp (totalSqPoly k₁) :=
      MvPolynomial.algHom_ext fun i => by simp [totalSqPoly]
    simpa [sqPolyOp_apply, Polynomial.coeff_map] using congrArg (fun P => P.coeff n) (AlgHom.congr_fun hcomp f)
  | add _ _ ih1 ih2 => simp [map_add, ih1, ih2]
  | mul _ _ ih1 ih2 => simp [map_mul, Module.End.mul_apply, ih1, ih2]

lemma thomActionPoly_isSymmetric {k : ℕ} (a : SteenrodAlgebra) {f : PolyMod2 k} (hf : f.IsSymmetric) :
    (thomActionPoly k a f).IsSymmetric := fun σ => by
  have hprod : MvPolynomial.rename σ (prodX k) = prodX k := by
    rw [prodX, map_prod]; simp only [MvPolynomial.rename_X]
    exact Equiv.prod_comp σ fun i => (MvPolynomial.X i : PolyMod2 k)
  have hmul : MvPolynomial.rename σ (thomActionPoly k a f) * prodX k = thomActionPoly k a f * prodX k := by
    rw [← hprod, ← map_mul, thomActionPoly_mul_prodX, ← sqPolyAction_rename_poly, map_mul, hf σ, hprod,
      thomActionPoly_mul_prodX]
  have hdiv := congrArg (divProdX k) hmul
  rwa [divProdX_mul_prodX, divProdX_mul_prodX] at hdiv

lemma thomActionPoly_isHomogeneous {k p d : ℕ} {a : SteenrodAlgebra} (ha : a ∈ steenrodDeg p)
    {f : PolyMod2 k} (hf : MvPolynomial.IsHomogeneous f d) :
    MvPolynomial.IsHomogeneous (thomActionPoly k a f) (d + p) := by
  have hones : Finsupp.weight 1 (onesExp k) = k := by
    simp [Finsupp.weight_apply, onesExp, Finsupp.sum_fintype]
  have hprod : MvPolynomial.IsHomogeneous (prodX k) k := by
    rw [prodX_eq_monomial]; intro s hs
    rw [MvPolynomial.coeff_monomial] at hs; split_ifs at hs with h
    · subst h; exact hones
    · exact absurd rfl hs
  have hhom := sqPolyAction_isHomogeneous ha (hf.mul hprod)
  rw [← thomActionPoly_mul_prodX] at hhom
  intro s hs
  have hcoeff : MvPolynomial.coeff (s + onesExp k) (thomActionPoly k a f * prodX k) =
      MvPolynomial.coeff s (thomActionPoly k a f) := by
    rw [prodX_eq_monomial, MvPolynomial.coeff_mul_monomial']
    rw [if_pos (le_add_self : onesExp k ≤ s + onesExp k), add_tsub_cancel_right, mul_one]
  have hw := hhom (hcoeff.symm ▸ hs)
  rw [map_add, hones] at hw; omega

/-- Homogeneous degree-`d` symmetric polynomials in `PolyMod2 k`. -/
def symPolyDeg (k d : ℕ) : Submodule (ZMod 2) (PolyMod2 k) where
  carrier := { f | f.IsSymmetric ∧ MvPolynomial.IsHomogeneous f d }
  zero_mem' := ⟨fun _ => map_zero _, MvPolynomial.isHomogeneous_zero _ _ _⟩
  add_mem' := fun hp hq => ⟨fun σ => by rw [map_add, hp.1 σ, hq.1 σ], hp.2.add hq.2⟩
  smul_mem' := fun r _ hp => ⟨fun σ => by rw [map_smul, hp.1 σ], fun s hs => by rw [MvPolynomial.coeff_smul] at hs; exact hp.2 fun h0 => hs (by rw [h0, smul_zero])⟩

private noncomputable def thomSymActA (k p q : ℕ) : steenrodDeg p →ₗ[ZMod 2] (symPolyDeg k q →ₗ[ZMod 2] symPolyDeg k (q + p)) where
  toFun a :=
    { toFun := fun f => ⟨thomActionPoly k a.1 f.1, thomActionPoly_isSymmetric a.1 f.2.1, thomActionPoly_isHomogeneous a.2 f.2.2⟩
      map_add' := fun _ _ => Subtype.ext (map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (map_smul _ _ _) }
  map_add' _ _ := LinearMap.ext fun _ => Subtype.ext (by simp [map_add])
  map_smul' _ _ := LinearMap.ext fun _ => Subtype.ext (by simp [map_smul])

private lemma symPolyDeg_rec_val {k t₁ t₂ : ℕ} (h : t₁ = t₂) (x : symPolyDeg k t₁) : ((h ▸ x : symPolyDeg k t₂) : PolyMod2 k) = x.1 := by subst h; rfl

/-- Universal rank-`k` Thom `𝒜`-module `Sym_k · U` as a `GradedAModule`. -/
noncomputable def thomSymAModule (k : ℕ) : GradedAModule where
  carrier d := symPolyDeg k d
  addCommGroup _ := inferInstance
  module _ := inferInstance
  actA p q := thomSymActA k p q
  actA_one q f := Subtype.ext (by change thomActionPoly k 1 f.1 = f.1; simp)
  actA_mul p₁ p₂ q a b f := Subtype.ext (by rw [symPolyDeg_rec_val]; exact LinearMap.congr_fun (map_mul (thomActionPoly k) a.1 b.1) f.1)

@[simp] theorem thomSymAModule_actSq (k i d : ℕ) (f : symPolyDeg k d) :
    ((thomSymAModule k).actSq i d f).1 =
      ∑ p ∈ Finset.antidiagonal i, sqPolyOp k p.1 f.1 * MvPolynomial.esymm (Fin k) (ZMod 2) p.2 :=
  thomActionPoly_sqGen k i f.1

/-! ### Part 2: Stiefel–Whitney Polynomial Model `𝔽₂[w₁, …, w_k]` -/

/-- Weighted-degree-`d` polynomials in `𝔽₂[w₁, …, w_k]` (`wt(w_{j+1}) = j + 1`). -/
def thomSWPolyDeg (k d : ℕ) : Submodule (ZMod 2) (PolyMod2 k) where
  carrier := { P | ∀ s ∈ P.support, ∑ j : Fin k, (j.1 + 1) * s j = d }
  zero_mem' := by simp
  add_mem' := fun hP hQ s hs => (Finset.mem_union.mp (MvPolynomial.support_add hs)).elim (hP s) (hQ s)
  smul_mem' := fun _ _ hP s hs => hP s (MvPolynomial.support_smul hs)

private lemma esymm_isHomog_zmod2 (k n : ℕ) : MvPolynomial.IsHomogeneous (MvPolynomial.esymm (Fin k) (ZMod 2) n) n := by
  rw [MvPolynomial.esymm]
  exact MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => by
    rw [Finset.mem_powersetCard] at hs; rw [← hs.2, show s.card = ∑ _ ∈ s, (1 : ℕ) by simp]
    exact MvPolynomial.IsHomogeneous.prod s (fun a => MvPolynomial.X a) (fun _ => 1) (fun a _ => MvPolynomial.isHomogeneous_X (ZMod 2) a)

private lemma esymmAlgEquiv_mem_symPolyDeg (k d : ℕ) (P : thomSWPolyDeg k d) :
    (MvPolynomial.esymmAlgEquiv (Fin k) (ZMod 2) (Fintype.card_fin k) P.1).1 ∈ symPolyDeg k d := by
  refine ⟨(MvPolynomial.esymmAlgEquiv (Fin k) (ZMod 2) (Fintype.card_fin k) P.1).2, ?_⟩
  rw [MvPolynomial.esymmAlgEquiv_apply, MvPolynomial.esymmAlgHom_apply, P.1.as_sum, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun s hs => ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  have hP := MvPolynomial.IsHomogeneous.prod Finset.univ (fun j : Fin k => MvPolynomial.esymm (Fin k) (ZMod 2) (j.1 + 1) ^ s j)
    (fun j : Fin k => (j.1 + 1) * s j) (fun j _ => by simpa [mul_comm] using (esymm_isHomog_zmod2 k (j.1 + 1)).pow (s j))
  simpa [zero_add, P.2 s hs] using (MvPolynomial.isHomogeneous_C (Fin k) (MvPolynomial.coeff s P.1)).mul hP

private lemma esymmAlgEquiv_symm_mem_swPolyDeg (k d : ℕ) (f : symPolyDeg k d) :
    (MvPolynomial.esymmAlgEquiv (Fin k) (ZMod 2) (Fintype.card_fin k)).symm ⟨f.1, f.2.1⟩ ∈
      thomSWPolyDeg k d := by
  set P := (MvPolynomial.esymmAlgEquiv (Fin k) (ZMod 2) (Fintype.card_fin k)).symm ⟨f.1, f.2.1⟩
  have hP_eq : (MvPolynomial.esymmAlgEquiv (Fin k) (ZMod 2) (Fintype.card_fin k) P).1 = f.1 :=
    congrArg Subtype.val ((MvPolynomial.esymmAlgEquiv (Fin k) (ZMod 2) (Fintype.card_fin k)).apply_symm_apply ⟨f.1, f.2.1⟩)
  intro s hs
  set w := ∑ j : Fin k, (j.1 + 1) * s j
  by_contra hne
  let Pw : PolyMod2 k := ∑ t ∈ P.support.filter (fun t => ∑ j : Fin k, (j.1 + 1) * t j = w),
    MvPolynomial.monomial t (MvPolynomial.coeff t P)
  have hPw_mem : Pw ∈ thomSWPolyDeg k w := fun t ht => by
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum ht) with ⟨u, hu, htu⟩
    rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset htu)]
    exact (Finset.mem_filter.mp hu).2
  have hPw_ne : Pw ≠ 0 := fun h0 => by
    have hc := congrArg (MvPolynomial.coeff s) h0
    simp only [Pw, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial, MvPolynomial.coeff_zero] at hc
    rw [Finset.sum_ite_eq', if_pos (Finset.mem_filter.mpr ⟨hs, (rfl : ∑ j : Fin k, (j.1 + 1) * s j = w)⟩)] at hc
    exact MvPolynomial.mem_support_iff.mp hs hc
  have hImg_ne : (MvPolynomial.esymmAlgEquiv (Fin k) (ZMod 2) (Fintype.card_fin k) Pw).1 ≠ 0 := fun h0 =>
    hPw_ne ((MvPolynomial.esymmAlgEquiv (Fin k) (ZMod 2) (Fintype.card_fin k)).injective (Subtype.ext
      (h0.trans (congrArg Subtype.val (map_zero (MvPolynomial.esymmAlgEquiv (Fin k) (ZMod 2) (Fintype.card_fin k)))).symm)))
  have hImg_hom : MvPolynomial.IsHomogeneous (MvPolynomial.esymmAlgEquiv (Fin k) (ZMod 2) (Fintype.card_fin k) Pw).1 w :=
    (esymmAlgEquiv_mem_symPolyDeg k w ⟨Pw, hPw_mem⟩).2
  obtain ⟨μ, hμ⟩ := MvPolynomial.support_nonempty.mpr hImg_ne
  have hμw : Finsupp.weight 1 μ = w := hImg_hom (MvPolynomial.mem_support_iff.mp hμ)
  have hrest : MvPolynomial.coeff μ (MvPolynomial.esymmAlgEquiv (Fin k) (ZMod 2) (Fintype.card_fin k) (P - Pw)).1 = 0 := by
    have hsub : P - Pw = ∑ t ∈ P.support.filter (fun t => ¬∑ j : Fin k, (j.1 + 1) * t j = w),
        MvPolynomial.monomial t (MvPolynomial.coeff t P) := by
      have := Finset.sum_filter_add_sum_filter_not P.support (fun t => ∑ j : Fin k, (j.1 + 1) * t j = w)
        (fun t => MvPolynomial.monomial t (MvPolynomial.coeff t P))
      rw [← MvPolynomial.as_sum P] at this
      exact (eq_sub_of_add_eq' this).symm
    rw [hsub, map_sum, AddSubmonoidClass.coe_finsetSum, MvPolynomial.coeff_sum]
    refine Finset.sum_eq_zero fun t ht => ?_
    have htm : MvPolynomial.monomial t (MvPolynomial.coeff t P) ∈ thomSWPolyDeg k (∑ j : Fin k, (j.1 + 1) * t j) :=
      fun u hu => by rw [Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hu)]
    by_contra hnz
    exact (Finset.mem_filter.mp ht).2 (((esymmAlgEquiv_mem_symPolyDeg k _ ⟨_, htm⟩).2 hnz).symm.trans hμw)
  have htot : MvPolynomial.coeff μ f.1 = 0 := by
    by_contra hnz; exact hne (hμw.symm.trans (f.2.2 hnz))
  have heq : MvPolynomial.coeff μ (MvPolynomial.esymmAlgEquiv (Fin k) (ZMod 2) (Fintype.card_fin k) Pw).1 = 0 := by
    have h := congrArg (MvPolynomial.coeff μ) (show (MvPolynomial.esymmAlgEquiv (Fin k) (ZMod 2) (Fintype.card_fin k) (P - Pw)).1 =
      f.1 - (MvPolynomial.esymmAlgEquiv (Fin k) (ZMod 2) (Fintype.card_fin k) Pw).1 by
        rw [map_sub, Subalgebra.coe_sub, hP_eq])
    rw [hrest, MvPolynomial.coeff_sub, htot, zero_sub] at h; exact neg_eq_zero.mp h.symm
  exact MvPolynomial.mem_support_iff.mp hμ heq

/-- Linear equivalence `thomSWPolyDeg k d ≃ₗ[ZMod 2] symPolyDeg k d` via `esymmAlgEquiv`. -/
noncomputable def esymmDegEquiv (k d : ℕ) : thomSWPolyDeg k d ≃ₗ[ZMod 2] symPolyDeg k d where
  toFun P := ⟨(MvPolynomial.esymmAlgEquiv (Fin k) (ZMod 2) (Fintype.card_fin k) P.1).1,
    esymmAlgEquiv_mem_symPolyDeg k d P⟩
  invFun f := ⟨(MvPolynomial.esymmAlgEquiv (Fin k) (ZMod 2) (Fintype.card_fin k)).symm ⟨f.1, f.2.1⟩,
    esymmAlgEquiv_symm_mem_swPolyDeg k d f⟩
  map_add' _ _ := Subtype.ext (by simp [map_add])
  map_smul' _ _ := Subtype.ext (by simp [map_smul])
  left_inv P := Subtype.ext ((MvPolynomial.esymmAlgEquiv (Fin k) (ZMod 2) (Fintype.card_fin k)).symm_apply_apply P.1)
  right_inv f := Subtype.ext (by
    dsimp only
    exact congrArg Subtype.val
      ((MvPolynomial.esymmAlgEquiv (Fin k) (ZMod 2) (Fintype.card_fin k)).apply_symm_apply ⟨f.1, f.2.1⟩))

private noncomputable def thomSWActA (k p q : ℕ) :
    steenrodDeg p →ₗ[ZMod 2] (thomSWPolyDeg k q →ₗ[ZMod 2] thomSWPolyDeg k (q + p)) where
  toFun a := (esymmDegEquiv k (q + p)).symm.toLinearMap.comp
    ((thomSymActA k p q a).comp (esymmDegEquiv k q).toLinearMap)
  map_add' a b := LinearMap.ext fun P => by
    change (esymmDegEquiv k (q + p)).symm ((thomSymActA k p q (a + b)) (esymmDegEquiv k q P)) = _
    rw [map_add, LinearMap.add_apply, map_add]; rfl
  map_smul' r a := LinearMap.ext fun P => by
    change (esymmDegEquiv k (q + p)).symm ((thomSymActA k p q (r • a)) (esymmDegEquiv k q P)) = _
    rw [map_smul, LinearMap.smul_apply, map_smul]; rfl

private lemma esymmDegEquiv_symm_rec {k t₁ t₂ : ℕ} (h : t₁ = t₂) (x : symPolyDeg k t₁) :
    (esymmDegEquiv k t₂).symm (h ▸ x) = h ▸ (esymmDegEquiv k t₁).symm x := by subst h; rfl

/-- Rank-`k` Thom `𝒜`-module on Stiefel–Whitney polynomials `𝔽₂[w₁, …, w_k]`. -/
noncomputable def thomSWAModule (k : ℕ) : GradedAModule where
  carrier d := thomSWPolyDeg k d
  addCommGroup _ := inferInstance
  module _ := inferInstance
  actA p q := thomSWActA k p q
  actA_one q P := by
    change (esymmDegEquiv k q).symm ((thomSymActA k 0 q ⟨1, one_mem_steenrodDeg⟩) (esymmDegEquiv k q P)) = P
    have h1 : thomSymActA k 0 q ⟨1, one_mem_steenrodDeg⟩ (esymmDegEquiv k q P) = esymmDegEquiv k q P :=
      (thomSymAModule k).actA_one q (esymmDegEquiv k q P)
    rw [h1, LinearEquiv.symm_apply_apply]
  actA_mul p₁ p₂ q a b P := by
    change (esymmDegEquiv k (q + (p₁ + p₂))).symm ((thomSymActA k (p₁ + p₂) q ⟨a.1 * b.1, mul_mem_steenrodDeg a.2 b.2⟩) (esymmDegEquiv k q P)) =
      (show q + p₂ + p₁ = q + (p₁ + p₂) by omega) ▸
        (esymmDegEquiv k (q + p₂ + p₁)).symm (thomSymActA k p₁ (q + p₂) a (esymmDegEquiv k (q + p₂)
          ((esymmDegEquiv k (q + p₂)).symm (thomSymActA k p₂ q b (esymmDegEquiv k q P)))))
    have hm : thomSymActA k (p₁ + p₂) q ⟨a.1 * b.1, mul_mem_steenrodDeg a.2 b.2⟩ (esymmDegEquiv k q P) =
        (show q + p₂ + p₁ = q + (p₁ + p₂) by omega) ▸
          thomSymActA k p₁ (q + p₂) a (thomSymActA k p₂ q b (esymmDegEquiv k q P)) :=
      (thomSymAModule k).actA_mul p₁ p₂ q a b (esymmDegEquiv k q P)
    rw [hm, esymmDegEquiv_symm_rec, LinearEquiv.apply_symm_apply]

/-- Canonical `AHom` isomorphism `thomSWAModule k ≃ thomSymAModule k`. -/
noncomputable def thomSWEquivSym (k : ℕ) : AHom (thomSWAModule k) (thomSymAModule k) where
  toFun d := (esymmDegEquiv k d).toLinearMap
  map_actA p q a P := by
    change esymmDegEquiv k (q + p) ((esymmDegEquiv k (q + p)).symm (((thomSymAModule k).actA p q a) (esymmDegEquiv k q P))) = _
    exact (esymmDegEquiv k (q + p)).apply_symm_apply _

theorem thomSWEquivSym_bijective (k d : ℕ) : Function.Bijective ((thomSWEquivSym k).toFun d) :=
  (esymmDegEquiv k d).bijective

/-! ### Part 3: `k`-Fold Cartan Evaluation and `tupleToExp` Lemmas -/

private lemma coeff_rename_castSucc_last_gen {m : ℕ} (f : PolyMod2 m) (g : PolyMod2 1)
    (e1 : Fin m →₀ ℕ) (r : ℕ) :
    MvPolynomial.coeff (e1.mapDomain Fin.castSucc + Finsupp.single (Fin.last m) r)
      (MvPolynomial.rename Fin.castSucc f * MvPolynomial.rename (fun _ : Fin 1 => Fin.last m) g) =
    MvPolynomial.coeff e1 f * MvPolynomial.coeff (Finsupp.single 0 r) g := by
  let snoc : (Fin m →₀ ℕ) → (Fin 1 →₀ ℕ) → (Fin (m + 1) →₀ ℕ) :=
    fun a b => a.mapDomain Fin.castSucc + b.mapDomain (fun _ : Fin 1 => Fin.last m)
  have hnot1 : Fin.last m ∉ Set.range (Fin.castSucc : Fin m → Fin (m + 1)) := fun ⟨j, hj⟩ => Fin.castSucc_ne_last j hj
  have hnot2 : ∀ i : Fin m, i.castSucc ∉ Set.range (fun _ : Fin 1 => Fin.last m) := fun i ⟨_, hj⟩ => Fin.castSucc_ne_last i hj.symm
  have hsnoc_inj : ∀ a b c d, snoc a b = snoc c d ↔ a = c ∧ b = d := fun a b c d =>
    ⟨fun h => ⟨Finsupp.ext fun i => by
        simpa [snoc, Finsupp.mapDomain_apply (Fin.castSucc_injective m), Finsupp.mapDomain_of_notMem_range _ _ (hnot2 i)]
          using congrArg (fun u : Fin (m + 1) →₀ ℕ => u i.castSucc) h,
      Finsupp.ext fun i => by
        fin_cases i; have hi := congrArg (fun u : Fin (m + 1) →₀ ℕ => u (Fin.last m)) h
        have hb : b = Finsupp.single 0 (b 0) := Finsupp.ext fun x => by fin_cases x; simp
        have hd : d = Finsupp.single 0 (d 0) := Finsupp.ext fun x => by fin_cases x; simp
        simp only [snoc, Finsupp.add_apply, Finsupp.mapDomain_of_notMem_range _ _ hnot1, zero_add] at hi
        rw [hb, hd, Finsupp.mapDomain_single, Finsupp.mapDomain_single] at hi; simpa using hi⟩,
     fun ⟨h1, h2⟩ => h1 ▸ h2 ▸ rfl⟩
  have hmul : MvPolynomial.rename Fin.castSucc f * MvPolynomial.rename (fun _ : Fin 1 => Fin.last m) g =
      ∑ a ∈ f.support, ∑ b ∈ g.support, MvPolynomial.monomial (snoc a b) (MvPolynomial.coeff a f * MvPolynomial.coeff b g) := by
    conv_lhs => rw [MvPolynomial.as_sum f, MvPolynomial.as_sum g]
    simp only [map_sum, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by simp [MvPolynomial.rename_monomial, MvPolynomial.monomial_mul, snoc]
  rw [show e1.mapDomain Fin.castSucc + Finsupp.single (Fin.last m) r = snoc e1 (Finsupp.single 0 r) by simp [snoc, Finsupp.mapDomain_single],
    hmul, MvPolynomial.coeff_sum]
  have hinner : ∀ a ∈ f.support, MvPolynomial.coeff (snoc e1 (Finsupp.single 0 r))
      (∑ b ∈ g.support, MvPolynomial.monomial (snoc a b) (MvPolynomial.coeff a f * MvPolynomial.coeff b g)) =
      if a = e1 then MvPolynomial.coeff e1 f * MvPolynomial.coeff (Finsupp.single 0 r) g else 0 := fun a _ => by
    rw [MvPolynomial.coeff_sum]; by_cases ha : a = e1
    · subst ha; rw [if_pos rfl]; by_cases hb : Finsupp.single (0 : Fin 1) r ∈ g.support
      · rw [Finset.sum_eq_single (Finsupp.single 0 r)
          (fun b _ hne => by rw [MvPolynomial.coeff_monomial, if_neg (by rw [hsnoc_inj]; simp [hne])])
          (fun hn => absurd hb hn)]; simp [MvPolynomial.coeff_monomial]
      · rw [MvPolynomial.notMem_support_iff.mp hb, mul_zero]
        exact Finset.sum_eq_zero fun b hb' => by
          rw [MvPolynomial.coeff_monomial, if_neg (by rw [hsnoc_inj]; simp [show b ≠ Finsupp.single 0 r from fun h => hb (h ▸ hb')])]
    · rw [if_neg ha]; exact Finset.sum_eq_zero fun b _ => by rw [MvPolynomial.coeff_monomial, if_neg (by rw [hsnoc_inj]; simp [ha])]
  rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq']; split_ifs with ha <;> [rfl; rw [MvPolynomial.notMem_support_iff.mp ha, zero_mul]]

/-- `k`-fold Cartan evaluation: `coeff (x^m) (a · x^j) = ⟨a, ∏ thomSeriesPow (j i) (m i)⟩`. -/
theorem coeff_sqPolyAction_prod_X_pow :
    ∀ (k : ℕ) (a : SteenrodAlgebra) (j m : Fin k → ℕ),
      MvPolynomial.coeff (Finsupp.equivFunOnFinite.symm m)
        (sqPolyAction k a (∏ i : Fin k, MvPolynomial.X i ^ j i)) =
      milnorPairing a (∏ i : Fin k, thomSeriesPow (j i) (m i))
  | 0, a, _, m => by
    have h0 : sqPolyAction 0 a 1 = steenrodCounit a • (1 : PolyMod2 0) := by
      have ha : a ∈ ⨆ d : ℕ, steenrodDeg d := by rw [iSup_steenrodDeg_eq_top]; trivial
      induction ha using Submodule.iSup_induction' with
      | mem d u hu =>
        cases d with
        | zero =>
          have hu0 : u = steenrodCounit u • (1 : SteenrodAlgebra) := by
            have h1 := degProj_of_mem_steenrodDeg (d := 0) hu; rw [if_pos rfl, degProj_zero_eq_counit] at h1; exact h1.symm
          rw [hu0]; simp [map_smul]
        | succ d' =>
          rw [steenrodCounit_of_mem_steenrodDeg_pos (Nat.succ_pos d') hu, zero_smul]; ext e
          have he0 : e = 0 := Finsupp.ext fun i => i.elim0
          by_contra hnz
          have hw := sqPolyAction_isHomogeneous hu (MvPolynomial.isHomogeneous_one (Fin 0) (ZMod 2)) hnz
          rw [he0] at hw; simp at hw
      | zero => simp
      | add _ _ _ _ ih1 ih2 => rw [map_add, LinearMap.add_apply, map_add, add_smul, ih1, ih2]
    have he0 : Finsupp.equivFunOnFinite.symm m = 0 := Finsupp.ext fun i => i.elim0
    rw [Fintype.prod_empty, Fintype.prod_empty, h0, milnorPairing_one, MvPolynomial.coeff_smul, he0, MvPolynomial.coeff_one, if_pos rfl, smul_eq_mul, mul_one]
  | k + 1, a, j, m => by
    have hprod : (∏ i : Fin (k + 1), (MvPolynomial.X i : PolyMod2 (k + 1)) ^ j i) =
        MvPolynomial.rename Fin.castSucc (∏ i : Fin k, MvPolynomial.X i ^ j i.castSucc) *
          MvPolynomial.rename (fun _ : Fin 1 => Fin.last k) (MvPolynomial.X 0 ^ j (Fin.last k)) := by simp [Fin.prod_univ_castSucc, map_prod]
    have hnot1 : Fin.last k ∉ Set.range (Fin.castSucc : Fin k → Fin (k + 1)) := fun ⟨i, hi⟩ => Fin.castSucc_ne_last i hi
    have hexp : Finsupp.equivFunOnFinite.symm m = (Finsupp.equivFunOnFinite.symm fun i : Fin k => m i.castSucc).mapDomain Fin.castSucc +
        Finsupp.single (Fin.last k) (m (Fin.last k)) := Finsupp.ext fun i => Fin.lastCases
      (by simp [Finsupp.mapDomain_of_notMem_range _ _ hnot1])
      (fun r => by simp [Finsupp.single_eq_of_ne (Fin.castSucc_ne_last r), Finsupp.mapDomain_apply (Fin.castSucc_injective k)]) i
    rw [hprod, sqPolyAction_mul_poly, Fin.prod_univ_castSucc, milnorPairing_mul_right, hexp]
    have hlin : ∀ z : SteenrodAlgebra ⊗[ZMod 2] SteenrodAlgebra,
        MvPolynomial.coeff ((Finsupp.equivFunOnFinite.symm fun i : Fin k => m i.castSucc).mapDomain Fin.castSucc + Finsupp.single (Fin.last k) (m (Fin.last k)))
          (mulEvalPoly (k + 1) (MvPolynomial.rename Fin.castSucc (∏ i : Fin k, MvPolynomial.X i ^ j i.castSucc))
            (MvPolynomial.rename (fun _ : Fin 1 => Fin.last k) (MvPolynomial.X 0 ^ j (Fin.last k))) z) =
        milnorPairingTensor z ((∏ i : Fin k, thomSeriesPow (j i.castSucc) (m i.castSucc)) ⊗ₜ[ZMod 2] thomSeriesPow (j (Fin.last k)) (m (Fin.last k))) := fun z => by
      induction z using TensorProduct.induction_on with
      | zero => simp
      | tmul u v =>
        change MvPolynomial.coeff _ (sqPolyAction (k + 1) u (MvPolynomial.rename Fin.castSucc _) * sqPolyAction (k + 1) v (MvPolynomial.rename (fun _ : Fin 1 => Fin.last k) _)) = _
        rw [sqPolyAction_rename_poly, sqPolyAction_rename_poly, coeff_rename_castSucc_last_gen,
          coeff_sqPolyAction_prod_X_pow k u (fun i => j i.castSucc) (fun i => m i.castSucc),
          coeff_sqPolyAction_X_pow (j (Fin.last k)) (m (Fin.last k)) v, milnorPairingTensor_tmul]
      | add _ _ ih1 ih2 => rw [map_add, MvPolynomial.coeff_add, map_add, LinearMap.add_apply, ih1, ih2]
    exact hlin (steenrodCoprod a)

/-- Convert a `k`-tuple of exponents `s : Fin k → ℕ` to its `ThomDualAlg` monomial exponent. -/
noncomputable def tupleToExp {k : ℕ} (s : Fin k → ℕ) : ℕ →₀ ℕ :=
  ∑ i : Fin k, if s i = 0 then 0 else Finsupp.single (s i - 1) 1

lemma prod_bGen_eq_monomial {k : ℕ} (s : Fin k → ℕ) :
    ∏ i : Fin k, bGen (s i) = MvPolynomial.monomial (tupleToExp s) (1 : ZMod 2) := by
  have h := fun t : Finset (Fin k) => show ∏ i ∈ t, bGen (s i) =
      MvPolynomial.monomial (∑ i ∈ t, if s i = 0 then 0 else Finsupp.single (s i - 1) 1) (1 : ZMod 2) by
    classical induction t using Finset.induction_on with
    | empty => simp [MvPolynomial.monomial_zero']
    | insert a t ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]; by_cases hsa : s a = 0
      · rw [hsa, bGen_zero, one_mul, if_pos rfl, zero_add]
      · rw [if_neg hsa]; conv_lhs => rw [show s a = (s a - 1) + 1 by omega]
        rw [bGen_succ, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul]
  exact h Finset.univ

lemma thomMonoDeg_tupleToExp {k : ℕ} (s : Fin k → ℕ) : thomMonoDeg (tupleToExp s) = ∑ i : Fin k, s i := by
  have h : ∀ t : Finset (Fin k), thomMonoDeg (∑ i ∈ t, if s i = 0 then 0 else Finsupp.single (s i - 1) 1) = ∑ i ∈ t, s i := fun t => by
    classical induction t using Finset.induction_on with
    | empty => simp [thomMonoDeg_zero]
    | insert a t ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha, thomMonoDeg_add, ih]
      split_ifs with h0 <;> [rw [h0, thomMonoDeg_zero]; (rw [thomMonoDeg_single, one_mul]; omega)]
  exact h Finset.univ

/-- Every `ThomDualAlg` monomial of degree `≤ k` is realized by a `k`-tuple `s : Fin k →₀ ℕ`. -/
lemma exists_tuple_of_thomMonoDeg_le {k : ℕ} {e : ℕ →₀ ℕ} (h : thomMonoDeg e ≤ k) :
    ∃ s : Fin k →₀ ℕ, tupleToExp s = e := by
  have hlist : ∀ e : ℕ →₀ ℕ, ∃ L : List ℕ, L.length ≤ thomMonoDeg e ∧
      (L.map fun x => if x = 0 then (0 : ℕ →₀ ℕ) else Finsupp.single (x - 1) 1).sum = e := fun e => by
    induction e using Finsupp.induction with
    | zero => exact ⟨[], by simp [thomMonoDeg_zero]⟩
    | single_add n c e _ _ ih =>
      rcases ih with ⟨L, hlen, hsum⟩
      refine ⟨List.replicate c (n + 1) ++ L, ?_, ?_⟩
      · rw [List.length_append, List.length_replicate, thomMonoDeg_add, thomMonoDeg_single]
        have := Nat.le_mul_of_pos_right c (by omega : 0 < n + 1); omega
      · rw [List.map_append, List.sum_append, hsum, List.map_replicate, List.sum_replicate,
          if_neg (Nat.succ_ne_zero n), Nat.add_sub_cancel, Finsupp.smul_single, smul_eq_mul, mul_one]
  have hfin_sum : ∀ (L : List ℕ) (f : ℕ → (ℕ →₀ ℕ)),
      ∑ i : Fin L.length, f L[i.1] = (L.map f).sum := by
    intro L f; induction L with
    | nil => simp
    | cons a L ih =>
      rw [List.map_cons, List.sum_cons]
      exact (Fin.sum_univ_succ (n := L.length) (f := fun i : Fin (a :: L).length => f (a :: L)[i.1])).trans (by simp [ih])
  rcases hlist e with ⟨L, hlen, hsum⟩
  let s : Fin k →₀ ℕ := Finsupp.equivFunOnFinite.symm fun i => if hi : i.1 < L.length then L[i.1] else 0
  refine ⟨s, ?_⟩
  have hL : L.length ≤ k := hlen.trans h
  have htuple : tupleToExp s = ∑ i : Fin L.length,
      (if L[i.1] = 0 then (0 : ℕ →₀ ℕ) else Finsupp.single (L[i.1] - 1) 1) := by
    rw [tupleToExp]
    have hsplit : ∑ i : Fin k, (if s i = 0 then (0 : ℕ →₀ ℕ) else Finsupp.single (s i - 1) 1) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin k => i.1 < L.length),
          (if s i = 0 then (0 : ℕ →₀ ℕ) else Finsupp.single (s i - 1) 1) := by
      symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hnot => ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hnot
      rw [if_pos (by simp [s, dif_neg hnot])]
    rw [hsplit]
    refine Finset.sum_bij (fun i hi => (⟨i.1, (Finset.mem_filter.mp hi).2⟩ : Fin L.length))
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := L.length)) h))
      (fun j _ => ⟨⟨j.1, lt_of_lt_of_le j.2 hL⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      (fun i hi => by
        have hlt : i.1 < L.length := (Finset.mem_filter.mp hi).2
        rw [show s i = L[i.1]'hlt by simp [s, dif_pos hlt]])
  exact htuple.trans ((hfin_sum L fun x => if x = 0 then (0 : ℕ →₀ ℕ) else Finsupp.single (x - 1) 1).trans hsum)

/-- Symmetric polynomials assign equal coefficients to tuples with equal `tupleToExp`. -/
lemma coeff_eq_of_tupleToExp_eq {k : ℕ} {f : PolyMod2 k} (hf : f.IsSymmetric)
    {s₁ s₂ : Fin k →₀ ℕ} (h : tupleToExp s₁ = tupleToExp s₂) :
    MvPolynomial.coeff s₁ f = MvPolynomial.coeff s₂ f := by
  have hcard_pos : ∀ (s : Fin k →₀ ℕ) (n : ℕ),
      (tupleToExp s) n = (Finset.univ.filter fun i : Fin k => s i = n + 1).card := fun s n => by
    rw [tupleToExp, Finsupp.finsetSum_apply, Finset.card_eq_sum_ones, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h0 : s i = 0
    · rw [if_pos h0, if_neg (by omega)]; rfl
    · rw [if_neg h0, Finsupp.single_apply]
      by_cases heq : s i = n + 1 <;> [rw [if_pos (by omega), if_pos heq]; rw [if_neg (by omega), if_neg heq]]
  have hcard_all : ∀ v : ℕ, Fintype.card { i : Fin k // s₁ i = v } = Fintype.card { i : Fin k // s₂ i = v } := by
    intro v; simp only [Fintype.card_subtype]
    cases v with
    | succ n => rw [← hcard_pos s₁ n, ← hcard_pos s₂ n, h]
    | zero =>
      have hnz : ∀ s : Fin k →₀ ℕ, (Finset.univ.filter fun i : Fin k => s i = 0).card +
          (tupleToExp s).sum (fun _ c => c) = k := fun s => by
        have hsum : ∀ t : Finset (Fin k),
            (∑ i ∈ t, if s i = 0 then (0 : ℕ →₀ ℕ) else Finsupp.single (s i - 1) 1).sum (fun _ c => c) =
              (t.filter fun i => s i ≠ 0).card := fun t => by
          classical induction t using Finset.induction_on with
          | empty => simp
          | insert a t ha ih =>
            rw [Finset.sum_insert ha, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), ih,
              Finset.filter_insert]
            by_cases h0 : s a = 0
            · rw [if_pos h0, if_neg (not_not.mpr h0), Finsupp.sum_zero_index, zero_add]
            · rw [if_neg h0, if_pos h0, Finsupp.sum_single_index rfl,
                Finset.card_insert_of_notMem (fun hm => ha (Finset.mem_filter.mp hm).1), add_comm]
        rw [tupleToExp, hsum Finset.univ, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
      have h1 := hnz s₁; have h2 := hnz s₂; rw [h] at h1; omega
  let e : ∀ v : ℕ, { i : Fin k // s₁ i = v } ≃ { i : Fin k // s₂ i = v } :=
    fun v => Fintype.equivOfCardEq (hcard_all v)
  have he_cast : ∀ {v₁ v₂ : ℕ} (hv : v₁ = v₂) (x : { i : Fin k // s₁ i = v₁ }),
      (e v₂ ⟨x.1, x.2.trans hv⟩).1 = (e v₁ x).1 := by rintro _ _ rfl _; rfl
  have hes_cast : ∀ {v₁ v₂ : ℕ} (hv : v₁ = v₂) (x : { i : Fin k // s₂ i = v₁ }),
      ((e v₂).symm ⟨x.1, x.2.trans hv⟩).1 = ((e v₁).symm x).1 := by rintro _ _ rfl _; rfl
  let σ : Equiv.Perm (Fin k) :=
    { toFun := fun i => (e (s₂ i)).symm ⟨i, rfl⟩
      invFun := fun j => (e (s₁ j)) ⟨j, rfl⟩
      left_inv := fun i => by
        dsimp only
        have h1 : s₂ i = s₁ ((e (s₂ i)).symm ⟨i, rfl⟩).1 := ((e (s₂ i)).symm ⟨i, rfl⟩).2.symm
        rw [he_cast h1 ((e (s₂ i)).symm ⟨i, rfl⟩)]; simp
      right_inv := fun j => by
        dsimp only
        have h1 : s₁ j = s₂ ((e (s₁ j)) ⟨j, rfl⟩).1 := ((e (s₁ j)) ⟨j, rfl⟩).2.symm
        rw [hes_cast h1 ((e (s₁ j)) ⟨j, rfl⟩)]; simp }
  have hσ : s₂.mapDomain σ = s₁ := Finsupp.ext fun j => by
    conv_lhs => rw [← σ.apply_symm_apply j, Finsupp.mapDomain_apply σ.injective]
    exact ((e (s₁ j)) ⟨j, rfl⟩).2
  have hren := congrArg (MvPolynomial.coeff s₁) (hf σ)
  conv_lhs at hren => rw [← hσ, MvPolynomial.coeff_rename_mapDomain σ σ.injective]
  exact hren.symm

end SymmetryPhysics.Topology.GeometricBordism
