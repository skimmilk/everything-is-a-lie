/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralOpenPair
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.TrivialBundleThom

/-!
# Integral Euclidean Thom Class and Trivial-Bundle Thom Isomorphism

Constructs `intStdThomClass r ∈ H^r(ℝ^r, ℝ^r \ {0}; ℤ)` and proves:
1. Rank-1 Thom class `intRealThomClass`, `reduceMod2Rel_intRealThomClass`,
   `intRealThomClass_neg`, `intRealThomClass_scale`, and `intProdRealThomIso`.
2. Trivial-bundle Thom isomorphism `intTrivialBundleThomIso`, `intStdThomEquivInt`,
   vanishing `intStdThom_ne_subsingleton` (`k ≠ r`), and `reduceMod2Rel_intStdThomClass`.
-/

noncomputable section

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open CategoryTheory Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
open scoped BigOperators

/-! ### 1. Rank-1 Integral Real Thom Class and Product Thom Isomorphism -/

private lemma intCochainCup_val {S : SSet.{0}} {p q : ℕ} (a : IntCochain S p) (b : IntCochain S q) (σ : S _⦋p + q⦌) :
    intCochainCup S a b σ = a (S.map (frontFace p q).op σ) * b (S.map (backFace p q).op σ) := rfl
private lemma intTopRelCohomologyMap_intCupRelRight {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y}
    (f : C(X, Y)) (hf : Set.MapsTo f A B) {p q : ℕ} (x : IntTopCohomology Y p) (u : IntTopRelCohomology Y B q) :
    intTopRelCohomologyMap f hf (p + q) (intCupRelRight (topSSet Y) (subspaceSubcomplex Y B) x u) =
      intCupRelRight (topSSet X) (subspaceSubcomplex X A) (intTopCohomologyMap f p x) (intTopRelCohomologyMap f hf q u) :=
  intRelCohomologyMap_intCupRelRight _ _ x u
private lemma intTopCohomologyMap_comp_eq {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, Z)} (hfg : ∀ x, g (f x) = h x) (k : ℕ) (x : IntTopCohomology Z k) :
    intTopCohomologyMap f k (intTopCohomologyMap g k x) = intTopCohomologyMap h k x :=
  Quotient.inductionOn' x fun α => congrArg (intCohomologyMk _ k) (Subtype.ext (funext fun _ => congrArg α.1 (((TopCat.of Z).toSSetObjEquiv _).injective (by ext _; exact hfg _))))
private lemma intTopRelCohomologyMap_comp_eq {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {A : Set X} {B : Set Y} {C : Set Z} {f : C(X, Y)} {g : C(Y, Z)} {h : C(X, Z)} {hf : Set.MapsTo f A B} {hg : Set.MapsTo g B C} {hh : Set.MapsTo h A C}
    (hfg : ∀ x, g (f x) = h x) (k : ℕ) (x : IntTopRelCohomology Z C k) :
    intTopRelCohomologyMap f hf k (intTopRelCohomologyMap g hg k x) = intTopRelCohomologyMap h hh k x :=
  Quotient.inductionOn' x fun α => congrArg (intRelCohomologyMk _ _ k) (Subtype.ext (funext fun _ => congrArg α.1 (((TopCat.of Z).toSSetObjEquiv _).injective (by ext _; exact hfg _))))
private lemma intRelCohomologyCast_symm_cancel {S : SSet.{0}} {A : S.Subcomplex} {m n : ℕ} (h : m = n) (z : IntRelCohomology S A m) :
    intRelCohomologyCast S A h.symm (intRelCohomologyCast S A h z) = z := by subst h; rfl

/-- Linear equivalence on `IntTopRelCohomology` induced by a pair homeomorphism. -/
def intTopPairHomeomorphEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (e : X ≃ₜ Y) (hAB : ∀ x, x ∈ A ↔ e x ∈ B) (k : ℕ) :
    IntTopRelCohomology Y B k ≃ₗ[ℤ] IntTopRelCohomology X A k where
  toFun := intTopRelCohomologyMap ⟨e, e.continuous⟩ (fun x hx => (hAB x).mp hx) k
  invFun := intTopRelCohomologyMap ⟨e.symm, e.symm.continuous⟩ (fun y hy => (hAB (e.symm y)).mpr (by simpa using hy)) k
  map_add' := map_add _; map_smul' := map_smul _
  left_inv z := Quotient.inductionOn' z fun α => congrArg (intRelCohomologyMk _ _ k)
    (Subtype.ext (funext fun _ => congrArg α.1 (((TopCat.of Y).toSSetObjEquiv _).injective (by ext _; exact e.apply_symm_apply _))))
  right_inv z := Quotient.inductionOn' z fun α => congrArg (intRelCohomologyMk _ _ k)
    (Subtype.ext (funext fun _ => congrArg α.1 (((TopCat.of X).toSSetObjEquiv _).injective (by ext _; exact e.symm_apply_apply _))))

private lemma stdSimplex_sign_const' {k : ℕ} (f : C(stdSimplex ℝ (Fin (k + 1)), ℝ))
    (hf : ∀ t, f t ≠ 0) (t₁ t₂ : stdSimplex ℝ (Fin (k + 1))) : 0 < f t₁ ↔ 0 < f t₂ := by
  have hdir : ∀ a b : stdSimplex ℝ (Fin (k + 1)), 0 < f a → 0 < f b := fun a b ha => by
    by_contra hb; have hb' : f b < 0 := lt_of_le_of_ne (not_lt.mp hb) (hf b)
    let γ : ℝ → stdSimplex ℝ (Fin (k + 1)) := fun s =>
      let s' : ℝ := Set.projIcc (0 : ℝ) 1 zero_le_one s
      ⟨(1 - s') • a.1 + s' • b.1, fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr (Set.projIcc (0 : ℝ) 1 zero_le_one s).2.2) (a.2.1 i))
        (mul_nonneg (Set.projIcc (0 : ℝ) 1 zero_le_one s).2.1 (b.2.1 i)),
        by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum, a.2.2, b.2.2, mul_one]; ring⟩
    have hγ : Continuous γ := Continuous.subtype_mk (((continuous_const.sub (continuous_subtype_val.comp continuous_projIcc)).smul continuous_const).add
      ((continuous_subtype_val.comp continuous_projIcc).smul continuous_const)) _
    have h0 : f (γ 0) = f a := congrArg f (Subtype.ext (by simp [γ, Set.projIcc_left]))
    have h1 : f (γ 1) = f b := congrArg f (Subtype.ext (by simp [γ, Set.projIcc_right]))
    rcases intermediate_value_Icc' zero_le_one (f.continuous.comp hγ).continuousOn
      (by show (0 : ℝ) ∈ Set.Icc (f (γ 1)) (f (γ 0)); rw [h0, h1]; exact ⟨hb'.le, ha.le⟩) with ⟨s, _, hs⟩
    exact hf (γ s) hs
  exact ⟨hdir t₁ t₂, hdir t₂ t₁⟩

/-- Integral 0-cochain on `ℝ` equal to `1` on `(0, ∞)` and `0` on `(-∞, 0]`. -/
def intChiPos : IntCochain (topSSet ℝ) 0 := fun σ =>
  if 0 < ((TopCat.of ℝ).toSSetObjEquiv (op ⦋0⦌) σ) (stdSimplexVertex 0) then 1 else 0

private lemma intCoboundary_chiPos_mem_rel :
    intCoboundary (topSSet ℝ) 0 intChiPos ∈ intRelCochains (topSSet ℝ) (subspaceSubcomplex ℝ realNonzero) 1 := by
  rw [intRelCochains_mem_iff]; intro σ hσ
  change ∑ i : Fin 2, (-1 : ℤ) ^ i.1 * intChiPos ((topSSet ℝ).δ i σ) = 0
  rw [Fin.sum_univ_two]; simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_one, pow_one, neg_one_mul]
  let d0 : stdSimplex ℝ (Fin 2) := (SimplexCategory.toTop.{0}.map (SimplexCategory.δ (0 : Fin 2)) (ULift.up (stdSimplexVertex 0))).down
  let d1 : stdSimplex ℝ (Fin 2) := (SimplexCategory.toTop.{0}.map (SimplexCategory.δ (1 : Fin 2)) (ULift.up (stdSimplexVertex 0))).down
  have hiff := stdSimplex_sign_const' (k := 1) ((TopCat.of ℝ).toSSetObjEquiv (op ⦋1⦌) σ) (fun t => hσ ⟨t, rfl⟩) d0 d1
  have heq : intChiPos ((topSSet ℝ).δ 0 σ) = intChiPos ((topSSet ℝ).δ 1 σ) := by
    change (if 0 < ((TopCat.of ℝ).toSSetObjEquiv (op ⦋1⦌) σ) d0 then (1 : ℤ) else 0) =
      if 0 < ((TopCat.of ℝ).toSSetObjEquiv (op ⦋1⦌) σ) d1 then 1 else 0
    simp only [hiff]
  rw [heq]; ring

/-- Canonical integral rank-1 Thom class `u₁ ∈ H^1(ℝ, ℝ \ {0}; ℤ)`. -/
def intRealThomClass : IntTopRelCohomology ℝ realNonzero 1 :=
  intRelCohomologyMk (topSSet ℝ) (subspaceSubcomplex ℝ realNonzero) 1
    ⟨intCoboundary (topSSet ℝ) 0 intChiPos, intCoboundary_chiPos_mem_rel, intCoboundary_intCoboundary _ 0 _⟩

lemma reduceMod2Rel_intRealThomClass :
    reduceMod2Rel (topSSet ℝ) (subspaceSubcomplex ℝ realNonzero) 1 intRealThomClass = realThomClass := by
  refine congrArg (relCohomologyMk _ _ 1) (Subtype.ext (funext fun σ => ?_))
  change ((intCoboundary (topSSet ℝ) 0 intChiPos σ : ℤ) : ZMod 2) = Mod2CapProduct.coboundary (topSSet ℝ) 0 chiPos σ
  rw [intCoboundary_apply, coboundary_apply, Int.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, show (-1 : ZMod 2) = 1 by decide, one_pow, one_mul]
  change ((if 0 < _ then (1 : ℤ) else 0 : ℤ) : ZMod 2) = if 0 < _ then 1 else 0; split_ifs <;> simp

/-- Negation on `ℝ` multiplies `intRealThomClass` by `-1`. -/
theorem intRealThomClass_neg :
    intTopRelCohomologyMap (A := realNonzero) (B := realNonzero) ⟨Neg.neg, continuous_neg⟩ (fun _ h => neg_ne_zero.mpr h) 1
      intRealThomClass = -intRealThomClass := by
  rw [← add_eq_zero_iff_eq_neg]; change intRelCohomologyMk _ _ 1 _ + intRelCohomologyMk _ _ 1 _ = 0
  rw [← map_add]; refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
  let w : IntCochain (topSSet ℝ) 0 := intCochainMap (topSSetMap ⟨Neg.neg, continuous_neg⟩) 0 intChiPos + intChiPos - intCochainOne (topSSet ℝ)
  have hw : w ∈ intRelCochains (topSSet ℝ) (subspaceSubcomplex ℝ realNonzero) 0 := (intRelCochains_mem_iff _ _ _).mpr fun σ hσ => by
    change (if 0 < -(((TopCat.of ℝ).toSSetObjEquiv (op ⦋0⦌) σ) (stdSimplexVertex 0)) then (1 : ℤ) else 0) +
      (if 0 < ((TopCat.of ℝ).toSSetObjEquiv (op ⦋0⦌) σ) (stdSimplexVertex 0) then 1 else 0) - 1 = 0
    rcases lt_or_gt_of_ne (hσ ⟨stdSimplexVertex 0, rfl⟩) with hlt | hgt
    · rw [if_pos (neg_pos.mpr hlt), if_neg (not_lt.mpr hlt.le)]; ring
    · rw [if_neg (not_lt.mpr (neg_nonpos.mpr hgt.le)), if_pos hgt]; ring
  refine ⟨⟨w, hw⟩, Subtype.ext ?_⟩
  change intCoboundary (topSSet ℝ) 0 w = intCochainMap (topSSetMap ⟨Neg.neg, continuous_neg⟩) 1 (intCoboundary (topSSet ℝ) 0 intChiPos) + intCoboundary (topSSet ℝ) 0 intChiPos
  dsimp only [w]; rw [map_sub, map_add, intCoboundary_intCochainOne, sub_zero, intCochainMap_coboundary]

/-- Scaling `t ↦ c * t` (`c ≠ 0`) multiplies `intRealThomClass` by `sign(c)`. -/
theorem intRealThomClass_scale {c : ℝ} (hc : c ≠ 0) :
    intTopRelCohomologyMap (A := realNonzero) (B := realNonzero) ⟨fun t => c * t, continuous_const.mul continuous_id⟩
      (fun _ ht => mul_ne_zero hc ht) 1 intRealThomClass = (if 0 < c then (1 : ℤ) else -1) • intRealThomClass := by
  split_ifs with hpos
  · rw [one_smul]
    let H : ContinuousMap.Homotopy ⟨fun t => c * t, continuous_const.mul continuous_id⟩ (ContinuousMap.id ℝ) :=
      { toFun := fun p => ((1 - (p.1 : ℝ)) * c + (p.1 : ℝ)) * p.2
        continuous_toFun := (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).add (continuous_subtype_val.comp continuous_fst)).mul continuous_snd
        map_zero_left := fun _ => by simp
        map_one_left := fun _ => by simp }
    have heq := intTopRelCohomologyMap_eq_of_pairHomotopy (A := realNonzero) (B := realNonzero)
      (f := ⟨fun t => c * t, continuous_const.mul continuous_id⟩) (g := ContinuousMap.id ℝ)
      (hf := fun _ ht => mul_ne_zero hc ht) (hg := fun _ h => h)
      ⟨H, fun s _ ht => mul_ne_zero (ne_of_gt (by
        by_cases hs : (s : ℝ) = 0; · simpa [hs] using hpos
        · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr s.2.2) hpos.le) (lt_of_le_of_ne s.2.1 (Ne.symm hs)))) ht⟩ 1
    exact (congrArg (fun φ => φ intRealThomClass) heq).trans (Quotient.inductionOn' intRealThomClass fun _ => rfl)
  · have hneg : c < 0 := lt_of_le_of_ne (not_lt.mp hpos) hc
    rw [neg_one_smul, ← intRealThomClass_neg]
    let H : ContinuousMap.Homotopy ⟨fun t => c * t, continuous_const.mul continuous_id⟩ ⟨Neg.neg, continuous_neg⟩ :=
      { toFun := fun p => ((1 - (p.1 : ℝ)) * c - (p.1 : ℝ)) * p.2
        continuous_toFun := (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul continuous_const).sub (continuous_subtype_val.comp continuous_fst)).mul continuous_snd
        map_zero_left := fun _ => by simp
        map_one_left := fun _ => by simp }
    exact congrArg (fun φ => φ intRealThomClass) (intTopRelCohomologyMap_eq_of_pairHomotopy (A := realNonzero) (B := realNonzero)
      (f := ⟨fun t => c * t, continuous_const.mul continuous_id⟩) (g := ⟨Neg.neg, continuous_neg⟩)
      (hf := fun _ ht => mul_ne_zero hc ht) (hg := fun _ h => neg_ne_zero.mpr h)
      ⟨H, fun s _ ht => mul_ne_zero (ne_of_lt (by
        by_cases hs : (s : ℝ) = 0; · simpa [hs] using hneg
        · linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr s.2.2) hneg.le, lt_of_le_of_ne s.2.1 (Ne.symm hs)])) ht⟩ 1)

private lemma intProdReal_half_subsingleton (Y : Type) [TopologicalSpace Y] (A : Set Y) (I : Set ℝ) (c : ℝ) (hc : c ∈ I)
    (hconv : ∀ (s : unitInterval) (t : ℝ), t ∈ I → (1 - (s : ℝ)) * t + (s : ℝ) * c ∈ I) (k : ℕ) :
    Subsingleton (IntTopRelCohomology (Y × ℝ) ((A ×ˢ Set.univ) ∪ (Set.univ ×ˢ I)) k) := by
  let P : Set (Y × ℝ) := (A ×ˢ Set.univ) ∪ (Set.univ ×ˢ I)
  let g : C(Y × ℝ, Y × ℝ) := ⟨fun p => (p.1, c), continuous_fst.prodMk continuous_const⟩
  let H : ContinuousMap.Homotopy (ContinuousMap.id (Y × ℝ)) g :=
    { toFun := fun ⟨s, p⟩ => (p.1, (1 - (s : ℝ)) * p.2 + (s : ℝ) * c)
      continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul (continuous_snd.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).mul continuous_const))
      map_zero_left := fun _ => by simp
      map_one_left := fun _ => by simp [g] }
  have hid := intTopRelCohomologyMap_eq_of_pairHomotopy (f := ContinuousMap.id (Y × ℝ)) (g := g) (A := P) (B := P)
    (hf := fun _ h => h) (hg := fun _ _ => Or.inr ⟨trivial, hc⟩)
    ⟨H, fun s p hp => hp.elim (fun hA => Or.inl ⟨hA.1, trivial⟩) (fun ht => Or.inr ⟨trivial, hconv s p.2 ht.2⟩)⟩ k
  have hzero : ∀ z : IntTopRelCohomology (Y × ℝ) P k, z = 0 := fun z => by
    rw [← show intTopRelCohomologyMap (ContinuousMap.id (Y × ℝ)) (fun _ h => h) k z = z from Quotient.inductionOn' z fun _ => rfl, hid]
    exact Quotient.inductionOn' z fun α => (congrArg (intRelCohomologyMk _ _ k) (Subtype.ext (funext fun _ =>
      (intRelCochains_mem_iff _ _ α.1).mp α.2.1 _ (by rintro _ ⟨_, rfl⟩; exact Or.inr ⟨trivial, hc⟩)))).trans (map_zero _)
  exact ⟨fun x y => by rw [hzero x, hzero y]⟩

lemma intProdRealThom_zero_subsingleton (Y : Type) [TopologicalSpace Y] (A : Set Y) :
    Subsingleton (IntTopRelCohomology (Y × ℝ) ((A ×ˢ Set.univ) ∪ (Set.univ ×ˢ realNonzero)) 0) := by
  let P := (A ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Ioi (0 : ℝ)); let Q := (A ×ˢ Set.univ) ∪ (Set.univ ×ˢ realNonzero)
  have hP0 : Subsingleton (IntTopRelCohomology (Y × ℝ) P 0) := intProdReal_half_subsingleton Y A (Set.Ioi 0) 1 (by norm_num) (fun s t ht => by
    change 0 < (1 - (s : ℝ)) * t + (s : ℝ) * 1; by_cases hs : (s : ℝ) = 0; · simpa [hs] using ht
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr s.2.2) ht.le) (mul_pos (lt_of_le_of_ne s.2.1 (Ne.symm hs)) zero_lt_one)) 0
  have h0 : ∀ z : IntTopRelCohomology (Y × ℝ) Q 0, z = 0 := fun z => Quotient.inductionOn' z fun α => by
    have hmem : α.1 ∈ intRelCochains (topSSet (Y × ℝ)) (subspaceSubcomplex (Y × ℝ) P) 0 := (intRelCochains_mem_iff _ _ _).mpr fun σ hσ =>
      (intRelCochains_mem_iff _ _ α.1).mp α.2.1 σ (hσ.trans (Set.union_subset_union_right _ (Set.prod_mono_right fun _ (ht : 0 < _) => ne_of_gt ht)))
    have hP : intRelCohomologyMk (topSSet (Y × ℝ)) (subspaceSubcomplex (Y × ℝ) P) 0 ⟨α.1, hmem, α.2.2⟩ = 0 := hP0.elim _ _
    have hα0 : α.1 = 0 := congrArg Subtype.val (show (⟨α.1, hmem, α.2.2⟩ : intRelCocycles (topSSet (Y × ℝ)) (subspaceSubcomplex (Y × ℝ) P) 0) = 0 from (Submodule.Quotient.mk_eq_zero _).mp hP)
    change intRelCohomologyMk (topSSet (Y × ℝ)) (subspaceSubcomplex (Y × ℝ) Q) 0 α = 0
    exact (congrArg (intRelCohomologyMk (topSSet (Y × ℝ)) (subspaceSubcomplex (Y × ℝ) Q) 0) (Subtype.ext hα0)).trans (map_zero _)
  exact ⟨fun x y => by rw [h0 x, h0 y]⟩

private def intProdRealThomMap (Y : Type) [TopologicalSpace Y] (A : Set Y) (hA : IsOpen A) (m : ℕ) :
    IntTopRelCohomology Y A m →ₗ[ℤ]
      IntTopRelCohomology (Y × ℝ) ((A ×ˢ Set.univ) ∪ (Set.univ ×ˢ realNonzero)) (m + 1) where
  toFun x := intOpenRelCup (hA.prod isOpen_univ) (isOpen_univ.prod isOpen_realNonzero)
    (intTopRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) m x)
    (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) 1 intRealThomClass)
  map_add' _ _ := by simp [map_add]
  map_smul' r x := by
    change intOpenRelCup _ _ (intTopRelCohomologyMap _ _ m (r • x)) _ = r • _
    rw [map_zsmul, map_zsmul]; rfl

/-- Integral rank-1 product Thom isomorphism `H^m(Y, A; ℤ) ≃ₗ[ℤ] H^{m+1}(Y × ℝ, (A × ℝ) ∪ (Y × (ℝ \ {0})); ℤ)`. -/
def intProdRealThomIso (Y : Type) [TopologicalSpace Y] (A : Set Y) (hA : IsOpen A) (m : ℕ) :
    IntTopRelCohomology Y A m ≃ₗ[ℤ]
      IntTopRelCohomology (Y × ℝ) ((A ×ˢ Set.univ) ∪ (Set.univ ×ˢ realNonzero)) (m + 1) :=
  LinearEquiv.ofBijective (intProdRealThomMap Y A hA m) (by
    let S := topSSet (Y × ℝ); let pr₁ : C(Y × ℝ, Y) := ⟨Prod.fst, continuous_fst⟩; let pr₂ : C(Y × ℝ, ℝ) := ⟨Prod.snd, continuous_snd⟩
    let SA := subspaceSubcomplex (Y × ℝ) (A ×ˢ Set.univ); let Snz := subspaceSubcomplex (Y × ℝ) (Set.univ ×ˢ realNonzero)
    let Sp := subspaceSubcomplex (Y × ℝ) (Set.univ ×ˢ Set.Ioi (0 : ℝ)); let Sm := subspaceSubcomplex (Y × ℝ) (Set.univ ×ˢ Set.Iio (0 : ℝ))
    have hSnz_eq : ∀ {k : ℕ} (σ : S _⦋k⦌), σ ∈ Snz.obj (op ⦋k⦌) ↔ σ ∈ Sp.obj (op ⦋k⦌) ∨ σ ∈ Sm.obj (op ⦋k⦌) := fun {k} σ => by
      constructor
      · intro hσ
        let g : C(stdSimplex ℝ (Fin (k + 1)), ℝ) := pr₂.comp ((TopCat.of (Y × ℝ)).toSSetObjEquiv (op ⦋k⦌) σ)
        have hg : ∀ t, g t ≠ 0 := fun t => (hσ ⟨t, rfl⟩).2
        by_cases h0 : 0 < g (stdSimplexVertex 0)
        · exact Or.inl (by rintro _ ⟨t, rfl⟩; exact ⟨trivial, (stdSimplex_sign_const' g hg _ _).mp h0⟩)
        · exact Or.inr (by rintro _ ⟨t, rfl⟩; exact ⟨trivial, lt_of_le_of_ne (not_lt.mp (mt (stdSimplex_sign_const' g hg _ _).mpr h0)) (hg t)⟩)
      · rintro (h | h) _ ⟨t, rfl⟩
        · exact ⟨trivial, ne_of_gt (show 0 < _ from (h ⟨t, rfl⟩).2)⟩
        · exact ⟨trivial, ne_of_lt (show _ < 0 from (h ⟨t, rfl⟩).2)⟩
    have hSubP : ∀ k, Subsingleton (IntRelCohomology S (SA ⊔ Sp) k) := fun k =>
      (intOpenUnionRelEquiv (hA.prod isOpen_univ) (isOpen_univ.prod isOpen_Ioi) k).toEquiv.subsingleton_congr.mp
        (intProdReal_half_subsingleton Y A (Set.Ioi 0) 1 (by norm_num) (fun s t ht => by
          change 0 < (1 - (s : ℝ)) * t + (s : ℝ) * 1; by_cases hs : (s : ℝ) = 0; · simpa [hs] using ht
          · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr s.2.2) ht.le) (mul_pos (lt_of_le_of_ne s.2.1 (Ne.symm hs)) zero_lt_one)) k)
    have hSubM : ∀ k, Subsingleton (IntRelCohomology S (SA ⊔ Sm) k) := fun k =>
      (intOpenUnionRelEquiv (hA.prod isOpen_univ) (isOpen_univ.prod isOpen_Iio) k).toEquiv.subsingleton_congr.mp
        (intProdReal_half_subsingleton Y A (Set.Iio 0) (-1) (by norm_num) (fun s t ht => by
          change (1 - (s : ℝ)) * t + (s : ℝ) * (-1) < 0; by_cases hs : (s : ℝ) = 0; · simpa [hs] using ht
          · linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr s.2.2) ht.le, lt_of_le_of_ne s.2.1 (Ne.symm hs)]) k)
    let χ : IntCochain S 0 := intCochainMap (topSSetMap pr₂) 0 intChiPos
    have hcup_χ_p : ∀ (z : IntCochain S m) (σ : S _⦋m⦌), σ ∈ Sp.obj (op ⦋m⦌) → intCochainCup S z χ σ = z σ := fun z σ hσ => by
      have hχp : χ (S.map (backFace m 0).op σ) = 1 := if_pos (Set.mem_Ioi.mp ((Sp.map (backFace m 0).op hσ) ⟨stdSimplexVertex 0, rfl⟩).2)
      rw [intCochainCup_val, hχp, mul_one, frontFace_zero_right, op_id]
      change z (S.map (𝟙 (op ⦋m⦌)) σ) = z σ; rw [S.map_id]; rfl
    have hcup_χ_m : ∀ (z : IntCochain S m) (σ : S _⦋m⦌), σ ∈ Sm.obj (op ⦋m⦌) → intCochainCup S z χ σ = 0 := fun z σ hσ => by
      have hχm : χ (S.map (backFace m 0).op σ) = 0 := if_neg (not_lt.mpr (le_of_lt (Set.mem_Iio.mp ((Sm.map (backFace m 0).op hσ) ⟨stdSimplexVertex 0, rfl⟩).2)))
      rw [intCochainCup_val, hχm, mul_zero]
    let i₀ : C(Y, Y × ℝ) := ⟨fun y => (y, 0), continuous_id.prodMk continuous_const⟩
    have hpr₁_surj : Function.Surjective (intTopRelCohomologyMap pr₁ (A := A ×ˢ Set.univ) (B := A) (fun _ h => h.1) m) := fun z => by
      refine ⟨intTopRelCohomologyMap i₀ (A := A) (B := A ×ˢ Set.univ) (fun _ h => ⟨h, trivial⟩) m z, ?_⟩
      let H : ContinuousMap.Homotopy (ContinuousMap.id (Y × ℝ)) (i₀.comp pr₁) :=
        { toFun := fun ⟨s, p⟩ => (p.1, (1 - (s : ℝ)) * p.2)
          continuous_toFun := (continuous_fst.comp continuous_snd).prodMk ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul (continuous_snd.comp continuous_snd))
          map_zero_left := fun _ => by simp
          map_one_left := fun _ => by simp [i₀, pr₁] }
      have hcomp := intTopRelCohomologyMap_eq_of_pairHomotopy (f := ContinuousMap.id (Y × ℝ)) (g := i₀.comp pr₁) (A := A ×ˢ Set.univ) (B := A ×ˢ Set.univ)
        (hf := fun _ h => h) (hg := fun _ h => ⟨h.1, trivial⟩) ⟨H, fun _ _ h => ⟨h.1, trivial⟩⟩ m
      have h1 := intTopRelCohomologyMap_comp_eq (A := A ×ˢ Set.univ) (B := A) (C := A ×ˢ Set.univ)
        (f := pr₁) (g := i₀) (h := i₀.comp pr₁)
        (hf := fun _ h => h.1) (hg := fun _ h => ⟨h, trivial⟩) (hh := fun _ h => ⟨h.1, trivial⟩) (fun _ => rfl) m z
      rw [h1, ← hcomp]; exact Quotient.inductionOn' z fun _ => rfl
    have hχ_rel : intCoboundary S 0 χ ∈ intRelCochains S Snz 1 := by
      rw [← intCochainMap_coboundary (topSSetMap pr₂) 0 intChiPos, intRelCochains_mem_iff]
      intro _ hσ; exact (intRelCochains_mem_iff _ _ _).mp intCoboundary_chiPos_mem_rel _ (by rintro _ ⟨_, rfl⟩; exact (hσ ⟨_, rfl⟩).2)
    have hpr₂_u : intTopRelCohomologyMap pr₂ (A := Set.univ ×ˢ realNonzero) (B := realNonzero) (fun _ h => h.2) 1 intRealThomClass =
        intRelCohomologyMk S Snz 1 ⟨intCoboundary S 0 χ, hχ_rel, intCoboundary_intCoboundary S 0 χ⟩ :=
      congrArg (intRelCohomologyMk S Snz 1) (Subtype.ext (intCochainMap_coboundary (topSSetMap pr₂) 0 intChiPos))
    refine ⟨?_, ?_⟩
    · refine (injective_iff_map_eq_zero (intProdRealThomMap Y A hA m)).mpr fun x hx => Quotient.inductionOn' x (fun α hα => ?_) hx
      let ã := intCochainMap (topSSetMap pr₁) m α.1
      have hã_d : intCoboundary S m ã = 0 := by rw [← intCochainMap_coboundary, show intCoboundary (topSSet Y) m α.1 = 0 from α.2.2, map_zero]
      have hã_A : ã ∈ intRelCochains S SA m := (intRelCochains_mem_iff _ _ _).mpr fun _ hσ => (intRelCochains_mem_iff _ _ α.1).mp α.2.1 _ (by rintro _ ⟨_, rfl⟩; exact (hσ ⟨_, rfl⟩).1)
      have h0 : intCupRelSup S SA Snz (intRelCohomologyMk S SA m ⟨ã, hã_A, hã_d⟩) (intRelCohomologyMk S Snz 1 ⟨intCoboundary S 0 χ, hχ_rel, intCoboundary_intCoboundary S 0 χ⟩) = 0 := by
        rw [← hpr₂_u]; change intCupRelSup S SA Snz (intTopRelCohomologyMap pr₁ (fun _ h => h.1) m (intRelCohomologyMk _ _ m α)) _ = 0
        rw [← intOpenUnionRelEquiv_openRelCup (hA.prod isOpen_univ) (isOpen_univ.prod isOpen_realNonzero)]
        change intOpenUnionRelEquiv _ _ (m + 1) (intProdRealThomMap Y A hA m (intRelCohomologyMk _ _ m α)) = 0
        change intProdRealThomMap Y A hA m (intRelCohomologyMk _ _ m α) = 0 at hα; rw [hα, map_zero]
      rw [intCupRelSup_mk] at h0; rcases (Submodule.Quotient.mk_eq_zero _).mp h0 with ⟨w, hw⟩
      have hw' : intCoboundary S (m + 0) w.1 = intCochainCup S ã (intCoboundary S 0 χ) := congrArg Subtype.val hw
      let vm : IntCochain S m := intCochainCup S ã χ - (-1 : ℤ) ^ m • w.1
      let vp : IntCochain S m := intCochainCup S ã (intCochainOne S - χ) + (-1 : ℤ) ^ m • w.1
      have hvm_d : intCoboundary S m vm = 0 := by
        change intCoboundary S (m + 0) (intCochainCup S ã χ - (-1 : ℤ) ^ m • w.1) = 0
        rw [map_sub, map_smul, intCoboundary_intCochainCup S (p := m) (q := 0) ã χ, hã_d, map_zero, LinearMap.zero_apply, map_zero, zero_add, hw', sub_self]
      have hvp_d : intCoboundary S m vp = 0 := by
        change intCoboundary S (m + 0) (intCochainCup S ã (intCochainOne S - χ) + (-1 : ℤ) ^ m • w.1) = 0
        rw [map_add, map_smul, intCoboundary_intCochainCup S (p := m) (q := 0) ã (intCochainOne S - χ), hã_d, map_zero, LinearMap.zero_apply, map_zero, zero_add,
          map_sub, intCoboundary_intCochainOne, zero_sub, map_neg, smul_neg, hw', neg_add_cancel]
      have hvm_rel : vm ∈ intRelCochains S (SA ⊔ Sm) m := (intRelCochains_mem_iff _ _ _).mpr fun σ hσ => by
        rcases hσ with hσA | hσm <;> change intCochainCup S ã χ σ - (-1 : ℤ) ^ m * w.1 σ = 0
        · rw [intCochainCup_val, (intRelCochains_mem_iff _ _ ã).mp hã_A _ (SA.map (frontFace m 0).op hσA), zero_mul, (intRelCochains_mem_iff _ _ w.1).mp w.2 σ (Or.inl hσA)]; ring
        · rw [hcup_χ_m ã σ hσm, (intRelCochains_mem_iff _ _ w.1).mp w.2 σ (Or.inr ((hSnz_eq σ).mpr (Or.inr hσm)))]; ring
      have hvp_rel : vp ∈ intRelCochains S (SA ⊔ Sp) m := (intRelCochains_mem_iff _ _ _).mpr fun σ hσ => by
        rcases hσ with hσA | hσp <;> change (intCochainCup S ã (intCochainOne S - χ)) σ + (-1 : ℤ) ^ m * w.1 σ = 0
        · rw [intCochainCup_val, (intRelCochains_mem_iff _ _ ã).mp hã_A _ (SA.map (frontFace m 0).op hσA), zero_mul, (intRelCochains_mem_iff _ _ w.1).mp w.2 σ (Or.inl hσA)]; ring
        · rw [map_sub, Pi.sub_apply, intCochainCup_one_right, hcup_χ_p ã σ hσp, sub_self, (intRelCochains_mem_iff _ _ w.1).mp w.2 σ (Or.inr ((hSnz_eq σ).mpr (Or.inl hσp)))]; ring
      have hsum : vm + vp = ã := funext fun σ => by
        change (intCochainCup S ã χ σ - (-1 : ℤ) ^ m * w.1 σ) + (intCochainCup S ã (intCochainOne S - χ) σ + (-1 : ℤ) ^ m * w.1 σ) = ã σ
        rw [show intCochainCup S ã (intCochainOne S - χ) = ã - intCochainCup S ã χ by rw [map_sub, intCochainCup_one_right], Pi.sub_apply]; ring
      have h0m : intRelCohomologyMk S (SA ⊔ Sm) m ⟨vm, hvm_rel, hvm_d⟩ = 0 := (hSubM m).elim _ _
      have h0p : intRelCohomologyMk S (SA ⊔ Sp) m ⟨vp, hvp_rel, hvp_d⟩ = 0 := (hSubP m).elim _ _
      have hi₀_ã : intCochainMap (topSSetMap i₀) m ã = α.1 := funext fun _ => congrArg α.1 (((TopCat.of Y).toSSetObjEquiv _).injective (by ext _; rfl))
      cases m with
      | zero =>
        have hvm0 : vm = 0 := congrArg Subtype.val (show (⟨vm, hvm_rel, hvm_d⟩ : intRelCocycles S (SA ⊔ Sm) 0) = 0 from (Submodule.Quotient.mk_eq_zero _).mp h0m)
        have hvp0 : vp = 0 := congrArg Subtype.val (show (⟨vp, hvp_rel, hvp_d⟩ : intRelCocycles S (SA ⊔ Sp) 0) = 0 from (Submodule.Quotient.mk_eq_zero _).mp h0p)
        change intRelCohomologyMk _ _ 0 α = 0
        exact (congrArg (intRelCohomologyMk _ _ 0) (Subtype.ext (by rw [← hi₀_ã, ← hsum, hvm0, hvp0, add_zero, map_zero]; rfl))).trans (map_zero _)
      | succ k =>
        rcases (Submodule.Quotient.mk_eq_zero _).mp h0m with ⟨bm, hbm⟩; rcases (Submodule.Quotient.mk_eq_zero _).mp h0p with ⟨bp, hbp⟩
        have hbm' : intCoboundary S k bm.1 = vm := congrArg Subtype.val hbm
        have hbp' : intCoboundary S k bp.1 = vp := congrArg Subtype.val hbp
        refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨intCochainMap (topSSetMap i₀) k (bm.1 + bp.1), (intRelCochains_mem_iff _ _ _).mpr fun σ hσ => by
          have hσA : (topSSetMap i₀).app (op ⦋k⦌) σ ∈ SA.obj (op ⦋k⦌) := by rintro _ ⟨_, rfl⟩; exact ⟨hσ ⟨_, rfl⟩, trivial⟩
          change bm.1 _ + bp.1 _ = 0; rw [(intRelCochains_mem_iff _ _ bm.1).mp bm.2 _ (Or.inl hσA), (intRelCochains_mem_iff _ _ bp.1).mp bp.2 _ (Or.inl hσA), add_zero]⟩, Subtype.ext ?_⟩
        change intCoboundary (topSSet Y) k (intCochainMap (topSSetMap i₀) k (bm.1 + bp.1)) = α.1
        rw [← intCochainMap_coboundary, map_add, hbm', hbp', hsum, hi₀_ã]
    · intro y
      rcases Quotient.exists_rep (intOpenUnionRelEquiv (hA.prod isOpen_univ) (isOpen_univ.prod isOpen_realNonzero) (m + 1) y) with ⟨u, hu⟩
      have hu_p : u.1 ∈ intRelCochains S (SA ⊔ Sp) (m + 1) := (intRelCochains_mem_iff _ _ _).mpr fun σ hσ => (intRelCochains_mem_iff _ _ u.1).mp u.2.1 σ (hσ.elim Or.inl (fun h => Or.inr ((hSnz_eq σ).mpr (Or.inl h))))
      have hu_m : u.1 ∈ intRelCochains S (SA ⊔ Sm) (m + 1) := (intRelCochains_mem_iff _ _ _).mpr fun σ hσ => (intRelCochains_mem_iff _ _ u.1).mp u.2.1 σ (hσ.elim Or.inl (fun h => Or.inr ((hSnz_eq σ).mpr (Or.inr h))))
      rcases (Submodule.Quotient.mk_eq_zero _).mp ((hSubP (m + 1)).elim (intRelCohomologyMk S (SA ⊔ Sp) (m + 1) ⟨u.1, hu_p, u.2.2⟩) 0) with ⟨vp, hvp⟩
      rcases (Submodule.Quotient.mk_eq_zero _).mp ((hSubM (m + 1)).elim (intRelCohomologyMk S (SA ⊔ Sm) (m + 1) ⟨u.1, hu_m, u.2.2⟩) 0) with ⟨vm, hvm⟩
      let z : IntCochain S m := vp.1 - vm.1
      have hvp' : intCoboundary S m vp.1 = u.1 := congrArg Subtype.val hvp
      have hvm' : intCoboundary S m vm.1 = u.1 := congrArg Subtype.val hvm
      have hz_d : intCoboundary S m z = 0 := by rw [map_sub, hvp', hvm', sub_self]
      have hz_A : z ∈ intRelCochains S SA m := (intRelCochains_mem_iff _ _ _).mpr fun σ hσ => by
        change vp.1 σ - vm.1 σ = 0; rw [(intRelCochains_mem_iff _ _ vp.1).mp vp.2 σ (Or.inl hσ), (intRelCochains_mem_iff _ _ vm.1).mp vm.2 σ (Or.inl hσ), sub_self]
      rcases hpr₁_surj (intRelCohomologyMk S SA m ⟨z, hz_A, hz_d⟩) with ⟨x, hx⟩
      refine ⟨(-1 : ℤ) ^ (m + 1) • x, (intOpenUnionRelEquiv (hA.prod isOpen_univ) (isOpen_univ.prod isOpen_realNonzero) (m + 1)).injective ?_⟩
      rw [map_zsmul, map_zsmul]
      change (-1 : ℤ) ^ (m + 1) • intOpenUnionRelEquiv (hA.prod isOpen_univ) (isOpen_univ.prod isOpen_realNonzero) (m + 1)
        (intOpenRelCup (hA.prod isOpen_univ) (isOpen_univ.prod isOpen_realNonzero) _ _) = _
      rw [intOpenUnionRelEquiv_openRelCup, hx, ← hu, hpr₂_u, intCupRelSup_mk, ← map_zsmul]
      refine (Submodule.Quotient.eq (intRelCoboundaries S (SA ⊔ Snz) (m + 1))).mpr ⟨⟨-(vm.1 + intCochainCup S z χ), Submodule.neg_mem _ <| (intRelCochains_mem_iff _ _ _).mpr fun σ hσ => by
        rcases hσ with hσA | hσnz
        · change vm.1 σ + intCochainCup S z χ σ = 0; rw [(intRelCochains_mem_iff _ _ vm.1).mp vm.2 σ (Or.inl hσA), zero_add, intCochainCup_val, (intRelCochains_mem_iff _ _ z).mp hz_A _ (SA.map (frontFace m 0).op hσA), zero_mul]
        · rcases (hSnz_eq σ).mp hσnz with hσp | hσm
          · change vm.1 σ + intCochainCup S z χ σ = 0; rw [hcup_χ_p z σ hσp]; change vm.1 σ + (vp.1 σ - vm.1 σ) = 0; rw [(intRelCochains_mem_iff _ _ vp.1).mp vp.2 σ (Or.inr hσp)]; ring
          · change vm.1 σ + intCochainCup S z χ σ = 0; rw [(intRelCochains_mem_iff _ _ vm.1).mp vm.2 σ (Or.inr hσm), hcup_χ_m z σ hσm, add_zero]⟩, Subtype.ext ?_⟩
      change intCoboundary S (m + 0) (-(vm.1 + intCochainCup S z χ)) = (-1 : ℤ) ^ (m + 1) • intCochainCup S z (intCoboundary S 0 χ) - u.1
      rw [map_neg, map_add, show intCoboundary S (m + 0) vm.1 = u.1 from congrArg Subtype.val hvm, intCoboundary_intCochainCup S (p := m) (q := 0) z χ, hz_d, map_zero, LinearMap.zero_apply, map_zero, zero_add]
      funext σ; change -(u.1 σ + (-1 : ℤ) ^ m * _) = (-1 : ℤ) ^ (m + 1) * _ - u.1 σ; rw [pow_succ]; ring)

@[simp] lemma intProdRealThomIso_apply (Y : Type) [TopologicalSpace Y] (A : Set Y) (hA : IsOpen A) (m : ℕ) (x : IntTopRelCohomology Y A m) :
    intProdRealThomIso Y A hA m x =
      intOpenRelCup (hA.prod isOpen_univ) (isOpen_univ.prod isOpen_realNonzero)
        (intTopRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) m x)
        (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) 1 intRealThomClass) := by
  simp [intProdRealThomIso, intProdRealThomMap]

/-! ### 2. Rank-`r` Euclidean Thom Class, `H^k(ℝ^r, ℝ^r \ {0}; ℤ)`, and Trivial Bundles -/

def finSuccHomeo (r : ℕ) : (Fin (r + 1) → ℝ) ≃ₜ (Fin r → ℝ) × ℝ where
  toFun v := (Fin.init v, v (Fin.last r)); invFun p := Fin.snoc (α := fun _ => ℝ) p.1 p.2
  left_inv v := Fin.snoc_init_self v; right_inv p := by ext <;> simp
  continuous_toFun := (continuous_pi fun _ => continuous_apply _).prodMk (continuous_apply _)
  continuous_invFun := continuous_pi fun i => Fin.lastCases (motive := fun i => Continuous (fun p : (Fin r → ℝ) × ℝ => Fin.snoc (α := fun _ => ℝ) p.1 p.2 i))
    (by simpa [Fin.snoc_last] using (continuous_snd : Continuous (Prod.snd : (Fin r → ℝ) × ℝ → ℝ)))
    (fun j => by rw [show (fun p : (Fin r → ℝ) × ℝ => Fin.snoc (α := fun _ => ℝ) p.1 p.2 j.castSucc) = fun p => p.1 j by ext p; simp]; exact (continuous_apply j).comp continuous_fst) i

lemma finSuccHomeo_nz (r : ℕ) (v : Fin (r + 1) → ℝ) :
    v ∈ finNonzero (r + 1) ↔ finSuccHomeo r v ∈ (finNonzero r ×ˢ Set.univ) ∪ (Set.univ ×ˢ realNonzero) := by
  simp only [finNonzero, realNonzero, finSuccHomeo, Set.mem_ofPred_eq, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and, ne_eq, funext_iff, not_forall]
  exact ⟨fun ⟨i, hi⟩ => Fin.lastCases (fun h => Or.inr h) (fun j hj => Or.inl ⟨j, hj⟩) i hi, fun h => h.elim (fun ⟨j, hj⟩ => ⟨j.castSucc, hj⟩) (fun h => ⟨Fin.last r, h⟩)⟩

private def prodFinSuccHomeo (U : Type) [TopologicalSpace U] (r : ℕ) : U × (Fin (r + 1) → ℝ) ≃ₜ (U × (Fin r → ℝ)) × ℝ :=
  (Homeomorph.prodCongr (Homeomorph.refl U) (finSuccHomeo r)).trans (Homeomorph.prodAssoc U (Fin r → ℝ) ℝ).symm

private lemma prodFinSuccHomeo_nz (U : Type) [TopologicalSpace U] (r : ℕ) (p : U × (Fin (r + 1) → ℝ)) :
    p ∈ Set.univ ×ˢ finNonzero (r + 1) ↔
      prodFinSuccHomeo U r p ∈ ((Set.univ ×ˢ finNonzero r) ×ˢ Set.univ) ∪ (Set.univ ×ˢ realNonzero) := by
  have h := finSuccHomeo_nz r p.2; simp only [prodFinSuccHomeo, Set.mem_union, Set.mem_prod, Set.mem_univ, and_true, true_and] at h ⊢; exact h

/-- Canonical integral rank-`r` Euclidean Thom class `u_r ∈ H^r(ℝ^r, ℝ^r \ {0}; ℤ)`. -/
def intStdThomClass : (r : ℕ) → IntTopRelCohomology (Fin r → ℝ) (finNonzero r) r := fun r =>
  match r with
  | 0 => intRelCohomologyMk (topSSet (Fin 0 → ℝ)) (subspaceSubcomplex (Fin 0 → ℝ) (finNonzero 0)) 0
      ⟨intCochainOne _, (intRelCochains_mem_iff _ _ _).mpr fun _ hσ => False.elim (hσ ⟨stdSimplexVertex 0, rfl⟩ (Subsingleton.elim _ _)),
        intCoboundary_intCochainOne _⟩
  | r + 1 => intTopRelCohomologyMap ⟨finSuccHomeo r, (finSuccHomeo r).continuous⟩ (fun v hv => (finSuccHomeo_nz r v).mp hv) (r + 1)
      (intProdRealThomIso (Fin r → ℝ) (finNonzero r) (isOpen_finNonzero r) r (intStdThomClass r))

/-- Mod-2 reduction sends `intStdThomClass r` to `finRealThomClass r`. -/
lemma reduceMod2Rel_intStdThomClass (r : ℕ) :
    reduceMod2Rel (topSSet (Fin r → ℝ)) (subspaceSubcomplex (Fin r → ℝ) (finNonzero r)) r (intStdThomClass r) = finRealThomClass r := by
  have hnat : ∀ {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) (k : ℕ) (z : IntTopRelCohomology Y B k),
      reduceMod2Rel (topSSet X) (subspaceSubcomplex X A) k (intTopRelCohomologyMap f hf k z) = topRelCohomologyMap f hf k (reduceMod2Rel (topSSet Y) (subspaceSubcomplex Y B) k z) :=
    fun _ _ _ z => Quotient.inductionOn' z fun _ => rfl
  have hopen : ∀ {X : Type} [TopologicalSpace X] {P Q : Set X} (hP : IsOpen P) (hQ : IsOpen Q) {p q : ℕ} (a : IntTopRelCohomology X P p) (b : IntTopRelCohomology X Q q),
      reduceMod2Rel (topSSet X) (subspaceSubcomplex X (P ∪ Q)) (p + q) (intOpenRelCup hP hQ a b) = openRelCup hP hQ (reduceMod2Rel _ _ p a) (reduceMod2Rel _ _ q b) := fun {X} _ {P Q} hP hQ {p q} a b => by
    apply (openUnionRelEquiv hP hQ (p + q)).injective; rw [openUnionRelEquiv_openRelCup]
    have hcomm : ∀ z : IntTopRelCohomology X (P ∪ Q) (p + q), openUnionRelEquiv hP hQ (p + q) (reduceMod2Rel (topSSet X) (subspaceSubcomplex X (P ∪ Q)) (p + q) z) =
        reduceMod2Rel (topSSet X) (subspaceSubcomplex X P ⊔ subspaceSubcomplex X Q) (p + q) (intOpenUnionRelEquiv hP hQ (p + q) z) := fun z => Quotient.inductionOn' z fun _ => rfl
    rw [hcomm, intOpenUnionRelEquiv_openRelCup]
    refine Quotient.inductionOn₂' a b fun α β => ?_
    change reduceMod2Rel _ _ (p + q) (intCupRelSup _ _ _ (intRelCohomologyMk _ _ p α) (intRelCohomologyMk _ _ q β)) = cupRelSup _ _ _ (relCohomologyMk _ _ p _) (relCohomologyMk _ _ q _)
    rw [intCupRelSup_mk, cupRelSup_mk]; exact congrArg (relCohomologyMk _ _ (p + q)) (Subtype.ext (funext fun _ => Int.cast_mul _ _))
  induction r with
  | zero => exact congrArg (relCohomologyMk _ _ 0) (Subtype.ext (funext fun _ => Int.cast_one))
  | succ r ih =>
    refine (hnat ⟨finSuccHomeo r, (finSuccHomeo r).continuous⟩ (fun v hv => (finSuccHomeo_nz r v).mp hv) (r + 1) _).trans ?_
    rw [intProdRealThomIso_apply, hopen]; change topRelCohomologyMap _ _ (r + 1) (openRelCup _ _ _ _) = topRelCohomologyMap _ _ (r + 1) (prodRealThomIso _ _ _ r (finRealThomClass r))
    rw [prodRealThomIso_apply]
    exact congrArg (topRelCohomologyMap _ _ (r + 1)) (congrArg₂ (fun a b => openRelCup _ _ a b)
      ((hnat ⟨Prod.fst, continuous_fst⟩ (A := finNonzero r ×ˢ Set.univ) (B := finNonzero r) (fun _ h => h.1) r _).trans (congrArg _ ih))
      ((hnat ⟨Prod.snd, continuous_snd⟩ (A := Set.univ ×ˢ realNonzero) (B := realNonzero) (fun _ h => h.2) 1 _).trans (congrArg _ reduceMod2Rel_intRealThomClass)))

/-- Vanishing of `H^k(U × ℝ^r, U × (ℝ^r \ {0}); ℤ)` for all `k < r`. -/
theorem intTrivialBundle_relCohomology_lt_subsingleton (U : Type) [TopologicalSpace U] (r : ℕ) :
    ∀ k < r, Subsingleton (IntTopRelCohomology (U × (Fin r → ℝ)) (Set.univ ×ˢ finNonzero r) k) := by
  induction r with
  | zero => intro k hk; exact False.elim (Nat.not_lt_zero k hk)
  | succ r ih =>
    intro k hk; cases k with
    | zero => exact (intTopPairHomeomorphEquiv (prodFinSuccHomeo U r) (prodFinSuccHomeo_nz U r) 0).toEquiv.subsingleton_congr.mp (intProdRealThom_zero_subsingleton (U × (Fin r → ℝ)) (Set.univ ×ˢ finNonzero r))
    | succ k =>
      exact (intTopPairHomeomorphEquiv (prodFinSuccHomeo U r) (prodFinSuccHomeo_nz U r) (k + 1)).toEquiv.subsingleton_congr.mp
        ((intProdRealThomIso (U × (Fin r → ℝ)) (Set.univ ×ˢ finNonzero r) (isOpen_univ.prod (isOpen_finNonzero r)) k).toEquiv.subsingleton_congr.mp (ih k (Nat.lt_of_succ_lt_succ hk)))

private def intTrivialBundleThomMap (U : Type) [TopologicalSpace U] (r m : ℕ) :
    IntTopCohomology U m →ₗ[ℤ] IntTopRelCohomology (U × (Fin r → ℝ)) (Set.univ ×ˢ finNonzero r) (m + r) where
  toFun x := intCupRelRight (topSSet (U × (Fin r → ℝ))) (subspaceSubcomplex (U × (Fin r → ℝ)) (Set.univ ×ˢ finNonzero r))
    (intTopCohomologyMap ⟨Prod.fst, continuous_fst⟩ m x) (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => (Set.mem_prod.mp h).2) r (intStdThomClass r))
  map_add' _ _ := by simp [map_add]
  map_smul' c x := by change intCupRelRight _ _ (intTopCohomologyMap _ m (c • x)) _ = c • _; rw [map_zsmul, map_zsmul]; rfl

/-- **Integral Trivial-Bundle Thom Isomorphism:** `H^m(U; ℤ) ≃ₗ[ℤ] H^{m+r}(U × ℝ^r, U × (ℝ^r \ {0}); ℤ)`. -/
def intTrivialBundleThomIso (U : Type) [TopologicalSpace U] (r m : ℕ) :
    IntTopCohomology U m ≃ₗ[ℤ] IntTopRelCohomology (U × (Fin r → ℝ)) (Set.univ ×ˢ finNonzero r) (m + r) :=
  LinearEquiv.ofBijective (intTrivialBundleThomMap U r m) (by
    revert m; induction r with
    | zero =>
      intro m
      let e0 : U × (Fin 0 → ℝ) ≃ₜ U :=
        { toFun := Prod.fst, invFun := fun u => (u, 0), left_inv := fun ⟨_, v⟩ => Prod.ext rfl (Subsingleton.elim _ _),
          right_inv := fun _ => rfl, continuous_toFun := continuous_fst, continuous_invFun := continuous_id.prodMk continuous_const }
      have he0 : ∀ p : U × (Fin 0 → ℝ), p ∈ Set.univ ×ˢ finNonzero 0 ↔ e0 p ∈ (∅ : Set U) := fun ⟨_, v⟩ => by simp [finNonzero, Subsingleton.elim v 0]
      have hΦ0 : ∀ x, intTopRelCohomologyEmptyEquiv U m ((intTopPairHomeomorphEquiv e0 he0 m).symm (intTrivialBundleThomMap U 0 m x)) = x := fun x =>
        Quotient.inductionOn' x fun α => by
          change intTopRelCohomologyEmptyEquiv U m (intTopRelCohomologyMap ⟨e0.symm, e0.symm.continuous⟩ (fun _ hy => False.elim hy) m
            (intCupRelRight _ _ (intCohomologyMk _ m _) (intRelCohomologyMk _ _ 0 _))) = intCohomologyMk _ m α
          rw [intCupRelRight_mk]
          have h1 : ∀ (γ : intRelCocycles (topSSet (U × (Fin 0 → ℝ))) (subspaceSubcomplex (U × (Fin 0 → ℝ)) (Set.univ ×ˢ finNonzero 0)) m),
              γ.1 = intCochainCup (topSSet (U × (Fin 0 → ℝ))) (intCochainMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) m α.1) (intCochainOne _) →
              intTopRelCohomologyMap ⟨e0.symm, e0.symm.continuous⟩ (A := (∅ : Set U)) (B := Set.univ ×ˢ finNonzero 0) (fun _ hy => False.elim hy) m (intRelCohomologyMk _ _ m γ) =
              intRelCohomologyMk (topSSet U) (subspaceSubcomplex U ∅) m ⟨α.1, (intRelCochains_mem_iff (topSSet U) (subspaceSubcomplex U ∅) α.1).mpr fun _ hσ => False.elim (hσ ⟨stdSimplexVertex 0, rfl⟩), α.2⟩ := fun γ hγ =>
            congrArg (intRelCohomologyMk (topSSet U) (subspaceSubcomplex U ∅) m) (Subtype.ext (by
              change intCochainMap (topSSetMap ⟨e0.symm, e0.symm.continuous⟩) m γ.1 = α.1
              rw [hγ, intCochainCup_one_right]; funext _; exact congrArg α.1 (((TopCat.of U).toSSetObjEquiv _).injective (by ext _; rfl))))
          exact (congrArg (intTopRelCohomologyEmptyEquiv U m) (h1 _ rfl)).trans (by simp only [intTopRelCohomologyEmptyEquiv, LinearEquiv.trans_apply, intRelCohomologySubCast_mk]; rfl)
      have hΦ0' : (intTrivialBundleThomMap U 0 m : _ → _) = intTopPairHomeomorphEquiv e0 he0 m ∘ (intTopRelCohomologyEmptyEquiv U m).symm :=
        funext fun x => (intTopPairHomeomorphEquiv e0 he0 m).symm.injective
          ((intTopRelCohomologyEmptyEquiv U m).injective (by simp [hΦ0 x]))
      rw [hΦ0']; exact (intTopPairHomeomorphEquiv e0 he0 m).bijective.comp (intTopRelCohomologyEmptyEquiv U m).symm.bijective
    | succ r ih =>
      intro m; let e := prodFinSuccHomeo U r; let he := prodFinSuccHomeo_nz U r
      have hfac : (intTrivialBundleThomMap U (r + 1) m : _ → _) =
          intTopPairHomeomorphEquiv e he (m + (r + 1)) ∘
            intProdRealThomIso (U × (Fin r → ℝ)) (Set.univ ×ˢ finNonzero r) (isOpen_univ.prod (isOpen_finNonzero r)) (m + r) ∘
            intTrivialBundleThomMap U r m := by
        funext x; simp only [Function.comp_apply, intTrivialBundleThomMap, LinearMap.coe_mk, AddHom.coe_mk,
          intProdRealThomIso_apply, intTopPairHomeomorphEquiv, LinearEquiv.coe_mk]
        let hP := ((isOpen_univ : IsOpen (Set.univ : Set U)).prod (isOpen_finNonzero r)).prod (isOpen_univ : IsOpen (Set.univ : Set ℝ))
        let hQ := (isOpen_univ : IsOpen (Set.univ : Set (U × (Fin r → ℝ)))).prod isOpen_realNonzero
        have hcup : intOpenRelCup hP hQ (intTopRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => (Set.mem_prod.mp h).1) (m + r)
              (intCupRelRight _ _ (intTopCohomologyMap ⟨Prod.fst, continuous_fst⟩ m x) (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => (Set.mem_prod.mp h).2) r (intStdThomClass r))))
              (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => (Set.mem_prod.mp h).2) 1 intRealThomClass) =
            intCupRelRight _ _ (intTopCohomologyMap ⟨fun p => p.1.1, continuous_fst.comp continuous_fst⟩ m x)
              (intOpenRelCup hP hQ (intTopRelCohomologyMap ⟨fun p => p.1.2, continuous_snd.comp continuous_fst⟩ (fun _ h => (Set.mem_prod.mp (Set.mem_prod.mp h).1).2) r (intStdThomClass r))
                (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => (Set.mem_prod.mp h).2) 1 intRealThomClass)) := by
          have hmap_cup : intTopRelCohomologyMap (⟨Prod.fst, continuous_fst⟩ : C((U × (Fin r → ℝ)) × ℝ, U × (Fin r → ℝ))) (A := (Set.univ ×ˢ finNonzero r) ×ˢ Set.univ) (B := Set.univ ×ˢ finNonzero r) (fun _ h => (Set.mem_prod.mp h).1) (m + r)
              (intCupRelRight _ _ (intTopCohomologyMap ⟨Prod.fst, continuous_fst⟩ m x) (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => (Set.mem_prod.mp h).2) r (intStdThomClass r))) =
              intCupRelRight _ _ (intTopCohomologyMap (⟨Prod.fst, continuous_fst⟩ : C((U × (Fin r → ℝ)) × ℝ, U × (Fin r → ℝ))) m (intTopCohomologyMap ⟨Prod.fst, continuous_fst⟩ m x))
                (intTopRelCohomologyMap (⟨Prod.fst, continuous_fst⟩ : C((U × (Fin r → ℝ)) × ℝ, U × (Fin r → ℝ))) (fun _ h => (Set.mem_prod.mp h).1) r (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => (Set.mem_prod.mp h).2) r (intStdThomClass r))) :=
            intTopRelCohomologyMap_intCupRelRight _ _ _ _
          rw [hmap_cup]
          have h1 := intOpenRelCup_cupRelRight_both (hP := hP) (hQ := hQ)
            (intTopCohomologyMap ⟨Prod.fst, continuous_fst⟩ m (intTopCohomologyMap ⟨Prod.fst, continuous_fst⟩ m x)) (intCohomologyOne _)
            (intTopRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => (Set.mem_prod.mp h).1) r (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => (Set.mem_prod.mp h).2) r (intStdThomClass r)))
            (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => (Set.mem_prod.mp h).2) 1 intRealThomClass)
          rw [mul_zero, pow_zero, one_smul, intCupRelRight_one,
            show intCup (topSSet ((U × (Fin r → ℝ)) × ℝ)) (intTopCohomologyMap ⟨Prod.fst, continuous_fst⟩ m (intTopCohomologyMap ⟨Prod.fst, continuous_fst⟩ m x)) (intCohomologyOne _) =
              intTopCohomologyMap ⟨fun p => p.1.1, continuous_fst.comp continuous_fst⟩ m x by
                rw [intTopCohomologyMap_comp_eq (h := ⟨fun p => p.1.1, continuous_fst.comp continuous_fst⟩) (fun _ => rfl), intCup_one_right]] at h1
          have hrc : intTopRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (A := (Set.univ ×ˢ finNonzero r) ×ˢ Set.univ) (B := Set.univ ×ˢ finNonzero r) (fun _ h => (Set.mem_prod.mp h).1) r
              (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => (Set.mem_prod.mp h).2) r (intStdThomClass r)) =
              intTopRelCohomologyMap (⟨fun p => p.1.2, continuous_snd.comp continuous_fst⟩ : C((U × (Fin r → ℝ)) × ℝ, Fin r → ℝ)) (A := (Set.univ ×ˢ finNonzero r) ×ˢ Set.univ) (B := finNonzero r)
                (fun _ h => (Set.mem_prod.mp (Set.mem_prod.mp h).1).2) r (intStdThomClass r) := intTopRelCohomologyMap_comp_eq (fun _ => rfl) r _
          have hcast0 : ∀ {q₁ q₂ : ℕ} (hq : q₁ = q₂) (z : IntTopRelCohomology ((U × (Fin r → ℝ)) × ℝ) (Set.univ ×ˢ realNonzero) q₁) (w : IntTopRelCohomology ((U × (Fin r → ℝ)) × ℝ) ((Set.univ ×ˢ finNonzero r) ×ˢ Set.univ) (m + r)),
              intOpenRelCup hP hQ w (intRelCohomologyCast _ _ hq z) = intRelCohomologyCast _ _ (congrArg ((m + r) + ·) hq) (intOpenRelCup hP hQ w z) := by rintro _ _ rfl _ _; rfl
          rw [hrc] at h1 ⊢; rw [hcast0 (Nat.zero_add 1).symm] at h1
          have h2 := congrArg (intRelCohomologyCast _ _ (by omega : (m + r) + (0 + 1) = (m + r) + 1)) h1
          rw [intRelCohomologyCast_symm_cancel, intRelCohomologyCast_symm_cancel] at h2; exact h2
        rw [hcup]; refine (congrArg₂ (fun a b => intCupRelRight _ _ a b) ?_ ?_).trans
          (intTopRelCohomologyMap_intCupRelRight ⟨e, e.continuous⟩ (fun p hp => (he p).mp hp) _ _).symm
        · exact (intTopCohomologyMap_comp_eq (f := ⟨e, e.continuous⟩) (g := ⟨fun p => p.1.1, continuous_fst.comp continuous_fst⟩) (h := ⟨Prod.fst, continuous_fst⟩) (fun _ => rfl) m x).symm
        · let q : C((U × (Fin r → ℝ)) × ℝ, (Fin r → ℝ) × ℝ) := ⟨fun p => (p.1.2, p.2), (continuous_snd.comp continuous_fst).prodMk continuous_snd⟩
          have hq := intOpenRelCup_natural hP hQ ((isOpen_finNonzero r).prod isOpen_univ) (isOpen_univ.prod isOpen_realNonzero) q
            (fun _ h => ⟨(Set.mem_prod.mp (Set.mem_prod.mp h).1).2, trivial⟩) (fun _ h => ⟨trivial, (Set.mem_prod.mp h).2⟩)
            (intTopRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => (Set.mem_prod.mp h).1) r (intStdThomClass r))
            (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => (Set.mem_prod.mp h).2) 1 intRealThomClass)
          have hq1 := intTopRelCohomologyMap_comp_eq (A := (Set.univ ×ˢ finNonzero r) ×ˢ Set.univ) (B := finNonzero r ×ˢ Set.univ) (C := finNonzero r)
            (f := q) (g := (⟨Prod.fst, continuous_fst⟩ : C((Fin r → ℝ) × ℝ, Fin r → ℝ)))
            (h := (⟨fun p => p.1.2, continuous_snd.comp continuous_fst⟩ : C((U × (Fin r → ℝ)) × ℝ, Fin r → ℝ)))
            (hf := fun _ h => ⟨(Set.mem_prod.mp (Set.mem_prod.mp h).1).2, trivial⟩) (hg := fun _ h => (Set.mem_prod.mp h).1) (hh := fun _ h => (Set.mem_prod.mp (Set.mem_prod.mp h).1).2) (fun _ => rfl) r (intStdThomClass r)
          have hq2 := intTopRelCohomologyMap_comp_eq (A := Set.univ ×ˢ realNonzero) (B := Set.univ ×ˢ realNonzero) (C := realNonzero)
            (f := q) (g := (⟨Prod.snd, continuous_snd⟩ : C((Fin r → ℝ) × ℝ, ℝ)))
            (h := (⟨Prod.snd, continuous_snd⟩ : C((U × (Fin r → ℝ)) × ℝ, ℝ)))
            (hf := fun _ h => ⟨trivial, (Set.mem_prod.mp h).2⟩) (hg := fun _ h => (Set.mem_prod.mp h).2) (hh := fun _ h => (Set.mem_prod.mp h).2) (fun _ => rfl) 1 intRealThomClass
          rw [hq1, hq2] at hq; rw [← hq]; simp only [intStdThomClass, intProdRealThomIso_apply]
          let tmap : C(U × (Fin (r + 1) → ℝ), (Fin r → ℝ) × ℝ) := ⟨fun p => (Fin.init p.2, p.2 (Fin.last r)), (continuous_pi fun _ => (continuous_apply _).comp continuous_snd).prodMk ((continuous_apply _).comp continuous_snd)⟩
          have ht : Set.MapsTo tmap (Set.univ ×ˢ finNonzero (r + 1)) ((finNonzero r ×ˢ Set.univ) ∪ (Set.univ ×ˢ realNonzero)) := fun p hp => (finSuccHomeo_nz r p.2).mp (Set.mem_prod.mp hp).2
          exact ((intTopRelCohomologyMap_comp_eq (h := tmap) (hh := ht) (fun _ => rfl) (r + 1) _).trans (intTopRelCohomologyMap_comp_eq (h := tmap) (hh := ht) (fun _ => rfl) (r + 1) _).symm).symm
      rw [hfac]; exact (intTopPairHomeomorphEquiv e he (m + (r + 1))).bijective.comp
        ((intProdRealThomIso (U × (Fin r → ℝ)) (Set.univ ×ˢ finNonzero r) (isOpen_univ.prod (isOpen_finNonzero r)) (m + r)).bijective.comp (ih m)))

@[simp] lemma intTrivialBundleThomIso_apply (U : Type) [TopologicalSpace U] (r m : ℕ) (x : IntTopCohomology U m) :
    intTrivialBundleThomIso U r m x =
      intCupRelRight (topSSet (U × (Fin r → ℝ))) (subspaceSubcomplex (U × (Fin r → ℝ)) (Set.univ ×ˢ finNonzero r))
        (intTopCohomologyMap ⟨Prod.fst, continuous_fst⟩ m x)
        (intTopRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => (Set.mem_prod.mp h).2) r (intStdThomClass r)) := rfl

/-- `H^0(PUnit; ℤ) ≃ₗ[ℤ] ℤ` sending `1 ↦ 1`. -/
def intPUnitCohomologyZeroEquiv : IntTopCohomology PUnit.{1} 0 ≃ₗ[ℤ] ℤ := by
  let pt0 : (topSSet PUnit.{1}) _⦋0⦌ := ((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋0⦌)).symm ⟨fun _ => PUnit.unit, continuous_const⟩
  let ev : IntTopCohomology PUnit.{1} 0 →ₗ[ℤ] ℤ :=
    Submodule.liftQ _ ({ toFun := fun α => α.1 pt0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
      intCocycles (topSSet PUnit.{1}) 0 →ₗ[ℤ] ℤ) (by rintro _ rfl; rfl)
  exact LinearEquiv.ofBijective ev
    ⟨(injective_iff_map_eq_zero ev).mpr fun x hx => Quotient.inductionOn' x (fun α hα =>
        congrArg (intCohomologyMk _ 0) (Subtype.ext (funext fun σ => by
          rw [show σ = pt0 from ((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋0⦌)).injective (by ext t)]; exact hα))) hx,
     fun c => ⟨c • intCohomologyOne (topSSet PUnit.{1}), by change c * (1 : ℤ) = c; rw [mul_one]⟩⟩

/-- `H^k(PUnit; ℤ) = 0` for every `k > 0`. -/
lemma intPUnitCohomology_pos_subsingleton (k : ℕ) (hk : 0 < k) : Subsingleton (IntTopCohomology PUnit.{1} k) := by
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
    refine ⟨fun x y => Quotient.inductionOn₂' x y fun α β => ?_⟩
    change intCohomologyMk _ (k' + 1) α = intCohomologyMk _ (k' + 1) β
    rw [← sub_eq_zero, ← map_sub]; let γ := α - β
    refine (Submodule.Quotient.mk_eq_zero _).mpr ?_
    by_cases he : Even (k' + 1)
    · refine ⟨fun _ => γ.1 (((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋k' + 1⦌)).symm ⟨fun _ => PUnit.unit, continuous_const⟩), Subtype.ext (funext fun σ => ?_)⟩
      change (∑ i : Fin (k' + 2), (-1 : ℤ) ^ i.1 * γ.1 _) = γ.1 σ
      rw [← Finset.sum_mul, hsum (k' + 1), if_pos he, one_mul, huniq σ]
    · refine ⟨0, Subtype.ext (funext fun σ => ?_)⟩
      rw [map_zero]; symm
      let τ : (topSSet PUnit.{1}) _⦋k' + 2⦌ := ((TopCat.of PUnit.{1}).toSSetObjEquiv (op ⦋k' + 2⦌)).symm ⟨fun _ => PUnit.unit, continuous_const⟩
      have hd := congrFun γ.2 τ
      change (∑ i : Fin (k' + 3), (-1 : ℤ) ^ i.1 * γ.1 ((topSSet PUnit.{1}).δ i τ)) = 0 at hd
      rw [show (∑ i : Fin (k' + 3), (-1 : ℤ) ^ i.1 * γ.1 ((topSSet PUnit.{1}).δ i τ)) = (∑ i : Fin (k' + 3), (-1 : ℤ) ^ i.1) * γ.1 σ by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by rw [huniq ((topSSet PUnit.{1}).δ i τ) σ],
        hsum (k' + 2), if_pos (show Even (k' + 2) from Odd.add_one (Nat.not_even_iff_odd.mp he)), one_mul] at hd; exact hd

private def punitProdFinHomeo (r : ℕ) : (Fin r → ℝ) ≃ₜ PUnit.{1} × (Fin r → ℝ) where
  toFun v := (PUnit.unit, v); invFun := Prod.snd; left_inv _ := rfl; right_inv _ := rfl
  continuous_toFun := continuous_const.prodMk continuous_id; continuous_invFun := continuous_snd

private lemma punitProdFinHomeo_nz (r : ℕ) (v : Fin r → ℝ) :
    v ∈ finNonzero r ↔ punitProdFinHomeo r v ∈ Set.univ ×ˢ finNonzero r := by simp [punitProdFinHomeo]

/-- `H^r(ℝ^r, ℝ^r \ {0}; ℤ) ≃ₗ[ℤ] ℤ` sending `intStdThomClass r ↦ 1`. -/
def intStdThomEquivInt (r : ℕ) : IntTopRelCohomology (Fin r → ℝ) (finNonzero r) r ≃ₗ[ℤ] ℤ :=
  (intTopPairHomeomorphEquiv (punitProdFinHomeo r) (punitProdFinHomeo_nz r) r).symm.trans
    ((intRelCohomologyCast _ _ (Nat.zero_add r).symm).trans ((intTrivialBundleThomIso PUnit.{1} r 0).symm.trans intPUnitCohomologyZeroEquiv))

lemma intStdThomEquivInt_apply_std (r : ℕ) : intStdThomEquivInt r (intStdThomClass r) = 1 := by
  have h1 : intTopPairHomeomorphEquiv (punitProdFinHomeo r) (punitProdFinHomeo_nz r) r
      (intRelCohomologyCast (topSSet (PUnit.{1} × (Fin r → ℝ))) _ (Nat.zero_add r)
        (intTrivialBundleThomIso PUnit.{1} r 0 (intCohomologyOne (topSSet PUnit.{1})))) = intStdThomClass r := by
    rw [intTrivialBundleThomIso_apply, show intTopCohomologyMap ⟨Prod.fst, continuous_fst⟩ 0 (intCohomologyOne (topSSet PUnit.{1})) = intCohomologyOne (topSSet (PUnit.{1} × (Fin r → ℝ))) from rfl, intCupRelRight_one, intRelCohomologyCast_symm_cancel]
    exact (intTopRelCohomologyMap_comp_eq (f := ⟨punitProdFinHomeo r, (punitProdFinHomeo r).continuous⟩) (g := ⟨Prod.snd, continuous_snd⟩) (h := ContinuousMap.id _)
      (hf := fun v hv => (punitProdFinHomeo_nz r v).mp hv) (hg := fun _ h => (Set.mem_prod.mp h).2) (hh := fun _ h => h) (fun _ => rfl) r (intStdThomClass r)).trans
      (Quotient.inductionOn' (intStdThomClass r) fun α => congrArg (intRelCohomologyMk _ _ r) (Subtype.ext (funext fun _ => congrArg α.1 (((TopCat.of (Fin r → ℝ)).toSSetObjEquiv _).injective (by ext _; rfl)))))
  rw [← h1]; simp only [intStdThomEquivInt, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply]
  rw [intRelCohomologyCast_symm_cancel, LinearEquiv.symm_apply_apply]; rfl

/-- `H^k(ℝ^r, ℝ^r \ {0}; ℤ) = 0` for all `k ≠ r`. -/
theorem intStdThom_ne_subsingleton (r k : ℕ) (hkr : k ≠ r) : Subsingleton (IntTopRelCohomology (Fin r → ℝ) (finNonzero r) k) := by
  rcases Nat.lt_or_gt_of_ne hkr with hlt | hgt
  · exact (intTopPairHomeomorphEquiv (punitProdFinHomeo r) (punitProdFinHomeo_nz r) k).toEquiv.subsingleton_congr.mp (intTrivialBundle_relCohomology_lt_subsingleton PUnit.{1} r k hlt)
  · exact (intTopPairHomeomorphEquiv (punitProdFinHomeo r) (punitProdFinHomeo_nz r) k).toEquiv.subsingleton_congr.mp
      ((intRelCohomologyCast _ _ (Nat.sub_add_cancel hgt.le)).toEquiv.subsingleton_congr.mp
        ((intTrivialBundleThomIso PUnit.{1} r (k - r)).toEquiv.subsingleton_congr.mp (intPUnitCohomology_pos_subsingleton (k - r) (Nat.sub_pos_of_lt hgt))))

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

