/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.OpenPairCohomology

/-!
# Rank-1 Real-Line Thom Isomorphism and Open-Pair Cup Algebra

This module proves:
1. **Open-pair cup algebra:** `cupRelRight_one`, `cupRelRight_cup_assoc`,
   `openRelCup_cupRelRight_both`, and associativity `openRelCup_assoc`.
2. **Rank-1 real Thom class:** `realThomClass ∈ H^1(ℝ, ℝ \ {0}; 𝔽₂)` constructed as the
   coboundary of the positive half-line indicator 0-cochain `chiPos`.
3. **Rank-1 product Thom isomorphism:** `prodRealThomIso Y A hA m :
   H^m(Y, A; 𝔽₂) ≃ₗ H^{m+1}(Y × ℝ, (A × ℝ) ∪ (Y × (ℝ \ {0})); 𝔽₂)` and degree-0 vanishing
   `prodRealThom_zero_subsingleton` for any topological space `Y` and open `A ⊆ Y`.
-/

noncomputable section

namespace SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

open CategoryTheory Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open scoped BigOperators

/-! ### 1. Algebraic Compatibilities for `cupRelRight` and `openRelCup` -/

private lemma cochainCast_rfl' (S : SSet.{0}) {m : ℕ} (h : m = m) (α : Mod2Cochain S m) :
    cochainCast S h α = α := by funext σ; simp [cochainCast]

private lemma cochainCast_symm_cancel (S : SSet.{0}) {m n : ℕ} (h : m = n) (α : Mod2Cochain S m) :
    cochainCast S h.symm (cochainCast S h α) = α := by subst h; simp

private lemma relCohomologyCast_mk (S : SSet.{0}) (A : S.Subcomplex) {m n : ℕ} (h : m = n)
    (z : relCocycles S A m) :
    relCohomologyCast S A h (relCohomologyMk S A m z) =
      relCohomologyMk S A n ⟨cochainCast S h z.1,
        by subst h; rw [cochainCast_rfl']; exact z.2.1,
        by subst h; rw [cochainCast_rfl']; exact z.2.2⟩ := by
  subst h; exact congrArg (relCohomologyMk S A m) (Subtype.ext (cochainCast_rfl' S rfl z.1).symm)

private lemma cupRelSup_assoc_symm' (S : SSet.{0}) (A B C : S.Subcomplex) {p q r : ℕ}
    (x : RelCohomology S A p) (y : RelCohomology S B q) (z : RelCohomology S C r) :
    cupRelSup S A (B ⊔ C) x (cupRelSup S B C y z) =
      relCohomologyCast S (A ⊔ (B ⊔ C)) (Nat.add_assoc p q r)
        (relCohomologySubCast (sup_assoc A B C) ((p + q) + r)
          (cupRelSup S (A ⊔ B) C (cupRelSup S A B x y) z)) := by
  have hsc : ∀ {k l : ℕ} (hk : k = l) (w : RelCohomology S (A ⊔ (B ⊔ C)) k),
      relCohomologyCast S _ hk.symm (relCohomologyCast S _ hk w) = w := by rintro _ _ rfl _; rfl
  have := congrArg (relCohomologyCast S (A ⊔ (B ⊔ C)) (Nat.add_assoc p q r)) (cupRelSup_assoc S A B C x y z)
  simpa only [hsc] using this.symm

lemma cupRelRight_one (S : SSet.{0}) (A : S.Subcomplex) {r : ℕ} (u : RelCohomology S A r) :
    cupRelRight S A (cohomologyOne S) u = relCohomologyCast S A (Nat.zero_add r).symm u := by
  refine Quotient.inductionOn' u fun β => ?_
  change cupRelRight S A (cohomologyMk S 0 ⟨cochainOne S, coboundary_cochainOne S⟩) (relCohomologyMk S A r β) =
    relCohomologyCast S A (Nat.zero_add r).symm (relCohomologyMk S A r β)
  rw [cupRelRight_mk, relCohomologyCast_mk]
  refine congrArg (relCohomologyMk S A (0 + r)) (Subtype.ext ?_)
  calc cochainCup S (cochainOne S) β.1
      = cochainCast S (Nat.zero_add r).symm (cochainCast S (Nat.zero_add r) (cochainCup S (cochainOne S) β.1)) :=
          (cochainCast_symm_cancel S (Nat.zero_add r) _).symm
    _ = cochainCast S (Nat.zero_add r).symm β.1 := by rw [cochainCup_one_left]

lemma cupRelRight_cup_assoc (S : SSet.{0}) (A : S.Subcomplex) {p q r : ℕ}
    (a : Cohomology S p) (b : Cohomology S q) (u : RelCohomology S A r) :
    cupRelRight S A (cup S a b) u =
      relCohomologyCast S A (Nat.add_assoc p q r).symm (cupRelRight S A a (cupRelRight S A b u)) := by
  refine Quotient.inductionOn' a fun α => Quotient.inductionOn' b fun β => Quotient.inductionOn' u fun γ => ?_
  change cupRelRight S A (cup S (cohomologyMk S p α) (cohomologyMk S q β)) (relCohomologyMk S A r γ) =
    relCohomologyCast S A (Nat.add_assoc p q r).symm
      (cupRelRight S A (cohomologyMk S p α) (cupRelRight S A (cohomologyMk S q β) (relCohomologyMk S A r γ)))
  rw [cup_mk, cupRelRight_mk, cupRelRight_mk, cupRelRight_mk, relCohomologyCast_mk]
  refine congrArg (relCohomologyMk S A (p + q + r)) (Subtype.ext ?_)
  calc cochainCup S (cochainCup S α.1 β.1) γ.1
      = cochainCast S (Nat.add_assoc p q r).symm
          (cochainCast S (Nat.add_assoc p q r) (cochainCup S (cochainCup S α.1 β.1) γ.1)) :=
          (cochainCast_symm_cancel S (Nat.add_assoc p q r) _).symm
    _ = cochainCast S (Nat.add_assoc p q r).symm (cochainCup S α.1 (cochainCup S β.1 γ.1)) := by rw [cochainCup_assoc]

private lemma cupRelRight_eq_cupRelSup_bot (S : SSet.{0}) (A : S.Subcomplex) {p q : ℕ}
    (a : Cohomology S p) (u : RelCohomology S A q) :
    cupRelRight S A a u =
      relCohomologySubCast (bot_sup_eq A) (p + q)
        (cupRelSup S ⊥ A ((relCohomologyBotEquiv S p).symm a) u) := by
  refine Quotient.inductionOn' a fun α => Quotient.inductionOn' u fun β => ?_
  change cupRelRight S A (cohomologyMk S p α) (relCohomologyMk S A q β) =
    relCohomologySubCast (bot_sup_eq A) (p + q)
      (cupRelSup S ⊥ A ((relCohomologyBotEquiv S p).symm (cohomologyMk S p α)) (relCohomologyMk S A q β))
  rw [cupRelRight_mk, show (relCohomologyBotEquiv S p).symm (cohomologyMk S p α) =
      relCohomologyMk S ⊥ p ⟨α.1, (relCochains_mem_iff _ _ _).mpr fun _ h => False.elim h, α.2⟩ from rfl,
    cupRelSup_mk, relCohomologySubCast_mk]

private lemma cupRelSup_comm' (S : SSet.{0}) (A B : S.Subcomplex) {p q : ℕ}
    (x : RelCohomology S A p) (y : RelCohomology S B q) :
    cupRelSup S A B x y =
      relCohomologySubCast (sup_comm B A) (p + q)
        (relCohomologyCast S (B ⊔ A) (Nat.add_comm q p) (cupRelSup S B A y x)) := by
  have hsc : ∀ {C : S.Subcomplex} {k l : ℕ} (hk : k = l) (w : RelCohomology S C k),
      relCohomologyCast S C hk.symm (relCohomologyCast S C hk w) = w := by rintro _ _ _ rfl _; rfl
  have hss : ∀ {C₁ C₂ : S.Subcomplex} (h : C₁ = C₂) (k : ℕ) (w : RelCohomology S C₁ k),
      relCohomologySubCast h.symm k (relCohomologySubCast h k w) = w := by rintro _ _ rfl _ _; rfl
  have := congrArg (relCohomologyCast S (A ⊔ B) (Nat.add_comm q p)) (cupRelSup_comm S A B x y)
  have h1 : ∀ {C₁ C₂ : S.Subcomplex} (h : C₁ = C₂) {k l : ℕ} (hk : k = l) (w : RelCohomology S C₁ k),
      relCohomologyCast S C₂ hk (relCohomologySubCast h k w) =
        relCohomologySubCast h l (relCohomologyCast S C₁ hk w) := by rintro _ _ rfl _ _ rfl _; rfl
  rw [hsc, h1] at this; exact this

/-- Compatibility of `openRelCup` with `cupRelRight` on both factors. -/
theorem openRelCup_cupRelRight_both {X : Type} [TopologicalSpace X] {P Q : Set X}
    (hP : IsOpen P) (hQ : IsOpen Q) {m₁ m₂ r₁ r₂ : ℕ}
    (a : topCohomology X m₁) (b : topCohomology X m₂)
    (u : topRelCohomology X P r₁) (v : topRelCohomology X Q r₂) :
    openRelCup hP hQ (cupRelRight (topSSet X) (subspaceSubcomplex X P) a u)
        (cupRelRight (topSSet X) (subspaceSubcomplex X Q) b v) =
      relCohomologyCast (topSSet X) (subspaceSubcomplex X (P ∪ Q))
        (by omega : (m₁ + m₂) + (r₁ + r₂) = (m₁ + r₁) + (m₂ + r₂))
        (cupRelRight (topSSet X) (subspaceSubcomplex X (P ∪ Q))
          (cup (topSSet X) a b) (openRelCup hP hQ u v)) := by
  let S := topSSet X; let SP := subspaceSubcomplex X P; let SQ := subspaceSubcomplex X Q
  apply (openUnionRelEquiv hP hQ ((m₁ + r₁) + (m₂ + r₂))).injective
  have hcast : ∀ {k l : ℕ} (hk : k = l) (z : topRelCohomology X (P ∪ Q) k),
      openUnionRelEquiv hP hQ l (relCohomologyCast S (subspaceSubcomplex X (P ∪ Q)) hk z) =
        relCohomologyCast S (SP ⊔ SQ) hk (openUnionRelEquiv hP hQ k z) := by rintro _ _ rfl _; rfl
  have hcr : ∀ {p q : ℕ} (c : topCohomology X p) (z : topRelCohomology X (P ∪ Q) q),
      openUnionRelEquiv hP hQ (p + q) (cupRelRight S (subspaceSubcomplex X (P ∪ Q)) c z) =
        cupRelRight S (SP ⊔ SQ) c (openUnionRelEquiv hP hQ q z) := fun c z =>
    Quotient.inductionOn' c fun _ => Quotient.inductionOn' z fun _ => rfl
  rw [openUnionRelEquiv_openRelCup, hcast, hcr, openUnionRelEquiv_openRelCup]
  let a' := (relCohomologyBotEquiv S m₁).symm a; let b' := (relCohomologyBotEquiv S m₂).symm b
  have h1 : ∀ {A₁ A₂ B : S.Subcomplex} (h : A₁ = A₂) {p q : ℕ} (x : RelCohomology S A₁ p) (y : RelCohomology S B q),
      cupRelSup S A₂ B (relCohomologySubCast h p x) y = relCohomologySubCast (congrArg (· ⊔ B) h) (p + q) (cupRelSup S A₁ B x y) := by rintro _ _ _ rfl _ _ _ _; rfl
  have h2 : ∀ {A B₁ B₂ : S.Subcomplex} (h : B₁ = B₂) {p q : ℕ} (x : RelCohomology S A p) (y : RelCohomology S B₁ q),
      cupRelSup S A B₂ x (relCohomologySubCast h q y) = relCohomologySubCast (congrArg (A ⊔ ·) h) (p + q) (cupRelSup S A B₁ x y) := by rintro _ _ _ rfl _ _ _ _; rfl
  have h3 : ∀ {A B : S.Subcomplex} {p p' q : ℕ} (hp : p = p') (x : RelCohomology S A p) (y : RelCohomology S B q),
      cupRelSup S A B (relCohomologyCast S A hp x) y = relCohomologyCast S (A ⊔ B) (congrArg (· + q) hp) (cupRelSup S A B x y) := by rintro _ _ _ _ _ rfl _ _; rfl
  have h4 : ∀ {A B : S.Subcomplex} {p q q' : ℕ} (hq : q = q') (x : RelCohomology S A p) (y : RelCohomology S B q),
      cupRelSup S A B x (relCohomologyCast S B hq y) = relCohomologyCast S (A ⊔ B) (congrArg (p + ·) hq) (cupRelSup S A B x y) := by rintro _ _ _ _ _ rfl _ _; rfl
  have hsub_cast : ∀ {A B : S.Subcomplex} (hAB : A = B) {k l : ℕ} (hkl : k = l) (z : RelCohomology S A k),
      relCohomologySubCast hAB l (relCohomologyCast S A hkl z) = relCohomologyCast S B hkl (relCohomologySubCast hAB k z) := by rintro _ _ rfl _ _ rfl _; rfl
  have hsub_trans : ∀ {A B C : S.Subcomplex} (h1 : A = B) (h2 : B = C) {k : ℕ} (z : RelCohomology S A k),
      relCohomologySubCast h2 k (relCohomologySubCast h1 k z) = relCohomologySubCast (h1.trans h2) k z := by rintro _ _ _ rfl rfl _ _; rfl
  have hcast_trans : ∀ {A : S.Subcomplex} {k l m : ℕ} (h1 : k = l) (h2 : l = m) (z : RelCohomology S A k),
      relCohomologyCast S A h2 (relCohomologyCast S A h1 z) = relCohomologyCast S A (h1.trans h2) z := by rintro _ _ _ _ rfl rfl _; rfl
  have hab : (relCohomologyBotEquiv S (m₁ + m₂)).symm (cup S a b) =
      relCohomologySubCast (bot_sup_eq ⊥) (m₁ + m₂)
        (cupRelSup S ⊥ ⊥ ((relCohomologyBotEquiv S m₁).symm a) ((relCohomologyBotEquiv S m₂).symm b)) := by
    refine Quotient.inductionOn' a fun α => Quotient.inductionOn' b fun β => ?_
    change (relCohomologyBotEquiv S (m₁ + m₂)).symm (cup S (cohomologyMk S m₁ α) (cohomologyMk S m₂ β)) =
      relCohomologySubCast (bot_sup_eq ⊥) (m₁ + m₂) (cupRelSup S ⊥ ⊥
        ((relCohomologyBotEquiv S m₁).symm (cohomologyMk S m₁ α))
        ((relCohomologyBotEquiv S m₂).symm (cohomologyMk S m₂ β)))
    rw [cup_mk, show (relCohomologyBotEquiv S m₁).symm (cohomologyMk S m₁ α) =
        relCohomologyMk S ⊥ m₁ ⟨α.1, (relCochains_mem_iff _ _ _).mpr fun _ h => False.elim h, α.2⟩ from rfl,
      show (relCohomologyBotEquiv S m₂).symm (cohomologyMk S m₂ β) =
        relCohomologyMk S ⊥ m₂ ⟨β.1, (relCochains_mem_iff _ _ _).mpr fun _ h => False.elim h, β.2⟩ from rfl,
      cupRelSup_mk, relCohomologySubCast_mk]; rfl
  rw [cupRelRight_eq_cupRelSup_bot S SP a u, cupRelRight_eq_cupRelSup_bot S SQ b v,
    cupRelRight_eq_cupRelSup_bot S (SP ⊔ SQ) (cup S a b), hab, h1, h2, h1, hsub_trans]
  change relCohomologySubCast _ _ (cupRelSup S (⊥ ⊔ SP) (⊥ ⊔ SQ) (cupRelSup S ⊥ SP a' u) (cupRelSup S ⊥ SQ b' v)) =
    relCohomologyCast S (SP ⊔ SQ) _ (relCohomologySubCast _ _ (relCohomologySubCast _ _
      (cupRelSup S (⊥ ⊔ ⊥) (SP ⊔ SQ) (cupRelSup S ⊥ ⊥ a' b') (cupRelSup S SP SQ u v))))
  rw [cupRelSup_assoc' S ⊥ SP (⊥ ⊔ SQ) a' u (cupRelSup S ⊥ SQ b' v),
    cupRelSup_assoc_symm' S SP ⊥ SQ u b' v, cupRelSup_comm' S SP ⊥ u b']
  simp only [h1, h2, h3, h4, hsub_cast, hsub_trans, hcast_trans]
  rw [cupRelSup_assoc' S ⊥ SP SQ b' u v]
  simp only [h2, h4, hsub_cast, hsub_trans, hcast_trans]
  rw [cupRelSup_assoc_symm' S ⊥ ⊥ (SP ⊔ SQ) a' b' (cupRelSup S SP SQ u v)]
  simp only [hsub_cast, hsub_trans, hcast_trans]

/-! ### 2. Rank-1 Real Thom Class and Product Thom Isomorphism -/

/-- The nonzero subset `ℝ \ {0} ⊆ ℝ`. -/
def realNonzero : Set ℝ := {t | t ≠ 0}

lemma isOpen_realNonzero : IsOpen realNonzero := isOpen_ne

/-- Standard vertex `i` of the topological `k`-simplex. -/
def stdSimplexVertex {k : ℕ} (i : Fin (k + 1)) : stdSimplex ℝ (Fin (k + 1)) :=
  ⟨Pi.single i (1 : ℝ), fun j => by rw [Pi.single_apply]; split_ifs <;> norm_num, by simp⟩

private lemma stdSimplex_sign_const {k : ℕ} (f : C(stdSimplex ℝ (Fin (k + 1)), ℝ))
    (hf : ∀ t, f t ≠ 0) (t₁ t₂ : stdSimplex ℝ (Fin (k + 1))) : 0 < f t₁ ↔ 0 < f t₂ := by
  have hdir : ∀ a b : stdSimplex ℝ (Fin (k + 1)), 0 < f a → 0 < f b := by
    intro a b ha; by_contra hb
    have hb' : f b < 0 := lt_of_le_of_ne (not_lt.mp hb) (hf b)
    let γ : ℝ → stdSimplex ℝ (Fin (k + 1)) := fun s =>
      let s' : ℝ := Set.projIcc (0 : ℝ) 1 zero_le_one s
      ⟨(1 - s') • a.1 + s' • b.1,
        fun i => add_nonneg (mul_nonneg (sub_nonneg.mpr (Set.projIcc (0 : ℝ) 1 zero_le_one s).2.2) (a.2.1 i))
          (mul_nonneg (Set.projIcc (0 : ℝ) 1 zero_le_one s).2.1 (b.2.1 i)),
        by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
            a.2.2, b.2.2, mul_one]; ring⟩
    have hγ : Continuous γ := Continuous.subtype_mk
      (((continuous_const.sub (continuous_subtype_val.comp continuous_projIcc)).smul continuous_const).add
        ((continuous_subtype_val.comp continuous_projIcc).smul continuous_const)) _
    have h0 : f (γ 0) = f a := congrArg f (Subtype.ext (by simp [γ, Set.projIcc_left]))
    have h1 : f (γ 1) = f b := congrArg f (Subtype.ext (by simp [γ, Set.projIcc_right]))
    have hmem : (0 : ℝ) ∈ Set.Icc (f (γ 1)) (f (γ 0)) := by rw [h0, h1]; exact ⟨hb'.le, ha.le⟩
    rcases intermediate_value_Icc' zero_le_one (f.continuous.comp hγ).continuousOn hmem with ⟨s, _, hs⟩
    exact hf (γ s) hs
  exact ⟨hdir t₁ t₂, hdir t₂ t₁⟩

/-- The 0-cochain on `ℝ` equal to `1` on `(0, ∞)` and `0` on `(-∞, 0]`. -/
def chiPos : Mod2Cochain (topSSet ℝ) 0 := fun σ =>
  if 0 < ((TopCat.of ℝ).toSSetObjEquiv (op ⦋0⦌) σ) (stdSimplexVertex 0) then 1 else 0

private lemma coboundary_chiPos_mem_relCochains :
    Mod2CapProduct.coboundary (topSSet ℝ) 0 chiPos ∈
      relCochains (topSSet ℝ) (subspaceSubcomplex ℝ realNonzero) 1 := by
  rw [relCochains_mem_iff]; intro σ hσ
  rw [coboundary_apply, Fin.sum_univ_two]
  have hne : ∀ t, ((TopCat.of ℝ).toSSetObjEquiv (op ⦋1⦌) σ) t ≠ 0 := fun t => hσ ⟨t, rfl⟩
  have heq : chiPos ((topSSet ℝ).δ 0 σ) = chiPos ((topSSet ℝ).δ 1 σ) := by
    simp only [chiPos]
    let d0 : stdSimplex ℝ (Fin 2) := (SimplexCategory.toTop.{0}.map (SimplexCategory.δ (0 : Fin 2)) (ULift.up (stdSimplexVertex 0))).down
    let d1 : stdSimplex ℝ (Fin 2) := (SimplexCategory.toTop.{0}.map (SimplexCategory.δ (1 : Fin 2)) (ULift.up (stdSimplexVertex 0))).down
    have hiff := stdSimplex_sign_const (k := 1) ((TopCat.of ℝ).toSSetObjEquiv (op ⦋1⦌) σ) hne d0 d1
    have h0 : ((TopCat.of ℝ).toSSetObjEquiv (op ⦋0⦌) ((topSSet ℝ).δ 0 σ)) (stdSimplexVertex 0) =
        ((TopCat.of ℝ).toSSetObjEquiv (op ⦋1⦌) σ) d0 := rfl
    have h1 : ((TopCat.of ℝ).toSSetObjEquiv (op ⦋0⦌) ((topSSet ℝ).δ 1 σ)) (stdSimplexVertex 0) =
        ((TopCat.of ℝ).toSSetObjEquiv (op ⦋1⦌) σ) d1 := rfl
    rw [h0, h1]; simp only [hiff]
  rw [heq]; exact zmod2_add_self _

/-- The canonical mod-2 Thom class `u₁ ∈ H^1(ℝ, ℝ \ {0}; 𝔽₂)`. -/
def realThomClass : topRelCohomology ℝ realNonzero 1 :=
  relCohomologyMk (topSSet ℝ) (subspaceSubcomplex ℝ realNonzero) 1
    ⟨Mod2CapProduct.coboundary (topSSet ℝ) 0 chiPos, coboundary_chiPos_mem_relCochains,
      Mod2CapProduct.coboundary_coboundary (topSSet ℝ) 0 chiPos⟩

private lemma prodReal_half_subsingleton (Y : Type) [TopologicalSpace Y] (A : Set Y)
    (I : Set ℝ) (c : ℝ) (hc : c ∈ I)
    (hconv : ∀ (s : unitInterval) (t : ℝ), t ∈ I → (1 - (s : ℝ)) * t + (s : ℝ) * c ∈ I) (k : ℕ) :
    Subsingleton (topRelCohomology (Y × ℝ) ((A ×ˢ Set.univ) ∪ (Set.univ ×ˢ I)) k) := by
  let P : Set (Y × ℝ) := (A ×ˢ Set.univ) ∪ (Set.univ ×ˢ I)
  let g : C(Y × ℝ, Y × ℝ) := ⟨fun p => (p.1, c), continuous_fst.prodMk continuous_const⟩
  have hg : Set.MapsTo g P P := fun _ _ => Or.inr ⟨trivial, hc⟩
  let H : ContinuousMap.Homotopy (ContinuousMap.id (Y × ℝ)) g :=
    { toFun := fun ⟨s, p⟩ => (p.1, (1 - (s : ℝ)) * p.2 + (s : ℝ) * c)
      continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
        (((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_snd.comp continuous_snd)).add ((continuous_subtype_val.comp continuous_fst).mul continuous_const))
      map_zero_left := fun p => by simp
      map_one_left := fun p => by simp [g] }
  have hH : ∀ s p, p ∈ P → H (s, p) ∈ P := fun s p hp =>
    hp.elim (fun hA => Or.inl ⟨hA.1, trivial⟩) (fun ht => Or.inr ⟨trivial, hconv s p.2 ht.2⟩)
  have hid := topRelCohomologyMap_eq_of_pairHomotopy (f := ContinuousMap.id (Y × ℝ)) (g := g)
    (hf := fun _ h => h) (hg := hg) ⟨H, hH⟩ k
  refine ⟨fun x y => ?_⟩
  have hzero : ∀ z : topRelCohomology (Y × ℝ) P k, z = 0 := fun z => by
    have h1 : topRelCohomologyMap (ContinuousMap.id (Y × ℝ)) (fun _ h => h) k z = z :=
      Quotient.inductionOn' z fun _ => rfl
    rw [← h1, hid]
    refine Quotient.inductionOn' z fun α => ?_
    have h0 : cochainMap (topSSetMap g) k α.1 = 0 := funext fun σ =>
      (relCochains_mem_iff _ _ α.1).mp α.2.1 ((topSSetMap g).app (op ⦋k⦌) σ)
        (by rintro _ ⟨t, rfl⟩; exact Or.inr ⟨trivial, hc⟩)
    exact (congrArg (relCohomologyMk _ _ k) (Subtype.ext h0)).trans (map_zero _)
  rw [hzero x, hzero y]

lemma prodRealThom_zero_subsingleton (Y : Type) [TopologicalSpace Y] (A : Set Y) :
    Subsingleton (topRelCohomology (Y × ℝ) ((A ×ˢ Set.univ) ∪ (Set.univ ×ˢ realNonzero)) 0) := by
  let P := (A ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Ioi (0 : ℝ))
  let Q := (A ×ˢ Set.univ) ∪ (Set.univ ×ˢ realNonzero)
  have hsub : P ⊆ Q := Set.union_subset_union_right _ (Set.prod_mono_right fun _ (ht : 0 < _) => ne_of_gt ht)
  have hP0 : Subsingleton (topRelCohomology (Y × ℝ) P 0) :=
    prodReal_half_subsingleton Y A (Set.Ioi 0) 1 (Set.mem_Ioi.mpr zero_lt_one) (fun s t ht => by
      change 0 < (1 - (s : ℝ)) * t + (s : ℝ) * 1
      by_cases hs : (s : ℝ) = 0
      · simpa [hs] using ht
      · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr s.2.2) (le_of_lt ht))
          (mul_pos (lt_of_le_of_ne s.2.1 (Ne.symm hs)) zero_lt_one)) 0
  refine ⟨fun x y => ?_⟩
  have h0 : ∀ z : topRelCohomology (Y × ℝ) Q 0, z = 0 := fun z => Quotient.inductionOn' z fun α => by
    have hmem : α.1 ∈ relCochains (topSSet (Y × ℝ)) (subspaceSubcomplex (Y × ℝ) P) 0 :=
      (relCochains_mem_iff _ _ _).mpr fun σ hσ => (relCochains_mem_iff _ _ α.1).mp α.2.1 σ (hσ.trans hsub)
    have hP : relCohomologyMk (topSSet (Y × ℝ)) (subspaceSubcomplex (Y × ℝ) P) 0 ⟨α.1, hmem, α.2.2⟩ = 0 :=
      hP0.elim _ _
    have hα : α.1 = 0 := congrArg Subtype.val ((Submodule.Quotient.mk_eq_zero _).mp hP)
    exact congrArg (relCohomologyMk _ _ 0) (Subtype.ext hα)
  rw [h0 x, h0 y]

private def prodRealThomMap (Y : Type) [TopologicalSpace Y] (A : Set Y) (hA : IsOpen A) (m : ℕ) :
    topRelCohomology Y A m →ₗ[ZMod 2]
      topRelCohomology (Y × ℝ) ((A ×ˢ Set.univ) ∪ (Set.univ ×ˢ realNonzero)) (m + 1) where
  toFun x := openRelCup (hA.prod isOpen_univ) (isOpen_univ.prod isOpen_realNonzero)
    (topRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) m x)
    (topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) 1 realThomClass)
  map_add' x y := by simp [map_add]
  map_smul' r x := by simp [map_smul]

/-- Rank-1 product Thom isomorphism `H^m(Y, A; 𝔽₂) ≃ₗ H^{m+1}(Y × ℝ, (A × ℝ) ∪ (Y × (ℝ \ {0})); 𝔽₂)`. -/
def prodRealThomIso (Y : Type) [TopologicalSpace Y] (A : Set Y) (hA : IsOpen A) (m : ℕ) :
    topRelCohomology Y A m ≃ₗ[ZMod 2]
      topRelCohomology (Y × ℝ) ((A ×ˢ Set.univ) ∪ (Set.univ ×ˢ realNonzero)) (m + 1) :=
  LinearEquiv.ofBijective (prodRealThomMap Y A hA m) (by
    let S := topSSet (Y × ℝ)
    let pr₁ : C(Y × ℝ, Y) := ⟨Prod.fst, continuous_fst⟩
    let pr₂ : C(Y × ℝ, ℝ) := ⟨Prod.snd, continuous_snd⟩
    let SA := subspaceSubcomplex (Y × ℝ) (A ×ˢ Set.univ)
    let Snz := subspaceSubcomplex (Y × ℝ) (Set.univ ×ˢ realNonzero)
    let Sp := subspaceSubcomplex (Y × ℝ) (Set.univ ×ˢ Set.Ioi (0 : ℝ))
    let Sm := subspaceSubcomplex (Y × ℝ) (Set.univ ×ˢ Set.Iio (0 : ℝ))
    have hSnz_eq : ∀ {k : ℕ} (σ : S _⦋k⦌), σ ∈ Snz.obj (op ⦋k⦌) ↔
        σ ∈ Sp.obj (op ⦋k⦌) ∨ σ ∈ Sm.obj (op ⦋k⦌) := fun {k} σ => by
      constructor
      · intro hσ
        let g : C(stdSimplex ℝ (Fin (k + 1)), ℝ) := pr₂.comp ((TopCat.of (Y × ℝ)).toSSetObjEquiv (op ⦋k⦌) σ)
        have hg : ∀ t, g t ≠ 0 := fun t => (hσ ⟨t, rfl⟩).2
        by_cases h0 : 0 < g (stdSimplexVertex 0)
        · exact Or.inl (by rintro _ ⟨t, rfl⟩; exact ⟨trivial, (stdSimplex_sign_const g hg _ _).mp h0⟩)
        · exact Or.inr (by rintro _ ⟨t, rfl⟩; exact ⟨trivial,
            lt_of_le_of_ne (not_lt.mp (mt (stdSimplex_sign_const g hg _ _).mpr h0)) (hg t)⟩)
      · rintro (h | h) _ ⟨t, rfl⟩
        · exact ⟨trivial, ne_of_gt (show 0 < _ from (h ⟨t, rfl⟩).2)⟩
        · exact ⟨trivial, ne_of_lt (show _ < 0 from (h ⟨t, rfl⟩).2)⟩
    have hSubP : ∀ k, Subsingleton (RelCohomology S (SA ⊔ Sp) k) := fun k =>
      (openUnionRelEquiv (hA.prod isOpen_univ) (isOpen_univ.prod isOpen_Ioi) k).toEquiv.subsingleton_congr.mp
        (prodReal_half_subsingleton Y A (Set.Ioi 0) 1 (Set.mem_Ioi.mpr zero_lt_one) (fun s t ht => by
          change 0 < (1 - (s : ℝ)) * t + (s : ℝ) * 1
          by_cases hs : (s : ℝ) = 0
          · simpa [hs] using ht
          · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr s.2.2) (le_of_lt ht))
              (mul_pos (lt_of_le_of_ne s.2.1 (Ne.symm hs)) zero_lt_one)) k)
    have hSubM : ∀ k, Subsingleton (RelCohomology S (SA ⊔ Sm) k) := fun k =>
      (openUnionRelEquiv (hA.prod isOpen_univ) (isOpen_univ.prod isOpen_Iio) k).toEquiv.subsingleton_congr.mp
        (prodReal_half_subsingleton Y A (Set.Iio 0) (-1) (by norm_num) (fun s t ht => by
          change (1 - (s : ℝ)) * t + (s : ℝ) * (-1) < 0
          by_cases hs : (s : ℝ) = 0
          · simpa [hs] using ht
          · linarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr s.2.2) (le_of_lt ht),
              lt_of_le_of_ne s.2.1 (Ne.symm hs)]) k)
    let χ : Mod2Cochain S 0 := cochainMap (topSSetMap pr₂) 0 chiPos
    have hχ_p : ∀ σ : S _⦋0⦌, σ ∈ Sp.obj (op ⦋0⦌) → χ σ = 1 := fun σ hσ => by
      change (if 0 < _ then (1 : ZMod 2) else 0) = 1
      exact if_pos (Set.mem_Ioi.mp (hσ ⟨stdSimplexVertex 0, rfl⟩).2)
    have hχ_m : ∀ σ : S _⦋0⦌, σ ∈ Sm.obj (op ⦋0⦌) → χ σ = 0 := fun σ hσ => by
      change (if 0 < _ then (1 : ZMod 2) else 0) = 0
      exact if_neg (not_lt.mpr (le_of_lt (Set.mem_Iio.mp (hσ ⟨stdSimplexVertex 0, rfl⟩).2)))
    have hcup_χ_p : ∀ (z : Mod2Cochain S m) (σ : S _⦋m⦌), σ ∈ Sp.obj (op ⦋m⦌) →
        cochainCup S z χ σ = z σ := fun z σ hσ => by
      rw [cochainCup_apply, hχ_p _ (Sp.map (backFace m 0).op hσ), mul_one, frontFace_zero_right, op_id]
      change z (S.map (𝟙 (op ⦋m⦌)) σ) = z σ; rw [S.map_id]; rfl
    have hcup_χ_m : ∀ (z : Mod2Cochain S m) (σ : S _⦋m⦌), σ ∈ Sm.obj (op ⦋m⦌) →
        cochainCup S z χ σ = 0 := fun z σ hσ => by
      rw [cochainCup_apply, hχ_m _ (Sm.map (backFace m 0).op hσ), mul_zero]
    let i₀ : C(Y, Y × ℝ) := ⟨fun y => (y, 0), continuous_id.prodMk continuous_const⟩
    have hpr₁_surj : Function.Surjective (topRelCohomologyMap pr₁ (A := A ×ˢ Set.univ) (B := A) (fun _ h => h.1) m) :=
      fun z => by
        refine ⟨topRelCohomologyMap i₀ (A := A) (B := A ×ˢ Set.univ) (fun _ h => ⟨h, trivial⟩) m z, ?_⟩
        let H : ContinuousMap.Homotopy (ContinuousMap.id (Y × ℝ)) (i₀.comp pr₁) :=
          { toFun := fun ⟨s, p⟩ => (p.1, (1 - (s : ℝ)) * p.2)
            continuous_toFun := (continuous_fst.comp continuous_snd).prodMk
              ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
                (continuous_snd.comp continuous_snd))
            map_zero_left := fun p => by simp
            map_one_left := fun p => by simp [i₀, pr₁] }
        have hcomp := topRelCohomologyMap_eq_of_pairHomotopy (f := ContinuousMap.id (Y × ℝ)) (g := i₀.comp pr₁)
          (A := A ×ˢ Set.univ) (B := A ×ˢ Set.univ)
          (hf := fun _ h => h) (hg := fun _ h => ⟨h.1, trivial⟩) ⟨H, fun _ _ h => ⟨h.1, trivial⟩⟩ m
        have h1 : topRelCohomologyMap pr₁ (A := A ×ˢ Set.univ) (B := A) (fun _ h => h.1) m
            (topRelCohomologyMap i₀ (A := A) (B := A ×ˢ Set.univ) (fun _ h => ⟨h, trivial⟩) m z) =
            topRelCohomologyMap (i₀.comp pr₁) (A := A ×ˢ Set.univ) (B := A ×ˢ Set.univ) (fun _ h => ⟨h.1, trivial⟩) m z :=
          Quotient.inductionOn' z fun _ => rfl
        rw [h1, ← hcomp]; exact Quotient.inductionOn' z fun _ => rfl
    have hχ_rel : Mod2CapProduct.coboundary S 0 χ ∈ relCochains S Snz 1 := by
      rw [← cochainMap_coboundary (topSSetMap pr₂) 0 chiPos, relCochains_mem_iff]
      intro σ hσ; exact (relCochains_mem_iff _ _ _).mp coboundary_chiPos_mem_relCochains _
        (by rintro _ ⟨t, rfl⟩; exact (hσ ⟨t, rfl⟩).2)
    have hpr₂_u : topRelCohomologyMap pr₂ (A := Set.univ ×ˢ realNonzero) (B := realNonzero) (fun _ h => h.2) 1 realThomClass =
        relCohomologyMk S Snz 1 ⟨Mod2CapProduct.coboundary S 0 χ, hχ_rel, Mod2CapProduct.coboundary_coboundary S 0 χ⟩ :=
      congrArg (relCohomologyMk S Snz 1) (Subtype.ext (cochainMap_coboundary (topSSetMap pr₂) 0 chiPos))
    refine ⟨?_, ?_⟩
    · refine (injective_iff_map_eq_zero (prodRealThomMap Y A hA m)).mpr fun x hx =>
        Quotient.inductionOn' x (fun α hα => ?_) hx
      let ã := cochainMap (topSSetMap pr₁) m α.1
      have hã_d : Mod2CapProduct.coboundary S m ã = 0 := by
        rw [← cochainMap_coboundary, show Mod2CapProduct.coboundary (topSSet Y) m α.1 = 0 from α.2.2, map_zero]
      have hã_A : ã ∈ relCochains S SA m := (relCochains_mem_iff _ _ _).mpr fun σ hσ =>
        (relCochains_mem_iff _ _ α.1).mp α.2.1 _ (by rintro _ ⟨t, rfl⟩; exact (hσ ⟨t, rfl⟩).1)
      have h0 : cupRelSup S SA Snz (topRelCohomologyMap pr₁ (A := A ×ˢ Set.univ) (B := A) (fun _ h => h.1) m (relCohomologyMk _ _ m α))
          (topRelCohomologyMap pr₂ (A := Set.univ ×ˢ realNonzero) (B := realNonzero) (fun _ h => h.2) 1 realThomClass) = 0 := by
        rw [← openUnionRelEquiv_openRelCup (hA.prod isOpen_univ) (isOpen_univ.prod isOpen_realNonzero)]
        change openUnionRelEquiv _ _ (m + 1) (prodRealThomMap Y A hA m (Quotient.mk'' α)) = 0
        rw [hα, map_zero]
      rw [show topRelCohomologyMap pr₁ (A := A ×ˢ Set.univ) (B := A) (fun _ h => h.1) m (relCohomologyMk _ _ m α) =
          relCohomologyMk S SA m ⟨ã, hã_A, hã_d⟩ from rfl, hpr₂_u, cupRelSup_mk] at h0
      rcases (Submodule.Quotient.mk_eq_zero _).mp h0 with ⟨w, hw⟩
      have hw' : Mod2CapProduct.coboundary S (m + 0) w.1 = cochainCup S ã (Mod2CapProduct.coboundary S 0 χ) :=
        congrArg Subtype.val hw
      let vm : Mod2Cochain S m := cochainCup S ã χ + w.1
      let vp : Mod2Cochain S m := cochainCup S ã (cochainOne S + χ) + w.1
      have hvm_d : Mod2CapProduct.coboundary S m vm = 0 := by
        change Mod2CapProduct.coboundary S (m + 0) (cochainCup S ã χ + w.1) = 0
        rw [map_add, coboundary_cochainCup S (p := m) (q := 0) ã χ, hã_d, map_zero, LinearMap.zero_apply,
          map_zero, zero_add, hw']; funext σ; exact zmod2_add_self _
      have hvp_d : Mod2CapProduct.coboundary S m vp = 0 := by
        change Mod2CapProduct.coboundary S (m + 0) (cochainCup S ã (cochainOne S + χ) + w.1) = 0
        rw [map_add, coboundary_cochainCup S (p := m) (q := 0) ã (cochainOne S + χ), hã_d, map_zero,
          LinearMap.zero_apply, map_zero, map_add, coboundary_cochainOne, hw']
        simp only [zero_add]; funext σ; exact zmod2_add_self _
      have hvm_rel : vm ∈ relCochains S (SA ⊔ Sm) m := (relCochains_mem_iff _ _ _).mpr fun σ hσ => by
        rcases hσ with hσA | hσm
        · change cochainCup S ã χ σ + w.1 σ = 0
          rw [cochainCup_apply, (relCochains_mem_iff _ _ ã).mp hã_A _ (SA.map (frontFace m 0).op hσA),
            zero_mul, zero_add, (relCochains_mem_iff _ _ w.1).mp w.2 σ (Or.inl hσA)]
        · simp [vm, hcup_χ_m ã σ hσm, (relCochains_mem_iff _ _ w.1).mp w.2 σ (Or.inr ((hSnz_eq σ).mpr (Or.inr hσm)))]
      have hvp_rel : vp ∈ relCochains S (SA ⊔ Sp) m := (relCochains_mem_iff _ _ _).mpr fun σ hσ => by
        rcases hσ with hσA | hσp
        · change cochainCup S ã (cochainOne S + χ) σ + w.1 σ = 0
          rw [cochainCup_apply, (relCochains_mem_iff _ _ ã).mp hã_A _ (SA.map (frontFace m 0).op hσA),
            zero_mul, zero_add, (relCochains_mem_iff _ _ w.1).mp w.2 σ (Or.inl hσA)]
        · simp only [vp, Pi.add_apply, map_add, cochainCup_one_right, hcup_χ_p ã σ hσp, zmod2_add_self, zero_add]
          exact (relCochains_mem_iff _ _ w.1).mp w.2 σ (Or.inr ((hSnz_eq σ).mpr (Or.inl hσp)))
      have hsum : vm + vp = ã := funext fun σ => by
        have hlin : cochainCup S ã (cochainOne S + χ) = ã + cochainCup S ã χ := by
          rw [map_add, cochainCup_one_right]
        simp only [vm, vp, hlin, Pi.add_apply]
        have h1 : ∀ a b c : ZMod 2, (a + b) + ((c + a) + b) = c := fun a b c => by
          calc (a + b) + ((c + a) + b) = c + (a + a) + (b + b) := by ring
            _ = c := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]
        exact h1 _ _ _
      have h0m : relCohomologyMk S (SA ⊔ Sm) m ⟨vm, hvm_rel, hvm_d⟩ = 0 := (hSubM m).elim _ _
      have h0p : relCohomologyMk S (SA ⊔ Sp) m ⟨vp, hvp_rel, hvp_d⟩ = 0 := (hSubP m).elim _ _
      have hi₀_ã : cochainMap (topSSetMap i₀) m ã = α.1 := funext fun σ => congrArg α.1
        (((TopCat.of Y).toSSetObjEquiv _).injective (by ext t; rfl))
      cases m with
      | zero =>
        have hvm0 : vm = 0 := congrArg Subtype.val ((Submodule.Quotient.mk_eq_zero _).mp h0m)
        have hvp0 : vp = 0 := congrArg Subtype.val ((Submodule.Quotient.mk_eq_zero _).mp h0p)
        have hã0 : ã = 0 := by rw [← hsum, hvm0, hvp0, add_zero]
        exact (congrArg (relCohomologyMk _ _ 0) (Subtype.ext (by rw [← hi₀_ã, hã0, map_zero]; rfl))).trans (map_zero _)
      | succ k =>
        rcases (Submodule.Quotient.mk_eq_zero _).mp h0m with ⟨bm, hbm⟩
        rcases (Submodule.Quotient.mk_eq_zero _).mp h0p with ⟨bp, hbp⟩
        have hbm' : Mod2CapProduct.coboundary S k bm.1 = vm := congrArg Subtype.val hbm
        have hbp' : Mod2CapProduct.coboundary S k bp.1 = vp := congrArg Subtype.val hbp
        refine (Submodule.Quotient.mk_eq_zero _).mpr ⟨⟨cochainMap (topSSetMap i₀) k (bm.1 + bp.1),
          (relCochains_mem_iff _ _ _).mpr fun σ hσ => by
            simp only [cochainMap_apply, Pi.add_apply]
            have hσA : (topSSetMap i₀).app (op ⦋k⦌) σ ∈ SA.obj (op ⦋k⦌) := by
              rintro _ ⟨t, rfl⟩; exact ⟨hσ ⟨t, rfl⟩, trivial⟩
            rw [(relCochains_mem_iff _ _ bm.1).mp bm.2 _ (Or.inl hσA),
              (relCochains_mem_iff _ _ bp.1).mp bp.2 _ (Or.inl hσA), add_zero]⟩,
          Subtype.ext ?_⟩
        change Mod2CapProduct.coboundary (topSSet Y) k (cochainMap (topSSetMap i₀) k (bm.1 + bp.1)) = α.1
        rw [← cochainMap_coboundary, map_add, hbm', hbp', hsum, hi₀_ã]
    · intro y
      rcases Quotient.exists_rep (openUnionRelEquiv (hA.prod isOpen_univ)
        (isOpen_univ.prod isOpen_realNonzero) (m + 1) y) with ⟨u, hu⟩
      have hu_p : u.1 ∈ relCochains S (SA ⊔ Sp) (m + 1) := (relCochains_mem_iff _ _ _).mpr fun σ hσ =>
        (relCochains_mem_iff _ _ u.1).mp u.2.1 σ (hσ.elim Or.inl (fun h => Or.inr ((hSnz_eq σ).mpr (Or.inl h))))
      have hu_m : u.1 ∈ relCochains S (SA ⊔ Sm) (m + 1) := (relCochains_mem_iff _ _ _).mpr fun σ hσ =>
        (relCochains_mem_iff _ _ u.1).mp u.2.1 σ (hσ.elim Or.inl (fun h => Or.inr ((hSnz_eq σ).mpr (Or.inr h))))
      rcases (Submodule.Quotient.mk_eq_zero _).mp ((hSubP (m + 1)).elim
        (relCohomologyMk S (SA ⊔ Sp) (m + 1) ⟨u.1, hu_p, u.2.2⟩) 0) with ⟨vp, hvp⟩
      rcases (Submodule.Quotient.mk_eq_zero _).mp ((hSubM (m + 1)).elim
        (relCohomologyMk S (SA ⊔ Sm) (m + 1) ⟨u.1, hu_m, u.2.2⟩) 0) with ⟨vm, hvm⟩
      have hvp' : Mod2CapProduct.coboundary S m vp.1 = u.1 := congrArg Subtype.val hvp
      have hvm' : Mod2CapProduct.coboundary S m vm.1 = u.1 := congrArg Subtype.val hvm
      let z : Mod2Cochain S m := vp.1 + vm.1
      have hz_d : Mod2CapProduct.coboundary S m z = 0 := by
        rw [map_add, hvp', hvm']; funext σ; exact zmod2_add_self _
      have hz_A : z ∈ relCochains S SA m := (relCochains_mem_iff _ _ _).mpr fun σ hσ => by
        simp [z, (relCochains_mem_iff _ _ vp.1).mp vp.2 σ (Or.inl hσ),
          (relCochains_mem_iff _ _ vm.1).mp vm.2 σ (Or.inl hσ)]
      rcases hpr₁_surj (relCohomologyMk S SA m ⟨z, hz_A, hz_d⟩) with ⟨x, hx⟩
      refine ⟨x, (openUnionRelEquiv (hA.prod isOpen_univ) (isOpen_univ.prod isOpen_realNonzero) (m + 1)).injective ?_⟩
      change openUnionRelEquiv (hA.prod isOpen_univ) (isOpen_univ.prod isOpen_realNonzero) (m + 1)
        (openRelCup (hA.prod isOpen_univ) (isOpen_univ.prod isOpen_realNonzero) _ _) = _
      rw [openUnionRelEquiv_openRelCup, hx, ← hu, hpr₂_u, cupRelSup_mk]
      refine (Submodule.Quotient.eq (relCoboundaries S (SA ⊔ Snz) (m + 1))).mpr ?_
      let w : Mod2Cochain S m := vm.1 + cochainCup S z χ
      have hw_rel : w ∈ relCochains S (SA ⊔ Snz) m := (relCochains_mem_iff _ _ _).mpr fun σ hσ => by
        rcases hσ with hσA | hσnz
        · change vm.1 σ + cochainCup S z χ σ = 0
          rw [(relCochains_mem_iff _ _ vm.1).mp vm.2 σ (Or.inl hσA), zero_add, cochainCup_apply,
            (relCochains_mem_iff _ _ z).mp hz_A _ (SA.map (frontFace m 0).op hσA), zero_mul]
        · rcases (hSnz_eq σ).mp hσnz with hσp | hσm
          · simp only [w, Pi.add_apply, hcup_χ_p z σ hσp, z, (relCochains_mem_iff _ _ vp.1).mp vp.2 σ (Or.inr hσp),
              zero_add, zmod2_add_self]
          · simp [w, (relCochains_mem_iff _ _ vm.1).mp vm.2 σ (Or.inr hσm), hcup_χ_m z σ hσm]
      refine ⟨⟨w, hw_rel⟩, Subtype.ext ?_⟩
      have hvm0 : Mod2CapProduct.coboundary S (m + 0) vm.1 = u.1 := hvm'
      change Mod2CapProduct.coboundary S (m + 0) (vm.1 + cochainCup S z χ) =
        cochainCup S z (Mod2CapProduct.coboundary S 0 χ) - u.1
      rw [map_add, hvm0, coboundary_cochainCup S (p := m) (q := 0) z χ,
        hz_d, map_zero, LinearMap.zero_apply, map_zero, zero_add]
      funext σ; simp [sub_eq_add_neg, CharTwo.neg_eq, add_comm])

@[simp] lemma prodRealThomIso_apply (Y : Type) [TopologicalSpace Y] (A : Set Y) (hA : IsOpen A) (m : ℕ)
    (x : topRelCohomology Y A m) :
    prodRealThomIso Y A hA m x =
      openRelCup (hA.prod isOpen_univ) (isOpen_univ.prod isOpen_realNonzero)
        (topRelCohomologyMap ⟨Prod.fst, continuous_fst⟩ (fun _ h => h.1) m x)
        (topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (fun _ h => h.2) 1 realThomClass) := by
  simp [prodRealThomIso, prodRealThomMap]

end SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
