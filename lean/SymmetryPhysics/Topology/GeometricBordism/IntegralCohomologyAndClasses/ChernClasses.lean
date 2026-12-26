/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.LerayHirschGlue

/-!
# Integral Chern Classes via Grothendieck's Projective Bundle Method

Defines integral Chern classes `chernClassGen E eF k ∈ H^{2k}(B; ℤ)` (and `chernClass E k` for
`EuclideanSpace ℂ (Fin r)`) of a complex vector bundle `E → B` over a compact base `B` using
the projective bundle Leray–Hirsch equivalence `lerayHirschEquiv`, and proves:
- `chernClassGen_zero`: `c_0(E) = 1`,
- `chernClassGen_gt`: `c_k(E) = 0` for `k > r`,
- `chernClassGen_relation` and `chernClassGen_eq_of_relation`: the Grothendieck defining relation
  and uniqueness of the Chern classes,
- `chernPolyEval_mul`: polynomial multiplication in even degrees,
- `projBundleClass_pullback` and `chernClassGen_pullback`: naturality under fiberwise `ℂ`-linear
  bundle isomorphisms,
- `chernClassGen_punit` and `chernClassGen_triv`: vanishing of positive Chern classes on trivial
  bundles.
-/

noncomputable section

open CategoryTheory Opposite Simplicial FiberBundle Topology
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

/-! ### 1. Cup Product Helpers and Chern Polynomial Evaluation -/

lemma intCup_assoc (S : SSet.{0}) {p q r : ℕ}
    (x : IntCohomology S p) (y : IntCohomology S q) (z : IntCohomology S r) :
    intCohomologyCast S (Nat.add_assoc p q r) (intCup S (intCup S x y) z) =
      intCup S x (intCup S y z) :=
  Quotient.inductionOn₃' x y z fun α β γ => by
    change intCohomologyCast S (Nat.add_assoc p q r)
      (intCup S (intCup S (intCohomologyMk S p α) (intCohomologyMk S q β)) (intCohomologyMk S r γ)) =
      intCup S (intCohomologyMk S p α) (intCup S (intCohomologyMk S q β) (intCohomologyMk S r γ))
    rw [intCup_mk, intCup_mk, intCup_mk, intCup_mk]
    have h := intCochainCup_assoc S α.1 β.1 γ.1
    have hcast : ∀ {a b : ℕ} (heq : a = b) (u : intCocycles S a) (v : intCocycles S b),
        intCochainCast S heq u.1 = v.1 → intCohomologyCast S heq (intCohomologyMk S a u) = intCohomologyMk S b v := by
      rintro _ _ rfl _ _ huv; exact congrArg (intCohomologyMk S _) (Subtype.ext (by simpa using huv))
    exact hcast (Nat.add_assoc p q r) _ _ h

lemma intCup_comm_even (S : SSet.{0}) {p q : ℕ} (x : IntCohomology S (2 * p)) (y : IntCohomology S (2 * q)) :
    intCup S x y = intCohomologyCast S (Nat.add_comm (2 * q) (2 * p)) (intCup S y x) := by
  rw [intCup_comm S x y]
  have hpow : (-1 : ℤ) ^ (2 * p * (2 * q)) = 1 := by
    rw [show 2 * p * (2 * q) = 2 * (2 * p * q) by ring, pow_mul]; norm_num
  rw [hpow, one_zsmul]

lemma intCohomologyCast_comp (S : SSet.{0}) {a b c : ℕ} (h1 : a = b) (h2 : b = c) (x : IntCohomology S a) :
    intCohomologyCast S h2 (intCohomologyCast S h1 x) = intCohomologyCast S (h1.trans h2) x := by subst h1; subst h2; rfl
lemma intCohomologyCast_rfl (S : SSet.{0}) {a : ℕ} (h : a = a) (x : IntCohomology S a) :
    intCohomologyCast S h x = x := rfl
lemma intCup_cast_left (S : SSet.{0}) {a b c : ℕ} (h : a = b) (x : IntCohomology S a) (y : IntCohomology S c) :
    intCup S (intCohomologyCast S h x) y = intCohomologyCast S (congrArg (· + c) h) (intCup S x y) := by subst h; rfl
lemma intCup_cast_right (S : SSet.{0}) {a b c : ℕ} (h : b = c) (x : IntCohomology S a) (y : IntCohomology S b) :
    intCup S x (intCohomologyCast S h y) = intCohomologyCast S (congrArg (a + ·) h) (intCup S x y) := by subst h; rfl
lemma intTopCohomologyMap_cast {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (f : C(X, Y)) {a b : ℕ} (h : a = b) (x : IntTopCohomology Y a) :
    intTopCohomologyMap f b (intCohomologyCast (topSSet Y) h x) = intCohomologyCast (topSSet X) h (intTopCohomologyMap f a x) := by subst h; rfl
lemma intTopCohomologyMap_one {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    intTopCohomologyMap f 0 (intCohomologyOne (topSSet Y)) = intCohomologyOne (topSSet X) := rfl

lemma intCupPow2_add {X : Type} [TopologicalSpace X] (t : IntTopCohomology X 2) (a b : ℕ) :
    intCohomologyCast (topSSet X) (by omega : 2 * a + 2 * b = 2 * (a + b))
      (intCup (topSSet X) (intCupPow2 t a) (intCupPow2 t b)) = intCupPow2 t (a + b) := by
  induction b with
  | zero =>
    change intCohomologyCast (topSSet X) rfl (intCup (topSSet X) (intCupPow2 t a) (intCohomologyOne (topSSet X))) = intCupPow2 t a
    exact intCup_one_right (topSSet X) _
  | succ b ih =>
    change intCohomologyCast (topSSet X) _ (intCup (topSSet X) (intCupPow2 t a)
      (intCohomologyCast (topSSet X) (by omega : 2 * b + 2 = 2 * (b + 1)) (intCup (topSSet X) (intCupPow2 t b) t))) =
      intCohomologyCast (topSSet X) (by omega : 2 * (a + b) + 2 = 2 * (a + (b + 1))) (intCup (topSSet X) (intCupPow2 t (a + b)) t)
    rw [intCup_cast_right, intCohomologyCast_comp, ← intCup_assoc, intCohomologyCast_comp, ← ih,
      intCup_cast_left, intCohomologyCast_comp]

lemma intCupPow2_neg {X : Type} [TopologicalSpace X] (t : IntTopCohomology X 2) (k : ℕ) :
    intCupPow2 (-t) k = (-1 : ℤ) ^ k • intCupPow2 t k := by
  induction k with
  | zero => simp [intCupPow2]
  | succ k ih =>
    change intCohomologyCast (topSSet X) _ (intCup (topSSet X) (intCupPow2 (-t) k) (-t)) =
      (-1 : ℤ) ^ (k + 1) • intCohomologyCast (topSSet X) _ (intCup (topSSet X) (intCupPow2 t k) t)
    have h1 : intCup (topSSet X) ((-1 : ℤ) ^ k • intCupPow2 t k) (-t) =
        -(((-1 : ℤ) ^ k) • intCup (topSSet X) (intCupPow2 t k) t) := by
      have hL := congrArg (fun f => f (-t)) ((intCup (topSSet X) (p := 2 * k) (q := 2)).map_smul ((-1 : ℤ) ^ k) (intCupPow2 t k))
      refine hL.trans ?_
      change (-1 : ℤ) ^ k • intCup (topSSet X) (intCupPow2 t k) (-t) = _
      rw [map_neg, zsmul_neg]
    rw [ih, h1, map_neg, map_zsmul]
    generalize intCohomologyCast (topSSet X) (by omega : 2 * k + 2 = 2 * (k + 1)) (intCup (topSSet X) (intCupPow2 t k) t) = u
    rw [pow_succ, mul_zsmul, neg_one_zsmul, zsmul_neg]

/-- Polynomial evaluation `∑_{i=0}^r π^* c_{r-i} ⌣ t^i ∈ H^{2r}(Y; ℤ)`. -/
def chernPolyEval {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (π : C(Y, X)) (t : IntTopCohomology Y 2) (r : ℕ)
    (c : ∀ k : ℕ, IntTopCohomology X (2 * k)) : IntTopCohomology Y (2 * r) :=
  ∑ i : Fin (r + 1),
    intCohomologyCast (topSSet Y) (by omega : 2 * (r - i.1) + 2 * i.1 = 2 * r)
      (intCup (topSSet Y) (intTopCohomologyMap π (2 * (r - i.1)) (c (r - i.1))) (intCupPow2 t i.1))

lemma chernPolyEval_pullback {X X' Y Y' : Type}
    [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y']
    (π : C(Y, X)) (π' : C(Y', X')) (f : C(X', X)) (g : C(Y', Y))
    (hcomm : ∀ y', π (g y') = f (π' y'))
    (t : IntTopCohomology Y 2) (t' : IntTopCohomology Y' 2) (ht : intTopCohomologyMap g 2 t = t')
    (r : ℕ) (c : ∀ k : ℕ, IntTopCohomology X (2 * k)) :
    intTopCohomologyMap g (2 * r) (chernPolyEval π t r c) =
      chernPolyEval π' t' r (fun k => intTopCohomologyMap f (2 * k) (c k)) := by
  simp only [chernPolyEval, map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [intTopCohomologyMap_cast, intTopCohomologyMap_intCup, intTopCohomologyMap_intCupPow2, ht]
  have hπ : intTopCohomologyMap g (2 * (r - i.1)) (intTopCohomologyMap π (2 * (r - i.1)) (c (r - i.1))) =
      intTopCohomologyMap π' (2 * (r - i.1)) (intTopCohomologyMap f (2 * (r - i.1)) (c (r - i.1))) :=
    Quotient.inductionOn' (c (r - i.1)) fun α => congrArg (intCohomologyMk _ _) (Subtype.ext (funext fun _ =>
      congrArg α.1 (((TopCat.of X).toSSetObjEquiv _).injective (by ext _; exact hcomm _))))
  rw [hπ]

/-- Graded Cauchy product of two sequence of even-degree classes:
`(c₁ * c₂)_k := ∑_{j=0}^k c₁(j) ⌣ c₂(k - j) ∈ H^{2k}(X; ℤ)`. -/
def chernSeqMul {X : Type} [TopologicalSpace X]
    (c₁ c₂ : ∀ k : ℕ, IntTopCohomology X (2 * k)) (k : ℕ) : IntTopCohomology X (2 * k) :=
  ∑ j : Fin (k + 1),
    intCohomologyCast (topSSet X) (by omega : 2 * j.1 + 2 * (k - j.1) = 2 * k)
      (intCup (topSSet X) (c₁ j.1) (c₂ (k - j.1)))

lemma chernPolyEval_mul {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (π : C(Y, X)) (t : IntTopCohomology Y 2) (r₁ r₂ : ℕ)
    (c₁ c₂ : ∀ k : ℕ, IntTopCohomology X (2 * k))
    (hc₁ : ∀ k, r₁ < k → c₁ k = 0) (hc₂ : ∀ k, r₂ < k → c₂ k = 0) :
    intCohomologyCast (topSSet Y) (by omega : 2 * r₁ + 2 * r₂ = 2 * (r₁ + r₂))
      (intCup (topSSet Y) (chernPolyEval π t r₁ c₁) (chernPolyEval π t r₂ c₂)) =
      chernPolyEval π t (r₁ + r₂) (chernSeqMul c₁ c₂) := by
  let S := topSSet Y
  have hterm : ∀ (i₁ : Fin (r₁ + 1)) (i₂ : Fin (r₂ + 1)),
      intCohomologyCast S (by omega : 2 * r₁ + 2 * r₂ = 2 * (r₁ + r₂))
        (intCup S
          (intCohomologyCast S (by omega : 2 * (r₁ - i₁.1) + 2 * i₁.1 = 2 * r₁)
            (intCup S (intTopCohomologyMap π (2 * (r₁ - i₁.1)) (c₁ (r₁ - i₁.1))) (intCupPow2 t i₁.1)))
          (intCohomologyCast S (by omega : 2 * (r₂ - i₂.1) + 2 * i₂.1 = 2 * r₂)
            (intCup S (intTopCohomologyMap π (2 * (r₂ - i₂.1)) (c₂ (r₂ - i₂.1))) (intCupPow2 t i₂.1)))) =
      intCohomologyCast S (by omega : 2 * ((r₁ - i₁.1) + (r₂ - i₂.1)) + 2 * (i₁.1 + i₂.1) = 2 * (r₁ + r₂))
        (intCup S
          (intTopCohomologyMap π (2 * ((r₁ - i₁.1) + (r₂ - i₂.1)))
            (intCohomologyCast (topSSet X) (by omega : 2 * (r₁ - i₁.1) + 2 * (r₂ - i₂.1) = 2 * ((r₁ - i₁.1) + (r₂ - i₂.1)))
              (intCup (topSSet X) (c₁ (r₁ - i₁.1)) (c₂ (r₂ - i₂.1)))))
          (intCupPow2 t (i₁.1 + i₂.1))) := fun i₁ i₂ => by
    rw [intCup_cast_left, intCup_cast_right, intCohomologyCast_comp, intCohomologyCast_comp]
    rw [intTopCohomologyMap_cast, intTopCohomologyMap_intCup, intCup_cast_left, intCohomologyCast_comp]
    rw [← intCupPow2_add t i₁.1 i₂.1, intCup_cast_right, intCohomologyCast_comp]
    let a := intTopCohomologyMap π (2 * (r₁ - i₁.1)) (c₁ (r₁ - i₁.1))
    let b := intCupPow2 t i₁.1
    let c := intTopCohomologyMap π (2 * (r₂ - i₂.1)) (c₂ (r₂ - i₂.1))
    let d := intCupPow2 t i₂.1
    change intCohomologyCast S _ (intCup S (intCup S a b) (intCup S c d)) =
      intCohomologyCast S _ (intCup S (intCup S a c) (intCup S b d))
    have hstep1 : intCohomologyCast S (Nat.add_assoc _ _ _) (intCup S (intCup S a b) (intCup S c d)) =
        intCup S a (intCup S b (intCup S c d)) := intCup_assoc S a b (intCup S c d)
    have hstep2 : intCohomologyCast S (Nat.add_assoc _ _ _) (intCup S (intCup S a c) (intCup S b d)) =
        intCup S a (intCup S c (intCup S b d)) := intCup_assoc S a c (intCup S b d)
    have hbc : intCohomologyCast S (by omega : 2 * i₁.1 + (2 * (r₂ - i₂.1) + 2 * i₂.1) = 2 * (r₂ - i₂.1) + (2 * i₁.1 + 2 * i₂.1))
        (intCup S b (intCup S c d)) = intCup S c (intCup S b d) := by
      rw [← intCup_assoc S b c d, intCohomologyCast_comp, intCup_comm_even S b c, intCup_cast_left,
        intCohomologyCast_comp, intCup_assoc S c b d]
    have hL : intCohomologyCast S (by omega : (2 * (r₁ - i₁.1) + 2 * i₁.1) + (2 * (r₂ - i₂.1) + 2 * i₂.1) = 2 * (r₁ + r₂))
        (intCup S (intCup S a b) (intCup S c d)) =
        intCohomologyCast S (by omega : 2 * (r₁ - i₁.1) + (2 * i₁.1 + (2 * (r₂ - i₂.1) + 2 * i₂.1)) = 2 * (r₁ + r₂))
        (intCup S a (intCup S b (intCup S c d))) := by
      rw [← hstep1, intCohomologyCast_comp]
    have hR : intCohomologyCast S (by omega : (2 * (r₁ - i₁.1) + 2 * (r₂ - i₂.1)) + (2 * i₁.1 + 2 * i₂.1) = 2 * (r₁ + r₂))
        (intCup S (intCup S a c) (intCup S b d)) =
        intCohomologyCast S (by omega : 2 * (r₁ - i₁.1) + (2 * (r₂ - i₂.1) + (2 * i₁.1 + 2 * i₂.1)) = 2 * (r₁ + r₂))
        (intCup S a (intCup S c (intCup S b d))) := by
      rw [← hstep2, intCohomologyCast_comp]
    rw [hL, hR, ← hbc, intCup_cast_right, intCohomologyCast_comp]
  simp only [chernPolyEval, map_sum, LinearMap.sum_apply]
  rw [Finset.sum_comm, Finset.sum_sigma', Finset.univ_sigma_univ]
  rw [Finset.sum_congr rfl fun p _ => hterm p.1 p.2]
  simp only [chernSeqMul, map_sum, LinearMap.sum_apply, Finset.sum_sigma', Finset.univ_sigma_univ]
  have hRHS_filter :
      (∑ x : Σ i : Fin (r₁ + r₂ + 1), Fin (r₁ + r₂ - i.1 + 1),
        intCohomologyCast S (by omega : 2 * (r₁ + r₂ - x.1.1) + 2 * x.1.1 = 2 * (r₁ + r₂))
          (intCup S (intTopCohomologyMap π (2 * (r₁ + r₂ - x.1.1))
            (intCohomologyCast (topSSet X) (by omega : 2 * x.2.1 + 2 * (r₁ + r₂ - x.1.1 - x.2.1) = 2 * (r₁ + r₂ - x.1.1))
              (intCup (topSSet X) (c₁ x.2.1) (c₂ (r₁ + r₂ - x.1.1 - x.2.1)))))
            (intCupPow2 t x.1.1))) =
      ∑ x ∈ Finset.univ.filter (fun x : Σ i : Fin (r₁ + r₂ + 1), Fin (r₁ + r₂ - i.1 + 1) =>
          x.2.1 ≤ r₁ ∧ r₁ + r₂ - x.1.1 - x.2.1 ≤ r₂),
        intCohomologyCast S (by omega : 2 * (r₁ + r₂ - x.1.1) + 2 * x.1.1 = 2 * (r₁ + r₂))
          (intCup S (intTopCohomologyMap π (2 * (r₁ + r₂ - x.1.1))
            (intCohomologyCast (topSSet X) (by omega : 2 * x.2.1 + 2 * (r₁ + r₂ - x.1.1 - x.2.1) = 2 * (r₁ + r₂ - x.1.1))
              (intCup (topSSet X) (c₁ x.2.1) (c₂ (r₁ + r₂ - x.1.1 - x.2.1)))))
            (intCupPow2 t x.1.1)) := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun x _ hx => ?_).symm
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and_or, not_le] at hx
    rcases hx with h1 | h2
    · rw [hc₁ _ h1, map_zero, LinearMap.zero_apply, map_zero, map_zero, map_zero, LinearMap.zero_apply, map_zero]
    · rw [hc₂ _ h2, map_zero, map_zero, map_zero, map_zero, LinearMap.zero_apply, map_zero]
  rw [hRHS_filter]
  refine Finset.sum_bij
    (fun (p : Σ _ : Fin (r₁ + 1), Fin (r₂ + 1)) _ =>
      (⟨⟨p.1.1 + p.2.1, by omega⟩, ⟨r₁ - p.1.1, by dsimp only; have := p.1.2; have := p.2.2; omega⟩⟩ :
        Σ i : Fin (r₁ + r₂ + 1), Fin (r₁ + r₂ - i.1 + 1)))
    (fun p _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by dsimp only; have := p.1.2; have := p.2.2; omega⟩)
    (fun p₁ _ p₂ _ h => by
      have h1 : p₁.1.1 + p₁.2.1 = p₂.1.1 + p₂.2.1 := congrArg (fun q => q.1.1) h
      have h2 : r₁ - p₁.1.1 = r₁ - p₂.1.1 := congrArg (fun q => q.2.1) h
      have hp1 : p₁.1 = p₂.1 := Fin.ext (by have := p₁.1.2; have := p₂.1.2; omega)
      have hp2 : p₁.2 = p₂.2 := Fin.ext (by omega)
      exact Sigma.ext hp1 (heq_of_eq hp2))
    (fun q hq => by
      have hbounds := (Finset.mem_filter.mp hq).2
      refine ⟨⟨⟨r₁ - q.2.1, by omega⟩, ⟨r₂ - (r₁ + r₂ - q.1.1 - q.2.1), by omega⟩⟩, Finset.mem_univ _, ?_⟩
      refine Sigma.ext (Fin.ext (by dsimp only; omega)) ?_
      exact (Fin.heq_ext_iff (by dsimp only; omega)).mpr (by dsimp only; omega))
    (fun p _ => by
      have hk : r₁ + r₂ - (p.1.1 + p.2.1) - (r₁ - p.1.1) = r₂ - p.2.1 := by have := p.1.2; have := p.2.2; omega
      have hsum : r₁ - p.1.1 + (r₂ - p.2.1) = r₁ + r₂ - (p.1.1 + p.2.1) := by have := p.1.2; have := p.2.2; omega
      have hinner : ∀ {a b : ℕ} (hab : a = b) (ha : 2 * a + 2 * (p.1.1 + p.2.1) = 2 * (r₁ + r₂)) (z : IntTopCohomology X (2 * a)),
          intCohomologyCast S ha (intCup S (intTopCohomologyMap π (2 * a) z) (intCupPow2 t (p.1.1 + p.2.1))) =
          intCohomologyCast S (hab ▸ ha)
            (intCup S (intTopCohomologyMap π (2 * b) (intCohomologyCast (topSSet X) (congrArg (2 * ·) hab) z))
              (intCupPow2 t (p.1.1 + p.2.1))) := by
        rintro _ _ rfl _ _; rfl
      rw [hinner hsum, intCohomologyCast_comp]
      have harg : ∀ {u v : ℕ} (huv : u = v) (hu : 2 * (r₁ - p.1.1) + 2 * u = 2 * (r₁ + r₂ - (p.1.1 + p.2.1))),
          intCohomologyCast (topSSet X) hu (intCup (topSSet X) (c₁ (r₁ - p.1.1)) (c₂ u)) =
          intCohomologyCast (topSSet X) (huv ▸ hu) (intCup (topSSet X) (c₁ (r₁ - p.1.1)) (c₂ v)) := by
        rintro _ _ rfl _; rfl
      rw [harg hk.symm])

/-! ### 2. Integral Chern Classes via Grothendieck's Relation -/

/-- Integral `k`-th Chern class `c_k(E) ∈ H^{2k}(B; ℤ)` of a rank-`r` complex vector bundle
`E → B` over a compact base `B`, defined by Grothendieck's projective bundle relation
`t_E^r + ∑_{k=1}^r π^* c_k(E) ⌣ t_E^{r-k} = 0` where `t_E = -e(𝒪_E(-1))`. -/
def chernClassGen {B F : Type} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [FiberBundle F E] [VectorBundle ℂ F E] [VectorBundle ℝ F E]
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ)) (k : ℕ) : IntTopCohomology B (2 * k) :=
  match k with
  | 0 => intCohomologyOne (topSSet B)
  | k' + 1 =>
    match r, eF with
    | 0, _ => 0
    | n + 1, eF =>
      if hkr : k' + 1 ≤ n + 1 then
        intCohomologyCast (topSSet B) (by omega : 2 * (n + 1) - 2 * (n - k') = 2 * (k' + 1))
          (((lerayHirschEquiv E eF (2 * (n + 1))).symm (-intCupPow2 (projBundleClass E eF) (n + 1)))
            ⟨⟨n - k', by omega⟩, by omega⟩)
      else 0

/-- Integral `k`-th Chern class specialized to `F = EuclideanSpace ℂ (Fin r)`. -/
def chernClass {B : Type} [TopologicalSpace B] [CompactSpace B] {r : ℕ}
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace (EuclideanSpace ℂ (Fin r)) E)]
    [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [FiberBundle (EuclideanSpace ℂ (Fin r)) E]
    [VectorBundle ℂ (EuclideanSpace ℂ (Fin r)) E]
    [VectorBundle ℝ (EuclideanSpace ℂ (Fin r)) E] (k : ℕ) : IntTopCohomology B (2 * k) :=
  chernClassGen E (EuclideanSpace.equiv (Fin r) ℂ).toContinuousLinearEquiv k

theorem chernClassGen_zero {B F : Type} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [FiberBundle F E] [VectorBundle ℂ F E] [VectorBundle ℝ F E]
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ)) :
    chernClassGen E eF 0 = intCohomologyOne (topSSet B) := rfl

theorem chernClassGen_gt {B F : Type} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [FiberBundle F E] [VectorBundle ℂ F E] [VectorBundle ℝ F E]
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ)) {k : ℕ} (hk : r < k) :
    chernClassGen E eF k = 0 := by
  cases k with
  | zero => omega
  | succ k' =>
    cases r with
    | zero => rfl
    | succ n => simp only [chernClassGen, show ¬(k' + 1 ≤ n + 1) by omega, ↓reduceDIte]

/-- **Grothendieck Defining Relation:** `chernPolyEval π t_E (n + 1) (chernClassGen E eF) = 0`. -/
theorem chernClassGen_relation {B F : Type} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [FiberBundle F E] [VectorBundle ℂ F E] [VectorBundle ℝ F E]
    {n : ℕ} (eF : F ≃L[ℂ] (Fin (n + 1) → ℂ)) :
    chernPolyEval (projBundleProj F E) (projBundleClass E eF) (n + 1) (chernClassGen E eF) = 0 := by
  let π := projBundleProj F E; let t := projBundleClass E eF
  let coeff := (lerayHirschEquiv E eF (2 * (n + 1))).symm (-intCupPow2 t (n + 1))
  have happly : lerayHirschMap π t (n + 1) (2 * (n + 1)) coeff = -intCupPow2 t (n + 1) :=
    (lerayHirschEquiv E eF (2 * (n + 1))).apply_symm_apply (-intCupPow2 t (n + 1))
  rw [chernPolyEval, Fin.sum_univ_castSucc]
  have hlast : intCohomologyCast (topSSet (ComplexProjBundle F E))
      (by omega : 2 * (n + 1 - (Fin.last (n + 1)).1) + 2 * (Fin.last (n + 1)).1 = 2 * (n + 1))
      (intCup (topSSet (ComplexProjBundle F E))
        (intTopCohomologyMap π (2 * (n + 1 - (Fin.last (n + 1)).1)) (chernClassGen E eF (n + 1 - (Fin.last (n + 1)).1)))
        (intCupPow2 t (Fin.last (n + 1)).1)) = intCupPow2 t (n + 1) := by
    have h0 : ∀ {a : ℕ} (ha : a = 0),
        intCohomologyCast (topSSet (ComplexProjBundle F E)) (by omega : 2 * a + 2 * (n + 1) = 2 * (n + 1))
          (intCup (topSSet (ComplexProjBundle F E)) (intTopCohomologyMap π (2 * a) (chernClassGen E eF a)) (intCupPow2 t (n + 1))) =
          intCupPow2 t (n + 1) := by
      rintro _ rfl; rw [chernClassGen_zero, intTopCohomologyMap_one, intCup_one_left]
    exact h0 (Nat.sub_self (n + 1))
  have hhead : (∑ i : Fin (n + 1),
      intCohomologyCast (topSSet (ComplexProjBundle F E))
        (by omega : 2 * (n + 1 - i.castSucc.1) + 2 * i.castSucc.1 = 2 * (n + 1))
        (intCup (topSSet (ComplexProjBundle F E))
          (intTopCohomologyMap π (2 * (n + 1 - i.castSucc.1)) (chernClassGen E eF (n + 1 - i.castSucc.1)))
          (intCupPow2 t i.castSucc.1))) = lerayHirschMap π t (n + 1) (2 * (n + 1)) coeff := by
    simp only [lerayHirschMap, LinearMap.coe_mk, AddHom.coe_mk]
    refine Finset.sum_bij (fun (i : Fin (n + 1)) _ => (⟨i, by omega⟩ : {j : Fin (n + 1) // 2 * j.1 ≤ 2 * (n + 1)}))
      (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun j _ => ⟨j.1, Finset.mem_univ _, Subtype.ext rfl⟩) (fun i _ => ?_)
    have hpos : ∃ k' : ℕ, n + 1 - i.1 = k' + 1 := ⟨n - i.1, by omega⟩
    rcases hpos with ⟨k', hk'⟩
    have hval : ∀ {a b : ℕ} (hab : a = b) (ha : 2 * a + 2 * i.1 = 2 * (n + 1)),
        intCohomologyCast (topSSet (ComplexProjBundle F E)) ha
          (intCup (topSSet (ComplexProjBundle F E)) (intTopCohomologyMap π (2 * a) (chernClassGen E eF a)) (intCupPow2 t i.1)) =
        intCohomologyCast (topSSet (ComplexProjBundle F E)) (hab ▸ ha)
          (intCup (topSSet (ComplexProjBundle F E)) (intTopCohomologyMap π (2 * b) (chernClassGen E eF b)) (intCupPow2 t i.1)) := by
      rintro _ _ rfl _; rfl
    change intCohomologyCast _ _ (intCup _ (intTopCohomologyMap π (2 * (n + 1 - i.1)) (chernClassGen E eF (n + 1 - i.1))) (intCupPow2 t i.1)) = _
    rw [hval hk']
    have hle : k' + 1 ≤ n + 1 := by omega
    simp only [chernClassGen, hle, ↓reduceDIte]
    rw [intTopCohomologyMap_cast, intCup_cast_left, intCohomologyCast_comp]
    have hidx : (⟨⟨n - k', by omega⟩, by omega⟩ : {j : Fin (n + 1) // 2 * j.1 ≤ 2 * (n + 1)}) = ⟨i, by omega⟩ :=
      Subtype.ext (Fin.ext (by dsimp only; omega))
    have heq_coeff : ∀ {j₁ j₂ : {j : Fin (n + 1) // 2 * j.1 ≤ 2 * (n + 1)}} (hj : j₁ = j₂)
        (h1 : (2 * (n + 1) - 2 * j₁.1.1) + 2 * i.1 = 2 * (n + 1)),
        intCohomologyCast (topSSet (ComplexProjBundle F E)) h1
          (intCup (topSSet (ComplexProjBundle F E)) (intTopCohomologyMap π _ (coeff j₁)) (intCupPow2 t i.1)) =
        intCohomologyCast (topSSet (ComplexProjBundle F E)) (hj ▸ h1)
          (intCup (topSSet (ComplexProjBundle F E)) (intTopCohomologyMap π _ (coeff j₂)) (intCupPow2 t i.1)) := by
      rintro _ _ rfl _; rfl
    exact heq_coeff hidx _
  rw [hhead, hlast, happly, neg_add_cancel]

/-- **Uniqueness of Chern Classes:** any sequence `c` with `c 0 = 1`, `c k = 0` (`k > n + 1`),
and `chernPolyEval π t_E (n + 1) c = 0` equals `chernClassGen E eF`. -/
theorem chernClassGen_eq_of_relation {B F : Type} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    (E : B → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [FiberBundle F E] [VectorBundle ℂ F E] [VectorBundle ℝ F E]
    {n : ℕ} (eF : F ≃L[ℂ] (Fin (n + 1) → ℂ))
    (c : ∀ k : ℕ, IntTopCohomology B (2 * k))
    (hc0 : c 0 = intCohomologyOne (topSSet B))
    (hcgt : ∀ k, n + 1 < k → c k = 0)
    (hrel : chernPolyEval (projBundleProj F E) (projBundleClass E eF) (n + 1) c = 0) (k : ℕ) :
    c k = chernClassGen E eF k := by
  cases k with
  | zero => exact hc0
  | succ k' =>
    by_cases hle : k' + 1 ≤ n + 1
    · let π := projBundleProj F E; let t := projBundleClass E eF
      let d : LerayHirschDom B (n + 1) (2 * (n + 1)) := fun j =>
        intCohomologyCast (topSSet B) (by omega : 2 * (n + 1 - j.1.1) = 2 * (n + 1) - 2 * j.1.1) (c (n + 1 - j.1.1))
      have hd_eq : lerayHirschMap π t (n + 1) (2 * (n + 1)) d = -intCupPow2 t (n + 1) := by
        apply eq_neg_of_add_eq_zero_left
        rw [← hrel, chernPolyEval, Fin.sum_univ_castSucc]; congr 1
        · simp only [lerayHirschMap, LinearMap.coe_mk, AddHom.coe_mk]
          refine Finset.sum_bij (fun (j : {j : Fin (n + 1) // 2 * j.1 ≤ 2 * (n + 1)}) _ => j.1)
            (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => Subtype.ext h)
            (fun i _ => ⟨⟨i, by omega⟩, Finset.mem_univ _, rfl⟩) (fun j _ => ?_)
          dsimp only [d]; rw [intTopCohomologyMap_cast, intCup_cast_left, intCohomologyCast_comp]; rfl
        · have h0 : ∀ {a : ℕ} (ha : a = 0),
              intCupPow2 t (n + 1) =
                intCohomologyCast (topSSet (ComplexProjBundle F E)) (by omega : 2 * a + 2 * (n + 1) = 2 * (n + 1))
                  (intCup (topSSet (ComplexProjBundle F E)) (intTopCohomologyMap π (2 * a) (c a)) (intCupPow2 t (n + 1))) := by
            rintro _ rfl; rw [hc0, intTopCohomologyMap_one, intCup_one_left]
          exact h0 (Nat.sub_self (n + 1))
      have hd_sol : d = (lerayHirschEquiv E eF (2 * (n + 1))).symm (-intCupPow2 t (n + 1)) :=
        (lerayHirschEquiv E eF (2 * (n + 1))).injective (hd_eq.trans ((lerayHirschEquiv E eF (2 * (n + 1))).apply_symm_apply _).symm)
      simp only [chernClassGen, hle, ↓reduceDIte]
      rw [← hd_sol]; dsimp only [d]; rw [intCohomologyCast_comp]
      have hidx : n + 1 - (n - k') = k' + 1 := by omega
      have harg : ∀ {a b : ℕ} (hab : a = b),
          c b = intCohomologyCast (topSSet B) (congrArg (2 * ·) hab) (c a) := by rintro _ _ rfl; rfl
      exact harg hidx
    · rw [hcgt (k' + 1) (by omega), chernClassGen_gt E eF (by omega)]

/-! ### 3. Naturality under Fiberwise `ℂ`-Linear Bundle Isomorphisms -/

/-- Continuous map `ℙ(E') → ℙ(E)` induced by a fiberwise `ℂ`-linear isomorphism `(f, φ, ψ)`. -/
def projBundleMap {B B' F F' : Type} [TopologicalSpace B] [TopologicalSpace B']
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedAddCommGroup F'] [NormedSpace ℂ F']
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)]
    {E' : B' → Type} [TopologicalSpace (Bundle.TotalSpace F' E')] [∀ b, AddCommGroup (E' b)] [∀ b, Module ℂ (E' b)]
    (f : C(B', B)) (φ : C(Bundle.TotalSpace F' E', Bundle.TotalSpace F E))
    (ψ : ∀ b' : B', E' b' ≃ₗ[ℂ] E (f b'))
    (hφ_eq : ∀ (b' : B') (v : E' b'), φ (Bundle.TotalSpace.mk' F' b' v) = Bundle.TotalSpace.mk' F (f b') (ψ b' v)) :
    C(ComplexProjBundle F' E', ComplexProjBundle F E) where
  toFun := Quotient.lift (fun p => Quotient.mk (complexProjBundleSetoid F E) ⟨φ p.1, by
      change (φ (Bundle.TotalSpace.mk' F' p.1.1 p.1.2)).2 ≠ 0
      rw [hφ_eq]; exact (ψ p.1.1).map_ne_zero_iff.mpr p.2⟩)
    fun p q ⟨c, hc⟩ => Quotient.sound ⟨c, by
      have h3 : φ (Bundle.TotalSpace.mk' F' p.1.1 ((c : ℂ) • p.1.2)) = φ q.1 := congrArg φ hc
      rw [hφ_eq, map_smul] at h3
      change Bundle.TotalSpace.mk' F (φ p.1).1 ((c : ℂ) • (φ p.1).2) = φ q.1
      rw [← h3, show φ p.1 = Bundle.TotalSpace.mk' F (f p.1.1) (ψ p.1.1 p.1.2) from hφ_eq p.1.1 p.1.2]⟩
  continuous_toFun := (continuous_quotient_mk'.comp ((φ.continuous.comp continuous_subtype_val).subtype_mk _)).quotient_lift _

/-- Naturality of the hyperplane class `projBundleClass` under fiberwise `ℂ`-linear bundle isomorphisms. -/
theorem projBundleClass_pullback {B B' F F' : Type} [TopologicalSpace B] [TopologicalSpace B']
    [CompactSpace B] [CompactSpace B']
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [NormedAddCommGroup F'] [NormedSpace ℂ F'] [NormedSpace ℝ F'] [IsScalarTower ℝ ℂ F']
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [FiberBundle F E] [VectorBundle ℂ F E] [VectorBundle ℝ F E]
    {E' : B' → Type} [TopologicalSpace (Bundle.TotalSpace F' E')] [∀ b, TopologicalSpace (E' b)]
    [∀ b, AddCommGroup (E' b)] [∀ b, Module ℂ (E' b)] [∀ b, Module ℝ (E' b)] [∀ b, IsScalarTower ℝ ℂ (E' b)]
    [FiberBundle F' E'] [VectorBundle ℂ F' E'] [VectorBundle ℝ F' E']
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ)) (eF' : F' ≃L[ℂ] (Fin r → ℂ))
    (f : C(B', B)) (φ : C(Bundle.TotalSpace F' E', Bundle.TotalSpace F E))
    (ψ : ∀ b' : B', E' b' ≃ₗ[ℂ] E (f b'))
    (hφ_eq : ∀ (b' : B') (v : E' b'), φ (Bundle.TotalSpace.mk' F' b' v) = Bundle.TotalSpace.mk' F (f b') (ψ b' v)) :
    intTopCohomologyMap (projBundleMap f φ ψ hφ_eq) 2 (projBundleClass E eF) = projBundleClass E' eF' := by
  let _ := compactSpace_complexProjBundle (E := E) eF
  let _ := compactSpace_complexProjBundle (E := E') eF'
  let _ := instFiberBundleTautLine E eF
  let _ := instVectorBundleComplexTautLine E eF
  let _ := instVectorBundleRealTautLine E eF
  let _ := instFiberBundleTautLine E' eF'
  let _ := instVectorBundleComplexTautLine E' eF'
  let _ := instVectorBundleRealTautLine E' eF'
  let fℙ := projBundleMap f φ ψ hφ_eq
  have hfℙ_proj : ∀ ℓ', projBundleProj F E (fℙ ℓ') = f (projBundleProj F' E' ℓ') := fun ℓ' =>
    Quotient.inductionOn' ℓ' fun p => congrArg Bundle.TotalSpace.proj (hφ_eq p.1.1 p.1.2)
  have hmk_tr : ∀ {b₁ b₂ : B} (hb : b₁ = b₂) (v : E b₁),
      Bundle.TotalSpace.mk' F b₂ (hb ▸ v) = Bundle.TotalSpace.mk' F b₁ v := by rintro _ _ rfl _; rfl
  have hadd_tr : ∀ {b₁ b₂ : B} (hb : b₁ = b₂) (v w : E b₁),
      hb ▸ (v + w) = (hb ▸ v) + (hb ▸ w) := by rintro _ _ rfl _ _; rfl
  have hsmul_tr : ∀ {b₁ b₂ : B} (hb : b₁ = b₂) (c : ℂ) (v : E b₁),
      hb ▸ (c • v) = c • (hb ▸ v) := by rintro _ _ rfl _ _; rfl
  have hcast_eq : ∀ {b₁ b₂ : B} (hb : b₁ = b₂) (v : E b₁), hb.symm ▸ (hb ▸ v) = v := by rintro _ _ rfl _; rfl
  have hcast_eq' : ∀ {b₁ b₂ : B} (hb : b₁ = b₂) (v : E b₂), hb ▸ (hb.symm ▸ v) = v := by rintro _ _ rfl _; rfl
  have hmem : ∀ (ℓ' : ComplexProjBundle F' E') (v : E' (projBundleProj F' E' ℓ')),
      v ∈ tautLineSubmodule F' E' ℓ' →
      ((hfℙ_proj ℓ').symm ▸ ψ (projBundleProj F' E' ℓ') v : E (projBundleProj F E (fℙ ℓ'))) ∈ tautLineSubmodule F E (fℙ ℓ') := by
    intro ℓ' v ⟨p, c, hp, hvc⟩
    refine ⟨⟨φ p.1, by change (φ (Bundle.TotalSpace.mk' F' p.1.1 p.1.2)).2 ≠ 0; rw [hφ_eq]; exact (ψ p.1.1).map_ne_zero_iff.mpr p.2⟩,
      c, by rw [← hp]; rfl, ?_⟩
    have h1 : φ (Bundle.TotalSpace.mk' F' p.1.1 (c • p.1.2)) = Bundle.TotalSpace.mk' F (f (projBundleProj F' E' ℓ')) (ψ (projBundleProj F' E' ℓ') v) := by
      rw [hvc, hφ_eq]
    have h2 : Bundle.TotalSpace.mk' F (φ p.1).1 (c • (φ p.1).2) = φ (Bundle.TotalSpace.mk' F' p.1.1 (c • p.1.2)) := by
      rw [hφ_eq, hφ_eq, map_smul]
    rw [h2, h1, hmk_tr]
  have hmem_inv : ∀ (ℓ' : ComplexProjBundle F' E') (w : E (projBundleProj F E (fℙ ℓ'))),
      w ∈ tautLineSubmodule F E (fℙ ℓ') →
      (ψ (projBundleProj F' E' ℓ')).symm ((hfℙ_proj ℓ') ▸ w) ∈ tautLineSubmodule F' E' ℓ' := by
    intro ℓ' w hw
    refine Quotient.inductionOn' ℓ' (fun p => by
      intro w ⟨q, c, hq, hwc⟩
      rcases Quotient.exact hq with ⟨u, hu⟩
      have hpr : projBundleProj F E (fℙ (Quotient.mk (complexProjBundleSetoid F' E') p)) = f p.1.1 :=
        congrArg Bundle.TotalSpace.proj (hφ_eq p.1.1 p.1.2)
      refine ⟨p, c * (u : ℂ)⁻¹, rfl, ?_⟩
      have hq1 : Bundle.TotalSpace.mk' F q.1.1 ((u : ℂ) • q.1.2) = Bundle.TotalSpace.mk' F (f p.1.1) (ψ p.1.1 p.1.2) :=
        hu.trans (hφ_eq p.1.1 p.1.2)
      have hqp : q.1.1 = f p.1.1 := congrArg Bundle.TotalSpace.proj hq1
      have hwc' : Bundle.TotalSpace.mk' F q.1.1 (c • q.1.2) = Bundle.TotalSpace.mk' F (f p.1.1) (hpr ▸ w) :=
        hwc.trans (hmk_tr hpr w).symm
      have hscale : Bundle.TotalSpace.mk' F (f p.1.1) ((c * (u : ℂ)⁻¹) • ψ p.1.1 p.1.2) =
          Bundle.TotalSpace.mk' F (f p.1.1) (hpr ▸ w) := by
        have hq_eq : hqp ▸ ((u : ℂ) • q.1.2) = ψ p.1.1 p.1.2 :=
          eq_of_heq (Bundle.TotalSpace.ext_iff.mp ((hmk_tr hqp ((u : ℂ) • q.1.2)).trans hq1)).2
        have hsmul_q : Bundle.TotalSpace.mk' F (f p.1.1) ((c * (u : ℂ)⁻¹) • (hqp ▸ ((u : ℂ) • q.1.2))) =
            Bundle.TotalSpace.mk' F q.1.1 (((c * (u : ℂ)⁻¹) * (u : ℂ)) • q.1.2) := by
          rw [← hsmul_tr hqp, hmk_tr hqp, smul_smul]
        rw [← hq_eq, hsmul_q, mul_assoc, inv_mul_cancel₀ u.ne_zero, mul_one]; exact hwc'
      have hval : (c * (u : ℂ)⁻¹) • ψ p.1.1 p.1.2 = hpr ▸ w :=
        eq_of_heq (Bundle.TotalSpace.ext_iff.mp hscale).2
      have hval' : (c * (u : ℂ)⁻¹) • p.1.2 = (ψ p.1.1).symm (hpr ▸ w) := by
        rw [← hval, ← map_smul, LinearEquiv.symm_apply_apply]
      change Bundle.TotalSpace.mk' F' p.1.1 _ = Bundle.TotalSpace.mk' F' p.1.1 _
      rw [hval']; rfl) w hw
  let ψL : ∀ ℓ' : ComplexProjBundle F' E', TautLineBundle F' E' ℓ' ≃ₗ[ℂ] TautLineBundle F E (fℙ ℓ') := fun ℓ' =>
    { toFun := fun v => ⟨(hfℙ_proj ℓ').symm ▸ ψ (projBundleProj F' E' ℓ') v.1, hmem ℓ' v.1 v.2⟩
      invFun := fun w => ⟨(ψ (projBundleProj F' E' ℓ')).symm ((hfℙ_proj ℓ') ▸ w.1), hmem_inv ℓ' w.1 w.2⟩
      left_inv := fun v => Subtype.ext (by
        change (ψ _).symm ((hfℙ_proj ℓ') ▸ ((hfℙ_proj ℓ').symm ▸ ψ _ v.1)) = v.1
        rw [hcast_eq', (ψ _).symm_apply_apply])
      right_inv := fun w => Subtype.ext (by
        change (hfℙ_proj ℓ').symm ▸ ψ _ ((ψ _).symm ((hfℙ_proj ℓ') ▸ w.1)) = w.1
        rw [(ψ _).apply_symm_apply, hcast_eq])
      map_add' := fun v₁ v₂ => Subtype.ext (by
        change (hfℙ_proj ℓ').symm ▸ ψ _ (v₁.1 + v₂.1) = _
        rw [map_add, hadd_tr]; rfl)
      map_smul' := fun c v => Subtype.ext (by
        change (hfℙ_proj ℓ').symm ▸ ψ _ (c • v.1) = _
        rw [map_smul, hsmul_tr]; rfl) }
  let φL_fn : Bundle.TotalSpace ℂ (TautLineBundle F' E') → Bundle.TotalSpace ℂ (TautLineBundle F E) :=
    fun x => Bundle.TotalSpace.mk' ℂ (fℙ x.1) (ψL x.1 x.2)
  have hφL_cont : Continuous φL_fn := by
    refine continuous_induced_rng.mpr ?_
    have hcomp : tautLineEmbed F E ∘ φL_fn = fun x => (fℙ x.1, φ (tautLineEmbed F' E' x).2) := by
      funext ⟨ℓ', v⟩
      refine Prod.ext rfl ?_
      change Bundle.TotalSpace.mk' F (projBundleProj F E (fℙ ℓ')) ((hfℙ_proj ℓ').symm ▸ ψ (projBundleProj F' E' ℓ') v.1) =
        φ (Bundle.TotalSpace.mk' F' (projBundleProj F' E' ℓ') v.1)
      rw [hφ_eq, hmk_tr]
    have he' : Continuous (tautLineEmbed F' E') := continuous_induced_dom
    change Continuous (tautLineEmbed F E ∘ φL_fn)
    rw [hcomp]
    exact (fℙ.continuous.comp (continuous_fst.comp he')).prodMk (φ.continuous.comp (continuous_snd.comp he'))
  have heul := complexEulerClassGen_pullback
    (E := TautLineBundle F E) (E' := TautLineBundle F' E')
    (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
    fℙ ⟨φL_fn, hφL_cont⟩ ψL (fun _ _ => rfl)
  change intTopCohomologyMap fℙ 2
      (-complexEulerClassGen (TautLineBundle F E) (r := 1) (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm) =
    -complexEulerClassGen (TautLineBundle F' E') (r := 1) (ContinuousLinearEquiv.funUnique (Fin 1) ℂ ℂ).symm
  rw [map_neg, heul]

/-- **Naturality of Integral Chern Classes:** under any fiberwise `ℂ`-linear bundle isomorphism
`(f, φ, ψ)` covering `f : B' → B`, `f^* c_k(E) = c_k(E')`. -/
theorem chernClassGen_pullback {B B' F F' : Type} [TopologicalSpace B] [TopologicalSpace B']
    [CompactSpace B] [CompactSpace B']
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    [NormedAddCommGroup F'] [NormedSpace ℂ F'] [NormedSpace ℝ F'] [IsScalarTower ℝ ℂ F']
    {E : B → Type} [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [FiberBundle F E] [VectorBundle ℂ F E] [VectorBundle ℝ F E]
    {E' : B' → Type} [TopologicalSpace (Bundle.TotalSpace F' E')] [∀ b, TopologicalSpace (E' b)]
    [∀ b, AddCommGroup (E' b)] [∀ b, Module ℂ (E' b)] [∀ b, Module ℝ (E' b)] [∀ b, IsScalarTower ℝ ℂ (E' b)]
    [FiberBundle F' E'] [VectorBundle ℂ F' E'] [VectorBundle ℝ F' E']
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ)) (eF' : F' ≃L[ℂ] (Fin r → ℂ))
    (f : C(B', B)) (φ : C(Bundle.TotalSpace F' E', Bundle.TotalSpace F E))
    (ψ : ∀ b' : B', E' b' ≃ₗ[ℂ] E (f b'))
    (hφ_eq : ∀ (b' : B') (v : E' b'), φ (Bundle.TotalSpace.mk' F' b' v) = Bundle.TotalSpace.mk' F (f b') (ψ b' v))
    (k : ℕ) :
    intTopCohomologyMap f (2 * k) (chernClassGen E eF k) = chernClassGen E' eF' k := by
  cases r with
  | zero =>
    cases k with
    | zero => exact intTopCohomologyMap_one f
    | succ k' => rw [chernClassGen_gt E eF (Nat.zero_lt_succ k'), map_zero, chernClassGen_gt E' eF' (Nat.zero_lt_succ k')]
  | succ n =>
    refine chernClassGen_eq_of_relation E' eF' (fun j => intTopCohomologyMap f (2 * j) (chernClassGen E eF j))
      (intTopCohomologyMap_one f)
      (fun j hj => by rw [chernClassGen_gt E eF hj, map_zero]) ?_ k
    have hcomm : ∀ ℓ', projBundleProj F E (projBundleMap f φ ψ hφ_eq ℓ') = f (projBundleProj F' E' ℓ') :=
      fun ℓ' => Quotient.inductionOn' ℓ' fun p => congrArg Bundle.TotalSpace.proj (hφ_eq p.1.1 p.1.2)
    rw [← chernPolyEval_pullback (projBundleProj F E) (projBundleProj F' E') f (projBundleMap f φ ψ hφ_eq) hcomm
      (projBundleClass E eF) (projBundleClass E' eF') (projBundleClass_pullback eF eF' f φ ψ hφ_eq) (n + 1),
      chernClassGen_relation E eF, map_zero]

/-- Positive Chern classes vanish on any complex vector bundle over `PUnit`. -/
theorem chernClassGen_punit {F : Type}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    (E : PUnit.{1} → Type) [TopologicalSpace (Bundle.TotalSpace F E)] [∀ b, TopologicalSpace (E b)]
    [∀ b, AddCommGroup (E b)] [∀ b, Module ℂ (E b)] [∀ b, Module ℝ (E b)] [∀ b, IsScalarTower ℝ ℂ (E b)]
    [FiberBundle F E] [VectorBundle ℂ F E] [VectorBundle ℝ F E]
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ)) {k : ℕ} (hk : 1 ≤ k) :
    chernClassGen E eF k = 0 := by
  have := intPUnitCohomology_pos_subsingleton (2 * k) (by omega)
  exact Subsingleton.elim _ 0

/-- Positive Chern classes vanish on any trivial complex vector bundle `B × F → B`. -/
theorem chernClassGen_triv {B F : Type} [TopologicalSpace B] [CompactSpace B]
    [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F] [IsScalarTower ℝ ℂ F]
    {r : ℕ} (eF : F ≃L[ℂ] (Fin r → ℂ)) {k : ℕ} (hk : 1 ≤ k) :
    chernClassGen (Bundle.Trivial B F) eF k = 0 := by
  let f : C(B, PUnit.{1}) := ⟨fun _ => PUnit.unit, continuous_const⟩
  let φ : C(Bundle.TotalSpace F (Bundle.Trivial B F), Bundle.TotalSpace F (Bundle.Trivial PUnit.{1} F)) :=
    ⟨fun x => Bundle.TotalSpace.mk' F PUnit.unit x.2,
      (Bundle.Trivial.trivialization B F).continuousOn_toFun.comp_continuous continuous_id (fun _ => trivial)
        |> fun h => (Bundle.Trivial.trivialization PUnit.{1} F).continuousOn_invFun.comp_continuous
          (continuous_const.prodMk (continuous_snd.comp h)) (fun _ => by simp)⟩
  have h := chernClassGen_pullback (E := Bundle.Trivial PUnit.{1} F) (E' := Bundle.Trivial B F)
    eF eF f φ (fun _ => LinearEquiv.refl ℂ F) (fun _ _ => rfl) k
  rw [← h, chernClassGen_punit (Bundle.Trivial PUnit.{1} F) eF hk, map_zero]

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
