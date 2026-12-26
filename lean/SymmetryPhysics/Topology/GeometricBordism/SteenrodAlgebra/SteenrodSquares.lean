/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodCupI

/-!
# Simplicial Mod-2 Cup Product Commutativity and Steenrod Squares `Sq^k`

Using Steenrod's simplicial cup-`i` products and their fundamental coboundary identity from
`SteenrodCupI`, this module constructs:
- the simplicial cup product `cohomologyCup : H^p(S) →ₗ[ZMod 2] H^q(S) →ₗ[ZMod 2] H^{p+q}(S)`,
- naturality and graded commutativity of the mod-2 simplicial cup product (via `cupI 1`),
- the simplicial Steenrod squares `sq S n k : H^n(S; ZMod 2) →ₗ[ZMod 2] H^{n+k}(S; ZMod 2)`
  satisfying well-definedness, `ZMod 2`-linearity, naturality, `Sq^0 = id`,
  `Sq^n x = x ⌣ x`, and `Sq^k = 0` for `k > n`,
- a simplicial Δ-set sanity check `rp2Delta` (5-simplex Δ-set model of `ℝℙ²`) witnessing
  `Sq^1 x = x ⌣ x ≠ 0`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares

open SymmetryPhysics.Topology.GeometricBordism.SimplicialOrderFaces
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI

universe u v

/-! ## Degree Transport and Cup Product on Mod-2 Cohomology -/

/-- Degree-transport linear equivalence on cohomology along an equality `m = n`. -/
def cohomologyCast {S : SimplicialFaceComplex.{u}} {m n : ℕ} (h : m = n) :
    Cohomology S m ≃ₗ[ZMod 2] Cohomology S n := by
  subst h; exact LinearEquiv.refl (ZMod 2) _

@[simp]
lemma cohomologyCast_rfl {S : SimplicialFaceComplex.{u}} {n : ℕ} (x : Cohomology S n) :
    cohomologyCast rfl x = x := rfl

lemma cohomologyCast_trans {S : SimplicialFaceComplex.{u}} {m n k : ℕ}
    (h₁ : m = n) (h₂ : n = k) (x : Cohomology S m) :
    cohomologyCast h₂ (cohomologyCast h₁ x) = cohomologyCast (h₁.trans h₂) x := by
  subst h₁; subst h₂; rfl

lemma cohomologyMap_cast {S : SimplicialFaceComplex.{u}} {T : SimplicialFaceComplex.{v}}
    (φ : SimplicialMap S T) {m n : ℕ} (h : m = n) (x : Cohomology T m) :
    cohomologyMap φ n (cohomologyCast h x) = cohomologyCast h (cohomologyMap φ m x) := by
  subst h; rfl

lemma cupIAt_zero_cocycle (S : SimplicialFaceComplex.{u}) {p q : ℕ}
    (a : Cochain S p) (b : Cochain S q)
    (ha : coboundary S p a = 0) (hb : coboundary S q b = 0) :
    coboundary S (p + q) (cupIAt S p q 0 (p + q) a b) = 0 := by
  rw [coboundary_cupIAt_zero, ha, hb, cupIAt_zero_left, cupIAt_zero_right, add_zero]

/-- The cup product on mod-2 cohomology `H^p(S) × H^q(S) → H^{p+q}(S)`. -/
def cohomologyCup (S : SimplicialFaceComplex.{u}) (p q : ℕ) :
    Cohomology S p →ₗ[ZMod 2] Cohomology S q →ₗ[ZMod 2] Cohomology S (p + q) :=
  Submodule.liftQ (CoboundaryInCocycle S p)
    { toFun := fun a =>
        Submodule.liftQ (CoboundaryInCocycle S q)
          { toFun := fun b =>
              cohomologyClass (cupIAt S p q 0 (p + q) a.1 b.1)
                (cupIAt_zero_cocycle S a.1 b.1 a.2 b.2)
            map_add' := fun b₁ b₂ => by
              simp only [Submodule.coe_add, cupIAt_add_right]; rfl
            map_smul' := fun r b => by
              simp only [SetLike.val_smul, cupIAt_smul_right, RingHom.id_apply]; rfl }
          (by
            intro b hb
            rw [LinearMap.mem_ker]
            change cohomologyClass (cupIAt S p q 0 (p + q) a.1 b.1) _ = 0
            rw [cohomologyClass_eq_zero_iff]
            cases q with
            | zero =>
              change b.1 = 0 at hb
              rw [hb, cupIAt_zero_right]; exact Submodule.zero_mem _
            | succ q' =>
              rcases hb with ⟨c, hc⟩
              refine ⟨cupIAt S p q' 0 (p + q') a.1 c, ?_⟩
              have ha0 : coboundary S p a.1 = 0 := a.2
              have hcb := coboundary_cupIAt_zero S p q' (p + q') a.1 c
              rw [ha0, cupIAt_zero_left, zero_add, hc] at hcb
              exact hcb)
      map_add' := fun a₁ a₂ => by
        ext ⟨b, hb⟩
        simp only [Submodule.coe_add, cupIAt_add_left]; rfl
      map_smul' := fun r a => by
        ext ⟨b, hb⟩
        simp only [SetLike.val_smul, cupIAt_smul_left, RingHom.id_apply]; rfl }
    (by
      intro a ha
      rw [LinearMap.mem_ker]
      ext ⟨b, hb⟩
      change cohomologyClass (cupIAt S p q 0 (p + q) a.1 b) _ = 0
      rw [cohomologyClass_eq_zero_iff]
      cases p with
      | zero =>
        change a.1 = 0 at ha
        rw [ha, cupIAt_zero_left]; exact Submodule.zero_mem _
      | succ p' =>
        rcases ha with ⟨c, hc⟩
        have hb0 : coboundary S q b = 0 := hb
        have hcb : coboundary S (p' + q) (cupIAt S p' q 0 (p' + q) c b) =
            cupIAt S (p' + 1) q 0 (p' + q + 1) a.1 b := by
          have h := coboundary_cupIAt_zero S p' q (p' + q) c b
          rw [hc, hb0, cupIAt_zero_right, add_zero] at h
          exact h
        have hmem : ∀ (k : ℕ) (hk : p' + q + 1 = k),
            cupIAt S (p' + 1) q 0 k a.1 b ∈ Coboundary S k := by
          rintro _ rfl
          exact ⟨cupIAt S p' q 0 (p' + q) c b, hcb⟩
        exact hmem (p' + 1 + q) (by omega))

@[simp]
lemma cohomologyCup_class (S : SimplicialFaceComplex.{u}) {p q : ℕ}
    (a : Cochain S p) (b : Cochain S q)
    (ha : coboundary S p a = 0) (hb : coboundary S q b = 0) :
    cohomologyCup S p q (cohomologyClass a ha) (cohomologyClass b hb) =
      cohomologyClass (cupIAt S p q 0 (p + q) a b) (cupIAt_zero_cocycle S a b ha hb) :=
  rfl

/-- Naturality of the cup product under simplicial maps. -/
theorem cohomologyCup_natural {S : SimplicialFaceComplex.{u}} {T : SimplicialFaceComplex.{v}}
    (φ : SimplicialMap S T) (p q : ℕ) (x : Cohomology T p) (y : Cohomology T q) :
    cohomologyMap φ (p + q) (cohomologyCup T p q x y) =
      cohomologyCup S p q (cohomologyMap φ p x) (cohomologyMap φ q y) := by
  refine Submodule.Quotient.induction_on _ x fun ⟨a, ha⟩ => ?_
  refine Submodule.Quotient.induction_on _ y fun ⟨b, hb⟩ => ?_
  change cohomologyClass (pullback φ (p + q) (cupIAt T p q 0 (p + q) a b)) _ =
    cohomologyClass (cupIAt S p q 0 (p + q) (pullback φ p a) (pullback φ q b)) _
  simp only [pullback_cupIAt]

/-- Graded commutativity of the mod-2 cup product on cohomology, deduced directly from `cupI 1`. -/
theorem cohomologyCup_comm (S : SimplicialFaceComplex.{u}) (p q : ℕ)
    (x : Cohomology S p) (y : Cohomology S q) :
    cohomologyCup S p q x y = cohomologyCast (add_comm q p) (cohomologyCup S q p y x) := by
  refine Submodule.Quotient.induction_on _ x fun ⟨a, ha⟩ => ?_
  refine Submodule.Quotient.induction_on _ y fun ⟨b, hb⟩ => ?_
  have ha0 : coboundary S p a = 0 := ha
  have hb0 : coboundary S q b = 0 := hb
  have hcast :
      cohomologyCast (add_comm q p) (cohomologyCup S q p (cohomologyClass b hb0) (cohomologyClass a ha0)) =
        cohomologyClass (cupIAt S q p 0 (p + q) b a)
          (by rw [coboundary_cupIAt_zero, hb0, ha0, cupIAt_zero_left, cupIAt_zero_right, add_zero]) := by
    have : ∀ (k : ℕ) (hk : q + p = k),
        cohomologyCast hk (cohomologyClass (cupIAt S q p 0 (q + p) b a) (cupIAt_zero_cocycle S b a hb0 ha0)) =
          cohomologyClass (cupIAt S q p 0 k b a)
            (by rw [coboundary_cupIAt_zero, hb0, ha0, cupIAt_zero_left, cupIAt_zero_right, add_zero]) := by
      rintro _ rfl; rfl
    exact this (p + q) (add_comm q p)
  change cohomologyCup S p q (cohomologyClass a ha0) (cohomologyClass b hb0) =
    cohomologyCast (add_comm q p) (cohomologyCup S q p (cohomologyClass b hb0) (cohomologyClass a ha0))
  rw [cohomologyCup_class, hcast, cohomologyClass_eq_iff]
  cases hm : p + q with
  | zero =>
    have hp : p = 0 := by omega
    have hq : q = 0 := by omega
    subst hp; subst hq
    change cupIAt S 0 0 0 0 a b + cupIAt S 0 0 0 0 b a = 0
    funext σ
    simp only [Pi.add_apply, Pi.zero_apply, cupIAt]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun U hU => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    have hUe : U = Finset.univ := Finset.eq_univ_of_card U (by simpa using hU)
    subst hUe
    rw [cupASet_univ, cupBSet_univ, mul_comm (evalFace S b _ σ), zmod2_add_self]
  | succ m =>
    have h1 := coboundary_cupIAt_succ S p q 0 m a b
    rw [ha0, hb0, cupIAt_zero_left, cupIAt_zero_right, zero_add, zero_add, zero_add] at h1
    exact ⟨cupIAt S p q 1 m a b, h1⟩

/-- Same-degree commutativity of the mod-2 cup product (cast-free). -/
theorem cohomologyCup_comm_same (S : SimplicialFaceComplex.{u}) (n : ℕ)
    (x y : Cohomology S n) :
    cohomologyCup S n n x y = cohomologyCup S n n y x :=
  cohomologyCup_comm S n n x y

/-! ## Simplicial Steenrod Squares `Sq^k` -/

lemma cupIAt_self_cocycle (S : SimplicialFaceComplex.{u}) (n i m : ℕ)
    (a : Cochain S n) (ha : coboundary S n a = 0) :
    coboundary S m (cupIAt S n n i m a a) = 0 := by
  cases i with
  | zero =>
    rw [coboundary_cupIAt_zero, ha, cupIAt_zero_left, cupIAt_zero_right, add_zero]
  | succ i' =>
    rw [coboundary_cupIAt_succ, ha, cupIAt_zero_left, cupIAt_zero_right, zero_add, zero_add]
    funext σ; exact zmod2_add_self _

lemma cupIAt_symm_mem_coboundary (S : SimplicialFaceComplex.{u}) (n i k : ℕ)
    (a b : Cochain S n) (ha : coboundary S n a = 0) (hb : coboundary S n b = 0) :
    cupIAt S n n i (n + k) a b + cupIAt S n n i (n + k) b a ∈ Coboundary S (n + k) := by
  cases hnk : n + k with
  | zero =>
    have hn : n = 0 := by omega
    subst hn
    change cupIAt S 0 0 i 0 a b + cupIAt S 0 0 i 0 b a = 0
    funext σ
    simp only [Pi.add_apply, Pi.zero_apply, cupIAt]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun U hU => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    have hle : U.card ≤ 1 := by simpa using Finset.card_le_univ U
    have hUe : U = Finset.univ := Finset.eq_univ_of_card U (by simp; omega)
    subst hUe
    rw [cupASet_univ, cupBSet_univ, mul_comm (evalFace S b _ σ), zmod2_add_self]
  | succ m =>
    have h1 := coboundary_cupIAt_succ S n n i m a b
    rw [ha, hb, cupIAt_zero_left, cupIAt_zero_right, zero_add, zero_add] at h1
    exact ⟨cupIAt S n n (i + 1) m a b, h1⟩

lemma cupIAt_coboundary_self_mem (S : SimplicialFaceComplex.{u}) (n' i k : ℕ)
    (c : Cochain S n') :
    cupIAt S (n' + 1) (n' + 1) i (n' + 1 + k) (coboundary S n' c) (coboundary S n' c) ∈
      Coboundary S (n' + 1 + k) := by
  have hmem : ∀ (m : ℕ),
      cupIAt S (n' + 1) (n' + 1) i (m + 1) (coboundary S n' c) (coboundary S n' c) ∈
        Coboundary S (m + 1) := by
    intro m
    cases i with
    | zero =>
      refine ⟨cupIAt S n' (n' + 1) 0 m c (coboundary S n' c), ?_⟩
      rw [coboundary_cupIAt_zero, coboundary_coboundary, cupIAt_zero_right, add_zero]
    | succ i' =>
      refine ⟨cupIAt S n' (n' + 1) (i' + 1) m c (coboundary S n' c) +
        cupIAt S n' n' i' m c c, ?_⟩
      rw [map_add, coboundary_cupIAt_succ, coboundary_coboundary, cupIAt_zero_right, add_zero]
      have hcc : coboundary S m (cupIAt S n' n' i' m c c) =
          cupIAt S (n' + 1) n' i' (m + 1) (coboundary S n' c) c +
            cupIAt S n' (n' + 1) i' (m + 1) c (coboundary S n' c) := by
        cases i' with
        | zero => exact coboundary_cupIAt_zero S n' n' m c c
        | succ i'' =>
          rw [coboundary_cupIAt_succ]
          funext σ; simp only [Pi.add_apply]
          rw [add_assoc, zmod2_add_self, add_zero]
      rw [hcc]
      funext σ; exact zmod2_cancel_triple _ _ _
  have hcast : ∀ (d : ℕ) (hd : (n' + k) + 1 = d),
      cupIAt S (n' + 1) (n' + 1) i d (coboundary S n' c) (coboundary S n' c) ∈ Coboundary S d := by
    rintro _ rfl; exact hmem (n' + k)
  exact hcast (n' + 1 + k) (by omega)

/-- The `k`-th simplicial Steenrod square `Sq^k : H^n(S; ZMod 2) →ₗ[ZMod 2] H^{n+k}(S; ZMod 2)`,
defined by `Sq^k [a] = [a ⌣_{n - k} a]` for `k ≤ n` and `0` for `k > n`. -/
def sq (S : SimplicialFaceComplex.{u}) (n k : ℕ) :
    Cohomology S n →ₗ[ZMod 2] Cohomology S (n + k) :=
  if k ≤ n then
    Submodule.liftQ (CoboundaryInCocycle S n)
      { toFun := fun a =>
          cohomologyClass (cupIAt S n n (n - k) (n + k) a.1 a.1)
            (cupIAt_self_cocycle S n (n - k) (n + k) a.1 a.2)
        map_add' := fun a b => by
          rw [← cohomologyClass_add, cohomologyClass_eq_iff]
          have hexp :
              cupIAt S n n (n - k) (n + k) (a.1 + b.1) (a.1 + b.1) +
                (cupIAt S n n (n - k) (n + k) a.1 a.1 + cupIAt S n n (n - k) (n + k) b.1 b.1) =
              cupIAt S n n (n - k) (n + k) a.1 b.1 + cupIAt S n n (n - k) (n + k) b.1 a.1 := by
            rw [cupIAt_add_left, cupIAt_add_right, cupIAt_add_right]
            funext σ; exact zmod2_cancel_quad _ _ _ _
          rw [Submodule.coe_add, hexp]
          exact cupIAt_symm_mem_coboundary S n (n - k) k a.1 b.1 a.2 b.2
        map_smul' := fun r a => by
          simp only [SetLike.val_smul, cupIAt_smul_left, cupIAt_smul_right, smul_smul,
            zmod2_mul_self, RingHom.id_apply]; rfl }
      (by
        intro a ha
        rw [LinearMap.mem_ker]
        change cohomologyClass _ _ = 0
        rw [cohomologyClass_eq_zero_iff]
        cases n with
        | zero =>
          change a.1 = 0 at ha
          rw [ha, cupIAt_zero_left]; exact Submodule.zero_mem _
        | succ n' =>
          rcases ha with ⟨c, hc⟩
          change coboundary S n' c = a.1 at hc
          rw [← hc]
          exact cupIAt_coboundary_self_mem S n' (n' + 1 - k) k c)
  else 0

lemma sq_class_of_le (S : SimplicialFaceComplex.{u}) {n k : ℕ} (hkn : k ≤ n)
    (a : Cochain S n) (ha : coboundary S n a = 0) :
    sq S n k (cohomologyClass a ha) =
      cohomologyClass (cupIAt S n n (n - k) (n + k) a a)
        (cupIAt_self_cocycle S n (n - k) (n + k) a ha) := by
  simp only [sq, if_pos hkn, cohomologyClass, Submodule.liftQ_apply, LinearMap.coe_mk,
    AddHom.coe_mk]

/-- `Sq^0 x = x` on mod-2 cohomology. -/
theorem sq_zero (S : SimplicialFaceComplex.{u}) (n : ℕ) (x : Cohomology S n) :
    sq S n 0 x = x := by
  refine Submodule.Quotient.induction_on _ x fun ⟨a, ha⟩ => ?_
  have ha0 : coboundary S n a = 0 := ha
  change sq S n 0 (cohomologyClass a ha0) = cohomologyClass a ha0
  rw [sq_class_of_le S (Nat.zero_le n) a ha0]
  have hdiag : cupIAt S n n (n - 0) (n + 0) a a = a := cupIAt_diag_self S n a
  simp only [hdiag]

/-- `Sq^n x = x ⌣ x` for `x ∈ H^n(S; ZMod 2)`. -/
theorem sq_self_eq_cup (S : SimplicialFaceComplex.{u}) (n : ℕ) (x : Cohomology S n) :
    sq S n n x = cohomologyCup S n n x x := by
  refine Submodule.Quotient.induction_on _ x fun ⟨a, ha⟩ => ?_
  have ha0 : coboundary S n a = 0 := ha
  change sq S n n (cohomologyClass a ha0) =
    cohomologyCup S n n (cohomologyClass a ha0) (cohomologyClass a ha0)
  rw [sq_class_of_le S (le_refl n) a ha0, cohomologyCup_class]
  simp only [Nat.sub_self]

/-- `Sq^k x = 0` for `k > n` on `H^n(S; ZMod 2)`. -/
theorem sq_of_gt (S : SimplicialFaceComplex.{u}) {n k : ℕ} (h : n < k) (x : Cohomology S n) :
    sq S n k x = 0 := by
  unfold sq
  rw [if_neg (not_le.mpr h), LinearMap.zero_apply]

/-- Naturality of Steenrod squares under simplicial maps: `φ^* (Sq^k x) = Sq^k (φ^* x)`. -/
theorem cohomologyMap_sq {S : SimplicialFaceComplex.{u}} {T : SimplicialFaceComplex.{v}}
    (φ : SimplicialMap S T) (n k : ℕ) (x : Cohomology T n) :
    cohomologyMap φ (n + k) (sq T n k x) = sq S n k (cohomologyMap φ n x) := by
  by_cases hkn : k ≤ n
  · refine Submodule.Quotient.induction_on _ x fun ⟨a, ha⟩ => ?_
    have ha0 : coboundary T n a = 0 := ha
    change cohomologyMap φ (n + k) (sq T n k (cohomologyClass a ha0)) =
      sq S n k (cohomologyMap φ n (cohomologyClass a ha0))
    rw [sq_class_of_le T hkn a ha0, cohomologyMap_class, cohomologyMap_class, sq_class_of_le S hkn]
    simp only [pullback_cupIAt]
  · rw [sq_of_gt T (lt_of_not_ge hkn), sq_of_gt S (lt_of_not_ge hkn), map_zero]

/-! ## Simplicial Δ-Set Sanity Check: 5-Simplex Δ-Set Model of `ℝℙ²` -/

/-- Simplex family for the minimal 5-simplex Δ-set model of `ℝℙ²`:
1 vertex, 2 edges (`0 = a`, `1 = b`), and 2 triangles (`0 = t₀`, `1 = t₁`). -/
abbrev rp2Simplex : ℕ → Type
  | 0 => Unit
  | 1 => Fin 2
  | 2 => Fin 2
  | _ + 3 => PEmpty

/-- Minimal 5-simplex Δ-set model of `ℝℙ²`: triangle `t₀` has boundary `a - b + a = 2a - b`,
and triangle `t₁` has boundary `b - b + b = b`. -/
def rp2Delta : SimplicialFaceComplex.{0} where
  simplex := rp2Simplex
  face {n} i σ :=
    match n, i, σ with
    | 0, _, _ => ()
    | 1, ⟨0, _⟩, ⟨0, _⟩ => (0 : Fin 2)
    | 1, ⟨1, _⟩, ⟨0, _⟩ => (1 : Fin 2)
    | 1, ⟨2, _⟩, ⟨0, _⟩ => (0 : Fin 2)
    | 1, ⟨_ + 3, h⟩, ⟨0, _⟩ => absurd h (by omega)
    | 1, _, ⟨1, _⟩ => (1 : Fin 2)
    | 1, _, ⟨_ + 2, h⟩ => absurd h (by omega)
    | _ + 2, _, σ => PEmpty.elim σ
  face_face {n} i j σ _ :=
    match n, σ with
    | 0, _ => rfl
    | _ + 1, σ => PEmpty.elim σ

/-- Generator 1-cocycle of `H¹(rp2Delta; ZMod 2)` evaluating to `1` on edge `a` and `0` on `b`. -/
def rp2Gen : Cochain rp2Delta 1 := fun (e : Fin 2) => if e = 0 then 1 else 0

private def rp2E0 : rp2Delta.simplex 1 := (0 : Fin 2)
private def rp2E1 : rp2Delta.simplex 1 := (1 : Fin 2)
private def rp2T0 : rp2Delta.simplex 2 := (0 : Fin 2)
private def rp2T1 : rp2Delta.simplex 2 := (1 : Fin 2)

lemma rp2Gen_cocycle : coboundary rp2Delta 1 rp2Gen = 0 := by
  funext (σ : Fin 2)
  change (∑ i : Fin 3, rp2Gen (rp2Delta.face i σ)) = 0
  rw [Fin.sum_univ_three]
  fin_cases σ <;> decide

/-- The non-zero cohomology class `[rp2Gen] ∈ H¹(rp2Delta; ZMod 2)`. -/
def rp2Class : Cohomology rp2Delta 1 := cohomologyClass rp2Gen rp2Gen_cocycle

theorem rp2Class_ne_zero : rp2Class ≠ 0 := by
  intro h
  rw [rp2Class, cohomologyClass_eq_zero_iff] at h
  rcases h with ⟨c, hc⟩
  have h0 : coboundary rp2Delta 0 c rp2E0 = 0 := by
    rw [coboundary_apply, Fin.sum_univ_two]
    exact zmod2_add_self _
  have h1 : rp2Gen rp2E0 = 1 := rfl
  rw [← hc, h0] at h1
  exact absurd h1 (by decide)

theorem rp2_sq_zero : sq rp2Delta 1 0 rp2Class = rp2Class :=
  sq_zero rp2Delta 1 rp2Class

theorem rp2_sq_one_eq_cup :
    sq rp2Delta 1 1 rp2Class = cohomologyCup rp2Delta 1 1 rp2Class rp2Class :=
  sq_self_eq_cup rp2Delta 1 rp2Class

/-- Non-triviality witness: `Sq¹ [rp2Gen] = [rp2Gen] ⌣ [rp2Gen] ≠ 0` in `H²(rp2Delta; ZMod 2)`. -/
theorem rp2_sq_one_ne_zero : sq rp2Delta 1 1 rp2Class ≠ 0 := by
  intro h
  rw [rp2Class, sq_class_of_le rp2Delta (le_refl 1) rp2Gen rp2Gen_cocycle,
    cohomologyClass_eq_zero_iff] at h
  rcases h with ⟨c, hc⟩
  have hcup : cupIAt rp2Delta 1 1 0 2 rp2Gen rp2Gen = awCup rp2Delta rp2Gen rp2Gen :=
    cupI_zero_eq_awCup rp2Delta rp2Gen rp2Gen
  rw [Nat.sub_self, hcup] at hc
  have hcb_eq : coboundary rp2Delta 1 c rp2T0 = coboundary rp2Delta 1 c rp2T1 := by
    rw [coboundary_apply, coboundary_apply, Fin.sum_univ_three, Fin.sum_univ_three]
    change c rp2E0 + c rp2E1 + c rp2E0 = c rp2E1 + c rp2E1 + c rp2E1
    rw [add_right_comm, zmod2_add_self, zero_add, zmod2_add_self, zero_add]
  have hfront : frontFaceEmb 1 1 = (2 : Fin 3).succAboveOrderEmb :=
    RelEmbedding.ext fun j => by fin_cases j <;> rfl
  have hback : backFaceEmb 1 1 = (0 : Fin 3).succAboveOrderEmb :=
    RelEmbedding.ext fun j => by fin_cases j <;> rfl
  have haw0 : awCup rp2Delta rp2Gen rp2Gen rp2T0 = 1 := by
    rw [awCup, hfront, hback, rp2Delta.restrictFace_succAbove, rp2Delta.restrictFace_succAbove]; rfl
  have haw1 : awCup rp2Delta rp2Gen rp2Gen rp2T1 = 0 := by
    rw [awCup, hfront, hback, rp2Delta.restrictFace_succAbove, rp2Delta.restrictFace_succAbove]; rfl
  have h01 : awCup rp2Delta rp2Gen rp2Gen rp2T0 = awCup rp2Delta rp2Gen rp2Gen rp2T1 := by
    rw [← hc]; exact hcb_eq
  rw [haw0, haw1] at h01
  exact absurd h01 (by decide)

theorem rp2_sq_two_eq_zero : sq rp2Delta 1 2 rp2Class = 0 :=
  sq_of_gt rp2Delta (by omega) rp2Class

end SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
