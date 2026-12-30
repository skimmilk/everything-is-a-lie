/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.YangMills2D.LargeN.PlanarMapTriangulation.PlanarGraphBridge

/-!
# Concrete Combinatorial Planar Map Witnesses from Raw Dart Permutations

Instantiates `CombinatorialPlanarMap` purely from raw dart permutations `(α, σ)` (zero hand-built
spanning trees, zero hand-built triangular orderings) and verifies exact Euler counts, automatic
triangulation via `toPlanarGraph`, automatic bridge inclusion in `T`, and non-vacuous reduction
to Lévy's master field on five concrete planar maps:

1. **Triangle (`triangleMap`):** `D = Fin 6`, `|V| = 3, |E| = 3, |F| = 2` (1 bounded face).
2. **Square (`squareMap`):** `D = Fin 8`, `|V| = 4, |E| = 4, |F| = 2` (1 bounded face).
3. **Adjacent Two-Face Domino (`dominoMap`):** `D = Fin 14`, `|V| = 6, |E| = 7, |F| = 3` (2 bounded
   faces).
4. **Tetrahedron `K₄` (`tetrahedronMap`):** `D = Fin 12`, `|V| = 4, |E| = 6, |F| = 4` (`4 - 6 + 4 = 2`,
   3 bounded faces, nontrivial dual spanning tree `T*`).
5. **Bridged Two-Triangles (`bridgedTrianglesMap`):** `D = Fin 14`, `|V| = 6, |E| = 7, |F| = 3`
   (`6 - 7 + 3 = 2`, 2 bounded faces), explicitly certifying that the bridge edge automatically
   belongs to the primal spanning tree `T`.
-/

namespace SymmetryPhysics.YangMills2D.PlanarMapTriangulation

open MeasureTheory Filter _root_.Topology
open SymmetryPhysics.YangMills2D.LevyMasterField
open SymmetryPhysics.YangMills2D.PlanarGraphReduction

section FinWitnessHelpers

/-- Iterate a function `f` `k` times (kernel-reducible helper for finite orbit checks). -/
def iterFun {α : Type*} (f : α → α) : ℕ → α → α
  | 0, x => x
  | k + 1, x => f (iterFun f k x)

lemma iterFun_eq_perm_pow {D : Type*} (π : Equiv.Perm D) (k : ℕ) (d : D) :
    iterFun π k d = (π ^ k) d := by
  induction k with
  | zero => rfl
  | succ k ih => rw [iterFun, ih, pow_succ', Equiv.Perm.mul_apply]

/-- Build `Equiv.Perm (Fin n)` from explicit forward and inverse functions. -/
def permOfFuns {n : ℕ} (f g : Fin n → Fin n)
    (hleft : ∀ x : Fin n, g (f x) = x) (hright : ∀ x : Fin n, f (g x) = x) : Equiv.Perm (Fin n) where
  toFun := f
  invFun := g
  left_inv := hleft
  right_inv := hright

/-- Build an involution `Equiv.Perm (Fin n)` from an involutive function `f`. -/
def permOfInvol {n : ℕ} (f : Fin n → Fin n) (h : ∀ x : Fin n, f (f x) = x) : Equiv.Perm (Fin n) :=
  permOfFuns f f h h

/-- One breadth-first expansion step under two functions `f, g : Fin n → Fin n`. -/
def bfsStep {n : ℕ} (f g : Fin n → Fin n) (L : List (Fin n)) : List (Fin n) :=
  (L ++ L.map f ++ L.map g).dedup

/-- `k` steps of breadth-first expansion under `f, g : Fin n → Fin n`. -/
def bfsReach {n : ℕ} (f g : Fin n → Fin n) : ℕ → List (Fin n) → List (Fin n)
  | 0, L => L
  | k + 1, L => bfsReach f g k (bfsStep f g L)

lemma bfsReach_sound {n : ℕ} (α σ : Equiv.Perm (Fin n)) (d₀ : Fin n) :
    ∀ (k : ℕ) (L : List (Fin n)),
      (∀ x ∈ L, Relation.ReflTransGen (fun x y => y = α x ∨ y = σ x) d₀ x) →
      ∀ x ∈ bfsReach α σ k L, Relation.ReflTransGen (fun x y => y = α x ∨ y = σ x) d₀ x
  | 0, _, hL, x, hx => hL x hx
  | k + 1, L, hL, x, hx => by
    refine bfsReach_sound α σ d₀ k (bfsStep α σ L) ?_ x hx
    intro y hy
    rw [bfsStep, List.mem_dedup] at hy
    simp only [List.mem_append, List.mem_map] at hy
    rcases hy with (hy | ⟨z, hz, rfl⟩) | ⟨z, hz, rfl⟩
    · exact hL y hy
    · exact (hL z hz).tail (Or.inl rfl)
    · exact (hL z hz).tail (Or.inr rfl)

lemma dartConnected_of_bfs {n : ℕ} (α σ : Equiv.Perm (Fin n)) (d₀ : Fin n)
    (hα_inv : ∀ d : Fin n, α (α d) = d)
    (hbfs : ∀ x : Fin n, x ∈ bfsReach α σ n [d₀]) :
    ∀ d₁ d₂ : Fin n, Relation.ReflTransGen (fun x y => y = α x ∨ y = σ x) d₁ d₂ := by
  let R := fun x y : Fin n => y = α x ∨ y = σ x
  have hsymm_step : ∀ a b : Fin n, R a b → Relation.ReflTransGen R b a := by
    intro a b hab
    rcases hab with rfl | rfl
    · exact Relation.ReflTransGen.single (Or.inl (hα_inv a).symm)
    · have hpow : ∀ m : ℕ, ∀ x : Fin n, Relation.ReflTransGen R x ((σ ^ m) x) := by
        intro m
        induction m with
        | zero => intro x; exact Relation.ReflTransGen.refl
        | succ m ih =>
          intro x
          rw [pow_succ', Equiv.Perm.mul_apply]
          exact (ih x).tail (Or.inr rfl)
      have hpos : 0 < orderOf σ := (isOfFinOrder_of_finite σ).orderOf_pos
      have hback : (σ ^ (orderOf σ - 1)) (σ a) = a := by
        rw [← Equiv.Perm.mul_apply, ← pow_succ, Nat.sub_add_cancel hpos, pow_orderOf_eq_one]; rfl
      simpa [hback] using hpow (orderOf σ - 1) (σ a)
  have hsymm : ∀ a b : Fin n, Relation.ReflTransGen R a b → Relation.ReflTransGen R b a := by
    intro a b hab
    refine Relation.ReflTransGen.head_induction_on hab Relation.ReflTransGen.refl ?_
    intro x y hxy _ ih
    exact ih.trans (hsymm_step x y hxy)
  have hfrom0 : ∀ x : Fin n, Relation.ReflTransGen R d₀ x := fun x =>
    bfsReach_sound α σ d₀ n [d₀] (fun y hy => by rw [List.mem_singleton.mp hy]) x (hbfs x)
  intro d₁ d₂
  exact (hsymm d₀ d₁ (hfrom0 d₁)).trans (hfrom0 d₂)

lemma natCard_permOrbit_fin {n k : ℕ} (π : Equiv.Perm (Fin n)) (label : Fin n → Fin k)
    (hsurj : ∀ i : Fin k, ∃ d : Fin n, label d = i)
    (hinv : ∀ d : Fin n, label (π d) = label d)
    (hreach : ∀ d₁ d₂ : Fin n, label d₁ = label d₂ → ∃ m : Fin n, iterFun π m.1 d₁ = d₂) :
    Nat.card (PermOrbit π) = k := by
  rw [natCard_permOrbit_of_label π label hsurj hinv
    (fun d₁ d₂ h => by
      rcases hreach d₁ d₂ h with ⟨m, hm⟩
      exact ⟨m.1, by rwa [← iterFun_eq_perm_pow]⟩),
    Fintype.card_fin]

/-- Construct a `CombinatorialPlanarMap (Fin n)` from raw `(α, σ)` and verified orbit counts,
discharging connectivity and Euler's sphere formula `V - E + F = 2`. -/
def mkFinPlanarMap {n V E F : ℕ} (d₀ : Fin n)
    (α σ : Equiv.Perm (Fin n))
    (hα_inv : ∀ d : Fin n, α (α d) = d)
    (hα_ne : ∀ d : Fin n, α d ≠ d)
    (hbfs : ∀ x : Fin n, x ∈ bfsReach α σ n [d₀])
    (hV : Nat.card (PermOrbit σ) = V)
    (hE : Nat.card (PermOrbit α) = E)
    (hF : Nat.card (PermOrbit (σ * α)) = F)
    (heuler : (V : ℤ) - (E : ℤ) + (F : ℤ) = 2)
    (outerDart : Fin n) : CombinatorialPlanarMap (Fin n) where
  nonempty := ⟨d₀⟩
  α := α
  σ := σ
  α_involution := hα_inv
  α_no_fixed := hα_ne
  connected := dartConnected_of_bfs α σ d₀ hα_inv hbfs
  euler_sphere := by rw [hV, hE, hF]; exact heuler
  outerFace := permOrbitMk (σ * α) outerDart

end FinWitnessHelpers

/-! ### 1. Triangle (`D = Fin 6`, `|V| = 3, |E| = 3, |F| = 2`) -/

private def triAlphaFun : Fin 6 → Fin 6
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4

private def triSigmaFun : Fin 6 → Fin 6
  | 0 => 5 | 5 => 0 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3

/-- Triangle combinatorial planar map (`|V| = 3, |E| = 3, |F| = 2`, 1 bounded face). -/
def triangleMap : CombinatorialPlanarMap (Fin 6) :=
  let α := permOfInvol triAlphaFun (by decide)
  let σ := permOfInvol triSigmaFun (by decide)
  let vL : Fin 6 → Fin 3 := ![0, 1, 1, 2, 2, 0]
  let eL : Fin 6 → Fin 3 := ![0, 0, 1, 1, 2, 2]
  let fL : Fin 6 → Fin 2 := ![0, 1, 0, 1, 0, 1]
  mkFinPlanarMap (0 : Fin 6) α σ (by decide) (by decide) (by decide)
    (natCard_permOrbit_fin σ vL (by decide) (by decide) (by decide))
    (natCard_permOrbit_fin α eL (by decide) (by decide) (by decide))
    (natCard_permOrbit_fin (σ * α) fL (by decide) (by decide) (by decide))
    (by decide) (1 : Fin 6)

lemma triangleMap_counts :
    triangleMap.numVertices = 3 ∧ triangleMap.numEdges = 3 ∧ triangleMap.numFaces = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · exact natCard_permOrbit_fin triangleMap.σ (![0, 1, 1, 2, 2, 0] : Fin 6 → Fin 3)
      (by decide) (by decide) (by decide)
  · exact natCard_permOrbit_fin triangleMap.α (![0, 0, 1, 1, 2, 2] : Fin 6 → Fin 3)
      (by decide) (by decide) (by decide)
  · exact natCard_permOrbit_fin triangleMap.φ (![0, 1, 0, 1, 0, 1] : Fin 6 → Fin 2)
      (by decide) (by decide) (by decide)

/-! ### 2. Square (`D = Fin 8`, `|V| = 4, |E| = 4, |F| = 2`) -/

private def sqAlphaFun : Fin 8 → Fin 8
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 | 6 => 7 | 7 => 6

private def sqSigmaFun : Fin 8 → Fin 8
  | 0 => 7 | 7 => 0 | 1 => 2 | 2 => 1 | 3 => 4 | 4 => 3 | 5 => 6 | 6 => 5

/-- Square combinatorial planar map (`|V| = 4, |E| = 4, |F| = 2`, 1 bounded face). -/
def squareMap : CombinatorialPlanarMap (Fin 8) :=
  let α := permOfInvol sqAlphaFun (by decide)
  let σ := permOfInvol sqSigmaFun (by decide)
  let vL : Fin 8 → Fin 4 := ![0, 1, 1, 2, 2, 3, 3, 0]
  let eL : Fin 8 → Fin 4 := ![0, 0, 1, 1, 2, 2, 3, 3]
  let fL : Fin 8 → Fin 2 := ![0, 1, 0, 1, 0, 1, 0, 1]
  mkFinPlanarMap (0 : Fin 8) α σ (by decide) (by decide) (by decide)
    (natCard_permOrbit_fin σ vL (by decide) (by decide) (by decide))
    (natCard_permOrbit_fin α eL (by decide) (by decide) (by decide))
    (natCard_permOrbit_fin (σ * α) fL (by decide) (by decide) (by decide))
    (by decide) (1 : Fin 8)

lemma squareMap_counts :
    squareMap.numVertices = 4 ∧ squareMap.numEdges = 4 ∧ squareMap.numFaces = 2 := by
  refine ⟨?_, ?_, ?_⟩
  · exact natCard_permOrbit_fin squareMap.σ (![0, 1, 1, 2, 2, 3, 3, 0] : Fin 8 → Fin 4)
      (by decide) (by decide) (by decide)
  · exact natCard_permOrbit_fin squareMap.α (![0, 0, 1, 1, 2, 2, 3, 3] : Fin 8 → Fin 4)
      (by decide) (by decide) (by decide)
  · exact natCard_permOrbit_fin squareMap.φ (![0, 1, 0, 1, 0, 1, 0, 1] : Fin 8 → Fin 2)
      (by decide) (by decide) (by decide)

/-! ### 3. Adjacent Two-Face Domino (`D = Fin 14`, `|V| = 6, |E| = 7, |F| = 3`) -/

private def domAlphaFun : Fin 14 → Fin 14
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 | 6 => 7 | 7 => 6
  | 8 => 9 | 9 => 8 | 10 => 11 | 11 => 10 | 12 => 13 | 13 => 12

private def domSigmaFun : Fin 14 → Fin 14
  | 0 => 5 | 5 => 0
  | 1 => 2 | 2 => 13 | 13 => 1
  | 3 => 6 | 6 => 8 | 8 => 3
  | 4 => 7 | 7 => 4
  | 11 => 12 | 12 => 11
  | 9 => 10 | 10 => 9

private def domSigmaInvFun : Fin 14 → Fin 14
  | 0 => 5 | 5 => 0
  | 2 => 1 | 13 => 2 | 1 => 13
  | 6 => 3 | 8 => 6 | 3 => 8
  | 4 => 7 | 7 => 4
  | 11 => 12 | 12 => 11
  | 9 => 10 | 10 => 9

/-- Adjacent two-face domino combinatorial planar map (`|V| = 6, |E| = 7, |F| = 3`, 2 bounded
faces). -/
def dominoMap : CombinatorialPlanarMap (Fin 14) :=
  let α := permOfInvol domAlphaFun (by decide)
  let σ := permOfFuns domSigmaFun domSigmaInvFun (by decide) (by decide)
  let vL : Fin 14 → Fin 6 := ![0, 1, 1, 2, 3, 0, 2, 3, 2, 5, 5, 4, 4, 1]
  let eL : Fin 14 → Fin 7 := ![0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6]
  let fL : Fin 14 → Fin 3 := ![0, 2, 0, 1, 0, 2, 0, 2, 2, 1, 2, 1, 2, 1]
  mkFinPlanarMap (0 : Fin 14) α σ (by decide) (by decide) (by decide)
    (natCard_permOrbit_fin σ vL (by decide) (by decide) (by decide))
    (natCard_permOrbit_fin α eL (by decide) (by decide) (by decide))
    (natCard_permOrbit_fin (σ * α) fL (by decide) (by decide) (by decide))
    (by decide) (1 : Fin 14)

lemma dominoMap_counts :
    dominoMap.numVertices = 6 ∧ dominoMap.numEdges = 7 ∧ dominoMap.numFaces = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · exact natCard_permOrbit_fin dominoMap.σ
      (![0, 1, 1, 2, 3, 0, 2, 3, 2, 5, 5, 4, 4, 1] : Fin 14 → Fin 6)
      (by decide) (by decide) (by decide)
  · exact natCard_permOrbit_fin dominoMap.α
      (![0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6] : Fin 14 → Fin 7)
      (by decide) (by decide) (by decide)
  · exact natCard_permOrbit_fin dominoMap.φ
      (![0, 2, 0, 1, 0, 2, 0, 2, 2, 1, 2, 1, 2, 1] : Fin 14 → Fin 3)
      (by decide) (by decide) (by decide)

/-! ### 4. Tetrahedron `K₄` (`D = Fin 12`, `|V| = 4, |E| = 6, |F| = 4`) -/

private def tetAlphaFun : Fin 12 → Fin 12
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4
  | 6 => 7 | 7 => 6 | 8 => 9 | 9 => 8 | 10 => 11 | 11 => 10

private def tetSigmaFun : Fin 12 → Fin 12
  | 0 => 5 | 5 => 6 | 6 => 0
  | 1 => 8 | 8 => 2 | 2 => 1
  | 3 => 10 | 10 => 4 | 4 => 3
  | 7 => 11 | 11 => 9 | 9 => 7

private def tetSigmaInvFun : Fin 12 → Fin 12
  | 5 => 0 | 6 => 5 | 0 => 6
  | 8 => 1 | 2 => 8 | 1 => 2
  | 10 => 3 | 4 => 10 | 3 => 4
  | 11 => 7 | 9 => 11 | 7 => 9

/-- Tetrahedron `K₄` combinatorial planar map (`|V| = 4, |E| = 6, |F| = 4`, `4 - 6 + 4 = 2`,
3 bounded faces, nontrivial dual spanning tree `T*`). -/
def tetrahedronMap : CombinatorialPlanarMap (Fin 12) :=
  let α := permOfInvol tetAlphaFun (by decide)
  let σ := permOfFuns tetSigmaFun tetSigmaInvFun (by decide) (by decide)
  let vL : Fin 12 → Fin 4 := ![0, 1, 1, 2, 2, 0, 0, 3, 1, 3, 2, 3]
  let eL : Fin 12 → Fin 6 := ![0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5]
  let fL : Fin 12 → Fin 4 := ![0, 3, 1, 3, 2, 3, 2, 0, 0, 1, 1, 2]
  mkFinPlanarMap (0 : Fin 12) α σ (by decide) (by decide) (by decide)
    (natCard_permOrbit_fin σ vL (by decide) (by decide) (by decide))
    (natCard_permOrbit_fin α eL (by decide) (by decide) (by decide))
    (natCard_permOrbit_fin (σ * α) fL (by decide) (by decide) (by decide))
    (by decide) (1 : Fin 12)

lemma tetrahedronMap_counts :
    tetrahedronMap.numVertices = 4 ∧ tetrahedronMap.numEdges = 6 ∧ tetrahedronMap.numFaces = 4 := by
  refine ⟨?_, ?_, ?_⟩
  · exact natCard_permOrbit_fin tetrahedronMap.σ
      (![0, 1, 1, 2, 2, 0, 0, 3, 1, 3, 2, 3] : Fin 12 → Fin 4)
      (by decide) (by decide) (by decide)
  · exact natCard_permOrbit_fin tetrahedronMap.α
      (![0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5] : Fin 12 → Fin 6)
      (by decide) (by decide) (by decide)
  · exact natCard_permOrbit_fin tetrahedronMap.φ
      (![0, 3, 1, 3, 2, 3, 2, 0, 0, 1, 1, 2] : Fin 12 → Fin 4)
      (by decide) (by decide) (by decide)

/-! ### 5. Bridged Two-Triangles (`D = Fin 14`, `|V| = 6, |E| = 7, |F| = 3`, bridge edge `{6, 7}`) -/

private def brAlphaFun : Fin 14 → Fin 14
  | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 2 | 4 => 5 | 5 => 4 | 6 => 7 | 7 => 6
  | 8 => 9 | 9 => 8 | 10 => 11 | 11 => 10 | 12 => 13 | 13 => 12

private def brSigmaFun : Fin 14 → Fin 14
  | 5 => 0 | 0 => 6 | 6 => 5
  | 1 => 2 | 2 => 1
  | 3 => 4 | 4 => 3
  | 13 => 8 | 8 => 7 | 7 => 13
  | 9 => 10 | 10 => 9
  | 11 => 12 | 12 => 11

private def brSigmaInvFun : Fin 14 → Fin 14
  | 0 => 5 | 6 => 0 | 5 => 6
  | 1 => 2 | 2 => 1
  | 3 => 4 | 4 => 3
  | 8 => 13 | 7 => 8 | 13 => 7
  | 9 => 10 | 10 => 9
  | 11 => 12 | 12 => 11

/-- Two triangles joined by a bridge edge (`|V| = 6, |E| = 7, |F| = 3`, `6 - 7 + 3 = 2`, 2 bounded
faces; darts `6, 7` form the bridge edge with the outer face on both sides). -/
def bridgedTrianglesMap : CombinatorialPlanarMap (Fin 14) :=
  let α := permOfInvol brAlphaFun (by decide)
  let σ := permOfFuns brSigmaFun brSigmaInvFun (by decide) (by decide)
  let vL : Fin 14 → Fin 6 := ![0, 1, 1, 2, 2, 0, 0, 3, 3, 4, 4, 5, 5, 3]
  let eL : Fin 14 → Fin 7 := ![0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6]
  let fL : Fin 14 → Fin 3 := ![0, 2, 0, 2, 0, 2, 2, 2, 1, 2, 1, 2, 1, 2]
  mkFinPlanarMap (0 : Fin 14) α σ (by decide) (by decide) (by decide)
    (natCard_permOrbit_fin σ vL (by decide) (by decide) (by decide))
    (natCard_permOrbit_fin α eL (by decide) (by decide) (by decide))
    (natCard_permOrbit_fin (σ * α) fL (by decide) (by decide) (by decide))
    (by decide) (1 : Fin 14)

lemma bridgedTrianglesMap_counts :
    bridgedTrianglesMap.numVertices = 6 ∧
    bridgedTrianglesMap.numEdges = 7 ∧
    bridgedTrianglesMap.numFaces = 3 := by
  refine ⟨?_, ?_, ?_⟩
  · exact natCard_permOrbit_fin bridgedTrianglesMap.σ
      (![0, 1, 1, 2, 2, 0, 0, 3, 3, 4, 4, 5, 5, 3] : Fin 14 → Fin 6)
      (by decide) (by decide) (by decide)
  · exact natCard_permOrbit_fin bridgedTrianglesMap.α
      (![0, 0, 1, 1, 2, 2, 3, 3, 4, 4, 5, 5, 6, 6] : Fin 14 → Fin 7)
      (by decide) (by decide) (by decide)
  · exact natCard_permOrbit_fin bridgedTrianglesMap.φ
      (![0, 2, 0, 2, 0, 2, 2, 2, 1, 2, 1, 2, 1, 2] : Fin 14 → Fin 3)
      (by decide) (by decide) (by decide)

/-- The bridge edge `{6, 7}` in `bridgedTrianglesMap` has the same face on both sides and
therefore automatically lies in the primal spanning tree `T`. -/
theorem bridgedTrianglesMap_bridge_in_tree :
    let eBridge := bridgedTrianglesMap.edgeOf (6 : Fin 14)
    bridgedTrianglesMap.faceLeft eBridge = bridgedTrianglesMap.faceRight eBridge ∧
    bridgedTrianglesMap.isTreeEdgeFin (bridgedTrianglesMap.edgeEquiv eBridge) = true := by
  have h67 : bridgedTrianglesMap.faceOf (6 : Fin 14) = bridgedTrianglesMap.faceOf (7 : Fin 14) := by
    rw [CombinatorialPlanarMap.faceOf, CombinatorialPlanarMap.faceOf, permOrbitMk_eq_iff]
    refine ⟨4, ?_⟩
    rw [← iterFun_eq_perm_pow]; decide
  have hsame : bridgedTrianglesMap.faceLeft (bridgedTrianglesMap.edgeOf (6 : Fin 14)) =
      bridgedTrianglesMap.faceRight (bridgedTrianglesMap.edgeOf (6 : Fin 14)) := by
    have hor := (bridgedTrianglesMap.edgeOf_eq_iff
      (bridgedTrianglesMap.repDart (bridgedTrianglesMap.edgeOf (6 : Fin 14))) (6 : Fin 14)).mp
      (bridgedTrianglesMap.edgeOf_repDart _)
    have hα6 : bridgedTrianglesMap.α (6 : Fin 14) = 7 := rfl
    rcases hor with h1 | h2
    · rw [CombinatorialPlanarMap.faceLeft, CombinatorialPlanarMap.faceRight, h1, hα6]; exact h67
    · rw [CombinatorialPlanarMap.faceLeft, CombinatorialPlanarMap.faceRight, h2, hα6,
        show bridgedTrianglesMap.α (7 : Fin 14) = 6 from rfl]
      exact h67.symm
  refine ⟨hsame, ?_⟩
  have hmem := bridgedTrianglesMap.bridge_mem_primalTree hsame
  unfold CombinatorialPlanarMap.isTreeEdgeFin
  rw [bridgedTrianglesMap.edgeEquiv.symm_apply_apply]
  classical
  exact decide_eq_true hmem

/-- Non-vacuous Lévy master-field convergence on all five concrete combinatorial planar maps
(uniform unit bounded-face areas `A = 1`, evaluated on the outer-face closed walk of each map). -/
theorem concrete_planar_maps_levy_witnesses :
    (∀ {D : Type} [Fintype D] [DecidableEq D] (M : CombinatorialPlanarMap D) (d : D),
      let Γ := M.toPlanarGraph (fun _ => 1) (fun _ => zero_lt_one)
      let γ := M.faceWalkFromDart d
      (∀ {N : ℕ}, 1 ≤ N → uNPlanarExpect N Γ (fun _ => 1) = 1) ∧
      Tendsto (fun N : ℕ => uNPlanarLoopExpect N Γ [γ]) atTop
        (nhds (levyMasterField (Γ.loopToFaceWord γ) Γ.area : ℂ))) ∧
    (triangleMap.numVertices = 3 ∧ triangleMap.numEdges = 3 ∧ triangleMap.numFaces = 2) ∧
    (squareMap.numVertices = 4 ∧ squareMap.numEdges = 4 ∧ squareMap.numFaces = 2) ∧
    (dominoMap.numVertices = 6 ∧ dominoMap.numEdges = 7 ∧ dominoMap.numFaces = 3) ∧
    (tetrahedronMap.numVertices = 4 ∧ tetrahedronMap.numEdges = 6 ∧ tetrahedronMap.numFaces = 4) ∧
    (bridgedTrianglesMap.numVertices = 6 ∧ bridgedTrianglesMap.numEdges = 7 ∧
      bridgedTrianglesMap.numFaces = 3 ∧
      bridgedTrianglesMap.isTreeEdgeFin
        (bridgedTrianglesMap.edgeEquiv (bridgedTrianglesMap.edgeOf (6 : Fin 14))) = true) := by
  refine ⟨?_, triangleMap_counts, squareMap_counts, dominoMap_counts, tetrahedronMap_counts,
    bridgedTrianglesMap_counts.1, bridgedTrianglesMap_counts.2.1, bridgedTrianglesMap_counts.2.2,
    bridgedTrianglesMap_bridge_in_tree.2⟩
  intro D _ _ M d
  have hZ : ∀ {N : ℕ}, 1 ≤ N →
      uNPlanarExpect N (M.toPlanarGraph (fun _ => 1) (fun _ => zero_lt_one)) (fun _ => 1) = 1 :=
    (M.combinatorialPlanarMap_partition_eq_one (fun _ => 1) (fun _ => zero_lt_one)).1
  have hconv := (M.combinatorialPlanarMap_levy_factorization (fun _ => 1) (fun _ => zero_lt_one)
    [M.faceWalkFromDart d] (fun γ hγ => by
      rw [List.mem_singleton.mp hγ]; exact ⟨_, M.faceWalkFromDart_closed d⟩)).1
  refine ⟨hZ, ?_⟩
  simpa using hconv

end SymmetryPhysics.YangMills2D.PlanarMapTriangulation
