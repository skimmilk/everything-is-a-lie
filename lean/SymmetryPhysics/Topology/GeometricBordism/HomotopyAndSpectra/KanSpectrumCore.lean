/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.HomotopyAndSpectra.KanSpectrumHofib

/-!
# Simplicial Kan Spectra, Stable Homotopy Groups, and Fiber Long Exact Sequence

Defines simplicial Kan spectra (`KanSpectrum`), strict spectrum maps (`KanSpectrumMap`),
homotopy fibers (`kanSpectrumHofib`), stable homotopy groups (`kanStableHomotopyGroup`) via
sequential directed colimits (`KanSeqColimit`), and proves the full stable long exact sequence
of a homotopy fiber sequence:
`⋯ → π_{k+1}^s(E) → π_{k+1}^s(F) → π_k^s(hofib f) → π_k^s(E) → π_k^s(F) → ⋯`
for every `k : ℤ`.
-/

noncomputable section

open CategoryTheory Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism
open SimplicialEM SimplicialEMLoop KanLoop KanHomotopy KanLoopPi KanSpectrumHofib

namespace SymmetryPhysics.Topology.GeometricBordism.KanSpectra

/-! ### 1. Sequential Directed Colimits of Abelian Groups -/

section SeqColimit

variable {A B C : ℕ → Type*} [∀ n, AddCommGroup (A n)] [∀ n, AddCommGroup (B n)]
  [∀ n, AddCommGroup (C n)]

/-- Iterated transition homomorphism `A m →+ A n` for `m ≤ n`. -/
def iterStepTo (s : ∀ n, A n →+ A (n + 1)) {m n : ℕ} (h : m ≤ n) : A m →+ A n :=
  match n, h with
  | 0, h => (Nat.eq_zero_of_le_zero h) ▸ AddMonoidHom.id (A m)
  | n + 1, h =>
      if hmn : m ≤ n then (s n).comp (iterStepTo s hmn)
      else (le_antisymm h (Nat.succ_le_of_lt (Nat.lt_of_not_ge hmn))) ▸ AddMonoidHom.id (A m)

lemma iterStepTo_refl (s : ∀ n, A n →+ A (n + 1)) (m : ℕ) (x : A m) :
    iterStepTo s (le_refl m) x = x := by
  cases m with
  | zero => rfl
  | succ m => unfold iterStepTo; rw [dif_neg (Nat.not_succ_le_self m)]; rfl

lemma iterStepTo_succ (s : ∀ n, A n →+ A (n + 1)) {m n : ℕ} (h : m ≤ n) (x : A m) :
    iterStepTo s (Nat.le_succ_of_le h) x = s n (iterStepTo s h x) := by
  conv_lhs => unfold iterStepTo
  rw [dif_pos h]; rfl

lemma iterStepTo_trans (s : ∀ n, A n →+ A (n + 1)) {m n k : ℕ} (h1 : m ≤ n) (h2 : n ≤ k) (x : A m) :
    iterStepTo s h2 (iterStepTo s h1 x) = iterStepTo s (le_trans h1 h2) x := by
  refine Nat.le_induction (by rw [iterStepTo_refl]) (fun r hr ih => ?_) k h2
  rw [iterStepTo_succ s hr, iterStepTo_succ s (le_trans h1 hr), ih]

lemma iterStepTo_natural (sA : ∀ n, A n →+ A (n + 1)) (sB : ∀ n, B n →+ B (n + 1))
    (f : ∀ n, A n →+ B n) (hf : ∀ n x, f (n + 1) (sA n x) = sB n (f n x))
    {m n : ℕ} (h : m ≤ n) (x : A m) :
    f n (iterStepTo sA h x) = iterStepTo sB h (f m x) := by
  refine Nat.le_induction (by simp [iterStepTo_refl]) (fun r hr ih => ?_) n h
  rw [iterStepTo_succ sA hr, iterStepTo_succ sB hr, hf, ih]

lemma iterStepTo_add_left (s : ∀ n, A n →+ A (n + 1)) (d : ℕ) {m n : ℕ} (h : m ≤ n) (x : A (d + m)) :
    iterStepTo (fun k => s (d + k)) h x = iterStepTo s (Nat.add_le_add_left h d) x := by
  refine Nat.le_induction (by simp [iterStepTo_refl]) (fun r hr ih => ?_) n h
  rw [iterStepTo_succ (fun k => s (d + k)) hr, iterStepTo_succ s (Nat.add_le_add_left hr d), ih]

lemma cocone_iterStepTo {G : Type*} [AddCommGroup G] (s : ∀ n, A n →+ A (n + 1))
    (f : ∀ n, A n →+ G) (hf : ∀ n x, f (n + 1) (s n x) = f n x) {m n : ℕ} (h : m ≤ n) (x : A m) :
    f n (iterStepTo s h x) = f m x := by
  refine Nat.le_induction (by simp [iterStepTo_refl]) (fun r hr ih => ?_) n h
  rw [iterStepTo_succ s hr, hf, ih]

/-- Equivalence relation identifying elements that become equal at a common later stage. -/
def kanSeqRel (s : ∀ n, A n →+ A (n + 1)) (p q : Σ n, A n) : Prop :=
  ∃ (k : ℕ) (h1 : p.1 ≤ k) (h2 : q.1 ≤ k), iterStepTo s h1 p.2 = iterStepTo s h2 q.2

/-- Setoid for the sequential directed colimit. -/
def kanSeqSetoid (s : ∀ n, A n →+ A (n + 1)) : Setoid (Σ n, A n) where
  r := kanSeqRel s
  iseqv :=
    ⟨fun ⟨n, _⟩ => ⟨n, le_refl n, le_refl n, rfl⟩,
     fun ⟨k, h1, h2, h⟩ => ⟨k, h2, h1, h.symm⟩,
     fun {_ _ _} ⟨k₁, h1, h2, e1⟩ ⟨k₂, h3, h4, e2⟩ =>
       ⟨max k₁ k₂, le_trans h1 (le_max_left _ _), le_trans h4 (le_max_right _ _), by
         rw [← iterStepTo_trans s h1 (le_max_left _ _), e1, iterStepTo_trans s h2 (le_max_left _ _),
           ← iterStepTo_trans s h3 (le_max_right _ _), e2, iterStepTo_trans s h4 (le_max_right _ _)]⟩⟩

/-- Sequential directed colimit `colim_n A n` along transition homomorphisms `s`. -/
def KanSeqColimit (A : ℕ → Type*) [∀ n, AddCommGroup (A n)] (s : ∀ n, A n →+ A (n + 1)) : Type _ :=
  Quotient (kanSeqSetoid s)

namespace KanSeqColimit

/-- Canonical map `A n → KanSeqColimit A s`. -/
def mk {s : ∀ n, A n →+ A (n + 1)} (n : ℕ) (x : A n) : KanSeqColimit A s :=
  Quotient.mk (kanSeqSetoid s) ⟨n, x⟩

lemma mk_eq_iff {s : ∀ n, A n →+ A (n + 1)} {m n : ℕ} {x : A m} {y : A n} :
    mk (s := s) m x = mk (s := s) n y ↔
      ∃ (k : ℕ) (hm : m ≤ k) (hn : n ≤ k), iterStepTo s hm x = iterStepTo s hn y :=
  Quotient.eq (r := kanSeqSetoid s)

lemma mk_iterStepTo {s : ∀ n, A n →+ A (n + 1)} {m n : ℕ} (h : m ≤ n) (x : A m) :
    mk (s := s) n (iterStepTo s h x) = mk (s := s) m x :=
  mk_eq_iff.mpr ⟨n, le_refl n, h, iterStepTo_refl s n _⟩

lemma mk_step {s : ∀ n, A n →+ A (n + 1)} (n : ℕ) (x : A n) :
    mk (s := s) (n + 1) (s n x) = mk (s := s) n x := by
  have h := mk_iterStepTo (s := s) (Nat.le_succ n) x
  rwa [iterStepTo_succ s (le_refl n), iterStepTo_refl s n] at h

private def addAux (s : ∀ n, A n →+ A (n + 1)) : KanSeqColimit A s → KanSeqColimit A s → KanSeqColimit A s :=
  Quotient.lift₂ (fun p q => mk (s := s) (max p.1 q.1)
      (iterStepTo s (le_max_left p.1 q.1) p.2 + iterStepTo s (le_max_right p.1 q.1) q.2))
    fun p₁ q₁ p₂ q₂ ⟨k₁, h1, h2, e1⟩ ⟨k₂, h3, h4, e2⟩ => by
      let K := max (max p₁.1 q₁.1) (max (max p₂.1 q₂.1) (max k₁ k₂))
      refine mk_eq_iff.mpr ⟨K, le_max_left _ _, le_trans (le_max_left _ _) (le_max_right _ _), ?_⟩
      simp only [map_add, iterStepTo_trans]
      have hk1 : k₁ ≤ K := le_trans (le_max_left k₁ k₂) (le_trans (le_max_right _ _) (le_max_right _ _))
      have hk2 : k₂ ≤ K := le_trans (le_max_right k₁ k₂) (le_trans (le_max_right _ _) (le_max_right _ _))
      have ha : iterStepTo s (le_trans h1 hk1) p₁.2 = iterStepTo s (le_trans h2 hk1) p₂.2 := by
        rw [← iterStepTo_trans s h1 hk1, e1, iterStepTo_trans s h2 hk1]
      have hb : iterStepTo s (le_trans h3 hk2) q₁.2 = iterStepTo s (le_trans h4 hk2) q₂.2 := by
        rw [← iterStepTo_trans s h3 hk2, e2, iterStepTo_trans s h4 hk2]
      exact congrArg₂ (· + ·) ha hb

private def negAux (s : ∀ n, A n →+ A (n + 1)) : KanSeqColimit A s → KanSeqColimit A s :=
  Quotient.lift (fun p => mk (s := s) p.1 (-p.2)) fun _ _ ⟨k, h1, h2, e⟩ =>
    mk_eq_iff.mpr ⟨k, h1, h2, by simp only [map_neg, e]⟩

instance instAddCommGroup (s : ∀ n, A n →+ A (n + 1)) : AddCommGroup (KanSeqColimit A s) :=
  letI : Zero (KanSeqColimit A s) := ⟨mk (s := s) 0 0⟩
  letI : Add (KanSeqColimit A s) := ⟨addAux s⟩
  letI : Neg (KanSeqColimit A s) := ⟨negAux s⟩
  { zero := 0, add := (· + ·), neg := (- ·), nsmul := nsmulRec, zsmul := zsmulRec
    zero_add := fun x => Quotient.inductionOn x fun ⟨n, _⟩ => mk_eq_iff.mpr ⟨n, le_of_eq (Nat.zero_max n), le_refl n, by
      simp only [map_zero, zero_add, iterStepTo_trans, iterStepTo_refl]⟩
    add_zero := fun x => Quotient.inductionOn x fun ⟨n, _⟩ => mk_eq_iff.mpr ⟨n, le_of_eq (Nat.max_zero n), le_refl n, by
      simp only [map_zero, add_zero, iterStepTo_trans, iterStepTo_refl]⟩
    add_comm := fun x y => Quotient.inductionOn₂ x y fun ⟨m, _⟩ ⟨n, _⟩ =>
      mk_eq_iff.mpr ⟨max m n, le_refl _, le_of_eq (Nat.max_comm n m), by
        simp only [map_add, iterStepTo_trans, iterStepTo_refl, add_comm]⟩
    add_assoc := fun x y z => Quotient.inductionOn₃ x y z fun ⟨m, _⟩ ⟨n, _⟩ ⟨p, _⟩ =>
      mk_eq_iff.mpr ⟨max (max m n) p, le_refl _, le_of_eq (Nat.max_assoc m n p).symm, by
        simp only [map_add, iterStepTo_trans, iterStepTo_refl, add_assoc]⟩
    neg_add_cancel := fun x => Quotient.inductionOn x fun ⟨n, _⟩ =>
      mk_eq_iff.mpr ⟨n, le_of_eq (Nat.max_self n), Nat.zero_le n, by
        simp only [map_neg, map_zero, neg_add_cancel]⟩ }

/-- Canonical insertion homomorphism `A n →+ KanSeqColimit A s`. -/
def of (s : ∀ n, A n →+ A (n + 1)) (n : ℕ) : A n →+ KanSeqColimit A s where
  toFun := mk (s := s) n
  map_zero' := mk_eq_iff.mpr ⟨n, le_refl n, Nat.zero_le n, by simp [map_zero]⟩
  map_add' _ _ := (mk_eq_iff.mpr ⟨n, le_of_eq (Nat.max_self n), le_refl n, by
    simp only [map_add, iterStepTo_trans, iterStepTo_refl]⟩).symm

lemma of_step (s : ∀ n, A n →+ A (n + 1)) (n : ℕ) (x : A n) :
    of s (n + 1) (s n x) = of s n x := mk_step n x

lemma of_iterStepTo (s : ∀ n, A n →+ A (n + 1)) {m n : ℕ} (h : m ≤ n) (x : A m) :
    of s n (iterStepTo s h x) = of s m x := mk_iterStepTo h x

lemma of_eq_zero_iff (s : ∀ n, A n →+ A (n + 1)) (n : ℕ) (x : A n) :
    of s n x = 0 ↔ ∃ (k : ℕ) (h : n ≤ k), iterStepTo s h x = 0 := by
  change mk (s := s) n x = mk (s := s) 0 0 ↔ _
  rw [mk_eq_iff]; constructor
  · rintro ⟨k, hn, _, heq⟩; exact ⟨k, hn, heq.trans (map_zero _)⟩
  · rintro ⟨k, hn, heq⟩; exact ⟨k, hn, Nat.zero_le k, heq.trans (map_zero _).symm⟩

/-- Universal property: lift a compatible cocone `f n : A n →+ G` to `KanSeqColimit A s →+ G`. -/
def lift {G : Type*} [AddCommGroup G] (s : ∀ n, A n →+ A (n + 1))
    (f : ∀ n, A n →+ G) (hf : ∀ n x, f (n + 1) (s n x) = f n x) :
    KanSeqColimit A s →+ G where
  toFun := Quotient.lift (fun p => f p.1 p.2) fun p q ⟨_, h1, h2, e⟩ => by
    rw [← cocone_iterStepTo s f hf h1 p.2, e, cocone_iterStepTo s f hf h2 q.2]
  map_zero' := map_zero (f 0)
  map_add' x y := Quotient.inductionOn₂ x y fun ⟨m, a⟩ ⟨n, b⟩ => by
    change f (max m n) (iterStepTo s (le_max_left m n) a + iterStepTo s (le_max_right m n) b) = f m a + f n b
    rw [map_add, cocone_iterStepTo s f hf (le_max_left m n), cocone_iterStepTo s f hf (le_max_right m n)]

@[simp] lemma lift_of {G : Type*} [AddCommGroup G] (s : ∀ n, A n →+ A (n + 1))
    (f : ∀ n, A n →+ G) (hf : ∀ n x, f (n + 1) (s n x) = f n x) (n : ℕ) (x : A n) :
    lift s f hf (of s n x) = f n x := rfl

/-- Induced homomorphism on sequential colimits from a compatible family `f n : A n →+ B n`. -/
def map (sA : ∀ n, A n →+ A (n + 1)) (sB : ∀ n, B n →+ B (n + 1))
    (f : ∀ n, A n →+ B n) (hf : ∀ n x, f (n + 1) (sA n x) = sB n (f n x)) :
    KanSeqColimit A sA →+ KanSeqColimit B sB :=
  lift sA (fun n => (of sB n).comp (f n)) fun n x => by
    change of sB (n + 1) (f (n + 1) (sA n x)) = of sB n (f n x); rw [hf, of_step]

@[simp] lemma map_of (sA : ∀ n, A n →+ A (n + 1)) (sB : ∀ n, B n →+ B (n + 1))
    (f : ∀ n, A n →+ B n) (hf : ∀ n x, f (n + 1) (sA n x) = sB n (f n x)) (n : ℕ) (x : A n) :
    map sA sB f hf (of sA n x) = of sB n (f n x) := rfl

/-- Induced homomorphism from a shifted compatible family `f n : A (d + n) →+ B n`. -/
def mapShift (sA : ∀ n, A n →+ A (n + 1)) (sB : ∀ n, B n →+ B (n + 1)) (d : ℕ)
    (f : ∀ n, A (d + n) →+ B n) (hf : ∀ n x, f (n + 1) (sA (d + n) x) = sB n (f n x)) :
    KanSeqColimit A sA →+ KanSeqColimit B sB :=
  map sA sB (fun n => (f n).comp (iterStepTo sA (Nat.le_add_left n d))) fun n x => by
    change f (n + 1) (iterStepTo sA (Nat.le_add_left (n + 1) d) (sA n x)) =
      sB n (f n (iterStepTo sA (Nat.le_add_left n d) x))
    have h1 : sA n x = iterStepTo sA (Nat.le_succ n) x := by
      rw [iterStepTo_succ sA (le_refl n), iterStepTo_refl sA n]
    have h2 : iterStepTo sA (Nat.le_add_left (n + 1) d) (iterStepTo sA (Nat.le_succ n) x) =
        iterStepTo sA (Nat.le_succ_of_le (Nat.le_add_left n d)) x :=
      iterStepTo_trans sA (Nat.le_succ n) (Nat.le_add_left (n + 1) d) x
    rw [h1, h2, iterStepTo_succ sA (Nat.le_add_left n d), hf]

lemma mapShift_of_add (sA : ∀ n, A n →+ A (n + 1)) (sB : ∀ n, B n →+ B (n + 1)) (d : ℕ)
    (f : ∀ n, A (d + n) →+ B n) (hf : ∀ n x, f (n + 1) (sA (d + n) x) = sB n (f n x))
    (n : ℕ) (x : A (d + n)) :
    mapShift sA sB d f hf (of sA (d + n) x) = of sB n (f n x) := by
  change of sB (d + n) (f (d + n) (iterStepTo sA (Nat.le_add_left (d + n) d) x)) = of sB n (f n x)
  rw [← iterStepTo_add_left sA d (Nat.le_add_left n d) x,
    iterStepTo_natural (fun k => sA (d + k)) sB f hf (Nat.le_add_left n d) x, of_iterStepTo]

/-- Exactness of sequential directed colimits for unshifted levelwise exact sequences. -/
theorem exact_of_levelwise_exact (sA : ∀ n, A n →+ A (n + 1)) (sB : ∀ n, B n →+ B (n + 1))
    (sC : ∀ n, C n →+ C (n + 1)) (f : ∀ n, A n →+ B n) (hf : ∀ n x, f (n + 1) (sA n x) = sB n (f n x))
    (g : ∀ n, B n →+ C n) (hg : ∀ n x, g (n + 1) (sB n x) = sC n (g n x))
    (hex : ∀ n b, g n b = 0 ↔ ∃ a, f n a = b) (y : KanSeqColimit B sB) :
    map sB sC g hg y = 0 ↔ ∃ x, map sA sB f hf x = y := by
  constructor
  · refine Quotient.inductionOn y fun ⟨n, b⟩ h => ?_
    change of sC n (g n b) = 0 at h
    obtain ⟨k, hnk, hk0⟩ := (of_eq_zero_iff sC n (g n b)).mp h
    rw [← iterStepTo_natural sB sC g hg hnk b] at hk0
    obtain ⟨a, ha⟩ := (hex k _).mp hk0
    exact ⟨of sA k a, by rw [map_of, ha, of_iterStepTo]; rfl⟩
  · rintro ⟨x, rfl⟩
    refine Quotient.inductionOn x fun ⟨n, a⟩ => ?_
    change of sC n (g n (f n a)) = 0
    rw [(hex n (f n a)).mpr ⟨a, rfl⟩, map_zero]

/-- Exactness of sequential directed colimits with a shifted incoming family. -/
theorem exact_mapShift_map (sA : ∀ n, A n →+ A (n + 1)) (sB : ∀ n, B n →+ B (n + 1))
    (sC : ∀ n, C n →+ C (n + 1)) (d : ℕ) (f : ∀ n, A (d + n) →+ B n)
    (hf : ∀ n x, f (n + 1) (sA (d + n) x) = sB n (f n x))
    (g : ∀ n, B n →+ C n) (hg : ∀ n x, g (n + 1) (sB n x) = sC n (g n x))
    (hex : ∀ n b, g n b = 0 ↔ ∃ a, f n a = b) (y : KanSeqColimit B sB) :
    map sB sC g hg y = 0 ↔ ∃ x, mapShift sA sB d f hf x = y := by
  constructor
  · refine Quotient.inductionOn y fun ⟨n, b⟩ h => ?_
    change of sC n (g n b) = 0 at h
    obtain ⟨k, hnk, hk0⟩ := (of_eq_zero_iff sC n (g n b)).mp h
    rw [← iterStepTo_natural sB sC g hg hnk b] at hk0
    obtain ⟨a, ha⟩ := (hex k _).mp hk0
    exact ⟨of sA (d + k) a, by rw [mapShift_of_add, ha, of_iterStepTo]; rfl⟩
  · rintro ⟨x, rfl⟩
    refine Quotient.inductionOn x fun ⟨n, a⟩ => ?_
    change of sC n (g n (f n (iterStepTo sA (Nat.le_add_left n d) a))) = 0
    rw [(hex n _).mpr ⟨_, rfl⟩, map_zero]

/-- Exactness of sequential directed colimits with a shifted outgoing family. -/
theorem exact_map_mapShift (sA : ∀ n, A n →+ A (n + 1)) (sB : ∀ n, B n →+ B (n + 1))
    (sC : ∀ n, C n →+ C (n + 1)) (d : ℕ) (f : ∀ n, A n →+ B n)
    (hf : ∀ n x, f (n + 1) (sA n x) = sB n (f n x)) (g : ∀ n, B (d + n) →+ C n)
    (hg : ∀ n x, g (n + 1) (sB (d + n) x) = sC n (g n x))
    (hex : ∀ n b, g n b = 0 ↔ ∃ a, f (d + n) a = b) (y : KanSeqColimit B sB) :
    mapShift sB sC d g hg y = 0 ↔ ∃ x, map sA sB f hf x = y := by
  constructor
  · refine Quotient.inductionOn y fun ⟨n, b⟩ h => ?_
    let b' : B (d + n) := iterStepTo sB (Nat.le_add_left n d) b
    have hb' : of sB (d + n) b' = of sB n b := of_iterStepTo sB (Nat.le_add_left n d) b
    change mapShift sB sC d g hg (of sB n b) = 0 at h
    rw [← hb', mapShift_of_add] at h
    obtain ⟨k, hnk, hk0⟩ := (of_eq_zero_iff sC n (g n b')).mp h
    rw [← iterStepTo_natural (fun m => sB (d + m)) sC g hg hnk b'] at hk0
    obtain ⟨a, ha⟩ := (hex k _).mp hk0
    rw [iterStepTo_add_left sB d hnk b'] at ha
    exact ⟨of sA (d + k) a, by rw [map_of, ha, of_iterStepTo, hb']; rfl⟩
  · rintro ⟨x, rfl⟩
    refine Quotient.inductionOn x fun ⟨n, a⟩ => ?_
    let a' : A (d + n) := iterStepTo sA (Nat.le_add_left n d) a
    have ha' : of sA (d + n) a' = of sA n a := of_iterStepTo sA (Nat.le_add_left n d) a
    change mapShift sB sC d g hg (map sA sB f hf (of sA n a)) = 0
    rw [← ha', map_of, mapShift_of_add, (hex n _).mpr ⟨a', rfl⟩, map_zero]

end KanSeqColimit

end SeqColimit

/-! ### 2. Simplicial Kan Spectra, Maps, and Homotopy Fibers -/

section Spectra

/-- A simplicial Kan spectrum: pointed Kan complexes `(E_n, *)` with pointed structure maps
`σ_n : E_n ⟶ Ω_L(E_{n+1}, *)`. -/
structure KanSpectrum where
  space : ℕ → SSet.{0}
  kan : ∀ n, SSet.KanComplex (space n)
  base : ∀ n, (space n) _⦋0⦌
  structMap : ∀ n, space n ⟶ kanLoopSpace (space (n + 1)) (base (n + 1))
  structMap_base : ∀ n, (structMap n).app (op ⦋0⦌) (base n) = kanLoopBase (space (n + 1)) (base (n + 1))

attribute [instance] KanSpectrum.kan

/-- A strict map of simplicial Kan spectra commuting with loop structure maps at every level. -/
structure KanSpectrumMap (E F : KanSpectrum) where
  level : ∀ n, E.space n ⟶ F.space n
  level_base : ∀ n, (level n).app (op ⦋0⦌) (E.base n) = F.base n
  comm : ∀ n, E.structMap n ≫ kanLoopMap (level (n + 1)) (level_base (n + 1)) = level n ≫ F.structMap n

namespace KanSpectrumMap

/-- Identity map on a simplicial Kan spectrum. -/
def id (E : KanSpectrum) : KanSpectrumMap E E where
  level n := 𝟙 (E.space n)
  level_base _ := rfl
  comm _ := by ext q x; rfl

/-- Composition of maps of simplicial Kan spectra. -/
def comp {E F G : KanSpectrum} (g : KanSpectrumMap F G) (f : KanSpectrumMap E F) :
    KanSpectrumMap E G where
  level n := f.level n ≫ g.level n
  level_base n := by
    change (g.level n).app (op ⦋0⦌) ((f.level n).app (op ⦋0⦌) (E.base n)) = G.base n
    rw [f.level_base n, g.level_base n]
  comm n := by
    have hloop : kanLoopMap (f.level (n + 1) ≫ g.level (n + 1))
        (by change (g.level (n + 1)).app (op ⦋0⦌) ((f.level (n + 1)).app (op ⦋0⦌) (E.base (n + 1))) = G.base (n + 1)
            rw [f.level_base (n + 1), g.level_base (n + 1)]) =
        kanLoopMap (f.level (n + 1)) (f.level_base (n + 1)) ≫
          kanLoopMap (g.level (n + 1)) (g.level_base (n + 1)) := by ext q x; rfl
    rw [hloop, ← Category.assoc, f.comm n, Category.assoc, g.comm n, ← Category.assoc]

end KanSpectrumMap

/-- Homotopy fiber spectrum `hofib(f)` of a strict map `f : E → F` of Kan spectra. -/
def kanSpectrumHofib {E F : KanSpectrum} (f : KanSpectrumMap E F) : KanSpectrum where
  space n := kanHofibR (f.level n) (F.base n)
  kan n := kanHofibR_kanComplex (f.level n) (F.base n)
  base n := kanHofibRBase (f.level n) (f.level_base n)
  structMap n := kanHofibRStructMap (f.level n) (f.level (n + 1)) (f.level_base (n + 1))
    (E.structMap n) (F.structMap n) (F.structMap_base n) (f.comm n)
  structMap_base n := kanHofibRStructMap_base (f.level n) (f.level_base n) (f.level (n + 1))
    (f.level_base (n + 1)) (E.structMap n) (E.structMap_base n) (F.structMap n)
    (F.structMap_base n) (f.comm n)

/-- Canonical projection map `hofib(f) → E` of Kan spectra. -/
def kanSpectrumHofibProj {E F : KanSpectrum} (f : KanSpectrumMap E F) :
    KanSpectrumMap (kanSpectrumHofib f) E where
  level n := kanHofibRProj (f.level n) (F.base n)
  level_base _ := rfl
  comm n := kanHofibRStructMap_proj (f.level n) (f.level (n + 1)) (f.level_base (n + 1))
    (E.structMap n) (F.structMap n) (F.structMap_base n) (f.comm n)

end Spectra

/-! ### 3. Stable Homotopy Groups and Fiber Long Exact Sequence -/

section StableHomotopy

/-- Starting spectrum level `n₀(k) = max(0, 2 - k)` ensuring homotopy degree `≥ 2`. -/
def kanStableShift (k : ℤ) : ℕ := (2 - k).toNat

/-- Starting homotopy degree `d₀(k) = k + n₀(k) ≥ 2`. -/
def kanStableDeg (k : ℤ) : ℕ := (k + (kanStableShift k : ℤ)).toNat

/-- Index offset between `kanStableShift k` and `kanStableShift (k + 1)`. -/
def shiftOffset (k : ℤ) : ℕ := kanStableShift k - kanStableShift (k + 1)

lemma shiftOffset_shift_eq (k : ℤ) (r : ℕ) :
    kanStableShift (k + 1) + (shiftOffset k + r) = kanStableShift k + r := by
  unfold shiftOffset kanStableShift; omega

lemma shiftOffset_deg_eq (k : ℤ) (r : ℕ) :
    kanStableDeg (k + 1) - 2 + (shiftOffset k + r) = (kanStableDeg k - 2 + r) + 1 := by
  unfold shiftOffset kanStableDeg kanStableShift; omega

/-- Additive abelian group `Additive (kanPi X x₀ (m + 2))`. -/
abbrev kanPiAddGroup (X : SSet.{0}) [SSet.KanComplex X] (x₀ : X _⦋0⦌) (m : ℕ) : Type :=
  Additive (kanPi X x₀ (m + 2))

/-- Levelwise stabilization homomorphism `π_{m+2}(E_n) →+ π_{m+3}(E_{n+1})`. -/
def kanSpectrumLevelStep (E : KanSpectrum) (n m : ℕ) :
    kanPiAddGroup (E.space n) (E.base n) m →+ kanPiAddGroup (E.space (n + 1)) (E.base (n + 1)) (m + 1) :=
  ((kanLoopPiMulEquiv (E.space (n + 1)) (E.base (n + 1)) (m + 1)).toMonoidHom.comp
    (kanPiMonoidHom (E.structMap n) (E.structMap_base n) (m + 1))).toAdditive

/-- Levelwise induced additive homomorphism `π_{m+2}(E_n) →+ π_{m+2}(F_n)`. -/
def kanSpectrumLevelMap {E F : KanSpectrum} (f : KanSpectrumMap E F) (n m : ℕ) :
    kanPiAddGroup (E.space n) (E.base n) m →+ kanPiAddGroup (F.space n) (F.base n) m :=
  (kanPiMonoidHom (f.level n) (f.level_base n) (m + 1)).toAdditive

lemma kanSpectrumLevelMap_step {E F : KanSpectrum} (f : KanSpectrumMap E F) (n m : ℕ)
    (x : kanPiAddGroup (E.space n) (E.base n) m) :
    kanSpectrumLevelMap f (n + 1) (m + 1) (kanSpectrumLevelStep E n m x) =
      kanSpectrumLevelStep F n m (kanSpectrumLevelMap f n m x) := by
  change kanPiMap (f.level (n + 1)) (f.level_base (n + 1)) (m + 3)
      (kanLoopPiEquiv (E.space (n + 1)) (E.base (n + 1)) (m + 2)
        (kanPiMap (E.structMap n) (E.structMap_base n) (m + 2) (Additive.toMul x))) =
    kanLoopPiEquiv (F.space (n + 1)) (F.base (n + 1)) (m + 2)
      (kanPiMap (F.structMap n) (F.structMap_base n) (m + 2)
        (kanPiMap (f.level n) (f.level_base n) (m + 2) (Additive.toMul x)))
  rw [← kanLoopPiEquiv_natural (f.level (n + 1)) (f.level_base (n + 1)) (m + 2)]
  refine congrArg (kanLoopPiEquiv (F.space (n + 1)) (F.base (n + 1)) (m + 2)) ?_
  have hlm0 : (kanLoopMap (f.level (n + 1)) (f.level_base (n + 1))).app (op ⦋0⦌)
      (kanLoopBase (E.space (n + 1)) (E.base (n + 1))) = kanLoopBase (F.space (n + 1)) (F.base (n + 1)) := by
    apply Subtype.ext
    exact (ConcreteCategory.congr_hom ((f.level (n + 1)).naturality (toZero ⦋1⦌).op) (E.base (n + 1))).trans
      (congrArg ((F.space (n + 1)).map (toZero ⦋1⦌).op) (f.level_base (n + 1)))
  have hL := (kanPiMap_comp (E.structMap n) (E.structMap_base n)
    (kanLoopMap (f.level (n + 1)) (f.level_base (n + 1))) hlm0 (m + 2) (Additive.toMul x)).symm
  have hR := (kanPiMap_comp (f.level n) (f.level_base n) (F.structMap n) (F.structMap_base n)
    (m + 2) (Additive.toMul x)).symm
  rw [hL, hR]
  have hEq : ∀ (g₁ g₂ : E.space n ⟶ kanLoopSpace (F.space (n + 1)) (F.base (n + 1))) (_ : g₁ = g₂)
      (h1 : g₁.app (op ⦋0⦌) (E.base n) = kanLoopBase (F.space (n + 1)) (F.base (n + 1)))
      (h2 : g₂.app (op ⦋0⦌) (E.base n) = kanLoopBase (F.space (n + 1)) (F.base (n + 1))),
      kanPiMap g₁ h1 (m + 2) (Additive.toMul x) = kanPiMap g₂ h2 (m + 2) (Additive.toMul x) := by
    rintro _ _ rfl _ _; rfl
  exact hEq _ _ (f.comm n) _ _

/-- The `r`-th group in the directed system computing `π_k^s(E)`. -/
abbrev kanLevelGroup (E : KanSpectrum) (k : ℤ) (r : ℕ) : Type :=
  kanPiAddGroup (E.space (kanStableShift k + r)) (E.base (kanStableShift k + r)) (kanStableDeg k - 2 + r)

/-- The `r`-th transition homomorphism for `π_k^s(E)`. -/
def kanStepHom (E : KanSpectrum) (k : ℤ) (r : ℕ) :
    kanLevelGroup E k r →+ kanLevelGroup E k (r + 1) :=
  kanSpectrumLevelStep E (kanStableShift k + r) (kanStableDeg k - 2 + r)

/-- The `k`-th stable homotopy group `π_k^s(E) := colim_r π_{d₀+r}(E_{n₀+r}, *)` of a Kan spectrum. -/
def kanStableHomotopyGroup (E : KanSpectrum) (k : ℤ) : Type :=
  KanSeqColimit (kanLevelGroup E k) (kanStepHom E k)

instance instAddCommGroupKanStableHomotopyGroup (E : KanSpectrum) (k : ℤ) :
    AddCommGroup (kanStableHomotopyGroup E k) :=
  KanSeqColimit.instAddCommGroup (kanStepHom E k)

/-- Induced homomorphism `f_* : π_k^s(E) →+ π_k^s(F)` of a map of Kan spectra. -/
def KanSpectrumMap.inducedHom {E F : KanSpectrum} (f : KanSpectrumMap E F) (k : ℤ) :
    kanStableHomotopyGroup E k →+ kanStableHomotopyGroup F k :=
  KanSeqColimit.map (kanStepHom E k) (kanStepHom F k)
    (fun r => kanSpectrumLevelMap f (kanStableShift k + r) (kanStableDeg k - 2 + r))
    (fun r x => kanSpectrumLevelMap_step f (kanStableShift k + r) (kanStableDeg k - 2 + r) x)

/-- Index transport `AddEquiv` on `kanPiAddGroup` along equalities of level and degree. -/
def kanPiAddGroupCongr (E : KanSpectrum) {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂) :
    kanPiAddGroup (E.space n₁) (E.base n₁) m₁ ≃+ kanPiAddGroup (E.space n₂) (E.base n₂) m₂ := by
  subst hn; subst hm; exact AddEquiv.refl _

lemma kanPiAddGroupCongr_step (E : KanSpectrum) {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂)
    (x : kanPiAddGroup (E.space n₁) (E.base n₁) m₁) :
    (kanPiAddGroupCongr E (congrArg (· + 1) hn) (congrArg (· + 1) hm)).toAddMonoidHom
      (kanSpectrumLevelStep E n₁ m₁ x) =
    kanSpectrumLevelStep E n₂ m₂ ((kanPiAddGroupCongr E hn hm).toAddMonoidHom x) := by
  subst hn; subst hm; rfl

lemma kanPiAddGroupCongr_levelMap {E F : KanSpectrum} (f : KanSpectrumMap E F)
    {n₁ n₂ m₁ m₂ : ℕ} (hn : n₁ = n₂) (hm : m₁ = m₂) (x : kanPiAddGroup (E.space n₁) (E.base n₁) m₁) :
    (kanPiAddGroupCongr F hn hm).toAddMonoidHom (kanSpectrumLevelMap f n₁ m₁ x) =
      kanSpectrumLevelMap f n₂ m₂ ((kanPiAddGroupCongr E hn hm).toAddMonoidHom x) := by
  subst hn; subst hm; rfl

/-- Levelwise connecting homomorphism for `kanSpectrumHofibDelta`. -/
def kanSpectrumHofibDeltaLevel {E F : KanSpectrum} (f : KanSpectrumMap E F) (k : ℤ) (r : ℕ) :
    kanLevelGroup F (k + 1) (shiftOffset k + r) →+ kanLevelGroup (kanSpectrumHofib f) k r :=
  ((kanHofibRDelta (f.level (kanStableShift k + r)) (f.level_base (kanStableShift k + r))
      (kanStableDeg k - 2 + r + 1)).toAdditive).comp
    (kanPiAddGroupCongr F (shiftOffset_shift_eq k r) (shiftOffset_deg_eq k r)).toAddMonoidHom

lemma kanSpectrumHofibDeltaLevel_step {E F : KanSpectrum} (f : KanSpectrumMap E F) (k : ℤ) (r : ℕ)
    (x : kanLevelGroup F (k + 1) (shiftOffset k + r)) :
    kanSpectrumHofibDeltaLevel f k (r + 1) (kanStepHom F (k + 1) (shiftOffset k + r) x) =
      kanStepHom (kanSpectrumHofib f) k r (kanSpectrumHofibDeltaLevel f k r x) := by
  have hstep := congrArg (fun u => Additive.ofMul (kanHofibRDelta (f.level (kanStableShift k + r + 1))
      (f.level_base (kanStableShift k + r + 1)) (kanStableDeg k - 2 + r + 1 + 1) (Additive.toMul u)))
    (kanPiAddGroupCongr_step F (shiftOffset_shift_eq k r) (shiftOffset_deg_eq k r) x)
  exact hstep.trans (congrArg Additive.ofMul (kanHofibRDelta_natural_loop
    (f.level (kanStableShift k + r)) (f.level_base (kanStableShift k + r))
    (f.level (kanStableShift k + r + 1)) (f.level_base (kanStableShift k + r + 1))
    (E.structMap (kanStableShift k + r)) (E.structMap_base (kanStableShift k + r))
    (F.structMap (kanStableShift k + r)) (F.structMap_base (kanStableShift k + r))
    (f.comm (kanStableShift k + r)) (kanStableDeg k - 2 + r + 1) _).symm)

/-- Stable connecting homomorphism `δ_k : π_{k+1}^s(F) →+ π_k^s(hofib f)` for every `k : ℤ`. -/
def kanSpectrumHofibDelta {E F : KanSpectrum} (f : KanSpectrumMap E F) (k : ℤ) :
    kanStableHomotopyGroup F (k + 1) →+ kanStableHomotopyGroup (kanSpectrumHofib f) k :=
  KanSeqColimit.mapShift (kanStepHom F (k + 1)) (kanStepHom (kanSpectrumHofib f) k) (shiftOffset k)
    (kanSpectrumHofibDeltaLevel f k) (kanSpectrumHofibDeltaLevel_step f k)

/-- **Stable exactness at `hofib(f)`:** `p_*(x) = 0 ↔ x ∈ im(δ_k)` for every `k : ℤ`. -/
theorem kanStable_exact_at_hofib {E F : KanSpectrum} (f : KanSpectrumMap E F) (k : ℤ)
    (x : kanStableHomotopyGroup (kanSpectrumHofib f) k) :
    (kanSpectrumHofibProj f).inducedHom k x = 0 ↔ ∃ y, kanSpectrumHofibDelta f k y = x :=
  KanSeqColimit.exact_mapShift_map _ _ _ (shiftOffset k)
    (kanSpectrumHofibDeltaLevel f k) (kanSpectrumHofibDeltaLevel_step f k)
    (fun r => kanSpectrumLevelMap (kanSpectrumHofibProj f) (kanStableShift k + r) (kanStableDeg k - 2 + r))
    (fun r u => kanSpectrumLevelMap_step (kanSpectrumHofibProj f) (kanStableShift k + r) (kanStableDeg k - 2 + r) u)
    (fun r b => by
      refine (kanHofibR_exact_at_hofib (f.level (kanStableShift k + r)) (f.level_base (kanStableShift k + r))
        (kanStableDeg k - 2 + r + 1) (Additive.toMul b)).trans ⟨?_, ?_⟩
      · rintro ⟨y, hy⟩
        exact ⟨(kanPiAddGroupCongr F (shiftOffset_shift_eq k r) (shiftOffset_deg_eq k r)).symm (Additive.ofMul y), by
          change kanHofibRDelta _ _ _ (Additive.toMul ((kanPiAddGroupCongr F _ _).toAddMonoidHom
            ((kanPiAddGroupCongr F _ _).symm (Additive.ofMul y)))) = Additive.toMul b
          rw [AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]; exact hy⟩
      · rintro ⟨a, rfl⟩; exact ⟨Additive.toMul ((kanPiAddGroupCongr F _ _).toAddMonoidHom a), rfl⟩)
    x

/-- **Stable exactness at `E`:** `f_*(x) = 0 ↔ x ∈ im(p_*)` for every `k : ℤ`. -/
theorem kanStable_exact_at_source {E F : KanSpectrum} (f : KanSpectrumMap E F) (k : ℤ)
    (x : kanStableHomotopyGroup E k) :
    f.inducedHom k x = 0 ↔ ∃ w, (kanSpectrumHofibProj f).inducedHom k w = x :=
  KanSeqColimit.exact_of_levelwise_exact _ _ _
    (fun r => kanSpectrumLevelMap (kanSpectrumHofibProj f) (kanStableShift k + r) (kanStableDeg k - 2 + r))
    (fun r u => kanSpectrumLevelMap_step (kanSpectrumHofibProj f) (kanStableShift k + r) (kanStableDeg k - 2 + r) u)
    (fun r => kanSpectrumLevelMap f (kanStableShift k + r) (kanStableDeg k - 2 + r))
    (fun r u => kanSpectrumLevelMap_step f (kanStableShift k + r) (kanStableDeg k - 2 + r) u)
    (fun r b => kanHofibR_exact_at_source (f.level (kanStableShift k + r)) (f.level_base (kanStableShift k + r))
      (kanStableDeg k - 2 + r + 1) (Additive.toMul b))
    x

/-- **Stable exactness at `F`:** `δ_k(y) = 0 ↔ y ∈ im(f_*)` for every `k : ℤ`. -/
theorem kanStable_exact_at_target {E F : KanSpectrum} (f : KanSpectrumMap E F) (k : ℤ)
    (y : kanStableHomotopyGroup F (k + 1)) :
    kanSpectrumHofibDelta f k y = 0 ↔ ∃ x, f.inducedHom (k + 1) x = y :=
  KanSeqColimit.exact_map_mapShift _ _ _ (shiftOffset k)
    (fun r => kanSpectrumLevelMap f (kanStableShift (k + 1) + r) (kanStableDeg (k + 1) - 2 + r))
    (fun r u => kanSpectrumLevelMap_step f (kanStableShift (k + 1) + r) (kanStableDeg (k + 1) - 2 + r) u)
    (kanSpectrumHofibDeltaLevel f k) (kanSpectrumHofibDeltaLevel_step f k)
    (fun r b => by
      let b' := (kanPiAddGroupCongr F (shiftOffset_shift_eq k r) (shiftOffset_deg_eq k r)).toAddMonoidHom b
      refine (kanHofibR_exact_at_target (f.level (kanStableShift k + r)) (f.level_base (kanStableShift k + r))
        (kanStableDeg k - 2 + r + 1) (Additive.toMul b')).trans ⟨?_, ?_⟩
      · rintro ⟨a', ha'⟩
        refine ⟨(kanPiAddGroupCongr E (shiftOffset_shift_eq k r) (shiftOffset_deg_eq k r)).symm (Additive.ofMul a'), ?_⟩
        apply (kanPiAddGroupCongr F (shiftOffset_shift_eq k r) (shiftOffset_deg_eq k r)).injective
        change (kanPiAddGroupCongr F _ _).toAddMonoidHom (kanSpectrumLevelMap f _ _ _) = b'
        rw [kanPiAddGroupCongr_levelMap, AddEquiv.coe_toAddMonoidHom, AddEquiv.apply_symm_apply]; exact ha'
      · rintro ⟨a, rfl⟩
        exact ⟨Additive.toMul ((kanPiAddGroupCongr E (shiftOffset_shift_eq k r) (shiftOffset_deg_eq k r)).toAddMonoidHom a),
          (kanPiAddGroupCongr_levelMap f (shiftOffset_shift_eq k r) (shiftOffset_deg_eq k r) a).symm⟩)
    y

end StableHomotopy

/-! ### 4. Concrete Sanity Check: Contractible Point Spectrum -/

section SanityCheck

/-- The contractible point Kan spectrum with `K(PUnit, 0)` at every level. -/
def pointKanSpectrum : KanSpectrum where
  space _ := simplicialEM PUnit 0
  kan _ := simplicialEM_kanComplex PUnit 0
  base _ := simplicialEMBase PUnit 0
  structMap _ :=
    { app := fun q => TypeCat.ofHom fun _ =>
        ⟨KanLoop.constSimplex (simplicialEM PUnit 0) (simplicialEMBase PUnit 0) (shiftObj q.unop),
         Subtype.ext (funext fun _ => Subsingleton.elim _ _),
         Subtype.ext (funext fun _ => Subsingleton.elim _ _)⟩
      naturality := fun _ _ _ => by ext _; apply Subtype.ext; apply Subtype.ext; funext _; exact Subsingleton.elim _ _ }
  structMap_base _ := by apply Subtype.ext; apply Subtype.ext; funext _; exact Subsingleton.elim _ _

/-- Concrete sanity check: `π_k^s(pointKanSpectrum)` and `π_k^s(hofib(id))` vanish for all `k : ℤ`. -/
theorem kanSpectrumCore_sanity (k : ℤ) :
    (∀ x : kanStableHomotopyGroup pointKanSpectrum k, x = 0) ∧
    (∀ x : kanStableHomotopyGroup (kanSpectrumHofib (KanSpectrumMap.id pointKanSpectrum)) k, x = 0) := by
  have hpt : ∀ (m : ℤ) (x : kanStableHomotopyGroup pointKanSpectrum m), x = 0 := fun m x => by
    refine Quotient.inductionOn x fun ⟨r, a⟩ => ?_
    change KanSeqColimit.of (kanStepHom pointKanSpectrum m) r a = 0
    have ha : Additive.toMul a = 1 := by
      refine Quot.inductionOn (Additive.toMul a) fun s => ?_
      change kanPiMk s = 1; rw [kanPi_one_eq]
      exact congrArg kanPiMk (SSet.RelativeMorphism.ext (by
        ext q _; apply Subtype.ext; funext _; exact Subsingleton.elim _ _))
    have ha0 : a = 0 := congrArg Additive.ofMul ha
    rw [ha0, map_zero]
  refine ⟨hpt k, fun x => ?_⟩
  have hp : (kanSpectrumHofibProj (KanSpectrumMap.id pointKanSpectrum)).inducedHom k x = 0 := hpt k _
  obtain ⟨y, rfl⟩ := (kanStable_exact_at_hofib (KanSpectrumMap.id pointKanSpectrum) k x).mp hp
  rw [hpt (k + 1) y, map_zero]

end SanityCheck

end SymmetryPhysics.Topology.GeometricBordism.KanSpectra
