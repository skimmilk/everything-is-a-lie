/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodAdemHomotopy

/-!
# Low-Degree Adem Relations for Simplicial Steenrod Squares via Bullett–Macdonald Symmetry

Using the `V_4`-equivariant 4-fold chain homotopies `ademH r s m` of `SteenrodAdemHomotopy.lean`,
this module proves the Bullett–Macdonald symmetry theorem `ademSum_symm`:
for every `S : SimplicialFaceComplex`, `n d r s : ℕ` with `r + s + d = 3 * n`, and
`x : Cohomology S n`, `ademSum S n d r x = ademSum S n d s x`.

Elementary `(t(1 + t))`-cancellation on finite `ℕ → M` sequences then extracts the low-degree
Adem relations uniformly in all degrees `n : ℕ`:
- `sq_one_sq_one : sq S (n + 1) 1 (sq S n 1 x) = 0`
- `sq_one_sq_two : sq S (n + 2) 1 (sq S n 2 x) = cohomologyCast (by omega) (sq S n 3 x)`
- `sq_one_sq_three : sq S (n + 3) 1 (sq S n 3 x) = 0`
- `sq_two_sq_two : sq S (n + 2) 2 (sq S n 2 x) = cohomologyCast (by omega) (sq S (n + 1) 3 (sq S n 1 x))`
together with a concrete non-vacuous sanity check on `rp2Delta`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI

open SymmetryPhysics.Topology.GeometricBordism.SimplicialOrderFaces
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open SymmetryPhysics.Topology.GeometricBordism.SimplexChainHomotopy
open SymmetryPhysics.Topology.GeometricBordism.CartanDiagonals
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCartan

universe u

/-! ## Evaluation of `ademL`, `ademR`, and `ademH` on a Cocycle `a : Cochain S n` -/

private lemma evalChain4_zero (S : SimplicialFaceComplex.{u}) {n m : ℕ} (a : Cochain S n)
    (σ : S.simplex m) : evalChain4 S a a 0 σ = 0 := by simp [evalChain4]
private lemma evalChain4_smul (S : SimplicialFaceComplex.{u}) {n m : ℕ} (a : Cochain S n)
    (r : ZMod 2) (c : Chain (Quad m)) (σ : S.simplex m) : evalChain4 S a a (r • c) σ = r * evalChain4 S a a c σ := by
  simp only [evalChain4, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
private lemma evalChain4_sum (S : SimplicialFaceComplex.{u}) {n m : ℕ} {ι : Type*}
    (a : Cochain S n) (s : Finset ι) (f : ι → Chain (Quad m)) (σ : S.simplex m) :
    evalChain4 S a a (∑ i ∈ s, f i) σ = ∑ i ∈ s, evalChain4 S a a (f i) σ := by
  simp only [evalChain4, Finset.sum_apply, Finset.sum_mul]; exact Finset.sum_comm
private lemma evalChain4_tau1 (S : SimplicialFaceComplex.{u}) {n m : ℕ} (a : Cochain S n)
    (c : Chain (Quad m)) (σ : S.simplex m) : evalChain4 S a a (tau1 c) σ = evalChain4 S a a c σ := by
  unfold evalChain4 tau1
  exact Fintype.sum_equiv ⟨fun q => ((q.1.2, q.1.1), q.2), fun q => ((q.1.2, q.1.1), q.2), fun _ => rfl, fun _ => rfl⟩ _ _
    fun ⟨⟨A, B⟩, ⟨C, D⟩⟩ => by simp only [Equiv.coe_fn_mk, evalQ, mul_comm (evalFace S a A σ)]
private lemma evalChain4_tau2 (S : SimplicialFaceComplex.{u}) {n m : ℕ} (a : Cochain S n)
    (c : Chain (Quad m)) (σ : S.simplex m) : evalChain4 S a a (tau2 c) σ = evalChain4 S a a c σ := by
  unfold evalChain4 tau2
  exact Fintype.sum_equiv ⟨fun q => (q.1, (q.2.2, q.2.1)), fun q => (q.1, (q.2.2, q.2.1)), fun _ => rfl, fun _ => rfl⟩ _ _
    fun ⟨⟨A, B⟩, ⟨C, D⟩⟩ => by simp only [Equiv.coe_fn_mk, evalQ, mul_assoc, mul_comm (evalFace S a C σ)]
private lemma evalChain4_g1 (S : SimplicialFaceComplex.{u}) {n m : ℕ} (a : Cochain S n)
    (c : Chain (Quad m)) (σ : S.simplex m) : evalChain4 S a a (g1 c) σ = evalChain4 S a a c σ := by
  rw [← tau1_tau2, evalChain4_tau1, evalChain4_tau2]
private lemma evalChain4_shuffle23 (S : SimplicialFaceComplex.{u}) {n m : ℕ} (a : Cochain S n)
    (c : Chain (Quad m)) (σ : S.simplex m) : evalChain4 S a a (shuffle23 c) σ = evalChain4 S a a c σ := by
  unfold evalChain4 shuffle23
  exact Fintype.sum_equiv ⟨fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2)), fun q => ((q.1.1, q.2.1), (q.1.2, q.2.2)),
      fun _ => rfl, fun _ => rfl⟩ _ _ fun ⟨⟨A, B⟩, ⟨C, D⟩⟩ => by simp only [Equiv.coe_fn_mk, evalQ]; ac_rfl

private lemma evalPair_diag2_eq_zero_of_gt (S : SimplicialFaceComplex.{u}) {n p m : ℕ}
    (hgt : n < p) (a : Cochain S n) (X : VSet m) (σ : S.simplex m) :
    (∑ P : Pair m, diag2 p X P * (evalFace S a P.1 σ * evalFace S a P.2 σ)) = 0 := by
  refine Finset.sum_eq_zero fun P _ => ?_
  by_cases h1 : diag2 p X P = 0; · simp [h1]
  have hcard : n + 1 < P.1.card := by
    by_contra hle; apply h1; simp only [diag2, Finset.sum_apply, single]
    refine Finset.sum_eq_zero fun U hU => if_neg fun heq => ?_
    rw [Finset.mem_powersetCard] at hU; rw [heq] at hle; dsimp only at hle
    have hc := Finset.card_le_card (show U ⊆ cupASetIn X U from
      fun x hx => Finset.mem_filter.mpr ⟨hU.1 hx, Or.inl hx⟩)
    rw [hU.2] at hc; omega
  rw [show evalFace S a P.1 σ = 0 from dif_neg (by omega), zero_mul, mul_zero]

private lemma evalChain4_iterDiag (S : SimplicialFaceComplex.{u}) {n k p q m : ℕ}
    (a : Cochain S n) (σ : S.simplex m) :
    evalChain4 S a a (iterDiag k p q m) σ =
      if p ≤ n ∧ q ≤ n then
        cupIAt S (2 * n - p) (2 * n - q) k m
          (cupIAt S n n p (2 * n - p) a a) (cupIAt S n n q (2 * n - q) a a) σ
      else 0 := by
  simp only [evalChain4, iterDiag, iterDiagOn, liftC, Finset.sum_mul]; rw [Finset.sum_comm]
  have hP : ∀ P : Pair m,
      (∑ Q : Quad m, diag2 k Finset.univ P * tensorC (diag2 p P.1) (diag2 q P.2) Q * evalQ S a a σ Q) =
        diag2 k Finset.univ P *
          ((∑ A : Pair m, diag2 p P.1 A * (evalFace S a A.1 σ * evalFace S a A.2 σ)) *
           (∑ B : Pair m, diag2 q P.2 B * (evalFace S a B.1 σ * evalFace S a B.2 σ))) := fun P => by
    rw [Fintype.sum_prod_type, Finset.sum_mul_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun A _ => by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun B _ => by simp only [tensorC, evalQ]; ac_rfl
  rw [Finset.sum_congr rfl fun P _ => hP P]
  by_cases hpq : p ≤ n ∧ q ≤ n
  · rw [if_pos hpq]
    have h1 : ∀ X : VSet m, (∑ A : Pair m, diag2 p X A * (evalFace S a A.1 σ * evalFace S a A.2 σ)) =
        evalFace S (cupIAt S n n p (2 * n - p) a a) X σ := fun X =>
      evalPair_diag2 S (by omega : (2 * n - p) + p = n + n) a a X σ
    have h2 : ∀ Y : VSet m, (∑ B : Pair m, diag2 q Y B * (evalFace S a B.1 σ * evalFace S a B.2 σ)) =
        evalFace S (cupIAt S n n q (2 * n - q) a a) Y σ := fun Y =>
      evalPair_diag2 S (by omega : (2 * n - q) + q = n + n) a a Y σ
    simp_rw [h1, h2]
    simp only [diag2, Finset.sum_apply, Finset.sum_mul]; rw [Finset.sum_comm]
    have ht : ∀ U ∈ (Finset.univ : VSet m).powersetCard (k + 1),
        (∑ P : Pair m, single (cupASetIn Finset.univ U, cupBSetIn Finset.univ U) P *
          (evalFace S (cupIAt S n n p (2 * n - p) a a) P.1 σ *
            evalFace S (cupIAt S n n q (2 * n - q) a a) P.2 σ)) =
          evalFace S (cupIAt S n n p (2 * n - p) a a) (cupASet U) σ *
            evalFace S (cupIAt S n n q (2 * n - q) a a) (cupBSet U) σ := fun U _ => by
      simp only [single, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; rfl
    rw [Finset.sum_congr rfl ht]; unfold cupIAt
    exact Finset.sum_congr (by ext U; simp [Finset.mem_powersetCard]) fun _ _ => rfl
  · rw [if_neg hpq]; refine Finset.sum_eq_zero fun P _ => ?_
    by_cases hp : p ≤ n
    · rw [evalPair_diag2_eq_zero_of_gt S (by omega : n < q), mul_zero, mul_zero]
    · rw [evalPair_diag2_eq_zero_of_gt S (by omega : n < p), zero_mul, mul_zero]

private lemma evalChain4_phiLayer (S : SimplicialFaceComplex.{u}) {n j r k m : ℕ}
    (a : Cochain S n) (σ : S.simplex m) :
    evalChain4 S a a (phiLayer j r k m) σ =
      ∑ p ∈ Finset.range (r + j + 1),
        ((Nat.choose p j * Nat.choose (r + j - p) j : ℕ) : ZMod 2) *
          evalChain4 S a a (iterDiag k p (r + j - p) m) σ := by
  unfold phiLayer; split_ifs with hp
  · unfold phiVec; rw [evalChain4_sum]
    exact Finset.sum_congr rfl fun p _ => by
      simp only [phiElem, phiTauB, Bool.false_eq_true, ↓reduceIte, evalChain4_add, evalChain4_smul,
        evalChain4_tau2, ← add_mul, ademC0_add_ademC1]
  · rw [evalChain4_swap4]; unfold phiVec; rw [evalChain4_sum]
    refine Finset.sum_bij (fun p _ => r + j - p)
      (fun p hp => Finset.mem_range.mpr (by rw [Finset.mem_range] at hp; omega))
      (fun p₁ hp₁ p₂ hp₂ h => by rw [Finset.mem_range] at hp₁ hp₂; omega)
      (fun p hp => ⟨r + j - p, Finset.mem_range.mpr (by rw [Finset.mem_range] at hp; omega), by rw [Finset.mem_range] at hp; omega⟩)
      (fun p hp => by
        rw [Finset.mem_range] at hp
        simp only [phiElem, phiTauB, ↓reduceIte, evalChain4_add, evalChain4_smul, evalChain4_tau1,
          ← add_mul, ademC0_add_ademC1, show r + j - (r + j - p) = p by omega, Nat.mul_comm])

private lemma cupIAt_symm_diff_mem_coboundary (S : SimplicialFaceComplex.{u}) {p q k m : ℕ}
    (u : Cochain S p) (v : Cochain S q) (hu : coboundary S p u = 0) (hv : coboundary S q v = 0) :
    cupIAt S p q k m u v + cupIAt S q p k m v u ∈ Coboundary S m := by
  cases m with
  | zero =>
    change cupIAt S p q k 0 u v + cupIAt S q p k 0 v u = 0
    funext σ; simp only [Pi.add_apply, Pi.zero_apply, cupIAt]; rw [← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun U hU => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
    have hle : U.card ≤ 1 := by simpa using Finset.card_le_univ U
    have hUe : U = Finset.univ := Finset.eq_univ_of_card U (by simp; omega)
    subst hUe; rw [cupASet_univ, cupBSet_univ, mul_comm (evalFace S v _ σ), zmod2_add_self]
  | succ m' =>
    exact ⟨cupIAt S p q (k + 1) m' u v, by rw [coboundary_cupIAt_succ, hu, hv, cupIAt_zero_left, cupIAt_zero_right, zero_add, zero_add]⟩

private lemma evalChain4_phiLayer_diff_mem (S : SimplicialFaceComplex.{u}) {n j r k m : ℕ}
    (a : Cochain S n) (ha : coboundary S n a = 0) :
    (fun σ => evalChain4 S a a (phiLayer j r k m) σ) +
      (if (r + j) % 2 = 0 ∧ (r + j) / 2 ≤ n then
        ((Nat.choose ((r + j) / 2) j : ℕ) : ZMod 2) •
          cupIAt S (2 * n - (r + j) / 2) (2 * n - (r + j) / 2) k m
            (cupIAt S n n ((r + j) / 2) (2 * n - (r + j) / 2) a a) (cupIAt S n n ((r + j) / 2) (2 * n - (r + j) / 2) a a)
      else 0) ∈ Coboundary S m := by
  let N := r + j
  let g (p : ℕ) : Cochain S m := ((Nat.choose p j * Nat.choose (N - p) j : ℕ) : ZMod 2) •
    (fun σ => evalChain4 S a a (iterDiag k p (N - p) m) σ)
  have hphi : (fun σ => evalChain4 S a a (phiLayer j r k m) σ) = ∑ p ∈ Finset.range (N + 1), g p := by
    funext σ; simp only [evalChain4_phiLayer, Finset.sum_apply, g, N, Pi.smul_apply, smul_eq_mul]
  let diag : Cochain S m :=
    if N % 2 = 0 ∧ N / 2 ≤ n then
      ((Nat.choose (N / 2) j : ℕ) : ZMod 2) •
        cupIAt S (2 * n - N / 2) (2 * n - N / 2) k m
          (cupIAt S n n (N / 2) (2 * n - N / 2) a a) (cupIAt S n n (N / 2) (2 * n - N / 2) a a)
    else 0
  have hsplit : (∑ p ∈ Finset.range (N + 1), g p) + diag =
      ∑ p ∈ (Finset.range (N + 1)).filter (fun p => 2 * p < N), (g p + g (N - p)) := by
    let Slt := (Finset.range (N + 1)).filter (fun p => 2 * p < N)
    let Sgt := (Finset.range (N + 1)).filter (fun p => N < 2 * p)
    let Seq := (Finset.range (N + 1)).filter (fun p => 2 * p = N)
    have hgt_eq : ∑ p ∈ Sgt, g p = ∑ p ∈ Slt, g (N - p) :=
      Finset.sum_bij (fun p _ => N - p)
        (fun p hp => by simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_range] at hp ⊢; omega)
        (fun p₁ hp₁ p₂ hp₂ h => by simp only [Sgt, Finset.mem_filter, Finset.mem_range] at hp₁ hp₂; omega)
        (fun p hp => ⟨N - p, by simp only [Sgt, Slt, Finset.mem_filter, Finset.mem_range] at hp ⊢; omega,
          by simp only [Slt, Finset.mem_filter, Finset.mem_range] at hp; omega⟩)
        (fun p hp => by simp only [Sgt, Finset.mem_filter, Finset.mem_range] at hp; rw [show N - (N - p) = p by omega])
    have heq_eq : ∑ p ∈ Seq, g p = diag := by
      by_cases hev : N % 2 = 0
      · have hSeq : Seq = {N / 2} := by ext p; simp only [Seq, Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]; omega
        rw [hSeq, Finset.sum_singleton]; funext σ
        have hN2 : N - N / 2 = N / 2 := by omega
        simp only [g, diag, Pi.smul_apply, smul_eq_mul, evalChain4_iterDiag]
        by_cases hle : N / 2 ≤ n
        · rw [if_pos ⟨hle, by omega⟩, if_pos ⟨hev, hle⟩, Nat.cast_mul, hN2, zmod2_mul_self]; rfl
        · rw [if_neg (fun h => hle h.1), if_neg (fun h => hle h.2), mul_zero]; rfl
      · have hSeq : Seq = ∅ := by ext p; simp only [Seq, Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]; omega
        rw [hSeq, Finset.sum_empty, show diag = 0 from if_neg (fun h => hev h.1)]
    have hpart : ∑ p ∈ Finset.range (N + 1), g p = (∑ p ∈ Slt, g p) + (∑ p ∈ Sgt, g p) + (∑ p ∈ Seq, g p) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (N + 1)) (fun p => 2 * p = N) g, add_comm]; congr 1
      rw [← Finset.sum_filter_add_sum_filter_not ((Finset.range (N + 1)).filter (fun p => ¬ 2 * p = N)) (fun p => 2 * p < N) g]
      congr 1 <;> (refine Finset.sum_congr ?_ (fun _ _ => rfl); ext p; simp only [Slt, Sgt, Finset.mem_filter, Finset.mem_range]; omega)
    rw [hpart, hgt_eq, heq_eq, add_assoc, show diag + diag = 0 from funext fun σ => zmod2_add_self _,
      add_zero, Finset.sum_add_distrib]
  rw [hphi, hsplit]; refine Submodule.sum_mem _ fun p hp => ?_
  have hgp : g p + g (N - p) = ((Nat.choose p j * Nat.choose (N - p) j : ℕ) : ZMod 2) •
      ((fun σ => evalChain4 S a a (iterDiag k p (N - p) m) σ) + (fun σ => evalChain4 S a a (iterDiag k (N - p) p m) σ)) := by
    simp only [Finset.mem_filter, Finset.mem_range] at hp
    simp only [g, show N - (N - p) = p by omega, Nat.mul_comm (Nat.choose (N - p) j), ← smul_add]
  rw [hgp]; refine Submodule.smul_mem _ _ ?_
  by_cases hpq : p ≤ n ∧ N - p ≤ n
  · have h1 : (fun σ => evalChain4 S a a (iterDiag k p (N - p) m) σ) =
        cupIAt S (2 * n - p) (2 * n - (N - p)) k m (cupIAt S n n p (2 * n - p) a a) (cupIAt S n n (N - p) (2 * n - (N - p)) a a) := by
      funext σ; rw [evalChain4_iterDiag, if_pos hpq]
    have h2 : (fun σ => evalChain4 S a a (iterDiag k (N - p) p m) σ) =
        cupIAt S (2 * n - (N - p)) (2 * n - p) k m (cupIAt S n n (N - p) (2 * n - (N - p)) a a) (cupIAt S n n p (2 * n - p) a a) := by
      funext σ; rw [evalChain4_iterDiag, if_pos ⟨hpq.2, hpq.1⟩]
    rw [h1, h2]
    exact cupIAt_symm_diff_mem_coboundary S _ _
      (cupIAt_self_cocycle S n p (2 * n - p) a ha) (cupIAt_self_cocycle S n (N - p) (2 * n - (N - p)) a ha)
  · have h0 : (fun σ => evalChain4 S a a (iterDiag k p (N - p) m) σ) +
        (fun σ => evalChain4 S a a (iterDiag k (N - p) p m) σ) = 0 := by
      funext σ
      simp only [Pi.add_apply, Pi.zero_apply, evalChain4_iterDiag, if_neg hpq,
        if_neg (fun h : N - p ≤ n ∧ p ≤ n => hpq ⟨h.2, h.1⟩), add_zero]
    rw [h0]; exact Submodule.zero_mem _

/-! ## Bullett–Macdonald Symmetry Theorem `ademSum_symm` -/

/-- The coefficient of `x^r y^s` (`r + s + d = 3 * n`) in the Bullett–Macdonald polynomial
`F_d(x, y) = ∑_{b = 0}^d Sq^{d - b} Sq^b (x) · y^{n + 2b - d} · (x(x + y))^{n - b}`. -/
def ademSum (S : SimplicialFaceComplex.{u}) (n d r : ℕ) (x : Cohomology S n) :
    Cohomology S (n + d) :=
  ∑ b ∈ Finset.range (d + 1),
    if h : b ≤ d ∧ b ≤ n ∧ r ≤ 2 * (n - b) then
      ((Nat.choose (n - b) (2 * (n - b) - r) : ℕ) : ZMod 2) •
        cohomologyCast (by omega) (sq S (n + b) (d - b) (sq S n b x))
    else 0

private lemma cupIAt_eq_zero_of_gt (S : SimplicialFaceComplex.{u}) {p q i m : ℕ}
    (h : p < i) (a : Cochain S p) (b : Cochain S q) : cupIAt S p q i m a b = 0 := by
  funext σ; simp only [cupIAt, Pi.zero_apply]; refine Finset.sum_eq_zero fun U hU => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hU
  have hle : i + 1 ≤ (cupASet U).card := hU ▸ Finset.card_le_card (subset_cupASet U)
  rw [show evalFace S a (cupASet U) σ = 0 from dif_neg (by omega), zero_mul]

private lemma cohomologyClass_sum {S : SimplicialFaceComplex.{u}} {m : ℕ} {ι : Type*}
    (s : Finset ι) (f : ι → Cochain S m) (hf : ∀ i, coboundary S m (f i) = 0) :
    cohomologyClass (∑ i ∈ s, f i) (by rw [map_sum]; exact Finset.sum_eq_zero fun i _ => hf i) =
      ∑ i ∈ s, cohomologyClass (f i) (hf i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih => simp only [Finset.sum_insert ha]; rw [← ih]; rfl

private lemma evalChain4_ademL_cocycle (S : SimplicialFaceComplex.{u}) {n m r s : ℕ}
    (a : Cochain S n) (ha : coboundary S n a = 0) :
    coboundary S m (fun σ => evalChain4 S a a (ademL r s m) σ) = 0 := by
  funext σ; rw [← evalChain4_pushBdry S a a (ademL r s) σ]
  have h1 : evalChain4 S a a (bdry4 (ademL r s (m + 1)) + pushBdry (ademL r s) (m + 1)) σ =
      evalChain4 S a a (pushBdry (ademL r s) (m + 1)) σ := by
    rw [evalChain4_add, evalChain4_bdry4_eq_zero S a a ha ha, zero_add]
  rw [← h1, bdry4_ademL, evalChain4_add]
  cases r <;> cases s <;>
    (simp only [evalChain4_zero, evalChain4_add, evalChain4_g1, evalChain4_swap4, zmod2_add_self, add_zero]; rfl)

private lemma evalChain4_ademL_class (S : SimplicialFaceComplex.{u}) {n d r s : ℕ}
    (h : r + s + d = 3 * n) (a : Cochain S n) (ha : coboundary S n a = 0) :
    cohomologyClass (fun σ => evalChain4 S a a (ademL r s (n + d)) σ)
      (evalChain4_ademL_cocycle S a ha) = ademSum S n d r (cohomologyClass a ha) := by
  let diagC (j : ℕ) : Cochain S (n + d) :=
    if (r + j) % 2 = 0 ∧ (r + j) / 2 ≤ n then
      ((Nat.choose ((r + j) / 2) j : ℕ) : ZMod 2) •
        cupIAt S (2 * n - (r + j) / 2) (2 * n - (r + j) / 2) (s - j) (n + d)
          (cupIAt S n n ((r + j) / 2) (2 * n - (r + j) / 2) a a)
          (cupIAt S n n ((r + j) / 2) (2 * n - (r + j) / 2) a a)
    else 0
  have hdiagC_coc : ∀ j, coboundary S (n + d) (diagC j) = 0 := fun j => by
    unfold diagC; split_ifs
    · rw [map_smul, cupIAt_self_cocycle S _ _ _ _ (cupIAt_self_cocycle S n _ _ a ha), smul_zero]
    · exact map_zero _
  have hdiff : (fun σ => evalChain4 S a a (ademL r s (n + d)) σ) + ∑ j ∈ Finset.range (s + 1), diagC j ∈
      Coboundary S (n + d) := by
    have hL : (fun σ => evalChain4 S a a (ademL r s (n + d)) σ) =
        ∑ j ∈ Finset.range (s + 1), (fun σ => evalChain4 S a a (phiLayer j r (s - j) (n + d)) σ) := by
      funext σ; simp only [ademL, evalChain4_sum, Finset.sum_apply]
    rw [hL, ← Finset.sum_add_distrib]
    exact Submodule.sum_mem _ fun j _ => evalChain4_phiLayer_diff_mem S a ha
  rw [(cohomologyClass_eq_iff _ _ _ (by rw [map_sum]; exact Finset.sum_eq_zero fun j _ => hdiagC_coc j)).mpr hdiff,
    cohomologyClass_sum _ _ hdiagC_coc]
  unfold ademSum
  have hterm_b : ∀ b ∈ Finset.range (d + 1),
      (if hb : b ≤ d ∧ b ≤ n ∧ r ≤ 2 * (n - b) then
          ((Nat.choose (n - b) (2 * (n - b) - r) : ℕ) : ZMod 2) •
            cohomologyCast (by omega) (sq S (n + b) (d - b) (sq S n b (cohomologyClass a ha)))
        else 0) =
      if b ≤ n ∧ r ≤ 2 * (n - b) ∧ 2 * (n - b) - r ≤ s then
        cohomologyClass (diagC (2 * (n - b) - r)) (hdiagC_coc _)
      else 0 := by
    intro b hb; rw [Finset.mem_range] at hb
    by_cases h1 : b ≤ n ∧ r ≤ 2 * (n - b)
    · rcases h1 with ⟨hbn, hrb⟩
      by_cases h2 : 2 * (n - b) - r ≤ s
      · rw [dif_pos ⟨by omega, hbn, hrb⟩, if_pos ⟨hbn, hrb, h2⟩, sq_class_of_le S hbn a ha,
          sq_class_of_le S (by omega : d - b ≤ n + b)]
        have hdiag_eq : diagC (2 * (n - b) - r) =
            ((Nat.choose (n - b) (2 * (n - b) - r) : ℕ) : ZMod 2) •
              cupIAt S (n + b) (n + b) ((n + b) - (d - b)) (n + d)
                (cupIAt S n n (n - b) (n + b) a a) (cupIAt S n n (n - b) (n + b) a a) := by
          unfold diagC; rw [if_pos ⟨by omega, by omega⟩, show (r + (2 * (n - b) - r)) / 2 = n - b by omega,
            show 2 * n - (n - b) = n + b by omega, show s - (2 * (n - b) - r) = (n + b) - (d - b) by omega]
        have hcc : ∀ (m' : ℕ) (hm' : (n + b) + (d - b) = m'),
            cohomologyCast hm' (cohomologyClass (cupIAt S (n + b) (n + b) ((n + b) - (d - b)) ((n + b) + (d - b))
              (cupIAt S n n (n - b) (n + b) a a) (cupIAt S n n (n - b) (n + b) a a))
              (cupIAt_self_cocycle S _ _ _ _ (cupIAt_self_cocycle S n _ _ a ha))) =
            cohomologyClass (cupIAt S (n + b) (n + b) ((n + b) - (d - b)) m'
              (cupIAt S n n (n - b) (n + b) a a) (cupIAt S n n (n - b) (n + b) a a))
              (cupIAt_self_cocycle S _ _ _ _ (cupIAt_self_cocycle S n _ _ a ha)) := by rintro _ rfl; rfl
        rw [hcc (n + d) (by omega), ← cohomologyClass_smul]; simp only [hdiag_eq]
      · rw [dif_pos ⟨by omega, hbn, hrb⟩, if_neg (fun h' => h2 h'.2.2), sq_of_gt S (by omega : n + b < d - b), map_zero, smul_zero]
    · rw [dif_neg (fun h' => h1 ⟨h'.2.1, h'.2.2⟩), if_neg (fun h' => h1 ⟨h'.1, h'.2.1⟩)]
  rw [Finset.sum_congr rfl hterm_b]
  have hvanish : ∀ j ∈ Finset.range (s + 1),
      ¬ ((r + j) % 2 = 0 ∧ (r + j) / 2 ≤ n ∧ n - (r + j) / 2 ≤ d) →
      cohomologyClass (diagC j) (hdiagC_coc j) = 0 := by
    intro j hj hnot; rw [Finset.mem_range] at hj
    by_cases h1 : (r + j) % 2 = 0 ∧ (r + j) / 2 ≤ n
    · have h0 : diagC j = 0 := by unfold diagC; rw [if_pos h1, cupIAt_eq_zero_of_gt S (by omega), smul_zero]
      rw [cohomologyClass_eq_zero_iff, h0]; exact Submodule.zero_mem _
    · have h0 : diagC j = 0 := by unfold diagC; rw [if_neg h1]
      rw [cohomologyClass_eq_zero_iff, h0]; exact Submodule.zero_mem _
  rw [← Finset.sum_filter_of_ne (p := fun j => (r + j) % 2 = 0 ∧ (r + j) / 2 ≤ n ∧ n - (r + j) / 2 ≤ d)
        (fun j hj hne => by by_contra h'; exact hne (hvanish j hj h')), ← Finset.sum_filter]
  refine Finset.sum_bij (fun j _ => n - (r + j) / 2)
    (fun j hj => by simp only [Finset.mem_filter, Finset.mem_range] at hj ⊢; omega)
    (fun j₁ hj₁ j₂ hj₂ heq => by simp only [Finset.mem_filter, Finset.mem_range] at hj₁ hj₂; omega)
    (fun b hb => by simp only [Finset.mem_filter, Finset.mem_range] at hb; exact ⟨2 * (n - b) - r, by simp only [Finset.mem_filter, Finset.mem_range]; omega, by omega⟩)
    (fun j hj => by simp only [Finset.mem_filter, Finset.mem_range] at hj; rw [show 2 * (n - (n - (r + j) / 2)) - r = j by omega])

/-- **Master Bullett–Macdonald Symmetry Theorem:** for every simplicial face complex `S`,
degrees `n, d, r, s` with `r + s + d = 3 * n`, and cohomology class `x ∈ H^n(S; ZMod 2)`,
`ademSum S n d r x = ademSum S n d s x`. -/
theorem ademSum_symm (S : SimplicialFaceComplex.{u}) {n d r s : ℕ}
    (h : r + s + d = 3 * n) (x : Cohomology S n) :
    ademSum S n d r x = ademSum S n d s x := by
  refine Submodule.Quotient.induction_on _ x fun ⟨a, ha⟩ => ?_
  have ha0 : coboundary S n a = 0 := ha
  change ademSum S n d r (cohomologyClass a ha0) = ademSum S n d s (cohomologyClass a ha0)
  rw [← evalChain4_ademL_class S h a ha0, ← evalChain4_ademL_class S (by omega : s + r + d = 3 * n) a ha0,
    cohomologyClass_eq_iff]
  have hcb : ∀ m : ℕ,
      (fun σ => evalChain4 S a a (ademL r s m) σ) + (fun σ => evalChain4 S a a (ademL s r m) σ) ∈
        Coboundary S m := fun m => by
    have heval : ∀ σ : S.simplex m,
        evalChain4 S a a (ademL r s m) σ + evalChain4 S a a (ademL s r m) σ =
          evalChain4 S a a (pushBdry (ademH r s) m) σ := fun σ => by
      have h1 := congrArg (fun c => evalChain4 S a a c σ) (ademH_props r s m).2.2
      simp only [evalChain4_add, evalChain4_bdry4_eq_zero S a a ha0 ha0, zero_add, ademR, evalChain4_shuffle23] at h1
      cases r <;> cases s <;>
        simp only [evalChain4_zero, evalChain4_add, evalChain4_g1, evalChain4_swap4, zmod2_add_self, add_zero] at h1 ⊢ <;>
        exact h1.symm
    cases m with
    | zero =>
      change (fun σ => evalChain4 S a a (ademL r s 0) σ) + (fun σ => evalChain4 S a a (ademL s r 0) σ) = 0
      funext σ; change evalChain4 S a a (ademL r s 0) σ + evalChain4 S a a (ademL s r 0) σ = 0
      rw [heval σ, pushBdry]; simp [evalChain4]
    | succ m' =>
      refine ⟨fun τ => evalChain4 S a a (ademH r s m') τ, ?_⟩
      funext σ; rw [← evalChain4_pushBdry S a a (ademH r s) σ, ← heval σ]; rfl
  exact hcb (n + d)

/-! ## Elementary `(t(1 + t))`-Cancellation and Low-Degree Adem Relations -/

private def chooseSeq (i r : ℕ) : ZMod 2 := if r ≤ 2 * i then ((Nat.choose i (2 * i - r) : ℕ) : ZMod 2) else 0
private def shift1 {M : Type u} [AddCommGroup M] (f : ℕ → M) (r : ℕ) : M := f r + match r with | 0 => 0 | r' + 1 => f r'
private def shiftT {M : Type u} [AddCommGroup M] (f : ℕ → M) (r : ℕ) : M := match r with | 0 => 0 | r' + 1 => f r'
private def stepPoly {M : Type u} [AddCommGroup M] (f : ℕ → M) : ℕ → M := shiftT (shift1 f)
private def revPoly {M : Type u} [AddCommGroup M] (N : ℕ) (f : ℕ → M) (r : ℕ) : M := if r ≤ N then f (N - r) else 0

private lemma stepPoly_injective {M : Type u} [AddCommGroup M] : Function.Injective (stepPoly (M := M)) := by
  have h1 : Function.Injective (shift1 (M := M)) := fun f g h => funext fun r => by
    induction r with
    | zero => simpa [shift1] using congrFun h 0
    | succ r ih => have hs := congrFun h (r + 1); simp only [shift1, ih] at hs; exact add_right_cancel hs
  exact Function.Injective.comp (fun f g h => funext fun r => congrFun h (r + 1)) h1

private lemma stepPoly_revPoly {M : Type u} [AddCommGroup M] (N : ℕ) (f : ℕ → M)
    (hsupp : ∀ r, N < r → f r = 0) : revPoly (N + 3) (stepPoly f) = stepPoly (revPoly N f) := by
  funext r; cases r with
  | zero =>
    simp only [revPoly, stepPoly, shiftT, shift1, Nat.zero_le, ↓reduceIte, Nat.sub_zero]
    rw [hsupp (N + 2) (by omega), hsupp (N + 1) (by omega), add_zero]
  | succ r' => cases r' with
    | zero =>
      simp only [revPoly, stepPoly, shiftT, shift1]
      rw [if_pos (by omega), if_pos (by omega), show N + 3 - 1 = (N + 1) + 1 by omega]
      simp only [hsupp (N + 1) (by omega), Nat.sub_zero, zero_add, add_zero]
    | succ r'' =>
      simp only [revPoly, stepPoly, shiftT, shift1]
      by_cases h1 : r'' + 2 ≤ N + 3
      · rw [if_pos h1]
        by_cases h2 : r'' + 1 ≤ N
        · rw [if_pos h2, if_pos (by omega : r'' ≤ N), show N + 3 - (r'' + 2) = (N - r'') + 1 by omega]
          dsimp only; rw [show N - r'' = (N - (r'' + 1)) + 1 by omega]; exact add_comm _ _
        · by_cases h3 : r'' = N
          · rw [h3, if_neg (by omega), if_pos (le_refl N), zero_add, Nat.sub_self, show N + 3 - (N + 2) = 1 by omega]; simp only [add_zero]
          · have h4 : r'' = N + 1 := by omega
            rw [h4, if_neg (by omega), if_neg (by omega), add_zero, show N + 3 - (N + 1 + 2) = 0 by omega]
      · rw [if_neg h1, if_neg (by omega), if_neg (by omega), add_zero]

private lemma stepPoly_chooseSeq {M : Type u} [AddCommGroup M] [Module (ZMod 2) M] (i : ℕ) (v : M) :
    stepPoly (fun r => chooseSeq i r • v) = fun r => chooseSeq (i + 1) r • v := by
  funext r; cases r with
  | zero =>
    simp only [stepPoly, shiftT, chooseSeq]
    rw [if_pos (Nat.zero_le _), Nat.sub_zero, Nat.choose_eq_zero_of_lt (by omega : i + 1 < 2 * (i + 1)), Nat.cast_zero, zero_smul]
  | succ r' => cases r' with
    | zero =>
      simp only [stepPoly, shiftT, shift1, chooseSeq]
      rw [if_pos (Nat.zero_le _), if_pos (by omega : 1 ≤ 2 * (i + 1)), add_zero, Nat.sub_zero]
      cases i with
      | zero => simp
      | succ i' => rw [Nat.choose_eq_zero_of_lt (by omega : i' + 1 < 2 * (i' + 1)), Nat.choose_eq_zero_of_lt (by omega : i' + 2 < 2 * (i' + 2) - 1)]
    | succ r'' =>
      simp only [stepPoly, shiftT, shift1, chooseSeq]
      by_cases h : r'' + 2 ≤ 2 * (i + 1)
      · rw [if_pos h]
        by_cases h1 : r'' + 1 ≤ 2 * i
        · rw [if_pos h1, if_pos (by omega : r'' ≤ 2 * i), ← add_smul, ← Nat.cast_add,
            show 2 * i - r'' = (2 * i - (r'' + 1)) + 1 by omega, show 2 * (i + 1) - (r'' + 2) = (2 * i - (r'' + 1)) + 1 by omega,
            Nat.choose_succ_succ, Nat.succ_eq_add_one]
        · have heq : r'' = 2 * i := by omega
          rw [heq, if_neg (by omega), if_pos (le_refl _), zero_smul, zero_add, Nat.sub_self,
            show 2 * (i + 1) - (2 * i + 2) = 0 by omega, Nat.choose_zero_right, Nat.choose_zero_right]
      · rw [if_neg h, if_neg (by omega), if_neg (by omega), zero_smul, add_zero]

private lemma stepPoly_sum {M : Type u} [AddCommGroup M] {ι : Type*} (s : Finset ι) (f : ι → ℕ → M) :
    stepPoly (fun r => ∑ i ∈ s, f i r) = fun r => ∑ i ∈ s, stepPoly (f i) r := by
  funext r; cases r with | zero => simp [stepPoly, shiftT] | succ r' => cases r' <;> simp [stepPoly, shiftT, shift1, Finset.sum_add_distrib]

private def ademPoly (S : SimplicialFaceComplex.{u}) (n d r : ℕ) (x : Cohomology S n) : Cohomology S (n + d) :=
  ∑ b ∈ Finset.range (d + 1), if hb : b ≤ d then chooseSeq (d - b) r • cohomologyCast (by omega) (sq S (n + b) (d - b) (sq S n b x)) else 0

private lemma ademPoly_symm (S : SimplicialFaceComplex.{u}) {n d : ℕ} (hdn : d ≤ n) (x : Cohomology S n) (r : ℕ) (hr : r ≤ 2 * d) :
    ademPoly S n d r x = ademPoly S n d (2 * d - r) x := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hdn
  have hiter : ∀ j : ℕ, stepPoly^[j] (fun r => ademPoly S (d + k) d r x) =
      fun r => ∑ b ∈ Finset.range (d + 1), if hb : b ≤ d then chooseSeq (d + j - b) r • cohomologyCast (by omega) (sq S (d + k + b) (d - b) (sq S (d + k) b x)) else 0 := by
    intro j; induction j with
    | zero => simp [ademPoly]
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih, stepPoly_sum]; funext r
      refine Finset.sum_congr rfl fun b hb => ?_; rw [Finset.mem_range] at hb
      have hbd : b ≤ d := by omega
      simp only [hbd, ↓reduceDIte]
      rw [show d + (j + 1) - b = (d + j - b) + 1 by omega]; exact congrFun (stepPoly_chooseSeq (d + j - b) _) r
  have hmatch : stepPoly^[k] (fun r => ademPoly S (d + k) d r x) = fun r => ademSum S (d + k) d r x := by
    rw [hiter k]; funext r; unfold ademSum
    refine Finset.sum_congr rfl fun b hb => ?_; rw [Finset.mem_range] at hb
    have hbd : b ≤ d := by omega
    by_cases hr2 : r ≤ 2 * (d + k - b)
    · rw [dif_pos hbd, dif_pos ⟨hbd, by omega, hr2⟩, chooseSeq, if_pos hr2]
    · rw [dif_pos hbd, dif_neg (fun h => hr2 h.2.2), chooseSeq, if_neg hr2, zero_smul]
  have hrev_k : revPoly (2 * d + 3 * k) (stepPoly^[k] (fun r => ademPoly S (d + k) d r x)) = stepPoly^[k] (fun r => ademPoly S (d + k) d r x) := by
    rw [hmatch]; funext r; unfold revPoly
    by_cases hrk : r ≤ 2 * d + 3 * k
    · rw [if_pos hrk]; exact ademSum_symm S (by omega : (2 * d + 3 * k - r) + r + d = 3 * (d + k)) x
    · rw [if_neg hrk]; symm; unfold ademSum; refine Finset.sum_eq_zero fun b hb => ?_; rw [Finset.mem_range] at hb; rw [dif_neg (fun h => hrk (by omega))]
  have hcancel : ∀ (j : ℕ) (f : ℕ → Cohomology S (d + k + d)), (∀ r, 2 * d < r → f r = 0) →
      revPoly (2 * d + 3 * j) (stepPoly^[j] f) = stepPoly^[j] f → revPoly (2 * d) f = f := by
    intro j; induction j with
    | zero => intro f _ h; simpa using h
    | succ j ih =>
      intro f hsupp hrev
      have hsupp_j : ∀ r, 2 * d + 3 * j < r → stepPoly^[j] f r = 0 := by
        clear ih hrev; induction j with
        | zero => simpa using hsupp
        | succ j' ih' =>
          intro r hr; rw [Function.iterate_succ_apply']
          cases r with
          | zero => rfl
          | succ r' => cases r' with
            | zero => omega
            | succ r'' => simp only [stepPoly, shiftT, shift1]; rw [ih' (r'' + 1) (by omega), ih' r'' (by omega), add_zero]
      rw [Function.iterate_succ_apply', show 2 * d + 3 * (j + 1) = (2 * d + 3 * j) + 3 by omega,
        stepPoly_revPoly (2 * d + 3 * j) (stepPoly^[j] f) hsupp_j] at hrev
      exact ih f hsupp (stepPoly_injective hrev)
  have hsupp0 : ∀ r, 2 * d < r → ademPoly S (d + k) d r x = 0 := fun r hr => by
    unfold ademPoly; refine Finset.sum_eq_zero fun b hb => ?_; rw [Finset.mem_range] at hb
    rw [dif_pos (by omega), chooseSeq, if_neg (by omega), zero_smul]
  have hr0 := congrFun (hcancel k (fun r => ademPoly S (d + k) d r x) hsupp0 hrev_k) r
  simp only [revPoly, hr, ↓reduceIte] at hr0; exact hr0.symm

/-- Low-degree Adem relation `Sq¹ Sq¹ = 0` on mod-2 cohomology of any `SimplicialFaceComplex`. -/
theorem sq_one_sq_one (S : SimplicialFaceComplex.{u}) (n : ℕ) (x : Cohomology S n) :
    sq S (n + 1) 1 (sq S n 1 x) = 0 := by
  rcases n with _ | _ | n'
  · rw [sq_of_gt S (by omega : 0 < 1), map_zero]
  · have h := ademSum_symm S (n := 1) (d := 2) (r := 0) (s := 1) (by omega) x
    simp only [ademSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.reduceSub, Nat.reduceMul,
      Nat.reduceAdd, Nat.reduceLeDiff, and_self, and_false, false_and, ↓reduceDIte, Nat.choose_self,
      show Nat.choose 1 2 = 0 by decide, Nat.cast_zero, Nat.cast_one, one_smul, add_zero,
      sq_of_gt S (by omega : 1 + 0 < 2), map_zero, smul_zero, cohomologyCast_rfl] at h
    exact h
  · have h := ademPoly_symm S (n := n' + 2) (d := 2) (by omega) x 1 (by omega)
    simp only [ademPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, chooseSeq, Nat.reduceSub,
      Nat.reduceMul, Nat.reduceLeDiff, ↓reduceDIte, ↓reduceIte, show Nat.choose 2 3 = 0 by decide, show Nat.choose 1 1 = 1 by decide,
      show ((Nat.choose 2 1 : ℕ) : ZMod 2) = 0 by decide, Nat.cast_zero, Nat.cast_one, zero_smul, one_smul, add_zero,
      cohomologyCast_rfl] at h
    exact h

/-- Low-degree Adem relation `Sq¹ Sq² = Sq³` on mod-2 cohomology of any `SimplicialFaceComplex`. -/
theorem sq_one_sq_two (S : SimplicialFaceComplex.{u}) (n : ℕ) (x : Cohomology S n) :
    sq S (n + 2) 1 (sq S n 2 x) = cohomologyCast (by omega) (sq S n 3 x) := by
  rcases n with _ | _ | _ | n'
  · rw [sq_of_gt S (by omega : 0 < 2), sq_of_gt S (by omega : 0 < 3), map_zero, map_zero]
  · rw [sq_of_gt S (by omega : 1 < 2), sq_of_gt S (by omega : 1 < 3), map_zero, map_zero]
  · have h := ademSum_symm S (n := 2) (d := 3) (r := 0) (s := 3) (by omega) x
    rw [sq_of_gt S (by omega : 2 < 3), map_zero]
    simp only [ademSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.reduceSub, Nat.reduceMul,
      Nat.reduceAdd, Nat.reduceLeDiff, and_self, and_false, false_and, ↓reduceDIte, Nat.choose_zero_right,
      show Nat.choose 2 4 = 0 by decide, show Nat.choose 1 2 = 0 by decide, show Nat.choose 2 1 = 2 by decide,
      show ((2 : ℕ) : ZMod 2) = 0 by decide, Nat.cast_zero, Nat.cast_one, zero_smul, one_smul, add_zero,
      sq_of_gt S (by omega : 2 + 0 < 3), map_zero, smul_zero, cohomologyCast_rfl] at h
    exact h
  · have h := ademPoly_symm S (n := n' + 3) (d := 3) (by omega) x 1 (by omega)
    simp only [ademPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, chooseSeq, Nat.reduceSub,
      Nat.reduceMul, Nat.reduceLeDiff, ↓reduceDIte, ↓reduceIte, show Nat.choose 3 5 = 0 by decide, show Nat.choose 2 3 = 0 by decide,
      show Nat.choose 1 1 = 1 by decide, show ((Nat.choose 3 1 : ℕ) : ZMod 2) = 1 by decide, Nat.cast_zero, Nat.cast_one,
      zero_smul, one_smul, add_zero, sq_zero, cohomologyCast_rfl] at h
    exact h

/-- Low-degree Adem relation `Sq¹ Sq³ = 0` on mod-2 cohomology of any `SimplicialFaceComplex`. -/
theorem sq_one_sq_three (S : SimplicialFaceComplex.{u}) (n : ℕ) (x : Cohomology S n) :
    sq S (n + 3) 1 (sq S n 3 x) = 0 := by
  rcases n with _ | _ | _ | _ | n'
  · rw [sq_of_gt S (by omega : 0 < 3), map_zero]
  · rw [sq_of_gt S (by omega : 1 < 3), map_zero]
  · rw [sq_of_gt S (by omega : 2 < 3), map_zero]
  · have h := ademSum_symm S (n := 3) (d := 4) (r := 0) (s := 5) (by omega) x
    simp only [ademSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.reduceSub, Nat.reduceMul,
      Nat.reduceAdd, Nat.reduceLeDiff, and_self, and_false, false_and, ↓reduceDIte, Nat.choose_zero_right,
      show Nat.choose 3 6 = 0 by decide, show Nat.choose 2 4 = 0 by decide, show Nat.choose 1 2 = 0 by decide,
      show ((Nat.choose 3 1 : ℕ) : ZMod 2) = 1 by decide, Nat.cast_zero, Nat.cast_one, zero_smul, one_smul, add_zero,
      sq_of_gt S (by omega : 3 + 0 < 4), map_zero, smul_zero, cohomologyCast_rfl] at h
    exact h
  · have h := ademPoly_symm S (n := n' + 4) (d := 4) (by omega) x 1 (by omega)
    simp only [ademPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, chooseSeq, Nat.reduceSub,
      Nat.reduceMul, Nat.reduceLeDiff, ↓reduceDIte, ↓reduceIte, show Nat.choose 4 7 = 0 by decide, show Nat.choose 3 5 = 0 by decide,
      show Nat.choose 2 3 = 0 by decide, show Nat.choose 1 1 = 1 by decide, show ((Nat.choose 4 1 : ℕ) : ZMod 2) = 0 by decide,
      Nat.cast_zero, Nat.cast_one, zero_smul, one_smul, add_zero, cohomologyCast_rfl] at h
    exact h

/-- Low-degree Adem relation `Sq² Sq² = Sq³ Sq¹` on mod-2 cohomology of any `SimplicialFaceComplex`. -/
theorem sq_two_sq_two (S : SimplicialFaceComplex.{u}) (n : ℕ) (x : Cohomology S n) :
    sq S (n + 2) 2 (sq S n 2 x) = cohomologyCast (by omega) (sq S (n + 1) 3 (sq S n 1 x)) := by
  rcases n with _ | _ | _ | _ | n'
  · rw [sq_of_gt S (by omega : 0 < 2), sq_of_gt S (by omega : 0 < 1), map_zero, map_zero, map_zero]
  · rw [sq_of_gt S (by omega : 1 < 2), sq_of_gt S (by omega : 1 + 1 < 3), map_zero, map_zero]
  · have h := ademSum_symm S (n := 2) (d := 4) (r := 0) (s := 2) (by omega) x
    simp only [ademSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.reduceSub, Nat.reduceMul,
      Nat.reduceAdd, Nat.reduceLeDiff, and_self, and_false, false_and, ↓reduceDIte, Nat.choose_zero_right,
      show Nat.choose 2 4 = 0 by decide, show Nat.choose 1 2 = 0 by decide, show ((Nat.choose 2 2 : ℕ) : ZMod 2) = 1 by decide,
      Nat.cast_zero, Nat.cast_one, zero_smul, one_smul, add_zero, sq_of_gt S (by omega : 2 + 0 < 4), map_zero, smul_zero,
      cohomologyCast_rfl] at h
    exact h
  · have h := ademSum_symm S (n := 3) (d := 4) (r := 1) (s := 4) (by omega) x
    simp only [ademSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.reduceSub, Nat.reduceMul,
      Nat.reduceAdd, Nat.reduceLeDiff, and_self, and_false, ↓reduceDIte, Nat.choose_zero_right, Nat.choose_self,
      show Nat.choose 3 5 = 0 by decide, show Nat.choose 2 3 = 0 by decide, show ((Nat.choose 3 2 : ℕ) : ZMod 2) = 1 by decide,
      Nat.cast_zero, Nat.cast_one, zero_smul, one_smul, add_zero, sq_of_gt S (by omega : 3 + 0 < 4), map_zero, smul_zero,
      cohomologyCast_rfl] at h
    exact h
  · have h := ademPoly_symm S (n := n' + 4) (d := 4) (by omega) x 2 (by omega)
    have h13 : sq S ((n' + 4) + 3) 1 (sq S (n' + 4) 3 x) = 0 := sq_one_sq_three S (n' + 4) x
    simp only [ademPoly, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, chooseSeq, Nat.reduceSub,
      Nat.reduceMul, Nat.reduceLeDiff, ↓reduceDIte, ↓reduceIte, show Nat.choose 4 6 = 0 by decide, show Nat.choose 3 4 = 0 by decide,
      show Nat.choose 2 2 = 1 by decide, show Nat.choose 1 0 = 1 by decide, show ((Nat.choose 4 2 : ℕ) : ZMod 2) = 0 by decide,
      show Nat.choose 3 0 = 1 by decide, Nat.cast_zero, Nat.cast_one, zero_smul, one_smul, add_zero, h13, map_zero,
      cohomologyCast_rfl] at h
    exact h

/-! ## Concrete Non-Vacuous Sanity Check on `rp2Delta` -/

/-- Non-vacuous check on the minimal Δ-set model `rp2Delta` of `ℝℙ²`:
`Sq¹ [rp2Gen] ≠ 0`, while `Sq¹ (Sq¹ [rp2Gen]) = 0`, `Sq¹ (Sq² [rp2Gen]) = Sq³ [rp2Gen]`,
and `Sq² (Sq² [rp2Gen]) = Sq³ (Sq¹ [rp2Gen])`. -/
theorem rp2_low_adem_sanity :
    sq rp2Delta 1 1 rp2Class ≠ 0 ∧
      sq rp2Delta 2 1 (sq rp2Delta 1 1 rp2Class) = 0 ∧
      sq rp2Delta 3 1 (sq rp2Delta 1 2 rp2Class) = cohomologyCast (by omega) (sq rp2Delta 1 3 rp2Class) ∧
      sq rp2Delta 3 2 (sq rp2Delta 1 2 rp2Class) =
        cohomologyCast (by omega) (sq rp2Delta 2 3 (sq rp2Delta 1 1 rp2Class)) :=
  ⟨rp2_sq_one_ne_zero, sq_one_sq_one rp2Delta 1 rp2Class, sq_one_sq_two rp2Delta 1 rp2Class,
    sq_two_sq_two rp2Delta 1 rp2Class⟩

end SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
