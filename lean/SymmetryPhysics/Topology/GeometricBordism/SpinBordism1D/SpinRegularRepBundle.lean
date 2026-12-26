/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ClassicalTangentialStructures
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.GrassmannianCohomology

/-!
# Equivariant Regular-Representation `Spin(k)` Bundle over `(ℝℙ⁴)³`

Constructs the `(ℤ/2)³`-regular-representation `Spin(k)` classifying map
`spinDicksonMap : (ℝℙ⁴)³ → BSpin(k, k * 125, m)` for every `k ≥ 8` and `m : ℕ`:

1. **Commuting order-2 generators in `Spin(k)` (`dicksonSpinGen`):** lifts the three generators of
   `(ℤ/2)³` acting diagonally on `ℝ⁸ ⊆ ℝ^k` via `{1,3,5,7}`, `{2,3,6,7}`, `{4,5,6,7}` to pairwise
   commuting involutions in `Spin(k)`, together with a simultaneous `+1`-fixed unit spinor
   `dicksonFixedSpinor` in `RealSpinorSphere k (m + 1)`.
2. **Triple Segre maps (`segreSph`, `segreRP`):** constructs `segreRP b : (ℝℙ⁴)³ → ℝℙ¹²⁴` for every
   `b : Fin 3 → Bool`.
3. **Equivariant classifying lift (`spinDicksonMap`):** lifts `(splitMap k 124) ∘ segreTuple` to
   `BSpin(k, k * 125, m)` and proves the exact classifying factorization `spinDicksonMap_comp_map`.
-/

noncomputable section

open Matrix FiberBundle Topology Metric Set Function CliffordAlgebra
open scoped BigOperators RealInnerProductSpace

namespace SymmetryPhysics.Topology.GeometricBordism.SpinLowerBound

open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.GrassmannianCohomology
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.Thom

/-! ### 1. Commuting Order-2 Generators of `(ℤ/2)³` in `Spin(k)` and Fixed Spinor -/

/-- Bit `r ∈ {0, 1, 2}` of index `i : Fin k` for `i < 8` (and `false` for `i ≥ 8`). -/
def dicksonBit (r : Fin 3) {k : ℕ} (i : Fin k) : Bool :=
  i.1 < 8 && ((i.1 / 2 ^ r.1) % 2 == 1)

/-- All three bits of index `i : Fin k`. -/
def dicksonBits {k : ℕ} (i : Fin k) : Fin 3 → Bool := fun r => dicksonBit r i

private def pinUnit {k : ℕ} (i : Fin k) : PinMinus k :=
  pinOfUnitVec false (EuclideanSpace.single i (1 : ℝ)) (by simp)

private def cliffUnit {k : ℕ} (i : Fin k) : RealClifford false k := (pinUnit i).1

private lemma cliffUnit_eq_ι {k : ℕ} (i : Fin k) :
    cliffUnit i = ι (euclidQuadForm (pinSign false) k) (EuclideanSpace.single i (1 : ℝ)) := rfl

private lemma cliffUnit_sq {k : ℕ} (i : Fin k) : cliffUnit i * cliffUnit i = -1 := by
  rw [cliffUnit_eq_ι, CliffordAlgebra.ι_sq_scalar]
  have hQ : euclidQuadForm (pinSign false) k (EuclideanSpace.single i (1 : ℝ)) = -1 := by
    change (-1 : ℝ) * ∑ j : Fin k, (EuclideanSpace.single i (1 : ℝ)) j * (EuclideanSpace.single i (1 : ℝ)) j = -1
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  rw [hQ, map_neg, map_one]

private lemma cliffUnit_swap {k : ℕ} {i j : Fin k} (hij : i ≠ j) :
    cliffUnit i * cliffUnit j = -(cliffUnit j * cliffUnit i) := by
  have hsum := ι_mul_ι_add_swap (Q := euclidQuadForm (pinSign false) k)
    (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ))
  have hpol : QuadraticMap.polar (euclidQuadForm (pinSign false) k)
      (EuclideanSpace.single i (1 : ℝ)) (EuclideanSpace.single j (1 : ℝ)) = 0 := by
    simp only [QuadraticMap.polar, euclidQuadForm, QuadraticMap.coe_mk, Pi.add_apply]
    have hmul : ∀ a : Fin k, (EuclideanSpace.single i (1 : ℝ)) a *
        (EuclideanSpace.single j (1 : ℝ)) a = 0 := fun a => by
      by_cases ha : a = i
      · subst ha; simp [hij]
      · simp [ha]
    have hlin : ∑ a : Fin k, (((EuclideanSpace.single i (1 : ℝ)) a + (EuclideanSpace.single j (1 : ℝ)) a) *
        ((EuclideanSpace.single i (1 : ℝ)) a + (EuclideanSpace.single j (1 : ℝ)) a)) =
        (∑ a : Fin k, (EuclideanSpace.single i (1 : ℝ)) a * (EuclideanSpace.single i (1 : ℝ)) a) +
        (∑ a : Fin k, (EuclideanSpace.single j (1 : ℝ)) a * (EuclideanSpace.single j (1 : ℝ)) a) := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => by linear_combination 2 * hmul a
    rw [hlin, mul_add]; ring
  rw [hpol, map_zero] at hsum; exact eq_neg_of_add_eq_zero_left hsum

private lemma pinToOrthogonal_pinUnit {k : ℕ} (j : Fin k) :
    (pinToOrthogonal false k (pinUnit j)).1 =
      Matrix.diagonal (fun i : Fin k => if i = j then (-1 : ℝ) else 1) := by
  ext i l
  have hsingle : ∀ a : Fin k, (EuclideanSpace.single a (1 : ℝ) : Fin k → ℝ) = Pi.single a (1 : ℝ) := fun a => by
    ext b; simp [Pi.single_apply]
  have h1 := pinToOrthogonal_mulVec false (pinUnit j) (Pi.single l (1 : ℝ))
  have hconj : involute (pinUnit j).1 * ι (euclidQuadForm (pinSign false) k) (Pi.single l (1 : ℝ)) *
      cliffAdj false (pinUnit j).1 =
      ι (euclidQuadForm (pinSign false) k) ((if l = j then (-1 : ℝ) else 1) • Pi.single l (1 : ℝ)) := by
    have hinv : involute (cliffUnit j) = -cliffUnit j := involute_ι _
    have hadj : cliffAdj false (cliffUnit j) = -cliffUnit j := by
      rw [cliffUnit_eq_ι j, cliffAdj_ι]; change (-1 : ℝ) • cliffUnit j = -cliffUnit j; rw [neg_one_smul]
    change involute (cliffUnit j) * ι _ (Pi.single l 1) * cliffAdj false (cliffUnit j) = _
    rw [← hsingle l, ← cliffUnit_eq_ι l, hinv, hadj, neg_mul, mul_neg, neg_mul, neg_neg,
      map_smul, ← cliffUnit_eq_ι l]
    by_cases hlj : l = j
    · subst hlj; rw [if_pos rfl, neg_one_smul, cliffUnit_sq, neg_mul, one_mul]
    · rw [if_neg hlj, one_smul, cliffUnit_swap (Ne.symm hlj), neg_mul, mul_assoc, cliffUnit_sq, mul_neg, mul_one, neg_neg]
  have h2 := congrArg (fun z => cliffordEquivSpinor false k z {i}) (h1.trans hconj)
  rw [cliffordEquivSpinor_ι_singleton, cliffordEquivSpinor_ι_singleton] at h2
  have hmul : ((pinToOrthogonal false k (pinUnit j)).1 *ᵥ Pi.single l (1 : ℝ)) i =
      (pinToOrthogonal false k (pinUnit j)).1 i l := by simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [← hmul, h2, Matrix.diagonal_apply]
  by_cases hil : i = l
  · subst hil; simp
  · simp [hil]

/-- Product of four unit vectors `e_a e_b e_c e_d ∈ Spin(k)`. -/
def spinQuad {k : ℕ} (a b c d : Fin k) : SpinGroup k :=
  ⟨pinUnit a * pinUnit b * pinUnit c * pinUnit d, by
    change involute (cliffUnit a * cliffUnit b * cliffUnit c * cliffUnit d) =
      cliffUnit a * cliffUnit b * cliffUnit c * cliffUnit d
    simp only [map_mul, cliffUnit_eq_ι, involute_ι, neg_mul, mul_neg, neg_neg]⟩

private lemma spinQuad_sq {k : ℕ} {a b c d : Fin k}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    spinQuad a b c d * spinQuad a b c d = 1 := by
  apply Subtype.ext; apply Subtype.ext
  change (cliffUnit a * cliffUnit b * cliffUnit c * cliffUnit d) *
    (cliffUnit a * cliffUnit b * cliffUnit c * cliffUnit d) = 1
  have hcomm : ∀ {x p q : Fin k}, x ≠ p → x ≠ q →
      cliffUnit x * (cliffUnit p * cliffUnit q) = (cliffUnit p * cliffUnit q) * cliffUnit x := by
    intro x p q hxp hxq
    calc cliffUnit x * (cliffUnit p * cliffUnit q)
        = (cliffUnit x * cliffUnit p) * cliffUnit q := (mul_assoc _ _ _).symm
      _ = -(cliffUnit p * (cliffUnit x * cliffUnit q)) := by rw [cliffUnit_swap hxp]; simp [mul_assoc]
      _ = (cliffUnit p * cliffUnit q) * cliffUnit x := by rw [cliffUnit_swap hxq]; simp [mul_assoc]
  calc (cliffUnit a * cliffUnit b * cliffUnit c * cliffUnit d) *
      (cliffUnit a * cliffUnit b * cliffUnit c * cliffUnit d)
      = (cliffUnit a * cliffUnit b * cliffUnit c) *
          (cliffUnit d * (cliffUnit a * cliffUnit b)) * cliffUnit c * cliffUnit d := by simp only [mul_assoc]
    _ = (cliffUnit a * cliffUnit b * cliffUnit c) * (cliffUnit a * cliffUnit b) *
          (cliffUnit d * cliffUnit c) * cliffUnit d := by rw [hcomm had.symm hbd.symm]; simp only [mul_assoc]
    _ = -((cliffUnit a * cliffUnit b * cliffUnit c) * (cliffUnit a * cliffUnit b) *
          cliffUnit c * (cliffUnit d * cliffUnit d)) := by rw [cliffUnit_swap hcd.symm]; simp only [mul_neg, neg_mul, mul_assoc]
    _ = (cliffUnit a * cliffUnit b) * (cliffUnit c * (cliffUnit a * cliffUnit b)) * cliffUnit c := by
          rw [cliffUnit_sq, mul_neg, mul_one, neg_neg]; simp only [mul_assoc]
    _ = (cliffUnit a * cliffUnit b) * (cliffUnit a * cliffUnit b) * (cliffUnit c * cliffUnit c) := by
          rw [hcomm hac.symm hbc.symm]; simp only [mul_assoc]
    _ = -((cliffUnit a * (cliffUnit b * cliffUnit a)) * cliffUnit b) := by
          rw [cliffUnit_sq, mul_neg, mul_one]; simp only [mul_assoc]
    _ = (cliffUnit a * cliffUnit a) * (cliffUnit b * cliffUnit b) := by
          rw [cliffUnit_swap hab.symm]; simp only [mul_neg, neg_mul, neg_neg, mul_assoc]
    _ = 1 := by rw [cliffUnit_sq, cliffUnit_sq]; simp

private lemma cliffUnit_comm {k : ℕ} (x y : Fin k) :
    cliffUnit x * cliffUnit y = (if x = y then (1 : ℝ) else -1) • (cliffUnit y * cliffUnit x) := by
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h, neg_one_smul, cliffUnit_swap h]

private lemma cliffUnit_comm_quad {k : ℕ} (x a b c d : Fin k) :
    cliffUnit x * (cliffUnit a * cliffUnit b * cliffUnit c * cliffUnit d) =
      ((if x = a then (1 : ℝ) else -1) * (if x = b then 1 else -1) *
       (if x = c then 1 else -1) * (if x = d then 1 else -1)) •
        ((cliffUnit a * cliffUnit b * cliffUnit c * cliffUnit d) * cliffUnit x) := by
  calc cliffUnit x * (cliffUnit a * cliffUnit b * cliffUnit c * cliffUnit d)
      = (cliffUnit x * cliffUnit a) * cliffUnit b * cliffUnit c * cliffUnit d := by simp only [mul_assoc]
    _ = (if x = a then (1 : ℝ) else -1) • (cliffUnit a * (cliffUnit x * cliffUnit b) * cliffUnit c * cliffUnit d) := by
          rw [cliffUnit_comm x a]; simp only [smul_mul_assoc, mul_assoc]
    _ = ((if x = a then (1 : ℝ) else -1) * (if x = b then 1 else -1)) •
          (cliffUnit a * cliffUnit b * (cliffUnit x * cliffUnit c) * cliffUnit d) := by
          rw [cliffUnit_comm x b]; simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
    _ = ((if x = a then (1 : ℝ) else -1) * (if x = b then 1 else -1) * (if x = c then 1 else -1)) •
          (cliffUnit a * cliffUnit b * cliffUnit c * (cliffUnit x * cliffUnit d)) := by
          rw [cliffUnit_comm x c]; simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]
    _ = _ := by rw [cliffUnit_comm x d]; simp only [mul_smul_comm, smul_smul, mul_assoc]

private lemma spinQuad_comm_of_sign_one {k : ℕ} {p q u v a b c d : Fin k}
    (hsgn : ((if p = a then (1 : ℝ) else -1) * (if p = b then 1 else -1) * (if p = c then 1 else -1) * (if p = d then 1 else -1)) *
            ((if q = a then (1 : ℝ) else -1) * (if q = b then 1 else -1) * (if q = c then 1 else -1) * (if q = d then 1 else -1)) *
            ((if u = a then (1 : ℝ) else -1) * (if u = b then 1 else -1) * (if u = c then 1 else -1) * (if u = d then 1 else -1)) *
            ((if v = a then (1 : ℝ) else -1) * (if v = b then 1 else -1) * (if v = c then 1 else -1) * (if v = d then 1 else -1)) = 1) :
    spinQuad p q u v * spinQuad a b c d = spinQuad a b c d * spinQuad p q u v := by
  apply Subtype.ext; apply Subtype.ext
  change (cliffUnit p * cliffUnit q * cliffUnit u * cliffUnit v) * (cliffUnit a * cliffUnit b * cliffUnit c * cliffUnit d) =
    (cliffUnit a * cliffUnit b * cliffUnit c * cliffUnit d) * (cliffUnit p * cliffUnit q * cliffUnit u * cliffUnit v)
  let s (x : Fin k) : ℝ :=
    (if x = a then (1 : ℝ) else -1) * (if x = b then 1 else -1) * (if x = c then 1 else -1) * (if x = d then 1 else -1)
  have hcm : ∀ x, cliffUnit x * (cliffUnit a * cliffUnit b * cliffUnit c * cliffUnit d) =
      s x • ((cliffUnit a * cliffUnit b * cliffUnit c * cliffUnit d) * cliffUnit x) := fun x => cliffUnit_comm_quad x a b c d
  calc cliffUnit p * cliffUnit q * cliffUnit u * cliffUnit v * (cliffUnit a * cliffUnit b * cliffUnit c * cliffUnit d)
      = cliffUnit p * cliffUnit q * cliffUnit u * (cliffUnit v * (cliffUnit a * cliffUnit b * cliffUnit c * cliffUnit d)) := by simp only [mul_assoc]
    _ = s v • (cliffUnit p * cliffUnit q * (cliffUnit u * (cliffUnit a * cliffUnit b * cliffUnit c * cliffUnit d)) * cliffUnit v) := by
          rw [hcm v]; simp only [mul_smul_comm, mul_assoc]
    _ = (s u * s v) • (cliffUnit p * (cliffUnit q * (cliffUnit a * cliffUnit b * cliffUnit c * cliffUnit d)) * cliffUnit u * cliffUnit v) := by
          rw [hcm u]; simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]; ring_nf
    _ = (s q * s u * s v) • ((cliffUnit p * (cliffUnit a * cliffUnit b * cliffUnit c * cliffUnit d)) * cliffUnit q * cliffUnit u * cliffUnit v) := by
          rw [hcm q]; simp only [mul_smul_comm, smul_mul_assoc, smul_smul, mul_assoc]; ring_nf
    _ = (s p * s q * s u * s v) • ((cliffUnit a * cliffUnit b * cliffUnit c * cliffUnit d) * (cliffUnit p * cliffUnit q * cliffUnit u * cliffUnit v)) := by
          rw [hcm p]; simp only [smul_mul_assoc, smul_smul, mul_assoc]; ring_nf
    _ = _ := by rw [show s p * s q * s u * s v = 1 from hsgn, one_smul]

/-- The three commuting order-2 generators `g₀, g₁, g₂ ∈ Spin(k)` for `8 ≤ k`. -/
def dicksonSpinGen {k : ℕ} (hk : 8 ≤ k) : Fin 3 → SpinGroup k
  | 0 => spinQuad ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨5, by omega⟩ ⟨7, by omega⟩
  | 1 => spinQuad ⟨2, by omega⟩ ⟨3, by omega⟩ ⟨6, by omega⟩ ⟨7, by omega⟩
  | 2 => spinQuad ⟨4, by omega⟩ ⟨5, by omega⟩ ⟨6, by omega⟩ ⟨7, by omega⟩

lemma dicksonSpinGen_sq {k : ℕ} (hk : 8 ≤ k) (r : Fin 3) :
    dicksonSpinGen hk r * dicksonSpinGen hk r = 1 := by
  fin_cases r <;> apply spinQuad_sq <;> intro h <;> have hv := congrArg Fin.val h <;> dsimp only at hv <;> omega

lemma dicksonSpinGen_comm {k : ℕ} (hk : 8 ≤ k) (r s : Fin 3) :
    dicksonSpinGen hk r * dicksonSpinGen hk s = dicksonSpinGen hk s * dicksonSpinGen hk r := by
  fin_cases r <;> fin_cases s <;>
    first | rfl | (apply spinQuad_comm_of_sign_one; simp [Fin.ext_iff]; try norm_num)

lemma spinToSO_dicksonSpinGen {k : ℕ} (hk : 8 ≤ k) (r : Fin 3) :
    (spinToSO k (dicksonSpinGen hk r)).1 =
      Matrix.diagonal (fun i : Fin k => if dicksonBit r i then (-1 : ℝ) else 1) := by
  have hquad : ∀ a b c d : Fin k,
      (spinToSO k (spinQuad a b c d)).1 =
        Matrix.diagonal (fun i : Fin k =>
          (if i = a then (-1 : ℝ) else 1) * (if i = b then -1 else 1) *
          (if i = c then -1 else 1) * (if i = d then -1 else 1)) := fun a b c d => by
    have hmul : (pinToOrthogonal false k (pinUnit a * pinUnit b * pinUnit c * pinUnit d)).1 =
        (pinToOrthogonal false k (pinUnit a)).1 * (pinToOrthogonal false k (pinUnit b)).1 *
        (pinToOrthogonal false k (pinUnit c)).1 * (pinToOrthogonal false k (pinUnit d)).1 := by
      simp only [map_mul]; rfl
    change (pinToOrthogonal false k (pinUnit a * pinUnit b * pinUnit c * pinUnit d)).1 = _
    rw [hmul, pinToOrthogonal_pinUnit, pinToOrthogonal_pinUnit, pinToOrthogonal_pinUnit,
      pinToOrthogonal_pinUnit, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
  fin_cases r <;> simp only [dicksonSpinGen, hquad] <;>
    · congr 1; ext i; simp only [dicksonBit, Fin.ext_iff]
      by_cases hlt : i.1 < 8
      · have : i.1 = 0 ∨ i.1 = 1 ∨ i.1 = 2 ∨ i.1 = 3 ∨ i.1 = 4 ∨ i.1 = 5 ∨ i.1 = 6 ∨ i.1 = 7 := by omega
        rcases this with h | h | h | h | h | h | h | h <;> simp [h]
      · have hne : ∀ a : ℕ, a < 8 → i.1 ≠ a := fun a ha => by omega
        simp [hlt, hne 1 (by omega), hne 2 (by omega), hne 3 (by omega), hne 4 (by omega),
          hne 5 (by omega), hne 6 (by omega), hne 7 (by omega)]

private def parityFlip {k : ℕ} (S : Finset (Fin k)) (i : Fin k) : Finset (Fin k) :=
  if i ∈ S then S.erase i else insert i S

private lemma mem_parityFlip_iff {k : ℕ} (S : Finset (Fin k)) (i j : Fin k) :
    j ∈ parityFlip S i ↔ (j ∈ S) ≠ (j = i) := by
  dsimp only [parityFlip]; split_ifs with hi
  · simp only [Finset.mem_erase]; by_cases hji : j = i
    · subst hji; simp [hi]
    · simp [hji]
  · simp only [Finset.mem_insert]; by_cases hji : j = i
    · subst hji; simp [hi]
    · simp [hji]

private lemma cliffordRep_list_vac_empty_eq_zero {k : ℕ} (L : List (Fin k))
    (hodd : ∃ j : Fin k, L.count j % 2 = 1) :
    cliffordRep false k (L.map cliffUnit).prod (vacSpinor k) ∅ = 0 := by
  have hstep : ∀ (M : List (Fin k)) (S : Finset (Fin k)),
      ∃ c : ℝ, cliffordRep false k (M.map cliffUnit).prod (vacSpinor k) S =
        c * vacSpinor k (M.foldl parityFlip S) := by
    intro M; induction M with
    | nil => intro S; exact ⟨1, by simp⟩
    | cons i M ih =>
      intro S; obtain ⟨c, hc⟩ := ih (parityFlip S i)
      refine ⟨flipSign S i * (if i ∈ S then 1 else pinSign false) * c, ?_⟩
      simp only [List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply, List.foldl_cons]
      have hι : cliffordRep false k (cliffUnit i) = gammaOp false i := LinearMap.ext fun u => by
        have hvec : (EuclideanSpace.single i (1 : ℝ) : Fin k → ℝ) = Pi.single i (1 : ℝ) := by
          ext j; simp [Pi.single_apply]
        rw [cliffUnit_eq_ι, hvec]; exact cliffordRep_ι_single false i u
      rw [hι]; change flipSign S i * (if i ∈ S then _ else pinSign false * _) = _
      by_cases hi : i ∈ S
      · rw [if_pos hi, if_pos hi]; simp only [parityFlip, if_pos hi] at hc ⊢; rw [hc]; ring
      · rw [if_neg hi, if_neg hi]; simp only [parityFlip, if_neg hi] at hc ⊢; rw [hc]; ring
  obtain ⟨c, hc⟩ := hstep L ∅; rw [hc]
  have hpar : ∀ (M : List (Fin k)) (S : Finset (Fin k)) (j : Fin k),
      (j ∈ M.foldl parityFlip S ↔ ((if j ∈ S then 1 else 0) + M.count j) % 2 = 1) := by
    intro M; induction M with
    | nil => intro S j; by_cases hj : j ∈ S <;> simp [hj]
    | cons i M ih =>
      intro S j; simp only [List.foldl_cons, List.count_cons, ih, mem_parityFlip_iff]
      by_cases hj : j ∈ S <;> by_cases hji : j = i
      · subst hji; simp [hj]; omega
      · have hij : i ≠ j := Ne.symm hji; simp [hj, hji, hij]
      · subst hji; simp [hj]; omega
      · have hij : i ≠ j := Ne.symm hji; simp [hj, hji, hij]
  obtain ⟨j, hj⟩ := hodd
  have hjmem : j ∈ L.foldl parityFlip ∅ := (hpar L ∅ j).mpr (by simpa using hj)
  have hne : L.foldl parityFlip ∅ ≠ ∅ := fun h => by rw [h] at hjmem; simp at hjmem
  have hv0 : vacSpinor k (L.foldl parityFlip ∅) = 0 := by simp [vacSpinor, hne]
  rw [hv0, mul_zero]

private def dicksonRawSpinor {k : ℕ} (hk : 8 ≤ k) : SpinorSpace k :=
  cliffordRep false k
    ((1 + (dicksonSpinGen hk 0).1.1) * (1 + (dicksonSpinGen hk 1).1.1) * (1 + (dicksonSpinGen hk 2).1.1))
    (vacSpinor k)

private lemma dicksonRawSpinor_empty {k : ℕ} (hk : 8 ≤ k) : dicksonRawSpinor hk ∅ = 1 := by
  let g0 := (dicksonSpinGen hk 0).1.1
  let g1 := (dicksonSpinGen hk 1).1.1
  let g2 := (dicksonSpinGen hk 2).1.1
  have hexp : (1 + g0) * (1 + g1) * (1 + g2) =
      1 + g0 + g1 + g2 + g0 * g1 + g0 * g2 + g1 * g2 + g0 * g1 * g2 := by noncomm_ring
  have hquad_list : ∀ a b c d : Fin k,
      (spinQuad a b c d).1.1 = ([a, b, c, d].map cliffUnit).prod := fun a b c d => by
    change cliffUnit a * cliffUnit b * cliffUnit c * cliffUnit d = _
    simp [mul_assoc]
  have hg0 : g0 = ([⟨1, by omega⟩, ⟨3, by omega⟩, ⟨5, by omega⟩, ⟨7, by omega⟩].map cliffUnit).prod := hquad_list _ _ _ _
  have hg1 : g1 = ([⟨2, by omega⟩, ⟨3, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩].map cliffUnit).prod := hquad_list _ _ _ _
  have hg2 : g2 = ([⟨4, by omega⟩, ⟨5, by omega⟩, ⟨6, by omega⟩, ⟨7, by omega⟩].map cliffUnit).prod := hquad_list _ _ _ _
  have hmul : ∀ L₁ L₂ : List (Fin k),
      (L₁.map cliffUnit).prod * (L₂.map cliffUnit).prod = ((L₁ ++ L₂).map cliffUnit).prod :=
    fun L₁ L₂ => by rw [List.map_append, List.prod_append]
  have hcnt : ∀ (a : ℕ) (ha : a < k) (L : List (Fin k)),
      L.count (⟨a, ha⟩ : Fin k) = (L.map Fin.val).count a := fun a ha L => by
    induction L with
    | nil => simp
    | cons x xs ih => simp only [List.map_cons, List.count_cons, ih, beq_iff_eq, Fin.ext_iff]
  have hz : ∀ (a : ℕ) (ha : a < k) (L : List (Fin k)), (L.map Fin.val).count a % 2 = 1 →
      cliffordRep false k (L.map cliffUnit).prod (vacSpinor k) ∅ = 0 := fun a ha L hc =>
    cliffordRep_list_vac_empty_eq_zero L ⟨⟨a, ha⟩, by rwa [hcnt]⟩
  change cliffordRep false k ((1 + g0) * (1 + g1) * (1 + g2)) (vacSpinor k) ∅ = 1
  rw [hexp, map_add, map_add, map_add, map_add, map_add, map_add, map_add, map_one]
  simp only [LinearMap.add_apply, Module.End.one_apply, PiLp.add_apply]
  have h1 : vacSpinor k ∅ = 1 := by simp [vacSpinor]
  rw [h1,
    show cliffordRep false k g0 (vacSpinor k) ∅ = 0 by rw [hg0]; exact hz 1 (by omega) _ (by simp),
    show cliffordRep false k g1 (vacSpinor k) ∅ = 0 by rw [hg1]; exact hz 2 (by omega) _ (by simp),
    show cliffordRep false k g2 (vacSpinor k) ∅ = 0 by rw [hg2]; exact hz 4 (by omega) _ (by simp),
    show cliffordRep false k (g0 * g1) (vacSpinor k) ∅ = 0 by rw [hg0, hg1, hmul]; exact hz 1 (by omega) _ (by simp),
    show cliffordRep false k (g0 * g2) (vacSpinor k) ∅ = 0 by rw [hg0, hg2, hmul]; exact hz 1 (by omega) _ (by simp),
    show cliffordRep false k (g1 * g2) (vacSpinor k) ∅ = 0 by rw [hg1, hg2, hmul]; exact hz 2 (by omega) _ (by simp),
    show cliffordRep false k (g0 * g1 * g2) (vacSpinor k) ∅ = 0 by rw [hg0, hg1, hg2, hmul, hmul]; exact hz 1 (by omega) _ (by simp)]
  ring

private lemma dicksonRawSpinor_ne_zero {k : ℕ} (hk : 8 ≤ k) : dicksonRawSpinor hk ≠ 0 := fun h0 => by
  have := congrArg (fun v : SpinorSpace k => v ∅) h0
  rw [dicksonRawSpinor_empty hk] at this; exact one_ne_zero this

private lemma dicksonSpinGen_act_rawSpinor {k : ℕ} (hk : 8 ≤ k) (r : Fin 3) :
    cliffordRep false k (dicksonSpinGen hk r).1.1 (dicksonRawSpinor hk) = dicksonRawSpinor hk := by
  dsimp only [dicksonRawSpinor]; rw [← Module.End.mul_apply, ← map_mul]; congr 2
  have hsq : ∀ s : Fin 3, (dicksonSpinGen hk s).1.1 * (1 + (dicksonSpinGen hk s).1.1) =
      1 + (dicksonSpinGen hk s).1.1 := fun s => by
    have h1 : (dicksonSpinGen hk s).1.1 * (dicksonSpinGen hk s).1.1 = 1 :=
      congrArg (fun g : SpinGroup k => g.1.1) (dicksonSpinGen_sq hk s)
    rw [mul_add, mul_one, h1, add_comm]
  have hcm : ∀ s t : Fin 3, (dicksonSpinGen hk s).1.1 * (1 + (dicksonSpinGen hk t).1.1) =
      (1 + (dicksonSpinGen hk t).1.1) * (dicksonSpinGen hk s).1.1 := fun s t => by
    have h2 : (dicksonSpinGen hk s).1.1 * (dicksonSpinGen hk t).1.1 =
        (dicksonSpinGen hk t).1.1 * (dicksonSpinGen hk s).1.1 :=
      congrArg (fun g : SpinGroup k => g.1.1) (dicksonSpinGen_comm hk s t)
    rw [mul_add, add_mul, mul_one, one_mul, h2]
  match r with
  | 0 => rw [← mul_assoc, ← mul_assoc, hsq 0]
  | 1 => rw [← mul_assoc, ← mul_assoc, hcm 1 0, mul_assoc (1 + _), hsq 1]
  | 2 => rw [← mul_assoc, ← mul_assoc, hcm 2 0, mul_assoc (1 + _), hcm 2 1, mul_assoc, mul_assoc, hsq 2, ← mul_assoc]

/-- Unit spinor in `RealSpinorSphere k (m + 1)` fixed by all three generators `dicksonSpinGen hk r`. -/
def dicksonFixedSpinor {k : ℕ} (hk : 8 ≤ k) (m : ℕ) : RealSpinorSphere k (m + 1) :=
  let w := ‖dicksonRawSpinor hk‖⁻¹ • dicksonRawSpinor hk
  have hw : ‖w‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (dicksonRawSpinor_ne_zero hk))]
  ⟨(EuclideanSpace.equiv (Fin (m + 1) × Finset (Fin k)) ℝ).symm fun ⟨j, S⟩ =>
      if j = 0 then w S else 0, by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(EuclideanSpace.equiv (Fin (m + 1) × Finset (Fin k)) ℝ).symm fun ⟨j, S⟩ =>
        if j = 0 then w S else 0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type, Finset.sum_eq_single (0 : Fin (m + 1))]
      · have h := congrArg (· ^ 2) hw; rw [EuclideanSpace.norm_sq_eq] at h; simpa using h
      · intro j _ hj; simp [hj]
      · intro h; exact absurd (Finset.mem_univ 0) h
    nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin (m + 1) × Finset (Fin k)) ℝ).symm fun ⟨j, S⟩ =>
      if j = 0 then w S else 0)]⟩

lemma dicksonSpinGen_smul_fixedSpinor {k : ℕ} (hk : 8 ≤ k) (m : ℕ) (r : Fin 3) :
    dicksonSpinGen hk r • dicksonFixedSpinor hk m = dicksonFixedSpinor hk m := by
  apply Subtype.ext; apply PiLp.ext; intro ⟨j, S⟩
  change cliffordRep false k (dicksonSpinGen hk r).1.1
    ((EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm fun T => if j = 0 then _ else 0) S = _
  by_cases hj : j = 0
  · subst hj
    have heq : (EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm (fun T => (if (0 : Fin (m + 1)) = 0 then
        (‖dicksonRawSpinor hk‖⁻¹ • dicksonRawSpinor hk) T else 0)) =
        ‖dicksonRawSpinor hk‖⁻¹ • dicksonRawSpinor hk := PiLp.ext fun _ => by simp
    rw [heq, map_smul, dicksonSpinGen_act_rawSpinor hk r]; dsimp only [dicksonFixedSpinor]; simp
  · have heq : (EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm (fun T => (if j = 0 then
        (‖dicksonRawSpinor hk‖⁻¹ • dicksonRawSpinor hk) T else (0 : ℝ))) = 0 := PiLp.ext fun _ => by simp [hj]
    rw [heq, map_zero]; dsimp only [dicksonFixedSpinor]; simp [hj]

/-! ### 2. Triple Segre Map `(ℝℙ⁴)³ → ℝℙ¹²⁴` and Equivariant Lift to `BSpin(k, k * 125, m)` -/

/-- Canonical index equivalence `Fin 5 × Fin 5 × Fin 5 ≃ Fin 125`. -/
def idx125 : Fin 5 × Fin 5 × Fin 5 ≃ Fin 125 :=
  (Equiv.prodCongr (Equiv.refl (Fin 5)) finProdFinEquiv).trans
    (finProdFinEquiv.trans (finCongr (by decide)))

/-- Standard basepoint `e₀ ∈ S⁴`. -/
def baseSph4 : SmoothSphere 4 := ⟨EuclideanSpace.single 0 (1 : ℝ), by simp⟩

private def segreCoord (b : Fin 3 → Bool) (x : Fin 3 → SmoothSphere 4) (r : Fin 3) : SmoothSphere 4 :=
  if b r then x r else baseSph4

/-- Triple Segre map on spheres `S⁴ × S⁴ × S⁴ → S¹²⁴` controlled by three bits `b : Fin 3 → Bool`. -/
def segreSph (b : Fin 3 → Bool) : C(Fin 3 → SmoothSphere 4, SmoothSphere 124) :=
  ⟨fun x =>
    ⟨(EuclideanSpace.equiv (Fin 125) ℝ).symm fun idx =>
      let t := idx125.symm idx
      (segreCoord b x 0).1 t.1 * (segreCoord b x 1).1 t.2.1 * (segreCoord b x 2).1 t.2.2, by
      rw [mem_sphere_zero_iff_norm]
      have hnorm : ∀ y : SmoothSphere 4, ∑ a : Fin 5, (y.1 a) ^ 2 = 1 := fun y => by
        have h := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp y.2)
        rw [EuclideanSpace.norm_sq_eq] at h; simpa [sq] using h
      have hsq : ‖(EuclideanSpace.equiv (Fin 125) ℝ).symm fun idx =>
          let t := idx125.symm idx
          (segreCoord b x 0).1 t.1 * (segreCoord b x 1).1 t.2.1 * (segreCoord b x 2).1 t.2.2‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, ← Equiv.sum_comp idx125]
        simp only [Real.norm_eq_abs, sq_abs]
        have heq : ∀ p : Fin 5 × Fin 5 × Fin 5,
            ((EuclideanSpace.equiv (Fin 125) ℝ).symm (fun idx =>
              let t := idx125.symm idx
              (segreCoord b x 0).1 t.1 * (segreCoord b x 1).1 t.2.1 * (segreCoord b x 2).1 t.2.2)) (idx125 p) ^ 2 =
            ((segreCoord b x 0).1 p.1 ^ 2) * ((segreCoord b x 1).1 p.2.1 ^ 2) * ((segreCoord b x 2).1 p.2.2 ^ 2) :=
          fun p => by
            change ((segreCoord b x 0).1 (idx125.symm (idx125 p)).1 *
              (segreCoord b x 1).1 (idx125.symm (idx125 p)).2.1 *
              (segreCoord b x 2).1 (idx125.symm (idx125 p)).2.2) ^ 2 = _
            rw [idx125.symm_apply_apply]; ring
        simp_rw [heq, Fintype.sum_prod_type, ← Finset.mul_sum, ← Finset.sum_mul, hnorm, mul_one]
        simp_rw [← Finset.mul_sum, hnorm, mul_one]; exact hnorm _
      nlinarith [norm_nonneg ((EuclideanSpace.equiv (Fin 125) ℝ).symm fun idx =>
        let t := idx125.symm idx
        (segreCoord b x 0).1 t.1 * (segreCoord b x 1).1 t.2.1 * (segreCoord b x 2).1 t.2.2)]⟩,
    continuous_induced_rng.mpr ((EuclideanSpace.equiv (Fin 125) ℝ).symm.continuous.comp <|
      continuous_pi fun idx => by
        have hvc : ∀ r : Fin 3, Continuous (fun x : Fin 3 → SmoothSphere 4 => (segreCoord b x r).1) := fun r => by
          dsimp only [segreCoord]; split_ifs
          · exact continuous_subtype_val.comp (continuous_apply r)
          · exact continuous_const
        exact (((EuclideanSpace.proj _).continuous.comp (hvc 0)).mul
          ((EuclideanSpace.proj _).continuous.comp (hvc 1))).mul
          ((EuclideanSpace.proj _).continuous.comp (hvc 2)))⟩

lemma segreSph_neg_coord (b : Fin 3 → Bool) (x : Fin 3 → SmoothSphere 4) (r : Fin 3) :
    segreSph b (Function.update x r (-(x r))) =
      if b r then -(segreSph b x) else segreSph b x := by
  have hsc : ∀ (s : Fin 3) (a : Fin 5), (segreCoord b (Function.update x r (-(x r))) s).1 a =
      if s = r ∧ b r then -((segreCoord b x s).1 a) else (segreCoord b x s).1 a := fun s a => by
    dsimp only [segreCoord]; by_cases hsr : s = r
    · subst hsr; cases hb : b s <;> simp [Function.update_self]
    · simp [hsr, Function.update_of_ne]
  apply Subtype.ext; apply PiLp.ext; intro idx
  have hlhs : (segreSph b (Function.update x r (-(x r)))).1 idx =
      (segreCoord b (Function.update x r (-(x r))) 0).1 (idx125.symm idx).1 *
      (segreCoord b (Function.update x r (-(x r))) 1).1 (idx125.symm idx).2.1 *
      (segreCoord b (Function.update x r (-(x r))) 2).1 (idx125.symm idx).2.2 := rfl
  have hrhs : (segreSph b x).1 idx =
      (segreCoord b x 0).1 (idx125.symm idx).1 *
      (segreCoord b x 1).1 (idx125.symm idx).2.1 *
      (segreCoord b x 2).1 (idx125.symm idx).2.2 := rfl
  rw [hlhs, hsc 0, hsc 1, hsc 2]
  by_cases hb : b r = true
  · rw [if_pos hb]; change _ = -(segreSph b x).1 idx; rw [hrhs]
    match r with | 0 => simp [hb] | 1 => simp [hb] | 2 => simp [hb]
  · rw [if_neg hb, hrhs]
    match r with | 0 => simp [hb] | 1 => simp [hb] | 2 => simp [hb]

private lemma rpProj3_eq_lift {Y : Type} (f : (Fin 3 → SmoothSphere 4) → Y)
    (hstep : ∀ z r, f (Function.update z r (-(z r))) = f z)
    {x y : Fin 3 → SmoothSphere 4} (hxy : (fun r => rpProj 4 (x r)) = fun r => rpProj 4 (y r)) :
    f x = f y := by
  have hstep1 : ∀ (z : Fin 3 → SmoothSphere 4) (r : Fin 3) (v : SmoothSphere 4),
      rpProj 4 v = rpProj 4 (z r) → f (Function.update z r v) = f z := fun z r v hv => by
    rcases rpProj_eq_iff.mp hv with h | h
    · rw [h]; exact congrArg f (Function.update_eq_self r z)
    · rw [h]; exact hstep z r
  let z1 := Function.update y 2 (x 2); let z2 := Function.update z1 1 (x 1)
  have hx : x = Function.update z2 0 (x 0) := funext fun i => by fin_cases i <;> simp [z1, z2]
  rw [hx]
  exact (hstep1 z2 0 (x 0) (by simp [z1, z2]; exact congrFun hxy 0)).trans
    ((hstep1 z1 1 (x 1) (by simp [z1]; exact congrFun hxy 1)).trans
      (hstep1 y 2 (x 2) (congrFun hxy 2)))

/-- Surjectivity of the coordinatewise quotient map `(S⁴)³ → (ℝℙ⁴)³`. -/
lemma rpProj3_surj : Function.Surjective (fun x : Fin 3 → SmoothSphere 4 => fun r => rpProj 4 (x r)) :=
  fun p => ⟨fun r => Classical.choose (Quotient.mk_surjective (p r)),
    funext fun r => Classical.choose_spec (Quotient.mk_surjective (p r))⟩

/-- Triple Segre map `segreRP b : (ℝℙ⁴)³ → ℝℙ¹²⁴` descending from `segreSph b`. -/
def segreRP (b : Fin 3 → Bool) : C(Fin 3 → RealProjManifold 4, RealProjManifold 124) := by
  let q3 : C(Fin 3 → SmoothSphere 4, Fin 3 → RealProjManifold 4) :=
    ⟨fun x r => rpProj 4 (x r), continuous_pi fun r => (continuous_rpProj 4).comp (continuous_apply r)⟩
  refine ⟨fun p => rpProj 124 (segreSph b (Classical.choose (rpProj3_surj p))), ?_⟩
  rw [(q3.continuous.isClosedMap.isQuotientMap q3.continuous rpProj3_surj).continuous_iff]
  exact ((continuous_rpProj 124).comp (segreSph b).continuous).congr fun x =>
    rpProj3_eq_lift (fun z => rpProj 124 (segreSph b z))
      (fun z r => by rw [segreSph_neg_coord]; split_ifs <;> [exact rpProj_neg 124 _; rfl])
      (Classical.choose_spec (rpProj3_surj (q3 x))).symm

lemma segreRP_apply (b : Fin 3 → Bool) (x : Fin 3 → SmoothSphere 4) :
    segreRP b (fun r => rpProj 4 (x r)) = rpProj 124 (segreSph b x) :=
  rpProj3_eq_lift (fun z => rpProj 124 (segreSph b z))
    (fun z r => by rw [segreSph_neg_coord]; split_ifs <;> [exact rpProj_neg 124 _; rfl])
    (Classical.choose_spec (rpProj3_surj (fun r => rpProj 4 (x r))))

private def spinDicksonFrame (k : ℕ) : C(Fin 3 → SmoothSphere 4, Stiefel k (k * 125)) :=
  ⟨fun x =>
    ⟨Matrix.of fun idx i =>
      let q := finProdFinEquiv.symm idx
      if q.1 = i then (segreSph (dicksonBits i) x).1 q.2 else 0, by
      ext a b; simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.one_apply]
      rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type]
      simp only [Equiv.symm_apply_apply]
      rw [Finset.sum_eq_single a]
      · by_cases hab : a = b
        · subst hab; simp only [↓reduceIte]
          have h := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp (segreSph (dicksonBits a) x).2)
          rw [EuclideanSpace.norm_sq_eq] at h; simpa [sq] using h
        · simp [hab]
      · intro i _ hi; simp [hi]
      · intro h; exact absurd (Finset.mem_univ a) h⟩,
    continuous_induced_rng.mpr (continuous_matrix fun idx i => by
      change Continuous fun x : Fin 3 → SmoothSphere 4 =>
        if (finProdFinEquiv.symm idx).1 = i then (segreSph (dicksonBits i) x).1 (finProdFinEquiv.symm idx).2 else 0
      split_ifs
      · exact (EuclideanSpace.proj _).continuous.comp (continuous_subtype_val.comp (segreSph (dicksonBits i)).continuous)
      · exact continuous_const)⟩

private lemma spinDicksonFrame_neg_coord {k : ℕ} (hk : 8 ≤ k) (x : Fin 3 → SmoothSphere 4) (r : Fin 3) :
    spinDicksonFrame k (Function.update x r (-(x r))) =
      soToOrthogonal k (spinToSO k (dicksonSpinGen hk r)) • spinDicksonFrame k x := by
  apply Subtype.ext; ext idx i
  change (if (finProdFinEquiv.symm idx).1 = i then (segreSph (dicksonBits i) (Function.update x r (-(x r)))).1 _ else 0) =
    ∑ j : Fin k, (if (finProdFinEquiv.symm idx).1 = j then (segreSph (dicksonBits j) x).1 _ else 0) *
      (spinToSO k (dicksonSpinGen hk r)).1 i j
  rw [spinToSO_dicksonSpinGen hk r, Finset.sum_eq_single i]
  · rw [Matrix.diagonal_apply_eq, segreSph_neg_coord]
    by_cases h1 : (finProdFinEquiv.symm idx).1 = i <;> by_cases h2 : dicksonBit r i = true
    · simp only [dicksonBits, h1, h2, ↓reduceIte, mul_neg, mul_one]; rfl
    · simp only [dicksonBits, h1, h2, Bool.false_eq_true, ↓reduceIte, mul_one]
    · simp only [h1, ↓reduceIte, zero_mul]
    · simp only [h1, ↓reduceIte, zero_mul]
  · intro j _ hji; rw [Matrix.diagonal_apply_ne _ (Ne.symm hji), mul_zero]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Continuous classifying map `spinDicksonMap : (ℝℙ⁴)³ → BSpin(k, k * 125, m)` of the
regular-representation `Spin(k)` bundle for `k ≥ 8`. -/
def spinDicksonMap {k : ℕ} (hk : 8 ≤ k) (m : ℕ) :
    C(Fin 3 → RealProjManifold 4, (spinStructure k (k * 125) m).B) := by
  let q3 : C(Fin 3 → SmoothSphere 4, Fin 3 → RealProjManifold 4) :=
    ⟨fun x r => rpProj 4 (x r), continuous_pi fun r => (continuous_rpProj 4).comp (continuous_apply r)⟩
  let raw : C(Fin 3 → SmoothSphere 4, (spinStructure k (k * 125) m).B) :=
    ⟨fun x => Quotient.mk _ (⟨spinDicksonFrame k x, dicksonFixedSpinor hk m⟩ :
        PrincipalTotal (SpinGroup k) ((soToOrthogonal k).comp (spinToSO k)) (RealSpinorSphere k (m + 1)) (k * 125)),
      continuous_quotient_mk'.comp (principalTotalHomeoProd.isInducing.continuous_iff.mpr
        ((spinDicksonFrame k).continuous.prodMk continuous_const))⟩
  have hstep : ∀ (z : Fin 3 → SmoothSphere 4) (r : Fin 3), raw (Function.update z r (-(z r))) = raw z := fun z r =>
    Quotient.sound ⟨dicksonSpinGen hk r, principalTotalEquivProd.injective <| Prod.ext
      (spinDicksonFrame_neg_coord hk z r).symm (dicksonSpinGen_smul_fixedSpinor hk m r)⟩
  refine ⟨fun p => raw (Classical.choose (rpProj3_surj p)), ?_⟩
  rw [(q3.continuous.isClosedMap.isQuotientMap q3.continuous rpProj3_surj).continuous_iff]
  exact raw.continuous.congr fun x => rpProj3_eq_lift raw hstep (Classical.choose_spec (rpProj3_surj (q3 x))).symm

/-- The classifying map `(spinStructure k (k * 125) m).map ∘ spinDicksonMap` factors through
`splitMap k 124` via the `k`-tuple of triple Segre maps. -/
lemma spinDicksonMap_comp_map {k : ℕ} (hk : 8 ≤ k) (m : ℕ) (p : Fin 3 → RealProjManifold 4) :
    (spinStructure k (k * 125) m).map (spinDicksonMap hk m p) =
      splitMap k 124 (fun i : Fin k => segreRP (dicksonBits i) p) := by
  obtain ⟨x, rfl⟩ := rpProj3_surj p
  have hbase : (spinStructure k (k * 125) m).map (spinDicksonMap hk m (fun r => rpProj 4 (x r))) =
      stiefelToGr (spinDicksonFrame k x) :=
    rpProj3_eq_lift (fun z => stiefelToGr (spinDicksonFrame k z))
      (fun z r => by rw [spinDicksonFrame_neg_coord hk z r, stiefelToGr_smul])
      (Classical.choose_spec (rpProj3_surj (fun r => rpProj 4 (x r))))
  rw [hbase]; apply Subtype.ext; ext idx₁ idx₂
  have hF : ∀ idx i, (spinDicksonFrame k x).1 idx i =
      if (finProdFinEquiv.symm idx).1 = i then (segreSph (dicksonBits i) x).1 (finProdFinEquiv.symm idx).2 else 0 :=
    fun _ _ => rfl
  change ∑ i : Fin k, (spinDicksonFrame k x).1 idx₁ i * (spinDicksonFrame k x).1 idx₂ i =
    splitMat k 124 (fun i => segreRP (dicksonBits i) (fun r => rpProj 4 (x r))) idx₁ idx₂
  simp_rw [hF]; simp only [splitMat, segreRP_apply]
  rw [Finset.sum_eq_single (finProdFinEquiv.symm idx₁).1]
  · by_cases h : (finProdFinEquiv.symm idx₁).1 = (finProdFinEquiv.symm idx₂).1
    · rw [if_pos rfl, if_pos h.symm, if_pos h, h]; rfl
    · rw [if_pos rfl, if_neg (Ne.symm h), if_neg h, mul_zero]
  · intro i _ hi; rw [if_neg hi.symm, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Concrete non-vacuous sanity check at `k = 8, m = 0`: the three `Spin(8)` generators commute,
square to `1`, fix `dicksonFixedSpinor`, and satisfy the `splitMap` classifying factorization. -/
theorem spinRegularRepBundle_sanity :
    dicksonSpinGen (le_refl 8) 0 * dicksonSpinGen (le_refl 8) 1 =
      dicksonSpinGen (le_refl 8) 1 * dicksonSpinGen (le_refl 8) 0 ∧
    dicksonSpinGen (le_refl 8) 2 • dicksonFixedSpinor (le_refl 8) 0 = dicksonFixedSpinor (le_refl 8) 0 ∧
    (spinStructure 8 (8 * 125) 0).map (spinDicksonMap (le_refl 8) 0 (fun _ => rpProj 4 baseSph4)) =
      splitMap 8 124 (fun i => segreRP (dicksonBits i) (fun _ => rpProj 4 baseSph4)) :=
  ⟨dicksonSpinGen_comm (le_refl 8) 0 1, dicksonSpinGen_smul_fixedSpinor (le_refl 8) 0 2,
    spinDicksonMap_comp_map (le_refl 8) 0 _⟩

end SymmetryPhysics.Topology.GeometricBordism.SpinLowerBound
