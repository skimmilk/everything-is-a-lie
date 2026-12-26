/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.SteenrodAlgebra.SteenrodLowAdem

/-!
# Full Simplicial Adem Relations via Bullett–Macdonald Symmetry

Proves the complete Adem relations in all degrees `0 < a < 2 * b` on mod-2 cohomology of
every `SimplicialFaceComplex` from the Bullett–Macdonald symmetry theorem
`SteenrodCupI.ademSum_symm`:

1. **Mod-2 binomial convolution (`binomConv`):**
   Using only Pascal's identity in `ZMod 2`, establishes shift invariance
   `binomConv (k + 1) (M + 1) q = binomConv k M q`, vanishing of central binomial
   coefficients `binomConv 0 q q = δ_{q, 0}`, and telescoping
   `binomConv (c + 1) 0 q = C(c, q)`.
2. **Simplicial Adem relations (`simplicial_steenrod_adem_relation`):**
   Weighting `ademSum_symm` at `r + (3n - d - r) + d = 3n` by `C(2(n - b) - r, n - b - r)`
   isolates `Sq^a Sq^b x` on the left and extracts
   `∑_{c = 0}^{⌊a/2⌋} C(b - c - 1, a - 2c) • Sq^{a + b - c} Sq^c x` on the right.
3. **Concrete Δ-set sanity check (`rp2Delta_adem_sanity`):**
   Verifies `Sq¹ [rp2Gen] ≠ 0` alongside `Sq¹ Sq² = Sq³`, `Sq² Sq² = Sq³ Sq¹`, and
   `Sq² Sq³ = Sq⁵ + Sq⁴ Sq¹` on `rp2Delta`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism

open SymmetryPhysics.Topology.GeometricBordism.SimplicialOrderFaces
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open scoped BigOperators

universe u

/-! ## 1. Mod-2 Binomial Convolution Identities -/

private def binomConv (k M q : ℕ) : ZMod 2 :=
  ∑ i ∈ Finset.range (q + 1),
    (Nat.choose k i : ZMod 2) * (Nat.choose (M + q - i) (q - i) : ZMod 2)

private lemma binomConv_succ_succ (k M q : ℕ) :
    binomConv (k + 1) (M + 1) q = binomConv k M q := by
  cases q with
  | zero => simp [binomConv]
  | succ q =>
    unfold binomConv
    rw [Finset.sum_range_succ']
    have hsplit :
        ∑ i ∈ Finset.range (q + 1),
            (Nat.choose (k + 1) (i + 1) : ZMod 2) *
              (Nat.choose (M + 1 + (q + 1) - (i + 1)) (q + 1 - (i + 1)) : ZMod 2) =
          (∑ i ∈ Finset.range (q + 1),
              (Nat.choose k i : ZMod 2) * (Nat.choose (M + 1 + q - i) (q - i) : ZMod 2)) +
          (∑ i ∈ Finset.range (q + 1),
              (Nat.choose k (i + 1) : ZMod 2) * (Nat.choose (M + 1 + q - i) (q - i) : ZMod 2)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [Finset.mem_range] at hi
      rw [Nat.choose_succ_succ, Nat.cast_add, add_mul,
        show M + 1 + (q + 1) - (i + 1) = M + 1 + q - i by omega,
        show q + 1 - (i + 1) = q - i by omega]
    rw [hsplit, add_assoc]
    have htail :
        (∑ i ∈ Finset.range (q + 1),
            (Nat.choose k (i + 1) : ZMod 2) * (Nat.choose (M + 1 + q - i) (q - i) : ZMod 2)) +
          (Nat.choose (k + 1) 0 : ZMod 2) *
            (Nat.choose (M + 1 + (q + 1) - 0) (q + 1 - 0) : ZMod 2) =
        (∑ i ∈ Finset.range (q + 1),
            (Nat.choose k i : ZMod 2) * (Nat.choose (M + 1 + (q + 1) - i) (q + 1 - i) : ZMod 2)) +
          (Nat.choose k (q + 1) : ZMod 2) *
            (Nat.choose (M + (q + 1) - (q + 1)) (q + 1 - (q + 1)) : ZMod 2) := by
      let f : ℕ → ZMod 2 := fun i =>
        (Nat.choose k i : ZMod 2) * (Nat.choose (M + 1 + (q + 1) - i) (q + 1 - i) : ZMod 2)
      have h1 :
          ∑ i ∈ Finset.range (q + 2), f i =
            (∑ i ∈ Finset.range (q + 1),
                (Nat.choose k (i + 1) : ZMod 2) * (Nat.choose (M + 1 + q - i) (q - i) : ZMod 2)) +
              (Nat.choose k 0 : ZMod 2) *
                (Nat.choose (M + 1 + (q + 1) - 0) (q + 1 - 0) : ZMod 2) := by
        rw [Finset.sum_range_succ']
        congr 1
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [Finset.mem_range] at hi
        simp only [f, show M + 1 + (q + 1) - (i + 1) = M + 1 + q - i by omega,
          show q + 1 - (i + 1) = q - i by omega]
      have h2 := Finset.sum_range_succ f (q + 1)
      simp only [Nat.choose_zero_right] at h1 ⊢
      rw [← h1, h2]
      simp only [f, Nat.sub_self, Nat.choose_zero_right]
    rw [htail, ← add_assoc, ← Finset.sum_add_distrib]
    conv_rhs => rw [Finset.sum_range_succ]
    congr 1
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.mem_range] at hi
    rw [← mul_add,
      show M + 1 + (q + 1) - i = (M + 1 + q - i) + 1 by omega,
      show q + 1 - i = (q - i) + 1 by omega,
      Nat.choose_succ_succ, Nat.cast_add, ← add_assoc, CharTwo.add_self_eq_zero, zero_add,
      show M + 1 + q - i = M + (q + 1) - i by omega]

private lemma binomConv_add (k M q m : ℕ) :
    binomConv (k + m) (M + m) q = binomConv k M q := by
  induction m with
  | zero => simp
  | succ m ih => rw [← Nat.add_assoc, ← Nat.add_assoc, binomConv_succ_succ, ih]

private lemma binomConv_add_zero (k M q : ℕ) :
    binomConv (k + M) M q = binomConv k 0 q := by
  simpa using binomConv_add k 0 q M

private lemma binomConv_zero_left (q : ℕ) :
    binomConv 0 q q = if q = 0 then 1 else 0 := by
  unfold binomConv
  rw [Finset.sum_eq_single 0]
  · simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, Nat.sub_zero]
    cases q with
    | zero => simp
    | succ q =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      rw [show q + 1 + (q + 1) = (2 * q + 1) + 1 by omega, Nat.choose_succ_succ, Nat.cast_add,
        show Nat.choose (2 * q + 1) (q + 1) = Nat.choose (2 * q + 1) q from by
          have hs := Nat.choose_symm (show q ≤ 2 * q + 1 by omega)
          rwa [show 2 * q + 1 - q = q + 1 by omega] at hs]
      exact CharTwo.add_self_eq_zero _
  · intro i _ hi0
    cases i with
    | zero => exact absurd rfl hi0
    | succ i => simp [Nat.choose_zero_succ]
  · intro h0; exact absurd (Finset.mem_range.mpr (Nat.succ_pos q)) h0

private lemma binomConv_succ_zero (c q : ℕ) :
    binomConv (c + 1) 0 q = (Nat.choose c q : ZMod 2) := by
  have hsimpl : ∀ q', binomConv (c + 1) 0 q' =
      ∑ i ∈ Finset.range (q' + 1), (Nat.choose (c + 1) i : ZMod 2) := fun q' => by
    unfold binomConv
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [Nat.choose_self]
  rw [hsimpl q]
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, Nat.cast_add,
      ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

private lemma sum_range_shift_binomConv (k M u : ℕ) :
    (∑ r ∈ Finset.range (M + 1),
      (if u ≤ r then (Nat.choose k (r - u) : ZMod 2) else 0) *
        (Nat.choose (2 * M - r) (M - r) : ZMod 2)) =
      if u ≤ M then binomConv k M (M - u) else 0 := by
  by_cases hu : u ≤ M
  · rw [if_pos hu]
    unfold binomConv
    rw [← Finset.sum_filter_of_ne (p := fun r => u ≤ r) (fun r _ hne => by
      by_contra h; exact hne (by simp [h]))]
    refine Finset.sum_bij (fun r _ => r - u)
      (fun r hr => by simp only [Finset.mem_filter, Finset.mem_range] at hr ⊢; omega)
      (fun r₁ hr₁ r₂ hr₂ h => by simp only [Finset.mem_filter, Finset.mem_range] at hr₁ hr₂; omega)
      (fun i hi => ⟨u + i, by simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; omega, by omega⟩)
      (fun r hr => by
        simp only [Finset.mem_filter, Finset.mem_range] at hr
        rw [if_pos hr.2, show M + (M - u) - (r - u) = 2 * M - r by omega,
          show M - u - (r - u) = M - r by omega])
  · rw [if_neg hu]
    refine Finset.sum_eq_zero fun r hr => ?_
    rw [Finset.mem_range] at hr
    rw [if_neg (by omega), zero_mul]

/-! ## 2. Full Simplicial Adem Relations -/

private lemma sum_smul_vec {ι : Type*} {M : Type u} [AddCommGroup M] [Module (ZMod 2) M]
    (s : Finset ι) (f : ι → ZMod 2) (v : M) :
    (∑ i ∈ s, f i) • v = ∑ i ∈ s, f i • v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, add_smul, ih, Finset.sum_insert ha]

private lemma cohomologyCast_sq_eq {S : SimplicialFaceComplex.{u}} {n k₁ k₂ m : ℕ}
    (hk : k₁ = k₂) (hm₁ : n + k₁ = m) (hm₂ : n + k₂ = m) (x : Cohomology S n) :
    SteenrodSquares.cohomologyCast hm₁ (sq S n k₁ x) =
      SteenrodSquares.cohomologyCast hm₂ (sq S n k₂ x) := by
  subst hk; rfl

/-- **Full Simplicial Adem Relations:** for every simplicial face complex `S`, degrees
`n, a, b : ℕ` with `0 < a` and `a < 2 * b`, and cohomology class `x ∈ H^n(S; ZMod 2)`,
`Sq^a (Sq^b x) = ∑_{c = 0}^{⌊a/2⌋} C(b - c - 1, a - 2c) • Sq^{a + b - c} (Sq^c x)`. -/
theorem simplicial_steenrod_adem_relation (S : SimplicialFaceComplex.{u}) (n a b : ℕ)
    (ha : 0 < a) (hab : a < 2 * b) (x : Cohomology S n) :
    sq S (n + b) a (sq S n b x) =
      ∑ c : Fin (a / 2 + 1),
        (Nat.choose (b - c.val - 1) (a - 2 * c.val) : ZMod 2) •
          SteenrodSquares.cohomologyCast
            (by have := c.isLt; omega : (n + c.val) + (a + b - c.val) = (n + b) + a)
            (sq S (n + c.val) (a + b - c.val) (sq S n c.val x)) := by
  by_cases hbn : n < b
  · rw [sq_of_gt S hbn, map_zero]
    symm
    refine Finset.sum_eq_zero fun c _ => ?_
    have hc := c.isLt
    rw [sq_of_gt S (by omega : n + c.val < a + b - c.val), map_zero, smul_zero]
  by_cases hanb : n + b < a
  · rw [sq_of_gt S hanb]
    symm
    refine Finset.sum_eq_zero fun c _ => ?_
    have hc := c.isLt
    rw [sq_of_gt S (by omega : n + c.val < a + b - c.val), map_zero, smul_zero]
  push Not at hbn hanb
  set d := a + b
  set M := n - b
  set N := 3 * n - d
  let v (j : ℕ) : Cohomology S (n + d) :=
    if hj : j ≤ d then
      SteenrodSquares.cohomologyCast (by omega : (n + j) + (d - j) = n + d)
        (sq S (n + j) (d - j) (sq S n j x))
    else 0
  have hv_zero_of_lt : ∀ j, n + 2 * j < d → v j = 0 := fun j hj => by
    unfold v
    split_ifs with hjd
    · rw [sq_of_gt S (by omega : n + j < d - j), map_zero]
    · rfl
  have hsymm :
      ∑ r ∈ Finset.range (M + 1),
          (Nat.choose (2 * M - r) (M - r) : ZMod 2) • ademSum S n d r x =
      ∑ r ∈ Finset.range (M + 1),
          (Nat.choose (2 * M - r) (M - r) : ZMod 2) • ademSum S n d (N - r) x :=
    Finset.sum_congr rfl fun r hr => by
      rw [Finset.mem_range] at hr
      rw [ademSum_symm S (by omega : r + (N - r) + d = 3 * n) x]
  have hLHS_rew : ∀ r ∈ Finset.range (M + 1),
      ademSum S n d r x =
        ∑ j ∈ Finset.range (d + 1),
          (if j ≤ n ∧ n - j ≤ r then (Nat.choose (n - j) (r - (n - j)) : ZMod 2) else 0) • v j := by
    intro r _
    unfold ademSum
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hjd : j ≤ d := by omega
    by_cases hjn : j ≤ n
    · by_cases hr1 : n - j ≤ r
      · by_cases hr2 : r ≤ 2 * (n - j)
        · rw [dif_pos ⟨hjd, hjn, hr2⟩, if_pos ⟨hjn, hr1⟩]
          simp only [v, hjd, ↓reduceDIte]
          congr 1
          have hs := Nat.choose_symm (show r - (n - j) ≤ n - j by omega)
          rw [show n - j - (r - (n - j)) = 2 * (n - j) - r by omega] at hs
          exact congrArg (fun t : ℕ => (t : ZMod 2)) hs
        · rw [dif_neg (fun h => hr2 h.2.2), if_pos ⟨hjn, hr1⟩,
            Nat.choose_eq_zero_of_lt (by omega : n - j < r - (n - j)), Nat.cast_zero, zero_smul]
      · rw [dif_pos ⟨hjd, hjn, by omega⟩, if_neg (fun h => hr1 h.2),
          Nat.choose_eq_zero_of_lt (by omega : n - j < 2 * (n - j) - r), Nat.cast_zero, zero_smul,
          zero_smul]
    · rw [dif_neg (fun h => hjn h.2.1), if_neg (fun h => hjn h.1), zero_smul]
  have hLHS :
      (∑ r ∈ Finset.range (M + 1),
          (Nat.choose (2 * M - r) (M - r) : ZMod 2) • ademSum S n d r x) = v b := by
    rw [Finset.sum_congr rfl fun r hr => congrArg (_ • ·) (hLHS_rew r hr)]
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hcoeff : ∀ j ∈ Finset.range (d + 1),
        (∑ r ∈ Finset.range (M + 1),
            ((Nat.choose (2 * M - r) (M - r) : ZMod 2) *
              if j ≤ n ∧ n - j ≤ r then (Nat.choose (n - j) (r - (n - j)) : ZMod 2) else 0) • v j) =
          if j = b then v b else 0 := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [← sum_smul_vec]
      by_cases hjn : j ≤ n
      · have hsum :
            (∑ r ∈ Finset.range (M + 1),
                (Nat.choose (2 * M - r) (M - r) : ZMod 2) *
                  if j ≤ n ∧ n - j ≤ r then (Nat.choose (n - j) (r - (n - j)) : ZMod 2) else 0) =
              if n - j ≤ M then binomConv (n - j) M (M - (n - j)) else 0 := by
          rw [← sum_range_shift_binomConv (n - j) M (n - j)]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [mul_comm]
          by_cases hr : n - j ≤ r <;> simp [hjn, hr]
        rw [hsum]
        by_cases hjb : b ≤ j
        · rw [if_pos (by omega : n - j ≤ M)]
          set q := M - (n - j)
          have hconv : binomConv (n - j) M q = if q = 0 then 1 else 0 := by
            rw [show n - j = 0 + (n - j) by omega,
              show M = q + (n - j) by omega, binomConv_add, binomConv_zero_left]
          rw [hconv]
          by_cases hq : q = 0
          · have hjeq : j = b := by omega
            rw [if_pos hq, if_pos hjeq, one_smul, hjeq]
          · rw [if_neg hq, if_neg (by omega : j ≠ b), zero_smul]
        · rw [if_neg (by omega : ¬ n - j ≤ M), if_neg (by omega : j ≠ b), zero_smul]
      · have h0 :
            (∑ r ∈ Finset.range (M + 1),
                (Nat.choose (2 * M - r) (M - r) : ZMod 2) *
                  if j ≤ n ∧ n - j ≤ r then (Nat.choose (n - j) (r - (n - j)) : ZMod 2) else 0) = 0 :=
          Finset.sum_eq_zero fun r _ => by simp [hjn]
        rw [h0, zero_smul, if_neg (by omega : j ≠ b)]
    rw [Finset.sum_congr rfl hcoeff, Finset.sum_ite_eq' (Finset.range (d + 1)) b (fun _ => v b),
      if_pos (Finset.mem_range.mpr (by omega))]
  have hRHS_rew : ∀ r ∈ Finset.range (M + 1),
      ademSum S n d (N - r) x =
        ∑ j ∈ Finset.range (d + 1),
          (if j ≤ n ∧ d ≤ n + 2 * j ∧ n + 2 * j - d ≤ r then
            (Nat.choose (n - j) (r - (n + 2 * j - d)) : ZMod 2) else 0) • v j := by
    intro r hr
    rw [Finset.mem_range] at hr
    unfold ademSum
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hjd : j ≤ d := by omega
    by_cases hjn : j ≤ n
    · by_cases hdj : d ≤ n + 2 * j
      · by_cases hur : n + 2 * j - d ≤ r
        · rw [dif_pos ⟨hjd, hjn, by omega⟩, if_pos ⟨hjn, hdj, hur⟩]
          simp only [v, hjd, ↓reduceDIte, show 2 * (n - j) - (N - r) = r - (n + 2 * j - d) by omega]
        · rw [dif_neg (fun h => hur (by omega)), if_neg (fun h => hur h.2.2), zero_smul]
      · rw [if_neg (fun h => hdj h.2.1), zero_smul]
        split_ifs with hcond
        · have hv0 : v j = 0 := hv_zero_of_lt j (by omega)
          simp only [v, hjd, ↓reduceDIte] at hv0
          rw [hv0, smul_zero]
        · rfl
    · rw [dif_neg (fun h => hjn h.2.1), if_neg (fun h => hjn h.1), zero_smul]
  have hRHS :
      (∑ r ∈ Finset.range (M + 1),
          (Nat.choose (2 * M - r) (M - r) : ZMod 2) • ademSum S n d (N - r) x) =
        ∑ c ∈ Finset.range (a / 2 + 1), (Nat.choose (b - c - 1) (a - 2 * c) : ZMod 2) • v c := by
    rw [Finset.sum_congr rfl fun r hr => congrArg (_ • ·) (hRHS_rew r hr)]
    simp_rw [Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hcoeff : ∀ j ∈ Finset.range (d + 1),
        (∑ r ∈ Finset.range (M + 1),
            ((Nat.choose (2 * M - r) (M - r) : ZMod 2) *
              if j ≤ n ∧ d ≤ n + 2 * j ∧ n + 2 * j - d ≤ r then
                (Nat.choose (n - j) (r - (n + 2 * j - d)) : ZMod 2) else 0) • v j) =
          if j ≤ a / 2 then (Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) • v j else 0 := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [← sum_smul_vec]
      by_cases hcond : j ≤ n ∧ d ≤ n + 2 * j
      · rcases hcond with ⟨hjn, hdj⟩
        have hsum :
            (∑ r ∈ Finset.range (M + 1),
                (Nat.choose (2 * M - r) (M - r) : ZMod 2) *
                  if j ≤ n ∧ d ≤ n + 2 * j ∧ n + 2 * j - d ≤ r then
                    (Nat.choose (n - j) (r - (n + 2 * j - d)) : ZMod 2) else 0) =
              if n + 2 * j - d ≤ M then binomConv (n - j) M (M - (n + 2 * j - d)) else 0 := by
          rw [← sum_range_shift_binomConv (n - j) M (n + 2 * j - d)]
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [mul_comm]
          by_cases hr : n + 2 * j - d ≤ r <;> simp [hjn, hdj, hr]
        rw [hsum]
        by_cases hja : j ≤ a / 2
        · rw [if_pos (by omega : n + 2 * j - d ≤ M), if_pos hja]
          have hconv : binomConv (n - j) M (M - (n + 2 * j - d)) =
              (Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) := by
            rw [show M - (n + 2 * j - d) = a - 2 * j by omega,
              show n - j = ((b - j - 1) + 1) + M by omega,
              binomConv_add_zero, binomConv_succ_zero]
          rw [hconv]
        · rw [if_neg (by omega : ¬ n + 2 * j - d ≤ M), if_neg hja, zero_smul]
      · have h0 :
            (∑ r ∈ Finset.range (M + 1),
                (Nat.choose (2 * M - r) (M - r) : ZMod 2) *
                  if j ≤ n ∧ d ≤ n + 2 * j ∧ n + 2 * j - d ≤ r then
                    (Nat.choose (n - j) (r - (n + 2 * j - d)) : ZMod 2) else 0) = 0 :=
          Finset.sum_eq_zero fun r _ => by
            rw [if_neg (fun h => hcond ⟨h.1, h.2.1⟩), mul_zero]
        rw [h0, zero_smul]
        by_cases hja : j ≤ a / 2
        · rw [if_pos hja, hv_zero_of_lt j (by omega), smul_zero]
        · rw [if_neg hja]
    rw [Finset.sum_congr rfl hcoeff, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ => rfl
    ext c
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  have hmain : v b = ∑ c ∈ Finset.range (a / 2 + 1),
      (Nat.choose (b - c - 1) (a - 2 * c) : ZMod 2) • v c := by
    rw [← hLHS, hsymm, hRHS]
  have hcast := congrArg (SteenrodSquares.cohomologyCast (by omega : n + d = (n + b) + a)) hmain
  simp only [map_sum, map_smul] at hcast
  have hlhs_cast : SteenrodSquares.cohomologyCast (by omega : n + d = (n + b) + a) (v b) =
      sq S (n + b) a (sq S n b x) := by
    simp only [v, show b ≤ d by omega, ↓reduceDIte, SteenrodSquares.cohomologyCast_trans]
    exact (cohomologyCast_sq_eq (by omega : d - b = a) (by omega) rfl (sq S n b x)).trans
      (SteenrodSquares.cohomologyCast_rfl _)
  rw [hlhs_cast, ← Fin.sum_univ_eq_sum_range] at hcast
  rw [hcast]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hc := c.isLt
  simp only [v, show c.val ≤ d by omega, ↓reduceDIte, SteenrodSquares.cohomologyCast_trans]
  rfl

/-! ## 3. Concrete Non-Vacuous Δ-Set Sanity Check -/

/-- Non-vacuous check on `rp2Delta`: `Sq¹ [rp2Gen] ≠ 0`, while the full simplicial Adem
relations give `Sq¹ Sq² = Sq³`, `Sq² Sq² = Sq³ Sq¹`, and `Sq² Sq³ = Sq⁵ + Sq⁴ Sq¹`. -/
theorem rp2Delta_adem_sanity :
    sq rp2Delta 1 1 rp2Class ≠ 0 ∧
    sq rp2Delta 3 1 (sq rp2Delta 1 2 rp2Class) =
      SteenrodSquares.cohomologyCast (by omega) (sq rp2Delta 1 3 rp2Class) ∧
    sq rp2Delta 3 2 (sq rp2Delta 1 2 rp2Class) =
      SteenrodSquares.cohomologyCast (by omega) (sq rp2Delta 2 3 (sq rp2Delta 1 1 rp2Class)) ∧
    sq rp2Delta 4 2 (sq rp2Delta 1 3 rp2Class) =
      SteenrodSquares.cohomologyCast (by omega) (sq rp2Delta 1 5 rp2Class) +
        SteenrodSquares.cohomologyCast (by omega) (sq rp2Delta 2 4 (sq rp2Delta 1 1 rp2Class)) := by
  refine ⟨rp2_sq_one_ne_zero, sq_one_sq_two rp2Delta 1 rp2Class,
    sq_two_sq_two rp2Delta 1 rp2Class, ?_⟩
  have h := simplicial_steenrod_adem_relation rp2Delta 1 2 3 (by omega) (by omega) rp2Class
  rw [Fin.sum_univ_two] at h
  have h0 : (Nat.choose (3 - 0 - 1) (2 - 2 * 0) : ZMod 2) = 1 := by decide
  have h1 : (Nat.choose (3 - 1 - 1) (2 - 2 * 1) : ZMod 2) = 1 := by decide
  simpa only [Fin.val_zero, Fin.val_one, h0, h1, one_smul, sq_zero] using h

end SymmetryPhysics.Topology.GeometricBordism
