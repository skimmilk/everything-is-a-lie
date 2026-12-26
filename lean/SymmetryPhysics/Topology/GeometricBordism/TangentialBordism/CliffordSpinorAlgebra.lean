/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.CliffordAlgebra.Even
import Mathlib.LinearAlgebra.CliffordAlgebra.Star
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Real Euclidean Clifford Algebras and Their Faithful Spinor Representation

This module constructs the `2^k`-dimensional real Euclidean spinor representation of the real
Clifford algebras `Cl_{k, 0}` (`b = true`) and `Cl_{0, k}` (`b = false`), establishing:

1. `RealClifford b k := CliffordAlgebra (euclidQuadForm (pinSign b) k)` with sign-adapted
   anti-involution `cliffAdj b` (`reverse` for `+`, `star` for `-`).
2. Faithful representation `cliffordRep b k : RealClifford b k →ₐ[ℝ] End (SpinorSpace k)`
   satisfying `⟨ρ(x) u, v⟩ = ⟨u, ρ(cliffAdj b x) v⟩`, yielding the explicit `ℝ`-linear isomorphism
   `cliffordEquivSpinor b k : RealClifford b k ≃ₗ[ℝ] SpinorSpace k`, Hausdorff topology
   `cliffordHomeoSpinor b k`, and joint continuity of multiplication.
-/

noncomputable section

open Set Metric Topology CliffordAlgebra
open scoped RealInnerProductSpace

namespace SymmetryPhysics.Topology.GeometricBordism.Tangential

/-! ### 1. Euclidean Quadratic Form, `RealClifford`, and `cliffAdj` -/

/-- Sign parameter: `true ↦ +1` (for `Pin⁺`), `false ↦ -1` (for `Pin⁻` and `Spin`). -/
def pinSign (b : Bool) : ℝ := if b then 1 else -1

@[simp] lemma pinSign_mul_self (b : Bool) : pinSign b * pinSign b = 1 := by
  cases b <;> norm_num [pinSign]

lemma pinSign_ne_zero (b : Bool) : pinSign b ≠ 0 := by cases b <;> norm_num [pinSign]

/-- Standard Euclidean quadratic form `v ↦ s * ∑ i, (v i)²` on `Fin k → ℝ`. -/
def euclidQuadForm (s : ℝ) (k : ℕ) : QuadraticForm ℝ (Fin k → ℝ) where
  toFun v := s * ∑ i : Fin k, v i * v i
  toFun_smul a v := by
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  exists_companion' :=
    ⟨LinearMap.mk₂ ℝ (fun u v => 2 * s * ∑ i : Fin k, u i * v i)
      (fun _ _ _ => by simp [add_mul, Finset.sum_add_distrib, mul_add])
      (fun _ _ _ => by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring)
      (fun _ _ _ => by simp [mul_add, Finset.sum_add_distrib, mul_add])
      (fun _ _ _ => by
        simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => by ring),
     fun _ _ => by
      simp only [LinearMap.mk₂_apply, Pi.add_apply, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun _ _ => by ring⟩

/-- Real Clifford algebra `Cl_{k, 0}` (`b = true`) or `Cl_{0, k}` (`b = false`). -/
abbrev RealClifford (b : Bool) (k : ℕ) : Type :=
  CliffordAlgebra (euclidQuadForm (pinSign b) k)

/-- Sign-adapted Clifford anti-involution: `reverse` for `b = true`, `star` for `b = false`. -/
def cliffAdj (b : Bool) {k : ℕ} : RealClifford b k →ₗ[ℝ] RealClifford b k :=
  if b then CliffordAlgebra.reverse else CliffordAlgebra.reverse ∘ₗ CliffordAlgebra.involute.toLinearMap

lemma cliffAdj_one (b : Bool) {k : ℕ} : cliffAdj b (1 : RealClifford b k) = 1 := by
  cases b <;> simp [cliffAdj]

lemma cliffAdj_algebraMap (b : Bool) {k : ℕ} (r : ℝ) :
    cliffAdj b (algebraMap ℝ (RealClifford b k) r) = algebraMap ℝ (RealClifford b k) r := by
  cases b <;> simp [cliffAdj]

lemma cliffAdj_ι (b : Bool) {k : ℕ} (v : Fin k → ℝ) :
    cliffAdj b (ι (euclidQuadForm (pinSign b) k) v) =
      pinSign b • ι (euclidQuadForm (pinSign b) k) v := by
  cases b
  · change reverse (involute (ι _ v)) = (-1 : ℝ) • ι _ v
    rw [involute_ι, map_neg, reverse_ι, neg_one_smul]
  · change reverse (ι _ v) = (1 : ℝ) • ι _ v
    rw [reverse_ι, one_smul]

lemma cliffAdj_mul (b : Bool) {k : ℕ} (x y : RealClifford b k) :
    cliffAdj b (x * y) = cliffAdj b y * cliffAdj b x := by
  cases b <;> simp [cliffAdj, CliffordAlgebra.reverse.map_mul]

lemma cliffAdj_cliffAdj (b : Bool) {k : ℕ} (x : RealClifford b k) :
    cliffAdj b (cliffAdj b x) = x := by
  cases b
  · change star (star x) = x; exact star_star x
  · simp [cliffAdj]

lemma cliffAdj_involute (b : Bool) {k : ℕ} (x : RealClifford b k) :
    cliffAdj b (involute x) = involute (cliffAdj b x) := by
  cases b <;> simp [cliffAdj, CliffordAlgebra.reverse_involute]

/-! ### 2. `2^k`-Dimensional Euclidean Spinor Space and Representation -/

/-- The `2^k`-dimensional real Euclidean spinor space `ℝ^{2^k}` indexed by `Finset (Fin k)`. -/
abbrev SpinorSpace (k : ℕ) : Type := EuclideanSpace ℝ (Finset (Fin k))

/-- Graded sign `(-1)^{|{j ∈ S | j < i}|}` for left Clifford multiplication by `e_i`. -/
def flipSign {k : ℕ} (S : Finset (Fin k)) (i : Fin k) : ℝ :=
  (-1 : ℝ) ^ (S.filter (· < i)).card

lemma card_split_lt_gt {k : ℕ} (S : Finset (Fin k)) (i : Fin k) :
    S.card = (S.filter (· < i)).card + (S.filter (i < ·)).card + if i ∈ S then 1 else 0 := by
  have hunion : S = S.filter (· < i) ∪ S.filter (i < ·) ∪ (if i ∈ S then {i} else ∅) := by
    ext j; simp only [Finset.mem_union, Finset.mem_filter]; split_ifs with hi
    · simp only [Finset.mem_singleton]
      exact ⟨fun hj => (lt_trichotomy j i).elim (fun h => Or.inl (Or.inl ⟨hj, h⟩))
        (fun h => h.elim (fun h => Or.inr h) (fun h => Or.inl (Or.inr ⟨hj, h⟩))),
        fun h => h.elim (fun h => h.elim And.left And.left) (fun h => h ▸ hi)⟩
    · simp only [Finset.notMem_empty, or_false]
      exact ⟨fun hj => (lt_or_gt_of_ne (fun h : j = i => hi (h ▸ hj))).elim
        (fun h => Or.inl ⟨hj, h⟩) (fun h => Or.inr ⟨hj, h⟩), fun h => h.elim And.left And.left⟩
  have hd1 : Disjoint (S.filter (· < i)) (S.filter (i < ·)) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 => not_lt.mpr h1.le h2
  have hd2 : Disjoint (S.filter (· < i) ∪ S.filter (i < ·)) (if i ∈ S then {i} else ∅) := by
    split_ifs <;> simp [Finset.disjoint_singleton_right]
  conv_lhs => rw [hunion]
  rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1]; split_ifs <;> simp

private lemma flipSign_erase {k : ℕ} (S : Finset (Fin k)) (i : Fin k) :
    flipSign (S.erase i) i = flipSign S i := by
  simp only [flipSign]; congr 2; ext j; simp only [Finset.mem_filter, Finset.mem_erase]
  exact ⟨fun ⟨⟨_, hS⟩, hlt⟩ => ⟨hS, hlt⟩, fun ⟨hS, hlt⟩ => ⟨⟨ne_of_lt hlt, hS⟩, hlt⟩⟩

private lemma flipSign_insert {k : ℕ} (S : Finset (Fin k)) (i : Fin k) :
    flipSign (insert i S) i = flipSign S i := by
  simp only [flipSign]; congr 2; ext j; simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨h, hlt⟩ => ⟨h.resolve_left (ne_of_lt hlt), hlt⟩, fun ⟨hS, hlt⟩ => ⟨Or.inr hS, hlt⟩⟩

private lemma flipSign_toggle_gt {k : ℕ} (S : Finset (Fin k)) {i j : Fin k} (hij : i < j) :
    flipSign (if j ∈ S then S.erase j else insert j S) i = flipSign S i := by
  simp only [flipSign]; congr 2; ext l
  split_ifs <;> simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_insert]
  · exact ⟨fun ⟨⟨_, h⟩, hl⟩ => ⟨h, hl⟩, fun ⟨h, hl⟩ => ⟨⟨ne_of_lt (hl.trans hij), h⟩, hl⟩⟩
  · exact ⟨fun ⟨h, hl⟩ => ⟨h.resolve_left (ne_of_lt (hl.trans hij)), hl⟩, fun ⟨h, hl⟩ => ⟨Or.inr h, hl⟩⟩

private lemma flipSign_toggle_lt {k : ℕ} (S : Finset (Fin k)) {i j : Fin k} (hij : i < j) :
    flipSign (if i ∈ S then S.erase i else insert i S) j = -flipSign S j := by
  simp only [flipSign]; by_cases hi : i ∈ S
  · rw [if_pos hi]
    have hmem : i ∈ S.filter (· < j) := Finset.mem_filter.mpr ⟨hi, hij⟩
    have hsub : (S.erase i).filter (· < j) = (S.filter (· < j)).erase i := by ext l; simp [and_assoc]
    rw [hsub, Finset.card_erase_of_mem hmem]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' (Finset.one_le_card.mpr ⟨i, hmem⟩)
    rw [hm]; simp [pow_succ]
  · rw [if_neg hi]
    have hnot : i ∉ S.filter (· < j) := fun h => hi (Finset.mem_filter.mp h).1
    have hsub : (insert i S).filter (· < j) = insert i (S.filter (· < j)) := by
      ext l; simp only [Finset.mem_filter, Finset.mem_insert]
      exact ⟨fun ⟨h, hl⟩ => h.elim (fun rfl => Or.inl rfl) (fun hS => Or.inr ⟨hS, hl⟩),
        fun h => h.elim (fun hli => ⟨Or.inl hli, hli ▸ hij⟩) (fun ⟨hS, hl⟩ => ⟨Or.inr hS, hl⟩)⟩
    rw [hsub, Finset.card_insert_of_notMem hnot, pow_succ]; ring

/-- Clifford generator operator `γ_i` on `SpinorSpace k`. -/
def gammaOp (b : Bool) {k : ℕ} (i : Fin k) : SpinorSpace k →ₗ[ℝ] SpinorSpace k where
  toFun x := (EuclideanSpace.equiv (Finset (Fin k)) ℝ).symm fun S =>
    flipSign S i * if i ∈ S then x (S.erase i) else pinSign b * x (insert i S)
  map_add' x y := PiLp.ext fun S => by
    change flipSign S i * _ = flipSign S i * _ + flipSign S i * _; split_ifs <;> simp [mul_add]
  map_smul' c x := PiLp.ext fun S => by
    change flipSign S i * _ = c * (flipSign S i * _)
    split_ifs <;> simp only [PiLp.smul_apply, smul_eq_mul] <;> ring

private lemma gammaOp_sq (b : Bool) {k : ℕ} (i : Fin k) (x : SpinorSpace k) :
    gammaOp b i (gammaOp b i x) = pinSign b • x := by
  apply PiLp.ext; intro S
  have h1 : flipSign S i * flipSign S i = 1 := by simp [flipSign, ← mul_pow]
  change flipSign S i * _ = pinSign b * x S
  by_cases hi : i ∈ S
  · rw [if_pos hi]
    change flipSign S i * (flipSign (S.erase i) i * if i ∈ S.erase i then _ else pinSign b * x (insert i (S.erase i))) = _
    rw [if_neg (Finset.notMem_erase i S), flipSign_erase, Finset.insert_erase hi]
    linear_combination (pinSign b * x S) * h1
  · rw [if_neg hi]
    change flipSign S i * (pinSign b * (flipSign (insert i S) i *
      if i ∈ insert i S then x ((insert i S).erase i) else _)) = _
    rw [if_pos (Finset.mem_insert_self i S), flipSign_insert, Finset.erase_insert hi]
    linear_combination (pinSign b * x S) * h1

private lemma gammaOp_anticomm_lt (b : Bool) {k : ℕ} {i j : Fin k} (hij : i < j) (x : SpinorSpace k) :
    gammaOp b i (gammaOp b j x) + gammaOp b j (gammaOp b i x) = 0 := by
  have hne : i ≠ j := ne_of_lt hij
  apply PiLp.ext; intro S
  change (flipSign S i * _) + (flipSign S j * _) = 0
  have h1 := flipSign_toggle_lt S hij; have h2 := flipSign_toggle_gt S hij
  by_cases hi : i ∈ S <;> by_cases hj : j ∈ S <;> simp only [hi, hj, ↓reduceIte] at h1 h2 ⊢
  · change flipSign S i * (flipSign (S.erase i) j * if j ∈ S.erase i then x ((S.erase i).erase j) else _) +
      flipSign S j * (flipSign (S.erase j) i * if i ∈ S.erase j then x ((S.erase j).erase i) else _) = 0
    rw [if_pos (Finset.mem_erase.mpr ⟨hne.symm, hj⟩), if_pos (Finset.mem_erase.mpr ⟨hne, hi⟩),
      h1, h2, Finset.erase_right_comm]; ring
  · change flipSign S i * (flipSign (S.erase i) j * if j ∈ S.erase i then _ else pinSign b * x (insert j (S.erase i))) +
      flipSign S j * (pinSign b * (flipSign (insert j S) i * if i ∈ insert j S then x ((insert j S).erase i) else _)) = 0
    rw [if_neg (fun h => hj (Finset.mem_of_mem_erase h)), if_pos (Finset.mem_insert_of_mem hi),
      h1, h2, Finset.erase_insert_of_ne hne.symm]; ring
  · change flipSign S i * (pinSign b * (flipSign (insert i S) j * if j ∈ insert i S then x ((insert i S).erase j) else _)) +
      flipSign S j * (flipSign (S.erase j) i * if i ∈ S.erase j then _ else pinSign b * x (insert i (S.erase j))) = 0
    rw [if_pos (Finset.mem_insert_of_mem hj), if_neg (fun h => hi (Finset.mem_of_mem_erase h)),
      h1, h2, Finset.erase_insert_of_ne hne]; ring
  · change flipSign S i * (pinSign b * (flipSign (insert i S) j * if j ∈ insert i S then _ else pinSign b * x (insert j (insert i S)))) +
      flipSign S j * (pinSign b * (flipSign (insert j S) i * if i ∈ insert j S then _ else pinSign b * x (insert i (insert j S)))) = 0
    rw [if_neg (by simp [hne.symm, hj]), if_neg (by simp [hne, hi]), h1, h2, Finset.insert_comm]; ring

private lemma inner_gammaOp_left (b : Bool) {k : ℕ} (i : Fin k) (x y : SpinorSpace k) :
    ⟪gammaOp b i x, y⟫ = pinSign b * ⟪x, gammaOp b i y⟫ := by
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  let σ : Finset (Fin k) ≃ Finset (Fin k) :=
    { toFun := fun S => if i ∈ S then S.erase i else insert i S
      invFun := fun S => if i ∈ S then S.erase i else insert i S
      left_inv := fun S => by by_cases h : i ∈ S <;> simp [h, Finset.insert_erase]
      right_inv := fun S => by by_cases h : i ∈ S <;> simp [h, Finset.insert_erase] }
  rw [Finset.mul_sum, ← Equiv.sum_comp σ]
  refine Finset.sum_congr rfl fun S _ => ?_
  by_cases hi : i ∈ S
  · have hσ : σ S = S.erase i := if_pos hi
    change y (σ S) * (flipSign (σ S) i * if i ∈ σ S then _ else pinSign b * x (insert i (σ S))) =
      pinSign b * ((flipSign S i * if i ∈ S then y (S.erase i) else _) * x S)
    rw [hσ, if_neg (Finset.notMem_erase i S), Finset.insert_erase hi, flipSign_erase, if_pos hi]; ring
  · have hσ : σ S = insert i S := if_neg hi
    change y (σ S) * (flipSign (σ S) i * if i ∈ σ S then x ((σ S).erase i) else _) =
      pinSign b * ((flipSign S i * if i ∈ S then _ else pinSign b * y (insert i S)) * x S)
    rw [hσ, if_pos (Finset.mem_insert_self i S), Finset.erase_insert hi, flipSign_insert, if_neg hi]
    linear_combination -(y (insert i S) * flipSign S i * x S) * pinSign_mul_self b

/-- Canonical algebra homomorphism `Cl(ℝ^k, ±) → End(SpinorSpace k)` extending `e_i ↦ γ_i`. -/
def cliffordRep (b : Bool) (k : ℕ) :
    RealClifford b k →ₐ[ℝ] Module.End ℝ (SpinorSpace k) :=
  CliffordAlgebra.lift (euclidQuadForm (pinSign b) k)
    ⟨{ toFun := fun v => ∑ i : Fin k, v i • gammaOp b i
       map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
       map_smul' := fun _ _ => by simp [mul_smul, Finset.smul_sum] },
     fun v => by
      apply LinearMap.ext; intro x
      change (∑ i : Fin k, v i • gammaOp b i) ((∑ j : Fin k, v j • gammaOp b j) x) =
        (pinSign b * ∑ i : Fin k, v i * v i) • x
      simp only [LinearMap.sum_apply, LinearMap.smul_apply]
      have hsplit : ∑ i : Fin k, v i • gammaOp b i (∑ j : Fin k, v j • gammaOp b j x) =
          ∑ i : Fin k, ∑ j : Fin k, (v i * v j) • gammaOp b i (gammaOp b j x) :=
        Finset.sum_congr rfl fun i _ => by
          rw [map_sum, Finset.smul_sum]
          exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_smul]
      rw [hsplit]
      have hsym : (∑ i : Fin k, ∑ j : Fin k, (v i * v j) • gammaOp b i (gammaOp b j x)) +
          (∑ i : Fin k, ∑ j : Fin k, (v i * v j) • gammaOp b i (gammaOp b j x)) =
          (∑ i : Fin k, (v i * v i) • (pinSign b • x)) +
          (∑ i : Fin k, (v i * v i) • (pinSign b • x)) := by
        conv_lhs => arg 2; rw [Finset.sum_comm]
        rw [← Finset.sum_add_distrib]
        have hpair : ∀ i : Fin k,
            (∑ j : Fin k, (v i * v j) • gammaOp b i (gammaOp b j x)) +
            (∑ j : Fin k, (v j * v i) • gammaOp b j (gammaOp b i x)) =
            (v i * v i) • (pinSign b • x) + (v i * v i) • (pinSign b • x) := fun i => by
          rw [← Finset.sum_add_distrib, Finset.sum_eq_single i]
          · rw [gammaOp_sq]
          · intro j _ hji
            rw [mul_comm (v j) (v i), ← smul_add]
            rcases lt_or_gt_of_ne hji with hlt | hgt
            · rw [add_comm, gammaOp_anticomm_lt b hlt, smul_zero]
            · rw [gammaOp_anticomm_lt b hgt, smul_zero]
          · intro h; exact absurd (Finset.mem_univ i) h
        rw [Finset.sum_congr rfl fun i _ => hpair i, Finset.sum_add_distrib]
      have hdiag : ∑ i : Fin k, ∑ j : Fin k, (v i * v j) • gammaOp b i (gammaOp b j x) =
          ∑ i : Fin k, (v i * v i) • (pinSign b • x) :=
        smul_right_injective (SpinorSpace k) (two_ne_zero : (2 : ℝ) ≠ 0) (by
          change (2 : ℝ) • _ = (2 : ℝ) • _; rw [two_smul, two_smul]; exact hsym)
      rw [hdiag, ← Finset.sum_smul, smul_smul, mul_comm (pinSign b)]⟩

/-- Adjoint identity `⟨ρ(x) u, v⟩ = ⟨u, ρ(cliffAdj x) v⟩` for all `x ∈ Cl(ℝ^k, ±)`. -/
lemma inner_cliffordRep_left (b : Bool) {k : ℕ} (x : RealClifford b k) (u v : SpinorSpace k) :
    ⟪cliffordRep b k x u, v⟫ = ⟪u, cliffordRep b k (cliffAdj b x) v⟫ := by
  induction x using CliffordAlgebra.induction generalizing u v with
  | algebraMap r =>
    rw [cliffAdj_algebraMap]; simp [Algebra.algebraMap_eq_smul_one, inner_smul_left, inner_smul_right]
  | ι w =>
    rw [cliffAdj_ι, map_smul, LinearMap.smul_apply, inner_smul_right]
    simp only [cliffordRep, CliffordAlgebra.lift_ι_apply, LinearMap.coe_mk, AddHom.coe_mk,
      LinearMap.sum_apply, LinearMap.smul_apply, sum_inner, inner_sum, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [inner_gammaOp_left]; ring
  | add _ _ h₁ h₂ =>
    rw [map_add, map_add, map_add, LinearMap.add_apply, LinearMap.add_apply,
      inner_add_left, inner_add_right, h₁, h₂]
  | mul _ _ h₁ h₂ =>
    rw [cliffAdj_mul, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, h₁, h₂]

/-! ### 3. Basis Isomorphism `RealClifford b k ≃ₗ[ℝ] SpinorSpace k` and Continuity -/

/-- Vacuum spinor `e_∅ ∈ SpinorSpace k`. -/
def vacSpinor (k : ℕ) : SpinorSpace k := EuclideanSpace.single (∅ : Finset (Fin k)) 1

/-- Linear map `x ↦ ρ(x)(e_∅)` from `RealClifford b k` to `SpinorSpace k`. -/
def cliffordToSpinor (b : Bool) (k : ℕ) : RealClifford b k →ₗ[ℝ] SpinorSpace k where
  toFun x := cliffordRep b k x (vacSpinor k)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

/-- Ordered basis element `e_S = ∏_{i ∈ S} ι(e_i)` (increasing order on `Fin k`). -/
def cliffBasis (b : Bool) {k : ℕ} (S : Finset (Fin k)) : RealClifford b k :=
  (List.finRange k).foldr
    (fun i acc => if i ∈ S then ι (euclidQuadForm (pinSign b) k) (Pi.single i 1) * acc else acc) 1

lemma cliffordRep_ι_single (b : Bool) {k : ℕ} (i : Fin k) (u : SpinorSpace k) :
    cliffordRep b k (ι (euclidQuadForm (pinSign b) k) (Pi.single i 1)) u = gammaOp b i u := by
  simp only [cliffordRep, CliffordAlgebra.lift_ι_apply, LinearMap.coe_mk, AddHom.coe_mk,
    LinearMap.sum_apply, LinearMap.smul_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji; simp [Pi.single_eq_of_ne hji]
  · intro h; exact absurd (Finset.mem_univ i) h

private lemma gammaOp_single_of_lt (b : Bool) {k : ℕ} {i : Fin k} {T : Finset (Fin k)}
    (hT : ∀ j ∈ T, i < j) :
    gammaOp b i (EuclideanSpace.single T (1 : ℝ)) = EuclideanSpace.single (insert i T) 1 := by
  have hiT : i ∉ T := fun h => (lt_irrefl i) (hT i h)
  apply PiLp.ext; intro S
  change flipSign S i * _ = EuclideanSpace.single (insert i T) (1 : ℝ) S
  by_cases hS : S = insert i T
  · subst hS
    have hfilt : (insert i T).filter (· < i) = ∅ := Finset.filter_eq_empty_iff.mpr fun j hj =>
      (Finset.mem_insert.mp hj).elim (fun h => h ▸ lt_irrefl i) (fun hjT => not_lt.mpr (hT j hjT).le)
    rw [if_pos (Finset.mem_insert_self i T), Finset.erase_insert hiT]; simp [flipSign, hfilt]
  · simp only [PiLp.single_apply, if_neg hS]
    by_cases hi : i ∈ S
    · rw [if_pos hi, if_neg (fun h => hS (by rw [← h, Finset.insert_erase hi])), mul_zero]
    · rw [if_neg hi, if_neg (fun h => hiT (by rw [← h]; exact Finset.mem_insert_self i S))]; simp

lemma cliffordToSpinor_cliffBasis (b : Bool) {k : ℕ} (S : Finset (Fin k)) :
    cliffordToSpinor b k (cliffBasis b S) = EuclideanSpace.single S 1 := by
  have haux : ∀ (l : List (Fin k)), l.Pairwise (· < ·) →
      cliffordRep b k (l.foldr (fun i acc =>
        if i ∈ S then ι (euclidQuadForm (pinSign b) k) (Pi.single i 1) * acc else acc) 1)
        (vacSpinor k) = EuclideanSpace.single (S ∩ l.toFinset) 1 := by
    intro l hl; induction l with
    | nil => simp [vacSpinor]
    | cons a t ih =>
      rw [List.pairwise_cons] at hl
      have hlt : ∀ j ∈ S ∩ t.toFinset, a < j := fun j hj => hl.1 j (List.mem_toFinset.mp (Finset.mem_inter.mp hj).2)
      simp only [List.foldr_cons, List.toFinset_cons]
      by_cases ha : a ∈ S
      · rw [if_pos ha, map_mul, Module.End.mul_apply, ih hl.2, cliffordRep_ι_single,
          gammaOp_single_of_lt b hlt, Finset.inter_insert_of_mem ha]
      · rw [if_neg ha, ih hl.2, Finset.inter_insert_of_notMem ha]
  have hfin : (List.finRange k).toFinset = Finset.univ := by ext i; simp
  simpa [cliffordToSpinor, cliffBasis, hfin] using haux (List.finRange k) (List.pairwise_lt_finRange k)

lemma ι_single_mul_ι_single (b : Bool) {k : ℕ} (i j : Fin k) :
    ι (euclidQuadForm (pinSign b) k) (Pi.single i 1) *
      ι (euclidQuadForm (pinSign b) k) (Pi.single j 1) =
    if i = j then algebraMap ℝ _ (pinSign b)
    else -(ι (euclidQuadForm (pinSign b) k) (Pi.single j 1) *
      ι (euclidQuadForm (pinSign b) k) (Pi.single i 1)) := by
  let ei : Fin k → ℝ := Pi.single i 1
  let ej : Fin k → ℝ := Pi.single j 1
  by_cases hij : i = j
  · subst hij; rw [if_pos rfl, CliffordAlgebra.ι_sq_scalar]
    congr 1; change pinSign b * ∑ l : Fin k, ei l * ei l = pinSign b
    rw [Finset.sum_eq_single i]
    · simp [ei]
    · intro l _ hli; simp [ei, Pi.single_eq_of_ne hli]
    · intro h; exact absurd (Finset.mem_univ i) h
  · rw [if_neg hij]
    have hadd := CliffordAlgebra.ι_mul_ι_add_swap (Q := euclidQuadForm (pinSign b) k) ei ej
    have hpol : QuadraticMap.polar (euclidQuadForm (pinSign b) k) ei ej = 0 := by
      simp only [QuadraticMap.polar, euclidQuadForm, QuadraticMap.coe_mk, Pi.add_apply]
      have h0 : ∀ l : Fin k, (ei l + ej l) * (ei l + ej l) - ei l * ei l - ej l * ej l = 0 := fun l => by
        by_cases hli : l = i
        · subst hli; simp [ei, ej, Pi.single_eq_of_ne hij]
        · simp [ei, Pi.single_eq_of_ne hli]
      calc pinSign b * ∑ l : Fin k, (ei l + ej l) * (ei l + ej l) -
            pinSign b * ∑ l : Fin k, ei l * ei l - pinSign b * ∑ l : Fin k, ej l * ej l
          = pinSign b * ∑ l : Fin k, ((ei l + ej l) * (ei l + ej l) - ei l * ei l - ej l * ej l) := by
            simp [Finset.sum_sub_distrib, mul_sub]
        _ = 0 := by simp [h0]
    rw [hpol, map_zero] at hadd; exact eq_neg_of_add_eq_zero_left hadd

lemma ι_single_mul_cliffBasis (b : Bool) {k : ℕ} (i : Fin k) (S : Finset (Fin k)) :
    ι (euclidQuadForm (pinSign b) k) (Pi.single i 1) * cliffBasis b S =
      (flipSign S i * if i ∈ S then pinSign b else 1) •
        cliffBasis b (if i ∈ S then S.erase i else insert i S) := by
  let S' := if i ∈ S then S.erase i else insert i S
  have haux : ∀ (l : List (Fin k)), l.Pairwise (· < ·) → i ∈ l →
      ι (euclidQuadForm (pinSign b) k) (Pi.single i 1) *
        l.foldr (fun j acc => if j ∈ S then ι (euclidQuadForm (pinSign b) k) (Pi.single j 1) * acc else acc) 1 =
      ((-1 : ℝ) ^ ((S ∩ l.toFinset).filter (· < i)).card * if i ∈ S then pinSign b else 1) •
        l.foldr (fun j acc => if j ∈ S' then ι (euclidQuadForm (pinSign b) k) (Pi.single j 1) * acc else acc) 1 := by
    intro l hl hi; induction l with
    | nil => cases hi
    | cons a t ih =>
      rw [List.pairwise_cons] at hl
      have hrest : ∀ (r : List (Fin k)), (∀ j ∈ r, i < j) →
          r.foldr (fun j acc => if j ∈ S then ι (euclidQuadForm (pinSign b) k) (Pi.single j 1) * acc else acc) 1 =
          r.foldr (fun j acc => if j ∈ S' then ι (euclidQuadForm (pinSign b) k) (Pi.single j 1) * acc else acc) 1 := by
        intro r hr; induction r with
        | nil => rfl
        | cons c u ihu =>
          have hne : c ≠ i := ne_of_gt (hr c List.mem_cons_self)
          have hmem : c ∈ S' ↔ c ∈ S := by dsimp [S']; split_ifs <;> simp [hne]
          simp only [List.foldr_cons, hmem, ihu (fun j hj => hr j (List.mem_cons_of_mem _ hj))]
      by_cases hai : a = i
      · subst hai
        have hfilt : (S ∩ (a :: t).toFinset).filter (· < a) = ∅ :=
          Finset.filter_eq_empty_iff.mpr fun j hj => by
            rcases List.mem_cons.mp (List.mem_toFinset.mp (Finset.mem_inter.mp hj).2) with rfl | hjt
            · exact lt_irrefl _
            · exact not_lt.mpr (hl.1 j hjt).le
        simp only [List.foldr_cons, hfilt, Finset.card_empty, pow_zero, one_mul, hrest t hl.1]
        by_cases ha : a ∈ S
        · have ha' : a ∉ S' := by simp [S', ha]
          rw [if_pos ha, if_pos ha, if_neg ha', ← mul_assoc, ι_single_mul_ι_single, if_pos rfl,
            Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        · have ha' : a ∈ S' := by simp [S', ha]
          rw [if_neg ha, if_neg ha, if_pos ha', one_smul]
      · have hit : i ∈ t := (List.mem_cons.mp hi).resolve_left (Ne.symm hai)
        have hlt : a < i := hl.1 i hit
        have haS' : a ∈ S' ↔ a ∈ S := by dsimp [S']; split_ifs <;> simp [hai]
        have hat : a ∉ t.toFinset := fun h => lt_irrefl a (hl.1 a (List.mem_toFinset.mp h))
        simp only [List.foldr_cons, haS']
        by_cases ha : a ∈ S
        · rw [if_pos ha, if_pos ha]
          have hswap := ι_single_mul_ι_single b i a; rw [if_neg (ne_of_gt hlt)] at hswap
          rw [← mul_assoc, hswap, neg_mul, mul_assoc, ih hl.2 hit, mul_smul_comm, ← neg_smul]
          congr 1
          have hcard : ((S ∩ (a :: t).toFinset).filter (· < i)).card =
              ((S ∩ t.toFinset).filter (· < i)).card + 1 := by
            rw [List.toFinset_cons, Finset.inter_insert_of_mem ha]
            have heq : (insert a (S ∩ t.toFinset)).filter (· < i) =
                insert a ((S ∩ t.toFinset).filter (· < i)) := by
              ext x; simp only [Finset.mem_filter, Finset.mem_insert]
              exact ⟨fun ⟨h, hx⟩ => h.elim (fun rfl => Or.inl rfl) (fun h' => Or.inr ⟨h', hx⟩),
                fun h => h.elim (fun hxa => ⟨Or.inl hxa, hxa ▸ hlt⟩) (fun ⟨h', hx⟩ => ⟨Or.inr h', hx⟩)⟩
            rw [heq, Finset.card_insert_of_notMem (fun h => hat (Finset.mem_inter.mp (Finset.mem_filter.mp h).1).2)]
          rw [hcard, pow_succ]; ring
        · rw [if_neg ha, if_neg ha, ih hl.2 hit]; congr 3
          rw [List.toFinset_cons, Finset.inter_insert_of_notMem ha]
  have hfin : (List.finRange k).toFinset = Finset.univ := by ext j; simp
  simpa [cliffBasis, S', flipSign, hfin] using haux (List.finRange k) (List.pairwise_lt_finRange k) (List.mem_finRange i)

/-- Explicit `ℝ`-linear isomorphism `RealClifford b k ≃ₗ[ℝ] SpinorSpace k`. -/
def cliffordEquivSpinor (b : Bool) (k : ℕ) : RealClifford b k ≃ₗ[ℝ] SpinorSpace k :=
  LinearEquiv.ofLinearMap (cliffordToSpinor b k)
    { toFun := fun u => ∑ S : Finset (Fin k), u S • cliffBasis b S
      map_add' := fun _ _ => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ => by simp [mul_smul, Finset.smul_sum] }
    (LinearMap.ext fun u => by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply,
        map_sum, map_smul, cliffordToSpinor_cliffBasis]
      apply PiLp.ext; intro S
      simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul,
        PiLp.single_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte])
    (LinearMap.ext fun x => by
      simp only [LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.id_apply]
      induction x using CliffordAlgebra.left_induction with
      | algebraMap r =>
        have h1 : cliffordToSpinor b k (algebraMap ℝ _ r) = r • EuclideanSpace.single ∅ 1 := by
          have := congrArg (fun f : Module.End ℝ (SpinorSpace k) => f (vacSpinor k))
            (AlgHom.commutes (cliffordRep b k) r)
          simp only [cliffordToSpinor, LinearMap.coe_mk, AddHom.coe_mk, Algebra.algebraMap_eq_smul_one,
            LinearMap.smul_apply, Module.End.one_apply, vacSpinor] at this ⊢
          exact this
        rw [h1, Finset.sum_eq_single (∅ : Finset (Fin k))]
        · simp [cliffBasis, Algebra.algebraMap_eq_smul_one]
        · intro S _ hS; simp [hS]
        · intro h; exact absurd (Finset.mem_univ _) h
      | add _ _ h₁ h₂ => simp only [map_add, PiLp.add_apply, add_smul, Finset.sum_add_distrib, h₁, h₂]
      | ι_mul y v hy =>
        have hv : v = ∑ i : Fin k, v i • Pi.single i (1 : ℝ) := by
          ext j; simp [Finset.sum_apply, Pi.single_apply]
        have hbase : ∀ (i : Fin k) (S : Finset (Fin k)),
            ∑ T : Finset (Fin k),
              cliffordToSpinor b k (ι (euclidQuadForm (pinSign b) k) (Pi.single i 1) * cliffBasis b S) T •
                cliffBasis b T =
            ι (euclidQuadForm (pinSign b) k) (Pi.single i 1) * cliffBasis b S := fun i S => by
          rw [ι_single_mul_cliffBasis, map_smul, cliffordToSpinor_cliffBasis,
            Finset.sum_eq_single (if i ∈ S then S.erase i else insert i S)]
          · rw [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, if_pos rfl, mul_one]
          · intro T _ hT; rw [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply, if_neg hT, mul_zero, zero_smul]
          · intro h; exact absurd (Finset.mem_univ _) h
        conv_lhs => rw [← hy, hv, map_sum]
        conv_rhs => rw [← hy, hv, map_sum]
        simp only [map_smul, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
          map_sum, WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_smul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [Finset.smul_sum, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        have := congrArg (fun z => (cliffordToSpinor b k y S * v i) • z) (hbase i S)
        simpa [Finset.smul_sum, smul_smul, mul_assoc] using this)

instance instTopologicalSpaceRealClifford (b : Bool) (k : ℕ) :
    TopologicalSpace (RealClifford b k) :=
  TopologicalSpace.induced (cliffordEquivSpinor b k) inferInstance

instance instT2SpaceRealClifford (b : Bool) (k : ℕ) : T2Space (RealClifford b k) :=
  T2Space.of_injective_continuous (cliffordEquivSpinor b k).injective continuous_induced_dom

/-- Homeomorphism `RealClifford b k ≃ₜ SpinorSpace k`. -/
def cliffordHomeoSpinor (b : Bool) (k : ℕ) : RealClifford b k ≃ₜ SpinorSpace k where
  toEquiv := (cliffordEquivSpinor b k).toEquiv
  continuous_toFun := continuous_induced_dom
  continuous_invFun := continuous_induced_rng.mpr <|
    continuous_id.congr fun u => ((cliffordEquivSpinor b k).apply_symm_apply u).symm

lemma continuous_linear_realClifford {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (b : Bool) {k : ℕ} (L : RealClifford b k →ₗ[ℝ] V) : Continuous L := by
  have heq : (L : RealClifford b k → V) = (L.comp (cliffordEquivSpinor b k).symm.toLinearMap) ∘
      cliffordHomeoSpinor b k := funext fun x => by simp [cliffordHomeoSpinor]
  rw [heq]
  exact (L.comp (cliffordEquivSpinor b k).symm.toLinearMap).continuous_of_finiteDimensional.comp
    (cliffordHomeoSpinor b k).continuous

lemma continuous_endo_realClifford (b : Bool) {k : ℕ} (L : RealClifford b k →ₗ[ℝ] RealClifford b k) :
    Continuous L :=
  (cliffordHomeoSpinor b k).isInducing.continuous_iff.mpr <|
    continuous_linear_realClifford b ((cliffordEquivSpinor b k).toLinearMap.comp L)

/-- Joint continuity of the Clifford action `(x, u) ↦ ρ(x) u`. -/
lemma continuous_cliffordRep (b : Bool) (k : ℕ) :
    Continuous (fun p : RealClifford b k × SpinorSpace k => cliffordRep b k p.1 p.2) := by
  let L : RealClifford b k →ₗ[ℝ] (SpinorSpace k →L[ℝ] SpinorSpace k) :=
    { toFun := fun x => LinearMap.toContinuousLinearMap (cliffordRep b k x)
      map_add' := fun _ _ => by ext; simp
      map_smul' := fun _ _ => by ext; simp }
  exact (isBoundedBilinearMap_apply.continuous.comp
    ((continuous_linear_realClifford b L).prodMap continuous_id)).congr fun _ => rfl

/-- Multiplication in `RealClifford b k` is jointly continuous. -/
lemma continuous_mul_realClifford (b : Bool) (k : ℕ) :
    Continuous (fun p : RealClifford b k × RealClifford b k => p.1 * p.2) := by
  rw [(cliffordHomeoSpinor b k).isInducing.continuous_iff]
  have heq : (fun p : RealClifford b k × RealClifford b k => cliffordHomeoSpinor b k (p.1 * p.2)) =
      fun p => cliffordRep b k p.1 (cliffordHomeoSpinor b k p.2) := funext fun ⟨x, y⟩ => by
    change cliffordRep b k (x * y) (vacSpinor k) = cliffordRep b k x (cliffordRep b k y (vacSpinor k))
    rw [map_mul, Module.End.mul_apply]
  change Continuous (fun p : RealClifford b k × RealClifford b k => cliffordHomeoSpinor b k (p.1 * p.2))
  rw [heq]
  exact (continuous_cliffordRep b k).comp (continuous_id.prodMap (cliffordHomeoSpinor b k).continuous)

end SymmetryPhysics.Topology.GeometricBordism.Tangential
