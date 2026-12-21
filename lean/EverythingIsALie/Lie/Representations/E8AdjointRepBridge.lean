/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Lie.Weights.IsSimple
import EverythingIsALie.Lie.Algebras.ExceptionalE8E7E6
import EverythingIsALie.Lie.Representations.SOEvenSpinorRepBridge
import EverythingIsALie.Lie.Representations.SUNExteriorAndSymRepBridge
import EverythingIsALie.Lie.Representations.ClassicalRepBridge
import EverythingIsALie.Lie.Representations.E6TrinificationRepBridge
import EverythingIsALie.Lie.Representations.SO10SpinorRepBridge
import EverythingIsALie.Lie.Algebras.SimpleLieData

/-! # Exceptional `E₈` Adjoint Bridge, Root-System Decompositions & Index Sum Rules
Bridges Mathlib's Geck realization `e8LieAlgebra` (`248`-dim simple Lie algebra over `ℂ`) with
root-system decompositions and classical/exceptional module index sum rules: `finrank = 248`,
`[IsKilling]`, `[IsSimple]`, all-rep anomaly vanishing, `D₈` + `HalfSpinPos 8` root partition and
`so(16)` sum rule (`248 = 120 + 128`, `h^∨ = 30`), `su(9)` sum rule (`248 = 80 + 84 + 84̄`),
`E₆ × A₂` root partition (`240 = 72 + 6 + 81 + 81`) and index sum rule, and `D₅ × A₃` root
partition (`240 = 40 + 12 + 60 + 64 + 64`) and index sum rule. Explicit Lie-algebra subalgebra
embeddings into `e8LieAlgebra` remain open. -/

namespace EverythingIsALie.Lie.E8AdjointRepBridge
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open scoped Matrix BigOperators
open LieAlgebra EverythingIsALie.Lie SOEvenSpinorRepBridge SUNRepBridge
open SUNExteriorAndSymRepBridge ClassicalRepBridge E6TrinificationRepBridge SO10SpinorRepBridge
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

/-! ### 1. Exact `so(16) ⊂ e₈` (`D₈ ⊂ E₈`) Root Partition, `HalfSpinPos 8` Bijection & `h^∨ = 30` -/

abbrev D8Pair := {p : Fin 8 × Fin 8 // p.1 < p.2}
abbrev D8Param := D8Pair × Bool × Bool
def d8Vec (x : D8Param) : Fin 8 → ℤ := fun i =>
  (if i = x.1.1.1 then if x.2.1 then 2 else -2 else 0) + (if i = x.1.1.2 then if x.2.2 then 2 else -2 else 0)
def spinorVec (s : FockState 8) : Fin 8 → ℤ := fun i => if s i then 1 else -1

private lemma d8Vec_fst (x : D8Param) : d8Vec x x.1.1.1 = if x.2.1 then 2 else -2 := by simp [d8Vec, ne_of_lt x.1.2]
private lemma d8Vec_snd (x : D8Param) : d8Vec x x.1.1.2 = if x.2.2 then 2 else -2 := by simp [d8Vec, ne_of_gt x.1.2]
private lemma d8Vec_ne (x : D8Param) {i : Fin 8} (h1 : i ≠ x.1.1.1) (h2 : i ≠ x.1.1.2) : d8Vec x i = 0 := by simp [d8Vec, h1, h2]
private lemma spinorVec_ne_zero (s : FockState 8) (i : Fin 8) : spinorVec s i ≠ 0 := by unfold spinorVec; cases s i <;> decide
private lemma posChiral_even {k : ℕ} (s : PosChiralState k) : Even (hammingWeight s.1) := s.2
private lemma negChiral_odd {k : ℕ} (s : NegChiralState k) : Odd (hammingWeight s.1) := s.2

lemma d8Vec_isE8Vec (x : D8Param) : isE8Vec (d8Vec x) ∧ d8Vec x 0 % 2 = 0 := by
  have h1 : d8Vec x x.1.1.1 * d8Vec x x.1.1.1 = 4 := by rw [d8Vec_fst]; cases x.2.1 <;> rfl
  have h2 : d8Vec x x.1.1.2 * d8Vec x x.1.1.2 = 4 := by rw [d8Vec_snd]; cases x.2.2 <;> rfl
  have hpar : ∀ i : Fin 8, d8Vec x i % 2 = 0 := fun i => by unfold d8Vec; split_ifs <;> omega
  refine ⟨⟨by unfold dotZ; rw [Finset.sum_eq_add x.1.1.1 x.1.1.2 (ne_of_lt x.1.2) (fun j _ hj => by rw [d8Vec_ne x hj.1 hj.2, zero_mul]) (by simp) (by simp), h1, h2]; norm_num,
    fun i => by rw [hpar i, hpar 0],
    by rw [Finset.sum_eq_add x.1.1.1 x.1.1.2 (ne_of_lt x.1.2) (fun j _ hj => d8Vec_ne x hj.1 hj.2) (by simp) (by simp), d8Vec_fst, d8Vec_snd]; cases x.2.1 <;> cases x.2.2 <;> omega⟩, hpar 0⟩

lemma d8Vec_injective : Function.Injective d8Vec := by
  rintro ⟨⟨⟨a, b⟩, hab⟩, b₁, b₂⟩ ⟨⟨⟨c, d⟩, hcd⟩, c₁, c₂⟩ hxy
  have hsupp : ∀ z : D8Param, ∀ i : Fin 8, d8Vec z i ≠ 0 ↔ i = z.1.1.1 ∨ i = z.1.1.2 := fun z i => by
    by_cases h1 : i = z.1.1.1; · subst h1; simp [d8Vec_fst]; cases z.2.1 <;> decide
    by_cases h2 : i = z.1.1.2; · subst h2; simp [d8Vec_snd]; cases z.2.2 <;> decide
    simp [d8Vec_ne z h1 h2, h1, h2]
  have hp1 : a = c ∨ a = d := (hsupp (⟨(c, d), hcd⟩, c₁, c₂) a).mp (hxy ▸ (hsupp (⟨(a, b), hab⟩, b₁, b₂) a).mpr (Or.inl rfl))
  have hp2 : b = c ∨ b = d := (hsupp (⟨(c, d), hcd⟩, c₁, c₂) b).mp (hxy ▸ (hsupp (⟨(a, b), hab⟩, b₁, b₂) b).mpr (Or.inr rfl))
  have hac : a = c := by rcases hp1 with h | rfl <;> rcases hp2 with rfl | h' <;> first | exact h | (exfalso; simp only [Fin.lt_def] at hab hcd; omega)
  have hbd : b = d := by rcases hp1 with rfl | h <;> rcases hp2 with h' | h' <;> first | exact h' | (exfalso; simp only [Fin.lt_def] at hab hcd; omega)
  subst hac; subst hbd
  have h1 := congrFun hxy a; rw [d8Vec_fst (⟨(a, b), hab⟩, b₁, b₂), d8Vec_fst (⟨(a, b), hcd⟩, c₁, c₂)] at h1
  have h2 := congrFun hxy b; rw [d8Vec_snd (⟨(a, b), hab⟩, b₁, b₂), d8Vec_snd (⟨(a, b), hcd⟩, c₁, c₂)] at h2
  cases b₁ <;> cases c₁ <;> cases b₂ <;> cases c₂ <;> simp_all

private lemma sum_spinorVec (s : FockState 8) : ∑ i : Fin 8, spinorVec s i = 2 * (hammingWeight s : ℤ) - 8 := by
  simp_rw [show ∀ i : Fin 8, spinorVec s i = 2 * (if s i = true then (1 : ℤ) else 0) - 1 from fun i => by cases h : s i <;> simp [spinorVec, h],
    Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_boole, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hammingWeight]; ring

lemma spinorVec_isE8Vec_iff (s : FockState 8) : (isE8Vec (spinorVec s) ∧ spinorVec s 0 % 2 ≠ 0) ↔ Even (hammingWeight s) := by
  have hdot : dotZ (spinorVec s) (spinorVec s) = 8 := by unfold dotZ spinorVec; simp [show ∀ i : Fin 8, (if s i then (1 : ℤ) else -1) * (if s i then 1 else -1) = 1 from fun i => by cases s i <;> rfl]
  have hpar : ∀ i : Fin 8, spinorVec s i % 2 = 1 := fun i => by unfold spinorVec; cases s i <;> decide
  exact ⟨fun ⟨⟨_, _, h4⟩, _⟩ => by rw [sum_spinorVec] at h4; obtain ⟨m, hm⟩ := h4; exact ⟨(m + 2).toNat, by omega⟩,
    fun ⟨m, hm⟩ => ⟨⟨hdot, fun i => by rw [hpar i, hpar 0], by rw [sum_spinorVec, hm]; exact ⟨(m : ℤ) - 2, by push_cast; ring⟩⟩, by rw [hpar 0]; decide⟩⟩

lemma spinorVec_injective : Function.Injective spinorVec := fun s t h => funext fun i => by
  have hi := congrFun h i; cases hs : s i <;> cases ht : t i <;> simp [spinorVec, hs, ht] at hi ⊢

private lemma exists_d8Param_of_even {v : Fin 8 → ℤ} (hv : isE8Vec v) (h0 : v 0 % 2 = 0) : ∃ x : D8Param, d8Vec x = v := by
  have hval : ∀ i : Fin 8, v i = -2 ∨ v i = 0 ∨ v i = 2 := fun i => by have := isE8Vec_bounds hv i; have := hv.2.1 i; omega
  let S : Finset (Fin 8) := Finset.univ.filter fun i => v i ≠ 0
  have hS4 : ∑ i ∈ S, v i * v i = 4 * (S.card : ℤ) := by
    rw [Finset.sum_congr (g := fun _ => (4 : ℤ)) rfl fun i hi => by have hne := (Finset.mem_filter.mp hi).2; rcases hval i with h | h | h <;> [simp [h]; exact absurd h hne; simp [h]], Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hS8 : ∑ i ∈ S, v i * v i = 8 := by rw [← hv.1, dotZ]; exact Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi => by simp [show v i = 0 by simp [S] at hi; exact hi]
  obtain ⟨a, b, hab, hSab⟩ := Finset.card_eq_two.mp (show S.card = 2 by omega)
  obtain ⟨p, q, hpq, hSpq⟩ : ∃ p q : Fin 8, p < q ∧ S = {p, q} := by rcases lt_or_gt_of_ne hab with h | h; exact ⟨a, b, h, hSab⟩; exact ⟨b, a, h, by rw [hSab, Finset.pair_comm]⟩
  have hm : ∀ x ∈ S, v x = 2 ∨ v x = -2 := fun x hx => by have := (Finset.mem_filter.mp hx).2; rcases hval x with h | h | h <;> tauto
  refine ⟨(⟨(p, q), hpq⟩, decide (v p = 2), decide (v q = 2)), funext fun j => ?_⟩
  by_cases hjp : j = p; · subst hjp; rw [d8Vec_fst]; rcases hm j (by rw [hSpq]; simp) with h | h <;> simp [h]
  by_cases hjq : j = q; · subst hjq; rw [d8Vec_snd]; rcases hm j (by rw [hSpq]; simp) with h | h <;> simp [h]
  rw [d8Vec_ne _ hjp hjq]; symm; by_contra hne; have : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hne⟩; rw [hSpq] at this; simp [hjp, hjq] at this

private lemma exists_posChiral_of_odd {v : Fin 8 → ℤ} (hv : isE8Vec v) (h0 : v 0 % 2 ≠ 0) : ∃ s : PosChiralState 8, spinorVec s.1 = v := by
  let s : FockState 8 := fun i => decide (v i = 1)
  have hsv : spinorVec s = v := funext fun i => by have := isE8Vec_bounds hv i; have := hv.2.1 i; rcases (by omega : v i = 1 ∨ v i = -1) with h | h <;> simp [s, spinorVec, h]
  exact ⟨⟨s, (spinorVec_isE8Vec_iff s).mp (hsv.symm ▸ ⟨hv, h0⟩)⟩, hsv⟩

/-- Explicit bijection between the `112` `D₈` roots inside `E₈` and `D8Param`. -/
def e8EvenRootEquiv : {v : E8SubIdx 8 // v.1 0 % 2 = 0} ≃ D8Param :=
  (Equiv.ofBijective (fun x : D8Param => (⟨⟨d8Vec x, (d8Vec_isE8Vec x).1, trivial⟩, (d8Vec_isE8Vec x).2⟩ : {v : E8SubIdx 8 // v.1 0 % 2 = 0}))
    ⟨fun _ _ h => d8Vec_injective (congrArg (fun u => u.1.1) h), fun u => let ⟨x, hx⟩ := exists_d8Param_of_even u.1.2.1 u.2; ⟨x, Subtype.ext (Subtype.ext hx)⟩⟩).symm

/-- Explicit weight-preserving bijection between the `128` spinor roots of `E₈` and `PosChiralState 8`. -/
def e8SpinorRootEquivPosChiral : {v : E8SubIdx 8 // v.1 0 % 2 ≠ 0} ≃ PosChiralState 8 :=
  (Equiv.ofBijective (fun s : PosChiralState 8 => (⟨⟨spinorVec s.1, ((spinorVec_isE8Vec_iff s.1).mpr (posChiral_even s)).1, trivial⟩,
      ((spinorVec_isE8Vec_iff s.1).mpr (posChiral_even s)).2⟩ : {v : E8SubIdx 8 // v.1 0 % 2 ≠ 0}))
    ⟨fun _ _ h => Subtype.ext (spinorVec_injective (congrArg (fun u => u.1.1) h)), fun u => let ⟨s, hs⟩ := exists_posChiral_of_odd u.1.2.1 u.2; ⟨s, Subtype.ext (Subtype.ext hs)⟩⟩).symm

/-- Unified root partition equivalence `E8SubIdx 8 ≃ D8Param ⊕ PosChiralState 8` (`240 = 112 + 128`). -/
def e8IdxEquiv : E8SubIdx 8 ≃ D8Param ⊕ PosChiralState 8 where
  toFun v := if h : v.1 0 % 2 = 0 then Sum.inl (e8EvenRootEquiv ⟨v, h⟩) else Sum.inr (e8SpinorRootEquivPosChiral ⟨v, h⟩)
  invFun := Sum.elim (fun x => ⟨d8Vec x, (d8Vec_isE8Vec x).1, trivial⟩) (fun s => ⟨spinorVec s.1, ((spinorVec_isE8Vec_iff s.1).mpr (posChiral_even s)).1, trivial⟩)
  left_inv v := by dsimp only; by_cases h : v.1 0 % 2 = 0; rw [dif_pos h]; exact congrArg Subtype.val (e8EvenRootEquiv.symm_apply_apply ⟨v, h⟩); rw [dif_neg h]; exact congrArg Subtype.val (e8SpinorRootEquivPosChiral.symm_apply_apply ⟨v, h⟩)
  right_inv y := by
    cases y with
    | inl x => change (if h : d8Vec x 0 % 2 = 0 then Sum.inl (e8EvenRootEquiv ⟨⟨d8Vec x, (d8Vec_isE8Vec x).1, trivial⟩, h⟩) else _) = Sum.inl x; rw [dif_pos (d8Vec_isE8Vec x).2]; exact congrArg Sum.inl (e8EvenRootEquiv.apply_symm_apply x)
    | inr s => change (if h : spinorVec s.1 0 % 2 = 0 then _ else Sum.inr (e8SpinorRootEquivPosChiral ⟨⟨spinorVec s.1, ((spinorVec_isE8Vec_iff s.1).mpr (posChiral_even s)).1, trivial⟩, h⟩)) = Sum.inr s; rw [dif_neg ((spinorVec_isE8Vec_iff s.1).mpr (posChiral_even s)).2]; exact congrArg Sum.inr (e8SpinorRootEquivPosChiral.apply_symm_apply s)

/-- Exact Cartan weight matching between the `128` `E₈` spinor roots and `HalfSpinPos 8`. -/
theorem e8SpinorRoot_halfVec_eq_spinorWeight (u : {v : E8SubIdx 8 // v.1 0 % 2 ≠ 0}) : halfVec ℚ u.1.1 = spinorWeight 8 (e8SpinorRootEquivPosChiral u).1 := by
  have hu : u.1.1 = spinorVec (e8SpinorRootEquivPosChiral u).1 := (congrArg (fun z : {v : E8SubIdx 8 // v.1 0 % 2 ≠ 0} => z.1.1) (e8SpinorRootEquivPosChiral.symm_apply_apply u)).symm
  funext i; rw [hu]; cases h : (e8SpinorRootEquivPosChiral u).1 i <;> (simp [halfVec, spinorVec, spinorWeight, h]; try norm_num)
theorem e8SpinorRoot_doubled_eq_two_spinorWeight (u : {v : E8SubIdx 8 // v.1 0 % 2 ≠ 0}) (i : Fin 8) : (u.1.1 i : ℚ) = 2 * spinorWeight 8 (e8SpinorRootEquivPosChiral u).1 i := by
  have h := congrFun (e8SpinorRoot_halfVec_eq_spinorWeight u) i; simp only [halfVec] at h; linarith

private lemma card_chiralState {k : ℕ} (hk : 1 ≤ k) (pos : Bool) : Fintype.card (ChiralState k pos) = 2 ^ (k - 1) := by rw [Fintype.card_subtype]; exact chiralStates_card hk pos
theorem d8Param_card : Fintype.card D8Param = 112 := by rw [Fintype.card_prod, Fintype.card_prod, (by decide : Fintype.card D8Pair = 28), Fintype.card_bool]
theorem d8Roots_card : Fintype.card {v : E8SubIdx 8 // v.1 0 % 2 = 0} = 112 := by rw [Fintype.card_congr e8EvenRootEquiv, d8Param_card]
theorem d8Roots_neg_closed {v : Fin 8 → ℤ} (hv : isE8Vec v ∧ v 0 % 2 = 0) : isE8Vec (-v) ∧ (-v) 0 % 2 = 0 :=
  ⟨⟨by simpa [dotZ] using hv.1.1, fun i => by have := hv.1.2.1 i; simp only [Pi.neg_apply]; omega, by simpa [Finset.sum_neg_distrib] using dvd_neg.mpr hv.1.2.2⟩, by simp only [Pi.neg_apply]; omega⟩
theorem e8SpinorRoots_card : Fintype.card {v : E8SubIdx 8 // v.1 0 % 2 ≠ 0} = 128 := by rw [Fintype.card_congr e8SpinorRootEquivPosChiral, card_chiralState (by decide)]; norm_num
theorem e8SpinorRoots_card_eq_finrank : Fintype.card {v : E8SubIdx 8 // v.1 0 % 2 ≠ 0} = Module.finrank ℚ (HalfSpinPos 8) := by rw [e8SpinorRoots_card, finrank_halfSpinPos (by decide)]; norm_num
theorem e8Roots_card : Fintype.card (E8SubIdx 8) = 240 := by rw [Fintype.card_congr e8IdxEquiv, Fintype.card_sum, d8Param_card, card_chiralState (by decide)]; norm_num
theorem so16_finrank_eq_d8Roots_add_rank : Module.finrank ℂ (soLie 16 ℂ) = Fintype.card {v : E8SubIdx 8 // v.1 0 % 2 = 0} + 8 := by rw [finrank_soLie, d8Roots_card]

private lemma d8Roots_quadSum (c : Fin 8 → ℚ) : ∑ x : D8Param, (∑ i : Fin 8, c i * halfVec ℚ (d8Vec x) i) ^ 2 = 14 * vecQuadTrace 8 c := by
  have hterm : ∀ (p : D8Pair) (b₁ b₂ : Bool), ∑ i : Fin 8, c i * halfVec ℚ (d8Vec (p, b₁, b₂)) i = (if b₁ then c p.1.1 else -c p.1.1) + (if b₂ then c p.1.2 else -c p.1.2) := fun p b₁ b₂ => by
    rw [Finset.sum_eq_add p.1.1 p.1.2 (ne_of_lt p.2) (fun j _ hj => by simp [halfVec, d8Vec_ne (p, b₁, b₂) hj.1 hj.2]) (by simp) (by simp)]
    dsimp only [halfVec]; rw [d8Vec_fst, d8Vec_snd]; cases b₁ <;> cases b₂ <;> norm_num
  rw [Fintype.sum_prod_type]
  simp_rw [show ∀ p : D8Pair, ∑ b : Bool × Bool, (∑ i : Fin 8, c i * halfVec ℚ (d8Vec (p, b)) i) ^ 2 = 4 * (c p.1.1 ^ 2 + c p.1.2 ^ 2) from fun p => by rw [Fintype.sum_prod_type]; simp only [Fintype.sum_bool, hterm, ↓reduceIte, Bool.false_eq_true]; ring, ← Finset.mul_sum]
  have hlt : ∑ a : Fin 8, ∑ b : Fin 8, (if a < b then c a ^ 2 + c b ^ 2 else (0 : ℚ)) = ∑ p : D8Pair, (c p.1.1 ^ 2 + c p.1.2 ^ 2) := by
    rw [← Fintype.sum_prod_type', ← Finset.sum_filter]; exact Finset.sum_subtype (Finset.univ.filter fun p : Fin 8 × Fin 8 => p.1 < p.2) (p := fun p : Fin 8 × Fin 8 => p.1 < p.2) (fun _ => by simp) (fun p => c p.1 ^ 2 + c p.2 ^ 2)
  have hgt : ∑ a : Fin 8, ∑ b : Fin 8, (if b < a then c a ^ 2 + c b ^ 2 else (0 : ℚ)) = ∑ p : D8Pair, (c p.1.1 ^ 2 + c p.1.2 ^ 2) := by
    rw [Finset.sum_comm, ← hlt]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by split_ifs <;> ring
  have hsym : 2 * ∑ p : D8Pair, (c p.1.1 ^ 2 + c p.1.2 ^ 2) = ∑ a : Fin 8, ∑ b : Fin 8, if a ≠ b then c a ^ 2 + c b ^ 2 else 0 := by
    rw [two_mul]; nth_rw 1 [← hlt]; rw [← hgt, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ => (Finset.sum_add_distrib).symm.trans (Finset.sum_congr rfl fun b _ => by rcases lt_trichotomy a b with h | rfl | h <;> [simp [ne_of_lt h, h, not_lt_of_gt h]; simp; simp [ne_of_gt h, h, not_lt_of_gt h]])
  have hne : ∑ a : Fin 8, ∑ b : Fin 8, (if a ≠ b then c a ^ 2 + c b ^ 2 else (0 : ℚ)) = 14 * ∑ i : Fin 8, c i ^ 2 := by
    simp_rw [show ∀ a b : Fin 8, (if a ≠ b then c a ^ 2 + c b ^ 2 else (0 : ℚ)) = (c a ^ 2 + c b ^ 2) - (if a = b then 2 * c a ^ 2 else 0) from fun a b => by by_cases hab : a = b; subst hab; simp; ring; simp [hab],
      Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, if_pos trivial, ← Finset.mul_sum]; norm_num; ring
  rw [vecQuadTrace]; linarith

/-- Exact `E₈` root-system Cartan quadratic sum: `∑_{α ∈ E₈} (c · α)² = 30 · Tr_{16}(H(c)²)`. -/
theorem e8Roots_quadSum_eq_dualCoxeter (c : Fin 8 → ℚ) : ∑ v : E8SubIdx 8, (∑ i : Fin 8, c i * halfVec ℚ v.1 i) ^ 2 = (SimpleLieType.E8.dualCoxeter : ℚ) * vecQuadTrace 8 c := by
  rw [← Equiv.sum_comp e8IdxEquiv.symm, Fintype.sum_sum_type]
  have hspin : ∑ s : PosChiralState 8, (∑ i : Fin 8, c i * halfVec ℚ (e8IdxEquiv.symm (Sum.inr s)).1 i) ^ 2 = spinorQuadTracePos 8 c := by
    simp_rw [show ∀ s : PosChiralState 8, halfVec ℚ (e8IdxEquiv.symm (Sum.inr s)).1 = spinorWeight 8 s.1 from fun s => funext fun i => by change halfVec ℚ (spinorVec s.1) i = _; cases h : s.1 i <;> (simp [halfVec, spinorVec, spinorWeight, h]; try norm_num)]
    exact (Finset.sum_subtype (chiralStates 8 true) (p := chiralPred true) (fun _ => by simp [chiralStates]) (fun s => (∑ i : Fin 8, c i * spinorWeight 8 s i) ^ 2)).symm
  rw [show ∑ x : D8Param, (∑ i : Fin 8, c i * halfVec ℚ (e8IdxEquiv.symm (Sum.inl x)).1 i) ^ 2 = ∑ x : D8Param, (∑ i : Fin 8, c i * halfVec ℚ (d8Vec x) i) ^ 2 from rfl,
    d8Roots_quadSum, hspin, spinorQuadTracePos_dynkin_ratio (by decide : 3 ≤ 8)]; simp only [SimpleLieType.dualCoxeter]; norm_num; ring

/-- **Exact `so(16) ⊂ e₈` Real-Module Dynkin Sum (`14 + 16 = 30 = h^∨(E₈)`) & Anomaly Freedom:** -/
theorem so16_in_e8_real_module_bridge (X Y Z : soLie 16 ℂ) (c : Fin 8 → ℚ) :
    Module.finrank ℂ (soLie 16 ℂ) = 120 ∧ Module.finrank ℚ (HalfSpinPos 8) = 128 ∧ Module.finrank ℂ (soLie 16 ℂ) + Module.finrank ℚ (HalfSpinPos 8) = SimpleLieType.E8.dim ∧
    LinearMap.trace ℂ (soLie 16 ℂ) (soAdjRep 16 X * soAdjRep 16 Y) = 14 * LinearMap.trace ℂ (Fin 16 → ℂ) (soVecRep 16 X * soVecRep 16 Y) ∧
    spinorQuadTracePos 8 c = 16 * vecQuadTrace 8 c ∧ ((14 : ℚ) + 16 = SimpleLieType.E8.dualCoxeter) ∧
    repSymCubicTraceK ℂ (soAdjRep 16) X Y Z = 0 ∧ spinorCubicTracePos 8 c = 0 :=
  ⟨by rw [finrank_soLie], by rw [finrank_halfSpinPos (by decide)]; norm_num, by rw [finrank_soLie, finrank_halfSpinPos (by decide)]; simp [SimpleLieType.dim],
   by rw [so_adj_trace_eq_mul_soVecRep_trace]; norm_num, by rw [spinorQuadTracePos_dynkin_ratio (by decide : 3 ≤ 8)]; norm_num,
   by simp [SimpleLieType.dualCoxeter]; norm_num, so_adj_symCubicTrace_eq_zero X Y Z, spinorCubicTracePos_eq_zero (by decide : 4 ≤ 8) c⟩

/-! ### 2. Concrete 248-Dim `e8LieAlgebra` (`GeckConstruction`) Structural & Anomaly Bridge -/

section GeckGeneric
variable {ι M N : Type*} [Fintype ι] [DecidableEq ι] [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
  {P : RootPairing ι ℂ M N} [P.IsReduced] [P.IsCrystallographic] [P.IsIrreducible] [P.IsRootSystem]

private lemma geck_isSimple (b : P.Base) : LieAlgebra.IsSimple ℂ (RootPairing.GeckConstruction.lieAlgebra b) := by
  let H := RootPairing.GeckConstruction.cartanSubalgebra' b; let e := RootPairing.GeckConstruction.equivRootSystem b; let Q := LieAlgebra.IsKilling.rootSystem H
  refine (LieAlgebra.IsKilling.isSimple_iff_isIrreducible (H := H)).mp ?_
  obtain ⟨x₁, x₂, hxne⟩ := (RootPairing.IsIrreducible.nontrivial P).exists_pair_ne
  have : Nontrivial (Module.Dual ℂ H) := ⟨⟨e.weightMap x₁, e.weightMap x₂, fun h => hxne (e.weightEquiv.injective h)⟩⟩
  refine RootPairing.IsIrreducible.mk' Q fun q hq hne => ?_; let q' : Submodule ℂ M := q.comap e.weightMap
  have hq' : ∀ i, q' ∈ Module.End.invtSubmodule (P.reflection i) := fun i => by
    rw [Module.End.mem_invtSubmodule]; intro x hx
    have hcor : Q.coroot' (e.indexEquiv i) (e.weightMap x) = P.coroot' i x := by
      have ht := LinearMap.congr_fun (e.toHom.weight_coweight_transpose_apply P Q (Q.coroot (e.indexEquiv i))) x
      have hc := e.toHom.coroot_coweightMap_apply P Q (e.indexEquiv i); rw [Equiv.symm_apply_apply] at hc; simpa [hc] using ht
    change e.weightMap (P.reflection i x) ∈ q; rw [show e.weightMap (P.reflection i x) = Q.reflection (e.indexEquiv i) (e.weightMap x) by simp only [RootPairing.reflection_apply, map_sub, map_smul, hcor, e.toHom.root_weightMap_apply P Q i]]
    exact hq (e.indexEquiv i) hx
  have hne' : q' ≠ ⊥ := by
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne; intro hbot
    have hmem : e.weightEquiv.symm y ∈ q' := by change e.weightMap (e.weightEquiv.symm y) ∈ q; simpa using hy
    rw [hbot, Submodule.mem_bot] at hmem; exact hy0 (by simpa [hmem] using (e.weightEquiv.apply_symm_apply y).symm)
  rw [eq_top_iff]; intro y _; have hmem : e.weightEquiv.symm y ∈ q' := (RootPairing.IsIrreducible.eq_top_of_invtSubmodule_reflection q' hq' hne') ▸ Submodule.mem_top; simpa [q'] using hmem

private lemma geck_cartan_finrank (b : P.Base) : Module.finrank ℂ (RootPairing.GeckConstruction.cartanSubalgebra' b) = Module.finrank ℂ N :=
  (RootPairing.GeckConstruction.equivRootSystem b).coweightEquiv.finrank_eq

private lemma geck_finrank (b : P.Base) (hpos : 0 < Module.finrank ℂ N) :
    Module.finrank ℂ (RootPairing.GeckConstruction.lieAlgebra b) = Module.finrank ℂ N + Fintype.card ι := by
  classical
  let L := RootPairing.GeckConstruction.lieAlgebra b; let H := RootPairing.GeckConstruction.cartanSubalgebra' b
  have hds := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (LieSubmodule.iSupIndep_toSubmodule.mpr <| LieModule.iSupIndep_genWeightSpace' ℂ H L) (LieSubmodule.iSup_toSubmodule_eq_top.mpr <| LieModule.iSup_genWeightSpace_eq_top' ℂ H L)
  have hsum : Module.finrank ℂ L = ∑ χ : LieModule.Weight ℂ H L, Module.finrank ℂ (LieAlgebra.rootSpace H χ) := by rw [← (LinearEquiv.ofBijective (DirectSum.coeLinearMap _) hds).finrank_eq, Module.finrank_directSum]; rfl
  rw [hsum, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun χ : LieModule.Weight ℂ H L => χ.IsNonZero)]
  have hnz : ∑ χ ∈ Finset.univ.filter (fun χ : LieModule.Weight ℂ H L => χ.IsNonZero), Module.finrank ℂ (LieAlgebra.rootSpace H χ) = Fintype.card ι := by
    rw [Finset.sum_congr rfl fun χ hχ => LieAlgebra.IsKilling.finrank_rootSpace_eq_one χ (Finset.mem_filter.mp hχ).2, Finset.sum_const, smul_eq_mul, mul_one,
      show (Finset.univ.filter (fun χ : LieModule.Weight ℂ H L => χ.IsNonZero)).card = Fintype.card H.root by rw [Fintype.card_coe], ← Fintype.card_congr (RootPairing.GeckConstruction.equivRootSystem b).indexEquiv]
  have hzero_ne : LieAlgebra.rootSpace H (0 : H → ℂ) ≠ ⊥ := by
    rw [LieAlgebra.rootSpace_zero_eq ℂ L H]; intro hbot
    have h0 : Module.finrank ℂ H = 0 := (show Module.finrank ℂ H = Module.finrank ℂ H.toLieSubmodule.toSubmodule from rfl).trans ((congrArg (fun S : Submodule ℂ L => Module.finrank ℂ S) (congrArg LieSubmodule.toSubmodule hbot)).trans (finrank_bot ℂ L))
    rw [geck_cartan_finrank b] at h0; omega
  let χ₀ : LieModule.Weight ℂ H L := ⟨0, hzero_ne⟩
  have hfilt : Finset.univ.filter (fun χ : LieModule.Weight ℂ H L => ¬ χ.IsNonZero) = {χ₀} := by
    ext χ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, LieModule.Weight.IsNonZero, not_not]; exact ⟨fun h => LieModule.Weight.ext fun x => congrFun h x, fun h => h ▸ rfl⟩
  rw [hnz, hfilt, Finset.sum_singleton, show LieAlgebra.rootSpace H χ₀ = H.toLieSubmodule from LieAlgebra.rootSpace_zero_eq ℂ L H, show Module.finrank ℂ H.toLieSubmodule = Module.finrank ℂ H from rfl, geck_cartan_finrank b, add_comm]

private lemma geck_neg_one_in_weyl (b : P.Base) (hNeg : ∃ w ∈ P.weylGroup, ∀ x : M, w • x = -x) :
    ∃ w ∈ (LieAlgebra.IsKilling.rootSystem (RootPairing.GeckConstruction.cartanSubalgebra' b)).weylGroup, ∀ α : Module.Dual ℂ (RootPairing.GeckConstruction.cartanSubalgebra' b), w • α = -α := by
  let e := RootPairing.GeckConstruction.equivRootSystem b; obtain ⟨w, hwW, hwNeg⟩ := hNeg
  exact ⟨rootEquivConj e w, rootEquivConj_mem_weylGroup e hwW, fun α => by change e.weightMap (w • (RootPairing.Equiv.weightEquiv _ _ e).symm α) = -α; rw [hwNeg, map_neg, RootPairing.Equiv.weightMap_weightEquiv_symm]⟩
end GeckGeneric

noncomputable abbrev e8Cartan := RootPairing.GeckConstruction.cartanSubalgebra' (e8Base ℂ)
instance e8LieAlgebra_isKilling : LieAlgebra.IsKilling ℂ e8LieAlgebra := LieAlgebra.HasTrivialRadical.instIsKilling ℂ e8LieAlgebra
instance e8LieAlgebra_isSimple : LieAlgebra.IsSimple ℂ e8LieAlgebra := geck_isSimple (e8Base ℂ)
private lemma e8SubSpace8_finrank : Module.finrank ℂ (e8SubSpace ℂ 8) = 8 := by rw [show e8SubSpace ℂ 8 = (⊤ : Submodule ℂ (Fin 8 → ℂ)) from rfl, finrank_top, Module.finrank_fin_fun]
theorem e8Cartan_finrank : Module.finrank ℂ e8Cartan = 8 := (geck_cartan_finrank (e8Base ℂ)).trans e8SubSpace8_finrank
/-- **Concrete Dimension of `e8LieAlgebra`:** `Module.finrank ℂ e8LieAlgebra = 248` (`8 + 240`). -/
theorem e8LieAlgebra_finrank : Module.finrank ℂ e8LieAlgebra = 248 := by rw [geck_finrank (e8Base ℂ) (by rw [e8SubSpace8_finrank]; norm_num), e8SubSpace8_finrank, e8Roots_card]
theorem e8LieAlgebra_finrank_eq_dim : Module.finrank ℂ e8LieAlgebra = SimpleLieType.E8.dim := by rw [e8LieAlgebra_finrank]; rfl
theorem e8LieAlgebra_neg_one_in_weylGroup : ∃ w ∈ (LieAlgebra.IsKilling.rootSystem e8Cartan).weylGroup, ∀ α : Module.Dual ℂ e8Cartan, w • α = -α := geck_neg_one_in_weyl (e8Base ℂ) (e8_neg_one_in_weylGroup ℂ)
/-- **Unconditional Off-Cartan Cubic & Odd-Cartan Anomaly Vanishing on `e8LieAlgebra`:** -/
theorem e8LieAlgebra_anomaly_bridge {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (ρ : e8LieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) :
    (∀ x y z : e8LieAlgebra, repSymCubicTraceK ℂ ρ x y z = 0) ∧ (∀ x : e8LieAlgebra, LinearMap.trace ℂ V ((ρ x) ^ 3) = 0) ∧
    (∀ (k : ℕ) (h : e8Cartan), LinearMap.trace ℂ V ((ρ (h : e8LieAlgebra)) ^ (2 * k + 1)) = 0) ∧
    (∀ x y z : e8LieAlgebra, repSymCubicTraceK ℂ (LieAlgebra.ad ℂ e8LieAlgebra) x y z = 0) :=
  ⟨(e8_all_fin_dim_reps_anomaly_free ρ).1, (e8_all_fin_dim_reps_anomaly_free ρ).2,
   isKilling_cartan_trace_odd_pow_eq_zero_of_neg_one_in_weyl e8Cartan e8LieAlgebra_neg_one_in_weylGroup ρ,
   (e8_all_fin_dim_reps_anomaly_free (LieAlgebra.ad ℂ e8LieAlgebra)).1⟩

/-! ### 3. Exact `su(9) ⊂ e₈` (`A₈ ⊂ E₈`) Real-Module Decomposition (`248 = 80 + 84 + 84̄`) -/

/-- **`su(9) ⊂ e₈` Real-Module Bridge (`80 + 84 + 84 = 248`, `T = 9 + 21/2 + 21/2 = 30`, `A = 0 + 9 - 9 = 0`):** -/
theorem su9_in_e8_real_module_bridge (X Y Z : SL 9) :
    (Module.finrank ℂ (SL 9) = 80 ∧ Module.finrank ℂ (ExtSpace 9 3) = 84 ∧ Module.finrank ℂ (ExtSpace 9 6) = 84 ∧
     Module.finrank ℂ (SL 9) + Module.finrank ℂ (ExtSpace 9 3) + Module.finrank ℂ (ExtSpace 9 6) = Module.finrank ℂ e8LieAlgebra) ∧
    (LinearMap.trace ℂ (SL 9) (LieAlgebra.ad ℂ (SL 9) X * LieAlgebra.ad ℂ (SL 9) Y) + LinearMap.trace ℂ (ExtSpace 9 3) (slExtRep 9 3 X * slExtRep 9 3 Y) +
       LinearMap.trace ℂ (ExtSpace 9 6) (slExtRep 9 6 X * slExtRep 9 6 Y) = (2 * (SimpleLieType.E8.dualCoxeter : ℂ)) * Matrix.trace (X.val * Y.val)) ∧
    (repSymCubicTraceK ℂ (LieAlgebra.ad ℂ (SL 9)) X Y Z = 0 ∧ repSymCubicTraceK ℂ (slExtRep 9 3) X Y Z = 9 * repSymCubicTraceK ℂ (slFundRep 9) X Y Z ∧
     repSymCubicTraceK ℂ (slExtRep 9 6) X Y Z = -9 * repSymCubicTraceK ℂ (slFundRep 9) X Y Z ∧
     repSymCubicTraceK ℂ (LieAlgebra.ad ℂ (SL 9)) X Y Z + repSymCubicTraceK ℂ (slExtRep 9 3) X Y Z + repSymCubicTraceK ℂ (slExtRep 9 6) X Y Z = 0) := by
  have h80 : Module.finrank ℂ (SL 9) = 80 := by rw [(slAdjointRep_finrank (by decide : 2 ≤ 9)).1]; norm_num
  have h84a : Module.finrank ℂ (ExtSpace 9 3) = 84 := by rw [slExtRep_finrank]; decide
  have h84b : Module.finrank ℂ (ExtSpace 9 6) = 84 := by rw [slExtRep_finrank]; decide
  have hcA := (slAdjointRep_cubicTrace (by decide : 2 ≤ 9) X Y Z).1
  have hc3 : repSymCubicTraceK ℂ (slExtRep 9 3) X Y Z = 9 * repSymCubicTraceK ℂ (slFundRep 9) X Y Z := by rw [slExtRep_cubicTrace (by decide : 3 ≤ 9) 3 X Y Z, show extCubicCoeff 9 3 = 9 by decide]; norm_cast
  have hc6 : repSymCubicTraceK ℂ (slExtRep 9 6) X Y Z = -9 * repSymCubicTraceK ℂ (slFundRep 9) X Y Z := by rw [slExtRep_cubicTrace (by decide : 3 ≤ 9) 6 X Y Z, show extCubicCoeff 9 6 = -9 by decide]; push_cast; ring
  exact ⟨⟨h80, h84a, h84b, by rw [h80, h84a, h84b, e8LieAlgebra_finrank]⟩,
    by rw [(slAdjointRep_quadTrace (by decide : 2 ≤ 9) X Y).1, slExtRep_quadTrace (by decide : 2 ≤ 9) 3 X Y, slExtRep_quadTrace (by decide : 2 ≤ 9) 6 X Y, show extQuadCoeff 9 3 = 21 by decide, show extQuadCoeff 9 6 = 21 by decide]; simp only [SimpleLieType.dualCoxeter]; push_cast; ring,
    ⟨hcA, hc3, hc6, by rw [hcA, hc3, hc6]; ring⟩⟩

/-! ### 4. Heterotic & GUT Maximal Branchings: `e₆ × su(3) ⊂ e₈` and `so(10) × su(4) ⊂ e₈` -/

private lemma card_subtype_sum {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (e : α ≃ β ⊕ γ) (P : α → Prop)
    [DecidablePred P] [DecidablePred fun b => P (e.symm (Sum.inl b))] [DecidablePred fun c => P (e.symm (Sum.inr c))] :
    Fintype.card {a : α // P a} = Fintype.card {b : β // P (e.symm (Sum.inl b))} + Fintype.card {c : γ // P (e.symm (Sum.inr c))} := by
  let Q : β ⊕ γ → Prop := Sum.elim (fun b => P (e.symm (Sum.inl b))) (fun c => P (e.symm (Sum.inr c)))
  have : DecidablePred Q := fun y => by cases y <;> dsimp [Q] <;> infer_instance
  rw [← Fintype.card_sum]; refine Fintype.card_congr ((Equiv.subtypeEquiv e (p := P) (q := Q) fun a => by cases h : e a with | inl b => simp [Q, show e.symm (Sum.inl b) = a from h ▸ e.symm_apply_apply a] | inr c => simp [Q, show e.symm (Sum.inr c) = a from h ▸ e.symm_apply_apply a]).trans
    ⟨fun ⟨y, hy⟩ => match y, hy with | Sum.inl b, h => Sum.inl ⟨b, h⟩ | Sum.inr c, h => Sum.inr ⟨c, h⟩, Sum.elim (fun b => ⟨Sum.inl b.1, b.2⟩) (fun c => ⟨Sum.inr c.1, c.2⟩), fun ⟨y, _⟩ => by cases y <;> rfl, fun y => by cases y <;> rfl⟩)
private lemma card_subtype_prod_snd {α β : Type*} [Fintype α] [Fintype β] (Q : β → Prop) [DecidablePred Q] :
    Fintype.card {p : α × β // Q p.2} = Fintype.card α * Fintype.card {b : β // Q b} := by
  rw [← Fintype.card_prod]; exact Fintype.card_congr ⟨fun ⟨⟨a, b⟩, h⟩ => (a, ⟨b, h⟩), fun ⟨a, ⟨b, h⟩⟩ => ⟨(a, b), h⟩, fun ⟨⟨_, _⟩, _⟩ => rfl, fun ⟨_, ⟨_, _⟩⟩ => rfl⟩
private lemma card_sub_true {α : Type*} [Fintype α] {P : α → Prop} [DecidablePred P] (h : ∀ a, P a) : Fintype.card {a : α // P a} = Fintype.card α := by simp [h]
private lemma card_sub_false {α : Type*} [Fintype α] {P : α → Prop} [DecidablePred P] (h : ∀ a, ¬P a) : Fintype.card {a : α // P a} = 0 := by simp [h]

abbrev D5Param := {p : Fin 5 × Fin 5 // p.1 < p.2} × Bool × Bool
abbrev D3Param := {p : Fin 3 × Fin 3 // p.1 < p.2} × Bool × Bool
abbrev Vec10x6 := (Fin 5 × Bool) × (Fin 3 × Bool)

private def d8SplitEquiv : D8Param ≃ D5Param ⊕ (D3Param ⊕ Vec10x6) where
  toFun x := if h2 : x.1.1.2.1 < 5 then Sum.inl (⟨(⟨x.1.1.1.1, lt_trans x.1.2 h2⟩, ⟨x.1.1.2.1, h2⟩), x.1.2⟩, x.2)
    else if h1 : 5 ≤ x.1.1.1.1 then Sum.inr (Sum.inl (⟨(⟨x.1.1.1.1 - 5, by omega⟩, ⟨x.1.1.2.1 - 5, by omega⟩), by have := x.1.2; change x.1.1.1.1 - 5 < x.1.1.2.1 - 5; omega⟩, x.2))
    else Sum.inr (Sum.inr ((⟨x.1.1.1.1, by omega⟩, x.2.1), (⟨x.1.1.2.1 - 5, by omega⟩, x.2.2)))
  invFun := Sum.elim (fun y => (⟨(⟨y.1.1.1.1, by omega⟩, ⟨y.1.1.2.1, by omega⟩), y.1.2⟩, y.2))
    (Sum.elim (fun y => (⟨(⟨y.1.1.1.1 + 5, by omega⟩, ⟨y.1.1.2.1 + 5, by omega⟩), by have := y.1.2; change y.1.1.1.1 + 5 < y.1.1.2.1 + 5; omega⟩, y.2))
      (fun y => (⟨(⟨y.1.1.1, by omega⟩, ⟨y.2.1.1 + 5, by omega⟩), by change y.1.1.1 < y.2.1.1 + 5; omega⟩, (y.1.2, y.2.2))))
  left_inv x := by dsimp only; split_ifs with h2 h1; rfl; exact Prod.ext (Subtype.ext (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))) rfl; exact Prod.ext (Subtype.ext (Prod.ext rfl (Fin.ext (by dsimp; omega)))) rfl
  right_inv y := by
    rcases y with y | (y | y)
    · change (if h2 : y.1.1.2.1 < 5 then Sum.inl _ else _) = Sum.inl y; rw [dif_pos y.1.1.2.2]; rfl
    · change (if h2 : y.1.1.2.1 + 5 < 5 then _ else if h1 : 5 ≤ y.1.1.1.1 + 5 then Sum.inr (Sum.inl _) else _) = Sum.inr (Sum.inl y); rw [dif_neg (by omega), dif_pos (by omega)]; exact congrArg (Sum.inr ∘ Sum.inl) (Prod.ext (Subtype.ext (Prod.ext (Fin.ext (by dsimp; omega)) (Fin.ext (by dsimp; omega)))) rfl)
    · change (if h2 : y.2.1.1 + 5 < 5 then _ else if h1 : 5 ≤ y.1.1.1 then _ else Sum.inr (Sum.inr _)) = Sum.inr (Sum.inr y); rw [dif_neg (by omega), dif_neg (by omega)]; exact congrArg (Sum.inr ∘ Sum.inr) (Prod.ext rfl (Prod.ext (Fin.ext (by dsimp; omega)) rfl))

private def splitFock53 : FockState 8 ≃ FockState 5 × FockState 3 where
  toFun s := (fun i => s (Fin.castAdd 3 i), fun j => s (Fin.natAdd 5 j))
  invFun p i := if h : i.1 < 5 then p.1 ⟨i.1, h⟩ else p.2 ⟨i.1 - 5, by omega⟩
  left_inv s := funext fun i => by dsimp only; split_ifs with h; exact rfl; exact congrArg s (Fin.ext (by dsimp [Fin.natAdd]; omega))
  right_inv p := Prod.ext (funext fun i => by simp [Fin.castAdd, i.2]) (funext fun j => by change (if h : 5 + j.1 < 5 then _ else p.2 ⟨5 + j.1 - 5, _⟩) = p.2 j; rw [dif_neg (by omega)]; exact congrArg p.2 (Fin.ext (by dsimp; omega)))

private lemma hammingWeight_splitFock53 (s : FockState 8) : hammingWeight s = hammingWeight (splitFock53 s).1 + hammingWeight (splitFock53 s).2 := by
  have h1 : ∀ {k : ℕ} (t : FockState k), hammingWeight t = ∑ i : Fin k, if t i = true then 1 else 0 := fun t => by simp [hammingWeight, Finset.sum_boole]
  rw [h1, h1, h1]; exact Fin.sum_univ_add (a := 5) (b := 3) (fun i : Fin (5 + 3) => if s i = true then 1 else 0)

/-- Chiral spinor branching `PosChiralState 8 ≃ (S⁺₅ × S⁺₃) ⊕ (S⁻₅ × S⁻₃)` (`128 = 16·4 + 16·4`). -/
def posChiral8Equiv : PosChiralState 8 ≃ (PosChiralState 5 × PosChiralState 3) ⊕ (NegChiralState 5 × NegChiralState 3) where
  toFun s := let p := splitFock53 s.1; if h : Even (hammingWeight p.1) then Sum.inl (⟨p.1, h⟩, ⟨p.2, (Nat.even_add.mp (hammingWeight_splitFock53 s.1 ▸ posChiral_even s)).mp h⟩)
    else Sum.inr (⟨p.1, Nat.not_even_iff_odd.mp h⟩, ⟨p.2, Nat.not_even_iff_odd.mp fun he => h ((Nat.even_add.mp (hammingWeight_splitFock53 s.1 ▸ posChiral_even s)).mpr he)⟩)
  invFun := Sum.elim (fun q => ⟨splitFock53.symm (q.1.1, q.2.1), by show Even (hammingWeight _); rw [hammingWeight_splitFock53, splitFock53.apply_symm_apply]; exact Even.add (posChiral_even q.1) (posChiral_even q.2)⟩)
    (fun q => ⟨splitFock53.symm (q.1.1, q.2.1), by show Even (hammingWeight _); rw [hammingWeight_splitFock53, splitFock53.apply_symm_apply]; exact Odd.add_odd (negChiral_odd q.1) (negChiral_odd q.2)⟩)
  left_inv s := by dsimp only; split_ifs <;> exact Subtype.ext (splitFock53.symm_apply_apply s.1)
  right_inv y := by cases y with | inl q => simp only [Sum.elim_inl, splitFock53.apply_symm_apply]; split_ifs with h; rfl; exact absurd (posChiral_even q.1) h | inr q => simp only [Sum.elim_inr, splitFock53.apply_symm_apply]; split_ifs with h; exact absurd h (Nat.not_even_iff_odd.mpr (negChiral_odd q.1)); rfl

private lemma card_e8_decomp (P : (Fin 8 → ℤ) → Prop) [DecidablePred P] :
    Fintype.card {v : E8SubIdx 8 // P v.1} = Fintype.card {y : D5Param // P (d8Vec (d8SplitEquiv.symm (Sum.inl y)))} +
      Fintype.card {y : D3Param // P (d8Vec (d8SplitEquiv.symm (Sum.inr (Sum.inl y))))} + Fintype.card {y : Vec10x6 // P (d8Vec (d8SplitEquiv.symm (Sum.inr (Sum.inr y))))} +
      Fintype.card {q : PosChiralState 5 × PosChiralState 3 // P (spinorVec (splitFock53.symm (q.1.1, q.2.1)))} +
      Fintype.card {q : NegChiralState 5 × NegChiralState 3 // P (spinorVec (splitFock53.symm (q.1.1, q.2.1)))} := by
  have h1 := card_subtype_sum e8IdxEquiv (fun v : E8SubIdx 8 => P v.1); have h2 := card_subtype_sum d8SplitEquiv (fun x : D8Param => P (d8Vec x))
  have h3 := card_subtype_sum (Equiv.refl (D3Param ⊕ Vec10x6)) (fun z => P (d8Vec (d8SplitEquiv.symm (Sum.inr z))))
  have h4 := card_subtype_sum posChiral8Equiv (fun s : PosChiralState 8 => P (spinorVec s.1))
  change _ = Fintype.card {x : D8Param // P (d8Vec x)} + Fintype.card {s : PosChiralState 8 // P (spinorVec s.1)} at h1
  change _ = Fintype.card {y : D3Param // P (d8Vec (d8SplitEquiv.symm (Sum.inr (Sum.inl y))))} + Fintype.card {y : Vec10x6 // P (d8Vec (d8SplitEquiv.symm (Sum.inr (Sum.inr y))))} at h3
  change _ = Fintype.card {q : PosChiralState 5 × PosChiralState 3 // P (spinorVec (splitFock53.symm (q.1.1, q.2.1)))} + Fintype.card {q : NegChiralState 5 × NegChiralState 3 // P (spinorVec (splitFock53.symm (q.1.1, q.2.1)))} at h4; omega

private lemma card_d5Param : Fintype.card D5Param = 40 := by rw [Fintype.card_prod, Fintype.card_prod, (by decide : Fintype.card {p : Fin 5 × Fin 5 // p.1 < p.2} = 10), Fintype.card_bool]
private lemma card_d3Param : Fintype.card D3Param = 12 := by rw [Fintype.card_prod, Fintype.card_prod, (by decide : Fintype.card {p : Fin 3 × Fin 3 // p.1 < p.2} = 3), Fintype.card_bool]
private lemma card_vec10x6 : Fintype.card Vec10x6 = 60 := by rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin, Fintype.card_bool]
private def v3 (p : Fin 3 × Bool) (k : Fin 3) : ℤ := if k = p.1 then if p.2 then 2 else -2 else 0
private def s3 (t : FockState 3) (k : Fin 3) : ℤ := if t k then 1 else -1
private abbrev g8 (v : Fin 8 → ℤ) : ℤ := (v 5 - 2 * v 6 - v 7) % 6
private abbrev g3 (f : Fin 3 → ℤ) : ℤ := (f 0 - 2 * f 1 - f 2) % 6

private lemma d8Split_tail (j : Fin 3) :
    (∀ y : D5Param, d8Vec (d8SplitEquiv.symm (Sum.inl y)) ⟨j.1 + 5, by omega⟩ = 0) ∧
    (∀ y : Vec10x6, d8Vec (d8SplitEquiv.symm (Sum.inr (Sum.inr y))) ⟨j.1 + 5, by omega⟩ = v3 y.2 j) :=
  ⟨fun y => d8Vec_ne _ (Fin.ne_of_val_ne (by dsimp [d8SplitEquiv]; omega)) (Fin.ne_of_val_ne (by dsimp [d8SplitEquiv]; omega)),
   fun y => by have hne : (⟨j.1 + 5, by omega⟩ : Fin 8) ≠ ⟨y.1.1.1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
               have heq : ((⟨j.1 + 5, by omega⟩ : Fin 8) = ⟨y.2.1.1 + 5, by omega⟩) ↔ j = y.2.1 := by simp [Fin.ext_iff]
               simp only [d8Vec, d8SplitEquiv, v3, Equiv.coe_fn_symm_mk, Sum.elim_inr, hne, ↓reduceIte, zero_add, heq]; rfl⟩
private lemma spinor_tail (a : FockState 5) (b : FockState 3) (j : Fin 3) : spinorVec (splitFock53.symm (a, b)) ⟨j.1 + 5, by omega⟩ = s3 b j := by
  have h : splitFock53.symm (a, b) ⟨j.1 + 5, by omega⟩ = b j := by change (if h : j.1 + 5 < 5 then a ⟨j.1 + 5, h⟩ else b ⟨j.1 + 5 - 5, _⟩) = b j; rw [dif_neg (by omega)]; exact congrArg b (Fin.ext (by dsimp; omega))
  simp [spinorVec, s3, h]
private lemma tail_567 :
    (∀ y : D5Param, d8Vec (d8SplitEquiv.symm (Sum.inl y)) 5 = 0 ∧ d8Vec (d8SplitEquiv.symm (Sum.inl y)) 6 = 0 ∧ d8Vec (d8SplitEquiv.symm (Sum.inl y)) 7 = 0) ∧
    (∀ y : Vec10x6, d8Vec (d8SplitEquiv.symm (Sum.inr (Sum.inr y))) 5 = v3 y.2 0 ∧ d8Vec (d8SplitEquiv.symm (Sum.inr (Sum.inr y))) 6 = v3 y.2 1 ∧ d8Vec (d8SplitEquiv.symm (Sum.inr (Sum.inr y))) 7 = v3 y.2 2) ∧
    (∀ a b, spinorVec (splitFock53.symm (a, b)) 5 = s3 b 0 ∧ spinorVec (splitFock53.symm (a, b)) 6 = s3 b 1 ∧ spinorVec (splitFock53.symm (a, b)) 7 = s3 b 2) :=
  ⟨fun y => ⟨(d8Split_tail 0).1 y, (d8Split_tail 1).1 y, (d8Split_tail 2).1 y⟩, fun y => ⟨(d8Split_tail 0).2 y, (d8Split_tail 1).2 y, (d8Split_tail 2).2 y⟩, fun a b => ⟨spinor_tail a b 0, spinor_tail a b 1, spinor_tail a b 2⟩⟩

abbrev isD5RootVec (v : Fin 8 → ℤ) : Prop := v 5 = 0 ∧ v 6 = 0 ∧ v 7 = 0
abbrev isA3RootVec (v : Fin 8 → ℤ) : Prop := v 0 = 0 ∧ v 1 = 0 ∧ v 2 = 0 ∧ v 3 = 0 ∧ v 4 = 0
abbrev isE6RootVec (v : Fin 8 → ℤ) : Prop := v 5 = v 6 ∧ v 6 + v 7 = 0
abbrev isA2RootVec (v : Fin 8 → ℤ) : Prop := isA3RootVec v ∧ v 5 + v 6 - v 7 = 0
abbrev isE6A2BiFundVec (v : Fin 8 → ℤ) : Prop := (v 5 - 2 * v 6 - v 7) % 6 = 2
abbrev isE6A2BiAntifundVec (v : Fin 8 → ℤ) : Prop := (v 5 - 2 * v 6 - v 7) % 6 = 4
abbrev isD5A3VecVec (v : Fin 8 → ℤ) : Prop := v 0 % 2 = 0 ∧ ¬isD5RootVec v ∧ ¬isA3RootVec v
abbrev isD5A3SpinPosVec (v : Fin 8 → ℤ) : Prop := v 0 % 2 ≠ 0 ∧ Even (Finset.univ.filter fun j : Fin 3 => v ⟨j.1 + 5, by omega⟩ = 1).card
abbrev isD5A3SpinNegVec (v : Fin 8 → ℤ) : Prop := v 0 % 2 ≠ 0 ∧ Odd (Finset.univ.filter fun j : Fin 3 => v ⟨j.1 + 5, by omega⟩ = 1).card

private lemma vec10x6_not_a3 (y : Vec10x6) : ¬isA3RootVec (d8Vec (d8SplitEquiv.symm (Sum.inr (Sum.inr y)))) := by
  rcases y with ⟨⟨i, bi⟩, b⟩; intro hy; have hfst := d8Vec_fst (d8SplitEquiv.symm (Sum.inr (Sum.inr ((i, bi), b))))
  have h0 : d8Vec (d8SplitEquiv.symm (Sum.inr (Sum.inr ((i, bi), b)))) ⟨i.1, by omega⟩ = 0 := by fin_cases i <;> first | exact hy.1 | exact hy.2.1 | exact hy.2.2.1 | exact hy.2.2.2.1 | exact hy.2.2.2.2
  change (d8Vec (d8SplitEquiv.symm (Sum.inr (Sum.inr ((i, bi), b)))) ⟨i.1, by omega⟩ = if bi then 2 else -2) at hfst; rw [h0] at hfst; cases bi <;> norm_num at hfst
private lemma d5Param_not_a3 (y : D5Param) : ¬isA3RootVec (d8Vec (d8SplitEquiv.symm (Sum.inl y))) := by
  intro hy; have hdot := (d8Vec_isE8Vec (d8SplitEquiv.symm (Sum.inl y))).1.1; obtain ⟨h5, h6, h7⟩ := tail_567.1 y
  simp only [dotZ, Fin.sum_univ_eight, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2.1, hy.2.2.2.2, h5, h6, h7] at hdot; norm_num at hdot

/-! #### 4A. `E₆ × A₂` Root-System Decomposition & Index Sum Rule (`240 = 72 + 6 + 81 + 81`, `248 = 78 + 8 + 81 + 81`) -/

/-- Exact `240 = 72 (E₆) + 6 (A₂) + 81 + 81` root-system partition of `E₈`. -/
theorem e8_e6_su3_root_partition :
    (∀ v : E8SubIdx 8, isE6RootVec v.1 ∨ isA2RootVec v.1 ∨ isE6A2BiFundVec v.1 ∨ isE6A2BiAntifundVec v.1) ∧
    (∀ v : E8SubIdx 8, ¬(isE6RootVec v.1 ∧ isA2RootVec v.1) ∧ ¬(isE6RootVec v.1 ∧ isE6A2BiFundVec v.1) ∧ ¬(isE6RootVec v.1 ∧ isE6A2BiAntifundVec v.1) ∧
      ¬(isA2RootVec v.1 ∧ isE6A2BiFundVec v.1) ∧ ¬(isA2RootVec v.1 ∧ isE6A2BiAntifundVec v.1) ∧ ¬(isE6A2BiFundVec v.1 ∧ isE6A2BiAntifundVec v.1)) ∧
    Fintype.card {v : E8SubIdx 8 // isE6RootVec v.1} = 72 ∧ Fintype.card {v : E8SubIdx 8 // isA2RootVec v.1} = 6 ∧
    Fintype.card {v : E8SubIdx 8 // isE6A2BiFundVec v.1} = 81 ∧ Fintype.card {v : E8SubIdx 8 // isE6A2BiAntifundVec v.1} = 81 := by
  obtain ⟨hd5t, hvt, hst⟩ := tail_567
  have h10 : Fintype.card (Fin 5 × Bool) = 10 := by rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  have h16p : Fintype.card (PosChiralState 5) = 16 := card_chiralState (by decide) true; have h16n : Fintype.card (NegChiralState 5) = 16 := card_chiralState (by decide) false
  have hcard_e6 : Fintype.card {v : E8SubIdx 8 // isE6RootVec v.1} = 72 := by
    rw [card_e8_decomp isE6RootVec, card_sub_true fun y => by obtain ⟨h5, h6, h7⟩ := hd5t y; exact ⟨by rw [h5, h6], by rw [h6, h7]; rfl⟩, card_d5Param,
      show Fintype.card {y : D3Param // isE6RootVec (d8Vec (d8SplitEquiv.symm (Sum.inr (Sum.inl y))))} = 0 by decide,
      card_sub_false fun y hy => by obtain ⟨h5, h6, h7⟩ := hvt y; exact (by decide : ∀ p : Fin 3 × Bool, ¬(v3 p 0 = v3 p 1 ∧ v3 p 1 + v3 p 2 = 0)) y.2 ⟨h5 ▸ h6 ▸ hy.1, h6 ▸ h7 ▸ hy.2⟩]
    simp_rw [show ∀ a b, isE6RootVec (spinorVec (splitFock53.symm (a, b))) ↔ (s3 b 0 = s3 b 1 ∧ s3 b 1 + s3 b 2 = 0) from fun a b => by obtain ⟨h5, h6, h7⟩ := hst a b; simp only [isE6RootVec, h5, h6, h7]]
    rw [card_subtype_prod_snd (Q := fun b : PosChiralState 3 => s3 b.1 0 = s3 b.1 1 ∧ s3 b.1 1 + s3 b.1 2 = 0), card_subtype_prod_snd (Q := fun b : NegChiralState 3 => s3 b.1 0 = s3 b.1 1 ∧ s3 b.1 1 + s3 b.1 2 = 0), h16p, h16n,
      show Fintype.card {b : PosChiralState 3 // s3 b.1 0 = s3 b.1 1 ∧ s3 b.1 1 + s3 b.1 2 = 0} = 1 by decide, show Fintype.card {b : NegChiralState 3 // s3 b.1 0 = s3 b.1 1 ∧ s3 b.1 1 + s3 b.1 2 = 0} = 1 by decide]
  have hcard_a2 : Fintype.card {v : E8SubIdx 8 // isA2RootVec v.1} = 6 := by
    rw [card_e8_decomp isA2RootVec, card_sub_false fun y hy => d5Param_not_a3 y hy.1, show Fintype.card {y : D3Param // isA2RootVec (d8Vec (d8SplitEquiv.symm (Sum.inr (Sum.inl y))))} = 6 by decide,
      card_sub_false fun y hy => vec10x6_not_a3 y hy.1, card_sub_false fun q hq => spinorVec_ne_zero _ 0 hq.1.1, card_sub_false fun q hq => spinorVec_ne_zero _ 0 hq.1.1]
  have hcard_grade : ∀ r : ℤ, (r = 2 ∨ r = 4) → Fintype.card {v : E8SubIdx 8 // g8 v.1 = r} = 81 := fun r hr => by
    rw [card_e8_decomp (fun v => g8 v = r), card_sub_false fun y hy => by obtain ⟨h5, h6, h7⟩ := hd5t y; simp only [g8, h5, h6, h7] at hy; rcases hr with rfl | rfl <;> omega,
      show Fintype.card {y : D3Param // g8 (d8Vec (d8SplitEquiv.symm (Sum.inr (Sum.inl y)))) = r} = 3 by rcases hr with rfl | rfl <;> decide]
    simp_rw [show ∀ y : Vec10x6, g8 (d8Vec (d8SplitEquiv.symm (Sum.inr (Sum.inr y)))) = r ↔ g3 (v3 y.2) = r from fun y => by obtain ⟨h5, h6, h7⟩ := hvt y; simp only [g8, g3, h5, h6, h7],
      show ∀ a b, g8 (spinorVec (splitFock53.symm (a, b))) = r ↔ g3 (s3 b) = r from fun a b => by obtain ⟨h5, h6, h7⟩ := hst a b; simp only [g8, g3, h5, h6, h7]]
    rw [card_subtype_prod_snd (Q := fun p : Fin 3 × Bool => g3 (v3 p) = r), card_subtype_prod_snd (Q := fun b : PosChiralState 3 => g3 (s3 b.1) = r), card_subtype_prod_snd (Q := fun b : NegChiralState 3 => g3 (s3 b.1) = r), h10, h16p, h16n]
    rcases hr with rfl | rfl
    · rw [show Fintype.card {p : Fin 3 × Bool // g3 (v3 p) = 2} = 3 by decide, show Fintype.card {b : PosChiralState 3 // g3 (s3 b.1) = 2} = 3 by decide, show Fintype.card {b : NegChiralState 3 // g3 (s3 b.1) = 2} = 0 by decide]
    · rw [show Fintype.card {p : Fin 3 × Bool // g3 (v3 p) = 4} = 3 by decide, show Fintype.card {b : PosChiralState 3 // g3 (s3 b.1) = 4} = 0 by decide, show Fintype.card {b : NegChiralState 3 // g3 (s3 b.1) = 4} = 3 by decide]
  have hexh : ∀ v : E8SubIdx 8, isE6RootVec v.1 ∨ isA2RootVec v.1 ∨ isE6A2BiFundVec v.1 ∨ isE6A2BiAntifundVec v.1 := fun v => by
    rw [← e8IdxEquiv.symm_apply_apply v]; cases e8IdxEquiv v with
    | inl x =>
      change isE6RootVec (d8Vec x) ∨ isA2RootVec (d8Vec x) ∨ isE6A2BiFundVec (d8Vec x) ∨ isE6A2BiAntifundVec (d8Vec x)
      rw [← d8SplitEquiv.symm_apply_apply x]; rcases d8SplitEquiv x with y | (y | y)
      · obtain ⟨h5, h6, h7⟩ := hd5t y; exact Or.inl ⟨by rw [h5, h6], by rw [h6, h7]; rfl⟩
      · exact (by decide : ∀ y : D3Param, isE6RootVec (d8Vec (d8SplitEquiv.symm (Sum.inr (Sum.inl y)))) ∨ isA2RootVec (d8Vec (d8SplitEquiv.symm (Sum.inr (Sum.inl y)))) ∨ isE6A2BiFundVec (d8Vec (d8SplitEquiv.symm (Sum.inr (Sum.inl y)))) ∨ isE6A2BiAntifundVec (d8Vec (d8SplitEquiv.symm (Sum.inr (Sum.inl y))))) y
      · obtain ⟨h5, h6, h7⟩ := hvt y; rcases (by decide : ∀ p : Fin 3 × Bool, g3 (v3 p) = 2 ∨ g3 (v3 p) = 4) y.2 with h2 | h4
        · exact Or.inr (Or.inr (Or.inl (by dsimp only [isE6A2BiFundVec]; rw [h5, h6, h7]; exact h2)))
        · exact Or.inr (Or.inr (Or.inr (by dsimp only [isE6A2BiAntifundVec]; rw [h5, h6, h7]; exact h4)))
    | inr s =>
      change isE6RootVec (spinorVec s.1) ∨ isA2RootVec (spinorVec s.1) ∨ isE6A2BiFundVec (spinorVec s.1) ∨ isE6A2BiAntifundVec (spinorVec s.1)
      rcases (by decide : ∀ a b c : Bool, ((if a then (1 : ℤ) else -1) = (if b then 1 else -1) ∧ (if b then (1 : ℤ) else -1) + (if c then 1 else -1) = 0) ∨
        ((if a then (1 : ℤ) else -1) - 2 * (if b then 1 else -1) - (if c then 1 else -1)) % 6 = 2 ∨ ((if a then (1 : ℤ) else -1) - 2 * (if b then 1 else -1) - (if c then 1 else -1)) % 6 = 4) (s.1 5) (s.1 6) (s.1 7) with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
  refine ⟨hexh, fun v => ⟨fun ⟨h1, h2⟩ => ?_, fun ⟨h1, h2⟩ => by omega, fun ⟨h1, h2⟩ => by omega,
    fun ⟨h1, h2⟩ => by have := v.2.1.2.1 6; rw [h1.1.1] at this; omega, fun ⟨h1, h2⟩ => by have := v.2.1.2.1 6; rw [h1.1.1] at this; omega, fun ⟨h1, h2⟩ => by omega⟩,
    hcard_e6, hcard_a2, hcard_grade 2 (Or.inl rfl), hcard_grade 4 (Or.inr rfl)⟩
  have hdot := v.2.1.1; simp only [dotZ, Fin.sum_univ_eight, h2.1.1, h2.1.2.1, h2.1.2.2.1, h2.1.2.2.2.1, h2.1.2.2.2.2, show v.1 5 = 0 by omega, show v.1 6 = 0 by omega, show v.1 7 = 0 by omega] at hdot; norm_num at hdot

/-- **Exact `E₆ × SU(3)` Dimension, Dynkin (`30 = h^∨(E₈)`) & Anomaly Index Sum Rules on Separate Real Modules:** -/
theorem e6_su3_in_e8_real_module_bridge (X Y Z : e6Subalg) (A B C : SL 3) :
    (Module.finrank ℂ e6Subalg + Module.finrank ℂ (SL 3) + Module.finrank ℂ V27 * Module.finrank ℂ (Fin 3 → ℂ) + Module.finrank ℂ V27 * Module.finrank ℂ (Fin 3 → ℂ) = Module.finrank ℂ e8LieAlgebra) ∧
    (LinearMap.trace ℂ e6Subalg (e6AdjRep X * e6AdjRep Y) + 3 * LinearMap.trace ℂ V27 (e6FundRep X * e6FundRep Y) + 3 * LinearMap.trace ℂ V27 (e6FundRep X * e6FundRep Y) = 10 * LinearMap.trace ℂ V27 (e6FundRep X * e6FundRep Y) ∧
     (SimpleLieType.E6.dualCoxeter : ℚ) + 3 * 3 + 3 * 3 = SimpleLieType.E8.dualCoxeter) ∧
    (LinearMap.trace ℂ (SL 3) (LieAlgebra.ad ℂ (SL 3) A * LieAlgebra.ad ℂ (SL 3) B) + 27 * LinearMap.trace ℂ (Fin 3 → ℂ) (slFundRep 3 A * slFundRep 3 B) + 27 * LinearMap.trace ℂ (Fin 3 → ℂ) (slAntifundRep 3 A * slAntifundRep 3 B) = (2 * (SimpleLieType.E8.dualCoxeter : ℂ)) * Matrix.trace (A.val * B.val) ∧
     (SimpleLieType.su3.dualCoxeter : ℚ) + 27 * (1 / 2) + 27 * (1 / 2) = SimpleLieType.E8.dualCoxeter) ∧
    (repSymCubicTraceK ℂ e6AdjRep X Y Z = 0 ∧ repSymCubicTraceK ℂ e6FundRep X Y Z = 0 ∧
     repSymCubicTraceK ℂ (LieAlgebra.ad ℂ (SL 3)) A B C + 27 * repSymCubicTraceK ℂ (slFundRep 3) A B C + 27 * repSymCubicTraceK ℂ (slAntifundRep 3) A B C = 0) :=
  ⟨by rw [finrank_e6Subalg, (slAdjointRep_finrank (by decide : 2 ≤ 3)).1, finrank_V27, Module.finrank_fin_fun, e8LieAlgebra_finrank]; norm_num,
   ⟨by rw [e6AdjRep_quadTrace X Y]; ring, by simp [SimpleLieType.dualCoxeter]; norm_num⟩,
   ⟨by rw [(slAdjointRep_quadTrace (by decide : 2 ≤ 3) A B).1, slFundRep_quadTrace_eq, slAntifundRep_quadTrace_eq]; simp only [SimpleLieType.dualCoxeter]; push_cast; ring, by simp [SimpleLieType.su3, SimpleLieType.dualCoxeter]; norm_num⟩,
   ⟨e6_adj_symCubicTrace_eq_zero X Y Z, e6_fund_symCubicTrace_eq_zero X Y Z, by rw [(slAdjointRep_cubicTrace (by decide : 2 ≤ 3) A B C).1, slAntifundRep_cubicTrace_eq]; ring⟩⟩

/-! #### 4B. `D₅ × A₃` Root-System Decomposition & Index Sum Rule (`240 = 40 + 12 + 60 + 64 + 64`, `248 = 45 + 15 + 60 + 64 + 64`) -/

/-- Exact `240 = 40 (D₅) + 12 (A₃) + 60 + 64 + 64` root-system partition of `E₈`. -/
theorem e8_so10_su4_root_partition :
    (∀ v : E8SubIdx 8, isD5RootVec v.1 ∨ isA3RootVec v.1 ∨ isD5A3VecVec v.1 ∨ isD5A3SpinPosVec v.1 ∨ isD5A3SpinNegVec v.1) ∧
    (∀ v : E8SubIdx 8, ¬(isD5RootVec v.1 ∧ isA3RootVec v.1) ∧ ¬(isD5A3SpinPosVec v.1 ∧ isD5A3SpinNegVec v.1)) ∧
    Fintype.card {v : E8SubIdx 8 // isD5RootVec v.1} = 40 ∧ Fintype.card {v : E8SubIdx 8 // isA3RootVec v.1} = 12 ∧
    Fintype.card {v : E8SubIdx 8 // isD5A3VecVec v.1} = 60 ∧ Fintype.card {v : E8SubIdx 8 // isD5A3SpinPosVec v.1} = 64 ∧
    Fintype.card {v : E8SubIdx 8 // isD5A3SpinNegVec v.1} = 64 := by
  have hd5 : ∀ y : D5Param, isD5RootVec (d8Vec (d8SplitEquiv.symm (Sum.inl y))) := tail_567.1
  have ha3 : ∀ y : D3Param, isA3RootVec (d8Vec (d8SplitEquiv.symm (Sum.inr (Sum.inl y)))) := by decide
  have hnd5_v : ∀ y : Vec10x6, ¬isD5RootVec (d8Vec (d8SplitEquiv.symm (Sum.inr (Sum.inr y)))) := fun ⟨a, ⟨k, b⟩⟩ hy => by
    have h := (d8Split_tail k).2 (a, (k, b)); have h0 : d8Vec (d8SplitEquiv.symm (Sum.inr (Sum.inr (a, (k, b))))) ⟨k.1 + 5, by omega⟩ = 0 := by fin_cases k <;> [exact hy.1; exact hy.2.1; exact hy.2.2]
    rw [h0] at h; unfold v3 at h; simp only [↓reduceIte] at h; cases b <;> norm_num at h
  have hnd5_a3 : ∀ y : D3Param, ¬isD5RootVec (d8Vec (d8SplitEquiv.symm (Sum.inr (Sum.inl y)))) := by decide
  have hsp_card : ∀ (a : FockState 5) (b : FockState 3), (Finset.univ.filter fun j : Fin 3 => spinorVec (splitFock53.symm (a, b)) ⟨j.1 + 5, by omega⟩ = 1).card = hammingWeight b := fun a b => by
    unfold hammingWeight; congr 1; ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, spinor_tail a b j, s3]; cases b j <;> simp
  have hsp_ne0 : ∀ (a : FockState 5) (b : FockState 3), spinorVec (splitFock53.symm (a, b)) 0 % 2 ≠ 0 := fun a b => by unfold spinorVec; split_ifs <;> decide
  have h16p : Fintype.card (PosChiralState 5) = 16 := card_chiralState (by decide) true; have h16n : Fintype.card (NegChiralState 5) = 16 := card_chiralState (by decide) false
  have h4p : Fintype.card (PosChiralState 3) = 4 := card_chiralState (by decide) true; have h4n : Fintype.card (NegChiralState 3) = 4 := card_chiralState (by decide) false
  refine ⟨fun v => ?_, fun v => ⟨fun ⟨h5, h3⟩ => by have hdot := v.2.1.1; simp only [dotZ, Fin.sum_univ_eight, h3.1, h3.2.1, h3.2.2.1, h3.2.2.2.1, h3.2.2.2.2, h5.1, h5.2.1, h5.2.2] at hdot; norm_num at hdot,
      fun ⟨hp, hn⟩ => Nat.not_even_iff_odd.mpr hn.2 hp.2⟩,
    by rw [card_e8_decomp isD5RootVec, card_sub_true hd5, card_sub_false hnd5_a3, card_sub_false hnd5_v, card_sub_false fun q h => spinorVec_ne_zero _ 5 h.1, card_sub_false fun q h => spinorVec_ne_zero _ 5 h.1, card_d5Param],
    by rw [card_e8_decomp isA3RootVec, card_sub_false d5Param_not_a3, card_sub_true ha3, card_sub_false vec10x6_not_a3, card_sub_false fun q h => spinorVec_ne_zero _ 0 h.1, card_sub_false fun q h => spinorVec_ne_zero _ 0 h.1, card_d3Param],
    by rw [card_e8_decomp isD5A3VecVec, card_sub_false fun y h => h.2.1 (hd5 y), card_sub_false fun y h => h.2.2 (ha3 y), card_sub_true fun y => ⟨(d8Vec_isE8Vec _).2, hnd5_v y, vec10x6_not_a3 y⟩, card_sub_false fun q h => hsp_ne0 _ _ h.1, card_sub_false fun q h => hsp_ne0 _ _ h.1, card_vec10x6],
    by rw [card_e8_decomp isD5A3SpinPosVec, card_sub_false fun y h => h.1 (d8Vec_isE8Vec _).2, card_sub_false fun y h => h.1 (d8Vec_isE8Vec _).2, card_sub_false fun y h => h.1 (d8Vec_isE8Vec _).2, card_sub_true fun q => ⟨hsp_ne0 _ _, by rw [hsp_card]; exact posChiral_even q.2⟩, card_sub_false fun q h => Nat.not_even_iff_odd.mpr (negChiral_odd q.2) (hsp_card _ _ ▸ h.2), Fintype.card_prod, h16p, h4p],
    by rw [card_e8_decomp isD5A3SpinNegVec, card_sub_false fun y h => h.1 (d8Vec_isE8Vec _).2, card_sub_false fun y h => h.1 (d8Vec_isE8Vec _).2, card_sub_false fun y h => h.1 (d8Vec_isE8Vec _).2, card_sub_false fun q h => Nat.not_odd_iff_even.mpr (posChiral_even q.2) (hsp_card _ _ ▸ h.2), card_sub_true fun q => ⟨hsp_ne0 _ _, by rw [hsp_card]; exact negChiral_odd q.2⟩, Fintype.card_prod, h16n, h4n]⟩
  by_cases h0 : v.1 0 % 2 = 0
  · by_cases h5 : isD5RootVec v.1; · exact Or.inl h5
    by_cases h3 : isA3RootVec v.1; · exact Or.inr (Or.inl h3)
    exact Or.inr (Or.inr (Or.inl ⟨h0, h5, h3⟩))
  · rcases Nat.even_or_odd (Finset.univ.filter fun j : Fin 3 => v.1 ⟨j.1 + 5, by omega⟩ = 1).card with he | ho; exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h0, he⟩))); exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h0, ho⟩)))

def toSO10Lie (X : soLie 10 ℂ) : so10Lie := ⟨X.val, soLie_transpose_eq X⟩

/-- **Exact `SO(10) × SU(4)` Dimension, Dynkin (`30 = h^∨(E₈)`) & Anomaly Index Sum Rules on Separate Real Modules:** -/
theorem so10_su4_in_e8_real_module_bridge (X Y Z : soLie 10 ℂ) (A B C : SL 4) :
    (Module.finrank ℂ (soLie 10 ℂ) + Module.finrank ℂ (SL 4) + Module.finrank ℂ (Fin 10 → ℂ) * Module.finrank ℂ (Antisym2Space 4) + Module.finrank ℂ (EvenState → ℂ) * Module.finrank ℂ (Fin 4 → ℂ) + Module.finrank ℂ (OddState → ℂ) * Module.finrank ℂ (Fin 4 → ℂ) = Module.finrank ℂ e8LieAlgebra) ∧
    (LinearMap.trace ℂ (soLie 10 ℂ) (soAdjRep 10 X * soAdjRep 10 Y) + 6 * LinearMap.trace ℂ (Fin 10 → ℂ) (soVecRep 10 X * soVecRep 10 Y) + 4 * LinearMap.trace ℂ (EvenState → ℂ) (so10Spin16Rep (toSO10Lie X) * so10Spin16Rep (toSO10Lie Y)) + 4 * LinearMap.trace ℂ (OddState → ℂ) (so10Spin16BarRep (toSO10Lie X) * so10Spin16BarRep (toSO10Lie Y)) = (SimpleLieType.E8.dualCoxeter : ℂ) * LinearMap.trace ℂ (Fin 10 → ℂ) (soVecRep 10 X * soVecRep 10 Y)) ∧
    (LinearMap.trace ℂ (SL 4) (LieAlgebra.ad ℂ (SL 4) A * LieAlgebra.ad ℂ (SL 4) B) + 10 * LinearMap.trace ℂ (Antisym2Space 4) (slAntisym2Rep 4 A * slAntisym2Rep 4 B) + 16 * LinearMap.trace ℂ (Fin 4 → ℂ) (slFundRep 4 A * slFundRep 4 B) + 16 * LinearMap.trace ℂ (Fin 4 → ℂ) (slAntifundRep 4 A * slAntifundRep 4 B) = (2 * (SimpleLieType.E8.dualCoxeter : ℂ)) * Matrix.trace (A.val * B.val)) ∧
    (repSymCubicTraceK ℂ (soAdjRep 10) X Y Z = 0 ∧ repSymCubicTraceK ℂ (soVecRep 10) X Y Z = 0 ∧ repSymCubicTraceK ℂ so10Spin16Rep (toSO10Lie X) (toSO10Lie Y) (toSO10Lie Z) = 0 ∧ repSymCubicTraceK ℂ so10Spin16BarRep (toSO10Lie X) (toSO10Lie Y) (toSO10Lie Z) = 0 ∧
     repSymCubicTraceK ℂ (LieAlgebra.ad ℂ (SL 4)) A B C + 10 * repSymCubicTraceK ℂ (slAntisym2Rep 4) A B C + 16 * repSymCubicTraceK ℂ (slFundRep 4) A B C + 16 * repSymCubicTraceK ℂ (slAntifundRep 4) A B C = 0) := by
  have ha4 : Module.finrank ℂ (Antisym2Space 4) = 6 := by have hq := (sym2_antisym2_finrank 4).2; norm_num at hq; exact_mod_cast hq
  exact ⟨by rw [finrank_soLie, (slAdjointRep_finrank (by decide : 2 ≤ 4)).1, finrank_soVecRep, ha4, finrank_so10Spin16, finrank_so10Spin16Bar, Module.finrank_fin_fun, e8LieAlgebra_finrank]; norm_num,
    by rw [so_adj_trace_eq_mul_soVecRep_trace, soVecRep_quadTrace_eq, so10Spin16_quadTrace, so10Spin16Bar_quadTrace]; simp only [toSO10Lie, SimpleLieType.dualCoxeter]; push_cast; ring,
    by rw [(slAdjointRep_quadTrace (by decide : 2 ≤ 4) A B).1, (sym2_antisym2_quadTrace A B).2, slFundRep_quadTrace_eq, slAntifundRep_quadTrace_eq]; simp only [SimpleLieType.dualCoxeter]; push_cast; ring,
    ⟨so_adj_symCubicTrace_eq_zero X Y Z, so_vec_symCubicTrace_eq_zero X Y Z, so10Spin16_cubicTrace_eq_zero _ _ _, so10Spin16Bar_cubicTrace_eq_zero _ _ _,
     by rw [(slAdjointRep_cubicTrace (by decide : 2 ≤ 4) A B C).1, (sym2_antisym2_cubicTrace A B C).2, slAntifundRep_cubicTrace_eq]; push_cast; ring⟩⟩

/-! ### 5. Master Summary Theorem: `e8_adjoint_rep_bridge_master` -/

/-- **Master Exceptional `E₈` Adjoint Representation & Maximal-Branching Bridge:** -/
theorem e8_adjoint_rep_bridge_master
    (X16 Y16 Z16 : soLie 16 ℂ) (c8 : Fin 8 → ℚ) (U9 V9 W9 : SL 9) (Xe Ye Ze : e6Subalg) (A3 B3 C3 : SL 3) (X10 Y10 Z10 : soLie 10 ℂ) (A4 B4 C4 : SL 4) :
    (Module.finrank ℂ e8LieAlgebra = 248 ∧ Module.finrank ℂ e8Cartan = 8 ∧ Fintype.card (E8SubIdx 8) = 240 ∧ (∀ x y z : e8LieAlgebra, repSymCubicTraceK ℂ (LieAlgebra.ad ℂ e8LieAlgebra) x y z = 0)) ∧
    (Fintype.card {v : E8SubIdx 8 // v.1 0 % 2 = 0} = 112 ∧ Fintype.card {v : E8SubIdx 8 // v.1 0 % 2 ≠ 0} = Module.finrank ℚ (HalfSpinPos 8) ∧
     (∀ u : {v : E8SubIdx 8 // v.1 0 % 2 ≠ 0}, halfVec ℚ u.1.1 = spinorWeight 8 (e8SpinorRootEquivPosChiral u).1) ∧
     ∑ v : E8SubIdx 8, (∑ i : Fin 8, c8 i * halfVec ℚ v.1 i) ^ 2 = (SimpleLieType.E8.dualCoxeter : ℚ) * vecQuadTrace 8 c8 ∧
     Module.finrank ℂ (soLie 16 ℂ) + Module.finrank ℚ (HalfSpinPos 8) = Module.finrank ℂ e8LieAlgebra ∧
     LinearMap.trace ℂ (soLie 16 ℂ) (soAdjRep 16 X16 * soAdjRep 16 Y16) = 14 * LinearMap.trace ℂ (Fin 16 → ℂ) (soVecRep 16 X16 * soVecRep 16 Y16) ∧ spinorQuadTracePos 8 c8 = 16 * vecQuadTrace 8 c8) ∧
    (Module.finrank ℂ (SL 9) + Module.finrank ℂ (ExtSpace 9 3) + Module.finrank ℂ (ExtSpace 9 6) = Module.finrank ℂ e8LieAlgebra ∧
     LinearMap.trace ℂ (SL 9) (LieAlgebra.ad ℂ (SL 9) U9 * LieAlgebra.ad ℂ (SL 9) V9) + LinearMap.trace ℂ (ExtSpace 9 3) (slExtRep 9 3 U9 * slExtRep 9 3 V9) + LinearMap.trace ℂ (ExtSpace 9 6) (slExtRep 9 6 U9 * slExtRep 9 6 V9) = (2 * (SimpleLieType.E8.dualCoxeter : ℂ)) * Matrix.trace (U9.val * V9.val) ∧
     repSymCubicTraceK ℂ (LieAlgebra.ad ℂ (SL 9)) U9 V9 W9 + repSymCubicTraceK ℂ (slExtRep 9 3) U9 V9 W9 + repSymCubicTraceK ℂ (slExtRep 9 6) U9 V9 W9 = 0) ∧
    (Fintype.card {v : E8SubIdx 8 // isE6RootVec v.1} = 72 ∧ Fintype.card {v : E8SubIdx 8 // isA2RootVec v.1} = 6 ∧ Fintype.card {v : E8SubIdx 8 // isE6A2BiFundVec v.1} = 81 ∧ Fintype.card {v : E8SubIdx 8 // isE6A2BiAntifundVec v.1} = 81 ∧
     Module.finrank ℂ e6Subalg + Module.finrank ℂ (SL 3) + Module.finrank ℂ V27 * Module.finrank ℂ (Fin 3 → ℂ) + Module.finrank ℂ V27 * Module.finrank ℂ (Fin 3 → ℂ) = Module.finrank ℂ e8LieAlgebra ∧
     LinearMap.trace ℂ (SL 3) (LieAlgebra.ad ℂ (SL 3) A3 * LieAlgebra.ad ℂ (SL 3) B3) + 27 * LinearMap.trace ℂ (Fin 3 → ℂ) (slFundRep 3 A3 * slFundRep 3 B3) + 27 * LinearMap.trace ℂ (Fin 3 → ℂ) (slAntifundRep 3 A3 * slAntifundRep 3 B3) = (2 * (SimpleLieType.E8.dualCoxeter : ℂ)) * Matrix.trace (A3.val * B3.val)) ∧
    (Fintype.card {v : E8SubIdx 8 // isD5RootVec v.1} = 40 ∧ Fintype.card {v : E8SubIdx 8 // isA3RootVec v.1} = 12 ∧ Fintype.card {v : E8SubIdx 8 // isD5A3VecVec v.1} = 60 ∧ Fintype.card {v : E8SubIdx 8 // isD5A3SpinPosVec v.1} = 64 ∧ Fintype.card {v : E8SubIdx 8 // isD5A3SpinNegVec v.1} = 64 ∧
     LinearMap.trace ℂ (soLie 10 ℂ) (soAdjRep 10 X10 * soAdjRep 10 Y10) + 6 * LinearMap.trace ℂ (Fin 10 → ℂ) (soVecRep 10 X10 * soVecRep 10 Y10) + 4 * LinearMap.trace ℂ (EvenState → ℂ) (so10Spin16Rep (toSO10Lie X10) * so10Spin16Rep (toSO10Lie Y10)) + 4 * LinearMap.trace ℂ (OddState → ℂ) (so10Spin16BarRep (toSO10Lie X10) * so10Spin16BarRep (toSO10Lie Y10)) = (SimpleLieType.E8.dualCoxeter : ℂ) * LinearMap.trace ℂ (Fin 10 → ℂ) (soVecRep 10 X10 * soVecRep 10 Y10) ∧
     LinearMap.trace ℂ (SL 4) (LieAlgebra.ad ℂ (SL 4) A4 * LieAlgebra.ad ℂ (SL 4) B4) + 10 * LinearMap.trace ℂ (Antisym2Space 4) (slAntisym2Rep 4 A4 * slAntisym2Rep 4 B4) + 16 * LinearMap.trace ℂ (Fin 4 → ℂ) (slFundRep 4 A4 * slFundRep 4 B4) + 16 * LinearMap.trace ℂ (Fin 4 → ℂ) (slAntifundRep 4 A4 * slAntifundRep 4 B4) = (2 * (SimpleLieType.E8.dualCoxeter : ℂ)) * Matrix.trace (A4.val * B4.val)) :=
  let h16 := so16_in_e8_real_module_bridge X16 Y16 Z16 c8; let h9 := su9_in_e8_real_module_bridge U9 V9 W9
  let he6r := e8_e6_su3_root_partition; let he6m := e6_su3_in_e8_real_module_bridge Xe Ye Ze A3 B3 C3
  let hd5r := e8_so10_su4_root_partition; let hd5m := so10_su4_in_e8_real_module_bridge X10 Y10 Z10 A4 B4 C4
  ⟨⟨e8LieAlgebra_finrank, e8Cartan_finrank, e8Roots_card, (e8_all_fin_dim_reps_anomaly_free (LieAlgebra.ad ℂ e8LieAlgebra)).1⟩,
   ⟨d8Roots_card, e8SpinorRoots_card_eq_finrank, e8SpinorRoot_halfVec_eq_spinorWeight, e8Roots_quadSum_eq_dualCoxeter c8, h16.2.2.1.trans e8LieAlgebra_finrank_eq_dim.symm, h16.2.2.2.1, h16.2.2.2.2.1⟩,
   ⟨h9.1.2.2.2, h9.2.1, h9.2.2.2.2.2⟩, ⟨he6r.2.2.1, he6r.2.2.2.1, he6r.2.2.2.2.1, he6r.2.2.2.2.2, he6m.1, he6m.2.2.1.1⟩,
   ⟨hd5r.2.2.1, hd5r.2.2.2.1, hd5r.2.2.2.2.1, hd5r.2.2.2.2.2.1, hd5r.2.2.2.2.2.2, hd5m.2.1, hd5m.2.2.1⟩⟩

end
end EverythingIsALie.Lie.E8AdjointRepBridge
