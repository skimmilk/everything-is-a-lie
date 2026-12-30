/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Logic.Relation

/-!
# Rooted Lattice-Animal Counting & Support-Fiber Product Identities

Provides two finite-combinatorics / summability tools shared by both the small-`β` confinement
area law (`Box4DVillainAreaLaw.lean`) and the large-`β` monopole polymer gas
(`MonopolePolymerGas.lean`) on the 4D free-boundary box `Λ_N = [0, N - 1]^4`:

1. `card_frontierSets_le`: on any finite graph `(V, adj)` of max degree `≤ D`, the number of
   `n`-element subsets `C ⊆ V` whose every vertex is reachable in `C` from a root set `R₀`
   satisfies `(frontierSets adj R₀ n).card ≤ 2 ^ R₀.card * (2 ^ D) ^ n`.
2. `summable_exp_neg_sq_mul`, `tsum_exp_neg_sq_ne_zero_le`, and `tsum_finset_pi_prod`:
   1D Gaussian integer tail bounds and exact factorization of `∑' (f : s → α), ∏ p : s, g (f p)`
   for nonnegative summable weights `g : α → ℝ`.
-/

namespace SymmetryPhysics.LatticeGauge.U1Coulomb

open scoped Real BigOperators

noncomputable section

/-! ### 1. Universal Finite-Graph Rooted Lattice-Animal Bound -/

section LatticeAnimal

/-- Reachability inside a vertex subset `C` from a root set `R₀` along relation `adj`. -/
def reachInGraph {V : Type*} (adj : V → V → Prop) (R₀ C : Finset V) (x : V) : Prop :=
  ∃ r ∈ R₀, r ∈ C ∧ Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ adj a b) r x

/-- Finset of all `n`-element subsets `C ⊆ V` whose every element is reachable in `C` from `R₀`. -/
def frontierSets {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) (R₀ : Finset V) (n : ℕ) : Finset (Finset V) :=
  by classical exact (Finset.univ : Finset (Finset V)).filter fun C =>
    C.card = n ∧ ∀ x ∈ C, reachInGraph adj R₀ C x

/-- **Universal Rooted Lattice-Animal Bound:** on any finite graph `(V, adj)` with every vertex
having at most `D` neighbors (`∀ v, (univ.filter (adj v)).card ≤ D`),
`(frontierSets adj R₀ n).card ≤ 2 ^ R₀.card * (2 ^ D) ^ n`. -/
theorem card_frontierSets_le {V : Type*} [Fintype V] [DecidableEq V]
    (adj : V → V → Prop) [DecidableRel adj] {D : ℕ}
    (hDeg : ∀ v : V, ((Finset.univ : Finset V).filter (adj v)).card ≤ D) :
    ∀ (n : ℕ) (R₀ : Finset V), (frontierSets adj R₀ n).card ≤ 2 ^ R₀.card * (2 ^ D) ^ n := by
  classical
  intro n; induction n using Nat.strong_induction_on with
  | h n ih =>
    intro R₀
    by_cases hn0 : n = 0
    · subst hn0
      have hSub : frontierSets adj R₀ 0 ⊆ {∅} := fun C hC => by
        simp only [frontierSets, Finset.mem_filter, Finset.mem_univ, true_and] at hC
        exact Finset.mem_singleton.mpr (Finset.card_eq_zero.mp hC.1)
      calc (frontierSets adj R₀ 0).card ≤ ({∅} : Finset (Finset V)).card := Finset.card_le_card hSub
        _ = 1 := Finset.card_singleton _
        _ ≤ 2 ^ R₀.card * (2 ^ D) ^ 0 := by rw [pow_zero, mul_one]; exact Nat.one_le_pow _ _ (by omega)
    · let nbhd : V → Finset V := fun v => (Finset.univ : Finset V).filter (adj v)
      let Pne := R₀.powerset.filter Finset.Nonempty
      let stepImg : Finset V → Finset (Finset V) := fun S₀ =>
        (frontierSets adj (S₀.biUnion nbhd) (n - S₀.card)).image (fun C' => S₀ ∪ C')
      have hCover : frontierSets adj R₀ n ⊆ Pne.biUnion stepImg := fun C hC => by
        simp only [frontierSets, Finset.mem_filter, Finset.mem_univ, true_and] at hC
        rcases hC with ⟨hCard, hReach⟩
        have hCne : C.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨x₀, hx₀⟩ := hCne
        obtain ⟨r₀, hr₀R, hr₀C, _⟩ := hReach x₀ hx₀
        let S₀ := C ∩ R₀
        have hS₀Sub : S₀ ⊆ R₀ := Finset.inter_subset_right
        have hS₀Ne : S₀.Nonempty := ⟨r₀, Finset.mem_inter.mpr ⟨hr₀C, hr₀R⟩⟩
        refine Finset.mem_biUnion.mpr ⟨S₀, Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hS₀Sub, hS₀Ne⟩, ?_⟩
        refine Finset.mem_image.mpr ⟨C \ S₀, ?_, Finset.union_sdiff_of_subset Finset.inter_subset_left⟩
        simp only [frontierSets, Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨by rw [Finset.card_sdiff, Finset.inter_eq_left.mpr Finset.inter_subset_left, hCard], fun x hx => ?_⟩
        have hxC : x ∈ C := (Finset.mem_sdiff.mp hx).1
        have hxNotS : x ∉ S₀ := (Finset.mem_sdiff.mp hx).2
        obtain ⟨r, hrR, hrC, hrPath⟩ := hReach x hxC
        have hrS : r ∈ S₀ := Finset.mem_inter.mpr ⟨hrC, hrR⟩
        have hExit : ∀ y, Relation.ReflTransGen (fun a b => a ∈ C ∧ b ∈ C ∧ adj a b) r y → y ∉ S₀ →
            reachInGraph adj (S₀.biUnion nbhd) (C \ S₀) y := fun y hPath => by
          induction hPath with
          | refl => intro hNot; exact absurd hrS hNot
          | @tail a b _ hab ihP =>
            intro hbNot
            by_cases haS : a ∈ S₀
            · refine ⟨b, Finset.mem_biUnion.mpr ⟨a, haS, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hab.2.2⟩⟩,
                Finset.mem_sdiff.mpr ⟨hab.2.1, hbNot⟩, .refl⟩
            · obtain ⟨r₁, hr₁N, hr₁C', hr₁a⟩ := ihP haS
              exact ⟨r₁, hr₁N, hr₁C', hr₁a.tail ⟨Finset.mem_sdiff.mpr ⟨hab.1, haS⟩,
                Finset.mem_sdiff.mpr ⟨hab.2.1, hbNot⟩, hab.2.2⟩⟩
        exact hExit x hrPath hxNotS
      have hEach : ∀ S₀ ∈ Pne, (stepImg S₀).card ≤ (2 ^ D) ^ n := fun S₀ hS₀ => by
        have hS₀Ne : S₀.Nonempty := (Finset.mem_filter.mp hS₀).2
        have hS₀Pos : 1 ≤ S₀.card := Finset.card_pos.mpr hS₀Ne
        by_cases hLe : S₀.card ≤ n
        · have hLt : n - S₀.card < n := by omega
          have hIH := ih (n - S₀.card) hLt (S₀.biUnion nbhd)
          have hNbhd : (S₀.biUnion nbhd).card ≤ S₀.card * D := by
            calc (S₀.biUnion nbhd).card ≤ ∑ v ∈ S₀, (nbhd v).card := Finset.card_biUnion_le
              _ ≤ ∑ _v ∈ S₀, D := Finset.sum_le_sum fun v _ => hDeg v
              _ = S₀.card * D := by simp
          calc (stepImg S₀).card ≤ (frontierSets adj (S₀.biUnion nbhd) (n - S₀.card)).card := Finset.card_image_le
            _ ≤ 2 ^ (S₀.biUnion nbhd).card * (2 ^ D) ^ (n - S₀.card) := hIH
            _ ≤ 2 ^ (S₀.card * D) * (2 ^ D) ^ (n - S₀.card) :=
                Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) hNbhd)
            _ = (2 ^ D) ^ S₀.card * (2 ^ D) ^ (n - S₀.card) := by rw [mul_comm S₀.card D, pow_mul]
            _ = (2 ^ D) ^ (S₀.card + (n - S₀.card)) := (pow_add _ _ _).symm
            _ = (2 ^ D) ^ n := by rw [Nat.add_sub_of_le hLe]
        · have hZero : n - S₀.card = 0 := by omega
          have hSub0 : frontierSets adj (S₀.biUnion nbhd) (n - S₀.card) ⊆ {∅} := fun C' hC' => by
            simp only [frontierSets, Finset.mem_filter, Finset.mem_univ, true_and, hZero] at hC'
            exact Finset.mem_singleton.mpr (Finset.card_eq_zero.mp hC'.1)
          calc (stepImg S₀).card ≤ (frontierSets adj (S₀.biUnion nbhd) (n - S₀.card)).card := Finset.card_image_le
            _ ≤ ({∅} : Finset (Finset V)).card := Finset.card_le_card hSub0
            _ = 1 := Finset.card_singleton _
            _ ≤ (2 ^ D) ^ n := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))
      calc (frontierSets adj R₀ n).card
          ≤ (Pne.biUnion stepImg).card := Finset.card_le_card hCover
        _ ≤ ∑ S₀ ∈ Pne, (stepImg S₀).card := Finset.card_biUnion_le
        _ ≤ ∑ _S₀ ∈ Pne, (2 ^ D) ^ n := Finset.sum_le_sum hEach
        _ = Pne.card * (2 ^ D) ^ n := by simp
        _ ≤ R₀.powerset.card * (2 ^ D) ^ n := Nat.mul_le_mul_right _ (Finset.card_le_card (Finset.filter_subset _ _))
        _ = 2 ^ R₀.card * (2 ^ D) ^ n := by rw [Finset.card_powerset]

end LatticeAnimal

/-! ### 2. 1D Gaussian Integer Tail Bounds & Finite-Product `tsum` Factorization -/

section IntegerGaussianSums

/-- Summability of `r ↦ exp(-c * r²)` over `ℤ` for any `c > 0`. -/
lemma summable_exp_neg_mul_sq {c : ℝ} (hc : 0 < c) :
    Summable (fun r : ℤ => Real.exp (-(c * (r : ℝ) ^ 2))) := by
  have hNat : Summable (fun n : ℕ => Real.exp (-(c * (n : ℝ) ^ 2))) := by
    refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (f := fun n : ℕ => (Real.exp (-c)) ^ n)
      (fun n => ?_) (summable_geometric_of_lt_one (Real.exp_pos _).le (Real.exp_lt_one_iff.mpr (by linarith)))
    rw [← Real.exp_nat_mul]
    refine Real.exp_le_exp.mpr ?_
    have hLe : (n : ℝ) ≤ (n : ℝ) ^ 2 := by
      rcases eq_or_ne n 0 with rfl | hne
      · simp
      · have h1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hne
        nlinarith
    nlinarith
  have hNeg : Summable (fun n : ℕ => Real.exp (-(c * ((-(n : ℤ) : ℤ) : ℝ) ^ 2))) := by
    simpa using hNat
  exact summable_int_iff_summable_nat_and_neg.mpr ⟨hNat, by simpa using hNeg⟩

/-- Explicit tail bound `∑'_{r ≠ 0} exp(-c * r²) ≤ 4 exp(-c)` whenever `c ≥ 2`. -/
lemma tsum_exp_neg_mul_sq_ne_zero_le {c : ℝ} (hc : 2 ≤ c) :
    ∑' r : { r : ℤ // r ≠ 0 }, Real.exp (-(c * (r.1 : ℝ) ^ 2)) ≤ 4 * Real.exp (-c) := by
  have hc0 : 0 < c := by linarith
  have hSumZ := summable_exp_neg_mul_sq hc0
  have hSumSub : Summable (fun r : { r : ℤ // r ≠ 0 } => Real.exp (-(c * (r.1 : ℝ) ^ 2))) :=
    hSumZ.comp_injective Subtype.val_injective
  have hPos : Summable (fun n : ℕ => Real.exp (-(c * ((n + 1 : ℕ) : ℝ) ^ 2))) :=
    (hSumZ.comp_injective (show Function.Injective (fun n : ℕ => ((n + 1 : ℕ) : ℤ)) from fun a b h => by dsimp only at h; omega)).congr fun n => by simp
  have hSplit : ∑' r : { r : ℤ // r ≠ 0 }, Real.exp (-(c * (r.1 : ℝ) ^ 2)) =
      2 * ∑' n : ℕ, Real.exp (-(c * ((n + 1 : ℕ) : ℝ) ^ 2)) := by
    let eqv : (Bool × ℕ) ≃ { r : ℤ // r ≠ 0 } :=
      { toFun := fun p => if p.1 then ⟨(p.2 + 1 : ℤ), by omega⟩ else ⟨-(p.2 + 1 : ℤ), by omega⟩
        invFun := fun r => if 0 < r.1 then (true, (r.1 - 1).toNat) else (false, (-r.1 - 1).toNat)
        left_inv := fun ⟨b, n⟩ => by cases b <;> simp
        right_inv := fun ⟨r, hr⟩ => by
          apply Subtype.ext; dsimp only; by_cases hp : 0 < r
          · simp [hp]
          · simp [hp]; omega }
    have hSumEqv : Summable (fun p : Bool × ℕ => Real.exp (-(c * ((eqv p).1 : ℝ) ^ 2))) :=
      hSumSub.comp_injective eqv.injective
    rw [← eqv.tsum_eq, hSumEqv.tsum_prod' (fun b =>
      hSumEqv.comp_injective (show Function.Injective (fun n : ℕ => (b, n)) from fun _ _ h => (Prod.mk.inj h).2))]
    rw [tsum_fintype, Fintype.sum_bool, two_mul]
    congr 1; exact tsum_congr fun n => by simp [eqv]; left; ring
  have hGeom : ∑' n : ℕ, Real.exp (-(c * ((n + 1 : ℕ) : ℝ) ^ 2)) ≤ 2 * Real.exp (-c) := by
    have hRatio : Real.exp (-c) ≤ 1 / 2 := by
      have h2le : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have hExp1 : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) h2le
      exact (Real.exp_le_exp.mpr (by linarith)).trans hExp1
    have hEach : ∀ n : ℕ, Real.exp (-(c * ((n + 1 : ℕ) : ℝ) ^ 2)) ≤ Real.exp (-c) * (1 / 2 : ℝ) ^ n := fun n => by
      have hSq : (n : ℝ) + 1 ≤ ((n + 1 : ℕ) : ℝ) ^ 2 := by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) n]
      calc Real.exp (-(c * ((n + 1 : ℕ) : ℝ) ^ 2))
          ≤ Real.exp (-(c * ((n : ℝ) + 1))) := Real.exp_le_exp.mpr (by nlinarith)
        _ = Real.exp (-c) * (Real.exp (-c)) ^ n := by rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
        _ ≤ Real.exp (-c) * (1 / 2 : ℝ) ^ n :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hRatio n) (Real.exp_pos _).le
    calc ∑' n : ℕ, Real.exp (-(c * ((n + 1 : ℕ) : ℝ) ^ 2))
        ≤ ∑' n : ℕ, Real.exp (-c) * (1 / 2 : ℝ) ^ n :=
          hPos.tsum_le_tsum hEach ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)
      _ = Real.exp (-c) * (1 - (1 / 2 : ℝ))⁻¹ := by
          rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      _ = 2 * Real.exp (-c) := by ring
  linarith

/-- Exact factorization of `∑' (f : s → α), ∏ p : s, g (f p) = (∑' r, g r) ^ s.card`
for any finite set `s : Finset ι` and nonnegative summable `g : α → ℝ`. -/
theorem tsum_finset_pi_prod {ι α : Type*} [DecidableEq ι] {g : α → ℝ}
    (hg_nn : ∀ a, 0 ≤ g a) (hg_sum : Summable g) (s : Finset ι) :
    Summable (fun f : s → α => ∏ p : s, g (f p)) ∧
    (∑' f : s → α, ∏ p : s, g (f p)) = (∑' a : α, g a) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨summable_of_hasFiniteSupport (Set.toFinite _), ?_⟩
    rw [Finset.card_empty, pow_zero, tsum_fintype, Fintype.sum_unique]; simp
  | @insert a s ha ih =>
    rcases ih with ⟨ihSum, ihEq⟩
    let eq2 : (↑(insert a s) → α) ≃ α × (s → α) :=
      { toFun := fun f => (f ⟨a, Finset.mem_insert_self a s⟩, fun p => f ⟨p.1, Finset.mem_insert_of_mem p.2⟩)
        invFun := fun x p => if h : p.1 = a then x.1 else x.2 ⟨p.1, (Finset.mem_insert.mp p.2).resolve_left h⟩
        left_inv := fun f => funext fun ⟨x, hx⟩ => by by_cases h : x = a; (subst h; simp); simp [h]
        right_inv := fun ⟨r, f⟩ => Prod.ext (by simp) (funext fun ⟨x, hx⟩ => by have hne : x ≠ a := fun h => ha (h ▸ hx); simp [hne]) }
    have hSp : ∀ f : ↑(insert a s) → α,
        (∏ p : ↑(insert a s), g (f p)) = g (eq2 f).1 * ∏ p : s, g ((eq2 f).2 p) := fun f => by
      let G : ι → ℝ := fun p => if h : p ∈ insert a s then g (f ⟨p, h⟩) else 0
      have h1 : (∏ p : ↑(insert a s), g (f p)) = ∏ p ∈ insert a s, G p :=
        (Finset.prod_congr rfl fun p _ => by simp only [G, dif_pos p.2]).trans (Finset.prod_coe_sort (insert a s) G)
      have h2 : G a = g (eq2 f).1 := by dsimp only [G, eq2]; rw [dif_pos (Finset.mem_insert_self a s)]; rfl
      have h3 : ∏ p ∈ s, G p = ∏ p : s, g ((eq2 f).2 p) :=
        (Finset.prod_coe_sort s G).symm.trans (Finset.prod_congr rfl fun p _ => by
          dsimp only [G, eq2]; rw [dif_pos (Finset.mem_insert_of_mem p.2)]; rfl)
      rw [h1, Finset.prod_insert ha, h2, h3]
    have hSumP : Summable (fun x : α × (s → α) => g x.1 * ∏ p : s, g (x.2 p)) := by
      refine summable_of_sum_le (fun _ => mul_nonneg (hg_nn _) (Finset.prod_nonneg fun _ _ => hg_nn _))
        (c := (∑' r : α, g r) * (∑' f : s → α, ∏ p : s, g (f p))) fun F => ?_
      calc ∑ x ∈ F, g x.1 * ∏ p : s, g (x.2 p)
          ≤ ∑ x ∈ F.image Prod.fst ×ˢ F.image Prod.snd, g x.1 * ∏ p : s, g (x.2 p) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => Finset.mem_product.mpr
              ⟨Finset.mem_image.mpr ⟨x, hx, rfl⟩, Finset.mem_image.mpr ⟨x, hx, rfl⟩⟩)
              fun _ _ _ => mul_nonneg (hg_nn _) (Finset.prod_nonneg fun _ _ => hg_nn _)
        _ = (∑ r ∈ F.image Prod.fst, g r) * (∑ f ∈ F.image Prod.snd, ∏ p : s, g (f p)) := by
            rw [Finset.sum_product, Finset.sum_mul_sum]
        _ ≤ _ := mul_le_mul (hg_sum.sum_le_tsum _ fun _ _ => hg_nn _)
            (ihSum.sum_le_tsum _ fun _ _ => Finset.prod_nonneg fun _ _ => hg_nn _)
            (Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun _ _ => hg_nn _) (tsum_nonneg hg_nn)
    refine ⟨(hSumP.comp_injective eq2.injective).congr fun f => (hSp f).symm, ?_⟩
    rw [Finset.card_insert_of_notMem ha, pow_succ', ← ihEq, hg_sum.tsum_mul_tsum ihSum hSumP, ← eq2.tsum_eq]
    exact tsum_congr fun f => hSp f

end IntegerGaussianSums

end
end SymmetryPhysics.LatticeGauge.U1Coulomb
