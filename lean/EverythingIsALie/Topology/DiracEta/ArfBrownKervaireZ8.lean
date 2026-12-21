/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.DiracEta.ArfBrownKervaireBase
import EverythingIsALie.Topology.DiracEta.ArfBrownKervaireMilgram
import EverythingIsALie.Topology.DiracEta.RP2PinMinusDiracEtaZ8

/-!
# Genus-`g` Spin Structure Census, Concrete `Pin⁻` Surfaces, and Master `ℤ₈` Theorem

Building on `ArfBrownKervaireBase` and `ArfBrownKervaireMilgram`, this module proves:
1. **Genus-`g` Spin structure census (`card_even_odd_spin_structures`):** The `2^(2g)` quadratic
   refinements (spin structures) of the standard symplectic form `stdSymp g` on `Fin (2 * g) → ZMod 2`
   (`g ≥ 1`) partition into exactly `2^(g - 1) * (2^g + 1)` even (`Arf = 0`) and
   `2^(g - 1) * (2^g - 1)` odd (`Arf = 1`) spin structures.
2. **Concrete surface benchmarks & Dai–Freed phase bridge:**
   - `ℝℙ²` (`P_+`, `P_-`) exact phase match to `RP2PinMinusDiracEta.rp2PinMinusDaiFreedPhase (±1)`;
   - Klein bottle `K = ℝℙ² # ℝℙ²` full classification of all four `Pin⁻` enhancements with
     Brown–Kervaire invariants `{0, 0, 2, 6}`;
   - Connected sum `#_k ℝℙ²` (`β = k : ZMod 8`), witnessing exact `ℤ₈` surjectivity and periodicity.
3. **Master theorem (`arf_brown_kervaire_z8_master`):** Bundles Brown's `ℤ₈` Gauss-sum theorem,
   orthogonal additivity, `Spin ↪ Pin⁻` (`β = 4 · Arf`), genus-`g` spin structure census, concrete
   surface benchmarks, and Milgram's `β(Q) = σ(Q) mod 8` bridge to Van der Blij's theorem.
-/

namespace EverythingIsALie.Topology.ArfBrownKervaire

open Complex Real Matrix BigOperators
open scoped Matrix

noncomputable section

/-! ## Part 1: Genus-`g` Spin Structure Census (`2^(g - 1) * (2^g ± 1)`) -/

private def idxL (g : ℕ) (i : Fin g) : Fin (2 * g) := ⟨i.val, by omega⟩
private def idxR (g : ℕ) (i : Fin g) : Fin (2 * g) := ⟨g + i.val, by omega⟩

private def fin2gEquiv (g : ℕ) : (Fin (2 * g) → ZMod 2) ≃ (Fin g → ZMod 2 × ZMod 2) where
  toFun x i := (x (idxL g i), x (idxR g i))
  invFun p t := if h : t.val < g then (p ⟨t.val, h⟩).1 else (p ⟨t.val - g, by omega⟩).2
  left_inv x := by
    ext t; dsimp only; split_ifs with h
    · rfl
    · congr 1; apply Fin.ext; simp [idxR]; omega
  right_inv p := by
    ext i <;> dsimp only [idxL, idxR]
    · rw [dif_pos i.isLt]
    · rw [dif_neg (by omega : ¬ g + i.val < g)]; congr 2; apply Fin.ext; simp

/-- Standard nondegenerate symplectic form on `Fin (2 * g) → ZMod 2`. -/
def stdSymp (g : ℕ) (x y : Fin (2 * g) → ZMod 2) : ZMod 2 :=
  ∑ i : Fin g, (x (idxL g i) * y (idxR g i) + x (idxR g i) * y (idxL g i))

lemma stdSymp_add_left (g : ℕ) (x y z : Fin (2 * g) → ZMod 2) :
    stdSymp g (x + y) z = stdSymp g x z + stdSymp g y z := by
  simp only [stdSymp, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

lemma stdSymp_symm (g : ℕ) (x y : Fin (2 * g) → ZMod 2) : stdSymp g x y = stdSymp g y x := by
  simp only [stdSymp]; exact Finset.sum_congr rfl fun _ _ => by ring

lemma stdSymp_alt (g : ℕ) (x : Fin (2 * g) → ZMod 2) : stdSymp g x x = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  rcases zmod2_cases (x (idxL g i)) with h1 | h1 <;> rcases zmod2_cases (x (idxR g i)) with h2 | h2 <;>
    rw [h1, h2] <;> decide

lemma stdSymp_nondeg (g : ℕ) (x : Fin (2 * g) → ZMod 2) (hx : ∀ y, stdSymp g x y = 0) : x = 0 := by
  ext t; by_cases ht : t.val < g
  · let i₀ : Fin g := ⟨t.val, ht⟩
    have h := hx (Pi.single (idxR g i₀) 1)
    have hsum : stdSymp g x (Pi.single (idxR g i₀) 1) = x (idxL g i₀) := by
      simp only [stdSymp]
      rw [Finset.sum_eq_single i₀]
      · have hne : idxL g i₀ ≠ idxR g i₀ := fun h => by have := congrArg Fin.val h; simp [idxL, idxR] at this; omega
        simp [hne]
      · intro i _ hi
        have h1 : idxR g i ≠ idxR g i₀ := fun h => hi (Fin.ext (by have := congrArg Fin.val h; simp [idxR] at this; omega))
        have h2 : idxL g i ≠ idxR g i₀ := fun h => by have := congrArg Fin.val h; simp [idxL, idxR] at this; omega
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have ht_eq : t = idxL g i₀ := Fin.ext rfl
    rw [ht_eq, ← hsum, h]; rfl
  · let i₀ : Fin g := ⟨t.val - g, by omega⟩
    have h := hx (Pi.single (idxL g i₀) 1)
    have hsum : stdSymp g x (Pi.single (idxL g i₀) 1) = x (idxR g i₀) := by
      simp only [stdSymp]
      rw [Finset.sum_eq_single i₀]
      · have hne : idxR g i₀ ≠ idxL g i₀ := fun h => by have := congrArg Fin.val h; simp [idxL, idxR] at this; omega
        simp [hne]
      · intro i _ hi
        have h1 : idxL g i ≠ idxL g i₀ := fun h => hi (Fin.ext (by have := congrArg Fin.val h; simp [idxL] at this; exact this))
        have h2 : idxR g i ≠ idxL g i₀ := fun h => by have := congrArg Fin.val h; simp [idxL, idxR] at this; omega
        simp [h1, h2]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    have ht_eq : t = idxR g i₀ := Fin.ext (by simp [idxR, i₀]; omega)
    rw [ht_eq, ← hsum, h]; rfl

/-- Standard genus-`g` spin structure parameterized by characteristic `a : Fin (2 * g) → ZMod 2`. -/
def stdSpinQuad (g : ℕ) (a : Fin (2 * g) → ZMod 2) : SympQuadZ2 g where
  ω := stdSymp g
  q₂ x := ∑ i : Fin g, (x (idxL g i) * x (idxR g i) + a (idxL g i) * x (idxL g i) + a (idxR g i) * x (idxR g i))
  ω_add_left := stdSymp_add_left g
  ω_symm := stdSymp_symm g
  ω_alt := stdSymp_alt g
  ω_nondeg := stdSymp_nondeg g
  q₂_add x y := by
    simp only [stdSymp, Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring

private lemma neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℤ) ^ (a + b).val = (-1 : ℤ) ^ a.val * (-1 : ℤ) ^ b.val := by
  rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl <;> decide

private lemma neg_one_pow_zmod2_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (-1 : ℤ) ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, (-1 : ℤ) ^ (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, neg_one_pow_zmod2_add, ih]

private lemma single_block_arf_sum (u v : ZMod 2) :
    (∑ p : ZMod 2 × ZMod 2, (-1 : ℤ) ^ (p.1 * p.2 + u * p.1 + v * p.2).val) =
      2 * (-1 : ℤ) ^ (u * v).val := by
  rw [Fintype.sum_prod_type, sum_zmod2, sum_zmod2, sum_zmod2]
  rcases zmod2_cases u with rfl | rfl <;> rcases zmod2_cases v with rfl | rfl <;> decide

/-- Exact Arf invariant of the genus-`g` spin structure with characteristic `a`:
`Arf(q_a) = ∑ i, a_{L,i} * a_{R,i}`. -/
theorem arfInv_stdSpinQuad (g : ℕ) (a : Fin (2 * g) → ZMod 2) :
    arfInv (stdSpinQuad g a) = ∑ i : Fin g, a (idxL g i) * a (idxR g i) := by
  apply arfInv_eq_of_sum
  rw [← (fin2gEquiv g).symm.sum_comp]
  have hterm : ∀ p : Fin g → ZMod 2 × ZMod 2,
      (-1 : ℤ) ^ ((stdSpinQuad g a).q₂ ((fin2gEquiv g).symm p)).val =
        ∏ i : Fin g, (-1 : ℤ) ^ ((p i).1 * (p i).2 + a (idxL g i) * (p i).1 + a (idxR g i) * (p i).2).val := fun p => by
    have hq : (stdSpinQuad g a).q₂ ((fin2gEquiv g).symm p) =
        ∑ i : Fin g, ((p i).1 * (p i).2 + a (idxL g i) * (p i).1 + a (idxR g i) * (p i).2) := by
      simp only [stdSpinQuad]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hL : (fin2gEquiv g).symm p (idxL g i) = (p i).1 := by
        change (if h : i.val < g then (p ⟨i.val, h⟩).1 else _) = (p i).1; rw [dif_pos i.isLt]
      have hR : (fin2gEquiv g).symm p (idxR g i) = (p i).2 := by
        change (if h : g + i.val < g then _ else (p ⟨g + i.val - g, _⟩).2) = (p i).2
        rw [dif_neg (by omega : ¬ g + i.val < g)]; congr 2; apply Fin.ext; simp
      rw [hL, hR]
    rw [hq, neg_one_pow_zmod2_sum]
  simp_rw [hterm]
  rw [← Fintype.prod_sum (fun (i : Fin g) (q : ZMod 2 × ZMod 2) => (-1 : ℤ) ^ (q.1 * q.2 + a (idxL g i) * q.1 + a (idxR g i) * q.2).val)]
  simp_rw [single_block_arf_sum, Finset.prod_mul_distrib,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← neg_one_pow_zmod2_sum]

/-- The finite set of all quadratic refinements (spin structures) of `stdSymp g`. -/
abbrev SpinStructure (g : ℕ) :=
  { q₂ : (Fin (2 * g) → ZMod 2) → ZMod 2 // ∀ x y, q₂ (x + y) = q₂ x + q₂ y + stdSymp g x y }

def SpinStructure.toSympQuad {g : ℕ} (s : SpinStructure g) : SympQuadZ2 g :=
  ⟨stdSymp g, s.1, stdSymp_add_left g, stdSymp_symm g, stdSymp_alt g, stdSymp_nondeg g, s.2⟩

private lemma stdSpinQuad_single (g : ℕ) (a : Fin (2 * g) → ZMod 2) (t : Fin (2 * g)) :
    (stdSpinQuad g a).q₂ (Pi.single t 1) = a t := by
  simp only [stdSpinQuad]
  by_cases ht : t.val < g
  · let i₀ : Fin g := ⟨t.val, ht⟩
    have ht_eq : t = idxL g i₀ := Fin.ext rfl
    rw [ht_eq, Finset.sum_eq_single i₀]
    · have hne : idxR g i₀ ≠ idxL g i₀ := fun h => by have := congrArg Fin.val h; simp [idxL, idxR] at this; omega
      simp [hne]
    · intro i _ hi
      have h1 : idxL g i ≠ idxL g i₀ := fun h => hi (Fin.ext (by have := congrArg Fin.val h; simp [idxL] at this; exact this))
      have h2 : idxR g i ≠ idxL g i₀ := fun h => by have := congrArg Fin.val h; simp [idxL, idxR] at this; omega
      simp [h1, h2]
    · intro h; exact absurd (Finset.mem_univ i₀) h
  · let i₀ : Fin g := ⟨t.val - g, by omega⟩
    have ht_eq : t = idxR g i₀ := Fin.ext (by simp [idxR, i₀]; omega)
    rw [ht_eq, Finset.sum_eq_single i₀]
    · have hne : idxL g i₀ ≠ idxR g i₀ := fun h => by have := congrArg Fin.val h; simp [idxL, idxR] at this; omega
      simp [hne]
    · intro i _ hi
      have h1 : idxR g i ≠ idxR g i₀ := fun h => hi (Fin.ext (by have := congrArg Fin.val h; simp [idxR] at this; omega))
      have h2 : idxL g i ≠ idxR g i₀ := fun h => by have := congrArg Fin.val h; simp [idxL, idxR] at this; omega
      simp [h1, h2]
    · intro h; exact absurd (Finset.mem_univ i₀) h

/-- Canonical bijection between characteristics `a : Fin (2 * g) → ZMod 2` and all `2^(2g)`
quadratic refinements (spin structures) of `stdSymp g`. -/
def spinStructureEquiv (g : ℕ) : (Fin (2 * g) → ZMod 2) ≃ SpinStructure g where
  toFun a := ⟨(stdSpinQuad g a).q₂, (stdSpinQuad g a).q₂_add⟩
  invFun s t := s.1 (Pi.single t 1)
  left_inv a := funext fun t => stdSpinQuad_single g a t
  right_inv s := Subtype.ext <| funext fun x => by
    let a : Fin (2 * g) → ZMod 2 := fun t => s.1 (Pi.single t 1)
    let d : (Fin (2 * g) → ZMod 2) → ZMod 2 := fun y => (stdSpinQuad g a).q₂ y + s.1 y
    have hd_add : ∀ y z, d (y + z) = d y + d z := fun y z => by
      simp only [d, (stdSpinQuad g a).q₂_add, s.2]
      have h2 : stdSymp g y z + stdSymp g y z = 0 := by rcases zmod2_cases (stdSymp g y z) with h | h <;> (rw [h]; decide)
      change (stdSpinQuad g a).q₂ y + (stdSpinQuad g a).q₂ z + stdSymp g y z + (s.1 y + s.1 z + stdSymp g y z) = _
      linear_combination h2
    have hd_zero : d 0 = 0 := by have h := hd_add 0 0; rw [zero_add] at h; linear_combination -h
    have hd_single : ∀ t, d (Pi.single t 1) = 0 := fun t => by
      simp only [d, stdSpinQuad_single, a]
      rcases zmod2_cases (s.1 (Pi.single t 1)) with h | h <;> (rw [h]; decide)
    have hx_sum : x = ∑ t : Fin (2 * g), x t • Pi.single t 1 := by ext j; simp [Finset.sum_apply, Pi.single_apply]
    have hd_sum : ∀ (S : Finset (Fin (2 * g))) (f : Fin (2 * g) → (Fin (2 * g) → ZMod 2)),
        d (∑ t ∈ S, f t) = ∑ t ∈ S, d (f t) := fun S f => by
      classical
      induction S using Finset.induction_on with
      | empty => simp [hd_zero]
      | insert t S ht ih => rw [Finset.sum_insert ht, Finset.sum_insert ht, hd_add, ih]
    have hdx : d x = 0 := by
      rw [hx_sum, hd_sum]
      refine Finset.sum_eq_zero fun t _ => ?_
      rcases zmod2_cases (x t) with h | h <;> simp [h, hd_zero, hd_single]
    have hss : s.1 x + s.1 x = 0 := by rcases zmod2_cases (s.1 x) with h | h <;> (rw [h]; decide)
    linear_combination hdx - hss

/-- **Genus-`g` Spin Structure Census:** For every `g ≥ 1`, the `2^(2g)` spin structures on `stdSymp g`
partition into `2^(g - 1) * (2^g + 1)` even (`Arf = 0`) and `2^(g - 1) * (2^g - 1)` odd (`Arf = 1`). -/
theorem card_even_odd_spin_structures (g : ℕ) (hg : 1 ≤ g) :
    (Finset.univ.filter fun s : SpinStructure g => arfInv s.toSympQuad = 0).card = 2 ^ (g - 1) * (2 ^ g + 1) ∧
    (Finset.univ.filter fun s : SpinStructure g => arfInv s.toSympQuad = 1).card = 2 ^ (g - 1) * (2 ^ g - 1) := by
  classical
  let q₀ : (Fin (2 * g) → ZMod 2) → ZMod 2 := (stdSpinQuad g 0).q₂
  have harf_eq : ∀ a : Fin (2 * g) → ZMod 2, arfInv (spinStructureEquiv g a).toSympQuad = q₀ a := fun a => by
    change arfInv (stdSpinQuad g a) = q₀ a
    rw [arfInv_stdSpinQuad]; simp [q₀, stdSpinQuad]
  have hcard : ∀ c : ZMod 2,
      (Finset.univ.filter fun s : SpinStructure g => arfInv s.toSympQuad = c).card =
        (Finset.univ.filter fun a : Fin (2 * g) → ZMod 2 => q₀ a = c).card := fun c => by
    refine Finset.card_bij (fun s _ => (spinStructureEquiv g).symm s) ?_ ?_ ?_
    · intro s hs; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      rw [← harf_eq, (spinStructureEquiv g).apply_symm_apply]; exact hs
    · intro s₁ _ s₂ _ h; exact (spinStructureEquiv g).symm.injective h
    · intro a ha; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      exact ⟨spinStructureEquiv g a, by simp [harf_eq, ha], (spinStructureEquiv g).symm_apply_apply a⟩
  set N₀ := (Finset.univ.filter fun a : Fin (2 * g) → ZMod 2 => q₀ a = 0).card
  set N₁ := (Finset.univ.filter fun a : Fin (2 * g) → ZMod 2 => q₀ a = 1).card
  have hsum_tot : N₀ + N₁ = 2 ^ (2 * g) := by
    have hdisj : Disjoint (Finset.univ.filter fun a => q₀ a = 0) (Finset.univ.filter fun a => q₀ a = 1) :=
      Finset.disjoint_filter.mpr fun a _ h0 h1 => by rw [h0] at h1; exact absurd h1 (by decide)
    have hunion : (Finset.univ.filter fun a => q₀ a = 0) ∪ (Finset.univ.filter fun a => q₀ a = 1) = Finset.univ := by
      ext a; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]; exact zmod2_cases (q₀ a)
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_pi]; simp [ZMod.card]
  have hsum_diff : (N₀ : ℤ) - (N₁ : ℤ) = (2 : ℤ) ^ g := by
    have harf0 := arfSum_eq (stdSpinQuad g 0)
    have ha0 : arfInv (stdSpinQuad g 0) = 0 := by rw [arfInv_stdSpinQuad]; simp
    rw [ha0, ZMod.val_zero, pow_zero, mul_one] at harf0
    have hpart : (∑ a : Fin (2 * g) → ZMod 2, (-1 : ℤ) ^ (q₀ a).val) = (N₀ : ℤ) - (N₁ : ℤ) := by
      have hterm : ∀ a : Fin (2 * g) → ZMod 2,
          (-1 : ℤ) ^ (q₀ a).val = (if q₀ a = 0 then (1 : ℤ) else 0) - (if q₀ a = 1 then (1 : ℤ) else 0) := fun a => by
        rcases zmod2_cases (q₀ a) with h | h <;> (rw [h]; decide)
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_boole]; rfl
    exact hpart.symm.trans harf0
  have hpow1 : 2 ^ g = 2 * 2 ^ (g - 1) := by conv_lhs => rw [show g = (g - 1) + 1 by omega, pow_succ, mul_comm]
  have hpow2 : 2 ^ (2 * g) = 2 * (2 ^ (g - 1) * 2 ^ g) := by rw [show 2 * g = g + g by omega, pow_add, hpow1]; ring
  have h1le : 1 ≤ 2 ^ g := Nat.one_le_pow g 2 (by norm_num)
  rw [hcard 0, hcard 1]
  have hN₀ : N₀ = 2 ^ (g - 1) * (2 ^ g + 1) := by
    zify; linarith [show (2 ^ (2 * g) : ℤ) = 2 * ((2 ^ (g - 1) : ℤ) * 2 ^ g) by exact_mod_cast hpow2,
      show (2 ^ g : ℤ) = 2 * (2 ^ (g - 1) : ℤ) by exact_mod_cast hpow1]
  have hN₁ : N₁ = 2 ^ (g - 1) * (2 ^ g - 1) := by
    have hsub : ((2 ^ g - 1 : ℕ) : ℤ) = (2 ^ g : ℤ) - 1 := Int.ofNat_sub h1le
    zify; rw [hsub]
    linarith [show (2 ^ (2 * g) : ℤ) = 2 * ((2 ^ (g - 1) : ℤ) * 2 ^ g) by exact_mod_cast hpow2,
      show (2 ^ g : ℤ) = 2 * (2 ^ (g - 1) : ℤ) by exact_mod_cast hpow1]
  exact ⟨hN₀, hN₁⟩

/-! ## Part 2: Concrete Surface Benchmarks & `RP2PinMinusDiracEtaZ8` Dai–Freed Phase Bridge -/

/-- Exact Dai–Freed phase match between `ℝℙ²` Brown–Kervaire `β(P_+)=1` and `RP2PinMinusDiracEta`. -/
theorem rp2QuadPlus_daiFreed_match :
    Complex.exp (2 * Real.pi * Complex.I * (((brownKervaire rp2QuadPlus).val : ℝ) / 8)) =
      RP2PinMinusDiracEta.rp2PinMinusDaiFreedPhase 1 := by
  rw [brownKervaire_rp2QuadPlus, RP2PinMinusDiracEta.rp2PinMinusDaiFreedPhase,
    RP2PinMinusDiracEta.etaPinMinusRP2_eq, show (1 : ZMod 8).val = 1 from rfl]
  congr 1; push_cast; ring

/-- Exact Dai–Freed phase match for the opposite `Pin⁻` structure `P_-` (`β = 7 = -1 ∈ ZMod 8`). -/
theorem rp2QuadMinus_daiFreed_match :
    Complex.exp (2 * Real.pi * Complex.I * (((brownKervaire rp2QuadMinus).val : ℝ) / 8)) =
      RP2PinMinusDiracEta.rp2PinMinusDaiFreedPhase (-1) := by
  rw [brownKervaire_rp2QuadMinus, RP2PinMinusDiracEta.rp2PinMinusDaiFreedPhase,
    RP2PinMinusDiracEta.etaPinMinusRP2_eq]
  have h7 : (7 : ZMod 8) = ((-1 : ℤ) : ZMod 8) := by decide
  rw [h7, cexp_brown_int]; congr 1; push_cast; ring

/-- Connected sum `#_k ℝℙ²` equipped with `k` copies of `P_+` on `Fin k → ZMod 2`. -/
def rp2ConnectedSum (k : ℕ) : QuadZ4 k where
  B x y := ∑ i : Fin k, x i * y i
  q x := ∑ i : Fin k, lift24 (x i)
  B_add_left x y z := by simp only [Pi.add_apply, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  B_symm x y := Finset.sum_congr rfl fun _ _ => mul_comm _ _
  B_nondeg x hx := by ext i; simpa [Pi.single_apply] using hx (Pi.single i 1)
  q_add x y := by
    have h2 : ∀ (S : Finset (Fin k)) (f : Fin k → ZMod 2), 2 * lift24 (∑ i ∈ S, f i) = ∑ i ∈ S, 2 * lift24 (f i) := fun S f => by
      classical
      induction S using Finset.induction_on with
      | empty => simp
      | insert i S hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, two_mul_lift24_add, ih]
    rw [h2, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => lift24_add (x i) (y i)

private lemma complex_I_pow_zmod4_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) :
    Complex.I ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, Complex.I ^ (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, complex_I_pow_zmod4_add, ih]

theorem brownSum_rp2ConnectedSum (k : ℕ) : brownSum (rp2ConnectedSum k) = (1 + Complex.I) ^ k := by
  simp only [brownSum, QuadZ4.brownSum, rp2ConnectedSum]
  simp_rw [complex_I_pow_zmod4_sum]
  rw [← Fintype.prod_sum (fun (_ : Fin k) (c : ZMod 2) => Complex.I ^ (lift24 c).val)]
  have h1 : (∑ c : ZMod 2, Complex.I ^ (lift24 c).val) = 1 + Complex.I := by
    rw [sum_zmod2]; change Complex.I ^ 0 + Complex.I ^ 1 = 1 + Complex.I; simp
  simp only [h1, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Exact `ℤ₈` invariant of `#_k ℝℙ²`: `β(#_k ℝℙ²) = k ∈ ZMod 8`, witnessing surjectivity and order-8 periodicity. -/
theorem brownKervaire_rp2ConnectedSum (k : ℕ) : brownKervaire (rp2ConnectedSum k) = (k : ZMod 8) := by
  apply brownKervaire_eq_of_brownSum
  rw [brownSum_rp2ConnectedSum, ← sqrt2_mul_cexp_brown_one, mul_pow, ← Complex.exp_nat_mul]
  congr 1; rw [show (k : ZMod 8) = ((k : ℤ) : ZMod 8) by simp, cexp_brown_int]
  congr 1; rw [show (1 : ZMod 8).val = 1 from rfl]; push_cast; ring

theorem rp2ConnectedSum_daiFreed_match (k : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * (((brownKervaire (rp2ConnectedSum k)).val : ℝ) / 8)) =
      RP2PinMinusDiracEta.rp2PinMinusDaiFreedPhase k := by
  rw [brownKervaire_rp2ConnectedSum, show (k : ZMod 8) = ((k : ℤ) : ZMod 8) by simp, cexp_brown_int,
    RP2PinMinusDiracEta.rp2PinMinusDaiFreedPhase, RP2PinMinusDiracEta.etaPinMinusRP2_eq]
  congr 1; push_cast; ring

theorem brownKervaire_rp2ConnectedSum_eight : brownKervaire (rp2ConnectedSum 8) = 0 := by
  rw [brownKervaire_rp2ConnectedSum]; decide

theorem brownKervaire_zmod8_surjective : ∀ β : ZMod 8, ∃ k : ℕ, k < 8 ∧ brownKervaire (rp2ConnectedSum k) = β :=
  fun β => ⟨β.val, β.val_lt, by rw [brownKervaire_rp2ConnectedSum, ZMod.natCast_zmod_val]⟩

/-- Diagonal intersection form `I_2` on the Klein bottle `K = ℝℙ² # ℝℙ²`. -/
def kleinB (x y : Fin 2 → ZMod 2) : ZMod 2 := x 0 * y 0 + x 1 * y 1

/-- The four `Pin⁻` quadratic enhancements `(P_± ⊕ P_±)` on the Klein bottle `K = ℝℙ² # ℝℙ²`. -/
def kleinQuad (s₀ s₁ : Bool) : QuadZ4 2 :=
  (if s₀ then rp2QuadPlus else rp2QuadMinus).orthSum (if s₁ then rp2QuadPlus else rp2QuadMinus)

lemma kleinQuad_B (s₀ s₁ : Bool) : (kleinQuad s₀ s₁).B = kleinB := by
  ext x y; cases s₀ <;> cases s₁ <;>
    simp [kleinQuad, kleinB, QuadZ4.orthSum, sumVecLinearEquiv, rp2QuadPlus, rp2QuadMinus, finSumFinEquiv]

/-- Exact Brown–Kervaire invariants `{0, 0, 2, 6}` of the four `Pin⁻` structures on the Klein bottle. -/
theorem brownKervaire_kleinQuad :
    brownKervaire (kleinQuad true true) = 2 ∧ brownKervaire (kleinQuad true false) = 0 ∧
    brownKervaire (kleinQuad false true) = 0 ∧ brownKervaire (kleinQuad false false) = 6 := by
  simp only [kleinQuad, ↓reduceIte, Bool.false_eq_true, brownKervaire_orthSum,
    brownKervaire_rp2QuadPlus, brownKervaire_rp2QuadMinus]
  decide

/-- Every `QuadZ4 2` with `B = kleinB` coincides with one of the four `kleinQuad s₀ s₁`. -/
theorem klein_pinMinus_classification (Q : QuadZ4 2) (hB : Q.B = kleinB) :
    ∃ s₀ s₁ : Bool, Q.q = (kleinQuad s₀ s₁).q ∧ brownKervaire Q = brownKervaire (kleinQuad s₀ s₁) := by
  have hB0 : Q.B ![1, 0] ![1, 0] = 1 := by rw [hB]; decide
  have hB1 : Q.B ![0, 1] ![0, 1] = 1 := by rw [hB]; decide
  have hB01 : Q.B ![1, 0] ![0, 1] = 0 := by rw [hB]; decide
  have hq01 : Q.q ![1, 1] = Q.q ![1, 0] + Q.q ![0, 1] := by
    have hsum : (![1, 0] : Fin 2 → ZMod 2) + ![0, 1] = ![1, 1] := by ext i; fin_cases i <;> decide
    rw [← hsum, Q.q_add, hB01, lift24_zero, mul_zero, add_zero]
  have hcheck : ∀ s₀ s₁ : Bool, Q.q ![1, 0] = (if s₀ then 1 else 3) → Q.q ![0, 1] = (if s₁ then 1 else 3) →
      Q.q = (kleinQuad s₀ s₁).q := fun s₀ s₁ h0 h1 => funext fun x => by
    have hx : x = ![x 0, x 1] := by ext i; fin_cases i <;> rfl
    rw [hx]
    rcases zmod2_cases (x 0) with hx0 | hx0 <;> rcases zmod2_cases (x 1) with hx1 | hx1 <;> rw [hx0, hx1]
    · have hz : (![0, 0] : Fin 2 → ZMod 2) = 0 := by ext i; fin_cases i <;> rfl
      rw [hz, Q.q_zero, (kleinQuad s₀ s₁).q_zero]
    · rw [h1]; cases s₀ <;> cases s₁ <;>
        simp [kleinQuad, QuadZ4.orthSum, sumVecLinearEquiv, rp2QuadPlus, rp2QuadMinus, finSumFinEquiv]
    · rw [h0]; cases s₀ <;> cases s₁ <;>
        simp [kleinQuad, QuadZ4.orthSum, sumVecLinearEquiv, rp2QuadPlus, rp2QuadMinus, finSumFinEquiv]
    · rw [hq01, h0, h1]; cases s₀ <;> cases s₁ <;>
        simp [kleinQuad, QuadZ4.orthSum, sumVecLinearEquiv, rp2QuadPlus, rp2QuadMinus, finSumFinEquiv]
  rcases Q.q_eq_one_or_three hB0 with h0 | h0 <;> rcases Q.q_eq_one_or_three hB1 with h1 | h1
  · exact ⟨true, true, hcheck true true h0 h1, brownKervaire_eq_of_equiv ⟨LinearEquiv.refl (ZMod 2) _, fun x => (congrFun (hcheck true true h0 h1) x).symm⟩⟩
  · exact ⟨true, false, hcheck true false h0 h1, brownKervaire_eq_of_equiv ⟨LinearEquiv.refl (ZMod 2) _, fun x => (congrFun (hcheck true false h0 h1) x).symm⟩⟩
  · exact ⟨false, true, hcheck false true h0 h1, brownKervaire_eq_of_equiv ⟨LinearEquiv.refl (ZMod 2) _, fun x => (congrFun (hcheck false true h0 h1) x).symm⟩⟩
  · exact ⟨false, false, hcheck false false h0 h1, brownKervaire_eq_of_equiv ⟨LinearEquiv.refl (ZMod 2) _, fun x => (congrFun (hcheck false false h0 h1) x).symm⟩⟩

/-! ## Part 3: Master Theorem & Sanity Checks -/

/-- Master summary theorem bundling Brown's `ℤ₈` Gauss-sum theorem, orthogonal additivity, parity,
symplectic `4 ∣ β` restriction, exact `Spin ↪ Pin⁻` bridge (`β = 4 · Arf`), genus-`g` spin structure
census `2^(g - 1) * (2^g ± 1)`, concrete surface benchmarks (`ℝℙ²` Dai–Freed phase match, Klein
bottle `{0, 0, 2, 6}`, `#_k ℝℙ²` surjectivity/periodicity), and Milgram's `β(Q) = σ(Q) mod 8`
bridge to Van der Blij's theorem. -/
theorem arf_brown_kervaire_z8_master :
    (∀ {n : ℕ} (Q : QuadZ4 n), ∃! β : ZMod 8,
      brownSum Q = (Real.sqrt 2 : ℂ) ^ n * Complex.exp (2 * Real.pi * Complex.I * ((β.val : ℝ) / 8))) ∧
    (∀ {m k : ℕ} (Q₁ : QuadZ4 m) (Q₂ : QuadZ4 k), brownKervaire (Q₁.orthSum Q₂) = brownKervaire Q₁ + brownKervaire Q₂) ∧
    (∀ {g : ℕ} (S : SympQuadZ2 g), brownKervaire S.toQuadZ4 = 4 * lift28 (arfInv S)) ∧
    (∀ g : ℕ, 1 ≤ g →
      (Finset.univ.filter fun s : SpinStructure g => arfInv s.toSympQuad = 0).card = 2 ^ (g - 1) * (2 ^ g + 1) ∧
      (Finset.univ.filter fun s : SpinStructure g => arfInv s.toSympQuad = 1).card = 2 ^ (g - 1) * (2 ^ g - 1)) ∧
    (Complex.exp (2 * Real.pi * Complex.I * (((brownKervaire rp2QuadPlus).val : ℝ) / 8)) =
        RP2PinMinusDiracEta.rp2PinMinusDaiFreedPhase 1 ∧
      (brownKervaire (kleinQuad true true) = 2 ∧ brownKervaire (kleinQuad true false) = 0 ∧
        brownKervaire (kleinQuad false true) = 0 ∧ brownKervaire (kleinQuad false false) = 6) ∧
      (∀ k : ℕ, brownKervaire (rp2ConnectedSum k) = (k : ZMod 8))) ∧
    (∀ {n : ℕ} {Q : Matrix (Fin n) (Fin n) ℤ} (hSymm : Q.IsSymm) (hUnim : IsUnit Q.det),
      brownKervaire (unimodularQuad Q hSymm hUnim) = (VanDerBlij.latticeSignature Q : ZMod 8)) :=
  ⟨fun Q => existsUnique_brownKervaire Q, fun Q₁ Q₂ => brownKervaire_orthSum Q₁ Q₂,
   fun S => brownKervaire_toQuadZ4 S, card_even_odd_spin_structures,
   ⟨rp2QuadPlus_daiFreed_match, brownKervaire_kleinQuad, brownKervaire_rp2ConnectedSum⟩,
   fun hSymm hUnim => brownKervaire_unimodularQuad hSymm hUnim⟩

/-! ### Sanity Checks -/
example :
    (Finset.univ.filter fun s : SpinStructure 1 => arfInv s.toSympQuad = 0).card = 3 ∧
    (Finset.univ.filter fun s : SpinStructure 1 => arfInv s.toSympQuad = 1).card = 1 ∧
    (Finset.univ.filter fun s : SpinStructure 2 => arfInv s.toSympQuad = 0).card = 10 ∧
    (Finset.univ.filter fun s : SpinStructure 2 => arfInv s.toSympQuad = 1).card = 6 ∧
    (Finset.univ.filter fun s : SpinStructure 3 => arfInv s.toSympQuad = 0).card = 36 ∧
    (Finset.univ.filter fun s : SpinStructure 3 => arfInv s.toSympQuad = 1).card = 28 ∧
    brownKervaire rp2QuadPlus = 1 ∧ brownKervaire rp2QuadMinus = 7 ∧
    brownKervaire (rp2ConnectedSum 8) = 0 ∧
    (∃ (hS : (!![(1 : ℤ)]).IsSymm) (hU : IsUnit (!![(1 : ℤ)]).det),
      brownKervaire (unimodularQuad !![(1 : ℤ)] hS hU) = 1) ∧
    (∃ (hS : (!![(-1 : ℤ)]).IsSymm) (hU : IsUnit (!![(-1 : ℤ)]).det),
      brownKervaire (unimodularQuad !![(-1 : ℤ)] hS hU) = 7) := by
  have h1 := card_even_odd_spin_structures 1 (by omega)
  have h2 := card_even_odd_spin_structures 2 (by omega)
  have h3 := card_even_odd_spin_structures 3 (by omega)
  have hS1 : (!![(1 : ℤ)]).IsSymm := by ext i j; fin_cases i; fin_cases j; rfl
  have hU1 : IsUnit (!![(1 : ℤ)]).det := by simp
  have hSm1 : (!![(-1 : ℤ)]).IsSymm := by ext i j; fin_cases i; fin_cases j; rfl
  have hUm1 : IsUnit (!![(-1 : ℤ)]).det := by simp
  have hcp2 : brownKervaire (unimodularQuad !![(1 : ℤ)] hS1 hU1) = 1 := by
    have hch : VanDerBlij.IsCharacteristic (!![(1 : ℤ)]) ![1] := fun x => by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, mul_one, one_mul]
      rw [Int.mul_emod]; rcases (show x 0 % 2 = 0 ∨ x 0 % 2 = 1 by omega) with h | h <;> rw [h] <;> decide
    rw [brownKervaire_unimodularQuad_eq_characteristic hS1 hU1 hch]; decide
  have hcp2bar : brownKervaire (unimodularQuad !![(-1 : ℤ)] hSm1 hUm1) = 7 := by
    have hch : VanDerBlij.IsCharacteristic (!![(-1 : ℤ)]) ![1] := fun x => by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, neg_mul, one_mul, mul_one, mul_neg]
      rw [Int.neg_emod_two, Int.neg_emod_two, Int.mul_emod]; rcases (show x 0 % 2 = 0 ∨ x 0 % 2 = 1 by omega) with h | h <;> rw [h] <;> decide
    rw [brownKervaire_unimodularQuad_eq_characteristic hSm1 hUm1 hch]; decide
  exact ⟨by simpa using h1.1, by simpa using h1.2, by simpa using h2.1, by simpa using h2.2,
    by simpa using h3.1, by simpa using h3.2, brownKervaire_rp2QuadPlus, brownKervaire_rp2QuadMinus,
    brownKervaire_rp2ConnectedSum_eight, ⟨hS1, hU1, hcp2⟩, ⟨hSm1, hUm1, hcp2bar⟩⟩

end

end EverythingIsALie.Topology.ArfBrownKervaire
