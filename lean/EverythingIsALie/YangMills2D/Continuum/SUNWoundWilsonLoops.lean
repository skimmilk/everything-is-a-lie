/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Geometry.SUNMigdalWittenInstance

/-!
# All-`N` `SU(N)` Murnaghan–Nakayama Power-Sum Identities and Continuum Wound Wilson Loops

Establishes exact finite-`N` representation-theoretic and continuum Haar-integral formulas for
wound Wilson loops `Tr(U^k)` (`k = 2, 3`) on `CompactSU N`:

1. **Hook `(2, 1)` Partition, Exact Casimir, and Exact Weyl Dimensions:**
   exact closed-form `suNCasimir_hook21` and exact Weyl dimensions `suNWeylDimReal` for
   `(2)`, `(1, 1)`, `(3)`, `(2, 1)`, and `(1, 1, 1)`.
2. **Exact `CompactSU N` Murnaghan–Nakayama Power-Sum Character Identities:**
   - `suN_trace_sq_eq_sym2_sub_antisym2` (`N ≥ 3`): `Tr(U²) = χ_{(2)}(U) - χ_{(1,1)}(U)`.
   - `suN_trace_cube_eq_sym3_sub_hook21_add_antisym3` (`N ≥ 4`):
     `Tr(U³) = χ_{(3)}(U) - χ_{(2,1)}(U) + χ_{(1,1,1)}(U)`.
3. **Exact Continuum 2D `SU(N)` Wound Wilson Loop Haar Integrals:**
   `suN_wilsonLoop_wind2_trace` (`N ≥ 3`) and `suN_wilsonLoop_wind3_trace` (`N ≥ 4`).
-/

namespace EverythingIsALie.YangMills2D.SUN
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.CompactLie

open scoped BigOperators Topology Matrix
open MeasureTheory
open EverythingIsALie.Lie EverythingIsALie.YangMills2D.CompactGroup

noncomputable section

/-- Hook partition `(2, 1, 0, …, 0)` for `SU(N)` (`N ≥ 3`). -/
def hook21Part (N : ℕ) : Fin N → ℕ := fun i =>
  if i.1 = 0 then 2 else if i.1 = 1 then 1 else 0

def hook21DomPart {N : ℕ} (hN : 3 ≤ N) : SUNDomPart N where
  val := hook21Part N
  antitone a b hab := by unfold hook21Part; have hle := Fin.le_def.mp hab; split_ifs <;> omega
  last_zero _ := by unfold hook21Part; simp [show N - 1 ≠ 0 by omega, show N - 1 ≠ 1 by omega]

theorem suNCasimir_hook21 {N : ℕ} (hN : 3 ≤ N) :
    suNCasimir N (hook21Part N) = 3 * ((N : ℝ) ^ 2 - 3) / (2 * (N : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let f0 : Fin N := ⟨0, by omega⟩; let f1 : Fin N := ⟨1, by omega⟩
  have h01 : f0 ≠ f1 := fun h => by have := congrArg Fin.val h; simp [f0, f1] at this
  have hpair (g : Fin N → ℝ) (hz : ∀ i : Fin N, i ∉ ({f0, f1} : Finset (Fin N)) → g i = 0) :
      ∑ i : Fin N, g i = g f0 + g f1 := by
    rw [← Finset.sum_subset (Finset.subset_univ ({f0, f1} : Finset (Fin N))) (fun i _ hi => hz i hi), Finset.sum_pair h01]
  have hs1 : ∑ i : Fin N, (hook21Part N i : ℝ) = 3 := by
    rw [hpair _ fun i hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or, f0, f1] at hi; simp [hook21Part, hi.1, hi.2]]
    simp [hook21Part, f0, f1]; norm_num
  have hs2 : ∑ i : Fin N, (hook21Part N i : ℝ) * ((hook21Part N i : ℝ) + (N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) = 3 * (N : ℝ) := by
    rw [hpair _ fun i hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or, f0, f1] at hi; simp [hook21Part, hi.1, hi.2]]
    simp [hook21Part, f0, f1]; ring
  unfold suNCasimir; rw [hs1, hs2]; field_simp [hN0]

private lemma prod_Ico_add_one {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∏ r ∈ Finset.Ico a b, ((r : ℝ) + 1) / (r : ℝ) = (b : ℝ) / (a : ℝ) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : a ≤ b
    · rw [Finset.prod_Ico_succ_top h, ih h, Nat.cast_succ]
      have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hb0]
    · obtain rfl : a = b + 1 := by omega
      rw [Finset.Ico_self, Finset.prod_empty, div_self (by positivity)]

private lemma prod_Ico_add_two {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∏ r ∈ Finset.Ico a b, ((r : ℝ) + 2) / (r : ℝ) =
      ((b : ℝ) * ((b : ℝ) + 1)) / ((a : ℝ) * ((a : ℝ) + 1)) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : a ≤ b
    · rw [Finset.prod_Ico_succ_top h, ih h, Nat.cast_succ]
      have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hb0, ha0]; ring
    · obtain rfl : a = b + 1 := by omega
      rw [Finset.Ico_self, Finset.prod_empty, div_self (by positivity)]

private lemma prod_Ico_add_three {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∏ r ∈ Finset.Ico a b, ((r : ℝ) + 3) / (r : ℝ) =
      ((b : ℝ) * ((b : ℝ) + 1) * ((b : ℝ) + 2)) / ((a : ℝ) * ((a : ℝ) + 1) * ((a : ℝ) + 2)) := by
  induction b with
  | zero => omega
  | succ b ih =>
    by_cases h : a ≤ b
    · rw [Finset.prod_Ico_succ_top h, ih h, Nat.cast_succ]
      have hb0 : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have ha0 : (a : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hb0, ha0]; ring
    · obtain rfl : a = b + 1 := by omega
      rw [Finset.Ico_self, Finset.prod_empty, div_self (by positivity)]

private lemma fin_prod_ge_eq_Ico {N : ℕ} (c : ℕ) (f : ℕ → ℝ) :
    (∏ j : Fin N, if c ≤ j.1 then f j.1 else 1) = ∏ r ∈ Finset.Ico c N, f r := by
  rw [← Finset.prod_filter]
  refine Finset.prod_bij (fun (j : Fin N) _ => j.1)
    (fun j hj => Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hj).2, j.isLt⟩)
    (fun _ _ _ _ h => Fin.ext h)
    (fun r hr => ⟨⟨r, (Finset.mem_Ico.mp hr).2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hr).1⟩, rfl⟩)
    (fun _ _ => rfl)

private lemma prod_Ico_shift (k a b : ℕ) (f : ℕ → ℝ) :
    (∏ r ∈ Finset.Ico (a + k) (b + k), f (r - k)) = ∏ r ∈ Finset.Ico a b, f r :=
  Finset.prod_bij (fun r _ => r - k)
    (fun r hr => Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp hr; omega, by have := Finset.mem_Ico.mp hr; omega⟩)
    (fun r₁ h₁ r₂ h₂ heq => by have := Finset.mem_Ico.mp h₁; have := Finset.mem_Ico.mp h₂; omega)
    (fun r hr => ⟨r + k, Finset.mem_Ico.mpr ⟨by have := Finset.mem_Ico.mp hr; omega, by have := Finset.mem_Ico.mp hr; omega⟩, by omega⟩)
    (fun _ _ => rfl)

private lemma suNWeylDimReal_sym_eq_Ico {N : ℕ} (hN : 2 ≤ N) (k : ℕ) :
    suNWeylDimReal N (symPart N k) = ∏ r ∈ Finset.Ico 1 N, ((r : ℝ) + (k : ℝ)) / (r : ℝ) := by
  let f0 : Fin N := ⟨0, by omega⟩
  unfold suNWeylDimReal
  rw [Finset.prod_eq_single f0 _ (fun h => absurd (Finset.mem_univ _) h)]
  · rw [← fin_prod_ge_eq_Ico 1 (fun r => ((r : ℝ) + (k : ℝ)) / (r : ℝ))]
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : 1 ≤ j.1
    · rw [if_pos (show f0 < j from Fin.lt_def.mpr (by dsimp [f0]; omega)), if_pos hj]
      simp [symPart, f0, show j.1 ≠ 0 by omega]; ring
    · rw [if_neg (show ¬(f0 < j) from fun h => by have := Fin.lt_def.mp h; dsimp [f0] at this; omega), if_neg hj]
  · intro i _ hi
    refine Finset.prod_eq_one fun j _ => ?_
    split_ifs with hij
    · have hi0 : i.1 ≠ 0 := fun h => hi (Fin.ext h)
      have hj0 : j.1 ≠ 0 := by have : i.1 < j.1 := hij; omega
      have hne : (j.1 : ℝ) - (i.1 : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr (Nat.cast_lt (α := ℝ).mpr hij))
      simp [symPart, hi0, hj0, div_self hne]
    · rfl

theorem suNWeylDimReal_sym2 {N : ℕ} (hN : 2 ≤ N) :
    suNWeylDimReal N (symPart N 2) = (N : ℝ) * ((N : ℝ) + 1) / 2 := by
  rw [suNWeylDimReal_sym_eq_Ico hN 2]; norm_num [prod_Ico_add_two le_rfl (by omega : 1 ≤ N)]

theorem suNWeylDimReal_sym3 {N : ℕ} (hN : 2 ≤ N) :
    suNWeylDimReal N (symPart N 3) = (N : ℝ) * ((N : ℝ) + 1) * ((N : ℝ) + 2) / 6 := by
  rw [suNWeylDimReal_sym_eq_Ico hN 3]; norm_num [prod_Ico_add_three le_rfl (by omega : 1 ≤ N)]

private lemma suNWeylDimReal_antisym_row {N k a : ℕ} (hk : k ≤ N) (ha : a < k) :
    (∏ j : Fin N, if (⟨a, by omega⟩ : Fin N) < j then
        (((antisymPart N k ⟨a, by omega⟩ : ℝ) - (antisymPart N k j : ℝ)) + ((j.1 : ℝ) - (a : ℝ))) / ((j.1 : ℝ) - (a : ℝ))
      else 1) = ((N : ℝ) - (a : ℝ)) / ((k : ℝ) - (a : ℝ)) := by
  have h1 : (∏ j : Fin N, if (⟨a, by omega⟩ : Fin N) < j then
        (((antisymPart N k ⟨a, by omega⟩ : ℝ) - (antisymPart N k j : ℝ)) + ((j.1 : ℝ) - (a : ℝ))) / ((j.1 : ℝ) - (a : ℝ))
      else 1) =
      ∏ j : Fin N, if k ≤ j.1 then (((j.1 - a : ℕ) : ℝ) + 1) / ((j.1 - a : ℕ) : ℝ) else 1 := by
    refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hjk : k ≤ j.1
    · rw [if_pos (show (⟨a, by omega⟩ : Fin N) < j from Fin.lt_def.mpr (by dsimp; omega)), if_pos hjk,
        Nat.cast_sub (by omega : a ≤ j.1)]
      simp [antisymPart, ha, show ¬(j.1 < k) by omega]; ring
    · rw [if_neg hjk]; split_ifs with hlt
      · have hne : (j.1 : ℝ) - (a : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr (Nat.cast_lt (α := ℝ).mpr hlt))
        simp [antisymPart, ha, show j.1 < k by omega, div_self hne]
      · rfl
  rw [h1, fin_prod_ge_eq_Ico k (fun r => (((r - a : ℕ) : ℝ) + 1) / ((r - a : ℕ) : ℝ)),
    show Finset.Ico k N = Finset.Ico ((k - a) + a) ((N - a) + a) by congr 1 <;> omega,
    prod_Ico_shift a (k - a) (N - a) (fun r => ((r : ℝ) + 1) / (r : ℝ)),
    prod_Ico_add_one (by omega) (by omega), Nat.cast_sub (by omega : a ≤ N), Nat.cast_sub (by omega : a ≤ k)]

theorem suNWeylDimReal_antisym2 {N : ℕ} (hN : 2 ≤ N) :
    suNWeylDimReal N (antisymPart N 2) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  let f0 : Fin N := ⟨0, by omega⟩; let f1 : Fin N := ⟨1, by omega⟩
  have h01 : f0 ≠ f1 := fun h => by have := congrArg Fin.val h; simp [f0, f1] at this
  unfold suNWeylDimReal
  rw [← Finset.prod_subset (Finset.subset_univ ({f0, f1} : Finset (Fin N))) (fun i _ hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or, f0, f1] at hi
      refine Finset.prod_eq_one fun j _ => ?_
      split_ifs with hij
      · have hne : (j.1 : ℝ) - (i.1 : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr (Nat.cast_lt (α := ℝ).mpr hij))
        simp [antisymPart, show ¬(i.1 < 2) by omega, show ¬(j.1 < 2) by have : i.1 < j.1 := hij; omega, div_self hne]
      · rfl),
    Finset.prod_pair h01]
  have hr0 := suNWeylDimReal_antisym_row (N := N) (k := 2) (a := 0) hN (by omega)
  have hr1 := suNWeylDimReal_antisym_row (N := N) (k := 2) (a := 1) hN (by omega)
  change (∏ j : Fin N, if (⟨0, by omega⟩ : Fin N) < j then _ else 1) *
    (∏ j : Fin N, if (⟨1, by omega⟩ : Fin N) < j then _ else 1) = _
  rw [hr0, hr1]; norm_num; ring

theorem suNWeylDimReal_antisym3 {N : ℕ} (hN : 3 ≤ N) :
    suNWeylDimReal N (antisymPart N 3) = (N : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) - 2) / 6 := by
  let f0 : Fin N := ⟨0, by omega⟩; let f1 : Fin N := ⟨1, by omega⟩; let f2 : Fin N := ⟨2, by omega⟩
  have h01 : f0 ≠ f1 := fun h => by have := congrArg Fin.val h; simp [f0, f1] at this
  have h02 : f0 ≠ f2 := fun h => by have := congrArg Fin.val h; simp [f0, f2] at this
  have h12 : f1 ≠ f2 := fun h => by have := congrArg Fin.val h; simp [f1, f2] at this
  unfold suNWeylDimReal
  rw [← Finset.prod_subset (Finset.subset_univ ({f0, f1, f2} : Finset (Fin N))) (fun i _ hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or, f0, f1, f2] at hi
      refine Finset.prod_eq_one fun j _ => ?_
      split_ifs with hij
      · have hne : (j.1 : ℝ) - (i.1 : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr (Nat.cast_lt (α := ℝ).mpr hij))
        simp [antisymPart, show ¬(i.1 < 3) by omega, show ¬(j.1 < 3) by have : i.1 < j.1 := hij; omega, div_self hne]
      · rfl),
    Finset.prod_insert (by simp [h01, h02]), Finset.prod_pair h12]
  have hr0 := suNWeylDimReal_antisym_row (N := N) (k := 3) (a := 0) hN (by omega)
  have hr1 := suNWeylDimReal_antisym_row (N := N) (k := 3) (a := 1) hN (by omega)
  have hr2 := suNWeylDimReal_antisym_row (N := N) (k := 3) (a := 2) hN (by omega)
  change (∏ j : Fin N, if (⟨0, by omega⟩ : Fin N) < j then _ else 1) *
    ((∏ j : Fin N, if (⟨1, by omega⟩ : Fin N) < j then _ else 1) *
      (∏ j : Fin N, if (⟨2, by omega⟩ : Fin N) < j then _ else 1)) = _
  rw [hr0, hr1, hr2]; norm_num; ring

theorem suNWeylDimReal_hook21 {N : ℕ} (hN : 3 ≤ N) :
    suNWeylDimReal N (hook21Part N) = (N : ℝ) * ((N : ℝ) ^ 2 - 1) / 3 := by
  let f0 : Fin N := ⟨0, by omega⟩; let f1 : Fin N := ⟨1, by omega⟩
  have h01 : f0 ≠ f1 := fun h => by have := congrArg Fin.val h; simp [f0, f1] at this
  unfold suNWeylDimReal
  rw [← Finset.prod_subset (Finset.subset_univ ({f0, f1} : Finset (Fin N))) (fun i _ hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or, f0, f1] at hi
      refine Finset.prod_eq_one fun j _ => ?_
      split_ifs with hij
      · have hne : (j.1 : ℝ) - (i.1 : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr (Nat.cast_lt (α := ℝ).mpr hij))
        simp [hook21Part, hi.1, hi.2, show j.1 ≠ 0 by have : i.1 < j.1 := hij; omega,
          show j.1 ≠ 1 by have : i.1 < j.1 := hij; omega, div_self hne]
      · rfl),
    Finset.prod_pair h01]
  have hr0 : (∏ j : Fin N, if f0 < j then
      (((hook21Part N f0 : ℝ) - (hook21Part N j : ℝ)) + ((j.1 : ℝ) - (f0.1 : ℝ))) / ((j.1 : ℝ) - (f0.1 : ℝ)) else 1) =
      (N : ℝ) * ((N : ℝ) + 1) / 3 := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ f1)]
    have h01_val : (if f0 < f1 then
        (((hook21Part N f0 : ℝ) - (hook21Part N f1 : ℝ)) + ((f1.1 : ℝ) - (f0.1 : ℝ))) / ((f1.1 : ℝ) - (f0.1 : ℝ)) else 1) = 2 := by
      rw [if_pos (show f0 < f1 from Fin.lt_def.mpr (by simp [f0, f1]))]; simp [hook21Part, f0, f1]
    have hrest : (∏ j ∈ Finset.univ.erase f1, if f0 < j then
        (((hook21Part N f0 : ℝ) - (hook21Part N j : ℝ)) + ((j.1 : ℝ) - (f0.1 : ℝ))) / ((j.1 : ℝ) - (f0.1 : ℝ)) else 1) =
        ∏ j : Fin N, if 2 ≤ j.1 then ((j.1 : ℝ) + 2) / (j.1 : ℝ) else 1 := by
      rw [← Finset.mul_prod_erase Finset.univ (fun j : Fin N => if 2 ≤ j.1 then ((j.1 : ℝ) + 2) / (j.1 : ℝ) else 1) (Finset.mem_univ f1),
        if_neg (show ¬(2 ≤ f1.1) by simp [f1]), one_mul]
      refine Finset.prod_congr rfl fun j hj => ?_
      have hjne1 : j.1 ≠ 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext (by simpa [f1] using h))
      by_cases hj2 : 2 ≤ j.1
      · rw [if_pos (show f0 < j from Fin.lt_def.mpr (by dsimp [f0]; omega)), if_pos hj2]
        simp [hook21Part, f0, show j.1 ≠ 0 by omega, hjne1]; ring
      · rw [if_neg (show ¬(f0 < j) from fun h => by have := Fin.lt_def.mp h; dsimp [f0] at this; omega), if_neg hj2]
    rw [h01_val, hrest, fin_prod_ge_eq_Ico 2 (fun r => ((r : ℝ) + 2) / (r : ℝ)),
      prod_Ico_add_two (by omega) (by omega)]; norm_num; ring
  have hr1 : (∏ j : Fin N, if f1 < j then
      (((hook21Part N f1 : ℝ) - (hook21Part N j : ℝ)) + ((j.1 : ℝ) - (f1.1 : ℝ))) / ((j.1 : ℝ) - (f1.1 : ℝ)) else 1) =
      (N : ℝ) - 1 := by
    have h1 : (∏ j : Fin N, if f1 < j then
        (((hook21Part N f1 : ℝ) - (hook21Part N j : ℝ)) + ((j.1 : ℝ) - (f1.1 : ℝ))) / ((j.1 : ℝ) - (f1.1 : ℝ)) else 1) =
        ∏ j : Fin N, if 2 ≤ j.1 then (((j.1 - 1 : ℕ) : ℝ) + 1) / ((j.1 - 1 : ℕ) : ℝ) else 1 := by
      refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj2 : 2 ≤ j.1
      · rw [if_pos (show f1 < j from Fin.lt_def.mpr (by dsimp [f1]; omega)), if_pos hj2,
          Nat.cast_sub (by omega : 1 ≤ j.1), Nat.cast_one]
        simp [hook21Part, f1, show j.1 ≠ 0 by omega, show j.1 ≠ 1 by omega]
      · rw [if_neg (show ¬(f1 < j) from fun h => by have := Fin.lt_def.mp h; dsimp [f1] at this; omega), if_neg hj2]
    rw [h1, fin_prod_ge_eq_Ico 2 (fun r => (((r - 1 : ℕ) : ℝ) + 1) / ((r - 1 : ℕ) : ℝ)),
      show Finset.Ico 2 N = Finset.Ico (1 + 1) ((N - 1) + 1) by congr 1; omega,
      prod_Ico_shift 1 1 (N - 1) (fun r => ((r : ℝ) + 1) / (r : ℝ)),
      prod_Ico_add_one le_rfl (by omega), Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one, div_one]
  rw [hr0, hr1]; ring

/-! ### 2. Exact `CompactSU N` Murnaghan–Nakayama Character Identities and Wound Wilson Loops -/

private lemma suNWeylAlt_mul_powerSum (N m : ℕ) (s : Fin N → ℕ) (θ : Fin (N - 1) → ℝ) :
    suNWeylAlt N s θ * (∑ i : Fin N, suNTorusDiag N θ i ^ m) =
      ∑ k : Fin N, suNWeylAlt N (Function.update s k (s k + m)) θ := by
  unfold suNWeylAlt
  rw [Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ => ?_
  rw [mul_assoc, Finset.mul_sum, ← Fintype.sum_equiv σ.symm _ _ fun _ => rfl, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (σ.symm k)),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (σ.symm k))]
  have hprod : ∏ i ∈ Finset.univ.erase (σ.symm k),
      Complex.exp (((s (σ i) : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I) =
      ∏ i ∈ Finset.univ.erase (σ.symm k),
        Complex.exp (((Function.update s k (s k + m) (σ i) : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I) :=
    Finset.prod_congr rfl fun i hi => by
      rw [Function.update_of_ne fun heq => (Finset.mem_erase.mp hi).1 (by rw [← heq, Equiv.symm_apply_apply])]
  have hdiag : suNTorusDiag N θ (σ.symm k) ^ m =
      Complex.exp (((m : ℤ) : ℂ) * (suNAngle N θ (σ.symm k) : ℂ) * Complex.I) := by
    change (Complex.exp (((1 : ℤ) : ℂ) * (suNAngle N θ (σ.symm k) : ℂ) * Complex.I)) ^ m = _
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hexp : Complex.exp (((s k : ℤ) : ℂ) * (suNAngle N θ (σ.symm k) : ℂ) * Complex.I) *
      Complex.exp (((m : ℤ) : ℂ) * (suNAngle N θ (σ.symm k) : ℂ) * Complex.I) =
      Complex.exp ((((s k + m : ℕ) : ℤ) : ℂ) * (suNAngle N θ (σ.symm k) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  rw [Equiv.apply_symm_apply, Function.update_self, hprod, hdiag]
  linear_combination (∏ i ∈ Finset.univ.erase (σ.symm k),
    Complex.exp (((Function.update s k (s k + m) (σ i) : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I)) * hexp

private lemma suNWeylAlt_comp_perm (N : ℕ) (s : Fin N → ℕ) (π : Equiv.Perm (Fin N)) (θ : Fin (N - 1) → ℝ) :
    suNWeylAlt N (s ∘ π) θ = ((Equiv.Perm.sign π : ℤ) : ℂ) * suNWeylAlt N s θ := by
  unfold suNWeylAlt
  rw [Finset.mul_sum]; symm
  rw [← Fintype.sum_equiv (Equiv.mulLeft π) _ _ fun _ => rfl]
  refine Finset.sum_congr rfl fun σ _ => ?_
  have hsign : ((Equiv.Perm.sign (π * σ) : ℤ) : ℂ) = ((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign σ : ℤ) : ℂ) := by
    rw [map_mul, Units.val_mul, Int.cast_mul]
  have hinv : ((Equiv.Perm.sign π : ℤ) : ℂ) * ((Equiv.Perm.sign π : ℤ) : ℂ) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with h | h <;> simp [h]
  change ((Equiv.Perm.sign π : ℤ) : ℂ) * (((Equiv.Perm.sign (π * σ) : ℤ) : ℂ) *
      ∏ i : Fin N, Complex.exp (((s (π (σ i)) : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I)) =
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin N, Complex.exp (((s (π (σ i)) : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I)
  rw [hsign]
  linear_combination (∏ i : Fin N, Complex.exp (((s (π (σ i)) : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I)) *
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * hinv

private lemma compactSUN_classFn_eq_zero_of_weylDenom_mul {N : ℕ} (hN : 2 ≤ N)
    {G : CompactSU N → ℂ} (hcont : Continuous G) (hconj : ∀ V U, G (V * U * V⁻¹) = G U)
    (h0 : ∀ θ : Fin (N - 1) → ℝ, suNWeylDenom N θ * G (suNTorus N θ) = 0) (U : CompactSU N) :
    G U = 0 := by
  have hnorm_cont : Continuous (fun X : CompactSU N => ‖G X‖ ^ 2) := (continuous_norm.comp hcont).pow 2
  have hnorm_int : Integrable (fun X : CompactSU N => ‖G X‖ ^ 2) (suNHaarMeasure N) :=
    hnorm_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hweyl : ∫ X : CompactSU N, ((‖G X‖ ^ 2 : ℝ) : ℂ) ∂(suNHaarMeasure N) = 0 := by
    rw [compactSUN_haar_weyl_integration hN (fun X => ((‖G X‖ ^ 2 : ℝ) : ℂ))
      (Complex.continuous_ofReal.comp hnorm_cont) (fun V X => by rw [hconj V X])]
    unfold suNWeylIntegral suNWeylDensity
    have hzero : (fun θ : Fin (N - 1) → ℝ => ((‖G (suNTorus N θ)‖ ^ 2 : ℝ) : ℂ) * ((‖suNWeylDenom N θ‖ ^ 2 : ℝ) : ℂ)) =
        fun _ => 0 := funext fun θ => by
      have hmul : ‖G (suNTorus N θ)‖ ^ 2 * ‖suNWeylDenom N θ‖ ^ 2 = 0 := by
        calc ‖G (suNTorus N θ)‖ ^ 2 * ‖suNWeylDenom N θ‖ ^ 2
            = ‖suNWeylDenom N θ * G (suNTorus N θ)‖ ^ 2 := by rw [norm_mul, mul_pow, mul_comm]
          _ = 0 := by rw [h0 θ, norm_zero, zero_pow two_ne_zero]
      rw [← Complex.ofReal_mul, hmul, Complex.ofReal_zero]
    rw [hzero, torusIntegral_zero_fun, mul_zero]
  have hreal : ∫ X : CompactSU N, ‖G X‖ ^ 2 ∂(suNHaarMeasure N) = 0 :=
    Complex.ofReal_injective ((Complex.ofRealCLM.integral_comp_comm hnorm_int).symm.trans hweyl)
  have hae : (fun X : CompactSU N => ‖G X‖ ^ 2) =ᵐ[suNHaarMeasure N] 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hnorm_int).mp hreal
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (congrFun (Measure.eq_of_ae_eq hae hnorm_cont continuous_const) U))

private lemma continuous_compactSUN_pow_trace (N m : ℕ) :
    Continuous (fun U : CompactSU N => (U.1 ^ m).trace) := by
  have hpow : Continuous (fun U : CompactSU N => U.1 ^ m) := by
    induction m with
    | zero => simpa using (continuous_const : Continuous fun _ : CompactSU N => (1 : Matrix (Fin N) (Fin N) ℂ))
    | succ m ih => simpa only [pow_succ, Function.comp_def] using continuous_mul.comp (ih.prodMk continuous_subtype_val)
  exact continuous_finsetSum _ fun i _ =>
    (continuous_apply i).comp ((continuous_apply i : Continuous fun M : Matrix (Fin N) (Fin N) ℂ => M i).comp hpow)

private lemma compactSUN_pow_trace_conj (N m : ℕ) (V U : CompactSU N) :
    ((V * U * V⁻¹).1 ^ m).trace = (U.1 ^ m).trace := by
  have hpow : (V * U * V⁻¹).1 ^ m = V.1 * U.1 ^ m * V⁻¹.1 := by
    induction m with
    | zero =>
      have hVV : V.1 * V⁻¹.1 = 1 := V.2.1.2
      simp [hVV]
    | succ m ih =>
      rw [pow_succ, ih, pow_succ]
      change V.1 * U.1 ^ m * V⁻¹.1 * (V.1 * U.1 * V⁻¹.1) = _
      have hV'V : V⁻¹.1 * V.1 = 1 := V.2.1.1
      calc V.1 * U.1 ^ m * V⁻¹.1 * (V.1 * U.1 * V⁻¹.1)
          = V.1 * U.1 ^ m * (V⁻¹.1 * V.1) * U.1 * V⁻¹.1 := by simp only [Matrix.mul_assoc]
        _ = V.1 * (U.1 ^ m * U.1) * V⁻¹.1 := by rw [hV'V, Matrix.mul_one]; simp only [Matrix.mul_assoc]
  rw [hpow, Matrix.trace_mul_comm, ← Matrix.mul_assoc, show V⁻¹.1 * V.1 = 1 from V.2.1.1, Matrix.one_mul]

private lemma suNTorus_pow_trace (N m : ℕ) (θ : Fin (N - 1) → ℝ) :
    ((suNTorus N θ).1 ^ m).trace = ∑ i : Fin N, suNTorusDiag N θ i ^ m := by
  have hdiag : (suNTorus N θ).1 ^ m = Matrix.diagonal (fun i : Fin N => suNTorusDiag N θ i ^ m) := by
    induction m with
    | zero => simp [Matrix.diagonal_one]
    | succ m ih =>
      rw [pow_succ, ih]; change Matrix.diagonal _ * Matrix.diagonal _ = _
      rw [Matrix.diagonal_mul_diagonal]; rfl
  rw [hdiag, Matrix.trace_diagonal]

/-- **Exact `SU(N)` Adams / Murnaghan–Nakayama Character Identity for Winding 2 (`N ≥ 3`):**
`Tr(U²) = χ_{Sym²}(U) - χ_{Λ²}(U)` for every `U : CompactSU N`. -/
theorem suN_trace_sq_eq_sym2_sub_antisym2 {N : ℕ} (hN : 3 ≤ N) (U : CompactSU N) :
    (U.1 ^ 2).trace =
      (suNYM2DSystem N (by omega)).char (symDomPart (by omega) 2) U -
      (suNYM2DSystem N (by omega)).char (antisymDomPart (k := 2) (by omega)) U := by
  let S := suNYM2DSystem N (by omega)
  refine sub_eq_zero.mp (compactSUN_classFn_eq_zero_of_weylDenom_mul (by omega)
    ((continuous_compactSUN_pow_trace N 2).sub ((S.char_cont _).sub (S.char_cont _)))
    (fun V X => by dsimp only [Pi.sub_apply]; simp only [compactSUN_pow_trace_conj, S.char_conj]) (fun θ => ?_) U)
  dsimp only [Pi.sub_apply]
  have hchar (lam : SUNDomPart N) :
      S.char lam (suNTorus N θ) = suNSchurClassFn N (by omega) lam.val (suNTorus N θ) :=
    (suNSchurClassFn_eq_irrep_char (by omega) lam.val (lam.dom (by omega)) (suNTorus N θ)).symm
  rw [mul_sub, mul_sub, hchar, hchar, suNWeylDenom_mul_suNSchurClassFn, suNWeylDenom_mul_suNSchurClassFn,
    suNTorus_pow_trace, suNWeylDenom, suNWeylAlt_mul_powerSum]
  let f0 : Fin N := ⟨0, by omega⟩; let f1 : Fin N := ⟨1, by omega⟩
  have h01 : f0 ≠ f1 := fun h => by have := congrArg Fin.val h; simp [f0, f1] at this
  rw [← Finset.sum_subset (Finset.subset_univ ({f0, f1} : Finset (Fin N))) (fun k _ hnot => by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or, f0, f1] at hnot
      exact suNWeylAlt_eq_zero_of_eq (j := ⟨k.1 - 2, by omega⟩) (k := k)
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        (by simp [Fin.ext_iff, suNRho, show k.1 - 2 ≠ k.1 by omega]; omega) θ),
    Finset.sum_pair h01]
  have h0 : suNWeylAlt N (Function.update (suNRho N) f0 (suNRho N f0 + 2)) θ =
      suNWeylAlt N (fun i => symPart N 2 i + (N - 1 - i.1)) θ := by
    congr 1; ext i; simp [Function.update_apply, Fin.ext_iff, suNRho, symPart, f0]; split_ifs <;> omega
  have h1 : suNWeylAlt N (Function.update (suNRho N) f1 (suNRho N f1 + 2)) θ =
      -suNWeylAlt N (fun i => antisymPart N 2 i + (N - 1 - i.1)) θ := by
    have hcomp : Function.update (suNRho N) f1 (suNRho N f1 + 2) =
        (fun i => antisymPart N 2 i + (N - 1 - i.1)) ∘ Equiv.swap f0 f1 := by
      ext i; simp only [Function.comp_apply, Equiv.swap_apply_def, Function.update_apply, suNRho, antisymPart]
      split_ifs <;> (simp_all [Fin.ext_iff, f0, f1]; try omega)
    rw [hcomp, suNWeylAlt_comp_perm, Equiv.Perm.sign_swap h01]; simp
  rw [h0, h1]; dsimp only [symDomPart, antisymDomPart]; ring

/-- **Exact `SU(N)` Murnaghan–Nakayama Character Identity for Winding 3 (`N ≥ 4`):**
`Tr(U³) = χ_{(3)}(U) - χ_{(2,1)}(U) + χ_{(1,1,1)}(U)` for every `U : CompactSU N`. -/
theorem suN_trace_cube_eq_sym3_sub_hook21_add_antisym3 {N : ℕ} (hN : 4 ≤ N) (U : CompactSU N) :
    (U.1 ^ 3).trace =
      (suNYM2DSystem N (by omega)).char (symDomPart (by omega) 3) U -
      (suNYM2DSystem N (by omega)).char (hook21DomPart (by omega)) U +
      (suNYM2DSystem N (by omega)).char (antisymDomPart (k := 3) (by omega)) U := by
  let S := suNYM2DSystem N (by omega)
  refine sub_eq_zero.mp (compactSUN_classFn_eq_zero_of_weylDenom_mul (by omega)
    ((continuous_compactSUN_pow_trace N 3).sub (((S.char_cont _).sub (S.char_cont _)).add (S.char_cont _)))
    (fun V X => by dsimp only [Pi.sub_apply, Pi.add_apply]; simp only [compactSUN_pow_trace_conj, S.char_conj]) (fun θ => ?_) U)
  dsimp only [Pi.sub_apply, Pi.add_apply]
  have hchar (lam : SUNDomPart N) :
      S.char lam (suNTorus N θ) = suNSchurClassFn N (by omega) lam.val (suNTorus N θ) :=
    (suNSchurClassFn_eq_irrep_char (by omega) lam.val (lam.dom (by omega)) (suNTorus N θ)).symm
  rw [mul_sub, mul_add, mul_sub, hchar, hchar, hchar,
    suNWeylDenom_mul_suNSchurClassFn, suNWeylDenom_mul_suNSchurClassFn, suNWeylDenom_mul_suNSchurClassFn,
    suNTorus_pow_trace, suNWeylDenom, suNWeylAlt_mul_powerSum]
  let f0 : Fin N := ⟨0, by omega⟩; let f1 : Fin N := ⟨1, by omega⟩; let f2 : Fin N := ⟨2, by omega⟩
  have h01 : f0 ≠ f1 := fun h => by have := congrArg Fin.val h; simp [f0, f1] at this
  have h02 : f0 ≠ f2 := fun h => by have := congrArg Fin.val h; simp [f0, f2] at this
  have h12 : f1 ≠ f2 := fun h => by have := congrArg Fin.val h; simp [f1, f2] at this
  rw [← Finset.sum_subset (Finset.subset_univ ({f0, f1, f2} : Finset (Fin N))) (fun k _ hnot => by
      simp only [Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff, not_or, f0, f1, f2] at hnot
      exact suNWeylAlt_eq_zero_of_eq (j := ⟨k.1 - 3, by omega⟩) (k := k)
        (fun h => by have := congrArg Fin.val h; dsimp at this; omega)
        (by simp [Fin.ext_iff, suNRho, show k.1 - 3 ≠ k.1 by omega]; omega) θ),
    Finset.sum_insert (by simp [h01, h02]), Finset.sum_pair h12]
  have h0 : suNWeylAlt N (Function.update (suNRho N) f0 (suNRho N f0 + 3)) θ =
      suNWeylAlt N (fun i => symPart N 3 i + (N - 1 - i.1)) θ := by
    congr 1; ext i; simp [Function.update_apply, Fin.ext_iff, suNRho, symPart, f0]; split_ifs <;> omega
  have h1 : suNWeylAlt N (Function.update (suNRho N) f1 (suNRho N f1 + 3)) θ =
      -suNWeylAlt N (fun i => hook21Part N i + (N - 1 - i.1)) θ := by
    have hcomp : Function.update (suNRho N) f1 (suNRho N f1 + 3) =
        (fun i => hook21Part N i + (N - 1 - i.1)) ∘ Equiv.swap f0 f1 := by
      ext i; simp only [Function.comp_apply, Equiv.swap_apply_def, Function.update_apply, suNRho, hook21Part]
      split_ifs <;> (simp_all [Fin.ext_iff, f0, f1]; try omega)
    rw [hcomp, suNWeylAlt_comp_perm, Equiv.Perm.sign_swap h01]; simp
  have h2 : suNWeylAlt N (Function.update (suNRho N) f2 (suNRho N f2 + 3)) θ =
      suNWeylAlt N (fun i => antisymPart N 3 i + (N - 1 - i.1)) θ := by
    let π : Equiv.Perm (Fin N) := Equiv.swap f0 f1 * Equiv.swap f1 f2
    have hcomp : Function.update (suNRho N) f2 (suNRho N f2 + 3) =
        (fun i => antisymPart N 3 i + (N - 1 - i.1)) ∘ π := by
      ext i; simp only [Function.comp_apply, π, Equiv.Perm.coe_mul, Equiv.swap_apply_def,
        Function.update_apply, suNRho, antisymPart]
      split_ifs <;> (simp_all [Fin.ext_iff, f0, f1, f2]; try omega)
    rw [hcomp, suNWeylAlt_comp_perm]
    have hsign : Equiv.Perm.sign π = 1 := by
      dsimp only [π]; rw [map_mul, Equiv.Perm.sign_swap h01, Equiv.Perm.sign_swap h12]; simp
    rw [hsign]; simp
  rw [h0, h1, h2]; dsimp only [symDomPart, hook21DomPart, antisymDomPart]; ring

/-- Exact continuum 2D `SU(N)` winding-2 Wilson loop expectation (`N ≥ 3`). -/
theorem suN_wilsonLoop_wind2_trace {N : ℕ} (hN : 3 ≤ N) {A : ℝ} (hA : 0 < A) :
    ∫ U : CompactSU N, heatKernelG (suNYM2DSystem N (by omega)) A U * star (U.1 ^ 2).trace ∂(suNHaarMeasure N) =
      (suNWeylDimReal N (symPart N 2) : ℂ) * (Real.exp (-A * suNCasimir N (symPart N 2)) : ℂ) -
      (suNWeylDimReal N (antisymPart N 2) : ℂ) * (Real.exp (-A * suNCasimir N (antisymPart N 2)) : ℂ) := by
  let S := suNYM2DSystem N (by omega)
  have hint (lam : SUNDomPart N) :
      Integrable (fun U : CompactSU N => heatKernelG S A U * star (S.char lam U)) (suNHaarMeasure N) :=
    ((continuous_heatKernelG S hA).mul (continuous_star.comp (S.char_cont lam))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfun : (fun U : CompactSU N => heatKernelG S A U * star (U.1 ^ 2).trace) =
      fun U => heatKernelG S A U * star (S.char (symDomPart (by omega) 2) U) -
        heatKernelG S A U * star (S.char (antisymDomPart (k := 2) (by omega)) U) := funext fun U => by
    rw [suN_trace_sq_eq_sym2_sub_antisym2 hN U, star_sub, mul_sub]
  rw [hfun, integral_sub (hint _) (hint _), suN_wilsonLoop_area_law (by omega) hA, suN_wilsonLoop_area_law (by omega) hA]
  rfl

/-- Exact continuum 2D `SU(N)` winding-3 Wilson loop expectation (`N ≥ 4`). -/
theorem suN_wilsonLoop_wind3_trace {N : ℕ} (hN : 4 ≤ N) {A : ℝ} (hA : 0 < A) :
    ∫ U : CompactSU N, heatKernelG (suNYM2DSystem N (by omega)) A U * star (U.1 ^ 3).trace ∂(suNHaarMeasure N) =
      (suNWeylDimReal N (symPart N 3) : ℂ) * (Real.exp (-A * suNCasimir N (symPart N 3)) : ℂ) -
      (suNWeylDimReal N (hook21Part N) : ℂ) * (Real.exp (-A * suNCasimir N (hook21Part N)) : ℂ) +
      (suNWeylDimReal N (antisymPart N 3) : ℂ) * (Real.exp (-A * suNCasimir N (antisymPart N 3)) : ℂ) := by
  let S := suNYM2DSystem N (by omega)
  have hint (lam : SUNDomPart N) :
      Integrable (fun U : CompactSU N => heatKernelG S A U * star (S.char lam U)) (suNHaarMeasure N) :=
    ((continuous_heatKernelG S hA).mul (continuous_star.comp (S.char_cont lam))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hfun : (fun U : CompactSU N => heatKernelG S A U * star (U.1 ^ 3).trace) =
      fun U => (heatKernelG S A U * star (S.char (symDomPart (by omega) 3) U) -
        heatKernelG S A U * star (S.char (hook21DomPart (by omega)) U)) +
        heatKernelG S A U * star (S.char (antisymDomPart (k := 3) (by omega)) U) := funext fun U => by
    rw [suN_trace_cube_eq_sym3_sub_hook21_add_antisym3 hN U, star_add, star_sub, mul_add, mul_sub]
  have hsub : Integrable (fun U : CompactSU N =>
      heatKernelG S A U * star (S.char (symDomPart (by omega) 3) U) -
      heatKernelG S A U * star (S.char (hook21DomPart (by omega)) U)) (suNHaarMeasure N) :=
    (hint _).sub (hint _)
  rw [hfun, integral_add hsub (hint _), integral_sub (hint _) (hint _),
    suN_wilsonLoop_area_law (by omega) hA, suN_wilsonLoop_area_law (by omega) hA, suN_wilsonLoop_area_law (by omega) hA]
  rfl


end
end EverythingIsALie.YangMills2D.SUN
