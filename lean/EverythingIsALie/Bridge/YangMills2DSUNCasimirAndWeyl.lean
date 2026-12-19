/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Instances.Nat

/-!
# All-`N` `SU(N)` Dominant Partitions, Exact Quadratic Casimir, Casimir Scaling, and Weyl Dimension Bounds

Establishes the spectral and combinatorial foundations of 2D continuum `SU(N)` Yang–Mills theory
for every `N ≥ 2`:

1. **Dominant `SU(N)` partitions `SUNDomPart N` (`Antitone lam ∧ lam (N - 1) = 0`)** matching the
   partition convention of `CompactSUNGroupIrreps`, together with the standard fundamental,
   adjoint, `k`-antisymmetric, and `k`-symmetric partitions.
2. **Exact quadratic Casimir `suNCasimir N lam`:**
   variance-plus-linear decomposition, universal `N`-independent quadratic lower bound
   `suNCasimir N lam ≥ (lam 0)² / 4`, exact closed-form evaluations on `0`, `fundPart`, `adjPart`,
   `antisymPart`, and `symPart`, and the strict mass-gap minimum
   `suNCasimir N lam ≥ (N² - 1) / (2 N) > 0` for every `lam ≠ 0`.
3. **Exact Weyl dimension `suNWeylDimReal N lam` and shell box-counting:**
   bounds `1 ≤ suNWeylDimReal N lam ≤ (1 + lam 0)^{N(N - 1)/2}`, exact evaluations on `0` and
   `fundPart`, and shell cardinality bound `#{lam | lam 0 = m} ≤ (m + 1)^{N - 1}`.
-/

namespace EverythingIsALie.Bridge.YangMills2DSUN

open scoped BigOperators

noncomputable section

/-! ### 1. Dominant `SU(N)` Partitions and Standard Representations -/

/-- Dominant `SU(N)` partition `lam : Fin N → ℕ` with `Antitone lam` and `lam (N - 1) = 0`. -/
@[ext]
structure SUNDomPart (N : ℕ) where
  val : Fin N → ℕ
  antitone : Antitone val
  last_zero : ∀ h : 0 < N, val ⟨N - 1, Nat.sub_lt h Nat.zero_lt_one⟩ = 0

instance (N : ℕ) : Zero (SUNDomPart N) :=
  ⟨⟨0, fun _ _ _ => le_rfl, fun _ => rfl⟩⟩

instance (N : ℕ) : Countable (SUNDomPart N) :=
  Function.Injective.countable fun _ _ h => SUNDomPart.ext h

@[simp] lemma SUNDomPart.zero_val (N : ℕ) : (0 : SUNDomPart N).val = 0 := rfl

lemma SUNDomPart.dom {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) :
    Antitone lam.val ∧ lam.val ⟨N - 1, by omega⟩ = 0 :=
  ⟨lam.antitone, lam.last_zero (by omega)⟩

/-- Fundamental partition `(1, 0, …, 0)`. -/
def fundPart (N : ℕ) : Fin N → ℕ := fun i => if i.1 = 0 then 1 else 0

/-- Adjoint partition `(2, 1, …, 1, 0)` (equal to `(2, 0)` at `N = 2`). -/
def adjPart (N : ℕ) : Fin N → ℕ := fun i =>
  if i.1 = 0 then 2 else if i.1 < N - 1 then 1 else 0

/-- `k`-antisymmetric partition `(1, …, 1, 0, …, 0)` with `k` ones. -/
def antisymPart (N k : ℕ) : Fin N → ℕ := fun i => if i.1 < k then 1 else 0

/-- `k`-symmetric partition `(k, 0, …, 0)`. -/
def symPart (N k : ℕ) : Fin N → ℕ := fun i => if i.1 = 0 then k else 0

def fundDomPart {N : ℕ} (hN : 2 ≤ N) : SUNDomPart N where
  val := fundPart N
  antitone a b hab := by
    unfold fundPart; have hle := Fin.le_def.mp hab; split_ifs <;> omega
  last_zero _ := by unfold fundPart; simp [show N - 1 ≠ 0 by omega]

def adjDomPart {N : ℕ} (hN : 2 ≤ N) : SUNDomPart N where
  val := adjPart N
  antitone a b hab := by
    unfold adjPart; have hle := Fin.le_def.mp hab; split_ifs <;> omega
  last_zero _ := by unfold adjPart; simp [show N - 1 ≠ 0 by omega]

def antisymDomPart {N k : ℕ} (hk : k < N) : SUNDomPart N where
  val := antisymPart N k
  antitone a b hab := by
    unfold antisymPart; have hle := Fin.le_def.mp hab; split_ifs <;> omega
  last_zero _ := by unfold antisymPart; simp [show ¬(N - 1 < k) by omega]

def symDomPart {N : ℕ} (hN : 2 ≤ N) (k : ℕ) : SUNDomPart N where
  val := symPart N k
  antitone a b hab := by
    unfold symPart; have hle := Fin.le_def.mp hab; split_ifs <;> omega
  last_zero _ := by unfold symPart; simp [show N - 1 ≠ 0 by omega]

/-! ### 2. Exact Quadratic Casimir, Universal Lower Bound, and Mass-Gap Minimum -/

/-- Exact quadratic Casimir eigenvalue `C₂(lam)` of an `SU(N)` partition `lam : Fin N → ℕ`. -/
def suNCasimir (N : ℕ) (lam : Fin N → ℕ) : ℝ :=
  (1 / 2 : ℝ) *
    ((∑ i : Fin N, (lam i : ℝ) * ((lam i : ℝ) + (N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1))) -
      ((∑ i : Fin N, (lam i : ℝ)) ^ 2) / (N : ℝ))

/-- Mean row length `(1 / N) ∑_i lam_i`. -/
def suNPartAvg (N : ℕ) (lam : Fin N → ℕ) : ℝ :=
  (∑ i : Fin N, (lam i : ℝ)) / (N : ℝ)

lemma card_filter_val_lt_fin {N k : ℕ} (hk : k ≤ N) :
    (Finset.univ.filter (fun j : Fin N => j.1 < k)).card = k := by
  trans (Finset.range k).card
  · refine Finset.card_bij (fun (j : Fin N) _ => j.1)
      (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun n hn => ⟨⟨n, lt_of_lt_of_le (Finset.mem_range.mp hn) hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hn⟩, rfl⟩)
  · exact Finset.card_range k

private lemma card_filter_gt_fin (N : ℕ) (i : Fin N) :
    (Finset.univ.filter (fun j : Fin N => i < j)).card = N - 1 - i.1 := by
  trans (Finset.range (N - 1 - i.1)).card
  · refine Finset.card_bij (fun (j : Fin N) _ => j.1 - (i.1 + 1))
      (fun j hj => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; have := j.isLt; omega))
      (fun j₁ hj₁ j₂ hj₂ h => Fin.ext (by
        have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2; omega))
      (fun n hn => ⟨⟨n + i.1 + 1, by have := i.isLt; have := Finset.mem_range.mp hn; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, show i.1 < n + i.1 + 1 by omega⟩, by dsimp; omega⟩)
  · exact Finset.card_range _

/-- Exact double-sum identity `∑_i (N + 1 - 2(i + 1)) f_i = ∑_{i < j} (f_i - f_j)`. -/
theorem sum_linear_weight_eq_pair_diff (N : ℕ) (f : Fin N → ℝ) :
    ∑ i : Fin N, ((N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) * f i =
      ∑ i : Fin N, ∑ j : Fin N, if i < j then f i - f j else 0 := by
  have hsplit : ∀ i : Fin N, (∑ j : Fin N, if i < j then f i - f j else 0) =
      (∑ j : Fin N, if i < j then f i else 0) - (∑ j : Fin N, if i < j then f j else 0) := fun i => by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  simp_rw [hsplit, Finset.sum_sub_distrib]
  have h1 : (∑ i : Fin N, ∑ j : Fin N, if i < j then f i else 0) =
      ∑ i : Fin N, ((N - 1 - i.1 : ℕ) : ℝ) * f i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, card_filter_gt_fin]
  have h2 : (∑ i : Fin N, ∑ j : Fin N, if i < j then f j else 0) =
      ∑ j : Fin N, (j.1 : ℝ) * f j := by
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      show (Finset.univ.filter (fun i : Fin N => i < j)).card = j.1 from
        card_filter_val_lt_fin j.isLt.le]
  rw [h1, h2, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hcast : ((N - 1 - i.1 : ℕ) : ℝ) = (N : ℝ) - 1 - (i.1 : ℝ) := by
    have : N - 1 - i.1 = N - (i.1 + 1) := by omega
    rw [this, Nat.cast_sub i.isLt, Nat.cast_succ]; ring
  rw [hcast]; ring

lemma sum_linear_weight_nonneg {N : ℕ} {lam : Fin N → ℕ} (hanti : Antitone lam) :
    0 ≤ ∑ i : Fin N, ((N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) * (lam i : ℝ) := by
  rw [sum_linear_weight_eq_pair_diff]
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  split_ifs with h
  · exact sub_nonneg.mpr (Nat.cast_le.mpr (hanti h.le))
  · exact le_rfl

/-- Exact variance-plus-linear decomposition of `suNCasimir N lam`. -/
theorem suNCasimir_eq_variance_add_linear {N : ℕ} (hN : 1 ≤ N) (lam : Fin N → ℕ) :
    suNCasimir N lam =
      (1 / 2 : ℝ) * (∑ i : Fin N, ((lam i : ℝ) - suNPartAvg N lam) ^ 2) +
      (1 / 2 : ℝ) * (∑ i : Fin N, ((N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) * (lam i : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hvar : ∑ i : Fin N, ((lam i : ℝ) - suNPartAvg N lam) ^ 2 =
      (∑ i : Fin N, (lam i : ℝ) ^ 2) - ((∑ i : Fin N, (lam i : ℝ)) ^ 2) / (N : ℝ) := by
    have hexp : ∀ i : Fin N, ((lam i : ℝ) - suNPartAvg N lam) ^ 2 =
        (lam i : ℝ) ^ 2 - 2 * suNPartAvg N lam * (lam i : ℝ) + (suNPartAvg N lam) ^ 2 := fun _ => by ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, suNPartAvg]
    field_simp [hN0]; ring
  have hsplit : ∑ i : Fin N, (lam i : ℝ) * ((lam i : ℝ) + (N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) =
      (∑ i : Fin N, (lam i : ℝ) ^ 2) +
      (∑ i : Fin N, ((N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) * (lam i : ℝ)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ => by ring
  unfold suNCasimir; rw [hvar, hsplit]; ring

/-- **Universal `N`-independent quadratic lower bound:**
for every `N ≥ 2` and every dominant `SU(N)` partition `lam`, `C₂(lam) ≥ (1 / 4) * (lam 0)²`. -/
theorem suNCasimir_ge_quarter_sq {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) :
    (1 / 4 : ℝ) * (lam.val ⟨0, by omega⟩ : ℝ) ^ 2 ≤ suNCasimir N lam.val := by
  rw [suNCasimir_eq_variance_add_linear (by omega) lam.val]
  let i₀ : Fin N := ⟨0, by omega⟩
  let iL : Fin N := ⟨N - 1, by omega⟩
  have hne : i₀ ≠ iL := fun h => by have := congrArg Fin.val h; dsimp [i₀, iL] at this; omega
  have hpair : ((lam.val i₀ : ℝ) - suNPartAvg N lam.val) ^ 2 +
      ((lam.val iL : ℝ) - suNPartAvg N lam.val) ^ 2 ≤
      ∑ i : Fin N, ((lam.val i : ℝ) - suNPartAvg N lam.val) ^ 2 := by
    have hle := Finset.sum_le_sum_of_subset_of_nonneg
      (f := fun i : Fin N => ((lam.val i : ℝ) - suNPartAvg N lam.val) ^ 2)
      (Finset.subset_univ ({i₀, iL} : Finset (Fin N))) (fun i _ _ => sq_nonneg _)
    rwa [Finset.sum_pair hne] at hle
  have hlast : (lam.val iL : ℝ) = 0 := by exact_mod_cast lam.last_zero (by omega)
  have hquad : (1 / 2 : ℝ) * (lam.val i₀ : ℝ) ^ 2 ≤
      ((lam.val i₀ : ℝ) - suNPartAvg N lam.val) ^ 2 + ((lam.val iL : ℝ) - suNPartAvg N lam.val) ^ 2 := by
    rw [hlast]; nlinarith [sq_nonneg ((lam.val i₀ : ℝ) - 2 * suNPartAvg N lam.val)]
  linarith [sum_linear_weight_nonneg lam.antitone]

lemma suNCasimir_nonneg {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) : 0 ≤ suNCasimir N lam.val :=
  le_trans (by positivity) (suNCasimir_ge_quarter_sq hN lam)

theorem suNCasimir_zero (N : ℕ) : suNCasimir N 0 = 0 := by simp [suNCasimir]

theorem suNCasimir_fund {N : ℕ} (hN : 2 ≤ N) :
    suNCasimir N (fundPart N) = ((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let i₀ : Fin N := ⟨0, by omega⟩
  have hsum1 : ∑ i : Fin N, (fundPart N i : ℝ) = 1 := by
    rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [fundPart, show i.1 ≠ 0 from fun h => hi (Fin.ext h)])
      (fun h => absurd (Finset.mem_univ _) h)]; simp [fundPart, i₀]
  have hsum2 : ∑ i : Fin N, (fundPart N i : ℝ) * ((fundPart N i : ℝ) + (N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) = (N : ℝ) := by
    rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [fundPart, show i.1 ≠ 0 from fun h => hi (Fin.ext h)])
      (fun h => absurd (Finset.mem_univ _) h)]; simp only [fundPart, i₀, ↓reduceIte, Nat.cast_one, Nat.cast_zero]; ring
  unfold suNCasimir; rw [hsum1, hsum2]; field_simp [hN0]

theorem suNCasimir_adj {N : ℕ} (hN : 2 ≤ N) :
    suNCasimir N (adjPart N) = (N : ℝ) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let i₀ : Fin N := ⟨0, by omega⟩
  let iL : Fin N := ⟨N - 1, by omega⟩
  have hne : i₀ ≠ iL := fun h => by have := congrArg Fin.val h; dsimp [i₀, iL] at this; omega
  have hrepr : ∀ i : Fin N, (adjPart N i : ℝ) =
      1 + (if i = i₀ then (1 : ℝ) else 0) - (if i = iL then (1 : ℝ) else 0) := fun i => by
    unfold adjPart
    by_cases h0 : i = i₀
    · subst h0; simp [i₀, hne]; norm_num
    · by_cases hL : i = iL
      · subst hL; have hL0 : N - 1 ≠ 0 := by omega
        simp [iL, hL0, hne.symm]
      · have hi0 : i.1 ≠ 0 := fun h => h0 (Fin.ext h)
        have hiL : i.1 < N - 1 := by have := i.isLt; have : i.1 ≠ N - 1 := fun h => hL (Fin.ext h); omega
        simp [h0, hL, hi0, hiL]
  have havg : suNPartAvg N (adjPart N) = 1 := by
    unfold suNPartAvg
    have hsum : ∑ i : Fin N, (adjPart N i : ℝ) = (N : ℝ) := by
      simp_rw [hrepr, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      simp [Finset.sum_ite_eq']
    rw [hsum, div_self hN0]
  have hvar : ∑ i : Fin N, ((adjPart N i : ℝ) - suNPartAvg N (adjPart N)) ^ 2 = 2 := by
    rw [havg]
    have hpt : ∀ i : Fin N, ((adjPart N i : ℝ) - 1) ^ 2 =
        (if i = i₀ then (1 : ℝ) else 0) + (if i = iL then (1 : ℝ) else 0) := fun i => by
      rw [hrepr i]; by_cases h0 : i = i₀
      · subst h0; simp [hne]
      · by_cases hL : i = iL
        · subst hL; simp [hne.symm]
        · simp [h0, hL]
    simp_rw [hpt, Finset.sum_add_distrib]; simp [Finset.sum_ite_eq']; norm_num
  have hlin0 : ∑ i : Fin N, ((N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) = 0 := by
    simpa using sum_linear_weight_eq_pair_diff N (fun _ => (1 : ℝ))
  have hlin : ∑ i : Fin N, ((N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) * (adjPart N i : ℝ) = 2 * ((N : ℝ) - 1) := by
    have hpt : ∀ i : Fin N, ((N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) * (adjPart N i : ℝ) =
        ((N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) +
        (if i = i₀ then ((N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) else 0) -
        (if i = iL then ((N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) else 0) := fun i => by
      rw [hrepr i]; split_ifs <;> ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, hlin0, Finset.sum_ite_eq']
    have hNcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    simp [i₀, iL, hNcast]; ring
  rw [suNCasimir_eq_variance_add_linear (by omega), hvar, hlin]; ring

private lemma sum_range_nat_real (k : ℕ) :
    2 * (∑ i ∈ Finset.range k, (i : ℝ)) = (k : ℝ) * ((k : ℝ) - 1) := by
  induction k with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, mul_add, ih, Nat.cast_succ]; ring

theorem suNCasimir_antisym {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ N) :
    suNCasimir N (antisymPart N k) = (k : ℝ) * ((N : ℝ) - (k : ℝ)) * ((N : ℝ) + 1) / (2 * (N : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_k : ∀ f : ℕ → ℝ, (∑ i : Fin N, (antisymPart N k i : ℝ) * f i.1) =
      ∑ r ∈ Finset.range k, f r := fun f => by
    have h1 : (∑ i : Fin N, (antisymPart N k i : ℝ) * f i.1) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin N => i.1 < k), f i.1 := by
      rw [Finset.sum_filter]; exact Finset.sum_congr rfl fun i _ => by unfold antisymPart; split_ifs <;> simp
    rw [h1]
    refine Finset.sum_bij (fun (i : Fin N) _ => i.1)
      (fun i hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2)
      (fun _ _ _ _ h => Fin.ext h)
      (fun r hr => ⟨⟨r, lt_of_lt_of_le (Finset.mem_range.mp hr) hk⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hr⟩, rfl⟩)
      (fun _ _ => rfl)
  have hs1 : ∑ i : Fin N, (antisymPart N k i : ℝ) = (k : ℝ) := by
    have h := hsum_k (fun _ => (1 : ℝ))
    simp only [mul_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h; exact h
  have hs2 : ∑ i : Fin N, (antisymPart N k i : ℝ) * ((antisymPart N k i : ℝ) + (N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) =
      (k : ℝ) * ((N : ℝ) + 1 - (k : ℝ)) := by
    have hpt : ∀ i : Fin N, (antisymPart N k i : ℝ) * ((antisymPart N k i : ℝ) + (N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) =
        (antisymPart N k i : ℝ) * ((N : ℝ) - 2 * (i.1 : ℝ)) := fun i => by
      unfold antisymPart; split_ifs <;> [ (simp only [Nat.cast_one]; ring); simp ]
    simp_rw [hpt, hsum_k (fun r => (N : ℝ) - 2 * (r : ℝ)), Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum, sum_range_nat_real]
    ring
  unfold suNCasimir; rw [hs1, hs2]; field_simp [hN0]; ring

theorem suNCasimir_sym {N : ℕ} (hN : 1 ≤ N) (k : ℕ) :
    suNCasimir N (symPart N k) = (k : ℝ) * ((N : ℝ) - 1) * ((N : ℝ) + (k : ℝ)) / (2 * (N : ℝ)) := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let i₀ : Fin N := ⟨0, by omega⟩
  have hs1 : ∑ i : Fin N, (symPart N k i : ℝ) = (k : ℝ) := by
    rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [symPart, show i.1 ≠ 0 from fun h => hi (Fin.ext h)])
      (fun h => absurd (Finset.mem_univ _) h)]; simp [symPart, i₀]
  have hs2 : ∑ i : Fin N, (symPart N k i : ℝ) * ((symPart N k i : ℝ) + (N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) =
      (k : ℝ) * ((k : ℝ) + (N : ℝ) - 1) := by
    rw [Finset.sum_eq_single i₀ (fun i _ hi => by simp [symPart, show i.1 ≠ 0 from fun h => hi (Fin.ext h)])
      (fun h => absurd (Finset.mem_univ _) h)]; simp only [symPart, i₀, ↓reduceIte, Nat.cast_zero]; ring
  unfold suNCasimir; rw [hs1, hs2]; field_simp [hN0]; ring

/-- **Strict Mass-Gap Minimum for All-`N` `SU(N)`:**
every nontrivial dominant partition `lam ≠ 0` satisfies
`suNCasimir N lam ≥ suNCasimir N (fundPart N) = (N² - 1) / (2 N) > 0`. -/
theorem suNCasimir_ge_fund_of_ne_zero {N : ℕ} (hN : 2 ≤ N) {lam : SUNDomPart N} (hne : lam ≠ 0) :
    suNCasimir N (fundPart N) ≤ suNCasimir N lam.val := by
  have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let S : Finset (Fin N) := Finset.univ.filter (fun i : Fin N => 0 < lam.val i)
  let k : ℕ := S.card
  have hk_le : k ≤ N := by simpa [k] using Finset.card_le_univ S
  have hS_eq : S = Finset.univ.filter (fun i : Fin N => i.1 < k) := by
    have hsub : S ⊆ Finset.univ.filter (fun i : Fin N => i.1 < k) := fun i hi => by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      by_contra hge; push Not at hge
      have hpos : 0 < lam.val i := (Finset.mem_filter.mp hi).2
      have hsub2 : Finset.univ.filter (fun j : Fin N => j.1 < i.1 + 1) ⊆ S := fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          lt_of_lt_of_le hpos (lam.antitone (Fin.le_def.mpr (Nat.lt_succ_iff.mp (Finset.mem_filter.mp hj).2)))⟩
      have hle := Finset.card_le_card hsub2
      rw [card_filter_val_lt_fin i.isLt] at hle; omega
    exact Finset.eq_of_subset_of_card_le hsub (by rw [card_filter_val_lt_fin hk_le])
  have hk_ge1 : 1 ≤ k := by
    by_contra hk0; have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
    apply hne; ext i; change lam.val i = 0; by_contra hpos
    have : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hpos⟩
    rw [hSe] at this; exact Finset.notMem_empty i this
  have hk_ltN : k < N := by
    by_contra hge
    have hL : (⟨N - 1, by omega⟩ : Fin N) ∈ S := by
      rw [hS_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩
    have hpos : 0 < lam.val ⟨N - 1, by omega⟩ := (Finset.mem_filter.mp hL).2
    rw [lam.last_zero (by omega)] at hpos; omega
  let a : Fin N → ℕ := antisymPart N k
  let μ : Fin N → ℕ := fun i => lam.val i - a i
  have hiff : ∀ i : Fin N, i.1 < k ↔ 0 < lam.val i := fun i => by
    have h1 : i ∈ S ↔ i ∈ Finset.univ.filter (fun j : Fin N => j.1 < k) := by rw [hS_eq]
    simpa [S] using h1.symm
  have hdecomp : ∀ i : Fin N, (lam.val i : ℝ) = (a i : ℝ) + (μ i : ℝ) := fun i => by
    have hle : a i ≤ lam.val i := by
      unfold a antisymPart; split_ifs with h
      · exact (hiff i).mp h
      · exact Nat.zero_le _
    dsimp only [μ]; exact_mod_cast (Nat.add_sub_of_le hle).symm
  have hμ_anti : Antitone μ := fun i j hij => by
    dsimp only [μ, a, antisymPart]
    have hlam_le := lam.antitone hij; have hle_val := Fin.le_def.mp hij
    have hj0 : ¬(j.1 < k) → lam.val j = 0 := fun h => by have := mt (hiff j).mpr h; omega
    by_cases hi : i.1 < k <;> by_cases hj : j.1 < k <;> simp only [hi, hj, ↓reduceIte]
    · omega
    · rw [hj0 hj]; omega
    · omega
    · omega
  have haμ : ∀ i : Fin N, (a i : ℝ) * (μ i : ℝ) = (μ i : ℝ) := fun i => by
    dsimp only [μ, a, antisymPart]; split_ifs with h
    · simp
    · have hz : lam.val i = 0 := by have := mt (hiff i).mpr h; omega
      simp [hz]
  have hsum_a : ∑ i : Fin N, (a i : ℝ) = (k : ℝ) := by
    have h1 : (∑ i : Fin N, (a i : ℝ)) = ((Finset.univ.filter (fun i : Fin N => i.1 < k)).card : ℝ) := by
      rw [Finset.card_filter, Nat.cast_sum]; exact Finset.sum_congr rfl fun i _ => by simp [a, antisymPart]
    rw [h1, card_filter_val_lt_fin hk_le]
  have havg_add : suNPartAvg N lam.val = suNPartAvg N a + suNPartAvg N μ := by
    unfold suNPartAvg; simp_rw [hdecomp, Finset.sum_add_distrib, add_div]
  have hcross : 0 ≤ ∑ i : Fin N, ((a i : ℝ) - suNPartAvg N a) * ((μ i : ℝ) - suNPartAvg N μ) := by
    have hexp : ∑ i : Fin N, ((a i : ℝ) - suNPartAvg N a) * ((μ i : ℝ) - suNPartAvg N μ) =
        (∑ i : Fin N, (a i : ℝ) * (μ i : ℝ)) -
        suNPartAvg N a * (∑ i : Fin N, (μ i : ℝ)) -
        suNPartAvg N μ * (∑ i : Fin N, (a i : ℝ)) +
        (N : ℝ) * suNPartAvg N a * suNPartAvg N μ := by
      have hpt : ∀ i : Fin N, ((a i : ℝ) - suNPartAvg N a) * ((μ i : ℝ) - suNPartAvg N μ) =
          (a i : ℝ) * (μ i : ℝ) - suNPartAvg N a * (μ i : ℝ) -
          suNPartAvg N μ * (a i : ℝ) + suNPartAvg N a * suNPartAvg N μ := fun _ => by ring
      simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    rw [hexp]; simp_rw [haμ, suNPartAvg, hsum_a]
    have hsimp : (∑ i : Fin N, (μ i : ℝ)) - (k : ℝ) / (N : ℝ) * (∑ i : Fin N, (μ i : ℝ)) -
        (∑ i : Fin N, (μ i : ℝ)) / (N : ℝ) * (k : ℝ) +
        (N : ℝ) * ((k : ℝ) / (N : ℝ)) * ((∑ i : Fin N, (μ i : ℝ)) / (N : ℝ)) =
        (((N : ℝ) - (k : ℝ)) / (N : ℝ)) * (∑ i : Fin N, (μ i : ℝ)) := by field_simp [hN0]; ring
    rw [hsimp]
    exact mul_nonneg (div_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hk_le)) (by positivity))
      (Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _)
  have hge_a : suNCasimir N a ≤ suNCasimir N lam.val := by
    rw [suNCasimir_eq_variance_add_linear (by omega) lam.val,
        suNCasimir_eq_variance_add_linear (by omega) a]
    have hvar_eq : ∑ i : Fin N, ((lam.val i : ℝ) - suNPartAvg N lam.val) ^ 2 =
        (∑ i : Fin N, ((a i : ℝ) - suNPartAvg N a) ^ 2) +
        (∑ i : Fin N, ((μ i : ℝ) - suNPartAvg N μ) ^ 2) +
        2 * ∑ i : Fin N, ((a i : ℝ) - suNPartAvg N a) * ((μ i : ℝ) - suNPartAvg N μ) := by
      have hpt : ∀ i : Fin N, ((lam.val i : ℝ) - suNPartAvg N lam.val) ^ 2 =
          ((a i : ℝ) - suNPartAvg N a) ^ 2 + ((μ i : ℝ) - suNPartAvg N μ) ^ 2 +
          2 * (((a i : ℝ) - suNPartAvg N a) * ((μ i : ℝ) - suNPartAvg N μ)) := fun i => by
        rw [hdecomp i, havg_add]; ring
      simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hlin_eq : ∑ i : Fin N, ((N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) * (lam.val i : ℝ) =
        (∑ i : Fin N, ((N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) * (a i : ℝ)) +
        (∑ i : Fin N, ((N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) * (μ i : ℝ)) := by
      rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by rw [hdecomp i]; ring
    rw [hvar_eq, hlin_eq]
    have hμv : 0 ≤ ∑ i : Fin N, ((μ i : ℝ) - suNPartAvg N μ) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hμl : 0 ≤ ∑ i : Fin N, ((N : ℝ) + 1 - 2 * ((i.1 : ℝ) + 1)) * (μ i : ℝ) := sum_linear_weight_nonneg hμ_anti
    linarith
  have hfund_le_a : suNCasimir N (fundPart N) ≤ suNCasimir N a := by
    rw [suNCasimir_fund hN, suNCasimir_antisym (by omega) hk_le]
    have hprod : ((N : ℝ) - 1) ≤ (k : ℝ) * ((N : ℝ) - (k : ℝ)) := by
      have h1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge1
      have h2 : (k : ℝ) ≤ (N : ℝ) - 1 := by
        have hc : (k : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := Nat.cast_le.mpr (by omega)
        rwa [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one] at hc
      nlinarith
    have hstep := mul_le_mul_of_nonneg_right hprod (by positivity : (0 : ℝ) ≤ ((N : ℝ) + 1) / (2 * (N : ℝ)))
    calc ((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ))
        = ((N : ℝ) - 1) * (((N : ℝ) + 1) / (2 * (N : ℝ))) := by ring
      _ ≤ (k : ℝ) * ((N : ℝ) - (k : ℝ)) * (((N : ℝ) + 1) / (2 * (N : ℝ))) := hstep
      _ = (k : ℝ) * ((N : ℝ) - (k : ℝ)) * ((N : ℝ) + 1) / (2 * (N : ℝ)) := by ring
  exact le_trans hfund_le_a hge_a

theorem suNCasimir_pos_of_ne_zero {N : ℕ} (hN : 2 ≤ N) {lam : SUNDomPart N} (hne : lam ≠ 0) :
    0 < suNCasimir N lam.val := by
  have hpos : 0 < suNCasimir N (fundPart N) := by
    rw [suNCasimir_fund hN]
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    exact div_pos (by nlinarith) (by positivity)
  exact lt_of_lt_of_le hpos (suNCasimir_ge_fund_of_ne_zero hN hne)

/-! ### 3. Exact Weyl Dimension Formula, Polynomial Bound, and Shell Box-Counting -/

/-- Exact Weyl dimension `d_lam = ∏_{i < j} (lam_i - lam_j + j - i) / (j - i)` of an `SU(N)` partition. -/
def suNWeylDimReal (N : ℕ) (lam : Fin N → ℕ) : ℝ :=
  ∏ i : Fin N, ∏ j : Fin N,
    if i < j then (((lam i : ℝ) - (lam j : ℝ)) + ((j.1 : ℝ) - (i.1 : ℝ))) / ((j.1 : ℝ) - (i.1 : ℝ)) else 1

private lemma card_upperPairs_fin (N : ℕ) :
    (Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2)).card = N * (N - 1) / 2 := by
  let U := Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2)
  let L := Finset.univ.filter (fun p : Fin N × Fin N => p.2 < p.1)
  let D := Finset.univ.filter (fun p : Fin N × Fin N => p.1 = p.2)
  have hUL : U.card = L.card := Finset.card_bij (fun p _ => (p.2, p.1))
    (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
    (fun _ _ _ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
    (fun p hp => ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩, rfl⟩)
  have hD : D.card = N := by
    have h1 : D.card = (Finset.univ : Finset (Fin N)).card :=
      Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ h => Prod.ext h ((Finset.mem_filter.mp hp₁).2.symm.trans (h.trans (Finset.mem_filter.mp hp₂).2)))
        (fun i _ => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
    simpa using h1
  have hd1 : Disjoint U L := Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
  have hd2 : Disjoint (U ∪ L) D := Finset.disjoint_left.mpr fun p hp1 hp2 => by
    have heq := (Finset.mem_filter.mp hp2).2
    rcases Finset.mem_union.mp hp1 with h | h
    · exact ne_of_lt (Finset.mem_filter.mp h).2 heq
    · exact ne_of_gt (Finset.mem_filter.mp h).2 heq
  have hunion : (U ∪ L) ∪ D = Finset.univ := by
    ext p; simp only [U, L, D, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have htot : 2 * U.card + N = N * N := by
    have h := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1, ← hUL, hD] at h
    simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at h; omega
  have hmul : 2 * U.card = N * (N - 1) := by
    rw [Nat.mul_sub_left_distrib, mul_one]; omega
  rw [← hmul, Nat.mul_div_cancel_left _ (by norm_num)]

lemma suNWeylDimReal_ge_one {N : ℕ} {lam : Fin N → ℕ} (hanti : Antitone lam) :
    1 ≤ suNWeylDimReal N lam := by
  unfold suNWeylDimReal
  refine Finset.one_le_prod fun i _ => Finset.one_le_prod fun j _ => ?_
  split_ifs with h
  · have hpos : (0 : ℝ) < (j.1 : ℝ) - (i.1 : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr h)
    have hlam : (0 : ℝ) ≤ (lam i : ℝ) - (lam j : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr (hanti h.le))
    rw [one_le_div hpos]; linarith
  · exact le_rfl

lemma suNWeylDimReal_pos {N : ℕ} {lam : Fin N → ℕ} (hanti : Antitone lam) :
    0 < suNWeylDimReal N lam :=
  lt_of_lt_of_le zero_lt_one (suNWeylDimReal_ge_one hanti)

/-- Polynomial upper bound `suNWeylDimReal N lam ≤ (1 + lam 0)^{N(N - 1)/2}` for every dominant `SU(N)` partition. -/
theorem suNWeylDimReal_le_poly {N : ℕ} (hN : 1 ≤ N) (lam : SUNDomPart N) :
    suNWeylDimReal N lam.val ≤ (1 + (lam.val ⟨0, by omega⟩ : ℝ)) ^ (N * (N - 1) / 2) := by
  let P := Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2)
  have hprod_eq : suNWeylDimReal N lam.val =
      ∏ p ∈ P, (((lam.val p.1 : ℝ) - (lam.val p.2 : ℝ)) + ((p.2.1 : ℝ) - (p.1.1 : ℝ))) / ((p.2.1 : ℝ) - (p.1.1 : ℝ)) := by
    unfold suNWeylDimReal; rw [← Fintype.prod_prod_type', Finset.prod_filter]
  rw [hprod_eq, ← card_upperPairs_fin N, ← Finset.prod_const]
  refine Finset.prod_le_prod (fun p hp => ?_) (fun p hp => ?_)
  · have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hpos : (0 : ℝ) < (p.2.1 : ℝ) - (p.1.1 : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hlt)
    have hlam : (0 : ℝ) ≤ (lam.val p.1 : ℝ) - (lam.val p.2 : ℝ) := sub_nonneg.mpr (Nat.cast_le.mpr (lam.antitone hlt.le))
    exact div_nonneg (by linarith) hpos.le
  · have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    have hdiff1 : (1 : ℝ) ≤ (p.2.1 : ℝ) - (p.1.1 : ℝ) := by
      have hc : ((p.1.1 + 1 : ℕ) : ℝ) ≤ (p.2.1 : ℝ) := Nat.cast_le.mpr hlt
      push_cast at hc; linarith
    have hpos : (0 : ℝ) < (p.2.1 : ℝ) - (p.1.1 : ℝ) := by linarith
    have hlam0 : (lam.val p.1 : ℝ) ≤ (lam.val ⟨0, by omega⟩ : ℝ) :=
      Nat.cast_le.mpr (lam.antitone (Fin.le_def.mpr (Nat.zero_le _)))
    have hlam2 : (0 : ℝ) ≤ (lam.val p.2 : ℝ) := Nat.cast_nonneg _
    rw [div_le_iff₀ hpos]; nlinarith

theorem suNWeylDimReal_zero (N : ℕ) : suNWeylDimReal N 0 = 1 := by
  unfold suNWeylDimReal
  refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => ?_
  split_ifs with h
  · have hne : (j.1 : ℝ) - (i.1 : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr (Nat.cast_lt.mpr h))
    simp [div_self hne]
  · rfl

private lemma prod_range_succ_div (m : ℕ) :
    ∏ r ∈ Finset.range m, ((r : ℝ) + 2) / ((r : ℝ) + 1) = (m : ℝ) + 1 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.cast_succ]
    have hne : (m : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hne]; ring

theorem suNWeylDimReal_fund {N : ℕ} (hN : 2 ≤ N) : suNWeylDimReal N (fundPart N) = (N : ℝ) := by
  let i₀ : Fin N := ⟨0, by omega⟩
  unfold suNWeylDimReal
  rw [Finset.prod_eq_single i₀]
  · have h1 : (∏ j : Fin N, if i₀ < j then
        (((fundPart N i₀ : ℝ) - (fundPart N j : ℝ)) + ((j.1 : ℝ) - (i₀.1 : ℝ))) / ((j.1 : ℝ) - (i₀.1 : ℝ)) else 1) =
        ∏ j ∈ Finset.univ.filter (fun j : Fin N => i₀ < j), ((j.1 : ℝ) + 1) / (j.1 : ℝ) := by
      rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun j _ => ?_
      split_ifs with h
      · have hj0 : j.1 ≠ 0 := by have : 0 < j.1 := h; omega
        simp [fundPart, i₀, hj0]; ring
      · rfl
    rw [h1]
    have hbij : (∏ j ∈ Finset.univ.filter (fun j : Fin N => i₀ < j), ((j.1 : ℝ) + 1) / (j.1 : ℝ)) =
        ∏ r ∈ Finset.range (N - 1), ((r : ℝ) + 2) / ((r : ℝ) + 1) := by
      refine Finset.prod_bij (fun (j : Fin N) _ => j.1 - 1)
        (fun j hj => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hj).2; have := j.isLt; dsimp [i₀] at *; omega))
        (fun j₁ hj₁ j₂ hj₂ h => Fin.ext (by have := (Finset.mem_filter.mp hj₁).2; have := (Finset.mem_filter.mp hj₂).2; dsimp [i₀] at *; omega))
        (fun r hr => ⟨⟨r + 1, by have := Finset.mem_range.mp hr; omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, show i₀.1 < (⟨r + 1, _⟩ : Fin N).1 by dsimp [i₀]; omega⟩, by dsimp⟩)
        (fun j hj => by
          have hpos : 0 < j.1 := (Finset.mem_filter.mp hj).2
          have hjcast : ((j.1 - 1 : ℕ) : ℝ) = (j.1 : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ j.1), Nat.cast_one]
          rw [hjcast]; ring)
    rw [hbij, prod_range_succ_div, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; ring
  · intro i _ hi
    refine Finset.prod_eq_one fun j _ => ?_
    split_ifs with h
    · have hi0 : i.1 ≠ 0 := fun h0 => hi (Fin.ext h0)
      have hj0 : j.1 ≠ 0 := by have : i.1 < j.1 := h; omega
      have hne : (j.1 : ℝ) - (i.1 : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr (Nat.cast_lt.mpr h))
      simp [fundPart, hi0, hj0, div_self hne]
    · rfl
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Shell of dominant `SU(N)` partitions with fixed top row `lam 0 = m`. -/
def SUNDomPartShell (N : ℕ) (hN : 2 ≤ N) (m : ℕ) : Type :=
  { lam : SUNDomPart N // lam.val ⟨0, by omega⟩ = m }

private def shellToBox (N : ℕ) (hN : 2 ≤ N) (m : ℕ) :
    SUNDomPartShell N hN m → (Fin (N - 1) → Fin (m + 1)) := fun lam i =>
  ⟨lam.1.val ⟨i.1, by omega⟩, by
    have hle := lam.1.antitone (show (⟨0, by omega⟩ : Fin N) ≤ ⟨i.1, by omega⟩ from Fin.le_def.mpr (Nat.zero_le i.1))
    rw [lam.2] at hle; omega⟩

private lemma shellToBox_injective (N : ℕ) (hN : 2 ≤ N) (m : ℕ) :
    Function.Injective (shellToBox N hN m) := fun a b h => by
  apply Subtype.ext; apply SUNDomPart.ext; ext i
  by_cases hi : i.1 < N - 1
  · exact congrArg Fin.val (congrFun h ⟨i.1, hi⟩)
  · have hiL : i = ⟨N - 1, Nat.sub_lt (by omega) Nat.zero_lt_one⟩ := Fin.ext (by have := i.isLt; dsimp only; omega)
    rw [hiL, a.1.last_zero (by omega), b.1.last_zero (by omega)]

instance instFintypeSUNDomPartShell (N : ℕ) (hN : 2 ≤ N) (m : ℕ) :
    Fintype (SUNDomPartShell N hN m) :=
  Fintype.ofInjective (shellToBox N hN m) (shellToBox_injective N hN m)

/-- Exact shell box-counting bound: `#{lam : SUNDomPart N | lam 0 = m} ≤ (m + 1)^{N - 1}`. -/
theorem card_suNDomPartShell_le {N : ℕ} (hN : 2 ≤ N) (m : ℕ) :
    Fintype.card (SUNDomPartShell N hN m) ≤ (m + 1) ^ (N - 1) := by
  have hle := Fintype.card_le_of_injective (shellToBox N hN m) (shellToBox_injective N hN m)
  simpa [Fintype.card_fun, Fintype.card_fin] using hle

end
end EverythingIsALie.Bridge.YangMills2DSUN
