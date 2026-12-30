/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.Lattice.Phi42DClusterIBP

/-!
# Discrete Massive Green Comparison, Volume-Uniform Moments, and Connected Exponential Decay

Establishes the finite-volume lattice large-bare-mass / small-hopping (`4 * β < a`, arbitrary
`lam > 0`) decay theorems for 2D ferromagnetic lattice `φ⁴` measures
`ferroMeasure (fun _ => phi4SiteMeasure a lam) (nnCoupling β)`:

1. **Discrete Massive Green's Function Comparison Principle (`discrete_green_comparison`):**
   for `IsSmallHopping2D a lam β`, any `f, S : ↥Λ → ℝ` with `S ≥ 0` obeying
   `2 * a * f i ≤ S i + 2 * β * ∑_{k ~ i} f k` satisfies
   `f i ≤ (2 * a - 8 * β)⁻¹ * ∑_{u ∈ Λ} (4 * β / a) ^ ‖i - u‖₁ * S u`.
2. **Volume-Uniform Moment Bounds (`phi4_2d_moment_bound`):**
   `0 ≤ ⟨x^α⟩_Λ ≤ momentBound a β (∑ i, α i)` uniformly across all finite `Λ ⊆ ℤ²`.
3. **2-Point and All-Degree Connected Exponential Decay (`phi4_2d_lattice_small_hopping_exp_decay`,
   `phi4_2d_lattice_small_hopping_cov_exp_decay`):**
   uniform across EVERY finite subset `Λ ⊆ ℤ²` with explicit ratio `4 * β / a < 1` and mass gap
   `μ = -Real.log (4 * β / a) > 0`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Nearest-Neighbor Geometry and Discrete Green Comparison Principle -/

/-- The four nearest neighbors of `u` in `ℤ × ℤ`. -/
def nnFinset (u : ℤ × ℤ) : Finset (ℤ × ℤ) :=
  {(u.1 + 1, u.2), (u.1 - 1, u.2), (u.1, u.2 + 1), (u.1, u.2 - 1)}

theorem mem_nnFinset_iff (u v : ℤ × ℤ) : v ∈ nnFinset u ↔ l1Dist u v = 1 := by
  simp only [nnFinset, Finset.mem_insert, Finset.mem_singleton, l1Dist, Prod.ext_iff]
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩) <;> rw [h1, h2] <;> simp
  · intro h
    have hcases : ((u.1 - v.1).natAbs = 1 ∧ (u.2 - v.2).natAbs = 0) ∨
        ((u.1 - v.1).natAbs = 0 ∧ (u.2 - v.2).natAbs = 1) := by omega
    rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hy : v.2 = u.2 := (sub_eq_zero.mp (Int.natAbs_eq_zero.mp h2)).symm
      rcases Int.natAbs_eq_iff.mp h1 with hx | hx
      · exact Or.inr (Or.inl ⟨by omega, hy⟩)
      · exact Or.inl ⟨by omega, hy⟩
    · have hx : v.1 = u.1 := (sub_eq_zero.mp (Int.natAbs_eq_zero.mp h1)).symm
      rcases Int.natAbs_eq_iff.mp h2 with hy | hy
      · exact Or.inr (Or.inr (Or.inr ⟨hx, by omega⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨hx, by omega⟩))

theorem card_nn_filter_le (Λ : Finset (ℤ × ℤ)) (i : ↥Λ) :
    (Finset.univ.filter fun k : ↥Λ => l1Dist i.1 k.1 = 1).card ≤ 4 := by
  have hsub : (Finset.univ.filter fun k : ↥Λ => l1Dist i.1 k.1 = 1).image Subtype.val ⊆
      nnFinset i.1 := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
    exact (mem_nnFinset_iff i.1 k.1).mpr (Finset.mem_filter.mp hk).2
  have h4 : (nnFinset i.1).card ≤ 4 := by
    unfold nnFinset
    have c1 := Finset.card_insert_le (i.1.1 + 1, i.1.2)
      {(i.1.1 - 1, i.1.2), (i.1.1, i.1.2 + 1), (i.1.1, i.1.2 - 1)}
    have c2 := Finset.card_insert_le (i.1.1 - 1, i.1.2) {(i.1.1, i.1.2 + 1), (i.1.1, i.1.2 - 1)}
    have c3 := Finset.card_insert_le (i.1.1, i.1.2 + 1) {(i.1.1, i.1.2 - 1)}
    simp only [Finset.card_singleton] at c3; omega
  calc (Finset.univ.filter fun k : ↥Λ => l1Dist i.1 k.1 = 1).card
      = ((Finset.univ.filter fun k : ↥Λ => l1Dist i.1 k.1 = 1).image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ ≤ (nnFinset i.1).card := Finset.card_le_card hsub
    _ ≤ 4 := h4

private lemma sum_nn_r_pow_l1Dist_le {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (Λ : Finset (ℤ × ℤ)) (i u : ↥Λ) :
    ∑ k ∈ Finset.univ.filter (fun k : ↥Λ => l1Dist i.1 k.1 = 1), r ^ (l1Dist k.1 u.1) ≤
      2 * (r⁻¹ + r) * r ^ (l1Dist i.1 u.1) := by
  have h1d : ∀ w : ℤ, r ^ (w + 1).natAbs + r ^ (w - 1).natAbs ≤ (r⁻¹ + r) * r ^ w.natAbs := fun w => by
    rcases lt_trichotomy w 0 with hw | rfl | hw
    · have hpos : 1 ≤ w.natAbs := Int.natAbs_pos.mpr hw.ne
      rw [show (w + 1).natAbs = w.natAbs - 1 by omega, show (w - 1).natAbs = w.natAbs + 1 by omega,
        pow_succ', show r ^ (w.natAbs - 1) = r⁻¹ * r ^ w.natAbs by
          have : r ^ w.natAbs = r * r ^ (w.natAbs - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
          rw [this, inv_mul_cancel_left₀ hr0.ne']]
      linarith
    · simp only [zero_add, zero_sub, Int.natAbs_one, Int.natAbs_neg, Int.natAbs_zero, pow_one,
        pow_zero, mul_one]
      have hinv : r ≤ r⁻¹ := by rw [← one_div, le_div_iff₀ hr0]; nlinarith
      linarith
    · have hpos : 1 ≤ w.natAbs := Int.natAbs_pos.mpr hw.ne'
      rw [show (w + 1).natAbs = w.natAbs + 1 by omega, show (w - 1).natAbs = w.natAbs - 1 by omega,
        pow_succ', show r ^ (w.natAbs - 1) = r⁻¹ * r ^ w.natAbs by
          have : r ^ w.natAbs = r * r ^ (w.natAbs - 1) := by
            conv_lhs => rw [← Nat.sub_add_cancel hpos, pow_succ']
          rw [this, inv_mul_cancel_left₀ hr0.ne']]
      linarith
  let F := Finset.univ.filter fun k : ↥Λ => l1Dist i.1 k.1 = 1
  have hS_sub : F.image Subtype.val ⊆ nnFinset i.1 := by
    intro v hv; rcases Finset.mem_image.mp hv with ⟨k, hk, rfl⟩
    exact (mem_nnFinset_iff i.1 k.1).mpr (Finset.mem_filter.mp hk).2
  have heq : ∑ k ∈ F, r ^ (l1Dist k.1 u.1) = ∑ v ∈ F.image Subtype.val, r ^ (l1Dist v u.1) :=
    (Finset.sum_image (f := fun v => r ^ (l1Dist v u.1)) (fun _ _ _ _ h => Subtype.ext h)).symm
  rw [heq]
  have hle_nn : ∑ v ∈ F.image Subtype.val, r ^ (l1Dist v u.1) ≤ ∑ v ∈ nnFinset i.1, r ^ (l1Dist v u.1) :=
    Finset.sum_le_sum_of_subset_of_nonneg hS_sub fun _ _ _ => pow_nonneg hr0.le _
  have hins : ∀ (a : ℤ × ℤ) (s : Finset (ℤ × ℤ)),
      ∑ v ∈ insert a s, r ^ (l1Dist v u.1) ≤ r ^ (l1Dist a u.1) + ∑ v ∈ s, r ^ (l1Dist v u.1) := by
    intro a s; by_cases ha : a ∈ s
    · rw [Finset.insert_eq_of_mem ha]; linarith [pow_nonneg hr0.le (l1Dist a u.1)]
    · rw [Finset.sum_insert ha]
  have h4 : ∑ v ∈ nnFinset i.1, r ^ (l1Dist v u.1) ≤
      r ^ (l1Dist (i.1.1 + 1, i.1.2) u.1) + r ^ (l1Dist (i.1.1 - 1, i.1.2) u.1) +
      r ^ (l1Dist (i.1.1, i.1.2 + 1) u.1) + r ^ (l1Dist (i.1.1, i.1.2 - 1) u.1) := by
    unfold nnFinset
    have s1 := hins (i.1.1 + 1, i.1.2) {(i.1.1 - 1, i.1.2), (i.1.1, i.1.2 + 1), (i.1.1, i.1.2 - 1)}
    have s2 := hins (i.1.1 - 1, i.1.2) {(i.1.1, i.1.2 + 1), (i.1.1, i.1.2 - 1)}
    have s3 := hins (i.1.1, i.1.2 + 1) {(i.1.1, i.1.2 - 1)}
    rw [Finset.sum_singleton] at s3; linarith
  have hstep : r ^ (l1Dist (i.1.1 + 1, i.1.2) u.1) + r ^ (l1Dist (i.1.1 - 1, i.1.2) u.1) +
      r ^ (l1Dist (i.1.1, i.1.2 + 1) u.1) + r ^ (l1Dist (i.1.1, i.1.2 - 1) u.1) ≤
      2 * (r⁻¹ + r) * r ^ (l1Dist i.1 u.1) := by
    set dx : ℤ := i.1.1 - u.1.1; set dy : ℤ := i.1.2 - u.1.2
    unfold l1Dist
    rw [show i.1.1 + 1 - u.1.1 = dx + 1 by omega, show i.1.1 - 1 - u.1.1 = dx - 1 by omega,
      show i.1.2 + 1 - u.1.2 = dy + 1 by omega, show i.1.2 - 1 - u.1.2 = dy - 1 by omega,
      pow_add, pow_add, pow_add, pow_add, pow_add]
    have hx := mul_le_mul_of_nonneg_right (h1d dx) (pow_nonneg hr0.le dy.natAbs)
    have hy := mul_le_mul_of_nonneg_left (h1d dy) (pow_nonneg hr0.le dx.natAbs)
    linarith
  exact (hle_nn.trans h4).trans hstep

/-- **Discrete Massive Green's Function Comparison Principle (`discrete_green_comparison`):**
for `IsSmallHopping2D a lam β` and `r = 4 * β / a`, any function `f : ↥Λ → ℝ` obeying the linear
subharmonic inequality `2 * a * f i ≤ S i + 2 * β * ∑_{k ~ i} f k` with `S ≥ 0` satisfies
`f i ≤ (2 * a - 8 * β)⁻¹ * ∑_{u ∈ Λ} r ^ ‖i - u‖₁ * S u`. -/
theorem discrete_green_comparison {a lam β : ℝ} (h : IsSmallHopping2D a lam β)
    (Λ : Finset (ℤ × ℤ)) {f S : ↥Λ → ℝ} (hS : ∀ u, 0 ≤ S u)
    (hineq : ∀ i : ↥Λ, 2 * a * f i ≤ S i +
      2 * β * ∑ k ∈ Finset.univ.filter (fun k : ↥Λ => l1Dist i.1 k.1 = 1), f k) :
    ∀ i : ↥Λ, f i ≤ (2 * a - 8 * β)⁻¹ *
      ∑ u : ↥Λ, (smallHoppingRatio a β) ^ (l1Dist i.1 u.1) * S u := by
  have ha : 0 < a := h.1; have hβ : 0 ≤ β := h.2.2.1; have h4β : 4 * β < a := h.2.2.2
  have hm : 0 < 2 * a - 8 * β := by linarith
  rcases hβ.eq_or_lt with rfl | hβpos
  · intro i; have hhi := hineq i
    simp only [mul_zero, sub_zero, smallHoppingRatio, zero_div] at hhi ⊢
    have hsum : ∑ u : ↥Λ, (0 : ℝ) ^ (l1Dist i.1 u.1) * S u = S i := by
      rw [Finset.sum_eq_single i]
      · simp [l1Dist_self]
      · intro u _ hui
        have hd : l1Dist i.1 u.1 ≠ 0 := fun h0 => hui ((l1Dist_eq_zero_iff i.1 u.1).mp h0 |> Subtype.ext).symm
        simp [zero_pow hd]
      · intro hi; exact absurd (Finset.mem_univ i) hi
    rw [hsum, inv_mul_eq_div, le_div_iff₀ (by linarith)]; linarith
  · set r : ℝ := smallHoppingRatio a β
    have hr0 : 0 < r := div_pos (by linarith) ha
    have hr1 : r < 1 := smallHoppingRatio_lt_one h
    let U : ↥Λ → ℝ := fun i => (2 * a - 8 * β)⁻¹ * ∑ u : ↥Λ, r ^ (l1Dist i.1 u.1) * S u
    have hU_super : ∀ i : ↥Λ, S i ≤ 2 * a * U i -
        2 * β * ∑ k ∈ Finset.univ.filter (fun k : ↥Λ => l1Dist i.1 k.1 = 1), U k := fun i => by
      have hker : ∀ u : ↥Λ, (if u = i then 2 * a - 8 * β else 0) ≤
          2 * a * r ^ (l1Dist i.1 u.1) -
            2 * β * ∑ k ∈ Finset.univ.filter (fun k : ↥Λ => l1Dist i.1 k.1 = 1), r ^ (l1Dist k.1 u.1) := by
        intro u; by_cases hui : u = i
        · subst hui; rw [if_pos rfl, l1Dist_self, pow_zero, mul_one]
          have hsum_k : ∑ k ∈ Finset.univ.filter (fun k : ↥Λ => l1Dist u.1 k.1 = 1), r ^ (l1Dist k.1 u.1) ≤ 4 * r := by
            have hterm : ∀ k ∈ Finset.univ.filter (fun k : ↥Λ => l1Dist u.1 k.1 = 1),
                r ^ (l1Dist k.1 u.1) = r := fun k hk => by rw [l1Dist_symm, (Finset.mem_filter.mp hk).2, pow_one]
            rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
            have hc : ((Finset.univ.filter fun k : ↥Λ => l1Dist u.1 k.1 = 1).card : ℝ) ≤ 4 := by
              exact_mod_cast card_nn_filter_le Λ u
            nlinarith
          nlinarith
        · rw [if_neg hui]
          have hnn := sum_nn_r_pow_l1Dist_le hr0 hr1.le Λ i u
          have h2β : 2 * β * (2 * (r⁻¹ + r)) = a * (1 + r ^ 2) := by
            dsimp only [r, smallHoppingRatio]; field_simp [ha.ne', hβpos.ne']; ring
          have hprod : 2 * β * ∑ k ∈ Finset.univ.filter (fun k : ↥Λ => l1Dist i.1 k.1 = 1), r ^ (l1Dist k.1 u.1) ≤
              a * (1 + r ^ 2) * r ^ (l1Dist i.1 u.1) := by
            calc _ ≤ 2 * β * (2 * (r⁻¹ + r) * r ^ (l1Dist i.1 u.1)) := mul_le_mul_of_nonneg_left hnn (by linarith)
              _ = (2 * β * (2 * (r⁻¹ + r))) * r ^ (l1Dist i.1 u.1) := by ring
              _ = a * (1 + r ^ 2) * r ^ (l1Dist i.1 u.1) := by rw [h2β]
          have hr2 : r ^ 2 ≤ 1 := by nlinarith
          have hle : a * (1 + r ^ 2) * r ^ (l1Dist i.1 u.1) ≤ 2 * a * r ^ (l1Dist i.1 u.1) :=
            mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hr0.le _)
          linarith
      have hlin : (2 * a - 8 * β) * S i ≤
          ∑ u : ↥Λ, (2 * a * r ^ (l1Dist i.1 u.1) -
            2 * β * ∑ k ∈ Finset.univ.filter (fun k : ↥Λ => l1Dist i.1 k.1 = 1), r ^ (l1Dist k.1 u.1)) * S u := by
        calc (2 * a - 8 * β) * S i = ∑ u : ↥Λ, (if u = i then 2 * a - 8 * β else 0) * S u := by simp
          _ ≤ _ := Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_right (hker u) (hS u)
      set A : ℝ := ∑ u : ↥Λ, r ^ (l1Dist i.1 u.1) * S u
      set B : ℝ := ∑ k ∈ Finset.univ.filter (fun k : ↥Λ => l1Dist i.1 k.1 = 1),
        ∑ u : ↥Λ, r ^ (l1Dist k.1 u.1) * S u
      have hLHS : ∑ u : ↥Λ, (2 * a * r ^ (l1Dist i.1 u.1) -
            2 * β * ∑ k ∈ Finset.univ.filter (fun k : ↥Λ => l1Dist i.1 k.1 = 1), r ^ (l1Dist k.1 u.1)) * S u =
          2 * a * A - 2 * β * B := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
        congr 1; congr 1
        dsimp only [B]; rw [Finset.sum_comm]
        congr 1; exact Finset.sum_congr rfl fun u _ => Finset.sum_mul _ _ _
      have hRHS : 2 * a * U i - 2 * β * ∑ k ∈ Finset.univ.filter (fun k : ↥Λ => l1Dist i.1 k.1 = 1), U k =
          (2 * a - 8 * β)⁻¹ * (2 * a * A - 2 * β * B) := by
        dsimp only [U, A, B]; rw [← Finset.mul_sum]; ring
      rw [hLHS] at hlin
      rw [hRHS, inv_mul_eq_div, le_div_iff₀ hm]; linarith
    intro i
    obtain ⟨i₀, _, hi₀max⟩ := Finset.exists_max_image Finset.univ (fun j : ↥Λ => f j - U j) ⟨i, Finset.mem_univ i⟩
    have hD0 : f i₀ - U i₀ ≤ 0 := by
      by_contra hpos; push Not at hpos
      have hsub : 2 * a * (f i₀ - U i₀) ≤
          2 * β * ∑ k ∈ Finset.univ.filter (fun k : ↥Λ => l1Dist i₀.1 k.1 = 1), (f k - U k) := by
        rw [Finset.sum_sub_distrib]; linarith [hineq i₀, hU_super i₀]
      have hsum_le : ∑ k ∈ Finset.univ.filter (fun k : ↥Λ => l1Dist i₀.1 k.1 = 1), (f k - U k) ≤
          4 * (f i₀ - U i₀) := by
        calc _ ≤ ∑ _k ∈ Finset.univ.filter (fun k : ↥Λ => l1Dist i₀.1 k.1 = 1), (f i₀ - U i₀) :=
              Finset.sum_le_sum fun k _ => hi₀max k (Finset.mem_univ k)
          _ = ((Finset.univ.filter fun k : ↥Λ => l1Dist i₀.1 k.1 = 1).card : ℝ) * (f i₀ - U i₀) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ 4 * (f i₀ - U i₀) := mul_le_mul_of_nonneg_right
              (by exact_mod_cast card_nn_filter_le Λ i₀) hpos.le
      nlinarith
    linarith [hi₀max i (Finset.mem_univ i)]

/-! ### 2. Volume-Uniform Moment Bounds, 2-Point Decay, and All-Degree Connected Decay -/

/-- Volume-uniform upper bound on degree-`d` moments `⟨x^α⟩_Λ` in the small-hopping regime. -/
def momentBound (a β : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | d + 2 => ((d + 1 : ℕ) : ℝ) * (2 * a - 8 * β)⁻¹ * momentBound a β d

theorem momentBound_nonneg {a lam β : ℝ} (h : IsSmallHopping2D a lam β) :
    ∀ d : ℕ, 0 ≤ momentBound a β d := by
  have hm : 0 < 2 * a - 8 * β := by linarith [h.1, h.2.2.2]
  intro d; induction d using Nat.strong_induction_on with
  | h d ih =>
    match d with
    | 0 => simp [momentBound]
    | 1 => simp [momentBound]
    | n + 2 =>
      rw [momentBound]
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (inv_nonneg.mpr hm.le)) (ih n (by omega))

private lemma sum_update_sub_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    (α : ι → ℕ) (u : ι) (hu : α u ≠ 0) :
    ∑ j : ι, Function.update α u (α u - 1) j = (∑ j : ι, α j) - 1 := by
  have h1 := Finset.add_sum_erase Finset.univ α (Finset.mem_univ u)
  have h2 := Finset.add_sum_erase Finset.univ (Function.update α u (α u - 1)) (Finset.mem_univ u)
  have her : ∑ j ∈ Finset.univ.erase u, Function.update α u (α u - 1) j =
      ∑ j ∈ Finset.univ.erase u, α j :=
    Finset.sum_congr rfl fun j hj => Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
  rw [Function.update_self, her] at h2; omega

theorem latMoment_nonneg (a : ℝ) {lam : ℝ} (hlam : 0 < lam) {β : ℝ} (hβ : 0 ≤ β)
    (Λ : Finset (ℤ × ℤ)) (α : ↥Λ → ℕ) : 0 ≤ latMoment a lam β Λ α := by
  have hprob : IsProbabilityMeasure (phi4SiteMeasure a lam) := isProbabilityMeasure_phi4SiteMeasure a hlam
  exact @gks1_nonneg ↥Λ _ (fun _ => phi4SiteMeasure a lam) (fun _ => hprob)
    (fun _ => phi4SiteMeasure_even a hlam) (fun u v => nnCoupling β u.1 v.1)
    (fun u v => nnCoupling_nonneg hβ u.1 v.1)
    (ferroIntegrable_phi4 (fun _ => a) (fun _ => lam) (fun _ => hlam) _) α

theorem clusterLatCov_nonneg (a : ℝ) {lam : ℝ} (hlam : 0 < lam) {β : ℝ} (hβ : 0 ≤ β)
    (Λ : Finset (ℤ × ℤ)) (α γ : ↥Λ → ℕ) : 0 ≤ clusterLatCov a lam β Λ α γ := by
  have hprob : IsProbabilityMeasure (phi4SiteMeasure a lam) := isProbabilityMeasure_phi4SiteMeasure a hlam
  exact @gks2_cov_nonneg ↥Λ _ (fun _ => phi4SiteMeasure a lam) (fun _ => hprob)
    (fun _ => phi4SiteMeasure_even a hlam) (fun u v => nnCoupling β u.1 v.1)
    (fun u v => nnCoupling_nonneg hβ u.1 v.1)
    (ferroIntegrable_phi4 (fun _ => a) (fun _ => lam) (fun _ => hlam) _) α γ

theorem latMoment_zero (a : ℝ) {lam : ℝ} (hlam : 0 < lam) (β : ℝ) (Λ : Finset (ℤ × ℤ)) :
    latMoment a lam β Λ 0 = 1 := by
  have hprob : IsProbabilityMeasure (phi4SiteMeasure a lam) := isProbabilityMeasure_phi4SiteMeasure a hlam
  have hν_int := ferroIntegrable_phi4 (fun _ : ↥Λ => a) (fun _ => lam) (fun _ => hlam)
    (fun u v => nnCoupling β u.1 v.1)
  have _ : IsProbabilityMeasure (ferroMeasure (fun _ : ↥Λ => phi4SiteMeasure a lam)
      (fun u v : ↥Λ => nnCoupling β u.1 v.1)) := isProbabilityMeasure_ferroMeasure hν_int
  unfold latMoment ferroMoment; simp [monomial_zero]

/-- **Volume-Uniform Moment Bound (`phi4_2d_moment_bound`):**
for every finite `Λ ⊆ ℤ²`, `IsSmallHopping2D a lam β`, and multi-index `α : ↥Λ → ℕ`,
`0 ≤ ⟨x^α⟩_Λ ≤ momentBound a β (∑ i, α i)`, completely uniform in `Λ`. -/
theorem phi4_2d_moment_bound {a lam β : ℝ} (h : IsSmallHopping2D a lam β) (Λ : Finset (ℤ × ℤ)) :
    ∀ d : ℕ, ∀ α : ↥Λ → ℕ, ∑ i : ↥Λ, α i = d →
      0 ≤ latMoment a lam β Λ α ∧ latMoment a lam β Λ α ≤ momentBound a β d := by
  have hm : 0 < 2 * a - 8 * β := by linarith [h.1, h.2.2.2]
  intro d; induction d using Nat.strong_induction_on with
  | h d ih =>
    intro α hdeg
    refine ⟨latMoment_nonneg a h.2.1 h.2.2.1 Λ α, ?_⟩
    match d with
    | 0 =>
      have hα0 : α = 0 := funext fun i => Nat.eq_zero_of_le_zero
        (hdeg ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i))
      subst hα0; rw [latMoment_zero a h.2.1 β Λ, momentBound]
    | d' + 1 =>
      have hex : ∃ i₀ : ↥Λ, 0 < α i₀ := by
        by_contra hall; push Not at hall
        have : ∑ i : ↥Λ, α i = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
        omega
      obtain ⟨i₀, hi₀⟩ := hex
      let α' : ↥Λ → ℕ := Function.update α i₀ (α i₀ - 1)
      have hα_eq : α = α' + Pi.single i₀ 1 := by
        ext j; by_cases hj : j = i₀
        · subst hj; simp only [α', Pi.add_apply, Function.update_self, Pi.single_eq_same]; omega
        · simp [α', Function.update_of_ne hj, Pi.single_eq_of_ne hj]
      have hdeg' : ∑ j : ↥Λ, α' j = d' := by
        have h1 : ∑ j : ↥Λ, α' j = (∑ j : ↥Λ, α j) - 1 := sum_update_sub_one α i₀ hi₀.ne'
        omega
      let S : ↥Λ → ℝ := fun i => if α' i = 0 then 0 else (α' i : ℝ) * latMoment a lam β Λ (Function.update α' i (α' i - 1))
      have hS_nn : ∀ u : ↥Λ, 0 ≤ S u := fun u => by
        dsimp only [S]; split_ifs <;> [exact le_rfl; exact mul_nonneg (Nat.cast_nonneg _) (latMoment_nonneg a h.2.1 h.2.2.1 Λ _)]
      have hineq : ∀ i : ↥Λ, 2 * a * latMoment a lam β Λ (α' + Pi.single i 1) ≤ S i +
          2 * β * ∑ k ∈ Finset.univ.filter (fun k : ↥Λ => l1Dist i.1 k.1 = 1),
            latMoment a lam β Λ (α' + Pi.single k 1) := fun i => by
        have hibp := phi4_lattice_ibp_moment Λ a h.2.1 β i α'
        have h3nn : 0 ≤ 4 * lam * latMoment a lam β Λ (α' + Pi.single i 3) :=
          mul_nonneg (by linarith [h.2.1]) (latMoment_nonneg a h.2.1 h.2.2.1 Λ _)
        dsimp only [S]; linarith
      have hcmp := discrete_green_comparison h Λ hS_nn hineq i₀
      rw [← hα_eq] at hcmp
      cases d' with
      | zero =>
        have hα'0 : α' = 0 := funext fun u => Nat.eq_zero_of_le_zero
          (hdeg' ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u))
        have hS0 : ∀ u : ↥Λ, S u = 0 := fun u => by simp [S, hα'0]
        simp only [hS0, mul_zero, Finset.sum_const_zero] at hcmp
        simpa [momentBound] using hcmp
      | succ m =>
        have hr0 : 0 ≤ smallHoppingRatio a β := smallHoppingRatio_nonneg h
        have hr1 : smallHoppingRatio a β ≤ 1 := (smallHoppingRatio_lt_one h).le
        have hsum_bd : ∑ u : ↥Λ, (smallHoppingRatio a β) ^ (l1Dist i₀.1 u.1) * S u ≤
            ((m + 1 : ℕ) : ℝ) * momentBound a β m := by
          calc ∑ u : ↥Λ, (smallHoppingRatio a β) ^ (l1Dist i₀.1 u.1) * S u
              ≤ ∑ u : ↥Λ, 1 * S u := Finset.sum_le_sum fun u _ =>
                mul_le_mul_of_nonneg_right (pow_le_one₀ hr0 hr1) (hS_nn u)
            _ = ∑ u : ↥Λ, S u := by simp
            _ ≤ ∑ u : ↥Λ, (α' u : ℝ) * momentBound a β m := Finset.sum_le_sum fun u _ => by
                dsimp only [S]; split_ifs with hu0
                · simp [hu0]
                · exact mul_le_mul_of_nonneg_left
                    ((ih m (by omega) _ (by rw [sum_update_sub_one α' u hu0, hdeg']; omega)).2)
                    (Nat.cast_nonneg _)
            _ = (∑ u : ↥Λ, (α' u : ℝ)) * momentBound a β m := (Finset.sum_mul _ _ _).symm
            _ = ((m + 1 : ℕ) : ℝ) * momentBound a β m := by rw [← Nat.cast_sum, hdeg']
        calc latMoment a lam β Λ α
            ≤ (2 * a - 8 * β)⁻¹ * ∑ u : ↥Λ, (smallHoppingRatio a β) ^ (l1Dist i₀.1 u.1) * S u := hcmp
          _ ≤ (2 * a - 8 * β)⁻¹ * (((m + 1 : ℕ) : ℝ) * momentBound a β m) :=
              mul_le_mul_of_nonneg_left hsum_bd (inv_nonneg.mpr hm.le)
          _ = momentBound a β (m + 2) := by rw [momentBound]; ring

/-- **2-Point Lattice Small-Hopping Exponential Decay (`phi4_2d_lattice_small_hopping_exp_decay`):**
for EVERY finite subset `Λ ⊆ ℤ²`, every `i, j ∈ Λ`, and parameters satisfying `IsSmallHopping2D a lam β`:
`0 ≤ ⟨x_i x_j⟩_Λ ≤ (2 * a - 8 * β)⁻¹ * (4 * β / a) ^ ‖i - j‖₁`, uniform in `Λ`. -/
theorem phi4_2d_lattice_small_hopping_exp_decay {a lam β : ℝ} (h : IsSmallHopping2D a lam β)
    (Λ : Finset (ℤ × ℤ)) {i j : ℤ × ℤ} (hi : i ∈ Λ) (hj : j ∈ Λ) :
    let corr := volumeMoment (fun _ => phi4SiteMeasure a lam) (nnCoupling β) Λ
      (Pi.single i 1 + Pi.single j 1)
    0 ≤ corr ∧ corr ≤ (2 * a - 8 * β)⁻¹ * (smallHoppingRatio a β) ^ (l1Dist i j) := by
  intro corr
  let i' : ↥Λ := ⟨i, hi⟩; let j' : ↥Λ := ⟨j, hj⟩
  have hcorr_eq : corr = latMoment a lam β Λ (Pi.single j' 1 + Pi.single i' 1) := by
    dsimp only [corr, volumeMoment, latMoment]; congr 1; ext u
    have h1 : (Pi.single i (1 : ℕ) : ℤ × ℤ → ℕ) u.1 = (Pi.single i' (1 : ℕ) : ↥Λ → ℕ) u := by
      by_cases hu : u = i'
      · subst hu; simp [i']
      · have hne : u.1 ≠ i := fun heq => hu (Subtype.ext heq)
        simp [Pi.single_eq_of_ne hu, Pi.single_eq_of_ne hne]
    have h2 : (Pi.single j (1 : ℕ) : ℤ × ℤ → ℕ) u.1 = (Pi.single j' (1 : ℕ) : ↥Λ → ℕ) u := by
      by_cases hu : u = j'
      · subst hu; simp [j']
      · have hne : u.1 ≠ j := fun heq => hu (Subtype.ext heq)
        simp [Pi.single_eq_of_ne hu, Pi.single_eq_of_ne hne]
    simp only [Pi.add_apply, h1, h2, add_comm]
  rw [hcorr_eq]
  refine ⟨latMoment_nonneg a h.2.1 h.2.2.1 Λ _, ?_⟩
  let S : ↥Λ → ℝ := fun u => if u = j' then 1 else 0
  have hS_nn : ∀ u : ↥Λ, 0 ≤ S u := fun u => by dsimp only [S]; split_ifs <;> norm_num
  have hineq : ∀ u : ↥Λ, 2 * a * latMoment a lam β Λ (Pi.single j' 1 + Pi.single u 1) ≤ S u +
      2 * β * ∑ k ∈ Finset.univ.filter (fun k : ↥Λ => l1Dist u.1 k.1 = 1),
        latMoment a lam β Λ (Pi.single j' 1 + Pi.single k 1) := fun u => by
    have hibp := phi4_lattice_ibp_moment Λ a h.2.1 β u (Pi.single j' 1)
    have h3nn : 0 ≤ 4 * lam * latMoment a lam β Λ (Pi.single j' 1 + Pi.single u 3) :=
      mul_nonneg (by linarith [h.2.1]) (latMoment_nonneg a h.2.1 h.2.2.1 Λ _)
    have hSu : (if (Pi.single j' (1 : ℕ) : ↥Λ → ℕ) u = 0 then 0 else
        ((Pi.single j' (1 : ℕ) : ↥Λ → ℕ) u : ℝ) *
          latMoment a lam β Λ (Function.update (Pi.single j' (1 : ℕ) : ↥Λ → ℕ) u
            ((Pi.single j' (1 : ℕ) : ↥Λ → ℕ) u - 1))) = S u := by
      by_cases huj : u = j'
      · subst huj
        have hupd : Function.update (Pi.single j' (1 : ℕ) : ↥Λ → ℕ) j' 0 = 0 := by
          ext v; by_cases hv : v = j'
          · subst hv; simp
          · simp [Function.update_of_ne hv, Pi.single_eq_of_ne hv]
        simp only [Pi.single_eq_same, Nat.one_ne_zero, ↓reduceIte, Nat.cast_one, Nat.sub_self,
          one_mul, hupd, latMoment_zero a h.2.1 β Λ, S]
      · simp [S, huj]
    rw [hSu] at hibp; linarith
  have hcmp := discrete_green_comparison h Λ hS_nn hineq i'
  have hsum : ∑ u : ↥Λ, (smallHoppingRatio a β) ^ (l1Dist i'.1 u.1) * S u =
      (smallHoppingRatio a β) ^ (l1Dist i j) := by
    rw [Finset.sum_eq_single j']
    · simp [S, i', j']
    · intro u _ huj; simp [S, huj]
    · intro hj'; exact absurd (Finset.mem_univ j') hj'
  simpa only [hsum] using hcmp

/-- Explicit volume-uniform prefactor for connected correlation decay of multi-indices of total
degrees `d₁` and `d₂`. -/
def covDecayConst (a β : ℝ) : ℕ → ℕ → ℝ
  | 0, _ => 0
  | 1, d₂ => (2 * a - 8 * β)⁻¹ * (d₂ : ℝ) * momentBound a β (d₂ - 1)
  | k + 2, d₂ => (2 * a - 8 * β)⁻¹ *
      (((k + 1 : ℕ) : ℝ) * covDecayConst a β k d₂ + (d₂ : ℝ) * momentBound a β (k + d₂))

theorem covDecayConst_nonneg {a lam β : ℝ} (h : IsSmallHopping2D a lam β) :
    ∀ d₁ d₂ : ℕ, 0 ≤ covDecayConst a β d₁ d₂ := by
  have hm : 0 < 2 * a - 8 * β := by linarith [h.1, h.2.2.2]
  intro d₁ d₂; induction d₁ using Nat.strong_induction_on with
  | h d₁ ih =>
    match d₁ with
    | 0 => simp [covDecayConst]
    | 1 => rw [covDecayConst]; exact mul_nonneg (mul_nonneg (inv_nonneg.mpr hm.le) (Nat.cast_nonneg _)) (momentBound_nonneg h _)
    | k + 2 =>
      rw [covDecayConst]
      exact mul_nonneg (inv_nonneg.mpr hm.le)
        (add_nonneg (mul_nonneg (Nat.cast_nonneg _) (ih k (by omega)))
          (mul_nonneg (Nat.cast_nonneg _) (momentBound_nonneg h _)))

/-- **General Multi-Point Connected Correlation Exponential Decay (`phi4_2d_lattice_small_hopping_cov_exp_decay`):**
for EVERY finite subset `Λ ⊆ ℤ²`, `IsSmallHopping2D a lam β`, any multi-indices `α, γ : ↥Λ → ℕ`
separated by `L¹` distance at least `D : ℕ` (`∀ u v, α u ≠ 0 → γ v ≠ 0 → D ≤ l1Dist u.1 v.1`),
`0 ≤ clusterLatCov a lam β Λ α γ ≤ covDecayConst a β (∑ u, α u) (∑ v, γ v) * (4 * β / a) ^ D`,
completely uniform in `Λ`. -/
theorem phi4_2d_lattice_small_hopping_cov_exp_decay {a lam β : ℝ} (h : IsSmallHopping2D a lam β)
    (Λ : Finset (ℤ × ℤ)) :
    ∀ d₁ : ℕ, ∀ (α γ : ↥Λ → ℕ) (D : ℕ),
      ∑ u : ↥Λ, α u = d₁ →
      (∀ u v : ↥Λ, α u ≠ 0 → γ v ≠ 0 → D ≤ l1Dist u.1 v.1) →
      0 ≤ clusterLatCov a lam β Λ α γ ∧
        clusterLatCov a lam β Λ α γ ≤ covDecayConst a β d₁ (∑ v : ↥Λ, γ v) * (smallHoppingRatio a β) ^ D := by
  have hm : 0 < 2 * a - 8 * β := by linarith [h.1, h.2.2.2]
  have hr0 : 0 ≤ smallHoppingRatio a β := smallHoppingRatio_nonneg h
  have hr1 : smallHoppingRatio a β ≤ 1 := (smallHoppingRatio_lt_one h).le
  intro d₁; induction d₁ using Nat.strong_induction_on with
  | h d₁ ih =>
    intro α γ D hdeg1 hsep
    set d₂ := ∑ v : ↥Λ, γ v
    refine ⟨clusterLatCov_nonneg a h.2.1 h.2.2.1 Λ α γ, ?_⟩
    match d₁ with
    | 0 =>
      have hα0 : α = 0 := funext fun u => Nat.eq_zero_of_le_zero
        (hdeg1 ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u))
      subst hα0; simp [clusterLatCov, latMoment_zero a h.2.1 β Λ, covDecayConst]
    | d' + 1 =>
      have hex : ∃ i₀ : ↥Λ, 0 < α i₀ := by
        by_contra hall; push Not at hall
        have : ∑ i : ↥Λ, α i = 0 := Finset.sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (hall i)
        omega
      obtain ⟨i₀, hi₀⟩ := hex
      let α' : ↥Λ → ℕ := Function.update α i₀ (α i₀ - 1)
      have hα_eq : α = α' + Pi.single i₀ 1 := by
        ext j; by_cases hj : j = i₀
        · subst hj; simp only [α', Pi.add_apply, Function.update_self, Pi.single_eq_same]; omega
        · simp [α', Function.update_of_ne hj, Pi.single_eq_of_ne hj]
      have hdeg' : ∑ j : ↥Λ, α' j = d' := by
        have h1 : ∑ j : ↥Λ, α' j = (∑ j : ↥Λ, α j) - 1 := sum_update_sub_one α i₀ hi₀.ne'
        omega
      have hα'_sub : ∀ u : ↥Λ, α' u ≠ 0 → α u ≠ 0 := fun u hu => by
        by_cases hui : u = i₀
        · subst hui; omega
        · dsimp only [α'] at hu; rwa [Function.update_of_ne hui] at hu
      let S₁ : ↥Λ → ℝ := fun u => if α' u = 0 then 0 else (α' u : ℝ) * clusterLatCov a lam β Λ (Function.update α' u (α' u - 1)) γ
      let S₂ : ↥Λ → ℝ := fun u => if γ u = 0 then 0 else (γ u : ℝ) * latMoment a lam β Λ (α' + Function.update γ u (γ u - 1))
      have hS₁_nn : ∀ u, 0 ≤ S₁ u := fun u => by
        dsimp only [S₁]; split_ifs <;> [exact le_rfl; exact mul_nonneg (Nat.cast_nonneg _) (clusterLatCov_nonneg a h.2.1 h.2.2.1 Λ _ _)]
      have hS₂_nn : ∀ u, 0 ≤ S₂ u := fun u => by
        dsimp only [S₂]; split_ifs <;> [exact le_rfl; exact mul_nonneg (Nat.cast_nonneg _) (latMoment_nonneg a h.2.1 h.2.2.1 Λ _)]
      have hcmp := discrete_green_comparison h Λ (fun u => add_nonneg (hS₁_nn u) (hS₂_nn u))
        (fun i => phi4_lattice_cov_le Λ a h.2.1 h.2.2.1 i α' γ) i₀
      rw [← hα_eq] at hcmp
      have hsum₂ : ∑ u : ↥Λ, (smallHoppingRatio a β) ^ (l1Dist i₀.1 u.1) * S₂ u ≤
          (d₂ : ℝ) * momentBound a β (d' + d₂ - 1) * (smallHoppingRatio a β) ^ D := by
        calc ∑ u : ↥Λ, (smallHoppingRatio a β) ^ (l1Dist i₀.1 u.1) * S₂ u
            ≤ ∑ u : ↥Λ, (smallHoppingRatio a β) ^ D * ((γ u : ℝ) * momentBound a β (d' + d₂ - 1)) := by
              refine Finset.sum_le_sum fun u _ => ?_
              dsimp only [S₂]; split_ifs with hu0
              · simp [hu0]
              · have hpow : (smallHoppingRatio a β) ^ (l1Dist i₀.1 u.1) ≤ (smallHoppingRatio a β) ^ D :=
                  pow_le_pow_of_le_one hr0 hr1 (hsep i₀ u hi₀.ne' hu0)
                have hdeg_sum : ∑ j : ↥Λ, (α' + Function.update γ u (γ u - 1)) j = d' + d₂ - 1 := by
                  simp only [Pi.add_apply]
                  rw [Finset.sum_add_distrib, hdeg', sum_update_sub_one γ u hu0]
                  have hγpos : 1 ≤ ∑ v : ↥Λ, γ v := le_trans (Nat.pos_of_ne_zero hu0)
                    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u))
                  omega
                exact mul_le_mul hpow
                  (mul_le_mul_of_nonneg_left (phi4_2d_moment_bound h Λ _ _ hdeg_sum).2 (Nat.cast_nonneg _))
                  (mul_nonneg (Nat.cast_nonneg _) (latMoment_nonneg a h.2.1 h.2.2.1 Λ _)) (pow_nonneg hr0 _)
          _ = (smallHoppingRatio a β) ^ D * ((∑ u : ↥Λ, (γ u : ℝ)) * momentBound a β (d' + d₂ - 1)) := by
              rw [← Finset.mul_sum, ← Finset.sum_mul]
          _ = (d₂ : ℝ) * momentBound a β (d' + d₂ - 1) * (smallHoppingRatio a β) ^ D := by
              rw [← Nat.cast_sum]; ring
      cases d' with
      | zero =>
        have hα'0 : α' = 0 := funext fun u => Nat.eq_zero_of_le_zero
          (hdeg' ▸ Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u))
        have hS₁0 : ∀ u, S₁ u = 0 := fun u => by simp [S₁, hα'0]
        simp only [hS₁0, zero_add] at hcmp
        calc clusterLatCov a lam β Λ α γ
            ≤ (2 * a - 8 * β)⁻¹ * ∑ u : ↥Λ, (smallHoppingRatio a β) ^ (l1Dist i₀.1 u.1) * S₂ u := hcmp
          _ ≤ (2 * a - 8 * β)⁻¹ * ((d₂ : ℝ) * momentBound a β (0 + d₂ - 1) * (smallHoppingRatio a β) ^ D) :=
              mul_le_mul_of_nonneg_left hsum₂ (inv_nonneg.mpr hm.le)
          _ = covDecayConst a β 1 d₂ * (smallHoppingRatio a β) ^ D := by
              rw [covDecayConst]; simp only [zero_add]; ring
      | succ k =>
        have hsum₁ : ∑ u : ↥Λ, (smallHoppingRatio a β) ^ (l1Dist i₀.1 u.1) * S₁ u ≤
            ((k + 1 : ℕ) : ℝ) * covDecayConst a β k d₂ * (smallHoppingRatio a β) ^ D := by
          calc ∑ u : ↥Λ, (smallHoppingRatio a β) ^ (l1Dist i₀.1 u.1) * S₁ u
              ≤ ∑ u : ↥Λ, 1 * S₁ u := Finset.sum_le_sum fun u _ =>
                mul_le_mul_of_nonneg_right (pow_le_one₀ hr0 hr1) (hS₁_nn u)
            _ = ∑ u : ↥Λ, S₁ u := by simp
            _ ≤ ∑ u : ↥Λ, (α' u : ℝ) * (covDecayConst a β k d₂ * (smallHoppingRatio a β) ^ D) := by
                refine Finset.sum_le_sum fun u _ => ?_
                dsimp only [S₁]; split_ifs with hu0
                · simp [hu0]
                · refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
                  have hsep_u : ∀ x y : ↥Λ, Function.update α' u (α' u - 1) x ≠ 0 → γ y ≠ 0 →
                      D ≤ l1Dist x.1 y.1 := fun x y hx hy => hsep x y (hα'_sub x (by
                        by_cases hxu : x = u
                        · subst hxu; exact hu0
                        · rwa [Function.update_of_ne hxu] at hx)) hy
                  exact (ih k (by omega) _ γ D (by rw [sum_update_sub_one α' u hu0, hdeg']; omega) hsep_u).2
            _ = (∑ u : ↥Λ, (α' u : ℝ)) * (covDecayConst a β k d₂ * (smallHoppingRatio a β) ^ D) :=
                (Finset.sum_mul _ _ _).symm
            _ = ((k + 1 : ℕ) : ℝ) * covDecayConst a β k d₂ * (smallHoppingRatio a β) ^ D := by
                rw [← Nat.cast_sum, hdeg']; ring
        have hsplit : ∑ u : ↥Λ, (smallHoppingRatio a β) ^ (l1Dist i₀.1 u.1) * (S₁ u + S₂ u) =
            (∑ u : ↥Λ, (smallHoppingRatio a β) ^ (l1Dist i₀.1 u.1) * S₁ u) +
            (∑ u : ↥Λ, (smallHoppingRatio a β) ^ (l1Dist i₀.1 u.1) * S₂ u) := by
          simp_rw [mul_add]; exact Finset.sum_add_distrib
        rw [hsplit] at hcmp
        rw [show k + 1 + d₂ - 1 = k + d₂ by omega] at hsum₂
        calc clusterLatCov a lam β Λ α γ
            ≤ (2 * a - 8 * β)⁻¹ *
                (((k + 1 : ℕ) : ℝ) * covDecayConst a β k d₂ * (smallHoppingRatio a β) ^ D +
                 (d₂ : ℝ) * momentBound a β (k + d₂) * (smallHoppingRatio a β) ^ D) :=
              hcmp.trans (mul_le_mul_of_nonneg_left (add_le_add hsum₁ hsum₂) (inv_nonneg.mpr hm.le))
          _ = covDecayConst a β (k + 2) d₂ * (smallHoppingRatio a β) ^ D := by
              rw [covDecayConst]; ring

end

end SymmetryPhysics.QFT2D.Phi42D
