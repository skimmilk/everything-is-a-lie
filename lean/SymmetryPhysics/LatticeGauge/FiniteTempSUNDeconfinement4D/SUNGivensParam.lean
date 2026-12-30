/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.CompactLie.Classical.SUNExteriorGivens
import SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D.SUNGeometryAndCenter

/-!
# Bounded-Domain `(N² - 1)`-Parameter Surjective Givens Factorization of `CompactSU N`

Constructs the explicit `(N² - 1)`-parameter Givens map `givensMap` from `[-2π, 2π]^{N² - 1}`
onto `CompactSU N` (`N ≥ 2`) using `N(N - 1)/2` two-parameter `(i, j)`-plane Givens blocks
`suNGivens2` and `N - 1` maximal-torus angles `suNTorus`:

- `suNGivens2`: 2-parameter `(i, j)`-plane Givens block in `CompactSU N`.
- `orderedUpperPairs`, `card_upperPairs`: explicit list of `N(N - 1)/2` pairs `(k, m)` (`k < m`)
  with `2 * card + (N - 1) = N² - 1`.
- `exists_givens_param`: every `U ∈ CompactSU N` lies in the image of `[-2π, 2π]^{N² - 1}`.
-/

namespace SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D

open SymmetryPhysics.CompactLie
open scoped BigOperators Matrix Real

noncomputable section

private lemma givens2_norm (t φ : ℝ) :
    (Real.cos t : ℂ) * star (Real.cos t : ℂ) +
      ((Real.sin t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) *
        star ((Real.sin t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) = 1 := by
  have hexp : Complex.exp ((φ : ℂ) * Complex.I) * star (Complex.exp ((φ : ℂ) * Complex.I)) = 1 := by
    rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]; simp [Complex.conj_I]
  rw [Complex.star_def, Complex.conj_ofReal, map_mul, Complex.conj_ofReal]
  have hre : (Real.cos t : ℂ) * (Real.cos t : ℂ) + (Real.sin t : ℂ) * (Real.sin t : ℂ) = 1 := by
    rw [← sq, ← sq]; exact_mod_cast Real.cos_sq_add_sin_sq t
  calc (Real.cos t : ℂ) * (Real.cos t : ℂ) +
        ((Real.sin t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) *
          ((Real.sin t : ℂ) * (starRingEnd ℂ) (Complex.exp ((φ : ℂ) * Complex.I)))
      = (Real.cos t : ℂ) * (Real.cos t : ℂ) +
        (Real.sin t : ℂ) * (Real.sin t : ℂ) *
          (Complex.exp ((φ : ℂ) * Complex.I) * star (Complex.exp ((φ : ℂ) * Complex.I))) := by
          rw [Complex.star_def]; ring
    _ = 1 := by rw [hexp, mul_one, hre]

/-- Two-parameter `(i, j)`-plane Givens block in `CompactSU N`. -/
def suNGivens2 {N : ℕ} (i j : Fin N) (hij : i ≠ j) (t φ : ℝ) : CompactSU N :=
  suNBlock i j hij (Real.cos t) ((Real.sin t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) (givens2_norm t φ)

/-- Explicit upper-triangular pair list (ordered by row `k`, then column `m > k`). -/
def orderedUpperPairs (N : ℕ) : List { p : Fin N × Fin N // p.1.1 < p.2.1 } :=
  (List.finRange N).flatMap fun k =>
    ((List.finRange N).filter (fun m => decide (k.1 < m.1))).attach.map fun ⟨m, hm⟩ =>
      ⟨(k, m), of_decide_eq_true (List.mem_filter.mp hm).2⟩

lemma orderedUpperPairs_nodup (N : ℕ) : (orderedUpperPairs N).Nodup := by
  unfold orderedUpperPairs
  rw [List.nodup_flatMap]
  refine ⟨fun k _ => ?_, ?_⟩
  · refine (List.nodup_attach.mpr ((List.nodup_finRange N).filter _)).map fun ⟨m₁, _⟩ ⟨m₂, _⟩ h => ?_
    have h12 : m₁ = m₂ := by simpa using congrArg (fun x => x.1.2) h
    exact Subtype.ext h12
  · refine (List.nodup_finRange N).imp_of_mem fun {k₁ k₂} _ _ hne => ?_
    intro x hx₁ hx₂
    rcases List.mem_map.mp hx₁ with ⟨⟨m₁, _⟩, _, rfl⟩
    rcases List.mem_map.mp hx₂ with ⟨⟨m₂, _⟩, _, hEq⟩
    have h12 : k₁ = k₂ := by simpa using congrArg (fun x => x.1.1) hEq.symm
    exact hne h12

lemma mem_orderedUpperPairs (N : ℕ) (p : { p : Fin N × Fin N // p.1.1 < p.2.1 }) :
    p ∈ orderedUpperPairs N := by
  unfold orderedUpperPairs
  rw [List.mem_flatMap]
  refine ⟨p.1.1, List.mem_finRange _, List.mem_map.mpr ?_⟩
  have hm : p.1.2 ∈ (List.finRange N).filter (fun m => decide (p.1.1.1 < m.1)) :=
    List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true p.2⟩
  exact ⟨⟨p.1.2, hm⟩, List.mem_attach _ _, by rcases p with ⟨⟨a, b⟩, h⟩; rfl⟩

lemma card_upperPairs (N : ℕ) :
    2 * Fintype.card { p : Fin N × Fin N // p.1.1 < p.2.1 } + (N - 1) = N * N - 1 := by
  have hlen : Fintype.card { p : Fin N × Fin N // p.1.1 < p.2.1 } =
      ∑ k : Fin N, (N - 1 - k.1) := by
    rw [Fintype.card_subtype]
    have h2 : (Finset.univ : Finset (Fin N × Fin N)).filter (fun p => p.1.1 < p.2.1) =
        Finset.univ.biUnion fun k : Fin N =>
          ((Finset.univ : Finset (Fin N)).filter fun m => k.1 < m.1).map
            ⟨fun m => (k, m), fun _ _ h => (Prod.mk.inj h).2⟩ := by
      ext ⟨k, m⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion,
        Finset.mem_map]
      exact ⟨fun h => ⟨k, ⟨m, h, rfl⟩⟩, by rintro ⟨a, b, hab, hEq⟩; cases hEq; exact hab⟩
    rw [h2, Finset.card_biUnion (fun k₁ _ k₂ _ hne => Finset.disjoint_left.mpr fun p h1 h2 => by
      simp only [Finset.mem_map] at h1 h2
      rcases h1 with ⟨_, _, rfl⟩; rcases h2 with ⟨_, _, hEq⟩; exact hne (Prod.mk.inj hEq).1.symm)]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.card_map]
    refine (Finset.card_bij (fun m _ => m.1 - (k.1 + 1))
      (fun m hm => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hm).2; have := m.2; omega))
      (fun a ha b hb hEq => Fin.ext (by
        have := (Finset.mem_filter.mp ha).2; have := (Finset.mem_filter.mp hb).2; omega))
      (fun r hr => ⟨⟨k.1 + 1 + r, by have := Finset.mem_range.mp hr; omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩, by dsimp; omega⟩)).trans
      (Finset.card_range _)
  rw [hlen]
  cases N with
  | zero => simp
  | succ m =>
    have hsum : 2 * ∑ k : Fin (m + 1), (m - k.1) = m * (m + 1) := by
      have hrev : (∑ k : Fin (m + 1), (m - k.1)) = ∑ k : Fin (m + 1), k.1 :=
        Finset.sum_bij (fun k _ => ⟨m - k.1, by omega⟩) (fun _ _ => Finset.mem_univ _)
          (fun a _ b _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
          (fun k _ => ⟨⟨m - k.1, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
          (fun _ _ => rfl)
      have hadd : (∑ k : Fin (m + 1), (m - k.1)) + (∑ k : Fin (m + 1), k.1) = m * (m + 1) := by
        rw [← Finset.sum_add_distrib]
        calc ∑ k : Fin (m + 1), (m - k.1 + k.1) = ∑ _k : Fin (m + 1), m :=
              Finset.sum_congr rfl fun k _ => Nat.sub_add_cancel (Nat.le_of_lt_succ k.2)
          _ = (m + 1) * m := by simp
          _ = m * (m + 1) := mul_comm _ _
      omega
    have hsub : ∀ k : Fin (m + 1), m + 1 - 1 - k.1 = m - k.1 := fun k => by omega
    simp_rw [hsub, hsum]
    have hEq : m * (m + 1) + (m + 1 - 1) = (m + 1) * (m + 1) - 1 := by
      have : (m + 1) * (m + 1) = m * (m + 1) + m + 1 := by ring
      omega
    exact hEq

/-- Product of inverse 2-parameter Givens blocks along `orderedUpperPairs N` times `suNTorus N θ`. -/
def givensMap {N : ℕ} (t φ : { p : Fin N × Fin N // p.1.1 < p.2.1 } → ℝ)
    (θ : Fin (N - 1) → ℝ) : CompactSU N :=
  (orderedUpperPairs N).foldr
    (fun p acc => (suNGivens2 p.1.1 p.1.2 (ne_of_lt p.2) (t p) (φ p))⁻¹ * acc)
    (suNTorus N θ)

private lemma complex_norm_sq_eq_mul_star (z : ℂ) : ((‖z‖ ^ 2 : ℝ) : ℂ) = z * star z := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma givens_elim_step (x y : ℂ) :
    ∃ t φ : ℝ, |t| ≤ 2 * Real.pi ∧ |φ| ≤ 2 * Real.pi ∧
      -star ((Real.sin t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) * x +
        star (Real.cos t : ℂ) * y = 0 := by
  let r : ℝ := Real.sqrt (‖x‖ ^ 2 + ‖y‖ ^ 2)
  by_cases hr : r = 0
  · have hsq : ‖x‖ ^ 2 + ‖y‖ ^ 2 = 0 := (Real.sqrt_eq_zero (by positivity)).mp hr
    have hx0 : x = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg x, norm_nonneg y])
    have hy0 : y = 0 := norm_eq_zero.mp (by nlinarith [norm_nonneg x, norm_nonneg y])
    exact ⟨0, 0, by simp [Real.pi_nonneg], by simp [Real.pi_nonneg], by simp [hx0, hy0]⟩
  · have hrpos : 0 < r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr)
    have hr2 : r ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 := Real.sq_sqrt (by positivity)
    have hxr : ‖x‖ / r ≤ 1 := (div_le_one hrpos).mpr (by nlinarith [norm_nonneg x, norm_nonneg y])
    let t : ℝ := Real.arccos (‖x‖ / r)
    let φ : ℝ := x.arg - y.arg
    have ht_lo : 0 ≤ t := Real.arccos_nonneg _
    have ht_hi : t ≤ Real.pi := Real.arccos_le_pi _
    have hcos : Real.cos t = ‖x‖ / r := Real.cos_arccos (by linarith [div_nonneg (norm_nonneg x) hrpos.le]) hxr
    have hsin : Real.sin t = ‖y‖ / r := by
      rw [Real.sin_arccos]
      have h1 : 1 - (‖x‖ / r) ^ 2 = (‖y‖ / r) ^ 2 := by field_simp [hrpos.ne']; linarith
      rw [h1, Real.sqrt_sq (div_nonneg (norm_nonneg y) hrpos.le)]
    have hφ_bd : |φ| ≤ 2 * Real.pi := by
      have h1 := Complex.neg_pi_lt_arg x; have h2 := Complex.arg_le_pi x
      have h3 := Complex.neg_pi_lt_arg y; have h4 := Complex.arg_le_pi y
      rw [abs_le]; constructor <;> linarith
    refine ⟨t, φ, by rw [abs_of_nonneg ht_lo]; linarith [Real.pi_pos], hφ_bd, ?_⟩
    rw [hcos, hsin, Complex.star_def, map_mul, Complex.conj_ofReal,
      Complex.conj_ofReal, ← Complex.exp_conj]
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg]
    have hx_pol := Complex.norm_mul_exp_arg_mul_I x
    have hy_pol := Complex.norm_mul_exp_arg_mul_I y
    have hexp : Complex.exp (-((φ : ℂ) * Complex.I)) * Complex.exp ((x.arg : ℂ) * Complex.I) =
        Complex.exp ((y.arg : ℂ) * Complex.I) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [φ]; push_cast; ring
    calc -(((‖y‖ / r : ℝ) : ℂ) * Complex.exp (-((φ : ℂ) * Complex.I))) * x +
          ((‖x‖ / r : ℝ) : ℂ) * y
        = -(((‖y‖ / r : ℝ) : ℂ) * Complex.exp (-((φ : ℂ) * Complex.I))) *
            ((‖x‖ : ℂ) * Complex.exp ((x.arg : ℂ) * Complex.I)) +
          ((‖x‖ / r : ℝ) : ℂ) * ((‖y‖ : ℂ) * Complex.exp ((y.arg : ℂ) * Complex.I)) := by
          rw [hx_pol, hy_pol]
      _ = -(((‖y‖ / r : ℝ) : ℂ) * (‖x‖ : ℂ)) *
            (Complex.exp (-((φ : ℂ) * Complex.I)) * Complex.exp ((x.arg : ℂ) * Complex.I)) +
          ((‖x‖ / r : ℝ) : ℂ) * (‖y‖ : ℂ) * Complex.exp ((y.arg : ℂ) * Complex.I) := by ring
      _ = 0 := by rw [hexp]; push_cast; ring

private lemma suNGivens2_mul_apply {N : ℕ} (fk fm : Fin N) (hkm : fk ≠ fm) (t φ : ℝ)
    (M : CompactSU N) (row col : Fin N) :
    (suNGivens2 fk fm hkm t φ * M).1 row col =
      if row = fk then (Real.cos t : ℂ) * M.1 fk col +
        ((Real.sin t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) * M.1 fm col
      else if row = fm then
        -star ((Real.sin t : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) * M.1 fk col +
          star (Real.cos t : ℂ) * M.1 fm col
      else M.1 row col := by
  change ((suNGivens2 fk fm hkm t φ).1 * M.1) row col = _; rw [Matrix.mul_apply]
  by_cases hrfk : row = fk
  · subst hrfk
    rw [if_pos rfl, ← Finset.sum_subset (Finset.subset_univ ({row, fm} : Finset (Fin N)))
        (fun c _ hc => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc; simp [suNGivens2, suNBlock, hc.1, hc.2, Ne.symm hc.1]),
      Finset.sum_pair hkm]; simp [suNGivens2, suNBlock, hkm.symm]
  · by_cases hrfm : row = fm
    · subst hrfm
      rw [if_neg hrfk, if_pos rfl, ← Finset.sum_subset (Finset.subset_univ ({fk, row} : Finset (Fin N)))
          (fun c _ hc => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc; simp [suNGivens2, suNBlock, hrfk, hc.1, hc.2, Ne.symm hc.2]),
        Finset.sum_pair hkm]; simp [suNGivens2, suNBlock, hkm, hkm.symm]
    · rw [if_neg hrfk, if_neg hrfm, Finset.sum_eq_single row
        (fun c _ hcr => by simp [suNGivens2, suNBlock, hrfk, hrfm, Ne.symm hcr])
        (fun h0 => absurd (Finset.mem_univ _) h0)]; simp [suNGivens2, suNBlock, hrfk, hrfm]

private lemma foldl_mul_right {N : ℕ} {α : Type*} (f : α → CompactSU N) :
    ∀ (xs : List α) (acc : CompactSU N),
      xs.foldl (fun a p => f p * a) acc = xs.foldl (fun a p => f p * a) 1 * acc
  | [], acc => by simp
  | x :: xs, acc => by
      simp only [List.foldl_cons, mul_one]
      rw [foldl_mul_right f xs, foldl_mul_right f xs (f x), mul_assoc]

private lemma foldr_inv_foldl {N : ℕ} {α : Type*} (f : α → CompactSU N) :
    ∀ (xs : List α) (A : CompactSU N),
      xs.foldr (fun p acc => (f p)⁻¹ * acc) (xs.foldl (fun acc p => f p * acc) 1 * A) = A
  | [], A => by simp
  | x :: xs, A => by
      simp only [List.foldr_cons, List.foldl_cons, mul_one]
      rw [foldl_mul_right f xs (f x), mul_assoc, foldr_inv_foldl f xs, inv_mul_cancel_left]

private lemma foldl_congr_mem {α : Type*} {G : Type*} (f₁ f₂ : α → G → G) :
    ∀ (xs : List α) (acc : G), (∀ x ∈ xs, ∀ a, f₁ x a = f₂ x a) →
      xs.foldl (fun a x => f₁ x a) acc = xs.foldl (fun a x => f₂ x a) acc
  | [], _, _ => rfl
  | x :: xs, acc, h => by
      simp only [List.foldl_cons]
      rw [h x List.mem_cons_self]
      exact foldl_congr_mem f₁ f₂ xs _ fun y hy => h y (List.mem_cons_of_mem _ hy)

private def givensRowOf {N : ℕ} (a : Fin N) : List { p : Fin N × Fin N // p.1.1 < p.2.1 } :=
  ((List.finRange N).filter (fun m => decide (a.1 < m.1))).attach.map fun ⟨m, hm⟩ =>
    ⟨(a, m), of_decide_eq_true (List.mem_filter.mp hm).2⟩

private lemma exists_givens_diag {N : ℕ} (U : CompactSU N) :
    ∀ (k : ℕ), k ≤ N →
      ∃ (t φ : { p : Fin N × Fin N // p.1.1 < p.2.1 } → ℝ),
        (∀ p, |t p| ≤ 2 * Real.pi ∧ |φ p| ≤ 2 * Real.pi) ∧
        let g : CompactSU N := (((List.finRange N).take k).flatMap givensRowOf).foldl
          (fun acc p => suNGivens2 p.1.1 p.1.2 (ne_of_lt p.2) (t p) (φ p) * acc) 1
        ∀ a b : Fin N, a ≠ b → (a.1 < k ∨ b.1 < k) → (g * U).1 a b = 0 := by
    intro k; induction k with
    | zero => intro _; exact ⟨fun _ => 0, fun _ => 0, fun _ => ⟨by simp [Real.pi_nonneg], by simp [Real.pi_nonneg]⟩, fun _ _ _ h => by omega⟩
    | succ k ih =>
      intro hkN; obtain ⟨t₀, φ₀, hbd₀, hM₀⟩ := ih (by omega)
      let fk : Fin N := ⟨k, by omega⟩
      let rowList := givensRowOf fk
      let prefList := ((List.finRange N).take k).flatMap givensRowOf
      let g₀ : CompactSU N := prefList.foldl (fun acc p => suNGivens2 p.1.1 p.1.2 (ne_of_lt p.2) (t₀ p) (φ₀ p) * acc) 1
      let M₀ : CompactSU N := g₀ * U
      have hcol : ∀ (s : ℕ) (hs : s ≤ rowList.length),
          ∃ (t φ : { p : Fin N × Fin N // p.1.1 < p.2.1 } → ℝ),
            (∀ p, p.1.1.1 < k → t p = t₀ p ∧ φ p = φ₀ p) ∧
            (∀ p, |t p| ≤ 2 * Real.pi ∧ |φ p| ≤ 2 * Real.pi) ∧
            let g₁ : CompactSU N := (rowList.take s).foldl
              (fun acc p => suNGivens2 p.1.1 p.1.2 (ne_of_lt p.2) (t p) (φ p) * acc) 1
            (∀ a b : Fin N, a ≠ b → (a.1 < k ∨ b.1 < k) → (g₁ * M₀).1 a b = 0) ∧
            (∀ idx : Fin s, (g₁ * M₀).1 (rowList[idx.1]'(by omega)).1.2 fk = 0) := by
        intro s; induction s with
        | zero =>
          intro _; exact ⟨t₀, φ₀, fun _ _ => ⟨rfl, rfl⟩, hbd₀, fun a b hab hlt => by simpa [M₀] using hM₀ a b hab hlt, fun idx => Fin.elim0 idx⟩
        | succ s ihs =>
          intro hs; obtain ⟨t₁, φ₁, hkeep, hbd₁, hprev, hzero⟩ := ihs (by omega)
          let p_s := rowList[s]'(by omega)
          have hp_row : p_s.1.1 = fk := by
            rcases List.mem_map.mp (List.getElem_mem (l := rowList) (n := s) (by omega)) with ⟨⟨m, _⟩, _, hEq⟩
            exact congrArg (fun x => x.1.1) hEq.symm
          let fm : Fin N := p_s.1.2
          have hkm_ne : fk ≠ fm := by rw [← hp_row]; exact ne_of_lt p_s.2
          let g₁ : CompactSU N := (rowList.take s).foldl
            (fun acc p => suNGivens2 p.1.1 p.1.2 (ne_of_lt p.2) (t₁ p) (φ₁ p) * acc) 1
          let M : CompactSU N := g₁ * M₀
          obtain ⟨ts, φs, hts, hφs, hy0⟩ := givens_elim_step (M.1 fk fk) (M.1 fm fk)
          let t₂ := Function.update t₁ p_s ts
          let φ₂ := Function.update φ₁ p_s φs
          have hnotInTake : p_s ∉ rowList.take s := by
            have hnd : rowList.Nodup :=
              (List.nodup_attach.mpr ((List.nodup_finRange N).filter _)).map fun ⟨m₁, _⟩ ⟨m₂, _⟩ h => by
                have h12 : m₁ = m₂ := by simpa using congrArg (fun x => x.1.2) h
                exact Subtype.ext h12
            intro hmem; rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, hjEq⟩
            rw [List.getElem_take] at hjEq
            have hjlt : j < s := by simp at hj; exact hj.1
            have hfin : (⟨j, by omega⟩ : Fin rowList.length) = ⟨s, by omega⟩ :=
              (List.nodup_iff_injective_getElem.mp hnd) hjEq
            have := congrArg Fin.val hfin; dsimp at this; omega
          have hfoldEq : (rowList.take s).foldl (fun acc p => suNGivens2 p.1.1 p.1.2 (ne_of_lt p.2) (t₂ p) (φ₂ p) * acc) 1 = g₁ :=
            foldl_congr_mem _ _ _ 1 fun q hq a => by
              have hne : q ≠ p_s := fun h => hnotInTake (h ▸ hq)
              simp [t₂, φ₂, hne]
          let B : CompactSU N := suNGivens2 fk fm hkm_ne ts φs
          have hBfold : (rowList.take (s + 1)).foldl
              (fun acc p => suNGivens2 p.1.1 p.1.2 (ne_of_lt p.2) (t₂ p) (φ₂ p) * acc) 1 = B * g₁ := by
            rw [List.take_succ_eq_append_getElem (by omega), List.foldl_append, List.foldl_cons, List.foldl_nil, hfoldEq]
            dsimp only [B, t₂, φ₂, fm]; rw [Function.update_self, Function.update_self]
            have hB_eq : suNGivens2 p_s.1.1 p_s.1.2 (ne_of_lt p_s.2) ts φs =
                suNGivens2 fk p_s.1.2 hkm_ne ts φs := by
              congr 1
            rw [hB_eq]
          refine ⟨t₂, φ₂, fun p hp => ?_, fun p => ?_, ?_, ?_⟩
          · have hne : p ≠ p_s := fun h => by
              have := congrArg (fun x => x.1.1.1) h; rw [hp_row] at this; dsimp [fk] at this; omega
            dsimp only [t₂, φ₂]; rw [Function.update_of_ne hne, Function.update_of_ne hne]; exact hkeep p hp
          · by_cases h : p = p_s
            · subst h; simp [t₂, φ₂, hts, hφs]
            · simp [t₂, φ₂, h, hbd₁ p]
          · intro row col hrc hlt; rw [hBfold, mul_assoc]; change (B * M).1 row col = 0; rw [suNGivens2_mul_apply]
            by_cases hrfk : row = fk
            · have hcolk : col.1 < k := by rcases hlt with h1 | h2; { rw [hrfk] at h1; dsimp [fk] at h1; omega }; exact h2
              rw [if_pos hrfk, hprev fk col (by intro h; rw [← h] at hcolk; dsimp [fk] at hcolk; omega) (Or.inr hcolk),
                hprev fm col (by intro h; rw [← h] at hcolk; have := p_s.2; rw [hp_row] at this; dsimp [fk, fm] at this hcolk; omega) (Or.inr hcolk)]; ring
            · by_cases hrfm : row = fm
              · have hcolk : col.1 < k := by rcases hlt with h1 | h2; { rw [hrfm] at h1; have := p_s.2; rw [hp_row] at this; dsimp [fk, fm] at this h1; omega }; exact h2
                rw [if_neg hrfk, if_pos hrfm, hprev fk col (by intro h; rw [← h] at hcolk; dsimp [fk] at hcolk; omega) (Or.inr hcolk),
                  hprev fm col (by intro h; rw [← h] at hcolk; have := p_s.2; rw [hp_row] at this; dsimp [fk, fm] at this hcolk; omega) (Or.inr hcolk)]; ring
              · rw [if_neg hrfk, if_neg hrfm]; exact hprev row col hrc hlt
          · intro idx; rw [hBfold, mul_assoc]; change (B * M).1 _ fk = 0; rw [suNGivens2_mul_apply]
            by_cases hlast : idx.1 = s
            · have hEq : (rowList[idx.1]'(by omega)).1.2 = fm := by simp [fm, p_s, hlast]
              rw [hEq, if_neg hkm_ne.symm, if_pos rfl]; exact hy0
            · have hlt : idx.1 < s := by omega
              have hne_fk : (rowList[idx.1]'(by omega)).1.2 ≠ fk := by
                rcases List.mem_map.mp (List.getElem_mem (l := rowList) (n := idx.1) (by omega)) with ⟨⟨m, hm⟩, _, hEq⟩
                have h2 := of_decide_eq_true (List.mem_filter.mp hm).2
                intro hc; have := congrArg (fun x => x.1.2.1) hEq; dsimp at this; rw [hc] at this; omega
              have hne_fm : (rowList[idx.1]'(by omega)).1.2 ≠ fm := by
                intro hc
                rcases List.mem_map.mp (List.getElem_mem (l := rowList) (n := idx.1) (by omega)) with ⟨⟨m, _⟩, _, hEq⟩
                have hrow1 : (rowList[idx.1]'(by omega)).1.1 = fk := congrArg (fun x => x.1.1) hEq.symm
                have hEqP : rowList[idx.1]'(by omega) = p_s := Subtype.ext (Prod.ext (hrow1.trans hp_row.symm) hc)
                have hmemTake : (rowList.take s)[idx.1]'(by simp; omega) ∈ rowList.take s := List.getElem_mem _
                rw [List.getElem_take] at hmemTake
                exact hnotInTake (hEqP ▸ hmemTake)
              rw [if_neg hne_fk, if_neg hne_fm]; exact hzero ⟨idx.1, hlt⟩
      obtain ⟨t₁, φ₁, hkeep, hbd₁, hprev, hzero⟩ := hcol rowList.length le_rfl
      rw [List.take_length] at hprev hzero
      have hprefEq : prefList.foldl (fun acc p => suNGivens2 p.1.1 p.1.2 (ne_of_lt p.2) (t₁ p) (φ₁ p) * acc) 1 = g₀ :=
        foldl_congr_mem _ _ _ 1 fun q hq a => by
          rcases List.mem_flatMap.mp hq with ⟨x, hx, hqx⟩
          rcases List.mem_map.mp hqx with ⟨⟨m, _⟩, _, hEq⟩
          have hx_lt : q.1.1.1 < k := by
            have hq1 : q.1.1 = x := congrArg (fun y => y.1.1) hEq.symm
            rw [hq1]
            rcases List.mem_iff_getElem.mp hx with ⟨j, hj, rfl⟩
            simp at hj; rw [List.getElem_take, List.getElem_finRange]; exact hj.1
          have hk := hkeep q hx_lt; rw [hk.1, hk.2]
      have htakeK1 : (List.finRange N).take (k + 1) = (List.finRange N).take k ++ [fk] := by
        rw [List.take_succ_eq_append_getElem (by simp; omega)]; simp [fk]
      let g₁ := rowList.foldl (fun acc p => suNGivens2 p.1.1 p.1.2 (ne_of_lt p.2) (t₁ p) (φ₁ p) * acc) 1
      have hgtot : (((List.finRange N).take (k + 1)).flatMap givensRowOf).foldl
            (fun acc p => suNGivens2 p.1.1 p.1.2 (ne_of_lt p.2) (t₁ p) (φ₁ p) * acc) 1 = g₁ * g₀ := by
        rw [htakeK1, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
          List.foldl_append, hprefEq, foldl_mul_right]
      let M₁ : CompactSU N := g₁ * M₀
      have hcolk : ∀ i : Fin N, i ≠ fk → M₁.1 i fk = 0 := fun i hi => by
        by_cases hlt : i.1 < k
        · exact hprev i fk hi (Or.inl hlt)
        · have hik : fk.1 < i.1 := by have : i.1 ≠ k := fun h => hi (Fin.ext h); dsimp [fk]; omega
          have hmem : (⟨(fk, i), hik⟩ : { p : Fin N × Fin N // p.1.1 < p.2.1 }) ∈ rowList :=
            List.mem_map.mpr ⟨⟨i, List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true hik⟩⟩, List.mem_attach _ _, rfl⟩
          rcases List.mem_iff_getElem.mp hmem with ⟨j, hj, hjEq⟩
          simpa [M₁, g₁, hjEq] using hzero ⟨j, hj⟩
      have hnorm_kk : ‖M₁.1 fk fk‖ ^ 2 = 1 := by
        have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff'.mp (Matrix.mem_specialUnitaryGroup_iff.mp M₁.2).1) fk) fk
        simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h1
        rw [Finset.sum_eq_single fk (fun i _ hif => by rw [hcolk i hif, mul_zero]) (fun h => absurd (Finset.mem_univ _) h)] at h1
        have hC : ((‖M₁.1 fk fk‖ ^ 2 : ℝ) : ℂ) = 1 := (complex_norm_sq_eq_mul_star _).trans (by rwa [mul_comm])
        exact_mod_cast hC
      have hrowk : ∀ j : Fin N, j ≠ fk → M₁.1 fk j = 0 := fun j hj => by
        have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp M₁.2).1) fk) fk
        simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h1
        have hsumR : ∑ c : Fin N, ‖M₁.1 fk c‖ ^ 2 = 1 := by
          have hC : ((∑ c : Fin N, ‖M₁.1 fk c‖ ^ 2 : ℝ) : ℂ) = 1 := by
            rw [Complex.ofReal_sum]; exact (Finset.sum_congr rfl fun c _ => complex_norm_sq_eq_mul_star _).trans h1
          exact_mod_cast hC
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ fk), hnorm_kk] at hsumR
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp
          (by linarith : ∑ c ∈ Finset.univ.erase fk, ‖M₁.1 fk c‖ ^ 2 = 0) j (Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩)))
      refine ⟨t₁, φ₁, hbd₁, fun a b hab hlt => ?_⟩
      rw [hgtot, mul_assoc]; change M₁.1 a b = 0
      rcases hlt with ha | hb
      · by_cases ha' : a.1 < k; · exact hprev a b hab (Or.inl ha')
        · have : a = fk := Fin.ext (by dsimp [fk]; omega); subst this; exact hrowk b hab.symm
      · by_cases hb' : b.1 < k; · exact hprev a b hab (Or.inr hb')
        · have : b = fk := Fin.ext (by dsimp [fk]; omega); subst this; exact hcolk a hab

private lemma orderedUpperPairs_eq_flatMap (N : ℕ) :
    orderedUpperPairs N = (List.finRange N).flatMap givensRowOf := rfl

private lemma exists_torus_of_diag {N : ℕ} (hN : 2 ≤ N) (D : CompactSU N)
    (hdiag : ∀ a b : Fin N, a ≠ b → D.1 a b = 0) :
    ∃ θ : Fin (N - 1) → ℝ, (∀ k, |θ k| ≤ 2 * Real.pi) ∧ D = suNTorus N θ := by
  have hnormD (i : Fin N) : ‖D.1 i i‖ = 1 := by
    have h1 := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp (Matrix.mem_specialUnitaryGroup_iff.mp D.2).1) i) i
    simp only [Matrix.mul_apply, Matrix.star_apply, Matrix.one_apply_eq] at h1
    rw [Finset.sum_eq_single i (fun k _ hki => by rw [hdiag i k hki.symm, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)] at h1
    have hsqR : ‖D.1 i i‖ ^ 2 = 1 := by
      have hC : ((‖D.1 i i‖ ^ 2 : ℝ) : ℂ) = 1 := (complex_norm_sq_eq_mul_star _).trans h1
      exact_mod_cast hC
    nlinarith [norm_nonneg (D.1 i i)]
  let θ : Fin (N - 1) → ℝ := fun k => (D.1 ⟨k.1, by omega⟩ ⟨k.1, by omega⟩).arg
  have hθbd : ∀ k, |θ k| ≤ 2 * Real.pi := fun k => by
    rw [abs_le]; constructor <;> linarith [Complex.neg_pi_lt_arg (D.1 ⟨k.1, by omega⟩ ⟨k.1, by omega⟩),
      Complex.arg_le_pi (D.1 ⟨k.1, by omega⟩ ⟨k.1, by omega⟩), Real.pi_pos]
  have hlt (i : Fin N) (hi : i.1 < N - 1) : D.1 i i = suNTorusDiag N θ i := by
    have harg := Complex.norm_mul_exp_arg_mul_I (D.1 i i)
    rw [hnormD i, Complex.ofReal_one, one_mul] at harg
    rw [← harg, suNTorusDiag_eq]; unfold suNAngle; simp [hi, θ]
  let iL : Fin N := ⟨N - 1, by omega⟩
  have hlast : D.1 iL iL = suNTorusDiag N θ iL := by
    have hM : D.1 = Matrix.diagonal (fun i => D.1 i i) := by
      ext a b; by_cases h : a = b <;> [ (subst h; simp); simp [h, hdiag a b h] ]
    have hp1 : ∏ i : Fin N, D.1 i i = 1 := by
      have hd := (Matrix.mem_specialUnitaryGroup_iff.mp D.2).2; rwa [hM, Matrix.det_diagonal] at hd
    have hp2 := suNTorusDiag_prod N θ
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ iL)] at hp1 hp2
    have her : ∏ i ∈ Finset.univ.erase iL, D.1 i i = ∏ i ∈ Finset.univ.erase iL, suNTorusDiag N θ i :=
      Finset.prod_congr rfl fun i hi => hlt i (by have : i.1 ≠ N - 1 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h); omega)
    have hne : (∏ i ∈ Finset.univ.erase iL, suNTorusDiag N θ i) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun _ _ => Complex.exp_ne_zero _
    exact mul_right_cancel₀ hne (by rw [← her, hp1, ← hp2, her])
  refine ⟨θ, hθbd, Subtype.ext <| Matrix.ext fun a b => ?_⟩
  by_cases hab : a = b
  · subst hab; simp only [suNTorus, Matrix.diagonal_apply_eq]
    by_cases ha : a.1 < N - 1
    · exact hlt a ha
    · have : a = iL := Fin.ext (by dsimp [iL]; omega); subst this; exact hlast
  · simp [suNTorus, hab, hdiag a b hab]

/-- Bounded-domain surjectivity of `givensMap`: every `U ∈ CompactSU N` (`N ≥ 2`) lies in the
image of `[-2π, 2π]^{N² - 1}`. -/
theorem exists_givens_param {N : ℕ} (hN : 2 ≤ N) (U : CompactSU N) :
    ∃ (t φ : { p : Fin N × Fin N // p.1.1 < p.2.1 } → ℝ) (θ : Fin (N - 1) → ℝ),
      (∀ p, |t p| ≤ 2 * Real.pi ∧ |φ p| ≤ 2 * Real.pi) ∧
      (∀ k, |θ k| ≤ 2 * Real.pi) ∧
      givensMap t φ θ = U := by
  obtain ⟨t, φ, hbd, hdiag⟩ := exists_givens_diag U N le_rfl
  have htakeN : (List.finRange N).take N = List.finRange N := by simp
  let f : { p : Fin N × Fin N // p.1.1 < p.2.1 } → CompactSU N :=
    fun p => suNGivens2 p.1.1 p.1.2 (ne_of_lt p.2) (t p) (φ p)
  have hgEq : (orderedUpperPairs N).foldl (fun acc p => f p * acc) 1 =
      (((List.finRange N).take N).flatMap givensRowOf).foldl (fun acc p => f p * acc) 1 := by
    rw [htakeN, orderedUpperPairs_eq_flatMap]
  obtain ⟨θ, hθbd, hEqT⟩ := exists_torus_of_diag hN
      ((orderedUpperPairs N).foldl (fun acc p => f p * acc) 1 * U) fun a b hab => by
    rw [hgEq]; exact hdiag a b hab (Or.inl a.isLt)
  refine ⟨t, φ, θ, hbd, hθbd, ?_⟩
  unfold givensMap; rw [← hEqT]
  exact foldr_inv_foldl f (orderedUpperPairs N) U

end

end SymmetryPhysics.LatticeGauge.FiniteTempSUNDeconfinement4D
