/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.F4.WeylAndSpin9
import Mathlib.Algebra.MonoidAlgebra.Basic

/-!
# `F₄` Positive Roots, Simple Reflections, Dominant Orbits, and Weyl Denominator Product Identity

Foundational root-system and group-ring infrastructure for the all-weight `F₄` character ring:
1. The `24` positive roots `f4PosRoots` (`12` short + `12` long, `∑ α = 2 ρ`), the `4` simple
   reflections `f4SimpleRefl` generating `W(F₄)` (`|W(F₄)| = 1152`), fundamental weights
   `f4FundWeight`, and existence/uniqueness of dominant representatives in every `W(F₄)`-orbit.
2. The group ring `F4Alg = ℤ[P(F₄)]`, the exact **Weyl denominator product identity**
   `f4WeylDenom θ = f4WeylDenomProd θ = 2^24 ∏_{α ∈ Φ⁺} sin(α·θ/2)`, positivity of
   `‖f4WeylDenom θ‖²` on regular points, and dense cancellation on `T⁴`.
-/

namespace EverythingIsALie.CompactLie.F4Chars
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.F4Group EverythingIsALie.CompactLie.F4Weyl
noncomputable section

abbrev F4Alg := AddMonoidAlgebra ℤ (Fin 4 → ℤ)

/-! ### 1. Positive Roots (`24 = 12 + 12`), Simple Reflections Generating `W(F₄)`, and Dominant Orbits -/

def f4Height (c : Fin 4 → ℤ) : ℤ := f4ToU c ⬝ᵥ f4ToU f4Rho
def f4NormSq (c : Fin 4 → ℤ) : ℤ := f4ToU c ⬝ᵥ f4ToU c

lemma f4Height_add (a b : Fin 4 → ℤ) : f4Height (a + b) = f4Height a + f4Height b := by
  simp only [f4Height, f4ToU, dotProduct, Fin.sum_univ_four, Pi.add_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
lemma f4Height_neg (a : Fin 4 → ℤ) : f4Height (-a) = -f4Height a := by
  simp only [f4Height, f4ToU, dotProduct, Fin.sum_univ_four, Pi.neg_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
lemma f4Height_smul (k : ℤ) (a : Fin 4 → ℤ) : f4Height (k • a) = k * f4Height a := by
  simp only [f4Height, f4ToU, dotProduct, Fin.sum_univ_four, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
lemma f4NormSq_nonneg (c : Fin 4 → ℤ) : 0 ≤ f4NormSq c := by
  unfold f4NormSq dotProduct; exact Finset.sum_nonneg fun i _ => mul_self_nonneg (f4ToU c i)
lemma f4NormSq_smul (w : F4Weyl) (c : Fin 4 → ℤ) : f4NormSq (w • c) = f4NormSq c := f4ToU_smul_dot w c c

def f4SimpleRoots : Fin 4 → (Fin 4 → ℤ) := ![![0, 1, -1, 0], ![0, 0, 1, -1], ![0, 0, 0, 1], ![1, -1, -1, -1]]
def f4FundWeight : Fin 4 → (Fin 4 → ℤ) := ![f4ToC ![2, 2, 0, 0], f4ToC ![4, 2, 2, 0], f4ToC ![3, 1, 1, 1], f4ToC ![2, 0, 0, 0]]
def f4DomWeight (lam : Fin 4 → ℕ) : Fin 4 → ℤ := ∑ i : Fin 4, (lam i : ℤ) • f4FundWeight i
def f4IsDom (c : Fin 4 → ℤ) : Prop := ∀ i : Fin 4, 0 ≤ f4SimpleCoroots i ⬝ᵥ c

lemma f4_coroot_fundWeight (i j : Fin 4) : f4SimpleCoroots i ⬝ᵥ f4FundWeight j = if i = j then 1 else 0 := by fin_cases i <;> fin_cases j <;> decide
lemma f4_coroot_domWeight (lam : Fin 4 → ℕ) (i : Fin 4) : f4SimpleCoroots i ⬝ᵥ f4DomWeight lam = (lam i : ℤ) := by
  simp only [f4DomWeight, dotProduct_sum, dotProduct_smul, smul_eq_mul, f4_coroot_fundWeight]
  rw [Finset.sum_eq_single i (fun j _ hj => by simp [Ne.symm hj]) (fun h => (h (Finset.mem_univ _)).elim)]; simp
lemma f4DomWeight_injective : Function.Injective f4DomWeight := fun a b h => funext fun i => by
  have hi := congrArg (fun c => f4SimpleCoroots i ⬝ᵥ c) h; rw [f4_coroot_domWeight, f4_coroot_domWeight] at hi; exact Int.ofNat.inj hi
lemma f4_coroot_rho (i : Fin 4) : f4SimpleCoroots i ⬝ᵥ f4Rho = 1 := by fin_cases i <;> decide
lemma f4_rho_add_domWeight_strictDom (lam : Fin 4 → ℕ) : f4CompactWeylData.IsStrictDom (f4Rho + f4DomWeight lam) := fun i => by
  change 0 < f4SimpleCoroots i ⬝ᵥ (f4Rho + f4DomWeight lam); rw [dotProduct_add, f4_coroot_rho, f4_coroot_domWeight]; omega
lemma f4_eq_domWeight_of_isDom {c : Fin 4 → ℤ} (hc : f4IsDom c) : c = f4DomWeight (fun i => (f4SimpleCoroots i ⬝ᵥ c).toNat) := by
  have hM : Matrix.of f4SimpleCoroots *ᵥ c = Matrix.of f4SimpleCoroots *ᵥ f4DomWeight (fun i => (f4SimpleCoroots i ⬝ᵥ c).toNat) :=
    funext fun i => by change f4SimpleCoroots i ⬝ᵥ c = f4SimpleCoroots i ⬝ᵥ f4DomWeight _; rw [f4_coroot_domWeight, Int.toNat_of_nonneg (hc i)]
  have hinvL : Matrix.of (fun i j => f4FundWeight j i) * Matrix.of f4SimpleCoroots = 1 := by decide
  simpa [Matrix.mulVec_mulVec, hinvL] using congrArg (Matrix.of (fun i j => f4FundWeight j i) *ᵥ ·) hM
lemma f4_strictDom_iff_exists_domWeight (s : Fin 4 → ℤ) :
    f4CompactWeylData.IsStrictDom s ↔ ∃ lam : Fin 4 → ℕ, s = f4Rho + f4DomWeight lam := by
  refine ⟨fun hs => ⟨fun i => (f4SimpleCoroots i ⬝ᵥ (s - f4Rho)).toNat, ?_⟩, fun ⟨lam, h⟩ => h ▸ f4_rho_add_domWeight_strictDom lam⟩
  have hdom : f4IsDom (s - f4Rho) := fun i => by rw [dotProduct_sub, f4_coroot_rho]; have := hs i; change 0 < f4SimpleCoroots i ⬝ᵥ s at this; omega
  have hsub : s = f4Rho + (s - f4Rho) := by abel
  rw [f4_eq_domWeight_of_isDom hdom] at hsub; exact hsub
lemma f4Height_domWeight_nonneg (lam : Fin 4 → ℕ) : 0 ≤ f4Height (f4DomWeight lam) := by
  have hfw (i : Fin 4) : 0 < f4Height (f4FundWeight i) := by fin_cases i <;> decide
  have hexp : f4Height (f4DomWeight lam) = ∑ i : Fin 4, (lam i : ℤ) * f4Height (f4FundWeight i) := by
    simp only [f4DomWeight, Fin.sum_univ_four, f4Height_add, f4Height_smul]
  rw [hexp]; exact Finset.sum_nonneg fun i _ => mul_nonneg (Int.natCast_nonneg _) (le_of_lt (hfw i))

def f4PosShortList : List (Fin 4 → ℤ) :=
  ([![2, 0, 0, 0], ![0, 2, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 2], ![1, 1, 1, 1], ![1, 1, 1, -1],
    ![1, 1, -1, 1], ![1, 1, -1, -1], ![1, -1, 1, 1], ![1, -1, 1, -1], ![1, -1, -1, 1], ![1, -1, -1, -1]] : List (Fin 4 → ℤ)).map f4ToC
def f4PosLongList : List (Fin 4 → ℤ) :=
  ([![2, 2, 0, 0], ![2, -2, 0, 0], ![2, 0, 2, 0], ![2, 0, -2, 0], ![2, 0, 0, 2], ![2, 0, 0, -2],
    ![0, 2, 2, 0], ![0, 2, -2, 0], ![0, 2, 0, 2], ![0, 2, 0, -2], ![0, 0, 2, 2], ![0, 0, 2, -2]] : List (Fin 4 → ℤ)).map f4ToC
def f4PosShortRoots : Finset (Fin 4 → ℤ) := f4PosShortList.toFinset
def f4PosLongRoots : Finset (Fin 4 → ℤ) := f4PosLongList.toFinset
def f4PosRoots : Finset (Fin 4 → ℤ) := f4PosShortRoots ∪ f4PosLongRoots
def f4Roots : Finset (Fin 4 → ℤ) := f4ShortRoots ∪ f4LongRoots

theorem f4_posRoots_cards_and_sum :
    f4PosShortRoots.card = 12 ∧ f4PosLongRoots.card = 12 ∧ f4PosRoots.card = 24 ∧ f4Roots.card = 48 ∧
    Disjoint f4PosShortRoots f4PosLongRoots ∧ (∀ α ∈ f4PosRoots, 0 < f4Height α) ∧
    ∑ α ∈ f4PosRoots, α = (2 : ℤ) • f4Rho :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide⟩

/-- The `4` simple reflections of `W(F₄)` and the central inversion `-1 ∈ W(F₄)`. -/
def f4SimpleRefl : Fin 4 → F4Weyl :=
  ![⟨![![1, 0, 0, 0], ![0, 0, 1, 0], ![0, 1, 0, 0], ![0, 0, 0, 1]], by decide⟩,
    ⟨![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 0, 1], ![0, 0, 1, 0]], by decide⟩,
    ⟨![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![-1, 0, 0, -1]], by decide⟩,
    ⟨![![2, 1, 1, 1], ![-1, 0, -1, -1], ![-1, -1, 0, -1], ![-1, -1, -1, 0]], by decide⟩]
def f4NegWeyl : F4Weyl := ⟨-1, by decide⟩

lemma f4SimpleRefl_sign (i : Fin 4) : f4WeylSign (f4SimpleRefl i) = -1 := by
  fin_cases i <;> (simp only [f4WeylSign, MonoidHom.coe_mk, OneHom.coe_mk, f4SimpleRefl, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; decide)
lemma f4NegWeyl_sign : f4WeylSign f4NegWeyl = 1 := by
  simp only [f4WeylSign, MonoidHom.coe_mk, OneHom.coe_mk, f4NegWeyl]; decide
lemma f4NegWeyl_smul (c : Fin 4 → ℤ) : f4NegWeyl • c = -c := by
  change (-1 : Matrix (Fin 4) (Fin 4) ℤ) *ᵥ c = -c; rw [Matrix.neg_mulVec, Matrix.one_mulVec]
lemma f4SimpleRefl_mul_self (i : Fin 4) : f4SimpleRefl i * f4SimpleRefl i = 1 := by fin_cases i <;> decide
lemma f4SimpleRefl_smul (i : Fin 4) (c : Fin 4 → ℤ) :
    f4SimpleRefl i • c = c - (f4SimpleCoroots i ⬝ᵥ c) • f4SimpleRoots i := by
  change (f4SimpleRefl i).val *ᵥ c = _
  fin_cases i <;> (ext j; fin_cases j <;> (simp [f4SimpleRefl, f4SimpleCoroots, f4SimpleRoots, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try ring))
lemma f4SimpleRefl_posRoots (i : Fin 4) :
    f4SimpleRefl i • f4SimpleRoots i = -f4SimpleRoots i ∧ f4SimpleRefl i • f4Rho = f4Rho - f4SimpleRoots i ∧
    f4SimpleRoots i ∈ f4PosRoots ∧ ∀ α ∈ f4PosRoots, α ≠ f4SimpleRoots i → f4SimpleRefl i • α ∈ f4PosRoots := by fin_cases i <;> decide

/-- The `4` simple reflections generate the entire `1152`-element Weyl group `W(F₄)`. -/
theorem f4SimpleRefl_closure_eq_top : Subgroup.closure (Set.range f4SimpleRefl) = ⊤ := by
  set G := Subgroup.closure (Set.range f4SimpleRefl)
  have hmem (i : Fin 4) : f4SimpleRefl i ∈ G := Subgroup.subset_closure ⟨i, rfl⟩
  let s0 := f4SimpleRefl 0; let s1 := f4SimpleRefl 1; let s2 := f4SimpleRefl 2; let s3 := f4SimpleRefl 3
  have hs0 : s0 ∈ G := hmem 0; have hs1 : s1 ∈ G := hmem 1; have hs2 : s2 ∈ G := hmem 2; have hs3 : s3 ∈ G := hmem 3
  have hSw12 : wSw12 ∈ G := by rw [show wSw12 = s0 by decide]; exact hs0
  have hSw23 : wSw23 ∈ G := by rw [show wSw23 = s1 by decide]; exact hs1
  let f2 := s1 * s2 * s1; let f1 := s0 * f2 * s0
  have hf2 : f2 ∈ G := mul_mem (mul_mem hs1 hs2) hs1; have hf1 : f1 ∈ G := mul_mem (mul_mem hs0 hf2) hs0
  have hShort : wShortRefl ∈ G := by rw [show wShortRefl = (f1 * f2 * s2) * s3 * (f1 * f2 * s2) by decide]; exact mul_mem (mul_mem (mul_mem (mul_mem hf1 hf2) hs2) hs3) (mul_mem (mul_mem hf1 hf2) hs2)
  have hFlip0 : wFlip0 ∈ G := by rw [show wFlip0 = s3 * wShortRefl * s3 by decide]; exact mul_mem (mul_mem hs3 hShort) hs3
  have hTri : wTriality ∈ G := by rw [show wTriality = wShortRefl * wFlip0 by decide]; exact mul_mem hShort hFlip0
  have hSw01 : wSw01 ∈ G := by rw [show wSw01 = s3 * (f2 * s1 * f2) * s3 by decide]; exact mul_mem (mul_mem hs3 (mul_mem (mul_mem hf2 hs1) hf2)) hs3
  have hmul (a₁ a₂ : Fin 4 → ℤˣ) (σ₁ σ₂ : Equiv.Perm (Fin 4)) : b4ToF4Weyl a₁ σ₁ * b4ToF4Weyl a₂ σ₂ = b4ToF4Weyl (fun i => a₁ i * a₂ (σ₁.symm i)) (σ₁ * σ₂) :=
    f4WeylMat_injective <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
      rw [map_mul]; change ((f4WeylMat (b4ToF4Weyl a₁ σ₁)).1 * (f4WeylMat (b4ToF4Weyl a₂ σ₂)).1) *ᵥ _ = _
      rw [← Matrix.mulVec_mulVec, f4WeylMat_b4ToF4Weyl, f4WeylMat_b4ToF4Weyl, f4WeylMat_b4ToF4Weyl]; funext i; simp [mul_assoc, Equiv.Perm.mul_def]
  have h1 : b4ToF4Weyl 1 (1 : Equiv.Perm (Fin 4)) = 1 := by decide
  have h02 : b4ToF4Weyl 1 (Equiv.swap 0 2) ∈ G := by rw [show b4ToF4Weyl 1 (Equiv.swap 0 2) = wSw12 * wSw01 * wSw12 by decide]; exact mul_mem (mul_mem hSw12 hSw01) hSw12
  have h03 : b4ToF4Weyl 1 (Equiv.swap 0 3) ∈ G := by rw [show b4ToF4Weyl 1 (Equiv.swap 0 3) = wSw23 * b4ToF4Weyl 1 (Equiv.swap 0 2) * wSw23 by decide]; exact mul_mem (mul_mem hSw23 h02) hSw23
  have h13 : b4ToF4Weyl 1 (Equiv.swap 1 3) ∈ G := by rw [show b4ToF4Weyl 1 (Equiv.swap 1 3) = wSw23 * wSw12 * wSw23 by decide]; exact mul_mem (mul_mem hSw23 hSw12) hSw23
  have hswap (a b : Fin 4) : b4ToF4Weyl 1 (Equiv.swap a b) ∈ G := by
    have hrefl (x : Fin 4) : b4ToF4Weyl 1 (Equiv.swap x x) ∈ G := by rw [Equiv.swap_self]; exact h1 ▸ one_mem G
    have hsym {x y : Fin 4} (h : b4ToF4Weyl 1 (Equiv.swap x y) ∈ G) : b4ToF4Weyl 1 (Equiv.swap y x) ∈ G := by rwa [Equiv.swap_comm]
    fin_cases a <;> fin_cases b <;> [ exact hrefl 0; exact hSw01; exact h02; exact h03; exact hsym hSw01; exact hrefl 1; exact hSw12; exact h13;
        exact hsym h02; exact hsym hSw12; exact hrefl 2; exact hSw23; exact hsym h03; exact hsym h13; exact hsym hSw23; exact hrefl 3 ]
  have hb4 (s : Fin 4 → ℤˣ) (σ : Equiv.Perm (Fin 4)) : b4ToF4Weyl s σ ∈ G := by
    rw [show b4ToF4Weyl s σ = b4ToF4Weyl s 1 * b4ToF4Weyl 1 σ by rw [hmul]; simp]; refine mul_mem ?_ ?_
    · have hfl (k : Fin 4) : (if s k = 1 then (1 : F4Weyl) else b4ToF4Weyl (fun i => if i = k then -1 else 1) 1) ∈ G := by
        split_ifs; · exact one_mem G
        · rw [show b4ToF4Weyl (fun i => if i = k then -1 else 1) 1 = b4ToF4Weyl 1 (Equiv.swap 0 k) * wFlip0 * b4ToF4Weyl 1 (Equiv.swap 0 k) by fin_cases k <;> decide]
          exact mul_mem (mul_mem (hswap 0 k) hFlip0) (hswap 0 k)
      have hprod : b4ToF4Weyl s 1 =
          (if s 0 = 1 then 1 else b4ToF4Weyl (fun i => if i = 0 then -1 else 1) 1) * (if s 1 = 1 then 1 else b4ToF4Weyl (fun i => if i = 1 then -1 else 1) 1) *
          (if s 2 = 1 then 1 else b4ToF4Weyl (fun i => if i = 2 then -1 else 1) 1) * (if s 3 = 1 then 1 else b4ToF4Weyl (fun i => if i = 3 then -1 else 1) 1) := by
        rcases Int.units_eq_one_or (s 0) with h0 | h0 <;> rcases Int.units_eq_one_or (s 1) with h1' | h1' <;>
          rcases Int.units_eq_one_or (s 2) with h2 | h2 <;> rcases Int.units_eq_one_or (s 3) with h3 | h3 <;>
          (rw [show s = ![s 0, s 1, s 2, s 3] from funext fun i => by fin_cases i <;> rfl, h0, h1', h2, h3]; decide)
      rw [hprod]; exact mul_mem (mul_mem (mul_mem (hfl 0) (hfl 1)) (hfl 2)) (hfl 3)
    · induction σ using Equiv.Perm.swap_induction_on with
      | one => rw [h1]; exact one_mem G
      | swap_mul f x y _ ih => rw [show b4ToF4Weyl 1 (Equiv.swap x y * f) = b4ToF4Weyl 1 (Equiv.swap x y) * b4ToF4Weyl 1 f by rw [hmul]; congr 1]; exact mul_mem (hswap x y) ih
  rw [eq_top_iff]; intro w _; obtain ⟨⟨k, s, σ⟩, rfl⟩ := f4WeylTrialityB4Equiv.surjective w; exact mul_mem (pow_mem hTri k.1) (hb4 s σ)

theorem f4_exists_dom_in_orbit (c : Fin 4 → ℤ) : ∃ w : F4Weyl, f4IsDom (w • c) := by
  obtain ⟨w, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset F4Weyl) (fun w => f4Height (w • c)) ⟨1, Finset.mem_univ _⟩
  refine ⟨w, fun i => ?_⟩; by_contra hlt; push Not at hlt
  have hle := hmax (f4SimpleRefl i * w) (Finset.mem_univ _)
  have hstep : f4Height ((f4SimpleRefl i * w) • c) = f4Height (w • c) - (f4SimpleCoroots i ⬝ᵥ (w • c)) * f4Height (f4SimpleRoots i) := by
    rw [mul_smul, f4SimpleRefl_smul, sub_eq_add_neg, f4Height_add, f4Height_neg, f4Height_smul]; ring
  have hpos : 0 < f4Height (f4SimpleRoots i) := by fin_cases i <;> decide
  nlinarith

private lemma f4_dom_iff_u (c : Fin 4 → ℤ) :
    f4IsDom c ↔ f4ToU c 1 ≥ f4ToU c 2 ∧ f4ToU c 2 ≥ f4ToU c 3 ∧ f4ToU c 3 ≥ 0 ∧ f4ToU c 0 ≥ f4ToU c 1 + f4ToU c 2 + f4ToU c 3 := by
  constructor
  · intro h; have h0 := h 0; have h1 := h 1; have h2 := h 2; have h3 := h 3
    simp only [f4SimpleCoroots, dotProduct, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
    simp only [f4ToU, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; omega
  · rintro ⟨h0, h1, h2, h3⟩ i; simp only [f4ToU, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
    fin_cases i <;> simp [f4SimpleCoroots, dotProduct, Fin.sum_univ_four] <;> omega

private lemma f4ToU_b4_smul (s : Fin 4 → ℤˣ) (σ : Equiv.Perm (Fin 4)) (c : Fin 4 → ℤ) (i : Fin 4) :
    f4ToU (b4ToF4Weyl s σ • c) i = (s i : ℤ) * f4ToU c (σ.symm i) := by
  let P : Matrix (Fin 4) (Fin 4) ℝ := ![![1, 0, 0, 0], ![1, 2, 0, 0], ![1, 0, 2, 0], ![1, 0, 0, 2]]
  let Pinv : Matrix (Fin 4) (Fin 4) ℝ := ![![1, 0, 0, 0], ![-(1 / 2), 1 / 2, 0, 0], ![-(1 / 2), 0, 1 / 2, 0], ![-(1 / 2), 0, 0, 1 / 2]]
  have hPinv : Pinv * P = 1 := by ext a b; rw [Matrix.mul_apply, Fin.sum_univ_four]; fin_cases a <;> fin_cases b <;> (simp [P, Pinv]; try norm_num)
  have hPu (x : Fin 4 → ℤ) : P *ᵥ (fun k => (x k : ℝ)) = fun k => (f4ToU x k : ℝ) := by
    funext k; fin_cases k <;> (simp [P, f4ToU, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; try ring)
  have hact := congrFun (f4WeylMat_b4ToF4Weyl s σ (fun k => (f4ToU c k : ℝ))) i
  have hlhs : ((f4WeylMat (b4ToF4Weyl s σ)).1 *ᵥ (fun k => (f4ToU c k : ℝ))) i = (f4ToU (b4ToF4Weyl s σ • c) i : ℝ) := by
    rw [← hPu c]; change ((P * (b4ToF4Weyl s σ).val.map (Int.cast : ℤ → ℝ) * Pinv) *ᵥ (P *ᵥ _)) i = _
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hPinv, Matrix.mul_one, ← Matrix.mulVec_mulVec]
    have hm : (b4ToF4Weyl s σ).val.map (Int.cast : ℤ → ℝ) *ᵥ (fun k => (c k : ℝ)) = fun k => ((b4ToF4Weyl s σ • c) k : ℝ) :=
      funext fun k => by change ∑ j, ((b4ToF4Weyl s σ).val k j : ℝ) * (c j : ℝ) = (((b4ToF4Weyl s σ).val *ᵥ c) k : ℝ); simp [Matrix.mulVec, dotProduct]
    rw [hm, hPu]
  rw [hlhs] at hact
  exact Int.cast_injective (α := ℝ) (by push_cast; exact hact)

private lemma f4_dom_u_unique_of_abs_perm {u₁ u₂ : Fin 4 → ℤ}
    (h1 : u₁ 0 ≥ u₁ 1 ∧ u₁ 1 ≥ u₁ 2 ∧ u₁ 2 ≥ u₁ 3 ∧ u₁ 3 ≥ 0)
    (h2 : u₂ 0 ≥ u₂ 1 ∧ u₂ 1 ≥ u₂ 2 ∧ u₂ 2 ≥ u₂ 3 ∧ u₂ 3 ≥ 0)
    (τ : Equiv.Perm (Fin 4)) (h : ∀ i, u₂ i = u₁ (τ i)) : u₁ = u₂ := by
  have hmono (u : Fin 4 → ℤ) (hu : u 0 ≥ u 1 ∧ u 1 ≥ u 2 ∧ u 2 ≥ u 3 ∧ u 3 ≥ 0) : Antitone u := fun a b hab => by
    fin_cases a <;> fin_cases b <;> first | exact absurd hab (by decide) | (dsimp; omega)
  have hcnt (x : ℤ) : (Finset.univ.filter fun i : Fin 4 => x ≤ u₁ i).card = (Finset.univ.filter fun i : Fin 4 => x ≤ u₂ i).card :=
    Finset.card_bij (fun i _ => τ.symm i) (fun i hi => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; rwa [h, Equiv.apply_symm_apply])
      (fun _ _ _ _ he => τ.symm.injective he) (fun j hj => ⟨τ j, by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; rwa [← h], Equiv.symm_apply_apply _ _⟩)
  have ha1 := hmono u₁ h1; have ha2 := hmono u₂ h2
  have hle_lt (i : Fin 4) : (Finset.univ.filter fun j : Fin 4 => j < i).card < (Finset.univ.filter fun j : Fin 4 => j ≤ i).card :=
    Finset.card_lt_card ⟨fun j hj => by simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact le_of_lt hj,
      fun hs => absurd (Finset.mem_filter.mp (hs (Finset.mem_filter.mpr ⟨Finset.mem_univ i, le_rfl⟩))).2 (lt_irrefl i)⟩
  funext i; by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hc := hcnt (u₂ i)
    have h1' : (Finset.univ.filter fun j : Fin 4 => u₂ i ≤ u₁ j) ⊆ Finset.univ.filter (· < i) := fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; by_contra hge; exact not_lt.mpr (le_trans hj (ha1 (not_lt.mp hge))) hlt
    have h2' : Finset.univ.filter (· ≤ i) ⊆ (Finset.univ.filter fun j : Fin 4 => u₂ i ≤ u₂ j) := fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact ha2 hj
    have := Finset.card_le_card h1'; have := Finset.card_le_card h2'; have := hle_lt i; omega
  · have hc := hcnt (u₁ i)
    have h1' : (Finset.univ.filter fun j : Fin 4 => u₁ i ≤ u₂ j) ⊆ Finset.univ.filter (· < i) := fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; by_contra hge; exact not_lt.mpr (le_trans hj (ha2 (not_lt.mp hge))) hgt
    have h2' : Finset.univ.filter (· ≤ i) ⊆ (Finset.univ.filter fun j : Fin 4 => u₁ i ≤ u₁ j) := fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact ha1 hj
    have := Finset.card_le_card h1'; have := Finset.card_le_card h2'; have := hle_lt i; omega

/-- **Uniqueness of the dominant weight in every `W(F₄)`-orbit.** -/
theorem f4_dominant_orbit_unique {c₁ c₂ : Fin 4 → ℤ} (h1 : f4IsDom c₁) (h2 : f4IsDom c₂)
    (w : F4Weyl) (hw : w • c₁ = c₂) : c₁ = c₂ := by
  have hu1 := (f4_dom_iff_u c₁).mp h1; have hu2 := (f4_dom_iff_u c₂).mp h2
  have hd1 : f4ToU c₁ 0 ≥ f4ToU c₁ 1 ∧ f4ToU c₁ 1 ≥ f4ToU c₁ 2 ∧ f4ToU c₁ 2 ≥ f4ToU c₁ 3 ∧ f4ToU c₁ 3 ≥ 0 := ⟨by omega, hu1.1, hu1.2.1, hu1.2.2.1⟩
  have hd2 : f4ToU c₂ 0 ≥ f4ToU c₂ 1 ∧ f4ToU c₂ 1 ≥ f4ToU c₂ 2 ∧ f4ToU c₂ 2 ≥ f4ToU c₂ 3 ∧ f4ToU c₂ 3 ≥ 0 := ⟨by omega, hu2.1, hu2.2.1, hu2.2.2.1⟩
  have htri_eq (p : Fin 3 × (Fin 4 → ℤˣ) × Equiv.Perm (Fin 4)) : f4WeylTrialityB4Equiv p = wTriality ^ p.1.1 * b4ToF4Weyl p.2.1 p.2.2 := rfl
  have hv_tri (x : Fin 4 → ℤ) :
      2 * f4ToU (wTriality • x) 0 = -(f4ToU x 0 + f4ToU x 1 + f4ToU x 2 + f4ToU x 3) ∧
      2 * f4ToU (wTriality • x) 1 = f4ToU x 0 + f4ToU x 1 - f4ToU x 2 - f4ToU x 3 ∧
      2 * f4ToU (wTriality • x) 2 = f4ToU x 0 - f4ToU x 1 + f4ToU x 2 - f4ToU x 3 ∧
      2 * f4ToU (wTriality • x) 3 = f4ToU x 0 - f4ToU x 1 - f4ToU x 2 + f4ToU x 3 := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (change 2 * f4ToU (wTriality.val *ᵥ x) _ = _; simp [wTriality, f4ToU, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring)
  have hv_tri2 (x : Fin 4 → ℤ) :
      2 * f4ToU (wTriality ^ 2 • x) 0 = -f4ToU x 0 + f4ToU x 1 + f4ToU x 2 + f4ToU x 3 ∧
      2 * f4ToU (wTriality ^ 2 • x) 1 = -f4ToU x 0 + f4ToU x 1 - f4ToU x 2 - f4ToU x 3 ∧
      2 * f4ToU (wTriality ^ 2 • x) 2 = -f4ToU x 0 - f4ToU x 1 + f4ToU x 2 - f4ToU x 3 ∧
      2 * f4ToU (wTriality ^ 2 • x) 3 = -f4ToU x 0 - f4ToU x 1 - f4ToU x 2 + f4ToU x 3 := by
    have ht2 : (wTriality ^ 2).val = ![![1, 1, 1, 1], ![-1, 0, -1, -1], ![-1, -1, 0, -1], ![-1, -1, -1, 0]] := by
      rw [sq]; ext r c; fin_cases r <;> fin_cases c <;> decide
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (change 2 * f4ToU ((wTriality ^ 2).val *ᵥ x) _ = _; rw [ht2]; simp [f4ToU, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring)
  have hle1 (x y : Fin 4 → ℤ) (hx : f4IsDom x) (u : F4Weyl) (hu : u • x = y) : f4ToU y 0 ≤ f4ToU x 0 := by
    have hux := (f4_dom_iff_u x).mp hx
    obtain ⟨⟨k', s', σ'⟩, rfl⟩ := f4WeylTrialityB4Equiv.surjective u; rw [htri_eq] at hu
    let v' : Fin 4 → ℤ := f4ToU (b4ToF4Weyl s' σ' • x)
    have hv' (i : Fin 4) : -f4ToU x (σ'.symm i) ≤ v' i ∧ v' i ≤ f4ToU x (σ'.symm i) := by
      rw [show v' i = (s' i : ℤ) * f4ToU x (σ'.symm i) from f4ToU_b4_smul s' σ' x i]
      have hnn : 0 ≤ f4ToU x (σ'.symm i) := by generalize σ'.symm i = m; fin_cases m <;> (dsimp; omega)
      rcases Int.units_eq_one_or (s' i) with hs | hs <;> (simp [hs]; omega)
    have hsum' : f4ToU x (σ'.symm 0) + f4ToU x (σ'.symm 1) + f4ToU x (σ'.symm 2) + f4ToU x (σ'.symm 3) =
        f4ToU x 0 + f4ToU x 1 + f4ToU x 2 + f4ToU x 3 := by simpa [Fin.sum_univ_four] using Equiv.sum_comp σ'.symm (f4ToU x)
    have hb0 := hv' 0; have hb1 := hv' 1; have hb2 := hv' 2; have hb3 := hv' 3
    fin_cases k'
    · simp only [pow_zero, one_mul] at hu; rw [← hu]; change v' 0 ≤ f4ToU x 0
      have : f4ToU x (σ'.symm 0) ≤ f4ToU x 0 := by generalize σ'.symm 0 = m; fin_cases m <;> (dsimp; omega)
      omega
    · simp only [pow_one, mul_smul] at hu; rw [← hu]; have := (hv_tri (b4ToF4Weyl s' σ' • x)).1; change 2 * f4ToU _ 0 = -(v' 0 + v' 1 + v' 2 + v' 3) at this; omega
    · simp only [mul_smul] at hu; rw [← hu]; have := (hv_tri2 (b4ToF4Weyl s' σ' • x)).1; change 2 * f4ToU _ 0 = -v' 0 + v' 1 + v' 2 + v' 3 at this; omega
  have h0_eq : f4ToU c₁ 0 = f4ToU c₂ 0 := le_antisymm (hle1 c₂ c₁ h2 _ (by rw [← hw, inv_smul_smul])) (hle1 c₁ c₂ h1 _ hw)
  obtain ⟨⟨k, s, σ⟩, rfl⟩ := f4WeylTrialityB4Equiv.surjective w; rw [htri_eq] at hw
  let v : Fin 4 → ℤ := f4ToU (b4ToF4Weyl s σ • c₁); let a : Fin 4 → ℤ := fun i => f4ToU c₁ (σ.symm i)
  have ha_nn (i : Fin 4) : 0 ≤ a i := by dsimp [a]; generalize σ.symm i = m; fin_cases m <;> (dsimp; omega)
  have hv_eq (i : Fin 4) : v i = (s i : ℤ) * a i := f4ToU_b4_smul s σ c₁ i
  have hv_abs (i : Fin 4) : -a i ≤ v i ∧ v i ≤ a i := by rw [hv_eq]; rcases Int.units_eq_one_or (s i) with hs | hs <;> (simp [hs]; have := ha_nn i; omega)
  have ha_sum : a 0 + a 1 + a 2 + a 3 = f4ToU c₁ 0 + f4ToU c₁ 1 + f4ToU c₁ 2 + f4ToU c₁ 3 := by simpa [Fin.sum_univ_four, a] using Equiv.sum_comp σ.symm (f4ToU c₁)
  have hfinish (hperm : ∃ τ : Equiv.Perm (Fin 4), ∀ i, f4ToU c₂ i = a (τ i)) : c₁ = c₂ := by
    obtain ⟨τ, hτ⟩ := hperm; exact f4ToU_injective (f4_dom_u_unique_of_abs_perm hd1 hd2 (τ.trans σ.symm) fun i => hτ i)
  have hcases (h0 : 2 * f4ToU c₂ 0 = a 0 + a 1 + a 2 + a 3)
      (hsign : (2 * f4ToU c₂ 1 = -a 0 - a 1 + a 2 + a 3 ∧ 2 * f4ToU c₂ 2 = -a 0 + a 1 - a 2 + a 3 ∧ 2 * f4ToU c₂ 3 = -a 0 + a 1 + a 2 - a 3) ∨
        (2 * f4ToU c₂ 1 = a 0 + a 1 - a 2 - a 3 ∧ 2 * f4ToU c₂ 2 = a 0 - a 1 + a 2 - a 3 ∧ 2 * f4ToU c₂ 3 = a 0 - a 1 - a 2 + a 3)) : c₁ = c₂ := by
    have ha0 : a (σ 0) = f4ToU c₁ 0 := by simp [a]
    have hnn0 := ha_nn 0; have hnn1 := ha_nn 1; have hnn2 := ha_nn 2; have hnn3 := ha_nn 3
    let p2 : Equiv.Perm (Fin 4) := ⟨![2, 3, 0, 1], ![2, 3, 0, 1], by decide, by decide⟩
    let p3 : Equiv.Perm (Fin 4) := ⟨![3, 2, 1, 0], ![3, 2, 1, 0], by decide, by decide⟩
    generalize hj : σ 0 = j at ha0
    rcases hsign with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩ <;> fin_cases j <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at ha0
    · exact hfinish ⟨1, fun i => by fin_cases i <;> dsimp <;> omega⟩
    · exact hfinish ⟨Equiv.swap 0 1, fun i => by fin_cases i <;> simp [Equiv.swap_apply_def] <;> omega⟩
    · exact hfinish ⟨p2, fun i => by fin_cases i <;> simp [p2] <;> omega⟩
    · exact hfinish ⟨p3, fun i => by fin_cases i <;> simp [p3] <;> omega⟩
    · exact hfinish ⟨1, fun i => by fin_cases i <;> dsimp <;> omega⟩
    · exact hfinish ⟨Equiv.swap 0 1, fun i => by fin_cases i <;> simp [Equiv.swap_apply_def] <;> omega⟩
    · exact hfinish ⟨p2, fun i => by fin_cases i <;> simp [p2] <;> omega⟩
    · exact hfinish ⟨p3, fun i => by fin_cases i <;> simp [p3] <;> omega⟩
  have hb0 := hv_abs 0; have hb1 := hv_abs 1; have hb2 := hv_abs 2; have hb3 := hv_abs 3
  fin_cases k
  · simp only [pow_zero, one_mul] at hw
    refine hfinish ⟨1, fun i => ?_⟩; rw [← hw]; change v i = a i
    have hp : 0 ≤ v i := by change 0 ≤ f4ToU (b4ToF4Weyl s σ • c₁) i; rw [hw]; fin_cases i <;> (dsimp; omega)
    have hnn := ha_nn i; have := hv_eq i; rcases Int.units_eq_one_or (s i) with hs | hs <;> simp [hs] at this <;> omega
  · simp only [pow_one, mul_smul] at hw
    have ht := hv_tri (b4ToF4Weyl s σ • c₁); rw [hw] at ht
    change 2 * f4ToU c₂ 0 = -(v 0 + v 1 + v 2 + v 3) ∧ 2 * f4ToU c₂ 1 = v 0 + v 1 - v 2 - v 3 ∧
      2 * f4ToU c₂ 2 = v 0 - v 1 + v 2 - v 3 ∧ 2 * f4ToU c₂ 3 = v 0 - v 1 - v 2 + v 3 at ht
    exact hcases (by omega) (Or.inl ⟨by omega, by omega, by omega⟩)
  · simp only [mul_smul] at hw
    have ht := hv_tri2 (b4ToF4Weyl s σ • c₁); rw [hw] at ht
    change 2 * f4ToU c₂ 0 = -v 0 + v 1 + v 2 + v 3 ∧ 2 * f4ToU c₂ 1 = -v 0 + v 1 - v 2 - v 3 ∧
      2 * f4ToU c₂ 2 = -v 0 - v 1 + v 2 - v 3 ∧ 2 * f4ToU c₂ 3 = -v 0 - v 1 - v 2 + v 3 at ht
    exact hcases (by omega) (Or.inr ⟨by omega, by omega, by omega⟩)

/-- Every dominant weight `c` strictly maximizes `f4Height` on its `W(F₄)`-orbit. -/
theorem f4_dom_strict_max_height {c : Fin 4 → ℤ} (hc : f4IsDom c) (w : F4Weyl) :
    w • c = c ∨ f4Height (w • c) < f4Height c := by
  obtain ⟨u, _, hmax⟩ := Finset.exists_max_image (Finset.univ : Finset F4Weyl) (fun u => f4Height (u • c)) ⟨1, Finset.mem_univ _⟩
  have hdom_of_max (z : F4Weyl) (hz : ∀ y : F4Weyl, f4Height (y • c) ≤ f4Height (z • c)) : f4IsDom (z • c) := fun i => by
    by_contra hlt; push Not at hlt
    have hle := hz (f4SimpleRefl i * z)
    have hstep : f4Height ((f4SimpleRefl i * z) • c) = f4Height (z • c) - (f4SimpleCoroots i ⬝ᵥ (z • c)) * f4Height (f4SimpleRoots i) := by
      rw [mul_smul, f4SimpleRefl_smul, sub_eq_add_neg, f4Height_add, f4Height_neg, f4Height_smul]; ring
    have hpos : 0 < f4Height (f4SimpleRoots i) := by fin_cases i <;> decide
    nlinarith
  have huc : u • c = c := f4_dominant_orbit_unique (hdom_of_max u fun y => hmax y (Finset.mem_univ y)) hc u⁻¹ (by rw [inv_smul_smul])
  have hle : f4Height (w • c) ≤ f4Height c := by simpa [huc] using hmax w (Finset.mem_univ w)
  by_cases heq : f4Height (w • c) = f4Height c
  · left; exact f4_dominant_orbit_unique (hdom_of_max w fun y => (hmax y (Finset.mem_univ y)).trans (by rw [huc, heq])) hc w⁻¹ (by rw [inv_smul_smul])
  · exact Or.inr (lt_of_le_of_ne hle heq)

/-! ### 2. Group Ring `ℤ[P(F₄)]`, Weyl Denominator Product Identity, and Dense Cancellation -/

def f4AlgAct (w : F4Weyl) : F4Alg →+* F4Alg :=
  AddMonoidAlgebra.mapDomainRingHom ℤ ⟨⟨(w • ·), Matrix.mulVec_zero _⟩, fun a b => Matrix.mulVec_add w.val a b⟩
def f4AlgEval (θ : Fin 4 → ℝ) : F4Alg →ₐ[ℤ] ℂ :=
  AddMonoidAlgebra.lift (R := ℤ) (M := Fin 4 → ℤ) (A := ℂ)
    ⟨⟨fun x => torusChar 4 (Multiplicative.toAdd x) θ, by simp [torusChar]⟩, fun a b => (torusChar_add 4 _ _ θ).symm⟩
def f4AlgAlt (s : Fin 4 → ℤ) : F4Alg := ∑ w : F4Weyl, (f4WeylSign w : ℤ) • AddMonoidAlgebra.single (w • s) 1
def f4AlgDenom : F4Alg := f4AlgAlt f4Rho
def f4AlgDenomProd : F4Alg := AddMonoidAlgebra.single f4Rho 1 * ∏ α ∈ f4PosRoots, (1 - AddMonoidAlgebra.single (-α) 1)
def f4WeylAlt (s : Fin 4 → ℤ) (θ : Fin 4 → ℝ) : ℂ := weylAlt f4CompactWeylData s θ
def f4WeylDenomProd (θ : Fin 4 → ℝ) : ℂ := torusChar 4 f4Rho θ * ∏ α ∈ f4PosRoots, (1 - torusChar 4 (-α) θ)

lemma f4AlgAct_coeff (w : F4Weyl) (p : F4Alg) (c : Fin 4 → ℤ) : (f4AlgAct w p).coeff c = p.coeff (w⁻¹ • c) := by
  have hinj : Function.Injective (fun x : Fin 4 → ℤ => w • x) := fun _ _ h => by simpa [inv_smul_smul] using congrArg (w⁻¹ • ·) h
  change (Finsupp.mapDomain (w • ·) p.coeff) c = p.coeff (w⁻¹ • c)
  simpa [smul_inv_smul] using Finsupp.mapDomain_apply hinj p.coeff (w⁻¹ • c)
lemma f4AlgAct_single (w : F4Weyl) (c : Fin 4 → ℤ) (m : ℤ) : f4AlgAct w (AddMonoidAlgebra.single c m) = AddMonoidAlgebra.single (w • c) m :=
  AddMonoidAlgebra.mapDomain_single
lemma f4AlgAct_one (p : F4Alg) : f4AlgAct 1 p = p := AddMonoidAlgebra.ext (Finsupp.ext fun c => by simp [f4AlgAct_coeff])
lemma f4AlgAct_mul_act (w₁ w₂ : F4Weyl) (p : F4Alg) : f4AlgAct (w₁ * w₂) p = f4AlgAct w₁ (f4AlgAct w₂ p) :=
  AddMonoidAlgebra.ext (Finsupp.ext fun c => by simp [f4AlgAct_coeff, mul_smul])
lemma f4AlgAct_smul (w : F4Weyl) (k : ℤ) (p : F4Alg) : f4AlgAct w (k • p) = k • f4AlgAct w p :=
  AddMonoidAlgebra.ext (Finsupp.ext fun c => by simp)
lemma f4AlgEval_single (θ : Fin 4 → ℝ) (c : Fin 4 → ℤ) (m : ℤ) : f4AlgEval θ (AddMonoidAlgebra.single c m) = (m : ℂ) * torusChar 4 c θ := by
  simp [f4AlgEval]
lemma f4AlgEval_smul (θ : Fin 4 → ℝ) (k : ℤ) (p : F4Alg) : f4AlgEval θ (k • p) = (k : ℂ) * f4AlgEval θ p := by simp [zsmul_eq_mul]
lemma f4AlgEval_algAlt (s : Fin 4 → ℤ) (θ : Fin 4 → ℝ) : f4AlgEval θ (f4AlgAlt s) = f4WeylAlt s θ := by
  rw [f4AlgAlt, map_sum, f4WeylAlt, weylAlt]
  exact Finset.sum_congr rfl fun w _ => by rw [f4AlgEval_smul, f4AlgEval_single, Int.cast_one, one_mul]; rfl

lemma f4AlgAlt_smul (w₀ : F4Weyl) (s : Fin 4 → ℤ) : f4AlgAlt (w₀ • s) = (f4WeylSign w₀ : ℤ) • f4AlgAlt s := by
  refine AddMonoidAlgebra.ext (Finsupp.ext fun c => ?_)
  simp only [f4AlgAlt, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulRight w₀) _ _ fun w => ?_
  have hsq : (f4WeylSign w₀ : ℤ) * (f4WeylSign w₀ : ℤ) = 1 := by rcases Int.units_eq_one_or (f4WeylSign w₀) with h | h <;> simp [h]
  simp only [Equiv.coe_mulRight, map_mul, Units.val_mul, mul_smul]
  linear_combination -((f4WeylSign w : ℤ) * (AddMonoidAlgebra.single (w • w₀ • s) (1 : ℤ)).coeff c) * hsq

lemma f4AlgAct_algAlt (w₀ : F4Weyl) (s : Fin 4 → ℤ) : f4AlgAct w₀ (f4AlgAlt s) = (f4WeylSign w₀ : ℤ) • f4AlgAlt s := by
  rw [f4AlgAlt, map_sum]; simp_rw [f4AlgAct_smul, f4AlgAct_single]
  refine AddMonoidAlgebra.ext (Finsupp.ext fun c => ?_)
  simp only [AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft w₀) _ _ fun w => ?_
  have hsq : (f4WeylSign w₀ : ℤ) * (f4WeylSign w₀ : ℤ) = 1 := by rcases Int.units_eq_one_or (f4WeylSign w₀) with h | h <;> simp [h]
  simp only [Equiv.coe_mulLeft, map_mul, Units.val_mul, mul_smul]
  linear_combination -((f4WeylSign w : ℤ) * (AddMonoidAlgebra.single (w₀ • w • s) (1 : ℤ)).coeff c) * hsq

lemma f4AlgAlt_eq_zero_of_odd_fix {w : F4Weyl} {s : Fin 4 → ℤ} (hfix : w • s = s) (hodd : f4WeylSign w = -1) : f4AlgAlt s = 0 := by
  have h := f4AlgAlt_smul w s; rw [hfix, hodd] at h
  refine AddMonoidAlgebra.ext (Finsupp.ext fun c => ?_)
  have hc := congrArg (fun p : F4Alg => p.coeff c) h
  simp only [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, Units.val_neg, Units.val_one, neg_one_mul] at hc
  simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]; omega

/-- **Exact Algebraic `F₄` Weyl Denominator Product Identity** in `ℤ[P(F₄)]`: `Δ = e^ρ ∏_{α ∈ Φ⁺} (1 - e^{-α})`. -/
theorem f4_algDenom_eq_prod : f4AlgDenom = f4AlgDenomProd := by
  have hskew_refl (i : Fin 4) : f4AlgAct (f4SimpleRefl i) f4AlgDenomProd = -f4AlgDenomProd := by
    obtain ⟨hself, hrho, hmem, hperm⟩ := f4SimpleRefl_posRoots i
    let r := f4SimpleRefl i; let α₀ := f4SimpleRoots i; let S := f4PosRoots.erase α₀
    have hmul_S : f4AlgDenomProd = (AddMonoidAlgebra.single f4Rho 1 * (1 - AddMonoidAlgebra.single (-α₀) 1)) *
        ∏ α ∈ S, (1 - AddMonoidAlgebra.single (-α) 1) := by rw [f4AlgDenomProd, ← Finset.mul_prod_erase f4PosRoots _ hmem, mul_assoc]
    have hhead : f4AlgAct r (AddMonoidAlgebra.single f4Rho 1 * (1 - AddMonoidAlgebra.single (-α₀) 1)) =
        -(AddMonoidAlgebra.single f4Rho 1 * (1 - AddMonoidAlgebra.single (-α₀) 1)) := by
      rw [map_mul, map_sub, f4AlgAct_single, map_one, f4AlgAct_single, hrho,
        show r • (-α₀) = α₀ from by rw [show r • (-α₀) = -(r • α₀) from Matrix.mulVec_neg _ _, hself, neg_neg],
        mul_sub, mul_one, mul_sub, mul_one, AddMonoidAlgebra.single_mul_single, AddMonoidAlgebra.single_mul_single,
        show f4Rho - α₀ + α₀ = f4Rho by abel, show f4Rho + -α₀ = f4Rho - α₀ by abel, mul_one, neg_sub]
    have htail : f4AlgAct r (∏ α ∈ S, (1 - AddMonoidAlgebra.single (-α) 1)) = ∏ α ∈ S, (1 - AddMonoidAlgebra.single (-α) 1) := by
      rw [map_prod]
      have hact (α : Fin 4 → ℤ) : f4AlgAct r (1 - AddMonoidAlgebra.single (-α) 1) = 1 - AddMonoidAlgebra.single (-(r • α)) 1 := by
        rw [map_sub, map_one, f4AlgAct_single, show r • (-α) = -(r • α) from Matrix.mulVec_neg _ _]
      simp_rw [hact]
      have hne_α₀ (α : Fin 4 → ℤ) (hα : α ∈ S) : r • α ≠ α₀ := fun heq => by
        have h1 := congrArg (r • ·) heq; rw [← mul_smul, f4SimpleRefl_mul_self, one_smul, hself] at h1
        have hpos1 := f4_posRoots_cards_and_sum.2.2.2.2.2.1 α (Finset.mem_of_mem_erase hα)
        have hpos2 := f4_posRoots_cards_and_sum.2.2.2.2.2.1 α₀ hmem
        rw [h1, f4Height_neg] at hpos1; dsimp [α₀] at hpos2; omega
      refine Finset.prod_bij (fun α _ => r • α) (fun α hα => Finset.mem_erase.mpr ⟨hne_α₀ α hα, hperm α (Finset.mem_of_mem_erase hα) (Finset.ne_of_mem_erase hα)⟩)
        (fun a _ b _ h => by simpa [← mul_smul, f4SimpleRefl_mul_self] using congrArg (r • ·) h)
        (fun β hβ => ⟨r • β, Finset.mem_erase.mpr ⟨hne_α₀ β hβ, hperm β (Finset.mem_of_mem_erase hβ) (Finset.ne_of_mem_erase hβ)⟩,
          by rw [← mul_smul, f4SimpleRefl_mul_self, one_smul]⟩) (fun _ _ => rfl)
    rw [hmul_S, map_mul, hhead, htail, neg_mul]
  have hskew (w : F4Weyl) : f4AlgAct w f4AlgDenomProd = (f4WeylSign w : ℤ) • f4AlgDenomProd := by
    have hw : w ∈ Subgroup.closure (Set.range f4SimpleRefl) := by rw [f4SimpleRefl_closure_eq_top]; trivial
    refine Subgroup.closure_induction (p := fun w _ => f4AlgAct w f4AlgDenomProd = (f4WeylSign w : ℤ) • f4AlgDenomProd)
      (by rintro _ ⟨i, rfl⟩; rw [hskew_refl i, f4SimpleRefl_sign i]; simp) (by rw [f4AlgAct_one, map_one]; simp)
      (fun a b _ _ ha hb => by rw [f4AlgAct_mul_act, hb, f4AlgAct_smul, ha, smul_smul, map_mul, Units.val_mul, mul_comm])
      (fun a _ ha => by
        have hsq : (f4WeylSign a : ℤ) * (f4WeylSign a : ℤ) = 1 := by rcases Int.units_eq_one_or (f4WeylSign a) with h | h <;> simp [h]
        have h1 := congrArg (f4AlgAct a⁻¹) ha; rw [← f4AlgAct_mul_act, inv_mul_cancel, f4AlgAct_one, f4AlgAct_smul] at h1
        have h2 := congrArg ((f4WeylSign a : ℤ) • ·) h1.symm; rw [smul_smul, hsq, one_smul] at h2
        have hinv : (f4WeylSign a⁻¹ : ℤ) = (f4WeylSign a : ℤ) := by rw [map_inv]; rcases Int.units_eq_one_or (f4WeylSign a) with h | h <;> simp [h]
        rwa [hinv]) hw
  have hshift_single (a : Fin 4 → ℤ) (Q : F4Alg) (c : Fin 4 → ℤ) : (AddMonoidAlgebra.single a (1 : ℤ) * Q).coeff c = Q.coeff (c - a) := by
    simp [AddMonoidAlgebra.coeff_single_mul_apply, neg_add_eq_sub]
  have hprod_lead : f4AlgDenomProd.coeff f4Rho = 1 ∧ ∀ c, f4AlgDenomProd.coeff c ≠ 0 → c = f4Rho ∨ f4Height c < f4Height f4Rho := by
    have hprod_sub (S : Finset (Fin 4 → ℤ)) (hS : ∀ α ∈ S, 0 < f4Height α) :
        (∏ α ∈ S, (1 - AddMonoidAlgebra.single (-α) (1 : ℤ) : F4Alg)).coeff 0 = 1 ∧
        ∀ c, (∏ α ∈ S, (1 - AddMonoidAlgebra.single (-α) (1 : ℤ) : F4Alg)).coeff c ≠ 0 → c = 0 ∨ f4Height c < 0 := by
      induction S using Finset.induction_on with
      | empty => refine ⟨by simp [AddMonoidAlgebra.one_def], fun c hc => Or.inl (by by_contra hne; exact hc (by rw [Finset.prod_empty, AddMonoidAlgebra.one_def, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne]))⟩
      | insert α T hα ih =>
        obtain ⟨h0, hsupp⟩ := ih fun β hβ => hS β (Finset.mem_insert_of_mem hβ)
        set Q : F4Alg := ∏ β ∈ T, (1 - AddMonoidAlgebra.single (-β) (1 : ℤ))
        have hposα : 0 < f4Height α := hS α (Finset.mem_insert_self α T)
        rw [Finset.prod_insert hα, show (1 - AddMonoidAlgebra.single (-α) (1 : ℤ)) * Q = Q - AddMonoidAlgebra.single (-α) 1 * Q by rw [sub_mul, one_mul]]
        have hsub_c (c : Fin 4 → ℤ) : (Q - AddMonoidAlgebra.single (-α) (1 : ℤ) * Q).coeff c = Q.coeff c - Q.coeff (c + α) := by
          rw [AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply, hshift_single, sub_neg_eq_add]
        refine ⟨?_, fun c hc => ?_⟩
        · rw [hsub_c, h0, zero_add]
          have hα0 : Q.coeff α = 0 := by
            by_contra hne; rcases hsupp α hne with rfl | hlt
            · exact absurd hposα (by decide)
            · omega
          omega
        · rw [hsub_c] at hc
          by_cases h1 : Q.coeff c ≠ 0
          · exact hsupp c h1
          · have h2 : Q.coeff (c + α) ≠ 0 := fun hz => hc (by rw [not_ne_iff.mp h1, hz, sub_self])
            rcases hsupp (c + α) h2 with heq | hlt
            · right; have hht := congrArg f4Height heq; rw [f4Height_add, show f4Height 0 = 0 by decide] at hht; omega
            · right; rw [f4Height_add] at hlt; omega
    obtain ⟨h0, hsupp⟩ := hprod_sub f4PosRoots f4_posRoots_cards_and_sum.2.2.2.2.2.1
    refine ⟨by rw [f4AlgDenomProd, hshift_single, sub_self, h0], fun c hc => ?_⟩
    rw [f4AlgDenomProd, hshift_single] at hc
    rcases hsupp (c - f4Rho) hc with heq | hlt
    · exact Or.inl (sub_eq_zero.mp heq)
    · right; rw [sub_eq_add_neg, f4Height_add, f4Height_neg] at hlt; omega
  have hrho_st : f4CompactWeylData.IsStrictDom f4Rho := by simpa [f4DomWeight] using f4_rho_add_domWeight_strictDom 0
  have hval (c : Fin 4 → ℤ) : f4AlgDenomProd.coeff c = f4AlgDenom.coeff c := by
    obtain ⟨w, hw_dom⟩ := f4_exists_dom_in_orbit c
    have hinv : (f4WeylSign w⁻¹ : ℤ) = (f4WeylSign w : ℤ) := by rw [map_inv]; rcases Int.units_eq_one_or (f4WeylSign w) with h | h <;> simp [h]
    have hact_c (p : F4Alg) (hp : f4AlgAct w⁻¹ p = (f4WeylSign w⁻¹ : ℤ) • p) : p.coeff c = (f4WeylSign w : ℤ) * p.coeff (w • c) := by
      have h1 := congrArg (fun q : F4Alg => q.coeff c) hp
      rw [f4AlgAct_coeff, inv_inv, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, hinv] at h1
      have hsq : (f4WeylSign w : ℤ) * (f4WeylSign w : ℤ) = 1 := by rcases Int.units_eq_one_or (f4WeylSign w) with h | h <;> simp [h]
      linear_combination -(p.coeff c) * hsq + (f4WeylSign w : ℤ) * h1.symm
    rw [hact_c f4AlgDenomProd (hskew w⁻¹), hact_c f4AlgDenom (f4AlgAct_algAlt w⁻¹ f4Rho)]; congr 1
    by_cases hst : f4CompactWeylData.IsStrictDom (w • c)
    · obtain ⟨lam, hlam⟩ := (f4_strictDom_iff_exists_domWeight _).mp hst
      have hht_ge : f4Height f4Rho ≤ f4Height (w • c) := by rw [hlam, f4Height_add]; linarith [f4Height_domWeight_nonneg lam]
      by_cases hrho : w • c = f4Rho
      · rw [hrho, hprod_lead.1]; simp only [f4AlgDenom, f4AlgAlt, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single (1 : F4Weyl) (fun u _ hu => by
          have hne : u • f4Rho ≠ f4Rho := fun h => hu (f4_chamber_disjoint f4Rho f4Rho hrho_st hrho_st u h).2
          rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm, mul_zero]) (fun h => (h (Finset.mem_univ _)).elim)]
        rw [one_smul, map_one, Units.val_one, one_mul, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same]
      · have hL : f4AlgDenomProd.coeff (w • c) = 0 := by by_contra hne; rcases hprod_lead.2 _ hne with he | hlt; exact hrho he; omega
        have hR : f4AlgDenom.coeff (w • c) = 0 := by
          simp only [f4AlgDenom, f4AlgAlt, AddMonoidAlgebra.coeff_sum, AddMonoidAlgebra.coeff_smul, Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul]
          exact Finset.sum_eq_zero fun u _ => by
            have hne : u • f4Rho ≠ w • c := fun h => hrho (f4_chamber_disjoint f4Rho (w • c) hrho_st hst u h).1.symm
            rw [AddMonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne hne.symm, mul_zero]
        rw [hL, hR]
    · obtain ⟨i, hi⟩ : ∃ i : Fin 4, f4SimpleCoroots i ⬝ᵥ (w • c) = 0 := by
        by_contra hall; push Not at hall; exact hst fun i => lt_of_le_of_ne (hw_dom i) (Ne.symm (hall i))
      have hfix : f4SimpleRefl i • (w • c) = w • c := by rw [f4SimpleRefl_smul, hi, zero_smul, sub_zero]
      have hinvr : (f4SimpleRefl i)⁻¹ = f4SimpleRefl i := inv_eq_of_mul_eq_one_left (f4SimpleRefl_mul_self i)
      have hzero (p : F4Alg) (hp : f4AlgAct (f4SimpleRefl i) p = (f4WeylSign (f4SimpleRefl i) : ℤ) • p) : p.coeff (w • c) = 0 := by
        have h1 := congrArg (fun q : F4Alg => q.coeff (w • c)) hp
        rw [f4AlgAct_coeff, hinvr, hfix, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, f4SimpleRefl_sign i] at h1
        change p.coeff (w • c) = (-1 : ℤ) * p.coeff (w • c) at h1; omega
      rw [hzero f4AlgDenomProd (hskew (f4SimpleRefl i)), hzero f4AlgDenom (f4AlgAct_algAlt (f4SimpleRefl i) f4Rho)]
  exact (AddMonoidAlgebra.ext (Finsupp.ext hval)).symm

/-- **Exact `F₄` Weyl Denominator Product & Trigonometric Formulas** on `T⁴`. -/
theorem f4_weylDenom_eq_prod (θ : Fin 4 → ℝ) : f4WeylDenom θ = f4WeylDenomProd θ := by
  calc f4WeylDenom θ = f4AlgEval θ f4AlgDenom := (f4AlgEval_algAlt f4Rho θ).symm
    _ = f4AlgEval θ f4AlgDenomProd := congrArg (f4AlgEval θ) f4_algDenom_eq_prod
    _ = f4WeylDenomProd θ := by
      rw [f4AlgDenomProd, map_mul, f4AlgEval_single, map_prod, f4WeylDenomProd]; simp only [Int.cast_one, one_mul]; congr 1
      exact Finset.prod_congr rfl fun α _ => by rw [map_sub, map_one, f4AlgEval_single]; simp

theorem f4_weylDenom_eq_trig (θ : Fin 4 → ℝ) :
    f4WeylDenom θ = (2 ^ 24 : ℂ) * ∏ α ∈ f4PosRoots, (Real.sin ((∑ i : Fin 4, (α i : ℝ) * θ i) / 2) : ℂ) := by
  rw [f4_weylDenom_eq_prod, f4WeylDenomProd]
  have htc (c : Fin 4 → ℤ) (φ : Fin 4 → ℝ) : torusChar 4 c φ = Complex.exp ((((∑ i : Fin 4, (c i : ℝ) * φ i : ℝ) : ℂ)) * Complex.I) := by
    simp only [torusChar, Fin.prod_univ_four, Fin.sum_univ_four, ← Complex.exp_add]; congr 1; push_cast; ring
  have hrho : torusChar 4 f4Rho θ = ∏ α ∈ f4PosRoots, Complex.exp ((((∑ i : Fin 4, (α i : ℝ) * θ i) / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [htc, ← Complex.exp_sum]; congr 1
    have hsum : ∑ α ∈ f4PosRoots, (∑ i : Fin 4, (α i : ℝ) * θ i) = 2 * ∑ i : Fin 4, (f4Rho i : ℝ) * θ i := by
      rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul]; have hi := congrFun f4_posRoots_cards_and_sum.2.2.2.2.2.2 i
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hi
      have hir : (∑ α ∈ f4PosRoots, (α i : ℝ)) = 2 * (f4Rho i : ℝ) := by exact_mod_cast hi
      rw [hir]; ring
    simp only [← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.sum_div, hsum]; push_cast; ring
  rw [hrho, ← Finset.prod_mul_distrib]
  have hfac (α : Fin 4 → ℤ) : Complex.exp ((((∑ i : Fin 4, (α i : ℝ) * θ i) / 2 : ℝ) : ℂ) * Complex.I) * (1 - torusChar 4 (-α) θ) =
      (2 * Complex.I) * (Real.sin ((∑ i : Fin 4, (α i : ℝ) * θ i) / 2) : ℂ) := by
    set x : ℝ := (∑ i : Fin 4, (α i : ℝ) * θ i) / 2
    have hneg : torusChar 4 (-α) θ = Complex.exp (-(2 * (x : ℂ) * Complex.I)) := by
      rw [htc]; congr 1; simp only [Pi.neg_apply, Int.cast_neg, neg_mul, Finset.sum_neg_distrib, x]; push_cast; ring
    rw [hneg, mul_sub, mul_one, ← Complex.exp_add, Complex.ofReal_sin, Complex.sin,
      show ((x : ℂ) * Complex.I) + -(2 * (x : ℂ) * Complex.I) = -((x : ℂ) * Complex.I) by ring,
      show -(x : ℂ) * Complex.I = -((x : ℂ) * Complex.I) by ring]
    have hI : Complex.I ^ 2 = -1 := Complex.I_sq
    field_simp [Complex.I_ne_zero]; linear_combination -(Complex.exp (-((x : ℂ) * Complex.I)) - Complex.exp ((x : ℂ) * Complex.I)) * hI
  simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, f4_posRoots_cards_and_sum.2.2.1]
  rw [show (Complex.I : ℂ) ^ 24 = 1 by rw [show (24 : ℕ) = 4 * 6 by rfl, pow_mul, Complex.I_pow_four, one_pow], mul_one]

theorem f4WeylDenom_norm_sq_pos_of_regular {θ : Fin 4 → ℝ}
    (hreg : ∀ α ∈ f4PosRoots, Real.sin ((∑ i : Fin 4, (α i : ℝ) * θ i) / 2) ≠ 0) : 0 < ‖f4WeylDenom θ‖ ^ 2 := by
  have hne : f4WeylDenom θ ≠ 0 := by
    rw [f4_weylDenom_eq_trig]; exact mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.mpr fun α hα => Complex.ofReal_ne_zero.mpr (hreg α hα))
  exact sq_pos_of_pos (norm_pos_iff.mpr hne)

/-- **Dense Cancellation on `T⁴`:** continuous functions agreeing after multiplying by `f4WeylDenom` are equal everywhere. -/
theorem eq_of_f4WeylDenom_mul_eq {f g : (Fin 4 → ℝ) → ℂ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ θ : Fin 4 → ℝ, f4WeylDenom θ * f θ = f4WeylDenom θ * g θ) (θ : Fin 4 → ℝ) : f θ = g θ := by
  let v : Fin 4 → ℝ := fun i => ((f4Gram *ᵥ f4Rho) i : ℝ)
  have hv_pos (α : Fin 4 → ℤ) (hα : α ∈ f4PosRoots) : 0 < (∑ i : Fin 4, (α i : ℝ) * v i) / 2 := by
    have hdot : ∑ i : Fin 4, (α i : ℝ) * v i = (f4Height α : ℝ) := by
      have hi : ∑ i : Fin 4, α i * (f4Gram *ᵥ f4Rho) i = f4Height α := by
        simp only [f4Height, f4ToU, f4Gram, Matrix.mulVec, dotProduct, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
      dsimp [v]; exact_mod_cast hi
    rw [hdot]; exact div_pos (Int.cast_pos.mpr (f4_posRoots_cards_and_sum.2.2.2.2.2.1 α hα)) two_pos
  have hpos (a c : ℝ) (hc : 0 < c) : ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ → Real.sin (a + c * t) ≠ 0 := by
    let k : ℤ := Int.floor (a / Real.pi)
    have hlo : (k : ℝ) * Real.pi ≤ a := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le _)
    have hhi : a < ((k : ℝ) + 1) * Real.pi := (div_lt_iff₀ Real.pi_pos).mp (Int.lt_floor_add_one _)
    refine ⟨(((k : ℝ) + 1) * Real.pi - a) / c, div_pos (by linarith) hc, fun t ht0 htd h0 => ?_⟩
    obtain ⟨m, hm⟩ := Real.sin_eq_zero_iff.mp h0
    have hk1 : k < m := by exact_mod_cast lt_of_mul_lt_mul_right (by nlinarith : (k : ℝ) * Real.pi < (m : ℝ) * Real.pi) Real.pi_pos.le
    have hk2 : m < k + 1 := by exact_mod_cast lt_of_mul_lt_mul_right (by have := (lt_div_iff₀ hc).mp htd; linarith : (m : ℝ) * Real.pi < ((k : ℝ) + 1) * Real.pi) Real.pi_pos.le
    omega
  have hδ_ex : ∃ δ : ℝ, 0 < δ ∧ ∀ α ∈ f4PosRoots, ∀ t : ℝ, 0 < t → t < δ →
      Real.sin ((∑ i : Fin 4, (α i : ℝ) * (θ i + t * v i)) / 2) ≠ 0 := by
    have hall : ∀ α : f4PosRoots, ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
        Real.sin ((∑ i : Fin 4, (α.1 i : ℝ) * (θ i + t * v i)) / 2) ≠ 0 := fun ⟨α, hα⟩ => by
      obtain ⟨δ, hδ, hs⟩ := hpos ((∑ i : Fin 4, (α i : ℝ) * θ i) / 2) ((∑ i : Fin 4, (α i : ℝ) * v i) / 2) (hv_pos α hα)
      refine ⟨δ, hδ, fun t ht0 htd => ?_⟩
      rw [show (∑ i : Fin 4, (α i : ℝ) * (θ i + t * v i)) / 2 = (∑ i : Fin 4, (α i : ℝ) * θ i) / 2 + ((∑ i : Fin 4, (α i : ℝ) * v i) / 2) * t by
        simp_rw [mul_add, Finset.sum_add_distrib, ← mul_assoc, mul_comm _ t, mul_assoc, ← Finset.mul_sum]; ring]
      exact hs t ht0 htd
    choose δf hδf_pos hδf_sin using hall
    have hne : (Finset.univ : Finset f4PosRoots).Nonempty := ⟨⟨f4SimpleRoots 0, (f4SimpleRefl_posRoots 0).2.2.1⟩, Finset.mem_univ _⟩
    obtain ⟨αm, _, hmin⟩ := Finset.exists_min_image Finset.univ δf hne
    exact ⟨δf αm, hδf_pos αm, fun α hα t ht0 htd => hδf_sin ⟨α, hα⟩ t ht0 (lt_of_lt_of_le htd (hmin ⟨α, hα⟩ (Finset.mem_univ _)))⟩
  obtain ⟨δ, hδ, hsin⟩ := hδ_ex
  let u : ℕ → (Fin 4 → ℝ) := fun n i => θ i + (δ / ((n : ℝ) + 2)) * v i
  have heq (n : ℕ) : f (u n) = g (u n) := by
    have ht0 : 0 < δ / ((n : ℝ) + 2) := div_pos hδ (by positivity)
    have htd : δ / ((n : ℝ) + 2) < δ := (div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 2)).mpr (by nlinarith)
    refine mul_left_cancel₀ ?_ (h (u n))
    rw [f4_weylDenom_eq_trig]; exact mul_ne_zero (by norm_num) (Finset.prod_ne_zero_iff.mpr fun α hα => Complex.ofReal_ne_zero.mpr (hsin α hα _ ht0 htd))
  have htend : Filter.Tendsto (fun n : ℕ => δ / ((n : ℝ) + 2)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hu : Filter.Tendsto u Filter.atTop (nhds θ) := tendsto_pi_nhds.mpr fun i => by
    simpa [u] using tendsto_const_nhds.add (htend.mul tendsto_const_nhds)
  exact tendsto_nhds_unique (hf.continuousAt.tendsto.comp hu) ((hg.continuousAt.tendsto.comp hu).congr fun n => (heq n).symm)

end
end EverythingIsALie.CompactLie.F4Chars
