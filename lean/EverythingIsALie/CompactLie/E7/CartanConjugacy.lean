/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E7.LieCartan
import EverythingIsALie.CompactLie.E7.TorusOrthogonality

/-!
# Hunt Variational Cartan Conjugacy and Unconditional Dominant Chamber Uniqueness for Compact `E₇`

Builds on `CompactE7LieCartan`, `CompactE7TorusOrthogonality`, and `HuntCartanConjugacy` to prove:
1. **Hunt Variational Cartan & Maximal-Torus Conjugacy:** every `X : E7LieAlg` is `CompactE7`-conjugate
   to a dominant Cartan vector (`e7_exists_conj_dominant_cartan`, `e7_exists_conj_cartan`), and every
   exponential `e7Exp X t` is `CompactE7`-conjugate into `T⁷` (`e7_exp_exists_conj_torus`).
2. **Unconditional Closed Dominant Weyl-Chamber Existence & Uniqueness:** real strict chamber
   disjointness (`e7_real_chamber_disjoint`), closed-chamber dominance inequality
   (`e7_weyl_dominant_dot_le`), exact Cartan orbit classification (`e7_conj_cartan_iff_weyl`),
   existence and uniqueness of the dominant Cartan representative (`e7_exists_unique_dominant_cartan`),
   and Chevalley restriction injectivity (`e7_chevalley_restriction_injective`).
-/

namespace EverythingIsALie.CompactLie.E7Lie
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.E7
open EverythingIsALie.CompactLie.E7Group EverythingIsALie.CompactLie.E7Weyl
noncomputable section

/-! ### 1. Dominant Chamber Coordinates and `W(E₇)` Action -/

def e7WeylMatR (w : E7Weyl) : Matrix (Fin 7) (Fin 7) ℝ := w.val.map (Int.cast : ℤ → ℝ)

/-- Simple-root pairings `α_k(ψ) = (C_{E₇} ψ)_k` for a Cartan angle `ψ : Fin 7 → ℝ`. -/
def e7SimpleRootPair (ψ : Fin 7 → ℝ) : Fin 7 → ℝ := e7CartanR *ᵥ ψ

/-- Closed dominant Weyl chamber predicate on Cartan angles `ψ : Fin 7 → ℝ`. -/
def IsDominantE7Cartan (ψ : Fin 7 → ℝ) : Prop := ∀ k : Fin 7, 0 ≤ e7SimpleRootPair ψ k

private lemma e7WeylMatR_one : e7WeylMatR 1 = 1 := by
  ext i j; simp [e7WeylMatR, show (1 : E7Weyl).val = 1 from rfl, Matrix.one_apply]

private lemma e7WeylMatR_mul (u v : E7Weyl) : e7WeylMatR (u * v) = e7WeylMatR u * e7WeylMatR v := by
  ext i j; change ((u.val * v.val) i j : ℝ) = _; simp [e7WeylMatR, Matrix.mul_apply]

private lemma e7GramR_symm (i j : Fin 7) : e7GramR i j = e7GramR j i := by
  have h : CompactE7.e7Gram i j = CompactE7.e7Gram j i := by fin_cases i <;> fin_cases j <;> decide
  simp only [e7GramR, Matrix.map_apply]; exact_mod_cast h

private lemma e7CartanR_symm (i j : Fin 7) : e7CartanR i j = e7CartanR j i := by
  have h : CompactE7.e7Cartan i j = CompactE7.e7Cartan j i := by fin_cases i <;> fin_cases j <;> decide
  simp only [e7CartanR, Matrix.map_apply]; exact_mod_cast h

private lemma e7WeylMatR_orth (w : E7Weyl) : (e7WeylMatR w)ᵀ * e7GramR * e7WeylMatR w = e7GramR := by
  ext i j; have h := congrFun (congrFun w.orth i) j
  simp only [e7WeylMatR, e7GramR, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply] at h ⊢
  exact_mod_cast h

private lemma e7WeylMatR_gram_dot (w : E7Weyl) (x y : Fin 7 → ℝ) :
    (e7WeylMatR w *ᵥ x) ⬝ᵥ (e7GramR *ᵥ (e7WeylMatR w *ᵥ y)) = x ⬝ᵥ (e7GramR *ᵥ y) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul, Matrix.dotProduct_mulVec,
    Matrix.vecMul_vecMul, e7WeylMatR_orth w, ← Matrix.dotProduct_mulVec]

lemma e7SimpleRootPair_weylAngleAct (w : E7Weyl) (ψ : Fin 7 → ℝ) :
    e7SimpleRootPair (e7WeylAngleAct w ψ) = e7WeylMatR w *ᵥ e7SimpleRootPair ψ := by
  have hmat : e7CartanR * (w⁻¹.valᵀ.map (Int.cast : ℤ → ℝ)) = e7WeylMatR w * e7CartanR := by
    have h1 : (w⁻¹.valᵀ.map (Int.cast : ℤ → ℝ)) * e7GramR = e7GramR * e7WeylMatR w := by
      have h0 := congrArg (fun X => X * e7WeylMatR w) (e7WeylMatR_orth w⁻¹)
      have hinv : e7WeylMatR w⁻¹ * e7WeylMatR w = 1 := by rw [← e7WeylMatR_mul, inv_mul_cancel, e7WeylMatR_one]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hinv, Matrix.mul_one] at h0
      simpa [e7WeylMatR, Matrix.mul_assoc, Matrix.transpose_map] using h0
    have h2 := congrArg (fun X => e7CartanR * X) h1
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, e7CartanR_mul_e7GramR, Matrix.smul_mul, Matrix.one_mul] at h2
    have h3 := congrArg (fun X => X * e7CartanR) h2
    rw [Matrix.mul_assoc, e7GramR_mul_e7CartanR, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul] at h3
    exact smul_right_injective _ (by norm_num : (2 : ℝ) ≠ 0) h3
  simp only [e7SimpleRootPair, e7WeylAngleAct, Matrix.mulVec_mulVec, hmat]

private lemma e7Inner_ofCartan_eq_gram (ψ₁ ψ₂ : Fin 7 → ℝ) :
    e7Inner (e7OfCartan ψ₁) (e7OfCartan ψ₂) = (1 / 2 : ℝ) * (e7SimpleRootPair ψ₁ ⬝ᵥ (e7GramR *ᵥ e7SimpleRootPair ψ₂)) := by
  rw [e7Inner_ofCartan, e7SimpleRootPair, e7SimpleRootPair, Matrix.mulVec_mulVec, e7GramR_mul_e7CartanR,
    Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul]
  have hsym : (e7CartanR *ᵥ ψ₁) ⬝ᵥ ψ₂ = ψ₁ ⬝ᵥ (e7CartanR *ᵥ ψ₂) := by
    simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [e7CartanR_symm i j]; ring
  rw [hsym]; ring

private lemma e7GramR_mulVec_simpleRoot (k : Fin 7) :
    e7GramR *ᵥ (fun i => (CompactE7.e7SimpleRoot k i : ℝ)) = (2 : ℝ) • Pi.single k 1 := by
  funext i
  have h := congrFun (congrFun CompactE7.e7Gram_mul_e7Cartan i) k
  simp only [e7GramR, CompactE7.e7SimpleRoot, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.mul_apply,
    Matrix.smul_apply, Matrix.one_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul] at h ⊢
  have hsym (j : Fin 7) : CompactE7.e7Cartan k j = CompactE7.e7Cartan j k := by fin_cases k <;> fin_cases j <;> decide
  have hcast : ∑ j : Fin 7, (CompactE7.e7Gram i j : ℝ) * (CompactE7.e7Cartan k j : ℝ) =
      (((∑ j : Fin 7, CompactE7.e7Gram i j * CompactE7.e7Cartan j k : ℤ) : ℝ)) := by
    simp only [Int.cast_sum, Int.cast_mul, hsym]
  rw [hcast, h]; by_cases hik : i = k <;> simp [hik]

/-! ### 2. Hunt Variational Cartan Conjugacy and Maximal-Torus Conjugacy -/

/-- **Hunt Variational Dominant Cartan Conjugacy:** every `X : E7LieAlg` is `CompactE7`-conjugate
to a dominant Cartan element `e7OfCartan ψ` (`IsDominantE7Cartan ψ`). -/
theorem e7_exists_conj_dominant_cartan (X : E7LieAlg) :
    ∃ g : CompactE7, ∃ ψ : Fin 7 → ℝ, IsDominantE7Cartan ψ ∧ e7AdAct g X = e7OfCartan ψ := by
  obtain ⟨h, hhR, hmax, hcomm⟩ := hunt_variational_commuting
    e7CoordBracket e7CoordBracket_add_right e7CoordBracket_smul_right e7CoordBracket_skew
    dotProduct_e7CoordBracket_skew e7AdO133.range isCompact_e7AdO133_range
    (fun z t => ⟨e7AdO133 (e7Exp (e7Coord.symm z) t), ⟨e7Exp (e7Coord.symm z) t, rfl⟩, fun v => by
      simpa [LinearEquiv.apply_symm_apply] using e7AdO133_e7Exp_eq_exp_ad (e7Coord.symm z) t v⟩)
    (e7Coord X) (e7Coord e7RegCartan)
  obtain ⟨g, rfl⟩ := hhR
  have hbr : e7Bracket (e7AdAct g X) e7RegCartan = 0 := e7Coord.injective <| by
    rw [map_zero]; simpa [e7CoordBracket, e7AdO133_mulVec, LinearEquiv.symm_apply_apply] using hcomm
  obtain ⟨ψ, hψ⟩ := (e7_bracket_reg_eq_zero_iff (e7AdAct g X)).mp hbr
  refine ⟨g, ψ, fun k => ?_, hψ⟩
  obtain ⟨gw, hgw⟩ := e7_weyl_realize_cartan (CompactE7.e7Refl k)
  have hle := hmax (e7AdO133 (gw * g)) ⟨gw * g, rfl⟩
  rw [map_mul, show (e7AdO133 gw * e7AdO133 g).1 = (e7AdO133 gw).1 * (e7AdO133 g).1 from rfl,
    ← Matrix.mulVec_mulVec, e7AdO133_mulVec, e7AdO133_mulVec, hψ, hgw,
    dotProduct_e7Coord, dotProduct_e7Coord, e7RegCartan, e7Inner_ofCartan_eq_gram, e7Inner_ofCartan_eq_gram,
    e7SimpleRootPair_weylAngleAct] at hle
  have hsr : e7WeylMatR (CompactE7.e7Refl k) *ᵥ e7SimpleRootPair ψ =
      e7SimpleRootPair ψ - e7SimpleRootPair ψ k • (fun i => (CompactE7.e7SimpleRoot k i : ℝ)) := by
    funext i; simp only [e7WeylMatR, CompactE7.e7Refl, CompactE7.e7ReflMat, CompactE7.e7SimpleRoot,
      Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Int.cast_sub, Int.cast_ite,
      Int.cast_one, Int.cast_zero, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
      Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hrho : e7SimpleRootPair e7RhoAngle = fun _ => 1 := e7CartanR_mulVec_rho
  have hdot_sym (v : Fin 7 → ℝ) : v ⬝ᵥ (e7GramR *ᵥ fun _ => 1) = (fun _ => (1 : ℝ)) ⬝ᵥ (e7GramR *ᵥ v) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [e7GramR_symm i j]; ring
  rw [hsr, hrho, sub_dotProduct, smul_dotProduct, smul_eq_mul, hdot_sym (fun i => (CompactE7.e7SimpleRoot k i : ℝ)),
    e7GramR_mulVec_simpleRoot k, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul] at hle
  linarith

/-- **Hunt Variational Cartan Conjugacy:** every `X : E7LieAlg` is `CompactE7`-conjugate into `t₇`. -/
theorem e7_exists_conj_cartan (X : E7LieAlg) :
    ∃ g : CompactE7, ∃ ψ : Fin 7 → ℝ, e7AdAct g X = e7OfCartan ψ := by
  obtain ⟨g, ψ, _, hψ⟩ := e7_exists_conj_dominant_cartan X; exact ⟨g, ψ, hψ⟩

/-- **Exponential Maximal-Torus Conjugacy:** every exponential element `e7Exp X t` is
`CompactE7`-conjugate into the maximal torus `e7TorusAngle`. -/
theorem e7_exp_exists_conj_torus (X : E7LieAlg) (t : ℝ) :
    ∃ g : CompactE7, ∃ ψ : Fin 7 → ℝ, g * e7Exp X t * g⁻¹ = e7TorusAngle ψ := by
  obtain ⟨g, ψ, hψ⟩ := e7_exists_conj_cartan X
  exact ⟨g, t • ψ, by rw [e7Exp_conj, hψ, e7Exp_ofCartan_eq_torus]⟩

/-! ### 3. Real Chamber Disjointness, Dominance Inequality, and Cartan Orbit Classification -/

/-- **Real Strict Chamber Disjointness for `W(E₇)`:** deduced from integer `e7_chamber_disjoint`
via explicit floor approximation. -/
theorem e7_real_chamber_disjoint (y z : Fin 7 → ℝ)
    (hy : ∀ i : Fin 7, 0 < y i) (hz : ∀ i : Fin 7, 0 < z i)
    (w : E7Weyl) (hw : e7WeylMatR w *ᵥ y = z) : y = z ∧ w = 1 := by
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : Fin 7 => min (y i) (z i)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => lt_min (hy i) (hz i)
  have hm_y (i : Fin 7) : m ≤ y i := le_trans (Finset.inf'_le _ (Finset.mem_univ i)) (min_le_left _ _)
  have hm_z (i : Fin 7) : m ≤ z i := le_trans (Finset.inf'_le _ (Finset.mem_univ i)) (min_le_right _ _)
  let M : ℝ := 1 + ∑ i : Fin 7, ∑ j : Fin 7, |(w.val i j : ℝ)|
  have hM1 : 1 ≤ M := by
    have hnn : 0 ≤ ∑ a : Fin 7, ∑ b : Fin 7, |(w.val a b : ℝ)| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  let N : ℕ := Nat.ceil (2 * M / m) + 1
  have hNm : 2 * M < (N : ℝ) * m := (div_lt_iff₀ hm_pos).mp <| by
    have hle : 2 * M / m ≤ (Nat.ceil (2 * M / m) : ℝ) := Nat.le_ceil _
    have : (N : ℝ) = (Nat.ceil (2 * M / m) : ℝ) + 1 := by simp [N]
    linarith
  let c₁ : Fin 7 → ℤ := fun i => ⌊(N : ℝ) * y i⌋
  have hc₁_pos (i : Fin 7) : 0 < CompactE7.e7SimpleCoroots i ⬝ᵥ c₁ := by
    simp only [CompactE7.e7SimpleCoroots, single_dotProduct, one_mul]
    have hfl : (N : ℝ) * y i - 1 < (c₁ i : ℝ) := Int.sub_one_lt_floor _
    have hMy : (N : ℝ) * m ≤ (N : ℝ) * y i := mul_le_mul_of_nonneg_left (hm_y i) (Nat.cast_nonneg N)
    exact_mod_cast (show (0 : ℝ) < (c₁ i : ℝ) by linarith)
  have hc₂_pos (i : Fin 7) : 0 < CompactE7.e7SimpleCoroots i ⬝ᵥ (w.val *ᵥ c₁) := by
    simp only [CompactE7.e7SimpleCoroots, single_dotProduct, one_mul]
    have hcast : (((w.val *ᵥ c₁) i : ℤ) : ℝ) =
        (N : ℝ) * z i + ∑ j : Fin 7, (w.val i j : ℝ) * ((c₁ j : ℝ) - (N : ℝ) * y j) := by
      have hzi : z i = ∑ j : Fin 7, (w.val i j : ℝ) * y j := by
        simpa [e7WeylMatR, Matrix.mulVec, dotProduct] using (congrFun hw i).symm
      rw [hzi, Finset.mul_sum]; simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have herr : |∑ j : Fin 7, (w.val i j : ℝ) * ((c₁ j : ℝ) - (N : ℝ) * y j)| ≤ M := by
      calc |∑ j : Fin 7, (w.val i j : ℝ) * ((c₁ j : ℝ) - (N : ℝ) * y j)|
          ≤ ∑ j : Fin 7, |(w.val i j : ℝ) * ((c₁ j : ℝ) - (N : ℝ) * y j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin 7, |(w.val i j : ℝ)| := Finset.sum_le_sum fun j _ => by
            rw [abs_mul]
            have hle1 : |(c₁ j : ℝ) - (N : ℝ) * y j| ≤ 1 := by
              have h1 : (c₁ j : ℝ) ≤ (N : ℝ) * y j := Int.floor_le _
              have h2 : (N : ℝ) * y j - 1 < (c₁ j : ℝ) := Int.sub_one_lt_floor _
              rw [abs_le]; constructor <;> linarith
            calc |(w.val i j : ℝ)| * |(c₁ j : ℝ) - (N : ℝ) * y j| ≤ |(w.val i j : ℝ)| * 1 := mul_le_mul_of_nonneg_left hle1 (abs_nonneg _)
              _ = |(w.val i j : ℝ)| := mul_one _
        _ ≤ ∑ a : Fin 7, ∑ j : Fin 7, |(w.val a j : ℝ)| :=
            Finset.single_le_sum (f := fun a => ∑ j : Fin 7, |(w.val a j : ℝ)|)
              (fun a _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
        _ ≤ M := by linarith
    have hlow := (abs_le.mp herr).1
    have hMz : (N : ℝ) * m ≤ (N : ℝ) * z i := mul_le_mul_of_nonneg_left (hm_z i) (Nat.cast_nonneg N)
    exact_mod_cast (show (0 : ℝ) < (((w.val *ᵥ c₁) i : ℤ) : ℝ) by linarith)
  have hw1 : w = 1 := (CompactE7.e7_chamber_disjoint c₁ (w.val *ᵥ c₁) hc₁_pos hc₂_pos w rfl).2
  subst hw1; rw [e7WeylMatR_one, Matrix.one_mulVec] at hw; exact ⟨hw, rfl⟩

private lemma e7_weyl_dominant_dot_le_strict (x y : Fin 7 → ℝ)
    (hx : ∀ i : Fin 7, 0 < x i) (hy : ∀ i : Fin 7, 0 < y i) (w : E7Weyl) :
    x ⬝ᵥ (e7GramR *ᵥ (e7WeylMatR w *ᵥ y)) ≤ x ⬝ᵥ (e7GramR *ᵥ y) := by
  obtain ⟨w₀, hw₀_max⟩ := Finite.exists_max
    (fun u : E7Weyl => x ⬝ᵥ (e7GramR *ᵥ (e7WeylMatR u *ᵥ y)))
  let z : Fin 7 → ℝ := e7WeylMatR w₀ *ᵥ y
  have hz_pos (k : Fin 7) : 0 < z k := by
    have hstep : e7WeylMatR (CompactE7.e7Refl k * w₀) *ᵥ y =
        z - z k • (fun i => (CompactE7.e7SimpleRoot k i : ℝ)) := by
      rw [e7WeylMatR_mul, ← Matrix.mulVec_mulVec]; funext i
      simp only [z, e7WeylMatR, CompactE7.e7Refl, CompactE7.e7ReflMat, CompactE7.e7SimpleRoot,
        Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Int.cast_sub, Int.cast_ite,
        Int.cast_one, Int.cast_zero, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
    have hle := hw₀_max (CompactE7.e7Refl k * w₀)
    rw [hstep, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      e7GramR_mulVec_simpleRoot k, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul] at hle
    have hnn : 0 ≤ z k := by nlinarith [hx k]
    have hne : z k ≠ 0 := fun h0 => by
      have hsk_mem : CompactE7.e7SimpleRoot k ∈ CompactE7.e7Roots :=
        CompactE7.e7_mem_roots_of_norm4 (by fin_cases k <;> decide)
      let r : Fin 7 → ℤ := w₀⁻¹ • CompactE7.e7SimpleRoot k
      have hr_mem : r ∈ CompactE7.e7Roots := CompactE7.e7Weyl_mem_roots w₀⁻¹ hsk_mem
      have hr_dot : (fun i => (r i : ℝ)) ⬝ᵥ (e7GramR *ᵥ y) = 0 := by
        have hr_eq : (fun i => (r i : ℝ)) = e7WeylMatR w₀⁻¹ *ᵥ fun i => (CompactE7.e7SimpleRoot k i : ℝ) := by
          funext i; change (((w₀⁻¹.val *ᵥ CompactE7.e7SimpleRoot k) i : ℤ) : ℝ) = _
          simp [e7WeylMatR, Matrix.mulVec, dotProduct]
        have h1 : e7WeylMatR w₀ *ᵥ (e7WeylMatR w₀⁻¹ *ᵥ fun i => (CompactE7.e7SimpleRoot k i : ℝ)) =
            fun i => (CompactE7.e7SimpleRoot k i : ℝ) := by
          rw [Matrix.mulVec_mulVec, ← e7WeylMatR_mul, mul_inv_cancel, e7WeylMatR_one, Matrix.one_mulVec]
        rw [hr_eq, ← e7WeylMatR_gram_dot w₀, h1]
        have hsym2 : (fun i => (CompactE7.e7SimpleRoot k i : ℝ)) ⬝ᵥ (e7GramR *ᵥ z) =
            z ⬝ᵥ (e7GramR *ᵥ fun i => (CompactE7.e7SimpleRoot k i : ℝ)) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [e7GramR_symm i j]; ring
        rw [hsym2, e7GramR_mulVec_simpleRoot k, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul, h0, mul_zero]
      have hgram_ne : CompactE7.e7Gram *ᵥ r ≠ 0 := fun hgr0 => by
        have h4 := (CompactE7.e7_root_and_weight_cards.2.2.2.2.2.2.1 r hr_mem).1
        rw [hgr0, dotProduct_zero] at h4; norm_num at h4
      have hdot_sym : (fun i => (r i : ℝ)) ⬝ᵥ (e7GramR *ᵥ y) = ∑ i : Fin 7, ((CompactE7.e7Gram *ᵥ r) i : ℝ) * y i := by
        simp only [dotProduct, Matrix.mulVec, e7GramR, Matrix.map_apply, Finset.mul_sum, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          have hs : CompactE7.e7Gram i j = CompactE7.e7Gram j i := by fin_cases i <;> fin_cases j <;> decide
          rw [hs]; ring
      rw [hdot_sym] at hr_dot
      rw [← CompactE7.e7_root_and_weight_cards.2.2.2.2.1] at hr_mem
      rcases Finset.mem_union.mp hr_mem with hp | hn
      · have hge := CompactE7.e7_root_and_weight_cards.2.2.2.2.2.2.2.2.1 r hp
        obtain ⟨j, hj⟩ : ∃ j : Fin 7, 0 < (CompactE7.e7Gram *ᵥ r) j := by
          by_contra hall; push Not at hall; exact hgram_ne (funext fun i => le_antisymm (hall i) (hge i))
        have hpos : 0 < ∑ i : Fin 7, ((CompactE7.e7Gram *ᵥ r) i : ℝ) * y i :=
          Finset.sum_pos' (fun i _ => mul_nonneg (by exact_mod_cast hge i) (le_of_lt (hy i)))
            ⟨j, Finset.mem_univ j, mul_pos (by exact_mod_cast hj) (hy j)⟩
        linarith
      · have hle' := CompactE7.e7_root_and_weight_cards.2.2.2.2.2.2.2.2.2 r hn
        obtain ⟨j, hj⟩ : ∃ j : Fin 7, (CompactE7.e7Gram *ᵥ r) j < 0 := by
          by_contra hall; push Not at hall; exact hgram_ne (funext fun i => le_antisymm (hle' i) (hall i))
        have hneg : 0 < ∑ i : Fin 7, (-((CompactE7.e7Gram *ᵥ r) i : ℝ)) * y i :=
          Finset.sum_pos' (fun i _ => mul_nonneg (neg_nonneg.mpr (by exact_mod_cast hle' i)) (le_of_lt (hy i)))
            ⟨j, Finset.mem_univ j, mul_pos (neg_pos.mpr (by exact_mod_cast hj)) (hy j)⟩
        have hneg' : ∑ i : Fin 7, (-((CompactE7.e7Gram *ᵥ r) i : ℝ)) * y i = -(∑ i : Fin 7, ((CompactE7.e7Gram *ᵥ r) i : ℝ) * y i) := by
          simp [neg_mul, Finset.sum_neg_distrib]
        linarith
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  have hw₀_one : w₀ = 1 := (e7_real_chamber_disjoint y z hy hz_pos w₀ rfl).2
  have h1 : e7WeylMatR w₀ *ᵥ y = y := by rw [hw₀_one, e7WeylMatR_one, Matrix.one_mulVec]
  have hle := hw₀_max w; rwa [h1] at hle

/-- **Closed-Chamber Dominance Inequality for `W(E₇)`:** for any dominant `ψ₁, ψ₂`,
`⟨e7OfCartan (w · ψ₁), e7OfCartan ψ₂⟩ ≤ ⟨e7OfCartan ψ₁, e7OfCartan ψ₂⟩`. -/
theorem e7_weyl_dominant_dot_le {ψ₁ ψ₂ : Fin 7 → ℝ}
    (h₁ : IsDominantE7Cartan ψ₁) (h₂ : IsDominantE7Cartan ψ₂) (w : E7Weyl) :
    e7Inner (e7OfCartan (e7WeylAngleAct w ψ₁)) (e7OfCartan ψ₂) ≤ e7Inner (e7OfCartan ψ₁) (e7OfCartan ψ₂) := by
  let x := e7SimpleRootPair ψ₂; let y := e7SimpleRootPair ψ₁; let u : Fin 7 → ℝ := fun _ => 1
  have hquad (ε : ℝ) (hε : 0 < ε) :
      (x + ε • u) ⬝ᵥ (e7GramR *ᵥ (e7WeylMatR w *ᵥ (y + ε • u))) ≤ (x + ε • u) ⬝ᵥ (e7GramR *ᵥ (y + ε • u)) :=
    e7_weyl_dominant_dot_le_strict (x + ε • u) (y + ε • u)
      (fun i => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x, u, mul_one]; linarith [h₂ i])
      (fun i => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, y, u, mul_one]; linarith [h₁ i]) w
  let A : ℝ := x ⬝ᵥ (e7GramR *ᵥ (e7WeylMatR w *ᵥ y)) - x ⬝ᵥ (e7GramR *ᵥ y)
  let B : ℝ := (x ⬝ᵥ (e7GramR *ᵥ (e7WeylMatR w *ᵥ u)) + u ⬝ᵥ (e7GramR *ᵥ (e7WeylMatR w *ᵥ y))) -
    (x ⬝ᵥ (e7GramR *ᵥ u) + u ⬝ᵥ (e7GramR *ᵥ y))
  let C : ℝ := u ⬝ᵥ (e7GramR *ᵥ (e7WeylMatR w *ᵥ u)) - u ⬝ᵥ (e7GramR *ᵥ u)
  have hA : A ≤ 0 := by
    by_contra hpos; push Not at hpos
    let δ : ℝ := min 1 (A / (2 * (|B| + |C| + 1)))
    have hδ0 : 0 < δ := lt_min zero_lt_one (div_pos hpos (by positivity))
    have hδ1 : δ ≤ 1 := min_le_left _ _
    have hδ2 : δ ≤ A / (2 * (|B| + |C| + 1)) := min_le_right _ _
    have hq := hquad δ hδ0
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add, smul_dotProduct,
      dotProduct_smul, smul_eq_mul] at hq
    have hABC : A + B * δ + C * δ ^ 2 ≤ 0 := by dsimp only [A, B, C]; linarith
    have hB : -(B * δ) ≤ |B| * δ := by
      have h := neg_le_abs (B * δ); rwa [abs_mul, abs_of_pos hδ0] at h
    have hC : -(C * δ ^ 2) ≤ |C| * δ := by
      have h1 : -(C * δ ^ 2) ≤ |C| * δ ^ 2 := by
        have h := neg_le_abs (C * δ ^ 2); rwa [abs_mul, abs_of_pos (sq_pos_of_pos hδ0)] at h
      have hδsq : δ ^ 2 ≤ δ := by nlinarith
      have h2 : |C| * δ ^ 2 ≤ |C| * δ := mul_le_mul_of_nonneg_left hδsq (abs_nonneg C)
      linarith
    have hbound : (|B| + |C| + 1) * δ ≤ A / 2 := by
      have := (le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (|B| + |C| + 1))).mp hδ2; linarith
    linarith
  have hsym (a b : Fin 7 → ℝ) : a ⬝ᵥ (e7GramR *ᵥ b) = b ⬝ᵥ (e7GramR *ᵥ a) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [e7GramR_symm i j]; ring
  rw [e7Inner_ofCartan_eq_gram, e7Inner_ofCartan_eq_gram, e7SimpleRootPair_weylAngleAct, hsym (e7WeylMatR w *ᵥ y) x, hsym y x]
  dsimp only [A] at hA; linarith

/-- **Closed Dominant Chamber Uniqueness under `W(E₇)`:** two dominant Cartan angles in the same
`W(E₇)`-orbit are equal. -/
theorem e7_weyl_dominant_unique {ψ₁ ψ₂ : Fin 7 → ℝ}
    (h₁ : IsDominantE7Cartan ψ₁) (h₂ : IsDominantE7Cartan ψ₂) (w : E7Weyl)
    (hw : e7WeylAngleAct w ψ₁ = ψ₂) : ψ₁ = ψ₂ := by
  have hle := e7_weyl_dominant_dot_le h₁ h₂ w
  rw [hw] at hle
  have hnorm : e7Inner (e7OfCartan ψ₁) (e7OfCartan ψ₁) = e7Inner (e7OfCartan ψ₂) (e7OfCartan ψ₂) := by
    rw [e7Inner_ofCartan_eq_gram, e7Inner_ofCartan_eq_gram, ← hw, e7SimpleRootPair_weylAngleAct, e7WeylMatR_gram_dot]
  have hdiff : e7Inner (e7OfCartan (ψ₁ - ψ₂)) (e7OfCartan (ψ₁ - ψ₂)) = 0 := by
    have hnn : 0 ≤ e7Inner (e7OfCartan (ψ₁ - ψ₂)) (e7OfCartan (ψ₁ - ψ₂)) := by
      rw [← dotProduct_e7Coord]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    have hexp : e7Inner (e7OfCartan (ψ₁ - ψ₂)) (e7OfCartan (ψ₁ - ψ₂)) =
        e7Inner (e7OfCartan ψ₁) (e7OfCartan ψ₁) - 2 * e7Inner (e7OfCartan ψ₁) (e7OfCartan ψ₂) + e7Inner (e7OfCartan ψ₂) (e7OfCartan ψ₂) := by
      rw [map_sub, ← dotProduct_e7Coord, map_sub, sub_dotProduct, dotProduct_sub, dotProduct_sub,
        dotProduct_e7Coord, dotProduct_e7Coord, dotProduct_e7Coord, dotProduct_e7Coord, e7Inner_symm (e7OfCartan ψ₂)]; ring
    linarith
  have hz : e7OfCartan (ψ₁ - ψ₂) = 0 := e7Coord.injective <| funext fun i => by
    rw [← dotProduct_e7Coord] at hdiff; rw [map_zero, Pi.zero_apply]
    exact mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp hdiff i (Finset.mem_univ i))
  exact sub_eq_zero.mp (e7OfCartan_injective (by simpa using hz))

/-- **Exact Cartan Orbit Classification for Compact `E₇`:** two arbitrary Cartan vectors (regular or
singular) are `CompactE7`-conjugate if and only if they lie in the same `W(E₇)`-orbit. -/
theorem e7_conj_cartan_iff_weyl (ψ₁ ψ₂ : Fin 7 → ℝ) :
    (∃ g : CompactE7, e7AdAct g (e7OfCartan ψ₁) = e7OfCartan ψ₂) ↔
      ∃ w : E7Weyl, e7WeylAngleAct w ψ₁ = ψ₂ := by
  constructor
  · rintro ⟨g₀, hg₀⟩
    let y₀ : Fin 133 → ℝ := e7Coord (e7OfCartan ψ₂)
    let K : Subgroup (Matrix.orthogonalGroup (Fin 133) ℝ) :=
      { carrier := {h | h ∈ e7AdO133.range ∧ h.1 *ᵥ y₀ = y₀}
        mul_mem' := fun ha hb => ⟨e7AdO133.range.mul_mem ha.1 hb.1, by
          change (_ * _) *ᵥ y₀ = y₀; rw [← Matrix.mulVec_mulVec, hb.2, ha.2]⟩
        one_mem' := ⟨e7AdO133.range.one_mem, Matrix.one_mulVec y₀⟩
        inv_mem' := fun {a} ha => ⟨e7AdO133.range.inv_mem ha.1, by
          have h1 := congrArg (fun v => (a⁻¹).1 *ᵥ v) ha.2
          simpa [Matrix.mulVec_mulVec, ← Subgroup.coe_mul] using h1.symm⟩ }
    have hK_closed : IsClosed {h : Matrix.orthogonalGroup (Fin 133) ℝ | h.1 *ᵥ y₀ = y₀} :=
      isClosed_eq (continuous_pi fun i => show Continuous (fun h : Matrix.orthogonalGroup (Fin 133) ℝ => ∑ j : Fin 133, h.1 i j * y₀ j) from
        continuous_finsetSum Finset.univ fun j _ =>
          Continuous.mul (f := fun h : Matrix.orthogonalGroup (Fin 133) ℝ => h.1 i j)
            ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)) continuous_const) continuous_const
    have hK_compact : IsCompact (K : Set (Matrix.orthogonalGroup (Fin 133) ℝ)) :=
      isCompact_e7AdO133_range.inter_right hK_closed
    let P : (Fin 133 → ℝ) → Prop := fun u => e7CoordBracket u y₀ = 0
    have hP_br : ∀ x y, P x → P y → P (e7CoordBracket x y) := fun x y hx hy => by
      have hj := e7CoordBracket_jacobi x y y₀
      rw [hy, e7CoordBracket_skew y₀ x, hx, neg_zero,
        show e7CoordBracket x 0 = 0 by simpa using e7CoordBracket_smul_right 0 x 0,
        show e7CoordBracket y 0 = 0 by simpa using e7CoordBracket_smul_right 0 y 0,
        zero_add, zero_add] at hj
      rw [e7CoordBracket_skew] at hj; exact neg_eq_zero.mp hj
    have hK_pres : ∀ h ∈ K, ∀ x, P x → P (h.1 *ᵥ x) := fun h hh x hx => by
      obtain ⟨g, rfl⟩ := hh.1
      change e7CoordBracket ((e7AdO133 g).1 *ᵥ x) y₀ = 0
      rw [← hh.2, ← e7AdO133_preserves_bracket, hx, Matrix.mulVec_zero]
    have hexp : ∀ z, P z → ∀ t : ℝ, ∃ h ∈ K,
        ∀ v, h.1 *ᵥ v = NormedSpace.exp (t • adCLMOf e7CoordBracket e7CoordBracket_add_right e7CoordBracket_smul_right z) v := by
      intro z hz t
      refine ⟨e7AdO133 (e7Exp (e7Coord.symm z) t), ⟨⟨e7Exp (e7Coord.symm z) t, rfl⟩, ?_⟩, fun v => by
        simpa [LinearEquiv.apply_symm_apply] using e7AdO133_e7Exp_eq_exp_ad (e7Coord.symm z) t v⟩
      rw [e7AdO133_e7Exp_eq_exp_ad, LinearEquiv.apply_symm_apply]
      let adz := adCLMOf e7CoordBracket e7CoordBracket_add_right e7CoordBracket_smul_right z
      have hconst (s : ℝ) : HasDerivAt (fun r => NormedSpace.exp (r • adz) y₀) 0 s := by
        have h1 := (ContinuousLinearMap.apply ℝ (Fin 133 → ℝ) y₀).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_exp_smul_const' adz s)
        refine h1.congr_deriv ?_
        have hcomm : adz * NormedSpace.exp (s • adz) = NormedSpace.exp (s • adz) * adz :=
          ((Commute.refl adz).smul_right s).exp_right.eq
        change (adz * NormedSpace.exp (s • adz)) y₀ = 0
        rw [hcomm]; change NormedSpace.exp (s • adz) (e7CoordBracket z y₀) = 0; rw [hz, map_zero]
      have hc := is_const_of_deriv_eq_zero (fun s => (hconst s).differentiableAt) (fun s => (hconst s).deriv) t 0
      simpa [zero_smul, NormedSpace.exp_zero] using hc
    have hcomm_cartan (a b : Fin 7 → ℝ) : e7Bracket (e7OfCartan a) (e7OfCartan b) = 0 := by
      have h := e7Bracket_ofCartan_param a ((su3DiagAlg (e7CartanA b) (CompactE6GUT.e6TriA_sum _), su3DiagAlg (e7CartanB b) (CompactE6GUT.e6TriB_sum _), su3DiagAlg (e7CartanC b) (CompactE6GUT.e6TriC_sum _), 0), e7AngleToU1 b, 0)
      have h0 : e7CartanBracketParam a ((su3DiagAlg (e7CartanA b) (CompactE6GUT.e6TriA_sum _), su3DiagAlg (e7CartanB b) (CompactE6GUT.e6TriB_sum _), su3DiagAlg (e7CartanC b) (CompactE6GUT.e6TriC_sum _), 0), e7AngleToU1 b, 0) = 0 :=
        Prod.ext (Prod.ext (Subtype.ext <| by ext i j; by_cases hij : i = j <;> simp [e7CartanBracketParam, su3CartanBr, su3DiagAlg, hij])
          (Prod.ext (Subtype.ext <| by ext i j; by_cases hij : i = j <;> simp [e7CartanBracketParam, su3CartanBr, su3DiagAlg, hij])
            (Prod.ext (Subtype.ext <| by ext i j; by_cases hij : i = j <;> simp [e7CartanBracketParam, su3CartanBr, su3DiagAlg, hij]) (by funext i j k; simp [e7CartanBracketParam]))))
          (Prod.ext rfl (Prod.ext (by ext i j; simp [e7CartanBracketParam]) (Prod.ext (by ext i j; simp [e7CartanBracketParam]) (by ext i j; simp [e7CartanBracketParam]))))
      simpa [h0, e7OfCartan] using h
    have hPX : P (e7Coord (e7AdAct g₀ e7RegCartan)) := by
      change e7Coord (e7Bracket (e7Coord.symm (e7Coord (e7AdAct g₀ e7RegCartan))) (e7Coord.symm (e7Coord (e7OfCartan ψ₂)))) = 0
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, ← hg₀]
      have hbr : e7Bracket (e7AdAct g₀ e7RegCartan) (e7AdAct g₀ (e7OfCartan ψ₁)) = e7AdAct g₀ (e7Bracket e7RegCartan (e7OfCartan ψ₁)) := Subtype.ext <| by
        change (g₀.1.1 * _ * g₀.1.1ᴴ) * (g₀.1.1 * _ * g₀.1.1ᴴ) - (g₀.1.1 * _ * g₀.1.1ᴴ) * (g₀.1.1 * _ * g₀.1.1ᴴ) = g₀.1.1 * (_ * _ - _ * _) * g₀.1.1ᴴ
        rw [Matrix.mul_sub, Matrix.sub_mul]
        congr 1 <;> (simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc g₀.1.1ᴴ g₀.1.1, unit56_h_mul g₀.1, Matrix.one_mul])
      rw [hbr, e7RegCartan, hcomm_cartan, show e7AdAct g₀ 0 = 0 from Subtype.ext <| by change g₀.1.1 * 0 * g₀.1.1ᴴ = 0; simp, map_zero]
    have hPT : P (e7Coord e7RegCartan) := by
      change e7Coord (e7Bracket (e7Coord.symm (e7Coord e7RegCartan)) (e7Coord.symm (e7Coord (e7OfCartan ψ₂)))) = 0
      rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply, e7RegCartan, hcomm_cartan, map_zero]
    obtain ⟨h₁, hh₁K, _, hbr1⟩ := hunt_variational_subalgebra e7CoordBracket e7CoordBracket_add_right
      e7CoordBracket_smul_right e7CoordBracket_skew dotProduct_e7CoordBracket_skew K hK_compact P
      hP_br hK_pres hexp (e7Coord (e7AdAct g₀ e7RegCartan)) (e7Coord e7RegCartan) hPX hPT
    obtain ⟨g₁, hg₁_eq⟩ := hh₁K.1
    let g : CompactE7 := g₁ * g₀
    have hg_reg : e7Bracket (e7AdAct g e7RegCartan) e7RegCartan = 0 := e7Coord.injective <| by
      rw [map_zero]
      have hact : e7Coord (e7AdAct g e7RegCartan) = h₁.1 *ᵥ e7Coord (e7AdAct g₀ e7RegCartan) := by
        rw [← hg₁_eq, e7AdO133_mulVec]; congr 1; apply Subtype.ext
        change (g₁.1.1 * g₀.1.1) * _ * (g₁.1.1 * g₀.1.1)ᴴ = g₁.1.1 * (g₀.1.1 * _ * g₀.1.1ᴴ) * g₁.1.1ᴴ
        rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
      simpa [e7CoordBracket, ← hact, LinearEquiv.symm_apply_apply] using hbr1
    have had_br (u : CompactE7) (A B : E7LieAlg) : e7Bracket (e7AdAct u A) (e7AdAct u B) = e7AdAct u (e7Bracket A B) :=
      e7Coord.injective <| by
        have h := e7AdO133_preserves_bracket u (e7Coord A) (e7Coord B)
        rw [e7AdO133_mulVec, e7AdO133_mulVec] at h
        simpa [e7CoordBracket, e7AdO133_mulVec, LinearEquiv.symm_apply_apply] using h.symm
    have had_inv (u : CompactE7) (A : E7LieAlg) : e7AdAct u (e7AdAct u⁻¹ A) = A := e7Coord.injective <| by
      rw [← e7AdO133_mulVec, ← e7AdO133_mulVec, Matrix.mulVec_mulVec,
        show (e7AdO133 u).1 * (e7AdO133 u⁻¹).1 = (e7AdO133 (u * u⁻¹)).1 by rw [map_mul]; rfl,
        mul_inv_cancel, map_one]; exact Matrix.one_mulVec _
    have had_zero (u : CompactE7) : e7AdAct u 0 = 0 := e7Coord.injective <| by
      rw [← e7AdO133_mulVec, map_zero, Matrix.mulVec_zero]
    have hg_norm : ∀ ψ : Fin 7 → ℝ, ∃ ψ' : Fin 7 → ℝ, e7AdAct g (e7OfCartan ψ) = e7OfCartan ψ' := fun ψ => by
      have h2 : e7AdAct g (e7Bracket e7RegCartan (e7AdAct g⁻¹ e7RegCartan)) = 0 := by
        rw [← had_br, had_inv]; exact hg_reg
      have h3 : e7Bracket e7RegCartan (e7AdAct g⁻¹ e7RegCartan) = 0 := by
        have h := congrArg (e7AdAct g⁻¹) h2
        rw [show e7AdAct g⁻¹ (e7AdAct g _) = _ by simpa using had_inv g⁻¹ _, had_zero] at h; exact h
      have h1 : e7Bracket (e7AdAct g⁻¹ e7RegCartan) e7RegCartan = 0 := e7Coord.injective <| by
        have h : e7CoordBracket (e7Coord (e7AdAct g⁻¹ e7RegCartan)) (e7Coord e7RegCartan) = 0 := by
          rw [e7CoordBracket_skew, neg_eq_zero]
          simpa [e7CoordBracket, LinearEquiv.symm_apply_apply] using congrArg e7Coord h3
        simpa [e7CoordBracket, LinearEquiv.symm_apply_apply] using h
      obtain ⟨α, hα⟩ := (e7_bracket_reg_eq_zero_iff (e7AdAct g⁻¹ e7RegCartan)).mp h1
      have hcomm_y : e7Bracket (e7AdAct g (e7OfCartan ψ)) e7RegCartan = 0 := by
        conv_lhs => rw [← had_inv g e7RegCartan]
        rw [had_br, hα, hcomm_cartan, had_zero]
      exact (e7_bracket_reg_eq_zero_iff (e7AdAct g (e7OfCartan ψ))).mp hcomm_y
    obtain ⟨w, hw⟩ := e7_normalizer_induces_weyl g hg_norm
    refine ⟨w, e7OfCartan_injective ?_⟩
    rw [← hw ψ₁]
    have hfix : e7AdAct g₁ (e7OfCartan ψ₂) = e7OfCartan ψ₂ := e7Coord.injective <| by
      rw [← e7AdO133_mulVec, hg₁_eq]; exact hh₁K.2
    have hcomp : e7AdAct g (e7OfCartan ψ₁) = e7AdAct g₁ (e7AdAct g₀ (e7OfCartan ψ₁)) := Subtype.ext <| by
      change (g₁.1.1 * g₀.1.1) * _ * (g₁.1.1 * g₀.1.1)ᴴ = g₁.1.1 * (g₀.1.1 * _ * g₀.1.1ᴴ) * g₁.1.1ᴴ
      rw [Matrix.conjTranspose_mul]; simp only [Matrix.mul_assoc]
    rw [hcomp, hg₀, hfix]
  · rintro ⟨w, rfl⟩
    obtain ⟨g, hg⟩ := e7_weyl_realize_cartan w
    exact ⟨g, hg ψ₁⟩

/-- **Unconditional Closed Dominant Weyl-Chamber Uniqueness:** two dominant Cartan elements that
are `CompactE7`-conjugate are equal. -/
theorem e7_dominant_cartan_unique_of_conj {ψ₁ ψ₂ : Fin 7 → ℝ}
    (h₁ : IsDominantE7Cartan ψ₁) (h₂ : IsDominantE7Cartan ψ₂)
    (g : CompactE7) (hg : e7AdAct g (e7OfCartan ψ₁) = e7OfCartan ψ₂) : ψ₁ = ψ₂ := by
  obtain ⟨w, hw⟩ := (e7_conj_cartan_iff_weyl ψ₁ ψ₂).mp ⟨g, hg⟩
  exact e7_weyl_dominant_unique h₁ h₂ w hw

/-- **Unconditional Existence and Uniqueness of the Dominant Cartan Representative:** every
`X : E7LieAlg` has a unique dominant Cartan angle `ψ` in its `CompactE7`-adjoint orbit. -/
theorem e7_exists_unique_dominant_cartan (X : E7LieAlg) :
    ∃! ψ : Fin 7 → ℝ, IsDominantE7Cartan ψ ∧ ∃ g : CompactE7, e7AdAct g X = e7OfCartan ψ := by
  obtain ⟨g, ψ, hdom, hψ⟩ := e7_exists_conj_dominant_cartan X
  refine ⟨ψ, ⟨hdom, g, hψ⟩, fun ψ' ⟨hdom', g', hψ'⟩ => ?_⟩
  have hconj : e7AdAct (g * g'⁻¹) (e7OfCartan ψ') = e7OfCartan ψ := by
    rw [← hψ', ← hψ]; exact Subtype.ext <| by
      change (g.1.1 * g'.1.1ᴴ) * (g'.1.1 * X.1 * g'.1.1ᴴ) * (g.1.1 * g'.1.1ᴴ)ᴴ = g.1.1 * X.1 * g.1.1ᴴ
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
      simp only [Matrix.mul_assoc]
      rw [← Matrix.mul_assoc g'.1.1ᴴ g'.1.1, unit56_h_mul g'.1, Matrix.one_mul, ← Matrix.mul_assoc g'.1.1ᴴ g'.1.1, unit56_h_mul g'.1, Matrix.one_mul]
  exact e7_dominant_cartan_unique_of_conj hdom' hdom (g * g'⁻¹) hconj

/-- **Chevalley Restriction Injectivity on `E7LieAlg`:** any two `CompactE7`-invariant functions on
`E7LieAlg` that agree on the rank-7 Cartan subalgebra `range e7OfCartan` are equal everywhere. -/
theorem e7_chevalley_restriction_injective {α : Type*} (f₁ f₂ : E7LieAlg → α)
    (hf₁ : ∀ g : CompactE7, ∀ X : E7LieAlg, f₁ (e7AdAct g X) = f₁ X)
    (hf₂ : ∀ g : CompactE7, ∀ X : E7LieAlg, f₂ (e7AdAct g X) = f₂ X)
    (hres : ∀ ψ : Fin 7 → ℝ, f₁ (e7OfCartan ψ) = f₂ (e7OfCartan ψ)) : f₁ = f₂ := funext fun X => by
  obtain ⟨g, ψ, hψ⟩ := e7_exists_conj_cartan X
  rw [← hf₁ g X, ← hf₂ g X, hψ, hres ψ]

end
end EverythingIsALie.CompactLie.E7Lie
