/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E8.CartanConjugacy

/-!
# Concrete `E₈` Dominant Weyl-Chamber Uniqueness, Normalizer-to-Weyl Theorem, and Master Theorem

Builds directly on `CompactE8CartanConjugacy` to prove:
1. Euclidean Cartan `W(E₈)` action `e8WeylCartanAct`, full realization of `W(E₈)` on `t₈`,
   real strict chamber disjointness `e8_real_chamber_disjoint`, the closed-chamber dominance
   inequality `e8_weyl_dominant_dot_le`, and Weyl-orbit uniqueness `e8_weyl_dominant_unique`.
2. Normalizer-to-Weyl surjectivity `e8_normalizer_induces_weyl` (`N_{CompactE8}(t₈) → W(E₈)`)
   and exact Cartan orbit classification `e8_conj_cartan_iff_weyl` for arbitrary (regular or
   singular) Cartan elements via Hunt's variational lemma on the stabilizer subgroup.
3. Unconditional closed dominant Weyl-chamber uniqueness `e8_dominant_cartan_unique_of_conj`,
   exact existence-and-uniqueness `e8_exists_unique_dominant_cartan`, and the master theorem
   `compact_e8_cartan_conjugacy_master`.
-/

namespace EverythingIsALie.CompactLie.E8Group
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.Lie.E8AdjointRepBridge
open EverythingIsALie.Lie.SOEvenSpinorRepBridge
noncomputable section

/-! ### 1. Euclidean `W(E₈)` Action, Realization on `t₈`, and Real Chamber Disjointness -/

/-- Euclidean Cartan action of `W(E₈)` on `ℝ⁸`, conjugate to `e8WeylAngleAct`. -/
def e8WeylCartanAct (w : CompactE8.E8Weyl) (φ : Fin 8 → ℝ) : Fin 8 → ℝ :=
  e8AngleFromCartan (e8WeylAngleAct w (e8CartanFromAngle φ))

private abbrev weylMatR (w : CompactE8.E8Weyl) : Matrix (Fin 8) (Fin 8) ℝ :=
  w.val.map (Int.cast : ℤ → ℝ)

private lemma e8Refl_val (k : Fin 8) : (CompactE8.e8Refl k).val = CompactE8.e8ReflMat k := rfl

private lemma weylMatR_orth (w : CompactE8.E8Weyl) :
    (weylMatR w)ᵀ * e8GramR * weylMatR w = e8GramR := by
  ext i j
  have h := congrFun (congrFun w.orth i) j
  simp only [weylMatR, e8GramR, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply] at h ⊢
  exact_mod_cast h

private lemma weylMatR_mul (w₁ w₂ : CompactE8.E8Weyl) :
    weylMatR (w₁ * w₂) = weylMatR w₁ * weylMatR w₂ := by
  ext i j; change (((w₁.val * w₂.val) i j : ℤ) : ℝ) = _; simp [weylMatR, Matrix.mul_apply]

private lemma weylMatR_one : weylMatR (1 : CompactE8.E8Weyl) = 1 := by
  ext i j; change (((1 : Matrix (Fin 8) (Fin 8) ℤ) i j : ℤ) : ℝ) = _
  simp only [Matrix.one_apply]; split_ifs <;> simp

private lemma weylMatR_gram_dot (w : CompactE8.E8Weyl) (u v : Fin 8 → ℝ) :
    (weylMatR w *ᵥ u) ⬝ᵥ (e8GramR *ᵥ (weylMatR w *ᵥ v)) = u ⬝ᵥ (e8GramR *ᵥ v) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose (weylMatR w) u, Matrix.vecMul_vecMul,
    Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, weylMatR_orth, ← Matrix.dotProduct_mulVec]

private lemma e8GramR_mulVec_simpleRoot (k j : Fin 8) :
    (e8GramR *ᵥ fun i => (CompactE8.e8SimpleRoot k i : ℝ)) j = if j = k then 1 else 0 := by
  have hsym : ∀ a b : Fin 8, CompactE8.e8Cartan a b = CompactE8.e8Cartan b a := by
    intro a b; fin_cases a <;> fin_cases b <;> decide
  have h := congrFun (congrFun CompactE8.e8Gram_mul_e8Cartan j) k
  simp only [CompactE8.e8SimpleRoot, e8GramR, Matrix.mulVec, dotProduct, Matrix.mul_apply,
    Matrix.map_apply, Matrix.one_apply, hsym k] at h ⊢
  exact_mod_cast h

lemma e8SimpleRootPair_weylCartanAct (w : CompactE8.E8Weyl) (φ : Fin 8 → ℝ) :
    e8SimpleRootPair (e8WeylCartanAct w φ) = weylMatR w *ᵥ e8SimpleRootPair φ := by
  rw [e8WeylCartanAct, e8SimpleRootPair_angleFromCartan, e8WeylAngleAct,
    e8CartanFromAngle_eq_gram_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  congr 1
  have htrans : (w⁻¹).valᵀ.map (Int.cast : ℤ → ℝ) * e8GramR = e8GramR * weylMatR w := by
    have hmul : (w⁻¹).valᵀ.map (Int.cast : ℤ → ℝ) * (weylMatR w)ᵀ = 1 := by
      have hz : (w * w⁻¹).val = 1 := congrArg CompactE8.E8Weyl.val (mul_inv_cancel w)
      have ht := congrArg Matrix.transpose hz; rw [Matrix.transpose_one] at ht
      change (w.val * (w⁻¹).val)ᵀ = 1 at ht; rw [Matrix.transpose_mul] at ht
      ext i j; have hij := congrFun (congrFun ht i) j
      simp only [weylMatR, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
        Matrix.one_apply] at hij ⊢
      exact_mod_cast hij
    calc (w⁻¹).valᵀ.map (Int.cast : ℤ → ℝ) * e8GramR
        = (w⁻¹).valᵀ.map (Int.cast : ℤ → ℝ) * ((weylMatR w)ᵀ * e8GramR * weylMatR w) := by rw [weylMatR_orth]
      _ = ((w⁻¹).valᵀ.map (Int.cast : ℤ → ℝ) * (weylMatR w)ᵀ) * (e8GramR * weylMatR w) := by simp only [Matrix.mul_assoc]
      _ = e8GramR * weylMatR w := by rw [hmul, Matrix.one_mul]
  rw [Matrix.mul_assoc, htrans, ← Matrix.mul_assoc, e8CartanR_mul_e8GramR, Matrix.one_mul]

lemma e8WeylCartanAct_one (φ : Fin 8 → ℝ) : e8WeylCartanAct 1 φ = φ := by
  rw [e8WeylCartanAct, e8WeylAngleAct_one, e8AngleFromCartan_right_inv]

lemma e8WeylCartanAct_mul (w₁ w₂ : CompactE8.E8Weyl) (φ : Fin 8 → ℝ) :
    e8WeylCartanAct (w₁ * w₂) φ = e8WeylCartanAct w₁ (e8WeylCartanAct w₂ φ) := by
  rw [e8WeylCartanAct, e8WeylCartanAct, e8WeylCartanAct, e8CartanFromAngle_left_inv, e8WeylAngleAct_mul]

/-- Every element of `W(E₈)` is realized on the Cartan subalgebra `t₈` by an element of `CompactE8`. -/
theorem compactE8_realizes_all_weyl_cartan (w : CompactE8.E8Weyl) :
    ∃ g : CompactE8, ∀ φ : Fin 8 → ℝ, g.1.1 *ᵥ e8OfCartan φ = e8OfCartan (e8WeylCartanAct w φ) := by
  have hrefl (k : Fin 8) (φ : Fin 8 → ℝ) :
      (e8RootRefl (e8SimplePosRoot k)).1.1 *ᵥ e8OfCartan φ =
        e8OfCartan (e8WeylCartanAct (CompactE8.e8Refl k) φ) := by
    rw [e8RootRefl_mulVec_cartan]; congr 1; apply e8SimpleRootPair_injective
    rw [e8SimpleRootPair_weylCartanAct]
    have hdot (i : Fin 8) :
        dotProduct (halfVec ℝ (e8SimpleVec i)) (halfVec ℝ (e8SimpleVec k)) = (CompactE8.e8Cartan k i : ℝ) := by
      have h := dot_halfVec_eq_int ℝ (e8SimpleVec_isE8Vec i) (e8SimpleVec_isE8Vec k)
      have h4 : dotZ (e8SimpleVec i) (e8SimpleVec k) / 4 = CompactE8.e8Cartan k i := by
        fin_cases i <;> fin_cases k <;> decide
      simpa [dotProduct, h4] using h
    funext i
    have hL : e8SimpleRootPair (e8RootReflect (e8SimplePosRoot k) φ) i =
        e8SimpleRootPair φ i - e8SimpleRootPair φ k * (CompactE8.e8Cartan k i : ℝ) := by
      simp only [e8SimpleRootPair, e8RootReflect, e8SimplePosRoot]
      rw [dotProduct_sub, dotProduct_smul, smul_eq_mul, hdot i]
    rw [hL]
    simp only [weylMatR, e8Refl_val, CompactE8.e8ReflMat, Matrix.mulVec, dotProduct,
      Matrix.map_apply, Matrix.of_apply, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero,
      sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]; ring
  let H : Subgroup CompactE8.E8Weyl :=
    { carrier := { u | ∃ g : CompactE8, ∀ φ, g.1.1 *ᵥ e8OfCartan φ = e8OfCartan (e8WeylCartanAct u φ) }
      one_mem' := ⟨1, fun φ => by simp [e8WeylCartanAct_one]⟩
      mul_mem' := by
        rintro u₁ u₂ ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩
        refine ⟨g₁ * g₂, fun φ => ?_⟩
        change (g₁.1.1 * g₂.1.1) *ᵥ e8OfCartan φ = _
        rw [← Matrix.mulVec_mulVec, hg₂, hg₁, e8WeylCartanAct_mul]
      inv_mem' := by
        rintro u ⟨g, hg⟩
        refine ⟨g⁻¹, fun φ => ?_⟩
        have h := hg (e8WeylCartanAct u⁻¹ φ)
        rw [← e8WeylCartanAct_mul, mul_inv_cancel, e8WeylCartanAct_one] at h
        change g.1.1ᵀ *ᵥ e8OfCartan φ = _
        rw [← h, Matrix.mulVec_mulVec, orth_t_mul g.1, Matrix.one_mulVec] }
  have hgen : Set.range CompactE8.e8Refl ⊆ (H : Set CompactE8.E8Weyl) := by
    rintro _ ⟨k, rfl⟩; exact ⟨e8RootRefl (e8SimplePosRoot k), hrefl k⟩
  have htop : H = ⊤ := eq_top_iff.mpr <| by
    rw [← e8Weyl_generated_by_simple_refls]; exact (Subgroup.closure_le H).mpr hgen
  exact (htop ▸ Subgroup.mem_top w : w ∈ H)

/-- **Real Strict Chamber Disjointness for `W(E₈)`:** deduced from integer chamber disjointness
via explicit floor approximation. -/
theorem e8_real_chamber_disjoint (y z : Fin 8 → ℝ)
    (hy : ∀ i : Fin 8, 0 < y i) (hz : ∀ i : Fin 8, 0 < z i)
    (w : CompactE8.E8Weyl) (hw : weylMatR w *ᵥ y = z) : y = z ∧ w = 1 := by
  let m : ℝ := Finset.univ.inf' Finset.univ_nonempty fun i : Fin 8 => min (y i) (z i)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ => lt_min (hy i) (hz i)
  have hm_y (i : Fin 8) : m ≤ y i := le_trans (Finset.inf'_le _ (Finset.mem_univ i)) (min_le_left _ _)
  have hm_z (i : Fin 8) : m ≤ z i := le_trans (Finset.inf'_le _ (Finset.mem_univ i)) (min_le_right _ _)
  let M : ℝ := 1 + ∑ i : Fin 8, ∑ j : Fin 8, |(w.val i j : ℝ)|
  have hM1 : 1 ≤ M := by
    have hnn : 0 ≤ ∑ a : Fin 8, ∑ b : Fin 8, |(w.val a b : ℝ)| :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  let N : ℕ := Nat.ceil (2 * M / m) + 1
  have hNm : 2 * M < (N : ℝ) * m := (div_lt_iff₀ hm_pos).mp <| by
    have hle : 2 * M / m ≤ (Nat.ceil (2 * M / m) : ℝ) := Nat.le_ceil _
    have : (N : ℝ) = (Nat.ceil (2 * M / m) : ℝ) + 1 := by simp [N]
    linarith
  let c₁ : Fin 8 → ℤ := fun i => ⌊(N : ℝ) * y i⌋
  have hc₁_pos (i : Fin 8) : 0 < CompactE8.e8SimpleCoroots i ⬝ᵥ c₁ := by
    simp only [CompactE8.e8SimpleCoroots, single_dotProduct, one_mul]
    have hfl : (N : ℝ) * y i - 1 < (c₁ i : ℝ) := Int.sub_one_lt_floor _
    have hMy : (N : ℝ) * m ≤ (N : ℝ) * y i := mul_le_mul_of_nonneg_left (hm_y i) (Nat.cast_nonneg N)
    exact_mod_cast (show (0 : ℝ) < (c₁ i : ℝ) by linarith)
  have hc₂_pos (i : Fin 8) : 0 < CompactE8.e8SimpleCoroots i ⬝ᵥ (w.val *ᵥ c₁) := by
    simp only [CompactE8.e8SimpleCoroots, single_dotProduct, one_mul]
    have hcast : (((w.val *ᵥ c₁) i : ℤ) : ℝ) =
        (N : ℝ) * z i + ∑ j : Fin 8, (w.val i j : ℝ) * ((c₁ j : ℝ) - (N : ℝ) * y j) := by
      have hzi : z i = ∑ j : Fin 8, (w.val i j : ℝ) * y j := by
        simpa [weylMatR, Matrix.mulVec, dotProduct] using (congrFun hw i).symm
      rw [hzi, Finset.mul_sum]
      simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    have herr : |∑ j : Fin 8, (w.val i j : ℝ) * ((c₁ j : ℝ) - (N : ℝ) * y j)| ≤ M := by
      calc |∑ j : Fin 8, (w.val i j : ℝ) * ((c₁ j : ℝ) - (N : ℝ) * y j)|
          ≤ ∑ j : Fin 8, |(w.val i j : ℝ) * ((c₁ j : ℝ) - (N : ℝ) * y j)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin 8, |(w.val i j : ℝ)| := Finset.sum_le_sum fun j _ => by
            rw [abs_mul]
            have hle1 : |(c₁ j : ℝ) - (N : ℝ) * y j| ≤ 1 := by
              have h1 : (c₁ j : ℝ) ≤ (N : ℝ) * y j := Int.floor_le _
              have h2 : (N : ℝ) * y j - 1 < (c₁ j : ℝ) := Int.sub_one_lt_floor _
              rw [abs_le]; constructor <;> linarith
            calc |(w.val i j : ℝ)| * |(c₁ j : ℝ) - (N : ℝ) * y j|
                ≤ |(w.val i j : ℝ)| * 1 := mul_le_mul_of_nonneg_left hle1 (abs_nonneg _)
              _ = |(w.val i j : ℝ)| := mul_one _
        _ ≤ ∑ a : Fin 8, ∑ j : Fin 8, |(w.val a j : ℝ)| :=
            Finset.single_le_sum (f := fun a => ∑ j : Fin 8, |(w.val a j : ℝ)|)
              (fun a _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)
        _ ≤ M := by linarith
    have hlow := (abs_le.mp herr).1
    have hMz : (N : ℝ) * m ≤ (N : ℝ) * z i := mul_le_mul_of_nonneg_left (hm_z i) (Nat.cast_nonneg N)
    exact_mod_cast (show (0 : ℝ) < (((w.val *ᵥ c₁) i : ℤ) : ℝ) by linarith)
  have hw1 : w = 1 := (CompactE8.e8_chamber_disjoint c₁ (w.val *ᵥ c₁) hc₁_pos hc₂_pos w rfl).2
  subst hw1; rw [weylMatR_one, Matrix.one_mulVec] at hw; exact ⟨hw, rfl⟩

/-! ### 2. Closed-Chamber Dominance Inequality and `W(E₈)`-Orbit Uniqueness -/

private lemma e8_weyl_dominant_dot_le_strict (x y : Fin 8 → ℝ)
    (hx : ∀ i : Fin 8, 0 < x i) (hy : ∀ i : Fin 8, 0 < y i) (w : CompactE8.E8Weyl) :
    x ⬝ᵥ (e8GramR *ᵥ (weylMatR w *ᵥ y)) ≤ x ⬝ᵥ (e8GramR *ᵥ y) := by
  have hfin : (Set.univ : Set CompactE8.E8Weyl).Finite := Set.toFinite _
  obtain ⟨w₀, _, hw₀_max⟩ := hfin.toFinset.exists_max_image
    (fun u : CompactE8.E8Weyl => x ⬝ᵥ (e8GramR *ᵥ (weylMatR u *ᵥ y))) ⟨1, hfin.mem_toFinset.mpr trivial⟩
  let z : Fin 8 → ℝ := weylMatR w₀ *ᵥ y
  have hz_pos (k : Fin 8) : 0 < z k := by
    have hstep : weylMatR (CompactE8.e8Refl k * w₀) *ᵥ y =
        z - z k • (fun i => (CompactE8.e8SimpleRoot k i : ℝ)) := by
      rw [weylMatR_mul, ← Matrix.mulVec_mulVec]; funext i
      simp only [z, weylMatR, e8Refl_val, CompactE8.e8ReflMat, CompactE8.e8SimpleRoot,
        Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.of_apply, Int.cast_sub, Int.cast_ite,
        Int.cast_one, Int.cast_zero, sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
        Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Pi.sub_apply,
        Pi.smul_apply, smul_eq_mul]; ring
    have hsr : x ⬝ᵥ (e8GramR *ᵥ fun i => (CompactE8.e8SimpleRoot k i : ℝ)) = x k := by
      simp [dotProduct, e8GramR_mulVec_simpleRoot]
    have hle := hw₀_max (CompactE8.e8Refl k * w₀) (hfin.mem_toFinset.mpr trivial)
    rw [hstep, Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, dotProduct_smul, smul_eq_mul, hsr] at hle
    have hnn : 0 ≤ z k := by nlinarith [hx k]
    have hne : z k ≠ 0 := fun h0 => by
      have hsk_mem : CompactE8.e8SimpleRoot k ∈ CompactE8.e8Roots := by
        rw [← CompactE8.e8_mem_roots_of_norm2]; fin_cases k <;> decide
      let r : Fin 8 → ℤ := w₀⁻¹ • CompactE8.e8SimpleRoot k
      have hr_mem : r ∈ CompactE8.e8Roots := CompactE8.e8Weyl_mem_roots w₀⁻¹ hsk_mem
      have hr_dot : (fun i => (r i : ℝ)) ⬝ᵥ (e8GramR *ᵥ y) = 0 := by
        have hr_eq : (fun i => (r i : ℝ)) = weylMatR w₀⁻¹ *ᵥ fun i => (CompactE8.e8SimpleRoot k i : ℝ) := by
          funext i; change (((w₀⁻¹.val *ᵥ CompactE8.e8SimpleRoot k) i : ℤ) : ℝ) = _
          simp [weylMatR, Matrix.mulVec, dotProduct]
        have h1 : weylMatR w₀ *ᵥ (weylMatR w₀⁻¹ *ᵥ fun i => (CompactE8.e8SimpleRoot k i : ℝ)) =
            fun i => (CompactE8.e8SimpleRoot k i : ℝ) := by
          rw [Matrix.mulVec_mulVec, ← weylMatR_mul, mul_inv_cancel, weylMatR_one, Matrix.one_mulVec]
        rw [hr_eq, ← weylMatR_gram_dot w₀, h1]
        have hsym2 : (fun i => (CompactE8.e8SimpleRoot k i : ℝ)) ⬝ᵥ (e8GramR *ᵥ z) =
            z ⬝ᵥ (e8GramR *ᵥ fun i => (CompactE8.e8SimpleRoot k i : ℝ)) := by
          simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]; rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [e8GramR_symm i j]; ring
        rw [hsym2]; simp [dotProduct, e8GramR_mulVec_simpleRoot, h0]
      have hgram_ne : CompactE8.e8Gram *ᵥ r ≠ 0 := fun hgr0 => by
        have h2 := (CompactE8.e8_mem_roots_of_norm2 r).mpr hr_mem
        rw [hgr0, dotProduct_zero] at h2; norm_num at h2
      have hdot_sym : (fun i => (r i : ℝ)) ⬝ᵥ (e8GramR *ᵥ y) =
          ∑ i : Fin 8, ((CompactE8.e8Gram *ᵥ r) i : ℝ) * y i := by
        simp only [dotProduct, Matrix.mulVec, e8GramR, Matrix.map_apply, Finset.mul_sum,
          Int.cast_sum, Int.cast_mul, Finset.sum_mul]; rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
          have hs : CompactE8.e8Gram i j = CompactE8.e8Gram j i := by fin_cases i <;> fin_cases j <;> decide
          rw [hs]; ring
      rw [hdot_sym] at hr_dot
      rw [← CompactE8.e8_root_partition_and_positivity.2.2.2.2.1] at hr_mem
      rcases Finset.mem_union.mp hr_mem with hp | hn
      · have hge := CompactE8.e8_root_partition_and_positivity.2.2.2.2.2.2.1 r hp
        obtain ⟨j, hj⟩ : ∃ j : Fin 8, 0 < (CompactE8.e8Gram *ᵥ r) j := by
          by_contra hall; push Not at hall; exact hgram_ne (funext fun i => le_antisymm (hall i) (hge i))
        have hpos : 0 < ∑ i : Fin 8, ((CompactE8.e8Gram *ᵥ r) i : ℝ) * y i :=
          Finset.sum_pos' (fun i _ => mul_nonneg (by exact_mod_cast hge i) (le_of_lt (hy i)))
            ⟨j, Finset.mem_univ j, mul_pos (by exact_mod_cast hj) (hy j)⟩
        linarith
      · have hle' := CompactE8.e8_root_partition_and_positivity.2.2.2.2.2.2.2 r hn
        obtain ⟨j, hj⟩ : ∃ j : Fin 8, (CompactE8.e8Gram *ᵥ r) j < 0 := by
          by_contra hall; push Not at hall; exact hgram_ne (funext fun i => le_antisymm (hle' i) (hall i))
        have hneg : 0 < ∑ i : Fin 8, (-((CompactE8.e8Gram *ᵥ r) i : ℝ)) * y i :=
          Finset.sum_pos' (fun i _ => mul_nonneg (neg_nonneg.mpr (by exact_mod_cast hle' i)) (le_of_lt (hy i)))
            ⟨j, Finset.mem_univ j, mul_pos (neg_pos.mpr (by exact_mod_cast hj)) (hy j)⟩
        have hneg' : ∑ i : Fin 8, (-((CompactE8.e8Gram *ᵥ r) i : ℝ)) * y i =
            -(∑ i : Fin 8, ((CompactE8.e8Gram *ᵥ r) i : ℝ) * y i) := by simp [neg_mul, Finset.sum_neg_distrib]
        linarith
    exact lt_of_le_of_ne hnn (Ne.symm hne)
  have hw₀_one : w₀ = 1 := (e8_real_chamber_disjoint y z hy hz_pos w₀ rfl).2
  have h1 : weylMatR w₀ *ᵥ y = y := by rw [hw₀_one, weylMatR_one, Matrix.one_mulVec]
  have hle := hw₀_max w (hfin.mem_toFinset.mpr trivial)
  rwa [h1] at hle

/-- **Fundamental Closed-Chamber Dominance Inequality for `W(E₈)`:**
for any two vectors in the closed dominant chamber, `⟨w · φ₁, φ₂⟩ ≤ ⟨φ₁, φ₂⟩`. -/
theorem e8_weyl_dominant_dot_le {φ₁ φ₂ : Fin 8 → ℝ}
    (h₁ : IsDominantE8Cartan φ₁) (h₂ : IsDominantE8Cartan φ₂) (w : CompactE8.E8Weyl) :
    dotProduct (e8WeylCartanAct w φ₁) φ₂ ≤ dotProduct φ₁ φ₂ := by
  let x := e8SimpleRootPair φ₂; let y := e8SimpleRootPair φ₁; let u : Fin 8 → ℝ := fun _ => 1
  have hquad (ε : ℝ) (hε : 0 < ε) :
      (x + ε • u) ⬝ᵥ (e8GramR *ᵥ (weylMatR w *ᵥ (y + ε • u))) ≤
      (x + ε • u) ⬝ᵥ (e8GramR *ᵥ (y + ε • u)) :=
    e8_weyl_dominant_dot_le_strict (x + ε • u) (y + ε • u)
      (fun i => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, x, u, e8SimpleRootPair, mul_one]; linarith [h₂ i])
      (fun i => by simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, y, u, e8SimpleRootPair, mul_one]; linarith [h₁ i]) w
  let A : ℝ := x ⬝ᵥ (e8GramR *ᵥ (weylMatR w *ᵥ y)) - x ⬝ᵥ (e8GramR *ᵥ y)
  let B : ℝ := (x ⬝ᵥ (e8GramR *ᵥ (weylMatR w *ᵥ u)) + u ⬝ᵥ (e8GramR *ᵥ (weylMatR w *ᵥ y))) -
    (x ⬝ᵥ (e8GramR *ᵥ u) + u ⬝ᵥ (e8GramR *ᵥ y))
  let C : ℝ := u ⬝ᵥ (e8GramR *ᵥ (weylMatR w *ᵥ u)) - u ⬝ᵥ (e8GramR *ᵥ u)
  have hABC (ε : ℝ) (hε : 0 < ε) : A + B * ε + C * ε ^ 2 ≤ 0 := by
    have hq := hquad ε hε
    simp only [Matrix.mulVec_add, Matrix.mulVec_smul, add_dotProduct, dotProduct_add,
      smul_dotProduct, dotProduct_smul, smul_eq_mul] at hq
    dsimp only [A, B, C]; nlinarith
  have hA : A ≤ 0 := by
    by_contra hgt; push Not at hgt
    let D : ℝ := |B| + |C| + 1
    have hD : 0 < D := by positivity
    let ε : ℝ := min 1 (A / (2 * D))
    have hε_pos : 0 < ε := lt_min zero_lt_one (div_pos hgt (by linarith))
    have hε_le1 : ε ≤ 1 := min_le_left _ _
    have hεD : D * ε ≤ A / 2 := by
      calc D * ε ≤ D * (A / (2 * D)) := mul_le_mul_of_nonneg_left (min_le_right _ _) (le_of_lt hD)
        _ = A / 2 := by field_simp [ne_of_gt hD]
    have hB : -(|B| * ε) ≤ B * ε := by have := neg_abs_le B; nlinarith
    have hC : -(|C| * ε) ≤ C * ε ^ 2 := by
      have h1 : ε ^ 2 ≤ ε := by nlinarith
      have h2 : -(|C| * ε ^ 2) ≤ C * ε ^ 2 := by have := neg_abs_le C; nlinarith
      have h3 : |C| * ε ^ 2 ≤ |C| * ε := mul_le_mul_of_nonneg_left h1 (abs_nonneg C)
      linarith
    have := hABC ε hε_pos; dsimp only [D] at hεD; nlinarith
  rw [dotProduct_comm (e8WeylCartanAct w φ₁) φ₂, dotProduct_comm φ₁ φ₂,
    e8Cartan_dot_eq_gram φ₂ (e8WeylCartanAct w φ₁), e8Cartan_dot_eq_gram φ₂ φ₁,
    e8SimpleRootPair_weylCartanAct]
  dsimp only [A, x, y] at hA; linarith

/-- **Weyl-Orbit Uniqueness in the Closed Dominant Chamber (`W(E₈)`):**
two closed dominant Cartan vectors in the same `W(E₈)`-orbit are equal. -/
theorem e8_weyl_dominant_unique {φ₁ φ₂ : Fin 8 → ℝ}
    (h₁ : IsDominantE8Cartan φ₁) (h₂ : IsDominantE8Cartan φ₂)
    {w : CompactE8.E8Weyl} (hw : e8WeylCartanAct w φ₁ = φ₂) : φ₁ = φ₂ := by
  have hle : dotProduct φ₂ φ₂ ≤ dotProduct φ₁ φ₂ := by
    have h := e8_weyl_dominant_dot_le h₁ h₂ w; rwa [hw] at h
  have hnorm : dotProduct φ₂ φ₂ = dotProduct φ₁ φ₁ := by
    rw [e8Cartan_dot_eq_gram φ₂ φ₂, e8Cartan_dot_eq_gram φ₁ φ₁, ← hw,
      e8SimpleRootPair_weylCartanAct, weylMatR_gram_dot]
  have hdiff : dotProduct (φ₁ - φ₂) (φ₁ - φ₂) ≤ 0 := by
    rw [sub_dotProduct, dotProduct_sub, dotProduct_sub, dotProduct_comm φ₂ φ₁]; linarith
  have h0 : dotProduct (φ₁ - φ₂) (φ₁ - φ₂) = 0 :=
    le_antisymm hdiff (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  funext i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp h0 i (Finset.mem_univ i)
  exact sub_eq_zero.mp (mul_self_eq_zero.mp hi)

/-! ### 3. Normalizer-to-Weyl Theorem, Orbit Classification, and Unconditional Dominant Uniqueness -/

private lemma sq_dotProduct_eq_iff {a b : Fin 8 → ℝ}
    (h : ∀ φ : Fin 8 → ℝ, (dotProduct a φ) ^ 2 = (dotProduct b φ) ^ 2) : a = b ∨ a = -b := by
  have hprod (φ : Fin 8 → ℝ) : dotProduct (a - b) φ = 0 ∨ dotProduct (a + b) φ = 0 :=
    mul_eq_zero.mp (by rw [sub_dotProduct, add_dotProduct]; linarith [h φ])
  by_contra hne; push Not at hne
  have hpos (v : Fin 8 → ℝ) (hv : v ≠ 0) : dotProduct v v ≠ 0 := fun h0 => hv <| funext fun i =>
    mul_self_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp h0 i (Finset.mem_univ i))
  have hd1 := hpos _ (sub_ne_zero.mpr hne.1)
  have hd2 := hpos _ (fun h0 => hne.2 (eq_neg_of_add_eq_zero_left h0))
  have horth1 := (hprod (a - b)).resolve_left hd1
  have horth2 := (hprod (a + b)).resolve_right hd2
  rcases hprod ((a - b) + (a + b)) with ha | hb
  · rw [dotProduct_add, horth2, add_zero] at ha; exact hd1 ha
  · rw [dotProduct_add, horth1, zero_add] at hb; exact hd2 hb

/-- **Normalizer-to-Weyl Theorem (`N_{CompactE8}(t₈) → W(E₈)`):**
every `g ∈ CompactE8` preserving the Cartan subalgebra `t₈` acts on `t₈` via a Weyl element
`w : CompactE8.E8Weyl`. -/
theorem e8_normalizer_induces_weyl (g : CompactE8)
    (hnorm : ∀ φ : Fin 8 → ℝ, ∃ φ' : Fin 8 → ℝ, g.1.1 *ᵥ e8OfCartan φ = e8OfCartan φ') :
    ∃ w : CompactE8.E8Weyl, ∀ φ : Fin 8 → ℝ,
      g.1.1 *ᵥ e8OfCartan φ = e8OfCartan (e8WeylCartanAct w φ) := by
  let L : (Fin 8 → ℝ) →ₗ[ℝ] (Fin 8 → ℝ) :=
    { toFun := fun φ => e8CartanPart (g.1.1 *ᵥ e8OfCartan φ)
      map_add' := fun a b => by rw [e8OfCartan_add, Matrix.mulVec_add]; rfl
      map_smul' := fun c a => by rw [e8OfCartan_smul, Matrix.mulVec_smul]; rfl }
  have hL_eq (φ : Fin 8 → ℝ) : g.1.1 *ᵥ e8OfCartan φ = e8OfCartan (L φ) := by
    obtain ⟨φ', hφ'⟩ := hnorm φ
    have h1 : L φ = φ' := by change e8CartanPart (g.1.1 *ᵥ e8OfCartan φ) = φ'; rw [hφ']; simp [e8OfCartan]
    rwa [h1]
  have hL_dot (a b : Fin 8 → ℝ) : dotProduct (L a) (L b) = dotProduct a b := by
    rw [← dotProduct_ofCartan, ← dotProduct_ofCartan, ← hL_eq, ← hL_eq, orth_dot g.1]
  have hL_surj : Function.Surjective L := LinearMap.injective_iff_surjective.mp fun a b hab => by
    have h0 : dotProduct (a - b) (a - b) = 0 := by rw [← hL_dot, map_sub, hab, sub_self, dotProduct_zero]
    funext i
    exact sub_eq_zero.mp (mul_self_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ => mul_self_nonneg _).mp h0 i (Finset.mem_univ i)))
  let L' : (Fin 8 → ℝ) → Fin 8 → ℝ := fun ψ => e8CartanPart (g.1.1ᵀ *ᵥ e8OfCartan ψ)
  have hL'_eq (ψ : Fin 8 → ℝ) : (g⁻¹).1.1 *ᵥ e8OfCartan ψ = e8OfCartan (L' ψ) := by
    obtain ⟨φ, rfl⟩ := hL_surj ψ
    have hφ : g.1.1ᵀ *ᵥ e8OfCartan (L φ) = e8OfCartan φ := by
      rw [← hL_eq, Matrix.mulVec_mulVec, orth_t_mul g.1, Matrix.one_mulVec]
    have h1 : L' (L φ) = φ := by dsimp only [L']; rw [hφ]; simp [e8OfCartan]
    change g.1.1ᵀ *ᵥ e8OfCartan (L φ) = _; rwa [h1]
  have hL'_dot (a b : Fin 8 → ℝ) : dotProduct (L' a) (L' b) = dotProduct a b := by
    rw [← dotProduct_ofCartan, ← dotProduct_ofCartan, ← hL'_eq, ← hL'_eq, orth_dot g⁻¹.1]
  have hL'_L (φ : Fin 8 → ℝ) : L' (L φ) = φ := by
    have h := congrArg (fun x => e8CartanPart (g.1.1ᵀ *ᵥ x)) (hL_eq φ)
    rw [Matrix.mulVec_mulVec, orth_t_mul g.1, Matrix.one_mulVec] at h
    simpa [L', e8OfCartan] using h.symm
  have hroots : ∀ i : Fin 8, ∃ β : E8Root, L' (halfVec ℝ (e8SimpleVec i)) = halfVec ℝ β.1 := fun i => by
    let r := e8SimplePosRoot i; let v : Vec248R := (g⁻¹).1.1 *ᵥ e8BasisU r
    have hv_cart : e8CartanPart v = 0 := funext fun k => by
      have hdot : dotProduct v (e8OfCartan (Pi.single k 1)) = 0 := by
        rw [← hL'_L (Pi.single k 1), ← hL'_eq, orth_dot g⁻¹.1, dotProduct_eq_e8Parts]; simp [e8BasisU, e8OfCartan]
      simpa [dotProduct_eq_e8Parts, e8OfCartan, dotProduct_single] using hdot
    have hv_ne : v ≠ 0 := fun h0 => by
      have h1 : dotProduct v v = 1 := by rw [orth_dot g⁻¹.1, dotProduct_eq_e8Parts]; simp [e8BasisU, Pi.single_apply]
      rw [h0, dotProduct_zero] at h1; norm_num at h1
    obtain ⟨s, hs⟩ : ∃ s : E8PosRoot, e8UPart v s ≠ 0 ∨ e8VPart v s ≠ 0 := by
      by_contra hall; push Not at hall
      exact hv_ne (e8Vec_ext hv_cart (funext fun s => (hall s).1) (funext fun s => (hall s).2))
    have hsq (φ : Fin 8 → ℝ) :
        (dotProduct (halfVec ℝ s.1.1) (L' φ)) ^ 2 = (dotProduct (halfVec ℝ r.1.1) φ) ^ 2 := by
      have h2L : e8Bracket (e8OfCartan (L' φ)) (e8Bracket (e8OfCartan (L' φ)) v) =
          -((dotProduct (halfVec ℝ r.1.1) φ) ^ 2) • v := by
        rw [← hL'_eq, (g⁻¹).2, (g⁻¹).2, e8Bracket_cartan_U, e8Bracket_smul_right, e8Bracket_cartan_V,
          smul_smul, Matrix.mulVec_smul]; congr 1; ring
      have h2R : e8Bracket (e8OfCartan (L' φ)) (e8Bracket (e8OfCartan (L' φ)) v) =
          e8MkVec 0 (fun t => -((dotProduct (halfVec ℝ t.1.1) (L' φ)) ^ 2) * e8UPart v t)
            (fun t => -((dotProduct (halfVec ℝ t.1.1) (L' φ)) ^ 2) * e8VPart v t) := by
        rw [e8Bracket_ofCartan, e8Bracket_ofCartan]; apply e8Vec_ext <;> funext t <;> simp <;> ring
      rcases hs with hu | hv
      · have h := congrFun (congrArg e8UPart (h2L.symm.trans h2R)) s
        simp only [e8UPart_mk, show ∀ (c : ℝ) (x : Vec248R), e8UPart (c • x) s = c * e8UPart x s from fun _ _ => rfl] at h
        exact neg_injective (mul_right_cancel₀ hu h.symm)
      · have h := congrFun (congrArg e8VPart (h2L.symm.trans h2R)) s
        simp only [e8VPart_mk, show ∀ (c : ℝ) (x : Vec248R), e8VPart (c • x) s = c * e8VPart x s from fun _ _ => rfl] at h
        exact neg_injective (mul_right_cancel₀ hv h.symm)
    let a : Fin 8 → ℝ := L (halfVec ℝ s.1.1)
    have ha : L' a = halfVec ℝ s.1.1 := hL'_L _
    have ha_sq (φ : Fin 8 → ℝ) : (dotProduct a φ) ^ 2 = (dotProduct (halfVec ℝ r.1.1) φ) ^ 2 := by
      rw [show dotProduct a φ = dotProduct (halfVec ℝ s.1.1) (L' φ) by rw [← ha, hL'_dot]]; exact hsq φ
    rcases sq_dotProduct_eq_iff ha_sq with heq | heq
    · exact ⟨s.1, by rw [show halfVec ℝ (e8SimpleVec i) = halfVec ℝ r.1.1 from rfl, ← heq, ha]⟩
    · refine ⟨negE8Root s.1, ?_⟩
      have hneg : L' (halfVec ℝ r.1.1) = -halfVec ℝ s.1.1 := by
        have h2 : L' (-a) = -L' a := by
          have : (g⁻¹).1.1 *ᵥ e8OfCartan (-a) = e8OfCartan (-L' a) := by
            rw [show -a = (-1 : ℝ) • a by simp, e8OfCartan_smul, Matrix.mulVec_smul, hL'_eq, ← e8OfCartan_smul]; simp
          simpa [e8OfCartan] using congrArg e8CartanPart ((hL'_eq (-a)).symm.trans this)
        rw [show halfVec ℝ r.1.1 = -a by rw [heq, neg_neg], h2, ha]
      rw [show halfVec ℝ (e8SimpleVec i) = halfVec ℝ r.1.1 from rfl, hneg]; funext k; simp [halfVec, neg_div]
  choose β hβ using hroots
  let Wval : Matrix (Fin 8) (Fin 8) ℤ := Matrix.of fun i j => e8CoordsZ (β i).1 j
  have hpair (φ : Fin 8 → ℝ) :
      e8SimpleRootPair (L φ) = Wval.map (Int.cast : ℤ → ℝ) *ᵥ e8SimpleRootPair φ := by
    funext i
    have h1 : e8SimpleRootPair (L φ) i = dotProduct (L' (halfVec ℝ (e8SimpleVec i))) φ := by
      change dotProduct (halfVec ℝ (e8SimpleVec i)) (L φ) = _; rw [← hL'_dot, hL'_L]
    rw [h1, hβ i, e8Root_dot_eq_sum_simple]; simp [Wval, Matrix.mulVec, dotProduct]
  have hWorth : Wvalᵀ * CompactE8.e8Gram * Wval = CompactE8.e8Gram := by
    ext i j
    have hdot (x y : Fin 8 → ℝ) :
        (Wval.map (Int.cast : ℤ → ℝ) *ᵥ x) ⬝ᵥ (e8GramR *ᵥ (Wval.map (Int.cast : ℤ → ℝ) *ᵥ y)) =
        x ⬝ᵥ (e8GramR *ᵥ y) := by
      let φ := e8AngleFromCartan (e8GramR *ᵥ x); let ψ := e8AngleFromCartan (e8GramR *ᵥ y)
      have hx : e8SimpleRootPair φ = x := by
        rw [e8SimpleRootPair_angleFromCartan, Matrix.mulVec_mulVec, e8CartanR_mul_e8GramR, Matrix.one_mulVec]
      have hy : e8SimpleRootPair ψ = y := by
        rw [e8SimpleRootPair_angleFromCartan, Matrix.mulVec_mulVec, e8CartanR_mul_e8GramR, Matrix.one_mulVec]
      have hd := hL_dot φ ψ
      rw [e8Cartan_dot_eq_gram (L φ) (L ψ), e8Cartan_dot_eq_gram φ ψ, hpair φ, hpair ψ, hx, hy] at hd
      exact hd
    have hij := hdot (Pi.single i 1) (Pi.single j 1)
    rw [Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose, Matrix.vecMul_vecMul,
      Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, ← Matrix.dotProduct_mulVec] at hij
    have hcast : ((Wval.map (Int.cast : ℤ → ℝ))ᵀ * e8GramR * Wval.map (Int.cast : ℤ → ℝ)) i j = e8GramR i j := by
      simpa [Matrix.mulVec_single, dotProduct_single] using hij
    exact Int.cast_injective (α := ℝ) (by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Int.cast_sum, Int.cast_mul]
      simpa [e8GramR, Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply] using hcast)
  refine ⟨⟨Wval, hWorth⟩, fun φ => ?_⟩
  rw [hL_eq φ]; congr 1; apply e8SimpleRootPair_injective; rw [hpair φ, e8SimpleRootPair_weylCartanAct]

private lemma e8ExpCLM_eq_self_of_bracket_zero {u v : Vec248R} (h0 : e8Bracket u v = 0) (t : ℝ) :
    (e8Exp u t).1.1 *ᵥ v = v := by
  change e8ExpMat u t *ᵥ v = v; rw [e8ExpMat_mulVec]
  let F : ℝ → Vec248R := fun s => e8ExpCLM u (-s) v
  have hF (s : ℝ) : HasDerivAt F 0 s := by
    have h1 := hasDerivAt_exp_smul_const' (adCLM u) (-s)
    have hc : e8ExpCLM u (-s) * adCLM u = adCLM u * e8ExpCLM u (-s) :=
      (((Commute.refl (adCLM u)).smul_left (-s)).exp_left).eq
    have h2 : HasDerivAt (fun r => e8ExpCLM u (-r)) (-(e8ExpCLM u (-s) * adCLM u)) s :=
      (h1.scomp s (hasDerivAt_neg s)).congr_deriv (by rw [neg_one_smul]; exact congrArg Neg.neg hc.symm)
    refine ((ContinuousLinearMap.apply ℝ Vec248R v).hasFDerivAt.comp_hasDerivAt s h2).congr_deriv ?_
    change -(e8ExpCLM u (-s) (e8Bracket u v)) = 0; rw [h0, map_zero, neg_zero]
  have hconst := is_const_of_deriv_eq_zero (fun s => (hF s).differentiableAt) (fun s => (hF s).deriv) t 0
  rw [show F 0 = v by simp [F, e8ExpCLM_zero]] at hconst
  have hmul := congrArg (e8ExpCLM u t) hconst
  have hl : e8ExpCLM u t (F t) = v := by
    change (e8ExpCLM u t * e8ExpCLM u (-t)) v = v; rw [← e8ExpCLM_add, add_neg_cancel, e8ExpCLM_zero]; rfl
  rw [hl] at hmul; exact hmul.symm

/-- **Full Cartan Orbit Classification (`CompactE8` vs `W(E₈)`):**
two Cartan vectors `φ₁, φ₂ ∈ ℝ⁸` (regular or singular) are `CompactE8`-conjugate iff they lie
in the same `W(E₈)`-orbit. -/
theorem e8_conj_cartan_iff_weyl (φ₁ φ₂ : Fin 8 → ℝ) :
    (∃ g : CompactE8, g.1.1 *ᵥ e8OfCartan φ₁ = e8OfCartan φ₂) ↔
      (∃ w : CompactE8.E8Weyl, e8WeylCartanAct w φ₁ = φ₂) := by
  constructor
  · rintro ⟨g, hg⟩
    let K : Subgroup (Matrix.orthogonalGroup (Fin 248) ℝ) :=
      { carrier := { h | h ∈ CompactE8 ∧ h.1 *ᵥ e8OfCartan φ₂ = e8OfCartan φ₂ }
        one_mem' := ⟨CompactE8.one_mem, Matrix.one_mulVec _⟩
        mul_mem' := fun {a b} ha hb => ⟨CompactE8.mul_mem ha.1 hb.1, by
          change (a.1 * b.1) *ᵥ e8OfCartan φ₂ = _; rw [← Matrix.mulVec_mulVec, hb.2, ha.2]⟩
        inv_mem' := fun {a} ha => ⟨CompactE8.inv_mem ha.1, by
          rw [orth_inv_val]; conv_lhs => rw [← ha.2]
          rw [Matrix.mulVec_mulVec, orth_t_mul a, Matrix.one_mulVec]⟩ }
    have hK_closed : IsClosed (K : Set (Matrix.orthogonalGroup (Fin 248) ℝ)) := by
      have hcont : Continuous (fun h : Matrix.orthogonalGroup (Fin 248) ℝ => h.1 *ᵥ e8OfCartan φ₂) := by
        refine continuous_pi fun i => ?_; simp only [Matrix.mulVec, dotProduct]
        exact continuous_finsetSum _ fun j _ =>
          Continuous.mul ((continuous_apply j).comp ((continuous_apply i).comp continuous_subtype_val)) continuous_const
      exact isClosed_compactE8.inter (isClosed_eq hcont continuous_const)
    let P : Vec248R → Prop := fun u => e8Bracket u (e8OfCartan φ₂) = 0
    have hP_br (x y : Vec248R) (hx : P x) (hy : P y) : P (e8Bracket x y) := by
      dsimp only [P] at hx hy ⊢
      have hj := e8Bracket_jacobi x y (e8OfCartan φ₂)
      have h2 : e8Bracket (e8OfCartan φ₂) x = 0 := by rw [e8Bracket_skew, hx, neg_zero]
      rw [hy, h2, e8Bracket_zero_right, e8Bracket_zero_right, zero_add, zero_add] at hj
      rw [e8Bracket_skew, hj, neg_zero]
    have hK_pres (h : Matrix.orthogonalGroup (Fin 248) ℝ) (hh : h ∈ K) (x : Vec248R) (hx : P x) :
        P (h.1 *ᵥ x) := by
      dsimp only [P] at hx ⊢; rw [← hh.2, hh.1, hx, Matrix.mulVec_zero]
    have hK_exp (z : Vec248R) (hz : P z) (t : ℝ) : ∃ h ∈ K,
        ∀ v, h.1 *ᵥ v = NormedSpace.exp (t • adCLMOf e8Bracket e8Bracket_add_right e8Bracket_smul_right z) v :=
      ⟨(e8Exp z t).1, ⟨(e8Exp z t).2, e8ExpCLM_eq_self_of_bracket_zero hz t⟩, e8Exp_act_eq z t⟩
    let Z : Vec248R := g.1.1 *ᵥ e8RegCartan
    have hPZ : P Z := by dsimp only [P, Z, e8RegCartan]; rw [← hg, g.2, e8Bracket_ofCartan_ofCartan, Matrix.mulVec_zero]
    obtain ⟨k, hkK, _, hcomm⟩ := hunt_variational_subalgebra e8Bracket e8Bracket_add_right
      e8Bracket_smul_right e8Bracket_skew dotProduct_e8Bracket_skew K hK_closed.isCompact
      P hP_br hK_pres hK_exp Z e8RegCartan hPZ (e8Bracket_ofCartan_ofCartan e8RhoVec φ₂)
    obtain ⟨ψ, hψ⟩ := (e8Bracket_e8RegCartan_eq_zero_iff (k.1 *ᵥ Z)).mp hcomm
    let g' : CompactE8 := ⟨k, hkK.1⟩ * g
    have hg'_φ : g'.1.1 *ᵥ e8OfCartan φ₁ = e8OfCartan φ₂ := by
      change (k.1 * g.1.1) *ᵥ e8OfCartan φ₁ = _; rw [← Matrix.mulVec_mulVec, hg, hkK.2]
    have hg'_reg : g'.1.1 *ᵥ e8RegCartan = e8OfCartan ψ := by
      change (k.1 * g.1.1) *ᵥ e8RegCartan = _; rw [← Matrix.mulVec_mulVec]; exact hψ
    have hginv_norm (φ : Fin 8 → ℝ) : ∃ φ' : Fin 8 → ℝ, (g'⁻¹).1.1 *ᵥ e8OfCartan φ = e8OfCartan φ' := by
      apply (e8Bracket_e8RegCartan_eq_zero_iff _).mp
      have h1 : (g'⁻¹).1.1 *ᵥ e8OfCartan ψ = e8RegCartan := by
        rw [← hg'_reg]; change g'.1.1ᵀ *ᵥ (g'.1.1 *ᵥ e8RegCartan) = e8RegCartan
        rw [Matrix.mulVec_mulVec, orth_t_mul g'.1, Matrix.one_mulVec]
      rw [← h1, (g'⁻¹).2, e8Bracket_ofCartan_ofCartan, Matrix.mulVec_zero]
    obtain ⟨w', hw'⟩ := e8_normalizer_induces_weyl g'⁻¹ hginv_norm
    refine ⟨w'⁻¹, ?_⟩
    have hact := hw' φ₂; rw [← hg'_φ] at hact
    have hleft : (g'⁻¹).1.1 *ᵥ (g'.1.1 *ᵥ e8OfCartan φ₁) = e8OfCartan φ₁ := by
      change g'.1.1ᵀ *ᵥ (g'.1.1 *ᵥ e8OfCartan φ₁) = e8OfCartan φ₁
      rw [Matrix.mulVec_mulVec, orth_t_mul g'.1, Matrix.one_mulVec]
    rw [hleft] at hact
    have hφ1 : φ₁ = e8WeylCartanAct w' φ₂ := by simpa [e8OfCartan] using congrArg e8CartanPart hact
    rw [hφ1, ← e8WeylCartanAct_mul, inv_mul_cancel, e8WeylCartanAct_one]
  · rintro ⟨w, rfl⟩; obtain ⟨g, hg⟩ := compactE8_realizes_all_weyl_cartan w; exact ⟨g, hg φ₁⟩

/-- **Unconditional Dominant Weyl-Chamber Uniqueness (`E₈`):**
if two closed dominant Cartan vectors are `CompactE8`-conjugate (regular or singular), they are equal. -/
theorem e8_dominant_cartan_unique_of_conj {φ₁ φ₂ : Fin 8 → ℝ}
    (h₁ : IsDominantE8Cartan φ₁) (h₂ : IsDominantE8Cartan φ₂)
    (g : CompactE8) (hg : g.1.1 *ᵥ e8OfCartan φ₁ = e8OfCartan φ₂) : φ₁ = φ₂ := by
  obtain ⟨w, hw⟩ := (e8_conj_cartan_iff_weyl φ₁ φ₂).mp ⟨g, hg⟩
  exact e8_weyl_dominant_unique h₁ h₂ hw

/-- **Exact Closed Dominant Weyl-Chamber Existence and Uniqueness (`E₈`):**
every `X ∈ e₈^{comp}` is `CompactE8`-conjugate to a unique vector in the closed dominant chamber. -/
theorem e8_exists_unique_dominant_cartan (X : Vec248R) :
    ∃! φ : Fin 8 → ℝ, IsDominantE8Cartan φ ∧ ∃ g : CompactE8, g.1.1 *ᵥ X = e8OfCartan φ := by
  obtain ⟨g, φ, hdom, hg⟩ := e8_exists_conj_dominant_cartan X
  refine ⟨φ, ⟨hdom, g, hg⟩, ?_⟩
  rintro φ' ⟨hdom', g', hg'⟩
  have hconj : (g * g'⁻¹).1.1 *ᵥ e8OfCartan φ' = e8OfCartan φ := by
    change (g.1.1 * g'.1.1ᵀ) *ᵥ e8OfCartan φ' = _
    rw [← hg', ← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec X g'.1.1ᵀ g'.1.1,
      orth_t_mul g'.1, Matrix.one_mulVec, hg]
  exact e8_dominant_cartan_unique_of_conj hdom' hdom (g * g'⁻¹) hconj

/-- **Master Theorem for Concrete `E₈` Cartan Conjugacy, Weyl-Chamber Classification, Torus
Conjugacy, Chevalley Restriction Uniqueness, and Exact Dual-Coxeter Killing Form:** -/
theorem compact_e8_cartan_conjugacy_master :
    (∀ Y : Vec248R, e8Bracket Y e8RegCartan = 0 ↔ ∃ φ : Fin 8 → ℝ, Y = e8OfCartan φ) ∧
    (∀ X : Vec248R, ∃! φ : Fin 8 → ℝ, IsDominantE8Cartan φ ∧ ∃ g : CompactE8, g.1.1 *ᵥ X = e8OfCartan φ) ∧
    (∀ (X : Vec248R) (t : ℝ), ∃ (g : CompactE8) (θ : Fin 8 → ℝ), g * e8Exp X t * g⁻¹ = e8Torus θ) ∧
    (∀ φ₁ φ₂ : Fin 8 → ℝ, (∃ g : CompactE8, g.1.1 *ᵥ e8OfCartan φ₁ = e8OfCartan φ₂) ↔
      ∃ w : CompactE8.E8Weyl, e8WeylCartanAct w φ₁ = φ₂) ∧
    (∀ f₁ f₂ : Vec248R → ℂ, (∀ (g : CompactE8) (X : Vec248R), f₁ (g.1.1 *ᵥ X) = f₁ X) →
      (∀ (g : CompactE8) (X : Vec248R), f₂ (g.1.1 *ᵥ X) = f₂ X) →
      (∀ φ : Fin 8 → ℝ, IsDominantE8Cartan φ → f₁ (e8OfCartan φ) = f₂ (e8OfCartan φ)) → f₁ = f₂) ∧
    (∀ X Y : Vec248R, (e8AdMat X * e8AdMat Y).trace = -60 * dotProduct X Y) :=
  ⟨e8Bracket_e8RegCartan_eq_zero_iff, e8_exists_unique_dominant_cartan, e8_exp_exists_conj_torus,
   e8_conj_cartan_iff_weyl, e8_chevalley_restriction_injective, e8_killing_form_eq_neg_sixty_dot⟩

/-- Non-vacuity check: `e8RhoVec` is strictly dominant with Killing trace `-60 · ‖ρ‖² < 0`. -/
example : IsDominantE8Cartan e8RhoVec ∧ (e8AdMat e8RegCartan * e8AdMat e8RegCartan).trace < 0 := by
  refine ⟨fun k => le_of_lt (e8RhoVec_strictDominant k), ?_⟩
  rw [e8RegCartan, e8_ad_sq_trace_cartan]
  have hne : e8RhoVec ≠ 0 := fun h0 => by
    have h := e8RhoVec_dot_simple 0; rw [h0, dotProduct_zero] at h; norm_num at h
  have hpos : 0 < dotProduct e8RhoVec e8RhoVec := by
    obtain ⟨i, hi⟩ : ∃ i : Fin 8, e8RhoVec i ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    exact Finset.sum_pos' (fun j _ => mul_self_nonneg _) ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩
  linarith

end
end EverythingIsALie.CompactLie.E8Group
