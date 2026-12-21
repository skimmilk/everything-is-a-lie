/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.SOEvenJacobiTrudi

/-!
# All-Rank Compact `SO(2k)` Class-Function Uniform Density and Sanity Checks

Completes the all-rank (`k ≥ 2`) `CompactSO (2 * k)` conjugacy and character-density pipeline:
1. `chebyEven` Vandermonde factorization and density of the regular locus where `soEvenWeylDenom k θ ≠ 0`.
2. All-rank `W(D_k)` straightening `soEvenAlt_straighten` and full-group Pieri closure of the
   dominant `SO(2k)` character span `soEvenCharSpan k` under both `soEvenElemSymm k r` and
   `soEvenPfaffian k`.
3. Stone–Weierstrass uniform approximation `soEven_class_function_uniform_approx_by_chars`.
4. Concrete all-rank chiral separation, `SO(4)` (`k = 2`: `1, 4, 3_+, 3_-` with
   `χ_{3_+} - χ_{3_-} = -4 sin θ₁ sin θ₂`), `SO(6)` (`k = 3`: `1, 6, 15, 10, 10̄`), and the master
   summary theorem `compact_soEven_conjugacy_and_density_master`.
-/

namespace EverythingIsALie.CompactLie
open scoped Matrix BigOperators Topology
open MeasureTheory TopologicalSpace
noncomputable section

/-! ### 1. Vandermonde Non-Vanishing of `soEvenWeylDenom` -/

private def chebyEven : ℕ → Polynomial ℂ
  | 0 => 1
  | 1 => Polynomial.X
  | 2 => Polynomial.X ^ 2 - Polynomial.C 2
  | n + 3 => Polynomial.X * chebyEven (n + 2) - chebyEven (n + 1)

private lemma chebyEven_spec (n : ℕ) : (chebyEven n).Monic ∧ (chebyEven n).natDegree = n := by
  induction n using Nat.strong_induction_on with | h n ih =>
  cases n with
  | zero => simp [chebyEven]
  | succ n =>
    cases n with
    | zero => exact ⟨by unfold chebyEven; exact Polynomial.monic_X, by unfold chebyEven; exact Polynomial.natDegree_X⟩
    | succ n =>
      cases n with
      | zero =>
        have hlt : (Polynomial.C (2 : ℂ)).natDegree < (Polynomial.X ^ 2 : Polynomial ℂ).natDegree := by simp
        exact ⟨by unfold chebyEven; exact (Polynomial.monic_X_pow 2).sub_of_left (Polynomial.degree_lt_degree hlt),
          by unfold chebyEven; rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]⟩
      | succ m =>
        obtain ⟨hm1, hd1⟩ := ih (m + 2) (by omega); obtain ⟨hm0, hd0⟩ := ih (m + 1) (by omega)
        have hdeg1 : (Polynomial.X * chebyEven (m + 2)).natDegree = m + 3 := by rw [Polynomial.natDegree_X_mul hm1.ne_zero, hd1]
        have hlt : (chebyEven (m + 1)).natDegree < (Polynomial.X * chebyEven (m + 2)).natDegree := by omega
        exact ⟨by unfold chebyEven; exact (Polynomial.monic_X.mul hm1).sub_of_left (Polynomial.degree_lt_degree hlt),
          by unfold chebyEven; rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hdeg1]⟩

private lemma chebyEven_eval_eSO (n : ℕ) (t : ℝ) :
    (chebyEven n).eval (eSO 1 t + eSO (-1) t) = if n = 0 then (1 : ℂ) else eSO (n : ℤ) t + eSO (-(n : ℤ)) t := by
  induction n using Nat.strong_induction_on with | h n ih =>
  cases n with
  | zero => simp [chebyEven]
  | succ n =>
    cases n with
    | zero => simp [chebyEven]
    | succ n =>
      cases n with
      | zero =>
        simp only [chebyEven, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
          Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte]
        have ha := eSO_mul 1 1 t; have hb := eSO_mul 1 (-1) t; have hc := eSO_mul (-1) (-1) t
        rw [show (1 : ℤ) + -1 = 0 by norm_num, show eSO 0 t = 1 by simp [eSO]] at hb
        norm_num at ha hc ⊢; linear_combination ha + 2 * hb + hc
      | succ m =>
        have h1 := ih (m + 2) (by omega); have h0 := ih (m + 1) (by omega)
        rw [if_neg (by omega : m + 2 ≠ 0)] at h1; rw [if_neg (by omega : m + 1 ≠ 0)] at h0
        change (Polynomial.X * chebyEven (m + 2) - chebyEven (m + 1)).eval (eSO 1 t + eSO (-1) t) =
          if m + 3 = 0 then 1 else eSO ((m + 3 : ℕ) : ℤ) t + eSO (-((m + 3 : ℕ) : ℤ)) t
        rw [if_neg (by omega : m + 3 ≠ 0)]; simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X, h1, h0]
        have ha := eSO_mul 1 ((m + 2 : ℕ) : ℤ) t; have hb := eSO_mul 1 (-((m + 2 : ℕ) : ℤ)) t
        have hc := eSO_mul (-1) ((m + 2 : ℕ) : ℤ) t; have hd := eSO_mul (-1) (-((m + 2 : ℕ) : ℤ)) t
        rw [show (1 : ℤ) + ((m + 2 : ℕ) : ℤ) = ((m + 3 : ℕ) : ℤ) by push_cast; ring] at ha
        rw [show (1 : ℤ) + -((m + 2 : ℕ) : ℤ) = -((m + 1 : ℕ) : ℤ) by push_cast; ring] at hb
        rw [show (-1 : ℤ) + ((m + 2 : ℕ) : ℤ) = ((m + 1 : ℕ) : ℤ) by push_cast; ring] at hc
        rw [show (-1 : ℤ) + -((m + 2 : ℕ) : ℤ) = -((m + 3 : ℕ) : ℤ) by push_cast; ring] at hd
        linear_combination ha + hb + hc + hd

private lemma soEvenWeylDenom_eq_vandermonde (k : ℕ) (θ : Fin k → ℝ) :
    soEvenWeylDenom k θ = ((Equiv.Perm.sign (Fin.revPerm (n := k)) : ℤ) : ℂ) *
      (Matrix.of fun i j : Fin k => (eSO 1 (θ i) + eSO (-1) (θ i)) ^ j.1).det := by
  let c : Fin k → ℂ := fun i => eSO 1 (θ i) + eSO (-1) (θ i)
  let T : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => (chebyEven j.1).coeff i.1
  have hTut : T.BlockTriangular id := fun i j hij => Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(chebyEven_spec j.1).2]; exact hij)
  have hTdet : T.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hTut]; exact Finset.prod_eq_one fun i _ => by
      have hd := (chebyEven_spec i.1).2; change (chebyEven i.1).coeff i.1 = 1; conv_lhs => arg 2; rw [← hd]
      exact (chebyEven_spec i.1).1.leadingCoeff
  let V : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => c i ^ j.1; let M : Matrix (Fin k) (Fin k) ℂ := V * T
  have hdet0 := (soEven_coupled_jacobiTrudi k 0 0 θ).1; rw [soEvenSymChar_zero, mul_one] at hdet0
  have hMeq : (Matrix.of fun r i : Fin k => let n : ℕ := (0 : Fin k → ℕ) i + (k - 1 - i.1);
      if n = 0 then (1 : ℂ) else eSO (n : ℤ) (θ r) + eSO (-(n : ℤ)) (θ r)) = M.submatrix id Fin.revPerm := by
    ext r i; simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Pi.zero_apply, zero_add]
    dsimp only [M]; rw [Matrix.mul_apply]; simp only [V, T, Matrix.of_apply]
    have hpoly : ∑ l : Fin k, c r ^ l.1 * (chebyEven (Fin.revPerm i).1).coeff l.1 = (chebyEven (Fin.revPerm i).1).eval (c r) := by
      rw [Polynomial.eval_eq_sum_range' (lt_of_eq_of_lt (chebyEven_spec _).2 (Fin.revPerm i).2), ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hpoly, chebyEven_eval_eSO, show (Fin.revPerm i).1 = k - 1 - i.1 by rw [Fin.revPerm_apply, Fin.val_rev]; omega]
  rw [hdet0, hMeq, Matrix.det_permute', Matrix.det_mul, hTdet, mul_one]

private lemma soEven_vandermonde_det_ne_zero {k : ℕ} (c : Fin k → ℂ) (hinj : Function.Injective c) :
    (Matrix.of fun i j : Fin k => c i ^ j.1).det ≠ 0 := by
  intro hdet; obtain ⟨w, hw_ne, hw0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let P : Polynomial ℂ := ∑ j : Fin k, Polynomial.C (w j) * Polynomial.X ^ j.1
  have hPcoeff (j : Fin k) : P.coeff j.1 = w j := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    rw [Finset.sum_eq_single j (fun l _ hlj => if_neg (fun h => hlj (Fin.ext h.symm))) (fun h => (h (Finset.mem_univ j)).elim), if_pos rfl]
  have hPne : P ≠ 0 := fun h0 => hw_ne (funext fun j => by rw [← hPcoeff j, h0, Polynomial.coeff_zero]; rfl)
  have hPdeg : P.natDegree < k := by
    have hk : 0 < k := by by_contra h0; exact hw_ne (funext fun j => (Nat.not_lt_zero j.1 (by omega)).elim)
    refine lt_of_le_of_lt (Polynomial.natDegree_sum_le Finset.univ _) ?_
    change Finset.univ.sup (fun j : Fin k => (Polynomial.C (w j) * Polynomial.X ^ j.1).natDegree) < k
    rw [Finset.sup_lt_iff hk]; intro j _; exact lt_of_le_of_lt (Polynomial.natDegree_C_mul_X_pow_le (w j) j.1) j.2
  have hsub : (Finset.univ.image c).val ≤ P.roots := by
    rw [Multiset.le_iff_subset (Finset.nodup _)]; intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
    rw [Polynomial.mem_roots hPne, Polynomial.IsRoot.def, Polynomial.eval_finsetSum]
    have hi := congrFun hw0 i; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
    rw [← hi]; exact Finset.sum_congr rfl fun j _ => by simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring
  have hcard : k ≤ P.roots.card := by
    calc k = (Finset.univ.image c).card := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      _ = (Finset.univ.image c).val.card := rfl
      _ ≤ P.roots.card := Multiset.card_le_card hsub
  have := Polynomial.card_roots' P; omega

private lemma eq_zero_of_soEvenWeylDenom_mul_eq_zero (k : ℕ) {G : (Fin k → ℝ) → ℂ} (hG : Continuous G)
    (h0 : ∀ θ, soEvenWeylDenom k θ * G θ = 0) (θ : Fin k → ℝ) : G θ = 0 := by
  have hexp (a b : ℝ) (hb : b ≠ 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), Complex.exp (((a + t * b : ℝ) : ℂ) * Complex.I) ≠ 1 := by
    by_cases h1 : Complex.exp ((a : ℂ) * Complex.I) = 1
    · filter_upwards [Ioo_mem_nhdsGT (div_pos (by positivity : (0 : ℝ) < 2 * Real.pi) (abs_pos.mpr hb))] with t ht heq
      have htb : Complex.exp (((t * b : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [show ((a + t * b : ℝ) : ℂ) * Complex.I = (a : ℂ) * Complex.I + ((t * b : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_add, h1, one_mul] at heq; exact heq
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp htb
      have hreal : t * b = (m : ℝ) * (2 * Real.pi) := by exact_mod_cast mul_right_cancel₀ Complex.I_ne_zero (by push_cast at hm ⊢; linear_combination hm : ((t * b : ℝ) : ℂ) * Complex.I = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I)
      have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs (fun hm0 => by rw [hm0, Int.cast_zero, zero_mul] at hreal; exact mul_ne_zero ht.1.ne' hb hreal)
      have hlt : |t * b| < 2 * Real.pi := by rw [abs_mul, abs_of_pos ht.1]; exact (lt_div_iff₀ (abs_pos.mpr hb)).mp ht.2
      have hge : 2 * Real.pi ≤ |t * b| := by rw [hreal, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]; nlinarith [Real.pi_pos]
      linarith
    · exact nhdsWithin_le_nhds ((Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.add (continuous_id.mul continuous_const))).mul continuous_const)).continuousAt.eventually_ne (by simpa using h1))
  let v : Fin k → ℝ := fun i => (i.1 : ℝ) + 1
  have hpair : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p : Fin k × Fin k, p.1 < p.2 → (eSO 1 ((θ + t • v) p.2) + eSO (-1) ((θ + t • v) p.2)) - (eSO 1 ((θ + t • v) p.1) + eSO (-1) ((θ + t • v) p.1)) ≠ 0 := by
    refine Filter.eventually_all.mpr fun ⟨i, j⟩ => if hij : i < j then ?_ else Filter.Eventually.of_forall fun _ h => absurd h hij
    have hsub : v j - v i ≠ 0 := sub_ne_zero.mpr (by dsimp [v]; have : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij; linarith)
    filter_upwards [hexp (θ j - θ i) (v j - v i) hsub, hexp (θ j + θ i) (v j + v i) (by dsimp [v]; positivity)] with t h1 h2 _ heq
    set x := (θ + t • v) j; set y := (θ + t • v) i
    have hfac : (eSO 1 x + eSO (-1) x) - (eSO 1 y + eSO (-1) y) = eSO 1 y * (eSO 1 (x - y) - 1) * (1 - eSO (-1) (x + y)) := by
      have ha : eSO 1 y * eSO 1 (x - y) = eSO 1 x := by unfold eSO; rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hb : eSO 1 y * eSO (-1) (x + y) = eSO (-1) x := by unfold eSO; rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hc : eSO 1 (x - y) * eSO (-1) (x + y) = eSO (-2) y := by unfold eSO; rw [← Complex.exp_add]; congr 1; push_cast; ring
      have hd : eSO 1 y * eSO (-2) y = eSO (-1) y := by rw [eSO_mul]; congr 1
      calc eSO 1 x + eSO (-1) x - (eSO 1 y + eSO (-1) y) = eSO 1 y * eSO 1 (x - y) + eSO 1 y * eSO (-1) (x + y) - eSO 1 y - eSO 1 y * (eSO 1 (x - y) * eSO (-1) (x + y)) := by rw [ha, hb, hc, hd]; ring
        _ = eSO 1 y * (eSO 1 (x - y) - 1) * (1 - eSO (-1) (x + y)) := by ring
    rw [hfac] at heq
    rcases mul_eq_zero.mp heq with hL | hR
    · rcases mul_eq_zero.mp hL with h0' | h0'; · exact Complex.exp_ne_zero _ h0'
      · exact h1 (by convert sub_eq_zero.mp h0' using 2; simp only [x, y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring)
    · have hs := congrArg star (sub_eq_zero.mp hR).symm; rw [star_eSO, star_one] at hs
      exact h2 (by convert hs using 2; simp only [x, y, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring)
  have hG0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), G (θ + t • v) = 0 := by
    filter_upwards [hpair] with t hp
    have hden : soEvenWeylDenom k (θ + t • v) ≠ 0 := by
      rw [soEvenWeylDenom_eq_vandermonde]
      refine mul_ne_zero (by rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := k))) with h | h <;> simp [h])
        (soEven_vandermonde_det_ne_zero _ fun i j hij => ?_)
      rcases lt_trichotomy i j with h | h | h
      · exact (hp (i, j) h (sub_eq_zero.mpr hij.symm)).elim
      · exact h
      · exact (hp (j, i) h (sub_eq_zero.mpr hij)).elim
    exact (mul_eq_zero.mp (h0 (θ + t • v))).resolve_left hden
  have hc : Continuous (fun t : ℝ => G (θ + t • v)) := hG.comp (continuous_const.add (continuous_id.smul continuous_const))
  exact tendsto_nhds_unique (by simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hG0.mono fun _ h => h.symm))

/-! ### 2. All-Rank `W(D_k)` Straightening, Pieri Rules, and Uniform Character Density -/

private lemma soEvenAlt_straighten {k : ℕ} (hk : 2 ≤ k) (v : Fin k → ℤ) :
    ∃ (c : ℂ) (lam : Fin k → ℤ), SOEvenDomWeight k lam ∧ ∀ θ : Fin k → ℝ,
      soEvenAlt k v θ = c * soEvenAlt k (fun i => lam i + soEvenRhoWeight k i) θ := by
  by_cases hdup : ∃ i j : Fin k, i ≠ j ∧ |v i| = |v j|
  · obtain ⟨i, j, hij, habs⟩ := hdup; refine ⟨0, 0, soEvenDomWeight_zero k, fun θ => ?_⟩; rw [zero_mul]
    have h2 := two_mul_soEvenAlt_eq_det_add_det k v θ
    change 2 * soEvenAlt k v θ = (Matrix.of fun r l : Fin k => eSO (v l) (θ r) + eSO (-v l) (θ r)).det + (Matrix.of fun r l : Fin k => eSO (v l) (θ r) - eSO (-v l) (θ r)).det at h2
    rcases abs_eq_abs.mp habs with h | h
    · rw [Matrix.det_zero_of_column_eq hij (fun r => by simp [h]), Matrix.det_zero_of_column_eq hij (fun r => by simp [h]), add_zero] at h2
      exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
    · have hd1 : (Matrix.of fun r l : Fin k => eSO (v l) (θ r) + eSO (-v l) (θ r)).det = 0 := Matrix.det_zero_of_column_eq hij fun r => by simp [h, add_comm]
      let Mm : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun r l => eSO (v l) (θ r) - eSO (-v l) (θ r)
      have hd2 : Mm.det = 0 := by
        have hcol : Mm.submatrix id id = Mm.updateCol i ((-1 : ℂ) • fun r => Mm r j) := by
          ext r l; by_cases hl : l = i
          · subst hl; simp [Mm, h]
          · simp [Mm, hl]
        rw [← Matrix.submatrix_id_id Mm, hcol, Matrix.det_updateCol_smul, Matrix.det_zero_of_column_eq hij (by simp [Matrix.updateCol_self, Matrix.updateCol_ne hij.symm]), mul_zero]
      rw [hd1, hd2, add_zero] at h2; exact (mul_eq_zero.mp h2).resolve_left two_ne_zero
  push Not at hdup
  have hinj : Function.Injective (fun i : Fin k => (|v i|).toNat) := fun i j hij => by
    by_contra hne; dsimp only at hij; exact hdup i j hne (by have h1 := abs_nonneg (v i); have h2 := abs_nonneg (v j); omega)
  let S : Finset ℕ := Finset.univ.image fun i : Fin k => (|v i|).toNat
  have hScard : S.card = k := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let e : Fin k ≃o S := S.orderIsoOfFin hScard; let s : Fin k → ℕ := fun i => (e (Fin.rev i)).1
  have hs_sa : StrictAnti s := fun i j hij => e.strictMono (Fin.lt_def.mpr (by rw [Fin.val_rev, Fin.val_rev]; have := Fin.lt_def.mp hij; omega))
  have hs_ge (i : Fin k) : k - 1 - i.1 ≤ s i := by
    have hstep : ∀ d : ℕ, ∀ i : Fin k, i.1 + d = k - 1 → d ≤ s i := fun d => by
      induction d with
      | zero => intro _ _; exact Nat.zero_le _
      | succ d ih => intro i hi; have h1 := hs_sa (show i < ⟨i.1 + 1, by omega⟩ from Nat.lt_succ_self i.1); have h2 := ih ⟨i.1 + 1, by omega⟩ (by dsimp; omega); omega
    exact hstep (k - 1 - i.1) i (by omega)
  let f : Fin k → Fin k := fun j => Fin.rev (e.symm ⟨(|v j|).toNat, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
  have hf_inj : Function.Injective f := fun i j h => hinj (by simpa [f, Subtype.ext_iff] using congrArg (fun x => (e (Fin.rev x)).1) h)
  let π : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have habs_v (j : Fin k) : |v j| = (s (π j) : ℤ) := by
    have hπ : (|v j|).toNat = s (π j) := by simp [s, π, f]
    have := abs_nonneg (v j); omega
  classical
  let negCnt : ℕ := (Finset.univ.filter (fun j : Fin k => v j < 0)).card
  let ε : Fin k → ℂ := fun j => if v j < 0 then -1 else 1
  have hprod_ε : (∏ j : Fin k, ε j) = (-1 : ℂ) ^ negCnt := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin k => v j < 0),
      Finset.prod_congr rfl (fun j hj => by simp [ε, (Finset.mem_filter.mp hj).2] : ∀ j ∈ _, ε j = (-1 : ℂ)),
      Finset.prod_const, Finset.prod_eq_one (fun j hj => by simp [ε, (Finset.mem_filter.mp hj).2]), mul_one]
  let lam : Fin k → ℤ := fun i => if Even negCnt then (s i : ℤ) - soEvenRhoWeight k i else if i.1 = k - 1 then -((s i : ℤ) - soEvenRhoWeight k i) else (s i : ℤ) - soEvenRhoWeight k i
  have hdom : SOEvenDomWeight k lam := by
    refine ⟨fun i hi => ?_, fun _ => ?_⟩
    · have hgt := hs_sa (show i < ⟨i.1 + 1, hi⟩ from Nat.lt_succ_self i.1); have hgi := hs_ge i; have hgi1 := hs_ge ⟨i.1 + 1, hi⟩
      dsimp only [lam, soEvenRhoWeight]; split_ifs <;> omega
    · have hgt := hs_sa (show (⟨k - 2, by omega⟩ : Fin k) < ⟨k - 1, by omega⟩ from Fin.lt_def.mpr (by dsimp; omega))
      dsimp only [lam, soEvenRhoWeight]; by_cases hev : Even negCnt
      · simp only [hev, ↓reduceIte, Nat.sub_self, Int.ofNat_zero, sub_zero, abs_of_nonneg (Int.natCast_nonneg _)]; omega
      · simp only [hev, ↓reduceIte, show ¬(k - 2 = k - 1) by omega, Nat.sub_self, Int.ofNat_zero, sub_zero, abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]; omega
  refine ⟨((Equiv.Perm.sign π : ℤ) : ℂ), lam, hdom, fun θ => ?_⟩
  let w : Fin k → ℤ := fun i => lam i + soEvenRhoWeight k i
  have hw_eq (i : Fin k) : w i = if ¬ Even negCnt ∧ i.1 = k - 1 then -(s i : ℤ) else (s i : ℤ) := by
    by_cases hev : Even negCnt <;> by_cases hi : i.1 = k - 1 <;> simp [w, lam, soEvenRhoWeight, hev, hi]
  have h2v := two_mul_soEvenAlt_eq_det_add_det k v θ; have h2w := two_mul_soEvenAlt_eq_det_add_det k w θ
  change 2 * soEvenAlt k v θ = (Matrix.of fun r j : Fin k => eSO (v j) (θ r) + eSO (-v j) (θ r)).det + (Matrix.of fun r j : Fin k => eSO (v j) (θ r) - eSO (-v j) (θ r)).det at h2v
  change 2 * soEvenAlt k w θ = (Matrix.of fun r j : Fin k => eSO (w j) (θ r) + eSO (-w j) (θ r)).det + (Matrix.of fun r j : Fin k => eSO (w j) (θ r) - eSO (-w j) (θ r)).det at h2w
  have hDplus : (Matrix.of fun r j : Fin k => eSO (v j) (θ r) + eSO (-v j) (θ r)).det = ((Equiv.Perm.sign π : ℤ) : ℂ) * (Matrix.of fun r j : Fin k => eSO (w j) (θ r) + eSO (-w j) (θ r)).det := by
    let Mw : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun r j => eSO (w j) (θ r) + eSO (-w j) (θ r)
    have hMeq : (Matrix.of fun r j : Fin k => eSO (v j) (θ r) + eSO (-v j) (θ r)) = Mw.submatrix id π := by
      ext r j; simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Mw, hw_eq]; have ha := habs_v j
      by_cases hlt : v j < 0
      · rw [abs_of_neg hlt] at ha; have hv : v j = -(s (π j) : ℤ) := by omega
        split_ifs <;> simp only [hv, neg_neg]; ring
      · rw [abs_of_nonneg (not_lt.mp hlt)] at ha; split_ifs <;> simp only [ha, neg_neg]; ring
    rw [hMeq, Matrix.det_permute']
  have hDminus : (Matrix.of fun r j : Fin k => eSO (v j) (θ r) - eSO (-v j) (θ r)).det = ((Equiv.Perm.sign π : ℤ) : ℂ) * (Matrix.of fun r j : Fin k => eSO (w j) (θ r) - eSO (-w j) (θ r)).det := by
    let Ms : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun r j => eSO (s j : ℤ) (θ r) - eSO (-(s j : ℤ)) (θ r)
    have hv_eq : (Matrix.of fun r j : Fin k => eSO (v j) (θ r) - eSO (-v j) (θ r)) = Ms.submatrix id π * Matrix.diagonal ε := by
      ext r j; rw [Matrix.mul_diagonal]; simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Ms]; have ha := habs_v j
      by_cases hlt : v j < 0
      · rw [abs_of_neg hlt] at ha; dsimp only [ε]; rw [if_pos hlt, show v j = -(s (π j) : ℤ) by omega, neg_neg]; ring
      · rw [abs_of_nonneg (not_lt.mp hlt)] at ha; dsimp only [ε]; rw [if_neg hlt, ha, mul_one]
    rw [hv_eq, Matrix.det_mul, Matrix.det_permute', Matrix.det_diagonal, hprod_ε]
    by_cases hev : Even negCnt
    · rw [Even.neg_one_pow hev, mul_one]; congr 1; congr 1; ext r j; simp [Ms, hw_eq, hev]
    · rw [Odd.neg_one_pow (Nat.not_even_iff_odd.mp hev)]
      have hweq : (Matrix.of fun r j : Fin k => eSO (w j) (θ r) - eSO (-w j) (θ r)) = Ms.updateCol ⟨k - 1, by omega⟩ ((-1 : ℂ) • fun r => Ms r ⟨k - 1, by omega⟩) := by
        ext r j; by_cases hj : j = ⟨k - 1, by omega⟩
        · subst hj; simp only [Matrix.of_apply, Matrix.updateCol_self, Pi.smul_apply, smul_eq_mul, Ms, hw_eq, hev, not_false_eq_true, true_and, ↓reduceIte, neg_neg]; ring
        · simp [Matrix.updateCol_ne hj, Ms, hw_eq, show j.1 ≠ k - 1 from fun h => hj (Fin.ext h)]
      rw [hweq, Matrix.det_updateCol_smul, Matrix.updateCol_eq_self]; ring
  exact mul_left_cancel₀ two_ne_zero (by rw [h2v, hDplus, hDminus]; linear_combination -((Equiv.Perm.sign π : ℤ) : ℂ) * h2w)

private lemma soEven_elemSymm_pieri_alt (k m : ℕ) (v : Fin k → ℤ) (θ : Fin k → ℝ) :
    soEvenAlt k v θ * soEvenElemSymmNat k (soEvenTorus k θ) m =
      ∑ J ∈ (Finset.univ : Finset (SOEvenEigIdx k)).powersetCard m,
        soEvenAlt k (fun i => v i + (if Sum.inl i ∈ J then (1 : ℤ) else 0) - (if Sum.inr i ∈ J then 1 else 0)) θ := by
  rw [soEvenElemSymmNat_torus]; unfold soEvenAlt soFinsetElemSymm; rw [Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_; rw [mul_assoc, Finset.mul_sum, Finset.mul_sum]
  let wAct : SOEvenEigIdx k ≃ SOEvenEigIdx k :=
    { toFun := fun a => match a with | Sum.inl i => if w.1.2 i then Sum.inr (w.1.1 i) else Sum.inl (w.1.1 i) | Sum.inr i => if w.1.2 i then Sum.inl (w.1.1 i) else Sum.inr (w.1.1 i),
      invFun := fun a => match a with | Sum.inl r => if w.1.2 (w.1.1.symm r) then Sum.inr (w.1.1.symm r) else Sum.inl (w.1.1.symm r) | Sum.inr r => if w.1.2 (w.1.1.symm r) then Sum.inl (w.1.1.symm r) else Sum.inr (w.1.1.symm r),
      left_inv := fun a => by rcases a with i | i <;> (cases h : w.1.2 i <;> simp [h]),
      right_inv := fun a => by rcases a with r | r <;> (cases h : w.1.2 (w.1.1.symm r) <;> simp [h]) }
  refine Finset.sum_bij (fun I _ => I.image wAct) ?_ (fun _ _ _ _ h => Finset.image_injective wAct.injective h) ?_ ?_
  · intro I hI; rw [Finset.mem_powersetCard] at hI ⊢; exact ⟨Finset.subset_univ _, (Finset.card_image_of_injective _ wAct.injective).trans hI.2⟩
  · intro J hJ; refine ⟨J.image wAct.symm, ?_, by rw [Finset.image_image, show (⇑wAct ∘ ⇑wAct.symm) = id from funext wAct.apply_symm_apply, Finset.image_id]⟩
    rw [Finset.mem_powersetCard] at hJ ⊢; exact ⟨Finset.subset_univ _, (Finset.card_image_of_injective _ wAct.symm.injective).trans hJ.2⟩
  · intro I _; congr 1
    rw [show (∏ a ∈ I, soEvenEigVal k θ a) = ∏ a : SOEvenEigIdx k, if a ∈ I then soEvenEigVal k θ a else 1 by rw [Finset.prod_ite_mem, Finset.univ_inter],
      Fintype.prod_sum_type, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    have hmem (x : SOEvenEigIdx k) : x ∈ I.image wAct ↔ wAct.symm x ∈ I :=
      ⟨fun hx => by obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; simpa using ha, fun hx => Finset.mem_image.mpr ⟨wAct.symm x, hx, wAct.apply_symm_apply x⟩⟩
    refine Finset.prod_congr rfl fun i _ => ?_
    have hL : Sum.inl (w.1.1 i) ∈ I.image wAct ↔ (if w.1.2 i then Sum.inr i ∈ I else Sum.inl i ∈ I) := by rw [hmem]; cases hb : w.1.2 i <;> simp [wAct, hb]
    have hR : Sum.inr (w.1.1 i) ∈ I.image wAct ↔ (if w.1.2 i then Sum.inl i ∈ I else Sum.inr i ∈ I) := by rw [hmem]; cases hb : w.1.2 i <;> simp [wAct, hb]
    cases hb : w.1.2 i <;> by_cases hi1 : Sum.inl i ∈ I <;> by_cases hi2 : Sum.inr i ∈ I <;>
      simp only [signedFreq, hb, hi1, hi2, hL, hR, ↓reduceIte, Bool.false_eq_true, soEvenEigVal, mul_one, one_mul, mul_assoc, eSO, ← Complex.exp_add] <;>
      congr 1 <;> push_cast <;> ring

private lemma soEven_pfaffian_pieri_alt (k : ℕ) (v : Fin k → ℤ) (θ : Fin k → ℝ) :
    soEvenAlt k v θ * (soEvenPfaffian k (soEvenTorus k θ) : ℂ) =
      Complex.I ^ k * ∑ ε : Fin k → Bool, (∏ r : Fin k, if ε r then (-1 : ℂ) else 1) * soEvenAlt k (fun r => v r + if ε r then (-1 : ℤ) else 1) θ := by
  have hIk : Complex.I ^ k * (-Complex.I) ^ k = 1 := by rw [← mul_pow]; simp
  have hpf : (soEvenPfaffian k (soEvenTorus k θ) : ℂ) = Complex.I ^ k * ∏ i : Fin k, (eSO 1 (θ i) - eSO (-1) (θ i)) := by rw [← soEvenPfaffian_torus_complex, ← mul_assoc, hIk, one_mul]
  rw [hpf, mul_left_comm]; congr 1
  have hexp : (∏ i : Fin k, (eSO 1 (θ i) - eSO (-1) (θ i))) = ∑ ε : Fin k → Bool, (∏ i : Fin k, if ε i then (-1 : ℂ) else 1) * ∏ i : Fin k, eSO (if ε i then (-1 : ℤ) else 1) (θ i) := by
    have hr (i : Fin k) : eSO 1 (θ i) - eSO (-1) (θ i) = ∑ b : Bool, (if b then (-1 : ℂ) else 1) * eSO (if b then (-1 : ℤ) else 1) (θ i) := by rw [Fintype.sum_bool]; simp; ring
    simp_rw [hr, Fintype.prod_sum, Finset.prod_mul_distrib]
  rw [hexp]; unfold soEvenAlt; rw [Finset.sum_mul]; simp_rw [Finset.mul_sum]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  let act : (Fin k → Bool) ≃ (Fin k → Bool) := { toFun := fun ε r => xor (ε (w.1.1.symm r)) (w.1.2 (w.1.1.symm r)), invFun := fun ε' i => xor (ε' (w.1.1 i)) (w.1.2 i), left_inv := fun ε => funext fun i => by simp, right_inv := fun ε' => funext fun r => by simp }
  refine Finset.sum_bij (fun ε _ => act ε) (fun _ _ => Finset.mem_univ _) (fun _ _ _ _ h => act.injective h) (fun ε' _ => ⟨act.symm ε', Finset.mem_univ _, act.apply_symm_apply ε'⟩) fun ε _ => ?_
  have hflip1 : (∏ i : Fin k, if w.1.2 i then (-1 : ℂ) else 1) = 1 := by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin k => w.1.2 i = true), Finset.prod_congr rfl (fun x hx => by simp [(Finset.mem_filter.mp hx).2] : ∀ x ∈ _, _ = (-1 : ℂ)), Finset.prod_const, Finset.prod_eq_one (fun x hx => by simp [Bool.eq_false_iff.mpr (Finset.mem_filter.mp hx).2]), mul_one, Even.neg_one_pow w.2]
  have hsgn_eq : (∏ r : Fin k, if act ε r then (-1 : ℂ) else 1) = ∏ i : Fin k, if ε i then (-1 : ℂ) else 1 := by
    rw [← Equiv.prod_comp w.1.1 (fun r => if act ε r then (-1 : ℂ) else 1)]
    have hm (i : Fin k) : (if act ε (w.1.1 i) then (-1 : ℂ) else 1) = (if ε i then (-1 : ℂ) else 1) * (if w.1.2 i then (-1 : ℂ) else 1) := by
      simp only [act, Equiv.coe_fn_mk, Equiv.symm_apply_apply]; cases ε i <;> cases w.1.2 i <;> simp
    simp_rw [hm, Finset.prod_mul_distrib, hflip1, mul_one]
  have hprod_eq : (∏ i : Fin k, Complex.exp ((signedFreq k w.1 v i : ℂ) * (θ i : ℂ) * Complex.I)) * (∏ i : Fin k, eSO (if ε i then (-1 : ℤ) else 1) (θ i)) =
      ∏ i : Fin k, Complex.exp ((signedFreq k w.1 (fun r => v r + if act ε r then (-1 : ℤ) else 1) i : ℂ) * (θ i : ℂ) * Complex.I) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun i _ => ?_
    unfold eSO; rw [← Complex.exp_add]; congr 1; simp only [signedFreq, act, Equiv.coe_fn_mk, Equiv.symm_apply_apply]; cases w.1.2 i <;> cases ε i <;> simp <;> ring
  rw [hsgn_eq]; linear_combination (signedPermSign w.1 : ℂ) * (∏ i : Fin k, if ε i then (-1 : ℂ) else 1) * hprod_eq

private abbrev SOEvenDomWt (k : ℕ) := {lam : Fin k → ℤ // SOEvenDomWeight k lam}
private abbrev soEvenCharSpan (k : ℕ) : Submodule ℂ (CompactSO (2 * k) → ℂ) := Submodule.span ℂ (Set.range fun lam : SOEvenDomWt k => soEvenClassChar k lam.1)

private lemma soEvenCharSpan_mul_elemSymm {k : ℕ} (hk : 2 ≤ k) (r : Fin k) {h : CompactSO (2 * k) → ℂ} (hh : h ∈ soEvenCharSpan k) :
    (fun g => h g * soEvenElemSymm k r g) ∈ soEvenCharSpan k := by
  refine Submodule.span_induction (p := fun h _ => (fun g => h g * soEvenElemSymm k r g) ∈ soEvenCharSpan k) ?_
    (by rw [show (fun g => (0 : CompactSO (2 * k) → ℂ) g * soEvenElemSymm k r g) = 0 from funext fun _ => zero_mul _]; exact Submodule.zero_mem _)
    (fun f q _ _ hf hq => by rw [show (fun g => (f + q) g * soEvenElemSymm k r g) = (fun g => f g * soEvenElemSymm k r g) + (fun g => q g * soEvenElemSymm k r g) from funext fun _ => add_mul _ _ _]; exact Submodule.add_mem _ hf hq)
    (fun c f _ hf => by rw [show (fun g => (c • f) g * soEvenElemSymm k r g) = c • (fun g => f g * soEvenElemSymm k r g) from funext fun g => mul_assoc c (f g) (soEvenElemSymm k r g)]; exact Submodule.smul_mem _ c hf) hh
  rintro _ ⟨⟨μ, hμ⟩, rfl⟩
  let vJ (J : Finset (SOEvenEigIdx k)) (i : Fin k) : ℤ := μ i + soEvenRhoWeight k i + (if Sum.inl i ∈ J then 1 else 0) - (if Sum.inr i ∈ J then 1 else 0)
  let cJ (J : Finset (SOEvenEigIdx k)) : ℂ := (soEvenAlt_straighten hk (vJ J)).choose
  let lamJ (J : Finset (SOEvenEigIdx k)) : Fin k → ℤ := (soEvenAlt_straighten hk (vJ J)).choose_spec.choose
  have hlamJ_dom (J : Finset (SOEvenEigIdx k)) : SOEvenDomWeight k (lamJ J) := (soEvenAlt_straighten hk (vJ J)).choose_spec.choose_spec.1
  have hlamJ_eq (J : Finset (SOEvenEigIdx k)) (θ : Fin k → ℝ) : soEvenAlt k (vJ J) θ = cJ J * soEvenAlt k (fun i => lamJ J i + soEvenRhoWeight k i) θ := (soEvenAlt_straighten hk (vJ J)).choose_spec.choose_spec.2 θ
  let Ps : Finset (Finset (SOEvenEigIdx k)) := (Finset.univ : Finset (SOEvenEigIdx k)).powersetCard (r.1 + 1)
  have hpieri_torus (θ : Fin k → ℝ) : soEvenClassChar k μ (soEvenTorus k θ) * soEvenElemSymm k r (soEvenTorus k θ) = ∑ J ∈ Ps, cJ J * soEvenClassChar k (lamJ J) (soEvenTorus k θ) := by
    have hG : Continuous (fun φ : Fin k → ℝ => soEvenClassChar k μ (soEvenTorus k φ) * soEvenElemSymm k r (soEvenTorus k φ) - ∑ J ∈ Ps, cJ J * soEvenClassChar k (lamJ J) (soEvenTorus k φ)) :=
      (((continuous_soEvenClassChar k μ).comp (continuous_soEvenTorus k)).mul ((continuous_soEvenElemSymm k r).comp (continuous_soEvenTorus k))).sub
        (continuous_finsetSum _ fun J _ => continuous_const.mul ((continuous_soEvenClassChar k (lamJ J)).comp (continuous_soEvenTorus k)))
    refine sub_eq_zero.mp (eq_zero_of_soEvenWeylDenom_mul_eq_zero k hG (fun φ => ?_) θ)
    rw [mul_sub, ← mul_assoc, soEvenWeylDenom_mul_soEvenClassChar k μ hμ φ, soEvenElemSymm_eq_nat, soEven_elemSymm_pieri_alt, Finset.mul_sum]
    refine sub_eq_zero.mpr (Finset.sum_congr rfl fun J _ => ?_); rw [hlamJ_eq J φ, ← soEvenWeylDenom_mul_soEvenClassChar k (lamJ J) (hlamJ_dom J) φ]; ring
  rw [show (fun g : CompactSO (2 * k) => soEvenClassChar k μ g * soEvenElemSymm k r g) = ∑ J ∈ Ps, cJ J • soEvenClassChar k (lamJ J) from funext fun g => by
    obtain ⟨h, θ, hh⟩ := soEven_exists_conj_torus k g; rw [← soEvenClassChar_conj k μ h g, ← soEvenElemSymm_conj k r h g, hh, hpieri_torus θ, Finset.sum_apply]
    exact Finset.sum_congr rfl fun J _ => by simp only [Pi.smul_apply, smul_eq_mul]; rw [← hh, soEvenClassChar_conj]]
  exact Submodule.sum_mem _ fun J _ => Submodule.smul_mem _ (cJ J) (Submodule.subset_span ⟨⟨lamJ J, hlamJ_dom J⟩, rfl⟩)

private lemma soEvenCharSpan_mul_pfaffian {k : ℕ} (hk : 2 ≤ k) {h : CompactSO (2 * k) → ℂ} (hh : h ∈ soEvenCharSpan k) :
    (fun g => h g * (soEvenPfaffian k g : ℂ)) ∈ soEvenCharSpan k := by
  refine Submodule.span_induction (p := fun h _ => (fun g => h g * (soEvenPfaffian k g : ℂ)) ∈ soEvenCharSpan k) ?_
    (by rw [show (fun g => (0 : CompactSO (2 * k) → ℂ) g * (soEvenPfaffian k g : ℂ)) = 0 from funext fun _ => zero_mul _]; exact Submodule.zero_mem _)
    (fun f q _ _ hf hq => by rw [show (fun g => (f + q) g * (soEvenPfaffian k g : ℂ)) = (fun g => f g * (soEvenPfaffian k g : ℂ)) + (fun g => q g * (soEvenPfaffian k g : ℂ)) from funext fun _ => add_mul _ _ _]; exact Submodule.add_mem _ hf hq)
    (fun c f _ hf => by rw [show (fun g => (c • f) g * (soEvenPfaffian k g : ℂ)) = c • (fun g => f g * (soEvenPfaffian k g : ℂ)) from funext fun g => mul_assoc c (f g) (soEvenPfaffian k g : ℂ)]; exact Submodule.smul_mem _ c hf) hh
  rintro _ ⟨⟨μ, hμ⟩, rfl⟩
  let vE (ε : Fin k → Bool) (r : Fin k) : ℤ := μ r + soEvenRhoWeight k r + if ε r then (-1 : ℤ) else 1
  let cE (ε : Fin k → Bool) : ℂ := (soEvenAlt_straighten hk (vE ε)).choose
  let lamE (ε : Fin k → Bool) : Fin k → ℤ := (soEvenAlt_straighten hk (vE ε)).choose_spec.choose
  have hlamE_dom (ε : Fin k → Bool) : SOEvenDomWeight k (lamE ε) := (soEvenAlt_straighten hk (vE ε)).choose_spec.choose_spec.1
  have hlamE_eq (ε : Fin k → Bool) (θ : Fin k → ℝ) : soEvenAlt k (vE ε) θ = cE ε * soEvenAlt k (fun i => lamE ε i + soEvenRhoWeight k i) θ := (soEvenAlt_straighten hk (vE ε)).choose_spec.choose_spec.2 θ
  let coeff (ε : Fin k → Bool) : ℂ := Complex.I ^ k * (∏ r : Fin k, if ε r then (-1 : ℂ) else 1) * cE ε
  have hpieri_torus (θ : Fin k → ℝ) : soEvenClassChar k μ (soEvenTorus k θ) * (soEvenPfaffian k (soEvenTorus k θ) : ℂ) = ∑ ε : Fin k → Bool, coeff ε * soEvenClassChar k (lamE ε) (soEvenTorus k θ) := by
    have hG : Continuous (fun φ : Fin k → ℝ => soEvenClassChar k μ (soEvenTorus k φ) * (soEvenPfaffian k (soEvenTorus k φ) : ℂ) - ∑ ε : Fin k → Bool, coeff ε * soEvenClassChar k (lamE ε) (soEvenTorus k φ)) :=
      (((continuous_soEvenClassChar k μ).comp (continuous_soEvenTorus k)).mul ((Complex.continuous_ofReal.comp (continuous_soEvenPfaffian k)).comp (continuous_soEvenTorus k))).sub
        (continuous_finsetSum _ fun ε _ => continuous_const.mul ((continuous_soEvenClassChar k (lamE ε)).comp (continuous_soEvenTorus k)))
    refine sub_eq_zero.mp (eq_zero_of_soEvenWeylDenom_mul_eq_zero k hG (fun φ => ?_) θ)
    rw [mul_sub, ← mul_assoc, soEvenWeylDenom_mul_soEvenClassChar k μ hμ φ, soEven_pfaffian_pieri_alt, Finset.mul_sum, Finset.mul_sum]
    refine sub_eq_zero.mpr (Finset.sum_congr rfl fun ε _ => ?_); rw [hlamE_eq ε φ, ← soEvenWeylDenom_mul_soEvenClassChar k (lamE ε) (hlamE_dom ε) φ]; dsimp [coeff]; ring
  rw [show (fun g : CompactSO (2 * k) => soEvenClassChar k μ g * (soEvenPfaffian k g : ℂ)) = ∑ ε : Fin k → Bool, coeff ε • soEvenClassChar k (lamE ε) from funext fun g => by
    obtain ⟨h, θ, hh⟩ := soEven_exists_conj_torus k g; rw [← soEvenClassChar_conj k μ h g, ← soEvenPfaffian_conj k h g, hh, hpieri_torus θ, Finset.sum_apply]
    exact Finset.sum_congr rfl fun ε _ => by simp only [Pi.smul_apply, smul_eq_mul]; rw [← hh, soEvenClassChar_conj]]
  exact Submodule.sum_mem _ fun ε _ => Submodule.smul_mem _ (coeff ε) (Submodule.subset_span ⟨⟨lamE ε, hlamE_dom ε⟩, rfl⟩)

private lemma soEvenCharSpan_monomial {k : ℕ} (hk : 2 ≤ k) (α : Fin k → ℕ) (m : ℕ) :
    (fun g : CompactSO (2 * k) => (∏ r : Fin k, (soEvenElemSymm k r g) ^ (α r)) * ((soEvenPfaffian k g : ℂ) ^ m)) ∈ soEvenCharSpan k := by
  induction m with
  | zero =>
    suffices h : ∀ d : ℕ, ∀ α : Fin k → ℕ, (∑ r : Fin k, α r) = d → (fun g : CompactSO (2 * k) => (∏ r : Fin k, (soEvenElemSymm k r g) ^ (α r)) * ((soEvenPfaffian k g : ℂ) ^ 0)) ∈ soEvenCharSpan k from h _ α rfl
    intro d; induction d with
    | zero =>
      intro α hα; have h0 : ∀ r, α r = 0 := fun r => Nat.eq_zero_of_le_zero <| by have := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r); omega
      rw [show (fun g : CompactSO (2 * k) => (∏ r : Fin k, (soEvenElemSymm k r g) ^ (α r)) * ((soEvenPfaffian k g : ℂ) ^ 0)) = soEvenClassChar k 0 from funext fun g => by simp [h0, soEvenClassChar_zero]]
      exact Submodule.subset_span ⟨⟨0, soEvenDomWeight_zero k⟩, rfl⟩
    | succ d ih =>
      intro α hα; have hex : ∃ r₀ : Fin k, 0 < α r₀ := by by_contra hno; push Not at hno; have : ∑ r : Fin k, α r = 0 := Finset.sum_eq_zero fun r _ => Nat.le_zero.mp (hno r); omega
      obtain ⟨r₀, hr₀⟩ := hex; let α' : Fin k → ℕ := Function.update α r₀ (α r₀ - 1)
      have hself : α' r₀ = α r₀ - 1 := Function.update_self r₀ _ α
      have hsum' : ∑ r : Fin k, α' r = d := by
        have h1 := Finset.add_sum_erase Finset.univ α (Finset.mem_univ r₀); have h2 := Finset.add_sum_erase Finset.univ α' (Finset.mem_univ r₀)
        rw [hself, Finset.sum_congr rfl (fun r hr => Function.update_of_ne (Finset.mem_erase.mp hr).1 _ _)] at h2; omega
      rw [show (fun g : CompactSO (2 * k) => (∏ r : Fin k, (soEvenElemSymm k r g) ^ (α r)) * ((soEvenPfaffian k g : ℂ) ^ 0)) =
          fun g => ((∏ r : Fin k, (soEvenElemSymm k r g) ^ (α' r)) * ((soEvenPfaffian k g : ℂ) ^ 0)) * soEvenElemSymm k r₀ g from funext fun g => by
        have hprod : ∏ r ∈ Finset.univ.erase r₀, soEvenElemSymm k r g ^ α' r = ∏ r ∈ Finset.univ.erase r₀, soEvenElemSymm k r g ^ α r :=
          Finset.prod_congr rfl fun r hr => by rw [show α' r = α r from Function.update_of_ne (Finset.mem_erase.mp hr).1 _ _]
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀),
          hprod, hself, show soEvenElemSymm k r₀ g ^ α r₀ = soEvenElemSymm k r₀ g ^ (α r₀ - 1) * soEvenElemSymm k r₀ g by conv_lhs => rw [show α r₀ = (α r₀ - 1) + 1 by omega]; exact pow_succ _ _]; ring]
      exact soEvenCharSpan_mul_elemSymm hk r₀ (ih α' hsum')
  | succ m ih =>
    rw [show (fun g : CompactSO (2 * k) => (∏ r : Fin k, (soEvenElemSymm k r g) ^ (α r)) * ((soEvenPfaffian k g : ℂ) ^ (m + 1))) =
        fun g => ((∏ r : Fin k, (soEvenElemSymm k r g) ^ (α r)) * ((soEvenPfaffian k g : ℂ) ^ m)) * (soEvenPfaffian k g : ℂ) from funext fun g => by rw [pow_succ, mul_assoc]]
    exact soEvenCharSpan_mul_pfaffian hk ih

/-- **Stone–Weierstrass Uniform Approximation by `SO(2k)` Class Characters (`k ≥ 2`):**
every continuous class function `f : CompactSO (2 * k) → ℂ` is uniformly approximable within any
`ε > 0` by a finite `ℂ`-linear combination of dominant `soEvenClassChar k lam`. -/
theorem soEven_class_function_uniform_approx_by_chars {k : ℕ} (hk : 2 ≤ k) (f : CompactSO (2 * k) → ℂ)
    (hcont : Continuous f) (hclass : ∀ g h, f (h * g * h⁻¹) = f g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset {lam : Fin k → ℤ // SOEvenDomWeight k lam}) (c : {lam : Fin k → ℤ // SOEvenDomWeight k lam} → ℂ),
      ∀ g : CompactSO (2 * k), ‖f g - ∑ lam ∈ S, c lam * soEvenClassChar k lam.1 g‖ < ε := by
  obtain ⟨T, a, hT⟩ := soEven_class_function_uniform_approx_by_elemSymm_pfaffian k f hcont hclass hε
  have hmem : (fun g : CompactSO (2 * k) => ∑ p ∈ T, a p * ((∏ r : Fin k, (soEvenElemSymm k r g) ^ (p.1 r)) * ((soEvenPfaffian k g : ℂ) ^ p.2))) ∈ soEvenCharSpan k := by
    rw [show (fun g : CompactSO (2 * k) => ∑ p ∈ T, a p * ((∏ r : Fin k, (soEvenElemSymm k r g) ^ (p.1 r)) * ((soEvenPfaffian k g : ℂ) ^ p.2))) =
      ∑ p ∈ T, a p • (fun g => (∏ r : Fin k, (soEvenElemSymm k r g) ^ (p.1 r)) * ((soEvenPfaffian k g : ℂ) ^ p.2)) from funext fun g => by simp [Finset.sum_apply]]
    exact Submodule.sum_mem _ fun p _ => Submodule.smul_mem _ (a p) (soEvenCharSpan_monomial hk p.1 p.2)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem; refine ⟨c.support, fun lam => c lam, fun g => ?_⟩
  rw [show (∑ lam ∈ c.support, c lam * soEvenClassChar k lam.1 g) = ∑ p ∈ T, a p * ((∏ r : Fin k, (soEvenElemSymm k r g) ^ (p.1 r)) * ((soEvenPfaffian k g : ℂ) ^ p.2)) by
    simpa [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc g]
  exact hT g

/-! ### 3. Concrete `SO(4)` (`k = 2`), `SO(6)` (`k = 3`), and All-Rank Sanity Checks + Master Theorem -/

/-- Concrete all-rank (`k ≥ 2`), `SO(4)` (`k = 2`), and `SO(6)` (`k = 3`) sanity checks:
Haar normalization, chiral pair non-conjugacy despite identical `charpoly`, `SO(4)` (`1, 4, 3_+, 3_-`
with `χ_{3_+} - χ_{3_-} = -4 sin θ₁ sin θ₂`), and `SO(6)` (`1, 6, 15, 10, 10̄`). -/
theorem compact_soEven_conjugacy_and_density_sanity {k : ℕ} (hk : 2 ≤ k) :
    soEvenHaarMeasure k Set.univ = 1 ∧ soEvenClassChar k 0 1 = 1 ∧
    ((soEvenTorus k (fun _ => Real.pi / 2)).1.1.charpoly = (soEvenTorus k (Function.update (fun _ => Real.pi / 2) ⟨0, by omega⟩ (-(Real.pi / 2)))).1.1.charpoly ∧
      ¬ (∃ h : CompactSO (2 * k), h * soEvenTorus k (fun _ => Real.pi / 2) * h⁻¹ = soEvenTorus k (Function.update (fun _ => Real.pi / 2) ⟨0, by omega⟩ (-(Real.pi / 2))))) ∧
    (∀ g : CompactSO 4, soEvenClassChar 2 ![0, 0] g = 1 ∧ soEvenClassChar 2 ![1, 0] g = (g.1.1.trace : ℂ)) ∧
    (∀ θ : Fin 2 → ℝ, soEvenClassChar 2 ![1, 1] (soEvenTorus 2 θ) - soEvenClassChar 2 ![1, -1] (soEvenTorus 2 θ) = -4 * (Real.sin (θ 0) : ℂ) * (Real.sin (θ 1) : ℂ)) ∧
    soEvenClassChar 2 ![1, 0] 1 = 4 ∧ soEvenClassChar 2 ![1, 1] 1 = 3 ∧ soEvenClassChar 2 ![1, -1] 1 = 3 ∧
    (∀ g : CompactSO 6, soEvenClassChar 3 ![0, 0, 0] g = 1 ∧ soEvenClassChar 3 ![1, 0, 0] g = (g.1.1.trace : ℂ)) ∧
    soEvenClassChar 3 ![1, 0, 0] 1 = 6 ∧ soEvenClassChar 3 ![1, 1, 0] 1 = 15 ∧ soEvenClassChar 3 ![1, 1, 1] 1 = 10 ∧ soEvenClassChar 3 ![1, 1, -1] 1 = 10 := by
  have he1 (m : ℕ) (hm : 1 ≤ m) (θ : Fin m → ℝ) : soEvenElemSymm m ⟨0, hm⟩ (soEvenTorus m θ) = ∑ i : Fin m, 2 * (Real.cos (θ i) : ℂ) := by
    rw [soEvenElemSymm_eq_nat, soEvenElemSymmNat_torus]; unfold soFinsetElemSymm; rw [Finset.powersetCard_one, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton, Fintype.sum_sum_type, soEvenEigVal, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => eSO_add_inv_eq_cos (θ i)
  have he1_tr (m : ℕ) (hm : 1 ≤ m) (g : CompactSO (2 * m)) : soEvenElemSymmNat m g 1 = (g.1.1.trace : ℂ) := by
    obtain ⟨h, θ, hh⟩ := soEven_exists_conj_torus m g
    have htr : (g.1.1.trace : ℂ) = ((soEvenTorus m θ).1.1.trace : ℂ) := by rw [← hh]; change _ = ((h.1.1 * g.1.1 * h.1.1ᵀ).trace : ℂ); rw [Matrix.trace_mul_cycle, orth_T_mul h.1, Matrix.one_mul]
    rw [← soEvenElemSymmNat_conj m h g 1, hh, ← soEvenElemSymm_eq_nat m ⟨0, hm⟩, he1 m hm θ, htr]
    have ht := soEvenTorus_trace m θ; rw [char_soVecGroupRep] at ht; rw [ht]; exact Finset.sum_congr rfl fun i _ => (eSO_add_inv_eq_cos (θ i)).symm
  have hh0 (m : ℕ) (g : CompactSO (2 * m)) : soEvenCompleteHomog m g 0 = 1 := by simp [soEvenCompleteHomog]
  have hh1 (m : ℕ) (g : CompactSO (2 * m)) : soEvenCompleteHomog m g 1 = soEvenElemSymmNat m g 1 := by unfold soEvenCompleteHomog; rw [Fin.sum_univ_one]; simp [hh0]
  have hh2 (m : ℕ) (g : CompactSO (2 * m)) : soEvenCompleteHomog m g 2 = soEvenElemSymmNat m g 1 ^ 2 - soEvenElemSymmNat m g 2 := by unfold soEvenCompleteHomog; rw [Fin.sum_univ_two]; simp [hh0, hh1]; ring
  have hh3 (m : ℕ) (g : CompactSO (2 * m)) : soEvenCompleteHomog m g 3 = soEvenElemSymmNat m g 1 ^ 3 - 2 * soEvenElemSymmNat m g 1 * soEvenElemSymmNat m g 2 + soEvenElemSymmNat m g 3 := by unfold soEvenCompleteHomog; rw [Fin.sum_univ_three]; simp [hh0, hh1, hh2]; ring
  have htr1 (n : ℕ) : ((1 : CompactSO n).1.1.trace : ℂ) = (n : ℂ) := by change (((1 : Matrix (Fin n) (Fin n) ℝ).trace : ℝ) : ℂ) = _; simp
  have htorus0 (m : ℕ) : soEvenTorus m 0 = 1 := Subtype.ext <| Subtype.ext <| by
    ext a b; change (soEvenTorus m 0).1.1 a b = (1 : Matrix (Fin (2 * m)) (Fin (2 * m)) ℝ) a b; rw [soEvenTorus_apply, Matrix.one_apply]
    by_cases hdiv : a.1 / 2 = b.1 / 2
    · rw [if_pos hdiv]
      have ha2 : a.1 % 2 = 0 ∨ a.1 % 2 = 1 := by omega
      have hb2 : b.1 % 2 = 0 ∨ b.1 % 2 = 1 := by omega
      rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> simp [ha2, hb2, rot2SO, Fin.ext_iff] <;> omega
    · rw [if_neg hdiv, if_neg (fun h => hdiv (by rw [h]))]
  have he_one (m r : ℕ) : soEvenElemSymmNat m 1 r = ((Nat.choose (2 * m) r : ℕ) : ℂ) := by
    rw [← htorus0 m, soEvenElemSymmNat_torus]; unfold soFinsetElemSymm
    have hv : ∀ a : SOEvenEigIdx m, soEvenEigVal m 0 a = 1 := fun a => by rcases a with i | i <;> simp [soEvenEigVal, eSO]
    simp only [hv, Finset.prod_const_one, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_sum, Fintype.card_fin, ← two_mul, nsmul_eq_mul, mul_one]
  have h2vec (g : CompactSO 4) : soEvenClassChar 2 ![1, 0] g = (g.1.1.trace : ℂ) := by
    simp only [soEvenClassChar, OfNat.ofNat_ne_zero, ↓reduceDIte, show (⟨2 - 1, by omega⟩ : Fin 2) = 1 from rfl, Matrix.cons_val_one, Matrix.cons_val_zero, ↓reduceIte, soEvenSymChar, Matrix.det_fin_two, Matrix.of_apply, Fin.val_zero, Fin.val_one, soEvenCompleteHomogInt]
    norm_num [hh0, hh1]; exact he1_tr 2 (by omega) g
  have h3vec (g : CompactSO 6) : soEvenClassChar 3 ![1, 0, 0] g = (g.1.1.trace : ℂ) := by
    simp only [soEvenClassChar, OfNat.ofNat_ne_zero, ↓reduceDIte, show (⟨3 - 1, by omega⟩ : Fin 3) = 2 from rfl, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, soEvenSymChar, Matrix.det_fin_three, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, soEvenCompleteHomogInt]
    norm_num [hh0, hh1]; exact he1_tr 3 (by omega) g
  have h2sp0 (g : CompactSO 4) : soEvenSpChar 2 (fun i : Fin 2 => (|(![1, 1] : Fin 2 → ℤ) i|).toNat - 1) g = 1 := by convert soEvenSpChar_zero 2 g using 2; ext i; fin_cases i <;> decide
  have h2sp0' (g : CompactSO 4) : soEvenSpChar 2 (fun i : Fin 2 => (|(![1, -1] : Fin 2 → ℤ) i|).toNat - 1) g = 1 := by convert soEvenSpChar_zero 2 g using 2; ext i; fin_cases i <;> decide
  have h2sym_eval (g : CompactSO 4) : soEvenSymChar 2 ![1, 1] g = soEvenElemSymmNat 2 g 2 := by
    simp only [soEvenSymChar, Matrix.det_fin_two, Matrix.of_apply, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one, soEvenCompleteHomogInt]
    norm_num [show (2 : ℤ).toNat = 2 by decide, hh0, hh1, hh2]; ring
  have h2sym11 (g : CompactSO 4) : soEvenSymChar 2 (fun i : Fin 2 => (|(![1, 1] : Fin 2 → ℤ) i|).toNat) g = soEvenElemSymmNat 2 g 2 := by
    rw [show (fun i : Fin 2 => (|(![1, 1] : Fin 2 → ℤ) i|).toNat) = ![1, 1] by ext i; fin_cases i <;> decide]; exact h2sym_eval g
  have h2sym11' (g : CompactSO 4) : soEvenSymChar 2 (fun i : Fin 2 => (|(![1, -1] : Fin 2 → ℤ) i|).toNat) g = soEvenElemSymmNat 2 g 2 := by
    rw [show (fun i : Fin 2 => (|(![1, -1] : Fin 2 → ℤ) i|).toNat) = ![1, 1] by ext i; fin_cases i <;> decide]; exact h2sym_eval g
  have hchiral : ∀ θ : Fin 2 → ℝ, soEvenClassChar 2 ![1, 1] (soEvenTorus 2 θ) - soEvenClassChar 2 ![1, -1] (soEvenTorus 2 θ) = -4 * (Real.sin (θ 0) : ℂ) * (Real.sin (θ 1) : ℂ) := fun θ => by
    unfold soEvenClassChar
    simp only [OfNat.ofNat_ne_zero, ↓reduceDIte, show (⟨2 - 1, by omega⟩ : Fin 2) = 1 from rfl, Matrix.cons_val_one, Matrix.cons_val_zero, one_ne_zero, neg_eq_zero, ↓reduceIte, zero_lt_one, show ¬ (0 : ℤ) < -1 by omega, h2sym11, h2sym11', h2sp0, h2sp0', soEvenPfaffian_torus, Fin.prod_univ_two]
    push_cast; rw [show (-Complex.I) ^ 2 = (-1 : ℂ) by simp]; ring
  have h3sym111 : soEvenSymChar 3 ![1, 1, 1] 1 = 20 := by
    simp only [soEvenSymChar, Matrix.det_fin_three, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, soEvenCompleteHomogInt]
    norm_num [show (2 : ℤ).toNat = 2 by decide, show (3 : ℤ).toNat = 3 by decide, hh0, hh1, hh2, hh3, he_one 3 1, he_one 3 2, he_one 3 3, Nat.choose]
  refine ⟨measure_univ, soEvenClassChar_zero k 1, ⟨?_, ?_⟩,
    fun g => ⟨by convert soEvenClassChar_zero 2 g using 2; ext i; fin_cases i <;> rfl, h2vec g⟩,
    hchiral, by rw [h2vec 1, htr1 4]; norm_num, ?_, ?_,
    fun g => ⟨by convert soEvenClassChar_zero 3 g using 2; ext i; fin_cases i <;> rfl, h3vec g⟩,
    by rw [h3vec 1, htr1 6]; norm_num, ?_, ?_, ?_⟩
  · rw [soEvenTorus_charpoly, soEvenTorus_charpoly]; refine Finset.prod_congr rfl fun i _ => ?_
    by_cases hi : i = ⟨0, by omega⟩
    · subst hi; simp [Real.cos_neg]
    · simp [Function.update_of_ne hi]
  · rw [soEven_conj_iff_charpoly_and_pfaffian_eq]; rintro ⟨_, hpf⟩; rw [soEvenPfaffian_torus, soEvenPfaffian_torus] at hpf
    have hp1 : ∏ j : Fin k, Real.sin (Real.pi / 2) = 1 := Finset.prod_eq_one fun _ _ => Real.sin_pi_div_two
    have hp2 : ∏ j : Fin k, Real.sin (Function.update (fun _ : Fin k => Real.pi / 2) ⟨0, by omega⟩ (-(Real.pi / 2)) j) = -1 := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin k)), Function.update_self, Real.sin_neg, Real.sin_pi_div_two, Finset.prod_eq_one (fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1, Real.sin_pi_div_two]), mul_one]
    rw [hp1, hp2] at hpf; exact absurd (mul_left_cancel₀ (pow_ne_zero k (by norm_num) : (-2 : ℝ) ^ k ≠ 0) (by linarith : (-2 : ℝ) ^ k * 1 = (-2 : ℝ) ^ k * (-1))) (by norm_num)
  · unfold soEvenClassChar
    simp only [OfNat.ofNat_ne_zero, ↓reduceDIte, show (⟨2 - 1, by omega⟩ : Fin 2) = 1 from rfl, Matrix.cons_val_one, Matrix.cons_val_zero, one_ne_zero, ↓reduceIte, zero_lt_one, h2sym11, soEvenPfaffian_one 2 (by omega), he_one 2 2]
    norm_num [Nat.choose]
  · unfold soEvenClassChar
    simp only [OfNat.ofNat_ne_zero, ↓reduceDIte, show (⟨2 - 1, by omega⟩ : Fin 2) = 1 from rfl, Matrix.cons_val_one, Matrix.cons_val_zero, neg_eq_zero, one_ne_zero, ↓reduceIte, show ¬ (0 : ℤ) < -1 by omega, h2sym11', soEvenPfaffian_one 2 (by omega), he_one 2 2]
    norm_num [Nat.choose]
  · simp only [soEvenClassChar, OfNat.ofNat_ne_zero, ↓reduceDIte, show (⟨3 - 1, by omega⟩ : Fin 3) = 2 from rfl, Matrix.cons_val_two, Matrix.cons_val_one, Matrix.cons_val_zero, soEvenSymChar, Matrix.det_fin_three, Matrix.of_apply, Fin.val_zero, Fin.val_one, Fin.val_two, soEvenCompleteHomogInt]
    norm_num [show (2 : ℤ).toNat = 2 by decide, show (3 : ℤ).toNat = 3 by decide, hh0, hh1, hh2, hh3, he_one 3 1, he_one 3 2, he_one 3 3, Nat.choose]
  · unfold soEvenClassChar
    have hμ : (fun i : Fin 3 => (|(![1, 1, 1] : Fin 3 → ℤ) i|).toNat) = ![1, 1, 1] := by ext i; fin_cases i <;> decide
    simp only [OfNat.ofNat_ne_zero, ↓reduceDIte, show (⟨3 - 1, by omega⟩ : Fin 3) = 2 from rfl, Matrix.cons_val_two, soEvenPfaffian_one 3 (by omega), Complex.ofReal_zero, mul_zero, zero_mul, add_zero, hμ, h3sym111]
    norm_num
  · unfold soEvenClassChar
    have hμ : (fun i : Fin 3 => (|(![1, 1, -1] : Fin 3 → ℤ) i|).toNat) = ![1, 1, 1] := by ext i; fin_cases i <;> decide
    simp only [OfNat.ofNat_ne_zero, ↓reduceDIte, show (⟨3 - 1, by omega⟩ : Fin 3) = 2 from rfl, Matrix.cons_val_two, soEvenPfaffian_one 3 (by omega), Complex.ofReal_zero, mul_zero, zero_mul, add_zero, hμ, h3sym111]
    norm_num

/-- Master summary theorem for all-rank (`k ≥ 2`) compact `SO(2k)` Haar measure uniqueness,
maximal-torus conjugacy, `W(D_k)` Weyl conjugators, Pfaffian congruence and exact conjugacy
separation, Jacobi–Trudi Weyl numerator identity, and Stone–Weierstrass uniform character density. -/
theorem compact_soEven_conjugacy_and_density_master {k : ℕ} (hk : 2 ≤ k) :
    (∀ μ : Measure (CompactSO (2 * k)), [Measure.IsHaarMeasure μ] → [IsProbabilityMeasure μ] → μ = soEvenHaarMeasure k) ∧
    (∀ g : CompactSO (2 * k), ∃ (h : CompactSO (2 * k)) (θ : Fin k → ℝ), h * g * h⁻¹ = soEvenTorus k θ) ∧
    (∀ (w : EvenSignedPerm k) (θ : Fin k → ℝ), soEvenWeylConj k w * soEvenTorus k θ * (soEvenWeylConj k w)⁻¹ = soEvenTorus k (fun i => if w.1.2 i then -(θ (w.1.1 i)) else θ (w.1.1 i))) ∧
    (∀ (P A : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ), pfaffian2k k (P * A * Pᵀ) = P.det * pfaffian2k k A) ∧
    (∀ g₁ g₂ : CompactSO (2 * k), (∃ h : CompactSO (2 * k), h * g₁ * h⁻¹ = g₂) ↔ g₁.1.1.charpoly = g₂.1.1.charpoly ∧ soEvenPfaffian k g₁ = soEvenPfaffian k g₂) ∧
    (∀ (lam : Fin k → ℤ), SOEvenDomWeight k lam → ∀ θ : Fin k → ℝ, soEvenWeylDenom k θ * soEvenClassChar k lam (soEvenTorus k θ) = soEvenAlt k (fun i => lam i + soEvenRhoWeight k i) θ) ∧
    (∀ (f : CompactSO (2 * k) → ℂ), Continuous f → (∀ g h, f (h * g * h⁻¹) = f g) → ∀ {ε : ℝ}, 0 < ε →
      ∃ (S : Finset {lam : Fin k → ℤ // SOEvenDomWeight k lam}) (c : {lam : Fin k → ℤ // SOEvenDomWeight k lam} → ℂ),
        ∀ g : CompactSO (2 * k), ‖f g - ∑ lam ∈ S, c lam * soEvenClassChar k lam.1 g‖ < ε) :=
  ⟨fun μ _ _ => soEvenHaarMeasure_unique k μ, soEven_exists_conj_torus k, soEvenWeylConj_conj k, pfaffian2k_congruence k,
   soEven_conj_iff_charpoly_and_pfaffian_eq k, fun lam hdom θ => soEvenWeylDenom_mul_soEvenClassChar k lam hdom θ,
   fun f hcont hclass {_} hε => soEven_class_function_uniform_approx_by_chars hk f hcont hclass hε⟩

end
end EverythingIsALie.CompactLie