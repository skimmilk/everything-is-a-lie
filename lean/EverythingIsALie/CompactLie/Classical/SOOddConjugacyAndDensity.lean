/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.SOOddJacobiTrudi

/-!
# All-Rank Compact `SO(2k + 1)` Class-Function Uniform Density and Sanity Checks

Completes the all-rank (`k : ℕ`) `CompactSO (2 * k + 1)` conjugacy and character-density pipeline:
1. `chebyOdd` Vandermonde factorization and density of the regular locus where `soOddWeylDenom k θ ≠ 0`.
2. Odd-frequency `spAlt` straightening `soOddAlt_straighten` and full-group Pieri closure of the
   dominant Jacobi–Trudi character span `soOddCharSpan k`.
3. Stone–Weierstrass uniform approximation `soOdd_class_function_uniform_approx_by_chars`.
4. Concrete `SO(3)` (`k = 1`) and `SO(5)` (`k = 2`) trivial/vector/adjoint/`Sym²₀` sanity checks
   and the combined master summary theorem `compact_soOdd_conjugacy_and_density_master`.
-/

namespace EverythingIsALie.CompactLie
open scoped Matrix BigOperators Topology
open MeasureTheory TopologicalSpace
noncomputable section

/-! ### 1. Vandermonde Non-Vanishing, Odd-Frequency Straightening, Pieri Rule, and Character Density -/

private def chebyOdd : ℕ → Polynomial ℂ
  | 0 => 1
  | 1 => Polynomial.X + 1
  | n + 2 => Polynomial.X * chebyOdd (n + 1) - chebyOdd n

private lemma chebyOdd_spec (n : ℕ) : (chebyOdd n).Monic ∧ (chebyOdd n).natDegree = n := by
  induction n using Nat.strong_induction_on with | h n ih =>
  cases n with
  | zero => simp [chebyOdd]
  | succ n => cases n with
    | zero => exact ⟨by unfold chebyOdd; exact Polynomial.monic_X_add_C 1, by unfold chebyOdd; exact Polynomial.natDegree_X_add_C 1⟩
    | succ n =>
      obtain ⟨hm1, hd1⟩ := ih (n + 1) (by omega); obtain ⟨hm0, hd0⟩ := ih n (by omega)
      have hdeg1 : (Polynomial.X * chebyOdd (n + 1)).natDegree = n + 2 := by rw [Polynomial.natDegree_X_mul hm1.ne_zero, hd1]
      have hlt : (chebyOdd n).natDegree < (Polynomial.X * chebyOdd (n + 1)).natDegree := by omega
      exact ⟨by unfold chebyOdd; exact (Polynomial.monic_X.mul hm1).sub_of_left (Polynomial.degree_lt_degree hlt),
        by unfold chebyOdd; rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, hdeg1]⟩

private lemma chebyOdd_eval_eSO (n : ℕ) (t : ℝ) :
    (eSO 1 (t / 2) - eSO (-1) (t / 2)) * (chebyOdd n).eval (eSO 1 t + eSO (-1) t) =
      eSO (2 * (n : ℤ) + 1) (t / 2) - eSO (-(2 * (n : ℤ) + 1)) (t / 2) := by
  have he2 (m : ℤ) : eSO m t = eSO (2 * m) (t / 2) := by unfold eSO; congr 1; push_cast; ring
  have hsum : eSO 1 t + eSO (-1) t = eSO 2 (t / 2) + eSO (-2) (t / 2) := by rw [he2 1, he2 (-1)]; norm_num
  induction n using Nat.strong_induction_on with | h n ih =>
  cases n with
  | zero => simp [chebyOdd]
  | succ n => cases n with
    | zero =>
      simp only [chebyOdd, Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one, hsum]
      have ha := eSO_mul 1 2 (t / 2); have hb := eSO_mul 1 (-2) (t / 2); have hc := eSO_mul (-1) 2 (t / 2); have hd := eSO_mul (-1) (-2) (t / 2)
      norm_num at ha hb hc hd ⊢; linear_combination ha + hb - hc - hd
    | succ n =>
      have h1 := ih (n + 1) (by omega); have h0 := ih n (by omega)
      simp only [chebyOdd, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
      have ha := eSO_mul 2 (2 * (n + 1 : ℕ) + 1) (t / 2); have hb := eSO_mul 2 (-(2 * (n + 1 : ℕ) + 1 : ℤ)) (t / 2)
      have hc := eSO_mul (-2) (2 * (n + 1 : ℕ) + 1) (t / 2); have hd := eSO_mul (-2) (-(2 * (n + 1 : ℕ) + 1 : ℤ)) (t / 2)
      rw [show (2 : ℤ) + (2 * (n + 1 : ℕ) + 1) = 2 * ((n + 2 : ℕ) : ℤ) + 1 by push_cast; ring] at ha
      rw [show (2 : ℤ) + -(2 * (n + 1 : ℕ) + 1 : ℤ) = -(2 * (n : ℕ) + 1 : ℤ) by push_cast; ring] at hb
      rw [show (-2 : ℤ) + (2 * (n + 1 : ℕ) + 1) = 2 * (n : ℕ) + 1 by push_cast; ring] at hc
      rw [show (-2 : ℤ) + -(2 * (n + 1 : ℕ) + 1 : ℤ) = -(2 * ((n + 2 : ℕ) : ℤ) + 1) by push_cast; ring] at hd
      linear_combination (eSO 2 (t / 2) + eSO (-2) (t / 2)) * h1 - h0 +
        (eSO 1 (t / 2) - eSO (-1) (t / 2)) * (chebyOdd (n + 1)).eval (eSO 1 t + eSO (-1) t) * hsum + ha - hb + hc - hd

private lemma soOddWeylDenom_eq_vandermonde (k : ℕ) (θ : Fin k → ℝ) :
    soOddWeylDenom k θ = ((Equiv.Perm.sign (Fin.revPerm (n := k)) : ℤ) : ℂ) *
      (∏ i : Fin k, (eSO 1 (θ i / 2) - eSO (-1) (θ i / 2))) *
      (Matrix.of fun i j : Fin k => (eSO 1 (θ i) + eSO (-1) (θ i)) ^ j.1).det := by
  let c : Fin k → ℂ := fun i => eSO 1 (θ i) + eSO (-1) (θ i)
  let T : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => (chebyOdd j.1).coeff i.1
  have hTut : T.BlockTriangular id := fun i j hij => Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [(chebyOdd_spec j.1).2]; exact hij)
  have hTdet : T.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hTut]; exact Finset.prod_eq_one fun i _ => by
      have hd := (chebyOdd_spec i.1).2
      change (chebyOdd i.1).coeff i.1 = 1
      conv_lhs => arg 2; rw [← hd]
      exact (chebyOdd_spec i.1).1.leadingCoeff
  let V : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => c i ^ j.1
  let M : Matrix (Fin k) (Fin k) ℂ := Matrix.diagonal (fun i => eSO 1 (θ i / 2) - eSO (-1) (θ i / 2)) * (V * T)
  have hM_eq : Matrix.of (fun i j : Fin k => eSO (2 * (soOddRhoWeight k j : ℤ) + 1) (θ i / 2) - eSO (-(2 * (soOddRhoWeight k j : ℤ) + 1)) (θ i / 2)) = M.submatrix id Fin.revPerm := by
    ext i j; simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply]
    dsimp only [M]; rw [Matrix.diagonal_mul, Matrix.mul_apply]; simp only [V, T, Matrix.of_apply]
    have hpoly : ∑ l : Fin k, c i ^ l.1 * (chebyOdd (Fin.revPerm j).1).coeff l.1 = (chebyOdd (Fin.revPerm j).1).eval (c i) := by
      rw [Polynomial.eval_eq_sum_range' (lt_of_eq_of_lt (chebyOdd_spec _).2 (Fin.revPerm j).2), ← Fin.sum_univ_eq_sum_range]
      exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    rw [hpoly, chebyOdd_eval_eSO, show ((Fin.revPerm j).1 : ℤ) = (soOddRhoWeight k j : ℤ) by rw [Fin.revPerm_apply, Fin.val_rev]; unfold soOddRhoWeight; omega]
  rw [soOddWeylDenom, soOddWeylAlt, spAlt_eq_det, hM_eq, Matrix.det_permute', Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, hTdet, mul_one]
  dsimp only [V, c]; ring

private lemma soOdd_vandermonde_det_ne_zero {k : ℕ} (c : Fin k → ℂ) (hinj : Function.Injective c) :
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
    rw [Multiset.le_iff_subset (Finset.nodup _)]; intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hx)
    rw [Polynomial.mem_roots hPne, Polynomial.IsRoot.def, Polynomial.eval_finsetSum]
    have hi := congrFun hw0 i; simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at hi
    rw [← hi]; exact Finset.sum_congr rfl fun j _ => by simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]; ring
  have hcard : k ≤ P.roots.card := by
    calc k = (Finset.univ.image c).card := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
      _ = (Finset.univ.image c).val.card := rfl
      _ ≤ P.roots.card := Multiset.card_le_card hsub
  have := Polynomial.card_roots' P; omega

private lemma eq_zero_of_soOddWeylDenom_mul_eq_zero (k : ℕ) {G : (Fin k → ℝ) → ℂ} (hG : Continuous G)
    (h0 : ∀ θ, soOddWeylDenom k θ * G θ = 0) (θ : Fin k → ℝ) : G θ = 0 := by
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
    · have hcont : Continuous (fun t : ℝ => Complex.exp (((a + t * b : ℝ) : ℂ) * Complex.I)) :=
        Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_const.add (continuous_id.mul continuous_const))).mul continuous_const)
      exact nhdsWithin_le_nhds (hcont.continuousAt.eventually_ne (by simpa using h1))
  let v : Fin k → ℝ := fun i => (i.1 : ℝ) + 1
  have hdiag : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i : Fin k, eSO 1 ((θ + t • v) i / 2) - eSO (-1) ((θ + t • v) i / 2) ≠ 0 := by
    refine Filter.eventually_all.mpr fun i => (hexp (θ i) (v i) (by positivity)).mono fun t ht heq => ht ?_
    have hmul : eSO 1 ((θ + t • v) i / 2) * eSO 1 ((θ + t • v) i / 2) = 1 := by
      have h1 : eSO 1 ((θ + t • v) i / 2) * eSO (-1) ((θ + t • v) i / 2) = 1 := by rw [eSO_mul]; simp [eSO]
      rw [← sub_eq_zero.mp heq] at h1; exact h1
    rw [eSO_mul] at hmul; convert hmul using 2; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  have hpair : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p : Fin k × Fin k, p.1 < p.2 → (eSO 1 ((θ + t • v) p.2) + eSO (-1) ((θ + t • v) p.2)) - (eSO 1 ((θ + t • v) p.1) + eSO (-1) ((θ + t • v) p.1)) ≠ 0 := by
    refine Filter.eventually_all.mpr fun ⟨i, j⟩ => if hij : i < j then ?_ else Filter.Eventually.of_forall fun _ h => absurd h hij
    have hsub : v j - v i ≠ 0 := sub_ne_zero.mpr (by dsimp [v]; have : (i.1 : ℝ) < (j.1 : ℝ) := Nat.cast_lt.mpr hij; linarith)
    have hadd : v j + v i ≠ 0 := by dsimp [v]; positivity
    filter_upwards [hexp (θ j - θ i) (v j - v i) hsub, hexp (θ j + θ i) (v j + v i) hadd] with t h1 h2 _ heq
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
    filter_upwards [hdiag, hpair] with t hd hp
    have hden : soOddWeylDenom k (θ + t • v) ≠ 0 := by
      rw [soOddWeylDenom_eq_vandermonde]
      refine mul_ne_zero (mul_ne_zero (by rcases Int.units_eq_one_or (Equiv.Perm.sign (Fin.revPerm (n := k))) with h | h <;> simp [h])
        (Finset.prod_ne_zero_iff.mpr fun i _ => hd i)) (soOdd_vandermonde_det_ne_zero _ fun i j hij => ?_)
      rcases lt_trichotomy i j with h | h | h
      · exact (hp (i, j) h (sub_eq_zero.mpr hij.symm)).elim
      · exact h
      · exact (hp (j, i) h (sub_eq_zero.mpr hij)).elim
    exact (mul_eq_zero.mp (h0 (θ + t • v))).resolve_left hden
  have hc : Continuous (fun t : ℝ => G (θ + t • v)) := hG.comp (continuous_const.add (continuous_id.smul continuous_const))
  exact tendsto_nhds_unique (by simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' (hG0.mono fun _ h => h.symm))

private lemma soOddAlt_straighten (k : ℕ) (v : Fin k → ℤ) (hodd : ∀ i, Odd (v i)) :
    ∃ (c : ℂ) (lam : Fin k → ℕ), Antitone lam ∧ ∀ θ : Fin k → ℝ,
      spAlt k v (fun i => θ i / 2) = c * soOddWeylAlt k (fun i => lam i + soOddRhoWeight k i) θ := by
  by_cases hdup : ∃ i j : Fin k, i ≠ j ∧ |v i| = |v j|
  · obtain ⟨i, j, hij, habs⟩ := hdup; refine ⟨0, 0, antitone_const, fun θ => ?_⟩; rw [zero_mul, spAlt_eq_det]
    rcases abs_eq_abs.mp habs with h | h
    · exact Matrix.det_zero_of_column_eq hij fun l => by simp [h]
    · let M : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun l r => eSO (v r) (θ l / 2) - eSO (-v r) (θ l / 2)
      have hcol : M.submatrix id id = M.updateCol i ((-1 : ℂ) • fun l => M l j) := by
        ext l r; by_cases hr : r = i; · subst hr; simp [M, h]
        · simp [M, hr]
      exact (by rw [← Matrix.submatrix_id_id M, hcol, Matrix.det_updateCol_smul, Matrix.det_zero_of_column_eq hij (by simp [Matrix.updateCol_self, Matrix.updateCol_ne hij.symm]), mul_zero] : M.det = 0)
  push Not at hdup
  have habs_odd (i : Fin k) : Odd (|v i|).toNat := by
    obtain ⟨m, hm⟩ := hodd i
    by_cases h0 : 0 ≤ v i
    · rw [abs_of_nonneg h0]; exact ⟨m.toNat, by omega⟩
    · rw [abs_of_neg (not_le.mp h0)]; exact ⟨(-m - 1).toNat, by omega⟩
  have hinj : Function.Injective (fun i : Fin k => (|v i|).toNat / 2) := fun i j hij => by
    by_contra hne; dsimp only at hij; obtain ⟨a, ha⟩ := habs_odd i; obtain ⟨b, hb⟩ := habs_odd j
    exact hdup i j hne (by have h1 := abs_nonneg (v i); have h2 := abs_nonneg (v j); omega)
  let S : Finset ℕ := Finset.univ.image fun i : Fin k => (|v i|).toNat / 2
  have hScard : S.card = k := by rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  let e : Fin k ≃o S := S.orderIsoOfFin hScard
  let s : Fin k → ℕ := fun i => (e (Fin.rev i)).1
  have hs_sa : StrictAnti s := fun i j hij => e.strictMono (Fin.lt_def.mpr (by rw [Fin.val_rev, Fin.val_rev]; have := Fin.lt_def.mp hij; omega))
  have hs_ge (i : Fin k) : soOddRhoWeight k i ≤ s i := by
    have hstep : ∀ d : ℕ, ∀ i : Fin k, i.1 + d = k - 1 → d ≤ s i := fun d => by
      induction d with
      | zero => intro _ _; exact Nat.zero_le _
      | succ d ih => intro i hi; have h1 := hs_sa (show i < ⟨i.1 + 1, by omega⟩ from Nat.lt_succ_self i.1); have h2 := ih ⟨i.1 + 1, by omega⟩ (by dsimp; omega); omega
    unfold soOddRhoWeight; exact hstep (k - 1 - i.1) i (by omega)
  let lam : Fin k → ℕ := fun i => s i - soOddRhoWeight k i
  have hlam_anti : Antitone lam := fun i j hij => by
    have hstep : ∀ d : ℕ, ∀ i j : Fin k, i.1 + d = j.1 → lam j ≤ lam i := fun d => by
      induction d with
      | zero => intro i j hij'; rw [Fin.ext hij']
      | succ d ih => intro i j hij'; let m : Fin k := ⟨i.1 + d, by omega⟩; have h1 := hs_sa (show m < j from Fin.lt_def.mpr (by dsimp [m]; omega)); have h2 := ih i m rfl; have hgm := hs_ge m; have hgj := hs_ge j; dsimp [lam, soOddRhoWeight, m] at h1 h2 hgm hgj ⊢; omega
    exact hstep (j.1 - i.1) i j (by omega)
  have hlam_eq (i : Fin k) : lam i + soOddRhoWeight k i = s i := Nat.sub_add_cancel (hs_ge i)
  let f : Fin k → Fin k := fun j => Fin.rev (e.symm ⟨(|v j|).toNat / 2, Finset.mem_image_of_mem _ (Finset.mem_univ j)⟩)
  have hf_inj : Function.Injective f := fun i j h => hinj (by simpa [f, Subtype.ext_iff] using congrArg (fun x => (e (Fin.rev x)).1) h)
  let π : Equiv.Perm (Fin k) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  have hπ (j : Fin k) : (|v j|).toNat / 2 = s (π j) := by simp [s, π, f]
  classical
  let ε : Fin k → ℂ := fun j => if v j < 0 then -1 else 1
  refine ⟨((Equiv.Perm.sign π : ℤ) : ℂ) * (∏ j : Fin k, ε j), lam, hlam_anti, fun θ => ?_⟩
  rw [spAlt_eq_det, soOddWeylAlt, spAlt_eq_det]
  let Ms : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j => eSO (2 * ((lam j + soOddRhoWeight k j : ℕ) : ℤ) + 1) (θ i / 2) - eSO (-(2 * ((lam j + soOddRhoWeight k j : ℕ) : ℤ) + 1)) (θ i / 2)
  have hMeq : Matrix.of (fun i j : Fin k => eSO (v j) (θ i / 2) - eSO (-v j) (θ i / 2)) = Ms.submatrix id π * Matrix.diagonal ε := by
    ext i j; rw [Matrix.mul_diagonal]; simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply, Ms, hlam_eq]
    have hval := hπ j; obtain ⟨m, hm⟩ := habs_odd j
    by_cases hlt : v j < 0
    · rw [abs_of_neg hlt] at hm hval
      have heq : 2 * (s (π j) : ℤ) + 1 = -v j := by omega
      simp [ε, hlt, heq]
    · rw [abs_of_nonneg (not_lt.mp hlt)] at hm hval
      have heq : 2 * (s (π j) : ℤ) + 1 = v j := by omega
      simp [ε, hlt, heq]
  rw [hMeq, Matrix.det_mul, Matrix.det_permute', Matrix.det_diagonal]; change _ = _ * Ms.det; ring

private lemma soOdd_elemSymm_pieri_alt (k : ℕ) (m : ℕ) (v : Fin k → ℤ) (θ : Fin k → ℝ) :
    spAlt k v (fun i => θ i / 2) * soOddElemSymmNat k (soOddTorus k θ) m =
      ∑ J ∈ (Finset.univ : Finset (SOOddEigIdx k)).powersetCard m,
        spAlt k (fun i => v i + (if Sum.inl (Sum.inl i) ∈ J then (2 : ℤ) else 0) - (if Sum.inl (Sum.inr i) ∈ J then 2 else 0)) (fun i => θ i / 2) := by
  rw [soOddElemSymmNat_torus]; unfold spAlt soFinsetElemSymm; rw [Finset.sum_mul, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_; rw [mul_assoc, Finset.mul_sum, Finset.mul_sum]
  let wAct : SOOddEigIdx k ≃ SOOddEigIdx k :=
    { toFun := fun a => match a with
        | Sum.inl (Sum.inl i) => if w.2 i then Sum.inl (Sum.inr (w.1 i)) else Sum.inl (Sum.inl (w.1 i))
        | Sum.inl (Sum.inr i) => if w.2 i then Sum.inl (Sum.inl (w.1 i)) else Sum.inl (Sum.inr (w.1 i))
        | Sum.inr u => Sum.inr u
      invFun := fun a => match a with
        | Sum.inl (Sum.inl r) => if w.2 (w.1.symm r) then Sum.inl (Sum.inr (w.1.symm r)) else Sum.inl (Sum.inl (w.1.symm r))
        | Sum.inl (Sum.inr r) => if w.2 (w.1.symm r) then Sum.inl (Sum.inl (w.1.symm r)) else Sum.inl (Sum.inr (w.1.symm r))
        | Sum.inr u => Sum.inr u
      left_inv := fun a => by rcases a with (i | i) | u; { cases h : w.2 i <;> simp [h] }; { cases h : w.2 i <;> simp [h] }; { rfl }
      right_inv := fun a => by rcases a with (r | r) | u; { cases h : w.2 (w.1.symm r) <;> simp [h] }; { cases h : w.2 (w.1.symm r) <;> simp [h] }; { rfl } }
  refine Finset.sum_bij (fun I _ => I.image wAct) ?_ (fun _ _ _ _ h => Finset.image_injective wAct.injective h) ?_ ?_
  · intro I hI; rw [Finset.mem_powersetCard] at hI ⊢; exact ⟨Finset.subset_univ _, (Finset.card_image_of_injective _ wAct.injective).trans hI.2⟩
  · intro J hJ; refine ⟨J.image wAct.symm, ?_, by rw [Finset.image_image, show (⇑wAct ∘ ⇑wAct.symm) = id from funext wAct.apply_symm_apply, Finset.image_id]⟩
    rw [Finset.mem_powersetCard] at hJ ⊢; exact ⟨Finset.subset_univ _, (Finset.card_image_of_injective _ wAct.symm.injective).trans hJ.2⟩
  · intro I _; congr 1
    have hunit : (if (Sum.inr () : SOOddEigIdx k) ∈ I then soOddEigVal k θ (Sum.inr ()) else 1) = 1 := by split_ifs <;> rfl
    rw [show (∏ a ∈ I, soOddEigVal k θ a) = ∏ a : SOOddEigIdx k, if a ∈ I then soOddEigVal k θ a else 1 by rw [Finset.prod_ite_mem, Finset.univ_inter],
      Fintype.prod_sum_type, Fintype.prod_unique (ι := Unit), hunit, mul_one, Fintype.prod_sum_type, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    have hmem (x : SOOddEigIdx k) : x ∈ I.image wAct ↔ wAct.symm x ∈ I :=
      ⟨fun hx => by obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx; simpa using ha,
       fun hx => Finset.mem_image.mpr ⟨wAct.symm x, hx, wAct.apply_symm_apply x⟩⟩
    refine Finset.prod_congr rfl fun i _ => ?_
    have hL : Sum.inl (Sum.inl (w.1 i)) ∈ I.image wAct ↔ (if w.2 i then Sum.inl (Sum.inr i) ∈ I else Sum.inl (Sum.inl i) ∈ I) := by
      rw [hmem]; cases hb : w.2 i <;> simp [wAct, hb]
    have hR : Sum.inl (Sum.inr (w.1 i)) ∈ I.image wAct ↔ (if w.2 i then Sum.inl (Sum.inl i) ∈ I else Sum.inl (Sum.inr i) ∈ I) := by
      rw [hmem]; cases hb : w.2 i <;> simp [wAct, hb]
    cases hb : w.2 i <;> by_cases hi1 : Sum.inl (Sum.inl i) ∈ I <;> by_cases hi2 : Sum.inl (Sum.inr i) ∈ I <;>
      simp only [signedFreq, hb, hi1, hi2, hL, hR, ↓reduceIte, Bool.false_eq_true, soOddEigVal, mul_one, one_mul, mul_assoc, eSO, ← Complex.exp_add] <;>
      congr 1 <;> push_cast <;> ring

private abbrev SOOddDomPart (k : ℕ) := {lam : Fin k → ℕ // Antitone lam}
private abbrev soOddCharSpan (k : ℕ) : Submodule ℂ (CompactSO (2 * k + 1) → ℂ) :=
  Submodule.span ℂ (Set.range fun lam : SOOddDomPart k => soOddClassChar k lam.1)

private lemma soOddCharSpan_mul_elemSymm (k : ℕ) (r : Fin k) {h : CompactSO (2 * k + 1) → ℂ} (hh : h ∈ soOddCharSpan k) :
    (fun g => h g * soOddElemSymm k r g) ∈ soOddCharSpan k := by
  refine Submodule.span_induction (p := fun h _ => (fun g => h g * soOddElemSymm k r g) ∈ soOddCharSpan k) ?_
    (by rw [show (fun g => (0 : CompactSO (2 * k + 1) → ℂ) g * soOddElemSymm k r g) = 0 from funext fun _ => zero_mul _]; exact Submodule.zero_mem _)
    (fun f q _ _ hf hq => by rw [show (fun g => (f + q) g * soOddElemSymm k r g) = (fun g => f g * soOddElemSymm k r g) + (fun g => q g * soOddElemSymm k r g) from funext fun _ => add_mul _ _ _]; exact Submodule.add_mem _ hf hq)
    (fun c f _ hf => by rw [show (fun g => (c • f) g * soOddElemSymm k r g) = c • (fun g => f g * soOddElemSymm k r g) from funext fun g => mul_assoc c (f g) (soOddElemSymm k r g)]; exact Submodule.smul_mem _ c hf) hh
  rintro _ ⟨⟨μ, _⟩, rfl⟩
  let vJ (J : Finset (SOOddEigIdx k)) (i : Fin k) : ℤ :=
    2 * ((μ i + soOddRhoWeight k i : ℕ) : ℤ) + 1 + (if Sum.inl (Sum.inl i) ∈ J then 2 else 0) - (if Sum.inl (Sum.inr i) ∈ J then 2 else 0)
  have hvJ_odd (J : Finset (SOOddEigIdx k)) (i : Fin k) : Odd (vJ J i) := by
    dsimp [vJ]; split_ifs
    · exact ⟨((μ i + soOddRhoWeight k i : ℕ) : ℤ), by push_cast; ring⟩
    · exact ⟨((μ i + soOddRhoWeight k i : ℕ) : ℤ) + 1, by push_cast; ring⟩
    · exact ⟨((μ i + soOddRhoWeight k i : ℕ) : ℤ) - 1, by push_cast; ring⟩
    · exact ⟨((μ i + soOddRhoWeight k i : ℕ) : ℤ), by push_cast; ring⟩
  let cJ (J : Finset (SOOddEigIdx k)) : ℂ := (soOddAlt_straighten k (vJ J) (hvJ_odd J)).choose
  let lamJ (J : Finset (SOOddEigIdx k)) : Fin k → ℕ := (soOddAlt_straighten k (vJ J) (hvJ_odd J)).choose_spec.choose
  have hlamJ_anti (J : Finset (SOOddEigIdx k)) : Antitone (lamJ J) := (soOddAlt_straighten k (vJ J) (hvJ_odd J)).choose_spec.choose_spec.1
  have hlamJ_eq (J : Finset (SOOddEigIdx k)) (θ : Fin k → ℝ) : spAlt k (vJ J) (fun i => θ i / 2) = cJ J * soOddWeylAlt k (fun i => lamJ J i + soOddRhoWeight k i) θ :=
    (soOddAlt_straighten k (vJ J) (hvJ_odd J)).choose_spec.choose_spec.2 θ
  let Ps : Finset (Finset (SOOddEigIdx k)) := (Finset.univ : Finset (SOOddEigIdx k)).powersetCard (r.1 + 1)
  have hpieri_torus (θ : Fin k → ℝ) : soOddClassChar k μ (soOddTorus k θ) * soOddElemSymm k r (soOddTorus k θ) = ∑ J ∈ Ps, cJ J * soOddClassChar k (lamJ J) (soOddTorus k θ) := by
    have hG : Continuous (fun φ : Fin k → ℝ => soOddClassChar k μ (soOddTorus k φ) * soOddElemSymm k r (soOddTorus k φ) - ∑ J ∈ Ps, cJ J * soOddClassChar k (lamJ J) (soOddTorus k φ)) :=
      (((continuous_soOddClassChar k μ).comp (continuous_soOddTorus k)).mul ((continuous_soOddElemSymm k r).comp (continuous_soOddTorus k))).sub
        (continuous_finsetSum _ fun J _ => continuous_const.mul ((continuous_soOddClassChar k (lamJ J)).comp (continuous_soOddTorus k)))
    refine sub_eq_zero.mp (eq_zero_of_soOddWeylDenom_mul_eq_zero k hG (fun φ => ?_) θ)
    rw [mul_sub, ← mul_assoc, soOddWeylDenom_mul_soOddClassChar k μ φ, soOddElemSymm_eq_nat, soOddWeylAlt, soOdd_elemSymm_pieri_alt, Finset.mul_sum]
    refine sub_eq_zero.mpr (Finset.sum_congr rfl fun J _ => ?_)
    rw [hlamJ_eq J φ, ← soOddWeylDenom_mul_soOddClassChar k (lamJ J) φ]; ring
  rw [show (fun g : CompactSO (2 * k + 1) => soOddClassChar k μ g * soOddElemSymm k r g) = ∑ J ∈ Ps, cJ J • soOddClassChar k (lamJ J) from funext fun g => by
    obtain ⟨h, θ, hh⟩ := soOdd_exists_conj_torus k g; rw [← soOddClassChar_conj k μ h g, ← soOddElemSymm_conj k r h g, hh, hpieri_torus θ, Finset.sum_apply]
    exact Finset.sum_congr rfl fun J _ => by simp only [Pi.smul_apply, smul_eq_mul]; rw [← hh, soOddClassChar_conj]]
  exact Submodule.sum_mem _ fun J _ => Submodule.smul_mem _ (cJ J) (Submodule.subset_span ⟨⟨lamJ J, hlamJ_anti J⟩, rfl⟩)

private lemma soOddCharSpan_elemMonomial (k : ℕ) (α : Fin k → ℕ) : (fun g : CompactSO (2 * k + 1) => ∏ r : Fin k, (soOddElemSymm k r g) ^ (α r)) ∈ soOddCharSpan k := by
  suffices h : ∀ d : ℕ, ∀ α : Fin k → ℕ, (∑ r : Fin k, α r) = d → (fun g : CompactSO (2 * k + 1) => ∏ r : Fin k, (soOddElemSymm k r g) ^ (α r)) ∈ soOddCharSpan k from h _ α rfl
  intro d; induction d with
  | zero => intro α hα; have h0 : ∀ r, α r = 0 := fun r => Nat.eq_zero_of_le_zero <| by have := Finset.single_le_sum (f := α) (fun _ _ => Nat.zero_le _) (Finset.mem_univ r); omega
            rw [show (fun g : CompactSO (2 * k + 1) => ∏ r : Fin k, (soOddElemSymm k r g) ^ (α r)) = soOddClassChar k 0 from funext fun g => by simp [h0, soOddClassChar_zero]]; exact Submodule.subset_span ⟨⟨0, antitone_const⟩, rfl⟩
  | succ d ih =>
    intro α hα; have hex : ∃ r₀ : Fin k, 0 < α r₀ := by by_contra hno; push Not at hno; have : ∑ r : Fin k, α r = 0 := Finset.sum_eq_zero fun r _ => Nat.le_zero.mp (hno r); omega
    obtain ⟨r₀, hr₀⟩ := hex; let α' : Fin k → ℕ := Function.update α r₀ (α r₀ - 1)
    have hsum' : ∑ r : Fin k, α' r = d := by
      have h1 := Finset.add_sum_erase Finset.univ α (Finset.mem_univ r₀); have h2 := Finset.add_sum_erase Finset.univ α' (Finset.mem_univ r₀)
      have hself : α' r₀ = α r₀ - 1 := Function.update_self r₀ _ α
      rw [hself, Finset.sum_congr rfl (fun r hr => Function.update_of_ne (Finset.mem_erase.mp hr).1 _ _)] at h2; omega
    rw [show (fun g : CompactSO (2 * k + 1) => ∏ r : Fin k, (soOddElemSymm k r g) ^ (α r)) = fun g => (∏ r : Fin k, (soOddElemSymm k r g) ^ (α' r)) * soOddElemSymm k r₀ g from funext fun g => by
      have hself : α' r₀ = α r₀ - 1 := Function.update_self r₀ _ α
      have hprod : ∏ r ∈ Finset.univ.erase r₀, soOddElemSymm k r g ^ α' r = ∏ r ∈ Finset.univ.erase r₀, soOddElemSymm k r g ^ α r :=
        Finset.prod_congr rfl fun r hr => by rw [show α' r = α r from Function.update_of_ne (Finset.mem_erase.mp hr).1 _ _]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀), ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r₀),
        hprod, hself, show soOddElemSymm k r₀ g ^ α r₀ = soOddElemSymm k r₀ g ^ (α r₀ - 1) * soOddElemSymm k r₀ g by conv_lhs => rw [show α r₀ = (α r₀ - 1) + 1 by omega]; exact pow_succ _ _]; ring]
    exact soOddCharSpan_mul_elemSymm k r₀ (ih α' hsum')

/-- **Stone–Weierstrass Uniform Approximation by `SO(2k + 1)` Class Characters:**
every continuous class function `f : CompactSO (2 * k + 1) → ℂ` can be uniformly approximated within
any `ε > 0` by a finite `ℂ`-linear combination of dominant `soOddClassChar k lam`. -/
theorem soOdd_class_function_uniform_approx_by_chars (k : ℕ) (f : CompactSO (2 * k + 1) → ℂ)
    (hcont : Continuous f) (hclass : ∀ g h, f (h * g * h⁻¹) = f g) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset {lam : Fin k → ℕ // Antitone lam}) (c : {lam : Fin k → ℕ // Antitone lam} → ℂ),
      ∀ g : CompactSO (2 * k + 1), ‖f g - ∑ lam ∈ S, c lam * soOddClassChar k lam.1 g‖ < ε := by
  obtain ⟨T, a, hT⟩ := soOdd_class_function_uniform_approx_by_elemSymm k f hcont hclass hε
  have hmem : (fun g : CompactSO (2 * k + 1) => ∑ α ∈ T, a α * ∏ r : Fin k, (soOddElemSymm k r g) ^ (α r)) ∈ soOddCharSpan k := by
    rw [show (fun g : CompactSO (2 * k + 1) => ∑ α ∈ T, a α * ∏ r : Fin k, (soOddElemSymm k r g) ^ (α r)) = ∑ α ∈ T, a α • (fun g => ∏ r : Fin k, (soOddElemSymm k r g) ^ (α r)) from funext fun g => by simp [Finset.sum_apply]]
    exact Submodule.sum_mem _ fun α _ => Submodule.smul_mem _ (a α) (soOddCharSpan_elemMonomial k α)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hmem; refine ⟨c.support, fun lam => c lam, fun g => ?_⟩
  rw [show (∑ lam ∈ c.support, c lam * soOddClassChar k lam.1 g) = ∑ α ∈ T, a α * ∏ r : Fin k, (soOddElemSymm k r g) ^ (α r) by simpa [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc g]
  exact hT g

/-! ### 2. Concrete `SO(3)` / `SO(5)` Sanity Checks and Master Summary Theorem -/

private lemma soOddTorus_zero_eq_one (k : ℕ) : soOddTorus k 0 = 1 := Subtype.ext <| Subtype.ext <| by
  ext a b; change (soOddTorus k 0).1.1 a b = (1 : Matrix (Fin (2 * k + 1)) (Fin (2 * k + 1)) ℝ) a b
  rw [soOddTorus_apply, Matrix.one_apply]
  by_cases ha : a.1 < 2 * k <;> by_cases hb : b.1 < 2 * k
  · simp only [ha, hb, ↓reduceDIte, soEvenTorus_apply, Pi.zero_apply]
    by_cases hdiv : a.1 / 2 = b.1 / 2
    · rw [if_pos hdiv]
      have ha2 : a.1 % 2 = 0 ∨ a.1 % 2 = 1 := by omega
      have hb2 : b.1 % 2 = 0 ∨ b.1 % 2 = 1 := by omega
      rcases ha2 with ha2 | ha2 <;> rcases hb2 with hb2 | hb2 <;> simp [ha2, hb2, rot2SO, Fin.ext_iff] <;> omega
    · rw [if_neg hdiv, if_neg (fun h => hdiv (by rw [h]))]
  · simp [ha, hb, show a ≠ b from fun h => hb (h ▸ ha)]
  · simp [ha, show ¬(b.1 = 2 * k) by omega, show a ≠ b from fun h => ha (h.symm ▸ hb)]
  · simp [show b.1 = 2 * k by omega, show a = b from Fin.ext (by omega)]

/-- Concrete all-rank (`k ≥ 1`), `SO(3)` (`k = 1`), and `SO(5)` (`k = 2`) sanity checks:
Haar normalization, separation of `-I_{2k} ⊕ 1` from `1`, `SO(3)` trivial/vector/spin-2 characters
(`1, 3, 5`), and `SO(5)` trivial/vector/adjoint/`Sym²₀` characters (`1, 5, 10, 14`). -/
theorem compact_soOdd_conjugacy_and_density_sanity {k : ℕ} (hk : 1 ≤ k) :
    soOddHaarMeasure k Set.univ = 1 ∧ soOddClassChar k 0 1 = 1 ∧
    ¬ (∃ h : CompactSO (2 * k + 1), h * soOddTorus k (fun _ => Real.pi) * h⁻¹ = 1) ∧
    (∀ g : CompactSO 3, soOddClassChar 1 ![0] g = 1 ∧ soOddClassChar 1 ![1] g = (g.1.1.trace : ℂ)) ∧
    soOddClassChar 1 ![1] 1 = 3 ∧ soOddClassChar 1 ![2] 1 = 5 ∧
    (∀ g : CompactSO 5, soOddClassChar 2 ![0, 0] g = 1 ∧ soOddClassChar 2 ![1, 0] g = (g.1.1.trace : ℂ) ∧
      soOddClassChar 2 ![1, 1] g = ((LinearMap.trace ℝ (soAdjSpace 5) (soAdjGroupRep 5 g) : ℝ) : ℂ)) ∧
    soOddClassChar 2 ![1, 0] 1 = 5 ∧ soOddClassChar 2 ![1, 1] 1 = 10 ∧ soOddClassChar 2 ![2, 0] 1 = 14 := by
  have he1 (m : ℕ) (hm : 1 ≤ m) (θ : Fin m → ℝ) : soOddElemSymm m ⟨0, hm⟩ (soOddTorus m θ) = 1 + ∑ i : Fin m, 2 * (Real.cos (θ i) : ℂ) := by
    rw [soOddElemSymm_eq_nat, soOddElemSymmNat_torus]; unfold soFinsetElemSymm
    rw [Finset.powersetCard_one, Finset.sum_map]; simp only [Function.Embedding.coeFn_mk, Finset.prod_singleton, Fintype.sum_sum_type, Fintype.sum_unique, soOddEigVal, ← Finset.sum_add_distrib, add_comm _ (1 : ℂ)]
    congr 1; exact Finset.sum_congr rfl fun i _ => eSO_add_inv_eq_cos (θ i)
  have he1_tr (m : ℕ) (hm : 1 ≤ m) (g : CompactSO (2 * m + 1)) : soOddElemSymmNat m g 1 = (g.1.1.trace : ℂ) := by
    obtain ⟨h, θ, hh⟩ := soOdd_exists_conj_torus m g
    have htr : (g.1.1.trace : ℂ) = ((soOddTorus m θ).1.1.trace : ℂ) := by
      rw [← hh]; change _ = ((h.1.1 * g.1.1 * h.1.1ᵀ).trace : ℂ)
      rw [Matrix.trace_mul_cycle, orth_T_mul h.1, Matrix.one_mul]
    rw [← soOddElemSymmNat_conj m h g 1, hh, ← soOddElemSymm_eq_nat m ⟨0, hm⟩, he1 m hm θ, htr]
    have ht := soOddTorus_trace m θ; rw [char_soVecGroupRep] at ht; rw [ht]
    congr 1; exact Finset.sum_congr rfl fun i _ => (eSO_add_inv_eq_cos (θ i)).symm
  have hh0 (m : ℕ) (g : CompactSO (2 * m + 1)) : soOddCompleteHomog m g 0 = 1 := by simp [soOddCompleteHomog]
  have hh1 (m : ℕ) (g : CompactSO (2 * m + 1)) : soOddCompleteHomog m g 1 = soOddElemSymmNat m g 1 := by
    unfold soOddCompleteHomog; rw [Fin.sum_univ_one]; simp [hh0]
  have hh2 (m : ℕ) (g : CompactSO (2 * m + 1)) : soOddCompleteHomog m g 2 = soOddElemSymmNat m g 1 ^ 2 - soOddElemSymmNat m g 2 := by
    unfold soOddCompleteHomog; rw [Fin.sum_univ_two]; simp [hh0, hh1]; ring
  have he2_adj (g : CompactSO 5) : soOddElemSymmNat 2 g 2 = ((LinearMap.trace ℝ (soAdjSpace 5) (soAdjGroupRep 5 g) : ℝ) : ℂ) := by
    obtain ⟨h, θ, hh⟩ := soOdd_exists_conj_torus 2 g
    have hadj_conj : LinearMap.trace ℝ (soAdjSpace 5) (soAdjGroupRep 5 (h * g * h⁻¹)) = LinearMap.trace ℝ (soAdjSpace 5) (soAdjGroupRep 5 g) := by
      rw [(soAdjGroupRep 5).map_mul, (soAdjGroupRep 5).map_mul, LinearMap.trace_mul_cycle, ← (soAdjGroupRep 5).map_mul, inv_mul_cancel, (soAdjGroupRep 5).map_one, one_mul]
    rw [← soOddElemSymmNat_conj 2 h g 2, ← hadj_conj, hh, char_soAdjGroupRep, soOddElemSymmNat_torus]
    have htr1 : ((soOddTorus 2 θ).1.1.trace : ℂ) = 1 + 2 * (Real.cos (θ 0) : ℂ) + 2 * (Real.cos (θ 1) : ℂ) := by
      have ht := soOddTorus_trace 2 θ; rw [char_soVecGroupRep] at ht; rw [ht, Fin.sum_univ_two, eSO_add_inv_eq_cos, eSO_add_inv_eq_cos]; ring
    have htr2 : (((soOddTorus 2 θ).1.1 * (soOddTorus 2 θ).1.1).trace : ℂ) = 1 + 2 * (2 * (Real.cos (θ 0) : ℂ) ^ 2 - 1) + 2 * (2 * (Real.cos (θ 1) : ℂ) ^ 2 - 1) := by
      have hm2 : ∀ i : Fin 5, ((soOddTorus 2 θ).1.1 * (soOddTorus 2 θ).1.1) i i = if h : i.1 < 4 then Real.cos (2 * θ ⟨i.1 / 2, by omega⟩) else 1 := fun i => by
        rw [Matrix.mul_apply, Fin.sum_univ_five]; fin_cases i <;>
          simp [soOddTorus_apply, soEvenTorus_apply, rot2SO, Real.cos_two_mul'] <;> ring
      have hreal : ((soOddTorus 2 θ).1.1 * (soOddTorus 2 θ).1.1).trace = 1 + 2 * (2 * Real.cos (θ 0) ^ 2 - 1) + 2 * (2 * Real.cos (θ 1) ^ 2 - 1) := by
        rw [Matrix.trace, Fin.sum_univ_five]; simp only [Matrix.diag_apply, hm2, Real.cos_two_mul]
        norm_num; ring
      rw [hreal]; push_cast; ring
    have he2_val : soFinsetElemSymm (Finset.univ : Finset (SOOddEigIdx 2)) (soOddEigVal 2 θ) 2 =
        2 + 2 * (Real.cos (θ 0) : ℂ) + 2 * (Real.cos (θ 1) : ℂ) + 4 * (Real.cos (θ 0) : ℂ) * (Real.cos (θ 1) : ℂ) := by
      have h2 := soOddElemSymmNat_torus 2 θ 2; rw [← h2]; simp only [soOddElemSymmNat, show 2 ≤ 2 * 2 + 1 by omega, ↓reduceIte]
      have hc : (((soOddTorus 2 θ).1.1.charpoly.coeff 3 : ℝ) : ℂ) = ((soOddTorus 2 θ).1.1.charpoly.map (algebraMap ℝ ℂ)).coeff 3 := by simp [Polynomial.coeff_map]
      let c0 : ℂ := algebraMap ℝ ℂ (2 * Real.cos (θ 0)); let c1 : ℂ := algebraMap ℝ ℂ (2 * Real.cos (θ 1))
      have hcp : (soOddTorus 2 θ).1.1.charpoly.map (algebraMap ℝ ℂ) =
          Polynomial.X ^ 5 + Polynomial.C (-(1 + c0 + c1)) * Polynomial.X ^ 4 + Polynomial.C (2 + c0 + c1 + c0 * c1) * Polynomial.X ^ 3 +
            Polynomial.C (-(2 + c0 + c1 + c0 * c1)) * Polynomial.X ^ 2 + Polynomial.C (1 + c0 + c1) * Polynomial.X + Polynomial.C (-1) := by
        rw [soOddTorus_charpoly, Fin.prod_univ_two]
        simp only [Polynomial.map_mul, Polynomial.map_sub, Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_C, Polynomial.map_one]
        simp only [c0, c1, map_add, map_mul, map_neg, map_one, map_ofNat]; ring
      have hc0 : c0 = 2 * (Real.cos (θ 0) : ℂ) := by simp [c0]
      have hc1 : c1 = 2 * (Real.cos (θ 1) : ℂ) := by simp [c1]
      rw [hc, hcp]; simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, Polynomial.coeff_C]
      norm_num [hc0, hc1]; ring
    rw [he2_val, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_ofNat, htr1, htr2]; ring
  have h1vec (g : CompactSO 3) : soOddClassChar 1 ![1] g = (g.1.1.trace : ℂ) := by
    simp only [soOddClassChar, Matrix.det_fin_one, Matrix.of_apply, Fin.val_zero, Matrix.cons_val_zero, Nat.cast_one, Nat.cast_zero, sub_zero, add_zero, soOddCompleteHomogInt]
    norm_num; simp only [hh1]; exact he1_tr 1 (by omega) g
  have h2vec (g : CompactSO 5) : soOddClassChar 2 ![1, 0] g = (g.1.1.trace : ℂ) := by
    simp only [soOddClassChar, Matrix.det_fin_two, Matrix.of_apply, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, Nat.cast_zero, soOddCompleteHomogInt]
    norm_num; simp only [hh0, hh1, mul_one]; exact he1_tr 2 (by omega) g
  have h2adj (g : CompactSO 5) : soOddClassChar 2 ![1, 1] g = ((LinearMap.trace ℝ (soAdjSpace 5) (soAdjGroupRep 5 g) : ℝ) : ℂ) := by
    rw [← he2_adj g]
    simp only [soOddClassChar, Matrix.det_fin_two, Matrix.of_apply, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_one, Nat.cast_zero, soOddCompleteHomogInt]
    norm_num; simp only [show (2 : ℤ).toNat = 2 by decide, hh0, hh1, hh2]; ring
  have htr1 (n : ℕ) : ((1 : CompactSO n).1.1.trace : ℂ) = (n : ℂ) := by
    change (((1 : Matrix (Fin n) (Fin n) ℝ).trace : ℝ) : ℂ) = _; simp
  refine ⟨measure_univ, soOddClassChar_zero k 1, ?_,
    fun g => ⟨by convert soOddClassChar_zero 1 g using 2; ext i; fin_cases i; rfl, h1vec g⟩,
    by rw [h1vec 1, htr1 3]; norm_num, ?_,
    fun g => ⟨by convert soOddClassChar_zero 2 g using 2; ext i; fin_cases i <;> rfl, h2vec g, h2adj g⟩,
    by rw [h2vec 1, htr1 5]; norm_num, by rw [h2adj 1, char_soAdjGroupRep]; change (((((1 : Matrix (Fin 5) (Fin 5) ℝ).trace) ^ 2 - ((1 : Matrix (Fin 5) (Fin 5) ℝ) * 1).trace) / 2 : ℝ) : ℂ) = 10; simp; norm_num, ?_⟩
  · rw [soOdd_conj_iff_charpoly_eq]; intro hcp
    have h0 : soOddElemSymm k ⟨0, hk⟩ (soOddTorus k (fun _ => Real.pi)) = soOddElemSymm k ⟨0, hk⟩ (soOddTorus k 0) := by
      rw [soOddTorus_zero_eq_one]; simp [soOddElemSymm, hcp]
    rw [he1 k hk, he1 k hk] at h0; simp only [Real.cos_pi, Pi.zero_apply, Real.cos_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h0
    push_cast at h0
    have hk0 : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact absurd (mul_left_cancel₀ hk0 (by linear_combination h0 : (k : ℂ) * (-2) = (k : ℂ) * 2)) (by norm_num)
  · have he1_3 : soOddElemSymmNat 1 1 1 = 3 := by rw [he1_tr 1 (by omega) 1, htr1 3]; norm_num
    have he2_3 : soOddElemSymmNat 1 1 2 = 3 := by simpa [he1_3] using soOddElemSymmNat_palin 1 1 1 (by omega)
    simp only [soOddClassChar, Matrix.det_fin_one, Matrix.of_apply, Fin.val_zero, Matrix.cons_val_zero, Nat.cast_ofNat, Nat.cast_zero, soOddCompleteHomogInt]
    norm_num; simp only [show (2 : ℤ).toNat = 2 by decide, hh0, hh2, he1_3, he2_3]; norm_num
  · have he1_5 : soOddElemSymmNat 2 1 1 = 5 := by rw [he1_tr 2 (by omega) 1, htr1 5]; norm_num
    have he2_5 : soOddElemSymmNat 2 1 2 = 10 := by rw [he2_adj 1, char_soAdjGroupRep]; change (((((1 : Matrix (Fin 5) (Fin 5) ℝ).trace) ^ 2 - ((1 : Matrix (Fin 5) (Fin 5) ℝ) * 1).trace) / 2 : ℝ) : ℂ) = 10; simp; norm_num
    simp only [soOddClassChar, Matrix.det_fin_two, Matrix.of_apply, Fin.val_zero, Fin.val_one, Matrix.cons_val_zero, Matrix.cons_val_one, Nat.cast_ofNat, Nat.cast_zero, soOddCompleteHomogInt]
    norm_num; simp only [show (2 : ℤ).toNat = 2 by decide, hh0, hh2, he1_5, he2_5]; norm_num

/-- Master summary theorem for all-rank compact `SO(2k + 1)` Haar measure uniqueness, maximal-torus
conjugacy, `W(B_k)` Weyl conjugators, characteristic-polynomial conjugacy separation, real elementary
symmetric functions, Jacobi–Trudi Weyl numerator identity, and Stone–Weierstrass uniform character density. -/
theorem compact_soOdd_conjugacy_and_density_master (k : ℕ) :
    (∀ μ : Measure (CompactSO (2 * k + 1)), [Measure.IsHaarMeasure μ] → [IsProbabilityMeasure μ] → μ = soOddHaarMeasure k) ∧
    (∀ g : CompactSO (2 * k + 1), ∃ (h : CompactSO (2 * k + 1)) (θ : Fin k → ℝ), h * g * h⁻¹ = soOddTorus k θ) ∧
    (∀ (w : SignedPerm k) (θ : Fin k → ℝ), soOddWeylConj k w * soOddTorus k θ * (soOddWeylConj k w)⁻¹ = soOddTorus k (fun i => if w.2 i then -(θ (w.1 i)) else θ (w.1 i))) ∧
    (∀ g₁ g₂ : CompactSO (2 * k + 1), (∃ h : CompactSO (2 * k + 1), h * g₁ * h⁻¹ = g₂) ↔ g₁.1.1.charpoly = g₂.1.1.charpoly) ∧
    (∀ (r : Fin k) (g : CompactSO (2 * k + 1)), star (soOddElemSymm k r g) = soOddElemSymm k r g) ∧
    (∀ (lam : Fin k → ℕ) (θ : Fin k → ℝ), soOddWeylDenom k θ * soOddClassChar k lam (soOddTorus k θ) = soOddWeylAlt k (fun i => lam i + soOddRhoWeight k i) θ) ∧
    (∀ (f : CompactSO (2 * k + 1) → ℂ), Continuous f → (∀ g h, f (h * g * h⁻¹) = f g) → ∀ {ε : ℝ}, 0 < ε →
      ∃ (S : Finset {lam : Fin k → ℕ // Antitone lam}) (c : {lam : Fin k → ℕ // Antitone lam} → ℂ),
        ∀ g : CompactSO (2 * k + 1), ‖f g - ∑ lam ∈ S, c lam * soOddClassChar k lam.1 g‖ < ε) :=
  ⟨fun μ _ _ => soOddHaarMeasure_unique k μ, soOdd_exists_conj_torus k, soOddWeylConj_conj k,
   soOdd_conj_iff_charpoly_eq k, soOddElemSymm_star k, soOddWeylDenom_mul_soOddClassChar k,
   fun f hcont hclass {_} hε => soOdd_class_function_uniform_approx_by_chars k f hcont hclass hε⟩

end
end EverythingIsALie.CompactLie