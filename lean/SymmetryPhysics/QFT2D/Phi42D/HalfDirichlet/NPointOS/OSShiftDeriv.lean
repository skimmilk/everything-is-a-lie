/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.OSDerivBase

/-!
# Fréchet Differentiability of Positive-Time Monomial Families in `DirHDOSHilbertC`

Proves a unified position-indexed Hilbert-space differentiation theorem for `dirHDOSMkCLin` using
the `E0'` linear growth bound (`mkCLin_slot_linComb_norm_le`) and derives:

1. `dirHDOSMkCLin_hasDerivAt_ofFn`: general `HasDerivAt` for any `n`-tuple family
   `s ↦ dirHDOSMkCLin (single (List.ofFn (F s)) 1)` with quantitative `supNorm` derivative bounds.
2. `dirHDOSMkCLin_hasDerivAt_timeShift`: `d/dt dirHDOSMkCLin (P.timeShift t) = -dirHDOSMkCLin (P.deriv1.timeShift t)`
   at every `t > 0`.
3. `dirHDOSMkCLin_hasDerivAt_spaceShift`: `d/da dirHDOSMkCLin (P.spaceShift a) = -dirHDOSMkCLin (P.deriv2.spaceShift a)`
   at every `a ∈ ℝ`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

instance instNormedSpaceRealHilbertComplexification
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] :
    NormedSpace ℝ (HilbertComplexification H) where
  norm_smul_le r x := by
    rw [← algebraMap_smul ℂ r x, norm_smul, Complex.coe_algebraMap, Complex.norm_real]

private lemma real_smul_eq_complex_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (r : ℝ) (x : HilbertComplexification H) : r • x = (r : ℂ) • x := by
  rw [← algebraMap_smul ℂ r x, Complex.coe_algebraMap]

lemma testFnR2_exists_supportedIn (f : TestFnR2) : ∃ R : ℕ, f.SupportedIn R := by
  obtain ⟨r, hr⟩ := f.hasCompactSupport.isBounded.subset_closedBall (0 : ℝ × ℝ)
  refine ⟨Nat.ceil (max r 0) + 1, fun x hx => ?_⟩
  by_contra hne
  have hmem : x ∈ Metric.closedBall (0 : ℝ × ℝ) r := hr (subset_tsupport _ hne)
  rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs] at hmem
  have h1 : |x.1| ≤ r := (le_max_left _ _).trans hmem
  have h2 : |x.2| ≤ r := (le_max_right _ _).trans hmem
  have hr_le : r ≤ (Nat.ceil (max r 0) : ℝ) := (le_max_left r 0).trans (Nat.le_ceil _)
  have hcast : ((Nat.ceil (max r 0) + 1 : ℕ) : ℝ) = (Nat.ceil (max r 0) : ℝ) + 1 := by push_cast; rfl
  rcases hx with h | h | h | h
  · linarith [(abs_le.mp h1).1]
  · linarith [(abs_le.mp h1).2]
  · linarith [(abs_le.mp h2).1]
  · linarith [(abs_le.mp h2).2]

lemma exists_list_supportedIn (l : List PosTestFnR2) :
    ∃ R₀ : ℕ, 1 ≤ R₀ ∧ ∀ f ∈ l, f.fn.SupportedIn R₀ := by
  choose rf hrf using fun f : PosTestFnR2 => testFnR2_exists_supportedIn f.fn
  have hle_fold : ∀ (L : List PosTestFnR2) (f : PosTestFnR2),
      f ∈ L → rf f ≤ L.foldr (fun g acc => max (rf g) acc) 0 := by
    intro L; induction L with
    | nil => intro _ hf; simp at hf
    | cons a tl ih =>
      intro f hf
      rcases List.mem_cons.mp hf with rfl | htl
      · exact le_max_left _ _
      · exact (ih f htl).trans (le_max_right _ _)
  refine ⟨max 1 (l.foldr (fun f acc => max (rf f) acc) 0), le_max_left _ _, fun f hf x hx => hrf f x ?_⟩
  have hle' : (rf f : ℝ) ≤ (max 1 (l.foldr (fun g acc => max (rf g) acc) 0) : ℕ) := by
    exact_mod_cast (hle_fold l f hf).trans (le_max_right _ _)
  rcases hx with h | h | h | h
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · exact Or.inr (Or.inr (Or.inr (by linarith)))

lemma supportedIn_translate_box {f : TestFnR2} {R₀ : ℕ} (hf : f.SupportedIn R₀)
    {a : ℝ × ℝ} {B : ℕ} (ha1 : |a.1| ≤ B) (ha2 : |a.2| ≤ B) :
    (f.translate a).SupportedIn (R₀ + B) := fun x hx => by
  apply hf
  have hcast : ((R₀ + B : ℕ) : ℝ) = (R₀ : ℝ) + (B : ℝ) := by push_cast; rfl
  rcases hx with h | h | h | h
  · exact Or.inl (by linarith [(abs_le.mp ha1).1])
  · exact Or.inr (Or.inl (by linarith [(abs_le.mp ha1).2]))
  · exact Or.inr (Or.inr (Or.inl (by linarith [(abs_le.mp ha2).1])))
  · exact Or.inr (Or.inr (Or.inr (by linarith [(abs_le.mp ha2).2])))

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

/-- **Unified Position-Indexed Hilbert-Space Differentiation Lemma:**
if `F : ℝ → Fin n → PosTestFnR2` has quantitative `supNorm` Lipschitz and difference-quotient
bounds around `s₀` with common support box `[-R, R]²` and derivative `G : Fin n → PosTestFnR2`
(scaled by `c_i : ℝ`, allowing `c_i = 0` for fixed slots), then
`s ↦ dirHDOSMkCLin (single (List.ofFn (F s)) 1)` is differentiable at `s₀` with derivative
`∑ j : Fin n, (c_j : ℂ) • dirHDOSMkCLin (single ((List.ofFn (F s₀)).set j (G j)) 1)`. -/
theorem dirHDOSMkCLin_hasDerivAt_ofFn {n R : ℕ} (hR : 1 ≤ R) {s₀ δ : ℝ} (hδ : 0 < δ)
    (F : ℝ → Fin n → PosTestFnR2) (G : Fin n → PosTestFnR2) (c : Fin n → ℝ)
    (M B1 B2 : Fin n → ℝ)
    (hsuppF : ∀ h : ℝ, |h| < δ → ∀ i : Fin n, (F (s₀ + h) i).fn.SupportedIn R)
    (hsuppG : ∀ i : Fin n, (G i).fn.SupportedIn R)
    (hM_F : ∀ h : ℝ, |h| < δ → ∀ i : Fin n, (F (s₀ + h) i).fn.supNorm ≤ M i)
    (hM_G : ∀ i : Fin n, (G i).fn.supNorm ≤ M i)
    (hM_ge : ∀ i : Fin n, 1 ≤ M i)
    (hB1_nn : ∀ i : Fin n, 0 ≤ B1 i)
    (hB2_nn : ∀ i : Fin n, 0 ≤ B2 i)
    (hLip : ∀ h : ℝ, |h| < δ → ∀ i : Fin n,
      ((F (s₀ + h) i).fn - (F s₀ i).fn).supNorm ≤ |h| * B1 i)
    (hDQ : ∀ h : ℝ, |h| < δ → h ≠ 0 → ∀ i : Fin n,
      ((h⁻¹) • ((F (s₀ + h) i).fn - (F s₀ i).fn) - (c i) • (G i).fn).supNorm ≤ |h| * B2 i) :
    HasDerivAt (fun s : ℝ => dirHDOSMkCLin hm hlam (Finsupp.single (List.ofFn (F s)) 1))
      (∑ j : Fin n, (c j : ℂ) • dirHDOSMkCLin hm hlam
        (Finsupp.single ((List.ofFn (F s₀)).set j.1 (G j)) 1)) s₀ := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  obtain ⟨A, hA, hE0⟩ := mkCLin_slot_linComb_norm_le hm hlam hR n
  let C₀ : ℝ := Real.sqrt (((2 * n).factorial : ℝ) * A ^ (2 * n))
  let Pmax : ℝ := ∏ i : Fin n, M i
  let S2 : ℝ := ∑ j : Fin n, (B2 j + |c j| * ∑ i : Fin n, B1 i)
  have hPmax_nn : 0 ≤ Pmax := Finset.prod_nonneg fun i _ => by linarith [hM_ge i]
  have hbound : ∀ᶠ h in 𝓝[≠] (0 : ℝ),
      ‖h⁻¹ • (dirHDOSMkCLin hm hlam (Finsupp.single (List.ofFn (F (s₀ + h))) 1) -
          dirHDOSMkCLin hm hlam (Finsupp.single (List.ofFn (F s₀)) 1)) -
        ∑ j : Fin n, (c j : ℂ) • dirHDOSMkCLin hm hlam
          (Finsupp.single ((List.ofFn (F s₀)).set j.1 (G j)) 1)‖ ≤
      (C₀ * Pmax * S2) * |h| := by
    filter_upwards [nhdsWithin_le_nhds (Metric.ball_mem_nhds 0 hδ), self_mem_nhdsWithin] with h hh hne
    have habs : |h| < δ := by simpa [Metric.mem_ball, Real.dist_eq] using hh
    have h0abs : |(0 : ℝ)| < δ := by simpa using hδ
    let hyb (k : ℕ) : List PosTestFnR2 :=
      List.ofFn fun i : Fin n => if i.1 < k then F (s₀ + h) i else F s₀ i
    have hhyb_len (k : ℕ) : (hyb k).length = n := List.length_ofFn
    have hhyb0 : hyb 0 = List.ofFn (F s₀) := by
      refine List.ext_get (by simp [hyb]) fun i h1 h2 => by simp [hyb]
    have hhybN : hyb n = List.ofFn (F (s₀ + h)) := by
      refine List.ext_get (by simp [hyb]) fun i h1 h2 => by simp [hyb]
    have htele : dirHDOSMkCLin hm hlam (Finsupp.single (hyb n) 1) -
        dirHDOSMkCLin hm hlam (Finsupp.single (hyb 0) 1) =
        ∑ j : Fin n,
          (dirHDOSMkCLin hm hlam (Finsupp.single (hyb (j.1 + 1)) 1) -
            dirHDOSMkCLin hm hlam (Finsupp.single (hyb j.1) 1)) := by
      rw [Fin.sum_univ_eq_sum_range (fun k => dirHDOSMkCLin hm hlam (Finsupp.single (hyb (k + 1)) 1) -
        dirHDOSMkCLin hm hlam (Finsupp.single (hyb k) 1))]
      exact (Finset.sum_range_sub (fun k => dirHDOSMkCLin hm hlam (Finsupp.single (hyb k) 1)) n).symm
    rw [← hhybN, ← hhyb0, htele, Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have hS2_eq : (C₀ * Pmax * S2) * |h| = ∑ j : Fin n,
        C₀ * Pmax * (B2 j + |c j| * ∑ i : Fin n, B1 i) * |h| := by
      dsimp only [S2]; rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
    rw [hS2_eq]
    refine Finset.sum_le_sum fun j _ => ?_
    let d_hyb : List PosTestFnR2 := (hyb j.1).set j.1 (G j)
    have hsplit : h⁻¹ • (dirHDOSMkCLin hm hlam (Finsupp.single (hyb (j.1 + 1)) 1) -
          dirHDOSMkCLin hm hlam (Finsupp.single (hyb j.1) 1)) -
        (c j : ℂ) • dirHDOSMkCLin hm hlam (Finsupp.single ((hyb 0).set j.1 (G j)) 1) =
        (h⁻¹ • (dirHDOSMkCLin hm hlam (Finsupp.single (hyb (j.1 + 1)) 1) -
            dirHDOSMkCLin hm hlam (Finsupp.single (hyb j.1) 1)) -
          (c j : ℂ) • dirHDOSMkCLin hm hlam (Finsupp.single d_hyb 1)) +
        (c j : ℂ) • (dirHDOSMkCLin hm hlam (Finsupp.single d_hyb 1) -
          dirHDOSMkCLin hm hlam (Finsupp.single ((hyb 0).set j.1 (G j)) 1)) := by
      rw [smul_sub ((c j : ℂ))]; abel
    rw [hsplit]
    have hprod_le_Pmax (L : List PosTestFnR2) (hLlen : L.length = n)
        (hLbd : ∀ i : Fin L.length, (L.get i).fn.supNorm ≤ M (i.cast hLlen))
        (idx : Fin L.length) :
        (∏ i ∈ Finset.univ.erase idx, (L.get i).fn.supNorm) ≤ Pmax := by
      have h1 : (∏ i ∈ Finset.univ.erase idx, (L.get i).fn.supNorm) ≤
          ∏ i ∈ Finset.univ.erase idx, M (i.cast hLlen) :=
        Finset.prod_le_prod (fun _ _ => TestFnR2.supNorm_nonneg _) fun i _ => hLbd i
      have h2 : (∏ i ∈ Finset.univ.erase idx, M (i.cast hLlen)) ≤ ∏ i : Fin L.length, M (i.cast hLlen) := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ idx)]
        exact le_mul_of_one_le_left (Finset.prod_nonneg fun i _ => by linarith [hM_ge (i.cast hLlen)])
          (hM_ge (idx.cast hLlen))
      have h3 : (∏ i : Fin L.length, M (i.cast hLlen)) = Pmax := by cases hLlen; rfl
      exact h1.trans (h2.trans_eq h3)
    have hpart1 : ‖h⁻¹ • (dirHDOSMkCLin hm hlam (Finsupp.single (hyb (j.1 + 1)) 1) -
          dirHDOSMkCLin hm hlam (Finsupp.single (hyb j.1) 1)) -
        (c j : ℂ) • dirHDOSMkCLin hm hlam (Finsupp.single d_hyb 1)‖ ≤
        C₀ * Pmax * B2 j * |h| := by
      have hset1 : (hyb j.1).set j.1 (F (s₀ + h) j) = hyb (j.1 + 1) := by
        refine List.ext_get (by simp [hyb]) fun i h1 h2 => ?_
        by_cases hij : i = j.1
        · subst hij; simp [hyb]
        · simp only [List.get_eq_getElem, List.getElem_set_ne (Ne.symm hij), hyb, List.getElem_ofFn]
          have : (i < j.1) ↔ (i < j.1 + 1) := by omega
          simp [this]
      have hset2 : (hyb j.1).set j.1 (F s₀ j) = hyb j.1 := by
        refine List.ext_get (by simp [hyb]) fun i h1 h2 => ?_
        by_cases hij : i = j.1
        · subst hij; simp [hyb]
        · simp [List.get_eq_getElem, List.getElem_set_ne (Ne.symm hij)]
      have hvec : h⁻¹ • (dirHDOSMkCLin hm hlam (Finsupp.single (hyb (j.1 + 1)) 1) -
            dirHDOSMkCLin hm hlam (Finsupp.single (hyb j.1) 1)) -
          (c j : ℂ) • dirHDOSMkCLin hm hlam (Finsupp.single d_hyb 1) =
          ((h⁻¹ : ℝ) : ℂ) • dirHDOSMkCLin hm hlam (Finsupp.single ((hyb j.1).set j.1 (F (s₀ + h) j)) 1) +
          ((-h⁻¹ : ℝ) : ℂ) • dirHDOSMkCLin hm hlam (Finsupp.single ((hyb j.1).set j.1 (F s₀ j)) 1) +
          ((-c j : ℝ) : ℂ) • dirHDOSMkCLin hm hlam (Finsupp.single ((hyb j.1).set j.1 (G j)) 1) := by
        rw [hset1, hset2, real_smul_eq_complex_smul, Complex.ofReal_neg, Complex.ofReal_neg,
          smul_sub, neg_smul, neg_smul]; abel
      rw [hvec]
      have hkj : j.1 < (hyb j.1).length := by rw [hhyb_len]; exact j.2
      have hbd := hE0 (hyb j.1) (hhyb_len j.1) j.1 hkj h⁻¹ (-h⁻¹) (-c j)
        (F (s₀ + h) j) (F s₀ j) (G j)
        (fun i _ => by
          simp only [hyb, List.get_eq_getElem, List.getElem_ofFn]; split_ifs
          · exact hsuppF h habs _
          · simpa using hsuppF 0 h0abs _)
        (fun x hx => by
          change h⁻¹ * (F (s₀ + h) j).fn.toFun x + (-h⁻¹) * (F s₀ j).fn.toFun x + (-c j) * (G j).fn.toFun x = 0
          rw [hsuppF h habs j x hx, (by simpa using hsuppF 0 h0abs j x hx : (F s₀ j).fn.toFun x = 0),
            hsuppG j x hx]; ring)
      have hcomb_eq : h⁻¹ • (F (s₀ + h) j).fn + (-h⁻¹) • (F s₀ j).fn + (-c j) • (G j).fn =
          h⁻¹ • ((F (s₀ + h) j).fn - (F s₀ j).fn) - (c j) • (G j).fn := by
        ext x; change h⁻¹ * _ + (-h⁻¹) * _ + (-c j) * _ = h⁻¹ * (_ - _) - c j * _; ring
      rw [hcomb_eq] at hbd
      have hpl := hprod_le_Pmax (hyb j.1) (hhyb_len j.1) (fun i => by
        simp only [hyb, List.get_eq_getElem, List.getElem_ofFn]; split_ifs
        · exact hM_F h habs (i.cast (hhyb_len j.1))
        · have h0 := hM_F 0 h0abs (i.cast (hhyb_len j.1)); simpa [Fin.cast] using h0) ⟨j.1, hkj⟩
      calc _ ≤ C₀ * Pmax * (|h| * B2 j) :=
            hbd.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpl (Real.sqrt_nonneg _))
              (hDQ h habs hne j) (TestFnR2.supNorm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hPmax_nn))
        _ = C₀ * Pmax * B2 j * |h| := by ring
    have hpart2 : ‖(c j : ℂ) • (dirHDOSMkCLin hm hlam (Finsupp.single d_hyb 1) -
          dirHDOSMkCLin hm hlam (Finsupp.single ((hyb 0).set j.1 (G j)) 1))‖ ≤
        C₀ * Pmax * (|c j| * ∑ i : Fin n, B1 i) * |h| := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
      let sub_hyb (r : ℕ) : List PosTestFnR2 := (hyb r).set j.1 (G j)
      have htele2 : dirHDOSMkCLin hm hlam (Finsupp.single (sub_hyb j.1) 1) -
          dirHDOSMkCLin hm hlam (Finsupp.single (sub_hyb 0) 1) =
          ∑ r ∈ Finset.range j.1,
            (dirHDOSMkCLin hm hlam (Finsupp.single (sub_hyb (r + 1)) 1) -
              dirHDOSMkCLin hm hlam (Finsupp.single (sub_hyb r) 1)) :=
        (Finset.sum_range_sub (fun r => dirHDOSMkCLin hm hlam (Finsupp.single (sub_hyb r) 1)) j.1).symm
      change |c j| * ‖dirHDOSMkCLin hm hlam (Finsupp.single (sub_hyb j.1) 1) -
          dirHDOSMkCLin hm hlam (Finsupp.single (sub_hyb 0) 1)‖ ≤ _
      rw [htele2]
      have hsum_bd : ‖∑ r ∈ Finset.range j.1,
          (dirHDOSMkCLin hm hlam (Finsupp.single (sub_hyb (r + 1)) 1) -
            dirHDOSMkCLin hm hlam (Finsupp.single (sub_hyb r) 1))‖ ≤
          C₀ * Pmax * (∑ i : Fin n, B1 i) * |h| := by
        refine (norm_sum_le _ _).trans ?_
        have hstep (r : ℕ) (hr : r < j.1) :
            ‖dirHDOSMkCLin hm hlam (Finsupp.single (sub_hyb (r + 1)) 1) -
              dirHDOSMkCLin hm hlam (Finsupp.single (sub_hyb r) 1)‖ ≤
            C₀ * Pmax * B1 ⟨r, hr.trans j.2⟩ * |h| := by
          have hr_lt : r < n := hr.trans j.2
          have hkr : r < (sub_hyb r).length := by simp [sub_hyb, hhyb_len, hr_lt]
          have hs1 : (sub_hyb r).set r (F (s₀ + h) ⟨r, hr_lt⟩) = sub_hyb (r + 1) := by
            refine List.ext_get (by simp [sub_hyb, hyb]) fun i h1 h2 => ?_
            by_cases hir : i = r
            · subst hir; simp [sub_hyb, hyb, Ne.symm hr.ne]
            · simp only [List.get_eq_getElem, List.getElem_set_ne (Ne.symm hir), sub_hyb]
              by_cases hij : i = j.1
              · subst hij; simp
              · simp only [List.getElem_set_ne (Ne.symm hij), hyb, List.getElem_ofFn]
                have : (i < r) ↔ (i < r + 1) := by omega
                simp [this]
          have hs2 : (sub_hyb r).set r (F s₀ ⟨r, hr_lt⟩) = sub_hyb r := by
            refine List.ext_get (by simp [sub_hyb, hyb]) fun i h1 h2 => ?_
            by_cases hir : i = r
            · subst hir; simp [sub_hyb, hyb, Ne.symm hr.ne]
            · simp [List.get_eq_getElem, List.getElem_set_ne (Ne.symm hir)]
          have hvec : dirHDOSMkCLin hm hlam (Finsupp.single (sub_hyb (r + 1)) 1) -
              dirHDOSMkCLin hm hlam (Finsupp.single (sub_hyb r) 1) =
              ((1 : ℝ) : ℂ) • dirHDOSMkCLin hm hlam (Finsupp.single ((sub_hyb r).set r (F (s₀ + h) ⟨r, hr_lt⟩)) 1) +
              ((-1 : ℝ) : ℂ) • dirHDOSMkCLin hm hlam (Finsupp.single ((sub_hyb r).set r (F s₀ ⟨r, hr_lt⟩)) 1) +
              ((0 : ℝ) : ℂ) • dirHDOSMkCLin hm hlam (Finsupp.single ((sub_hyb r).set r (F s₀ ⟨r, hr_lt⟩)) 1) := by
            rw [hs1, hs2]; simp [sub_eq_add_neg]
          rw [hvec]
          have hbd := hE0 (sub_hyb r) (by simp [sub_hyb, hhyb_len]) r hkr 1 (-1) 0
            (F (s₀ + h) ⟨r, hr_lt⟩) (F s₀ ⟨r, hr_lt⟩) (F s₀ ⟨r, hr_lt⟩)
            (fun i _ => by
              simp only [sub_hyb, List.get_eq_getElem]
              by_cases hij : i.1 = j.1
              · simp only [hij, List.getElem_set_self]; exact hsuppG j
              · simp only [List.getElem_set_ne (Ne.symm hij), hyb, List.getElem_ofFn]; split_ifs
                · exact hsuppF h habs _
                · simpa using hsuppF 0 h0abs _)
            (fun x hx => by
              change 1 * (F (s₀ + h) ⟨r, hr_lt⟩).fn.toFun x + (-1) * (F s₀ ⟨r, hr_lt⟩).fn.toFun x + 0 * _ = 0
              rw [hsuppF h habs _ x hx, (by simpa using hsuppF 0 h0abs ⟨r, hr_lt⟩ x hx : (F s₀ ⟨r, hr_lt⟩).fn.toFun x = 0)]; ring)
          have hcomb : (1 : ℝ) • (F (s₀ + h) ⟨r, hr_lt⟩).fn + (-1 : ℝ) • (F s₀ ⟨r, hr_lt⟩).fn +
              (0 : ℝ) • (F s₀ ⟨r, hr_lt⟩).fn = (F (s₀ + h) ⟨r, hr_lt⟩).fn - (F s₀ ⟨r, hr_lt⟩).fn := by
            ext x; change 1 * _ + (-1) * _ + 0 * _ = _ - _; ring
          rw [hcomb] at hbd
          have hpl := hprod_le_Pmax (sub_hyb r) (by simp [sub_hyb, hhyb_len]) (fun i => by
            simp only [sub_hyb, List.get_eq_getElem]
            by_cases hij : i.1 = j.1
            · simp only [hij, List.getElem_set_self]
              have heq_idx : i.cast (by simp [sub_hyb, hhyb_len]) = j := Fin.ext hij
              rw [heq_idx]; exact hM_G j
            · simp only [List.getElem_set_ne (Ne.symm hij), hyb, List.getElem_ofFn]; split_ifs
              · exact hM_F h habs (i.cast (by simp [sub_hyb, hhyb_len]))
              · have h0 := hM_F 0 h0abs (i.cast (by simp [sub_hyb, hhyb_len])); simpa [Fin.cast] using h0) ⟨r, hkr⟩
          calc _ ≤ C₀ * Pmax * (|h| * B1 ⟨r, hr_lt⟩) :=
                hbd.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpl (Real.sqrt_nonneg _))
                  (hLip h habs _) (TestFnR2.supNorm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hPmax_nn))
            _ = C₀ * Pmax * B1 ⟨r, hr_lt⟩ * |h| := by ring
        calc ∑ r ∈ Finset.range j.1, ‖dirHDOSMkCLin hm hlam (Finsupp.single (sub_hyb (r + 1)) 1) -
                dirHDOSMkCLin hm hlam (Finsupp.single (sub_hyb r) 1)‖
            ≤ ∑ r ∈ Finset.range j.1, (if hr : r < n then C₀ * Pmax * B1 ⟨r, hr⟩ * |h| else 0) :=
              Finset.sum_le_sum fun r hr => by
                have hlt : r < j.1 := Finset.mem_range.mp hr
                rw [dif_pos (hlt.trans j.2)]; exact hstep r hlt
          _ ≤ ∑ r ∈ Finset.range n, (if hr : r < n then C₀ * Pmax * B1 ⟨r, hr⟩ * |h| else 0) :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono j.2.le) fun r _ _ => by
                split_ifs with hr
                · exact mul_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) hPmax_nn) (hB1_nn _)) (abs_nonneg _)
                · exact le_rfl
          _ = C₀ * Pmax * (∑ i : Fin n, B1 i) * |h| := by
              have hsum_eq : (∑ i : Fin n, B1 i) = ∑ r ∈ Finset.range n, if hr : r < n then B1 ⟨r, hr⟩ else 0 := by
                have h1 : (∑ i : Fin n, B1 i) = ∑ i : Fin n, (if hr : i.1 < n then B1 ⟨i.1, hr⟩ else 0) :=
                  Finset.sum_congr rfl fun i _ => by simp [i.2]
                rw [h1, Fin.sum_univ_eq_sum_range (fun r => if hr : r < n then B1 ⟨r, hr⟩ else 0)]
              rw [hsum_eq, Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun r hr => by simp [Finset.mem_range.mp hr]
      calc |c j| * _ ≤ |c j| * (C₀ * Pmax * (∑ i : Fin n, B1 i) * |h|) :=
            mul_le_mul_of_nonneg_left hsum_bd (abs_nonneg _)
        _ = C₀ * Pmax * (|c j| * ∑ i : Fin n, B1 i) * |h| := by ring
    calc _ ≤ ‖_‖ + ‖_‖ := norm_add_le _ _
      _ ≤ C₀ * Pmax * B2 j * |h| + C₀ * Pmax * (|c j| * ∑ i : Fin n, B1 i) * |h| := add_le_add hpart1 hpart2
      _ = C₀ * Pmax * (B2 j + |c j| * ∑ i : Fin n, B1 i) * |h| := by ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have h0 : Tendsto (fun h : ℝ => (C₀ * Pmax * S2) * |h|) (𝓝[≠] 0) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (continuous_abs.tendsto (0 : ℝ))).const_mul (C₀ * Pmax * S2)
  exact squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) hbound h0

/-- **Hilbert-Space Differentiability of Positive-Time Shifts:**
for every `P : CPosPolyR2` and `t₀ > 0`, `t ↦ dirHDOSMkCLin (P.timeShift t)` has derivative
`-dirHDOSMkCLin (P.deriv1.timeShift t₀)` at `t₀`. -/
theorem dirHDOSMkCLin_hasDerivAt_timeShift (P : CPosPolyR2) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    HasDerivAt (fun t : ℝ =>
      if h : 0 ≤ t then dirHDOSMkCLin hm hlam (CPosPolyR2.timeShift t h P) else 0)
      (-dirHDOSMkCLin hm hlam (CPosPolyR2.timeShift t₀ ht₀.le (CPosPolyR2.deriv1 P))) t₀ := by
  refine Finsupp.induction_linear P ?_ ?_ fun l c => ?_
  · simpa using hasDerivAt_const t₀ (0 : DirHDOSHilbertC m hm lam hlam _)
  · intro P₁ P₂ h1 h2
    have heq : (fun t : ℝ => if h : 0 ≤ t then dirHDOSMkCLin hm hlam (CPosPolyR2.timeShift t h (P₁ + P₂)) else 0) =
        fun t => (if h : 0 ≤ t then dirHDOSMkCLin hm hlam (CPosPolyR2.timeShift t h P₁) else 0) +
          (if h : 0 ≤ t then dirHDOSMkCLin hm hlam (CPosPolyR2.timeShift t h P₂) else 0) :=
      funext fun t => by split_ifs <;> simp [map_add]
    rw [heq]; exact (h1.add h2).congr_deriv (by simp only [map_add]; abel)
  · obtain ⟨R₀, hR₀1, hR₀⟩ := exists_list_supportedIn l
    let B : ℕ := Nat.ceil (|t₀| + 2)
    let δ : ℝ := min 1 t₀
    have hδ : 0 < δ := lt_min zero_lt_one ht₀
    let F : ℝ → Fin l.length → PosTestFnR2 := fun t i =>
      (l.get i).translateTime (max t 0) (le_max_right t 0)
    let G : Fin l.length → PosTestFnR2 := fun i => (l.get i).partial1.translateTime t₀ ht₀.le
    have hD := dirHDOSMkCLin_hasDerivAt_ofFn hm hlam (R := R₀ + B) (by omega) (s₀ := t₀) hδ F G (fun _ => -1)
      (fun i => (l.get i).fn.supNorm + (l.get i).fn.partial1.supNorm + 1)
      (fun i => (l.get i).fn.partial1.supNorm)
      (fun i => (l.get i).fn.partial1.partial1.supNorm)
      (fun h hh i => by
        have hth : 0 ≤ t₀ + h := by linarith [(abs_lt.mp hh).1, min_le_right (1 : ℝ) t₀]
        have hbd : |t₀ + h| ≤ B := ((abs_add_le t₀ h).trans (by linarith [min_le_left (1 : ℝ) t₀])).trans (Nat.le_ceil _)
        simp only [F, PosTestFnR2.translateTime, max_eq_left hth]
        exact supportedIn_translate_box (hR₀ _ (List.get_mem l i)) hbd (by simp))
      (fun i => by
        have hbd : |t₀| ≤ B := (by linarith : |t₀| ≤ |t₀| + 2).trans (Nat.le_ceil _)
        change ((l.get i).fn.partial1.translate (t₀, 0)).SupportedIn (R₀ + B)
        rw [← PosTestFnR2.partial1_translate]
        exact TestFnR2.dirDeriv_supportedIn (1, 0) (supportedIn_translate_box (hR₀ _ (List.get_mem l i)) hbd (by simp)))
      (fun h _ i => by
        change ((l.get i).fn.translate _).supNorm ≤ _; rw [TestFnR2.supNorm_translate]
        linarith [TestFnR2.supNorm_nonneg (l.get i).fn.partial1])
      (fun i => by
        change ((l.get i).fn.partial1.translate _).supNorm ≤ _; rw [TestFnR2.supNorm_translate]
        linarith [TestFnR2.supNorm_nonneg (l.get i).fn])
      (fun i => by linarith [TestFnR2.supNorm_nonneg (l.get i).fn, TestFnR2.supNorm_nonneg (l.get i).fn.partial1])
      (fun i => TestFnR2.supNorm_nonneg _) (fun i => TestFnR2.supNorm_nonneg _)
      (fun h hh i => by
        have hth : 0 ≤ t₀ + h := by linarith [(abs_lt.mp hh).1, min_le_right (1 : ℝ) t₀]
        simpa [F, PosTestFnR2.translateTime, max_eq_left hth, max_eq_left ht₀.le] using
          (l.get i).fn.supNorm_translate_fst_sub_le t₀ 0 h)
      (fun h hh hne i => by
        have hth : 0 ≤ t₀ + h := by linarith [(abs_lt.mp hh).1, min_le_right (1 : ℝ) t₀]
        have heq : h⁻¹ • ((F (t₀ + h) i).fn - (F t₀ i).fn) - (-1 : ℝ) • (G i).fn =
            h⁻¹ • ((l.get i).fn.translate (t₀ + h, 0) - (l.get i).fn.translate (t₀, 0)) +
              (l.get i).fn.partial1.translate (t₀, 0) := by
          ext x
          change h⁻¹ * ((F (t₀ + h) i).fn.toFun x - (F t₀ i).fn.toFun x) - (-1 : ℝ) * (G i).fn.toFun x =
            h⁻¹ * (((l.get i).fn.translate (t₀ + h, 0)).toFun x - ((l.get i).fn.translate (t₀, 0)).toFun x) +
              ((l.get i).fn.partial1.translate (t₀, 0)).toFun x
          simp only [F, G, PosTestFnR2.translateTime, PosTestFnR2.partial1, max_eq_left hth, max_eq_left ht₀.le]; ring
        rw [heq]; exact (l.get i).fn.supNorm_translate_fst_diffQuot_le t₀ 0 h hne)
    have hsmul := hD.const_smul c
    have hev : (fun t : ℝ => if h : 0 ≤ t then dirHDOSMkCLin hm hlam (CPosPolyR2.timeShift t h (Finsupp.single l c)) else 0) =ᶠ[𝓝 t₀]
        fun t => c • dirHDOSMkCLin hm hlam (Finsupp.single (List.ofFn (F t)) 1) := by
      filter_upwards [Ioi_mem_nhds ht₀] with t ht
      have hnn : 0 ≤ t := le_of_lt ht
      rw [dif_pos hnn]; simp only [CPosPolyR2.timeShift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        dirHDOSMkCLin_single, one_smul]
      have hlist : l.map (PosTestFnR2.translateTime t hnn) = List.ofFn (F t) :=
        List.ext_get (by simp [F]) fun i h1 h2 => by simp [F, max_eq_left hnn]
      rw [hlist]
    refine (hsmul.congr_of_eventuallyEq hev).congr_deriv ?_
    simp only [CPosPolyR2.deriv1, CPosPolyR2.leibniz, Finsupp.lift_apply]
    rw [Finsupp.sum_single_index (by simp), CPosPolyR2.leibnizList_eq_sum]
    simp only [map_smul, map_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [CPosPolyR2.timeShift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      List.map_set, Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, smul_neg]
    congr 2
    have hlist : l.map (PosTestFnR2.translateTime t₀ ht₀.le) = List.ofFn (F t₀) :=
      List.ext_get (by simp [F]) fun i h1 h2 => by simp [F, max_eq_left ht₀.le]
    rw [hlist]

/-- **Hilbert-Space Differentiability of Spatial Shifts:**
for every `P : CPosPolyR2` and `a₀ : ℝ`, `a ↦ dirHDOSMkCLin (P.spaceShift a)` has derivative
`-dirHDOSMkCLin (P.deriv2.spaceShift a₀)` at `a₀`. -/
theorem dirHDOSMkCLin_hasDerivAt_spaceShift (P : CPosPolyR2) (a₀ : ℝ) :
    HasDerivAt (fun a : ℝ => dirHDOSMkCLin hm hlam (CPosPolyR2.spaceShift a P))
      (-dirHDOSMkCLin hm hlam (CPosPolyR2.spaceShift a₀ (CPosPolyR2.deriv2 P))) a₀ := by
  refine Finsupp.induction_linear P ?_ ?_ fun l c => ?_
  · simpa using hasDerivAt_const a₀ (0 : DirHDOSHilbertC m hm lam hlam _)
  · intro P₁ P₂ h1 h2
    have heq : (fun a : ℝ => dirHDOSMkCLin hm hlam (CPosPolyR2.spaceShift a (P₁ + P₂))) =
        fun a => dirHDOSMkCLin hm hlam (CPosPolyR2.spaceShift a P₁) +
          dirHDOSMkCLin hm hlam (CPosPolyR2.spaceShift a P₂) :=
      funext fun a => by simp [map_add]
    rw [heq]; exact (h1.add h2).congr_deriv (by simp only [map_add]; abel)
  · obtain ⟨R₀, hR₀1, hR₀⟩ := exists_list_supportedIn l
    let B : ℕ := Nat.ceil (|a₀| + 2)
    let F : ℝ → Fin l.length → PosTestFnR2 := fun a i => (l.get i).translateSpace a
    let G : Fin l.length → PosTestFnR2 := fun i => (l.get i).partial2.translateSpace a₀
    have hD := dirHDOSMkCLin_hasDerivAt_ofFn hm hlam (R := R₀ + B) (by omega) zero_lt_one F G (fun _ => -1)
      (fun i => (l.get i).fn.supNorm + (l.get i).fn.partial2.supNorm + 1)
      (fun i => (l.get i).fn.partial2.supNorm)
      (fun i => (l.get i).fn.partial2.partial2.supNorm)
      (fun h hh i => by
        have hbd : |a₀ + h| ≤ B := ((abs_add_le a₀ h).trans (by linarith)).trans (Nat.le_ceil _)
        exact supportedIn_translate_box (hR₀ _ (List.get_mem l i)) (by simp) hbd)
      (fun i => by
        have hbd : |a₀| ≤ B := (by linarith : |a₀| ≤ |a₀| + 2).trans (Nat.le_ceil _)
        change ((l.get i).fn.partial2.translate (0, a₀)).SupportedIn (R₀ + B)
        rw [← PosTestFnR2.partial2_translate]
        exact TestFnR2.dirDeriv_supportedIn (0, 1) (supportedIn_translate_box (hR₀ _ (List.get_mem l i)) (by simp) hbd))
      (fun h _ i => by
        change ((l.get i).fn.translate _).supNorm ≤ _; rw [TestFnR2.supNorm_translate]
        linarith [TestFnR2.supNorm_nonneg (l.get i).fn.partial2])
      (fun i => by
        change ((l.get i).fn.partial2.translate _).supNorm ≤ _; rw [TestFnR2.supNorm_translate]
        linarith [TestFnR2.supNorm_nonneg (l.get i).fn])
      (fun i => by linarith [TestFnR2.supNorm_nonneg (l.get i).fn, TestFnR2.supNorm_nonneg (l.get i).fn.partial2])
      (fun i => TestFnR2.supNorm_nonneg _) (fun i => TestFnR2.supNorm_nonneg _)
      (fun h _ i => (l.get i).fn.supNorm_translate_snd_sub_le 0 a₀ h)
      (fun h _ hne i => by
        have heq : h⁻¹ • ((F (a₀ + h) i).fn - (F a₀ i).fn) - (-1 : ℝ) • (G i).fn =
            h⁻¹ • ((l.get i).fn.translate (0, a₀ + h) - (l.get i).fn.translate (0, a₀)) +
              (l.get i).fn.partial2.translate (0, a₀) := by
          ext x
          change h⁻¹ * ((F (a₀ + h) i).fn.toFun x - (F a₀ i).fn.toFun x) - (-1 : ℝ) * (G i).fn.toFun x =
            h⁻¹ * (((l.get i).fn.translate (0, a₀ + h)).toFun x - ((l.get i).fn.translate (0, a₀)).toFun x) +
              ((l.get i).fn.partial2.translate (0, a₀)).toFun x
          simp only [F, G, PosTestFnR2.translateSpace, PosTestFnR2.partial2]; ring
        rw [heq]; exact (l.get i).fn.supNorm_translate_snd_diffQuot_le 0 a₀ h hne)
    have hsmul := hD.const_smul c
    have heq : (fun a : ℝ => dirHDOSMkCLin hm hlam (CPosPolyR2.spaceShift a (Finsupp.single l c))) =
        fun a => c • dirHDOSMkCLin hm hlam (Finsupp.single (List.ofFn (F a)) 1) := funext fun a => by
      simp only [CPosPolyR2.spaceShift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
        dirHDOSMkCLin_single, one_smul]
      have hlist : l.map (PosTestFnR2.translateSpace a) = List.ofFn (F a) :=
        List.ext_get (by simp [F]) fun i h1 h2 => by simp [F]
      rw [hlist]
    rw [heq]
    refine hsmul.congr_deriv ?_
    simp only [CPosPolyR2.deriv2, CPosPolyR2.leibniz, Finsupp.lift_apply]
    rw [Finsupp.sum_single_index (by simp), CPosPolyR2.leibnizList_eq_sum]
    simp only [map_smul, map_sum, Finset.smul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [CPosPolyR2.spaceShift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
      List.map_set, Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, smul_neg]
    congr 2
    have hlist : l.map (PosTestFnR2.translateSpace a₀) = List.ofFn (F a₀) :=
      List.ext_get (by simp [F]) fun i h1 h2 => by simp [F]
    rw [hlist]

end

end SymmetryPhysics.QFT2D.Phi42D
