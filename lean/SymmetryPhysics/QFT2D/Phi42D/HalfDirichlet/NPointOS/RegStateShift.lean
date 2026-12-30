/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.RegStateAlg

/-!
# Real-Ray Hilbert-Space Differentiation of Regularized OS States

Applies `dirHDOSMkCLin_hasDerivAt_ofFn` and the cumulative-shift factorization (`RegStateAlg`)
to prove exact 1D real-ray differentiability of `regStateVec` along arbitrary rays
`s ↦ (τ₀ + s • Δτ, y₀ + s • Δy)`:

1. `regStateVec`: `dirHDOSMkCLin hm hlam (regStatePoly ε hε d α β τ hτ y)`.
2. `regStateVec_ray_hasDerivAt`: exact lightcone-derivative chain rule along any positive-time ray.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Topology Classical
open Filter Complex

noncomputable section

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

/-- Regularized OS state vector `dirHDOSMkCLin (regStatePoly ε hε d α β τ hτ y)`. -/
def regStateVec (d : ℕ) (ε : ℝ) (hε : 0 < ε) (α β : Fin d → ℕ)
    (τ : Fin d → ℝ) (hτ : ∀ j, 0 < τ j) (y : Fin d → ℝ) :
    DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) :=
  dirHDOSMkCLin hm hlam (regStatePoly ε hε d α β τ hτ y)

/-- Slot linearity of `dirHDOSMkCLin` for `PosTestFnR2.linCombDeriv`. -/
private lemma dirHDOSMkCLin_set_linCombDeriv (l : List PosTestFnR2) (j : Fin l.length) (u v : ℝ) :
    dirHDOSMkCLin hm hlam (Finsupp.single (l.set j.1 ((l.get j).linCombDeriv u v)) 1) =
      (u : ℂ) • dirHDOSMkCLin hm hlam (Finsupp.single (l.set j.1 (l.get j).partial1) 1) +
      (v : ℂ) • dirHDOSMkCLin hm hlam (Finsupp.single (l.set j.1 (l.get j).partial2) 1) := by
  let f := l.get j
  obtain ⟨R, hR1, hsupp⟩ := exists_list_supportedIn (f.linCombDeriv u v :: f.partial1 :: f.partial2 :: l)
  obtain ⟨A, hA, hE0⟩ := mkCLin_slot_linComb_norm_le hm hlam hR1 l.length
  have hzero : (1 : ℝ) • (f.linCombDeriv u v).fn + (-u) • f.partial1.fn + (-v) • f.partial2.fn = 0 := by
    ext x; change 1 * (u * f.fn.partial1.toFun x + v * f.fn.partial2.toFun x) +
      (-u) * f.fn.partial1.toFun x + (-v) * f.fn.partial2.toFun x = 0; ring
  have hbd := hE0 l rfl j.1 j.2 1 (-u) (-v) (f.linCombDeriv u v) f.partial1 f.partial2
    (fun i _ => hsupp (l.get i) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.get_mem l i)))))
    (fun x _ => by
      change 1 * (u * f.fn.partial1.toFun x + v * f.fn.partial2.toFun x) +
        (-u) * f.fn.partial1.toFun x + (-v) * f.fn.partial2.toFun x = 0; ring)
  rw [hzero, TestFnR2.supNorm_zero, mul_zero] at hbd
  have h0 : ((1 : ℝ) : ℂ) • dirHDOSMkCLin hm hlam (Finsupp.single (l.set j.1 (f.linCombDeriv u v)) 1) +
      ((-u : ℝ) : ℂ) • dirHDOSMkCLin hm hlam (Finsupp.single (l.set j.1 f.partial1) 1) +
      ((-v : ℝ) : ℂ) • dirHDOSMkCLin hm hlam (Finsupp.single (l.set j.1 f.partial2) 1) = 0 :=
    norm_le_zero_iff.mp hbd
  simp only [Complex.ofReal_one, one_smul, Complex.ofReal_neg, neg_smul] at h0
  rw [← sub_eq_zero]
  have h1 : dirHDOSMkCLin hm hlam (Finsupp.single (l.set j.1 (f.linCombDeriv u v)) 1) -
      ((u : ℂ) • dirHDOSMkCLin hm hlam (Finsupp.single (l.set j.1 f.partial1) 1) +
       (v : ℂ) • dirHDOSMkCLin hm hlam (Finsupp.single (l.set j.1 f.partial2) 1)) =
      dirHDOSMkCLin hm hlam (Finsupp.single (l.set j.1 (f.linCombDeriv u v)) 1) +
        -((u : ℂ) • dirHDOSMkCLin hm hlam (Finsupp.single (l.set j.1 f.partial1) 1)) +
        -((v : ℂ) • dirHDOSMkCLin hm hlam (Finsupp.single (l.set j.1 f.partial2) 1)) := by abel
  rw [h1]; exact h0

/-- Exact 1D ray derivative of `s ↦ dirHDOSMkCLin (cumShift (τ s) (y s) P)` for any `P : CPosPolyR2`. -/
private lemma dirHDOSMkCLin_cumShift_ray_hasDerivAt {d : ℕ} (P : CPosPolyR2)
    (τ₀ Δτ y₀ Δy : Fin d → ℝ) {s₀ : ℝ} (hs₀ : ∀ j, 0 < τ₀ j + s₀ * Δτ j) :
    HasDerivAt
      (fun s : ℝ => if h : ∀ j, 0 ≤ τ₀ j + s * Δτ j then
          dirHDOSMkCLin hm hlam (cumShift (fun j => τ₀ j + s * Δτ j) h (fun j => y₀ j + s * Δy j) P)
        else 0)
      (∑ j : Fin d,
        ((((Δτ j : ℂ) - I * (Δy j : ℂ)) / 2) •
          dirHDOSMkCLin hm hlam (cumShift (fun j => τ₀ j + s₀ * Δτ j) (fun j => (hs₀ j).le)
            (fun j => y₀ j + s₀ * Δy j) (tailDerivLC j false P)) +
         (((Δτ j : ℂ) + I * (Δy j : ℂ)) / 2) •
          dirHDOSMkCLin hm hlam (cumShift (fun j => τ₀ j + s₀ * Δτ j) (fun j => (hs₀ j).le)
            (fun j => y₀ j + s₀ * Δy j) (tailDerivLC j true P)))) s₀ := by
  let δ : ℝ := if h : d = 0 then 1 else
    Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero h)))
      fun j : Fin d => (τ₀ j + s₀ * Δτ j) / (2 * (1 + |Δτ j|))
  have hδ : 0 < δ := by
    dsimp only [δ]; split_ifs with h0
    · exact zero_lt_one
    · rw [Finset.lt_inf'_iff]; intro j _; have := hs₀ j; positivity
  have hpos_near (s : ℝ) (hs : |s - s₀| < δ) (j : Fin d) : 0 < τ₀ j + s * Δτ j := by
    have hd_ne : d ≠ 0 := fun h => by subst h; exact j.elim0
    have hle : δ ≤ (τ₀ j + s₀ * Δτ j) / (2 * (1 + |Δτ j|)) := by
      dsimp only [δ]; rw [dif_neg hd_ne]; exact Finset.inf'_le _ (Finset.mem_univ j)
    have hdiff : |(s - s₀) * Δτ j| < (τ₀ j + s₀ * Δτ j) / 2 := by
      rw [abs_mul]
      calc |s - s₀| * |Δτ j| ≤ δ * |Δτ j| := mul_le_mul_of_nonneg_right hs.le (abs_nonneg _)
        _ ≤ ((τ₀ j + s₀ * Δτ j) / (2 * (1 + |Δτ j|))) * |Δτ j| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
        _ < ((τ₀ j + s₀ * Δτ j) / (2 * (1 + |Δτ j|))) * (1 + |Δτ j|) :=
            mul_lt_mul_of_pos_left (by linarith) (div_pos (hs₀ j) (by positivity))
        _ = (τ₀ j + s₀ * Δτ j) / 2 := by field_simp
    have hge := (abs_lt.mp hdiff).1
    have : τ₀ j + s * Δτ j = (τ₀ j + s₀ * Δτ j) + (s - s₀) * Δτ j := by ring
    linarith [hs₀ j]
  refine Finsupp.induction_linear P ?_ ?_ ?_
  · simp only [map_zero, dite_eq_ite, ite_self, smul_zero, add_zero, Finset.sum_const_zero]
    exact hasDerivAt_const s₀ 0
  · intro P₁ P₂ h1 h2
    have hsum := h1.add h2
    refine (hsum.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs
      have hpos : ∀ j, 0 ≤ τ₀ j + s * Δτ j := fun j => (hpos_near s (by simpa [Metric.mem_ball, Real.dist_eq] using hs) j).le
      simp [dif_pos hpos]
    · simp only [map_add, smul_add, Finset.sum_add_distrib]; abel
  · intro l c
    by_cases hlen0 : l.length = 0
    · have hl_nil : l = [] := List.eq_nil_of_length_eq_zero hlen0
      subst hl_nil
      have hev : (fun s : ℝ => if h : ∀ j, 0 ≤ τ₀ j + s * Δτ j then
          dirHDOSMkCLin hm hlam (cumShift (fun j => τ₀ j + s * Δτ j) h (fun j => y₀ j + s * Δy j) (Finsupp.single [] c))
        else 0) =ᶠ[𝓝 s₀] fun _ => dirHDOSMkCLin hm hlam (Finsupp.single [] c) := by
        filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs
        have hpos : ∀ j, 0 ≤ τ₀ j + s * Δτ j := fun j =>
          (hpos_near s (by simpa [Metric.mem_ball, Real.dist_eq] using hs) j).le
        rw [dif_pos hpos]; simp [cumShift, cumShiftList]
      refine (hasDerivAt_const s₀ _).congr_of_eventuallyEq hev |>.congr_deriv ?_
      simp [tailDerivLC, leibnizFrom_single]
    · let u (r : Fin l.length) : ℝ := ∑ j : Fin d, if j.1 < r.1 then Δτ j else 0
      let v (r : Fin l.length) : ℝ := ∑ j : Fin d, if j.1 < r.1 then Δy j else 0
      let a (r : Fin l.length) : ℝ := ∑ j : Fin d, if j.1 < r.1 then τ₀ j + s₀ * Δτ j else 0
      let b (r : Fin l.length) : ℝ := ∑ j : Fin d, if j.1 < r.1 then y₀ j + s₀ * Δy j else 0
      let F (s : ℝ) (r : Fin l.length) : PosTestFnR2 :=
        if h : ∀ j, 0 ≤ τ₀ j + s * Δτ j then
          let t_r : ℝ := ∑ j : Fin d, if j.1 < r.1 then τ₀ j + s * Δτ j else 0
          let y_r : ℝ := ∑ j : Fin d, if j.1 < r.1 then y₀ j + s * Δy j else 0
          ((l.get r).translateSpace y_r).translateTime t_r (Finset.sum_nonneg fun j _ => by split_ifs; exact h j; exact le_rfl)
        else l.get r
      let G (r : Fin l.length) : PosTestFnR2 := (F s₀ r).linCombDeriv (u r) (v r)
      have hF_eq (h : ℝ) (hh : |h| < δ) (r : Fin l.length) :
          (F (s₀ + h) r).fn = (l.get r).fn.translate (a r + h * u r, b r + h * v r) := by
        have hpos : ∀ j, 0 ≤ τ₀ j + (s₀ + h) * Δτ j := fun j =>
          (hpos_near (s₀ + h) (by simpa using hh) j).le
        simp only [F, dif_pos hpos, PosTestFnR2.translateTime, PosTestFnR2.translateSpace, TestFnR2.translate_translate]
        congr 1; ext
        · dsimp only [a, u]; rw [add_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
        · dsimp only [b, v]; rw [zero_add, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      have hFs0 (r : Fin l.length) : (F s₀ r).fn = (l.get r).fn.translate (a r, b r) := by
        simpa using hF_eq 0 (by simpa using hδ) r
      obtain ⟨R₀, hR₀1, hsupp0⟩ := exists_list_supportedIn l
      have hne : (Finset.univ : Finset (Fin l.length)).Nonempty :=
        Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp (Nat.pos_of_ne_zero hlen0))
      let Smax : ℝ := Finset.univ.sup' hne fun r : Fin l.length => |a r| + |b r| + δ * (|u r| + |v r|)
      let R : ℕ := R₀ + Nat.ceil Smax + 1
      have hR1 : 1 ≤ R := by omega
      have hsuppF (h : ℝ) (hh : |h| < δ) (r : Fin l.length) : (F (s₀ + h) r).fn.SupportedIn R := by
        rw [hF_eq h hh r]
        have hle : |a r + h * u r| ≤ (Nat.ceil Smax : ℝ) ∧ |b r + h * v r| ≤ (Nat.ceil Smax : ℝ) := by
          have hr_le : |a r| + |b r| + δ * (|u r| + |v r|) ≤ Smax :=
            Finset.le_sup' (f := fun r : Fin l.length => |a r| + |b r| + δ * (|u r| + |v r|)) (Finset.mem_univ r)
          have hceil : Smax ≤ (Nat.ceil Smax : ℝ) := Nat.le_ceil Smax
          have h1 : |a r + h * u r| ≤ |a r| + |h| * |u r| := by simpa [abs_mul] using abs_add_le (a r) (h * u r)
          have h2 : |b r + h * v r| ≤ |b r| + |h| * |v r| := by simpa [abs_mul] using abs_add_le (b r) (h * v r)
          have hu1 : |h| * |u r| ≤ δ * |u r| := mul_le_mul_of_nonneg_right hh.le (abs_nonneg _)
          have hv1 : |h| * |v r| ≤ δ * |v r| := mul_le_mul_of_nonneg_right hh.le (abs_nonneg _)
          constructor <;> nlinarith [abs_nonneg (a r), abs_nonneg (b r), abs_nonneg (u r), abs_nonneg (v r), hδ]
        have hbox := supportedIn_translate_box (hsupp0 (l.get r) (List.get_mem l r))
          (a := (a r + h * u r, b r + h * v r)) (B := Nat.ceil Smax) hle.1 hle.2
        intro x hx; apply hbox x
        dsimp only [R] at hx
        rcases hx with h1 | h2 | h3 | h4 <;> push_cast at *
        · exact Or.inl (by linarith)
        · exact Or.inr (Or.inl (by linarith))
        · exact Or.inr (Or.inr (Or.inl (by linarith)))
        · exact Or.inr (Or.inr (Or.inr (by linarith)))
      have hsuppG (r : Fin l.length) : (G r).fn.SupportedIn R := by
        have h0 := hsuppF 0 (by simpa using hδ) r
        simp only [add_zero] at h0
        intro x hx
        have hd1 := TestFnR2.dirDeriv_supportedIn (1, 0) h0 x hx
        have hd2 := TestFnR2.dirDeriv_supportedIn (0, 1) h0 x hx
        change u r * (TestFnR2.dirDeriv (1, 0) (F s₀ r).fn).toFun x +
          v r * (TestFnR2.dirDeriv (0, 1) (F s₀ r).fn).toFun x = 0
        rw [hd1, hd2]; ring
      let B1 (r : Fin l.length) : ℝ := |u r| * (l.get r).fn.partial1.supNorm + |v r| * (l.get r).fn.partial2.supNorm
      let B2 (r : Fin l.length) : ℝ :=
        (u r) ^ 2 * (l.get r).fn.partial1.partial1.supNorm +
        |u r| * |v r| * (l.get r).fn.partial1.partial2.supNorm +
        (v r) ^ 2 * (l.get r).fn.partial2.partial2.supNorm
      let M (r : Fin l.length) : ℝ := max 1 (max ((l.get r).fn.supNorm) (G r).fn.supNorm)
      have hhd := dirHDOSMkCLin_hasDerivAt_ofFn hm hlam hR1 hδ F G (fun _ => -1) M B1 B2
        hsuppF hsuppG
        (fun h hh r => by
          rw [hF_eq h hh r, TestFnR2.supNorm_translate]
          exact (le_max_left _ _).trans (le_max_right _ _))
        (fun r => (le_max_right _ _).trans (le_max_right _ _))
        (fun r => le_max_left _ _)
        (fun r => by have := TestFnR2.supNorm_nonneg (l.get r).fn.partial1; have := TestFnR2.supNorm_nonneg (l.get r).fn.partial2; positivity)
        (fun r => by
          have := TestFnR2.supNorm_nonneg (l.get r).fn.partial1.partial1
          have := TestFnR2.supNorm_nonneg (l.get r).fn.partial1.partial2
          have := TestFnR2.supNorm_nonneg (l.get r).fn.partial2.partial2; positivity)
        (fun h hh r => by rw [hF_eq h hh r, hFs0 r]; exact TestFnR2.supNorm_translate_dir_sub_le _ _ _ _ _ _)
        (fun h hh hne r => by
          rw [hF_eq h hh r, hFs0 r]
          simpa [G, B2, PosTestFnR2.linCombDeriv, hFs0 r] using
            TestFnR2.supNorm_translate_dir_diffQuot_le (l.get r).fn (a r) (b r) (u r) (v r) h hne)
      have hhd_c := hhd.const_smul c
      have hev : (fun s : ℝ => if h : ∀ j, 0 ≤ τ₀ j + s * Δτ j then
          dirHDOSMkCLin hm hlam (cumShift (fun j => τ₀ j + s * Δτ j) h (fun j => y₀ j + s * Δy j) (Finsupp.single l c))
        else 0) =ᶠ[𝓝 s₀]
        (fun s => c • dirHDOSMkCLin hm hlam (Finsupp.single (List.ofFn (F s)) 1)) := by
        filter_upwards [Metric.ball_mem_nhds s₀ hδ] with s hs
        have hpos : ∀ j, 0 ≤ τ₀ j + s * Δτ j := fun j =>
          (hpos_near s (by simpa [Metric.mem_ball, Real.dist_eq] using hs) j).le
        rw [dif_pos hpos, cumShift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single,
          dirHDOSMkCLin_single, dirHDOSMkCLin_single, one_smul]
        congr 3; simp only [cumShiftList, F, dif_pos hpos]
      refine (hhd_c.congr_of_eventuallyEq hev).congr_deriv ?_
      change c • (∑ r : Fin l.length, ((-1 : ℝ) : ℂ) • dirHDOSMkCLin hm hlam
        (Finsupp.single ((List.ofFn (F s₀)).set r.1 (G r)) 1)) = _
      have hlin_r (r : Fin l.length) :
          dirHDOSMkCLin hm hlam (Finsupp.single ((List.ofFn (F s₀)).set r.1 (G r)) 1) =
            (u r : ℂ) • dirHDOSMkCLin hm hlam (Finsupp.single ((List.ofFn (F s₀)).set r.1 (F s₀ r).partial1) 1) +
            (v r : ℂ) • dirHDOSMkCLin hm hlam (Finsupp.single ((List.ofFn (F s₀)).set r.1 (F s₀ r).partial2) 1) := by
        have hget : (List.ofFn (F s₀)).get (r.cast List.length_ofFn.symm) = F s₀ r := by simp
        have := dirHDOSMkCLin_set_linCombDeriv hm hlam (List.ofFn (F s₀)) (r.cast List.length_ofFn.symm) (u r) (v r)
        simpa [hget, G] using this
      simp_rw [hlin_r, Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul, Finset.smul_sum]
      have hrhs_term (j : Fin d) :
          (((Δτ j : ℂ) - I * (Δy j : ℂ)) / 2) •
            dirHDOSMkCLin hm hlam (cumShift (fun j => τ₀ j + s₀ * Δτ j) (fun j => (hs₀ j).le)
              (fun j => y₀ j + s₀ * Δy j) (tailDerivLC j false (Finsupp.single l c))) +
          (((Δτ j : ℂ) + I * (Δy j : ℂ)) / 2) •
            dirHDOSMkCLin hm hlam (cumShift (fun j => τ₀ j + s₀ * Δτ j) (fun j => (hs₀ j).le)
              (fun j => y₀ j + s₀ * Δy j) (tailDerivLC j true (Finsupp.single l c))) =
          ∑ r : Fin l.length, if j.1 < r.1 then
            c • -((Δτ j : ℂ) • dirHDOSMkCLin hm hlam (Finsupp.single ((List.ofFn (F s₀)).set r.1 (F s₀ r).partial1) 1) +
                  (Δy j : ℂ) • dirHDOSMkCLin hm hlam (Finsupp.single ((List.ofFn (F s₀)).set r.1 (F s₀ r).partial2) 1))
          else 0 := by
        have hlc_comb (A B : DirHDOSHilbertC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam)) :
            (((Δτ j : ℂ) - I * (Δy j : ℂ)) / 2) • (-A - I • B) +
            (((Δτ j : ℂ) + I * (Δy j : ℂ)) / 2) • (-A + I • B) =
            -((Δτ j : ℂ) • A + (Δy j : ℂ) • B) := by
          have hc1 : (((Δτ j : ℂ) - I * (Δy j : ℂ)) / 2) * (-1) + (((Δτ j : ℂ) + I * (Δy j : ℂ)) / 2) * (-1) =
              -(Δτ j : ℂ) := by ring
          have hc2 : (((Δτ j : ℂ) - I * (Δy j : ℂ)) / 2) * (-I) + (((Δτ j : ℂ) + I * (Δy j : ℂ)) / 2) * I =
              -(Δy j : ℂ) := by ring_nf; rw [Complex.I_sq]; ring
          calc (((Δτ j : ℂ) - I * (Δy j : ℂ)) / 2) • (-A - I • B) +
                (((Δτ j : ℂ) + I * (Δy j : ℂ)) / 2) • (-A + I • B)
              = ((((Δτ j : ℂ) - I * (Δy j : ℂ)) / 2) * (-1) + (((Δτ j : ℂ) + I * (Δy j : ℂ)) / 2) * (-1)) • A +
                ((((Δτ j : ℂ) - I * (Δy j : ℂ)) / 2) * (-I) + (((Δτ j : ℂ) + I * (Δy j : ℂ)) / 2) * I) • B := by
                simp only [smul_sub, smul_add, smul_neg, smul_smul, add_smul, mul_neg, mul_one, neg_smul]; abel
            _ = (-(Δτ j : ℂ)) • A + (-(Δy j : ℂ)) • B := by rw [hc1, hc2]
            _ = -((Δτ j : ℂ) • A + (Δy j : ℂ) • B) := by simp only [neg_smul]; abel
        simp only [tailDerivLC, Bool.false_eq_true, ↓reduceIte, LinearMap.sub_apply, LinearMap.add_apply,
          LinearMap.neg_apply, LinearMap.smul_apply, map_sub, map_add, map_neg, map_smul]
        rw [hlc_comb]
        have hleib_eval (op : PosTestFnR2 → PosTestFnR2)
            (h1 : ∀ t (ht : 0 ≤ t) f, op (f.translateTime t ht) = (op f).translateTime t ht)
            (h2 : ∀ s f, op (f.translateSpace s) = (op f).translateSpace s) :
            dirHDOSMkCLin hm hlam (cumShift (fun j => τ₀ j + s₀ * Δτ j) (fun j => (hs₀ j).le)
              (fun j => y₀ j + s₀ * Δy j) (leibnizFrom (j.1 + 1) op (Finsupp.single l c))) =
            ∑ r : Fin l.length, if j.1 < r.1 then
              c • dirHDOSMkCLin hm hlam (Finsupp.single ((List.ofFn (F s₀)).set r.1 (op (F s₀ r))) 1) else 0 := by
          rw [leibnizFrom_single, map_sum, map_sum]
          refine Finset.sum_congr rfl fun r _ => ?_
          by_cases hlt : j.1 < r.1
          · have hle : j.1 + 1 ≤ r.1 := Nat.succ_le_of_lt hlt
            rw [if_pos hle, if_pos hlt]
            simp only [cumShift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, dirHDOSMkCLin_single, one_smul]
            congr 3; refine List.ext_getElem (by simp [cumShiftList]) fun i hi1 hi2 => ?_
            have hi_l : i < l.length := by simpa [cumShiftList] using hi1
            by_cases hir : i = r.1
            · subst hir
              simp only [cumShiftList, List.getElem_ofFn, List.getElem_set_self, List.get_eq_getElem,
                F, dif_pos (fun j => (hs₀ j).le), h1, h2]
            · simp only [cumShiftList, List.getElem_ofFn, List.getElem_set_ne (Ne.symm hir),
                List.get_eq_getElem, F, dif_pos (fun j => (hs₀ j).le)]
          · have hle : ¬ j.1 + 1 ≤ r.1 := by omega
            rw [if_neg hle, if_neg hlt, map_zero, map_zero]
        rw [hleib_eval PosTestFnR2.partial1 (fun _ ht => PosTestFnR2.partial1_translateTime ht)
              PosTestFnR2.partial1_translateSpace,
            hleib_eval PosTestFnR2.partial2 (fun _ ht => PosTestFnR2.partial2_translateTime ht)
              PosTestFnR2.partial2_translateSpace,
            Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        split_ifs
        · rw [smul_comm (Δτ j : ℂ) c, smul_comm (Δy j : ℂ) c, ← smul_add, ← smul_neg]
        · simp
      simp_rw [hrhs_term]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp only [u, v]
      simp only [Complex.ofReal_sum, apply_ite Complex.ofReal, Finset.sum_smul,
        ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp

/-- Exact 1D ray derivative of `regStateVec` along `s ↦ (τ₀ + s • Δτ, y₀ + s • Δy)`. -/
theorem regStateVec_ray_hasDerivAt {d : ℕ} (ε : ℝ) (hε : 0 < ε) (α β : Fin d → ℕ)
    (τ₀ Δτ y₀ Δy : Fin d → ℝ) {s₀ : ℝ} (hs₀ : ∀ j, 0 < τ₀ j + s₀ * Δτ j) :
    HasDerivAt
      (fun s : ℝ => if h : ∀ j, 0 < τ₀ j + s * Δτ j then
          regStateVec hm hlam d ε hε α β (fun j => τ₀ j + s * Δτ j) h (fun j => y₀ j + s * Δy j)
        else 0)
      (∑ j : Fin d,
        ((((Δτ j : ℂ) - I * (Δy j : ℂ)) / 2) •
          regStateVec hm hlam d ε hε (Function.update α j (α j + 1)) β
            (fun j => τ₀ j + s₀ * Δτ j) hs₀ (fun j => y₀ j + s₀ * Δy j) +
         (((Δτ j : ℂ) + I * (Δy j : ℂ)) / 2) •
          regStateVec hm hlam d ε hε α (Function.update β j (β j + 1))
            (fun j => τ₀ j + s₀ * Δτ j) hs₀ (fun j => y₀ j + s₀ * Δy j))) s₀ := by
  have hraw := dirHDOSMkCLin_cumShift_ray_hasDerivAt hm hlam (regStateBase ε hε d α β) τ₀ Δτ y₀ Δy hs₀
  have hopen : IsOpen {s : ℝ | ∀ j : Fin d, 0 < τ₀ j + s * Δτ j} := by
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun j =>
      isOpen_lt continuous_const (continuous_const.add (continuous_id.mul continuous_const))
  have hev : (fun s : ℝ => if h : ∀ j, 0 < τ₀ j + s * Δτ j then
      regStateVec hm hlam d ε hε α β (fun j => τ₀ j + s * Δτ j) h (fun j => y₀ j + s * Δy j) else 0) =ᶠ[𝓝 s₀]
    (fun s : ℝ => if h : ∀ j, 0 ≤ τ₀ j + s * Δτ j then
      dirHDOSMkCLin hm hlam (cumShift (fun j => τ₀ j + s * Δτ j) h (fun j => y₀ j + s * Δy j)
        (regStateBase ε hε d α β)) else 0) := by
    filter_upwards [hopen.mem_nhds hs₀] with s hs
    rw [dif_pos hs, dif_pos (fun j => (hs j).le), regStateVec, regStatePoly_eq_cumShift]
  refine (hraw.congr_of_eventuallyEq hev).congr_deriv ?_
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tailDerivLC_regStateBase ε hε d α β j false, tailDerivLC_regStateBase ε hε d α β j true]
  simp only [Bool.false_eq_true, ↓reduceIte, regStateVec, regStatePoly_eq_cumShift]

end

end SymmetryPhysics.QFT2D.Phi42D
