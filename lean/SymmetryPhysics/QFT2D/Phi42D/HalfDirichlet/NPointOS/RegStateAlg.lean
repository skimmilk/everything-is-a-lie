/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.OSDerivBounds

/-!
# Cumulative Shift Factorization and Tail-Derivative Commutation

Factors the `(τ, y)` dependence of `regStatePoly` cleanly into a cumulative shift operator
`cumShift` acting on a shift-free base polynomial `regStateBase`:

1. `TestFnR2.partial1_partial2_comm` & `TestFnR2.supNorm_translate_dir_diffQuot_le`:
   Schwarz symmetry and combined directional translation bounds.
2. `leibnizFrom_comm` & `tailDerivLC_regStateBase`: commutation of tail lightcone derivatives
   with `regStateBase`.
3. `regStatePoly_eq_cumShift`: exact factorization `regStatePoly ε hε d α β τ hτ y = cumShift τ y (regStateBase ε hε d α β)`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Topology Classical
open Filter Complex

noncomputable section

/-! ### 1. Schwarz Symmetry and Combined Directional Translation Bounds -/

lemma TestFnR2.supNorm_add_le (f g : TestFnR2) : (f + g).supNorm ≤ f.supNorm + g.supNorm :=
  (f + g).supNorm_le fun x =>
    (abs_add_le (f.toFun x) (g.toFun x)).trans (add_le_add (f.abs_le_supNorm x) (g.abs_le_supNorm x))

lemma TestFnR2.supNorm_zero : (0 : TestFnR2).supNorm = 0 :=
  (TestFnR2.supNorm_eq_zero_iff 0).mpr fun _ => rfl

lemma TestFnR2.partial1_partial2_comm (f : TestFnR2) : f.partial1.partial2 = f.partial2.partial1 := by
  ext x
  have hcd : ContDiffAt ℝ (2 : ℕ) f.toFun x := (f.contDiff.contDiffAt (x := x)).of_le (WithTop.coe_le_coe.mpr le_top)
  have hsym := hcd.isSymmSndFDerivAt (by simp) ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ))
  have hfderiv_diff : HasFDerivAt (fderiv ℝ f.toFun) (fderiv ℝ (fderiv ℝ f.toFun) x) x :=
    ((f.contDiff.fderiv_right (m := (1 : ℕ)) (WithTop.coe_le_coe.mpr le_top)).differentiable (by simp) x).hasFDerivAt
  have h1 : f.partial1.partial2.toFun x = fderiv ℝ (fderiv ℝ f.toFun) x ((0 : ℝ), (1 : ℝ)) ((1 : ℝ), (0 : ℝ)) := by
    have hfd : HasFDerivAt (fun y => fderiv ℝ f.toFun y ((1 : ℝ), (0 : ℝ)))
        ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).comp (fderiv ℝ (fderiv ℝ f.toFun) x)) x :=
      ((ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).hasFDerivAt (x := fderiv ℝ f.toFun x)).comp x hfderiv_diff
    have hfun : f.partial1.toFun = fun y => fderiv ℝ f.toFun y ((1 : ℝ), (0 : ℝ)) := rfl
    change fderiv ℝ f.partial1.toFun x ((0 : ℝ), (1 : ℝ)) = _
    rw [hfun, hfd.fderiv]; rfl
  have h2 : f.partial2.partial1.toFun x = fderiv ℝ (fderiv ℝ f.toFun) x ((1 : ℝ), (0 : ℝ)) ((0 : ℝ), (1 : ℝ)) := by
    have hfd : HasFDerivAt (fun y => fderiv ℝ f.toFun y ((0 : ℝ), (1 : ℝ)))
        ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).comp (fderiv ℝ (fderiv ℝ f.toFun) x)) x :=
      ((ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).hasFDerivAt (x := fderiv ℝ f.toFun x)).comp x hfderiv_diff
    have hfun : f.partial2.toFun = fun y => fderiv ℝ f.toFun y ((0 : ℝ), (1 : ℝ)) := rfl
    change fderiv ℝ f.partial2.toFun x ((1 : ℝ), (0 : ℝ)) = _
    rw [hfun, hfd.fderiv]; rfl
  rw [h1, h2, hsym]

lemma PosTestFnR2.partial1_partial2_comm (f : PosTestFnR2) : f.partial1.partial2 = f.partial2.partial1 := by
  cases f; simp only [PosTestFnR2.partial1, PosTestFnR2.partial2, PosTestFnR2.mk.injEq]
  exact TestFnR2.partial1_partial2_comm _

/-- Linear combination `u • ∂₁ f + v • ∂₂ f` preserving `PosTestFnR2`. -/
def PosTestFnR2.linCombDeriv (u v : ℝ) (f : PosTestFnR2) : PosTestFnR2 where
  fn := u • f.fn.partial1 + v • f.fn.partial2
  posSupp x hx := by
    change u * f.partial1.fn.toFun x + v * f.partial2.fn.toFun x = 0
    rw [f.partial1.posSupp x hx, f.partial2.posSupp x hx]; ring

lemma TestFnR2.supNorm_translate_dir_sub_le (f : TestFnR2) (a b u v h : ℝ) :
    (f.translate (a + h * u, b + h * v) - f.translate (a, b)).supNorm ≤
      |h| * (|u| * f.partial1.supNorm + |v| * f.partial2.supNorm) := by
  have hsplit : f.translate (a + h * u, b + h * v) - f.translate (a, b) =
      (f.translate (a + h * u, b + h * v) - f.translate (a, b + h * v)) +
      (f.translate (a, b + h * v) - f.translate (a, b)) := by
    ext x; change _ - _ = (_ - _) + (_ - _); ring
  rw [hsplit]
  refine (TestFnR2.supNorm_add_le _ _).trans ?_
  have h1 := TestFnR2.supNorm_translate_fst_sub_le f a (b + h * v) (h * u)
  have h2 := TestFnR2.supNorm_translate_snd_sub_le f a b (h * v)
  rw [abs_mul] at h1 h2
  calc _ ≤ |h| * |u| * f.partial1.supNorm + |h| * |v| * f.partial2.supNorm := add_le_add h1 h2
    _ = |h| * (|u| * f.partial1.supNorm + |v| * f.partial2.supNorm) := by ring

lemma TestFnR2.supNorm_translate_dir_diffQuot_le (f : TestFnR2) (a b u v h : ℝ) (hh : h ≠ 0) :
    (h⁻¹ • (f.translate (a + h * u, b + h * v) - f.translate (a, b)) -
      (-1 : ℝ) • (u • (f.translate (a, b)).partial1 + v • (f.translate (a, b)).partial2)).supNorm ≤
      |h| * (u ^ 2 * f.partial1.partial1.supNorm + |u| * |v| * f.partial1.partial2.supNorm +
        v ^ 2 * f.partial2.partial2.supNorm) := by
  let t1 : TestFnR2 := h⁻¹ • (f.translate (a + h * u, b + h * v) - f.translate (a, b + h * v)) +
    u • f.partial1.translate (a, b + h * v)
  let t2 : TestFnR2 := (-u) • (f.partial1.translate (a, b + h * v) - f.partial1.translate (a, b))
  let t3 : TestFnR2 := h⁻¹ • (f.translate (a, b + h * v) - f.translate (a, b)) +
    v • f.partial2.translate (a, b)
  have hsplit : h⁻¹ • (f.translate (a + h * u, b + h * v) - f.translate (a, b)) -
      (-1 : ℝ) • (u • (f.translate (a, b)).partial1 + v • (f.translate (a, b)).partial2) =
      (t1 + t2) + t3 := by
    rw [PosTestFnR2.partial1_translate, PosTestFnR2.partial2_translate]
    ext x
    change h⁻¹ * ((f.translate (a + h * u, b + h * v)).toFun x - (f.translate (a, b)).toFun x) -
        (-1) * (u * (f.partial1.translate (a, b)).toFun x + v * (f.partial2.translate (a, b)).toFun x) =
      ((h⁻¹ * ((f.translate (a + h * u, b + h * v)).toFun x - (f.translate (a, b + h * v)).toFun x) +
        u * (f.partial1.translate (a, b + h * v)).toFun x) +
       (-u) * ((f.partial1.translate (a, b + h * v)).toFun x - (f.partial1.translate (a, b)).toFun x)) +
      (h⁻¹ * ((f.translate (a, b + h * v)).toFun x - (f.translate (a, b)).toFun x) +
        v * (f.partial2.translate (a, b)).toFun x)
    ring
  rw [hsplit]
  have hb1 : t1.supNorm ≤ |h| * (u ^ 2 * f.partial1.partial1.supNorm) := by
    by_cases hu : u = 0
    · have ht1 : t1 = 0 := by ext x; simp [t1, hu]
      rw [ht1, TestFnR2.supNorm_zero]
      have := f.partial1.partial1.supNorm_nonneg; positivity
    · have hhu : h * u ≠ 0 := mul_ne_zero hh hu
      have heq : t1 = u • ((h * u)⁻¹ • (f.translate (a + h * u, b + h * v) - f.translate (a, b + h * v)) +
          f.partial1.translate (a, b + h * v)) := by
        ext x
        change h⁻¹ * ((f.translate (a + h * u, b + h * v)).toFun x - (f.translate (a, b + h * v)).toFun x) +
            u * (f.partial1.translate (a, b + h * v)).toFun x =
          u * ((h * u)⁻¹ * ((f.translate (a + h * u, b + h * v)).toFun x - (f.translate (a, b + h * v)).toFun x) +
            (f.partial1.translate (a, b + h * v)).toFun x)
        field_simp [hh, hu]
      rw [heq, TestFnR2.supNorm_smul]
      have hbd := TestFnR2.supNorm_translate_fst_diffQuot_le f a (b + h * v) (h * u) hhu
      rw [abs_mul] at hbd
      calc |u| * ((h * u)⁻¹ • (f.translate (a + h * u, b + h * v) - f.translate (a, b + h * v)) +
              f.partial1.translate (a, b + h * v)).supNorm
          ≤ |u| * (|h| * |u| * f.partial1.partial1.supNorm) := mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
        _ = |h| * (|u| ^ 2 * f.partial1.partial1.supNorm) := by ring
        _ = |h| * (u ^ 2 * f.partial1.partial1.supNorm) := by rw [sq_abs]
  have hb2 : t2.supNorm ≤ |h| * (|u| * |v| * f.partial1.partial2.supNorm) := by
    dsimp only [t2]; rw [TestFnR2.supNorm_smul, abs_neg]
    have hbd := TestFnR2.supNorm_translate_snd_sub_le f.partial1 a b (h * v)
    rw [abs_mul] at hbd
    calc |u| * _ ≤ |u| * (|h| * |v| * f.partial1.partial2.supNorm) :=
          mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
      _ = |h| * (|u| * |v| * f.partial1.partial2.supNorm) := by ring
  have hb3 : t3.supNorm ≤ |h| * (v ^ 2 * f.partial2.partial2.supNorm) := by
    by_cases hv : v = 0
    · have ht3 : t3 = 0 := by ext x; simp [t3, hv]
      rw [ht3, TestFnR2.supNorm_zero]
      have := f.partial2.partial2.supNorm_nonneg; positivity
    · have hhv : h * v ≠ 0 := mul_ne_zero hh hv
      have heq : t3 = v • ((h * v)⁻¹ • (f.translate (a, b + h * v) - f.translate (a, b)) +
          f.partial2.translate (a, b)) := by
        ext x
        change h⁻¹ * ((f.translate (a, b + h * v)).toFun x - (f.translate (a, b)).toFun x) +
            v * (f.partial2.translate (a, b)).toFun x =
          v * ((h * v)⁻¹ * ((f.translate (a, b + h * v)).toFun x - (f.translate (a, b)).toFun x) +
            (f.partial2.translate (a, b)).toFun x)
        field_simp [hh, hv]
      rw [heq, TestFnR2.supNorm_smul]
      have hbd := TestFnR2.supNorm_translate_snd_diffQuot_le f a b (h * v) hhv
      rw [abs_mul] at hbd
      calc |v| * ((h * v)⁻¹ • (f.translate (a, b + h * v) - f.translate (a, b)) +
              f.partial2.translate (a, b)).supNorm
          ≤ |v| * (|h| * |v| * f.partial2.partial2.supNorm) := mul_le_mul_of_nonneg_left hbd (abs_nonneg _)
        _ = |h| * (|v| ^ 2 * f.partial2.partial2.supNorm) := by ring
        _ = |h| * (v ^ 2 * f.partial2.partial2.supNorm) := by rw [sq_abs]
  calc ((t1 + t2) + t3).supNorm ≤ (t1 + t2).supNorm + t3.supNorm := TestFnR2.supNorm_add_le _ _
    _ ≤ (t1.supNorm + t2.supNorm) + t3.supNorm := add_le_add (TestFnR2.supNorm_add_le _ _) le_rfl
    _ ≤ (|h| * (u ^ 2 * f.partial1.partial1.supNorm) + |h| * (|u| * |v| * f.partial1.partial2.supNorm)) +
          |h| * (v ^ 2 * f.partial2.partial2.supNorm) := add_le_add (add_le_add hb1 hb2) hb3
    _ = |h| * (u ^ 2 * f.partial1.partial1.supNorm + |u| * |v| * f.partial1.partial2.supNorm +
          v ^ 2 * f.partial2.partial2.supNorm) := by ring

/-! ### 2. `regStateBase`, `cumShift`, and Tail-Derivative Commutation -/

/-- Shift-free base polynomial for `regStatePoly`, before applying cumulative `(τ, y)` shifts. -/
def regStateBase (ε : ℝ) (hε : 0 < ε) : ∀ (d : ℕ), (Fin d → ℕ) → (Fin d → ℕ) → CPosPolyR2
  | 0, _, _ => Finsupp.single [gevreyPosBump ε hε] 1
  | d + 1, α, β =>
    prependPrefix ε hε 1 (CPosPolyR2.derivLCIter (α 0) (β 0)
      (regStateBase ε hε d (fun j => α j.succ) (fun j => β j.succ)))

/-- Cumulative `(τ, y)` shift of a list of `PosTestFnR2`: element at index `r` is shifted by
`(∑_{j < r} τ j, ∑_{j < r} y j)`. -/
def cumShiftList {d : ℕ} (τ : Fin d → ℝ) (hτ : ∀ j, 0 ≤ τ j) (y : Fin d → ℝ)
    (l : List PosTestFnR2) : List PosTestFnR2 :=
  List.ofFn fun r : Fin l.length =>
    let t_r : ℝ := ∑ j : Fin d, if j.1 < r.1 then τ j else 0
    let y_r : ℝ := ∑ j : Fin d, if j.1 < r.1 then y j else 0
    have ht_r : 0 ≤ t_r := Finset.sum_nonneg fun j _ => by split_ifs; exact hτ j; exact le_rfl
    ((l.get r).translateSpace y_r).translateTime t_r ht_r

/-- Cumulative `(τ, y)` shift linear operator on `CPosPolyR2`. -/
def cumShift {d : ℕ} (τ : Fin d → ℝ) (hτ : ∀ j, 0 ≤ τ j) (y : Fin d → ℝ) :
    CPosPolyR2 →ₗ[ℂ] CPosPolyR2 :=
  Finsupp.lmapDomain ℂ ℂ (cumShiftList τ hτ y)

/-- Leibniz operator applying `op` ONLY to list positions `r` with `k ≤ r`. -/
def leibnizFromList (k : ℕ) (op : PosTestFnR2 → PosTestFnR2) (l : List PosTestFnR2) : CPosPolyR2 :=
  ∑ r : Fin l.length, if k ≤ r.1 then Finsupp.single (l.set r.1 (op (l.get r))) 1 else 0

/-- Linear lift of `leibnizFromList k op` to `CPosPolyR2`. -/
def leibnizFrom (k : ℕ) (op : PosTestFnR2 → PosTestFnR2) : CPosPolyR2 →ₗ[ℂ] CPosPolyR2 :=
  Finsupp.lift CPosPolyR2 ℂ (List PosTestFnR2) (leibnizFromList k op)

lemma leibnizFrom_single (k : ℕ) (op : PosTestFnR2 → PosTestFnR2) (l : List PosTestFnR2) (c : ℂ) :
    leibnizFrom k op (Finsupp.single l c) =
      ∑ r : Fin l.length, if k ≤ r.1 then Finsupp.single (l.set r.1 (op (l.get r))) c else 0 := by
  simp only [leibnizFrom, Finsupp.lift_apply]
  rw [Finsupp.sum_single_index (by simp), leibnizFromList, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => by split_ifs <;> simp [Finsupp.smul_single]

/-- Tail lightcone derivative acting on slots `r > j.1` (i.e. `j.1 + 1 ≤ r`). -/
def tailDerivLC {d : ℕ} (j : Fin d) (sgn : Bool) : CPosPolyR2 →ₗ[ℂ] CPosPolyR2 :=
  if sgn then -(leibnizFrom (j.1 + 1) PosTestFnR2.partial1) + I • leibnizFrom (j.1 + 1) PosTestFnR2.partial2
  else -(leibnizFrom (j.1 + 1) PosTestFnR2.partial1) - I • leibnizFrom (j.1 + 1) PosTestFnR2.partial2

lemma leibnizFrom_zero (op : PosTestFnR2 → PosTestFnR2) (P : CPosPolyR2) :
    leibnizFrom 0 op P = CPosPolyR2.leibniz op P := by
  refine Finsupp.induction_linear P (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun l c => ?_
  rw [leibnizFrom_single]
  simp only [CPosPolyR2.leibniz, Finsupp.lift_apply]
  rw [Finsupp.sum_single_index (by simp), CPosPolyR2.leibnizList_eq_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun r _ => by simp [Finsupp.smul_single]

lemma leibnizFrom_comm {op₁ op₂ : PosTestFnR2 → PosTestFnR2}
    (hcomm : ∀ f, op₁ (op₂ f) = op₂ (op₁ f)) (k₁ k₂ : ℕ) (P : CPosPolyR2) :
    leibnizFrom k₁ op₁ (leibnizFrom k₂ op₂ P) = leibnizFrom k₂ op₂ (leibnizFrom k₁ op₁ P) := by
  refine Finsupp.induction_linear P (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun l c => ?_
  have expand (ka kb : ℕ) (oa ob : PosTestFnR2 → PosTestFnR2) :
      leibnizFrom ka oa (leibnizFrom kb ob (Finsupp.single l c)) =
      ∑ r : Fin l.length, ∑ s : Fin l.length,
        if kb ≤ r.1 ∧ ka ≤ s.1 then
          Finsupp.single ((l.set r.1 (ob (l.get r))).set s.1
            (oa ((l.set r.1 (ob (l.get r))).get (s.cast List.length_set.symm)))) c else 0 := by
    rw [leibnizFrom_single, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hkr : kb ≤ r.1
    · simp only [hkr, ↓reduceIte, true_and, leibnizFrom_single]
      exact Finset.sum_equiv (finCongr List.length_set) (by simp) fun s _ => by
        simp only [finCongr_apply, Fin.val_cast]
        split_ifs with hks
        · congr 3
        · rfl
    · simp [hkr]
  rw [expand k₁ k₂ op₁ op₂, expand k₂ k₁ op₂ op₁, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
  by_cases hcond : k₂ ≤ s.1 ∧ k₁ ≤ r.1
  · have hcond' : k₁ ≤ r.1 ∧ k₂ ≤ s.1 := ⟨hcond.2, hcond.1⟩
    rw [if_pos hcond, if_pos hcond']
    congr 1
    by_cases hrs : r = s
    · subst hrs
      simp only [List.set_set, List.get_eq_getElem, Fin.val_cast, List.getElem_set_self, hcomm]
    · have hne : s.1 ≠ r.1 := fun h => hrs (Fin.ext h.symm)
      simp only [List.get_eq_getElem, Fin.val_cast, List.getElem_set_ne hne, List.getElem_set_ne hne.symm]
      exact List.set_comm _ _ hne
  · have hcond' : ¬ (k₁ ≤ r.1 ∧ k₂ ≤ s.1) := fun h => hcond ⟨h.2, h.1⟩
    simp [hcond, hcond']

lemma leibnizFrom_prependPrefix1 (ε : ℝ) (hε : 0 < ε) (k : ℕ) (op : PosTestFnR2 → PosTestFnR2)
    (hop_tr : ∀ t (ht : 0 ≤ t) f, op (f.translateTime t ht) = (op f).translateTime t ht) (P : CPosPolyR2) :
    leibnizFrom (k + 1) op (prependPrefix ε hε 1 P) = prependPrefix ε hε 1 (leibnizFrom k op P) := by
  refine Finsupp.induction_linear P (by simp) (fun _ _ h1 h2 => by simp [h1, h2]) fun l c => ?_
  have hpre : prefixList ε hε 1 = [gevreyPosBump ε hε] := by
    refine List.ext_get (by simp [prefixList]) fun i h1 _ => ?_
    have hi0 : i = 0 := by simpa [prefixList] using h1
    subst hi0; simp [prefixList, PosTestFnR2.translateTime, TestFnR2.translate_zero]
  rw [leibnizFrom_single, map_sum]
  simp only [prependPrefix, hpre, List.singleton_append, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, leibnizFrom_single]
  have hlen : (gevreyPosBump ε hε :: l.map (PosTestFnR2.translateTime ((1 : ℕ) * ε) (by positivity))).length = l.length + 1 := by simp
  rw [Finset.sum_equiv (finCongr hlen) (t := Finset.univ) (by simp) (g := fun r : Fin (l.length + 1) =>
    if k + 1 ≤ r.1 then Finsupp.single ((gevreyPosBump ε hε :: l.map (PosTestFnR2.translateTime ((1 : ℕ) * ε) (by positivity))).set r.1
      (op ((gevreyPosBump ε hε :: l.map (PosTestFnR2.translateTime ((1 : ℕ) * ε) (by positivity))).get (r.cast hlen.symm)))) c else 0)
    (fun r _ => by
      simp only [finCongr_apply, Fin.val_cast]; split_ifs with h
      · congr 3
      · rfl)]
  rw [Fin.sum_univ_succ]
  have h0_false : ¬ k + 1 ≤ (0 : Fin (l.length + 1)).1 := by simp
  rw [if_neg h0_false, zero_add]
  simp only [Fin.val_succ, add_le_add_iff_right]
  refine Finset.sum_congr rfl fun r _ => ?_
  split_ifs with hr
  · simp only [Finsupp.mapDomain_single]
    congr 1
    simp only [List.set_cons_succ, List.get_eq_getElem, Fin.val_cast]
    congr 1
    refine List.ext_get (by simp) fun i h1 _ => ?_
    by_cases hir : i = r.1
    · subst hir; simp [hop_tr]
    · simp [List.get_eq_getElem, List.getElem_set_ne (Ne.symm hir)]
  · simp

lemma tailDerivLC_regStateBase (ε : ℝ) (hε : 0 < ε) :
    ∀ (d : ℕ) (α β : Fin d → ℕ) (j : Fin d) (sgn : Bool),
      tailDerivLC j sgn (regStateBase ε hε d α β) =
        if sgn then regStateBase ε hε d α (Function.update β j (β j + 1))
        else regStateBase ε hε d (Function.update α j (α j + 1)) β
  | 0, _, _, j, _ => j.elim0
  | d + 1, α, β, j, sgn => by
    have hcomm_lc (k : ℕ) (s₁ s₂ : Bool) (P : CPosPolyR2) :
        (if s₁ then -(leibnizFrom k PosTestFnR2.partial1) + I • leibnizFrom k PosTestFnR2.partial2
         else -(leibnizFrom k PosTestFnR2.partial1) - I • leibnizFrom k PosTestFnR2.partial2)
          (CPosPolyR2.derivLC s₂ P) =
        CPosPolyR2.derivLC s₂
          ((if s₁ then -(leibnizFrom k PosTestFnR2.partial1) + I • leibnizFrom k PosTestFnR2.partial2
            else -(leibnizFrom k PosTestFnR2.partial1) - I • leibnizFrom k PosTestFnR2.partial2) P) := by
      have h11 := leibnizFrom_comm (op₁ := PosTestFnR2.partial1) (op₂ := PosTestFnR2.partial1) (fun _ => rfl) k 0 P
      have h22 := leibnizFrom_comm (op₁ := PosTestFnR2.partial2) (op₂ := PosTestFnR2.partial2) (fun _ => rfl) k 0 P
      have h12 := leibnizFrom_comm PosTestFnR2.partial1_partial2_comm k 0 P
      have h21 := leibnizFrom_comm (fun f => (PosTestFnR2.partial1_partial2_comm f).symm) k 0 P
      have hlc_alg : ∀ {M : Type} [AddCommGroup M] [Module ℂ M] (a b c d' : M) (e₁ e₂ : ℂ),
          -(-a + e₂ • b) + e₁ • (-c + e₂ • d') = -(-a + e₁ • c) + e₂ • (-b + e₁ • d') := fun a b c d' e₁ e₂ => by
        simp only [smul_add, smul_neg, neg_add, neg_neg, smul_smul, mul_comm e₁ e₂]; abel
      cases s₁ <;> cases s₂
      · simp only [CPosPolyR2.derivLC, CPosPolyR2.deriv1, CPosPolyR2.deriv2, Bool.false_eq_true, ↓reduceIte,
          LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
          map_sub, map_neg, map_smul, ← leibnizFrom_zero]
        rw [h11, h22, h12, h21]
        have h := hlc_alg (leibnizFrom 0 PosTestFnR2.partial1 (leibnizFrom k PosTestFnR2.partial1 P))
          (leibnizFrom 0 PosTestFnR2.partial1 (leibnizFrom k PosTestFnR2.partial2 P))
          (leibnizFrom 0 PosTestFnR2.partial2 (leibnizFrom k PosTestFnR2.partial1 P))
          (leibnizFrom 0 PosTestFnR2.partial2 (leibnizFrom k PosTestFnR2.partial2 P)) (-I) (-I)
        simp only [neg_smul, ← sub_eq_add_neg] at h; exact h
      · simp only [CPosPolyR2.derivLC, CPosPolyR2.deriv1, CPosPolyR2.deriv2, Bool.false_eq_true, ↓reduceIte,
          LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
          map_add, map_sub, map_neg, map_smul, ← leibnizFrom_zero]
        rw [h11, h22, h12, h21]
        have h := hlc_alg (leibnizFrom 0 PosTestFnR2.partial1 (leibnizFrom k PosTestFnR2.partial1 P))
          (leibnizFrom 0 PosTestFnR2.partial1 (leibnizFrom k PosTestFnR2.partial2 P))
          (leibnizFrom 0 PosTestFnR2.partial2 (leibnizFrom k PosTestFnR2.partial1 P))
          (leibnizFrom 0 PosTestFnR2.partial2 (leibnizFrom k PosTestFnR2.partial2 P)) I (-I)
        simp only [neg_smul, ← sub_eq_add_neg] at h; exact h
      · simp only [CPosPolyR2.derivLC, CPosPolyR2.deriv1, CPosPolyR2.deriv2, Bool.false_eq_true, ↓reduceIte,
          LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
          map_add, map_sub, map_neg, map_smul, ← leibnizFrom_zero]
        rw [h11, h22, h12, h21]
        have h := hlc_alg (leibnizFrom 0 PosTestFnR2.partial1 (leibnizFrom k PosTestFnR2.partial1 P))
          (leibnizFrom 0 PosTestFnR2.partial1 (leibnizFrom k PosTestFnR2.partial2 P))
          (leibnizFrom 0 PosTestFnR2.partial2 (leibnizFrom k PosTestFnR2.partial1 P))
          (leibnizFrom 0 PosTestFnR2.partial2 (leibnizFrom k PosTestFnR2.partial2 P)) (-I) I
        simp only [neg_smul, ← sub_eq_add_neg] at h; exact h
      · simp only [CPosPolyR2.derivLC, CPosPolyR2.deriv1, CPosPolyR2.deriv2, ↓reduceIte,
          LinearMap.add_apply, LinearMap.neg_apply, LinearMap.smul_apply,
          map_add, map_neg, map_smul, ← leibnizFrom_zero]
        rw [h11, h22, h12, h21]
        exact hlc_alg _ _ _ _ I I
    have hcomm_iter (k : ℕ) (s₁ : Bool) (a b : ℕ) (P : CPosPolyR2) :
        (if s₁ then -(leibnizFrom k PosTestFnR2.partial1) + I • leibnizFrom k PosTestFnR2.partial2
         else -(leibnizFrom k PosTestFnR2.partial1) - I • leibnizFrom k PosTestFnR2.partial2)
          (CPosPolyR2.derivLCIter a b P) =
        CPosPolyR2.derivLCIter a b
          ((if s₁ then -(leibnizFrom k PosTestFnR2.partial1) + I • leibnizFrom k PosTestFnR2.partial2
            else -(leibnizFrom k PosTestFnR2.partial1) - I • leibnizFrom k PosTestFnR2.partial2) P) := by
      unfold CPosPolyR2.derivLCIter
      have hiter (s₂ : Bool) : ∀ (n : ℕ) (Q : CPosPolyR2),
          (if s₁ then -(leibnizFrom k PosTestFnR2.partial1) + I • leibnizFrom k PosTestFnR2.partial2
           else -(leibnizFrom k PosTestFnR2.partial1) - I • leibnizFrom k PosTestFnR2.partial2)
            ((CPosPolyR2.derivLC s₂)^[n] Q) =
          (CPosPolyR2.derivLC s₂)^[n]
            ((if s₁ then -(leibnizFrom k PosTestFnR2.partial1) + I • leibnizFrom k PosTestFnR2.partial2
              else -(leibnizFrom k PosTestFnR2.partial1) - I • leibnizFrom k PosTestFnR2.partial2) Q) := by
        intro n; induction n with
        | zero => intro Q; rfl
        | succ n ih => intro Q; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', hcomm_lc, ih]
      rw [hiter false a, hiter true b]
    have hpre_lc (k : ℕ) (s₁ : Bool) (Q : CPosPolyR2) :
        (if s₁ then -(leibnizFrom (k + 1) PosTestFnR2.partial1) + I • leibnizFrom (k + 1) PosTestFnR2.partial2
         else -(leibnizFrom (k + 1) PosTestFnR2.partial1) - I • leibnizFrom (k + 1) PosTestFnR2.partial2)
          (prependPrefix ε hε 1 Q) =
        prependPrefix ε hε 1
          ((if s₁ then -(leibnizFrom k PosTestFnR2.partial1) + I • leibnizFrom k PosTestFnR2.partial2
            else -(leibnizFrom k PosTestFnR2.partial1) - I • leibnizFrom k PosTestFnR2.partial2) Q) := by
      cases s₁ <;>
      · simp only [Bool.false_eq_true, ↓reduceIte, LinearMap.add_apply, LinearMap.sub_apply,
          LinearMap.neg_apply, LinearMap.smul_apply, map_add, map_sub, map_neg, map_smul,
          leibnizFrom_prependPrefix1 ε hε k PosTestFnR2.partial1 (fun _ ht => PosTestFnR2.partial1_translateTime ht),
          leibnizFrom_prependPrefix1 ε hε k PosTestFnR2.partial2 (fun _ ht => PosTestFnR2.partial2_translateTime ht)]
    refine Fin.cases ?_ (fun j' => ?_) j
    · unfold tailDerivLC regStateBase
      have h0 : ((0 : Fin (d + 1)).1 : ℕ) = 0 := rfl
      rw [h0, hpre_lc 0 sgn]
      have hlc0 (Q : CPosPolyR2) :
          (if sgn then -(leibnizFrom 0 PosTestFnR2.partial1) + I • leibnizFrom 0 PosTestFnR2.partial2
           else -(leibnizFrom 0 PosTestFnR2.partial1) - I • leibnizFrom 0 PosTestFnR2.partial2) Q =
          CPosPolyR2.derivLC sgn Q := by
        cases sgn <;> simp [CPosPolyR2.derivLC, CPosPolyR2.deriv1, CPosPolyR2.deriv2, leibnizFrom_zero]
      rw [hlc0]
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte, Function.update_self]
        have hsucc : (fun i : Fin d => Function.update α 0 (α 0 + 1) i.succ) = fun i => α i.succ :=
          funext fun i => Function.update_of_ne (Fin.succ_ne_zero i) _ _
        rw [hsucc]; unfold CPosPolyR2.derivLCIter; rw [Function.iterate_succ_apply']
      · simp only [↓reduceIte, Function.update_self]
        have hsucc : (fun i : Fin d => Function.update β 0 (β 0 + 1) i.succ) = fun i => β i.succ :=
          funext fun i => Function.update_of_ne (Fin.succ_ne_zero i) _ _
        rw [hsucc]; congr 1
        have hstep := hcomm_iter 0 true (α 0) (β 0) (regStateBase ε hε d (fun i => α i.succ) (fun i => β i.succ))
        have hlc0' (Q : CPosPolyR2) :
            (-(leibnizFrom 0 PosTestFnR2.partial1) + I • leibnizFrom 0 PosTestFnR2.partial2) Q =
              CPosPolyR2.derivLC true Q := by
          simp [CPosPolyR2.derivLC, CPosPolyR2.deriv1, CPosPolyR2.deriv2, leibnizFrom_zero]
        simp only [↓reduceIte, hlc0'] at hstep
        rw [hstep]; unfold CPosPolyR2.derivLCIter
        rw [Function.iterate_succ_apply]
    · unfold tailDerivLC regStateBase
      have hs : j'.succ.1 + 1 = (j'.1 + 1) + 1 := rfl
      rw [hs, hpre_lc (j'.1 + 1) sgn, hcomm_iter (j'.1 + 1) sgn]
      have hih := tailDerivLC_regStateBase ε hε d (fun i => α i.succ) (fun i => β i.succ) j' sgn
      change prependPrefix ε hε 1 (CPosPolyR2.derivLCIter (α 0) (β 0) (tailDerivLC j' sgn _)) = _
      rw [hih]
      cases sgn
      · simp only [Bool.false_eq_true, ↓reduceIte, Function.update_of_ne (Fin.succ_ne_zero j').symm]
        have hupd : (fun i : Fin d => Function.update α j'.succ (α j'.succ + 1) i.succ) =
            Function.update (fun i : Fin d => α i.succ) j' (α j'.succ + 1) := by
          ext i; by_cases h : i = j'
          · subst h; simp
          · simp [Function.update_of_ne h, Function.update_of_ne ((Fin.succ_injective _).ne h)]
        rw [hupd]
      · simp only [↓reduceIte, Function.update_of_ne (Fin.succ_ne_zero j').symm]
        have hupd : (fun i : Fin d => Function.update β j'.succ (β j'.succ + 1) i.succ) =
            Function.update (fun i : Fin d => β i.succ) j' (β j'.succ + 1) := by
          ext i; by_cases h : i = j'
          · subst h; simp
          · simp [Function.update_of_ne h, Function.update_of_ne ((Fin.succ_injective _).ne h)]
        rw [hupd]

lemma regStatePoly_eq_cumShift (ε : ℝ) (hε : 0 < ε) :
    ∀ (d : ℕ) (α β : Fin d → ℕ) (τ : Fin d → ℝ) (hτ : ∀ j, 0 < τ j) (y : Fin d → ℝ),
      regStatePoly ε hε d α β τ hτ y =
        cumShift τ (fun j => (hτ j).le) y (regStateBase ε hε d α β)
  | 0, _, _, _, _, _ => by
    simp only [regStatePoly, regStateBase, cumShift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
    congr 1; refine List.ext_get (by simp [cumShiftList]) fun i h1 _ => ?_
    have hi0 : i = 0 := by simpa using h1
    subst hi0
    simp only [cumShiftList, List.get_eq_getElem, List.getElem_ofFn, Finset.univ_eq_empty,
      Finset.sum_empty, PosTestFnR2.translateTime, PosTestFnR2.translateSpace, TestFnR2.translate_zero]
  | d + 1, α, β, τ, hτ, y => by
    have hih := regStatePoly_eq_cumShift ε hε d (fun j => α j.succ) (fun j => β j.succ)
      (fun j => τ j.succ) (fun j => hτ j.succ) (fun j => y j.succ)
    have hcomm_deriv (op : PosTestFnR2 → PosTestFnR2)
        (h1 : ∀ t (ht : 0 ≤ t) f, op (f.translateTime t ht) = (op f).translateTime t ht)
        (h2 : ∀ s f, op (f.translateSpace s) = (op f).translateSpace s)
        (τ' : Fin d → ℝ) (hτ' : ∀ j, 0 ≤ τ' j) (y' : Fin d → ℝ) (P : CPosPolyR2) :
        CPosPolyR2.leibniz op (cumShift τ' hτ' y' P) = cumShift τ' hτ' y' (CPosPolyR2.leibniz op P) := by
      refine Finsupp.induction_linear P (by simp) (fun _ _ ha hb => by simp [ha, hb]) fun l c => ?_
      rw [← leibnizFrom_zero, ← leibnizFrom_zero]
      simp only [cumShift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, leibnizFrom_single,
        Nat.zero_le, ↓reduceIte, map_sum]
      have hlen : (cumShiftList τ' hτ' y' l).length = l.length := List.length_ofFn
      refine Finset.sum_equiv (finCongr hlen) (by simp) fun r _ => ?_
      congr 1; refine List.ext_getElem (by simp [cumShiftList]) fun i hi1 hi2 => ?_
      have hval : ((finCongr hlen) r).1 = r.1 := rfl
      by_cases hir : i = r.1
      · subst hir
        rw [List.getElem_set_self]
        have hget_r : (cumShiftList τ' hτ' y' l).get r = (cumShiftList τ' hτ' y' l)[r.1] := rfl
        rw [hget_r]
        simp only [cumShiftList, List.getElem_ofFn, List.get_eq_getElem, h1, h2]
        congr 2
        have hset : (l.set ((finCongr hlen) r).1 (op l[((finCongr hlen) r).1]))[r.1]'(by simp; omega) = op l[r.1] := by
          simp
        exact hset.symm
      · rw [List.getElem_set_ne (Ne.symm hir)]
        simp only [cumShiftList, List.getElem_ofFn, List.get_eq_getElem]
        congr 2
        have hne : ((finCongr hlen) r).1 ≠ i := by rw [hval]; exact Ne.symm hir
        exact (List.getElem_set_ne hne _).symm
    have hcomm_lc (sgn : Bool) (P : CPosPolyR2) :
        CPosPolyR2.derivLC sgn (cumShift (fun j => τ j.succ) (fun j => (hτ j.succ).le) (fun j => y j.succ) P) =
          cumShift (fun j => τ j.succ) (fun j => (hτ j.succ).le) (fun j => y j.succ) (CPosPolyR2.derivLC sgn P) := by
      cases sgn <;>
      · simp only [CPosPolyR2.derivLC, CPosPolyR2.deriv1, CPosPolyR2.deriv2, Bool.false_eq_true, ↓reduceIte,
          LinearMap.add_apply, LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply,
          map_add, map_sub, map_neg, map_smul,
          hcomm_deriv PosTestFnR2.partial1 (fun _ ht => PosTestFnR2.partial1_translateTime ht)
            PosTestFnR2.partial1_translateSpace,
          hcomm_deriv PosTestFnR2.partial2 (fun _ ht => PosTestFnR2.partial2_translateTime ht)
            PosTestFnR2.partial2_translateSpace]
    have hcomm_iter (a b : ℕ) (P : CPosPolyR2) :
        CPosPolyR2.derivLCIter a b (cumShift (fun j => τ j.succ) (fun j => (hτ j.succ).le) (fun j => y j.succ) P) =
          cumShift (fun j => τ j.succ) (fun j => (hτ j.succ).le) (fun j => y j.succ) (CPosPolyR2.derivLCIter a b P) := by
      unfold CPosPolyR2.derivLCIter
      have hiter (sgn : Bool) : ∀ n Q,
          (CPosPolyR2.derivLC sgn)^[n] (cumShift (fun j => τ j.succ) (fun j => (hτ j.succ).le) (fun j => y j.succ) Q) =
          cumShift (fun j => τ j.succ) (fun j => (hτ j.succ).le) (fun j => y j.succ) ((CPosPolyR2.derivLC sgn)^[n] Q) := by
        intro n; induction n with
        | zero => intro Q; rfl
        | succ n ih => intro Q; rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hcomm_lc]
      rw [hiter true b, hiter false a]
    have hpre_shift (Q : CPosPolyR2) :
        prependPrefix ε hε 1 (CPosPolyR2.timeShift (τ 0) (hτ 0).le (CPosPolyR2.spaceShift (y 0)
          (cumShift (fun j => τ j.succ) (fun j => (hτ j.succ).le) (fun j => y j.succ) Q))) =
        cumShift τ (fun j => (hτ j).le) y (prependPrefix ε hε 1 Q) := by
      refine Finsupp.induction_linear Q (by simp) (fun _ _ ha hb => by simp [ha, hb]) fun l c => ?_
      have hpre : prefixList ε hε 1 = [gevreyPosBump ε hε] := by
        refine List.ext_get (by simp [prefixList]) fun i h1 _ => ?_
        have hi0 : i = 0 := by simpa [prefixList] using h1
        subst hi0; simp [prefixList, PosTestFnR2.translateTime, TestFnR2.translate_zero]
      simp only [prependPrefix, hpre, List.singleton_append, cumShift,
        CPosPolyR2.timeShift, CPosPolyR2.spaceShift, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
      congr 1; refine List.ext_get (by simp [cumShiftList]) fun i hi1 _ => ?_
      cases i with
      | zero =>
        simp only [List.get_eq_getElem, List.getElem_cons_zero, cumShiftList, List.getElem_ofFn,
          Nat.not_lt_zero, ↓reduceIte, Finset.sum_const_zero, PosTestFnR2.translateTime,
          PosTestFnR2.translateSpace, TestFnR2.translate_zero]
      | succ i =>
        simp only [List.get_eq_getElem, List.getElem_cons_succ, List.getElem_map, cumShiftList,
          List.getElem_ofFn, PosTestFnR2.translateTime, PosTestFnR2.translateSpace,
          TestFnR2.translate_translate]
        have hsum_t : (∑ j : Fin (d + 1), if j.1 < i + 1 then τ j else 0) =
            τ 0 + ∑ j : Fin d, if j.1 < i then τ j.succ else 0 := by
          rw [Fin.sum_univ_succ]; simp
        have hsum_y : (∑ j : Fin (d + 1), if j.1 < i + 1 then y j else 0) =
            y 0 + ∑ j : Fin d, if j.1 < i then y j.succ else 0 := by
          rw [Fin.sum_univ_succ]; simp
        congr 1; congr 1; ext
        · dsimp only; rw [hsum_t]; ring
        · dsimp only; rw [hsum_y]; ring
    change prependPrefix ε hε 1 (CPosPolyR2.timeShift (τ 0) (hτ 0).le (CPosPolyR2.spaceShift (y 0)
      (CPosPolyR2.derivLCIter (α 0) (β 0) _))) = _
    rw [hih, hcomm_iter, hpre_shift]; rfl

end

end SymmetryPhysics.QFT2D.Phi42D
