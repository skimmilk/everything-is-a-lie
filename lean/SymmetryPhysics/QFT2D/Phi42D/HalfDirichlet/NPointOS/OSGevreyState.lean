/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.OSConeCauchy

/-!
# Regularized Multi-Cut State Polynomials, Shift-and-Reflect Identity, and Gevrey Structure

Constructs the recursive `d`-cut differentiated state polynomials `regStatePoly` in `CPosPolyR2`
together with:

1. `dirHDInfListSchwinger_of_perm`, `dirHDInfListSchwinger_translate`: list-level permutation and
   translation invariance of `dirHDInfListSchwinger`.
2. `prefixList`, `prependPrefix`, and `inner_prependPrefix_eq`: exact Euclidean shift-and-reflect
   identity `⟪mkCLin (prependPrefix N P), mkCLin (prependPrefix N Q)⟫_ℂ = ⟪mkCLin (prependPrefix (2*N) P), mkCLin Q⟫_ℂ`.
3. `regStatePoly` and `HasGevreyBound`: structural Gevrey-2 monomial decomposition and its closure
   under time/space shifts, `prependPrefix`, `derivLC`, `derivLCIter`, and `regStatePoly`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology Classical
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

/-! ### 1. List-Permutation Invariance and Exact Shift-and-Reflect Identity -/

private lemma exists_finEquiv_of_perm {α : Type*} {L₁ L₂ : List α} (h : L₁.Perm L₂) :
    ∃ σ : Fin L₁.length ≃ Fin L₂.length, ∀ i : Fin L₁.length, L₁.get i = L₂.get (σ i) := by
  induction h with
  | nil => exact ⟨Equiv.refl _, fun i => i.elim0⟩
  | @cons x l₁ l₂ _ ih =>
    rcases ih with ⟨σ, hσ⟩
    refine ⟨{
      toFun := Fin.cases 0 (fun i => (σ i).succ)
      invFun := Fin.cases 0 (fun i => (σ.symm i).succ)
      left_inv := fun i => Fin.cases (by simp) (fun j => by simp) i
      right_inv := fun i => Fin.cases (by simp) (fun j => by simp) i }, fun i => ?_⟩
    exact Fin.cases rfl (fun j => by simpa using hσ j) i
  | swap x y l =>
    let e : Equiv.Perm (Fin (l.length + 2)) := Equiv.swap 0 ⟨1, by omega⟩
    refine ⟨e, fun i => ?_⟩
    by_cases h0 : i = 0
    · subst h0; simp [e]
    · by_cases h1 : i = ⟨1, by omega⟩
      · rw [h1]; simp [e]
      · have hne : e i = i := Equiv.swap_apply_of_ne_of_ne h0 h1
        rw [hne]
        have hi2 : 2 ≤ i.1 := by
          have : i.1 ≠ 0 := fun h => h0 (Fin.ext h)
          have : i.1 ≠ 1 := fun h => h1 (Fin.ext h)
          omega
        rcases Nat.exists_eq_add_of_le' hi2 with ⟨k, hk⟩
        simp only [List.get_eq_getElem, hk]; rfl
  | trans _ _ ih₁ ih₂ =>
    rcases ih₁ with ⟨σ₁, h₁⟩; rcases ih₂ with ⟨σ₂, h₂⟩
    exact ⟨σ₁.trans σ₂, fun i => (h₁ i).trans (h₂ (σ₁ i))⟩

theorem dirHDInfListSchwinger_of_perm {L₁ L₂ : List TestFnR2} (h : L₁.Perm L₂) :
    dirHDInfListSchwinger m hm lam hlam L₁ = dirHDInfListSchwinger m hm lam hlam L₂ := by
  obtain ⟨σ, hσ⟩ := exists_finEquiv_of_perm h
  unfold dirHDInfListSchwinger
  have hlen : L₁.length = L₂.length := h.length_eq
  let τ : Equiv.Perm (Fin L₁.length) := σ.trans (finCongr hlen.symm)
  have h1 : dirHDInfSchwinger m hm lam hlam L₁.length (fun i => L₁.get i) =
      dirHDInfSchwinger m hm lam hlam L₁.length (fun i => L₁.get (τ.symm i)) :=
    (phi4R2HDSchwinger_perm hm hlam τ.symm (fun i => L₁.get i)).symm
  rw [h1]
  have hcongr : ∀ {n₁ n₂ : ℕ} (heq : n₁ = n₂) (f : Fin n₁ → TestFnR2) (g : Fin n₂ → TestFnR2),
      (∀ i : Fin n₁, f i = g (i.cast heq)) →
      dirHDInfSchwinger m hm lam hlam n₁ f = dirHDInfSchwinger m hm lam hlam n₂ g := by
    intro n₁ n₂ heq f g hfg; subst heq; congr 1; funext i; exact hfg i
  refine hcongr hlen _ _ fun i => ?_
  rw [hσ (τ.symm i)]; congr 1; ext
  change (σ (σ.symm ((finCongr hlen) i))).1 = i.1; simp

theorem dirHDInfListSchwinger_translate (a : ℝ × ℝ) (L : List TestFnR2) :
    dirHDInfListSchwinger m hm lam hlam (L.map (TestFnR2.translate a)) =
      dirHDInfListSchwinger m hm lam hlam L := by
  unfold dirHDInfListSchwinger
  have hlen : (L.map (TestFnR2.translate a)).length = L.length := List.length_map _
  have hcongr : ∀ {n₁ n₂ : ℕ} (heq : n₁ = n₂) (f : Fin n₁ → TestFnR2) (g : Fin n₂ → TestFnR2),
      (∀ i : Fin n₁, f i = g (i.cast heq)) →
      dirHDInfSchwinger m hm lam hlam n₁ f = dirHDInfSchwinger m hm lam hlam n₂ g := by
    intro n₁ n₂ heq f g hfg; subst heq; congr 1; funext i; exact hfg i
  rw [hcongr hlen _ (fun i => (L.get i).translate a) (fun i => by simp [List.get_eq_getElem])]
  exact phi4R2HDSchwinger_translate hm hlam a L.length (fun i => L.get i)

/-- Prefix list of `N` Gevrey-2 positive-time bumps at times `0, ε, ..., (N - 1) ε`. -/
def prefixList (ε : ℝ) (hε : 0 < ε) (N : ℕ) : List PosTestFnR2 :=
  List.ofFn fun r : Fin N => (gevreyPosBump ε hε).translateTime ((r : ℝ) * ε) (by positivity)

/-- Prepends `prefixList ε hε N` and shifts all monomials in `P` forward by `N * ε` in time. -/
def prependPrefix (ε : ℝ) (hε : 0 < ε) (N : ℕ) : CPosPolyR2 →ₗ[ℂ] CPosPolyR2 :=
  Finsupp.lmapDomain ℂ ℂ fun l =>
    prefixList ε hε N ++ l.map (PosTestFnR2.translateTime ((N : ℝ) * ε) (by positivity))

private lemma reflect1_translate_fst (c : ℝ) (f : TestFnR2) :
    (f.reflect1).translate (c, 0) = (f.translate (-c, 0)).reflect1 := by
  ext x; simp only [TestFnR2.translate_toFun, TestFnR2.reflect1_toFun]
  congr 1; ext <;> ring

/-- **Exact Shift-and-Reflect Inner-Product Identity:**
`⟪mkCLin (prependPrefix N P), mkCLin (prependPrefix N Q)⟫_ℂ = ⟪mkCLin (prependPrefix (2 * N) P), mkCLin Q⟫_ℂ`. -/
theorem inner_prependPrefix_eq (ε : ℝ) (hε : 0 < ε) (N : ℕ) (P Q : CPosPolyR2) :
    ⟪dirHDOSMkCLin hm hlam (prependPrefix ε hε N P), dirHDOSMkCLin hm hlam (prependPrefix ε hε N Q)⟫_ℂ =
      ⟪dirHDOSMkCLin hm hlam (prependPrefix ε hε (2 * N) P), dirHDOSMkCLin hm hlam Q⟫_ℂ := by
  have hsingle (l₁ l₂ : List PosTestFnR2) :
      dirHDInfListSchwinger m hm lam hlam
        (((prefixList ε hε N ++ l₁.map (PosTestFnR2.translateTime ((N : ℝ) * ε) (by positivity))).map fun f => f.fn.reflect1) ++
          (prefixList ε hε N ++ l₂.map (PosTestFnR2.translateTime ((N : ℝ) * ε) (by positivity))).map PosTestFnR2.fn) =
      dirHDInfListSchwinger m hm lam hlam
        (((prefixList ε hε (2 * N) ++ l₁.map (PosTestFnR2.translateTime (((2 * N : ℕ) : ℝ) * ε) (by positivity))).map fun f => f.fn.reflect1) ++
          l₂.map PosTestFnR2.fn) := by
    rw [← dirHDInfListSchwinger_translate hm hlam (-((N : ℝ) * ε), 0)]
    refine dirHDInfListSchwinger_of_perm hm hlam ?_
    simp only [List.map_append, List.map_map]
    have hblk1 : List.map (TestFnR2.translate (-((N : ℝ) * ε), 0) ∘ (fun f : PosTestFnR2 => f.fn.reflect1)) (prefixList ε hε N) =
        List.ofFn fun r : Fin N => (((gevreyPosBump ε hε).translateTime (((N + r.1 : ℕ) : ℝ) * ε) (by positivity)).fn).reflect1 := by
      refine List.ext_get (by simp [prefixList]) fun i h1 h2 => ?_
      simp only [List.get_eq_getElem, List.getElem_map, Function.comp_apply, prefixList, List.getElem_ofFn,
        PosTestFnR2.translateTime, reflect1_translate_fst, TestFnR2.translate_translate]
      congr 2; ext <;> push_cast <;> ring
    have hblk2 : List.map (TestFnR2.translate (-((N : ℝ) * ε), 0) ∘
          ((fun f : PosTestFnR2 => f.fn.reflect1) ∘ PosTestFnR2.translateTime ((N : ℝ) * ε) (by positivity))) l₁ =
        List.map ((fun f : PosTestFnR2 => f.fn.reflect1) ∘
          PosTestFnR2.translateTime (((2 * N : ℕ) : ℝ) * ε) (by positivity)) l₁ := by
      refine List.map_congr_left fun f _ => ?_
      simp only [Function.comp_apply, PosTestFnR2.translateTime, reflect1_translate_fst, TestFnR2.translate_translate]
      congr 2; ext <;> push_cast <;> ring
    have hblk3 : List.map (TestFnR2.translate (-((N : ℝ) * ε), 0) ∘ PosTestFnR2.fn) (prefixList ε hε N) =
        (List.ofFn fun r : Fin N => (((gevreyPosBump ε hε).translateTime ((r.1 : ℝ) * ε) (by positivity)).fn).reflect1).reverse := by
      refine List.ext_get (by simp [prefixList]) fun i h1 h2 => ?_
      have hiN : i < N := by simpa [prefixList] using h1
      simp only [List.get_eq_getElem, List.getElem_map, Function.comp_apply, prefixList, List.getElem_ofFn,
        List.getElem_reverse, List.length_ofFn, PosTestFnR2.translateTime, TestFnR2.translate_translate]
      have hsh := gevreyPosBump_reflect1_shift ε hε
      ext x
      have hx := congr_arg (fun g : TestFnR2 => g.toFun (x.1 - ((i : ℝ) * ε - (N : ℝ) * ε), x.2)) hsh
      simp only [TestFnR2.translate_toFun, TestFnR2.reflect1_toFun] at hx ⊢
      have hcast : ((N - 1 - i : ℕ) : ℝ) = (N : ℝ) - 1 - (i : ℝ) := by
        have h1 : ((N - (i + 1) : ℕ) : ℝ) = (N : ℝ) - ((i + 1 : ℕ) : ℝ) := Nat.cast_sub hiN
        rw [Nat.sub_sub, add_comm 1 i, h1]; push_cast; ring
      have harg : (-x.1 - ((N - 1 - i : ℕ) : ℝ) * ε, x.2 - 0) =
          (-(x.1 - ((i : ℝ) * ε - (N : ℝ) * ε)) - -ε, x.2 - 0) := by
        ext
        · rw [hcast]; ring
        · ring
      have harg2 : (x.1 - (-((N : ℝ) * ε) + (i : ℝ) * ε), x.2 - (0 + 0)) =
          (x.1 - ((i : ℝ) * ε - (N : ℝ) * ε), x.2) := by ext <;> ring
      rw [harg, harg2]; exact hx.symm
    have hblk4 : List.map (TestFnR2.translate (-((N : ℝ) * ε), 0) ∘
          (PosTestFnR2.fn ∘ PosTestFnR2.translateTime ((N : ℝ) * ε) (by positivity))) l₂ =
        List.map PosTestFnR2.fn l₂ := by
      refine List.map_congr_left fun f _ => ?_
      simp only [Function.comp_apply, PosTestFnR2.translateTime, TestFnR2.translate_translate]
      have h0 : (-((N : ℝ) * ε) + (N : ℝ) * ε, (0 : ℝ) + 0) = (0, 0) := by ext <;> ring
      rw [h0, TestFnR2.translate_zero]
    have hpre2N : List.map (fun f : PosTestFnR2 => f.fn.reflect1) (prefixList ε hε (2 * N)) =
        (List.ofFn fun r : Fin N => (((gevreyPosBump ε hε).translateTime ((r.1 : ℝ) * ε) (by positivity)).fn).reflect1) ++
        (List.ofFn fun r : Fin N => (((gevreyPosBump ε hε).translateTime (((N + r.1 : ℕ) : ℝ) * ε) (by positivity)).fn).reflect1) := by
      refine List.ext_get (by simp [prefixList]; omega) fun i h1 h2 => ?_
      have hi2N : i < 2 * N := by simpa [prefixList] using h1
      by_cases hi : i < N
      · simp [prefixList, List.get_eq_getElem, List.getElem_append_left, hi]
      · have hle : (List.ofFn fun r : Fin N =>
            (((gevreyPosBump ε hε).translateTime ((r.1 : ℝ) * ε) (by positivity)).fn).reflect1).length ≤ i := by
          simp only [List.length_ofFn]; omega
        simp only [prefixList, List.get_eq_getElem, List.getElem_map, List.getElem_ofFn,
          List.getElem_append_right hle, List.length_ofFn]
        have heq_idx : i = N + (i - N) := by omega
        congr 3; exact congr_arg (fun k : ℕ => (k : ℝ) * ε) heq_idx
    rw [hblk1, hblk2, hblk3, hblk4, hpre2N]
    set A := List.ofFn fun r : Fin N => (((gevreyPosBump ε hε).translateTime ((r.1 : ℝ) * ε) (by positivity)).fn).reflect1
    set B := List.ofFn fun r : Fin N => (((gevreyPosBump ε hε).translateTime (((N + r.1 : ℕ) : ℝ) * ε) (by positivity)).fn).reflect1
    set C := List.map ((fun f : PosTestFnR2 => f.fn.reflect1) ∘ PosTestFnR2.translateTime (((2 * N : ℕ) : ℝ) * ε) (by positivity)) l₁
    set D := List.map PosTestFnR2.fn l₂
    have hp1 : (B ++ C) ++ (A.reverse ++ D) = ((B ++ C) ++ A.reverse) ++ D := by simp [List.append_assoc]
    have hp2 : ((B ++ C) ++ A.reverse) ++ D = ((B ++ C) ++ A.reverse) ++ D := rfl
    have hp3 : ((B ++ C) ++ A.reverse ++ D).Perm ((A.reverse ++ (B ++ C)) ++ D) :=
      List.perm_append_comm.append_right D
    have hp4 : ((A.reverse ++ (B ++ C)) ++ D).Perm ((A ++ (B ++ C)) ++ D) :=
      ((List.reverse_perm A).append_right (B ++ C)).append_right D
    have hp5 : (A ++ (B ++ C)) ++ D = ((A ++ B) ++ C) ++ D := by simp [List.append_assoc]
    rw [hp1, ← hp5]
    exact hp3.trans hp4
  refine Finsupp.induction_linear P (by simp) (fun P₁ P₂ h1 h2 => by
    simp only [map_add, inner_add_left, h1, h2]) fun l₁ c₁ => ?_
  refine Finsupp.induction_linear Q (by simp) (fun Q₁ Q₂ h1 h2 => by
    simp only [map_add, inner_add_right, h1, h2]) fun l₂ c₂ => ?_
  simp only [prependPrefix, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [dirHDOSMkCLin_inner, dirHDOSMkCLin_inner]
  rw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp),
      Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
  rw [hsingle l₁ l₂]

/-! ### 2. Recursive Multi-Cut Differentiated State Polynomial and Gevrey Structure -/

/-- Recursive `d`-cut differentiated state polynomial in `CPosPolyR2`. -/
def regStatePoly (ε : ℝ) (hε : 0 < ε) : ∀ (d : ℕ),
    (Fin d → ℕ) → (Fin d → ℕ) → (τ : Fin d → ℝ) → (∀ j, 0 < τ j) → (Fin d → ℝ) → CPosPolyR2
  | 0, _, _, _, _, _ => Finsupp.single [gevreyPosBump ε hε] 1
  | d + 1, α, β, τ, hτ, y =>
    let tail := regStatePoly ε hε d (fun j => α j.succ) (fun j => β j.succ)
      (fun j => τ j.succ) (fun j => hτ j.succ) (fun j => y j.succ)
    let shifted := CPosPolyR2.timeShift (τ 0) (hτ 0).le
      (CPosPolyR2.spaceShift (y 0) (CPosPolyR2.derivLCIter (α 0) (β 0) tail))
    prependPrefix ε hε 1 shifted

/-- Structural Gevrey-2 monomial bound: `P` is a finite complex combination of length-`n`
monomials whose factors are translated `partialIter` derivatives of `gevreyScaledBump ε hε`
with total derivative order `deg` and `ℓ¹` coefficient sum `≤ weight`. -/
def HasGevreyBound (ε : ℝ) (hε : 0 < ε) (n deg : ℕ) (weight : ℝ) (P : CPosPolyR2) : Prop :=
  ∃ (K : ℕ) (c : Fin K → ℂ) (l : Fin K → List PosTestFnR2),
    P = ∑ k : Fin K, Finsupp.single (l k) (c k) ∧
    (∑ k : Fin K, ‖c k‖) ≤ weight ∧
    ∀ k : Fin K, ∃ (hlen : (l k).length = n) (a b : Fin n → ℕ) (p : Fin n → ℝ × ℝ),
      (∑ i : Fin n, (a i + b i)) = deg ∧
      ∀ i : Fin n, ((l k).get (i.cast hlen.symm)).fn =
        ((gevreyScaledBump ε hε).fn.partialIter (a i) (b i)).translate (p i)

private lemma gevreyScaledBump_prod_toFun (ε : ℝ) (hε : 0 < ε) (a b : ℕ) (x : ℝ × ℝ) :
    ((gevreyScaledBump ε hε).fn.partialIter a b).toFun x =
      iteratedDeriv a (fun t => ε⁻¹ * gevreyBump1D (ε⁻¹ * t)) x.1 *
        iteratedDeriv b (fun t => ε⁻¹ * gevreyBump1D (ε⁻¹ * t)) x.2 :=
  TestFnR2.partialIter_prod_toFun (gevreyScaledBump ε hε).fn _ _
    (fun y => by simp only [gevreyScaledBump, gevreyDiskBump, sq, mul_inv]; ring) a b x

private lemma gevreyScaledBump_factor_contDiff (ε : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ => ε⁻¹ * gevreyBump1D (ε⁻¹ * t)) :=
  contDiff_const.mul (contDiff_const.mul (gevreyRaw1D_contDiff.comp (contDiff_const.mul contDiff_id)))

lemma gevreyScaledBump_partialIter_partial1 (ε : ℝ) (hε : 0 < ε) (a b : ℕ) :
    ((gevreyScaledBump ε hε).fn.partialIter a b).partial1 =
      (gevreyScaledBump ε hε).fn.partialIter (a + 1) b := by
  let u : ℝ → ℝ := fun t => ε⁻¹ * gevreyBump1D (ε⁻¹ * t)
  have hu : ContDiff ℝ (⊤ : ℕ∞) u := gevreyScaledBump_factor_contDiff ε
  ext x
  have h1 := ((gevreyScaledBump ε hε).fn.partialIter a b).hasDerivAt_fst x
  have h2 : HasDerivAt (fun s => ((gevreyScaledBump ε hε).fn.partialIter a b).toFun (s, x.2))
      (iteratedDeriv (a + 1) u x.1 * iteratedDeriv b u x.2) x.1 := by
    have heq : (fun s => ((gevreyScaledBump ε hε).fn.partialIter a b).toFun (s, x.2)) =
        fun s => iteratedDeriv a u s * iteratedDeriv b u x.2 := funext fun s =>
      gevreyScaledBump_prod_toFun ε hε a b (s, x.2)
    rw [heq]
    have hd : HasDerivAt (iteratedDeriv a u) (iteratedDeriv (a + 1) u x.1) x.1 := by
      rw [iteratedDeriv_succ]
      exact (hu.differentiable_iteratedDeriv a (by exact_mod_cast ENat.natCast_lt_top a) x.1).hasDerivAt
    exact hd.mul_const _
  rw [gevreyScaledBump_prod_toFun ε hε (a + 1) b x]
  exact h1.unique h2

lemma gevreyScaledBump_partialIter_partial2 (ε : ℝ) (hε : 0 < ε) (a b : ℕ) :
    ((gevreyScaledBump ε hε).fn.partialIter a b).partial2 =
      (gevreyScaledBump ε hε).fn.partialIter a (b + 1) := by
  let u : ℝ → ℝ := fun t => ε⁻¹ * gevreyBump1D (ε⁻¹ * t)
  have hu : ContDiff ℝ (⊤ : ℕ∞) u := gevreyScaledBump_factor_contDiff ε
  ext x
  have h1 := ((gevreyScaledBump ε hε).fn.partialIter a b).hasDerivAt_snd x
  have h2 : HasDerivAt (fun s => ((gevreyScaledBump ε hε).fn.partialIter a b).toFun (x.1, s))
      (iteratedDeriv a u x.1 * iteratedDeriv (b + 1) u x.2) x.2 := by
    have heq : (fun s => ((gevreyScaledBump ε hε).fn.partialIter a b).toFun (x.1, s)) =
        fun s => iteratedDeriv a u x.1 * iteratedDeriv b u s := funext fun s =>
      gevreyScaledBump_prod_toFun ε hε a b (x.1, s)
    rw [heq]
    have hd : HasDerivAt (iteratedDeriv b u) (iteratedDeriv (b + 1) u x.2) x.2 := by
      rw [iteratedDeriv_succ]
      exact (hu.differentiable_iteratedDeriv b (by exact_mod_cast ENat.natCast_lt_top b) x.2).hasDerivAt
    exact hd.const_mul _
  rw [gevreyScaledBump_prod_toFun ε hε a (b + 1) x]
  exact h1.unique h2

lemma hasGevreyBound_base (ε : ℝ) (hε : 0 < ε) :
    HasGevreyBound ε hε 1 0 1 (Finsupp.single [gevreyPosBump ε hε] 1) :=
  ⟨1, fun _ => 1, fun _ => [gevreyPosBump ε hε], by simp, by simp, fun _ =>
    ⟨rfl, fun _ => 0, fun _ => 0, fun _ => (ε / 2, 0), by simp, fun i => by
      fin_cases i; simp [gevreyPosBump, TestFnR2.partialIter, TestFnR2.partial1Iter, TestFnR2.partial2Iter]⟩⟩

lemma hasGevreyBound_timeShift {ε : ℝ} {hε : 0 < ε} {n deg : ℕ} {weight : ℝ} {P : CPosPolyR2}
    (hP : HasGevreyBound ε hε n deg weight P) {t : ℝ} (ht : 0 ≤ t) :
    HasGevreyBound ε hε n deg weight (CPosPolyR2.timeShift t ht P) := by
  rcases hP with ⟨K, c, l, rfl, hcw, hl⟩
  refine ⟨K, c, fun k => (l k).map (PosTestFnR2.translateTime t ht), by
    rw [map_sum]; refine Finset.sum_congr rfl fun k _ => by simp [CPosPolyR2.timeShift], hcw, fun k => ?_⟩
  rcases hl k with ⟨hlen, a, b, p, hsum, hget⟩
  refine ⟨by simp [hlen], a, b, fun i => (t + (p i).1, (p i).2), hsum, fun i => ?_⟩
  have hi := hget i
  simp only [List.get_eq_getElem, List.getElem_map, PosTestFnR2.translateTime]
  change (((l k).get (i.cast hlen.symm)).fn.translate (t, 0)) = _
  rw [hi, TestFnR2.translate_translate]; congr 1; ext <;> simp

lemma hasGevreyBound_spaceShift {ε : ℝ} {hε : 0 < ε} {n deg : ℕ} {weight : ℝ} {P : CPosPolyR2}
    (hP : HasGevreyBound ε hε n deg weight P) (s : ℝ) :
    HasGevreyBound ε hε n deg weight (CPosPolyR2.spaceShift s P) := by
  rcases hP with ⟨K, c, l, rfl, hcw, hl⟩
  refine ⟨K, c, fun k => (l k).map (PosTestFnR2.translateSpace s), by
    rw [map_sum]; refine Finset.sum_congr rfl fun k _ => by simp [CPosPolyR2.spaceShift], hcw, fun k => ?_⟩
  rcases hl k with ⟨hlen, a, b, p, hsum, hget⟩
  refine ⟨by simp [hlen], a, b, fun i => ((p i).1, s + (p i).2), hsum, fun i => ?_⟩
  have hi := hget i
  simp only [List.get_eq_getElem, List.getElem_map, PosTestFnR2.translateSpace]
  change (((l k).get (i.cast hlen.symm)).fn.translate (0, s)) = _
  rw [hi, TestFnR2.translate_translate]; congr 1; ext <;> simp

lemma hasGevreyBound_prependPrefix {ε : ℝ} {hε : 0 < ε} {n deg : ℕ} {weight : ℝ} {P : CPosPolyR2}
    (hP : HasGevreyBound ε hε n deg weight P) (N : ℕ) :
    HasGevreyBound ε hε (N + n) deg weight (prependPrefix ε hε N P) := by
  rcases hP with ⟨K, c, l, rfl, hcw, hl⟩
  refine ⟨K, c, fun k => prefixList ε hε N ++ (l k).map (PosTestFnR2.translateTime ((N : ℝ) * ε) (by positivity)), by
    rw [map_sum]; refine Finset.sum_congr rfl fun k _ => by simp [prependPrefix], hcw, fun k => ?_⟩
  rcases hl k with ⟨hlen, a, b, p, hsum, hget⟩
  have hlen' : (prefixList ε hε N ++ (l k).map (PosTestFnR2.translateTime ((N : ℝ) * ε) (by positivity))).length = N + n := by
    simp [prefixList, hlen]
  let a' : Fin (N + n) → ℕ := fun i => if h : i.1 < N then 0 else a ⟨i.1 - N, by omega⟩
  let b' : Fin (N + n) → ℕ := fun i => if h : i.1 < N then 0 else b ⟨i.1 - N, by omega⟩
  let p' : Fin (N + n) → ℝ × ℝ := fun i =>
    if h : i.1 < N then ((i.1 : ℝ) * ε + ε / 2, 0)
    else ((N : ℝ) * ε + (p ⟨i.1 - N, by omega⟩).1, (p ⟨i.1 - N, by omega⟩).2)
  have hsum' : ∑ i : Fin (N + n), (a' i + b' i) = deg := by
    rw [Fin.sum_univ_add]
    have h0 : ∑ i : Fin N, (a' (Fin.castAdd n i) + b' (Fin.castAdd n i)) = 0 :=
      Finset.sum_eq_zero fun i _ => by simp [a', b', i.2]
    have h1 : ∑ i : Fin n, (a' (Fin.natAdd N i) + b' (Fin.natAdd N i)) = ∑ i : Fin n, (a i + b i) :=
      Finset.sum_congr rfl fun i _ => by simp [a', b']
    rw [h0, zero_add, h1, hsum]
  refine ⟨hlen', a', b', p', hsum', fun i => ?_⟩
  by_cases hi : i.1 < N
  · have hlen_pre : (prefixList ε hε N).length = N := List.length_ofFn
    rw [List.get_eq_getElem]
    simp only [Fin.val_cast]
    rw [List.getElem_append_left (by rw [hlen_pre]; exact hi)]
    simp only [prefixList, List.getElem_ofFn, PosTestFnR2.translateTime, gevreyPosBump,
      TestFnR2.translate_translate, a', b', p', hi, ↓reduceDIte, TestFnR2.partialIter,
      TestFnR2.partial1Iter, TestFnR2.partial2Iter]
    congr 1; ext <;> simp
  · have hlen_pre : (prefixList ε hε N).length = N := List.length_ofFn
    rw [List.get_eq_getElem]
    simp only [Fin.val_cast]
    rw [List.getElem_append_right (by rw [hlen_pre]; omega), List.getElem_map]
    simp only [hlen_pre, PosTestFnR2.translateTime, a', b', p', hi, ↓reduceDIte]
    have hj := hget ⟨i.1 - N, by omega⟩
    rw [List.get_eq_getElem] at hj
    simp only [Fin.val_cast] at hj
    rw [hj, TestFnR2.translate_translate]; congr 1; ext <;> simp

lemma hasGevreyBound_derivLC {ε : ℝ} {hε : 0 < ε} {n deg : ℕ} {weight : ℝ} {P : CPosPolyR2}
    (hP : HasGevreyBound ε hε n deg weight P) (sgn : Bool) :
    HasGevreyBound ε hε n (deg + 1) (2 * (n : ℝ) * weight) (CPosPolyR2.derivLC sgn P) := by
  rcases hP with ⟨K, c, l, rfl, hcw, hl⟩
  have hweight_nn : 0 ≤ weight := le_trans (Finset.sum_nonneg fun _ _ => norm_nonneg _) hcw
  let fin2ToBool : Fin 2 ≃ Bool :=
    { toFun := fun i => i.1 = 1
      invFun := fun b => if b then ⟨1, by omega⟩ else ⟨0, by omega⟩
      left_inv := fun i => by fin_cases i <;> rfl
      right_inv := fun b => by cases b <;> rfl }
  let idxEquiv : Fin (2 * n * K) ≃ (Bool × Fin n × Fin K) :=
    (finCongr (by ring : 2 * n * K = 2 * (n * K))).trans
      (finProdFinEquiv.symm.trans (fin2ToBool.prodCongr finProdFinEquiv.symm))
  let coeff (t : Bool × Fin n × Fin K) : ℂ :=
    if t.1 then (if sgn then I else -I) * c t.2.2 else -(c t.2.2)
  let lst (t : Bool × Fin n × Fin K) : List PosTestFnR2 :=
    let k := t.2.2; let j := t.2.1
    if t.1 then (l k).set j.1 ((l k).get (j.cast (hl k).choose.symm)).partial2
    else (l k).set j.1 ((l k).get (j.cast (hl k).choose.symm)).partial1
  refine ⟨2 * n * K, fun idx => coeff (idxEquiv idx), fun idx => lst (idxEquiv idx), ?_, ?_, ?_⟩
  · rw [map_sum]
    have hreidx : ∑ idx : Fin (2 * n * K), Finsupp.single (lst (idxEquiv idx)) (coeff (idxEquiv idx)) =
        ∑ t : Bool × Fin n × Fin K, Finsupp.single (lst t) (coeff t) :=
      Equiv.sum_comp idxEquiv (fun t => Finsupp.single (lst t) (coeff t))
    rw [hreidx, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fintype.sum_prod_type]
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin n))), Finset.sum_comm (s := (Finset.univ : Finset (Fin n))),
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hlen := (hl k).choose
    have heq_op (op : PosTestFnR2 → PosTestFnR2) :
        CPosPolyR2.leibniz op (Finsupp.single (l k) (c k)) =
          ∑ j : Fin n, Finsupp.single ((l k).set j.1 (op ((l k).get (j.cast hlen.symm)))) (c k) := by
      simp only [CPosPolyR2.leibniz, Finsupp.lift_apply]
      rw [Finsupp.sum_single_index (by simp), CPosPolyR2.leibnizList_eq_sum, Finset.smul_sum]
      refine Finset.sum_equiv (finCongr hlen) (by simp) fun j _ => ?_
      simp [Finsupp.smul_single]
    cases sgn
    · simp only [CPosPolyR2.derivLC, Bool.false_eq_true, ↓reduceIte, LinearMap.sub_apply,
        LinearMap.neg_apply, LinearMap.smul_apply, CPosPolyR2.deriv1, CPosPolyR2.deriv2,
        heq_op, Finset.smul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [sub_eq_add_neg, add_comm]
      simp [lst, coeff, Finsupp.smul_single, Finsupp.single_neg]
    · simp only [CPosPolyR2.derivLC, ↓reduceIte, LinearMap.add_apply,
        LinearMap.neg_apply, LinearMap.smul_apply, CPosPolyR2.deriv1, CPosPolyR2.deriv2,
        heq_op, Finset.smul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [add_comm]
      simp [lst, coeff, Finsupp.smul_single, Finsupp.single_neg]
  · have hreidx : ∑ idx : Fin (2 * n * K), ‖coeff (idxEquiv idx)‖ =
        ∑ t : Bool × Fin n × Fin K, ‖coeff t‖ := Equiv.sum_comp idxEquiv (fun t => ‖coeff t‖)
    rw [hreidx, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [Fintype.sum_prod_type]
    have hnorm (b : Bool) (j : Fin n) (k : Fin K) : ‖coeff (b, j, k)‖ = ‖c k‖ := by
      cases b <;> cases sgn <;> simp [coeff]
    simp_rw [hnorm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
    nlinarith
  · intro idx
    set t := idxEquiv idx; set k := t.2.2; set j := t.2.1
    rcases hl k with ⟨hlen, a, b, p, hsum, hget⟩
    have hlen_lst : (lst t).length = n := by dsimp [lst]; split_ifs <;> simp [k, hlen]
    cases hb : t.1
    · refine ⟨hlen_lst, Function.update a j (a j + 1), b, p, ?_, fun i => ?_⟩
      · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
        have hrest : ∑ i ∈ Finset.univ.erase j, (Function.update a j (a j + 1) i + b i) =
            ∑ i ∈ Finset.univ.erase j, (a i + b i) :=
          Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
        rw [hrest, ← hsum, ← Finset.add_sum_erase Finset.univ (fun i => a i + b i) (Finset.mem_univ j)]; ring
      · have hlst_eq : lst t = (l k).set j.1 ((l k).get (j.cast (hl k).choose.symm)).partial1 := by
          dsimp only [lst, k, j]; rw [hb]; rfl
        rw [List.get_eq_getElem]; simp only [Fin.val_cast]
        change ((lst t)[i.1]'(by rw [hlen_lst]; exact i.2)).fn = _
        simp_rw [hlst_eq]
        by_cases hij : i = j
        · subst hij
          rw [List.getElem_set_self, Function.update_self]
          change ((l k).get (j.cast (hl k).choose.symm)).fn.partial1 = _
          have hgi := hget j
          have hcast_eq : (j.cast (hl k).choose.symm) = j.cast hlen.symm := Fin.ext rfl
          rw [hcast_eq, hgi, PosTestFnR2.partial1_translate, gevreyScaledBump_partialIter_partial1]
        · have hne : j.1 ≠ i.1 := fun h => hij (Fin.ext h.symm)
          rw [List.getElem_set_ne hne, Function.update_of_ne hij]
          have hgi := hget i; rw [List.get_eq_getElem] at hgi; simpa using hgi
    · refine ⟨hlen_lst, a, Function.update b j (b j + 1), p, ?_, fun i => ?_⟩
      · rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), Function.update_self]
        have hrest : ∑ i ∈ Finset.univ.erase j, (a i + Function.update b j (b j + 1) i) =
            ∑ i ∈ Finset.univ.erase j, (a i + b i) :=
          Finset.sum_congr rfl fun i hi => by rw [Function.update_of_ne (Finset.mem_erase.mp hi).1]
        rw [hrest, ← hsum, ← Finset.add_sum_erase Finset.univ (fun i => a i + b i) (Finset.mem_univ j)]; ring
      · have hlst_eq : lst t = (l k).set j.1 ((l k).get (j.cast (hl k).choose.symm)).partial2 := by
          dsimp only [lst, k, j]; rw [hb]; rfl
        rw [List.get_eq_getElem]; simp only [Fin.val_cast]
        change ((lst t)[i.1]'(by rw [hlen_lst]; exact i.2)).fn = _
        simp_rw [hlst_eq]
        by_cases hij : i = j
        · subst hij
          rw [List.getElem_set_self, Function.update_self]
          change ((l k).get (j.cast (hl k).choose.symm)).fn.partial2 = _
          have hgi := hget j
          have hcast_eq : (j.cast (hl k).choose.symm) = j.cast hlen.symm := Fin.ext rfl
          rw [hcast_eq, hgi, PosTestFnR2.partial2_translate, gevreyScaledBump_partialIter_partial2]
        · have hne : j.1 ≠ i.1 := fun h => hij (Fin.ext h.symm)
          rw [List.getElem_set_ne hne, Function.update_of_ne hij]
          have hgi := hget i; rw [List.get_eq_getElem] at hgi; simpa using hgi

lemma hasGevreyBound_derivLCIter {ε : ℝ} {hε : 0 < ε} {n deg : ℕ} {weight : ℝ} {P : CPosPolyR2}
    (hP : HasGevreyBound ε hε n deg weight P) (a b : ℕ) :
    HasGevreyBound ε hε n (deg + a + b) ((2 * (n : ℝ)) ^ (a + b) * weight) (CPosPolyR2.derivLCIter a b P) := by
  have hiter (sgn : Bool) : ∀ (r : ℕ),
      HasGevreyBound ε hε n (deg + r) ((2 * (n : ℝ)) ^ r * weight) ((CPosPolyR2.derivLC sgn)^[r] P) := by
    intro r; induction r with
    | zero => simpa using hP
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      convert hasGevreyBound_derivLC ih sgn using 1 <;> ring
  have hb := hiter true b
  have ha : ∀ (r : ℕ),
      HasGevreyBound ε hε n (deg + b + r) ((2 * (n : ℝ)) ^ r * ((2 * (n : ℝ)) ^ b * weight))
        ((CPosPolyR2.derivLC false)^[r] ((CPosPolyR2.derivLC true)^[b] P)) := by
    intro r; induction r with
    | zero => simpa using hb
    | succ r ih =>
      rw [Function.iterate_succ_apply']
      convert hasGevreyBound_derivLC ih false using 1 <;> ring
  have hres := ha a
  rw [show deg + b + a = deg + a + b by omega, show (2 * (n : ℝ)) ^ a * ((2 * (n : ℝ)) ^ b * weight) =
    (2 * (n : ℝ)) ^ (a + b) * weight by rw [pow_add]; ring] at hres
  exact hres

lemma hasGevreyBound_regStatePoly (ε : ℝ) (hε : 0 < ε) :
    ∀ (d : ℕ) (α β : Fin d → ℕ) (τ : Fin d → ℝ) (hτ : ∀ j, 0 < τ j) (y : Fin d → ℝ),
      HasGevreyBound ε hε (d + 1) (∑ j : Fin d, (α j + β j))
        ((2 * ((d + 1 : ℕ) : ℝ)) ^ (∑ j : Fin d, (α j + β j)))
        (regStatePoly ε hε d α β τ hτ y)
  | 0, _, _, _, _, _ => by simpa [regStatePoly] using hasGevreyBound_base ε hε
  | d + 1, α, β, τ, hτ, y => by
    have htail := hasGevreyBound_regStatePoly ε hε d (fun j => α j.succ) (fun j => β j.succ)
      (fun j => τ j.succ) (fun j => hτ j.succ) (fun j => y j.succ)
    have hd := hasGevreyBound_derivLCIter htail (α 0) (β 0)
    have hsh := hasGevreyBound_timeShift (hasGevreyBound_spaceShift hd (y 0)) (hτ 0).le
    have hpre := hasGevreyBound_prependPrefix hsh 1
    have hsum : (∑ j : Fin d, (α j.succ + β j.succ)) + α 0 + β 0 = ∑ j : Fin (d + 1), (α j + β j) := by
      rw [Fin.sum_univ_succ]; omega
    have hw : (2 * ((d + 1 : ℕ) : ℝ)) ^ (α 0 + β 0) *
        (2 * ((d + 1 : ℕ) : ℝ)) ^ (∑ j : Fin d, (α j.succ + β j.succ)) ≤
        (2 * ((d + 2 : ℕ) : ℝ)) ^ (∑ j : Fin (d + 1), (α j + β j)) := by
      rw [← pow_add, show α 0 + β 0 + ∑ j : Fin d, (α j.succ + β j.succ) = ∑ j : Fin (d + 1), (α j + β j) by
        rw [Fin.sum_univ_succ]]
      exact pow_le_pow_left₀ (by positivity) (by push_cast; linarith) _
    rcases hpre with ⟨K, c, l, hP, hcw, hl⟩
    refine ⟨K, c, l, by simpa [regStatePoly] using hP, hcw.trans hw, fun k => ?_⟩
    rcases hl k with ⟨hlen, a, b, p, hs, hg⟩
    have hlen' : (l k).length = d + 1 + 1 := by omega
    refine ⟨hlen', fun i => a (i.cast (by omega)), fun i => b (i.cast (by omega)),
      fun i => p (i.cast (by omega)), ?_, fun i => hg (i.cast (by omega))⟩
    rw [← hsum, ← hs]
    exact Finset.sum_equiv (finCongr (by omega)) (by simp) fun _ _ => rfl

end

end SymmetryPhysics.QFT2D.Phi42D
