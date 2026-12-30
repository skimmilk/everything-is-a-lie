/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975.OS1975HilbertSemigroup
import Mathlib.Analysis.Convex.Cone.Extension

/-!
# Hahn–Banach Extension and Translation-Invariant Factorization on `𝒮₀(ℝ^{4n})`

Provides the functional-analytic tools for working with Euclidean Schwinger distributions defined
exclusively on `𝒮₀(ℝ^{4n})`:

1. **`exists_s0_continuous_extension`:** Via the Hahn–Banach theorem (`exists_extension_of_le_sublinear`),
   every continuous linear functional `W : S0Config n →L[ℂ] ℂ` admits a continuous linear extension
   `W̃ : SchwartzConfig n →L[ℂ] ℂ` agreeing with `W` on `S0Config n` (no symmetry or positivity is
   assumed or claimed for `W̃` outside `S0Config n`).
2. **Difference-Variable Coincidence-Free Space (`ZeroAtDiffCoincidences m`, `S0DiffConfig m`):**
   The closed subspace of `SchwartzConfig m` vanishing with all derivatives on every partial-sum
   diagonal `∑_{a ≤ j < b} ξ_j = 0` (`a < b : Fin (m + 1)`), with closure under `diffLift`,
   `diffMarginal`, `so4ConfigSchwartz`, and `adjSwapDiffSchwartz`, and automatic containment of all
   positive-time-supported and diagonal-disjoint test functions.
3. **Translation-Invariant Factorization on `𝒮₀` (`translation_invariant_factorization_S0`):**
   Every translation-invariant `W : S0Config (m + 1) →L[ℂ] ℂ` factors through
   `W_diff := W.comp (diffLiftS0CLM m unitGauss4D) : S0DiffConfig m →L[ℂ] ℂ` on ALL `Φ : S0Config (m + 1)`:
   `W Φ = W_diff ⟨diffMarginal m Φ.1, diffMarginal_mem_zeroAtDiffCoincidences Φ.2⟩`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.WightmanReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
open MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical NNReal Matrix

noncomputable section

/-! ### Section 1: Hahn–Banach Continuous Linear Extension from `S0Config n` to `SchwartzConfig n` -/

/-- Every continuous linear functional `W : S0Config n →L[ℂ] ℂ` extends to a continuous linear
functional `W̃ : SchwartzConfig n →L[ℂ] ℂ` agreeing with `W` on `S0Config n`. -/
theorem exists_s0_continuous_extension {n : ℕ} (W : S0Config n →L[ℂ] ℂ) :
    ∃ Wext : SchwartzConfig n →L[ℂ] ℂ, ∀ Φ : S0Config n, Wext Φ.1 = W Φ := by
  have hws := schwartz_withSeminorms ℂ (Fin n → Momentum) ℂ
  have hws_sub : WithSeminorms ((schwartzSeminormFamily ℂ (Fin n → Momentum) ℂ).comp
      (ZeroAtCoincidences n).subtype) :=
    Topology.IsInducing.subtypeVal.withSeminorms hws
  obtain ⟨s, C, -, hC⟩ := Seminorm.bound_of_continuous hws_sub
    ((normSeminorm ℂ ℂ).comp W.toLinearMap) (continuous_norm.comp W.continuous)
  let q : Seminorm ℂ (SchwartzConfig n) := s.sup (schwartzSeminormFamily ℂ (Fin n → Momentum) ℂ)
  let N : SchwartzConfig n → ℝ := fun Φ => (C : ℝ) * q Φ
  have hsup_eq_gen : ∀ (t : Finset (ℕ × ℕ)) (Φ : S0Config n),
      (t.sup ((schwartzSeminormFamily ℂ (Fin n → Momentum) ℂ).comp (ZeroAtCoincidences n).subtype)) Φ =
        (t.sup (schwartzSeminormFamily ℂ (Fin n → Momentum) ℂ)) Φ.1 := fun t Φ => by
    induction t using Finset.induction_on with
    | empty => simp
    | insert a t ha ih =>
      rw [Finset.sup_insert, Finset.sup_insert, Seminorm.sup_apply, Seminorm.sup_apply, ih]; rfl
  have hW_le (Φ : S0Config n) : ‖W Φ‖ ≤ N Φ.1 := by
    have h1 : ‖W Φ‖ ≤ (C • s.sup ((schwartzSeminormFamily ℂ (Fin n → Momentum) ℂ).comp
        (ZeroAtCoincidences n).subtype)) Φ := Seminorm.le_def.mp hC Φ
    simpa only [smul_apply, NNReal.smul_def, smul_eq_mul, hsup_eq_gen s Φ, N, q] using h1
  let f : SchwartzConfig n →ₗ.[ℝ] ℝ :=
    { domain := (ZeroAtCoincidences n).restrictScalars ℝ
      toFun :=
        { toFun := fun Φ => (W ⟨Φ.1, Φ.2⟩).re
          map_add' := fun Φ Ψ => by
            have hadd : (⟨(Φ + Ψ).1, (Φ + Ψ).2⟩ : S0Config n) = ⟨Φ.1, Φ.2⟩ + ⟨Ψ.1, Ψ.2⟩ := rfl
            rw [hadd, map_add, Complex.add_re]
          map_smul' := fun r Φ => by
            have hsm : (⟨(r • Φ).1, (r • Φ).2⟩ : S0Config n) = (r : ℂ) • ⟨Φ.1, Φ.2⟩ := by
              apply Subtype.ext; ext x; simp [Complex.real_smul]
            rw [hsm, map_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
              zero_mul, sub_zero, RingHom.id_apply, smul_eq_mul] } }
  have hN_hom : ∀ c : ℝ, 0 < c → ∀ Φ, N (c • Φ) = c * N Φ := fun c hc Φ => by
    dsimp only [N]
    have hsm : c • Φ = (c : ℂ) • Φ := by ext x; simp [Complex.real_smul]
    rw [hsm, map_smul_eq_mul, Complex.norm_real, Real.norm_of_nonneg hc.le]; ring
  have hN_add : ∀ Φ Ψ, N (Φ + Ψ) ≤ N Φ + N Ψ := fun Φ Ψ => by
    dsimp only [N]
    calc (C : ℝ) * q (Φ + Ψ) ≤ (C : ℝ) * (q Φ + q Ψ) :=
          mul_le_mul_of_nonneg_left (map_add_le_add q Φ Ψ) C.coe_nonneg
      _ = (C : ℝ) * q Φ + (C : ℝ) * q Ψ := by ring
  have hf_le : ∀ Φ : f.domain, f Φ ≤ N Φ := fun Φ =>
    (Complex.re_le_norm _).trans (hW_le ⟨Φ.1, Φ.2⟩)
  obtain ⟨g, hg_ext, hg_le⟩ := exists_extension_of_le_sublinear f N hN_hom hN_add hf_le
  let Wext_lin : SchwartzConfig n →ₗ[ℂ] ℂ :=
    { toFun := fun Φ => (g Φ : ℂ) - I * (g (I • Φ) : ℂ)
      map_add' := fun Φ Ψ => by
        rw [smul_add, map_add, map_add]; push_cast; ring
      map_smul' := fun c Φ => by
        have hc : c = (c.re : ℂ) + (c.im : ℂ) * I := (Complex.re_add_im c).symm
        have h1 : c • Φ = c.re • Φ + c.im • (I • Φ) := by
          ext x; simp only [smul_apply, add_apply, smul_eq_mul, Complex.real_smul]
          conv_lhs => rw [hc]
          ring
        have h2 : I • (c • Φ) = c.re • (I • Φ) + (-c.im) • Φ := by
          ext x; simp only [smul_apply, add_apply, smul_eq_mul, Complex.real_smul, Complex.ofReal_neg]
          conv_lhs => rw [hc]
          linear_combination (c.im : ℂ) * Φ x * Complex.I_sq
        rw [h2, h1, g.map_add, g.map_add, g.map_smul, g.map_smul, g.map_smul, g.map_smul]
        simp only [smul_eq_mul, RingHom.id_apply, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg]
        conv_rhs => rw [hc]
        linear_combination (g (I • Φ) : ℂ) * (c.im : ℂ) * Complex.I_sq }
  have hWext_bd : ∀ Φ : SchwartzConfig n, ‖Wext_lin Φ‖ ≤ (C : ℝ) * q Φ := fun Φ => by
    by_cases h0 : Wext_lin Φ = 0
    · rw [h0, norm_zero]; exact mul_nonneg C.coe_nonneg (apply_nonneg q Φ)
    · let u : ℂ := star (Wext_lin Φ) / (‖Wext_lin Φ‖ : ℂ)
      have hu_norm : ‖u‖ = 1 := by
        dsimp only [u]
        rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
          div_self (norm_ne_zero_iff.mpr h0)]
      have hre_eq : (Wext_lin (u • Φ)).re = ‖Wext_lin Φ‖ := by
        rw [map_smul, smul_eq_mul]
        have hmul : u * Wext_lin Φ = (‖Wext_lin Φ‖ : ℂ) := by
          dsimp only [u]
          have hconj : star (Wext_lin Φ) * Wext_lin Φ = ((‖Wext_lin Φ‖ : ℂ) * (‖Wext_lin Φ‖ : ℂ)) := by
            rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq]
            push_cast; rfl
          rw [div_mul_eq_mul_div, hconj, mul_div_cancel_right₀ _
            (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0))]
        rw [hmul, Complex.ofReal_re]
      have hg_eq : (Wext_lin (u • Φ)).re = g (u • Φ) := by
        change ((g (u • Φ) : ℂ) - I * (g (I • (u • Φ)) : ℂ)).re = g (u • Φ)
        simp
      calc ‖Wext_lin Φ‖ = g (u • Φ) := by rw [← hre_eq, hg_eq]
        _ ≤ N (u • Φ) := hg_le (u • Φ)
        _ = (C : ℝ) * (‖u‖ * q Φ) := by dsimp only [N]; rw [map_smul_eq_mul]
        _ = (C : ℝ) * q Φ := by rw [hu_norm, one_mul]
  have hWext_cont : Continuous Wext_lin :=
    hws.continuous_of_isBounded (norm_withSeminorms ℂ ℂ) Wext_lin
      fun _ => ⟨s, C, Seminorm.le_def.mpr fun Φ => by
        simpa [Seminorm.comp_apply, NNReal.smul_def, smul_eq_mul, q] using hWext_bd Φ⟩
  refine ⟨⟨Wext_lin, hWext_cont⟩, fun Φ => ?_⟩
  have hre : g Φ.1 = (W Φ).re := hg_ext ⟨Φ.1, Φ.2⟩
  have him : g (I • Φ.1) = -(W Φ).im := by
    have hI := hg_ext ⟨I • Φ.1, (ZeroAtCoincidences n).smul_mem I Φ.2⟩
    have heq : (⟨I • Φ.1, (ZeroAtCoincidences n).smul_mem I Φ.2⟩ : S0Config n) = I • Φ := rfl
    change g (I • Φ.1) = (W ⟨I • Φ.1, (ZeroAtCoincidences n).smul_mem I Φ.2⟩).re at hI
    rw [heq, W.map_smul, smul_eq_mul] at hI
    simpa using hI
  change (g Φ.1 : ℂ) - I * (g (I • Φ.1) : ℂ) = W Φ
  rw [hre, him]
  apply Complex.ext <;> simp

/-! ### Section 2: Difference-Variable Coincidence-Free Space `S0DiffConfig m` -/

/-- Partial sum `∑_{a ≤ j < b} ξ j` in difference coordinates (corresponding to `x b - x a`). -/
def diffPartialSum {m : ℕ} (a b : Fin (m + 1)) (ξ : Fin m → Momentum) : Momentum :=
  ∑ j : Fin m, if a.1 ≤ j.1 ∧ j.1 < b.1 then ξ j else 0

lemma diffPartialSum_diffVec {m : ℕ} (a b : Fin (m + 1)) (hab : a ≤ b)
    (x : Fin (m + 1) → Momentum) :
    diffPartialSum a b (fun j : Fin m => x j.succ - x j.castSucc) = x b - x a := by
  unfold diffPartialSum
  have hstep : ∀ d : ℕ, ∀ (h : a.1 + d < m + 1),
      (∑ j : Fin m, if a.1 ≤ j.1 ∧ j.1 < a.1 + d then x j.succ - x j.castSucc else 0) =
        x ⟨a.1 + d, h⟩ - x a := by
    intro d
    induction d with
    | zero =>
      intro h
      have h0 : ∀ j : Fin m, ¬ (a.1 ≤ j.1 ∧ j.1 < a.1 + 0) := fun j => by omega
      rw [Finset.sum_eq_zero fun j _ => if_neg (h0 j)]
      simp
    | succ d ih =>
      intro h
      have hprev := ih (by omega)
      let j₀ : Fin m := ⟨a.1 + d, by omega⟩
      have hsplit (j : Fin m) :
          (if a.1 ≤ j.1 ∧ j.1 < a.1 + (d + 1) then x j.succ - x j.castSucc else 0) =
            (if a.1 ≤ j.1 ∧ j.1 < a.1 + d then x j.succ - x j.castSucc else 0) +
            (if j = j₀ then x j.succ - x j.castSucc else 0) := by
        by_cases hj : j = j₀
        · subst hj; simp [j₀]
        · have hne : j.1 ≠ a.1 + d := fun heq => hj (Fin.ext heq)
          have hiff : (a.1 ≤ j.1 ∧ j.1 < a.1 + (d + 1)) ↔ (a.1 ≤ j.1 ∧ j.1 < a.1 + d) := by omega
          simp [hj, hiff]
      simp_rw [hsplit]
      rw [Finset.sum_add_distrib, hprev, Finset.sum_ite_eq' Finset.univ j₀, if_pos (Finset.mem_univ j₀)]
      have h1 : j₀.castSucc = ⟨a.1 + d, by omega⟩ := Fin.ext rfl
      have h2 : j₀.succ = ⟨a.1 + (d + 1), h⟩ := Fin.ext (by simp [j₀]; omega)
      rw [h1, h2]; abel
  have hba : a.1 + (b.1 - a.1) = b.1 := Nat.add_sub_cancel' hab
  have hres := hstep (b.1 - a.1) (by omega)
  have hfin : (⟨a.1 + (b.1 - a.1), by omega⟩ : Fin (m + 1)) = b := Fin.ext hba
  rw [hfin] at hres
  simpa only [hba] using hres

/-- The closed `ℂ`-subspace of `SchwartzConfig m` vanishing with all iterated Fréchet derivatives
on every partial-sum diagonal `diffPartialSum a b ξ = 0` (`a < b : Fin (m + 1)`). -/
def ZeroAtDiffCoincidences (m : ℕ) : Submodule ℂ (SchwartzConfig m) :=
  (ZeroAtCoincidences (m + 1)).comap (diffLiftCLM m unitGauss4D).toLinearMap

/-- Subtype `S0DiffConfig m` with its subspace topology. -/
abbrev S0DiffConfig (m : ℕ) : Type := ZeroAtDiffCoincidences m

lemma mem_zeroAtDiffCoincidences_iff {m : ℕ} (G : SchwartzConfig m) :
    G ∈ ZeroAtDiffCoincidences m ↔
      ∀ (a b : Fin (m + 1)), a < b → ∀ (ξ : Fin m → Momentum),
        diffPartialSum a b ξ = 0 → ∀ k : ℕ, iteratedFDeriv ℝ k (⇑G) ξ = 0 := by
  constructor
  · intro hG a b hab ξ hsum k
    let e : (Fin m → Momentum) →L[ℝ] (Fin (m + 1) → Momentum) :=
      (diffCoordEquiv m).symm.toContinuousLinearMap.comp (ContinuousLinearMap.inr ℝ Momentum (Fin m → Momentum))
    have hcomp : (⇑(diffLift m unitGauss4D G) ∘ e) = fun η => unitGauss4D 0 • G η := by
      funext η
      have hcoord : diffCoordEquiv m (e η) = (0, η) := (diffCoordEquiv m).apply_symm_apply (0, η)
      have h0 : (e η) 0 = 0 := congrArg Prod.fst hcoord
      have hd : (fun j : Fin m => (e η) j.succ - (e η) j.castSucc) = η := congrArg Prod.snd hcoord
      change unitGauss4D ((e η) 0) * G (fun j => (e η) j.succ - (e η) j.castSucc) = _
      rw [h0, hd, smul_eq_mul]
    have hdiag : (e ξ) a = (e ξ) b := by
      have hd : (fun j : Fin m => (e ξ) j.succ - (e ξ) j.castSucc) = ξ :=
        congrArg Prod.snd ((diffCoordEquiv m).apply_symm_apply (0, ξ))
      have hdiff := diffPartialSum_diffVec a b hab.le (e ξ)
      rw [hd, hsum] at hdiff
      exact (sub_eq_zero.mp hdiff.symm).symm
    have h0 : iteratedFDeriv ℝ k (⇑(diffLift m unitGauss4D G) ∘ e) ξ = 0 := by
      rw [e.iteratedFDeriv_comp_right (n := k) (((diffLift m unitGauss4D G).smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) ξ (i := k) le_rfl]
      have hG' : diffLift m unitGauss4D G ∈ ZeroAtCoincidences (m + 1) := hG
      rw [hG' a b hab.ne (e ξ) hdiag k]
      ext v; simp
    rw [hcomp, show (fun η => unitGauss4D 0 • G η) = unitGauss4D 0 • (⇑G) from rfl,
      iteratedFDeriv_const_smul_apply ((G.smooth ⊤).contDiffAt.of_le (WithTop.coe_le_coe.mpr le_top))] at h0
    have hu0 : unitGauss4D 0 ≠ 0 := by
      change (((2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹ * ((Real.exp (-eucNormSq 0 / 2) : ℝ) : ℂ) ≠ 0
      apply mul_ne_zero
      · exact inv_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
      · exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
    exact (smul_eq_zero.mp h0).resolve_left hu0
  · intro hG i j hij x hxy k
    suffices hlt : ∀ (a b : Fin (m + 1)), a < b → x a = x b →
        iteratedFDeriv ℝ k (⇑(diffLift m unitGauss4D G)) x = 0 by
      rcases lt_or_gt_of_ne hij with h | h
      · exact hlt i j h hxy
      · exact hlt j i h hxy.symm
    intro a b hab hxab
    let P0 : (Fin (m + 1) → Momentum) →L[ℝ] Momentum :=
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => Momentum) 0
    let Pdiff : (Fin (m + 1) → Momentum) →L[ℝ] (Fin m → Momentum) :=
      (ContinuousLinearMap.snd ℝ Momentum (Fin m → Momentum)).comp (diffCoordEquiv m).toContinuousLinearMap
    have hfun : (⇑(diffLift m unitGauss4D G) : (Fin (m + 1) → Momentum) → ℂ) =
        fun y => (⇑unitGauss4D ∘ P0) y * (⇑G ∘ Pdiff) y := funext fun y => by
      change unitGauss4D (y 0) * G (fun j => y j.succ - y j.castSucc) = _
      rfl
    have hsum0 : diffPartialSum a b (Pdiff x) = 0 := by
      change diffPartialSum a b (fun j => x j.succ - x j.castSucc) = 0
      rw [diffPartialSum_diffVec a b hab.le x, hxab, sub_self]
    have hG_zero (r : ℕ) : iteratedFDeriv ℝ r (⇑G ∘ Pdiff) x = 0 := by
      rw [Pdiff.iteratedFDeriv_comp_right (n := r) ((G.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) x (i := r) le_rfl,
        hG a b hab (Pdiff x) hsum0 r]
      ext v; simp
    have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := k) (N := (⊤ : ℕ∞))
      ((unitGauss4D.smooth ⊤).comp P0.contDiff) ((G.smooth ⊤).comp Pdiff.contDiff) x (by exact_mod_cast le_top)
    rw [hfun]
    have hsum_zero : (∑ r ∈ Finset.range (k + 1),
        (k.choose r : ℝ) * ‖iteratedFDeriv ℝ r (⇑unitGauss4D ∘ P0) x‖ *
          ‖iteratedFDeriv ℝ (k - r) (⇑G ∘ Pdiff) x‖) = 0 :=
      Finset.sum_eq_zero fun r _ => by rw [hG_zero (k - r), norm_zero, mul_zero]
    rw [hsum_zero] at hleib
    exact norm_eq_zero.mp (le_antisymm hleib (norm_nonneg _))

lemma diffLift_mem_zeroAtCoincidences {m : ℕ} (F₀ : TestFn4D) {G : SchwartzConfig m}
    (hG : G ∈ ZeroAtDiffCoincidences m) : diffLift m F₀ G ∈ ZeroAtCoincidences (m + 1) := by
  have hG' := (mem_zeroAtDiffCoincidences_iff G).mp hG
  intro i j hij x hxy k
  suffices hlt : ∀ (a b : Fin (m + 1)), a < b → x a = x b →
      iteratedFDeriv ℝ k (⇑(diffLift m F₀ G)) x = 0 by
    rcases lt_or_gt_of_ne hij with h | h
    · exact hlt i j h hxy
    · exact hlt j i h hxy.symm
  intro a b hab hxab
  let P0 : (Fin (m + 1) → Momentum) →L[ℝ] Momentum :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (m + 1) => Momentum) 0
  let Pdiff : (Fin (m + 1) → Momentum) →L[ℝ] (Fin m → Momentum) :=
    (ContinuousLinearMap.snd ℝ Momentum (Fin m → Momentum)).comp (diffCoordEquiv m).toContinuousLinearMap
  have hfun : (⇑(diffLift m F₀ G) : (Fin (m + 1) → Momentum) → ℂ) =
      fun y => (⇑F₀ ∘ P0) y * (⇑G ∘ Pdiff) y := funext fun y => rfl
  have hsum0 : diffPartialSum a b (Pdiff x) = 0 := by
    change diffPartialSum a b (fun j => x j.succ - x j.castSucc) = 0
    rw [diffPartialSum_diffVec a b hab.le x, hxab, sub_self]
  have hG_zero (r : ℕ) : iteratedFDeriv ℝ r (⇑G ∘ Pdiff) x = 0 := by
    rw [Pdiff.iteratedFDeriv_comp_right (n := r) ((G.smooth ⊤).of_le (WithTop.coe_le_coe.mpr le_top)) x (i := r) le_rfl,
      hG' a b hab (Pdiff x) hsum0 r]
    ext v; simp
  have hleib := norm_iteratedFDeriv_mul_le (𝕜 := ℝ) (n := k) (N := (⊤ : ℕ∞))
    ((F₀.smooth ⊤).comp P0.contDiff) ((G.smooth ⊤).comp Pdiff.contDiff) x (by exact_mod_cast le_top)
  rw [hfun]
  have hsum_zero : (∑ r ∈ Finset.range (k + 1),
      (k.choose r : ℝ) * ‖iteratedFDeriv ℝ r (⇑F₀ ∘ P0) x‖ *
        ‖iteratedFDeriv ℝ (k - r) (⇑G ∘ Pdiff) x‖) = 0 :=
    Finset.sum_eq_zero fun r _ => by rw [hG_zero (k - r), norm_zero, mul_zero]
  rw [hsum_zero] at hleib
  exact norm_eq_zero.mp (le_antisymm hleib (norm_nonneg _))

/-- Continuous linear map `S0DiffConfig m →L[ℂ] S0Config (m + 1)` lifting by `F₀`. -/
def diffLiftS0CLM (m : ℕ) (F₀ : TestFn4D) : S0DiffConfig m →L[ℂ] S0Config (m + 1) where
  toFun G := ⟨diffLift m F₀ G.1, diffLift_mem_zeroAtCoincidences F₀ G.2⟩
  map_add' G₁ G₂ := Subtype.ext (map_add (diffLiftCLM m F₀) G₁.1 G₂.1)
  map_smul' c G := Subtype.ext (map_smul (diffLiftCLM m F₀) c G.1)
  cont := ((diffLiftCLM m F₀).continuous.comp continuous_subtype_val).subtype_mk _

lemma mem_zeroAtDiffCoincidences_of_posTime {m : ℕ} {G : SchwartzConfig m}
    (hsupp : ∀ ξ : Fin m → Momentum, G ξ ≠ 0 → ∀ j : Fin m, 0 < ξ j 0) :
    G ∈ ZeroAtDiffCoincidences m := by
  change diffLift m unitGauss4D G ∈ ZeroAtCoincidences (m + 1)
  refine mem_zeroAtCoincidences_of_strictlyTimeOrdered fun x hx => ?_
  by_contra hne
  have hGne : G (fun j => x j.succ - x j.castSucc) ≠ 0 := fun h0 =>
    hne (by rw [diffLift_apply, h0, mul_zero])
  have hpos := hsupp _ hGne
  apply hx; intro a b hab
  have hstep : ∀ d : ℕ, ∀ (a : Fin (m + 1)) (h : a.1 + d < m + 1),
      0 < d → x a 0 < x ⟨a.1 + d, h⟩ 0 := by
    intro d
    induction d with
    | zero => intro _ _ hd; exact absurd hd (lt_irrefl 0)
    | succ d ih =>
      intro a h _
      have h1 := hpos ⟨a.1 + d, by omega⟩
      simp only [Pi.sub_apply] at h1
      have hlt1 : x ⟨a.1 + d, by omega⟩ 0 < x ⟨a.1 + (d + 1), h⟩ 0 := by
        have hc : (⟨a.1 + d, by omega⟩ : Fin m).castSucc = ⟨a.1 + d, by omega⟩ := Fin.ext rfl
        have hs : (⟨a.1 + d, by omega⟩ : Fin m).succ = ⟨a.1 + (d + 1), h⟩ := Fin.ext (by simp; omega)
        rw [hc, hs] at h1; linarith
      rcases Nat.eq_zero_or_pos d with rfl | hd
      · exact hlt1
      · exact (ih a (by omega) hd).trans hlt1
  have hgt := hstep (b.1 - a.1) a (by have : a.1 < b.1 := hab; omega) (Nat.sub_pos_of_lt hab)
  have hbfin : (⟨a.1 + (b.1 - a.1), by have : a.1 < b.1 := hab; omega⟩ : Fin (m + 1)) = b :=
    Fin.ext (by have : a.1 < b.1 := hab; dsimp; omega)
  rwa [hbfin] at hgt

/-- Any `G : SchwartzConfig m` vanishing outside a closed set `K` disjoint from all partial-sum
diagonals `diffPartialSum a b ξ = 0` (`a < b`) lies in `ZeroAtDiffCoincidences m`. -/
lemma mem_zeroAtDiffCoincidences_of_closed_disjoint {m : ℕ} {G : SchwartzConfig m}
    {K : Set (Fin m → Momentum)} (hK_closed : IsClosed K)
    (hG_supp : ∀ ξ, G ξ ≠ 0 → ξ ∈ K)
    (hK_disj : ∀ ξ ∈ K, ∀ (a b : Fin (m + 1)), a < b → diffPartialSum a b ξ ≠ 0) :
    G ∈ ZeroAtDiffCoincidences m := by
  rw [mem_zeroAtDiffCoincidences_iff]
  intro a b hab ξ hsum k
  have hnotin : ξ ∉ K := fun hmem => hK_disj ξ hmem a b hab hsum
  have hev : (⇑G : (Fin m → Momentum) → ℂ) =ᶠ[𝓝 ξ] (fun _ => (0 : ℂ)) :=
    Filter.eventually_of_mem (hK_closed.isOpen_compl.mem_nhds hnotin) fun η hη =>
      by_contra fun hne => hη (hG_supp η hne)
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_fun_zero, Pi.zero_apply]

lemma eucNormSq_so4_transpose_s0 (R : SO4) (u : Momentum) : eucNormSq (R.1ᵀ *ᵥ u) = eucNormSq u := by
  have hdot (v : Momentum) : eucNormSq v = dotProduct v v := by
    simp [eucNormSq, dotProduct, Fin.sum_univ_four, sq]
  rw [hdot, hdot, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, Matrix.mulVec_mulVec]
  have hRR : R.1 * R.1ᵀ = 1 := R.2.1.2
  rw [hRR, Matrix.one_mulVec]

lemma unitGauss4D_so4_transpose_s0 (R : SO4) (u : Momentum) :
    unitGauss4D (R.1ᵀ *ᵥ u) = unitGauss4D u := by
  change (((2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹ * ((Real.exp (-eucNormSq (R.1ᵀ *ᵥ u) / 2) : ℝ) : ℂ) =
    (((2 * Real.pi) ^ 2 : ℝ) : ℂ)⁻¹ * ((Real.exp (-eucNormSq u / 2) : ℝ) : ℂ)
  rw [eucNormSq_so4_transpose_s0]

lemma so4ConfigSchwartz_mem_zeroAtDiffCoincidences {m : ℕ} (R : SO4) {G : SchwartzConfig m}
    (hG : G ∈ ZeroAtDiffCoincidences m) : so4ConfigSchwartz m R G ∈ ZeroAtDiffCoincidences m := by
  change diffLift m unitGauss4D (so4ConfigSchwartz m R G) ∈ ZeroAtCoincidences (m + 1)
  have hlift : diffLift m unitGauss4D (so4ConfigSchwartz m R G) =
      so4ConfigSchwartz (m + 1) R (diffLift m unitGauss4D G) := by
    ext x
    rw [so4ConfigSchwartz_apply, diffLift_apply, diffLift_apply, so4ConfigSchwartz_apply,
      unitGauss4D_so4_transpose_s0]
    congr 2; funext j; exact Matrix.mulVec_sub R.1ᵀ (x j.succ) (x j.castSucc)
  rw [hlift]
  exact so4ConfigSchwartz_mem_zeroAtCoincidences R hG

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
