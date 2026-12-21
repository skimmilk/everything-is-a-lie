/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E8.AllWeightChars

/-!
# `E₈` Exterior/Symmetric Square Ring, Concrete `CompactE8` Group Characters, and `Spin(16)/ℤ₂` & `(E₆ × SU(3))/ℤ₃` Branching

Builds on `CompactE8AllWeightChars` to prove:
1. Exact Adams operation `e8Char248 (2 • θ) = 1 - e8Char248 θ + χ_{3875} θ + χ_{27000} θ - χ_{30380} θ`,
   yielding the exact exterior and symmetric square decompositions on `T⁸`:
   - `Λ²(248) = 248 ⊕ 30380` (`dim 30628`)
   - `Sym²(248) = 1 ⊕ 3875 ⊕ 27000` (`dim 30876`)
2. Concrete continuous conjugation-invariant `CompactE8` group characters (`e8GroupChar248`,
   `e8PowerTrace k`, `e8GroupExt2Char`, `e8GroupSym2Char`) matching `e8WeylChar` identically on `e8Torus`.
3. Exact maximal-subgroup character branchings on `e8Torus`:
   - `E₈ → Spin(16)/ℤ₂`: `248 = 120 ⊕ 128`, evaluating to `120 - 128 = -8` on `e8SO16Inv`.
   - `E₈ → (E₆ × SU(3))/ℤ₃`: `248 = (78, 1) ⊕ (1, 8) ⊕ (27, 3) ⊕ (27̄, 3̄)`, evaluating to
     `78 + 8 - 81 = 5` at the central `ℤ₃` element `(0, 2π/3, 2π/3)`.
-/

namespace EverythingIsALie.CompactLie.E8Chars
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.E6 EverythingIsALie.CompactLie.E7
open EverythingIsALie.CompactLie.E8 EverythingIsALie.CompactLie.E8Group
open EverythingIsALie.Lie.E8AdjointRepBridge EverythingIsALie.Lie.SOEvenSpinorRepBridge
noncomputable section

/-! ### 1. Exact Adams `ψ²(χ_{248})`, `Λ²(248) = 248 ⊕ 30380`, and `Sym²(248) = 1 ⊕ 3875 ⊕ 27000` -/

private lemma e8WeylAlt_zero_of_orth_root {s : Fin 8 → ℤ} (h0 : ∃ β ∈ CompactE8.e8Roots, e8Inner β s = 0) (θ : Fin 8 → ℝ) :
    e8WeylAlt s θ = 0 := by
  obtain ⟨w, hw_dom⟩ := e8_exists_dom_in_orbit s
  have hnotst : ¬ e8CompactWeylData.IsStrictDom (w • s) := fun hst => by
    obtain ⟨β, hβ, hdot⟩ := h0
    have hwβ : w • β ∈ CompactE8.e8Roots := e8Weyl_mem_roots w hβ
    have hdot' : e8Inner (w • β) (w • s) = 0 := by rw [e8Inner_smul, hdot]
    have hws_pos (i : Fin 8) : 0 < (w • s) i := by simpa [e8CompactWeylData, e8SimpleCoroots] using hst i
    have hnorm : (w • β) ⬝ᵥ (e8Gram *ᵥ (w • β)) = 2 := (e8_mem_roots_of_norm2 _).mpr hwβ
    have hne : e8Gram *ᵥ (w • β) ≠ 0 := fun h => by rw [h, dotProduct_zero] at hnorm; norm_num at hnorm
    rw [e8Inner_comm, e8Inner] at hdot'
    rw [← e8_root_partition_and_positivity.2.2.2.2.1] at hwβ
    rcases Finset.mem_union.mp hwβ with hp | hn
    · have hnn := e8_root_partition_and_positivity.2.2.2.2.2.2.1 _ hp
      obtain ⟨j, hj⟩ : ∃ j : Fin 8, 0 < (e8Gram *ᵥ (w • β)) j := by
        by_contra hall; push Not at hall; exact hne (funext fun i => le_antisymm (hall i) (hnn i))
      exact absurd hdot' (ne_of_gt (Finset.sum_pos' (fun i _ => mul_nonneg (le_of_lt (hws_pos i)) (hnn i))
        ⟨j, Finset.mem_univ j, mul_pos (hws_pos j) hj⟩))
    · have hnp := e8_root_partition_and_positivity.2.2.2.2.2.2.2 _ hn
      obtain ⟨j, hj⟩ : ∃ j : Fin 8, (e8Gram *ᵥ (w • β)) j < 0 := by
        by_contra hall; push Not at hall; exact hne (funext fun i => le_antisymm (hnp i) (hall i))
      have hp' : 0 < ∑ i : Fin 8, (w • s) i * (-(e8Gram *ᵥ (w • β)) i) :=
        Finset.sum_pos' (fun i _ => mul_nonneg (le_of_lt (hws_pos i)) (by linarith [hnp i]))
          ⟨j, Finset.mem_univ j, mul_pos (hws_pos j) (by linarith)⟩
      have hsum : ∑ i : Fin 8, (w • s) i * (-(e8Gram *ᵥ (w • β)) i) = -((w • s) ⬝ᵥ (e8Gram *ᵥ (w • β))) := by
        simp [dotProduct, Finset.sum_neg_distrib]
      exact absurd hdot' (ne_of_lt (by linarith))
  obtain ⟨i, hi⟩ : ∃ i : Fin 8, (w • s) i = 0 := by
    by_contra hall; push Not at hall
    exact hnotst fun i => by simpa [e8CompactWeylData, e8SimpleCoroots] using lt_of_le_of_ne (hw_dom i) (Ne.symm (hall i))
  have h0' : e8AlgAlt (w • s) = 0 := e8AlgAlt_eq_zero_of_odd_fix (w := e8Refl i) (by rw [e8Refl_mulVec, hi, zero_smul, sub_zero]) (e8Refl_sign i)
  rw [e8AlgAlt_smul] at h0'; have h0s := congrArg ((e8WeylSign w : ℤ) • ·) h0'
  rw [smul_smul, e8_sign_sq, one_smul, smul_zero] at h0s; rw [← e8AlgEval_algAlt, h0s, map_zero]

private lemma e8WeylAlt_smul_eq (w : E8Weyl) {a b : Fin 8 → ℤ} (h : w • a = b) (θ : Fin 8 → ℝ) :
    e8WeylAlt b θ = ((e8WeylSign w : ℤ) : ℂ) * e8WeylAlt a θ := by
  rw [← h, ← e8AlgEval_algAlt, e8AlgAlt_smul, e8AlgEval_smul, e8AlgEval_algAlt]

/-- The `14` positive `E₈` roots of height `2` or `4`, which suffice to witness every singular `ρ + 2α`. -/
private def e8Ht24Roots : List (Fin 8 → ℤ) :=
  [![-1, -1, 1, 1, -1, 0, 0, 0], ![0, -1, -1, 1, 1, -1, 0, 0], ![0, 0, 0, -1, 1, 1, -1, 0],
   ![0, 0, 0, 0, -1, 1, 1, -1], ![0, 0, 0, 0, 0, -1, 1, 1], ![0, 1, -1, 1, -1, 0, 0, 0],
   ![1, 0, 1, -1, 0, 0, 0, 0], ![-1, -1, 1, 0, 0, 1, -1, 0], ![-1, 1, 1, -1, 1, -1, 0, 0],
   ![0, -1, -1, 1, 0, 0, 1, -1], ![0, 0, 0, -1, 1, 0, 0, 1], ![0, 1, -1, 0, 0, 1, -1, 0],
   ![1, -1, 0, 0, 1, -1, 0, 0], ![1, 1, 0, 0, -1, 0, 0, 0]]

/-- The `11` roots `α ∈ Φ(E₈)` for which `ρ + 2α` is regular. -/
private def e8Adams2RegList : List (Fin 8 → ℤ) :=
  [e8Omega7, ![0, 0, 0, 0, 0, 0, 1, -1], ![1, -1, -1, 1, 0, 0, 0, 0], ![0, -1, 0, 1, -1, 1, -1, 1],
   ![-1, 0, -1, 1, 0, 0, 0, 0], ![0, -1, 1, -1, 1, 0, 0, 0], ![1, 1, -1, -1, 1, 0, 0, 0],
   ![0, 1, 1, -1, -1, 1, 0, 0], ![0, 0, 0, 1, -1, -1, 1, 0], ![0, 0, 0, 0, 1, -1, -1, 1],
   ![0, 0, 0, 0, 0, 1, -1, -1]]

/-- **Exact Adams `ψ²`, Exterior Square `Λ²(248) = 248 ⊕ 30380`, and Symmetric Square `Sym²(248) = 1 ⊕ 3875 ⊕ 27000`** on `T⁸`. -/
theorem e8_char248_adams2_ext2_sym2 (θ : Fin 8 → ℝ) :
    (e8Char248 (2 • θ) = 1 - e8Char248 θ + e8WeylChar ![1, 0, 0, 0, 0, 0, 0, 0] θ +
      e8WeylChar ![0, 0, 0, 0, 0, 0, 0, 2] θ - e8WeylChar ![0, 0, 0, 0, 0, 0, 1, 0] θ) ∧
    ((e8Char248 θ ^ 2 - e8Char248 (2 • θ)) / 2 = e8Char248 θ + e8WeylChar ![0, 0, 0, 0, 0, 0, 1, 0] θ) ∧
    ((e8Char248 θ ^ 2 + e8Char248 (2 • θ)) / 2 =
      1 + e8WeylChar ![1, 0, 0, 0, 0, 0, 0, 0] θ + e8WeylChar ![0, 0, 0, 0, 0, 0, 0, 2] θ) := by
  have hC248 : Continuous e8Char248 := continuous_const.add (continuous_finsetSum _ fun c _ => continuous_torusChar 8 c)
  have hht_mem : ∀ β ∈ e8Ht24Roots, β ∈ CompactE8.e8Roots := fun β hβ =>
    (e8_mem_roots_of_norm2 β).mp ((show ∀ b ∈ e8Ht24Roots, b ⬝ᵥ (e8Gram *ᵥ b) = 2 by decide) β hβ)
  have hreg_sub : e8Adams2RegList.toFinset ⊆ CompactE8.e8Roots := fun r hr =>
    (e8_mem_roots_of_norm2 r).mp ((show ∀ c ∈ e8Adams2RegList, c ⬝ᵥ (e8Gram *ᵥ c) = 2 by decide) r (List.mem_toFinset.mp hr))
  have hsing_all : ∀ c ∈ CompactE8.e8Roots, c ∉ e8Adams2RegList.toFinset →
      ∃ β ∈ e8Ht24Roots, e8Inner β (e8Rho + (2 : ℤ) • c) = 0 := fun c hc hnr => by
    have hnotL : c ∉ e8Adams2RegList := fun h => hnr (List.mem_toFinset.mpr h)
    have hchk (P : List (Fin 8 → ℤ)) (hP : ∀ x ∈ P, x ∈ e8Adams2RegList ∨ ∃ β ∈ e8Ht24Roots, e8Inner β (e8Rho + (2 : ℤ) • x) = 0)
        (hx : c ∈ P) : ∃ β ∈ e8Ht24Roots, e8Inner β (e8Rho + (2 : ℤ) • c) = 0 := (hP c hx).resolve_left hnotL
    rw [CompactE8.e8Roots, List.mem_toFinset, e8RootsList] at hc
    simp only [e8Roots0List, e7RootsList, List.map_append, List.mem_append, List.mem_singleton] at hc
    rcases hc with ((((rfl | h1) | ((h0 | hp2) | hm2)) | hm1) | rfl)
    · exact hchk [e8Omega7] (by decide) (by simp)
    · exact hchk e8RootsP1List (by decide) h1
    · exact hchk (e7Roots0List.map fun a => e8FromE7Q a 0) (by decide) h0
    · exact hchk (e7RootsP2List.map fun a => e8FromE7Q a 0) (by decide) hp2
    · exact hchk (e7RootsM2List.map fun a => e8FromE7Q a 0) (by decide) hm2
    · exact hchk e8RootsM1List (by decide) hm1
    · exact hchk [-e8Omega7] (by decide) (by simp)
  have hadams (φ : Fin 8 → ℝ) : e8Char248 (2 • φ) = 1 - e8Char248 φ + e8WeylChar ![1, 0, 0, 0, 0, 0, 0, 0] φ +
      e8WeylChar ![0, 0, 0, 0, 0, 0, 0, 2] φ - e8WeylChar ![0, 0, 0, 0, 0, 0, 1, 0] φ :=
    eq_of_e8WeylDenom_mul_eq (f := fun x => e8Char248 (2 • x))
      (g := fun x => 1 - e8Char248 x + e8WeylChar ![1, 0, 0, 0, 0, 0, 0, 0] x +
        e8WeylChar ![0, 0, 0, 0, 0, 0, 0, 2] x - e8WeylChar ![0, 0, 0, 0, 0, 0, 1, 0] x)
      (hC248.comp (continuous_const_smul (2 : ℕ)))
      ((((continuous_const.sub hC248).add (e8WeylChar_props _).1).add (e8WeylChar_props _).1).sub (e8WeylChar_props _).1)
      (fun x => by
        let S2 : Finset (Fin 8 → ℤ) := CompactE8.e8Roots.image (fun c => (2 : ℤ) • c)
        have hinj : Function.Injective (fun c : Fin 8 → ℤ => (2 : ℤ) • c) := fun a b h => funext fun i => by
          have hi := congrFun h i; simp only [Pi.smul_apply, smul_eq_mul] at hi; omega
        have h2e (c : Fin 8 → ℤ) : torusChar 8 c (2 • x) = torusChar 8 ((2 : ℤ) • c) x := by
          unfold torusChar; refine Finset.prod_congr rfl fun i _ => ?_; congr 1; simp [Pi.smul_apply]; ring
        have hc2 : e8Char248 (2 • x) = 8 + ∑ d ∈ S2, torusChar 8 d x := by
          rw [e8Char248, Finset.sum_image fun a _ b _ h => hinj h]; simp_rw [h2e]
        have hS2_inv (w : E8Weyl) (d : Fin 8 → ℤ) (hd : d ∈ S2) : w • d ∈ S2 := by
          obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hd
          exact Finset.mem_image.mpr ⟨w • c, e8Weyl_mem_roots w hc, by change (2 : ℤ) • (w.val *ᵥ c) = w.val *ᵥ ((2 : ℤ) • c); rw [Matrix.mulVec_smul]⟩
        have hmul2 : e8WeylDenom x * (∑ d ∈ S2, torusChar 8 d x) = ∑ c ∈ CompactE8.e8Roots, e8WeylAlt (e8Rho + (2 : ℤ) • c) x := by
          rw [show e8WeylDenom x * (∑ d ∈ S2, torusChar 8 d x) = ∑ d ∈ S2, e8WeylAlt (e8Rho + d) x by
            simpa [e8WeylDenom, e8WeylAlt] using weylAlt_mul_invariant_char e8CompactWeylData e8Rho S2 (fun _ => 1) hS2_inv (fun _ _ _ => rfl) x,
            Finset.sum_image fun a _ b _ h => hinj h]
        have hsum11 : ∑ c ∈ CompactE8.e8Roots, e8WeylAlt (e8Rho + (2 : ℤ) • c) x =
            (e8Adams2RegList.map fun c => e8WeylAlt (e8Rho + (2 : ℤ) • c) x).sum := by
          rw [← List.sum_toFinset _ (by decide : e8Adams2RegList.Nodup)]
          exact (Finset.sum_subset hreg_sub fun c hc hnr =>
            let ⟨β, hβ, h0⟩ := hsing_all c hc hnr; e8WeylAlt_zero_of_orth_root ⟨β, hht_mem β hβ, h0⟩ x).symm
        have h11 : (e8Adams2RegList.map fun c => e8WeylAlt (e8Rho + (2 : ℤ) • c) x).sum =
            e8WeylAlt e8Shift27000 x - e8WeylAlt e8Shift30380 x + e8WeylAlt e8Shift3875 x -
            e8WeylAlt e8Shift248 x - 7 * e8WeylAlt e8Rho x := by
          simp only [e8Adams2RegList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
          have ha0 : e8Rho + (2 : ℤ) • e8Omega7 = e8Shift27000 := by decide
          have ha1 := e8WeylAlt_smul_eq (e8Refl 7) (a := e8Shift30380) (b := e8Rho + (2 : ℤ) • ![0, 0, 0, 0, 0, 0, 1, -1]) (by rw [e8Refl_mulVec]; decide) x
          have ha2 := e8WeylAlt_smul_eq (e8Refl 1 * e8Refl 2) (a := e8Shift3875) (b := e8Rho + (2 : ℤ) • ![1, -1, -1, 1, 0, 0, 0, 0]) (by rw [mul_smul, e8Refl_mulVec, e8Refl_mulVec]; decide) x
          have ha3 := e8WeylAlt_smul_eq (e8Refl 1 * e8Refl 4 * e8Refl 6) (a := e8Shift248) (b := e8Rho + (2 : ℤ) • ![0, -1, 0, 1, -1, 1, -1, 1]) (by rw [mul_smul, mul_smul, e8Refl_mulVec, e8Refl_mulVec, e8Refl_mulVec]; decide) x
          have ha4 := e8WeylAlt_smul_eq (e8Refl 0 * e8Refl 2 * e8Refl 0) (a := e8Rho) (b := e8Rho + (2 : ℤ) • ![-1, 0, -1, 1, 0, 0, 0, 0]) (by rw [mul_smul, mul_smul, e8Refl_mulVec, e8Refl_mulVec, e8Refl_mulVec]; decide) x
          have ha5 := e8WeylAlt_smul_eq (e8Refl 1 * e8Refl 3 * e8Refl 1) (a := e8Rho) (b := e8Rho + (2 : ℤ) • ![0, -1, 1, -1, 1, 0, 0, 0]) (by rw [mul_smul, mul_smul, e8Refl_mulVec, e8Refl_mulVec, e8Refl_mulVec]; decide) x
          have ha6 := e8WeylAlt_smul_eq (e8Refl 2 * e8Refl 3 * e8Refl 2) (a := e8Rho) (b := e8Rho + (2 : ℤ) • ![1, 1, -1, -1, 1, 0, 0, 0]) (by rw [mul_smul, mul_smul, e8Refl_mulVec, e8Refl_mulVec, e8Refl_mulVec]; decide) x
          have ha7 := e8WeylAlt_smul_eq (e8Refl 3 * e8Refl 4 * e8Refl 3) (a := e8Rho) (b := e8Rho + (2 : ℤ) • ![0, 1, 1, -1, -1, 1, 0, 0]) (by rw [mul_smul, mul_smul, e8Refl_mulVec, e8Refl_mulVec, e8Refl_mulVec]; decide) x
          have ha8 := e8WeylAlt_smul_eq (e8Refl 4 * e8Refl 5 * e8Refl 4) (a := e8Rho) (b := e8Rho + (2 : ℤ) • ![0, 0, 0, 1, -1, -1, 1, 0]) (by rw [mul_smul, mul_smul, e8Refl_mulVec, e8Refl_mulVec, e8Refl_mulVec]; decide) x
          have ha9 := e8WeylAlt_smul_eq (e8Refl 5 * e8Refl 6 * e8Refl 5) (a := e8Rho) (b := e8Rho + (2 : ℤ) • ![0, 0, 0, 0, 1, -1, -1, 1]) (by rw [mul_smul, mul_smul, e8Refl_mulVec, e8Refl_mulVec, e8Refl_mulVec]; decide) x
          have ha10 := e8WeylAlt_smul_eq (e8Refl 6 * e8Refl 7 * e8Refl 6) (a := e8Rho) (b := e8Rho + (2 : ℤ) • ![0, 0, 0, 0, 0, 1, -1, -1]) (by rw [mul_smul, mul_smul, e8Refl_mulVec, e8Refl_mulVec, e8Refl_mulVec]; decide) x
          simp only [map_mul, e8Refl_sign, Units.val_mul, Units.val_neg, Units.val_one] at ha1 ha2 ha3 ha4 ha5 ha6 ha7 ha8 ha9 ha10
          rw [ha0, ha1, ha2, ha3, ha4, ha5, ha6, ha7, ha8, ha9, ha10]; push_cast; ring
        rw [hc2, mul_add, hmul2, hsum11, h11, mul_sub, mul_add, mul_add, mul_sub, mul_one,
          (e8_weylAlt_identities x).2.1,
          mul_comm (e8WeylDenom x) (e8WeylChar ![1, 0, 0, 0, 0, 0, 0, 0] x), (e8WeylChar_props _).2.2.2.2,
          show e8Rho + e8DomWeight ![1, 0, 0, 0, 0, 0, 0, 0] = e8Shift3875 by decide,
          mul_comm (e8WeylDenom x) (e8WeylChar ![0, 0, 0, 0, 0, 0, 0, 2] x), (e8WeylChar_props _).2.2.2.2,
          show e8Rho + e8DomWeight ![0, 0, 0, 0, 0, 0, 0, 2] = e8Shift27000 by decide,
          mul_comm (e8WeylDenom x) (e8WeylChar ![0, 0, 0, 0, 0, 0, 1, 0] x), (e8WeylChar_props _).2.2.2.2,
          show e8Rho + e8DomWeight ![0, 0, 0, 0, 0, 0, 1, 0] = e8Shift30380 by decide]
        simp only [e8WeylDenom, e8WeylAlt]; ring) φ
  have hsq := (e8_char248_sq_and_dims θ).2
  exact ⟨hadams θ, by linear_combination (hsq - hadams θ) / 2, by linear_combination (hsq + hadams θ) / 2⟩

/-! ### 2. Concrete Continuous Conjugation-Invariant `CompactE8` Group Characters -/

/-- Fundamental/adjoint `248`-dimensional character `χ_{248}(g) = tr_{248}(g)` on `CompactE8`. -/
def e8GroupChar248 (g : CompactE8) : ℝ := g.1.1.trace

/-- Adams power traces `ψᵏ(χ_{248})(g) = tr_{248}(gᵏ)` on `CompactE8`. -/
def e8PowerTrace (k : ℕ) (g : CompactE8) : ℝ := (g ^ k).1.1.trace

/-- Exterior-square `Λ²(248)` character (`dim 30628 = 248 + 30380`) on `CompactE8`. -/
def e8GroupExt2Char (g : CompactE8) : ℝ := (e8PowerTrace 1 g ^ 2 - e8PowerTrace 2 g) / 2

/-- Symmetric-square `Sym²(248)` character (`dim 30876 = 1 + 3875 + 27000`) on `CompactE8`. -/
def e8GroupSym2Char (g : CompactE8) : ℝ := (e8PowerTrace 1 g ^ 2 + e8PowerTrace 2 g) / 2

private lemma continuous_e8_trace : Continuous (fun g : CompactE8 => g.1.1.trace) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp
    ((continuous_subtype_val : Continuous fun g : Matrix.orthogonalGroup (Fin 248) ℝ => g.1).comp continuous_subtype_val))

private lemma compactE8_trace_conj (h g : CompactE8) : (h * g * h⁻¹).1.1.trace = g.1.1.trace := by
  change (h.1.1 * g.1.1 * (h.1⁻¹).1).trace = g.1.1.trace
  rw [orth_inv_val h.1, Matrix.trace_mul_cycle, orth_t_mul h.1, Matrix.one_mul]

/-- Continuity, conjugation-invariance, and identity dimensions (`248, 30628, 30876`) of the
concrete `CompactE8` group characters. -/
theorem e8GroupChars_continuous_and_conj (k : ℕ) :
    (Continuous e8GroupChar248 ∧ Continuous (e8PowerTrace k) ∧ Continuous e8GroupExt2Char ∧ Continuous e8GroupSym2Char) ∧
    (∀ h g : CompactE8, e8GroupChar248 (h * g * h⁻¹) = e8GroupChar248 g ∧
      e8PowerTrace k (h * g * h⁻¹) = e8PowerTrace k g ∧
      e8GroupExt2Char (h * g * h⁻¹) = e8GroupExt2Char g ∧
      e8GroupSym2Char (h * g * h⁻¹) = e8GroupSym2Char g) ∧
    (e8GroupChar248 1 = 248 ∧ e8PowerTrace k 1 = 248 ∧ e8GroupExt2Char 1 = 30628 ∧ e8GroupSym2Char 1 = 30876) := by
  have hcp (m : ℕ) : Continuous (e8PowerTrace m) := continuous_e8_trace.comp (continuous_pow m)
  have hconj (m : ℕ) (h g : CompactE8) : e8PowerTrace m (h * g * h⁻¹) = e8PowerTrace m g := by
    unfold e8PowerTrace; rw [conj_pow, compactE8_trace_conj]
  have h1tr : (1 : CompactE8).1.1.trace = 248 := by
    change (1 : Matrix (Fin 248) (Fin 248) ℝ).trace = 248; simp [Matrix.trace_one]
  have h1p (m : ℕ) : e8PowerTrace m 1 = 248 := by unfold e8PowerTrace; rw [one_pow, h1tr]
  refine ⟨⟨continuous_e8_trace, hcp k, (((hcp 1).pow 2).sub (hcp 2)).div_const 2, (((hcp 1).pow 2).add (hcp 2)).div_const 2⟩,
    fun h g => ⟨by simpa [e8GroupChar248, e8PowerTrace] using hconj 1 h g, hconj k h g,
      by simp only [e8GroupExt2Char, hconj], by simp only [e8GroupSym2Char, hconj]⟩,
    ⟨h1tr, h1p k, by simp only [e8GroupExt2Char, h1p]; norm_num, by simp only [e8GroupSym2Char, h1p]; norm_num⟩⟩

lemma e8Torus_pow (k : ℕ) (θ : Fin 8 → ℝ) : (e8Torus θ) ^ k = e8Torus (k • θ) := by
  induction k with
  | zero => simp [e8Torus_zero]
  | succ k ih => rw [pow_succ, ih, ← e8Torus_add, succ_nsmul]

/-- Exact match between the concrete `CompactE8` group characters and `e8WeylChar` on `e8Torus`. -/
theorem e8GroupChars_on_torus (k : ℕ) (θ : Fin 8 → ℝ) :
    e8PowerTrace k (e8Torus θ) = e8GroupChar248 (e8Torus (k • θ)) ∧
    (e8GroupChar248 (e8Torus θ) : ℂ) = e8WeylChar e8AdjFundWt θ ∧
    (e8GroupExt2Char (e8Torus θ) : ℂ) = e8WeylChar e8AdjFundWt θ + e8WeylChar ![0, 0, 0, 0, 0, 0, 1, 0] θ ∧
    (e8GroupSym2Char (e8Torus θ) : ℂ) =
      1 + e8WeylChar ![1, 0, 0, 0, 0, 0, 0, 0] θ + e8WeylChar ![0, 0, 0, 0, 0, 0, 0, 2] θ := by
  have hpow (m : ℕ) : e8PowerTrace m (e8Torus θ) = e8GroupChar248 (e8Torus (m • θ)) := by
    unfold e8PowerTrace e8GroupChar248; rw [e8Torus_pow]
  have h248 (φ : Fin 8 → ℝ) : (e8GroupChar248 (e8Torus φ) : ℂ) = e8Char248 φ := e8Torus_trace_eq_e8Char248 φ
  have hp1 : (e8PowerTrace 1 (e8Torus θ) : ℂ) = e8Char248 θ := by rw [hpow 1, one_nsmul, h248]
  have hp2 : (e8PowerTrace 2 (e8Torus θ) : ℂ) = e8Char248 (2 • θ) := by rw [hpow 2, h248]
  have hring := e8_char248_adams2_ext2_sym2 θ
  exact ⟨hpow k, (h248 θ).trans (e8WeylChar_adj_eq_e8Char248 θ).symm,
    by unfold e8GroupExt2Char; push_cast; rw [hp1, hp2, hring.2.1, e8WeylChar_adj_eq_e8Char248],
    by unfold e8GroupSym2Char; push_cast; rw [hp1, hp2, hring.2.2]⟩

/-! ### 3. Exact Maximal-Subgroup Character Branchings: `Spin(16)/ℤ₂` and `(E₆ × SU(3))/ℤ₃` -/

/-- `so(16)` adjoint (`120`-dimensional) and positive-chirality `Spin(16)/ℤ₂` half-spinor (`128`-dimensional)
characters on `T⁸` in Euclidean Cartan coordinates `φ : Fin 8 → ℝ`. -/
def spin16AdjChar (φ : Fin 8 → ℝ) : ℝ :=
  8 + ∑ p : D8Pair, (2 * Real.cos (φ p.1.1 + φ p.1.2) + 2 * Real.cos (φ p.1.1 - φ p.1.2))
def spin16HalfSpinorChar (φ : Fin 8 → ℝ) : ℝ :=
  ∑ s : PosChiralState 8, Real.cos (dotProduct (halfVec ℝ (spinorVec s.1)) φ)

/-- **Exact `E₈ → Spin(16)/ℤ₂` Character Branching (`248 = 120 ⊕ 128`):**
holds identically on `e8Torus (e8CartanFromAngle φ) = e8TorusRaw φ`, with dimensions `(120, 128)`
at `0` and `(120, -128)` (sum `-8`) at the `Spin(16)/ℤ₂` involution `e8SO16Inv`. -/
theorem e8_to_spin16_char_branching (φ : Fin 8 → ℝ) :
    e8Torus (e8CartanFromAngle φ) = e8TorusRaw φ ∧
    e8WeylChar e8AdjFundWt (e8CartanFromAngle φ) = (spin16AdjChar φ : ℂ) + (spin16HalfSpinorChar φ : ℂ) ∧
    (spin16AdjChar 0 = 120 ∧ spin16HalfSpinorChar 0 = 128) ∧
    (spin16AdjChar e8SO16Phi = 120 ∧ spin16HalfSpinorChar e8SO16Phi = -128 ∧
      e8WeylChar e8AdjFundWt (e8CartanFromAngle e8SO16Phi) = -8) := by
  have htor (ψ : Fin 8 → ℝ) : e8Torus (e8CartanFromAngle ψ) = e8TorusRaw ψ := by
    rw [e8Torus, e8AngleFromCartan_right_inv]
  have hbr (ψ : Fin 8 → ℝ) : e8WeylChar e8AdjFundWt (e8CartanFromAngle ψ) = (spin16AdjChar ψ : ℂ) + (spin16HalfSpinorChar ψ : ℂ) := by
    rw [e8WeylChar_adj_eq_e8Char248, ← e8Torus_trace_eq_e8Char248, htor, e8TorusRaw_trace_so16_branching]
    exact Complex.ofReal_add (spin16AdjChar ψ) (spin16HalfSpinorChar ψ)
  have h120_0 : spin16AdjChar 0 = 120 := by
    simp only [spin16AdjChar, Pi.zero_apply, add_zero, sub_zero, Real.cos_zero, mul_one,
      Finset.sum_const, Finset.card_univ, show Fintype.card D8Pair = 28 by decide, nsmul_eq_mul]; norm_num
  have h128_0 : spin16HalfSpinorChar 0 = 128 := by
    have hcard : Fintype.card (PosChiralState 8) = 128 := by
      rw [Fintype.card_subtype]; simpa [chiralStates] using chiralStates_card (by decide : 1 ≤ 8) true
    simp only [spin16HalfSpinorChar, dotProduct_zero, Real.cos_zero, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul, mul_one]; norm_num
  have h120_inv : spin16AdjChar e8SO16Phi = 120 := by
    unfold spin16AdjChar
    have hterm (p : D8Pair) : 2 * Real.cos (e8SO16Phi p.1.1 + e8SO16Phi p.1.2) + 2 * Real.cos (e8SO16Phi p.1.1 - e8SO16Phi p.1.2) = 4 := by
      have hp2 : p.1.2 ≠ 0 := by have := p.2; intro h0; rw [h0] at this; exact absurd this (by omega)
      simp only [e8SO16Phi, Pi.single_apply, if_neg hp2, add_zero, sub_zero]
      by_cases hp1 : p.1.1 = 0
      · simp [hp1, Real.cos_two_pi]; norm_num
      · simp [hp1]; norm_num
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, show Fintype.card D8Pair = 28 by decide, nsmul_eq_mul]; norm_num
  have h128_inv : spin16HalfSpinorChar e8SO16Phi = -128 := by
    have hcard : Fintype.card (PosChiralState 8) = 128 := by
      rw [Fintype.card_subtype]; simpa [chiralStates] using chiralStates_card (by decide : 1 ≤ 8) true
    have hterm (s : PosChiralState 8) : Real.cos (dotProduct (halfVec ℝ (spinorVec s.1)) e8SO16Phi) = -1 := by
      have hd : dotProduct (halfVec ℝ (spinorVec s.1)) e8SO16Phi = (spinorVec s.1 0 : ℝ) * Real.pi := by
        simp only [e8SO16Phi, dotProduct_single, halfVec]; ring
      rw [hd]; unfold spinorVec; cases s.1 0 <;> simp [Real.cos_pi]
    unfold spin16HalfSpinorChar; simp_rw [hterm, Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]; norm_num
  exact ⟨htor φ, hbr φ, ⟨h120_0, h128_0⟩, ⟨h120_inv, h128_inv, by rw [hbr, h120_inv, h128_inv]; norm_num⟩⟩

/-- `SU(3)` fundamental (`3`) and adjoint (`8`) characters on the rank-2 torus `(u₁, u₂, -u₁-u₂)`. -/
def su3FundChar (u₁ u₂ : ℝ) : ℂ :=
  Complex.exp ((u₁ : ℂ) * Complex.I) + Complex.exp ((u₂ : ℂ) * Complex.I) +
    Complex.exp (((-u₁ - u₂ : ℝ) : ℂ) * Complex.I)

def su3AdjChar (u₁ u₂ : ℝ) : ℂ :=
  2 + Complex.exp (((u₁ - u₂ : ℝ) : ℂ) * Complex.I) + Complex.exp (((u₂ - u₁ : ℝ) : ℂ) * Complex.I) +
    Complex.exp (((2 * u₁ + u₂ : ℝ) : ℂ) * Complex.I) + Complex.exp (((-(2 * u₁ + u₂) : ℝ) : ℂ) * Complex.I) +
    Complex.exp (((u₁ + 2 * u₂ : ℝ) : ℂ) * Complex.I) + Complex.exp (((-(u₁ + 2 * u₂) : ℝ) : ℂ) * Complex.I)

/-- Explicit rank-8 torus angle embedding `(E₆ × SU(3))/ℤ₃ ↪ E₈` in Bourbaki fundamental-weight angles. -/
def e8E6SU3Angle (φ₆ : Fin 6 → ℝ) (u₁ u₂ : ℝ) : Fin 8 → ℝ :=
  ![φ₆ 0 + 2 * (u₁ + u₂), φ₆ 1 + 3 * (u₁ + u₂), φ₆ 2 + 4 * (u₁ + u₂),
    φ₆ 3 + 6 * (u₁ + u₂), φ₆ 4 + 5 * (u₁ + u₂), φ₆ 5 + 4 * (u₁ + u₂),
    3 * (u₁ + u₂), u₁ + 2 * u₂]

private lemma torusChar_e8E6SU3Angle (c : Fin 8 → ℤ) (φ₆ : Fin 6 → ℝ) (u₁ u₂ : ℝ) :
    torusChar 8 c (e8E6SU3Angle φ₆ u₁ u₂) =
      torusChar 6 (e7Proj6 (e8Proj7 c)) φ₆ *
        Complex.exp ((((e7ChargeQ (e8Proj7 c) : ℝ) * (u₁ / 2) + (e8ChargeQ c : ℝ) * (u₂ + u₁ / 2) : ℝ) : ℂ) * Complex.I) := by
  have htc8 : torusChar 8 c (e8E6SU3Angle φ₆ u₁ u₂) = Complex.exp ((((∑ i : Fin 8, (c i : ℝ) * e8E6SU3Angle φ₆ u₁ u₂ i : ℝ) : ℂ)) * Complex.I) := by
    simp only [torusChar, Fin.prod_univ_eight, Fin.sum_univ_eight, ← Complex.exp_add]; congr 1; push_cast; ring
  have htc6 : torusChar 6 (e7Proj6 (e8Proj7 c)) φ₆ = Complex.exp ((((∑ j : Fin 6, (e7Proj6 (e8Proj7 c) j : ℝ) * φ₆ j : ℝ) : ℂ)) * Complex.I) := by
    simp only [torusChar, Fin.prod_univ_six, Fin.sum_univ_six, ← Complex.exp_add]; congr 1; push_cast; ring
  rw [htc8, htc6, ← Complex.exp_add]; congr 1
  simp only [e8E6SU3Angle, e7Proj6, e8Proj7, e7ChargeQ, e8ChargeQ, Fin.sum_univ_eight, Fin.sum_univ_six,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast; ring

/-- **Exact `E₈ → (E₆ × SU(3))/ℤ₃` Character Branching (`248 = (78, 1) ⊕ (1, 8) ⊕ (27, 3) ⊕ (27̄, 3̄)`):**
holds identically on `e8Torus (e8E6SU3Angle φ₆ u₁ u₂)`, with `su3FundChar 0 0 = 3`, `su3AdjChar 0 0 = 8`,
`su3FundChar * star(su3FundChar) = 1 + su3AdjChar`, and exact value `5` at the order-3 central element `(0, 2π/3, 2π/3)`. -/
theorem e8_to_e6_su3_char_branching (φ₆ : Fin 6 → ℝ) (u₁ u₂ : ℝ) :
    (su3FundChar 0 0 = 3 ∧ su3AdjChar 0 0 = 8 ∧ su3FundChar u₁ u₂ * star (su3FundChar u₁ u₂) = 1 + su3AdjChar u₁ u₂) ∧
    e8WeylChar e8AdjFundWt (e8E6SU3Angle φ₆ u₁ u₂) =
      e6Char78 φ₆ + su3AdjChar u₁ u₂ +
        e6Char27 φ₆ * su3FundChar u₁ u₂ + e6Char27Bar φ₆ * star (su3FundChar u₁ u₂) ∧
    e8WeylChar e8AdjFundWt (e8E6SU3Angle 0 (2 * Real.pi / 3) (2 * Real.pi / 3)) = 5 := by
  have hsu3_mul : su3FundChar u₁ u₂ * star (su3FundChar u₁ u₂) = 1 + su3AdjChar u₁ u₂ := by
    have hst (t : ℝ) : star (Complex.exp ((t : ℂ) * Complex.I)) = Complex.exp (((-t : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_ofReal]
    have hmul (a b : ℝ) : Complex.exp ((a : ℂ) * Complex.I) * Complex.exp ((b : ℂ) * Complex.I) =
        Complex.exp (((a + b : ℝ) : ℂ) * Complex.I) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
    simp only [su3FundChar, su3AdjChar, star_add, hst, add_mul, mul_add, hmul]
    have e0 : ∀ a : ℝ, a + -a = 0 := fun a => by ring
    simp only [e0, Complex.ofReal_zero, zero_mul, Complex.exp_zero,
      show u₁ + -u₂ = u₁ - u₂ by ring, show u₂ + -u₁ = u₂ - u₁ by ring,
      show u₁ + -(-u₁ - u₂) = 2 * u₁ + u₂ by ring, show (-u₁ - u₂) + -u₁ = -(2 * u₁ + u₂) by ring,
      show u₂ + -(-u₁ - u₂) = u₁ + 2 * u₂ by ring, show (-u₁ - u₂) + -u₂ = -(u₁ + 2 * u₂) by ring]
    ring
  have hbr (ψ₆ : Fin 6 → ℝ) (a b : ℝ) :
      e8WeylChar e8AdjFundWt (e8E6SU3Angle ψ₆ a b) =
        e6Char78 ψ₆ + su3AdjChar a b + e6Char27 ψ₆ * su3FundChar a b + e6Char27Bar ψ₆ * star (su3FundChar a b) := by
    rw [e8WeylChar_adj_eq_e8Char248, e8Char248, CompactE8.e8Roots, List.sum_toFinset _ e8RootsList_nodup]
    have hq_e6R (x : Fin 6 → ℤ) (hx : x ∈ e6RootsList) :
        e7Proj6 (e8Proj7 (e8FromE7Q (e7FromE6Q x 0) 0)) = x ∧
        e7ChargeQ (e8Proj7 (e8FromE7Q (e7FromE6Q x 0) 0)) = 0 ∧
        e8ChargeQ (e8FromE7Q (e7FromE6Q x 0) 0) = 0 := by
      have hz := (e6_root_and_weight_cards.2.2.2.2.2.2.2.1 x (List.mem_toFinset.mpr hx)).2
      have hq7 : e7ChargeQ (e7FromE6Q x 0) = 0 := e7ChargeQ_e7FromE6Q (by rw [hz]; decide)
      have hce7 : e7CenterCharge (e7FromE6Q x 0) = 0 :=
        (e7_root_and_weight_cards.2.2.2.2.2.2.1 _ (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_append_left _ (List.mem_map_of_mem hx))))).2
      exact ⟨by rw [e8Proj7_e8FromE7Q, e7Proj6_e7FromE6Q], by rw [e8Proj7_e8FromE7Q, hq7], e8ChargeQ_e8FromE7Q (by rw [hce7]; decide)⟩
    have hq_27 (x : Fin 6 → ℤ) (hx : x ∈ e6Weights27List) :
        (e7Proj6 (e8Proj7 (e8FromE7Q (e7FromE6Q x 2) 0)) = x ∧ e7ChargeQ (e8Proj7 (e8FromE7Q (e7FromE6Q x 2) 0)) = 2 ∧ e8ChargeQ (e8FromE7Q (e7FromE6Q x 2) 0) = 0) ∧
        (e7Proj6 (e8Proj7 (e8FromE7Q (e7FromE6Q x (-1)) 1)) = x ∧ e7ChargeQ (e8Proj7 (e8FromE7Q (e7FromE6Q x (-1)) 1)) = -1 ∧ e8ChargeQ (e8FromE7Q (e7FromE6Q x (-1)) 1) = 1) ∧
        (e7Proj6 (e8Proj7 (e8FromE7Q (e7FromE6Q x (-1)) (-1))) = x ∧ e7ChargeQ (e8Proj7 (e8FromE7Q (e7FromE6Q x (-1)) (-1))) = -1 ∧ e8ChargeQ (e8FromE7Q (e7FromE6Q x (-1)) (-1)) = -1) ∧
        (e7Proj6 (e8Proj7 (e8FromE7Q (e7FromE6Q (-x) (-2)) 0)) = -x ∧ e7ChargeQ (e8Proj7 (e8FromE7Q (e7FromE6Q (-x) (-2)) 0)) = -2 ∧ e8ChargeQ (e8FromE7Q (e7FromE6Q (-x) (-2)) 0) = 0) ∧
        (e7Proj6 (e8Proj7 (e8FromE7Q (e7FromE6Q (-x) 1) 1)) = -x ∧ e7ChargeQ (e8Proj7 (e8FromE7Q (e7FromE6Q (-x) 1) 1)) = 1 ∧ e8ChargeQ (e8FromE7Q (e7FromE6Q (-x) 1) 1) = 1) ∧
        (e7Proj6 (e8Proj7 (e8FromE7Q (e7FromE6Q (-x) 1) (-1))) = -x ∧ e7ChargeQ (e8Proj7 (e8FromE7Q (e7FromE6Q (-x) 1) (-1))) = 1 ∧ e8ChargeQ (e8FromE7Q (e7FromE6Q (-x) 1) (-1)) = -1) := by
      have hx1 := (e6Weights27_props x (List.mem_toFinset.mpr hx)).2
      have hce_p2 : e7CenterCharge (e7FromE6Q x 2) = 0 :=
        (e7_root_and_weight_cards.2.2.2.2.2.2.1 _ (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hx))))).2
      have hce_m2 : e7CenterCharge (e7FromE6Q (-x) (-2)) = 0 :=
        (e7_root_and_weight_cards.2.2.2.2.2.2.1 _ (List.mem_toFinset.mpr (List.mem_append_right _ (List.mem_map_of_mem hx)))).2
      have hce_m1 : e7CenterCharge (e7FromE6Q x (-1)) = 1 :=
        (e7Weights56_props _ (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hx))))).2
      have hce_p1 : e7CenterCharge (e7FromE6Q (-x) 1) = 1 :=
        (e7Weights56_props _ (List.mem_toFinset.mpr (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hx)))))).2
      have hq_2 : e7ChargeQ (e7FromE6Q x 2) = 2 := e7ChargeQ_e7FromE6Q (by rw [hx1]; decide)
      have hq_m1 : e7ChargeQ (e7FromE6Q x (-1)) = -1 := e7ChargeQ_e7FromE6Q (by rw [hx1]; decide)
      have hq_m2 : e7ChargeQ (e7FromE6Q (-x) (-2)) = -2 := e7ChargeQ_e7FromE6Q (by rw [map_neg, hx1]; decide)
      have hq_p1 : e7ChargeQ (e7FromE6Q (-x) 1) = 1 := e7ChargeQ_e7FromE6Q (by rw [map_neg, hx1]; decide)
      exact ⟨⟨by rw [e8Proj7_e8FromE7Q, e7Proj6_e7FromE6Q], by rw [e8Proj7_e8FromE7Q, hq_2], e8ChargeQ_e8FromE7Q (by rw [hce_p2]; decide)⟩,
        ⟨by rw [e8Proj7_e8FromE7Q, e7Proj6_e7FromE6Q], by rw [e8Proj7_e8FromE7Q, hq_m1], e8ChargeQ_e8FromE7Q (by rw [hce_m1]; decide)⟩,
        ⟨by rw [e8Proj7_e8FromE7Q, e7Proj6_e7FromE6Q], by rw [e8Proj7_e8FromE7Q, hq_m1], e8ChargeQ_e8FromE7Q (by rw [hce_m1]; decide)⟩,
        ⟨by rw [e8Proj7_e8FromE7Q, e7Proj6_e7FromE6Q], by rw [e8Proj7_e8FromE7Q, hq_m2], e8ChargeQ_e8FromE7Q (by rw [hce_m2]; decide)⟩,
        ⟨by rw [e8Proj7_e8FromE7Q, e7Proj6_e7FromE6Q], by rw [e8Proj7_e8FromE7Q, hq_p1], e8ChargeQ_e8FromE7Q (by rw [hce_p1]; decide)⟩,
        ⟨by rw [e8Proj7_e8FromE7Q, e7Proj6_e7FromE6Q], by rw [e8Proj7_e8FromE7Q, hq_p1], e8ChargeQ_e8FromE7Q (by rw [hce_p1]; decide)⟩⟩
    have hmap_mul (L : List (Fin 6 → ℤ)) (f : (Fin 6 → ℤ) → ℂ) (k : ℂ) : (L.map fun x => f x * k).sum = (L.map f).sum * k := by
      induction L with | nil => simp | cons h t ih => simp [ih, add_mul]
    have hR72 : ((e7Roots0List.map fun r => e8FromE7Q r 0).map fun c => torusChar 8 c (e8E6SU3Angle ψ₆ a b)).sum =
        ∑ r ∈ CompactE6.e6Roots, torusChar 6 r ψ₆ := by
      rw [e7Roots0List, List.map_map, List.map_map, CompactE6.e6Roots, List.sum_toFinset _ e6RootsList_nodup]
      congr 1; refine List.map_congr_left fun x hx => ?_
      obtain ⟨hp, h7, h8⟩ := hq_e6R x hx
      simp only [Function.comp_def, torusChar_e8E6SU3Angle, hp, h7, h8]; simp
    have h27sum (f : (Fin 6 → ℤ) → (Fin 8 → ℤ)) (k : ℂ)
        (hf : ∀ x ∈ e6Weights27List, torusChar 8 (f x) (e8E6SU3Angle ψ₆ a b) = torusChar 6 x ψ₆ * k) :
        (e6Weights27List.map fun x => torusChar 8 (f x) (e8E6SU3Angle ψ₆ a b)).sum = e6Char27 ψ₆ * k := by
      rw [List.map_congr_left hf, hmap_mul, e6Char27, e6Weights27, List.sum_toFinset _ e6Weights27List_nodup]
    have h27bsum (f : (Fin 6 → ℤ) → (Fin 8 → ℤ)) (k : ℂ)
        (hf : ∀ x ∈ e6Weights27List, torusChar 8 (f x) (e8E6SU3Angle ψ₆ a b) = torusChar 6 (-x) ψ₆ * k) :
        (e6Weights27List.map fun x => torusChar 8 (f x) (e8E6SU3Angle ψ₆ a b)).sum = e6Char27Bar ψ₆ * k := by
      rw [List.map_congr_left hf, hmap_mul, e6Char27Bar, e6Weights27Bar, List.sum_toFinset _ e6Weights27BarList_nodup, e6Weights27BarList, List.map_map]; rfl
    have hst (t : ℝ) : star (Complex.exp ((t : ℂ) * Complex.I)) = Complex.exp (((-t : ℝ) : ℂ) * Complex.I) := by
      rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_ofReal]
    have htc0 : torusChar 6 (0 : Fin 6 → ℤ) ψ₆ = 1 := by simp [torusChar]
    simp only [e8RootsList, e8RootsP1List, e8Roots0List, e8RootsM1List, e7Weights56List, e7RootsList,
      e7RootsP2List, e7RootsM2List, List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    rw [show (List.map (fun c => torusChar 8 c (e8E6SU3Angle ψ₆ a b)) (List.map (fun r => e8FromE7Q r 0) e7Roots0List)).sum =
      ∑ r ∈ CompactE6.e6Roots, torusChar 6 r ψ₆ from hR72]
    simp only [List.map_map, Function.comp_def]
    rw [h27sum (fun x => e8FromE7Q (e7FromE6Q x 2) 0) (Complex.exp ((a : ℂ) * Complex.I)) (fun x hx => by
          obtain ⟨⟨hp, h7, h8⟩, _⟩ := hq_27 x hx; rw [torusChar_e8E6SU3Angle, hp, h7, h8]; congr 2; push_cast; ring),
        h27sum (fun x => e8FromE7Q (e7FromE6Q x (-1)) 1) (Complex.exp ((b : ℂ) * Complex.I)) (fun x hx => by
          obtain ⟨_, ⟨hp, h7, h8⟩, _⟩ := hq_27 x hx; rw [torusChar_e8E6SU3Angle, hp, h7, h8]; congr 2; push_cast; ring),
        h27sum (fun x => e8FromE7Q (e7FromE6Q x (-1)) (-1)) (Complex.exp (((-a - b : ℝ) : ℂ) * Complex.I)) (fun x hx => by
          obtain ⟨_, _, ⟨hp, h7, h8⟩, _⟩ := hq_27 x hx; rw [torusChar_e8E6SU3Angle, hp, h7, h8]; congr 2; push_cast; ring),
        h27bsum (fun x => e8FromE7Q (e7FromE6Q (-x) (-2)) 0) (Complex.exp (((-a : ℝ) : ℂ) * Complex.I)) (fun x hx => by
          obtain ⟨_, _, _, ⟨hp, h7, h8⟩, _⟩ := hq_27 x hx; rw [torusChar_e8E6SU3Angle, hp, h7, h8]; congr 2; push_cast; ring),
        h27bsum (fun x => e8FromE7Q (e7FromE6Q (-x) 1) (-1)) (Complex.exp (((-b : ℝ) : ℂ) * Complex.I)) (fun x hx => by
          obtain ⟨_, _, _, _, _, ⟨hp, h7, h8⟩⟩ := hq_27 x hx; rw [torusChar_e8E6SU3Angle, hp, h7, h8]; congr 2; push_cast; ring),
        h27bsum (fun x => e8FromE7Q (e7FromE6Q (-x) 1) 1) (Complex.exp (((-(-a - b) : ℝ) : ℂ) * Complex.I)) (fun x hx => by
          obtain ⟨_, _, _, _, ⟨hp, h7, h8⟩, _⟩ := hq_27 x hx; rw [torusChar_e8E6SU3Angle, hp, h7, h8]; congr 2; push_cast; ring)]
    have hs1 : torusChar 8 e8Omega7 (e8E6SU3Angle ψ₆ a b) = Complex.exp (((a + 2 * b : ℝ) : ℂ) * Complex.I) := by
      rw [torusChar_e8E6SU3Angle, show e7Proj6 (e8Proj7 e8Omega7) = 0 by decide, htc0, one_mul,
        show e7ChargeQ (e8Proj7 e8Omega7) = 0 by decide, e8ChargeQ_omega7]; congr 2; push_cast; ring
    have hs2 : torusChar 8 (-e8Omega7) (e8E6SU3Angle ψ₆ a b) = Complex.exp (((-(a + 2 * b) : ℝ) : ℂ) * Complex.I) := by
      rw [torusChar_e8E6SU3Angle, show e7Proj6 (e8Proj7 (-e8Omega7)) = 0 by decide, htc0, one_mul,
        show e7ChargeQ (e8Proj7 (-e8Omega7)) = 0 by decide, e8ChargeQ_neg_omega7]; congr 2; push_cast; ring
    have hs3 : torusChar 8 (e8FromE7Q e7Omega6 1) (e8E6SU3Angle ψ₆ a b) = Complex.exp (((2 * a + b : ℝ) : ℂ) * Complex.I) := by
      rw [torusChar_e8E6SU3Angle, show e7Proj6 (e8Proj7 (e8FromE7Q e7Omega6 1)) = 0 by decide, htc0, one_mul,
        show e7ChargeQ (e8Proj7 (e8FromE7Q e7Omega6 1)) = 3 by decide,
        show e8ChargeQ (e8FromE7Q e7Omega6 1) = 1 by decide]; congr 2; push_cast; ring
    have hs4 : torusChar 8 (e8FromE7Q (-e7Omega6) (-1)) (e8E6SU3Angle ψ₆ a b) = Complex.exp (((-(2 * a + b) : ℝ) : ℂ) * Complex.I) := by
      rw [torusChar_e8E6SU3Angle, show e7Proj6 (e8Proj7 (e8FromE7Q (-e7Omega6) (-1))) = 0 by decide, htc0, one_mul,
        show e7ChargeQ (e8Proj7 (e8FromE7Q (-e7Omega6) (-1))) = -3 by decide,
        show e8ChargeQ (e8FromE7Q (-e7Omega6) (-1)) = -1 by decide]; congr 2; push_cast; ring
    have hs5 : torusChar 8 (e8FromE7Q e7Omega6 (-1)) (e8E6SU3Angle ψ₆ a b) = Complex.exp (((a - b : ℝ) : ℂ) * Complex.I) := by
      rw [torusChar_e8E6SU3Angle, show e7Proj6 (e8Proj7 (e8FromE7Q e7Omega6 (-1))) = 0 by decide, htc0, one_mul,
        show e7ChargeQ (e8Proj7 (e8FromE7Q e7Omega6 (-1))) = 3 by decide,
        show e8ChargeQ (e8FromE7Q e7Omega6 (-1)) = -1 by decide]; congr 2; push_cast; ring
    have hs6 : torusChar 8 (e8FromE7Q (-e7Omega6) 1) (e8E6SU3Angle ψ₆ a b) = Complex.exp (((b - a : ℝ) : ℂ) * Complex.I) := by
      rw [torusChar_e8E6SU3Angle, show e7Proj6 (e8Proj7 (e8FromE7Q (-e7Omega6) 1)) = 0 by decide, htc0, one_mul,
        show e7ChargeQ (e8Proj7 (e8FromE7Q (-e7Omega6) 1)) = -3 by decide,
        show e8ChargeQ (e8FromE7Q (-e7Omega6) 1) = 1 by decide]; congr 2; push_cast; ring
    rw [hs1, hs2, hs3, hs4, hs5, hs6]
    simp only [e6Char78, su3AdjChar, su3FundChar, star_add, hst]; ring
  have hord3 : e8WeylChar e8AdjFundWt (e8E6SU3Angle 0 (2 * Real.pi / 3) (2 * Real.pi / 3)) = 5 := by
    rw [hbr, e6_char_dims_and_weylDims.1.2.2.2, e6_char_dims_and_weylDims.1.2.1, e6_char_dims_and_weylDims.1.2.2.1]
    have h2pi (n : ℤ) : Complex.exp (((n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1 := by
      rw [show ((n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I = (n : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
        Complex.exp_int_mul_two_pi_mul_I]
    have hadj8 : su3AdjChar (2 * Real.pi / 3) (2 * Real.pi / 3) = 8 := by
      have hm1 : Complex.exp (((-(2 * Real.pi) : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [show -(2 * Real.pi) = ((-1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]; exact h2pi (-1)
      have hp1 : Complex.exp (((2 * Real.pi : ℝ) : ℂ) * Complex.I) = 1 := by
        rw [show (2 * Real.pi : ℝ) = ((1 : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]; exact h2pi 1
      simp only [su3AdjChar, sub_self,
        show 2 * (2 * Real.pi / 3) + 2 * Real.pi / 3 = 2 * Real.pi by ring,
        show 2 * Real.pi / 3 + 2 * (2 * Real.pi / 3) = 2 * Real.pi by ring,
        hp1, hm1, Complex.ofReal_zero, zero_mul, Complex.exp_zero]; norm_num
    have hfund : su3FundChar (2 * Real.pi / 3) (2 * Real.pi / 3) = 3 * Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
      unfold su3FundChar
      have h3 : Complex.exp (((-(2 * Real.pi / 3) - 2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) =
          Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) := by
        rw [show ((-(2 * Real.pi / 3) - 2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I =
          ((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I + ((-1 : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
          Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      rw [h3]; ring
    have hsum_w : Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I) + star (Complex.exp (((2 * Real.pi / 3 : ℝ) : ℂ) * Complex.I)) = -1 := by
      set x : ℝ := 2 * Real.pi / 3
      have hst' : star (Complex.exp ((x : ℂ) * Complex.I)) = Complex.exp (((-x : ℝ) : ℂ) * Complex.I) := by
        rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_ofReal]
      have hcos : Real.cos x = -(1 / 2) := by
        rw [show x = Real.pi - Real.pi / 3 by dsimp [x]; ring, Real.cos_pi_sub, Real.cos_pi_div_three]
      rw [hst']
      apply Complex.ext
      · rw [Complex.add_re, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg, hcos]; norm_num
      · rw [Complex.add_im, Complex.exp_ofReal_mul_I_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg]; norm_num
    rw [hadj8, hfund, star_mul', star_ofNat]
    linear_combination 81 * hsum_w
  exact ⟨⟨by simp [su3FundChar]; norm_num, by simp [su3AdjChar]; norm_num, hsu3_mul⟩, hbr φ₆ u₁ u₂, hord3⟩

end
end EverythingIsALie.CompactLie.E8Chars
