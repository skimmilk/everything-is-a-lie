/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.F4.AllWeightChars
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Compact `F₄` Group Characters, `F₄ → Spin(9)` Branching, Orbit Separation & Stone–Weierstrass Density

Builds on `CompactF4WeylDenom` and `CompactF4AllWeightChars` to prove:
1. Concrete continuous conjugation-invariant real class functions on `CompactF4` (`f4GroupChar26`,
   Adams power traces `f4PowerTrace k`, `Λ²(26)` / `Sym²(26)` characters `f4GroupExt2Char`,
   `f4GroupSym2Char`, and `f4GroupChar324`) matching the exact `F₄` Weyl characters on `f4Torus`
   and `f4TorusSO8`.
2. Concrete `F₄ → Spin(9)` torus character branching `26 = 1 ⊕ 9 ⊕ 16` and `52 = 36 ⊕ 16` via
   `j2ToO9` and `spin16ToO16`.
3. **Stone–Weierstrass Uniform Density (`f4_torus_class_function_uniform_approx_by_chars`):**
   every continuous `2π`-periodic `W(F₄)`-invariant real function on `ℝ⁴` is uniformly approximated
   by finite `ℝ`-linear combinations of `f4RealChar lam` (`f4WeylChar lam`).
4. **Exact `W(F₄)`-Orbit Separation (`f4TorusSO8_orbit_iff_chars_eq`):** two torus elements
   `f4TorusSO8 ψ₁, f4TorusSO8 ψ₂` lie in the same `W(F₄)`-orbit iff all `f4WeylChar lam` agree iff
   just the 4 fundamental characters `(χ₅₂, χ₁₂₇₄, χ₂₇₃, χ₂₆)` agree.
5. Master summary `compact_f4_character_ring_and_density_master` and concrete sanity checks.
-/

namespace EverythingIsALie.CompactLie.F4Chars
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.F4Group EverythingIsALie.CompactLie.F4Weyl
noncomputable section

/-! ### 1. Concrete Continuous Conjugation-Invariant `CompactF4` Group Characters -/

/-- Fundamental `26`-dimensional character `χ₂₆(g) = tr₂₇(g) - 1` on `CompactF4`. -/
def f4GroupChar26 (g : CompactF4) : ℝ := g.1.1.trace - 1

/-- Adams power traces `ψᵏ(χ₂₆)(g) = tr₂₇(gᵏ) - 1` on `CompactF4`. -/
def f4PowerTrace (k : ℕ) (g : CompactF4) : ℝ := (g ^ k).1.1.trace - 1

/-- Exterior-square `Λ²(26)` character (`dim 325 = 52 + 273`) on `CompactF4`. -/
def f4GroupExt2Char (g : CompactF4) : ℝ := (f4PowerTrace 1 g ^ 2 - f4PowerTrace 2 g) / 2

/-- Symmetric-square `Sym²(26)` character (`dim 351 = 1 + 26 + 324`) on `CompactF4`. -/
def f4GroupSym2Char (g : CompactF4) : ℝ := (f4PowerTrace 1 g ^ 2 + f4PowerTrace 2 g) / 2

/-- Traceless Jordan-square `324`-dimensional character `χ₃₂₄` on `CompactF4`. -/
def f4GroupChar324 (g : CompactF4) : ℝ := f4GroupSym2Char g - f4PowerTrace 1 g - 1

private lemma continuous_f4_mat : Continuous (fun g : CompactF4 => g.1.1) :=
  (continuous_subtype_val : Continuous fun g : Matrix.orthogonalGroup (Fin 27) ℝ => g.1).comp continuous_subtype_val

private lemma continuous_f4_trace : Continuous (fun g : CompactF4 => g.1.1.trace) :=
  continuous_finsetSum _ fun i _ => (continuous_apply i).comp ((continuous_apply i).comp continuous_f4_mat)

private lemma compactF4_trace_conj (h g : CompactF4) : (h * g * h⁻¹).1.1.trace = g.1.1.trace := by
  change (h.1.1 * g.1.1 * (h.1⁻¹).1).trace = g.1.1.trace
  rw [orth_inv_val h.1, Matrix.trace_mul_cycle, orth_t_mul h.1, Matrix.one_mul]

/-- Continuity, conjugation-invariance, and identity dimensions (`26, 325, 351, 324`) of the
concrete `CompactF4` group characters. -/
theorem f4GroupChars_continuous_and_conj (k : ℕ) :
    (Continuous f4GroupChar26 ∧ Continuous (f4PowerTrace k) ∧ Continuous f4GroupExt2Char ∧
      Continuous f4GroupSym2Char ∧ Continuous f4GroupChar324) ∧
    (∀ h g : CompactF4, f4GroupChar26 (h * g * h⁻¹) = f4GroupChar26 g ∧
      f4PowerTrace k (h * g * h⁻¹) = f4PowerTrace k g ∧ f4GroupExt2Char (h * g * h⁻¹) = f4GroupExt2Char g ∧
      f4GroupSym2Char (h * g * h⁻¹) = f4GroupSym2Char g ∧ f4GroupChar324 (h * g * h⁻¹) = f4GroupChar324 g) ∧
    (f4GroupChar26 1 = 26 ∧ f4PowerTrace k 1 = 26 ∧ f4GroupExt2Char 1 = 325 ∧
      f4GroupSym2Char 1 = 351 ∧ f4GroupChar324 1 = 324) := by
  have hc26 : Continuous f4GroupChar26 := continuous_f4_trace.sub continuous_const
  have hcp (m : ℕ) : Continuous (f4PowerTrace m) := (continuous_f4_trace.comp (continuous_pow m)).sub continuous_const
  have hconj (m : ℕ) (h g : CompactF4) : f4PowerTrace m (h * g * h⁻¹) = f4PowerTrace m g := by
    unfold f4PowerTrace; rw [conj_pow, compactF4_trace_conj]
  have h1tr : (1 : CompactF4).1.1.trace = 27 := by
    change (1 : Matrix (Fin 27) (Fin 27) ℝ).trace = 27; simp [Matrix.trace_one]
  have h1p (m : ℕ) : f4PowerTrace m 1 = 26 := by unfold f4PowerTrace; rw [one_pow, h1tr]; norm_num
  refine ⟨⟨hc26, hcp k, (((hcp 1).pow 2).sub (hcp 2)).div_const 2, (((hcp 1).pow 2).add (hcp 2)).div_const 2,
    (((((hcp 1).pow 2).add (hcp 2)).div_const 2).sub (hcp 1)).sub continuous_const⟩,
    fun h g => ⟨by simpa [f4GroupChar26, f4PowerTrace] using hconj 1 h g, hconj k h g,
      by simp only [f4GroupExt2Char, hconj], by simp only [f4GroupSym2Char, hconj],
      by simp only [f4GroupChar324, f4GroupSym2Char, hconj]⟩,
    ⟨by unfold f4GroupChar26; rw [h1tr]; norm_num, h1p k, by simp only [f4GroupExt2Char, h1p]; norm_num,
      by simp only [f4GroupSym2Char, h1p]; norm_num, by simp only [f4GroupChar324, f4GroupSym2Char, h1p]; norm_num⟩⟩

private lemma f4Torus_pow (k : ℕ) (θ : Fin 4 → ℝ) : (f4Torus θ) ^ k = f4Torus (k • θ) := by
  induction k with
  | zero => simp [f4Torus_zero]
  | succ k ih => rw [pow_succ, ih, ← f4Torus_add, succ_nsmul]

/-- Exact match between the concrete `CompactF4` group characters and the Weyl characters on `f4Torus`. -/
theorem f4GroupChars_on_torus (k : ℕ) (θ : Fin 4 → ℝ) :
    f4PowerTrace k (f4Torus θ) = f4GroupChar26 (f4Torus (k • θ)) ∧
    (f4GroupChar26 (f4Torus θ) : ℂ) = f4WeylChar ![0, 0, 0, 1] θ ∧
    (f4GroupExt2Char (f4Torus θ) : ℂ) = f4WeylChar ![1, 0, 0, 0] θ + f4WeylChar ![0, 0, 1, 0] θ ∧
    (f4GroupSym2Char (f4Torus θ) : ℂ) = 1 + f4WeylChar ![0, 0, 0, 1] θ + f4WeylChar ![0, 0, 0, 2] θ ∧
    (f4GroupChar324 (f4Torus θ) : ℂ) = f4WeylChar ![0, 0, 0, 2] θ := by
  have hpow (m : ℕ) : f4PowerTrace m (f4Torus θ) = f4GroupChar26 (f4Torus (m • θ)) := by
    unfold f4PowerTrace f4GroupChar26; rw [f4Torus_pow]
  have h26 (φ : Fin 4 → ℝ) : (f4GroupChar26 (f4Torus φ) : ℂ) = f4WeylChar ![0, 0, 0, 1] φ := by
    rw [show f4GroupChar26 (f4Torus φ) = (f4ToO26 (f4Torus φ)).1.trace from (f4ToO26_trace _).symm,
      f4Torus_trace26_eq_f4Char26, (f4_fundamental_chars_and_tensor_ring φ).1.2.1]
  have hp1 : (f4PowerTrace 1 (f4Torus θ) : ℂ) = f4Char26 θ := by
    rw [hpow 1, one_nsmul, h26, (f4_fundamental_chars_and_tensor_ring θ).1.2.1]
  have hp2 : (f4PowerTrace 2 (f4Torus θ) : ℂ) = f4Char26 (2 • θ) := by
    rw [hpow 2, h26, (f4_fundamental_chars_and_tensor_ring (2 • θ)).1.2.1]
  have hring := f4_fundamental_chars_and_tensor_ring θ
  exact ⟨hpow k, h26 θ,
    by unfold f4GroupExt2Char; push_cast; rw [hp1, hp2, hring.2.2.2.1, hring.1.2.2],
    by unfold f4GroupSym2Char; push_cast; rw [hp1, hp2, hring.2.2.2.2, hring.1.2.1],
    by unfold f4GroupChar324 f4GroupSym2Char; push_cast; rw [hp1, hp2, hring.2.2.2.2]; ring⟩

/-! ### 2. Concrete `F₄ → Spin(9)` Branching (`26 = 1 ⊕ 9 ⊕ 16` and `52 = 36 ⊕ 16`) -/

/-- Adjoint `Λ²(9)` (`36`-dimensional) character of `Spin(9) = f4StabE0` via `j2ToO9 : f4StabE0 →* O(9)`. -/
def spin9AdjChar (g : f4StabE0) : ℝ :=
  ((j2ToO9 g).1.trace ^ 2 - (j2ToO9 (g ^ 2)).1.trace) / 2

private lemma f4_dot_so8 (c : Fin 4 → ℤ) (ψ : Fin 4 → ℝ) :
    ∑ i : Fin 4, (c i : ℝ) * (f4SO8ToTorus ψ i) = ∑ i : Fin 4, ((f4ToU c i : ℝ) / 2) * ψ i := by
  simp only [Fin.sum_univ_four, f4SO8ToTorus, f4ToU, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Int.cast_add, Int.cast_mul, Int.cast_ofNat]; ring

/-- Exact `F₄ → Spin(9)` torus branching on `f4TorusSO8 ψ`:
`26 = 1 ⊕ 9 ⊕ 16` and `52 = 36 ⊕ 16`, with `spin9AdjChar 1 = 36`. -/
theorem f4_to_spin9_char_branching (ψ : Fin 4 → ℝ) :
    spin9AdjChar 1 = 36 ∧
    f4WeylChar ![0, 0, 0, 1] (f4SO8ToTorus ψ) =
      ((1 + (j2ToO9 ⟨f4TorusSO8 ψ, f4TorusSO8_mem_stabE0 ψ⟩).1.trace +
        (spin16ToO16 ⟨f4TorusSO8 ψ, f4TorusSO8_mem_stabE0 ψ⟩).1.trace : ℝ) : ℂ) ∧
    f4WeylChar ![1, 0, 0, 0] (f4SO8ToTorus ψ) =
      ((spin9AdjChar ⟨f4TorusSO8 ψ, f4TorusSO8_mem_stabE0 ψ⟩ +
        (spin16ToO16 ⟨f4TorusSO8 ψ, f4TorusSO8_mem_stabE0 ψ⟩).1.trace : ℝ) : ℂ) := by
  have hdim36 : spin9AdjChar 1 = 36 := by
    unfold spin9AdjChar; rw [one_pow, map_one]
    change ((1 : Matrix (Fin 9) (Fin 9) ℝ).trace ^ 2 - (1 : Matrix (Fin 9) (Fin 9) ℝ).trace) / 2 = 36
    simp [Matrix.trace_one]; norm_num
  let t : f4StabE0 := ⟨f4TorusSO8 ψ, f4TorusSO8_mem_stabE0 ψ⟩
  have h26 : f4WeylChar ![0, 0, 0, 1] (f4SO8ToTorus ψ) =
      ((1 + (j2ToO9 t).1.trace + (spin16ToO16 t).1.trace : ℝ) : ℂ) := by
    rw [(f4_fundamental_chars_and_tensor_ring _).1.2.1, ← f4Torus_trace26_eq_f4Char26,
      ← f4TorusSO8, ← f4StabE0_trace_branching t]
  have ht2 : t ^ 2 = ⟨f4TorusSO8 (ψ + ψ), f4TorusSO8_mem_stabE0 (ψ + ψ)⟩ :=
    Subtype.ext (by change f4TorusSO8 ψ ^ 2 = f4TorusSO8 (ψ + ψ); rw [sq, f4TorusSO8_add])
  have hadj : spin9AdjChar t = 4 + 2 * ∑ i : Fin 4, Real.cos (ψ i) +
      4 * (Real.cos (ψ 0) * Real.cos (ψ 1) + Real.cos (ψ 0) * Real.cos (ψ 2) +
        Real.cos (ψ 0) * Real.cos (ψ 3) + Real.cos (ψ 1) * Real.cos (ψ 2) +
        Real.cos (ψ 1) * Real.cos (ψ 3) + Real.cos (ψ 2) * Real.cos (ψ 3)) := by
    unfold spin9AdjChar
    rw [ht2, j2ToO9_f4TorusSO8_trace ψ, j2ToO9_f4TorusSO8_trace (ψ + ψ), Fin.sum_univ_four, Fin.sum_univ_four]
    simp only [Pi.add_apply, show ∀ a : ℝ, a + a = 2 * a from fun a => by ring, Real.cos_two_mul]; ring
  have hlong : (∑ c ∈ f4LongRoots, torusChar 4 c (f4SO8ToTorus ψ)) =
      ((4 * (Real.cos (ψ 0) * Real.cos (ψ 1) + Real.cos (ψ 0) * Real.cos (ψ 2) +
        Real.cos (ψ 0) * Real.cos (ψ 3) + Real.cos (ψ 1) * Real.cos (ψ 2) +
        Real.cos (ψ 1) * Real.cos (ψ 3) + Real.cos (ψ 2) * Real.cos (ψ 3)) : ℝ) : ℂ) := by
    have hpair (c : Fin 4 → ℤ) (a : ℝ) (ha : ∑ i : Fin 4, ((f4ToU c i : ℝ) / 2) * ψ i = a) :
        torusChar 4 c (f4SO8ToTorus ψ) + torusChar 4 (-c) (f4SO8ToTorus ψ) = 2 * (Real.cos a : ℂ) := by
      have htc (m : Fin 4 → ℤ) : torusChar 4 m (f4SO8ToTorus ψ) =
          Complex.exp (((∑ i : Fin 4, ((f4ToU m i : ℝ) / 2) * ψ i : ℝ) : ℂ) * Complex.I) := by
        rw [← f4_dot_so8]; simp only [torusChar, Fin.prod_univ_four, Fin.sum_univ_four, ← Complex.exp_add]
        congr 1; push_cast; ring
      have hneg : ∑ i : Fin 4, ((f4ToU (-c) i : ℝ) / 2) * ψ i = -a := by
        rw [← ha, ← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [show f4ToU (-c) i = -f4ToU c i by fin_cases i <;> (simp [f4ToU]; try ring)]; push_cast; ring
      rw [htc, htc, ha, hneg]; apply Complex.ext
      · simp only [Complex.add_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]; ring
      · simp only [Complex.add_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]; ring
    have hquad (c₁ c₂ : Fin 4 → ℤ) (x y : ℝ)
        (h1 : ∑ i : Fin 4, ((f4ToU c₁ i : ℝ) / 2) * ψ i = x + y)
        (h2 : ∑ i : Fin 4, ((f4ToU c₂ i : ℝ) / 2) * ψ i = x - y) :
        torusChar 4 c₁ (f4SO8ToTorus ψ) + torusChar 4 (-c₁) (f4SO8ToTorus ψ) +
          (torusChar 4 c₂ (f4SO8ToTorus ψ) + torusChar 4 (-c₂) (f4SO8ToTorus ψ)) =
        4 * ((Real.cos x * Real.cos y : ℝ) : ℂ) := by
      rw [hpair c₁ (x + y) h1, hpair c₂ (x - y) h2, Real.cos_add, Real.cos_sub]; push_cast; ring
    let L : List (Fin 4 → ℤ) :=
      [f4ToC ![2, 2, 0, 0], -f4ToC ![2, 2, 0, 0], f4ToC ![2, -2, 0, 0], -f4ToC ![2, -2, 0, 0],
       f4ToC ![2, 0, 2, 0], -f4ToC ![2, 0, 2, 0], f4ToC ![2, 0, -2, 0], -f4ToC ![2, 0, -2, 0],
       f4ToC ![2, 0, 0, 2], -f4ToC ![2, 0, 0, 2], f4ToC ![2, 0, 0, -2], -f4ToC ![2, 0, 0, -2],
       f4ToC ![0, 2, 2, 0], -f4ToC ![0, 2, 2, 0], f4ToC ![0, 2, -2, 0], -f4ToC ![0, 2, -2, 0],
       f4ToC ![0, 2, 0, 2], -f4ToC ![0, 2, 0, 2], f4ToC ![0, 2, 0, -2], -f4ToC ![0, 2, 0, -2],
       f4ToC ![0, 0, 2, 2], -f4ToC ![0, 0, 2, 2], f4ToC ![0, 0, 2, -2], -f4ToC ![0, 0, 2, -2]]
    rw [show f4LongRoots = L.toFinset by decide, List.sum_toFinset _ (by decide)]
    simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
    have q01 := hquad (f4ToC ![2, 2, 0, 0]) (f4ToC ![2, -2, 0, 0]) (ψ 0) (ψ 1) (by simp [Fin.sum_univ_four, f4ToU, f4ToC]) (by simp [Fin.sum_univ_four, f4ToU, f4ToC]; ring)
    have q02 := hquad (f4ToC ![2, 0, 2, 0]) (f4ToC ![2, 0, -2, 0]) (ψ 0) (ψ 2) (by simp [Fin.sum_univ_four, f4ToU, f4ToC]) (by simp [Fin.sum_univ_four, f4ToU, f4ToC]; ring)
    have q03 := hquad (f4ToC ![2, 0, 0, 2]) (f4ToC ![2, 0, 0, -2]) (ψ 0) (ψ 3) (by simp [Fin.sum_univ_four, f4ToU, f4ToC]) (by simp [Fin.sum_univ_four, f4ToU, f4ToC]; ring)
    have q12 := hquad (f4ToC ![0, 2, 2, 0]) (f4ToC ![0, 2, -2, 0]) (ψ 1) (ψ 2) (by simp [Fin.sum_univ_four, f4ToU, f4ToC]) (by simp [Fin.sum_univ_four, f4ToU, f4ToC]; ring)
    have q13 := hquad (f4ToC ![0, 2, 0, 2]) (f4ToC ![0, 2, 0, -2]) (ψ 1) (ψ 3) (by simp [Fin.sum_univ_four, f4ToU, f4ToC]) (by simp [Fin.sum_univ_four, f4ToU, f4ToC]; ring)
    have q23 := hquad (f4ToC ![0, 0, 2, 2]) (f4ToC ![0, 0, 2, -2]) (ψ 2) (ψ 3) (by simp [Fin.sum_univ_four, f4ToU, f4ToC]) (by simp [Fin.sum_univ_four, f4ToU, f4ToC]; ring)
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_ofNat] at q01 q02 q03 q12 q13 q23 ⊢
    linear_combination q01 + q02 + q03 + q12 + q13 + q23
  refine ⟨hdim36, h26, ?_⟩
  rw [(f4_fundamental_chars_and_tensor_ring _).1.2.2,
    show f4Char52 (f4SO8ToTorus ψ) = 2 + f4Char26 (f4SO8ToTorus ψ) + ∑ c ∈ f4LongRoots, torusChar 4 c (f4SO8ToTorus ψ) by unfold f4Char52 f4Char26; ring,
    ← (f4_fundamental_chars_and_tensor_ring _).1.2.1, h26, hlong, j2ToO9_f4TorusSO8_trace ψ, hadj]
  push_cast; ring

/-! ### 3. Stone–Weierstrass Uniform Density on `T⁴ / W(F₄)` -/

/-- The standard torus coordinate map `θ ↦ (e^{i θ₀}, e^{i θ₁}, e^{i θ₂}, e^{i θ₃})`. -/
def f4Exp (θ : Fin 4 → ℝ) : Fin 4 → ℂ := fun i => Complex.exp ((θ i : ℂ) * Complex.I)

/-- The compact 4-torus `T⁴ = range(f4Exp) ⊂ ℂ⁴`. -/
abbrev F4Torus4 : Set (Fin 4 → ℂ) := Set.range f4Exp

private lemma continuous_f4Exp : Continuous f4Exp :=
  continuous_pi fun i => Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_apply i)).mul continuous_const)

private lemma f4Exp_periodic (θ : Fin 4 → ℝ) (k : Fin 4 → ℤ) :
    f4Exp (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = f4Exp θ := funext fun i => by
  simp only [f4Exp, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast,
    add_mul, Complex.exp_add, show 2 * (Real.pi : ℂ) * (k i : ℂ) * Complex.I = (k i : ℂ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma f4Exp_eq_iff (θ₁ θ₂ : Fin 4 → ℝ) :
    f4Exp θ₁ = f4Exp θ₂ ↔ ∃ k : Fin 4 → ℤ, ∀ i, θ₁ i = θ₂ i + 2 * Real.pi * (k i : ℝ) := by
  refine ⟨fun h => ?_, fun ⟨k, hk⟩ => by rw [show θ₁ = fun i => θ₂ i + 2 * Real.pi * (k i : ℝ) from funext hk, f4Exp_periodic]⟩
  have hex (i : Fin 4) : ∃ n : ℤ, θ₁ i = θ₂ i + 2 * Real.pi * (n : ℝ) := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (congrFun h i)
    have him := congrArg Complex.im hn
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
    exact ⟨n, by linarith⟩
  exact ⟨fun i => (hex i).choose, fun i => (hex i).choose_spec⟩

private abbrev f4Cube : Set (Fin 4 → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) (2 * Real.pi))
private lemma isCompact_f4Cube : IsCompact f4Cube := isCompact_univ_pi fun _ => isCompact_Icc

private lemma f4Exp_image_cube : f4Exp '' f4Cube = F4Torus4 := by
  refine Set.Subset.antisymm (Set.image_subset_range _ _) ?_
  rintro _ ⟨θ, rfl⟩; let k : Fin 4 → ℤ := fun i => Int.floor (θ i / (2 * Real.pi))
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨fun i => θ i + 2 * Real.pi * (-k i : ℤ), fun i _ => ?_, f4Exp_periodic θ (fun i => -k i)⟩
  have hlo : (k i : ℝ) * (2 * Real.pi) ≤ θ i := (le_div_iff₀ h2pi).mp (Int.floor_le _)
  have hhi : θ i < ((k i : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
  exact ⟨by simp only [Int.cast_neg]; linarith, by simp only [Int.cast_neg]; linarith⟩

private instance compactSpace_f4Torus4 : CompactSpace F4Torus4 :=
  isCompact_iff_compactSpace.mp (f4Exp_image_cube ▸ isCompact_f4Cube.image continuous_f4Exp)

private lemma f4Torus4_ne_zero (z : F4Torus4) (i : Fin 4) : z.1 i ≠ 0 := by
  obtain ⟨θ, hθ⟩ := z.2; rw [← hθ]; exact Complex.exp_ne_zero _

private lemma f4Torus4_star (z : F4Torus4) (i : Fin 4) : star (z.1 i) = (z.1 i)⁻¹ := by
  obtain ⟨θ, hθ⟩ := z.2; rw [← hθ, f4Exp, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]; simp [Complex.conj_ofReal]

private def f4TorusMonomial (c : Fin 4 → ℤ) : C(F4Torus4, ℂ) :=
  ⟨fun z => ∏ i : Fin 4, (z.1 i) ^ (c i),
    continuous_finsetProd _ fun i _ => ((continuous_apply i).comp continuous_subtype_val).zpow₀ (c i) (fun z => Or.inl (f4Torus4_ne_zero z i))⟩

private lemma f4TorusMonomial_eval (c : Fin 4 → ℤ) (θ : Fin 4 → ℝ) :
    f4TorusMonomial c ⟨f4Exp θ, ⟨θ, rfl⟩⟩ = torusChar 4 c θ := by
  change ∏ i : Fin 4, (f4Exp θ i) ^ (c i) = ∏ i : Fin 4, Complex.exp ((c i : ℂ) * (θ i : ℂ) * Complex.I)
  exact Finset.prod_congr rfl fun i _ => by rw [f4Exp, ← Complex.exp_int_mul]; congr 1; ring

private abbrev f4TrigSubmodule : Submodule ℂ C(F4Torus4, ℂ) := Submodule.span ℂ (Set.range f4TorusMonomial)

private def f4TrigStarSubalgebra : StarSubalgebra ℂ C(F4Torus4, ℂ) where
  carrier := f4TrigSubmodule
  mul_mem' {x y} hx hy := Submodule.span_induction (p := fun x _ => x * y ∈ f4TrigSubmodule) (by
    rintro _ ⟨c, rfl⟩
    exact Submodule.span_induction (p := fun y _ => f4TorusMonomial c * y ∈ f4TrigSubmodule) (by
      rintro _ ⟨d, rfl⟩
      rw [show f4TorusMonomial c * f4TorusMonomial d = f4TorusMonomial (c + d) by
        ext z; simp only [f4TorusMonomial, ContinuousMap.mul_apply, ContinuousMap.coe_mk, ← Finset.prod_mul_distrib, Pi.add_apply]
        exact Finset.prod_congr rfl fun i _ => (zpow_add₀ (f4Torus4_ne_zero z i) (c i) (d i)).symm]
      exact Submodule.subset_span ⟨c + d, rfl⟩)
      (by simp) (fun _ _ _ _ hu hv => by rw [mul_add]; exact Submodule.add_mem _ hu hv) (fun a _ _ hu => by rw [mul_smul_comm]; exact Submodule.smul_mem _ a hu) hy)
    (by simp) (fun _ _ _ _ hu hv => by rw [add_mul]; exact Submodule.add_mem _ hu hv) (fun a _ _ hu => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hu) hx
  one_mem' := by rw [show (1 : C(F4Torus4, ℂ)) = f4TorusMonomial 0 by ext z; simp [f4TorusMonomial]]; exact Submodule.subset_span ⟨0, rfl⟩
  add_mem' hx hy := Submodule.add_mem _ hx hy; zero_mem' := Submodule.zero_mem _
  algebraMap_mem' a := by rw [show (algebraMap ℂ C(F4Torus4, ℂ)) a = a • f4TorusMonomial 0 by ext z; simp [f4TorusMonomial]]; exact Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩)
  star_mem' {x} hx := Submodule.span_induction (p := fun x _ => star x ∈ f4TrigSubmodule) (by
    rintro _ ⟨c, rfl⟩
    rw [show star (f4TorusMonomial c) = f4TorusMonomial (-c) by
      ext z; simp only [f4TorusMonomial, ContinuousMap.star_apply, ContinuousMap.coe_mk, star_prod, Pi.neg_apply]
      exact Finset.prod_congr rfl fun i _ => by rw [star_zpow₀, f4Torus4_star z i, inv_zpow', zpow_neg]]
    exact Submodule.subset_span ⟨-c, rfl⟩)
    (by simp) (fun _ _ _ _ hu hv => by rw [star_add]; exact Submodule.add_mem _ hu hv) (fun a _ _ hu => by rw [star_smul]; exact Submodule.smul_mem _ (star a) hu) hx

private lemma f4TrigStarSubalgebra_separatesPoints : f4TrigStarSubalgebra.SeparatesPoints := fun x y hxy => by
  obtain ⟨i, hi⟩ : ∃ i : Fin 4, x.1 i ≠ y.1 i := by by_contra hall; push Not at hall; exact hxy (Subtype.ext (funext hall))
  refine ⟨f4TorusMonomial (Pi.single i 1), ⟨f4TorusMonomial (Pi.single i 1), Submodule.subset_span ⟨Pi.single i 1, rfl⟩, rfl⟩, ?_⟩
  have heval (z : F4Torus4) : f4TorusMonomial (Pi.single i 1) z = z.1 i := by
    simp only [f4TorusMonomial, ContinuousMap.coe_mk]
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (fun h => (h (Finset.mem_univ _)).elim)]; simp
  rw [heval x, heval y]; exact hi

private lemma f4AlgEval_weylInv_mem_realChar_span {p : F4Alg} (hinv : ∀ w : F4Weyl, f4AlgAct w p = p) :
    (fun θ : Fin 4 → ℝ => (f4AlgEval θ p).re) ∈ Submodule.span ℝ (Set.range f4RealChar) ∧
    ∀ θ : Fin 4 → ℝ, ((f4AlgEval θ p).re : ℂ) = f4AlgEval θ p := by
  have hmem := f4_weylInv_mem_char_span hinv
  exact ⟨AddSubgroup.closure_induction (p := fun q _ => (fun θ => (f4AlgEval θ q).re) ∈ Submodule.span ℝ (Set.range f4RealChar))
      (by rintro _ ⟨lam, rfl⟩; exact Submodule.subset_span ⟨lam, rfl⟩) (by simp only [map_zero, Complex.zero_re]; exact Submodule.zero_mem _)
      (fun _ _ _ _ ha hb => by simp only [map_add, Complex.add_re]; exact Submodule.add_mem _ ha hb)
      (fun _ _ ha => by simp only [map_neg, Complex.neg_re]; exact Submodule.neg_mem _ ha) hmem,
    fun θ => AddSubgroup.closure_induction (p := fun q _ => ((f4AlgEval θ q).re : ℂ) = f4AlgEval θ q)
      (by rintro _ ⟨lam, rfl⟩; exact f4RealChar_eq_complex lam θ) (by simp)
      (fun _ _ _ _ ha hb => by simp [ha, hb]) (fun _ _ ha => by simp [ha]) hmem⟩

/-- **Stone–Weierstrass Uniform Density on `T⁴ / W(F₄)`:**
Every continuous `2π`-periodic `W(F₄)`-invariant real function `f : (Fin 4 → ℝ) → ℝ` is uniformly
approximated to within any `ε > 0` by a finite `ℝ`-linear combination of `F₄` Weyl characters
`f4RealChar lam` (equivalently `f4WeylChar lam`). -/
theorem f4_torus_class_function_uniform_approx_by_chars
    (f : (Fin 4 → ℝ) → ℝ) (hcont : Continuous f)
    (hper : ∀ (θ : Fin 4 → ℝ) (k : Fin 4 → ℤ), f (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = f θ)
    (hinv : ∀ (w : F4Weyl) (θ : Fin 4 → ℝ), f (f4TorusAngleAct w θ) = f θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (Fin 4 → ℕ)) (c : (Fin 4 → ℕ) → ℝ),
      (∀ θ : Fin 4 → ℝ, |f θ - ∑ lam ∈ S, c lam * f4RealChar lam θ| < ε) ∧
      (∀ θ : Fin 4 → ℝ, ‖(f θ : ℂ) - ∑ lam ∈ S, (c lam : ℂ) * f4WeylChar lam θ‖ < ε) := by
  have : CompactSpace f4Cube := isCompact_iff_compactSpace.mp isCompact_f4Cube
  let π : f4Cube → F4Torus4 := fun x => ⟨f4Exp x.1, ⟨x.1, rfl⟩⟩
  have hπ_cont : Continuous π := (continuous_f4Exp.comp continuous_subtype_val).subtype_mk _
  have hπ_quot : Topology.IsQuotientMap π := hπ_cont.isClosedMap.isQuotientMap hπ_cont fun z => by
    have hz : z.1 ∈ f4Exp '' f4Cube := by rw [f4Exp_image_cube]; exact z.2
    obtain ⟨θ, hθ, hEq⟩ := hz; exact ⟨⟨θ, hθ⟩, Subtype.ext hEq⟩
  let fbar : F4Torus4 → ℂ := fun z => (f z.2.choose : ℂ)
  have hfbar_eq (θ : Fin 4 → ℝ) : fbar ⟨f4Exp θ, ⟨θ, rfl⟩⟩ = (f θ : ℂ) := by
    obtain ⟨k, hk⟩ := (f4Exp_eq_iff _ _).mp (⟨f4Exp θ, ⟨θ, rfl⟩⟩ : F4Torus4).2.choose_spec
    change (f _ : ℂ) = (f θ : ℂ); rw [show (⟨f4Exp θ, ⟨θ, rfl⟩⟩ : F4Torus4).2.choose = fun i => θ i + 2 * Real.pi * (k i : ℝ) from funext hk, hper]
  let F : C(F4Torus4, ℂ) := ⟨fbar, hπ_quot.continuous_iff.mpr <| by
    rw [show fbar ∘ π = fun x : f4Cube => (f x.1 : ℂ) from funext fun x => hfbar_eq x.1]
    exact Complex.continuous_ofReal.comp (hcont.comp continuous_subtype_val)⟩
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints f4TrigStarSubalgebra f4TrigStarSubalgebra_separatesPoints
  obtain ⟨q, hq_mem, hq_dist⟩ := Metric.mem_closure_iff.mp
    (show F ∈ closure (f4TrigStarSubalgebra : Set C(F4Torus4, ℂ)) from show F ∈ f4TrigStarSubalgebra.topologicalClosure from htop.symm ▸ trivial) ε hε
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hq_mem
  have hq_eval (θ : Fin 4 → ℝ) : q ⟨f4Exp θ, ⟨θ, rfl⟩⟩ = ∑ m ∈ a.support, a m * torusChar 4 m θ := by
    simpa [Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply, f4TorusMonomial_eval] using congrArg (fun g : C(F4Torus4, ℂ) => g ⟨f4Exp θ, ⟨θ, rfl⟩⟩) ha.symm
  let p_avg (m : Fin 4 → ℤ) : F4Alg := ∑ w : F4Weyl, f4AlgAct w (AddMonoidAlgebra.single m 1)
  have hp_inv (m : Fin 4 → ℤ) (u : F4Weyl) : f4AlgAct u (p_avg m) = p_avg m := by
    simp only [p_avg, map_sum]
    exact Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun w => by rw [f4AlgAct_single, f4AlgAct_single, f4AlgAct_single, ← mul_smul]; rfl
  have hp_eval (m : Fin 4 → ℤ) (θ : Fin 4 → ℝ) : f4AlgEval θ (p_avg m) = ∑ w : F4Weyl, torusChar 4 m (f4TorusAngleAct w θ) := by
    simp only [p_avg, map_sum]
    exact Fintype.sum_equiv (Equiv.inv F4Weyl) _ _ fun w => by
      change f4AlgEval θ (f4AlgAct w (AddMonoidAlgebra.single m 1)) = torusChar 4 m (f4TorusAngleAct w⁻¹ θ)
      rw [f4AlgAct_single, f4AlgEval_single, Int.cast_one, one_mul, torusChar_f4TorusAngleAct, inv_inv]
  let avgFn : (Fin 4 → ℝ) → ℝ := fun θ => ((1152 : ℝ)⁻¹) * ∑ m ∈ a.support, (a m).re * (f4AlgEval θ (p_avg m)).re
  have havg_mem : avgFn ∈ Submodule.span ℝ (Set.range f4RealChar) := Submodule.smul_mem _ _ <| by
    rw [show (fun θ => ∑ m ∈ a.support, (a m).re * (f4AlgEval θ (p_avg m)).re) = ∑ m ∈ a.support, (a m).re • (fun θ => (f4AlgEval θ (p_avg m)).re) from funext fun θ => by simp [Finset.sum_apply]]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (f4AlgEval_weylInv_mem_realChar_span (hp_inv m)).1
  have havg_eq (θ : Fin 4 → ℝ) : avgFn θ = ((1152 : ℝ)⁻¹) * ∑ w : F4Weyl, (q ⟨f4Exp (f4TorusAngleAct w θ), ⟨_, rfl⟩⟩).re := by
    simp only [avgFn]; congr 1; simp_rw [hq_eval, Complex.re_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h1 : (a m * f4AlgEval θ (p_avg m)).re = (a m).re * (f4AlgEval θ (p_avg m)).re := by
      rw [← (f4AlgEval_weylInv_mem_realChar_span (hp_inv m)).2 θ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [← h1, hp_eval, Finset.mul_sum, Complex.re_sum]
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp havg_mem
  have hc_eval (θ : Fin 4 → ℝ) : ∑ lam ∈ c.support, c lam * f4RealChar lam θ = avgFn θ := by
    simpa [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc θ
  have hbound (θ : Fin 4 → ℝ) : |f θ - avgFn θ| < ε := by
    have h1152 : (Fintype.card F4Weyl : ℝ) = 1152 := by exact_mod_cast card_f4Weyl
    have hdiff : f θ - avgFn θ = ((1152 : ℝ)⁻¹) * ∑ w : F4Weyl, (f (f4TorusAngleAct w θ) - (q ⟨f4Exp (f4TorusAngleAct w θ), ⟨_, rfl⟩⟩).re) := by
      rw [havg_eq, Finset.sum_sub_distrib, Finset.sum_congr rfl fun w _ => hinv w θ, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h1152]; ring
    have hterm (w : F4Weyl) : |f (f4TorusAngleAct w θ) - (q ⟨f4Exp (f4TorusAngleAct w θ), ⟨_, rfl⟩⟩).re| < ε := by
      rw [show f (f4TorusAngleAct w θ) - (q ⟨f4Exp (f4TorusAngleAct w θ), ⟨_, rfl⟩⟩).re = ((F - q) ⟨f4Exp (f4TorusAngleAct w θ), ⟨_, rfl⟩⟩).re by
        simp only [ContinuousMap.sub_apply, F, ContinuousMap.coe_mk, hfbar_eq, Complex.sub_re, Complex.ofReal_re]]
      exact lt_of_le_of_lt (Complex.abs_re_le_norm _) (lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm (F - q) _) (by rwa [← dist_eq_norm]))
    rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (1152 : ℝ)⁻¹)]
    have hsum_lt : |∑ w : F4Weyl, (f (f4TorusAngleAct w θ) - (q ⟨f4Exp (f4TorusAngleAct w θ), ⟨_, rfl⟩⟩).re)| < 1152 * ε :=
      calc _ ≤ ∑ w : F4Weyl, |f (f4TorusAngleAct w θ) - (q ⟨f4Exp (f4TorusAngleAct w θ), ⟨_, rfl⟩⟩).re| := Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _w : F4Weyl, ε := Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun w _ => hterm w
        _ = 1152 * ε := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, h1152]
    nlinarith
  refine ⟨c.support, fun lam => c lam, fun θ => by rw [hc_eval]; exact hbound θ, fun θ => ?_⟩
  rw [show (f θ : ℂ) - ∑ lam ∈ c.support, (c lam : ℂ) * f4WeylChar lam θ = ((f θ - ∑ lam ∈ c.support, c lam * f4RealChar lam θ : ℝ) : ℂ) by
    simp_rw [← f4RealChar_eq_complex]; push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, hc_eval]; exact hbound θ

/-! ### 4. Exact `W(F₄)`-Orbit Separation Theorem on `T⁴` (`f4TorusSO8_orbit_iff_chars_eq`) -/

private lemma rot8Mat_eq_iff (φ₁ φ₂ : Fin 4 → ℝ) :
    rot8Mat φ₁ = rot8Mat φ₂ ↔ ∀ k : Fin 4, Complex.exp ((φ₁ k : ℂ) * Complex.I) = Complex.exp ((φ₂ k : ℂ) * Complex.I) := by
  refine ⟨fun h k => ?_, fun h => Matrix.ext fun i j => ?_⟩
  · simpa [toC4_rot8Mat_mulVec, toC4_ofC4, Pi.single_eq_same] using
      congrArg (fun M : Matrix (Fin 8) (Fin 8) ℝ => (toC4 (M *ᵥ ofC4 (Pi.single k (1 : ℂ)))) k) h
  · have hmul (x : OctR) : rot8Mat φ₁ *ᵥ x = rot8Mat φ₂ *ᵥ x := toC4_injective <| by rw [toC4_rot8Mat_mulVec, toC4_rot8Mat_mulVec]; funext k; rw [h k]
    simpa [Matrix.mulVec_single_one] using congrFun (hmul (Pi.single j 1)) i

/-- Exact period lattice of `f4Torus`: `f4Torus θ₁ = f4Torus θ₂ ↔ f4Exp θ₁ = f4Exp θ₂`. -/
theorem f4Torus_eq_iff_f4Exp_eq (θ₁ θ₂ : Fin 4 → ℝ) : f4Torus θ₁ = f4Torus θ₂ ↔ f4Exp θ₁ = f4Exp θ₂ := by
  constructor
  · intro h; have hmat : (f4Torus θ₁).1.1 = (f4Torus θ₂).1.1 := congrArg (fun g : CompactF4 => g.1.1) h
    have hr1 : rot8Mat (f4Ang1 θ₁) = rot8Mat (f4Ang1 θ₂) := Matrix.ext fun i j => by
      simpa [f4Torus, albertOff1, toAlbert_blockAlbertMat_mulVec, Matrix.mulVec_single_one] using
        congrArg (fun M : Mat27R => (toAlbert (M *ᵥ albertOff1 (Pi.single j 1))).2.1 i) hmat
    have hr3 : rot8Mat (f4Ang3 θ₁) = rot8Mat (f4Ang3 θ₂) := Matrix.ext fun i j => by
      simpa [f4Torus, albertOff3, toAlbert_blockAlbertMat_mulVec, Matrix.mulVec_single_one] using
        congrArg (fun M : Mat27R => (toAlbert (M *ᵥ albertOff3 (Pi.single j 1))).2.2.2 i) hmat
    have he1 := (rot8Mat_eq_iff _ _).mp hr1; have he3 := (rot8Mat_eq_iff _ _).mp hr3
    funext k; fin_cases k
    · have h0 := he3 0; simp only [f4Ang3, Matrix.cons_val_zero, Complex.ofReal_neg, neg_mul, Complex.exp_neg] at h0; exact inv_injective h0
    · simpa [f4Ang1, f4Exp] using he1 1
    · simpa [f4Ang1, f4Exp] using he1 2
    · simpa [f4Ang1, f4Exp] using he1 3
  · intro h; obtain ⟨k, hk⟩ := (f4Exp_eq_iff θ₁ θ₂).mp h
    have hsh (a b : ℝ) (n : ℤ) (hab : a = b + 2 * Real.pi * (n : ℝ)) : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I) := by
      rw [hab]; push_cast; rw [add_mul, Complex.exp_add, show 2 * (Real.pi : ℂ) * (n : ℂ) * Complex.I = (n : ℂ) * (2 * Real.pi * Complex.I) by ring, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    have hr1 : rot8Mat (f4Ang1 θ₁) = rot8Mat (f4Ang1 θ₂) := (rot8Mat_eq_iff _ _).mpr fun i => by
      fin_cases i; exacts [hsh _ _ (2 * k 0 - k 1 - k 2 - k 3) (by simp [f4Ang1, hk]; ring),
        hsh _ _ (k 1) (by simp [f4Ang1, hk]), hsh _ _ (k 2) (by simp [f4Ang1, hk]), hsh _ _ (k 3) (by simp [f4Ang1, hk])]
    have hr2 : rot8Mat (f4Ang2 θ₁) = rot8Mat (f4Ang2 θ₂) := (rot8Mat_eq_iff _ _).mpr fun i => by
      fin_cases i; exacts [hsh _ _ (-k 0 + k 1 + k 2 + k 3) (by simp [f4Ang2, hk]; ring),
        hsh _ _ (k 1 - k 0) (by simp [f4Ang2, hk]; ring), hsh _ _ (k 2 - k 0) (by simp [f4Ang2, hk]; ring), hsh _ _ (k 3 - k 0) (by simp [f4Ang2, hk]; ring)]
    have hr3 : rot8Mat (f4Ang3 θ₁) = rot8Mat (f4Ang3 θ₂) := (rot8Mat_eq_iff _ _).mpr fun i => by
      fin_cases i; exacts [hsh _ _ (-k 0) (by simp [f4Ang3, hk]; ring),
        hsh _ _ (k 0 - k 2 - k 3) (by simp [f4Ang3, hk]; ring), hsh _ _ (k 0 - k 1 - k 3) (by simp [f4Ang3, hk]; ring), hsh _ _ (k 0 - k 1 - k 2) (by simp [f4Ang3, hk]; ring)]
    exact Subtype.ext <| Subtype.ext <| by
      change blockAlbertMat 1 (rot8Mat (f4Ang1 θ₁)) (rot8Mat (f4Ang2 θ₁)) (rot8Mat (f4Ang3 θ₁)) =
        blockAlbertMat 1 (rot8Mat (f4Ang1 θ₂)) (rot8Mat (f4Ang2 θ₂)) (rot8Mat (f4Ang3 θ₂))
      rw [hr1, hr2, hr3]

private lemma f4TorusAngleAct_one (θ : Fin 4 → ℝ) : f4TorusAngleAct 1 θ = θ := by
  unfold f4TorusAngleAct; rw [inv_one]; change ((1 : Matrix (Fin 4) (Fin 4) ℤ).map (Int.cast : ℤ → ℝ))ᵀ *ᵥ θ = θ
  rw [show (1 : Matrix (Fin 4) (Fin 4) ℤ).map (Int.cast : ℤ → ℝ) = 1 from by ext i j; simp [Matrix.one_apply], Matrix.transpose_one, Matrix.one_mulVec]

private lemma f4TorusAngleAct_mul (u v : F4Weyl) (θ : Fin 4 → ℝ) :
    f4TorusAngleAct u (f4TorusAngleAct v θ) = f4TorusAngleAct (u * v) θ := by
  unfold f4TorusAngleAct; rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
  have hm : v⁻¹.val.map (Int.cast : ℤ → ℝ) * u⁻¹.val.map (Int.cast : ℤ → ℝ) = ((u * v)⁻¹.val).map (Int.cast : ℤ → ℝ) := by
    rw [mul_inv_rev]; ext i j; change ∑ k, (v⁻¹.val i k : ℝ) * (u⁻¹.val k j : ℝ) = ((v⁻¹.val * u⁻¹.val) i j : ℝ); simp [Matrix.mul_apply]
  rw [hm]

private lemma f4Exp_torusAngleAct_periodic (w : F4Weyl) (θ : Fin 4 → ℝ) (k : Fin 4 → ℤ) :
    f4Exp (f4TorusAngleAct w (fun i => θ i + 2 * Real.pi * (k i : ℝ))) = f4Exp (f4TorusAngleAct w θ) := by
  let k' : Fin 4 → ℤ := w⁻¹.valᵀ *ᵥ k
  have hlin : f4TorusAngleAct w (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = fun i => f4TorusAngleAct w θ i + 2 * Real.pi * (k' i : ℝ) := funext fun i => by
    simp only [f4TorusAngleAct, k', Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hlin, f4Exp_periodic]

private lemma f4_fund_eq_imp_all_chars_eq {θ₁ θ₂ : Fin 4 → ℝ}
    (hfund : ∀ i : Fin 4, f4WeylChar (Pi.single i 1) θ₁ = f4WeylChar (Pi.single i 1) θ₂) (lam : Fin 4 → ℕ) :
    f4WeylChar lam θ₁ = f4WeylChar lam θ₂ :=
  Subring.closure_induction (p := fun q _ => f4AlgEval θ₁ q = f4AlgEval θ₂ q)
    (by rintro _ ⟨i, rfl⟩; exact hfund i) (by simp) (by simp) (fun _ _ _ _ ha hb => by simp [ha, hb])
    (fun _ _ ha => by simp [ha]) (fun _ _ _ _ ha hb => by simp [ha, hb]) (f4_weylInv_mem_fund_subring (fun w => f4AlgAct_weylCharPoly w lam))

private lemma f4Torus_orbit_iff_chars_eq (θ₁ θ₂ : Fin 4 → ℝ) :
    (∃ w : F4Weyl, f4Torus (f4TorusAngleAct w θ₁) = f4Torus θ₂) ↔ ∀ lam : Fin 4 → ℕ, f4WeylChar lam θ₁ = f4WeylChar lam θ₂ := by
  constructor
  · rintro ⟨w, hw⟩ lam; obtain ⟨k, hk⟩ := (f4Exp_eq_iff _ _).mp ((f4Torus_eq_iff_f4Exp_eq _ _).mp hw.symm)
    rw [show θ₂ = fun i => f4TorusAngleAct w θ₁ i + 2 * Real.pi * (k i : ℝ) from funext hk,
      (f4WeylChar_props lam).2.1 k (f4TorusAngleAct w θ₁), (f4WeylChar_props lam).2.2.2.1 w θ₁]
  · intro hall; by_contra hnot; push Not at hnot
    let bump : (Fin 4 → ℝ) → ℝ := fun θ => ∏ w : F4Weyl, dist (f4Exp (f4TorusAngleAct w θ)) (f4Exp θ₁)
    have hcont_act (w : F4Weyl) : Continuous (f4TorusAngleAct w) := continuous_pi fun i => by
      unfold f4TorusAngleAct; simp only [Matrix.mulVec, dotProduct]; exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
    have hcont : Continuous bump := continuous_finsetProd _ fun w _ => (continuous_f4Exp.comp (hcont_act w)).dist continuous_const
    have hper (θ : Fin 4 → ℝ) (k : Fin 4 → ℤ) : bump (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = bump θ :=
      Finset.prod_congr rfl fun w _ => by rw [f4Exp_torusAngleAct_periodic]
    have hinv (u : F4Weyl) (θ : Fin 4 → ℝ) : bump (f4TorusAngleAct u θ) = bump θ :=
      Fintype.prod_equiv (Equiv.mulRight u) _ _ fun w => by rw [f4TorusAngleAct_mul]; rfl
    have hb1 : bump θ₁ = 0 := Finset.prod_eq_zero (Finset.mem_univ (1 : F4Weyl)) (by rw [f4TorusAngleAct_one, dist_self])
    have hb2 : 0 < bump θ₂ := Finset.prod_pos fun w _ => dist_pos.mpr fun hEq => by
      obtain ⟨k, hk⟩ := (f4Exp_eq_iff _ _).mp hEq
      have he2 := congrArg (fun φ => f4Exp (f4TorusAngleAct w⁻¹ φ)) (funext hk)
      rw [f4Exp_torusAngleAct_periodic, f4TorusAngleAct_mul, inv_mul_cancel, f4TorusAngleAct_one] at he2
      exact hnot w⁻¹ ((f4Torus_eq_iff_f4Exp_eq _ _).mpr he2.symm)
    obtain ⟨S, c, happrox, _⟩ := f4_torus_class_function_uniform_approx_by_chars bump hcont hper hinv (half_pos hb2)
    have hp_eq : ∑ lam ∈ S, c lam * f4RealChar lam θ₁ = ∑ lam ∈ S, c lam * f4RealChar lam θ₂ :=
      Finset.sum_congr rfl fun lam _ => by simp only [f4RealChar, hall lam]
    have h1 := happrox θ₁; have h2 := happrox θ₂; rw [hb1, zero_sub, abs_neg] at h1; rw [← hp_eq] at h2
    linarith [(abs_lt.mp h1).1, (abs_lt.mp h1).2, (abs_lt.mp h2).1, (abs_lt.mp h2).2]

/-- **Exact `W(F₄)`-Orbit Separation Theorem on `T⁴`:**
For any two `SO(8)` torus angles `ψ₁, ψ₂ : Fin 4 → ℝ`, `f4TorusSO8 ψ₁` and `f4TorusSO8 ψ₂` lie in
the same `W(F₄)`-orbit iff they are conjugate by a concrete Weyl normalizer `n ∈ N_{F₄}(T⁴)` iff all
`f4WeylChar lam` agree iff just the 4 fundamental characters `(χ₅₂, χ₁₂₇₄, χ₂₇₃, χ₂₆)` agree. -/
theorem f4TorusSO8_orbit_iff_chars_eq (ψ₁ ψ₂ : Fin 4 → ℝ) :
    ((∃ w : F4Weyl, f4TorusSO8 ((f4WeylMat w).1 *ᵥ ψ₁) = f4TorusSO8 ψ₂) ↔
      (∃ n : CompactF4, (∃ w : F4Weyl, ∀ ψ : Fin 4 → ℝ, n * f4TorusSO8 ψ * n⁻¹ = f4TorusSO8 ((f4WeylMat w).1 *ᵥ ψ)) ∧
        n * f4TorusSO8 ψ₁ * n⁻¹ = f4TorusSO8 ψ₂)) ∧
    ((∃ w : F4Weyl, f4TorusSO8 ((f4WeylMat w).1 *ᵥ ψ₁) = f4TorusSO8 ψ₂) ↔
      ∀ lam : Fin 4 → ℕ, f4WeylChar lam (f4SO8ToTorus ψ₁) = f4WeylChar lam (f4SO8ToTorus ψ₂)) ∧
    ((∃ w : F4Weyl, f4TorusSO8 ((f4WeylMat w).1 *ᵥ ψ₁) = f4TorusSO8 ψ₂) ↔
      ∀ i : Fin 4, f4WeylChar (Pi.single i 1) (f4SO8ToTorus ψ₁) = f4WeylChar (Pi.single i 1) (f4SO8ToTorus ψ₂)) ∧
    ((∃ w : F4Weyl, f4TorusSO8 ((f4WeylMat w).1 *ᵥ ψ₁) = f4TorusSO8 ψ₂) ↔
      f4WeylChar ![1, 0, 0, 0] (f4SO8ToTorus ψ₁) = f4WeylChar ![1, 0, 0, 0] (f4SO8ToTorus ψ₂) ∧
      f4WeylChar ![0, 1, 0, 0] (f4SO8ToTorus ψ₁) = f4WeylChar ![0, 1, 0, 0] (f4SO8ToTorus ψ₂) ∧
      f4WeylChar ![0, 0, 1, 0] (f4SO8ToTorus ψ₁) = f4WeylChar ![0, 0, 1, 0] (f4SO8ToTorus ψ₂) ∧
      f4WeylChar ![0, 0, 0, 1] (f4SO8ToTorus ψ₁) = f4WeylChar ![0, 0, 0, 1] (f4SO8ToTorus ψ₂)) := by
  have horb_all : (∃ w : F4Weyl, f4TorusSO8 ((f4WeylMat w).1 *ᵥ ψ₁) = f4TorusSO8 ψ₂) ↔
      ∀ lam : Fin 4 → ℕ, f4WeylChar lam (f4SO8ToTorus ψ₁) = f4WeylChar lam (f4SO8ToTorus ψ₂) := by
    rw [show (∃ w : F4Weyl, f4TorusSO8 ((f4WeylMat w).1 *ᵥ ψ₁) = f4TorusSO8 ψ₂) ↔
      ∃ w : F4Weyl, f4Torus (f4TorusAngleAct w (f4SO8ToTorus ψ₁)) = f4Torus (f4SO8ToTorus ψ₂) from
        exists_congr fun w => by rw [f4TorusSO8, f4TorusSO8, f4SO8ToTorus_f4WeylMat]]
    exact f4Torus_orbit_iff_chars_eq _ _
  have horb_fund : (∃ w : F4Weyl, f4TorusSO8 ((f4WeylMat w).1 *ᵥ ψ₁) = f4TorusSO8 ψ₂) ↔
      ∀ i : Fin 4, f4WeylChar (Pi.single i 1) (f4SO8ToTorus ψ₁) = f4WeylChar (Pi.single i 1) (f4SO8ToTorus ψ₂) :=
    ⟨fun h i => horb_all.mp h (Pi.single i 1), fun h => horb_all.mpr (f4_fund_eq_imp_all_chars_eq h)⟩
  have hnorm : (∃ w : F4Weyl, f4TorusSO8 ((f4WeylMat w).1 *ᵥ ψ₁) = f4TorusSO8 ψ₂) ↔
      ∃ n : CompactF4, (∃ w : F4Weyl, ∀ ψ : Fin 4 → ℝ, n * f4TorusSO8 ψ * n⁻¹ = f4TorusSO8 ((f4WeylMat w).1 *ᵥ ψ)) ∧
        n * f4TorusSO8 ψ₁ * n⁻¹ = f4TorusSO8 ψ₂ :=
    ⟨fun ⟨w, hw⟩ => let ⟨n, hn⟩ := compactF4_realizes_all_weyl w; ⟨n, ⟨w, hn⟩, by rw [hn ψ₁, hw]⟩,
     fun ⟨_, ⟨w, hn⟩, hc⟩ => ⟨w, by rw [← hn ψ₁, hc]⟩⟩
  have hs0 : Pi.single (0 : Fin 4) (1 : ℕ) = ![1, 0, 0, 0] := by decide
  have hs1 : Pi.single (1 : Fin 4) (1 : ℕ) = ![0, 1, 0, 0] := by decide
  have hs2 : Pi.single (2 : Fin 4) (1 : ℕ) = ![0, 0, 1, 0] := by decide
  have hs3 : Pi.single (3 : Fin 4) (1 : ℕ) = ![0, 0, 0, 1] := by decide
  refine ⟨hnorm, horb_all, horb_fund, horb_fund.trans ⟨fun h =>
    ⟨by rw [← hs0]; exact h 0, by rw [← hs1]; exact h 1, by rw [← hs2]; exact h 2, by rw [← hs3]; exact h 3⟩,
    fun ⟨h0, h1, h2, h3⟩ i => by
      fin_cases i; exacts [by change f4WeylChar (Pi.single (0 : Fin 4) 1) _ = f4WeylChar (Pi.single (0 : Fin 4) 1) _; rwa [hs0],
        by change f4WeylChar (Pi.single (1 : Fin 4) 1) _ = f4WeylChar (Pi.single (1 : Fin 4) 1) _; rwa [hs1],
        by change f4WeylChar (Pi.single (2 : Fin 4) 1) _ = f4WeylChar (Pi.single (2 : Fin 4) 1) _; rwa [hs2],
        by change f4WeylChar (Pi.single (3 : Fin 4) 1) _ = f4WeylChar (Pi.single (3 : Fin 4) 1) _; rwa [hs3]]⟩⟩

/-! ### 5. Master Summary Theorem & Concrete Sanity Checks -/

/-- Concrete sanity checks: regular point with `‖f4WeylDenom‖² > 0`, singular point `0` with
`f4WeylDenom 0 = 0`, non-conjugate torus points separated by `f4GroupChar26`, and two distinct
`SO(8)` angles in the same `W(F₄)`-orbit with matching characters. -/
theorem f4_character_density_sanity :
    (∃ θ : Fin 4 → ℝ, 0 < ‖f4WeylDenom θ‖ ^ 2) ∧ f4WeylDenom 0 = 0 ∧
    (f4GroupChar26 (f4TorusSO8 0) = 26 ∧ f4GroupChar26 (f4TorusSO8 ![2 * Real.pi, 0, 0, 0]) = -6 ∧
      ¬ ∃ w : F4Weyl, f4TorusSO8 ((f4WeylMat w).1 *ᵥ 0) = f4TorusSO8 ![2 * Real.pi, 0, 0, 0]) ∧
    (∃ w : F4Weyl, f4TorusSO8 ((f4WeylMat w).1 *ᵥ ![1, 0, 0, 0]) = f4TorusSO8 ![0, 1, 0, 0] ∧
      ∀ lam : Fin 4 → ℕ, f4WeylChar lam (f4SO8ToTorus ![1, 0, 0, 0]) = f4WeylChar lam (f4SO8ToTorus ![0, 1, 0, 0])) := by
  have hreg : ∃ θ : Fin 4 → ℝ, 0 < ‖f4WeylDenom θ‖ ^ 2 := by
    let θ₀ : Fin 4 → ℝ := (Real.pi / 40) • fun k => ((f4Gram *ᵥ f4Rho) k : ℝ)
    refine ⟨θ₀, f4WeylDenom_norm_sq_pos_of_regular fun α hα => ?_⟩
    have hdotG : ∑ i : Fin 4, (α i : ℝ) * ((f4Gram *ᵥ f4Rho) i : ℝ) = ((f4ToU α ⬝ᵥ f4ToU f4Rho : ℤ) : ℝ) := by
      have hz : α ⬝ᵥ (f4Gram *ᵥ f4Rho) = f4ToU α ⬝ᵥ f4ToU f4Rho := by simp [f4ToU, f4Gram, dotProduct, Matrix.mulVec, Fin.sum_univ_four]; ring
      simpa [dotProduct, Int.cast_sum, Int.cast_mul] using congrArg (Int.cast : ℤ → ℝ) hz
    have hval : (∑ i : Fin 4, (α i : ℝ) * θ₀ i) / 2 = (((f4Height α : ℝ) / 2) * (Real.pi / 40)) := by
      simp_rw [θ₀, Pi.smul_apply, smul_eq_mul, mul_left_comm _ (Real.pi / 40), ← Finset.mul_sum]
      rw [hdotG]; change ((Real.pi / 40) * (f4Height α : ℝ)) / 2 = _; ring
    have hposR : (0 : ℝ) < (f4Height α : ℝ) := by exact_mod_cast f4_posRoots_cards_and_sum.2.2.2.2.2.1 α hα
    have hle : (f4Height α : ℝ) ≤ 32 := by exact_mod_cast (show ∀ β ∈ f4PosRoots, f4Height β ≤ 32 by decide) α hα
    rw [hval]; exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos]))
  have hsing : f4WeylDenom 0 = 0 := by
    rw [f4_weylDenom_eq_trig, Finset.prod_eq_zero (show f4SimpleRoots 0 ∈ f4PosRoots by decide) (by simp)]; simp
  have h26_0 : f4GroupChar26 (f4TorusSO8 0) = 26 := by rw [f4TorusSO8_zero]; exact (f4GroupChars_continuous_and_conj 1).2.2.1
  have h26_sig : f4GroupChar26 (f4TorusSO8 ![2 * Real.pi, 0, 0, 0]) = -6 := by
    rw [show f4GroupChar26 (f4TorusSO8 ![2 * Real.pi, 0, 0, 0]) = (f4ToO26 (f4TorusSO8 ![2 * Real.pi, 0, 0, 0])).1.trace from (f4ToO26_trace _).symm, f4TorusSO8_trace_branching]
    have hcos_sum : ∑ i : Fin 4, Real.cos (![2 * Real.pi, 0, 0, 0] i) = 4 := by simp [Fin.sum_univ_four, Real.cos_two_pi]; norm_num
    have hspin : ∑ ε : Fin 4 → Bool, Real.cos ((∑ i : Fin 4, (if ε i then (1 : ℝ) else -1) * ![2 * Real.pi, 0, 0, 0] i) / 2) = -16 := by
      have hterm (ε : Fin 4 → Bool) : Real.cos ((∑ i : Fin 4, (if ε i then (1 : ℝ) else -1) * ![2 * Real.pi, 0, 0, 0] i) / 2) = -1 := by
        simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, mul_zero, add_zero]
        cases ε 0
        · rw [if_neg (by decide), show (-1 : ℝ) * (2 * Real.pi) / 2 = -Real.pi by ring, Real.cos_neg, Real.cos_pi]
        · rw [if_pos rfl, show (1 : ℝ) * (2 * Real.pi) / 2 = Real.pi by ring, Real.cos_pi]
      simp_rw [hterm]; simp
    rw [hcos_sum, hspin]; norm_num
  have hnot_orb : ¬ ∃ w : F4Weyl, f4TorusSO8 ((f4WeylMat w).1 *ᵥ 0) = f4TorusSO8 ![2 * Real.pi, 0, 0, 0] := by
    rintro ⟨w, hw⟩; rw [Matrix.mulVec_zero] at hw; have h := congrArg f4GroupChar26 hw; rw [h26_0, h26_sig] at h; norm_num at h
  have hsw : (f4WeylMat wSw01).1 *ᵥ ![1, 0, 0, 0] = ![0, 1, 0, 0] := by
    rw [wSw01, f4WeylMat_b4ToF4Weyl]; funext i; fin_cases i <;> simp [Equiv.swap_apply_def]
  exact ⟨hreg, hsing, ⟨h26_0, h26_sig, hnot_orb⟩, wSw01, by rw [hsw], (f4TorusSO8_orbit_iff_chars_eq _ _).2.1.mp ⟨wSw01, by rw [hsw]⟩⟩

/-- **Master Summary: All-Weight `F₄` Weyl Character Ring, Exact 4D Torus Orthonormality,
Fundamental Character Orbit Separation on `T⁴ / W(F₄)`, `F₄ → Spin(9)` Branching, and
Stone–Weierstrass Uniform Density.** -/
theorem compact_f4_character_ring_and_density_master :
    (f4PosRoots.card = 24 ∧ (∀ θ, f4WeylDenom θ = f4WeylDenomProd θ) ∧
      ∀ θ, (∀ α ∈ f4PosRoots, Real.sin ((∑ i : Fin 4, (α i : ℝ) * θ i) / 2) ≠ 0) → 0 < ‖f4WeylDenom θ‖ ^ 2) ∧
    (∀ lam mu : Fin 4 → ℕ,
      (1 / (1152 * (2 * (Real.pi : ℂ)) ^ 4)) * torusIntegral 4 (fun θ => f4WeylChar lam θ * star (f4WeylChar mu θ) * ((‖f4WeylDenom θ‖ ^ 2 : ℝ) : ℂ)) =
        if lam = mu then 1 else 0) ∧
    (∀ θ : Fin 4 → ℝ,
      (f4WeylChar ![0, 0, 0, 0] 0 = 1 ∧ f4WeylChar ![0, 0, 0, 1] 0 = 26 ∧ f4WeylChar ![1, 0, 0, 0] 0 = 52 ∧
        f4WeylChar ![0, 0, 1, 0] 0 = 273 ∧ f4WeylChar ![0, 0, 0, 2] 0 = 324 ∧ f4WeylChar ![0, 1, 0, 0] 0 = 1274) ∧
      f4Char26 θ ^ 2 = 1 + f4Char26 θ + f4Char52 θ + f4WeylChar ![0, 0, 1, 0] θ + f4WeylChar ![0, 0, 0, 2] θ ∧
      (f4Char26 θ ^ 2 - f4Char26 (2 • θ)) / 2 = f4Char52 θ + f4WeylChar ![0, 0, 1, 0] θ ∧
      (f4Char26 θ ^ 2 + f4Char26 (2 • θ)) / 2 = 1 + f4Char26 θ + f4WeylChar ![0, 0, 0, 2] θ) ∧
    (∀ lam mu : Fin 4 → ℕ, (fun θ : Fin 4 → ℝ => f4RealChar lam θ * f4RealChar mu θ) ∈ Submodule.span ℝ (Set.range f4RealChar)) ∧
    (∀ ψ : Fin 4 → ℝ,
      f4WeylChar ![0, 0, 0, 1] (f4SO8ToTorus ψ) =
        ((1 + (j2ToO9 ⟨f4TorusSO8 ψ, f4TorusSO8_mem_stabE0 ψ⟩).1.trace + (spin16ToO16 ⟨f4TorusSO8 ψ, f4TorusSO8_mem_stabE0 ψ⟩).1.trace : ℝ) : ℂ) ∧
      f4WeylChar ![1, 0, 0, 0] (f4SO8ToTorus ψ) =
        ((spin9AdjChar ⟨f4TorusSO8 ψ, f4TorusSO8_mem_stabE0 ψ⟩ + (spin16ToO16 ⟨f4TorusSO8 ψ, f4TorusSO8_mem_stabE0 ψ⟩).1.trace : ℝ) : ℂ)) ∧
    (∀ ψ₁ ψ₂ : Fin 4 → ℝ,
      (∃ w : F4Weyl, f4TorusSO8 ((f4WeylMat w).1 *ᵥ ψ₁) = f4TorusSO8 ψ₂) ↔
      ∀ i : Fin 4, f4WeylChar (Pi.single i 1) (f4SO8ToTorus ψ₁) = f4WeylChar (Pi.single i 1) (f4SO8ToTorus ψ₂)) ∧
    (∀ (f : (Fin 4 → ℝ) → ℝ), Continuous f →
      (∀ θ (k : Fin 4 → ℤ), f (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = f θ) →
      (∀ w θ, f (f4TorusAngleAct w θ) = f θ) → ∀ {ε : ℝ}, 0 < ε →
      ∃ (S : Finset (Fin 4 → ℕ)) (c : (Fin 4 → ℕ) → ℝ), ∀ θ, |f θ - ∑ lam ∈ S, c lam * f4RealChar lam θ| < ε) :=
  ⟨⟨f4_posRoots_cards_and_sum.2.2.1, f4_weylDenom_eq_prod, fun _ h => f4WeylDenom_norm_sq_pos_of_regular h⟩,
   f4_all_dominant_torus_orthogonality,
   fun θ => ⟨(f4_fundamental_chars_and_tensor_ring θ).2.1, (f4_fundamental_chars_and_tensor_ring θ).2.2.1,
     (f4_fundamental_chars_and_tensor_ring θ).2.2.2.1, (f4_fundamental_chars_and_tensor_ring θ).2.2.2.2⟩,
   f4RealChar_mul_mem_span,
   fun ψ => ⟨(f4_to_spin9_char_branching ψ).2.1, (f4_to_spin9_char_branching ψ).2.2⟩,
   fun ψ₁ ψ₂ => (f4TorusSO8_orbit_iff_chars_eq ψ₁ ψ₂).2.2.1,
   fun f hc hp hi _ hε => let ⟨S, c, h, _⟩ := f4_torus_class_function_uniform_approx_by_chars f hc hp hi hε; ⟨S, c, h⟩⟩

end
end EverythingIsALie.CompactLie.F4Chars
