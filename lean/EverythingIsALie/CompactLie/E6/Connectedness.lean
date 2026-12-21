/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E6.ConnectedRefs

/-!
# Connectedness of `CompactE6` via Centralizer Rigidity & Identity-Component Hunt Conjugacy

Builds directly on `CompactE6ConnectedRefs` to prove topological connectedness of `CompactE6`:
1. **Centralizer Rigidity (`compactE6_centralizer_cartan_eq_torus`):** every `h : CompactE6`
   fixing `e6OfCartan` pointwise commutes with a regular Cartan vector having `27` pairwise
   distinct `TriC` weights, hence acts diagonally on `TriC`; preserving `triCubic` forces
   `h ∈ Set.range e6TorusAngle`.
2. **Connectedness (`compactE6_mem_e6IdComp`, `compactE6_connectedComponent_eq_top`,
   `compactE6_preconnectedSpace`, `compactE6_isConnected`):** Hunt variational conjugacy inside
   the compact connected subgroup `e6IdComp`, combined with `exists_e6IdComp_realizes_simpleRefl`,
   `e6_dominant_cartan_unique_of_conj`, `e6_normalizer_induces_weyl`, and `e6_real_chamber_disjoint`,
   forces every `g : CompactE6` into `e6IdComp`.
-/

namespace EverythingIsALie.CompactLie.E6TorusConj
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group
open EverythingIsALie.CompactLie.F4Group EverythingIsALie.CompactLie.F4Weyl
open EverythingIsALie.CompactLie.E6 EverythingIsALie.CompactLie.E6Group EverythingIsALie.CompactLie.E6GUT
noncomputable section

/-! ### 1. Centralizer Rigidity: `Z_{CompactE6}(t₆) = T⁶` -/

/-- Inverse of `(e6TriA, e6TriB, e6TriC)` recovering `v : Fin 6 → ℝ` from three zero-sum triples. -/
def e6TriToV (a b c : Fin 3 → ℝ) : Fin 6 → ℝ :=
  ![((a 2 - a 1) + (b 2 - b 1)) / 2,
    b 0 + (a 0 - b 0) / 2 - c 0,
    b 0 + (a 0 - b 0) / 2 - c 1,
    b 0 + (a 0 - b 0) / 2 - c 2,
    ((a 2 - a 1) - (b 2 - b 1)) / 2,
    (a 0 - b 0) / 2]

lemma e6Tri_e6TriToV {a b c : Fin 3 → ℝ} (ha : a 0 + a 1 + a 2 = 0)
    (hb : b 0 + b 1 + b 2 = 0) (hc : c 0 + c 1 + c 2 = 0) :
    e6TriA (e6TriToV a b c) = a ∧ e6TriB (e6TriToV a b c) = b ∧ e6TriC (e6TriToV a b c) = c := by
  refine ⟨funext fun i => ?_, funext fun i => ?_, funext fun i => ?_⟩
  · fin_cases i
    · simp only [Fin.zero_eta, e6TriA, e6TriToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination -(1 / 3 : ℝ) * hc
    · simp only [Fin.mk_one, e6TriA, e6TriToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (1 / 6 : ℝ) * hc - (1 / 2 : ℝ) * ha
    · simp only [Fin.reduceFinMk, e6TriA, e6TriToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination (1 / 6 : ℝ) * hc - (1 / 2 : ℝ) * ha
  · fin_cases i
    · simp only [Fin.zero_eta, e6TriB, e6TriA, e6TriToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination -(1 / 3 : ℝ) * hc
    · simp only [Fin.mk_one, e6TriB, e6TriA, e6TriToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination -(1 / 2 : ℝ) * hb + (1 / 6 : ℝ) * hc
    · simp only [Fin.reduceFinMk, e6TriB, e6TriA, e6TriToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      linear_combination -(1 / 2 : ℝ) * hb + (1 / 6 : ℝ) * hc
  · fin_cases i <;>
      (simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, e6TriC, e6TriB, e6TriA, e6TriToV,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; linear_combination -(1 / 3 : ℝ) * hc)

private lemma unit_complex_eq_phaseC {z : ℂ} (hz : star z * z = 1) : ∃ θ : ℝ, phaseC θ = z := by
  have hnorm : ‖z‖ = 1 := by
    have hsq : ‖z‖ ^ 2 = 1 := by
      have h1 := congrArg Complex.re hz
      rw [Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.one_re] at h1
      rw [Complex.sq_norm, Complex.normSq_apply]; linarith
    nlinarith [norm_nonneg z]
  refine ⟨z.arg, ?_⟩
  have h := Complex.norm_mul_exp_arg_mul_I z
  rw [hnorm, Complex.ofReal_one, one_mul] at h; exact h

/-- Abstract phase solver: unitary diagonal multipliers `(lamA, lamB, lamC)` satisfying
`lamA i j * lamB j k * lamC k i = 1` and `∏ lamA i i = ∏ lamB i i = 1` come from three zero-sum angle triples. -/
private lemma triDiag_solve_phases (lamA lamB lamC : Fin 3 → Fin 3 → ℂ)
    (hunitB : ∀ i j, star (lamB i j) * lamB i j = 1)
    (hunitC : ∀ i j, star (lamC i j) * lamC i j = 1)
    (hprod : ∀ i j k, lamA i j * lamB j k * lamC k i = 1)
    (hdetA : lamA 0 0 * lamA 1 1 * lamA 2 2 = 1)
    (hdetB : lamB 0 0 * lamB 1 1 * lamB 2 2 = 1) :
    ∃ (a b c : Fin 3 → ℝ), (a 0 + a 1 + a 2 = 0) ∧ (b 0 + b 1 + b 2 = 0) ∧ (c 0 + c 1 + c 2 = 0) ∧
      (∀ i j, lamA i j = phaseC (a i) * star (phaseC (b j))) ∧
      (∀ i j, lamB i j = phaseC (b i) * star (phaseC (c j))) ∧
      (∀ i j, lamC i j = phaseC (c i) * star (phaseC (a j))) := by
  let d₁ : Fin 3 → ℂ := fun i => star (lamC 0 i)
  let d₂ : Fin 3 → ℂ := fun j => lamB j 0
  let d₃ : Fin 3 → ℂ := fun k => lamB 0 0 * star (lamB 0 k)
  have hd₁u (i : Fin 3) : star (d₁ i) * d₁ i = 1 := by simpa [d₁, mul_comm] using hunitC 0 i
  have hd₂u (j : Fin 3) : star (d₂ j) * d₂ j = 1 := hunitB j 0
  have hd₃u (k : Fin 3) : star (d₃ k) * d₃ k = 1 := by
    simp only [d₃, star_mul, star_star]
    linear_combination (star (lamB 0 k) * lamB 0 k) * hunitB 0 0 + hunitB 0 k
  have hlamA (i j : Fin 3) : lamA i j = d₁ i * star (d₂ j) := by
    have hp := hprod i j 0
    have h1 := hunitB j 0; have h2 := hunitC 0 i
    dsimp only [d₁, d₂]
    linear_combination star (lamC 0 i) * star (lamB j 0) * hp - lamA i j * lamB j 0 * star (lamB j 0) * h2 - lamA i j * h1
  have hlamC (k i : Fin 3) : lamC k i = d₃ k * star (d₁ i) := by
    have hp := hprod i 0 k; rw [hlamA] at hp
    have h1 := hd₁u i; have h2 := hd₂u 0; have h3 := hunitB 0 k
    dsimp only [d₃]
    linear_combination (d₂ 0 * star (lamB 0 k) * star (d₁ i)) * hp
      - lamC k i * (d₁ i * star (d₁ i)) * (star (d₂ 0) * d₂ 0) * h3
      - lamC k i * (d₁ i * star (d₁ i)) * h2 - lamC k i * h1
  have hlamB (j k : Fin 3) : lamB j k = d₂ j * star (d₃ k) := by
    have hp := hprod 0 j k; rw [hlamA, hlamC] at hp
    have h1 := hd₁u 0; have h2 := hd₂u j; have h3 := hd₃u k
    linear_combination (d₂ j * star (d₃ k)) * hp
      - lamB j k * (star (d₂ j) * d₂ j) * (d₃ k * star (d₃ k)) * h1
      - lamB j k * (star (d₂ j) * d₂ j) * h3 - lamB j k * h2
  set D₁ : ℂ := d₁ 0 * d₁ 1 * d₁ 2
  set D₂ : ℂ := d₂ 0 * d₂ 1 * d₂ 2
  set D₃ : ℂ := d₃ 0 * d₃ 1 * d₃ 2
  have hD₁u : star D₁ * D₁ = 1 := by
    simp only [D₁, star_mul]
    linear_combination (star (d₁ 1) * d₁ 1) * (star (d₁ 2) * d₁ 2) * hd₁u 0 + (star (d₁ 2) * d₁ 2) * hd₁u 1 + hd₁u 2
  have hD₂u : star D₂ * D₂ = 1 := by
    simp only [D₂, star_mul]
    linear_combination (star (d₂ 1) * d₂ 1) * (star (d₂ 2) * d₂ 2) * hd₂u 0 + (star (d₂ 2) * d₂ 2) * hd₂u 1 + hd₂u 2
  have hD₃u : star D₃ * D₃ = 1 := by
    simp only [D₃, star_mul]
    linear_combination (star (d₃ 1) * d₃ 1) * (star (d₃ 2) * d₃ 2) * hd₃u 0 + (star (d₃ 2) * d₃ 2) * hd₃u 1 + hd₃u 2
  have hD12 : D₁ = D₂ := by
    have hc' : D₁ * star D₂ = 1 := by
      simp only [hlamA] at hdetA; simp only [D₁, D₂, star_mul']; linear_combination hdetA
    linear_combination D₂ * hc' - D₁ * hD₂u
  have hD23 : D₂ = D₃ := by
    have hc' : D₂ * star D₃ = 1 := by
      simp only [hlamB] at hdetB; simp only [D₂, D₃, star_mul']; linear_combination hdetB
    linear_combination D₃ * hc' - D₂ * hD₃u
  obtain ⟨α, hα⟩ := unit_complex_eq_phaseC hD₁u
  let s : ℂ := phaseC (-(α / 3))
  have hs3 : s ^ 3 * D₁ = 1 := by
    rw [← hα]; change phaseC (-(α / 3)) ^ 3 * phaseC α = 1
    rw [pow_three, ← phaseC_add, ← phaseC_add, ← phaseC_add,
      show -(α / 3) + (-(α / 3) + -(α / 3)) + α = 0 by ring, phaseC_zero]
  have hsu : star s * s = 1 := by simpa [s, mul_comm] using phaseC_mul_star (-(α / 3))
  have hlift (d : Fin 3 → ℂ) (hdu : ∀ i, star (d i) * d i = 1) (hD : d 0 * d 1 * d 2 = D₁) :
      ∃ a : Fin 3 → ℝ, a 0 + a 1 + a 2 = 0 ∧ ∀ i : Fin 3, phaseC (a i) = s * d i := by
    have hsu' (i : Fin 3) : star (s * d i) * (s * d i) = 1 := by
      rw [star_mul']; linear_combination (star (d i) * d i) * hsu + hdu i
    obtain ⟨t0, ht0⟩ := unit_complex_eq_phaseC (hsu' 0)
    obtain ⟨t1, ht1⟩ := unit_complex_eq_phaseC (hsu' 1)
    refine ⟨![t0, t1, -(t0 + t1)], by simp, fun i => ?_⟩
    fin_cases i
    · exact ht0
    · exact ht1
    · change phaseC (-(t0 + t1)) = s * d 2
      have hprod1 : (s * d 0) * (s * d 1) * (s * d 2) = 1 := by
        calc (s * d 0) * (s * d 1) * (s * d 2) = s ^ 3 * (d 0 * d 1 * d 2) := by ring
          _ = 1 := by rw [hD, hs3]
      rw [← ht0, ← ht1] at hprod1
      calc phaseC (-(t0 + t1)) = phaseC (-(t0 + t1)) * (phaseC t0 * phaseC t1 * (s * d 2)) := by rw [hprod1, mul_one]
        _ = (phaseC (-(t0 + t1)) * phaseC (t0 + t1)) * (s * d 2) := by rw [phaseC_add]; ring
        _ = s * d 2 := by rw [← phaseC_add, neg_add_cancel, phaseC_zero, one_mul]
  obtain ⟨a, ha, ha_eq⟩ := hlift d₁ hd₁u rfl
  obtain ⟨b, hb, hb_eq⟩ := hlift d₂ hd₂u hD12.symm
  obtain ⟨c, hc, hc_eq⟩ := hlift d₃ hd₃u (hD12.trans hD23).symm
  have hmul (x y : ℂ) : (s * x) * star (s * y) = x * star y := by
    rw [star_mul']; linear_combination x * star y * hsu
  exact ⟨a, b, c, ha, hb, hc,
    fun i j => by rw [ha_eq, hb_eq, hmul, hlamA],
    fun i j => by rw [hb_eq, hc_eq, hmul, hlamB],
    fun i j => by rw [hc_eq, ha_eq, hmul, hlamC]⟩

/-- **Centralizer of `e6OfCartan` equals `T⁶`:** every `h : CompactE6` acting trivially on the
Cartan subalgebra `e6OfCartan` lies in `Set.range e6TorusAngle`. -/
theorem compactE6_centralizer_cartan_eq_torus (h : CompactE6)
    (hfix : ∀ φ : Fin 6 → ℝ, e6Ad h (e6OfCartan φ) = e6OfCartan φ) :
    ∃ θ : Fin 6 → ℝ, h = e6TorusAngle θ := by
  let aZ : Fin 3 → ℤ := ![1000, 100, -1100]
  let bZ : Fin 3 → ℤ := ![30, 10, -40]
  let cZ : Fin 3 → ℤ := ![3, 1, -4]
  let a₀ : Fin 3 → ℝ := fun k => (aZ k : ℝ)
  let b₀ : Fin 3 → ℝ := fun k => (bZ k : ℝ)
  let c₀ : Fin 3 → ℝ := fun k => (cZ k : ℝ)
  have ha₀ : a₀ 0 + a₀ 1 + a₀ 2 = 0 := by simp [a₀, aZ]; norm_num
  have hb₀ : b₀ 0 + b₀ 1 + b₀ 2 = 0 := by simp [b₀, bZ]; norm_num
  have hc₀ : c₀ 0 + c₀ 1 + c₀ 2 = 0 := by simp [c₀, cZ]; norm_num
  let φ₀ : Fin 6 → ℝ := e6VToCartan (e6TriToV a₀ b₀ c₀)
  have htri₀ := e6Tri_e6TriToV ha₀ hb₀ hc₀
  have hcomm : h.1.1 * (e6OfCartan φ₀).1 = (e6OfCartan φ₀).1 * h.1.1 := by
    have h1 := congrArg Subtype.val (hfix φ₀)
    change h.1.1 * (e6OfCartan φ₀).1 * h.1.1ᴴ = (e6OfCartan φ₀).1 at h1
    calc h.1.1 * (e6OfCartan φ₀).1 = (h.1.1 * (e6OfCartan φ₀).1 * h.1.1ᴴ) * h.1.1 := by
          simp only [Matrix.mul_assoc, unit_h_mul h.1, Matrix.mul_one]
      _ = (e6OfCartan φ₀).1 * h.1.1 := by rw [h1]
  have hdiag_act (M : TriC) : matToTriOp (e6OfCartan φ₀).1 M =
      (Matrix.of fun i j => Complex.I * ((a₀ i - b₀ j : ℝ) : ℂ) * M.1 i j,
       Matrix.of fun i j => Complex.I * ((b₀ i - c₀ j : ℝ) : ℂ) * M.2.1 i j,
       Matrix.of fun i j => Complex.I * ((c₀ i - a₀ j : ℝ) : ℂ) * M.2.2 i j) := by
    simp only [matToTriOp, e6OfCartan, e6ParamMat, triEndMat_mulVec _ (e6ParamTri_add _ _ _ _) (e6ParamTri_smul _ _ _ _),
      albertToTri_triToAlbert, e6ParamTri, su3TriMap, triTensorMap, triTensorL, triTensorH, Pi.zero_apply,
      star_zero, mul_zero, zero_mul, Finset.sum_const_zero, su3DiagLie, φ₀, e6CartanToV_e6VToCartan,
      htri₀.1, htri₀.2.1, htri₀.2.2]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> (ext i j; simp [Matrix.diagonal_mul, Matrix.mul_diagonal]; ring)
  have htri_comm (M : TriC) :
      matToTriOp h.1.1 (matToTriOp (e6OfCartan φ₀).1 M) = matToTriOp (e6OfCartan φ₀).1 (matToTriOp h.1.1 M) := by
    rw [← matToTriOp_mul, hcomm, matToTriOp_mul]
  have hkill {u v : ℝ} {z : ℂ} (hne : u ≠ v) (heq : Complex.I * (u : ℂ) * z = Complex.I * (v : ℂ) * z) : z = 0 := by
    have hneC : Complex.I * ((u - v : ℝ) : ℂ) ≠ 0 :=
      mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne))
    exact (mul_eq_zero.mp (by push_cast; linear_combination heq : Complex.I * ((u - v : ℝ) : ℂ) * z = 0)).resolve_left hneC
  have hsepZ :
      (∀ i j r s : Fin 3, (i ≠ r ∨ j ≠ s) → aZ i - bZ j ≠ aZ r - bZ s) ∧
      (∀ i j r s : Fin 3, (i ≠ r ∨ j ≠ s) → bZ i - cZ j ≠ bZ r - cZ s) ∧
      (∀ i j r s : Fin 3, (i ≠ r ∨ j ≠ s) → cZ i - aZ j ≠ cZ r - aZ s) ∧
      (∀ i j r s : Fin 3, aZ i - bZ j ≠ bZ r - cZ s) ∧
      (∀ i j r s : Fin 3, aZ i - bZ j ≠ cZ r - aZ s) ∧
      (∀ i j r s : Fin 3, bZ i - cZ j ≠ cZ r - aZ s) := by decide
  have hsep :
      (∀ i j r s : Fin 3, (i ≠ r ∨ j ≠ s) → a₀ i - b₀ j ≠ a₀ r - b₀ s) ∧
      (∀ i j r s : Fin 3, (i ≠ r ∨ j ≠ s) → b₀ i - c₀ j ≠ b₀ r - c₀ s) ∧
      (∀ i j r s : Fin 3, (i ≠ r ∨ j ≠ s) → c₀ i - a₀ j ≠ c₀ r - a₀ s) ∧
      (∀ i j r s : Fin 3, a₀ i - b₀ j ≠ b₀ r - c₀ s) ∧
      (∀ i j r s : Fin 3, a₀ i - b₀ j ≠ c₀ r - a₀ s) ∧
      (∀ i j r s : Fin 3, b₀ i - c₀ j ≠ c₀ r - a₀ s) :=
    ⟨fun i j r s h e => hsepZ.1 i j r s h (Int.cast_injective (α := ℝ) (by simpa [a₀, b₀] using e)),
     fun i j r s h e => hsepZ.2.1 i j r s h (Int.cast_injective (α := ℝ) (by simpa [b₀, c₀] using e)),
     fun i j r s h e => hsepZ.2.2.1 i j r s h (Int.cast_injective (α := ℝ) (by simpa [c₀, a₀] using e)),
     fun i j r s e => hsepZ.2.2.2.1 i j r s (Int.cast_injective (α := ℝ) (by simpa [a₀, b₀, c₀] using e)),
     fun i j r s e => hsepZ.2.2.2.2.1 i j r s (Int.cast_injective (α := ℝ) (by simpa [a₀, b₀, c₀] using e)),
     fun i j r s e => hsepZ.2.2.2.2.2 i j r s (Int.cast_injective (α := ℝ) (by simpa [b₀, c₀, a₀] using e))⟩
  let lamA : Fin 3 → Fin 3 → ℂ := fun i j => (matToTriOp h.1.1 (Matrix.single i j 1, 0, 0)).1 i j
  let lamB : Fin 3 → Fin 3 → ℂ := fun i j => (matToTriOp h.1.1 (0, Matrix.single i j 1, 0)).2.1 i j
  let lamC : Fin 3 → Fin 3 → ℂ := fun i j => (matToTriOp h.1.1 (0, 0, Matrix.single i j 1)).2.2 i j
  have hEA (i j : Fin 3) : matToTriOp h.1.1 (Matrix.single i j 1, 0, 0) = (Matrix.single i j (lamA i j), 0, 0) := by
    have h1 := htri_comm (Matrix.single i j 1, 0, 0)
    have hL : matToTriOp (e6OfCartan φ₀).1 (Matrix.single i j 1, 0, 0) =
        (Complex.I * ((a₀ i - b₀ j : ℝ) : ℂ)) • (Matrix.single i j 1, (0 : Mat3C), (0 : Mat3C)) := by
      rw [hdiag_act]; refine Prod.ext ?_ (Prod.ext (by ext r s; simp) (by ext r s; simp))
      ext r s; by_cases h' : i = r ∧ j = s
      · rcases h' with ⟨rfl, rfl⟩; simp [Matrix.single]
      · simp [Matrix.single, h']
    rw [hL, matToTriOp_smul, hdiag_act] at h1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext r s; by_cases h' : i = r ∧ j = s
      · rcases h' with ⟨rfl, rfl⟩; simp [Matrix.single, lamA]
      · simp only [Matrix.single, Matrix.of_apply, h', ↓reduceIte]
        have hr := congrFun (congrFun (congrArg Prod.fst h1) r) s
        simp only [Prod.smul_fst, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at hr
        exact hkill (hsep.1 i j r s (by tauto)) hr
    · ext r s; have hr := congrFun (congrFun (congrArg (fun p : TriC => p.2.1) h1) r) s
      simp only [Prod.smul_snd, Prod.smul_fst, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at hr
      exact hkill (hsep.2.2.2.1 i j r s) hr
    · ext r s; have hr := congrFun (congrFun (congrArg (fun p : TriC => p.2.2) h1) r) s
      simp only [Prod.smul_snd, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at hr
      exact hkill (hsep.2.2.2.2.1 i j r s) hr
  have hEB (i j : Fin 3) : matToTriOp h.1.1 (0, Matrix.single i j 1, 0) = (0, Matrix.single i j (lamB i j), 0) := by
    have h1 := htri_comm (0, Matrix.single i j 1, 0)
    have hL : matToTriOp (e6OfCartan φ₀).1 (0, Matrix.single i j 1, 0) =
        (Complex.I * ((b₀ i - c₀ j : ℝ) : ℂ)) • ((0 : Mat3C), Matrix.single i j 1, (0 : Mat3C)) := by
      rw [hdiag_act]; refine Prod.ext (by ext r s; simp) (Prod.ext ?_ (by ext r s; simp))
      ext r s; by_cases h' : i = r ∧ j = s
      · rcases h' with ⟨rfl, rfl⟩; simp [Matrix.single]
      · simp [Matrix.single, h']
    rw [hL, matToTriOp_smul, hdiag_act] at h1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext r s; have hr := congrFun (congrFun (congrArg Prod.fst h1) r) s
      simp only [Prod.smul_fst, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at hr
      exact hkill (hsep.2.2.2.1 r s i j).symm hr
    · ext r s; by_cases h' : i = r ∧ j = s
      · rcases h' with ⟨rfl, rfl⟩; simp [Matrix.single, lamB]
      · simp only [Matrix.single, Matrix.of_apply, h', ↓reduceIte]
        have hr := congrFun (congrFun (congrArg (fun p : TriC => p.2.1) h1) r) s
        simp only [Prod.smul_snd, Prod.smul_fst, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at hr
        exact hkill (hsep.2.1 i j r s (by tauto)) hr
    · ext r s; have hr := congrFun (congrFun (congrArg (fun p : TriC => p.2.2) h1) r) s
      simp only [Prod.smul_snd, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at hr
      exact hkill (hsep.2.2.2.2.2 i j r s) hr
  have hEC (i j : Fin 3) : matToTriOp h.1.1 (0, 0, Matrix.single i j 1) = (0, 0, Matrix.single i j (lamC i j)) := by
    have h1 := htri_comm (0, 0, Matrix.single i j 1)
    have hL : matToTriOp (e6OfCartan φ₀).1 (0, 0, Matrix.single i j 1) =
        (Complex.I * ((c₀ i - a₀ j : ℝ) : ℂ)) • ((0 : Mat3C), (0 : Mat3C), Matrix.single i j 1) := by
      rw [hdiag_act]; refine Prod.ext (by ext r s; simp) (Prod.ext (by ext r s; simp) ?_)
      ext r s; by_cases h' : i = r ∧ j = s
      · rcases h' with ⟨rfl, rfl⟩; simp [Matrix.single]
      · simp [Matrix.single, h']
    rw [hL, matToTriOp_smul, hdiag_act] at h1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext r s; have hr := congrFun (congrFun (congrArg Prod.fst h1) r) s
      simp only [Prod.smul_fst, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at hr
      exact hkill (hsep.2.2.2.2.1 r s i j).symm hr
    · ext r s; have hr := congrFun (congrFun (congrArg (fun p : TriC => p.2.1) h1) r) s
      simp only [Prod.smul_snd, Prod.smul_fst, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at hr
      exact hkill (hsep.2.2.2.2.2 r s i j).symm hr
    · ext r s; by_cases h' : i = r ∧ j = s
      · rcases h' with ⟨rfl, rfl⟩; simp [Matrix.single, lamC]
      · simp only [Matrix.single, Matrix.of_apply, h', ↓reduceIte]
        have hr := congrFun (congrFun (congrArg (fun p : TriC => p.2.2) h1) r) s
        simp only [Prod.smul_snd, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply] at hr
        exact hkill (hsep.2.2.1 i j r s (by tauto)) hr
  have hactM (M : TriC) : matToTriOp h.1.1 M =
      (Matrix.of fun i j => lamA i j * M.1 i j, Matrix.of fun i j => lamB i j * M.2.1 i j, Matrix.of fun i j => lamC i j * M.2.2 i j) := by
    have hM : M = (∑ a : Fin 3, ∑ b : Fin 3, M.1 a b • (Matrix.single a b (1 : ℂ), (0 : Mat3C), (0 : Mat3C))) +
        (∑ a : Fin 3, ∑ b : Fin 3, M.2.1 a b • ((0 : Mat3C), Matrix.single a b (1 : ℂ), (0 : Mat3C))) +
        (∑ a : Fin 3, ∑ b : Fin 3, M.2.2 a b • ((0 : Mat3C), (0 : Mat3C), Matrix.single a b (1 : ℂ))) :=
      Prod.ext (by ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.single, Fin.sum_univ_three])
        (Prod.ext (by ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.single, Fin.sum_univ_three])
          (by ext a b; fin_cases a <;> fin_cases b <;> simp [Matrix.single, Fin.sum_univ_three]))
    have hts : ∀ (s : Finset (Fin 3)) (g : Fin 3 → TriC), matToTriOp h.1.1 (∑ k ∈ s, g k) = ∑ k ∈ s, matToTriOp h.1.1 (g k) :=
      fun s => Finset.induction_on s (fun _ => by simpa using matToTriOp_smul h.1.1 0 0) fun a t ha ih g => by
        rw [Finset.sum_insert ha, matToTriOp_add, ih, Finset.sum_insert ha]
    have hsumS (f : Fin 3 → Fin 3 → ℂ) (r s : Fin 3) :
        (∑ a : Fin 3, ∑ b : Fin 3, (Matrix.single a b (f a b) : Mat3C)) r s = f r s := by
      simp only [Matrix.sum_apply, Matrix.single, Matrix.of_apply]
      rw [Finset.sum_eq_single r (fun a _ ha => Finset.sum_eq_zero fun _ _ => by simp [ha]) (fun hx => (hx (Finset.mem_univ _)).elim),
        Finset.sum_eq_single s (fun b _ hb => by simp [hb]) (fun hx => (hx (Finset.mem_univ _)).elim)]
      simp
    conv_lhs => rw [hM, matToTriOp_add, matToTriOp_add]
    simp_rw [hts, matToTriOp_smul, hEA, hEB, hEC]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext r s; simp [Prod.fst_sum, hsumS, mul_comm]
    · ext r s; simp [Prod.snd_sum, Prod.fst_sum, hsumS, mul_comm]
    · ext r s; simp [Prod.snd_sum, hsumS, mul_comm]
  have hunit (M : TriC) : triHerm (matToTriOp h.1.1 M) (matToTriOp h.1.1 M) = triHerm M M := by
    have hnorm : dotProduct (vecConj (h.1.1 *ᵥ triToAlbert M)) (h.1.1 *ᵥ triToAlbert M) =
        dotProduct (vecConj (triToAlbert M)) (triToAlbert M) := by
      have hm (u v : Vec27C) : dotProduct (vecConj (h.1.1 *ᵥ u)) v = dotProduct (vecConj u) (h.1.1ᴴ *ᵥ v) := by
        simp only [dotProduct, vecConj, Matrix.mulVec, Matrix.conjTranspose_apply, star_sum, star_mul',
          Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
      rw [hm, Matrix.mulVec_mulVec, unit_h_mul h.1, Matrix.one_mulVec]
    rw [dot_vecConj_eq_triHerm, dot_vecConj_eq_triHerm, albertToTri_triToAlbert] at hnorm
    exact hnorm
  have hunitB (i j : Fin 3) : star (lamB i j) * lamB i j = 1 := by
    have hu := hunit (0, Matrix.single i j 1, 0); rw [hEB] at hu
    have htr (c : ℂ) : ((Matrix.single i j c : Mat3C)ᴴ * Matrix.single i j c).trace = star c * c := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single, Matrix.of_apply]
      rw [Finset.sum_eq_single j (fun r _ hr => Finset.sum_eq_zero fun _ _ => by simp [hr.symm]) (fun hx => (hx (Finset.mem_univ _)).elim),
        Finset.sum_eq_single i (fun k _ hk => by simp [hk.symm]) (fun hx => (hx (Finset.mem_univ _)).elim)]
      simp
    simpa [triHerm, htr] using hu
  have hunitC (i j : Fin 3) : star (lamC i j) * lamC i j = 1 := by
    have hu := hunit (0, 0, Matrix.single i j 1); rw [hEC] at hu
    have htr (c : ℂ) : ((Matrix.single i j c : Mat3C)ᴴ * Matrix.single i j c).trace = star c * c := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single, Matrix.of_apply]
      rw [Finset.sum_eq_single j (fun r _ hr => Finset.sum_eq_zero fun _ _ => by simp [hr.symm]) (fun hx => (hx (Finset.mem_univ _)).elim),
        Finset.sum_eq_single i (fun k _ hk => by simp [hk.symm]) (fun hx => (hx (Finset.mem_univ _)).elim)]
      simp
    simpa [triHerm, htr] using hu
  have hcub (M : TriC) : triCubic (matToTriOp h.1.1 M) = triCubic M := by
    rw [matToTriOp, triCubic_albertToTri, h.2, ← triCubic_albertToTri, albertToTri_triToAlbert]
  have hprod (i j k : Fin 3) : lamA i j * lamB j k * lamC k i = 1 := by
    have hc := hcub (Matrix.single i j 1, Matrix.single j k 1, Matrix.single k i 1)
    rw [hactM] at hc
    have hdetS (p q : Fin 3) (z : ℂ) : (Matrix.single p q z : Mat3C).det = 0 := by
      fin_cases p <;> fin_cases q <;> simp [Matrix.det_fin_three, Matrix.single]
    have hmulS (a b c d : Fin 3) (x y : ℂ) :
        (Matrix.single a b x : Mat3C) * Matrix.single c d y = if b = c then Matrix.single a d (x * y) else 0 := by
      ext r s; simp only [Matrix.mul_apply, Matrix.single, Matrix.of_apply]
      rw [Finset.sum_eq_single b (fun t _ ht => by simp [ht.symm]) (fun hx => (hx (Finset.mem_univ _)).elim)]
      by_cases hbc : b = c
      · subst hbc; by_cases har : a = r <;> by_cases hds : d = s <;> simp [har, hds]
      · simp [hbc, Ne.symm hbc]
    have htrS (x y z : ℂ) : (Matrix.single i j x * Matrix.single j k y * Matrix.single k i z).trace = x * y * z := by
      rw [hmulS, if_pos rfl, hmulS, if_pos rfl]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.single, Matrix.of_apply]
      rw [Finset.sum_eq_single i (fun r _ hr => by simp [hr.symm]) (fun hx => (hx (Finset.mem_univ _)).elim)]; simp
    have hmEq (p q : Fin 3) (f : Fin 3 → Fin 3 → ℂ) :
        (Matrix.of fun r s : Fin 3 => f r s * (Matrix.single p q (1 : ℂ) : Mat3C) r s) = Matrix.single p q (f p q) := by
      ext r s; by_cases h' : p = r ∧ q = s
      · rcases h' with ⟨rfl, rfl⟩; simp [Matrix.single]
      · simp [Matrix.single, h']
    simp only [triCubic, hmEq, hdetS, htrS] at hc; linear_combination -hc
  have h0m : (Matrix.of fun _ _ : Fin 3 => (0 : ℂ)) = 0 := by ext; rfl
  have hdetA : lamA 0 0 * lamA 1 1 * lamA 2 2 = 1 := by
    have hc := hcub (1, 0, 0); rw [hactM] at hc
    simpa [triCubic, Matrix.det_fin_three, h0m] using hc
  have hdetB : lamB 0 0 * lamB 1 1 * lamB 2 2 = 1 := by
    have hc := hcub (0, 1, 0); rw [hactM] at hc
    simpa [triCubic, Matrix.det_fin_three, h0m] using hc
  obtain ⟨a, b, c, ha, hb, hc, hlamA, hlamB, hlamC⟩ :=
    triDiag_solve_phases lamA lamB lamC hunitB hunitC hprod hdetA hdetB
  let v : Fin 6 → ℝ := e6TriToV a b c
  have htri := e6Tri_e6TriToV ha hb hc
  refine ⟨e6VToAngle v, ?_⟩
  rw [e6TorusAngle_eq_e6TorusV, e6AngleToV_e6VToAngle, e6TorusV_eq_su3Cubed]
  refine Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun idx => ?_
  have hEq : albertToTri (h.1.1 *ᵥ Pi.single idx 1) =
      albertToTri ((su3CubedToE6 (su3Diag (e6TriA v) (e6TriA_sum v), su3Diag (e6TriB v) (e6TriB_sum v),
        su3Diag (e6TriC v) (e6TriC_sum v))).1.1 *ᵥ Pi.single idx 1) := by
    have hL : albertToTri (h.1.1 *ᵥ Pi.single idx 1) = matToTriOp h.1.1 (albertToTri (Pi.single idx 1)) := by
      simp [matToTriOp, triToAlbert_albertToTri]
    rw [hL, hactM]
    change _ = albertToTri (triEndMat (su3CubedTri _ _ _) *ᵥ Pi.single idx 1)
    rw [triEndMat_mulVec _ (su3CubedTri_add _ _ _) (su3CubedTri_smul _ _ _), albertToTri_triToAlbert]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext i j
      simp only [su3CubedTri, su3Diag, Matrix.of_apply, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.star_apply, v, htri.1, htri.2.1, hlamA]; ring
    · ext i j
      simp only [su3CubedTri, su3Diag, Matrix.of_apply, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.star_apply, v, htri.2.1, htri.2.2, hlamB]; ring
    · ext i j
      simp only [su3CubedTri, su3Diag, Matrix.of_apply, Matrix.diagonal_conjTranspose,
        Matrix.diagonal_mul, Matrix.mul_diagonal, Pi.star_apply, v, htri.2.2, htri.1, hlamC]; ring
  rw [← triToAlbert_albertToTri (h.1.1 *ᵥ _), hEq, triToAlbert_albertToTri]

/-! ### 2. Connectedness of `CompactE6` (`e6IdComp = ⊤`, `PreconnectedSpace`, `ConnectedSpace`) -/

/-- Every element of `CompactE6` lies in the identity component `e6IdComp`. -/
theorem compactE6_mem_e6IdComp (g : CompactE6) : g ∈ e6IdComp := by
  let Kad : Subgroup (Matrix.orthogonalGroup (Fin 78) ℝ) := e6IdComp.map e6AdO78
  have hKad_compact : IsCompact (Kad : Set (Matrix.orthogonalGroup (Fin 78) ℝ)) := by
    have himg : (Kad : Set (Matrix.orthogonalGroup (Fin 78) ℝ)) = e6AdO78 '' (e6IdComp : Set CompactE6) := by
      ext x; simp [Kad]
    rw [himg]; exact isCompact_e6IdComp.image continuous_e6AdO78
  obtain ⟨hk, hkKad, hmax, hcomm⟩ := hunt_variational_commuting
    e6Bracket78 e6Bracket78_add_right e6Bracket78_smul_right e6Bracket78_skew e6Bracket78_ad_skew
    Kad hKad_compact
    (fun z t => ⟨e6AdO78 (e6Exp (e6CoordEquiv.symm z) t),
      Subgroup.mem_map_of_mem _ (e6Exp_mem_e6IdComp _ t),
      fun v => by simpa [e6CoordEquiv.apply_symm_apply] using e6AdO78_e6Exp_eq_exp_ad (e6CoordEquiv.symm z) t v⟩)
    (e6CoordEquiv (e6Ad g e6RegCartan)) (e6CoordEquiv e6RegCartan)
  obtain ⟨k, hk_mem, rfl⟩ := hkKad
  have hact : (e6AdO78 k).1 *ᵥ e6CoordEquiv (e6Ad g e6RegCartan) = e6CoordEquiv (e6Ad (k * g) e6RegCartan) := by
    change e6AdMat78 k *ᵥ _ = _; rw [e6AdMat78_mulVec, e6CoordEquiv.symm_apply_apply, e6Ad_mul]
  rw [hact] at hcomm
  have hbr : e6Bracket (e6Ad (k * g) e6RegCartan) e6RegCartan = 0 := e6CoordEquiv.injective <| by
    rw [map_zero]; simpa [e6Bracket78, e6CoordEquiv.symm_apply_apply] using hcomm
  obtain ⟨φ, hφ⟩ := (e6_bracket_reg_eq_zero_iff (e6Ad (k * g) e6RegCartan)).mp hbr
  have hφ_dom : IsDominantE6Cartan φ := fun i => by
    obtain ⟨r, hr_mem, hr⟩ := exists_e6IdComp_realizes_simpleRefl i
    have hle := hmax (e6AdO78 (r * k)) (Subgroup.mem_map_of_mem _ (e6IdComp.mul_mem hr_mem hk_mem))
    have hrk : (e6AdO78 (r * k)).1 *ᵥ e6CoordEquiv (e6Ad g e6RegCartan) =
        e6CoordEquiv (e6OfCartan (e6WeylCartanAct (e6Refl i) φ)) := by
      change e6AdMat78 (r * k) *ᵥ _ = _
      rw [e6AdMat78_mulVec, e6CoordEquiv.symm_apply_apply,
        show e6Ad (r * k) (e6Ad g e6RegCartan) = e6Ad r (e6Ad (k * g) e6RegCartan) by rw [e6Ad_mul, e6Ad_mul],
        hφ, hr φ]
    rw [hrk, hact, hφ, ← e6Inner_eq_dotProduct_coord, ← e6Inner_eq_dotProduct_coord, e6RegCartan,
      e6Inner_ofCartan, e6Inner_ofCartan, e6Dot_weylRefl_rho] at hle
    linarith
  have hrho_dom : IsDominantE6Cartan e6RhoVec := fun i => by rw [e6RhoVec_dot_simple]; norm_num
  have hφ_eq : φ = e6RhoVec := (e6_dominant_cartan_unique_of_conj hrho_dom hφ_dom (k * g) hφ).symm
  let h : CompactE6 := k * g
  have hh_reg : e6Ad h e6RegCartan = e6RegCartan := by rw [hφ, hφ_eq]; rfl
  have hh_norm (ψ : Fin 6 → ℝ) : ∃ ψ' : Fin 6 → ℝ, e6Ad h (e6OfCartan ψ) = e6OfCartan ψ' := by
    apply (e6_bracket_reg_eq_zero_iff _).mp
    rw [← hh_reg, ← e6Ad_bracket, e6RegCartan]
    have h0 : e6Bracket (e6OfCartan ψ) (e6OfCartan e6RhoVec) = 0 := by
      apply e6CoordEquiv.injective; rw [map_zero]
      have h1 : e6Bracket78 (e6CoordEquiv (e6OfCartan ψ)) (e6CoordEquiv (e6OfCartan e6RhoVec)) = 0 := by
        rw [e6Bracket78_ofCartan, e6CoordEquiv_ofCartan]; funext idx
        rcases he : e6Idx78.symm idx with m | m | m | m | ⟨a, b, c, d⟩ <;>
          (simp [e6CartanAdVec, e6CartanEmbed, e6CoordU1, e6CoordU2, e6CoordU3, he]; try (fin_cases m <;> simp))
      simpa [e6Bracket78, e6CoordEquiv.symm_apply_apply] using h1
    rw [h0]; exact Subtype.ext (by simp [e6Ad])
  obtain ⟨w, hw⟩ := e6_normalizer_induces_weyl h hh_norm
  have hw_rho : weylMatR w *ᵥ e6SimpleRootPair e6RhoVec = e6SimpleRootPair e6RhoVec := by
    rw [← e6SimpleRootPair_weylCartanAct]
    have h1 : e6OfCartan (e6WeylCartanAct w e6RhoVec) = e6OfCartan e6RhoVec := (hw e6RhoVec).symm.trans hh_reg
    have h2 : e6WeylCartanAct w e6RhoVec = e6RhoVec := funext fun i => by
      have hi := congrFun (congrArg e6CoordEquiv h1) (e6Idx78 (Sum.inl i))
      simpa [e6CoordEquiv_ofCartan, e6CartanEmbed] using hi
    rw [h2]
  have hw1 : w = 1 :=
    (e6_real_chamber_disjoint _ _ (fun i => by rw [e6RhoVec_dot_simple]; norm_num)
      (fun i => by rw [e6RhoVec_dot_simple]; norm_num) w hw_rho).2
  have hh_fix (ψ : Fin 6 → ℝ) : e6Ad h (e6OfCartan ψ) = e6OfCartan ψ := by
    rw [hw ψ, hw1, e6WeylCartanAct_one]
  obtain ⟨θ, hθ⟩ := compactE6_centralizer_cartan_eq_torus h hh_fix
  have hh_mem : h ∈ e6IdComp := hθ ▸ e6TorusAngle_mem_e6IdComp θ
  simpa [h, mul_assoc] using e6IdComp.mul_mem (e6IdComp.inv_mem hk_mem) hh_mem

/-- **Connectedness of `CompactE6`:** the identity component fills all of `CompactE6`. -/
theorem compactE6_connectedComponent_eq_top : e6IdComp = ⊤ :=
  eq_top_iff.mpr fun g _ => compactE6_mem_e6IdComp g

theorem compactE6_preconnectedSpace : PreconnectedSpace CompactE6 := by
  refine ⟨?_⟩
  have huniv : (Set.univ : Set CompactE6) = connectedComponent (1 : CompactE6) := by
    ext g; exact ⟨fun _ => compactE6_mem_e6IdComp g, fun _ => trivial⟩
  rw [huniv]; exact isPreconnected_connectedComponent

theorem compactE6_isConnected : ConnectedSpace CompactE6 :=
  @ConnectedSpace.mk CompactE6 _ compactE6_preconnectedSpace ⟨1⟩

end
end EverythingIsALie.CompactLie.E6TorusConj
