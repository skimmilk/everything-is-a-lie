/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.F4.Spin9CayleyPlane
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# `Spin(8)` Triality Alignment and Real Givens Rotations `f4RealGivens12`

Builds on `CompactF4Spin9CayleyPlane` to establish:
1. Octonion alternative, flexible, and middle Moufang identities (`octMulR_left_alt`,
   `octMulR_right_alt`, `octMulR_flex`, `octMulR_moufang_mid`, `octMulR_norm_mul`), polar form
   `octPolar`, and explicit `Spin(8) ⊂ f4StabE0` triality elements (`spin8Left`, `spin8Right`,
   `spin8Bimul`) realizing octonion-norm alignment (`spin8_align_octOne`) and Householder reflection
   pairs (`octBimul_neg_conj`).
2. Explicit real `SO(2) ⊂ SO(3) ⊂ f4StabE0` Givens rotation `f4RealGivens12 θ` fixing `E₀`,
   rotating `((b - c)/√2, Re u₁)` by `2θ` in `J₂⁰(𝕆)` and `(u₂, u₃)` by `θ` in `𝕆²`, together
   with `f4RealGivens12_zero`, `f4RealGivens12_pi`, and `continuous_f4RealGivens12`.
-/

namespace EverythingIsALie.CompactLie.F4Weyl
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group EverythingIsALie.CompactLie.F4Group
noncomputable section

/-! ### 1. Octonion Alternative / Moufang Identities, Polar Form, and `Spin(8) ⊂ f4StabE0` -/

lemma octMulR_add_left (x₁ x₂ y : OctR) : octMulR (x₁ + x₂) y = octMulR x₁ y + octMulR x₂ y := by
  have him : octIm (x₁ + x₂) = octIm x₁ + octIm x₂ := rfl
  refine octExt ?_ ?_
  · change octRe (octMulR (x₁ + x₂) y) = octRe (octMulR x₁ y) + octRe (octMulR x₂ y)
    simp only [octMulR, octRe_mkOct, him, add_dotProduct]; change (x₁ 0 + x₂ 0) * y 0 - _ = x₁ 0 * y 0 - _ + (x₂ 0 * y 0 - _); ring
  · funext i
    change (octIm (octMulR (x₁ + x₂) y)) i = (octIm (octMulR x₁ y)) i + (octIm (octMulR x₂ y)) i
    simp only [octMulR, octIm_mkOct, him, octCross_add_left, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change (x₁ 0 + x₂ 0) * octIm y i + y 0 * (octIm x₁ i + octIm x₂ i) + _ =
      x₁ 0 * octIm y i + y 0 * octIm x₁ i + _ + (x₂ 0 * octIm y i + y 0 * octIm x₂ i + _); ring

lemma octMulR_add_right (x y₁ y₂ : OctR) : octMulR x (y₁ + y₂) = octMulR x y₁ + octMulR x y₂ := by
  have him : octIm (y₁ + y₂) = octIm y₁ + octIm y₂ := rfl
  refine octExt ?_ ?_
  · change octRe (octMulR x (y₁ + y₂)) = octRe (octMulR x y₁) + octRe (octMulR x y₂)
    simp only [octMulR, octRe_mkOct, him, dotProduct_add]; change x 0 * (y₁ 0 + y₂ 0) - _ = x 0 * y₁ 0 - _ + (x 0 * y₂ 0 - _); ring
  · funext i
    change (octIm (octMulR x (y₁ + y₂))) i = (octIm (octMulR x y₁)) i + (octIm (octMulR x y₂)) i
    simp only [octMulR, octIm_mkOct, him, octCross_add_right, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change x 0 * (octIm y₁ i + octIm y₂ i) + (y₁ 0 + y₂ 0) * octIm x i + _ =
      x 0 * octIm y₁ i + y₁ 0 * octIm x i + _ + (x 0 * octIm y₂ i + y₂ 0 * octIm x i + _); ring

lemma octMulR_neg_left (x y : OctR) : octMulR (-x) y = -octMulR x y := by simpa using octMulR_smul_left (-1) x y
lemma octMulR_neg_right (x y : OctR) : octMulR x (-y) = -octMulR x y := by simpa using octMulR_smul_right (-1) x y

lemma octConjR_one : octConjR octOne = octOne :=
  octExt (by simp [octConjR]) (funext fun i => by simp [octConjR, mkOct, octIm, octOne])

lemma octMulR_one_right (x : OctR) : octMulR x octOne = x := by
  rw [← octConjR_conj (octMulR x octOne), octConjR_mul, octConjR_one, octMulR_one_left, octConjR_conj]

lemma oct_add_conj (x : OctR) : x + octConjR x = (2 * octRe x) • octOne :=
  octExt (by change x 0 + octRe (octConjR x) = (2 * x 0) * octOne 0; simp [octConjR, mkOct, octRe, octOne]; ring)
    (funext fun i => by
      change x i.succ + octIm (octConjR x) i = (2 * octRe x) * octOne i.succ
      simp [octConjR, mkOct, octIm, octOne])

lemma octMulR_self_conj (x : OctR) : octMulR x (octConjR x) = (dotProduct x x) • octOne := by
  have hc : octCross (octIm x) (-octIm x) = 0 := by
    simpa [octCross_self] using octCross_smul_right (-1) (octIm x) (octIm x)
  refine octExt ?_ (funext fun i => ?_)
  · change octRe (octMulR x (octConjR x)) = dotProduct x x * octOne 0
    simp only [octMulR, octConjR, octRe_mkOct, octIm_mkOct, dotProduct_neg, octOne, Pi.single_eq_same, mul_one, dotProduct_oct]; ring
  · change octIm (octMulR x (octConjR x)) i = dotProduct x x * octOne i.succ
    simp only [octMulR, octConjR, octRe_mkOct, octIm_mkOct, hc, octOne, Pi.single_eq_of_ne (Fin.succ_ne_zero i),
      mul_zero, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, Pi.zero_apply, smul_eq_mul]; ring

lemma octMulR_conj_self (x : OctR) : octMulR (octConjR x) x = (dotProduct x x) • octOne := by
  have h := octMulR_self_conj (octConjR x); rwa [octConjR_conj, dot_octConjR] at h

lemma octMulR_polar_conj (x y : OctR) :
    octMulR x (octConjR y) + octMulR y (octConjR x) = (2 * dotProduct x y) • octOne := by
  have hc1 : octCross (octIm x) (-octIm y) = -octCross (octIm x) (octIm y) := by
    simpa using octCross_smul_right (-1) (octIm x) (octIm y)
  have hc2 : octCross (octIm y) (-octIm x) = octCross (octIm x) (octIm y) := by
    rw [show octCross (octIm y) (-octIm x) = -octCross (octIm y) (octIm x) by
      simpa using octCross_smul_right (-1) (octIm y) (octIm x), octCross_skew (octIm y), neg_neg]
  refine octExt ?_ (funext fun i => ?_)
  · change octRe (octMulR x (octConjR y)) + octRe (octMulR y (octConjR x)) = 2 * dotProduct x y * octOne 0
    simp only [octMulR, octConjR, octRe_mkOct, octIm_mkOct, dotProduct_neg, neg_dotProduct, octOne,
      Pi.single_eq_same, mul_one, dotProduct_oct, dotProduct_comm (octIm y)]; ring
  · change octIm (octMulR x (octConjR y)) i + octIm (octMulR y (octConjR x)) i = 2 * dotProduct x y * octOne i.succ
    simp only [octMulR, octConjR, octRe_mkOct, octIm_mkOct, hc1, hc2, octOne, Pi.single_eq_of_ne (Fin.succ_ne_zero i),
      mul_zero, Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]; ring

private lemma toC4_smul (c : ℝ) (x : OctR) : toC4 (c • x) = fun k => (c : ℂ) * toC4 x k := by
  funext k; fin_cases k <;> (apply Complex.ext <;> simp [toC4])

lemma octMulR_left_alt (u x : OctR) : octMulR (octConjR u) (octMulR u x) = (dotProduct u u) • x := by
  apply toC4_injective
  have hdot : ((dotProduct u u : ℝ) : ℂ) = star (toC4 u 0) * toC4 u 0 + star (toC4 u 1) * toC4 u 1 +
      star (toC4 u 2) * toC4 u 2 + star (toC4 u 3) * toC4 u 3 := by
    apply Complex.ext <;> simp [dotProduct, toC4, Fin.sum_univ_succ] <;> ring
  rw [toC4_octMulR, toC4_octConjR, toC4_octMulR, toC4_smul, hdot]
  funext k; fin_cases k <;> simp [star_sub, star_add, star_mul'] <;> ring

lemma octMulR_right_alt (x u : OctR) : octMulR (octMulR x u) (octConjR u) = (dotProduct u u) • x := by
  have h := congrArg octConjR (octMulR_left_alt (octConjR u) (octConjR x))
  simp only [octConjR_mul, octConjR_conj, octConjR_smul, dot_octConjR] at h; exact h

lemma octMulR_flex (u x : OctR) : octMulR (octMulR u x) u = octMulR u (octMulR x u) := by
  apply toC4_injective; rw [toC4_octMulR, toC4_octMulR, toC4_octMulR, toC4_octMulR]
  funext k; fin_cases k <;> simp [star_sub, star_add, star_mul'] <;> ring

lemma octMulR_moufang_mid (u x y : OctR) :
    octMulR (octMulR u x) (octMulR y u) = octMulR (octMulR u (octMulR x y)) u := by
  apply toC4_injective
  rw [toC4_octMulR, toC4_octMulR, toC4_octMulR, toC4_octMulR, toC4_octMulR, toC4_octMulR]
  funext k; fin_cases k <;> simp [star_sub, star_add, star_mul'] <;> ring

lemma octMulR_norm_mul (x y : OctR) :
    dotProduct (octMulR x y) (octMulR x y) = dotProduct x x * dotProduct y y := by
  rw [dot_octMulR_left, octMulR_left_alt, dotProduct_smul, smul_eq_mul]

/-- Polar octonion `octPolar e α = cos α · 1 + sin α · e` for unit imaginary `e ∈ S⁶`. -/
def octPolar (e : Vec7R) (α : ℝ) : OctR := mkOct (Real.cos α) (Real.sin α • e)

lemma octPolar_zero (e : Vec7R) : octPolar e 0 = octOne :=
  octExt (by simp [octPolar, octOne]; rfl) (funext fun i => by simp [octPolar, mkOct, octIm, octOne])

lemma octPolar_conj (e : Vec7R) (α : ℝ) : octConjR (octPolar e α) = octPolar e (-α) :=
  octExt (by simp [octPolar, octConjR]) (funext fun i => by simp [octPolar, octConjR])

lemma octPolar_unit {e : Vec7R} (he : dotProduct e e = 1) (α : ℝ) :
    dotProduct (octPolar e α) (octPolar e α) = 1 := by
  rw [dotProduct_oct]; simp only [octPolar, octRe_mkOct, octIm_mkOct, smul_dotProduct, dotProduct_smul,
    he, smul_eq_mul, mul_one]; linear_combination Real.cos_sq_add_sin_sq α

lemma octPolar_mul {e : Vec7R} (he : dotProduct e e = 1) (α β : ℝ) :
    octMulR (octPolar e α) (octPolar e β) = octPolar e (α + β) := by
  have hc : octCross (Real.sin α • e) (Real.sin β • e) = 0 := by
    rw [octCross_smul_left, octCross_smul_right, octCross_self, smul_zero, smul_zero]
  refine octExt ?_ ?_
  · simp [octMulR, octPolar, smul_dotProduct, dotProduct_smul, he, Real.cos_add]; ring
  · funext i; simp only [octMulR, octPolar, octRe_mkOct, octIm_mkOct, hc, add_zero, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, Real.sin_add]; ring

lemma exists_octPolar {u : OctR} (hu : dotProduct u u = 1) :
    ∃ (e : Vec7R) (α : ℝ), dotProduct e e = 1 ∧ u = octPolar e α := by
  have hsq : u 0 ^ 2 + dotProduct (octIm u) (octIm u) = 1 := by
    have h := dotProduct_oct u u; rw [hu] at h; simpa [octRe, sq] using h.symm
  have him_nn : 0 ≤ dotProduct (octIm u) (octIm u) := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  by_cases h0 : dotProduct (octIm u) (octIm u) = 0
  · have him0 : octIm u = 0 := funext fun i => by
      have hle : octIm u i * octIm u i ≤ dotProduct (octIm u) (octIm u) :=
        Finset.single_le_sum (f := fun j => octIm u j * octIm u j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
      change octIm u i = 0; nlinarith
    have hu0 : u 0 = 1 ∨ u 0 = -1 := sq_eq_one_iff.mp (by linarith)
    rcases hu0 with h1 | hm1
    · exact ⟨e0, 0, by simp [e0, basis7, dotProduct_single], octExt (by change u 0 = Real.cos 0; simp [h1]) (by simp [octPolar, him0])⟩
    · exact ⟨e0, Real.pi, by simp [e0, basis7, dotProduct_single], octExt (by change u 0 = Real.cos Real.pi; simp [hm1]) (by simp [octPolar, him0])⟩
  · have hpos : 0 < dotProduct (octIm u) (octIm u) := lt_of_le_of_ne him_nn (Ne.symm h0)
    let r : ℝ := Real.sqrt (dotProduct (octIm u) (octIm u))
    have hr : 0 < r := Real.sqrt_pos.mpr hpos
    let e : Vec7R := r⁻¹ • octIm u
    have he : dotProduct e e = 1 := by
      simp only [e, smul_dotProduct, dotProduct_smul, smul_eq_mul]
      rw [show r⁻¹ * (r⁻¹ * dotProduct (octIm u) (octIm u)) = dotProduct (octIm u) (octIm u) / r ^ 2 by ring,
        Real.sq_sqrt him_nn, div_self (ne_of_gt hpos)]
    let α : ℝ := Real.arccos (u 0)
    have hcos : Real.cos α = u 0 := Real.cos_arccos (by nlinarith) (by nlinarith)
    have hsin : Real.sin α = r := by
      rw [Real.sin_arccos, show 1 - u 0 ^ 2 = dotProduct (octIm u) (octIm u) by linarith]
    refine ⟨e, α, he, octExt (by change u 0 = Real.cos α; exact hcos.symm) ?_⟩
    simp only [octPolar, octIm_mkOct, hsin, e, smul_smul, mul_inv_cancel₀ (ne_of_gt hr), one_smul]

/-- Matrices of left, right, and bimultiplication by `u : OctR`. -/
def octLeftMat (u : OctR) : Mat8R := Matrix.of fun i j => octMulR u (Pi.single j 1) i
def octRightMat (u : OctR) : Mat8R := Matrix.of fun i j => octMulR (Pi.single j 1) u i
def octBimulMat (u : OctR) : Mat8R := octLeftMat u * octRightMat u

private lemma linear_oct_mulVec (f : OctR → OctR)
    (hadd : ∀ x y, f (x + y) = f x + f y) (hsmul : ∀ (c : ℝ) x, f (c • x) = c • f x) (x : OctR) :
    (Matrix.of fun i j => f (Pi.single j 1) i) *ᵥ x = f x := by
  have hx : x = ∑ j : Fin 8, x j • Pi.single j (1 : ℝ) := funext fun i => by simp [Finset.sum_apply, Pi.single_apply]
  have h0 : f 0 = 0 := by simpa using hsmul 0 0
  have hsum : ∀ (s : Finset (Fin 8)) (g : Fin 8 → OctR), f (∑ j ∈ s, g j) = ∑ j ∈ s, f (g j) := fun s => by
    induction s using Finset.induction_on with
    | empty => intro _; simpa using h0
    | insert a s ha ih => intro g; rw [Finset.sum_insert ha, hadd, ih, Finset.sum_insert ha]
  conv_rhs => rw [hx, hsum]
  simp_rw [hsmul]; funext i; simp [Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

lemma octLeftMat_mulVec (u x : OctR) : octLeftMat u *ᵥ x = octMulR u x :=
  linear_oct_mulVec (octMulR u) (octMulR_add_right u) (fun c x => octMulR_smul_right c u x) x

lemma octRightMat_mulVec (u x : OctR) : octRightMat u *ᵥ x = octMulR x u :=
  linear_oct_mulVec (fun x => octMulR x u) (fun x y => octMulR_add_left x y u) (fun c x => octMulR_smul_left c x u) x

lemma octBimulMat_mulVec (u x : OctR) : octBimulMat u *ᵥ x = octMulR u (octMulR x u) := by
  rw [octBimulMat, ← Matrix.mulVec_mulVec, octRightMat_mulVec, octLeftMat_mulVec]

lemma octLeftMat_mem_orth {u : OctR} (hu : dotProduct u u = 1) :
    octLeftMat u ∈ Matrix.orthogonalGroup (Fin 8) ℝ := by
  have hdot (x y : OctR) : dotProduct (octLeftMat u *ᵥ x) (octLeftMat u *ᵥ y) = dotProduct x y := by
    rw [octLeftMat_mulVec, octLeftMat_mulVec, dot_octMulR_left, octMulR_left_alt, hu, one_smul]
  rw [Matrix.mem_orthogonalGroup_iff']; ext i j
  have h := hdot (Pi.single j 1) (Pi.single i 1)
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec] at h
  simpa [Matrix.mulVec_single, dotProduct_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h.symm

lemma octRightMat_mem_orth {u : OctR} (hu : dotProduct u u = 1) :
    octRightMat u ∈ Matrix.orthogonalGroup (Fin 8) ℝ := by
  have hdot (x y : OctR) : dotProduct (octRightMat u *ᵥ x) (octRightMat u *ᵥ y) = dotProduct x y := by
    have halt := octMulR_left_alt (octConjR u) (octConjR y)
    rw [octConjR_conj, dot_octConjR, hu, one_smul] at halt
    rw [octRightMat_mulVec, octRightMat_mulVec, ← dot_octConjR, octConjR_mul, octConjR_mul,
      dot_octMulR_left, octConjR_conj, halt, dot_octConjR]
  rw [Matrix.mem_orthogonalGroup_iff']; ext i j
  have h := hdot (Pi.single j 1) (Pi.single i 1)
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec] at h
  simpa [Matrix.mulVec_single, dotProduct_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h.symm

lemma octBimulMat_mem_orth {u : OctR} (hu : dotProduct u u = 1) :
    octBimulMat u ∈ Matrix.orthogonalGroup (Fin 8) ℝ :=
  mul_mem (octLeftMat_mem_orth hu) (octRightMat_mem_orth hu)

private lemma triality_cyc {A B C : Matrix.orthogonalGroup (Fin 8) ℝ}
    (h : ∀ x y : OctR, C.1 *ᵥ octConjR (octMulR x y) = octConjR (octMulR (A.1 *ᵥ x) (B.1 *ᵥ y))) :
    ∀ y z : OctR, A.1 *ᵥ octConjR (octMulR y z) = octConjR (octMulR (B.1 *ᵥ y) (C.1 *ᵥ z)) := fun y z => by
  have hdot (x : OctR) : dotProduct (A.1 *ᵥ x) (A.1 *ᵥ octConjR (octMulR y z)) =
      dotProduct (A.1 *ᵥ x) (octConjR (octMulR (B.1 *ᵥ y) (C.1 *ᵥ z))) := by
    rw [orth_dot A, dot_octConjR_mul_cyc, dot_octConjR_mul_cyc, ← orth_dot C, h x y,
      dot_octConjR_mul_cyc (C.1 *ᵥ z), dot_octConjR_mul_cyc (A.1 *ᵥ x)]
  funext i; have h1 := hdot (A.1ᵀ *ᵥ Pi.single i 1)
  rw [Matrix.mulVec_mulVec, orth_mul_t A, Matrix.one_mulVec, single_dotProduct, single_dotProduct] at h1; simpa using h1

private lemma spin8Left_triality {u : OctR} (x y : OctR) :
    octBimulMat (octConjR u) *ᵥ octConjR (octMulR x y) =
      octConjR (octMulR (octLeftMat u *ᵥ x) (octRightMat u *ᵥ y)) := by
  rw [octBimulMat_mulVec, octLeftMat_mulVec, octRightMat_mulVec, octMulR_moufang_mid,
    octConjR_mul (octMulR u (octMulR x y)) u, octConjR_mul u (octMulR x y)]

/-- Concrete `Spin(8) ⊂ f4StabE0` triality elements `(L_u, R_u, B_{\bar u})`, `(R_u, B_{\bar u}, L_u)`, `(B_u, L_{\bar u}, R_{\bar u})`. -/
def spin8Left (u : OctR) (hu : dotProduct u u = 1) : f4StabE0 :=
  let M₁ : Matrix.orthogonalGroup (Fin 8) ℝ := ⟨octLeftMat u, octLeftMat_mem_orth hu⟩
  let M₂ : Matrix.orthogonalGroup (Fin 8) ℝ := ⟨octRightMat u, octRightMat_mem_orth hu⟩
  let M₃ : Matrix.orthogonalGroup (Fin 8) ℝ := ⟨octBimulMat (octConjR u), octBimulMat_mem_orth (by rwa [dot_octConjR])⟩
  ⟨⟨⟨blockAlbertMat 1 M₁.1 M₂.1 M₃.1, blockAlbertMat_mem_orth 1 M₁ M₂ M₃⟩,
    blockAlbert_mem_compactF4 spin8Left_triality⟩, blockAlbert_mem_stabE0 spin8Left_triality⟩

def spin8Right (u : OctR) (hu : dotProduct u u = 1) : f4StabE0 :=
  let M₁ : Matrix.orthogonalGroup (Fin 8) ℝ := ⟨octRightMat u, octRightMat_mem_orth hu⟩
  let M₂ : Matrix.orthogonalGroup (Fin 8) ℝ := ⟨octBimulMat (octConjR u), octBimulMat_mem_orth (by rwa [dot_octConjR])⟩
  let M₃ : Matrix.orthogonalGroup (Fin 8) ℝ := ⟨octLeftMat u, octLeftMat_mem_orth hu⟩
  have htri : ∀ x y : OctR, M₃.1 *ᵥ octConjR (octMulR x y) = octConjR (octMulR (M₁.1 *ᵥ x) (M₂.1 *ᵥ y)) :=
    triality_cyc (A := M₃) (B := M₁) (C := M₂) spin8Left_triality
  ⟨⟨⟨blockAlbertMat 1 M₁.1 M₂.1 M₃.1, blockAlbertMat_mem_orth 1 M₁ M₂ M₃⟩,
    blockAlbert_mem_compactF4 htri⟩, blockAlbert_mem_stabE0 htri⟩

def spin8Bimul (u : OctR) (hu : dotProduct u u = 1) : f4StabE0 :=
  let M₁ : Matrix.orthogonalGroup (Fin 8) ℝ := ⟨octBimulMat u, octBimulMat_mem_orth hu⟩
  let M₂ : Matrix.orthogonalGroup (Fin 8) ℝ := ⟨octLeftMat (octConjR u), octLeftMat_mem_orth (by rwa [dot_octConjR])⟩
  let M₃ : Matrix.orthogonalGroup (Fin 8) ℝ := ⟨octRightMat (octConjR u), octRightMat_mem_orth (by rwa [dot_octConjR])⟩
  have h1 : ∀ x y : OctR, M₁.1 *ᵥ octConjR (octMulR x y) = octConjR (octMulR (M₂.1 *ᵥ x) (M₃.1 *ᵥ y)) := by
    intro x y; simpa [M₁, M₂, M₃, octConjR_conj] using spin8Left_triality (u := octConjR u) x y
  have htri : ∀ x y : OctR, M₃.1 *ᵥ octConjR (octMulR x y) = octConjR (octMulR (M₁.1 *ᵥ x) (M₂.1 *ᵥ y)) :=
    triality_cyc (A := M₃) (B := M₁) (C := M₂) (triality_cyc (A := M₂) (B := M₃) (C := M₁) h1)
  ⟨⟨⟨blockAlbertMat 1 M₁.1 M₂.1 M₃.1, blockAlbertMat_mem_orth 1 M₁ M₂ M₃⟩,
    blockAlbert_mem_compactF4 htri⟩, blockAlbert_mem_stabE0 htri⟩

lemma toAlbert_spin8Left (u : OctR) (hu : dotProduct u u = 1) (X : Vec27R) :
    toAlbert ((spin8Left u hu).1.1.1 *ᵥ X) =
      ((toAlbert X).1, octMulR u (toAlbert X).2.1, octMulR (toAlbert X).2.2.1 u,
        octMulR (octConjR u) (octMulR (toAlbert X).2.2.2 (octConjR u))) := by
  change toAlbert (blockAlbertMat 1 (octLeftMat u) (octRightMat u) (octBimulMat (octConjR u)) *ᵥ X) = _
  rw [toAlbert_blockAlbertMat_mulVec, Matrix.one_mulVec, octLeftMat_mulVec, octRightMat_mulVec, octBimulMat_mulVec]

/-- **Octonion-norm alignment inside `Spin(8) ⊂ f4StabE0`:** every `x : OctR` can be aligned to
`‖x‖ • octOne` while fixing all three diagonal coordinates `a, b, c`. -/
theorem spin8_align_octOne (x : OctR) :
    ∃ g : f4StabE0, (∀ X : Vec27R, (toAlbert (g.1.1.1 *ᵥ X)).1 = (toAlbert X).1) ∧
      (toAlbert (g.1.1.1 *ᵥ albertOff1 x)).2.1 = Real.sqrt (dotProduct x x) • octOne := by
  have hnn : 0 ≤ dotProduct x x := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  by_cases h0 : dotProduct x x = 0
  · have hx0 : x = 0 := funext fun i => by
      have hle : x i * x i ≤ dotProduct x x :=
        Finset.single_le_sum (f := fun j => x j * x j) (fun j _ => mul_self_nonneg _) (Finset.mem_univ i)
      change x i = 0; nlinarith
    exact ⟨1, fun X => by simp, by simp [hx0, albertOff1]⟩
  · have hpos : 0 < dotProduct x x := lt_of_le_of_ne hnn (Ne.symm h0)
    let r : ℝ := Real.sqrt (dotProduct x x)
    have hr : 0 < r := Real.sqrt_pos.mpr hpos
    let u : OctR := r⁻¹ • octConjR x
    have hu : dotProduct u u = 1 := by
      simp only [u, smul_dotProduct, dotProduct_smul, dot_octConjR, smul_eq_mul]
      rw [show r⁻¹ * (r⁻¹ * dotProduct x x) = dotProduct x x / r ^ 2 by ring, Real.sq_sqrt hnn, div_self (ne_of_gt hpos)]
    refine ⟨spin8Left u hu, fun X => by simp [toAlbert_spin8Left], ?_⟩
    rw [toAlbert_spin8Left]; simp only [albertOff1, toAlbert_ofAlbert, u, octMulR_smul_left, octMulR_conj_self, smul_smul]
    congr 1; change r⁻¹ * dotProduct x x = r
    rw [show r⁻¹ * dotProduct x x = dotProduct x x / r by ring, ← Real.sq_sqrt hnn, sq, mul_div_cancel_right₀ _ (ne_of_gt hr)]

/-- Householder reflection identity `R_u(x) = -u * \bar x * u = x - 2 (u · x) u` for unit `u : OctR`. -/
lemma octBimul_neg_conj {u : OctR} (hu : dotProduct u u = 1) (x : OctR) :
    octBimulMat u *ᵥ (-octConjR x) = x - (2 * dotProduct u x) • u := by
  rw [octBimulMat_mulVec, octMulR_neg_left, octMulR_neg_right, ← octMulR_flex]
  have hp := congrArg (fun z => octMulR z u) (octMulR_polar_conj u x)
  have hralt : octMulR (octMulR x (octConjR u)) u = x := by
    have h := octMulR_right_alt x (octConjR u); rwa [octConjR_conj, dot_octConjR, hu, one_smul] at h
  rw [octMulR_add_left, octMulR_smul_left, octMulR_one_left, hralt] at hp
  have heq : octMulR (octMulR u (octConjR x)) u = (2 * dotProduct u x) • u - x := eq_sub_of_add_eq hp
  rw [heq]; abel

/-! ### 2. Concrete Real `SO(2) ⊂ SO(3) ⊂ f4StabE0` Givens Rotation `f4RealGivens12` -/

lemma albertMul_add_left (X₁ X₂ Y : Vec27R) : albertMul (X₁ + X₂) Y = albertMul X₁ Y + albertMul X₂ Y :=
  albert_ext <| by
    simp only [albertMul, toAlbert_add, toAlbert_ofAlbert, Pi.add_apply, add_dotProduct, octMulR_add_left,
      octMulR_add_right, octConjR_add]
    refine Prod.ext (funext fun k => by fin_cases k <;> simp <;> ring) (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> (ext i; simp; ring)

lemma albertMul_add_right (X Y₁ Y₂ : Vec27R) : albertMul X (Y₁ + Y₂) = albertMul X Y₁ + albertMul X Y₂ := by
  rw [albertMul_comm, albertMul_add_left, albertMul_comm Y₁, albertMul_comm Y₂]

lemma mem_compactF4_of_sq {g : Matrix.orthogonalGroup (Fin 27) ℝ}
    (hsq : ∀ X : Vec27R, g.1 *ᵥ albertMul X X = albertMul (g.1 *ᵥ X) (g.1 *ᵥ X)) :
    g ∈ CompactF4 := fun X Y => by
  have h1 := hsq (X + Y)
  rw [albertMul_add_left, albertMul_add_right, albertMul_add_right, albertMul_comm Y X,
    Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_add,
    albertMul_add_left, albertMul_add_right, albertMul_add_right, albertMul_comm (g.1 *ᵥ Y), hsq X, hsq Y] at h1
  funext i; have hi := congrFun h1 i; simp only [Pi.add_apply] at hi; linarith

/-- Real `(1, 2)`-plane Givens rotation on `J₃(𝕆)` fixing `E₀`, rotating `((b-c)/√2, Re u₁)` by `2θ` and `(u₂, u₃)` by `θ`. -/
def f4RealGivens12Act (θ : ℝ) (X : Vec27R) : Vec27R :=
  let a := toAlbert X; let c := Real.cos θ; let s := Real.sin θ; let r2 := Real.sqrt 2
  ofAlbert
    (![a.1 0, c ^ 2 * a.1 1 + s ^ 2 * a.1 2 - c * s * r2 * a.2.1 0, s ^ 2 * a.1 1 + c ^ 2 * a.1 2 + c * s * r2 * a.2.1 0],
     c ^ 2 • a.2.1 - s ^ 2 • octConjR a.2.1 + (c * s * r2 * (a.1 1 - a.1 2)) • octOne,
     c • a.2.2.1 + s • octConjR a.2.2.2,
     (-s) • octConjR a.2.2.1 + c • a.2.2.2)

def f4RealGivens12Mat (θ : ℝ) : Mat27R := Matrix.of fun i j => f4RealGivens12Act θ (Pi.single j 1) i

private lemma f4RealGivens12Act_linear (θ : ℝ) :
    (∀ X Y : Vec27R, f4RealGivens12Act θ (X + Y) = f4RealGivens12Act θ X + f4RealGivens12Act θ Y) ∧
    (∀ (t : ℝ) (X : Vec27R), f4RealGivens12Act θ (t • X) = t • f4RealGivens12Act θ X) := by
  refine ⟨fun X Y => albert_ext ?_, fun t X => albert_ext ?_⟩
  · simp only [f4RealGivens12Act, toAlbert_add, toAlbert_ofAlbert, Pi.add_apply, octConjR_add]
    refine Prod.ext (funext fun k => by fin_cases k <;> simp <;> ring) (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> (ext i; simp; ring)
  · simp only [f4RealGivens12Act, toAlbert_smul, toAlbert_ofAlbert, Pi.smul_apply, smul_eq_mul, octConjR_smul]
    refine Prod.ext (funext fun k => by fin_cases k <;> simp <;> ring) (Prod.ext ?_ (Prod.ext ?_ ?_)) <;> (ext i; simp; ring)

lemma f4RealGivens12Mat_mulVec (θ : ℝ) (X : Vec27R) : f4RealGivens12Mat θ *ᵥ X = f4RealGivens12Act θ X := by
  have hX : X = ∑ j : Fin 27, X j • Pi.single j (1 : ℝ) := funext fun i => by simp [Finset.sum_apply, Pi.single_apply]
  have h0 : f4RealGivens12Act θ 0 = 0 := by simpa using (f4RealGivens12Act_linear θ).2 0 0
  have hsum : ∀ (s : Finset (Fin 27)) (f : Fin 27 → Vec27R),
      f4RealGivens12Act θ (∑ j ∈ s, f j) = ∑ j ∈ s, f4RealGivens12Act θ (f j) := fun s => by
    induction s using Finset.induction_on with
    | empty => intro _; simpa using h0
    | insert a s ha ih => intro f; rw [Finset.sum_insert ha, (f4RealGivens12Act_linear θ).1, ih, Finset.sum_insert ha]
  conv_rhs => rw [hX, hsum]
  simp_rw [(f4RealGivens12Act_linear θ).2]; funext i; simp [f4RealGivens12Mat, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

private lemma f4RealGivens12Act_u1_eq (θ : ℝ) (X : Vec27R) :
    (toAlbert (f4RealGivens12Act θ X)).2.1 =
      mkOct ((Real.cos θ ^ 2 - Real.sin θ ^ 2) * (toAlbert X).2.1 0 +
        Real.cos θ * Real.sin θ * Real.sqrt 2 * ((toAlbert X).1 1 - (toAlbert X).1 2)) (octIm (toAlbert X).2.1) := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  simp only [f4RealGivens12Act, toAlbert_ofAlbert]
  refine octExt ?_ (funext fun i => ?_)
  · change (Real.cos θ ^ 2 • (toAlbert X).2.1 - Real.sin θ ^ 2 • octConjR (toAlbert X).2.1 +
      (Real.cos θ * Real.sin θ * Real.sqrt 2 * ((toAlbert X).1 1 - (toAlbert X).1 2)) • octOne) 0 = _
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, octConjR, mkOct, octRe, octOne,
      Fin.cons_zero, Pi.single_eq_same, mul_one]; ring
  · change (Real.cos θ ^ 2 • (toAlbert X).2.1 - Real.sin θ ^ 2 • octConjR (toAlbert X).2.1 +
      (Real.cos θ * Real.sin θ * Real.sqrt 2 * ((toAlbert X).1 1 - (toAlbert X).1 2)) • octOne) i.succ = _
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, octConjR, mkOct, octIm, octOne,
      Fin.cons_succ, Pi.neg_apply, Pi.single_eq_of_ne (Fin.succ_ne_zero i), mul_zero, add_zero]
    linear_combination (toAlbert X).2.1 i.succ * hcs

private lemma f4RealGivens12Mat_mem_orth (θ : ℝ) : f4RealGivens12Mat θ ∈ Matrix.orthogonalGroup (Fin 27) ℝ := by
  have hcs : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hr2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hd3 (p q : Fin 3 → ℝ) : dotProduct p q = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 := by simp [dotProduct, Fin.sum_univ_three]
  have hdot (X Y : Vec27R) : dotProduct (f4RealGivens12Act θ X) (f4RealGivens12Act θ Y) = dotProduct X Y := by
    rw [dotProduct_eq_albert, dotProduct_eq_albert, f4RealGivens12Act_u1_eq, f4RealGivens12Act_u1_eq]
    have hd1 : dotProduct (toAlbert X).2.1 (toAlbert Y).2.1 =
        (toAlbert X).2.1 0 * (toAlbert Y).2.1 0 + dotProduct (octIm (toAlbert X).2.1) (octIm (toAlbert Y).2.1) := dotProduct_oct _ _
    have hc23 : dotProduct (octConjR (toAlbert X).2.2.1) (toAlbert Y).2.2.2 = dotProduct (toAlbert X).2.2.1 (octConjR (toAlbert Y).2.2.2) := by
      rw [← dot_octConjR, octConjR_conj]
    have hc32 : dotProduct (octConjR (toAlbert X).2.2.2) (toAlbert Y).2.2.1 = dotProduct (toAlbert X).2.2.2 (octConjR (toAlbert Y).2.2.1) := by
      rw [← dot_octConjR, octConjR_conj]
    rw [dotProduct_oct (mkOct _ _), hd1, hd3, hd3]; simp only [octRe_mkOct, octIm_mkOct, f4RealGivens12Act, toAlbert_ofAlbert,
      add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, dot_octConjR, hc23, hc32, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    set c := Real.cos θ; set s := Real.sin θ; set r2 := Real.sqrt 2
    set b₁ := (toAlbert X).1 1; set d₁ := (toAlbert X).1 2; set x₁ := (toAlbert X).2.1 0
    set b₂ := (toAlbert Y).1 1; set d₂ := (toAlbert Y).1 2; set x₂ := (toAlbert Y).2.1 0
    have h2 : c ^ 4 + s ^ 4 + 2 * c ^ 2 * s ^ 2 = 1 := by linear_combination (c ^ 2 + s ^ 2 + 1) * hcs
    have h4 : (c ^ 2 - s ^ 2) ^ 2 + 4 * c ^ 2 * s ^ 2 = 1 := by linear_combination (c ^ 2 + s ^ 2 + 1) * hcs
    linear_combination
      (b₁ * b₂ + d₁ * d₂) * h2 + x₁ * x₂ * h4 +
      (c ^ 2 * s ^ 2 * ((b₁ - d₁) * (b₂ - d₂) + 2 * x₁ * x₂)) * hr2 +
      ((toAlbert X).2.2.1 ⬝ᵥ (toAlbert Y).2.2.1 + (toAlbert X).2.2.2 ⬝ᵥ (toAlbert Y).2.2.2) * hcs
  rw [Matrix.mem_orthogonalGroup_iff']; ext i j
  have h := hdot (Pi.single j 1) (Pi.single i 1)
  rw [← f4RealGivens12Mat_mulVec, ← f4RealGivens12Mat_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec] at h
  simpa [Matrix.mulVec_single, dotProduct_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h.symm

private lemma f4RealGivens12Act_sq (θ : ℝ) (X : Vec27R) :
    f4RealGivens12Act θ (albertMul X X) = albertMul (f4RealGivens12Act θ X) (f4RealGivens12Act θ X) := by
  apply albert_ext; simp only [f4RealGivens12Act, albertMul, toAlbert_ofAlbert]
  set c := Real.cos θ; set s := Real.sin θ; set r2 := Real.sqrt 2
  have hcs : c ^ 2 + s ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hr2 : r2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  set a := (toAlbert X).1 0; set b := (toAlbert X).1 1; set d := (toAlbert X).1 2
  set u₁ := (toAlbert X).2.1; set u₂ := (toAlbert X).2.2.1; set u₃ := (toAlbert X).2.2.2
  have hre23 : octConjR (octMulR u₂ u₃) 0 = dotProduct (octConjR u₂) u₃ := by
    change octRe (octConjR (octMulR u₂ u₃)) = _; rw [dotProduct_oct]
    simp only [octMulR, octConjR, octRe_mkOct, octIm_mkOct, neg_dotProduct]; ring
  have hre23' : dotProduct u₂ (octConjR u₃) = dotProduct (octConjR u₂) u₃ := by rw [← dot_octConjR, octConjR_conj]
  have hdot1 : dotProduct (c ^ 2 • u₁ - s ^ 2 • octConjR u₁ + (c * s * r2 * (b - d)) • octOne)
      (c ^ 2 • u₁ - s ^ 2 • octConjR u₁ + (c * s * r2 * (b - d)) • octOne) =
      ((c ^ 2 - s ^ 2) * u₁ 0 + c * s * r2 * (b - d)) ^ 2 + (dotProduct u₁ u₁ - u₁ 0 ^ 2) := by
    have heq : c ^ 2 • u₁ - s ^ 2 • octConjR u₁ + (c * s * r2 * (b - d)) • octOne =
        mkOct ((c ^ 2 - s ^ 2) * u₁ 0 + c * s * r2 * (b - d)) (octIm u₁) := by
      simpa [f4RealGivens12Act] using f4RealGivens12Act_u1_eq θ X
    rw [heq, dotProduct_oct, dotProduct_oct u₁ u₁, octRe_mkOct, octIm_mkOct]; unfold octRe; ring
  have hdot2 : dotProduct (c • u₂ + s • octConjR u₃) (c • u₂ + s • octConjR u₃) =
      c ^ 2 * dotProduct u₂ u₂ + s ^ 2 * dotProduct u₃ u₃ + 2 * c * s * dotProduct (octConjR u₂) u₃ := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, dot_octConjR, smul_eq_mul, hre23', dotProduct_comm (octConjR u₃) u₂]; ring
  have hdot3 : dotProduct ((-s) • octConjR u₂ + c • u₃) ((-s) • octConjR u₂ + c • u₃) =
      s ^ 2 * dotProduct u₂ u₂ + c ^ 2 * dotProduct u₃ u₃ - 2 * c * s * dotProduct (octConjR u₂) u₃ := by
    simp only [add_dotProduct, dotProduct_add, smul_dotProduct, dotProduct_smul, dot_octConjR, smul_eq_mul, dotProduct_comm u₃ (octConjR u₂)]; ring
  have hA : albertScale = r2 / 4 := rfl
  refine Prod.ext (funext fun k => ?_) (Prod.ext ?_ (Prod.ext ?_ ?_))
  · fin_cases k
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, hdot2, hdot3]
      linear_combination -((dotProduct u₂ u₂ + dotProduct u₃ u₃) / 2) * hcs
    · simp only [Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, hre23, hdot3, hdot1, hA]
      linear_combination
        -(c ^ 2 * b ^ 2 + s ^ 2 * d ^ 2 - c * s * r2 * (b + d) * u₁ 0 +
          u₁ 0 ^ 2 * (c ^ 2 + s ^ 2 + 1) / 2 - dotProduct u₁ u₁ / 2) * hcs -
        (c ^ 2 * s ^ 2 * (b - d) ^ 2 / 2 + c ^ 2 * s ^ 2 * u₁ 0 ^ 2 +
          c * s * dotProduct (octConjR u₂) u₃ / 2) * hr2
    · simp only [Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, hre23, hdot2, hdot1, hA]
      linear_combination
        -(s ^ 2 * b ^ 2 + c ^ 2 * d ^ 2 + c * s * r2 * (b + d) * u₁ 0 +
          u₁ 0 ^ 2 * (c ^ 2 + s ^ 2 + 1) / 2 - dotProduct u₁ u₁ / 2) * hcs -
        (c ^ 2 * s ^ 2 * (b - d) ^ 2 / 2 + c ^ 2 * s ^ 2 * u₁ 0 ^ 2 -
          c * s * dotProduct (octConjR u₂) u₃ / 2) * hr2
  · have hmul23 : octConjR (octMulR (c • u₂ + s • octConjR u₃) ((-s) • octConjR u₂ + c • u₃)) =
        (c * s * (dotProduct u₃ u₃ - dotProduct u₂ u₂)) • octOne +
          c ^ 2 • octConjR (octMulR u₂ u₃) - s ^ 2 • octMulR u₂ u₃ := by
      rw [octMulR_add_left, octMulR_add_right, octMulR_add_right]
      simp only [octMulR_smul_left, octMulR_smul_right, octMulR_self_conj, octMulR_conj_self,
        ← octConjR_mul u₂ u₃, octConjR_add, octConjR_smul, octConjR_one, octConjR_conj, smul_smul]
      ext i; simp; ring
    have hbd : (c ^ 2 * b + s ^ 2 * d - c * s * r2 * u₁ 0) + (s ^ 2 * b + c ^ 2 * d + c * s * r2 * u₁ 0) = b + d := by
      linear_combination (b + d) * hcs
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [hbd, hmul23]; simp only [octConjR_add, octConjR_smul, octConjR_conj]
    ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hA]; ring
  · set u₁' := c ^ 2 • u₁ - s ^ 2 • octConjR u₁ + (c * s * r2 * (b - d)) • octOne
    have hcu₁' : octConjR u₁' = c ^ 2 • octConjR u₁ - s ^ 2 • u₁ + (c * s * r2 * (b - d)) • octOne := by
      simp only [u₁', sub_eq_add_neg, octConjR_add, octConjR_smul, octConjR_one,
        show octConjR (-(s ^ 2 • octConjR u₁)) = -(s ^ 2 • u₁) by rw [← neg_one_smul ℝ, octConjR_smul, octConjR_smul, octConjR_conj, neg_one_smul]]
    have hmul31 : octConjR (octMulR ((-s) • octConjR u₂ + c • u₃) u₁') =
        (-s * c ^ 2) • octMulR (octConjR u₁) u₂ + (s ^ 3) • octMulR u₁ u₂ +
        (c ^ 3) • octConjR (octMulR u₃ u₁) + (-c * s ^ 2) • octMulR u₁ (octConjR u₃) +
        (c * s * r2 * (b - d)) • ((-s) • u₂ + c • octConjR u₃) := by
      rw [octConjR_mul, hcu₁', octConjR_add, octConjR_smul, octConjR_smul, octConjR_conj]
      simp only [sub_eq_add_neg, octMulR_add_left, octMulR_add_right, octMulR_neg_left, octMulR_smul_left,
        octMulR_smul_right, octMulR_one_left, octConjR_mul u₃ u₁]
      ext i; simp; ring
    have hu1_u2 : (2 * u₁ 0) • u₂ = octMulR u₁ u₂ + octMulR (octConjR u₁) u₂ := by
      rw [← octMulR_add_left, show u₁ + octConjR u₁ = (2 * u₁ 0) • octOne from oct_add_conj u₁, octMulR_smul_left, octMulR_one_left]
    have hu1_u3 : (2 * u₁ 0) • octConjR u₃ = octMulR u₁ (octConjR u₃) + octConjR (octMulR u₃ u₁) := by
      rw [octConjR_mul, ← octMulR_add_left, show u₁ + octConjR u₁ = (2 * u₁ 0) • octOne from oct_add_conj u₁, octMulR_smul_left, octMulR_one_left]
    simp only [Matrix.cons_val_zero, Matrix.cons_val]
    rw [hmul31]; simp only [octConjR_add, octConjR_smul, octConjR_conj]
    ext i; have hi2 := congrFun hu1_u2 i; have hi3 := congrFun hu1_u3 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi2 hi3
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hA]
    linear_combination (-(c * d * u₂ i + s * b * octConjR u₃ i) -
      (r2 / 2) * (s * octMulR u₁ u₂ i + c * octConjR (octMulR u₃ u₁) i)) * hcs +
      (c * s ^ 2 * (b - d) * u₂ i - c ^ 2 * s * (b - d) * octConjR u₃ i) * (hr2 / 2) -
      (c ^ 2 * s * r2 / 2) * hi2 - (c * s ^ 2 * r2 / 2) * hi3
  · set u₁' := c ^ 2 • u₁ - s ^ 2 • octConjR u₁ + (c * s * r2 * (b - d)) • octOne
    have hcu₁' : octConjR u₁' = c ^ 2 • octConjR u₁ - s ^ 2 • u₁ + (c * s * r2 * (b - d)) • octOne := by
      simp only [u₁', sub_eq_add_neg, octConjR_add, octConjR_smul, octConjR_one,
        show octConjR (-(s ^ 2 • octConjR u₁)) = -(s ^ 2 • u₁) by rw [← neg_one_smul ℝ, octConjR_smul, octConjR_smul, octConjR_conj, neg_one_smul]]
    have hmul12 : octConjR (octMulR u₁' (c • u₂ + s • octConjR u₃)) =
        (c ^ 3) • octConjR (octMulR u₁ u₂) + (-c * s ^ 2) • octMulR (octConjR u₂) u₁ +
        (s * c ^ 2) • octMulR u₃ (octConjR u₁) + (-s ^ 3) • octMulR u₃ u₁ +
        (c * s * r2 * (b - d)) • (c • octConjR u₂ + s • u₃) := by
      rw [octConjR_mul, hcu₁', octConjR_add, octConjR_smul, octConjR_smul, octConjR_conj]
      simp only [sub_eq_add_neg, octMulR_add_left, octMulR_add_right, octMulR_neg_right, octMulR_smul_left,
        octMulR_smul_right, octMulR_one_right, octConjR_mul u₁ u₂]
      ext i; simp; ring
    have hu2_u1 : (2 * u₁ 0) • octConjR u₂ = octMulR (octConjR u₂) u₁ + octConjR (octMulR u₁ u₂) := by
      rw [octConjR_mul, ← octMulR_add_right, show u₁ + octConjR u₁ = (2 * u₁ 0) • octOne from oct_add_conj u₁, octMulR_smul_right, octMulR_one_right]
    have hu3_u1 : (2 * u₁ 0) • u₃ = octMulR u₃ u₁ + octMulR u₃ (octConjR u₁) := by
      rw [← octMulR_add_right, show u₁ + octConjR u₁ = (2 * u₁ 0) • octOne from oct_add_conj u₁, octMulR_smul_right, octMulR_one_right]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hmul12]; simp only [octConjR_add, octConjR_smul, octConjR_conj]
    ext i; have hi2 := congrFun hu2_u1 i; have hi3 := congrFun hu3_u1 i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hi2 hi3
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hA]
    linear_combination (s * d * octConjR u₂ i - c * b * u₃ i +
      (r2 / 2) * (s * octMulR u₃ u₁ i - c * octConjR (octMulR u₁ u₂) i)) * hcs +
      (-(c ^ 2 * s * (b - d) * octConjR u₂ i + c * s ^ 2 * (b - d) * u₃ i)) * (hr2 / 2) -
      (c * s ^ 2 * r2 / 2) * hi2 + (c ^ 2 * s * r2 / 2) * hi3

/-- Concrete real `SO(2) ⊂ SO(3) ⊂ f4StabE0` Givens rotation `f4RealGivens12 θ`. -/
def f4RealGivens12 (θ : ℝ) : f4StabE0 :=
  ⟨⟨⟨f4RealGivens12Mat θ, f4RealGivens12Mat_mem_orth θ⟩,
    mem_compactF4_of_sq fun X => by rw [f4RealGivens12Mat_mulVec, f4RealGivens12Mat_mulVec, f4RealGivens12Act_sq]⟩,
   albert_ext <| by
     change toAlbert (f4RealGivens12Mat θ *ᵥ albertE 0) = toAlbert (albertE 0)
     rw [f4RealGivens12Mat_mulVec]; simp only [f4RealGivens12Act, albertE, toAlbert_ofAlbert]
     exact Prod.ext (funext fun k => by fin_cases k <;> simp) (by simp)⟩

lemma f4RealGivens12_act (θ : ℝ) (X : Vec27R) :
    (f4RealGivens12 θ).1.1.1 *ᵥ X = f4RealGivens12Act θ X := f4RealGivens12Mat_mulVec θ X

lemma f4RealGivens12_zero : f4RealGivens12 0 = 1 :=
  Subtype.ext <| Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => albert_ext <| by
    change toAlbert ((f4RealGivens12 0).1.1.1 *ᵥ Pi.single j 1) = toAlbert ((1 : Mat27R) *ᵥ Pi.single j 1)
    rw [f4RealGivens12_act, Matrix.one_mulVec]
    simp only [f4RealGivens12Act, Real.cos_zero, Real.sin_zero, toAlbert_ofAlbert]
    exact Prod.ext (funext fun k => by fin_cases k <;> simp) (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))

lemma f4RealGivens12_pi : f4RealGivens12 Real.pi = f4Sigma1Stab :=
  Subtype.ext <| Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => albert_ext <| by
    rw [f4RealGivens12_act, show f4Sigma1Stab.1.1.1 = f4Sigma1.1.1 from rfl, f4Sigma1_act]
    simp only [f4RealGivens12Act, Real.cos_pi, Real.sin_pi, toAlbert_ofAlbert]
    exact Prod.ext (funext fun k => by fin_cases k <;> simp) (Prod.ext (by simp) (Prod.ext (by simp) (by simp)))

lemma continuous_f4RealGivens12 : Continuous f4RealGivens12 := by
  refine continuous_induced_rng.mpr <| continuous_induced_rng.mpr <| continuous_induced_rng.mpr ?_
  refine continuous_pi fun i => continuous_pi fun j => ?_
  change Continuous (fun θ : ℝ => f4RealGivens12Act θ (Pi.single j 1) i)
  unfold f4RealGivens12Act ofAlbert
  cases albertEquiv.symm i with
  | inl k => fin_cases k <;> (dsimp only; fun_prop)
  | inr r => cases r with
    | inl _ => dsimp only; fun_prop
    | inr r2 => cases r2 with | inl _ => dsimp only; fun_prop | inr _ => dsimp only; fun_prop

end
end EverythingIsALie.CompactLie.F4Weyl
