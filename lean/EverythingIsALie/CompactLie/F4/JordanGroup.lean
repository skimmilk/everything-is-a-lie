/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.F4.JordanBase
import EverythingIsALie.CompactLie.General.RootSystemWeyl

/-!
# Concrete Compact Exceptional Lie Group `F₄ = Aut(J₃(𝕆)) ⊂ O(26)`: Subgroups, Torus, and Center

Builds on `CompactF4JordanBase` to establish:
1. Coordinate permutations `s3ToF4 : Equiv.Perm (Fin 3) →* CompactF4` (conjugating octonions on
   odd permutations).
2. Complex splitting `OctR ≃ ℂ⁴`, 4-plane `SO(8)` rotations `rot8Mat`, and the rank-4 maximal torus
   `f4Torus` / `f4TorusHom` via `Spin(8)` triality whose 26D trace matches
   `CompactRootSystemWeyl.f4Char26` and the `SO(8)` half-angle formula identically.
3. Elementary proof of exact trivial center `Z(CompactF4) = ⊥`, concrete non-vacuity witnesses,
   and the master summary theorem `compact_f4_jordan_group_master`.
-/

namespace EverythingIsALie.CompactLie.F4Group
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open MeasureTheory TopologicalSpace EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group
noncomputable section

/-- Coordinate permutations `s3ToF4 : Equiv.Perm (Fin 3) →* CompactF4` (conjugating octonions on odd permutations). -/
private def s3AlbertAct (π : Equiv.Perm (Fin 3)) (X : Vec27R) : Vec27R :=
  let a := toAlbert X; let u : Fin 3 → OctR := ![a.2.1, a.2.2.1, a.2.2.2]
  let f : OctR → OctR := if Equiv.Perm.sign π = 1 then id else octConjR
  ofAlbert (fun k => a.1 (π.symm k), f (u (π.symm 0)), f (u (π.symm 1)), f (u (π.symm 2)))
private def s3F4Mat (π : Equiv.Perm (Fin 3)) : Mat27R := Matrix.of fun i j => s3AlbertAct π (Pi.single j 1) i
private lemma s3AlbertAct_linear (π : Equiv.Perm (Fin 3)) :
    (∀ X Y : Vec27R, s3AlbertAct π (X + Y) = s3AlbertAct π X + s3AlbertAct π Y) ∧
    (∀ (c : ℝ) (X : Vec27R), s3AlbertAct π (c • X) = c • s3AlbertAct π X) := by
  have hadd (a₁ a₂ a₃ b₁ b₂ b₃ : OctR) (k : Fin 3) : ![a₁ + b₁, a₂ + b₂, a₃ + b₃] k = ![a₁, a₂, a₃] k + ![b₁, b₂, b₃] k := by fin_cases k <;> rfl
  have hsmul (c : ℝ) (a₁ a₂ a₃ : OctR) (k : Fin 3) : ![c • a₁, c • a₂, c • a₃] k = c • ![a₁, a₂, a₃] k := by fin_cases k <;> rfl
  refine ⟨fun X Y => albert_ext ?_, fun c X => albert_ext ?_⟩
  · simp only [s3AlbertAct, toAlbert_ofAlbert, toAlbert_add, hadd]; split_ifs <;> (simp [octConjR_add]; rfl)
  · simp only [s3AlbertAct, toAlbert_ofAlbert, toAlbert_smul, hsmul]; split_ifs <;> (simp [octConjR_smul]; rfl)
private lemma s3F4Mat_mulVec (π : Equiv.Perm (Fin 3)) (X : Vec27R) : s3F4Mat π *ᵥ X = s3AlbertAct π X := by
  have hX : X = ∑ j : Fin 27, X j • Pi.single j (1 : ℝ) := funext fun i => by simp [Finset.sum_apply, Pi.single_apply]
  have h0 : s3AlbertAct π 0 = 0 := albert_ext <| by
    have hz (m : Fin 3) : (![0, 0, 0] : Fin 3 → OctR) m = 0 := by fin_cases m <;> rfl
    have ht0 : toAlbert (0 : Vec27R) = (0, 0, 0, 0) := rfl
    simp only [s3AlbertAct, toAlbert_ofAlbert, ht0]; split_ifs <;>
      exact Prod.ext (funext fun _ => rfl) (Prod.ext (by simp [hz]) (Prod.ext (by simp [hz]) (by simp [hz])))
  have hsum : ∀ (s : Finset (Fin 27)) (f : Fin 27 → Vec27R), s3AlbertAct π (∑ j ∈ s, f j) = ∑ j ∈ s, s3AlbertAct π (f j) := fun s => by
    induction s using Finset.induction_on with
    | empty => intro _; simpa using h0
    | insert a s ha ih => intro f; rw [Finset.sum_insert ha, (s3AlbertAct_linear π).1, ih, Finset.sum_insert ha]
  conv_rhs => rw [hX, hsum]
  simp_rw [(s3AlbertAct_linear π).2]; funext i; simp [s3F4Mat, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]
private lemma s3AlbertAct_one (X : Vec27R) : s3AlbertAct 1 X = X := albert_ext <| by
  simp [s3AlbertAct, Equiv.Perm.one_def]
private lemma s3AlbertAct_mul (π₁ π₂ : Equiv.Perm (Fin 3)) (X : Vec27R) :
    s3AlbertAct (π₁ * π₂) X = s3AlbertAct π₁ (s3AlbertAct π₂ X) := albert_ext <| by
  have hfn (k : Fin 3) : (if Equiv.Perm.sign (π₁ * π₂) = 1 then id else octConjR)
      (![(toAlbert X).2.1, (toAlbert X).2.2.1, (toAlbert X).2.2.2] ((π₁ * π₂).symm k)) =
      (if Equiv.Perm.sign π₁ = 1 then id else octConjR)
        (![(if Equiv.Perm.sign π₂ = 1 then id else octConjR) (![(toAlbert X).2.1, (toAlbert X).2.2.1, (toAlbert X).2.2.2] (π₂.symm 0)),
           (if Equiv.Perm.sign π₂ = 1 then id else octConjR) (![(toAlbert X).2.1, (toAlbert X).2.2.1, (toAlbert X).2.2.2] (π₂.symm 1)),
           (if Equiv.Perm.sign π₂ = 1 then id else octConjR) (![(toAlbert X).2.1, (toAlbert X).2.2.1, (toAlbert X).2.2.2] (π₂.symm 2))] (π₁.symm k)) := by
    change (if Equiv.Perm.sign (π₁ * π₂) = 1 then id else octConjR)
      (![(toAlbert X).2.1, (toAlbert X).2.2.1, (toAlbert X).2.2.2] (π₂.symm (π₁.symm k))) = _
    rw [map_mul]; generalize π₁.symm k = m
    rcases Int.units_eq_one_or (Equiv.Perm.sign π₁) with h1 | h1 <;>
      rcases Int.units_eq_one_or (Equiv.Perm.sign π₂) with h2 | h2 <;> fin_cases m <;> simp [h1, h2, octConjR_conj]
  simp only [s3AlbertAct, toAlbert_ofAlbert]; exact Prod.ext rfl (Prod.ext (hfn 0) (Prod.ext (hfn 1) (hfn 2)))
private lemma s3F4Mat_mem_orth (π : Equiv.Perm (Fin 3)) : s3F4Mat π ∈ Matrix.orthogonalGroup (Fin 27) ℝ := by
  have hdot (X Y : Vec27R) : dotProduct (s3F4Mat π *ᵥ X) (s3F4Mat π *ᵥ Y) = dotProduct X Y := by
    rw [s3F4Mat_mulVec, s3F4Mat_mulVec, dotProduct_eq_albert, dotProduct_eq_albert]; simp only [s3AlbertAct, toAlbert_ofAlbert]
    have hd : dotProduct (fun k => (toAlbert X).1 (π.symm k)) (fun k => (toAlbert Y).1 (π.symm k)) =
        dotProduct (toAlbert X).1 (toAlbert Y).1 := Equiv.sum_comp π.symm (fun k => (toAlbert X).1 k * (toAlbert Y).1 k)
    let uX : Fin 3 → OctR := ![(toAlbert X).2.1, (toAlbert X).2.2.1, (toAlbert X).2.2.2]
    let uY : Fin 3 → OctR := ![(toAlbert Y).2.1, (toAlbert Y).2.2.1, (toAlbert Y).2.2.2]
    have hu : (∑ k : Fin 3, dotProduct (uX (π.symm k)) (uY (π.symm k))) = ∑ k : Fin 3, dotProduct (uX k) (uY k) :=
      Equiv.sum_comp π.symm (fun k => dotProduct (uX k) (uY k))
    simp only [Fin.sum_univ_three, uX, uY, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hu
    rw [hd]; split_ifs <;> simp only [id_eq, dot_octConjR] <;> linarith
  rw [Matrix.mem_orthogonalGroup_iff']; ext i j
  have h := hdot (Pi.single j 1) (Pi.single i 1)
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec] at h
  simpa [Matrix.mulVec_single, dotProduct_single, Matrix.one_apply, Pi.single_apply, eq_comm] using h.symm

private lemma s3AlbertAct_mul_albert (π : Equiv.Perm (Fin 3)) (X Y : Vec27R) :
    s3AlbertAct π (albertMul X Y) = albertMul (s3AlbertAct π X) (s3AlbertAct π Y) := by
  let τ : Equiv.Perm (Fin 3) := Equiv.swap 1 2; let ρ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hτ (A B : Vec27R) : s3AlbertAct τ (albertMul A B) = albertMul (s3AlbertAct τ A) (s3AlbertAct τ B) := albert_ext <| by
    have hs : Equiv.Perm.sign τ = -1 := by decide
    have h0 : τ.symm 0 = 0 := by decide
    have h1 : τ.symm 1 = 2 := by decide
    have h2 : τ.symm 2 = 1 := by decide
    simp only [s3AlbertAct, albertMul, toAlbert_ofAlbert, hs, show (-1 : ℤˣ) ≠ 1 by decide, ↓reduceIte, h0, h1, h2,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    refine Prod.ext (funext fun k => by fin_cases k <;> simp [h0, h1, h2, dot_octConjR] <;> ring)
      (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
      simp only [octConjR_add, octConjR_smul, octConjR_conj, octConjR_mul, add_comm]
  have hρ (A B : Vec27R) : s3AlbertAct ρ (albertMul A B) = albertMul (s3AlbertAct ρ A) (s3AlbertAct ρ B) := albert_ext <| by
    have hs : Equiv.Perm.sign ρ = 1 := by decide
    have h0 : ρ.symm 0 = 2 := by decide
    have h1 : ρ.symm 1 = 0 := by decide
    have h2 : ρ.symm 2 = 1 := by decide
    simp only [s3AlbertAct, albertMul, toAlbert_ofAlbert, hs, ↓reduceIte, id_eq, h0, h1, h2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact Prod.ext (funext fun k => by fin_cases k <;> simp [h0, h1, h2]) (Prod.ext rfl (Prod.ext rfl rfl))
  have hcomp {p q : Equiv.Perm (Fin 3)} (hp : ∀ A B, s3AlbertAct p (albertMul A B) = albertMul (s3AlbertAct p A) (s3AlbertAct p B))
      (hq : ∀ A B, s3AlbertAct q (albertMul A B) = albertMul (s3AlbertAct q A) (s3AlbertAct q B)) (A B : Vec27R) :
      s3AlbertAct (p * q) (albertMul A B) = albertMul (s3AlbertAct (p * q) A) (s3AlbertAct (p * q) B) := by
    rw [s3AlbertAct_mul, s3AlbertAct_mul, s3AlbertAct_mul, hq, hp]
  have hmem : π = 1 ∨ π = ρ ∨ π = ρ * ρ ∨ π = τ ∨ π = τ * ρ ∨ π = τ * (ρ * ρ) := by revert π; decide
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [s3AlbertAct_one]
  · exact hρ X Y
  · exact hcomp hρ hρ X Y
  · exact hτ X Y
  · exact hcomp hτ hρ X Y
  · exact hcomp hτ (hcomp hρ hρ) X Y

def s3ToF4 : Equiv.Perm (Fin 3) →* CompactF4 where
  toFun π := ⟨⟨s3F4Mat π, s3F4Mat_mem_orth π⟩, fun X Y => by simp only [s3F4Mat_mulVec]; exact s3AlbertAct_mul_albert π X Y⟩
  map_one' := Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
    change s3F4Mat 1 *ᵥ Pi.single j 1 = (1 : Mat27R) *ᵥ Pi.single j 1; rw [s3F4Mat_mulVec, s3AlbertAct_one, Matrix.one_mulVec]
  map_mul' π₁ π₂ := Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
    change s3F4Mat (π₁ * π₂) *ᵥ Pi.single j 1 = (s3F4Mat π₁ * s3F4Mat π₂) *ᵥ Pi.single j 1
    rw [← Matrix.mulVec_mulVec, s3F4Mat_mulVec, s3F4Mat_mulVec, s3F4Mat_mulVec, s3AlbertAct_mul]

theorem s3ToF4_act (π : Equiv.Perm (Fin 3)) (X : Vec27R) : (s3ToF4 π).1.1 *ᵥ X = s3AlbertAct π X := s3F4Mat_mulVec π X
theorem s3ToF4_albertE (π : Equiv.Perm (Fin 3)) (k : Fin 3) : (s3ToF4 π).1.1 *ᵥ albertE k = albertE (π k) := by
  have hz (m : Fin 3) : (![0, 0, 0] : Fin 3 → OctR) m = 0 := by fin_cases m <;> rfl
  rw [s3ToF4_act]; apply albert_ext; simp only [s3AlbertAct, albertE, toAlbert_ofAlbert]
  refine Prod.ext (funext fun j => by simp [Pi.single_apply, Equiv.symm_apply_eq]) (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
    (split_ifs <;> simp [hz])
theorem s3ToF4_injective : Function.Injective s3ToF4 := fun π₁ π₂ h => Equiv.ext fun k => by
  have he := congrArg (fun g : CompactF4 => (toAlbert (g.1.1 *ᵥ albertE k)).1 (π₁ k)) h
  rw [s3ToF4_albertE, s3ToF4_albertE, albertE, albertE, toAlbert_ofAlbert, toAlbert_ofAlbert] at he
  simp only [Pi.single_eq_same, Pi.single_apply] at he; by_contra hne; rw [if_neg hne] at he; norm_num at he

/-- Complex identification `OctR ≃ ℂ⁴` and 4-plane `SO(8)` rotation matrix `rot8Mat`. -/
def toC4 (x : OctR) : Fin 4 → ℂ := ![⟨x 0, x 1⟩, ⟨x 2, x 3⟩, ⟨x 4, x 5⟩, ⟨x 6, x 7⟩]
def ofC4 (w : Fin 4 → ℂ) : OctR := ![(w 0).re, (w 0).im, (w 1).re, (w 1).im, (w 2).re, (w 2).im, (w 3).re, (w 3).im]
lemma ofC4_toC4 (x : OctR) : ofC4 (toC4 x) = x := funext fun i => by fin_cases i <;> rfl
lemma toC4_injective : Function.Injective toC4 := Function.LeftInverse.injective ofC4_toC4

private lemma toC4_octConjR_mul (x y : OctR) :
    let w := toC4 x; let z := toC4 y
    toC4 (octConjR (octMulR x y)) =
      ![star (w 0) * star (z 0) - star (w 1) * z 1 - star (w 2) * z 2 - star (w 3) * z 3,
        -(w 0 * z 1) - w 1 * star (z 0) - star (w 2) * star (z 3) + star (w 3) * star (z 2),
        -(w 0 * z 2) - w 2 * star (z 0) - star (w 3) * star (z 1) + star (w 1) * star (z 3),
        -(w 0 * z 3) - w 3 * star (z 0) - star (w 1) * star (z 2) + star (w 2) * star (z 1)] := by
  have hrc := toRC3_octCross (octIm x) (octIm y)
  have h0 : octCross (octIm x) (octIm y) 0 = (x 2 * y 3 - x 3 * y 2) + (x 4 * y 5 - x 5 * y 4) + (x 6 * y 7 - x 7 * y 6) := by
    have h := congrArg Prod.fst hrc
    change octCross (octIm x) (octIm y) 0 = (herm3 ![⟨x 2, x 3⟩, ⟨x 4, x 5⟩, ⟨x 6, x 7⟩] ![⟨y 2, y 3⟩, ⟨y 4, y 5⟩, ⟨y 6, y 7⟩]).im at h
    simp only [herm3, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Complex.add_im, Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im] at h; linarith
  have hc (k : Fin 3) : (toRC3 (octCross (octIm x) (octIm y))).2 k =
      Complex.I * ((x 1 : ℂ) * (![⟨y 2, y 3⟩, ⟨y 4, y 5⟩, ⟨y 6, y 7⟩] : Vec3C) k -
        (y 1 : ℂ) * (![⟨x 2, x 3⟩, ⟨x 4, x 5⟩, ⟨x 6, x 7⟩] : Vec3C) k) +
      star (crossC ![⟨x 2, x 3⟩, ⟨x 4, x 5⟩, ⟨x 6, x 7⟩] ![⟨y 2, y 3⟩, ⟨y 4, y 5⟩, ⟨y 6, y 7⟩] k) :=
    congrFun (congrArg Prod.snd hrc) k
  have h1r : octCross (octIm x) (octIm y) 1 = (x 3 * y 1 - x 1 * y 3) + (x 4 * y 6 - x 6 * y 4) + (x 7 * y 5 - x 5 * y 7) := by
    have h := congrArg Complex.re (hc 0); change octCross (octIm x) (octIm y) 1 = _ at h; simp [crossC] at h; linarith
  have h1i : octCross (octIm x) (octIm y) 2 = (x 1 * y 2 - x 2 * y 1) + (x 7 * y 4 - x 4 * y 7) + (x 6 * y 5 - x 5 * y 6) := by
    have h := congrArg Complex.im (hc 0); change octCross (octIm x) (octIm y) 2 = _ at h; simp [crossC] at h; linarith
  have h2r : octCross (octIm x) (octIm y) 3 = (x 5 * y 1 - x 1 * y 5) + (x 6 * y 2 - x 2 * y 6) + (x 3 * y 7 - x 7 * y 3) := by
    have h := congrArg Complex.re (hc 1); change octCross (octIm x) (octIm y) 3 = _ at h; simp [crossC] at h; linarith
  have h2i : octCross (octIm x) (octIm y) 4 = (x 1 * y 4 - x 4 * y 1) + (x 2 * y 7 - x 7 * y 2) + (x 3 * y 6 - x 6 * y 3) := by
    have h := congrArg Complex.im (hc 1); change octCross (octIm x) (octIm y) 4 = _ at h; simp [crossC] at h; linarith
  have h3r : octCross (octIm x) (octIm y) 5 = (x 7 * y 1 - x 1 * y 7) + (x 2 * y 4 - x 4 * y 2) + (x 5 * y 3 - x 3 * y 5) := by
    have h := congrArg Complex.re (hc 2); change octCross (octIm x) (octIm y) 5 = _ at h; simp [crossC] at h; linarith
  have h3i : octCross (octIm x) (octIm y) 6 = (x 1 * y 6 - x 6 * y 1) + (x 5 * y 2 - x 2 * y 5) + (x 4 * y 3 - x 3 * y 4) := by
    have h := congrArg Complex.im (hc 2); change octCross (octIm x) (octIm y) 6 = _ at h; simp [crossC] at h; linarith
  funext k; fin_cases k
  · apply Complex.ext <;> simp [toC4, octConjR, octMulR, mkOct, octRe, octIm, dotProduct, Fin.sum_univ_succ, h0] <;> ring
  · apply Complex.ext
    · change -(x 0 * y 2 + y 0 * x 2 + octCross (octIm x) (octIm y) 1) = _; rw [h1r]; simp [toC4]; ring
    · change -(x 0 * y 3 + y 0 * x 3 + octCross (octIm x) (octIm y) 2) = _; rw [h1i]; simp [toC4]; ring
  · apply Complex.ext
    · change -(x 0 * y 4 + y 0 * x 4 + octCross (octIm x) (octIm y) 3) = _; rw [h2r]; simp [toC4]; ring
    · change -(x 0 * y 5 + y 0 * x 5 + octCross (octIm x) (octIm y) 4) = _; rw [h2i]; simp [toC4]; ring
  · apply Complex.ext
    · change -(x 0 * y 6 + y 0 * x 6 + octCross (octIm x) (octIm y) 5) = _; rw [h3r]; simp [toC4]; ring
    · change -(x 0 * y 7 + y 0 * x 7 + octCross (octIm x) (octIm y) 6) = _; rw [h3i]; simp [toC4]; ring

def rot8Mat (a : Fin 4 → ℝ) : Mat8R :=
  Matrix.of fun i j => ofC4 (fun k => Complex.exp ((a k : ℂ) * Complex.I) * toC4 (Pi.single j 1) k) i
lemma toC4_rot8Mat_mulVec (a : Fin 4 → ℝ) (x : OctR) :
    toC4 (rot8Mat a *ᵥ x) = fun k => Complex.exp ((a k : ℂ) * Complex.I) * toC4 x k := by
  funext k; fin_cases k <;> (apply Complex.ext <;>
    simp [toC4, rot8Mat, ofC4, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;> ring)
private lemma rot8Mat_zero : rot8Mat 0 = 1 := Matrix.ext_of_mulVec_single fun j => toC4_injective <| by
  rw [toC4_rot8Mat_mulVec, Matrix.one_mulVec]; funext k; simp
private lemma rot8Mat_add (a b : Fin 4 → ℝ) : rot8Mat (a + b) = rot8Mat a * rot8Mat b :=
  Matrix.ext_of_mulVec_single fun j => toC4_injective <| by
    rw [← Matrix.mulVec_mulVec, toC4_rot8Mat_mulVec, toC4_rot8Mat_mulVec, toC4_rot8Mat_mulVec]
    funext k; simp [← mul_assoc, ← Complex.exp_add, add_mul]
private lemma rot8Mat_transpose (a : Fin 4 → ℝ) : (rot8Mat a)ᵀ = rot8Mat (-a) := by
  have hre (t : ℝ) : (Complex.exp (-((t : ℂ) * Complex.I))).re = Real.cos t := by
    rw [show -((t : ℂ) * Complex.I) = (((-t : ℝ) : ℂ) * Complex.I) by push_cast; ring, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
  have him (t : ℝ) : (Complex.exp (-((t : ℂ) * Complex.I))).im = -Real.sin t := by
    rw [show -((t : ℂ) * Complex.I) = (((-t : ℝ) : ℂ) * Complex.I) by push_cast; ring, Complex.exp_ofReal_mul_I_im, Real.sin_neg]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rot8Mat, ofC4, toC4, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hre, him]
private lemma rot8Mat_mem_orth (a : Fin 4 → ℝ) : rot8Mat a ∈ Matrix.orthogonalGroup (Fin 8) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, rot8Mat_transpose, ← rot8Mat_add, add_neg_cancel, rot8Mat_zero]
private lemma rot8Mat_trace (a : Fin 4 → ℝ) :
    (rot8Mat a).trace = 2 * Real.cos (a 0) + 2 * Real.cos (a 1) + 2 * Real.cos (a 2) + 2 * Real.cos (a 3) := by
  simp [Matrix.trace, Matrix.diag_apply, rot8Mat, ofC4, toC4, Fin.sum_univ_succ, Complex.exp_ofReal_mul_I_re]; ring

/-- Exact rank-4 maximal torus `f4Torus : (Fin 4 → ℝ) → CompactF4` via `Spin(8)` triality angles matching `f4Char26`. -/
def f4Ang1 (θ : Fin 4 → ℝ) : Fin 4 → ℝ := ![2 * θ 0 - θ 1 - θ 2 - θ 3, θ 1, θ 2, θ 3]
def f4Ang2 (θ : Fin 4 → ℝ) : Fin 4 → ℝ := ![-θ 0 + θ 1 + θ 2 + θ 3, θ 1 - θ 0, θ 2 - θ 0, θ 3 - θ 0]
def f4Ang3 (θ : Fin 4 → ℝ) : Fin 4 → ℝ := ![-θ 0, θ 0 - θ 2 - θ 3, θ 0 - θ 1 - θ 3, θ 0 - θ 1 - θ 2]

def f4Torus (θ : Fin 4 → ℝ) : CompactF4 :=
  ⟨⟨blockAlbertMat 1 (rot8Mat (f4Ang1 θ)) (rot8Mat (f4Ang2 θ)) (rot8Mat (f4Ang3 θ)),
    blockAlbertMat_mem_orth 1 ⟨_, rot8Mat_mem_orth _⟩ ⟨_, rot8Mat_mem_orth _⟩ ⟨_, rot8Mat_mem_orth _⟩⟩,
   blockAlbert_mem_compactF4 (M₁ := ⟨_, rot8Mat_mem_orth _⟩) (M₂ := ⟨_, rot8Mat_mem_orth _⟩) (M₃ := ⟨_, rot8Mat_mem_orth _⟩) fun x y =>
    toC4_injective <| by
      rw [toC4_rot8Mat_mulVec, toC4_octConjR_mul, toC4_octConjR_mul, toC4_rot8Mat_mulVec, toC4_rot8Mat_mulVec]
      have hst (t : ℝ) : star (Complex.exp ((t : ℂ) * Complex.I)) = Complex.exp ((-(t : ℂ)) * Complex.I) := by
        rw [Complex.star_def, ← Complex.exp_conj]; simp [Complex.conj_I]
      have hp {a b c : ℂ} (h : a + b = c) (u v : ℂ) :
          (Complex.exp (a * Complex.I) * u) * (Complex.exp (b * Complex.I) * v) =
            Complex.exp (c * Complex.I) * (u * v) := by
        rw [← h, show (Complex.exp (a * Complex.I) * u) * (Complex.exp (b * Complex.I) * v) =
          (Complex.exp (a * Complex.I) * Complex.exp (b * Complex.I)) * (u * v) by ring, ← Complex.exp_add]
        congr 2; ring
      funext k; fin_cases k <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          star_mul', hst, f4Ang1, f4Ang2, f4Ang3]
      · rw [hp (by push_cast; ring : -((2 * θ 0 - θ 1 - θ 2 - θ 3 : ℝ) : ℂ) + -((-θ 0 + θ 1 + θ 2 + θ 3 : ℝ) : ℂ) = ((-θ 0 : ℝ) : ℂ)),
            hp (by push_cast; ring : -(θ 1 : ℂ) + ((θ 1 - θ 0 : ℝ) : ℂ) = ((-θ 0 : ℝ) : ℂ)),
            hp (by push_cast; ring : -(θ 2 : ℂ) + ((θ 2 - θ 0 : ℝ) : ℂ) = ((-θ 0 : ℝ) : ℂ)),
            hp (by push_cast; ring : -(θ 3 : ℂ) + ((θ 3 - θ 0 : ℝ) : ℂ) = ((-θ 0 : ℝ) : ℂ))]; ring
      · rw [hp (by push_cast; ring : ((2 * θ 0 - θ 1 - θ 2 - θ 3 : ℝ) : ℂ) + ((θ 1 - θ 0 : ℝ) : ℂ) = ((θ 0 - θ 2 - θ 3 : ℝ) : ℂ)),
            hp (by push_cast; ring : (θ 1 : ℂ) + -((-θ 0 + θ 1 + θ 2 + θ 3 : ℝ) : ℂ) = ((θ 0 - θ 2 - θ 3 : ℝ) : ℂ)),
            hp (by push_cast; ring : -(θ 2 : ℂ) + -((θ 3 - θ 0 : ℝ) : ℂ) = ((θ 0 - θ 2 - θ 3 : ℝ) : ℂ)),
            hp (by push_cast; ring : -(θ 3 : ℂ) + -((θ 2 - θ 0 : ℝ) : ℂ) = ((θ 0 - θ 2 - θ 3 : ℝ) : ℂ))]; ring
      · rw [hp (by push_cast; ring : ((2 * θ 0 - θ 1 - θ 2 - θ 3 : ℝ) : ℂ) + ((θ 2 - θ 0 : ℝ) : ℂ) = ((θ 0 - θ 1 - θ 3 : ℝ) : ℂ)),
            hp (by push_cast; ring : (θ 2 : ℂ) + -((-θ 0 + θ 1 + θ 2 + θ 3 : ℝ) : ℂ) = ((θ 0 - θ 1 - θ 3 : ℝ) : ℂ)),
            hp (by push_cast; ring : -(θ 3 : ℂ) + -((θ 1 - θ 0 : ℝ) : ℂ) = ((θ 0 - θ 1 - θ 3 : ℝ) : ℂ)),
            hp (by push_cast; ring : -(θ 1 : ℂ) + -((θ 3 - θ 0 : ℝ) : ℂ) = ((θ 0 - θ 1 - θ 3 : ℝ) : ℂ))]; ring
      · rw [hp (by push_cast; ring : ((2 * θ 0 - θ 1 - θ 2 - θ 3 : ℝ) : ℂ) + ((θ 3 - θ 0 : ℝ) : ℂ) = ((θ 0 - θ 1 - θ 2 : ℝ) : ℂ)),
            hp (by push_cast; ring : (θ 3 : ℂ) + -((-θ 0 + θ 1 + θ 2 + θ 3 : ℝ) : ℂ) = ((θ 0 - θ 1 - θ 2 : ℝ) : ℂ)),
            hp (by push_cast; ring : -(θ 1 : ℂ) + -((θ 2 - θ 0 : ℝ) : ℂ) = ((θ 0 - θ 1 - θ 2 : ℝ) : ℂ)),
            hp (by push_cast; ring : -(θ 2 : ℂ) + -((θ 1 - θ 0 : ℝ) : ℂ) = ((θ 0 - θ 1 - θ 2 : ℝ) : ℂ))]; ring⟩

theorem f4Torus_zero : f4Torus 0 = 1 := Subtype.ext <| Subtype.ext <| by
  have h1 : f4Ang1 0 = 0 := funext fun k => by fin_cases k <;> simp [f4Ang1]
  have h2 : f4Ang2 0 = 0 := funext fun k => by fin_cases k <;> simp [f4Ang2]
  have h3 : f4Ang3 0 = 0 := funext fun k => by fin_cases k <;> simp [f4Ang3]
  change blockAlbertMat 1 (rot8Mat (f4Ang1 0)) (rot8Mat (f4Ang2 0)) (rot8Mat (f4Ang3 0)) = 1
  rw [h1, h2, h3, rot8Mat_zero, blockAlbertMat_one]
theorem f4Torus_add (θ φ : Fin 4 → ℝ) : f4Torus (θ + φ) = f4Torus θ * f4Torus φ := Subtype.ext <| Subtype.ext <| by
  have h1 : f4Ang1 (θ + φ) = f4Ang1 θ + f4Ang1 φ := funext fun k => by fin_cases k <;> (simp [f4Ang1]; try ring)
  have h2 : f4Ang2 (θ + φ) = f4Ang2 θ + f4Ang2 φ := funext fun k => by fin_cases k <;> (simp [f4Ang2]; ring)
  have h3 : f4Ang3 (θ + φ) = f4Ang3 θ + f4Ang3 φ := funext fun k => by fin_cases k <;> (simp [f4Ang3]; ring)
  change blockAlbertMat 1 (rot8Mat (f4Ang1 (θ + φ))) (rot8Mat (f4Ang2 (θ + φ))) (rot8Mat (f4Ang3 (θ + φ))) =
    blockAlbertMat 1 _ _ _ * blockAlbertMat 1 _ _ _
  rw [blockAlbertMat_mul, one_mul, h1, h2, h3, rot8Mat_add, rot8Mat_add, rot8Mat_add]
def f4TorusHom : Multiplicative (Fin 4 → ℝ) →* CompactF4 where
  toFun θ := f4Torus (Multiplicative.toAdd θ); map_one' := f4Torus_zero; map_mul' _ _ := f4Torus_add _ _

/-- Exact 26D character of `f4Torus θ`, matching `CompactRootSystemWeyl.f4Char26 θ` and the `SO(8)` half-angle formula. -/
theorem f4Torus_trace26 (θ : Fin 4 → ℝ) :
    (f4ToO26 (f4Torus θ)).1.trace =
      2 + ∑ k : Fin 4, (2 * Real.cos (f4Ang1 θ k) + 2 * Real.cos (f4Ang2 θ k) + 2 * Real.cos (f4Ang3 θ k)) := by
  rw [f4ToO26_trace]; change (blockAlbertMat 1 (rot8Mat (f4Ang1 θ)) (rot8Mat (f4Ang2 θ)) (rot8Mat (f4Ang3 θ))).trace - 1 = _
  rw [blockAlbertMat_trace, Matrix.trace_one, Fintype.card_fin, rot8Mat_trace, rot8Mat_trace, rot8Mat_trace, Fin.sum_univ_four]; norm_num; ring

theorem f4Torus_trace26_eq_f4Char26 (θ : Fin 4 → ℝ) : ((f4ToO26 (f4Torus θ)).1.trace : ℂ) = f4Char26 θ := by
  have hp (a : ℝ) : Complex.exp ((a : ℂ) * Complex.I) + Complex.exp (((-a : ℝ) : ℂ) * Complex.I) = 2 * (Real.cos a : ℂ) := by
    apply Complex.ext
    · simp only [Complex.add_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]; ring
    · simp only [Complex.add_im, Complex.exp_ofReal_mul_I_im, Real.sin_neg, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]; ring
  have htc (m : Fin 4 → ℤ) : torusChar 4 m θ = Complex.exp ((((∑ i : Fin 4, (m i : ℝ) * θ i : ℝ) : ℂ)) * Complex.I) := by
    simp only [torusChar, Fin.prod_univ_four, Fin.sum_univ_four, ← Complex.exp_add]; congr 1; push_cast; ring
  have htc2 (a b c d : ℤ) (r : ℝ) (hr : (a : ℝ) * θ 0 + (b : ℝ) * θ 1 + (c : ℝ) * θ 2 + (d : ℝ) * θ 3 = r) :
      torusChar 4 ![a, b, c, d] θ + torusChar 4 ![-a, -b, -c, -d] θ = 2 * (Real.cos r : ℂ) := by
    rw [htc, htc]; simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_neg]
    rw [hr, show -(a : ℝ) * θ 0 + -(b : ℝ) * θ 1 + -(c : ℝ) * θ 2 + -(d : ℝ) * θ 3 = -r by linarith]; exact hp r
  let L : List (Fin 4 → ℤ) :=
    [![2, -1, -1, -1], ![-2, 1, 1, 1], ![0, 1, 0, 0], ![0, -1, 0, 0], ![0, 0, 1, 0], ![0, 0, -1, 0],
     ![0, 0, 0, 1], ![0, 0, 0, -1], ![1, 0, 0, 0], ![-1, 0, 0, 0], ![1, 0, 0, -1], ![-1, 0, 0, 1],
     ![1, 0, -1, 0], ![-1, 0, 1, 0], ![1, 0, -1, -1], ![-1, 0, 1, 1], ![1, -1, 0, 0], ![-1, 1, 0, 0],
     ![1, -1, 0, -1], ![-1, 1, 0, 1], ![1, -1, -1, 0], ![-1, 1, 1, 0], ![1, -1, -1, -1], ![-1, 1, 1, 1]]
  have hroots : f4ShortRoots = L.toFinset := by decide
  rw [f4Char26, hroots, List.sum_toFinset _ (by decide), f4Torus_trace26, Fin.sum_univ_four]
  simp only [L, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, f4Ang1, f4Ang2, f4Ang3]
  rw [show Real.cos (-θ 0 + θ 1 + θ 2 + θ 3) = Real.cos (θ 0 - θ 1 - θ 2 - θ 3) by rw [← Real.cos_neg]; congr 1; ring,
    show Real.cos (θ 1 - θ 0) = Real.cos (θ 0 - θ 1) by rw [← Real.cos_neg]; congr 1; ring,
    show Real.cos (θ 2 - θ 0) = Real.cos (θ 0 - θ 2) by rw [← Real.cos_neg]; congr 1; ring,
    show Real.cos (θ 3 - θ 0) = Real.cos (θ 0 - θ 3) by rw [← Real.cos_neg]; congr 1; ring, Real.cos_neg]
  have h1 := htc2 2 (-1) (-1) (-1) (2 * θ 0 - θ 1 - θ 2 - θ 3) (by push_cast; ring)
  have h2 := htc2 0 1 0 0 (θ 1) (by push_cast; ring)
  have h3 := htc2 0 0 1 0 (θ 2) (by push_cast; ring)
  have h4 := htc2 0 0 0 1 (θ 3) (by push_cast; ring)
  have h5 := htc2 1 0 0 0 (θ 0) (by push_cast; ring)
  have h6 := htc2 1 0 0 (-1) (θ 0 - θ 3) (by push_cast; ring)
  have h7 := htc2 1 0 (-1) 0 (θ 0 - θ 2) (by push_cast; ring)
  have h8 := htc2 1 0 (-1) (-1) (θ 0 - θ 2 - θ 3) (by push_cast; ring)
  have h9 := htc2 1 (-1) 0 0 (θ 0 - θ 1) (by push_cast; ring)
  have h10 := htc2 1 (-1) 0 (-1) (θ 0 - θ 1 - θ 3) (by push_cast; ring)
  have h11 := htc2 1 (-1) (-1) 0 (θ 0 - θ 1 - θ 2) (by push_cast; ring)
  have h12 := htc2 1 (-1) (-1) (-1) (θ 0 - θ 1 - θ 2 - θ 3) (by push_cast; ring)
  simp only [neg_neg, neg_zero] at h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
  linear_combination -(h1 + h2 + h3 + h4 + h5 + h6 + h7 + h8 + h9 + h10 + h11 + h12)

/-- Change of variables from `SO(8)` angles `ψ` to `F₄` torus angles `θ`, giving `2 + 2 ∑ cos(ψᵢ) + ∑_ε cos(½ ε·ψ)`. -/
def f4SO8ToTorus (ψ : Fin 4 → ℝ) : Fin 4 → ℝ := ![(ψ 0 + ψ 1 + ψ 2 + ψ 3) / 2, ψ 1, ψ 2, ψ 3]
theorem f4Torus_trace26_so8_angles (ψ : Fin 4 → ℝ) :
    (f4ToO26 (f4Torus (f4SO8ToTorus ψ))).1.trace =
      2 + 2 * (∑ i : Fin 4, Real.cos (ψ i)) +
        ∑ ε : Fin 4 → Bool, Real.cos ((∑ i : Fin 4, (if ε i then (1 : ℝ) else -1) * ψ i) / 2) := by
  rw [f4Torus_trace26, Fin.sum_univ_four, Fin.sum_univ_four]
  have hε : ∑ ε : Fin 4 → Bool, Real.cos ((∑ i : Fin 4, (if ε i then (1 : ℝ) else -1) * ψ i) / 2) =
      2 * Real.cos ((ψ 0 + ψ 1 + ψ 2 + ψ 3) / 2) + 2 * Real.cos ((ψ 0 + ψ 1 + ψ 2 - ψ 3) / 2) +
      2 * Real.cos ((ψ 0 + ψ 1 - ψ 2 + ψ 3) / 2) + 2 * Real.cos ((ψ 0 + ψ 1 - ψ 2 - ψ 3) / 2) +
      2 * Real.cos ((ψ 0 - ψ 1 + ψ 2 + ψ 3) / 2) + 2 * Real.cos ((ψ 0 - ψ 1 + ψ 2 - ψ 3) / 2) +
      2 * Real.cos ((ψ 0 - ψ 1 - ψ 2 + ψ 3) / 2) + 2 * Real.cos ((ψ 0 - ψ 1 - ψ 2 - ψ 3) / 2) := by
    have hsplit : (Finset.univ : Finset (Fin 4 → Bool)) =
        Finset.image (fun p : Bool × Bool × Bool × Bool => ![p.1, p.2.1, p.2.2.1, p.2.2.2]) Finset.univ := by
      ext f; simp only [Finset.mem_univ, Finset.mem_image, true_and, true_iff]
      exact ⟨(f 0, f 1, f 2, f 3), funext fun i => by fin_cases i <;> rfl⟩
    rw [hsplit, Finset.sum_image (fun a _ b _ h => Prod.ext (congrFun h 0) (Prod.ext (congrFun h 1) (Prod.ext (congrFun h 2) (congrFun h 3))))]
    simp only [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ↓reduceIte, Bool.false_eq_true]
    have hcn (a : ℝ) : Real.cos (-a) = Real.cos a := Real.cos_neg a
    simp only [show (-1 * ψ 0 + -1 * ψ 1 + -1 * ψ 2 + -1 * ψ 3) / 2 = -((ψ 0 + ψ 1 + ψ 2 + ψ 3) / 2) by ring,
      show (-1 * ψ 0 + -1 * ψ 1 + -1 * ψ 2 + 1 * ψ 3) / 2 = -((ψ 0 + ψ 1 + ψ 2 - ψ 3) / 2) by ring,
      show (-1 * ψ 0 + -1 * ψ 1 + 1 * ψ 2 + -1 * ψ 3) / 2 = -((ψ 0 + ψ 1 - ψ 2 + ψ 3) / 2) by ring,
      show (-1 * ψ 0 + -1 * ψ 1 + 1 * ψ 2 + 1 * ψ 3) / 2 = -((ψ 0 + ψ 1 - ψ 2 - ψ 3) / 2) by ring,
      show (-1 * ψ 0 + 1 * ψ 1 + -1 * ψ 2 + -1 * ψ 3) / 2 = -((ψ 0 - ψ 1 + ψ 2 + ψ 3) / 2) by ring,
      show (-1 * ψ 0 + 1 * ψ 1 + -1 * ψ 2 + 1 * ψ 3) / 2 = -((ψ 0 - ψ 1 + ψ 2 - ψ 3) / 2) by ring,
      show (-1 * ψ 0 + 1 * ψ 1 + 1 * ψ 2 + -1 * ψ 3) / 2 = -((ψ 0 - ψ 1 - ψ 2 + ψ 3) / 2) by ring,
      show (-1 * ψ 0 + 1 * ψ 1 + 1 * ψ 2 + 1 * ψ 3) / 2 = -((ψ 0 - ψ 1 - ψ 2 - ψ 3) / 2) by ring, hcn]
    simp only [one_mul, neg_one_mul, ← sub_eq_add_neg]; ring
  rw [hε]; simp only [f4Ang1, f4Ang2, f4Ang3, f4SO8ToTorus, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  rw [show 2 * ((ψ 0 + ψ 1 + ψ 2 + ψ 3) / 2) - ψ 1 - ψ 2 - ψ 3 = ψ 0 by ring,
    show -((ψ 0 + ψ 1 + ψ 2 + ψ 3) / 2) + ψ 1 + ψ 2 + ψ 3 = -((ψ 0 - ψ 1 - ψ 2 - ψ 3) / 2) by ring,
    show ψ 1 - (ψ 0 + ψ 1 + ψ 2 + ψ 3) / 2 = -((ψ 0 - ψ 1 + ψ 2 + ψ 3) / 2) by ring,
    show ψ 2 - (ψ 0 + ψ 1 + ψ 2 + ψ 3) / 2 = -((ψ 0 + ψ 1 - ψ 2 + ψ 3) / 2) by ring,
    show ψ 3 - (ψ 0 + ψ 1 + ψ 2 + ψ 3) / 2 = -((ψ 0 + ψ 1 + ψ 2 - ψ 3) / 2) by ring,
    show (ψ 0 + ψ 1 + ψ 2 + ψ 3) / 2 - ψ 2 - ψ 3 = (ψ 0 + ψ 1 - ψ 2 - ψ 3) / 2 by ring,
    show (ψ 0 + ψ 1 + ψ 2 + ψ 3) / 2 - ψ 1 - ψ 3 = (ψ 0 - ψ 1 + ψ 2 - ψ 3) / 2 by ring,
    show (ψ 0 + ψ 1 + ψ 2 + ψ 3) / 2 - ψ 1 - ψ 2 = (ψ 0 - ψ 1 - ψ 2 + ψ 3) / 2 by ring,
    Real.cos_neg, Real.cos_neg, Real.cos_neg, Real.cos_neg, Real.cos_neg]; ring

/-! ### 4. Exact Trivial Center `Z(CompactF4) = ⊥`, Non-Vacuity, and Master Summary -/

private lemma s3ToF4_rho_off (u : OctR) :
    (s3ToF4 (Equiv.swap 0 1 * Equiv.swap 1 2)).1.1 *ᵥ albertOff1 u = albertOff2 u ∧
    (s3ToF4 (Equiv.swap 0 1 * Equiv.swap 1 2)).1.1 *ᵥ albertOff2 u = albertOff3 u := by
  constructor <;> (rw [s3ToF4_act]; apply albert_ext; simp only [s3AlbertAct, albertOff1, albertOff2, albertOff3, toAlbert_ofAlbert]; exact Prod.ext rfl rfl)

/-- **Exact Trivial Center of `CompactF4` (`Z(F₄) = {1}`):** every central element is `1`. -/
theorem compactF4_center_trivial (g : CompactF4) (hg : g ∈ Subgroup.center CompactF4) : g = 1 := by
  have hcomm (h : CompactF4) (X : Vec27R) : g.1.1 *ᵥ (h.1.1 *ᵥ X) = h.1.1 *ᵥ (g.1.1 *ᵥ X) := by
    have hc := congrArg (fun f : CompactF4 => f.1.1 *ᵥ X) (Subgroup.mem_center_iff.mp hg h).symm
    change (g.1.1 * h.1.1) *ᵥ X = (h.1.1 * g.1.1) *ᵥ X at hc; rwa [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at hc
  -- 1. Commuting with `σ₁, σ₂` preserves the diagonal block; `S₃` + idempotence + norm fixes `E_k`.
  have hE0_diag : (toAlbert (g.1.1 *ᵥ albertE 0)).2 = (0, 0, 0) := by
    have h1 := congrArg toAlbert (hcomm f4Sigma1 (albertE 0)); have h2 := congrArg toAlbert (hcomm f4Sigma2 (albertE 0))
    rw [show f4Sigma1.1.1 *ᵥ albertE 0 = albertE 0 from albert_ext (by simp [f4Sigma1_act, albertE]), f4Sigma1_act] at h1
    rw [show f4Sigma2.1.1 *ᵥ albertE 0 = albertE 0 from albert_ext (by simp [f4Sigma2_act, albertE]), f4Sigma2_act] at h2
    exact Prod.ext
      (funext fun i => by have := congrFun (congrArg (fun a : AlbertR => a.2.1) h2) i; dsimp only at this; simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢; linarith)
      (Prod.ext
        (funext fun i => by have := congrFun (congrArg (fun a : AlbertR => a.2.2.1) h1) i; dsimp only at this; simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢; linarith)
        (funext fun i => by have := congrFun (congrArg (fun a : AlbertR => a.2.2.2) h1) i; dsimp only at this; simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢; linarith))
  have hfixE0 : g.1.1 *ᵥ albertE 0 = albertE 0 := by
    set d := (toAlbert (g.1.1 *ᵥ albertE 0)).1
    have hgE0 : g.1.1 *ᵥ albertE 0 = ofAlbert (d, 0, 0, 0) := albert_ext <| by rw [toAlbert_ofAlbert]; exact Prod.ext rfl hE0_diag
    have hτ := congrArg (fun X => (toAlbert X).1 1) (hcomm (s3ToF4 (Equiv.swap 1 2)) (albertE 0))
    rw [s3ToF4_albertE, show Equiv.swap (1 : Fin 3) 2 0 = 0 by decide, s3ToF4_act, hgE0] at hτ
    have hd12 : d 1 = d 2 := by simpa [s3AlbertAct, d] using hτ
    have hidem : albertMul (g.1.1 *ᵥ albertE 0) (g.1.1 *ᵥ albertE 0) = g.1.1 *ᵥ albertE 0 := by
      rw [← g.2, show albertMul (albertE 0) (albertE 0) = albertE 0 from albert_ext <|
        Prod.ext (funext fun k => by fin_cases k <;> simp [albertMul, albertE]) (by simp [albertMul, albertE])]
    rw [hgE0] at hidem
    have ha0 := congrArg (fun X => (toAlbert X).1 0) hidem; have ha1 := congrArg (fun X => (toAlbert X).1 1) hidem
    simp only [albertMul, toAlbert_ofAlbert, dotProduct_zero, add_zero, zero_div, Matrix.cons_val_zero, Matrix.cons_val_one] at ha0 ha1
    have hnorm : dotProduct (g.1.1 *ᵥ albertE 0) (g.1.1 *ᵥ albertE 0) = 1 := by
      rw [orth_dot g.1, dotProduct_eq_albert]; simp [albertE, dotProduct, Fin.sum_univ_three]
    rw [hgE0, dotProduct_eq_albert] at hnorm
    simp only [toAlbert_ofAlbert, dotProduct_zero, add_zero] at hnorm
    simp only [dotProduct, Fin.sum_univ_three] at hnorm
    have h01 : d 0 = 0 ∨ d 0 = 1 := by rcases mul_eq_zero.mp (by linarith [ha0] : d 0 * (d 0 - 1) = 0) with h | h <;> [exact Or.inl h; exact Or.inr (by linarith)]
    have h11 : d 1 = 0 ∨ d 1 = 1 := by rcases mul_eq_zero.mp (by linarith [ha1] : d 1 * (d 1 - 1) = 0) with h | h <;> [exact Or.inl h; exact Or.inr (by linarith)]
    have hd_val : d 0 = 1 ∧ d 1 = 0 ∧ d 2 = 0 := by
      rcases h01 with h0 | h0 <;> rcases h11 with h1 | h1
      · exfalso; nlinarith [hd12, hnorm]
      · exfalso; nlinarith [hd12, hnorm]
      · exact ⟨h0, h1, by linarith⟩
      · exfalso; nlinarith [hd12, hnorm]
    rw [hgE0]; exact albert_ext <| Prod.ext (funext fun k => by fin_cases k <;> simp [albertE, hd_val]) (by simp [albertE])
  have hfixE (k : Fin 3) : g.1.1 *ᵥ albertE k = albertE k := by
    have h := hcomm (s3ToF4 (Equiv.swap 0 k)) (albertE 0); rw [s3ToF4_albertE, hfixE0, s3ToF4_albertE] at h; simpa using h
  -- 2. Commuting with `σ₁, σ₂` preserves block 1 (`g1`); commuting with `g2ToF4` + `f4Torus` makes `g1 = c • id`.
  let g1 (u : OctR) : OctR := (toAlbert (g.1.1 *ᵥ albertOff1 u)).2.1
  have hg1_eq (u : OctR) : g.1.1 *ᵥ albertOff1 u = albertOff1 (g1 u) := by
    have h1 := congrArg toAlbert (hcomm f4Sigma1 (albertOff1 u)); have h2 := congrArg toAlbert (hcomm f4Sigma2 (albertOff1 u))
    rw [show f4Sigma1.1.1 *ᵥ albertOff1 u = albertOff1 u from albert_ext (by simp [f4Sigma1_act, albertOff1]), f4Sigma1_act] at h1
    rw [show f4Sigma2.1.1 *ᵥ albertOff1 u = -albertOff1 u from albert_ext (by simp [f4Sigma2_act, toAlbert_neg, albertOff1]),
      Matrix.mulVec_neg, toAlbert_neg, f4Sigma2_act] at h2
    exact albert_ext <| by
      conv_rhs => rw [albertOff1, toAlbert_ofAlbert]
      exact Prod.ext
        (funext fun k => by have := congrFun (congrArg Prod.fst h2) k; dsimp only at this; simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢; linarith)
        (Prod.ext rfl (Prod.ext
          (funext fun i => by have := congrFun (congrArg (fun a : AlbertR => a.2.2.1) h1) i; dsimp only at this; simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢; linarith)
          (funext fun i => by have := congrFun (congrArg (fun a : AlbertR => a.2.2.2) h1) i; dsimp only at this; simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢; linarith)))
  have hg1_dot (u v : OctR) : dotProduct (g1 u) (g1 v) = dotProduct u v := by
    have hd := orth_dot g.1 (albertOff1 u) (albertOff1 v); rw [hg1_eq, hg1_eq, dotProduct_eq_albert, dotProduct_eq_albert] at hd; simpa [albertOff1] using hd
  have hg1_g2 (h : CompactG2) (u : OctR) : g1 (g2OctMat h *ᵥ u) = g2OctMat h *ᵥ g1 u := by
    have hc := congrArg (fun X => (toAlbert X).2.1) (hcomm (g2ToF4 h) (albertOff1 u))
    have hact (w : OctR) : (g2ToF4 h).1.1 *ᵥ albertOff1 w = albertOff1 (g2OctMat h *ᵥ w) := albert_ext (by simp [g2ToF4, albertOff1, toAlbert_blockAlbertMat_mulVec])
    rw [hact, hg1_eq, hg1_eq, hact] at hc; simpa [albertOff1] using hc
  have hg1_one : g1 octOne = (g1 octOne 0) • octOne := by
    let v : Vec7R := octIm (g1 octOne)
    have hv_fix (h : CompactG2) : h.1.1 *ᵥ v = v := by
      have hc := congrArg octIm (hg1_g2 h octOne)
      have hone : g2OctMat h *ᵥ octOne = octOne := octExt (by simp [octRe_g2OctMat]) (by rw [octIm_g2OctMat, show octIm octOne = 0 from funext fun i => by simp [octIm, octOne], Matrix.mulVec_zero])
      rw [hone, octIm_g2OctMat] at hc; exact hc.symm
    have hv0 : v = 0 := by
      by_contra hne
      have hpos : 0 < dotProduct v v := by
        obtain ⟨k, hk⟩ : ∃ k : Fin 7, v k ≠ 0 := by by_contra hall; push Not at hall; exact hne (funext hall)
        exact Finset.sum_pos' (fun i _ => mul_self_nonneg _) ⟨k, Finset.mem_univ k, mul_self_pos.mpr hk⟩
      let r : ℝ := Real.sqrt (dotProduct v v); let u : Vec7R := r⁻¹ • v
      have hu : dotProduct u u = 1 := by
        rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, show r⁻¹ * (r⁻¹ * dotProduct v v) = dotProduct v v / r ^ 2 by ring,
          Real.sq_sqrt (le_of_lt hpos), div_self (ne_of_gt hpos)]
      obtain ⟨h1, hh1⟩ := compactG2_transitive_sphere6 u hu; obtain ⟨h2, hh2⟩ := compactG2_transitive_sphere6 (-u) (by simpa using hu)
      have hact : (h2 * h1⁻¹).1.1 *ᵥ u = -u := by
        change (h2.1.1 * (h1.1⁻¹).1) *ᵥ u = -u
        rw [orth_inv_val h1.1]; conv_lhs => rw [← hh1]
        rw [Matrix.mulVec_mulVec, Matrix.mul_assoc, orth_t_mul h1.1, Matrix.mul_one, hh2]
      have hfu : (h2 * h1⁻¹).1.1 *ᵥ u = u := by change (h2 * h1⁻¹).1.1 *ᵥ (r⁻¹ • v) = r⁻¹ • v; rw [Matrix.mulVec_smul, hv_fix]
      rw [hfu] at hact
      have hu0 : u = 0 := funext fun i => by have := congrFun hact i; simp only [Pi.neg_apply, Pi.zero_apply] at this ⊢; linarith
      rw [hu0, dotProduct_zero] at hu; norm_num at hu
    exact octExt (by simp [octRe, octOne]) (funext fun i => by change v i = (g1 octOne 0 • octOne) i.succ; simp [hv0, octOne])
  set c : ℝ := g1 octOne 0
  have hc_sq : c ^ 2 = 1 := by
    have hd := hg1_dot octOne octOne; rw [hg1_one, smul_dotProduct, dotProduct_smul, show dotProduct octOne octOne = 1 by simp [octOne, dotProduct_single]] at hd; simpa [sq] using hd
  have hg1_im0 (w : Vec7R) : octRe (g1 (mkOct 0 w)) = 0 := by
    have hd := hg1_dot octOne (mkOct 0 w)
    have h1 : octRe octOne = 1 := rfl; have h2 : octIm octOne = 0 := funext fun i => by simp [octIm, octOne]
    have h0 : dotProduct octOne (mkOct 0 w) = 0 := by rw [dotProduct_oct, h1, h2]; simp
    rw [hg1_one, h0, smul_dotProduct, dotProduct_oct] at hd
    simp only [h1, h2, zero_dotProduct, add_zero, one_mul, smul_eq_mul] at hd
    exact (mul_eq_zero.mp hd).resolve_left fun h => by rw [h] at hc_sq; norm_num at hc_sq
  let tG2 : CompactG2 := g2Torus (Real.pi / 2) (Real.pi / 2); set μ : ℝ := octIm (g1 (mkOct 0 e0)) 0
  have hg1_e1 : g1 (mkOct 0 e0) = mkOct 0 (μ • e0) := by
    have ht_fix : tG2.1.1 *ᵥ octIm (g1 (mkOct 0 e0)) = octIm (g1 (mkOct 0 e0)) := by
      have hc := congrArg octIm (hg1_g2 tG2 (mkOct 0 e0))
      have he : g2OctMat tG2 *ᵥ mkOct 0 e0 = mkOct 0 e0 := octExt (by simp [octRe_g2OctMat]) (by rw [octIm_g2OctMat, octIm_mkOct]; exact su3ToG2_fix_e0 _)
      rw [he, octIm_g2OctMat] at hc; exact hc.symm
    have ht_diag : su3TorusDiag (Real.pi / 2) (Real.pi / 2) = ![Complex.I, Complex.I, -1] := funext fun k => by
      fin_cases k
      · simp [su3TorusDiag, Complex.exp_mul_I]
      · simp [su3TorusDiag, Complex.exp_mul_I]
      · change Complex.exp (-(((Real.pi / 2 + Real.pi / 2 : ℝ) : ℂ) * Complex.I)) = -1
        rw [show -(((Real.pi / 2 + Real.pi / 2 : ℝ) : ℂ) * Complex.I) = -(Real.pi * Complex.I) by push_cast; ring, Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
    refine octExt (hg1_im0 e0) ?_
    have hrc := congrArg toRC3 ht_fix; change toRC3 (su3ToG2Mat (su3Torus (Real.pi / 2) (Real.pi / 2)).1 *ᵥ octIm (g1 (mkOct 0 e0))) = toRC3 _ at hrc
    rw [toRC3_su3ToG2Mat_mulVec] at hrc; have h2 := congrArg Prod.snd hrc
    have hz : (toRC3 (octIm (g1 (mkOct 0 e0)))).2 = 0 := funext fun k => by
      have hk := congrFun h2 k; simp only [su3Torus, ht_diag, Matrix.mulVec_diagonal] at hk
      fin_cases k <;> (have hr := congrArg Complex.re hk; have hi := congrArg Complex.im hk; exact Complex.ext (by simp at hr hi ⊢; linarith) (by simp at hr hi ⊢; linarith))
    rw [octIm_mkOct, ← ofRC3_toRC3 (octIm (g1 (mkOct 0 e0))), show toRC3 (octIm (g1 (mkOct 0 e0))) = (μ, 0) from Prod.ext rfl hz]
    funext k; fin_cases k <;> simp [ofRC3, e0, basis7]
  have hg1_im_unit (v : Vec7R) (hv : dotProduct v v = 1) : g1 (mkOct 0 v) = mkOct 0 (μ • v) := by
    obtain ⟨h, hh⟩ := compactG2_transitive_sphere6 v hv; have hc := hg1_g2 h (mkOct 0 e0)
    rw [show g2OctMat h *ᵥ mkOct 0 e0 = mkOct 0 v from octExt (by simp [octRe_g2OctMat]) (by simp only [octIm_g2OctMat, octIm_mkOct, hh]),
      hg1_e1, show g2OctMat h *ᵥ mkOct 0 (μ • e0) = mkOct 0 (μ • v) from octExt (by simp [octRe_g2OctMat]) (by simp only [octIm_g2OctMat, octIm_mkOct, Matrix.mulVec_smul, hh])] at hc; exact hc
  have hc_eq_μ : c = μ := by
    let tF4 : CompactF4 := f4Torus ![Real.pi / 4, 0, 0, 0]
    have hR0 : rot8Mat (f4Ang1 ![Real.pi / 4, 0, 0, 0]) *ᵥ octOne = mkOct 0 e0 := toC4_injective <| by
      rw [toC4_rot8Mat_mulVec]; funext k; fin_cases k
      · apply Complex.ext <;> simp [f4Ang1, toC4, octOne, mkOct, e0, basis7, show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Complex.exp_mul_I]
      · apply Complex.ext <;> (simp [toC4, octOne, mkOct, e0, basis7]; rfl)
      · apply Complex.ext <;> (simp [toC4, octOne, mkOct, e0, basis7]; rfl)
      · apply Complex.ext <;> (simp [toC4, octOne, mkOct, e0, basis7]; rfl)
    have hc := congrArg (fun X => (toAlbert X).2.1 1) (hcomm tF4 (albertOff1 octOne))
    have ht1 (u : OctR) : tF4.1.1 *ᵥ albertOff1 u = albertOff1 (rot8Mat (f4Ang1 ![Real.pi / 4, 0, 0, 0]) *ᵥ u) :=
      albert_ext (by simp [tF4, f4Torus, albertOff1, toAlbert_blockAlbertMat_mulVec])
    rw [ht1, hR0, hg1_eq, hg1_eq, hg1_e1, hg1_one, ht1, Matrix.mulVec_smul, hR0] at hc
    simpa [albertOff1, mkOct, e0, basis7] using hc.symm
  -- 3. `S₃` propagates `c` to all three blocks; `off1(1) ∘ off2(1) = (√2/4) off3(1)` forces `c = 1`.
  have hg_off1 (i : Fin 8) : g.1.1 *ᵥ albertOff1 (Pi.single i 1) = c • albertOff1 (Pi.single i 1) := by
    have hb : g1 (Pi.single i 1) = c • Pi.single i 1 := Fin.cases hg1_one (fun k => by
      have hk : Pi.single k.succ (1 : ℝ) = mkOct 0 (basis7 k) := octExt (by rw [octRe_mkOct]; simp [octRe])
        (by rw [octIm_mkOct]; funext j; simp [octIm, basis7, Pi.single_apply])
      rw [hk, hg1_im_unit (basis7 k) (by simp [basis7, dotProduct_single]), ← hc_eq_μ]
      exact octExt (by rw [octRe_smul, octRe_mkOct, octRe_mkOct]; ring) (by rw [octIm_smul, octIm_mkOct, octIm_mkOct])) i
    rw [hg1_eq, hb]; exact albert_ext (by simp [albertOff1, toAlbert_smul])
  let ρ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hg_off2 (i : Fin 8) : g.1.1 *ᵥ albertOff2 (Pi.single i 1) = c • albertOff2 (Pi.single i 1) := by
    have hc := hcomm (s3ToF4 ρ) (albertOff1 (Pi.single i 1))
    rw [(s3ToF4_rho_off _).1, hg_off1, Matrix.mulVec_smul, (s3ToF4_rho_off _).1] at hc; exact hc
  have hg_off3 (i : Fin 8) : g.1.1 *ᵥ albertOff3 (Pi.single i 1) = c • albertOff3 (Pi.single i 1) := by
    have hc := hcomm (s3ToF4 ρ) (albertOff2 (Pi.single i 1))
    rw [(s3ToF4_rho_off _).2, hg_off2, Matrix.mulVec_smul, (s3ToF4_rho_off _).2] at hc; exact hc
  have hc_one : c = 1 := by
    have h1c : octConjR octOne = octOne := octExt rfl (by simp only [octConjR, octIm_mkOct]; funext i; simp [octIm, octOne])
    have hmul : albertMul (albertOff1 octOne) (albertOff2 octOne) = albertScale • albertOff3 octOne := albert_ext <| by
      simp only [albertMul, albertOff1, albertOff2, albertOff3, toAlbert_ofAlbert, toAlbert_smul]
      exact Prod.ext (funext fun k => by fin_cases k <;> simp) (Prod.ext (by simp) (Prod.ext (by simp) (by simp [octMulR_one_left, h1c])))
    have h := g.2 (albertOff1 octOne) (albertOff2 octOne)
    rw [hmul, Matrix.mulVec_smul, show octOne = Pi.single 0 1 from rfl, hg_off1 0, hg_off2 0, hg_off3 0] at h
    have hbil : albertMul (c • albertOff1 (Pi.single 0 1)) (c • albertOff2 (Pi.single 0 1)) = (c * c * albertScale) • albertOff3 (Pi.single 0 1) := albert_ext <| by
      simp only [albertMul, albertOff1, albertOff2, albertOff3, toAlbert_smul, toAlbert_ofAlbert, smul_zero]
      refine Prod.ext (funext fun k => by fin_cases k <;> simp) (Prod.ext (by simp) (Prod.ext (by simp) ?_))
      have ho : (Pi.single (0 : Fin 8) (1 : ℝ)) = octOne := rfl
      simp only [zero_add, add_zero, octMulR_zero_left, octConjR_zero, ho,
        octMulR_smul_left, octMulR_smul_right, octMulR_one_left, octConjR_smul, smul_smul, h1c]; congr 1; ring
    rw [hbil] at h; have h0 := congrArg (fun X => (toAlbert X).2.2.2 0) h
    simp only [toAlbert_smul, albertOff3, toAlbert_ofAlbert, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one] at h0
    have hsc : albertScale ≠ 0 := by unfold albertScale; positivity
    have hcc : c * c = c := mul_right_cancel₀ hsc (by linarith); nlinarith [hc_sq, hcc]
  refine Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun idx => ?_
  change g.1.1 *ᵥ Pi.single idx 1 = (1 : Mat27R) *ᵥ Pi.single idx 1; rw [Matrix.one_mulVec]
  have hsingle (s : Fin 3 ⊕ (Fin 8 ⊕ (Fin 8 ⊕ Fin 8))) : g.1.1 *ᵥ Pi.single (albertEquiv s) (1 : ℝ) = Pi.single (albertEquiv s) 1 := by
    rcases s with k | i | i | i
    · have he : Pi.single (albertEquiv (Sum.inl k)) (1 : ℝ) = albertE k := albert_ext <| by
        rw [albertE, toAlbert_ofAlbert]
        exact Prod.ext (funext fun _ => by simp [toAlbert, Pi.single_apply]) (Prod.ext (funext fun _ => by simp [toAlbert, Pi.single_apply]) (Prod.ext (funext fun _ => by simp [toAlbert, Pi.single_apply]) (funext fun _ => by simp [toAlbert, Pi.single_apply])))
      rw [he, hfixE k]
    · have he : Pi.single (albertEquiv (Sum.inr (Sum.inl i))) (1 : ℝ) = albertOff1 (Pi.single i 1) := albert_ext <| by
        rw [albertOff1, toAlbert_ofAlbert]
        exact Prod.ext (funext fun _ => by simp [toAlbert, Pi.single_apply]) (Prod.ext (funext fun _ => by simp [toAlbert, Pi.single_apply]) (Prod.ext (funext fun _ => by simp [toAlbert, Pi.single_apply]) (funext fun _ => by simp [toAlbert, Pi.single_apply])))
      rw [he, hg_off1 i, hc_one, one_smul]
    · have he : Pi.single (albertEquiv (Sum.inr (Sum.inr (Sum.inl i)))) (1 : ℝ) = albertOff2 (Pi.single i 1) := albert_ext <| by
        rw [albertOff2, toAlbert_ofAlbert]
        exact Prod.ext (funext fun _ => by simp [toAlbert, Pi.single_apply]) (Prod.ext (funext fun _ => by simp [toAlbert, Pi.single_apply]) (Prod.ext (funext fun _ => by simp [toAlbert, Pi.single_apply]) (funext fun _ => by simp [toAlbert, Pi.single_apply])))
      rw [he, hg_off2 i, hc_one, one_smul]
    · have he : Pi.single (albertEquiv (Sum.inr (Sum.inr (Sum.inr i)))) (1 : ℝ) = albertOff3 (Pi.single i 1) := albert_ext <| by
        rw [albertOff3, toAlbert_ofAlbert]
        exact Prod.ext (funext fun _ => by simp [toAlbert, Pi.single_apply]) (Prod.ext (funext fun _ => by simp [toAlbert, Pi.single_apply]) (Prod.ext (funext fun _ => by simp [toAlbert, Pi.single_apply]) (funext fun _ => by simp [toAlbert, Pi.single_apply])))
      rw [he, hg_off3 i, hc_one, one_smul]
  simpa using hsingle (albertEquiv.symm idx)

theorem compactF4_center_eq_bot : Subgroup.center CompactF4 = ⊥ :=
  eq_bot_iff.mpr fun g hg => Subgroup.mem_bot.mpr (compactF4_center_trivial g hg)

/-- Concrete non-vacuity witnesses: nontrivial torus and `G₂` embeddings, non-central `G₂` image, and non-Abelianness. -/
theorem compactF4_nonvacuity :
    f4Torus ![Real.pi, 0, 0, 0] ≠ 1 ∧ g2ToF4 (g2Torus (Real.pi / 2) (Real.pi / 2)) ≠ 1 ∧
    g2ToF4 (g2Torus (Real.pi / 2) (Real.pi / 2)) ∉ Subgroup.center CompactF4 ∧ ∃ g h : CompactF4, g * h ≠ h * g := by
  have ht_ne : f4Torus ![Real.pi, 0, 0, 0] ≠ 1 := fun h => by
    have htr := congrArg (fun f : CompactF4 => (f4ToO26 f).1.trace) h; rw [f4Torus_trace26, map_one] at htr
    have h1 : (1 : Matrix.orthogonalGroup (Fin 26) ℝ).1.trace = 26 := by simp [Matrix.trace, Matrix.diag_apply]
    rw [h1, Fin.sum_univ_four] at htr; simp [f4Ang1, f4Ang2, f4Ang3, Real.cos_two_pi, Real.cos_pi, Real.cos_neg] at htr; norm_num at htr
  have hg2_ne : g2ToF4 (g2Torus (Real.pi / 2) (Real.pi / 2)) ≠ 1 := fun h =>
    compactG2_nonvacuity.1 (g2ToF4_injective (h.trans (map_one g2ToF4).symm))
  refine ⟨ht_ne, hg2_ne, fun hc => hg2_ne (compactF4_center_trivial _ hc), s3ToF4 (Equiv.swap 0 1 * Equiv.swap 1 2), f4Sigma1, fun h => ?_⟩
  let ρ : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have he := congrArg (fun f : CompactF4 => (toAlbert (f.1.1 *ᵥ albertOff1 octOne)).2.2.1 0) h
  change (toAlbert (((s3ToF4 ρ).1.1 * f4Sigma1.1.1) *ᵥ albertOff1 octOne)).2.2.1 0 =
    (toAlbert ((f4Sigma1.1.1 * (s3ToF4 ρ).1.1) *ᵥ albertOff1 octOne)).2.2.1 0 at he
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at he
  have hs1 : f4Sigma1.1.1 *ᵥ albertOff1 octOne = albertOff1 octOne := albert_ext (by simp [f4Sigma1_act, albertOff1])
  rw [hs1, (s3ToF4_rho_off octOne).1, f4Sigma1_act] at he; simp [albertOff2, octOne] at he; norm_num at he

/-- Master summary theorem for the compact exceptional Lie group `CompactF4 = Aut(J₃(𝕆)) ⊂ O(26)`. -/
theorem compact_f4_jordan_group_master :
    (∀ X Y Z : Vec27R, albertMul X Y = albertMul Y X ∧ albertMul albertOne X = X ∧
      albertTrace (albertMul X Y) = dotProduct X Y ∧ dotProduct (albertMul X Y) Z = dotProduct X (albertMul Y Z)) ∧
    (IsClosed (CompactF4 : Set (Matrix.orthogonalGroup (Fin 27) ℝ)) ∧
      Function.Injective f4ToO26 ∧ (∀ g : CompactF4, (f4ToO26 g).1.trace = g.1.1.trace - 1) ∧
      Measure.IsHaarMeasure f4HaarMeasure ∧ Measure.IsMulRightInvariant f4HaarMeasure ∧ IsProbabilityMeasure f4HaarMeasure ∧
      (∀ (μ : Measure CompactF4) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ], μ = f4HaarMeasure)) ∧
    (Function.Injective g2ToF4 ∧ Function.Injective s3ToF4 ∧
      (∀ θ : Fin 4 → ℝ, ((f4ToO26 (f4Torus θ)).1.trace : ℂ) = f4Char26 θ) ∧
      (∀ ψ : Fin 4 → ℝ, (f4ToO26 (f4Torus (f4SO8ToTorus ψ))).1.trace =
        2 + 2 * (∑ i : Fin 4, Real.cos (ψ i)) + ∑ ε : Fin 4 → Bool, Real.cos ((∑ i : Fin 4, (if ε i then (1 : ℝ) else -1) * ψ i) / 2))) ∧
    (Subgroup.center CompactF4 = ⊥ ∧ (∃ g h : CompactF4, g * h ≠ h * g)) :=
  ⟨fun X Y Z => ⟨albertMul_comm X Y, albertMul_one_left X, albertTrace_mul_eq_dot X Y, albert_trace_assoc X Y Z⟩,
   ⟨isClosed_compactF4, f4ToO26_injective, f4ToO26_trace, f4HaarMeasure_isHaarMeasure,
     f4HaarMeasure_isMulRightInvariant, f4HaarMeasure_isProbability, fun μ _ _ => f4HaarMeasure_unique μ⟩,
   ⟨g2ToF4_injective, s3ToF4_injective, f4Torus_trace26_eq_f4Char26, f4Torus_trace26_so8_angles⟩,
   ⟨compactF4_center_eq_bot, compactF4_nonvacuity.2.2.2⟩⟩

end
end EverythingIsALie.CompactLie.F4Group
