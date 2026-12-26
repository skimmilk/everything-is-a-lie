/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.TangentialStructure

/-!
# Ambient `SO(N)`-Equivariant Tangential Structures and Planar Rotations

This module defines the ambient `SO(N)`-equivariant framework on real tangential structures
`θ : TangentialStructure k N`:

1. Continuous conjugation action of `SO(N)` on `Grassmannian k N` (`A • P = A * P * Aᵀ`), left
   multiplication `stiefelLeftMul` on `Stiefel k N` commuting with the right `SO(k)` action, and
   the induced continuous `SO(N)` action on `OrientedGrassmannian k N`.
2. `SOEquivariantStructure θ`, bundled `EquivTangentialStructure k N`, and
   `SOEquivariantTangentialHom`, instantiated immediately for `unorientedStructure k N` (`O`) and
   `orientedStructure k N` (`SO`) along with `orientedToUnorientedEquiv`.
3. Planar rotation matrices `planarRot i j hij α ∈ SO(N)`, their continuity and group properties,
   and invariance of Grassmannian planes orthogonal to `e_i` and `e_j`.
-/

noncomputable section

open Set Function Filter Topology Matrix
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.Tangential

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Continuous `SO(N)` Actions on `Grassmannian k N` and `OrientedGrassmannian k N` -/

/-- Conjugation action of `SO(N)` on `Grassmannian k N`: `A • P = A * P * Aᵀ`. -/
instance instMulActionSOGrassmannian (k N : ℕ) :
    MulAction (Matrix.specialOrthogonalGroup (Fin N) ℝ) (Grassmannian k N) where
  smul A P := ⟨A.1 * P.1 * A.1ᵀ, ⟨by
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, P.2.1, Matrix.mul_assoc],
    by
      have hAA : A.1ᵀ * A.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp A.2.1
      calc (A.1 * P.1 * A.1ᵀ) * (A.1 * P.1 * A.1ᵀ)
          = A.1 * P.1 * (A.1ᵀ * A.1) * P.1 * A.1ᵀ := by simp only [Matrix.mul_assoc]
        _ = A.1 * (P.1 * P.1) * A.1ᵀ := by rw [hAA, Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = A.1 * P.1 * A.1ᵀ := by rw [P.2.2.1],
    by
      have hAA : A.1ᵀ * A.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp A.2.1
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hAA, Matrix.one_mul, P.2.2.2]⟩⟩
  one_smul P := Subtype.ext (by
    change (1 : Matrix (Fin N) (Fin N) ℝ) * P.1 * (1 : Matrix (Fin N) (Fin N) ℝ)ᵀ = P.1; simp)
  mul_smul A B P := Subtype.ext (by
    change (A.1 * B.1) * P.1 * (A.1 * B.1)ᵀ = A.1 * (B.1 * P.1 * B.1ᵀ) * A.1ᵀ
    simp only [Matrix.transpose_mul, Matrix.mul_assoc])

instance instContinuousSMulSOGrassmannian (k N : ℕ) :
    ContinuousSMul (Matrix.specialOrthogonalGroup (Fin N) ℝ) (Grassmannian k N) where
  continuous_smul :=
    (((continuous_subtype_val.comp continuous_fst).matrix_mul
      (continuous_grassmannian_val.comp continuous_snd)).matrix_mul
      (continuous_subtype_val.comp continuous_fst).matrix_transpose).subtype_mk _

@[simp] lemma so_smul_grassmannian_val {k N : ℕ} (A : Matrix.specialOrthogonalGroup (Fin N) ℝ)
    (P : Grassmannian k N) : (A • P).1 = A.1 * P.1 * A.1ᵀ := rfl

/-- Left multiplication of `SO(N)` on `Stiefel k N`, commuting with the right `SO(k)` action. -/
def stiefelLeftMul {k N : ℕ} (A : Matrix.specialOrthogonalGroup (Fin N) ℝ) (F : Stiefel k N) :
    Stiefel k N :=
  ⟨A.1 * F.1, by
    have hAA : A.1ᵀ * A.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp A.2.1
    calc (A.1 * F.1)ᵀ * (A.1 * F.1) = F.1ᵀ * (A.1ᵀ * A.1) * F.1 := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
      _ = 1 := by rw [hAA, Matrix.mul_one, F.2]⟩

lemma stiefelLeftMul_comm_right {k N : ℕ} (A : Matrix.specialOrthogonalGroup (Fin N) ℝ)
    (B : Matrix.specialOrthogonalGroup (Fin k) ℝ) (F : Stiefel k N) :
    stiefelLeftMul A (B • F) = B • stiefelLeftMul A F :=
  Subtype.ext (Matrix.mul_assoc A.1 F.1 B.1ᵀ).symm

lemma stiefelToGr_leftMul {k N : ℕ} (A : Matrix.specialOrthogonalGroup (Fin N) ℝ) (F : Stiefel k N) :
    stiefelToGr (stiefelLeftMul A F) = A • stiefelToGr F :=
  Subtype.ext (by
    change (A.1 * F.1) * (A.1 * F.1)ᵀ = A.1 * (F.1 * F.1ᵀ) * A.1ᵀ
    simp only [Matrix.transpose_mul, Matrix.mul_assoc])

lemma continuous_stiefelLeftMul (k N : ℕ) :
    Continuous (fun p : Matrix.specialOrthogonalGroup (Fin N) ℝ × Stiefel k N =>
      stiefelLeftMul p.1 p.2) :=
  ((continuous_subtype_val.comp continuous_fst).matrix_mul
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _

/-- Induced continuous `SO(N)` action on `OrientedGrassmannian k N = Stiefel k N / SO(k)`. -/
instance instMulActionSOOrientedGrassmannian (k N : ℕ) :
    MulAction (Matrix.specialOrthogonalGroup (Fin N) ℝ) (OrientedGrassmannian k N) where
  smul A := Quotient.map' (stiefelLeftMul A) fun _ _ ⟨B, hB⟩ =>
    ⟨B, by
      change B • stiefelLeftMul A _ = stiefelLeftMul A _
      rw [← stiefelLeftMul_comm_right]
      exact congrArg (stiefelLeftMul A) hB⟩
  one_smul q := Quotient.inductionOn' q fun F =>
    congrArg (Quotient.mk _) (Subtype.ext (Matrix.one_mul F.1))
  mul_smul A B q := Quotient.inductionOn' q fun F =>
    congrArg (Quotient.mk _) (Subtype.ext (Matrix.mul_assoc A.1 B.1 F.1))

instance instContinuousSMulSOOrientedGrassmannian (k N : ℕ) :
    ContinuousSMul (Matrix.specialOrthogonalGroup (Fin N) ℝ) (OrientedGrassmannian k N) where
  continuous_smul := by
    let π : Matrix.specialOrthogonalGroup (Fin N) ℝ × Stiefel k N →
        Matrix.specialOrthogonalGroup (Fin N) ℝ × OrientedGrassmannian k N :=
      Prod.map id (Quotient.mk _)
    have hπ_cont : Continuous π := continuous_id.prodMap continuous_quotient_mk'
    have hπ_surj : Surjective π := Function.surjective_id.prodMap Quotient.mk_surjective
    have hπ_quot : Topology.IsQuotientMap π := hπ_cont.isClosedMap.isQuotientMap hπ_cont hπ_surj
    rw [hπ_quot.continuous_iff]
    exact continuous_quotient_mk'.comp (continuous_stiefelLeftMul k N)

/-! ### 2. `SOEquivariantStructure` and Instances for `O` and `SO` -/

/-- An ambient `SO(N)`-equivariant tangential structure: a continuous `SO(N)` action on `θ.B`
lifting the conjugation action on `Grassmannian k N`. -/
class SOEquivariantStructure {k N : ℕ} (θ : TangentialStructure k N) where
  act : Matrix.specialOrthogonalGroup (Fin N) ℝ → θ.B → θ.B
  one_act : ∀ b : θ.B, act 1 b = b
  mul_act : ∀ (A B : Matrix.specialOrthogonalGroup (Fin N) ℝ) (b : θ.B),
    act (A * B) b = act A (act B b)
  continuous_act : Continuous (fun p : Matrix.specialOrthogonalGroup (Fin N) ℝ × θ.B => act p.1 p.2)
  map_act : ∀ (A : Matrix.specialOrthogonalGroup (Fin N) ℝ) (b : θ.B),
    θ.map (act A b) = A • θ.map b

/-- Bundled `SO(N)`-equivariant tangential structure. -/
structure EquivTangentialStructure (k N : ℕ) extends TangentialStructure k N where
  [soEquiv : SOEquivariantStructure toTangentialStructure]

attribute [instance] EquivTangentialStructure.soEquiv

/-- An `SO(N)`-equivariant morphism between `SO(N)`-equivariant tangential structures. -/
structure SOEquivariantTangentialHom {k N : ℕ} {θ₁ θ₂ : TangentialStructure k N}
    [SOEquivariantStructure θ₁] [SOEquivariantStructure θ₂]
    extends TangentialHom θ₁ θ₂ where
  act_compat : ∀ (A : Matrix.specialOrthogonalGroup (Fin N) ℝ) (b : θ₁.B),
    toFun (SOEquivariantStructure.act A b) = SOEquivariantStructure.act A (toFun b)

instance instSOEquivariantUnoriented (k N : ℕ) :
    SOEquivariantStructure (unorientedStructure k N) where
  act := fun A (P : Grassmannian k N) => A • P
  one_act := fun (P : Grassmannian k N) => one_smul _ P
  mul_act := fun A B (P : Grassmannian k N) => mul_smul A B P
  continuous_act := continuous_smul (M := Matrix.specialOrthogonalGroup (Fin N) ℝ) (X := Grassmannian k N)
  map_act _ _ := rfl

instance instSOEquivariantOriented (k N : ℕ) :
    SOEquivariantStructure (orientedStructure k N) where
  act := fun A (q : OrientedGrassmannian k N) => A • q
  one_act := fun (q : OrientedGrassmannian k N) => one_smul _ q
  mul_act := fun A B (q : OrientedGrassmannian k N) => mul_smul A B q
  continuous_act :=
    continuous_smul (M := Matrix.specialOrthogonalGroup (Fin N) ℝ) (X := OrientedGrassmannian k N)
  map_act := fun A (q : OrientedGrassmannian k N) =>
    Quotient.inductionOn' q fun F => stiefelToGr_leftMul A F

/-- The forgetful morphism `SO → O` is `SO(N)`-equivariant. -/
def orientedToUnorientedEquiv (k N : ℕ) :
    SOEquivariantTangentialHom (θ₁ := orientedStructure k N) (θ₂ := unorientedStructure k N) where
  toTangentialHom := orientedToUnoriented k N
  act_compat := fun A (q : OrientedGrassmannian k N) =>
    Quotient.inductionOn' q fun F => stiefelToGr_leftMul A F

/-! ### 3. Planar Rotations `planarRot i j hij α ∈ SO(N)` -/

/-- Planar rotation matrix by angle `α` in the `(e_i, e_j)`-plane (`i ≠ j`). -/
def planarRotMat {N : ℕ} (i j : Fin N) (α : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  fun a b =>
    if a = i ∧ b = i then Real.cos α
    else if a = i ∧ b = j then -Real.sin α
    else if a = j ∧ b = i then Real.sin α
    else if a = j ∧ b = j then Real.cos α
    else if a = b then 1
    else 0

lemma planarRotMat_zero {N : ℕ} (i j : Fin N) (hij : i ≠ j) : planarRotMat i j 0 = 1 := by
  ext a b
  by_cases hai : a = i <;> by_cases haj : a = j <;> by_cases hbi : b = i <;> by_cases hbj : b = j <;>
    simp [planarRotMat, Matrix.one_apply, hai, haj, hbi, hbj, hij, hij.symm]

lemma planarRotMat_transpose {N : ℕ} (i j : Fin N) (hij : i ≠ j) (α : ℝ) :
    (planarRotMat i j α)ᵀ = planarRotMat i j (-α) := by
  ext a b
  by_cases hai : a = i
  · subst hai
    by_cases hbi : b = a
    · subst hbi; simp [planarRotMat, Real.cos_neg]
    · by_cases hbj : b = j
      · subst hbj; simp [planarRotMat, hij, hij.symm, Real.sin_neg]
      · simp [planarRotMat, hij, hbi, hbj, Ne.symm hbi]
  · by_cases haj : a = j
    · subst haj
      by_cases hbi : b = i
      · subst hbi; simp [planarRotMat, hij, hij.symm, Real.sin_neg]
      · by_cases hbj : b = a
        · subst hbj; simp [planarRotMat, hij.symm, Real.cos_neg]
        · simp [planarRotMat, hij.symm, hbi, hbj, Ne.symm hbj]
    · by_cases hbi : b = i
      · subst hbi; simp [planarRotMat, hai, haj, Ne.symm hai]
      · by_cases hbj : b = j
        · subst hbj; simp [planarRotMat, hai, haj, Ne.symm haj]
        · simp [planarRotMat, hai, haj, hbi, hbj, eq_comm]

lemma planarRotMat_mul {N : ℕ} (i j : Fin N) (hij : i ≠ j) (α β : ℝ) :
    planarRotMat i j α * planarRotMat i j β = planarRotMat i j (α + β) := by
  ext a b
  rw [Matrix.mul_apply]
  have hsplit : ∀ f : Fin N → ℝ,
      ∑ r : Fin N, f r = f i + f j + ∑ r ∈ (Finset.univ.erase j).erase i, f r := fun f => by
    have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ hi]; ring
  rw [hsplit]
  by_cases hai : a = i
  · subst hai
    have hrest : ∑ r ∈ (Finset.univ.erase j).erase a,
        planarRotMat a j α a r * planarRotMat a j β r b = 0 :=
      Finset.sum_eq_zero fun r hr => by
        have hri : r ≠ a := (Finset.mem_erase.mp hr).1
        have hrj : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [planarRotMat, hri, hrj, Ne.symm hri]
    rw [hrest, add_zero]
    by_cases hbi : b = a
    · subst hbi; simp [planarRotMat, hij, hij.symm, Real.cos_add]; ring
    · by_cases hbj : b = j
      · subst hbj; simp [planarRotMat, hij.symm, Real.sin_add]
      · simp [planarRotMat, hij, hij.symm, hbi, hbj, Ne.symm hbi, Ne.symm hbj]
  · by_cases haj : a = j
    · subst haj
      have hrest : ∑ r ∈ (Finset.univ.erase a).erase i,
          planarRotMat i a α a r * planarRotMat i a β r b = 0 :=
        Finset.sum_eq_zero fun r hr => by
          have hri : r ≠ i := (Finset.mem_erase.mp hr).1
          have hrj : r ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          simp [planarRotMat, hri, hrj, hij.symm, Ne.symm hrj]
      rw [hrest, add_zero]
      by_cases hbi : b = i
      · subst hbi; simp [planarRotMat, hij, hij.symm, Real.sin_add]
      · by_cases hbj : b = a
        · subst hbj; simp [planarRotMat, hij.symm, Real.cos_add]; ring
        · simp [planarRotMat, hij, hij.symm, hbi, hbj, Ne.symm hbi, Ne.symm hbj]
    · have ha_mem : a ∈ (Finset.univ.erase j).erase i :=
        Finset.mem_erase.mpr ⟨hai, Finset.mem_erase.mpr ⟨haj, Finset.mem_univ a⟩⟩
      have hsum : ∑ r ∈ (Finset.univ.erase j).erase i,
          planarRotMat i j α a r * planarRotMat i j β r b =
          planarRotMat i j α a a * planarRotMat i j β a b :=
        Finset.sum_eq_single a (fun r _ hra => by simp [planarRotMat, hai, haj, hra.symm])
          (fun h => absurd ha_mem h)
      rw [hsum]; simp [planarRotMat, hai, haj]

lemma continuous_planarRotMat {N : ℕ} (i j : Fin N) :
    Continuous (planarRotMat i j) :=
  continuous_pi fun a => continuous_pi fun b => by
    unfold planarRotMat
    split_ifs <;> first | exact Real.continuous_cos | exact Real.continuous_sin | exact Real.continuous_sin.neg | exact continuous_const

/-- Planar rotation `planarRot i j hij α ∈ SO(N)`. -/
def planarRot {N : ℕ} (i j : Fin N) (hij : i ≠ j) (α : ℝ) :
    Matrix.specialOrthogonalGroup (Fin N) ℝ :=
  ⟨planarRotMat i j α, by
    have horth : ∀ β : ℝ, planarRotMat i j β ∈ Matrix.orthogonalGroup (Fin N) ℝ := fun β =>
      (Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).mpr (by
        rw [planarRotMat_transpose i j hij, planarRotMat_mul i j hij, add_neg_cancel,
          planarRotMat_zero i j hij])
    refine ⟨horth α, ?_⟩
    let d : ℝ → ℝ := fun β => (planarRotMat i j β).det
    have hd_cont : Continuous d := (continuous_planarRotMat i j).matrix_det
    have hd_sq : ∀ β, d β = 1 ∨ d β = -1 := fun β => by
      have h1 : (d β) ^ 2 = 1 := by
        have hmul := congrArg Matrix.det ((Matrix.mem_orthogonalGroup_iff (Fin N) ℝ).mp (horth β))
        rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hmul; linarith [sq (d β)]
      exact sq_eq_one_iff.mp h1
    have hclopen : IsClopen (d ⁻¹' {1}) := by
      refine ⟨isClosed_singleton.preimage hd_cont, ?_⟩
      have heq : d ⁻¹' {1} = d ⁻¹' Set.Ioi (0 : ℝ) := by
        ext β; rcases hd_sq β with h | h
        · simp [h]
        · simp [h]; norm_num
      rw [heq]; exact isOpen_Ioi.preimage hd_cont
    have h0 : (0 : ℝ) ∈ d ⁻¹' {1} := by simp [d, planarRotMat_zero i j hij]
    have hall : d ⁻¹' {1} = Set.univ := hclopen.eq_univ ⟨0, h0⟩
    have hα : α ∈ d ⁻¹' {1} := by rw [hall]; trivial
    exact hα⟩

lemma continuous_planarRot {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    Continuous (planarRot i j hij) :=
  (continuous_planarRotMat i j).subtype_mk _

lemma planarRot_zero {N : ℕ} (i j : Fin N) (hij : i ≠ j) :
    planarRot i j hij 0 = 1 := Subtype.ext (planarRotMat_zero i j hij)

lemma planarRot_add {N : ℕ} (i j : Fin N) (hij : i ≠ j) (α β : ℝ) :
    planarRot i j hij (α + β) = planarRot i j hij α * planarRot i j hij β :=
  Subtype.ext (planarRotMat_mul i j hij α β).symm

lemma planarRotMat_mulVec {N : ℕ} (i j : Fin N) (hij : i ≠ j) (α : ℝ)
    (v : EuclideanSpace ℝ (Fin N)) (a : Fin N) :
    (planarRotMat i j α *ᵥ v) a =
      if a = i then Real.cos α * v i - Real.sin α * v j
      else if a = j then Real.sin α * v i + Real.cos α * v j
      else v a := by
  rw [Matrix.mulVec, dotProduct]
  have hsplit : ∀ f : Fin N → ℝ,
      ∑ r : Fin N, f r = f i + f j + ∑ r ∈ (Finset.univ.erase j).erase i, f r := fun f => by
    have hi : i ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), ← Finset.add_sum_erase _ _ hi]; ring
  rw [hsplit]
  by_cases hai : a = i
  · subst hai
    have hrest : ∑ r ∈ (Finset.univ.erase j).erase a, planarRotMat a j α a r * v r = 0 :=
      Finset.sum_eq_zero fun r hr => by
        have hri : r ≠ a := (Finset.mem_erase.mp hr).1
        have hrj : r ≠ j := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
        simp [planarRotMat, hri, hrj, Ne.symm hri]
    rw [hrest, add_zero]; simp [planarRotMat, hij.symm]; ring
  · by_cases haj : a = j
    · subst haj
      have hrest : ∑ r ∈ (Finset.univ.erase a).erase i, planarRotMat i a α a r * v r = 0 :=
        Finset.sum_eq_zero fun r hr => by
          have hri : r ≠ i := (Finset.mem_erase.mp hr).1
          have hrj : r ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hr).2).1
          simp [planarRotMat, hri, hrj, hij.symm, Ne.symm hrj]
      rw [hrest, add_zero]; simp [planarRotMat, hij, hij.symm]
    · have ha_mem : a ∈ (Finset.univ.erase j).erase i :=
        Finset.mem_erase.mpr ⟨hai, Finset.mem_erase.mpr ⟨haj, Finset.mem_univ a⟩⟩
      have hsum : ∑ r ∈ (Finset.univ.erase j).erase i, planarRotMat i j α a r * v r =
          planarRotMat i j α a a * v a :=
        Finset.sum_eq_single a (fun r _ hra => by simp [planarRotMat, hai, haj, hra.symm])
          (fun h => absurd ha_mem h)
      rw [hsum]; simp [planarRotMat, hai, haj]

/-- Any Grassmannian projector supported away from coordinates `i` and `j` is fixed by every
planar rotation `planarRot i j hij α`. -/
lemma planarRot_smul_eq_self_of_zero_rows {k N : ℕ} {i j : Fin N} (hij : i ≠ j) (α : ℝ)
    (P : Grassmannian k N) (hi : ∀ b, P.1 i b = 0) (hj : ∀ b, P.1 j b = 0) :
    planarRot i j hij α • P = P := by
  have hmulL : ∀ β : ℝ, planarRotMat i j β * P.1 = P.1 := fun β => by
    ext a b; rw [Matrix.mul_apply]
    by_cases hai : a = i
    · subst hai; rw [hi b]
      refine Finset.sum_eq_zero fun r _ => ?_
      by_cases hri : r = a; · rw [hri, hi b, mul_zero]
      by_cases hrj : r = j; · rw [hrj, hj b, mul_zero]
      simp [planarRotMat, hri, hrj, Ne.symm hri]
    · by_cases haj : a = j
      · subst haj; rw [hj b]
        refine Finset.sum_eq_zero fun r _ => ?_
        by_cases hri : r = i; · rw [hri, hi b, mul_zero]
        by_cases hrj : r = a; · rw [hrj, hj b, mul_zero]
        simp [planarRotMat, hri, hrj, hij.symm, Ne.symm hrj]
      · rw [Finset.sum_eq_single a]
        · simp [planarRotMat, hai, haj]
        · intro r _ hra; simp [planarRotMat, hai, haj, hra.symm]
        · intro h; exact absurd (Finset.mem_univ a) h
  apply Subtype.ext; change planarRotMat i j α * P.1 * (planarRotMat i j α)ᵀ = P.1
  rw [hmulL α]
  have hR : P.1 * (planarRotMat i j α)ᵀ = P.1 := by
    rw [← Matrix.transpose_transpose (P.1 * (planarRotMat i j α)ᵀ), Matrix.transpose_mul,
      Matrix.transpose_transpose, P.2.1, hmulL α, P.2.1]
  exact hR

end SymmetryPhysics.Topology.GeometricBordism.Theta
