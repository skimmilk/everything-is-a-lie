/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E6.FreudenthalTorus
import EverythingIsALie.CompactLie.F4.Spin9CayleyPlane

/-!
# Concrete `Spin(10) × U(1)` Subgroup Inside `CompactE6` (`27 = 1₊₄ ⊕ 10₋₂ ⊕ 16₊₁`)

Constructs the maximal grand-unification subgroup `Spin(10) × U(1)` directly inside the concrete
27-dimensional compact Lie group `CompactE6 ⊂ U(27)`:

1. Explicit `U(1)_X` one-parameter subgroup `e6U1X φ := e6PhaseTorus (2 * φ) (-φ)` with exact
   `27 = 1₊₄ ⊕ 10₋₂ ⊕ 16₊₁` eigenspaces and trace branching, containing both the order-4 element
   `e6U1X (π / 2)` (matching `Z(Spin(10)) ≅ ℤ₄`, with square `f4ToE6 f4Sigma1`) and the `ℤ₃` center
   generator `e6U1X (2 * π / 3) = e6CenterGen`.
2. Exact centralizer `E6Spin10Subgroup := { g : CompactE6 | ∀ φ, g * e6U1X φ = e6U1X φ * g }`,
   concrete block-diagonal homomorphisms into `U(1) × U(10) × U(16)`, inclusion of
   `Spin(9) = f4StabE0 ⊂ F₄ ⊂ E₆`, and the exact rank-5 `Spin(10) × U(1)` character branching
   identity on `e6Spin10Torus θ * e6U1X φ`.
-/

namespace EverythingIsALie.CompactLie.E6GUT
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group
open EverythingIsALie.CompactLie.F4Group EverythingIsALie.CompactLie.F4Weyl
open EverythingIsALie.CompactLie.E6 EverythingIsALie.CompactLie.E6Group
noncomputable section

/-- Explicit `U(1)_X` one-parameter subgroup inside `CompactE6` with charges `+4` (`1`), `-2` (`10`), `+1` (`16`). -/
def e6U1X (φ : ℝ) : CompactE6 := e6PhaseTorus (2 * φ) (-φ)

lemma e6U1X_zero : e6U1X 0 = 1 := by simp [e6U1X, e6PhaseTorus_zero]
lemma e6U1X_add (φ₁ φ₂ : ℝ) : e6U1X (φ₁ + φ₂) = e6U1X φ₁ * e6U1X φ₂ := by
  simp only [e6U1X, mul_add, neg_add_rev, add_comm (-φ₂), e6PhaseTorus_add]

def e6U1XHom : Multiplicative ℝ →* CompactE6 where
  toFun x := e6U1X (Multiplicative.toAdd x)
  map_one' := e6U1X_zero
  map_mul' _ _ := e6U1X_add _ _

private lemma e6U1X_mat (φ : ℝ) :
    (e6U1X φ).1.1 = blockAlbertMatC (Matrix.diagonal ![phaseC (4 * φ), phaseC (-2 * φ), phaseC (-2 * φ)])
      (phaseC (-2 * φ) • 1) (phaseC φ • 1) (phaseC φ • 1) := by
  change e6PhaseMat (2 * φ) (-φ) = _
  unfold e6PhaseMat; congr 1
  · ext i j; by_cases h : i = j <;> [subst h; simp [h]]; fin_cases i <;> (simp; try (congr 1; ring))
  · congr 2; ring
  · congr 2; ring
  · congr 2; ring

/-- Exact `27 = 1₊₄ ⊕ 10₋₂ ⊕ 16₊₁` eigenspace action of `e6U1X φ` on `J₃(𝕆)_ℂ`. -/
theorem e6U1X_eigenspaces (φ : ℝ) (u : OctC) :
    (e6U1X φ).1.1 *ᵥ albertEC 0 = phaseC (4 * φ) • albertEC 0 ∧
    (e6U1X φ).1.1 *ᵥ albertEC 1 = phaseC (-2 * φ) • albertEC 1 ∧
    (e6U1X φ).1.1 *ᵥ albertEC 2 = phaseC (-2 * φ) • albertEC 2 ∧
    (e6U1X φ).1.1 *ᵥ albertOff1C u = phaseC (-2 * φ) • albertOff1C u ∧
    (e6U1X φ).1.1 *ᵥ albertOff2C u = phaseC φ • albertOff2C u ∧
    (e6U1X φ).1.1 *ᵥ albertOff3C u = phaseC φ • albertOff3C u := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (apply albertC_ext; rw [e6U1X_mat, toAlbertC_blockAlbertMatC_mulVec, toAlbertC_smul]
     simp only [albertEC, albertOff1C, albertOff2C, albertOff3C, toAlbertC_ofAlbertC,
       Matrix.mulVec_zero, Matrix.smul_mulVec, Matrix.one_mulVec, smul_zero]
     try exact Prod.ext (funext fun k => by fin_cases k <;> simp [Matrix.mulVec_diagonal]) rfl)

/-- Exact `U(1)_X` trace branching `27 = 1₊₄ ⊕ 10₋₂ ⊕ 16₊₁`. -/
theorem e6U1X_trace_branching (φ : ℝ) :
    (e6U1X φ).1.1.trace = phaseC (4 * φ) + 10 * phaseC (-2 * φ) + 16 * phaseC φ := by
  rw [e6U1X_mat, blockAlbertMatC_trace, Matrix.trace_diagonal, Fin.sum_univ_three]
  simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val, smul_eq_mul, Nat.cast_ofNat]; ring

/-- Diagonal form of `e6U1X φ` directly on `Fin 27` (`0` has `+4`, `1..10` have `-2`, `11..26` have `+1`). -/
def e6U1XDiag (φ : ℝ) (idx : Fin 27) : ℂ :=
  if idx.1 = 0 then phaseC (4 * φ) else if idx.1 < 11 then phaseC (-2 * φ) else phaseC φ

private lemma blockAlbertMatC_diag_eq (d0 d1 d2 c1 c2 c3 : ℂ) :
    blockAlbertMatC (Matrix.diagonal ![d0, d1, d2]) (c1 • 1) (c2 • 1) (c3 • 1) =
      Matrix.diagonal (fun idx : Fin 27 =>
        if idx.1 = 0 then d0 else if idx.1 = 1 then d1 else if idx.1 = 2 then d2
        else if idx.1 < 11 then c1 else if idx.1 < 19 then c2 else c3) := by
  ext i j
  obtain ⟨s, rfl⟩ := albertEquiv.surjective i
  obtain ⟨t, rfl⟩ := albertEquiv.surjective j
  simp only [blockAlbertMatC, Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.diagonal_apply, albertEquiv.injective.eq_iff]
  rcases s with k | (a | (a | a)) <;> rcases t with l | (b | (b | b))
  · fin_cases k <;> fin_cases l <;> simp [albertEquiv]
  · simp
  · simp
  · simp
  · simp
  · by_cases h : a = b
    · subst h; simp [albertEquiv, show ¬(3 + a.1 = 1) by omega,
        show ¬(3 + a.1 = 2) by omega, show 3 + a.1 < 11 by omega]
    · simp [h]
  · simp
  · simp
  · simp
  · simp
  · by_cases h : a = b
    · subst h; simp [albertEquiv, show ¬(11 + a.1 = 1) by omega,
        show ¬(11 + a.1 = 2) by omega, show ¬(11 + a.1 < 11) by omega, show 11 + a.1 < 19 by omega]
    · simp [h]
  · simp
  · simp
  · simp
  · simp
  · by_cases h : a = b
    · subst h; simp [albertEquiv, show ¬(19 + a.1 = 1) by omega,
        show ¬(19 + a.1 = 2) by omega, show ¬(19 + a.1 < 11) by omega, show ¬(19 + a.1 < 19) by omega]
    · simp [h]

lemma e6U1X_eq_diagonal (φ : ℝ) : (e6U1X φ).1.1 = Matrix.diagonal (e6U1XDiag φ) := by
  rw [e6U1X_mat, blockAlbertMatC_diag_eq]; congr 1; funext idx
  simp only [e6U1XDiag]; split_ifs <;> first | rfl | omega

/-- The centralizer subgroup `Spin(10) · U(1) ⊂ CompactE6` commuting with `U(1)_X`. -/
def E6Spin10Subgroup : Subgroup CompactE6 where
  carrier := { g | ∀ φ : ℝ, g * e6U1X φ = e6U1X φ * g }
  one_mem' _ := by simp
  mul_mem' {g h} hg hh φ := by rw [mul_assoc, hh φ, ← mul_assoc, hg φ, mul_assoc]
  inv_mem' {g} hg φ := by
    have h := congrArg (fun x => g⁻¹ * x * g⁻¹) (hg φ).symm
    simpa [mul_assoc] using h

lemma e6U1X_mem_e6Spin10 (φ : ℝ) : e6U1X φ ∈ E6Spin10Subgroup := fun ψ => by
  rw [← e6U1X_add, ← e6U1X_add, add_comm]

/-- `e6U1X (π / 2)` lies in `E6Spin10Subgroup`, has exact order `4` (matching `Z(Spin(10)) ≅ ℤ₄`),
has diagonal `(+1, -I₁₀, +i I₁₆)`, and squares to `f4ToE6 f4Sigma1`. -/
theorem e6U1X_pi_div_two_props :
    e6U1X (Real.pi / 2) ∈ E6Spin10Subgroup ∧
    (e6U1X (Real.pi / 2)).1.1 = Matrix.diagonal (fun idx : Fin 27 => if idx.1 = 0 then (1 : ℂ) else if idx.1 < 11 then -1 else Complex.I) ∧
    e6U1X (Real.pi / 2) ^ 4 = 1 ∧
    e6U1X (Real.pi / 2) ^ 2 ≠ 1 ∧
    e6U1X (Real.pi / 2) ^ 2 = f4ToE6 f4Sigma1 := by
  have hp1 : phaseC (Real.pi / 2) = Complex.I := by simp [phaseC, Complex.exp_mul_I]
  have hp2 : phaseC (-(2 * (Real.pi / 2))) = -1 := by
    rw [show -(2 * (Real.pi / 2)) = -Real.pi by ring, phaseC_neg]
    simp [phaseC, Complex.exp_pi_mul_I]
  have hp4 : phaseC (4 * (Real.pi / 2)) = 1 := by
    simpa [show (4 * (Real.pi / 2) : ℝ) = 2 * Real.pi * (1 : ℤ) by push_cast; ring] using phaseC_two_pi_mul 1
  have hdiag : (e6U1X (Real.pi / 2)).1.1 =
      Matrix.diagonal (fun idx : Fin 27 => if idx.1 = 0 then (1 : ℂ) else if idx.1 < 11 then -1 else Complex.I) := by
    rw [e6U1X_eq_diagonal]; congr 1; funext idx; simp [e6U1XDiag, hp1, hp2, hp4]
  have hsq_eq : e6U1X (Real.pi / 2) ^ 2 = f4ToE6 f4Sigma1 := Subtype.ext <| Subtype.ext <| by
    rw [pow_two]; change (e6U1X (Real.pi / 2)).1.1 * (e6U1X (Real.pi / 2)).1.1 = (f4ToE6 f4Sigma1).1.1
    rw [hdiag, Matrix.diagonal_mul_diagonal]
    have hsig : (f4ToE6 f4Sigma1).1.1 =
        blockAlbertMatC (Matrix.diagonal ![1, 1, 1]) ((1 : ℂ) • 1) ((-1 : ℂ) • 1) ((-1 : ℂ) • 1) := by
      change (blockAlbertMat 1 ((1 : ℝ) • 1) ((-1 : ℝ) • 1) ((-1 : ℝ) • 1)).map Complex.ofReal = _
      rw [blockAlbertMat_map_ofReal]; congr 1
      · ext i j; fin_cases i <;> fin_cases j <;> simp
      all_goals (ext i j; by_cases h : i = j <;> simp [h])
    rw [hsig, blockAlbertMatC_diag_eq]; congr 1; funext idx; split_ifs <;> simp_all
  have hpow4 : e6U1X (Real.pi / 2) ^ 4 = 1 := by
    rw [show (4 : ℕ) = 2 + 2 by rfl, pow_add, hsq_eq, ← map_mul]
    rw [show f4Sigma1 * f4Sigma1 = 1 from Subtype.ext <| Subtype.ext <| by
      change blockAlbertMat 1 ((1 : ℝ) • 1) ((-1 : ℝ) • 1) ((-1 : ℝ) • 1) * blockAlbertMat 1 ((1 : ℝ) • 1) ((-1 : ℝ) • 1) ((-1 : ℝ) • 1) = 1
      rw [blockAlbertMat_mul]; simp [blockAlbertMat_one], map_one]
  have hsq_ne : e6U1X (Real.pi / 2) ^ 2 ≠ 1 := fun h => by
    rw [pow_two] at h
    have h11 := congrFun (congrFun (congrArg (fun f : CompactE6 => f.1.1) h) 11) 11
    change ((e6U1X (Real.pi / 2)).1.1 * (e6U1X (Real.pi / 2)).1.1) 11 11 = (1 : Mat27C) 11 11 at h11
    rw [hdiag, Matrix.diagonal_mul_diagonal] at h11; simp at h11; norm_num at h11
  exact ⟨e6U1X_mem_e6Spin10 _, hdiag, hpow4, hsq_ne, hsq_eq⟩

/-- The `ℤ₃` center generator `e6CenterGen` sits inside `U(1)_X` at `φ = 2π / 3`. -/
theorem e6U1X_two_pi_div_three : e6U1X (2 * Real.pi / 3) = e6CenterGen := Subtype.ext <| Subtype.ext <| by
  rw [e6U1X_eq_diagonal]; change Matrix.diagonal _ = omega3 • (1 : Mat27C)
  have h4 : phaseC (4 * (2 * Real.pi / 3)) = omega3 := by
    rw [show 4 * (2 * Real.pi / 3) = 2 * Real.pi / 3 + 2 * Real.pi * (1 : ℤ) by push_cast; ring,
      phaseC_add, phaseC_two_pi_mul 1, mul_one]; rfl
  have hm2 : phaseC (-2 * (2 * Real.pi / 3)) = omega3 := by
    rw [show -2 * (2 * Real.pi / 3) = 2 * Real.pi / 3 + 2 * Real.pi * (-1 : ℤ) by push_cast; ring,
      phaseC_add, phaseC_two_pi_mul (-1), mul_one]; rfl
  ext i j; by_cases h : i = j
  · subst h; simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, e6U1XDiag, h4, hm2]
    split_ifs <;> rfl
  · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- Every `g ∈ E6Spin10Subgroup` is strictly block-diagonal in `1 ⊕ 10 ⊕ 16` (`{0}`, `{1..10}`, `{11..26}`). -/
lemma e6Spin10_entry_zero_of_diff_block (g : E6Spin10Subgroup) {i j : Fin 27}
    (h : (i.1 = 0 ∧ 1 ≤ j.1) ∨ (1 ≤ i.1 ∧ i.1 < 11 ∧ (j.1 = 0 ∨ 11 ≤ j.1)) ∨ (11 ≤ i.1 ∧ j.1 < 11)) :
    g.1.1.1 i j = 0 := by
  have hc := congrFun (congrFun (congrArg (fun f : CompactE6 => f.1.1) (g.2 (Real.pi / 2))) i) j
  change (g.1.1.1 * (e6U1X (Real.pi / 2)).1.1) i j = ((e6U1X (Real.pi / 2)).1.1 * g.1.1.1) i j at hc
  rw [e6U1X_pi_div_two_props.2.1, Matrix.mul_diagonal, Matrix.diagonal_mul] at hc
  have hkill {a b x : ℂ} (hne : a ≠ b) (heq : x * a = b * x) : x = 0 :=
    (mul_eq_zero.mp (by linear_combination heq : (a - b) * x = 0)).resolve_left (sub_ne_zero.mpr hne)
  have h1m : (-1 : ℂ) ≠ 1 := by norm_num
  have h1i : (Complex.I : ℂ) ≠ 1 := fun e => by have := congrArg Complex.im e; simp at this
  have hmi : (Complex.I : ℂ) ≠ -1 := fun e => by have := congrArg Complex.im e; simp at this
  rcases h with ⟨hi, hj⟩ | ⟨hi1, hi2, hj⟩ | ⟨hi, hj⟩
  · by_cases hj11 : j.1 < 11
    · simp only [hi, show ¬(j.1 = 0) by omega, hj11, ↓reduceIte] at hc; exact hkill h1m hc
    · simp only [hi, show ¬(j.1 = 0) by omega, hj11, ↓reduceIte] at hc; exact hkill h1i hc
  · rcases hj with hj0 | hj11
    · simp only [show ¬(i.1 = 0) by omega, hi2, hj0, ↓reduceIte] at hc; exact hkill h1m.symm hc
    · simp only [show ¬(i.1 = 0) by omega, hi2, show ¬(j.1 = 0) by omega, show ¬(j.1 < 11) by omega, ↓reduceIte] at hc
      exact hkill hmi hc
  · by_cases hj0 : j.1 = 0
    · simp only [show ¬(i.1 = 0) by omega, show ¬(i.1 < 11) by omega, hj0, ↓reduceIte] at hc; exact hkill h1i.symm hc
    · simp only [show ¬(i.1 = 0) by omega, show ¬(i.1 < 11) by omega, hj0, hj, ↓reduceIte] at hc; exact hkill hmi.symm hc

def e6Blk10Idx (i : Fin 10) : Fin 27 := ⟨1 + i.1, by omega⟩
def e6Blk16Idx (i : Fin 16) : Fin 27 := ⟨11 + i.1, by omega⟩
private lemma e6Blk10Idx_inj : Function.Injective e6Blk10Idx := fun _ _ h => Fin.ext (by have := congrArg Fin.val h; simp [e6Blk10Idx] at this; omega)
private lemma e6Blk16Idx_inj : Function.Injective e6Blk16Idx := fun _ _ h => Fin.ext (by have := congrArg Fin.val h; simp [e6Blk16Idx] at this; omega)

private lemma sum_e6Blk10 (g : E6Spin10Subgroup) (i : Fin 10) (f : Fin 27 → ℂ) :
    ∑ k : Fin 27, g.1.1.1 (e6Blk10Idx i) k * f k = ∑ k : Fin 10, g.1.1.1 (e6Blk10Idx i) (e6Blk10Idx k) * f (e6Blk10Idx k) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.image e6Blk10Idx Finset.univ))]
  · exact Finset.sum_image fun _ _ _ _ h => e6Blk10Idx_inj h
  · intro k _ hk
    have hout : k.1 = 0 ∨ 11 ≤ k.1 := by
      by_contra h; push Not at h
      exact hk (Finset.mem_image.mpr ⟨⟨k.1 - 1, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [e6Blk10Idx]; omega)⟩)
    rw [e6Spin10_entry_zero_of_diff_block g (Or.inr (Or.inl ⟨by simp [e6Blk10Idx], by simp [e6Blk10Idx]; omega, hout⟩)), zero_mul]

private lemma sum_e6Blk16 (g : E6Spin10Subgroup) (i : Fin 16) (f : Fin 27 → ℂ) :
    ∑ k : Fin 27, g.1.1.1 (e6Blk16Idx i) k * f k = ∑ k : Fin 16, g.1.1.1 (e6Blk16Idx i) (e6Blk16Idx k) * f (e6Blk16Idx k) := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.image e6Blk16Idx Finset.univ))]
  · exact Finset.sum_image fun _ _ _ _ h => e6Blk16Idx_inj h
  · intro k _ hk
    have hout : k.1 < 11 := by
      by_contra h; push Not at h
      exact hk (Finset.mem_image.mpr ⟨⟨k.1 - 11, by omega⟩, Finset.mem_univ _, Fin.ext (by simp [e6Blk16Idx]; omega)⟩)
    rw [e6Spin10_entry_zero_of_diff_block g (Or.inr (Or.inr ⟨by simp [e6Blk16Idx], hout⟩)), zero_mul]

/-- Concrete block-diagonal homomorphisms `E6Spin10Subgroup →* U(1) × U(10) × U(16)` (`1₊₄ ⊕ 10₋₂ ⊕ 16₊₁`). -/
def e6Spin10ToU1 : E6Spin10Subgroup →* Matrix.unitaryGroup (Fin 1) ℂ where
  toFun g := ⟨Matrix.of fun _ _ => g.1.1.1 0 0, by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j; fin_cases i; fin_cases j
    have h00 := congrFun (congrFun (unit_mul_h g.1.1) 0) 0
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at h00
    rw [Finset.sum_eq_single (0 : Fin 27) (fun k _ hk => by
      rw [e6Spin10_entry_zero_of_diff_block g (Or.inl ⟨rfl, by have := Fin.val_ne_of_ne hk; omega⟩), zero_mul])
      (fun h => (h (Finset.mem_univ 0)).elim)] at h00
    simpa [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply] using h00⟩
  map_one' := Subtype.ext <| by ext i j; fin_cases i; fin_cases j; rfl
  map_mul' g h := Subtype.ext <| by
    ext i j; fin_cases i; fin_cases j
    change (g.1.1.1 * h.1.1.1) 0 0 = _
    rw [Matrix.mul_apply, Finset.sum_eq_single (0 : Fin 27) (fun k _ hk => by
      rw [e6Spin10_entry_zero_of_diff_block g (Or.inl ⟨rfl, by have := Fin.val_ne_of_ne hk; omega⟩), zero_mul])
      (fun hm => (hm (Finset.mem_univ 0)).elim)]
    simp [Matrix.mul_apply]

def e6Spin10ToU10 : E6Spin10Subgroup →* Matrix.unitaryGroup (Fin 10) ℂ where
  toFun g := ⟨Matrix.of fun i j => g.1.1.1 (e6Blk10Idx i) (e6Blk10Idx j), by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j
    have hij := congrFun (congrFun (unit_mul_h g.1.1) (e6Blk10Idx i)) (e6Blk10Idx j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose] at hij ⊢
    rw [sum_e6Blk10 g i] at hij; simpa [e6Blk10Idx_inj.eq_iff] using hij⟩
  map_one' := Subtype.ext <| by ext i j; simp [Matrix.one_apply, e6Blk10Idx_inj.eq_iff]
  map_mul' g h := Subtype.ext <| by
    ext i j; change (g.1.1.1 * h.1.1.1) (e6Blk10Idx i) (e6Blk10Idx j) = _
    rw [Matrix.mul_apply, sum_e6Blk10 g i]; rfl

def e6Spin10ToU16 : E6Spin10Subgroup →* Matrix.unitaryGroup (Fin 16) ℂ where
  toFun g := ⟨Matrix.of fun i j => g.1.1.1 (e6Blk16Idx i) (e6Blk16Idx j), by
    rw [Matrix.mem_unitaryGroup_iff]; ext i j
    have hij := congrFun (congrFun (unit_mul_h g.1.1) (e6Blk16Idx i)) (e6Blk16Idx j)
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Matrix.star_eq_conjTranspose] at hij ⊢
    rw [sum_e6Blk16 g i] at hij; simpa [e6Blk16Idx_inj.eq_iff] using hij⟩
  map_one' := Subtype.ext <| by ext i j; simp [Matrix.one_apply, e6Blk16Idx_inj.eq_iff]
  map_mul' g h := Subtype.ext <| by
    ext i j; change (g.1.1.1 * h.1.1.1) (e6Blk16Idx i) (e6Blk16Idx j) = _
    rw [Matrix.mul_apply, sum_e6Blk16 g i]; rfl

theorem e6Spin10_trace_branching (g : E6Spin10Subgroup) :
    g.1.1.1.trace = (e6Spin10ToU1 g).1.trace + (e6Spin10ToU10 g).1.trace + (e6Spin10ToU16 g).1.trace := by
  let e27 : Fin 1 ⊕ (Fin 10 ⊕ Fin 16) ≃ Fin 27 :=
    { toFun := fun | Sum.inl _ => 0 | Sum.inr (Sum.inl i) => e6Blk10Idx i | Sum.inr (Sum.inr i) => e6Blk16Idx i
      invFun := fun idx =>
        if h0 : idx.1 = 0 then Sum.inl 0
        else if h1 : idx.1 < 11 then Sum.inr (Sum.inl ⟨idx.1 - 1, by omega⟩)
        else Sum.inr (Sum.inr ⟨idx.1 - 11, by omega⟩)
      left_inv := fun x => by
        rcases x with k | i | i
        · fin_cases k; rfl
        · dsimp only; rw [dif_neg (by simp [e6Blk10Idx]), dif_pos (by simp [e6Blk10Idx]; omega)]; congr 2; ext; simp [e6Blk10Idx]
        · dsimp only; rw [dif_neg (by simp [e6Blk16Idx]), dif_neg (by simp [e6Blk16Idx])]; simp [e6Blk16Idx]
      right_inv := fun idx => by dsimp only; split_ifs <;> (ext; simp [e6Blk10Idx, e6Blk16Idx]; try omega) }
  change ∑ idx : Fin 27, g.1.1.1 idx idx = _
  rw [← Equiv.sum_comp e27]; simp only [Fintype.sum_sum_type, e27, Equiv.coe_fn_mk, Matrix.trace, Matrix.diag_apply]
  change (∑ _ : Fin 1, g.1.1.1 0 0) + _ = _; rw [add_assoc]; rfl

/-- Every element of `Spin(9) = f4StabE0 ⊂ F₄ ⊂ E₆` fixes `albertEC 0` and lies in `E6Spin10Subgroup`. -/
theorem f4StabE0_mem_e6Spin10 (g : f4StabE0) :
    (f4ToE6 g.1).1.1 *ᵥ albertEC 0 = albertEC 0 ∧ f4ToE6 g.1 ∈ E6Spin10Subgroup := by
  have hE0R : vecOfReal (albertE 0) = albertEC 0 := albertC_ext <| by
    rw [albertEC, toAlbertC_ofAlbertC]
    exact Prod.ext (funext fun k => by fin_cases k <;> simp [toAlbertC, vecOfReal, albertE, ofAlbert])
      (Prod.ext (funext fun _ => by simp [toAlbertC, vecOfReal, albertE, ofAlbert])
        (Prod.ext (funext fun _ => by simp [toAlbertC, vecOfReal, albertE, ofAlbert]) (funext fun _ => by simp [toAlbertC, vecOfReal, albertE, ofAlbert])))
  have hfixE0 : (f4ToE6 g.1).1.1 *ᵥ albertEC 0 = albertEC 0 := by
    rw [← hE0R]; change g.1.1.1.map Complex.ofReal *ᵥ vecOfReal (albertE 0) = _; rw [realMat_mulVec_ofReal, g.2]
  have h10 (v : Vec27R) (hv : (toAlbert v).1 0 = 0 ∧ (toAlbert v).2.2.1 = 0 ∧ (toAlbert v).2.2.2 = 0) :
      (toAlbert (g.1.1.1 *ᵥ v)).1 0 = 0 ∧ (toAlbert (g.1.1.1 *ᵥ v)).2.2.1 = 0 ∧ (toAlbert (g.1.1.1 *ᵥ v)).2.2.2 = 0 := by
    have hmul : albertMul (albertE 0) (g.1.1.1 *ᵥ v) = 0 := by
      have h0 : albertMul (albertE 0) v = 0 := albert_ext <| by
        rw [albertMul_albertE0, toAlbert_zero]
        exact Prod.ext (funext fun k => by fin_cases k <;> simp [hv.1]) (Prod.ext rfl (Prod.ext (by simp [hv.2.1]) (by simp [hv.2.2])))
      rw [← g.2, ← g.1.2, h0, Matrix.mulVec_zero]
    have ha := congrArg toAlbert hmul; rw [albertMul_albertE0, toAlbert_zero] at ha
    exact ⟨by simpa using congrFun (congrArg Prod.fst ha) 0,
      funext fun i => by have := congrFun (congrArg (fun a : AlbertR => a.2.2.1) ha) i; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢; linarith,
      funext fun i => by have := congrFun (congrArg (fun a : AlbertR => a.2.2.2) ha) i; simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢; linarith⟩
  have hcomm (φ : ℝ) : f4ToE6 g.1 * e6U1X φ = e6U1X φ * f4ToE6 g.1 :=
    Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
      change ((f4ToE6 g.1).1.1 * (e6U1X φ).1.1) *ᵥ Pi.single j 1 = ((e6U1X φ).1.1 * (f4ToE6 g.1).1.1) *ᵥ Pi.single j 1
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
      have hsingle_act (idx : Fin 27) : (e6U1X φ).1.1 *ᵥ Pi.single idx 1 = e6U1XDiag φ idx • Pi.single idx 1 := by
        funext k; rw [e6U1X_eq_diagonal, Matrix.mulVec_diagonal]; by_cases h : k = idx <;> simp [h]
      rw [hsingle_act, Matrix.mulVec_smul]
      have hreal : (f4ToE6 g.1).1.1 *ᵥ Pi.single j 1 = vecOfReal (g.1.1.1 *ᵥ Pi.single j 1) := by
        rw [show (Pi.single j (1 : ℂ) : Vec27C) = vecOfReal (Pi.single j 1) from funext fun k => by by_cases h : k = j <;> simp [vecOfReal, h]]
        exact realMat_mulVec_ofReal _ _
      rw [hreal, e6U1X_eq_diagonal]; funext i; rw [Matrix.mulVec_diagonal]
      simp only [Pi.smul_apply, smul_eq_mul, vecOfReal]
      obtain ⟨s, rfl⟩ := albertEquiv.surjective j
      obtain ⟨t, rfl⟩ := albertEquiv.surjective i
      have hsingle_albert (u : Fin 3 ⊕ (Fin 8 ⊕ (Fin 8 ⊕ Fin 8))) :
          toAlbert (Pi.single (albertEquiv u) (1 : ℝ)) =
            match u with
            | Sum.inl k => (Pi.single k 1, 0, 0, 0)
            | Sum.inr (Sum.inl a) => (0, Pi.single a 1, 0, 0)
            | Sum.inr (Sum.inr (Sum.inl a)) => (0, 0, Pi.single a 1, 0)
            | Sum.inr (Sum.inr (Sum.inr a)) => (0, 0, 0, Pi.single a 1) := by
        rcases u with k | (a | (a | a)) <;>
          exact Prod.ext (funext fun _ => by simp [toAlbert, Pi.single_apply])
            (Prod.ext (funext fun _ => by simp [toAlbert, Pi.single_apply])
              (Prod.ext (funext fun _ => by simp [toAlbert, Pi.single_apply]) (funext fun _ => by simp [toAlbert, Pi.single_apply])))
      rcases s with k | (a | (a | a))
      · fin_cases k
        · change e6U1XDiag φ (albertEquiv (Sum.inl 0)) * ((g.1.1.1 *ᵥ Pi.single (albertEquiv (Sum.inl 0)) (1 : ℝ)) (albertEquiv t) : ℂ) =
            e6U1XDiag φ (albertEquiv t) * ((g.1.1.1 *ᵥ Pi.single (albertEquiv (Sum.inl 0)) (1 : ℝ)) (albertEquiv t) : ℂ)
          have h0 : g.1.1.1 *ᵥ Pi.single (albertEquiv (Sum.inl 0)) (1 : ℝ) = Pi.single (albertEquiv (Sum.inl 0)) 1 := by
            have he0 : (Pi.single (albertEquiv (Sum.inl 0)) (1 : ℝ) : Vec27R) = albertE 0 := albert_ext (by rw [hsingle_albert, albertE, toAlbert_ofAlbert])
            rw [he0, g.2]
          rw [h0]; rcases t with l | (b | (b | b)) <;> [ (fin_cases l <;> simp [albertEquiv, e6U1XDiag]); simp [albertEquiv]; simp [albertEquiv]; simp [albertEquiv] ]
        · change e6U1XDiag φ (albertEquiv (Sum.inl 1)) * ((g.1.1.1 *ᵥ Pi.single (albertEquiv (Sum.inl 1)) (1 : ℝ)) (albertEquiv t) : ℂ) =
            e6U1XDiag φ (albertEquiv t) * ((g.1.1.1 *ᵥ Pi.single (albertEquiv (Sum.inl 1)) (1 : ℝ)) (albertEquiv t) : ℂ)
          have hv := h10 (Pi.single (albertEquiv (Sum.inl 1)) 1) (by rw [hsingle_albert]; simp)
          rcases t with l | (b | (b | b))
          · fin_cases l
            · have hz : (g.1.1.1 *ᵥ Pi.single (albertEquiv (Sum.inl 1)) 1) (albertEquiv (Sum.inl 0)) = 0 := hv.1
              simp [hz]
            · simp [e6U1XDiag, albertEquiv]
            · simp [e6U1XDiag, albertEquiv]
          · simp [e6U1XDiag, albertEquiv, show 3 + b.1 < 11 by omega]
          · have hz : (g.1.1.1 *ᵥ Pi.single (albertEquiv (Sum.inl 1)) 1) (albertEquiv (Sum.inr (Sum.inr (Sum.inl b)))) = 0 := congrFun hv.2.1 b
            simp [hz]
          · have hz : (g.1.1.1 *ᵥ Pi.single (albertEquiv (Sum.inl 1)) 1) (albertEquiv (Sum.inr (Sum.inr (Sum.inr b)))) = 0 := congrFun hv.2.2 b
            simp [hz]
        · change e6U1XDiag φ (albertEquiv (Sum.inl 2)) * ((g.1.1.1 *ᵥ Pi.single (albertEquiv (Sum.inl 2)) (1 : ℝ)) (albertEquiv t) : ℂ) =
            e6U1XDiag φ (albertEquiv t) * ((g.1.1.1 *ᵥ Pi.single (albertEquiv (Sum.inl 2)) (1 : ℝ)) (albertEquiv t) : ℂ)
          have hv := h10 (Pi.single (albertEquiv (Sum.inl 2)) 1) (by rw [hsingle_albert]; simp)
          rcases t with l | (b | (b | b))
          · fin_cases l
            · have hz : (g.1.1.1 *ᵥ Pi.single (albertEquiv (Sum.inl 2)) 1) (albertEquiv (Sum.inl 0)) = 0 := hv.1
              simp [hz]
            · simp [e6U1XDiag, albertEquiv]
            · simp [e6U1XDiag, albertEquiv]
          · simp [e6U1XDiag, albertEquiv, show 3 + b.1 < 11 by omega]
          · have hz : (g.1.1.1 *ᵥ Pi.single (albertEquiv (Sum.inl 2)) 1) (albertEquiv (Sum.inr (Sum.inr (Sum.inl b)))) = 0 := congrFun hv.2.1 b
            simp [hz]
          · have hz : (g.1.1.1 *ᵥ Pi.single (albertEquiv (Sum.inl 2)) 1) (albertEquiv (Sum.inr (Sum.inr (Sum.inr b)))) = 0 := congrFun hv.2.2 b
            simp [hz]
      · have hv := h10 (Pi.single (albertEquiv (Sum.inr (Sum.inl a))) 1) (by rw [hsingle_albert]; simp)
        rcases t with l | (b | (b | b))
        · fin_cases l
          · have hz : (g.1.1.1 *ᵥ Pi.single (albertEquiv (Sum.inr (Sum.inl a))) 1) (albertEquiv (Sum.inl 0)) = 0 := hv.1
            simp [hz]
          · simp [e6U1XDiag, albertEquiv, show 3 + a.1 < 11 by omega]
          · simp [e6U1XDiag, albertEquiv, show 3 + a.1 < 11 by omega]
        · simp [e6U1XDiag, albertEquiv, show 3 + a.1 < 11 by omega, show 3 + b.1 < 11 by omega]
        · have hz : (g.1.1.1 *ᵥ Pi.single (albertEquiv (Sum.inr (Sum.inl a))) 1) (albertEquiv (Sum.inr (Sum.inr (Sum.inl b)))) = 0 := congrFun hv.2.1 b
          simp [hz]
        · have hz : (g.1.1.1 *ᵥ Pi.single (albertEquiv (Sum.inr (Sum.inl a))) 1) (albertEquiv (Sum.inr (Sum.inr (Sum.inr b)))) = 0 := congrFun hv.2.2 b
          simp [hz]
      · have hv := f4StabE0_maps_spin16 g (X := Pi.single (albertEquiv (Sum.inr (Sum.inr (Sum.inl a)))) 1) (by simp [spin16Subspace, hsingle_albert])
        rcases t with l | (b | (b | b))
        · have hz : (g.1.1.1 *ᵥ Pi.single (albertEquiv (Sum.inr (Sum.inr (Sum.inl a)))) 1) (albertEquiv (Sum.inl l)) = 0 := congrFun hv.1 l
          simp [hz]
        · have hz : (g.1.1.1 *ᵥ Pi.single (albertEquiv (Sum.inr (Sum.inr (Sum.inl a)))) 1) (albertEquiv (Sum.inr (Sum.inl b))) = 0 := congrFun hv.2 b
          simp [hz]
        · simp [e6U1XDiag, albertEquiv, show ¬(11 + a.1 < 11) by omega, show ¬(11 + b.1 < 11) by omega]
        · simp [e6U1XDiag, albertEquiv, show ¬(11 + a.1 < 11) by omega, show ¬(19 + b.1 < 11) by omega]
      · have hv := f4StabE0_maps_spin16 g (X := Pi.single (albertEquiv (Sum.inr (Sum.inr (Sum.inr a)))) 1) (by simp [spin16Subspace, hsingle_albert])
        rcases t with l | (b | (b | b))
        · have hz : (g.1.1.1 *ᵥ Pi.single (albertEquiv (Sum.inr (Sum.inr (Sum.inr a)))) 1) (albertEquiv (Sum.inl l)) = 0 := congrFun hv.1 l
          simp [hz]
        · have hz : (g.1.1.1 *ᵥ Pi.single (albertEquiv (Sum.inr (Sum.inr (Sum.inr a)))) 1) (albertEquiv (Sum.inr (Sum.inl b))) = 0 := congrFun hv.2 b
          simp [hz]
        · simp [e6U1XDiag, albertEquiv, show ¬(19 + a.1 < 11) by omega, show ¬(11 + b.1 < 11) by omega]
        · simp [e6U1XDiag, albertEquiv, show ¬(19 + a.1 < 11) by omega, show ¬(19 + b.1 < 11) by omega]
  exact ⟨hfixE0, hcomm⟩

/-- Rank-5 `Spin(10)` maximal torus inside `E6Spin10Subgroup` combining `T⁴(Spin(8))` and `SO(2)` on `(a₁, a₂)`. -/
def e6Spin10Torus (θ : Fin 5 → ℝ) : CompactE6 :=
  e6PhaseTorus 0 (θ 4 / 2) * f4ToE6 (f4TorusSO8 ![θ 0, θ 1, θ 2, θ 3])

theorem e6Spin10Torus_mem_spin10 (θ : Fin 5 → ℝ) : e6Spin10Torus θ ∈ E6Spin10Subgroup := by
  have h1 : e6PhaseTorus 0 (θ 4 / 2) ∈ E6Spin10Subgroup := fun φ => by
    simp only [e6U1X, ← e6PhaseTorus_add]; congr 1 <;> ring
  exact mul_mem h1 (f4StabE0_mem_e6Spin10 ⟨f4TorusSO8 _, f4TorusSO8_mem_stabE0 _⟩).2

/-- Even-parity sign vectors of `Fin 5 → Bool` (the `16` weights of the chiral `Spin(10)` spinor `16₊₁`). -/
def spin10EvenSigns : Finset (Fin 5 → Bool) :=
  Finset.univ.filter fun ε => Even (Finset.univ.filter fun j : Fin 5 => ε j = true).card

lemma card_spin10EvenSigns : spin10EvenSigns.card = 16 := by decide

/-- **Exact `Spin(10) × U(1)` Character Branching (`27 = 1₊₄ ⊕ 10₋₂ ⊕ 16₊₁`):**
matches the Standard Model + right-handed neutrino chiral generation on `T⁵ × U(1)_X ⊂ CompactE6`. -/
theorem e6Spin10Torus_trace_branching (θ : Fin 5 → ℝ) (φ : ℝ) :
    (e6Spin10Torus θ * e6U1X φ).1.1.trace =
      phaseC (4 * φ) +
      phaseC (-2 * φ) * (∑ j : Fin 5, 2 * (Real.cos (θ j) : ℂ)) +
      phaseC φ * (∑ ε ∈ spin10EvenSigns, phaseC ((∑ j : Fin 5, (if ε j then (-1 : ℝ) else 1) * θ j) / 2)) := by
  have hmul : e6Spin10Torus θ * e6U1X φ = e6Torus (2 * φ) (θ 4 / 2 - φ) (f4SO8ToTorus ![θ 0, θ 1, θ 2, θ 3]) := by
    simp only [e6Spin10Torus, e6U1X, e6Torus, f4TorusSO8, mul_assoc]
    rw [← e6PhaseTorus_comm_f4Torus, ← mul_assoc, ← e6PhaseTorus_add]; congr 2; ring
  rw [hmul, e6Torus_trace_27, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_four, Fin.sum_univ_five]
  simp only [f4Ang1, f4Ang2, f4Ang3, f4SO8ToTorus, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    phaseC_add_neg, mul_add]
  have hlist : spin10EvenSigns =
      (![false, false, false, false, false] :: ![false, false, false, true, true] ::
       ![false, false, true, false, true] :: ![false, false, true, true, false] ::
       ![false, true, false, false, true] :: ![false, true, false, true, false] ::
       ![false, true, true, false, false] :: ![false, true, true, true, true] ::
       ![true, false, false, false, true] :: ![true, false, false, true, false] ::
       ![true, false, true, false, false] :: ![true, false, true, true, true] ::
       ![true, true, false, false, false] :: ![true, true, false, true, true] ::
       ![true, true, true, false, true] :: ![true, true, true, true, false] :: []).toFinset := by decide
  rw [hlist, List.sum_toFinset _ (by decide)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Fin.sum_univ_five,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Bool.false_eq_true, ↓reduceIte,
    one_mul, neg_one_mul, ← phaseC_add, mul_add]
  have hp {a b : ℝ} (h : a = b) : phaseC a = phaseC b := congrArg phaseC h
  have hc4 : phaseC (2 * (θ 4 / 2 - φ)) + phaseC (-2 * (2 * φ + (θ 4 / 2 - φ))) =
      phaseC (-2 * φ) * (2 * (Real.cos (θ 4) : ℂ)) := by
    conv_rhs => rw [← phaseC_add_neg (θ 4), mul_add, ← phaseC_add, ← phaseC_add]
    rw [hp (by ring : 2 * (θ 4 / 2 - φ) = -2 * φ + θ 4),
      hp (by ring : -2 * (2 * φ + (θ 4 / 2 - φ)) = -2 * φ + -θ 4)]
  have h0 : 2 * ((θ 0 + θ 1 + θ 2 + θ 3) / 2) - θ 1 - θ 2 - θ 3 = θ 0 := by ring
  rw [h0, hp (by ring : 2 * (2 * φ) = 4 * φ), hp (by ring : -(2 * φ) = -2 * φ)]
  have h16 :
      phaseC (-(θ 4 / 2 - φ) + (-((θ 0 + θ 1 + θ 2 + θ 3) / 2) + θ 1 + θ 2 + θ 3)) = phaseC (φ + (-θ 0 + θ 1 + θ 2 + θ 3 + -θ 4) / 2) ∧
      phaseC (-(θ 4 / 2 - φ) + -(-((θ 0 + θ 1 + θ 2 + θ 3) / 2) + θ 1 + θ 2 + θ 3)) = phaseC (φ + (θ 0 + -θ 1 + -θ 2 + -θ 3 + -θ 4) / 2) ∧
      phaseC (-(θ 4 / 2 - φ) + (θ 1 - (θ 0 + θ 1 + θ 2 + θ 3) / 2)) = phaseC (φ + (-θ 0 + θ 1 + -θ 2 + -θ 3 + -θ 4) / 2) ∧
      phaseC (-(θ 4 / 2 - φ) + -(θ 1 - (θ 0 + θ 1 + θ 2 + θ 3) / 2)) = phaseC (φ + (θ 0 + -θ 1 + θ 2 + θ 3 + -θ 4) / 2) ∧
      phaseC (-(θ 4 / 2 - φ) + (θ 2 - (θ 0 + θ 1 + θ 2 + θ 3) / 2)) = phaseC (φ + (-θ 0 + -θ 1 + θ 2 + -θ 3 + -θ 4) / 2) ∧
      phaseC (-(θ 4 / 2 - φ) + -(θ 2 - (θ 0 + θ 1 + θ 2 + θ 3) / 2)) = phaseC (φ + (θ 0 + θ 1 + -θ 2 + θ 3 + -θ 4) / 2) ∧
      phaseC (-(θ 4 / 2 - φ) + (θ 3 - (θ 0 + θ 1 + θ 2 + θ 3) / 2)) = phaseC (φ + (-θ 0 + -θ 1 + -θ 2 + θ 3 + -θ 4) / 2) ∧
      phaseC (-(θ 4 / 2 - φ) + -(θ 3 - (θ 0 + θ 1 + θ 2 + θ 3) / 2)) = phaseC (φ + (θ 0 + θ 1 + θ 2 + -θ 3 + -θ 4) / 2) ∧
      phaseC (2 * φ + (θ 4 / 2 - φ) + -((θ 0 + θ 1 + θ 2 + θ 3) / 2)) = phaseC (φ + (-θ 0 + -θ 1 + -θ 2 + -θ 3 + θ 4) / 2) ∧
      phaseC (2 * φ + (θ 4 / 2 - φ) + - -((θ 0 + θ 1 + θ 2 + θ 3) / 2)) = phaseC (φ + (θ 0 + θ 1 + θ 2 + θ 3 + θ 4) / 2) ∧
      phaseC (2 * φ + (θ 4 / 2 - φ) + ((θ 0 + θ 1 + θ 2 + θ 3) / 2 - θ 2 - θ 3)) = phaseC (φ + (θ 0 + θ 1 + -θ 2 + -θ 3 + θ 4) / 2) ∧
      phaseC (2 * φ + (θ 4 / 2 - φ) + -((θ 0 + θ 1 + θ 2 + θ 3) / 2 - θ 2 - θ 3)) = phaseC (φ + (-θ 0 + -θ 1 + θ 2 + θ 3 + θ 4) / 2) ∧
      phaseC (2 * φ + (θ 4 / 2 - φ) + ((θ 0 + θ 1 + θ 2 + θ 3) / 2 - θ 1 - θ 3)) = phaseC (φ + (θ 0 + -θ 1 + θ 2 + -θ 3 + θ 4) / 2) ∧
      phaseC (2 * φ + (θ 4 / 2 - φ) + -((θ 0 + θ 1 + θ 2 + θ 3) / 2 - θ 1 - θ 3)) = phaseC (φ + (-θ 0 + θ 1 + -θ 2 + θ 3 + θ 4) / 2) ∧
      phaseC (2 * φ + (θ 4 / 2 - φ) + ((θ 0 + θ 1 + θ 2 + θ 3) / 2 - θ 1 - θ 2)) = phaseC (φ + (θ 0 + -θ 1 + -θ 2 + θ 3 + θ 4) / 2) ∧
      phaseC (2 * φ + (θ 4 / 2 - φ) + -((θ 0 + θ 1 + θ 2 + θ 3) / 2 - θ 1 - θ 2)) = phaseC (φ + (-θ 0 + θ 1 + θ 2 + -θ 3 + θ 4) / 2) := by
    refine ⟨hp (by ring), hp (by ring), hp (by ring), hp (by ring), hp (by ring), hp (by ring), hp (by ring), hp (by ring),
      hp (by ring), hp (by ring), hp (by ring), hp (by ring), hp (by ring), hp (by ring), hp (by ring), hp (by ring)⟩
  simp only [← phaseC_add_neg, mul_add, ← phaseC_add] at *
  linear_combination hc4 + h16.1 + h16.2.1 + h16.2.2.1 + h16.2.2.2.1 + h16.2.2.2.2.1 + h16.2.2.2.2.2.1 +
    h16.2.2.2.2.2.2.1 + h16.2.2.2.2.2.2.2.1 + h16.2.2.2.2.2.2.2.2.1 + h16.2.2.2.2.2.2.2.2.2.1 +
    h16.2.2.2.2.2.2.2.2.2.2.1 + h16.2.2.2.2.2.2.2.2.2.2.2.1 + h16.2.2.2.2.2.2.2.2.2.2.2.2.1 +
    h16.2.2.2.2.2.2.2.2.2.2.2.2.2.1 + h16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 + h16.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

/-! ### 4. Orthogonal `D₅ × U(1)` Maximal-Torus Coordinates `e6TorusV` and `E6Weyl` Angle Action -/

/-- Rank-6 maximal torus parameterized directly by the 6 fundamental-weight angles `φ : Fin 6 → ℝ`. -/
def e6TorusAngle (φ : Fin 6 → ℝ) : CompactE6 :=
  let p := e6AngleToTorus φ; e6Torus p.1 p.2.1 p.2.2

/-- Left action of `E6Weyl` on maximal-torus angles `φ : Fin 6 → ℝ` dual to `M • c` on weights. -/
def e6WeylAngleAct (w : E6Weyl) (φ : Fin 6 → ℝ) : Fin 6 → ℝ :=
  (w⁻¹.valᵀ.map (Int.cast : ℤ → ℝ)) *ᵥ φ

lemma e6WeylAngleAct_one (φ : Fin 6 → ℝ) : e6WeylAngleAct 1 φ = φ := by
  have h1 : ((1 : E6Weyl)⁻¹.valᵀ.map (Int.cast : ℤ → ℝ)) = 1 := by
    ext i j; simp [Matrix.one_apply, show (1 : E6Weyl).val = 1 from rfl]
  rw [e6WeylAngleAct, h1, Matrix.one_mulVec]

lemma e6WeylAngleAct_mul (w₁ w₂ : E6Weyl) (φ : Fin 6 → ℝ) :
    e6WeylAngleAct (w₁ * w₂) φ = e6WeylAngleAct w₁ (e6WeylAngleAct w₂ φ) := by
  have hm : ((w₁ * w₂)⁻¹.valᵀ.map (Int.cast : ℤ → ℝ)) =
      (w₁⁻¹.valᵀ.map (Int.cast : ℤ → ℝ)) * (w₂⁻¹.valᵀ.map (Int.cast : ℤ → ℝ)) := by
    rw [mul_inv_rev]; change (w₂⁻¹.val * w₁⁻¹.val)ᵀ.map (Int.cast : ℤ → ℝ) = _
    rw [Matrix.transpose_mul]; ext i j; simp [Matrix.mul_apply]
  rw [e6WeylAngleAct, e6WeylAngleAct, e6WeylAngleAct, hm, Matrix.mulVec_mulVec]

lemma e6Refl_mul_self (k : Fin 6) : e6Refl k * e6Refl k = 1 := E6Weyl.ext (by fin_cases k <;> decide)
lemma e6Refl_inv (k : Fin 6) : (e6Refl k)⁻¹ = e6Refl k := inv_eq_of_mul_eq_one_right (e6Refl_mul_self k)

/-- Orthogonal `D₅ × U(1)` angle coordinates `v = (ψ₀, ψ₁, ψ₂, ψ₃, ψ₄, χ)` and conversion to/from `φ`. -/
def e6TorusV (v : Fin 6 → ℝ) : CompactE6 := e6Torus (v 5) (-(v 4 + v 5) / 2) (f4SO8ToTorus ![v 0, v 1, v 2, v 3])
def e6AngleToV (φ : Fin 6 → ℝ) : Fin 6 → ℝ :=
  ![φ 0 / 2 + φ 1 - φ 2, -φ 0 / 2 + φ 1 + φ 2 - φ 3, -φ 0 / 2 + φ 3 - φ 4, -φ 0 / 2 + φ 4 - φ 5, -φ 0 / 2 + φ 5, φ 0 / 2]
def e6VToAngle (v : Fin 6 → ℝ) : Fin 6 → ℝ := e6TorusToAngle (v 5) (-(v 4 + v 5) / 2) (f4SO8ToTorus ![v 0, v 1, v 2, v 3])

lemma e6AngleToV_e6VToAngle (v : Fin 6 → ℝ) : e6AngleToV (e6VToAngle v) = v := by
  ext i; fin_cases i <;> (simp [e6AngleToV, e6VToAngle, e6TorusToAngle, f4SO8ToTorus]; try ring)
lemma e6VToAngle_e6AngleToV (φ : Fin 6 → ℝ) : e6VToAngle (e6AngleToV φ) = φ := by
  ext i; fin_cases i <;> (simp [e6AngleToV, e6VToAngle, e6TorusToAngle, f4SO8ToTorus]; try ring)

lemma e6TorusAngle_eq_e6TorusV (φ : Fin 6 → ℝ) : e6TorusAngle φ = e6TorusV (e6AngleToV φ) := by
  unfold e6TorusAngle e6TorusV; dsimp only
  refine congrArg₂ (e6Torus (φ 0 / 2)) (by simp [e6AngleToTorus, e6AngleToV]; ring) ?_
  funext i; fin_cases i <;> (simp [e6AngleToTorus, e6AngleToV, f4SO8ToTorus]; ring)

private lemma dot_e6ToU_e6AngleToV (c : Fin 6 → ℤ) (φ : Fin 6 → ℝ) :
    (∑ i : Fin 6, (e6ToU c i : ℝ) * e6AngleToV φ i) = 2 * ∑ i : Fin 6, (c i : ℝ) * φ i := by
  simp only [Fin.sum_univ_six, e6ToU, e6AngleToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; push_cast; ring

lemma e6AngleToV_stab (s : EvenSignedPerm 5) (φ : Fin 6 → ℝ) :
    e6AngleToV (e6WeylAngleAct (e6Stab s) φ) =
      Fin.lastCases (e6AngleToV φ 5) (fun k => (if s.1.2 k then (-1 : ℝ) else 1) * e6AngleToV φ (s.1.1.symm k).castSucc) := by
  have hdot (c : Fin 6 → ℤ) :
      ∑ i : Fin 6, (e6ToU c i : ℝ) * e6AngleToV (e6WeylAngleAct (e6Stab s) φ) i =
      ∑ i : Fin 6, (e6ToU c i : ℝ) *
        Fin.lastCases (e6AngleToV φ 5) (fun k => (if s.1.2 k then (-1 : ℝ) else 1) * e6AngleToV φ (s.1.1.symm k).castSucc) i := by
    rw [dot_e6ToU_e6AngleToV]
    have hL : ∑ i : Fin 6, (c i : ℝ) * e6WeylAngleAct (e6Stab s) φ i = ∑ i : Fin 6, (((e6Stab s)⁻¹ • c) i : ℝ) * φ i := by
      have h1 : dotProduct (fun i => (c i : ℝ)) (((e6Stab s)⁻¹.valᵀ.map (Int.cast : ℤ → ℝ)) *ᵥ φ) =
          dotProduct (((e6Stab s)⁻¹.val.map (Int.cast : ℤ → ℝ)) *ᵥ (fun i => (c i : ℝ))) φ := by
        rw [Matrix.dotProduct_mulVec]; congr 1; ext i; simp [Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm]
      simpa [e6WeylAngleAct, dotProduct, Matrix.mulVec, HSMul.hSMul, SMul.smul] using h1
    rw [hL, ← dot_e6ToU_e6AngleToV]
    have hinv : e6UStabAct s (e6ToU ((e6Stab s)⁻¹ • c)) = e6ToU c := by
      rw [← e6ToU_stabMat]; exact congrArg e6ToU (smul_inv_smul (e6Stab s) c)
    have hk (k : Fin 5) : e6ToU ((e6Stab s)⁻¹ • c) k.castSucc =
        (if s.1.2 (s.1.1 k) then -1 else 1) * e6ToU c (s.1.1 k).castSucc := by
      have h := congrFun hinv (s.1.1 k).castSucc
      simp only [e6UStabAct, Fin.lastCases_castSucc, Equiv.symm_apply_apply] at h
      cases hsk : s.1.2 (s.1.1 k) <;> simp [hsk] at h ⊢ <;> linarith
    conv_lhs => rw [Fin.sum_univ_castSucc]
    conv_rhs => rw [Fin.sum_univ_castSucc]
    congr 1
    · rw [← Equiv.sum_comp s.1.1.symm (fun k : Fin 5 => (e6ToU ((e6Stab s)⁻¹ • c) k.castSucc : ℝ) * e6AngleToV φ k.castSucc)]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Fin.lastCases_castSucc]; rw [hk (s.1.1.symm k), Equiv.apply_symm_apply]
      cases s.1.2 k <;> (push_cast; ring)
    · simp only [Fin.lastCases_last]; exact congrArg (fun z : ℤ => (z : ℝ) * e6AngleToV φ 5) (congrFun hinv 5)
  ext i; refine Fin.lastCases ?_ (fun k => ?_) i
  · have h := hdot e6Omega0; have hu : e6ToU e6Omega0 = ![0, 0, 0, 0, 0, 4] := by decide
    rw [hu, Fin.sum_univ_six, Fin.sum_univ_six] at h
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Int.cast_zero, Int.cast_ofNat, zero_mul, zero_add, add_zero] at h
    change e6AngleToV (e6WeylAngleAct (e6Stab s) φ) 5 = e6AngleToV φ 5
    change (4 : ℝ) * e6AngleToV (e6WeylAngleAct (e6Stab s) φ) 5 = (4 : ℝ) * e6AngleToV φ 5 at h; linarith
  · have h := hdot (e6ToC (e6TenU k false) - e6ToC (e6TenU k true))
    have hu : e6ToU (e6ToC (e6TenU k false) - e6ToC (e6TenU k true)) = fun m => if m = k.castSucc then 4 else 0 := by
      fin_cases k <;> decide
    simp only [hu, Int.cast_ite, Int.cast_ofNat, Int.cast_zero, ite_mul, zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Fin.lastCases_castSucc] at h ⊢; linarith

lemma e6AngleToV_refl0_v (v : Fin 6 → ℝ) :
    e6AngleToV (e6WeylAngleAct (e6Refl 0) (e6VToAngle v)) =
      ![(3 * v 0 + v 1 + v 2 + v 3 + v 4 - 3 * v 5) / 4, (v 0 + 3 * v 1 - v 2 - v 3 - v 4 + 3 * v 5) / 4,
        (v 0 - v 1 + 3 * v 2 - v 3 - v 4 + 3 * v 5) / 4, (v 0 - v 1 - v 2 + 3 * v 3 - v 4 + 3 * v 5) / 4,
        (v 0 - v 1 - v 2 - v 3 + 3 * v 4 + 3 * v 5) / 4, (-v 0 + v 1 + v 2 + v 3 + v 4 + v 5) / 4] := by
  have hval (i j : Fin 6) : (e6Refl 0).val i j = e6ReflMat 0 i j := rfl
  ext i; fin_cases i <;>
    (simp [e6AngleToV, e6WeylAngleAct, e6VToAngle, e6TorusToAngle, f4SO8ToTorus,
      e6Refl_inv, hval, e6ReflMat, e6Cartan, Matrix.mulVec, dotProduct, Fin.sum_univ_six]; ring)

end
end EverythingIsALie.CompactLie.E6GUT
