/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E7.FreudenthalBase
import EverythingIsALie.CompactLie.E6.FreudenthalTorus
import EverythingIsALie.CompactLie.E7.TorusOrthogonality

/-!
# Concrete `E₆ × U(1) ↪ E₇`, Inner Weyl Flip `e7FlipJ`, and Rank-7 Maximal Torus Matching `e7Char56`

Builds on `CompactE7FreudenthalBase` to construct:
1. Injective embedding `e6ToE7 : CompactE6 →* CompactE7` (`(α, X, Y, β) ↦ (α, U X, Ū Y, β)`),
   commuting phase subgroup `u1ToE7 : ℝ → CompactE7` (`diag(e^{-3iφ}, e^{iφ} I₂₇, e^{-iφ} I₂₇, e^{3iφ})`),
   exact `ℤ₃` intersection `u1ToE7 (2π/3) = e6ToE7 e6CenterGen`, and exact `ℤ₂` central element
   `e7NegOne = -I₅₆ = u1ToE7 π`.
2. Concrete symplectic Weyl flip `e7FlipJ ∈ CompactE7` (`(α, X, Y, β) ↦ (-β, -Y, X, α)`),
   proving `e7FlipJ ^ 2 = e7NegOne`, `det = 1`, `e7FlipJ * u1ToE7 φ * e7FlipJ⁻¹ = u1ToE7 (-φ)`,
   and `e7FlipJ * e6ToE7 g * e7FlipJ⁻¹ = e6ToE7 (e6ChargeConj g)` — realizing the outer
   charge conjugation of `E₆` as an inner Weyl element inside `E₇`.
3. Concrete rank-7 maximal torus `e7Torus : ℝ → ℝ → ℝ → (Fin 4 → ℝ) → CompactE7` (`det = 1`)
   matching `CompactE7.e7Char56` identically via an explicit invertible linear angle bijection
   `e7TorusToAngle` / `e7AngleToTorus`.
-/

namespace EverythingIsALie.CompactLie.E7Group
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open MeasureTheory TopologicalSpace EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group
open EverythingIsALie.CompactLie.F4Group EverythingIsALie.CompactLie.E6Group
open EverythingIsALie.CompactLie.E7
noncomputable section

/-! ### 1. `CompactE6 ↪ CompactE7`, `U(1) ↪ CompactE7`, Exact `ℤ₃` Intersection, and `e7NegOne` -/

/-- Injective embedding `e6ToE7 : CompactE6 →* CompactE7` acting as `(α, X, Y, β) ↦ (α, U X, Ū Y, β)`. -/
def e6ToE7 : CompactE6 →* CompactE7 where
  toFun g :=
    let U : Matrix.unitaryGroup (Fin 56) ℂ := ⟨blockFreud56 1 g.1.1 (e6ChargeConj g).1.1 1, by
      rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, blockFreud56_conjTranspose, blockFreud56_mul,
        star_one, one_mul, unit_mul_h g.1, unit_mul_h (e6ChargeConj g).1, blockFreud56_one]⟩
    have hact (v : Vec56C) : toFreud56 (U.1 *ᵥ v) =
        ((toFreud56 v).1, g.1.1 *ᵥ (toFreud56 v).2.1, (e6ChargeConj g).1.1 *ᵥ (toFreud56 v).2.2.1, (toFreud56 v).2.2.2) := by
      simpa [U] using toFreud56_blockFreud56_mulVec 1 g.1.1 (e6ChargeConj g).1.1 1 v
    have hdot (X Y : Vec27C) : dotProduct (g.1.1 *ᵥ X) ((e6ChargeConj g).1.1 *ᵥ Y) = dotProduct X Y :=
      dotProduct_unitary_conj g.1 X Y
    have hdot' (Y X : Vec27C) : dotProduct ((e6ChargeConj g).1.1 *ᵥ Y) (g.1.1 *ᵥ X) = dotProduct Y X := by
      rw [dotProduct_comm, hdot, dotProduct_comm]
    ⟨U, fun v w => by simp only [freudSymp, hact, hdot, hdot'],
      fun v => by
        simp only [freudQuartic, hact, hdot]
        rw [(mem_compactE6_iff g.1).mp g.2, (mem_compactE6_iff (e6ChargeConj g).1).mp (e6ChargeConj g).2,
          compactE6_albertSharpC g, compactE6_albertSharpC (e6ChargeConj g), e6ChargeConj_involutive, hdot']⟩
  map_one' := Subtype.ext <| Subtype.ext <| by
    change blockFreud56 1 1 (e6ChargeConj 1).1.1 1 = 1; rw [map_one]; exact blockFreud56_one
  map_mul' g h := Subtype.ext <| Subtype.ext <| by
    change blockFreud56 1 (g.1.1 * h.1.1) (e6ChargeConj (g * h)).1.1 1 =
      blockFreud56 1 g.1.1 (e6ChargeConj g).1.1 1 * blockFreud56 1 h.1.1 (e6ChargeConj h).1.1 1
    rw [blockFreud56_mul, map_mul, one_mul]; rfl

theorem e6ToE7_injective : Function.Injective e6ToE7 := fun g h hgh =>
  Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => by
    have hv := congrArg (fun f : CompactE7 => (toFreud56 (f.1.1 *ᵥ ofFreud56 (0, Pi.single j 1, 0, 0))).2.1) hgh
    change (toFreud56 (blockFreud56 1 g.1.1 (e6ChargeConj g).1.1 1 *ᵥ ofFreud56 (0, Pi.single j 1, 0, 0))).2.1 =
      (toFreud56 (blockFreud56 1 h.1.1 (e6ChargeConj h).1.1 1 *ᵥ ofFreud56 (0, Pi.single j 1, 0, 0))).2.1 at hv
    simpa [toFreud56_blockFreud56_mulVec] using hv

theorem e6ToE7_det (g : CompactE6) : (e6ToE7 g).1.1.det = 1 := by
  change (blockFreud56 1 g.1.1 (e6ChargeConj g).1.1 1).det = 1
  rw [blockFreud56_det, one_mul, mul_one]
  have hdet_conj : (e6ChargeConj g).1.1.det = g.1.1ᴴ.det := by
    have hT : (e6ChargeConj g).1.1ᵀ = g.1.1ᴴ := by ext i j; rfl
    rw [← Matrix.det_transpose, hT]
  rw [hdet_conj, ← Matrix.det_mul, unit_mul_h g.1, Matrix.det_one]

/-- Commuting `U(1)` phase subgroup `u1ToE7 φ = diag(e^{-3iφ}, e^{iφ} I₂₇, e^{-iφ} I₂₇, e^{3iφ}) ∈ CompactE7`. -/
def u1E7Mat (φ : ℝ) : Mat56C :=
  blockFreud56 (phaseC (-3 * φ)) (phaseC φ • (1 : Mat27C)) (phaseC (-φ) • (1 : Mat27C)) (phaseC (3 * φ))

private lemma u1E7Mat_unit (φ : ℝ) : u1E7Mat φ ∈ Matrix.unitaryGroup (Fin 56) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, u1E7Mat, blockFreud56_conjTranspose, blockFreud56_mul]
  have hS (t : ℝ) : (phaseC t • (1 : Mat27C)) * (phaseC t • (1 : Mat27C))ᴴ = 1 := by
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul, phaseC_mul_star, one_smul]
  rw [phaseC_mul_star, phaseC_mul_star, hS, hS, blockFreud56_one]

def u1ToE7 (φ : ℝ) : CompactE7 :=
  ⟨⟨u1E7Mat φ, u1E7Mat_unit φ⟩,
   fun v w => by
     have hact (x : Vec56C) : toFreud56 (u1E7Mat φ *ᵥ x) =
         (phaseC (-3 * φ) * (toFreud56 x).1, phaseC φ • (toFreud56 x).2.1, phaseC (-φ) • (toFreud56 x).2.2.1, phaseC (3 * φ) * (toFreud56 x).2.2.2) := by
       simp [u1E7Mat, toFreud56_blockFreud56_mulVec, Matrix.smul_mulVec]
     have h3 : phaseC (-3 * φ) * phaseC (3 * φ) = 1 := by rw [← phaseC_add, show -3 * φ + 3 * φ = 0 by ring, phaseC_zero]
     have h1 : phaseC φ * phaseC (-φ) = 1 := by rw [← phaseC_add, add_neg_cancel, phaseC_zero]
     simp only [freudSymp, hact, smul_dotProduct, dotProduct_smul, smul_eq_mul]
     linear_combination (toFreud56 v).1 * (toFreud56 w).2.2.2 * h3 - (toFreud56 v).2.2.2 * (toFreud56 w).1 * h3 +
       dotProduct (toFreud56 v).2.1 (toFreud56 w).2.2.1 * h1 - dotProduct (toFreud56 v).2.2.1 (toFreud56 w).2.1 * h1,
   fun v => by
     have hact : toFreud56 (u1E7Mat φ *ᵥ v) =
         (phaseC (-3 * φ) * (toFreud56 v).1, phaseC φ • (toFreud56 v).2.1, phaseC (-φ) • (toFreud56 v).2.2.1, phaseC (3 * φ) * (toFreud56 v).2.2.2) := by
       simp [u1E7Mat, toFreud56_blockFreud56_mulVec, Matrix.smul_mulVec]
     have h3 : phaseC (-3 * φ) * phaseC (3 * φ) = 1 := by rw [← phaseC_add, show -3 * φ + 3 * φ = 0 by ring, phaseC_zero]
     have h1 : phaseC φ * phaseC (-φ) = 1 := by rw [← phaseC_add, add_neg_cancel, phaseC_zero]
     have hc1 : phaseC (-3 * φ) * phaseC φ ^ 3 = 1 := by
       rw [show phaseC φ ^ 3 = phaseC (3 * φ) by rw [show (3 : ℝ) * φ = φ + (φ + φ) by ring, phaseC_add, phaseC_add]; ring, h3]
     have hc2 : phaseC (3 * φ) * phaseC (-φ) ^ 3 = 1 := by
       rw [show phaseC (-φ) ^ 3 = phaseC (-3 * φ) by rw [show (-3 : ℝ) * φ = -φ + (-φ + -φ) by ring, phaseC_add, phaseC_add]; ring, mul_comm, h3]
     simp only [freudQuartic, hact, smul_dotProduct, dotProduct_smul, albertDetC_smul, albertSharpC_smul, smul_eq_mul]
     have hpair : phaseC (-3 * φ) * (toFreud56 v).1 * (phaseC (3 * φ) * (toFreud56 v).2.2.2) -
         phaseC (-φ) * (phaseC φ * dotProduct (toFreud56 v).2.1 (toFreud56 v).2.2.1) =
         (toFreud56 v).1 * (toFreud56 v).2.2.2 - dotProduct (toFreud56 v).2.1 (toFreud56 v).2.2.1 := by
       linear_combination (toFreud56 v).1 * (toFreud56 v).2.2.2 * h3 - dotProduct (toFreud56 v).2.1 (toFreud56 v).2.2.1 * h1
     have hsq1 : phaseC (-φ) ^ 2 * phaseC φ ^ 2 = 1 := by
       rw [show phaseC (-φ) ^ 2 * phaseC φ ^ 2 = (phaseC φ * phaseC (-φ)) ^ 2 by ring, h1, one_pow]
     rw [hpair]
     linear_combination 4 * (toFreud56 v).1 * albertDetC (toFreud56 v).2.1 * hc1 +
       4 * (toFreud56 v).2.2.2 * albertDetC (toFreud56 v).2.2.1 * hc2 -
       4 * dotProduct (albertSharpC (toFreud56 v).2.1) (albertSharpC (toFreud56 v).2.2.1) * hsq1⟩

lemma u1ToE7_zero : u1ToE7 0 = 1 := Subtype.ext <| Subtype.ext <| by
  change u1E7Mat 0 = 1; simp [u1E7Mat, phaseC_zero, blockFreud56_one]

lemma u1ToE7_add (a b : ℝ) : u1ToE7 (a + b) = u1ToE7 a * u1ToE7 b := Subtype.ext <| Subtype.ext <| by
  change u1E7Mat (a + b) = u1E7Mat a * u1E7Mat b
  simp only [u1E7Mat, blockFreud56_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, one_mul, ← phaseC_add]
  rw [show -3 * (a + b) = -3 * a + -3 * b by ring, show a + b = b + a by ring, show -(b + a) = -b + -a by ring, show 3 * (b + a) = 3 * a + 3 * b by ring]

def u1ToE7Hom : Multiplicative ℝ →* CompactE7 where
  toFun x := u1ToE7 (Multiplicative.toAdd x)
  map_one' := u1ToE7_zero
  map_mul' _ _ := u1ToE7_add _ _

theorem u1ToE7_det (φ : ℝ) : (u1ToE7 φ).1.1.det = 1 := by
  change (u1E7Mat φ).det = 1
  rw [u1E7Mat, blockFreud56_det, Matrix.det_smul, Matrix.det_smul, Matrix.det_one, Fintype.card_fin, mul_one, mul_one]
  have h3 : phaseC (-3 * φ) * phaseC (3 * φ) = 1 := by rw [← phaseC_add, show -3 * φ + 3 * φ = 0 by ring, phaseC_zero]
  have h1 : phaseC φ * phaseC (-φ) = 1 := by rw [← phaseC_add, add_neg_cancel, phaseC_zero]
  calc phaseC (-3 * φ) * phaseC φ ^ 27 * phaseC (-φ) ^ 27 * phaseC (3 * φ)
      = (phaseC (-3 * φ) * phaseC (3 * φ)) * (phaseC φ * phaseC (-φ)) ^ 27 := by ring
    _ = 1 := by rw [h3, h1, one_pow, mul_one]

theorem u1ToE7_comm_e6ToE7 (φ : ℝ) (g : CompactE6) : u1ToE7 φ * e6ToE7 g = e6ToE7 g * u1ToE7 φ :=
  Subtype.ext <| Subtype.ext <| by
    change u1E7Mat φ * blockFreud56 1 g.1.1 (e6ChargeConj g).1.1 1 = blockFreud56 1 g.1.1 (e6ChargeConj g).1.1 1 * u1E7Mat φ
    simp [u1E7Mat, blockFreud56_mul]

/-- Exact `ℤ₃` intersection `E₆ ∩ U(1) = Z(E₆)`: `u1ToE7 (2π/3) = e6ToE7 e6CenterGen`. -/
theorem u1ToE7_eq_e6ToE7_centerGen : u1ToE7 (2 * Real.pi / 3) = e6ToE7 e6CenterGen :=
  Subtype.ext <| Subtype.ext <| by
    change u1E7Mat (2 * Real.pi / 3) = blockFreud56 1 e6CenterGen.1.1 (e6ChargeConj e6CenterGen).1.1 1
    rw [u1E7Mat, e6ChargeConj_centerGen, e6CenterGen_pow_val]
    have h3 : phaseC (3 * (2 * Real.pi / 3)) = 1 := by
      simpa [show 3 * (2 * Real.pi / 3) = 2 * Real.pi * (1 : ℤ) by push_cast; ring] using phaseC_two_pi_mul 1
    have hm3 : phaseC (-3 * (2 * Real.pi / 3)) = 1 := by
      simpa [show -3 * (2 * Real.pi / 3) = 2 * Real.pi * (-1 : ℤ) by push_cast; ring] using phaseC_two_pi_mul (-1)
    have hm1 : phaseC (-(2 * Real.pi / 3)) = omega3 ^ 2 := by rw [phaseC_neg]; exact omega3_star
    rw [h3, hm3, hm1]; rfl

/-- The nontrivial central element `e7NegOne = -I₅₆ ∈ Z(CompactE7)`. -/
def e7NegOne : CompactE7 :=
  ⟨⟨-(1 : Mat56C), by rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_neg, Matrix.conjTranspose_one, neg_mul_neg, one_mul]⟩,
   fun v w => by
     have hmv (x : Vec56C) : (-(1 : Mat56C)) *ᵥ x = (-1 : ℂ) • x := by rw [Matrix.neg_mulVec, Matrix.one_mulVec]; simp
     rw [hmv v, hmv w, freudSymp_smul_left, freudSymp_smul_right]; ring,
   fun v => by rw [Matrix.neg_mulVec, Matrix.one_mulVec]; exact freudQuartic_neg v⟩

theorem e7NegOne_mem_center : e7NegOne ∈ Subgroup.center CompactE7 :=
  Subgroup.mem_center_iff.mpr fun g => Subtype.ext <| Subtype.ext <| by
    change g.1.1 * -(1 : Mat56C) = -(1 : Mat56C) * g.1.1; simp

theorem e7NegOne_sq : e7NegOne ^ 2 = 1 := Subtype.ext <| Subtype.ext <| by
  rw [sq]; change (-(1 : Mat56C)) * (-(1 : Mat56C)) = 1; simp

theorem e7NegOne_ne_one : e7NegOne ≠ 1 := fun h => by
  have h0 := congrFun (congrFun (congrArg (fun f : CompactE7 => f.1.1) h) 0) 0
  change (-(1 : Mat56C)) 0 0 = (1 : Mat56C) 0 0 at h0; simp at h0; norm_num at h0

theorem e7NegOne_det : e7NegOne.1.1.det = 1 := by
  change (-(1 : Mat56C)).det = 1; rw [Matrix.det_neg, Fintype.card_fin, Matrix.det_one]; norm_num

theorem u1ToE7_pi : u1ToE7 Real.pi = e7NegOne := Subtype.ext <| Subtype.ext <| by
  have hpi : phaseC Real.pi = -1 := by simp [phaseC, Complex.exp_pi_mul_I]
  have hmpi : phaseC (-Real.pi) = -1 := by rw [phaseC_neg, hpi]; simp
  have h3pi : phaseC (3 * Real.pi) = -1 := by
    rw [show (3 : ℝ) * Real.pi = Real.pi + 2 * Real.pi * (1 : ℤ) by push_cast; ring, phaseC_add, phaseC_two_pi_mul 1, mul_one, hpi]
  have hm3pi : phaseC (-3 * Real.pi) = -1 := by
    rw [show (-3 : ℝ) * Real.pi = -(3 * Real.pi) by ring, phaseC_neg, h3pi]; simp
  change u1E7Mat Real.pi = -(1 : Mat56C)
  rw [u1E7Mat, hpi, hmpi, h3pi, hm3pi]
  exact Matrix.ext_of_mulVec_single fun j => freud56_ext <| by
    rw [toFreud56_blockFreud56_mulVec, Matrix.neg_mulVec, Matrix.one_mulVec, toFreud56_neg]
    simp [Matrix.neg_mulVec, Matrix.one_mulVec]

/-! ### 2. Inner Symplectic Weyl Flip `e7FlipJ ∈ CompactE7` (`J² = -1`, `J E₆ J⁻¹ = E₆̄`) -/

private def flipPerm : Equiv.Perm (Fin 56) where
  toFun idx :=
    match freudEquiv.symm idx with
    | Sum.inl () => freudEquiv (Sum.inr (Sum.inr (Sum.inr ())))
    | Sum.inr (Sum.inl i) => freudEquiv (Sum.inr (Sum.inr (Sum.inl i)))
    | Sum.inr (Sum.inr (Sum.inl i)) => freudEquiv (Sum.inr (Sum.inl i))
    | Sum.inr (Sum.inr (Sum.inr ())) => freudEquiv (Sum.inl ())
  invFun idx :=
    match freudEquiv.symm idx with
    | Sum.inl () => freudEquiv (Sum.inr (Sum.inr (Sum.inr ())))
    | Sum.inr (Sum.inl i) => freudEquiv (Sum.inr (Sum.inr (Sum.inl i)))
    | Sum.inr (Sum.inr (Sum.inl i)) => freudEquiv (Sum.inr (Sum.inl i))
    | Sum.inr (Sum.inr (Sum.inr ())) => freudEquiv (Sum.inl ())
  left_inv idx := by
    dsimp only
    cases h : freudEquiv.symm idx with
    | inl u => cases u; simpa using (freudEquiv.symm_apply_eq.mp h).symm
    | inr r => cases r with
      | inl i => simpa using (freudEquiv.symm_apply_eq.mp h).symm
      | inr r2 => cases r2 with
        | inl i => simpa using (freudEquiv.symm_apply_eq.mp h).symm
        | inr u => cases u; simpa using (freudEquiv.symm_apply_eq.mp h).symm
  right_inv idx := by
    dsimp only
    cases h : freudEquiv.symm idx with
    | inl u => cases u; simpa using (freudEquiv.symm_apply_eq.mp h).symm
    | inr r => cases r with
      | inl i => simpa using (freudEquiv.symm_apply_eq.mp h).symm
      | inr r2 => cases r2 with
        | inl i => simpa using (freudEquiv.symm_apply_eq.mp h).symm
        | inr u => cases u; simpa using (freudEquiv.symm_apply_eq.mp h).symm

private def flipSign (idx : Fin 56) : ℂ := if idx.1 < 28 then -1 else 1
private def e7FlipJMat : Mat56C := Matrix.of fun i j => if flipPerm i = j then flipSign i else 0

private lemma flipPerm_invol (i : Fin 56) : flipPerm (flipPerm i) = i := flipPerm.left_inv i
private lemma flipSign_mul_flip (i : Fin 56) : flipSign i * flipSign (flipPerm i) = -1 := by
  have h : ∀ k : Fin 56, (k.1 < 28 ↔ ¬((flipPerm k).1 < 28)) := by decide
  unfold flipSign; by_cases hk : i.1 < 28
  · rw [if_pos hk, if_neg ((h i).mp hk)]; ring
  · rw [if_neg hk, if_pos (not_not.mp (mt (h i).mpr hk))]; ring

private lemma toFreud56_e7FlipJMat_mulVec (v : Vec56C) :
    toFreud56 (e7FlipJMat *ᵥ v) = (-(toFreud56 v).2.2.2, -(toFreud56 v).2.2.1, (toFreud56 v).2.1, (toFreud56 v).1) := by
  have hrow (i : Fin 56) : (e7FlipJMat *ᵥ v) i = flipSign i * v (flipPerm i) := by
    simp only [e7FlipJMat, Matrix.mulVec, dotProduct, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  refine Prod.ext ?_ (Prod.ext (funext fun i => ?_) (Prod.ext (funext fun i => ?_) ?_))
  · change (e7FlipJMat *ᵥ v) (freudEquiv (Sum.inl ())) = _; rw [hrow]; simp [flipPerm, flipSign, freudEquiv, toFreud56]
  · change (e7FlipJMat *ᵥ v) (freudEquiv (Sum.inr (Sum.inl i))) = _; rw [hrow]
    have hlt : (freudEquiv (Sum.inr (Sum.inl i))).1 < 28 := by simp [freudEquiv]; omega
    simp [flipPerm, flipSign, hlt, toFreud56]
  · change (e7FlipJMat *ᵥ v) (freudEquiv (Sum.inr (Sum.inr (Sum.inl i)))) = _; rw [hrow]
    have hge : ¬(freudEquiv (Sum.inr (Sum.inr (Sum.inl i)))).1 < 28 := by simp [freudEquiv]
    simp [flipPerm, flipSign, hge, toFreud56]
  · change (e7FlipJMat *ᵥ v) (freudEquiv (Sum.inr (Sum.inr (Sum.inr ())))) = _; rw [hrow]; simp [flipPerm, flipSign, freudEquiv, toFreud56]

private lemma e7FlipJMat_sq : e7FlipJMat * e7FlipJMat = -(1 : Mat56C) := by
  ext i j
  simp only [Matrix.mul_apply, e7FlipJMat, Matrix.of_apply, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    flipPerm_invol, Matrix.neg_apply, Matrix.one_apply]
  by_cases h : i = j
  · subst h; rw [if_pos rfl, if_pos rfl, flipSign_mul_flip]
  · rw [if_neg h, if_neg h, mul_zero, neg_zero]

private lemma e7FlipJMat_conjTranspose : e7FlipJMatᴴ = -e7FlipJMat := by
  ext i j
  simp only [Matrix.conjTranspose_apply, e7FlipJMat, Matrix.of_apply, Matrix.neg_apply]
  have heq : flipPerm j = i ↔ flipPerm i = j := ⟨fun h => by rw [← h, flipPerm_invol], fun h => by rw [← h, flipPerm_invol]⟩
  by_cases h : flipPerm i = j
  · have h' : flipPerm j = i := heq.mpr h
    rw [if_pos h', if_pos h]; subst h
    have hst : ∀ k : Fin 56, star (flipSign k) = flipSign k := fun k => by unfold flipSign; split_ifs <;> simp
    rw [hst]
    have hsq : flipSign i * flipSign i = 1 := by unfold flipSign; split_ifs <;> ring
    have hm := flipSign_mul_flip i
    calc flipSign (flipPerm i) = (flipSign i * flipSign i) * flipSign (flipPerm i) := by rw [hsq, one_mul]
      _ = flipSign i * (flipSign i * flipSign (flipPerm i)) := by ring
      _ = -flipSign i := by rw [hm]; ring
  · rw [if_neg (mt heq.mp h), if_neg h, star_zero, neg_zero]

/-- Concrete symplectic Weyl flip `e7FlipJ ∈ CompactE7` acting as `(α, X, Y, β) ↦ (-β, -Y, X, α)`. -/
def e7FlipJ : CompactE7 :=
  ⟨⟨e7FlipJMat, by rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, e7FlipJMat_conjTranspose, Matrix.mul_neg, e7FlipJMat_sq, neg_neg]⟩,
   fun v w => by simp only [freudSymp, toFreud56_e7FlipJMat_mulVec, neg_dotProduct, dotProduct_neg]; ring,
   fun v => by
     have hdet_neg (X : Vec27C) : albertDetC (-X) = -albertDetC X := by rw [show -X = (-1 : ℂ) • X by simp, albertDetC_smul]; ring
     simp only [freudQuartic, toFreud56_e7FlipJMat_mulVec, neg_dotProduct, hdet_neg, albertSharpC_neg,
       dotProduct_comm (toFreud56 v).2.2.1 (toFreud56 v).2.1, dotProduct_comm (albertSharpC (toFreud56 v).2.2.1)]; ring⟩

theorem e7FlipJ_sq : e7FlipJ ^ 2 = e7NegOne := Subtype.ext <| Subtype.ext <| by
  rw [sq]; change e7FlipJMat * e7FlipJMat = -(1 : Mat56C); exact e7FlipJMat_sq

lemma toFreud56_e7FlipJ_mulVec (v : Vec56C) :
    toFreud56 (e7FlipJ.1.1 *ᵥ v) = (-(toFreud56 v).2.2.2, -(toFreud56 v).2.2.1, (toFreud56 v).2.1, (toFreud56 v).1) :=
  toFreud56_e7FlipJMat_mulVec v

theorem e7FlipJ_det : e7FlipJ.1.1.det = 1 := by
  change e7FlipJMat.det = 1
  let pairEquiv : (Fin 2 × Fin 28) ≃ Fin 56 :=
    { toFun := fun p =>
        if p.1 = 0 then ⟨p.2.1, by omega⟩
        else ⟨if p.2.1 = 0 then 55 else p.2.1 + 27, by split_ifs <;> omega⟩
      invFun := fun idx =>
        if h : idx.1 < 28 then (0, ⟨idx.1, h⟩)
        else if h55 : idx.1 = 55 then (1, 0)
        else (1, ⟨idx.1 - 27, by omega⟩)
      left_inv := fun ⟨b, k⟩ => by
        fin_cases b
        · simp [k.2]
        · by_cases hk : k.1 = 0
          · have hk0 : k = 0 := Fin.ext hk; subst hk0; simp
          · simp [hk, show ¬(k.1 + 27 < 28) by omega, show k.1 + 27 ≠ 55 by omega]
      right_inv := fun idx => by
        dsimp only
        by_cases h : idx.1 < 28
        · simp [h]
        · by_cases h55 : idx.1 = 55
          · simp [h55]; exact Fin.ext h55.symm
          · simp [h, h55, show idx.1 - 27 ≠ 0 by omega]; ext; dsimp only; omega }
  let J2 : Matrix (Fin 2) (Fin 2) ℂ := ![![0, -1], ![1, 0]]
  have hEq : e7FlipJMat = Matrix.reindex pairEquiv pairEquiv (Matrix.blockDiagonal fun _ : Fin 28 => J2) := by
    apply Matrix.ext; intro i j
    have hi := pairEquiv.apply_symm_apply i; have hj := pairEquiv.apply_symm_apply j
    rw [← hi, ← hj]
    rcases pairEquiv.symm i with ⟨b₁, k₁⟩; rcases pairEquiv.symm j with ⟨b₂, k₂⟩
    simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply, Matrix.blockDiagonal_apply, e7FlipJMat, Matrix.of_apply]
    have hflip : flipPerm (pairEquiv (b₁, k₁)) = pairEquiv (if b₁ = 0 then 1 else 0, k₁) := by
      fin_cases b₁ <;> by_cases hk : k₁.1 = 0
      · have hk0 : k₁ = 0 := Fin.ext hk; subst hk0; rfl
      · simp only [pairEquiv, Equiv.coe_fn_mk, Fin.isValue, ↓reduceIte, flipPerm, hk, freudEquiv, Equiv.coe_fn_symm_mk]
        simp [hk, show k₁.1 < 28 from k₁.2]; omega
      · have hk0 : k₁ = 0 := Fin.ext hk; subst hk0; rfl
      · simp only [pairEquiv, Equiv.coe_fn_mk, Fin.isValue, ↓reduceIte, flipPerm, hk, freudEquiv, Equiv.coe_fn_symm_mk]
        simp [show ¬(k₁.1 + 27 < 28) by omega, show k₁.1 + 27 < 55 by omega]; omega
    simp only [hflip, Equiv.apply_eq_iff_eq, Prod.mk.injEq]
    by_cases hk : k₁ = k₂
    · subst hk; fin_cases b₁ <;> fin_cases b₂
      · simp [J2]
      · simp [J2, flipSign, pairEquiv, k₁.2]
      · by_cases h0 : k₁ = 0
        · subst h0; simp [J2, flipSign, pairEquiv]
        · have hne : k₁.1 ≠ 0 := fun h => h0 (Fin.ext h)
          simp [J2, flipSign, pairEquiv, h0, show ¬(k₁.1 + 27 < 28) by omega]
      · simp [J2]
    · simp [hk]
  rw [hEq, Matrix.det_reindex_self, Matrix.det_blockDiagonal]
  have hJ2 : J2.det = 1 := by rw [Matrix.det_fin_two]; simp [J2]
  simp [hJ2]

theorem e7FlipJ_conj_u1 (φ : ℝ) : e7FlipJ * u1ToE7 φ * e7FlipJ⁻¹ = u1ToE7 (-φ) :=
  Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => freud56_ext <| by
    change toFreud56 ((e7FlipJMat * u1E7Mat φ * e7FlipJMatᴴ) *ᵥ Pi.single j 1) = toFreud56 (u1E7Mat (-φ) *ᵥ Pi.single j 1)
    rw [e7FlipJMat_conjTranspose, Matrix.mul_neg, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      toFreud56_neg, toFreud56_e7FlipJMat_mulVec, u1E7Mat, u1E7Mat, toFreud56_blockFreud56_mulVec,
      toFreud56_blockFreud56_mulVec, toFreud56_e7FlipJMat_mulVec]
    simp [Matrix.smul_mulVec]

/-- `e7FlipJ` realizes the outer charge conjugation `e6ChargeConj` of `CompactE6` as an inner Weyl element in `CompactE7`. -/
theorem e7FlipJ_conj_e6 (g : CompactE6) : e7FlipJ * e6ToE7 g * e7FlipJ⁻¹ = e6ToE7 (e6ChargeConj g) :=
  Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun j => freud56_ext <| by
    change toFreud56 ((e7FlipJMat * blockFreud56 1 g.1.1 (e6ChargeConj g).1.1 1 * e7FlipJMatᴴ) *ᵥ Pi.single j 1) =
      toFreud56 (blockFreud56 1 (e6ChargeConj g).1.1 (e6ChargeConj (e6ChargeConj g)).1.1 1 *ᵥ Pi.single j 1)
    rw [e7FlipJMat_conjTranspose, Matrix.mul_neg, Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      toFreud56_neg, toFreud56_e7FlipJMat_mulVec, toFreud56_blockFreud56_mulVec,
      toFreud56_blockFreud56_mulVec, toFreud56_e7FlipJMat_mulVec, e6ChargeConj_involutive]
    simp [Matrix.mulVec_neg]

/-! ### 3. Concrete Rank-7 Maximal Torus `e7Torus` Matching `CompactE7.e7Char56` -/

/-- Concrete rank-7 maximal torus `e7Torus : ℝ → ℝ → ℝ → (Fin 4 → ℝ) → CompactE7` (`U(1) × T⁶_{E₆} ⊂ CompactE7`). -/
def e7Torus (s α₁ α₂ : ℝ) (θ : Fin 4 → ℝ) : CompactE7 := u1ToE7 s * e6ToE7 (e6Torus α₁ α₂ θ)

def e7TorusHom : Multiplicative (ℝ × ℝ × ℝ × (Fin 4 → ℝ)) →* CompactE7 where
  toFun x := let p := Multiplicative.toAdd x; e7Torus p.1 p.2.1 p.2.2.1 p.2.2.2
  map_one' := by
    change u1ToE7 0 * e6ToE7 (e6Torus 0 0 0) = 1
    rw [u1ToE7_zero, show e6Torus 0 0 0 = 1 from e6TorusHom.map_one, map_one, mul_one]
  map_mul' x y := by
    let p := Multiplicative.toAdd x; let q := Multiplicative.toAdd y
    change u1ToE7 (p.1 + q.1) * e6ToE7 (e6Torus (p.2.1 + q.2.1) (p.2.2.1 + q.2.2.1) (p.2.2.2 + q.2.2.2)) =
      (u1ToE7 p.1 * e6ToE7 (e6Torus p.2.1 p.2.2.1 p.2.2.2)) * (u1ToE7 q.1 * e6ToE7 (e6Torus q.2.1 q.2.2.1 q.2.2.2))
    have h6 : e6Torus (p.2.1 + q.2.1) (p.2.2.1 + q.2.2.1) (p.2.2.2 + q.2.2.2) =
        e6Torus p.2.1 p.2.2.1 p.2.2.2 * e6Torus q.2.1 q.2.2.1 q.2.2.2 :=
      e6TorusHom.map_mul (Multiplicative.ofAdd (p.2.1, p.2.2.1, p.2.2.2)) (Multiplicative.ofAdd (q.2.1, q.2.2.1, q.2.2.2))
    rw [u1ToE7_add, h6, map_mul, mul_assoc, ← mul_assoc (u1ToE7 q.1), u1ToE7_comm_e6ToE7, mul_assoc, ← mul_assoc]

theorem e7Torus_det (s α₁ α₂ : ℝ) (θ : Fin 4 → ℝ) : (e7Torus s α₁ α₂ θ).1.1.det = 1 := by
  change ((u1ToE7 s).1.1 * (e6ToE7 (e6Torus α₁ α₂ θ)).1.1).det = 1
  rw [Matrix.det_mul, u1ToE7_det, e6ToE7_det, mul_one]

theorem e7Torus_hits_negOne : e7Torus Real.pi 0 0 0 = e7NegOne := by
  rw [e7Torus, show e6Torus 0 0 0 = 1 from e6TorusHom.map_one, map_one, mul_one, u1ToE7_pi]

theorem e7Torus_trace_56 (s α₁ α₂ : ℝ) (θ : Fin 4 → ℝ) :
    (e7Torus s α₁ α₂ θ).1.1.trace =
      phaseC (-3 * s) + phaseC s * (e6Torus α₁ α₂ θ).1.1.trace +
      phaseC (-s) * (e6ChargeConj (e6Torus α₁ α₂ θ)).1.1.trace + phaseC (3 * s) := by
  change (u1E7Mat s * blockFreud56 1 (e6Torus α₁ α₂ θ).1.1 (e6ChargeConj (e6Torus α₁ α₂ θ)).1.1 1).trace = _
  rw [u1E7Mat, blockFreud56_mul, blockFreud56_trace, mul_one, mul_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul]

/-- Explicit invertible linear bijection between `(s, α₁, α₂, θ)` and the 7 `CompactE7.e7Char56` angles `ψ`. -/
def e7TorusToAngle (s α₁ α₂ : ℝ) (θ : Fin 4 → ℝ) : Fin 7 → ℝ :=
  let φ := e6TorusToAngle α₁ α₂ θ
  ![φ 0 - 2 * s, φ 1 - 3 * s, φ 2 - 4 * s, φ 3 - 6 * s, φ 4 - 5 * s, φ 5 - 4 * s, -3 * s]

def e7AngleToTorus (ψ : Fin 7 → ℝ) : ℝ × ℝ × ℝ × (Fin 4 → ℝ) :=
  let s := -(ψ 6 / 3)
  let φ : Fin 6 → ℝ := ![ψ 0 + 2 * s, ψ 1 + 3 * s, ψ 2 + 4 * s, ψ 3 + 6 * s, ψ 4 + 5 * s, ψ 5 + 4 * s]
  let p := e6AngleToTorus φ
  (s, p.1, p.2.1, p.2.2)

theorem e7TorusToAngle_e7AngleToTorus (ψ : Fin 7 → ℝ) :
    let p := e7AngleToTorus ψ; e7TorusToAngle p.1 p.2.1 p.2.2.1 p.2.2.2 = ψ := by
  dsimp only [e7AngleToTorus, e7TorusToAngle]
  rw [e6TorusToAngle_e6AngleToTorus]
  ext i; fin_cases i <;> (simp; try ring)

private lemma torusChar_e7TorusToAngle (w : Fin 7 → ℤ) (s α₁ α₂ : ℝ) (θ : Fin 4 → ℝ) :
    torusChar 7 w (e7TorusToAngle s α₁ α₂ θ) =
      phaseC (-(e7ChargeQ w : ℝ) * s) * torusChar 6 (e7Proj6 w) (e6TorusToAngle α₁ α₂ θ) := by
  simp only [torusChar, Fin.prod_univ_seven, Fin.prod_univ_six, ← Complex.exp_add, phaseC]
  congr 1
  simp only [e7TorusToAngle, e7ChargeQ, e7Proj6, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  push_cast; ring

/-- **Exact Character Match (`56`):** the trace of `e7Torus s α₁ α₂ θ` matches `CompactE7.e7Char56` identically. -/
theorem e7Torus_trace_eq_e7Char56 (s α₁ α₂ : ℝ) (θ : Fin 4 → ℝ) :
    (e7Torus s α₁ α₂ θ).1.1.trace = e7Char56 (e7TorusToAngle s α₁ α₂ θ) := by
  have hlmul (c : ℂ) (L : List ℂ) : c * L.sum = (L.map (c * ·)).sum := by
    induction L with | nil => simp | cons a t ih => simp [mul_add, ih]
  have hlstar (L : List ℂ) : star L.sum = (L.map star).sum := by
    induction L with | nil => simp | cons a t ih => simp [ih]
  rw [e7Char56, e7Weights56, List.sum_toFinset _ e7Weights56List_nodup, e7Weights56List]
  simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, List.map_map]
  have hω : torusChar 7 e7Omega6 (e7TorusToAngle s α₁ α₂ θ) = phaseC (-3 * s) := by
    rw [torusChar_e7TorusToAngle, show e7ChargeQ e7Omega6 = 3 by decide,
      show e7Proj6 e7Omega6 = 0 by decide, show torusChar 6 0 (e6TorusToAngle α₁ α₂ θ) = 1 by simp [torusChar]]
    push_cast; ring
  have hmω : torusChar 7 (-e7Omega6) (e7TorusToAngle s α₁ α₂ θ) = phaseC (3 * s) := by
    rw [torusChar_e7TorusToAngle, show e7ChargeQ (-e7Omega6) = -3 by decide,
      show e7Proj6 (-e7Omega6) = 0 by decide, show torusChar 6 0 (e6TorusToAngle α₁ α₂ θ) = 1 by simp [torusChar]]
    push_cast; simp
  have h27 : (CompactE6.e6Weights27List.map ((fun μ => torusChar 7 μ (e7TorusToAngle s α₁ α₂ θ)) ∘ fun x => e7FromE6Q x (-1))).sum =
      phaseC s * CompactE6.e6Char27 (e6TorusToAngle α₁ α₂ θ) := by
    rw [CompactE6.e6Char27, CompactE6.e6Weights27, List.sum_toFinset _ CompactE6.e6Weights27List_nodup, hlmul, List.map_map]
    congr 1; refine List.map_congr_left fun x hx => ?_
    simp only [Function.comp_apply]
    rw [torusChar_e7TorusToAngle, e7Proj6_e7FromE6Q,
      e7ChargeQ_e7FromE6Q (by rw [(CompactE6.e6Weights27_props x (List.mem_toFinset.mpr hx)).2]; decide)]
    push_cast; simp
  have h27bar : (CompactE6.e6Weights27List.map ((fun μ => torusChar 7 μ (e7TorusToAngle s α₁ α₂ θ)) ∘ fun x => e7FromE6Q (-x) 1)).sum =
      phaseC (-s) * CompactE6.e6Char27Bar (e6TorusToAngle α₁ α₂ θ) := by
    rw [show CompactE6.e6Char27Bar (e6TorusToAngle α₁ α₂ θ) = star (CompactE6.e6Char27 (e6TorusToAngle α₁ α₂ θ)) from
        ((CompactE6.e6_chargeConj_outer_aut.2.2.2.2.2.2 _).2.1).symm,
      CompactE6.e6Char27, CompactE6.e6Weights27, List.sum_toFinset _ CompactE6.e6Weights27List_nodup, hlstar, hlmul, List.map_map, List.map_map]
    congr 1; refine List.map_congr_left fun x hx => ?_
    simp only [Function.comp_apply]
    rw [torusChar_e7TorusToAngle, e7Proj6_e7FromE6Q,
      e7ChargeQ_e7FromE6Q (by rw [map_neg, (CompactE6.e6Weights27_props x (List.mem_toFinset.mpr hx)).2]; decide),
      star_torusChar]
    push_cast; simp
  rw [hω, hmω, h27, h27bar, e7Torus_trace_56, e6Torus_trace_eq_e6Char27, e6Torus_chargeConj_trace_eq_e6Char27Bar]
  ring

theorem e7Torus_angle_trace_eq_e7Char56 (ψ : Fin 7 → ℝ) :
    let p := e7AngleToTorus ψ; (e7Torus p.1 p.2.1 p.2.2.1 p.2.2.2).1.1.trace = e7Char56 ψ := by
  dsimp only; rw [e7Torus_trace_eq_e7Char56, e7TorusToAngle_e7AngleToTorus]

end
end EverythingIsALie.CompactLie.E7Group
