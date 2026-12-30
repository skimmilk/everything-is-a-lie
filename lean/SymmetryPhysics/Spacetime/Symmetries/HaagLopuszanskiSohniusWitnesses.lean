/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Symmetries.HaagLopuszanskiSohniusClassification

/-!
# Non-Vacuous `𝒩 = 1` & `𝒩 = 2` HLS Witnesses and Spin-`3/2` Obstruction

Constructs concrete non-vacuous witnesses for the algebraic Haag–Łopuszański–Sohnius
classification (`HaagLopuszanskiSohniusClassification`) and packages them with the explicit
spin-`3/2` counterexample (`HaagLopuszanskiSohniusNoGo`):

1. `canonicalExtendedSuperPoincare`: explicit `𝒩`-extended 4D super-Poincaré algebra with
   arbitrary antisymmetric central charges `c, c̄ : Fin N → Fin N → B` in an abelian internal
   Lie algebra `B`.
2. `n1SuperPoincareExt`: `𝒩 = 1` witness (`B = PUnit`, `M = 1`, `Z = 0`).
3. `n2SuperPoincareExt`: `𝒩 = 2` witness (`B = AbelianC2`, `M = 1`, `Z^{01} = (1, 0) ≠ 0`,
   `Z̄^{01} = (0, 1) ≠ 0`).
4. `hls_classification_witnesses`: verifies all HLS classification hypotheses (reductivity,
   positive-definite anticommutator, Pauli/central-charge brackets) for both `𝒩 = 1` and `𝒩 = 2`,
   alongside the no-go obstruction for spin-`(3/2, 0) ⊕ (0, 3/2)` supercharges.
-/

namespace SymmetryPhysics.Spacetime.Symmetries

open SymmetryPhysics.Spacetime.Wigner
open Complex Matrix
open scoped Matrix BigOperators
attribute [local instance 100] LieRing.ofAssociativeRing

noncomputable section

/-- Abelian Lie algebra structure on `ℂ × ℂ` carrying the `𝒩 = 2` complex central charge `(Z, Z̄)`. -/
@[ext] structure AbelianC2 where
  z : ℂ
  zbar : ℂ

instance : Zero AbelianC2 := ⟨⟨0, 0⟩⟩
instance : Add AbelianC2 := ⟨fun a b => ⟨a.z + b.z, a.zbar + b.zbar⟩⟩
instance : Neg AbelianC2 := ⟨fun a => ⟨-a.z, -a.zbar⟩⟩
instance : Sub AbelianC2 := ⟨fun a b => ⟨a.z - b.z, a.zbar - b.zbar⟩⟩
instance : SMul ℂ AbelianC2 := ⟨fun t a => ⟨t * a.z, t * a.zbar⟩⟩

instance : AddCommGroup AbelianC2 where
  add_assoc _ _ _ := AbelianC2.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add _ := AbelianC2.ext (zero_add _) (zero_add _)
  add_zero _ := AbelianC2.ext (add_zero _) (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := AbelianC2.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm _ _ := AbelianC2.ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg _ _ := AbelianC2.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)

instance : Module ℂ AbelianC2 where
  one_smul _ := AbelianC2.ext (one_mul _) (one_mul _)
  mul_smul _ _ _ := AbelianC2.ext (mul_assoc _ _ _) (mul_assoc _ _ _)
  smul_zero _ := AbelianC2.ext (mul_zero _) (mul_zero _)
  smul_add _ _ _ := AbelianC2.ext (mul_add _ _ _) (mul_add _ _ _)
  add_smul _ _ _ := AbelianC2.ext (add_mul _ _ _) (add_mul _ _ _)
  zero_smul _ := AbelianC2.ext (zero_mul _) (zero_mul _)

instance : LieRing AbelianC2 where
  bracket _ _ := 0
  add_lie _ _ _ := by simp
  lie_add _ _ _ := by simp
  lie_self _ := rfl
  leibniz_lie _ _ _ := by simp

instance : LieAlgebra ℂ AbelianC2 where lie_smul _ _ _ := (smul_zero _).symm
instance : IsLieAbelian AbelianC2 := ⟨fun _ _ => rfl⟩

private def canonicalBracketBF (N : ℕ) (B : Type*) [LieRing B] [LieAlgebra ℂ B] :
    (SuperEven × B) →ₗ[ℂ] ExtendedSuperOdd N →ₗ[ℂ] ExtendedSuperOdd N :=
  LinearMap.mk₂ ℂ (fun X x => extLorentzAct X.1.1 x)
    (fun X Y x => Prod.ext
      (funext fun I => by
        have hL : weylL (X.1.1 + Y.1.1) = weylL X.1.1 + weylL Y.1.1 :=
          congr_arg (fun p : sl2C × sl2C => p.1.1) (lorentzAlgCEquivSL2Prod.map_add X.1.1 Y.1.1)
        simp only [extLorentzAct, Prod.fst_add, Pi.add_apply, hL, Matrix.transpose_add, neg_add, Matrix.add_mulVec])
      (funext fun I => by
        have hR : weylR (X.1.1 + Y.1.1) = weylR X.1.1 + weylR Y.1.1 :=
          congr_arg (fun p : sl2C × sl2C => p.2.1) (lorentzAlgCEquivSL2Prod.map_add X.1.1 Y.1.1)
        simp only [extLorentzAct, Prod.fst_add, Prod.snd_add, Pi.add_apply, hR, Matrix.add_mulVec]))
    (fun t X x => Prod.ext
      (funext fun I => by
        have hL : weylL (t • X.1.1) = t • weylL X.1.1 :=
          congr_arg (fun p : sl2C × sl2C => p.1.1) (lorentzAlgCEquivSL2Prod.map_smul t X.1.1)
        simp only [extLorentzAct, Prod.smul_fst, Pi.smul_apply, hL, Matrix.transpose_smul,
          Matrix.neg_mulVec, Matrix.smul_mulVec, smul_neg])
      (funext fun I => by
        have hR : weylR (t • X.1.1) = t • weylR X.1.1 :=
          congr_arg (fun p : sl2C × sl2C => p.2.1) (lorentzAlgCEquivSL2Prod.map_smul t X.1.1)
        simp only [extLorentzAct, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, hR, Matrix.smul_mulVec]))
    (fun X x y => Prod.ext
      (funext fun I => by simp [extLorentzAct, Matrix.mulVec_add])
      (funext fun I => by simp [extLorentzAct, Matrix.mulVec_add]))
    (fun t X x => Prod.ext
      (funext fun I => by simp [extLorentzAct, Matrix.mulVec_smul])
      (funext fun I => by simp [extLorentzAct, Matrix.mulVec_smul]))

private def canonicalAnticommFF (N : ℕ) (B : Type*) [LieRing B] [LieAlgebra ℂ B]
    (c cbar : Fin N → Fin N → B) :
    ExtendedSuperOdd N →ₗ[ℂ] ExtendedSuperOdd N →ₗ[ℂ] (SuperEven × B) :=
  LinearMap.mk₂ ℂ
    (fun x y =>
      ((0, fun τ => 2 * ∑ I : Fin N,
          (dotProduct (x.1 I) (pauliSigmaBar τ *ᵥ y.2 I) + dotProduct (y.1 I) (pauliSigmaBar τ *ᵥ x.2 I))),
       (∑ I : Fin N, ∑ J : Fin N, (x.1 I 0 * y.1 J 1 - x.1 I 1 * y.1 J 0) • c I J) +
       (∑ I : Fin N, ∑ J : Fin N, (x.2 I 0 * y.2 J 1 - x.2 I 1 * y.2 J 0) • cbar I J)))
    (fun x₁ x₂ y => Prod.ext
      (Prod.ext (by simp) (funext fun τ => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.mulVec_add, dotProduct_add,
          add_dotProduct, Finset.sum_add_distrib, mul_add]
        ring_nf))
      (by
        have h1 (I J : Fin N) : ((x₁.1 I 0 + x₂.1 I 0) * y.1 J 1 - (x₁.1 I 1 + x₂.1 I 1) * y.1 J 0) • c I J =
            (x₁.1 I 0 * y.1 J 1 - x₁.1 I 1 * y.1 J 0) • c I J + (x₂.1 I 0 * y.1 J 1 - x₂.1 I 1 * y.1 J 0) • c I J := by
          rw [← add_smul]; congr 1; ring
        have h2 (I J : Fin N) : ((x₁.2 I 0 + x₂.2 I 0) * y.2 J 1 - (x₁.2 I 1 + x₂.2 I 1) * y.2 J 0) • cbar I J =
            (x₁.2 I 0 * y.2 J 1 - x₁.2 I 1 * y.2 J 0) • cbar I J + (x₂.2 I 0 * y.2 J 1 - x₂.2 I 1 * y.2 J 0) • cbar I J := by
          rw [← add_smul]; congr 1; ring
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, h1, h2, Finset.sum_add_distrib]; abel))
    (fun t x y => Prod.ext
      (Prod.ext (by simp) (funext fun τ => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.mulVec_smul, dotProduct_smul,
          smul_dotProduct, smul_eq_mul, ← mul_add, ← Finset.mul_sum]; ring))
      (by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, smul_add,
          Finset.smul_sum, smul_smul]
        congr 1 <;> refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by congr 1; ring))
    (fun x y₁ y₂ => Prod.ext
      (Prod.ext (by simp) (funext fun τ => by
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Matrix.mulVec_add, dotProduct_add,
          add_dotProduct, Finset.sum_add_distrib, mul_add]
        ring_nf))
      (by
        have h1 (I J : Fin N) : (x.1 I 0 * (y₁.1 J 1 + y₂.1 J 1) - x.1 I 1 * (y₁.1 J 0 + y₂.1 J 0)) • c I J =
            (x.1 I 0 * y₁.1 J 1 - x.1 I 1 * y₁.1 J 0) • c I J + (x.1 I 0 * y₂.1 J 1 - x.1 I 1 * y₂.1 J 0) • c I J := by
          rw [← add_smul]; congr 1; ring
        have h2 (I J : Fin N) : (x.2 I 0 * (y₁.2 J 1 + y₂.2 J 1) - x.2 I 1 * (y₁.2 J 0 + y₂.2 J 0)) • cbar I J =
            (x.2 I 0 * y₁.2 J 1 - x.2 I 1 * y₁.2 J 0) • cbar I J + (x.2 I 0 * y₂.2 J 1 - x.2 I 1 * y₂.2 J 0) • cbar I J := by
          rw [← add_smul]; congr 1; ring
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, h1, h2, Finset.sum_add_distrib]; abel))
    (fun t x y => Prod.ext
      (Prod.ext (by simp) (funext fun τ => by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, Matrix.mulVec_smul, dotProduct_smul,
          smul_dotProduct, smul_eq_mul, ← mul_add, ← Finset.mul_sum]; ring))
      (by
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, smul_add,
          Finset.smul_sum, smul_smul]
        congr 1 <;> refine Finset.sum_congr rfl fun I _ => Finset.sum_congr rfl fun J _ => by congr 1; ring))

private lemma canonicalSuperJacobi_BFF {N : ℕ} {B : Type*} [LieRing B] [LieAlgebra ℂ B] [IsLieAbelian B]
    (c cbar : Fin N → Fin N → B) (X : SuperEven × B) (x y : ExtendedSuperOdd N) :
    bracketEven X (canonicalAnticommFF N B c cbar x y) =
      canonicalAnticommFF N B c cbar (canonicalBracketBF N B X x) y +
      canonicalAnticommFF N B c cbar x (canonicalBracketBF N B X y) := by
  refine Prod.ext (Prod.ext (by simp [bracketEven, bracketBB, canonicalAnticommFF]) (funext fun τ => ?_)) ?_
  · have h1 (I : Fin N) :
        (X.1.1.1 *ᵥ fun ρ => 2 * (dotProduct (x.1 I) (pauliSigmaBar ρ *ᵥ y.2 I) +
          dotProduct (y.1 I) (pauliSigmaBar ρ *ᵥ x.2 I))) τ =
        2 * (dotProduct (-(weylL X.1.1)ᵀ *ᵥ x.1 I) (pauliSigmaBar τ *ᵥ y.2 I) +
             dotProduct (y.1 I) (pauliSigmaBar τ *ᵥ (weylR X.1.1 *ᵥ x.2 I))) +
        2 * (dotProduct (x.1 I) (pauliSigmaBar τ *ᵥ (weylR X.1.1 *ᵥ y.2 I)) +
             dotProduct (-(weylL X.1.1)ᵀ *ᵥ y.1 I) (pauliSigmaBar τ *ᵥ x.2 I)) := by
      have h := congr_fun (congr_arg Prod.snd (superJacobi_BFF X.1 (x.1 I, x.2 I) (y.1 I, y.2 I))) τ
      simpa [bracketBB, anticommFF, bracketBF, Matrix.zero_mulVec] using h
    simp only [bracketEven, bracketBB, canonicalAnticommFF, canonicalBracketBF, LinearMap.mk₂_apply,
      extLorentzAct, Prod.fst_add, Prod.snd_add, Pi.add_apply, ZeroMemClass.coe_zero,
      Matrix.zero_mulVec, sub_zero]
    have hsum : (X.1.1.1 *ᵥ fun ρ => 2 * ∑ I : Fin N,
        (dotProduct (x.1 I) (pauliSigmaBar ρ *ᵥ y.2 I) + dotProduct (y.1 I) (pauliSigmaBar ρ *ᵥ x.2 I))) τ =
        ∑ I : Fin N, (X.1.1.1 *ᵥ fun ρ => 2 *
          (dotProduct (x.1 I) (pauliSigmaBar ρ *ᵥ y.2 I) + dotProduct (y.1 I) (pauliSigmaBar ρ *ᵥ x.2 I))) τ := by
      simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
    rw [hsum]; simp_rw [h1]; rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  · have htr_inv (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.trace = 0) (u v : Fin 2 → ℂ) :
        ((M *ᵥ u) 0 * v 1 - (M *ᵥ u) 1 * v 0) + (u 0 * (M *ᵥ v) 1 - u 1 * (M *ᵥ v) 0) = 0 := by
      have ht : M 1 1 = -M 0 0 := eq_neg_of_add_eq_zero_right (by simpa [Matrix.trace_fin_two] using hM)
      simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, ht]; ring
    have htrL : (-(weylL X.1.1)ᵀ).trace = 0 := by
      rw [Matrix.trace_neg, Matrix.trace_transpose]
      exact neg_eq_zero.mpr (lorentzAlgCEquivSL2Prod X.1.1).1.2
    have htrR : (weylR X.1.1).trace = 0 := (lorentzAlgCEquivSL2Prod X.1.1).2.2
    simp only [bracketEven, canonicalAnticommFF, canonicalBracketBF, LinearMap.mk₂_apply, extLorentzAct,
      Prod.snd_add, trivial_lie_zero]
    symm
    have h1 (I J : Fin N) :
        (((-(weylL X.1.1)ᵀ *ᵥ x.1 I) 0 * y.1 J 1 - (-(weylL X.1.1)ᵀ *ᵥ x.1 I) 1 * y.1 J 0) +
         (x.1 I 0 * (-(weylL X.1.1)ᵀ *ᵥ y.1 J) 1 - x.1 I 1 * (-(weylL X.1.1)ᵀ *ᵥ y.1 J) 0)) • c I J = 0 := by
      rw [htr_inv _ htrL, zero_smul]
    have h2 (I J : Fin N) :
        (((weylR X.1.1 *ᵥ x.2 I) 0 * y.2 J 1 - (weylR X.1.1 *ᵥ x.2 I) 1 * y.2 J 0) +
         (x.2 I 0 * (weylR X.1.1 *ᵥ y.2 J) 1 - x.2 I 1 * (weylR X.1.1 *ᵥ y.2 J) 0)) • cbar I J = 0 := by
      rw [htr_inv _ htrR, zero_smul]
    calc _ = (∑ I : Fin N, ∑ J : Fin N,
              (((-(weylL X.1.1)ᵀ *ᵥ x.1 I) 0 * y.1 J 1 - (-(weylL X.1.1)ᵀ *ᵥ x.1 I) 1 * y.1 J 0) +
               (x.1 I 0 * (-(weylL X.1.1)ᵀ *ᵥ y.1 J) 1 - x.1 I 1 * (-(weylL X.1.1)ᵀ *ᵥ y.1 J) 0)) • c I J) +
             (∑ I : Fin N, ∑ J : Fin N,
              (((weylR X.1.1 *ᵥ x.2 I) 0 * y.2 J 1 - (weylR X.1.1 *ᵥ x.2 I) 1 * y.2 J 0) +
               (x.2 I 0 * (weylR X.1.1 *ᵥ y.2 J) 1 - x.2 I 1 * (weylR X.1.1 *ᵥ y.2 J) 0)) • cbar I J) := by
          simp only [add_smul, Finset.sum_add_distrib]; abel
      _ = 0 := by simp only [h1, h2, Finset.sum_const_zero, add_zero]

/-- Canonical `𝒩`-extended super-Poincaré algebra with central charges `c, c̄ : Fin N → Fin N → B`
(in an abelian internal algebra `B`), `{Q_α^I, Q̄_{β̇}^J} = 2 δ_{I J} σ̄^μ_{αβ̇} P_μ`,
`{Q_α^I, Q_β^J} = ε_{αβ} c_{I J}`, `{Q̄_{α̇}^I, Q̄_{β̇}^J} = ε_{α̇β̇} c̄_{I J}`. -/
def canonicalExtendedSuperPoincare (N : ℕ) (B : Type*) [LieRing B] [LieAlgebra ℂ B] [IsLieAbelian B]
    (c cbar : Fin N → Fin N → B)
    (hc : ∀ I J, c I J = -c J I) (hcbar : ∀ I J, cbar I J = -cbar J I) :
    PoincareSuperExt B (ExtendedSuperOdd N) where
  bracketBF := canonicalBracketBF N B
  anticommFF := canonicalAnticommFF N B c cbar
  anticommFF_symm := fun x y => Prod.ext
    (Prod.ext rfl (funext fun τ => by
      simp only [canonicalAnticommFF, LinearMap.mk₂_apply]
      congr 1; exact Finset.sum_congr rfl fun I _ => add_comm _ _))
    (by
      have hswap (f : Fin N → Fin 2 → ℂ) (g : Fin N → Fin 2 → ℂ) (z : Fin N → Fin N → B)
          (hz : ∀ I J, z I J = -z J I) :
          ∑ I : Fin N, ∑ J : Fin N, (f I 0 * g J 1 - f I 1 * g J 0) • z I J =
          ∑ I : Fin N, ∑ J : Fin N, (g I 0 * f J 1 - g I 1 * f J 0) • z I J := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun J _ => Finset.sum_congr rfl fun I _ => by
          rw [hz I J, smul_neg, ← neg_smul]; congr 1; ring
      exact congr_arg₂ (· + ·) (hswap x.1 y.1 c hc) (hswap x.2 y.2 cbar hcbar))
  superJacobi_BBF := fun X Y x => by
    have hL : weylL ⁅X.1.1, Y.1.1⁆ = weylL X.1.1 * weylL Y.1.1 - weylL Y.1.1 * weylL X.1.1 :=
      congr_arg (fun p : sl2C × sl2C => p.1.1) (lorentzAlgCEquivSL2Prod.map_lie X.1.1 Y.1.1)
    have hR : weylR ⁅X.1.1, Y.1.1⁆ = weylR X.1.1 * weylR Y.1.1 - weylR Y.1.1 * weylR X.1.1 :=
      congr_arg (fun p : sl2C × sl2C => p.2.1) (lorentzAlgCEquivSL2Prod.map_lie X.1.1 Y.1.1)
    refine Prod.ext (funext fun I => ?_) (funext fun I => ?_)
    · change -(weylL X.1.1)ᵀ *ᵥ (-(weylL Y.1.1)ᵀ *ᵥ x.1 I) - -(weylL Y.1.1)ᵀ *ᵥ (-(weylL X.1.1)ᵀ *ᵥ x.1 I) =
        -(weylL ⁅X.1.1, Y.1.1⁆)ᵀ *ᵥ x.1 I
      rw [hL, Matrix.transpose_sub, Matrix.transpose_mul, Matrix.transpose_mul, neg_sub, Matrix.sub_mulVec]
      simp only [Matrix.neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.neg_mul, neg_neg]
    · change weylR X.1.1 *ᵥ (weylR Y.1.1 *ᵥ x.2 I) - weylR Y.1.1 *ᵥ (weylR X.1.1 *ᵥ x.2 I) =
        weylR ⁅X.1.1, Y.1.1⁆ *ᵥ x.2 I
      rw [hR]; simp only [Matrix.mulVec_mulVec, Matrix.sub_mulVec]
  superJacobi_BFF := canonicalSuperJacobi_BFF c cbar
  superJacobi_FFF := fun x y z => by
    have h0 (u : ExtendedSuperOdd N) : extLorentzAct 0 u = 0 :=
      Prod.ext (funext fun _ => by simp [extLorentzAct, weylL]) (funext fun _ => by simp [extLorentzAct, weylR])
    simp only [canonicalBracketBF, canonicalAnticommFF, LinearMap.mk₂_apply, h0, add_zero]
  conj := extConj
  conj_involutive := extConj_involutive
  conj_real_lorentz := extConj_real_lorentz

/-- Concrete `𝒩 = 1` super-Poincaré algebra (`B = Unit`, `M = 1`, `Z = 0`). -/
def n1SuperPoincareExt : PoincareSuperExt Unit (ExtendedSuperOdd 1) :=
  canonicalExtendedSuperPoincare 1 Unit (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => rfl) (fun _ _ => rfl)

/-- Concrete `𝒩 = 2` super-Poincaré algebra with nonzero complex central charge `Z^{01} = (1, 0)`
and conjugate central charge `Z̄^{01} = (0, 1)` in `AbelianC2`. -/
def n2SuperPoincareExt : PoincareSuperExt AbelianC2 (ExtendedSuperOdd 2) :=
  canonicalExtendedSuperPoincare 2 AbelianC2
    (fun I J => ⟨eps2 I J, 0⟩) (fun I J => ⟨0, eps2 I J⟩)
    (fun I J => AbelianC2.ext (eps2_antisymm J I) neg_zero.symm)
    (fun I J => AbelianC2.ext neg_zero.symm (eps2_antisymm J I))

/-- **Non-Vacuous `𝒩 = 1` and `𝒩 = 2` HLS Witnesses & Spin-`3/2` Obstruction Summary:**
1. `n1SuperPoincareExt` satisfies all HLS hypotheses with `M = 1` and `Z = 0`;
2. `n2SuperPoincareExt` satisfies all HLS hypotheses with `M = 1`, `Z^{01} ≠ 0`, and strictly
   central `Z^{IJ}`;
3. No positive-definite `PoincareSuperExt` can exist on spin-`(3/2, 0) ⊕ (0, 3/2)` (`Spin32Odd`). -/
theorem hls_classification_witnesses :
    (IsReductiveLieAlg Unit ∧
      n1SuperPoincareExt.anticommFF (extQ 0 0) (extQBar 0 0) = evenP (fun τ => 2 * pauliSigmaBar τ 0 0) ∧
      n1SuperPoincareExt.anticommFF (extQ 0 0) (extQ 0 1) = 0 ∧
      ∀ x : ExtendedSuperOdd 1, n1SuperPoincareExt.anticommFF x (n1SuperPoincareExt.conj x) = 0 → x = 0) ∧
    (IsReductiveLieAlg AbelianC2 ∧
      n2SuperPoincareExt.anticommFF (extQ 0 0) (extQBar 0 0) = evenP (fun τ => 2 * pauliSigmaBar τ 0 0) ∧
      n2SuperPoincareExt.anticommFF (extQ 0 0) (extQ 1 1) ≠ 0 ∧
      ∀ x : ExtendedSuperOdd 2, n2SuperPoincareExt.anticommFF x (n2SuperPoincareExt.conj x) = 0 → x = 0) ∧
    (∀ (B : Type) [LieRing B] [LieAlgebra ℂ B] (S : PoincareSuperExt B Spin32Odd),
      (∀ L x, S.bracketBF (evenM L) x = spin32LorentzAct L x) →
      ¬ (∀ x : Spin32Odd, S.anticommFF x (S.conj x) = 0 → x = 0)) := by
  have hpos_canon {N : ℕ} {B : Type} [LieRing B] [LieAlgebra ℂ B] [IsLieAbelian B]
      (c cbar : Fin N → Fin N → B) (hc : ∀ I J, c I J = -c J I) (hcbar : ∀ I J, cbar I J = -cbar J I)
      (x : ExtendedSuperOdd N)
      (h0 : (canonicalExtendedSuperPoincare N B c cbar hc hcbar).anticommFF x
        ((canonicalExtendedSuperPoincare N B c cbar hc hcbar).conj x) = 0) : x = 0 := by
    have hτ0 := congr_arg Complex.re (congr_fun (congr_arg (fun Y : SuperEven × B => Y.1.2) h0) 0)
    have hsum : (∑ I : Fin N, (‖x.1 I 0‖ ^ 2 + ‖x.1 I 1‖ ^ 2 + ‖x.2 I 0‖ ^ 2 + ‖x.2 I 1‖ ^ 2)) = 0 := by
      simp only [canonicalExtendedSuperPoincare, canonicalAnticommFF, LinearMap.mk₂_apply, extConj,
        LinearMap.coe_mk, AddHom.coe_mk, dotProduct, Matrix.mulVec, pauliSigmaBar, pauliSigma, etaDiag,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_one, one_smul,
        Matrix.of_apply, one_mul, zero_mul, add_zero, zero_add, Prod.fst_zero, Prod.snd_zero,
        Pi.zero_apply, Complex.zero_re] at hτ0
      have hre_term (z : ℂ) : (z * star z).re = ‖z‖ ^ 2 := by
        rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hre_term' (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
        rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
      have hmul2 : 2 * ∑ I : Fin N, (‖x.1 I 0‖ ^ 2 + ‖x.1 I 1‖ ^ 2 + ‖x.2 I 0‖ ^ 2 + ‖x.2 I 1‖ ^ 2) = 0 := by
        rw [← hτ0, show (2 : ℂ) = ((2 : ℝ) : ℂ) by norm_num, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
        congr 1; refine Finset.sum_congr rfl fun I _ => ?_
        simp only [Complex.add_re, hre_term, hre_term']; ring
      linarith
    have hzeroI (I : Fin N) : ‖x.1 I 0‖ ^ 2 + ‖x.1 I 1‖ ^ 2 + ‖x.2 I 0‖ ^ 2 + ‖x.2 I 1‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun J _ => by positivity).mp hsum I (Finset.mem_univ I)
    refine Prod.ext (funext fun I => funext fun α => ?_) (funext fun I => funext fun α => ?_)
    · have hI := hzeroI I
      match α with
      | 0 => exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖x.1 I 0‖, sq_nonneg ‖x.1 I 1‖, sq_nonneg ‖x.2 I 0‖, sq_nonneg ‖x.2 I 1‖]))
      | 1 => exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖x.1 I 0‖, sq_nonneg ‖x.1 I 1‖, sq_nonneg ‖x.2 I 0‖, sq_nonneg ‖x.2 I 1‖]))
    · have hI := hzeroI I
      match α with
      | 0 => exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖x.1 I 0‖, sq_nonneg ‖x.1 I 1‖, sq_nonneg ‖x.2 I 0‖, sq_nonneg ‖x.2 I 1‖]))
      | 1 => exact norm_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg ‖x.1 I 0‖, sq_nonneg ‖x.1 I 1‖, sq_nonneg ‖x.2 I 0‖, sq_nonneg ‖x.2 I 1‖]))
  refine ⟨⟨isReductiveLieAlg_of_isLieAbelian Unit, ?_, ?_, hpos_canon _ _ _ _⟩,
          ⟨isReductiveLieAlg_of_isLieAbelian AbelianC2, ?_, ?_, hpos_canon _ _ _ _⟩,
          fun _ _ _ S hact => (spin_three_halves_supercharge_obstruction S hact).2⟩
  · refine Prod.ext (Prod.ext rfl (funext fun τ => ?_)) rfl
    simp [n1SuperPoincareExt, canonicalExtendedSuperPoincare, canonicalAnticommFF, extQ, extQBar, evenP,
      dotProduct, Matrix.mulVec, Fin.sum_univ_two]
  · refine Prod.ext (Prod.ext rfl (funext fun τ => ?_)) rfl
    simp [n1SuperPoincareExt, canonicalExtendedSuperPoincare, canonicalAnticommFF, extQ]
  · refine Prod.ext (Prod.ext rfl (funext fun τ => ?_)) ?_
    · simp [n2SuperPoincareExt, canonicalExtendedSuperPoincare, canonicalAnticommFF, extQ, extQBar, evenP,
        dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    · simp [n2SuperPoincareExt, canonicalExtendedSuperPoincare, canonicalAnticommFF, extQ, extQBar, evenP]
  · intro h0
    have h1 := congr_arg (fun Y : SuperEven × AbelianC2 => Y.2) h0
    simp only [n2SuperPoincareExt, canonicalExtendedSuperPoincare, canonicalAnticommFF, LinearMap.mk₂_apply,
      extQ, Fin.sum_univ_two, Pi.zero_apply, Pi.single_apply, Fin.isValue, zero_ne_one, one_ne_zero,
      ↓reduceIte, mul_zero, mul_one, sub_zero, sub_self, eps2, Prod.snd_zero, zero_smul, one_smul,
      add_zero, zero_add] at h1
    exact one_ne_zero (congr_arg AbelianC2.z h1)

end
end SymmetryPhysics.Spacetime.Symmetries
