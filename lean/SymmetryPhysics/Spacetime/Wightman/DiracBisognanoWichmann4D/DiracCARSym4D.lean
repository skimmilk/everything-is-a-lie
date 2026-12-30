/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D.DiracCAROps4D

/-!
# Klein Twist, Modular Conjugation, Boost Automorphism & Twisted Locality on CAR Operators

Constructs the bounded operator automorphisms `kleinConj m A := Z A Z*`,
`kleinConjInv m A := Z* A Z`, `parityConj m A := (-1)^F A (-1)^F`,
`diracConjByJ hm A := J A J`, and `diracBoostAut hm t A := U(Λ₁(t)) A U(Λ₁(-t))` on
`FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m`, and proves:

1. **Klein-Twist Law (`kleinConj_carFieldOp`):** `Z B(h) Z* = (-I) B(h) (-1)^F`.
2. **Modular Conjugation (`diracConjByJ_carFieldOp`):** `J B(h) J = Z B(Θ₁ piRotX1₁ h) Z*`.
3. **Boost Covariance (`diracBoostAut_carFieldOp`):** `α_t(B(h)) = B(U₁(Λ₁(t)) h)`.
4. **Twisted Locality (`carFieldOp_twisted_comm_of_re_zero`):**
   `Re ⟪h₁, h₂⟫ = 0 ⇒ [B(h₁), Z B(h₂) Z*] = 0`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Set
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal

noncomputable section

/-! ### Polymorphic Hilbert-Space Automorphism & Operator-Algebra Helpers -/

private lemma hilbert_conj_unitary_adjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (U V : H ≃ₗᵢ[ℂ] H) (hUV : ∀ x, U (V x) = x) (hVU : ∀ x, V (U x) = x)
    (A T Tadj : H →L[ℂ] H)
    (hT : ∀ x, T x = U (A (V x))) (hTadj : ∀ x, Tadj x = U (A.adjoint (V x))) :
    T.adjoint = Tadj := by
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, hT, hTadj,
    ← V.inner_map_map, hVU, ← ContinuousLinearMap.adjoint_inner_right, ← U.inner_map_map, hUV]

private lemma hilbert_conj_antiunitary_adjoint {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (J : H ≃ₗᵢ⋆[ℂ] H) (hJ2 : ∀ x, J (J x) = x)
    (hJinner : ∀ u v, ⟪J u, J v⟫_ℂ = ⟪v, u⟫_ℂ)
    (A T Tadj : H →L[ℂ] H)
    (hT : ∀ x, T x = J (A (J x))) (hTadj : ∀ x, Tadj x = J (A.adjoint (J x))) :
    T.adjoint = Tadj := by
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [ContinuousLinearMap.adjoint_inner_right, hT, hTadj]
  have h1 : ⟪J (A (J x)), y⟫_ℂ = ⟪J y, A (J x)⟫_ℂ := by
    have := hJinner (A (J x)) (J y); simpa [hJ2 y] using this
  have h2 : ⟪A.adjoint (J y), J x⟫_ℂ = ⟪x, J (A.adjoint (J y))⟫_ℂ := by
    have := hJinner (J (A.adjoint (J y))) x; simpa [hJ2] using this
  rw [h1, ← ContinuousLinearMap.adjoint_inner_left, h2]

private lemma hilbert_zero_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) : (0 : ℂ) • A = 0 := zero_smul ℂ A

private lemma hilbert_conj_car_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (c : ℂ) (A B P : H →L[ℂ] H) :
    c • A.comp P + c • B.comp P = c • (A + B).comp P := by
  rw [ContinuousLinearMap.add_comp, smul_add]

private lemma hilbert_twisted_comm_step {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (c : ℂ) (A B P : H →L[ℂ] H)
    (hP : P.comp A = -(A.comp P)) (hAB : A.comp B + B.comp A = 0) :
    A.comp (c • B.comp P) = (c • B.comp P).comp A := by
  have heq : A.comp B = -(B.comp A) := eq_neg_of_add_eq_zero_left hAB
  rw [ContinuousLinearMap.comp_smul, ContinuousLinearMap.smul_comp, ← ContinuousLinearMap.comp_assoc,
    ContinuousLinearMap.comp_assoc B, hP, ContinuousLinearMap.comp_neg, ← ContinuousLinearMap.comp_assoc,
    heq, ContinuousLinearMap.neg_comp]

private lemma hilbert_adjoint_eq_conj {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {F : (H →L[ℂ] H) → (H →L[ℂ] H)} (hFadj : ∀ X, (F X).adjoint = F X.adjoint)
    {A B C D : H →L[ℂ] H} (hAB : A.adjoint = B) (hCD : C.adjoint = D) (hFA : F A = C) :
    F B = D := by
  rw [← hAB, ← hFadj, hFA, hCD]

/-! ### Bounded Automorphisms on `FermionicFockHilbert m` -/

/-- Klein-twist automorphism `kleinConj m A := Z A Z*` and its inverse `Z* A Z`. -/
def kleinConj (m : ℝ) (A : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m) :
    FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m :=
  (diracKleinTwistFock m).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.comp (diracKleinTwistFock m).symm.toContinuousLinearEquiv.toContinuousLinearMap)

def kleinConjInv (m : ℝ) (A : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m) :
    FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m :=
  (diracKleinTwistFock m).symm.toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.comp (diracKleinTwistFock m).toContinuousLinearEquiv.toContinuousLinearMap)

/-- Parity automorphism `parityConj m A := (-1)^F A (-1)^F`. -/
def parityConj (m : ℝ) (A : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m) :
    FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m :=
  (fermionParityOp m).toContinuousLinearMap.comp
    (A.comp (fermionParityOp m).toContinuousLinearMap)

/-- Modular conjugation `diracConjByJ hm A := J A J` (`ℂ`-linear *-automorphism). -/
def diracConjByJ {m : ℝ} (hm : 0 < m) (A : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m) :
    FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m :=
  LinearMap.mkContinuous
    { toFun := fun Ψ => diracWedgeConjFock hm (A (diracWedgeConjFock hm Ψ))
      map_add' := fun x y => by simp
      map_smul' := fun c x => by simp [map_smulₛₗ] }
    ‖A‖ fun Ψ => by
      change ‖diracWedgeConjFock hm (A (diracWedgeConjFock hm Ψ))‖ ≤ ‖A‖ * ‖Ψ‖
      rw [(diracWedgeConjFock hm).norm_map]
      exact (A.le_opNorm _).trans_eq (by rw [(diracWedgeConjFock hm).norm_map])

/-- Boost automorphism `diracBoostAut hm t A := U(Λ₁(t)) A U(Λ₁(-t))`. -/
def diracBoostAut {m : ℝ} (hm : 0 < m) (t : ℝ)
    (A : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m) :
    FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m :=
  (diracBoostFock hm t).toContinuousLinearEquiv.toContinuousLinearMap.comp
    (A.comp (diracBoostFock hm (-t)).toContinuousLinearEquiv.toContinuousLinearMap)

@[simp] lemma kleinConj_apply (m : ℝ) (A : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m)
    (Ψ : FermionicFockHilbert m) :
    kleinConj m A Ψ = diracKleinTwistFock m (A ((diracKleinTwistFock m).symm Ψ)) := rfl
@[simp] lemma kleinConjInv_apply (m : ℝ) (A : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m)
    (Ψ : FermionicFockHilbert m) :
    kleinConjInv m A Ψ = (diracKleinTwistFock m).symm (A (diracKleinTwistFock m Ψ)) := rfl
@[simp] lemma parityConj_apply (m : ℝ) (A : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m)
    (Ψ : FermionicFockHilbert m) :
    parityConj m A Ψ = fermionParityOp m (A (fermionParityOp m Ψ)) := rfl
@[simp] lemma diracConjByJ_apply {m : ℝ} (hm : 0 < m)
    (A : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m) (Ψ : FermionicFockHilbert m) :
    diracConjByJ hm A Ψ = diracWedgeConjFock hm (A (diracWedgeConjFock hm Ψ)) := rfl
@[simp] lemma diracBoostAut_apply {m : ℝ} (hm : 0 < m) (t : ℝ)
    (A : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m) (Ψ : FermionicFockHilbert m) :
    diracBoostAut hm t A Ψ = diracBoostFock hm t (A (diracBoostFock hm (-t) Ψ)) := rfl

lemma kleinConj_comp (m : ℝ) (A B : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m) :
    kleinConj m (A.comp B) = (kleinConj m A).comp (kleinConj m B) :=
  ContinuousLinearMap.ext fun Ψ => by simp
lemma kleinConj_kleinConjInv (m : ℝ) (A : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m) :
    kleinConj m (kleinConjInv m A) = A :=
  ContinuousLinearMap.ext fun Ψ => by simp
lemma kleinConjInv_kleinConj (m : ℝ) (A : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m) :
    kleinConjInv m (kleinConj m A) = A :=
  ContinuousLinearMap.ext fun Ψ => by simp
lemma kleinConj_kleinConj (m : ℝ) (A : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m) :
    kleinConj m (kleinConj m A) = parityConj m A :=
  ContinuousLinearMap.ext fun Ψ => by
    have hinv : (diracKleinTwistFock m).symm ((diracKleinTwistFock m).symm Ψ) = fermionParityOp m Ψ := by
      refine (diracKleinTwistFock m).injective ((diracKleinTwistFock m).injective ?_)
      rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.apply_symm_apply,
        diracKleinTwistFock_sq, fermionParityOp_involutive]
    simp [kleinConj_apply, parityConj_apply, diracKleinTwistFock_sq, hinv]
lemma kleinConj_adjoint (m : ℝ) (A : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m) :
    (kleinConj m A).adjoint = kleinConj m A.adjoint :=
  hilbert_conj_unitary_adjoint (diracKleinTwistFock m) (diracKleinTwistFock m).symm
    (LinearIsometryEquiv.apply_symm_apply _) (LinearIsometryEquiv.symm_apply_apply _)
    A (kleinConj m A) (kleinConj m A.adjoint) (fun _ => rfl) (fun _ => rfl)

lemma diracConjByJ_involutive {m : ℝ} (hm : 0 < m)
    (A : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m) :
    diracConjByJ hm (diracConjByJ hm A) = A :=
  ContinuousLinearMap.ext fun Ψ => by simp [diracWedgeConjFock_involutive]
lemma diracConjByJ_comp {m : ℝ} (hm : 0 < m)
    (A B : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m) :
    diracConjByJ hm (A.comp B) = (diracConjByJ hm A).comp (diracConjByJ hm B) :=
  ContinuousLinearMap.ext fun Ψ => by simp [diracWedgeConjFock_involutive]
lemma diracConjByJ_adjoint {m : ℝ} (hm : 0 < m)
    (A : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m) :
    (diracConjByJ hm A).adjoint = diracConjByJ hm A.adjoint :=
  hilbert_conj_antiunitary_adjoint (diracWedgeConjFock hm) (diracWedgeConjFock_involutive hm)
    (diracWedgeConjFock_inner hm)
    A (diracConjByJ hm A) (diracConjByJ hm A.adjoint) (fun _ => rfl) (fun _ => rfl)

lemma diracBoostAut_comp {m : ℝ} (hm : 0 < m) (t : ℝ)
    (A B : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m) :
    diracBoostAut hm t (A.comp B) = (diracBoostAut hm t A).comp (diracBoostAut hm t B) :=
  ContinuousLinearMap.ext fun Ψ => by
    simp only [diracBoostAut_apply, ContinuousLinearMap.comp_apply, ← diracBoostFock_add, neg_add_cancel, diracBoostFock_zero]
lemma diracBoostAut_add_param {m : ℝ} (hm : 0 < m) (s t : ℝ)
    (A : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m) :
    diracBoostAut hm s (diracBoostAut hm t A) = diracBoostAut hm (s + t) A :=
  ContinuousLinearMap.ext fun Ψ => by
    simp only [diracBoostAut_apply, ← diracBoostFock_add, neg_add_rev, add_comm]
lemma diracBoostAut_zero_param {m : ℝ} (hm : 0 < m)
    (A : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m) : diracBoostAut hm 0 A = A :=
  ContinuousLinearMap.ext fun Ψ =>
    (diracBoostFock_zero hm _).trans
      (congr_arg A ((congr_arg (fun s => diracBoostFock hm s Ψ) neg_zero).trans (diracBoostFock_zero hm Ψ)))
lemma diracBoostAut_adjoint {m : ℝ} (hm : 0 < m) (t : ℝ)
    (A : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m) :
    (diracBoostAut hm t A).adjoint = diracBoostAut hm t A.adjoint :=
  hilbert_conj_unitary_adjoint (diracBoostFock hm t) (diracBoostFock hm (-t))
    (fun Ψ => (diracBoostFock_add hm t (-t) Ψ).symm.trans
      ((congr_arg (fun s => diracBoostFock hm s Ψ) (add_neg_cancel t)).trans (diracBoostFock_zero hm Ψ)))
    (fun Ψ => (diracBoostFock_add hm (-t) t Ψ).symm.trans
      ((congr_arg (fun s => diracBoostFock hm s Ψ) (neg_add_cancel t)).trans (diracBoostFock_zero hm Ψ)))
    A (diracBoostAut hm t A) (diracBoostAut hm t A.adjoint) (fun _ => rfl) (fun _ => rfl)

lemma kleinConj_fermiCreateCLM (m : ℝ) (h : Lp ℂ 2 (diracModeMeasure m)) :
    kleinConj m (fermiCreateCLM m h) =
      (-I) • (fermiCreateCLM m h).comp (fermionParityOp m).toContinuousLinearMap :=
  ContinuousLinearMap.ext fun Ψ => lp.ext (funext fun n => by
    cases n with
    | zero =>
      change diracKleinTwistPhase 0 • (0 : SectorLp (diracModeMeasure m) false 0) = (-I) • 0; simp
    | succ k =>
      change diracKleinTwistPhase (k + 1) • createSector (diracModeMeasure m) false h
          (star (diracKleinTwistPhase k) • Ψ k) =
        (-I) • createSector (diracModeMeasure m) false h (((-1 : ℂ) ^ k) • Ψ k)
      rw [map_smul, map_smul, smul_smul, smul_smul]; congr 1
      rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · have h1 : Even (j + j) := ⟨j, rfl⟩
        have h2 : ¬ Even (j + j + 1) := by rw [Nat.even_iff]; omega
        simp [diracKleinTwistPhase, h1, h2, Even.neg_one_pow h1]
      · have h1 : ¬ Even (2 * j + 1) := by rw [Nat.even_iff]; omega
        have h2 : Even (2 * j + 1 + 1) := ⟨j + 1, by omega⟩
        simp [diracKleinTwistPhase, h1, h2, Odd.neg_one_pow ⟨j, rfl⟩])

lemma kleinConj_fermiAnnihilCLM (m : ℝ) (h : Lp ℂ 2 (diracModeMeasure m)) :
    kleinConj m (fermiAnnihilCLM m h) =
      (-I) • (fermiAnnihilCLM m h).comp (fermionParityOp m).toContinuousLinearMap :=
  ContinuousLinearMap.ext fun Ψ => lp.ext (funext fun n => by
    change diracKleinTwistPhase n • annihilSector (diracModeMeasure m) false h
        (star (diracKleinTwistPhase (n + 1)) • Ψ (n + 1)) =
      (-I) • annihilSector (diracModeMeasure m) false h (((-1 : ℂ) ^ (n + 1)) • Ψ (n + 1))
    rw [map_smul, map_smul, smul_smul, smul_smul]; congr 1
    rcases Nat.even_or_odd n with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · have h1 : Even (j + j) := ⟨j, rfl⟩
      have h2 : ¬ Even (j + j + 1) := by rw [Nat.even_iff]; omega
      have hodd : Odd (j + j + 1) := ⟨j, by omega⟩
      simp [diracKleinTwistPhase, h1, h2, Odd.neg_one_pow hodd]
    · have h1 : ¬ Even (2 * j + 1) := by rw [Nat.even_iff]; omega
      have h2 : Even (2 * j + 1 + 1) := ⟨j + 1, by omega⟩
      simp [diracKleinTwistPhase, h1, h2, Even.neg_one_pow h2])

/-- **Exact Klein-Twist Action on CAR Clifford Operators:** `Z B(h) Z* = (-I) B(h) (-1)^F`. -/
theorem kleinConj_carFieldOp (m : ℝ) (h : Lp ℂ 2 (diracModeMeasure m)) :
    kleinConj m (carFieldOp m h) =
      (-I) • (carFieldOp m h).comp (fermionParityOp m).toContinuousLinearMap := by
  have hadd : kleinConj m (fermiAnnihilCLM m h + fermiCreateCLM m h) =
      kleinConj m (fermiAnnihilCLM m h) + kleinConj m (fermiCreateCLM m h) :=
    ContinuousLinearMap.ext fun Ψ => by simp
  exact hadd.trans <|
    (congr_arg₂ (· + ·) (kleinConj_fermiAnnihilCLM m h) (kleinConj_fermiCreateCLM m h)).trans
      (hilbert_conj_car_add (-I) (fermiAnnihilCLM m h) (fermiCreateCLM m h)
        (fermionParityOp m).toContinuousLinearMap)

lemma carFieldOp_anticomm_parity (m : ℝ) (h : Lp ℂ 2 (diracModeMeasure m)) :
    (fermionParityOp m).toContinuousLinearMap.comp (carFieldOp m h) =
      -(carFieldOp m h).comp (fermionParityOp m).toContinuousLinearMap :=
  ContinuousLinearMap.ext fun Ψ => lp.ext (funext fun n => by
    cases n with
    | zero =>
      change ((-1 : ℂ) ^ 0) • (annihilSector (diracModeMeasure m) false h (Ψ 1) + 0) =
        -(annihilSector (diracModeMeasure m) false h (((-1 : ℂ) ^ 1) • Ψ 1) + 0)
      simp
    | succ k =>
      change ((-1 : ℂ) ^ (k + 1)) • (annihilSector (diracModeMeasure m) false h (Ψ (k + 2)) +
          createSector (diracModeMeasure m) false h (Ψ k)) =
        -(annihilSector (diracModeMeasure m) false h (((-1 : ℂ) ^ (k + 2)) • Ψ (k + 2)) +
          createSector (diracModeMeasure m) false h (((-1 : ℂ) ^ k) • Ψ k))
      rw [map_smul, map_smul, smul_add, pow_succ, pow_succ, pow_succ]; module)

lemma parityConj_carFieldOp (m : ℝ) (h : Lp ℂ 2 (diracModeMeasure m)) :
    parityConj m (carFieldOp m h) = -carFieldOp m h :=
  ContinuousLinearMap.ext fun Ψ => by
    have h1 := congr_arg (fun T : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m =>
      T (fermionParityOp m Ψ)) (carFieldOp_anticomm_parity m h)
    simpa [parityConj_apply, fermionParityOp_involutive] using h1

/-- **Exact Modular Conjugation of CAR Clifford Operators (`J B(h) J = Z B(Θ₁ piRotX1₁ h) Z*`):** -/
theorem diracConjByJ_carFieldOp {m : ℝ} (hm : 0 < m) (h : Lp ℂ 2 (diracModeMeasure m)) :
    diracConjByJ hm (carFieldOp m h) =
      kleinConj m (carFieldOp m (diracOneParticleCPT m (diracPiRotX1OneParticle hm h))) := by
  have hcr : diracConjByJ hm (fermiCreateCLM m h) =
      kleinConj m (fermiCreateCLM m (diracOneParticleCPT m (diracPiRotX1OneParticle hm h))) := by
    rw [kleinConj_fermiCreateCLM]
    refine ContinuousLinearMap.ext fun Ψ => lp.ext (funext fun n => ?_)
    cases n with
    | zero =>
      change diracSectorWedgeConj hm 0 (0 : SectorLp (diracModeMeasure m) false 0) = (-I) • 0
      rw [map_zero, smul_zero]
    | succ k =>
      change diracSectorWedgeConj hm (k + 1) (createSector (diracModeMeasure m) false h (diracSectorWedgeConj hm k (Ψ k))) =
        (-I) • createSector (diracModeMeasure m) false (diracOneParticleCPT m (diracPiRotX1OneParticle hm h)) (((-1 : ℂ) ^ k) • Ψ k)
      have hinv : diracSectorWedgeConj hm k (diracSectorWedgeConj hm k (Ψ k)) = Ψ k :=
        (diracSectorWedgeConj hm k).left_inv (Ψ k)
      rw [diracSectorWedgeConj_createSector hm h (diracSectorWedgeConj hm k (Ψ k)), hinv]
      have hsm : createSector (diracModeMeasure m) false (diracWedgeConjOneParticle hm h) (Ψ k) =
          (-I) • createSector (diracModeMeasure m) false (diracOneParticleCPT m (diracPiRotX1OneParticle hm h)) (Ψ k) := by
        have hJ1 : diracWedgeConjOneParticle hm h =
            (-I) • diracOneParticleCPT m (diracPiRotX1OneParticle hm h) := by
          rw [diracWedgeConjOneParticle_apply]; rfl
        have h1 := congr_arg (fun Φ : FermionicFockDom m => Φ (k + 1))
          (fermiCreate_smul m (-I) (diracOneParticleCPT m (diracPiRotX1OneParticle hm h)) (DFinsupp.single k (Ψ k)))
        rw [hJ1]; simpa [fermiCreate, createOp_single] using h1
      rw [hsm, map_smul, smul_smul, smul_smul, mul_comm]
  have han : diracConjByJ hm (fermiAnnihilCLM m h) =
      kleinConj m (fermiAnnihilCLM m (diracOneParticleCPT m (diracPiRotX1OneParticle hm h))) :=
    hilbert_adjoint_eq_conj (diracConjByJ_adjoint hm) (fermiCreateCLM_adjoint m h)
      ((kleinConj_adjoint m _).trans (congr_arg (kleinConj m) (fermiCreateCLM_adjoint m _))) hcr
  have haddJ : diracConjByJ hm (fermiAnnihilCLM m h + fermiCreateCLM m h) =
      diracConjByJ hm (fermiAnnihilCLM m h) + diracConjByJ hm (fermiCreateCLM m h) :=
    ContinuousLinearMap.ext fun Ψ => by simp
  have haddZ : kleinConj m (fermiAnnihilCLM m (diracOneParticleCPT m (diracPiRotX1OneParticle hm h)) +
      fermiCreateCLM m (diracOneParticleCPT m (diracPiRotX1OneParticle hm h))) =
      kleinConj m (fermiAnnihilCLM m (diracOneParticleCPT m (diracPiRotX1OneParticle hm h))) +
      kleinConj m (fermiCreateCLM m (diracOneParticleCPT m (diracPiRotX1OneParticle hm h))) :=
    ContinuousLinearMap.ext fun Ψ => by simp
  exact haddJ.trans ((congr_arg₂ (· + ·) han hcr).trans haddZ.symm)

/-- **Boost Covariance of CAR Clifford Operators (`α_t(B(h)) = B(U₁(Λ₁(t)) h)`):** -/
theorem diracBoostAut_carFieldOp {m : ℝ} (hm : 0 < m) (t : ℝ) (h : Lp ℂ 2 (diracModeMeasure m)) :
    diracBoostAut hm t (carFieldOp m h) = carFieldOp m (diracBoostOneParticle hm t h) := by
  have hcr : diracBoostAut hm t (fermiCreateCLM m h) = fermiCreateCLM m (diracBoostOneParticle hm t h) := by
    refine ContinuousLinearMap.ext fun Ψ => lp.ext (funext fun n => ?_)
    cases n with
    | zero =>
      change diracSectorUnitary hm 0 ⟨boost01SL2C t, 0⟩ 0 = 0; exact map_zero _
    | succ k =>
      change diracSectorUnitary hm (k + 1) ⟨boost01SL2C t, 0⟩
          (createSector (diracModeMeasure m) false h (diracSectorUnitary hm k ⟨boost01SL2C (-t), 0⟩ (Ψ k))) =
        createSector (diracModeMeasure m) false (diracBoostOneParticle hm t h) (Ψ k)
      rw [diracSectorUnitary_createSector hm ⟨boost01SL2C t, 0⟩]
      have hmul : diracSectorUnitary hm k ⟨boost01SL2C t, 0⟩
          (diracSectorUnitary hm k ⟨boost01SL2C (-t), 0⟩ (Ψ k)) = Ψ k :=
        congr_arg (fun Φ : FermionicFockHilbert m => Φ k)
          ((diracBoostFock_add hm t (-t) Ψ).symm.trans (by rw [add_neg_cancel, diracBoostFock_zero]))
      rw [hmul]; rfl
  have han : diracBoostAut hm t (fermiAnnihilCLM m h) = fermiAnnihilCLM m (diracBoostOneParticle hm t h) :=
    hilbert_adjoint_eq_conj (diracBoostAut_adjoint hm t) (fermiCreateCLM_adjoint m h)
      (fermiCreateCLM_adjoint m _) hcr
  have hadd : diracBoostAut hm t (fermiAnnihilCLM m h + fermiCreateCLM m h) =
      diracBoostAut hm t (fermiAnnihilCLM m h) + diracBoostAut hm t (fermiCreateCLM m h) :=
    ContinuousLinearMap.ext fun Ψ => by simp
  exact hadd.trans (congr_arg₂ (· + ·) han hcr)

/-- **Twisted Locality of CAR Clifford Operators (`Re ⟪h₁, h₂⟫ = 0 ⇒ [B(h₁), Z B(h₂) Z*] = 0`):** -/
theorem carFieldOp_twisted_comm_of_re_zero {m : ℝ} {h₁ h₂ : Lp ℂ 2 (diracModeMeasure m)}
    (hre : (⟪h₁, h₂⟫_ℂ).re = 0) :
    (carFieldOp m h₁).comp (kleinConj m (carFieldOp m h₂)) =
      (kleinConj m (carFieldOp m h₂)).comp (carFieldOp m h₁) := by
  have hcoeff : ((2 * (⟪h₁, h₂⟫_ℂ).re : ℝ) : ℂ) = 0 := by rw [hre, mul_zero, Complex.ofReal_zero]
  have hanti : (carFieldOp m h₁).comp (carFieldOp m h₂) + (carFieldOp m h₂).comp (carFieldOp m h₁) = 0 :=
    (carFieldOp_anticomm m h₁ h₂).trans
      ((congr_arg (· • ContinuousLinearMap.id ℂ (FermionicFockHilbert m)) hcoeff).trans
        (hilbert_zero_smul _))
  have hstep := hilbert_twisted_comm_step (-I) (carFieldOp m h₁) (carFieldOp m h₂)
    (fermionParityOp m).toContinuousLinearMap (carFieldOp_anticomm_parity m h₁) hanti
  exact (congr_arg (carFieldOp m h₁).comp (kleinConj_carFieldOp m h₂)).trans
    (hstep.trans (congr_arg (·.comp (carFieldOp m h₁)) (kleinConj_carFieldOp m h₂).symm))

end
end SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D
