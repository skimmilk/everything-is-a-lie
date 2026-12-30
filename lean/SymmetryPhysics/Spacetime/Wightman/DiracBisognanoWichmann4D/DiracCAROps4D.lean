/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D.DiracSpinorRapidity4D

/-!
# Bounded CAR Creation, Annihilation, Clifford & Smeared Dirac Field Operators on `FermionicFockHilbert m`

Because fermionic CAR operators satisfy `‖c†(h) Φ‖² + ‖c(h) Φ‖² = ‖h‖² ‖Φ‖²`, the creation,
annihilation, self-dual Clifford, and smeared Dirac field operators are **genuinely bounded
continuous linear operators** on the complete fermionic Fock Hilbert space `FermionicFockHilbert m`:

1. **Bounded CAR Operators (`fermiCreateCLM`, `fermiAnnihilCLM`, `carFieldOp`):**
   Constructs `c†(h), c(h) : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m` with
   `‖c†(h)‖ ≤ ‖h‖`, `‖c(h)‖ ≤ ‖h‖`, `c†(h)* = c(h)`, full-space CAR, and the self-adjoint
   Clifford operators `B(h) := c(h) + c†(h)` satisfying `B(h)* = B(h)`, `{B(h₁), B(h₂)} = 2 Re ⟪h₁, h₂⟫ I`,
   `B(h)² = ‖h‖² I`, and `‖B(h) Ψ‖ = ‖h‖ ‖Ψ‖`.
2. **Bounded Smeared Dirac Fields (`diracFieldCLM`, `diracFieldAdjCLM`):**
   Extends `diracDomainOp hm α f` and `diracAdjDomainOp hm α f` to bounded CLMs on all of
   `FermionicFockHilbert m`, expressed algebraically in terms of `carFieldOp`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Set
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal

noncomputable section

/-- Bounded operator algebra type `B(FermionicFockHilbert m)`. -/
abbrev DiracFockOp (m : ℝ) := FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m

/-! ### Section 1: Exact Sector CAR Norm Identity & Bounded `c†(h)`, `c(h)` -/

private lemma fockInner_single_self (m : ℝ) (k : ℕ) (u : SectorLp (diracModeMeasure m) false k) :
    fockInner (diracModeMeasure m) (DFinsupp.single k u) (DFinsupp.single k u) = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
  rw [← fermionicDomEmbed_inner, inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal,
    ← Complex.ofReal_pow, fermionicFockHilbert_norm_sq_eq_tsum,
    tsum_eq_single k (fun j hj => by simp [DFinsupp.single_eq_of_ne hj])]
  simp

private lemma fockInner_create_annihil_single (m : ℝ) (h : Lp ℂ 2 (diracModeMeasure m)) (n : ℕ)
    (f : SectorLp (diracModeMeasure m) false n) :
    fockInner (diracModeMeasure m) (DFinsupp.single n f) (fermiAnnihil m h (fermiCreate m h (DFinsupp.single n f))) =
      ((‖createSector (diracModeMeasure m) false h f‖ ^ 2 : ℝ) : ℂ) := by
  rw [← fermionicDomEmbed_inner, lp.inner_eq_tsum]
  have hcr : fermiCreate m h (DFinsupp.single n f) = DFinsupp.single (n + 1) (createSector (diracModeMeasure m) false h f) :=
    createOp_single (diracModeMeasure m) false h f
  have han : fermiAnnihil m h (DFinsupp.single (n + 1) (createSector (diracModeMeasure m) false h f)) =
      DFinsupp.single n (annihilSector (diracModeMeasure m) false h (createSector (diracModeMeasure m) false h f)) :=
    annihilOp_single_succ (diracModeMeasure m) false h (createSector (diracModeMeasure m) false h f)
  rw [hcr, han, tsum_eq_single n (fun k hk => by simp [DFinsupp.single_eq_of_ne hk])]
  simp only [fermionicDomEmbed_apply, DFinsupp.single_eq_same]
  change ⟪f.1, (annihilSector (diracModeMeasure m) false h (createSector (diracModeMeasure m) false h f)).1⟫_ℂ = _
  rw [← inner_createSector_left (diracModeMeasure m) false h f (createSector (diracModeMeasure m) false h f),
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow]; rfl

lemma fermi_sector_norm_sq_zero (m : ℝ) (h : Lp ℂ 2 (diracModeMeasure m))
    (f : SectorLp (diracModeMeasure m) false 0) :
    ‖createSector (diracModeMeasure m) false h f‖ ^ 2 = ‖h‖ ^ 2 * ‖f‖ ^ 2 := by
  let Φ : FermionicFockDom m := DFinsupp.single 0 f
  have hcar := congr_arg (fockInner (diracModeMeasure m) Φ) (fermi_car m h h Φ)
  have h0 : fermiAnnihil m h Φ = 0 := annihilOp_single_zero (diracModeMeasure m) false h f
  rw [h0, map_zero, add_zero, fockInner_create_annihil_single, fockInner_smul_right,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, fockInner_single_self] at hcar
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using hcar)

lemma fermi_sector_norm_sq_succ (m : ℝ) (h : Lp ℂ 2 (diracModeMeasure m)) (k : ℕ)
    (f : SectorLp (diracModeMeasure m) false (k + 1)) :
    ‖createSector (diracModeMeasure m) false h f‖ ^ 2 +
      ‖annihilSector (diracModeMeasure m) false h f‖ ^ 2 = ‖h‖ ^ 2 * ‖f‖ ^ 2 := by
  let Φ : FermionicFockDom m := DFinsupp.single (k + 1) f
  have hcar := congr_arg (fockInner (diracModeMeasure m) Φ) (fermi_car m h h Φ)
  have hL2 : fockInner (diracModeMeasure m) Φ (fermiCreate m h (fermiAnnihil m h Φ)) =
      ((‖annihilSector (diracModeMeasure m) false h f‖ ^ 2 : ℝ) : ℂ) := by
    rw [← fockInner_annihilOp_left, show fermiAnnihil m h Φ = DFinsupp.single k (annihilSector (diracModeMeasure m) false h f) from
      annihilOp_single_succ (diracModeMeasure m) false h f, fockInner_single_self]
  rw [fockInner_add_right, fockInner_create_annihil_single, hL2, fockInner_smul_right,
    inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, fockInner_single_self] at hcar
  exact Complex.ofReal_injective (by simpa [Complex.ofReal_pow] using hcar)

lemma norm_createSector_fermi_le (m : ℝ) (h : Lp ℂ 2 (diracModeMeasure m)) (n : ℕ)
    (f : SectorLp (diracModeMeasure m) false n) :
    ‖createSector (diracModeMeasure m) false h f‖ ≤ ‖h‖ * ‖f‖ := by
  have hsq : ‖createSector (diracModeMeasure m) false h f‖ ^ 2 ≤ (‖h‖ * ‖f‖) ^ 2 := by
    rw [mul_pow]; cases n with
    | zero => exact (fermi_sector_norm_sq_zero m h f).le
    | succ k => linarith [fermi_sector_norm_sq_succ m h k f, sq_nonneg ‖annihilSector (diracModeMeasure m) false h f‖]
  nlinarith [norm_nonneg (createSector (diracModeMeasure m) false h f), mul_nonneg (norm_nonneg h) (norm_nonneg f)]

lemma norm_annihilSector_fermi_le (m : ℝ) (h : Lp ℂ 2 (diracModeMeasure m)) (k : ℕ)
    (f : SectorLp (diracModeMeasure m) false (k + 1)) :
    ‖annihilSector (diracModeMeasure m) false h f‖ ≤ ‖h‖ * ‖f‖ := by
  have hsq : ‖annihilSector (diracModeMeasure m) false h f‖ ^ 2 ≤ (‖h‖ * ‖f‖) ^ 2 := by
    rw [mul_pow]; linarith [fermi_sector_norm_sq_succ m h k f, sq_nonneg ‖createSector (diracModeMeasure m) false h f‖]
  nlinarith [norm_nonneg (annihilSector (diracModeMeasure m) false h f), mul_nonneg (norm_nonneg h) (norm_nonneg f)]

private def fermiCreateSec (m : ℝ) (h : Lp ℂ 2 (diracModeMeasure m)) (Ψ : FermionicFockHilbert m) :
    ∀ n : ℕ, SectorLp (diracModeMeasure m) false n
  | 0 => 0
  | k + 1 => createSector (diracModeMeasure m) false h (Ψ k)

private lemma fermiCreateSec_summable (m : ℝ) (h : Lp ℂ 2 (diracModeMeasure m)) (Ψ : FermionicFockHilbert m) :
    Summable fun n : ℕ => ‖fermiCreateSec m h Ψ n‖ ^ 2 := by
  have h1 : Summable fun k : ℕ => ‖createSector (diracModeMeasure m) false h (Ψ k)‖ ^ 2 :=
    ((fermionicFockHilbert_summable_norm_sq m Ψ).mul_left (‖h‖ ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _) fun k => by
      have := norm_createSector_fermi_le m h k (Ψ k)
      nlinarith [norm_nonneg (createSector (diracModeMeasure m) false h (Ψ k)), mul_nonneg (norm_nonneg h) (norm_nonneg (Ψ k))]
  exact (summable_nat_add_iff 1).mp h1

private def fermiCreateFun (m : ℝ) (h : Lp ℂ 2 (diracModeMeasure m)) (Ψ : FermionicFockHilbert m) :
    FermionicFockHilbert m :=
  ⟨fermiCreateSec m h Ψ, memℓp_gen (by simpa using fermiCreateSec_summable m h Ψ)⟩

/-- Bounded fermionic creation operator `c†(h)` on `FermionicFockHilbert m`. -/
def fermiCreateCLM (m : ℝ) (h : Lp ℂ 2 (diracModeMeasure m)) :
    FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m :=
  LinearMap.mkContinuous
    { toFun := fermiCreateFun m h
      map_add' := fun Ψ₁ Ψ₂ => lp.ext (funext fun n => by
        cases n with
        | zero => change (0 : SectorLp (diracModeMeasure m) false 0) = 0 + 0; simp
        | succ k => exact map_add (createSector (diracModeMeasure m) false h) (Ψ₁ k) (Ψ₂ k))
      map_smul' := fun c Ψ => lp.ext (funext fun n => by
        cases n with
        | zero => change (0 : SectorLp (diracModeMeasure m) false 0) = c • 0; simp
        | succ k => exact map_smul (createSector (diracModeMeasure m) false h) c (Ψ k)) }
    ‖h‖ fun Ψ => by
      change ‖fermiCreateFun m h Ψ‖ ≤ ‖h‖ * ‖Ψ‖
      have hsq : ‖fermiCreateFun m h Ψ‖ ^ 2 ≤ (‖h‖ * ‖Ψ‖) ^ 2 := by
        rw [fermionicFockHilbert_norm_sq_eq_tsum, mul_pow, fermionicFockHilbert_norm_sq_eq_tsum, ← tsum_mul_left]
        have hs := fermiCreateSec_summable m h Ψ
        change ∑' n : ℕ, ‖fermiCreateSec m h Ψ n‖ ^ 2 ≤ _
        rw [hs.tsum_eq_zero_add]
        have h0 : ‖fermiCreateSec m h Ψ 0‖ ^ 2 = 0 := by simp [fermiCreateSec]
        rw [h0, zero_add]
        exact ((summable_nat_add_iff 1).mpr hs).tsum_le_tsum (fun k => by
          dsimp only [fermiCreateSec]
          have := norm_createSector_fermi_le m h k (Ψ k)
          nlinarith [norm_nonneg (createSector (diracModeMeasure m) false h (Ψ k)), mul_nonneg (norm_nonneg h) (norm_nonneg (Ψ k))])
          ((fermionicFockHilbert_summable_norm_sq m Ψ).mul_left _)
      nlinarith [norm_nonneg (fermiCreateFun m h Ψ), mul_nonneg (norm_nonneg h) (norm_nonneg Ψ)]

private lemma fermiAnnihilSec_summable (m : ℝ) (h : Lp ℂ 2 (diracModeMeasure m)) (Ψ : FermionicFockHilbert m) :
    Summable fun n : ℕ => ‖annihilSector (diracModeMeasure m) false h (Ψ (n + 1))‖ ^ 2 :=
  (((summable_nat_add_iff 1).mpr (fermionicFockHilbert_summable_norm_sq m Ψ)).mul_left (‖h‖ ^ 2)).of_nonneg_of_le
    (fun _ => sq_nonneg _) fun k => by
      have := norm_annihilSector_fermi_le m h k (Ψ (k + 1))
      nlinarith [norm_nonneg (annihilSector (diracModeMeasure m) false h (Ψ (k + 1))), mul_nonneg (norm_nonneg h) (norm_nonneg (Ψ (k + 1)))]

private def fermiAnnihilFun (m : ℝ) (h : Lp ℂ 2 (diracModeMeasure m)) (Ψ : FermionicFockHilbert m) :
    FermionicFockHilbert m :=
  ⟨fun n => annihilSector (diracModeMeasure m) false h (Ψ (n + 1)),
    memℓp_gen (by simpa using fermiAnnihilSec_summable m h Ψ)⟩

/-- Bounded fermionic annihilation operator `c(h)` on `FermionicFockHilbert m`. -/
def fermiAnnihilCLM (m : ℝ) (h : Lp ℂ 2 (diracModeMeasure m)) :
    FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m :=
  LinearMap.mkContinuous
    { toFun := fermiAnnihilFun m h
      map_add' := fun Ψ₁ Ψ₂ => lp.ext (funext fun n => map_add (annihilSector (diracModeMeasure m) false h) _ _)
      map_smul' := fun c Ψ => lp.ext (funext fun n => map_smul (annihilSector (diracModeMeasure m) false h) _ _) }
    ‖h‖ fun Ψ => by
      change ‖fermiAnnihilFun m h Ψ‖ ≤ ‖h‖ * ‖Ψ‖
      have hsq : ‖fermiAnnihilFun m h Ψ‖ ^ 2 ≤ (‖h‖ * ‖Ψ‖) ^ 2 := by
        rw [fermionicFockHilbert_norm_sq_eq_tsum, mul_pow, fermionicFockHilbert_norm_sq_eq_tsum, ← tsum_mul_left]
        have hs1 := fermiAnnihilSec_summable m h Ψ
        have hs2 : Summable fun k : ℕ => ‖h‖ ^ 2 * ‖Ψ (k + 1)‖ ^ 2 :=
          ((summable_nat_add_iff 1).mpr (fermionicFockHilbert_summable_norm_sq m Ψ)).mul_left (‖h‖ ^ 2)
        calc ∑' k : ℕ, ‖annihilSector (diracModeMeasure m) false h (Ψ (k + 1))‖ ^ 2
            ≤ ∑' k : ℕ, ‖h‖ ^ 2 * ‖Ψ (k + 1)‖ ^ 2 := hs1.tsum_le_tsum (fun k => by
              have := norm_annihilSector_fermi_le m h k (Ψ (k + 1))
              nlinarith [norm_nonneg (annihilSector (diracModeMeasure m) false h (Ψ (k + 1))), mul_nonneg (norm_nonneg h) (norm_nonneg (Ψ (k + 1)))]) hs2
          _ ≤ ‖h‖ ^ 2 * ‖Ψ 0‖ ^ 2 + ∑' k : ℕ, ‖h‖ ^ 2 * ‖Ψ (k + 1)‖ ^ 2 := le_add_of_nonneg_left (by positivity)
          _ = ∑' n : ℕ, ‖h‖ ^ 2 * ‖Ψ n‖ ^ 2 := (((fermionicFockHilbert_summable_norm_sq m Ψ).mul_left (‖h‖ ^ 2)).tsum_eq_zero_add).symm
      nlinarith [norm_nonneg (fermiAnnihilFun m h Ψ), mul_nonneg (norm_nonneg h) (norm_nonneg Ψ)]

@[simp] lemma fermiCreateCLM_apply_zero (m : ℝ) (h : Lp ℂ 2 (diracModeMeasure m)) (Ψ : FermionicFockHilbert m) :
    fermiCreateCLM m h Ψ 0 = 0 := rfl
@[simp] lemma fermiCreateCLM_apply_succ (m : ℝ) (h : Lp ℂ 2 (diracModeMeasure m)) (Ψ : FermionicFockHilbert m) (n : ℕ) :
    fermiCreateCLM m h Ψ (n + 1) = createSector (diracModeMeasure m) false h (Ψ n) := rfl
@[simp] lemma fermiAnnihilCLM_apply (m : ℝ) (h : Lp ℂ 2 (diracModeMeasure m)) (Ψ : FermionicFockHilbert m) (n : ℕ) :
    fermiAnnihilCLM m h Ψ n = annihilSector (diracModeMeasure m) false h (Ψ (n + 1)) := rfl

/-! ### Polymorphic Hilbert-Space CLM Algebra Helpers (Zero `lp` Unfolding) -/

private lemma hilbert_adjoint_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : H →L[ℂ] H) : (A + B).adjoint = A.adjoint + B.adjoint := map_add _ A B

private lemma hilbert_adjoint_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (c : ℂ) (A : H →L[ℂ] H) : (c • A).adjoint = star c • A.adjoint := map_smulₛₗ _ c A

private lemma hilbert_adjoint_eq_of_inner {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (A B : H →L[ℂ] H) (h : ∀ Φ Ψ, ⟪A Φ, Ψ⟫_ℂ = ⟪Φ, B Ψ⟫_ℂ) : A.adjoint = B := by
  ext Ψ; refine ext_inner_left ℂ fun Φ => ?_
  rw [ContinuousLinearMap.adjoint_inner_right]; exact h Φ Ψ

private lemma hilbert_adjoint_invol {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A B : H →L[ℂ] H} (h : A.adjoint = B) : B.adjoint = A := by
  rw [← h, ContinuousLinearMap.adjoint_adjoint]

private lemma hilbert_car_anticomm {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {a₁ c₁ a₂ c₂ : H →L[ℂ] H} {z₁ z₂ : ℂ}
    (h1 : a₁.comp c₂ + c₂.comp a₁ = z₁ • ContinuousLinearMap.id ℂ H)
    (h2 : a₂.comp c₁ + c₁.comp a₂ = z₂ • ContinuousLinearMap.id ℂ H)
    (haa : a₁.comp a₂ + a₂.comp a₁ = 0) (hcc : c₁.comp c₂ + c₂.comp c₁ = 0) :
    (a₁ + c₁).comp (a₂ + c₂) + (a₂ + c₂).comp (a₁ + c₁) = (z₁ + z₂) • ContinuousLinearMap.id ℂ H := by
  simp only [ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add]
  have hsum : (a₁.comp c₂ + c₂.comp a₁) + (a₂.comp c₁ + c₁.comp a₂) +
      (a₁.comp a₂ + a₂.comp a₁) + (c₁.comp c₂ + c₂.comp c₁) =
      (z₁ + z₂) • ContinuousLinearMap.id ℂ H := by
    rw [h1, h2, haa, hcc, add_zero, add_zero, ← add_smul]
  rw [← hsum]; abel

private lemma hilbert_sq_of_double {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} {r : ℝ}
    (h : A.comp A + A.comp A = ((2 * r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H) :
    A.comp A = (r : ℂ) • ContinuousLinearMap.id ℂ H := by
  have h2 : (2 : ℂ) • A.comp A = ((2 * r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H := by
    rw [two_smul]; exact h
  have h3 := congr_arg ((2 : ℂ)⁻¹ • ·) h2
  rw [smul_smul, inv_mul_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0), one_smul, smul_smul] at h3
  exact h3.trans (congr_arg (· • ContinuousLinearMap.id ℂ H) (by push_cast; ring))

private lemma hilbert_selfAdj_norm_of_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : H →L[ℂ] H} {r : ℝ} (hr : 0 ≤ r) (hadj : A.adjoint = A)
    (hsq : A.comp A = ((r ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ H) (Ψ : H) :
    ‖A Ψ‖ = r * ‖Ψ‖ := by
  have hsq' : ‖A Ψ‖ ^ 2 = (r * ‖Ψ‖) ^ 2 := by
    refine Complex.ofReal_injective ?_
    have hL : ((‖A Ψ‖ ^ 2 : ℝ) : ℂ) = ⟪A Ψ, A Ψ⟫_ℂ := by
      rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, Complex.ofReal_pow]
    rw [hL, ← ContinuousLinearMap.adjoint_inner_right, hadj, ← ContinuousLinearMap.comp_apply, hsq,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.id_apply, inner_smul_right,
      inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal]
    push_cast; ring
  nlinarith [norm_nonneg (A Ψ), mul_nonneg hr (norm_nonneg Ψ)]

private lemma hilbert_diracField_car_decomp {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (au av cu cv : H →L[ℂ] H) :
    au + cv = ((2 : ℂ)⁻¹) • (((av + au) + (cv + cu)) -
      I • (((-I) • av + I • au) + (I • cv + (-I) • cu))) := by
  simp only [smul_add, smul_sub, smul_smul]
  have h1 : (2 : ℂ)⁻¹ * (I * -I) = (2 : ℂ)⁻¹ := by rw [mul_neg, Complex.I_mul_I, neg_neg, mul_one]
  have h2 : (2 : ℂ)⁻¹ * (I * I) = -(2 : ℂ)⁻¹ := by rw [Complex.I_mul_I]; ring
  rw [h1, h2]; module

private lemma hilbert_add_rearr4 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (a b c d : H →L[ℂ] H) : (a + b) + (c + d) = (a + c) + (b + d) := by abel

private lemma hilbert_smul_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (c : ℂ) (a b : H →L[ℂ] H) : c • a + c • b = c • (a + b) := (smul_add c a b).symm

private lemma hilbert_neg_one_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (a : H →L[ℂ] H) : ((-1 : ℝ) : ℂ) • a = -a := by simp

lemma fermiCreateCLM_embed (m : ℝ) (h : Lp ℂ 2 (diracModeMeasure m)) (Φ : FermionicFockDom m) :
    fermiCreateCLM m h (fermionicDomEmbed m Φ) = fermionicDomEmbed m (fermiCreate m h Φ) := by
  induction Φ using DFinsupp.induction with
  | h0 => exact ((fermiCreateCLM m h).map_zero).trans (congr_arg (fermionicDomEmbed m) (fermiCreate m h).map_zero).symm
  | ha n f Φ _ _ ih =>
    have hL : fermiCreateCLM m h (fermionicDomEmbed m (DFinsupp.single n f + Φ)) =
        fermiCreateCLM m h (fermionicDomEmbed m (DFinsupp.single n f)) + fermiCreateCLM m h (fermionicDomEmbed m Φ) :=
      (congr_arg (fermiCreateCLM m h) ((fermionicDomEmbed m).map_add _ _)).trans ((fermiCreateCLM m h).map_add _ _)
    have hR : fermionicDomEmbed m (fermiCreate m h (DFinsupp.single n f + Φ)) =
        fermionicDomEmbed m (fermiCreate m h (DFinsupp.single n f)) + fermionicDomEmbed m (fermiCreate m h Φ) :=
      (congr_arg (fermionicDomEmbed m) ((fermiCreate m h).map_add _ _)).trans ((fermionicDomEmbed m).map_add _ _)
    have hsingle : fermiCreateCLM m h (fermionicDomEmbed m (DFinsupp.single n f)) =
        fermionicDomEmbed m (fermiCreate m h (DFinsupp.single n f)) := lp.ext (funext fun k => by
      rw [fermionicDomEmbed_apply, fermiCreate, createOp_single]
      cases k with
      | zero => simp
      | succ j =>
        simp only [fermiCreateCLM_apply_succ, fermionicDomEmbed_apply]
        by_cases hjn : j = n
        · subst hjn; simp
        · simp [DFinsupp.single_eq_of_ne hjn, DFinsupp.single_eq_of_ne (Nat.succ_ne_succ_iff.mpr hjn)])
    exact hL.trans ((congr_arg₂ (· + ·) hsingle ih).trans hR.symm)

lemma fermiAnnihilCLM_embed (m : ℝ) (h : Lp ℂ 2 (diracModeMeasure m)) (Φ : FermionicFockDom m) :
    fermiAnnihilCLM m h (fermionicDomEmbed m Φ) = fermionicDomEmbed m (fermiAnnihil m h Φ) := by
  induction Φ using DFinsupp.induction with
  | h0 => exact ((fermiAnnihilCLM m h).map_zero).trans (congr_arg (fermionicDomEmbed m) (fermiAnnihil m h).map_zero).symm
  | ha n f Φ _ _ ih =>
    have hL : fermiAnnihilCLM m h (fermionicDomEmbed m (DFinsupp.single n f + Φ)) =
        fermiAnnihilCLM m h (fermionicDomEmbed m (DFinsupp.single n f)) + fermiAnnihilCLM m h (fermionicDomEmbed m Φ) :=
      (congr_arg (fermiAnnihilCLM m h) ((fermionicDomEmbed m).map_add _ _)).trans ((fermiAnnihilCLM m h).map_add _ _)
    have hR : fermionicDomEmbed m (fermiAnnihil m h (DFinsupp.single n f + Φ)) =
        fermionicDomEmbed m (fermiAnnihil m h (DFinsupp.single n f)) + fermionicDomEmbed m (fermiAnnihil m h Φ) :=
      (congr_arg (fermionicDomEmbed m) ((fermiAnnihil m h).map_add _ _)).trans ((fermionicDomEmbed m).map_add _ _)
    have hsingle : fermiAnnihilCLM m h (fermionicDomEmbed m (DFinsupp.single n f)) =
        fermionicDomEmbed m (fermiAnnihil m h (DFinsupp.single n f)) := lp.ext (funext fun k => by
      cases n with
      | zero =>
        rw [fermiAnnihilCLM_apply, fermionicDomEmbed_apply, fermionicDomEmbed_apply, fermiAnnihil, annihilOp_single_zero,
          DFinsupp.zero_apply, DFinsupp.single_eq_of_ne (Nat.succ_ne_zero k), map_zero]
      | succ j =>
        rw [fermiAnnihilCLM_apply, fermionicDomEmbed_apply, fermionicDomEmbed_apply, fermiAnnihil, annihilOp_single_succ]
        by_cases hkj : k = j
        · subst hkj; simp
        · simp [DFinsupp.single_eq_of_ne hkj, DFinsupp.single_eq_of_ne (Nat.succ_ne_succ_iff.mpr hkj)])
    exact hL.trans ((congr_arg₂ (· + ·) hsingle ih).trans hR.symm)

private lemma hilbert_adjoint_eq_of_dense_inner {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {S : Set H} (hS : Dense S)
    (A B : H →L[ℂ] H) (h : ∀ x ∈ S, ∀ y ∈ S, ⟪A x, y⟫_ℂ = ⟪x, B y⟫_ℂ) : A.adjoint = B := by
  refine hilbert_adjoint_eq_of_inner A B fun x y => ?_
  have hy_dense : ∀ x ∈ S, ∀ y : H, ⟪A x, y⟫_ℂ = ⟪x, B y⟫_ℂ := fun x hx y =>
    (isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner B.continuous)).closure_subset_iff.mpr
      (fun z hz => h x hx z hz) (hS y)
  exact (isClosed_eq (A.continuous.inner continuous_const) (continuous_id.inner continuous_const)).closure_subset_iff.mpr
    (fun z hz => hy_dense z hz y) (hS x)

lemma fermiCreateCLM_adjoint (m : ℝ) (h : Lp ℂ 2 (diracModeMeasure m)) :
    (fermiCreateCLM m h).adjoint = fermiAnnihilCLM m h :=
  hilbert_adjoint_eq_of_dense_inner (fermionicFockDomain_dense m) (fermiCreateCLM m h) (fermiAnnihilCLM m h) <| by
    rintro _ ⟨Φ, rfl⟩ _ ⟨Ψ, rfl⟩
    rw [fermiCreateCLM_embed, fermiAnnihilCLM_embed, fermionicDomEmbed_inner, fermionicDomEmbed_inner]
    exact fockInner_createOp_left (diracModeMeasure m) false h Φ Ψ

lemma fermiAnnihilCLM_adjoint (m : ℝ) (h : Lp ℂ 2 (diracModeMeasure m)) :
    (fermiAnnihilCLM m h).adjoint = fermiCreateCLM m h :=
  hilbert_adjoint_invol (fermiCreateCLM_adjoint m h)

private lemma clm_eq_of_eq_on_fermionicDom {m : ℝ} {A B : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m}
    (h : ∀ Φ : FermionicFockDom m, A (fermionicDomEmbed m Φ) = B (fermionicDomEmbed m Φ)) : A = B :=
  ContinuousLinearMap.ext fun Ψ =>
    (isClosed_eq A.continuous B.continuous).closure_subset_iff.mpr
      (by rintro _ ⟨Φ, rfl⟩; exact h Φ) (fermionicFockDomain_dense m Ψ)

theorem fermiCLM_car (m : ℝ) (h₁ h₂ : Lp ℂ 2 (diracModeMeasure m)) :
    (fermiAnnihilCLM m h₁).comp (fermiCreateCLM m h₂) + (fermiCreateCLM m h₂).comp (fermiAnnihilCLM m h₁) =
      ⟪h₁, h₂⟫_ℂ • ContinuousLinearMap.id ℂ _ :=
  clm_eq_of_eq_on_fermionicDom fun Φ =>
    have h1 : fermiAnnihilCLM m h₁ (fermiCreateCLM m h₂ (fermionicDomEmbed m Φ)) =
        fermionicDomEmbed m (fermiAnnihil m h₁ (fermiCreate m h₂ Φ)) :=
      (congr_arg (fermiAnnihilCLM m h₁) (fermiCreateCLM_embed m h₂ Φ)).trans (fermiAnnihilCLM_embed m h₁ _)
    have h2 : fermiCreateCLM m h₂ (fermiAnnihilCLM m h₁ (fermionicDomEmbed m Φ)) =
        fermionicDomEmbed m (fermiCreate m h₂ (fermiAnnihil m h₁ Φ)) :=
      (congr_arg (fermiCreateCLM m h₂) (fermiAnnihilCLM_embed m h₁ Φ)).trans (fermiCreateCLM_embed m h₂ _)
    (congr_arg₂ (· + ·) h1 h2).trans <|
      ((fermionicDomEmbed m).map_add _ _).symm.trans <|
        (congr_arg (fermionicDomEmbed m) (fermi_car m h₁ h₂ Φ)).trans
          ((fermionicDomEmbed m).map_smul _ _)

theorem fermiCLM_annihil_anticomm (m : ℝ) (h₁ h₂ : Lp ℂ 2 (diracModeMeasure m)) :
    (fermiAnnihilCLM m h₁).comp (fermiAnnihilCLM m h₂) + (fermiAnnihilCLM m h₂).comp (fermiAnnihilCLM m h₁) = 0 :=
  clm_eq_of_eq_on_fermionicDom fun Φ =>
    have h1 := (congr_arg (fermiAnnihilCLM m h₁) (fermiAnnihilCLM_embed m h₂ Φ)).trans (fermiAnnihilCLM_embed m h₁ _)
    have h2 := (congr_arg (fermiAnnihilCLM m h₂) (fermiAnnihilCLM_embed m h₁ Φ)).trans (fermiAnnihilCLM_embed m h₂ _)
    (congr_arg₂ (· + ·) h1 h2).trans <|
      ((fermionicDomEmbed m).map_add _ _).symm.trans <|
        (congr_arg (fermionicDomEmbed m) (fermi_annihil_anticomm m h₁ h₂ Φ)).trans
          (fermionicDomEmbed m).map_zero

theorem fermiCLM_create_anticomm (m : ℝ) (h₁ h₂ : Lp ℂ 2 (diracModeMeasure m)) :
    (fermiCreateCLM m h₁).comp (fermiCreateCLM m h₂) + (fermiCreateCLM m h₂).comp (fermiCreateCLM m h₁) = 0 :=
  clm_eq_of_eq_on_fermionicDom fun Φ =>
    have h1 := (congr_arg (fermiCreateCLM m h₁) (fermiCreateCLM_embed m h₂ Φ)).trans (fermiCreateCLM_embed m h₁ _)
    have h2 := (congr_arg (fermiCreateCLM m h₂) (fermiCreateCLM_embed m h₁ Φ)).trans (fermiCreateCLM_embed m h₂ _)
    (congr_arg₂ (· + ·) h1 h2).trans <|
      ((fermionicDomEmbed m).map_add _ _).symm.trans <|
        (congr_arg (fermionicDomEmbed m) (fermi_create_anticomm m h₁ h₂ Φ)).trans
          (fermionicDomEmbed m).map_zero

lemma fermiCreateCLM_add (m : ℝ) (h₁ h₂ : Lp ℂ 2 (diracModeMeasure m)) :
    fermiCreateCLM m (h₁ + h₂) = fermiCreateCLM m h₁ + fermiCreateCLM m h₂ :=
  clm_eq_of_eq_on_fermionicDom fun Φ =>
    (fermiCreateCLM_embed m (h₁ + h₂) Φ).trans <|
      (congr_arg (fermionicDomEmbed m) (fermiCreate_add m h₁ h₂ Φ)).trans <|
        ((fermionicDomEmbed m).map_add _ _).trans
          (congr_arg₂ (· + ·) (fermiCreateCLM_embed m h₁ Φ).symm (fermiCreateCLM_embed m h₂ Φ).symm)

lemma fermiCreateCLM_smul (m : ℝ) (c : ℂ) (h : Lp ℂ 2 (diracModeMeasure m)) :
    fermiCreateCLM m (c • h) = c • fermiCreateCLM m h :=
  clm_eq_of_eq_on_fermionicDom fun Φ =>
    (fermiCreateCLM_embed m (c • h) Φ).trans <|
      (congr_arg (fermionicDomEmbed m) (fermiCreate_smul m c h Φ)).trans <|
        ((fermionicDomEmbed m).map_smul c _).trans
          (congr_arg (c • ·) (fermiCreateCLM_embed m h Φ).symm)

lemma fermiAnnihilCLM_add (m : ℝ) (h₁ h₂ : Lp ℂ 2 (diracModeMeasure m)) :
    fermiAnnihilCLM m (h₁ + h₂) = fermiAnnihilCLM m h₁ + fermiAnnihilCLM m h₂ :=
  (fermiCreateCLM_adjoint m (h₁ + h₂)).symm.trans <|
    (congr_arg ContinuousLinearMap.adjoint (fermiCreateCLM_add m h₁ h₂)).trans <|
      (hilbert_adjoint_add (fermiCreateCLM m h₁) (fermiCreateCLM m h₂)).trans
        (congr_arg₂ (· + ·) (fermiCreateCLM_adjoint m h₁) (fermiCreateCLM_adjoint m h₂))

lemma fermiAnnihilCLM_smul (m : ℝ) (c : ℂ) (h : Lp ℂ 2 (diracModeMeasure m)) :
    fermiAnnihilCLM m (c • h) = star c • fermiAnnihilCLM m h :=
  (fermiCreateCLM_adjoint m (c • h)).symm.trans <|
    (congr_arg ContinuousLinearMap.adjoint (fermiCreateCLM_smul m c h)).trans <|
      (hilbert_adjoint_smul c (fermiCreateCLM m h)).trans
        (congr_arg (star c • ·) (fermiCreateCLM_adjoint m h))

/-! ### Section 2: Self-Adjoint CAR Clifford Operators `B(h)` & Bounded Smeared Dirac Fields -/

/-- Self-adjoint bounded CAR Clifford operator `B(h) := c(h) + c†(h)` on `FermionicFockHilbert m`. -/
def carFieldOp (m : ℝ) (h : Lp ℂ 2 (diracModeMeasure m)) :
    FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m :=
  fermiAnnihilCLM m h + fermiCreateCLM m h

lemma carFieldOp_adjoint (m : ℝ) (h : Lp ℂ 2 (diracModeMeasure m)) :
    (carFieldOp m h).adjoint = carFieldOp m h :=
  (hilbert_adjoint_add (fermiAnnihilCLM m h) (fermiCreateCLM m h)).trans <|
    (congr_arg₂ (· + ·) (fermiAnnihilCLM_adjoint m h) (fermiCreateCLM_adjoint m h)).trans
      (add_comm (fermiCreateCLM m h) (fermiAnnihilCLM m h))

lemma carFieldOp_add (m : ℝ) (h₁ h₂ : Lp ℂ 2 (diracModeMeasure m)) :
    carFieldOp m (h₁ + h₂) = carFieldOp m h₁ + carFieldOp m h₂ :=
  (congr_arg₂ (· + ·) (fermiAnnihilCLM_add m h₁ h₂) (fermiCreateCLM_add m h₁ h₂)).trans
    (hilbert_add_rearr4 _ _ _ _)

lemma carFieldOp_real_smul (m : ℝ) (r : ℝ) (h : Lp ℂ 2 (diracModeMeasure m)) :
    carFieldOp m ((r : ℂ) • h) = (r : ℂ) • carFieldOp m h :=
  have h1 : fermiAnnihilCLM m ((r : ℂ) • h) = (r : ℂ) • fermiAnnihilCLM m h :=
    (fermiAnnihilCLM_smul m (r : ℂ) h).trans (congr_arg (· • fermiAnnihilCLM m h) (Complex.conj_ofReal r))
  (congr_arg₂ (· + ·) h1 (fermiCreateCLM_smul m (r : ℂ) h)).trans (hilbert_smul_add _ _ _)

lemma carFieldOp_neg (m : ℝ) (h : Lp ℂ 2 (diracModeMeasure m)) :
    carFieldOp m (-h) = -carFieldOp m h := by
  have hneg : (-h : Lp ℂ 2 (diracModeMeasure m)) = ((-1 : ℝ) : ℂ) • h := by simp
  exact (congr_arg (carFieldOp m) hneg).trans
    ((carFieldOp_real_smul m (-1) h).trans (hilbert_neg_one_smul (carFieldOp m h)))

lemma carFieldOp_vac (m : ℝ) (h : Lp ℂ 2 (diracModeMeasure m)) :
    carFieldOp m h (fermionicFockVac m) = fermiCreateCLM m h (fermionicFockVac m) := by
  have ha0 : fermiAnnihilCLM m h (fermionicFockVac m) = 0 :=
    (fermiAnnihilCLM_embed m h (diracVac m)).trans <|
      (congr_arg (fermionicDomEmbed m) (annihilOp_vac (diracModeMeasure m) false h)).trans
        (fermionicDomEmbed m).map_zero
  exact (congr_arg (· + fermiCreateCLM m h (fermionicFockVac m)) ha0).trans (zero_add _)

/-- **Exact CAR Clifford Anticommutation Relation:** `{B(h₁), B(h₂)} = 2 Re ⟪h₁, h₂⟫ · I`. -/
theorem carFieldOp_anticomm (m : ℝ) (h₁ h₂ : Lp ℂ 2 (diracModeMeasure m)) :
    (carFieldOp m h₁).comp (carFieldOp m h₂) + (carFieldOp m h₂).comp (carFieldOp m h₁) =
      ((2 * (⟪h₁, h₂⟫_ℂ).re : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _ := by
  have hsum : ⟪h₁, h₂⟫_ℂ + ⟪h₂, h₁⟫_ℂ = ((2 * (⟪h₁, h₂⟫_ℂ).re : ℝ) : ℂ) := by
    have hc : ⟪h₂, h₁⟫_ℂ = (starRingEnd ℂ) ⟪h₁, h₂⟫_ℂ := (inner_conj_symm h₂ h₁).symm
    rw [hc]; apply Complex.ext
    · simp only [Complex.add_re, Complex.conj_re, Complex.ofReal_re]; ring
    · simp only [Complex.add_im, Complex.conj_im, Complex.ofReal_im]; ring
  exact (hilbert_car_anticomm (fermiCLM_car m h₁ h₂) (fermiCLM_car m h₂ h₁)
    (fermiCLM_annihil_anticomm m h₁ h₂) (fermiCLM_create_anticomm m h₁ h₂)).trans
    (congr_arg (· • ContinuousLinearMap.id ℂ _) hsum)

lemma carFieldOp_sq (m : ℝ) (h : Lp ℂ 2 (diracModeMeasure m)) :
    (carFieldOp m h).comp (carFieldOp m h) = ((‖h‖ ^ 2 : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _ := by
  have h1 := carFieldOp_anticomm m h h
  have hre : (⟪h, h⟫_ℂ).re = ‖h‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, RCLike.ofReal_eq_complex_ofReal, ← Complex.ofReal_pow, Complex.ofReal_re]
  exact hilbert_sq_of_double (h1.trans (congr_arg (fun r : ℝ => ((2 * r : ℝ) : ℂ) • ContinuousLinearMap.id ℂ _) hre))

lemma carFieldOp_norm_apply (m : ℝ) (h : Lp ℂ 2 (diracModeMeasure m)) (Ψ : FermionicFockHilbert m) :
    ‖carFieldOp m h Ψ‖ = ‖h‖ * ‖Ψ‖ :=
  hilbert_selfAdj_norm_of_sq (norm_nonneg h) (carFieldOp_adjoint m h) (carFieldOp_sq m h) Ψ

/-- Bounded smeared Dirac field operator `ψ_α(f)` and its adjoint `ψ_α†(f)` on `FermionicFockHilbert m`. -/
def diracFieldCLM {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D) :
    FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m :=
  fermiAnnihilCLM m (diracUMode hm α (conjTestFn f)) + fermiCreateCLM m (diracVMode hm α f)

def diracFieldAdjCLM {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D) :
    FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m :=
  fermiCreateCLM m (diracUMode hm α (conjTestFn f)) + fermiAnnihilCLM m (diracVMode hm α f)

lemma diracFieldCLM_adjoint {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D) :
    (diracFieldCLM hm α f).adjoint = diracFieldAdjCLM hm α f :=
  (hilbert_adjoint_add _ _).trans
    (congr_arg₂ (· + ·) (fermiAnnihilCLM_adjoint m _) (fermiCreateCLM_adjoint m _))

lemma diracFieldCLM_eq_domainOp {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D)
    (Φ : FermionicFockDom m) :
    diracFieldCLM hm α f (fermionicDomEmbed m Φ) =
      (diracDomainOp hm α f (fermionicDomEquiv m Φ) : FermionicFockHilbert m) := by
  have h1 : (diracDomainOp hm α f (fermionicDomEquiv m Φ) : FermionicFockHilbert m) =
      fermionicDomEmbed m (diracField hm α (schwartzToDiracTestFn hm f) Φ) := by
    change fermionicDomEmbed m (diracField hm α (schwartzToDiracTestFn hm f)
      ((fermionicDomEquiv m).symm (fermionicDomEquiv m Φ))) = _
    exact congr_arg (fun u => fermionicDomEmbed m (diracField hm α (schwartzToDiracTestFn hm f) u))
      (fermionicDomEquiv_symm_apply m Φ)
  have h2 : diracFieldCLM hm α f (fermionicDomEmbed m Φ) =
      fermionicDomEmbed m (diracField hm α (schwartzToDiracTestFn hm f) Φ) :=
    (congr_arg₂ (· + ·) (fermiAnnihilCLM_embed m _ Φ) (fermiCreateCLM_embed m _ Φ)).trans
      ((fermionicDomEmbed m).map_add _ _).symm
  exact h2.trans h1.symm

lemma diracFieldAdjCLM_eq_domainOp {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D)
    (Φ : FermionicFockDom m) :
    diracFieldAdjCLM hm α f (fermionicDomEmbed m Φ) =
      (diracAdjDomainOp hm α (conjTestFn f) (fermionicDomEquiv m Φ) : FermionicFockHilbert m) := by
  have h1 : (diracAdjDomainOp hm α (conjTestFn f) (fermionicDomEquiv m Φ) : FermionicFockHilbert m) =
      fermionicDomEmbed m (diracDagField hm α (conjTestFn f) Φ) := by
    change fermionicDomEmbed m (diracDagField hm α (conjTestFn f)
      ((fermionicDomEquiv m).symm (fermionicDomEquiv m Φ))) = _
    exact congr_arg (fun u => fermionicDomEmbed m (diracDagField hm α (conjTestFn f) u))
      (fermionicDomEquiv_symm_apply m Φ)
  have hcc : conjTestFn (conjTestFn f) = f := by ext x; simp [conjTestFn_apply]
  have h2 : diracFieldAdjCLM hm α f (fermionicDomEmbed m Φ) =
      fermionicDomEmbed m (fermiCreate m (diracUMode hm α (conjTestFn f)) Φ +
        fermiAnnihil m (diracVMode hm α f) Φ) :=
    (congr_arg₂ (· + ·) (fermiCreateCLM_embed m _ Φ) (fermiAnnihilCLM_embed m _ Φ)).trans
      ((fermionicDomEmbed m).map_add _ _).symm
  have h3 : fermionicDomEmbed m (fermiCreate m (diracUMode hm α (conjTestFn f)) Φ +
        fermiAnnihil m (diracVMode hm α f) Φ) =
      fermionicDomEmbed m (diracDagField hm α (conjTestFn f) Φ) :=
    congr_arg (fun g => fermionicDomEmbed m (fermiCreate m (diracUMode hm α (conjTestFn f)) Φ +
      fermiAnnihil m (diracVMode hm α g) Φ)) hcc.symm
  exact (h2.trans h3).trans h1.symm

lemma diracFieldAdjCLM_conj_eq_domainOp {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D)
    (Φ : FermionicFockDom m) :
    diracFieldAdjCLM hm α (conjTestFn f) (fermionicDomEmbed m Φ) =
      (diracAdjDomainOp hm α f (fermionicDomEquiv m Φ) : FermionicFockHilbert m) := by
  have hcc : conjTestFn (conjTestFn f) = f := by ext x; simp [conjTestFn_apply]
  exact (diracFieldAdjCLM_eq_domainOp hm α (conjTestFn f) Φ).trans
    (congr_arg (fun g => (diracAdjDomainOp hm α g (fermionicDomEquiv m Φ) : FermionicFockHilbert m)) hcc)

lemma diracFieldCLM_eq_carFieldOp {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D) :
    diracFieldCLM hm α f =
      ((2 : ℂ)⁻¹) • (carFieldOp m (diracVMode hm α f + diracUMode hm α (conjTestFn f)) -
        (I : ℂ) • carFieldOp m (I • diracVMode hm α f + (-I) • diracUMode hm α (conjTestFn f))) := by
  let au := fermiAnnihilCLM m (diracUMode hm α (conjTestFn f))
  let av := fermiAnnihilCLM m (diracVMode hm α f)
  let cu := fermiCreateCLM m (diracUMode hm α (conjTestFn f))
  let cv := fermiCreateCLM m (diracVMode hm α f)
  have h1 : carFieldOp m (diracVMode hm α f + diracUMode hm α (conjTestFn f)) = (av + au) + (cv + cu) :=
    congr_arg₂ (· + ·) (fermiAnnihilCLM_add m _ _) (fermiCreateCLM_add m _ _)
  have h2 : carFieldOp m (I • diracVMode hm α f + (-I) • diracUMode hm α (conjTestFn f)) =
      ((-I) • av + I • au) + (I • cv + (-I) • cu) := by
    have ha1 : fermiAnnihilCLM m (I • diracVMode hm α f) = (-I) • av :=
      (fermiAnnihilCLM_smul m I _).trans (congr_arg (· • av) Complex.conj_I)
    have ha2 : fermiAnnihilCLM m ((-I) • diracUMode hm α (conjTestFn f)) = I • au :=
      (fermiAnnihilCLM_smul m (-I) _).trans (congr_arg (· • au) (by simp))
    have ha : fermiAnnihilCLM m (I • diracVMode hm α f + (-I) • diracUMode hm α (conjTestFn f)) =
        (-I) • av + I • au :=
      (fermiAnnihilCLM_add m _ _).trans (congr_arg₂ (· + ·) ha1 ha2)
    have hc : fermiCreateCLM m (I • diracVMode hm α f + (-I) • diracUMode hm α (conjTestFn f)) =
        I • cv + (-I) • cu :=
      (fermiCreateCLM_add m _ _).trans (congr_arg₂ (· + ·) (fermiCreateCLM_smul m _ _) (fermiCreateCLM_smul m _ _))
    exact congr_arg₂ (· + ·) ha hc
  exact (hilbert_diracField_car_decomp au av cu cv).trans
    (congr_arg (((2 : ℂ)⁻¹) • ·) (congr_arg₂ (· - ·) h1.symm (congr_arg (I • ·) h2.symm)))

end
end SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D
