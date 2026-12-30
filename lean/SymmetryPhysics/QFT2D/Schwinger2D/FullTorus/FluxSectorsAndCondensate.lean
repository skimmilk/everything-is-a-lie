/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorus.LandauDiracMatrix
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorus.LandauIndexTheorem
import SymmetryPhysics.QFT2D.Schwinger2D.SchwingerDiracOp
import SymmetryPhysics.QFT2D.Schwinger2D.Bosonization

/-!
# Topological Flux Sectors `Q ∈ ℤ`: Continuum Index, Berezin Saturation & `θ`-Vacua

Derives the continuum zero-mode classification (`continuum_dirac_zero_mode_classification`:
`n_+ - n_- = Q`, with no other `C¹` magnetic-quasiperiodic zero modes), exact singular-matrix
Berezin bilinear identities, topological selection rules for `landauDiracFinMat Q L` (the
exact `L²([0, 1]²)` matrix of `diracOp2E e (fluxGaugeField e Q)`), and `θ`-weighted collapse of
actual regulated Berezin sums over all `Q ∈ ℤ`. Note on scope: these `θ`-weighted sums evaluate
one fixed constant-curvature background gauge field per sector `Q` (with no gauge-field path
integral and no Maxwell weight `exp(-2π² Q² / e²)`), and cut off `Q = 0` by Fourier modes while
cutting off `Q ≠ 0` by Landau level `L`, so the amplitude `A_L` depends on two separate cutoffs.
Continuum matching to `schwingerChiralCondensate e θ` is stated conditionally on
`2 * A₁ = -chiralCondensateScale e`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.FullTorus

open scoped Real BigOperators Matrix ComplexConjugate
open Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D SymmetryPhysics.LatticeGauge.Grassmann

noncomputable section

/-! ### 1. Genuine Continuum Dirac Zero-Mode Classification & Atiyah–Singer Index on `T²` -/

/-- **Genuine Continuum Dirac Zero-Mode Classification & Atiyah–Singer Index Theorem on `T²`:**
for every `e ≠ 0`, `Q ≠ 0`, and every `C¹` magnetic-quasiperiodic spinor `Ψ : (Fin 2 → ℝ) → (Fin 2 → ℂ)`
solving `diracOp2E e (fluxGaugeField e Q) Ψ = 0` everywhere on `ℝ²`:
- if `Q > 0`, `Ψ x 1 = 0` and `Ψ x 0` is a unique linear combination of `landauZeroMode Q j`
  (`n_+ = |Q| = Q`, `n_- = 0`, index `n_+ - n_- = Q`, with no other zero modes);
- if `Q < 0`, `Ψ x 0 = 0` and `Ψ x 1` is a unique linear combination of `landauZeroMode Q j`
  (`n_+ = 0`, `n_- = |Q| = -Q`, index `n_+ - n_- = Q`, with no other zero modes). -/
theorem continuum_dirac_zero_mode_classification {e : ℝ} (he : e ≠ 0) {Q : ℤ} (hQ : Q ≠ 0)
    {Ψ : (Fin 2 → ℝ) → (Fin 2 → ℂ)} (hΨ_c1 : ContDiff ℝ 1 Ψ)
    (hΨ_mag : IsMagneticQuasiperiodic Q Ψ)
    (hdirac : ∀ x : Fin 2 → ℝ, diracOp2E e (fluxGaugeField e Q) Ψ x = 0) :
    (0 < Q → (∀ x : Fin 2 → ℝ, Ψ x 1 = 0) ∧
      ∃! c : Fin Q.natAbs → ℂ, ∀ x : Fin 2 → ℝ, Ψ x 0 = ∑ j : Fin Q.natAbs, c j * landauZeroMode Q j x) ∧
    (Q < 0 → (∀ x : Fin 2 → ℝ, Ψ x 0 = 0) ∧
      ∃! c : Fin Q.natAbs → ℂ, ∀ x : Fin 2 → ℝ, Ψ x 1 = ∑ j : Fin Q.natAbs, c j * landauZeroMode Q j x) := by
  have heC : (e : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr he
  have h0_c1 : ContDiff ℝ 1 (fun x => Ψ x 0) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 0).contDiff.comp hΨ_c1
  have h1_c1 : ContDiff ℝ 1 (fun x => Ψ x 1) :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) 1).contDiff.comp hΨ_c1
  have h0_mag : IsScalarMagneticQuasiperiodic Q (fun x => Ψ x 0) :=
    ⟨fun x => congrFun (hΨ_mag.1 x) 0, fun x => by simpa using congrFun (hΨ_mag.2 x) 0⟩
  have h1_mag : IsScalarMagneticQuasiperiodic Q (fun x => Ψ x 1) :=
    ⟨fun x => congrFun (hΨ_mag.1 x) 1, fun x => by simpa using congrFun (hΨ_mag.2 x) 1⟩
  have hpd_comp : ∀ (μ : Fin 2) (i : Fin 2) (x : Fin 2 → ℝ), pderiv2D μ Ψ x i = pderiv2D μ (fun y => Ψ y i) x := fun μ i x => by
    unfold pderiv2D
    have hfd := ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) i).hasFDerivAt.comp x
      ((hΨ_c1.differentiable one_ne_zero).differentiableAt).hasFDerivAt).fderiv
    change (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) i) ((fderiv ℝ Ψ x) (eBasis2D μ)) =
      (fderiv ℝ (⇑(ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℂ) i) ∘ Ψ) x) (eBasis2D μ)
    rw [hfd]; rfl
  have hpde0 : ∀ x : Fin 2 → ℝ,
      pderiv2D 0 (fun y => Ψ y 0) x + (1 : ℂ) * Complex.I * pderiv2D 1 (fun y => Ψ y 0) x +
        ((2 * Real.pi * 1 * (Q : ℝ) * x 0 : ℝ) : ℂ) * Ψ x 0 = 0 := fun x => by
    have h := congrFun (hdirac x) 1
    simp only [diracOp2E, fluxGaugeField, γ2E, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val', Pi.zero_apply, hpd_comp, mul_zero, zero_mul, one_mul,
      add_zero] at h
    push_cast at h ⊢
    have hcan : (e : ℂ) * (2 * (Real.pi : ℂ) * (Q : ℂ) / (e : ℂ) * (x 0 : ℂ)) =
        2 * (Real.pi : ℂ) * (Q : ℂ) * (x 0 : ℂ) := by field_simp [heC]
    rw [hcan] at h
    linear_combination h + (2 * (Real.pi : ℂ) * (Q : ℂ) * (x 0 : ℂ) * Ψ x 0) * Complex.I_mul_I
  have hpde1 : ∀ x : Fin 2 → ℝ,
      pderiv2D 0 (fun y => Ψ y 1) x + ((-1 : ℝ) : ℂ) * Complex.I * pderiv2D 1 (fun y => Ψ y 1) x +
        ((2 * Real.pi * (-1) * (Q : ℝ) * x 0 : ℝ) : ℂ) * Ψ x 1 = 0 := fun x => by
    have h := congrFun (hdirac x) 0
    simp only [diracOp2E, fluxGaugeField, γ2E, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val', Pi.zero_apply, hpd_comp, mul_zero, zero_mul, one_mul,
      zero_add] at h
    push_cast at h ⊢
    have hcan : (e : ℂ) * (2 * (Real.pi : ℂ) * (Q : ℂ) / (e : ℂ) * (x 0 : ℂ)) =
        2 * (Real.pi : ℂ) * (Q : ℂ) * (x 0 : ℂ) := by field_simp [heC]
    rw [hcan] at h
    linear_combination h - (2 * (Real.pi : ℂ) * (Q : ℂ) * (x 0 : ℂ) * Ψ x 1) * Complex.I_mul_I
  have hcl0 := magnetic_chiral_pde_classification hQ (Or.inl rfl) h0_c1 h0_mag hpde0
  have hcl1 := magnetic_chiral_pde_classification hQ (Or.inr rfl) h1_c1 h1_mag hpde1
  exact ⟨fun hQpos => by have hQr : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast hQpos
                         exact ⟨hcl1.1 (by linarith), hcl0.2 (by linarith)⟩,
    fun hQneg => by have hQr : (Q : ℝ) < 0 := by exact_mod_cast hQneg
                    exact ⟨hcl0.1 (by linarith), hcl1.2 (by linarith)⟩⟩

/-! ### 2. Exact Grassmann/Berezin Bilinear Insertion Identity -/

/-- Elementary matrix `E_{i₀ j₀}` with `1` at `(i₀, j₀)` and `0` elsewhere. -/
def elemMat {α : Type*} [DecidableEq α] (i₀ j₀ : α) : Matrix α α ℂ :=
  Matrix.of fun i j => if i = i₀ ∧ j = j₀ then 1 else 0

/-- **Exact Single-Bilinear Berezin Formula (valid for singular AND nonsingular `M`):**
`berezinInt (ψ̄_{i₀} ψ_{j₀} * exp(ψ̄ M ψ)) = det(M + E_{i₀ j₀}) - det(M)`. -/
theorem berezinInt_bilinear_exp_fermionAction {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ)
    (i₀ j₀ : Fin n) :
    berezinInt (psiBar i₀ * psi j₀ * gExp (fermionAction M)) =
      (M + elemMat i₀ j₀).det - M.det := by
  have hact_elem : fermionAction (elemMat i₀ j₀) = psiBar i₀ * psi j₀ := by
    unfold fermionAction elemMat
    rw [Finset.sum_eq_single i₀ (fun i _ hi => Finset.sum_eq_zero fun j _ => by simp [hi])
        (fun h => (h (Finset.mem_univ i₀)).elim),
      Finset.sum_eq_single j₀ (fun j _ hj => by simp [hj])
        (fun h => (h (Finset.mem_univ j₀)).elim)]
    simp
  have hsq : (psiBar i₀ * psi j₀) * (psiBar i₀ * psi j₀) = 0 := by
    calc (psiBar i₀ * psi j₀) * (psiBar i₀ * psi j₀)
        = psiBar i₀ * ((psi j₀ * psiBar i₀) * psi j₀) := by simp [mul_assoc]
      _ = psiBar i₀ * ((-(psiBar i₀ * psi j₀)) * psi j₀) := by rw [psi_mul_psiBar_eq_neg]
      _ = 0 := by
            rw [neg_mul, mul_neg, ← mul_assoc, ← mul_assoc, psiBar_mul_self,
              zero_mul, zero_mul, neg_zero]
  have hcomm : fermionAction M * (psiBar i₀ * psi j₀) = (psiBar i₀ * psi j₀) * fermionAction M :=
    (isEven_fermionAction M).mul_comm (psiBar i₀ * psi j₀)
  have hexp_add : gExp (fermionAction (M + elemMat i₀ j₀)) =
      gExp (fermionAction M) + psiBar i₀ * psi j₀ * gExp (fermionAction M) := by
    rw [fermionAction_add, hact_elem,
      gExp_add (fermionAction_apply_empty M) (psiBar_mul_psi_empty i₀ j₀) hcomm,
      gExp_of_sq_zero hsq, mul_add, mul_one,
      (isEven_psiBar_mul_psi i₀ j₀).mul_comm (gExp (fermionAction M))]
  have hdet := berezinInt_exp_fermionAction (M + elemMat i₀ j₀)
  rw [hexp_add, map_add, berezinInt_exp_fermionAction M] at hdet
  exact eq_sub_of_add_eq' hdet

/-! ### 3. Derived Grassmann/Berezin Partition Function Vanishing & `|Q| = 1` Saturation -/

/-- **Derived Bare Partition Function Vanishing in ALL `Q ≠ 0` Sectors.** -/
theorem berezinInt_landauDirac_zero {Q : ℤ} (hQ : Q ≠ 0) (L : ℕ) :
    berezinInt (gExp (fermionAction (landauDiracFinMat Q L))) = 0 := by
  rw [berezinInt_exp_fermionAction, landauDiracFinMat, Matrix.det_reindex_self]
  have hq : 0 < Q.natAbs := Int.natAbs_pos.mpr hQ
  let j₀ : Fin Q.natAbs := ⟨0, hq⟩
  rcases lt_or_gt_of_ne hQ with hneg | hpos
  · let z₀ : LandauIdx Q L := Sum.inr (⟨0, by simp [landauLevelsMinus, not_lt.mpr hneg.le]⟩, j₀)
    refine Matrix.det_eq_zero_of_column_eq_zero z₀ fun r => ?_
    have hker := (landauDiracMat_index_and_zero_modes hQ L).2.2 hneg j₀
    simpa [Matrix.mulVec_single_one, z₀, j₀] using congrFun hker r
  · let z₀ : LandauIdx Q L := Sum.inl (⟨0, by simp [landauLevelsPlus, hpos]⟩, j₀)
    refine Matrix.det_eq_zero_of_column_eq_zero z₀ fun r => ?_
    have hker := (landauDiracMat_index_and_zero_modes hQ L).2.1 hpos j₀
    simpa [Matrix.mulVec_single_one, z₀, j₀] using congrFun hker r

private lemma det_add_elemMat_zero_of_zero_col {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) (i₀ j₀ z : α) (hz_ne : z ≠ j₀) (hz_col : ∀ r, M r z = 0) :
    (M + elemMat i₀ j₀).det = 0 := by
  refine Matrix.det_eq_zero_of_column_eq_zero z fun r => ?_
  rw [Matrix.add_apply, hz_col r, zero_add]; unfold elemMat; rw [Matrix.of_apply, if_neg (by tauto)]

/-- **Derived `|Q| ≥ 2` Vanishing of Every Single Bilinear Insertion.** -/
theorem berezinInt_landauDirac_bilinear_abs_ge_two {Q : ℤ} (hQ : 2 ≤ Q.natAbs) (L : ℕ)
    (i₀ j₀ : Fin (Fintype.card (LandauIdx Q L))) :
    berezinInt (psiBar i₀ * psi j₀ * gExp (fermionAction (landauDiracFinMat Q L))) = 0 := by
  have hQne : Q ≠ 0 := by omega
  have hdet0 : (landauDiracFinMat Q L).det = 0 := by
    have h := berezinInt_landauDirac_zero hQne L; rwa [berezinInt_exp_fermionAction] at h
  rw [berezinInt_bilinear_exp_fermionAction, hdet0, sub_zero]
  let eFin := Fintype.equivFin (LandauIdx Q L)
  have hpick : ∀ (z₀ z₁ : LandauIdx Q L), z₀ ≠ z₁ →
      (∀ r, landauDiracMat Q L r z₀ = 0) → (∀ r, landauDiracMat Q L r z₁ = 0) →
      (landauDiracFinMat Q L + elemMat i₀ j₀).det = 0 := fun z₀ z₁ hne hc₀ hc₁ => by
    have hfin : ∀ z, (∀ r, landauDiracMat Q L r z = 0) →
        ∀ r, landauDiracFinMat Q L r (eFin z) = 0 := fun z hcz r => by
      simp [landauDiracFinMat, Matrix.reindex_apply, Matrix.submatrix_apply, eFin, hcz]
    by_cases h0 : eFin z₀ = j₀
    · exact det_add_elemMat_zero_of_zero_col _ i₀ j₀ (eFin z₁)
        (fun h1 => hne (eFin.injective (h0.trans h1.symm))) (hfin z₁ hc₁)
    · exact det_add_elemMat_zero_of_zero_col _ i₀ j₀ (eFin z₀) h0 (hfin z₀ hc₀)
  let c₀ : Fin Q.natAbs := ⟨0, by omega⟩
  let c₁ : Fin Q.natAbs := ⟨1, by omega⟩
  rcases lt_or_gt_of_ne hQne with hneg | hpos
  · have hcol : ∀ c r, landauDiracMat Q L r (Sum.inr (⟨0, by simp [landauLevelsMinus, not_lt.mpr hneg.le]⟩, c)) = 0 :=
      fun c r => by simpa [Matrix.mulVec_single_one] using congrFun ((landauDiracMat_index_and_zero_modes hQne L).2.2 hneg c) r
    exact hpick _ _ (by intro h; simp [c₀, c₁] at h) (hcol c₀) (hcol c₁)
  · have hcol : ∀ c r, landauDiracMat Q L r (Sum.inl (⟨0, by simp [landauLevelsPlus, hpos]⟩, c)) = 0 :=
      fun c r => by simpa [Matrix.mulVec_single_one] using congrFun ((landauDiracMat_index_and_zero_modes hQne L).2.1 hpos c) r
    exact hpick _ _ (by intro h; simp [c₀, c₁] at h) (hcol c₀) (hcol c₁)

private lemma det_fromBlocks_offDiag_general {α : Type*} [Fintype α] [DecidableEq α]
    (A B C : Matrix α α ℂ) :
    (Matrix.fromBlocks A B C 0).det = (-1 : ℂ) ^ Fintype.card α * B.det * C.det := by
  let J : Matrix (α ⊕ α) (α ⊕ α) ℂ := Matrix.fromBlocks 0 (1 : Matrix α α ℂ) 1 0
  have hmul : J * Matrix.fromBlocks A B C 0 = Matrix.fromBlocks C 0 A B := by
    rw [Matrix.fromBlocks_multiply]; simp
  have hJ : J.det = (-1 : ℂ) ^ Fintype.card α := by
    let e : (α ⊕ α) ≃ (Fin 2 × α) :=
      { toFun := fun s => match s with | Sum.inl a => (0, a) | Sum.inr a => (1, a)
        invFun := fun p => if p.1 = 0 then Sum.inl p.2 else Sum.inr p.2
        left_inv := fun s => by cases s <;> rfl
        right_inv := fun ⟨i, a⟩ => by fin_cases i <;> rfl }
    have hJ_re : Matrix.reindex e e J = Matrix.blockDiagonal (fun _ : α => !![(0 : ℂ), 1; 1, 0]) := by
      ext ⟨i, a⟩ ⟨j, b⟩
      fin_cases i <;> fin_cases j <;> by_cases hab : a = b <;>
        simp [Matrix.reindex_apply, Matrix.submatrix_apply, e, J, Matrix.blockDiagonal_apply, hab]
    rw [← Matrix.det_reindex_self e J, hJ_re, Matrix.det_blockDiagonal]; simp [Matrix.det_fin_two]
  have hJ_sq : (-1 : ℂ) ^ Fintype.card α * (-1 : ℂ) ^ Fintype.card α = 1 := by
    rw [← mul_pow]; norm_num
  have hdet := congrArg Matrix.det hmul
  rw [Matrix.det_mul, hJ, Matrix.det_fromBlocks_zero₁₂] at hdet
  linear_combination (-1 : ℂ) ^ Fintype.card α * hdet - (Matrix.fromBlocks A B C 0).det * hJ_sq

private lemma det_fromBlocks_offDiag_lower {α : Type*} [Fintype α] [DecidableEq α]
    (B C D : Matrix α α ℂ) :
    (Matrix.fromBlocks 0 B C D).det = (-1 : ℂ) ^ Fintype.card α * B.det * C.det := by
  let J : Matrix (α ⊕ α) (α ⊕ α) ℂ := Matrix.fromBlocks 0 (1 : Matrix α α ℂ) 1 0
  have hmul : J * Matrix.fromBlocks 0 B C D * J = Matrix.fromBlocks D C B 0 := by
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]; simp
  have hdet := congrArg Matrix.det hmul
  have hJ_sq : J.det * J.det = 1 := by
    have hJJ : J * J = 1 := by rw [Matrix.fromBlocks_multiply]; simp
    simpa [Matrix.det_mul, Matrix.det_one] using congrArg Matrix.det hJJ
  rw [Matrix.det_mul, Matrix.det_mul, mul_right_comm, hJ_sq, one_mul,
    det_fromBlocks_offDiag_general] at hdet
  linear_combination hdet

private lemma det_fromBlocks_unit_landauDiag (L : ℕ) :
    let Dnz : Matrix (Fin L) (Fin L) ℂ :=
      Matrix.diagonal (fun k : Fin L => ((Real.sqrt (4 * Real.pi * ((k.1 + 1 : ℕ) : ℝ)) : ℝ) : ℂ))
    (Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 (Matrix.fromBlocks 0 (-Dnz) Dnz 0)).det =
      (((∏ n ∈ Finset.range L, (4 * Real.pi * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) := by
  intro Dnz
  rw [Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul, det_fromBlocks_offDiag_general,
    Matrix.det_neg, Fintype.card_fin]
  have hsign : (-1 : ℂ) ^ L * (-1 : ℂ) ^ L = 1 := by rw [← mul_pow]; norm_num
  have hD_sq : Dnz.det * Dnz.det =
      (((∏ n ∈ Finset.range L, (4 * Real.pi * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) := by
    rw [Matrix.det_diagonal, ← Finset.prod_mul_distrib, Complex.ofReal_prod,
      ← Fin.prod_univ_eq_prod_range]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by positivity)]
  linear_combination Dnz.det * Dnz.det * hsign + hD_sq

/-- **Derived `Q = 0` Chiral Selection Rule (both `+` and `-` chiralities):**
in the zero-flux sector `Q = 0`, for EVERY finite mode set `S`, twist `h`, coupling `e`, and
gauge potential `Ahat`, inserting ANY same-chirality bilinear `ψ̄_+ ψ_+` or `ψ̄_- ψ_-` into
`diracFinMat S h e Ahat` yields `0` identically. -/
theorem berezinInt_zeroFlux_chiral_bilinear_zero (S : Finset (ℤ × ℤ)) (h : Fin 2 → ℝ) (e : ℝ)
    (Ahat : Fin 2 → (ℤ × ℤ) → ℂ) (k l : S) (χ : Fin 2) :
    let eFin := Fintype.equivFin (S × Fin 2)
    berezinInt (psiBar (eFin (k, χ)) * psi (eFin (l, χ)) *
        gExp (fermionAction (diracFinMat S h e Ahat))) = 0 := by
  intro eFin
  rw [berezinInt_bilinear_exp_fermionAction, sub_eq_zero]
  let eC := chiralIdxEquiv S
  have hsplit : Matrix.reindex (eFin.symm.trans eC) (eFin.symm.trans eC)
      (diracFinMat S h e Ahat + elemMat (eFin (k, χ)) (eFin (l, χ))) =
      Matrix.reindex eC eC (diracModeMat S h e Ahat) +
      Matrix.reindex (eFin.symm.trans eC) (eFin.symm.trans eC)
        (elemMat (eFin (k, χ)) (eFin (l, χ))) := by
    ext s t
    rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply, Matrix.add_apply,
      Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    simp [diracFinMat, Matrix.reindex_apply, Matrix.submatrix_apply, eFin]
  have hχ : χ = 0 ∨ χ = 1 := by fin_cases χ <;> simp
  rcases hχ with rfl | rfl
  · have hre : Matrix.reindex (eFin.symm.trans eC) (eFin.symm.trans eC)
        (diracFinMat S h e Ahat + elemMat (eFin (k, 0)) (eFin (l, 0))) =
        Matrix.fromBlocks (elemMat k l) (gaugedDiracBlock S h e Ahat)
          (gaugedDiracBlockLower S h e Ahat) 0 := by
      rw [hsplit, diracModeMat_reindex_chiral]
      ext s t; rw [Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      cases s <;> cases t <;> simp [elemMat, eC, chiralIdxEquiv]
    rw [← Matrix.det_reindex_self (eFin.symm.trans eC), hre, det_fromBlocks_offDiag_general,
      diracFinMat, Matrix.det_reindex_self, ← Matrix.det_reindex_self eC,
      diracModeMat_reindex_chiral, det_fromBlocks_offDiag_general]
  · have hre : Matrix.reindex (eFin.symm.trans eC) (eFin.symm.trans eC)
        (diracFinMat S h e Ahat + elemMat (eFin (k, 1)) (eFin (l, 1))) =
        Matrix.fromBlocks 0 (gaugedDiracBlock S h e Ahat)
          (gaugedDiracBlockLower S h e Ahat) (elemMat k l) := by
      rw [hsplit, diracModeMat_reindex_chiral]
      ext s t; rw [Matrix.add_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
      cases s <;> cases t <;> simp [elemMat, eC, chiralIdxEquiv]
    rw [← Matrix.det_reindex_self (eFin.symm.trans eC), hre, det_fromBlocks_offDiag_lower,
      diracFinMat, Matrix.det_reindex_self, ← Matrix.det_reindex_self eC,
      diracModeMat_reindex_chiral, det_fromBlocks_offDiag_general]

/-- **Derived `Q = +1` Zero-Mode Chiral Bilinear Saturation Theorem.** -/
theorem berezinInt_landauDirac_bilinear_pos_one (L : ℕ) :
    let eFin := Fintype.equivFin (LandauIdx 1 L)
    let z₀ : LandauIdx 1 L := Sum.inl (⟨0, by simp [landauLevelsPlus]⟩, ⟨0, by decide⟩)
    berezinInt (psiBar (eFin z₀) * psi (eFin z₀) *
        gExp (fermionAction (landauDiracFinMat 1 L))) =
      (((∏ n ∈ Finset.range L, (4 * Real.pi * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) ∧
    (0 < ∏ n ∈ Finset.range L, (4 * Real.pi * ((n + 1 : ℕ) : ℝ))) ∧
    (∀ (m₁ m₂ : Fin (landauLevelsMinus 1 L)),
      berezinInt (psiBar (eFin (Sum.inr (m₁, ⟨0, by decide⟩))) *
          psi (eFin (Sum.inr (m₂, ⟨0, by decide⟩))) *
          gExp (fermionAction (landauDiracFinMat 1 L))) = 0) := by
  intro eFin z₀
  have hpos_prod : 0 < ∏ n ∈ Finset.range L, (4 * Real.pi * ((n + 1 : ℕ) : ℝ)) :=
    Finset.prod_pos fun n _ => by positivity
  have hdet0 : (landauDiracFinMat 1 L).det = 0 := by
    have h := berezinInt_landauDirac_zero one_ne_zero L; rwa [berezinInt_exp_fermionAction] at h
  refine ⟨?_, hpos_prod, ?_⟩
  · rw [berezinInt_bilinear_exp_fermionAction, hdet0, sub_zero]
    let eS : LandauIdx 1 L ≃ Unit ⊕ (Fin L ⊕ Fin L) :=
      { toFun := fun s => match s with
          | Sum.inl (n, _) =>
            if h : n.1 = 0 then Sum.inl ()
            else Sum.inr (Sum.inl ⟨n.1 - 1, by have := n.2; simp [landauLevelsPlus] at this; omega⟩)
          | Sum.inr (m, _) => Sum.inr (Sum.inr ⟨m.1, by simpa [landauLevelsMinus] using m.2⟩)
        invFun := fun t => match t with
          | Sum.inl () => z₀
          | Sum.inr (Sum.inl k) => Sum.inl (⟨k.1 + 1, by simp [landauLevelsPlus]⟩, ⟨0, by decide⟩)
          | Sum.inr (Sum.inr k) => Sum.inr (⟨k.1, by simp [landauLevelsMinus]⟩, ⟨0, by decide⟩)
        left_inv := fun s => by
          rcases s with ⟨n, j⟩ | ⟨m, j⟩
          · have hj : j = ⟨0, by decide⟩ := Fin.ext (by have := j.2; simp at this; omega)
            subst hj; by_cases h : n.1 = 0
            · simp [h, z₀, Fin.ext_iff]
            · simp [h, Fin.ext_iff]; omega
          · have hj : j = ⟨0, by decide⟩ := Fin.ext (by have := j.2; simp at this; omega)
            subst hj; simp
        right_inv := fun t => by rcases t with ⟨⟩ | (k | k) <;> simp [z₀] }
    let Dnz : Matrix (Fin L) (Fin L) ℂ :=
      Matrix.diagonal (fun k : Fin L => ((Real.sqrt (4 * Real.pi * ((k.1 + 1 : ℕ) : ℝ)) : ℝ) : ℂ))
    have hre : Matrix.reindex (eFin.symm.trans eS) (eFin.symm.trans eS)
        (landauDiracFinMat 1 L + elemMat (eFin z₀) (eFin z₀)) =
        Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 (Matrix.fromBlocks 0 (-Dnz) Dnz 0) := by
      ext s t; rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply]
      have hL : ∀ u v, landauDiracFinMat 1 L (eFin u) (eFin v) = landauDiracMat 1 L u v := fun u v => by
        simp [landauDiracFinMat, Matrix.reindex_apply, Matrix.submatrix_apply, eFin]
      simp only [Equiv.symm_trans_apply, Equiv.symm_symm, hL]
      rcases s with ⟨⟩ | (a | a) <;> rcases t with ⟨⟩ | (b | b) <;>
        try simp [eS, z₀, landauDiracMat, landauDMinus, landauDPlus, elemMat]
      · by_cases hab : a = b
        · subst hab; simp [Dnz]
        · have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h); simp [Dnz, hab, hne]
      · by_cases hab : a = b
        · subst hab; simp [Dnz]
        · have hne : b.1 ≠ a.1 := fun h => hab (Fin.ext h.symm); simp [Dnz, hab, hne]
    rw [← Matrix.det_reindex_self (eFin.symm.trans eS), hre]
    exact det_fromBlocks_unit_landauDiag L
  · intro m₁ m₂
    rw [berezinInt_bilinear_exp_fermionAction, hdet0, sub_zero]
    refine det_add_elemMat_zero_of_zero_col _ _ _ (eFin z₀)
      (fun h => by have := eFin.injective h; simp [z₀] at this) fun r => ?_
    have hcol := congrFun ((landauDiracMat_index_and_zero_modes one_ne_zero L).2.1 (by decide) ⟨0, by decide⟩) (eFin.symm r)
    simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply] at hcol
    simpa [landauDiracFinMat, Matrix.reindex_apply, Matrix.submatrix_apply, eFin, z₀] using hcol

/-- **Derived `Q = -1` Zero-Mode Chiral Bilinear Saturation Theorem.** -/
theorem berezinInt_landauDirac_bilinear_neg_one (L : ℕ) :
    let eFin := Fintype.equivFin (LandauIdx (-1) L)
    let z₀ : LandauIdx (-1) L := Sum.inr (⟨0, by simp [landauLevelsMinus]⟩, ⟨0, by decide⟩)
    berezinInt (psiBar (eFin z₀) * psi (eFin z₀) *
        gExp (fermionAction (landauDiracFinMat (-1) L))) =
      (((∏ n ∈ Finset.range L, (4 * Real.pi * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) ∧
    (∀ (n₁ n₂ : Fin (landauLevelsPlus (-1) L)),
      berezinInt (psiBar (eFin (Sum.inl (n₁, ⟨0, by decide⟩))) *
          psi (eFin (Sum.inl (n₂, ⟨0, by decide⟩))) *
          gExp (fermionAction (landauDiracFinMat (-1) L))) = 0) := by
  intro eFin z₀
  have hdet0 : (landauDiracFinMat (-1) L).det = 0 := by
    have h := berezinInt_landauDirac_zero (by decide : (-1 : ℤ) ≠ 0) L; rwa [berezinInt_exp_fermionAction] at h
  constructor
  · rw [berezinInt_bilinear_exp_fermionAction, hdet0, sub_zero]
    let eS : LandauIdx (-1) L ≃ Unit ⊕ (Fin L ⊕ Fin L) :=
      { toFun := fun s => match s with
          | Sum.inl (n, _) => Sum.inr (Sum.inl ⟨n.1, by simpa [landauLevelsPlus] using n.2⟩)
          | Sum.inr (m, _) =>
            if h : m.1 = 0 then Sum.inl ()
            else Sum.inr (Sum.inr ⟨m.1 - 1, by have := m.2; simp [landauLevelsMinus] at this; omega⟩)
        invFun := fun t => match t with
          | Sum.inl () => z₀
          | Sum.inr (Sum.inl k) => Sum.inl (⟨k.1, by simp [landauLevelsPlus]⟩, ⟨0, by decide⟩)
          | Sum.inr (Sum.inr k) => Sum.inr (⟨k.1 + 1, by simp [landauLevelsMinus]⟩, ⟨0, by decide⟩)
        left_inv := fun s => by
          rcases s with ⟨n, j⟩ | ⟨m, j⟩
          · have hj : j = ⟨0, by decide⟩ := Fin.ext (by have := j.2; simp at this; omega)
            subst hj; simp
          · have hj : j = ⟨0, by decide⟩ := Fin.ext (by have := j.2; simp at this; omega)
            subst hj; by_cases h : m.1 = 0
            · simp [h, z₀, Fin.ext_iff]
            · simp [h, Fin.ext_iff]; omega
        right_inv := fun t => by rcases t with ⟨⟩ | (k | k) <;> simp [z₀] }
    let Dnz : Matrix (Fin L) (Fin L) ℂ :=
      Matrix.diagonal (fun k : Fin L => ((Real.sqrt (4 * Real.pi * ((k.1 + 1 : ℕ) : ℝ)) : ℝ) : ℂ))
    have hre : Matrix.reindex (eFin.symm.trans eS) (eFin.symm.trans eS)
        (landauDiracFinMat (-1) L + elemMat (eFin z₀) (eFin z₀)) =
        Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 0 (Matrix.fromBlocks 0 (-Dnz) Dnz 0) := by
      ext s t; rw [Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.add_apply]
      have hL : ∀ u v, landauDiracFinMat (-1) L (eFin u) (eFin v) = landauDiracMat (-1) L u v := fun u v => by
        simp [landauDiracFinMat, Matrix.reindex_apply, Matrix.submatrix_apply, eFin]
      simp only [Equiv.symm_trans_apply, Equiv.symm_symm, hL]
      rcases s with ⟨⟩ | (a | a) <;> rcases t with ⟨⟩ | (b | b) <;>
        try simp [eS, z₀, landauDiracMat, landauDMinus, landauDPlus, elemMat]
      · by_cases hab : a = b
        · subst hab; simp [Dnz]
        · have hne : b.1 ≠ a.1 := fun h => hab (Fin.ext h.symm); simp [Dnz, hab, hne]
      · by_cases hab : a = b
        · subst hab; simp [Dnz]
        · have hne : a.1 ≠ b.1 := fun h => hab (Fin.ext h); simp [Dnz, hab, hne]
    rw [← Matrix.det_reindex_self (eFin.symm.trans eS), hre]
    exact det_fromBlocks_unit_landauDiag L
  · intro n₁ n₂
    rw [berezinInt_bilinear_exp_fermionAction, hdet0, sub_zero]
    refine det_add_elemMat_zero_of_zero_col _ _ _ (eFin z₀)
      (fun h => by have := eFin.injective h; simp [z₀] at this) fun r => ?_
    have hcol := congrFun ((landauDiracMat_index_and_zero_modes (by decide : (-1 : ℤ) ≠ 0) L).2.2 (by decide) ⟨0, by decide⟩) (eFin.symm r)
    simp only [Matrix.mulVec_single_one, Matrix.col_apply, Pi.zero_apply] at hcol
    simpa [landauDiracFinMat, Matrix.reindex_apply, Matrix.submatrix_apply, eFin, z₀] using hcol

/-! ### 4. Actual Berezin `θ`-Vacuum Sums Across All `Q ∈ ℤ` & Derived Sector Collapse -/

/-- Lowest positive-chirality mode index in `LandauIdx Q (L + 1)` for any `Q ≠ 0`. -/
def landauPlusZeroIdx {Q : ℤ} (hQ : Q ≠ 0) (L : ℕ) : Fin (Fintype.card (LandauIdx Q (L + 1))) :=
  Fintype.equivFin (LandauIdx Q (L + 1))
    (Sum.inl (⟨0, by unfold landauLevelsPlus; split_ifs <;> omega⟩, ⟨0, Int.natAbs_pos.mpr hQ⟩))

/-- Lowest negative-chirality mode index in `LandauIdx Q (L + 1)` for any `Q ≠ 0`. -/
def landauMinusZeroIdx {Q : ℤ} (hQ : Q ≠ 0) (L : ℕ) : Fin (Fintype.card (LandauIdx Q (L + 1))) :=
  Fintype.equivFin (LandauIdx Q (L + 1))
    (Sum.inr (⟨0, by unfold landauLevelsMinus; split_ifs <;> omega⟩, ⟨0, Int.natAbs_pos.mpr hQ⟩))

/-- Actual sector-`Q` regulated Berezin partition function (`diracFinMat` for `Q = 0`,
`landauDiracFinMat Q (L + 1)` for `Q ≠ 0`). -/
def sectorBerezinZ (S : Finset (ℤ × ℤ)) (h : Fin 2 → ℝ) (e : ℝ)
    (Ahat : Fin 2 → (ℤ × ℤ) → ℂ) (L : ℕ) (Q : ℤ) : ℂ :=
  if Q = 0 then berezinInt (gExp (fermionAction (diracFinMat S h e Ahat)))
  else berezinInt (gExp (fermionAction (landauDiracFinMat Q (L + 1))))

/-- Actual sector-`Q` regulated Berezin `(+)`-chirality bilinear insertion. -/
def sectorBerezinBilinearPlus (S : Finset (ℤ × ℤ)) (h : Fin 2 → ℝ) (e : ℝ)
    (Ahat : Fin 2 → (ℤ × ℤ) → ℂ) (k₀ : S) (L : ℕ) (Q : ℤ) : ℂ :=
  if hQ : Q = 0 then
    let eFin := Fintype.equivFin (S × Fin 2)
    berezinInt (psiBar (eFin (k₀, 0)) * psi (eFin (k₀, 0)) * gExp (fermionAction (diracFinMat S h e Ahat)))
  else
    berezinInt (psiBar (landauPlusZeroIdx hQ L) * psi (landauPlusZeroIdx hQ L) *
      gExp (fermionAction (landauDiracFinMat Q (L + 1))))

/-- Actual sector-`Q` regulated Berezin `(-)`-chirality bilinear insertion. -/
def sectorBerezinBilinearMinus (S : Finset (ℤ × ℤ)) (h : Fin 2 → ℝ) (e : ℝ)
    (Ahat : Fin 2 → (ℤ × ℤ) → ℂ) (k₀ : S) (L : ℕ) (Q : ℤ) : ℂ :=
  if hQ : Q = 0 then
    let eFin := Fintype.equivFin (S × Fin 2)
    berezinInt (psiBar (eFin (k₀, 1)) * psi (eFin (k₀, 1)) * gExp (fermionAction (diracFinMat S h e Ahat)))
  else
    berezinInt (psiBar (landauMinusZeroIdx hQ L) * psi (landauMinusZeroIdx hQ L) *
      gExp (fermionAction (landauDiracFinMat Q (L + 1))))

/-- `θ`-weighted sum of actual sector Berezin partition functions over ALL `Q ∈ ℤ`. -/
def thetaBerezinPartition (S : Finset (ℤ × ℤ)) (h : Fin 2 → ℝ) (e : ℝ)
    (Ahat : Fin 2 → (ℤ × ℤ) → ℂ) (L : ℕ) (θ : ℝ) : ℂ :=
  ∑' Q : ℤ, Complex.exp (Complex.I * (θ : ℂ) * (Q : ℂ)) * sectorBerezinZ S h e Ahat L Q

/-- `θ`-weighted expectation of the `(+)`-chirality bilinear summed over ALL `Q ∈ ℤ`. -/
def thetaBerezinCondPlus (S : Finset (ℤ × ℤ)) (h : Fin 2 → ℝ) (e : ℝ)
    (Ahat : Fin 2 → (ℤ × ℤ) → ℂ) (k₀ : S) (L : ℕ) (θ : ℝ) : ℂ :=
  (∑' Q : ℤ, Complex.exp (Complex.I * (θ : ℂ) * (Q : ℂ)) * sectorBerezinBilinearPlus S h e Ahat k₀ L Q) /
    thetaBerezinPartition S h e Ahat L θ

/-- `θ`-weighted expectation of the `(-)`-chirality bilinear summed over ALL `Q ∈ ℤ`. -/
def thetaBerezinCondMinus (S : Finset (ℤ × ℤ)) (h : Fin 2 → ℝ) (e : ℝ)
    (Ahat : Fin 2 → (ℤ × ℤ) → ℂ) (k₀ : S) (L : ℕ) (θ : ℝ) : ℂ :=
  (∑' Q : ℤ, Complex.exp (Complex.I * (θ : ℂ) * (Q : ℂ)) * sectorBerezinBilinearMinus S h e Ahat k₀ L Q) /
    thetaBerezinPartition S h e Ahat L θ

/-- **Derived `θ`-Vacuum Sector Collapse & Exact Regulated Berezin Evaluation:**
summing the actual Berezin integrals across all `Q ∈ ℤ`:
- `Z_L(θ)` collapses strictly to `Q = 0` (`det D₀`);
- `⟨ψ̄_+ ψ_+⟩_{L, θ}` collapses strictly to `Q = +1` (`A_L e^{iθ}`);
- `⟨ψ̄_- ψ_-⟩_{L, θ}` collapses strictly to `Q = -1` (`A_L e^{-iθ}`);
- the total condensate equals `2 A_L cos θ`, and the cluster product `⟨ψ̄_+ ψ_+⟩_{L, θ} ⟨ψ̄_- ψ_-⟩_{L, θ} = A_L²`
  is strictly `θ`-independent, where `A_L = (∏_{n=1}^{L+1} 4π n) / det D₀`. -/
theorem thetaBerezin_exact_eval (S : Finset (ℤ × ℤ)) (h : Fin 2 → ℝ) (e : ℝ)
    (Ahat : Fin 2 → (ℤ × ℤ) → ℂ) (k₀ : S) (L : ℕ) (θ : ℝ) :
    let A_L : ℂ := (((∏ n ∈ Finset.range (L + 1), (4 * Real.pi * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) /
      (diracFinMat S h e Ahat).det
    thetaBerezinPartition S h e Ahat L θ = (diracFinMat S h e Ahat).det ∧
    thetaBerezinCondPlus S h e Ahat k₀ L θ = A_L * Complex.exp (Complex.I * (θ : ℂ)) ∧
    thetaBerezinCondMinus S h e Ahat k₀ L θ = A_L * Complex.exp (-(Complex.I * (θ : ℂ))) ∧
    thetaBerezinCondPlus S h e Ahat k₀ L θ + thetaBerezinCondMinus S h e Ahat k₀ L θ =
      (2 * A_L) * ((Real.cos θ : ℝ) : ℂ) ∧
    thetaBerezinCondPlus S h e Ahat k₀ L θ * thetaBerezinCondMinus S h e Ahat k₀ L θ = A_L ^ 2 := by
  intro A_L
  have hZ : thetaBerezinPartition S h e Ahat L θ = (diracFinMat S h e Ahat).det := by
    unfold thetaBerezinPartition
    rw [tsum_eq_single (0 : ℤ) (fun Q hQ => by
      simp [sectorBerezinZ, hQ, berezinInt_landauDirac_zero hQ (L + 1)])]
    simp only [sectorBerezinZ, ↓reduceIte, Int.cast_zero, mul_zero, Complex.exp_zero, one_mul,
      berezinInt_exp_fermionAction]
  have hp_zero : ∀ Q : ℤ, Q ≠ 1 → sectorBerezinBilinearPlus S h e Ahat k₀ L Q = 0 := fun Q hQ1 => by
    by_cases hQ0 : Q = 0
    · simp only [sectorBerezinBilinearPlus, dif_pos hQ0]
      exact berezinInt_zeroFlux_chiral_bilinear_zero S h e Ahat k₀ k₀ 0
    · simp only [sectorBerezinBilinearPlus, dif_neg hQ0]
      by_cases hQm1 : Q = -1
      · subst hQm1
        exact (berezinInt_landauDirac_bilinear_neg_one (L + 1)).2 _ _
      · exact berezinInt_landauDirac_bilinear_abs_ge_two (by omega) (L + 1) _ _
  have hm_zero : ∀ Q : ℤ, Q ≠ -1 → sectorBerezinBilinearMinus S h e Ahat k₀ L Q = 0 := fun Q hQm1 => by
    by_cases hQ0 : Q = 0
    · simp only [sectorBerezinBilinearMinus, dif_pos hQ0]
      exact berezinInt_zeroFlux_chiral_bilinear_zero S h e Ahat k₀ k₀ 1
    · simp only [sectorBerezinBilinearMinus, dif_neg hQ0]
      by_cases hQ1 : Q = 1
      · subst hQ1
        exact (berezinInt_landauDirac_bilinear_pos_one (L + 1)).2.2 _ _
      · exact berezinInt_landauDirac_bilinear_abs_ge_two (by omega) (L + 1) _ _
  have hp : thetaBerezinCondPlus S h e Ahat k₀ L θ = A_L * Complex.exp (Complex.I * (θ : ℂ)) := by
    unfold thetaBerezinCondPlus
    rw [hZ, tsum_eq_single (1 : ℤ) (fun Q hQ => by rw [hp_zero Q hQ, mul_zero])]
    have h1 : sectorBerezinBilinearPlus S h e Ahat k₀ L 1 =
        (((∏ n ∈ Finset.range (L + 1), (4 * Real.pi * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) := by
      simp only [sectorBerezinBilinearPlus, dif_neg one_ne_zero, landauPlusZeroIdx]
      exact (berezinInt_landauDirac_bilinear_pos_one (L + 1)).1
    rw [h1, Int.cast_one, mul_one]; dsimp [A_L]; ring
  have hm : thetaBerezinCondMinus S h e Ahat k₀ L θ = A_L * Complex.exp (-(Complex.I * (θ : ℂ))) := by
    unfold thetaBerezinCondMinus
    rw [hZ, tsum_eq_single (-1 : ℤ) (fun Q hQ => by rw [hm_zero Q hQ, mul_zero])]
    have hm1 : sectorBerezinBilinearMinus S h e Ahat k₀ L (-1) =
        (((∏ n ∈ Finset.range (L + 1), (4 * Real.pi * ((n + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) := by
      simp only [sectorBerezinBilinearMinus, dif_neg (by decide : (-1 : ℤ) ≠ 0), landauMinusZeroIdx]
      exact (berezinInt_landauDirac_bilinear_neg_one (L + 1)).1
    rw [hm1, Int.cast_neg, Int.cast_one, mul_neg_one]; dsimp [A_L]; ring
  refine ⟨hZ, hp, hm, ?_, ?_⟩
  · rw [hp, hm, Complex.ofReal_cos, Complex.cos]
    have h1 : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp (Complex.I * (θ : ℂ)) := by ring_nf
    have h2 : Complex.exp (-(θ : ℂ) * Complex.I) = Complex.exp (-(Complex.I * (θ : ℂ))) := by ring_nf
    rw [h1, h2]; ring
  · rw [hp, hm, mul_mul_mul_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one, sq]

/-- **Conditional Continuum Bosonization & Cluster Decomposition Matching:**
given any renormalized `Q = ±1` / `Q = 0` determinant ratio `A₁ : ℝ` satisfying the continuum
matching hypothesis `2 * A₁ = -chiralCondensateScale e`, the `θ`-vacuum chiral condensate
`A₁ e^{iθ} + A₁ e^{-iθ}` equals `schwingerChiralCondensate e θ = -Σ(e) cos θ`, and the
`θ`-independent cluster product `(A₁ e^{iθ})(A₁ e^{-iθ}) = A₁²` equals the long-distance limit
`lim_{r → ∞} schwingerChiralCorrelator e r`. -/
theorem theta_vacuum_continuum_matching {e A₁ : ℝ} (he : e ≠ 0)
    (hA₁ : 2 * A₁ = -chiralCondensateScale e) (θ : ℝ) :
    (A₁ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) + (A₁ : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ))) =
      ((schwingerChiralCondensate e θ : ℝ) : ℂ) ∧
    ((A₁ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) * ((A₁ : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))) =
      (((A₁ ^ 2 : ℝ) : ℂ)) ∧
    Tendsto (fun r : ℝ => ((schwingerChiralCorrelator e r : ℝ) : ℂ)) atTop (nhds (((A₁ ^ 2 : ℝ) : ℂ))) := by
  have hprod : ((A₁ : ℂ) * Complex.exp (Complex.I * (θ : ℂ))) *
      ((A₁ : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ)))) = (((A₁ ^ 2 : ℝ) : ℂ)) := by
    rw [mul_mul_mul_comm, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero, mul_one]
    push_cast; ring
  have hsq : A₁ ^ 2 = (chiralCondensateScale e / 2) ^ 2 := by
    have h1 : A₁ = -(chiralCondensateScale e / 2) := by linarith
    rw [h1]; ring
  refine ⟨?_, hprod, ?_⟩
  · rw [show (A₁ : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) + (A₁ : ℂ) * Complex.exp (-(Complex.I * (θ : ℂ))) =
      (2 * (A₁ : ℂ)) * ((Real.cos θ : ℝ) : ℂ) by
        rw [Complex.ofReal_cos, Complex.cos]
        have h1 : Complex.exp ((θ : ℂ) * Complex.I) = Complex.exp (Complex.I * (θ : ℂ)) := by ring_nf
        have h2 : Complex.exp (-(θ : ℂ) * Complex.I) = Complex.exp (-(Complex.I * (θ : ℂ))) := by ring_nf
        rw [h1, h2]; ring]
    unfold schwingerChiralCondensate
    have hC := congrArg (Complex.ofReal) hA₁
    push_cast at hC
    rw [Complex.ofReal_mul, Complex.ofReal_neg]
    linear_combination ((Real.cos θ : ℝ) : ℂ) * hC
  · rw [hsq]
    exact (Complex.continuous_ofReal.tendsto _).comp (tendsto_schwingerChiralCorrelator he).1

/-- Concrete non-vacuity check verifying `diracOp2E_landauBasisSpinor_matrix_element`,
actual regulated Berezin `θ`-vacuum sums over `Q ∈ ℤ` (for `S = {(0, 0)}`, antiperiodic twist,
`L = 0`), and `Q = 2` vanishing. -/
theorem fluxSectors_nonvacuity_check :
    let S : Finset (ℤ × ℤ) := {(0, 0)}
    let h : Fin 2 → ℝ := fun _ => 1 / 2
    let k₀ : S := ⟨(0, 0), Finset.mem_singleton_self _⟩
    (∀ r c : LandauIdx 1 1,
      (∫ x₀ in (0 : ℝ)..1, ∫ x₁ in (0 : ℝ)..1,
        ∑ α : Fin 2, conj (landauBasisSpinor 1 1 r ![x₀, x₁] α) *
          diracOp2E 1 (fluxGaugeField 1 1) (landauBasisSpinor 1 1 c) ![x₀, x₁] α) =
        landauDiracMat 1 1 r c) ∧
    thetaBerezinPartition S h 1 (fun _ _ => 0) 0 0 = (diracFinMat S h 1 (fun _ _ => 0)).det ∧
    thetaBerezinCondPlus S h 1 (fun _ _ => 0) k₀ 0 0 =
      ((4 * Real.pi : ℝ) : ℂ) / (diracFinMat S h 1 (fun _ _ => 0)).det ∧
    (∀ i j, berezinInt (psiBar i * psi j * gExp (fermionAction (landauDiracFinMat 2 1))) = 0) := by
  intro S h k₀
  have hev := thetaBerezin_exact_eval S h 1 (fun _ _ => 0) k₀ 0 0
  refine ⟨fun r c => diracOp2E_landauBasisSpinor_matrix_element one_ne_zero one_ne_zero 1 r c,
    hev.1, ?_, fun i j => berezinInt_landauDirac_bilinear_abs_ge_two (by decide) 1 i j⟩
  simpa using hev.2.1

end

end SymmetryPhysics.QFT2D.Schwinger2D.FullTorus
