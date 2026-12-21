/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Topology.DiracEta.LensSpace3DDiracEta
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Data.Int.GCD

/-!
# General Inhomogeneous 3D Lens Spaces `L(m; w₁, w₂)`: Weighted Dirac Equivariance and Donnelly `η`-Invariant

1. Weighted `Spin(4) × U(1)` action on `P_k(ℂ²) ⊗ Δ₄^±`, exact chiral Dirac equivariance, and
   exact factorization of the harmonic spinor trace asymmetry via the `Δ₄^±` supertrace.
2. Uniform 4-variable Cauchy generating function for `Tr_{P_k}(gPolyGen α β)` and the equivariant
   Dirac asymmetry, valid for all `(φ₊, φ₋, γ) ∈ ℝ³` and `|t| < 1`.
3. Exact Abel limit `t → 1⁻` yielding the real trigonometric Donnelly / Atiyah–Patodi–Singer
   formula for `L(m; w₁, w₂)` with spin / `Spinᶜ` twist `s` (`Even (w₁ + w₂ + s)`), exact recovery
   of `η(L(m; 1)) = -(m² - 1) / (6m)`, orientation reversal `η(L(m; w₁, -w₂), s) = -η(L(m; w₁, w₂), s)`,
   and weight/twist shift invariance.
-/

noncomputable section
namespace EverythingIsALie.Topology.LensSpace3DGeneralTwist
open Complex Real Filter _root_.Topology Matrix MvPolynomial BigOperators
open EverythingIsALie.Topology.LensSpace3DDiracEta

/-! ## Part 1: Weighted `Spin(4) × U(1)` Action, Dirac Equivariance, and Supertrace Asymmetry -/

private abbrev toM (d : Fin 4 → ℕ) : Fin 4 →₀ ℕ := Finsupp.equivFunOnFinite.symm d
private lemma mem_deg4_iff {k : ℕ} {d : Fin 4 → ℕ} : d ∈ deg4 k ↔ d 0 + d 1 + d 2 + d 3 = k := by
  simp only [deg4, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range, and_iff_right_iff_imp]
  intro h i; fin_cases i <;> dsimp <;> omega
private lemma deg_eq_sum4 (d : Fin 4 →₀ ℕ) : d.degree = d 0 + d 1 + d 2 + d 3 := by
  rw [Finsupp.degree_apply, ← Fin.sum_univ_four]
  exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => Finsupp.notMem_support_iff.mp hi
private lemma toM_sub_single (d : Fin 4 → ℕ) (i : Fin 4) :
    toM d - Finsupp.single i 1 = toM (Function.update d i (d i - 1)) := by
  ext j; by_cases h : j = i <;> simp [h]
private lemma homPoly4Basis_val {k : ℕ} (d : { d // d ∈ deg4 k }) :
    (homPoly4Basis k d).1 = MvPolynomial.monomial (toM d.1) 1 := by
  apply MvPolynomial.ext; intro m
  by_cases hm : (fun i => m i) ∈ deg4 k
  · have h := congrFun ((homPoly4Equiv k).apply_symm_apply (Pi.single (M := fun _ => ℂ) d (1 : ℂ))) ⟨fun i => m i, hm⟩
    have hcoeff : MvPolynomial.coeff m (homPoly4Basis k d).1 = Pi.single (M := fun _ => ℂ) d (1 : ℂ) ⟨fun i => m i, hm⟩ := by
      simpa [homPoly4Basis, homPoly4Equiv, show toM (fun i => m i) = m by ext i; rfl,
        MvPolynomial.coeff_sum, MvPolynomial.coeff_smul, smul_eq_mul] using h
    rw [hcoeff, MvPolynomial.coeff_monomial, Pi.single_apply]
    by_cases heq : toM d.1 = m
    · rw [if_pos heq, if_pos (Subtype.ext (by ext i; exact (congrArg (fun f => f i) heq).symm))]
    · rw [if_neg heq, if_neg (fun hs => heq (by ext i; exact (congrFun (congrArg Subtype.val hs) i).symm))]
  · rw [MvPolynomial.coeff_monomial, if_neg (fun h => hm (by
      rw [show (fun i => m i) = d.1 by ext i; exact (congrArg (fun f => f i) h).symm]; exact d.2))]
    by_contra hc
    have hdeg := ((MvPolynomial.mem_homogeneousSubmodule k (homPoly4Basis k d).1).mp (homPoly4Basis k d).2) hc
    have hw : Finsupp.weight (1 : Fin 4 → ℕ) m = m.degree := DFunLike.congr_fun Finsupp.degree_eq_weight_one.symm m
    rw [hw, deg_eq_sum4] at hdeg
    exact hm (mem_deg4_iff.mpr hdeg)

/-- Weighted `SO(4)` torus action `(z₁, z₂) ↦ (e^{iα} z₁, e^{iβ} z₂)` on `HomPoly4 k`. -/
def gPolyGen (α β : ℝ) (k : ℕ) : HomPoly4 k →ₗ[ℂ] HomPoly4 k :=
  (homPoly4Basis k).constr ℂ fun d =>
    (Complex.exp (Complex.I * α) ^ ((d.1 0 : ℤ) - (d.1 2 : ℤ)) *
     Complex.exp (Complex.I * β) ^ ((d.1 1 : ℤ) - (d.1 3 : ℤ))) • homPoly4Basis k d

/-- Weighted `Spin(4) × U(1)` lifts on `P_k ⊗ Δ₄^±` with half-angles `(φ₊, φ₋)` and `U(1)` angle `γ`. -/
def gSpinPlusGen (φp φm γ : ℝ) (k : ℕ) :
    (HomPoly4 k × HomPoly4 k) →ₗ[ℂ] (HomPoly4 k × HomPoly4 k) :=
  LinearMap.prodMap
    ((Complex.exp (Complex.I * γ) * (Complex.exp (Complex.I * φp))⁻¹) • gPolyGen (φp + φm) (φp - φm) k)
    ((Complex.exp (Complex.I * γ) * Complex.exp (Complex.I * φp)) • gPolyGen (φp + φm) (φp - φm) k)

def gSpinMinusGen (φp φm γ : ℝ) (k : ℕ) :
    (HomPoly4 k × HomPoly4 k) →ₗ[ℂ] (HomPoly4 k × HomPoly4 k) :=
  LinearMap.prodMap
    ((Complex.exp (Complex.I * γ) * Complex.exp (Complex.I * φm)) • gPolyGen (φp + φm) (φp - φm) k)
    ((Complex.exp (Complex.I * γ) * (Complex.exp (Complex.I * φm))⁻¹) • gPolyGen (φp + φm) (φp - φm) k)

/-- Weighted spin supertrace `Tr_{Δ₄⁺}(g) - Tr_{Δ₄⁻}(g) = e^{iγ}(2 cos φ₊ - 2 cos φ₋)`. -/
def spinSupertrace (φp φm γ : ℝ) : ℂ :=
  Complex.exp (Complex.I * γ) * (2 * (Real.cos φp : ℂ) - 2 * (Real.cos φm : ℂ))

private lemma exp_I_add_inv (x : ℝ) :
    Complex.exp (Complex.I * x) + (Complex.exp (Complex.I * x))⁻¹ = 2 * (Real.cos x : ℂ) := by
  have h1 : Complex.exp (Complex.I * x) = (Real.cos x : ℂ) + (Real.sin x : ℂ) * Complex.I := by
    rw [show Complex.I * (x : ℂ) = (x : ℂ) * Complex.I by ring, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have h2 : (Complex.exp (Complex.I * x))⁻¹ = (Real.cos x : ℂ) - (Real.sin x : ℂ) * Complex.I := by
    rw [← Complex.exp_neg, show -(Complex.I * (x : ℂ)) = ((-x : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]; push_cast; ring
  linear_combination h1 + h2

/-- Sum-to-product form of the weighted spin supertrace. -/
theorem spinSupertrace_eq_trig (φp φm γ : ℝ) :
    spinSupertrace φp φm γ =
      -4 * Complex.exp (Complex.I * γ) *
        (Real.sin ((φp + φm) / 2) : ℂ) * (Real.sin ((φp - φm) / 2) : ℂ) := by
  have hcos : Real.cos φp - Real.cos φm = -2 * Real.sin ((φp + φm) / 2) * Real.sin ((φp - φm) / 2) := by
    have h1 := Real.cos_add ((φp + φm) / 2) ((φp - φm) / 2)
    have h2 := Real.cos_sub ((φp + φm) / 2) ((φp - φm) / 2)
    rw [show (φp + φm) / 2 + (φp - φm) / 2 = φp by ring] at h1
    rw [show (φp + φm) / 2 - (φp - φm) / 2 = φm by ring] at h2; linarith
  have hcosC : (Real.cos φp : ℂ) - (Real.cos φm : ℂ) =
      -2 * (Real.sin ((φp + φm) / 2) : ℂ) * (Real.sin ((φp - φm) / 2) : ℂ) := by exact_mod_cast hcos
  unfold spinSupertrace; linear_combination 2 * Complex.exp (Complex.I * γ) * hcosC

private lemma pderivHom_comp_gPolyGen (α β : ℝ) (i : Fin 4) (k : ℕ) :
    (pderivHom i k).comp (gPolyGen α β (k + 1)) =
      (match i with
        | 0 => Complex.exp (Complex.I * α) | 1 => Complex.exp (Complex.I * β)
        | 2 => (Complex.exp (Complex.I * α))⁻¹ | 3 => (Complex.exp (Complex.I * β))⁻¹) •
      (gPolyGen α β k).comp (pderivHom i k) := by
  apply (homPoly4Basis (k + 1)).ext; intro d
  set u : ℂ := Complex.exp (Complex.I * α); set v : ℂ := Complex.exp (Complex.I * β)
  have hu : u ≠ 0 := Complex.exp_ne_zero _; have hv : v ≠ 0 := Complex.exp_ne_zero _
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, gPolyGen, Module.Basis.constr_basis, map_smul]
  by_cases hdi : d.1 i = 0
  · simp [show pderivHom i k (homPoly4Basis (k + 1) d) = 0 from
      Subtype.ext (by simp [pderivHom, homPoly4Basis_val, hdi])]
  · let d' : Fin 4 → ℕ := Function.update d.1 i (d.1 i - 1)
    have hd' : d' ∈ deg4 k := mem_deg4_iff.mpr (by
      have := mem_deg4_iff.mp d.2; fin_cases i <;> simp [d'] at hdi ⊢ <;> omega)
    have hpd : pderivHom i k (homPoly4Basis (k + 1) d) = (d.1 i : ℂ) • homPoly4Basis k ⟨d', hd'⟩ :=
      Subtype.ext (by simp [pderivHom, homPoly4Basis_val, toM_sub_single, MvPolynomial.smul_monomial, d'])
    rw [hpd, map_smul, Module.Basis.constr_basis, smul_smul, smul_smul, smul_smul]; congr 1
    fin_cases i
    · rw [show (d.1 0 : ℤ) - d.1 2 = 1 + ((d' 0 : ℤ) - d' 2) by simp [d'] at hdi ⊢; omega,
          show (d.1 1 : ℤ) - d.1 3 = (d' 1 : ℤ) - d' 3 by simp [d'], zpow_add₀ hu]; simp; ring
    · rw [show (d.1 0 : ℤ) - d.1 2 = (d' 0 : ℤ) - d' 2 by simp [d'],
          show (d.1 1 : ℤ) - d.1 3 = 1 + ((d' 1 : ℤ) - d' 3) by simp [d'] at hdi ⊢; omega, zpow_add₀ hv]; simp; ring
    · rw [show (d.1 0 : ℤ) - d.1 2 = -1 + ((d' 0 : ℤ) - d' 2) by simp [d'] at hdi ⊢; omega,
          show (d.1 1 : ℤ) - d.1 3 = (d' 1 : ℤ) - d' 3 by simp [d'], zpow_add₀ hu]; simp; ring
    · rw [show (d.1 0 : ℤ) - d.1 2 = (d' 0 : ℤ) - d' 2 by simp [d'],
          show (d.1 1 : ℤ) - d.1 3 = -1 + ((d' 1 : ℤ) - d' 3) by simp [d'] at hdi ⊢; omega, zpow_add₀ hv]; simp; ring

private lemma spin_angle_mul (φp φm : ℝ) :
    Complex.exp (Complex.I * ((φp : ℂ) + (φm : ℂ))) = Complex.exp (Complex.I * φp) * Complex.exp (Complex.I * φm) ∧
    Complex.exp (Complex.I * ((φp : ℂ) - (φm : ℂ))) = Complex.exp (Complex.I * φp) * (Complex.exp (Complex.I * φm))⁻¹ :=
  ⟨by rw [← Complex.exp_add]; congr 1; ring, by rw [← Complex.exp_neg, ← Complex.exp_add]; congr 1; ring⟩

/-- Exact equivariance of `D_k⁺` and `D_k⁻` under the weighted `Spin(4) × U(1)` action. -/
theorem diracPlus_equivariant_gen (φp φm γ : ℝ) (k : ℕ) :
    (diracPlus k).comp (gSpinPlusGen φp φm γ k) = (gSpinMinusGen φp φm γ (k - 1)).comp (diracPlus k) := by
  cases k with | zero => simp [diracPlus] | succ k =>
    apply LinearMap.ext; rintro ⟨p, q⟩
    have h0 := LinearMap.congr_fun (pderivHom_comp_gPolyGen (φp + φm) (φp - φm) 0 k) p
    have h1 := LinearMap.congr_fun (pderivHom_comp_gPolyGen (φp + φm) (φp - φm) 1 k) p
    have h2 := LinearMap.congr_fun (pderivHom_comp_gPolyGen (φp + φm) (φp - φm) 2 k) q
    have h3 := LinearMap.congr_fun (pderivHom_comp_gPolyGen (φp + φm) (φp - φm) 3 k) q
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h0 h1 h2 h3
    obtain ⟨ha, hb⟩ := spin_angle_mul φp φm
    have hp : Complex.exp (Complex.I * φp) ≠ 0 := Complex.exp_ne_zero _
    have hm : Complex.exp (Complex.I * φm) ≠ 0 := Complex.exp_ne_zero _
    refine Prod.ext ?_ ?_
    all_goals
      simp only [LinearMap.comp_apply, diracPlus, gSpinPlusGen, gSpinMinusGen,
        LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prodMap_apply, LinearMap.smul_apply,
        map_smul, map_sub, map_add, h0, h1, h2, h3, Complex.ofReal_add, Complex.ofReal_sub, ha, hb,
        smul_smul]
      congr 1 <;> (congr 1; field_simp [hp, hm])

theorem diracMinus_equivariant_gen (φp φm γ : ℝ) (k : ℕ) :
    (diracMinus k).comp (gSpinMinusGen φp φm γ k) = (gSpinPlusGen φp φm γ (k - 1)).comp (diracMinus k) := by
  cases k with | zero => simp [diracMinus] | succ k =>
    apply LinearMap.ext; rintro ⟨p, q⟩
    have h0 := LinearMap.congr_fun (pderivHom_comp_gPolyGen (φp + φm) (φp - φm) 0 k) q
    have h1 := LinearMap.congr_fun (pderivHom_comp_gPolyGen (φp + φm) (φp - φm) 1 k) p
    have h2 := LinearMap.congr_fun (pderivHom_comp_gPolyGen (φp + φm) (φp - φm) 2 k) p
    have h3 := LinearMap.congr_fun (pderivHom_comp_gPolyGen (φp + φm) (φp - φm) 3 k) q
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at h0 h1 h2 h3
    obtain ⟨ha, hb⟩ := spin_angle_mul φp φm
    have hp : Complex.exp (Complex.I * φp) ≠ 0 := Complex.exp_ne_zero _
    have hm : Complex.exp (Complex.I * φm) ≠ 0 := Complex.exp_ne_zero _
    refine Prod.ext ?_ ?_
    all_goals
      simp only [LinearMap.comp_apply, diracMinus, gSpinPlusGen, gSpinMinusGen,
        LinearMap.coe_mk, AddHom.coe_mk, LinearMap.prodMap_apply, LinearMap.smul_apply,
        map_smul, map_add, h0, h1, h2, h3, Complex.ofReal_add, Complex.ofReal_sub, ha, hb,
        smul_smul]
      congr 1 <;> (congr 1; field_simp [hp, hm])

private lemma ker_inv_of_eq {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {D : V →ₗ[ℂ] W} {gV : V →ₗ[ℂ] V} {gW : W →ₗ[ℂ] W} (heq : D.comp gV = gW.comp D) :
    ∀ x ∈ LinearMap.ker D, gV x ∈ LinearMap.ker D := fun x hx => by
  rw [LinearMap.mem_ker] at hx ⊢
  have h := LinearMap.congr_fun heq x; simp only [LinearMap.comp_apply] at h; rw [h, hx, map_zero]

/-- Restricted weighted `Spin(4) × U(1)` actions on `ker D_k^±` and harmonic spinor trace asymmetry. -/
def gKerPlusGen (φp φm γ : ℝ) (k : ℕ) : LinearMap.ker (diracPlus k) →ₗ[ℂ] LinearMap.ker (diracPlus k) :=
  (gSpinPlusGen φp φm γ k).restrict (ker_inv_of_eq (diracPlus_equivariant_gen φp φm γ k))
def gKerMinusGen (φp φm γ : ℝ) (k : ℕ) : LinearMap.ker (diracMinus k) →ₗ[ℂ] LinearMap.ker (diracMinus k) :=
  (gSpinMinusGen φp φm γ k).restrict (ker_inv_of_eq (diracMinus_equivariant_gen φp φm γ k))
def s3CharDiffGen (φp φm γ : ℝ) (k : ℕ) : ℂ :=
  LinearMap.trace ℂ (LinearMap.ker (diracPlus k)) (gKerPlusGen φp φm γ k) -
  LinearMap.trace ℂ (LinearMap.ker (diracMinus k)) (gKerMinusGen φp φm γ k)

private lemma trace_prodMap_eq {V W : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W] (f : V →ₗ[ℂ] V) (g : W →ₗ[ℂ] W) :
    LinearMap.trace ℂ (V × W) (LinearMap.prodMap f g) = LinearMap.trace ℂ V f + LinearMap.trace ℂ W g := by
  let bV := Module.finBasis ℂ V; let bW := Module.finBasis ℂ W
  rw [LinearMap.trace_eq_matrix_trace ℂ (bV.prod bW), LinearMap.trace_eq_matrix_trace ℂ bV,
    LinearMap.trace_eq_matrix_trace ℂ bW, Matrix.trace, Matrix.trace, Matrix.trace, Fintype.sum_sum_type]
  simp [Matrix.diag, LinearMap.toMatrix_apply, Module.Basis.prod_repr_inl, Module.Basis.prod_repr_inr]

private lemma trace_restrict_add_of_surjective {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [Module.Finite ℂ V] [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
    (D : V →ₗ[ℂ] W) (hD : Function.Surjective D) (gV : V →ₗ[ℂ] V) (gW : W →ₗ[ℂ] W)
    (heq : D.comp gV = gW.comp D) (hinv : ∀ x ∈ LinearMap.ker D, gV x ∈ LinearMap.ker D) :
    LinearMap.trace ℂ (LinearMap.ker D) (gV.restrict hinv) + LinearMap.trace ℂ W gW = LinearMap.trace ℂ V gV := by
  obtain ⟨s, hs⟩ := D.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hD)
  have hsy : ∀ y : W, D (s y) = y := fun y => by simpa using LinearMap.congr_fun hs y
  let e : (LinearMap.ker D × W) ≃ₗ[ℂ] V :=
    { toFun := fun p => p.1.1 + s p.2
      invFun := fun v => (⟨v - s (D v), by rw [LinearMap.mem_ker, map_sub, hsy, sub_self]⟩, D v)
      left_inv := fun ⟨⟨x, hx⟩, y⟩ => by rw [LinearMap.mem_ker] at hx; exact Prod.ext (Subtype.ext (by simp [hx, hsy])) (by simp [hx, hsy])
      right_inv := fun _ => by simp, map_add' := fun _ _ => by simp; abel, map_smul' := fun _ _ => by simp }
  rw [(LinearMap.trace_conj' gV e.symm).symm]; let bK := Module.finBasis ℂ (LinearMap.ker D); let bW := Module.finBasis ℂ W
  rw [LinearMap.trace_eq_matrix_trace ℂ (bK.prod bW), LinearMap.trace_eq_matrix_trace ℂ bK,
    LinearMap.trace_eq_matrix_trace ℂ bW, Matrix.trace, Matrix.trace, Matrix.trace, Fintype.sum_sum_type]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl fun i _ => ?_) (Finset.sum_congr rfl fun j _ => ?_)
  · have hD0 : D (gV (bK i).1) = 0 := hinv _ (bK i).2
    simp [Matrix.diag, LinearMap.toMatrix_apply, LinearEquiv.conj_apply, Module.Basis.prod_repr_inl,
      show e (bK i, 0) = (bK i).1 by simp [e],
      show (e.symm (gV (bK i).1)).1 = gV.restrict hinv (bK i) from Subtype.ext (by simp [e, hD0])]
  · have hDs : D (gV (s (bW j))) = gW (bW j) := by
      have h1 := LinearMap.congr_fun heq (s (bW j)); simp only [LinearMap.comp_apply] at h1; rw [h1, hsy]
    simp [Matrix.diag, LinearMap.toMatrix_apply, LinearEquiv.conj_apply, e, hDs, Module.Basis.prod_repr_inr]

private lemma trace_ker_eq_top {V : Type*} [AddCommGroup V] [Module ℂ V] [Module.Finite ℂ V]
    {K : Submodule ℂ V} (hK : K = ⊤) (g : V →ₗ[ℂ] V) (hinv : ∀ x ∈ K, g x ∈ K) :
    LinearMap.trace ℂ K (g.restrict hinv) = LinearMap.trace ℂ V g := by
  let e : K ≃ₗ[ℂ] V := (LinearEquiv.ofEq _ _ hK).trans Submodule.topEquiv
  have hc := LinearMap.trace_conj' (g.restrict hinv) e; rw [show e.conj (g.restrict hinv) = g by ext; rfl] at hc; exact hc.symm

/-- Exact factorization of the harmonic spinor trace asymmetry via the `Δ₄^±` supertrace. -/
theorem s3CharDiffGen_eq_supertrace (φp φm γ : ℝ) (k : ℕ) :
    s3CharDiffGen φp φm γ k =
      spinSupertrace φp φm γ *
        (match k with
          | 0 => LinearMap.trace ℂ (HomPoly4 0) (gPolyGen (φp + φm) (φp - φm) 0)
          | k + 1 => LinearMap.trace ℂ (HomPoly4 (k + 1)) (gPolyGen (φp + φm) (φp - φm) (k + 1)) +
                     LinearMap.trace ℂ (HomPoly4 k) (gPolyGen (φp + φm) (φp - φm) k)) := by
  have hsp : Complex.exp (Complex.I * γ) * ((Complex.exp (Complex.I * φp))⁻¹ + Complex.exp (Complex.I * φp)) -
      Complex.exp (Complex.I * γ) * (Complex.exp (Complex.I * φm) + (Complex.exp (Complex.I * φm))⁻¹) =
      spinSupertrace φp φm γ := by
    rw [add_comm ((Complex.exp (Complex.I * φp))⁻¹), exp_I_add_inv, exp_I_add_inv, spinSupertrace]; ring
  cases k with
  | zero =>
    unfold s3CharDiffGen gKerPlusGen gKerMinusGen
    rw [trace_ker_eq_top (by simp [diracPlus]), trace_ker_eq_top (by simp [diracMinus]),
      gSpinPlusGen, gSpinMinusGen, trace_prodMap_eq, trace_prodMap_eq, map_smul, map_smul, map_smul, map_smul]
    simp only [smul_eq_mul]; linear_combination LinearMap.trace ℂ (HomPoly4 0) (gPolyGen (φp + φm) (φp - φm) 0) * hsp
  | succ k =>
    have hP : LinearMap.trace ℂ (LinearMap.ker (diracPlus (k + 1))) (gKerPlusGen φp φm γ (k + 1)) =
        LinearMap.trace ℂ (HomPoly4 (k + 1) × HomPoly4 (k + 1)) (gSpinPlusGen φp φm γ (k + 1)) -
        LinearMap.trace ℂ (HomPoly4 k × HomPoly4 k) (gSpinMinusGen φp φm γ k) :=
      eq_sub_of_add_eq (trace_restrict_add_of_surjective (diracPlus (k + 1)) (diracPlus_surjective k)
        (gSpinPlusGen φp φm γ (k + 1)) (gSpinMinusGen φp φm γ k) (diracPlus_equivariant_gen φp φm γ (k + 1))
        (ker_inv_of_eq (diracPlus_equivariant_gen φp φm γ (k + 1))))
    have hM : LinearMap.trace ℂ (LinearMap.ker (diracMinus (k + 1))) (gKerMinusGen φp φm γ (k + 1)) =
        LinearMap.trace ℂ (HomPoly4 (k + 1) × HomPoly4 (k + 1)) (gSpinMinusGen φp φm γ (k + 1)) -
        LinearMap.trace ℂ (HomPoly4 k × HomPoly4 k) (gSpinPlusGen φp φm γ k) :=
      eq_sub_of_add_eq (trace_restrict_add_of_surjective (diracMinus (k + 1)) (diracMinus_surjective k)
        (gSpinMinusGen φp φm γ (k + 1)) (gSpinPlusGen φp φm γ k) (diracMinus_equivariant_gen φp φm γ (k + 1))
        (ker_inv_of_eq (diracMinus_equivariant_gen φp φm γ (k + 1))))
    unfold s3CharDiffGen; rw [hP, hM]
    simp only [gSpinPlusGen, gSpinMinusGen, trace_prodMap_eq, map_smul, smul_eq_mul]
    linear_combination (LinearMap.trace ℂ (HomPoly4 (k + 1)) (gPolyGen (φp + φm) (φp - φm) (k + 1)) +
      LinearMap.trace ℂ (HomPoly4 k) (gPolyGen (φp + φm) (φp - φm) k)) * hsp

theorem s3CharDiffGen_zero (k : ℕ) : s3CharDiffGen 0 0 0 k = 0 := by
  rw [s3CharDiffGen_eq_supertrace]; simp [spinSupertrace]

/-- Exact recovery of the homogeneous `L(m; 1)` character difference at `(φ₊, φ₋, γ) = (θ, 0, 0)`. -/
theorem s3CharDiffGen_homogeneous (θ : ℝ) (k : ℕ) : s3CharDiffGen θ 0 0 k = s3DiracCharDiff k θ := by
  have hg : ∀ n : ℕ, gPolyGen θ θ n = gPoly θ n := fun n => by
    apply (homPoly4Basis n).ext; intro d; simp only [gPolyGen, gPoly, Module.Basis.constr_basis]
    rw [← zpow_add₀ (Complex.exp_ne_zero _)]; congr 2; omega
  have hP : gSpinPlusGen θ 0 0 k = gSpinPlus θ k := by simp [gSpinPlusGen, gSpinPlus, hg]
  have hM : gSpinMinusGen θ 0 0 k = gSpinMinus θ k := by simp [gSpinMinusGen, gSpinMinus, hg]
  have hKP : gKerPlusGen θ 0 0 k = gKerPlus θ k := LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun hP x.1)
  have hKM : gKerMinusGen θ 0 0 k = gKerMinus θ k := LinearMap.ext fun x => Subtype.ext (LinearMap.congr_fun hM x.1)
  rw [s3CharDiffGen, s3DiracCharDiff, hKP, hKM]

/-! ## Part 2: Exact 4-Variable Cauchy Generating Function and Abel Limit -/

/-- Rational Abel generating function for the general weighted `Spin(4) × U(1)` Dirac asymmetry. -/
def s3EtaRatFnGen (φp φm γ t : ℝ) : ℂ :=
  (spinSupertrace φp φm γ * (1 + (t : ℂ))) /
    ((1 - 2 * (t : ℂ) * (Real.cos (φp + φm) : ℂ) + (t : ℂ) ^ 2) *
     (1 - 2 * (t : ℂ) * (Real.cos (φp - φm) : ℂ) + (t : ℂ) ^ 2))

private lemma trace_gPolyGen_eq (α β : ℝ) (k : ℕ) :
    LinearMap.trace ℂ (HomPoly4 k) (gPolyGen α β k) =
      ∑ p ∈ Finset.antidiagonal k,
        (∑ q ∈ Finset.antidiagonal p.1, Complex.exp (Complex.I * α) ^ q.1 * (Complex.exp (Complex.I * α))⁻¹ ^ q.2) *
        (∑ r ∈ Finset.antidiagonal p.2, Complex.exp (Complex.I * β) ^ r.1 * (Complex.exp (Complex.I * β))⁻¹ ^ r.2) := by
  set u : ℂ := Complex.exp (Complex.I * α); set v : ℂ := Complex.exp (Complex.I * β)
  have hu : u ≠ 0 := Complex.exp_ne_zero _; have hv : v ≠ 0 := Complex.exp_ne_zero _
  rw [LinearMap.trace_eq_matrix_trace ℂ (homPoly4Basis k), Matrix.trace]
  have hdiag : ∀ d : { d // d ∈ deg4 k },
      LinearMap.toMatrix (homPoly4Basis k) (homPoly4Basis k) (gPolyGen α β k) d d =
        u ^ d.1 0 * u⁻¹ ^ d.1 2 * (v ^ d.1 1 * v⁻¹ ^ d.1 3) := fun d => by
    simp only [LinearMap.toMatrix_apply, gPolyGen, Module.Basis.constr_basis, map_smul,
      Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
    change u ^ ((d.1 0 : ℤ) - d.1 2) * v ^ ((d.1 1 : ℤ) - d.1 3) = _
    rw [zpow_sub₀ hu, zpow_sub₀ hv, zpow_natCast, zpow_natCast, zpow_natCast, zpow_natCast,
      div_eq_mul_inv, div_eq_mul_inv, inv_pow, inv_pow]
  simp_rw [Matrix.diag, hdiag]
  rw [Finset.univ_eq_attach, Finset.sum_attach (deg4 k) (fun d => u ^ d 0 * u⁻¹ ^ d 2 * (v ^ d 1 * v⁻¹ ^ d 3))]
  simp_rw [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_product']; rw [← Finset.sum_biUnion]
  swap
  · intro p₁ _ p₂ _ hne; change Disjoint _ _; rw [Finset.disjoint_left]; intro x hx1 hx2
    have h1 := Finset.mem_product.mp hx1; have h2 := Finset.mem_product.mp hx2
    exact hne (Prod.ext (by linarith [Finset.mem_antidiagonal.mp h1.1, Finset.mem_antidiagonal.mp h2.1])
      (by linarith [Finset.mem_antidiagonal.mp h1.2, Finset.mem_antidiagonal.mp h2.2]))
  refine Finset.sum_bij (fun d _ => ((d 0, d 2), (d 1, d 3)))
    (fun d hd => Finset.mem_biUnion.mpr ⟨(d 0 + d 2, d 1 + d 3),
      Finset.mem_antidiagonal.mpr (by have := mem_deg4_iff.mp hd; omega),
      Finset.mem_product.mpr ⟨Finset.mem_antidiagonal.mpr rfl, Finset.mem_antidiagonal.mpr rfl⟩⟩)
    (fun d₁ _ d₂ _ h => by
      have h1 := Prod.mk.inj (Prod.mk.inj h).1; have h2 := Prod.mk.inj (Prod.mk.inj h).2
      ext i; fin_cases i <;> [exact h1.1; exact h2.1; exact h1.2; exact h2.2])
    (fun ⟨⟨a, c⟩, ⟨b, d⟩⟩ h => by
      rcases Finset.mem_biUnion.mp h with ⟨⟨p1, p2⟩, hp, hmem⟩
      rcases Finset.mem_product.mp hmem with ⟨hac, hbd⟩
      refine ⟨![a, b, c, d], mem_deg4_iff.mpr (by
        have h1 := Finset.mem_antidiagonal.mp hp; have h2 := Finset.mem_antidiagonal.mp hac
        have h3 := Finset.mem_antidiagonal.mp hbd; simp at h1 h2 h3 ⊢; omega), by simp⟩)
    (fun _ _ => rfl)

private lemma hasSum_and_norm_pair_geom (α : ℝ) {t : ℝ} (ht : |t| < 1) :
    let f : ℕ → ℂ := fun n => (∑ q ∈ Finset.antidiagonal n,
      Complex.exp (Complex.I * α) ^ q.1 * (Complex.exp (Complex.I * α))⁻¹ ^ q.2) * (t : ℂ) ^ n
    HasSum f (1 - 2 * (t : ℂ) * (Real.cos α : ℂ) + (t : ℂ) ^ 2)⁻¹ ∧ Summable (fun n => ‖f n‖) := by
  set u : ℂ := Complex.exp (Complex.I * α); have hu : u ≠ 0 := Complex.exp_ne_zero _
  have hun : ‖u‖ = 1 := by
    rw [show u = Complex.exp ((α : ℂ) * Complex.I) by simp [u, mul_comm], Complex.norm_exp_ofReal_mul_I]
  have hut : ‖u * (t : ℂ)‖ < 1 := by rw [norm_mul, hun, one_mul, Complex.norm_real]; exact ht
  have huit : ‖u⁻¹ * (t : ℂ)‖ < 1 := by rw [norm_mul, norm_inv, hun, inv_one, one_mul, Complex.norm_real]; exact ht
  have hsn1 : Summable fun n : ℕ => ‖(u * (t : ℂ)) ^ n‖ := by
    simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) hut
  have hsn2 : Summable fun n : ℕ => ‖(u⁻¹ * (t : ℂ)) ^ n‖ := by
    simpa [norm_pow] using summable_geometric_of_lt_one (norm_nonneg _) huit
  have hsn := summable_norm_sum_mul_antidiagonal_of_summable_norm hsn1 hsn2
  have hts := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hsn1 hsn2
  rw [(hasSum_geometric_of_norm_lt_one hut).tsum_eq, (hasSum_geometric_of_norm_lt_one huit).tsum_eq, ← mul_inv] at hts
  have hden : (1 - u * (t : ℂ)) * (1 - u⁻¹ * (t : ℂ)) = 1 - 2 * (t : ℂ) * (Real.cos α : ℂ) + (t : ℂ) ^ 2 := by
    calc (1 - u * (t : ℂ)) * (1 - u⁻¹ * (t : ℂ)) = 1 - (u + u⁻¹) * (t : ℂ) + (u * u⁻¹) * (t : ℂ) ^ 2 := by ring
      _ = 1 - 2 * (t : ℂ) * (Real.cos α : ℂ) + (t : ℂ) ^ 2 := by rw [exp_I_add_inv, mul_inv_cancel₀ hu]; ring
  have hEq : ∀ n : ℕ, ∑ q ∈ Finset.antidiagonal n, (u * (t : ℂ)) ^ q.1 * (u⁻¹ * (t : ℂ)) ^ q.2 =
      (∑ q ∈ Finset.antidiagonal n, u ^ q.1 * u⁻¹ ^ q.2) * (t : ℂ) ^ n := fun n => by
    rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun q hq => by
      rw [mul_pow, mul_pow, ← Finset.mem_antidiagonal.mp hq, pow_add]; ring
  simp_rw [hEq] at hts hsn; rw [hden] at hts
  exact ⟨hts.symm ▸ hsn.of_norm.hasSum, hsn⟩

/-- Exact 4-variable Cauchy generating function for `Tr_{P_k}(gPolyGen α β)`. -/
theorem hasSum_trace_gPolyGen (α β : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun k : ℕ => LinearMap.trace ℂ (HomPoly4 k) (gPolyGen α β k) * (t : ℂ) ^ k)
      (((1 - 2 * (t : ℂ) * (Real.cos α : ℂ) + (t : ℂ) ^ 2) *
        (1 - 2 * (t : ℂ) * (Real.cos β : ℂ) + (t : ℂ) ^ 2))⁻¹) := by
  obtain ⟨h1, hs1⟩ := hasSum_and_norm_pair_geom α ht
  obtain ⟨h2, hs2⟩ := hasSum_and_norm_pair_geom β ht
  have hsn := summable_norm_sum_mul_antidiagonal_of_summable_norm hs1 hs2
  have hts := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hs1 hs2
  rw [h1.tsum_eq, h2.tsum_eq, ← mul_inv] at hts
  have hEq : ∀ k : ℕ, ∑ p ∈ Finset.antidiagonal k,
      ((∑ q ∈ Finset.antidiagonal p.1, Complex.exp (Complex.I * α) ^ q.1 * (Complex.exp (Complex.I * α))⁻¹ ^ q.2) * (t : ℂ) ^ p.1) *
      ((∑ r ∈ Finset.antidiagonal p.2, Complex.exp (Complex.I * β) ^ r.1 * (Complex.exp (Complex.I * β))⁻¹ ^ r.2) * (t : ℂ) ^ p.2) =
      LinearMap.trace ℂ (HomPoly4 k) (gPolyGen α β k) * (t : ℂ) ^ k := fun k => by
    rw [trace_gPolyGen_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun p hp => by rw [← Finset.mem_antidiagonal.mp hp, pow_add]; ring
  simp_rw [hEq] at hts hsn; exact hts.symm ▸ hsn.of_norm.hasSum

/-- Uniform exact rational Abel generating function valid for all `(φ₊, φ₋, γ) ∈ ℝ³` and `|t| < 1`. -/
theorem hasSum_s3CharDiffGen (φp φm γ : ℝ) {t : ℝ} (ht : |t| < 1) :
    HasSum (fun k : ℕ => s3CharDiffGen φp φm γ k * (t : ℂ) ^ k) (s3EtaRatFnGen φp φm γ t) := by
  set α := φp + φm; set β := φp - φm
  set P : ℕ → ℂ := fun k => LinearMap.trace ℂ (HomPoly4 k) (gPolyGen α β k)
  set G : ℂ := ((1 - 2 * (t : ℂ) * (Real.cos α : ℂ) + (t : ℂ) ^ 2) *
                (1 - 2 * (t : ℂ) * (Real.cos β : ℂ) + (t : ℂ) ^ 2))⁻¹
  have hP : HasSum (fun k : ℕ => P k * (t : ℂ) ^ k) G := hasSum_trace_gPolyGen α β ht
  let fShift : ℕ → ℂ := fun k => match k with | 0 => 0 | k + 1 => P k * (t : ℂ) ^ (k + 1)
  have hShift : HasSum fShift ((t : ℂ) * G) := by
    rw [← hasSum_nat_add_iff' 1]; simp only [Finset.sum_range_one, fShift, sub_zero]
    exact (hP.mul_left (t : ℂ)).congr_fun fun k => by rw [pow_succ]; ring
  have hcomb := (hP.add hShift).mul_left (spinSupertrace φp φm γ)
  have hterm : (fun k : ℕ => spinSupertrace φp φm γ * (P k * (t : ℂ) ^ k + fShift k)) =
      fun k : ℕ => s3CharDiffGen φp φm γ k * (t : ℂ) ^ k := funext fun k => by
    cases k with
    | zero => rw [s3CharDiffGen_eq_supertrace]; simp [P, fShift, α, β]
    | succ k => rw [s3CharDiffGen_eq_supertrace]; simp only [P, fShift, α, β]; ring
  have hval : spinSupertrace φp φm γ * (G + (t : ℂ) * G) = s3EtaRatFnGen φp φm γ t := by
    simp only [s3EtaRatFnGen, G, α, β, div_eq_mul_inv]; ring
  rwa [hterm, hval] at hcomb

private lemma ioo_mem_nhdsWithin_Iio : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) := by
  rw [show Set.Ioo (0 : ℝ) 1 = Set.Iio 1 ∩ Set.Ioi 0 by ext x; simp [and_comm]]
  exact inter_mem_nhdsWithin (Set.Iio 1) (Ioi_mem_nhds zero_lt_one)

/-- Exact Abel limit `t → 1⁻`: `-e^{iγ} / (2 sin((φ₊ + φ₋)/2) sin((φ₊ - φ₋)/2))`. -/
theorem tendsto_s3CharDiffGen_abel (φp φm γ : ℝ)
    (h1 : Real.sin ((φp + φm) / 2) ≠ 0) (h2 : Real.sin ((φp - φm) / 2) ≠ 0) :
    Tendsto (fun t : ℝ => ∑' k : ℕ, s3CharDiffGen φp φm γ k * (t : ℂ) ^ k) (nhdsWithin 1 (Set.Iio 1))
      (nhds (-Complex.exp (Complex.I * γ) /
        (2 * (Real.sin ((φp + φm) / 2) : ℂ) * (Real.sin ((φp - φm) / 2) : ℂ)))) := by
  rw [tendsto_congr' (by
    filter_upwards [ioo_mem_nhdsWithin_Iio] with t ⟨ht0, ht1⟩
    exact (hasSum_s3CharDiffGen φp φm γ (abs_lt.mpr ⟨by linarith, ht1⟩)).tsum_eq)]
  have hden_eq : ∀ x : ℝ, (1 : ℂ) - 2 * ((1 : ℝ) : ℂ) * (Real.cos x : ℂ) + ((1 : ℝ) : ℂ) ^ 2 =
      4 * (Real.sin (x / 2) : ℂ) ^ 2 := fun x => by
    have hR : (1 : ℝ) - 2 * 1 * Real.cos x + 1 ^ 2 = 4 * Real.sin (x / 2) ^ 2 := by
      have := Real.cos_two_mul' (x / 2); rw [mul_div_cancel₀ x two_ne_zero] at this
      linarith [Real.sin_sq_add_cos_sq (x / 2)]
    exact_mod_cast hR
  have hsin1C : (Real.sin ((φp + φm) / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h1
  have hsin2C : (Real.sin ((φp - φm) / 2) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2
  have hden_ne : ((1 - 2 * ((1 : ℝ) : ℂ) * (Real.cos (φp + φm) : ℂ) + ((1 : ℝ) : ℂ) ^ 2) *
      (1 - 2 * ((1 : ℝ) : ℂ) * (Real.cos (φp - φm) : ℂ) + ((1 : ℝ) : ℂ) ^ 2)) ≠ 0 := by
    rw [hden_eq, hden_eq]
    exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hsin1C)) (mul_ne_zero (by norm_num) (pow_ne_zero 2 hsin2C))
  have hcont : ContinuousAt (fun t : ℝ => s3EtaRatFnGen φp φm γ t) 1 :=
    ContinuousAt.div (continuousAt_const.mul (continuousAt_const.add Complex.continuous_ofReal.continuousAt))
      (((continuousAt_const.sub ((continuousAt_const.mul Complex.continuous_ofReal.continuousAt).mul
          continuousAt_const)).add (Complex.continuous_ofReal.continuousAt.pow 2)).mul
       ((continuousAt_const.sub ((continuousAt_const.mul Complex.continuous_ofReal.continuousAt).mul
          continuousAt_const)).add (Complex.continuous_ofReal.continuousAt.pow 2))) hden_ne
  have hval : s3EtaRatFnGen φp φm γ 1 = -Complex.exp (Complex.I * γ) /
      (2 * (Real.sin ((φp + φm) / 2) : ℂ) * (Real.sin ((φp - φm) / 2) : ℂ)) := by
    unfold s3EtaRatFnGen; rw [hden_eq, hden_eq, spinSupertrace_eq_trig, Complex.ofReal_one]
    field_simp [hsin1C, hsin2C]; ring
  rw [← hval]; exact hcont.tendsto.mono_left nhdsWithin_le_nhds

/-- Abel-regularized equivariant Dirac series and real trigonometric Donnelly `η`-invariant for
`L(m; w₁, w₂)` with spin / `Spinᶜ` twist parameter `s` (`Even (w₁ + w₂ + s)`). -/
def lensGeneralAbelSeries (m : ℕ) (w₁ w₂ s : ℤ) (t : ℝ) : ℂ :=
  ((m : ℂ))⁻¹ * ∑ r ∈ Finset.range m,
    ∑' k : ℕ, s3CharDiffGen
      (Real.pi * r * (w₁ + w₂) / m) (Real.pi * r * (w₁ - w₂) / m) (Real.pi * r * s / m) k * (t : ℂ) ^ k

def lensDonnellyEta (m : ℕ) (w₁ w₂ s : ℤ) : ℝ :=
  -(1 / (2 * (m : ℝ))) * ∑ r ∈ Finset.Ico 1 m,
    Real.cos (Real.pi * r * s / m) / (Real.sin (Real.pi * r * w₁ / m) * Real.sin (Real.pi * r * w₂ / m))

/-- Canonical pure-spin shift `s ∈ {0, m}` making `w₁ + w₂ + s` even (unique for odd `m`). -/
def canonicalSpinShift (m : ℕ) (w₁ w₂ : ℤ) : ℤ := if Even (w₁ + w₂) then 0 else (m : ℤ)

lemma sin_pi_mul_coprime_ne_zero {m r : ℕ} {w : ℤ}
    (hr1 : 1 ≤ r) (hrm : r < m) (hg : Int.gcd w m = 1) : Real.sin (Real.pi * r * w / m) ≠ 0 := by
  intro h0; rcases Real.sin_eq_zero_iff.mp h0 with ⟨k, hk⟩
  have hm : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hEqR : ((r : ℤ) * w : ℝ) = (k * (m : ℤ) : ℝ) := by
    have h1 := (div_eq_iff hm).mp hk.symm
    exact_mod_cast mul_left_cancel₀ Real.pi_ne_zero (by linarith : Real.pi * ((r : ℝ) * (w : ℝ)) = Real.pi * ((k : ℝ) * (m : ℝ)))
  have hEqZ : (r : ℤ) * w = k * (m : ℤ) := by exact_mod_cast hEqR
  have hcop : IsCoprime (m : ℤ) w := by rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]; exact hg
  have hdvd : (m : ℤ) ∣ (r : ℤ) * w := ⟨k, by linarith⟩
  rcases hcop.dvd_of_dvd_mul_right hdvd with ⟨c, hc⟩
  have hc0 : (0 : ℤ) < c := by nlinarith
  nlinarith

private lemma sin_sub_int_pi (a : ℤ) (x : ℝ) : Real.sin ((a : ℝ) * Real.pi - x) = -((-1 : ℝ) ^ a) * Real.sin x := by
  rw [show (a : ℝ) * Real.pi - x = -(x - (a : ℝ) * Real.pi) by ring, Real.sin_neg, Real.sin_sub_int_mul_pi]; ring

lemma tendsto_lensGeneralAbelSeries_complex (m : ℕ) (hm : 2 ≤ m) (w₁ w₂ s : ℤ)
    (h1 : Int.gcd w₁ m = 1) (h2 : Int.gcd w₂ m = 1) :
    Tendsto (lensGeneralAbelSeries m w₁ w₂ s) (nhdsWithin 1 (Set.Iio 1))
      (nhds (((m : ℂ))⁻¹ * ∑ r ∈ Finset.Ico 1 m,
        (-Complex.exp (Complex.I * ((Real.pi * r * s / m : ℝ) : ℂ)) /
          (2 * (Real.sin (Real.pi * r * w₁ / m) : ℂ) * (Real.sin (Real.pi * r * w₂ / m) : ℂ))))) := by
  rw [show lensGeneralAbelSeries m w₁ w₂ s = fun t : ℝ =>
      ((m : ℂ))⁻¹ * ∑ r ∈ Finset.Ico 1 m,
        ∑' k : ℕ, s3CharDiffGen (Real.pi * r * (w₁ + w₂) / m) (Real.pi * r * (w₁ - w₂) / m)
          (Real.pi * r * s / m) k * (t : ℂ) ^ k from funext fun t => by
    unfold lensGeneralAbelSeries
    rw [show Finset.range m = insert 0 (Finset.Ico 1 m) by
        ext r; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega,
      Finset.sum_insert (by simp)]; simp [s3CharDiffGen_zero]]
  exact (tendsto_finsetSum (Finset.Ico 1 m) fun r hr => by
    rcases Finset.mem_Ico.mp hr with ⟨hr1, hrm⟩
    have ha : (Real.pi * r * (w₁ + w₂) / m + Real.pi * r * (w₁ - w₂) / m) / 2 = Real.pi * r * w₁ / m := by ring
    have hb : (Real.pi * r * (w₁ + w₂) / m - Real.pi * r * (w₁ - w₂) / m) / 2 = Real.pi * r * w₂ / m := by ring
    have ht := tendsto_s3CharDiffGen_abel (Real.pi * r * (w₁ + w₂) / m) (Real.pi * r * (w₁ - w₂) / m)
      (Real.pi * r * s / m) (by rw [ha]; exact sin_pi_mul_coprime_ne_zero hr1 hrm h1)
      (by rw [hb]; exact sin_pi_mul_coprime_ne_zero hr1 hrm h2)
    rwa [ha, hb] at ht).const_mul ((m : ℂ))⁻¹

/-- **General Lens Space Donnelly / Atiyah–Patodi–Singer Theorem:** Exact Abel limit `t → 1⁻`
equals the real trigonometric Donnelly formula for all coprime weights and compatible twists. -/
theorem lensGeneral_dirac_eta_donnelly (m : ℕ) (hm : 2 ≤ m) (w₁ w₂ s : ℤ)
    (h1 : Int.gcd w₁ m = 1) (h2 : Int.gcd w₂ m = 1) (heven : Even (w₁ + w₂ + s)) :
    Tendsto (lensGeneralAbelSeries m w₁ w₂ s) (nhdsWithin 1 (Set.Iio 1))
      (nhds ((lensDonnellyEta m w₁ w₂ s : ℝ) : ℂ)) := by
  have hsum := tendsto_lensGeneralAbelSeries_complex m hm w₁ w₂ s h1 h2
  have him : ∑ r ∈ Finset.Ico 1 m,
      Real.sin (Real.pi * r * s / m) / (Real.sin (Real.pi * r * w₁ / m) * Real.sin (Real.pi * r * w₂ / m)) = 0 := by
    set S := ∑ r ∈ Finset.Ico 1 m, Real.sin (Real.pi * r * s / m) /
      (Real.sin (Real.pi * r * w₁ / m) * Real.sin (Real.pi * r * w₂ / m))
    have hneg : S = -S := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun r _ => m - r)
        (fun r hr => by rcases Finset.mem_Ico.mp hr with ⟨_, _⟩; exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩)
        (fun r₁ hr₁ r₂ hr₂ h => by rcases Finset.mem_Ico.mp hr₁ with ⟨_, _⟩; rcases Finset.mem_Ico.mp hr₂ with ⟨_, _⟩; omega)
        (fun r hr => by rcases Finset.mem_Ico.mp hr with ⟨_, _⟩; exact ⟨m - r, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
        (fun r hr => by
          rcases Finset.mem_Ico.mp hr with ⟨_, hrm⟩
          have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          have harg : ∀ a : ℤ, Real.pi * ((m - r : ℕ) : ℝ) * (a : ℝ) / m = (a : ℝ) * Real.pi - Real.pi * r * a / m := fun a => by
            rw [Nat.cast_sub (le_of_lt hrm)]; field_simp [hmR]
          rw [harg s, harg w₁, harg w₂, sin_sub_int_pi, sin_sub_int_pi, sin_sub_int_pi]
          have hpow : (-1 : ℝ) ^ s = (-1 : ℝ) ^ (w₁ + w₂) := by
            rcases heven with ⟨k, hk⟩
            have h1 : (-1 : ℝ) ^ (w₁ + w₂) * (-1 : ℝ) ^ s = 1 := by
              rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), hk, ← two_mul, zpow_mul]; norm_num
            have h2 : (-1 : ℝ) ^ (w₁ + w₂) * (-1 : ℝ) ^ (w₁ + w₂) = 1 := by
              rw [← zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0), ← two_mul, zpow_mul]; norm_num
            exact mul_left_cancel₀ (zpow_ne_zero _ (by norm_num : (-1 : ℝ) ≠ 0)) (h1.trans h2.symm)
          have hmul : (-1 : ℝ) ^ w₁ * (-1 : ℝ) ^ w₂ = (-1 : ℝ) ^ (w₁ + w₂) := (zpow_add₀ (by norm_num : (-1 : ℝ) ≠ 0) w₁ w₂).symm
          rw [hpow, show -((-1 : ℝ) ^ w₁) * Real.sin (Real.pi * r * w₁ / m) *
              (-((-1 : ℝ) ^ w₂) * Real.sin (Real.pi * r * w₂ / m)) =
              ((-1 : ℝ) ^ w₁ * (-1 : ℝ) ^ w₂) * (Real.sin (Real.pi * r * w₁ / m) * Real.sin (Real.pi * r * w₂ / m)) by ring, hmul]
          field_simp [zpow_ne_zero (w₁ + w₂) (by norm_num : (-1 : ℝ) ≠ 0)])
    linarith
  have heq : ((m : ℂ))⁻¹ * ∑ r ∈ Finset.Ico 1 m,
      (-Complex.exp (Complex.I * ((Real.pi * r * s / m : ℝ) : ℂ)) /
        (2 * (Real.sin (Real.pi * r * w₁ / m) : ℂ) * (Real.sin (Real.pi * r * w₂ / m) : ℂ))) =
      ((lensDonnellyEta m w₁ w₂ s : ℝ) : ℂ) := by
    have hsplit : ∀ r ∈ Finset.Ico 1 m,
        -Complex.exp (Complex.I * ((Real.pi * r * s / m : ℝ) : ℂ)) /
          (2 * (Real.sin (Real.pi * r * w₁ / m) : ℂ) * (Real.sin (Real.pi * r * w₂ / m) : ℂ)) =
        (((-(1 / 2 : ℝ) * (Real.cos (Real.pi * r * s / m) / (Real.sin (Real.pi * r * w₁ / m) * Real.sin (Real.pi * r * w₂ / m))) : ℝ) : ℂ)) +
        (((-(1 / 2 : ℝ) * (Real.sin (Real.pi * r * s / m) / (Real.sin (Real.pi * r * w₁ / m) * Real.sin (Real.pi * r * w₂ / m))) : ℝ) : ℂ)) * Complex.I := fun r _ => by
      rw [show Complex.I * ((Real.pi * r * s / m : ℝ) : ℂ) = ((Real.pi * r * s / m : ℝ) : ℂ) * Complex.I by ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]; push_cast; ring
    rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum,
      ← Complex.ofReal_sum, ← Finset.mul_sum, ← Finset.mul_sum, him, mul_zero, Complex.ofReal_zero,
      zero_mul, add_zero, ← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_mul]
    congr 1; unfold lensDonnellyEta; ring
  rwa [heq] at hsum

/-- Exact recovery of `η(L(m; 1)) = -(m² - 1) / (6m)`, orientation reversal, and shift invariance. -/
theorem lensDonnellyEta_homogeneous (m : ℕ) (hm : 2 ≤ m) : lensDonnellyEta m 1 1 0 = lensSpace3DEta m := by
  unfold lensDonnellyEta lensSpace3DEta
  rw [Finset.sum_congr rfl (fun r _ => by simp [sq] : ∀ r ∈ Finset.Ico 1 m,
      Real.cos (Real.pi * r * (0 : ℤ) / m) / (Real.sin (Real.pi * r * (1 : ℤ) / m) * Real.sin (Real.pi * r * (1 : ℤ) / m)) =
      (1 : ℝ) / Real.sin (Real.pi * r / m) ^ 2), sum_inv_sin_sq_eq m hm]
  field_simp [Nat.cast_ne_zero.mpr (by omega : m ≠ 0)]; ring

theorem lensDonnellyEta_neg_weight (m : ℕ) (w₁ w₂ s : ℤ) :
    lensDonnellyEta m w₁ (-w₂) s = -lensDonnellyEta m w₁ w₂ s := by
  unfold lensDonnellyEta
  have hterm : ∀ r ∈ Finset.Ico 1 m,
      Real.cos (Real.pi * r * s / m) / (Real.sin (Real.pi * r * w₁ / m) * Real.sin (Real.pi * r * (-w₂ : ℤ) / m)) =
      -(Real.cos (Real.pi * r * s / m) / (Real.sin (Real.pi * r * w₁ / m) * Real.sin (Real.pi * r * w₂ / m))) := fun r _ => by
    rw [show Real.pi * r * ((-w₂ : ℤ) : ℝ) / m = -(Real.pi * r * w₂ / m) by push_cast; ring, Real.sin_neg]; ring
  rw [Finset.sum_congr rfl hterm, Finset.sum_neg_distrib]; ring

theorem lensDonnellyEta_shift_weight (m : ℕ) (hm : 1 ≤ m) (w₁ w₂ s : ℤ) :
    lensDonnellyEta m w₁ (w₂ + m) (s + m) = lensDonnellyEta m w₁ w₂ s := by
  unfold lensDonnellyEta; congr 1; refine Finset.sum_congr rfl fun r _ => ?_
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [show Real.pi * r * ((s + m : ℤ) : ℝ) / m = Real.pi * r * s / m + (r : ℕ) * Real.pi by push_cast; field_simp [hmR],
      show Real.pi * r * ((w₂ + m : ℤ) : ℝ) / m = Real.pi * r * w₂ / m + (r : ℕ) * Real.pi by push_cast; field_simp [hmR],
      Real.cos_add_nat_mul_pi, Real.sin_add_nat_mul_pi]
  field_simp [pow_ne_zero r (by norm_num : (-1 : ℝ) ≠ 0)]


end EverythingIsALie.Topology.LensSpace3DGeneralTwist
