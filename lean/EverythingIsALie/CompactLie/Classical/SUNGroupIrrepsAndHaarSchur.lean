/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.SUNGroupIrreps
import EverythingIsALie.CompactLie.Classical.SU2HaarWeylIntegration
import Mathlib.MeasureTheory.Group.Integral

/-!
# All-`N` Compact `SU(N)` Torus Weyl Character Formula and Haar-Measure Schur Character Averaging

For every `N ≥ 2` and every dominant partition `lam : Fin N → ℕ` (`Antitone lam ∧ lam (N - 1) = 0`):
1. Identifies `Equiv.Perm (Fin N) ≃* (IsKilling.rootSystem (slNCartanLie N)).weylGroup` with
   matching Weyl sign and deduces the all-`N` torus Weyl character formula
   `suNGroupIrrep_torus_weyl_character` from `ComplexWeylCharacterTheorem`.
2. Differentiates `suNRot`, `suNIRot`, and `suNTorus` 1-parameter subgroups to prove compact
   `SU(N)` group Schur's lemma (`suNGroupIrrep_schur`).
3. Proves the all-`N` Haar-measure character averaging theorem (`suN_haar_integral_irrep_char`),
   `N = 2, 3, 4, 5` sanity checks, and `compact_suN_group_irreps_and_haar_schur_master`.
-/

namespace EverythingIsALie.CompactLie
open EverythingIsALie.Lie
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open scoped Matrix BigOperators
open LieAlgebra LieModule MeasureTheory Module RootPairing
open EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.WeylDimension
open EverythingIsALie.Lie.WeylGroupWeightInvariance EverythingIsALie.Lie.ComplexWeylCharacterTheorem
open EverythingIsALie.Lie.SUNRepBridge EverythingIsALie.Lie.SUNExteriorAndSymRepBridge
open EverythingIsALie.Lie.UniversalSUNCubicAnomalyBridge

noncomputable section

local instance slNRoot_decEq_haar (N : ℕ) : DecidableEq (slNCartanLie N).root := Classical.decEq _

/-! ### 1. All-`N` Weyl Group Identification and Torus Weyl Character Formula -/

private def permCartanLin {N : ℕ} (σ : Equiv.Perm (Fin N)) : slNCartanLie N →ₗ[ℂ] slNCartanLie N where
  toFun H := ⟨⟨Matrix.diagonal (fun i => H.1.val (σ i) (σ i)), LinearMap.mem_ker.mpr <| by
    change Matrix.trace (Matrix.diagonal fun i => H.1.val (σ i) (σ i)) = 0
    rw [Matrix.trace_diagonal, Equiv.sum_comp σ (fun i => H.1.val i i)]
    simpa [Matrix.traceLinearMap, Matrix.trace] using LinearMap.mem_ker.mp H.1.2⟩, fun a b hab => by simp [Matrix.diagonal, hab]⟩
  map_add' _ _ := Subtype.ext <| Subtype.ext <| Matrix.ext fun a b => by by_cases hab : a = b <;> [ (subst hab; simp); simp [hab] ]
  map_smul' _ _ := Subtype.ext <| Subtype.ext <| Matrix.ext fun a b => by by_cases hab : a = b <;> [ (subst hab; simp); simp [hab] ]

private def permDualHom (N : ℕ) : Equiv.Perm (Fin N) →* (Module.Dual ℂ (slNCartanLie N) ≃ₗ[ℂ] Module.Dual ℂ (slNCartanLie N)) where
  toFun σ :=
    { toFun := fun μ => μ.comp (permCartanLin σ), invFun := fun μ => μ.comp (permCartanLin σ⁻¹)
      left_inv := fun μ => LinearMap.ext fun H => by
        change μ (permCartanLin σ (permCartanLin σ⁻¹ H)) = μ H; congr 1; apply Subtype.ext; apply Subtype.ext; ext a b
        by_cases hab : a = b <;> [ (subst hab; simp [permCartanLin]); simp [permCartanLin, hab, H.2 a b hab] ]
      right_inv := fun μ => LinearMap.ext fun H => by
        change μ (permCartanLin σ⁻¹ (permCartanLin σ H)) = μ H; congr 1; apply Subtype.ext; apply Subtype.ext; ext a b
        by_cases hab : a = b <;> [ (subst hab; simp [permCartanLin]); simp [permCartanLin, hab, H.2 a b hab] ]
      map_add' := fun _ _ => LinearMap.ext fun _ => rfl, map_smul' := fun _ _ => LinearMap.ext fun _ => rfl }
  map_one' := LinearEquiv.ext fun μ => LinearMap.ext fun H => by
    change μ (permCartanLin 1 H) = μ H; congr 1; apply Subtype.ext; apply Subtype.ext; ext a b
    by_cases hab : a = b <;> [ (subst hab; simp [permCartanLin]); simp [permCartanLin, hab, H.2 a b hab] ]
  map_mul' σ τ := LinearEquiv.ext fun μ => LinearMap.ext fun H => by
    change μ (permCartanLin (σ * τ) H) = μ (permCartanLin τ (permCartanLin σ H)); congr 1; apply Subtype.ext; apply Subtype.ext; ext a b
    by_cases hab : a = b <;> [ (subst hab; simp [permCartanLin]); simp [permCartanLin, hab] ]

private lemma permDualHom_swap {N : ℕ} {a b : Fin N} (hab : a ≠ b) :
    permDualHom N (Equiv.swap a b) =
      RootPairing.Equiv.weightHom (IsKilling.rootSystem (slNCartanLie N))
        (weylGroup.ofIdx (IsKilling.rootSystem (slNCartanLie N)) (slNRoot N a b hab)).1 := by
  ext μ H
  have hcor : (IsKilling.rootSystem (slNCartanLie N)).coroot' (slNRoot N a b hab) μ = μ (slNHij N a b) := by
    change μ (IsKilling.coroot (slNRoot N a b hab).1) = _; rw [slNRoot_coroot hab]
  change μ (permCartanLin (Equiv.swap a b) H) =
    (μ - (IsKilling.rootSystem (slNCartanLie N)).coroot' (slNRoot N a b hab) μ • (IsKilling.rootSystem (slNCartanLie N)).root (slNRoot N a b hab)) H
  rw [LinearMap.sub_apply, LinearMap.smul_apply, hcor, smul_eq_mul, mul_comm, ← smul_eq_mul, ← map_smul, ← map_sub]
  congr 1; apply Subtype.ext; apply Subtype.ext; ext r c
  change Matrix.diagonal (fun k => H.1.val (Equiv.swap a b k) (Equiv.swap a b k)) r c = H.1.val r c - (H.1.val a a - H.1.val b b) * (slNHij N a b).1.val r c
  by_cases hrc : r = c
  · subst hrc; rw [Matrix.diagonal_apply_eq, slNHij_val_diag]
    by_cases hra : r = a <;> [ (subst hra; simp [hab]); (by_cases hrb : r = b <;> [ (subst hrb; simp [hab.symm]); simp [Equiv.swap_apply_of_ne_of_ne hra hrb, hra, hrb] ]) ]
  · rw [Matrix.diagonal_apply_ne _ hrc, H.2 r c hrc, (slNHij N a b).2 r c hrc]; ring

private lemma permDualHom_injective {N : ℕ} (hN : 2 ≤ N) : Function.Injective (permDualHom N) := by
  rw [injective_iff_map_eq_one]; intro σ hσ; have h1 : 1 ≤ N := by omega
  let s : Fin N → ℕ := fun k => k.1
  have hval (a : Fin N) : suNWeightFun s ⟨slNP h1 a a, slNP_diag_mem_cartan h1 a⟩ = (a.1 : ℂ) - (∑ k : Fin N, (k.1 : ℂ)) * (N : ℂ)⁻¹ := by
    simp only [suNWeightFun, LinearMap.coe_mk, AddHom.coe_mk, s, slNP_val, ite_true, Matrix.sub_apply,
      Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    congr 1; rw [Finset.sum_eq_single a (fun k _ hka => by simp [Matrix.single, hka.symm]) (fun h => absurd (Finset.mem_univ _) h)]; simp [Matrix.single]
  have hperm (a : Fin N) : permCartanLin σ ⟨slNP h1 a a, slNP_diag_mem_cartan h1 a⟩ = ⟨slNP h1 (σ⁻¹ a) (σ⁻¹ a), slNP_diag_mem_cartan h1 (σ⁻¹ a)⟩ := by
    apply Subtype.ext; apply Subtype.ext; ext r c
    by_cases hrc : r = c
    · subst hrc; simp only [permCartanLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.diagonal_apply_eq, slNP_val, ite_true,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.single, Matrix.of_apply, and_self]
      congr 2; exact propext ⟨fun h => (Equiv.symm_apply_eq σ).mpr h, fun h => (Equiv.symm_apply_eq σ).mp h⟩
    · simp only [permCartanLin, LinearMap.coe_mk, AddHom.coe_mk, Matrix.diagonal_apply_ne _ hrc]
      exact (slNP_diag_mem_cartan h1 (σ⁻¹ a) r c hrc).symm
  have hinv_eq (a : Fin N) : σ⁻¹ a = a := by
    have he := LinearMap.congr_fun (congrArg (fun f => f (suNWeightFun s)) hσ) ⟨slNP h1 a a, slNP_diag_mem_cartan h1 a⟩
    change suNWeightFun s (permCartanLin σ ⟨slNP h1 a a, slNP_diag_mem_cartan h1 a⟩) = suNWeightFun s ⟨slNP h1 a a, slNP_diag_mem_cartan h1 a⟩ at he
    rw [hperm a, hval, hval] at he; exact Fin.ext (Nat.cast_injective (R := ℂ) (sub_left_inj.mp he))
  exact Equiv.ext fun a => by simpa using congrArg σ (hinv_eq a).symm

private lemma permDualHom_apply {N : ℕ} (σ : Equiv.Perm (Fin N)) (μ : Module.Dual ℂ (slNCartanLie N)) (H : slNCartanLie N) :
    permDualHom N σ μ H = μ (permCartanLin σ H) := rfl

private lemma slNRoot_eq_exists' {N : ℕ} (hN : 2 ≤ N) (α : (slNCartanLie N).root) :
    ∃ (a b : Fin N) (hab : a ≠ b), α = slNRoot N a b hab := by
  by_contra hnot; push Not at hnot
  let U : LieSubmodule ℂ (slNCartanLie N) (SL N) := ⨆ (χ : slNCartanLie N → ℂ) (_ : χ ≠ (α.1 : slNCartanLie N → ℂ)), genWeightSpace (SL N) χ
  have hU : U = ⊤ := eq_top_iff.mpr fun X _ => by
    rw [slN_decomp hN X]; refine U.add_mem (Submodule.sum_mem U.toSubmodule fun k _ => U.smul_mem _ ?_)
      (Submodule.sum_mem U.toSubmodule fun i _ => Submodule.sum_mem U.toSubmodule fun j _ => ?_)
    · refine LieSubmodule.mem_iSup_of_mem 0 (LieSubmodule.mem_iSup_of_mem (fun h => LieSubalgebra.isNonZero_coe_root α (by ext H; exact (congrFun h H).symm))
        ((mem_genWeightSpace _ _ _).mpr fun H => ⟨1, by
          rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply, Pi.zero_apply, zero_smul, sub_zero]
          exact congrArg Subtype.val (trivial_lie_zero (slNCartanLie N) (slNCartanLie N) H (slNHij N ⟨k.1, by omega⟩ ⟨N - 1, by omega⟩))⟩))
    · by_cases hij : i = j
      · simp [hij]
      · rw [dif_neg hij]; exact U.smul_mem _ (LieSubmodule.mem_iSup_of_mem (slNRoot N i j hij).1
          (LieSubmodule.mem_iSup_of_mem (fun h => hnot i j hij (Subtype.ext (by ext H; exact (congrFun h H).symm))) (slN_single_mem_rootSpace hij)))
  have hdisj := LieModule.iSupIndep_genWeightSpace ℂ (slNCartanLie N) (SL N) (α.1 : slNCartanLie N → ℂ)
  change Disjoint (genWeightSpace (SL N) (α.1 : slNCartanLie N → ℂ)) U at hdisj
  rw [hU, disjoint_top] at hdisj; exact α.1.2 hdisj

private lemma slNWeylGroup_mem_of_perm {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    ∃ w : (IsKilling.rootSystem (slNCartanLie N)).weylGroup,
      RootPairing.Equiv.weightHom (IsKilling.rootSystem (slNCartanLie N)) w.1 = permDualHom N σ := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => exact ⟨1, (map_one (RootPairing.Equiv.weightHom _)).trans (map_one (permDualHom N)).symm⟩
  | swap_mul f a b hab ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨weylGroup.ofIdx (IsKilling.rootSystem (slNCartanLie N)) (slNRoot N a b hab) * w, ?_⟩
    have h1 := (RootPairing.Equiv.weightHom (IsKilling.rootSystem (slNCartanLie N))).map_mul
      (weylGroup.ofIdx (IsKilling.rootSystem (slNCartanLie N)) (slNRoot N a b hab)).1 w.1
    have h2 := (permDualHom N).map_mul (Equiv.swap a b) f
    exact h1.trans ((congrArg₂ (· * ·) (permDualHom_swap hab).symm hw).trans h2.symm)

private lemma slNWeylGroup_perm_of_mem {N : ℕ} (hN : 2 ≤ N)
    (w : (IsKilling.rootSystem (slNCartanLie N)).weylGroup) :
    ∃ σ : Equiv.Perm (Fin N),
      permDualHom N σ = RootPairing.Equiv.weightHom (IsKilling.rootSystem (slNCartanLie N)) w.1 := by
  obtain ⟨g, hg⟩ := w
  induction hg using RootPairing.weylGroup.induction with
  | mem α => obtain ⟨a, b, hab, rfl⟩ := slNRoot_eq_exists' hN α; exact ⟨Equiv.swap a b, permDualHom_swap hab⟩
  | one => exact ⟨1, (map_one (permDualHom N)).trans (map_one (RootPairing.Equiv.weightHom _)).symm⟩
  | mul g₁ g₂ hg₁ hg₂ ih₁ ih₂ =>
    obtain ⟨σ₁, h₁⟩ := ih₁; obtain ⟨σ₂, h₂⟩ := ih₂
    exact ⟨σ₁ * σ₂, ((permDualHom N).map_mul σ₁ σ₂).trans ((congrArg₂ (· * ·) h₁ h₂).trans
      ((RootPairing.Equiv.weightHom (IsKilling.rootSystem (slNCartanLie N))).map_mul g₁ g₂).symm)⟩

private def slNWeylEquiv {N : ℕ} (hN : 2 ≤ N) :
    Equiv.Perm (Fin N) ≃* (IsKilling.rootSystem (slNCartanLie N)).weylGroup where
  toFun σ := (slNWeylGroup_mem_of_perm σ).choose
  invFun w := (slNWeylGroup_perm_of_mem hN w).choose
  left_inv σ := permDualHom_injective hN
    ((slNWeylGroup_perm_of_mem hN _).choose_spec.trans (slNWeylGroup_mem_of_perm σ).choose_spec)
  right_inv w := Subtype.ext (RootPairing.Equiv.weightHom_injective _
    ((slNWeylGroup_mem_of_perm _).choose_spec.trans (slNWeylGroup_perm_of_mem hN w).choose_spec))
  map_mul' σ₁ σ₂ := Subtype.ext (RootPairing.Equiv.weightHom_injective _ <| by
    have h1 := (slNWeylGroup_mem_of_perm (σ₁ * σ₂)).choose_spec
    have h2 := (slNWeylGroup_mem_of_perm σ₁).choose_spec
    have h3 := (slNWeylGroup_mem_of_perm σ₂).choose_spec
    exact h1.trans (((permDualHom N).map_mul σ₁ σ₂).trans
      ((congrArg₂ (· * ·) h2.symm h3.symm).trans
        ((RootPairing.Equiv.weightHom (IsKilling.rootSystem (slNCartanLie N))).map_mul _ _).symm)))

private lemma slNWeylEquiv_smul {N : ℕ} (hN : 2 ≤ N) (σ : Equiv.Perm (Fin N))
    (μ : Module.Dual ℂ (slNCartanLie N)) : (slNWeylEquiv hN σ) • μ = permDualHom N σ μ :=
  congrArg (fun f => f μ) (slNWeylGroup_mem_of_perm σ).choose_spec

private lemma slNWeylEquiv_sign {N : ℕ} (hN : 2 ≤ N) (σ : Equiv.Perm (Fin N)) :
    weylSign (IsKilling.rootSystem (slNCartanLie N)) (slNWeylEquiv hN σ) = (Equiv.Perm.sign σ : ℤ) := by
  induction σ using Equiv.Perm.swap_induction_on with
  | one => rw [map_one, map_one, WeylCharacterRing.weylSign_one]; rfl
  | swap_mul f a b hab ih =>
    have hsw : slNWeylEquiv hN (Equiv.swap a b) =
        weylGroup.ofIdx (IsKilling.rootSystem (slNCartanLie N)) (slNRoot N a b hab) :=
      Subtype.ext (RootPairing.Equiv.weightHom_injective _
        ((slNWeylGroup_mem_of_perm (Equiv.swap a b)).choose_spec.trans (permDualHom_swap hab)))
    rw [(slNWeylEquiv hN).map_mul, weylSign_mul (IsKilling.rootSystem (slNCartanLie N)), hsw,
      weylSign_ofIdx (IsKilling.rootSystem (slNCartanLie N)) (slNRoot N a b hab), ih,
      Equiv.Perm.sign.map_mul, Equiv.Perm.sign_swap hab]; simp

private lemma evalTorus_weylAlt_term {N : ℕ} (hN : 2 ≤ N) (s : Fin N → ℕ) (θ : Fin (N - 1) → ℝ)
    (σ : Equiv.Perm (Fin N)) :
    ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i : Fin N, Complex.exp (((s (σ i) : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I) =
      evalTorus N θ (weylSign (IsKilling.rootSystem (slNCartanLie N)) (slNWeylEquiv hN σ⁻¹) •
        AddMonoidAlgebra.single ((slNWeylEquiv hN σ⁻¹) • suNWeightFun s) 1) := by
  have hsgn : Equiv.Perm.sign σ⁻¹ = Equiv.Perm.sign σ := by
    rw [map_inv]; rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  rw [slNWeylEquiv_sign hN σ⁻¹, hsgn, slNWeylEquiv_smul hN σ⁻¹ (suNWeightFun s),
    map_zsmul, evalTorus_single, zsmul_eq_mul, Int.cast_one, one_mul]
  congr 1; rw [permDualHom_apply]
  have hev : suNWeightFun s (permCartanLin σ⁻¹ (suNTorusLie N θ)) = ∑ i : Fin N, (s i : ℂ) * ((suNAngle N θ (σ⁻¹ i) : ℂ) * Complex.I) := by
    simp [suNWeightFun, permCartanLin, suNTorusLie]
  rw [hev, Complex.exp_sum]; simp_rw [Int.cast_natCast]
  exact (Equiv.prod_comp σ⁻¹ fun i => Complex.exp ((s (σ i) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I)).symm.trans
    (Finset.prod_congr rfl fun i _ => by simp [mul_assoc])

private lemma evalTorus_weylAlt {N : ℕ} (hN : 2 ≤ N) [Fintype (IsKilling.rootSystem (slNCartanLie N)).weylGroup]
    (s : Fin N → ℕ) (θ : Fin (N - 1) → ℝ) :
    evalTorus N θ (WeylDimension.weylAlt (IsKilling.rootSystem (slNCartanLie N)) (suNWeightFun s)) = suNWeylAlt N s θ := by
  unfold WeylDimension.weylAlt suNWeylAlt; rw [map_sum]; symm
  exact Fintype.sum_equiv ((Equiv.inv (Equiv.Perm (Fin N))).trans (slNWeylEquiv hN).toEquiv) _ _ fun σ =>
    evalTorus_weylAlt_term hN s θ σ

private lemma weylRho_slN_eq {N : ℕ} (hN : 2 ≤ N) : weylRho (slNPosBase N hN) = suNWeightFun (suNRho N) := by
  refine (slNPosBase N hN).flip.toWeightBasis.ext fun i => ?_
  rw [RootPairing.Base.toWeightBasis_apply]; obtain ⟨k, _, hk⟩ := Finset.mem_image.mp i.2
  change (IsKilling.rootSystem (slNCartanLie N)).toLinearMap (weylRho (slNPosBase N hN)) ((IsKilling.rootSystem (slNCartanLie N)).coroot i.1) = _
  rw [weylRho_pairing_simple (b := slNPosBase N hN) i.2, ← hk]
  change (1 : ℂ) = suNWeightFun (suNRho N) (IsKilling.coroot (slNSimpleRoot N hN k).1); rw [slNSimpleRoot, slNRoot_coroot]
  simp only [suNWeightFun, LinearMap.coe_mk, AddHom.coe_mk, slNHij_val_diag, mul_sub, mul_ite, mul_one, mul_zero,
    Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, suNRho]
  rw [show N - 1 - k.1 = (N - 1 - (k.1 + 1)) + 1 by omega]; push_cast; ring


/-- **All-`N` Torus Weyl Character Formula for `CompactSU N`:** for every `N ≥ 2`, dominant
partition `lam`, and torus angle `θ : Fin (N - 1) → ℝ`,
`suNWeylDenom N θ * groupChar (suNGroupIrrep N hN lam hlam) (suNTorus N θ) = suNWeylAlt N (fun i => lam i + (N - 1 - i.1)) θ`. -/
theorem suNGroupIrrep_torus_weyl_character {N : ℕ} (hN : 2 ≤ N)
    (lam : Fin N → ℕ) (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0) (θ : Fin (N - 1) → ℝ) :
    suNWeylDenom N θ * groupChar (suNGroupIrrep N hN lam hlam) (suNTorus N θ) =
      suNWeylAlt N (fun i => lam i + (N - 1 - i.1)) θ := by
  have _ : LieModule.IsIrreducible ℂ (SL N) (SUNIrrepSpace N lam) := suNIrrepSpace_isIrreducible hN hlam
  have : Finite (IsKilling.rootSystem (slNCartanLie N)).weylGroup := finite_weylGroup_charZero (H := slNCartanLie N)
  let _ : Fintype (IsKilling.rootSystem (slNCartanLie N)).weylGroup := Fintype.ofFinite _
  have hchar := (complex_weyl_character_and_dimension_formula (slNPosBase N hN) (suNIrrepHWVec_isHighestWeightVector hN hlam)).1
  have hev := congrArg (evalTorus N θ) hchar
  rw [map_mul, weylRho_slN_eq hN, evalTorus_weylAlt hN, evalTorus_formalChar_eq_groupChar hN lam hlam θ,
    show suNWeightFun lam + suNWeightFun (suNRho N) = suNWeightFun (fun i => lam i + (N - 1 - i.1)) from
      LinearMap.ext fun H => by simp [suNWeightFun, suNRho, add_mul, Finset.sum_add_distrib],
    evalTorus_weylAlt hN] at hev
  exact hev


/-! ### 2. Group Schur's Lemma and Haar-Measure Character Averaging -/

private lemma hasDerivAt_suNIRot {N : ℕ} (i j : Fin N) (hij : i ≠ j) (r c : Fin N) :
    HasDerivAt (fun u : ℝ => (suNIRot i j hij u).1 r c)
      (Complex.I * (Matrix.single i j (1 : ℂ) r c + Matrix.single j i (1 : ℂ) r c)) 0 := by
  change HasDerivAt (fun u : ℝ => (suNBlock i j hij (Real.cos u) (Complex.I * Real.sin u) _).1 r c) _ 0
  simp only [suNBlock, Matrix.of_apply, Matrix.single, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I, neg_mul, neg_neg]
  by_cases hri : r = i <;> by_cases hci : c = i
  · subst hri; subst hci; simpa [hij, hij.symm] using (Real.hasDerivAt_cos 0).ofReal_comp
  · subst hri; by_cases hcj : c = j
    · subst hcj; simpa [hci, hij, hij.symm] using ((Real.hasDerivAt_sin 0).ofReal_comp.const_mul Complex.I)
    · simp [hci, hcj, hij, hij.symm, Ne.symm hcj]; exact hasDerivAt_const (0 : ℝ) _
  · subst hci; by_cases hrj : r = j
    · subst hrj; simpa [hri, hij, hij.symm, mul_comm] using ((Real.hasDerivAt_sin 0).ofReal_comp.const_mul Complex.I)
    · simp [hri, hrj, hij, hij.symm, Ne.symm hrj]; exact hasDerivAt_const (0 : ℝ) _
  · by_cases hrj : r = j <;> by_cases hcj : c = j
    · subst hrj; subst hcj; simpa [hri, hci, hij, hij.symm] using (Real.hasDerivAt_cos 0).ofReal_comp
    · subst hrj; simp [hri, hci, hcj, hij, Ne.symm hci]; exact hasDerivAt_const (0 : ℝ) _
    · subst hcj; simp [hri, hrj, hci, hij, Ne.symm hri]; exact hasDerivAt_const (0 : ℝ) _
    · simp [hri, hrj, hci, hcj, Ne.symm hri, Ne.symm hrj]; exact hasDerivAt_const (0 : ℝ) _

private lemma hasDerivAt_suNTorus_single {N : ℕ} (hN : 2 ≤ N) (k : Fin (N - 1)) (r c : Fin N) :
    HasDerivAt (fun t : ℝ => (suNTorus N (t • Pi.single k (1 : ℝ))).1 r c)
      ((Complex.I • (slNHij N ⟨k.1, by omega⟩ ⟨N - 1, by omega⟩ : SL N)).val r c) 0 := by
  let φ : Fin (N - 1) → ℝ := Pi.single k 1
  by_cases hrc : r = c
  · subst hrc; simp only [suNTorus, Matrix.diagonal_apply_eq, suNTorusDiag_eq, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, slNHij_val_diag]
    have hang (t : ℝ) : suNAngle N (t • φ) r = t * ((if r = ⟨k.1, by omega⟩ then (1 : ℝ) else 0) - if r = ⟨N - 1, by omega⟩ then 1 else 0) := by
      by_cases hr : r.1 < N - 1
      · unfold suNAngle; rw [dif_pos hr]
        have hrL : r ≠ ⟨N - 1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        rw [if_neg hrL, sub_zero]
        by_cases hrk : r = ⟨k.1, by omega⟩
        · rw [if_pos hrk, mul_one]
          have hrk' : (⟨r.1, hr⟩ : Fin (N - 1)) = k := Fin.ext (by have := congrArg Fin.val hrk; exact this)
          simp [φ, hrk']
        · rw [if_neg hrk, mul_zero]; simp [φ, Fin.ext_iff, show r.1 ≠ k.1 from fun h => hrk (Fin.ext h)]
      · unfold suNAngle; rw [dif_neg hr]
        have hrL : r = ⟨N - 1, by omega⟩ := Fin.ext (by have := r.isLt; dsimp only; omega)
        have hrk : r ≠ ⟨k.1, by omega⟩ := fun h => by have := congrArg Fin.val h; dsimp at this; omega
        rw [if_neg hrk, if_pos hrL]; simp only [φ, Pi.smul_apply, smul_eq_mul]
        rw [← Finset.mul_sum, Finset.sum_pi_single', if_pos (Finset.mem_univ k)]; ring
    have hf : (fun t : ℝ => Complex.exp ((suNAngle N (t • φ) r : ℂ) * Complex.I)) =
        fun t : ℝ => Complex.exp ((t : ℂ) * (Complex.I * ((if r = ⟨k.1, by omega⟩ then (1 : ℂ) else 0) - if r = ⟨N - 1, by omega⟩ then 1 else 0))) :=
      funext fun t => by rw [hang t]; congr 1; push_cast; split_ifs <;> simp
    rw [hf]; simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const _).cexp
  · simp [suNTorus, hrc, (slNHij N ⟨k.1, by omega⟩ ⟨N - 1, by omega⟩).2 r c hrc]; exact hasDerivAt_const (0 : ℝ) (0 : ℂ)

private lemma lie_commute_of_curve {N : ℕ} (hN : 2 ≤ N) (lam : Fin N → ℕ)
    (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0)
    (P : SUNIrrepSpace N lam →ₗ[ℂ] SUNIrrepSpace N lam)
    (hP : ∀ U : CompactSU N, P.comp (suNGroupIrrep N hN lam hlam U) = (suNGroupIrrep N hN lam hlam U).comp P)
    (γ : ℝ → CompactSU N) (Y : SL N) (h0 : γ 0 = 1)
    (hd : ∀ r c, HasDerivAt (fun t : ℝ => (γ t).1 r c) (Y.1 r c) 0)
    (w : SUNIrrepSpace N lam) : P ⁅Y, w⁆ = ⁅Y, P w⁆ := by
  let V := suNIrrepSubmodule N lam; let ks := suNFundFactors N lam
  let Q : TensorSpace N ks →L[ℝ] TensorSpace N ks :=
    (LinearMap.toContinuousLinearMap (V.toSubmodule.subtype.comp (P.comp V.toSubmodule.orthogonalProjectionOnto.toLinearMap))).restrictScalars ℝ
  have hQv (u : SUNIrrepSpace N lam) : Q u.1 = (P u).1 := by
    change (P (V.toSubmodule.orthogonalProjectionOnto u.1)).1 = (P u).1
    rw [Submodule.orthogonalProjectionOnto_mem_subspace_eq_self u]
  have hvec (M : Matrix (TensorIdx N ks) (TensorIdx N ks) ℂ) (u : TensorSpace N ks) :
      Matrix.toEuclideanLin M u = ∑ α : TensorIdx N ks, (∑ β : TensorIdx N ks, M α β * u.ofLp β) • EuclideanSpace.single α (1 : ℂ) := by
    apply WithLp.ofLp_injective; ext α
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Pi.single_apply]
  have hdv (u : TensorSpace N ks) : HasDerivAt (fun t : ℝ => tensorGroupAct ks (γ t) u) (Matrix.toEuclideanLin (tensorLieMat ks Y.1) u) 0 := by
    change HasDerivAt (fun t : ℝ => Matrix.toEuclideanLin (tensorGroupMat ks (γ t).1) u) _ 0
    simp_rw [hvec]; exact HasDerivAt.fun_sum fun α _ =>
      (HasDerivAt.fun_sum fun β _ => (hasDerivAt_tensorGroupMat ks (by rw [h0]; rfl) hd α β).mul_const (u.ofLp β)).smul_const _
  have hL : HasDerivAt (fun t : ℝ => Q (tensorGroupAct ks (γ t) w.1)) (Q (Matrix.toEuclideanLin (tensorLieMat ks Y.1) w.1)) 0 :=
    Q.hasFDerivAt.comp_hasDerivAt 0 (hdv w.1)
  have hR := hdv (P w).1
  have hfun : (fun t : ℝ => Q (tensorGroupAct ks (γ t) w.1)) = fun t => tensorGroupAct ks (γ t) (P w).1 := funext fun t =>
    (hQv (suNGroupIrrep N hN lam hlam (γ t) w)).trans (congrArg Subtype.val (LinearMap.congr_fun (hP (γ t)) w))
  rw [hfun] at hL; exact Subtype.ext ((hQv ⁅Y, w⁆).symm.trans (hL.unique hR))

private lemma commute_slN_of_commute_suN {N : ℕ} (hN : 2 ≤ N) (lam : Fin N → ℕ)
    (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0)
    (P : SUNIrrepSpace N lam →ₗ[ℂ] SUNIrrepSpace N lam)
    (hP : ∀ U : CompactSU N, P.comp (suNGroupIrrep N hN lam hlam U) = (suNGroupIrrep N hN lam hlam U).comp P)
    (X : SL N) (v : SUNIrrepSpace N lam) : P ⁅X, v⁆ = ⁅X, P v⁆ := by
  let S : Submodule ℂ (SL N) :=
    { carrier := {Y : SL N | ∀ w : SUNIrrepSpace N lam, P ⁅Y, w⁆ = ⁅Y, P w⁆}
      zero_mem' := fun _ => by simp, add_mem' := fun h₁ h₂ w => by rw [add_lie, map_add, h₁ w, h₂ w, add_lie]
      smul_mem' := fun c {_} hY w => by rw [smul_lie, map_smul, hY w, smul_lie] }
  have hE (a b : Fin N) (hab : a ≠ b) : SpecialLinear.single a b hab (1 : ℂ) ∈ S := by
    have hA : SpecialLinear.single a b hab (1 : ℂ) - SpecialLinear.single b a hab.symm (1 : ℂ) ∈ S :=
      lie_commute_of_curve hN lam hlam P hP (suNRot a b hab) _ (suNRot_zero a b hab) (hasDerivAt_suNRot a b hab)
    have hB0 : suNIRot a b hab 0 = 1 := Subtype.ext <| Matrix.ext fun r c => by
      change (suNBlock a b hab (Real.cos 0) (Complex.I * Real.sin 0) _).1 r c = (1 : Matrix (Fin N) (Fin N) ℂ) r c
      simp only [suNBlock, Real.cos_zero, Complex.ofReal_one, Real.sin_zero, Complex.ofReal_zero, mul_zero, star_zero, neg_zero, star_one, Matrix.of_apply, Matrix.one_apply]
      by_cases h1 : r = a <;> by_cases h2 : c = a <;> by_cases h3 : r = b <;> by_cases h4 : c = b <;> simp_all [hab.symm]
    have hB : Complex.I • (SpecialLinear.single a b hab (1 : ℂ) + SpecialLinear.single b a hab.symm (1 : ℂ)) ∈ S :=
      lie_commute_of_curve hN lam hlam P hP (suNIRot a b hab) _ hB0 fun r c => by
        have hval : (Complex.I • (SpecialLinear.single a b hab (1 : ℂ) + SpecialLinear.single b a hab.symm (1 : ℂ))).val r c =
            Complex.I * (Matrix.single a b (1 : ℂ) r c + Matrix.single b a (1 : ℂ) r c) := rfl
        rw [hval]; exact hasDerivAt_suNIRot a b hab r c
    have hcomb := S.sub_mem (S.smul_mem ((2 : ℂ)⁻¹) hA) (S.smul_mem (Complex.I / 2) hB)
    have heqE : ((2 : ℂ)⁻¹ • (SpecialLinear.single a b hab (1 : ℂ) - SpecialLinear.single b a hab.symm (1 : ℂ)) -
        (Complex.I / 2) • (Complex.I • (SpecialLinear.single a b hab (1 : ℂ) + SpecialLinear.single b a hab.symm (1 : ℂ)))) =
        SpecialLinear.single a b hab (1 : ℂ) := by
      apply Subtype.ext; ext r c
      change (2 : ℂ)⁻¹ * (Matrix.single a b (1 : ℂ) r c - Matrix.single b a (1 : ℂ) r c) -
          (Complex.I / 2) * (Complex.I * (Matrix.single a b (1 : ℂ) r c + Matrix.single b a (1 : ℂ) r c)) = Matrix.single a b (1 : ℂ) r c
      linear_combination -((Matrix.single a b (1 : ℂ) r c + Matrix.single b a (1 : ℂ) r c) / 2) * Complex.I_sq
    rwa [heqE] at hcomb
  have hH (k : Fin (N - 1)) : (slNHij N ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le N 1)⟩ ⟨N - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ : SL N) ∈ S := by
    let φ : Fin (N - 1) → ℝ := Pi.single k 1
    let Xk : SL N := Complex.I • (slNHij N ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le N 1)⟩ ⟨N - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ : SL N)
    have h0 : suNTorus N ((0 : ℝ) • φ) = 1 := by rw [zero_smul, suNTorus_zero]
    have hmem : Xk ∈ S :=
      lie_commute_of_curve hN lam hlam P hP (fun t => suNTorus N (t • φ)) Xk h0 (hasDerivAt_suNTorus_single hN k)
    have hsm : (-Complex.I) • Xk ∈ S := S.smul_mem (-Complex.I) hmem
    have heq : (-Complex.I) • Xk = (slNHij N ⟨k.1, Nat.lt_of_lt_of_le k.isLt (Nat.sub_le N 1)⟩ ⟨N - 1, Nat.sub_lt (by omega) Nat.one_pos⟩ : SL N) := by
      dsimp only [Xk]; rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    exact heq ▸ hsm
  have hX : X ∈ S := by
    rw [slN_decomp hN X]; refine S.add_mem (Submodule.sum_mem S fun k _ => S.smul_mem _ (hH k))
      (Submodule.sum_mem S fun i _ => Submodule.sum_mem S fun j _ => ?_)
    by_cases hij : i = j <;> [ simp [hij]; (rw [dif_neg hij]; exact S.smul_mem _ (hE i j hij)) ]
  exact hX v

/-- **Group Schur's Lemma for `CompactSU N` (`N ≥ 2`):** every `CompactSU N`-intertwiner on
`SUNIrrepSpace N lam` is a complex scalar multiple of the identity. -/
theorem suNGroupIrrep_schur {N : ℕ} (hN : 2 ≤ N) (lam : Fin N → ℕ)
    (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0)
    (P : SUNIrrepSpace N lam →ₗ[ℂ] SUNIrrepSpace N lam)
    (hP : ∀ U : CompactSU N, P.comp (suNGroupIrrep N hN lam hlam U) = (suNGroupIrrep N hN lam hlam U).comp P) :
    ∃ c : ℂ, P = c • LinearMap.id := by
  have _ : LieModule.IsIrreducible ℂ (SL N) (SUNIrrepSpace N lam) := suNIrrepSpace_isIrreducible hN hlam
  have hlie := commute_slN_of_commute_suN hN lam hlam P hP
  have hv := suNIrrepHWVec_isHighestWeightVector hN hlam
  have hPwt : P (suNIrrepHWVec N lam) ∈ genWeightSpace (SUNIrrepSpace N lam) (suNWeightFun lam) :=
    (mem_genWeightSpace _ _ _).mpr fun H => ⟨1, by
      rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply, LieModule.toEnd_apply_apply]
      change ⁅(H : SL N), P (suNIrrepHWVec N lam)⁆ - suNWeightFun lam H • P (suNIrrepHWVec N lam) = 0
      rw [← hlie H.1, show ⁅(H : SL N), suNIrrepHWVec N lam⁆ = ⁅H, suNIrrepHWVec N lam⁆ from rfl, hv.lie_cartan H, map_smul, sub_self]⟩
  have hcyc : LieSubmodule.lieSpan ℂ (SL N) {suNIrrepHWVec N lam} = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top _).resolve_left fun hb => hv.ne_zero (by
      have hm : suNIrrepHWVec N lam ∈ LieSubmodule.lieSpan ℂ (SL N) {suNIrrepHWVec N lam} := LieSubmodule.subset_lieSpan rfl; rwa [hb] at hm)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp
    ((cyclic_inf_genWeightSpace_eq_span_singleton (slNPosBase N hN) hv).le ⟨by rw [hcyc]; trivial, hPwt⟩)
  let K : LieSubmodule ℂ (SL N) (SUNIrrepSpace N lam) :=
    { toSubmodule := LinearMap.ker (P - c • LinearMap.id)
      lie_mem := fun {X w} hw => by
        have hw' : P w = c • w := sub_eq_zero.mp hw
        change P ⁅X, w⁆ - c • ⁅X, w⁆ = 0; rw [hlie X w, hw', lie_smul, sub_self] }
  have hKtop : K = ⊤ := (IsSimpleOrder.eq_bot_or_eq_top K).resolve_left fun hb => hv.ne_zero (by
    have hm : suNIrrepHWVec N lam ∈ K := by change P (suNIrrepHWVec N lam) - c • suNIrrepHWVec N lam = 0; rw [← hc, sub_self]
    rwa [hb] at hm)
  exact ⟨c, LinearMap.ext fun w => sub_eq_zero.mp (show w ∈ K by rw [hKtop]; trivial)⟩

/-- **All-`N` Haar-Measure Character Averaging Theorem for `CompactSU N` (`N ≥ 2`):**
for any bi-invariant Haar probability measure `μ` on `CompactSU N` and every dominant partition `lam`,
`∫ U, groupChar (suNGroupIrrep N hN lam hlam) U ∂μ = if lam = 0 then 1 else 0`. -/
theorem suN_haar_integral_irrep_char {N : ℕ} (hN : 2 ≤ N)
    (lam : Fin N → ℕ) (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0)
    (μ : Measure (CompactSU N))
    [Measure.IsHaarMeasure μ] [Measure.IsMulRightInvariant μ] [IsProbabilityMeasure μ] :
    ∫ U : CompactSU N, groupChar (suNGroupIrrep N hN lam hlam) U ∂μ =
      if lam = 0 then 1 else 0 := by
  by_cases h0 : lam = 0
  · subst h0; rw [if_pos rfl]
    have hfac : suNFundFactors N 0 = [] := List.flatMap_eq_nil_iff.mpr fun _ _ => rfl
    have hemp : IsEmpty (Fin (suNFundFactors N 0).length) := by rw [hfac]; exact Fin.isEmpty
    have hconst : (fun U : CompactSU N => groupChar (suNGroupIrrep N hN 0 hlam) U) = fun _ => 1 := funext fun U => by
      have hid : suNGroupIrrep N hN 0 hlam U = LinearMap.id := LinearMap.ext fun v => Subtype.ext <| WithLp.ofLp_injective 2 <| funext fun α => by
        change (tensorGroupMat (suNFundFactors N 0) U.1 *ᵥ v.1.ofLp) α = v.1.ofLp α
        have hmat : tensorGroupMat (suNFundFactors N 0) U.1 = 1 := by
          ext β γ; have hβγ : β = γ := funext fun r => hemp.elim r
          subst hβγ; simp [tensorGroupMat, Finset.univ_eq_empty]
        rw [hmat, Matrix.one_mulVec]
      have hdim : Module.finrank ℂ (SUNIrrepSpace N 0) = 1 := by
        have h1 : Module.finrank ℂ (TensorSpace N (suNFundFactors N 0)) = 1 := by
          rw [finrank_euclideanSpace, Fintype.card_pi, Finset.univ_eq_empty, Finset.prod_empty]
        have hle : Module.finrank ℂ (SUNIrrepSpace N 0) ≤ 1 := h1 ▸ Submodule.finrank_le (suNIrrepSubmodule N 0).toSubmodule
        have hpos : 0 < Module.finrank ℂ (SUNIrrepSpace N 0) :=
          Module.finrank_pos_iff.mpr ⟨⟨suNIrrepHWVec N 0, 0, (suNIrrepHWVec_isHighestWeightVector hN hlam).ne_zero⟩⟩
        omega
      rw [groupChar, hid, LinearMap.trace_id, hdim, Nat.cast_one]
    rw [hconst, integral_const, probReal_univ, one_smul]
  · rw [if_neg h0]
    let ρ : CompactSU N → (SUNIrrepSpace N lam →L[ℂ] SUNIrrepSpace N lam) :=
      fun U => LinearMap.toContinuousLinearMap (suNGroupIrrep N hN lam hlam U)
    have hρ_int : Integrable ρ μ :=
      (continuous_suNGroupIrrep_clm N hN lam hlam).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    let Pclm : SUNIrrepSpace N lam →L[ℂ] SUNIrrepSpace N lam := ∫ U : CompactSU N, ρ U ∂μ
    have hleft (h : CompactSU N) : (suNGroupIrrep N hN lam hlam h).comp Pclm.toLinearMap = Pclm.toLinearMap := by
      let L := ContinuousLinearMap.compL ℂ (SUNIrrepSpace N lam) (SUNIrrepSpace N lam) (SUNIrrepSpace N lam) (ρ h)
      have hL_eq : (fun U : CompactSU N => L (ρ U)) = fun U => ρ (h * U) := funext fun U => by ext v; simp [L, ρ, map_mul]
      exact congrArg ContinuousLinearMap.toLinearMap (by rw [← L.integral_comp_comm hρ_int, hL_eq, integral_mul_left_eq_self ρ h] : L Pclm = Pclm)
    have hright (h : CompactSU N) : Pclm.toLinearMap.comp (suNGroupIrrep N hN lam hlam h) = Pclm.toLinearMap := by
      let R := (ContinuousLinearMap.compL ℂ (SUNIrrepSpace N lam) (SUNIrrepSpace N lam) (SUNIrrepSpace N lam)).flip (ρ h)
      have hR_eq : (fun U : CompactSU N => R (ρ U)) = fun U => ρ (U * h) := funext fun U => by ext v; simp [R, ρ, map_mul]
      exact congrArg ContinuousLinearMap.toLinearMap (by rw [← R.integral_comp_comm hρ_int, hR_eq, integral_mul_right_eq_self ρ h] : R Pclm = Pclm)
    obtain ⟨c, hc⟩ := suNGroupIrrep_schur hN lam hlam Pclm.toLinearMap fun h => by rw [hright h, hleft h]
    have hlam0_ne : lam ⟨0, by omega⟩ ≠ 0 := fun hz => h0 (funext fun i => Nat.eq_zero_of_le_zero (hz ▸ hlam.1 (Fin.le_def.mpr (Nat.zero_le i.1))))
    let θ₀ : Fin (N - 1) → ℝ := Pi.single ⟨0, by omega⟩ (Real.pi / (lam ⟨0, by omega⟩ : ℝ))
    have hneg1 : suNGroupIrrep N hN lam hlam (suNTorus N θ₀) (suNIrrepHWVec N lam) = (-1 : ℂ) • suNIrrepHWVec N lam := by
      rw [suNGroupIrrep_torus_on_weightSpace hN hlam θ₀ (suNWeightFun lam) ((suNIrrepHWVec_isHighestWeightVector hN hlam).mem_genWeightSpace (slNPosBase N hN))]
      congr 1; have harg : suNWeightFun lam (suNTorusLie N θ₀) = Real.pi * Complex.I := by
        simp only [suNWeightFun, LinearMap.coe_mk, AddHom.coe_mk, suNTorusLie, Matrix.diagonal_apply_eq]
        rw [Finset.sum_eq_single ⟨0, by omega⟩]
        · have hneC : (lam ⟨0, by omega⟩ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hlam0_ne
          have ha0 : suNAngle N θ₀ ⟨0, by omega⟩ = Real.pi / (lam ⟨0, by omega⟩ : ℝ) := by unfold suNAngle; rw [dif_pos (by dsimp; omega)]; simp [θ₀]
          rw [ha0]; push_cast; field_simp [hneC]
        · intro i _ hi0; by_cases hi : i.1 < N - 1
          · simp [show suNAngle N θ₀ i = 0 by unfold suNAngle; rw [dif_pos hi]; simp [θ₀, Fin.ext_iff, show i.1 ≠ 0 from fun h => hi0 (Fin.ext h)]]
          · have hiL : i = ⟨N - 1, by omega⟩ := Fin.ext (by have := i.isLt; dsimp only; omega); rw [hiL, hlam.2]; simp
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [harg, Complex.exp_pi_mul_I]
    have hc0 : c = 0 := by
      have heq := LinearMap.congr_fun (hleft (suNTorus N θ₀)) (suNIrrepHWVec N lam); rw [hc] at heq
      simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply, map_smul, hneg1, smul_smul] at heq
      have h2 : (2 * c) • suNIrrepHWVec N lam = 0 := by
        have hsub := sub_eq_zero.mpr heq; rw [← sub_smul, show c * -1 - c = -(2 * c) by ring, neg_smul, neg_eq_zero] at hsub; exact hsub
      exact (mul_eq_zero.mp ((smul_eq_zero.mp h2).resolve_right (suNIrrepHWVec_isHighestWeightVector hN hlam).ne_zero)).resolve_left (by norm_num)
    let trL : (SUNIrrepSpace N lam →L[ℂ] SUNIrrepSpace N lam) →L[ℂ] ℂ :=
      LinearMap.toContinuousLinearMap ((LinearMap.trace ℂ (SUNIrrepSpace N lam)).comp (ContinuousLinearMap.coeLM ℂ))
    have htr_int : ∫ U : CompactSU N, groupChar (suNGroupIrrep N hN lam hlam) U ∂μ = trL Pclm := by
      simpa [trL, groupChar, ρ] using trL.integral_comp_comm hρ_int
    rw [htr_int]; change LinearMap.trace ℂ (SUNIrrepSpace N lam) Pclm.toLinearMap = 0; rw [hc, hc0, zero_smul, map_zero]

/-! ### 3. Sanity Checks (`N = 2, 3, 4, 5`) and Master Summary Theorem -/

/-- Fundamental partition `(1, 0, …, 0)` and trivial partition dominance helpers. -/
def suNFundPartition (N : ℕ) : Fin N → ℕ := fun i => if i.1 = 0 then 1 else 0
lemma suNFundPartition_dom {N : ℕ} (hN : 2 ≤ N) : Antitone (suNFundPartition N) ∧ suNFundPartition N ⟨N - 1, by omega⟩ = 0 :=
  ⟨fun a b hab => by unfold suNFundPartition; split_ifs with h1 h2 <;> [ exact le_rfl; (exfalso; have := Fin.le_def.mp hab; omega); exact Nat.zero_le 1; exact le_rfl ],
   by unfold suNFundPartition; simp [show N - 1 ≠ 0 by omega]⟩
lemma suNFundPartition_ne_zero {N : ℕ} (hN : 2 ≤ N) : suNFundPartition N ≠ 0 := fun h => by
  have := congrFun h ⟨0, by omega⟩; simp [suNFundPartition] at this
lemma suNZeroPartition_dom {N : ℕ} (hN : 2 ≤ N) : Antitone (0 : Fin N → ℕ) ∧ (0 : Fin N → ℕ) ⟨N - 1, by omega⟩ = 0 := ⟨fun _ _ _ => le_rfl, rfl⟩

/-- Sanity checks at `N = 2, 3, 4, 5`: Haar character integrals equal `1` on the trivial
representation and `0` on the fundamental representation. -/
theorem suN_haar_schur_sanity_2_3_4_5
    (μ₂ : Measure (CompactSU 2)) [Measure.IsHaarMeasure μ₂] [Measure.IsMulRightInvariant μ₂] [IsProbabilityMeasure μ₂]
    (μ₃ : Measure (CompactSU 3)) [Measure.IsHaarMeasure μ₃] [Measure.IsMulRightInvariant μ₃] [IsProbabilityMeasure μ₃]
    (μ₄ : Measure (CompactSU 4)) [Measure.IsHaarMeasure μ₄] [Measure.IsMulRightInvariant μ₄] [IsProbabilityMeasure μ₄]
    (μ₅ : Measure (CompactSU 5)) [Measure.IsHaarMeasure μ₅] [Measure.IsMulRightInvariant μ₅] [IsProbabilityMeasure μ₅] :
    (∫ U : CompactSU 2, groupChar (suNGroupIrrep 2 (by norm_num) 0 (suNZeroPartition_dom (by norm_num))) U ∂μ₂ = 1) ∧
    (∫ U : CompactSU 2, groupChar (suNGroupIrrep 2 (by norm_num) (suNFundPartition 2) (suNFundPartition_dom (by norm_num))) U ∂μ₂ = 0) ∧
    (∫ U : CompactSU 3, groupChar (suNGroupIrrep 3 (by norm_num) 0 (suNZeroPartition_dom (by norm_num))) U ∂μ₃ = 1) ∧
    (∫ U : CompactSU 3, groupChar (suNGroupIrrep 3 (by norm_num) (suNFundPartition 3) (suNFundPartition_dom (by norm_num))) U ∂μ₃ = 0) ∧
    (∫ U : CompactSU 4, groupChar (suNGroupIrrep 4 (by norm_num) 0 (suNZeroPartition_dom (by norm_num))) U ∂μ₄ = 1) ∧
    (∫ U : CompactSU 4, groupChar (suNGroupIrrep 4 (by norm_num) (suNFundPartition 4) (suNFundPartition_dom (by norm_num))) U ∂μ₄ = 0) ∧
    (∫ U : CompactSU 5, groupChar (suNGroupIrrep 5 (by norm_num) 0 (suNZeroPartition_dom (by norm_num))) U ∂μ₅ = 1) ∧
    (∫ U : CompactSU 5, groupChar (suNGroupIrrep 5 (by norm_num) (suNFundPartition 5) (suNFundPartition_dom (by norm_num))) U ∂μ₅ = 0) :=
  ⟨by rw [suN_haar_integral_irrep_char]; simp, by rw [suN_haar_integral_irrep_char, if_neg (suNFundPartition_ne_zero (by norm_num))],
   by rw [suN_haar_integral_irrep_char]; simp, by rw [suN_haar_integral_irrep_char, if_neg (suNFundPartition_ne_zero (by norm_num))],
   by rw [suN_haar_integral_irrep_char]; simp, by rw [suN_haar_integral_irrep_char, if_neg (suNFundPartition_ne_zero (by norm_num))],
   by rw [suN_haar_integral_irrep_char]; simp, by rw [suN_haar_integral_irrep_char, if_neg (suNFundPartition_ne_zero (by norm_num))]⟩

/-- **Master Theorem for All-`N` Compact `SU(N)` Continuous Irreducible Group Representations and
Haar-Measure Schur Character Averaging:** bundles continuity of `suNGroupIrrep`, continuity of its
group character, the exact all-`N` torus Weyl character formula, group Schur's lemma, and the
all-`N` Haar-measure character averaging identity. -/
theorem compact_suN_group_irreps_and_haar_schur_master {N : ℕ} (hN : 2 ≤ N)
    (lam : Fin N → ℕ) (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0)
    (μ : Measure (CompactSU N))
    [Measure.IsHaarMeasure μ] [Measure.IsMulRightInvariant μ] [IsProbabilityMeasure μ] :
    Continuous (fun U : CompactSU N => LinearMap.toContinuousLinearMap (suNGroupIrrep N hN lam hlam U)) ∧
    Continuous (fun U : CompactSU N => groupChar (suNGroupIrrep N hN lam hlam) U) ∧
    (∀ θ : Fin (N - 1) → ℝ,
      suNWeylDenom N θ * groupChar (suNGroupIrrep N hN lam hlam) (suNTorus N θ) =
        suNWeylAlt N (fun i => lam i + (N - 1 - i.1)) θ) ∧
    (∀ P : SUNIrrepSpace N lam →ₗ[ℂ] SUNIrrepSpace N lam,
      (∀ U : CompactSU N, P.comp (suNGroupIrrep N hN lam hlam U) = (suNGroupIrrep N hN lam hlam U).comp P) →
      ∃ c : ℂ, P = c • LinearMap.id) ∧
    (∫ U : CompactSU N, groupChar (suNGroupIrrep N hN lam hlam) U ∂μ = if lam = 0 then 1 else 0) :=
  ⟨continuous_suNGroupIrrep_clm N hN lam hlam, continuous_suNGroupIrrep_char N hN lam hlam,
   suNGroupIrrep_torus_weyl_character hN lam hlam, suNGroupIrrep_schur hN lam hlam,
   suN_haar_integral_irrep_char hN lam hlam μ⟩

end
end EverythingIsALie.CompactLie