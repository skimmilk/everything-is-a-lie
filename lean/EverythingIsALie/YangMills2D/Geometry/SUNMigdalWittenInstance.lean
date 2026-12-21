/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Continuum.CompactGroupHeatKernel
import EverythingIsALie.YangMills2D.Geometry.SUNContinuumMigdalWitten
import EverythingIsALie.CompactLie.Classical.SUNHaarWeylIntegration
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# First-Principles All-`N` Continuum 2D `SU(N)` Yang–Mills Heat-Kernel & 2D TQFT Instance

Connects the all-`N` (`N ≥ 2`) `CompactSU N` irreducible unitary representation and Haar–Schur
library to `CompactYM2DSystem` (`YangMills2DCompactGroupBase`, `YangMills2DCompactGroupHeatKernel`):
1. Unitarity, complex Weyl dimension match (`finrank = suNWeylDimReal`), and Schur non-intertwining
   of `suNGroupIrrep`.
2. Construction of `suNYM2DSystem N hN : CompactYM2DSystem (CompactSU N) (SUNDomPart N)`.
3. Exact all-`N` heat-kernel semigroup law, `4g`-gon Haar handle-gluing Migdal–Witten formula,
   subdivision invariance on `Σ_g`, Atiyah–Segal 2D TQFT gluing (`S²`, `T²`, `Σ₂`), continuum
   simple Wilson loop area law (general, fundamental, adjoint), `N = 2, 3` sanity checks, and
   `yang_mills_2d_suN_haar_migdal_witten_master`.
-/

namespace EverythingIsALie.YangMills2D.SUN
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix Real ENNReal BigOperators
open MeasureTheory LieAlgebra LieModule Module RootPairing
open EverythingIsALie.CompactLie EverythingIsALie.Lie EverythingIsALie.CompactLie.LieGeneralHaar
open EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.WeylDimension
open EverythingIsALie.Lie.ComplexWeylCharacterTheorem EverythingIsALie.Lie.SUNRepBridge
open EverythingIsALie.Lie.UniversalSUNCubicAnomalyBridge
open EverythingIsALie.YangMills2D.CompactGroup EverythingIsALie.YangMills2D.SU2

noncomputable section

local instance slNRoot_decEq_ym2d (N : ℕ) : DecidableEq (slNCartanLie N).root := Classical.decEq _

instance instDecidableEqSUNDomPart (N : ℕ) : DecidableEq (SUNDomPart N) := fun a b =>
  decidable_of_iff (a.val = b.val) ⟨SUNDomPart.ext, congrArg SUNDomPart.val⟩

/-! ### 1. Unitarity, Weyl Dimension Match, and Non-Intertwining of `suNGroupIrrep` -/

private lemma extMat_conjTranspose_ym2d (N k : ℕ) (U : Matrix (Fin N) (Fin N) ℂ) :
    (extMat N k U)ᴴ = extMat N k Uᴴ := by
  ext S T; let M : Matrix (Fin k) (Fin k) ℂ := fun a b => U (T.1.orderEmbOfFin T.2 a) (S.1.orderEmbOfFin S.2 b)
  change star M.det = (M.map (starRingEnd ℂ))ᵀ.det; rw [Matrix.det_transpose]; exact RingHom.map_det (starRingEnd ℂ) M

private lemma tensorGroupMat_conjTranspose_ym2d {N : ℕ} (ks : List ℕ) (U : Matrix (Fin N) (Fin N) ℂ) :
    (tensorGroupMat ks U)ᴴ = tensorGroupMat ks Uᴴ := by
  ext α β; simp only [Matrix.conjTranspose_apply, tensorGroupMat, star_prod]
  exact Finset.prod_congr rfl fun r _ => congrFun (congrFun (extMat_conjTranspose_ym2d N (ks.get r) U) (α r)) (β r)

/-- Every irreducible `CompactSU N` representation `suNGroupIrrep N hN lam hlam` is unitary on the
inherited Hermitian inner product of `SUNIrrepSpace N lam ⊆ TensorSpace N (suNFundFactors N lam)`. -/
theorem suNGroupIrrep_unitary {N : ℕ} (hN : 2 ≤ N) (lam : Fin N → ℕ)
    (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0) (U : CompactSU N) (u v : SUNIrrepSpace N lam) :
    inner ℂ (suNGroupIrrep N hN lam hlam U u).1 (suNGroupIrrep N hN lam hlam U v).1 = inner ℂ u.1 v.1 := by
  change inner ℂ (Matrix.toEuclideanLin (tensorGroupMat _ U.1) u.1) (Matrix.toEuclideanLin (tensorGroupMat _ U.1) v.1) = inner ℂ u.1 v.1
  rw [inner_toEuclideanLin_adjoint]; congr 1; apply WithLp.ofLp_injective 2
  change (tensorGroupMat _ U.1)ᴴ *ᵥ (tensorGroupMat _ U.1 *ᵥ v.1.ofLp) = v.1.ofLp
  rw [Matrix.mulVec_mulVec, tensorGroupMat_conjTranspose_ym2d, ← tensorGroupMat_mul,
    show U.1ᴴ * U.1 = 1 by simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2.1,
    tensorGroupMat_one, Matrix.one_mulVec]

/-- Unitary Schur dichotomy on abstract finite-dimensional complex inner product spaces:
any intertwiner between unitary representations satisfying Schur's lemma is either zero or induces
an isomorphism with identical characters. -/
private lemma unitary_intertwiner_zero_or_trace_eq {G W₁ W₂ : Type*} [Group G]
    [NormedAddCommGroup W₁] [InnerProductSpace ℂ W₁] [FiniteDimensional ℂ W₁]
    [NormedAddCommGroup W₂] [InnerProductSpace ℂ W₂] [FiniteDimensional ℂ W₂]
    (ρ₁ : G →* Module.End ℂ W₁) (ρ₂ : G →* Module.End ℂ W₂)
    (hunit₁ : ∀ g (u v : W₁), inner ℂ (ρ₁ g u) (ρ₁ g v) = inner ℂ u v)
    (hunit₂ : ∀ g (u v : W₂), inner ℂ (ρ₂ g u) (ρ₂ g v) = inner ℂ u v)
    (hschur₁ : ∀ P : Module.End ℂ W₁, (∀ g, P.comp (ρ₁ g) = (ρ₁ g).comp P) → ∃ c : ℂ, P = c • LinearMap.id)
    (hschur₂ : ∀ P : Module.End ℂ W₂, (∀ g, P.comp (ρ₂ g) = (ρ₂ g).comp P) → ∃ c : ℂ, P = c • LinearMap.id)
    (v₀ : W₁) (hv₀ : v₀ ≠ 0) (T : W₁ →ₗ[ℂ] W₂) (hT : ∀ g, T.comp (ρ₁ g) = (ρ₂ g).comp T) :
    T = 0 ∨ ∀ g : G, LinearMap.trace ℂ W₂ (ρ₂ g) = LinearMap.trace ℂ W₁ (ρ₁ g) := by
  have hTadj : ∀ g : G, T.adjoint.comp (ρ₂ g) = (ρ₁ g).comp T.adjoint := fun g =>
    LinearMap.ext fun w => ext_inner_left ℂ fun u => by
      change inner ℂ u (T.adjoint (ρ₂ g w)) = inner ℂ u (ρ₁ g (T.adjoint w))
      rw [LinearMap.adjoint_inner_right]
      have h1 := hunit₂ g⁻¹ (T u) (ρ₂ g w)
      rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] at h1
      rw [← h1, ← show T (ρ₁ g⁻¹ u) = ρ₂ g⁻¹ (T u) from LinearMap.congr_fun (hT g⁻¹) u, ← LinearMap.adjoint_inner_right]
      have h2 := hunit₁ g (ρ₁ g⁻¹ u) (T.adjoint w)
      rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one, Module.End.one_apply] at h2; exact h2.symm
  obtain ⟨c, hc⟩ := hschur₁ (T.adjoint.comp T) fun g => by rw [LinearMap.comp_assoc, hT g, ← LinearMap.comp_assoc, hTadj g, LinearMap.comp_assoc]
  obtain ⟨d, hd⟩ := hschur₂ (T.comp T.adjoint) fun g => by rw [LinearMap.comp_assoc, hTadj g, ← LinearMap.comp_assoc, hT g, LinearMap.comp_assoc]
  by_cases hc0 : c = 0
  · left; refine LinearMap.ext fun v => (inner_self_eq_zero (𝕜 := ℂ)).mp ?_
    rw [← LinearMap.adjoint_inner_right]; change inner ℂ v ((T.adjoint.comp T) v) = 0
    rw [hc, hc0, zero_smul, LinearMap.zero_apply, inner_zero_right]
  · right
    have hTv₀ : T v₀ ≠ 0 := fun h0 => by
      have h1 := LinearMap.congr_fun hc v₀; change T.adjoint (T v₀) = c • v₀ at h1; rw [h0, map_zero] at h1
      exact smul_ne_zero hc0 hv₀ h1.symm
    have hcd : c = d := by
      have hL : (T.comp T.adjoint) (T v₀) = c • T v₀ := by
        change T ((T.adjoint.comp T) v₀) = _; rw [hc, LinearMap.smul_apply, LinearMap.id_apply, map_smul]
      have hR : (T.comp T.adjoint) (T v₀) = d • T v₀ := by rw [hd, LinearMap.smul_apply, LinearMap.id_apply]
      exact sub_eq_zero.mp ((smul_eq_zero.mp (by rw [sub_smul, ← hL, hR, sub_self])).resolve_right hTv₀)
    let iso : W₁ ≃ₗ[ℂ] W₂ :=
      { toLinearMap := T, invFun := c⁻¹ • T.adjoint
        left_inv := fun v => by
          change c⁻¹ • (T.adjoint.comp T) v = v; rw [hc, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, inv_mul_cancel₀ hc0, one_smul]
        right_inv := fun w => by
          change T (c⁻¹ • T.adjoint w) = w; rw [map_smul]; change c⁻¹ • (T.comp T.adjoint) w = w
          rw [hd, ← hcd, LinearMap.smul_apply, LinearMap.id_apply, smul_smul, inv_mul_cancel₀ hc0, one_smul] }
    intro g; have hconj : ρ₂ g = iso.conj (ρ₁ g) := LinearMap.ext fun w => by
      have h1 := LinearMap.congr_fun (hT g) (iso.symm w); change T (ρ₁ g (iso.symm w)) = ρ₂ g (iso (iso.symm w)) at h1
      rw [iso.apply_symm_apply] at h1; exact h1.symm
    rw [hconj, LinearMap.trace_conj']

private abbrev SUNIrrepEuc (N : ℕ) (lam : Fin N → ℕ) :=
  EuclideanSpace ℂ (Fin (Module.finrank ℂ (suNIrrepSubmodule N lam).toSubmodule))

private def suNIrrepToEuc (N : ℕ) (lam : Fin N → ℕ) : SUNIrrepSpace N lam ≃ₗ[ℂ] SUNIrrepEuc N lam :=
  let b := stdOrthonormalBasis ℂ (suNIrrepSubmodule N lam).toSubmodule
  { toFun := fun v => b.repr ⟨v.1, v.2⟩, invFun := fun x => ⟨(b.repr.symm x).1, (b.repr.symm x).2⟩
    left_inv := fun v => Subtype.ext (congrArg Subtype.val (b.repr.symm_apply_apply ⟨v.1, v.2⟩))
    right_inv := fun x => b.repr.apply_symm_apply x
    map_add' := fun u v => b.repr.map_add ⟨u.1, u.2⟩ ⟨v.1, v.2⟩
    map_smul' := fun c v => b.repr.map_smul c ⟨v.1, v.2⟩ }

private lemma suNIrrepToEuc_inner (N : ℕ) (lam : Fin N → ℕ) (u v : SUNIrrepSpace N lam) :
    inner ℂ (suNIrrepToEuc N lam u) (suNIrrepToEuc N lam v) = inner ℂ u.1 v.1 :=
  (stdOrthonormalBasis ℂ (suNIrrepSubmodule N lam).toSubmodule).repr.inner_map_map ⟨u.1, u.2⟩ ⟨v.1, v.2⟩

private def suNGroupIrrepEuc (N : ℕ) (hN : 2 ≤ N) (lam : Fin N → ℕ)
    (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0) : CompactSU N →* Module.End ℂ (SUNIrrepEuc N lam) where
  toFun U := (suNIrrepToEuc N lam).conj (suNGroupIrrep N hN lam hlam U)
  map_one' := LinearMap.ext fun x => by
    change (suNIrrepToEuc N lam) (suNGroupIrrep N hN lam hlam 1 ((suNIrrepToEuc N lam).symm x)) = x
    rw [map_one, Module.End.one_apply, LinearEquiv.apply_symm_apply]
  map_mul' U V := LinearMap.ext fun x => by
    change (suNIrrepToEuc N lam) (suNGroupIrrep N hN lam hlam (U * V) ((suNIrrepToEuc N lam).symm x)) = _
    rw [map_mul, Module.End.mul_apply]; change _ = (suNIrrepToEuc N lam) (suNGroupIrrep N hN lam hlam U
      ((suNIrrepToEuc N lam).symm ((suNIrrepToEuc N lam) (suNGroupIrrep N hN lam hlam V ((suNIrrepToEuc N lam).symm x)))))
    rw [LinearEquiv.symm_apply_apply]

private lemma suNGroupIrrepEuc_unitary {N : ℕ} (hN : 2 ≤ N) (lam : Fin N → ℕ)
    (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0) (U : CompactSU N) (x y : SUNIrrepEuc N lam) :
    inner ℂ (suNGroupIrrepEuc N hN lam hlam U x) (suNGroupIrrepEuc N hN lam hlam U y) = inner ℂ x y := by
  let e := suNIrrepToEuc N lam
  calc inner ℂ (e (suNGroupIrrep N hN lam hlam U (e.symm x))) (e (suNGroupIrrep N hN lam hlam U (e.symm y)))
      = inner ℂ (suNGroupIrrep N hN lam hlam U (e.symm x)).1 (suNGroupIrrep N hN lam hlam U (e.symm y)).1 := suNIrrepToEuc_inner N lam _ _
    _ = inner ℂ (e.symm x).1 (e.symm y).1 := suNGroupIrrep_unitary hN lam hlam U _ _
    _ = inner ℂ (e (e.symm x)) (e (e.symm y)) := (suNIrrepToEuc_inner N lam _ _).symm
    _ = inner ℂ x y := by rw [e.apply_symm_apply, e.apply_symm_apply]

/-- Every irreducible representation space `SUNIrrepSpace N lam` is nontrivial. -/
lemma suNIrrepSpace_nontrivial {N : ℕ} (hN : 2 ≤ N) (lam : Fin N → ℕ)
    (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0) :
    Nontrivial (SUNIrrepSpace N lam) :=
  ⟨⟨suNIrrepHWVec N lam, 0, (suNIrrepHWVec_isHighestWeightVector hN hlam).ne_zero⟩⟩

private lemma slNRoot_injective_ym2d {N : ℕ} {i₁ j₁ i₂ j₂ : Fin N}
    (h₁ : i₁ ≠ j₁) (h₂ : i₂ ≠ j₂) (heq : slNRoot N i₁ j₁ h₁ = slNRoot N i₂ j₂ h₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have h1 : 1 ≤ N := Nat.pos_of_ne_zero (Nat.ne_zero_of_lt i₁.isLt)
  have hfn (a : Fin N) : (slNRootFun N i₁ j₁) ⟨slNP h1 a a, slNP_diag_mem_cartan h1 a⟩ =
      (slNRootFun N i₂ j₂) ⟨slNP h1 a a, slNP_diag_mem_cartan h1 a⟩ :=
    congrFun (congrArg (fun r : (slNCartanLie N).root => (r.1 : slNCartanLie N → ℂ)) heq) _
  have hev (x y a : Fin N) : (slNRootFun N x y) ⟨slNP h1 a a, slNP_diag_mem_cartan h1 a⟩ =
      (if a = x then (1 : ℂ) else 0) - if a = y then 1 else 0 := by
    simp [slNRootFun, slNP_val, Matrix.single, eq_comm]
  refine ⟨by have h0 := hfn i₁; rw [hev, hev, if_pos rfl, if_neg h₁, sub_zero] at h0
             by_contra hne; rw [if_neg hne] at h0; by_cases h02 : i₁ = j₂ <;> simp [h02] at h0; norm_num at h0,
          by have h0 := hfn j₁; rw [hev, hev, if_neg h₁.symm, if_pos rfl, zero_sub] at h0
             by_contra hne; rw [if_neg hne, sub_zero] at h0; by_cases h01 : j₁ = i₂ <;> simp [h01] at h0; norm_num at h0⟩

private lemma slNRoot_eq_exists_ym2d {N : ℕ} (hN : 2 ≤ N) (α : (slNCartanLie N).root) :
    ∃ (a b : Fin N) (hab : a ≠ b), α = slNRoot N a b hab := by
  by_contra hnot; push Not at hnot
  let U : LieSubmodule ℂ (slNCartanLie N) (SL N) :=
    ⨆ (χ : slNCartanLie N → ℂ) (_ : χ ≠ (α.1 : slNCartanLie N → ℂ)), genWeightSpace (SL N) χ
  have hU : U = ⊤ := eq_top_iff.mpr fun X _ => by
    rw [slN_decomp hN X]
    refine U.add_mem (Submodule.sum_mem U.toSubmodule fun k _ => U.smul_mem _ ?_)
      (Submodule.sum_mem U.toSubmodule fun i _ => Submodule.sum_mem U.toSubmodule fun j _ => ?_)
    · exact LieSubmodule.mem_iSup_of_mem 0 (LieSubmodule.mem_iSup_of_mem
        (fun h => LieSubalgebra.isNonZero_coe_root α (by ext H; exact (congrFun h H).symm))
        ((mem_genWeightSpace _ _ _).mpr fun H => ⟨1, by
          rw [pow_one, LinearMap.sub_apply, LinearMap.smul_apply, Module.End.one_apply,
            LieModule.toEnd_apply_apply, Pi.zero_apply, zero_smul, sub_zero]
          exact congrArg Subtype.val (trivial_lie_zero (slNCartanLie N) (slNCartanLie N) H
            (slNHij N ⟨k.1, by omega⟩ ⟨N - 1, by omega⟩))⟩))
    · by_cases hij : i = j
      · simp [hij]
      · rw [dif_neg hij]; exact U.smul_mem _ (LieSubmodule.mem_iSup_of_mem (slNRoot N i j hij).1
          (LieSubmodule.mem_iSup_of_mem (fun h => hnot i j hij (Subtype.ext (by ext H; exact (congrFun h H).symm)))
            (slN_single_mem_rootSpace hij)))
  have hdisj := LieModule.iSupIndep_genWeightSpace ℂ (slNCartanLie N) (SL N) (α.1 : slNCartanLie N → ℂ)
  change Disjoint (genWeightSpace (SL N) (α.1 : slNCartanLie N → ℂ)) U at hdisj
  rw [hU, disjoint_top] at hdisj; exact α.1.2 hdisj

private lemma weylRho_slN_eq_ym2d {N : ℕ} (hN : 2 ≤ N) :
    weylRho (slNPosBase N hN) = suNWeightFun (suNRho N) := by
  refine (slNPosBase N hN).flip.toWeightBasis.ext fun i => ?_
  rw [RootPairing.Base.toWeightBasis_apply]; obtain ⟨k, _, hk⟩ := Finset.mem_image.mp i.2
  change (IsKilling.rootSystem (slNCartanLie N)).toLinearMap
    (weylRho (slNPosBase N hN)) ((IsKilling.rootSystem (slNCartanLie N)).coroot i.1) = _
  rw [weylRho_pairing_simple (b := slNPosBase N hN) i.2, ← hk]
  change (1 : ℂ) = suNWeightFun (suNRho N) (IsKilling.coroot (slNSimpleRoot N hN k).1)
  rw [slNSimpleRoot, slNRoot_coroot]
  simp only [suNWeightFun, LinearMap.coe_mk, AddHom.coe_mk, slNHij_val_diag, mul_sub, mul_ite,
    mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, suNRho]
  rw [show N - 1 - k.1 = (N - 1 - (k.1 + 1)) + 1 by omega]; push_cast; ring

/-- Exact evaluation of `weylDim (slNPosBase N hN) (suNWeightFun lam)` as `suNWeylDimReal N lam`. -/
theorem weylDim_slN_eq_suNWeylDimReal {N : ℕ} (hN : 2 ≤ N) (lam : Fin N → ℕ) :
    weylDim (slNPosBase N hN) (suNWeightFun lam) = (suNWeylDimReal N lam : ℂ) := by
  unfold weylDim suNWeylDimReal
  rw [← Fintype.prod_prod_type', ← Finset.prod_filter, Complex.ofReal_prod, weylRho_slN_eq_ym2d hN]
  symm
  refine Finset.prod_bij (fun (p : Fin N × Fin N) hp => slNRoot N p.1 p.2 (ne_of_lt (Finset.mem_filter.mp hp).2))
    (fun p hp => mem_posRoots.mpr ((slNPosBase_isPos_iff hN _).mpr (Finset.mem_filter.mp hp).2))
    (fun _ _ _ _ h => Prod.ext (slNRoot_injective_ym2d _ _ h).1 (slNRoot_injective_ym2d _ _ h).2)
    (fun α hα => by
      obtain ⟨i, j, hij, rfl⟩ := slNRoot_eq_exists_ym2d hN α
      exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, (slNPosBase_isPos_iff hN hij).mp (mem_posRoots.mp hα)⟩, rfl⟩)
    (fun p hp => ?_)
  have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
  change (((((lam p.1 : ℝ) - (lam p.2 : ℝ)) + ((p.2.1 : ℝ) - (p.1.1 : ℝ))) /
      ((p.2.1 : ℝ) - (p.1.1 : ℝ)) : ℝ) : ℂ) =
    (suNWeightFun lam + suNWeightFun (suNRho N)) (IsKilling.coroot (slNRoot N p.1 p.2 (ne_of_lt hlt)).1) /
      suNWeightFun (suNRho N) (IsKilling.coroot (slNRoot N p.1 p.2 (ne_of_lt hlt)).1)
  rw [slNRoot_coroot, LinearMap.add_apply]
  have hwt (f : Fin N → ℕ) : suNWeightFun f (slNHij N p.1 p.2) = (f p.1 : ℂ) - (f p.2 : ℂ) := by
    simp only [suNWeightFun, LinearMap.coe_mk, AddHom.coe_mk, slNHij_val_diag, mul_sub, mul_ite,
      mul_one, mul_zero, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [hwt lam, hwt (suNRho N)]
  have hrho : (suNRho N p.1 : ℂ) - (suNRho N p.2 : ℂ) = (p.2.1 : ℂ) - (p.1.1 : ℂ) := by
    unfold suNRho; rw [Nat.cast_sub (by omega : p.1.1 ≤ N - 1), Nat.cast_sub (by omega : p.2.1 ≤ N - 1)]; ring
  rw [hrho]; push_cast; rfl

/-- **All-`N` Weyl Dimension Match for `suNGroupIrrep`:**
for every `N ≥ 2` and every dominant `SU(N)` partition `lam`, the complex vector-space dimension
of `SUNIrrepSpace N lam` equals `suNWeylDimReal N lam`. -/
theorem finrank_suNIrrepSpace_eq_suNWeylDimReal {N : ℕ} (hN : 2 ≤ N) (lam : Fin N → ℕ)
    (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0) :
    (Module.finrank ℂ (SUNIrrepSpace N lam) : ℝ) = suNWeylDimReal N lam := by
  have : LieModule.IsIrreducible ℂ (SL N) (SUNIrrepSpace N lam) := suNIrrepSpace_isIrreducible hN hlam
  have hC := complex_weyl_dimension_formula (slNPosBase N hN) (suNIrrepHWVec_isHighestWeightVector hN hlam)
  rw [weylDim_slN_eq_suNWeylDimReal hN lam] at hC
  exact Complex.ofReal_injective (by simpa using hC)

/-- **Schur Non-Intertwining for Distinct `SU(N)` Dominant Partitions:**
if `lam ≠ mu`, then every `CompactSU N`-equivariant linear map
`SUNIrrepSpace N lam →ₗ[ℂ] SUNIrrepSpace N mu` is zero. -/
theorem suNGroupIrrep_no_intertwiner_of_ne {N : ℕ} (hN : 2 ≤ N) {lam mu : Fin N → ℕ}
    (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0)
    (hmu : Antitone mu ∧ mu ⟨N - 1, by omega⟩ = 0) (hne : lam ≠ mu)
    (T : SUNIrrepSpace N lam →ₗ[ℂ] SUNIrrepSpace N mu)
    (hT : ∀ U : CompactSU N,
      T.comp (suNGroupIrrep N hN lam hlam U) = (suNGroupIrrep N hN mu hmu U).comp T) :
    T = 0 := by
  let e₁ := suNIrrepToEuc N lam; let e₂ := suNIrrepToEuc N mu
  let T' : SUNIrrepEuc N lam →ₗ[ℂ] SUNIrrepEuc N mu := e₂.toLinearMap.comp (T.comp e₁.symm.toLinearMap)
  have hschur_euc {ν : Fin N → ℕ} (hν : Antitone ν ∧ ν ⟨N - 1, by omega⟩ = 0)
      (P : Module.End ℂ (SUNIrrepEuc N ν))
      (hP : ∀ U, P.comp (suNGroupIrrepEuc N hN ν hν U) = (suNGroupIrrepEuc N hN ν hν U).comp P) :
      ∃ c : ℂ, P = c • LinearMap.id := by
    let e := suNIrrepToEuc N ν
    obtain ⟨c, hc⟩ := suNGroupIrrep_schur hN ν hν (e.symm.conj P) fun U => LinearMap.ext fun v => by
      have h := LinearMap.congr_fun (hP U) (e v)
      change e.symm (P (e (suNGroupIrrep N hN ν hν U v))) = suNGroupIrrep N hN ν hν U (e.symm (P (e v)))
      change P (e (suNGroupIrrep N hN ν hν U (e.symm (e v)))) = e (suNGroupIrrep N hN ν hν U (e.symm (P (e v)))) at h
      rw [e.symm_apply_apply] at h; rw [h, e.symm_apply_apply]
    exact ⟨c, LinearMap.ext fun x => by
      have h := congrArg e (LinearMap.congr_fun hc (e.symm x))
      change e (e.symm (P (e (e.symm x)))) = e (c • e.symm x) at h
      simpa [map_smul] using h⟩
  have hT' : ∀ U, T'.comp (suNGroupIrrepEuc N hN lam hlam U) = (suNGroupIrrepEuc N hN mu hmu U).comp T' := fun U =>
    LinearMap.ext fun x => by
      change e₂ (T (e₁.symm (e₁ (suNGroupIrrep N hN lam hlam U (e₁.symm x))))) =
        e₂ (suNGroupIrrep N hN mu hmu U (e₂.symm (e₂ (T (e₁.symm x)))))
      rw [e₁.symm_apply_apply, e₂.symm_apply_apply]
      exact congrArg e₂ (LinearMap.congr_fun (hT U) (e₁.symm x))
  have hdic := unitary_intertwiner_zero_or_trace_eq
    (suNGroupIrrepEuc N hN lam hlam) (suNGroupIrrepEuc N hN mu hmu)
    (suNGroupIrrepEuc_unitary hN lam hlam) (suNGroupIrrepEuc_unitary hN mu hmu)
    (hschur_euc hlam) (hschur_euc hmu) (e₁ (suNIrrepHWVec N lam))
    (fun h0 => (suNIrrepHWVec_isHighestWeightVector hN hlam).ne_zero (e₁.injective (by simpa using h0))) T' hT'
  rcases hdic with hT'0 | htr
  · exact LinearMap.ext fun v => e₂.injective (by simpa [T'] using LinearMap.congr_fun hT'0 (e₁ v))
  · exfalso
    have htr_eq (U : CompactSU N) :
        LinearMap.trace ℂ (SUNIrrepSpace N mu) (suNGroupIrrep N hN mu hmu U) =
          LinearMap.trace ℂ (SUNIrrepSpace N lam) (suNGroupIrrep N hN lam hlam U) := by
      have h1 := LinearMap.trace_conj' (suNGroupIrrep N hN lam hlam U) e₁
      have h2 := LinearMap.trace_conj' (suNGroupIrrep N hN mu hmu U) e₂
      exact h2.symm.trans ((htr U).trans h1)
    have h0 := compactSUN_haar_irrep_char_orthogonality hN lam mu hlam hmu
    have h1 := compactSUN_haar_irrep_char_orthogonality hN lam lam hlam hlam
    rw [if_neg hne] at h0; rw [if_pos rfl] at h1; simp_rw [htr_eq] at h0
    exact one_ne_zero (h1.symm.trans h0)

/-- Exact Weyl dimension of the adjoint representation: `suNWeylDimReal N (adjPart N) = N² - 1`. -/
theorem suNWeylDimReal_adj {N : ℕ} (hN : 2 ≤ N) :
    suNWeylDimReal N (adjPart N) = (N : ℝ) ^ 2 - 1 := by
  have hprod_succ : ∀ m : ℕ, ∏ r ∈ Finset.range m, ((r : ℝ) + 2) / ((r : ℝ) + 1) = (m : ℝ) + 1 := fun m => by
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.prod_range_succ, ih, Nat.cast_succ]; field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]; ring
  let i₀ : Fin N := ⟨0, by omega⟩; let iL : Fin N := ⟨N - 1, by omega⟩
  have hNm1 : (N : ℝ) - 1 ≠ 0 := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hcastL : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
  have hrow0 : (∏ j : Fin N, if i₀ < j then
      (((adjPart N i₀ : ℝ) - (adjPart N j : ℝ)) + ((j.1 : ℝ) - (i₀.1 : ℝ))) / ((j.1 : ℝ) - (i₀.1 : ℝ)) else 1) =
      (N : ℝ) + 1 := by
    rw [← Finset.prod_filter, ← Finset.mul_prod_erase _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ iL, show (0 : ℕ) < N - 1 by omega⟩)]
    have h0L : (((adjPart N i₀ : ℝ) - (adjPart N iL : ℝ)) + ((iL.1 : ℝ) - (i₀.1 : ℝ))) / ((iL.1 : ℝ) - (i₀.1 : ℝ)) =
        ((N : ℝ) + 1) / ((N : ℝ) - 1) := by
      simp only [adjPart, i₀, iL, show N - 1 ≠ 0 by omega, ↓reduceIte, lt_irrefl, Nat.cast_ofNat, Nat.cast_zero, hcastL]; ring
    have hrest : (∏ j ∈ (Finset.univ.filter (fun j : Fin N => i₀ < j)).erase iL,
        (((adjPart N i₀ : ℝ) - (adjPart N j : ℝ)) + ((j.1 : ℝ) - (i₀.1 : ℝ))) / ((j.1 : ℝ) - (i₀.1 : ℝ))) =
        (N : ℝ) - 1 := by
      rw [show (∏ j ∈ (Finset.univ.filter (fun j : Fin N => i₀ < j)).erase iL,
          (((adjPart N i₀ : ℝ) - (adjPart N j : ℝ)) + ((j.1 : ℝ) - (i₀.1 : ℝ))) / ((j.1 : ℝ) - (i₀.1 : ℝ))) =
          ∏ r ∈ Finset.range (N - 2), ((r : ℝ) + 2) / ((r : ℝ) + 1) from
        Finset.prod_bij (fun (j : Fin N) _ => j.1 - 1)
          (fun j hj => Finset.mem_range.mpr (by
            have hne : j.1 ≠ N - 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext (by simpa [iL] using h))
            have hlt : 0 < j.1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2; have := j.isLt; omega))
          (fun j₁ h₁ j₂ h₂ heq => Fin.ext (by
            have hlt₁ : 0 < j₁.1 := (Finset.mem_filter.mp (Finset.mem_erase.mp h₁).2).2
            have hlt₂ : 0 < j₂.1 := (Finset.mem_filter.mp (Finset.mem_erase.mp h₂).2).2; omega))
          (fun r hr => ⟨⟨r + 1, by have := Finset.mem_range.mp hr; omega⟩,
            Finset.mem_erase.mpr ⟨fun h => by have hv := congrArg Fin.val h; have := Finset.mem_range.mp hr; dsimp [iL] at hv; omega,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (0 : ℕ) < r + 1 by omega⟩⟩, rfl⟩)
          (fun j hj => by
            have hne : j.1 ≠ N - 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext (by simpa [iL] using h))
            have hlt : 0 < j.1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2; have := j.isLt
            have hjcast : ((j.1 - 1 : ℕ) : ℝ) = (j.1 : ℝ) - 1 := by rw [Nat.cast_sub (by omega : 1 ≤ j.1), Nat.cast_one]
            simp only [adjPart, i₀, show j.1 ≠ 0 by omega, show j.1 < N - 1 by omega, ↓reduceIte,
              Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero, hjcast]; ring),
        hprod_succ (N - 2), Nat.cast_sub hN, Nat.cast_ofNat]; ring
    rw [h0L, hrest]; field_simp [hNm1]
  unfold suNWeylDimReal; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), hrow0]
  have hother : (∏ i ∈ Finset.univ.erase i₀, ∏ j : Fin N,
      if i < j then (((adjPart N i : ℝ) - (adjPart N j : ℝ)) + ((j.1 : ℝ) - (i.1 : ℝ))) / ((j.1 : ℝ) - (i.1 : ℝ)) else 1) =
      (N : ℝ) - 1 := by
    rw [← Finset.prod_subset (s₁ := Finset.univ.filter (fun i : Fin N => i₀ < i ∧ i < iL)) (s₂ := Finset.univ.erase i₀)
      (fun i hi => Finset.mem_erase.mpr ⟨ne_of_gt (Finset.mem_filter.mp hi).2.1, Finset.mem_univ i⟩)]
    · rw [show (∏ i ∈ Finset.univ.filter (fun i : Fin N => i₀ < i ∧ i < iL), ∏ j : Fin N,
          if i < j then (((adjPart N i : ℝ) - (adjPart N j : ℝ)) + ((j.1 : ℝ) - (i.1 : ℝ))) / ((j.1 : ℝ) - (i.1 : ℝ)) else 1) =
          ∏ r ∈ Finset.range (N - 2), ((r : ℝ) + 2) / ((r : ℝ) + 1) from
        Finset.prod_bij (fun (i : Fin N) _ => N - 2 - i.1)
          (fun i hi => Finset.mem_range.mpr (by
            have h1 : 0 < i.1 := (Finset.mem_filter.mp hi).2.1; have h2 : i.1 < N - 1 := (Finset.mem_filter.mp hi).2.2; omega))
          (fun i₁ h₁ i₂ h₂ heq => Fin.ext (by
            have a2 : i₁.1 < N - 1 := (Finset.mem_filter.mp h₁).2.2; have b2 : i₂.1 < N - 1 := (Finset.mem_filter.mp h₂).2.2; omega))
          (fun r hr => ⟨⟨N - 2 - r, by have := Finset.mem_range.mp hr; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, show (0 : ℕ) < N - 2 - r by have := Finset.mem_range.mp hr; omega,
              show N - 2 - r < N - 1 by have := Finset.mem_range.mp hr; omega⟩,
            by have := Finset.mem_range.mp hr; dsimp; omega⟩)
          (fun i hi => by
            have h1 : 0 < i.1 := (Finset.mem_filter.mp hi).2.1; have h2 : i.1 < N - 1 := (Finset.mem_filter.mp hi).2.2
            rw [Finset.prod_eq_single iL (fun j _ hjL => by
              split_ifs with hij
              · have hjne : j.1 ≠ N - 1 := fun he => hjL (Fin.ext (by simpa [iL] using he)); have := j.isLt
                have hne : (j.1 : ℝ) - (i.1 : ℝ) ≠ 0 := ne_of_gt (sub_pos.mpr (Nat.cast_lt.mpr hij))
                simp [adjPart, show i.1 ≠ 0 by omega, show j.1 ≠ 0 by omega, h2, show j.1 < N - 1 by omega, div_self hne]
              · rfl) (fun habs => absurd (Finset.mem_univ iL) habs), if_pos (Finset.mem_filter.mp hi).2.2]
            have hcast1 : ((N - 2 - i.1 : ℕ) : ℝ) = (N : ℝ) - 2 - (i.1 : ℝ) := by
              rw [show N - 2 - i.1 = N - (i.1 + 2) by omega, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_ofNat]; ring
            simp only [adjPart, iL, show i.1 ≠ 0 by omega, h2, show N - 1 ≠ 0 by omega, ↓reduceIte, lt_irrefl,
              Nat.cast_one, Nat.cast_zero, hcast1, hcastL]; ring),
        hprod_succ (N - 2), Nat.cast_sub hN, Nat.cast_ofNat]; ring
    · intro i hi hnot
      have hi_eqL : i = iL := by
        have hi_gt0 : i₀ < i := lt_of_le_of_ne (Fin.le_def.mpr (Nat.zero_le _)) (Finset.mem_erase.mp hi).1.symm
        have hnot_lt : ¬(i.1 < N - 1) := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi_gt0, h⟩)
        exact Fin.ext (by have := i.isLt; dsimp [iL]; omega)
      subst hi_eqL
      exact Finset.prod_eq_one fun j _ => if_neg (by show ¬(N - 1 < j.1); have := j.isLt; omega)
  rw [hother]; ring

/-! ### 2. All-`N` Compact-Group 2D `SU(N)` Yang–Mills System (`suNYM2DSystem`) -/

/-- First-principles `CompactYM2DSystem (CompactSU N) (SUNDomPart N)` instance for every `N ≥ 2`,
built directly from Mathlib's bi-invariant Haar measure `suNHaarMeasure N`, the irreducible unitary
representations `suNGroupIrrep`, and the exact quadratic Casimir `suNCasimir`. -/
def suNYM2DSystem (N : ℕ) (hN : 2 ≤ N) : CompactYM2DSystem (CompactSU N) (SUNDomPart N) where
  μ := suNHaarMeasure N; μ_prob := inferInstance; μ_left := inferInstance; μ_right := inferInstance
  char lam U := LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (suNGroupIrrep N hN lam.val (lam.dom hN) U)
  dim lam := Module.finrank ℂ (SUNIrrepSpace N lam.val)
  casimir lam := suNCasimir N lam.val
  dim_pos lam := by have _ := suNIrrepSpace_nontrivial hN lam.val (lam.dom hN); exact Module.finrank_pos_iff.mpr inferInstance
  casimir_nonneg lam := suNCasimir_nonneg hN lam
  char_cont lam := continuous_suNGroupIrrep_char N hN lam.val (lam.dom hN)
  char_conj lam U V := rep_char_conj (suNGroupIrrep N hN lam.val (lam.dom hN)) U V
  char_one lam := by simp [map_one]
  char_norm_le lam U := by
    rw [← LinearMap.trace_conj' (suNGroupIrrep N hN lam.val (lam.dom hN) U) (suNIrrepToEuc N lam.val),
      (suNIrrepToEuc N lam.val).finrank_eq]
    exact norm_unitary_rep_char_le (suNGroupIrrepEuc N hN lam.val (lam.dom hN)) (suNGroupIrrepEuc_unitary hN lam.val (lam.dom hN)) U
  char_inv lam U := by
    rw [← LinearMap.trace_conj' (suNGroupIrrep N hN lam.val (lam.dom hN) U⁻¹) (suNIrrepToEuc N lam.val),
      ← LinearMap.trace_conj' (suNGroupIrrep N hN lam.val (lam.dom hN) U) (suNIrrepToEuc N lam.val)]
    exact unitary_rep_char_inv (suNGroupIrrepEuc N hN lam.val (lam.dom hN)) (suNGroupIrrepEuc_unitary hN lam.val (lam.dom hN)) U
  char_conj_avg lam B C := by
    have _ := suNIrrepSpace_nontrivial hN lam.val (lam.dom hN)
    exact compact_rep_char_conj_mul (suNHaarMeasure N) (suNGroupIrrep N hN lam.val (lam.dom hN))
      (continuous_suNGroupIrrep_clm N hN lam.val (lam.dom hN)) (suNGroupIrrep_schur hN lam.val (lam.dom hN)) B C
  char_conv lam nu U := by
    by_cases h : lam = nu
    · subst h; rw [if_pos rfl]; have _ := suNIrrepSpace_nontrivial hN lam.val (lam.dom hN)
      exact compact_rep_char_conv_self (suNHaarMeasure N) (suNGroupIrrep N hN lam.val (lam.dom hN))
        (continuous_suNGroupIrrep_clm N hN lam.val (lam.dom hN)) (suNGroupIrrep_schur hN lam.val (lam.dom hN)) U
    · rw [if_neg h]
      exact compact_rep_char_conv_ne (suNHaarMeasure N) (suNGroupIrrep N hN lam.val (lam.dom hN))
        (continuous_suNGroupIrrep_clm N hN lam.val (lam.dom hN)) (suNGroupIrrep N hN nu.val (nu.dom hN))
        (continuous_suNGroupIrrep_clm N hN nu.val (nu.dom hN))
        (suNGroupIrrep_no_intertwiner_of_ne hN (lam.dom hN) (nu.dom hN) (fun hval => h (SUNDomPart.ext hval))) U
  heat_summable t ht := by
    refine (summable_suN_migdalWitten hN 0 ht).congr fun lam => ?_
    simp only [suNMigdalWittenTerm, finrank_suNIrrepSpace_eq_suNWeylDimReal hN lam.val (lam.dom hN)]; norm_num

lemma suNYM2DSystem_dim_cast {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) :
    ((suNYM2DSystem N hN).dim lam : ℝ) = suNWeylDimReal N lam.val :=
  finrank_suNIrrepSpace_eq_suNWeylDimReal hN lam.val (lam.dom hN)

lemma suNYM2DSystem_char_fund {N : ℕ} (hN : 2 ≤ N) (U : CompactSU N) :
    (suNYM2DSystem N hN).char (fundDomPart hN) U = U.1.trace := by
  change LinearMap.trace ℂ _ (suNGroupIrrep N hN (fundPart N) _ U) = U.1.trace
  rw [← suNSchurClassFn_eq_irrep_char hN (fundPart N) ((fundDomPart hN).dom hN) U]
  exact suNSchurClassFn_fund hN U

/-! ### 3. Exact All-`N` Continuum 2D `SU(N)` Yang–Mills & 2D TQFT Theorems -/

/-- Exact all-`N` heat-kernel semigroup law `K_{t₁} * K_{t₂} = K_{t₁ + t₂}` on `CompactSU N`. -/
theorem suN_heatKernel_semigroup {N : ℕ} (hN : 2 ≤ N) {t₁ t₂ : ℝ} (ht₁ : 0 < t₁) (ht₂ : 0 < t₂) (U : CompactSU N) :
    convG (suNHaarMeasure N) (heatKernelG (suNYM2DSystem N hN) t₁) (heatKernelG (suNYM2DSystem N hN) t₂) U =
      heatKernelG (suNYM2DSystem N hN) (t₁ + t₂) U :=
  convG_heatKernelG (suNYM2DSystem N hN) ht₁ ht₂ U

/-- Exact all-`N` Migdal–Witten formula from `4g`-gon Haar handle-gluing on `CompactSU N`. -/
theorem suN_migdalWittenZ_eq_continuum {N : ℕ} (hN : 2 ≤ N) (g : ℕ) {A : ℝ} (hA : 0 < A) :
    migdalWittenZ (suNYM2DSystem N hN) g A = (suNMigdalWittenZ N g A : ℂ) := by
  have h1 := hasSum_migdalWittenZ (suNYM2DSystem N hN) g hA
  have h2 := (summable_suN_migdalWitten hN g hA).hasSum.map Complex.ofRealCLM Complex.continuous_ofReal
  refine h1.unique (h2.congr_fun fun lam => ?_); symm
  change (((suNWeylDimReal N lam.val) ^ (2 - 2 * (g : ℤ)) * Real.exp (-A * suNCasimir N lam.val) : ℝ) : ℂ) = _
  rw [← suNYM2DSystem_dim_cast hN lam]
  simp only [Complex.ofReal_mul, Complex.ofReal_zpow, Complex.ofReal_natCast, suNYM2DSystem]

/-- Exact all-`N` subdivision / triangulation invariance on `Σ_g`. -/
theorem suN_migdalWittenZ_subdivision_invariant {N : ℕ} (hN : 2 ≤ N) (g : ℕ)
    {t₀ : ℝ} {ts : List ℝ} (ht₀ : 0 < t₀) (hts : ∀ t ∈ ts, 0 < t) :
    iterHandleIntegralG (suNHaarMeasure N) g
      (convListG (suNHaarMeasure N) (heatKernelG (suNYM2DSystem N hN) t₀) (ts.map (heatKernelG (suNYM2DSystem N hN)))) =
    (suNMigdalWittenZ N g (t₀ + ts.sum) : ℂ) :=
  (migdalWittenZ_subdivision_invariant (suNYM2DSystem N hN) g ht₀ hts).trans
    (suN_migdalWittenZ_eq_continuum hN g (by linarith [List.sum_nonneg fun t ht => (hts t ht).le]))

/-- Exact all-`N` Atiyah–Segal 2D TQFT gluing for `SU(N)` (cylinder, disk, pants, `S²`, `T²`, `Σ₂`). -/
theorem suN_atiyah_segal_tqft_gluing {N : ℕ} (hN : 2 ≤ N) {A₁ A₂ : ℝ} (hA₁ : 0 < A₁) (hA₂ : 0 < A₂) (U V : CompactSU N) :
    let S := suNYM2DSystem N hN
    (∫ W : CompactSU N, cylAmp S A₁ U W * cylAmp S A₂ W V ∂(suNHaarMeasure N) = cylAmp S (A₁ + A₂) U V) ∧
    (∫ W : CompactSU N, cylAmp S A₁ U W * diskAmp S A₂ W ∂(suNHaarMeasure N) = diskAmp S (A₁ + A₂) U) ∧
    (∫ W : CompactSU N, diskAmp S A₁ W * diskAmp S A₂ W⁻¹ ∂(suNHaarMeasure N) = (suNMigdalWittenZ N 0 (A₁ + A₂) : ℂ)) ∧
    (∫ W : CompactSU N, cylAmp S A₁ W W ∂(suNHaarMeasure N) = (suNMigdalWittenZ N 1 A₁ : ℂ)) ∧
    (∫ W : CompactSU N, pantsAmp S A₁ U V⁻¹ W * diskAmp S A₂ W⁻¹ ∂(suNHaarMeasure N) = cylAmp S (A₁ + A₂) U V) ∧
    (∫ W₁ : CompactSU N, (∫ W₂ : CompactSU N, (∫ W₃ : CompactSU N,
        pantsAmp S A₁ W₁ W₂ W₃ * pantsAmp S A₂ W₁⁻¹ W₂⁻¹ W₃⁻¹ ∂(suNHaarMeasure N))
        ∂(suNHaarMeasure N)) ∂(suNHaarMeasure N) = (suNMigdalWittenZ N 2 (A₁ + A₂) : ℂ)) :=
  ⟨cylAmp_glue_cylAmp (suNYM2DSystem N hN) hA₁ hA₂ U V, cylAmp_glue_diskAmp (suNYM2DSystem N hN) hA₁ hA₂ U,
   (diskAmp_glue_diskAmp (suNYM2DSystem N hN) hA₁ hA₂).trans (suN_migdalWittenZ_eq_continuum hN 0 (add_pos hA₁ hA₂)),
   (cylAmp_trace_torus (suNYM2DSystem N hN) hA₁).trans (suN_migdalWittenZ_eq_continuum hN 1 hA₁),
   pantsAmp_glue_diskAmp (suNYM2DSystem N hN) hA₁ hA₂ U V,
   (pantsAmp_glue_pantsAmp_genus2 (suNYM2DSystem N hN) hA₁ hA₂).trans (suN_migdalWittenZ_eq_continuum hN 2 (add_pos hA₁ hA₂))⟩

/-- Exact all-`N` continuum simple Wilson loop area law on `ℝ²`: `∫ K_A(U) star(χ_lam(U)) = d_lam exp(-A C₂(lam))`. -/
theorem suN_wilsonLoop_area_law {N : ℕ} (hN : 2 ≤ N) {A : ℝ} (hA : 0 < A) (lam : SUNDomPart N) :
    ∫ U : CompactSU N, heatKernelG (suNYM2DSystem N hN) A U * star ((suNYM2DSystem N hN).char lam U) ∂(suNHaarMeasure N) =
      (suNWeylDimReal N lam.val : ℂ) * (Real.exp (-A * suNCasimir N lam.val) : ℂ) := by
  let S := suNYM2DSystem N hN
  have ha : Summable fun l : SUNDomPart N => ‖(S.dim l : ℂ) * (Real.exp (-A * S.casimir l) : ℂ)‖ * (S.dim l : ℝ) :=
    (S.heat_summable A hA).congr fun l => by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]; ring
  have hb : Summable fun m : SUNDomPart N => ‖(if m = lam then (1 : ℂ) else 0)‖ * (S.dim m : ℝ) :=
    summable_of_ne_finset_zero (s := {lam}) fun m hm => by simp [Finset.mem_singleton.not.mp hm]
  have hglue := hasSum_integral_char_star_glue S ha hb (fun W => hasSum_heatKernelG S hA W)
    (fun W => (hasSum_ite_eq lam (star (S.char lam W))).congr_fun fun m => by by_cases hm : m = lam <;> simp [hm])
  have heval : ∫ U : CompactSU N, heatKernelG S A U * star (S.char lam U) ∂S.μ =
      (S.dim lam : ℂ) * (Real.exp (-A * S.casimir lam) : ℂ) :=
    (hglue.congr_fun fun l => by by_cases hl : l = lam <;> simp [hl]).unique (hasSum_ite_eq lam _)
  change ∫ U : CompactSU N, heatKernelG S A U * star (S.char lam U) ∂S.μ = _
  rw [heval, ← Complex.ofReal_natCast, suNYM2DSystem_dim_cast hN lam]; rfl

/-- Exact all-`N` fundamental Wilson loop area law: `N exp(-A (N² - 1) / (2 N))`. -/
theorem suN_wilsonLoop_fund {N : ℕ} (hN : 2 ≤ N) {A : ℝ} (hA : 0 < A) :
    ∫ U : CompactSU N, heatKernelG (suNYM2DSystem N hN) A U * star ((suNYM2DSystem N hN).char (fundDomPart hN) U) ∂(suNHaarMeasure N) =
      (N : ℂ) * (Real.exp (-A * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)))) : ℂ) := by
  rw [suN_wilsonLoop_area_law hN hA (fundDomPart hN)]
  change (suNWeylDimReal N (fundPart N) : ℂ) * (Real.exp (-A * suNCasimir N (fundPart N)) : ℂ) = _
  rw [suNWeylDimReal_fund hN, suNCasimir_fund hN, Complex.ofReal_natCast]

/-- Exact all-`N` fundamental Wilson loop area law written directly against `star (Tr U)`. -/
theorem suN_wilsonLoop_fund_trace {N : ℕ} (hN : 2 ≤ N) {A : ℝ} (hA : 0 < A) :
    ∫ U : CompactSU N, heatKernelG (suNYM2DSystem N hN) A U * star U.1.trace ∂(suNHaarMeasure N) =
      (N : ℂ) * (Real.exp (-A * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)))) : ℂ) := by
  simpa only [suNYM2DSystem_char_fund hN] using suN_wilsonLoop_fund hN hA

/-- Exact all-`N` adjoint Wilson loop area law: `(N² - 1) exp(-A N)`. -/
theorem suN_wilsonLoop_adj {N : ℕ} (hN : 2 ≤ N) {A : ℝ} (hA : 0 < A) :
    ∫ U : CompactSU N, heatKernelG (suNYM2DSystem N hN) A U * star ((suNYM2DSystem N hN).char (adjDomPart hN) U) ∂(suNHaarMeasure N) =
      (((N : ℝ) ^ 2 - 1 : ℝ) : ℂ) * (Real.exp (-A * (N : ℝ)) : ℂ) := by
  rw [suN_wilsonLoop_area_law hN hA (adjDomPart hN)]
  change (suNWeylDimReal N (adjPart N) : ℂ) * (Real.exp (-A * suNCasimir N (adjPart N)) : ℂ) = _
  rw [suNWeylDimReal_adj hN, suNCasimir_adj hN]

/-! ### 4. Concrete `N = 2` and `N = 3` Non-Vacuity Checks and Master Theorem -/

/-- Concrete `N = 2` (`SU(2)`) and `N = 3` (`SU(3)`) non-vacuity checks: Migdal–Witten partition
functions (including agreement with `heatKernelPartition` at `N = 2`), representation dimensions
`(2, 3)` and `(3, 8)`, and exact fundamental and adjoint Wilson loop area laws. -/
theorem suN_ym2d_sanity_2_3 (g : ℕ) {A : ℝ} (hA : 0 < A) :
    let S₂ := suNYM2DSystem 2 (by norm_num)
    let S₃ := suNYM2DSystem 3 (by norm_num)
    (migdalWittenZ S₂ g A = (heatKernelPartition g A : ℂ)) ∧
    (S₂.dim (fundDomPart (by norm_num)) = 2) ∧ (S₂.dim (adjDomPart (by norm_num)) = 3) ∧
    (∫ U : CompactSU 2, heatKernelG S₂ A U * star U.1.trace ∂(suNHaarMeasure 2) =
      (2 : ℂ) * (Real.exp (-A * (3 / 4 : ℝ)) : ℂ)) ∧
    (∫ U : CompactSU 2, heatKernelG S₂ A U * star (S₂.char (adjDomPart (by norm_num)) U) ∂(suNHaarMeasure 2) =
      (3 : ℂ) * (Real.exp (-A * 2) : ℂ)) ∧
    (migdalWittenZ S₃ g A = (suNMigdalWittenZ 3 g A : ℂ)) ∧
    (S₃.dim (fundDomPart (by norm_num)) = 3) ∧ (S₃.dim (adjDomPart (by norm_num)) = 8) ∧
    (∫ U : CompactSU 3, heatKernelG S₃ A U * star U.1.trace ∂(suNHaarMeasure 3) =
      (3 : ℂ) * (Real.exp (-A * (4 / 3 : ℝ)) : ℂ)) ∧
    (∫ U : CompactSU 3, heatKernelG S₃ A U * star (S₃.char (adjDomPart (by norm_num)) U) ∂(suNHaarMeasure 3) =
      (8 : ℂ) * (Real.exp (-A * 3) : ℂ)) := by
  have hdim_eq {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) (k : ℕ) (hk : suNWeylDimReal N lam.val = (k : ℝ)) :
      (suNYM2DSystem N hN).dim lam = k :=
    Nat.cast_injective (R := ℝ) ((suNYM2DSystem_dim_cast hN lam).trans hk)
  refine ⟨by rw [suN_migdalWittenZ_eq_continuum (by norm_num) g hA, suNMigdalWittenZ_two_eq_heatKernelPartition g hA],
    hdim_eq (by norm_num) _ 2 (by change suNWeylDimReal 2 (fundPart 2) = 2; rw [suNWeylDimReal_fund (by norm_num)]; norm_num),
    hdim_eq (by norm_num) _ 3 (by change suNWeylDimReal 2 (adjPart 2) = 3; rw [suNWeylDimReal_adj (by norm_num)]; norm_num),
    by rw [suN_wilsonLoop_fund_trace (by norm_num) hA]; norm_num,
    by rw [suN_wilsonLoop_adj (by norm_num) hA]; norm_num,
    suN_migdalWittenZ_eq_continuum (by norm_num) g hA,
    hdim_eq (by norm_num) _ 3 (by change suNWeylDimReal 3 (fundPart 3) = 3; rw [suNWeylDimReal_fund (by norm_num)]; norm_num),
    hdim_eq (by norm_num) _ 8 (by change suNWeylDimReal 3 (adjPart 3) = 8; rw [suNWeylDimReal_adj (by norm_num)]; norm_num),
    by rw [suN_wilsonLoop_fund_trace (by norm_num) hA]; norm_num,
    by rw [suN_wilsonLoop_adj (by norm_num) hA]; norm_num⟩

/-- **Master Theorem for All-`N` First-Principles Continuum 2D `SU(N)` Yang–Mills Theory:**
bundles the Weyl dimension match on `suNYM2DSystem N hN`, the exact heat-kernel semigroup law,
the exact `4g`-gon Haar handle-gluing Migdal–Witten formula, finite-subdivision invariance on
`Σ_g`, Atiyah–Segal 2D TQFT gluing (`S²`, `T²`, `Σ₂`), and the exact continuum simple Wilson loop
area law (general, fundamental, and adjoint) for every `N ≥ 2`. -/
theorem yang_mills_2d_suN_haar_migdal_witten_master {N : ℕ} (hN : 2 ≤ N) :
    let S := suNYM2DSystem N hN
    (∀ lam : SUNDomPart N, (S.dim lam : ℝ) = suNWeylDimReal N lam.val) ∧
    (∀ {t₁ t₂ : ℝ}, 0 < t₁ → 0 < t₂ → ∀ U : CompactSU N,
      convG (suNHaarMeasure N) (heatKernelG S t₁) (heatKernelG S t₂) U = heatKernelG S (t₁ + t₂) U) ∧
    (∀ (g : ℕ) {A : ℝ}, 0 < A → migdalWittenZ S g A = (suNMigdalWittenZ N g A : ℂ)) ∧
    (∀ (g : ℕ) {t₀ : ℝ} {ts : List ℝ}, 0 < t₀ → (∀ t ∈ ts, 0 < t) →
      iterHandleIntegralG (suNHaarMeasure N) g
        (convListG (suNHaarMeasure N) (heatKernelG S t₀) (ts.map (heatKernelG S))) =
      (suNMigdalWittenZ N g (t₀ + ts.sum) : ℂ)) ∧
    (∀ {A₁ A₂ : ℝ}, 0 < A₁ → 0 < A₂ → ∀ U V : CompactSU N,
      (∫ W : CompactSU N, cylAmp S A₁ U W * cylAmp S A₂ W V ∂(suNHaarMeasure N) = cylAmp S (A₁ + A₂) U V) ∧
      (∫ W : CompactSU N, diskAmp S A₁ W * diskAmp S A₂ W⁻¹ ∂(suNHaarMeasure N) = (suNMigdalWittenZ N 0 (A₁ + A₂) : ℂ)) ∧
      (∫ W : CompactSU N, cylAmp S A₁ W W ∂(suNHaarMeasure N) = (suNMigdalWittenZ N 1 A₁ : ℂ)) ∧
      (∫ W₁ : CompactSU N, (∫ W₂ : CompactSU N, (∫ W₃ : CompactSU N,
          pantsAmp S A₁ W₁ W₂ W₃ * pantsAmp S A₂ W₁⁻¹ W₂⁻¹ W₃⁻¹ ∂(suNHaarMeasure N))
          ∂(suNHaarMeasure N)) ∂(suNHaarMeasure N) = (suNMigdalWittenZ N 2 (A₁ + A₂) : ℂ))) ∧
    (∀ {A : ℝ}, 0 < A →
      (∀ lam : SUNDomPart N,
        ∫ U : CompactSU N, heatKernelG S A U * star (S.char lam U) ∂(suNHaarMeasure N) =
          (suNWeylDimReal N lam.val : ℂ) * (Real.exp (-A * suNCasimir N lam.val) : ℂ)) ∧
      (∫ U : CompactSU N, heatKernelG S A U * star U.1.trace ∂(suNHaarMeasure N) =
        (N : ℂ) * (Real.exp (-A * (((N : ℝ) ^ 2 - 1) / (2 * (N : ℝ)))) : ℂ)) ∧
      (∫ U : CompactSU N, heatKernelG S A U * star (S.char (adjDomPart hN) U) ∂(suNHaarMeasure N) =
        (((N : ℝ) ^ 2 - 1 : ℝ) : ℂ) * (Real.exp (-A * (N : ℝ)) : ℂ))) :=
  ⟨fun lam => suNYM2DSystem_dim_cast hN lam,
   fun ht₁ ht₂ U => suN_heatKernel_semigroup hN ht₁ ht₂ U,
   fun g _ hA => suN_migdalWittenZ_eq_continuum hN g hA,
   fun g _ _ ht₀ hts => suN_migdalWittenZ_subdivision_invariant hN g ht₀ hts,
   fun hA₁ hA₂ U V =>
     let h := suN_atiyah_segal_tqft_gluing hN hA₁ hA₂ U V
     ⟨h.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.2⟩,
   fun hA => ⟨fun lam => suN_wilsonLoop_area_law hN hA lam,
     suN_wilsonLoop_fund_trace hN hA, suN_wilsonLoop_adj hN hA⟩⟩

end
end EverythingIsALie.YangMills2D.SUN
