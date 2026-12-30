/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.ZeroSL2CComplementaryAction

/-!
# Full `SL(2, ℂ)` Complementary Series (`0 < σ < 1`): Unitarity & Strong Continuity

Constructs the genuine complementary-series unitary representations `sl2cComplementarySeriesRep σ hσ0 hσ1`
of `SL(2, ℂ)` on the Riesz-kernel Hilbert space `SL2CComplementaryHilb σ = L²(ℂ, c_σ |ξ|^{-2σ} dξ)`
for all `0 < σ < 1`, together with:
1. Exact unitarity and group homomorphism via dense extension of `compActSchwartz σ A`.
2. Full strong continuity on `SL(2, ℂ)` (`sl2cComplementarySeriesRep_strongly_continuous`).
3. Induced zero-momentum `PoincareCover` representation `wignerZeroComplementarySeriesRep σ hσ0 hσ1`
   with strong continuity.

Topological irreducibility is proved in `ZeroSL2CComplementary`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix MeasureTheory SchwartzMap FourierTransform
open scoped Matrix InnerProductSpace RealInnerProductSpace ENNReal Topology FourierTransform Classical
noncomputable section

private lemma vanishesNear_zero (S : Set ℂ) : VanishesNear S (0 : 𝓢(ℂ, ℂ)) :=
  fun _ _ => ⟨Set.univ, Filter.univ_mem, fun _ _ => rfl⟩

private lemma vanishesNear_add {S : Set ℂ} {f g : 𝓢(ℂ, ℂ)}
    (hf : VanishesNear S f) (hg : VanishesNear S g) : VanishesNear S (f + g) := fun p hp => by
  obtain ⟨U₁, hU₁, h1⟩ := hf p hp; obtain ⟨U₂, hU₂, h2⟩ := hg p hp
  exact ⟨U₁ ∩ U₂, Filter.inter_mem hU₁ hU₂, fun z ⟨hz1, hz2⟩ => by
    change f z + g z = 0; rw [h1 hz1, h2 hz2]; simp⟩

private lemma vanishesNear_smul {S : Set ℂ} (c : ℂ) {f : 𝓢(ℂ, ℂ)}
    (hf : VanishesNear S f) : VanishesNear S (c • f) := fun p hp => by
  obtain ⟨U, hU, h1⟩ := hf p hp
  exact ⟨U, hU, fun z hz => by change c * f z = 0; rw [h1 hz]; simp⟩

private lemma hasCompactSupport_schwartz_add {f g : 𝓢(ℂ, ℂ)}
    (hf : HasCompactSupport (f : ℂ → ℂ)) (hg : HasCompactSupport (g : ℂ → ℂ)) :
    HasCompactSupport (⇑(f + g) : ℂ → ℂ) := by
  have h : (⇑(f + g) : ℂ → ℂ) = ⇑f + ⇑g := funext fun z => rfl
  rw [h]; exact hf.add hg

private lemma hasCompactSupport_schwartz_smul (c : ℂ) {f : 𝓢(ℂ, ℂ)}
    (hf : HasCompactSupport (f : ℂ → ℂ)) :
    HasCompactSupport (⇑(c • f) : ℂ → ℂ) := by
  have h : (⇑(c • f) : ℂ → ℂ) = c • (⇑f : ℂ → ℂ) := funext fun z => rfl
  rw [h]; exact hf.smul_left

private def compDom (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) (A : SL2C) :
    Submodule ℂ (SL2CComplementaryHilb σ) where
  carrier := {ψ | ∃ f : 𝓢(ℂ, ℂ), HasCompactSupport f ∧ VanishesNear (sl2cPoleSet A : Set ℂ) f ∧
    ψ = rieszEmbed σ hσ0 hσ1 f}
  zero_mem' := ⟨0, HasCompactSupport.zero, vanishesNear_zero _, (map_zero _).symm⟩
  add_mem' := by
    rintro _ _ ⟨f, hfs, hfv, rfl⟩ ⟨g, hgs, hgv, rfl⟩
    exact ⟨f + g, hasCompactSupport_schwartz_add hfs hgs, vanishesNear_add hfv hgv, (map_add _ f g).symm⟩
  smul_mem' := by
    rintro c _ ⟨f, hfs, hfv, rfl⟩
    exact ⟨c • f, hasCompactSupport_schwartz_smul c hfs, vanishesNear_smul c hfv, (map_smul _ c f).symm⟩

private lemma compDom_dense {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (A : SL2C) :
    DenseRange (compDom σ hσ0 hσ1 A).subtypeL := by
  rw [Metric.denseRange_iff]; intro ψ ε hε
  obtain ⟨f, hfs, hfv, hlt⟩ := rieszEmbed_dense_compact_vanishing hσ0 hσ1 (sl2cPoleSet A) ψ hε
  refine ⟨⟨rieszEmbed σ hσ0 hσ1 f, f, hfs, hfv, rfl⟩, ?_⟩
  simpa only [Submodule.coe_subtypeL, Submodule.coe_subtype, dist_eq_norm, norm_sub_rev] using hlt

private lemma compActSchwartz_eq_of_eq {σ : ℝ} {A : SL2C} {f₁ f₂ : 𝓢(ℂ, ℂ)}
    (hf₁s : HasCompactSupport f₁) (hf₁v : VanishesNear (sl2cPoleSet A : Set ℂ) f₁)
    (hf₂s : HasCompactSupport f₂) (hf₂v : VanishesNear (sl2cPoleSet A : Set ℂ) f₂)
    (heq : f₁ = f₂) :
    compActSchwartz σ A f₁ hf₁s hf₁v = compActSchwartz σ A f₂ hf₂s hf₂v := by
  subst heq; rfl

private def compDomToFun {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (A : SL2C)
    (u : compDom σ hσ0 hσ1 A) : SL2CComplementaryHilb σ :=
  let f := Classical.choose u.2
  let hf := Classical.choose_spec u.2
  rieszEmbed σ hσ0 hσ1 (compActSchwartz σ A f hf.1 hf.2.1)

private lemma compDomToFun_val {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (A : SL2C)
    (u : compDom σ hσ0 hσ1 A) {f : 𝓢(ℂ, ℂ)} (hfs : HasCompactSupport f)
    (hfv : VanishesNear (sl2cPoleSet A : Set ℂ) f)
    (heq : (u : SL2CComplementaryHilb σ) = rieszEmbed σ hσ0 hσ1 f) :
    compDomToFun hσ0 hσ1 A u = rieszEmbed σ hσ0 hσ1 (compActSchwartz σ A f hfs hfv) := by
  have hf_eq : Classical.choose u.2 = f :=
    rieszEmbed_injective hσ0 hσ1 ((Classical.choose_spec u.2).2.2.symm.trans heq)
  exact congr_arg (rieszEmbed σ hσ0 hσ1) (compActSchwartz_eq_of_eq _ _ hfs hfv hf_eq)

private lemma compDomToFun_add {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (A : SL2C)
    (u v : compDom σ hσ0 hσ1 A) :
    compDomToFun hσ0 hσ1 A (u + v) = compDomToFun hσ0 hσ1 A u + compDomToFun hσ0 hσ1 A v := by
  rcases u.2 with ⟨f, hfs, hfv, hu⟩; rcases v.2 with ⟨g, hgs, hgv, hv⟩
  have hadd_s := hasCompactSupport_schwartz_add hfs hgs
  have huv : ((u + v : compDom σ hσ0 hσ1 A) : SL2CComplementaryHilb σ) = rieszEmbed σ hσ0 hσ1 (f + g) := by
    rw [Submodule.coe_add, hu, hv, ← map_add]
  rw [compDomToFun_val hσ0 hσ1 A (u + v) hadd_s (vanishesNear_add hfv hgv) huv,
    compDomToFun_val hσ0 hσ1 A u hfs hfv hu, compDomToFun_val hσ0 hσ1 A v hgs hgv hv, ← map_add]
  congr 1; apply SchwartzMap.ext; intro z
  have hfg : (compActSchwartz σ A (f + g) hadd_s (vanishesNear_add hfv hgv)) z = compActFn σ A (⇑(f + g)) z := rfl
  have hf' : (compActSchwartz σ A f hfs hfv) z = compActFn σ A f z := rfl
  have hg' : (compActSchwartz σ A g hgs hgv) z = compActFn σ A g z := rfl
  rw [_root_.add_apply, hfg, hf', hg']
  by_cases hdom : z ∈ mobiusDom A⁻¹
  · rw [compActFn, if_pos hdom, compActFn, if_pos hdom, compActFn, if_pos hdom, _root_.add_apply, mul_add]
  · rw [compActFn, if_neg hdom, compActFn, if_neg hdom, compActFn, if_neg hdom, add_zero]

private lemma compDomToFun_smul {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (A : SL2C)
    (c : ℂ) (u : compDom σ hσ0 hσ1 A) :
    compDomToFun hσ0 hσ1 A (c • u) = c • compDomToFun hσ0 hσ1 A u := by
  rcases u.2 with ⟨f, hfs, hfv, hu⟩
  have hsmul_s := hasCompactSupport_schwartz_smul c hfs
  have hcu : ((c • u : compDom σ hσ0 hσ1 A) : SL2CComplementaryHilb σ) = rieszEmbed σ hσ0 hσ1 (c • f) := by
    rw [Submodule.coe_smul_of_tower, hu, ← map_smul]
  rw [compDomToFun_val hσ0 hσ1 A (c • u) hsmul_s (vanishesNear_smul c hfv) hcu,
    compDomToFun_val hσ0 hσ1 A u hfs hfv hu, ← map_smul]
  congr 1; apply SchwartzMap.ext; intro z
  have hcf : (compActSchwartz σ A (c • f) hsmul_s (vanishesNear_smul c hfv)) z = compActFn σ A (⇑(c • f)) z := rfl
  have hf' : (compActSchwartz σ A f hfs hfv) z = compActFn σ A f z := rfl
  have hsm : (c • compActSchwartz σ A f hfs hfv) z = c * (compActSchwartz σ A f hfs hfv) z := rfl
  have hsm2 : (c • f) (mobiusAct A⁻¹ z) = c * f (mobiusAct A⁻¹ z) := rfl
  rw [hsm, hcf, hf']
  by_cases hdom : z ∈ mobiusDom A⁻¹
  · rw [compActFn, if_pos hdom, compActFn, if_pos hdom, hsm2]; ring
  · rw [compActFn, if_neg hdom, compActFn, if_neg hdom, mul_zero]

private lemma compDomToFun_norm {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (A : SL2C)
    (u : compDom σ hσ0 hσ1 A) : ‖compDomToFun hσ0 hσ1 A u‖ = ‖u‖ := by
  rcases u.2 with ⟨f, hfs, hfv, hu⟩
  rw [compDomToFun_val hσ0 hσ1 A u hfs hfv hu]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  have hi := congr_arg (RCLike.re (K := ℂ)) (rieszEmbed_compAct_inner hσ0 hσ1 A hfs hfv hfs hfv)
  rw [inner_self_eq_norm_sq, inner_self_eq_norm_sq] at hi
  simpa only [Submodule.coe_norm, hu] using hi

private def compDomOp {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (A : SL2C) :
    compDom σ hσ0 hσ1 A →ₗᵢ[ℂ] SL2CComplementaryHilb σ where
  toLinearMap :=
    { toFun := compDomToFun hσ0 hσ1 A
      map_add' := compDomToFun_add hσ0 hσ1 A
      map_smul' := fun c u => by simpa using compDomToFun_smul hσ0 hσ1 A c u }
  norm_map' := compDomToFun_norm hσ0 hσ1 A

/-- Unitary `SL(2, ℂ)` operator on `SL2CComplementaryHilb σ` extending `compActSchwartz σ A`. -/
def sl2cCompOp {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (A : SL2C) :
    SL2CComplementaryHilb σ →ₗᵢ[ℂ] SL2CComplementaryHilb σ :=
  let extCLM : SL2CComplementaryHilb σ →L[ℂ] SL2CComplementaryHilb σ :=
    (compDomOp hσ0 hσ1 A).toContinuousLinearMap.extend (compDom σ hσ0 hσ1 A).subtypeL
  have hiu : IsUniformInducing (compDom σ hσ0 hσ1 A).subtypeL :=
    (isometry_subtype_coe : Isometry (Subtype.val : compDom σ hσ0 hσ1 A → _)).isUniformInducing
  have hext_apply (u : compDom σ hσ0 hσ1 A) : extCLM u = compDomOp hσ0 hσ1 A u :=
    ContinuousLinearMap.extend_eq _ (compDom_dense hσ0 hσ1 A) hiu u
  { toLinearMap := extCLM.toLinearMap
    norm_map' := fun ψ => by
      refine (compDom_dense hσ0 hσ1 A).induction_on (p := fun χ => ‖extCLM χ‖ = ‖χ‖) ψ
        (isClosed_eq (continuous_norm.comp extCLM.continuous) continuous_norm) fun u => ?_
      change ‖extCLM u‖ = ‖(u : SL2CComplementaryHilb σ)‖
      rw [hext_apply u, (compDomOp hσ0 hσ1 A).norm_map]; rfl }

lemma sl2cCompOp_rieszEmbed {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (A : SL2C)
    {f : 𝓢(ℂ, ℂ)} (hfs : HasCompactSupport f) (hfv : VanishesNear (sl2cPoleSet A : Set ℂ) f) :
    sl2cCompOp hσ0 hσ1 A (rieszEmbed σ hσ0 hσ1 f) =
      rieszEmbed σ hσ0 hσ1 (compActSchwartz σ A f hfs hfv) := by
  let u : compDom σ hσ0 hσ1 A := ⟨rieszEmbed σ hσ0 hσ1 f, f, hfs, hfv, rfl⟩
  have h1 : sl2cCompOp hσ0 hσ1 A (u : SL2CComplementaryHilb σ) = compDomOp hσ0 hσ1 A u :=
    ContinuousLinearMap.extend_eq _ (compDom_dense hσ0 hσ1 A)
      (isometry_subtype_coe : Isometry (Subtype.val : compDom σ hσ0 hσ1 A → _)).isUniformInducing u
  change sl2cCompOp hσ0 hσ1 A (u : SL2CComplementaryHilb σ) = _
  rw [h1]; exact compDomToFun_val hσ0 hσ1 A u hfs hfv rfl

lemma sl2cCompOp_eq_of_dense {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1) (S : Finset ℂ)
    {T₁ T₂ : SL2CComplementaryHilb σ →ₗᵢ[ℂ] SL2CComplementaryHilb σ}
    (h : ∀ f : 𝓢(ℂ, ℂ), HasCompactSupport f → VanishesNear (S : Set ℂ) f →
      T₁ (rieszEmbed σ hσ0 hσ1 f) = T₂ (rieszEmbed σ hσ0 hσ1 f)) : T₁ = T₂ := by
  apply LinearIsometry.ext; intro ψ
  refine sub_eq_zero.mp (norm_le_zero_iff.mp (le_of_forall_pos_le_add fun ε hε => ?_))
  obtain ⟨f, hfs, hfv, hlt⟩ := rieszEmbed_dense_compact_vanishing hσ0 hσ1 S ψ (half_pos hε)
  have h1 : T₁ ψ - T₂ ψ = T₁ (ψ - rieszEmbed σ hσ0 hσ1 f) - T₂ (ψ - rieszEmbed σ hσ0 hσ1 f) := by
    rw [map_sub, map_sub, h f hfs hfv]; abel
  rw [h1]
  calc ‖T₁ (ψ - rieszEmbed σ hσ0 hσ1 f) - T₂ (ψ - rieszEmbed σ hσ0 hσ1 f)‖
      ≤ ‖T₁ (ψ - rieszEmbed σ hσ0 hσ1 f)‖ + ‖T₂ (ψ - rieszEmbed σ hσ0 hσ1 f)‖ := norm_sub_le _ _
    _ = ‖ψ - rieszEmbed σ hσ0 hσ1 f‖ + ‖ψ - rieszEmbed σ hσ0 hσ1 f‖ := by rw [T₁.norm_map, T₂.norm_map]
    _ ≤ 0 + ε := by linarith

private lemma mobius_mul_local (A B : SL2C) {z : ℂ} (hz : z ∈ mobiusDom B) (hBz : mobiusAct B z ∈ mobiusDom A) :
    mobiusDenom (A * B) z = mobiusDenom A (mobiusAct B z) * mobiusDenom B z ∧
    mobiusAct (A * B) z = mobiusAct A (mobiusAct B z) := by
  have hne : B.1 1 0 * z + B.1 1 1 ≠ 0 := hz
  have h1 : mobiusDenom (A * B) z = mobiusDenom A (mobiusAct B z) * mobiusDenom B z := by
    change (A.1 * B.1) 1 0 * z + (A.1 * B.1) 1 1 = _
    simp only [mobiusDenom, mobiusAct, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hne]; ring
  refine ⟨h1, ?_⟩
  have hne2 : mobiusDenom A (mobiusAct B z) ≠ 0 := hBz
  change ((A.1 * B.1) 0 0 * z + (A.1 * B.1) 0 1) / mobiusDenom (A * B) z = _
  rw [h1]; simp only [mobiusAct, mobiusDenom, Matrix.mul_apply, Fin.sum_univ_two] at hne2 ⊢
  field_simp [hne, hne2]; ring

/-- **Unitary Complementary-Series Representation of `SL(2, ℂ)`** (`0 < σ < 1`) on `SL2CComplementaryHilb σ`. -/
def sl2cComplementarySeriesRep (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    SL2C →* (SL2CComplementaryHilb σ →ₗᵢ[ℂ] SL2CComplementaryHilb σ) where
  toFun A := sl2cCompOp hσ0 hσ1 A
  map_one' := sl2cCompOp_eq_of_dense hσ0 hσ1 ∅ fun f hfs _ => by
    have hfv : VanishesNear (sl2cPoleSet 1 : Set ℂ) f := fun p hp => by simp [sl2cPoleSet] at hp
    rw [sl2cCompOp_rieszEmbed hσ0 hσ1 1 hfs hfv]; change _ = rieszEmbed σ hσ0 hσ1 f
    congr 1; ext z; change compActFn σ 1 f z = f z
    simp [compActFn, mobiusDom, mobiusDenom, mobiusAct]
  map_mul' A B := sl2cCompOp_eq_of_dense hσ0 hσ1 (sl2cPoleSet B ∪ sl2cPoleSet (A * B)) fun f hfs hfv => by
    have hfvB : VanishesNear (sl2cPoleSet B : Set ℂ) f := fun p hp => hfv p (by simp [hp])
    have hfvAB : VanishesNear (sl2cPoleSet (A * B) : Set ℂ) f := fun p hp => hfv p (by simp [hp])
    let g := compActSchwartz σ B f hfs hfvB
    have hgs : HasCompactSupport g := compActFn_hasCompactSupport σ B hfs hfvB
    have hgvA : VanishesNear (sl2cPoleSet A : Set ℂ) g := fun p hp => by
      by_cases hdom : p ∈ mobiusDom B⁻¹
      · let q := mobiusAct B⁻¹ p
        have hq_domB : q ∈ mobiusDom B ∧ mobiusAct B q = p := by
          have hdet : (B⁻¹).1 0 0 * (B⁻¹).1 1 1 - (B⁻¹).1 0 1 * (B⁻¹).1 1 0 = 1 := by
            have h := (B⁻¹).2; rwa [Matrix.det_fin_two] at h
          have hne : (B⁻¹).1 1 0 * p + (B⁻¹).1 1 1 ≠ 0 := hdom
          have hden : mobiusDenom B q = (mobiusDenom B⁻¹ p)⁻¹ := by
            have hinvB : (B⁻¹)⁻¹ = B := inv_inv B
            have hval : B.1 = Matrix.adjugate (B⁻¹).1 := by rw [← sl2c_inv_val B⁻¹, hinvB]
            simp only [mobiusDenom, q, mobiusAct, hval, Matrix.adjugate_fin_two, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            field_simp [hne]; linear_combination hdet
          refine ⟨by rw [mobiusDom, Set.mem_ofPred_eq, hden]; exact inv_ne_zero hdom, ?_⟩
          have hval : B.1 = Matrix.adjugate (B⁻¹).1 := by rw [← sl2c_inv_val B⁻¹, inv_inv]
          rw [mobiusAct, hden, div_inv_eq_mul]; simp only [q, mobiusAct, mobiusDenom, hval,
            Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          have hne' : p * (B⁻¹).1 1 0 + (B⁻¹).1 1 1 ≠ 0 := by rwa [mul_comm]
          field_simp [hne, hne']; linear_combination p * hdet
        have hq_pole : q ∈ (sl2cPoleSet (A * B) : Set ℂ) := by
          rw [mem_sl2cPoleSet_iff]; intro hqAB
          have hne : B.1 1 0 * q + B.1 1 1 ≠ 0 := hq_domB.1
          have hmul : mobiusDenom (A * B) q = mobiusDenom A (mobiusAct B q) * mobiusDenom B q := by
            change (A.1 * B.1) 1 0 * q + (A.1 * B.1) 1 1 = _
            simp only [mobiusDenom, mobiusAct, Matrix.mul_apply, Fin.sum_univ_two]; field_simp [hne]; ring
          have hpA : mobiusDenom A p = 0 := by
            have := (mem_sl2cPoleSet_iff A p).mp hp; simpa [mobiusDom] using this
          rw [hq_domB.2, hpA, zero_mul] at hmul; exact hqAB hmul
        obtain ⟨U, hU_nhds, hU_zero⟩ := hfvAB q hq_pole
        have hcont_act : ContinuousAt (mobiusAct B⁻¹) p :=
          ((continuousAt_const.mul continuousAt_id).add continuousAt_const).div
            ((continuousAt_const.mul continuousAt_id).add continuousAt_const) hdom
        have hopen_dom : mobiusDom B⁻¹ ∈ 𝓝 p :=
          (isOpen_ne.preimage ((continuous_const.mul continuous_id).add continuous_const)).mem_nhds hdom
        exact ⟨mobiusDom B⁻¹ ∩ mobiusAct B⁻¹ ⁻¹' U, Filter.inter_mem hopen_dom (hcont_act hU_nhds), fun z ⟨hz1, hz2⟩ => by
          change compActFn σ B f z = 0; simp [compActFn, hz1, hU_zero hz2]⟩
      · exact compActFn_zero_near_inv_pole σ B hfs hdom
    change sl2cCompOp hσ0 hσ1 (A * B) (rieszEmbed σ hσ0 hσ1 f) =
      sl2cCompOp hσ0 hσ1 A (sl2cCompOp hσ0 hσ1 B (rieszEmbed σ hσ0 hσ1 f))
    rw [sl2cCompOp_rieszEmbed hσ0 hσ1 (A * B) hfs hfvAB, sl2cCompOp_rieszEmbed hσ0 hσ1 B hfs hfvB,
      sl2cCompOp_rieszEmbed hσ0 hσ1 A hgs hgvA]
    congr 1; apply SchwartzMap.ext
    -- Both sides are continuous on `ℂ` and agree on the dense complement of finitely many poles
    let lhs := compActSchwartz σ (A * B) f hfs hfvAB
    let rhs := compActSchwartz σ A g hgs hgvA
    let bad : Set ℂ := (mobiusDom A⁻¹)ᶜ ∪ (mobiusDom (A * B)⁻¹)ᶜ ∪
      {z | z ∈ mobiusDom A⁻¹ ∧ mobiusAct A⁻¹ z ∉ mobiusDom B⁻¹}
    have hbad_vol : (volume : Measure ℂ) bad = 0 := by
      have hfin : Set.Finite bad := by
        have h1 : ((mobiusDom A⁻¹)ᶜ).Finite := by
          rw [show (mobiusDom A⁻¹)ᶜ = (sl2cPoleSet A⁻¹ : Set ℂ) by ext z; exact (mem_sl2cPoleSet_iff A⁻¹ z).symm]
          exact (sl2cPoleSet A⁻¹).finite_toSet
        have h2 : ((mobiusDom (A * B)⁻¹)ᶜ).Finite := by
          rw [show (mobiusDom (A * B)⁻¹)ᶜ = (sl2cPoleSet (A * B)⁻¹ : Set ℂ) by ext z; exact (mem_sl2cPoleSet_iff (A * B)⁻¹ z).symm]
          exact (sl2cPoleSet (A * B)⁻¹).finite_toSet
        have h3 : {z | z ∈ mobiusDom A⁻¹ ∧ mobiusAct A⁻¹ z ∉ mobiusDom B⁻¹}.Finite := by
          refine ((sl2cPoleSet B⁻¹).finite_toSet.image (mobiusAct A)).subset fun z ⟨hz1, hz2⟩ => ?_
          refine ⟨mobiusAct A⁻¹ z, (mem_sl2cPoleSet_iff B⁻¹ _).mpr hz2, ?_⟩
          have hdet : (A⁻¹).1 0 0 * (A⁻¹).1 1 1 - (A⁻¹).1 0 1 * (A⁻¹).1 1 0 = 1 := by
            have h := (A⁻¹).2; rwa [Matrix.det_fin_two] at h
          have hne : (A⁻¹).1 1 0 * z + (A⁻¹).1 1 1 ≠ 0 := hz1
          have hval : A.1 = Matrix.adjugate (A⁻¹).1 := by rw [← sl2c_inv_val A⁻¹, inv_inv]
          have hden : mobiusDenom A (mobiusAct A⁻¹ z) = (mobiusDenom A⁻¹ z)⁻¹ := by
            simp only [mobiusDenom, mobiusAct, hval, Matrix.adjugate_fin_two, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
            field_simp [hne]; linear_combination hdet
          rw [mobiusAct, hden, div_inv_eq_mul]; simp only [mobiusAct, mobiusDenom, hval,
            Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          have hne' : z * (A⁻¹).1 1 0 + (A⁻¹).1 1 1 ≠ 0 := by rwa [mul_comm]
          field_simp [hne, hne']; linear_combination z * hdet
        exact (h1.union h2).union h3
      exact hfin.measure_zero volume
    have hdense : Dense badᶜ := by
      rw [Metric.dense_iff]; intro z r hr
      by_contra h
      have hsub : Metric.ball z r ⊆ bad := fun w hw => by
        by_contra hw'; exact h ⟨w, hw, hw'⟩
      have hpos := Metric.measure_ball_pos (volume : Measure ℂ) z hr
      exact hpos.ne' (nonpos_iff_eq_zero.mp ((measure_mono hsub).trans hbad_vol.le))
    have heq_on : Set.EqOn (lhs : ℂ → ℂ) (rhs : ℂ → ℂ) badᶜ := fun z hz => by
      have hzA : z ∈ mobiusDom A⁻¹ := by by_contra h; exact hz (Or.inl (Or.inl h))
      have hzAB : z ∈ mobiusDom (A * B)⁻¹ := by by_contra h; exact hz (Or.inl (Or.inr h))
      have hzB : mobiusAct A⁻¹ z ∈ mobiusDom B⁻¹ := by by_contra h; exact hz (Or.inr ⟨hzA, h⟩)
      change compActFn σ (A * B) f z = compActFn σ A (compActFn σ B f) z
      rw [compActFn, if_pos hzAB, compActFn, if_pos hzA, compActFn, if_pos hzB, _root_.mul_inv_rev]
      rcases mobius_mul_local B⁻¹ A⁻¹ hzA hzB with ⟨hden, hact⟩
      rw [hden, hact, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), Complex.ofReal_mul]; ring
    exact congr_fun (Continuous.ext_on hdense lhs.continuous rhs.continuous heq_on)

/-- **Strong Continuity of `sl2cComplementarySeriesRep σ hσ0 hσ1` on `SL(2, ℂ)`.** -/
theorem sl2cComplementarySeriesRep_strongly_continuous {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (ψ : SL2CComplementaryHilb σ) :
    Continuous fun A : SL2C => sl2cComplementarySeriesRep σ hσ0 hσ1 A ψ := by
  have hcont_entry (i j : Fin 2) : Continuous fun A : SL2C => A.1 i j :=
    (continuous_apply j).comp (Matrix.SpecialLinearGroup.continuous_apply (fun A : SL2C => A) continuous_id i)
  have hcont_inv_entry (i j : Fin 2) : Continuous fun A : SL2C => (A⁻¹).1 i j :=
    (hcont_entry i j).comp continuous_inv
  have hcont_at_one_cc (f : 𝓢(ℂ, ℂ)) (hfs : HasCompactSupport f) :
      Filter.Tendsto (fun A : SL2C => sl2cComplementarySeriesRep σ hσ0 hσ1 A (rieszEmbed σ hσ0 hσ1 f))
        (nhds 1) (nhds (rieszEmbed σ hσ0 hσ1 f)) := by
    obtain ⟨R₀, hR₀⟩ := hfs.isCompact.isBounded.subset_closedBall (0 : ℂ)
    let R : ℝ := max R₀ 0 + 1
    let R_big : ℝ := 6 * R + 4
    let U : Set SL2C :=
      {A : SL2C | ‖(A⁻¹).1 1 0‖ * R_big < 1 / 4 ∧ ‖(A⁻¹).1 1 1 - 1‖ < 1 / 4 ∧
        ‖(A⁻¹).1 0 0 - 1‖ < 1 / 4 ∧ ‖(A⁻¹).1 0 1‖ < 1 / 4 ∧
        ‖A.1 1 0‖ * (R + 1) < 1 / 4 ∧ ‖A.1 1 1 - 1‖ < 1 / 4}
    have hU_open : IsOpen U :=
      (isOpen_lt ((hcont_inv_entry 1 0).norm.mul continuous_const) continuous_const).inter
      ((isOpen_lt ((hcont_inv_entry 1 1).sub continuous_const).norm continuous_const).inter
      ((isOpen_lt ((hcont_inv_entry 0 0).sub continuous_const).norm continuous_const).inter
      ((isOpen_lt (hcont_inv_entry 0 1).norm continuous_const).inter
      ((isOpen_lt ((hcont_entry 1 0).norm.mul continuous_const) continuous_const).inter
      (isOpen_lt ((hcont_entry 1 1).sub continuous_const).norm continuous_const)))))
    have h1U : (1 : SL2C) ∈ U := by
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp
    have hvan_U (A : SL2C) (hA : A ∈ U) : VanishesNear (sl2cPoleSet A : Set ℂ) f := fun p hp => by
      have hp_not : p ∉ mobiusDom A := (mem_sl2cPoleSet_iff A p).mp hp
      have hden0 : A.1 1 0 * p + A.1 1 1 = 0 := by simpa [mobiusDom, mobiusDenom] using hp_not
      have h11 : (3 : ℝ) / 4 < ‖A.1 1 1‖ := by
        have := norm_sub_norm_le (1 : ℂ) (A.1 1 1); rw [norm_one, norm_sub_rev] at this; linarith [hA.2.2.2.2.2]
      have hpgt : R + 1 < ‖p‖ := by
        by_contra hle; push Not at hle
        have h1 : ‖A.1 1 0 * p‖ ≤ ‖A.1 1 0‖ * (R + 1) := by rw [norm_mul]; exact mul_le_mul_of_nonneg_left hle (norm_nonneg _)
        have h2 : ‖A.1 1 1‖ = ‖A.1 1 0 * p‖ := by rw [show A.1 1 1 = -(A.1 1 0 * p) from eq_neg_of_add_eq_zero_right hden0, norm_neg]
        linarith [hA.2.2.2.2.1]
      refine ⟨Metric.ball p (1 / 2), Metric.ball_mem_nhds p (by norm_num), fun z hz => ?_⟩
      have hz_gt : R < ‖z‖ := by
        have h1 : ‖p - z‖ < 1 / 2 := by simpa [Metric.mem_ball, dist_eq_norm, norm_sub_rev] using hz
        linarith [norm_sub_norm_le p z]
      exact image_eq_zero_of_notMem_tsupport fun hm => by
        have : ‖z‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hm
        linarith [le_max_left R₀ 0]
    have hsupp_U (A : SL2C) (hA : A ∈ U) (z : ℂ) (hz : z ∉ Metric.closedBall (0 : ℂ) R_big) :
        compActFn σ A f z = 0 ∧ f z = 0 := by
      have hz_gt : R_big < ‖z‖ := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hfz : f z = 0 := image_eq_zero_of_notMem_tsupport fun hm => by
        have : ‖z‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hm
        dsimp only [R_big, R] at hz_gt; linarith [le_max_left R₀ 0, le_max_right R₀ 0]
      refine ⟨?_, hfz⟩
      by_cases hdom : z ∈ mobiusDom A⁻¹
      · have hact_gt : R < ‖mobiusAct A⁻¹ z‖ := by
          have hR_ge1 : 1 ≤ R := by dsimp only [R]; linarith [le_max_right R₀ 0]
          have hRb_pos : 0 < R_big := by dsimp only [R_big]; linarith
          have hz_pos : 1 < ‖z‖ := by dsimp only [R_big] at hz_gt; linarith
          have ha0 : (3 : ℝ) / 4 < ‖(A⁻¹).1 0 0‖ := by
            have := norm_sub_norm_le (1 : ℂ) ((A⁻¹).1 0 0); rw [norm_one, norm_sub_rev] at this; linarith [hA.2.2.1]
          have hnum_lb : ‖z‖ / 2 < ‖(A⁻¹).1 0 0 * z + (A⁻¹).1 0 1‖ := by
            have h1 := norm_add_le ((A⁻¹).1 0 0 * z + (A⁻¹).1 0 1) (-((A⁻¹).1 0 1))
            simp only [add_neg_cancel_right, norm_neg] at h1
            have h2 : (3 / 4 : ℝ) * ‖z‖ < ‖(A⁻¹).1 0 0 * z‖ := by rw [norm_mul]; exact mul_lt_mul_of_pos_right ha0 (by linarith)
            linarith [hA.2.2.2.1]
          have hden_ub : ‖mobiusDenom A⁻¹ z‖ < ‖z‖ / (2 * R) := by
            have h1 := norm_add_le ((A⁻¹).1 1 0 * z) ((A⁻¹).1 1 1)
            have h11 : ‖(A⁻¹).1 1 1‖ < 5 / 4 := by
              have := norm_sub_norm_le ((A⁻¹).1 1 1) 1; rw [norm_one] at this; linarith [hA.2.1]
            have h2 : ‖(A⁻¹).1 1 0‖ < 1 / (4 * R_big) := by
              rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * R_big)]; linarith [hA.1]
            have h3 : ‖(A⁻¹).1 1 0 * z‖ < ‖z‖ / (4 * R) := by
              rw [norm_mul]
              have h4 : ‖(A⁻¹).1 1 0‖ * ‖z‖ < (1 / (4 * R_big)) * ‖z‖ := mul_lt_mul_of_pos_right h2 (by linarith)
              have h5 : (1 / (4 * R_big)) * ‖z‖ ≤ ‖z‖ / (4 * R) := by
                rw [one_div_mul_eq_div]; exact div_le_div_of_nonneg_left (by linarith) (by positivity) (by dsimp only [R_big]; linarith)
              linarith
            have h4 : (5 / 4 : ℝ) < ‖z‖ / (4 * R) := by
              rw [lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * R)]
              have : 5 * R < R_big := by dsimp only [R_big]; linarith
              linarith
            have hsum : ‖z‖ / (4 * R) + ‖z‖ / (4 * R) = ‖z‖ / (2 * R) := by field_simp [show R ≠ 0 by positivity]; ring
            have hdm : ‖mobiusDenom A⁻¹ z‖ ≤ ‖(A⁻¹).1 1 0 * z‖ + ‖(A⁻¹).1 1 1‖ := h1
            linarith
          rw [mobiusAct, norm_div, lt_div_iff₀ (norm_pos_iff.mpr hdom)]
          have hmul : R * ‖mobiusDenom A⁻¹ z‖ < R * (‖z‖ / (2 * R)) := mul_lt_mul_of_pos_left hden_ub (by positivity)
          have hsimp : R * (‖z‖ / (2 * R)) = ‖z‖ / 2 := by field_simp [show R ≠ 0 by positivity]
          linarith
        have hnot : mobiusAct A⁻¹ z ∉ tsupport f := fun hm => by
          have : ‖mobiusAct A⁻¹ z‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_zero_right] using hR₀ hm
          linarith [le_max_left R₀ 0]
        simp [compActFn, hdom, image_eq_zero_of_notMem_tsupport hnot]
      · simp [compActFn, hdom]
    -- Uniform convergence on `closedBall 0 R_big` via `generalized_tube_lemma`
    rw [Metric.tendsto_nhds]; intro ε hε
    let W_ball : ℝ := ∫ ξ in Metric.closedBall (0 : ℂ) 1, ‖ξ‖ ^ (-2 * σ) ∂volume
    let V_big : ℝ := ((volume : Measure ℂ) (Metric.closedBall (0 : ℂ) R_big)).toReal
    have hW_nn : 0 ≤ W_ball := setIntegral_nonneg measurableSet_closedBall fun _ _ => Real.rpow_nonneg (norm_nonneg _) _
    have hV_nn : 0 ≤ V_big := ENNReal.toReal_nonneg
    let C_fac : ℝ := rieszConst σ * (W_ball * V_big ^ 2 + V_big) + 1
    have hC_pos : 0 < C_fac := by positivity [rieszConst_pos hσ0 hσ1]
    let δ : ℝ := ε / (2 * Real.sqrt C_fac)
    have hδ_pos : 0 < δ := div_pos hε (mul_pos two_pos (Real.sqrt_pos.mpr hC_pos))
    have hden_ne_prod (p : SL2C × ℂ) (hpU : p.1 ∈ U) (hpB : p.2 ∈ Metric.closedBall (0 : ℂ) R_big) :
        mobiusDenom p.1⁻¹ p.2 ≠ 0 := by
      have h11 : (3 : ℝ) / 4 < ‖(p.1⁻¹).1 1 1‖ := by
        have := norm_sub_norm_le (1 : ℂ) ((p.1⁻¹).1 1 1); rw [norm_one, norm_sub_rev] at this; linarith [hpU.2.1]
      have h10 : ‖(p.1⁻¹).1 1 0 * p.2‖ < 1 / 4 := by
        rw [norm_mul]
        have hz_le : ‖p.2‖ ≤ R_big := by simpa [Metric.mem_closedBall, dist_zero_right] using hpB
        exact (mul_le_mul_of_nonneg_left hz_le (norm_nonneg _)).trans_lt hpU.1
      intro h0
      have h2 : ‖(p.1⁻¹).1 1 1‖ = ‖(p.1⁻¹).1 1 0 * p.2‖ := by
        rw [show (p.1⁻¹).1 1 1 = -((p.1⁻¹).1 1 0 * p.2) from eq_neg_of_add_eq_zero_right h0, norm_neg]
      linarith
    let Φ : SL2C × ℂ → ℝ := fun p =>
      ‖((‖mobiusDenom p.1⁻¹ p.2‖ ^ (-2 * (1 + σ)) : ℝ) : ℂ) * f (mobiusAct p.1⁻¹ p.2) - f p.2‖
    have hΦ_contOn : ContinuousOn Φ (U ×ˢ Metric.closedBall (0 : ℂ) R_big) := by
      have hden_c : Continuous fun p : SL2C × ℂ => mobiusDenom p.1⁻¹ p.2 :=
        (((hcont_inv_entry 1 0).comp continuous_fst).mul continuous_snd).add ((hcont_inv_entry 1 1).comp continuous_fst)
      have hnum_c : Continuous fun p : SL2C × ℂ => (p.1⁻¹).1 0 0 * p.2 + (p.1⁻¹).1 0 1 :=
        (((hcont_inv_entry 0 0).comp continuous_fst).mul continuous_snd).add ((hcont_inv_entry 0 1).comp continuous_fst)
      have hact_c : ContinuousOn (fun p : SL2C × ℂ => mobiusAct p.1⁻¹ p.2) (U ×ˢ Metric.closedBall (0 : ℂ) R_big) :=
        hnum_c.continuousOn.div hden_c.continuousOn fun p hp => hden_ne_prod p hp.1 hp.2
      have hpow_c : ContinuousOn (fun p : SL2C × ℂ => ((‖mobiusDenom p.1⁻¹ p.2‖ ^ (-2 * (1 + σ)) : ℝ) : ℂ))
          (U ×ˢ Metric.closedBall (0 : ℂ) R_big) :=
        Complex.continuous_ofReal.comp_continuousOn <|
          (hden_c.norm.continuousOn.rpow_const fun p hp => Or.inl (norm_ne_zero_iff.mpr (hden_ne_prod p hp.1 hp.2)))
      exact ((hpow_c.mul (f.continuous.comp_continuousOn hact_c)).sub (f.continuous.comp continuous_snd).continuousOn).norm
    let O : Set (SL2C × ℂ) := (U ×ˢ Set.univ) ∩ {p | Φ p < δ}
    have hO_sub : ({1} : Set SL2C) ×ˢ Metric.closedBall (0 : ℂ) R_big ⊆
        (U ×ˢ Metric.closedBall (0 : ℂ) R_big) ∩ {p | Φ p < δ} := by
      rintro ⟨A, z⟩ ⟨hA, hz⟩; simp only [Set.mem_singleton_iff] at hA; subst hA
      exact ⟨⟨h1U, hz⟩, by simp [Φ, mobiusDenom, mobiusAct, hδ_pos]⟩
    -- Use compactness of `closedBall 0 R_big` directly via tube lemma on open set in `SL2C × ℂ`
    have hopen_set : ∃ W : Set (SL2C × ℂ), IsOpen W ∧
        ({1} : Set SL2C) ×ˢ Metric.closedBall (0 : ℂ) R_big ⊆ W ∧
        W ∩ (U ×ˢ Metric.closedBall (0 : ℂ) R_big) ⊆ {p | Φ p < δ} := by
      let U' : Set SL2C := {A ∈ U | ‖(A⁻¹).1 1 0‖ * (R_big + 1) < 1 / 4}
      have hU'_open : IsOpen U' := hU_open.inter (isOpen_lt ((hcont_inv_entry 1 0).norm.mul continuous_const) continuous_const)
      have h1U' : (1 : SL2C) ∈ U' := ⟨h1U, by simp⟩
      have hden_ne' (p : SL2C × ℂ) (hp : p ∈ U' ×ˢ Metric.ball (0 : ℂ) (R_big + 1)) : mobiusDenom p.1⁻¹ p.2 ≠ 0 := by
        have h11 : (3 : ℝ) / 4 < ‖(p.1⁻¹).1 1 1‖ := by
          have := norm_sub_norm_le (1 : ℂ) ((p.1⁻¹).1 1 1); rw [norm_one, norm_sub_rev] at this; linarith [hp.1.1.2.1]
        have h10 : ‖(p.1⁻¹).1 1 0 * p.2‖ < 1 / 4 := by
          rw [norm_mul]
          have hz_lt : ‖p.2‖ < R_big + 1 := by simpa [Metric.mem_ball, dist_zero_right] using hp.2
          exact (mul_le_mul_of_nonneg_left hz_lt.le (norm_nonneg _)).trans_lt hp.1.2
        intro h0
        have h2 : ‖(p.1⁻¹).1 1 1‖ = ‖(p.1⁻¹).1 1 0 * p.2‖ := by
          rw [show (p.1⁻¹).1 1 1 = -((p.1⁻¹).1 1 0 * p.2) from eq_neg_of_add_eq_zero_right h0, norm_neg]
        linarith
      have hΦ_cont' : ContinuousOn Φ (U' ×ˢ Metric.ball (0 : ℂ) (R_big + 1)) := by
        have hden_c : Continuous fun p : SL2C × ℂ => mobiusDenom p.1⁻¹ p.2 :=
          (((hcont_inv_entry 1 0).comp continuous_fst).mul continuous_snd).add ((hcont_inv_entry 1 1).comp continuous_fst)
        have hnum_c : Continuous fun p : SL2C × ℂ => (p.1⁻¹).1 0 0 * p.2 + (p.1⁻¹).1 0 1 :=
          (((hcont_inv_entry 0 0).comp continuous_fst).mul continuous_snd).add ((hcont_inv_entry 0 1).comp continuous_fst)
        exact (((Complex.continuous_ofReal.comp_continuousOn
          (hden_c.norm.continuousOn.rpow_const fun p hp => Or.inl (norm_ne_zero_iff.mpr (hden_ne' p hp)))).mul
          (f.continuous.comp_continuousOn (hnum_c.continuousOn.div hden_c.continuousOn hden_ne'))).sub
          (f.continuous.comp continuous_snd).continuousOn).norm
      refine ⟨(U' ×ˢ Metric.ball (0 : ℂ) (R_big + 1)) ∩ Φ ⁻¹' Set.Iio δ,
        hΦ_cont'.isOpen_inter_preimage (hU'_open.prod Metric.isOpen_ball) isOpen_Iio, ?_, fun _ hp => hp.1.2⟩
      rintro ⟨A, z⟩ ⟨hA, hz⟩; simp only [Set.mem_singleton_iff] at hA; subst hA
      have hz_lt : z ∈ Metric.ball (0 : ℂ) (R_big + 1) :=
        Metric.closedBall_subset_ball (by linarith) hz
      exact ⟨⟨h1U', hz_lt⟩, by simp [Φ, mobiusDenom, mobiusAct, hδ_pos]⟩
    obtain ⟨W, hW_open, hW_sub, hW_lt⟩ := hopen_set
    obtain ⟨V₁, V₂, hV₁_open, _, h1V₁, hV₂_sub, hV_prod⟩ :=
      generalized_tube_lemma isCompact_singleton (isCompact_closedBall (0 : ℂ) R_big) hW_open hW_sub
    filter_upwards [(hU_open.inter hV₁_open).mem_nhds ⟨h1U, h1V₁ (Set.mem_singleton 1)⟩] with A ⟨hAU, hAV₁⟩
    rw [dist_eq_norm, show sl2cComplementarySeriesRep σ hσ0 hσ1 A (rieszEmbed σ hσ0 hσ1 f) =
      rieszEmbed σ hσ0 hσ1 (compActSchwartz σ A f hfs (hvan_U A hAU)) from
      sl2cCompOp_rieszEmbed hσ0 hσ1 A hfs (hvan_U A hAU), ← map_sub]
    let h_diff := compActSchwartz σ A f hfs (hvan_U A hAU) - f
    have hpt (z : ℂ) : ‖h_diff z‖ ≤ (Metric.closedBall (0 : ℂ) R_big).indicator (fun _ => δ) z := by
      by_cases hz : z ∈ Metric.closedBall (0 : ℂ) R_big
      · rw [Set.indicator_of_mem hz]
        have hdom : z ∈ mobiusDom A⁻¹ := hden_ne_prod (A, z) hAU hz
        change ‖compActFn σ A f z - f z‖ ≤ δ
        simp only [compActFn, hdom, ↓reduceIte]
        exact (hW_lt ⟨hV_prod (Set.mk_mem_prod hAV₁ (hV₂_sub hz)), ⟨hAU, hz⟩⟩).le
      · rw [Set.indicator_of_notMem hz]; rcases hsupp_U A hAU z hz with ⟨h1, h2⟩
        change ‖compActFn σ A f z - f z‖ ≤ 0; rw [h1, h2, sub_self, norm_zero]
    have hL1 : ∫ z : ℂ, ‖h_diff z‖ ∂volume ≤ δ * V_big := by
      have hint_ind : Integrable ((Metric.closedBall (0 : ℂ) R_big).indicator (fun _ => δ)) volume :=
        (integrableOn_const (hs := (isCompact_closedBall (0 : ℂ) R_big).measure_lt_top.ne)).integrable_indicator measurableSet_closedBall
      calc ∫ z : ℂ, ‖h_diff z‖ ∂volume
          ≤ ∫ z : ℂ, (Metric.closedBall (0 : ℂ) R_big).indicator (fun _ => δ) z ∂volume :=
            integral_mono h_diff.integrable.norm hint_ind hpt
        _ = δ * V_big := by
            rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_comm]; rfl
    have hL2 : ∫ z : ℂ, ‖h_diff z‖ ^ 2 ∂volume ≤ δ ^ 2 * V_big := by
      have hint_ind : Integrable ((Metric.closedBall (0 : ℂ) R_big).indicator (fun _ => δ ^ 2)) volume :=
        (integrableOn_const (hs := (isCompact_closedBall (0 : ℂ) R_big).measure_lt_top.ne)).integrable_indicator measurableSet_closedBall
      have hdiff2 : Integrable (fun z : ℂ => ‖h_diff z‖ ^ 2) volume := by
        simpa only [RCLike.re_eq_complex_re.symm, inner_self_eq_norm_sq] using
          (L2.integrable_inner (𝕜 := ℂ) (h_diff.toLp 2 volume) (h_diff.toLp 2 volume)).re.congr
            (by filter_upwards [h_diff.coeFn_toLp 2 volume] with z hz; simp [hz, ← Complex.ofReal_pow])
      calc ∫ z : ℂ, ‖h_diff z‖ ^ 2 ∂volume
          ≤ ∫ z : ℂ, (Metric.closedBall (0 : ℂ) R_big).indicator (fun _ => δ ^ 2) z ∂volume :=
            integral_mono hdiff2 hint_ind fun z => by
              by_cases hz : z ∈ Metric.closedBall (0 : ℂ) R_big
              · rw [Set.indicator_of_mem hz]; exact pow_le_pow_left₀ (norm_nonneg _) (by simpa [hz] using hpt z) 2
              · rw [Set.indicator_of_notMem hz]; have h0 := hpt z; simp [hz] at h0; rw [h0]; simp
        _ = δ ^ 2 * V_big := by
            rw [integral_indicator measurableSet_closedBall, setIntegral_const, smul_eq_mul, mul_comm]; rfl
    have hsq : ‖rieszEmbed σ hσ0 hσ1 h_diff‖ ^ 2 < ε ^ 2 := by
      have h1 := rieszEmbed_norm_sq_le hσ0 hσ1 h_diff
      have h2 : (∫ z : ℂ, ‖h_diff z‖ ∂volume) ^ 2 ≤ (δ * V_big) ^ 2 :=
        pow_le_pow_left₀ (integral_nonneg fun _ => norm_nonneg _) hL1 2
      have h3 : rieszConst σ * (W_ball * (∫ z : ℂ, ‖h_diff z‖ ∂volume) ^ 2 + ∫ z : ℂ, ‖h_diff z‖ ^ 2 ∂volume) ≤
          δ ^ 2 * C_fac := by
        have hpos_r := (rieszConst_pos hσ0 hσ1).le
        have : W_ball * (∫ z : ℂ, ‖h_diff z‖ ∂volume) ^ 2 + ∫ z : ℂ, ‖h_diff z‖ ^ 2 ∂volume ≤
            δ ^ 2 * (W_ball * V_big ^ 2 + V_big) := by nlinarith
        nlinarith [sq_nonneg δ]
      have h4 : δ ^ 2 * C_fac = ε ^ 2 / 4 := by
        dsimp only [δ]; rw [div_pow, mul_pow, Real.sq_sqrt hC_pos.le]; field_simp [hC_pos.ne']; ring
      linarith [sq_pos_of_pos hε]
    exact lt_of_pow_lt_pow_left₀ 2 hε.le hsq
  have h1 (χ : SL2CComplementaryHilb σ) :
      Filter.Tendsto (fun A : SL2C => sl2cComplementarySeriesRep σ hσ0 hσ1 A χ) (nhds 1) (nhds χ) := by
    rw [Metric.tendsto_nhds]; intro ε hε
    obtain ⟨f, hfs, _, hlt⟩ := rieszEmbed_dense_compact_vanishing hσ0 hσ1 ∅ χ (by positivity : (0 : ℝ) < ε / 3)
    filter_upwards [Metric.tendsto_nhds.mp (hcont_at_one_cc f hfs) (ε / 3) (by positivity)] with A hA
    rw [dist_eq_norm] at hA ⊢
    rw [show sl2cComplementarySeriesRep σ hσ0 hσ1 A χ - χ =
        sl2cComplementarySeriesRep σ hσ0 hσ1 A (χ - rieszEmbed σ hσ0 hσ1 f) +
        (sl2cComplementarySeriesRep σ hσ0 hσ1 A (rieszEmbed σ hσ0 hσ1 f) - rieszEmbed σ hσ0 hσ1 f) +
        (rieszEmbed σ hσ0 hσ1 f - χ) by rw [map_sub]; abel]
    have hn1 := norm_add_le (sl2cComplementarySeriesRep σ hσ0 hσ1 A (χ - rieszEmbed σ hσ0 hσ1 f) +
      (sl2cComplementarySeriesRep σ hσ0 hσ1 A (rieszEmbed σ hσ0 hσ1 f) - rieszEmbed σ hσ0 hσ1 f))
      (rieszEmbed σ hσ0 hσ1 f - χ)
    have hn2 := norm_add_le (sl2cComplementarySeriesRep σ hσ0 hσ1 A (χ - rieszEmbed σ hσ0 hσ1 f))
      (sl2cComplementarySeriesRep σ hσ0 hσ1 A (rieszEmbed σ hσ0 hσ1 f) - rieszEmbed σ hσ0 hσ1 f)
    rw [norm_sub_rev] at hn1; rw [(sl2cComplementarySeriesRep σ hσ0 hσ1 A).norm_map] at hn2; linarith
  refine continuous_iff_continuousAt.mpr fun A₀ => ?_
  have ht := (h1 ψ).comp (by simpa only [inv_mul_cancel] using (continuous_const_mul A₀⁻¹).tendsto A₀ :
    Filter.Tendsto (fun A : SL2C => A₀⁻¹ * A) (nhds A₀) (nhds 1))
  change Filter.Tendsto (fun A : SL2C => sl2cComplementarySeriesRep σ hσ0 hσ1 A ψ)
    (nhds A₀) (nhds (sl2cComplementarySeriesRep σ hσ0 hσ1 A₀ ψ))
  rw [Metric.tendsto_nhds] at ht ⊢; intro ε hε
  filter_upwards [ht ε hε] with A hA; rw [dist_eq_norm] at hA ⊢
  have hstep : sl2cComplementarySeriesRep σ hσ0 hσ1 A ψ - sl2cComplementarySeriesRep σ hσ0 hσ1 A₀ ψ =
      sl2cComplementarySeriesRep σ hσ0 hσ1 A₀ (sl2cComplementarySeriesRep σ hσ0 hσ1 (A₀⁻¹ * A) ψ - ψ) := by
    rw [map_sub]; change _ = (sl2cComplementarySeriesRep σ hσ0 hσ1 A₀ *
      sl2cComplementarySeriesRep σ hσ0 hσ1 (A₀⁻¹ * A)) ψ - _; rw [← map_mul, mul_inv_cancel_left]
  rw [hstep, (sl2cComplementarySeriesRep σ hσ0 hσ1 A₀).norm_map]; exact hA

/-- Induced zero-momentum `PoincareCover` complementary-series representation (`0 < σ < 1`). -/
def wignerZeroComplementarySeriesRep (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1) :
    PoincareCover →* (SL2CComplementaryHilb σ →ₗᵢ[ℂ] SL2CComplementaryHilb σ) :=
  (sl2cComplementarySeriesRep σ hσ0 hσ1).comp poincareToSL2C

theorem wignerZeroComplementarySeriesRep_strongly_continuous {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (ψ : SL2CComplementaryHilb σ) :
    Continuous fun g : PoincareCover => wignerZeroComplementarySeriesRep σ hσ0 hσ1 g ψ :=
  (sl2cComplementarySeriesRep_strongly_continuous hσ0 hσ1 ψ).comp continuous_poincareCover_rot

end
end SymmetryPhysics.Spacetime.Wigner
