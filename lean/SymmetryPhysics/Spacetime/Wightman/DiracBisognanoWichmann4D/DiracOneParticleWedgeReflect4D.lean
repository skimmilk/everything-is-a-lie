/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D.DiracOneParticleSubspace4D

/-!
# Untwisted Wedge Reflection `Θ₁ piRotX1₁` on 1-Particle Dirac Modes & Wedge Subspaces

Proves the exact action of the untwisted wedge reflection `Θ₁ piRotX1₁` (without the fermionic
Klein twist `Z₁`) on 1-particle Dirac modes (`diracOneParticle_untwisted_vMode`), self-dual CAR
modes (`diracOneParticle_untwisted_selfDual`), and wedge real subspaces
(`diracOneParticle_untwisted_maps_right_to_left`: `(Θ₁ ∘ piRotX1₁) '' K(W_R) = K(W_L)`).
-/

namespace SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Set
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal

noncomputable section

private lemma fermionic_finset_sum_apply {m : ℝ} {ι : Type*} (s : Finset ι)
    (F : ι → FermionicFockHilbert m) (k : ℕ) : (∑ i ∈ s, F i) k = ∑ i ∈ s, (F i) k := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih]

private lemma sl2Act_rotX1Pi_inv (x : Momentum) : sl2Act rotX1PiSL2C⁻¹ (-x) = ![-x 0, -x 1, x 2, x 3] := by
  have hneg : sl2Act (-rotX1PiSL2C) (-x) = sl2Act rotX1PiSL2C (-x) := by
    rw [show (-rotX1PiSL2C : SL2C) = (-1 : SL2C) * rotX1PiSL2C by simp, sl2Act_mul, sl2Act_neg_one]
  rw [rotX1PiSL2C_inv, hneg, sl2Act_rotX1PiSL2C]; ext μ; fin_cases μ <;> simp

private lemma diracAdjDomainOp_vac_apply {m : ℝ} (hm : 0 < m) (γ : Fin 4) (f : TestFn4D) :
    (diracAdjDomainOp hm γ f ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m) =
      fermionicDomEmbed m (fermiCreate m (diracUMode hm γ f) (diracVac m)) := by
  change fermionicDomEmbed m (diracDagField hm γ f
    ((fermionicDomEquiv m).symm ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩)) = _
  refine congr_arg (fermionicDomEmbed m) ?_
  rw [fermionicDomEquiv_symm_vac]
  simp only [diracDagField, LinearMap.add_apply, bDag, dOp, annihilOp_vac, add_zero]; rfl

private lemma fermiCreate_finsetSum_apply1 {m : ℝ} {ι : Type*} (s : Finset ι)
    (g : ι → Lp ℂ 2 (diracModeMeasure m)) :
    ∑ i ∈ s, (fermiCreate m (g i) (diracVac m)) 1 =
      createSector (diracModeMeasure m) false (∑ i ∈ s, g i) (vacSector (diracModeMeasure m) false) := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty]
    have h0 := congr_arg (fun Φ : FermionicFockDom m => Φ 1) (fermiCreate_smul m 0 0 (diracVac m))
    simpa [fermiCreate, diracVac, fockVac, createOp_single] using h0.symm
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
    have h1 := congr_arg (fun Φ : FermionicFockDom m => Φ 1) (fermiCreate_add m (g a) (∑ i ∈ s, g i) (diracVac m))
    simpa [fermiCreate, diracVac, fockVac, createOp_single] using h1.symm

private lemma diracOneParticle_untwisted_vMode_L {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D) :
    (freeDiracCPT hm (diracPiRotX1Fock hm (diracDomainOp hm α f ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m))) 1 =
      createSector (diracModeMeasure m) false (diracOneParticleCPT m (diracPiRotX1OneParticle hm (diracVMode hm α f)))
        (vacSector (diracModeMeasure m) false) := by
  have hdom_vac : (diracDomainOp hm α f ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m) =
      fermionicDomEmbed m (fermiCreate m (diracVMode hm α f) (diracVac m)) := by
    dsimp only [diracDomainOp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, fermionicDomEquiv_coe]
    rw [fermionicDomEquiv_symm_vac]; congr 1
    simp only [diracField, LinearMap.add_apply, bOp, dDag, annihilOp_vac, zero_add]; rfl
  rw [hdom_vac]
  have hv0 : diracSectorWedgeConj hm 0 (vacSector (diracModeMeasure m) false) = vacSector (diracModeMeasure m) false := by
    have h0 := congr_arg (fun Ψ : FermionicFockHilbert m => Ψ 0) (diracWedgeConjFock_vac hm)
    have hv_eq : fermionicFockVac m 0 = vacSector (diracModeMeasure m) false := by
      change (DFinsupp.single 0 (vacSector (diracModeMeasure m) false) : FermionicFockDom m) 0 = _
      exact DFinsupp.single_eq_same
    change diracSectorWedgeConj hm 0 (fermionicFockVac m 0) = fermionicFockVac m 0 at h0
    rwa [hv_eq] at h0
  have hcr1 : (fermionicDomEmbed m (fermiCreate m (diracVMode hm α f) (diracVac m))) 1 =
      createSector (diracModeMeasure m) false (diracVMode hm α f) (vacSector (diracModeMeasure m) false) := by
    rw [fermionicDomEmbed_apply, fermiCreate, diracVac, fockVac, createOp_single, DFinsupp.single_eq_same]
  have hc1 := diracSectorWedgeConj_createSector hm (diracVMode hm α f) (vacSector (diracModeMeasure m) false)
  rw [hv0, pow_zero, one_smul] at hc1
  have hJ1 : diracWedgeConjOneParticle hm (diracVMode hm α f) =
      (-I) • diracOneParticleCPT m (diracPiRotX1OneParticle hm (diracVMode hm α f)) := by
    rw [diracWedgeConjOneParticle_apply]; rfl
  have hsm : createSector (diracModeMeasure m) false (diracWedgeConjOneParticle hm (diracVMode hm α f))
        (vacSector (diracModeMeasure m) false) =
      (-I) • createSector (diracModeMeasure m) false (diracOneParticleCPT m (diracPiRotX1OneParticle hm (diracVMode hm α f)))
        (vacSector (diracModeMeasure m) false) := by
    have h1 := congr_arg (fun Φ : FermionicFockDom m => Φ 1)
      (fermiCreate_smul m (-I) (diracOneParticleCPT m (diracPiRotX1OneParticle hm (diracVMode hm α f))) (diracVac m))
    rw [hJ1]; simpa [fermiCreate, diracVac, fockVac, createOp_single] using h1
  have hL_eq : diracSectorWedgeConj hm 1 (createSector (diracModeMeasure m) false (diracVMode hm α f)
        (vacSector (diracModeMeasure m) false)) =
      (-I) • (freeDiracCPT hm (diracPiRotX1Fock hm (fermionicDomEmbed m (fermiCreate m (diracVMode hm α f) (diracVac m))))) 1 := by
    change diracKleinTwistPhase 1 • diracSectorCPTFamily m 1 I Complex.norm_I
        (diracSectorUnitary hm 1 ⟨rotX1PiSL2C, 0⟩ (createSector (diracModeMeasure m) false (diracVMode hm α f)
          (vacSector (diracModeMeasure m) false))) =
      (-I) • diracSectorCPTFamily m 1 I Complex.norm_I
        (diracSectorUnitary hm 1 ⟨rotX1PiSL2C, 0⟩ ((fermionicDomEmbed m (fermiCreate m (diracVMode hm α f) (diracVac m))) 1))
    rw [diracKleinTwistPhase_one, hcr1]
  have hc2 := hL_eq.symm.trans (hc1.trans hsm)
  have hmul := congr_arg (fun x => (I : ℂ) • x) hc2
  simp only [smul_smul, mul_neg, Complex.I_mul_I, neg_neg, one_smul] at hmul
  exact hmul

private lemma diracOneParticle_untwisted_vMode_eq {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D) :
    createSector (diracModeMeasure m) false
        (diracOneParticleCPT m (diracPiRotX1OneParticle hm (diracVMode hm α f)))
        (vacSector (diracModeMeasure m) false) =
      createSector (diracModeMeasure m) false
        (∑ γ : Fin 4, diracWedgeMat α γ • diracUMode hm γ (wedgeReflectTestFn f))
        (vacSector (diracModeMeasure m) false) := by
  have h1 := freeDiracCPT_piRotX1_field hm α f ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩
  have hvac : (⟨freeDiracCPT hm (diracPiRotX1Fock hm (fermionicFockVac m)),
      freeDiracCPT_mem_domain hm (diracPiRotX1Fock_mem_domain hm (fermionicFockVac_mem_domain m))⟩ : fermionicFockDomain m) =
      ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ :=
    Subtype.ext ((congr_arg (freeDiracCPT hm) (diracPiRotX1Fock_vac hm)).trans (freeDiracCPT_vac hm))
  have hsec : (freeDiracCPT hm (diracPiRotX1Fock hm
      (diracDomainOp hm α f ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m))) 1 =
      ∑ γ : Fin 4, (diracWedgeMat α γ • (diracAdjDomainOp hm γ (wedgeReflectTestFn f)
        ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m)) 1 := by
    refine (congr_arg (fun Ψ : FermionicFockHilbert m => Ψ 1) h1).trans ?_
    refine (fermionic_finset_sum_apply Finset.univ _ 1).trans ?_
    exact Finset.sum_congr rfl fun γ _ => congr_arg (fun u => (diracWedgeMat α γ •
      (diracAdjDomainOp hm γ (wedgeReflectTestFn f) u : FermionicFockHilbert m)) 1) hvac
  have hterm (γ : Fin 4) : (diracWedgeMat α γ • (diracAdjDomainOp hm γ (wedgeReflectTestFn f)
      ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m)) 1 =
      (fermiCreate m (diracWedgeMat α γ • diracUMode hm γ (wedgeReflectTestFn f)) (diracVac m)) 1 := by
    have hadj := diracAdjDomainOp_vac_apply hm γ (wedgeReflectTestFn f)
    have hsm : (fermiCreate m (diracWedgeMat α γ • diracUMode hm γ (wedgeReflectTestFn f)) (diracVac m)) 1 =
        diracWedgeMat α γ • (fermiCreate m (diracUMode hm γ (wedgeReflectTestFn f)) (diracVac m)) 1 :=
      (congr_arg (fun Φ : FermionicFockDom m => Φ 1) (fermiCreate_smul m _ _ _)).trans (DFinsupp.smul_apply _ _ _)
    exact (congr_fun (lp.coeFn_smul (diracWedgeMat α γ) _) 1).trans <|
      (congr_arg (fun Φ : FermionicFockHilbert m => diracWedgeMat α γ • Φ 1) hadj).trans hsm.symm
  exact (diracOneParticle_untwisted_vMode_L hm α f).symm.trans <|
    hsec.trans <| (Finset.sum_congr rfl fun γ _ => hterm γ).trans <|
      fermiCreate_finsetSum_apply1 Finset.univ (fun γ => diracWedgeMat α γ • diracUMode hm γ (wedgeReflectTestFn f))

lemma diracOneParticle_untwisted_vMode {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D) :
    diracOneParticleCPT m (diracPiRotX1OneParticle hm (diracVMode hm α f)) =
      ∑ γ : Fin 4, diracWedgeMat α γ • diracUMode hm γ (wedgeReflectTestFn f) := by
  have hsec' := diracOneParticle_untwisted_vMode_eq hm α f
  set u := diracOneParticleCPT m (diracPiRotX1OneParticle hm (diracVMode hm α f)) -
    ∑ γ : Fin 4, diracWedgeMat α γ • diracUMode hm γ (wedgeReflectTestFn f)
  have hcr_sub : createSector (diracModeMeasure m) false u (vacSector (diracModeMeasure m) false) = 0 := by
    have h0 := congr_arg (fun Φ : FermionicFockDom m => Φ 1)
      (fermiCreate_add m (diracOneParticleCPT m (diracPiRotX1OneParticle hm (diracVMode hm α f)))
        ((-1 : ℂ) • ∑ γ : Fin 4, diracWedgeMat α γ • diracUMode hm γ (wedgeReflectTestFn f)) (diracVac m))
    have hneg := congr_arg (fun Φ : FermionicFockDom m => Φ 1)
      (fermiCreate_smul m (-1) (∑ γ : Fin 4, diracWedgeMat α γ • diracUMode hm γ (wedgeReflectTestFn f)) (diracVac m))
    simp only [DFinsupp.add_apply, DFinsupp.neg_apply, fermiCreate, diracVac, fockVac, createOp_single,
      DFinsupp.single_eq_same, neg_one_smul] at h0 hneg
    rw [← sub_eq_add_neg] at h0; rw [h0, hsec', hneg, add_neg_cancel]
  have hfcr0 : fermiCreate m u (diracVac m) = 0 := by
    rw [fermiCreate, diracVac, fockVac, createOp_single, hcr_sub, DFinsupp.single_zero]
  have hu0 : ⟪u, u⟫_ℂ = 0 := by
    rw [← fockInner_create_vac_create_vac (diracModeMeasure m) false u u]
    change fockInner (diracModeMeasure m) (fermiCreate m u (diracVac m)) (fermiCreate m u (diracVac m)) = 0
    rw [hfcr0, fockInner_zero_right]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hu0)

lemma diracOneParticle_untwisted_selfDual {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D) :
    diracOneParticleCPT m (diracPiRotX1OneParticle hm (diracWedgeSelfDualMode hm α f)) =
      ∑ γ : Fin 4, diracWedgeMat α γ • diracWedgeSelfDualMode hm γ (conjTestFn (wedgeReflectTestFn f)) := by
  have hinv_op (ψ : Lp ℂ 2 (diracModeMeasure m)) :
      diracOneParticleCPT m (diracPiRotX1OneParticle hm (diracOneParticleCPT m (diracPiRotX1OneParticle hm ψ))) = ψ := by
    have h1 := diracWedgeConjOneParticle_involutive hm ψ
    change (-I) • diracOneParticleCPT m (diracPiRotX1OneParticle hm ((-I) • diracOneParticleCPT m (diracPiRotX1OneParticle hm ψ))) = ψ at h1
    rw [map_smul, map_smulₛₗ, map_neg, Complex.conj_I, neg_neg, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h1
    exact h1
  have hwr_inv (g : TestFn4D) : wedgeReflectTestFn (wedgeReflectTestFn g) = g := by
    ext x; simp only [wedgeReflectTestFn, cptTestFn_apply, poincareTestAct_apply, sub_zero, star_star]
    rw [sl2Act_rotX1Pi_inv, sl2Act_rotX1Pi_inv]; congr 1; ext μ; fin_cases μ <;> simp
  have hwr_conj (g : TestFn4D) : wedgeReflectTestFn (conjTestFn g) = conjTestFn (wedgeReflectTestFn g) := by
    ext x; simp [wedgeReflectTestFn, cptTestFn_apply, conjTestFn_apply, poincareTestAct_apply]
  have hu : diracOneParticleCPT m (diracPiRotX1OneParticle hm (diracUMode hm α (conjTestFn f))) =
      ∑ γ : Fin 4, diracWedgeMat α γ • diracVMode hm γ (conjTestFn (wedgeReflectTestFn f)) := by
    have hstep (β : Fin 4) : diracVMode hm β (conjTestFn (wedgeReflectTestFn f)) =
        ∑ γ : Fin 4, diracWedgeMat β γ • diracOneParticleCPT m (diracPiRotX1OneParticle hm (diracUMode hm γ (conjTestFn f))) := by
      have hv := congr_arg (fun ψ => diracOneParticleCPT m (diracPiRotX1OneParticle hm ψ))
        (diracOneParticle_untwisted_vMode hm β (conjTestFn (wedgeReflectTestFn f)))
      rw [hinv_op, hwr_conj, hwr_inv, map_sum, map_sum] at hv
      refine hv.trans (Finset.sum_congr rfl fun γ _ => ?_)
      rw [map_smul, map_smulₛₗ, ← Complex.star_def, diracWedgeMat_real_entry]
    calc diracOneParticleCPT m (diracPiRotX1OneParticle hm (diracUMode hm α (conjTestFn f)))
        = ∑ γ : Fin 4, (1 : Matrix (Fin 4) (Fin 4) ℂ) α γ • diracOneParticleCPT m (diracPiRotX1OneParticle hm (diracUMode hm γ (conjTestFn f))) := by
          rw [Finset.sum_eq_single α (fun γ _ hne => by simp [hne.symm]) (by simp)]; simp
      _ = ∑ γ : Fin 4, (diracWedgeMat * diracWedgeMat) α γ • diracOneParticleCPT m (diracPiRotX1OneParticle hm (diracUMode hm γ (conjTestFn f))) := by
          rw [diracWedgeMat_sq]
      _ = ∑ β : Fin 4, diracWedgeMat α β • ∑ γ : Fin 4, diracWedgeMat β γ • diracOneParticleCPT m (diracPiRotX1OneParticle hm (diracUMode hm γ (conjTestFn f))) := by
          simp_rw [Matrix.mul_apply, Finset.sum_smul, Finset.smul_sum, smul_smul]; rw [Finset.sum_comm]
      _ = ∑ β : Fin 4, diracWedgeMat α β • diracVMode hm β (conjTestFn (wedgeReflectTestFn f)) :=
          Finset.sum_congr rfl fun β _ => by rw [← hstep β]
  have hcc : conjTestFn (conjTestFn (wedgeReflectTestFn f)) = wedgeReflectTestFn f := by ext x; simp [conjTestFn_apply]
  unfold diracWedgeSelfDualMode; rw [map_add, map_add, diracOneParticle_untwisted_vMode hm α f, hu, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun γ _ => by rw [← smul_add, hcc, add_comm]

lemma diracOneParticle_untwisted_maps_right_to_left {m : ℝ} (hm : 0 < m) :
    (fun ψ => diracOneParticleCPT m (diracPiRotX1OneParticle hm ψ)) '' (diracWedgeRealSubspace hm : Set _) =
      (diracLeftWedgeRealSubspace hm : Set _) := by
  have hinv_op (ψ : Lp ℂ 2 (diracModeMeasure m)) :
      diracOneParticleCPT m (diracPiRotX1OneParticle hm (diracOneParticleCPT m (diracPiRotX1OneParticle hm ψ))) = ψ := by
    have h1 := diracWedgeConjOneParticle_involutive hm ψ
    change (-I) • diracOneParticleCPT m (diracPiRotX1OneParticle hm ((-I) • diracOneParticleCPT m (diracPiRotX1OneParticle hm ψ))) = ψ at h1
    rw [map_smul, map_smulₛₗ, map_neg, Complex.conj_I, neg_neg, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul] at h1
    exact h1
  let T : Lp ℂ 2 (diracModeMeasure m) ≃ₗᵢ⋆[ℂ] Lp ℂ 2 (diracModeMeasure m) :=
    { toFun := fun ψ => diracOneParticleCPT m (diracPiRotX1OneParticle hm ψ)
      invFun := fun ψ => diracOneParticleCPT m (diracPiRotX1OneParticle hm ψ)
      map_add' := fun x y => by rw [map_add, map_add]
      map_smul' := fun c x => by rw [map_smul, map_smulₛₗ]
      left_inv := hinv_op, right_inv := hinv_op
      norm_map' := fun ψ => by
        change ‖diracOneParticleCPT m (diracPiRotX1OneParticle hm ψ)‖ = ‖ψ‖
        rw [(diracOneParticleCPT m).norm_map, (diracPiRotX1OneParticle hm).norm_map] }
  have hsup_RL (f : TestFn4D) (hf : Function.support f ⊆ rightWedge) :
      Function.support (conjTestFn (wedgeReflectTestFn f)) ⊆ leftWedge := fun x hx => by
    have h1 : f (sl2Act rotX1PiSL2C⁻¹ (-x)) ≠ 0 := by
      simpa [conjTestFn_apply, wedgeReflectTestFn, cptTestFn_apply, poincareTestAct_apply] using hx
    rw [sl2Act_rotX1Pi_inv] at h1
    have hW := hf h1; change |(-x 0)| < -x 1 at hW; simpa [leftWedge, abs_neg] using hW
  have hsup_LR (f : TestFn4D) (hf : Function.support f ⊆ leftWedge) :
      Function.support (conjTestFn (wedgeReflectTestFn f)) ⊆ rightWedge := fun x hx => by
    have h1 : f (sl2Act rotX1PiSL2C⁻¹ (-x)) ≠ 0 := by
      simpa [conjTestFn_apply, wedgeReflectTestFn, cptTestFn_apply, poincareTestAct_apply] using hx
    rw [sl2Act_rotX1Pi_inv] at h1
    have hW := hf h1; change |(-x 0)| < -(-x 1) at hW; simpa [rightWedge, abs_neg] using hW
  have hre (α γ : Fin 4) : diracWedgeMat α γ = ((diracWedgeMat α γ).re : ℂ) := by
    apply Complex.ext; · rfl
    · have him := congr_arg Complex.im (diracWedgeMat_real_entry α γ)
      simp only [Complex.star_def, Complex.conj_im, Complex.ofReal_im] at him ⊢; linarith
  have hRL0 : ∀ h ∈ diracWedgeRealSubspace0 hm, T h ∈ diracLeftWedgeRealSubspace0 hm := fun h hh =>
    Submodule.span_induction (fun _ ⟨α, f, hf, hEq⟩ => hEq ▸ by
      change diracOneParticleCPT m (diracPiRotX1OneParticle hm (diracWedgeSelfDualMode hm α f)) ∈ _
      rw [diracOneParticle_untwisted_selfDual hm α f]
      exact Submodule.sum_mem _ fun γ _ => hre α γ ▸
        (diracLeftWedgeRealSubspace0 hm).smul_mem _ (Submodule.subset_span ⟨γ, _, hsup_RL f hf, rfl⟩))
      (by rw [map_zero]; exact (diracLeftWedgeRealSubspace0 hm).zero_mem)
      (fun x y _ _ hx hy => by rw [map_add]; exact (diracLeftWedgeRealSubspace0 hm).add_mem hx hy)
      (fun r x _ hx => by change T ((r : ℂ) • x) ∈ _; rw [map_smulₛₗ, Complex.conj_ofReal]; exact (diracLeftWedgeRealSubspace0 hm).smul_mem r hx) hh
  have hLR0 : ∀ h ∈ diracLeftWedgeRealSubspace0 hm, T h ∈ diracWedgeRealSubspace0 hm := fun h hh =>
    Submodule.span_induction (fun _ ⟨α, f, hf, hEq⟩ => hEq ▸ by
      change diracOneParticleCPT m (diracPiRotX1OneParticle hm (diracWedgeSelfDualMode hm α f)) ∈ _
      rw [diracOneParticle_untwisted_selfDual hm α f]
      exact Submodule.sum_mem _ fun γ _ => hre α γ ▸
        (diracWedgeRealSubspace0 hm).smul_mem _ (Submodule.subset_span ⟨γ, _, hsup_LR f hf, rfl⟩))
      (by rw [map_zero]; exact (diracWedgeRealSubspace0 hm).zero_mem)
      (fun x y _ _ hx hy => by rw [map_add]; exact (diracWedgeRealSubspace0 hm).add_mem hx hy)
      (fun r x _ hx => by change T ((r : ℂ) • x) ∈ _; rw [map_smulₛₗ, Complex.conj_ofReal]; exact (diracWedgeRealSubspace0 hm).smul_mem r hx) hh
  have hRL : ∀ h ∈ diracWedgeRealSubspace hm, T h ∈ diracLeftWedgeRealSubspace hm := fun h hh =>
    closure_minimal (s := (diracWedgeRealSubspace0 hm : Set _))
      (t := T ⁻¹' (diracLeftWedgeRealSubspace hm : Set _))
      (fun x hx => Set.mem_preimage.mpr (Submodule.le_topologicalClosure (diracLeftWedgeRealSubspace0 hm) (hRL0 x hx)))
      ((diracLeftWedgeRealSubspace0 hm).isClosed_topologicalClosure.preimage T.continuous) hh
  have hLR : ∀ h ∈ diracLeftWedgeRealSubspace hm, T h ∈ diracWedgeRealSubspace hm := fun h hh =>
    closure_minimal (s := (diracLeftWedgeRealSubspace0 hm : Set _))
      (t := T ⁻¹' (diracWedgeRealSubspace hm : Set _))
      (fun x hx => Set.mem_preimage.mpr (Submodule.le_topologicalClosure (diracWedgeRealSubspace0 hm) (hLR0 x hx)))
      ((diracWedgeRealSubspace0 hm).isClosed_topologicalClosure.preimage T.continuous) hh
  ext ψ; constructor
  · rintro ⟨h, hh, rfl⟩; exact hRL h hh
  · intro hψ; exact ⟨T ψ, hLR ψ hψ, T.left_inv ψ⟩

end
end SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D
