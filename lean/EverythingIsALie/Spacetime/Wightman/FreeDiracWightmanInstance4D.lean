/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wightman.FreeDiracSchwartzMicrocausality4D

/-!
# Genuine Infinite-Dimensional 4D Free Massive Dirac `RealSpectralWightmanField4D` & `WightmanField4D`

Constructs the 4D free massive Dirac quantum field (`m > 0`) as a full instance of BOTH
`RealSpectralWightmanField4D diracSpinorRep4D (FermionicFockHilbert m)` and
`WightmanField4D diracSpinorRep4D (FermionicFockHilbert m)`, proving exact Poincaré spinor
covariance, Schwartz continuity of both vacuum maps, exact 2-point Källén–Lehmann identities,
full Schwartz spacelike anticommutativity, strict non-triviality, and direct Spin–Statistics
exclusion of `RealOpSpacelikeComm` via `spin_statistics_4d_from_op_locality_fermion`.
-/

namespace EverythingIsALie.Spacetime.Wightman

open EverythingIsALie.Spacetime.Symmetries EverythingIsALie.Spacetime.Wigner EverythingIsALie.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology
open _root_.Complex hiding eta
open scoped Classical Matrix InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: 1-Particle Wigner Unitary, Spinor Intertwining, & Poincaré Covariance -/

/-- 1-particle massive spin-1/2 Wigner unitary representation on `Lp ℂ 2 (diracModeMeasure m)`. -/
def diracOneParticleUnitary {m : ℝ} (hm : 0 < m) (g : PoincareCover) : Lp ℂ 2 (diracModeMeasure m) →ₗᵢ[ℂ] Lp ℂ 2 (diracModeMeasure m) :=
  ((Lp.compMeasurePreservingₗᵢ ℂ fin1DiracEquiv.symm (mp_fin1DiracEquiv m).symm).comp (diracLpUnitary hm 1 g)).comp
    (Lp.compMeasurePreservingₗᵢ ℂ fin1DiracEquiv (mp_fin1DiracEquiv m))
lemma diracOneParticleUnitary_coeFn {m : ℝ} (hm : 0 < m) (g : PoincareCover) (ψ : Lp ℂ 2 (diracModeMeasure m)) :
    diracOneParticleUnitary hm g ψ =ᵐ[diracModeMeasure m] fun x => Complex.exp (I * (minkDot g.trans (onShellFourMom hm x.2.2) : ℂ)) *
      ∑ s' : Fin 2, wignerSpinHalfMat x.1 (diracWignerRot hm g.rot x.2.2) x.2.1 s' * ψ (x.1, s', boostSpatial hm g.rot⁻¹ x.2.2) := by
  let ψ1 := Lp.compMeasurePreservingₗᵢ ℂ fin1DiracEquiv (mp_fin1DiracEquiv m) ψ
  have hshift (t : Fin 2) : ∀ᵐ x ∂(diracModeMeasure m), ψ1 (fun _ : Fin 1 => diracModeShift hm g.rot⁻¹ t x) = ψ (diracModeShift hm g.rot⁻¹ t x) :=
    (measurePreserving_diracModeShift hm g.rot⁻¹ t).quasiMeasurePreserving.ae ((mp_fin1DiracEquiv m).symm.quasiMeasurePreserving.ae (Lp.coeFn_compMeasurePreserving ψ (mp_fin1DiracEquiv m)))
  filter_upwards [Lp.coeFn_compMeasurePreserving (diracLpUnitary hm 1 g ψ1) (mp_fin1DiracEquiv m).symm,
    (mp_fin1DiracEquiv m).symm.quasiMeasurePreserving.ae (diracLpUnitary_coeFn hm 1 g ψ1), ae_all_iff.mpr hshift] with x h1 h2 h3
  change (Lp.compMeasurePreserving fin1DiracEquiv.symm (mp_fin1DiracEquiv m).symm (diracLpUnitary hm 1 g ψ1)) x = _
  rw [h1, Function.comp_apply, h2]; unfold diracLpUnitaryRaw
  rw [show diracFockPhase hm g.trans (fin1DiracEquiv.symm x) = Complex.exp (I * (minkDot g.trans (onShellFourMom hm x.2.2) : ℂ)) by simp [diracFockPhase, totalDiracFourMom, fin1DiracEquiv]]
  congr 1; rw [← (Equiv.funUnique (Fin 1) (Fin 2)).symm.sum_comp]; refine Finset.sum_congr rfl fun s' _ => ?_
  have hψs : ψ1 (fun _ : Fin 1 => (x.1, s', boostSpatial hm g.rot⁻¹ x.2.2)) = ψ (x.1, s', boostSpatial hm g.rot⁻¹ x.2.2) := by
    rw [show (x.1, s', boostSpatial hm g.rot⁻¹ x.2.2) = diracModeShift hm g.rot⁻¹ (s' - x.2.1) x by simp [diracModeShift]]; exact h3 (s' - x.2.1)
  simp [fin1DiracEquiv, hψs]
private lemma diracSpinorMat_su2 (W : SU2) : diracSpinorMat W.1 = block4 W.1.1 0 0 W.1.1 := by
  have hinv : (W.1⁻¹).1 = W.1.1ᴴ := by
    rw [← Matrix.mul_one (W.1⁻¹).1, ← W.2, ← Matrix.mul_assoc, show (W.1⁻¹).1 * W.1.1 = 1 from congr_arg Subtype.val (inv_mul_cancel W.1), Matrix.one_mul]
  change block4 W.1.1 0 0 (W.1⁻¹).1ᴴ = block4 W.1.1 0 0 W.1.1; rw [hinv, Matrix.conjTranspose_conjTranspose]
private lemma wignerRot_inv_eq_conjTranspose {m : ℝ} (hm : 0 < m) (A : SL2C) (q : Fin 3 → ℝ) :
    (wignerRot hm A⁻¹ (massShellChart hm q)).1 = (diracWignerRot hm A q).1.1ᴴ := by
  have hmul : diracWignerRot hm A q * wignerRotSU2 hm A⁻¹ (massShellChart hm q) = 1 := by
    unfold diracWignerRot
    have hchart : massShellChart hm (boostSpatial hm A⁻¹ q) = sl2ActMassShell A⁻¹ (massShellChart hm q) :=
      Subtype.ext (by change onShellFourMom hm (boostSpatial hm A⁻¹ q) = sl2Act A⁻¹ (onShellFourMom hm q); unfold onShellFourMom boostSpatial; rw [massShellChart_spatialOfMassShell]; rfl)
    rw [hchart, ← wignerRotSU2_mul, mul_inv_cancel, wignerRotSU2_one]
  have h1 : (diracWignerRot hm A q).1.1 * (wignerRot hm A⁻¹ (massShellChart hm q)).1 = 1 := congr_arg (fun U : SU2 => U.1.1) hmul
  have hU : (diracWignerRot hm A q).1.1ᴴ * (diracWignerRot hm A q).1.1 = 1 := mul_eq_one_comm.mp (diracWignerRot hm A q).2
  calc (wignerRot hm A⁻¹ (massShellChart hm q)).1
      = ((diracWignerRot hm A q).1.1ᴴ * (diracWignerRot hm A q).1.1) * (wignerRot hm A⁻¹ (massShellChart hm q)).1 := by rw [hU, Matrix.one_mul]
    _ = (diracWignerRot hm A q).1.1ᴴ := by rw [Matrix.mul_assoc, h1, Matrix.mul_one]
private lemma diracSpinor_block4_intertwine {m : ℝ} (hm : 0 < m) (A : SL2C) (q : Fin 3 → ℝ) (c : ℂ) (α : Fin 4) (s : Fin 2) :
    let M (p : Fin 3 → ℝ) := ((Real.sqrt m : ℝ) : ℂ) • (diracSpinorMat (massiveBoost hm (massShellChart hm p)) * block4 1 0 (c • 1) 0)
    ∑ β : Fin 4, diracSpinorMat A⁻¹ α β * M q β ⟨s.val, by omega⟩ =
      ∑ s' : Fin 2, M (boostSpatial hm A⁻¹ q) α ⟨s'.val, by omega⟩ * star ((diracWignerRot hm A q).1.1 s s') := by
  intro M; let W : SU2 := wignerRotSU2 hm A⁻¹ (massShellChart hm q)
  have hbf : A⁻¹ * massiveBoost hm (massShellChart hm q) = massiveBoost hm (massShellChart hm (boostSpatial hm A⁻¹ q)) * W.1 := by
    have hchart : sl2ActMassShell A⁻¹ (massShellChart hm q) = massShellChart hm (boostSpatial hm A⁻¹ q) :=
      Subtype.ext (by unfold boostSpatial; rw [massShellChart_spatialOfMassShell])
    change A⁻¹ * massiveBoost hm (massShellChart hm q) = _ * ((massiveBoost hm (sl2ActMassShell A⁻¹ _))⁻¹ * A⁻¹ * massiveBoost hm _)
    rw [hchart]; group
  have hmat : diracSpinorMat A⁻¹ * M q = M (boostSpatial hm A⁻¹ q) * block4 W.1.1 0 0 0 := by
    dsimp only [M]; rw [Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc, ← diracSpinorMat_mul, hbf, diracSpinorMat_mul, diracSpinorMat_su2 W, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 2; ext i j; fin_cases i <;> fin_cases j <;> (simp [block4, Matrix.mul_apply, Fin.sum_univ_four]; try ring)
  have hent := congr_fun (congr_fun hmat α) ⟨s.val, by omega⟩; rw [Matrix.mul_apply, Matrix.mul_apply] at hent
  have hR : ∑ k : Fin 4, M (boostSpatial hm A⁻¹ q) α k * block4 W.1.1 0 0 0 k ⟨s.val, by omega⟩ =
      ∑ s' : Fin 2, M (boostSpatial hm A⁻¹ q) α ⟨s'.val, by omega⟩ * W.1.1 s' s := by
    rw [Fin.sum_univ_four, Fin.sum_univ_two]; fin_cases s <;> simp [block4]
  rw [hR] at hent; refine hent.trans (Finset.sum_congr rfl fun s' _ => ?_)
  simpa [W, wignerRotSU2, Matrix.conjTranspose_apply] using
    congr_arg (M (boostSpatial hm A⁻¹ q) α ⟨s'.val, by omega⟩ * ·) (congr_fun (congr_fun (wignerRot_inv_eq_conjTranspose hm A q) s') s)
/-- **Exact Spin-1/2 Wigner Intertwining for `uSpinor` and `vSpinor`.** -/
lemma uSpinor_wigner_intertwine {m : ℝ} (hm : 0 < m) (A : SL2C) (q : Fin 3 → ℝ) (α : Fin 4) (s : Fin 2) :
    ∑ β : Fin 4, diracSpinorMat A⁻¹ α β * uSpinor hm q s β =
      ∑ s' : Fin 2, uSpinor hm (boostSpatial hm A⁻¹ q) s' α * star ((diracWignerRot hm A q).1.1 s s') := by
  simpa [uSpinor, diracUMat] using diracSpinor_block4_intertwine hm A q 1 α s
lemma vSpinor_wigner_intertwine {m : ℝ} (hm : 0 < m) (A : SL2C) (q : Fin 3 → ℝ) (α : Fin 4) (s : Fin 2) :
    ∑ β : Fin 4, diracSpinorMat A⁻¹ α β * vSpinor hm q s β =
      ∑ s' : Fin 2, vSpinor hm (boostSpatial hm A⁻¹ q) s' α * star ((diracWignerRot hm A q).1.1 s s') := by
  simpa [vSpinor, diracVMat] using diracSpinor_block4_intertwine hm A q (-1) α s

lemma diracSectorUnitary_createSector {m : ℝ} (hm : 0 < m) {n : ℕ} (g : PoincareCover)
    (ψ : Lp ℂ 2 (diracModeMeasure m)) (f : SectorLp (diracModeMeasure m) false n) :
    diracSectorUnitary hm (n + 1) g (createSector (diracModeMeasure m) false ψ f) =
      createSector (diracModeMeasure m) false (diracOneParticleUnitary hm g ψ) (diracSectorUnitary hm n g f) := by
  apply Subtype.ext; apply Lp.ext
  have hshift (τ : Fin (n + 1) → Fin 2) : ∀ᵐ x ∂(prodMeasure (diracModeMeasure m) (n + 1)),
      (createSector (diracModeMeasure m) false ψ f).1 (diracModeShiftPi hm g.rot⁻¹ τ x) =
        createRaw (diracModeMeasure m) false ψ f.1 (diracModeShiftPi hm g.rot⁻¹ τ x) :=
    (measurePreserving_diracModeShiftPi hm (n + 1) g.rot⁻¹ τ).quasiMeasurePreserving.ae (createSector_coeFn_fermi ψ f)
  filter_upwards [diracLpUnitary_coeFn hm (n + 1) g (createSector (diracModeMeasure m) false ψ f).1,
    ae_all_iff.mpr hshift, createSector_coeFn_fermi (diracOneParticleUnitary hm g ψ) (diracSectorUnitary hm n g f),
    ae_all_iff.mpr fun k : Fin (n + 1) => (qmp_eval_fermi m k).ae (diracOneParticleUnitary_coeFn hm g ψ),
    ae_all_iff.mpr fun k : Fin (n + 1) => (qmp_succAbove_fermi m k).ae (diracLpUnitary_coeFn hm n g f.1)] with x h1 h2 h3 hψ hf
  change (diracLpUnitary hm (n + 1) g (createSector (diracModeMeasure m) false ψ f).1) x = _
  rw [h1, h3]; unfold diracLpUnitaryRaw
  have h2' (s' : Fin (n + 1) → Fin 2) :
      (createSector (diracModeMeasure m) false ψ f).1 (fun j => ((x j).1, s' j, boostSpatial hm g.rot⁻¹ (x j).2.2)) =
        createRaw (diracModeMeasure m) false ψ f.1 (fun j => ((x j).1, s' j, boostSpatial hm g.rot⁻¹ (x j).2.2)) := by
    have hxeq : diracModeShiftPi hm g.rot⁻¹ (fun j => s' j - (x j).2.1) x =
        fun j => ((x j).1, s' j, boostSpatial hm g.rot⁻¹ (x j).2.2) := funext fun j => by simp [diracModeShiftPi, diracModeShift]
    rw [← hxeq]; exact h2 (fun j => s' j - (x j).2.1)
  simp_rw [h2']; unfold createRaw; dsimp only [Function.comp_def]
  let W (j : Fin (n + 1)) (t : Fin 2) : ℂ := wignerSpinHalfMat (x j).1 (diracWignerRot hm g.rot (x j).2.2) (x j).2.1 t
  let P (j : Fin (n + 1)) (t : Fin 2) : ℂ := ψ ((x j).1, t, boostSpatial hm g.rot⁻¹ (x j).2.2)
  let F (k : Fin (n + 1)) (r : Fin n → Fin 2) : ℂ :=
    f.1 (fun i : Fin n => ((x (k.succAbove i)).1, r i, boostSpatial hm g.rot⁻¹ (x (k.succAbove i)).2.2))
  have hL : diracFockPhase hm g.trans x * ∑ s' : Fin (n + 1) → Fin 2, (∏ j, W j (s' j)) *
        ((Real.sqrt (n + 1 : ℝ) : ℂ)⁻¹ * ∑ k : Fin (n + 1), statSign false ^ k.val * P k (s' k) * F k (s' ∘ k.succAbove)) =
      (Real.sqrt (n + 1 : ℝ) : ℂ)⁻¹ * ∑ k : Fin (n + 1), statSign false ^ k.val *
        (diracFockPhase hm g.trans x * ∑ s' : Fin (n + 1) → Fin 2, (∏ j, W j (s' j)) * (P k (s' k) * F k (s' ∘ k.succAbove))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    calc ∑ s', diracFockPhase hm g.trans x * ((∏ j, W j (s' j)) * ((Real.sqrt (n + 1 : ℝ) : ℂ)⁻¹ *
            ∑ k, statSign false ^ k.val * P k (s' k) * F k (s' ∘ k.succAbove)))
        = ∑ s', ∑ k, diracFockPhase hm g.trans x * ((∏ j, W j (s' j)) * ((Real.sqrt (n + 1 : ℝ) : ℂ)⁻¹ *
            (statSign false ^ k.val * P k (s' k) * F k (s' ∘ k.succAbove)))) := Finset.sum_congr rfl fun _ _ => by simp_rw [Finset.mul_sum]
      _ = ∑ k, ∑ s', _ := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
  change diracFockPhase hm g.trans x * ∑ s', (∏ j, W j (s' j)) * ((Real.sqrt (n + 1 : ℝ) : ℂ)⁻¹ *
      ∑ k, statSign false ^ k.val * P k (s' k) * F k (s' ∘ k.succAbove)) = _
  rw [hL]; congr 1; refine Finset.sum_congr rfl fun k _ => ?_
  have hphase : diracFockPhase hm g.trans x =
      Complex.exp (I * (minkDot g.trans (onShellFourMom hm (x k).2.2) : ℂ)) * diracFockPhase hm g.trans (x ∘ k.succAbove) := by
    unfold diracFockPhase; rw [← Complex.exp_add]; congr 1
    have htot : totalDiracFourMom hm x = onShellFourMom hm (x k).2.2 + totalDiracFourMom hm (x ∘ k.succAbove) := by
      ext μ; simp only [totalDiracFourMom, Finset.sum_apply, Pi.add_apply]
      simpa [Function.comp_apply] using Fin.sum_univ_succAbove (fun j : Fin (n + 1) => onShellFourMom hm (x j).2.2 μ) k
    rw [htot, minkDot_add_right]; push_cast; ring
  have hψk : diracOneParticleUnitary hm g ψ (x k) = _ := hψ k
  have hfk : (diracSectorUnitary hm n g f).1 (fun i => x (k.succAbove i)) = diracLpUnitaryRaw hm g f.1 (x ∘ k.succAbove) := hf k
  rw [hψk, hfk]; unfold diracLpUnitaryRaw
  let ek := (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Fin 2) k).toEquiv
  have hsplit : ∑ s' : Fin (n + 1) → Fin 2, (∏ j, W j (s' j)) * (P k (s' k) * F k (s' ∘ k.succAbove)) =
      (∑ t : Fin 2, W k t * P k t) * (∑ r : Fin n → Fin 2, (∏ i : Fin n, W (k.succAbove i) (r i)) * F k r) := by
    rw [← Equiv.sum_comp ek.symm, Fintype.sum_prod_type, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun r _ => ?_
    have hek0 : ek.symm (t, r) k = t := Fin.insertNth_apply_same (α := fun _ : Fin (n + 1) => Fin 2) k t r
    have heki : ek.symm (t, r) ∘ k.succAbove = r := funext fun i => Fin.insertNth_apply_succAbove (α := fun _ : Fin (n + 1) => Fin 2) k t r i
    rw [Fin.prod_univ_succAbove _ k, hek0, heki]
    have hprod : ∏ i : Fin n, W (k.succAbove i) (ek.symm (t, r) (k.succAbove i)) = ∏ i : Fin n, W (k.succAbove i) (r i) :=
      Finset.prod_congr rfl fun i _ => congr_arg (W (k.succAbove i)) (congr_fun heki i)
    rw [hprod]; ring
  rw [hsplit, hphase]; dsimp only [W, P, F, Function.comp_apply]; ring
lemma diracSectorUnitary_annihilSector {m : ℝ} (hm : 0 < m) {n : ℕ} (g : PoincareCover)
    (ψ : Lp ℂ 2 (diracModeMeasure m)) (f : SectorLp (diracModeMeasure m) false (n + 1)) :
    diracSectorUnitary hm n g (annihilSector (diracModeMeasure m) false ψ f) =
      annihilSector (diracModeMeasure m) false (diracOneParticleUnitary hm g ψ) (diracSectorUnitary hm (n + 1) g f) := by
  refine ext_inner_left ℂ fun h => ?_
  have hinv : diracSectorUnitary hm n g (diracSectorUnitary hm n g⁻¹ h) = h := by
    change (diracSectorUnitary hm n g * diracSectorUnitary hm n g⁻¹) h = h; rw [← map_mul, mul_inv_cancel, map_one]; rfl
  have h1 : ⟪h, diracSectorUnitary hm n g (annihilSector (diracModeMeasure m) false ψ f)⟫_ℂ = ⟪diracSectorUnitary hm n g⁻¹ h, annihilSector (diracModeMeasure m) false ψ f⟫_ℂ := by
    conv_lhs => rw [← hinv]; exact (diracSectorUnitary hm n g).inner_map_map _ _
  have h2 : ⟪diracSectorUnitary hm n g⁻¹ h, annihilSector (diracModeMeasure m) false ψ f⟫_ℂ = ⟪createSector (diracModeMeasure m) false ψ (diracSectorUnitary hm n g⁻¹ h), f⟫_ℂ :=
    (inner_createSector_left (diracModeMeasure m) false ψ (diracSectorUnitary hm n g⁻¹ h) f).symm
  rw [h1, h2, ((diracSectorUnitary hm (n + 1) g).inner_map_map (createSector (diracModeMeasure m) false ψ (diracSectorUnitary hm n g⁻¹ h)) f).symm, diracSectorUnitary_createSector, hinv]
  exact inner_createSector_left (diracModeMeasure m) false (diracOneParticleUnitary hm g ψ) h (diracSectorUnitary hm (n + 1) g f)
private lemma fermionicDomPoincareAct_single {m : ℝ} (hm : 0 < m) (g : PoincareCover) {n : ℕ} (f : SectorLp (diracModeMeasure m) false n) :
    fermionicDomPoincareAct hm g (DFinsupp.single n f) = DFinsupp.single n (diracSectorUnitary hm n g f) := by
  refine DFinsupp.ext fun k => ?_; rw [fermionicDomPoincareAct_apply]; by_cases hk : k = n; · subst hk; simp
  · rw [DFinsupp.single_eq_of_ne hk, DFinsupp.single_eq_of_ne hk, map_zero]
lemma fermionicDomPoincareAct_fermiCreate {m : ℝ} (hm : 0 < m) (g : PoincareCover) (ψ : Lp ℂ 2 (diracModeMeasure m)) (Φ : FermionicFockDom m) :
    fermionicDomPoincareAct hm g (fermiCreate m ψ Φ) = fermiCreate m (diracOneParticleUnitary hm g ψ) (fermionicDomPoincareAct hm g Φ) := by
  induction Φ using DFinsupp.induction with
  | h0 => simp
  | ha n f Φ _ _ ih => simp only [map_add, ih, fermionicDomPoincareAct_single, createOp_single, diracSectorUnitary_createSector]
lemma fermionicDomPoincareAct_fermiAnnihil {m : ℝ} (hm : 0 < m) (g : PoincareCover) (ψ : Lp ℂ 2 (diracModeMeasure m)) (Φ : FermionicFockDom m) :
    fermionicDomPoincareAct hm g (fermiAnnihil m ψ Φ) = fermiAnnihil m (diracOneParticleUnitary hm g ψ) (fermionicDomPoincareAct hm g Φ) := by
  induction Φ using DFinsupp.induction with
  | h0 => simp
  | ha n f Φ _ _ ih => cases n with
    | zero => simp only [map_add, ih, fermionicDomPoincareAct_single, annihilOp_single_zero, map_zero]
    | succ k => simp only [map_add, ih, fermionicDomPoincareAct_single, annihilOp_single_succ, diracSectorUnitary_annihilSector]

private lemma fourierOnShell_poincareTestAct {m : ℝ} (hm : 0 < m) (g : PoincareCover) (f : TestFn4D) (q : Fin 3 → ℝ) :
    Complex.exp (I * (minkDot g.trans (onShellFourMom hm q) : ℂ)) * fourierOnShell hm f (boostSpatial hm g.rot⁻¹ q) =
      fourierOnShell hm (poincareTestAct g f) q := by
  have hsl : sl2Act g.rot⁻¹ (onShellFourMom hm q) = onShellFourMom hm (boostSpatial hm g.rot⁻¹ q) := by
    unfold onShellFourMom boostSpatial; rw [massShellChart_spatialOfMassShell]; rfl
  change Complex.exp (I * (minkDot g.trans (onShellFourMom hm q) : ℂ)) *
      fourier4D f (onShellFourMom hm (boostSpatial hm g.rot⁻¹ q)) = fourier4D (poincareAct4D g f) (onShellFourMom hm q)
  rw [fourier4D_poincareAct4D, hsl]
private lemma diracOneParticleUnitary_sectorMode {m : ℝ} (hm : 0 < m) (isAnti : Bool) (g : PoincareCover)
    (c : Fin 4 → ℂ) (φ : Fin 2 → (Fin 3 → ℝ) → ℂ) (ψ : Fin 4 → Fin 2 → (Fin 3 → ℝ) → ℂ)
    (hφ : ∀ s, MemLp (φ s) 2 (onShellMeasure m)) (hψ : ∀ β s, MemLp (ψ β s) 2 (onShellMeasure m))
    (hpt : ∀ s q, Complex.exp (I * (minkDot g.trans (onShellFourMom hm q) : ℂ)) *
        ∑ s' : Fin 2, wignerSpinHalfMat isAnti (diracWignerRot hm g.rot q) s s' * φ s' (boostSpatial hm g.rot⁻¹ q) =
      ∑ β : Fin 4, c β * ψ β s q) :
    diracOneParticleUnitary hm g (diracModeLp m isAnti hφ) = ∑ β : Fin 4, c β • diracModeLp m isAnti (hψ β) := by
  apply Lp.ext
  have hshift (t : Fin 2) : ∀ᵐ x ∂(diracModeMeasure m),
      diracModeLp m isAnti hφ (diracModeShift hm g.rot⁻¹ t x) = diracSectorFn isAnti φ (diracModeShift hm g.rot⁻¹ t x) :=
    (measurePreserving_diracModeShift hm g.rot⁻¹ t).quasiMeasurePreserving.ae ((memLp_diracSectorFn isAnti hφ).coeFn_toLp)
  filter_upwards [diracOneParticleUnitary_coeFn hm g (diracModeLp m isAnti hφ), ae_all_iff.mpr hshift,
    lp_fin4_sum_coeFn c (fun β => diracModeLp m isAnti (hψ β)),
    ae_all_iff.mpr fun β : Fin 4 => (memLp_diracSectorFn isAnti (hψ β)).coeFn_toLp] with x h1 h2 hR hβ
  rw [h1, hR]
  have h2' (s' : Fin 2) : diracModeLp m isAnti hφ (x.1, s', boostSpatial hm g.rot⁻¹ x.2.2) =
      diracSectorFn isAnti φ (x.1, s', boostSpatial hm g.rot⁻¹ x.2.2) := by
    have hxeq : diracModeShift hm g.rot⁻¹ (s' - x.2.1) x = (x.1, s', boostSpatial hm g.rot⁻¹ x.2.2) := by simp [diracModeShift]
    rw [← hxeq]; exact h2 (s' - x.2.1)
  have hL : Complex.exp (I * (minkDot g.trans (onShellFourMom hm x.2.2) : ℂ)) *
        ∑ s' : Fin 2, wignerSpinHalfMat x.1 (diracWignerRot hm g.rot x.2.2) x.2.1 s' * diracModeLp m isAnti hφ (x.1, s', boostSpatial hm g.rot⁻¹ x.2.2) =
      Complex.exp (I * (minkDot g.trans (onShellFourMom hm x.2.2) : ℂ)) *
        ∑ s' : Fin 2, wignerSpinHalfMat x.1 (diracWignerRot hm g.rot x.2.2) x.2.1 s' * diracSectorFn isAnti φ (x.1, s', boostSpatial hm g.rot⁻¹ x.2.2) :=
    congr_arg _ (Finset.sum_congr rfl fun s' _ => congr_arg _ (h2' s'))
  have hR' : ∑ β : Fin 4, c β * diracModeLp m isAnti (hψ β) x = ∑ β : Fin 4, c β * diracSectorFn isAnti (ψ β) x :=
    Finset.sum_congr rfl fun β _ => congr_arg _ (hβ β)
  rw [hL, hR']; unfold diracSectorFn; split_ifs with hx
  · rw [hx]; exact hpt x.2.1 x.2.2
  · exact (congr_arg _ (Finset.sum_eq_zero fun _ _ => mul_zero _)).trans ((mul_zero _).trans (Finset.sum_eq_zero fun _ _ => mul_zero _).symm)
private lemma diracOneParticleUnitary_uMode {m : ℝ} (hm : 0 < m) (g : PoincareCover) (α : Fin 4) (f : TestFn4D) :
    diracOneParticleUnitary hm g (diracModeLp m false ((schwartzToDiracTestFn hm f).mem_u α)) =
      ∑ β : Fin 4, star (diracSpinorMat g.rot⁻¹ α β) •
        diracModeLp m false ((schwartzToDiracTestFn hm (poincareTestAct g f)).mem_u β) :=
  diracOneParticleUnitary_sectorMode hm false g _ _ _ _ _ fun s q => by
    dsimp only [wignerSpinHalfMat, Bool.false_eq_true, ↓reduceIte, schwartzToDiracTestFn]
    have hinter := congr_arg star (uSpinor_wigner_intertwine hm g.rot q α s)
    simp only [star_sum, star_mul', star_star] at hinter
    have hcomm : ∑ s' : Fin 2, (diracWignerRot hm g.rot q).1.1 s s' * star (uSpinor hm (boostSpatial hm g.rot⁻¹ q) s' α) =
        ∑ β : Fin 4, star (diracSpinorMat g.rot⁻¹ α β) * star (uSpinor hm q s β) :=
      (Finset.sum_congr rfl fun _ _ => mul_comm _ _).trans hinter.symm
    have hph : Complex.exp (I * (minkDot g.trans (onShellFourMom hm q) : ℂ)) *
        fourierOnShell hm (conjFn f) (boostSpatial hm g.rot⁻¹ q) = fourierOnShell hm (conjFn (poincareTestAct g f)) q :=
      fourierOnShell_poincareTestAct hm g (conjTestFn f) q
    calc Complex.exp (I * (minkDot g.trans (onShellFourMom hm q) : ℂ)) *
          ∑ s' : Fin 2, (diracWignerRot hm g.rot q).1.1 s s' * (star (uSpinor hm (boostSpatial hm g.rot⁻¹ q) s' α) * fourierOnShell hm (conjFn f) (boostSpatial hm g.rot⁻¹ q))
        = (∑ s' : Fin 2, (diracWignerRot hm g.rot q).1.1 s s' * star (uSpinor hm (boostSpatial hm g.rot⁻¹ q) s' α)) *
            (Complex.exp (I * (minkDot g.trans (onShellFourMom hm q) : ℂ)) * fourierOnShell hm (conjFn f) (boostSpatial hm g.rot⁻¹ q)) := by
          rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = (∑ β : Fin 4, star (diracSpinorMat g.rot⁻¹ α β) * star (uSpinor hm q s β)) * fourierOnShell hm (conjFn (poincareTestAct g f)) q := by rw [hcomm, hph]
      _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
private lemma diracOneParticleUnitary_vMode {m : ℝ} (hm : 0 < m) (g : PoincareCover) (α : Fin 4) (f : TestFn4D) :
    diracOneParticleUnitary hm g (diracModeLp m true ((schwartzToDiracTestFn hm f).mem_v α)) =
      ∑ β : Fin 4, diracSpinorMat g.rot⁻¹ α β • diracModeLp m true ((schwartzToDiracTestFn hm (poincareTestAct g f)).mem_v β) :=
  diracOneParticleUnitary_sectorMode hm true g _ _ _ _ _ fun s q => by
    dsimp only [wignerSpinHalfMat, ↓reduceIte, Matrix.map_apply, schwartzToDiracTestFn]
    calc Complex.exp (I * (minkDot g.trans (onShellFourMom hm q) : ℂ)) *
          ∑ s' : Fin 2, star ((diracWignerRot hm g.rot q).1.1 s s') * (vSpinor hm (boostSpatial hm g.rot⁻¹ q) s' α * fourierOnShell hm f (boostSpatial hm g.rot⁻¹ q))
        = (∑ s' : Fin 2, vSpinor hm (boostSpatial hm g.rot⁻¹ q) s' α * star ((diracWignerRot hm g.rot q).1.1 s s')) *
            (Complex.exp (I * (minkDot g.trans (onShellFourMom hm q) : ℂ)) * fourierOnShell hm f (boostSpatial hm g.rot⁻¹ q)) := by
          rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = (∑ β : Fin 4, diracSpinorMat g.rot⁻¹ α β * vSpinor hm q s β) * fourierOnShell hm (poincareTestAct g f) q := by
          rw [← vSpinor_wigner_intertwine hm g.rot q α s, fourierOnShell_poincareTestAct hm g f q]
      _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
private lemma fermionicDomPoincareAct_diracField {m : ℝ} (hm : 0 < m) (g : PoincareCover) (α : Fin 4) (f : TestFn4D) (Φ : FermionicFockDom m) :
    fermionicDomPoincareAct hm g (diracField hm α (schwartzToDiracTestFn hm f) Φ) =
      ∑ β : Fin 4, diracSpinorMat g.rot⁻¹ α β • diracField hm β (schwartzToDiracTestFn hm (poincareTestAct g f)) (fermionicDomPoincareAct hm g Φ) := by
  simp only [diracField, LinearMap.add_apply, map_add, bOp, dDag, fermionicDomPoincareAct_fermiAnnihil, fermionicDomPoincareAct_fermiCreate,
    diracOneParticleUnitary_uMode, diracOneParticleUnitary_vMode, fermiAnnihil_finsetSum, fermiCreate_finsetSum, fermiAnnihil_smul, fermiCreate_smul, star_star]
  exact DFinsupp.ext fun k => by simp [Finset.sum_add_distrib, smul_add]
private lemma fermionicDomEmbed_fin4_sum (m : ℝ) (c : Fin 4 → ℂ) (v : Fin 4 → FermionicFockDom m) :
    fermionicDomEmbed m (∑ β : Fin 4, c β • v β) = ∑ β : Fin 4, c β • fermionicDomEmbed m (v β) := by simp only [Fin.sum_univ_four, map_add, map_smul]
theorem diracDomainOp_poincare_covariant {m : ℝ} (hm : 0 < m) (g : PoincareCover) (α : Fin 4) (f : TestFn4D) (ψ : fermionicFockDomain m) :
    fermionicFockPoincareRep hm g (diracDomainOp hm α f ψ : FermionicFockHilbert m) =
      ∑ β : Fin 4, (diracSpinorRep4D.toRealRep g.rot⁻¹ α β) • (diracDomainOp hm β (poincareTestAct g f)
        ⟨fermionicFockPoincareRep hm g (ψ : FermionicFockHilbert m), fermionicFockDomain_poincare_inv hm g ψ.2⟩ : FermionicFockHilbert m) := by
  let Ψ' : fermionicFockDomain m := ⟨fermionicFockPoincareRep hm g (ψ : FermionicFockHilbert m), fermionicFockDomain_poincare_inv hm g ψ.2⟩
  have hsymm_U : (fermionicDomEquiv m).symm Ψ' = fermionicDomPoincareAct hm g ((fermionicDomEquiv m).symm ψ) :=
    fermionicDomEmbed_injective m ((fermionicFockDomain_coe_eq m Ψ').symm.trans
      ((congr_arg (fermionicFockPoincareRep hm g) (fermionicFockDomain_coe_eq m ψ)).trans (fermionicFockPoincareRep_embed hm g _)))
  calc fermionicFockPoincareRep hm g (diracDomainOp hm α f ψ : FermionicFockHilbert m)
      = fermionicFockPoincareRep hm g (fermionicDomEmbed m (diracField hm α (schwartzToDiracTestFn hm f) ((fermionicDomEquiv m).symm ψ))) := rfl
    _ = fermionicDomEmbed m (fermionicDomPoincareAct hm g (diracField hm α (schwartzToDiracTestFn hm f) ((fermionicDomEquiv m).symm ψ))) := fermionicFockPoincareRep_embed hm g _
    _ = fermionicDomEmbed m (∑ β : Fin 4, diracSpinorMat g.rot⁻¹ α β •
          diracField hm β (schwartzToDiracTestFn hm (poincareTestAct g f)) (fermionicDomPoincareAct hm g ((fermionicDomEquiv m).symm ψ))) :=
        congr_arg (fermionicDomEmbed m) (fermionicDomPoincareAct_diracField hm g α f _)
    _ = ∑ β : Fin 4, diracSpinorMat g.rot⁻¹ α β •
          fermionicDomEmbed m (diracField hm β (schwartzToDiracTestFn hm (poincareTestAct g f)) (fermionicDomPoincareAct hm g ((fermionicDomEquiv m).symm ψ))) :=
        fermionicDomEmbed_fin4_sum m _ _
    _ = ∑ β : Fin 4, (diracSpinorRep4D.toRealRep g.rot⁻¹ α β) • (diracDomainOp hm β (poincareTestAct g f) Ψ' : FermionicFockHilbert m) :=
        Finset.sum_congr rfl fun β _ => congr_arg (diracSpinorMat g.rot⁻¹ α β • ·)
          (congr_arg (fun Φ => fermionicDomEmbed m (diracField hm β (schwartzToDiracTestFn hm (poincareTestAct g f)) Φ)) hsymm_U.symm)

/-! ### Section 2: Two-Point Spectral Identities, Vacuum Continuity, & Wightman Field Instances -/

private lemma continuous_minkFourier_d (c : ℂ) (hc : c.re = 0) (f : TestFn4D) :
    Continuous fun p : Momentum => ∫ x : Momentum, f x * Complex.exp (c * (minkDot p x : ℂ)) :=
  continuous_of_dominated (bound := fun x : Momentum => ‖f x‖)
    (fun _ => (f.continuous.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by unfold minkDot; fun_prop))))).aestronglyMeasurable)
    (fun _ => ae_of_all _ fun x => by rw [norm_mul, Complex.norm_exp, Complex.mul_re, hc, zero_mul, Complex.ofReal_im, mul_zero, sub_self, Real.exp_zero, mul_one])
    f.integrable.norm (ae_of_all _ fun _ => continuous_const.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (by unfold minkDot; fun_prop)))))
private lemma minkFourierNeg_eq_star_pos_d (f : TestFn4D) (p : Momentum) :
    minkFourierNeg f p = star (minkFourierPos (conjTestFn f) p) := by
  dsimp only [minkFourierNeg, minkFourierPos]
  rw [show star (∫ x : Momentum, conjTestFn f x * Complex.exp (I * (minkDot p x : ℂ))) = ∫ x : Momentum, star (conjTestFn f x * Complex.exp (I * (minkDot p x : ℂ))) by
    simpa [Complex.star_def] using (Complex.conjCLE.integral_comp_comm (φ := fun x => conjTestFn f x * Complex.exp (I * (minkDot p x : ℂ)))).symm]
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [conjTestFn_apply, star_mul', star_star, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul])
private lemma diracMassShellDensityPlus_eq_sum_u {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) (α β : Fin 4) :
    diracMassShellDensityPlus hm (onShellFourMom hm q) α β = ∑ s : Fin 2, uSpinor hm q s α * star (uSpinor hm q s β) := by
  rw [diracMassShellDensityPlus_onShell, diracPosProj_mul_gamma0_eq, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
  simp only [Matrix.conjTranspose_apply, show diracUMat hm q α 2 = 0 by fin_cases α <;> simp [diracUMat, diracSpinorMat, block4],
    show diracUMat hm q α 3 = 0 by fin_cases α <;> simp [diracUMat, diracSpinorMat, block4], zero_mul, add_zero, uSpinor]; rfl
private lemma diracMassShellDensityMinus_eq_sum_v {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) (α β : Fin 4) :
    diracMassShellDensityMinus hm (onShellFourMom hm q) α β = ∑ s : Fin 2, vSpinor hm q s α * star (vSpinor hm q s β) := by
  rw [diracMassShellDensityMinus_onShell, diracNegProj_mul_gamma0_eq, Matrix.mul_apply, Fin.sum_univ_four, Fin.sum_univ_two]
  simp only [Matrix.conjTranspose_apply, show diracVMat hm q α 2 = 0 by fin_cases α <;> simp [diracVMat, diracSpinorMat, block4],
    show diracVMat hm q α 3 = 0 by fin_cases α <;> simp [diracVMat, diracSpinorMat, block4], zero_mul, add_zero, vSpinor]; rfl
private lemma dirac_twoPoint_plus_pt {m : ℝ} (hm : 0 < m) (α β : Fin 4) (f g : TestFn4D) (q : Fin 3 → ℝ) :
    ∑ s : Fin 2, star (star (uSpinor hm q s α) * fourierOnShell hm (conjTestFn f) q) * (star (uSpinor hm q s β) * fourierOnShell hm g q) =
      minkFourierNeg f (onShellFourMom hm q) * minkFourierPos g (onShellFourMom hm q) * diracMassShellDensityPlus hm (onShellFourMom hm q) α β := by
  simp only [diracMassShellDensityPlus_eq_sum_u, Finset.mul_sum, fourierOnShell, ← minkFourierPos_eq_fourier4D, minkFourierNeg_eq_star_pos_d]
  exact Finset.sum_congr rfl fun s _ => by rw [star_mul', star_star]; ring
private lemma dirac_twoPoint_minus_pt {m : ℝ} (hm : 0 < m) (α β : Fin 4) (f g : TestFn4D) (q : Fin 3 → ℝ) :
    ∑ s : Fin 2, star (vSpinor hm q s β * fourierOnShell hm (conjTestFn g) q) * (vSpinor hm q s α * fourierOnShell hm f q) =
      minkFourierPos f (onShellFourMom hm q) * minkFourierNeg g (onShellFourMom hm q) * diracMassShellDensityMinus hm (onShellFourMom hm q) α β := by
  simp only [diracMassShellDensityMinus_eq_sum_v, Finset.mul_sum, fourierOnShell, ← minkFourierPos_eq_fourier4D, minkFourierNeg_eq_star_pos_d]
  exact Finset.sum_congr rfl fun s _ => by rw [star_mul']; ring
private lemma aestronglyMeasurable_dirac_twoPoint_plus {m : ℝ} (hm : 0 < m) (α β : Fin 4) (f g : TestFn4D) :
    AEStronglyMeasurable (fun p : Momentum => minkFourierNeg f p * minkFourierPos g p * diracMassShellDensityPlus hm p α β) (onShellMomentumMeasure hm) :=
  (((continuous_minkFourier_d (-I) (by simp) f).mul (continuous_minkFourier_d I (by simp) g)).measurable.mul ((freeDiracRealSpectralPlus hm).meas α β)).aestronglyMeasurable
private lemma aestronglyMeasurable_dirac_twoPoint_minus {m : ℝ} (hm : 0 < m) (α β : Fin 4) (f g : TestFn4D) :
    AEStronglyMeasurable (fun p : Momentum => minkFourierPos f p * minkFourierNeg g p * diracMassShellDensityMinus hm p α β) (onShellMomentumMeasure hm) :=
  (((continuous_minkFourier_d I (by simp) f).mul (continuous_minkFourier_d (-I) (by simp) g)).measurable.mul ((freeDiracRealSpectralMinus hm).meas α β)).aestronglyMeasurable
private lemma integrable_dirac_twoPoint_plus {m : ℝ} (hm : 0 < m) (α β : Fin 4) (f g : TestFn4D) :
    Integrable (fun p : Momentum => minkFourierNeg f p * minkFourierPos g p * diracMassShellDensityPlus hm p α β) (onShellMomentumMeasure hm) := by
  rw [onShellMomentumMeasure, integrable_map_measure (aestronglyMeasurable_dirac_twoPoint_plus hm α β f g) (continuous_onShellFourMom hm).measurable.aemeasurable]
  exact (integrable_finsetSum Finset.univ fun s _ => (memLp_uSpinor_mul_fourierOnShell hm (conjTestFn f) α s).star.integrable_mul
    (memLp_uSpinor_mul_fourierOnShell hm g β s)).congr (ae_of_all _ fun q => dirac_twoPoint_plus_pt hm α β f g q)
private lemma integrable_dirac_twoPoint_minus {m : ℝ} (hm : 0 < m) (α β : Fin 4) (f g : TestFn4D) :
    Integrable (fun p : Momentum => minkFourierPos f p * minkFourierNeg g p * diracMassShellDensityMinus hm p α β) (onShellMomentumMeasure hm) := by
  rw [onShellMomentumMeasure, integrable_map_measure (aestronglyMeasurable_dirac_twoPoint_minus hm α β f g) (continuous_onShellFourMom hm).measurable.aemeasurable]
  exact (integrable_finsetSum Finset.univ fun s _ => (memLp_vSpinor_mul_fourierOnShell hm (conjTestFn g) β s).star.integrable_mul
    (memLp_vSpinor_mul_fourierOnShell hm f α s)).congr (ae_of_all _ fun q => dirac_twoPoint_minus_pt hm α β f g q)
private lemma diracDomainOp_vac_eq {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D) :
    (diracDomainOp hm α f ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m) =
      fermionicDomEmbed m (fermiCreate m (diracModeLp m true (memLp_vSpinor_mul_fourierOnShell hm f α)) (diracVac m)) := by
  dsimp only [diracDomainOp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, fermionicDomEquiv_coe]
  rw [fermionicDomEquiv_symm_vac]; congr 1; simp only [diracField, LinearMap.add_apply, bOp, dDag, annihilOp_vac, zero_add]; rfl
private lemma diracAdjDomainOp_vac_eq {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D) :
    (diracAdjDomainOp hm α f ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m) =
      fermionicDomEmbed m (fermiCreate m (diracModeLp m false (memLp_uSpinor_mul_fourierOnShell hm f α)) (diracVac m)) := by
  dsimp only [diracAdjDomainOp, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, fermionicDomEquiv_coe]
  rw [fermionicDomEquiv_symm_vac]; congr 1; simp only [diracDagField, LinearMap.add_apply, bDag, dOp, annihilOp_vac, add_zero]
private lemma diracAdjDomainOp_vac_inner {m : ℝ} (hm : 0 < m) (α β : Fin 4) (f g : TestFn4D) :
    ⟪(diracAdjDomainOp hm α (conjTestFn f) ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m),
      (diracAdjDomainOp hm β g ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m)⟫_ℂ =
      ∫ p : Momentum, minkFourierNeg f p * minkFourierPos g p * diracMassShellDensityPlus hm p α β ∂(onShellMomentumMeasure hm) := by
  have h1 : ⟪(diracAdjDomainOp hm α (conjTestFn f) ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m),
        (diracAdjDomainOp hm β g ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m)⟫_ℂ =
      ⟪diracModeLp m false (memLp_uSpinor_mul_fourierOnShell hm (conjTestFn f) α), diracModeLp m false (memLp_uSpinor_mul_fourierOnShell hm g β)⟫_ℂ := by
    rw [diracAdjDomainOp_vac_eq, diracAdjDomainOp_vac_eq, fermionicDomEmbed_inner, fockInner_createOp_left, fockInner_vac_annihil_create]
  have hint (s : Fin 2) : Integrable (fun p : Fin 3 → ℝ => star (star (uSpinor hm p s α) * fourierOnShell hm (conjTestFn f) p) *
      (star (uSpinor hm p s β) * fourierOnShell hm g p)) (onShellMeasure m) :=
    (memLp_uSpinor_mul_fourierOnShell hm (conjTestFn f) α s).star.integrable_mul (memLp_uSpinor_mul_fourierOnShell hm g β s)
  rw [h1, inner_diracModeLp_same, onShellMomentumMeasure,
    integral_map (continuous_onShellFourMom hm).measurable.aemeasurable (aestronglyMeasurable_dirac_twoPoint_plus hm α β f g),
    ← integral_finsetSum _ fun s _ => hint s]
  exact integral_congr_ae (ae_of_all _ fun q => dirac_twoPoint_plus_pt hm α β f g q)
private lemma diracDomainOp_vac_inner {m : ℝ} (hm : 0 < m) (α β : Fin 4) (f g : TestFn4D) :
    ⟪(diracDomainOp hm β (conjTestFn g) ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m),
      (diracDomainOp hm α f ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m)⟫_ℂ =
      ∫ p : Momentum, minkFourierPos f p * minkFourierNeg g p * diracMassShellDensityMinus hm p α β ∂(onShellMomentumMeasure hm) := by
  have h1 : ⟪(diracDomainOp hm β (conjTestFn g) ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m),
        (diracDomainOp hm α f ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m)⟫_ℂ =
      ⟪diracModeLp m true (memLp_vSpinor_mul_fourierOnShell hm (conjTestFn g) β), diracModeLp m true (memLp_vSpinor_mul_fourierOnShell hm f α)⟫_ℂ := by
    rw [diracDomainOp_vac_eq, diracDomainOp_vac_eq, fermionicDomEmbed_inner, fockInner_createOp_left, fockInner_vac_annihil_create]
  have hint (s : Fin 2) : Integrable (fun p : Fin 3 → ℝ => star (vSpinor hm p s β * fourierOnShell hm (conjTestFn g) p) *
      (vSpinor hm p s α * fourierOnShell hm f p)) (onShellMeasure m) :=
    (memLp_vSpinor_mul_fourierOnShell hm (conjTestFn g) β s).star.integrable_mul (memLp_vSpinor_mul_fourierOnShell hm f α s)
  rw [h1, inner_diracModeLp_same, onShellMomentumMeasure,
    integral_map (continuous_onShellFourMom hm).measurable.aemeasurable (aestronglyMeasurable_dirac_twoPoint_minus hm α β f g),
    ← integral_finsetSum _ fun s _ => hint s]
  exact integral_congr_ae (ae_of_all _ fun q => dirac_twoPoint_minus_pt hm α β f g q)

private lemma norm_sq_diracVac_create_eq {m : ℝ} (hm : 0 < m) (isAnti : Bool)
    (spinor : (Fin 3 → ℝ) → Fin 2 → ℂ) (f : TestFn4D)
    (hmem : ∀ s : Fin 2, MemLp (fun q => spinor q s * fourierOnShell hm f q) 2 (onShellMeasure m)) :
    ‖fermionicDomEmbed m (fermiCreate m (diracModeLp m isAnti hmem) (diracVac m))‖ ^ 2 =
      ∑ s : Fin 2, ∫ q : Fin 3 → ℝ, ‖spinor q s * fourierOnShell hm f q‖ ^ 2 ∂(onShellMeasure m) := by
  have h1 : ‖fermionicDomEmbed m (fermiCreate m (diracModeLp m isAnti hmem) (diracVac m))‖ ^ 2 =
      (⟪diracModeLp m isAnti hmem, diracModeLp m isAnti hmem⟫_ℂ).re := by
    have hself : ‖fermionicDomEmbed m (fermiCreate m (diracModeLp m isAnti hmem) (diracVac m))‖ ^ 2 =
        (⟪fermionicDomEmbed m (fermiCreate m (diracModeLp m isAnti hmem) (diracVac m)),
          fermionicDomEmbed m (fermiCreate m (diracModeLp m isAnti hmem) (diracVac m))⟫_ℂ).re := by
      rw [inner_self_eq_norm_sq_to_K]; simp [sq]
    rw [hself, fermionicDomEmbed_inner, fockInner_createOp_left, fockInner_vac_annihil_create]
  rw [h1, inner_diracModeLp_same, Complex.re_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hi : Integrable (fun p : Fin 3 → ℝ => star (spinor p s * fourierOnShell hm f p) * (spinor p s * fourierOnShell hm f p)) (onShellMeasure m) :=
    (hmem s).star.integrable_mul (hmem s)
  change Complex.reCLM (∫ p : Fin 3 → ℝ, star (spinor p s * fourierOnShell hm f p) * (spinor p s * fourierOnShell hm f p) ∂(onShellMeasure m)) = _
  rw [← Complex.reCLM.integral_comp_comm hi]
  exact integral_congr_ae (ae_of_all _ fun q => by
    dsimp only; rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.reCLM_apply, Complex.ofReal_re])
private lemma diracModeLp_add_fourier {m : ℝ} (hm : 0 < m) (isAnti : Bool)
    (spinor : (Fin 3 → ℝ) → Fin 2 → ℂ) (f g : TestFn4D)
    (hf : ∀ s, MemLp (fun q => spinor q s * fourierOnShell hm f q) 2 (onShellMeasure m))
    (hg : ∀ s, MemLp (fun q => spinor q s * fourierOnShell hm g q) 2 (onShellMeasure m))
    (hfg : ∀ s, MemLp (fun q => spinor q s * fourierOnShell hm (f + g) q) 2 (onShellMeasure m)) :
    diracModeLp m isAnti hfg = diracModeLp m isAnti hf + diracModeLp m isAnti hg := Lp.ext <| by
  filter_upwards [(memLp_diracSectorFn isAnti hfg).coeFn_toLp, Lp.coeFn_add (diracModeLp m isAnti hf) (diracModeLp m isAnti hg),
    (memLp_diracSectorFn isAnti hf).coeFn_toLp, (memLp_diracSectorFn isAnti hg).coeFn_toLp] with x h1 ha h2 h3
  rw [ha, Pi.add_apply]; change (MemLp.toLp _ _) x = (MemLp.toLp _ _) x + (MemLp.toLp _ _) x
  rw [h1, h2, h3]; unfold diracSectorFn; split_ifs
  · dsimp only
    have hf4 : fourierOnShell hm (⇑f + ⇑g) x.2.2 = fourierOnShell hm f x.2.2 + fourierOnShell hm g x.2.2 := by
      have hint (u : TestFn4D) : Integrable (fun y : Momentum => Complex.exp (I * (minkDot (onShellFourMom hm x.2.2) y : ℂ)) * u y) volume :=
        u.integrable.norm.mono' ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (by unfold minkDot; fun_prop)))).aestronglyMeasurable.mul u.continuous.aestronglyMeasurable)
          (ae_of_all _ fun y => by change ‖Complex.exp _ * u y‖ ≤ _; rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul])
      unfold fourierOnShell fourier4D; rw [← integral_add (hint f) (hint g)]
      exact integral_congr_ae (ae_of_all _ fun y => by simp [mul_add])
    rw [hf4, mul_add]
  · simp
private lemma schwartz_l1_clm_tendsto_zero (K : ℝ) :
    Tendsto (fun f : TestFn4D => K * ‖((SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure Momentum)).comp schwartzSpatialDiffCLM) f‖) (𝓝 0) (𝓝 0) := by
  let L := (SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure Momentum)).comp schwartzSpatialDiffCLM
  have ht : Tendsto (fun f : TestFn4D => K * ‖L f‖) (𝓝 0) (𝓝 (K * ‖L 0‖)) := (continuous_const.mul (continuous_norm.comp L.continuous)).tendsto 0
  have hL0 : L 0 = 0 := map_zero L
  rw [hL0, norm_zero, mul_zero] at ht; exact ht
private def diracVacAddHom {m : ℝ} (hm : 0 < m) (isAnti : Bool)
    (spinor : (Fin 3 → ℝ) → Fin 2 → ℂ)
    (hmem : ∀ f : TestFn4D, ∀ s : Fin 2, MemLp (fun q => spinor q s * fourierOnShell hm f q) 2 (onShellMeasure m)) :
    TestFn4D →+ FermionicFockHilbert m where
  toFun f := fermionicDomEmbed m (fermiCreate m (diracModeLp m isAnti (hmem f)) (diracVac m))
  map_zero' := by
    have h0 : diracModeLp m isAnti (hmem 0) = 0 := Lp.ext <| by
      filter_upwards [(memLp_diracSectorFn isAnti (hmem 0)).coeFn_toLp, Lp.coeFn_zero ℂ 2 (diracModeMeasure m)] with x hx hz
      change (MemLp.toLp _ _) x = _; rw [hx, hz]; unfold diracSectorFn; split_ifs <;> simp [fourierOnShell, fourier4D]
    have hf0 : fermiCreate m (0 : Lp ℂ 2 (diracModeMeasure m)) (diracVac m) = 0 := by
      simpa using fermiCreate_finsetSum (∅ : Finset (Fin 1)) m (fun _ => 0) (diracVac m)
    rw [h0, hf0, map_zero]
  map_add' f g := by rw [← map_add, diracModeLp_add_fourier hm isAnti spinor f g (hmem f) (hmem g) (hmem (f + g)), fermiCreate_add]
private lemma norm_diracVacAddHom_le {m : ℝ} (hm : 0 < m) (isAnti : Bool)
    (spinor : (Fin 3 → ℝ) → Fin 2 → ℂ)
    (hmem : ∀ f : TestFn4D, ∀ s : Fin 2, MemLp (fun q => spinor q s * fourierOnShell hm f q) 2 (onShellMeasure m))
    (hspin : ∀ q s, ‖spinor q s‖ ^ 2 ≤ 2 * omegaMass m q) (f : TestFn4D) :
    ‖diracVacAddHom hm isAnti spinor hmem f‖ ≤
      Real.sqrt (4 * (m ^ 2 + 1) * ∫ q : Fin 3 → ℝ, ∏ i : Fin 3, (1 + q i ^ 2)⁻¹ ∂(onShellMeasure m)) *
        ‖((SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure Momentum)).comp schwartzSpatialDiffCLM) f‖ := by
  let L := (SchwartzMap.toLpCLM ℂ ℂ 1 (volume : Measure Momentum)).comp schwartzSpatialDiffCLM
  set K : ℝ := Real.sqrt (4 * (m ^ 2 + 1) * ∫ q : Fin 3 → ℝ, ∏ i : Fin 3, (1 + q i ^ 2)⁻¹ ∂(onShellMeasure m))
  have hbd : ‖diracVacAddHom hm isAnti spinor hmem f‖ ^ 2 ≤ K ^ 2 * (∫ x : Momentum, ‖schwartzSpatialDiffCLM f x‖) ^ 2 := by
    change ‖fermionicDomEmbed m (fermiCreate m (diracModeLp m isAnti (hmem f)) (diracVac m))‖ ^ 2 ≤ _
    rw [norm_sq_diracVac_create_eq hm isAnti spinor f (hmem f),
      Real.sq_sqrt (mul_nonneg (by positivity) (integral_nonneg fun q => Finset.prod_nonneg fun i _ => by positivity))]
    calc ∑ s : Fin 2, ∫ q : Fin 3 → ℝ, ‖spinor q s * fourierOnShell hm f q‖ ^ 2 ∂(onShellMeasure m)
        ≤ ∑ _s : Fin 2, ∫ q : Fin 3 → ℝ, 2 * (m ^ 2 + 1) * (∫ x, ‖schwartzSpatialDiffCLM f x‖) ^ 2 * ∏ i : Fin 3, (1 + q i ^ 2)⁻¹ ∂(onShellMeasure m) :=
          Finset.sum_le_sum fun s _ => integral_mono ((hmem f s).norm.integrable_sq) ((integrable_prod_inv_one_add_sq_onShell hm).const_mul _) fun q => by
            rw [norm_mul, mul_pow]; exact (mul_le_mul_of_nonneg_right (hspin q s) (sq_nonneg _)).trans (omegaMass_mul_norm_sq_fourierOnShell_le hm f q)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, integral_const_mul]; ring
  have hL : ∫ x : Momentum, ‖schwartzSpatialDiffCLM f x‖ = ‖L f‖ := by
    change ∫ x : Momentum, ‖schwartzSpatialDiffCLM f x‖ = ‖(schwartzSpatialDiffCLM f).toLp 1 volume‖
    rw [L1.norm_eq_integral_norm]; exact integral_congr_ae (((schwartzSpatialDiffCLM f).coeFn_toLp 1 volume).mono fun x hx => congr_arg norm hx.symm)
  have hsq : ‖diracVacAddHom hm isAnti spinor hmem f‖ ^ 2 ≤ (K * ‖L f‖) ^ 2 := by rw [mul_pow, ← hL]; exact hbd
  nlinarith [norm_nonneg (diracVacAddHom hm isAnti spinor hmem f),
    mul_nonneg (Real.sqrt_nonneg (4 * (m ^ 2 + 1) * ∫ q : Fin 3 → ℝ, ∏ i : Fin 3, (1 + q i ^ 2)⁻¹ ∂(onShellMeasure m))) (norm_nonneg (L f))]
private lemma continuous_diracVac_create {m : ℝ} (hm : 0 < m) (isAnti : Bool)
    (spinor : (Fin 3 → ℝ) → Fin 2 → ℂ)
    (hmem : ∀ f : TestFn4D, ∀ s : Fin 2, MemLp (fun q => spinor q s * fourierOnShell hm f q) 2 (onShellMeasure m))
    (hspin : ∀ q s, ‖spinor q s‖ ^ 2 ≤ 2 * omegaMass m q) :
    Continuous fun f : TestFn4D => fermionicDomEmbed m (fermiCreate m (diracModeLp m isAnti (hmem f)) (diracVac m)) :=
  continuous_of_continuousAt_zero (diracVacAddHom hm isAnti spinor hmem) <| by
    rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
    exact squeeze_zero (fun _ => norm_nonneg _) (norm_diracVacAddHom_le hm isAnti spinor hmem hspin) (schwartz_l1_clm_tendsto_zero _)
/-- **Schwartz Continuity of the Dirac Vacuum Maps** `f ↦ ψ_α(f) Ω` and `f ↦ ψ_α†(f) Ω`. -/
theorem diracDomainOp_vac_continuous {m : ℝ} (hm : 0 < m) (α : Fin 4) :
    Continuous (fun f : TestFn4D => (diracDomainOp hm α f ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m)) := by
  rw [show (fun f : TestFn4D => (diracDomainOp hm α f ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m)) = _ from
    funext (diracDomainOp_vac_eq hm α)]
  exact continuous_diracVac_create hm true (fun q s => vSpinor hm q s α) (fun f => memLp_vSpinor_mul_fourierOnShell hm f α) (fun q s => norm_sq_vSpinor_le hm q s α)
theorem diracAdjDomainOp_vac_continuous {m : ℝ} (hm : 0 < m) (α : Fin 4) :
    Continuous (fun f : TestFn4D => (diracAdjDomainOp hm α f ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m)) := by
  rw [show (fun f : TestFn4D => (diracAdjDomainOp hm α f ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m)) = _ from
    funext (diracAdjDomainOp_vac_eq hm α)]
  exact continuous_diracVac_create hm false (fun q s => star (uSpinor hm q s α)) (fun f => memLp_uSpinor_mul_fourierOnShell hm f α)
    (fun q s => by rw [norm_star]; exact norm_sq_uSpinor_le hm q s α)

/-- **Genuine Infinite-Dimensional 4D Free Massive Dirac `RealSpectralWightmanField4D` (`m > 0`).** -/
def freeDiracRealSpectralField {m : ℝ} (hm : 0 < m) : RealSpectralWightmanField4D diracSpinorRep4D (FermionicFockHilbert m) where
  U := fermionicFockPoincareRep hm; U_trans_cont := fermionicFockPoincareRep_trans_continuous hm
  spectral_condition := fermionicFockPoincareRep_spectral_condition hm
  Ω := fermionicFockVac m; Ω_norm := fermionicFockVac_norm m; Ω_inv := fermionicFockVac_inv hm
  domain := fermionicFockDomain m; domain_dense := fermionicFockDomain_dense m
  Ω_mem_domain := fermionicFockVac_mem_domain m; domain_poincare_inv := fun g _ h => fermionicFockDomain_poincare_inv hm g h
  field := diracDomainOp hm; fieldAdj := diracAdjDomainOp hm
  field_adj_inner := diracDomainOp_adj hm; poincare_covariant := diracDomainOp_poincare_covariant hm
  spec_plus := freeDiracRealSpectralPlus hm; spec_minus := freeDiracRealSpectralMinus hm
  twoPoint_integrable_plus := integrable_dirac_twoPoint_plus hm; twoPoint_integrable_minus := integrable_dirac_twoPoint_minus hm
  twoPoint_inner_plus := diracAdjDomainOp_vac_inner hm; twoPoint_inner_minus := diracDomainOp_vac_inner hm
/-- **Genuine Infinite-Dimensional 4D Free Massive Dirac `WightmanField4D` (`m > 0`).** -/
def freeDiracWightmanField {m : ℝ} (hm : 0 < m) : WightmanField4D diracSpinorRep4D (FermionicFockHilbert m) :=
  (freeDiracRealSpectralField hm).toWightmanField4D isHolomorphicSpinorRep_dirac

/-! ### Section 3: Microcausality, Non-Triviality, Fermionic Spin–Statistics, & Master Theorem -/

/-- Exact operator-level spacelike anticommutativity on `fermionicFockDomain m`. -/
theorem freeDiracRealSpectralField_anticomm {m : ℝ} (hm : 0 < m) : RealOpSpacelikeAnticomm (freeDiracRealSpectralField hm) :=
  fun α β f g hsep ψ => diracDomainOp_spacelike_anticomm hm α β f g hsep ψ
private lemma diracNegProj_gamma0_00_re {m : ℝ} (hm : 0 < m) (q : Fin 3 → ℝ) :
    ((diracNegProj hm q * diracGamma 0) 0 0).re = omegaMass m q + q 2 := by
  simp [diracNegProj, diracSlash, diracGamma, block4, pauliSigma, pauliSigmaBar, etaDiag, Matrix.mul_apply, Fin.sum_univ_four, onShellFourMom_zero, onShellFourMom_three]
private lemma exists_bump_fourierOnShell_zero_ne {m : ℝ} (hm : 0 < m) : ∃ f₀ : TestFn4D, fourierOnShell hm f₀ 0 ≠ 0 := by
  have hr : 0 < min 1 (Real.pi / (4 * m)) := lt_min zero_lt_one (by positivity)
  let f₀ : TestFn4D := bumpTestFn 0 hr; refine ⟨f₀, fun h0 => ?_⟩
  have hre0 : (fourierOnShell hm f₀ 0).re = 0 := by rw [h0, Complex.zero_re]
  have hint_ph : Integrable (fun x : Momentum => Complex.exp (I * (minkDot (onShellFourMom hm 0) x : ℂ)) * f₀ x) volume :=
    f₀.integrable.norm.mono' ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      (by unfold minkDot; fun_prop)))).aestronglyMeasurable.mul f₀.continuous.aestronglyMeasurable)
      (ae_of_all _ fun x => by change ‖Complex.exp _ * f₀ x‖ ≤ _; rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul])
  have hge : Real.cos (Real.pi / 4) * ∫ x : Momentum, (f₀ x).re ≤ (fourierOnShell hm f₀ 0).re := by
    change _ ≤ Complex.reCLM (∫ x : Momentum, Complex.exp (I * (minkDot (onShellFourMom hm 0) x : ℂ)) * f₀ x)
    rw [← Complex.reCLM.integral_comp_comm hint_ph, ← integral_const_mul]
    refine integral_mono ((Complex.reCLM.integrable_comp f₀.integrable).const_mul _) (Complex.reCLM.integrable_comp hint_ph) fun x => ?_
    have hdot : minkDot (onShellFourMom hm 0) x = m * x 0 := by
      unfold minkDot; simp [onShellFourMom_zero, onShellFourMom_one, onShellFourMom_two, onShellFourMom_three, omegaMass, massShellEnergy, Real.sqrt_sq hm.le]
    have hnn := bumpTestFn_nonneg 0 hr x
    have hre_pt : (Complex.exp (I * (minkDot (onShellFourMom hm 0) x : ℂ)) * f₀ x).re = Real.cos (m * x 0) * (f₀ x).re := by
      rw [hdot, Complex.mul_re, hnn.2, mul_zero, sub_zero, mul_comm I, Complex.exp_ofReal_mul_I_re]
    change Real.cos (Real.pi / 4) * (f₀ x).re ≤ _; rw [Complex.reCLM_apply, hre_pt]
    by_cases hfx : f₀ x = 0; · simp [hfx]
    · have hmem := bumpTestFn_tsupport_subset 0 hr (subset_tsupport _ hfx); rw [Metric.mem_closedBall, dist_zero_right] at hmem
      have hx0 : |x 0| ≤ Real.pi / (4 * m) := (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0 : |x 0| ≤ ‖x‖).trans (hmem.trans (min_le_right _ _))
      have habs : |m * x 0| ≤ Real.pi / 4 := by rw [abs_mul, abs_of_pos hm]; exact (mul_le_mul_of_nonneg_left hx0 hm.le).trans (by field_simp [hm.ne']; linarith)
      have hcos : Real.cos (Real.pi / 4) ≤ Real.cos (m * x 0) := by
        rw [← Real.cos_abs (m * x 0)]; exact Real.strictAntiOn_cos.antitoneOn ⟨abs_nonneg _, habs.trans (by linarith [Real.pi_pos])⟩ ⟨by positivity, by linarith [Real.pi_pos]⟩ habs
      exact mul_le_mul_of_nonneg_right hcos hnn.1
  linarith [mul_pos (show 0 < Real.cos (Real.pi / 4) by rw [Real.cos_pi_div_four]; positivity) (bumpTestFn_integral_pos 0 hr)]
private lemma diracDomainOp_vac_nontrivial {m : ℝ} (hm : 0 < m) :
    ∃ f₀ : TestFn4D, 0 < ‖(diracDomainOp hm 0 f₀ ⟨fermionicFockVac m, fermionicFockVac_mem_domain m⟩ : FermionicFockHilbert m)‖ := by
  obtain ⟨f₀, hf0_ne⟩ := exists_bump_fourierOnShell_zero_ne hm; refine ⟨f₀, ?_⟩; by_contra hnot
  have hnorm0 : ‖fermionicDomEmbed m (fermiCreate m (diracModeLp m true (memLp_vSpinor_mul_fourierOnShell hm f₀ 0)) (diracVac m))‖ = 0 :=
    (congr_arg norm (diracDomainOp_vac_eq hm 0 f₀)).symm.trans (le_antisymm (not_lt.mp hnot) (norm_nonneg _))
  have hsum0 : ∑ s : Fin 2, ∫ q : Fin 3 → ℝ, ‖vSpinor hm q s 0 * fourierOnShell hm f₀ q‖ ^ 2 ∂(onShellMeasure m) = 0 := by
    rw [← norm_sq_diracVac_create_eq hm true (fun q s => vSpinor hm q s 0) f₀ (memLp_vSpinor_mul_fourierOnShell hm f₀ 0), hnorm0, zero_pow two_ne_zero]
  have hdiag (q : Fin 3 → ℝ) : ∑ s : Fin 2, ‖vSpinor hm q s 0 * fourierOnShell hm f₀ q‖ ^ 2 = (omegaMass m q + q 2) * ‖fourierOnShell hm f₀ q‖ ^ 2 := by
    have h00 : ∑ s : Fin 2, ‖vSpinor hm q s 0‖ ^ 2 = omegaMass m q + q 2 := by
      have hc := congr_arg Complex.re (diracMassShellDensityMinus_eq_sum_v hm q 0 0)
      rw [diracMassShellDensityMinus_onShell, Complex.re_sum, diracNegProj_gamma0_00_re hm q] at hc
      rw [hc]; exact Finset.sum_congr rfl fun s _ => by rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
    rw [← h00, Finset.sum_mul]; exact Finset.sum_congr rfl fun s _ => by rw [norm_mul, mul_pow]
  have hpos_w (q : Fin 3 → ℝ) : 0 < omegaMass m q + q 2 := by
    have hsq := onShellFourMom_minkNormSq hm q; rw [minkNormSq_eq, onShellFourMom_zero, onShellFourMom_one, onShellFourMom_two, onShellFourMom_three] at hsq
    nlinarith [massShellEnergy_pos hm q, sq_nonneg (q 0), sq_nonneg (q 1), sq_pos_of_pos hm]
  have hf_ae0 : ∀ᵐ q ∂(onShellMeasure m), ‖fourierOnShell hm f₀ q‖ ^ 2 = 0 := by
    rw [← integral_finsetSum _ fun s _ => (memLp_vSpinor_mul_fourierOnShell hm f₀ 0 s).norm.integrable_sq] at hsum0
    have hae := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun q => Finset.sum_nonneg fun _ _ => sq_nonneg _)
      (integrable_finsetSum _ fun s _ => (memLp_vSpinor_mul_fourierOnShell hm f₀ 0 s).norm.integrable_sq)).mp hsum0
    exact hae.mono fun q hq => by dsimp only [Pi.zero_apply] at hq ⊢; rw [hdiag q] at hq; exact (mul_eq_zero.mp hq).resolve_left (hpos_w q).ne'
  have hvol0 : (fun q : Fin 3 → ℝ => ‖fourierOnShell hm f₀ q‖ ^ 2) =ᵐ[volume] 0 := by
    rw [onShellMeasure, lorentzInvMeasure, ae_withDensity_iff ((continuous_invEnergyDensity hm).measurable.ennreal_ofReal)] at hf_ae0
    exact hf_ae0.mono fun q hq => hq (ENNReal.ofReal_pos.mpr (invEnergyDensity_pos hm q)).ne'
  have hcont_f : Continuous fun q : Fin 3 → ℝ => ‖fourierOnShell hm f₀ q‖ ^ 2 :=
    (((continuous_minkFourier_d I (by simp) f₀).comp (continuous_onShellFourMom hm)).congr (fun q => minkFourierPos_eq_fourier4D f₀ (onShellFourMom hm q))).norm.pow 2
  have h0_eq : ‖fourierOnShell hm f₀ 0‖ ^ 2 = 0 := by
    by_contra hne; exact ((isOpen_ne.preimage hcont_f).measure_pos volume ⟨0, hne⟩).ne' (ae_iff.mp hvol0)
  exact hf0_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp h0_eq))
/-- Strict non-triviality: there exists a Schwartz test function `f₀` with `0 < ‖ψ₀(f₀) Ω‖`. -/
theorem freeDiracRealSpectralField_nontrivial {m : ℝ} (hm : 0 < m) :
    ∃ f₀ : TestFn4D, 0 < ‖((freeDiracRealSpectralField hm).field 0 f₀
      ⟨(freeDiracRealSpectralField hm).Ω, (freeDiracRealSpectralField hm).Ω_mem_domain⟩ : FermionicFockHilbert m)‖ :=
  diracDomainOp_vac_nontrivial hm
/-- **Direct Operator-Locality Spin–Statistics Obstruction on the 4D Free Massive Dirac Field:**
rules out `RealOpSpacelikeComm` directly via `spin_statistics_4d_from_op_locality_fermion`. -/
theorem freeDiracRealSpectralField_not_comm_by_spin_statistics {m : ℝ} (hm : 0 < m) :
    ¬ RealOpSpacelikeComm (freeDiracRealSpectralField hm) := by
  intro hcomm; obtain ⟨f₀, hpos⟩ := freeDiracRealSpectralField_nontrivial hm
  have hzero := (spin_statistics_4d_from_op_locality_fermion isHolomorphicSpinorRep_dirac
    (freeDiracRealSpectralField hm) ⟨0, rfl⟩ hcomm 0 f₀).1
  rw [hzero, ZeroMemClass.coe_zero, norm_zero] at hpos; exact lt_irrefl 0 hpos
/-- **4D Free Massive Dirac Wightman & Spin–Statistics Master Theorem.** -/
theorem free_dirac_wightman_instance_4d_master {m : ℝ} (hm : 0 < m) :
    CompleteSpace (FermionicFockHilbert m) ∧ ¬ FiniteDimensional ℂ (FermionicFockHilbert m) ∧
    (snagCovariantMomentumPVM (freeDiracRealSpectralField hm).U (freeDiracRealSpectralField hm).U_trans_cont).E ClosedForwardCone = 1 ∧
    ‖(freeDiracRealSpectralField hm).Ω‖ = 1 ∧
    (∀ g : PoincareCover, (freeDiracRealSpectralField hm).U g (freeDiracRealSpectralField hm).Ω = (freeDiracRealSpectralField hm).Ω) ∧
    (∃ ψ : FermionicFockHilbert m, ‖ψ‖ = 1 ∧ ⟪(freeDiracRealSpectralField hm).Ω, ψ⟫_ℂ = 0) ∧
    RealOpSpacelikeAnticomm (freeDiracRealSpectralField hm) ∧
    (∃ f₀ : TestFn4D, 0 < ‖((freeDiracRealSpectralField hm).field 0 f₀
      ⟨(freeDiracRealSpectralField hm).Ω, (freeDiracRealSpectralField hm).Ω_mem_domain⟩ : FermionicFockHilbert m)‖) ∧
    ¬ RealOpSpacelikeComm (freeDiracRealSpectralField hm) ∧
    (∀ α : Fin 4, Continuous (fun f : TestFn4D => ((freeDiracRealSpectralField hm).field α f
      ⟨(freeDiracRealSpectralField hm).Ω, (freeDiracRealSpectralField hm).Ω_mem_domain⟩ : FermionicFockHilbert m))) ∧
    (∀ α : Fin 4, Continuous (fun f : TestFn4D => ((freeDiracRealSpectralField hm).fieldAdj α f
      ⟨(freeDiracRealSpectralField hm).Ω, (freeDiracRealSpectralField hm).Ω_mem_domain⟩ : FermionicFockHilbert m))) ∧
    Nonempty (WightmanField4D diracSpinorRep4D (FermionicFockHilbert m)) :=
  ⟨fermionicFockHilbert_complete m, fermionicFockHilbert_infiniteDimensional hm,
   (freeDiracRealSpectralField hm).spectral_condition, (freeDiracRealSpectralField hm).Ω_norm,
   (freeDiracRealSpectralField hm).Ω_inv, let ⟨ψ, ho, hn⟩ := exists_unit_orth_to_fermionicFockVac hm; ⟨ψ, hn, ho⟩,
   freeDiracRealSpectralField_anticomm hm, freeDiracRealSpectralField_nontrivial hm,
   freeDiracRealSpectralField_not_comm_by_spin_statistics hm,
   diracDomainOp_vac_continuous hm, diracAdjDomainOp_vac_continuous hm, ⟨freeDiracWightmanField hm⟩⟩

end
end EverythingIsALie.Spacetime.Wightman
