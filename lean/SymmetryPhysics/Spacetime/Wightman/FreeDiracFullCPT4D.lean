/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.FreeDiracFullCPT4DBase
import SymmetryPhysics.Spacetime.Wightman.FreeScalarFullCPT4D

/-!
# Full Domain-Wide Dirac Field CPT Law, All-`n` Vacuum CPT, & Master Witness (`m > 0`)

Completes the constructive antiunitary CPT theorem for the full local 4D free massive Dirac
quantum field (`freeDiracWightmanField hm`, `m > 0`) on `FermionicFockHilbert m`:

1. **Full Domain-Wide Dirac Field Operator CPT Laws (`freeDiracCPT_field`, `freeDiracCPT_fieldAdj`):**
   With `Θ = freeDiracCPT hm` (`Θ² = (-1)^F`) and `diracCPTMat = i γ₅`,
   `Θ (ψ_α(f) ψ) = ∑ β, (i γ₅)_{α β} • ψ_β†(cptTestFn f) (Θ ψ)` and
   `Θ (ψ_α†(f) ψ) = ∑ β, (-i γ₅)_{α β} • ψ_β(cptTestFn f) (Θ ψ)` on `fermionicFockDomain m`.
2. **All-`n` Vacuum Expectation CPT Corollaries & Charge Selection:**
   Derives direct antiunitary `cptTestFn` all-`n` vacuum CPT (`cptWordEval F I gamma5`),
   reversed Wightman all-`n` CPT with `gamma5`, exact `U(1)` charge selection
   (`wordCharge b ≠ 0 → ⟪Ω, evalWord F w⟫ = 0`), the fermionic-reversal `(-1)^{n(n-1)/2}` form
   with `diracHoloCPTMat`, and verbatim `cptTestFn` reversal for real test functions.
3. **Strict Non-Vacuity & Master Witness (`freeDiracWightmanField_full_local_cpt_witness`):**
   Bundles infinite-dimensionality, `OpSpacelikeAnticomm`, `¬ RealOpSpacelikeComm`, the SNAG
   forward-cone spectral condition, strict non-triviality (`0 < ‖ψ_0(f₀) Ω‖`, nonzero 2-point
   correlator, `Θ² = (-1)^F ≠ 1` on 1-particle states), and all CPT laws for `Θ = freeDiracCPT hm`.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology
open _root_.Complex hiding eta
open scoped Classical Matrix InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Full Domain-Wide Dirac Field Operator CPT Laws -/

private lemma fourier4D_cptTestFn_dirac (f : TestFn4D) (p : Momentum) :
    fourier4D (cptTestFn f) p = star (fourier4D f p) := by
  unfold fourier4D
  rw [show star (∫ x : Momentum, Complex.exp (I * (minkDot p x : ℂ)) * f x) =
      ∫ x : Momentum, star (Complex.exp (I * (minkDot p x : ℂ)) * f x) by
    simpa [Complex.star_def] using (Complex.conjCLE.integral_comp_comm
      (φ := fun x : Momentum => Complex.exp (I * (minkDot p x : ℂ)) * f x)).symm,
    ← MeasureTheory.integral_neg_eq_self]
  refine integral_congr_ae (ae_of_all _ fun x => ?_); dsimp only
  rw [cptTestFn_apply, neg_neg, Complex.star_def, map_mul, ← Complex.exp_conj,
    map_mul, Complex.conj_I, Complex.conj_ofReal, ← Complex.star_def]
  congr 2; have hneg : minkDot p (-x) = -minkDot p x := by simp [minkDot]; ring
  rw [hneg]; push_cast; ring

private lemma conjTestFn_cptTestFn_comm_dirac (f : TestFn4D) :
    conjTestFn (cptTestFn f) = cptTestFn (conjTestFn f) := by ext x; simp [conjTestFn_apply, cptTestFn_apply]

private lemma diracOneParticleCPTFamily_uMode {m : ℝ} (hm : 0 < m) (u : ℂ) (hu : ‖u‖ = 1) (α : Fin 4) (f : TestFn4D) :
    diracOneParticleCPTFamily m u hu (diracModeLp m false (memLp_uSpinor_mul_fourierOnShell hm f α)) =
      ∑ β : Fin 4, (star u * gamma5 α β) • diracModeLp m true (memLp_vSpinor_mul_fourierOnShell hm (cptTestFn f) β) := by
  apply Lp.ext
  filter_upwards [diracOneParticleCPTFamily_coeFn m u hu (diracModeLp m false (memLp_uSpinor_mul_fourierOnShell hm f α)),
    (measurePreserving_diracModeFlip m).quasiMeasurePreserving.ae (memLp_diracSectorFn false (memLp_uSpinor_mul_fourierOnShell hm f α)).coeFn_toLp,
    lp_fin4_sum_coeFn (fun β => star u * gamma5 α β) (fun β => diracModeLp m true (memLp_vSpinor_mul_fourierOnShell hm (cptTestFn f) β)),
    ae_all_iff.mpr fun β : Fin 4 => (memLp_diracSectorFn true (memLp_vSpinor_mul_fourierOnShell hm (cptTestFn f) β)).coeFn_toLp]
    with x h1 h2 hR hβ
  rw [h1, hR]
  have h2' : diracModeLp m false (memLp_uSpinor_mul_fourierOnShell hm f α) (diracModeFlip x) =
      diracSectorFn false (fun s q => star (uSpinor hm q s α) * fourierOnShell hm f q) (diracModeFlip x) := h2
  have hR' : ∑ β : Fin 4, (star u * gamma5 α β) * diracModeLp m true (memLp_vSpinor_mul_fourierOnShell hm (cptTestFn f) β) x =
      ∑ β : Fin 4, (star u * gamma5 α β) * diracSectorFn true (fun s q => vSpinor hm q s β * fourierOnShell hm (cptTestFn f) q) x :=
    Finset.sum_congr rfl fun β _ => congr_arg _ (hβ β)
  rw [h2', hR']; unfold diracSectorFn diracModeFlip; dsimp only
  cases hx : x.1
  · simp
  · simp only [Bool.not_true, ↓reduceIte, diracModeCPTPhase, star_mul', star_star]
    have hfour : star (fourierOnShell hm f x.2.2) = fourierOnShell hm (cptTestFn f) x.2.2 :=
      (fourier4D_cptTestFn_dirac f (onShellFourMom hm x.2.2)).symm
    have hsp : uSpinor hm x.2.2 x.2.1 α = -∑ β : Fin 4, gamma5 α β * vSpinor hm x.2.2 x.2.1 β :=
      (neg_eq_iff_eq_neg.mpr (sum_gamma5_vSpinor hm x.2.2 x.2.1 α)).symm
    rw [hfour, hsp, neg_mul (∑ β : Fin 4, _), neg_mul_neg, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by ring

private lemma diracOneParticleCPTFamily_vMode {m : ℝ} (hm : 0 < m) (u : ℂ) (hu : ‖u‖ = 1) (α : Fin 4) (f : TestFn4D) :
    diracOneParticleCPTFamily m u hu (diracModeLp m true (memLp_vSpinor_mul_fourierOnShell hm f α)) =
      ∑ β : Fin 4, (u * gamma5 α β) • diracModeLp m false (memLp_uSpinor_mul_fourierOnShell hm (cptTestFn f) β) := by
  apply Lp.ext
  filter_upwards [diracOneParticleCPTFamily_coeFn m u hu (diracModeLp m true (memLp_vSpinor_mul_fourierOnShell hm f α)),
    (measurePreserving_diracModeFlip m).quasiMeasurePreserving.ae (memLp_diracSectorFn true (memLp_vSpinor_mul_fourierOnShell hm f α)).coeFn_toLp,
    lp_fin4_sum_coeFn (fun β => u * gamma5 α β) (fun β => diracModeLp m false (memLp_uSpinor_mul_fourierOnShell hm (cptTestFn f) β)),
    ae_all_iff.mpr fun β : Fin 4 => (memLp_diracSectorFn false (memLp_uSpinor_mul_fourierOnShell hm (cptTestFn f) β)).coeFn_toLp]
    with x h1 h2 hR hβ
  rw [h1, hR]
  have h2' : diracModeLp m true (memLp_vSpinor_mul_fourierOnShell hm f α) (diracModeFlip x) =
      diracSectorFn true (fun s q => vSpinor hm q s α * fourierOnShell hm f q) (diracModeFlip x) := h2
  have hR' : ∑ β : Fin 4, (u * gamma5 α β) * diracModeLp m false (memLp_uSpinor_mul_fourierOnShell hm (cptTestFn f) β) x =
      ∑ β : Fin 4, (u * gamma5 α β) * diracSectorFn false (fun s q => star (uSpinor hm q s β) * fourierOnShell hm (cptTestFn f) q) x :=
    Finset.sum_congr rfl fun β _ => congr_arg _ (hβ β)
  rw [h2', hR']; unfold diracSectorFn diracModeFlip; dsimp only
  cases hx : x.1
  · simp only [Bool.not_false, ↓reduceIte, diracModeCPTPhase, Bool.false_eq_true, star_mul']
    have hfour : star (fourierOnShell hm f x.2.2) = fourierOnShell hm (cptTestFn f) x.2.2 :=
      (fourier4D_cptTestFn_dirac f (onShellFourMom hm x.2.2)).symm
    have hsp : star (vSpinor hm x.2.2 x.2.1 α) = -∑ β : Fin 4, gamma5 α β * star (uSpinor hm x.2.2 x.2.1 β) := by
      have h1 := congr_arg star (sum_gamma5_uSpinor hm x.2.2 x.2.1 α)
      simp only [star_sum, star_mul', star_neg, gamma5_real_entry] at h1; exact neg_eq_iff_eq_neg.mp h1.symm
    rw [hfour, hsp, neg_mul (∑ β : Fin 4, _), neg_mul_neg, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun β _ => by ring
  · simp

lemma diracDomCPTFamily_diracField {m : ℝ} (hm : 0 < m) (u : ℂ) (hu : ‖u‖ = 1) (α : Fin 4) (f : TestFn4D) (Φ : FermionicFockDom m) :
    diracDomCPTFamily m u hu (diracField hm α (schwartzToDiracTestFn hm f) Φ) =
      u • ∑ β : Fin 4, gamma5 α β • diracDagField hm β (cptTestFn f) (diracDomCPTFamily m u hu Φ) := by
  have hu_op : diracDomCPTFamily m u hu (bOp m ((schwartzToDiracTestFn hm f).mem_u α) Φ) =
      u • ∑ β : Fin 4, gamma5 α β • dOp m (memLp_vSpinor_mul_fourierOnShell hm (conjTestFn (cptTestFn f)) β) (diracDomCPTFamily m u hu Φ) := by
    change diracDomCPTFamily m u hu (fermiAnnihil m (diracModeLp m false (memLp_uSpinor_mul_fourierOnShell hm (conjTestFn f) α)) Φ) = _
    rw [diracDomCPTFamily_fermiAnnihil, diracOneParticleCPTFamily_uMode, fermiAnnihil_finsetSum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun β _ => by rw [fermiAnnihil_smul, star_mul', star_star, gamma5_real_entry, smul_smul, conjTestFn_cptTestFn_comm_dirac]
  have hv_op : diracDomCPTFamily m u hu (dDag m ((schwartzToDiracTestFn hm f).mem_v α) Φ) =
      u • ∑ β : Fin 4, gamma5 α β • bDag m (memLp_uSpinor_mul_fourierOnShell hm (cptTestFn f) β) (diracDomCPTFamily m u hu Φ) := by
    change diracDomCPTFamily m u hu (fermiCreate m (diracModeLp m true (memLp_vSpinor_mul_fourierOnShell hm f α)) Φ) = _
    rw [diracDomCPTFamily_fermiCreate, diracOneParticleCPTFamily_vMode, fermiCreate_finsetSum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun β _ => by rw [fermiCreate_smul, smul_smul]
  simp only [diracField, diracDagField, LinearMap.add_apply, map_add, hu_op, hv_op]
  refine DFinsupp.ext fun k => ?_; simp only [DFinsupp.add_apply, DFinsupp.smul_apply, DFinsupp.finsetSum_apply]
  rw [← smul_add, ← Finset.sum_add_distrib]
  exact congr_arg (u • ·) (Finset.sum_congr rfl fun β _ => by rw [← smul_add, add_comm])

lemma diracDomCPTFamily_diracDagField {m : ℝ} (hm : 0 < m) (u : ℂ) (hu : ‖u‖ = 1) (α : Fin 4) (f : TestFn4D) (Φ : FermionicFockDom m) :
    diracDomCPTFamily m u hu (diracDagField hm α f Φ) =
      star u • ∑ β : Fin 4, gamma5 α β • diracField hm β (schwartzToDiracTestFn hm (cptTestFn f)) (diracDomCPTFamily m u hu Φ) := by
  have hu_op : diracDomCPTFamily m u hu (bDag m (memLp_uSpinor_mul_fourierOnShell hm f α) Φ) =
      star u • ∑ β : Fin 4, gamma5 α β • dDag m ((schwartzToDiracTestFn hm (cptTestFn f)).mem_v β) (diracDomCPTFamily m u hu Φ) := by
    rw [diracDomCPTFamily_fermiCreate, diracOneParticleCPTFamily_uMode, fermiCreate_finsetSum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun β _ => by rw [fermiCreate_smul, smul_smul]; rfl
  have hv_op : diracDomCPTFamily m u hu (dOp m (memLp_vSpinor_mul_fourierOnShell hm (conjTestFn f) α) Φ) =
      star u • ∑ β : Fin 4, gamma5 α β • bOp m ((schwartzToDiracTestFn hm (cptTestFn f)).mem_u β) (diracDomCPTFamily m u hu Φ) := by
    rw [diracDomCPTFamily_fermiAnnihil, diracOneParticleCPTFamily_vMode, fermiAnnihil_finsetSum, Finset.smul_sum]
    exact Finset.sum_congr rfl fun β _ => by rw [fermiAnnihil_smul, star_mul', gamma5_real_entry, smul_smul, ← conjTestFn_cptTestFn_comm_dirac]; rfl
  simp only [diracField, diracDagField, LinearMap.add_apply, map_add, hu_op, hv_op]
  refine DFinsupp.ext fun k => ?_; simp only [DFinsupp.add_apply, DFinsupp.smul_apply, DFinsupp.finsetSum_apply]
  rw [← smul_add, ← Finset.sum_add_distrib]
  exact congr_arg (star u • ·) (Finset.sum_congr rfl fun β _ => by rw [← smul_add, add_comm])

private lemma fermionicDomEquiv_symm_cpt {m : ℝ} (hm : 0 < m) (u : ℂ) (hu : ‖u‖ = 1) (ψ : fermionicFockDomain m) :
    (fermionicDomEquiv m).symm ⟨freeDiracCPTFamily hm u hu ψ.1, freeDiracCPTFamily_mem_domain hm u hu ψ.2⟩ =
      diracDomCPTFamily m u hu ((fermionicDomEquiv m).symm ψ) :=
  fermionicDomEmbed_injective m ((fermionicFockDomain_coe_eq m _).symm.trans
    ((congr_arg (freeDiracCPTFamily hm u hu) (fermionicFockDomain_coe_eq m ψ)).trans (freeDiracCPTFamily_embed hm u hu _)))

private lemma fermionicDomEmbed_fin4_sum_cpt (m : ℝ) (c : Fin 4 → ℂ) (v : Fin 4 → FermionicFockDom m) :
    fermionicDomEmbed m (∑ β : Fin 4, c β • v β) = ∑ β : Fin 4, c β • fermionicDomEmbed m (v β) := by
  simp only [Fin.sum_univ_four, map_add, map_smul]

private lemma smul_sum_fin4 {E : Type*} [AddCommMonoid E] [Module ℂ E] (c : ℂ) (a : Fin 4 → ℂ) (v : Fin 4 → E) :
    c • ∑ β : Fin 4, a β • v β = ∑ β : Fin 4, (c * a β) • v β := by
  rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun β _ => smul_smul _ _ _

theorem freeDiracCPTFamily_domainOp {m : ℝ} (hm : 0 < m) (u : ℂ) (hu : ‖u‖ = 1)
    (α : Fin 4) (f : TestFn4D) (ψ : fermionicFockDomain m) :
    freeDiracCPTFamily hm u hu (diracDomainOp hm α f ψ : FermionicFockHilbert m) =
      u • ∑ β : Fin 4, gamma5 α β • (diracAdjDomainOp hm β (cptTestFn f)
        ⟨freeDiracCPTFamily hm u hu ψ.1, freeDiracCPTFamily_mem_domain hm u hu ψ.2⟩ : FermionicFockHilbert m) := by
  let Ψ' : fermionicFockDomain m := ⟨freeDiracCPTFamily hm u hu ψ.1, freeDiracCPTFamily_mem_domain hm u hu ψ.2⟩
  have hsymm := fermionicDomEquiv_symm_cpt hm u hu ψ
  calc freeDiracCPTFamily hm u hu (diracDomainOp hm α f ψ : FermionicFockHilbert m)
      = fermionicDomEmbed m (diracDomCPTFamily m u hu (diracField hm α (schwartzToDiracTestFn hm f) ((fermionicDomEquiv m).symm ψ))) :=
        freeDiracCPTFamily_embed hm u hu _
    _ = fermionicDomEmbed m (u • ∑ β : Fin 4, gamma5 α β • diracDagField hm β (cptTestFn f) (diracDomCPTFamily m u hu ((fermionicDomEquiv m).symm ψ))) :=
        congr_arg (fermionicDomEmbed m) (diracDomCPTFamily_diracField hm u hu α f _)
    _ = u • ∑ β : Fin 4, gamma5 α β • fermionicDomEmbed m (diracDagField hm β (cptTestFn f) (diracDomCPTFamily m u hu ((fermionicDomEquiv m).symm ψ))) :=
        ((fermionicDomEmbed m).map_smul u _).trans (congr_arg (u • ·) (fermionicDomEmbed_fin4_sum_cpt m (fun β => gamma5 α β) _))
    _ = u • ∑ β : Fin 4, gamma5 α β • fermionicDomEmbed m (diracDagField hm β (cptTestFn f) ((fermionicDomEquiv m).symm Ψ')) :=
        congr_arg (u • ·) (Finset.sum_congr rfl fun β _ =>
          congr_arg (gamma5 α β • ·) (congr_arg (fun Φ => fermionicDomEmbed m (diracDagField hm β (cptTestFn f) Φ)) hsymm.symm))
    _ = _ := rfl

theorem freeDiracCPTFamily_adjDomainOp {m : ℝ} (hm : 0 < m) (u : ℂ) (hu : ‖u‖ = 1)
    (α : Fin 4) (f : TestFn4D) (ψ : fermionicFockDomain m) :
    freeDiracCPTFamily hm u hu (diracAdjDomainOp hm α f ψ : FermionicFockHilbert m) =
      star u • ∑ β : Fin 4, gamma5 α β • (diracDomainOp hm β (cptTestFn f)
        ⟨freeDiracCPTFamily hm u hu ψ.1, freeDiracCPTFamily_mem_domain hm u hu ψ.2⟩ : FermionicFockHilbert m) := by
  let Ψ' : fermionicFockDomain m := ⟨freeDiracCPTFamily hm u hu ψ.1, freeDiracCPTFamily_mem_domain hm u hu ψ.2⟩
  have hsymm := fermionicDomEquiv_symm_cpt hm u hu ψ
  calc freeDiracCPTFamily hm u hu (diracAdjDomainOp hm α f ψ : FermionicFockHilbert m)
      = fermionicDomEmbed m (diracDomCPTFamily m u hu (diracDagField hm α f ((fermionicDomEquiv m).symm ψ))) :=
        freeDiracCPTFamily_embed hm u hu _
    _ = fermionicDomEmbed m (star u • ∑ β : Fin 4, gamma5 α β • diracField hm β (schwartzToDiracTestFn hm (cptTestFn f)) (diracDomCPTFamily m u hu ((fermionicDomEquiv m).symm ψ))) :=
        congr_arg (fermionicDomEmbed m) (diracDomCPTFamily_diracDagField hm u hu α f _)
    _ = star u • ∑ β : Fin 4, gamma5 α β • fermionicDomEmbed m (diracField hm β (schwartzToDiracTestFn hm (cptTestFn f)) (diracDomCPTFamily m u hu ((fermionicDomEquiv m).symm ψ))) :=
        ((fermionicDomEmbed m).map_smul (star u) _).trans (congr_arg (star u • ·) (fermionicDomEmbed_fin4_sum_cpt m (fun β => gamma5 α β) _))
    _ = star u • ∑ β : Fin 4, gamma5 α β • fermionicDomEmbed m (diracField hm β (schwartzToDiracTestFn hm (cptTestFn f)) ((fermionicDomEquiv m).symm Ψ')) :=
        congr_arg (star u • ·) (Finset.sum_congr rfl fun β _ =>
          congr_arg (gamma5 α β • ·) (congr_arg (fun Φ => fermionicDomEmbed m (diracField hm β (schwartzToDiracTestFn hm (cptTestFn f)) Φ)) hsymm.symm))
    _ = _ := rfl

/-- Full domain-wide CPT law for `freeDiracCPTFamily hm u hu` on `field` and `fieldAdj`. -/
theorem freeDiracCPTFamily_field {m : ℝ} (hm : 0 < m) (u : ℂ) (hu : ‖u‖ = 1)
    (α : Fin 4) (f : TestFn4D) (ψ : (freeDiracWightmanField hm).domain) :
    freeDiracCPTFamily hm u hu ((freeDiracWightmanField hm).field α f ψ : FermionicFockHilbert m) =
      u • ∑ β : Fin 4, gamma5 α β • ((freeDiracWightmanField hm).fieldAdj β (cptTestFn f)
        ⟨freeDiracCPTFamily hm u hu ψ.1, freeDiracCPTFamily_mem_domain hm u hu ψ.2⟩ : FermionicFockHilbert m) :=
  freeDiracCPTFamily_domainOp hm u hu α f ψ

theorem freeDiracCPTFamily_fieldAdj {m : ℝ} (hm : 0 < m) (u : ℂ) (hu : ‖u‖ = 1)
    (α : Fin 4) (f : TestFn4D) (ψ : (freeDiracWightmanField hm).domain) :
    freeDiracCPTFamily hm u hu ((freeDiracWightmanField hm).fieldAdj α f ψ : FermionicFockHilbert m) =
      star u • ∑ β : Fin 4, gamma5 α β • ((freeDiracWightmanField hm).field β (cptTestFn f)
        ⟨freeDiracCPTFamily hm u hu ψ.1, freeDiracCPTFamily_mem_domain hm u hu ψ.2⟩ : FermionicFockHilbert m) :=
  freeDiracCPTFamily_adjDomainOp hm u hu α f ψ

/-- **Full Domain-Wide Dirac Field Operator CPT Law (`S_CPT = i γ₅`):**
`Θ (ψ_α(f) ψ) = ∑ β, (i γ₅)_{α β} • ψ_β†(cptTestFn f) (Θ ψ)` on `fermionicFockDomain m`. -/
theorem freeDiracCPT_field {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D) (ψ : (freeDiracWightmanField hm).domain) :
    freeDiracCPT hm ((freeDiracWightmanField hm).field α f ψ : FermionicFockHilbert m) =
      ∑ β : Fin 4, diracCPTMat α β • ((freeDiracWightmanField hm).fieldAdj β (cptTestFn f)
        ⟨freeDiracCPT hm ψ.1, freeDiracCPT_mem_domain hm ψ.2⟩ : FermionicFockHilbert m) :=
  (freeDiracCPTFamily_field hm I Complex.norm_I α f ψ).trans (smul_sum_fin4 I (fun β => gamma5 α β) _)

/-- **Full Domain-Wide Adjoint Dirac Field Operator CPT Law (`S_CPT† = -i γ₅`):**
`Θ (ψ_α†(f) ψ) = ∑ β, (-i γ₅)_{α β} • ψ_β(cptTestFn f) (Θ ψ)` on `fermionicFockDomain m`. -/
theorem freeDiracCPT_fieldAdj {m : ℝ} (hm : 0 < m) (α : Fin 4) (f : TestFn4D) (ψ : (freeDiracWightmanField hm).domain) :
    freeDiracCPT hm ((freeDiracWightmanField hm).fieldAdj α f ψ : FermionicFockHilbert m) =
      ∑ β : Fin 4, diracCPTMatAdj α β • ((freeDiracWightmanField hm).field β (cptTestFn f)
        ⟨freeDiracCPT hm ψ.1, freeDiracCPT_mem_domain hm ψ.2⟩ : FermionicFockHilbert m) :=
  (freeDiracCPTFamily_fieldAdj hm I Complex.norm_I α f ψ).trans <|
    (smul_sum_fin4 (star I) (fun β => gamma5 α β) _).trans
      (Finset.sum_congr rfl fun β _ => by simp only [diracCPTMatAdj, Matrix.smul_apply, smul_eq_mul, Complex.star_def, Complex.conj_I]; rfl)

/-! ### Section 2: All-`n` Vacuum Expectation CPT Corollaries & Charge Selection -/

/-- Diagonal entry of `γ₅ = diag(-1, -1, 1, 1)`, net charge `#(ψ†) - #(ψ)`, and holomorphic `PT` matrix. -/
def gamma5Diag (α : Fin 4) : ℂ := gamma5 α α
lemma gamma5_eq_ite (α β : Fin 4) : gamma5 α β = if α = β then gamma5Diag α else 0 := by
  fin_cases α <;> fin_cases β <;> simp [gamma5Diag, gamma5_eq_block4, block4]
lemma star_gamma5Diag (α : Fin 4) : star (gamma5Diag α) = gamma5Diag α := gamma5_real_entry α α
def wordCharge {n : ℕ} (b : Fin n → Bool) : ℤ := ∑ k : Fin n, if b k then (1 : ℤ) else -1
def diracHoloCPTMat (b : Bool) : Matrix (Fin 4) (Fin 4) ℂ := if b then -gamma5 else gamma5

section GeneralDiracWordCPT
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

private lemma fieldOrAdj_adj_gen (F : WightmanField4D diracSpinorRep4D H) (b : Bool) (α : Fin 4) (g : TestFn4D) (ψ χ : F.domain) :
    ⟪(fieldOrAdj F b α g ψ : H), (χ : H)⟫_ℂ = ⟪(ψ : H), (fieldOrAdj F (!b) α (conjTestFn g) χ : H)⟫_ℂ := by
  cases b
  · exact F.field_adj_inner α g ψ χ
  · have hcc : conjTestFn (conjTestFn g) = g := by ext x; simp [conjTestFn_apply]
    have h := F.field_adj_inner α (conjTestFn g) χ ψ; rw [hcc] at h
    rw [← inner_conj_symm, ← inner_conj_symm (x := (ψ : H))]; exact congr_arg (starRingEnd ℂ) h.symm

private lemma evalWord_cpt_of_ops (F : WightmanField4D diracSpinorRep4D H) (u : ℂ) (Θ : H ≃ₗᵢ⋆[ℂ] H)
    (hdom : ∀ {ψ : H}, ψ ∈ F.domain → Θ ψ ∈ F.domain) (hvac : Θ F.Ω = F.Ω)
    (hf : ∀ α f (ψ : F.domain), Θ (F.field α f ψ : H) = u • ∑ β : Fin 4, gamma5 α β • (F.fieldAdj β (cptTestFn f) ⟨Θ ψ.1, hdom ψ.2⟩ : H))
    (hfa : ∀ α f (ψ : F.domain), Θ (F.fieldAdj α f ψ : H) = star u • ∑ β : Fin 4, gamma5 α β • (F.field β (cptTestFn f) ⟨Θ ψ.1, hdom ψ.2⟩ : H))
    (w : BorchersWord 4) : Θ (evalWord F w : H) = (cptWordEval F u gamma5 w : H) := by
  induction w with
  | nil => exact hvac
  | cons p w' ih =>
    rcases p with ⟨b, α, f⟩
    have hdom_w : (⟨Θ (evalWord F w' : H), hdom (evalWord F w').2⟩ : F.domain) = cptWordEval F u gamma5 w' := Subtype.ext ih
    cases b
    · have h := hf α f (evalWord F w'); rw [hdom_w] at h; exact h
    · have h := hfa α f (evalWord F w'); rw [hdom_w] at h; exact h

private lemma allN_vac_cpt_conj_gen (F : WightmanField4D diracSpinorRep4D H) (Θ : H ≃ₗᵢ⋆[ℂ] H)
    (hvac : Θ F.Ω = F.Ω) (heval : ∀ w : BorchersWord 4, Θ (evalWord F w : H) = (cptWordEval F I gamma5 w : H))
    (w : BorchersWord 4) : ⟪F.Ω, (evalWord F w : H)⟫_ℂ = ⟪(cptWordEval F I gamma5 w : H), F.Ω⟫_ℂ := by
  rw [← antiunitary_inner Θ (evalWord F w : H) F.Ω, hvac, heval w]

private lemma cptWordEval_eq_smul_evalWord_gen (F : WightmanField4D diracSpinorRep4D H) (u : ℂ) (w : BorchersWord 4) :
    (cptWordEval F u gamma5 w : H) =
      (w.map fun p => (if p.1 then star u else u) * gamma5Diag p.2.1).prod •
        (evalWord F (w.map fun p => (!p.1, p.2.1, cptTestFn p.2.2)) : H) := by
  induction w with
  | nil => simp [cptWordEval, evalWord]
  | cons p w' ih =>
    rcases p with ⟨b, α, f⟩
    have hdom : cptWordEval F u gamma5 w' =
        (w'.map fun q => (if q.1 then star u else u) * gamma5Diag q.2.1).prod •
          evalWord F (w'.map fun q => (!q.1, q.2.1, cptTestFn q.2.2)) := Subtype.ext ih
    have hsum (c : Bool) : (∑ β : Fin 4, gamma5 α β • fieldOrAdj F c β (cptTestFn f) (cptWordEval F u gamma5 w')) =
        gamma5Diag α • fieldOrAdj F c α (cptTestFn f) (cptWordEval F u gamma5 w') := by
      simp_rw [gamma5_eq_ite]; rw [Finset.sum_eq_single α (fun β _ hne => by simp [hne.symm]) (by simp)]; simp
    have hph : (cptWordEval F u gamma5 ((b, α, f) :: w') : H) =
        (if b then star u else u) • ((gamma5Diag α • fieldOrAdj F (!b) α (cptTestFn f) (cptWordEval F u gamma5 w') : F.domain) : H) := by
      cases b
      · change u • ((∑ β : Fin 4, gamma5 α β • fieldOrAdj F true β (cptTestFn f) (cptWordEval F u gamma5 w') : F.domain) : H) = _
        rw [hsum true]; simp
      · change star u • ((∑ β : Fin 4, gamma5 α β • fieldOrAdj F false β (cptTestFn f) (cptWordEval F u gamma5 w') : F.domain) : H) = _
        rw [hsum false]; simp
    rw [hph, hdom, map_smul, List.map_cons, List.prod_cons, List.map_cons, evalWord]
    simp only [Submodule.coe_smul_of_tower, smul_smul]; congr 1; ring

private lemma inner_evalWord_adj_shift_gen (F : WightmanField4D diracSpinorRep4D H) (w₁ w₂ : BorchersWord 4) :
    ⟪(evalWord F w₁ : H), (evalWord F w₂ : H)⟫_ℂ =
    ⟪F.Ω, (evalWord F ((w₁.reverse.map fun p => (!p.1, p.2.1, conjTestFn p.2.2)) ++ w₂) : H)⟫_ℂ := by
  induction w₁ generalizing w₂ with
  | nil => simp [evalWord]
  | cons p w₁' ih =>
    rcases p with ⟨b, α, f⟩
    have hlist : (((b, α, f) :: w₁').reverse.map fun q => (!q.1, q.2.1, conjTestFn q.2.2)) ++ w₂ =
        (w₁'.reverse.map fun q => (!q.1, q.2.1, conjTestFn q.2.2)) ++ ((!b, α, conjTestFn f) :: w₂) := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hlist, evalWord, fieldOrAdj_adj_gen F b α f]; exact ih ((!b, α, conjTestFn f) :: w₂)

private lemma allN_vac_cpt_param_gen (F : WightmanField4D diracSpinorRep4D H) (u : ℂ) (Θ : H ≃ₗᵢ⋆[ℂ] H)
    (hvac : Θ F.Ω = F.Ω) (heval : ∀ w : BorchersWord 4, Θ (evalWord F w : H) = (cptWordEval F u gamma5 w : H))
    (n : ℕ) (b : Fin n → Bool) (α : Fin n → Fin 4) (f : Fin n → TestFn4D) :
    ⟪F.Ω, (evalWord F (List.ofFn fun k : Fin n => (b k, α k, f k)) : H)⟫_ℂ =
    (∏ k : Fin n, if b k then u else star u) * (∏ k : Fin n, gamma5Diag (α k)) *
      ⟪F.Ω, (evalWord F (List.ofFn fun k : Fin n => (b (Fin.rev k), α (Fin.rev k), reflectTestFn (f (Fin.rev k)))) : H)⟫_ℂ := by
  let w : BorchersWord 4 := List.ofFn fun k : Fin n => (b k, α k, f k)
  have h1 : ⟪F.Ω, (evalWord F w : H)⟫_ℂ = ⟪(cptWordEval F u gamma5 w : H), F.Ω⟫_ℂ := by
    rw [← antiunitary_inner Θ (evalWord F w : H) F.Ω, hvac, heval w]
  rw [h1, cptWordEval_eq_smul_evalWord_gen F u w, inner_smul_left]
  have hshift := inner_evalWord_adj_shift_gen F (w.map fun p => (!p.1, p.2.1, cptTestFn p.2.2)) []
  have hprod : (starRingEnd ℂ) (w.map fun p => (if p.1 then star u else u) * gamma5Diag p.2.1).prod =
      (∏ k : Fin n, if b k then u else star u) * (∏ k : Fin n, gamma5Diag (α k)) := by
    change star ((List.ofFn fun k : Fin n => (b k, α k, f k)).map fun p => (if p.1 then star u else u) * gamma5Diag p.2.1).prod = _
    rw [List.map_ofFn, List.prod_ofFn, star_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_; dsimp only [Function.comp_def]
    rw [star_mul', star_gamma5Diag]; cases b k <;> simp [mul_comm]
  have hword : ((w.map fun p => (!p.1, p.2.1, cptTestFn p.2.2)).reverse.map fun p => (!p.1, p.2.1, conjTestFn p.2.2)) ++ [] =
      List.ofFn fun k : Fin n => (b (Fin.rev k), α (Fin.rev k), reflectTestFn (f (Fin.rev k))) := by
    refine List.ext_getElem (by simp [w]) fun i h1 h2 => ?_
    simp only [w, List.append_nil, List.getElem_map, List.getElem_reverse, List.getElem_ofFn,
      List.length_map, List.length_ofFn, Bool.not_not, conjTestFn_cptTestFn_eq_reflect]
    exact congrArg (fun k => (b k, α k, reflectTestFn (f k))) (Fin.ext (by simp [Fin.val_rev]; omega))
  change (starRingEnd ℂ) _ * ⟪(evalWord F (w.map fun p => (!p.1, p.2.1, cptTestFn p.2.2)) : H), (evalWord F [] : H)⟫_ℂ = _
  rw [hshift, hprod, hword]

private lemma allN_vac_cpt_gen (F : WightmanField4D diracSpinorRep4D H)
    (hfam : ∀ (u : ℂ), ‖u‖ = 1 → ∃ Θ : H ≃ₗᵢ⋆[ℂ] H, Θ F.Ω = F.Ω ∧ ∀ w, Θ (evalWord F w : H) = (cptWordEval F u gamma5 w : H))
    (n : ℕ) (b : Fin n → Bool) (α : Fin n → Fin 4) (f : Fin n → TestFn4D) :
    ⟪F.Ω, (evalWord F (List.ofFn fun k : Fin n => (b k, α k, f k)) : H)⟫_ℂ =
    ∑ β : Fin n → Fin 4, (∏ k : Fin n, gamma5 (α k) (β k)) *
      ⟪F.Ω, (evalWord F (List.ofFn fun k : Fin n => (b (Fin.rev k), β (Fin.rev k), reflectTestFn (f (Fin.rev k)))) : H)⟫_ℂ := by
  obtain ⟨Θ, hvac, heval⟩ := hfam 1 norm_one
  have h1 := allN_vac_cpt_param_gen F 1 Θ hvac heval n b α f
  have hunit : (∏ k : Fin n, if b k then (1 : ℂ) else star (1 : ℂ)) = 1 := Finset.prod_eq_one fun k _ => by cases b k <;> simp
  rw [hunit, one_mul] at h1; rw [h1, Finset.sum_eq_single α]
  · rfl
  · intro β _ hne
    obtain ⟨k, hk⟩ : ∃ k : Fin n, α k ≠ β k := by by_contra hall; push Not at hall; exact hne (funext fun k => (hall k).symm)
    rw [Finset.prod_eq_zero (Finset.mem_univ k) (by rw [gamma5_eq_ite, if_neg hk]), zero_mul]
  · intro h; exact absurd (Finset.mem_univ α) h

private lemma vac_charge_selection_gen (F : WightmanField4D diracSpinorRep4D H)
    (hfam : ∀ (u : ℂ), ‖u‖ = 1 → ∃ Θ : H ≃ₗᵢ⋆[ℂ] H, Θ F.Ω = F.Ω ∧ ∀ w, Θ (evalWord F w : H) = (cptWordEval F u gamma5 w : H))
    {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin 4) (f : Fin n → TestFn4D) (hchg : wordCharge b ≠ 0) :
    ⟪F.Ω, (evalWord F (List.ofFn fun k : Fin n => (b k, α k, f k)) : H)⟫_ℂ = 0 := by
  let θ : ℝ := Real.pi / (wordCharge b : ℝ); let u : ℂ := Complex.exp (I * (θ : ℂ))
  have hu : ‖u‖ = 1 := by dsimp only [u]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hprod : (∏ k : Fin n, if b k then u else star u) = -1 := by
    have hpt (k : Fin n) : (if b k then u else star u) = Complex.exp (I * (θ : ℂ) * ((if b k then (1 : ℤ) else -1 : ℤ) : ℂ)) := by
      cases b k
      · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_neg, Int.cast_one, mul_neg, mul_one, u]
        rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal, neg_mul]
      · simp [u]
    simp_rw [hpt, ← Complex.exp_sum, ← Finset.mul_sum]
    have hsum : (∑ k : Fin n, ((if b k then (1 : ℤ) else -1 : ℤ) : ℂ)) = (wordCharge b : ℂ) := by unfold wordCharge; push_cast; rfl
    have hq_ne : (wordCharge b : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hchg
    rw [hsum, show I * (θ : ℂ) * (wordCharge b : ℂ) = Real.pi * I by dsimp only [θ]; push_cast; field_simp [hq_ne], Complex.exp_pi_mul_I]
  obtain ⟨Θ₀, hvac₀, heval₀⟩ := hfam 1 norm_one; obtain ⟨Θ₁, hvac₁, heval₁⟩ := hfam u hu
  have h0 := allN_vac_cpt_param_gen F 1 Θ₀ hvac₀ heval₀ n b α f
  have h1 := allN_vac_cpt_param_gen F u Θ₁ hvac₁ heval₁ n b α f
  have hunit : (∏ k : Fin n, if b k then (1 : ℂ) else star (1 : ℂ)) = 1 := Finset.prod_eq_one fun k _ => by cases b k <;> simp
  rw [hunit, one_mul] at h0; rw [hprod, neg_one_mul, neg_mul] at h1
  linear_combination (2 : ℂ)⁻¹ * (h0 + h1)

private lemma allN_vac_cpt_fermion_sign_gen (F : WightmanField4D diracSpinorRep4D H)
    (hfam : ∀ (u : ℂ), ‖u‖ = 1 → ∃ Θ : H ≃ₗᵢ⋆[ℂ] H, Θ F.Ω = F.Ω ∧ ∀ w, Θ (evalWord F w : H) = (cptWordEval F u gamma5 w : H))
    (n : ℕ) (b : Fin n → Bool) (α : Fin n → Fin 4) (f : Fin n → TestFn4D) :
    ⟪F.Ω, (evalWord F (List.ofFn fun k : Fin n => (b k, α k, f k)) : H)⟫_ℂ =
    (-1 : ℂ) ^ (n * (n - 1) / 2) *
      ∑ β : Fin n → Fin 4, (∏ k : Fin n, diracHoloCPTMat (b k) (α k) (β k)) *
        ⟪F.Ω, (evalWord F (List.ofFn fun k : Fin n => (b (Fin.rev k), β (Fin.rev k), reflectTestFn (f (Fin.rev k)))) : H)⟫_ℂ := by
  by_cases hchg : wordCharge b = 0
  · let sT : Finset (Fin n) := Finset.univ.filter fun k => b k = true
    let sF : Finset (Fin n) := Finset.univ.filter fun k => b k = false
    have hunion : sT ∪ sF = Finset.univ := by ext k; cases h : b k <;> simp [sT, sF, h]
    have hdisj : Disjoint sT sF := Finset.disjoint_filter.mpr fun k _ h1 h2 => by simp [h1] at h2
    have hcard_add : sT.card + sF.card = n := by rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
    have hcard_eq : sT.card = sF.card := by
      have hsum : wordCharge b = (sT.card : ℤ) - (sF.card : ℤ) := by
        unfold wordCharge; rw [← hunion, Finset.sum_union hdisj]
        have h1 : ∑ k ∈ sT, (if b k then (1 : ℤ) else -1) = (sT.card : ℤ) :=
          (Finset.sum_congr rfl fun k hk => show (if b k then (1 : ℤ) else -1) = 1 by simp [(Finset.mem_filter.mp hk).2]).trans (by simp)
        have h2 : ∑ k ∈ sF, (if b k then (1 : ℤ) else -1) = -(sF.card : ℤ) :=
          (Finset.sum_congr rfl fun k hk => show (if b k then (1 : ℤ) else -1) = -1 by simp [(Finset.mem_filter.mp hk).2]).trans (by simp)
        rw [h1, h2]; ring
      omega
    obtain ⟨c, hc⟩ : ∃ c : ℕ, sT.card = c := ⟨sT.card, rfl⟩
    have hn : n = 2 * c := by omega
    have hsign : (-1 : ℂ) ^ (n * (n - 1) / 2) * (-1 : ℂ) ^ c = 1 := by
      rw [← pow_add, hn]
      have heven : 2 * c * (2 * c - 1) / 2 + c = 2 * (c * c) := by
        cases c with
        | zero => simp
        | succ d => rw [show 2 * (d + 1) - 1 = 2 * d + 1 by omega, mul_assoc, Nat.mul_div_right _ two_pos]; ring
      rw [heven, pow_mul]; norm_num
    have hholo (β : Fin n → Fin 4) : (∏ k : Fin n, diracHoloCPTMat (b k) (α k) (β k)) = (-1 : ℂ) ^ c * ∏ k : Fin n, gamma5 (α k) (β k) := by
      have hpt (k : Fin n) : diracHoloCPTMat (b k) (α k) (β k) = (if b k then (-1 : ℂ) else 1) * gamma5 (α k) (β k) := by
        cases b k <;> simp [diracHoloCPTMat]
      simp_rw [hpt, Finset.prod_mul_distrib]; congr 1
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k : Fin n => b k = true)]
      have hT : ∏ k ∈ sT, (if b k then (-1 : ℂ) else 1) = (-1 : ℂ) ^ c :=
        (Finset.prod_congr rfl fun k hk => show (if b k then (-1 : ℂ) else 1) = -1 by simp [(Finset.mem_filter.mp hk).2]).trans (by simp [hc])
      have hF : ∏ k ∈ Finset.univ.filter (fun k : Fin n => ¬ b k = true), (if b k then (-1 : ℂ) else 1) = 1 :=
        Finset.prod_eq_one fun k hk => by simp [(Finset.mem_filter.mp hk).2]
      rw [hT, hF, mul_one]
    rw [allN_vac_cpt_gen F hfam n b α f]
    simp_rw [hholo, mul_assoc, ← Finset.mul_sum, ← mul_assoc, hsign, one_mul]
  · rw [vac_charge_selection_gen F hfam b α f hchg]
    have hchg_rev : wordCharge (fun k : Fin n => b (Fin.rev k)) ≠ 0 := by
      rwa [show wordCharge (fun k : Fin n => b (Fin.rev k)) = wordCharge b from
        Equiv.sum_comp Fin.revPerm fun k => if b k then (1 : ℤ) else -1]
    symm; refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun β _ => ?_)
    rw [vac_charge_selection_gen F hfam (fun k => b (Fin.rev k)) (fun k => β (Fin.rev k)) (fun k => reflectTestFn (f (Fin.rev k))) hchg_rev, mul_zero]

private lemma allN_vac_cpt_real_gen (F : WightmanField4D diracSpinorRep4D H)
    (hfam : ∀ (u : ℂ), ‖u‖ = 1 → ∃ Θ : H ≃ₗᵢ⋆[ℂ] H, Θ F.Ω = F.Ω ∧ ∀ w, Θ (evalWord F w : H) = (cptWordEval F u gamma5 w : H))
    (n : ℕ) (b : Fin n → Bool) (α : Fin n → Fin 4) (f : Fin n → TestFn4D) (hreal : ∀ k : Fin n, conjTestFn (f k) = f k) :
    ⟪F.Ω, (evalWord F (List.ofFn fun k : Fin n => (b k, α k, f k)) : H)⟫_ℂ =
    ∑ β : Fin n → Fin 4, (∏ k : Fin n, gamma5 (α k) (β k)) *
      ⟪F.Ω, (evalWord F (List.ofFn fun k : Fin n => (b (Fin.rev k), β (Fin.rev k), cptTestFn (f (Fin.rev k)))) : H)⟫_ℂ := by
  rw [allN_vac_cpt_gen F hfam n b α f]
  refine Finset.sum_congr rfl fun β _ => congr_arg _ (congrArg (fun w => ⟪F.Ω, (evalWord F w : H)⟫_ℂ) ?_)
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_ofFn, List.getElem_ofFn, reflectTestFn_eq_cptTestFn_of_real (hreal _)]

private lemma twoPoint_vac_nontrivial_gen (F : WightmanField4D diracSpinorRep4D H) (f₀ : TestFn4D)
    (hpos : 0 < ‖(F.field 0 f₀ ⟨F.Ω, F.Ω_mem_domain⟩ : H)‖) :
    ⟪F.Ω, (evalWord F [(true, (0 : Fin 4), conjTestFn f₀), (false, (0 : Fin 4), f₀)] : H)⟫_ℂ ≠ 0 := by
  simp only [evalWord, fieldOrAdj]
  have hadj := F.field_adj_inner 0 f₀ ⟨F.Ω, F.Ω_mem_domain⟩ (F.field 0 f₀ ⟨F.Ω, F.Ω_mem_domain⟩)
  rw [← hadj, inner_self_eq_norm_sq_to_K]; exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hpos.ne')

end GeneralDiracWordCPT

lemma freeDiracCPTFamily_evalWord {m : ℝ} (hm : 0 < m) (u : ℂ) (hu : ‖u‖ = 1) (w : BorchersWord 4) :
    freeDiracCPTFamily hm u hu (evalWord (freeDiracWightmanField hm) w : FermionicFockHilbert m) =
      (cptWordEval (freeDiracWightmanField hm) u gamma5 w : FermionicFockHilbert m) :=
  evalWord_cpt_of_ops (freeDiracWightmanField hm) u (freeDiracCPTFamily hm u hu)
    (freeDiracCPTFamily_mem_domain hm u hu) (freeDiracCPTFamily_vac hm u hu)
    (freeDiracCPTFamily_field hm u hu) (freeDiracCPTFamily_fieldAdj hm u hu) w

private lemma freeDirac_cptFamily_pack {m : ℝ} (hm : 0 < m) (u : ℂ) (hu : ‖u‖ = 1) :
    ∃ Θ : FermionicFockHilbert m ≃ₗᵢ⋆[ℂ] FermionicFockHilbert m,
      Θ (freeDiracWightmanField hm).Ω = (freeDiracWightmanField hm).Ω ∧
      ∀ w, Θ (evalWord (freeDiracWightmanField hm) w : FermionicFockHilbert m) =
        (cptWordEval (freeDiracWightmanField hm) u gamma5 w : FermionicFockHilbert m) :=
  ⟨freeDiracCPTFamily hm u hu, freeDiracCPTFamily_vac hm u hu, freeDiracCPTFamily_evalWord hm u hu⟩

/-- **All-`n` Vacuum Expectation CPT (Direct Antiunitary & Conjugate-Star `cptTestFn` Forms).** -/
theorem freeDiracWightmanField_allN_vac_cpt_conj {m : ℝ} (hm : 0 < m) (w : BorchersWord 4) :
    ⟪(freeDiracWightmanField hm).Ω, (evalWord (freeDiracWightmanField hm) w : FermionicFockHilbert m)⟫_ℂ =
    ⟪(cptWordEval (freeDiracWightmanField hm) I gamma5 w : FermionicFockHilbert m), (freeDiracWightmanField hm).Ω⟫_ℂ :=
  allN_vac_cpt_conj_gen (freeDiracWightmanField hm) (freeDiracCPT hm) (freeDiracCPT_vac hm) (freeDiracCPTFamily_evalWord hm I Complex.norm_I) w
theorem freeDiracWightmanField_allN_vac_cpt_star {m : ℝ} (hm : 0 < m) (w : BorchersWord 4) :
    ⟪(freeDiracWightmanField hm).Ω, (evalWord (freeDiracWightmanField hm) w : FermionicFockHilbert m)⟫_ℂ =
    star ⟪(freeDiracWightmanField hm).Ω, (cptWordEval (freeDiracWightmanField hm) I gamma5 w : FermionicFockHilbert m)⟫_ℂ := by
  rw [freeDiracWightmanField_allN_vac_cpt_conj hm w, ← inner_conj_symm]; rfl
theorem freeDiracWightmanField_allN_vac_cpt {m : ℝ} (hm : 0 < m) (n : ℕ) (b : Fin n → Bool) (α : Fin n → Fin 4) (f : Fin n → TestFn4D) :
    ⟪(freeDiracWightmanField hm).Ω, (evalWord (freeDiracWightmanField hm) (List.ofFn fun k : Fin n => (b k, α k, f k)) : FermionicFockHilbert m)⟫_ℂ =
    ∑ β : Fin n → Fin 4, (∏ k : Fin n, gamma5 (α k) (β k)) *
      ⟪(freeDiracWightmanField hm).Ω, (evalWord (freeDiracWightmanField hm)
        (List.ofFn fun k : Fin n => (b (Fin.rev k), β (Fin.rev k), reflectTestFn (f (Fin.rev k)))) : FermionicFockHilbert m)⟫_ℂ :=
  allN_vac_cpt_gen (freeDiracWightmanField hm) (freeDirac_cptFamily_pack hm) n b α f
theorem freeDiracWightmanField_vac_charge_selection {m : ℝ} (hm : 0 < m) {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin 4) (f : Fin n → TestFn4D) (hchg : wordCharge b ≠ 0) :
    ⟪(freeDiracWightmanField hm).Ω, (evalWord (freeDiracWightmanField hm) (List.ofFn fun k : Fin n => (b k, α k, f k)) : FermionicFockHilbert m)⟫_ℂ = 0 :=
  vac_charge_selection_gen (freeDiracWightmanField hm) (freeDirac_cptFamily_pack hm) b α f hchg
theorem freeDiracWightmanField_allN_vac_cpt_fermion_sign {m : ℝ} (hm : 0 < m) (n : ℕ) (b : Fin n → Bool) (α : Fin n → Fin 4) (f : Fin n → TestFn4D) :
    ⟪(freeDiracWightmanField hm).Ω, (evalWord (freeDiracWightmanField hm) (List.ofFn fun k : Fin n => (b k, α k, f k)) : FermionicFockHilbert m)⟫_ℂ =
    (-1 : ℂ) ^ (n * (n - 1) / 2) *
      ∑ β : Fin n → Fin 4, (∏ k : Fin n, diracHoloCPTMat (b k) (α k) (β k)) *
        ⟪(freeDiracWightmanField hm).Ω, (evalWord (freeDiracWightmanField hm)
          (List.ofFn fun k : Fin n => (b (Fin.rev k), β (Fin.rev k), reflectTestFn (f (Fin.rev k)))) : FermionicFockHilbert m)⟫_ℂ :=
  allN_vac_cpt_fermion_sign_gen (freeDiracWightmanField hm) (freeDirac_cptFamily_pack hm) n b α f
theorem freeDiracWightmanField_allN_vac_cpt_real {m : ℝ} (hm : 0 < m) (n : ℕ) (b : Fin n → Bool) (α : Fin n → Fin 4) (f : Fin n → TestFn4D) (hreal : ∀ k : Fin n, conjTestFn (f k) = f k) :
    ⟪(freeDiracWightmanField hm).Ω, (evalWord (freeDiracWightmanField hm) (List.ofFn fun k : Fin n => (b k, α k, f k)) : FermionicFockHilbert m)⟫_ℂ =
    ∑ β : Fin n → Fin 4, (∏ k : Fin n, gamma5 (α k) (β k)) *
      ⟪(freeDiracWightmanField hm).Ω, (evalWord (freeDiracWightmanField hm)
        (List.ofFn fun k : Fin n => (b (Fin.rev k), β (Fin.rev k), cptTestFn (f (Fin.rev k)))) : FermionicFockHilbert m)⟫_ℂ :=
  allN_vac_cpt_real_gen (freeDiracWightmanField hm) (freeDirac_cptFamily_pack hm) n b α f hreal

/-! ### Section 3: Strict Non-Vacuity Checks & Master Witness Theorem -/

/-- Exact operator-level spacelike anticommutativity on `freeDiracWightmanField hm`. -/
theorem freeDiracWightmanField_opSpacelikeAnticomm {m : ℝ} (hm : 0 < m) :
    OpSpacelikeAnticomm (freeDiracWightmanField hm) := freeDiracRealSpectralField_anticomm hm

private lemma toW_nontrivial_both {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : RealSpectralWightmanField4D diracSpinorRep4D H) (hρ : IsHolomorphicSpinorRep diracSpinorRep4D)
    (h : ∃ f₀ : TestFn4D, 0 < ‖(F.field 0 f₀ ⟨F.Ω, F.Ω_mem_domain⟩ : H)‖) :
    (∃ (α : Fin 4) (f₀ : TestFn4D), 0 < ‖((F.toWightmanField4D hρ).field α f₀
      ⟨(F.toWightmanField4D hρ).Ω, (F.toWightmanField4D hρ).Ω_mem_domain⟩ : H)‖) ∧
    (∃ f₀ : TestFn4D, ⟪(F.toWightmanField4D hρ).Ω,
      (evalWord (F.toWightmanField4D hρ) [(true, (0 : Fin 4), conjTestFn f₀), (false, (0 : Fin 4), f₀)] : H)⟫_ℂ ≠ 0) :=
  let ⟨f₀, hpos⟩ := h; ⟨⟨0, f₀, hpos⟩, ⟨f₀, twoPoint_vac_nontrivial_gen (F.toWightmanField4D hρ) f₀ hpos⟩⟩

/-- Strict non-triviality (`∃ α f₀, 0 < ‖ψ_α(f₀) Ω‖`) and nonzero 2-point vacuum correlator. -/
theorem freeDiracWightmanField_nontrivial {m : ℝ} (hm : 0 < m) :
    ∃ (α : Fin 4) (f₀ : TestFn4D), 0 < ‖((freeDiracWightmanField hm).field α f₀
      ⟨(freeDiracWightmanField hm).Ω, (freeDiracWightmanField hm).Ω_mem_domain⟩ : FermionicFockHilbert m)‖ :=
  (toW_nontrivial_both (freeDiracRealSpectralField hm) isHolomorphicSpinorRep_dirac (freeDiracRealSpectralField_nontrivial hm)).1

theorem freeDiracWightmanField_twoPoint_vac_nontrivial {m : ℝ} (hm : 0 < m) :
    ∃ f₀ : TestFn4D, ⟪(freeDiracWightmanField hm).Ω,
      (evalWord (freeDiracWightmanField hm) [(true, (0 : Fin 4), conjTestFn f₀), (false, (0 : Fin 4), f₀)] : FermionicFockHilbert m)⟫_ℂ ≠ 0 :=
  (toW_nontrivial_both (freeDiracRealSpectralField hm) isHolomorphicSpinorRep_dirac (freeDiracRealSpectralField_nontrivial hm)).2

/-- Non-triviality of `Θ² = (-1)^F`: on every 1-particle unit fermion state, `Θ² ψ₁ = -ψ₁ ≠ ψ₁`. -/
theorem freeDiracCPT_sq_ne_id {m : ℝ} (hm : 0 < m) :
    ∃ ψ₁ : FermionicFockHilbert m, ‖ψ₁‖ = 1 ∧
      freeDiracCPT hm (freeDiracCPT hm ψ₁) = -ψ₁ ∧ freeDiracCPT hm (freeDiracCPT hm ψ₁) ≠ ψ₁ := by
  have hneg : freeDiracCPT hm (freeDiracCPT hm (diracOneParticleUnit hm 0)) = -diracOneParticleUnit hm 0 := by
    rw [freeDiracCPT_sq_eq_fermionParity]; refine lp.ext (funext fun n => ?_)
    change ((-1 : ℂ) ^ n) • diracOneParticleUnit hm 0 n = -(diracOneParticleUnit hm 0 n)
    by_cases hn : n = 1; · subst hn; simp
    · unfold diracOneParticleUnit; rw [lp.coeFn_single, Pi.single_eq_of_ne hn]; simp
  refine ⟨diracOneParticleUnit hm 0, diracOneParticleUnit_norm hm 0, hneg, fun heq => ?_⟩
  have h0 : diracOneParticleUnit hm 0 = 0 :=
    (smul_eq_zero.mp (by rw [two_smul]; exact add_eq_zero_iff_eq_neg.mpr (heq.symm.trans hneg) :
      (2 : ℂ) • diracOneParticleUnit hm 0 = 0)).resolve_left (by norm_num)
  have hn := diracOneParticleUnit_norm hm 0; rw [h0, norm_zero] at hn; norm_num at hn

/-- **Full Local 4D Free Massive Dirac CPT Witness Master Theorem:**
Exhibits `freeDiracWightmanField hm` (`m > 0`) on the complete infinite-dimensional fermionic Fock
Hilbert space `FermionicFockHilbert m` with exact operator-level spacelike anticommutativity
(`OpSpacelikeAnticomm`, `RealOpSpacelikeAnticomm`, and Spin–Statistics exclusion `¬ RealOpSpacelikeComm`),
SNAG forward-cone spectral condition, strict non-triviality (`0 < ‖ψ_α(f₀) Ω‖` and nonzero 2-point
correlator), and the constructive antiunitary CPT operator `Θ = freeDiracCPT hm` satisfying
`Θ² = (-1)^F` (nontrivially `-1` on 1-particle states), vacuum invariance, exact Poincaré CPT
covariance, full domain-wide Dirac field operator CPT laws with `diracCPTMat = i γ₅`, and all-`n`
vacuum expectation CPT identities. -/
theorem freeDiracWightmanField_full_local_cpt_witness {m : ℝ} (hm : 0 < m) :
    let F := freeDiracWightmanField hm
    CompleteSpace (FermionicFockHilbert m) ∧ ¬ FiniteDimensional ℂ (FermionicFockHilbert m) ∧
    OpSpacelikeAnticomm F ∧ RealOpSpacelikeAnticomm (freeDiracRealSpectralField hm) ∧
    ¬ RealOpSpacelikeComm (freeDiracRealSpectralField hm) ∧
    (snagCovariantMomentumPVM F.U F.U_trans_cont).E ClosedForwardCone = 1 ∧
    (∃ (α : Fin 4) (f₀ : TestFn4D), 0 < ‖(F.field α f₀ ⟨F.Ω, F.Ω_mem_domain⟩ : FermionicFockHilbert m)‖) ∧
    (∃ f₀ : TestFn4D, ⟪F.Ω, (evalWord F [(true, (0 : Fin 4), conjTestFn f₀), (false, (0 : Fin 4), f₀)] : FermionicFockHilbert m)⟫_ℂ ≠ 0) ∧
    ∃ (Θ : FermionicFockHilbert m ≃ₗᵢ⋆[ℂ] FermionicFockHilbert m)
      (hdom : ∀ {ψ : FermionicFockHilbert m}, ψ ∈ F.domain → Θ ψ ∈ F.domain),
      (∀ ψ, Θ (Θ ψ) = fermionParityOp m ψ) ∧
      (∃ ψ₁ : FermionicFockHilbert m, ‖ψ₁‖ = 1 ∧ Θ (Θ ψ₁) = -ψ₁ ∧ Θ (Θ ψ₁) ≠ ψ₁) ∧
      (∀ (c : ℂ) ψ, Θ (c • ψ) = star c • Θ ψ) ∧ (∀ ψ χ, Θ (ψ + χ) = Θ ψ + Θ χ) ∧
      (∀ ψ χ, ⟪Θ ψ, Θ χ⟫_ℂ = ⟪χ, ψ⟫_ℂ) ∧ (∀ ψ, ‖Θ ψ‖ = ‖ψ‖) ∧ Θ F.Ω = F.Ω ∧
      (∀ (a : Momentum) (A : SL2C) (ψ : FermionicFockHilbert m), Θ (F.U ⟨A, a⟩ ψ) = F.U ⟨A, -a⟩ (Θ ψ)) ∧
      (∀ (α : Fin 4) (f : TestFn4D) (ψ : F.domain),
        Θ (F.field α f ψ : FermionicFockHilbert m) =
          ∑ β : Fin 4, diracCPTMat α β • (F.fieldAdj β (cptTestFn f) ⟨Θ ψ.1, hdom ψ.2⟩ : FermionicFockHilbert m)) ∧
      (∀ (α : Fin 4) (f : TestFn4D) (ψ : F.domain),
        Θ (F.fieldAdj α f ψ : FermionicFockHilbert m) =
          ∑ β : Fin 4, diracCPTMatAdj α β • (F.field β (cptTestFn f) ⟨Θ ψ.1, hdom ψ.2⟩ : FermionicFockHilbert m)) ∧
      (∀ w : BorchersWord 4,
        ⟪F.Ω, (evalWord F w : FermionicFockHilbert m)⟫_ℂ =
        star ⟪F.Ω, (cptWordEval F I gamma5 w : FermionicFockHilbert m)⟫_ℂ) ∧
      (∀ (n : ℕ) (b : Fin n → Bool) (α : Fin n → Fin 4) (f : Fin n → TestFn4D),
        ⟪F.Ω, (evalWord F (List.ofFn fun k : Fin n => (b k, α k, f k)) : FermionicFockHilbert m)⟫_ℂ =
        (-1 : ℂ) ^ (n * (n - 1) / 2) *
          ∑ β : Fin n → Fin 4, (∏ k : Fin n, diracHoloCPTMat (b k) (α k) (β k)) *
            ⟪F.Ω, (evalWord F (List.ofFn fun k : Fin n => (b (Fin.rev k), β (Fin.rev k), reflectTestFn (f (Fin.rev k)))) : FermionicFockHilbert m)⟫_ℂ) ∧
      (∀ (n : ℕ) (b : Fin n → Bool) (α : Fin n → Fin 4) (f : Fin n → TestFn4D), (∀ k, conjTestFn (f k) = f k) →
        ⟪F.Ω, (evalWord F (List.ofFn fun k : Fin n => (b k, α k, f k)) : FermionicFockHilbert m)⟫_ℂ =
        ∑ β : Fin n → Fin 4, (∏ k : Fin n, gamma5 (α k) (β k)) *
          ⟪F.Ω, (evalWord F (List.ofFn fun k : Fin n => (b (Fin.rev k), β (Fin.rev k), cptTestFn (f (Fin.rev k)))) : FermionicFockHilbert m)⟫_ℂ) :=
  ⟨fermionicFockHilbert_complete m, fermionicFockHilbert_infiniteDimensional hm,
   freeDiracWightmanField_opSpacelikeAnticomm hm, freeDiracRealSpectralField_anticomm hm,
   freeDiracRealSpectralField_not_comm_by_spin_statistics hm, fermionicFockPoincareRep_spectral_condition hm,
   freeDiracWightmanField_nontrivial hm, freeDiracWightmanField_twoPoint_vac_nontrivial hm,
   freeDiracCPT hm, freeDiracCPT_mem_domain hm, freeDiracCPT_sq_eq_fermionParity hm,
   freeDiracCPT_sq_ne_id hm, freeDiracCPT_smul hm, freeDiracCPT_add hm, freeDiracCPT_inner hm,
   freeDiracCPT_norm hm, freeDiracCPT_vac hm, freeDiracCPT_poincare_covariant hm,
   freeDiracCPT_field hm, freeDiracCPT_fieldAdj hm, freeDiracWightmanField_allN_vac_cpt_star hm,
   freeDiracWightmanField_allN_vac_cpt_fermion_sign hm, freeDiracWightmanField_allN_vac_cpt_real hm⟩

end
end SymmetryPhysics.Spacetime.Wightman
