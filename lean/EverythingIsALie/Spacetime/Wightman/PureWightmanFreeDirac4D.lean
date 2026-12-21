/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wightman.PureWightmanSpinStatistics4D
import EverythingIsALie.Spacetime.Wightman.FreeDiracWightmanInstance4D

/-!
# Infinite-Dimensional 4D Free Massive Dirac Pure Wightman Instance

Proves `ℂ`-linearity (`diracDomainOpLM`, `diracAdjDomainOpLM`) of the 4D free massive Dirac field
and its Hilbert adjoint on `fermionicFockDomain m`, instantiates the textbook pure Wightman
axioms `PureWightmanField4D diracSpinorRep4D (FermionicFockHilbert m)` (with zero spectral-data,
extended-tube, or 2-point locality axioms), establishes `PureOpSpacelikeAnticomm` and strict
non-triviality `0 < ‖ψ₀(f₀) Ω‖`, and rules out `PureOpSpacelikeComm` directly via
`spin_statistics_4d_from_pure_wightman_fermion`.
-/

namespace EverythingIsALie.Spacetime.Wightman

open EverythingIsALie.Spacetime.Symmetries EverythingIsALie.Spacetime.Wigner EverythingIsALie.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology
open _root_.Complex hiding eta
open scoped Matrix InnerProductSpace ENNReal

noncomputable section

private lemma integrable_phase_mul_schwartz_pd (p : Momentum) (u : TestFn4D) :
    Integrable (fun x : Momentum => Complex.exp (I * (minkDot p x : ℂ)) * u x) volume :=
  u.integrable.norm.mono' ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    (by unfold minkDot; fun_prop)))).aestronglyMeasurable.mul u.continuous.aestronglyMeasurable)
    (ae_of_all _ fun x => by
      change ‖Complex.exp (I * (minkDot p x : ℂ)) * u x‖ ≤ ‖u x‖
      rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul])

private lemma fourierOnShell_add_pd {m : ℝ} (hm : 0 < m) (f₁ f₂ : TestFn4D) (q : Fin 3 → ℝ) :
    fourierOnShell hm (⇑f₁ + ⇑f₂) q = fourierOnShell hm f₁ q + fourierOnShell hm f₂ q := by
  unfold fourierOnShell fourier4D
  rw [← integral_add (integrable_phase_mul_schwartz_pd (onShellFourMom hm q) f₁)
    (integrable_phase_mul_schwartz_pd (onShellFourMom hm q) f₂)]
  exact integral_congr_ae (ae_of_all _ fun x => by simp [mul_add])

private lemma fourierOnShell_smul_pd {m : ℝ} (hm : 0 < m) (c : ℂ) (f : TestFn4D) (q : Fin 3 → ℝ) :
    fourierOnShell hm (c • ⇑f) q = c * fourierOnShell hm f q := by
  unfold fourierOnShell fourier4D
  rw [← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by simp [mul_left_comm])

private lemma conjFn_add_pd (f₁ f₂ : TestFn4D) :
    conjFn (⇑f₁ + ⇑f₂) = ⇑(conjTestFn f₁) + ⇑(conjTestFn f₂) :=
  funext fun x => by simp [conjFn, conjTestFn_apply]

private lemma conjFn_smul_pd (c : ℂ) (f : TestFn4D) :
    conjFn (c • ⇑f) = star c • ⇑(conjTestFn f) :=
  funext fun x => by simp [conjFn, conjTestFn_apply, star_mul, mul_comm]

private lemma conjTestFn_add_pd (f₁ f₂ : TestFn4D) : conjTestFn (f₁ + f₂) = conjTestFn f₁ + conjTestFn f₂ := by
  ext x; simp [conjTestFn_apply]

private lemma conjTestFn_smul_pd (c : ℂ) (f : TestFn4D) : conjTestFn (c • f) = star c • conjTestFn f := by
  ext x; simp [conjTestFn_apply, star_mul, mul_comm]

private lemma diracModeLp_congr_pd {m : ℝ} (anti : Bool) {ψ₁ ψ₂ : Fin 2 → (Fin 3 → ℝ) → ℂ}
    (h₁ : ∀ s, MemLp (ψ₁ s) 2 (onShellMeasure m)) (h₂ : ∀ s, MemLp (ψ₂ s) 2 (onShellMeasure m))
    (heq : ψ₁ = ψ₂) : diracModeLp m anti h₁ = diracModeLp m anti h₂ := by
  subst heq; rfl

private lemma diracModeLp_add_pd {m : ℝ} (hm : 0 < m) (anti : Bool) (w : (Fin 3 → ℝ) → Fin 2 → ℂ)
    {f₁ f₂ : TestFn4D}
    (h12 : ∀ s, MemLp (fun q => w q s * fourierOnShell hm (f₁ + f₂) q) 2 (onShellMeasure m))
    (h1 : ∀ s, MemLp (fun q => w q s * fourierOnShell hm f₁ q) 2 (onShellMeasure m))
    (h2 : ∀ s, MemLp (fun q => w q s * fourierOnShell hm f₂ q) 2 (onShellMeasure m)) :
    diracModeLp m anti h12 = diracModeLp m anti h1 + diracModeLp m anti h2 := by
  apply Lp.ext
  filter_upwards [(memLp_diracSectorFn anti h12).coeFn_toLp,
    Lp.coeFn_add (diracModeLp m anti h1) (diracModeLp m anti h2),
    (memLp_diracSectorFn anti h1).coeFn_toLp, (memLp_diracSectorFn anti h2).coeFn_toLp] with x hL hA hR1 hR2
  rw [hA, Pi.add_apply]; change (MemLp.toLp _ _) x = (MemLp.toLp _ _) x + (MemLp.toLp _ _) x
  rw [hL, hR1, hR2]; unfold diracSectorFn; split_ifs
  · dsimp only
    rw [fourierOnShell_add_pd hm f₁ f₂, mul_add]
  · simp

private lemma diracModeLp_smul_pd {m : ℝ} (hm : 0 < m) (anti : Bool) (w : (Fin 3 → ℝ) → Fin 2 → ℂ)
    (c : ℂ) {f : TestFn4D}
    (hcf : ∀ s, MemLp (fun q => w q s * fourierOnShell hm (c • f) q) 2 (onShellMeasure m))
    (hf : ∀ s, MemLp (fun q => w q s * fourierOnShell hm f q) 2 (onShellMeasure m)) :
    diracModeLp m anti hcf = c • diracModeLp m anti hf := by
  apply Lp.ext
  filter_upwards [(memLp_diracSectorFn anti hcf).coeFn_toLp,
    Lp.coeFn_smul c (diracModeLp m anti hf), (memLp_diracSectorFn anti hf).coeFn_toLp] with x hL hS hR
  rw [hS, Pi.smul_apply, smul_eq_mul]; change (MemLp.toLp _ _) x = c * (MemLp.toLp _ _) x
  rw [hL, hR]; unfold diracSectorFn; split_ifs
  · dsimp only
    rw [fourierOnShell_smul_pd hm c f]; ring
  · simp

private lemma diracField_add_pd {m : ℝ} (hm : 0 < m) (α : Fin 4) (f₁ f₂ : TestFn4D) (Φ : FermionicFockDom m) :
    diracField hm α (schwartzToDiracTestFn hm (f₁ + f₂)) Φ =
      diracField hm α (schwartzToDiracTestFn hm f₁) Φ + diracField hm α (schwartzToDiracTestFn hm f₂) Φ := by
  have hu : diracModeLp m false ((schwartzToDiracTestFn hm (f₁ + f₂)).mem_u α) =
      diracModeLp m false ((schwartzToDiracTestFn hm f₁).mem_u α) +
        diracModeLp m false ((schwartzToDiracTestFn hm f₂).mem_u α) := by
    refine (diracModeLp_congr_pd false ((schwartzToDiracTestFn hm (f₁ + f₂)).mem_u α)
      (memLp_uSpinor_mul_fourierOnShell hm (conjTestFn f₁ + conjTestFn f₂) α)
      (by funext s q; simp [schwartzToDiracTestFn, conjFn_add_pd])).trans ?_
    exact (diracModeLp_add_pd hm false (fun q s => star (uSpinor hm q s α))
      (memLp_uSpinor_mul_fourierOnShell hm (conjTestFn f₁ + conjTestFn f₂) α)
      (memLp_uSpinor_mul_fourierOnShell hm (conjTestFn f₁) α)
      (memLp_uSpinor_mul_fourierOnShell hm (conjTestFn f₂) α)).trans
      (congr_arg₂ (· + ·)
        (diracModeLp_congr_pd false _ _ (by funext s q; rfl))
        (diracModeLp_congr_pd false _ _ (by funext s q; rfl)))
  have hv : diracModeLp m true ((schwartzToDiracTestFn hm (f₁ + f₂)).mem_v α) =
      diracModeLp m true ((schwartzToDiracTestFn hm f₁).mem_v α) +
        diracModeLp m true ((schwartzToDiracTestFn hm f₂).mem_v α) :=
    diracModeLp_add_pd hm true (fun q s => vSpinor hm q s α) _ _ _
  simp only [diracField, LinearMap.add_apply, bOp, dDag, hu, hv, fermiAnnihil_add, fermiCreate_add]; abel

private lemma diracField_smul_pd {m : ℝ} (hm : 0 < m) (α : Fin 4) (c : ℂ) (f : TestFn4D) (Φ : FermionicFockDom m) :
    diracField hm α (schwartzToDiracTestFn hm (c • f)) Φ =
      c • diracField hm α (schwartzToDiracTestFn hm f) Φ := by
  have hu : diracModeLp m false ((schwartzToDiracTestFn hm (c • f)).mem_u α) =
      star c • diracModeLp m false ((schwartzToDiracTestFn hm f).mem_u α) := by
    refine (diracModeLp_congr_pd false ((schwartzToDiracTestFn hm (c • f)).mem_u α)
      (memLp_uSpinor_mul_fourierOnShell hm (star c • conjTestFn f) α)
      (by funext s q; simp [schwartzToDiracTestFn, conjFn_smul_pd])).trans ?_
    exact (diracModeLp_smul_pd hm false (fun q s => star (uSpinor hm q s α)) (star c)
      (memLp_uSpinor_mul_fourierOnShell hm (star c • conjTestFn f) α)
      (memLp_uSpinor_mul_fourierOnShell hm (conjTestFn f) α)).trans
      (congr_arg (star c • ·)
        (diracModeLp_congr_pd false _ _ (by funext s q; rfl)))
  have hv : diracModeLp m true ((schwartzToDiracTestFn hm (c • f)).mem_v α) =
      c • diracModeLp m true ((schwartzToDiracTestFn hm f).mem_v α) :=
    diracModeLp_smul_pd hm true (fun q s => vSpinor hm q s α) c _ _
  simp only [diracField, LinearMap.add_apply, bOp, dDag, hu, hv, fermiAnnihil_smul, fermiCreate_smul, star_star]
  exact DFinsupp.ext fun k => by simp [smul_add]

private lemma diracDagField_add_pd {m : ℝ} (hm : 0 < m) (α : Fin 4) (f₁ f₂ : TestFn4D) (Φ : FermionicFockDom m) :
    diracDagField hm α (f₁ + f₂) Φ = diracDagField hm α f₁ Φ + diracDagField hm α f₂ Φ := by
  have hu : diracModeLp m false (memLp_uSpinor_mul_fourierOnShell hm (f₁ + f₂) α) =
      diracModeLp m false (memLp_uSpinor_mul_fourierOnShell hm f₁ α) +
        diracModeLp m false (memLp_uSpinor_mul_fourierOnShell hm f₂ α) :=
    diracModeLp_add_pd hm false (fun q s => star (uSpinor hm q s α)) _ _ _
  have hv : diracModeLp m true (memLp_vSpinor_mul_fourierOnShell hm (conjTestFn (f₁ + f₂)) α) =
      diracModeLp m true (memLp_vSpinor_mul_fourierOnShell hm (conjTestFn f₁) α) +
        diracModeLp m true (memLp_vSpinor_mul_fourierOnShell hm (conjTestFn f₂) α) := by
    refine (diracModeLp_congr_pd true (memLp_vSpinor_mul_fourierOnShell hm (conjTestFn (f₁ + f₂)) α)
      (memLp_vSpinor_mul_fourierOnShell hm (conjTestFn f₁ + conjTestFn f₂) α)
      (by funext s q; simp [conjTestFn_add_pd])).trans ?_
    exact diracModeLp_add_pd hm true (fun q s => vSpinor hm q s α) _ _ _
  simp only [diracDagField, LinearMap.add_apply, bDag, dOp, hu, hv, fermiCreate_add, fermiAnnihil_add]; abel

private lemma diracDagField_smul_pd {m : ℝ} (hm : 0 < m) (α : Fin 4) (c : ℂ) (f : TestFn4D) (Φ : FermionicFockDom m) :
    diracDagField hm α (c • f) Φ = c • diracDagField hm α f Φ := by
  have hu : diracModeLp m false (memLp_uSpinor_mul_fourierOnShell hm (c • f) α) =
      c • diracModeLp m false (memLp_uSpinor_mul_fourierOnShell hm f α) :=
    diracModeLp_smul_pd hm false (fun q s => star (uSpinor hm q s α)) c _ _
  have hv : diracModeLp m true (memLp_vSpinor_mul_fourierOnShell hm (conjTestFn (c • f)) α) =
      star c • diracModeLp m true (memLp_vSpinor_mul_fourierOnShell hm (conjTestFn f) α) := by
    refine (diracModeLp_congr_pd true (memLp_vSpinor_mul_fourierOnShell hm (conjTestFn (c • f)) α)
      (memLp_vSpinor_mul_fourierOnShell hm (star c • conjTestFn f) α)
      (by funext s q; simp [conjTestFn_smul_pd])).trans ?_
    exact diracModeLp_smul_pd hm true (fun q s => vSpinor hm q s α) (star c) _ _
  simp only [diracDagField, LinearMap.add_apply, bDag, dOp, hu, hv, fermiCreate_smul, fermiAnnihil_smul, star_star]
  exact DFinsupp.ext fun k => by simp [smul_add]

/-- `ℂ`-linear free massive Dirac field operator `TestFn4D →ₗ[ℂ] (fermionicFockDomain m →ₗ[ℂ] fermionicFockDomain m)`. -/
def diracDomainOpLM {m : ℝ} (hm : 0 < m) (α : Fin 4) :
    TestFn4D →ₗ[ℂ] (fermionicFockDomain m →ₗ[ℂ] fermionicFockDomain m) where
  toFun := diracDomainOp hm α
  map_add' f₁ f₂ := LinearMap.ext fun ψ => Subtype.ext (by
    simp only [LinearMap.add_apply, Submodule.coe_add, diracDomainOp, LinearMap.comp_apply,
      LinearEquiv.coe_coe, fermionicDomEquiv_coe, diracField_add_pd, map_add])
  map_smul' c f := LinearMap.ext fun ψ => Subtype.ext (by
    simp only [RingHom.id_apply, LinearMap.smul_apply, Submodule.coe_smul, diracDomainOp, LinearMap.comp_apply,
      LinearEquiv.coe_coe, fermionicDomEquiv_coe, diracField_smul_pd, map_smul])

/-- `ℂ`-linear Hilbert-adjoint free massive Dirac field operator on `fermionicFockDomain m`. -/
def diracAdjDomainOpLM {m : ℝ} (hm : 0 < m) (α : Fin 4) :
    TestFn4D →ₗ[ℂ] (fermionicFockDomain m →ₗ[ℂ] fermionicFockDomain m) where
  toFun := diracAdjDomainOp hm α
  map_add' f₁ f₂ := LinearMap.ext fun ψ => Subtype.ext (by
    simp only [LinearMap.add_apply, Submodule.coe_add, diracAdjDomainOp, LinearMap.comp_apply,
      LinearEquiv.coe_coe, fermionicDomEquiv_coe, diracDagField_add_pd, map_add])
  map_smul' c f := LinearMap.ext fun ψ => Subtype.ext (by
    simp only [RingHom.id_apply, LinearMap.smul_apply, Submodule.coe_smul, diracAdjDomainOp, LinearMap.comp_apply,
      LinearEquiv.coe_coe, fermionicDomEquiv_coe, diracDagField_smul_pd, map_smul])

/-- **Genuine Infinite-Dimensional 4D Free Massive Dirac `PureWightmanField4D` (`m > 0`).**
Satisfies the textbook pure Wightman axioms (SNAG + Poincaré covariance + Schwartz vacuum
continuity) with zero spectral-data, extended-tube, or 2-point locality axioms. -/
def freeDiracPureWightmanField {m : ℝ} (hm : 0 < m) :
    PureWightmanField4D diracSpinorRep4D (FermionicFockHilbert m) where
  U := fermionicFockPoincareRep hm
  U_trans_cont := fermionicFockPoincareRep_trans_continuous hm
  spectral_condition := fermionicFockPoincareRep_spectral_condition hm
  Ω := fermionicFockVac m
  Ω_norm := fermionicFockVac_norm m
  Ω_inv := fermionicFockVac_inv hm
  domain := fermionicFockDomain m
  domain_dense := fermionicFockDomain_dense m
  Ω_mem_domain := fermionicFockVac_mem_domain m
  domain_poincare_inv := fun g _ h => fermionicFockDomain_poincare_inv hm g h
  field := diracDomainOpLM hm
  fieldAdj := diracAdjDomainOpLM hm
  field_adj_inner := diracDomainOp_adj hm
  poincare_covariant := diracDomainOp_poincare_covariant hm
  field_vac_continuous := diracDomainOp_vac_continuous hm
  fieldAdj_vac_continuous := diracAdjDomainOp_vac_continuous hm

/-- Exact operator-level spacelike anticommutativity for `freeDiracPureWightmanField hm`. -/
theorem freeDiracPureWightmanField_anticomm {m : ℝ} (hm : 0 < m) :
    PureOpSpacelikeAnticomm (freeDiracPureWightmanField hm) :=
  fun α β f g hsep ψ => diracDomainOp_spacelike_anticomm hm α β f g hsep ψ

/-- Strict non-triviality: there exists a Schwartz test function `f₀` with `0 < ‖ψ₀(f₀) Ω‖`. -/
theorem freeDiracPureWightmanField_nontrivial {m : ℝ} (hm : 0 < m) :
    ∃ f₀ : TestFn4D,
      0 < ‖((freeDiracPureWightmanField hm).field 0 f₀
        ⟨(freeDiracPureWightmanField hm).Ω, (freeDiracPureWightmanField hm).Ω_mem_domain⟩ :
        FermionicFockHilbert m)‖ :=
  freeDiracRealSpectralField_nontrivial hm

/-- **Direct Pure-Wightman Fermionic Spin–Statistics Obstruction on the 4D Free Massive Dirac Field:**
rules out `PureOpSpacelikeComm` directly via `spin_statistics_4d_from_pure_wightman_fermion`
(SNAG-derived Källén–Lehmann + 2-point BHW + shrinking bump functions). -/
theorem freeDiracPureWightmanField_not_comm {m : ℝ} (hm : 0 < m) :
    ¬ PureOpSpacelikeComm (freeDiracPureWightmanField hm) := by
  intro hcomm
  obtain ⟨f₀, hpos⟩ := freeDiracPureWightmanField_nontrivial hm
  have hzero := (spin_statistics_4d_from_pure_wightman_fermion isHolomorphicSpinorRep_dirac
    (freeDiracPureWightmanField hm) ⟨0, rfl⟩ hcomm 0 f₀).1
  rw [hzero, ZeroMemClass.coe_zero, norm_zero] at hpos
  exact lt_irrefl 0 hpos

/-- **4D Free Massive Dirac Pure-Wightman Master Theorem:**
Bundles infinite-dimensionality, `PureWightmanField4D diracSpinorRep4D`, SNAG spectral condition,
exact `PureOpSpacelikeAnticomm`, strict non-triviality `0 < ‖ψ₀(f₀) Ω‖`, and exclusion of
`PureOpSpacelikeComm` directly via the zero-spectral-axiom fermionic Spin–Statistics theorem. -/
theorem pure_wightman_free_dirac_4d_master {m : ℝ} (hm : 0 < m) :
    CompleteSpace (FermionicFockHilbert m) ∧ ¬ FiniteDimensional ℂ (FermionicFockHilbert m) ∧
    (snagCovariantMomentumPVM (freeDiracPureWightmanField hm).U
      (freeDiracPureWightmanField hm).U_trans_cont).E ClosedForwardCone = 1 ∧
    PureOpSpacelikeAnticomm (freeDiracPureWightmanField hm) ∧
    (∃ f₀ : TestFn4D,
      0 < ‖((freeDiracPureWightmanField hm).field 0 f₀
        ⟨(freeDiracPureWightmanField hm).Ω, (freeDiracPureWightmanField hm).Ω_mem_domain⟩ :
        FermionicFockHilbert m)‖) ∧
    ¬ PureOpSpacelikeComm (freeDiracPureWightmanField hm) ∧
    Nonempty (WightmanField4D diracSpinorRep4D (FermionicFockHilbert m)) :=
  ⟨fermionicFockHilbert_complete m, fermionicFockHilbert_infiniteDimensional hm,
   (freeDiracPureWightmanField hm).spectral_condition,
   freeDiracPureWightmanField_anticomm hm,
   freeDiracPureWightmanField_nontrivial hm,
   freeDiracPureWightmanField_not_comm hm,
   ⟨(freeDiracPureWightmanField hm).toWightmanField4D isHolomorphicSpinorRep_dirac⟩⟩

end
end EverythingIsALie.Spacetime.Wightman
