/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wightman.FreeScalarFockPoincare4D
import EverythingIsALie.Spacetime.Wightman.FreeScalarExtendedTube4D
import EverythingIsALie.Spacetime.Wightman.FreeScalarSchwartzMicrocausality4D
import EverythingIsALie.Spacetime.Wightman.SpinStatistics4D
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-!
# Genuine Infinite-Dimensional 4D Free Massive Scalar `WightmanField4D` Instance

Constructs the 4D free massive Klein–Gordon scalar quantum field (`m > 0`) as a full
`WightmanField4D scalarSpinorRep (BosonicFockHilbert m)` instance and establishes:

1. **1-Particle Wigner Covariance & Fock CCR Intertwining (`scalarOneParticleUnitary`,
   `fockDomPoincareAct_createOp`, `fockDomPoincareAct_annihilOp`):** Exact intertwining of
   `bosonicFockPoincareRep` with creation and annihilation operators on `BosonicFockDom m`.
2. **Full `WightmanField4D` Instance (`freeScalarWightmanField`):** Complete infinite-dimensional
   bosonic Fock Hilbert space, strongly continuous unitary `PoincareCover` representation, SNAG
   forward-cone spectral condition, invariant unit vacuum with orthogonal 1-particle excited state,
   dense Poincaré-invariant domain, Hermitian field operator on `TestFn4D`, exact Poincaré
   covariance, and exact Källén–Lehmann massive on-shell 2-point function.
3. **Exact Operator Microcausality, Strict Non-Triviality, & Spin–Statistics Consistency:**
   Proves `OpSpacelikeComm (freeScalarWightmanField hm)` for all spacelike-separated Schwartz test
   functions, constructs an explicit smooth compactly supported witness `f₀` with `0 < ‖φ(f₀) Ω‖`,
   proves `¬ OpSpacelikeAnticomm` (via 2-particle bosonic CCR) and `¬ SatisfiesSpacelikeAnticomm`
   (via `spin_statistics_4d_boson_anticomm_vanishes`), bundled in
   `free_scalar_wightman_instance_4d_master`.
-/

namespace EverythingIsALie.Spacetime.Wightman

open EverythingIsALie.Spacetime.Symmetries EverythingIsALie.Spacetime.Wigner EverythingIsALie.Spacetime.WightmanTube
open MeasureTheory Filter Topology
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal ContDiff

noncomputable section

/-! ### Section 1: 1-Particle Wigner Unitary & Fock Creation/Annihilation Covariance -/

private lemma continuous_onShellPhase {m : ℝ} (hm : 0 < m) (a : Momentum) :
    Continuous fun q : Fin 3 → ℝ => Complex.exp (I * (minkDot a (onShellFourMom hm q) : ℂ)) := by
  have hdot : Continuous fun q : Fin 3 → ℝ => minkDot a (onShellFourMom hm q) := by
    unfold minkDot; simp only [onShellFourMom_zero, onShellFourMom_one, onShellFourMom_two, onShellFourMom_three]
    exact ((((continuous_const.mul (continuous_massShellEnergy m)).sub (continuous_const.mul (continuous_apply 0))).sub
      (continuous_const.mul (continuous_apply 1))).sub (continuous_const.mul (continuous_apply 2)))
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hdot))
/-- 1-particle massive scalar Wigner unitary representation on `L²(H_m⁺, dμ_m)`. -/
def scalarOneParticleUnitary {m : ℝ} (hm : 0 < m) (g : PoincareCover) :
    Lp ℂ 2 (onShellMeasure m) →ₗᵢ[ℂ] Lp ℂ 2 (onShellMeasure m) :=
  (phaseMulOp (fun q => Complex.exp (I * (minkDot g.trans (onShellFourMom hm q) : ℂ)))
    (continuous_onShellPhase hm g.trans).aestronglyMeasurable
    (fun q => by rw [mul_comm I, Complex.norm_exp_ofReal_mul_I])).comp
    (Lp.compMeasurePreservingₗᵢ ℂ (boostSpatial hm g.rot⁻¹) (measurePreserving_boostSpatial hm g.rot⁻¹))
lemma scalarOneParticleUnitary_coeFn {m : ℝ} (hm : 0 < m) (g : PoincareCover)
    (ψ : Lp ℂ 2 (onShellMeasure m)) :
    scalarOneParticleUnitary hm g ψ =ᵐ[onShellMeasure m]
      fun q => Complex.exp (I * (minkDot g.trans (onShellFourMom hm q) : ℂ)) * ψ (boostSpatial hm g.rot⁻¹ q) := by
  let φ := Lp.compMeasurePreservingₗᵢ ℂ (boostSpatial hm g.rot⁻¹) (measurePreserving_boostSpatial hm g.rot⁻¹) ψ
  filter_upwards [(memLp_phase_mul (continuous_onShellPhase hm g.trans).aestronglyMeasurable
      (fun q => by rw [mul_comm I, Complex.norm_exp_ofReal_mul_I]) φ).coeFn_toLp,
    Lp.coeFn_compMeasurePreserving ψ (measurePreserving_boostSpatial hm g.rot⁻¹)] with q h1 h2
  exact h1.trans (congr_arg _ h2)
private lemma sl2Act_onShellFourMom {m : ℝ} (hm : 0 < m) (A : SL2C) (q : Fin 3 → ℝ) :
    sl2Act A (onShellFourMom hm q) = onShellFourMom hm (boostSpatial hm A q) := by
  unfold onShellFourMom boostSpatial; rw [massShellChart_spatialOfMassShell]; rfl
lemma scalarOneParticleUnitary_posShellLp {m : ℝ} (hm : 0 < m) (g : PoincareCover) (f : TestFn4D) :
    scalarOneParticleUnitary hm g (posShellLp hm (schwartzToFreeTestFn hm f)) =
      posShellLp hm (schwartzToFreeTestFn hm (poincareTestAct g f)) := by
  apply Lp.ext
  filter_upwards [scalarOneParticleUnitary_coeFn hm g (posShellLp hm (schwartzToFreeTestFn hm f)),
    (measurePreserving_boostSpatial hm g.rot⁻¹).quasiMeasurePreserving.ae_eq_comp
      (schwartzToFreeTestFn hm f).mem_pos.coeFn_toLp,
    (schwartzToFreeTestFn hm (poincareTestAct g f)).mem_pos.coeFn_toLp] with q h1 h2 h3
  rw [h1]; unfold posShellLp; rw [h3]
  have h2' : (schwartzToFreeTestFn hm f).mem_pos.toLp _ (boostSpatial hm g.rot⁻¹ q) =
      fourierOnShell hm f (boostSpatial hm g.rot⁻¹ q) := h2
  rw [h2', fourierOnShell, fourierOnShell]
  have hact : (poincareTestAct g f : Momentum → ℂ) = poincareAct4D g f := rfl
  change Complex.exp (I * (minkDot g.trans (onShellFourMom hm q) : ℂ)) *
      fourier4D f (onShellFourMom hm (boostSpatial hm g.rot⁻¹ q)) = fourier4D (poincareTestAct g f) (onShellFourMom hm q)
  rw [hact, fourier4D_poincareAct4D, sl2Act_onShellFourMom]
lemma scalarOneParticleUnitary_negShellLp {m : ℝ} (hm : 0 < m) (g : PoincareCover) (f : TestFn4D) :
    scalarOneParticleUnitary hm g (negShellLp hm (schwartzToFreeTestFn hm f)) =
      negShellLp hm (schwartzToFreeTestFn hm (poincareTestAct g f)) := by
  have hconj : conjTestFn (poincareTestAct g f) = poincareTestAct g (conjTestFn f) := rfl
  change scalarOneParticleUnitary hm g (posShellLp hm (schwartzToFreeTestFn hm (conjTestFn f))) =
    posShellLp hm (schwartzToFreeTestFn hm (conjTestFn (poincareTestAct g f)))
  rw [hconj]; exact scalarOneParticleUnitary_posShellLp hm g (conjTestFn f)

private lemma createRaw_memLp_boson {m : ℝ} {n : ℕ}
    (ψ : Lp ℂ 2 (onShellMeasure m)) (f : Lp ℂ 2 (prodMeasure (onShellMeasure m) n)) :
    MemLp (createRaw (onShellMeasure m) true ψ f) 2 (prodMeasure (onShellMeasure m) (n + 1)) := by
  have hterm (k : Fin (n + 1)) :
      MemLp (fun q : Fin (n + 1) → (Fin 3 → ℝ) => statSign true ^ k.val * ψ (q k) * f (q ∘ k.succAbove))
        2 (prodMeasure (onShellMeasure m) (n + 1)) := by
    have hprod : MemLp (fun p : (Fin 3 → ℝ) × (Fin n → (Fin 3 → ℝ)) => ψ p.1 * f p.2) 2
        ((onShellMeasure m).prod (prodMeasure (onShellMeasure m) n)) :=
      (memLp_two_iff_integrable_sq_norm ((Lp.aestronglyMeasurable ψ).comp_fst.mul (Lp.aestronglyMeasurable f).comp_snd)).mpr
        (((Lp.memLp ψ).norm.integrable_sq.mul_prod (Lp.memLp f).norm.integrable_sq).congr
          (ae_of_all _ fun p => by simp only [Pi.mul_apply, norm_mul, mul_pow]))
    exact (hprod.comp_measurePreserving (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => onShellMeasure m) k)).ae_eq
      (ae_of_all _ fun q => by change ψ (q k) * f (q ∘ k.succAbove) = _; simp [statSign])
  unfold createRaw; exact (memLp_finsetSum Finset.univ fun k _ => hterm k).const_mul _
private lemma createSector_coeFn {m : ℝ} {n : ℕ}
    (ψ : Lp ℂ 2 (onShellMeasure m)) (f : SectorLp (onShellMeasure m) true n) :
    (createSector (onShellMeasure m) true ψ f).1 =ᵐ[prodMeasure (onShellMeasure m) (n + 1)]
      createRaw (onShellMeasure m) true ψ f.1 := (createRaw_memLp_boson ψ f.1).coeFn_toLp
private lemma qmp_eval_boson (m : ℝ) {n : ℕ} (k : Fin (n + 1)) :
    Measure.QuasiMeasurePreserving (fun q : Fin (n + 1) → (Fin 3 → ℝ) => q k)
      (prodMeasure (onShellMeasure m) (n + 1)) (onShellMeasure m) :=
  (Measure.quasiMeasurePreserving_fst (μ := onShellMeasure m) (ν := prodMeasure (onShellMeasure m) n)).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => onShellMeasure m) k).quasiMeasurePreserving
private lemma qmp_succAbove_boson (m : ℝ) {n : ℕ} (k : Fin (n + 1)) :
    Measure.QuasiMeasurePreserving (fun q : Fin (n + 1) → (Fin 3 → ℝ) => q ∘ k.succAbove)
      (prodMeasure (onShellMeasure m) (n + 1)) (prodMeasure (onShellMeasure m) n) :=
  (Measure.quasiMeasurePreserving_snd (μ := onShellMeasure m) (ν := prodMeasure (onShellMeasure m) n)).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => onShellMeasure m) k).quasiMeasurePreserving

lemma fockSectorUnitary_createSector {m : ℝ} (hm : 0 < m) {n : ℕ} (g : PoincareCover)
    (ψ : Lp ℂ 2 (onShellMeasure m)) (f : SectorLp (onShellMeasure m) true n) :
    fockSectorUnitary hm (n + 1) g (createSector (onShellMeasure m) true ψ f) =
      createSector (onShellMeasure m) true (scalarOneParticleUnitary hm g ψ) (fockSectorUnitary hm n g f) := by
  apply Subtype.ext; apply Lp.ext
  filter_upwards [fockLpUnitary_coeFn hm (n + 1) g (createSector (onShellMeasure m) true ψ f).1,
    (measurePreserving_boostSpatialPi hm (n + 1) g.rot⁻¹).quasiMeasurePreserving.ae_eq_comp (createSector_coeFn ψ f),
    createSector_coeFn (scalarOneParticleUnitary hm g ψ) (fockSectorUnitary hm n g f),
    ae_all_iff.mpr fun k : Fin (n + 1) => (qmp_eval_boson m k).ae_eq_comp (scalarOneParticleUnitary_coeFn hm g ψ),
    ae_all_iff.mpr fun k : Fin (n + 1) => (qmp_succAbove_boson m k).ae_eq_comp (fockLpUnitary_coeFn hm n g f.1)] with
    q h1 h2 h3 hψ hf
  change fockLpUnitary hm (n + 1) g (createSector (onShellMeasure m) true ψ f).1 q = _
  rw [h1, h3]
  have h2' : (createSector (onShellMeasure m) true ψ f).1 (boostSpatialPi hm g.rot⁻¹ q) =
      createRaw (onShellMeasure m) true ψ f.1 (boostSpatialPi hm g.rot⁻¹ q) := h2
  rw [h2']; unfold createRaw; rw [mul_left_comm, Finset.mul_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ => ?_
  have hψk : scalarOneParticleUnitary hm g ψ (q k) =
      Complex.exp (I * (minkDot g.trans (onShellFourMom hm (q k)) : ℂ)) * ψ (boostSpatial hm g.rot⁻¹ (q k)) := hψ k
  have hfk : (fockSectorUnitary hm n g f).1 (q ∘ k.succAbove) =
      fockPhase hm g.trans (q ∘ k.succAbove) * f.1 (boostSpatialPi hm g.rot⁻¹ (q ∘ k.succAbove)) := hf k
  have hphase : fockPhase hm g.trans q =
      Complex.exp (I * (minkDot g.trans (onShellFourMom hm (q k)) : ℂ)) * fockPhase hm g.trans (q ∘ k.succAbove) := by
    unfold fockPhase; rw [← Complex.exp_add]; congr 1
    have htot : totalFourMom hm q = onShellFourMom hm (q k) + totalFourMom hm (q ∘ k.succAbove) := by
      ext μ; simp only [totalFourMom, Finset.sum_apply, Pi.add_apply]
      simpa [Function.comp_apply] using Fin.sum_univ_succAbove (fun j : Fin (n + 1) => onShellFourMom hm (q j) μ) k
    rw [htot, minkDot_add_right]; push_cast; ring
  have hbst : boostSpatialPi hm g.rot⁻¹ q ∘ k.succAbove = boostSpatialPi hm g.rot⁻¹ (q ∘ k.succAbove) := rfl
  rw [hψk, hfk, hphase, hbst]; change _ * (_ * _ * _) = _; simp only [boostSpatialPi]; ring

lemma fockSectorUnitary_annihilSector {m : ℝ} (hm : 0 < m) {n : ℕ} (g : PoincareCover)
    (ψ : Lp ℂ 2 (onShellMeasure m)) (f : SectorLp (onShellMeasure m) true (n + 1)) :
    fockSectorUnitary hm n g (annihilSector (onShellMeasure m) true ψ f) =
      annihilSector (onShellMeasure m) true (scalarOneParticleUnitary hm g ψ) (fockSectorUnitary hm (n + 1) g f) := by
  refine ext_inner_left ℂ fun h => ?_
  have hinv : fockSectorUnitary hm n g (fockSectorUnitary hm n g⁻¹ h) = h := by
    change (fockSectorUnitary hm n g * fockSectorUnitary hm n g⁻¹) h = h
    rw [← map_mul, mul_inv_cancel, map_one]; rfl
  have h1 : ⟪h, fockSectorUnitary hm n g (annihilSector (onShellMeasure m) true ψ f)⟫_ℂ =
      ⟪fockSectorUnitary hm n g⁻¹ h, annihilSector (onShellMeasure m) true ψ f⟫_ℂ := by
    conv_lhs => rw [← hinv]
    exact (fockSectorUnitary hm n g).inner_map_map _ _
  have h2 : ⟪fockSectorUnitary hm n g⁻¹ h, annihilSector (onShellMeasure m) true ψ f⟫_ℂ =
      ⟪createSector (onShellMeasure m) true ψ (fockSectorUnitary hm n g⁻¹ h), f⟫_ℂ :=
    (inner_createSector_left (onShellMeasure m) true ψ (fockSectorUnitary hm n g⁻¹ h) f).symm
  have h3 : ⟪createSector (onShellMeasure m) true ψ (fockSectorUnitary hm n g⁻¹ h), f⟫_ℂ =
      ⟪fockSectorUnitary hm (n + 1) g (createSector (onShellMeasure m) true ψ (fockSectorUnitary hm n g⁻¹ h)),
        fockSectorUnitary hm (n + 1) g f⟫_ℂ :=
    ((fockSectorUnitary hm (n + 1) g).inner_map_map _ _).symm
  rw [h1, h2, h3, fockSectorUnitary_createSector, hinv]
  exact inner_createSector_left (onShellMeasure m) true (scalarOneParticleUnitary hm g ψ) h (fockSectorUnitary hm (n + 1) g f)

private lemma fockDomPoincareAct_single {m : ℝ} (hm : 0 < m) (g : PoincareCover) {n : ℕ}
    (f : SectorLp (onShellMeasure m) true n) :
    fockDomPoincareAct hm g (DFinsupp.single n f) = DFinsupp.single n (fockSectorUnitary hm n g f) := by
  refine DFinsupp.ext fun k => ?_; rw [fockDomPoincareAct_apply]
  by_cases hk : k = n; · subst hk; simp
  · rw [DFinsupp.single_eq_of_ne hk, DFinsupp.single_eq_of_ne hk, map_zero]
lemma fockDomPoincareAct_createOp {m : ℝ} (hm : 0 < m) (g : PoincareCover)
    (ψ : Lp ℂ 2 (onShellMeasure m)) (Φ : BosonicFockDom m) :
    fockDomPoincareAct hm g (bosonCreate m ψ Φ) =
      bosonCreate m (scalarOneParticleUnitary hm g ψ) (fockDomPoincareAct hm g Φ) := by
  induction Φ using DFinsupp.induction with
  | h0 => simp
  | ha n f Φ _ _ ih => simp only [map_add, ih, fockDomPoincareAct_single, createOp_single, fockSectorUnitary_createSector]
lemma fockDomPoincareAct_annihilOp {m : ℝ} (hm : 0 < m) (g : PoincareCover)
    (ψ : Lp ℂ 2 (onShellMeasure m)) (Φ : BosonicFockDom m) :
    fockDomPoincareAct hm g (bosonAnnihil m ψ Φ) =
      bosonAnnihil m (scalarOneParticleUnitary hm g ψ) (fockDomPoincareAct hm g Φ) := by
  induction Φ using DFinsupp.induction with
  | h0 => simp
  | ha n f Φ _ _ ih =>
    cases n with
    | zero => simp only [map_add, ih, fockDomPoincareAct_single, annihilOp_single_zero, map_zero]
    | succ k => simp only [map_add, ih, fockDomPoincareAct_single, annihilOp_single_succ, fockSectorUnitary_annihilSector]
lemma fockDomPoincareAct_freeScalarField {m : ℝ} (hm : 0 < m) (g : PoincareCover)
    (f : TestFn4D) (Φ : BosonicFockDom m) :
    fockDomPoincareAct hm g (freeScalarField hm (schwartzToFreeTestFn hm f) Φ) =
      freeScalarField hm (schwartzToFreeTestFn hm (poincareTestAct g f)) (fockDomPoincareAct hm g Φ) := by
  simp only [freeScalarField, LinearMap.add_apply, map_add,
    fockDomPoincareAct_annihilOp, fockDomPoincareAct_createOp,
    scalarOneParticleUnitary_negShellLp, scalarOneParticleUnitary_posShellLp]

/-! ### Section 2: Full `WightmanField4D scalarSpinorRep (BosonicFockHilbert m)` Instance -/

/-- Free massive scalar field operator on the dense finite-particle domain `bosonicFockDomain m`. -/
def freeScalarDomainOp {m : ℝ} (hm : 0 < m) (f : TestFn4D) :
    bosonicFockDomain m →ₗ[ℂ] bosonicFockDomain m :=
  (fockDomEquiv m).toLinearMap.comp
    ((freeScalarField hm (schwartzToFreeTestFn hm f)).comp (fockDomEquiv m).symm.toLinearMap)

private lemma freeScalarDomainOp_apply_symm {m : ℝ} (hm : 0 < m) (f : TestFn4D) (ψ : bosonicFockDomain m) :
    freeScalarDomainOp hm f ψ = fockDomEquiv m (freeScalarField hm (schwartzToFreeTestFn hm f) ((fockDomEquiv m).symm ψ)) := rfl
private lemma bosonicFockDomain_coe_eq (m : ℝ) (ψ : bosonicFockDomain m) :
    (ψ : BosonicFockHilbert m) = fockDomEmbed m ((fockDomEquiv m).symm ψ) :=
  congr_arg Subtype.val ((fockDomEquiv m).apply_symm_apply ψ).symm
private lemma fockDomEquiv_symm_apply (m : ℝ) (Φ : BosonicFockDom m) : (fockDomEquiv m).symm (fockDomEquiv m Φ) = Φ :=
  (fockDomEquiv m).symm_apply_apply Φ
private lemma fockDomEquiv_inj (m : ℝ) {Φ Ψ : BosonicFockDom m} (h : fockDomEquiv m Φ = fockDomEquiv m Ψ) : Φ = Ψ :=
  fockDomEmbed_injective m (congr_arg Subtype.val h)
private lemma fockDomEquiv_symm_eq_iff (m : ℝ) (ψ : bosonicFockDomain m) (Φ : BosonicFockDom m) :
    (fockDomEquiv m).symm ψ = Φ ↔ (ψ : BosonicFockHilbert m) = fockDomEmbed m Φ :=
  ⟨fun h => by rw [bosonicFockDomain_coe_eq, h], fun h =>
    fockDomEquiv_inj m (Subtype.ext (by rw [fockDomEquiv_coe, fockDomEquiv_coe, ← bosonicFockDomain_coe_eq, h]))⟩
private lemma fockDomEquiv_symm_vac (m : ℝ) :
    (fockDomEquiv m).symm ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ = bosonVac m :=
  (fockDomEquiv_symm_eq_iff m ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ (bosonVac m)).mpr rfl
private lemma fockDomEquiv_zero (m : ℝ) : fockDomEquiv m 0 = 0 := Subtype.ext (map_zero (fockDomEmbed m))
private lemma fockDomEquiv_add (m : ℝ) (Φ Ψ : BosonicFockDom m) :
    fockDomEquiv m (Φ + Ψ) = fockDomEquiv m Φ + fockDomEquiv m Ψ := Subtype.ext (map_add (fockDomEmbed m) Φ Ψ)
private lemma fockDomEquiv_sub (m : ℝ) (Φ Ψ : BosonicFockDom m) :
    fockDomEquiv m (Φ - Ψ) = fockDomEquiv m Φ - fockDomEquiv m Ψ := Subtype.ext (map_sub (fockDomEmbed m) Φ Ψ)
private lemma freeScalarDomainOp_comp {m : ℝ} (hm : 0 < m) (f g : TestFn4D) (ψ : bosonicFockDomain m) :
    freeScalarDomainOp hm f (freeScalarDomainOp hm g ψ) =
      fockDomEquiv m (freeScalarField hm (schwartzToFreeTestFn hm f)
        (freeScalarField hm (schwartzToFreeTestFn hm g) ((fockDomEquiv m).symm ψ))) := by
  simp only [freeScalarDomainOp_apply_symm, fockDomEquiv_symm_apply]

lemma freeScalarDomainOp_adj {m : ℝ} (hm : 0 < m) (f : TestFn4D) (ψ χ : bosonicFockDomain m) :
    ⟪(freeScalarDomainOp hm f ψ : BosonicFockHilbert m), (χ : BosonicFockHilbert m)⟫_ℂ =
      ⟪(ψ : BosonicFockHilbert m), (freeScalarDomainOp hm (conjTestFn f) χ : BosonicFockHilbert m)⟫_ℂ :=
  calc ⟪(freeScalarDomainOp hm f ψ : BosonicFockHilbert m), (χ : BosonicFockHilbert m)⟫_ℂ
      = ⟪fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm f) ((fockDomEquiv m).symm ψ)),
          fockDomEmbed m ((fockDomEquiv m).symm χ)⟫_ℂ :=
        congr_arg₂ (inner ℂ) rfl (bosonicFockDomain_coe_eq m χ)
    _ = fockInner (onShellMeasure m) (freeScalarField hm (schwartzToFreeTestFn hm f) ((fockDomEquiv m).symm ψ))
          ((fockDomEquiv m).symm χ) := fockDomEmbed_inner m _ _
    _ = fockInner (onShellMeasure m) ((fockDomEquiv m).symm ψ)
          (freeScalarField hm (schwartzToFreeTestFn hm (conjTestFn f)) ((fockDomEquiv m).symm χ)) :=
        freeScalarField_adjoint hm (schwartzToFreeTestFn hm f) _ _
    _ = ⟪fockDomEmbed m ((fockDomEquiv m).symm ψ),
          fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm (conjTestFn f)) ((fockDomEquiv m).symm χ))⟫_ℂ :=
        (fockDomEmbed_inner m _ _).symm
    _ = ⟪(ψ : BosonicFockHilbert m), (freeScalarDomainOp hm (conjTestFn f) χ : BosonicFockHilbert m)⟫_ℂ :=
        congr_arg₂ (inner ℂ) (bosonicFockDomain_coe_eq m ψ).symm rfl

lemma freeScalarDomainOp_poincare_covariant {m : ℝ} (hm : 0 < m) (g : PoincareCover)
    (f : TestFn4D) (ψ : bosonicFockDomain m) :
    bosonicFockPoincareRep hm g (freeScalarDomainOp hm f ψ : BosonicFockHilbert m) =
      (freeScalarDomainOp hm (poincareTestAct g f)
        ⟨bosonicFockPoincareRep hm g (ψ : BosonicFockHilbert m), bosonicFockDomain_poincare_inv hm g ψ.2⟩ :
        BosonicFockHilbert m) := by
  let Ψ' : bosonicFockDomain m :=
    ⟨bosonicFockPoincareRep hm g (ψ : BosonicFockHilbert m), bosonicFockDomain_poincare_inv hm g ψ.2⟩
  have hsymm : (fockDomEquiv m).symm Ψ' = fockDomPoincareAct hm g ((fockDomEquiv m).symm ψ) :=
    (fockDomEquiv_symm_eq_iff m Ψ' _).mpr
      ((congr_arg (bosonicFockPoincareRep hm g) (bosonicFockDomain_coe_eq m ψ)).trans
        (bosonicFockPoincareRep_fockDomEmbed hm g _))
  calc bosonicFockPoincareRep hm g (freeScalarDomainOp hm f ψ : BosonicFockHilbert m)
      = bosonicFockPoincareRep hm g (fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm f) ((fockDomEquiv m).symm ψ))) := rfl
    _ = fockDomEmbed m (fockDomPoincareAct hm g (freeScalarField hm (schwartzToFreeTestFn hm f) ((fockDomEquiv m).symm ψ))) :=
        bosonicFockPoincareRep_fockDomEmbed hm g _
    _ = fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm (poincareTestAct g f)) (fockDomPoincareAct hm g ((fockDomEquiv m).symm ψ))) :=
        congr_arg (fockDomEmbed m) (fockDomPoincareAct_freeScalarField hm g f _)
    _ = fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm (poincareTestAct g f)) ((fockDomEquiv m).symm Ψ')) :=
        congr_arg (fun Φ => fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm (poincareTestAct g f)) Φ)) hsymm.symm
    _ = (freeScalarDomainOp hm (poincareTestAct g f) Ψ' : BosonicFockHilbert m) := rfl

lemma minkFourierPos_eq_fourier4D (f : TestFn4D) (p : Momentum) :
    minkFourierPos f p = fourier4D f p :=
  integral_congr_ae (ae_of_all _ fun _ => mul_comm _ _)

lemma freeScalarDomainOp_norm_sq_vac {m : ℝ} (hm : 0 < m) (f : TestFn4D) :
    ‖(freeScalarDomainOp hm f ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)‖ ^ 2 =
      ∫ p : Momentum, ‖minkFourierPos f p‖ ^ 2 ∂(onShellMomentumMeasure hm) := by
  rw [freeScalarDomainOp_apply_symm, fockDomEquiv_symm_vac, fockDomEquiv_coe]
  have hnorm : ‖fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm f) (bosonVac m))‖ ^ 2 =
      (freeScalarW2 hm f f).re := by
    have hi : ⟪fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm f) (bosonVac m)),
        fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm f) (bosonVac m))⟫_ℂ =
        freeScalarW2 hm f f := by
      rw [fockDomEmbed_inner]; exact freeScalarField_w2_sesq hm (schwartzToFreeTestFn hm f) (schwartzToFreeTestFn hm f)
    have hre := congr_arg Complex.re hi
    simpa only [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] using hre
  rw [hnorm]
  have hint : Integrable (fun q : Fin 3 → ℝ => star (fourierOnShell hm f q) * fourierOnShell hm f q) (onShellMeasure m) :=
    (memLp_fourierOnShell_schwartz hm f).star.integrable_mul (memLp_fourierOnShell_schwartz hm f)
  have hlhs : (freeScalarW2 hm f f).re = ∫ q : Fin 3 → ℝ, ‖fourierOnShell hm f q‖ ^ 2 ∂(onShellMeasure m) := by
    unfold freeScalarW2; rw [← RCLike.re_eq_complex_re, ← integral_re hint]
    exact integral_congr_ae (ae_of_all _ fun q => by simp [Complex.sq_norm, Complex.normSq_apply])
  rw [hlhs, onShellMomentumMeasure]
  have hcont_m : Continuous fun p : Momentum => ‖minkFourierPos f p‖ ^ 2 := by
    have hc : Continuous (minkFourierPos f) :=
      continuous_of_dominated (bound := fun x : Momentum => ‖f x‖)
        (fun p => (f.continuous.mul (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (by unfold minkDot; fun_prop))))).aestronglyMeasurable)
        (fun p => ae_of_all _ fun x => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one])
        f.integrable.norm (ae_of_all _ fun x => continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul (Complex.continuous_ofReal.comp (by unfold minkDot; fun_prop)))))
    exact hc.norm.pow 2
  rw [integral_map (μ := onShellMeasure m) (continuous_onShellFourMom hm).measurable.aemeasurable hcont_m.aestronglyMeasurable]
  exact integral_congr_ae (ae_of_all _ fun q => by simp [minkFourierPos_eq_fourier4D, fourierOnShell])

/-- **Genuine Infinite-Dimensional 4D Free Massive Scalar Wightman Field (`m > 0`).** -/
def freeScalarWightmanField {m : ℝ} (hm : 0 < m) :
    WightmanField4D scalarSpinorRep (BosonicFockHilbert m) where
  U := bosonicFockPoincareRep hm
  U_trans_cont := bosonicFockPoincareRep_trans_continuous hm
  spectral_condition := bosonicFockPoincareRep_spectral_condition hm
  Ω := bosonicFockVac m
  Ω_norm := bosonicFockVac_norm m
  Ω_inv := bosonicFockVac_inv hm
  domain := bosonicFockDomain m
  domain_dense := bosonicFockDomain_dense m
  Ω_mem_domain := bosonicFockVac_mem_domain m
  domain_poincare_inv := fun g _ h => bosonicFockDomain_poincare_inv hm g h
  field := fun _ => freeScalarDomainOp hm
  fieldAdj := fun _ => freeScalarDomainOp hm
  field_adj_inner := fun _ => freeScalarDomainOp_adj hm
  poincare_covariant := fun g α f ψ => by
    have h1 : ∀ β : Fin 1, scalarSpinorRep.toRealRep g.rot⁻¹ α β = 1 := fun β => by fin_cases α; fin_cases β; rfl
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, h1, one_smul]
    exact freeScalarDomainOp_poincare_covariant hm g f ψ
  twoPoint := freeScalarKallenLehmannTwoPoint hm
  norm_sq_field_vac := fun _ f => freeScalarDomainOp_norm_sq_vac hm f
  norm_sq_fieldAdj_vac := fun _ f => freeScalarDomainOp_norm_sq_vac hm f

/-! ### Section 3: Exact Operator Microcausality, Strict Non-Triviality, & Spin–Statistics Check -/

private lemma freeScalarField_spacelike_comm_schwartz {m : ℝ} (hm : 0 < m) {f g : TestFn4D}
    (hsep : SpacelikeSeparated f g) (Φ : BosonicFockDom m) :
    freeScalarField hm (schwartzToFreeTestFn hm f) (freeScalarField hm (schwartzToFreeTestFn hm g) Φ) -
      freeScalarField hm (schwartzToFreeTestFn hm g) (freeScalarField hm (schwartzToFreeTestFn hm f) Φ) = 0 := by
  rw [freeScalarField_comm hm (schwartzToFreeTestFn hm f) (schwartzToFreeTestFn hm g) Φ]
  have hw : freeScalarW2 hm (conjFn (schwartzToFreeTestFn hm f).fn) (schwartzToFreeTestFn hm g).fn -
      freeScalarW2 hm (conjFn (schwartzToFreeTestFn hm g).fn) (schwartzToFreeTestFn hm f).fn = 0 :=
    sub_eq_zero.mpr (freeScalarW2_spacelike_comm_zero_schwartz hm hsep)
  rw [hw, zero_smul ℂ Φ]

private lemma freeScalarDomainOp_spacelike_comm {m : ℝ} (hm : 0 < m) {f g : TestFn4D}
    (hsep : SpacelikeSeparated f g) (ψ : bosonicFockDomain m) :
    freeScalarDomainOp hm f (freeScalarDomainOp hm g ψ) -
      freeScalarDomainOp hm g (freeScalarDomainOp hm f ψ) = 0 :=
  ((congr_arg₂ (· - ·) (freeScalarDomainOp_comp hm f g ψ) (freeScalarDomainOp_comp hm g f ψ)).trans
    (fockDomEquiv_sub m _ _).symm).trans
    ((congr_arg (fockDomEquiv m) (freeScalarField_spacelike_comm_schwartz hm hsep ((fockDomEquiv m).symm ψ))).trans
      (fockDomEquiv_zero m))

/-- **Exact Operator-Level Spacelike Microcausality (`OpSpacelikeComm`)** for all spacelike-separated
Schwartz test functions on the dense bosonic Fock domain. -/
theorem freeScalarWightmanField_opSpacelikeComm {m : ℝ} (hm : 0 < m) :
    OpSpacelikeComm (freeScalarWightmanField hm) :=
  fun _ _ _ _ hsep ψ => freeScalarDomainOp_spacelike_comm hm hsep ψ

private lemma exists_bump_testFn {m : ℝ} (hm : 0 < m) :
    ∃ f : TestFn4D, (∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) ∧ f 0 = 1 ∧
      ∀ x, f x ≠ 0 → x ∈ Metric.ball (0 : Momentum) (min (1 / (8 * m)) (1 / 4)) := by
  set r : ℝ := min (1 / (8 * m)) (1 / 4)
  have hr : 0 < r := lt_min (by positivity) (by norm_num)
  obtain ⟨φ, htsupp, hcomp, hsmooth, hrange, h0⟩ :=
    exists_contDiff_tsupport_subset (s := Metric.ball (0 : Momentum) r) (x := (0 : Momentum)) (n := (⊤ : ℕ∞))
      (Metric.ball_mem_nhds 0 hr)
  refine ⟨(hcomp.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hsmooth),
    fun x => ⟨(hrange ⟨x, rfl⟩).1, rfl⟩, by change (φ 0 : ℂ) = 1; rw [h0, Complex.ofReal_one], fun x hx => ?_⟩
  have hφx : φ x ≠ 0 := fun h => hx (by change (φ x : ℂ) = 0; rw [h, Complex.ofReal_zero])
  exact htsupp (subset_tsupport φ hφx)

private lemma posShellLp_norm_pos_of_bump {m : ℝ} (hm : 0 < m) {f : TestFn4D}
    (hnonneg : ∀ x, 0 ≤ (f x).re ∧ (f x).im = 0) (hf0 : f 0 = 1)
    (hsupp : ∀ x, f x ≠ 0 → x ∈ Metric.ball (0 : Momentum) (min (1 / (8 * m)) (1 / 4))) :
    0 < ‖posShellLp hm (schwartzToFreeTestFn hm f)‖ := by
  have hre0_pos : 0 < (fourierOnShell hm f 0).re := by
    have hint : Integrable (fun x : Momentum => Complex.exp (I * (minkDot (onShellFourMom hm 0) x : ℂ)) * f x) volume :=
      f.integrable.norm.mono' ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (by unfold minkDot; fun_prop)))).aestronglyMeasurable.mul f.continuous.aestronglyMeasurable)
        (ae_of_all _ fun x => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul])
    have hre_eq : (fourierOnShell hm f 0).re = ∫ x : Momentum, Real.cos (m * x 0) * (f x).re := by
      unfold fourierOnShell fourier4D; rw [← RCLike.re_eq_complex_re, ← integral_re hint]
      refine integral_congr_ae (ae_of_all _ fun x => ?_); dsimp only
      have hdot : minkDot (onShellFourMom hm 0) x = m * x 0 := by
        unfold minkDot; simp [onShellFourMom_zero, onShellFourMom_one, onShellFourMom_two, onShellFourMom_three, omegaMass, massShellEnergy, Real.sqrt_sq hm.le]
      rw [hdot, RCLike.re_eq_complex_re, Complex.mul_re, (hnonneg x).2, mul_zero, sub_zero,
        mul_comm I, Complex.exp_ofReal_mul_I_re]
    rw [hre_eq]
    have hcont_g : Continuous fun x : Momentum => Real.cos (m * x 0) * (f x).re :=
      (Real.continuous_cos.comp (continuous_const.mul (continuous_apply 0))).mul (Complex.continuous_re.comp f.continuous)
    have hnn_g : ∀ x : Momentum, 0 ≤ Real.cos (m * x 0) * (f x).re := fun x => by
      by_cases hx : f x = 0; · simp [hx]
      · have hball : ‖x‖ < min (1 / (8 * m)) (1 / 4) := by simpa [Metric.mem_ball, dist_zero_right] using hsupp x hx
        have hx0 : |x 0| < 1 / (8 * m) :=
          (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0 : |x 0| ≤ ‖x‖).trans_lt (lt_of_lt_of_le hball (min_le_left _ _))
        have habs : |m * x 0| < Real.pi / 2 := by
          rw [abs_mul, abs_of_pos hm]
          have h1 : m * |x 0| < 1 / 8 := by
            calc m * |x 0| < m * (1 / (8 * m)) := mul_lt_mul_of_pos_left hx0 hm
              _ = 1 / 8 := by field_simp [hm.ne']
          linarith [Real.two_le_pi]
        exact mul_nonneg (Real.cos_pos_of_mem_Ioo (abs_lt.mp habs)).le (hnonneg x).1
    have hcomp_g : HasCompactSupport fun x : Momentum => Real.cos (m * x 0) * (f x).re :=
      HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Momentum) (min (1 / (8 * m)) (1 / 4)))
        fun x hx => Metric.ball_subset_closedBall (hsupp x fun h => hx (by simp [h]))
    exact hcont_g.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (0 : Momentum)) hcomp_g hnn_g (by simp [hf0])
  have hcont_f : Continuous (fourierOnShell hm f) :=
    continuous_of_dominated (bound := fun x : Momentum => ‖f x‖)
      (fun q => (f.integrable.norm.mono' ((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
        (by unfold minkDot; fun_prop)))).aestronglyMeasurable.mul f.continuous.aestronglyMeasurable)
        (ae_of_all _ fun x => by dsimp only [Function.comp_def, Pi.mul_apply]; rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul])).aestronglyMeasurable)
      (fun q => ae_of_all _ fun x => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul])
      f.integrable.norm (ae_of_all _ fun x => by
        have hdot : Continuous fun q : Fin 3 → ℝ => minkDot (onShellFourMom hm q) x := by
          unfold minkDot; simp only [onShellFourMom_zero, onShellFourMom_one, onShellFourMom_two, onShellFourMom_three]
          exact ((((continuous_massShellEnergy m).mul continuous_const).sub ((continuous_apply 0).mul continuous_const)).sub
            ((continuous_apply 1).mul continuous_const)).sub ((continuous_apply 2).mul continuous_const)
        exact (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hdot))).mul continuous_const)
  have hsq_pos : 0 < ‖posShellLp hm (schwartzToFreeTestFn hm f)‖ ^ 2 := by
    have hnorm : ‖posShellLp hm (schwartzToFreeTestFn hm f)‖ ^ 2 =
        ∫ q : Fin 3 → ℝ, ‖fourierOnShell hm f q‖ ^ 2 ∂(onShellMeasure m) := by
      have hi := congr_arg Complex.re (inner_shellLp_eq_freeScalarW2 hm (schwartzToFreeTestFn hm f).mem_pos (schwartzToFreeTestFn hm f).mem_pos)
      rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] at hi
      have hint_w2 : Integrable (fun q : Fin 3 → ℝ => star (fourierOnShell hm f q) * fourierOnShell hm f q) (onShellMeasure m) :=
        (memLp_fourierOnShell_schwartz hm f).star.integrable_mul (memLp_fourierOnShell_schwartz hm f)
      unfold posShellLp; rw [hi, freeScalarW2, show (schwartzToFreeTestFn hm f).fn = f from rfl, ← integral_re hint_w2]
      exact integral_congr_ae (ae_of_all _ fun q => by simp [Complex.sq_norm, Complex.normSq_apply])
    rw [hnorm]
    have hne0 : 0 < ‖fourierOnShell hm f 0‖ ^ 2 := pow_pos (lt_of_lt_of_le hre0_pos (Complex.re_le_norm _)) 2
    obtain ⟨δ, hδ, hδ_pos⟩ := Metric.continuousAt_iff.mp ((hcont_f.norm.pow 2).continuousAt (x := (0 : Fin 3 → ℝ)))
      (‖fourierOnShell hm f 0‖ ^ 2 / 2) (by positivity)
    have hball_pos : (0 : ℝ≥0∞) < onShellMeasure m (Metric.ball (0 : Fin 3 → ℝ) δ) := by
      rw [onShellMeasure, lorentzInvMeasure, withDensity_apply _ measurableSet_ball]
      refine (setLIntegral_pos_iff (continuous_invEnergyDensity hm).measurable.ennreal_ofReal).mpr ?_
      have hsupp_eq : Function.support (fun x : Fin 3 → ℝ => ENNReal.ofReal (invEnergyDensity m x)) = Set.univ :=
        Set.eq_univ_of_forall fun q => (ENNReal.ofReal_pos.mpr (invEnergyDensity_pos hm q)).ne'
      rw [hsupp_eq, Set.univ_inter]; exact Metric.measure_ball_pos volume 0 hδ
    have hint_sq : Integrable (fun q : Fin 3 → ℝ => ‖fourierOnShell hm f q‖ ^ 2) (onShellMeasure m) :=
      (memLp_fourierOnShell_schwartz hm f).norm.integrable_sq
    refine lt_of_le_of_ne (integral_nonneg fun _ => sq_nonneg _) fun h0 => ?_
    have hzero_set : onShellMeasure m {q : Fin 3 → ℝ | ¬ ‖fourierOnShell hm f q‖ ^ 2 = 0} = 0 :=
      ae_iff.mp ((integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hint_sq).mp h0.symm)
    have hsub : Metric.ball (0 : Fin 3 → ℝ) δ ⊆ {q : Fin 3 → ℝ | ¬ ‖fourierOnShell hm f q‖ ^ 2 = 0} := by
      intro q hq hq0
      have hlt : |‖fourierOnShell hm f q‖ ^ 2 - ‖fourierOnShell hm f 0‖ ^ 2| < ‖fourierOnShell hm f 0‖ ^ 2 / 2 := by
        simpa [Real.dist_eq] using hδ_pos hq
      rw [hq0, zero_sub, abs_neg, abs_of_pos hne0] at hlt; linarith
    exact hball_pos.ne' (measure_mono_null hsub hzero_set)
  nlinarith [norm_nonneg (posShellLp hm (schwartzToFreeTestFn hm f))]

private lemma freeScalarDomainOp_vac_nontrivial {m : ℝ} (hm : 0 < m) :
    ∃ f₀ : TestFn4D,
      0 < ‖(freeScalarDomainOp hm f₀ ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)‖ := by
  obtain ⟨f₀, hnn, hf0, hsupp⟩ := exists_bump_testFn hm
  refine ⟨f₀, ?_⟩
  have hval : (freeScalarDomainOp hm f₀ ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m) =
      fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm f₀) (bosonVac m)) :=
    congr_arg (fun Φ => fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm f₀) Φ)) (fockDomEquiv_symm_vac m)
  have hsq : ‖fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm f₀) (bosonVac m))‖ ^ 2 =
      ‖posShellLp hm (schwartzToFreeTestFn hm f₀)‖ ^ 2 := by
    have hi1 : ⟪fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm f₀) (bosonVac m)),
        fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm f₀) (bosonVac m))⟫_ℂ =
        ⟪posShellLp hm (schwartzToFreeTestFn hm f₀), posShellLp hm (schwartzToFreeTestFn hm f₀)⟫_ℂ := by
      unfold posShellLp; rw [fockDomEmbed_inner, freeScalarField_w2_sesq, inner_shellLp_eq_freeScalarW2]
    have hre := congr_arg Complex.re hi1
    simpa only [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] using hre
  rw [hval]
  have hpos := posShellLp_norm_pos_of_bump hm hnn hf0 hsupp
  nlinarith [norm_nonneg (fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm f₀) (bosonVac m)))]

/-- **Strict Non-Triviality:** there exists a Schwartz test function `f₀ : TestFn4D` with `0 < ‖φ(f₀) Ω‖`. -/
theorem freeScalarWightmanField_nontrivial {m : ℝ} (hm : 0 < m) :
    ∃ f₀ : TestFn4D,
      0 < ‖((freeScalarWightmanField hm).field 0 f₀ ⟨(freeScalarWightmanField hm).Ω,
        (freeScalarWightmanField hm).Ω_mem_domain⟩ : BosonicFockHilbert m)‖ :=
  freeScalarDomainOp_vac_nontrivial hm

private lemma freeScalarField_not_spacelike_anticomm {m : ℝ} (hm : 0 < m) :
    ∃ f₀ g₀ : TestFn4D, SpacelikeSeparated f₀ g₀ ∧
      freeScalarField hm (schwartzToFreeTestFn hm f₀) (freeScalarField hm (schwartzToFreeTestFn hm g₀) (bosonVac m)) +
        freeScalarField hm (schwartzToFreeTestFn hm g₀) (freeScalarField hm (schwartzToFreeTestFn hm f₀) (bosonVac m)) ≠ 0 := by
  obtain ⟨f₀, hnn, hf0, hsupp⟩ := exists_bump_testFn hm
  let g₀ : TestFn4D := poincareTestAct (poincareTrans ![0, 1, 0, 0]) f₀
  have hsep : SpacelikeSeparated f₀ g₀ := fun x y hx hy => by
    have hfx : ‖x‖ < min (1 / (8 * m)) (1 / 4) := by simpa [Metric.mem_ball, dist_zero_right] using hsupp x hx
    have hgy : ‖y - ![0, 1, 0, 0]‖ < min (1 / (8 * m)) (1 / 4) := by
      have hb := hsupp (y - ![0, 1, 0, 0]) (by simpa [g₀, poincareTestAct_apply, poincareTrans, sl2Act_one] using hy)
      simpa [Metric.mem_ball, dist_zero_right] using hb
    have hrx : ‖x‖ < 1 / 4 := lt_of_lt_of_le hfx (min_le_right _ _)
    have hry : ‖y - ![0, 1, 0, 0]‖ < 1 / 4 := lt_of_lt_of_le hgy (min_le_right _ _)
    have hxμ (μ : Fin 4) : |x μ| < 1 / 4 := by
      have h := norm_le_pi_norm x μ; rw [Real.norm_eq_abs] at h; exact h.trans_lt hrx
    have hyμ (μ : Fin 4) : |y μ - (![0, 1, 0, 0] : Momentum) μ| < 1 / 4 := by
      have h := norm_le_pi_norm (y - ![0, 1, 0, 0]) μ; rw [Pi.sub_apply, Real.norm_eq_abs] at h; exact h.trans_lt hry
    have h0 : |x 0 - y 0| < 1 / 2 := by
      have hx0 := hxμ 0; have hy0 := hyμ 0
      simp only [Matrix.cons_val_zero, sub_zero] at hy0; rw [abs_lt] at hx0 hy0 ⊢; constructor <;> linarith
    have h1 : 1 / 2 < y 1 - x 1 := by
      have hx1 := hxμ 1; have hy1 := hyμ 1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero] at hy1; rw [abs_lt] at hx1 hy1; linarith
    change minkNormSq (x - y) < 0; rw [minkNormSq_eq]; simp only [Pi.sub_apply]
    have h0sq : (x 0 - y 0) ^ 2 < 1 / 4 := by rw [← sq_abs (x 0 - y 0)]; nlinarith [abs_nonneg (x 0 - y 0), h0]
    have h1sq : 1 / 4 < (x 1 - y 1) ^ 2 := by nlinarith [h1]
    nlinarith [sq_nonneg (x 2 - y 2), sq_nonneg (x 3 - y 3)]
  refine ⟨f₀, g₀, hsep, fun hdom0 => ?_⟩
  set ψ := posShellLp hm (schwartzToFreeTestFn hm f₀); set χ := posShellLp hm (schwartzToFreeTestFn hm g₀)
  have h2_zero : bosonCreate m ψ (bosonCreate m χ (bosonVac m)) = 0 := by
    have hcc : bosonCreate m χ (bosonCreate m ψ (bosonVac m)) = bosonCreate m ψ (bosonCreate m χ (bosonVac m)) := by
      simpa [statSign] using createOp_createOp_relation (onShellMeasure m) true χ ψ (bosonVac m)
    have hcreate2 (u v : Lp ℂ 2 (onShellMeasure m)) :
        bosonCreate m u (bosonCreate m v (bosonVac m)) =
          DFinsupp.single 2 (createSector (onShellMeasure m) true u (createSector (onShellMeasure m) true v (vacSector (onShellMeasure m) true))) := by
      simp [bosonVac, fockVac, createOp_single]
    have hann2 (u v : Lp ℂ 2 (onShellMeasure m)) : (bosonAnnihil m u (bosonCreate m v (bosonVac m))) 2 = 0 := by
      simp only [bosonVac, fockVac, createOp_single, annihilOp_single_succ]; exact DFinsupp.single_eq_of_ne (by decide)
    have hsec2 := congr_arg (fun Φ : BosonicFockDom m => Φ 2) hdom0
    simp only [freeScalarField, LinearMap.add_apply, annihilOp_vac, zero_add,
      DFinsupp.add_apply, DFinsupp.zero_apply, hann2] at hsec2
    change (bosonCreate m ψ (bosonCreate m χ (bosonVac m))) 2 + (bosonCreate m χ (bosonCreate m ψ (bosonVac m))) 2 = 0 at hsec2
    rw [hcc] at hsec2
    have hc2 : (bosonCreate m ψ (bosonCreate m χ (bosonVac m))) 2 = 0 :=
      (smul_eq_zero.mp (show (2 : ℂ) • (bosonCreate m ψ (bosonCreate m χ (bosonVac m))) 2 = 0 by rw [two_smul]; exact hsec2)).resolve_left two_ne_zero
    rw [hcreate2] at hc2 ⊢; rw [DFinsupp.single_eq_same] at hc2; rw [hc2, DFinsupp.single_zero]
  have hnorm2 : fockInner (onShellMeasure m) (bosonCreate m ψ (bosonCreate m χ (bosonVac m)))
      (bosonCreate m ψ (bosonCreate m χ (bosonVac m))) = ((‖⟪ψ, χ⟫_ℂ‖ ^ 2 + ‖ψ‖ ^ 2 * ‖χ‖ ^ 2 : ℝ) : ℂ) := by
    rw [fockInner_createOp_left]
    have hccr1 : bosonAnnihil m ψ (bosonCreate m ψ (bosonCreate m χ (bosonVac m))) =
        bosonCreate m ψ (bosonAnnihil m ψ (bosonCreate m χ (bosonVac m))) + ⟪ψ, ψ⟫_ℂ • bosonCreate m χ (bosonVac m) :=
      eq_add_of_sub_eq' (boson_ccr m ψ ψ (bosonCreate m χ (bosonVac m)))
    have hccr2 : bosonAnnihil m ψ (bosonCreate m χ (bosonVac m)) = ⟪ψ, χ⟫_ℂ • bosonVac m := by
      have h := boson_ccr m ψ χ (bosonVac m); rw [annihilOp_vac, map_zero, sub_zero] at h; exact h
    rw [hccr1, hccr2, map_smul, fockInner_add_right, fockInner_smul_right, fockInner_smul_right,
      fockInner_create_vac_create_vac, fockInner_create_vac_create_vac]
    have h1 : ⟪ψ, χ⟫_ℂ * ⟪χ, ψ⟫_ℂ = ((‖⟪ψ, χ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm χ ψ, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : ⟪ψ, ψ⟫_ℂ * ⟪χ, χ⟫_ℂ = ((‖ψ‖ ^ 2 * ‖χ‖ ^ 2 : ℝ) : ℂ) := by rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]; push_cast; rfl
    rw [h1, h2]; push_cast; ring
  rw [h2_zero, fockInner_zero_left] at hnorm2
  have hre : ‖⟪ψ, χ⟫_ℂ‖ ^ 2 + ‖ψ‖ ^ 2 * ‖χ‖ ^ 2 = 0 := by exact_mod_cast hnorm2.symm
  have hψ_pos : 0 < ‖ψ‖ := posShellLp_norm_pos_of_bump hm hnn hf0 hsupp
  have hχ_eq : ‖χ‖ = ‖ψ‖ := by
    have h : χ = scalarOneParticleUnitary hm (poincareTrans ![0, 1, 0, 0]) ψ :=
      (scalarOneParticleUnitary_posShellLp hm (poincareTrans ![0, 1, 0, 0]) f₀).symm
    rw [h, (scalarOneParticleUnitary hm _).norm_map]
  nlinarith [sq_nonneg ‖⟪ψ, χ⟫_ℂ‖, mul_pos (sq_pos_of_pos hψ_pos) (sq_pos_of_pos (hχ_eq ▸ hψ_pos))]

private lemma freeScalarDomainOp_not_spacelike_anticomm {m : ℝ} (hm : 0 < m) :
    ¬ (∀ f g : TestFn4D, SpacelikeSeparated f g → ∀ ψ : bosonicFockDomain m,
      freeScalarDomainOp hm f (freeScalarDomainOp hm g ψ) +
        freeScalarDomainOp hm g (freeScalarDomainOp hm f ψ) = 0) := by
  intro hanti
  obtain ⟨f₀, g₀, hsep, hne⟩ := freeScalarField_not_spacelike_anticomm hm
  have hvac_eq := hanti f₀ g₀ hsep ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩
  have h1 := (freeScalarDomainOp_comp hm f₀ g₀ ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩).trans
    (congr_arg (fun Φ => fockDomEquiv m (freeScalarField hm (schwartzToFreeTestFn hm f₀) (freeScalarField hm (schwartzToFreeTestFn hm g₀) Φ))) (fockDomEquiv_symm_vac m))
  have h2 := (freeScalarDomainOp_comp hm g₀ f₀ ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩).trans
    (congr_arg (fun Φ => fockDomEquiv m (freeScalarField hm (schwartzToFreeTestFn hm g₀) (freeScalarField hm (schwartzToFreeTestFn hm f₀) Φ))) (fockDomEquiv_symm_vac m))
  exact hne (fockDomEquiv_inj m ((((congr_arg₂ (· + ·) h1 h2).trans (fockDomEquiv_add m _ _).symm).symm.trans hvac_eq).trans (fockDomEquiv_zero m).symm))

/-- **Spin–Statistics Failure of Operator Anticommutation:** `freeScalarWightmanField hm`
strictly violates `OpSpacelikeAnticomm`. -/
theorem freeScalarWightmanField_not_opSpacelikeAnticomm {m : ℝ} (hm : 0 < m) :
    ¬ OpSpacelikeAnticomm (freeScalarWightmanField hm) :=
  fun hanti => freeScalarDomainOp_not_spacelike_anticomm hm fun f g hsep ψ => hanti 0 0 f g hsep ψ

/-- **Spin–Statistics Failure of 2-Point Anticommutation** (via `spin_statistics_4d_boson_anticomm_vanishes`). -/
theorem freeScalarWightmanField_not_twoPoint_anticomm {m : ℝ} (hm : 0 < m) :
    ¬ SatisfiesSpacelikeAnticomm (freeScalarWightmanField hm).twoPoint := by
  intro ha
  obtain ⟨f₀, hpos⟩ := freeScalarWightmanField_nontrivial hm
  have h0 := (spin_statistics_4d_boson_anticomm_vanishes (freeScalarWightmanField hm) ⟨0, rfl⟩ ha 0 f₀).1
  rw [h0, ZeroMemClass.coe_zero, norm_zero] at hpos; exact lt_irrefl 0 hpos

/-- **4D Free Massive Scalar `WightmanField4D` Master Theorem:**
Bundles completeness, infinite-dimensionality, `WightmanField4D`, SNAG spectral condition,
invariant unit vacuum with orthogonal 1-particle state, `OpSpacelikeComm`, `SatisfiesSpacelikeComm`,
strict non-triviality `0 < ‖φ(f₀) Ω‖`, and failure of both operator and 2-point anticommutation. -/
theorem free_scalar_wightman_instance_4d_master {m : ℝ} (hm : 0 < m) :
    CompleteSpace (BosonicFockHilbert m) ∧ ¬ FiniteDimensional ℂ (BosonicFockHilbert m) ∧
    ∃ F : WightmanField4D scalarSpinorRep (BosonicFockHilbert m),
      (snagCovariantMomentumPVM F.U F.U_trans_cont).E ClosedForwardCone = 1 ∧
      (‖F.Ω‖ = 1 ∧ ∀ g : PoincareCover, F.U g F.Ω = F.Ω) ∧
      (∃ ψ : BosonicFockHilbert m, ⟪F.Ω, ψ⟫_ℂ = 0 ∧ ‖ψ‖ = 1) ∧
      OpSpacelikeComm F ∧ SatisfiesSpacelikeComm F.twoPoint ∧
      (∃ f₀ : TestFn4D, 0 < ‖(F.field 0 f₀ ⟨F.Ω, F.Ω_mem_domain⟩ : BosonicFockHilbert m)‖) ∧
      ¬ OpSpacelikeAnticomm F ∧ ¬ SatisfiesSpacelikeAnticomm F.twoPoint :=
  ⟨bosonicFockHilbert_complete m, bosonicFockHilbert_infiniteDimensional hm, freeScalarWightmanField hm,
   bosonicFockPoincareRep_spectral_condition hm, ⟨bosonicFockVac_norm m, bosonicFockVac_inv hm⟩,
   exists_unit_orth_to_bosonicFockVac hm, freeScalarWightmanField_opSpacelikeComm hm,
   freeScalarKallenLehmannTwoPoint_comm hm, freeScalarWightmanField_nontrivial hm,
   freeScalarWightmanField_not_opSpacelikeAnticomm hm, freeScalarWightmanField_not_twoPoint_anticomm hm⟩

end
end EverythingIsALie.Spacetime.Wightman
