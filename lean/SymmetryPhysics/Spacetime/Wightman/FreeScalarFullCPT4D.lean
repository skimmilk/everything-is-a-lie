/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.FreeScalarRealSpectral4D
import SymmetryPhysics.Spacetime.Wightman.DynamicalCPT4D

/-!
# Antiunitary CPT Operator `Θ` and All-`n` Vacuum CPT on the Full Local 4D Free Massive Scalar Field

Constructs the antiunitary CPT involution `freeScalarCPT hm : BosonicFockHilbert m ≃ₗᵢ⋆[ℂ] BosonicFockHilbert m`
directly on the full infinite-dimensional bosonic Fock space of the local 4D free massive
Klein–Gordon scalar field (`freeScalarWightmanField hm`, `m > 0`) and proves:

1. **Second-Quantized Antiunitary Involution (`lpConj`, `sectorConj`, `freeScalarCPT`):**
   Pointwise complex conjugation on `L²(H_m⁺)` lifts sectorwise to `SectorLp (onShellMeasure m) true n`
   and componentwise to `BosonicFockHilbert m`, preserving the vacuum `bosonicFockVac m` and the
   dense finite-particle domain `bosonicFockDomain m`.
2. **Exact Poincaré CPT Covariance (`freeScalarCPT_poincare_covariant`):**
   `Θ (U ⟨A, a⟩ ψ) = U ⟨A, -a⟩ (Θ ψ)` for all `a : Momentum`, `A : SL2C`, and `ψ : BosonicFockHilbert m`.
3. **Full Domain-Wide Field Operator CPT Law (`freeScalarCPT_field`):**
   `Θ (φ(f) ψ) = φ†(cptTestFn f) (Θ ψ)` for every `f : TestFn4D` and `ψ : bosonicFockDomain m`.
4. **All-`n` Vacuum Expectation CPT Corollaries & Master Witness (`freeScalarWightmanField_full_local_cpt_witness`):**
   Derives all-`n` vacuum expectation CPT identities directly from `Θ` (general complex `reflectTestFn`
   reversal, direct `cptTestFn` conjugate form, and verbatim `cptTestFn` reversal for real test
   functions) and bundles them with infinite-dimensionality, `OpSpacelikeComm`, `RealOpSpacelikeComm`,
   the SNAG forward-cone spectral condition, and strict non-triviality `0 < ‖φ(f₀) Ω‖`.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Pointwise Complex Conjugation on `L²`, Bosonic Sectors, and Fock Space -/

/-- Pointwise complex conjugation as an antiunitary isometric equivalence on `Lp ℂ 2 μ`. -/
def lpConj {X : Type*} [MeasurableSpace X] (μ : Measure X) : Lp ℂ 2 μ ≃ₗᵢ⋆[ℂ] Lp ℂ 2 μ := by
  have hinv (f : Lp ℂ 2 μ) : ((Lp.memLp (((Lp.memLp f).star).toLp _)).star).toLp _ = f := Lp.ext (by
    filter_upwards [((Lp.memLp (((Lp.memLp f).star).toLp _)).star).coeFn_toLp, ((Lp.memLp f).star).coeFn_toLp] with x h1 h2
    change (((Lp.memLp (((Lp.memLp f).star).toLp _)).star).toLp _) x = f x
    rw [h1]; dsimp only [Pi.star_apply]; rw [h2]; dsimp only [Pi.star_apply]; exact star_star (f x))
  exact
    { toFun := fun f => ((Lp.memLp f).star).toLp _
      invFun := fun f => ((Lp.memLp f).star).toLp _
      map_add' := fun f g => Lp.ext (by
        filter_upwards [((Lp.memLp (f + g)).star).coeFn_toLp,
          Lp.coeFn_add (((Lp.memLp f).star).toLp _) (((Lp.memLp g).star).toLp _),
          ((Lp.memLp f).star).coeFn_toLp, ((Lp.memLp g).star).coeFn_toLp, Lp.coeFn_add f g] with x h12 ha h1 h2 hfg
        change (((Lp.memLp (f + g)).star).toLp _) x = ((((Lp.memLp f).star).toLp _) + (((Lp.memLp g).star).toLp _)) x
        rw [h12, ha, Pi.add_apply, h1, h2]; dsimp only [Pi.star_apply]; rw [hfg, Pi.add_apply, star_add])
      map_smul' := fun c f => Lp.ext (by
        filter_upwards [((Lp.memLp (c • f)).star).coeFn_toLp,
          Lp.coeFn_smul ((starRingEnd ℂ) c) (((Lp.memLp f).star).toLp _),
          ((Lp.memLp f).star).coeFn_toLp, Lp.coeFn_smul c f] with x h1 hs h2 hcf
        change (((Lp.memLp (c • f)).star).toLp _) x = ((starRingEnd ℂ) c • (((Lp.memLp f).star).toLp _)) x
        rw [h1, hs, Pi.smul_apply, h2]; dsimp only [Pi.star_apply]
        rw [hcf, Pi.smul_apply, smul_eq_mul, smul_eq_mul, Complex.star_def, map_mul])
      left_inv := hinv
      right_inv := hinv
      norm_map' := fun f => by
        change ‖((Lp.memLp f).star).toLp _‖ = ‖f‖; rw [Lp.norm_toLp, Lp.norm_def]
        exact congr_arg ENNReal.toReal (eLpNorm_congr_norm_ae (ae_of_all _ fun x => by simp [Pi.star_apply])) }

lemma lpConj_coeFn {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : Lp ℂ 2 μ) :
    (lpConj μ f : X → ℂ) =ᵐ[μ] fun x => star (f x) := ((Lp.memLp f).star).coeFn_toLp
lemma lpConj_involutive {X : Type*} [MeasurableSpace X] (μ : Measure X) (f : Lp ℂ 2 μ) :
    lpConj μ (lpConj μ f) = f := (lpConj μ).left_inv f

private lemma lpConj_preserves_sector {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {n : ℕ} (f : SectorLp μ true n) : lpConj (prodMeasure μ n) f.1 ∈ SectorLp μ true n := fun σ => Lp.ext (by
  filter_upwards [permComp_coeFn μ σ (lpConj (prodMeasure μ n) f.1),
    (measurePreserving_perm μ σ).quasiMeasurePreserving.ae_eq_comp (lpConj_coeFn (prodMeasure μ n) f.1),
    Lp.coeFn_smul (permSign true σ) (lpConj (prodMeasure μ n) f.1),
    lpConj_coeFn (prodMeasure μ n) f.1, Lp.ext_iff.mp (f.2 σ), permComp_coeFn μ σ f.1,
    Lp.coeFn_smul (permSign true σ) f.1] with x h1 h2 h3 h4 h5 h6 h7
  simp only [Function.comp_apply, permEquiv_apply] at h2
  rw [h1, h2, h3, Pi.smul_apply, h4, ← h6, h5, h7, Pi.smul_apply]; simp [permSign])

/-- Sectorwise antiunitary CPT involution on symmetric `n`-particle `L²` wavefunctions. -/
def sectorConj {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] (n : ℕ) :
    SectorLp μ true n ≃ₗᵢ⋆[ℂ] SectorLp μ true n where
  toFun f := ⟨lpConj (prodMeasure μ n) f.1, lpConj_preserves_sector μ f⟩
  invFun f := ⟨lpConj (prodMeasure μ n) f.1, lpConj_preserves_sector μ f⟩
  map_add' f g := Subtype.ext (map_add (lpConj (prodMeasure μ n)) f.1 g.1)
  map_smul' c f := Subtype.ext (map_smulₛₗ (lpConj (prodMeasure μ n)) c f.1)
  left_inv f := Subtype.ext (lpConj_involutive (prodMeasure μ n) f.1)
  right_inv f := Subtype.ext (lpConj_involutive (prodMeasure μ n) f.1)
  norm_map' f := (lpConj (prodMeasure μ n)).norm_map f.1

@[simp] lemma sectorConj_val {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (n : ℕ) (f : SectorLp μ true n) : (sectorConj μ n f).1 = lpConj (prodMeasure μ n) f.1 := rfl
lemma sectorConj_involutive {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (n : ℕ) (f : SectorLp μ true n) : sectorConj μ n (sectorConj μ n f) = f := (sectorConj μ n).left_inv f

lemma sectorConj_vac {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] :
    sectorConj μ 0 (vacSector μ true) = vacSector μ true := by
  apply Subtype.ext; apply Lp.ext
  have hmem : MemLp (fun _ : Fin 0 → X => (1 : ℂ)) 2 (prodMeasure μ 0) := memLp_const (1 : ℂ)
  filter_upwards [lpConj_coeFn (prodMeasure μ 0) (vacSector μ true).1, hmem.coeFn_toLp] with x h1 h2
  change lpConj (prodMeasure μ 0) (vacSector μ true).1 x = (vacSector μ true).1 x
  rw [h1]; change star (hmem.toLp _ x) = hmem.toLp _ x; rw [h2]; simp

/-- Second-quantized antilinear CPT involution on the algebraic finite-particle domain `BosonicFockDom m`. -/
def fockDomCPT (m : ℝ) : BosonicFockDom m →ₛₗ[starRingEnd ℂ] BosonicFockDom m where
  toFun Φ := DFinsupp.mapRange (fun n => sectorConj (onShellMeasure m) n) (fun _ => map_zero _) Φ
  map_add' Φ Ψ := DFinsupp.ext fun n => by simp only [DFinsupp.mapRange_apply, DFinsupp.add_apply, map_add]
  map_smul' c Φ := DFinsupp.ext fun n => by simp only [DFinsupp.mapRange_apply, DFinsupp.smul_apply, map_smulₛₗ]

@[simp] lemma fockDomCPT_apply (m : ℝ) (Φ : BosonicFockDom m) (n : ℕ) :
    fockDomCPT m Φ n = sectorConj (onShellMeasure m) n (Φ n) :=
  DFinsupp.mapRange_apply (fun n => sectorConj (onShellMeasure m) n) (fun _ => map_zero _) Φ n
lemma fockDomCPT_single (m : ℝ) {n : ℕ} (f : SectorLp (onShellMeasure m) true n) :
    fockDomCPT m (DFinsupp.single n f) = DFinsupp.single n (sectorConj (onShellMeasure m) n f) := by
  refine DFinsupp.ext fun k => ?_; rw [fockDomCPT_apply]
  by_cases hk : k = n
  · subst hk; simp
  · rw [DFinsupp.single_eq_of_ne hk, DFinsupp.single_eq_of_ne hk, map_zero]
lemma fockDomCPT_vac (m : ℝ) : fockDomCPT m (bosonVac m) = bosonVac m := by
  unfold bosonVac fockVac; rw [fockDomCPT_single, sectorConj_vac]
lemma fockDomCPT_involutive (m : ℝ) (Φ : BosonicFockDom m) : fockDomCPT m (fockDomCPT m Φ) = Φ :=
  DFinsupp.ext fun n => by simp only [fockDomCPT_apply, sectorConj_involutive]

private def freeScalarCPT_fun (m : ℝ) (Ψ : BosonicFockHilbert m) : BosonicFockHilbert m :=
  ⟨fun n => sectorConj (onShellMeasure m) n (Ψ n), memℓp_gen (by
    simpa only [(sectorConj (onShellMeasure m) _).norm_map] using
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp Ψ.2)⟩

/-- **Genuine Antiunitary CPT Involution `Θ` on the Full Bosonic Fock Space `BosonicFockHilbert m`.** -/
def freeScalarCPT {m : ℝ} (_hm : 0 < m) : BosonicFockHilbert m ≃ₗᵢ⋆[ℂ] BosonicFockHilbert m where
  toFun := freeScalarCPT_fun m
  invFun := freeScalarCPT_fun m
  map_add' Ψ Φ := lp.ext (funext fun n => map_add (sectorConj (onShellMeasure m) n) (Ψ n) (Φ n))
  map_smul' c Ψ := lp.ext (funext fun n => map_smulₛₗ (sectorConj (onShellMeasure m) n) c (Ψ n))
  left_inv Ψ := lp.ext (funext fun n => sectorConj_involutive (onShellMeasure m) n (Ψ n))
  right_inv Ψ := lp.ext (funext fun n => sectorConj_involutive (onShellMeasure m) n (Ψ n))
  norm_map' Ψ := by
    change ‖freeScalarCPT_fun m Ψ‖ = ‖Ψ‖
    have hsq : ‖freeScalarCPT_fun m Ψ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
      rw [bosonicFockHilbert_norm_sq_eq_tsum, bosonicFockHilbert_norm_sq_eq_tsum]
      exact tsum_congr fun n => by
        change ‖sectorConj (onShellMeasure m) n (Ψ n)‖ ^ 2 = ‖Ψ n‖ ^ 2
        rw [(sectorConj (onShellMeasure m) n).norm_map]
    nlinarith [norm_nonneg (freeScalarCPT_fun m Ψ), norm_nonneg Ψ]

@[simp] lemma freeScalarCPT_apply {m : ℝ} (hm : 0 < m) (Ψ : BosonicFockHilbert m) (n : ℕ) :
    freeScalarCPT hm Ψ n = sectorConj (onShellMeasure m) n (Ψ n) := rfl
theorem freeScalarCPT_involutive {m : ℝ} (hm : 0 < m) (ψ : BosonicFockHilbert m) :
    freeScalarCPT hm (freeScalarCPT hm ψ) = ψ := (freeScalarCPT hm).left_inv ψ
theorem freeScalarCPT_smul {m : ℝ} (hm : 0 < m) (c : ℂ) (ψ : BosonicFockHilbert m) :
    freeScalarCPT hm (c • ψ) = star c • freeScalarCPT hm ψ := map_smulₛₗ (freeScalarCPT hm) c ψ
theorem freeScalarCPT_add {m : ℝ} (hm : 0 < m) (ψ χ : BosonicFockHilbert m) :
    freeScalarCPT hm (ψ + χ) = freeScalarCPT hm ψ + freeScalarCPT hm χ := map_add (freeScalarCPT hm) ψ χ
theorem freeScalarCPT_inner {m : ℝ} (hm : 0 < m) (ψ χ : BosonicFockHilbert m) :
    ⟪freeScalarCPT hm ψ, freeScalarCPT hm χ⟫_ℂ = ⟪χ, ψ⟫_ℂ := antiunitary_inner (freeScalarCPT hm) ψ χ
theorem freeScalarCPT_norm {m : ℝ} (hm : 0 < m) (ψ : BosonicFockHilbert m) :
    ‖freeScalarCPT hm ψ‖ = ‖ψ‖ := (freeScalarCPT hm).norm_map ψ
lemma freeScalarCPT_fockDomEmbed {m : ℝ} (hm : 0 < m) (Φ : BosonicFockDom m) :
    freeScalarCPT hm (fockDomEmbed m Φ) = fockDomEmbed m (fockDomCPT m Φ) := lp.ext (funext fun _ => rfl)
theorem freeScalarCPT_vac {m : ℝ} (hm : 0 < m) :
    freeScalarCPT hm (bosonicFockVac m) = bosonicFockVac m := by
  change freeScalarCPT hm (fockDomEmbed m (bosonVac m)) = fockDomEmbed m (bosonVac m)
  rw [freeScalarCPT_fockDomEmbed, fockDomCPT_vac]
theorem freeScalarCPT_mem_domain {m : ℝ} (hm : 0 < m) {ψ : BosonicFockHilbert m}
    (hψ : ψ ∈ bosonicFockDomain m) : freeScalarCPT hm ψ ∈ bosonicFockDomain m := by
  rcases hψ with ⟨Φ, rfl⟩; exact ⟨fockDomCPT m Φ, (freeScalarCPT_fockDomEmbed hm Φ).symm⟩

/-! ### Section 2: Exact Poincaré CPT Covariance on `BosonicFockHilbert m` -/

private lemma star_fockPhase {m : ℝ} (hm : 0 < m) {n : ℕ} (a : Momentum) (q : Fin n → (Fin 3 → ℝ)) :
    star (fockPhase hm a q) = fockPhase hm (-a) q := by
  unfold fockPhase; rw [Complex.star_def, ← Complex.exp_conj]; congr 1
  rw [map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hneg : minkDot (-a) (totalFourMom hm q) = -minkDot a (totalFourMom hm q) := by simp [minkDot]; ring
  rw [hneg]; push_cast; ring

private lemma lpConj_fockLpUnitary {m : ℝ} (hm : 0 < m) (n : ℕ) (a : Momentum) (A : SL2C)
    (f : Lp ℂ 2 (prodMeasure (onShellMeasure m) n)) :
    lpConj (prodMeasure (onShellMeasure m) n) (fockLpUnitary hm n ⟨A, a⟩ f) =
      fockLpUnitary hm n ⟨A, -a⟩ (lpConj (prodMeasure (onShellMeasure m) n) f) := by
  apply Lp.ext
  filter_upwards [lpConj_coeFn (prodMeasure (onShellMeasure m) n) (fockLpUnitary hm n ⟨A, a⟩ f),
    fockLpUnitary_coeFn hm n ⟨A, a⟩ f,
    fockLpUnitary_coeFn hm n ⟨A, -a⟩ (lpConj (prodMeasure (onShellMeasure m) n) f),
    (measurePreserving_boostSpatialPi hm n A⁻¹).quasiMeasurePreserving.ae_eq_comp
      (lpConj_coeFn (prodMeasure (onShellMeasure m) n) f)] with q h1 h2 h3 h4
  simp only [Function.comp_apply] at h4
  rw [h1, h2, h3, h4, Complex.star_def, map_mul, ← Complex.star_def, star_fockPhase hm a q]

private lemma sectorConj_fockSectorUnitary {m : ℝ} (hm : 0 < m) (n : ℕ) (a : Momentum) (A : SL2C)
    (f : SectorLp (onShellMeasure m) true n) :
    sectorConj (onShellMeasure m) n (fockSectorUnitary hm n ⟨A, a⟩ f) =
      fockSectorUnitary hm n ⟨A, -a⟩ (sectorConj (onShellMeasure m) n f) :=
  Subtype.ext (lpConj_fockLpUnitary hm n a A f.1)

/-- **Exact Poincaré CPT Covariance on `BosonicFockHilbert m`:**
`Θ (U ⟨A, a⟩ ψ) = U ⟨A, -a⟩ (Θ ψ)` for all `a : Momentum`, `A : SL2C`, and `ψ : BosonicFockHilbert m`. -/
theorem freeScalarCPT_poincare_covariant {m : ℝ} (hm : 0 < m) (a : Momentum) (A : SL2C)
    (ψ : BosonicFockHilbert m) :
    freeScalarCPT hm (bosonicFockPoincareRep hm ⟨A, a⟩ ψ) =
      bosonicFockPoincareRep hm ⟨A, -a⟩ (freeScalarCPT hm ψ) :=
  lp.ext (funext fun n => sectorConj_fockSectorUnitary hm n a A (ψ n))

theorem freeScalarCPT_poincare_covariant' {m : ℝ} (hm : 0 < m) (g : PoincareCover)
    (ψ : BosonicFockHilbert m) :
    freeScalarCPT hm ((freeScalarWightmanField hm).U g ψ) =
      (freeScalarWightmanField hm).U ⟨g.rot, -g.trans⟩ (freeScalarCPT hm ψ) := by
  rcases g with ⟨A, a⟩; exact freeScalarCPT_poincare_covariant hm a A ψ

/-! ### Section 3: Full Local Field Operator CPT Law on `bosonicFockDomain m` -/

private lemma fourier4D_cptTestFn (f : TestFn4D) (p : Momentum) :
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
  congr 2
  have hneg : minkDot p (-x) = -minkDot p x := by simp [minkDot]; ring
  rw [hneg]; push_cast; ring

private lemma lpConj_posShellLp {m : ℝ} (hm : 0 < m) (f : TestFn4D) :
    lpConj (onShellMeasure m) (posShellLp hm (schwartzToFreeTestFn hm f)) =
      posShellLp hm (schwartzToFreeTestFn hm (cptTestFn f)) := by
  apply Lp.ext
  filter_upwards [lpConj_coeFn (onShellMeasure m) (posShellLp hm (schwartzToFreeTestFn hm f)),
    (schwartzToFreeTestFn hm f).mem_pos.coeFn_toLp,
    (schwartzToFreeTestFn hm (cptTestFn f)).mem_pos.coeFn_toLp] with q h1 h2 h3
  rw [h1]; unfold posShellLp; rw [h2, h3]; exact (fourier4D_cptTestFn f (onShellFourMom hm q)).symm

private lemma conjTestFn_cptTestFn_comm (f : TestFn4D) : conjTestFn (cptTestFn f) = cptTestFn (conjTestFn f) := by
  ext x; simp [conjTestFn_apply, cptTestFn_apply]

private lemma lpConj_negShellLp {m : ℝ} (hm : 0 < m) (f : TestFn4D) :
    lpConj (onShellMeasure m) (negShellLp hm (schwartzToFreeTestFn hm f)) =
      negShellLp hm (schwartzToFreeTestFn hm (cptTestFn f)) := by
  change lpConj (onShellMeasure m) (posShellLp hm (schwartzToFreeTestFn hm (conjTestFn f))) =
    posShellLp hm (schwartzToFreeTestFn hm (conjTestFn (cptTestFn f)))
  rw [conjTestFn_cptTestFn_comm]; exact lpConj_posShellLp hm (conjTestFn f)

private lemma createRaw_memLp_cpt {m : ℝ} {n : ℕ}
    (ψ : Lp ℂ 2 (onShellMeasure m)) (f : Lp ℂ 2 (prodMeasure (onShellMeasure m) n)) :
    MemLp (createRaw (onShellMeasure m) true ψ f) 2 (prodMeasure (onShellMeasure m) (n + 1)) := by
  have hterm (k : Fin (n + 1)) :
      MemLp (fun q : Fin (n + 1) → (Fin 3 → ℝ) => statSign true ^ k.val * ψ (q k) * f (q ∘ k.succAbove))
        2 (prodMeasure (onShellMeasure m) (n + 1)) := by
    have hprod : MemLp (fun p : (Fin 3 → ℝ) × (Fin n → (Fin 3 → ℝ)) => ψ p.1 * f p.2) 2
        ((onShellMeasure m).prod (prodMeasure (onShellMeasure m) n)) :=
      (memLp_two_iff_integrable_sq_norm ((Lp.aestronglyMeasurable ψ).comp_fst.mul
        (Lp.aestronglyMeasurable f).comp_snd)).mpr
        (((Lp.memLp ψ).norm.integrable_sq.mul_prod (Lp.memLp f).norm.integrable_sq).congr
          (ae_of_all _ fun p => by simp only [Pi.mul_apply, norm_mul, mul_pow]))
    exact (hprod.comp_measurePreserving (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) => onShellMeasure m) k)).ae_eq
      (ae_of_all _ fun q => by change ψ (q k) * f (q ∘ k.succAbove) = _; simp [statSign])
  unfold createRaw; exact (memLp_finsetSum Finset.univ fun k _ => hterm k).const_mul _

private lemma qmp_eval_cpt (m : ℝ) {n : ℕ} (k : Fin (n + 1)) :
    Measure.QuasiMeasurePreserving (fun q : Fin (n + 1) → (Fin 3 → ℝ) => q k)
      (prodMeasure (onShellMeasure m) (n + 1)) (onShellMeasure m) :=
  (Measure.quasiMeasurePreserving_fst (μ := onShellMeasure m) (ν := prodMeasure (onShellMeasure m) n)).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => onShellMeasure m) k).quasiMeasurePreserving

private lemma qmp_succAbove_cpt (m : ℝ) {n : ℕ} (k : Fin (n + 1)) :
    Measure.QuasiMeasurePreserving (fun q : Fin (n + 1) → (Fin 3 → ℝ) => q ∘ k.succAbove)
      (prodMeasure (onShellMeasure m) (n + 1)) (prodMeasure (onShellMeasure m) n) :=
  (Measure.quasiMeasurePreserving_snd (μ := onShellMeasure m) (ν := prodMeasure (onShellMeasure m) n)).comp
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => onShellMeasure m) k).quasiMeasurePreserving

private lemma sectorConj_createSector (m : ℝ) {n : ℕ}
    (ψ : Lp ℂ 2 (onShellMeasure m)) (f : SectorLp (onShellMeasure m) true n) :
    sectorConj (onShellMeasure m) (n + 1) (createSector (onShellMeasure m) true ψ f) =
      createSector (onShellMeasure m) true (lpConj (onShellMeasure m) ψ) (sectorConj (onShellMeasure m) n f) := by
  apply Subtype.ext; apply Lp.ext
  filter_upwards [lpConj_coeFn (prodMeasure (onShellMeasure m) (n + 1))
      (createSector (onShellMeasure m) true ψ f).1,
    (createRaw_memLp_cpt ψ f.1).coeFn_toLp,
    (createRaw_memLp_cpt (lpConj (onShellMeasure m) ψ) (sectorConj (onShellMeasure m) n f).1).coeFn_toLp,
    ae_all_iff.mpr fun k : Fin (n + 1) => (qmp_eval_cpt m k).ae_eq_comp (lpConj_coeFn (onShellMeasure m) ψ),
    ae_all_iff.mpr fun k : Fin (n + 1) => (qmp_succAbove_cpt m k).ae_eq_comp
      (lpConj_coeFn (prodMeasure (onShellMeasure m) n) f.1)] with q h1 h2 h3 hψ hf
  change lpConj (prodMeasure (onShellMeasure m) (n + 1)) (createSector (onShellMeasure m) true ψ f).1 q =
    (createSector (onShellMeasure m) true (lpConj (onShellMeasure m) ψ) (sectorConj (onShellMeasure m) n f)).1 q
  rw [h1]
  have h2' : (createSector (onShellMeasure m) true ψ f).1 q = createRaw (onShellMeasure m) true ψ f.1 q := h2
  have h3' : (createSector (onShellMeasure m) true (lpConj (onShellMeasure m) ψ)
      (sectorConj (onShellMeasure m) n f)).1 q =
      createRaw (onShellMeasure m) true (lpConj (onShellMeasure m) ψ) (sectorConj (onShellMeasure m) n f).1 q := h3
  rw [h2', h3']; unfold createRaw
  rw [Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal, map_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ => ?_
  have hψk : lpConj (onShellMeasure m) ψ (q k) = star (ψ (q k)) := hψ k
  have hfk : (sectorConj (onShellMeasure m) n f).1 (q ∘ k.succAbove) = star (f.1 (q ∘ k.succAbove)) := hf k
  rw [hψk, hfk, map_mul, map_mul, map_pow, ← Complex.star_def, star_statSign]

private lemma sectorConj_annihilSector (m : ℝ) {n : ℕ}
    (ψ : Lp ℂ 2 (onShellMeasure m)) (g : SectorLp (onShellMeasure m) true (n + 1)) :
    sectorConj (onShellMeasure m) n (annihilSector (onShellMeasure m) true ψ g) =
      annihilSector (onShellMeasure m) true (lpConj (onShellMeasure m) ψ) (sectorConj (onShellMeasure m) (n + 1) g) := by
  refine ext_inner_left ℂ fun h => ?_
  have h1 : ⟪h, sectorConj (onShellMeasure m) n (annihilSector (onShellMeasure m) true ψ g)⟫_ℂ =
      ⟪annihilSector (onShellMeasure m) true ψ g, sectorConj (onShellMeasure m) n h⟫_ℂ := by
    conv_lhs => rw [← sectorConj_involutive (onShellMeasure m) n h]
    exact antiunitary_inner (sectorConj (onShellMeasure m) n) _ _
  have h2 : ⟪annihilSector (onShellMeasure m) true ψ g, sectorConj (onShellMeasure m) n h⟫_ℂ =
      ⟪g, createSector (onShellMeasure m) true ψ (sectorConj (onShellMeasure m) n h)⟫_ℂ := by
    rw [← inner_conj_symm, ← inner_conj_symm (x := g)]
    exact congr_arg (starRingEnd ℂ)
      (inner_createSector_left (onShellMeasure m) true ψ (sectorConj (onShellMeasure m) n h) g).symm
  have h3 : ⟪g, createSector (onShellMeasure m) true ψ (sectorConj (onShellMeasure m) n h)⟫_ℂ =
      ⟪sectorConj (onShellMeasure m) (n + 1) (createSector (onShellMeasure m) true ψ (sectorConj (onShellMeasure m) n h)),
        sectorConj (onShellMeasure m) (n + 1) g⟫_ℂ :=
    (antiunitary_inner (sectorConj (onShellMeasure m) (n + 1)) _ _).symm
  rw [h1, h2, h3, sectorConj_createSector, sectorConj_involutive]
  exact inner_createSector_left (onShellMeasure m) true (lpConj (onShellMeasure m) ψ) h
    (sectorConj (onShellMeasure m) (n + 1) g)

private lemma fockDomCPT_createOp (m : ℝ) (ψ : Lp ℂ 2 (onShellMeasure m)) (Φ : BosonicFockDom m) :
    fockDomCPT m (bosonCreate m ψ Φ) = bosonCreate m (lpConj (onShellMeasure m) ψ) (fockDomCPT m Φ) := by
  induction Φ using DFinsupp.induction with
  | h0 => simp
  | ha n f Φ _ _ ih => simp only [map_add, ih, fockDomCPT_single, createOp_single, sectorConj_createSector]

private lemma fockDomCPT_annihilOp (m : ℝ) (ψ : Lp ℂ 2 (onShellMeasure m)) (Φ : BosonicFockDom m) :
    fockDomCPT m (bosonAnnihil m ψ Φ) = bosonAnnihil m (lpConj (onShellMeasure m) ψ) (fockDomCPT m Φ) := by
  induction Φ using DFinsupp.induction with
  | h0 => simp
  | ha n f Φ _ _ ih =>
    cases n with
    | zero => simp only [map_add, ih, fockDomCPT_single, annihilOp_single_zero, map_zero]
    | succ k => simp only [map_add, ih, fockDomCPT_single, annihilOp_single_succ, sectorConj_annihilSector]

lemma fockDomCPT_freeScalarField {m : ℝ} (hm : 0 < m) (f : TestFn4D) (Φ : BosonicFockDom m) :
    fockDomCPT m (freeScalarField hm (schwartzToFreeTestFn hm f) Φ) =
      freeScalarField hm (schwartzToFreeTestFn hm (cptTestFn f)) (fockDomCPT m Φ) := by
  simp only [freeScalarField, LinearMap.add_apply, map_add,
    fockDomCPT_annihilOp, fockDomCPT_createOp, lpConj_negShellLp, lpConj_posShellLp]

/-- **Full Domain-Wide CPT Law for `freeScalarDomainOp hm`:**
`Θ (φ(f) ψ) = φ(cptTestFn f) (Θ ψ)` for every `f : TestFn4D` and `ψ : bosonicFockDomain m`. -/
theorem freeScalarCPT_domainOp {m : ℝ} (hm : 0 < m) (f : TestFn4D) (ψ : bosonicFockDomain m) :
    freeScalarCPT hm (freeScalarDomainOp hm f ψ : BosonicFockHilbert m) =
      (freeScalarDomainOp hm (cptTestFn f)
        ⟨freeScalarCPT hm ψ.1, freeScalarCPT_mem_domain hm ψ.2⟩ : BosonicFockHilbert m) := by
  let Ψ' : bosonicFockDomain m := ⟨freeScalarCPT hm ψ.1, freeScalarCPT_mem_domain hm ψ.2⟩
  have hcoe (χ : bosonicFockDomain m) : (χ : BosonicFockHilbert m) = fockDomEmbed m ((fockDomEquiv m).symm χ) :=
    (congr_arg Subtype.val ((fockDomEquiv m).apply_symm_apply χ)).symm.trans (fockDomEquiv_coe m _)
  have hsymm : (fockDomEquiv m).symm Ψ' = fockDomCPT m ((fockDomEquiv m).symm ψ) :=
    fockDomEmbed_injective m ((hcoe Ψ').symm.trans
      ((congr_arg (freeScalarCPT hm) (hcoe ψ)).trans (freeScalarCPT_fockDomEmbed hm _)))
  calc freeScalarCPT hm (freeScalarDomainOp hm f ψ : BosonicFockHilbert m)
      = freeScalarCPT hm (fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm f)
          ((fockDomEquiv m).symm ψ))) := rfl
    _ = fockDomEmbed m (fockDomCPT m (freeScalarField hm (schwartzToFreeTestFn hm f)
          ((fockDomEquiv m).symm ψ))) := freeScalarCPT_fockDomEmbed hm _
    _ = fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm (cptTestFn f))
          (fockDomCPT m ((fockDomEquiv m).symm ψ))) :=
        congr_arg (fockDomEmbed m) (fockDomCPT_freeScalarField hm f _)
    _ = fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm (cptTestFn f))
          ((fockDomEquiv m).symm Ψ')) :=
        congr_arg (fun Φ => fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm (cptTestFn f)) Φ))
          hsymm.symm
    _ = (freeScalarDomainOp hm (cptTestFn f) Ψ' : BosonicFockHilbert m) := rfl

/-- **Full Domain-Wide Field Operator CPT Law for `freeScalarWightmanField hm`:**
`Θ (φ(f) ψ) = φ†(cptTestFn f) (Θ ψ)` for every Schwartz test function `f` and every state `ψ`
in the entire dense finite-particle bosonic Fock domain. -/
theorem freeScalarCPT_field {m : ℝ} (hm : 0 < m) (f : TestFn4D)
    (ψ : (freeScalarWightmanField hm).domain) :
    freeScalarCPT hm ((freeScalarWightmanField hm).field 0 f ψ : BosonicFockHilbert m) =
      ((freeScalarWightmanField hm).fieldAdj 0 (cptTestFn f)
        ⟨freeScalarCPT hm ψ.1, freeScalarCPT_mem_domain hm ψ.2⟩ : BosonicFockHilbert m) :=
  freeScalarCPT_domainOp hm f ψ

theorem freeScalarCPT_fieldAdj {m : ℝ} (hm : 0 < m) (f : TestFn4D)
    (ψ : (freeScalarWightmanField hm).domain) :
    freeScalarCPT hm ((freeScalarWightmanField hm).fieldAdj 0 f ψ : BosonicFockHilbert m) =
      ((freeScalarWightmanField hm).field 0 (cptTestFn f)
        ⟨freeScalarCPT hm ψ.1, freeScalarCPT_mem_domain hm ψ.2⟩ : BosonicFockHilbert m) :=
  freeScalarCPT_domainOp hm f ψ

/-! ### Section 4: All-`n` Vacuum Expectation CPT Corollaries Derived Directly from `Θ` -/

/-- Spacetime reflection `(reflectTestFn f)(x) = f(-x)` (complex-linear in `f`), satisfying
`conjTestFn (cptTestFn f) = reflectTestFn f`. -/
def reflectTestFn (f : TestFn4D) : TestFn4D :=
  SchwartzMap.compCLMOfContinuousLinearEquiv ℂ (ContinuousLinearEquiv.neg ℝ) f

@[simp] lemma reflectTestFn_apply (f : TestFn4D) (x : Momentum) : reflectTestFn f x = f (-x) := rfl

lemma conjTestFn_cptTestFn_eq_reflect (f : TestFn4D) : conjTestFn (cptTestFn f) = reflectTestFn f := by
  ext x; simp [conjTestFn_apply, cptTestFn_apply, reflectTestFn_apply]

lemma reflectTestFn_eq_cptTestFn_of_real {f : TestFn4D} (hreal : conjTestFn f = f) :
    reflectTestFn f = cptTestFn f := by
  ext x; have hx := congr_fun (congr_arg DFunLike.coe hreal) (-x)
  simpa [conjTestFn_apply, cptTestFn_apply, reflectTestFn_apply] using hx.symm

lemma freeScalarCPT_evalWord {m : ℝ} (hm : 0 < m) (w : BorchersWord 1) :
    freeScalarCPT hm (evalWord (freeScalarWightmanField hm) w : BosonicFockHilbert m) =
      (evalWord (freeScalarWightmanField hm) (w.map fun p => (!p.1, (0 : Fin 1), cptTestFn p.2.2)) :
        BosonicFockHilbert m) := by
  induction w with
  | nil => exact freeScalarCPT_vac hm
  | cons p w' ih =>
    rcases p with ⟨b, α, f⟩; have hα : α = 0 := Subsingleton.elim α 0; subst hα
    have hdom : (⟨freeScalarCPT hm (evalWord (freeScalarWightmanField hm) w' : BosonicFockHilbert m),
        freeScalarCPT_mem_domain hm (evalWord (freeScalarWightmanField hm) w').2⟩ :
        (freeScalarWightmanField hm).domain) =
        evalWord (freeScalarWightmanField hm) (w'.map fun q => (!q.1, (0 : Fin 1), cptTestFn q.2.2)) :=
      Subtype.ext ih
    cases b
    · simpa only [evalWord, List.map_cons, fieldOrAdj, Bool.not_false, hdom] using
        freeScalarCPT_field hm f (evalWord (freeScalarWightmanField hm) w')
    · simpa only [evalWord, List.map_cons, fieldOrAdj, Bool.not_true, hdom] using
        freeScalarCPT_fieldAdj hm f (evalWord (freeScalarWightmanField hm) w')

private lemma freeScalar_fieldAdj_adj {m : ℝ} (hm : 0 < m) (g : TestFn4D)
    (ψ χ : (freeScalarWightmanField hm).domain) :
    ⟪((freeScalarWightmanField hm).fieldAdj 0 g ψ : BosonicFockHilbert m), (χ : BosonicFockHilbert m)⟫_ℂ =
    ⟪(ψ : BosonicFockHilbert m), ((freeScalarWightmanField hm).fieldAdj 0 (conjTestFn g) χ : BosonicFockHilbert m)⟫_ℂ :=
  freeScalarDomainOp_adj hm g ψ χ

private lemma inner_evalWord_adj_shift {m : ℝ} (hm : 0 < m) (l₁ l₂ : List TestFn4D) :
    ⟪(evalWord (freeScalarWightmanField hm) (l₁.map fun g => (true, (0 : Fin 1), g)) : BosonicFockHilbert m),
      (evalWord (freeScalarWightmanField hm) (l₂.map fun g => (true, (0 : Fin 1), g)) : BosonicFockHilbert m)⟫_ℂ =
    ⟪(freeScalarWightmanField hm).Ω,
      (evalWord (freeScalarWightmanField hm)
        ((l₁.reverse.map conjTestFn ++ l₂).map fun g => (true, (0 : Fin 1), g)) : BosonicFockHilbert m)⟫_ℂ := by
  induction l₁ generalizing l₂ with
  | nil => simp [evalWord]
  | cons g l₁' ih =>
    have hlist : (g :: l₁').reverse.map conjTestFn ++ l₂ = l₁'.reverse.map conjTestFn ++ (conjTestFn g :: l₂) := by
      simp [List.reverse_cons, List.append_assoc]
    rw [hlist]; simp only [List.map_cons, evalWord, fieldOrAdj]
    rw [freeScalar_fieldAdj_adj hm g]
    exact ih (conjTestFn g :: l₂)

/-- **All-`n` Vacuum Expectation CPT (Direct Antiunitary `cptTestFn` Form):**
`⟪Ω, φ(f_0) ⋯ φ(f_{n-1}) Ω⟫_ℂ = ⟪φ†(cptTestFn (f_0)) ⋯ φ†(cptTestFn (f_{n-1})) Ω, Ω⟫_ℂ`. -/
theorem freeScalarWightmanField_allN_vac_cpt_conj {m : ℝ} (hm : 0 < m) (n : ℕ) (f : Fin n → TestFn4D) :
    ⟪(freeScalarWightmanField hm).Ω,
      (evalWord (freeScalarWightmanField hm) (List.ofFn fun k : Fin n => (false, (0 : Fin 1), f k)) :
        BosonicFockHilbert m)⟫_ℂ =
    ⟪(evalWord (freeScalarWightmanField hm) (List.ofFn fun k : Fin n => (true, (0 : Fin 1), cptTestFn (f k))) :
        BosonicFockHilbert m), (freeScalarWightmanField hm).Ω⟫_ℂ := by
  have hvac : freeScalarCPT hm (freeScalarWightmanField hm).Ω = (freeScalarWightmanField hm).Ω :=
    freeScalarCPT_vac hm
  rw [← freeScalarCPT_inner hm (evalWord (freeScalarWightmanField hm)
        (List.ofFn fun k : Fin n => (false, (0 : Fin 1), f k)) : BosonicFockHilbert m)
      (freeScalarWightmanField hm).Ω, hvac, freeScalarCPT_evalWord hm]
  congr 2; rw [List.map_ofFn]; rfl

/-- **All-`n` Vacuum Expectation CPT (Direct Conjugate-Star `cptTestFn` Form):**
`⟪Ω, φ(f_0) ⋯ φ(f_{n-1}) Ω⟫_ℂ = star ⟪Ω, φ†(cptTestFn (f_0)) ⋯ φ†(cptTestFn (f_{n-1})) Ω⟫_ℂ`. -/
theorem freeScalarWightmanField_allN_vac_cpt_star {m : ℝ} (hm : 0 < m) (n : ℕ) (f : Fin n → TestFn4D) :
    ⟪(freeScalarWightmanField hm).Ω,
      (evalWord (freeScalarWightmanField hm) (List.ofFn fun k : Fin n => (false, (0 : Fin 1), f k)) :
        BosonicFockHilbert m)⟫_ℂ =
    star ⟪(freeScalarWightmanField hm).Ω,
      (evalWord (freeScalarWightmanField hm) (List.ofFn fun k : Fin n => (true, (0 : Fin 1), cptTestFn (f k))) :
        BosonicFockHilbert m)⟫_ℂ := by
  rw [freeScalarWightmanField_allN_vac_cpt_conj hm n f, ← inner_conj_symm]; rfl

/-- **All-`n` Vacuum Expectation CPT (Complex-Linear Reversed Wightman Form):**
For every `n : ℕ` and arbitrary complex Schwartz test functions `f : Fin n → TestFn4D`,
`⟪Ω, φ(f_0) ⋯ φ(f_{n-1}) Ω⟫_ℂ = ⟪Ω, φ†(reflectTestFn (f_{n-1})) ⋯ φ†(reflectTestFn (f_0)) Ω⟫_ℂ`,
derived directly from `freeScalarCPT hm` and Hermitian adjointness. -/
theorem freeScalarWightmanField_allN_vac_cpt {m : ℝ} (hm : 0 < m) (n : ℕ) (f : Fin n → TestFn4D) :
    ⟪(freeScalarWightmanField hm).Ω,
      (evalWord (freeScalarWightmanField hm) (List.ofFn fun k : Fin n => (false, (0 : Fin 1), f k)) :
        BosonicFockHilbert m)⟫_ℂ =
    ⟪(freeScalarWightmanField hm).Ω,
      (evalWord (freeScalarWightmanField hm)
        (List.ofFn fun k : Fin n => (true, (0 : Fin 1), reflectTestFn (f (Fin.rev k)))) :
        BosonicFockHilbert m)⟫_ℂ := by
  rw [freeScalarWightmanField_allN_vac_cpt_conj hm n f]
  have hl : (List.ofFn fun k : Fin n => (true, (0 : Fin 1), cptTestFn (f k))) =
      (List.ofFn fun k : Fin n => cptTestFn (f k)).map fun g => (true, (0 : Fin 1), g) := by
    rw [List.map_ofFn]; rfl
  have hnil : (freeScalarWightmanField hm).Ω =
      (evalWord (freeScalarWightmanField hm) (([] : List TestFn4D).map fun g => (true, (0 : Fin 1), g)) :
        BosonicFockHilbert m) := rfl
  rw [hl, hnil, inner_evalWord_adj_shift hm _ []]
  refine congrArg (fun w => ⟪(freeScalarWightmanField hm).Ω,
    (evalWord (freeScalarWightmanField hm) w : BosonicFockHilbert m)⟫_ℂ) ?_
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp only [List.append_nil, List.getElem_map, List.getElem_reverse, List.getElem_ofFn,
    List.length_ofFn, conjTestFn_cptTestFn_eq_reflect]
  exact congrArg (fun k => (true, (0 : Fin 1), reflectTestFn (f k))) (Fin.ext (by simp [Fin.val_rev]; omega))

/-- **All-`n` Vacuum Expectation CPT (Verbatim `cptTestFn` Reversal for Real Test Functions):**
When every `f k` is real-valued (`conjTestFn (f k) = f k`),
`⟪Ω, φ(f_0) ⋯ φ(f_{n-1}) Ω⟫_ℂ = ⟪Ω, φ†(cptTestFn (f_{n-1})) ⋯ φ†(cptTestFn (f_0)) Ω⟫_ℂ`. -/
theorem freeScalarWightmanField_allN_vac_cpt_real {m : ℝ} (hm : 0 < m) (n : ℕ)
    (f : Fin n → TestFn4D) (hreal : ∀ k : Fin n, conjTestFn (f k) = f k) :
    ⟪(freeScalarWightmanField hm).Ω,
      (evalWord (freeScalarWightmanField hm) (List.ofFn fun k : Fin n => (false, (0 : Fin 1), f k)) :
        BosonicFockHilbert m)⟫_ℂ =
    ⟪(freeScalarWightmanField hm).Ω,
      (evalWord (freeScalarWightmanField hm)
        (List.ofFn fun k : Fin n => (true, (0 : Fin 1), cptTestFn (f (Fin.rev k)))) :
        BosonicFockHilbert m)⟫_ℂ := by
  rw [freeScalarWightmanField_allN_vac_cpt hm n f]
  refine congrArg (fun w => ⟪(freeScalarWightmanField hm).Ω,
    (evalWord (freeScalarWightmanField hm) w : BosonicFockHilbert m)⟫_ℂ) ?_
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  rw [List.getElem_ofFn, List.getElem_ofFn, reflectTestFn_eq_cptTestFn_of_real (hreal _)]

/-- **Non-Vacuity Sanity Check:** The `n = 2` vacuum expectation satisfies `⟪Ω, φ(f₀*) φ(f₀) Ω⟫_ℂ ≠ 0`
for an explicit Schwartz witness `f₀`, confirming that the all-`n` CPT law acts on nonzero
correlations. -/
theorem freeScalarWightmanField_twoPoint_vac_nontrivial {m : ℝ} (hm : 0 < m) :
    ∃ f₀ : TestFn4D,
      ⟪(freeScalarWightmanField hm).Ω,
        (evalWord (freeScalarWightmanField hm)
          (List.ofFn fun k : Fin 2 => (false, (0 : Fin 1), if k = 0 then conjTestFn f₀ else f₀)) :
          BosonicFockHilbert m)⟫_ℂ ≠ 0 := by
  obtain ⟨f₀, hpos⟩ := freeScalarWightmanField_nontrivial hm
  refine ⟨f₀, ?_⟩
  have hlist : (List.ofFn fun k : Fin 2 => (false, (0 : Fin 1), if k = 0 then conjTestFn f₀ else f₀)) =
      [(false, (0 : Fin 1), conjTestFn f₀), (false, (0 : Fin 1), f₀)] := by simp [List.ofFn_succ]
  rw [hlist]; simp only [evalWord, fieldOrAdj]
  have hadj := (freeScalarWightmanField hm).field_adj_inner 0 f₀
    ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩
    ((freeScalarWightmanField hm).field 0 f₀
      ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩)
  change ⟪(freeScalarWightmanField hm).Ω,
    ((freeScalarWightmanField hm).fieldAdj 0 (conjTestFn f₀)
      ((freeScalarWightmanField hm).field 0 f₀
        ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩) :
      BosonicFockHilbert m)⟫_ℂ ≠ 0
  rw [← hadj, inner_self_eq_norm_sq_to_K]
  exact pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hpos.ne')

/-! ### Section 5: Master Witness Theorem for Full Local 4D Free Massive Scalar CPT -/

/-- **Full Local 4D Free Massive Scalar CPT Witness Master Theorem:**
Exhibits `freeScalarWightmanField hm` (`m > 0`) on the complete infinite-dimensional bosonic Fock
Hilbert space `BosonicFockHilbert m` with exact operator-level spacelike microcausality
(`OpSpacelikeComm` and `RealOpSpacelikeComm`), SNAG forward-cone spectral condition, strict
non-triviality `0 < ‖φ(f₀) Ω‖`, and the constructive antiunitary CPT involution
`Θ = freeScalarCPT hm : BosonicFockHilbert m ≃ₗᵢ⋆[ℂ] BosonicFockHilbert m` satisfying
vacuum invariance, exact Poincaré CPT covariance, full domain-wide field operator CPT law,
and all-`n` vacuum expectation CPT identities. -/
theorem freeScalarWightmanField_full_local_cpt_witness {m : ℝ} (hm : 0 < m) :
    let F := freeScalarWightmanField hm
    CompleteSpace (BosonicFockHilbert m) ∧ ¬ FiniteDimensional ℂ (BosonicFockHilbert m) ∧
    OpSpacelikeComm F ∧ RealOpSpacelikeComm (freeScalarRealSpectralField hm) ∧
    (snagCovariantMomentumPVM F.U F.U_trans_cont).E ClosedForwardCone = 1 ∧
    (∃ f₀ : TestFn4D, 0 < ‖(F.field 0 f₀ ⟨F.Ω, F.Ω_mem_domain⟩ : BosonicFockHilbert m)‖) ∧
    ∃ (Θ : BosonicFockHilbert m ≃ₗᵢ⋆[ℂ] BosonicFockHilbert m)
      (hdom : ∀ {ψ : BosonicFockHilbert m}, ψ ∈ F.domain → Θ ψ ∈ F.domain),
      (∀ ψ, Θ (Θ ψ) = ψ) ∧ (∀ (c : ℂ) ψ, Θ (c • ψ) = star c • Θ ψ) ∧
      (∀ ψ χ, Θ (ψ + χ) = Θ ψ + Θ χ) ∧ (∀ ψ χ, ⟪Θ ψ, Θ χ⟫_ℂ = ⟪χ, ψ⟫_ℂ) ∧
      (∀ ψ, ‖Θ ψ‖ = ‖ψ‖) ∧ Θ F.Ω = F.Ω ∧
      (∀ (a : Momentum) (A : SL2C) (ψ : BosonicFockHilbert m), Θ (F.U ⟨A, a⟩ ψ) = F.U ⟨A, -a⟩ (Θ ψ)) ∧
      (∀ (f : TestFn4D) (ψ : F.domain),
        Θ (F.field 0 f ψ : BosonicFockHilbert m) =
          (F.fieldAdj 0 (cptTestFn f) ⟨Θ ψ.1, hdom ψ.2⟩ : BosonicFockHilbert m)) ∧
      (∀ (n : ℕ) (f : Fin n → TestFn4D),
        ⟪F.Ω, (evalWord F (List.ofFn fun k : Fin n => (false, (0 : Fin 1), f k)) : BosonicFockHilbert m)⟫_ℂ =
        star ⟪F.Ω, (evalWord F (List.ofFn fun k : Fin n => (true, (0 : Fin 1), cptTestFn (f k))) :
          BosonicFockHilbert m)⟫_ℂ) ∧
      (∀ (n : ℕ) (f : Fin n → TestFn4D),
        ⟪F.Ω, (evalWord F (List.ofFn fun k : Fin n => (false, (0 : Fin 1), f k)) : BosonicFockHilbert m)⟫_ℂ =
        ⟪F.Ω, (evalWord F (List.ofFn fun k : Fin n => (true, (0 : Fin 1), reflectTestFn (f (Fin.rev k)))) :
          BosonicFockHilbert m)⟫_ℂ) ∧
      (∀ (n : ℕ) (f : Fin n → TestFn4D), (∀ k, conjTestFn (f k) = f k) →
        ⟪F.Ω, (evalWord F (List.ofFn fun k : Fin n => (false, (0 : Fin 1), f k)) : BosonicFockHilbert m)⟫_ℂ =
        ⟪F.Ω, (evalWord F (List.ofFn fun k : Fin n => (true, (0 : Fin 1), cptTestFn (f (Fin.rev k)))) :
          BosonicFockHilbert m)⟫_ℂ) :=
  ⟨bosonicFockHilbert_complete m, bosonicFockHilbert_infiniteDimensional hm,
   freeScalarWightmanField_opSpacelikeComm hm, freeScalarRealSpectralField_comm hm,
   bosonicFockPoincareRep_spectral_condition hm, freeScalarWightmanField_nontrivial hm,
   freeScalarCPT hm, freeScalarCPT_mem_domain hm, freeScalarCPT_involutive hm,
   freeScalarCPT_smul hm, freeScalarCPT_add hm, freeScalarCPT_inner hm, freeScalarCPT_norm hm,
   freeScalarCPT_vac hm, freeScalarCPT_poincare_covariant hm, freeScalarCPT_field hm,
   freeScalarWightmanField_allN_vac_cpt_star hm, freeScalarWightmanField_allN_vac_cpt hm,
   freeScalarWightmanField_allN_vac_cpt_real hm⟩

end
end SymmetryPhysics.Spacetime.Wightman
