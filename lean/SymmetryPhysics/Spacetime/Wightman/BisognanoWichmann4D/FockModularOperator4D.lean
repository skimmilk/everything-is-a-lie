/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D.FockSectorWeight4D

/-!
# Full Fock-Space Modular Operator `Δ^{1/2}`, `Δ^{-1/2}`, `Δ^{it}`, and Creation Intertwining

Instantiates `fockWeightOp` for the second-quantized modular operator `fockDeltaHalf hm` (`Δ^{1/2}`)
and its inverse `fockDeltaInvHalf hm` (`Δ^{-1/2}`) on `BosonicFockHilbert m`, together with the
boost modular group `fockDeltaIt hm t := boostFock hm (-2 * Real.pi * t)` (`Δ^{it}`).

Main results:
1. **Self-Adjointness, Positivity & Closedness (`fockDeltaHalf_selfAdjoint`, `fockDeltaHalf_closed`,
   `wedgeConjFock_deltaHalf_closed`):** `Δ^{1/2}` and `Δ^{-1/2}` are closed, positive, injective,
   self-adjoint operators on `BosonicFockHilbert m`, and `J · Δ^{1/2}` has closed graph.
2. **Exact `J` and `Δ^{it}` Intertwining (`wedgeConjFock_deltaHalf_eq`,
   `wedgeConjFock_deltaHalf_involutive`, `fockDeltaHalf_fockDeltaIt`):**
   `J Δ^{1/2} = Δ^{-1/2} J`, `(J Δ^{1/2})² = id` on `dom(Δ^{1/2})`, and `Δ^{it}` preserves
   `dom(Δ^{1/2})` and commutes with `Δ^{1/2}`.
3. **Vacuum & Creation Intertwining (`fockDeltaHalf_vac`, `sectorDeltaHalf_createSector`,
   `sectorWedgeConj_deltaHalf_createSector`):** `Δ^{1/2} Ω = Ω`, `J Δ^{1/2} Ω = Ω`, and on every
   sector `J_{n+1} Δ_{n+1}^{1/2} (a†(ψ) f) = a†(j₁ δ^{1/2} ψ) (J_n Δ_n^{1/2} f)`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Symmetries
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Set
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: `Δ^{1/2}`, `Δ^{-1/2}`, `Δ^{it}`, Self-Adjointness & Closed Graph -/

abbrev sectorDeltaHalfDomain {m : ℝ} (hm : 0 < m) (n : ℕ) := sectorWeightDomain hm n (fockWeight n)
abbrev sectorDeltaHalf {m : ℝ} (hm : 0 < m) (n : ℕ) :
    sectorDeltaHalfDomain hm n →ₗ[ℂ] SectorLp (onShellMeasure m) true n :=
  sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n)

abbrev sectorDeltaInvHalfDomain {m : ℝ} (hm : 0 < m) (n : ℕ) :=
  sectorWeightDomain hm n (fun ξ => (fockWeight n ξ)⁻¹)
abbrev sectorDeltaInvHalf {m : ℝ} (hm : 0 < m) (n : ℕ) :
    sectorDeltaInvHalfDomain hm n →ₗ[ℂ] SectorLp (onShellMeasure m) true n :=
  sectorWeightOp hm n (fun ξ => (fockWeight n ξ)⁻¹) (fun σ ξ => congr_arg Inv.inv (fockWeight_permE3N n σ ξ))

/-- Boost modular group `Δ^{it} := U(Λ₁(-2π t))` on `BosonicFockHilbert m`. -/
def fockDeltaIt {m : ℝ} (hm : 0 < m) (t : ℝ) :
    BosonicFockHilbert m ≃ₗᵢ[ℂ] BosonicFockHilbert m :=
  boostFock hm (-2 * Real.pi * t)

lemma fockDeltaIt_zero {m : ℝ} (hm : 0 < m) (Ψ : BosonicFockHilbert m) :
    fockDeltaIt hm 0 Ψ = Ψ := by simp [fockDeltaIt, boostFock_zero]
lemma fockDeltaIt_add {m : ℝ} (hm : 0 < m) (s t : ℝ) (Ψ : BosonicFockHilbert m) :
    fockDeltaIt hm (s + t) Ψ = fockDeltaIt hm s (fockDeltaIt hm t Ψ) := by
  unfold fockDeltaIt; rw [show -2 * Real.pi * (s + t) = -2 * Real.pi * s + -2 * Real.pi * t by ring, boostFock_add]
lemma fockDeltaIt_vac {m : ℝ} (hm : 0 < m) (t : ℝ) :
    fockDeltaIt hm t (bosonicFockVac m) = bosonicFockVac m := boostFock_vac hm _
lemma wedgeConjFock_comm_fockDeltaIt {m : ℝ} (hm : 0 < m) (t : ℝ) (Ψ : BosonicFockHilbert m) :
    wedgeConjFock hm (fockDeltaIt hm t Ψ) = fockDeltaIt hm t (wedgeConjFock hm Ψ) :=
  wedgeConjFock_comm_boost hm _ Ψ

/-- Full Fock-space modular operator `Δ^{1/2}` and its inverse `Δ^{-1/2}`. -/
abbrev fockDeltaHalfDomain {m : ℝ} (hm : 0 < m) : Submodule ℂ (BosonicFockHilbert m) :=
  fockWeightDomain hm fockWeight fockWeight_permE3N
def fockDeltaHalf {m : ℝ} (hm : 0 < m) : fockDeltaHalfDomain hm →ₗ[ℂ] BosonicFockHilbert m :=
  fockWeightOp hm fockWeight fockWeight_permE3N

abbrev fockDeltaInvHalfDomain {m : ℝ} (hm : 0 < m) : Submodule ℂ (BosonicFockHilbert m) :=
  fockWeightDomain hm (fun n ξ => (fockWeight n ξ)⁻¹) (fun n σ ξ => congr_arg Inv.inv (fockWeight_permE3N n σ ξ))
def fockDeltaInvHalf {m : ℝ} (hm : 0 < m) : fockDeltaInvHalfDomain hm →ₗ[ℂ] BosonicFockHilbert m :=
  fockWeightOp hm (fun n ξ => (fockWeight n ξ)⁻¹) (fun n σ ξ => congr_arg Inv.inv (fockWeight_permE3N n σ ξ))

lemma fockDeltaHalf_apply {m : ℝ} (hm : 0 < m) (Φ : fockDeltaHalfDomain hm) (n : ℕ) :
    fockDeltaHalf hm Φ n = sectorDeltaHalf hm n ⟨Φ.1 n, Φ.2.1 n⟩ := rfl

lemma fockDeltaInvHalf_apply {m : ℝ} (hm : 0 < m) (Φ : fockDeltaInvHalfDomain hm) (n : ℕ) :
    fockDeltaInvHalf hm Φ n = sectorDeltaInvHalf hm n ⟨Φ.1 n, Φ.2.1 n⟩ := rfl

theorem fockDeltaHalf_symm {m : ℝ} (hm : 0 < m) (Φ Ψ : fockDeltaHalfDomain hm) :
    ⟪fockDeltaHalf hm Φ, Ψ.1⟫_ℂ = ⟪Φ.1, fockDeltaHalf hm Ψ⟫_ℂ :=
  fockWeightOp_symm hm fockWeight fockWeight_permE3N Φ Ψ

theorem fockDeltaHalf_nonneg {m : ℝ} (hm : 0 < m) (Φ : fockDeltaHalfDomain hm) :
    0 ≤ (⟪Φ.1, fockDeltaHalf hm Φ⟫_ℂ).re :=
  fockWeightOp_nonneg hm fockWeight fockWeight_pos fockWeight_permE3N Φ

theorem fockDeltaHalf_injective {m : ℝ} (hm : 0 < m) : Function.Injective (fockDeltaHalf hm) :=
  fockWeightOp_injective hm fockWeight fockWeight_pos fockWeight_permE3N

theorem fockDeltaHalf_selfAdjoint {m : ℝ} (hm : 0 < m) {y z : BosonicFockHilbert m}
    (h : ∀ u : fockDeltaHalfDomain hm, ⟪fockDeltaHalf hm u, y⟫_ℂ = ⟪u.1, z⟫_ℂ) :
    ∃ hy : y ∈ fockDeltaHalfDomain hm, fockDeltaHalf hm ⟨y, hy⟩ = z :=
  fockWeightOp_selfAdjoint hm fockWeight continuous_fockWeight fockWeight_permE3N h

theorem fockDeltaHalf_closed {m : ℝ} (hm : 0 < m) :
    IsClosed { p : BosonicFockHilbert m × BosonicFockHilbert m |
      ∃ h : p.1 ∈ fockDeltaHalfDomain hm, fockDeltaHalf hm ⟨p.1, h⟩ = p.2 } :=
  fockWeightOp_closed hm fockWeight continuous_fockWeight fockWeight_permE3N

theorem fockDeltaInvHalf_closed {m : ℝ} (hm : 0 < m) :
    IsClosed { p : BosonicFockHilbert m × BosonicFockHilbert m |
      ∃ h : p.1 ∈ fockDeltaInvHalfDomain hm, fockDeltaInvHalf hm ⟨p.1, h⟩ = p.2 } :=
  fockWeightOp_closed hm (fun n ξ => (fockWeight n ξ)⁻¹)
    (fun n => (continuous_fockWeight n).inv₀ fun ξ => (fockWeight_pos n ξ).ne')
    (fun n σ ξ => congr_arg Inv.inv (fockWeight_permE3N n σ ξ))

theorem wedgeConjFock_deltaHalf_closed {m : ℝ} (hm : 0 < m) :
    IsClosed { p : BosonicFockHilbert m × BosonicFockHilbert m |
      ∃ h : p.1 ∈ fockDeltaHalfDomain hm, wedgeConjFock hm (fockDeltaHalf hm ⟨p.1, h⟩) = p.2 } :=
  wedgeConjFock_fockWeightOp_closed hm fockWeight continuous_fockWeight fockWeight_permE3N

theorem wedgeConjFock_deltaInvHalf_closed {m : ℝ} (hm : 0 < m) :
    IsClosed { p : BosonicFockHilbert m × BosonicFockHilbert m |
      ∃ h : p.1 ∈ fockDeltaInvHalfDomain hm, wedgeConjFock hm (fockDeltaInvHalf hm ⟨p.1, h⟩) = p.2 } :=
  wedgeConjFock_fockWeightOp_closed hm (fun n ξ => (fockWeight n ξ)⁻¹)
    (fun n => (continuous_fockWeight n).inv₀ fun ξ => (fockWeight_pos n ξ).ne')
    (fun n σ ξ => congr_arg Inv.inv (fockWeight_permE3N n σ ξ))

/-! ### Section 2: Exact `J`, `Δ^{it}`, Vacuum, and Creation Intertwining -/

lemma rapidityFourierN_wedgeConjFock {m : ℝ} (hm : 0 < m) (n : ℕ) (Ψ : BosonicFockHilbert m) :
    (rapidityFourierN hm n (wedgeConjFock hm Ψ n).1 : E3N n → ℂ) =ᵐ[volume]
      fun ξ => star (rapidityFourierN hm n (Ψ n).1 (flipCoord0N n ξ)) :=
  rapidityFourierN_wedgeConj hm n (Ψ n).1

lemma rapidityFourierN_fockDeltaIt {m : ℝ} (hm : 0 < m) (n : ℕ) (t : ℝ) (Ψ : BosonicFockHilbert m) :
    (rapidityFourierN hm n (fockDeltaIt hm t Ψ n).1 : E3N n → ℂ) =ᵐ[volume]
      fun ξ => Complex.exp (((4 * Real.pi ^ 2 * t * totalRapDual n ξ : ℝ) : ℂ) * I) *
        rapidityFourierN hm n (Ψ n).1 ξ :=
  rapidityFourierN_deltaIt hm n t (Ψ n).1

lemma fockDeltaIt_mem_deltaHalfDomain {m : ℝ} (hm : 0 < m) (t : ℝ) {Φ : BosonicFockHilbert m}
    (hΦ : Φ ∈ fockDeltaHalfDomain hm) : fockDeltaIt hm t Φ ∈ fockDeltaHalfDomain hm := by
  have hsec (n : ℕ) : fockDeltaIt hm t Φ n ∈ sectorDeltaHalfDomain hm n := by
    have hmem : MemLp (fun ξ : E3N n => (fockWeight n ξ : ℂ) * rapidityFourierN hm n (Φ n).1 ξ) 2 volume := hΦ.1 n
    have hae : (fun ξ : E3N n => (fockWeight n ξ : ℂ) * rapidityFourierN hm n (fockDeltaIt hm t Φ n).1 ξ) =ᵐ[volume]
        fun ξ => Complex.exp (((4 * Real.pi ^ 2 * t * totalRapDual n ξ : ℝ) : ℂ) * I) *
          ((fockWeight n ξ : ℂ) * rapidityFourierN hm n (Φ n).1 ξ) :=
      (rapidityFourierN_fockDeltaIt hm n t Φ).mono fun ξ hξ => by dsimp only; rw [hξ]; ring
    exact hmem.norm.mono' (((Complex.continuous_ofReal.comp (continuous_fockWeight n)).aestronglyMeasurable).mul
      (Lp.aestronglyMeasurable _)) (hae.mono fun ξ hξ => by
        dsimp only at hξ ⊢; rw [hξ, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])
  refine ⟨hsec, hΦ.2.congr fun n => ?_⟩
  have hnorm : ‖sectorDeltaHalf hm n ⟨fockDeltaIt hm t Φ n, hsec n⟩‖ =
      ‖sectorDeltaHalf hm n ⟨Φ n, hΦ.1 n⟩‖ := by
    change ‖(sectorDeltaHalf hm n ⟨fockDeltaIt hm t Φ n, hsec n⟩).1‖ = ‖(sectorDeltaHalf hm n ⟨Φ n, hΦ.1 n⟩).1‖
    rw [← (rapidityFourierN hm n).norm_map, ← (rapidityFourierN hm n).norm_map]
    have hsq : ‖rapidityFourierN hm n (sectorDeltaHalf hm n ⟨fockDeltaIt hm t Φ n, hsec n⟩).1‖ ^ 2 =
        ‖rapidityFourierN hm n (sectorDeltaHalf hm n ⟨Φ n, hΦ.1 n⟩).1‖ ^ 2 := by
      rw [lp_norm_sq_eq_integral', lp_norm_sq_eq_integral']; refine integral_congr_ae ?_
      filter_upwards [rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) ⟨fockDeltaIt hm t Φ n, hsec n⟩,
        rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) ⟨Φ n, hΦ.1 n⟩,
        rapidityFourierN_fockDeltaIt hm n t Φ] with ξ h1 h2 h3
      rw [h1, h2, h3, norm_mul, norm_mul, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
    nlinarith [norm_nonneg (rapidityFourierN hm n (sectorDeltaHalf hm n ⟨fockDeltaIt hm t Φ n, hsec n⟩).1),
      norm_nonneg (rapidityFourierN hm n (sectorDeltaHalf hm n ⟨Φ n, hΦ.1 n⟩).1)]
  rw [hnorm]

theorem fockDeltaHalf_fockDeltaIt {m : ℝ} (hm : 0 < m) (t : ℝ) (Φ : fockDeltaHalfDomain hm) :
    fockDeltaHalf hm ⟨fockDeltaIt hm t Φ.1, fockDeltaIt_mem_deltaHalfDomain hm t Φ.2⟩ =
      fockDeltaIt hm t (fockDeltaHalf hm Φ) := by
  have hsec (n : ℕ) : sectorDeltaHalf hm n ⟨fockDeltaIt hm t Φ.1 n, (fockDeltaIt_mem_deltaHalfDomain hm t Φ.2).1 n⟩ =
      fockDeltaIt hm t (fockDeltaHalf hm Φ) n := by
    refine Subtype.ext ((rapidityFourierN hm n).injective (Lp.ext ?_))
    filter_upwards [rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n)
        ⟨fockDeltaIt hm t Φ.1 n, (fockDeltaIt_mem_deltaHalfDomain hm t Φ.2).1 n⟩,
      rapidityFourierN_fockDeltaIt hm n t Φ.1,
      rapidityFourierN_fockDeltaIt hm n t (fockDeltaHalf hm Φ),
      rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) ⟨Φ.1 n, Φ.2.1 n⟩] with ξ h1 h2 h3 h4
    rw [h1, h2, h3, fockDeltaHalf_apply hm Φ n, h4]; ring
  exact lp.ext (funext fun n => (fockDeltaHalf_apply hm _ n).trans (hsec n))

/-- Sectorwise antiunitary wedge conjugation `J_n := sectorConj n ∘ fockSectorUnitary n ⟨rotX1PiSL2C, 0⟩`. -/
def sectorWedgeConj {m : ℝ} (hm : 0 < m) (n : ℕ) :
    SectorLp (onShellMeasure m) true n ≃ₗᵢ⋆[ℂ] SectorLp (onShellMeasure m) true n where
  toFun f := sectorConj (onShellMeasure m) n (fockSectorUnitary hm n ⟨rotX1PiSL2C, 0⟩ f)
  invFun f := sectorConj (onShellMeasure m) n (fockSectorUnitary hm n ⟨rotX1PiSL2C, 0⟩ f)
  map_add' f g := by simp
  map_smul' c f := by simp [map_smulₛₗ]
  left_inv f := by
    have h := congr_arg (fun Ψ : BosonicFockHilbert m => Ψ n) (wedgeConjFock_involutive hm (singleSector m n f))
    simpa [wedgeConjFock, freeScalarCPT_apply, bosonicFockPoincareRep_apply, singleSector_apply_same] using h
  right_inv f := by
    have h := congr_arg (fun Ψ : BosonicFockHilbert m => Ψ n) (wedgeConjFock_involutive hm (singleSector m n f))
    simpa [wedgeConjFock, freeScalarCPT_apply, bosonicFockPoincareRep_apply, singleSector_apply_same] using h
  norm_map' f := by
    change ‖sectorConj (onShellMeasure m) n (fockSectorUnitary hm n ⟨rotX1PiSL2C, 0⟩ f)‖ = ‖f‖
    rw [(sectorConj (onShellMeasure m) n).norm_map, (fockSectorUnitary hm n ⟨rotX1PiSL2C, 0⟩).norm_map]

lemma wedgeConjFock_apply_sector {m : ℝ} (hm : 0 < m) (Ψ : BosonicFockHilbert m) (n : ℕ) :
    wedgeConjFock hm Ψ n = sectorWedgeConj hm n (Ψ n) := rfl

lemma rapidityFourierN_sectorWedgeConj {m : ℝ} (hm : 0 < m) (n : ℕ)
    (f : SectorLp (onShellMeasure m) true n) :
    (rapidityFourierN hm n (sectorWedgeConj hm n f).1 : E3N n → ℂ) =ᵐ[volume]
      fun ξ => star (rapidityFourierN hm n f.1 (flipCoord0N n ξ)) :=
  rapidityFourierN_wedgeConj hm n f.1

lemma sectorWedgeConj_mem_deltaInvHalfDomain {m : ℝ} (hm : 0 < m) (n : ℕ)
    {f : SectorLp (onShellMeasure m) true n} (hf : f ∈ sectorDeltaHalfDomain hm n) :
    sectorWedgeConj hm n f ∈ sectorDeltaInvHalfDomain hm n := by
  have hmem : MemLp (fun ξ : E3N n => (fockWeight n ξ : ℂ) * rapidityFourierN hm n f.1 ξ) 2 volume := hf
  have hae : (fun ξ : E3N n => (((fockWeight n ξ)⁻¹ : ℝ) : ℂ) *
      rapidityFourierN hm n (sectorWedgeConj hm n f).1 ξ) =ᵐ[volume]
      fun ξ => star ((fockWeight n (flipCoord0N n ξ) : ℂ) * rapidityFourierN hm n f.1 (flipCoord0N n ξ)) :=
    (rapidityFourierN_sectorWedgeConj hm n f).mono fun ξ hξ => by
      dsimp only
      rw [hξ, fockWeight_flipCoord0N, star_mul', Complex.star_def, Complex.conj_ofReal, ← Complex.star_def, mul_comm]
  have hcomp : MemLp (fun ξ : E3N n => star ((fockWeight n (flipCoord0N n ξ) : ℂ) *
      rapidityFourierN hm n f.1 (flipCoord0N n ξ))) 2 volume :=
    (hmem.comp_measurePreserving (flipCoord0N n).measurePreserving).star
  exact hcomp.ae_eq hae.symm

lemma sectorWedgeConj_sectorDeltaHalf_eq {m : ℝ} (hm : 0 < m) (n : ℕ)
    (f : sectorDeltaHalfDomain hm n) :
    sectorWedgeConj hm n (sectorDeltaHalf hm n f) =
      sectorDeltaInvHalf hm n ⟨sectorWedgeConj hm n f.1, sectorWedgeConj_mem_deltaInvHalfDomain hm n f.2⟩ := by
  refine Subtype.ext ((rapidityFourierN hm n).injective (Lp.ext ?_))
  filter_upwards [rapidityFourierN_sectorWedgeConj hm n (sectorDeltaHalf hm n f),
    (flipCoord0N n).measurePreserving.quasiMeasurePreserving.ae_eq_comp
      (rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) f),
    rapidityFourierN_sectorWeightOp hm n (fun ξ => (fockWeight n ξ)⁻¹) _
      ⟨sectorWedgeConj hm n f.1, sectorWedgeConj_mem_deltaInvHalfDomain hm n f.2⟩,
    rapidityFourierN_sectorWedgeConj hm n f.1] with ξ h1 h2 h3 h4
  simp only [Function.comp_apply] at h2
  rw [h1, h2, h3, h4, fockWeight_flipCoord0N, star_mul', Complex.star_def, Complex.conj_ofReal,
    ← Complex.star_def, mul_comm]

lemma sectorWedgeConj_mem_deltaHalfDomain_of_inv {m : ℝ} (hm : 0 < m) (n : ℕ)
    {f : SectorLp (onShellMeasure m) true n} (hf : f ∈ sectorDeltaInvHalfDomain hm n) :
    sectorWedgeConj hm n f ∈ sectorDeltaHalfDomain hm n := by
  have hmem : MemLp (fun ξ : E3N n => (((fockWeight n ξ)⁻¹ : ℝ) : ℂ) * rapidityFourierN hm n f.1 ξ) 2 volume := hf
  have hae : (fun ξ : E3N n => (fockWeight n ξ : ℂ) *
      rapidityFourierN hm n (sectorWedgeConj hm n f).1 ξ) =ᵐ[volume]
      fun ξ => star ((((fockWeight n (flipCoord0N n ξ))⁻¹ : ℝ) : ℂ) * rapidityFourierN hm n f.1 (flipCoord0N n ξ)) :=
    (rapidityFourierN_sectorWedgeConj hm n f).mono fun ξ hξ => by
      dsimp only
      rw [hξ, fockWeight_flipCoord0N, inv_inv, star_mul', Complex.star_def, Complex.conj_ofReal,
        ← Complex.star_def, mul_comm]
  have hcomp : MemLp (fun ξ : E3N n => star ((((fockWeight n (flipCoord0N n ξ))⁻¹ : ℝ) : ℂ) *
      rapidityFourierN hm n f.1 (flipCoord0N n ξ))) 2 volume :=
    (hmem.comp_measurePreserving (flipCoord0N n).measurePreserving).star
  exact hcomp.ae_eq hae.symm

lemma sectorWedgeConj_sectorDeltaInvHalf_eq {m : ℝ} (hm : 0 < m) (n : ℕ)
    (f : sectorDeltaInvHalfDomain hm n) :
    sectorWedgeConj hm n (sectorDeltaInvHalf hm n f) =
      sectorDeltaHalf hm n ⟨sectorWedgeConj hm n f.1, sectorWedgeConj_mem_deltaHalfDomain_of_inv hm n f.2⟩ := by
  refine Subtype.ext ((rapidityFourierN hm n).injective (Lp.ext ?_))
  filter_upwards [rapidityFourierN_sectorWedgeConj hm n (sectorDeltaInvHalf hm n f),
    (flipCoord0N n).measurePreserving.quasiMeasurePreserving.ae_eq_comp
      (rapidityFourierN_sectorWeightOp hm n (fun ξ => (fockWeight n ξ)⁻¹) _ f),
    rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n)
      ⟨sectorWedgeConj hm n f.1, sectorWedgeConj_mem_deltaHalfDomain_of_inv hm n f.2⟩,
    rapidityFourierN_sectorWedgeConj hm n f.1] with ξ h1 h2 h3 h4
  simp only [Function.comp_apply] at h2
  rw [h1, h2, h3, h4, fockWeight_flipCoord0N, inv_inv, star_mul', Complex.star_def, Complex.conj_ofReal,
    ← Complex.star_def, mul_comm]

lemma sectorDeltaHalf_sectorWedgeConj_sectorDeltaHalf {m : ℝ} (hm : 0 < m) (n : ℕ)
    (f : sectorDeltaHalfDomain hm n) :
    ∃ hmem : sectorWedgeConj hm n (sectorDeltaHalf hm n f) ∈ sectorDeltaHalfDomain hm n,
      sectorDeltaHalf hm n ⟨sectorWedgeConj hm n (sectorDeltaHalf hm n f), hmem⟩ = sectorWedgeConj hm n f.1 := by
  have hae : (fun ξ : E3N n => (fockWeight n ξ : ℂ) *
      rapidityFourierN hm n (sectorWedgeConj hm n (sectorDeltaHalf hm n f)).1 ξ) =ᵐ[volume]
      rapidityFourierN hm n (sectorWedgeConj hm n f.1).1 := by
    filter_upwards [rapidityFourierN_sectorWedgeConj hm n (sectorDeltaHalf hm n f),
      (flipCoord0N n).measurePreserving.quasiMeasurePreserving.ae_eq_comp
        (rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) f),
      rapidityFourierN_sectorWedgeConj hm n f.1] with ξ h1 h2 h3
    simp only [Function.comp_apply] at h2
    rw [h1, h2, h3, fockWeight_flipCoord0N, star_mul', Complex.star_def, Complex.conj_ofReal,
      ← Complex.star_def, ← mul_assoc, ← Complex.ofReal_mul,
      mul_inv_cancel₀ (fockWeight_pos n ξ).ne', Complex.ofReal_one, one_mul]
  have hmem : sectorWedgeConj hm n (sectorDeltaHalf hm n f) ∈ sectorDeltaHalfDomain hm n :=
    (Lp.memLp (rapidityFourierN hm n (sectorWedgeConj hm n f.1).1)).ae_eq hae.symm
  refine ⟨hmem, Subtype.ext ((rapidityFourierN hm n).injective (Lp.ext ?_))⟩
  exact (rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n)
    ⟨sectorWedgeConj hm n (sectorDeltaHalf hm n f), hmem⟩).trans hae

lemma wedgeConjFock_mem_deltaInvHalfDomain {m : ℝ} (hm : 0 < m) {Φ : BosonicFockHilbert m}
    (hΦ : Φ ∈ fockDeltaHalfDomain hm) : wedgeConjFock hm Φ ∈ fockDeltaInvHalfDomain hm := by
  have hsec (n : ℕ) : wedgeConjFock hm Φ n ∈ sectorDeltaInvHalfDomain hm n := by
    rw [wedgeConjFock_apply_sector]
    exact sectorWedgeConj_mem_deltaInvHalfDomain hm n (hΦ.1 n)
  refine ⟨hsec, hΦ.2.congr fun n => ?_⟩
  have heq : sectorDeltaInvHalf hm n ⟨wedgeConjFock hm Φ n, hsec n⟩ =
      sectorWedgeConj hm n (sectorDeltaHalf hm n ⟨Φ n, hΦ.1 n⟩) := by
    have hsub : (⟨wedgeConjFock hm Φ n, hsec n⟩ : sectorDeltaInvHalfDomain hm n) =
        ⟨sectorWedgeConj hm n (Φ n), sectorWedgeConj_mem_deltaInvHalfDomain hm n (hΦ.1 n)⟩ :=
      Subtype.ext (wedgeConjFock_apply_sector hm Φ n)
    rw [hsub, ← sectorWedgeConj_sectorDeltaHalf_eq hm n ⟨Φ n, hΦ.1 n⟩]
  rw [heq, (sectorWedgeConj hm n).norm_map]

lemma wedgeConjFock_mem_deltaHalfDomain_of_inv {m : ℝ} (hm : 0 < m) {Φ : BosonicFockHilbert m}
    (hΦ : Φ ∈ fockDeltaInvHalfDomain hm) : wedgeConjFock hm Φ ∈ fockDeltaHalfDomain hm := by
  have hsec (n : ℕ) : wedgeConjFock hm Φ n ∈ sectorDeltaHalfDomain hm n := by
    rw [wedgeConjFock_apply_sector]
    exact sectorWedgeConj_mem_deltaHalfDomain_of_inv hm n (hΦ.1 n)
  refine ⟨hsec, hΦ.2.congr fun n => ?_⟩
  have heq : sectorDeltaHalf hm n ⟨wedgeConjFock hm Φ n, hsec n⟩ =
      sectorWedgeConj hm n (sectorDeltaInvHalf hm n ⟨Φ n, hΦ.1 n⟩) := by
    have hsub : (⟨wedgeConjFock hm Φ n, hsec n⟩ : sectorDeltaHalfDomain hm n) =
        ⟨sectorWedgeConj hm n (Φ n), sectorWedgeConj_mem_deltaHalfDomain_of_inv hm n (hΦ.1 n)⟩ :=
      Subtype.ext (wedgeConjFock_apply_sector hm Φ n)
    rw [hsub, ← sectorWedgeConj_sectorDeltaInvHalf_eq hm n ⟨Φ n, hΦ.1 n⟩]
  rw [heq, (sectorWedgeConj hm n).norm_map]

theorem wedgeConjFock_deltaHalf_eq {m : ℝ} (hm : 0 < m) (Φ : fockDeltaHalfDomain hm) :
    wedgeConjFock hm (fockDeltaHalf hm Φ) =
      fockDeltaInvHalf hm ⟨wedgeConjFock hm Φ.1, wedgeConjFock_mem_deltaInvHalfDomain hm Φ.2⟩ := by
  refine lp.ext (funext fun n => ?_)
  change sectorWedgeConj hm n (sectorDeltaHalf hm n ⟨Φ.1 n, Φ.2.1 n⟩) =
    sectorDeltaInvHalf hm n ⟨wedgeConjFock hm Φ.1 n, (wedgeConjFock_mem_deltaInvHalfDomain hm Φ.2).1 n⟩
  rw [sectorWedgeConj_sectorDeltaHalf_eq hm n ⟨Φ.1 n, Φ.2.1 n⟩]
  exact congr_arg (sectorDeltaInvHalf hm n) (Subtype.ext rfl)

theorem wedgeConjFock_deltaInvHalf_eq {m : ℝ} (hm : 0 < m) (Φ : fockDeltaInvHalfDomain hm) :
    wedgeConjFock hm (fockDeltaInvHalf hm Φ) =
      fockDeltaHalf hm ⟨wedgeConjFock hm Φ.1, wedgeConjFock_mem_deltaHalfDomain_of_inv hm Φ.2⟩ := by
  refine lp.ext (funext fun n => ?_)
  change sectorWedgeConj hm n (sectorDeltaInvHalf hm n ⟨Φ.1 n, Φ.2.1 n⟩) =
    sectorDeltaHalf hm n ⟨wedgeConjFock hm Φ.1 n, (wedgeConjFock_mem_deltaHalfDomain_of_inv hm Φ.2).1 n⟩
  rw [sectorWedgeConj_sectorDeltaInvHalf_eq hm n ⟨Φ.1 n, Φ.2.1 n⟩]
  exact congr_arg (sectorDeltaHalf hm n) (Subtype.ext rfl)

/-- `J · Δ^{1/2}` maps `dom(Δ^{1/2})` into itself and is an involution `(J Δ^{1/2})² = id`. -/
theorem wedgeConjFock_deltaHalf_involutive {m : ℝ} (hm : 0 < m) (Φ : fockDeltaHalfDomain hm) :
    ∃ hΨ : wedgeConjFock hm (fockDeltaHalf hm Φ) ∈ fockDeltaHalfDomain hm,
      wedgeConjFock hm (fockDeltaHalf hm ⟨wedgeConjFock hm (fockDeltaHalf hm Φ), hΨ⟩) = Φ.1 := by
  have hsec (n : ℕ) : wedgeConjFock hm (fockDeltaHalf hm Φ) n ∈ sectorDeltaHalfDomain hm n := by
    rw [wedgeConjFock_apply_sector, fockDeltaHalf_apply hm Φ n]
    exact (sectorDeltaHalf_sectorWedgeConj_sectorDeltaHalf hm n ⟨Φ.1 n, Φ.2.1 n⟩).1
  have hsec_eq (n : ℕ) :
      sectorDeltaHalf hm n ⟨wedgeConjFock hm (fockDeltaHalf hm Φ) n, hsec n⟩ =
        wedgeConjFock hm Φ.1 n := by
    have hsub : (⟨wedgeConjFock hm (fockDeltaHalf hm Φ) n, hsec n⟩ : sectorDeltaHalfDomain hm n) =
        ⟨sectorWedgeConj hm n (sectorDeltaHalf hm n ⟨Φ.1 n, Φ.2.1 n⟩),
          (sectorDeltaHalf_sectorWedgeConj_sectorDeltaHalf hm n ⟨Φ.1 n, Φ.2.1 n⟩).1⟩ :=
      Subtype.ext ((wedgeConjFock_apply_sector hm (fockDeltaHalf hm Φ) n).trans
        (congr_arg (sectorWedgeConj hm n) (fockDeltaHalf_apply hm Φ n)))
    rw [hsub, (sectorDeltaHalf_sectorWedgeConj_sectorDeltaHalf hm n ⟨Φ.1 n, Φ.2.1 n⟩).2,
      ← wedgeConjFock_apply_sector hm Φ.1 n]
  have hΨ_dom : wedgeConjFock hm (fockDeltaHalf hm Φ) ∈ fockDeltaHalfDomain hm :=
    ⟨hsec, by simp_rw [hsec_eq]; exact bosonicFockHilbert_summable_norm_sq m (wedgeConjFock hm Φ.1)⟩
  refine ⟨hΨ_dom, ?_⟩
  have hact : fockDeltaHalf hm ⟨wedgeConjFock hm (fockDeltaHalf hm Φ), hΨ_dom⟩ = wedgeConjFock hm Φ.1 :=
    lp.ext (funext fun n => (fockDeltaHalf_apply hm ⟨_, hΨ_dom⟩ n).trans (hsec_eq n))
  rw [hact, wedgeConjFock_involutive]

/-- Vacuum invariance under `Δ^{1/2}` and `J · Δ^{1/2}`. -/
lemma bosonicFockVac_mem_deltaHalfDomain {m : ℝ} (hm : 0 < m) :
    bosonicFockVac m ∈ fockDeltaHalfDomain hm := by
  have hsec (n : ℕ) : bosonicFockVac m n ∈ sectorDeltaHalfDomain hm n := by
    cases n with
    | zero =>
      exact (Lp.memLp (rapidityFourierN hm 0 (bosonicFockVac m 0).1)).ae_eq
        (ae_of_all _ fun ξ => by dsimp only; rw [fockWeight_zero, Complex.ofReal_one, one_mul])
    | succ k =>
      have h0 : bosonicFockVac m (k + 1) = 0 := DFinsupp.single_eq_of_ne (Nat.succ_ne_zero k)
      rw [h0]; exact (sectorDeltaHalfDomain hm (k + 1)).zero_mem
  refine ⟨hsec, summable_of_ne_finset_zero (s := {0}) fun n hn => ?_⟩
  have h0 : bosonicFockVac m n = 0 := DFinsupp.single_eq_of_ne (Finset.notMem_singleton.mp hn)
  have hz : (⟨bosonicFockVac m n, hsec n⟩ : sectorDeltaHalfDomain hm n) = 0 := Subtype.ext h0
  change ‖sectorDeltaHalf hm n ⟨bosonicFockVac m n, hsec n⟩‖ ^ 2 = 0
  rw [hz, map_zero, norm_zero, zero_pow two_ne_zero]

theorem fockDeltaHalf_vac {m : ℝ} (hm : 0 < m) :
    fockDeltaHalf hm ⟨bosonicFockVac m, bosonicFockVac_mem_deltaHalfDomain hm⟩ = bosonicFockVac m := by
  refine lp.ext (funext fun n => ?_)
  rw [fockDeltaHalf_apply hm ⟨bosonicFockVac m, bosonicFockVac_mem_deltaHalfDomain hm⟩ n]
  cases n with
  | zero =>
    refine Subtype.ext ((rapidityFourierN hm 0).injective (Lp.ext ?_))
    filter_upwards [rapidityFourierN_sectorWeightOp hm 0 (fockWeight 0) (fockWeight_permE3N 0)
      ⟨bosonicFockVac m 0, (bosonicFockVac_mem_deltaHalfDomain hm).1 0⟩] with ξ hξ
    rw [hξ, fockWeight_zero, Complex.ofReal_one, one_mul]
  | succ k =>
    have h0 : bosonicFockVac m (k + 1) = 0 := DFinsupp.single_eq_of_ne (Nat.succ_ne_zero k)
    have hz : (⟨bosonicFockVac m (k + 1), (bosonicFockVac_mem_deltaHalfDomain hm).1 (k + 1)⟩ :
        sectorDeltaHalfDomain hm (k + 1)) = 0 := Subtype.ext h0
    dsimp only; rw [hz, map_zero, h0]

theorem wedgeConjFock_deltaHalf_vac {m : ℝ} (hm : 0 < m) :
    wedgeConjFock hm (fockDeltaHalf hm ⟨bosonicFockVac m, bosonicFockVac_mem_deltaHalfDomain hm⟩) =
      bosonicFockVac m := by
  rw [fockDeltaHalf_vac, wedgeConjFock_vac]

/-- **Creation Operator Intertwining with `Δ^{1/2}`:**
`Δ_{n+1}^{1/2} (a†(ψ) f) = a†(δ^{1/2} ψ) (Δ_n^{1/2} f)`. -/
theorem sectorDeltaHalf_createSector {m : ℝ} (hm : 0 < m) {n : ℕ}
    (ψ : deltaOneHalfDomain hm) (f : sectorDeltaHalfDomain hm n) :
    ∃ hcr : createSector (onShellMeasure m) true ψ.1 f.1 ∈ sectorDeltaHalfDomain hm (n + 1),
      sectorDeltaHalf hm (n + 1) ⟨createSector (onShellMeasure m) true ψ.1 f.1, hcr⟩ =
        createSector (onShellMeasure m) true (deltaOneHalf hm ψ) (sectorDeltaHalf hm n f) := by
  have hae : (fun ξ : E3N (n + 1) => (fockWeight (n + 1) ξ : ℂ) *
      rapidityFourierN hm (n + 1) (createSector (onShellMeasure m) true ψ.1 f.1).1 ξ) =ᵐ[volume]
      rapidityFourierN hm (n + 1)
        (createSector (onShellMeasure m) true (deltaOneHalf hm ψ) (sectorDeltaHalf hm n f)).1 := by
    have hfin (g₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))))
        (g₂ : Lp ℂ 2 (volume : Measure (E3N n))) (s : Finset (Fin (n + 1))) :
        (((∑ k ∈ s, tensorE3N k g₁ g₂ : Lp ℂ 2 (volume : Measure (E3N (n + 1)))) : E3N (n + 1) → ℂ)) =ᵐ[volume]
          fun ξ => ∑ k ∈ s, g₁ (evalE3N k ξ) * g₂ (succAboveE3N k ξ) := by
      induction s using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (E3N (n + 1)))] with ξ _; simp [Finset.sum_empty]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (tensorE3N a g₁ g₂) _, tensorE3N_coeFn a g₁ g₂, ih] with ξ h1 h2 h3
        rw [h1, Pi.add_apply, h2, h3, Finset.sum_insert ha]
    rw [rapidityFourierN_createSector hm ψ.1 f.1, rapidityFourierN_createSector hm (deltaOneHalf hm ψ) (sectorDeltaHalf hm n f)]
    filter_upwards [Lp.coeFn_smul (((Real.sqrt (n + 1) : ℝ)⁻¹ : ℝ) : ℂ)
        (∑ k : Fin (n + 1), tensorE3N k (rapidityFourier1 hm ψ.1) (rapidityFourierN hm n f.1.1)),
      Lp.coeFn_smul (((Real.sqrt (n + 1) : ℝ)⁻¹ : ℝ) : ℂ)
        (∑ k : Fin (n + 1), tensorE3N k (rapidityFourier1 hm (deltaOneHalf hm ψ))
          (rapidityFourierN hm n (sectorDeltaHalf hm n f).1)),
      hfin (rapidityFourier1 hm ψ.1) (rapidityFourierN hm n f.1.1) Finset.univ,
      hfin (rapidityFourier1 hm (deltaOneHalf hm ψ)) (rapidityFourierN hm n (sectorDeltaHalf hm n f).1) Finset.univ,
      ae_all_iff.mpr fun k : Fin (n + 1) =>
        ((Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).comp
          (measurePreserving_splitE3N k).quasiMeasurePreserving).ae_eq_comp (rapidityFourier1_deltaOneHalf hm ψ),
      ae_all_iff.mpr fun k : Fin (n + 1) =>
        ((Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).comp
          (measurePreserving_splitE3N k).quasiMeasurePreserving).ae_eq_comp
            (rapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) f)] with
      ξ hs1 hs2 hsum1 hsum2 hψk hfk
    rw [hs1, hs2, Pi.smul_apply, Pi.smul_apply, hsum1, hsum2, smul_eq_mul, smul_eq_mul,
      mul_left_comm, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun k _ => ?_
    have hψk' : rapidityFourier1 hm (deltaOneHalf hm ψ) (evalE3N k ξ) =
        (deltaOneHalfWeight (evalE3N k ξ) : ℂ) * rapidityFourier1 hm ψ.1 (evalE3N k ξ) := hψk k
    have hfk' : rapidityFourierN hm n (sectorDeltaHalf hm n f).1 (succAboveE3N k ξ) =
        (fockWeight n (succAboveE3N k ξ) : ℂ) * rapidityFourierN hm n f.1.1 (succAboveE3N k ξ) := hfk k
    rw [hψk', hfk', fockWeight_split k ξ, Complex.ofReal_mul]; ring
  have hcr : createSector (onShellMeasure m) true ψ.1 f.1 ∈ sectorDeltaHalfDomain hm (n + 1) :=
    (Lp.memLp (rapidityFourierN hm (n + 1)
      (createSector (onShellMeasure m) true (deltaOneHalf hm ψ) (sectorDeltaHalf hm n f)).1)).ae_eq hae.symm
  exact ⟨hcr, Subtype.ext ((rapidityFourierN hm (n + 1)).injective (Lp.ext
    ((rapidityFourierN_sectorWeightOp hm (n + 1) (fockWeight (n + 1)) (fockWeight_permE3N (n + 1)) ⟨_, hcr⟩).trans hae)))⟩

lemma sectorWedgeConj_createSector {m : ℝ} (hm : 0 < m) {n : ℕ}
    (ψ : Lp ℂ 2 (onShellMeasure m)) (f : SectorLp (onShellMeasure m) true n) :
    sectorWedgeConj hm (n + 1) (createSector (onShellMeasure m) true ψ f) =
      createSector (onShellMeasure m) true (wedgeConjOneParticle hm ψ) (sectorWedgeConj hm n f) := by
  change sectorConj (onShellMeasure m) (n + 1)
      (fockSectorUnitary hm (n + 1) ⟨rotX1PiSL2C, 0⟩ (createSector (onShellMeasure m) true ψ f)) = _
  rw [fockSectorUnitary_createSector]
  apply Subtype.ext; apply Lp.ext
  have hcr1 : (createSector (onShellMeasure m) true (scalarOneParticleUnitary hm ⟨rotX1PiSL2C, 0⟩ ψ)
      (fockSectorUnitary hm n ⟨rotX1PiSL2C, 0⟩ f)).1 =ᵐ[prodMeasure (onShellMeasure m) (n + 1)]
      createRaw (onShellMeasure m) true (scalarOneParticleUnitary hm ⟨rotX1PiSL2C, 0⟩ ψ)
        (fockSectorUnitary hm n ⟨rotX1PiSL2C, 0⟩ f).1 := by
    dsimp only [createSector, LinearMap.coe_mk, AddHom.coe_mk]; exact MemLp.coeFn_toLp _
  have hcr2 : (createSector (onShellMeasure m) true (wedgeConjOneParticle hm ψ) (sectorWedgeConj hm n f)).1
      =ᵐ[prodMeasure (onShellMeasure m) (n + 1)]
      createRaw (onShellMeasure m) true (wedgeConjOneParticle hm ψ) (sectorWedgeConj hm n f).1 := by
    dsimp only [createSector, LinearMap.coe_mk, AddHom.coe_mk]; exact MemLp.coeFn_toLp _
  filter_upwards [lpConj_coeFn (prodMeasure (onShellMeasure m) (n + 1)) _, hcr1, hcr2,
    ae_all_iff.mpr fun k : Fin (n + 1) =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin (n + 1) => onShellMeasure m) k).ae
        (lpConj_coeFn (onShellMeasure m) (scalarOneParticleUnitary hm ⟨rotX1PiSL2C, 0⟩ ψ)),
    ae_all_iff.mpr fun k : Fin (n + 1) =>
      ((Measure.quasiMeasurePreserving_snd (μ := onShellMeasure m) (ν := prodMeasure (onShellMeasure m) n)).comp
        (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => onShellMeasure m) k).quasiMeasurePreserving).ae_eq_comp
          (lpConj_coeFn (prodMeasure (onShellMeasure m) n) (fockSectorUnitary hm n ⟨rotX1PiSL2C, 0⟩ f).1)] with
    q h1 h2 h3 hψk hfk
  rw [show (sectorConj (onShellMeasure m) (n + 1) _).1 q = _ from h1, h2, h3]
  unfold createRaw; simp only [statSign, ↓reduceIte, one_pow, one_mul]
  rw [Complex.star_def, map_mul, map_inv₀, Complex.conj_ofReal, map_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ => ?_
  have hψk' : (wedgeConjOneParticle hm ψ) (q k) = (starRingEnd ℂ) (scalarOneParticleUnitary hm ⟨rotX1PiSL2C, 0⟩ ψ (q k)) := hψk k
  have hfk' : (sectorWedgeConj hm n f).1 (q ∘ k.succAbove) =
      (starRingEnd ℂ) ((fockSectorUnitary hm n ⟨rotX1PiSL2C, 0⟩ f).1 (q ∘ k.succAbove)) := hfk k
  rw [hψk', hfk', map_mul]

/-- **Creation Intertwining with `J · Δ^{1/2}`:**
`J_{n+1} Δ_{n+1}^{1/2} (a†(ψ) f) = a†(j₁ δ^{1/2} ψ) (J_n Δ_n^{1/2} f)`. -/
theorem sectorWedgeConj_deltaHalf_createSector {m : ℝ} (hm : 0 < m) {n : ℕ}
    (ψ : deltaOneHalfDomain hm) (f : sectorDeltaHalfDomain hm n) :
    ∃ hcr : createSector (onShellMeasure m) true ψ.1 f.1 ∈ sectorDeltaHalfDomain hm (n + 1),
      sectorWedgeConj hm (n + 1)
          (sectorDeltaHalf hm (n + 1) ⟨createSector (onShellMeasure m) true ψ.1 f.1, hcr⟩) =
        createSector (onShellMeasure m) true
          (wedgeConjOneParticle hm (deltaOneHalf hm ψ))
          (sectorWedgeConj hm n (sectorDeltaHalf hm n f)) := by
  obtain ⟨hcr, heq⟩ := sectorDeltaHalf_createSector hm ψ f
  exact ⟨hcr, by rw [heq, sectorWedgeConj_createSector]⟩

end
end SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
