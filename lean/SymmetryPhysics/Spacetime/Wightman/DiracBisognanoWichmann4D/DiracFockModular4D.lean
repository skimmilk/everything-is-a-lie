/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D.DiracFockWeight4D
import SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D.DiracCAROps4D

/-!
# Full Fermionic Fock-Space Modular Operator `Δ^{1/2}`, `Δ^{-1/2}`, `Δ^{it}`, and Creation Intertwining

Instantiates `diracFockWeightOp` for the second-quantized Dirac modular operator
`diracFockDeltaHalf hm` (`Δ^{1/2}`) and its inverse `diracFockDeltaInvHalf hm` (`Δ^{-1/2}`) on
`FermionicFockHilbert m`, together with the boost modular group
`diracFockDeltaIt hm t := diracBoostFock hm (-2 * Real.pi * t)` (`Δ^{it}`):

1. **Self-Adjointness, Positivity & Closedness:** `Δ^{1/2}` and `Δ^{-1/2}` are closed, positive,
   injective, self-adjoint operators on `FermionicFockHilbert m`, and `J · Δ^{±1/2}` have closed graphs.
2. **Exact `J` and `Δ^{it}` Intertwining:** `J Δ^{1/2} = Δ^{-1/2} J`, `J Δ^{-1/2} = Δ^{1/2} J`,
   and `Δ^{it}` preserves `dom(Δ^{1/2})` and commutes with `Δ^{1/2}`.
3. **Vacuum & Fermionic Creation Intertwining:** `Δ^{1/2} Ω = Ω`, `J Δ^{1/2} Ω = Ω`,
   `Δ_{n+1}^{1/2} (c†(ψ) f) = c†(δ₁^{1/2} ψ) (Δ_n^{1/2} f)`, and on all of `FermionicFockHilbert m`,
   `J Δ^{1/2} (c†(ψ) Φ) = c†(J₁ δ₁^{1/2} ψ) ((-1)^F (J Δ^{1/2} Φ))`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Set
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: `Δ^{1/2}`, `Δ^{-1/2}`, `Δ^{it}`, Self-Adjointness & Closed Graph -/

abbrev diracSectorDeltaHalfDomain {m : ℝ} (hm : 0 < m) (n : ℕ) :=
  diracSectorWeightDomain hm n (fockWeight n)
abbrev diracSectorDeltaHalf {m : ℝ} (hm : 0 < m) (n : ℕ) :
    diracSectorDeltaHalfDomain hm n →ₗ[ℂ] SectorLp (diracModeMeasure m) false n :=
  diracSectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n)

abbrev diracSectorDeltaInvHalfDomain {m : ℝ} (hm : 0 < m) (n : ℕ) :=
  diracSectorWeightDomain hm n (fun ξ => (fockWeight n ξ)⁻¹)
abbrev diracSectorDeltaInvHalf {m : ℝ} (hm : 0 < m) (n : ℕ) :
    diracSectorDeltaInvHalfDomain hm n →ₗ[ℂ] SectorLp (diracModeMeasure m) false n :=
  diracSectorWeightOp hm n (fun ξ => (fockWeight n ξ)⁻¹) (fun σ ξ => congr_arg Inv.inv (fockWeight_permE3N n σ ξ))

/-- Boost modular group `Δ^{it} := U(Λ₁(-2π t))` on `FermionicFockHilbert m`. -/
def diracFockDeltaIt {m : ℝ} (hm : 0 < m) (t : ℝ) :
    FermionicFockHilbert m ≃ₗᵢ[ℂ] FermionicFockHilbert m :=
  diracBoostFock hm (-2 * Real.pi * t)

lemma diracFockDeltaIt_zero {m : ℝ} (hm : 0 < m) (Ψ : FermionicFockHilbert m) :
    diracFockDeltaIt hm 0 Ψ = Ψ :=
  (congr_arg (fun s => diracBoostFock hm s Ψ) (mul_zero (-2 * Real.pi))).trans (diracBoostFock_zero hm Ψ)
lemma diracFockDeltaIt_add {m : ℝ} (hm : 0 < m) (s t : ℝ) (Ψ : FermionicFockHilbert m) :
    diracFockDeltaIt hm (s + t) Ψ = diracFockDeltaIt hm s (diracFockDeltaIt hm t Ψ) :=
  (congr_arg (fun r => diracBoostFock hm r Ψ) (by ring : -2 * Real.pi * (s + t) = -2 * Real.pi * s + -2 * Real.pi * t)).trans
    (diracBoostFock_add hm (-2 * Real.pi * s) (-2 * Real.pi * t) Ψ)
lemma diracFockDeltaIt_vac {m : ℝ} (hm : 0 < m) (t : ℝ) :
    diracFockDeltaIt hm t (fermionicFockVac m) = fermionicFockVac m := diracBoostFock_vac hm _
lemma diracWedgeConjFock_comm_fockDeltaIt {m : ℝ} (hm : 0 < m) (t : ℝ) (Ψ : FermionicFockHilbert m) :
    diracWedgeConjFock hm (diracFockDeltaIt hm t Ψ) = diracFockDeltaIt hm t (diracWedgeConjFock hm Ψ) :=
  diracWedgeConjFock_comm_boost hm _ Ψ

/-- Full fermionic Fock-space modular operator `Δ^{1/2}` and its inverse `Δ^{-1/2}`. -/
abbrev diracFockDeltaHalfDomain {m : ℝ} (hm : 0 < m) : Submodule ℂ (FermionicFockHilbert m) :=
  diracFockWeightDomain hm fockWeight fockWeight_permE3N
def diracFockDeltaHalf {m : ℝ} (hm : 0 < m) : diracFockDeltaHalfDomain hm →ₗ[ℂ] FermionicFockHilbert m :=
  diracFockWeightOp hm fockWeight fockWeight_permE3N

abbrev diracFockDeltaInvHalfDomain {m : ℝ} (hm : 0 < m) : Submodule ℂ (FermionicFockHilbert m) :=
  diracFockWeightDomain hm (fun n ξ => (fockWeight n ξ)⁻¹) (fun n σ ξ => congr_arg Inv.inv (fockWeight_permE3N n σ ξ))
def diracFockDeltaInvHalf {m : ℝ} (hm : 0 < m) : diracFockDeltaInvHalfDomain hm →ₗ[ℂ] FermionicFockHilbert m :=
  diracFockWeightOp hm (fun n ξ => (fockWeight n ξ)⁻¹) (fun n σ ξ => congr_arg Inv.inv (fockWeight_permE3N n σ ξ))

lemma diracFockDeltaHalf_apply {m : ℝ} (hm : 0 < m) (Φ : diracFockDeltaHalfDomain hm) (n : ℕ) :
    diracFockDeltaHalf hm Φ n = diracSectorDeltaHalf hm n ⟨Φ.1 n, Φ.2.1 n⟩ := rfl
lemma diracFockDeltaInvHalf_apply {m : ℝ} (hm : 0 < m) (Φ : diracFockDeltaInvHalfDomain hm) (n : ℕ) :
    diracFockDeltaInvHalf hm Φ n = diracSectorDeltaInvHalf hm n ⟨Φ.1 n, Φ.2.1 n⟩ := rfl

theorem diracFockDeltaHalf_symm {m : ℝ} (hm : 0 < m) (Φ Ψ : diracFockDeltaHalfDomain hm) :
    ⟪diracFockDeltaHalf hm Φ, Ψ.1⟫_ℂ = ⟪Φ.1, diracFockDeltaHalf hm Ψ⟫_ℂ :=
  diracFockWeightOp_symm hm fockWeight fockWeight_permE3N Φ Ψ
theorem diracFockDeltaHalf_nonneg {m : ℝ} (hm : 0 < m) (Φ : diracFockDeltaHalfDomain hm) :
    0 ≤ (⟪Φ.1, diracFockDeltaHalf hm Φ⟫_ℂ).re :=
  diracFockWeightOp_nonneg hm fockWeight fockWeight_pos fockWeight_permE3N Φ
theorem diracFockDeltaHalf_injective {m : ℝ} (hm : 0 < m) : Function.Injective (diracFockDeltaHalf hm) :=
  diracFockWeightOp_injective hm fockWeight fockWeight_pos fockWeight_permE3N
theorem diracFockDeltaHalf_selfAdjoint {m : ℝ} (hm : 0 < m) {y z : FermionicFockHilbert m}
    (h : ∀ u : diracFockDeltaHalfDomain hm, ⟪diracFockDeltaHalf hm u, y⟫_ℂ = ⟪u.1, z⟫_ℂ) :
    ∃ hy : y ∈ diracFockDeltaHalfDomain hm, diracFockDeltaHalf hm ⟨y, hy⟩ = z :=
  diracFockWeightOp_selfAdjoint hm fockWeight continuous_fockWeight fockWeight_permE3N h
theorem diracFockDeltaHalf_closed {m : ℝ} (hm : 0 < m) :
    IsClosed { p : FermionicFockHilbert m × FermionicFockHilbert m |
      ∃ h : p.1 ∈ diracFockDeltaHalfDomain hm, diracFockDeltaHalf hm ⟨p.1, h⟩ = p.2 } :=
  diracFockWeightOp_closed hm fockWeight continuous_fockWeight fockWeight_permE3N
theorem diracFockDeltaInvHalf_closed {m : ℝ} (hm : 0 < m) :
    IsClosed { p : FermionicFockHilbert m × FermionicFockHilbert m |
      ∃ h : p.1 ∈ diracFockDeltaInvHalfDomain hm, diracFockDeltaInvHalf hm ⟨p.1, h⟩ = p.2 } :=
  diracFockWeightOp_closed hm (fun n ξ => (fockWeight n ξ)⁻¹)
    (fun n => (continuous_fockWeight n).inv₀ fun ξ => (fockWeight_pos n ξ).ne')
    (fun n σ ξ => congr_arg Inv.inv (fockWeight_permE3N n σ ξ))
theorem diracWedgeConjFock_deltaHalf_closed {m : ℝ} (hm : 0 < m) :
    IsClosed { p : FermionicFockHilbert m × FermionicFockHilbert m |
      ∃ h : p.1 ∈ diracFockDeltaHalfDomain hm, diracWedgeConjFock hm (diracFockDeltaHalf hm ⟨p.1, h⟩) = p.2 } :=
  diracWedgeConjFock_fockWeightOp_closed hm fockWeight continuous_fockWeight fockWeight_permE3N
theorem diracWedgeConjFock_deltaInvHalf_closed {m : ℝ} (hm : 0 < m) :
    IsClosed { p : FermionicFockHilbert m × FermionicFockHilbert m |
      ∃ h : p.1 ∈ diracFockDeltaInvHalfDomain hm, diracWedgeConjFock hm (diracFockDeltaInvHalf hm ⟨p.1, h⟩) = p.2 } :=
  diracWedgeConjFock_fockWeightOp_closed hm (fun n ξ => (fockWeight n ξ)⁻¹)
    (fun n => (continuous_fockWeight n).inv₀ fun ξ => (fockWeight_pos n ξ).ne')
    (fun n σ ξ => congr_arg Inv.inv (fockWeight_permE3N n σ ξ))

/-! ### Section 2: Sectorwise & Full-Fock Intertwining with `Δ^{it}`, `J`, Vacuum, and `c†(ψ)` -/

lemma diracRapidityFourierN_fockDeltaIt {m : ℝ} (hm : 0 < m) (n : ℕ) (t : ℝ)
    (Ψ : FermionicFockHilbert m) (bs : Fin n → Bool × Fin 2) :
    (diracRapidityFourierN hm n (diracFockDeltaIt hm t Ψ n).1 bs : E3N n → ℂ) =ᵐ[volume]
      fun ξ => Complex.exp (((4 * Real.pi ^ 2 * t * totalRapDual n ξ : ℝ) : ℂ) * I) *
        diracRapidityFourierN hm n (Ψ n).1 bs ξ :=
  diracRapidityFourierN_deltaIt hm n t (Ψ n).1 bs

private lemma diracSectorDeltaHalf_deltaIt_sector {m : ℝ} (hm : 0 < m) (n : ℕ) (t : ℝ)
    {f : SectorLp (diracModeMeasure m) false n} (hf : f ∈ diracSectorDeltaHalfDomain hm n) :
    ∃ hft : diracSectorUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ f ∈ diracSectorDeltaHalfDomain hm n,
      diracSectorDeltaHalf hm n ⟨diracSectorUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ f, hft⟩ =
        diracSectorUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ (diracSectorDeltaHalf hm n ⟨f, hf⟩) := by
  have hft : diracSectorUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ f ∈ diracSectorDeltaHalfDomain hm n := fun bs =>
    (hf bs).norm.mono'
      ((Complex.continuous_ofReal.comp (continuous_fockWeight n)).aestronglyMeasurable.mul (Lp.aestronglyMeasurable _))
      ((diracRapidityFourierN_deltaIt hm n t f.1 bs).mono fun ξ hξ => by
        change ‖(fockWeight n ξ : ℂ) *
            diracRapidityFourierN hm n (diracLpUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ f.1) bs ξ‖ ≤
          ‖(fockWeight n ξ : ℂ) * diracRapidityFourierN hm n f.1 bs ξ‖
        rw [hξ]; dsimp only
        rw [← mul_assoc, mul_comm ((fockWeight n ξ : ℂ)), mul_assoc, norm_mul,
          Complex.norm_exp_ofReal_mul_I, one_mul])
  refine ⟨hft, Subtype.ext ((diracRapidityFourierN hm n).injective (by
    ext bs : 1; apply Lp.ext
    filter_upwards [diracRapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) ⟨_, hft⟩ bs,
      diracRapidityFourierN_deltaIt hm n t f.1 bs,
      diracRapidityFourierN_deltaIt hm n t (diracSectorDeltaHalf hm n ⟨f, hf⟩).1 bs,
      diracRapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) ⟨f, hf⟩ bs] with ξ h1 h2 h3 h4
    rw [h1]
    change (fockWeight n ξ : ℂ) *
        diracRapidityFourierN hm n (diracLpUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ f.1) bs ξ =
      diracRapidityFourierN hm n (diracLpUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩
        (diracSectorDeltaHalf hm n ⟨f, hf⟩).1) bs ξ
    rw [h2, h3, h4]; ring))⟩

lemma diracFockDeltaIt_mem_deltaHalfDomain {m : ℝ} (hm : 0 < m) (t : ℝ) {Φ : FermionicFockHilbert m}
    (hΦ : Φ ∈ diracFockDeltaHalfDomain hm) : diracFockDeltaIt hm t Φ ∈ diracFockDeltaHalfDomain hm := by
  have hsec (n : ℕ) : diracFockDeltaIt hm t Φ n ∈ diracSectorDeltaHalfDomain hm n :=
    (diracSectorDeltaHalf_deltaIt_sector hm n t (hΦ.1 n)).1
  refine ⟨hsec, hΦ.2.congr fun n => ?_⟩
  have heq : diracSectorDeltaHalf hm n ⟨diracFockDeltaIt hm t Φ n, hsec n⟩ =
      diracSectorUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ (diracSectorDeltaHalf hm n ⟨Φ n, hΦ.1 n⟩) :=
    (diracSectorDeltaHalf_deltaIt_sector hm n t (hΦ.1 n)).2
  exact ((diracSectorUnitary hm n _).norm_map _).symm.trans (congr_arg norm heq.symm) |> fun hn => congr_arg (· ^ 2) hn

lemma diracFockDeltaHalf_fockDeltaIt {m : ℝ} (hm : 0 < m) (t : ℝ) (Φ : diracFockDeltaHalfDomain hm) :
    diracFockDeltaHalf hm ⟨diracFockDeltaIt hm t Φ.1, diracFockDeltaIt_mem_deltaHalfDomain hm t Φ.2⟩ =
      diracFockDeltaIt hm t (diracFockDeltaHalf hm Φ) :=
  lp.ext (funext fun n => (diracSectorDeltaHalf_deltaIt_sector hm n t (Φ.2.1 n)).2)

private lemma diracSectorWedgeConj_deltaHalf_sector {m : ℝ} (hm : 0 < m) (n : ℕ)
    {f : SectorLp (diracModeMeasure m) false n} (hf : f ∈ diracSectorDeltaHalfDomain hm n) :
    ∃ hJ : diracSectorWedgeConj hm n f ∈ diracSectorDeltaInvHalfDomain hm n,
      diracSectorDeltaInvHalf hm n ⟨diracSectorWedgeConj hm n f, hJ⟩ =
        diracSectorWedgeConj hm n (diracSectorDeltaHalf hm n ⟨f, hf⟩) := by
  have hJ : diracSectorWedgeConj hm n f ∈ diracSectorDeltaInvHalfDomain hm n := fun bs => by
    let bs' : Fin n → Bool × Fin 2 := fun k => (!(bs k).1, (bs k).2 + 1)
    have h1 : MemLp (fun ξ : E3N n => diracKleinTwistPhase n *
        star ((fockWeight n (flipCoord0N n ξ) : ℂ) * diracRapidityFourierN hm n f.1 bs' (flipCoord0N n ξ))) 2 volume :=
      (((hf bs').comp_measurePreserving (flipCoord0N n).measurePreserving).star).const_mul (diracKleinTwistPhase n)
    refine h1.ae_eq ?_
    filter_upwards [diracRapidityFourierN_wedgeConj hm n f bs] with ξ hξ
    change diracKleinTwistPhase n * star ((fockWeight n (flipCoord0N n ξ) : ℂ) * diracRapidityFourierN hm n f.1 bs' (flipCoord0N n ξ)) =
      (((fockWeight n ξ)⁻¹ : ℝ) : ℂ) * diracRapidityFourierN hm n (diracSectorWedgeConj hm n f).1 bs ξ
    rw [hξ, star_mul', Complex.star_def, Complex.conj_ofReal, fockWeight_flipCoord0N]; ring
  refine ⟨hJ, Subtype.ext ((diracRapidityFourierN hm n).injective (by
    ext bs : 1; apply Lp.ext
    let bs' : Fin n → Bool × Fin 2 := fun k => (!(bs k).1, (bs k).2 + 1)
    filter_upwards [diracRapidityFourierN_sectorWeightOp hm n (fun ξ => (fockWeight n ξ)⁻¹) _ ⟨_, hJ⟩ bs,
      diracRapidityFourierN_wedgeConj hm n f bs,
      diracRapidityFourierN_wedgeConj hm n (diracSectorDeltaHalf hm n ⟨f, hf⟩) bs,
      (flipCoord0N n).measurePreserving.quasiMeasurePreserving.ae_eq_comp
        (diracRapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) ⟨f, hf⟩ bs')] with ξ h1 h2 h3 h4
    simp only [Function.comp_apply] at h4
    rw [h1, h3, h4, star_mul', Complex.star_def, Complex.conj_ofReal, fockWeight_flipCoord0N, h2]
    dsimp only [bs']; rw [Complex.star_def]; ring))⟩

lemma diracWedgeConjFock_mem_deltaInvHalfDomain {m : ℝ} (hm : 0 < m) {Φ : FermionicFockHilbert m}
    (hΦ : Φ ∈ diracFockDeltaHalfDomain hm) : diracWedgeConjFock hm Φ ∈ diracFockDeltaInvHalfDomain hm := by
  have hsec (n : ℕ) : diracWedgeConjFock hm Φ n ∈ diracSectorDeltaInvHalfDomain hm n :=
    (diracSectorWedgeConj_deltaHalf_sector hm n (hΦ.1 n)).1
  refine ⟨hsec, hΦ.2.congr fun n => ?_⟩
  have heq : diracSectorDeltaInvHalf hm n ⟨diracWedgeConjFock hm Φ n, hsec n⟩ =
      diracSectorWedgeConj hm n (diracSectorDeltaHalf hm n ⟨Φ n, hΦ.1 n⟩) :=
    (diracSectorWedgeConj_deltaHalf_sector hm n (hΦ.1 n)).2
  exact ((diracSectorWedgeConj hm n).norm_map _).symm.trans (congr_arg norm heq.symm) |> fun hn => congr_arg (· ^ 2) hn

lemma diracWedgeConjFock_deltaHalf_eq {m : ℝ} (hm : 0 < m) (Φ : diracFockDeltaHalfDomain hm) :
    diracWedgeConjFock hm (diracFockDeltaHalf hm Φ) =
      diracFockDeltaInvHalf hm ⟨diracWedgeConjFock hm Φ.1, diracWedgeConjFock_mem_deltaInvHalfDomain hm Φ.2⟩ :=
  lp.ext (funext fun n => (diracSectorWedgeConj_deltaHalf_sector hm n (Φ.2.1 n)).2.symm)

private lemma diracSectorWedgeConj_deltaInvHalf_sector {m : ℝ} (hm : 0 < m) (n : ℕ)
    {f : SectorLp (diracModeMeasure m) false n} (hf : f ∈ diracSectorDeltaInvHalfDomain hm n) :
    ∃ hJ : diracSectorWedgeConj hm n f ∈ diracSectorDeltaHalfDomain hm n,
      diracSectorDeltaHalf hm n ⟨diracSectorWedgeConj hm n f, hJ⟩ =
        diracSectorWedgeConj hm n (diracSectorDeltaInvHalf hm n ⟨f, hf⟩) := by
  have hJ : diracSectorWedgeConj hm n f ∈ diracSectorDeltaHalfDomain hm n := fun bs => by
    let bs' : Fin n → Bool × Fin 2 := fun k => (!(bs k).1, (bs k).2 + 1)
    have h1 : MemLp (fun ξ : E3N n => diracKleinTwistPhase n *
        star ((((fockWeight n (flipCoord0N n ξ))⁻¹ : ℝ) : ℂ) * diracRapidityFourierN hm n f.1 bs' (flipCoord0N n ξ))) 2 volume :=
      (((hf bs').comp_measurePreserving (flipCoord0N n).measurePreserving).star).const_mul (diracKleinTwistPhase n)
    refine h1.ae_eq ?_
    filter_upwards [diracRapidityFourierN_wedgeConj hm n f bs] with ξ hξ
    change diracKleinTwistPhase n * star ((((fockWeight n (flipCoord0N n ξ))⁻¹ : ℝ) : ℂ) * diracRapidityFourierN hm n f.1 bs' (flipCoord0N n ξ)) =
      (fockWeight n ξ : ℂ) * diracRapidityFourierN hm n (diracSectorWedgeConj hm n f).1 bs ξ
    rw [hξ, star_mul', Complex.star_def, Complex.conj_ofReal, fockWeight_flipCoord0N, inv_inv]; ring
  refine ⟨hJ, Subtype.ext ((diracRapidityFourierN hm n).injective (by
    ext bs : 1; apply Lp.ext
    let bs' : Fin n → Bool × Fin 2 := fun k => (!(bs k).1, (bs k).2 + 1)
    filter_upwards [diracRapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) ⟨_, hJ⟩ bs,
      diracRapidityFourierN_wedgeConj hm n f bs,
      diracRapidityFourierN_wedgeConj hm n (diracSectorDeltaInvHalf hm n ⟨f, hf⟩) bs,
      (flipCoord0N n).measurePreserving.quasiMeasurePreserving.ae_eq_comp
        (diracRapidityFourierN_sectorWeightOp hm n (fun ξ => (fockWeight n ξ)⁻¹) _ ⟨f, hf⟩ bs')] with ξ h1 h2 h3 h4
    simp only [Function.comp_apply] at h4
    rw [h1, h3, h4, star_mul', Complex.star_def, Complex.conj_ofReal, fockWeight_flipCoord0N, inv_inv, h2]
    dsimp only [bs']; rw [Complex.star_def]; ring))⟩

lemma diracWedgeConjFock_mem_deltaHalfDomain {m : ℝ} (hm : 0 < m) {Φ : FermionicFockHilbert m}
    (hΦ : Φ ∈ diracFockDeltaInvHalfDomain hm) : diracWedgeConjFock hm Φ ∈ diracFockDeltaHalfDomain hm := by
  have hsec (n : ℕ) : diracWedgeConjFock hm Φ n ∈ diracSectorDeltaHalfDomain hm n :=
    (diracSectorWedgeConj_deltaInvHalf_sector hm n (hΦ.1 n)).1
  refine ⟨hsec, hΦ.2.congr fun n => ?_⟩
  have heq : diracSectorDeltaHalf hm n ⟨diracWedgeConjFock hm Φ n, hsec n⟩ =
      diracSectorWedgeConj hm n (diracSectorDeltaInvHalf hm n ⟨Φ n, hΦ.1 n⟩) :=
    (diracSectorWedgeConj_deltaInvHalf_sector hm n (hΦ.1 n)).2
  exact ((diracSectorWedgeConj hm n).norm_map _).symm.trans (congr_arg norm heq.symm) |> fun hn => congr_arg (· ^ 2) hn

lemma diracWedgeConjFock_deltaInvHalf_eq {m : ℝ} (hm : 0 < m) (Φ : diracFockDeltaInvHalfDomain hm) :
    diracWedgeConjFock hm (diracFockDeltaInvHalf hm Φ) =
      diracFockDeltaHalf hm ⟨diracWedgeConjFock hm Φ.1, diracWedgeConjFock_mem_deltaHalfDomain hm Φ.2⟩ :=
  lp.ext (funext fun n => (diracSectorWedgeConj_deltaInvHalf_sector hm n (Φ.2.1 n)).2.symm)

lemma diracFockDeltaHalf_vac {m : ℝ} (hm : 0 < m) :
    ∃ hvac : fermionicFockVac m ∈ diracFockDeltaHalfDomain hm,
      diracFockDeltaHalf hm ⟨fermionicFockVac m, hvac⟩ = fermionicFockVac m := by
  have hsec (n : ℕ) : fermionicFockVac m n ∈ diracSectorDeltaHalfDomain hm n := by
    cases n with
    | zero =>
      intro bs; refine (Lp.memLp (diracRapidityFourierN hm 0 (fermionicFockVac m 0).1 bs)).ae_eq (ae_of_all _ fun ξ => ?_)
      change diracRapidityFourierN hm 0 (fermionicFockVac m 0).1 bs ξ =
        (fockWeight 0 ξ : ℂ) * diracRapidityFourierN hm 0 (fermionicFockVac m 0).1 bs ξ
      rw [fockWeight_zero, Complex.ofReal_one, one_mul]
    | succ k =>
      have hz : fermionicFockVac m (k + 1) = 0 := by simp [fermionicFockVac, diracVac, fockVac]
      rw [hz]; exact (diracSectorDeltaHalfDomain hm (k + 1)).zero_mem
  have hpt (n : ℕ) : diracSectorDeltaHalf hm n ⟨fermionicFockVac m n, hsec n⟩ = fermionicFockVac m n := by
    cases n with
    | zero =>
      refine Subtype.ext ((diracRapidityFourierN hm 0).injective (by
        ext bs : 1; apply Lp.ext
        filter_upwards [diracRapidityFourierN_sectorWeightOp hm 0 (fockWeight 0) (fockWeight_permE3N 0) ⟨_, hsec 0⟩ bs] with ξ hξ
        rw [hξ, fockWeight_zero, Complex.ofReal_one, one_mul]))
    | succ k =>
      have hz : fermionicFockVac m (k + 1) = 0 := by simp [fermionicFockVac, diracVac, fockVac]
      have hsub : (⟨fermionicFockVac m (k + 1), hsec (k + 1)⟩ : diracSectorDeltaHalfDomain hm (k + 1)) = 0 := Subtype.ext hz
      rw [hsub, map_zero, hz]
  refine ⟨⟨hsec, (fermionicFockHilbert_summable_norm_sq m (fermionicFockVac m)).congr fun n => by rw [hpt n]⟩,
    lp.ext (funext hpt)⟩

private lemma lp_coeFn_altSum_tensorE3N {n : ℕ}
    (g₁ : Fin (n + 1) → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))))
    (g₂ : Fin (n + 1) → Lp ℂ 2 (volume : Measure (E3N n)))
    (s : Finset (Fin (n + 1))) :
    (((∑ k ∈ s, ((-1 : ℂ) ^ (k : ℕ)) • tensorE3N k (g₁ k) (g₂ k) : Lp ℂ 2 (volume : Measure (E3N (n + 1)))) : E3N (n + 1) → ℂ)) =ᵐ[volume]
      fun ξ => ∑ k ∈ s, ((-1 : ℂ) ^ (k : ℕ)) * (g₁ k (evalE3N k ξ) * g₂ k (succAboveE3N k ξ)) := by
  induction s using Finset.induction_on with
  | empty => filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (E3N (n + 1)))] with ξ _; simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    filter_upwards [Lp.coeFn_add (((-1 : ℂ) ^ (a : ℕ)) • tensorE3N a (g₁ a) (g₂ a))
        (∑ k ∈ s, ((-1 : ℂ) ^ (k : ℕ)) • tensorE3N k (g₁ k) (g₂ k)),
      Lp.coeFn_smul ((-1 : ℂ) ^ (a : ℕ)) (tensorE3N a (g₁ a) (g₂ a)),
      tensorE3N_coeFn a (g₁ a) (g₂ a), ih] with ξ hadd hsm ht hs1
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, ht, hs1, Finset.sum_insert ha]

/-- **Sectorwise Fermionic Creation Intertwining with `Δ^{1/2}`:**
`Δ_{n+1}^{1/2} (c†(ψ) f) = c†(δ₁^{1/2} ψ) (Δ_n^{1/2} f)`. -/
theorem diracSectorDeltaHalf_createSector {m : ℝ} (hm : 0 < m) {n : ℕ}
    {ψ : Lp ℂ 2 (diracModeMeasure m)} (hψ : ψ ∈ diracDeltaOneHalfDomain hm)
    {f : SectorLp (diracModeMeasure m) false n} (hf : f ∈ diracSectorDeltaHalfDomain hm n) :
    ∃ hcr : createSector (diracModeMeasure m) false ψ f ∈ diracSectorDeltaHalfDomain hm (n + 1),
      diracSectorDeltaHalf hm (n + 1) ⟨createSector (diracModeMeasure m) false ψ f, hcr⟩ =
        createSector (diracModeMeasure m) false (diracDeltaOneHalf hm ⟨ψ, hψ⟩) (diracSectorDeltaHalf hm n ⟨f, hf⟩) := by
  have hae (bs : Fin (n + 1) → Bool × Fin 2) :
      (fun ξ : E3N (n + 1) => (fockWeight (n + 1) ξ : ℂ) *
        diracRapidityFourierN hm (n + 1) (createSector (diracModeMeasure m) false ψ f).1 bs ξ) =ᵐ[volume]
      diracRapidityFourierN hm (n + 1)
        (createSector (diracModeMeasure m) false (diracDeltaOneHalf hm ⟨ψ, hψ⟩) (diracSectorDeltaHalf hm n ⟨f, hf⟩)).1 bs := by
    rw [diracRapidityFourierN_createSector hm ψ f bs, diracRapidityFourierN_createSector hm _ _ bs]
    let S₁ : Lp ℂ 2 (volume : Measure (E3N (n + 1))) :=
      ∑ k : Fin (n + 1), ((-1 : ℂ) ^ (k : ℕ)) •
        tensorE3N k (diracRapidityFourier1 hm ψ (bs k)) (diracRapidityFourierN hm n f.1 (bs ∘ k.succAbove))
    let S₂ : Lp ℂ 2 (volume : Measure (E3N (n + 1))) :=
      ∑ k : Fin (n + 1), ((-1 : ℂ) ^ (k : ℕ)) •
        tensorE3N k (diracRapidityFourier1 hm (diracDeltaOneHalf hm ⟨ψ, hψ⟩) (bs k))
          (diracRapidityFourierN hm n (diracSectorDeltaHalf hm n ⟨f, hf⟩).1 (bs ∘ k.succAbove))
    filter_upwards [Lp.coeFn_smul (((Real.sqrt (n + 1) : ℝ)⁻¹ : ℝ) : ℂ) S₁,
      Lp.coeFn_smul (((Real.sqrt (n + 1) : ℝ)⁻¹ : ℝ) : ℂ) S₂,
      lp_coeFn_altSum_tensorE3N (fun k => diracRapidityFourier1 hm ψ (bs k))
        (fun k => diracRapidityFourierN hm n f.1 (bs ∘ k.succAbove)) Finset.univ,
      lp_coeFn_altSum_tensorE3N (fun k => diracRapidityFourier1 hm (diracDeltaOneHalf hm ⟨ψ, hψ⟩) (bs k))
        (fun k => diracRapidityFourierN hm n (diracSectorDeltaHalf hm n ⟨f, hf⟩).1 (bs ∘ k.succAbove)) Finset.univ,
      ae_all_iff.mpr fun k : Fin (n + 1) =>
        ((Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).comp
          (measurePreserving_splitE3N k).quasiMeasurePreserving).ae (diracRapidityFourier1_deltaOneHalf hm ⟨ψ, hψ⟩ (bs k)),
      ae_all_iff.mpr fun k : Fin (n + 1) =>
        ((Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).comp
          (measurePreserving_splitE3N k).quasiMeasurePreserving).ae
            (diracRapidityFourierN_sectorWeightOp hm n (fockWeight n) (fockWeight_permE3N n) ⟨f, hf⟩ (bs ∘ k.succAbove))] with
      ξ hs1 hs2 hL hR hψk hfk
    rw [hs1, Pi.smul_apply, smul_eq_mul, hL, hs2, Pi.smul_apply, smul_eq_mul, hR, mul_left_comm, Finset.mul_sum]
    refine congr_arg _ (Finset.sum_congr rfl fun k _ => ?_)
    have hring (w1 w2 w3 s a1 a2 b1 b2 : ℂ) (hw : w1 = w2 * w3) (ha : a2 = w2 * a1) (hb : b2 = w3 * b1) :
        w1 * (s * (a1 * b1)) = s * (a2 * b2) := by rw [hw, ha, hb]; ring
    exact hring _ _ _ _ _ _ _ _
      ((congr_arg Complex.ofReal (fockWeight_split k ξ)).trans (Complex.ofReal_mul _ _))
      (hψk k) (hfk k)
  have hcr : createSector (diracModeMeasure m) false ψ f ∈ diracSectorDeltaHalfDomain hm (n + 1) :=
    fun bs => (Lp.memLp _).ae_eq (hae bs).symm
  refine ⟨hcr, Subtype.ext ((diracRapidityFourierN hm (n + 1)).injective (by
    ext bs : 1; apply Lp.ext
    exact (diracRapidityFourierN_sectorWeightOp hm (n + 1) (fockWeight (n + 1)) (fockWeight_permE3N (n + 1)) ⟨_, hcr⟩ bs).trans (hae bs)))⟩

lemma diracFockDeltaHalf_fermiCreateCLM {m : ℝ} (hm : 0 < m)
    {ψ : Lp ℂ 2 (diracModeMeasure m)} (hψ : ψ ∈ diracDeltaOneHalfDomain hm)
    {Φ : FermionicFockHilbert m} (hΦ : Φ ∈ diracFockDeltaHalfDomain hm) :
    ∃ hcr : fermiCreateCLM m ψ Φ ∈ diracFockDeltaHalfDomain hm,
      diracFockDeltaHalf hm ⟨fermiCreateCLM m ψ Φ, hcr⟩ =
        fermiCreateCLM m (diracDeltaOneHalf hm ⟨ψ, hψ⟩) (diracFockDeltaHalf hm ⟨Φ, hΦ⟩) := by
  let ψ' : Lp ℂ 2 (diracModeMeasure m) := diracDeltaOneHalf hm ⟨ψ, hψ⟩
  let Φ' : FermionicFockHilbert m := diracFockDeltaHalf hm ⟨Φ, hΦ⟩
  have hsec (n : ℕ) : fermiCreateCLM m ψ Φ n ∈ diracSectorDeltaHalfDomain hm n := by
    cases n with
    | zero => exact (fermiCreateCLM_apply_zero m ψ Φ).symm ▸ (diracSectorDeltaHalfDomain hm 0).zero_mem
    | succ k => exact (fermiCreateCLM_apply_succ m ψ Φ k).symm ▸ (diracSectorDeltaHalf_createSector hm hψ (hΦ.1 k)).1
  have hpt (n : ℕ) : diracSectorDeltaHalf hm n ⟨fermiCreateCLM m ψ Φ n, hsec n⟩ = fermiCreateCLM m ψ' Φ' n := by
    cases n with
    | zero =>
      have hz : (⟨fermiCreateCLM m ψ Φ 0, hsec 0⟩ : diracSectorDeltaHalfDomain hm 0) = 0 :=
        Subtype.ext (fermiCreateCLM_apply_zero m ψ Φ)
      exact (congr_arg (diracSectorDeltaHalf hm 0) hz).trans
        ((map_zero _).trans (fermiCreateCLM_apply_zero m ψ' Φ').symm)
    | succ k =>
      have hsub : (⟨fermiCreateCLM m ψ Φ (k + 1), hsec (k + 1)⟩ : diracSectorDeltaHalfDomain hm (k + 1)) =
          ⟨createSector (diracModeMeasure m) false ψ (Φ k), (diracSectorDeltaHalf_createSector hm hψ (hΦ.1 k)).1⟩ :=
        Subtype.ext (fermiCreateCLM_apply_succ m ψ Φ k)
      have hΦ'k : Φ' k = diracSectorDeltaHalf hm k ⟨Φ k, hΦ.1 k⟩ := rfl
      exact (congr_arg (diracSectorDeltaHalf hm (k + 1)) hsub).trans <|
        (diracSectorDeltaHalf_createSector hm hψ (hΦ.1 k)).2.trans <|
          (congr_arg (createSector (diracModeMeasure m) false ψ') hΦ'k.symm).trans
            (fermiCreateCLM_apply_succ m ψ' Φ' k).symm
  have hsum : Summable fun n : ℕ => ‖diracSectorDeltaHalf hm n ⟨fermiCreateCLM m ψ Φ n, hsec n⟩‖ ^ 2 :=
    (fermionicFockHilbert_summable_norm_sq m (fermiCreateCLM m ψ' Φ')).congr fun n =>
      congr_arg (fun v : SectorLp (diracModeMeasure m) false n => ‖v‖ ^ 2) (hpt n).symm
  exact ⟨⟨hsec, hsum⟩, lp.ext (funext hpt)⟩

private lemma diracWedgeConjFock_fermiCreateCLM {m : ℝ} (hm : 0 < m)
    (ψ : Lp ℂ 2 (diracModeMeasure m)) (Φ : FermionicFockHilbert m) :
    diracWedgeConjFock hm (fermiCreateCLM m ψ Φ) =
      fermiCreateCLM m (diracWedgeConjOneParticle hm ψ) (fermionParityOp m (diracWedgeConjFock hm Φ)) :=
  lp.ext (funext fun n => by
    cases n with
    | zero =>
      exact (congr_arg (diracSectorWedgeConj hm 0) (fermiCreateCLM_apply_zero m ψ Φ)).trans <|
        (map_zero (diracSectorWedgeConj hm 0)).trans (fermiCreateCLM_apply_zero m _ _).symm
    | succ k =>
      have hPk : fermionParityOp m (diracWedgeConjFock hm Φ) k = ((-1 : ℂ) ^ k) • diracSectorWedgeConj hm k (Φ k) := rfl
      exact (congr_arg (diracSectorWedgeConj hm (k + 1)) (fermiCreateCLM_apply_succ m ψ Φ k)).trans <|
        (diracSectorWedgeConj_createSector hm ψ (Φ k)).trans <|
          (map_smul (createSector (diracModeMeasure m) false (diracWedgeConjOneParticle hm ψ)) ((-1 : ℂ) ^ k) _).symm.trans <|
            (congr_arg (createSector (diracModeMeasure m) false (diracWedgeConjOneParticle hm ψ)) hPk.symm).trans
              (fermiCreateCLM_apply_succ m (diracWedgeConjOneParticle hm ψ)
                (fermionParityOp m (diracWedgeConjFock hm Φ)) k).symm)

/-- **Full-Fock Fermionic Creation Intertwining with `J · Δ^{1/2}`:**
For `ψ ∈ dom(δ₁^{1/2})` and `Φ ∈ dom(Δ^{1/2})`, `c†(ψ) Φ ∈ dom(Δ^{1/2})` and
`J Δ^{1/2} (c†(ψ) Φ) = c†(J₁ δ₁^{1/2} ψ) ((-1)^F (J Δ^{1/2} Φ))`. -/
theorem diracWedgeConjFock_deltaHalf_fermiCreateCLM {m : ℝ} (hm : 0 < m)
    {ψ : Lp ℂ 2 (diracModeMeasure m)} (hψ : ψ ∈ diracDeltaOneHalfDomain hm)
    {Φ : FermionicFockHilbert m} (hΦ : Φ ∈ diracFockDeltaHalfDomain hm) :
    ∃ hcr : fermiCreateCLM m ψ Φ ∈ diracFockDeltaHalfDomain hm,
      diracWedgeConjFock hm (diracFockDeltaHalf hm ⟨fermiCreateCLM m ψ Φ, hcr⟩) =
        fermiCreateCLM m (diracWedgeConjOneParticle hm (diracDeltaOneHalf hm ⟨ψ, hψ⟩))
          (fermionParityOp m (diracWedgeConjFock hm (diracFockDeltaHalf hm ⟨Φ, hΦ⟩))) :=
  Exists.elim (diracFockDeltaHalf_fermiCreateCLM hm hψ hΦ) fun hcr hEq =>
    ⟨hcr, (congr_arg (diracWedgeConjFock hm) hEq).trans
      (diracWedgeConjFock_fermiCreateCLM hm (diracDeltaOneHalf hm ⟨ψ, hψ⟩) (diracFockDeltaHalf hm ⟨Φ, hΦ⟩))⟩

end
end SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D
