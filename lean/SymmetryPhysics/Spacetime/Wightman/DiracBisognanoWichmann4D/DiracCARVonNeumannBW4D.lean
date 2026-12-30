/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D.DiracCARAlgebra4D
import SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D.DiracCARCombinatorics4D
import SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D.DiracFockCore4D
import SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D.DiracFockPolar4D

/-!
# Full 4D Fermionic CAR & Von Neumann Bisognano–Wichmann Theorem & Twisted Haag Wedge Duality

Proves the full fermionic Fock-space Bisognano–Wichmann theorem and twisted Haag wedge duality
for the 4D free massive Dirac field (`m > 0`) on `FermionicFockHilbert m`:

1. **Exact CAR Monomial Modular Action (`carAlgR_mem_deltaHalfDomain`):**
   Every `A ∈ 𝒜_CAR(W_R)` satisfies `A Ω ∈ dom(Δ^{1/2})` and `J Δ^{1/2} (A Ω) = A† Ω`, where
   `J = Z Θ piRotX1` (`J² = 1`, `J Ω = Ω`) and `Δ^{it} = U(Λ₁(-2π t))`.
2. **Genuine Tomita Operators & Exact Closure Equality (`dirac_car_bisognano_wichmann`):**
   Defining the genuine Tomita operators `S_{𝒜_CAR}(A Ω) := A† Ω` (`A ∈ 𝒜_CAR(W_R)`) and
   `S_{ℛ_CAR}(A Ω) := A† Ω` (`A ∈ ℛ_CAR(W_R) = 𝒜_CAR(W_R)''`), both are closable (single-valued
   by vacuum separability), and their graph closures coincide identically with `graph(J · Δ^{1/2})`,
   with unique polar decomposition (`diracFock_polar_unique`).
3. **Full 4D Fermionic Twisted Haag Wedge Duality (`dirac_twisted_haag_wedge_duality_4d`):**
   `ℛ_CAR(W_R)' = Z ℛ_CAR(W_L) Z*` and `ℛ_CAR(W_L)' = Z ℛ_CAR(W_R) Z*` in `B(FermionicFockHilbert m)`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Set
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: CAR Monomials & Exact `J · Δ^{1/2}` Action on `𝒜_CAR(W_R)` -/

/-- Ordered product `B(h₀) B(h₁) ⋯ B(h_{n-1})` of bounded CAR Clifford operators. -/
abbrev carProd (m : ℝ) : List (Lp ℂ 2 (diracModeMeasure m)) →
    (FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m) :=
  hilbertProd (carFieldOp m)

lemma carProd_append (m : ℝ) (L₁ L₂ : List (Lp ℂ 2 (diracModeMeasure m))) :
    carProd m (L₁ ++ L₂) = (carProd m L₁).comp (carProd m L₂) :=
  hilbertProd_append (carFieldOp m) L₁ L₂

lemma carProd_adjoint (m : ℝ) (L : List (Lp ℂ 2 (diracModeMeasure m))) :
    (carProd m L).adjoint = carProd m L.reverse :=
  hilbertProd_adjoint (carFieldOp m) (carFieldOp_adjoint m) L

lemma carProd_parity (m : ℝ) (L : List (Lp ℂ 2 (diracModeMeasure m))) :
    fermionParityOp m (carProd m L (fermionicFockVac m)) =
      ((-1 : ℂ) ^ L.length) • carProd m L (fermionicFockVac m) := by
  have hPvac : fermionParityOp m (fermionicFockVac m) = fermionicFockVac m := by
    refine lp.ext (funext fun n => ?_)
    cases n with
    | zero => change ((-1 : ℂ) ^ 0) • fermionicFockVac m 0 = fermionicFockVac m 0; simp
    | succ k =>
      have hv : fermionicFockVac m (k + 1) = 0 := by simp [fermionicFockVac, diracVac, fockVac]
      change ((-1 : ℂ) ^ (k + 1)) • fermionicFockVac m (k + 1) = fermionicFockVac m (k + 1)
      rw [hv, smul_zero]
  induction L with
  | nil => exact hPvac.trans (one_smul ℂ (fermionicFockVac m)).symm
  | cons h L ih =>
    have hanti := congr_arg (fun T : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m =>
      T (carProd m L (fermionicFockVac m))) (carFieldOp_anticomm_parity m h)
    exact hilbert_parity_step (fermionParityOp m) (carFieldOp m h)
      (carProd m L (fermionicFockVac m)) L.length hanti ih

lemma carProd_mem_deltaHalfDomain {m : ℝ} (hm : 0 < m) (L : List (Lp ℂ 2 (diracModeMeasure m)))
    (hL : ∀ h ∈ L, h ∈ diracWedgeRealSubspace hm) :
    ∃ hdom : carProd m L (fermionicFockVac m) ∈ diracFockDeltaHalfDomain hm,
      diracWedgeConjFock hm (diracFockDeltaHalf hm ⟨carProd m L (fermionicFockVac m), hdom⟩) =
        carProd m L.reverse (fermionicFockVac m) := by
  have hvac : ∃ hdom : fermionicFockVac m ∈ diracFockDeltaHalfDomain hm,
      diracWedgeConjFock hm (diracFockDeltaHalf hm ⟨fermionicFockVac m, hdom⟩) = fermionicFockVac m := by
    obtain ⟨hvac, hveq⟩ := diracFockDeltaHalf_vac hm
    exact ⟨hvac, (congr_arg (diracWedgeConjFock hm) hveq).trans (diracWedgeConjFock_vac hm)⟩
  have ha_vac (h : Lp ℂ 2 (diracModeMeasure m)) : fermiAnnihilCLM m h (fermionicFockVac m) = 0 :=
    (fermiAnnihilCLM_embed m h (diracVac m)).trans
      ((congr_arg (fermionicDomEmbed m) (annihilOp_vac (diracModeMeasure m) false h)).trans (map_zero _))
  have hcr {h : Lp ℂ 2 (diracModeMeasure m)} {Φ : FermionicFockHilbert m}
      (hh : h ∈ (diracWedgeRealSubspace hm : Set _)) (hΦ : Φ ∈ diracFockDeltaHalfDomain hm) :
      ∃ hcr_d : fermiCreateCLM m h Φ ∈ diracFockDeltaHalfDomain hm,
        diracWedgeConjFock hm (diracFockDeltaHalf hm ⟨fermiCreateCLM m h Φ, hcr_d⟩) =
          fermiCreateCLM m h (fermionParityOp m (diracWedgeConjFock hm (diracFockDeltaHalf hm ⟨Φ, hΦ⟩))) :=
    Exists.elim (diracWedgeRealSubspace_le_bwFixedSubspace hm hh) fun hh_d hh_eq =>
      Exists.elim (diracWedgeConjFock_deltaHalf_fermiCreateCLM hm hh_d hΦ) fun hcr_d hcr_eq =>
        ⟨hcr_d, hcr_eq.trans (congr_arg (fun u =>
          fermiCreateCLM m u (fermionParityOp m (diracWedgeConjFock hm (diracFockDeltaHalf hm ⟨Φ, hΦ⟩)))) hh_eq)⟩
  exact hilbert_carProd_delta_all (diracFockDeltaHalf hm) (diracWedgeConjFock hm) (fermionParityOp m)
    (fermiAnnihilCLM m) (fermiCreateCLM m) (carFieldOp m) (fun _ _ => rfl) (fun x y => ⟪x, y⟫_ℂ)
    (fermiAnnihilCLM_adjoint m) (carFieldOp_adjoint m) (fun x y => inner_conj_symm y x)
    (fun h₁ h₂ v => congr_arg (fun T : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m => T v)
      (fermiCLM_annihil_anticomm m h₁ h₂))
    (fun h₁ h₂ v => congr_arg (fun T : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m => T v)
      (fermiCLM_car m h₁ h₂))
    (fermionicFockVac m) (diracWedgeRealSubspace hm : Set _) hvac ha_vac (carProd_parity m) hcr L hL

theorem carAlgR_mem_deltaHalfDomain {m : ℝ} (hm : 0 < m)
    {A : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m} (hA : A ∈ carAlgR hm) :
    ∃ hdom : A (fermionicFockVac m) ∈ diracFockDeltaHalfDomain hm,
      diracWedgeConjFock hm (diracFockDeltaHalf hm ⟨A (fermionicFockVac m), hdom⟩) =
        A.adjoint (fermionicFockVac m) :=
  hilbert_alg_delta_of_prod (diracFockDeltaHalf hm) (diracWedgeConjFock hm)
    (carFieldOp m) (carFieldOp_adjoint m) (diracWedgeRealSubspace hm : Set _) (fermionicFockVac m)
    (fun L hL => carProd_mem_deltaHalfDomain hm L hL)
    (show IsHilbertAlg (carFieldOp m '' (diracWedgeRealSubspace hm : Set _)) A from hA)

/-! ### Section 2: Universal `J · Δ^{±1/2}` Inclusions & Genuine Tomita Bisognano–Wichmann Theorem -/

private lemma carVacSubmoduleR_boost_inv {m : ℝ} (hm : 0 < m) (t : ℝ)
    {Φ : FermionicFockHilbert m} (hΦ : Φ ∈ carVacSubmoduleR hm) :
    diracBoostFock hm (-2 * Real.pi * t) Φ ∈ carVacSubmoduleR hm := by
  rcases hΦ with ⟨B, hB, hBeq⟩
  exact ⟨diracBoostAut hm (-2 * Real.pi * t) B, diracBoostAut_preserves_carAlgR hm _ hB,
    congr_arg (diracBoostFock hm (-2 * Real.pi * t)) ((congr_arg B (diracBoostFock_vac hm _)).trans hBeq)⟩

private lemma carVacSubmoduleLTwisted_boost_inv {m : ℝ} (hm : 0 < m) (t : ℝ)
    {Φ : FermionicFockHilbert m} (hΦ : Φ ∈ carVacSubmoduleLTwisted hm) :
    diracBoostFock hm (-2 * Real.pi * t) Φ ∈ carVacSubmoduleLTwisted hm := by
  rcases hΦ with ⟨B, hB, hBeq⟩
  exact ⟨diracConjByJ hm (diracBoostAut hm (-2 * Real.pi * t) (diracConjByJ hm B)),
    diracConjByJ_maps_carAlgR hm (diracBoostAut_preserves_carAlgR hm _ (diracConjByJ_maps_carAlgLTwisted hm hB)),
    hilbert_conjJ_boost_conjJ_vac (diracWedgeConjFock hm) (diracBoostFock hm)
      (diracWedgeConjFock_involutive hm) (diracWedgeConjFock_comm_boost hm)
      (fermionicFockVac m) (diracWedgeConjFock_vac hm) (diracBoostFock_vac hm) (-2 * Real.pi * t) B hBeq⟩

theorem commutant_carAlgLTwisted_mem_deltaHalfDomain {m : ℝ} (hm : 0 < m)
    {A : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m}
    (hA : A ∈ diracOpCommutant (carAlgLTwisted hm)) :
    ∃ hdom : A (fermionicFockVac m) ∈ diracFockDeltaHalfDomain hm,
      diracWedgeConjFock hm (diracFockDeltaHalf hm ⟨A (fermionicFockVac m), hdom⟩) =
        A.adjoint (fermionicFockVac m) := by
  have hsubR : carVacSubmoduleR hm ≤ diracFockDeltaHalfDomain hm := by
    rintro _ ⟨B, hB, rfl⟩; exact (carAlgR_mem_deltaHalfDomain hm hB).1
  exact hilbert_commutant_delta_of_core (diracFockDeltaHalf hm) (diracWedgeConjFock hm)
    (diracWedgeConjFock_involutive hm) (diracWedgeConjFock_inner hm)
    (fermionicFockVac m) (diracWedgeConjFock_vac hm) (diracConjByJ hm) (fun _ _ => rfl)
    (diracConjByJ_adjoint hm) (carAlgR hm) (carAlgLTwisted hm) (fun _ hB => diracConjByJ_maps_carAlgR hm hB)
    (carVacSubmoduleR hm) (fun _ => Iff.rfl) (fun _ hB => carAlgR_mem_deltaHalfDomain hm hB) hsubR
    (diracFockDeltaHalf_core_of_dense_invariant hm (carVacSubmoduleR hm) hsubR
      (carVacSubmoduleR_dense hm) (fun t _ h => carVacSubmoduleR_boost_inv hm t h))
    (fun h => diracFockDeltaHalf_selfAdjoint hm h) hA

theorem commutant_carAlgR_mem_deltaInvHalfDomain {m : ℝ} (hm : 0 < m)
    {X : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m}
    (hX : X ∈ diracOpCommutant (carAlgR hm)) :
    ∃ hdom : X (fermionicFockVac m) ∈ diracFockDeltaInvHalfDomain hm,
      diracWedgeConjFock hm (diracFockDeltaInvHalf hm ⟨X (fermionicFockVac m), hdom⟩) =
        X.adjoint (fermionicFockVac m) :=
  hilbert_commutant_deltaInv_of_delta (diracFockDeltaHalf hm) (diracFockDeltaInvHalf hm)
    (diracWedgeConjFock hm) (diracWedgeConjFock_involutive hm) (fermionicFockVac m) (diracWedgeConjFock_vac hm)
    (diracConjByJ hm) (fun _ _ => rfl) (diracConjByJ_involutive hm) (diracConjByJ_comp hm) (diracConjByJ_adjoint hm)
    (fun h => diracWedgeConjFock_mem_deltaInvHalfDomain hm h)
    (fun u => (diracWedgeConjFock_deltaHalf_eq hm u).symm)
    (carAlgR hm) (carAlgLTwisted hm) (fun _ hB => diracConjByJ_maps_carAlgLTwisted hm hB)
    (fun h => commutant_carAlgLTwisted_mem_deltaHalfDomain hm h) hX

/-- **Genuine Tomita Operator Graphs for `𝒜_CAR(W_R)` and `ℛ_CAR(W_R)`:**
`S_{𝒜_CAR}(A Ω) := A† Ω` and `S_{ℛ_CAR}(A Ω) := A† Ω` (NOT defined by boosts or `Z Θ piRotX1`). -/
def carTomitaGraph {m : ℝ} (hm : 0 < m) : Set (FermionicFockHilbert m × FermionicFockHilbert m) :=
  { p | ∃ A ∈ carAlgR hm, A (fermionicFockVac m) = p.1 ∧ A.adjoint (fermionicFockVac m) = p.2 }

def carVNTomitaGraph {m : ℝ} (hm : 0 < m) : Set (FermionicFockHilbert m × FermionicFockHilbert m) :=
  { p | ∃ A ∈ carVNAlgR hm, A (fermionicFockVac m) = p.1 ∧ A.adjoint (fermionicFockVac m) = p.2 }

theorem carVN_separating_rightWedge {m : ℝ} (hm : 0 < m)
    {A : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m}
    (hA : A ∈ diracOpCommutant (carAlgLTwisted hm)) (hvac : A (fermionicFockVac m) = 0) : A = 0 :=
  ContinuousLinearMap.ext fun Ψ =>
    (isClosed_eq A.continuous continuous_const).closure_subset_iff.mpr (by
      rintro _ ⟨B, hB, rfl⟩
      have hc := congr_arg (fun T : FermionicFockHilbert m →L[ℂ] FermionicFockHilbert m => T (fermionicFockVac m)) (hA B hB)
      exact hc.trans ((congr_arg B hvac).trans (map_zero B))) (carVacSubmoduleLTwisted_dense hm Ψ)

theorem carVNTomitaGraph_singleValued {m : ℝ} (hm : 0 < m)
    {Φ Ψ₁ Ψ₂ : FermionicFockHilbert m}
    (h1 : (Φ, Ψ₁) ∈ carVNTomitaGraph hm) (h2 : (Φ, Ψ₂) ∈ carVNTomitaGraph hm) : Ψ₁ = Ψ₂ := by
  rcases h1 with ⟨A₁, hA₁, h1v, h1a⟩; rcases h2 with ⟨A₂, hA₂, h2v, h2a⟩
  have hcommL : carVNAlgR hm ⊆ diracOpCommutant (carAlgLTwisted hm) :=
    diracOpCommutant_anti (carAlgLTwisted_subset_commutant_carAlgR hm)
  have hsub_comm : A₁ - A₂ ∈ diracOpCommutant (carAlgLTwisted hm) := fun B hB =>
    (ContinuousLinearMap.sub_comp A₁ A₂ B).trans <|
      (congr_arg₂ (· - ·) (hcommL hA₁ B hB) (hcommL hA₂ B hB)).trans (ContinuousLinearMap.comp_sub B A₁ A₂).symm
  have h0 : A₁ = A₂ := sub_eq_zero.mp (carVN_separating_rightWedge hm hsub_comm
    ((congr_arg₂ (· - ·) h1v h2v).trans (sub_self Φ)))
  subst h0; exact h1a.symm.trans h2a

/-- **Full 4D Fermionic CAR & Von Neumann Bisognano–Wichmann Theorem:**
The genuine Tomita operators `S_{𝒜_CAR}(A Ω) = A† Ω` (`A ∈ 𝒜_CAR(W_R)`) and
`S_{ℛ_CAR}(A Ω) = A† Ω` (`A ∈ ℛ_CAR(W_R) = 𝒜_CAR(W_R)''`) have identical graph closures equal to
`graph(J · Δ^{1/2})`, where `J = Z Θ piRotX1` (`J² = 1`, `J Ω = Ω`) and `Δ^{it} = U(Λ₁(-2π t))`. -/
theorem dirac_car_bisognano_wichmann {m : ℝ} (hm : 0 < m) :
    closure (carTomitaGraph hm) =
      { p : FermionicFockHilbert m × FermionicFockHilbert m |
        ∃ h : p.1 ∈ diracFockDeltaHalfDomain hm,
          diracWedgeConjFock hm (diracFockDeltaHalf hm ⟨p.1, h⟩) = p.2 } ∧
    closure (carVNTomitaGraph hm) =
      { p : FermionicFockHilbert m × FermionicFockHilbert m |
        ∃ h : p.1 ∈ diracFockDeltaHalfDomain hm,
          diracWedgeConjFock hm (diracFockDeltaHalf hm ⟨p.1, h⟩) = p.2 } :=
  hilbert_tomita_graph_closure (diracFockDeltaHalf hm) (diracWedgeConjFock hm) (fermionicFockVac m)
    (carAlgR hm) (carVNAlgR hm) (diracSubset_bicommutant (carAlgR hm))
    (carVacSubmoduleR hm) (fun _ => Iff.rfl)
    (fun _ hA => carAlgR_mem_deltaHalfDomain hm hA)
    (fun _ hA => commutant_carAlgLTwisted_mem_deltaHalfDomain hm
      (diracOpCommutant_anti (carAlgLTwisted_subset_commutant_carAlgR hm) hA))
    (diracWedgeConjFock_deltaHalf_closed hm)
    (fun hsub => diracFockWedgeConjDeltaHalf_core_of_dense_invariant hm (carVacSubmoduleR hm) hsub
      (carVacSubmoduleR_dense hm) (fun t _ h => carVacSubmoduleR_boost_inv hm t h))

/-! ### Section 3: Full 4D Fermionic Twisted Haag Wedge Duality (`ℛ_CAR(W_R)' = Z ℛ_CAR(W_L) Z*`) -/

/-- **Full 4D Fermionic Twisted Haag Wedge Duality (`ℛ_CAR(W_R)' = Z ℛ_CAR(W_L) Z*` and `ℛ_CAR(W_L)' = Z ℛ_CAR(W_R) Z*`):**
For the 4D free massive Dirac field (`m > 0`), the commutant of the right-wedge von Neumann algebra
`ℛ_CAR(W_R) = 𝒜_CAR(W_R)''` equals the Klein-twisted left-wedge von Neumann algebra `Z ℛ_CAR(W_L) Z*`,
and symmetrically `ℛ_CAR(W_L)' = Z ℛ_CAR(W_R) Z*`. -/
theorem dirac_twisted_haag_wedge_duality_4d {m : ℝ} (hm : 0 < m) :
    diracOpCommutant (carVNAlgR hm) = kleinConj m '' carVNAlgL hm ∧
    diracOpCommutant (carVNAlgL hm) = kleinConj m '' carVNAlgR hm :=
  hilbert_twisted_haag_duality_of_core (diracFockDeltaInvHalf hm) (diracWedgeConjFock hm) (fermionicFockVac m)
    (kleinConj m) (parityConj m) (fun 𝒮 => diracOpCommutant_kleinConj_image 𝒮) (kleinConj_kleinConj m)
    (carAlgR hm) (carAlgL hm) (fun _ hA => isCARAlg_adjoint m hA)
    (fun _ hB => carAlgLTwisted_adjoint hm hB) (carAlgLTwisted_subset_commutant_carAlgR hm)
    (parityConj_image_carVNAlgL hm) (carVacSubmoduleR_dense hm) (carVacSubmoduleLTwisted_dense hm)
    (carVacSubmoduleLTwisted hm) (fun _ => Iff.rfl)
    (fun hX => commutant_carAlgR_mem_deltaInvHalfDomain hm hX)
    (fun hsub => diracFockWedgeConjDeltaInvHalf_core_of_dense_invariant hm (carVacSubmoduleLTwisted hm) hsub
      (carVacSubmoduleLTwisted_dense hm) (fun t _ h => carVacSubmoduleLTwisted_boost_inv hm t h))

end
end SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D
