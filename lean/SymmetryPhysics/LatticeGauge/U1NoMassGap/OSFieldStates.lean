/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1NoMassGap.FolnerSusceptibility
import SymmetryPhysics.LatticeGauge.LatticeTimeEvolution.U1TimeEvolution

/-!
# Positive-Time Field-Strength States in `U1BulkOSHilbert β hβ` (`∀ β > 0`)

Constructs the infinite-volume Osterwalder–Schrader (OS) Hilbert-space field-strength state
`u1BulkOSFieldVec β hβ p hp := ∑'_m c_m(β) [W_{m J_p}] ∈ U1BulkOSHilbert β hβ` for every
positive-time plaquette `p` (`p.2 3 ≥ 0`):

1. **Vacuum Orthogonality (`u1BulkOSFieldVec_orth_vacuum`):**
   `⟪u1BulkOSVacuum β hβ, u1BulkOSFieldVec β hβ p hp⟫_ℂ = 0` for every positive-time plaquette `p`.
2. **Exact Transfer Matrix Elements (`u1BulkOSFieldVec_plaq01_inner_transfer`,
   `u1BulkOSFieldVec_plaq13_inner_transfer`):**
   - Spatial `(0, 1)` plaquettes at `t = 0`:
     `(⟪ψ_{(01, 0)}, T_t ψ_{(01, y)}⟫_ℂ).re = G_β((01, 0), (01, y + t e_3))`.
   - Temporal `(1, 3)` plaquettes at `t = 0`:
     `(⟪ψ_{(13, 0)}, T_t ψ_{(13, y)}⟫_ℂ).re = -G_β((13, 0), (13, y + (t + 1) e_3))`.
3. **Uniform Spatial-Shift Norm Bound (`u1BulkOSFieldVec_norm_sq_le_diag`):**
   `‖ψ_{(d, y)}‖² ≤ G_β((01, 0), (01, 0))` for `d ∈ {dirPair01, dirPair13}` and every spatial `y`
   (`y 3 = 0`).
-/

open scoped Real BigOperators Topology InnerProductSpace
open Filter

namespace SymmetryPhysics.LatticeGauge.U1NoMassGap

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
open SymmetryPhysics.LatticeGauge.LatticeTimeEvolution

noncomputable section

section OSFieldStates

/-- Every elementary plaquette `p = (d, x)` with `0 ≤ x 3` has all four boundary links in the
positive-time half-space `t ≥ 0`. -/
def posTimePlaqCurrentZ4 (p : PlaqZ4) (hp : 0 ≤ p.2 3) : PosTimeClosedCurrentZ4 :=
  ⟨plaqCurrentZ4 p, fun e he => by
    have hne : plaqCurrentRaw p e ≠ 0 := Finsupp.mem_support_iff.mp he
    unfold plaqCurrentRaw at hne
    simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply] at hne
    have hCases : e = (p.1.1.1, p.2) ∨ e = (p.1.1.2, stepZ4 p.2 p.1.1.1) ∨
        e = (p.1.1.1, stepZ4 p.2 p.1.1.2) ∨ e = (p.1.1.2, p.2) := by
      by_contra hNot; push Not at hNot
      rcases hNot with ⟨h1, h2, h3, h4⟩
      simp [Ne.symm h1, Ne.symm h2, Ne.symm h3, Ne.symm h4] at hne
    rcases hCases with rfl | rfl | rfl | rfl
    · exact hp
    · by_cases h3 : (3 : Fin 4) = p.1.1.1
      · simp [stepZ4, ← h3]; omega
      · simp [stepZ4, h3]; exact hp
    · by_cases h3 : (3 : Fin 4) = p.1.1.2
      · simp [stepZ4, ← h3]; omega
      · simp [stepZ4, h3]; exact hp
    · exact hp⟩

lemma norm_u1BulkOSEmbed_single_le_one {β : ℝ} (hβ : 0 < β) (J : PosTimeClosedCurrentZ4) :
    ‖u1BulkOSEmbed β hβ (AddMonoidAlgebra.single J 1)‖ ≤ 1 := by
  have hSq : ‖u1BulkOSEmbed β hβ (AddMonoidAlgebra.single J 1)‖ ^ 2 ≤ 1 := by
    have hInner : (‖u1BulkOSEmbed β hβ (AddMonoidAlgebra.single J 1)‖ ^ 2 : ℝ) =
        (⟪u1BulkOSEmbed β hβ (AddMonoidAlgebra.single J 1),
          u1BulkOSEmbed β hβ (AddMonoidAlgebra.single J 1)⟫_ℂ).re := by
      rw [inner_self_eq_norm_sq_to_K]; simp [sq]
    rw [hInner, u1BulkOSEmbed_inner]
    have h1 : u1PosToLocal (AddMonoidAlgebra.single J (1 : ℂ)) = u1WilsonObs J.1 := by
      simp [u1PosToLocal, u1WilsonObs]
    rw [h1, u1ObsSitePlaneReflect_wilson, u1WilsonObs_mul, u1BulkState_wilson, Complex.ofReal_re]
    exact (u1BulkWilson_bounds _ hβ).2
  nlinarith [norm_nonneg (u1BulkOSEmbed β hβ (AddMonoidAlgebra.single J 1))]

/-- OS Hilbert-space field-strength vector `ψ_p = ∑'_m c_m(β) [W_{m J_p}] ∈ U1BulkOSHilbert β hβ`
for any positive-time plaquette `p` (`p.2 3 ≥ 0`). -/
def u1BulkOSFieldVec (β : ℝ) (hβ : 0 < β) (p : PlaqZ4) (hp : 0 ≤ p.2 3) :
    U1BulkOSHilbert β hβ :=
  ∑' m : ℤ, villainFieldFourierCoeff β m •
    u1BulkOSEmbed β hβ (AddMonoidAlgebra.single (m • posTimePlaqCurrentZ4 p hp) 1)

lemma summable_u1BulkOSFieldVec {β : ℝ} (hβ : 0 < β) (p : PlaqZ4) (hp : 0 ≤ p.2 3) :
    Summable (fun m : ℤ => villainFieldFourierCoeff β m •
      u1BulkOSEmbed β hβ (AddMonoidAlgebra.single (m • posTimePlaqCurrentZ4 p hp) 1)) :=
  (summable_norm_villainFieldFourierCoeff hβ).of_norm_bounded fun m => by
    rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_u1BulkOSEmbed_single_le_one hβ _)

/-- Every positive-time plaquette field-strength state `ψ_p` is orthogonal to the OS vacuum `Ω_β`. -/
theorem u1BulkOSFieldVec_orth_vacuum {β : ℝ} (hβ : 0 < β) (p : PlaqZ4) (hp : 0 ≤ p.2 3) :
    ⟪u1BulkOSVacuum β hβ, u1BulkOSFieldVec β hβ p hp⟫_ℂ = 0 := by
  let L := innerSL ℂ (u1BulkOSVacuum β hβ)
  have hMap : ⟪u1BulkOSVacuum β hβ, u1BulkOSFieldVec β hβ p hp⟫_ℂ =
      ∑' m : ℤ, villainFieldFourierCoeff β m * (u1BulkWilson β (m • plaqCurrentZ4 p) : ℂ) := by
    change L (∑' m : ℤ, _) = _
    rw [L.map_tsum (summable_u1BulkOSFieldVec hβ p hp)]
    refine tsum_congr fun m => ?_
    change ⟪u1BulkOSVacuum β hβ, villainFieldFourierCoeff β m • _⟫_ℂ = _
    rw [inner_smul_right, u1BulkOSVacuum_eq_embed_one, u1BulkOSEmbed_inner]
    have h1 : u1ObsSitePlaneReflect (u1PosToLocal (1 : U1PosTimeObs)) = u1WilsonObs 0 := by
      have hOne : (1 : U1PosTimeObs) = AddMonoidAlgebra.single (0 : PosTimeClosedCurrentZ4) (1 : ℂ) := rfl
      rw [hOne]
      simp [u1PosToLocal, u1ObsSitePlaneReflect, groupAlgAntiInvol_single, u1WilsonObs]
    have h2 : u1PosToLocal (AddMonoidAlgebra.single (m • posTimePlaqCurrentZ4 p hp) (1 : ℂ)) =
        u1WilsonObs (m • plaqCurrentZ4 p) := by
      simp [u1PosToLocal, u1WilsonObs, posTimePlaqCurrentZ4]
    rw [h1, h2, u1WilsonObs_mul, zero_add, u1BulkState_wilson]
  rw [hMap]
  have hNeg : (∑' m : ℤ, villainFieldFourierCoeff β m * (u1BulkWilson β (m • plaqCurrentZ4 p) : ℂ)) =
      -(∑' m : ℤ, villainFieldFourierCoeff β m * (u1BulkWilson β (m • plaqCurrentZ4 p) : ℂ)) := by
    rw [← tsum_neg, ← (Equiv.neg ℤ).tsum_eq]
    refine tsum_congr fun m => ?_
    simp only [Equiv.neg_apply, villainFieldFourierCoeff_neg, neg_smul, u1BulkWilson_neg _ hβ, neg_mul]
  have h2 : (2 : ℂ) * (∑' m : ℤ, villainFieldFourierCoeff β m * (u1BulkWilson β (m • plaqCurrentZ4 p) : ℂ)) = 0 := by
    linear_combination hNeg
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- General OS transfer matrix element `⟪ψ_p, T_t ψ_q⟫_ℂ` as a double Fourier sum. -/
lemma u1BulkOSFieldVec_inner_transfer {β : ℝ} (hβ : 0 < β) (p q : PlaqZ4)
    (hp : 0 ≤ p.2 3) (hq : 0 ≤ q.2 3) (t : ℕ) :
    ⟪u1BulkOSFieldVec β hβ p hp, u1BulkOSTransfer β hβ t (u1BulkOSFieldVec β hβ q hq)⟫_ℂ =
      ∑' mn : ℤ × ℤ,
        starRingEnd ℂ (villainFieldFourierCoeff β mn.1) * villainFieldFourierCoeff β mn.2 *
          (u1BulkWilson β (mn.1 • sitePlaneReflectCurrent (plaqCurrentZ4 p) +
            mn.2 • translateCurrent (timeShiftVecZ4 (t : ℤ)) (plaqCurrentZ4 q)) : ℂ) := by
  have hSumQ := summable_u1BulkOSFieldVec hβ q hq
  have hSumP := summable_u1BulkOSFieldVec hβ p hp
  have hTQ : u1BulkOSTransfer β hβ t (u1BulkOSFieldVec β hβ q hq) =
      ∑' n : ℤ, villainFieldFourierCoeff β n •
        u1BulkOSEmbed β hβ (AddMonoidAlgebra.single (posTimeShiftCurrent t (n • posTimePlaqCurrentZ4 q hq)) 1) := by
    unfold u1BulkOSFieldVec
    rw [(u1BulkOSTransfer β hβ t).map_tsum hSumQ]
    refine tsum_congr fun n => ?_
    rw [map_smul, u1BulkOSTransfer_embed]
    congr 1; simp [u1PosTimeShift]
  have hSumTQ : Summable (fun n : ℤ => villainFieldFourierCoeff β n •
      u1BulkOSEmbed β hβ (AddMonoidAlgebra.single (posTimeShiftCurrent t (n • posTimePlaqCurrentZ4 q hq)) 1)) :=
    (summable_norm_villainFieldFourierCoeff hβ).of_norm_bounded fun n => by
      rw [norm_smul]
      exact mul_le_of_le_one_right (norm_nonneg _) (norm_u1BulkOSEmbed_single_le_one hβ _)
  rw [hTQ]
  have hStep1 : ⟪u1BulkOSFieldVec β hβ p hp,
        ∑' n : ℤ, villainFieldFourierCoeff β n •
          u1BulkOSEmbed β hβ (AddMonoidAlgebra.single (posTimeShiftCurrent t (n • posTimePlaqCurrentZ4 q hq)) 1)⟫_ℂ =
      ∑' n : ℤ, villainFieldFourierCoeff β n *
        ⟪u1BulkOSFieldVec β hβ p hp,
          u1BulkOSEmbed β hβ (AddMonoidAlgebra.single (posTimeShiftCurrent t (n • posTimePlaqCurrentZ4 q hq)) 1)⟫_ℂ := by
    let L := innerSL ℂ (u1BulkOSFieldVec β hβ p hp)
    change L (∑' n : ℤ, _) = _
    rw [L.map_tsum hSumTQ]
    refine tsum_congr fun n => ?_
    change ⟪u1BulkOSFieldVec β hβ p hp, villainFieldFourierCoeff β n • _⟫_ℂ = _
    rw [inner_smul_right]
  rw [hStep1]
  have hEachN : ∀ n : ℤ,
      villainFieldFourierCoeff β n *
        ⟪u1BulkOSFieldVec β hβ p hp,
          u1BulkOSEmbed β hβ (AddMonoidAlgebra.single (posTimeShiftCurrent t (n • posTimePlaqCurrentZ4 q hq)) 1)⟫_ℂ =
      ∑' m : ℤ, starRingEnd ℂ (villainFieldFourierCoeff β m) * villainFieldFourierCoeff β n *
        (u1BulkWilson β (m • sitePlaneReflectCurrent (plaqCurrentZ4 p) +
          n • translateCurrent (timeShiftVecZ4 (t : ℤ)) (plaqCurrentZ4 q)) : ℂ) := fun n => by
    let v_n := u1BulkOSEmbed β hβ (AddMonoidAlgebra.single (posTimeShiftCurrent t (n • posTimePlaqCurrentZ4 q hq)) 1)
    have hConj : ⟪u1BulkOSFieldVec β hβ p hp, v_n⟫_ℂ = starRingEnd ℂ ⟪v_n, u1BulkOSFieldVec β hβ p hp⟫_ℂ :=
      (inner_conj_symm _ _).symm
    rw [hConj]
    let L2 := innerSL ℂ v_n
    have hM : ⟪v_n, u1BulkOSFieldVec β hβ p hp⟫_ℂ =
        ∑' m : ℤ, villainFieldFourierCoeff β m * ⟪v_n, u1BulkOSEmbed β hβ (AddMonoidAlgebra.single (m • posTimePlaqCurrentZ4 p hp) 1)⟫_ℂ := by
      change L2 (∑' m : ℤ, _) = _
      rw [L2.map_tsum hSumP]
      exact tsum_congr fun m => by change ⟪v_n, villainFieldFourierCoeff β m • _⟫_ℂ = _; rw [inner_smul_right]
    rw [hM, Complex.conj_tsum, ← tsum_mul_left]
    refine tsum_congr fun m => ?_
    rw [map_mul, inner_conj_symm, u1BulkOSEmbed_inner]
    have hMapP : u1PosToLocal (AddMonoidAlgebra.single (m • posTimePlaqCurrentZ4 p hp) (1 : ℂ)) =
        u1WilsonObs (m • plaqCurrentZ4 p) := by simp [u1PosToLocal, u1WilsonObs, posTimePlaqCurrentZ4]
    have hMapQ : u1PosToLocal (AddMonoidAlgebra.single (posTimeShiftCurrent t (n • posTimePlaqCurrentZ4 q hq)) (1 : ℂ)) =
        u1WilsonObs (n • translateCurrent (timeShiftVecZ4 (t : ℤ)) (plaqCurrentZ4 q)) := by
      simp [u1PosToLocal, u1WilsonObs, posTimePlaqCurrentZ4, posTimeShiftCurrent, map_zsmul]
    rw [hMapP, hMapQ, u1ObsSitePlaneReflect_wilson, u1WilsonObs_mul, u1BulkState_wilson, map_zsmul]
    ring
  simp_rw [hEachN]
  let f : ℤ × ℤ → ℂ := fun mn =>
    starRingEnd ℂ (villainFieldFourierCoeff β mn.1) * villainFieldFourierCoeff β mn.2 *
      (u1BulkWilson β (mn.1 • sitePlaneReflectCurrent (plaqCurrentZ4 p) +
        mn.2 • translateCurrent (timeShiftVecZ4 (t : ℤ)) (plaqCurrentZ4 q)) : ℂ)
  have hSumProd : Summable f :=
    (summable_norm_fourierProd hβ).of_norm_bounded fun mn => by
      have hB := u1BulkWilson_bounds (mn.1 • sitePlaneReflectCurrent (plaqCurrentZ4 p) +
        mn.2 • translateCurrent (timeShiftVecZ4 (t : ℤ)) (plaqCurrentZ4 q)) hβ
      change ‖starRingEnd ℂ (villainFieldFourierCoeff β mn.1) * villainFieldFourierCoeff β mn.2 *
        (u1BulkWilson β _ : ℂ)‖ ≤ _
      rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg hB.1, ← norm_mul]
      exact mul_le_of_le_one_right (norm_nonneg _) hB.2
  have hSumSwap : Summable (fun nm : ℤ × ℤ => f (nm.2, nm.1)) :=
    hSumProd.comp_injective (Equiv.prodComm ℤ ℤ).injective
  change (∑' n : ℤ, ∑' m : ℤ, f (m, n)) = ∑' mn : ℤ × ℤ, f mn
  rw [← hSumSwap.tsum_prod' (fun b => hSumSwap.prod_factor b)]
  exact (Equiv.prodComm ℤ ℤ).tsum_eq f

lemma sitePlaneReflectCurrent_plaq01 (x : SiteZ4) (hx : x 3 = 0) :
    sitePlaneReflectCurrent (plaqCurrentZ4 (dirPair01, x)) = -plaqCurrentZ4 (dirPair01, x) := by
  have hT : plaqCurrentZ4 (dirPair01, x) = translateCurrent x refSpatialPlaqCurrentZ4.1 := by
    rw [show refSpatialPlaqCurrentZ4.1 = plaqCurrentZ4 (dirPair01, 0) from rfl,
      translateCurrent_plaqCurrentZ4]
    congr 1; exact Prod.ext rfl (funext fun ρ => by simp [transSiteZ4])
  have hComm : sitePlaneReflectCurrent (translateCurrent x refSpatialPlaqCurrentZ4.1) =
      translateCurrent x (sitePlaneReflectCurrent refSpatialPlaqCurrentZ4.1) := by
    apply Subtype.ext; ext e
    simp only [sitePlaneReflectCurrent, translateCurrent, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      sitePlaneReflectCurrentRaw_apply, transCurrentRaw_apply]
    have hS : sitePlaneReflectSign ((transLinkZ4Equiv x).symm e) = sitePlaneReflectSign e := rfl
    have hL : (transLinkZ4Equiv x).symm (sitePlaneReflectLinkZ4 e) =
        sitePlaneReflectLinkZ4 ((transLinkZ4Equiv x).symm e) := by
      rcases e with ⟨μ, v⟩
      by_cases hμ : μ = 3
      · subst hμ; unfold sitePlaneReflectLinkZ4 transLinkZ4Equiv; simp only [Equiv.coe_fn_symm_mk, ↓reduceIte]
        refine Prod.ext rfl (funext fun ρ => ?_)
        by_cases hρ : ρ = 3
        · subst hρ; simp [transSiteZ4, hx]
        · simp [transSiteZ4, hρ]
      · unfold sitePlaneReflectLinkZ4 transLinkZ4Equiv; simp only [Equiv.coe_fn_symm_mk, hμ, ↓reduceIte]
        refine Prod.ext rfl (funext fun ρ => ?_)
        by_cases hρ : ρ = 3
        · subst hρ; simp [transSiteZ4, hx]
        · simp [transSiteZ4, hρ]
    rw [hS, hL]
  rw [hT, hComm, sitePlaneReflectCurrent_refSpatialPlaq, map_neg]

lemma sitePlaneReflectCurrent_plaq13 (x : SiteZ4) (hx : x 3 = 0) :
    sitePlaneReflectCurrent (plaqCurrentZ4 (dirPair13, x)) =
      plaqCurrentZ4 (dirPair13, unstepZ4 x 3) := by
  apply Subtype.ext; ext e
  simp only [sitePlaneReflectCurrent, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    sitePlaneReflectCurrentRaw_apply]
  change sitePlaneReflectSign e * plaqCurrentRaw (dirPair13, x) (sitePlaneReflectLinkZ4 e) =
    plaqCurrentRaw (dirPair13, unstepZ4 x 3) e
  have hFix : sitePlaneReflectSiteZ4 x = x := funext fun ρ => by
    by_cases hρ : ρ = 3
    · subst hρ; simp [hx]
    · simp [hρ]
  have hRef1 : sitePlaneReflectLinkZ4 (1, x) = (1, x) := by unfold sitePlaneReflectLinkZ4; simp [hFix]
  have hRef2 : sitePlaneReflectLinkZ4 (1, stepZ4 x 3) = (1, unstepZ4 x 3) := by
    unfold sitePlaneReflectLinkZ4; simp only [show (1 : Fin 4) ≠ 3 by decide, ↓reduceIte]
    refine Prod.ext rfl (funext fun ρ => ?_)
    by_cases hρ : ρ = 3
    · subst hρ; simp [stepZ4, unstepZ4, hx]
    · simp [stepZ4, unstepZ4, hρ]
  have hRef3 : sitePlaneReflectLinkZ4 (3, x) = (3, unstepZ4 x 3) := by
    unfold sitePlaneReflectLinkZ4; simp only [↓reduceIte]
    refine Prod.ext rfl (funext fun ρ => ?_)
    by_cases hρ : ρ = 3
    · subst hρ; simp [unstepZ4, hx]
    · simp [unstepZ4, hρ]
  have hRef4 : sitePlaneReflectLinkZ4 (3, stepZ4 x 1) = (3, stepZ4 (unstepZ4 x 3) 1) := by
    unfold sitePlaneReflectLinkZ4; simp only [↓reduceIte]
    refine Prod.ext rfl (funext fun ρ => ?_)
    by_cases hρ : ρ = 3
    · subst hρ; simp [stepZ4, unstepZ4, hx]
    · by_cases h1 : ρ = 1
      · subst h1; simp [stepZ4, unstepZ4]
      · simp [stepZ4, unstepZ4, hρ, h1]
  have hIff : ∀ a b : LinkZ4, sitePlaneReflectLinkZ4 a = b →
      (a = sitePlaneReflectLinkZ4 e ↔ b = e) := fun a b hab => by
    constructor
    · intro h; have := congrArg sitePlaneReflectLinkZ4 h; rwa [sitePlaneReflectLinkZ4_invol, hab] at this
    · intro h; rw [← h, ← hab, sitePlaneReflectLinkZ4_invol]
  have hUnstepStep : stepZ4 (unstepZ4 x 3) 3 = x := stepZ4_unstepZ4 x 3
  unfold plaqCurrentRaw dirPair13
  simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply, hUnstepStep,
    hIff _ _ hRef1, hIff _ _ hRef2, hIff _ _ hRef3, hIff _ _ hRef4]
  by_cases h3 : e.1 = 3
  · simp only [sitePlaneReflectSign, h3, ↓reduceIte, one_mul]
    have hne1 : ∀ y : SiteZ4, ((1 : Fin 4), y) ≠ e := fun y h =>
      absurd (show (1 : Fin 4) = 3 from (congrArg Prod.fst h).trans h3) (by decide)
    simp only [hne1, ↓reduceIte]
  · simp only [sitePlaneReflectSign, h3, ↓reduceIte, neg_one_mul]
    have hne3 : ∀ y : SiteZ4, ((3 : Fin 4), y) ≠ e := fun y h => h3 (congrArg Prod.fst h).symm
    simp only [hne3, ↓reduceIte]; ring

/-- Exact spatial `(0, 1)`-plaquette transfer matrix element:
`(⟪ψ_{(01, 0)}, T_t ψ_{(01, y)}⟫_ℂ).re = u1BulkFieldCorr β (dirPair01, 0) (dirPair01, y + t e_3)`. -/
theorem u1BulkOSFieldVec_plaq01_inner_transfer {β : ℝ} (hβ : 0 < β) (y : SiteZ4) (hy : y 3 = 0) (t : ℕ) :
    (⟪u1BulkOSFieldVec β hβ (dirPair01, 0) (le_refl 0),
        u1BulkOSTransfer β hβ t (u1BulkOSFieldVec β hβ (dirPair01, y) hy.ge)⟫_ℂ).re =
      u1BulkFieldCorr β (dirPair01, 0) (dirPair01, transSiteZ4 (timeShiftVecZ4 (t : ℤ)) y) := by
  rw [u1BulkOSFieldVec_inner_transfer, sitePlaneReflectCurrent_plaq01 0 rfl,
    translateCurrent_plaqCurrentZ4]
  unfold u1BulkFieldCorr; refine congrArg Complex.re ?_
  let e : (ℤ × ℤ) ≃ (ℤ × ℤ) := Equiv.prodCongr (Equiv.neg ℤ) (Equiv.refl ℤ)
  rw [← e.tsum_eq]
  refine tsum_congr fun mn => ?_
  change starRingEnd ℂ (villainFieldFourierCoeff β (-mn.1)) * villainFieldFourierCoeff β mn.2 *
      (u1BulkWilson β ((-mn.1) • -plaqCurrentZ4 (dirPair01, 0) +
        mn.2 • plaqCurrentZ4 (dirPair01, transSiteZ4 (timeShiftVecZ4 (t : ℤ)) y)) : ℂ) = _
  rw [star_villainFieldFourierCoeff, villainFieldFourierCoeff_neg, neg_neg, neg_smul, smul_neg, neg_neg]

/-- Exact temporal `(1, 3)`-plaquette transfer matrix element:
`(⟪ψ_{(13, 0)}, T_t ψ_{(13, y)}⟫_ℂ).re = -u1BulkFieldCorr β (dirPair13, 0) (dirPair13, y + (t + 1) e_3)`. -/
theorem u1BulkOSFieldVec_plaq13_inner_transfer {β : ℝ} (hβ : 0 < β) (y : SiteZ4) (hy : y 3 = 0) (t : ℕ) :
    (⟪u1BulkOSFieldVec β hβ (dirPair13, 0) (le_refl 0),
        u1BulkOSTransfer β hβ t (u1BulkOSFieldVec β hβ (dirPair13, y) hy.ge)⟫_ℂ).re =
      -u1BulkFieldCorr β (dirPair13, 0) (dirPair13, transSiteZ4 (timeShiftVecZ4 ((t + 1 : ℕ) : ℤ)) y) := by
  rw [u1BulkOSFieldVec_inner_transfer, sitePlaneReflectCurrent_plaq13 0 rfl,
    translateCurrent_plaqCurrentZ4]
  have hShift := u1BulkFieldCorr_translate hβ (timeShiftVecZ4 1)
    (dirPair13, unstepZ4 0 3) (dirPair13, transSiteZ4 (timeShiftVecZ4 (t : ℤ)) y)
  have h0 : transSiteZ4 (timeShiftVecZ4 1) (unstepZ4 0 3) = 0 := funext fun ρ => by
    by_cases hρ : ρ = 3
    · subst hρ; simp [transSiteZ4, timeShiftVecZ4, unstepZ4]
    · simp [transSiteZ4, timeShiftVecZ4, unstepZ4, hρ]
  have hT1 : transSiteZ4 (timeShiftVecZ4 1) (transSiteZ4 (timeShiftVecZ4 (t : ℤ)) y) =
      transSiteZ4 (timeShiftVecZ4 ((t + 1 : ℕ) : ℤ)) y := funext fun ρ => by
    by_cases hρ : ρ = 3
    · subst hρ; simp [transSiteZ4, timeShiftVecZ4]; ring
    · simp [transSiteZ4, timeShiftVecZ4, hρ]
  rw [h0, hT1] at hShift; dsimp only at hShift ⊢; rw [hShift]
  unfold u1BulkFieldCorr; rw [← Complex.neg_re]; refine congrArg Complex.re ?_; rw [← tsum_neg]
  refine tsum_congr fun mn => ?_; rw [star_villainFieldFourierCoeff]; ring

lemma u1BulkOSFieldVec_norm_sq_le_diag {β : ℝ} (hβ : 0 < β) (d : DirPair4)
    (hd : d = dirPair01 ∨ d = dirPair13) (y : SiteZ4) (hy : y 3 = 0) :
    ‖u1BulkOSFieldVec β hβ (d, y) hy.ge‖ ^ 2 ≤ u1BulkFieldCorr β (dirPair01, 0) (dirPair01, 0) := by
  have hNormEq : ‖u1BulkOSFieldVec β hβ (d, y) hy.ge‖ ^ 2 =
      (⟪u1BulkOSFieldVec β hβ (d, y) hy.ge, u1BulkOSTransfer β hβ 0 (u1BulkOSFieldVec β hβ (d, y) hy.ge)⟫_ℂ).re := by
    rw [u1BulkOSTransfer_zero, one_apply_eq_self, inner_self_eq_norm_sq_to_K]; simp [sq]
  rw [hNormEq, u1BulkOSFieldVec_inner_transfer]
  have hT0 : translateCurrent (timeShiftVecZ4 (0 : ℤ)) (plaqCurrentZ4 (d, y)) = plaqCurrentZ4 (d, y) := by
    rw [timeShiftVecZ4_zero, translateCurrent_zero]
  simp only [Nat.cast_zero, hT0]
  rcases hd with rfl | rfl
  · rw [sitePlaneReflectCurrent_plaq01 y hy]
    have hEq : (∑' mn : ℤ × ℤ, starRingEnd ℂ (villainFieldFourierCoeff β mn.1) * villainFieldFourierCoeff β mn.2 *
          (u1BulkWilson β (mn.1 • -plaqCurrentZ4 (dirPair01, y) + mn.2 • plaqCurrentZ4 (dirPair01, y)) : ℂ)).re =
        u1BulkFieldCorr β (dirPair01, y) (dirPair01, y) := by
      unfold u1BulkFieldCorr; refine congrArg Complex.re ?_
      let e : (ℤ × ℤ) ≃ (ℤ × ℤ) := Equiv.prodCongr (Equiv.neg ℤ) (Equiv.refl ℤ)
      rw [← e.tsum_eq]; refine tsum_congr fun mn => ?_
      change starRingEnd ℂ (villainFieldFourierCoeff β (-mn.1)) * villainFieldFourierCoeff β mn.2 *
          (u1BulkWilson β ((-mn.1) • -plaqCurrentZ4 (dirPair01, y) +
            mn.2 • plaqCurrentZ4 (dirPair01, y)) : ℂ) = _
      rw [star_villainFieldFourierCoeff, villainFieldFourierCoeff_neg, neg_neg, neg_smul, smul_neg, neg_neg]
    rw [hEq, u1BulkFieldCorr_diag_eq hβ (dirPair01, y) (dirPair01, 0)]
  · rw [sitePlaneReflectCurrent_plaq13 y hy]
    have hEq : (∑' mn : ℤ × ℤ, starRingEnd ℂ (villainFieldFourierCoeff β mn.1) * villainFieldFourierCoeff β mn.2 *
          (u1BulkWilson β (mn.1 • plaqCurrentZ4 (dirPair13, unstepZ4 y 3) + mn.2 • plaqCurrentZ4 (dirPair13, y)) : ℂ)).re =
        -u1BulkFieldCorr β (dirPair13, unstepZ4 y 3) (dirPair13, y) := by
      unfold u1BulkFieldCorr; rw [← Complex.neg_re]; refine congrArg Complex.re ?_; rw [← tsum_neg]
      refine tsum_congr fun mn => ?_; rw [star_villainFieldFourierCoeff]; ring
    rw [hEq]
    have hCS := abs_u1BulkFieldCorr_le_sqrt_mul hβ (dirPair13, unstepZ4 y 3) (dirPair13, y)
    have hG0 : 0 ≤ u1BulkFieldCorr β (dirPair01, 0) (dirPair01, 0) := by
      have := u1BulkFieldQuad_nonneg hβ (Finsupp.single (dirPair01, 0) 1)
      rwa [u1BulkFieldQuad_single, one_pow, one_mul] at this
    rw [u1BulkFieldCorr_diag_eq hβ (dirPair13, unstepZ4 y 3) (dirPair01, 0),
      u1BulkFieldCorr_diag_eq hβ (dirPair13, y) (dirPair01, 0), Real.sqrt_mul_self hG0] at hCS
    exact (neg_le_abs _).trans hCS

end OSFieldStates

end
end SymmetryPhysics.LatticeGauge.U1NoMassGap
