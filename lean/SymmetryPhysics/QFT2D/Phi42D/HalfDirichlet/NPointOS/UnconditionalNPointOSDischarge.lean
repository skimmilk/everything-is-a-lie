/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.UnconditionalNPointOSSymmetries

/-!
# Unconditional Reversal, Jost-Point `CPT`, and `DirHDNPointOSLaplaceRep` for ALL `k : ℕ`

Proves for EVERY `k : ℕ`, EVERY `m > 0`, and EVERY `lam ≥ 0` (with zero extra hypotheses):
1. `uncondTube_rev_invariant`: global reversal invariance `uncondTube (ζ ∘ Fin.rev) = uncondTube ζ`
   on `ForwardTube2D k`.
2. `uncondTube_jost_cpt`: exact Jost-point `CPT` / total-reversal symmetry on ALL of `ExtendedTube2D k`.
3. `unconditionalDirHDNPointOSLaplaceRep hm hlam k : DirHDNPointOSLaplaceRep hm hlam k`:
   unconditionally discharges `DirHDNPointOSLaplaceRep` (and hence ALL clauses of
   `conditional_phi4_2d_HD_npoint_wightman_of_osLaplaceRep`, including its `CPT` clause) for ALL `k`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Topology Classical
open MeasureTheory Filter Complex

noncomputable section

section UnconditionalDischarge

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

/-- **Global Reversal Invariance** `uncondTube (ζ ∘ Fin.rev) = uncondTube ζ` on `ForwardTube2D k`. -/
theorem uncondTube_rev_invariant (k : ℕ) (ζ : Fin k → ℂ × ℂ) (hζ : ζ ∈ ForwardTube2D k) :
    uncondTube hm hlam k (fun j => ζ (Fin.rev j)) = uncondTube hm hlam k ζ := by
  by_cases hk : k = 0
  · subst hk; congr 1; funext j; exact Fin.elim0 j
  have hrev_mem : ∀ w ∈ ForwardTube2D k, (fun j => w (Fin.rev j)) ∈ ForwardTube2D k :=
    fun w hw j => hw (Fin.rev j)
  have hF1_diff : DifferentiableOn ℂ (fun w => uncondTube hm hlam k (fun j => w (Fin.rev j))) (ForwardTube2D k) :=
    (uncondTube_differentiableOn hm hlam k).comp
      (differentiable_pi.mpr fun j => differentiable_apply (Fin.rev j)).differentiableOn hrev_mem
  refine forwardTube_eqOn_of_euclid hF1_diff (uncondTube_differentiableOn hm hlam k) (fun τ hτ y => ?_) hζ
  have hmem_t : (fun j : Fin k => ((τ j : ℂ), (y j : ℂ))) ∈ ForwardTube2D k := fun j => by
    change |((y j : ℝ) : ℂ).im| < ((τ j : ℝ) : ℂ).re; simp [hτ j]
  have hlim1 := tendsto_euclid_bump_integral (isOpen_forwardTube2D k) hF1_diff.continuousOn τ y hmem_t
  have hlim2 := tendsto_euclid_bump_integral (isOpen_forwardTube2D k) (uncondTube_differentiableOn hm hlam k).continuousOn τ y hmem_t
  have hmin_pos : 0 < Finset.univ.inf' ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩ τ :=
    (Finset.lt_inf'_iff _).mpr fun j _ => hτ j
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 / Finset.univ.inf' ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩ τ)
  have hev_eq : ∀ᶠ n : ℕ in atTop,
      (let ε : ℝ := (1 : ℝ) / ((n : ℝ) + 1); have hε : 0 < ε := by positivity
       ∫ x : Fin (k + 1) → ℝ × ℝ,
         (∏ i : Fin (k + 1), (((gevreyScaledBump ε hε).fn.translate (cumEuclidPt τ y i)).toFun (x i) : ℂ)) *
           uncondTube hm hlam k (fun j => euclidDiffC x (Fin.rev j))) =
      (let ε : ℝ := (1 : ℝ) / ((n : ℝ) + 1); have hε : 0 < ε := by positivity
       ∫ x : Fin (k + 1) → ℝ × ℝ,
         (∏ i : Fin (k + 1), (((gevreyScaledBump ε hε).fn.translate (cumEuclidPt τ y i)).toFun (x i) : ℂ)) *
           uncondTube hm hlam k (euclidDiffC x)) := by
    refine eventually_atTop.mpr ⟨N₀, fun n hn => ?_⟩
    dsimp only
    let ε : ℝ := (1 : ℝ) / ((n : ℝ) + 1)
    have hε : 0 < ε := by dsimp only [ε]; positivity
    let ρ : TestFnR2 := (gevreyScaledBump ε hε).fn
    let g₁ (i : Fin (k + 1)) : TestFnR2 := ρ.translate (cumEuclidPt τ y i)
    let g₂ (i : Fin (k + 1)) : TestFnR2 := (g₁ (Fin.rev i)).rotate Real.pi
    have hε_small (j : Fin k) : 2 * ε < τ j := by
      have h1 : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have h2 : 2 / Finset.univ.inf' ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩ τ < (n : ℝ) + 1 := by linarith
      have h3 := (div_lt_iff₀ hmin_pos).mp h2
      have h4 : 2 * ε < Finset.univ.inf' ⟨⟨0, Nat.pos_of_ne_zero hk⟩, Finset.mem_univ _⟩ τ := by
        dsimp only [ε]; rw [mul_one_div, div_lt_iff₀ (by positivity)]; linarith
      exact lt_of_lt_of_le h4 (Finset.inf'_le _ (Finset.mem_univ j))
    have hord1 : ∀ x : Fin (k + 1) → ℝ × ℝ, (∀ i, x i ∈ tsupport (g₁ i).toFun) →
        ∀ j : Fin k, (x j.castSucc).1 < (x j.succ).1 := fun x hx j => by
      have habs (i : Fin (k + 1)) : |(x i).1 - (cumEuclidPt τ y i).1| ≤ ε / 2 :=
        (closure_minimal (fun u hu => (gevreyScaledBump_abs_le_half hε hu).1)
          (isClosed_le (continuous_fst.sub continuous_const).abs continuous_const)) (hx i)
      have hcd := (cumEuclidPt_diff τ y j).1
      linarith [(abs_le.mp (habs j.succ)).1, (abs_le.mp (habs j.castSucc)).2, hε_small j]
    have hord2 : ∀ x : Fin (k + 1) → ℝ × ℝ, (∀ i, x i ∈ tsupport (g₂ i).toFun) →
        ∀ j : Fin k, (x j.castSucc).1 < (x j.succ).1 := fun x hx j => by
      have habs (i : Fin (k + 1)) : |(x i).1 + (cumEuclidPt τ y (Fin.rev i)).1| ≤ ε / 2 :=
        (closure_minimal (fun u hu => by
          have hraw := (gevreyScaledBump_abs_le_half hε hu).1
          have hpi : (rot2D (-Real.pi) u).1 = -u.1 := by simp [rot2D]
          dsimp only at hraw; rw [hpi] at hraw
          change |u.1 + (cumEuclidPt τ y (Fin.rev i)).1| ≤ ε / 2
          rwa [show |u.1 + (cumEuclidPt τ y (Fin.rev i)).1| = |-u.1 - (cumEuclidPt τ y (Fin.rev i)).1| by
            rw [← abs_neg]; congr 1; ring])
          (isClosed_le (continuous_fst.add continuous_const).abs continuous_const)) (hx i)
      have hs1 : (Fin.rev j).succ = Fin.rev j.castSucc := by ext; simp [Fin.val_rev]; omega
      have hs2 : (Fin.rev j).castSucc = Fin.rev j.succ := by ext; simp [Fin.val_rev]
      have hcd := (cumEuclidPt_diff τ y (Fin.rev j)).1
      rw [hs1, hs2] at hcd
      linarith [(abs_le.mp (habs j.succ)).1, (abs_le.mp (habs j.castSucc)).2, hε_small (Fin.rev j)]
    have hS_eq : phi4R2HDSchwinger m hm lam hlam (k + 1) g₂ = phi4R2HDSchwinger m hm lam hlam (k + 1) g₁ := by
      calc phi4R2HDSchwinger m hm lam hlam (k + 1) g₂
          = phi4R2HDSchwinger m hm lam hlam (k + 1) (fun i => g₁ (Fin.rev i)) :=
            phi4R2HDSchwinger_rotate hm hlam Real.pi (k + 1) (fun i => g₁ (Fin.rev i))
        _ = phi4R2HDSchwinger m hm lam hlam (k + 1) g₁ :=
            phi4R2HDSchwinger_perm hm hlam Fin.revPerm g₁
    have hm1 : ((phi4R2HDSchwinger m hm lam hlam (k + 1) g₁ : ℝ) : ℂ) =
        ∫ x : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((g₁ i).toFun (x i) : ℂ)) *
          uncondTube hm hlam k (euclidDiffC x) := uncondTube_euclid_match hm hlam k g₁ hord1
    have hm2 : ((phi4R2HDSchwinger m hm lam hlam (k + 1) g₂ : ℝ) : ℂ) =
        ∫ x : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((g₂ i).toFun (x i) : ℂ)) *
          uncondTube hm hlam k (euclidDiffC x) := uncondTube_euclid_match hm hlam k g₂ hord2
    have hEqInt : ∫ x : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((g₂ i).toFun (x i) : ℂ)) *
          uncondTube hm hlam k (euclidDiffC x) =
        ∫ x : Fin (k + 1) → ℝ × ℝ, (∏ i : Fin (k + 1), ((g₁ i).toFun (x i) : ℂ)) *
          uncondTube hm hlam k (euclidDiffC x) := by
      rw [← hm2, ← hm1, hS_eq]
    let ePerm : (Fin (k + 1) → ℝ × ℝ) ≃ᵐ (Fin (k + 1) → ℝ × ℝ) :=
      MeasurableEquiv.piCongrLeft (fun _ : Fin (k + 1) => ℝ × ℝ) Fin.revPerm
    let eRot : (Fin (k + 1) → ℝ × ℝ) ≃ᵐ (Fin (k + 1) → ℝ × ℝ) :=
      MeasurableEquiv.piCongrRight fun _ => (rot2DHomeomorph Real.pi).toMeasurableEquiv
    let eBoth : (Fin (k + 1) → ℝ × ℝ) ≃ᵐ (Fin (k + 1) → ℝ × ℝ) := ePerm.trans eRot
    have hmp : MeasurePreserving eBoth volume volume :=
      (MeasureTheory.measurePreserving_pi _ _ fun _ => measurePreserving_rot2D Real.pi).comp
        (MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin (k + 1) => (volume : Measure (ℝ × ℝ))) Fin.revPerm)
    rw [← hEqInt]; symm; rw [← hmp.integral_comp' (f := eBoth)]
    refine integral_congr_ae (ae_of_all _ fun z => ?_)
    dsimp only
    have heBoth_apply (i : Fin (k + 1)) : eBoth z i = rot2D Real.pi (z (Fin.rev i)) := by
      have hp : ePerm z i = z (Fin.rev i) := by
        have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin (k + 1) => ℝ × ℝ) Fin.revPerm z (Fin.rev i)
        change Equiv.piCongrLeft (fun _ : Fin (k + 1) => ℝ × ℝ) Fin.revPerm z i = z (Fin.rev i)
        rwa [show Fin.revPerm (Fin.rev i) = i from Fin.rev_rev i] at h
      change rot2D Real.pi (ePerm z i) = rot2D Real.pi (z (Fin.rev i))
      rw [hp]
    have hprod_eq : (∏ i : Fin (k + 1), ((g₂ i).toFun (eBoth z i) : ℂ)) =
        ∏ i : Fin (k + 1), ((g₁ i).toFun (z i) : ℂ) := by
      have hterm (i : Fin (k + 1)) : ((g₂ i).toFun (eBoth z i) : ℂ) = ((g₁ (Fin.rev i)).toFun (z (Fin.rev i)) : ℂ) := by
        rw [heBoth_apply i]; congr 1
        change (g₁ (Fin.rev i)).toFun (rot2D (-Real.pi) (rot2D Real.pi (z (Fin.rev i)))) = _
        rw [rot2D_cancel_neg]
      simp_rw [hterm]
      exact Equiv.prod_comp Fin.revPerm fun i => ((g₁ i).toFun (z i) : ℂ)
    have hdiff_eq : euclidDiffC (eBoth z) = fun j => euclidDiffC z (Fin.rev j) := by
      funext j
      have hs1 : (Fin.rev j).succ = Fin.rev j.castSucc := by ext; simp [Fin.val_rev]; omega
      have hs2 : (Fin.rev j).castSucc = Fin.rev j.succ := by ext; simp [Fin.val_rev]
      ext <;> simp only [euclidDiffC, heBoth_apply, rot2D, Real.cos_pi, Real.sin_pi, ← hs1, ← hs2] <;> push_cast <;> ring
    rw [hprod_eq, hdiff_eq]
  exact tendsto_nhds_unique (hlim1.congr' hev_eq) hlim2

/-- **Unconditional Jost-Point `CPT` / Total-Reversal Symmetry** on ALL of `ExtendedTube2D k`. -/
theorem uncondTube_jost_cpt (k : ℕ) {z : Fin k → ℂ × ℂ} (hz : z ∈ ExtendedTube2D k) :
    bhwExtend2D (uncondTube hm hlam k) (totalReversal2D k z) =
      bhwExtend2D (uncondTube hm hlam k) z := by
  rcases hz with ⟨α, hα⟩
  have hrev_mem : rot2DCVec k (α + (Real.pi : ℂ)) (totalReversal2D k z) ∈ ForwardTube2D k := fun j => by
    change rot2DC (α + (Real.pi : ℂ)) (-(z (Fin.rev j))) ∈ euclidTube2D
    rw [← rot2DC_add, rot2DC_pi, neg_neg]
    exact hα (Fin.rev j)
  rw [bhwExtend2D_eq_of_mem (uncondTube_differentiableOn hm hlam k) (uncondTube_so2_invariant hm hlam k) hrev_mem,
      bhwExtend2D_eq_of_mem (uncondTube_differentiableOn hm hlam k) (uncondTube_so2_invariant hm hlam k) hα]
  have harg : rot2DCVec k (α + (Real.pi : ℂ)) (totalReversal2D k z) = fun j => (rot2DCVec k α z) (Fin.rev j) := by
    funext j; change rot2DC (α + (Real.pi : ℂ)) (-(z (Fin.rev j))) = rot2DC α (z (Fin.rev j))
    rw [← rot2DC_add, rot2DC_pi, neg_neg]
  rw [harg]
  exact uncondTube_rev_invariant hm hlam k (rot2DCVec k α z) hα

/-- **Unconditional `DirHDNPointOSLaplaceRep hm hlam k`** for EVERY `k : ℕ`, `m > 0`, `lam ≥ 0`. -/
def unconditionalDirHDNPointOSLaplaceRep (k : ℕ) : DirHDNPointOSLaplaceRep hm hlam k :=
  let hbd := uncondTube_poly_bound hm hlam k
  let C_u := hbd.choose
  let P_u := hbd.choose_spec.choose
  let Q_u := hbd.choose_spec.choose_spec.choose
  let hC_u := hbd.choose_spec.choose_spec.choose_spec.1
  let hW_bd := hbd.choose_spec.choose_spec.choose_spec.2
  let D : DirHDTemperedNPointData k :=
    polytubeLaplaceData hC_u (uncondTube_differentiableOn hm hlam k) hW_bd
  have hD_eq : ∀ ζ ∈ ForwardTube2D k, dirHDTemperedTube D ζ = uncondTube hm hlam k ζ :=
    fun _ hζ => polytubeLaplaceData_tube_eq hC_u (uncondTube_differentiableOn hm hlam k) hW_bd hζ
  { data := D
    so2_invariant := fun θ ζ hζ hrot => by
      rw [hD_eq _ hrot, hD_eq _ hζ]
      exact uncondTube_so2_invariant hm hlam k θ ζ hζ hrot
    euclid_match := fun g hord => by
      rw [uncondTube_euclid_match hm hlam k g hord]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      by_cases hx : ∀ i : Fin (k + 1), x i ∈ tsupport (g i).toFun
      · congr 1; symm
        exact hD_eq (euclidDiffC x) fun j => by
          change |(((x j.succ).2 - (x j.castSucc).2 : ℝ) : ℂ).im| < (((x j.succ).1 - (x j.castSucc).1 : ℝ) : ℂ).re
          simp only [Complex.ofReal_im, abs_zero, Complex.ofReal_re, sub_pos]
          exact hord x hx j
      · push Not at hx; rcases hx with ⟨i, hi⟩
        have h0 : (∏ j : Fin (k + 1), ((g j).toFun (x j) : ℂ)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) (by simp [image_eq_zero_of_notMem_tsupport hi])
        simp [h0] }

theorem unconditionalDirHDNPointOSLaplaceRep_tube_eq (k : ℕ) {ζ : Fin k → ℂ × ℂ}
    (hζ : ζ ∈ ForwardTube2D k) :
    dirHDTemperedTube (unconditionalDirHDNPointOSLaplaceRep hm hlam k).data ζ =
      uncondTube hm hlam k ζ := by
  unfold unconditionalDirHDNPointOSLaplaceRep; dsimp only
  exact polytubeLaplaceData_tube_eq _ (uncondTube_differentiableOn hm hlam k) _ hζ

theorem unconditionalDirHDNPointOSLaplaceRep_jost_cpt (k : ℕ) (ξ : Fin k → ℝ × ℝ)
    (hξ : IsJostPoint2D k ξ) :
    bhwExtend2D (dirHDTemperedTube (unconditionalDirHDNPointOSLaplaceRep hm hlam k).data)
        (totalReversal2D k (jostToMink2D ξ)) =
      bhwExtend2D (dirHDTemperedTube (unconditionalDirHDNPointOSLaplaceRep hm hlam k).data)
        (jostToMink2D ξ) := by
  have hz : jostToMink2D ξ ∈ ExtendedTube2D k := jostPoint2D_mem_extendedTube2D hξ
  have hbhw_eq {w : Fin k → ℂ × ℂ} (hw : w ∈ ExtendedTube2D k) :
      bhwExtend2D (dirHDTemperedTube (unconditionalDirHDNPointOSLaplaceRep hm hlam k).data) w =
        bhwExtend2D (uncondTube hm hlam k) w := by
    rcases hw with ⟨α, hα⟩
    rw [bhwExtend2D_eq_of_mem (dirHDTemperedTube_differentiableOn _)
          (unconditionalDirHDNPointOSLaplaceRep hm hlam k).so2_invariant hα,
        bhwExtend2D_eq_of_mem (uncondTube_differentiableOn hm hlam k)
          (uncondTube_so2_invariant hm hlam k) hα]
    exact unconditionalDirHDNPointOSLaplaceRep_tube_eq hm hlam k hα
  rw [hbhw_eq (totalReversal2D_maps_extendedTube2D k hz), hbhw_eq hz]
  exact uncondTube_jost_cpt hm hlam k hz

end UnconditionalDischarge

end

end SymmetryPhysics.QFT2D.Phi42D
