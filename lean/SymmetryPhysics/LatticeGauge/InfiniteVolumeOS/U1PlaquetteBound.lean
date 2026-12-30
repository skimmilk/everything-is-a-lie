/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.InfiniteVolumeOS.U1BulkState

/-!
# Uniform Strict Single-Plaquette Bound `< 1` for 4D Compact `U(1)` Villain LGT (`∀ β > 0`)

Proves that the infinite-volume free-BC expectation of the `t = 0` spatial reference plaquette
`refSpatialPlaqCurrentZ4` satisfies `u1BulkWilson β refSpatialPlaqCurrentZ4.1 < 1` for **EVERY
`β > 0`** via a single-link `π`-shift on one edge of the plaquette (affecting at most 6 incident
plaquettes in 4D), yielding the uniform finite- and infinite-volume bound
`⟨W_p⟩ ≤ (1 - c(β)⁶) / (1 + c(β)⁶) < 1` with `c(β) = exp(-(β/2) π²) / V_β(0) ∈ (0, 1]`.
-/

namespace SymmetryPhysics.LatticeGauge.InfiniteVolumeOS

open scoped Real ENNReal BigOperators
open MeasureTheory Filter
open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4Strong SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1D4Villain SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.Z2D4Thermo

noncomputable section

private lemma villainWeightU1_bounds {β : ℝ} (hβ : 0 < β) (φ : U1) :
    Real.exp (-(β / 2) * Real.pi ^ 2) ≤ villainWeightU1 β φ ∧
    villainWeightU1 β φ ≤ villainWeight β 0 := by
  refine ⟨?_, ?_⟩
  · induction φ using QuotientAddGroup.induction_on with | H t =>
    rw [villainWeightU1_coe]
    let k : ℤ := round (t / (2 * Real.pi))
    have hRound : |t / (2 * Real.pi) - (k : ℝ)| ≤ 1 / 2 := abs_sub_round (t / (2 * Real.pi))
    have hPi : 0 < 2 * Real.pi := by positivity
    have hDist : |t - 2 * Real.pi * (k : ℝ)| ≤ Real.pi := by
      have hEq : t - 2 * Real.pi * (k : ℝ) = (2 * Real.pi) * (t / (2 * Real.pi) - (k : ℝ)) := by
        field_simp [hPi.ne']
      rw [hEq, abs_mul, abs_of_pos hPi]; nlinarith
    have hSq : (t - 2 * Real.pi * (k : ℝ)) ^ 2 ≤ Real.pi ^ 2 := by
      have h1 : |t - 2 * Real.pi * (k : ℝ)| ≤ |Real.pi| := by rwa [abs_of_pos Real.pi_pos]
      simpa using sq_le_sq.mpr h1
    have hTerm : Real.exp (-(β / 2) * Real.pi ^ 2) ≤
        Real.exp (-(β / 2) * (t - 2 * Real.pi * (k : ℝ)) ^ 2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    exact hTerm.trans ((summable_villainWeight hβ t).le_tsum k fun _ _ => (Real.exp_pos _).le)
  · have hP := congrArg Complex.re (villainWeightU1_poisson_expansion hβ φ)
    have hP0 := congrArg Complex.re (villainWeightU1_poisson_expansion hβ 0)
    have hSum : Summable (fun m : ℤ => (Real.exp (-((m : ℝ) ^ 2 / (2 * β))) : ℂ) * u1Char m φ) :=
      Summable.of_norm_bounded (summable_exp_neg_sq_div hβ) fun m => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_u1Char, mul_one]
    have hSum0 : Summable (fun m : ℤ => (Real.exp (-((m : ℝ) ^ 2 / (2 * β))) : ℂ) * u1Char m 0) :=
      Summable.of_norm_bounded (summable_exp_neg_sq_div hβ) fun m => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, norm_u1Char, mul_one]
    have hReSum : (∑' m : ℤ, (Real.exp (-((m : ℝ) ^ 2 / (2 * β))) : ℂ) * u1Char m φ).re =
        ∑' m : ℤ, Real.exp (-((m : ℝ) ^ 2 / (2 * β))) * (u1Char m φ).re := by
      rw [Complex.re_tsum hSum]; exact tsum_congr fun m => Complex.re_ofReal_mul _ _
    have hReSum0 : (∑' m : ℤ, (Real.exp (-((m : ℝ) ^ 2 / (2 * β))) : ℂ) * u1Char m 0).re =
        ∑' m : ℤ, Real.exp (-((m : ℝ) ^ 2 / (2 * β))) := by
      rw [Complex.re_tsum hSum0]
      exact tsum_congr fun m => by rw [u1Char_zero_arg, mul_one, Complex.ofReal_re]
    simp only [Complex.ofReal_re, Complex.re_ofReal_mul, hReSum, hReSum0] at hP hP0
    have h0 : villainWeightU1 β 0 = villainWeight β 0 := villainWeightU1_coe β 0
    rw [hP, ← h0, hP0]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    have hSummL : Summable (fun m : ℤ => Real.exp (-((m : ℝ) ^ 2 / (2 * β))) * (u1Char m φ).re) :=
      Summable.of_norm_bounded (summable_exp_neg_sq_div hβ) fun m => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_right (Real.exp_pos _).le ((Complex.abs_re_le_norm _).trans_eq (norm_u1Char m φ))
    exact hSummL.tsum_le_tsum (fun m => mul_le_of_le_one_right (Real.exp_pos _).le
      ((le_abs_self _).trans ((Complex.abs_re_le_norm _).trans_eq (norm_u1Char m φ))))
      (summable_exp_neg_sq_div hβ)

/-- **Uniform Strict Single-Plaquette Bound (`∀ β > 0`):**
The `t = 0` spatial reference plaquette satisfies `u1BulkWilson β refSpatialPlaqCurrentZ4.1 < 1`
for EVERY `β > 0` (via a 1-link `π`-shift affecting at most 6 incident plaquettes). -/
theorem u1BulkWilson_refPlaq_lt_one {β : ℝ} (hβ : 0 < β) :
    u1BulkWilson β refSpatialPlaqCurrentZ4.1 < 1 := by
  let c : ℝ := Real.exp (-(β / 2) * Real.pi ^ 2) / villainWeight β 0
  have hcPos : 0 < c := div_pos (Real.exp_pos _) (villainWeight_pos hβ 0)
  have hcLe1 : c ≤ 1 := by
    rw [div_le_one (villainWeight_pos hβ 0)]
    have h0 := (villainWeightU1_bounds hβ 0).1
    rwa [show villainWeightU1 β 0 = villainWeight β 0 from villainWeightU1_coe β 0] at h0
  have hBound : u1BulkWilson β refSpatialPlaqCurrentZ4.1 ≤ (1 - c ^ 6) / (1 + c ^ 6) := by
    refine le_of_tendsto (tendsto_u1CurrentBoxExpect_centeredBox refSpatialPlaqCurrentZ4.1 hβ) ?_
    filter_upwards [Filter.eventually_ge_atTop 2] with n hn
    let L := centeredBoxL n
    let lo := centeredBoxLo n
    have hIn : CurrentInBoxU1 lo L refSpatialPlaqCurrentZ4.1.1 := by
      intro e he
      have hne : plaqCurrentRaw refSpatialPlaqZ4 e ≠ 0 := Finsupp.mem_support_iff.mp he
      unfold plaqCurrentRaw refSpatialPlaqZ4 at hne
      simp only [Finsupp.sub_apply, Finsupp.add_apply, Finsupp.single_apply] at hne
      have hCase : e = (0, 0) ∨ e = (1, stepZ4 0 0) ∨ e = (0, stepZ4 0 1) ∨ e = (1, 0) := by
        by_contra hNot; push Not at hNot
        simp [eq_comm, hNot.1, hNot.2.1, hNot.2.2.1, hNot.2.2.2] at hne
      rcases hCase with rfl | rfl | rfl | rfl <;>
        (intro ρ; fin_cases ρ <;> simp [lo, L, centeredBoxLo, centeredBoxL, isoL, stepZ4] <;> omega)
    let e₀ : BoxCell L 1 := ⟨(dir1 0, fun _ => ⟨n, by simp [L, centeredBoxL, isoL]; omega⟩),
      fun μ hμ => by
        have h0 : μ = 0 := Finset.mem_singleton.mp hμ
        subst h0; simp [L, centeredBoxL, isoL]; omega⟩
    let flipEquiv : BoxConfig4D L ≃ᵐ BoxConfig4D L :=
      MeasurableEquiv.piCongrRight fun e =>
        if e = e₀ then MeasurableEquiv.addRight (Real.pi : U1) else MeasurableEquiv.refl U1
    let flip : BoxConfig4D L → BoxConfig4D L := flipEquiv
    have hFlipApply : ∀ (A : BoxConfig4D L) (e : BoxCell L 1),
        flip A e = if e = e₀ then A e + (Real.pi : U1) else A e := fun A e => by
      dsimp only [flip, flipEquiv, MeasurableEquiv.piCongrRight]
      by_cases he : e = e₀ <;> simp [he]
    have hMP : MeasurePreserving flipEquiv (μBox4D L) (μBox4D L) := by
      unfold μBox4D
      have : ∀ _ : BoxCell L 1, SigmaFinite u1HaarMeasure := fun _ => inferInstance
      refine MeasureTheory.measurePreserving_pi (fun _ : BoxCell L 1 => u1HaarMeasure)
        (fun _ : BoxCell L 1 => u1HaarMeasure) fun e => ?_
      dsimp only [flipEquiv, MeasurableEquiv.piCongrRight]
      by_cases he : e = e₀
      · simp only [he, ↓reduceIte]; exact MeasureTheory.measurePreserving_add_right u1HaarMeasure (Real.pi : U1)
      · simp only [he, ↓reduceIte]; exact MeasurePreserving.id u1HaarMeasure
    let J₀ : BCochain ℤ L 1 := restrictCurrentToBox lo L refSpatialPlaqCurrentZ4.1.1
    have hJ₀e₀ : J₀ e₀ = 1 := by
      unfold J₀ restrictCurrentToBox
      have hEmb : embedBoxCell1 lo e₀ = (0, 0) := by
        refine Prod.ext (dir1Equiv.symm_apply_apply 0) (funext fun ρ => ?_)
        simp [embedBoxCell1, e₀, lo, centeredBoxLo]
      rw [hEmb]
      change plaqCurrentRaw refSpatialPlaqZ4 (0, 0) = 1
      unfold plaqCurrentRaw refSpatialPlaqZ4
      have hs0 : (stepZ4 (0 : SiteZ4) 1) ≠ 0 := stepZ4_ne_self 0 1
      simp [hs0]
    have hCosFlip : ∀ A : BoxConfig4D L, u1TorusCos (fun e => 1 * J₀ e) (flip A) =
        -u1TorusCos (fun e => 1 * J₀ e) A := fun A => by
      have hChar : u1TorusChar (fun e => 1 * J₀ e) (flip A) = -u1TorusChar (fun e => 1 * J₀ e) A := by
        unfold u1TorusChar
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e₀), ← Finset.mul_prod_erase _ _ (Finset.mem_univ e₀)]
        have hRest : (∏ e ∈ Finset.univ.erase e₀, u1Char (1 * J₀ e) (flip A e)) =
            ∏ e ∈ Finset.univ.erase e₀, u1Char (1 * J₀ e) (A e) :=
          Finset.prod_congr rfl fun e he => by rw [hFlipApply, if_neg (Finset.mem_erase.mp he).1]
        have hPi : u1Char 1 (Real.pi : U1) = -1 := by
          rw [u1Char_coe, Int.cast_one, mul_one, mul_comm]; exact Complex.exp_pi_mul_I
        rw [hRest, hFlipApply, if_pos rfl]; dsimp only
        rw [hJ₀e₀, mul_one, u1Char_add, hPi]; ring
      unfold u1TorusCos; rw [hChar, Complex.neg_re]
    let incSet : Finset (BoxCell L 2) := Finset.univ.filter fun p => plaqInc L p e₀ ≠ 0
    have hCard : incSet.card ≤ 6 := by
      have hSub : incSet ⊆ ((Finset.univ : Finset (Fin 4)).erase 0).biUnion fun ν =>
          Finset.univ.filter fun p : BoxCell L 2 =>
            p.1.1.1 = {0, ν} ∧ (p.1.2 ν = e₀.1.2 ν ∨ (p.1.2 ν).val + 1 = (e₀.1.2 ν).val) ∧
            ∀ ρ, ρ ≠ ν → p.1.2 ρ = e₀.1.2 ρ := by
        intro p hp
        have hne : plaqInc L p e₀ ≠ 0 := (Finset.mem_filter.mp hp).2
        have hEx : ∃ (ν : Fin 4) (hν : ν ∈ p.1.1.1), boxFacePlus p ν hν = e₀ ∨ boxFaceMinus p ν hν = e₀ := by
          by_contra hAll; push Not at hAll; apply hne; unfold plaqInc
          refine Finset.sum_eq_zero fun ν _ => ?_
          by_cases hν : ν ∈ p.1.1.1
          · rw [dif_pos hν]; rcases hAll ν hν with ⟨h1, h2⟩; rw [if_neg h1, if_neg h2]; ring
          · rw [dif_neg hν]
        rcases hEx with ⟨ν, hνp, hFace⟩
        have hν0 : ν ≠ 0 := fun h => by
          subst h; rcases hFace with hF | hF
          · have hDir := congrArg (fun c : BoxCell L 1 => (0 : Fin 4) ∈ c.1.1.1) hF
            simp [boxFacePlus, e₀, dir1] at hDir
          · have hDir := congrArg (fun c : BoxCell L 1 => (0 : Fin 4) ∈ c.1.1.1) hF
            simp [boxFaceMinus, e₀, dir1] at hDir
        have hDirP : p.1.1.1 = {0, ν} := by
          have hErase : p.1.1.1.erase ν = {0} := by
            rcases hFace with hF | hF <;> exact congrArg (fun c : BoxCell L 1 => c.1.1.1) hF
          rw [← Finset.insert_erase hνp, hErase, Finset.pair_comm]
        refine Finset.mem_biUnion.mpr ⟨ν, Finset.mem_erase.mpr ⟨hν0, Finset.mem_univ _⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, hDirP, ?_, ?_⟩⟩
        · rcases hFace with hF | hF
          · right; have hV := congrArg (fun c : BoxCell L 1 => (c.1.2 ν).val) hF
            simpa [boxFacePlus] using hV
          · left; exact congrArg (fun c : BoxCell L 1 => c.1.2 ν) hF
        · intro ρ hρ; rcases hFace with hF | hF
          · have hV := congrArg (fun c : BoxCell L 1 => c.1.2 ρ) hF
            simpa [boxFacePlus, hρ] using hV
          · exact congrArg (fun c : BoxCell L 1 => c.1.2 ρ) hF
      have hEach : ∀ ν ∈ ((Finset.univ : Finset (Fin 4)).erase 0),
          (Finset.univ.filter fun p : BoxCell L 2 =>
            p.1.1.1 = {0, ν} ∧ (p.1.2 ν = e₀.1.2 ν ∨ (p.1.2 ν).val + 1 = (e₀.1.2 ν).val) ∧
            ∀ ρ, ρ ≠ ν → p.1.2 ρ = e₀.1.2 ρ).card ≤ 2 := fun ν _ => by
        let f : BoxCell L 2 → Bool := fun p => decide (p.1.2 ν = e₀.1.2 ν)
        have hInj : Set.InjOn f (Finset.univ.filter fun p : BoxCell L 2 =>
            p.1.1.1 = {0, ν} ∧ (p.1.2 ν = e₀.1.2 ν ∨ (p.1.2 ν).val + 1 = (e₀.1.2 ν).val) ∧
            ∀ ρ, ρ ≠ ν → p.1.2 ρ = e₀.1.2 ρ) := by
          intro p₁ hp₁ p₂ hp₂ hEq
          rcases (Finset.mem_filter.mp hp₁).2 with ⟨hd1, hv1, hr1⟩
          rcases (Finset.mem_filter.mp hp₂).2 with ⟨hd2, hv2, hr2⟩
          refine boxCell_ext (hd1.trans hd2.symm) fun ρ => ?_
          by_cases hρ : ρ = ν
          · subst hρ
            by_cases h1 : p₁.1.2 ρ = e₀.1.2 ρ
            · have h2 : p₂.1.2 ρ = e₀.1.2 ρ := by
                have hb : decide (p₁.1.2 ρ = e₀.1.2 ρ) = decide (p₂.1.2 ρ = e₀.1.2 ρ) := hEq
                rw [decide_eq_true h1] at hb; exact of_decide_eq_true hb.symm
              rw [h1, h2]
            · have h2 : p₂.1.2 ρ ≠ e₀.1.2 ρ := fun h2 => by
                have hb : decide (p₁.1.2 ρ = e₀.1.2 ρ) = decide (p₂.1.2 ρ = e₀.1.2 ρ) := hEq
                rw [decide_eq_false h1, decide_eq_true h2] at hb; exact Bool.false_ne_true hb
              have h1' : (p₁.1.2 ρ).val + 1 = (e₀.1.2 ρ).val := hv1.resolve_left h1
              have h2' : (p₂.1.2 ρ).val + 1 = (e₀.1.2 ρ).val := hv2.resolve_left h2
              omega
          · rw [hr1 ρ hρ, hr2 ρ hρ]
        exact (Finset.card_le_card_of_injOn f (fun _ _ => Finset.mem_univ _) hInj).trans (by simp)
      calc incSet.card ≤ _ := Finset.card_le_card hSub
        _ ≤ ∑ ν ∈ ((Finset.univ : Finset (Fin 4)).erase 0), _ := Finset.card_biUnion_le
        _ ≤ ∑ _ν ∈ ((Finset.univ : Finset (Fin 4)).erase 0), 2 := Finset.sum_le_sum hEach
        _ = 6 := by decide
    have hWtRatio : ∀ A : BoxConfig4D L,
        c ^ 6 * boxVillainWeight L β A ≤ boxVillainWeight L β (flip A) := fun A => by
      have hPow : c ^ 6 ≤ c ^ incSet.card := pow_le_pow_of_le_one hcPos.le hcLe1 hCard
      refine (mul_le_mul_of_nonneg_right hPow (boxVillainWeight_pos L hβ A).le).trans ?_
      unfold boxVillainWeight
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p : BoxCell L 2 => plaqInc L p e₀ ≠ 0),
        ← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p : BoxCell L 2 => plaqInc L p e₀ ≠ 0)]
      have hOut : (∏ p ∈ Finset.univ.filter (fun p : BoxCell L 2 => ¬ plaqInc L p e₀ ≠ 0),
          villainWeightU1 β (boxPlaqAngle L (flip A) p)) =
          ∏ p ∈ Finset.univ.filter (fun p : BoxCell L 2 => ¬ plaqInc L p e₀ ≠ 0),
          villainWeightU1 β (boxPlaqAngle L A p) := by
        refine Finset.prod_congr rfl fun p hp => ?_
        have h0 : plaqInc L p e₀ = 0 := not_not.mp (Finset.mem_filter.mp hp).2
        congr 1; rw [boxPlaqAngle_eq_linearU1Hom, boxPlaqAngle_eq_linearU1Hom]
        unfold linearU1Hom; simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk]
        refine Finset.sum_congr rfl fun e _ => ?_
        by_cases he : e = e₀
        · subst he; simp [h0]
        · rw [hFlipApply, if_neg he]
      rw [hOut, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (Finset.prod_nonneg fun _ _ => (villainWeightU1_pos hβ _).le)
      change c ^ incSet.card * ∏ p ∈ incSet, villainWeightU1 β (boxPlaqAngle L A p) ≤
        ∏ p ∈ incSet, villainWeightU1 β (boxPlaqAngle L (flip A) p)
      rw [← Finset.prod_const, ← Finset.prod_mul_distrib]
      refine Finset.prod_le_prod (fun _ _ => mul_nonneg hcPos.le (villainWeightU1_pos hβ _).le) fun p _ => ?_
      have h1 := (villainWeightU1_bounds hβ (boxPlaqAngle L A p)).2
      have h2 := (villainWeightU1_bounds hβ (boxPlaqAngle L (flip A) p)).1
      calc c * villainWeightU1 β (boxPlaqAngle L A p)
          ≤ c * villainWeight β 0 := mul_le_mul_of_nonneg_left h1 hcPos.le
        _ = Real.exp (-(β / 2) * Real.pi ^ 2) := div_mul_cancel₀ _ (villainWeight_pos hβ 0).ne'
        _ ≤ villainWeightU1 β (boxPlaqAngle L (flip A) p) := h2
    have hInt1 : Integrable (fun A : BoxConfig4D L => (1 + u1TorusCos (fun e => 1 * J₀ e) A) * boxVillainWeight L β A) (μBox4D L) :=
      ((continuous_const.add (continuous_u1TorusCos _)).mul (continuous_boxVillainSubsetWeight L Finset.univ hβ)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hContFlip : Continuous flip := continuous_pi fun e => by
      have hEq : (fun A : BoxConfig4D L => flip A e) = fun A => if e = e₀ then A e + (Real.pi : U1) else A e :=
        funext fun A => hFlipApply A e
      rw [hEq]; by_cases he : e = e₀ <;> simp only [he, ↓reduceIte] <;> fun_prop
    have hInt2 : Integrable (fun A : BoxConfig4D L => (1 + u1TorusCos (fun e => 1 * J₀ e) A) * boxVillainWeight L β (flip A)) (μBox4D L) :=
      ((continuous_const.add (continuous_u1TorusCos _)).mul
        ((continuous_boxVillainSubsetWeight L Finset.univ hβ).comp hContFlip)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hMonoInt : c ^ 6 * ∫ A : BoxConfig4D L, (1 + u1TorusCos (fun e => 1 * J₀ e) A) * boxVillainWeight L β A ∂(μBox4D L) ≤
        ∫ A : BoxConfig4D L, (1 + u1TorusCos (fun e => 1 * J₀ e) A) * boxVillainWeight L β (flip A) ∂(μBox4D L) := by
      rw [← integral_const_mul]
      refine integral_mono (hInt1.const_mul _) hInt2 fun A => ?_
      have hNonneg : 0 ≤ 1 + u1TorusCos (fun e => 1 * J₀ e) A := by
        have := (abs_le.mp (abs_u1TorusCos_le_one (fun e => 1 * J₀ e) A)).1; linarith
      calc c ^ 6 * ((1 + u1TorusCos (fun e => 1 * J₀ e) A) * boxVillainWeight L β A)
          = (1 + u1TorusCos (fun e => 1 * J₀ e) A) * (c ^ 6 * boxVillainWeight L β A) := by ring
        _ ≤ (1 + u1TorusCos (fun e => 1 * J₀ e) A) * boxVillainWeight L β (flip A) :=
          mul_le_mul_of_nonneg_left (hWtRatio A) hNonneg
    have hFlipInt : ∫ A : BoxConfig4D L, (1 + u1TorusCos (fun e => 1 * J₀ e) A) * boxVillainWeight L β (flip A) ∂(μBox4D L) =
        ∫ A : BoxConfig4D L, (1 - u1TorusCos (fun e => 1 * J₀ e) A) * boxVillainWeight L β A ∂(μBox4D L) := by
      have hSub : (fun A : BoxConfig4D L => (1 + u1TorusCos (fun e => 1 * J₀ e) A) * boxVillainWeight L β (flip A)) =
          fun A => (1 - u1TorusCos (fun e => 1 * J₀ e) (flip A)) * boxVillainWeight L β (flip A) :=
        funext fun A => by rw [hCosFlip A]; ring
      rw [hSub]
      exact hMP.integral_comp' (g := fun A : BoxConfig4D L => (1 - u1TorusCos (fun e => 1 * J₀ e) A) * boxVillainWeight L β A)
    set Z := boxVillainSubsetZ L Finset.univ β
    set N := ∫ A : BoxConfig4D L, u1TorusCos (fun e => 1 * J₀ e) A * boxVillainWeight L β A ∂(μBox4D L)
    have hZpos : 0 < Z := boxVillainSubsetZ_pos L Finset.univ hβ
    have hIntW : Integrable (boxVillainWeight L β) (μBox4D L) :=
      (continuous_boxVillainSubsetWeight L Finset.univ hβ).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hIntNW : Integrable (fun A : BoxConfig4D L => u1TorusCos (fun e => 1 * J₀ e) A * boxVillainWeight L β A) (μBox4D L) :=
      ((continuous_u1TorusCos _).mul (continuous_boxVillainSubsetWeight L Finset.univ hβ)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hPlus : ∫ A : BoxConfig4D L, (1 + u1TorusCos (fun e => 1 * J₀ e) A) * boxVillainWeight L β A ∂(μBox4D L) = Z + N := by
      have hEq : (fun A : BoxConfig4D L => (1 + u1TorusCos (fun e => 1 * J₀ e) A) * boxVillainWeight L β A) =
          fun A => boxVillainWeight L β A + u1TorusCos (fun e => 1 * J₀ e) A * boxVillainWeight L β A :=
        funext fun A => by ring
      rw [hEq, integral_add hIntW hIntNW]; rfl
    have hMinus : ∫ A : BoxConfig4D L, (1 - u1TorusCos (fun e => 1 * J₀ e) A) * boxVillainWeight L β A ∂(μBox4D L) = Z - N := by
      have hEq : (fun A : BoxConfig4D L => (1 - u1TorusCos (fun e => 1 * J₀ e) A) * boxVillainWeight L β A) =
          fun A => boxVillainWeight L β A - u1TorusCos (fun e => 1 * J₀ e) A * boxVillainWeight L β A :=
        funext fun A => by ring
      rw [hEq, integral_sub hIntW hIntNW]; rfl
    have hIneq : c ^ 6 * (Z + N) ≤ Z - N := by rwa [hFlipInt, hPlus, hMinus] at hMonoInt
    have hc6Pos : 0 < c ^ 6 := pow_pos hcPos 6
    unfold u1CurrentBoxExpect; rw [if_pos hIn, ← boxVillainSubsetExpectRe_univ L hβ 1 J₀]
    change N / Z ≤ (1 - c ^ 6) / (1 + c ^ 6)
    rw [div_le_div_iff₀ hZpos (by linarith)]
    linarith [hIneq]
  have hLt : (1 - c ^ 6) / (1 + c ^ 6) < 1 := by
    rw [div_lt_one (by positivity)]; linarith [pow_pos hcPos 6]
  exact hBound.trans_lt hLt

end
end SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
