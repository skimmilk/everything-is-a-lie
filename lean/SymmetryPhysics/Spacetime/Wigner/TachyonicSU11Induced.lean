/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.TachyonicSU11Section

/-!
# Mackey-Induced Tachyonic Poincaré Representations & Full Strong Continuity

Constructs the generic Mackey-induced unitary representation
`wignerTachyonicInducedRep μ hμ ρ hρ_cont` of `PoincareCover = SL(2, ℂ) ⋉ ℝ^{1,3}` on
`TachyonicInducedL2 μ E := Lp E 2 (lorentzTachyonicMeasure μ)` for any strongly continuous unitary
representation `ρ` of `SU(1, 1)` on a Hilbert space `E`, and proves full strong continuity on
`PoincareCover` (`wignerTachyonicInducedRep_strongly_continuous`).

Instantiations on all Bargmann families of `SU(1, 1)` are packaged in
`TachyonicSU11BargmannInduced.lean`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open Matrix MeasureTheory
open Complex hiding eta
open scoped Matrix InnerProductSpace ENNReal Topology Real Classical
noncomputable section

/-! ### Section 1: Generic Mackey-Induced Unitary Representation -/

/-- Hilbert space `L²(TachyonChart, lorentzTachyonicMeasure μ; E)` for Mackey induction from `SU(1, 1)`. -/
abbrev TachyonicInducedL2 (μ : ℝ) (E : Type*) [NormedAddCommGroup E] :=
  Lp E 2 (lorentzTachyonicMeasure μ)

lemma su11_rep_jointly_continuous {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ρ : SU11 →* (E →ₗᵢ[ℂ] E)) (hρ_cont : ∀ v : E, Continuous fun h : SU11 => ρ h v) :
    Continuous fun p : SU11 × E => ρ p.1 p.2 := by
  rw [continuous_iff_continuousAt]; rintro ⟨h₀, v₀⟩; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  have h1 : ∀ᶠ h in nhds h₀, dist (ρ h v₀) (ρ h₀ v₀) < ε / 2 := Metric.tendsto_nhds.mp (hρ_cont v₀).continuousAt (ε / 2) (half_pos hε)
  have h2 : ∀ᶠ v in nhds v₀, dist v v₀ < ε / 2 := Metric.tendsto_nhds.mp continuous_id.continuousAt (ε / 2) (half_pos hε)
  have hprod : ∀ᶠ p : SU11 × E in nhds (h₀, v₀), dist (ρ p.1 v₀) (ρ h₀ v₀) < ε / 2 ∧ dist p.2 v₀ < ε / 2 := by
    rw [nhds_prod_eq]; exact Filter.prod_mem_prod h1 h2
  filter_upwards [hprod] with p hp
  rw [dist_eq_norm, dist_eq_norm] at hp; rw [dist_eq_norm]
  calc ‖ρ p.1 p.2 - ρ h₀ v₀‖ = ‖ρ p.1 (p.2 - v₀) + (ρ p.1 v₀ - ρ h₀ v₀)‖ := by rw [map_sub]; abel_nf
    _ ≤ ‖ρ p.1 (p.2 - v₀)‖ + ‖ρ p.1 v₀ - ρ h₀ v₀‖ := norm_add_le _ _
    _ = ‖p.2 - v₀‖ + ‖ρ p.1 v₀ - ρ h₀ v₀‖ := by rw [(ρ p.1).norm_map]
    _ < ε / 2 + ε / 2 := add_lt_add hp.2 hp.1
    _ = ε := add_halves ε

private lemma pseudoMetrizableSpace_SU11 : TopologicalSpace.PseudoMetrizableSpace SU11 := by
  have : TopologicalSpace.PseudoMetrizableSpace (Matrix (Fin 2) (Fin 2) ℂ) :=
    show TopologicalSpace.PseudoMetrizableSpace (Fin 2 → Fin 2 → ℂ) from inferInstance
  have : TopologicalSpace.PseudoMetrizableSpace SL2C :=
    (Topology.IsInducing.subtypeVal (Y := Matrix (Fin 2) (Fin 2) ℂ)).pseudoMetrizableSpace
  exact (Topology.IsInducing.subtypeVal (Y := SL2C)).pseudoMetrizableSpace

private lemma secondCountableTopology_SU11 : SecondCountableTopology SU11 := by
  have : SecondCountableTopology (Matrix (Fin 2) (Fin 2) ℂ) :=
    show SecondCountableTopology (Fin 2 → Fin 2 → ℂ) from inferInstance
  have : SecondCountableTopology SL2C :=
    (Topology.IsInducing.subtypeVal (Y := Matrix (Fin 2) (Fin 2) ℂ)).secondCountableTopology
  exact (Topology.IsInducing.subtypeVal (Y := SL2C)).secondCountableTopology

private lemma continuous_tachyonVec_ind (μ : ℝ) : Continuous (tachyonVec μ) := continuous_pi fun j => by
  fin_cases j
  · exact ((continuous_of_discreteTopology (f := tachyonSign)).comp continuous_fst).mul
      ((continuous_tachyonEnergy μ).comp continuous_snd)
  · exact (continuous_apply (0 : Fin 3)).comp continuous_snd
  · exact (continuous_apply (1 : Fin 3)).comp continuous_snd
  · exact (continuous_apply (2 : Fin 3)).comp continuous_snd

private lemma memLp_tachyon_induced {μ : ℝ} (hμ : 0 < μ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ρ : SU11 →* (E →ₗᵢ[ℂ] E)) (hρ_cont : ∀ v : E, Continuous fun h : SU11 => ρ h v)
    (g : PoincareCover) (ψ : TachyonicInducedL2 μ E) :
    MemLp (fun x : TachyonChart =>
      Complex.exp (I * (minkDot g.trans (tachyonVec μ x) : ℂ)) •
        ρ (tachyonCocycle μ hμ g.rot x) (ψ (boostTachyon μ g.rot⁻¹ x))) 2 (lorentzTachyonicMeasure μ) := by
  have := pseudoMetrizableSpace_SU11
  have := secondCountableTopology_SU11
  have hmp := measurePreserving_boostTachyon μ g.rot⁻¹
  have hψ_comp : AEStronglyMeasurable (fun x => ψ (boostTachyon μ g.rot⁻¹ x)) (lorentzTachyonicMeasure μ) :=
    (Lp.aestronglyMeasurable ψ).comp_quasiMeasurePreserving hmp.quasiMeasurePreserving
  have hcoc_meas : AEStronglyMeasurable (tachyonCocycle μ hμ g.rot) (lorentzTachyonicMeasure μ) :=
    (measurable_tachyonCocycle μ hμ g.rot).aestronglyMeasurable
  have hρ_meas : AEStronglyMeasurable (fun x => ρ (tachyonCocycle μ hμ g.rot x) (ψ (boostTachyon μ g.rot⁻¹ x)))
      (lorentzTachyonicMeasure μ) :=
    (su11_rep_jointly_continuous ρ hρ_cont).comp_aestronglyMeasurable (hcoc_meas.prodMk hψ_comp)
  have hphase : Continuous fun x : TachyonChart => Complex.exp (I * (minkDot g.trans (tachyonVec μ x) : ℂ)) := by
    have hc (i : Fin 4) := (continuous_apply i).comp (continuous_tachyonVec_ind μ)
    exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
      ((((continuous_const.mul (hc 0)).sub (continuous_const.mul (hc 1))).sub
        (continuous_const.mul (hc 2))).sub (continuous_const.mul (hc 3)))))
  refine ⟨hphase.aestronglyMeasurable.smul hρ_meas, ?_⟩
  have hnorm (x : TachyonChart) :
      ‖Complex.exp (I * (minkDot g.trans (tachyonVec μ x) : ℂ)) •
        ρ (tachyonCocycle μ hμ g.rot x) (ψ (boostTachyon μ g.rot⁻¹ x))‖ =
      ‖ψ (boostTachyon μ g.rot⁻¹ x)‖ := by
    rw [norm_smul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul, (ρ _).norm_map]
  rw [eLpNorm_congr_norm_ae (ae_of_all _ hnorm)]
  exact ((Lp.memLp ψ).comp_measurePreserving hmp).2

private def wignerTachyonicInducedOp (μ : ℝ) (hμ : 0 < μ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ρ : SU11 →* (E →ₗᵢ[ℂ] E)) (hρ_cont : ∀ v : E, Continuous fun h : SU11 => ρ h v)
    (g : PoincareCover) : TachyonicInducedL2 μ E →ₗᵢ[ℂ] TachyonicInducedL2 μ E where
  toLinearMap :=
    { toFun := fun ψ => (memLp_tachyon_induced hμ ρ hρ_cont g ψ).toLp _
      map_add' := fun ψ₁ ψ₂ => by
        let f₁ := (memLp_tachyon_induced hμ ρ hρ_cont g ψ₁).toLp _
        let f₂ := (memLp_tachyon_induced hμ ρ hρ_cont g ψ₂).toLp _
        have hqmp := (measurePreserving_boostTachyon μ g.rot⁻¹).quasiMeasurePreserving
        apply Lp.ext
        filter_upwards [(memLp_tachyon_induced hμ ρ hρ_cont g (ψ₁ + ψ₂)).coeFn_toLp,
          (memLp_tachyon_induced hμ ρ hρ_cont g ψ₁).coeFn_toLp,
          (memLp_tachyon_induced hμ ρ hρ_cont g ψ₂).coeFn_toLp,
          hqmp.ae_eq_comp (Lp.coeFn_add ψ₁ ψ₂), Lp.coeFn_add f₁ f₂] with x h12 h1 h2 ha1 ha2
        simp only [Function.comp_apply, Pi.add_apply] at ha1 ha2
        change ((memLp_tachyon_induced hμ ρ hρ_cont g (ψ₁ + ψ₂)).toLp _) x = (f₁ + f₂) x
        rw [h12, ha2, h1, h2, ha1, map_add, smul_add]
      map_smul' := fun c ψ => by
        let f := (memLp_tachyon_induced hμ ρ hρ_cont g ψ).toLp _
        have hqmp := (measurePreserving_boostTachyon μ g.rot⁻¹).quasiMeasurePreserving
        apply Lp.ext
        filter_upwards [(memLp_tachyon_induced hμ ρ hρ_cont g (c • ψ)).coeFn_toLp,
          (memLp_tachyon_induced hμ ρ hρ_cont g ψ).coeFn_toLp,
          hqmp.ae_eq_comp (Lp.coeFn_smul c ψ), Lp.coeFn_smul c f] with x h1 h2 hs1 hs2
        simp only [Function.comp_apply, Pi.smul_apply] at hs1 hs2
        change ((memLp_tachyon_induced hμ ρ hρ_cont g (c • ψ)).toLp _) x = (c • f) x
        rw [h1, hs2, h2, hs1, map_smul, smul_comm] }
  norm_map' ψ := by
    change ‖(memLp_tachyon_induced hμ ρ hρ_cont g ψ).toLp _‖ = ‖ψ‖
    rw [Lp.norm_toLp, Lp.norm_def]
    have hmp := measurePreserving_boostTachyon μ g.rot⁻¹
    have hnorm : eLpNorm (fun x => Complex.exp (I * (minkDot g.trans (tachyonVec μ x) : ℂ)) •
        ρ (tachyonCocycle μ hμ g.rot x) (ψ (boostTachyon μ g.rot⁻¹ x))) 2 (lorentzTachyonicMeasure μ) =
      eLpNorm (ψ ∘ boostTachyon μ g.rot⁻¹) 2 (lorentzTachyonicMeasure μ) :=
      eLpNorm_congr_norm_ae (ae_of_all _ fun x => by
        rw [norm_smul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul, (ρ _).norm_map]; rfl)
    rw [hnorm, eLpNorm_comp_measurePreserving (Lp.aestronglyMeasurable ψ) hmp]

lemma wignerTachyonicInducedOp_coeFn (μ : ℝ) (hμ : 0 < μ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ρ : SU11 →* (E →ₗᵢ[ℂ] E)) (hρ_cont : ∀ v : E, Continuous fun h : SU11 => ρ h v)
    (g : PoincareCover) (ψ : TachyonicInducedL2 μ E) :
    (wignerTachyonicInducedOp μ hμ ρ hρ_cont g ψ : TachyonChart → E) =ᵐ[lorentzTachyonicMeasure μ]
      fun x => Complex.exp (I * (minkDot g.trans (tachyonVec μ x) : ℂ)) •
        ρ (tachyonCocycle μ hμ g.rot x) (ψ (boostTachyon μ g.rot⁻¹ x)) :=
  (memLp_tachyon_induced hμ ρ hρ_cont g ψ).coeFn_toLp

private lemma boostTachyon_eq_of_good_ind {μ : ℝ} {A : SL2C} {x : TachyonChart}
    (hx : x.2 ∈ tachyonExt μ) (h0 : (sl2Act A (tachyonVec μ x)) 0 ≠ 0) :
    boostTachyon μ A x = (decide (0 < (sl2Act A (tachyonVec μ x)) 0), fun i => (sl2Act A (tachyonVec μ x)) i.succ) := by
  unfold boostTachyon; rw [if_pos hx, if_pos h0]

private lemma boostTachyon_good_props {μ : ℝ} {A : SL2C} {x : TachyonChart}
    (hx : x.2 ∈ tachyonExt μ) (h0 : (sl2Act A (tachyonVec μ x)) 0 ≠ 0) :
    (boostTachyon μ A x).2 ∈ tachyonExt μ ∧ tachyonVec μ (boostTachyon μ A x) = sl2Act A (tachyonVec μ x) := by
  have hnorm : minkNormSq (sl2Act A (tachyonVec μ x)) = -(μ ^ 2) := by
    rw [sl2Act_preserves_minkNormSq, minkNormSq_eq]
    simp only [tachyonVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    rw [mul_pow, tachyonSign_sq, one_mul, tachyonEnergy, Real.sq_sqrt (sub_pos.mpr hx).le, Fin.sum_univ_three]; ring
  have hsum : ∑ i : Fin 3, (sl2Act A (tachyonVec μ x)) i.succ ^ 2 = μ ^ 2 + (sl2Act A (tachyonVec μ x) 0) ^ 2 := by
    rw [minkNormSq_eq] at hnorm; rw [Fin.sum_univ_three]
    change (sl2Act A (tachyonVec μ x)) 1 ^ 2 + (sl2Act A (tachyonVec μ x)) 2 ^ 2 +
      (sl2Act A (tachyonVec μ x)) 3 ^ 2 = _; linarith
  refine ⟨by rw [boostTachyon_eq_of_good_ind hx h0]; simp only [tachyonExt, Set.mem_ofPred_eq, hsum]; nlinarith [sq_pos_of_ne_zero h0], ?_⟩
  rw [boostTachyon_eq_of_good_ind hx h0]; ext i; fin_cases i <;> try rfl
  change tachyonSign (decide (0 < sl2Act A (tachyonVec μ x) 0)) *
    Real.sqrt ((∑ j : Fin 3, sl2Act A (tachyonVec μ x) j.succ ^ 2) - μ ^ 2) = _
  rw [hsum, add_sub_cancel_left]
  rcases lt_or_gt_of_ne h0 with hneg | hpos
  · simp [tachyonSign, not_lt.mpr hneg.le, Real.sqrt_sq_eq_abs, abs_of_neg hneg]
  · simp [tachyonSign, hpos, Real.sqrt_sq hpos.le]

/-- **Generic Mackey-Induced Tachyonic Unitary Representation of `PoincareCover`:**
for any strongly continuous unitary representation `ρ` of `SU(1, 1)` on a Hilbert space `E`,
produces a unitary representation `PoincareCover →* (Lp E 2 (lorentzTachyonicMeasure μ) →ₗᵢ[ℂ] ...)`. -/
def wignerTachyonicInducedRep (μ : ℝ) (hμ : 0 < μ) {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    (ρ : SU11 →* (E →ₗᵢ[ℂ] E)) (hρ_cont : ∀ v : E, Continuous fun h : SU11 => ρ h v) :
    PoincareCover →* (TachyonicInducedL2 μ E →ₗᵢ[ℂ] TachyonicInducedL2 μ E) where
  toFun := wignerTachyonicInducedOp μ hμ ρ hρ_cont
  map_one' := LinearIsometry.ext fun ψ => Lp.ext <| by
    filter_upwards [wignerTachyonicInducedOp_coeFn μ hμ ρ hρ_cont 1 ψ, ae_mem_tachyonExt μ] with x hx hext
    change (wignerTachyonicInducedOp μ hμ ρ hρ_cont 1 ψ) x = ψ x; rw [hx]
    have hrot : (1 : PoincareCover).rot = 1 := rfl
    have htrans : (1 : PoincareCover).trans = 0 := rfl
    have h0 : (sl2Act (1 : SL2C)⁻¹ (tachyonVec μ x)) 0 ≠ 0 := by
      rw [inv_one, sl2Act_one]; exact mul_ne_zero (tachyonSign_ne_zero x.1) (tachyonEnergy_pos hext).ne'
    have hbt : boostTachyon μ (1 : SL2C)⁻¹ x = x := by
      rw [boostTachyon_eq_of_good_ind hext h0, inv_one, sl2Act_one]
      apply Prod.ext
      · cases hb : x.1 <;> simp [tachyonVec, tachyonSign, hb, tachyonEnergy_pos hext, not_lt.mpr (tachyonEnergy_pos hext).le]
      · ext i; fin_cases i <;> rfl
    rw [htrans, hrot, minkDot_zero_left, tachyonCocycle_one hμ hext, hbt, map_one]; simp
  map_mul' g₁ g₂ := LinearIsometry.ext fun ψ => Lp.ext <| by
    filter_upwards [wignerTachyonicInducedOp_coeFn μ hμ ρ hρ_cont (g₁ * g₂) ψ,
      wignerTachyonicInducedOp_coeFn μ hμ ρ hρ_cont g₁ (wignerTachyonicInducedOp μ hμ ρ hρ_cont g₂ ψ),
      (measurePreserving_boostTachyon μ g₁.rot⁻¹).quasiMeasurePreserving.ae_eq_comp
        (wignerTachyonicInducedOp_coeFn μ hμ ρ hρ_cont g₂ ψ),
      ae_boostTachyon_good μ g₁.rot⁻¹, ae_boostTachyon_good μ (g₁ * g₂).rot⁻¹] with x h12 h1 h2 hg1 hg12
    simp only [Function.comp_apply] at h2
    change (wignerTachyonicInducedOp μ hμ ρ hρ_cont (g₁ * g₂) ψ) x =
      (wignerTachyonicInducedOp μ hμ ρ hρ_cont g₁ (wignerTachyonicInducedOp μ hμ ρ hρ_cont g₂ ψ)) x
    rw [h12, h1, h2]
    obtain ⟨h1_ext, hvec1⟩ := boostTachyon_good_props hg1.1 hg1.2
    have hact_eq : sl2Act g₂.rot⁻¹ (tachyonVec μ (boostTachyon μ g₁.rot⁻¹ x)) =
        sl2Act (g₁ * g₂).rot⁻¹ (tachyonVec μ x) := by
      rw [hvec1, ← sl2Act_mul]; change sl2Act (g₂.rot⁻¹ * g₁.rot⁻¹) _ = sl2Act (g₁.rot * g₂.rot)⁻¹ _
      rw [_root_.mul_inv_rev]
    have h2_good : (sl2Act g₂.rot⁻¹ (tachyonVec μ (boostTachyon μ g₁.rot⁻¹ x))) 0 ≠ 0 :=
      hact_eq.symm ▸ hg12.2
    have hbt_mul : boostTachyon μ (g₁ * g₂).rot⁻¹ x = boostTachyon μ g₂.rot⁻¹ (boostTachyon μ g₁.rot⁻¹ x) := by
      rw [boostTachyon_eq_of_good_ind hg12.1 hg12.2, boostTachyon_eq_of_good_ind h1_ext h2_good, hact_eq]
    have hcoc_mul : tachyonCocycle μ hμ (g₁ * g₂).rot x =
        tachyonCocycle μ hμ g₁.rot x * tachyonCocycle μ hμ g₂.rot (boostTachyon μ g₁.rot⁻¹ x) := by
      apply Subtype.ext
      have hc12 : x.2 ∈ tachyonExt μ ∧ (sl2Act (g₁ * g₂).rot⁻¹ (tachyonVec μ x)) 0 ≠ 0 := hg12
      have hc1 : x.2 ∈ tachyonExt μ ∧ (sl2Act g₁.rot⁻¹ (tachyonVec μ x)) 0 ≠ 0 := hg1
      have hc2 : (boostTachyon μ g₁.rot⁻¹ x).2 ∈ tachyonExt μ ∧
          (sl2Act g₂.rot⁻¹ (tachyonVec μ (boostTachyon μ g₁.rot⁻¹ x))) 0 ≠ 0 := ⟨h1_ext, h2_good⟩
      unfold tachyonCocycle
      rw [dif_pos hc12, dif_pos hc1, dif_pos hc2, Subgroup.coe_mul]
      change (tachyonSection μ hμ x)⁻¹ * (g₁.rot * g₂.rot) * tachyonSection μ hμ (boostTachyon μ (g₁ * g₂).rot⁻¹ x) =
        ((tachyonSection μ hμ x)⁻¹ * g₁.rot * tachyonSection μ hμ (boostTachyon μ g₁.rot⁻¹ x)) *
        ((tachyonSection μ hμ (boostTachyon μ g₁.rot⁻¹ x))⁻¹ * g₂.rot * tachyonSection μ hμ (boostTachyon μ g₂.rot⁻¹ (boostTachyon μ g₁.rot⁻¹ x)))
      rw [hbt_mul]; group
    have hexp : Complex.exp (I * (minkDot (g₁ * g₂).trans (tachyonVec μ x) : ℂ)) =
        Complex.exp (I * (minkDot g₁.trans (tachyonVec μ x) : ℂ)) *
        Complex.exp (I * (minkDot g₂.trans (tachyonVec μ (boostTachyon μ g₁.rot⁻¹ x)) : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; rw [hvec1]
      change I * (minkDot (g₁.trans + sl2Act g₁.rot g₂.trans) (tachyonVec μ x) : ℂ) = _
      rw [minkDot_add_left, minkDot_sl2Act_left]; push_cast; ring
    rw [hbt_mul, hcoc_mul, hexp, map_mul, map_smul, smul_smul]; rfl

/-! ### Section 2: Full Strong Continuity on `PoincareCover` -/

private lemma tachyon_measure_lt_top_ind {μ δ R : ℝ} (hδ : 0 < δ) :
    lorentzTachyonicMeasure μ (Set.univ ×ˢ ({q : Fin 3 → ℝ | μ ^ 2 + δ ^ 2 ≤ ∑ i : Fin 3, q i ^ 2} ∩ Metric.closedBall 0 R)) < ∞ := by
  let Q : Set (Fin 3 → ℝ) := {q | μ ^ 2 + δ ^ 2 ≤ ∑ i : Fin 3, q i ^ 2} ∩ Metric.closedBall 0 R
  have hQ_meas : MeasurableSet Q :=
    (isClosed_le continuous_const (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)).measurableSet.inter measurableSet_closedBall
  rw [lorentzTachyonicMeasure, Measure.prod_prod]
  have hcount : (Measure.count : Measure Bool) Set.univ = 2 := by
    rw [Measure.count_apply_finite Set.univ Set.finite_univ]; simp
  rw [hcount]; refine ENNReal.mul_lt_top (by norm_num) ?_; rw [tachyonSpatialMeasure, withDensity_apply _ hQ_meas]
  calc ∫⁻ q in Q, ENNReal.ofReal (invTachyonDensity μ q) ∂volume
      ≤ ∫⁻ _ in Q, ENNReal.ofReal (1 / (2 * δ)) ∂volume := setLIntegral_mono' hQ_meas fun q hq => by
        refine ENNReal.ofReal_le_ofReal ?_
        have hq1 : μ ^ 2 + δ ^ 2 ≤ ∑ i : Fin 3, q i ^ 2 := hq.1
        have hext : μ ^ 2 < ∑ i : Fin 3, q i ^ 2 := by linarith [sq_pos_of_pos hδ]
        have hE : δ ≤ tachyonEnergy μ q := (Real.sqrt_sq hδ.le).symm.le.trans (Real.sqrt_le_sqrt (by linarith))
        simp only [invTachyonDensity, hext, ↓reduceIte]; exact one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_left hE (by norm_num))
    _ = ENNReal.ofReal (1 / (2 * δ)) * volume Q := by simp
    _ < ∞ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ((measure_mono Set.inter_subset_right).trans_lt (isCompact_closedBall (0 : Fin 3 → ℝ) R).measure_lt_top)

private lemma ae_tachyon_q2_ne_zero (μ : ℝ) :
    ∀ᵐ x : TachyonChart ∂(lorentzTachyonicMeasure μ), x.2 2 ≠ 0 := by
  let H : Submodule ℝ (Fin 3 → ℝ) := LinearMap.ker (LinearMap.proj (2 : Fin 3))
  have hH_ne : H ≠ ⊤ := fun htop => by
    have hmem : (![0, 0, 1] : Fin 3 → ℝ) ∈ H := htop ▸ trivial
    change (![0, 0, 1] : Fin 3 → ℝ) 2 = 0 at hmem
    simp at hmem
  have hvol0 : (volume : Measure (Fin 3 → ℝ)) (H : Set (Fin 3 → ℝ)) = 0 :=
    Measure.addHaar_submodule volume H hH_ne
  have hm : MeasurableSet {x : TachyonChart | x.2 2 = 0} :=
    (isClosed_eq ((continuous_apply 2).comp continuous_snd) continuous_const).measurableSet
  rw [ae_iff]; simp only [not_not]; change lorentzTachyonicMeasure μ {x : TachyonChart | x.2 2 = 0} = 0
  rw [lorentzTachyonicMeasure, Measure.prod_apply hm]
  simp only [lintegral_count, tsum_fintype, Fintype.sum_bool, add_eq_zero]
  have h1 (b : Bool) : tachyonSpatialMeasure μ (Prod.mk b ⁻¹' {x : TachyonChart | x.2 2 = 0}) = 0 := by
    rw [tachyonSpatialMeasure, withDensity_apply _ (measurable_prodMk_left hm)]
    exact setLIntegral_measure_zero _ _ hvol0
  exact ⟨h1 true, h1 false⟩

private lemma exists_compact_tachyon_approx_E (μ : ℝ) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ψ : TachyonicInducedL2 μ E) {ε : ℝ} (hε : 0 < ε) :
    ∃ (f : TachyonChart → E) (hf_mem : MemLp f 2 (lorentzTachyonicMeasure μ)),
      HasCompactSupport f ∧ Continuous f ∧ tsupport f ⊆ Set.univ ×ˢ tachyonExt μ ∧ ‖ψ - hf_mem.toLp f‖ < ε := by
  set ν := lorentzTachyonicMeasure μ; let sqSum : (Fin 3 → ℝ) → ℝ := fun q => ∑ i : Fin 3, q i ^ 2
  have hsq_cont : Continuous sqSum := continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2
  let K : ℕ → Set (Fin 3 → ℝ) := fun k => {q | μ ^ 2 + 1 / ((k : ℝ) + 1) ≤ sqSum q ∧ sqSum q ≤ ((k : ℝ) + 1) ^ 2}
  let S : ℕ → Set TachyonChart := fun k => Set.univ ×ˢ K k; let ψk : ℕ → TachyonChart → E := fun k => (S k).indicator ψ
  have hψk_mem (k : ℕ) : MemLp (ψk k) 2 ν :=
    (Lp.memLp ψ).indicator (MeasurableSet.univ.prod ((isClosed_le continuous_const hsq_cont).measurableSet.inter (isClosed_le hsq_cont continuous_const).measurableSet))
  have hl2_sq (δ : TachyonicInducedL2 μ E) : ‖δ‖ ^ 2 = ∫ x, ‖δ x‖ ^ 2 ∂ν := by
    have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) δ δ)
    rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) δ δ)] at hi; simpa only [inner_self_eq_norm_sq] using hi
  have htrunc : Filter.Tendsto (fun k => ∫ x, ‖ψ x - ψk k x‖ ^ 2 ∂ν) Filter.atTop (nhds 0) := by
    have hint : Integrable (fun x => ‖ψ x‖ ^ 2) ν := by
      simpa only [RCLike.re_eq_complex_re.symm, inner_self_eq_norm_sq] using (L2.integrable_inner (𝕜 := ℂ) ψ ψ).re
    have hlim : ∀ᵐ x ∂ν, Filter.Tendsto (fun k => ‖ψ x - ψk k x‖ ^ 2) Filter.atTop (nhds 0) := by
      filter_upwards [ae_mem_tachyonExt μ] with x hx
      have hd : 0 < sqSum x.2 - μ ^ 2 := sub_pos.mpr hx
      obtain ⟨N, hN⟩ := exists_nat_gt (max (1 / (sqSum x.2 - μ ^ 2)) (sqSum x.2))
      refine tendsto_atTop_of_eventually_const (i₀ := N) fun k hk => ?_
      have hNk : (N : ℝ) ≤ (k : ℝ) + 1 := by exact_mod_cast Nat.le_succ_of_le hk
      have h1 : 1 / ((k : ℝ) + 1) ≤ sqSum x.2 - μ ^ 2 := by
        have hlt := lt_of_le_of_lt (le_max_left _ _) (lt_of_lt_of_le hN hNk); rw [div_lt_iff₀ hd] at hlt; rw [div_le_iff₀ (by positivity)]; linarith
      have h2 : sqSum x.2 ≤ ((k : ℝ) + 1) ^ 2 := by
        have hlt := lt_of_le_of_lt (le_max_right _ _) (lt_of_lt_of_le hN hNk); nlinarith [Nat.cast_nonneg (α := ℝ) k]
      simp [ψk, Set.indicator_of_mem (show x ∈ S k from ⟨trivial, by linarith, h2⟩)]
    simpa using tendsto_integral_of_dominated_convergence (fun x => ‖ψ x‖ ^ 2)
      (fun k => (((Lp.aestronglyMeasurable ψ).sub (hψk_mem k).aestronglyMeasurable).norm).pow 2) hint
      (fun k => ae_of_all _ fun x => by
        dsimp only [Pi.pow_apply, Pi.sub_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hx : x ∈ S k <;> simp [ψk, hx]) hlim
  obtain ⟨k, hk⟩ := Metric.tendsto_atTop.mp htrunc ((ε / 2) ^ 2) (by positivity)
  have hψ_ψk : ‖ψ - (hψk_mem k).toLp (ψk k)‖ < ε / 2 := by
    have hsq : ‖ψ - (hψk_mem k).toLp (ψk k)‖ ^ 2 = ∫ x, ‖ψ x - ψk k x‖ ^ 2 ∂ν := by
      rw [hl2_sq]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ψ ((hψk_mem k).toLp (ψk k)), (hψk_mem k).coeFn_toLp] with x hsub hto; rw [hsub, Pi.sub_apply, hto]
    have hlt : ‖ψ - (hψk_mem k).toLp (ψk k)‖ ^ 2 < (ε / 2) ^ 2 := by
      have hk' := hk k le_rfl; rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)] at hk'; rwa [hsq]
    nlinarith [norm_nonneg (ψ - (hψk_mem k).toLp (ψk k)), half_pos hε]
  let Uk : Set (Fin 3 → ℝ) := {q | μ ^ 2 + 1 / (2 * ((k : ℝ) + 1)) < sqSum q ∧ sqSum q < ((k : ℝ) + 2) ^ 2}
  let Wk : Set TachyonChart := Set.univ ×ˢ Uk
  have hWk_meas : MeasurableSet Wk := MeasurableSet.univ.prod ((isOpen_lt continuous_const hsq_cont).measurableSet.inter (isOpen_lt hsq_cont continuous_const).measurableSet)
  have hWk_sub : Wk ⊆ Set.univ ×ˢ ({q : Fin 3 → ℝ | μ ^ 2 + (1 / (2 * ((k : ℝ) + 1))) ^ 2 ≤ ∑ i : Fin 3, q i ^ 2} ∩ Metric.closedBall 0 ((k : ℝ) + 2)) :=
    Set.prod_mono_right fun q hq => by
      have hsq : (1 / (2 * ((k : ℝ) + 1))) ^ 2 ≤ 1 / (2 * ((k : ℝ) + 1)) := by
        rw [sq]; exact mul_le_of_le_one_left (by positivity) (div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) k]) (by positivity))
      refine ⟨by change μ ^ 2 + (1 / (2 * ((k : ℝ) + 1))) ^ 2 ≤ sqSum q; linarith [hq.1], ?_⟩
      rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]; intro i
      have hi : q i ^ 2 ≤ sqSum q := Finset.single_le_sum (f := fun j => q j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
      rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]; exact (Real.sqrt_le_sqrt (hi.trans hq.2.le)).trans (by rw [Real.sqrt_sq (by positivity)])
  let νk : Measure TachyonChart := ν.restrict Wk
  have : IsFiniteMeasure νk := ⟨by rw [Measure.restrict_apply_univ]; exact (measure_mono hWk_sub).trans_lt (tachyon_measure_lt_top_ind (by positivity))⟩
  have : νk.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure νk
  obtain ⟨g, hg_supp, hg_dist, hg_cont, _⟩ := ((hψk_mem k).restrict Wk).exists_hasCompactSupport_eLpNorm_sub_le (by simp) (by simp [show 0 < ε / 4 by positivity] : ENNReal.ofReal (ε / 4) ≠ 0)
  let χ₁ : (Fin 3 → ℝ) → ℝ := fun q => max 0 (min 1 (2 * ((k : ℝ) + 1) * (sqSum q - μ ^ 2) - 1))
  let χ₂ : (Fin 3 → ℝ) → ℝ := fun q => max 0 (min 1 (((k : ℝ) + 2) ^ 2 - sqSum q))
  have hχ_b (q : Fin 3 → ℝ) : 0 ≤ χ₁ q * χ₂ q ∧ χ₁ q * χ₂ q ≤ 1 :=
    ⟨mul_nonneg (le_max_left _ _) (le_max_left _ _), mul_le_one₀ (max_le zero_le_one (min_le_left _ _)) (le_max_left _ _) (max_le zero_le_one (min_le_left _ _))⟩
  let f : TachyonChart → E := fun x => (χ₁ x.2 * χ₂ x.2) • g x
  have hf_cont : Continuous f := ((((continuous_const.max (continuous_const.min ((continuous_const.mul (hsq_cont.sub continuous_const)).sub continuous_const))).mul
    (continuous_const.max (continuous_const.min (continuous_const.sub hsq_cont)))).comp continuous_snd)).smul hg_cont
  have hf_sub : tsupport f ⊆ Set.univ ×ˢ tachyonExt μ := by
    refine (closure_minimal (fun x hx => ?_) (isClosed_le (continuous_const (y := μ ^ 2 + 1 / (2 * ((k : ℝ) + 1)))) (hsq_cont.comp continuous_snd))).trans fun x hx => ?_
    · change μ ^ 2 + 1 / (2 * ((k : ℝ) + 1)) ≤ sqSum x.2; by_contra hlt; push Not at hlt
      have hle : 2 * ((k : ℝ) + 1) * (sqSum x.2 - μ ^ 2) - 1 ≤ 0 := by
        have := mul_lt_mul_of_pos_left (show sqSum x.2 - μ ^ 2 < 1 / (2 * ((k : ℝ) + 1)) by linarith) (by positivity : (0 : ℝ) < 2 * ((k : ℝ) + 1))
        rw [mul_one_div_cancel (by positivity)] at this; linarith
      exact hx (by simp [f, χ₁, min_eq_right (hle.trans zero_le_one), max_eq_left hle])
    · change μ ^ 2 + 1 / (2 * ((k : ℝ) + 1)) ≤ sqSum x.2 at hx
      exact ⟨trivial, lt_of_lt_of_le (by linarith [show (0 : ℝ) < 1 / (2 * ((k : ℝ) + 1)) by positivity]) hx⟩
  have hdiff_zero : ∀ x ∉ Wk, ψk k x - f x = 0 := fun x hx => by
    have hdiv : 1 / (2 * ((k : ℝ) + 1)) < 1 / ((k : ℝ) + 1) := by rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k]
    have hnotS : x ∉ S k := fun hS => hx ⟨trivial, by linarith [hS.2.1], by nlinarith [hS.2.2, Nat.cast_nonneg (α := ℝ) k]⟩
    have hfx : f x = 0 := by
      rcases (by by_contra h; push Not at h; exact hx ⟨trivial, h.1, h.2⟩ : sqSum x.2 ≤ μ ^ 2 + 1 / (2 * ((k : ℝ) + 1)) ∨ ((k : ℝ) + 2) ^ 2 ≤ sqSum x.2) with hlo | hhi
      · have hle : 2 * ((k : ℝ) + 1) * (sqSum x.2 - μ ^ 2) - 1 ≤ 0 := by
          have := mul_le_mul_of_nonneg_left (show sqSum x.2 - μ ^ 2 ≤ 1 / (2 * ((k : ℝ) + 1)) by linarith) (by positivity : (0 : ℝ) ≤ 2 * ((k : ℝ) + 1))
          rw [mul_one_div_cancel (by positivity)] at this; linarith
        simp [f, χ₁, min_eq_right (hle.trans zero_le_one), max_eq_left hle]
      · simp [f, χ₂, min_eq_right ((show ((k : ℝ) + 2) ^ 2 - sqSum x.2 ≤ 0 by linarith).trans zero_le_one), max_eq_left (show ((k : ℝ) + 2) ^ 2 - sqSum x.2 ≤ 0 by linarith)]
    simp [ψk, hnotS, hfx]
  have hdiff_le (x : TachyonChart) : ‖ψk k x - f x‖ ≤ ‖ψk k x - g x‖ := by
    by_cases hx : x ∈ S k
    · have h1 : χ₁ x.2 = 1 := by
        have hge : 1 ≤ 2 * ((k : ℝ) + 1) * (sqSum x.2 - μ ^ 2) - 1 := by
          have := mul_le_mul_of_nonneg_left (show 1 / ((k : ℝ) + 1) ≤ sqSum x.2 - μ ^ 2 by linarith [hx.2.1]) (by positivity : (0 : ℝ) ≤ 2 * ((k : ℝ) + 1))
          rw [show 2 * ((k : ℝ) + 1) * (1 / ((k : ℝ) + 1)) = 2 by field_simp [show (k : ℝ) + 1 ≠ 0 by positivity]] at this; linarith
        simp [χ₁, min_eq_left hge]
      simp [f, h1, show χ₂ x.2 = 1 by simp [χ₂, min_eq_left (by nlinarith [hx.2.2, Nat.cast_nonneg (α := ℝ) k] : 1 ≤ ((k : ℝ) + 2) ^ 2 - sqSum x.2)]]
    · simp only [ψk, Set.indicator_of_notMem hx, zero_sub, norm_neg, f, norm_smul, Real.norm_of_nonneg (hχ_b x.2).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (hχ_b x.2).2
  have heLp : eLpNorm (ψk k - f) 2 ν ≤ ENNReal.ofReal (ε / 4) := by
    have heq : eLpNorm (ψk k - f) 2 ν = eLpNorm (ψk k - f) 2 νk := by
      rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num), eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
      congr 1; rw [show νk = ν.restrict Wk from rfl, ← lintegral_indicator hWk_meas]
      exact lintegral_congr fun x => by by_cases hx : x ∈ Wk <;> simp [hx, Pi.sub_apply, hdiff_zero]
    rw [heq]; exact (eLpNorm_mono hdiff_le).trans hg_dist
  have hf_mem : MemLp f 2 ν := by
    rw [show f = ψk k - (ψk k - f) by ext x; simp]
    exact (hψk_mem k).sub ⟨(hψk_mem k).aestronglyMeasurable.sub hf_cont.aestronglyMeasurable, heLp.trans_lt ENNReal.ofReal_lt_top⟩
  have hψk_f : ‖(hψk_mem k).toLp (ψk k) - hf_mem.toLp f‖ < ε / 2 := by
    have hnorm : ‖(hψk_mem k).toLp (ψk k) - hf_mem.toLp f‖ = (eLpNorm (ψk k - f) 2 ν).toReal := by
      rw [Lp.norm_def]; congr 1; refine eLpNorm_congr_ae ?_
      filter_upwards [Lp.coeFn_sub ((hψk_mem k).toLp (ψk k)) (hf_mem.toLp f), (hψk_mem k).coeFn_toLp, hf_mem.coeFn_toLp] with x hs h1 h2
      rw [hs, Pi.sub_apply, h1, h2]; rfl
    rw [hnorm]; exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top heLp).trans_eq (ENNReal.toReal_ofReal (by positivity))).trans_lt (by linarith)
  refine ⟨f, hf_mem, hg_supp.smul_left, hf_cont, hf_sub, ?_⟩
  have := norm_add_le (ψ - (hψk_mem k).toLp (ψk k)) ((hψk_mem k).toLp (ψk k) - hf_mem.toLp f); rw [sub_add_sub_cancel] at this; linarith

/-- **Full Strong Continuity of Mackey-Induced Tachyonic Poincaré Representations:**
for every strongly continuous unitary representation `ρ` of `SU(1, 1)` on a Hilbert space `E`,
the induced representation `wignerTachyonicInducedRep μ hμ ρ hρ_cont` is strongly continuous
everywhere on `PoincareCover = SL(2, ℂ) ⋉ ℝ^{1,3}`. -/
theorem wignerTachyonicInducedRep_strongly_continuous (μ : ℝ) (hμ : 0 < μ) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (ρ : SU11 →* (E →ₗᵢ[ℂ] E)) (hρ_cont : ∀ v : E, Continuous fun h : SU11 => ρ h v)
    (ψ : TachyonicInducedL2 μ E) :
    Continuous fun g : PoincareCover => wignerTachyonicInducedRep μ hμ ρ hρ_cont g ψ := by
  let D : Set (TachyonicInducedL2 μ E) :=
    {χ | ∃ (f : TachyonChart → E) (hf_mem : MemLp f 2 (lorentzTachyonicMeasure μ)),
      HasCompactSupport f ∧ Continuous f ∧ tsupport f ⊆ Set.univ ×ˢ tachyonExt μ ∧ χ = hf_mem.toLp f}
  have hD : Dense D := by
    rw [Metric.dense_iff]; intro χ ε hε
    obtain ⟨f, hf_mem, hsupp, hcont, hsub, hlt⟩ := exists_compact_tachyon_approx_E μ χ hε
    exact ⟨hf_mem.toLp f, by rwa [Metric.mem_ball, dist_comm, dist_eq_norm], ⟨f, hf_mem, hsupp, hcont, hsub, rfl⟩⟩
  refine poincare_strongly_continuous_of_dense_at_one (wignerTachyonicInducedRep μ hμ ρ hρ_cont) hD ?_ ψ
  rintro _ ⟨f, hf_mem, hf_supp, hf_cont, hf_sub, rfl⟩
  by_cases hne : (tsupport f).Nonempty
  · refine tendsto_nhds_iff_seq_tendsto.mpr fun g hg => ?_
    let Φ : SL2C × TachyonChart → Momentum := fun p => sl2Act p.1 (tachyonVec μ p.2)
    have hΦ_cont : Continuous Φ := continuous_pi fun i => by
      have heq : (fun p : SL2C × TachyonChart => Φ p i) = fun p => ∑ j : Fin 4, lorentzMat p.1 i j * tachyonVec μ p.2 j :=
        funext fun p => by dsimp only [Φ]; rw [← lorentzMat_mulVec_eq_sl2Act]; rfl
      rw [heq]; exact continuous_finsetSum _ fun j _ =>
        (((continuous_apply j).comp ((continuous_apply i).comp continuous_lorentzMat)).comp continuous_fst).mul
          (((continuous_apply j).comp (continuous_tachyonVec_ind μ)).comp continuous_snd)
    obtain ⟨x₀, hx₀, hmin⟩ := hf_supp.exists_isMinOn hne ((continuous_tachyonEnergy μ).comp continuous_snd).continuousOn
    set δ : ℝ := tachyonEnergy μ x₀.2 / 2; have hδ : 0 < δ := half_pos (tachyonEnergy_pos (hf_sub hx₀).2)
    have htube : ({(1 : SL2C)} ×ˢ tsupport f) ⊆ {p : SL2C × TachyonChart | δ < |(Φ p) 0|} := by
      rintro ⟨A, x⟩ ⟨hA, hx⟩; have hA1 : A = 1 := hA; subst hA1; change δ < |Φ (1, x) 0|
      have hval : |(Φ (1, x)) 0| = tachyonEnergy μ x.2 := by
        simp [Φ, sl2Act_one, tachyonVec, abs_mul, show |tachyonSign x.1| = 1 by cases x.1 <;> simp [tachyonSign],
          abs_of_pos (tachyonEnergy_pos (hf_sub hx).2)]
      rw [hval]; exact lt_of_lt_of_le (half_lt_self (tachyonEnergy_pos (hf_sub hx₀).2)) (hmin hx)
    obtain ⟨U, V, hU_open, _, h1U, hKV, hUV⟩ :=
      generalized_tube_lemma isCompact_singleton hf_supp (isOpen_lt continuous_const ((continuous_apply 0).comp hΦ_cont).abs) htube
    have hrot_tend : Filter.Tendsto (fun n => (g n).rot) Filter.atTop (nhds 1) :=
      continuous_poincareCover_rot.continuousAt.tendsto.comp hg
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hrot_tend.eventually (hU_open.mem_nhds (h1U rfl)))
    have hS_comp : IsCompact (insert (1 : SL2C) (Set.range fun n => (g (n + N)).rot)) :=
      (hrot_tend.comp (Filter.tendsto_add_atTop_nat N)).isCompact_insert_range
    obtain ⟨R, hR⟩ := ((hS_comp.prod hf_supp).image (continuous_pi fun i : Fin 3 => (continuous_apply i.succ).comp hΦ_cont)).isBounded.subset_closedBall (0 : Fin 3 → ℝ)
    let Q_dom : Set (Fin 3 → ℝ) := {q | μ ^ 2 + δ ^ 2 ≤ ∑ i : Fin 3, q i ^ 2} ∩ Metric.closedBall 0 R
    let B_dom : Set TachyonChart := Set.univ ×ˢ Q_dom
    have hQ_meas : MeasurableSet Q_dom :=
      (isClosed_le continuous_const (continuous_finsetSum _ fun i _ => (continuous_apply i).pow 2)).measurableSet.inter measurableSet_closedBall
    obtain ⟨M, hM⟩ := hf_supp.exists_bound_of_continuous hf_cont
    have hmem_B (A : SL2C) (hA_S : A ∈ insert (1 : SL2C) (Set.range fun n => (g (n + N)).rot)) (hA_U : A ∈ U)
        {x : TachyonChart} (hx : x ∈ tsupport f) {y : TachyonChart} (hy : tachyonVec μ y = Φ (A, x)) : y ∈ B_dom := by
      have h0 : δ < |(Φ (A, x)) 0| := hUV ⟨hA_U, hKV hx⟩
      have hnormSq : minkNormSq (Φ (A, x)) = -(μ ^ 2) := by
        rw [sl2Act_preserves_minkNormSq, minkNormSq_eq]
        simp only [tachyonVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        rw [mul_pow, tachyonSign_sq, one_mul, tachyonEnergy, Real.sq_sqrt (sub_pos.mpr (hf_sub hx).2).le, Fin.sum_univ_three]; ring
      have hy_succ : y.2 = fun i : Fin 3 => Φ (A, x) i.succ := funext fun i => by
        have := congr_fun hy i.succ; fin_cases i <;> simpa [tachyonVec] using this
      have hsum : ∑ i : Fin 3, y.2 i ^ 2 = μ ^ 2 + (Φ (A, x) 0) ^ 2 := by
        rw [minkNormSq_eq] at hnormSq; rw [hy_succ, Fin.sum_univ_three]; change Φ (A, x) 1 ^ 2 + Φ (A, x) 2 ^ 2 + Φ (A, x) 3 ^ 2 = _; linarith
      refine ⟨trivial, ?_, by rw [hy_succ]; exact hR ⟨(A, x), ⟨hA_S, hx⟩, rfl⟩⟩
      change μ ^ 2 + δ ^ 2 ≤ ∑ i : Fin 3, y.2 i ^ 2; nlinarith [sq_abs (Φ (A, x) 0), hδ]
    let G : ℕ → TachyonChart → E := fun n y =>
      Complex.exp (I * (minkDot (g (n + N)).trans (tachyonVec μ y) : ℂ)) •
        ρ (tachyonCocycle μ hμ (g (n + N)).rot y) (f (boostTachyon μ (g (n + N)).rot⁻¹ y))
    have hU_ae (n : ℕ) : (wignerTachyonicInducedRep μ hμ ρ hρ_cont (g (n + N)) (hf_mem.toLp f) : TachyonChart → E) =ᵐ[lorentzTachyonicMeasure μ] G n := by
      filter_upwards [wignerTachyonicInducedOp_coeFn μ hμ ρ hρ_cont (g (n + N)) (hf_mem.toLp f),
        (measurePreserving_boostTachyon μ (g (n + N)).rot⁻¹).quasiMeasurePreserving.ae_eq_comp hf_mem.coeFn_toLp] with y hop hcomp
      simp only [Function.comp_apply] at hcomp; exact hop.trans (by dsimp only [G]; rw [hcomp])
    have hl2_sq (d : TachyonicInducedL2 μ E) : ‖d‖ ^ 2 = ∫ x, ‖d x‖ ^ 2 ∂(lorentzTachyonicMeasure μ) := by
      have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) d d)
      rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) d d)] at hi; simpa only [inner_self_eq_norm_sq] using hi
    have hnorm_sq (n : ℕ) : ‖wignerTachyonicInducedRep μ hμ ρ hρ_cont (g (n + N)) (hf_mem.toLp f) - hf_mem.toLp f‖ ^ 2 =
        ∫ y, ‖G n y - f y‖ ^ 2 ∂(lorentzTachyonicMeasure μ) := by
      rw [hl2_sq]; refine integral_congr_ae ?_
      filter_upwards [Lp.coeFn_sub (wignerTachyonicInducedRep μ hμ ρ hρ_cont (g (n + N)) (hf_mem.toLp f)) (hf_mem.toLp f),
        hU_ae n, hf_mem.coeFn_toLp] with y hsub hop hf0; rw [hsub, Pi.sub_apply, hop, hf0]
    have hmeas (n : ℕ) : AEStronglyMeasurable (fun y => ‖G n y - f y‖ ^ 2) (lorentzTachyonicMeasure μ) :=
      ((((Lp.aestronglyMeasurable (wignerTachyonicInducedRep μ hμ ρ hρ_cont (g (n + N)) (hf_mem.toLp f))).congr (hU_ae n)).sub
        hf_cont.aestronglyMeasurable).norm).pow 2
    have hbound_int : Integrable (B_dom.indicator fun _ => (2 * M) ^ 2) (lorentzTachyonicMeasure μ) :=
      (integrableOn_const (hs := (tachyon_measure_lt_top_ind (μ := μ) (R := R) hδ).ne)).integrable_indicator (MeasurableSet.univ.prod hQ_meas)
    have hbound (n : ℕ) : ∀ᵐ y ∂(lorentzTachyonicMeasure μ), ‖‖G n y - f y‖ ^ 2‖ ≤ B_dom.indicator (fun _ => (2 * M) ^ 2) y :=
      ae_of_all _ fun y => by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        by_cases hy : y ∈ B_dom
        · rw [Set.indicator_of_mem hy]; refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
          have htri := norm_sub_le (G n y) (f y)
          have hGn : ‖G n y‖ = ‖f (boostTachyon μ (g (n + N)).rot⁻¹ y)‖ := by
            dsimp only [G]; rw [norm_smul, mul_comm I, Complex.norm_exp_ofReal_mul_I, one_mul, (ρ _).norm_map]
          linarith [hM (boostTachyon μ (g (n + N)).rot⁻¹ y), hM y]
        · rw [Set.indicator_of_notMem hy]
          have hfy : f y = 0 := image_eq_zero_of_notMem_tsupport fun hmem =>
            hy (hmem_B 1 (Set.mem_insert 1 _) (h1U rfl) hmem (by simp [Φ, sl2Act_one]))
          have h0_not_ext : (0 : Fin 3 → ℝ) ∉ tachyonExt μ := fun h => by
            simp only [tachyonExt, Set.mem_ofPred_eq, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
              zero_pow, Finset.sum_const_zero] at h; linarith [sq_pos_of_pos hμ]
          have hfAy : f (boostTachyon μ (g (n + N)).rot⁻¹ y) = 0 := image_eq_zero_of_notMem_tsupport fun hmem => by
            by_cases hy_ext : y.2 ∈ tachyonExt μ
            · by_cases h0 : (sl2Act (g (n + N)).rot⁻¹ (tachyonVec μ y)) 0 ≠ 0
              · have hrec := (boostTachyon_good_props hy_ext h0).2
                exact hy (hmem_B (g (n + N)).rot (Set.mem_insert_of_mem 1 ⟨n, rfl⟩) (hN (n + N) (Nat.le_add_left N n)) hmem
                  (by simp only [Φ, hrec, ← sl2Act_mul, mul_inv_cancel, sl2Act_one]))
              · exact h0_not_ext (hf_sub ((show boostTachyon μ (g (n + N)).rot⁻¹ y = (y.1, 0) by unfold boostTachyon; rw [if_pos hy_ext, if_neg h0]) ▸ hmem)).2
            · exact h0_not_ext (hf_sub ((show boostTachyon μ (g (n + N)).rot⁻¹ y = (y.1, 0) by unfold boostTachyon; rw [if_neg hy_ext]) ▸ hmem)).2
          simp [G, hfy, hfAy]
    have hlim : ∀ᵐ y ∂(lorentzTachyonicMeasure μ), Filter.Tendsto (fun n => ‖G n y - f y‖ ^ 2) Filter.atTop (nhds 0) := by
      filter_upwards [ae_mem_tachyonExt μ, ae_tachyon_q2_ne_zero μ] with y hy_ext hy_q2
      have hrot_inv : Filter.Tendsto (fun n => (g (n + N)).rot⁻¹) Filter.atTop (nhds 1) := by
        simpa only [Function.comp_def, inv_one] using continuous_inv.continuousAt.tendsto.comp (hrot_tend.comp (Filter.tendsto_add_atTop_nat N))
      have hΦy : Filter.Tendsto (fun n => sl2Act (g (n + N)).rot⁻¹ (tachyonVec μ y)) Filter.atTop (nhds (tachyonVec μ y)) := by
        have hc : Continuous fun A : SL2C => Φ (A, y) := hΦ_cont.comp (continuous_id.prodMk continuous_const)
        simpa only [Function.comp_def, Φ, sl2Act_one] using hc.continuousAt.tendsto.comp hrot_inv
      have hy0_ne : tachyonVec μ y 0 ≠ 0 := mul_ne_zero (tachyonSign_ne_zero y.1) (tachyonEnergy_pos hy_ext).ne'
      have h0_ev : ∀ᶠ n in Filter.atTop, (sl2Act (g (n + N)).rot⁻¹ (tachyonVec μ y)) 0 ≠ 0 :=
        ((continuous_apply 0).continuousAt.tendsto.comp hΦy).eventually (isOpen_ne.mem_nhds hy0_ne)
      have hsign_ev : ∀ᶠ n in Filter.atTop, decide (0 < (sl2Act (g (n + N)).rot⁻¹ (tachyonVec μ y)) 0) = y.1 := by
        have h0t := (continuous_apply 0).continuousAt.tendsto.comp hΦy
        cases hb : y.1
        · have hneg : tachyonVec μ y 0 < 0 := by simp [tachyonVec, tachyonSign, hb, tachyonEnergy_pos hy_ext]
          filter_upwards [h0t.eventually (isOpen_gt' (0 : ℝ) |>.mem_nhds hneg)] with n hn
          have hn' : sl2Act (g (n + N)).rot⁻¹ (tachyonVec μ y) 0 < 0 := hn
          simp [not_lt.mpr hn'.le]
        · have hpos : 0 < tachyonVec μ y 0 := by simp [tachyonVec, tachyonSign, hb, tachyonEnergy_pos hy_ext]
          filter_upwards [h0t.eventually (isOpen_lt' (0 : ℝ) |>.mem_nhds hpos)] with n hn
          have hn' : 0 < sl2Act (g (n + N)).rot⁻¹ (tachyonVec μ y) 0 := hn
          simp [hn']
      have hbt_tend : Filter.Tendsto (fun n => boostTachyon μ (g (n + N)).rot⁻¹ y) Filter.atTop (nhds y) := by
        have hspatial : Filter.Tendsto (fun n => (y.1, fun i : Fin 3 => (sl2Act (g (n + N)).rot⁻¹ (tachyonVec μ y)) i.succ))
            Filter.atTop (nhds y) := by
          have h2 : Filter.Tendsto (fun n => fun i : Fin 3 => (sl2Act (g (n + N)).rot⁻¹ (tachyonVec μ y)) i.succ)
              Filter.atTop (nhds y.2) := tendsto_pi_nhds.mpr fun i => by
            have := (continuous_apply i.succ).continuousAt.tendsto.comp hΦy
            simpa only [Function.comp_def, show tachyonVec μ y i.succ = y.2 i by fin_cases i <;> rfl] using this
          exact tendsto_const_nhds.prodMk_nhds h2
        refine hspatial.congr' ?_
        filter_upwards [h0_ev, hsign_ev] with n h0 hs
        rw [boostTachyon_eq_of_good_ind hy_ext h0, hs]
      have hsec_tend : Filter.Tendsto (fun n => tachyonSection μ hμ (boostTachyon μ (g (n + N)).rot⁻¹ y))
          Filter.atTop (nhds (tachyonSection μ hμ y)) :=
        (continuousAt_tachyonSection hμ hy_ext hy_q2).tendsto.comp hbt_tend
      have hcoc_tend : Filter.Tendsto (fun n => tachyonCocycle μ hμ (g (n + N)).rot y) Filter.atTop (nhds 1) := by
        have hval_tend : Filter.Tendsto (fun n => ((tachyonCocycle μ hμ (g (n + N)).rot y : SU11) : SL2C))
            Filter.atTop (nhds 1) := by
          have hmul_tend : Filter.Tendsto
              (fun n => (tachyonSection μ hμ y)⁻¹ * (g (n + N)).rot * tachyonSection μ hμ (boostTachyon μ (g (n + N)).rot⁻¹ y))
              Filter.atTop (nhds ((tachyonSection μ hμ y)⁻¹ * 1 * tachyonSection μ hμ y)) :=
            (tendsto_const_nhds.mul (hrot_tend.comp (Filter.tendsto_add_atTop_nat N))).mul hsec_tend
          rw [mul_one, inv_mul_cancel] at hmul_tend
          refine hmul_tend.congr' ?_
          filter_upwards [h0_ev] with n h0
          have hc : y.2 ∈ tachyonExt μ ∧ (sl2Act (g (n + N)).rot⁻¹ (tachyonVec μ y)) 0 ≠ 0 := ⟨hy_ext, h0⟩
          unfold tachyonCocycle; rw [dif_pos hc]
        exact Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mpr hval_tend
      have hphase_tend : Filter.Tendsto (fun n => Complex.exp (I * (minkDot (g (n + N)).trans (tachyonVec μ y) : ℂ)))
          Filter.atTop (nhds 1) := by
        have hdot : Continuous fun b : Momentum => minkDot b (tachyonVec μ y) := by
          unfold minkDot; exact ((((continuous_apply (0 : Fin 4)).mul continuous_const).sub ((continuous_apply (1 : Fin 4)).mul continuous_const)).sub
            ((continuous_apply (2 : Fin 4)).mul continuous_const)).sub ((continuous_apply (3 : Fin 4)).mul continuous_const)
        simpa [Function.comp_def, show (1 : PoincareCover).trans = 0 from rfl, minkDot_zero_left] using
          (Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
            (hdot.comp continuous_poincareCover_trans)))).continuousAt.tendsto.comp (hg.comp (Filter.tendsto_add_atTop_nat N))
      have hf_tend : Filter.Tendsto (fun n => f (boostTachyon μ (g (n + N)).rot⁻¹ y)) Filter.atTop (nhds (f y)) :=
        hf_cont.continuousAt.tendsto.comp hbt_tend
      have hρ_tend : Filter.Tendsto (fun n => ρ (tachyonCocycle μ hμ (g (n + N)).rot y) (f (boostTachyon μ (g (n + N)).rot⁻¹ y)))
          Filter.atTop (nhds (f y)) := by
        simpa only [Function.comp_def, map_one, LinearIsometry.coe_one, id_eq] using
          (su11_rep_jointly_continuous ρ hρ_cont).continuousAt.tendsto.comp (hcoc_tend.prodMk_nhds hf_tend)
      have hG_tend : Filter.Tendsto (fun n => G n y) Filter.atTop (nhds (f y)) := by
        simpa only [one_smul] using hphase_tend.smul hρ_tend
      simpa only [sub_self, norm_zero, zero_pow two_ne_zero] using ((hG_tend.sub (tendsto_const_nhds (x := f y))).norm).pow 2
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have htend_sq : Filter.Tendsto (fun n => ‖wignerTachyonicInducedRep μ hμ ρ hρ_cont (g n) (hf_mem.toLp f) - hf_mem.toLp f‖ ^ 2) Filter.atTop (nhds 0) :=
      (Filter.tendsto_add_atTop_iff_nat N).mp (by simp_rw [hnorm_sq]; simpa using tendsto_integral_of_dominated_convergence _ hmeas hbound_int hbound hlim)
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using Real.continuous_sqrt.continuousAt.tendsto.comp htend_sq
  · have hf0 : f = 0 := funext fun x => image_eq_zero_of_notMem_tsupport fun hx => hne ⟨x, hx⟩
    have hto0 : hf_mem.toLp f = 0 := Lp.ext <| by
      filter_upwards [hf_mem.coeFn_toLp, Lp.coeFn_zero E 2 (lorentzTachyonicMeasure μ)] with x h1 h2; rw [h1, hf0, Pi.zero_apply, h2]; rfl
    rw [hto0]; simp only [map_zero]; exact tendsto_const_nhds

end
end SymmetryPhysics.Spacetime.Wigner
