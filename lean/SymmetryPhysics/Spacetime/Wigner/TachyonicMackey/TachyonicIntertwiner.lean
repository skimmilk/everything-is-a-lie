/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.TachyonicMackey.TachyonicInducedPVM
import SymmetryPhysics.Spacetime.Wigner.TachyonicMackey.TachyonicDecomposable

/-!
# Tachyonic Mackey Intertwiner Theorem (Arbitrary Separable Fibers)

For any `μ > 0`, any separable complex Hilbert spaces `E₁, E₂` (including infinite-dimensional
fibers), and any strongly continuous unitary `SU(1, 1)` representations `ρ₁, ρ₂`, proves that every
bounded operator `T : TachyonicInducedL2 μ E₁ →L[ℂ] TachyonicInducedL2 μ E₂` intertwining
`wignerTachyonicInducedRep` and `wignerTachyonicInducedPVM` is a constant fiber multiplier
`tachyonConstMulCLM μ T₀` for a bounded `SU(1, 1)` intertwiner `T₀ : E₁ →L[ℂ] E₂`, via
`SL(2, ℂ)`-Haar descent on `sl2TachyonMeasure`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open SymmetryPhysics.Spacetime.Wigner.HarishChandraBridge
open SymmetryPhysics.Spacetime.Wigner.TachyonicMackey
open Complex Matrix MeasureTheory Function Filter TopologicalSpace
open scoped Matrix InnerProductSpace ENNReal Topology TachyonicMackey
noncomputable section

namespace TachyonicMackey

section Intertwiner
variable {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [InnerProductSpace ℂ E₁] [CompleteSpace E₁] [SeparableSpace E₁]
variable [NormedAddCommGroup E₂] [InnerProductSpace ℂ E₂] [CompleteSpace E₂] [SeparableSpace E₂]

/-- **Tachyonic Mackey Intertwiner Theorem (Arbitrary Separable Fibers):** For any `μ > 0`, any
separable complex Hilbert spaces `E₁, E₂`, any strongly continuous unitary `SU(1, 1)`
representations `ρ₁, ρ₂`, and any bounded operator `T : TachyonicInducedL2 μ E₁ →L[ℂ] TachyonicInducedL2 μ E₂`
intertwining both `wignerTachyonicInducedRep` and `wignerTachyonicInducedPVM`, there exists a
bounded `SU(1, 1)` intertwiner `T₀ : E₁ →L[ℂ] E₂` such that `T = tachyonConstMulCLM μ T₀`. -/
theorem tachyonic_intertwiner_eq_constMulCLM {μ : ℝ} (hμ : 0 < μ)
    {ρ₁ : SU11 →* (E₁ →ₗᵢ[ℂ] E₁)} (hρ₁ : ∀ v : E₁, Continuous fun h : SU11 => ρ₁ h v)
    {ρ₂ : SU11 →* (E₂ →ₗᵢ[ℂ] E₂)} (hρ₂ : ∀ v : E₂, Continuous fun h : SU11 => ρ₂ h v)
    (T : TachyonicInducedL2 μ E₁ →L[ℂ] TachyonicInducedL2 μ E₂)
    (hT_U : ∀ g : PoincareCover,
      T ∘L (wignerTachyonicInducedRep μ hμ ρ₁ hρ₁ g).toContinuousLinearMap =
        (wignerTachyonicInducedRep μ hμ ρ₂ hρ₂ g).toContinuousLinearMap ∘L T)
    (hT_P : ∀ s : Set Momentum, MeasurableSet s →
      T ∘L (wignerTachyonicInducedPVM μ hμ ρ₁ hρ₁).E s =
        (wignerTachyonicInducedPVM μ hμ ρ₂ hρ₂).E s ∘L T) :
    ∃ T₀ : E₁ →L[ℂ] E₂,
      (∀ h : SU11, T₀ ∘L (ρ₁ h).toContinuousLinearMap = (ρ₂ h).toContinuousLinearMap ∘L T₀) ∧
      T = tachyonConstMulCLM μ T₀ := by
  have : BorelSpace SL2C := Subtype.borelSpace _
  let ν := lorentzTachyonicMeasure μ; let μS := sl2TachyonMeasure μ hμ
  have : SigmaFinite μS := sigmaFinite_sl2TachyonMeasure μ hμ
  have : NeZero μS := neZero_sl2TachyonMeasure μ hμ
  have : Measure.IsMulLeftInvariant μS := isMulLeftInvariant_sl2TachyonMeasure μ hμ
  have hT_ind (t : Set TachyonChart) (ht : MeasurableSet t) :
      T ∘L tachyonIndMulOp (E := E₁) μ t = tachyonIndMulOp (E := E₂) μ t ∘L T := by
    let s : Set Momentum := tachyonUnchart ⁻¹' t
    have hs : MeasurableSet s := measurable_tachyonUnchart ht
    have hiff : ∀ᵐ x ∂ν, x ∈ tachyonVec μ ⁻¹' s ↔ x ∈ t := (ae_mem_tachyonExt μ).mono fun x hx => by
      have hinv : tachyonUnchart (tachyonVec μ x) = x := by
        refine Prod.ext ?_ (funext fun i => by fin_cases i <;> rfl)
        cases hb : x.1 <;> simp [tachyonUnchart, tachyonVec, tachyonSign, hb, tachyonEnergy_pos hx, not_lt.mpr (tachyonEnergy_pos hx).le]
      simp [s, hinv]
    rw [← tachyonIndMulOp_congr_ae ((measurable_tachyonVec_tm μ) hs) ht hiff,
      ← tachyonIndMulOp_congr_ae ((measurable_tachyonVec_tm μ) hs) ht hiff]
    exact hT_P s hs
  obtain ⟨A, hA_sm, _, hT_ae⟩ := decomposable_of_comm_tachyonIndMulOp hT_ind
  have hA_cov (G : SL2C) : ∀ᵐ x ∂ν,
      A x ∘L (ρ₁ (tachyonCocycle μ hμ G x)).toContinuousLinearMap =
        (ρ₂ (tachyonCocycle μ hμ G x)).toContinuousLinearMap ∘L A (boostTachyon μ G⁻¹ x) := by
    have : Nonempty E₁ := ⟨0⟩; obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E₁
    have hD (n : ℕ) (k : ℕ) : ∀ᵐ x ∂ν, x ∈ tachyonShell μ k →
        A x (ρ₁ (tachyonCocycle μ hμ G x) (d n)) = ρ₂ (tachyonCocycle μ hμ G x) (A (boostTachyon μ G⁻¹ x) (d n)) := by
      let B := tachyonShell μ k; have hBm := measurableSet_tachyonShell μ k
      have hBfin := lorentzTachyonicMeasure_tachyonShell_lt_top μ k
      let ψ : TachyonicInducedL2 μ E₁ :=
        Lp.compMeasurePreservingₗᵢ ℂ (boostTachyon μ G) (measurePreserving_boostTachyon μ G)
          (indicatorConstLp 2 hBm hBfin.ne (d n))
      have hψ_ae : ∀ᵐ x ∂ν, ψ (boostTachyon μ G⁻¹ x) = B.indicator (fun _ => d n) x := by
        filter_upwards [(measurePreserving_boostTachyon μ G⁻¹).quasiMeasurePreserving.ae_eq_comp
            (Lp.coeFn_compMeasurePreserving (indicatorConstLp 2 hBm hBfin.ne (d n)) (measurePreserving_boostTachyon μ G)),
          indicatorConstLp_coeFn (p := 2) (hs := hBm) (hμs := hBfin.ne) (c := d n),
          ae_boostTachyon_good μ G⁻¹] with x h1 h2 ⟨hx, h0⟩
        simp only [Function.comp_apply] at h1
        have hinv := (boostTachyon_good_spec hx h0).2.2; rw [inv_inv] at hinv
        exact h1.trans (by rw [hinv]; exact h2)
      have hTU := congr_arg (fun L => L ψ) (hT_U (poincareRot G))
      filter_upwards [hT_ae (wignerTachyonicInducedRep μ hμ ρ₁ hρ₁ (poincareRot G) ψ),
        wignerTachyonicInducedRep_coeFn μ hμ ρ₁ hρ₁ (poincareRot G) ψ,
        wignerTachyonicInducedRep_coeFn μ hμ ρ₂ hρ₂ (poincareRot G) (T ψ),
        (measurePreserving_boostTachyon μ G⁻¹).quasiMeasurePreserving.ae_eq_comp (hT_ae ψ),
        hψ_ae] with x h1 h2 h3 h4 h5 hxB
      simp only [Function.comp_apply] at h4
      have hrotG : (poincareRot G).rot = G := rfl
      have htransG : (poincareRot G).trans = 0 := rfl
      have hTUx : (T (wignerTachyonicInducedRep μ hμ ρ₁ hρ₁ (poincareRot G) ψ)) x =
          (wignerTachyonicInducedRep μ hμ ρ₂ hρ₂ (poincareRot G) (T ψ)) x := congr_arg (fun φ : TachyonicInducedL2 μ E₂ => φ x) hTU
      rw [h1, h2, h3, hrotG, htransG, h4, h5, Set.indicator_of_mem hxB] at hTUx
      simpa [minkDot_zero_left] using hTUx
    filter_upwards [ae_exists_mem_tachyonShell μ, ae_all_iff.mpr fun n => ae_all_iff.mpr fun k => hD n k] with x ⟨k, hxk⟩ hall
    refine ContinuousLinearMap.ext fun v => ?_
    have heq := hd.equalizer ((A x).continuous.comp (ρ₁ _).continuous) ((ρ₂ _).continuous.comp (A _).continuous) (funext fun n => hall n k hxk)
    exact congr_fun heq v
  let Φ (C : SL2C) : E₁ →L[ℂ] E₂ :=
    (ρ₂ (tachyonPolarInv μ hμ C).2⁻¹).toContinuousLinearMap ∘L A (tachyonPolarInv μ hμ C).1 ∘L
      (ρ₁ (tachyonPolarInv μ hμ C).2).toContinuousLinearMap
  have hΦ_sm (v : E₁) : StronglyMeasurable fun C : SL2C => Φ C v := by
    have h1 : StronglyMeasurable fun C : SL2C => ρ₁ (tachyonPolarInv μ hμ C).2 v :=
      (hρ₁ v).stronglyMeasurable.comp_measurable (measurable_snd.comp (measurable_tachyonPolarInv μ hμ))
    have h2 : StronglyMeasurable fun C : SL2C => A (tachyonPolarInv μ hμ C).1 (ρ₁ (tachyonPolarInv μ hμ C).2 v) :=
      stronglyMeasurable_clm_apply (fun w => (hA_sm w).comp_measurable (measurable_fst.comp (measurable_tachyonPolarInv μ hμ))) h1
    exact (su11_rep_jointly_continuous ρ₂ hρ₂).comp_stronglyMeasurable
      ((continuous_inv.measurable.comp (measurable_snd.comp (measurable_tachyonPolarInv μ hμ))).stronglyMeasurable.prodMk h2)
  have hΦ_inv (G : SL2C) : ∀ᵐ C ∂μS, Φ (G⁻¹ * C) = Φ C := by
    filter_upwards [(measurePreserving_tachyonPolarInv μ hμ).quasiMeasurePreserving.ae
        ((Measure.quasiMeasurePreserving_fst (μ := ν) (ν := su11HaarSub)).ae (hA_cov G)),
      ae_sl2TachyonMeasure_good μ hμ,
      (measurePreserving_mul_left μS G⁻¹).quasiMeasurePreserving.ae (ae_sl2TachyonMeasure_good μ hμ)] with C hcov hCg hGCg
    set x := (tachyonPolarInv μ hμ C).1; set r := (tachyonPolarInv μ hμ C).2
    have hx_eq : x = tachyonChartOfSL2C μ C := by simp [x, tachyonPolarInv, dif_pos hCg.1]
    have hx_ext : x.2 ∈ tachyonExt μ := hx_eq ▸ hCg.2
    have hC_pol : tachyonPolar μ hμ (x, r) = C := tachyonPolar_tachyonPolarInv hμ hCg.1
    have hx_vec : tachyonVec μ x = sl2Act C (tachyonicRep μ) := by
      rw [← hC_pol, tachyonPolar, sl2Act_mul, (stabilizer_tachyonic_eq_SU11 hμ.ne' r.1).mpr r.2, tachyonSection_spec hμ hx_ext]
    have hx_b0 : (sl2Act G⁻¹ (tachyonVec μ x)) 0 ≠ 0 := by rw [hx_vec, ← sl2Act_mul]; exact hGCg.1
    have hGC_pol : G⁻¹ * C = tachyonPolar μ hμ (boostTachyon μ G⁻¹ x, tachyonCocycle μ hμ G⁻¹ (boostTachyon μ G⁻¹ x) * r) := by
      conv_lhs => rw [← hC_pol]; exact tachyonPolar_mul_left hμ G⁻¹ hx_ext hx_b0 r
    have hGC_inv : tachyonPolarInv μ hμ (G⁻¹ * C) =
        (boostTachyon μ G⁻¹ x, tachyonCocycle μ hμ G⁻¹ (boostTachyon μ G⁻¹ x) * r) := by
      rw [hGC_pol, tachyonPolarInv_tachyonPolar hμ (boostTachyon_good_spec hx_ext hx_b0).1]
    have hcoc_inv : tachyonCocycle μ hμ G⁻¹ (boostTachyon μ G⁻¹ x) = (tachyonCocycle μ hμ G x)⁻¹ := by
      rw [← tachyonCocycle_inv_eq hμ G hx_ext hx_b0, inv_inv]
    refine ContinuousLinearMap.ext fun v => ?_
    change ρ₂ (tachyonPolarInv μ hμ (G⁻¹ * C)).2⁻¹ (A (tachyonPolarInv μ hμ (G⁻¹ * C)).1 (ρ₁ (tachyonPolarInv μ hμ (G⁻¹ * C)).2 v)) =
      ρ₂ r⁻¹ (A x (ρ₁ r v))
    rw [hGC_inv, hcoc_inv, _root_.mul_inv_rev, inv_inv]
    change ρ₂ (r⁻¹ * tachyonCocycle μ hμ G x) (A (boostTachyon μ G⁻¹ x) (ρ₁ ((tachyonCocycle μ hμ G x)⁻¹ * r) v)) = _
    rw [map_mul ρ₂, map_mul ρ₁]; change ρ₂ r⁻¹ (ρ₂ (tachyonCocycle μ hμ G x) (A (boostTachyon μ G⁻¹ x) (ρ₁ (tachyonCocycle μ hμ G x)⁻¹ (ρ₁ r v)))) = _
    have hcov' := congr_arg (fun L : E₁ →L[ℂ] E₂ => L (ρ₁ (tachyonCocycle μ hμ G x)⁻¹ (ρ₁ r v))) hcov
    change A x (ρ₁ (tachyonCocycle μ hμ G x) (ρ₁ (tachyonCocycle μ hμ G x)⁻¹ (ρ₁ r v))) =
      ρ₂ (tachyonCocycle μ hμ G x) (A (boostTachyon μ G⁻¹ x) (ρ₁ (tachyonCocycle μ hμ G x)⁻¹ (ρ₁ r v))) at hcov'
    have hcancel : ρ₁ (tachyonCocycle μ hμ G x) (ρ₁ (tachyonCocycle μ hμ G x)⁻¹ (ρ₁ r v)) = ρ₁ r v := by
      change (ρ₁ (tachyonCocycle μ hμ G x) * ρ₁ (tachyonCocycle μ hμ G x)⁻¹) (ρ₁ r v) = _; rw [← map_mul, mul_inv_cancel, map_one]; rfl
    rw [← hcov', hcancel]
  have hS_m : MeasurableSet {p : SL2C × SL2C | Φ (p.1⁻¹ * p.2) = Φ p.2} := by
    have : Nonempty E₁ := ⟨0⟩; obtain ⟨d, hd⟩ := TopologicalSpace.exists_dense_seq E₁
    rw [show {p : SL2C × SL2C | Φ (p.1⁻¹ * p.2) = Φ p.2} =
        ⋂ n : ℕ, {p : SL2C × SL2C | Φ (p.1⁻¹ * p.2) (d n) = Φ p.2 (d n)} by
      ext p; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact ⟨fun h n => by rw [h], fun h => ContinuousLinearMap.ext fun v =>
        congr_fun (hd.equalizer (Φ _).continuous (Φ _).continuous (funext h)) v⟩]
    let _ : MeasurableSpace E₂ := borel E₂; have : BorelSpace E₂ := ⟨rfl⟩
    exact MeasurableSet.iInter fun n => measurableSet_eq_fun
      ((hΦ_sm (d n)).comp_measurable ((continuous_inv.comp continuous_fst).mul continuous_snd).measurable).measurable
      ((hΦ_sm (d n)).comp_measurable measurable_snd).measurable
  obtain ⟨C₀, hC₀⟩ := ((Measure.ae_ae_comm (μ := μS) (ν := μS) hS_m).mp (ae_of_all _ hΦ_inv)).exists
  let T₀ : E₁ →L[ℂ] E₂ := Φ C₀
  have hΦ_const : ∀ᵐ D ∂μS, Φ D = T₀ :=
    (((measurePreserving_mul_left μS C₀).quasiMeasurePreserving.comp (quasiMeasurePreserving_inv μS)).ae hC₀).mono fun D hD => by
      have hsimp : (C₀ * D⁻¹)⁻¹ * C₀ = D := by rw [_root_.mul_inv_rev, inv_inv, mul_assoc, inv_mul_cancel, mul_one]
      change Φ ((C₀ * D⁻¹)⁻¹ * C₀) = T₀ at hD; rwa [hsimp] at hD
  have hprod_eq : ∀ᵐ p ∂(ν.prod su11HaarSub), p.1.2 ∈ tachyonExt μ →
      (ρ₂ p.2⁻¹).toContinuousLinearMap ∘L A p.1 ∘L (ρ₁ p.2).toContinuousLinearMap = T₀ :=
    ((measurePreserving_tachyonPolar μ hμ).quasiMeasurePreserving.ae hΦ_const).mono fun p hp hp_ext => by
      have hinv := tachyonPolarInv_tachyonPolar hμ hp_ext p.2
      dsimp only [Φ] at hp; rwa [hinv] at hp
  have hν_ae : ∀ᵐ x ∂ν, ∀ᵐ h ∂su11HaarSub,
      (ρ₂ h⁻¹).toContinuousLinearMap ∘L A x ∘L (ρ₁ h).toContinuousLinearMap = T₀ :=
    ((ae_mem_tachyonExt μ).and (Measure.ae_ae_of_ae_prod hprod_eq)).mono fun x ⟨hx_ext, hxh⟩ =>
      hxh.mono fun h hh => hh hx_ext
  have : NeZero ν := ⟨fun h0 => (tachyonSheetBall_measure hμ true).1.ne' (by change ν ({true} ×ˢ tachyonBall μ) = 0; rw [h0]; rfl)⟩
  obtain ⟨x₀, hx₀⟩ := hν_ae.exists
  have hA_x₀_cont (v : E₁) : Continuous fun h : SU11 => ρ₂ h (T₀ (ρ₁ h⁻¹ v)) :=
    (su11_rep_jointly_continuous ρ₂ hρ₂).comp (continuous_id.prodMk (T₀.continuous.comp ((hρ₁ v).comp continuous_inv)))
  have hA_x₀_all (h : SU11) (v : E₁) : A x₀ v = ρ₂ h (T₀ (ρ₁ h⁻¹ v)) := by
    have hae : ∀ᵐ g ∂su11HaarSub, A x₀ v = ρ₂ g (T₀ (ρ₁ g⁻¹ v)) := hx₀.mono fun g hg => by
      have h1 := congr_arg (fun L : E₁ →L[ℂ] E₂ => ρ₂ g (L (ρ₁ g⁻¹ v))) hg
      change ρ₂ g (ρ₂ g⁻¹ (A x₀ (ρ₁ g (ρ₁ g⁻¹ v)))) = ρ₂ g (T₀ (ρ₁ g⁻¹ v)) at h1
      have hc1 : ρ₁ g (ρ₁ g⁻¹ v) = v := by change (ρ₁ g * ρ₁ g⁻¹) v = _; rw [← map_mul, mul_inv_cancel, map_one]; rfl
      have hc2 : ρ₂ g (ρ₂ g⁻¹ (A x₀ v)) = A x₀ v := by change (ρ₂ g * ρ₂ g⁻¹) (A x₀ v) = _; rw [← map_mul, mul_inv_cancel, map_one]; rfl
      rwa [hc1, hc2] at h1
    by_contra hne
    have hopen : IsOpen {g : SU11 | A x₀ v ≠ ρ₂ g (T₀ (ρ₁ g⁻¹ v))} :=
      isOpen_ne_fun continuous_const (hA_x₀_cont v)
    have hpos : 0 < su11HaarSub {g : SU11 | A x₀ v ≠ ρ₂ g (T₀ (ρ₁ g⁻¹ v))} := hopen.measure_pos su11HaarSub ⟨h, hne⟩
    exact hpos.ne' (ae_iff.mp hae)
  have hAx₀_eq_T₀ : A x₀ = T₀ := ContinuousLinearMap.ext fun v => by
    simpa [inv_one, map_one] using hA_x₀_all 1 v
  have hT₀_int (h : SU11) : T₀ ∘L (ρ₁ h).toContinuousLinearMap = (ρ₂ h).toContinuousLinearMap ∘L T₀ :=
    ContinuousLinearMap.ext fun v => by
      have h1 := hA_x₀_all h (ρ₁ h v); rw [hAx₀_eq_T₀] at h1
      have hc : ρ₁ h⁻¹ (ρ₁ h v) = v := by change (ρ₁ h⁻¹ * ρ₁ h) v = _; rw [← map_mul, inv_mul_cancel, map_one]; rfl
      rwa [hc] at h1
  have hA_ae_T₀ : ∀ᵐ x ∂ν, A x = T₀ := hν_ae.mono fun x hx => by
    obtain ⟨h, hh⟩ := hx.exists
    refine ContinuousLinearMap.ext fun v => ?_
    have h1 := congr_arg (fun L : E₁ →L[ℂ] E₂ => ρ₂ h (L (ρ₁ h⁻¹ v))) hh
    change ρ₂ h (ρ₂ h⁻¹ (A x (ρ₁ h (ρ₁ h⁻¹ v)))) = ρ₂ h (T₀ (ρ₁ h⁻¹ v)) at h1
    have hc1 : ρ₁ h (ρ₁ h⁻¹ v) = v := by change (ρ₁ h * ρ₁ h⁻¹) v = _; rw [← map_mul, mul_inv_cancel, map_one]; rfl
    have hc2 : ρ₂ h (ρ₂ h⁻¹ (A x v)) = A x v := by change (ρ₂ h * ρ₂ h⁻¹) (A x v) = _; rw [← map_mul, mul_inv_cancel, map_one]; rfl
    have hint := congr_arg (fun L : E₁ →L[ℂ] E₂ => L (ρ₁ h⁻¹ v)) (hT₀_int h)
    change T₀ (ρ₁ h (ρ₁ h⁻¹ v)) = ρ₂ h (T₀ (ρ₁ h⁻¹ v)) at hint
    rw [hc1, hc2] at h1; rw [hc1] at hint; exact h1.trans hint.symm
  refine ⟨T₀, hT₀_int, ContinuousLinearMap.ext fun φ => Lp.ext ?_⟩
  filter_upwards [hT_ae φ, tachyonConstMulCLM_coeFn μ T₀ φ, hA_ae_T₀] with x h1 h2 h3
  rw [h1, h2, h3]

end Intertwiner
end TachyonicMackey
end
end SymmetryPhysics.Spacetime.Wigner
