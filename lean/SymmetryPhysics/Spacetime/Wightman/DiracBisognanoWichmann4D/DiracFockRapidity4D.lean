/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D.DiracFockGauge4D

/-!
# `n`-Particle Dirac Rapidity–Fourier Spectral Representation & Creation Intertwining

Constructs the `n`-particle Dirac Fourier–rapidity unitary equivalence
`diracRapidityFourierN hm n : Lp ℂ 2 (prodMeasure (diracModeMeasure m) n) ≃ₗᵢ[ℂ] PiLp 2 (fun _ : Fin n → Bool × Fin 2 => Lp ℂ 2 (volume : Measure (E3N n)))`
and proves exact intertwining with:

1. **Boosts (`diracRapidityFourierN_boost`, `diracRapidityFourierN_deltaIt`):**
   `U_n(Λ₁(t))` acts diagonally on every `(b, s)` fiber as multiplication by
   `exp(-2π i t ∑_k ξ(k, 0))`, so `Δ_n^{it} = U_n(Λ₁(-2π t))` multiplies by
   `exp(+4π² i t ∑_k ξ(k, 0))`.
2. **Permutations (`diracRapidityFourierN_perm`):** `permComp σ` acts by `(bs, ξ) ↦ (bs ∘ σ, permE3N n σ ξ)`,
   so every fiber-independent, permutation-invariant multiplier preserves `SectorLp (diracModeMeasure m) false n`.
3. **Wedge Conjugation (`diracRapidityFourierN_wedgeConj`):**
   `J_n = Z_n Θ_n U_n(rotX1Pi)` maps fiber `bs` to `diracKleinTwistPhase n * star (φ (fun k => (!(bs k).1, (bs k).2 + 1)) (flipCoord0N n ξ))`.
4. **Fermionic Creation (`diracRapidityFourierN_createSector`):**
   `createSector (diracModeMeasure m) false ψ f` maps to the antisymmetrized tensor sum
   `(n + 1)^{-1/2} ∑_k (-1)^k tensorE3N k (ℱ₁ ψ (bs k)) (ℱ_n f (bs ∘ k.succAbove))`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Matrix
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal Matrix

noncomputable section

/-! ### `n`-Particle Dirac Fourier–Rapidity Equivalence & Exact Intertwining -/

/-- `n`-particle Dirac Fourier–rapidity unitary equivalence into `4ⁿ` copies of `L²(E3N n)`. -/
def diracRapidityFourierN {m : ℝ} (hm : 0 < m) (n : ℕ) :
    Lp ℂ 2 (prodMeasure (diracModeMeasure m) n) ≃ₗᵢ[ℂ]
      PiLp 2 (fun _ : Fin n → Bool × Fin 2 => Lp ℂ 2 (volume : Measure (E3N n))) :=
  (diracRapidityGaugeN hm n).trans ((diracSliceEquivN m n).trans
    { toLinearEquiv :=
        { toFun := fun g => WithLp.toLp 2 fun bs => rapidityFourierN hm n (g bs)
          invFun := fun g => WithLp.toLp 2 fun bs => (rapidityFourierN hm n).symm (g bs)
          map_add' := fun g₁ g₂ => by ext bs : 1; exact map_add (rapidityFourierN hm n) (g₁ bs) (g₂ bs)
          map_smul' := fun c g => by ext bs : 1; exact map_smul (rapidityFourierN hm n) c (g bs)
          left_inv := fun g => by ext bs : 1; exact (rapidityFourierN hm n).symm_apply_apply _
          right_inv := fun g => by ext bs : 1; exact (rapidityFourierN hm n).apply_symm_apply _ }
      norm_map' := fun g => by
        rw [PiLp.norm_eq_of_L2, PiLp.norm_eq_of_L2]; congr 1
        exact Finset.sum_congr rfl fun bs _ => by simp [(rapidityFourierN hm n).norm_map] })

/-- Boost intertwining in the `n`-particle rapidity-adapted gauge. -/
lemma diracSlice_gauge_boostN {m : ℝ} (hm : 0 < m) (n : ℕ) (t : ℝ)
    (f : Lp ℂ 2 (prodMeasure (diracModeMeasure m) n)) (bs : Fin n → Bool × Fin 2) :
    diracSliceEquivN m n (diracRapidityGaugeN hm n (diracLpUnitary hm n ⟨boost01SL2C t, 0⟩ f)) bs =
      fockLpUnitary hm n ⟨boost01SL2C t, 0⟩ (diracSliceEquivN m n (diracRapidityGaugeN hm n f) bs) := by
  apply Lp.ext
  have h1 := ae_diracModeN_slice (diracRapidityGaugeN_coeFn hm n (diracLpUnitary hm n ⟨boost01SL2C t, 0⟩ f)) bs
  have h2 (s' : Fin n → Fin 2) : ∀ᵐ q ∂(prodMeasure (onShellMeasure m) n),
      (diracLpUnitary hm n ⟨boost01SL2C t, 0⟩ f) (fun k => ((bs k).1, s' k, q k)) =
      ∑ s'' : Fin n → Fin 2,
        (∏ k : Fin n, wignerSpinHalfMat (bs k).1 (diracWignerRot hm (boost01SL2C t) (q k)) (s' k) (s'' k)) *
          f (fun k => ((bs k).1, s'' k, boostSpatial hm (boost01SL2C t)⁻¹ (q k))) :=
    (ae_diracModeN_slice (diracLpUnitary_coeFn hm n ⟨boost01SL2C t, 0⟩ f) (fun k => ((bs k).1, s' k))).mono fun q hq => by
      have hph : diracFockPhase hm (0 : Momentum) (fun k => ((bs k).1, s' k, q k)) = 1 := by
        simp [diracFockPhase, minkDot_zero_left]
      simpa [diracLpUnitaryRaw, hph] using hq
  have hmp : MeasurePreserving (fun q : Fin n → (Fin 3 → ℝ) => fun k => boostSpatial hm (boost01SL2C t)⁻¹ (q k))
      (prodMeasure (onShellMeasure m) n) (prodMeasure (onShellMeasure m) n) :=
    MeasureTheory.measurePreserving_pi _ _ fun _ => measurePreserving_boostSpatial hm (boost01SL2C t)⁻¹
  have h3 := hmp.quasiMeasurePreserving.ae (ae_diracModeN_slice (diracRapidityGaugeN_coeFn hm n f) bs)
  filter_upwards [diracSliceEquivN_coeFn m n (diracRapidityGaugeN hm n (diracLpUnitary hm n ⟨boost01SL2C t, 0⟩ f)) bs,
    fockLpUnitary_coeFn hm n ⟨boost01SL2C t, 0⟩ (diracSliceEquivN m n (diracRapidityGaugeN hm n f) bs),
    hmp.quasiMeasurePreserving.ae (diracSliceEquivN_coeFn m n (diracRapidityGaugeN hm n f) bs),
    h1, ae_all_iff.mpr h2, h3] with q hL hR1 hR2 hg1 hg2 hg3
  rw [hL, hR1, show fockPhase hm (0 : Momentum) q = 1 by simp [fockPhase, minkDot_zero_left], one_mul]
  change _ = (diracSliceEquivN m n (diracRapidityGaugeN hm n f) bs) (fun k => boostSpatial hm (boost01SL2C t)⁻¹ (q k))
  rw [hR2, hg1, hg3]
  simp_rw [hg2, Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s'' _ => ?_
  rw [← Finset.sum_mul]; congr 1
  simp_rw [← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum fun k t' =>
    wignerSpinHalfMat (bs k).1 (rapidityGaugeRot hm (q k))⁻¹ (bs k).2 t' *
      wignerSpinHalfMat (bs k).1 (diracWignerRot hm (boost01SL2C t) (q k)) t' (s'' k)]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hw : (rapidityGaugeRot hm (q k))⁻¹ * diracWignerRot hm (boost01SL2C t) (q k) =
      (rapidityGaugeRot hm (boostSpatial hm (boost01SL2C t)⁻¹ (q k)))⁻¹ := by
    have h := rapidityGaugeRot_boost hm t (q k)
    calc (rapidityGaugeRot hm (q k))⁻¹ * diracWignerRot hm (boost01SL2C t) (q k)
        = ((rapidityGaugeRot hm (q k))⁻¹ * diracWignerRot hm (boost01SL2C t) (q k) *
            rapidityGaugeRot hm (boostSpatial hm (boost01SL2C t)⁻¹ (q k))) *
            (rapidityGaugeRot hm (boostSpatial hm (boost01SL2C t)⁻¹ (q k)))⁻¹ := by group
      _ = (rapidityGaugeRot hm (boostSpatial hm (boost01SL2C t)⁻¹ (q k)))⁻¹ := by rw [h, one_mul]
  simpa [Matrix.mul_apply] using congr_fun (congr_fun ((wignerSpinHalfMat_mul (bs k).1 _ _).symm.trans (congr_arg (wignerSpinHalfMat (bs k).1) hw)) (bs k).2) (s'' k)

/-- **Boost Spectral Diagonalization on `n`-Particle Dirac Sector:** -/
theorem diracRapidityFourierN_boost {m : ℝ} (hm : 0 < m) (n : ℕ) (t : ℝ)
    (f : Lp ℂ 2 (prodMeasure (diracModeMeasure m) n)) (bs : Fin n → Bool × Fin 2) :
    (diracRapidityFourierN hm n (diracLpUnitary hm n ⟨boost01SL2C t, 0⟩ f) bs : E3N n → ℂ) =ᵐ[volume]
      fun ξ => Complex.exp (((-2 * Real.pi * t * totalRapDual n ξ : ℝ) : ℂ) * I) * diracRapidityFourierN hm n f bs ξ := by
  change (rapidityFourierN hm n (diracSliceEquivN m n (diracRapidityGaugeN hm n (diracLpUnitary hm n ⟨boost01SL2C t, 0⟩ f)) bs) : E3N n → ℂ) =ᵐ[volume] _
  rw [diracSlice_gauge_boostN hm n t f bs]; exact rapidityFourierN_boost hm n t _

theorem diracRapidityFourierN_deltaIt {m : ℝ} (hm : 0 < m) (n : ℕ) (t : ℝ)
    (f : Lp ℂ 2 (prodMeasure (diracModeMeasure m) n)) (bs : Fin n → Bool × Fin 2) :
    (diracRapidityFourierN hm n (diracLpUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ f) bs : E3N n → ℂ) =ᵐ[volume]
      fun ξ => Complex.exp (((4 * Real.pi ^ 2 * t * totalRapDual n ξ : ℝ) : ℂ) * I) * diracRapidityFourierN hm n f bs ξ := by
  filter_upwards [diracRapidityFourierN_boost hm n (-2 * Real.pi * t) f bs] with ξ hξ
  rw [hξ]; congr 2; push_cast; ring

/-- Permutation equivariance in `n`-particle Dirac Fourier–rapidity space. -/
theorem diracRapidityFourierN_perm {m : ℝ} (hm : 0 < m) (n : ℕ) (σ : Equiv.Perm (Fin n))
    (f : Lp ℂ 2 (prodMeasure (diracModeMeasure m) n)) (bs : Fin n → Bool × Fin 2) :
    (diracRapidityFourierN hm n (permComp (diracModeMeasure m) σ f) bs : E3N n → ℂ) =ᵐ[volume]
      fun ξ => diracRapidityFourierN hm n f (bs ∘ σ) (permE3N n σ ξ) := by
  have hslice : diracSliceEquivN m n (diracRapidityGaugeN hm n (permComp (diracModeMeasure m) σ f)) bs =
      permComp (onShellMeasure m) σ (diracSliceEquivN m n (diracRapidityGaugeN hm n f) (bs ∘ σ)) := by
    apply Lp.ext
    let mp := MeasureTheory.measurePreserving_piCongrLeft (fun _ : Fin n => onShellMeasure m) σ.symm
    have hmp_apply (q : Fin n → (Fin 3 → ℝ)) :
        MeasurableEquiv.piCongrLeft (fun _ : Fin n => Fin 3 → ℝ) σ.symm q = q ∘ σ :=
      funext fun k => by
        change Equiv.piCongrLeft (fun _ : Fin n => Fin 3 → ℝ) σ.symm q k = q (σ k)
        have h := Equiv.piCongrLeft_apply_apply (fun _ : Fin n => Fin 3 → ℝ) σ.symm q (σ k)
        simpa using h
    have h1 := ae_diracModeN_slice (diracRapidityGaugeN_coeFn hm n (permComp (diracModeMeasure m) σ f)) bs
    have h2 (s' : Fin n → Fin 2) := ae_diracModeN_slice (permComp_coeFn (diracModeMeasure m) σ f) (fun k => ((bs k).1, s' k))
    have h3 := mp.quasiMeasurePreserving.ae (ae_diracModeN_slice (diracRapidityGaugeN_coeFn hm n f) (bs ∘ σ))
    filter_upwards [diracSliceEquivN_coeFn m n (diracRapidityGaugeN hm n (permComp (diracModeMeasure m) σ f)) bs,
      permComp_coeFn (onShellMeasure m) σ (diracSliceEquivN m n (diracRapidityGaugeN hm n f) (bs ∘ σ)),
      mp.quasiMeasurePreserving.ae (diracSliceEquivN_coeFn m n (diracRapidityGaugeN hm n f) (bs ∘ σ)),
      h1, ae_all_iff.mpr h2, h3] with q hL hRp hRd hg1 hg2 hg3
    rw [hmp_apply] at hRd hg3
    rw [hL, hRp, hRd, hg1, hg3]
    let e : (Fin n → Fin 2) ≃ (Fin n → Fin 2) :=
      { toFun := fun s' k => s' (σ⁻¹ k), invFun := fun s' k => s' (σ k),
        left_inv := fun s' => funext fun k => by simp, right_inv := fun s' => funext fun k => by simp }
    rw [← Equiv.sum_comp e]; refine Finset.sum_congr rfl fun s' _ => ?_
    rw [hg2 (e s')]
    refine congr_arg₂ (· * ·) ?_ (congr_arg f (funext fun k => by simp [e]))
    rw [← Equiv.prod_comp σ]
    exact Finset.prod_congr rfl fun k _ => by simp [e]
  change (rapidityFourierN hm n (diracSliceEquivN m n (diracRapidityGaugeN hm n (permComp (diracModeMeasure m) σ f)) bs) : E3N n → ℂ) =ᵐ[volume] _
  rw [hslice]; exact rapidityFourierN_perm hm n σ _

/-- **Wedge Conjugation in `n`-Particle Dirac Fourier–Rapidity Space:** -/
theorem diracRapidityFourierN_wedgeConj {m : ℝ} (hm : 0 < m) (n : ℕ)
    (f : SectorLp (diracModeMeasure m) false n) (bs : Fin n → Bool × Fin 2) :
    (diracRapidityFourierN hm n (diracSectorWedgeConj hm n f).1 bs : E3N n → ℂ) =ᵐ[volume]
      fun ξ => diracKleinTwistPhase n *
        star (diracRapidityFourierN hm n f.1 (fun k => (!(bs k).1, (bs k).2 + 1)) (flipCoord0N n ξ)) := by
  have hslice : diracSliceEquivN m n (diracRapidityGaugeN hm n (diracSectorWedgeConj hm n f).1) bs =
      diracKleinTwistPhase n • lpConj (prodMeasure (onShellMeasure m) n)
        (fockLpUnitary hm n ⟨rotX1PiSL2C, 0⟩
          (diracSliceEquivN m n (diracRapidityGaugeN hm n f.1) (fun k => (!(bs k).1, (bs k).2 + 1)))) := by
    apply Lp.ext
    have hJ_ae : ∀ᵐ x ∂(prodMeasure (diracModeMeasure m) n), (diracSectorWedgeConj hm n f).1 x =
        diracKleinTwistPhase n * ((∏ k : Fin n, diracModeCPTPhase I (x k).1) *
          star ((diracLpUnitary hm n ⟨rotX1PiSL2C, 0⟩ f.1) (diracModeFlipPi x))) := by
      filter_upwards [Lp.coeFn_smul (diracKleinTwistPhase n)
          (diracLpCPTFamily m n I Complex.norm_I (diracLpUnitary hm n ⟨rotX1PiSL2C, 0⟩ f.1)),
        diracLpCPTFamily_coeFn m n I Complex.norm_I (diracLpUnitary hm n ⟨rotX1PiSL2C, 0⟩ f.1)] with x h1 h2
      change (diracKleinTwistPhase n • diracLpCPTFamily m n I Complex.norm_I (diracLpUnitary hm n ⟨rotX1PiSL2C, 0⟩ f.1)) x = _
      rw [h1, Pi.smul_apply, smul_eq_mul, h2]; rfl
    have hmp : MeasurePreserving (fun q : Fin n → (Fin 3 → ℝ) => fun k => boostSpatial hm rotX1PiSL2C⁻¹ (q k))
        (prodMeasure (onShellMeasure m) n) (prodMeasure (onShellMeasure m) n) :=
      MeasureTheory.measurePreserving_pi _ _ fun _ => measurePreserving_boostSpatial hm rotX1PiSL2C⁻¹
    have h1 := ae_diracModeN_slice (diracRapidityGaugeN_coeFn hm n (diracSectorWedgeConj hm n f).1) bs
    have h2 (s' : Fin n → Fin 2) := ae_diracModeN_slice hJ_ae (fun k => ((bs k).1, s' k))
    have h3 (s' : Fin n → Fin 2) : ∀ᵐ q ∂(prodMeasure (onShellMeasure m) n),
        (diracLpUnitary hm n ⟨rotX1PiSL2C, 0⟩ f.1) (fun k => (!(bs k).1, s' k, q k)) =
        ∑ s'' : Fin n → Fin 2,
          (∏ k : Fin n, wignerSpinHalfMat (!(bs k).1) (diracWignerRot hm rotX1PiSL2C (q k)) (s' k) (s'' k)) *
            f.1 (fun k => (!(bs k).1, s'' k, boostSpatial hm rotX1PiSL2C⁻¹ (q k))) :=
      (ae_diracModeN_slice (diracLpUnitary_coeFn hm n ⟨rotX1PiSL2C, 0⟩ f.1) (fun k => (!(bs k).1, s' k))).mono fun q hq => by
        have hph : diracFockPhase hm (0 : Momentum) (fun k => (!(bs k).1, s' k, q k)) = 1 := by
          simp [diracFockPhase, minkDot_zero_left]
        simpa [diracLpUnitaryRaw, hph] using hq
    have h4 := hmp.quasiMeasurePreserving.ae (ae_diracModeN_slice (diracRapidityGaugeN_coeFn hm n f.1) (fun k => (!(bs k).1, (bs k).2 + 1)))
    let rhs_base := lpConj (prodMeasure (onShellMeasure m) n)
      (fockLpUnitary hm n ⟨rotX1PiSL2C, 0⟩
        (diracSliceEquivN m n (diracRapidityGaugeN hm n f.1) (fun k => (!(bs k).1, (bs k).2 + 1))))
    filter_upwards [diracSliceEquivN_coeFn m n (diracRapidityGaugeN hm n (diracSectorWedgeConj hm n f).1) bs,
      Lp.coeFn_smul (diracKleinTwistPhase n) rhs_base,
      lpConj_coeFn (prodMeasure (onShellMeasure m) n)
        (fockLpUnitary hm n ⟨rotX1PiSL2C, 0⟩
          (diracSliceEquivN m n (diracRapidityGaugeN hm n f.1) (fun k => (!(bs k).1, (bs k).2 + 1)))),
      fockLpUnitary_coeFn hm n ⟨rotX1PiSL2C, 0⟩
        (diracSliceEquivN m n (diracRapidityGaugeN hm n f.1) (fun k => (!(bs k).1, (bs k).2 + 1))),
      hmp.quasiMeasurePreserving.ae (diracSliceEquivN_coeFn m n (diracRapidityGaugeN hm n f.1) (fun k => (!(bs k).1, (bs k).2 + 1))),
      h1, ae_all_iff.mpr h2, ae_all_iff.mpr h3, h4] with q hL hRsm hRc hRf hRd hg1 hg2 hg3 hg4
    rw [hL, hRsm, Pi.smul_apply, smul_eq_mul, hRc, hRf,
      show fockPhase hm (0 : Momentum) q = 1 by simp [fockPhase, minkDot_zero_left], one_mul]
    change _ = diracKleinTwistPhase n *
      star ((diracSliceEquivN m n (diracRapidityGaugeN hm n f.1) (fun k => (!(bs k).1, (bs k).2 + 1)))
        (fun k => boostSpatial hm rotX1PiSL2C⁻¹ (q k)))
    rw [hRd, hg1, hg4]
    have hsum_eq : (∑ s' : Fin n → Fin 2,
          (∏ k, wignerSpinHalfMat (bs k).1 (rapidityGaugeRot hm (q k))⁻¹ (bs k).2 (s' k)) *
            (diracSectorWedgeConj hm n f).1 (fun k => ((bs k).1, s' k, q k))) =
        ∑ s' : Fin n → Fin 2,
          (∏ k, wignerSpinHalfMat (bs k).1 (rapidityGaugeRot hm (q k))⁻¹ (bs k).2 (s' k)) *
            (diracKleinTwistPhase n * ((∏ k, diracModeCPTPhase I (bs k).1) *
              ∑ s'' : Fin n → Fin 2, (∏ k, wignerSpinHalfMat (bs k).1 (diracWignerRot hm rotX1PiSL2C (q k)) (s' k) (s'' k)) *
                star (f.1 (fun k => (!(bs k).1, s'' k, boostSpatial hm rotX1PiSL2C⁻¹ (q k)))))) := by
      refine Finset.sum_congr rfl fun s' _ => ?_
      rw [hg2 s']; congr 3
      have hflip : diracModeFlipPi (fun k => ((bs k).1, s' k, q k)) = fun k => (!(bs k).1, s' k, q k) := rfl
      rw [hflip, hg3 s', star_sum]
      refine Finset.sum_congr rfl fun s'' _ => ?_
      rw [star_mul', star_prod]
      congr 1; refine Finset.prod_congr rfl fun k _ => star_wignerSpinHalfMat_not _ _ _ _
    rw [hsum_eq, star_sum, Finset.mul_sum]
    have hstep (s' : Fin n → Fin 2) :
        (∏ k, wignerSpinHalfMat (bs k).1 (rapidityGaugeRot hm (q k))⁻¹ (bs k).2 (s' k)) *
          (diracKleinTwistPhase n * ((∏ k, diracModeCPTPhase I (bs k).1) *
            ∑ s'' : Fin n → Fin 2, (∏ k, wignerSpinHalfMat (bs k).1 (diracWignerRot hm rotX1PiSL2C (q k)) (s' k) (s'' k)) *
              star (f.1 (fun k => (!(bs k).1, s'' k, boostSpatial hm rotX1PiSL2C⁻¹ (q k)))))) =
        ∑ s'' : Fin n → Fin 2, diracKleinTwistPhase n *
          ((∏ k, diracModeCPTPhase I (bs k).1 *
              (wignerSpinHalfMat (bs k).1 (rapidityGaugeRot hm (q k))⁻¹ (bs k).2 (s' k) *
               wignerSpinHalfMat (bs k).1 (diracWignerRot hm rotX1PiSL2C (q k)) (s' k) (s'' k))) *
            star (f.1 (fun k => (!(bs k).1, s'' k, boostSpatial hm rotX1PiSL2C⁻¹ (q k))))) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun s'' _ => ?_
      have hpr : (∏ k, diracModeCPTPhase I (bs k).1 *
            (wignerSpinHalfMat (bs k).1 (rapidityGaugeRot hm (q k))⁻¹ (bs k).2 (s' k) *
             wignerSpinHalfMat (bs k).1 (diracWignerRot hm rotX1PiSL2C (q k)) (s' k) (s'' k))) =
          (∏ k, diracModeCPTPhase I (bs k).1) *
            ((∏ k, wignerSpinHalfMat (bs k).1 (rapidityGaugeRot hm (q k))⁻¹ (bs k).2 (s' k)) *
             (∏ k, wignerSpinHalfMat (bs k).1 (diracWignerRot hm rotX1PiSL2C (q k)) (s' k) (s'' k))) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      rw [hpr]; ring
    simp_rw [hstep]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun s'' _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul, star_mul', star_prod]; congr 1; congr 1
    rw [← Fintype.prod_sum fun k t => diracModeCPTPhase I (bs k).1 *
      (wignerSpinHalfMat (bs k).1 (rapidityGaugeRot hm (q k))⁻¹ (bs k).2 t *
        wignerSpinHalfMat (bs k).1 (diracWignerRot hm rotX1PiSL2C (q k)) t (s'' k))]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [← Finset.mul_sum]
    have hmul : (∑ t : Fin 2, wignerSpinHalfMat (bs k).1 (rapidityGaugeRot hm (q k))⁻¹ (bs k).2 t *
        wignerSpinHalfMat (bs k).1 (diracWignerRot hm rotX1PiSL2C (q k)) t (s'' k)) =
        wignerSpinHalfMat (bs k).1 ((rapidityGaugeRot hm (q k))⁻¹ * diracWignerRot hm rotX1PiSL2C (q k)) (bs k).2 (s'' k) := by
      simpa [Matrix.mul_apply] using (congr_fun (congr_fun (wignerSpinHalfMat_mul (bs k).1 _ _) (bs k).2) (s'' k)).symm
    have hrot : (rapidityGaugeRot hm (q k))⁻¹ * diracWignerRot hm rotX1PiSL2C (q k) =
        rotX1PiSU2 * (rapidityGaugeRot hm (boostSpatial hm rotX1PiSL2C⁻¹ (q k)))⁻¹ := by
      have h := rapidityGaugeRot_rotX1Pi hm (q k)
      calc (rapidityGaugeRot hm (q k))⁻¹ * diracWignerRot hm rotX1PiSL2C (q k)
          = ((rapidityGaugeRot hm (q k))⁻¹ * diracWignerRot hm rotX1PiSL2C (q k) *
              rapidityGaugeRot hm (boostSpatial hm rotX1PiSL2C⁻¹ (q k))) *
              (rapidityGaugeRot hm (boostSpatial hm rotX1PiSL2C⁻¹ (q k)))⁻¹ := by group
        _ = rotX1PiSU2 * (rapidityGaugeRot hm (boostSpatial hm rotX1PiSL2C⁻¹ (q k)))⁻¹ := by rw [h]
    rw [hmul, hrot, wignerSpinHalfMat_mul, Matrix.mul_apply, Fin.sum_univ_two, mul_add]
    have hent (t : Fin 2) : diracModeCPTPhase I (bs k).1 * wignerSpinHalfMat (bs k).1 rotX1PiSU2 (bs k).2 t =
        if t = (bs k).2 + 1 then 1 else 0 := by
      generalize (bs k).1 = b; generalize (bs k).2 = s
      cases b <;> fin_cases s <;> fin_cases t <;>
        simp [diracModeCPTPhase, wignerSpinHalfMat, rotX1PiSU2, rotX1PiSL2C]
    rw [← mul_assoc, ← mul_assoc, hent 0, hent 1]
    generalize (bs k).2 = hsk; fin_cases hsk <;> simp [star_wignerSpinHalfMat_not]
  change (rapidityFourierN hm n (diracSliceEquivN m n (diracRapidityGaugeN hm n (diracSectorWedgeConj hm n f).1) bs) : E3N n → ℂ) =ᵐ[volume] _
  rw [hslice, map_smul]
  filter_upwards [Lp.coeFn_smul (diracKleinTwistPhase n)
      (rapidityFourierN hm n (lpConj (prodMeasure (onShellMeasure m) n)
        (fockLpUnitary hm n ⟨rotX1PiSL2C, 0⟩
          (diracSliceEquivN m n (diracRapidityGaugeN hm n f.1) (fun k => (!(bs k).1, (bs k).2 + 1)))))),
    rapidityFourierN_wedgeConj hm n
      (diracSliceEquivN m n (diracRapidityGaugeN hm n f.1) (fun k => (!(bs k).1, (bs k).2 + 1)))] with ξ h1 h2
  rw [h1, Pi.smul_apply, smul_eq_mul, h2]; rfl

/-- **Fermionic Creation Operator in `n`-Particle Dirac Fourier–Rapidity Space:** -/
theorem diracRapidityFourierN_createSector {m : ℝ} (hm : 0 < m) {n : ℕ}
    (ψ : Lp ℂ 2 (diracModeMeasure m)) (f : SectorLp (diracModeMeasure m) false n)
    (bs : Fin (n + 1) → Bool × Fin 2) :
    diracRapidityFourierN hm (n + 1) (createSector (diracModeMeasure m) false ψ f).1 bs =
      (((Real.sqrt (n + 1) : ℝ)⁻¹ : ℝ) : ℂ) •
        ∑ k : Fin (n + 1), ((-1 : ℂ) ^ (k : ℕ)) •
          tensorE3N k (diracRapidityFourier1 hm ψ (bs k)) (diracRapidityFourierN hm n f.1 (bs ∘ k.succAbove)) := by
  have hrap : rapidityLpEquivN hm (n + 1)
      (diracSliceEquivN m (n + 1) (diracRapidityGaugeN hm (n + 1) (createSector (diracModeMeasure m) false ψ f).1) bs) =
      (((Real.sqrt (n + 1) : ℝ)⁻¹ : ℝ) : ℂ) •
        ∑ k : Fin (n + 1), ((-1 : ℂ) ^ (k : ℕ)) •
          tensorE3N k (rapidityLpEquiv hm (diracSliceEquiv m (diracRapidityGauge hm ψ) (bs k)))
            (rapidityLpEquivN hm n (diracSliceEquivN m n (diracRapidityGaugeN hm n f.1) (bs ∘ k.succAbove))) := by
    apply Lp.ext
    have hfin : ∀ s : Finset (Fin (n + 1)),
        (((∑ k ∈ s, ((-1 : ℂ) ^ (k : ℕ)) •
          tensorE3N k (rapidityLpEquiv hm (diracSliceEquiv m (diracRapidityGauge hm ψ) (bs k)))
            (rapidityLpEquivN hm n (diracSliceEquivN m n (diracRapidityGaugeN hm n f.1) (bs ∘ k.succAbove))) :
          Lp ℂ 2 (volume : Measure (E3N (n + 1)))) : E3N (n + 1) → ℂ)) =ᵐ[volume]
          fun v => ∑ k ∈ s, ((-1 : ℂ) ^ (k : ℕ)) *
            (rapidityLpEquiv hm (diracSliceEquiv m (diracRapidityGauge hm ψ) (bs k)) (evalE3N k v) *
              rapidityLpEquivN hm n (diracSliceEquivN m n (diracRapidityGaugeN hm n f.1) (bs ∘ k.succAbove)) (succAboveE3N k v)) := fun s => by
      induction s using Finset.induction_on with
      | empty => filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (E3N (n + 1)))] with v _; simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add
            (((-1 : ℂ) ^ (a : ℕ)) •
              tensorE3N a (rapidityLpEquiv hm (diracSliceEquiv m (diracRapidityGauge hm ψ) (bs a)))
                (rapidityLpEquivN hm n (diracSliceEquivN m n (diracRapidityGaugeN hm n f.1) (bs ∘ a.succAbove))))
            (∑ k ∈ s, ((-1 : ℂ) ^ (k : ℕ)) •
              tensorE3N k (rapidityLpEquiv hm (diracSliceEquiv m (diracRapidityGauge hm ψ) (bs k)))
                (rapidityLpEquivN hm n (diracSliceEquivN m n (diracRapidityGaugeN hm n f.1) (bs ∘ k.succAbove)))),
          Lp.coeFn_smul ((-1 : ℂ) ^ (a : ℕ))
            (tensorE3N a (rapidityLpEquiv hm (diracSliceEquiv m (diracRapidityGauge hm ψ) (bs a)))
              (rapidityLpEquivN hm n (diracSliceEquivN m n (diracRapidityGaugeN hm n f.1) (bs ∘ a.succAbove)))),
          tensorE3N_coeFn a _ _, ih] with v hadd hsm ht hs1
        rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, ht, hs1, Finset.sum_insert ha]
    have hcr_ae : (createSector (diracModeMeasure m) false ψ f).1 =ᵐ[prodMeasure (diracModeMeasure m) (n + 1)]
        createRaw (diracModeMeasure m) false ψ f.1 := by
      dsimp only [createSector, LinearMap.coe_mk, AddHom.coe_mk]; exact MemLp.coeFn_toLp _
    have hqmp := (measurePreserving_rapidityToMomN hm (n + 1)).quasiMeasurePreserving
    have hgauge_cr : ∀ᵐ v ∂(volume : Measure (E3N (n + 1))),
        (diracRapidityGaugeN hm (n + 1) (createSector (diracModeMeasure m) false ψ f).1)
          (fun j => ((bs j).1, (bs j).2, rapidityToMomN m (n + 1) v j)) =
        (((Real.sqrt (n + 1) : ℝ)⁻¹ : ℝ) : ℂ) * ∑ k : Fin (n + 1), ((-1 : ℂ) ^ (k : ℕ)) *
          ((diracRapidityGauge hm ψ) ((bs k).1, (bs k).2, rapidityToMom m (evalE3N k v)) *
            (diracRapidityGaugeN hm n f.1) (fun j => ((bs (k.succAbove j)).1, (bs (k.succAbove j)).2, rapidityToMomN m n (succAboveE3N k v) j))) := by
      have hc1 := ae_of_smul_measure (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1))
        (hqmp.ae (ae_diracModeN_slice (diracRapidityGaugeN_coeFn hm (n + 1) (createSector (diracModeMeasure m) false ψ f).1) bs))
      have hc2 (s' : Fin (n + 1) → Fin 2) := ae_of_smul_measure (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1))
        (hqmp.ae (ae_diracModeN_slice hcr_ae (fun j => ((bs j).1, s' j))))
      have hc3 (k : Fin (n + 1)) :=
        ((Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).comp
          (measurePreserving_splitE3N k).quasiMeasurePreserving).ae
            (ae_of_smul_measure (by norm_num : (0 : ℝ) < 1 / 2)
              ((measurePreserving_rapidityToMom hm).quasiMeasurePreserving.ae
                (ae_diracMode_slice (diracRapidityGauge_coeFn hm ψ) (bs k).1 (bs k).2)))
      have hc4 (k : Fin (n + 1)) :=
        ((Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).comp
          (measurePreserving_splitE3N k).quasiMeasurePreserving).ae
            (ae_of_smul_measure (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n)
              ((measurePreserving_rapidityToMomN hm n).quasiMeasurePreserving.ae
                (ae_diracModeN_slice (diracRapidityGaugeN_coeFn hm n f.1) (bs ∘ k.succAbove))))
      filter_upwards [hc1, ae_all_iff.mpr hc2, ae_all_iff.mpr hc3, ae_all_iff.mpr hc4] with v h1 h2 h3 h4
      rw [h1]; simp_rw [h2]; unfold createRaw; simp only [statSign, Bool.false_eq_true, ↓reduceIte]
      simp_rw [Finset.mul_sum, ← mul_assoc]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h3' : (diracRapidityGauge hm ψ) ((bs k).1, (bs k).2, rapidityToMom m (evalE3N k v)) =
          ∑ s' : Fin 2, wignerSpinHalfMat (bs k).1 (rapidityGaugeRot hm (rapidityToMom m (evalE3N k v)))⁻¹ (bs k).2 s' *
            ψ ((bs k).1, s', rapidityToMom m (evalE3N k v)) := h3 k
      have h4' : (diracRapidityGaugeN hm n f.1) (fun j => ((bs (k.succAbove j)).1, (bs (k.succAbove j)).2, rapidityToMomN m n (succAboveE3N k v) j)) =
          ∑ sRest : Fin n → Fin 2,
            (∏ j : Fin n, wignerSpinHalfMat (bs (k.succAbove j)).1
              (rapidityGaugeRot hm (rapidityToMomN m n (succAboveE3N k v) j))⁻¹ (bs (k.succAbove j)).2 (sRest j)) *
            f.1 (fun j => ((bs (k.succAbove j)).1, sRest j, rapidityToMomN m n (succAboveE3N k v) j)) := h4 k
      rw [h3', h4']
      have hR_exp : (((Real.sqrt (n + 1) : ℝ)⁻¹ : ℝ) : ℂ) * ((-1 : ℂ) ^ (k : ℕ)) *
          (∑ s' : Fin 2, wignerSpinHalfMat (bs k).1 (rapidityGaugeRot hm (rapidityToMom m (evalE3N k v)))⁻¹ (bs k).2 s' *
              ψ ((bs k).1, s', rapidityToMom m (evalE3N k v))) *
           (∑ sRest : Fin n → Fin 2,
              (∏ j : Fin n, wignerSpinHalfMat (bs (k.succAbove j)).1
                (rapidityGaugeRot hm (rapidityToMomN m n (succAboveE3N k v) j))⁻¹ (bs (k.succAbove j)).2 (sRest j)) *
              f.1 (fun j => ((bs (k.succAbove j)).1, sRest j, rapidityToMomN m n (succAboveE3N k v) j))) =
          ∑ s0 : Fin 2, ∑ sRest : Fin n → Fin 2,
            (((Real.sqrt (n + 1) : ℝ)⁻¹ : ℝ) : ℂ) * ((-1 : ℂ) ^ (k : ℕ)) *
              (wignerSpinHalfMat (bs k).1 (rapidityGaugeRot hm (rapidityToMom m (evalE3N k v)))⁻¹ (bs k).2 s0 *
                ψ ((bs k).1, s0, rapidityToMom m (evalE3N k v))) *
              ((∏ j : Fin n, wignerSpinHalfMat (bs (k.succAbove j)).1
                (rapidityGaugeRot hm (rapidityToMomN m n (succAboveE3N k v) j))⁻¹ (bs (k.succAbove j)).2 (sRest j)) *
                f.1 (fun j => ((bs (k.succAbove j)).1, sRest j, rapidityToMomN m n (succAboveE3N k v) j))) := by
        have h1' : (((Real.sqrt (n + 1) : ℝ)⁻¹ : ℝ) : ℂ) * ((-1 : ℂ) ^ (k : ℕ)) *
            (∑ s' : Fin 2, wignerSpinHalfMat (bs k).1 (rapidityGaugeRot hm (rapidityToMom m (evalE3N k v)))⁻¹ (bs k).2 s' *
              ψ ((bs k).1, s', rapidityToMom m (evalE3N k v))) =
            ∑ s0 : Fin 2, (((Real.sqrt (n + 1) : ℝ)⁻¹ : ℝ) : ℂ) * ((-1 : ℂ) ^ (k : ℕ)) *
              (wignerSpinHalfMat (bs k).1 (rapidityGaugeRot hm (rapidityToMom m (evalE3N k v)))⁻¹ (bs k).2 s0 *
                ψ ((bs k).1, s0, rapidityToMom m (evalE3N k v))) := Finset.mul_sum _ _ _
        rw [h1', Finset.sum_mul]
        exact Finset.sum_congr rfl fun s0 _ => Finset.mul_sum _ _ _
      rw [hR_exp]
      let e : Fin 2 × (Fin n → Fin 2) ≃ (Fin (n + 1) → Fin 2) :=
        { toFun := fun p => k.insertNth (α := fun _ : Fin (n + 1) => Fin 2) p.1 p.2
          invFun := fun s' => (s' k, s' ∘ k.succAbove)
          left_inv := fun ⟨a, g⟩ => Prod.ext
            (Fin.insertNth_apply_same (α := fun _ : Fin (n + 1) => Fin 2) k a g)
            (funext fun j => Fin.insertNth_apply_succAbove (α := fun _ : Fin (n + 1) => Fin 2) k a g j)
          right_inv := fun s' => Fin.insertNth_self_removeNth (α := fun _ : Fin (n + 1) => Fin 2) k s' }
      rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun s0 _ => Finset.sum_congr rfl fun sRest _ => ?_
      have hek : e (s0, sRest) k = s0 := Fin.insertNth_apply_same (α := fun _ : Fin (n + 1) => Fin 2) k s0 sRest
      have hes (j : Fin n) : e (s0, sRest) (k.succAbove j) = sRest j :=
        Fin.insertNth_apply_succAbove (α := fun _ : Fin (n + 1) => Fin 2) k s0 sRest j
      have hprod : (∏ j : Fin (n + 1), wignerSpinHalfMat (bs j).1 (rapidityGaugeRot hm (rapidityToMomN m (n + 1) v j))⁻¹ (bs j).2 (e (s0, sRest) j)) =
          wignerSpinHalfMat (bs k).1 (rapidityGaugeRot hm (rapidityToMom m (evalE3N k v)))⁻¹ (bs k).2 s0 *
            ∏ j : Fin n, wignerSpinHalfMat (bs (k.succAbove j)).1 (rapidityGaugeRot hm (rapidityToMomN m n (succAboveE3N k v) j))⁻¹
              (bs (k.succAbove j)).2 (sRest j) := by
        rw [Fin.prod_univ_succAbove _ k, hek]
        refine congr_arg₂ (· * ·) rfl (Finset.prod_congr rfl fun j _ => by rw [hes j]; rfl)
      have hfarg : (fun j : Fin n => ((bs (k.succAbove j)).1, e (s0, sRest) (k.succAbove j), rapidityToMomN m (n + 1) v (k.succAbove j))) =
          fun j => ((bs (k.succAbove j)).1, sRest j, rapidityToMomN m n (succAboveE3N k v) j) :=
        funext fun j => by rw [hes j]; rfl
      have hψarg : ((bs k).1, e (s0, sRest) k, rapidityToMomN m (n + 1) v k) =
          ((bs k).1, s0, rapidityToMom m (evalE3N k v)) := by rw [hek]; rfl
      have hcast : ((Real.sqrt ((n : ℝ) + 1) : ℂ))⁻¹ = (((Real.sqrt ((n : ℝ) + 1))⁻¹ : ℝ) : ℂ) := by push_cast; rfl
      rw [hprod, hψarg, hcast]; change _ * f.1 (fun j => ((bs (k.succAbove j)).1, e (s0, sRest) (k.succAbove j), rapidityToMomN m (n + 1) v (k.succAbove j))) = _
      rw [hfarg]; ring
    filter_upwards [rapidityLpEquivN_coeFn hm (n + 1)
        (diracSliceEquivN m (n + 1) (diracRapidityGaugeN hm (n + 1) (createSector (diracModeMeasure m) false ψ f).1) bs),
      Lp.coeFn_smul (((Real.sqrt (n + 1) : ℝ)⁻¹ : ℝ) : ℂ)
        (∑ k : Fin (n + 1), ((-1 : ℂ) ^ (k : ℕ)) •
          tensorE3N k (rapidityLpEquiv hm (diracSliceEquiv m (diracRapidityGauge hm ψ) (bs k)))
            (rapidityLpEquivN hm n (diracSliceEquivN m n (diracRapidityGaugeN hm n f.1) (bs ∘ k.succAbove)))),
      hfin Finset.univ,
      ae_of_smul_measure (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1))
        (hqmp.ae (diracSliceEquivN_coeFn m (n + 1) (diracRapidityGaugeN hm (n + 1) (createSector (diracModeMeasure m) false ψ f).1) bs)),
      hgauge_cr,
      ae_all_iff.mpr fun k : Fin (n + 1) => ((Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).comp
        (measurePreserving_splitE3N k).quasiMeasurePreserving).ae
          (rapidityLpEquiv_coeFn hm (diracSliceEquiv m (diracRapidityGauge hm ψ) (bs k))),
      ae_all_iff.mpr fun k : Fin (n + 1) => ((Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).comp
        (measurePreserving_splitE3N k).quasiMeasurePreserving).ae
          (ae_of_smul_measure (by norm_num : (0 : ℝ) < 1 / 2)
            ((measurePreserving_rapidityToMom hm).quasiMeasurePreserving.ae
              (diracSliceEquiv_coeFn m (diracRapidityGauge hm ψ) (bs k).1 (bs k).2))),
      ae_all_iff.mpr fun k : Fin (n + 1) => ((Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).comp
        (measurePreserving_splitE3N k).quasiMeasurePreserving).ae
          (rapidityLpEquivN_coeFn hm n (diracSliceEquivN m n (diracRapidityGaugeN hm n f.1) (bs ∘ k.succAbove))),
      ae_all_iff.mpr fun k : Fin (n + 1) => ((Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).comp
        (measurePreserving_splitE3N k).quasiMeasurePreserving).ae
          (ae_of_smul_measure (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n)
            ((measurePreserving_rapidityToMomN hm n).quasiMeasurePreserving.ae
              (diracSliceEquivN_coeFn m n (diracRapidityGaugeN hm n f.1) (bs ∘ k.succAbove))))] with
      v h1 hsm hsum hsl hgc hψr hψs hfr hfs
    rw [h1, hsl, hgc, hsm, Pi.smul_apply, smul_eq_mul, hsum, mul_left_comm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hψr' : rapidityLpEquiv hm (diracSliceEquiv m (diracRapidityGauge hm ψ) (bs k)) (evalE3N k v) =
        (Real.sqrt (1 / 2) : ℂ) * (diracSliceEquiv m (diracRapidityGauge hm ψ) (bs k)) (rapidityToMom m (evalE3N k v)) := hψr k
    have hψs' : (diracSliceEquiv m (diracRapidityGauge hm ψ) (bs k)) (rapidityToMom m (evalE3N k v)) =
        (diracRapidityGauge hm ψ) ((bs k).1, (bs k).2, rapidityToMom m (evalE3N k v)) := hψs k
    have hfr' : rapidityLpEquivN hm n (diracSliceEquivN m n (diracRapidityGaugeN hm n f.1) (bs ∘ k.succAbove)) (succAboveE3N k v) =
        (Real.sqrt ((1 / 2) ^ n) : ℂ) * (diracSliceEquivN m n (diracRapidityGaugeN hm n f.1) (bs ∘ k.succAbove))
          (rapidityToMomN m n (succAboveE3N k v)) := hfr k
    have hfs' : (diracSliceEquivN m n (diracRapidityGaugeN hm n f.1) (bs ∘ k.succAbove)) (rapidityToMomN m n (succAboveE3N k v)) =
        (diracRapidityGaugeN hm n f.1) (fun j => ((bs (k.succAbove j)).1, (bs (k.succAbove j)).2, rapidityToMomN m n (succAboveE3N k v) j)) := hfs k
    rw [hψr', hψs', hfr', hfs']
    have hsqrt : Real.sqrt ((1 / 2 : ℝ) ^ (n + 1)) = Real.sqrt (1 / 2) * Real.sqrt ((1 / 2 : ℝ) ^ n) := by
      rw [pow_succ', Real.sqrt_mul (by norm_num)]
    rw [hsqrt]; push_cast; ring
  let F := Lp.fourierTransformₗᵢ (E := E3N (n + 1)) ℂ
  have hF1 : F (rapidityLpEquivN hm (n + 1)
      (diracSliceEquivN m (n + 1) (diracRapidityGaugeN hm (n + 1) (createSector (diracModeMeasure m) false ψ f).1) bs)) =
      (((Real.sqrt (n + 1) : ℝ)⁻¹ : ℝ) : ℂ) •
        F (∑ k : Fin (n + 1), ((-1 : ℂ) ^ (k : ℕ)) •
          tensorE3N k (rapidityLpEquiv hm (diracSliceEquiv m (diracRapidityGauge hm ψ) (bs k)))
            (rapidityLpEquivN hm n (diracSliceEquivN m n (diracRapidityGaugeN hm n f.1) (bs ∘ k.succAbove)))) :=
    (congr_arg F hrap).trans (F.map_smul _ _)
  have hF2 : F (∑ k : Fin (n + 1), ((-1 : ℂ) ^ (k : ℕ)) •
        tensorE3N k (rapidityLpEquiv hm (diracSliceEquiv m (diracRapidityGauge hm ψ) (bs k)))
          (rapidityLpEquivN hm n (diracSliceEquivN m n (diracRapidityGaugeN hm n f.1) (bs ∘ k.succAbove)))) =
      ∑ k : Fin (n + 1), ((-1 : ℂ) ^ (k : ℕ)) •
        tensorE3N k (diracRapidityFourier1 hm ψ (bs k)) (diracRapidityFourierN hm n f.1 (bs ∘ k.succAbove)) := by
    refine (map_sum F.toLinearMap _ _).trans (Finset.sum_congr rfl fun k _ => ?_)
    exact (F.map_smul _ _).trans (congr_arg (((-1 : ℂ) ^ (k : ℕ)) • ·) (lp_fourier_tensorE3N k _ _))
  exact hF1.trans (congr_arg ((((Real.sqrt (n + 1) : ℝ)⁻¹ : ℝ) : ℂ) • ·) hF2)

end
end SymmetryPhysics.Spacetime.Wightman.DiracBisognanoWichmann4D
