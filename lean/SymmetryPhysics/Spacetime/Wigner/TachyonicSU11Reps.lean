/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.TachyonicSU11Geometry

/-!
# Analytic Continuous Principal Series `P_s^ε` of `SU(1, 1) ≅ SL(2, ℝ)`

Constructs the continuous principal-series unitary representations `su11PrincipalRep s ε`
(`s : ℝ`, `ε = false` even / integer weights, `ε = true` odd / half-integer weights) of
`SU(1, 1)` on `SU11CircleL2 = L²(S¹, haarAddCircle)` with exact unitarity, `U(1)` rotation
weight spectrum on the Fourier characters `e_n(θ) = e^{i n θ}`, and full strong continuity
on `SU(1, 1)`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open Matrix MeasureTheory
open Complex hiding eta
open scoped Matrix InnerProductSpace ENNReal Topology Real
noncomputable section

/-- Principal-series multiplier `|w|^{-1 - 2 i s} (w̄ / |w|)^ε` on `ℂ \ {0}` (`ε = false` even,
`ε = true` odd; at `s = 0, ε = true` this equals `w⁻¹`, holomorphic on the closed unit disk). -/
def su11PSChar (s : ℝ) (ε : Bool) (w : ℂ) : ℂ :=
  if w = 0 then 0 else
    ((‖w‖⁻¹ : ℝ) : ℂ) * Complex.exp (I * ((-2 * s * Real.log ‖w‖ : ℝ) : ℂ)) *
      (if ε then star w / (‖w‖ : ℂ) else 1)

lemma su11PSChar_norm (s : ℝ) (ε : Bool) {w : ℂ} (hw : w ≠ 0) : ‖su11PSChar s ε w‖ = ‖w‖⁻¹ := by
  have hnw : ‖w‖ ≠ 0 := norm_ne_zero_iff.mpr hw
  simp only [su11PSChar, hw, ↓reduceIte, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg w)),
    show ‖Complex.exp (I * ((-2 * s * Real.log ‖w‖ : ℝ) : ℂ))‖ = 1 by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]]
  cases ε <;> simp [div_self hnw]

lemma su11PSChar_mul (s : ℝ) (ε : Bool) {w₁ w₂ : ℂ} (hw₁ : w₁ ≠ 0) (hw₂ : w₂ ≠ 0) :
    su11PSChar s ε (w₁ * w₂) = su11PSChar s ε w₁ * su11PSChar s ε w₂ := by
  have hnw₁ : ‖w₁‖ ≠ 0 := norm_ne_zero_iff.mpr hw₁; have hnw₂ : ‖w₂‖ ≠ 0 := norm_ne_zero_iff.mpr hw₂
  simp only [su11PSChar, mul_ne_zero hw₁ hw₂, hw₁, hw₂, ↓reduceIte, norm_mul, mul_inv,
    Real.log_mul hnw₁ hnw₂, Complex.ofReal_mul, mul_add, Complex.ofReal_add, Complex.exp_add]
  cases ε
  · simp only [Bool.false_eq_true, ↓reduceIte]; ring
  · simp only [↓reduceIte, star_mul']; ring

lemma su11PSChar_zero_odd {w : ℂ} (hw : w ≠ 0) : su11PSChar 0 true w = w⁻¹ := by
  simp only [su11PSChar, hw, ↓reduceIte, mul_zero, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one]
  have hnw : (‖w‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hw)
  have hconj : w * star w = (‖w‖ : ℂ) ^ 2 := by rw [Complex.star_def, Complex.mul_conj']
  rw [Complex.ofReal_inv]; field_simp [hnw, hw]; linear_combination hconj

lemma continuous_su11PSChar_denom (s : ℝ) (ε : Bool) (A : SU11) :
    Continuous fun x : SU11Circle => su11PSChar s ε (su11Denom A (circleToℂ x)) := by
  have hden : Continuous fun x : SU11Circle => su11Denom A (circleToℂ x) :=
    (continuous_const.mul continuous_circleToℂ).add continuous_const
  have hne : ∀ x : SU11Circle, su11Denom A (circleToℂ x) ≠ 0 := fun x => su11Denom_ne_zero A (circleToℂ_norm x).le
  have hfn : (fun x : SU11Circle => su11PSChar s ε (su11Denom A (circleToℂ x))) = fun x =>
      ((‖su11Denom A (circleToℂ x)‖⁻¹ : ℝ) : ℂ) *
        Complex.exp (I * ((-2 * s * Real.log ‖su11Denom A (circleToℂ x)‖ : ℝ) : ℂ)) *
        (if ε then star (su11Denom A (circleToℂ x)) / (‖su11Denom A (circleToℂ x)‖ : ℂ) else 1) :=
    funext fun x => by simp [su11PSChar, hne x]
  rw [hfn]
  have hnorm : Continuous fun x : SU11Circle => ‖su11Denom A (circleToℂ x)‖ := continuous_norm.comp hden
  have h1 : Continuous fun x : SU11Circle => ((‖su11Denom A (circleToℂ x)‖⁻¹ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hnorm.inv₀ fun x => norm_ne_zero_iff.mpr (hne x))
  have hlog : Continuous fun x : SU11Circle => Real.log ‖su11Denom A (circleToℂ x)‖ :=
    hnorm.log fun x => norm_ne_zero_iff.mpr (hne x)
  have h2 : Continuous fun x : SU11Circle => Complex.exp (I * ((-2 * s * Real.log ‖su11Denom A (circleToℂ x)‖ : ℝ) : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul hlog)))
  have h3 : Continuous fun x : SU11Circle => (if ε then star (su11Denom A (circleToℂ x)) / (‖su11Denom A (circleToℂ x)‖ : ℂ) else 1) := by
    cases ε
    · exact continuous_const
    · exact hden.star.div (Complex.continuous_ofReal.comp hnorm) fun x =>
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne x))
  exact (h1.mul h2).mul h3

private lemma su11_ps_eLpNorm_eq (s : ℝ) (ε : Bool) (A : SU11) (φ : SU11CircleL2) :
    eLpNorm (fun x => su11PSChar s ε (su11Denom A⁻¹ (circleToℂ x)) * φ (su11CircleMap A⁻¹ x)) 2
      AddCircle.haarAddCircle = eLpNorm φ 2 AddCircle.haarAddCircle := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num),
    eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  congr 1; simp only [ENNReal.toReal_ofNat]
  have heq : (fun x : SU11Circle => ‖su11PSChar s ε (su11Denom A⁻¹ (circleToℂ x)) * φ (su11CircleMap A⁻¹ x)‖ₑ ^ (2 : ℝ)) =
      fun x => ENNReal.ofReal ((‖su11Denom A⁻¹ (circleToℂ x)‖ ^ 2)⁻¹) * ‖φ (su11CircleMap A⁻¹ x)‖ₑ ^ (2 : ℝ) := funext fun x => by
    rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ofReal_norm,
      su11PSChar_norm s ε (su11Denom_ne_zero A⁻¹ (circleToℂ_norm x).le), ENNReal.rpow_two,
      ← ENNReal.ofReal_pow (inv_nonneg.mpr (norm_nonneg _)), inv_pow, ENNReal.rpow_two]
  rw [heq]; exact lintegral_su11CircleMap A⁻¹ (fun y => ‖φ y‖ₑ ^ (2 : ℝ))

private lemma memLp_su11_ps (s : ℝ) (ε : Bool) (A : SU11) (φ : SU11CircleL2) :
    MemLp (fun x => su11PSChar s ε (su11Denom A⁻¹ (circleToℂ x)) * φ (su11CircleMap A⁻¹ x)) 2 AddCircle.haarAddCircle :=
  ⟨(continuous_su11PSChar_denom s ε A⁻¹).aestronglyMeasurable.mul
    ((Lp.aestronglyMeasurable φ).comp_quasiMeasurePreserving (qmp_su11CircleMap A⁻¹)),
   by rw [su11_ps_eLpNorm_eq]; exact Lp.eLpNorm_lt_top φ⟩

/-- **Unitary Principal-Series Representation `P_s^ε` of `SU(1, 1)` on `L²(S¹, haarAddCircle)`**
(`s : ℝ`, `ε = false` even / integer weights, `ε = true` odd / half-integer weights). -/
def su11PrincipalRep (s : ℝ) (ε : Bool) : SU11 →* (SU11CircleL2 →ₗᵢ[ℂ] SU11CircleL2) where
  toFun A :=
    { toLinearMap :=
        { toFun := fun φ => (memLp_su11_ps s ε A φ).toLp _
          map_add' := fun φ₁ φ₂ => Lp.ext <| by
            filter_upwards [(memLp_su11_ps s ε A (φ₁ + φ₂)).coeFn_toLp, (memLp_su11_ps s ε A φ₁).coeFn_toLp,
              (memLp_su11_ps s ε A φ₂).coeFn_toLp, (qmp_su11CircleMap A⁻¹).ae_eq_comp (Lp.coeFn_add φ₁ φ₂),
              Lp.coeFn_add ((memLp_su11_ps s ε A φ₁).toLp _) ((memLp_su11_ps s ε A φ₂).toLp _)] with x h12 h1 h2 ha1 ha2
            simp only [Function.comp_apply, Pi.add_apply] at ha1 ha2
            change ((memLp_su11_ps s ε A (φ₁ + φ₂)).toLp _) x = _
            rw [h12, ha2, ha1, h1, h2, mul_add]
          map_smul' := fun c φ => Lp.ext <| by
            filter_upwards [(memLp_su11_ps s ε A (c • φ)).coeFn_toLp, (memLp_su11_ps s ε A φ).coeFn_toLp,
              (qmp_su11CircleMap A⁻¹).ae_eq_comp (Lp.coeFn_smul c φ),
              Lp.coeFn_smul c ((memLp_su11_ps s ε A φ).toLp _)] with x h1 h2 hs1 hs2
            simp only [Function.comp_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply] at hs1 hs2 ⊢
            change ((memLp_su11_ps s ε A (c • φ)).toLp _) x = _
            rw [h1, hs2, hs1, h2]; ring }
      norm_map' := fun φ => by
        change ‖(memLp_su11_ps s ε A φ).toLp _‖ = ‖φ‖; rw [Lp.norm_toLp, Lp.norm_def, su11_ps_eLpNorm_eq] }
  map_one' := LinearIsometry.ext fun φ => Lp.ext <| by
    filter_upwards [(memLp_su11_ps s ε 1 φ).coeFn_toLp] with x hx
    change ((memLp_su11_ps s ε 1 φ).toLp _) x = φ x
    rw [hx, inv_one, su11Denom_one, su11CircleMap_one]; simp [su11PSChar]
  map_mul' A B := LinearIsometry.ext fun φ => Lp.ext <| by
    filter_upwards [(memLp_su11_ps s ε (A * B) φ).coeFn_toLp,
      (memLp_su11_ps s ε A ((memLp_su11_ps s ε B φ).toLp _)).coeFn_toLp,
      (qmp_su11CircleMap A⁻¹).ae_eq_comp (memLp_su11_ps s ε B φ).coeFn_toLp] with x hAB hA hB
    simp only [Function.comp_apply] at hB
    change ((memLp_su11_ps s ε (A * B) φ).toLp _) x = ((memLp_su11_ps s ε A ((memLp_su11_ps s ε B φ).toLp _)).toLp _) x
    rw [hAB, hA, hB, _root_.mul_inv_rev, su11CircleMap_mul, su11Denom_mul B⁻¹ A⁻¹ (circleToℂ_norm x).le,
      ← circleToℂ_su11CircleMap A⁻¹ x,
      su11PSChar_mul s ε (su11Denom_ne_zero B⁻¹ (circleToℂ_norm _).le) (su11Denom_ne_zero A⁻¹ (circleToℂ_norm x).le)]
    ring

lemma su11PrincipalRep_coeFn (s : ℝ) (ε : Bool) (A : SU11) (φ : SU11CircleL2) :
    (su11PrincipalRep s ε A φ : SU11Circle → ℂ) =ᵐ[AddCircle.haarAddCircle]
      fun x => su11PSChar s ε (su11Denom A⁻¹ (circleToℂ x)) * φ (su11CircleMap A⁻¹ x) :=
  (memLp_su11_ps s ε A φ).coeFn_toLp

private lemma continuous_su11_entry_inv (i j : Fin 2) : Continuous fun A : SU11 => A⁻¹.1.1 i j := by
  have hinv : Continuous fun A : SU11 => (A⁻¹ : SU11) := continuous_inv
  have hsl : Continuous fun A : SU11 => (A⁻¹.1 : SL2C) := continuous_subtype_val.comp hinv
  have hmat : Continuous fun A : SU11 => (A⁻¹.1.1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    exact (Matrix.SpecialLinearGroup.continuous_apply (fun A : SU11 => (A⁻¹.1 : SL2C)) hsl) |> fun h =>
      continuous_pi fun r => h r
  exact (continuous_apply j).comp ((continuous_apply i).comp hmat)

private lemma continuous_su11CircleMap_joint :
    Continuous fun p : SU11 × SU11Circle => su11CircleMap p.1⁻¹ p.2 := by
  have hcomp : Continuous fun p : SU11 × SU11Circle => circleToℂ (su11CircleMap p.1⁻¹ p.2) := by
    simp_rw [circleToℂ_su11CircleMap]
    have hden : Continuous fun p : SU11 × SU11Circle => su11Denom p.1⁻¹ (circleToℂ p.2) :=
      ((continuous_su11_entry_inv 1 0).comp continuous_fst |>.mul (continuous_circleToℂ.comp continuous_snd)).add
        ((continuous_su11_entry_inv 1 1).comp continuous_fst)
    have hnum : Continuous fun p : SU11 × SU11Circle => p.1⁻¹.1.1 0 0 * circleToℂ p.2 + p.1⁻¹.1.1 0 1 :=
      ((continuous_su11_entry_inv 0 0).comp continuous_fst |>.mul (continuous_circleToℂ.comp continuous_snd)).add
        ((continuous_su11_entry_inv 0 1).comp continuous_fst)
    exact hnum.div hden fun p => su11Denom_ne_zero p.1⁻¹ (circleToℂ_norm p.2).le
  have hcl : Topology.IsClosedEmbedding circleToℂ := continuous_circleToℂ.isClosedEmbedding circleToℂ_injective
  exact hcl.continuous_iff.mpr hcomp

private lemma continuous_su11PSChar_joint (s : ℝ) (ε : Bool) :
    Continuous fun p : SU11 × SU11Circle => su11PSChar s ε (su11Denom p.1⁻¹ (circleToℂ p.2)) := by
  have hden : Continuous fun p : SU11 × SU11Circle => su11Denom p.1⁻¹ (circleToℂ p.2) :=
    ((continuous_su11_entry_inv 1 0).comp continuous_fst |>.mul (continuous_circleToℂ.comp continuous_snd)).add
      ((continuous_su11_entry_inv 1 1).comp continuous_fst)
  have hne : ∀ p : SU11 × SU11Circle, su11Denom p.1⁻¹ (circleToℂ p.2) ≠ 0 :=
    fun p => su11Denom_ne_zero p.1⁻¹ (circleToℂ_norm p.2).le
  have hfn : (fun p : SU11 × SU11Circle => su11PSChar s ε (su11Denom p.1⁻¹ (circleToℂ p.2))) = fun p =>
      ((‖su11Denom p.1⁻¹ (circleToℂ p.2)‖⁻¹ : ℝ) : ℂ) *
        Complex.exp (I * ((-2 * s * Real.log ‖su11Denom p.1⁻¹ (circleToℂ p.2)‖ : ℝ) : ℂ)) *
        (if ε then star (su11Denom p.1⁻¹ (circleToℂ p.2)) / (‖su11Denom p.1⁻¹ (circleToℂ p.2)‖ : ℂ) else 1) :=
    funext fun p => by simp [su11PSChar, hne p]
  rw [hfn]
  have hnorm : Continuous fun p : SU11 × SU11Circle => ‖su11Denom p.1⁻¹ (circleToℂ p.2)‖ := continuous_norm.comp hden
  have h1 : Continuous fun p : SU11 × SU11Circle => ((‖su11Denom p.1⁻¹ (circleToℂ p.2)‖⁻¹ : ℝ) : ℂ) :=
    Complex.continuous_ofReal.comp (hnorm.inv₀ fun p => norm_ne_zero_iff.mpr (hne p))
  have hlog : Continuous fun p : SU11 × SU11Circle => Real.log ‖su11Denom p.1⁻¹ (circleToℂ p.2)‖ :=
    hnorm.log fun p => norm_ne_zero_iff.mpr (hne p)
  have h2 : Continuous fun p : SU11 × SU11Circle => Complex.exp (I * ((-2 * s * Real.log ‖su11Denom p.1⁻¹ (circleToℂ p.2)‖ : ℝ) : ℂ)) :=
    Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_const.mul hlog)))
  have h3 : Continuous fun p : SU11 × SU11Circle => (if ε then star (su11Denom p.1⁻¹ (circleToℂ p.2)) / (‖su11Denom p.1⁻¹ (circleToℂ p.2)‖ : ℂ) else 1) := by
    cases ε
    · exact continuous_const
    · exact hden.star.div (Complex.continuous_ofReal.comp hnorm) fun p =>
        Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr (hne p))
  exact (h1.mul h2).mul h3

/-- **Strong Continuity of `su11PrincipalRep s ε` on `SU(1, 1)`:** uniform convergence on `C(S¹)`
(via compactness of `S¹`) combined with `L²`-density of `C(S¹)` and left-translation invariance. -/
theorem su11PrincipalRep_strongly_continuous (s : ℝ) (ε : Bool) (φ : SU11CircleL2) :
    Continuous fun A : SU11 => su11PrincipalRep s ε A φ := by
  have hcont_at_one (f : SU11Circle → ℂ) (hf_cont : Continuous f) (hf_mem : MemLp f 2 AddCircle.haarAddCircle) :
      Filter.Tendsto (fun A : SU11 => su11PrincipalRep s ε A (hf_mem.toLp f)) (nhds 1) (nhds (hf_mem.toLp f)) := by
    rw [Metric.tendsto_nhds]; intro δ hδ
    have hdiff_cont : Continuous fun p : SU11 × SU11Circle =>
        ‖su11PSChar s ε (su11Denom p.1⁻¹ (circleToℂ p.2)) * f (su11CircleMap p.1⁻¹ p.2) - f p.2‖ :=
      (((continuous_su11PSChar_joint s ε).mul (hf_cont.comp continuous_su11CircleMap_joint)).sub
        (hf_cont.comp continuous_snd)).norm
    have hopen : IsOpen {p : SU11 × SU11Circle |
        ‖su11PSChar s ε (su11Denom p.1⁻¹ (circleToℂ p.2)) * f (su11CircleMap p.1⁻¹ p.2) - f p.2‖ < δ / 2} :=
      isOpen_lt hdiff_cont continuous_const
    have h1_mem : ({1} : Set SU11) ×ˢ (Set.univ : Set SU11Circle) ⊆
        {p : SU11 × SU11Circle | ‖su11PSChar s ε (su11Denom p.1⁻¹ (circleToℂ p.2)) * f (su11CircleMap p.1⁻¹ p.2) - f p.2‖ < δ / 2} := by
      rintro ⟨A, x⟩ ⟨hA, _⟩; simp only [Set.mem_singleton_iff] at hA
      simp [hA, su11Denom_one, su11CircleMap_one, su11PSChar, half_pos hδ]
    obtain ⟨U, V, hU_open, _, h1U, hV_sub, hU_sub⟩ := generalized_tube_lemma isCompact_singleton isCompact_univ hopen h1_mem
    filter_upwards [hU_open.mem_nhds (h1U (Set.mem_singleton 1))] with A hA
    rw [dist_eq_norm]
    have hbound : ∀ᵐ x ∂AddCircle.haarAddCircle,
        ‖((su11PrincipalRep s ε A (hf_mem.toLp f) - hf_mem.toLp f : SU11CircleL2) : SU11Circle → ℂ) x‖ ≤ δ / 2 := by
      filter_upwards [Lp.coeFn_sub (su11PrincipalRep s ε A (hf_mem.toLp f)) (hf_mem.toLp f),
        su11PrincipalRep_coeFn s ε A (hf_mem.toLp f),
        (qmp_su11CircleMap A⁻¹).ae_eq_comp hf_mem.coeFn_toLp, hf_mem.coeFn_toLp] with x hsub hact hcomp hto
      simp only [Function.comp_apply] at hcomp
      rw [hsub, Pi.sub_apply, hact, hcomp, hto]
      exact (hU_sub (Set.mk_mem_prod hA (hV_sub (Set.mem_univ x)))).le
    have hnorm_le : ‖su11PrincipalRep s ε A (hf_mem.toLp f) - hf_mem.toLp f‖ ≤ δ / 2 := by
      have hsq : ‖su11PrincipalRep s ε A (hf_mem.toLp f) - hf_mem.toLp f‖ ^ 2 ≤ (δ / 2) ^ 2 := by
        have hi := congr_arg (RCLike.re (K := ℂ))
          (L2.inner_def (𝕜 := ℂ) (su11PrincipalRep s ε A (hf_mem.toLp f) - hf_mem.toLp f)
            (su11PrincipalRep s ε A (hf_mem.toLp f) - hf_mem.toLp f))
        rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)] at hi
        simp only [inner_self_eq_norm_sq] at hi
        rw [hi]
        have hint : Integrable (fun x : SU11Circle =>
            ‖((su11PrincipalRep s ε A (hf_mem.toLp f) - hf_mem.toLp f : SU11CircleL2) : SU11Circle → ℂ) x‖ ^ 2)
            AddCircle.haarAddCircle := by
          simpa only [inner_self_eq_norm_sq] using
            (L2.integrable_inner (𝕜 := ℂ) (su11PrincipalRep s ε A (hf_mem.toLp f) - hf_mem.toLp f)
              (su11PrincipalRep s ε A (hf_mem.toLp f) - hf_mem.toLp f)).re
        have hle := integral_mono_ae hint (integrable_const ((δ / 2) ^ 2))
          (hbound.mono fun x hx => by nlinarith [norm_nonneg (((su11PrincipalRep s ε A (hf_mem.toLp f) - hf_mem.toLp f : SU11CircleL2) : SU11Circle → ℂ) x)])
        simpa [integral_const] using hle
      nlinarith [norm_nonneg (su11PrincipalRep s ε A (hf_mem.toLp f) - hf_mem.toLp f), half_pos hδ]
    linarith
  have h1 (χ : SU11CircleL2) : Filter.Tendsto (fun A : SU11 => su11PrincipalRep s ε A χ) (nhds 1) (nhds χ) := by
    rw [Metric.tendsto_nhds]; intro δ hδ
    obtain ⟨f, _, hf_d, hf_c, hf_m⟩ := (Lp.memLp χ).exists_hasCompactSupport_eLpNorm_sub_le (by simp)
      (ENNReal.ofReal_pos.mpr (by positivity : (0 : ℝ) < δ / 4)).ne'
    have hχf : ‖χ - hf_m.toLp f‖ < δ / 3 := by
      rw [Lp.norm_def]
      have heq : eLpNorm (⇑(χ - hf_m.toLp f)) 2 AddCircle.haarAddCircle = eLpNorm (⇑χ - f) 2 AddCircle.haarAddCircle :=
        eLpNorm_congr_ae (by filter_upwards [Lp.coeFn_sub χ (hf_m.toLp f), hf_m.coeFn_toLp] with x h1 h2; rw [h1, Pi.sub_apply, h2]; rfl)
      rw [heq]; exact ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hf_d).trans_eq (ENNReal.toReal_ofReal (by positivity))).trans_lt (by linarith)
    filter_upwards [Metric.tendsto_nhds.mp (hcont_at_one f hf_c hf_m) (δ / 3) (by positivity)] with A hA
    rw [dist_eq_norm] at hA ⊢
    rw [show su11PrincipalRep s ε A χ - χ =
        su11PrincipalRep s ε A (χ - hf_m.toLp f) + (su11PrincipalRep s ε A (hf_m.toLp f) - hf_m.toLp f) + (hf_m.toLp f - χ) by
      rw [map_sub]; abel]
    have hn1 := norm_add_le (su11PrincipalRep s ε A (χ - hf_m.toLp f) + (su11PrincipalRep s ε A (hf_m.toLp f) - hf_m.toLp f)) (hf_m.toLp f - χ)
    have hn2 := norm_add_le (su11PrincipalRep s ε A (χ - hf_m.toLp f)) (su11PrincipalRep s ε A (hf_m.toLp f) - hf_m.toLp f)
    rw [norm_sub_rev] at hn1; rw [(su11PrincipalRep s ε A).norm_map] at hn2; linarith
  refine continuous_iff_continuousAt.mpr fun A₀ => ?_
  have ht := (h1 φ).comp (by simpa only [inv_mul_cancel] using (continuous_const_mul A₀⁻¹).tendsto A₀ :
    Filter.Tendsto (fun A : SU11 => A₀⁻¹ * A) (nhds A₀) (nhds 1))
  change Filter.Tendsto (fun A : SU11 => su11PrincipalRep s ε A φ) (nhds A₀) (nhds (su11PrincipalRep s ε A₀ φ))
  rw [Metric.tendsto_nhds] at ht ⊢; intro δ hδ
  filter_upwards [ht δ hδ] with A hA; rw [dist_eq_norm] at hA ⊢
  have hstep : su11PrincipalRep s ε A φ - su11PrincipalRep s ε A₀ φ =
      su11PrincipalRep s ε A₀ (su11PrincipalRep s ε (A₀⁻¹ * A) φ - φ) := by
    rw [map_sub]; congr 1
    simpa [mul_inv_cancel_left] using congr_arg (fun T : SU11CircleL2 →ₗᵢ[ℂ] SU11CircleL2 => T φ) (map_mul (su11PrincipalRep s ε) A₀ (A₀⁻¹ * A))
  rwa [hstep, (su11PrincipalRep s ε A₀).norm_map]

end
end SymmetryPhysics.Spacetime.Wigner
