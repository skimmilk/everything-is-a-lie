/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D.OneParticlePolar4D

/-!
# `n`-Particle Rapidity–Fourier Spectral Representation & Creation Intertwining

Constructs the `n`-particle rapidity–Fourier unitary equivalence
`rapidityFourierN hm n : Lp ℂ 2 (prodMeasure (onShellMeasure m) n) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (E3N n))`
on `E3N n := EuclideanSpace ℝ (Fin n × Fin 3)` and proves its exact intertwining with:

1. **Boosts (`rapidityFourierN_boost`, `rapidityFourierN_deltaIt`):** `U_n(Λ₁(t))` acts as
   multiplication by `exp(-2π i t ∑_k ξ(k, 0))`, so `Δ_n^{it} = U_n(Λ₁(-2π t))` multiplies by
   `exp(+4π² i t ∑_k ξ(k, 0))`.
2. **Wedge Conjugation (`rapidityFourierN_wedgeConj`):** `J_n := θ_n ∘ U_n(rotX1Pi)` acts as
   `φ ↦ (ξ ↦ star (φ (flipCoord0N n ξ)))`.
3. **Permutations (`rapidityFourierN_perm`):** `permComp σ` acts as coordinate permutation
   `permE3N n σ`, so every permutation-invariant multiplier preserves `SectorLp (onShellMeasure m) true n`.
4. **Tensor Products & Creation Operators (`rapidityFourierN_createSector`):** The bosonic
   creation operator `createSector (onShellMeasure m) true ψ f` maps to the symmetrized tensor
   product of `rapidityFourier1 hm ψ` and `rapidityFourierN hm n f.1`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Symmetries
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology FourierTransform RealInnerProductSpace Set
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal

noncomputable section

/-- `L²` norm squared as the integral of pointwise squared norm. -/
lemma lp_norm_sq_eq_integral' {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have h1 := congr_arg Complex.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) f)
  rw [L2.inner_def, show (∫ x, ⟪f x, f x⟫_ℂ ∂μ).re = ∫ x, (⟪f x, f x⟫_ℂ).re ∂μ from
    (Complex.reCLM.integral_comp_comm (L2.integrable_inner (𝕜 := ℂ) f f)).symm] at h1
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, Complex.ofReal_re] at h1
  rw [← h1]; refine integral_congr_ae (ae_of_all _ fun x => ?_)
  dsimp only; rw [RCLike.inner_apply, mul_comm, ← Complex.normSq_eq_conj_mul_self,
    Complex.ofReal_re, Complex.normSq_eq_norm_sq]

/-! ### Section 1: `n`-Particle Rapidity Coordinates & Measure Preservation -/

/-- `n`-particle rapidity–transverse-momentum Euclidean space `ℝ^{n × 3}`. -/
abbrev E3N (n : ℕ) := EuclideanSpace ℝ (Fin n × Fin 3)

/-- Measurable equivalence `E3N n ≃ᵐ (Fin n → EuclideanSpace ℝ (Fin 3))`. -/
def e3nToPi (n : ℕ) : E3N n ≃ᵐ (Fin n → EuclideanSpace ℝ (Fin 3)) where
  toFun v k := WithLp.toLp 2 (fun j : Fin 3 => v (k, j))
  invFun f := WithLp.toLp 2 (fun p : Fin n × Fin 3 => f p.1 p.2)
  left_inv v := by ext ⟨k, j⟩; rfl
  right_inv f := by ext k j; rfl
  measurable_toFun := measurable_pi_lambda _ fun k =>
    (PiLp.continuous_toLp 2 (fun _ : Fin 3 => ℝ)).measurable.comp
      (measurable_pi_lambda _ fun j => (EuclideanSpace.proj (k, j)).continuous.measurable)
  measurable_invFun := (PiLp.continuous_toLp 2 (fun _ : Fin n × Fin 3 => ℝ)).measurable.comp
    (measurable_pi_lambda _ fun p => (EuclideanSpace.proj p.2).continuous.measurable.comp (measurable_pi_apply p.1))

lemma measurePreserving_e3nToPi (n : ℕ) :
    MeasurePreserving (e3nToPi n) (volume : Measure (E3N n))
      (Measure.pi fun _ : Fin n => (volume : Measure (EuclideanSpace ℝ (Fin 3)))) := by
  let cur : (Fin n × Fin 3 → ℝ) ≃ᵐ (Fin n → Fin 3 → ℝ) :=
    { toFun := fun f k j => f (k, j), invFun := fun g p => g p.1 p.2
      left_inv := fun _ => rfl, right_inv := fun _ => rfl
      measurable_toFun := measurable_pi_lambda _ fun k => measurable_pi_lambda _ fun j => measurable_pi_apply (k, j)
      measurable_invFun := measurable_pi_lambda _ fun p => (measurable_pi_apply p.2).comp (measurable_pi_apply p.1) }
  have hcur_symm : MeasurePreserving cur.symm
      (Measure.pi fun _ : Fin n => Measure.pi fun _ : Fin 3 => (volume : Measure ℝ))
      (Measure.pi fun _ : Fin n × Fin 3 => (volume : Measure ℝ)) := by
    refine ⟨cur.symm.measurable, (Measure.pi_eq fun s hs => ?_).symm⟩
    rw [Measure.map_apply cur.symm.measurable (MeasurableSet.univ_pi hs),
      show cur.symm ⁻¹' (Set.univ.pi s) = Set.univ.pi (fun k : Fin n => Set.univ.pi fun j : Fin 3 => s (k, j)) by ext g; simp [cur],
      Measure.pi_pi]; simp_rw [Measure.pi_pi]
    exact (Fintype.prod_prod_type (fun p : Fin n × Fin 3 => volume (s p))).symm
  have hcur : MeasurePreserving cur (volume : Measure (Fin n × Fin 3 → ℝ))
      (Measure.pi fun _ : Fin n => (volume : Measure (Fin 3 → ℝ))) := by
    rw [volume_pi]; simp_rw [volume_pi]; exact hcur_symm.symm
  exact (MeasureTheory.measurePreserving_pi _ _ fun _ => PiLp.volume_preserving_toLp (Fin 3)).comp
    (hcur.comp (PiLp.volume_preserving_ofLp (Fin n × Fin 3)))

private lemma pi_smul_measure_ofReal {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    {c : ℝ} (hc : 0 ≤ c) (n : ℕ) :
    Measure.pi (fun _ : Fin n => ENNReal.ofReal c • μ) =
      ENNReal.ofReal (c ^ n) • Measure.pi (fun _ : Fin n => μ) := by
  have : SigmaFinite (ENNReal.ofReal c • μ) :=
    let hfs := μ.toFiniteSpanningSetsIn
    ⟨⟨{ set := hfs.set, set_mem := fun _ => Set.mem_univ _, spanning := hfs.spanning
        finite := fun i => by rw [Measure.smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hfs.finite i) }⟩⟩
  rw [ENNReal.ofReal_pow hc n]; refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, smul_eq_mul, Measure.pi_pi]
  simp_rw [Measure.smul_apply, smul_eq_mul, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_fin]

/-- `n`-particle rapidity-to-momentum map `E3N n → (Fin n → (Fin 3 → ℝ))` and its inverse. -/
def rapidityToMomN (m : ℝ) (n : ℕ) (v : E3N n) : Fin n → (Fin 3 → ℝ) := fun k => rapidityToMom m (e3nToPi n v k)
def momToRapidityN (m : ℝ) (n : ℕ) (q : Fin n → (Fin 3 → ℝ)) : E3N n := (e3nToPi n).symm (fun k => momToRapidity m (q k))
lemma rapidityToMomN_momToRapidityN {m : ℝ} (hm : 0 < m) (n : ℕ) (q : Fin n → (Fin 3 → ℝ)) :
    rapidityToMomN m n (momToRapidityN m n q) = q :=
  funext fun k => by simp [rapidityToMomN, momToRapidityN, rapidityToMom_momToRapidity hm]
lemma momToRapidityN_rapidityToMomN {m : ℝ} (hm : 0 < m) (n : ℕ) (v : E3N n) :
    momToRapidityN m n (rapidityToMomN m n v) = v := by
  unfold momToRapidityN rapidityToMomN
  rw [show (fun k => momToRapidity m (rapidityToMom m (e3nToPi n v k))) = e3nToPi n v from
    funext fun k => momToRapidity_rapidityToMom hm _, (e3nToPi n).symm_apply_apply]

lemma measurePreserving_rapidityToMomN {m : ℝ} (hm : 0 < m) (n : ℕ) :
    MeasurePreserving (rapidityToMomN m n)
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ n) • (volume : Measure (E3N n)))
      (prodMeasure (onShellMeasure m) n) := by
  have h1 := (measurePreserving_e3nToPi n).smul_measure (ENNReal.ofReal ((1 / 2 : ℝ) ^ n))
  rw [← pi_smul_measure_ofReal (volume : Measure (EuclideanSpace ℝ (Fin 3))) (by norm_num : (0 : ℝ) ≤ 1 / 2) n] at h1
  exact (MeasureTheory.measurePreserving_pi _ _ fun _ => measurePreserving_rapidityToMom hm).comp h1

private lemma measurePreserving_momToRapidityN {m : ℝ} (hm : 0 < m) (n : ℕ) :
    MeasurePreserving (momToRapidityN m n) (prodMeasure (onShellMeasure m) n)
      (ENNReal.ofReal ((1 / 2 : ℝ) ^ n) • (volume : Measure (E3N n))) :=
  (measurePreserving_rapidityToMomN hm n).symm
    { toFun := rapidityToMomN m n, invFun := momToRapidityN m n
      left_inv := momToRapidityN_rapidityToMomN hm n, right_inv := rapidityToMomN_momToRapidityN hm n
      measurable_toFun := measurable_pi_lambda _ fun k =>
        (continuous_rapidityToMom m).measurable.comp ((measurable_pi_apply k).comp (e3nToPi n).measurable)
      measurable_invFun := (e3nToPi n).symm.measurable.comp
        (measurable_pi_lambda _ fun k => (continuous_momToRapidity hm).measurable.comp (measurable_pi_apply k)) }

/-! ### Section 2: `n`-Particle Rapidity–Fourier Unitary `rapidityFourierN` & Symmetries -/

/-- `n`-particle rapidity unitary `L²((ℝ³)ⁿ, μ_m^⊗n) ≃ₗᵢ[ℂ] L²(E3N n, volume)`. -/
def rapidityLpEquivN {m : ℝ} (hm : 0 < m) (n : ℕ) :
    Lp ℂ 2 (prodMeasure (onShellMeasure m) n) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (E3N n)) :=
  have hc : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  let eq1 : Lp ℂ 2 (prodMeasure (onShellMeasure m) n) ≃ₗᵢ[ℂ]
      Lp ℂ 2 (ENNReal.ofReal ((1 / 2 : ℝ) ^ n) • (volume : Measure (E3N n))) :=
    { toLinearEquiv :=
        { toFun := Lp.compMeasurePreservingₗᵢ ℂ (rapidityToMomN m n) (measurePreserving_rapidityToMomN hm n)
          invFun := Lp.compMeasurePreservingₗᵢ ℂ (momToRapidityN m n) (measurePreserving_momToRapidityN hm n)
          map_add' := map_add _
          map_smul' := map_smul _
          left_inv := fun f => Lp.ext (by
            filter_upwards [Lp.coeFn_compMeasurePreserving
                (Lp.compMeasurePreservingₗᵢ ℂ (rapidityToMomN m n) (measurePreserving_rapidityToMomN hm n) f)
                (measurePreserving_momToRapidityN hm n),
              (measurePreserving_momToRapidityN hm n).quasiMeasurePreserving.ae_eq_comp
                (Lp.coeFn_compMeasurePreserving f (measurePreserving_rapidityToMomN hm n))] with q h1 h2
            simp only [Function.comp_apply] at h2
            exact h1.trans (h2.trans (by rw [rapidityToMomN_momToRapidityN hm n q])))
          right_inv := fun g => Lp.ext (by
            filter_upwards [Lp.coeFn_compMeasurePreserving
                (Lp.compMeasurePreservingₗᵢ ℂ (momToRapidityN m n) (measurePreserving_momToRapidityN hm n) g)
                (measurePreserving_rapidityToMomN hm n),
              (measurePreserving_rapidityToMomN hm n).quasiMeasurePreserving.ae_eq_comp
                (Lp.coeFn_compMeasurePreserving g (measurePreserving_momToRapidityN hm n))] with v h1 h2
            simp only [Function.comp_apply] at h2
            exact h1.trans (h2.trans (by rw [momToRapidityN_rapidityToMomN hm n v]))) }
      norm_map' := (Lp.compMeasurePreservingₗᵢ ℂ _ (measurePreserving_rapidityToMomN hm n)).norm_map }
  eq1.trans (lpSmulMeasureEquiv (volume : Measure (E3N n)) hc)

lemma rapidityLpEquivN_coeFn {m : ℝ} (hm : 0 < m) (n : ℕ)
    (f : Lp ℂ 2 (prodMeasure (onShellMeasure m) n)) :
    (rapidityLpEquivN hm n f : E3N n → ℂ) =ᵐ[volume]
      fun v => ((Real.sqrt ((1 / 2 : ℝ) ^ n) : ℝ) : ℂ) * f (rapidityToMomN m n v) := by
  have hc : (0 : ℝ) < (1 / 2 : ℝ) ^ n := by positivity
  let g := Lp.compMeasurePreservingₗᵢ ℂ (rapidityToMomN m n) (measurePreserving_rapidityToMomN hm n) f
  filter_upwards [lpSmulMeasureEquiv_coeFn (volume : Measure (E3N n)) hc g,
    ae_of_smul_measure hc (Lp.coeFn_compMeasurePreserving f (measurePreserving_rapidityToMomN hm n))] with v h1 h2
  exact h1.trans (congr_arg _ h2)

/-- `n`-particle rapidity–Fourier unitary `L²((ℝ³)ⁿ, μ_m^⊗n) ≃ₗᵢ[ℂ] L²(E3N n, volume)`. -/
def rapidityFourierN {m : ℝ} (hm : 0 < m) (n : ℕ) :
    Lp ℂ 2 (prodMeasure (onShellMeasure m) n) ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure (E3N n)) :=
  (rapidityLpEquivN hm n).trans (Lp.fourierTransformₗᵢ (E := E3N n) ℂ)

/-- Total dual rapidity `K_n(ξ) = ∑_{k : Fin n} ξ (k, 0)`. -/
def totalRapDual (n : ℕ) (ξ : E3N n) : ℝ := ∑ k : Fin n, ξ (k, 0)

lemma continuous_totalRapDual (n : ℕ) : Continuous (totalRapDual n) :=
  continuous_finsetSum _ fun k _ => (EuclideanSpace.proj (k, 0)).continuous

/-- `n`-particle boost rapidity shift vector `e_rap n : E3N n`. -/
def rapShiftVecN (n : ℕ) : E3N n := WithLp.toLp 2 fun p : Fin n × Fin 3 => if p.2 = 0 then (1 : ℝ) else 0

lemma inner_rapShiftVecN (n : ℕ) (ξ : E3N n) : ⟪rapShiftVecN n, ξ⟫_ℝ = totalRapDual n ξ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, star_trivial, rapShiftVecN, WithLp.ofLp_toLp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => by simp

private def diagSignE3N (n : ℕ) (s : Fin 3 → ℝ) (hs : ∀ j, s j * s j = 1) : E3N n ≃ₗᵢ[ℝ] E3N n where
  toLinearEquiv :=
    { toFun := fun v => WithLp.toLp 2 fun p : Fin n × Fin 3 => s p.2 * v p
      invFun := fun v => WithLp.toLp 2 fun p : Fin n × Fin 3 => s p.2 * v p
      map_add' := fun u v => by ext ⟨k, j⟩; exact mul_add (s j) (u (k, j)) (v (k, j))
      map_smul' := fun c v => by ext ⟨k, j⟩; change s j * (c * v (k, j)) = c * (s j * v (k, j)); ring
      left_inv := fun v => by ext ⟨k, j⟩; change s j * (s j * v (k, j)) = v (k, j); rw [← mul_assoc, hs j, one_mul]
      right_inv := fun v => by ext ⟨k, j⟩; change s j * (s j * v (k, j)) = v (k, j); rw [← mul_assoc, hs j, one_mul] }
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    refine Finset.sum_congr rfl fun ⟨k, j⟩ _ => by
      change ‖s j * v (k, j)‖ ^ 2 = ‖v (k, j)‖ ^ 2
      rw [norm_mul, mul_pow, Real.norm_eq_abs, sq_abs, sq, hs j, one_mul]

/-- Transverse flip `flipTransverseN`, rapidity flip `flipCoord0N`, and coordinate permutation `permE3N`. -/
def flipTransverseN (n : ℕ) : E3N n ≃ₗᵢ[ℝ] E3N n :=
  diagSignE3N n (fun j => if j = 0 then 1 else -1) (fun j => by split_ifs <;> norm_num)

def flipCoord0N (n : ℕ) : E3N n ≃ₗᵢ[ℝ] E3N n :=
  diagSignE3N n (fun j => if j = 0 then -1 else 1) (fun j => by split_ifs <;> norm_num)

def permE3N (n : ℕ) (σ : Equiv.Perm (Fin n)) : E3N n ≃ₗᵢ[ℝ] E3N n where
  toLinearEquiv :=
    { toFun := fun v => WithLp.toLp 2 fun p : Fin n × Fin 3 => v (σ p.1, p.2)
      invFun := fun v => WithLp.toLp 2 fun p : Fin n × Fin 3 => v (σ⁻¹ p.1, p.2)
      map_add' := fun u v => by ext ⟨k, j⟩; rfl
      map_smul' := fun c v => by ext ⟨k, j⟩; rfl
      left_inv := fun v => by ext ⟨k, j⟩; simp
      right_inv := fun v => by ext ⟨k, j⟩; simp }
  norm_map' v := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]; congr 1
    exact Equiv.sum_comp (Equiv.prodCongr σ (Equiv.refl (Fin 3))) fun p => ‖v p‖ ^ 2

lemma totalRapDual_flipCoord0N (n : ℕ) (ξ : E3N n) :
    totalRapDual n (flipCoord0N n ξ) = -totalRapDual n ξ := by
  simp [totalRapDual, flipCoord0N, diagSignE3N, Finset.sum_neg_distrib]

lemma totalRapDual_permE3N (n : ℕ) (σ : Equiv.Perm (Fin n)) (ξ : E3N n) :
    totalRapDual n (permE3N n σ ξ) = totalRapDual n ξ := by
  unfold totalRapDual; exact Equiv.sum_comp σ fun k => ξ (k, 0)

/-- **Boost Spectral Diagonalization on Sector `n`:**
`ℱ_n (U_n(Λ₁(t)) f)(ξ) = exp(-2π i t ∑_k ξ(k, 0)) (ℱ_n f)(ξ)`. -/
theorem rapidityFourierN_boost {m : ℝ} (hm : 0 < m) (n : ℕ) (t : ℝ)
    (f : Lp ℂ 2 (prodMeasure (onShellMeasure m) n)) :
    (rapidityFourierN hm n (fockLpUnitary hm n ⟨boost01SL2C t, 0⟩ f) : E3N n → ℂ) =ᵐ[volume]
      fun ξ => Complex.exp (((-2 * Real.pi * t * totalRapDual n ξ : ℝ) : ℂ) * I) * rapidityFourierN hm n f ξ := by
  have hshift : rapidityLpEquivN hm n (fockLpUnitary hm n ⟨boost01SL2C t, 0⟩ f) =
      Lp.compMeasurePreservingₗᵢ ℂ (fun v : E3N n => v - t • rapShiftVecN n)
        (measurePreserving_sub_right volume (t • rapShiftVecN n)) (rapidityLpEquivN hm n f) := by
    apply Lp.ext
    filter_upwards [rapidityLpEquivN_coeFn hm n (fockLpUnitary hm n ⟨boost01SL2C t, 0⟩ f),
      Lp.coeFn_compMeasurePreserving (rapidityLpEquivN hm n f) (measurePreserving_sub_right volume (t • rapShiftVecN n)),
      (measurePreserving_sub_right volume (t • rapShiftVecN n)).quasiMeasurePreserving.ae_eq_comp
        (rapidityLpEquivN_coeFn hm n f),
      ae_of_smul_measure (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n)
        ((measurePreserving_rapidityToMomN hm n).quasiMeasurePreserving.ae_eq_comp
          (fockLpUnitary_coeFn hm n ⟨boost01SL2C t, 0⟩ f))] with v h1 h2 h3 h4
    simp only [Function.comp_apply] at h3 h4
    have h2' : (Lp.compMeasurePreservingₗᵢ ℂ (fun x : E3N n => x - t • rapShiftVecN n)
        (measurePreserving_sub_right volume (t • rapShiftVecN n)) (rapidityLpEquivN hm n f)) v =
        (rapidityLpEquivN hm n f) (v - t • rapShiftVecN n) := h2
    rw [h1, h4, h2', h3, show fockPhase hm (0 : Momentum) (rapidityToMomN m n v) = 1 by
      simp [fockPhase, minkDot_zero_left], one_mul]
    congr 2; ext k j
    rw [boost01SL2C_inv]
    have hact := sl2Act_boost01SL2C (-t) (onShellFourMom hm (rapidityToMom m (e3nToPi n v k)))
    have hω := omegaMass_rapidityToMom hm (e3nToPi n v k)
    fin_cases j
    · change (sl2Act (boost01SL2C (-t)) (onShellFourMom hm (rapidityToMom m (e3nToPi n v k)))) 1 =
        transMass m (e3nToPi n (v - t • rapShiftVecN n) k 1) (e3nToPi n (v - t • rapShiftVecN n) k 2) *
          Real.sinh (e3nToPi n (v - t • rapShiftVecN n) k 0)
      rw [hact, Matrix.cons_val_one, onShellFourMom_zero, hω, onShellFourMom_one]
      simp only [rapidityToMom, Matrix.cons_val_zero, e3nToPi, rapShiftVecN, MeasurableEquiv.coe_mk,
        Equiv.coe_fn_mk, PiLp.sub_apply, PiLp.smul_apply, WithLp.ofLp_toLp, Fin.isValue, ↓reduceIte,
        smul_eq_mul, mul_one, show (1 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 0 by decide,
        mul_zero, sub_zero]
      rw [Real.sinh_sub, Real.sinh_neg, Real.cosh_neg]; ring
    · change (sl2Act (boost01SL2C (-t)) (onShellFourMom hm (rapidityToMom m (e3nToPi n v k)))) 2 =
        e3nToPi n (v - t • rapShiftVecN n) k 1
      rw [hact]; simp [rapidityToMom, e3nToPi, rapShiftVecN]
    · change (sl2Act (boost01SL2C (-t)) (onShellFourMom hm (rapidityToMom m (e3nToPi n v k)))) 3 =
        e3nToPi n (v - t • rapShiftVecN n) k 2
      rw [hact]; simp [rapidityToMom, e3nToPi, rapShiftVecN]
  have hf := lp_fourier_translate (t • rapShiftVecN n) (rapidityLpEquivN hm n f)
  change (Lp.fourierTransformₗᵢ _ ℂ (rapidityLpEquivN hm n (fockLpUnitary hm n ⟨boost01SL2C t, 0⟩ f)) : E3N n → ℂ) =ᵐ[volume] _
  rw [hshift]; filter_upwards [hf] with ξ hξ
  rw [hξ, inner_smul_left, RCLike.conj_to_real, inner_rapShiftVecN]; congr 2; push_cast; ring

theorem rapidityFourierN_deltaIt {m : ℝ} (hm : 0 < m) (n : ℕ) (t : ℝ)
    (f : Lp ℂ 2 (prodMeasure (onShellMeasure m) n)) :
    (rapidityFourierN hm n (fockLpUnitary hm n ⟨boost01SL2C (-2 * Real.pi * t), 0⟩ f) : E3N n → ℂ) =ᵐ[volume]
      fun ξ => Complex.exp (((4 * Real.pi ^ 2 * t * totalRapDual n ξ : ℝ) : ℂ) * I) * rapidityFourierN hm n f ξ := by
  filter_upwards [rapidityFourierN_boost hm n (-2 * Real.pi * t) f] with ξ hξ
  rw [hξ]; congr 2; push_cast; ring

/-- **Wedge Conjugation in `n`-Particle Fourier–Rapidity Space:**
`ℱ_n (θ_n U_n(rotX1Pi) f)(ξ) = star ((ℱ_n f)(flipCoord0N n ξ))`. -/
theorem rapidityFourierN_wedgeConj {m : ℝ} (hm : 0 < m) (n : ℕ)
    (f : Lp ℂ 2 (prodMeasure (onShellMeasure m) n)) :
    (rapidityFourierN hm n (lpConj (prodMeasure (onShellMeasure m) n)
        (fockLpUnitary hm n ⟨rotX1PiSL2C, 0⟩ f)) : E3N n → ℂ) =ᵐ[volume]
      fun ξ => star (rapidityFourierN hm n f (flipCoord0N n ξ)) := by
  have hflip : rapidityLpEquivN hm n (lpConj (prodMeasure (onShellMeasure m) n)
      (fockLpUnitary hm n ⟨rotX1PiSL2C, 0⟩ f)) =
      lpConj volume (Lp.compMeasurePreservingₗᵢ ℂ (flipTransverseN n) (flipTransverseN n).measurePreserving
        (rapidityLpEquivN hm n f)) := by
    apply Lp.ext
    filter_upwards [rapidityLpEquivN_coeFn hm n _, lpConj_coeFn volume _,
      Lp.coeFn_compMeasurePreserving (rapidityLpEquivN hm n f) (flipTransverseN n).measurePreserving,
      (flipTransverseN n).measurePreserving.quasiMeasurePreserving.ae_eq_comp (rapidityLpEquivN_coeFn hm n f),
      ae_of_smul_measure (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n)
        ((measurePreserving_rapidityToMomN hm n).quasiMeasurePreserving.ae_eq_comp
          (lpConj_coeFn (prodMeasure (onShellMeasure m) n) (fockLpUnitary hm n ⟨rotX1PiSL2C, 0⟩ f))),
      ae_of_smul_measure (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n)
        ((measurePreserving_rapidityToMomN hm n).quasiMeasurePreserving.ae_eq_comp
          (fockLpUnitary_coeFn hm n ⟨rotX1PiSL2C, 0⟩ f))] with v h1 h2 h3 h4 h5 h6
    simp only [Function.comp_apply] at h4 h5 h6
    have h3' : (Lp.compMeasurePreservingₗᵢ ℂ (flipTransverseN n) (flipTransverseN n).measurePreserving
        (rapidityLpEquivN hm n f)) v = (rapidityLpEquivN hm n f) (flipTransverseN n v) := h3
    rw [h1, h5, h6, h2, h3', h4, show fockPhase hm (0 : Momentum) (rapidityToMomN m n v) = 1 by
      simp [fockPhase, minkDot_zero_left], one_mul, star_mul', Complex.star_def,
      Complex.conj_ofReal, ← Complex.star_def]
    congr 2; apply congr_arg f; ext k j
    change boostSpatial hm rotX1PiSL2C⁻¹ (rapidityToMom m (e3nToPi n v k)) j =
      rapidityToMom m (e3nToPi n (flipTransverseN n v) k) j
    rw [boostSpatial_rotX1PiSL2C_inv]
    fin_cases j <;> simp [rapidityToMom, transMass, e3nToPi, flipTransverseN, diagSignE3N]
  change (Lp.fourierTransformₗᵢ _ ℂ (rapidityLpEquivN hm n _) : E3N n → ℂ) =ᵐ[volume] _
  rw [hflip]
  filter_upwards [lp_fourier_conj_linearIsometry (flipTransverseN n) (rapidityLpEquivN hm n f)] with ξ h1
  rw [h1]; congr 2; ext ⟨k, j⟩; fin_cases j <;> simp [flipTransverseN, flipCoord0N, diagSignE3N]

/-- **Permutation Equivariance in `n`-Particle Fourier–Rapidity Space:** -/
theorem rapidityFourierN_perm {m : ℝ} (hm : 0 < m) (n : ℕ) (σ : Equiv.Perm (Fin n))
    (f : Lp ℂ 2 (prodMeasure (onShellMeasure m) n)) :
    (rapidityFourierN hm n (permComp (onShellMeasure m) σ f) : E3N n → ℂ) =ᵐ[volume]
      fun ξ => rapidityFourierN hm n f (permE3N n σ ξ) := by
  have hp : rapidityLpEquivN hm n (permComp (onShellMeasure m) σ f) =
      Lp.compMeasurePreservingₗᵢ ℂ (permE3N n σ) (permE3N n σ).measurePreserving (rapidityLpEquivN hm n f) := by
    apply Lp.ext
    filter_upwards [rapidityLpEquivN_coeFn hm n _,
      Lp.coeFn_compMeasurePreserving (rapidityLpEquivN hm n f) (permE3N n σ).measurePreserving,
      (permE3N n σ).measurePreserving.quasiMeasurePreserving.ae_eq_comp (rapidityLpEquivN_coeFn hm n f),
      ae_of_smul_measure (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ n)
        ((measurePreserving_rapidityToMomN hm n).quasiMeasurePreserving.ae_eq_comp
          (permComp_coeFn (onShellMeasure m) σ f))] with v h1 h2 h3 h4
    simp only [Function.comp_apply] at h3 h4
    have h2' : (Lp.compMeasurePreservingₗᵢ ℂ (permE3N n σ) (permE3N n σ).measurePreserving
        (rapidityLpEquivN hm n f)) v = (rapidityLpEquivN hm n f) (permE3N n σ v) := h2
    rw [h1, h4, h2', h3]; rfl
  change (Lp.fourierTransformₗᵢ _ ℂ (rapidityLpEquivN hm n _) : E3N n → ℂ) =ᵐ[volume] _
  rw [hp]; exact lp_fourier_linearIsometry (permE3N n σ) (rapidityLpEquivN hm n f)

/-! ### Section 3: Tensor-Product Fourier Transform & Bosonic Creation Intertwining -/

/-- Coordinate projections `E3N (n + 1) → E3` and `E3N (n + 1) → E3N n` along `k : Fin (n + 1)`. -/
def evalE3N {n : ℕ} (k : Fin (n + 1)) (v : E3N (n + 1)) : EuclideanSpace ℝ (Fin 3) :=
  e3nToPi (n + 1) v k

def succAboveE3N {n : ℕ} (k : Fin (n + 1)) (v : E3N (n + 1)) : E3N n :=
  (e3nToPi n).symm (fun i => e3nToPi (n + 1) v (k.succAbove i))

def splitE3N {n : ℕ} (k : Fin (n + 1)) : E3N (n + 1) ≃ᵐ EuclideanSpace ℝ (Fin 3) × E3N n :=
  (e3nToPi (n + 1)).trans
    ((MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => EuclideanSpace ℝ (Fin 3)) k).trans
      (MeasurableEquiv.prodCongr (MeasurableEquiv.refl _) (e3nToPi n).symm))

lemma measurePreserving_splitE3N {n : ℕ} (k : Fin (n + 1)) :
    MeasurePreserving (splitE3N k) (volume : Measure (E3N (n + 1)))
      ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod (volume : Measure (E3N n))) :=
  ((MeasurePreserving.id _).prod (measurePreserving_e3nToPi n).symm).comp
    ((measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => (volume : Measure (EuclideanSpace ℝ (Fin 3)))) k).comp
      (measurePreserving_e3nToPi (n + 1)))

lemma inner_splitE3N {n : ℕ} (k : Fin (n + 1)) (v ξ : E3N (n + 1)) :
    ⟪v, ξ⟫_ℝ = ⟪evalE3N k v, evalE3N k ξ⟫_ℝ + ⟪succAboveE3N k v, succAboveE3N k ξ⟫_ℝ := by
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, star_trivial, Fintype.sum_prod_type]
  rw [Fin.sum_univ_succAbove _ k]; rfl

/-- Tensor product of `g₁ ∈ L²(E3)` and `g₂ ∈ L²(E3N n)` along slot `k : Fin (n + 1)`. -/
private lemma memLp_tensorE3N {n : ℕ} (k : Fin (n + 1))
    (g₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (g₂ : Lp ℂ 2 (volume : Measure (E3N n))) :
    MemLp (fun v : E3N (n + 1) => g₁ (evalE3N k v) * g₂ (succAboveE3N k v)) 2 volume := by
  have hprod : MemLp (fun p : EuclideanSpace ℝ (Fin 3) × E3N n => g₁ p.1 * g₂ p.2) 2 (volume.prod volume) :=
    (memLp_two_iff_integrable_sq_norm ((Lp.aestronglyMeasurable g₁).comp_fst.mul
      (Lp.aestronglyMeasurable g₂).comp_snd)).mpr
      (((Lp.memLp g₁).norm.integrable_sq.mul_prod (Lp.memLp g₂).norm.integrable_sq).congr
        (ae_of_all _ fun p => by simp only [Pi.mul_apply, norm_mul, mul_pow]))
  exact hprod.comp_measurePreserving (measurePreserving_splitE3N k)

def tensorE3N {n : ℕ} (k : Fin (n + 1))
    (g₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (g₂ : Lp ℂ 2 (volume : Measure (E3N n))) :
    Lp ℂ 2 (volume : Measure (E3N (n + 1))) :=
  (memLp_tensorE3N k g₁ g₂).toLp _

lemma tensorE3N_coeFn {n : ℕ} (k : Fin (n + 1))
    (g₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (g₂ : Lp ℂ 2 (volume : Measure (E3N n))) :
    (tensorE3N k g₁ g₂ : E3N (n + 1) → ℂ) =ᵐ[volume]
      fun v => g₁ (evalE3N k v) * g₂ (succAboveE3N k v) :=
  (memLp_tensorE3N k g₁ g₂).coeFn_toLp

private lemma norm_tensorE3N {n : ℕ} (k : Fin (n + 1))
    (g₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (g₂ : Lp ℂ 2 (volume : Measure (E3N n))) :
    ‖tensorE3N k g₁ g₂‖ = ‖g₁‖ * ‖g₂‖ := by
  have hsq : ‖tensorE3N k g₁ g₂‖ ^ 2 = (‖g₁‖ * ‖g₂‖) ^ 2 := by
    rw [lp_norm_sq_eq_integral', mul_pow, lp_norm_sq_eq_integral', lp_norm_sq_eq_integral']
    have h1 : ∫ v : E3N (n + 1), ‖tensorE3N k g₁ g₂ v‖ ^ 2 =
        ∫ v : E3N (n + 1), ‖g₁ (evalE3N k v)‖ ^ 2 * ‖g₂ (succAboveE3N k v)‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [tensorE3N_coeFn k g₁ g₂] with v hv; rw [hv, norm_mul, mul_pow]
    rw [h1, ← (measurePreserving_splitE3N k).symm.integral_comp (splitE3N k).symm.measurableEmbedding]
    have heq : (fun p : EuclideanSpace ℝ (Fin 3) × E3N n =>
        ‖g₁ (evalE3N k ((splitE3N k).symm p))‖ ^ 2 * ‖g₂ (succAboveE3N k ((splitE3N k).symm p))‖ ^ 2) =
        fun p => ‖g₁ p.1‖ ^ 2 * ‖g₂ p.2‖ ^ 2 := funext fun p => by
      have h1' : evalE3N k ((splitE3N k).symm p) = p.1 := congr_arg Prod.fst ((splitE3N k).apply_symm_apply p)
      have h2' : succAboveE3N k ((splitE3N k).symm p) = p.2 := congr_arg Prod.snd ((splitE3N k).apply_symm_apply p)
      rw [h1', h2']
    rw [heq]
    exact integral_prod_mul (f := fun x : EuclideanSpace ℝ (Fin 3) => ‖g₁ x‖ ^ 2) (g := fun y : E3N n => ‖g₂ y‖ ^ 2)
  nlinarith [norm_nonneg (tensorE3N k g₁ g₂), mul_nonneg (norm_nonneg g₁) (norm_nonneg g₂)]

private lemma tensorE3N_sub_left {n : ℕ} (k : Fin (n + 1)) (a b : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))))
    (g₂ : Lp ℂ 2 (volume : Measure (E3N n))) : tensorE3N k (a - b) g₂ = tensorE3N k a g₂ - tensorE3N k b g₂ := Lp.ext (by
  filter_upwards [tensorE3N_coeFn k (a - b) g₂, Lp.coeFn_sub (tensorE3N k a g₂) (tensorE3N k b g₂),
    tensorE3N_coeFn k a g₂, tensorE3N_coeFn k b g₂,
    ((Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).comp
      (measurePreserving_splitE3N k).quasiMeasurePreserving).ae_eq_comp (Lp.coeFn_sub a b)] with v h1 h2 h3 h4 h5
  simp only [Function.comp_apply] at h5
  rw [h1, h2, Pi.sub_apply, h3, h4, show (a - b) (evalE3N k v) = a (evalE3N k v) - b (evalE3N k v) from h5, sub_mul])

private lemma tensorE3N_sub_right {n : ℕ} (k : Fin (n + 1)) (g₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))))
    (a b : Lp ℂ 2 (volume : Measure (E3N n))) : tensorE3N k g₁ (a - b) = tensorE3N k g₁ a - tensorE3N k g₁ b := Lp.ext (by
  filter_upwards [tensorE3N_coeFn k g₁ (a - b), Lp.coeFn_sub (tensorE3N k g₁ a) (tensorE3N k g₁ b),
    tensorE3N_coeFn k g₁ a, tensorE3N_coeFn k g₁ b,
    ((Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).comp
      (measurePreserving_splitE3N k).quasiMeasurePreserving).ae_eq_comp (Lp.coeFn_sub a b)] with v h1 h2 h3 h4 h5
  simp only [Function.comp_apply] at h5
  rw [h1, h2, Pi.sub_apply, h3, h4, show (a - b) (succAboveE3N k v) = a (succAboveE3N k v) - b (succAboveE3N k v) from h5, mul_sub])

private lemma ball_trunc_tendsto {ι : Type*} [Fintype ι] (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι))) :
    ∃ fn : ℕ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ ι)),
      (∀ r, Integrable (fn r : EuclideanSpace ℝ ι → ℂ) volume) ∧ Tendsto fn atTop (𝓝 f) := by
  have hmem (r : ℕ) : MemLp ((Metric.closedBall (0 : EuclideanSpace ℝ ι) r).indicator f) 2 volume :=
    (Lp.memLp f).indicator measurableSet_closedBall
  refine ⟨fun r => (hmem r).toLp _, fun r => ?_, ?_⟩
  · have hfin : volume (Metric.closedBall (0 : EuclideanSpace ℝ ι) r) < ⊤ :=
      isCompact_closedBall (0 : EuclideanSpace ℝ ι) r |>.measure_lt_top
    have hint1 : Integrable ((Metric.closedBall (0 : EuclideanSpace ℝ ι) r).indicator f) volume := by
      rw [integrable_indicator_iff measurableSet_closedBall]
      have : IsFiniteMeasure (volume.restrict (Metric.closedBall (0 : EuclideanSpace ℝ ι) r)) :=
        ⟨by rw [Measure.restrict_apply_univ]; exact hfin⟩
      exact ((Lp.memLp f).restrict (Metric.closedBall (0 : EuclideanSpace ℝ ι) r)).integrable one_le_two
    exact hint1.congr (hmem r).coeFn_toLp.symm
  · refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have hsq : Tendsto (fun r : ℕ => ‖(hmem r).toLp _ - f‖ ^ 2) atTop (𝓝 0) := by
      rw [show (0 : ℝ) = ∫ _ : EuclideanSpace ℝ ι, (0 : ℝ) by simp]
      have heq (r : ℕ) : ‖(hmem r).toLp _ - f‖ ^ 2 =
          ∫ x : EuclideanSpace ℝ ι, ‖(Metric.closedBall (0 : EuclideanSpace ℝ ι) r).indicator f x - f x‖ ^ 2 := by
        rw [lp_norm_sq_eq_integral']; refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_sub ((hmem r).toLp _) f, (hmem r).coeFn_toLp] with x hs hi
        rw [hs, Pi.sub_apply, hi]
      simp_rw [heq]
      refine tendsto_integral_of_dominated_convergence (fun x => ‖f x‖ ^ 2)
        (fun r => (((Lp.aestronglyMeasurable f).indicator measurableSet_closedBall).sub
          (Lp.aestronglyMeasurable f)).norm.pow 2) (Lp.memLp f).norm.integrable_sq
        (fun r => ae_of_all _ fun x => by by_cases hS : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ ι) r <;> simp [hS])
        (ae_of_all _ fun x => tendsto_atTop_of_eventually_const (i₀ := Nat.ceil ‖x‖) fun r hr => by
          rw [Set.indicator_of_mem (Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (Nat.le_ceil _).trans (Nat.cast_le.mpr hr))),
            sub_self, norm_zero, zero_pow two_ne_zero])
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using Real.continuous_sqrt.continuousAt.tendsto.comp hsq

/-- `L²` Fourier transform of a tensor product equals the tensor product of `L²` Fourier transforms. -/
theorem lp_fourier_tensorE3N {n : ℕ} (k : Fin (n + 1))
    (g₁ : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (g₂ : Lp ℂ 2 (volume : Measure (E3N n))) :
    Lp.fourierTransformₗᵢ (E := E3N (n + 1)) ℂ (tensorE3N k g₁ g₂) =
      tensorE3N k (Lp.fourierTransformₗᵢ (E := EuclideanSpace ℝ (Fin 3)) ℂ g₁)
        (Lp.fourierTransformₗᵢ (E := E3N n) ℂ g₂) := by
  have hint_case (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) (v : Lp ℂ 2 (volume : Measure (E3N n)))
      (hu : Integrable (u : EuclideanSpace ℝ (Fin 3) → ℂ) volume) (hv : Integrable (v : E3N n → ℂ) volume) :
      Lp.fourierTransformₗᵢ (E := E3N (n + 1)) ℂ (tensorE3N k u v) =
        tensorE3N k (Lp.fourierTransformₗᵢ _ ℂ u) (Lp.fourierTransformₗᵢ _ ℂ v) := by
    have huv_int : Integrable (fun x : E3N (n + 1) => u (evalE3N k x) * v (succAboveE3N k x)) volume :=
      ((measurePreserving_splitE3N k).integrable_comp_emb (splitE3N k).measurableEmbedding).mpr (hu.mul_prod hv)
    have hFuv := lp_fourier_coeFn_of_integrable huv_int (memLp_tensorE3N k u v)
    have hFu : (Lp.fourierTransformₗᵢ _ ℂ u : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[volume] 𝓕 (u : EuclideanSpace ℝ (Fin 3) → ℂ) := by
      conv_lhs => rw [← Lp.toLp_coeFn u (Lp.memLp u)]
      exact lp_fourier_coeFn_of_integrable hu (Lp.memLp u)
    have hFv : (Lp.fourierTransformₗᵢ _ ℂ v : E3N n → ℂ) =ᵐ[volume] 𝓕 (v : E3N n → ℂ) := by
      conv_lhs => rw [← Lp.toLp_coeFn v (Lp.memLp v)]
      exact lp_fourier_coeFn_of_integrable hv (Lp.memLp v)
    have hpt (ξ : E3N (n + 1)) : 𝓕 (fun x : E3N (n + 1) => u (evalE3N k x) * v (succAboveE3N k x)) ξ =
        𝓕 (u : EuclideanSpace ℝ (Fin 3) → ℂ) (evalE3N k ξ) * 𝓕 (v : E3N n → ℂ) (succAboveE3N k ξ) := by
      rw [Real.fourier_eq', Real.fourier_eq', Real.fourier_eq',
        ← (measurePreserving_splitE3N k).symm.integral_comp (splitE3N k).symm.measurableEmbedding]
      have heq_f : (fun p : EuclideanSpace ℝ (Fin 3) × E3N n =>
          Complex.exp (↑(-2 * Real.pi * ⟪(splitE3N k).symm p, ξ⟫_ℝ) * I) •
            (u (evalE3N k ((splitE3N k).symm p)) * v (succAboveE3N k ((splitE3N k).symm p)))) =
          fun p => (Complex.exp (↑(-2 * Real.pi * ⟪p.1, evalE3N k ξ⟫_ℝ) * I) • u p.1) *
            (Complex.exp (↑(-2 * Real.pi * ⟪p.2, succAboveE3N k ξ⟫_ℝ) * I) • v p.2) := funext fun p => by
        have h1' : evalE3N k ((splitE3N k).symm p) = p.1 := congr_arg Prod.fst ((splitE3N k).apply_symm_apply p)
        have h2' : succAboveE3N k ((splitE3N k).symm p) = p.2 := congr_arg Prod.snd ((splitE3N k).apply_symm_apply p)
        rw [inner_splitE3N k, h1', h2', smul_eq_mul, smul_eq_mul, smul_eq_mul,
          mul_mul_mul_comm, ← Complex.exp_add]; congr 2; push_cast; ring
      rw [heq_f]
      exact integral_prod_mul (f := fun x => Complex.exp (↑(-2 * Real.pi * ⟪x, evalE3N k ξ⟫_ℝ) * I) • u x)
        (g := fun y => Complex.exp (↑(-2 * Real.pi * ⟪y, succAboveE3N k ξ⟫_ℝ) * I) • v y)
    apply Lp.ext
    filter_upwards [hFuv, tensorE3N_coeFn k (Lp.fourierTransformₗᵢ _ ℂ u) (Lp.fourierTransformₗᵢ _ ℂ v),
      ((Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).comp
        (measurePreserving_splitE3N k).quasiMeasurePreserving).ae_eq_comp hFu,
      ((Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).comp
        (measurePreserving_splitE3N k).quasiMeasurePreserving).ae_eq_comp hFv] with ξ h1 h2 h3 h4
    simp only [Function.comp_apply] at h3 h4
    exact h1.trans ((hpt ξ).trans ((congr_arg₂ (· * ·) h3.symm h4.symm).trans h2.symm))
  have hcont_l (v : Lp ℂ 2 (volume : Measure (E3N n))) :
      Continuous fun u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3))) => tensorE3N k u v :=
    Metric.continuous_iff.mpr fun u ε hε => ⟨ε / (‖v‖ + 1), by positivity, fun u' hu' => by
      rw [dist_eq_norm, ← tensorE3N_sub_left, norm_tensorE3N]
      rw [dist_eq_norm] at hu'
      calc ‖u' - u‖ * ‖v‖ < (ε / (‖v‖ + 1)) * (‖v‖ + 1) := by
            have := norm_nonneg v; nlinarith [div_pos hε (by positivity : 0 < ‖v‖ + 1)]
        _ = ε := div_mul_cancel₀ ε (by positivity)⟩
  have hcont_r (u : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin 3)))) :
      Continuous fun v : Lp ℂ 2 (volume : Measure (E3N n)) => tensorE3N k u v :=
    Metric.continuous_iff.mpr fun v ε hε => ⟨ε / (‖u‖ + 1), by positivity, fun v' hv' => by
      rw [dist_eq_norm, ← tensorE3N_sub_right, norm_tensorE3N]
      rw [dist_eq_norm] at hv'
      calc ‖u‖ * ‖v' - v‖ < (‖u‖ + 1) * (ε / (‖u‖ + 1)) := by
            have := norm_nonneg u; nlinarith [div_pos hε (by positivity : 0 < ‖u‖ + 1)]
        _ = ε := mul_div_cancel₀ ε (by positivity)⟩
  obtain ⟨uSeq, huInt, huLim⟩ := ball_trunc_tendsto g₁
  obtain ⟨vSeq, hvInt, hvLim⟩ := ball_trunc_tendsto g₂
  have hstep1 (r : ℕ) : Lp.fourierTransformₗᵢ (E := E3N (n + 1)) ℂ (tensorE3N k (uSeq r) g₂) =
      tensorE3N k (Lp.fourierTransformₗᵢ _ ℂ (uSeq r)) (Lp.fourierTransformₗᵢ _ ℂ g₂) :=
    tendsto_nhds_unique
      (((Lp.fourierTransformₗᵢ (E := E3N (n + 1)) ℂ).continuous.comp (hcont_r (uSeq r))).continuousAt.tendsto.comp hvLim)
      ((((hcont_r (Lp.fourierTransformₗᵢ _ ℂ (uSeq r))).comp
        (Lp.fourierTransformₗᵢ (E := E3N n) ℂ).continuous).continuousAt.tendsto.comp hvLim).congr fun s =>
          (hint_case (uSeq r) (vSeq s) (huInt r) (hvInt s)).symm)
  exact tendsto_nhds_unique
    (((Lp.fourierTransformₗᵢ (E := E3N (n + 1)) ℂ).continuous.comp (hcont_l g₂)).continuousAt.tendsto.comp huLim)
    ((((hcont_l (Lp.fourierTransformₗᵢ _ ℂ g₂)).comp
      (Lp.fourierTransformₗᵢ (E := EuclideanSpace ℝ (Fin 3)) ℂ).continuous).continuousAt.tendsto.comp huLim).congr fun r =>
        (hstep1 r).symm)

/-- **Creation Operator in Fourier–Rapidity Space:**
`ℱ_{n+1} (a†(ψ) f) = (n + 1)^{-1/2} ∑_{k : Fin (n+1)} tensorE3N k (ℱ₁ ψ) (ℱ_n f)`. -/
theorem rapidityFourierN_createSector {m : ℝ} (hm : 0 < m) {n : ℕ}
    (ψ : Lp ℂ 2 (onShellMeasure m)) (f : SectorLp (onShellMeasure m) true n) :
    rapidityFourierN hm (n + 1) (createSector (onShellMeasure m) true ψ f).1 =
      (((Real.sqrt (n + 1) : ℝ)⁻¹ : ℝ) : ℂ) •
        ∑ k : Fin (n + 1), tensorE3N k (rapidityFourier1 hm ψ) (rapidityFourierN hm n f.1) := by
  have hrap : rapidityLpEquivN hm (n + 1) (createSector (onShellMeasure m) true ψ f).1 =
      (((Real.sqrt (n + 1) : ℝ)⁻¹ : ℝ) : ℂ) •
        ∑ k : Fin (n + 1), tensorE3N k (rapidityLpEquiv hm ψ) (rapidityLpEquivN hm n f.1) := by
    apply Lp.ext
    have hfin : ∀ s : Finset (Fin (n + 1)),
        (((∑ k ∈ s, tensorE3N k (rapidityLpEquiv hm ψ) (rapidityLpEquivN hm n f.1) :
          Lp ℂ 2 (volume : Measure (E3N (n + 1)))) : E3N (n + 1) → ℂ)) =ᵐ[volume]
          fun v => ∑ k ∈ s, (rapidityLpEquiv hm ψ (evalE3N k v)) * (rapidityLpEquivN hm n f.1 (succAboveE3N k v)) := fun s => by
      induction s using Finset.induction_on with
      | empty =>
        filter_upwards [Lp.coeFn_zero ℂ 2 (volume : Measure (E3N (n + 1)))] with v _
        simp [Finset.sum_empty]
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        filter_upwards [Lp.coeFn_add (tensorE3N a (rapidityLpEquiv hm ψ) (rapidityLpEquivN hm n f.1)) _,
          tensorE3N_coeFn a (rapidityLpEquiv hm ψ) (rapidityLpEquivN hm n f.1), ih] with v hadd ha1 hs1
        rw [hadd, Pi.add_apply, ha1, hs1, Finset.sum_insert ha]
    have hcreate_ae : (createSector (onShellMeasure m) true ψ f).1 =ᵐ[prodMeasure (onShellMeasure m) (n + 1)]
        createRaw (onShellMeasure m) true ψ f.1 := by
      dsimp only [createSector, LinearMap.coe_mk, AddHom.coe_mk]; exact MemLp.coeFn_toLp _
    filter_upwards [rapidityLpEquivN_coeFn hm (n + 1) (createSector (onShellMeasure m) true ψ f).1,
      Lp.coeFn_smul (((Real.sqrt (n + 1) : ℝ)⁻¹ : ℝ) : ℂ)
        (∑ k : Fin (n + 1), tensorE3N k (rapidityLpEquiv hm ψ) (rapidityLpEquivN hm n f.1)),
      hfin Finset.univ,
      ae_of_smul_measure (by positivity : (0 : ℝ) < (1 / 2 : ℝ) ^ (n + 1))
        ((measurePreserving_rapidityToMomN hm (n + 1)).quasiMeasurePreserving.ae_eq_comp hcreate_ae),
      ae_all_iff.mpr fun k : Fin (n + 1) =>
        ((Measure.quasiMeasurePreserving_fst (μ := volume) (ν := volume)).comp
          (measurePreserving_splitE3N k).quasiMeasurePreserving).ae_eq_comp (rapidityLpEquiv_coeFn hm ψ),
      ae_all_iff.mpr fun k : Fin (n + 1) =>
        ((Measure.quasiMeasurePreserving_snd (μ := volume) (ν := volume)).comp
          (measurePreserving_splitE3N k).quasiMeasurePreserving).ae_eq_comp (rapidityLpEquivN_coeFn hm n f.1)] with
      v h1 hsm hsum hcr hψk hfk
    simp only [Function.comp_apply] at hcr hψk hfk
    rw [h1, hcr, hsm, Pi.smul_apply, hsum, smul_eq_mul]
    unfold createRaw; simp only [statSign, ↓reduceIte, one_pow, one_mul]
    rw [mul_left_comm, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hψk' : (rapidityLpEquiv hm ψ) (evalE3N k v) =
        ((Real.sqrt (1 / 2) : ℝ) : ℂ) * ψ (rapidityToMom m (evalE3N k v)) := hψk k
    have hfk' : (rapidityLpEquivN hm n f.1) (succAboveE3N k v) =
        ((Real.sqrt ((1 / 2 : ℝ) ^ n) : ℝ) : ℂ) * f.1 (rapidityToMomN m n (succAboveE3N k v)) := hfk k
    have harg1 : rapidityToMomN m (n + 1) v k = rapidityToMom m (evalE3N k v) := rfl
    have harg2 : rapidityToMomN m (n + 1) v ∘ k.succAbove = rapidityToMomN m n (succAboveE3N k v) :=
      funext fun _ => rfl
    rw [hψk', hfk', harg1, harg2]
    have hsqrt : Real.sqrt ((1 / 2 : ℝ) ^ (n + 1)) = Real.sqrt (1 / 2) * Real.sqrt ((1 / 2 : ℝ) ^ n) := by
      rw [pow_succ', Real.sqrt_mul (by norm_num)]
    rw [hsqrt]; push_cast; ring
  change Lp.fourierTransformₗᵢ (E := E3N (n + 1)) ℂ (rapidityLpEquivN hm (n + 1) _) = _
  rw [hrap, map_smul, map_sum]
  congr 1; refine Finset.sum_congr rfl fun k _ => lp_fourier_tensorE3N k _ _

end
end SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
