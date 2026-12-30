/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder.StandardReehSchliederCore
import SymmetryPhysics.Spacetime.Wightman.PureWightmanFreeScalar4D
import SymmetryPhysics.Spacetime.Wightman.FreeScalarReehSchliederCyclicity4D

/-!
# Universal Fock-Space Sector Bounds & 4D Free Massive Klein–Gordon `StandardWightmanField4D`

1. **Universal Fock-Space Sector Norm Bounds (`norm_createSector_le`, `norm_annihilSector_le`):**
   Proves `‖createSector μ isBoson ψ f‖ ≤ √(n + 1) · ‖ψ‖ · ‖f‖` and
   `‖annihilSector μ isBoson ψ g‖ ≤ √(n + 1) · ‖ψ‖ · ‖g‖` for any `SigmaFinite` measure `μ` and
   `isBoson : Bool`.
2. **4D Free Massive Klein–Gordon (`freeScalarStandardWightmanField`):**
   Proves strong domain Schwartz continuity on every finite-particle vector in `bosonicFockDomain m`,
   global pure-field vacuum cyclicity directly from bosonic Fock-space completeness (non-circular),
   and all-pair operator spacelike commutativity (`freeScalarPureWightmanField_star_comm`).
-/

namespace SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
open MeasureTheory Filter Topology Metric Complex
open scoped Classical InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Universal Fock-Space Sector Norm Bounds -/

section FockSectorBounds
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]

lemma norm_createSector_le (isBoson : Bool) {n : ℕ} (ψ : Lp ℂ 2 μ)
    (f : SectorLp μ isBoson n) :
    ‖(createSector μ isBoson ψ f).1‖ ≤ Real.sqrt (n + 1 : ℝ) * ‖ψ‖ * ‖f.1‖ := by
  have hterm_mem (k : Fin (n + 1)) :
      MemLp (fun x : Fin (n + 1) → X => statSign isBoson ^ k.val * (ψ (x k) * f.1 (x ∘ k.succAbove)))
        2 (prodMeasure μ (n + 1)) := by
    have hprod : MemLp (fun p : X × (Fin n → X) => ψ p.1 * f.1 p.2) 2 (μ.prod (prodMeasure μ n)) :=
      (memLp_two_iff_integrable_sq_norm
        (((Lp.aestronglyMeasurable ψ).comp_fst).mul ((Lp.aestronglyMeasurable f.1).comp_snd))).mpr
        (((Lp.memLp ψ).norm.integrable_sq.mul_prod (Lp.memLp f.1).norm.integrable_sq).congr
          (ae_of_all _ fun p => by simp only [Pi.mul_apply, norm_mul, mul_pow]))
    exact ((hprod.comp_measurePreserving
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) k)).ae_eq
      (ae_of_all _ fun _ => rfl)).const_mul _
  have hterm_norm (k : Fin (n + 1)) :
      ‖(hterm_mem k).toLp _‖ = ‖ψ‖ * ‖f.1‖ := by
    have hsq : ‖(hterm_mem k).toLp _‖ ^ 2 = (‖ψ‖ * ‖f.1‖) ^ 2 := by
      have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) ((hterm_mem k).toLp _) ((hterm_mem k).toLp _))
      rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) _ _)] at hi
      have hL : ‖(hterm_mem k).toLp _‖ ^ 2 = ∫ x, ‖(hterm_mem k).toLp _ x‖ ^ 2 ∂(prodMeasure μ (n + 1)) := by
        simpa only [inner_self_eq_norm_sq] using hi
      rw [hL]
      have hae : (fun x : Fin (n + 1) → X => ‖(hterm_mem k).toLp _ x‖ ^ 2) =ᵐ[prodMeasure μ (n + 1)]
          fun x => ‖ψ (x k)‖ ^ 2 * ‖f.1 (x ∘ k.succAbove)‖ ^ 2 :=
        (hterm_mem k).coeFn_toLp.mono fun x hx => by
          dsimp only
          rw [hx, norm_mul, norm_mul, norm_pow]
          have hs : ‖statSign isBoson‖ = 1 := by cases isBoson <;> simp [statSign]
          rw [hs, one_pow, one_mul, mul_pow]
      rw [integral_congr_ae hae]
      let mp := measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => μ) k
      have hmp_int : ∫ x : Fin (n + 1) → X, ‖ψ (x k)‖ ^ 2 * ‖f.1 (x ∘ k.succAbove)‖ ^ 2 ∂(prodMeasure μ (n + 1)) =
          ∫ p : X × (Fin n → X), ‖ψ p.1‖ ^ 2 * ‖f.1 p.2‖ ^ 2 ∂(μ.prod (prodMeasure μ n)) :=
        mp.integral_comp' (g := fun p : X × (Fin n → X) => ‖ψ p.1‖ ^ 2 * ‖f.1 p.2‖ ^ 2)
      rw [hmp_int, integral_prod_mul (f := fun q : X => ‖ψ q‖ ^ 2) (g := fun y : Fin n → X => ‖f.1 y‖ ^ 2)]
      have hψ_sq : ∫ q : X, ‖ψ q‖ ^ 2 ∂μ = ‖ψ‖ ^ 2 := by
        have h := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) ψ ψ)
        rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) ψ ψ)] at h
        simpa only [inner_self_eq_norm_sq] using h.symm
      have hf_sq : ∫ y : Fin n → X, ‖f.1 y‖ ^ 2 ∂(prodMeasure μ n) = ‖f.1‖ ^ 2 := by
        have h := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) f.1 f.1)
        rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) f.1 f.1)] at h
        simpa only [inner_self_eq_norm_sq] using h.symm
      rw [hψ_sq, hf_sq, mul_pow]
    exact (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq
  have hlp_eq : (createSector μ isBoson ψ f).1 =
      ((Real.sqrt (n + 1 : ℝ) : ℂ)⁻¹) • ∑ k : Fin (n + 1), (hterm_mem k).toLp _ := by
    apply Lp.ext
    have hraw_mem : MemLp (createRaw μ isBoson ψ f.1) 2 (prodMeasure μ (n + 1)) := by
      unfold createRaw
      exact ((memLp_finsetSum Finset.univ fun k _ => hterm_mem k).ae_eq
        (ae_of_all _ fun x => Finset.sum_congr rfl fun k _ => by ring)).const_mul _
    have hsum_coe : (⇑(∑ k : Fin (n + 1), (hterm_mem k).toLp _) : (Fin (n + 1) → X) → ℂ) =ᵐ[prodMeasure μ (n + 1)]
        fun x => ∑ k : Fin (n + 1), statSign isBoson ^ k.val * (ψ (x k) * f.1 (x ∘ k.succAbove)) := by
      have hgen : ∀ s : Finset (Fin (n + 1)),
          (⇑(∑ k ∈ s, (hterm_mem k).toLp _) : (Fin (n + 1) → X) → ℂ) =ᵐ[prodMeasure μ (n + 1)]
            fun x => ∑ k ∈ s, statSign isBoson ^ k.val * (ψ (x k) * f.1 (x ∘ k.succAbove)) := by
        intro s
        induction s using Finset.induction_on with
        | empty =>
          filter_upwards [Lp.coeFn_zero ℂ 2 (prodMeasure μ (n + 1))] with x hx
          simpa only [Finset.sum_empty, Pi.zero_apply] using hx
        | insert a s ha ih =>
          have hadd := Lp.coeFn_add ((hterm_mem a).toLp _) (∑ k ∈ s, (hterm_mem k).toLp _)
          have h1 : (∑ k ∈ insert a s, (hterm_mem k).toLp _) =
              (hterm_mem a).toLp _ + ∑ k ∈ s, (hterm_mem k).toLp _ := Finset.sum_insert ha
          rw [h1]
          filter_upwards [hadd, (hterm_mem a).coeFn_toLp, ih] with x hx1 hx2 hx3
          rw [hx1, Pi.add_apply, hx2, hx3, Finset.sum_insert ha]
      exact hgen Finset.univ
    filter_upwards [hraw_mem.coeFn_toLp,
      Lp.coeFn_smul ((Real.sqrt (n + 1 : ℝ) : ℂ)⁻¹) (∑ k : Fin (n + 1), (hterm_mem k).toLp _),
      hsum_coe] with x h1 h2 h3
    change (hraw_mem.toLp _) x = _
    rw [h1, h2, Pi.smul_apply, smul_eq_mul, h3]
    unfold createRaw
    congr 1; exact Finset.sum_congr rfl fun k _ => by ring
  rw [hlp_eq, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hsum_le : ‖∑ k : Fin (n + 1), (hterm_mem k).toLp _‖ ≤ ((n + 1 : ℕ) : ℝ) * (‖ψ‖ * ‖f.1‖) := by
    calc ‖∑ k : Fin (n + 1), (hterm_mem k).toLp _‖
        ≤ ∑ k : Fin (n + 1), ‖(hterm_mem k).toLp _‖ := norm_sum_le _ _
      _ = ∑ _k : Fin (n + 1), (‖ψ‖ * ‖f.1‖) := Finset.sum_congr rfl fun k _ => hterm_norm k
      _ = ((n + 1 : ℕ) : ℝ) * (‖ψ‖ * ‖f.1‖) := by simp
  have hsqrt_pos : 0 < Real.sqrt (n + 1 : ℝ) := Real.sqrt_pos.mpr (by positivity)
  have hsq : ((n + 1 : ℕ) : ℝ) = Real.sqrt (n + 1 : ℝ) * Real.sqrt (n + 1 : ℝ) := by
    push_cast; exact (Real.mul_self_sqrt (by positivity)).symm
  calc (Real.sqrt (n + 1 : ℝ))⁻¹ * ‖∑ k : Fin (n + 1), (hterm_mem k).toLp _‖
      ≤ (Real.sqrt (n + 1 : ℝ))⁻¹ * (((n + 1 : ℕ) : ℝ) * (‖ψ‖ * ‖f.1‖)) :=
        mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr hsqrt_pos.le)
    _ = Real.sqrt (n + 1 : ℝ) * ‖ψ‖ * ‖f.1‖ := by rw [hsq]; field_simp [hsqrt_pos.ne']

lemma norm_annihilSector_le (isBoson : Bool) {n : ℕ} (ψ : Lp ℂ 2 μ)
    (g : SectorLp μ isBoson (n + 1)) :
    ‖(annihilSector μ isBoson ψ g).1‖ ≤ Real.sqrt (n + 1 : ℝ) * ‖ψ‖ * ‖g.1‖ := by
  set u := annihilSector μ isBoson ψ g
  by_cases hu : u.1 = 0
  · rw [hu, norm_zero]; positivity
  · have hinner : ⟪u.1, u.1⟫_ℂ = ⟪(createSector μ isBoson ψ u).1, g.1⟫_ℂ :=
      (inner_createSector_left μ isBoson ψ u g).symm
    have hnorm_sq : ‖u.1‖ ^ 2 ≤ ‖(createSector μ isBoson ψ u).1‖ * ‖g.1‖ := by
      have h1 : ‖u.1‖ ^ 2 = ‖⟪u.1, u.1⟫_ℂ‖ := by
        rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal, abs_of_nonneg (norm_nonneg _)]
      rw [h1, hinner]
      exact norm_inner_le_norm _ _
    have hcr := norm_createSector_le μ isBoson ψ u
    have hpos : 0 < ‖u.1‖ := norm_pos_iff.mpr hu
    have hmul : ‖u.1‖ * ‖u.1‖ ≤ (Real.sqrt (n + 1 : ℝ) * ‖ψ‖ * ‖g.1‖) * ‖u.1‖ := by
      calc ‖u.1‖ * ‖u.1‖ = ‖u.1‖ ^ 2 := (sq _).symm
        _ ≤ ‖(createSector μ isBoson ψ u).1‖ * ‖g.1‖ := hnorm_sq
        _ ≤ (Real.sqrt (n + 1 : ℝ) * ‖ψ‖ * ‖u.1‖) * ‖g.1‖ :=
            mul_le_mul_of_nonneg_right hcr (norm_nonneg _)
        _ = (Real.sqrt (n + 1 : ℝ) * ‖ψ‖ * ‖g.1‖) * ‖u.1‖ := by ring
    exact le_of_mul_le_mul_right hmul hpos

end FockSectorBounds

/-! ### Section 2: 4D Free Massive Klein–Gordon `StandardWightmanField4D` Instance -/

private lemma norm_boson_fockDomEmbed_create_le {m : ℝ} (ψ : Lp ℂ 2 (onShellMeasure m))
    (Φ : BosonicFockDom m) :
    ‖fockDomEmbed m (bosonCreate m ψ Φ)‖ ≤
      (∑ n ∈ Φ.support, Real.sqrt (n + 1 : ℝ) * ‖(Φ n).1‖) * ‖ψ‖ := by
  have hsingle (n : ℕ) (f : SectorLp (onShellMeasure m) true n) :
      ‖fockDomEmbed m (bosonCreate m ψ (DFinsupp.single n f))‖ ≤
        Real.sqrt (n + 1 : ℝ) * ‖f.1‖ * ‖ψ‖ := by
    rw [createOp_single]
    have hnorm : ‖fockDomEmbed m (DFinsupp.single (n + 1) (createSector (onShellMeasure m) true ψ f))‖ =
        ‖(createSector (onShellMeasure m) true ψ f).1‖ := by
      have hsq : ‖fockDomEmbed m (DFinsupp.single (n + 1) (createSector (onShellMeasure m) true ψ f))‖ ^ 2 =
          ‖(createSector (onShellMeasure m) true ψ f).1‖ ^ 2 := by
        have h1 := congr_arg Complex.re (fockDomEmbed_inner m
          (DFinsupp.single (n + 1) (createSector (onShellMeasure m) true ψ f))
          (DFinsupp.single (n + 1) (createSector (onShellMeasure m) true ψ f)))
        rw [fockInner_single_same] at h1
        simpa only [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] using h1
      exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rw [hnorm]
    exact (norm_createSector_le (onShellMeasure m) true ψ f).trans_eq (by ring)
  have hsum : Φ = ∑ n ∈ Φ.support, DFinsupp.single n (Φ n) := (DFinsupp.sum_single (f := Φ)).symm
  conv_lhs => rw [hsum, map_sum, map_sum]
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => hsingle n (Φ n))

private lemma norm_boson_fockDomEmbed_annihil_le {m : ℝ} (ψ : Lp ℂ 2 (onShellMeasure m))
    (Φ : BosonicFockDom m) :
    ‖fockDomEmbed m (bosonAnnihil m ψ Φ)‖ ≤
      (∑ n ∈ Φ.support, Real.sqrt (n : ℝ) * ‖(Φ n).1‖) * ‖ψ‖ := by
  have hsingle (n : ℕ) (f : SectorLp (onShellMeasure m) true n) :
      ‖fockDomEmbed m (bosonAnnihil m ψ (DFinsupp.single n f))‖ ≤
        Real.sqrt (n : ℝ) * ‖f.1‖ * ‖ψ‖ := by
    cases n with
    | zero => rw [annihilOp_single_zero, map_zero, norm_zero]; positivity
    | succ k =>
      rw [annihilOp_single_succ]
      have hnorm : ‖fockDomEmbed m (DFinsupp.single k (annihilSector (onShellMeasure m) true ψ f))‖ =
          ‖(annihilSector (onShellMeasure m) true ψ f).1‖ := by
        have hsq : ‖fockDomEmbed m (DFinsupp.single k (annihilSector (onShellMeasure m) true ψ f))‖ ^ 2 =
            ‖(annihilSector (onShellMeasure m) true ψ f).1‖ ^ 2 := by
          have h1 := congr_arg Complex.re (fockDomEmbed_inner m
            (DFinsupp.single k (annihilSector (onShellMeasure m) true ψ f))
            (DFinsupp.single k (annihilSector (onShellMeasure m) true ψ f)))
          rw [fockInner_single_same] at h1
          simpa only [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] using h1
        exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
      rw [hnorm]
      simpa only [Nat.cast_add, Nat.cast_one] using
        (norm_annihilSector_le (onShellMeasure m) true ψ f).trans_eq (by ring)
  have hsum : Φ = ∑ n ∈ Φ.support, DFinsupp.single n (Φ n) := (DFinsupp.sum_single (f := Φ)).symm
  conv_lhs => rw [hsum, map_sum, map_sum]
  rw [Finset.sum_mul]
  exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ => hsingle n (Φ n))

/-- Strong domain Schwartz continuity of the 4D free massive Klein–Gordon field on every
finite-particle vector `ψ : bosonicFockDomain m`. -/
theorem freeScalarDomainOp_domain_continuous {m : ℝ} (hm : 0 < m) (ψ : bosonicFockDomain m) :
    Continuous fun f : TestFn4D => (freeScalarDomainOp hm f ψ : BosonicFockHilbert m) := by
  let L : TestFn4D →ₗ[ℂ] BosonicFockHilbert m :=
    { toFun := fun f => (freeScalarDomainOp hm f ψ : BosonicFockHilbert m)
      map_add' := fun f g => by
        have h := LinearMap.congr_fun ((freeScalarDomainOpLM hm).map_add f g) ψ
        exact congr_arg Subtype.val h
      map_smul' := fun c f => by
        have h := LinearMap.congr_fun ((freeScalarDomainOpLM hm).map_smul c f) ψ
        exact congr_arg Subtype.val h }
  refine continuous_of_continuousAt_zero L.toAddMonoidHom ?_
  rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
  let Φ : BosonicFockDom m := (fockDomEquiv m).symm ψ
  let C₁ : ℝ := ∑ n ∈ Φ.support, Real.sqrt (n : ℝ) * ‖(Φ n).1‖
  let C₂ : ℝ := ∑ n ∈ Φ.support, Real.sqrt (n + 1 : ℝ) * ‖(Φ n).1‖
  have hpos_norm (f : TestFn4D) :
      ‖posShellLp hm (schwartzToFreeTestFn hm f)‖ =
        ‖(freeScalarDomainOp hm f ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)‖ := by
    have hvac_eq : (freeScalarDomainOp hm f ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m) =
        fockDomEmbed m (bosonCreate m (posShellLp hm (schwartzToFreeTestFn hm f)) (bosonVac m)) := by
      have hsymm : (fockDomEquiv m).symm ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ = bosonVac m :=
        fockDomEmbed_injective m (congr_arg Subtype.val ((fockDomEquiv m).apply_symm_apply _))
      change fockDomEmbed m (freeScalarField hm (schwartzToFreeTestFn hm f) ((fockDomEquiv m).symm _)) = _
      rw [hsymm]; simp [freeScalarField, bosonAnnihil, bosonVac]
    have hsq : ‖(freeScalarDomainOp hm f ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)‖ ^ 2 =
        ‖posShellLp hm (schwartzToFreeTestFn hm f)‖ ^ 2 := by
      rw [hvac_eq]
      have h := congr_arg Complex.re (fockDomEmbed_inner m
        (bosonCreate m (posShellLp hm (schwartzToFreeTestFn hm f)) (bosonVac m))
        (bosonCreate m (posShellLp hm (schwartzToFreeTestFn hm f)) (bosonVac m)))
      rw [fockInner_create_vac_create_vac] at h
      simpa only [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] using h
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.symm
  have hbound (f : TestFn4D) :
      ‖L f‖ ≤ C₁ * ‖(freeScalarDomainOp hm (conjTestFn f) ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)‖ +
        C₂ * ‖(freeScalarDomainOp hm f ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)‖ := by
    have hL : L f = fockDomEmbed m (bosonAnnihil m (negShellLp hm (schwartzToFreeTestFn hm f)) Φ) +
        fockDomEmbed m (bosonCreate m (posShellLp hm (schwartzToFreeTestFn hm f)) Φ) :=
      (fockDomEmbed m).map_add
        (bosonAnnihil m (negShellLp hm (schwartzToFreeTestFn hm f)) Φ)
        (bosonCreate m (posShellLp hm (schwartzToFreeTestFn hm f)) Φ)
    have hneg_eq : ‖negShellLp hm (schwartzToFreeTestFn hm f)‖ =
        ‖(freeScalarDomainOp hm (conjTestFn f) ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)‖ :=
      hpos_norm (conjTestFn f)
    calc ‖L f‖
        = ‖fockDomEmbed m (bosonAnnihil m (negShellLp hm (schwartzToFreeTestFn hm f)) Φ) +
            fockDomEmbed m (bosonCreate m (posShellLp hm (schwartzToFreeTestFn hm f)) Φ)‖ := congr_arg norm hL
      _ ≤ ‖fockDomEmbed m (bosonAnnihil m (negShellLp hm (schwartzToFreeTestFn hm f)) Φ)‖ +
            ‖fockDomEmbed m (bosonCreate m (posShellLp hm (schwartzToFreeTestFn hm f)) Φ)‖ := norm_add_le _ _
      _ ≤ C₁ * ‖negShellLp hm (schwartzToFreeTestFn hm f)‖ +
            C₂ * ‖posShellLp hm (schwartzToFreeTestFn hm f)‖ :=
          add_le_add (norm_boson_fockDomEmbed_annihil_le _ Φ) (norm_boson_fockDomEmbed_create_le _ Φ)
      _ = C₁ * ‖(freeScalarDomainOp hm (conjTestFn f) ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)‖ +
            C₂ * ‖(freeScalarDomainOp hm f ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)‖ :=
          congr_arg₂ (· + ·) (congr_arg (C₁ * ·) hneg_eq) (congr_arg (C₂ * ·) (hpos_norm f))
  have htend_vac : Tendsto (fun f : TestFn4D =>
      ‖(freeScalarDomainOp hm f ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)‖)
      (𝓝 0) (𝓝 0) := by
    have h0 : (freeScalarDomainOp hm 0 ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m) = 0 :=
      congr_arg Subtype.val (LinearMap.congr_fun ((freeScalarDomainOpLM hm).map_zero) _)
    have hc : Continuous fun f : TestFn4D =>
        ‖(freeScalarDomainOp hm f ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)‖ :=
      continuous_norm.comp (freeScalarDomainOp_vac_continuous hm)
    simpa only [h0, norm_zero] using hc.tendsto 0
  have htend_conj : Tendsto (fun f : TestFn4D =>
      ‖(freeScalarDomainOp hm (conjTestFn f) ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)‖)
      (𝓝 0) (𝓝 0) := by
    have hc0 : conjTestFn 0 = 0 := by ext x; simp [conjTestFn_apply]
    exact htend_vac.comp (by simpa only [hc0] using continuous_conjTestFn.tendsto 0)
  have htend_rhs : Tendsto (fun f : TestFn4D =>
      C₁ * ‖(freeScalarDomainOp hm (conjTestFn f) ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)‖ +
        C₂ * ‖(freeScalarDomainOp hm f ⟨bosonicFockVac m, bosonicFockVac_mem_domain m⟩ : BosonicFockHilbert m)‖)
      (𝓝 0) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using (htend_conj.const_mul C₁).add (htend_vac.const_mul C₂)
  exact squeeze_zero (fun _ => norm_nonneg _) hbound htend_rhs

/-- Global pure-field vacuum cyclicity for `freeScalarPureWightmanField hm` derived directly from
bosonic Fock-space completeness (`freeScalar_global_translated_monomials_dense` on `Set.univ`). -/
theorem freeScalarPureWightmanField_global_pure_cyclic {m : ℝ} (hm : 0 < m) :
    Dense (Submodule.span ℂ
      (localPureFieldMonomials (freeScalarPureWightmanField hm) Set.univ) :
      Set (BosonicFockHilbert m)) := by
  have hfold : ∀ l : List (Fin 1 × TestFn4D),
      ((l.foldr (fun p u => (freeScalarWightmanField hm).field p.1 p.2 u)
        ⟨(freeScalarWightmanField hm).Ω, (freeScalarWightmanField hm).Ω_mem_domain⟩ :
        (freeScalarWightmanField hm).domain) : BosonicFockHilbert m) =
      (evalPureStarWord (freeScalarPureWightmanField hm) (l.map fun p => (false, p.1, p.2)) :
        BosonicFockHilbert m) := by
    intro l
    induction l with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.foldr_cons, List.map_cons, evalPureStarWord, pureFieldOrAdj,
        Bool.false_eq_true, ↓reduceIte]
      exact congr_arg (fun u => (freeScalarDomainOp hm p.2 u : BosonicFockHilbert m)) (Subtype.ext ih)
  have hdense := freeScalar_global_translated_monomials_dense hm isOpen_univ ⟨0, trivial⟩
  refine hdense.mono (Submodule.span_mono ?_)
  rintro _ ⟨n, α, f, a, _, _, rfl⟩
  refine ⟨List.ofFn fun k => (α k, poincareTestAct (poincareTrans (a k)) (f k)),
    fun _ _ => Set.subset_univ _, hfold _⟩

/-- **4D Free Massive Klein–Gordon `StandardWightmanField4D` Instance (`m > 0`).** -/
def freeScalarStandardWightmanField {m : ℝ} (hm : 0 < m) :
    StandardWightmanField4D scalarSpinorRep (BosonicFockHilbert m) where
  toPureWightmanField4D := freeScalarPureWightmanField hm
  field_weak_continuous := fun _ φ ψ => continuous_const.inner (freeScalarDomainOp_domain_continuous hm ψ)
  vacuum_cyclic := (freeScalarPureWightmanField_global_pure_cyclic hm).mono
    (Submodule.span_mono (by
      rintro _ ⟨l, hl, hv⟩
      exact ⟨l.map fun p => (false, p.1, p.2), fun p hp => by
        rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩; exact hl q hq, hv⟩))

/-- All-pair operator spacelike commutativity for `freeScalarPureWightmanField hm`. -/
theorem freeScalarPureWightmanField_star_comm {m : ℝ} (hm : 0 < m) :
    PureStarOpSpacelikeComm (freeScalarPureWightmanField hm) := by
  intro b₁ b₂ α β f g hsep ψ
  cases b₁ <;> cases b₂ <;> exact freeScalarPureWightmanField_comm hm α β f g hsep ψ

end
end SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
