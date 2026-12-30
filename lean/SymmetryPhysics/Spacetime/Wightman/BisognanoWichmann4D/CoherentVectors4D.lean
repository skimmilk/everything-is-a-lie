/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D.FockCore4D

/-!
# Coherent Vectors on `BosonicFockHilbert m`

Constructs coherent vectors `cohVec m g : BosonicFockHilbert m` and proves:

1. **Exponential Inner Product (`inner_cohVec`):**
   `⟪cohVec m g₁, cohVec m g₂⟫_ℂ = Complex.exp ⟪g₁, g₂⟫_ℂ`.
2. **Symmetry & Modular Covariance (`boostFock_cohVec`, `wedgeConjFock_cohVec`,
   `cohVec_mem_deltaHalfDomain`):** `U(Λ₁(t)) cohVec g = cohVec (u(Λ₁(t)) g)`,
   `J (cohVec g) = cohVec (j₁ g)`, and for `g ∈ dom(δ^{1/2})`,
   `cohVec g ∈ dom(Δ^{1/2})` with `Δ^{1/2} (cohVec g) = cohVec (δ^{1/2} g)`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D

open SymmetryPhysics.Spacetime.Wightman SymmetryPhysics.Spacetime.Symmetries
open SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Set
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal

noncomputable section

/-- `n`-particle coherent sector wavefunction `c_n(g) = (n!)^{-1/2} g^{\otimes n}`. -/
def cohSector (m : ℝ) (g : Lp ℂ 2 (onShellMeasure m)) :
    (n : ℕ) → SectorLp (onShellMeasure m) true n
  | 0 => vacSector (onShellMeasure m) true
  | n + 1 => ((((n + 1 : ℕ) : ℝ) : ℂ)⁻¹) • createSector (onShellMeasure m) true g (cohSector m g n)

lemma cohSector_coeFn (m : ℝ) (g : Lp ℂ 2 (onShellMeasure m)) (n : ℕ) :
    ((cohSector m g n).1 : (Fin n → (Fin 3 → ℝ)) → ℂ) =ᵐ[prodMeasure (onShellMeasure m) n]
      fun q => (((Real.sqrt (Nat.factorial n : ℝ) : ℝ) : ℂ)⁻¹) * ∏ k : Fin n, g (q k) := by
  induction n with
  | zero =>
    have hmem : MemLp (fun _ : Fin 0 → (Fin 3 → ℝ) => (1 : ℂ)) 2 (prodMeasure (onShellMeasure m) 0) :=
      memLp_const (1 : ℂ)
    filter_upwards [hmem.coeFn_toLp] with q hq
    change (hmem.toLp _ q) = _; rw [hq]; simp
  | succ n ih =>
    have hcr : (createSector (onShellMeasure m) true g (cohSector m g n)).1 =ᵐ[prodMeasure (onShellMeasure m) (n + 1)]
        createRaw (onShellMeasure m) true g (cohSector m g n).1 := by
      dsimp only [createSector, LinearMap.coe_mk, AddHom.coe_mk]; exact MemLp.coeFn_toLp _
    filter_upwards [Lp.coeFn_smul ((((n + 1 : ℕ) : ℝ) : ℂ)⁻¹) (createSector (onShellMeasure m) true g (cohSector m g n)).1,
      hcr, ae_all_iff.mpr fun k : Fin (n + 1) =>
        ((Measure.quasiMeasurePreserving_snd (μ := onShellMeasure m) (ν := prodMeasure (onShellMeasure m) n)).comp
          (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => onShellMeasure m) k).quasiMeasurePreserving).ae_eq_comp ih] with
      q hsm hcrq hih
    change ((((((n + 1 : ℕ) : ℝ) : ℂ)⁻¹) • (createSector (onShellMeasure m) true g (cohSector m g n)).1) : _ → ℂ) q = _
    rw [hsm, Pi.smul_apply, smul_eq_mul, hcrq]
    unfold createRaw; simp only [statSign, ↓reduceIte, one_pow, one_mul]
    have hsum : (∑ k : Fin (n + 1), g (q k) * (cohSector m g n).1 (q ∘ k.succAbove)) =
        (((n + 1 : ℕ) : ℝ) : ℂ) * ((((Real.sqrt (Nat.factorial n : ℝ) : ℝ) : ℂ)⁻¹) * ∏ j : Fin (n + 1), g (q j)) := by
      have hterm (k : Fin (n + 1)) : g (q k) * (cohSector m g n).1 (q ∘ k.succAbove) =
          (((Real.sqrt (Nat.factorial n : ℝ) : ℝ) : ℂ)⁻¹) * ∏ j : Fin (n + 1), g (q j) := by
        have hk : (cohSector m g n).1 (q ∘ k.succAbove) =
            (((Real.sqrt (Nat.factorial n : ℝ) : ℝ) : ℂ)⁻¹) * ∏ i : Fin n, g (q (k.succAbove i)) := hih k
        rw [hk, Fin.prod_univ_succAbove (fun j : Fin (n + 1) => g (q j)) k]; ring
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast; ring
    rw [hsum]
    have hne : (((n + 1 : ℕ) : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (by positivity)
    have hfac : Real.sqrt (Nat.factorial (n + 1) : ℝ) = Real.sqrt (n + 1 : ℝ) * Real.sqrt (Nat.factorial n : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Real.sqrt_mul (by positivity)]; push_cast; rfl
    rw [hfac]; push_cast; field_simp [hne]

private lemma integral_fin_prod_mul (m : ℝ) (g₁ g₂ : Lp ℂ 2 (onShellMeasure m)) (n : ℕ) :
    (∫ q : Fin n → (Fin 3 → ℝ), ∏ k : Fin n, (star (g₁ (q k)) * g₂ (q k)) ∂(prodMeasure (onShellMeasure m) n)) =
      ⟪g₁, g₂⟫_ℂ ^ n := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, pow_zero, integral_const]
    simp [Measure.real, prodMeasure]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => (Fin 3 → ℝ)) 0
    have hmp : MeasurePreserving e.symm ((onShellMeasure m).prod (prodMeasure (onShellMeasure m) n))
        (prodMeasure (onShellMeasure m) (n + 1)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => onShellMeasure m) 0).symm
    rw [← hmp.integral_comp e.symm.measurableEmbedding]
    have heq : (fun p : (Fin 3 → ℝ) × (Fin n → (Fin 3 → ℝ)) =>
        ∏ k : Fin (n + 1), (star (g₁ (e.symm p k)) * g₂ (e.symm p k))) =
        fun p => (star (g₁ p.1) * g₂ p.1) * ∏ i : Fin n, (star (g₁ (p.2 i)) * g₂ (p.2 i)) := funext fun p => by
      rw [Fin.prod_univ_succ]; simp [e]
    have hpm := integral_prod_mul (μ := onShellMeasure m) (ν := prodMeasure (onShellMeasure m) n)
      (fun x : Fin 3 → ℝ => star (g₁ x) * g₂ x)
      (fun y : Fin n → (Fin 3 → ℝ) => ∏ i : Fin n, (star (g₁ (y i)) * g₂ (y i)))
    rw [heq, hpm, ih, pow_succ']
    congr 1; rw [L2.inner_def]
    exact integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [RCLike.inner_apply, ← Complex.star_def, mul_comm])

lemma integral_fin_prod_norm_sq (m : ℝ) {n : ℕ} (u : Fin n → Lp ℂ 2 (onShellMeasure m)) :
    (∫ q : Fin n → (Fin 3 → ℝ), ∏ k : Fin n, ‖u k (q k)‖ ^ 2 ∂(prodMeasure (onShellMeasure m) n)) =
      ∏ k : Fin n, ‖u k‖ ^ 2 := by
  induction n with
  | zero =>
    simp only [Finset.univ_eq_empty, Finset.prod_empty, integral_const]
    simp [Measure.real, prodMeasure]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => (Fin 3 → ℝ)) 0
    have hmp : MeasurePreserving e.symm ((onShellMeasure m).prod (prodMeasure (onShellMeasure m) n))
        (prodMeasure (onShellMeasure m) (n + 1)) :=
      (measurePreserving_piFinSuccAbove (fun _ : Fin (n + 1) => onShellMeasure m) 0).symm
    rw [← hmp.integral_comp e.symm.measurableEmbedding]
    have heq : (fun p : (Fin 3 → ℝ) × (Fin n → (Fin 3 → ℝ)) =>
        ∏ k : Fin (n + 1), ‖u k (e.symm p k)‖ ^ 2) =
        fun p => ‖u 0 p.1‖ ^ 2 * ∏ i : Fin n, ‖u i.succ (p.2 i)‖ ^ 2 := funext fun p => by
      rw [Fin.prod_univ_succ]; simp [e]
    have hpm := integral_prod_mul (μ := onShellMeasure m) (ν := prodMeasure (onShellMeasure m) n)
      (fun x : Fin 3 → ℝ => ‖u 0 x‖ ^ 2)
      (fun y : Fin n → (Fin 3 → ℝ) => ∏ i : Fin n, ‖u i.succ (y i)‖ ^ 2)
    rw [heq, hpm, ih (fun i => u i.succ), Fin.prod_univ_succ, ← lp_norm_sq_eq_integral' (u 0)]

lemma inner_cohSector (m : ℝ) (g₁ g₂ : Lp ℂ 2 (onShellMeasure m)) (n : ℕ) :
    ⟪cohSector m g₁ n, cohSector m g₂ n⟫_ℂ = ((Nat.factorial n : ℂ)⁻¹) * ⟪g₁, g₂⟫_ℂ ^ n := by
  change ⟪(cohSector m g₁ n).1, (cohSector m g₂ n).1⟫_ℂ = _
  rw [L2.inner_def]
  have hae : (fun q : Fin n → (Fin 3 → ℝ) => ⟪(cohSector m g₁ n).1 q, (cohSector m g₂ n).1 q⟫_ℂ) =ᵐ[prodMeasure (onShellMeasure m) n]
      fun q => ((Nat.factorial n : ℂ)⁻¹) * ∏ k : Fin n, (star (g₁ (q k)) * g₂ (q k)) := by
    filter_upwards [cohSector_coeFn m g₁ n, cohSector_coeFn m g₂ n] with q h1 h2
    rw [h1, h2, RCLike.inner_apply, map_mul, map_inv₀, Complex.conj_ofReal, ← Complex.star_def, star_prod]
    have hsq : (Real.sqrt (Nat.factorial n : ℝ) : ℂ)⁻¹ * (Real.sqrt (Nat.factorial n : ℝ) : ℂ)⁻¹ =
        (Nat.factorial n : ℂ)⁻¹ := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
    calc (((Real.sqrt (Nat.factorial n : ℝ) : ℂ)⁻¹ * ∏ k : Fin n, g₂ (q k)) *
          ((Real.sqrt (Nat.factorial n : ℝ) : ℂ)⁻¹ * ∏ k : Fin n, star (g₁ (q k))))
        = ((Real.sqrt (Nat.factorial n : ℝ) : ℂ)⁻¹ * (Real.sqrt (Nat.factorial n : ℝ) : ℂ)⁻¹) *
            ∏ k : Fin n, (g₂ (q k) * star (g₁ (q k))) := by rw [Finset.prod_mul_distrib]; ring
      _ = (Nat.factorial n : ℂ)⁻¹ * ∏ k : Fin n, (star (g₁ (q k)) * g₂ (q k)) := by
          rw [hsq]; congr 1; exact Finset.prod_congr rfl fun k _ => mul_comm _ _
  rw [integral_congr_ae hae, integral_const_mul, integral_fin_prod_mul]

lemma norm_sq_cohSector (m : ℝ) (g : Lp ℂ 2 (onShellMeasure m)) (n : ℕ) :
    ‖cohSector m g n‖ ^ 2 = (‖g‖ ^ 2) ^ n / (Nat.factorial n : ℝ) := by
  have h := congr_arg Complex.re (inner_cohSector m g g n)
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  simp only [Complex.coe_algebraMap, ← Complex.ofReal_pow, ← Complex.ofReal_natCast,
    ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re] at h
  rw [h, div_eq_inv_mul]

lemma cohVec_summable (m : ℝ) (g : Lp ℂ 2 (onShellMeasure m)) :
    Summable fun n : ℕ => ‖cohSector m g n‖ ^ 2 := by
  convert Real.summable_pow_div_factorial (‖g‖ ^ 2) using 1
  ext n; exact norm_sq_cohSector m g n

/-- Full Fock-space coherent vector `cohVec m g = ∑_n (n!)^{-1/2} g^{\otimes n}`. -/
def cohVec (m : ℝ) (g : Lp ℂ 2 (onShellMeasure m)) : BosonicFockHilbert m :=
  ⟨fun n => cohSector m g n, memℓp_gen (by simpa using cohVec_summable m g)⟩

@[simp] lemma cohVec_apply (m : ℝ) (g : Lp ℂ 2 (onShellMeasure m)) (n : ℕ) :
    cohVec m g n = cohSector m g n := rfl

lemma cohVec_zero (m : ℝ) : cohVec m 0 = bosonicFockVac m := by
  refine lp.ext (funext fun n => ?_); cases n with
  | zero => rfl
  | succ k =>
    change cohSector m 0 (k + 1) = bosonicFockVac m (k + 1)
    rw [show bosonicFockVac m (k + 1) = 0 from DFinsupp.single_eq_of_ne (Nat.succ_ne_zero k)]
    unfold cohSector
    have hcr0 : createSector (onShellMeasure m) true (0 : Lp ℂ 2 (onShellMeasure m)) (cohSector m 0 k) = 0 := by
      apply Subtype.ext; apply Lp.ext
      have hcr : (createSector (onShellMeasure m) true (0 : Lp ℂ 2 (onShellMeasure m)) (cohSector m 0 k)).1 =ᵐ[prodMeasure (onShellMeasure m) (k + 1)]
          createRaw (onShellMeasure m) true 0 (cohSector m 0 k).1 := by
        dsimp only [createSector, LinearMap.coe_mk, AddHom.coe_mk]; exact MemLp.coeFn_toLp _
      filter_upwards [hcr, Lp.coeFn_zero ℂ 2 (prodMeasure (onShellMeasure m) (k + 1)),
        ae_all_iff.mpr fun j : Fin (k + 1) =>
          (Measure.quasiMeasurePreserving_eval (fun _ : Fin (k + 1) => onShellMeasure m) j).ae
            (Lp.coeFn_zero ℂ 2 (onShellMeasure m))] with q h1 h2 h0
      change ((createSector (onShellMeasure m) true (0 : Lp ℂ 2 (onShellMeasure m)) (cohSector m 0 k)).1 : _ → ℂ) q =
        ((0 : Lp ℂ 2 (prodMeasure (onShellMeasure m) (k + 1))) : _ → ℂ) q
      rw [h1, h2]; unfold createRaw
      have hsum0 : (∑ x : Fin (k + 1), statSign true ^ (x : ℕ) * (0 : Lp ℂ 2 (onShellMeasure m)) (q x) *
          (cohSector m 0 k).1 (q ∘ x.succAbove)) = 0 :=
        Finset.sum_eq_zero fun j _ => by
          have hj : (0 : Lp ℂ 2 (onShellMeasure m)) (q j) = 0 := h0 j
          rw [hj, mul_zero, zero_mul]
      rw [hsum0, mul_zero]; rfl
    rw [hcr0, smul_zero]

/-- **Exponential Inner Product Formula:** `⟪cohVec m g₁, cohVec m g₂⟫_ℂ = exp ⟪g₁, g₂⟫_ℂ`. -/
theorem inner_cohVec (m : ℝ) (g₁ g₂ : Lp ℂ 2 (onShellMeasure m)) :
    ⟪cohVec m g₁, cohVec m g₂⟫_ℂ = Complex.exp ⟪g₁, g₂⟫_ℂ := by
  rw [lp.inner_eq_tsum (𝕜 := ℂ) (cohVec m g₁) (cohVec m g₂), Complex.exp_eq_exp_ℂ, NormedSpace.exp_eq_tsum_div]
  refine tsum_congr fun n => ?_
  rw [cohVec_apply, cohVec_apply, inner_cohSector, div_eq_inv_mul]

lemma boostFock_cohVec {m : ℝ} (hm : 0 < m) (t : ℝ) (g : Lp ℂ 2 (onShellMeasure m)) :
    boostFock hm t (cohVec m g) = cohVec m (boostOneParticle hm t g) := by
  refine lp.ext (funext fun n => ?_)
  change fockSectorUnitary hm n ⟨boost01SL2C t, 0⟩ (cohSector m g n) = cohSector m (boostOneParticle hm t g) n
  induction n with
  | zero => exact congr_arg (fun Φ : BosonicFockHilbert m => Φ 0) (boostFock_vac hm t)
  | succ k ih => simp only [cohSector, map_smul, fockSectorUnitary_createSector, ih]; rfl

lemma wedgeConjFock_cohVec {m : ℝ} (hm : 0 < m) (g : Lp ℂ 2 (onShellMeasure m)) :
    wedgeConjFock hm (cohVec m g) = cohVec m (wedgeConjOneParticle hm g) := by
  refine lp.ext (funext fun n => ?_)
  rw [wedgeConjFock_apply_sector, cohVec_apply, cohVec_apply]
  induction n with
  | zero => exact congr_arg (fun Φ : BosonicFockHilbert m => Φ 0) (wedgeConjFock_vac hm)
  | succ k ih =>
    simp only [cohSector, map_smulₛₗ, map_inv₀, Complex.conj_ofReal, sectorWedgeConj_createSector, ih]

theorem cohVec_mem_deltaHalfDomain {m : ℝ} (hm : 0 < m) (g : deltaOneHalfDomain hm) :
    ∃ hdom : cohVec m g.1 ∈ fockDeltaHalfDomain hm,
      fockDeltaHalf hm ⟨cohVec m g.1, hdom⟩ = cohVec m (deltaOneHalf hm g) := by
  have hsec : ∀ n : ℕ, ∃ hn : cohSector m g.1 n ∈ sectorDeltaHalfDomain hm n,
      sectorDeltaHalf hm n ⟨cohSector m g.1 n, hn⟩ = cohSector m (deltaOneHalf hm g) n := by
    intro n; induction n with
    | zero =>
      have h0 : vacSector (onShellMeasure m) true ∈ sectorDeltaHalfDomain hm 0 := (bosonicFockVac_mem_deltaHalfDomain hm).1 0
      exact ⟨h0, congr_arg (fun Ψ : BosonicFockHilbert m => Ψ 0) (fockDeltaHalf_vac hm)⟩
    | succ k ih =>
      rcases ih with ⟨hk, hkeq⟩
      obtain ⟨hcr, hcreq⟩ := sectorDeltaHalf_createSector hm g ⟨cohSector m g.1 k, hk⟩
      have hsm : ((((k + 1 : ℕ) : ℝ) : ℂ)⁻¹) • createSector (onShellMeasure m) true g.1 (cohSector m g.1 k) ∈
          sectorDeltaHalfDomain hm (k + 1) := (sectorDeltaHalfDomain hm (k + 1)).smul_mem _ hcr
      refine ⟨hsm, ?_⟩
      have hsub : (⟨cohSector m g.1 (k + 1), hsm⟩ : sectorDeltaHalfDomain hm (k + 1)) =
          ((((k + 1 : ℕ) : ℝ) : ℂ)⁻¹) • ⟨createSector (onShellMeasure m) true g.1 (cohSector m g.1 k), hcr⟩ :=
        Subtype.ext rfl
      rw [hsub, map_smul, hcreq, hkeq]; rfl
  choose hsn hseq using hsec
  have hsum : Summable fun n : ℕ => ‖sectorDeltaHalf hm n ⟨cohSector m g.1 n, hsn n⟩‖ ^ 2 := by
    simp_rw [hseq]; exact cohVec_summable m (deltaOneHalf hm g)
  exact ⟨⟨hsn, hsum⟩, lp.ext (funext hseq)⟩

lemma cohSector_smul (m : ℝ) (c : ℂ) (g : Lp ℂ 2 (onShellMeasure m)) (n : ℕ) :
    cohSector m (c • g) n = c ^ n • cohSector m g n := by
  apply Subtype.ext; apply Lp.ext
  have hcoe : ((c ^ n • cohSector m g n).1 : Lp ℂ 2 (prodMeasure (onShellMeasure m) n)) = c ^ n • (cohSector m g n).1 := rfl
  rw [hcoe]
  filter_upwards [cohSector_coeFn m (c • g) n, Lp.coeFn_smul (c ^ n) (cohSector m g n).1,
    cohSector_coeFn m g n,
    ae_all_iff.mpr fun k : Fin n =>
      (Measure.quasiMeasurePreserving_eval (fun _ : Fin n => onShellMeasure m) k).ae (Lp.coeFn_smul c g)] with
    q h1 h2 h3 hcg
  rw [h1, h2, Pi.smul_apply, h3, smul_eq_mul]
  have hprod : (∏ k : Fin n, (c • g) (q k)) = c ^ n * ∏ k : Fin n, g (q k) := by
    have hpt (k : Fin n) : (c • g) (q k) = c * g (q k) := hcg k
    simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod]; ring

end
end SymmetryPhysics.Spacetime.Wightman.BisognanoWichmann4D
