/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wightman.FreeScalarMicrocausality4D
import EverythingIsALie.Spacetime.Wightman.WightmanAxioms4D
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Bosonic Fock Hilbert Space, Unitary Poincaré Representation, and SNAG Spectral Condition
Constructs the complete infinite-dimensional bosonic Fock Hilbert space for the 4D free massive
Klein–Gordon scalar field (`m > 0`) and its unitary `PoincareCover` representation:
1. **Complete Bosonic Fock Hilbert Space (`BosonicFockHilbert m`):** Hilbert direct sum
   `lp (fun n => SectorLp (onShellMeasure m) true n) 2` with isometric embedding `fockDomEmbed`
   of `BosonicFockDom m` onto the dense submodule `bosonicFockDomain m`.
2. **Unitary `PoincareCover` Representation (`bosonicFockPoincareRep hm`):** Sectorwise symmetric
   lift of the scalar massive Wigner representation `U(a, A) f_n(q) = e^{i a · ∑ p(q_k)} f_n(A⁻¹ q)`,
   preserving `bosonicFockDomain m`, with strong continuity of translations.
3. **SNAG Forward-Cone Spectral Condition:** Exact identification of the SNAG diagonal spectral
   measure with the total-momentum pushforward supported on `Wightman4D.ClosedForwardCone`.
4. **Vacuum, Orthogonal Witness & Infinite-Dimensionality:** Invariant unit vacuum
   `bosonicFockVac m`, explicit orthogonal unit 1-particle state, and infinite-dimensionality.
-/

namespace EverythingIsALie.Spacetime.Wightman

open EverythingIsALie.Spacetime.Symmetries EverythingIsALie.Spacetime.Wigner EverythingIsALie.Spacetime.WightmanTube
open MeasureTheory Filter Topology
open _root_.Complex hiding eta
open scoped Classical InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Complete Bosonic Fock Hilbert Space & Dense Finite-Particle Domain -/

lemma isClosed_sectorLp {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (isBoson : Bool) (n : ℕ) :
    IsClosed (SectorLp μ isBoson n : Set (Lp ℂ 2 (prodMeasure μ n))) := by
  rw [show (SectorLp μ isBoson n : Set (Lp ℂ 2 (prodMeasure μ n))) =
      ⋂ σ : Equiv.Perm (Fin n), { f | permComp μ σ f = permSign isBoson σ • f } from by ext f; simp [SectorLp]]
  exact isClosed_iInter fun σ =>
    isClosed_eq (permComp μ σ).continuous (continuous_const_smul (permSign isBoson σ))
instance instCompleteSpaceSectorLp {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ]
    (isBoson : Bool) (n : ℕ) : CompleteSpace (SectorLp μ isBoson n) :=
  (isClosed_sectorLp μ isBoson n).completeSpace_coe

/-- Complete bosonic Fock Hilbert space `⨁_{n=0}^∞ Symⁿ L²(H_m⁺, d³p / (2 ω_m(p)))`. -/
abbrev BosonicFockHilbert (m : ℝ) := lp (fun n : ℕ => SectorLp (onShellMeasure m) true n) 2
lemma bosonicFockHilbert_complete (m : ℝ) : CompleteSpace (BosonicFockHilbert m) := inferInstance
private lemma memℓp_fockDom (m : ℝ) (Φ : BosonicFockDom m) : Memℓp (fun n : ℕ => Φ n) 2 :=
  memℓp_gen (summable_of_ne_finset_zero (s := Φ.support) fun n hn => by
    rw [DFinsupp.notMem_support_iff.mp hn]; simp)

/-- Isometric embedding of `BosonicFockDom m` into `BosonicFockHilbert m`. -/
def fockDomEmbed (m : ℝ) : BosonicFockDom m →ₗ[ℂ] BosonicFockHilbert m where
  toFun Φ := ⟨fun n => Φ n, memℓp_fockDom m Φ⟩
  map_add' _ _ := lp.ext (funext fun _ => rfl)
  map_smul' _ _ := lp.ext (funext fun _ => rfl)
@[simp] lemma fockDomEmbed_apply (m : ℝ) (Φ : BosonicFockDom m) (n : ℕ) :
    fockDomEmbed m Φ n = Φ n := rfl
theorem fockDomEmbed_inner (m : ℝ) (Φ Ψ : BosonicFockDom m) :
    ⟪fockDomEmbed m Φ, fockDomEmbed m Ψ⟫_ℂ = fockInner (onShellMeasure m) Φ Ψ := by
  rw [lp.inner_eq_tsum, fockInner_eq_sum (onShellMeasure m) Φ Ψ (Finset.Subset.refl _)]
  exact tsum_eq_sum fun n hn => by
    simp only [fockDomEmbed_apply, DFinsupp.notMem_support_iff.mp hn, inner_zero_left]
theorem fockDomEmbed_injective (m : ℝ) : Function.Injective (fockDomEmbed m) := fun _ _ h =>
  DFinsupp.ext fun n => congr_arg (fun x : BosonicFockHilbert m => x n) h

/-- Dense finite-particle Wightman domain inside `BosonicFockHilbert m` and equivalence with `BosonicFockDom m`. -/
def bosonicFockDomain (m : ℝ) : Submodule ℂ (BosonicFockHilbert m) := LinearMap.range (fockDomEmbed m)
def fockDomEquiv (m : ℝ) : BosonicFockDom m ≃ₗ[ℂ] bosonicFockDomain m :=
  LinearEquiv.ofInjective (fockDomEmbed m) (fockDomEmbed_injective m)
@[simp] lemma fockDomEquiv_coe (m : ℝ) (Φ : BosonicFockDom m) :
    ((fockDomEquiv m Φ : bosonicFockDomain m) : BosonicFockHilbert m) = fockDomEmbed m Φ := rfl
lemma bosonicFockHilbert_summable_norm_sq (m : ℝ) (Ψ : BosonicFockHilbert m) :
    Summable fun n : ℕ => ‖Ψ n‖ ^ 2 := by
  simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp Ψ.2
lemma bosonicFockHilbert_norm_sq_eq_tsum (m : ℝ) (Ψ : BosonicFockHilbert m) :
    ‖Ψ‖ ^ 2 = ∑' n : ℕ, ‖Ψ n‖ ^ 2 := by
  refine Complex.ofReal_injective ?_; rw [Complex.ofReal_tsum]
  simpa only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, Complex.ofReal_pow] using
    lp.inner_eq_tsum (𝕜 := ℂ) Ψ Ψ

/-- Finite-particle cutoff `P_N Ψ ∈ BosonicFockDom m` keeping sectors `< N`. -/
def fockTrunc (m : ℝ) (N : ℕ) (Ψ : BosonicFockHilbert m) : BosonicFockDom m :=
  ∑ n ∈ Finset.range N, DFinsupp.single n (Ψ n)
lemma fockTrunc_apply (m : ℝ) (N : ℕ) (Ψ : BosonicFockHilbert m) (n : ℕ) :
    fockTrunc m N Ψ n = if n < N then Ψ n else 0 := by
  unfold fockTrunc; rw [DFinsupp.finsetSum_apply]
  by_cases hn : n < N
  · rw [if_pos hn, Finset.sum_eq_single n (fun k _ hk => DFinsupp.single_eq_of_ne hk.symm)
      (fun h => (h (Finset.mem_range.mpr hn)).elim), DFinsupp.single_eq_same]
  · rw [if_neg hn]; exact Finset.sum_eq_zero fun k hk =>
      DFinsupp.single_eq_of_ne (fun h => hn (h ▸ Finset.mem_range.mp hk))
lemma fockTrunc_tendsto (m : ℝ) (Ψ : BosonicFockHilbert m) :
    Tendsto (fun N : ℕ => fockDomEmbed m (fockTrunc m N Ψ)) atTop (𝓝 Ψ) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : ∀ N : ℕ, ‖fockDomEmbed m (fockTrunc m N Ψ) - Ψ‖ ^ 2 =
      (∑' n : ℕ, ‖Ψ n‖ ^ 2) - ∑ n ∈ Finset.range N, ‖Ψ n‖ ^ 2 := fun N => by
    rw [bosonicFockHilbert_norm_sq_eq_tsum]
    have hpt : (fun n : ℕ => ‖(fockDomEmbed m (fockTrunc m N Ψ) - Ψ) n‖ ^ 2) =
        fun n => if n < N then 0 else ‖Ψ n‖ ^ 2 := funext fun n => by
      change ‖fockTrunc m N Ψ n - Ψ n‖ ^ 2 = _; rw [fockTrunc_apply]; split_ifs <;> simp
    rw [hpt]
    have hs := bosonicFockHilbert_summable_norm_sq m Ψ
    have hsplit := hs.sum_add_tsum_nat_add N
    have htail_sum : Summable (fun n : ℕ => if n < N then (0 : ℝ) else ‖Ψ n‖ ^ 2) :=
      hs.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by split_ifs <;> simp)
    have htail : ∑' n : ℕ, (if n < N then (0 : ℝ) else ‖Ψ n‖ ^ 2) = ∑' k : ℕ, ‖Ψ (k + N)‖ ^ 2 := by
      rw [← htail_sum.sum_add_tsum_nat_add N,
        Finset.sum_eq_zero (fun n hn => if_pos (Finset.mem_range.mp hn)), zero_add]
      exact tsum_congr fun k => if_neg (by omega)
    rw [htail]; linarith
  have htend_sq : Tendsto (fun N : ℕ => ‖fockDomEmbed m (fockTrunc m N Ψ) - Ψ‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hsq]
    have hsub := (tendsto_const_nhds (x := ∑' n : ℕ, ‖Ψ n‖ ^ 2)).sub
      (bosonicFockHilbert_summable_norm_sq m Ψ).hasSum.tendsto_sum_nat
    rwa [sub_self] at hsub
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp htend_sq

/-- `bosonicFockDomain m` is dense in `BosonicFockHilbert m`. -/
theorem bosonicFockDomain_dense (m : ℝ) : Dense (bosonicFockDomain m : Set (BosonicFockHilbert m)) :=
  fun Ψ => mem_closure_of_tendsto (fockTrunc_tendsto m Ψ) (Eventually.of_forall fun N => ⟨fockTrunc m N Ψ, rfl⟩)

/-! ### Section 2: Sectorwise & Full Fock-Space Unitary `PoincareCover` Representation -/

/-- Total `n`-particle on-shell 4-momentum `∑_{k : Fin n} (ω_m(q_k), q_k)`. -/
def totalFourMom {m : ℝ} (hm : 0 < m) {n : ℕ} (q : Fin n → (Fin 3 → ℝ)) : Momentum :=
  ∑ k : Fin n, onShellFourMom hm (q k)
lemma closedForwardCone_add_w4d {p q : Momentum}
    (hp : p ∈ ClosedForwardCone) (hq : q ∈ ClosedForwardCone) : p + q ∈ ClosedForwardCone := by
  have hmq (v : Momentum) : minkowskiQuad v = minkNormSq v := (minkNormSq_eq v).symm
  have hp' : p ∈ EverythingIsALie.Spacetime.WightmanTube.ClosedForwardCone := ⟨hp.1, by rw [hmq]; exact hp.2⟩
  have hq' : q ∈ EverythingIsALie.Spacetime.WightmanTube.ClosedForwardCone := ⟨hq.1, by rw [hmq]; exact hq.2⟩
  refine ⟨add_nonneg hp.1 hq.1, ?_⟩; rw [← hmq, minkowskiQuad_add]
  linarith [hp'.2, hq'.2, minkowskiBilin_nonneg_of_mem_closedForwardCone hp' hq']
theorem totalFourMom_mem_closedForwardCone {m : ℝ} (hm : 0 < m) {n : ℕ}
    (q : Fin n → (Fin 3 → ℝ)) : totalFourMom hm q ∈ ClosedForwardCone := by
  unfold totalFourMom
  induction n with
  | zero => exact ⟨le_rfl, by simp [minkNormSq_eq]⟩
  | succ k ih =>
    rw [Fin.sum_univ_succ]; refine closedForwardCone_add_w4d ?_ (ih fun i => q i.succ)
    have h := onShellFourMom_mem_closedForwardCone hm (q 0)
    exact ⟨h.1, by rw [← show minkowskiQuad _ = minkNormSq _ from (minkNormSq_eq _).symm]; exact h.2⟩
lemma continuous_onShellFourMom {m : ℝ} (hm : 0 < m) : Continuous (onShellFourMom hm) :=
  continuous_pi fun μ => by
    fin_cases μ
    · exact (continuous_massShellEnergy m).congr fun q => (onShellFourMom_zero hm q).symm
    · exact (continuous_apply (0 : Fin 3)).congr fun q => (onShellFourMom_one hm q).symm
    · exact (continuous_apply (1 : Fin 3)).congr fun q => (onShellFourMom_two hm q).symm
    · exact (continuous_apply (2 : Fin 3)).congr fun q => (onShellFourMom_three hm q).symm
lemma continuous_totalFourMom {m : ℝ} (hm : 0 < m) (n : ℕ) : Continuous (totalFourMom hm (n := n)) :=
  continuous_finsetSum _ fun k _ => (continuous_onShellFourMom hm).comp (continuous_apply k)

/-- Diagonal spatial boost `(q_0, ..., q_{n-1}) ↦ (A · q_0, ..., A · q_{n-1})`. -/
def boostSpatialPi {m : ℝ} (hm : 0 < m) {n : ℕ} (A : SL2C) (q : Fin n → (Fin 3 → ℝ)) :
    Fin n → (Fin 3 → ℝ) := fun k => boostSpatial hm A (q k)
lemma measurePreserving_boostSpatialPi {m : ℝ} (hm : 0 < m) (n : ℕ) (A : SL2C) :
    MeasurePreserving (boostSpatialPi hm (n := n) A)
      (prodMeasure (onShellMeasure m) n) (prodMeasure (onShellMeasure m) n) :=
  MeasureTheory.measurePreserving_pi _ _ fun _ => measurePreserving_boostSpatial hm A
lemma totalFourMom_boostSpatialPi {m : ℝ} (hm : 0 < m) {n : ℕ} (A : SL2C)
    (q : Fin n → (Fin 3 → ℝ)) :
    totalFourMom hm (boostSpatialPi hm A q) = sl2Act A (totalFourMom hm q) := by
  unfold totalFourMom boostSpatialPi
  have hlin : ∀ s : Finset (Fin n), sl2Act A (∑ k ∈ s, onShellFourMom hm (q k)) =
      ∑ k ∈ s, sl2Act A (onShellFourMom hm (q k)) := fun s => by
    induction s using Finset.induction_on with
    | empty => simp [sl2Act_zero]
    | insert a s ha ih => rw [Finset.sum_insert ha, sl2Act_add, ih, Finset.sum_insert ha]
  rw [hlin]; refine Finset.sum_congr rfl fun k _ => ?_
  unfold onShellFourMom boostSpatial; rw [massShellChart_spatialOfMassShell]; rfl

/-- `n`-particle translation phase `e^{i a · P(q)}`. -/
def fockPhase {m : ℝ} (hm : 0 < m) {n : ℕ} (a : Momentum) (q : Fin n → (Fin 3 → ℝ)) : ℂ :=
  Complex.exp (I * (minkDot a (totalFourMom hm q) : ℂ))
lemma continuous_fockPhase {m : ℝ} (hm : 0 < m) (n : ℕ) (a : Momentum) :
    Continuous (fockPhase hm (n := n) a) := by
  unfold fockPhase minkDot
  have hc (μ : Fin 4) : Continuous fun q : Fin n → (Fin 3 → ℝ) => totalFourMom hm q μ :=
    (continuous_apply μ).comp (continuous_totalFourMom hm n)
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    ((((continuous_const.mul (hc 0)).sub (continuous_const.mul (hc 1))).sub
      (continuous_const.mul (hc 2))).sub (continuous_const.mul (hc 3)))))
lemma norm_fockPhase {m : ℝ} (hm : 0 < m) {n : ℕ} (a : Momentum) (q : Fin n → (Fin 3 → ℝ)) :
    ‖fockPhase hm a q‖ = 1 := by unfold fockPhase; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
lemma memLp_phase_mul {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {φ : X → ℂ} (hφm : AEStronglyMeasurable φ μ) (hφ1 : ∀ x, ‖φ x‖ = 1) (f : Lp ℂ 2 μ) :
    MemLp (fun x => φ x * f x) 2 μ :=
  ⟨hφm.mul (Lp.aestronglyMeasurable f), by
    rw [show eLpNorm (fun x => φ x * f x) 2 μ = eLpNorm (f : X → ℂ) 2 μ from
      eLpNorm_congr_norm_ae (ae_of_all _ fun x => by rw [norm_mul, hφ1 x, one_mul])]
    exact Lp.eLpNorm_lt_top f⟩

/-- Unitary pointwise phase multiplication `f ↦ φ · f` on `Lp ℂ 2 μ` for any unimodular `φ`. -/
def phaseMulOp {X : Type*} [MeasurableSpace X] {μ : Measure X}
    (φ : X → ℂ) (hφm : AEStronglyMeasurable φ μ) (hφ1 : ∀ x, ‖φ x‖ = 1) : Lp ℂ 2 μ →ₗᵢ[ℂ] Lp ℂ 2 μ where
  toLinearMap :=
    { toFun := fun f => (memLp_phase_mul hφm hφ1 f).toLp _
      map_add' := fun f₁ f₂ => Lp.ext (by
        filter_upwards [(memLp_phase_mul hφm hφ1 (f₁ + f₂)).coeFn_toLp,
          (memLp_phase_mul hφm hφ1 f₁).coeFn_toLp, (memLp_phase_mul hφm hφ1 f₂).coeFn_toLp,
          Lp.coeFn_add f₁ f₂,
          Lp.coeFn_add ((memLp_phase_mul hφm hφ1 f₁).toLp _) ((memLp_phase_mul hφm hφ1 f₂).toLp _)]
          with q h12 h1 h2 ha1 ha2
        change ((memLp_phase_mul hφm hφ1 (f₁ + f₂)).toLp _) q = _
        rw [h12, ha2, Pi.add_apply, ha1, Pi.add_apply, h1, h2, mul_add])
      map_smul' := fun c f => Lp.ext (by
        filter_upwards [(memLp_phase_mul hφm hφ1 (c • f)).coeFn_toLp,
          (memLp_phase_mul hφm hφ1 f).coeFn_toLp, Lp.coeFn_smul c f,
          Lp.coeFn_smul c ((memLp_phase_mul hφm hφ1 f).toLp _)] with q h1 h2 hs1 hs2
        change ((memLp_phase_mul hφm hφ1 (c • f)).toLp _) q = _
        simp only [RingHom.id_apply]; rw [h1, hs2, Pi.smul_apply, hs1, Pi.smul_apply, h2, smul_eq_mul, smul_eq_mul]; ring) }
  norm_map' f := by
    change ‖(memLp_phase_mul hφm hφ1 f).toLp _‖ = ‖f‖; rw [Lp.norm_toLp, Lp.norm_def]
    exact congr_arg ENNReal.toReal (eLpNorm_congr_norm_ae (ae_of_all _ fun q => by rw [norm_mul, hφ1 q, one_mul]))

/-- Unitary `PoincareCover` action on `L²((ℝ³)ⁿ, μ_m⊗n)`. -/
def fockLpUnitary {m : ℝ} (hm : 0 < m) (n : ℕ) (g : PoincareCover) :
    Lp ℂ 2 (prodMeasure (onShellMeasure m) n) →ₗᵢ[ℂ] Lp ℂ 2 (prodMeasure (onShellMeasure m) n) :=
  (phaseMulOp (fockPhase hm g.trans) (continuous_fockPhase hm n g.trans).aestronglyMeasurable
    (norm_fockPhase hm g.trans)).comp
    (Lp.compMeasurePreservingₗᵢ ℂ (boostSpatialPi hm g.rot⁻¹) (measurePreserving_boostSpatialPi hm n g.rot⁻¹))
lemma fockLpUnitary_coeFn {m : ℝ} (hm : 0 < m) (n : ℕ) (g : PoincareCover)
    (f : Lp ℂ 2 (prodMeasure (onShellMeasure m) n)) :
    fockLpUnitary hm n g f =ᵐ[prodMeasure (onShellMeasure m) n]
      fun q => fockPhase hm g.trans q * f (boostSpatialPi hm g.rot⁻¹ q) := by
  let φ := Lp.compMeasurePreservingₗᵢ ℂ (boostSpatialPi hm g.rot⁻¹)
    (measurePreserving_boostSpatialPi hm n g.rot⁻¹) f
  filter_upwards [(memLp_phase_mul (continuous_fockPhase hm n g.trans).aestronglyMeasurable
      (norm_fockPhase hm g.trans) φ).coeFn_toLp,
    Lp.coeFn_compMeasurePreserving f (measurePreserving_boostSpatialPi hm n g.rot⁻¹)] with q h1 h2
  exact h1.trans (congr_arg (fockPhase hm g.trans q * ·) h2)
lemma fockLpUnitary_one {m : ℝ} (hm : 0 < m) (n : ℕ) :
    fockLpUnitary hm n 1 = LinearIsometry.id := LinearIsometry.ext fun f => Lp.ext (by
  filter_upwards [fockLpUnitary_coeFn hm n 1 f] with q hq
  change (fockLpUnitary hm n 1 f) q = f q; rw [hq]
  rw [show boostSpatialPi hm (1 : PoincareCover).rot⁻¹ q = q from funext fun k => by
    change boostSpatial hm (1 : SL2C)⁻¹ (q k) = q k; rw [inv_one, boostSpatial_one]; rfl]
  simp [fockPhase, show (1 : PoincareCover).trans = 0 from rfl, minkDot_zero_left])
lemma fockLpUnitary_mul {m : ℝ} (hm : 0 < m) (n : ℕ) (g₁ g₂ : PoincareCover) :
    fockLpUnitary hm n (g₁ * g₂) = (fockLpUnitary hm n g₁).comp (fockLpUnitary hm n g₂) :=
  LinearIsometry.ext fun f => Lp.ext (by
    filter_upwards [fockLpUnitary_coeFn hm n (g₁ * g₂) f,
      fockLpUnitary_coeFn hm n g₁ (fockLpUnitary hm n g₂ f),
      (measurePreserving_boostSpatialPi hm n g₁.rot⁻¹).quasiMeasurePreserving.ae_eq_comp
        (fockLpUnitary_coeFn hm n g₂ f)] with q h12 h1 h2
    simp only [Function.comp_apply] at h2
    change (fockLpUnitary hm n (g₁ * g₂) f) q = (fockLpUnitary hm n g₁ (fockLpUnitary hm n g₂ f)) q
    rw [h12, h1, h2]
    have hboost : boostSpatialPi hm (g₁ * g₂).rot⁻¹ q =
        boostSpatialPi hm g₂.rot⁻¹ (boostSpatialPi hm g₁.rot⁻¹ q) := funext fun k => by
      change boostSpatial hm (g₁.rot * g₂.rot)⁻¹ (q k) = _; rw [_root_.mul_inv_rev, boostSpatial_mul]; rfl
    have hph : fockPhase hm (g₁ * g₂).trans q =
        fockPhase hm g₁.trans q * fockPhase hm g₂.trans (boostSpatialPi hm g₁.rot⁻¹ q) := by
      unfold fockPhase; rw [← Complex.exp_add]; congr 1
      change I * (minkDot (g₁.trans + sl2Act g₁.rot g₂.trans) (totalFourMom hm q) : ℂ) = _
      rw [minkDot_add_left, minkDot_sl2Act_left, totalFourMom_boostSpatialPi]; push_cast; ring
    rw [hboost, hph, mul_assoc])
lemma fockLpUnitary_preserves_sector {m : ℝ} (hm : 0 < m) (n : ℕ) (g : PoincareCover)
    (f : SectorLp (onShellMeasure m) true n) :
    fockLpUnitary hm n g f.1 ∈ SectorLp (onShellMeasure m) true n := fun σ => Lp.ext (by
  filter_upwards [permComp_coeFn (onShellMeasure m) σ (fockLpUnitary hm n g f.1),
    (measurePreserving_perm (onShellMeasure m) σ).quasiMeasurePreserving.ae_eq_comp (fockLpUnitary_coeFn hm n g f.1),
    Lp.coeFn_smul (permSign true σ) (fockLpUnitary hm n g f.1), fockLpUnitary_coeFn hm n g f.1,
    (measurePreserving_boostSpatialPi hm n g.rot⁻¹).quasiMeasurePreserving.ae_eq_comp (Lp.ext_iff.mp (f.2 σ)),
    (measurePreserving_boostSpatialPi hm n g.rot⁻¹).quasiMeasurePreserving.ae_eq_comp (permComp_coeFn (onShellMeasure m) σ f.1),
    (measurePreserving_boostSpatialPi hm n g.rot⁻¹).quasiMeasurePreserving.ae_eq_comp (Lp.coeFn_smul (permSign true σ) f.1)]
    with q h1 h2 h3 h4 h5 h6 h7
  simp only [Function.comp_apply, permEquiv_apply] at h2 h5 h6 h7
  rw [h1, h2, h3, Pi.smul_apply, h4, show fockPhase hm g.trans (q ∘ σ) = fockPhase hm g.trans q by
    unfold fockPhase totalFourMom; simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ fun k => onShellFourMom hm (q k)]]
  change fockPhase hm g.trans q * f.1 (boostSpatialPi hm g.rot⁻¹ q ∘ σ) = _
  rw [← h6, h5, h7, Pi.smul_apply]; simp [permSign])

/-- Sectorwise unitary `PoincareCover` representation on `SectorLp (onShellMeasure m) true n`. -/
def fockSectorUnitary {m : ℝ} (hm : 0 < m) (n : ℕ) :
    PoincareCover →* (SectorLp (onShellMeasure m) true n →ₗᵢ[ℂ] SectorLp (onShellMeasure m) true n) where
  toFun g :=
    { toLinearMap :=
        { toFun := fun f => ⟨fockLpUnitary hm n g f.1, fockLpUnitary_preserves_sector hm n g f⟩
          map_add' := fun f₁ f₂ => Subtype.ext (map_add (fockLpUnitary hm n g) f₁.1 f₂.1)
          map_smul' := fun c f => Subtype.ext (map_smul (fockLpUnitary hm n g) c f.1) }
      norm_map' := fun f => (fockLpUnitary hm n g).norm_map f.1 }
  map_one' := LinearIsometry.ext fun f => Subtype.ext (by
    change fockLpUnitary hm n 1 f.1 = f.1; rw [fockLpUnitary_one]; rfl)
  map_mul' g₁ g₂ := LinearIsometry.ext fun f => Subtype.ext (by
    change fockLpUnitary hm n (g₁ * g₂) f.1 = fockLpUnitary hm n g₁ (fockLpUnitary hm n g₂ f.1)
    rw [fockLpUnitary_mul]; rfl)
private def bosonicFockLinearOp {m : ℝ} (hm : 0 < m) (g : PoincareCover) :
    BosonicFockHilbert m →ₗ[ℂ] BosonicFockHilbert m where
  toFun Ψ := ⟨fun n => fockSectorUnitary hm n g (Ψ n), memℓp_gen (by
    simpa only [(fockSectorUnitary hm _ g).norm_map] using
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp Ψ.2)⟩
  map_add' _ _ := lp.ext (funext fun n => map_add (fockSectorUnitary hm n g) _ _)
  map_smul' _ _ := lp.ext (funext fun n => map_smul (fockSectorUnitary hm n g) _ _)
@[simp] private lemma bosonicFockLinearOp_apply {m : ℝ} (hm : 0 < m) (g : PoincareCover)
    (Ψ : BosonicFockHilbert m) (n : ℕ) : bosonicFockLinearOp hm g Ψ n = fockSectorUnitary hm n g (Ψ n) := rfl

/-- Full bosonic Fock-space unitary `PoincareCover` representation on `BosonicFockHilbert m`. -/
def bosonicFockPoincareRep {m : ℝ} (hm : 0 < m) :
    PoincareCover →* (BosonicFockHilbert m →ₗᵢ[ℂ] BosonicFockHilbert m) where
  toFun g :=
    { toLinearMap := bosonicFockLinearOp hm g
      norm_map' := fun Ψ => by
        have hsq : ‖bosonicFockLinearOp hm g Ψ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
          rw [bosonicFockHilbert_norm_sq_eq_tsum, bosonicFockHilbert_norm_sq_eq_tsum]
          exact tsum_congr fun n => by rw [bosonicFockLinearOp_apply, (fockSectorUnitary hm n g).norm_map]
        nlinarith [norm_nonneg (bosonicFockLinearOp hm g Ψ), norm_nonneg Ψ] }
  map_one' := LinearIsometry.ext fun Ψ => lp.ext (funext fun n => by
    change fockSectorUnitary hm n 1 (Ψ n) = Ψ n; rw [map_one]; rfl)
  map_mul' g₁ g₂ := LinearIsometry.ext fun Ψ => lp.ext (funext fun n => by
    change fockSectorUnitary hm n (g₁ * g₂) (Ψ n) = fockSectorUnitary hm n g₁ (fockSectorUnitary hm n g₂ (Ψ n))
    rw [map_mul]; rfl)
@[simp] lemma bosonicFockPoincareRep_apply {m : ℝ} (hm : 0 < m) (g : PoincareCover)
    (Ψ : BosonicFockHilbert m) (n : ℕ) : bosonicFockPoincareRep hm g Ψ n = fockSectorUnitary hm n g (Ψ n) := rfl

/-- Poincaré action restricted to `BosonicFockDom m`. -/
def fockDomPoincareAct {m : ℝ} (hm : 0 < m) (g : PoincareCover) : BosonicFockDom m →ₗ[ℂ] BosonicFockDom m :=
  DFinsupp.mapRange.linearMap fun n => (fockSectorUnitary hm n g).toLinearMap
@[simp] lemma fockDomPoincareAct_apply {m : ℝ} (hm : 0 < m) (g : PoincareCover)
    (Φ : BosonicFockDom m) (n : ℕ) : fockDomPoincareAct hm g Φ n = fockSectorUnitary hm n g (Φ n) := rfl
lemma bosonicFockPoincareRep_fockDomEmbed {m : ℝ} (hm : 0 < m) (g : PoincareCover) (Φ : BosonicFockDom m) :
    bosonicFockPoincareRep hm g (fockDomEmbed m Φ) = fockDomEmbed m (fockDomPoincareAct hm g Φ) :=
  lp.ext (funext fun _ => rfl)
theorem bosonicFockDomain_poincare_inv {m : ℝ} (hm : 0 < m) (g : PoincareCover)
    {Ψ : BosonicFockHilbert m} (hΨ : Ψ ∈ bosonicFockDomain m) :
    bosonicFockPoincareRep hm g Ψ ∈ bosonicFockDomain m := by
  rcases hΨ with ⟨Φ, rfl⟩; exact ⟨fockDomPoincareAct hm g Φ, (bosonicFockPoincareRep_fockDomEmbed hm g Φ).symm⟩

/-! ### Section 3: Strong Continuity of Translations & SNAG Forward-Cone Spectral Condition -/

private lemma fockLpUnitary_trans_coeFn {m : ℝ} (hm : 0 < m) (n : ℕ) (a : Momentum)
    (f : Lp ℂ 2 (prodMeasure (onShellMeasure m) n)) :
    fockLpUnitary hm n (poincareTrans a) f =ᵐ[prodMeasure (onShellMeasure m) n]
      fun q => fockPhase hm a q * f q := by
  filter_upwards [fockLpUnitary_coeFn hm n (poincareTrans a) f] with q hq
  rw [hq, show boostSpatialPi hm (poincareTrans a).rot⁻¹ q = q from funext fun k => by
    change boostSpatial hm (1 : SL2C)⁻¹ (q k) = q k; rw [inv_one, boostSpatial_one]; rfl]; rfl
private lemma fockSectorUnitary_trans_continuous {m : ℝ} (hm : 0 < m) (n : ℕ)
    (f : SectorLp (onShellMeasure m) true n) :
    Continuous fun a : Momentum => fockSectorUnitary hm n (poincareTrans a) f := by
  refine continuous_iff_seqContinuous.mpr fun a a₀ ha => ?_; rw [tendsto_iff_norm_sub_tendsto_zero]
  set μn := prodMeasure (onShellMeasure m) n
  let F : ℕ → (Fin n → (Fin 3 → ℝ)) → ℝ := fun k q => ‖(fockPhase hm (a k) q - fockPhase hm a₀ q) * f.1 q‖ ^ 2
  have hnorm_sq : ∀ k, ‖fockSectorUnitary hm n (poincareTrans (a k)) f -
      fockSectorUnitary hm n (poincareTrans a₀) f‖ ^ 2 = ∫ q, F k q ∂μn := fun k => by
    let δ : Lp ℂ 2 μn := fockLpUnitary hm n (poincareTrans (a k)) f.1 - fockLpUnitary hm n (poincareTrans a₀) f.1
    change ‖δ‖ ^ 2 = _
    have h1 : ‖δ‖ ^ 2 = ∫ q, ‖δ q‖ ^ 2 ∂μn := by
      have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) δ δ)
      rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) δ δ)] at hi; simpa only [inner_self_eq_norm_sq] using hi
    rw [h1]; refine integral_congr_ae ?_
    filter_upwards [Lp.coeFn_sub (fockLpUnitary hm n (poincareTrans (a k)) f.1)
        (fockLpUnitary hm n (poincareTrans a₀) f.1),
      fockLpUnitary_trans_coeFn hm n (a k) f.1, fockLpUnitary_trans_coeFn hm n a₀ f.1] with q hsub hak ha0
    simp only [δ, F, hsub, Pi.sub_apply, hak, ha0, sub_mul]
  have hmeas (k : ℕ) : AEStronglyMeasurable (F k) μn :=
    ((((continuous_fockPhase hm n (a k)).sub (continuous_fockPhase hm n a₀)).aestronglyMeasurable.mul
      (Lp.aestronglyMeasurable f.1)).norm).pow 2
  have hbound_int : Integrable (fun q => 4 * ‖f.1 q‖ ^ 2) μn :=
    ((by simpa only [RCLike.re_eq_complex_re.symm, inner_self_eq_norm_sq] using
      (L2.integrable_inner (𝕜 := ℂ) f.1 f.1).re : Integrable (fun q => ‖f.1 q‖ ^ 2) μn)).const_mul 4
  have hbound (k : ℕ) : ∀ᵐ q ∂μn, ‖F k q‖ ≤ 4 * ‖f.1 q‖ ^ 2 := ae_of_all _ fun q => by
    rw [Real.norm_of_nonneg (sq_nonneg _)]; simp only [norm_mul, mul_pow]
    have h1 := norm_fockPhase hm (a k) q; have h2 := norm_fockPhase hm a₀ q
    exact mul_le_mul_of_nonneg_right
      (by nlinarith [norm_sub_le (fockPhase hm (a k) q) (fockPhase hm a₀ q),
            norm_nonneg (fockPhase hm (a k) q - fockPhase hm a₀ q)]) (sq_nonneg _)
  have hlim : ∀ᵐ q ∂μn, Tendsto (fun k => F k q) atTop (𝓝 0) := ae_of_all _ fun q => by
    have hdot : Continuous fun b : Momentum => minkDot b (totalFourMom hm q) := by unfold minkDot; fun_prop
    have hc : Continuous fun b : Momentum => ‖(fockPhase hm b q - fockPhase hm a₀ q) * f.1 q‖ ^ 2 :=
      ((((Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp hdot))).sub
        continuous_const).mul continuous_const).norm).pow 2
    simpa [F, Function.comp_def] using hc.continuousAt.tendsto.comp ha
  have htend_sq : Tendsto (fun k => ‖fockSectorUnitary hm n (poincareTrans (a k)) f -
      fockSectorUnitary hm n (poincareTrans a₀) f‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hnorm_sq]; simpa using tendsto_integral_of_dominated_convergence (fun q => 4 * ‖f.1 q‖ ^ 2) hmeas hbound_int hbound hlim
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp htend_sq
private lemma fock_trans_sub_apply {m : ℝ} (hm : 0 < m) (a b : Momentum)
    (Φ : BosonicFockDom m) (n : ℕ) :
    (bosonicFockPoincareRep hm (poincareTrans a) (fockDomEmbed m Φ) -
      bosonicFockPoincareRep hm (poincareTrans b) (fockDomEmbed m Φ)) n =
      fockSectorUnitary hm n (poincareTrans a) (Φ n) -
      fockSectorUnitary hm n (poincareTrans b) (Φ n) := rfl
private lemma norm_sub_le_three {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (T₁ T₂ : E →ₗᵢ[ℂ] E) (x y : E) :
    ‖T₁ x - T₂ x‖ ≤ ‖x - y‖ + ‖T₁ y - T₂ y‖ + ‖x - y‖ := by
  have h : T₁ x - T₂ x = T₁ (x - y) + (T₁ y - T₂ y) + T₂ (y - x) := by simp only [map_sub]; abel
  rw [h]
  have h1 := norm_add_le (T₁ (x - y) + (T₁ y - T₂ y)) (T₂ (y - x))
  have h2 := norm_add_le (T₁ (x - y)) (T₁ y - T₂ y)
  rw [T₂.norm_map, norm_sub_rev y x] at h1; rw [T₁.norm_map] at h2; linarith

/-- **Strong Continuity of Spacetime Translations on `BosonicFockHilbert m`.** -/
theorem bosonicFockPoincareRep_trans_continuous {m : ℝ} (hm : 0 < m) (Ψ : BosonicFockHilbert m) :
    Continuous fun a : Momentum => bosonicFockPoincareRep hm (poincareTrans a) Ψ := by
  refine continuous_iff_continuousAt.mpr fun a₀ => Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (fockTrunc_tendsto m Ψ) (ε / 3) (by positivity)
  let φ : BosonicFockHilbert m := fockDomEmbed m (fockTrunc m N Ψ)
  have hφ_dist : ‖Ψ - φ‖ < ε / 3 := by rw [norm_sub_rev]; simpa [φ, dist_eq_norm] using hN N le_rfl
  have hφ_sq (a : Momentum) : ‖bosonicFockPoincareRep hm (poincareTrans a) φ -
      bosonicFockPoincareRep hm (poincareTrans a₀) φ‖ ^ 2 =
      ∑ n ∈ Finset.range N, ‖fockSectorUnitary hm n (poincareTrans a) (Ψ n) -
        fockSectorUnitary hm n (poincareTrans a₀) (Ψ n)‖ ^ 2 := by
    rw [bosonicFockHilbert_norm_sq_eq_tsum, tsum_eq_sum (s := Finset.range N) fun n hn => by
      dsimp only [φ]; rw [fock_trans_sub_apply, fockTrunc_apply, if_neg (mt Finset.mem_range.mpr hn)]; simp]
    refine Finset.sum_congr rfl fun n hn => ?_
    dsimp only [φ]; rw [fock_trans_sub_apply, fockTrunc_apply, if_pos (Finset.mem_range.mp hn)]
  have hcont_sq : Continuous fun a : Momentum =>
      ∑ n ∈ Finset.range N, ‖fockSectorUnitary hm n (poincareTrans a) (Ψ n) -
        fockSectorUnitary hm n (poincareTrans a₀) (Ψ n)‖ ^ 2 :=
    continuous_finsetSum _ fun n _ =>
      (((fockSectorUnitary_trans_continuous hm n (Ψ n)).sub continuous_const).norm).pow 2
  have hlim0 : Tendsto (fun a : Momentum => ‖bosonicFockPoincareRep hm (poincareTrans a) φ -
      bosonicFockPoincareRep hm (poincareTrans a₀) φ‖ ^ 2) (𝓝 a₀) (𝓝 0) := by
    simp_rw [hφ_sq]; simpa using (hcont_sq.continuousAt (x := a₀)).tendsto
  filter_upwards [Metric.tendsto_nhds.mp hlim0 ((ε / 3) ^ 2) (by positivity)] with a ha
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at ha
  have hφ_lt : ‖bosonicFockPoincareRep hm (poincareTrans a) φ -
      bosonicFockPoincareRep hm (poincareTrans a₀) φ‖ < ε / 3 := by
    nlinarith [norm_nonneg (bosonicFockPoincareRep hm (poincareTrans a) φ -
      bosonicFockPoincareRep hm (poincareTrans a₀) φ)]
  rw [dist_eq_norm]
  linarith [norm_sub_le_three (bosonicFockPoincareRep hm (poincareTrans a))
    (bosonicFockPoincareRep hm (poincareTrans a₀)) Ψ φ]

/-- Explicit total-momentum spectral measure `ν_Ψ` on `Momentum` for any `Ψ : BosonicFockHilbert m`. -/
def fockSpectralMeasure {m : ℝ} (hm : 0 < m) (Ψ : BosonicFockHilbert m) : Measure Momentum :=
  Measure.sum fun n : ℕ =>
    Measure.map (totalFourMom hm (n := n))
      ((prodMeasure (onShellMeasure m) n).withDensity fun q => ENNReal.ofReal (‖(Ψ n).1 q‖ ^ 2))
private lemma fockSpectralMeasure_isFinite {m : ℝ} (hm : 0 < m) (Ψ : BosonicFockHilbert m) :
    IsFiniteMeasure (fockSpectralMeasure hm Ψ) := ⟨by
  rw [fockSpectralMeasure, Measure.sum_apply _ MeasurableSet.univ]
  have hterm (n : ℕ) : Measure.map (totalFourMom hm (n := n))
      ((prodMeasure (onShellMeasure m) n).withDensity fun q => ENNReal.ofReal (‖(Ψ n).1 q‖ ^ 2)) Set.univ =
      ENNReal.ofReal (‖Ψ n‖ ^ 2) := by
    rw [Measure.map_apply (continuous_totalFourMom hm n).measurable MeasurableSet.univ,
      Set.preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint : Integrable (fun q => ‖(Ψ n).1 q‖ ^ 2) (prodMeasure (onShellMeasure m) n) := by
      simpa only [RCLike.re_eq_complex_re.symm, inner_self_eq_norm_sq] using
        (L2.integrable_inner (𝕜 := ℂ) (Ψ n).1 (Ψ n).1).re
    have hnorm : ‖Ψ n‖ ^ 2 = ∫ q, ‖(Ψ n).1 q‖ ^ 2 ∂(prodMeasure (onShellMeasure m) n) := by
      have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) (Ψ n).1 (Ψ n).1)
      rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) (Ψ n).1 (Ψ n).1)] at hi
      change ‖(Ψ n).1‖ ^ 2 = _; simpa only [inner_self_eq_norm_sq] using hi
    rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun _ => sq_nonneg _), ← hnorm]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (bosonicFockHilbert_summable_norm_sq m Ψ)]
  exact ENNReal.ofReal_lt_top⟩
private lemma fockSpectralMeasure_sector_fourier {m : ℝ} (hm : 0 < m) (n : ℕ)
    (f : SectorLp (onShellMeasure m) true n) (a : Momentum) :
    ∫ p : Momentum, Complex.exp (I * (minkDot a p : ℂ))
        ∂(Measure.map (totalFourMom hm (n := n))
          ((prodMeasure (onShellMeasure m) n).withDensity fun q => ENNReal.ofReal (‖f.1 q‖ ^ 2))) =
      ⟪f, fockSectorUnitary hm n (poincareTrans a) f⟫_ℂ := by
  have hcont_exp : Continuous fun p : Momentum => Complex.exp (I * (minkDot a p : ℂ)) := by unfold minkDot; fun_prop
  set μn := prodMeasure (onShellMeasure m) n
  have haem : AEMeasurable (fun q => ENNReal.ofReal (‖f.1 q‖ ^ 2)) μn :=
    ((Lp.aestronglyMeasurable f.1).norm.pow 2).aemeasurable.ennreal_ofReal
  rw [integral_map (continuous_totalFourMom hm n).measurable.aemeasurable hcont_exp.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul₀ haem (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  change _ = ⟪f.1, fockLpUnitary hm n (poincareTrans a) f.1⟫_ℂ; rw [L2.inner_def]
  refine integral_congr_ae ((fockLpUnitary_trans_coeFn hm n a f.1).mono fun q hq => ?_)
  dsimp only; rw [ENNReal.toReal_ofReal (sq_nonneg _), Complex.real_smul, hq, RCLike.inner_apply,
    mul_assoc, Complex.mul_conj', Complex.ofReal_pow]; unfold fockPhase; ring
private lemma fockSpectralMeasure_fourier {m : ℝ} (hm : 0 < m) (Ψ : BosonicFockHilbert m) (a : Momentum) :
    ∫ p : Momentum, Complex.exp (I * (minkDot a p : ℂ)) ∂(fockSpectralMeasure hm Ψ) =
      ⟪Ψ, bosonicFockPoincareRep hm (poincareTrans a) Ψ⟫_ℂ := by
  have : IsFiniteMeasure (fockSpectralMeasure hm Ψ) := fockSpectralMeasure_isFinite hm Ψ
  have hcont_exp : Continuous fun p : Momentum => Complex.exp (I * (minkDot a p : ℂ)) := by unfold minkDot; fun_prop
  have hint_sum : Integrable (fun p : Momentum => Complex.exp (I * (minkDot a p : ℂ))) (fockSpectralMeasure hm Ψ) :=
    (integrable_const (1 : ℝ)).mono' hcont_exp.aestronglyMeasurable
      (ae_of_all _ fun p => by rw [mul_comm I, Complex.norm_exp_ofReal_mul_I])
  rw [fockSpectralMeasure, integral_sum_measure hint_sum, lp.inner_eq_tsum]
  exact tsum_congr fun n => fockSpectralMeasure_sector_fourier hm n (Ψ n) a

/-- **Exact SNAG Forward-Cone Spectral Condition on `BosonicFockHilbert m`.** -/
theorem bosonicFockPoincareRep_spectral_condition {m : ℝ} (hm : 0 < m) :
    (snagCovariantMomentumPVM (bosonicFockPoincareRep hm)
      (bosonicFockPoincareRep_trans_continuous hm)).E ClosedForwardCone = 1 := by
  let P := snagCovariantMomentumPVM (bosonicFockPoincareRep hm) (bosonicFockPoincareRep_trans_continuous hm)
  refine ContinuousLinearMap.ext fun Ψ => ?_
  have : IsFiniteMeasure (fockSpectralMeasure hm Ψ) := fockSpectralMeasure_isFinite hm Ψ
  have hμ : P.spectralMeasure Ψ = fockSpectralMeasure hm Ψ := measure_eq_of_minkFourier_eq fun a =>
    (P.trans_spectral a Ψ).symm.trans (fockSpectralMeasure_fourier hm Ψ a).symm
  have hcompl_zero : fockSpectralMeasure hm Ψ ClosedForwardConeᶜ = 0 := by
    rw [fockSpectralMeasure, Measure.sum_apply _ closedForwardCone_measurable.compl]
    refine ENNReal.tsum_eq_zero.mpr fun n => ?_
    rw [Measure.map_apply (continuous_totalFourMom hm n).measurable closedForwardCone_measurable.compl,
      show (totalFourMom hm (n := n)) ⁻¹' ClosedForwardConeᶜ = ∅ from
        Set.eq_empty_iff_forall_notMem.mpr fun q hq => hq (totalFourMom_mem_closedForwardCone hm q), measure_empty]
  have hnorm : ‖P.E ClosedForwardConeᶜ Ψ‖ ^ 2 = 0 := by
    have h1 := P.spectralMeasure_apply Ψ closedForwardCone_measurable.compl
    rw [hμ, hcompl_zero] at h1; exact (ENNReal.ofReal_eq_zero.mp h1.symm).antisymm (sq_nonneg _)
  have hcomp := congr_arg (fun T : BosonicFockHilbert m →L[ℂ] BosonicFockHilbert m => T Ψ)
    (pvm_compl P closedForwardCone_measurable)
  change P.E ClosedForwardConeᶜ Ψ = Ψ - P.E ClosedForwardCone Ψ at hcomp
  rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm)] at hcomp; exact (sub_eq_zero.mp hcomp.symm).symm

/-! ### Section 4: Vacuum, Orthogonal Witness & Infinite-Dimensionality -/

private lemma lp_norm_sq_eq_integral {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) f f)
  rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)] at hi; simpa only [inner_self_eq_norm_sq] using hi

/-- Unit Fock vacuum `Ω ∈ BosonicFockHilbert m`. -/
def bosonicFockVac (m : ℝ) : BosonicFockHilbert m := fockDomEmbed m (bosonVac m)
lemma bosonicFockVac_mem_domain (m : ℝ) : bosonicFockVac m ∈ bosonicFockDomain m := ⟨bosonVac m, rfl⟩
theorem bosonicFockVac_norm (m : ℝ) : ‖bosonicFockVac m‖ = 1 := by
  have hsq : ‖bosonicFockVac m‖ ^ 2 = 1 := by
    have h := congr_arg Complex.re (fockDomEmbed_inner m (bosonVac m) (bosonVac m))
    rwa [fockInner_vac_vac, Complex.one_re, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] at h
  nlinarith [norm_nonneg (bosonicFockVac m)]
theorem bosonicFockVac_inv {m : ℝ} (hm : 0 < m) (g : PoincareCover) :
    bosonicFockPoincareRep hm g (bosonicFockVac m) = bosonicFockVac m := by
  refine lp.ext (funext fun n => ?_)
  change bosonicFockPoincareRep hm g (bosonicFockVac m) n = bosonicFockVac m n
  rw [bosonicFockPoincareRep_apply]
  cases n with
  | zero =>
    apply Subtype.ext; apply Lp.ext
    filter_upwards [fockLpUnitary_coeFn hm 0 g (bosonicFockVac m 0).1] with q hq
    change (fockLpUnitary hm 0 g (bosonicFockVac m 0).1) q = (bosonicFockVac m 0).1 q; rw [hq]
    rw [show boostSpatialPi hm g.rot⁻¹ q = q from funext fun k => Fin.elim0 k,
      show fockPhase hm g.trans q = 1 by simp [fockPhase, totalFourMom, minkDot], one_mul]
  | succ k =>
    rw [show bosonicFockVac m (k + 1) = 0 from DFinsupp.single_eq_of_ne (Nat.succ_ne_zero k), map_zero]
private lemma symGaussianProd_memLp {m : ℝ} (hm : 0 < m) (n : ℕ) :
    MemLp (fun q : Fin n → (Fin 3 → ℝ) => ∏ k : Fin n, fourierOnShell hm gaussianTest4D (q k)) 2
      (prodMeasure (onShellMeasure m) n) := by
  have hcg : Continuous (fourierOnShell hm gaussianTest4D) := by
    rw [show fourierOnShell hm gaussianTest4D = fun q =>
        ((Real.pi ^ 2 * Real.exp (-(∑ μ : Fin 4, onShellFourMom hm q μ ^ 2) / 4) : ℝ) : ℂ) from
      funext fun q => fourier4D_gaussianTest4D _]
    exact Complex.continuous_ofReal.comp (continuous_const.mul (Real.continuous_exp.comp
      ((continuous_finsetSum _ fun μ _ => ((continuous_apply μ).comp (continuous_onShellFourMom hm)).pow 2).neg.div_const 4)))
  refine (memLp_two_iff_integrable_sq_norm
    (continuous_finsetProd _ fun k _ => hcg.comp (continuous_apply k)).aestronglyMeasurable).mpr ?_
  refine (Integrable.fin_nat_prod (μ := fun _ : Fin n => onShellMeasure m)
    (f := fun _ x => ‖fourierOnShell hm gaussianTest4D x‖ ^ 2) fun _ =>
      (memLp_fourierOnShell_gaussian hm).norm.integrable_sq).congr (ae_of_all _ fun q => ?_)
  simp [norm_prod, Finset.prod_pow]
private def symGaussianProd {m : ℝ} (hm : 0 < m) (n : ℕ) : SectorLp (onShellMeasure m) true n :=
  ⟨(symGaussianProd_memLp hm n).toLp _, fun σ => Lp.ext (by
    filter_upwards [permComp_coeFn (onShellMeasure m) σ ((symGaussianProd_memLp hm n).toLp _),
      (measurePreserving_perm (onShellMeasure m) σ).quasiMeasurePreserving.ae_eq_comp (symGaussianProd_memLp hm n).coeFn_toLp,
      Lp.coeFn_smul (permSign true σ) ((symGaussianProd_memLp hm n).toLp _), (symGaussianProd_memLp hm n).coeFn_toLp]
      with q h1 h2 h3 h4
    simp only [Function.comp_apply, permEquiv_apply] at h2
    rw [h1, h2, h3, Pi.smul_apply, h4]; simp only [permSign, ↓reduceIte, one_smul]
    exact Equiv.prod_comp σ fun k => fourierOnShell hm gaussianTest4D (q k))⟩
private lemma symGaussianProd_norm_pos {m : ℝ} (hm : 0 < m) (n : ℕ) : 0 < ‖symGaussianProd hm n‖ := by
  let g₁ := posShellLp hm (gaussianTestFn4D hm)
  have hg₁_sq : 0 < ∫ x : Fin 3 → ℝ, ‖fourierOnShell hm gaussianTest4D x‖ ^ 2 ∂(onShellMeasure m) := by
    have hnorm : ‖g₁‖ ^ 2 = ∫ x, ‖fourierOnShell hm gaussianTest4D x‖ ^ 2 ∂(onShellMeasure m) :=
      (lp_norm_sq_eq_integral g₁).trans (integral_congr_ae ((memLp_fourierOnShell_gaussian hm).coeFn_toLp.mono
        fun x hx => by change ‖((memLp_fourierOnShell_gaussian hm).toLp _ x)‖ ^ 2 = _; rw [hx]))
    have hre := congr_arg Complex.re (inner_shellLp_eq_freeScalarW2 hm (memLp_fourierOnShell_gaussian hm) (memLp_fourierOnShell_gaussian hm))
    rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] at hre
    change ‖g₁‖ ^ 2 = _ at hre; rw [← hnorm, hre]; exact freeScalarW2_gaussian_pos hm
  have hsq : ‖symGaussianProd hm n‖ ^ 2 = (∫ x, ‖fourierOnShell hm gaussianTest4D x‖ ^ 2 ∂(onShellMeasure m)) ^ n := by
    change ‖(symGaussianProd hm n).1‖ ^ 2 = _; rw [lp_norm_sq_eq_integral]
    rw [integral_congr_ae ((symGaussianProd_memLp hm n).coeFn_toLp.mono fun q hq => by
      change ‖((symGaussianProd_memLp hm n).toLp _ q)‖ ^ 2 = _; rw [hq, norm_prod, ← Finset.prod_pow])]
    unfold prodMeasure; rw [integral_fintype_prod_eq_prod (f := fun _ x => ‖fourierOnShell hm gaussianTest4D x‖ ^ 2)]; simp
  have hpos_sq : 0 < ‖symGaussianProd hm n‖ ^ 2 := by rw [hsq]; exact pow_pos hg₁_sq n
  nlinarith [norm_nonneg (symGaussianProd hm n)]
/-- Explicit orthonormal sequence of `n`-particle unit states in `BosonicFockHilbert m`. -/
def fockSectorUnit {m : ℝ} (hm : 0 < m) (n : ℕ) : BosonicFockHilbert m :=
  lp.single 2 n (((‖symGaussianProd hm n‖ : ℂ)⁻¹) • symGaussianProd hm n)
lemma fockSectorUnit_orthonormal {m : ℝ} (hm : 0 < m) : Orthonormal ℂ (fockSectorUnit hm) :=
  orthonormal_iff_ite.mpr fun i j => by
    unfold fockSectorUnit; rw [lp.inner_single_left]
    by_cases h : i = j
    · subst h; rw [if_pos rfl, lp.coeFn_single, Pi.single_eq_same, inner_self_eq_norm_sq_to_K,
        norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        inv_mul_cancel₀ (symGaussianProd_norm_pos hm i).ne']; simp
    · rw [if_neg h, lp.coeFn_single, Pi.single_eq_of_ne h, inner_zero_right]
lemma fockSectorUnit_norm {m : ℝ} (hm : 0 < m) (n : ℕ) : ‖fockSectorUnit hm n‖ = 1 :=
  (fockSectorUnit_orthonormal hm).1 n
/-- Explicit orthogonal unit 1-particle excited state witness. -/
theorem exists_unit_orth_to_bosonicFockVac {m : ℝ} (hm : 0 < m) :
    ∃ ψ : BosonicFockHilbert m, ⟪bosonicFockVac m, ψ⟫_ℂ = 0 ∧ ‖ψ‖ = 1 :=
  ⟨fockSectorUnit hm 1, by
    rw [fockSectorUnit, lp.inner_single_right,
      show bosonicFockVac m 1 = 0 from DFinsupp.single_eq_of_ne (by decide), inner_zero_left],
    fockSectorUnit_norm hm 1⟩
/-- `BosonicFockHilbert m` is genuinely infinite-dimensional over `ℂ`. -/
theorem bosonicFockHilbert_infiniteDimensional {m : ℝ} (hm : 0 < m) :
    ¬ FiniteDimensional ℂ (BosonicFockHilbert m) := fun _ => by
  have hle := (fockSectorUnit_orthonormal hm).linearIndependent.cardinal_le_rank
  rw [Cardinal.mk_nat] at hle; exact not_lt_of_ge hle (Module.rank_lt_aleph0 ℂ (BosonicFockHilbert m))

end
end EverythingIsALie.Spacetime.Wightman
