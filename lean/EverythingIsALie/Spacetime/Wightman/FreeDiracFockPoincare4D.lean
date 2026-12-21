/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wightman.FreeDiracWightman4D
import EverythingIsALie.Spacetime.Wightman.FreeScalarFockPoincare4D
import EverythingIsALie.Spacetime.Wigner.L2Representations

/-!
# Fermionic Fock Hilbert Space and Spin-1/2 Unitary Poincaré Representation

Constructs the complete fermionic CAR Fock Hilbert space `FermionicFockHilbert m` (`m > 0`) with
dense finite-particle domain `fermionicFockDomain m` and its sectorwise antisymmetric spin-1/2
unitary `PoincareCover` representation `fermionicFockPoincareRep hm` (acting by `W(A, A⁻¹ p)` on
particle modes and `W̄(A, A⁻¹ p)` on antiparticle modes).
-/

namespace EverythingIsALie.Spacetime.Wightman

open EverythingIsALie.Spacetime.Symmetries EverythingIsALie.Spacetime.Wigner EverythingIsALie.Spacetime.WightmanTube
open Matrix MeasureTheory Filter Topology
open _root_.Complex hiding eta
open scoped Classical Matrix InnerProductSpace ENNReal

noncomputable section

/-! ### Section 1: Complete Fermionic Fock Hilbert Space & Dense Finite-Particle Domain -/

/-- Complete fermionic CAR Fock Hilbert space `⨁_{n=0}^∞ ∧ⁿ L²(DiracModeIdx, diracModeMeasure m)`. -/
abbrev FermionicFockHilbert (m : ℝ) := lp (fun n : ℕ => SectorLp (diracModeMeasure m) false n) 2
lemma fermionicFockHilbert_complete (m : ℝ) : CompleteSpace (FermionicFockHilbert m) := inferInstance
private lemma memℓp_fermionicDom (m : ℝ) (Φ : FermionicFockDom m) : Memℓp (fun n : ℕ => Φ n) 2 :=
  memℓp_gen (summable_of_ne_finset_zero (s := Φ.support) fun n hn => by
    rw [DFinsupp.notMem_support_iff.mp hn]; simp)

/-- Isometric embedding of `FermionicFockDom m` into `FermionicFockHilbert m`. -/
def fermionicDomEmbed (m : ℝ) : FermionicFockDom m →ₗ[ℂ] FermionicFockHilbert m where
  toFun Φ := ⟨fun n => Φ n, memℓp_fermionicDom m Φ⟩
  map_add' _ _ := lp.ext (funext fun _ => rfl)
  map_smul' _ _ := lp.ext (funext fun _ => rfl)
@[simp] lemma fermionicDomEmbed_apply (m : ℝ) (Φ : FermionicFockDom m) (n : ℕ) :
    fermionicDomEmbed m Φ n = Φ n := rfl
theorem fermionicDomEmbed_inner (m : ℝ) (Φ Ψ : FermionicFockDom m) :
    ⟪fermionicDomEmbed m Φ, fermionicDomEmbed m Ψ⟫_ℂ = fockInner (diracModeMeasure m) Φ Ψ := by
  rw [lp.inner_eq_tsum, fockInner_eq_sum (diracModeMeasure m) Φ Ψ (Finset.Subset.refl _)]
  exact tsum_eq_sum fun n hn => by simp only [fermionicDomEmbed_apply, DFinsupp.notMem_support_iff.mp hn, inner_zero_left]
theorem fermionicDomEmbed_injective (m : ℝ) : Function.Injective (fermionicDomEmbed m) := fun _ _ h =>
  DFinsupp.ext fun n => congr_arg (fun x : FermionicFockHilbert m => x n) h

/-- Dense finite-particle Wightman domain inside `FermionicFockHilbert m` and equivalence with `FermionicFockDom m`. -/
def fermionicFockDomain (m : ℝ) : Submodule ℂ (FermionicFockHilbert m) := LinearMap.range (fermionicDomEmbed m)
def fermionicDomEquiv (m : ℝ) : FermionicFockDom m ≃ₗ[ℂ] fermionicFockDomain m :=
  LinearEquiv.ofInjective (fermionicDomEmbed m) (fermionicDomEmbed_injective m)
@[simp] lemma fermionicDomEquiv_coe (m : ℝ) (Φ : FermionicFockDom m) :
    ((fermionicDomEquiv m Φ : fermionicFockDomain m) : FermionicFockHilbert m) = fermionicDomEmbed m Φ := rfl
lemma fermionicFockHilbert_summable_norm_sq (m : ℝ) (Ψ : FermionicFockHilbert m) :
    Summable fun n : ℕ => ‖Ψ n‖ ^ 2 := by
  simpa using (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp Ψ.2
lemma fermionicFockHilbert_norm_sq_eq_tsum (m : ℝ) (Ψ : FermionicFockHilbert m) :
    ‖Ψ‖ ^ 2 = ∑' n : ℕ, ‖Ψ n‖ ^ 2 := by
  refine Complex.ofReal_injective ?_; rw [Complex.ofReal_tsum]
  simpa only [inner_self_eq_norm_sq_to_K, Complex.coe_algebraMap, Complex.ofReal_pow] using
    lp.inner_eq_tsum (𝕜 := ℂ) Ψ Ψ

/-- Finite-particle cutoff `P_N Ψ ∈ FermionicFockDom m` keeping sectors `< N`. -/
def fermionicFockTrunc (m : ℝ) (N : ℕ) (Ψ : FermionicFockHilbert m) : FermionicFockDom m :=
  ∑ n ∈ Finset.range N, DFinsupp.single n (Ψ n)
lemma fermionicFockTrunc_apply (m : ℝ) (N : ℕ) (Ψ : FermionicFockHilbert m) (n : ℕ) :
    fermionicFockTrunc m N Ψ n = if n < N then Ψ n else 0 := by
  unfold fermionicFockTrunc; rw [DFinsupp.finsetSum_apply]
  by_cases hn : n < N
  · rw [if_pos hn, Finset.sum_eq_single n (fun k _ hk => DFinsupp.single_eq_of_ne hk.symm)
      (fun h => (h (Finset.mem_range.mpr hn)).elim), DFinsupp.single_eq_same]
  · rw [if_neg hn]; exact Finset.sum_eq_zero fun k hk =>
      DFinsupp.single_eq_of_ne (fun h => hn (h ▸ Finset.mem_range.mp hk))
lemma fermionicFockTrunc_tendsto (m : ℝ) (Ψ : FermionicFockHilbert m) :
    Tendsto (fun N : ℕ => fermionicDomEmbed m (fermionicFockTrunc m N Ψ)) atTop (𝓝 Ψ) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsq : ∀ N : ℕ, ‖fermionicDomEmbed m (fermionicFockTrunc m N Ψ) - Ψ‖ ^ 2 =
      (∑' n : ℕ, ‖Ψ n‖ ^ 2) - ∑ n ∈ Finset.range N, ‖Ψ n‖ ^ 2 := fun N => by
    rw [fermionicFockHilbert_norm_sq_eq_tsum]
    have hpt : (fun n : ℕ => ‖(fermionicDomEmbed m (fermionicFockTrunc m N Ψ) - Ψ) n‖ ^ 2) =
        fun n => if n < N then 0 else ‖Ψ n‖ ^ 2 := funext fun n => by
      change ‖fermionicFockTrunc m N Ψ n - Ψ n‖ ^ 2 = _; rw [fermionicFockTrunc_apply]; split_ifs <;> simp
    rw [hpt]; have hs := fermionicFockHilbert_summable_norm_sq m Ψ; have hsplit := hs.sum_add_tsum_nat_add N
    have htail_sum : Summable (fun n : ℕ => if n < N then (0 : ℝ) else ‖Ψ n‖ ^ 2) :=
      hs.of_nonneg_of_le (fun n => by split_ifs <;> positivity) (fun n => by split_ifs <;> simp)
    have htail : ∑' n : ℕ, (if n < N then (0 : ℝ) else ‖Ψ n‖ ^ 2) = ∑' k : ℕ, ‖Ψ (k + N)‖ ^ 2 := by
      rw [← htail_sum.sum_add_tsum_nat_add N, Finset.sum_eq_zero (fun n hn => if_pos (Finset.mem_range.mp hn)), zero_add]
      exact tsum_congr fun k => if_neg (by omega)
    rw [htail]; linarith
  have htend_sq : Tendsto (fun N : ℕ => ‖fermionicDomEmbed m (fermionicFockTrunc m N Ψ) - Ψ‖ ^ 2) atTop (𝓝 0) := by
    simp_rw [hsq]
    have hsub := (tendsto_const_nhds (x := ∑' n : ℕ, ‖Ψ n‖ ^ 2)).sub
      (fermionicFockHilbert_summable_norm_sq m Ψ).hasSum.tendsto_sum_nat
    rwa [sub_self] at hsub
  simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _), Real.sqrt_zero] using
    Real.continuous_sqrt.continuousAt.tendsto.comp htend_sq

/-- `fermionicFockDomain m` is dense in `FermionicFockHilbert m`. -/
theorem fermionicFockDomain_dense (m : ℝ) : Dense (fermionicFockDomain m : Set (FermionicFockHilbert m)) :=
  fun Ψ => mem_closure_of_tendsto (fermionicFockTrunc_tendsto m Ψ)
    (Eventually.of_forall fun N => ⟨fermionicFockTrunc m N Ψ, rfl⟩)

/-! ### Section 2: Spin-1/2 Wigner Unitary & Fermionic Fock `PoincareCover` Representation -/

/-- Spin-1/2 `SU(2)` fiber matrix: `W` on particles (`isAnti = false`) and `W̄` on antiparticles (`isAnti = true`). -/
def wignerSpinHalfMat (isAnti : Bool) (W : SU2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if isAnti then W.1.1.map star else W.1.1
lemma wignerSpinHalfMat_one (isAnti : Bool) : wignerSpinHalfMat isAnti 1 = 1 := by
  cases isAnti <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [wignerSpinHalfMat]
lemma wignerSpinHalfMat_mul (isAnti : Bool) (W₁ W₂ : SU2) :
    wignerSpinHalfMat isAnti (W₁ * W₂) = wignerSpinHalfMat isAnti W₁ * wignerSpinHalfMat isAnti W₂ := by
  cases isAnti; · rfl
  · ext i j; simp [wignerSpinHalfMat, Matrix.mul_apply]
lemma wignerSpinHalfMat_conjTranspose_mul (isAnti : Bool) (W : SU2) :
    (wignerSpinHalfMat isAnti W)ᴴ * wignerSpinHalfMat isAnti W = 1 := by
  have hU : W.1.1ᴴ * W.1.1 = 1 := mul_eq_one_comm.mp W.2
  cases isAnti; · exact hU
  · ext i j; have hij := congr_arg star (congr_fun (congr_fun hU i) j)
    simpa [wignerSpinHalfMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      star_sum, star_mul', apply_ite star] using hij
lemma norm_wignerSpinHalfMat_entry_le_one (isAnti : Bool) (W : SU2) (i j : Fin 2) :
    ‖wignerSpinHalfMat isAnti W i j‖ ≤ 1 := by
  have h1 := congr_arg Complex.re (congr_fun (congr_fun (wignerSpinHalfMat_conjTranspose_mul isAnti W) j) j)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq, Complex.one_re,
    Fin.sum_univ_two, Complex.add_re, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.ofReal_re] at h1
  fin_cases i
  · change ‖wignerSpinHalfMat isAnti W 0 j‖ ≤ 1
    nlinarith [norm_nonneg (wignerSpinHalfMat isAnti W 0 j), norm_nonneg (wignerSpinHalfMat isAnti W 1 j)]
  · change ‖wignerSpinHalfMat isAnti W 1 j‖ ≤ 1
    nlinarith [norm_nonneg (wignerSpinHalfMat isAnti W 0 j), norm_nonneg (wignerSpinHalfMat isAnti W 1 j)]

/-- Wigner rotation `W(A, A⁻¹ p(q)) ∈ SU(2)` evaluated on `Fin 3 → ℝ`. -/
def diracWignerRot {m : ℝ} (hm : 0 < m) (A : SL2C) (q : Fin 3 → ℝ) : SU2 :=
  wignerRotSU2 hm A (massShellChart hm (boostSpatial hm A⁻¹ q))

private lemma continuous_massiveBoost_val_dirac {m : ℝ} (hm : 0 < m) :
    Continuous fun q : Fin 3 → ℝ => (massiveBoost hm (massShellChart hm q)).1 := by
  have hcomp (μ : Fin 4) : Continuous fun q : Fin 3 → ℝ => (massShellChart hm q).1 μ :=
    (continuous_apply μ).comp (continuous_onShellFourMom hm)
  have hden : Continuous fun q : Fin 3 → ℝ => (Real.sqrt (2 * m * ((massShellChart hm q).1 0 + m)) : ℂ)⁻¹ :=
    (Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.mul ((hcomp 0).add continuous_const)))).inv₀
      fun q => Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (mul_pos (by positivity) (add_pos (massShellChart hm q).2.2 hm))).ne'
  have hpauli : Continuous fun q : Fin 3 → ℝ => pauliMat (massShellChart hm q).1 :=
    continuous_pi fun i => continuous_pi fun j => by
      fin_cases i <;> fin_cases j
      · exact Complex.continuous_ofReal.comp ((hcomp 0).add (hcomp 3))
      · exact (Complex.continuous_ofReal.comp (hcomp 1)).sub ((Complex.continuous_ofReal.comp (hcomp 2)).mul continuous_const)
      · exact (Complex.continuous_ofReal.comp (hcomp 1)).add ((Complex.continuous_ofReal.comp (hcomp 2)).mul continuous_const)
      · exact Complex.continuous_ofReal.comp ((hcomp 0).sub (hcomp 3))
  exact hden.smul (hpauli.add continuous_const)

lemma continuous_diracWignerRot_val {m : ℝ} (hm : 0 < m) (A : SL2C) :
    Continuous fun q : Fin 3 → ℝ => (diracWignerRot hm A q).1.1 := by
  have hL := continuous_massiveBoost_val_dirac hm
  have hsl2_inv : ∀ B : SL2C, (B⁻¹).1 = Matrix.adjugate B.1 := fun B => by
    have h1 : B.1 * Matrix.adjugate B.1 = 1 := by rw [Matrix.mul_adjugate, B.2, one_smul]
    calc (B⁻¹).1 = (B⁻¹).1 * (B.1 * Matrix.adjugate B.1) := by rw [h1, Matrix.mul_one]
      _ = ((B⁻¹).1 * B.1) * Matrix.adjugate B.1 := (Matrix.mul_assoc _ _ _).symm
      _ = Matrix.adjugate B.1 := by rw [show (B⁻¹).1 * B.1 = 1 from congr_arg Subtype.val (inv_mul_cancel B), Matrix.one_mul]
  have hLA_eq (q : Fin 3 → ℝ) : sl2ActMassShell A (massShellChart hm (boostSpatial hm A⁻¹ q)) = massShellChart hm q := by
    apply Subtype.ext; change sl2Act A (onShellFourMom hm (boostSpatial hm A⁻¹ q)) = onShellFourMom hm q
    unfold onShellFourMom boostSpatial; rw [massShellChart_spatialOfMassShell]
    change sl2Act A (sl2Act A⁻¹ (massShellChart hm q).1) = _; rw [← sl2Act_mul, mul_inv_cancel, sl2Act_one]
  have hent (r c : Fin 2) : Continuous fun q : Fin 3 → ℝ => (massiveBoost hm (massShellChart hm q)).1 r c :=
    (continuous_apply c).comp ((continuous_apply r).comp hL)
  have hinv : Continuous fun q : Fin 3 → ℝ => ((massiveBoost hm (massShellChart hm q))⁻¹).1 := by
    simp_rw [hsl2_inv]; refine continuous_pi fun i => continuous_pi fun j => ?_; fin_cases i <;> fin_cases j
    · exact (hent 1 1).congr fun _ => by simp [Matrix.adjugate_fin_two]
    · exact (hent 0 1).neg.congr fun _ => by simp [Matrix.adjugate_fin_two]
    · exact (hent 1 0).neg.congr fun _ => by simp [Matrix.adjugate_fin_two]
    · exact (hent 0 0).congr fun _ => by simp [Matrix.adjugate_fin_two]
  have hval : (fun q : Fin 3 → ℝ => (diracWignerRot hm A q).1.1) =
      fun q => ((massiveBoost hm (massShellChart hm q))⁻¹).1 * A.1 * (massiveBoost hm (massShellChart hm (boostSpatial hm A⁻¹ q))).1 :=
    funext fun q => by
      change ((massiveBoost hm (sl2ActMassShell A (massShellChart hm (boostSpatial hm A⁻¹ q))))⁻¹ * A *
        massiveBoost hm (massShellChart hm (boostSpatial hm A⁻¹ q))).1 = _; rw [hLA_eq]; rfl
  rw [hval]; exact (hinv.mul continuous_const).mul (hL.comp (continuous_boostSpatial hm A⁻¹))

/-- Total `n`-particle on-shell 4-momentum and translation phase on `Fin n → DiracModeIdx`. -/
def totalDiracFourMom {m : ℝ} (hm : 0 < m) {n : ℕ} (x : Fin n → DiracModeIdx) : Momentum :=
  ∑ k : Fin n, onShellFourMom hm (x k).2.2
theorem totalDiracFourMom_mem_closedForwardCone {m : ℝ} (hm : 0 < m) {n : ℕ}
    (x : Fin n → DiracModeIdx) : totalDiracFourMom hm x ∈ ClosedForwardCone :=
  totalFourMom_mem_closedForwardCone hm (fun k => (x k).2.2)
lemma continuous_totalDiracFourMom {m : ℝ} (hm : 0 < m) (n : ℕ) : Continuous (totalDiracFourMom hm (n := n)) :=
  continuous_finsetSum _ fun k _ => (continuous_onShellFourMom hm).comp (continuous_snd.comp (continuous_snd.comp (continuous_apply k)))
def diracFockPhase {m : ℝ} (hm : 0 < m) {n : ℕ} (a : Momentum) (x : Fin n → DiracModeIdx) : ℂ :=
  Complex.exp (I * (minkDot a (totalDiracFourMom hm x) : ℂ))
lemma continuous_diracFockPhase {m : ℝ} (hm : 0 < m) (n : ℕ) (a : Momentum) : Continuous (diracFockPhase hm (n := n) a) := by
  unfold diracFockPhase minkDot
  have hc (μ : Fin 4) : Continuous fun x : Fin n → DiracModeIdx => totalDiracFourMom hm x μ :=
    (continuous_apply μ).comp (continuous_totalDiracFourMom hm n)
  exact Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
    ((((continuous_const.mul (hc 0)).sub (continuous_const.mul (hc 1))).sub
      (continuous_const.mul (hc 2))).sub (continuous_const.mul (hc 3)))))
lemma norm_diracFockPhase {m : ℝ} (hm : 0 < m) {n : ℕ} (a : Momentum) (x : Fin n → DiracModeIdx) :
    ‖diracFockPhase hm a x‖ = 1 := by unfold diracFockPhase; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]

/-- Measure-preserving spin-shift and Lorentz boost map on `Fin n → DiracModeIdx`. -/
def diracModeShift {m : ℝ} (hm : 0 < m) (A : SL2C) (t : Fin 2) (x : DiracModeIdx) : DiracModeIdx :=
  (x.1, x.2.1 + t, boostSpatial hm A x.2.2)
def diracModeShiftPi {m : ℝ} (hm : 0 < m) {n : ℕ} (A : SL2C) (τ : Fin n → Fin 2)
    (x : Fin n → DiracModeIdx) : Fin n → DiracModeIdx :=
  fun k => diracModeShift hm A (τ k) (x k)
private lemma measurePreserving_add_fin2 (t : Fin 2) :
    MeasurePreserving (fun s : Fin 2 => s + t) (Measure.count : Measure (Fin 2)) Measure.count := by
  refine ⟨measurable_of_countable _, Measure.ext fun s _ => ?_⟩
  rw [Measure.map_apply (measurable_of_countable _) MeasurableSet.of_discrete,
    Measure.count_apply_finite _ (Set.toFinite _), Measure.count_apply_finite _ (Set.toFinite _)]
  congr 1
  exact Finset.card_bij (fun a _ => a + t) (fun a ha => by simpa [Set.mem_toFinset] using ha)
    (fun _ _ _ _ h => add_right_cancel h) (fun b hb => ⟨b - t, by simpa [Set.mem_toFinset] using hb, sub_add_cancel b t⟩)
lemma measurePreserving_diracModeShift {m : ℝ} (hm : 0 < m) (A : SL2C) (t : Fin 2) :
    MeasurePreserving (diracModeShift hm A t) (diracModeMeasure m) (diracModeMeasure m) :=
  (MeasurePreserving.id _).prod ((measurePreserving_add_fin2 t).prod (measurePreserving_boostSpatial hm A))
lemma measurePreserving_diracModeShiftPi {m : ℝ} (hm : 0 < m) (n : ℕ) (A : SL2C) (τ : Fin n → Fin 2) :
    MeasurePreserving (diracModeShiftPi hm A τ)
      (prodMeasure (diracModeMeasure m) n) (prodMeasure (diracModeMeasure m) n) :=
  MeasureTheory.measurePreserving_pi _ _ fun k => measurePreserving_diracModeShift hm A (τ k)

private lemma continuous_wignerSpinHalf_entry {m : ℝ} (hm : 0 < m) (A : SL2C) (t : Fin 2) :
    Continuous fun x : DiracModeIdx =>
      wignerSpinHalfMat x.1 (diracWignerRot hm A x.2.2) x.2.1 (x.2.1 + t) := by
  have h1 (b : Bool) (s : Fin 2) :
      Continuous fun q : Fin 3 → ℝ => wignerSpinHalfMat b (diracWignerRot hm A q) s (s + t) := by
    have hM := (continuous_apply (s + t)).comp ((continuous_apply s).comp (continuous_diracWignerRot_val hm A))
    cases b; · exact hM
    · exact Complex.continuous_conj.comp hM
  rw [continuous_iff_continuousAt]; intro ⟨b, s, q⟩
  have hopen : IsOpen (({b} : Set Bool) ×ˢ (({s} : Set (Fin 2)) ×ˢ (Set.univ : Set (Fin 3 → ℝ)))) :=
    (isOpen_discrete {b}).prod ((isOpen_discrete {s}).prod isOpen_univ)
  exact ((h1 b s).comp (continuous_snd.comp continuous_snd)).continuousAt.congr
    (Filter.eventually_of_mem (hopen.mem_nhds ⟨rfl, rfl, trivial⟩)
      fun ⟨b', s', q'⟩ ⟨hb, hs, _⟩ => by rw [Set.mem_singleton_iff] at hb hs; subst hb hs; rfl)

/-- Raw `n`-particle spin-1/2 Wigner action on `Fin n → DiracModeIdx`. -/
def diracLpUnitaryRaw {m : ℝ} (hm : 0 < m) {n : ℕ} (g : PoincareCover)
    (f : Lp ℂ 2 (prodMeasure (diracModeMeasure m) n)) (x : Fin n → DiracModeIdx) : ℂ :=
  diracFockPhase hm g.trans x *
    ∑ s' : Fin n → Fin 2,
      (∏ k : Fin n, wignerSpinHalfMat (x k).1 (diracWignerRot hm g.rot (x k).2.2) (x k).2.1 (s' k)) *
        f (fun k => ((x k).1, s' k, boostSpatial hm g.rot⁻¹ (x k).2.2))

private lemma diracLpUnitaryRaw_eq_shiftSum {m : ℝ} (hm : 0 < m) {n : ℕ} (g : PoincareCover)
    (f : Lp ℂ 2 (prodMeasure (diracModeMeasure m) n)) (x : Fin n → DiracModeIdx) :
    diracLpUnitaryRaw hm g f x =
      ∑ τ : Fin n → Fin 2,
        (diracFockPhase hm g.trans x *
          ∏ k : Fin n, wignerSpinHalfMat (x k).1 (diracWignerRot hm g.rot (x k).2.2) (x k).2.1 ((x k).2.1 + τ k)) *
          f (diracModeShiftPi hm g.rot⁻¹ τ x) := by
  unfold diracLpUnitaryRaw; rw [Finset.mul_sum]
  let e : (Fin n → Fin 2) ≃ (Fin n → Fin 2) :=
    { toFun := fun τ k => (x k).2.1 + τ k, invFun := fun s' k => s' k - (x k).2.1,
      left_inv := fun τ => funext fun k => add_sub_cancel_left _ _,
      right_inv := fun s' => funext fun k => add_sub_cancel _ _ }
  rw [← Equiv.sum_comp e]
  exact Finset.sum_congr rfl fun τ _ => by
    change diracFockPhase hm g.trans x *
      ((∏ k, wignerSpinHalfMat (x k).1 (diracWignerRot hm g.rot (x k).2.2) (x k).2.1 ((x k).2.1 + τ k)) *
        f (diracModeShiftPi hm g.rot⁻¹ τ x)) = _
    rw [mul_assoc]

private lemma diracLpUnitaryRaw_memLp {m : ℝ} (hm : 0 < m) {n : ℕ} (g : PoincareCover)
    (f : Lp ℂ 2 (prodMeasure (diracModeMeasure m) n)) :
    MemLp (diracLpUnitaryRaw hm g f) 2 (prodMeasure (diracModeMeasure m) n) := by
  rw [show diracLpUnitaryRaw hm g f = _ from funext (diracLpUnitaryRaw_eq_shiftSum hm g f)]
  refine memLp_finsetSum Finset.univ fun τ _ => ?_
  let c : (Fin n → DiracModeIdx) → ℂ := fun x =>
    diracFockPhase hm g.trans x *
      ∏ k : Fin n, wignerSpinHalfMat (x k).1 (diracWignerRot hm g.rot (x k).2.2) (x k).2.1 ((x k).2.1 + τ k)
  have hc_cont : Continuous c :=
    (continuous_diracFockPhase hm n g.trans).mul
      (continuous_finsetProd _ fun k _ => (continuous_wignerSpinHalf_entry hm g.rot (τ k)).comp (continuous_apply k))
  have hf_shift : MemLp (fun x => f (diracModeShiftPi hm g.rot⁻¹ τ x)) 2 (prodMeasure (diracModeMeasure m) n) :=
    (Lp.memLp f).comp_measurePreserving (measurePreserving_diracModeShiftPi hm n g.rot⁻¹ τ)
  refine MemLp.mono' hf_shift.norm (hc_cont.aestronglyMeasurable.mul hf_shift.1) (ae_of_all _ fun x => ?_)
  change ‖c x * f (diracModeShiftPi hm g.rot⁻¹ τ x)‖ ≤ ‖f (diracModeShiftPi hm g.rot⁻¹ τ x)‖
  rw [norm_mul]
  have hcb : ‖c x‖ ≤ 1 := by
    dsimp only [c]; rw [norm_mul, norm_diracFockPhase, one_mul, norm_prod]
    exact Finset.prod_le_one (fun _ _ => norm_nonneg _) fun k _ => norm_wignerSpinHalfMat_entry_le_one _ _ _ _
  exact mul_le_of_le_one_left (norm_nonneg _) hcb

private lemma prod_unitary_orth {n : ℕ} (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (hU : ∀ k, (U k)ᴴ * U k = 1) (s' s'' : Fin n → Fin 2) :
    (∑ s : Fin n → Fin 2, ∏ k : Fin n, star (U k (s k) (s' k)) * U k (s k) (s'' k)) =
      if s'' = s' then 1 else 0 := by
  rw [← Fintype.prod_sum fun k t => star (U k t (s' k)) * U k t (s'' k)]
  have hent (k : Fin n) : (∑ t : Fin 2, star (U k t (s' k)) * U k t (s'' k)) = if s' k = s'' k then 1 else 0 := by
    have h := congr_fun (congr_fun (hU k) (s' k)) (s'' k)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h
  simp_rw [hent]
  by_cases h : s'' = s'
  · subst h; simp
  · rw [if_neg h]; obtain ⟨k, hk⟩ : ∃ k, s' k ≠ s'' k := by
      by_contra hall; push Not at hall; exact h (funext fun k => (hall k).symm)
    exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)

private lemma sum_unitary_prod_norm_sq {n : ℕ} (U : Fin n → Matrix (Fin 2) (Fin 2) ℂ)
    (hU : ∀ k, (U k)ᴴ * U k = 1) (c : (Fin n → Fin 2) → ℂ) :
    ∑ s : Fin n → Fin 2, ‖∑ s' : Fin n → Fin 2, (∏ k : Fin n, U k (s k) (s' k)) * c s'‖ ^ 2 =
      ∑ s' : Fin n → Fin 2, ‖c s'‖ ^ 2 := by
  refine Complex.ofReal_injective ?_; push_cast
  have hsq (z : ℂ) : (‖z‖ : ℂ) ^ 2 = star z * z := by rw [Complex.star_def, Complex.conj_mul']
  simp_rw [hsq]
  have h1 : ∀ s : Fin n → Fin 2,
      star (∑ s', (∏ k, U k (s k) (s' k)) * c s') * (∑ s'', (∏ k, U k (s k) (s'' k)) * c s'') =
      ∑ s', ∑ s'', (star (c s') * c s'') * (∏ k, star (U k (s k) (s' k)) * U k (s k) (s'' k)) := fun s => by
    rw [star_sum, Finset.sum_mul]; refine Finset.sum_congr rfl fun s' _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun s'' _ => ?_
    rw [star_mul, star_prod, Finset.prod_mul_distrib]; ring
  simp_rw [h1]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun s' _ => ?_
  rw [Finset.sum_comm]
  have h2 : ∑ s'' : Fin n → Fin 2, ∑ s : Fin n → Fin 2,
      (star (c s') * c s'') * (∏ k, star (U k (s k) (s' k)) * U k (s k) (s'' k)) =
      ∑ s'' : Fin n → Fin 2, (star (c s') * c s'') * (if s'' = s' then 1 else 0) :=
    Finset.sum_congr rfl fun s'' _ => by rw [← Finset.mul_sum, prod_unitary_orth U hU s' s'']
  rw [h2, Finset.sum_eq_single s' (fun s'' _ hne => by simp [hne]) (by simp)]; simp

lemma lp_norm_sq_eq_integral_dirac {X : Type*} [MeasurableSpace X] {μ : Measure X} (f : Lp ℂ 2 μ) :
    ‖f‖ ^ 2 = ∫ x, ‖f x‖ ^ 2 ∂μ := by
  have hi := congr_arg (RCLike.re (K := ℂ)) (L2.inner_def (𝕜 := ℂ) f f)
  rw [← integral_re (L2.integrable_inner (𝕜 := ℂ) f f)] at hi; simpa only [inner_self_eq_norm_sq] using hi

private lemma diracLpUnitaryRaw_shift_norm_sq {m : ℝ} (hm : 0 < m) {n : ℕ} (g : PoincareCover)
    (f : Lp ℂ 2 (prodMeasure (diracModeMeasure m) n)) (x : Fin n → DiracModeIdx) :
    ∑ α : Fin n → Fin 2, ‖diracLpUnitaryRaw hm g f (diracModeShiftPi hm 1 α x)‖ ^ 2 =
      ∑ α : Fin n → Fin 2, ‖f (diracModeShiftPi hm g.rot⁻¹ α x)‖ ^ 2 := by
  let e : (Fin n → Fin 2) ≃ (Fin n → Fin 2) :=
    { toFun := fun α k => (x k).2.1 + α k, invFun := fun s k => s k - (x k).2.1,
      left_inv := fun α => funext fun k => add_sub_cancel_left _ _,
      right_inv := fun s => funext fun k => add_sub_cancel _ _ }
  let gL : (Fin n → Fin 2) → ℝ := fun s => ‖∑ s' : Fin n → Fin 2,
    (∏ k, wignerSpinHalfMat (x k).1 (diracWignerRot hm g.rot (x k).2.2) (s k) (s' k)) *
      f (fun k => ((x k).1, s' k, boostSpatial hm g.rot⁻¹ (x k).2.2))‖ ^ 2
  let gR : (Fin n → Fin 2) → ℝ := fun s' => ‖f (fun k => ((x k).1, s' k, boostSpatial hm g.rot⁻¹ (x k).2.2))‖ ^ 2
  have hb (k : Fin n) : boostSpatial hm (1 : SL2C) (x k).2.2 = (x k).2.2 := congr_fun (boostSpatial_one hm) _
  have hL1 : ∑ α : Fin n → Fin 2, ‖diracLpUnitaryRaw hm g f (diracModeShiftPi hm 1 α x)‖ ^ 2 = ∑ s, gL s := by
    rw [← Equiv.sum_comp e gL]; refine Finset.sum_congr rfl fun α _ => ?_
    unfold diracLpUnitaryRaw; rw [norm_mul, norm_diracFockPhase, one_mul]
    refine congr_arg (fun z : ℂ => ‖z‖ ^ 2) (Finset.sum_congr rfl fun s' _ => ?_)
    refine congr_arg₂ (· * ·) (Finset.prod_congr rfl fun k _ => ?_) (congr_arg f (funext fun k => ?_))
    · dsimp only [diracModeShiftPi, diracModeShift, e]; rw [hb k]; rfl
    · dsimp only [diracModeShiftPi, diracModeShift]; rw [hb k]
  have hR1 : ∑ α : Fin n → Fin 2, ‖f (diracModeShiftPi hm g.rot⁻¹ α x)‖ ^ 2 = ∑ s', gR s' := by
    rw [← Equiv.sum_comp e gR]; exact Finset.sum_congr rfl fun α _ => rfl
  rw [hL1, hR1]
  exact sum_unitary_prod_norm_sq (fun k => wignerSpinHalfMat (x k).1 (diracWignerRot hm g.rot (x k).2.2))
    (fun k => wignerSpinHalfMat_conjTranspose_mul _ _) _

private def diracModeShiftPiEquiv {m : ℝ} (hm : 0 < m) {n : ℕ} (A : SL2C) (τ : Fin n → Fin 2) :
    (Fin n → DiracModeIdx) ≃ᵐ (Fin n → DiracModeIdx) where
  toFun := diracModeShiftPi hm A τ
  invFun := diracModeShiftPi hm A⁻¹ (fun k => -τ k)
  left_inv x := funext fun k => Prod.ext rfl (Prod.ext (add_neg_cancel_right _ _)
    (by change (boostSpatial hm A⁻¹ ∘ boostSpatial hm A) (x k).2.2 = (x k).2.2; rw [← boostSpatial_mul, inv_mul_cancel, boostSpatial_one]; rfl))
  right_inv x := funext fun k => Prod.ext rfl (Prod.ext (neg_add_cancel_right _ _)
    (by change (boostSpatial hm A ∘ boostSpatial hm A⁻¹) (x k).2.2 = (x k).2.2; rw [← boostSpatial_mul, mul_inv_cancel, boostSpatial_one]; rfl))
  measurable_toFun := (measurePreserving_diracModeShiftPi hm n A τ).measurable
  measurable_invFun := (measurePreserving_diracModeShiftPi hm n A⁻¹ (fun k => -τ k)).measurable

private lemma card_mul_integral_eq_sum_shift {m : ℝ} (hm : 0 < m) {n : ℕ} (A : SL2C)
    {φ : (Fin n → DiracModeIdx) → ℝ}
    (hφ : ∀ α : Fin n → Fin 2, Integrable (fun x => φ (diracModeShiftPi hm A α x)) (prodMeasure (diracModeMeasure m) n)) :
    (Fintype.card (Fin n → Fin 2) : ℝ) * ∫ x, φ x ∂(prodMeasure (diracModeMeasure m) n) =
      ∫ x, ∑ α : Fin n → Fin 2, φ (diracModeShiftPi hm A α x) ∂(prodMeasure (diracModeMeasure m) n) :=
  calc (Fintype.card (Fin n → Fin 2) : ℝ) * ∫ x, φ x ∂(prodMeasure (diracModeMeasure m) n)
      = ∑ _α : Fin n → Fin 2, ∫ x, φ x ∂(prodMeasure (diracModeMeasure m) n) := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ α : Fin n → Fin 2, ∫ x, φ (diracModeShiftPi hm A α x) ∂(prodMeasure (diracModeMeasure m) n) :=
        Finset.sum_congr rfl fun α _ =>
          ((measurePreserving_diracModeShiftPi hm n A α).integral_comp (diracModeShiftPiEquiv hm A α).measurableEmbedding φ).symm
    _ = _ := (integral_finsetSum Finset.univ fun α _ => hφ α).symm

private lemma diracLpUnitaryRaw_norm_sq {m : ℝ} (hm : 0 < m) {n : ℕ} (g : PoincareCover)
    (f : Lp ℂ 2 (prodMeasure (diracModeMeasure m) n)) :
    ‖(diracLpUnitaryRaw_memLp hm g f).toLp _‖ ^ 2 = ‖f‖ ^ 2 := by
  have hLHS : ‖(diracLpUnitaryRaw_memLp hm g f).toLp _‖ ^ 2 =
      ∫ x, ‖diracLpUnitaryRaw hm g f x‖ ^ 2 ∂(prodMeasure (diracModeMeasure m) n) :=
    (lp_norm_sq_eq_integral_dirac _).trans (integral_congr_ae ((diracLpUnitaryRaw_memLp hm g f).coeFn_toLp.mono
      fun x hx => by change ‖((diracLpUnitaryRaw_memLp hm g f).toLp _) x‖ ^ 2 = _; rw [hx]))
  have hcard : (Fintype.card (Fin n → Fin 2) : ℝ) ≠ 0 := by positivity
  rw [hLHS, lp_norm_sq_eq_integral_dirac f]
  refine mul_left_cancel₀ hcard ?_
  rw [card_mul_integral_eq_sum_shift hm 1 (fun α => ((diracLpUnitaryRaw_memLp hm g f).comp_measurePreserving (measurePreserving_diracModeShiftPi hm n 1 α)).norm.integrable_sq),
    card_mul_integral_eq_sum_shift hm g.rot⁻¹ (fun α => ((Lp.memLp f).comp_measurePreserving (measurePreserving_diracModeShiftPi hm n g.rot⁻¹ α)).norm.integrable_sq)]
  exact integral_congr_ae (ae_of_all _ (diracLpUnitaryRaw_shift_norm_sq hm g f))

/-- Unitary spin-1/2 `PoincareCover` action on `Lp ℂ 2 (prodMeasure (diracModeMeasure m) n)`. -/
def diracLpUnitary {m : ℝ} (hm : 0 < m) (n : ℕ) (g : PoincareCover) :
    Lp ℂ 2 (prodMeasure (diracModeMeasure m) n) →ₗᵢ[ℂ] Lp ℂ 2 (prodMeasure (diracModeMeasure m) n) where
  toLinearMap :=
    { toFun := fun f => (diracLpUnitaryRaw_memLp hm g f).toLp _
      map_add' := fun f₁ f₂ => Lp.ext (by
        have hsum_ae : ∀ τ : Fin n → Fin 2, ∀ᵐ x ∂(prodMeasure (diracModeMeasure m) n),
            (f₁ + f₂) (diracModeShiftPi hm g.rot⁻¹ τ x) =
              f₁ (diracModeShiftPi hm g.rot⁻¹ τ x) + f₂ (diracModeShiftPi hm g.rot⁻¹ τ x) :=
          fun τ => (measurePreserving_diracModeShiftPi hm n g.rot⁻¹ τ).quasiMeasurePreserving.ae (Lp.coeFn_add f₁ f₂)
        filter_upwards [(diracLpUnitaryRaw_memLp hm g (f₁ + f₂)).coeFn_toLp,
          (diracLpUnitaryRaw_memLp hm g f₁).coeFn_toLp, (diracLpUnitaryRaw_memLp hm g f₂).coeFn_toLp,
          Lp.coeFn_add ((diracLpUnitaryRaw_memLp hm g f₁).toLp _) ((diracLpUnitaryRaw_memLp hm g f₂).toLp _),
          ae_all_iff.mpr hsum_ae] with x h12 h1 h2 ha hfa
        change ((diracLpUnitaryRaw_memLp hm g (f₁ + f₂)).toLp _) x = _
        rw [h12, ha, Pi.add_apply, h1, h2, diracLpUnitaryRaw_eq_shiftSum, diracLpUnitaryRaw_eq_shiftSum,
          diracLpUnitaryRaw_eq_shiftSum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun τ _ => by rw [hfa τ, mul_add])
      map_smul' := fun c f => Lp.ext (by
        have hsm_ae : ∀ τ : Fin n → Fin 2, ∀ᵐ x ∂(prodMeasure (diracModeMeasure m) n),
            (c • f) (diracModeShiftPi hm g.rot⁻¹ τ x) = c * f (diracModeShiftPi hm g.rot⁻¹ τ x) :=
          fun τ => (measurePreserving_diracModeShiftPi hm n g.rot⁻¹ τ).quasiMeasurePreserving.ae (Lp.coeFn_smul c f)
        filter_upwards [(diracLpUnitaryRaw_memLp hm g (c • f)).coeFn_toLp,
          (diracLpUnitaryRaw_memLp hm g f).coeFn_toLp,
          Lp.coeFn_smul c ((diracLpUnitaryRaw_memLp hm g f).toLp _),
          ae_all_iff.mpr hsm_ae] with x h1 h2 hs hfs
        change ((diracLpUnitaryRaw_memLp hm g (c • f)).toLp _) x = _
        simp only [RingHom.id_apply]; rw [h1, hs, Pi.smul_apply, h2, smul_eq_mul, diracLpUnitaryRaw_eq_shiftSum,
          diracLpUnitaryRaw_eq_shiftSum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun τ _ => by rw [hfs τ]; ring) }
  norm_map' f := by
    change ‖(diracLpUnitaryRaw_memLp hm g f).toLp _‖ = ‖f‖
    have hsq := diracLpUnitaryRaw_norm_sq hm g f
    nlinarith [norm_nonneg ((diracLpUnitaryRaw_memLp hm g f).toLp _), norm_nonneg f]

lemma diracLpUnitary_coeFn {m : ℝ} (hm : 0 < m) (n : ℕ) (g : PoincareCover)
    (f : Lp ℂ 2 (prodMeasure (diracModeMeasure m) n)) :
    diracLpUnitary hm n g f =ᵐ[prodMeasure (diracModeMeasure m) n] diracLpUnitaryRaw hm g f :=
  (diracLpUnitaryRaw_memLp hm g f).coeFn_toLp
lemma diracLpUnitary_one {m : ℝ} (hm : 0 < m) (n : ℕ) :
    diracLpUnitary hm n 1 = LinearIsometry.id := LinearIsometry.ext fun f => Lp.ext (by
  filter_upwards [diracLpUnitary_coeFn hm n 1 f] with x hx
  change (diracLpUnitary hm n 1 f) x = f x; rw [hx]; unfold diracLpUnitaryRaw
  have hph : diracFockPhase hm (1 : PoincareCover).trans x = 1 := by
    simp [diracFockPhase, show (1 : PoincareCover).trans = 0 from rfl, minkDot_zero_left]
  have hW (k : Fin n) : diracWignerRot hm (1 : PoincareCover).rot (x k).2.2 = 1 := wignerRotSU2_one hm _
  rw [hph, one_mul]
  have hterm (s' : Fin n → Fin 2) :
      (∏ k : Fin n, wignerSpinHalfMat (x k).1 (diracWignerRot hm (1 : PoincareCover).rot (x k).2.2) (x k).2.1 (s' k)) =
        if s' = (fun k => (x k).2.1) then 1 else 0 := by
    simp_rw [hW, wignerSpinHalfMat_one, Matrix.one_apply]
    by_cases h : s' = fun k => (x k).2.1
    · subst h; simp
    · rw [if_neg h]
      obtain ⟨k, hk⟩ : ∃ k, (x k).2.1 ≠ s' k := by by_contra hall; push Not at hall; exact h (funext fun k => (hall k).symm)
      exact Finset.prod_eq_zero (Finset.mem_univ k) (if_neg hk)
  simp_rw [hterm]; rw [Finset.sum_eq_single (fun k => (x k).2.1) (fun s' _ hne => by simp [hne]) (by simp)]
  simp only [↓reduceIte, one_mul]
  congr 1; funext k; exact Prod.ext rfl (Prod.ext rfl (by
    change boostSpatial hm (1 : SL2C)⁻¹ (x k).2.2 = (x k).2.2; rw [inv_one, boostSpatial_one]; rfl)))

lemma diracLpUnitary_mul {m : ℝ} (hm : 0 < m) (n : ℕ) (g₁ g₂ : PoincareCover) :
    diracLpUnitary hm n (g₁ * g₂) = (diracLpUnitary hm n g₁).comp (diracLpUnitary hm n g₂) :=
  LinearIsometry.ext fun f => Lp.ext (by
    have hshift : ∀ τ : Fin n → Fin 2, ∀ᵐ x ∂(prodMeasure (diracModeMeasure m) n),
        diracLpUnitary hm n g₂ f (diracModeShiftPi hm g₁.rot⁻¹ τ x) = diracLpUnitaryRaw hm g₂ f (diracModeShiftPi hm g₁.rot⁻¹ τ x) :=
      fun τ => (measurePreserving_diracModeShiftPi hm n g₁.rot⁻¹ τ).quasiMeasurePreserving.ae (diracLpUnitary_coeFn hm n g₂ f)
    filter_upwards [diracLpUnitary_coeFn hm n (g₁ * g₂) f,
      diracLpUnitary_coeFn hm n g₁ (diracLpUnitary hm n g₂ f), ae_all_iff.mpr hshift] with x h12 h1 h2
    change (diracLpUnitary hm n (g₁ * g₂) f) x = (diracLpUnitary hm n g₁ (diracLpUnitary hm n g₂ f)) x; rw [h12, h1]
    have h2' (s₁ : Fin n → Fin 2) :
        diracLpUnitary hm n g₂ f (fun k => ((x k).1, s₁ k, boostSpatial hm g₁.rot⁻¹ (x k).2.2)) =
          diracLpUnitaryRaw hm g₂ f (fun k => ((x k).1, s₁ k, boostSpatial hm g₁.rot⁻¹ (x k).2.2)) := by
      have hxeq : diracModeShiftPi hm g₁.rot⁻¹ (fun k => s₁ k - (x k).2.1) x =
          fun k => ((x k).1, s₁ k, boostSpatial hm g₁.rot⁻¹ (x k).2.2) := funext fun k => by simp [diracModeShiftPi, diracModeShift]
      rw [← hxeq]; exact h2 (fun k => s₁ k - (x k).2.1)
    unfold diracLpUnitaryRaw; simp_rw [h2']; unfold diracLpUnitaryRaw
    have hboost (k : Fin n) : boostSpatial hm (g₁ * g₂).rot⁻¹ (x k).2.2 = boostSpatial hm g₂.rot⁻¹ (boostSpatial hm g₁.rot⁻¹ (x k).2.2) := by
      change boostSpatial hm (g₁.rot * g₂.rot)⁻¹ (x k).2.2 = _; rw [_root_.mul_inv_rev, boostSpatial_mul]; rfl
    have hrot (k : Fin n) : diracWignerRot hm (g₁ * g₂).rot (x k).2.2 =
        diracWignerRot hm g₁.rot (x k).2.2 * diracWignerRot hm g₂.rot (boostSpatial hm g₁.rot⁻¹ (x k).2.2) := by
      unfold diracWignerRot; rw [hboost k]; change wignerRotSU2 hm (g₁.rot * g₂.rot) _ = _; rw [wignerRotSU2_mul]; congr 2
      apply Subtype.ext; change sl2Act g₂.rot (onShellFourMom hm (boostSpatial hm g₂.rot⁻¹ (boostSpatial hm g₁.rot⁻¹ (x k).2.2))) = _
      unfold onShellFourMom boostSpatial; rw [massShellChart_spatialOfMassShell]
      change sl2Act g₂.rot (sl2Act g₂.rot⁻¹ _) = _; rw [← sl2Act_mul, mul_inv_cancel, sl2Act_one]
    have hph (s₁ : Fin n → Fin 2) : diracFockPhase hm (g₁ * g₂).trans x =
          diracFockPhase hm g₁.trans x * diracFockPhase hm g₂.trans (fun k => ((x k).1, s₁ k, boostSpatial hm g₁.rot⁻¹ (x k).2.2)) := by
      unfold diracFockPhase; rw [← Complex.exp_add]; congr 1
      change I * (minkDot (g₁.trans + sl2Act g₁.rot g₂.trans) (totalDiracFourMom hm x) : ℂ) = _
      have htot : totalDiracFourMom hm (fun k => ((x k).1, s₁ k, boostSpatial hm g₁.rot⁻¹ (x k).2.2)) = sl2Act g₁.rot⁻¹ (totalDiracFourMom hm x) :=
        totalFourMom_boostSpatialPi hm g₁.rot⁻¹ (fun k => (x k).2.2)
      rw [minkDot_add_left, minkDot_sl2Act_left, htot]; push_cast; ring
    rw [Finset.mul_sum, Finset.mul_sum]
    have hR : ∑ s₁ : Fin n → Fin 2, diracFockPhase hm g₁.trans x *
          ((∏ k, wignerSpinHalfMat (x k).1 (diracWignerRot hm g₁.rot (x k).2.2) (x k).2.1 (s₁ k)) *
            (diracFockPhase hm g₂.trans (fun k => ((x k).1, s₁ k, boostSpatial hm g₁.rot⁻¹ (x k).2.2)) *
              ∑ s₂ : Fin n → Fin 2, (∏ k, wignerSpinHalfMat (x k).1 (diracWignerRot hm g₂.rot (boostSpatial hm g₁.rot⁻¹ (x k).2.2)) (s₁ k) (s₂ k)) *
                f (fun k => ((x k).1, s₂ k, boostSpatial hm g₂.rot⁻¹ (boostSpatial hm g₁.rot⁻¹ (x k).2.2))))) =
        ∑ s₁ : Fin n → Fin 2, ∑ s₂ : Fin n → Fin 2, diracFockPhase hm (g₁ * g₂).trans x *
            ((∏ k, wignerSpinHalfMat (x k).1 (diracWignerRot hm g₁.rot (x k).2.2) (x k).2.1 (s₁ k) *
              wignerSpinHalfMat (x k).1 (diracWignerRot hm g₂.rot (boostSpatial hm g₁.rot⁻¹ (x k).2.2)) (s₁ k) (s₂ k)) *
              f (fun k => ((x k).1, s₂ k, boostSpatial hm (g₁ * g₂).rot⁻¹ (x k).2.2))) := by
      refine Finset.sum_congr rfl fun s₁ _ => ?_; rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s₂ _ => ?_; rw [Finset.prod_mul_distrib, hph s₁]; simp_rw [hboost]; ring
    rw [hR, Finset.sum_comm]; refine Finset.sum_congr rfl fun s₂ _ => ?_
    simp_rw [hrot, wignerSpinHalfMat_mul, Matrix.mul_apply, Fintype.prod_sum, Finset.sum_mul, Finset.mul_sum])

lemma diracLpUnitary_preserves_sector {m : ℝ} (hm : 0 < m) (n : ℕ) (g : PoincareCover)
    (f : SectorLp (diracModeMeasure m) false n) :
    diracLpUnitary hm n g f.1 ∈ SectorLp (diracModeMeasure m) false n := fun σ => Lp.ext (by
  have hperm : ∀ τ : Fin n → Fin 2, ∀ᵐ x ∂(prodMeasure (diracModeMeasure m) n),
      f.1 (diracModeShiftPi hm g.rot⁻¹ τ x ∘ σ) = permSign false σ * f.1 (diracModeShiftPi hm g.rot⁻¹ τ x) := fun τ => by
    filter_upwards [(measurePreserving_diracModeShiftPi hm n g.rot⁻¹ τ).quasiMeasurePreserving.ae (Lp.ext_iff.mp (f.2 σ)),
      (measurePreserving_diracModeShiftPi hm n g.rot⁻¹ τ).quasiMeasurePreserving.ae (permComp_coeFn (diracModeMeasure m) σ f.1),
      (measurePreserving_diracModeShiftPi hm n g.rot⁻¹ τ).quasiMeasurePreserving.ae (Lp.coeFn_smul (permSign false σ) f.1)]
      with x h1 h2 h3
    rw [← h2, h1, h3]; rfl
  filter_upwards [permComp_coeFn (diracModeMeasure m) σ (diracLpUnitary hm n g f.1),
    (measurePreserving_perm (diracModeMeasure m) σ).quasiMeasurePreserving.ae (diracLpUnitary_coeFn hm n g f.1),
    Lp.coeFn_smul (permSign false σ) (diracLpUnitary hm n g f.1), diracLpUnitary_coeFn hm n g f.1,
    ae_all_iff.mpr hperm] with x h1 h2 h3 h4 h5
  simp only [permEquiv_apply] at h2
  rw [h1, h2, h3, Pi.smul_apply, h4, smul_eq_mul]; unfold diracLpUnitaryRaw
  have hph : diracFockPhase hm g.trans (x ∘ σ) = diracFockPhase hm g.trans x := by
    unfold diracFockPhase totalDiracFourMom; simp only [Function.comp_apply]
    rw [Equiv.sum_comp σ fun k => onShellFourMom hm (x k).2.2]
  rw [hph, mul_left_comm]; congr 1; rw [Finset.mul_sum]
  let eσ : (Fin n → Fin 2) ≃ (Fin n → Fin 2) :=
    ⟨fun s' => s' ∘ σ, fun s' => s' ∘ σ.symm, fun s' => by ext k; simp, fun s' => by ext k; simp⟩
  rw [← Equiv.sum_comp eσ (fun s' : Fin n → Fin 2 =>
    (∏ k, wignerSpinHalfMat ((x ∘ σ) k).1 (diracWignerRot hm g.rot ((x ∘ σ) k).2.2) ((x ∘ σ) k).2.1 (s' k)) *
      f.1 (fun k => (((x ∘ σ) k).1, s' k, boostSpatial hm g.rot⁻¹ ((x ∘ σ) k).2.2)))]
  refine Finset.sum_congr rfl fun s' _ => ?_
  change (∏ k, wignerSpinHalfMat (x (σ k)).1 (diracWignerRot hm g.rot (x (σ k)).2.2) (x (σ k)).2.1 (s' (σ k))) *
      f.1 (fun k => ((x (σ k)).1, s' (σ k), boostSpatial hm g.rot⁻¹ (x (σ k)).2.2)) = _
  rw [Equiv.prod_comp σ fun k => wignerSpinHalfMat (x k).1 (diracWignerRot hm g.rot (x k).2.2) (x k).2.1 (s' k)]
  have hxeq : diracModeShiftPi hm g.rot⁻¹ (fun k => s' k - (x k).2.1) x =
      fun k => ((x k).1, s' k, boostSpatial hm g.rot⁻¹ (x k).2.2) :=
    funext fun k => by simp [diracModeShiftPi, diracModeShift]
  have hfσ : f.1 (fun k => ((x (σ k)).1, s' (σ k), boostSpatial hm g.rot⁻¹ (x (σ k)).2.2)) =
      permSign false σ * f.1 (fun k => ((x k).1, s' k, boostSpatial hm g.rot⁻¹ (x k).2.2)) := by
    have h5' := h5 (fun k => s' k - (x k).2.1); rw [hxeq] at h5'; exact h5'
  rw [hfσ]; ring)

/-- Sectorwise unitary `PoincareCover` representation on `SectorLp (diracModeMeasure m) false n`. -/
def diracSectorUnitary {m : ℝ} (hm : 0 < m) (n : ℕ) :
    PoincareCover →* (SectorLp (diracModeMeasure m) false n →ₗᵢ[ℂ] SectorLp (diracModeMeasure m) false n) where
  toFun g :=
    { toLinearMap :=
        { toFun := fun f => ⟨diracLpUnitary hm n g f.1, diracLpUnitary_preserves_sector hm n g f⟩
          map_add' := fun f₁ f₂ => Subtype.ext (map_add (diracLpUnitary hm n g) f₁.1 f₂.1)
          map_smul' := fun c f => Subtype.ext (map_smul (diracLpUnitary hm n g) c f.1) }
      norm_map' := fun f => (diracLpUnitary hm n g).norm_map f.1 }
  map_one' := LinearIsometry.ext fun f => Subtype.ext (by
    change diracLpUnitary hm n 1 f.1 = f.1; rw [diracLpUnitary_one]; rfl)
  map_mul' g₁ g₂ := LinearIsometry.ext fun f => Subtype.ext (by
    change diracLpUnitary hm n (g₁ * g₂) f.1 = diracLpUnitary hm n g₁ (diracLpUnitary hm n g₂ f.1)
    rw [diracLpUnitary_mul]; rfl)

/-- Canonical measurable equivalence between `Fin 1 → DiracModeIdx` and `DiracModeIdx`. -/
def fin1DiracEquiv : (Fin 1 → DiracModeIdx) ≃ᵐ DiracModeIdx :=
  MeasurableEquiv.funUnique (Fin 1) DiracModeIdx
lemma mp_fin1DiracEquiv (m : ℝ) :
    MeasurePreserving fin1DiracEquiv (prodMeasure (diracModeMeasure m) 1) (diracModeMeasure m) :=
  MeasureTheory.measurePreserving_funUnique (diracModeMeasure m) (Fin 1)

private def fermionicFockLinearOp {m : ℝ} (hm : 0 < m) (g : PoincareCover) :
    FermionicFockHilbert m →ₗ[ℂ] FermionicFockHilbert m where
  toFun Ψ := ⟨fun n => diracSectorUnitary hm n g (Ψ n), memℓp_gen (by
    simpa only [(diracSectorUnitary hm _ g).norm_map] using
      (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mp Ψ.2)⟩
  map_add' _ _ := lp.ext (funext fun n => map_add (diracSectorUnitary hm n g) _ _)
  map_smul' _ _ := lp.ext (funext fun n => map_smul (diracSectorUnitary hm n g) _ _)

/-- Full fermionic Fock-space unitary `PoincareCover` representation on `FermionicFockHilbert m`. -/
def fermionicFockPoincareRep {m : ℝ} (hm : 0 < m) :
    PoincareCover →* (FermionicFockHilbert m →ₗᵢ[ℂ] FermionicFockHilbert m) where
  toFun g :=
    { toLinearMap := fermionicFockLinearOp hm g
      norm_map' := fun Ψ => by
        have hsq : ‖fermionicFockLinearOp hm g Ψ‖ ^ 2 = ‖Ψ‖ ^ 2 := by
          rw [fermionicFockHilbert_norm_sq_eq_tsum, fermionicFockHilbert_norm_sq_eq_tsum]
          exact tsum_congr fun n => by change ‖diracSectorUnitary hm n g (Ψ n)‖ ^ 2 = _; rw [(diracSectorUnitary hm n g).norm_map]
        nlinarith [norm_nonneg (fermionicFockLinearOp hm g Ψ), norm_nonneg Ψ] }
  map_one' := LinearIsometry.ext fun Ψ => lp.ext (funext fun n => by
    change diracSectorUnitary hm n 1 (Ψ n) = Ψ n; rw [map_one]; rfl)
  map_mul' g₁ g₂ := LinearIsometry.ext fun Ψ => lp.ext (funext fun n => by
    change diracSectorUnitary hm n (g₁ * g₂) (Ψ n) = diracSectorUnitary hm n g₁ (diracSectorUnitary hm n g₂ (Ψ n))
    rw [map_mul]; rfl)
@[simp] lemma fermionicFockPoincareRep_apply {m : ℝ} (hm : 0 < m) (g : PoincareCover)
    (Ψ : FermionicFockHilbert m) (n : ℕ) :
    fermionicFockPoincareRep hm g Ψ n = diracSectorUnitary hm n g (Ψ n) := rfl

/-- Poincaré action restricted to `FermionicFockDom m`. -/
def fermionicDomPoincareAct {m : ℝ} (hm : 0 < m) (g : PoincareCover) :
    FermionicFockDom m →ₗ[ℂ] FermionicFockDom m :=
  DFinsupp.mapRange.linearMap fun n => (diracSectorUnitary hm n g).toLinearMap
@[simp] lemma fermionicDomPoincareAct_apply {m : ℝ} (hm : 0 < m) (g : PoincareCover)
    (Φ : FermionicFockDom m) (n : ℕ) :
    fermionicDomPoincareAct hm g Φ n = diracSectorUnitary hm n g (Φ n) := rfl
lemma fermionicFockPoincareRep_embed {m : ℝ} (hm : 0 < m) (g : PoincareCover) (Φ : FermionicFockDom m) :
    fermionicFockPoincareRep hm g (fermionicDomEmbed m Φ) =
      fermionicDomEmbed m (fermionicDomPoincareAct hm g Φ) := lp.ext (funext fun _ => rfl)
theorem fermionicFockDomain_poincare_inv {m : ℝ} (hm : 0 < m) (g : PoincareCover)
    {Ψ : FermionicFockHilbert m} (hΨ : Ψ ∈ fermionicFockDomain m) :
    fermionicFockPoincareRep hm g Ψ ∈ fermionicFockDomain m := by
  rcases hΨ with ⟨Φ, rfl⟩; exact ⟨fermionicDomPoincareAct hm g Φ, (fermionicFockPoincareRep_embed hm g Φ).symm⟩

end
end EverythingIsALie.Spacetime.Wightman
