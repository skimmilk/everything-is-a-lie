/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1ThooftDuality.U1ThooftSubBoxHelpers
import SymmetryPhysics.LatticeGauge.U1ThooftDuality.U1ThooftHodgeIdentity
import SymmetryPhysics.LatticeGauge.U1NoMassGap.RealMonopoleVarianceBound

/-!
# Shifted Local Monopole Gas, Polymer Factorization & Gaussian Average

Prepares the shifted local monopole partition function `monopoleGasShift` used in the large-`β`
(`β ≥ 170`) subcritical monopole upper bound:

1. `thooftMonopoleCoeff β α = (16 / 3) * π² * β² * α² * exp(60 - (9 / 10) * π² β / 24)` and its
   exponential decay `thooftMonopoleCoeff β α → 0` and `thooftMonopoleCoeff β α / β → 0` as `β → ∞`.
2. `monopoleGasShift_eq_polymerZ`: exact complex polymer factorization via `k3DecompEquiv`.
3. `monopoleShiftAct_neg_t`: conjugate symmetry `z(-t, γ) = star (z(t, γ))` via `negSupp3`.
4. `gauss3_avg_monopoleGasShift`: exact Gaussian expectation identity linking
   `(monopoleGasShift N (monopoleAlpha β) h 1 φ).re` to the Coulomb monopole sum
   `∑'_ρ exp(-2π² β ⟨ρ, G₃ ρ⟩ + ⟨ρ, h⟩)`.
5. `subcritical_dom`: under `∀ c, |α| * |(G₃ d₂ f)_c| ≤ 1 / 1000`, the tilted weight
   `-α₀ ‖ρ‖₂² + t ⟨ρ, h⟩` is dominated by `-(9 / 10) α₀ ‖ρ‖₂²` for all `|t| ≤ 1`.
-/

open scoped Real ENNReal BigOperators Topology
open MeasureTheory Filter

namespace SymmetryPhysics.LatticeGauge.U1ThooftDuality

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1NoMassGap
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy

noncomputable section

/-! ### 1. Exponentially Vanishing Large-`β` Magnetic Monopole Coefficient -/

section MonopoleCoeff

/-- Explicit exponentially decaying large-`β` magnetic monopole screening correction
`D(β, α) = (16 / 3) * π² * β² * α² * exp(60 - (9 / 10) * π² β / 24)`. -/
def thooftMonopoleCoeff (β α : ℝ) : ℝ :=
  (16 / 3 : ℝ) * Real.pi ^ 2 * β ^ 2 * α ^ 2 * Real.exp (60 - (9 / 10 : ℝ) * monopoleAlpha β)

lemma thooftMonopoleCoeff_nonneg (β α : ℝ) : 0 ≤ thooftMonopoleCoeff β α := by
  unfold thooftMonopoleCoeff; positivity

/-- `thooftMonopoleCoeff β α → 0` exponentially fast as `β → ∞`. -/
theorem tendsto_thooftMonopoleCoeff_zero (α : ℝ) :
    Tendsto (fun β : ℝ => thooftMonopoleCoeff β α) atTop (𝓝 0) := by
  set c : ℝ := (9 / 10 : ℝ) * Real.pi ^ 2 / 24
  have hc : 0 < c := by positivity
  have hLin : Tendsto (fun β : ℝ => c * β) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc tendsto_id
  have hBase : Tendsto (fun x : ℝ => x ^ 2 * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 2
  have hComp : Tendsto (fun β : ℝ =>
      ((16 / 3 : ℝ) * Real.pi ^ 2 * α ^ 2 * Real.exp 60 / c ^ 2) *
        ((c * β) ^ 2 * Real.exp (-(c * β)))) atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using
      (hBase.comp hLin).const_mul ((16 / 3 : ℝ) * Real.pi ^ 2 * α ^ 2 * Real.exp 60 / c ^ 2)
  refine hComp.congr fun β => ?_
  unfold thooftMonopoleCoeff monopoleAlpha
  rw [sub_eq_add_neg, Real.exp_add]
  have hEq : -((9 / 10 : ℝ) * (Real.pi ^ 2 * β / 24)) = -(c * β) := by dsimp only [c]; ring
  rw [hEq, mul_pow]; field_simp [hc.ne']

/-- `thooftMonopoleCoeff β α / β → 0` as `β → ∞`. -/
theorem tendsto_thooftMonopoleCoeff_div_beta_zero (α : ℝ) :
    Tendsto (fun β : ℝ => thooftMonopoleCoeff β α / β) atTop (𝓝 0) := by
  refine squeeze_zero' ?_ ?_ (tendsto_thooftMonopoleCoeff_zero α)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
    exact div_nonneg (thooftMonopoleCoeff_nonneg β α) (by linarith)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
    exact div_le_self (thooftMonopoleCoeff_nonneg β α) hβ

lemma sixtyTwo_le_nineTenths_monopoleAlpha {β : ℝ} (hβ : 170 ≤ β) :
    62 ≤ (9 / 10 : ℝ) * monopoleAlpha β := by
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi2 : (9.8596 : ℝ) < Real.pi ^ 2 := by nlinarith
  unfold monopoleAlpha; nlinarith

/-- For `β ≥ 186`, the monopole screening correction `thooftMonopoleCoeff β α` is at most half
of the pure spin-wave dual Coulomb coefficient `2π² α² β`, guaranteeing a nontrivial (`< 1`)
large-`β` upper bound whenever `α ≠ 0` and `E_dual > 0`. -/
theorem thooftMonopoleCoeff_le_half_main {β : ℝ} (hβ : 186 ≤ β) (α : ℝ) :
    thooftMonopoleCoeff β α ≤ Real.pi ^ 2 * α ^ 2 * β := by
  have hpi : (3.14 : ℝ) < Real.pi := Real.pi_gt_d2
  have hpi2 : (9.8596 : ℝ) < Real.pi ^ 2 := by nlinarith
  have hE1 : (8 / 3 : ℝ) ≤ Real.exp 1 := by
    have hSum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 4
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial] at hSum
    norm_num at hSum; linarith
  have hE8 : (2557 : ℝ) ≤ Real.exp 8 := by
    calc (2557 : ℝ) ≤ (8 / 3 : ℝ) ^ 8 := by norm_num
      _ ≤ (Real.exp 1) ^ 8 := pow_le_pow_left₀ (by norm_num) hE1 8
      _ = Real.exp 8 := by rw [← Real.exp_nat_mul]; norm_num
  have hTail : (4 / 1000 : ℝ) * β ≤ (9 / 10 : ℝ) * monopoleAlpha β - 68 := by
    unfold monopoleAlpha; nlinarith
  have hExpTail : (4 / 1000 : ℝ) * β ≤ Real.exp ((9 / 10 : ℝ) * monopoleAlpha β - 68) := by
    linarith [Real.add_one_le_exp ((9 / 10 : ℝ) * monopoleAlpha β - 68)]
  have hExpProd : (16 / 3 : ℝ) * β ≤ Real.exp ((9 / 10 : ℝ) * monopoleAlpha β - 60) := by
    have hSplit : Real.exp ((9 / 10 : ℝ) * monopoleAlpha β - 60) =
        Real.exp 8 * Real.exp ((9 / 10 : ℝ) * monopoleAlpha β - 68) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [hSplit]
    have hMul := mul_le_mul hE8 hExpTail (by positivity) (by positivity)
    linarith
  have hInv : (16 / 3 : ℝ) * β * Real.exp (60 - (9 / 10 : ℝ) * monopoleAlpha β) ≤ 1 := by
    have hNeg : Real.exp (60 - (9 / 10 : ℝ) * monopoleAlpha β) =
        (Real.exp ((9 / 10 : ℝ) * monopoleAlpha β - 60))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [hNeg, ← div_eq_mul_inv, div_le_one (Real.exp_pos _)]
    exact hExpProd
  unfold thooftMonopoleCoeff
  have hFac : (16 / 3 : ℝ) * Real.pi ^ 2 * β ^ 2 * α ^ 2 * Real.exp (60 - (9 / 10 : ℝ) * monopoleAlpha β) =
      (Real.pi ^ 2 * α ^ 2 * β) * ((16 / 3 : ℝ) * β * Real.exp (60 - (9 / 10 : ℝ) * monopoleAlpha β)) := by ring
  rw [hFac]
  exact mul_le_of_le_one_right (by positivity) hInv

end MonopoleCoeff

/-! ### 2. Shifted Local Monopole Gas, Polymer Factorization & Gaussian Average -/

section ShiftedMonopoleGas

/-- Complex shifted local monopole partition function at source `h : W3 (isoL N)` and parameter `t`. -/
def monopoleGasShift (N : ℕ) (α₀ : ℝ) (h : W3 (isoL N)) (t : ℝ) (φ : W3 (isoL N)) : ℂ :=
  ∑' ρ : K3 N,
    (Real.exp (-α₀ * inner ℝ (intToW3 ρ) (intToW3 ρ) + t * inner ℝ (intToW3 ρ) h) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (intToW3 ρ) φ : ℂ))

/-- Single-polymer complex activity for `monopoleGasShift`. -/
def monopoleShiftAct (N : ℕ) (α₀ : ℝ) (h φ : W3 (isoL N)) (t : ℝ) (γ : Polymer3 N) : ℂ :=
  ∑' ρ : Supp3 γ,
    (Real.exp (-α₀ * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ)) +
        t * bDot ℝ (fun c => (ρ.1 c : ℝ)) h.1.ofLp) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (bDot ℝ (fun c => (ρ.1 c : ℝ)) φ.1.ofLp : ℂ))

private lemma sum_finset_eq_tsum_subtype_p3 {α : Type*} [DecidableEq α] {P : α → Prop}
    (S : Finset α) (hS : ∀ x, x ∈ S ↔ P x) (F : α → ℂ) :
    (∑ x ∈ S, F x) = ∑' x : { x : α // P x }, F x.1 := by
  let eqC : ↥S ≃ { x : α // P x } :=
    ⟨fun x => ⟨x.1, (hS x.1).mp x.2⟩, fun x => ⟨x.1, (hS x.1).mpr x.2⟩, fun _ => rfl, fun _ => rfl⟩
  let sC : Finset { x : α // P x } := S.attach.map ⟨eqC, eqC.injective⟩
  have hAll : ∀ x : { x : α // P x }, x ∈ sC := fun x =>
    Finset.mem_map.mpr ⟨eqC.symm x, Finset.mem_attach _ _, eqC.apply_symm_apply x⟩
  rw [tsum_eq_sum (s := sC) (fun x h => absurd (hAll x) h), Finset.sum_map]
  exact (Finset.sum_attach S F).symm

/-- Exact complex polymer factorization `monopoleGasShift = polymerZ incompat3 (monopoleShiftAct ...) univ`. -/
theorem monopoleGasShift_eq_polymerZ {N : ℕ} (hN : 2 ≤ N) {α₀ α' : ℝ} (hα' : 0 < α')
    {h : W3 (isoL N)} {t : ℝ}
    (hDom : ∀ ρ : K3 N, -α₀ * inner ℝ (intToW3 ρ) (intToW3 ρ) + t * inner ℝ (intToW3 ρ) h ≤
      -α' * inner ℝ (intToW3 ρ) (intToW3 ρ))
    (φ : W3 (isoL N)) :
    monopoleGasShift N α₀ h t φ = polymerZ incompat3 (monopoleShiftAct N α₀ h φ t) Finset.univ := by
  let f : (γ : Polymer3 N) → Supp3 γ → ℂ := fun _ ρ =>
    (Real.exp (-α₀ * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ)) +
        t * bDot ℝ (fun c => (ρ.1 c : ℝ)) h.1.ofLp) : ℂ) *
      Complex.exp (2 * Real.pi * Complex.I * (bDot ℝ (fun c => (ρ.1 c : ℝ)) φ.1.ofLp : ℂ))
  have hNormF : ∀ γ : Polymer3 N, Summable (fun ρ : Supp3 γ => ‖f γ ρ‖) := fun γ => by
    refine (summable_supp3_weight hα' γ).of_nonneg_of_le (fun _ => norm_nonneg _) fun ρ => ?_
    dsimp only [f]
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      show 2 * ↑Real.pi * Complex.I * (bDot ℝ (fun c => (ρ.1 c : ℝ)) φ.1.ofLp : ℂ) =
        ((2 * Real.pi * bDot ℝ (fun c => (ρ.1 c : ℝ)) φ.1.ofLp : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    have hD := hDom ⟨ρ.1, ρ.2.1⟩
    rw [inner_w3_eq_bDot, inner_w3_eq_bDot] at hD
    exact Real.exp_le_exp.mpr hD
  have hActF : ∀ γ : Polymer3 N, monopoleShiftAct N α₀ h φ t γ = ∑' ρ : Supp3 γ, f γ ρ := fun _ => rfl
  have hProdEach : ∀ Γ : Finset (Polymer3 N),
      (∏ γ ∈ Γ, ∑' ρ : Supp3 γ, f γ ρ) = ∑' g : (γ : ↥Γ) → Supp3 γ.1, ∏ γ : ↥Γ, f γ.1 (g γ) := fun Γ =>
    (prod_tsum_dep_complex' Γ f fun γ _ => hNormF γ).2
  symm; unfold polymerZ
  simp_rw [hActF, hProdEach]
  let C := { Γ : Finset (Polymer3 N) // IsCompatible incompat3 Γ }
  rw [sum_finset_eq_tsum_subtype_p3 (P := IsCompatible incompat3) _
    (fun Γ => by simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_univ, true_and])
    (fun Γ : Finset (Polymer3 N) => ∑' g : (γ : ↥Γ) → Supp3 γ.1, ∏ γ : ↥Γ, f γ.1 (g γ))]
  have hTerm : ∀ x : Σ Γ : C, ((γ : ↥Γ.1) → Supp3 γ.1),
      (∏ γ : ↥x.1.1, f γ.1 (x.2 γ)) =
        (Real.exp (-α₀ * inner ℝ (intToW3 ((k3DecompEquiv hN).symm x)) (intToW3 ((k3DecompEquiv hN).symm x)) +
            t * inner ℝ (intToW3 ((k3DecompEquiv hN).symm x)) h) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (intToW3 ((k3DecompEquiv hN).symm x)) φ : ℂ)) := fun ⟨Γ, g⟩ => by
    let ρ := (k3DecompEquiv hN).symm ⟨Γ, g⟩
    have hDisj : ∀ {γ₁ γ₂ : ↥Γ.1}, γ₁ ≠ γ₂ → ∀ c, ¬ (c ∈ γ₁.1.1 ∧ c ∈ γ₂.1.1) := fun {γ₁ γ₂} hne c ⟨h1, h2⟩ =>
      Γ.2 _ γ₁.2 _ γ₂.2 (fun h => hne (Subtype.ext h)) ⟨c, h1, c, h2, box3Adj_refl hN c⟩
    have hNormSq : inner ℝ (intToW3 ρ) (intToW3 ρ) =
        ∑ γ : ↥Γ.1, bDot ℝ (fun c => ((g γ).1 c : ℝ)) (fun c => ((g γ).1 c : ℝ)) := by
      rw [inner_w3_eq_bDot]; unfold bDot; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      change ((∑ γ ∈ Γ.1.attach, (g γ).1 c : ℤ) : ℝ) * ((∑ γ ∈ Γ.1.attach, (g γ).1 c : ℤ) : ℝ) = _
      rw [Int.cast_sum]
      by_cases hHit : ∃ γ : ↥Γ.1, c ∈ γ.1.1
      · obtain ⟨γ₀, hγ₀⟩ := hHit
        have hS1 : (∑ γ ∈ Γ.1.attach, ((g γ).1 c : ℝ)) = ((g γ₀).1 c : ℝ) :=
          Finset.sum_eq_single γ₀ (fun γ _ hne => by
            have h0 : (g γ).1 c = 0 := by by_contra hne0; exact hDisj hne c ⟨((g γ).2.2 c).mp hne0, hγ₀⟩
            simp [h0]) (fun h => absurd (Finset.mem_attach _ _) h)
        have hS2 : (∑ γ : ↥Γ.1, ((g γ).1 c : ℝ) * ((g γ).1 c : ℝ)) = ((g γ₀).1 c : ℝ) * ((g γ₀).1 c : ℝ) :=
          Finset.sum_eq_single γ₀ (fun γ _ hne => by
            have h0 : (g γ).1 c = 0 := by by_contra hne0; exact hDisj hne c ⟨((g γ).2.2 c).mp hne0, hγ₀⟩
            simp [h0]) (fun h => absurd (Finset.mem_univ _) h)
        rw [hS1, hS2]
      · push Not at hHit
        have hAll0 : ∀ γ : ↥Γ.1, (g γ).1 c = 0 := fun γ => by by_contra hne0; exact hHit γ (((g γ).2.2 c).mp hne0)
        simp [hAll0]
    have hLin : ∀ ψ : W3 (isoL N), inner ℝ (intToW3 ρ) ψ =
        ∑ γ : ↥Γ.1, bDot ℝ (fun c => ((g γ).1 c : ℝ)) ψ.1.ofLp := fun ψ => by
      rw [inner_w3_eq_bDot]; unfold bDot; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => ?_
      change ((∑ γ ∈ Γ.1.attach, (g γ).1 c : ℤ) : ℝ) * ψ.1.ofLp c = _
      rw [Int.cast_sum, Finset.sum_mul]; rfl
    dsimp only [f]
    rw [Finset.prod_mul_distrib, ← Complex.ofReal_prod, ← Real.exp_sum, ← Complex.exp_sum,
      hNormSq, hLin h, hLin φ]
    congr 1
    · congr 2; rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    · congr 1; push_cast; rw [Finset.mul_sum]
  have hSumAll : Summable (fun x : Σ Γ : C, ((γ : ↥Γ.1) → Supp3 γ.1) => ∏ γ : ↥x.1.1, f γ.1 (x.2 γ)) := by
    refine Summable.of_norm (((summable_monopoleGasF_weight (isoL N) hα').comp_injective
      (k3DecompEquiv hN).symm.injective).of_nonneg_of_le (fun _ => norm_nonneg _) fun x => ?_)
    dsimp only [Function.comp_apply]
    rw [hTerm x, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      show 2 * ↑Real.pi * Complex.I * (inner ℝ (intToW3 ((k3DecompEquiv hN).symm x)) φ : ℂ) =
        ((2 * Real.pi * inner ℝ (intToW3 ((k3DecompEquiv hN).symm x)) φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
    exact Real.exp_le_exp.mpr (hDom _)
  rw [← hSumAll.tsum_sigma' (fun Γ => Summable.of_norm (prod_tsum_dep_complex' Γ.1 f fun γ _ => hNormF γ).1)]
  unfold monopoleGasShift
  rw [← (k3DecompEquiv hN).symm.tsum_eq]
  exact tsum_congr hTerm

/-- Conjugate symmetry `monopoleShiftAct ... (-t) γ = star (monopoleShiftAct ... t γ)` via `negSupp3`. -/
theorem monopoleShiftAct_neg_t (N : ℕ) (α₀ : ℝ) (h φ : W3 (isoL N)) (t : ℝ) (γ : Polymer3 N) :
    monopoleShiftAct N α₀ h φ (-t) γ = star (monopoleShiftAct N α₀ h φ t γ) := by
  unfold monopoleShiftAct
  rw [← (negSupp3 γ).tsum_eq, Complex.star_def, Complex.conj_tsum]
  refine tsum_congr fun ρ => ?_
  have hNeg1 : bDot ℝ (fun c => ((-ρ.1) c : ℝ)) (fun c => ((-ρ.1) c : ℝ)) =
      bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ)) := by unfold bDot; simp
  have hNeg2 : ∀ ψ : W3 (isoL N), bDot ℝ (fun c => ((-ρ.1) c : ℝ)) ψ.1.ofLp =
      -bDot ℝ (fun c => (ρ.1 c : ℝ)) ψ.1.ofLp := fun ψ => by unfold bDot; simp [Finset.sum_neg_distrib]
  dsimp only [negSupp3, Equiv.coe_fn_mk]
  rw [hNeg1, hNeg2 h, hNeg2 φ, map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 1
  · congr 2; ring
  · congr 1; simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_neg]; ring

/-- Gaussian expectation of `(monopoleGasShift N (monopoleAlpha β) h 1 φ).re`. -/
theorem gauss3_avg_monopoleGasShift {N : ℕ} [NeZero N] {β : ℝ} (hβ : 0 < β)
    (h : W3 (isoL N))
    (hDom : ∀ ρ : K3 N,
      -monopoleAlpha β * inner ℝ (intToW3 ρ) (intToW3 ρ) + inner ℝ (intToW3 ρ) h ≤
      -((9 / 10 : ℝ) * monopoleAlpha β) * inner ℝ (intToW3 ρ) (intToW3 ρ)) :
    (∫ φ : W3 (isoL N), gauss3Density (isoL N) hβ φ *
        (monopoleGasShift N (monopoleAlpha β) h 1 φ).re) /
      (∫ φ : W3 (isoL N), gauss3Density (isoL N) hβ φ) =
    ∑' ρ : K3 N, Real.exp (-2 * Real.pi ^ 2 * β * inner ℝ (intToW3 ρ) (op3Inv (isoL N) (intToW3 ρ))) *
      Real.exp (inner ℝ (intToW3 ρ) h) := by
  let α₀ := monopoleAlpha β
  let α' := (9 / 10 : ℝ) * α₀
  have hα₀ : 0 < α₀ := monopoleAlpha_pos hβ
  have hα' : 0 < α' := by positivity
  obtain ⟨hIntG, _, hCosRatio⟩ := gauss3_integrable_and_cos_ratio (isoL N) hβ
  have hSumRe : ∀ φ : W3 (isoL N),
      (monopoleGasShift N α₀ h 1 φ).re =
      ∑' ρ : K3 N, Real.exp (-α₀ * inner ℝ (intToW3 ρ) (intToW3 ρ) + inner ℝ (intToW3 ρ) h) *
        Real.cos (2 * Real.pi * inner ℝ (intToW3 ρ) φ) := fun φ => by
    have hSumC : Summable (fun ρ : K3 N =>
        (Real.exp (-α₀ * inner ℝ (intToW3 ρ) (intToW3 ρ) + 1 * inner ℝ (intToW3 ρ) h) : ℂ) *
          Complex.exp (2 * Real.pi * Complex.I * (inner ℝ (intToW3 ρ) φ : ℂ))) := by
      refine Summable.of_norm ((summable_monopoleGasF_weight (isoL N) hα').of_nonneg_of_le
        (fun _ => norm_nonneg _) fun ρ => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
        show 2 * ↑Real.pi * Complex.I * (inner ℝ (intToW3 ρ) φ : ℂ) =
          ((2 * Real.pi * inner ℝ (intToW3 ρ) φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one, one_mul]
      exact Real.exp_le_exp.mpr (hDom ρ)
    unfold monopoleGasShift; rw [Complex.re_tsum hSumC]
    refine tsum_congr fun ρ => ?_
    rw [one_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      show 2 * ↑Real.pi * Complex.I * (inner ℝ (intToW3 ρ) φ : ℂ) =
        ((2 * Real.pi * inner ℝ (intToW3 ρ) φ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.exp_ofReal_mul_I_re]
  have hPt : ∀ φ : W3 (isoL N), gauss3Density (isoL N) hβ φ * (monopoleGasShift N (monopoleAlpha β) h 1 φ).re =
      ∑' ρ : K3 N, gauss3Density (isoL N) hβ φ *
        (Real.exp (-α₀ * inner ℝ (intToW3 ρ) (intToW3 ρ) + inner ℝ (intToW3 ρ) h) *
          Real.cos (2 * Real.pi * inner ℝ (intToW3 ρ) φ)) := fun φ => by
    rw [hSumRe φ, ← tsum_mul_left]
  simp_rw [hPt]
  have hMeas : ∀ ρ : K3 N, AEStronglyMeasurable (fun φ : W3 (isoL N) => gauss3Density (isoL N) hβ φ *
      (Real.exp (-α₀ * inner ℝ (intToW3 ρ) (intToW3 ρ) + inner ℝ (intToW3 ρ) h) *
        Real.cos (2 * Real.pi * inner ℝ (intToW3 ρ) φ))) volume := fun ρ =>
    (Continuous.mul (Real.continuous_exp.comp (continuous_const.mul
      (continuous_id.inner (monopolePrecOp (isoL N) hβ).continuous_of_finiteDimensional)))
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul
        (continuous_const.inner continuous_id))))).aestronglyMeasurable
  have hTop : (∑' ρ : K3 N, ∫⁻ φ : W3 (isoL N), ‖gauss3Density (isoL N) hβ φ *
      (Real.exp (-α₀ * inner ℝ (intToW3 ρ) (intToW3 ρ) + inner ℝ (intToW3 ρ) h) *
        Real.cos (2 * Real.pi * inner ℝ (intToW3 ρ) φ))‖ₑ) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (by
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => by positivity)
        ((summable_monopoleGasF_weight (isoL N) hα').mul_right (∫ φ : W3 (isoL N), gauss3Density (isoL N) hβ φ))]
      exact ENNReal.ofReal_ne_top) (ENNReal.tsum_le_tsum fun ρ => by
        have hMeasG : Measurable (fun φ : W3 (isoL N) => ENNReal.ofReal (gauss3Density (isoL N) hβ φ)) :=
          (Real.continuous_exp.comp (continuous_const.mul
            (continuous_id.inner (monopolePrecOp (isoL N) hβ).continuous_of_finiteDimensional))).measurable.ennreal_ofReal
        calc _ ≤ ∫⁻ φ : W3 (isoL N), ENNReal.ofReal (Real.exp (-α' * inner ℝ (intToW3 ρ) (intToW3 ρ))) *
              ENNReal.ofReal (gauss3Density (isoL N) hβ φ) := lintegral_mono fun φ => by
              rw [← ofReal_norm, ← ENNReal.ofReal_mul (Real.exp_pos _).le]
              refine ENNReal.ofReal_le_ofReal ?_
              rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (gauss3Density_pos (isoL N) hβ φ),
                abs_of_pos (Real.exp_pos _)]
              have hC := Real.abs_cos_le_one (2 * Real.pi * inner ℝ (intToW3 ρ) φ)
              have hE := Real.exp_le_exp.mpr (hDom ρ)
              dsimp only [α', α₀]
              rw [mul_comm (gauss3Density (isoL N) hβ φ)]
              exact mul_le_mul_of_nonneg_right
                ((mul_le_of_le_one_right (Real.exp_pos _).le hC).trans hE)
                (gauss3Density_pos (isoL N) hβ φ).le
          _ = ENNReal.ofReal (Real.exp (-α' * inner ℝ (intToW3 ρ) (intToW3 ρ)) *
                ∫ φ : W3 (isoL N), gauss3Density (isoL N) hβ φ) := by
              rw [lintegral_const_mul _ hMeasG,
                ← ofReal_integral_eq_lintegral_ofReal hIntG (Filter.Eventually.of_forall fun φ => (gauss3Density_pos (isoL N) hβ φ).le),
                ← ENNReal.ofReal_mul (Real.exp_pos _).le])
  rw [integral_tsum hMeas hTop, ← tsum_div_const]
  refine tsum_congr fun ρ => ?_
  have hPull : (∫ a : W3 (isoL N), gauss3Density (isoL N) hβ a *
        (Real.exp (-α₀ * inner ℝ (intToW3 ρ) (intToW3 ρ) + inner ℝ (intToW3 ρ) h) *
          Real.cos (2 * Real.pi * inner ℝ (intToW3 ρ) a))) =
      Real.exp (-α₀ * inner ℝ (intToW3 ρ) (intToW3 ρ) + inner ℝ (intToW3 ρ) h) *
        ∫ a : W3 (isoL N), gauss3Density (isoL N) hβ a * Real.cos (2 * Real.pi * inner ℝ (intToW3 ρ) a) := by
    rw [← integral_const_mul]; refine integral_congr_ae (Filter.Eventually.of_forall fun a => by ring)
  rw [hPull, mul_div_assoc]
  have hCR := hCosRatio (intToW3 ρ) 0
  simp only [add_zero, inner_zero_right, mul_zero, Real.cos_zero, mul_one] at hCR
  rw [hCR, ← Real.exp_add, ← Real.exp_add]; congr 1
  linarith [monopole_action_split (isoL N) β (intToW3 ρ)]

/-- Under `∀ c, |α| * |(G₃ d₂ f)_c| ≤ 1 / 1000`, the shifted monopole weight is dominated by
`-(9 / 10) * monopoleAlpha β * ‖ρ‖₂²` for all `|t| ≤ 1`. -/
theorem subcritical_dom {N : ℕ} [NeZero N] {β : ℝ} (hβ : 0 < β) (α : ℝ)
    (f : BCochain ℝ (isoL N) 2)
    (hSub : ∀ c : BoxCell (isoL N) 3, |α| * |(op3Inv (isoL N) (bd2ToW3 (isoL N) f)).1.ofLp c| ≤ 1 / 1000) :
    let h := (4 * Real.pi ^ 2 * β * α) • op3Inv (isoL N) (bd2ToW3 (isoL N) f);
    ∀ (t : ℝ), |t| ≤ 1 → ∀ ρ : K3 N,
      -monopoleAlpha β * inner ℝ (intToW3 ρ) (intToW3 ρ) + t * inner ℝ (intToW3 ρ) h ≤
        -((9 / 10 : ℝ) * monopoleAlpha β) * inner ℝ (intToW3 ρ) (intToW3 ρ) := by
  intro h t ht ρ
  have hPair : |inner ℝ (intToW3 ρ) h| ≤ (1 / 10 : ℝ) * monopoleAlpha β * inner ℝ (intToW3 ρ) (intToW3 ρ) := by
    have hLin : inner ℝ (intToW3 ρ) h =
        4 * Real.pi ^ 2 * β * α * bDot ℝ (fun c => (ρ.1 c : ℝ)) (op3Inv (isoL N) (bd2ToW3 (isoL N) f)).1.ofLp := by
      rw [inner_w3_eq_bDot]; dsimp only [h]; exact bDot_smul_right ℝ _ _ _
    rw [hLin, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 4 * Real.pi ^ 2 * β)]
    have hDotLe : |α| * |bDot ℝ (fun c => (ρ.1 c : ℝ)) (op3Inv (isoL N) (bd2ToW3 (isoL N) f)).1.ofLp| ≤
        (1 / 1000 : ℝ) * inner ℝ (intToW3 ρ) (intToW3 ρ) := by
      rw [inner_w3_eq_bDot]; unfold bDot
      calc |α| * |∑ c : BoxCell (isoL N) 3, (ρ.1 c : ℝ) * (op3Inv (isoL N) (bd2ToW3 (isoL N) f)).1.ofLp c|
          ≤ |α| * ∑ c : BoxCell (isoL N) 3, |(ρ.1 c : ℝ)| * |(op3Inv (isoL N) (bd2ToW3 (isoL N) f)).1.ofLp c| :=
            mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => by rw [abs_mul]))
              (abs_nonneg _)
        _ = ∑ c : BoxCell (isoL N) 3, |(ρ.1 c : ℝ)| * (|α| * |(op3Inv (isoL N) (bd2ToW3 (isoL N) f)).1.ofLp c|) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
        _ ≤ ∑ c : BoxCell (isoL N) 3, ((ρ.1 c : ℝ) * (ρ.1 c : ℝ)) * (1 / 1000 : ℝ) :=
            Finset.sum_le_sum fun c _ => by
              have hInt : |(ρ.1 c : ℝ)| ≤ (ρ.1 c : ℝ) * (ρ.1 c : ℝ) := by
                have hZ : |(ρ.1 c)| ≤ (ρ.1 c) * (ρ.1 c) := by
                  rcases abs_cases (ρ.1 c) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> nlinarith
                exact_mod_cast hZ
              exact mul_le_mul hInt (hSub c) (by positivity) (mul_self_nonneg _)
        _ = (1 / 1000 : ℝ) * ∑ c : BoxCell (isoL N) 3, (ρ.1 c : ℝ) * (ρ.1 c : ℝ) := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c _ => by ring
    have h4pi : (4 * Real.pi ^ 2 * β) * (1 / 1000 : ℝ) ≤ (1 / 10 : ℝ) * monopoleAlpha β := by
      unfold monopoleAlpha; nlinarith [Real.pi_pos]
    calc 4 * Real.pi ^ 2 * β * |α| * |bDot ℝ (fun c => (ρ.1 c : ℝ)) (op3Inv (isoL N) (bd2ToW3 (isoL N) f)).1.ofLp|
        = (4 * Real.pi ^ 2 * β) * (|α| * |bDot ℝ (fun c => (ρ.1 c : ℝ)) (op3Inv (isoL N) (bd2ToW3 (isoL N) f)).1.ofLp|) := by ring
      _ ≤ (4 * Real.pi ^ 2 * β) * ((1 / 1000 : ℝ) * inner ℝ (intToW3 ρ) (intToW3 ρ)) :=
          mul_le_mul_of_nonneg_left hDotLe (by positivity)
      _ = ((4 * Real.pi ^ 2 * β) * (1 / 1000 : ℝ)) * inner ℝ (intToW3 ρ) (intToW3 ρ) := by ring
      _ ≤ (1 / 10 : ℝ) * monopoleAlpha β * inner ℝ (intToW3 ρ) (intToW3 ρ) :=
          mul_le_mul_of_nonneg_right h4pi (real_inner_self_nonneg (x := intToW3 ρ))
  have htMul : t * inner ℝ (intToW3 ρ) h ≤ |inner ℝ (intToW3 ρ) h| := by
    calc t * inner ℝ (intToW3 ρ) h ≤ |t * inner ℝ (intToW3 ρ) h| := le_abs_self _
      _ = |t| * |inner ℝ (intToW3 ρ) h| := abs_mul _ _
      _ ≤ 1 * |inner ℝ (intToW3 ρ) h| := mul_le_mul_of_nonneg_right ht (abs_nonneg _)
      _ = |inner ℝ (intToW3 ρ) h| := one_mul _
  linarith

/-- Complex-valued local `hasDerivAt_tsum` on `[x₀ - 1, x₀ + 1]`. -/
lemma hasDerivAt_tsum_local_complex {α : Type*} {g g' : α → ℝ → ℂ} {u : α → ℝ} {x₀ : ℝ}
    (hu : Summable u)
    (hDeriv : ∀ n y, |y - x₀| ≤ 1 → HasDerivAt (g n) (g' n y) y)
    (hBound : ∀ n y, |y - x₀| ≤ 1 → ‖g' n y‖ ≤ u n)
    (hSum0 : Summable (fun n => g n x₀)) :
    HasDerivAt (fun x => ∑' n, g n x) (∑' n, g' n x₀) x₀ := by
  let φ : ℝ → ℝ := fun s => x₀ + Real.sin (s - x₀)
  have hφBound : ∀ s, |φ s - x₀| ≤ 1 := fun s => by
    simp only [φ, add_sub_cancel_left]; exact Real.abs_sin_le_one _
  have hφDeriv : ∀ s, HasDerivAt φ (Real.cos (s - x₀)) s := fun s => by
    simpa [φ] using (((hasDerivAt_id s).sub_const x₀).sin).const_add x₀
  have hComp : HasDerivAt (fun s => ∑' n, g n (φ s))
      (∑' n, (Real.cos (x₀ - x₀) : ℂ) * g' n (φ x₀)) x₀ :=
    hasDerivAt_tsum hu (g := fun n s => g n (φ s))
      (g' := fun n s => (Real.cos (s - x₀) : ℂ) * g' n (φ s)) (y₀ := x₀)
      (fun n s => by
        have h1 := (hDeriv n (φ s) (hφBound s)).scomp s (hφDeriv s)
        simpa [Function.comp_def, Algebra.smul_def, mul_comm] using h1)
      (fun n s => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact (mul_le_of_le_one_left (norm_nonneg _) (Real.abs_cos_le_one _)).trans
          (hBound n (φ s) (hφBound s)))
      (by simpa [φ] using hSum0) x₀
  have hφ0 : φ x₀ = x₀ := by simp [φ]
  simp only [hφ0, sub_self, Real.cos_zero, Complex.ofReal_one, one_mul] at hComp
  let ψ : ℝ → ℝ := fun y => x₀ + Real.arcsin (y - x₀)
  have hψDeriv : HasDerivAt ψ 1 x₀ := by
    have h1 : HasDerivAt (fun y => y - x₀) 1 x₀ := (hasDerivAt_id x₀).sub_const x₀
    have h2 : HasDerivAt Real.arcsin (1 / Real.sqrt (1 - (x₀ - x₀) ^ 2)) (x₀ - x₀) :=
      Real.hasDerivAt_arcsin (by norm_num) (by norm_num)
    have h3 : HasDerivAt (fun y => Real.arcsin (y - x₀)) 1 x₀ := by
      simpa [Function.comp_def] using HasDerivAt.comp (h₂ := Real.arcsin) (h := fun y => y - x₀) x₀ h2 h1
    simpa [ψ] using h3.const_add x₀
  have hψ0 : ψ x₀ = x₀ := by simp [ψ]
  have hComp2 : HasDerivAt (fun y => ∑' n, g n (φ (ψ y))) (∑' n, g' n x₀) x₀ := by
    have h := (hψ0 ▸ hComp).scomp x₀ hψDeriv
    simpa [Function.comp_def, hψ0, Algebra.smul_def] using h
  refine hComp2.congr_of_eventuallyEq ?_
  filter_upwards [Metric.ball_mem_nhds x₀ (by norm_num : (0 : ℝ) < 1)] with y hy
  rw [Metric.mem_ball, Real.dist_eq] at hy
  have hInv : φ (ψ y) = y := by
    simp only [φ, ψ, add_sub_cancel_left]
    rw [Real.sin_arcsin (by linarith [(abs_lt.mp hy).1]) (by linarith [(abs_lt.mp hy).2])]; ring
  simp only [hInv]

end ShiftedMonopoleGas

end
end SymmetryPhysics.LatticeGauge.U1ThooftDuality
