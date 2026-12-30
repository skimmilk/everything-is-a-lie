/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.U1Coulomb.U1CoulombPerimeterLaw
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Exponentially Vanishing Large-`β` Monopole Contribution in 4D Compact `U(1)` Villain LGT

Refines the Kotecký–Preiss monopole curvature estimate of `U1Coulomb.MonopolePolymerBounds` and
`U1Coulomb.MonopolePolymerGas` to retain the explicit exponential monopole fugacity factor
`sharpMonopoleCoeff β := (4 / 3) * exp (60 - π² β / 24)` throughout the universal large-`β`
regime `β ≥ 170`:

1. `sharpMonopoleCoeff_pos`, `tendsto_sharpMonopoleCoeff_zero`, and
   `tendsto_mul_sharpMonopoleCoeff_zero`: `sharpMonopoleCoeff β > 0`,
   `sharpMonopoleCoeff β → 0`, and `β * sharpMonopoleCoeff β → 0` as `β → ∞`, so the monopole
   contribution is `o(1 / β)` compared to the `1 / (2β)` free-photon spin-wave term.
2. `sum_exp_mul_polyCurv_le_sharp`: for every `N ≥ 2`, `α ≥ 62`, `q : ℤ`, and 2-cochain `B`,
   `∑_γ e^{|γ|} polyCurv hN α q B γ ≤ ((4 / 3) * exp (60 - α)) * q² * ‖B‖₂²`.
3. `monopoleGasF_pointwise_log_lower_bound_sharp` and `boxVillain_coulomb_lower_bound_sharp`:
   for every `N ≥ 2`, `β ≥ 170`, `q : ℤ`, and integer spanning surface `S`,
   `exp (-((1 / (2β) + sharpMonopoleCoeff β) * q² * ‖B_J‖₂²)) ≤ Re⟨W_{q, d₁* S}⟩_{Λ_N, β}`.
-/

open scoped Real BigOperators Topology
open Filter

namespace SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.PolymerCluster
open SymmetryPhysics.LatticeGauge.LatticeFreeEnergy

noncomputable section

/-! ### 1. Exponentially Vanishing Monopole Coefficient `C_mon(β)` -/

/-- Explicit exponentially decaying large-`β` monopole coefficient
`C_mon(β) = (4 / 3) * exp (60 - π² β / 24)`. -/
def sharpMonopoleCoeff (β : ℝ) : ℝ :=
  (4 / 3 : ℝ) * Real.exp (60 - monopoleAlpha β)

lemma sharpMonopoleCoeff_pos (β : ℝ) : 0 < sharpMonopoleCoeff β := by
  unfold sharpMonopoleCoeff; positivity

/-- Stronger than `C_mon(β) → 0`: `β * C_mon(β) → 0` as `β → ∞`, so the monopole correction
is strictly `o(1 / β)` relative to the `1 / (2β)` free-photon coefficient. -/
theorem tendsto_mul_sharpMonopoleCoeff_zero :
    Tendsto (fun β : ℝ => β * sharpMonopoleCoeff β) atTop (𝓝 0) := by
  set c : ℝ := Real.pi ^ 2 / 24
  have hc : 0 < c := by positivity
  have hLinear : Tendsto (fun β : ℝ => c * β) atTop atTop :=
    Filter.Tendsto.const_mul_atTop hc tendsto_id
  have hBase : Tendsto (fun x : ℝ => x ^ 1 * Real.exp (-x)) atTop (𝓝 0) :=
    Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  have hComp : Tendsto (fun β : ℝ => ((4 / 3 : ℝ) * Real.exp 60 / c) * ((c * β) ^ 1 * Real.exp (-(c * β))))
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, mul_zero] using (hBase.comp hLinear).const_mul ((4 / 3 : ℝ) * Real.exp 60 / c)
  refine hComp.congr fun β => ?_
  unfold sharpMonopoleCoeff monopoleAlpha
  rw [pow_one, sub_eq_add_neg, Real.exp_add]
  have hEq : -(Real.pi ^ 2 * β / 24) = -(c * β) := by dsimp only [c]; ring
  rw [hEq]; field_simp [hc.ne']

/-- The monopole coefficient `sharpMonopoleCoeff β` converges to `0` as `β → ∞`. -/
theorem tendsto_sharpMonopoleCoeff_zero :
    Tendsto sharpMonopoleCoeff atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun β => (sharpMonopoleCoeff_pos β).le) ?_
    tendsto_mul_sharpMonopoleCoeff_zero
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ
  exact le_mul_of_one_le_left (sharpMonopoleCoeff_pos β).le hβ

/-! ### 2. Refined Monopole Curvature Budget Retaining `exp (60 - α)` -/

private lemma two_le_exp_one' : (2 : ℝ) ≤ Real.exp 1 := by
  linarith [Real.add_one_le_exp (1 : ℝ)]

private lemma two_pow_le_exp' (n : ℕ) : ((2 : ℝ) ^ n) ≤ Real.exp (n : ℝ) := by
  calc (2 : ℝ) ^ n ≤ (Real.exp 1) ^ n := pow_le_pow_left₀ (by norm_num) two_le_exp_one' n
    _ = Real.exp (n : ℝ) := by rw [← Real.exp_nat_mul, mul_one]

private lemma exp_neg_le_inv_two_pow' (n : ℕ) : Real.exp (-(n : ℝ)) ≤ (1 / 2 : ℝ) ^ n := by
  rw [Real.exp_neg, one_div, inv_pow]
  exact inv_anti₀ (by positivity) (two_pow_le_exp' n)

private lemma sum_geom_Icc_le' {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (M : ℕ) :
    (∑ k ∈ Finset.Icc 1 M, r ^ k) ≤ r / (1 - r) := by
  have h1r : 0 < 1 - r := by linarith
  have hId : ∀ m : ℕ, (1 - r) * ∑ k ∈ Finset.Icc 1 m, r ^ k = r - r ^ (m + 1) := fun m => by
    induction m with
    | zero => simp
    | succ m ih =>
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]; ring
  rw [le_div_iff₀ h1r, mul_comm, hId M]
  linarith [pow_nonneg hr0 (M + 1)]

private lemma sum_biUnion_le_sum' {ι α : Type*} [DecidableEq α] {s : Finset ι} {t : ι → Finset α}
    {f : α → ℝ} (hf : ∀ a, 0 ≤ f a) :
    (∑ a ∈ s.biUnion t, f a) ≤ ∑ i ∈ s, ∑ a ∈ t i, f a := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    have hU : (∑ a ∈ t i ∪ s.biUnion t, f a) ≤ (∑ a ∈ t i, f a) + ∑ a ∈ s.biUnion t, f a := by
      rw [← Finset.sum_union_inter]
      linarith [Finset.sum_nonneg (s := t i ∩ s.biUnion t) fun a _ => hf a]
    exact hU.trans (add_le_add le_rfl ih)

private lemma polyCurv_term_le' {N : ℕ} [NeZero N] (hN : 2 ≤ N) (q : ℤ) (B : BCochain ℝ (isoL N) 2)
    (γ : Polymer3 N) (ρ : Supp3 γ) :
    (2 * Real.pi * (q : ℝ) * bDot ℝ (fun p => (localSpanningSurface hN γ ρ.1 p : ℝ)) B) ^ 2 ≤
      40 * (q : ℝ) ^ 2 * (96 * ((γ.1.card : ℝ) + 2) ^ 4 * (γ.1.card : ℝ)) *
        (∑ p ∈ localPlaqBox hN γ, (B p) ^ 2) * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ)) := by
  let n := localSpanningSurface hN γ ρ.1
  have hDotEq : bDot ℝ (fun p => (n p : ℝ)) B = ∑ p ∈ localPlaqBox hN γ, (n p : ℝ) * B p := by
    unfold bDot; symm; refine Finset.sum_subset (Finset.subset_univ _) fun p _ hp => ?_
    have h0 := localSpanningSurface_support hN γ (fun c hne => (ρ.2.2 c).mp hne) hp
    simp [n, h0]
  have hCS1 : (bDot ℝ (fun p => (n p : ℝ)) B) ^ 2 ≤
      (∑ p ∈ localPlaqBox hN γ, (n p : ℝ) ^ 2) * (∑ p ∈ localPlaqBox hN γ, (B p) ^ 2) := by
    rw [hDotEq]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hNsq : ∀ p : BoxCell (isoL N) 2, (n p : ℝ) ^ 2 ≤
      16 * (γ.1.card : ℝ) * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ)) := fun p => by
    have hAbs := abs_localSpanningSurface_le hN γ (fun c hne => (ρ.2.2 c).mp hne) p
    have hCS2 : (∑ c ∈ γ.1, |(ρ.1 c : ℝ)|) ^ 2 ≤ (γ.1.card : ℝ) * ∑ c ∈ γ.1, (ρ.1 c : ℝ) ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq γ.1 (fun _ => (1 : ℝ)) (fun c => |(ρ.1 c : ℝ)|)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one, sq_abs] at h; exact h
    have hDotG : ∑ c ∈ γ.1, (ρ.1 c : ℝ) ^ 2 = bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ)) := by
      unfold bDot; refine (Finset.sum_subset (Finset.subset_univ _) fun c _ hc => ?_).trans
        (Finset.sum_congr rfl fun c _ => by ring)
      have h0 : ρ.1 c = 0 := by by_contra hne; exact hc ((ρ.2.2 c).mp hne)
      simp [h0]
    rw [← sq_abs (n p : ℝ), ← hDotG]
    calc |(n p : ℝ)| ^ 2 ≤ (4 * ∑ c ∈ γ.1, |(ρ.1 c : ℝ)|) ^ 2 :=
          pow_le_pow_left₀ (abs_nonneg _) hAbs 2
      _ = 16 * (∑ c ∈ γ.1, |(ρ.1 c : ℝ)|) ^ 2 := by ring
      _ ≤ 16 * ((γ.1.card : ℝ) * ∑ c ∈ γ.1, (ρ.1 c : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hCS2 (by norm_num)
      _ = 16 * (γ.1.card : ℝ) * ∑ c ∈ γ.1, (ρ.1 c : ℝ) ^ 2 := by ring
  have hSumN : (∑ p ∈ localPlaqBox hN γ, (n p : ℝ) ^ 2) ≤
      96 * ((γ.1.card : ℝ) + 2) ^ 4 * (γ.1.card : ℝ) * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ)) := by
    calc ∑ p ∈ localPlaqBox hN γ, (n p : ℝ) ^ 2
        ≤ ∑ _p ∈ localPlaqBox hN γ, 16 * (γ.1.card : ℝ) * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ)) :=
          Finset.sum_le_sum fun p _ => hNsq p
      _ = ((localPlaqBox hN γ).card : ℝ) * (16 * (γ.1.card : ℝ) * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))) := by simp
      _ ≤ ((6 * (γ.1.card + 2) ^ 4 : ℕ) : ℝ) * (16 * (γ.1.card : ℝ) * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_localPlaqBox_le hN γ) (mul_nonneg (by positivity) (bDot_nonneg _))
      _ = 96 * ((γ.1.card : ℝ) + 2) ^ 4 * (γ.1.card : ℝ) * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ)) := by
          push_cast; ring
  have h4pi : (2 * Real.pi) ^ 2 ≤ 40 := by
    have h1 := Real.pi_lt_d2; have h2 := Real.pi_pos; nlinarith
  calc (2 * Real.pi * (q : ℝ) * bDot ℝ (fun p => (n p : ℝ)) B) ^ 2
      = (2 * Real.pi) ^ 2 * (q : ℝ) ^ 2 * (bDot ℝ (fun p => (n p : ℝ)) B) ^ 2 := by ring
    _ ≤ 40 * (q : ℝ) ^ 2 * ((∑ p ∈ localPlaqBox hN γ, (n p : ℝ) ^ 2) * (∑ p ∈ localPlaqBox hN γ, (B p) ^ 2)) :=
        mul_le_mul (mul_le_mul_of_nonneg_right h4pi (sq_nonneg _)) hCS1 (sq_nonneg _) (by positivity)
    _ ≤ 40 * (q : ℝ) ^ 2 * ((96 * ((γ.1.card : ℝ) + 2) ^ 4 * (γ.1.card : ℝ) *
          bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))) * (∑ p ∈ localPlaqBox hN γ, (B p) ^ 2)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hSumN (Finset.sum_nonneg fun _ _ => sq_nonneg _)) (by positivity)
    _ = _ := by ring

/-- **Refined Volume-Uniform Curvature Budget Bound with Explicit Exponential Decay:**
for every `N ≥ 2`, `α ≥ 62`, `q : ℤ`, and `B : BCochain ℝ (isoL N) 2`,
`∑ γ, e^{|γ|} polyCurv hN α q B γ ≤ ((4 / 3) * exp (60 - α)) * q² * ‖B‖₂²`. -/
theorem sum_exp_mul_polyCurv_le_sharp {N : ℕ} [NeZero N] (hN : 2 ≤ N) {α : ℝ} (hα : 62 ≤ α)
    (q : ℤ) (B : BCochain ℝ (isoL N) 2) :
    (∑ γ : Polymer3 N, Real.exp (γ.1.card : ℝ) * polyCurv hN α q B γ) ≤
      ((4 / 3 : ℝ) * Real.exp (60 - α)) * (q : ℝ) ^ 2 * bDot ℝ B B := by
  have hEach : ∀ γ : Polymer3 N, Real.exp (γ.1.card : ℝ) * polyCurv hN α q B γ ≤
      (q : ℝ) ^ 2 * (3840 * ((γ.1.card : ℝ) + 2) ^ 4 * (γ.1.card : ℝ) * Real.exp (-(α - 4) * (γ.1.card : ℝ))) *
        ∑ p ∈ localPlaqBox hN γ, (B p) ^ 2 := fun γ => by
    let C := 40 * (q : ℝ) ^ 2 * (96 * ((γ.1.card : ℝ) + 2) ^ 4 * (γ.1.card : ℝ)) * (∑ p ∈ localPlaqBox hN γ, (B p) ^ 2)
    have hV : polyCurv hN α q B γ ≤ C * Real.exp (-(α - 3) * (γ.1.card : ℝ)) := by
      have h1 : polyCurv hN α q B γ ≤ C * ∑' ρ : Supp3 γ,
          Real.exp (-(α - 1) * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))) := by
        rw [← tsum_mul_left]
        refine (summable_polyCurv hN (by linarith) q B γ).tsum_le_tsum (fun ρ => ?_)
          ((summable_supp3_weight (by linarith : 0 < α - 1) γ).mul_left C)
        have hT := polyCurv_term_le' hN q B γ ρ
        have hE : bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ)) ≤
            Real.exp (bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))) := by
          linarith [Real.add_one_le_exp (bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ)))]
        calc _ ≤ Real.exp (-α * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))) *
              (C * Real.exp (bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ)))) :=
            mul_le_mul_of_nonneg_left (hT.trans (mul_le_mul_of_nonneg_left hE (by positivity))) (Real.exp_pos _).le
          _ = C * Real.exp (-(α - 1) * bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))) := by
            rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
      have h2 := supp3_tsum_exp_le (α := α - 1) (by linarith) γ
      have hSub : -((α - 1) - 2) * (γ.1.card : ℝ) = -(α - 3) * (γ.1.card : ℝ) := by ring
      rw [hSub] at h2
      exact h1.trans (mul_le_mul_of_nonneg_left h2 (by positivity))
    calc Real.exp (γ.1.card : ℝ) * polyCurv hN α q B γ
        ≤ Real.exp (γ.1.card : ℝ) * (C * Real.exp (-(α - 3) * (γ.1.card : ℝ))) :=
          mul_le_mul_of_nonneg_left hV (Real.exp_pos _).le
      _ = _ := by
          dsimp only [C]; rw [mul_left_comm, ← Real.exp_add]
          have hE : (γ.1.card : ℝ) + -(α - 3) * (γ.1.card : ℝ) = -(α - 4) * (γ.1.card : ℝ) := by ring
          rw [hE]; ring
  have hCountPlaq : ∀ (p : BoxCell (isoL N) 2) (k : ℕ),
      ((Finset.univ : Finset (Polymer3 N)).filter fun γ => p ∈ localPlaqBox hN γ ∧ γ.1.card = k).card ≤
        8 * (2 * k + 3) ^ 4 * (2 ^ 16) ^ k := fun p k => by
    let near3 : Finset (BoxCell (isoL N) 3) := Finset.univ.filter fun c =>
      ∀ ν : Fin 4, (c.1.2 ν).val ≤ (p.1.2 ν).val + (k + 1) ∧ (p.1.2 ν).val ≤ (c.1.2 ν).val + (k + 1)
    have hNearCard : near3.card ≤ 4 * (2 * k + 3) ^ 4 := by
      have hDir3 : Fintype.card (Dir 3) = 4 := by decide
      let emb : BoxCell (isoL N) 3 → Dir 3 × (Fin 4 → ℕ) := fun c => (c.1.1, fun ν => (c.1.2 ν).val)
      have hInj : Function.Injective emb := fun c₁ c₂ hEq =>
        boxCell_ext (congrArg (fun x => x.1.1) hEq) fun ν => congrFun (congrArg Prod.snd hEq) ν
      let target : Finset (Dir 3 × (Fin 4 → ℕ)) :=
        Finset.univ ×ˢ Fintype.piFinset fun ν : Fin 4 =>
          Finset.Icc ((p.1.2 ν).val - (k + 1)) ((p.1.2 ν).val + (k + 1))
      have hSub : near3.image emb ⊆ target := fun x hx => by
        obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hx
        have hC := (Finset.mem_filter.mp hc).2
        exact Finset.mem_product.mpr ⟨Finset.mem_univ _, Fintype.mem_piFinset.mpr fun ν =>
          Finset.mem_Icc.mpr ⟨by have := (hC ν).2; dsimp only [emb]; omega, (hC ν).1⟩⟩
      calc near3.card = (near3.image emb).card := (Finset.card_image_of_injective _ hInj).symm
        _ ≤ target.card := Finset.card_le_card hSub
        _ = 4 * ∏ ν : Fin 4, ((p.1.2 ν).val + (k + 1) + 1 - ((p.1.2 ν).val - (k + 1))) := by
            simp [target, Finset.card_product, Fintype.card_piFinset, hDir3, Nat.card_Icc]
        _ ≤ 4 * ∏ _ν : Fin 4, (2 * k + 3) := Nat.mul_le_mul_left 4 (Finset.prod_le_prod' fun ν _ => by omega)
        _ = 4 * (2 * k + 3) ^ 4 := by simp
    have hSub : (Finset.univ : Finset (Polymer3 N)).filter (fun γ => p ∈ localPlaqBox hN γ ∧ γ.1.card = k) ⊆
        near3.biUnion fun c => (Finset.univ : Finset (Polymer3 N)).filter fun γ => c ∈ γ.1 ∧ γ.1.card = k := fun γ hγ => by
      have hP := (Finset.mem_filter.mp hγ).2
      obtain ⟨c, hc⟩ := γ.2.1
      refine Finset.mem_biUnion.mpr ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun ν => by
        simpa [hP.2] using localPlaqBox_coord_diff_le hN γ hP.1 hc ν⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, hP.2⟩⟩
    calc ((Finset.univ : Finset (Polymer3 N)).filter fun γ => p ∈ localPlaqBox hN γ ∧ γ.1.card = k).card
        ≤ (near3.biUnion fun c => (Finset.univ : Finset (Polymer3 N)).filter fun γ => c ∈ γ.1 ∧ γ.1.card = k).card :=
          Finset.card_le_card hSub
      _ ≤ ∑ c ∈ near3, ((Finset.univ : Finset (Polymer3 N)).filter fun γ => c ∈ γ.1 ∧ γ.1.card = k).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _c ∈ near3, (2 * (2 ^ 16) ^ k) := Finset.sum_le_sum fun c _ => card_polymers_containing_le c k
      _ = near3.card * (2 * (2 ^ 16) ^ k) := by simp
      _ ≤ (4 * (2 * k + 3) ^ 4) * (2 * (2 ^ 16) ^ k) := Nat.mul_le_mul_right _ hNearCard
      _ = 8 * (2 * k + 3) ^ 4 * (2 ^ 16) ^ k := by ring
  have hrLe : Real.exp (60 - α) ≤ 1 / 4 := by
    calc Real.exp (60 - α) ≤ Real.exp (-(2 : ℕ)) := Real.exp_le_exp.mpr (by norm_num; linarith)
      _ ≤ (1 / 2 : ℝ) ^ 2 := exp_neg_le_inv_two_pow' 2
      _ = 1 / 4 := by norm_num
  have hPerPlaq : ∀ p : BoxCell (isoL N) 2,
      (∑ γ ∈ (Finset.univ : Finset (Polymer3 N)).filter (fun γ => p ∈ localPlaqBox hN γ),
        3840 * ((γ.1.card : ℝ) + 2) ^ 4 * (γ.1.card : ℝ) * Real.exp (-(α - 4) * (γ.1.card : ℝ))) ≤
        (4 / 3 : ℝ) * Real.exp (60 - α) := fun p => by
    let M := Fintype.card (BoxCell (isoL N) 3)
    have hPart : (Finset.univ : Finset (Polymer3 N)).filter (fun γ => p ∈ localPlaqBox hN γ) ⊆
        (Finset.Icc 1 M).biUnion fun k => (Finset.univ : Finset (Polymer3 N)).filter fun γ => p ∈ localPlaqBox hN γ ∧ γ.1.card = k :=
      fun γ hγ => Finset.mem_biUnion.mpr ⟨γ.1.card, Finset.mem_Icc.mpr ⟨Finset.Nonempty.card_pos γ.2.1, Finset.card_le_univ _⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hγ).2, rfl⟩⟩
    calc ∑ γ ∈ (Finset.univ : Finset (Polymer3 N)).filter (fun γ => p ∈ localPlaqBox hN γ),
          3840 * ((γ.1.card : ℝ) + 2) ^ 4 * (γ.1.card : ℝ) * Real.exp (-(α - 4) * (γ.1.card : ℝ))
        ≤ ∑ γ ∈ (Finset.Icc 1 M).biUnion (fun k => (Finset.univ : Finset (Polymer3 N)).filter fun γ => p ∈ localPlaqBox hN γ ∧ γ.1.card = k),
            3840 * ((γ.1.card : ℝ) + 2) ^ 4 * (γ.1.card : ℝ) * Real.exp (-(α - 4) * (γ.1.card : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hPart fun _ _ _ => by positivity
      _ ≤ ∑ k ∈ Finset.Icc 1 M, ∑ γ ∈ (Finset.univ : Finset (Polymer3 N)).filter (fun γ => p ∈ localPlaqBox hN γ ∧ γ.1.card = k),
            3840 * ((γ.1.card : ℝ) + 2) ^ 4 * (γ.1.card : ℝ) * Real.exp (-(α - 4) * (γ.1.card : ℝ)) :=
          sum_biUnion_le_sum' fun _ => by positivity
      _ ≤ ∑ k ∈ Finset.Icc 1 M, (Real.exp (60 - α)) ^ k := Finset.sum_le_sum fun k hk => by
          have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
          have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
          have hSumK : (∑ γ ∈ (Finset.univ : Finset (Polymer3 N)).filter (fun γ => p ∈ localPlaqBox hN γ ∧ γ.1.card = k),
              3840 * ((γ.1.card : ℝ) + 2) ^ 4 * (γ.1.card : ℝ) * Real.exp (-(α - 4) * (γ.1.card : ℝ))) =
              (((Finset.univ : Finset (Polymer3 N)).filter (fun γ => p ∈ localPlaqBox hN γ ∧ γ.1.card = k)).card : ℝ) *
                (3840 * ((k : ℝ) + 2) ^ 4 * (k : ℝ) * Real.exp (-(α - 4) * (k : ℝ))) := by
            calc (∑ γ ∈ (Finset.univ : Finset (Polymer3 N)).filter (fun γ => p ∈ localPlaqBox hN γ ∧ γ.1.card = k),
                    3840 * ((γ.1.card : ℝ) + 2) ^ 4 * (γ.1.card : ℝ) * Real.exp (-(α - 4) * (γ.1.card : ℝ)))
                = ∑ _γ ∈ (Finset.univ : Finset (Polymer3 N)).filter (fun γ => p ∈ localPlaqBox hN γ ∧ γ.1.card = k),
                    (3840 * ((k : ℝ) + 2) ^ 4 * (k : ℝ) * Real.exp (-(α - 4) * (k : ℝ))) :=
                  Finset.sum_congr rfl fun γ hγ => by rw [(Finset.mem_filter.mp hγ).2.2]
              _ = _ := by simp
          rw [hSumK]
          have hPoly1 : ((k : ℝ) + 2) ^ 4 ≤ 81 * (k : ℝ) ^ 4 := by
            have : (k : ℝ) + 2 ≤ 3 * (k : ℝ) := by linarith
            calc ((k : ℝ) + 2) ^ 4 ≤ (3 * (k : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) this 4
              _ = 81 * (k : ℝ) ^ 4 := by ring
          have hPoly2 : (2 * (k : ℝ) + 3) ^ 4 ≤ 625 * (k : ℝ) ^ 4 := by
            have : 2 * (k : ℝ) + 3 ≤ 5 * (k : ℝ) := by linarith
            calc (2 * (k : ℝ) + 3) ^ 4 ≤ (5 * (k : ℝ)) ^ 4 := pow_le_pow_left₀ (by positivity) this 4
              _ = 625 * (k : ℝ) ^ 4 := by ring
          have hConst : (1555200000 : ℝ) ≤ Real.exp (31 * (k : ℝ)) := by
            calc (1555200000 : ℝ) ≤ (2 : ℝ) ^ 31 := by norm_num
              _ ≤ Real.exp (31 : ℝ) := by simpa using two_pow_le_exp' 31
              _ ≤ Real.exp (31 * (k : ℝ)) := Real.exp_le_exp.mpr (by nlinarith)
          have hK9 : (k : ℝ) ^ 9 ≤ Real.exp (9 * (k : ℝ)) := by
            have hkE : (k : ℝ) ≤ Real.exp (k : ℝ) := by linarith [Real.add_one_le_exp (k : ℝ)]
            calc (k : ℝ) ^ 9 ≤ (Real.exp (k : ℝ)) ^ 9 := pow_le_pow_left₀ (by positivity) hkE 9
              _ = Real.exp (9 * (k : ℝ)) := by rw [← Real.exp_nat_mul]; congr 1
          have h2_16 : ((2 : ℝ) ^ 16) ^ k ≤ Real.exp (16 * (k : ℝ)) := by
            rw [← pow_mul]; simpa [Nat.cast_mul] using two_pow_le_exp' (16 * k)
          calc (((Finset.univ : Finset (Polymer3 N)).filter (fun γ => p ∈ localPlaqBox hN γ ∧ γ.1.card = k)).card : ℝ) *
                (3840 * ((k : ℝ) + 2) ^ 4 * (k : ℝ) * Real.exp (-(α - 4) * (k : ℝ)))
              ≤ ((8 * (2 * k + 3) ^ 4 * (2 ^ 16) ^ k : ℕ) : ℝ) *
                  (3840 * ((k : ℝ) + 2) ^ 4 * (k : ℝ) * Real.exp (-(α - 4) * (k : ℝ))) :=
                mul_le_mul_of_nonneg_right (by exact_mod_cast hCountPlaq p k) (by positivity)
            _ = (30720 * (2 * (k : ℝ) + 3) ^ 4 * ((k : ℝ) + 2) ^ 4 * (k : ℝ)) *
                  (((2 : ℝ) ^ 16) ^ k * Real.exp (-(α - 4) * (k : ℝ))) := by push_cast; ring
            _ ≤ (30720 * (625 * (k : ℝ) ^ 4) * (81 * (k : ℝ) ^ 4) * (k : ℝ)) *
                  (Real.exp (16 * (k : ℝ)) * Real.exp (-(α - 4) * (k : ℝ))) := by
                refine mul_le_mul ?_ (mul_le_mul_of_nonneg_right h2_16 (Real.exp_pos _).le) (by positivity) (by positivity)
                have h1 := mul_le_mul_of_nonneg_left hPoly2 (by norm_num : (0 : ℝ) ≤ 30720)
                have h2 := mul_le_mul h1 hPoly1 (by positivity) (by positivity)
                exact mul_le_mul_of_nonneg_right h2 (by positivity)
            _ = ((1555200000 : ℝ) * (k : ℝ) ^ 9) * (Real.exp (16 * (k : ℝ)) * Real.exp (-(α - 4) * (k : ℝ))) := by ring
            _ ≤ (Real.exp (31 * (k : ℝ)) * Real.exp (9 * (k : ℝ))) *
                  (Real.exp (16 * (k : ℝ)) * Real.exp (-(α - 4) * (k : ℝ))) :=
                mul_le_mul_of_nonneg_right (mul_le_mul hConst hK9 (by positivity) (Real.exp_pos _).le) (by positivity)
            _ = (Real.exp (60 - α)) ^ k := by
                rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_nat_mul]
                exact congrArg Real.exp (by ring)
      _ ≤ Real.exp (60 - α) / (1 - Real.exp (60 - α)) :=
          sum_geom_Icc_le' (Real.exp_pos _).le (by linarith) M
      _ ≤ (4 / 3 : ℝ) * Real.exp (60 - α) := by
          rw [div_le_iff₀ (by linarith : 0 < 1 - Real.exp (60 - α))]
          nlinarith [Real.exp_pos (60 - α)]
  calc ∑ γ : Polymer3 N, Real.exp (γ.1.card : ℝ) * polyCurv hN α q B γ
      ≤ ∑ γ : Polymer3 N, (q : ℝ) ^ 2 *
          (3840 * ((γ.1.card : ℝ) + 2) ^ 4 * (γ.1.card : ℝ) * Real.exp (-(α - 4) * (γ.1.card : ℝ))) *
          ∑ p ∈ localPlaqBox hN γ, (B p) ^ 2 := Finset.sum_le_sum fun γ _ => hEach γ
    _ = (q : ℝ) ^ 2 * ∑ p : BoxCell (isoL N) 2, (B p) ^ 2 *
          ∑ γ ∈ (Finset.univ : Finset (Polymer3 N)).filter (fun γ => p ∈ localPlaqBox hN γ),
            3840 * ((γ.1.card : ℝ) + 2) ^ 4 * (γ.1.card : ℝ) * Real.exp (-(α - 4) * (γ.1.card : ℝ)) := by
        rw [Finset.mul_sum]
        have hSwap : ∀ γ : Polymer3 N,
            (q : ℝ) ^ 2 * (3840 * ((γ.1.card : ℝ) + 2) ^ 4 * (γ.1.card : ℝ) * Real.exp (-(α - 4) * (γ.1.card : ℝ))) *
              ∑ p ∈ localPlaqBox hN γ, (B p) ^ 2 =
            ∑ p : BoxCell (isoL N) 2, if p ∈ localPlaqBox hN γ then
              (q : ℝ) ^ 2 * (B p) ^ 2 * (3840 * ((γ.1.card : ℝ) + 2) ^ 4 * (γ.1.card : ℝ) * Real.exp (-(α - 4) * (γ.1.card : ℝ)))
            else 0 := fun γ => by
          rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter, Finset.mul_sum]
          exact Finset.sum_congr rfl fun p _ => by ring
        rw [Finset.sum_congr rfl fun γ _ => hSwap γ, Finset.sum_comm]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [← Finset.sum_filter, Finset.mul_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun γ _ => by ring
    _ ≤ (q : ℝ) ^ 2 * ∑ p : BoxCell (isoL N) 2, (B p) ^ 2 * ((4 / 3 : ℝ) * Real.exp (60 - α)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun p _ =>
          mul_le_mul_of_nonneg_left (hPerPlaq p) (sq_nonneg _)) (sq_nonneg _)
    _ = ((4 / 3 : ℝ) * Real.exp (60 - α)) * (q : ℝ) ^ 2 * bDot ℝ B B := by
        rw [← Finset.sum_mul]; unfold bDot
        have hSq : ∑ p : BoxCell (isoL N) 2, (B p) ^ 2 = ∑ p : BoxCell (isoL N) 2, B p * B p :=
          Finset.sum_congr rfl fun p _ => sq (B p)
        rw [hSq]; ring

/-! ### 3. Sharp Pointwise Log-Lower Bound & Finite-Box Villain Lower Bound -/

/-- **Sharp Pointwise Monopole-Gas Log-Lower Bound (`β ≥ 170`):**
For every `N ≥ 2`, `β ≥ 170`, `q : ℤ`, integer spanning surface `S`, and `φ : W3 (isoL N)`:
`-(sharpMonopoleCoeff β * q² * ‖B_J‖₂²) ≤ ½ (log F(φ + φ_*) + log F(-φ + φ_*)) - log F(φ)`. -/
theorem monopoleGasF_pointwise_log_lower_bound_sharp {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ : 170 ≤ β) (q : ℤ) (S : BCochain ℤ (isoL N) 2) (φ : W3 (isoL N)) :
    -(sharpMonopoleCoeff β * (q : ℝ) ^ 2 * bDot ℝ (spinWaveField2 (isoL N) (fun p => (S p : ℝ)))
        (spinWaveField2 (isoL N) (fun p => (S p : ℝ)))) ≤
      (1 / 2 : ℝ) * (Real.log (monopoleGasF (isoL N) (monopoleAlpha β) (φ + monopolePhaseVec (isoL N) q S)) +
        Real.log (monopoleGasF (isoL N) (monopoleAlpha β) (-φ + monopolePhaseVec (isoL N) q S))) -
      Real.log (monopoleGasF (isoL N) (monopoleAlpha β) φ) := by
  let α := monopoleAlpha β
  have hα62 : 62 ≤ α := by
    have hpi := Real.pi_gt_three
    have hpi2 : (9 : ℝ) < Real.pi ^ 2 := by nlinarith
    unfold α monopoleAlpha; nlinarith
  have hαPos : 0 < α := by linarith
  let B := spinWaveField2 (isoL N) (fun p => (S p : ℝ))
  let φs := monopolePhaseVec (isoL N) q S
  let E (γ : Polymer3 N) (ρ : Supp3 γ) : ℝ := bDot ℝ (fun c => (ρ.1 c : ℝ)) (fun c => (ρ.1 c : ℝ))
  let θ (γ : Polymer3 N) (ρ : Supp3 γ) : ℝ := 2 * Real.pi * bDot ℝ (fun c => (ρ.1 c : ℝ)) φ.1.ofLp
  let δ (γ : Polymer3 N) (ρ : Supp3 γ) : ℝ :=
    2 * Real.pi * (q : ℝ) * bDot ℝ (fun p => (localSpanningSurface hN γ ρ.1 p : ℝ)) B
  let w (t : ℝ) (γ : Polymer3 N) : ℝ :=
    ∑' ρ : Supp3 γ, Real.exp (-α * E γ ρ) * Real.cos (θ γ ρ - t * δ γ ρ)
  let w' (t : ℝ) (γ : Polymer3 N) : ℝ :=
    ∑' ρ : Supp3 γ, Real.exp (-α * E γ ρ) * (δ γ ρ * Real.sin (θ γ ρ - t * δ γ ρ))
  let w'' (t : ℝ) (γ : Polymer3 N) : ℝ :=
    ∑' ρ : Supp3 γ, Real.exp (-α * E γ ρ) * (-(δ γ ρ ^ 2) * Real.cos (θ γ ρ - t * δ γ ρ))
  let u (γ : Polymer3 N) : ℝ := ∑' ρ : Supp3 γ, Real.exp (-α * E γ ρ)
  let v (γ : Polymer3 N) : ℝ := polyCurv hN α q B γ
  have hSumU : ∀ γ, Summable (fun ρ : Supp3 γ => Real.exp (-α * E γ ρ)) := fun γ => summable_supp3_weight hαPos γ
  have hSumV : ∀ γ, Summable (fun ρ : Supp3 γ => Real.exp (-α * E γ ρ) * (δ γ ρ) ^ 2) := fun γ =>
    summable_polyCurv hN (by linarith) q B γ
  have hSumD : ∀ γ, Summable (fun ρ : Supp3 γ => Real.exp (-α * E γ ρ) * |δ γ ρ|) := fun γ => by
    refine ((hSumU γ).add (hSumV γ)).of_nonneg_of_le (fun _ => by positivity) fun ρ => ?_
    have h1 : |δ γ ρ| ≤ 1 + (δ γ ρ) ^ 2 := by nlinarith [sq_nonneg (|δ γ ρ| - 1), sq_abs (δ γ ρ)]
    have hE := (Real.exp_pos (-α * E γ ρ)).le
    nlinarith
  have hw1 : ∀ t : ℝ, ∀ γ : Polymer3 N, HasDerivAt (fun s => w s γ) (w' t γ) t := fun t γ => by
    have hD : ∀ (ρ : Supp3 γ) (y : ℝ),
        HasDerivAt (fun s => Real.exp (-α * E γ ρ) * Real.cos (θ γ ρ - s * δ γ ρ))
          (Real.exp (-α * E γ ρ) * (δ γ ρ * Real.sin (θ γ ρ - y * δ γ ρ))) y := fun ρ y => by
      have hArg : HasDerivAt (fun s => θ γ ρ - s * δ γ ρ) (-δ γ ρ) y :=
        ((hasDerivAt_const y (θ γ ρ)).fun_sub ((hasDerivAt_id y).mul_const (δ γ ρ))).congr_deriv (by ring)
      exact (((Real.hasDerivAt_cos _).comp y hArg).const_mul (Real.exp (-α * E γ ρ))).congr_deriv (by ring)
    have hB : ∀ (ρ : Supp3 γ) (y : ℝ),
        ‖Real.exp (-α * E γ ρ) * (δ γ ρ * Real.sin (θ γ ρ - y * δ γ ρ))‖ ≤
          Real.exp (-α * E γ ρ) * |δ γ ρ| := fun ρ y => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) (Real.exp_pos _).le
    have hS0 : Summable (fun ρ : Supp3 γ => Real.exp (-α * E γ ρ) * Real.cos (θ γ ρ - (0 : ℝ) * δ γ ρ)) :=
      (hSumU γ).of_norm_bounded fun ρ => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    exact hasDerivAt_tsum (hSumD γ) hD hB hS0 t
  have hw2 : ∀ t : ℝ, ∀ γ : Polymer3 N, HasDerivAt (fun s => w' s γ) (w'' t γ) t := fun t γ => by
    have hD : ∀ (ρ : Supp3 γ) (y : ℝ),
        HasDerivAt (fun s => Real.exp (-α * E γ ρ) * (δ γ ρ * Real.sin (θ γ ρ - s * δ γ ρ)))
          (Real.exp (-α * E γ ρ) * (-(δ γ ρ ^ 2) * Real.cos (θ γ ρ - y * δ γ ρ))) y := fun ρ y => by
      have hArg : HasDerivAt (fun s => θ γ ρ - s * δ γ ρ) (-δ γ ρ) y :=
        ((hasDerivAt_const y (θ γ ρ)).fun_sub ((hasDerivAt_id y).mul_const (δ γ ρ))).congr_deriv (by ring)
      exact ((((Real.hasDerivAt_sin _).comp y hArg).const_mul (δ γ ρ)).const_mul (Real.exp (-α * E γ ρ))).congr_deriv (by ring)
    have hB : ∀ (ρ : Supp3 γ) (y : ℝ),
        ‖Real.exp (-α * E γ ρ) * (-(δ γ ρ ^ 2) * Real.cos (θ γ ρ - y * δ γ ρ))‖ ≤
          Real.exp (-α * E γ ρ) * (δ γ ρ) ^ 2 := fun ρ y => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)) (Real.exp_pos _).le
    have hS0 : Summable (fun ρ : Supp3 γ => Real.exp (-α * E γ ρ) * (δ γ ρ * Real.sin (θ γ ρ - (0 : ℝ) * δ γ ρ))) :=
      (hSumD γ).of_norm_bounded fun ρ => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) (Real.exp_pos _).le
    exact hasDerivAt_tsum (hSumV γ) hD hB hS0 t
  have hb0 : ∀ t : ℝ, ∀ γ : Polymer3 N, |w t γ| ≤ u γ := fun t γ => by
    have hNorm : ∀ ρ : Supp3 γ, ‖Real.exp (-α * E γ ρ) * Real.cos (θ γ ρ - t * δ γ ρ)‖ ≤ Real.exp (-α * E γ ρ) := fun ρ => by
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
      exact mul_le_of_le_one_right (Real.exp_pos _).le (Real.abs_cos_le_one _)
    exact (norm_tsum_le_tsum_norm ((hSumU γ).of_nonneg_of_le (fun _ => norm_nonneg _) hNorm)).trans
      (((hSumU γ).of_nonneg_of_le (fun _ => norm_nonneg _) hNorm).tsum_le_tsum hNorm (hSumU γ))
  have hb1 : ∀ t : ℝ, ∀ γ : Polymer3 N, |w' t γ| ≤ Real.sqrt (u γ * v γ) := fun t γ => by
    have hDle : |w' t γ| ≤ ∑' ρ : Supp3 γ, Real.exp (-α * E γ ρ) * |δ γ ρ| := by
      have hNorm : ∀ ρ : Supp3 γ, ‖Real.exp (-α * E γ ρ) * (δ γ ρ * Real.sin (θ γ ρ - t * δ γ ρ))‖ ≤
          Real.exp (-α * E γ ρ) * |δ γ ρ| := fun ρ => by
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _)) (Real.exp_pos _).le
      exact (norm_tsum_le_tsum_norm ((hSumD γ).of_nonneg_of_le (fun _ => norm_nonneg _) hNorm)).trans
        (((hSumD γ).of_nonneg_of_le (fun _ => norm_nonneg _) hNorm).tsum_le_tsum hNorm (hSumD γ))
    have hAMGM : ∀ r : ℝ, 0 < r → (∑' ρ : Supp3 γ, Real.exp (-α * E γ ρ) * |δ γ ρ|) ≤ (1 / (2 * r)) * u γ + (r / 2) * v γ := fun r hr => by
      dsimp only [u, v, polyCurv]
      rw [← tsum_mul_left, ← tsum_mul_left, ← ((hSumU γ).mul_left (1 / (2 * r))).tsum_add ((hSumV γ).mul_left (r / 2))]
      refine (hSumD γ).tsum_le_tsum (fun ρ => ?_) (((hSumU γ).mul_left _).add ((hSumV γ).mul_left _))
      have h1 : |δ γ ρ| ≤ (1 / (2 * r)) + (r / 2) * (δ γ ρ) ^ 2 := by
        have hSq : 0 ≤ (1 - r * |δ γ ρ|) ^ 2 := sq_nonneg _
        have h2r : 0 < 2 * r := by linarith
        have hAbs : |δ γ ρ| ^ 2 = (δ γ ρ) ^ 2 := sq_abs _
        have hMul : 2 * r * |δ γ ρ| ≤ 1 + r ^ 2 * (δ γ ρ) ^ 2 := by nlinarith [hSq, hAbs]
        have hDiv : |δ γ ρ| ≤ (1 + r ^ 2 * (δ γ ρ) ^ 2) / (2 * r) := by rw [le_div_iff₀ h2r]; linarith
        have hEq : (1 + r ^ 2 * (δ γ ρ) ^ 2) / (2 * r) = 1 / (2 * r) + (r / 2) * (δ γ ρ) ^ 2 := by field_simp [hr.ne']
        linarith
      nlinarith [(Real.exp_pos (-α * E γ ρ)).le]
    have hu0 : 0 ≤ u γ := tsum_nonneg fun _ => (Real.exp_pos _).le
    have hv0 : 0 ≤ v γ := tsum_nonneg fun _ => by positivity
    by_cases hvZero : v γ = 0
    · rw [hvZero, mul_zero, Real.sqrt_zero]
      by_contra hGt; push Not at hGt
      have h1 := hAMGM (u γ / |w' t γ| + 1) (by positivity)
      rw [hvZero, mul_zero, add_zero] at h1
      have h2 := hDle.trans h1
      have hden : 0 < 2 * (u γ / |w' t γ| + 1) := by positivity
      have h3 : |w' t γ| * (2 * (u γ / |w' t γ| + 1)) ≤ u γ := by
        have h2' : |w' t γ| ≤ u γ / (2 * (u γ / |w' t γ| + 1)) := by
          rw [div_eq_mul_inv, mul_comm]; simpa [one_div] using h2
        exact (le_div_iff₀ hden).mp h2'
      have h4 : |w' t γ| * (u γ / |w' t γ|) = u γ := mul_div_cancel₀ _ (by linarith)
      nlinarith
    · have hvPos : 0 < v γ := lt_of_le_of_ne hv0 (Ne.symm hvZero)
      by_cases huZero : u γ = 0
      · have hAll0 : ∀ ρ : Supp3 γ, Real.exp (-α * E γ ρ) = 0 := fun ρ =>
          le_antisymm (huZero ▸ (hSumU γ).le_tsum ρ fun _ _ => (Real.exp_pos _).le) (Real.exp_pos _).le
        have h0 : w' t γ = 0 := (tsum_congr fun ρ => by rw [hAll0 ρ, zero_mul]).trans tsum_zero
        rw [h0, abs_zero]; exact Real.sqrt_nonneg _
      · have huPos : 0 < u γ := lt_of_le_of_ne hu0 (Ne.symm huZero)
        have h1 := hAMGM (Real.sqrt (u γ / v γ)) (Real.sqrt_pos.mpr (div_pos huPos hvPos))
        have hEq : (1 / (2 * Real.sqrt (u γ / v γ))) * u γ + (Real.sqrt (u γ / v γ) / 2) * v γ = Real.sqrt (u γ * v γ) := by
          rw [Real.sqrt_div huPos.le, Real.sqrt_mul huPos.le]
          have hsu : 0 < Real.sqrt (u γ) := Real.sqrt_pos.mpr huPos
          have hsv : 0 < Real.sqrt (v γ) := Real.sqrt_pos.mpr hvPos
          field_simp [hsu.ne', hsv.ne']
          nlinarith [Real.sq_sqrt huPos.le, Real.sq_sqrt hvPos.le]
        exact hDle.trans (h1.trans_eq hEq)
  have hb2 : ∀ t : ℝ, ∀ γ : Polymer3 N, |w'' t γ| ≤ v γ := fun t γ => by
    have hNorm : ∀ ρ : Supp3 γ, ‖Real.exp (-α * E γ ρ) * (-(δ γ ρ ^ 2) * Real.cos (θ γ ρ - t * δ γ ρ))‖ ≤
        Real.exp (-α * E γ ρ) * (δ γ ρ) ^ 2 := fun ρ => by
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _), abs_of_nonneg (sq_nonneg _)]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (sq_nonneg _) (Real.abs_cos_le_one _)) (Real.exp_pos _).le
    exact (norm_tsum_le_tsum_norm ((hSumV γ).of_nonneg_of_le (fun _ => norm_nonneg _) hNorm)).trans
      (((hSumV γ).of_nonneg_of_le (fun _ => norm_nonneg _) hNorm).tsum_le_tsum hNorm (hSumV γ))
  have hw0 : w 0 = polyAct α φ := funext fun γ => tsum_congr fun ρ => by simp [E, θ]
  have hw1Eq : w 1 = polyAct α (φ + φs) := funext fun γ => tsum_congr fun ρ => by
    congr 1
    let ρK : K3 N := ⟨ρ.1, ρ.2.1⟩
    have hPh := monopolePhase_eq_of_bd2_eq (isoL N) q S ρK (localSpanningSurface hN γ ρ.1)
      (bd_localSpanningSurface hN γ ρ.2.1 fun c hne => (ρ.2.2 c).mp hne)
    have hIntDot : bDot ℝ (fun p => (localSpanningSurface hN γ ρ.1 p : ℝ)) (fun p => (S p : ℝ)) =
        (bDot ℤ (localSpanningSurface hN γ ρ.1) S : ℝ) := by unfold bDot; push_cast; rfl
    have hDotAdd : bDot ℝ (fun c => (ρ.1 c : ℝ)) (φ + φs).1.ofLp =
        bDot ℝ (fun c => (ρ.1 c : ℝ)) φ.1.ofLp + inner ℝ (intToW3 ρK) φs := by
      rw [inner_w3_eq_bDot]; unfold bDot; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by simp [intToW3, ρK]; ring
    rw [hDotAdd, hPh, hIntDot, mul_add]
    have hArg : 2 * Real.pi * bDot ℝ (fun c => (ρ.1 c : ℝ)) φ.1.ofLp +
        2 * Real.pi * ((q : ℝ) * ((bDot ℤ (localSpanningSurface hN γ ρ.1) S : ℝ) -
          bDot ℝ (fun p => (localSpanningSurface hN γ ρ.1 p : ℝ)) B)) =
        (θ γ ρ - 1 * δ γ ρ) + ((q * bDot ℤ (localSpanningSurface hN γ ρ.1) S : ℤ) : ℝ) * (2 * Real.pi) := by
      dsimp only [θ, δ]; push_cast; ring
    rw [hArg, Real.cos_add_int_mul_two_pi]
  have hwNeg1Eq : w (-1) = polyAct α (-φ + φs) := funext fun γ => tsum_congr fun ρ => by
    congr 1
    let ρK : K3 N := ⟨ρ.1, ρ.2.1⟩
    have hPh := monopolePhase_eq_of_bd2_eq (isoL N) q S ρK (localSpanningSurface hN γ ρ.1)
      (bd_localSpanningSurface hN γ ρ.2.1 fun c hne => (ρ.2.2 c).mp hne)
    have hIntDot : bDot ℝ (fun p => (localSpanningSurface hN γ ρ.1 p : ℝ)) (fun p => (S p : ℝ)) =
        (bDot ℤ (localSpanningSurface hN γ ρ.1) S : ℝ) := by unfold bDot; push_cast; rfl
    have hDotAdd : bDot ℝ (fun c => (ρ.1 c : ℝ)) (-φ + φs).1.ofLp =
        -bDot ℝ (fun c => (ρ.1 c : ℝ)) φ.1.ofLp + inner ℝ (intToW3 ρK) φs := by
      rw [inner_w3_eq_bDot]; unfold bDot; rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun c _ => by simp [intToW3, ρK]; ring
    rw [hDotAdd, hPh, hIntDot, mul_add]
    have hArg : 2 * Real.pi * (-bDot ℝ (fun c => (ρ.1 c : ℝ)) φ.1.ofLp) +
        2 * Real.pi * ((q : ℝ) * ((bDot ℤ (localSpanningSurface hN γ ρ.1) S : ℝ) -
          bDot ℝ (fun p => (localSpanningSurface hN γ ρ.1 p : ℝ)) B)) =
        -(θ γ ρ - (-1) * δ γ ρ) + ((q * bDot ℤ (localSpanningSurface hN γ ρ.1) S : ℤ) : ℝ) * (2 * Real.pi) := by
      dsimp only [θ, δ]; push_cast; ring
    rw [hArg, Real.cos_add_int_mul_two_pi, Real.cos_neg]
  have hLog := even_log_polymerZR_lower_bound (incompat := @incompat3 N)
    (incompat3_refl hN) (fun _ _ => incompat3_symm)
    (Λ := Finset.univ) (u := u) (v := v) (a := fun γ => (γ.1.card : ℝ)) (w := w) (w' := w') (w'' := w'')
    (fun _ _ => tsum_nonneg fun _ => (Real.exp_pos _).le)
    (fun _ _ => tsum_nonneg fun _ => by positivity)
    (koteckyPreiss_monopole (by linarith))
    (fun t _ γ _ => hw1 t γ) (fun t _ γ _ => hw2 t γ)
    (fun t _ γ _ => hb0 t γ) (fun t _ γ _ => hb1 t γ) (fun t _ γ _ => hb2 t γ)
  rw [hw0, hw1Eq, hwNeg1Eq, ← monopoleGasF_eq_polymerZR hN hαPos φ,
    ← monopoleGasF_eq_polymerZR hN hαPos (φ + φs),
    ← monopoleGasF_eq_polymerZR hN hαPos (-φ + φs)] at hLog
  have hCurv := sum_exp_mul_polyCurv_le_sharp hN hα62 q B
  unfold sharpMonopoleCoeff; linarith

/-- **Sharp Large-`β` Finite-Box Lower Bound on `Λ_N` with Exponentially Vanishing Monopole Term:**
For every `N ≥ 2`, `β ≥ 170`, `q : ℤ`, and integer spanning surface `S ∈ ℤ^{C²(Λ_N)}`:
`exp (-((1 / (2β) + sharpMonopoleCoeff β) * q² * ‖B_J‖₂²)) ≤ Re⟨W_{q, d₁* S}⟩_{Λ_N, β}`. -/
theorem boxVillain_coulomb_lower_bound_sharp {N : ℕ} [NeZero N] (hN : 2 ≤ N)
    {β : ℝ} (hβ : 170 ≤ β) (q : ℤ) (S : BCochain ℤ (isoL N) 2) :
    Real.exp (-((1 / (2 * β) + sharpMonopoleCoeff β) * (q : ℝ) ^ 2 *
      bDot ℝ (spinWaveField2 (isoL N) (fun p => (S p : ℝ)))
        (spinWaveField2 (isoL N) (fun p => (S p : ℝ))))) ≤
      (boxVillainWilsonExpect (isoL N) β q (bdAdj ℤ (isoL N) 1 S)).re := by
  have hβPos : 0 < β := by linarith
  have hFac := congrArg Complex.re (boxVillainWilsonExpect_eq_spinWave_mul_monopole (isoL N) hβPos q S)
  rw [← Complex.ofReal_mul, Complex.ofReal_re] at hFac
  rw [hFac]
  let B := spinWaveField2 (isoL N) (fun p => (S p : ℝ))
  have hMon : Real.exp (-(sharpMonopoleCoeff β * (q : ℝ) ^ 2 * bDot ℝ B B)) ≤ monopoleExpect (isoL N) β q S :=
    monopoleExpect_ge_of_pointwise_log_bound (isoL N) hβPos q S
      (monopoleGasF_pointwise_log_lower_bound_sharp hN hβ q S)
  calc Real.exp (-((1 / (2 * β) + sharpMonopoleCoeff β) * (q : ℝ) ^ 2 * bDot ℝ B B))
      = Real.exp (-((q : ℝ) ^ 2 / (2 * β)) * bDot ℝ B B) *
          Real.exp (-(sharpMonopoleCoeff β * (q : ℝ) ^ 2 * bDot ℝ B B)) := by
          rw [← Real.exp_add]; congr 1; ring
    _ ≤ Real.exp (-((q : ℝ) ^ 2 / (2 * β)) * bDot ℝ B B) * monopoleExpect (isoL N) β q S :=
          mul_le_mul_of_nonneg_left hMon (Real.exp_pos _).le

end
end SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb
