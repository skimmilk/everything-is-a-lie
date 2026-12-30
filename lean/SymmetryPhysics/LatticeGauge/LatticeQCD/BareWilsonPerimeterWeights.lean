/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.LatticeGauge.LatticeQCD.BareWilsonPerimeterMatthews

/-!
# `G_refl`-Orbit Plaquette & Link Weights and Uniform `ℓ¹` / `N ≥ 3` Remainder Bounds

Builds on `BareWilsonPerimeterMatthews` to define the atomic Mayer weights for the `G_refl`-orbit
super-polymer expansion and prove their uniform bounds:

1. **Plaquette-Orbit Weight (`plaqOrbitWeight`, `abs_plaqOrbitWeight_le`):**
   `G_refl`-invariant, `suNConj`-invariant real weight `|Ψ_o(U)| ≤ 8 (e^{2β} - 1)` for
   `o.card ≤ 4` and `e^{2β} - 1 ≤ 1/4`.
2. **Link-Orbit Weight (`linkOrbitWeightE`, `grassmannL1Norm_linkOrbitWeight_le`):**
   Even Grassmann weight `G_o(U) = (∏_{e ∈ o} gExpE (linkHoppingE e (U e) κ)) - 1` with
   `G_refl` covariance, `conjK + gConj + suNConj` reality, and `ℓ¹` norm `≤ 8 h` (`4 h ≤ 1/2`).
3. **On-Loop Split & `N ≥ 3` `O(κ²)` Remainder Bound (`bareOppE`, `remLoopE`,
   `grassmannL1Norm_integral_remLoopG_le`):**
   Proves `bareOppE + remLoopE = gExpE (linkHoppingE e_k)` and, for all `N ≥ 3` and `h ≤ 1/2`,
   exact Haar cancellation of `O(1)` and `O(κ)` terms yielding `ℓ¹` norm `≤ 2 h²`.
-/

namespace SymmetryPhysics.LatticeGauge.WilsonFermions4D
open SymmetryPhysics.Lie.Representations
open SymmetryPhysics.Lie.Anomalies
open SymmetryPhysics.Lie.Algebras
open SymmetryPhysics.CompactLie
open SymmetryPhysics.LatticeGauge SymmetryPhysics.LatticeGauge.SU2D4 SymmetryPhysics.LatticeGauge.SUND4
open SymmetryPhysics.LatticeGauge.SUNTemporal SymmetryPhysics.LatticeGauge.SUND4Coupled
open SymmetryPhysics.LatticeGauge.Z2D4 SymmetryPhysics.LatticeGauge.Grassmann
open SymmetryPhysics.LatticeGauge.FradkinShenkerSUN MeasureTheory
open scoped BigOperators Matrix Real

noncomputable section

section OrbitWeightsAndBounds
variable {L : Fin 4 → ℕ} {Nf N : ℕ}

/-- Real plaquette-orbit Mayer weight `∏_{p ∈ o} (w_β(U_p) / Z_β) - 1`. -/
def plaqOrbitWeight (N : ℕ) (β : ℝ) (o : Finset (Plaq4DZ L)) (U : Config4D N L) : ℝ :=
  (∏ p ∈ o, linkWeight N β (plaqHol4D N U p) / linkPartition N β) - 1

/-- Even Grassmann link-orbit Mayer weight `(∏_{e ∈ o} gExpE (linkHoppingE e (U e) κ)) - 1`. -/
def linkOrbitWeightE (o : Finset (Link4D L)) (U : Config4D N L) (κ : ℝ) : EvenGrassmann (2 * nQ L Nf N) :=
  (∏ e ∈ o, EvenGrassmann.gExpE (linkHoppingE (Nf := Nf) e (U e) κ)) - 1

/-- On-loop split `gExpE (linkHoppingE e_k) = bareOppE k + remLoopE k`. -/
def bareOppG (rp : RectParams L) (k : Fin rp.perim) (u : CompactSU N) (κ : ℝ) : Grassmann (2 * nQ L Nf N) :=
  if (rectOrientedLinkAt rp k).2 then bwdHopG (Nf := Nf) (rectLinkAt rp k) u κ
  else fwdHopG (Nf := Nf) (rectLinkAt rp k) u κ

def bareFwdG (rp : RectParams L) (k : Fin rp.perim) (u : CompactSU N) (κ : ℝ) : Grassmann (2 * nQ L Nf N) :=
  if (rectOrientedLinkAt rp k).2 then fwdHopG (Nf := Nf) (rectLinkAt rp k) u κ
  else bwdHopG (Nf := Nf) (rectLinkAt rp k) u κ

def remLoopG (rp : RectParams L) (k : Fin rp.perim) (u : CompactSU N) (κ : ℝ) : Grassmann (2 * nQ L Nf N) :=
  gExp (linkHoppingG (Nf := Nf) (rectLinkAt rp k) u κ) - bareOppG rp k u κ

lemma isEven_bareOppG (rp : RectParams L) (k : Fin rp.perim) (u : CompactSU N) (κ : ℝ) :
    IsEven (bareOppG (Nf := Nf) rp k u κ) := by
  unfold bareOppG; split_ifs; exact isEven_bwdHopG _ _ _; exact isEven_fwdHopG _ _ _

lemma isEven_remLoopG (rp : RectParams L) (k : Fin rp.perim) (u : CompactSU N) (κ : ℝ) :
    IsEven (remLoopG (Nf := Nf) rp k u κ) :=
  isEven_sub (isEven_gExp (isEven_linkHoppingG _ _ _)) (isEven_bareOppG rp k u κ)

def bareOppE (rp : RectParams L) (k : Fin rp.perim) (u : CompactSU N) (κ : ℝ) : EvenGrassmann (2 * nQ L Nf N) :=
  ⟨bareOppG (Nf := Nf) rp k u κ, isEven_bareOppG rp k u κ⟩

def remLoopE (rp : RectParams L) (k : Fin rp.perim) (u : CompactSU N) (κ : ℝ) : EvenGrassmann (2 * nQ L Nf N) :=
  ⟨remLoopG (Nf := Nf) rp k u κ, isEven_remLoopG rp k u κ⟩

lemma bareOppE_add_remLoopE (rp : RectParams L) (k : Fin rp.perim) (u : CompactSU N) (κ : ℝ) :
    bareOppE (Nf := Nf) rp k u κ + remLoopE (Nf := Nf) rp k u κ =
      EvenGrassmann.gExpE (linkHoppingE (Nf := Nf) (rectLinkAt rp k) u κ) :=
  EvenGrassmann.ext (by change bareOppG rp k u κ + (gExp _ - bareOppG rp k u κ) = _; abel)

/-- Uniform plaquette-orbit bound `|Ψ_o(U)| ≤ 8 * (exp(2β) - 1)` for `o.card ≤ 4` and `exp(2β) - 1 ≤ 1/4`. -/
theorem abs_plaqOrbitWeight_le {β : ℝ} (hβ : 0 ≤ β) (hsmall : Real.exp (2 * β) - 1 ≤ 1 / 4)
    {o : Finset (Plaq4DZ L)} (ho : o.card ≤ 4) (U : Config4D N L) :
    |plaqOrbitWeight N β o U| ≤ 8 * (Real.exp (2 * β) - 1) := by
  have h1 : ∀ p ∈ o, Real.exp (-2 * β) ≤ linkWeight N β (plaqHol4D N U p) / linkPartition N β ∧
      linkWeight N β (plaqHol4D N U p) / linkPartition N β ≤ Real.exp (2 * β) := fun p _ => by
    have hw := linkWeight_bounds N hβ (plaqHol4D N U p); have hZ := linkPartition_bounds N hβ
    constructor
    · calc Real.exp (-2 * β) = Real.exp (-β) / Real.exp β := by rw [← Real.exp_sub]; ring_nf
        _ ≤ linkWeight N β (plaqHol4D N U p) / linkPartition N β :=
          div_le_div₀ (Real.exp_nonneg _) hw.1 (linkPartition_pos N β) hZ.2
    · calc linkWeight N β (plaqHol4D N U p) / linkPartition N β ≤ Real.exp β / Real.exp (-β) :=
          div_le_div₀ (Real.exp_nonneg _) hw.2 (Real.exp_pos _) hZ.1
        _ = Real.exp (2 * β) := by rw [← Real.exp_sub]; ring_nf
  have hprod_hi : (∏ p ∈ o, linkWeight N β (plaqHol4D N U p) / linkPartition N β) ≤ Real.exp (2 * β) ^ o.card :=
    (Finset.prod_le_prod (fun p hp => (Real.exp_pos _).le.trans (h1 p hp).1) (fun p hp => (h1 p hp).2)).trans_eq (by simp)
  have hprod_lo : Real.exp (-2 * β) ^ o.card ≤ ∏ p ∈ o, linkWeight N β (plaqHol4D N U p) / linkPartition N β :=
    (by simp : Real.exp (-2 * β) ^ o.card = ∏ _p ∈ o, Real.exp (-2 * β)).trans_le
      (Finset.prod_le_prod (fun _ _ => (Real.exp_pos _).le) fun p hp => (h1 p hp).1)
  set x := Real.exp (2 * β) - 1
  have hx0 : 0 ≤ x := by simp only [x]; linarith [Real.one_le_exp (show 0 ≤ 2 * β by linarith)]
  have hpow4 : (1 + x) ^ o.card - 1 ≤ 8 * x := by
    have hle : (1 + x) ^ o.card ≤ (1 + x) ^ 4 := pow_le_pow_right₀ (by linarith) ho
    have h4 : (1 + x) ^ 4 - 1 = x * (4 + 6 * x + 4 * x ^ 2 + x ^ 3) := by ring
    have hbr : 4 + 6 * x + 4 * x ^ 2 + x ^ 3 ≤ 8 := by nlinarith [sq_nonneg x]
    nlinarith
  have hhi : (∏ p ∈ o, linkWeight N β (plaqHol4D N U p) / linkPartition N β) - 1 ≤ 8 * x := by
    have : Real.exp (2 * β) = 1 + x := by simp [x]
    rw [this] at hprod_hi; linarith
  have hlo : -(8 * x) ≤ (∏ p ∈ o, linkWeight N β (plaqHol4D N U p) / linkPartition N β) - 1 := by
    have hinv : (1 : ℝ) - Real.exp (-2 * β) ^ o.card ≤ Real.exp (2 * β) ^ o.card - 1 := by
      have hmul : Real.exp (-2 * β) ^ o.card * Real.exp (2 * β) ^ o.card = 1 := by
        rw [← mul_pow, ← Real.exp_add]; simp
      have hge1 : 1 ≤ Real.exp (2 * β) ^ o.card := one_le_pow₀ (Real.one_le_exp (by linarith))
      nlinarith [pow_pos (Real.exp_pos (-2 * β)) o.card]
    have : Real.exp (2 * β) = 1 + x := by simp [x]
    rw [this] at hinv; linarith
  exact abs_le.mpr ⟨hlo, hhi⟩

/-- Hopping `ℓ¹` parameter `16 * Nf * N^2 * |κ|`. -/
def hopL1Bound (N Nf : ℕ) (κ : ℝ) : ℝ := 16 * (Nf : ℝ) * (N : ℝ) ^ 2 * |κ|

lemma hopL1Bound_nonneg (N Nf : ℕ) (κ : ℝ) : 0 ≤ hopL1Bound N Nf κ := by
  unfold hopL1Bound; positivity

lemma grassmannL1Norm_fwdHopG_le (e : Link4D L) (u : CompactSU N) (κ : ℝ) :
    grassmannL1Norm (fwdHopG (Nf := Nf) e u κ) ≤ 8 * (Nf : ℝ) * (N : ℝ) ^ 2 * |κ| := by
  have hspin : ∑ α : Fin 4, ∑ β : Fin 4, ‖stepSpinMat (e.1, false) α β‖ ≤ 8 := by
    rcases e with ⟨μ, _⟩; fin_cases μ <;> (simp [stepSpinMat, γE, Fin.sum_univ_four]; norm_num)
  unfold fwdHopG
  refine (grassmannL1Norm_sum_le _ _).trans ?_
  calc ∑ _f : Fin Nf, grassmannL1Norm _
      ≤ ∑ _f : Fin Nf, ∑ α : Fin 4, ∑ β : Fin 4, ∑ a : Fin N, ∑ b : Fin N,
          |κ| * ‖stepSpinMat (e.1, false) α β‖ * 1 := Finset.sum_le_sum fun f _ =>
        (grassmannL1Norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ =>
          (grassmannL1Norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ =>
            (grassmannL1Norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
              (grassmannL1Norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => by
                rw [grassmannL1Norm_smul, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
                have hg : grassmannL1Norm (qBar e.2.1 f α a * qPsi (stepSite e.2.1 e.1 e.2.2) f β b) ≤ 1 := by
                  refine (grassmannL1Norm_mul_le _ _).trans ?_
                  rw [qBar, qPsi, psiBar, psi, grassmannL1Norm_gen, grassmannL1Norm_gen, one_mul]
                exact (mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq (mul_one _) |>.trans
                  (mul_le_mul_of_nonneg_left (norm_suN_entry_le_one N u a b) (by positivity))))))
    _ = (Nf : ℝ) * (N : ℝ) ^ 2 * |κ| * (∑ α : Fin 4, ∑ β : Fin 4, ‖stepSpinMat (e.1, false) α β‖) := by
        simp [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
    _ ≤ (Nf : ℝ) * (N : ℝ) ^ 2 * |κ| * 8 := mul_le_mul_of_nonneg_left hspin (by positivity)
    _ = 8 * (Nf : ℝ) * (N : ℝ) ^ 2 * |κ| := by ring

lemma grassmannL1Norm_bwdHopG_le (e : Link4D L) (u : CompactSU N) (κ : ℝ) :
    grassmannL1Norm (bwdHopG (Nf := Nf) e u κ) ≤ 8 * (Nf : ℝ) * (N : ℝ) ^ 2 * |κ| := by
  have hspin : ∑ α : Fin 4, ∑ β : Fin 4, ‖stepSpinMat (e.1, true) α β‖ ≤ 8 := by
    rcases e with ⟨μ, _⟩; fin_cases μ <;> (simp [stepSpinMat, γE, Fin.sum_univ_four]; norm_num)
  unfold bwdHopG
  refine (grassmannL1Norm_sum_le _ _).trans ?_
  calc ∑ _f : Fin Nf, grassmannL1Norm _
      ≤ ∑ _f : Fin Nf, ∑ α : Fin 4, ∑ β : Fin 4, ∑ a : Fin N, ∑ b : Fin N,
          |κ| * ‖stepSpinMat (e.1, true) α β‖ * 1 := Finset.sum_le_sum fun f _ =>
        (grassmannL1Norm_sum_le _ _).trans (Finset.sum_le_sum fun α _ =>
          (grassmannL1Norm_sum_le _ _).trans (Finset.sum_le_sum fun β _ =>
            (grassmannL1Norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ =>
              (grassmannL1Norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => by
                rw [grassmannL1Norm_smul, norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs]
                have hg : grassmannL1Norm (qBar (stepSite e.2.1 e.1 e.2.2) f α a * qPsi e.2.1 f β b) ≤ 1 := by
                  refine (grassmannL1Norm_mul_le _ _).trans ?_
                  rw [qBar, qPsi, psiBar, psi, grassmannL1Norm_gen, grassmannL1Norm_gen, one_mul]
                have hu : ‖(star u.1) a b‖ ≤ 1 := by
                  rw [Matrix.star_apply, norm_star]; exact norm_suN_entry_le_one N u b a
                exact (mul_le_mul_of_nonneg_left hg (by positivity)).trans_eq (mul_one _) |>.trans
                  (mul_le_mul_of_nonneg_left hu (by positivity))))))
    _ = (Nf : ℝ) * (N : ℝ) ^ 2 * |κ| * (∑ α : Fin 4, ∑ β : Fin 4, ‖stepSpinMat (e.1, true) α β‖) := by
        simp [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
    _ ≤ (Nf : ℝ) * (N : ℝ) ^ 2 * |κ| * 8 := mul_le_mul_of_nonneg_left hspin (by positivity)
    _ = 8 * (Nf : ℝ) * (N : ℝ) ^ 2 * |κ| := by ring

lemma grassmannL1Norm_linkHoppingG_le (e : Link4D L) (u : CompactSU N) (κ : ℝ) :
    grassmannL1Norm (linkHoppingG (Nf := Nf) e u κ) ≤ hopL1Bound N Nf κ := by
  unfold linkHoppingG hopL1Bound
  linarith [grassmannL1Norm_add_le (fwdHopG (Nf := Nf) e u κ) (bwdHopG (Nf := Nf) e u κ),
    grassmannL1Norm_fwdHopG_le (Nf := Nf) e u κ, grassmannL1Norm_bwdHopG_le (Nf := Nf) e u κ]

/-- Uniform `ℓ¹` bound on `gExp (linkHoppingG e u κ)` (`≤ 2` when `hopL1Bound ≤ 1/2`). -/
lemma grassmannL1Norm_gExp_linkHoppingG_le (e : Link4D L) (u : CompactSU N) {κ : ℝ}
    (hsmall : hopL1Bound N Nf κ ≤ 1 / 2) :
    grassmannL1Norm (gExp (linkHoppingG (Nf := Nf) e u κ)) ≤ 2 := by
  have ha : grassmannL1Norm (linkHoppingG (Nf := Nf) e u κ) ≤ 1 / 2 :=
    (grassmannL1Norm_linkHoppingG_le e u κ).trans hsmall
  have h1 := grassmannL1Norm_gExp_sub_one_le ha
  have htri := grassmannL1Norm_add_le (gExp (linkHoppingG (Nf := Nf) e u κ) - 1) 1
  rw [sub_add_cancel, grassmannL1Norm_one] at htri
  linarith

/-- Uniform `ℓ¹` bound on `linkOrbitWeightE o U κ` for `o.card ≤ 4` and `4 * hopL1Bound ≤ 1/2`. -/
theorem grassmannL1Norm_linkOrbitWeight_le {o : Finset (Link4D L)} (ho : o.card ≤ 4)
    (U : Config4D N L) {κ : ℝ} (hsmall : 4 * hopL1Bound N Nf κ ≤ 1 / 2) :
    grassmannL1Norm (linkOrbitWeightE (Nf := Nf) o U κ).1 ≤ 8 * hopL1Bound N Nf κ := by
  have hval : (linkOrbitWeightE (Nf := Nf) o U κ).1 =
      gExp (∑ e ∈ o, linkHoppingG (Nf := Nf) e (U e) κ) - 1 := by
    rw [linkOrbitWeightE, EvenGrassmann.val_sub, EvenGrassmann.val_one,
      ← EvenGrassmann.gExpE_sum o _ (fun e _ => linkHoppingG_empty e (U e) κ),
      EvenGrassmann.val_gExpE, EvenGrassmann.val_sum]; rfl
  rw [hval]
  have hsum : grassmannL1Norm (∑ e ∈ o, linkHoppingG (Nf := Nf) e (U e) κ) ≤ 4 * hopL1Bound N Nf κ :=
    (grassmannL1Norm_sum_le _ _).trans ((Finset.sum_le_sum fun e _ => grassmannL1Norm_linkHoppingG_le e (U e) κ).trans
      (by simp only [Finset.sum_const, nsmul_eq_mul]; exact mul_le_mul_of_nonneg_right (by exact_mod_cast ho) (hopL1Bound_nonneg N Nf κ)))
  have h1 := grassmannL1Norm_gExp_sub_one_le (hsum.trans hsmall)
  linarith

private lemma suNHaar_entry_eq_zero' {N : ℕ} (hN : 2 ≤ N) (i j : Fin N) :
    ∫ u : CompactSU N, u.1 i j ∂(suNHaarMeasure N) = 0 := by
  let z := suNCenterGen N hN
  have hz : suNCenterPhase N ≠ 1 := by
    intro heq
    have hre := congrArg Complex.re heq
    have hcre : (suNCenterPhase N).re = Real.cos (2 * Real.pi / (N : ℝ)) := by
      rw [suNCenterPhase, show (2 * (Real.pi : ℂ) * Complex.I / (N : ℂ)) =
        ((2 * Real.pi / (N : ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_ofReal_mul_I_re]
    rw [hcre, Complex.one_re] at hre
    rw [Real.cos_eq_one_iff] at hre
    rcases hre with ⟨k, hk⟩
    have hkz : k * (N : ℤ) = 1 := by
      have h2pi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
      have hN0 : (N : ℝ) ≠ 0 := by positivity
      have hk1 : (k : ℝ) * (N : ℝ) = 1 := by field_simp [h2pi, hN0] at hk; linarith
      exact_mod_cast hk1
    have hN2 : (2 : ℤ) ≤ N := by exact_mod_cast hN
    rcases le_or_gt k 0 with hk0 | hk1 <;> nlinarith
  have hmul : ∫ u : CompactSU N, u.1 i j ∂(suNHaarMeasure N) =
      suNCenterPhase N * ∫ u : CompactSU N, u.1 i j ∂(suNHaarMeasure N) := by
    rw [← integral_const_mul]
    have hcomp := mp_integral_comp (measurePreserving_mul_left (suNHaarMeasure N) z) (continuous_suN_entry N i j)
    rw [← hcomp]; refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
    change (z.1 * u.1) i j = suNCenterPhase N * u.1 i j
    simp [z, suNCenterGen, Matrix.mul_apply, Matrix.one_apply]
  have h0 : (suNCenterPhase N - 1) * ∫ u : CompactSU N, u.1 i j ∂(suNHaarMeasure N) = 0 := by linear_combination -hmul
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hz)

private lemma suNHaar_inv_entry_eq_zero' {N : ℕ} (hN : 2 ≤ N) (i j : Fin N) :
    ∫ u : CompactSU N, u⁻¹.1 i j ∂(suNHaarMeasure N) = 0 := by
  have hcomp := mp_integral_comp (measurePreserving_inv_suN N) (continuous_suN_entry N i j)
  rw [suNHaar_entry_eq_zero' hN i j] at hcomp; exact hcomp

/-- **Exact `O(κ²)` On-Loop Remainder Bound (`N ≥ 3`):**
Integrating a static Wilson matrix entry `(V_k)_{i j}` against `remLoopG rp k u κ` over `SU(N)`
cancels both `O(1)` and `O(κ)` terms (`N ≥ 3`), leaving `ℓ¹` norm `≤ 2 * (hopL1Bound N Nf κ)²`. -/
theorem grassmannL1Norm_integral_remLoopG_le (hN : 3 ≤ N) (rp : RectParams L)
    (k : Fin rp.perim) {κ : ℝ} (hsmall : hopL1Bound N Nf κ ≤ 1 / 2) (i j : Fin N) :
    let V : CompactSU N → ℂ := fun u => if (rectOrientedLinkAt rp k).2 then u.1 i j else u⁻¹.1 i j
    grassmannL1Norm (fun S => ∫ u : CompactSU N, V u * remLoopG (Nf := Nf) rp k u κ S ∂(suNHaarMeasure N)) ≤
      2 * (hopL1Bound N Nf κ) ^ 2 := by
  intro V
  let e := rectLinkAt rp k
  let tail : CompactSU N → Grassmann (2 * nQ L Nf N) := fun u =>
    gExp (linkHoppingG (Nf := Nf) e u κ) - 1 - linkHoppingG (Nf := Nf) e u κ
  have hdecomp : ∀ u : CompactSU N, remLoopG (Nf := Nf) rp k u κ =
      1 + bareFwdG (Nf := Nf) rp k u κ + tail u := fun u => by
    have hsum : bareOppG (Nf := Nf) rp k u κ + bareFwdG (Nf := Nf) rp k u κ = linkHoppingG (Nf := Nf) e u κ := by
      unfold bareOppG bareFwdG linkHoppingG; split_ifs <;> abel
    unfold remLoopG tail; rw [← hsum]; abel
  have hV_cont : Continuous V := by
    unfold V; split_ifs
    · exact continuous_suN_entry N i j
    · exact (continuous_suN_entry N i j).comp continuous_inv
  have h0 : ∫ u : CompactSU N, V u ∂(suNHaarMeasure N) = 0 := by
    unfold V; split_ifs
    · exact suNHaar_entry_eq_zero' (by omega) i j
    · exact suNHaar_inv_entry_eq_zero' (by omega) i j
  have h1 : ∀ S, ∫ u : CompactSU N, V u * bareFwdG (Nf := Nf) rp k u κ S ∂(suNHaarMeasure N) = 0 := fun S => by
    have hlin : ∀ (b : Bool) (c : Fin N → Fin N → ℂ),
        ∫ u : CompactSU N, (if b then u.1 i j else u⁻¹.1 i j) *
          (∑ a : Fin N, ∑ b' : Fin N, c a b' * (if b then u.1 a b' else (star u.1) a b')) ∂(suNHaarMeasure N) = 0 := fun b c => by
      simp_rw [Finset.mul_sum]
      rw [integral_finsetSum _ fun a _ => (continuous_finsetSum _ fun b' _ => by
        cases b
        · exact ((continuous_suN_entry N i j).comp continuous_inv).mul (continuous_const.mul (continuous_suN_entry N b' a).star)
        · exact (continuous_suN_entry N i j).mul (continuous_const.mul (continuous_suN_entry N a b'))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
      refine Finset.sum_eq_zero fun a _ => ?_
      rw [integral_finsetSum _ fun b' _ => by
        cases b
        · exact (((continuous_suN_entry N i j).comp continuous_inv).mul (continuous_const.mul (continuous_suN_entry N b' a).star)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        · exact ((continuous_suN_entry N i j).mul (continuous_const.mul (continuous_suN_entry N a b'))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
      refine Finset.sum_eq_zero fun b' _ => ?_
      rw [show (fun u : CompactSU N => (if b then u.1 i j else u⁻¹.1 i j) * (c a b' * (if b then u.1 a b' else (star u.1) a b'))) =
          fun u => c a b' * ((if b then u.1 i j else u⁻¹.1 i j) * (if b then u.1 a b' else (star u.1) a b')) from funext fun _ => by ring,
        integral_const_mul]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte]
        have hcont : Continuous (fun g : CompactSU N => g.1 i j * g.1 a b') :=
          (continuous_suN_entry N i j).mul (continuous_suN_entry N a b')
        have hmp := mp_integral_comp (measurePreserving_inv_suN N) hcont
        change c a b' * (∫ u : CompactSU N, ((fun g : CompactSU N => g.1 i j * g.1 a b') (u⁻¹)) ∂(suNHaarMeasure N)) = 0
        rw [hmp, suNHaar_entry_mul_entry_eq_zero hN i j a b', mul_zero]
      · simp only [↓reduceIte, suNHaar_entry_mul_entry_eq_zero hN i j a b', mul_zero]
    have hreord : ∀ (M_s : Fin 4 → Fin 4 → ℂ) (x y : Site4D L) (U_m : CompactSU N → Matrix (Fin N) (Fin N) ℂ) (u : CompactSU N),
        (∑ f : Fin Nf, ∑ α : Fin 4, ∑ β : Fin 4, ∑ a : Fin N, ∑ b' : Fin N,
          (-(κ : ℂ) * M_s α β * U_m u a b') * (qBar x f α a * qPsi y f β b') S) =
        ∑ a : Fin N, ∑ b' : Fin N,
          (∑ f : Fin Nf, ∑ α : Fin 4, ∑ β : Fin 4,
            (-(κ : ℂ) * M_s α β * (qBar x f α a * qPsi y f β b') S)) * U_m u a b' := fun M_s x y U_m u => by
      simp_rw [Finset.sum_mul]
      have hcomm5 : ∀ (F : Fin Nf → Fin 4 → Fin 4 → Fin N → Fin N → ℂ),
          (∑ f, ∑ α, ∑ β, ∑ a, ∑ b', F f α β a b') = ∑ a, ∑ b', ∑ f, ∑ α, ∑ β, F f α β a b' := fun F => by
        calc (∑ f, ∑ α, ∑ β, ∑ a, ∑ b', F f α β a b')
            = ∑ a, ∑ f, ∑ α, ∑ β, ∑ b', F f α β a b' := by
                trans ∑ f, ∑ α, ∑ a, ∑ β, ∑ b', F f α β a b'
                · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                trans ∑ f, ∑ a, ∑ α, ∑ β, ∑ b', F f α β a b'
                · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                exact Finset.sum_comm
          _ = ∑ a, ∑ b', ∑ f, ∑ α, ∑ β, F f α β a b' := Finset.sum_congr rfl fun a _ => by
                trans ∑ f, ∑ α, ∑ b', ∑ β, F f α β a b'
                · exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                trans ∑ f, ∑ b', ∑ α, ∑ β, F f α β a b'
                · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                exact Finset.sum_comm
      rw [hcomm5]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
        Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    unfold bareFwdG
    cases hb : (rectOrientedLinkAt rp k).2
    · simp only [hb, Bool.false_eq_true, ↓reduceIte, V, bwdHopG, Grassmann.sum_apply, Grassmann.smul_apply]
      have hrw : (fun u : CompactSU N => u⁻¹.1 i j * _) = _ := funext fun u =>
        congrArg (u⁻¹.1 i j * ·) (hreord (stepSpinMat (e.1, true)) (stepSite e.2.1 e.1 e.2.2) e.2.1 (fun g => star g.1) u)
      rw [hrw]; simpa only [Bool.false_eq_true, ↓reduceIte] using hlin false _
    · simp only [hb, ↓reduceIte, V, fwdHopG, Grassmann.sum_apply, Grassmann.smul_apply]
      have hrw : (fun u : CompactSU N => u.1 i j * _) = _ := funext fun u =>
        congrArg (u.1 i j * ·) (hreord (stepSpinMat (e.1, false)) e.2.1 (stepSite e.2.1 e.1 e.2.2) (fun g => g.1) u)
      rw [hrw]; simpa only [↓reduceIte] using hlin true _
  have hcont_hop : ∀ T, Continuous (fun u : CompactSU N => linkHoppingG (Nf := Nf) e u κ T) := fun T => by
    have hc1 : Continuous (fun u : CompactSU N => fwdHopG (Nf := Nf) e u κ T) := by
      unfold fwdHopG; simp only [Grassmann.sum_apply, Grassmann.smul_apply]
      exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
        continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
          (continuous_const.mul (continuous_suN_entry N a b)).mul continuous_const
    have hc2 : Continuous (fun u : CompactSU N => bwdHopG (Nf := Nf) e u κ T) := by
      unfold bwdHopG; simp only [Grassmann.sum_apply, Grassmann.smul_apply]
      exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
        continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
          (continuous_const.mul (continuous_suN_entry N b a).star).mul continuous_const
    exact hc1.add hc2
  have hcont_tail : ∀ S, Continuous (fun u : CompactSU N => tail u S) := fun S => by
    have hcont_pow : ∀ m T, Continuous (fun u : CompactSU N => (linkHoppingG (Nf := Nf) e u κ ^ m) T) := fun m => by
      induction m with
      | zero => intro _; exact continuous_const
      | succ m ih =>
        intro T; simp only [pow_succ, Grassmann.mul_apply]
        exact continuous_finsetSum _ fun A _ => (continuous_const.mul (ih A)).mul (hcont_hop _)
    have hcont_exp : Continuous (fun u : CompactSU N => gExp (linkHoppingG (Nf := Nf) e u κ) S) := by
      unfold gExp; simp only [Grassmann.sum_apply, Grassmann.smul_apply]
      exact continuous_finsetSum _ fun m _ => continuous_const.mul (hcont_pow m S)
    exact (hcont_exp.sub continuous_const).sub (hcont_hop S)
  have hcont_fwd : ∀ S, Continuous (fun u : CompactSU N => bareFwdG (Nf := Nf) rp k u κ S) := fun S => by
    unfold bareFwdG; split_ifs
    · unfold fwdHopG; simp only [Grassmann.sum_apply, Grassmann.smul_apply]
      exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
        continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
          (continuous_const.mul (continuous_suN_entry N a b)).mul continuous_const
    · unfold bwdHopG; simp only [Grassmann.sum_apply, Grassmann.smul_apply]
      exact continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ => continuous_finsetSum _ fun _ _ =>
        continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
          (continuous_const.mul (continuous_suN_entry N b a).star).mul continuous_const
  have heq : ∀ S, (∫ u : CompactSU N, V u * remLoopG (Nf := Nf) rp k u κ S ∂(suNHaarMeasure N)) =
      ∫ u : CompactSU N, V u * tail u S ∂(suNHaarMeasure N) := fun S => by
    have h1_int : Integrable (fun u : CompactSU N => V u * ((1 : Grassmann (2 * nQ L Nf N)) S)) (suNHaarMeasure N) :=
      (hV_cont.mul continuous_const).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h2_int : Integrable (fun u : CompactSU N => V u * bareFwdG (Nf := Nf) rp k u κ S) (suNHaarMeasure N) :=
      (hV_cont.mul (hcont_fwd S)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h3_int : Integrable (fun u : CompactSU N => V u * tail u S) (suNHaarMeasure N) :=
      (hV_cont.mul (hcont_tail S)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h12_int : Integrable (fun u : CompactSU N =>
        V u * ((1 : Grassmann (2 * nQ L Nf N)) S) + V u * bareFwdG (Nf := Nf) rp k u κ S) (suNHaarMeasure N) :=
      h1_int.add h2_int
    have hpt : (fun u : CompactSU N => V u * remLoopG (Nf := Nf) rp k u κ S) =
        fun u => (V u * ((1 : Grassmann (2 * nQ L Nf N)) S) + V u * bareFwdG (Nf := Nf) rp k u κ S) + V u * tail u S :=
      funext fun u => by rw [hdecomp u]; change V u * (((1 : Grassmann _) S + _) + _) = _; ring
    rw [hpt, integral_add h12_int h3_int, integral_add h1_int h2_int,
      integral_mul_const, h0, zero_mul, h1 S, add_zero, zero_add]
  unfold grassmannL1Norm
  calc ∑ S : Finset (Fin (2 * nQ L Nf N)), ‖∫ u : CompactSU N, V u * remLoopG (Nf := Nf) rp k u κ S ∂(suNHaarMeasure N)‖
      = ∑ S : Finset (Fin (2 * nQ L Nf N)), ‖∫ u : CompactSU N, V u * tail u S ∂(suNHaarMeasure N)‖ :=
        Finset.sum_congr rfl fun S _ => by rw [heq S]
    _ ≤ ∑ S : Finset (Fin (2 * nQ L Nf N)), ∫ u : CompactSU N, ‖V u * tail u S‖ ∂(suNHaarMeasure N) :=
        Finset.sum_le_sum fun S _ => norm_integral_le_integral_norm _
    _ ≤ ∑ S : Finset (Fin (2 * nQ L Nf N)), ∫ u : CompactSU N, ‖tail u S‖ ∂(suNHaarMeasure N) :=
        Finset.sum_le_sum fun S _ => integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
          ((continuous_norm.comp (hcont_tail S)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (Filter.Eventually.of_forall fun u => by
            dsimp only; rw [norm_mul]
            have hV1 : ‖V u‖ ≤ 1 := by
              unfold V; split_ifs; exact norm_suN_entry_le_one N u i j; exact norm_suN_entry_le_one N u⁻¹ i j
            exact (mul_le_mul_of_nonneg_right hV1 (norm_nonneg _)).trans_eq (one_mul _))
    _ = ∫ u : CompactSU N, ∑ S : Finset (Fin (2 * nQ L Nf N)), ‖tail u S‖ ∂(suNHaarMeasure N) := by
        symm; exact integral_finsetSum _ fun S _ =>
          (continuous_norm.comp (hcont_tail S)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    _ ≤ ∫ _u : CompactSU N, 2 * (hopL1Bound N Nf κ) ^ 2 ∂(suNHaarMeasure N) :=
        integral_mono_of_nonneg (Filter.Eventually.of_forall fun u => Finset.sum_nonneg fun _ _ => norm_nonneg _) (integrable_const _)
          (Filter.Eventually.of_forall fun u =>
            (grassmannL1Norm_gExp_sub_one_sub_le (linkHoppingG_empty e u κ)
              ((grassmannL1Norm_linkHoppingG_le e u κ).trans hsmall)).trans
              (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (grassmannL1Norm_nonneg _) (grassmannL1Norm_linkHoppingG_le e u κ) 2) (by norm_num)))
    _ = 2 * (hopL1Bound N Nf κ) ^ 2 := by simp

end OrbitWeightsAndBounds

/-! ### 4. Transverse Reflection & Reality Conjugation Covariance of Hopping Terms -/

section SymmetryCovariance

private lemma spinRefl_conj_stepSpinMat (j : Fin 4) (S : Matrix (Fin 4) (Fin 4) ℂ)
    (hU : S * Sᴴ = 1) (hγ : ∀ μ : Fin 4, Sᴴ * γE μ * S = if μ = j then -γE μ else γE μ)
    (d : DirStep) :
    S * stepSpinMat d * Sᴴ = if d.1 = j then stepSpinMat (revDir d) else stepSpinMat d := by
  have hγ' : ∀ μ : Fin 4, S * γE μ * Sᴴ = if μ = j then -γE μ else γE μ := fun μ => by
    have h := congrArg (fun X => S * X * Sᴴ) (hγ μ)
    have h1 : S * (Sᴴ * γE μ * S) * Sᴴ = γE μ := by
      calc S * (Sᴴ * γE μ * S) * Sᴴ = (S * Sᴴ) * γE μ * (S * Sᴴ) := by simp only [Matrix.mul_assoc]
        _ = γE μ := by rw [hU, Matrix.one_mul, Matrix.mul_one]
    rw [h1] at h; split_ifs at h ⊢
    · rw [Matrix.mul_neg, Matrix.neg_mul] at h; exact neg_injective (by rw [neg_neg]; exact h.symm)
    · exact h.symm
  rcases d with ⟨μ, b⟩; dsimp only
  cases b <;> by_cases hμ : μ = j
  · simp [stepSpinMat, revDir, hμ, sub_mul, mul_sub, hU, hγ']
  · simp [stepSpinMat, hμ, sub_mul, mul_sub, hU, hγ']
  · simp [stepSpinMat, revDir, hμ, add_mul, mul_add, hU, hγ', sub_eq_add_neg]
  · simp [stepSpinMat, hμ, add_mul, mul_add, hU, hγ']

lemma reflGrassAut_linkHoppingG {L : Fin 4 → ℕ} {Nf N : ℕ} (j : Fin 4)
    (τ : Equiv.Perm (Fin 4)) (ph : Fin 4 → ℂ) (S : Matrix (Fin 4) (Fin 4) ℂ)
    (hU : S * Sᴴ = 1) (hS : ∀ α β, S α β = if α = τ β then ph β else 0)
    (hγ : ∀ μ : Fin 4, Sᴴ * γE μ * S = if μ = j then -γE μ else γE μ)
    (U : Config4D N L) (κ : ℝ) (e : Link4D L) :
    siteSpinAut (Nf := Nf) (N := N) (reflSitePerm j) τ ph (linkHoppingG (Nf := Nf) e (reflAxisConfig j U e) κ) =
      linkHoppingG (Nf := Nf) (reflAxisLink j e) (U (reflAxisLink j e)) κ := by
  have haux : ∀ (x' y' : Site4D L) (d : DirStep) (M_c : Matrix (Fin N) (Fin N) ℂ),
      siteSpinAut (Nf := Nf) (N := N) (reflSitePerm j) τ ph
        (∑ f : Fin Nf, ∑ α : Fin 4, ∑ β : Fin 4, ∑ a : Fin N, ∑ b : Fin N,
          (-(κ : ℂ) * stepSpinMat d α β * M_c a b) • (qBar x' f α a * qPsi y' f β b)) =
      ∑ f : Fin Nf, ∑ α : Fin 4, ∑ β : Fin 4, ∑ a : Fin N, ∑ b : Fin N,
        (-(κ : ℂ) * (S * stepSpinMat d * Sᴴ) α β * M_c a b) •
          (qBar (reflAxisSite j x') f α a * qPsi (reflAxisSite j y') f β b) := fun x' y' d M_c => by
    rw [map_sum]; refine Finset.sum_congr rfl fun f _ => ?_
    rw [hop_reord, hop_reord, map_sum]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [map_sum]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_smul]; congr 1
    exact siteSpinAut_bilinear (reflSitePerm j) τ ph S hS _ _ _ _ _ _
  rcases e with ⟨μ, ⟨x, hμ⟩⟩
  by_cases hj : μ = j
  · subst hj
    simp only [linkHoppingG, map_add, fwdHopG, bwdHopG, reflAxisConfig, ↓reduceIte]
    rw [haux, haux, spinRefl_conj_stepSpinMat μ S hU hγ (μ, false), spinRefl_conj_stepSpinMat μ S hU hγ (μ, true),
      if_pos rfl, if_pos rfl, add_comm]
    have hstep := reflAxisSite_stepSite_self μ x hμ
    have hinv : star ((U (reflAxisLink μ ⟨μ, ⟨x, hμ⟩⟩))⁻¹).1 = (U (reflAxisLink μ ⟨μ, ⟨x, hμ⟩⟩)).1 := by
      change star (star (U _).1) = _; exact star_star _
    rw [hinv, reflAxisLink_eq_self]
    simp only [revDir, Bool.not_false, Bool.not_true, hstep]; rfl
  · simp only [linkHoppingG, map_add, fwdHopG, bwdHopG, reflAxisConfig, hj, ↓reduceIte]
    rw [haux, haux, spinRefl_conj_stepSpinMat j S hU hγ (μ, false), spinRefl_conj_stepSpinMat j S hU hγ (μ, true),
      if_neg hj, if_neg hj, reflAxisLink_eq_ne hj]
    have hstep := reflAxisSite_stepSite_ne hj x hμ
    simp only [hstep]

theorem refl1GrassAut_linkHoppingG {L : Fin 4 → ℕ} {Nf N : ℕ} (U : Config4D N L) (κ : ℝ) (e : Link4D L) :
    refl1GrassAut (linkHoppingG (Nf := Nf) e (reflAxisConfig 1 U e) κ) =
      linkHoppingG (Nf := Nf) (reflAxisLink 1 e) (U (reflAxisLink 1 e)) κ :=
  reflGrassAut_linkHoppingG 1 spinSwap0123 spinRefl1Phase spinRefl1 spinRefl1_unitary.2
    spinRefl1_eq_monomial (fun μ => by split_ifs with h <;> simpa [h] using spinRefl1_conj_γE μ) U κ e

theorem refl2GrassAut_linkHoppingG {L : Fin 4 → ℕ} {Nf N : ℕ} (U : Config4D N L) (κ : ℝ) (e : Link4D L) :
    refl2GrassAut (linkHoppingG (Nf := Nf) e (reflAxisConfig 2 U e) κ) =
      linkHoppingG (Nf := Nf) (reflAxisLink 2 e) (U (reflAxisLink 2 e)) κ :=
  reflGrassAut_linkHoppingG 2 (Equiv.refl (Fin 4)) spinRefl2Phase spinRefl2 spinRefl2_unitary.2
    spinRefl2_eq_monomial (fun μ => by split_ifs with h <;> simpa [h] using spinRefl2_conj_γE μ) U κ e

lemma gConj_sum {m : ℕ} {ι : Type*} (s : Finset ι) (F : ι → Grassmann m) :
    gConj (∑ i ∈ s, F i) = ∑ i ∈ s, gConj (F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact grassmann_ext fun _ => by simp [gConj]
  | insert i s his ih => rw [Finset.sum_insert his, Finset.sum_insert his, gConj_add, ih]

private lemma conjK_gConj_hop {L : Fin 4 → ℕ} {Nf N : ℕ} (d : DirStep) (x y : Site4D L)
    (M_c : Matrix (Fin N) (Fin N) ℂ) (κ : ℝ) :
    conjKGrassAut (gConj (∑ f : Fin Nf, ∑ α : Fin 4, ∑ β : Fin 4, ∑ a : Fin N, ∑ b : Fin N,
      (-(κ : ℂ) * stepSpinMat d α β * M_c a b) • (qBar x f α a * qPsi y f β b))) =
    ∑ f : Fin Nf, ∑ α : Fin 4, ∑ β : Fin 4, ∑ a : Fin N, ∑ b : Fin N,
      (-(κ : ℂ) * stepSpinMat d α β * (M_c.map (starRingEnd ℂ)) a b) • (qBar x f α a * qPsi y f β b) := by
  have hK : spinConjK * (stepSpinMat d).map (starRingEnd ℂ) * spinConjKᴴ = stepSpinMat d := by
    rw [← spinConjK_conj_stepSpinMat d]
    calc spinConjK * (spinConjKᴴ * stepSpinMat d * spinConjK) * spinConjKᴴ
        = (spinConjK * spinConjKᴴ) * stepSpinMat d * (spinConjK * spinConjKᴴ) := by simp only [Matrix.mul_assoc]
      _ = stepSpinMat d := by rw [spinConjK_unitary.2, Matrix.one_mul, Matrix.mul_one]
  have hcg : ∀ (c : ℂ) (f : Fin Nf) (α β : Fin 4) (a b : Fin N),
      gConj (c • (qBar x f α a * qPsi y f β b)) = star c • (qBar x f α a * qPsi y f β b) := fun c f α β a b => by
    rw [gConj_smul, gConj_mul, qBar, qPsi, psiBar, psi, gConj_gen, gConj_gen]
  simp_rw [gConj_sum, hcg]; rw [map_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  have hstar : ∀ α β a b, star (-(κ : ℂ) * stepSpinMat d α β * M_c a b) =
      -(κ : ℂ) * ((stepSpinMat d).map (starRingEnd ℂ)) α β * (M_c.map (starRingEnd ℂ)) a b := fun α β a b => by
    simp [star_mul', mul_left_comm, mul_comm]
  simp_rw [hstar]; rw [hop_reord, hop_reord, map_sum]
  refine Finset.sum_congr rfl fun a _ => ?_; rw [map_sum]; refine Finset.sum_congr rfl fun b _ => ?_
  rw [map_smul]; congr 1
  rw [conjKGrassAut, siteSpinAut_bilinear (Equiv.refl _) spinSwap0123 spinConjKPhase spinConjK spinConjK_eq_monomial, hK]
  rfl

theorem conjKGrassAut_gConj_fwdHopG {L : Fin 4 → ℕ} {Nf N : ℕ} (e : Link4D L) (u : CompactSU N) (κ : ℝ) :
    conjKGrassAut (gConj (fwdHopG (Nf := Nf) e u κ)) = fwdHopG (Nf := Nf) e (suNConj u) κ :=
  conjK_gConj_hop (e.1, false) e.2.1 (stepSite e.2.1 e.1 e.2.2) u.1 κ

theorem conjKGrassAut_gConj_bwdHopG {L : Fin 4 → ℕ} {Nf N : ℕ} (e : Link4D L) (u : CompactSU N) (κ : ℝ) :
    conjKGrassAut (gConj (bwdHopG (Nf := Nf) e u κ)) = bwdHopG (Nf := Nf) e (suNConj u) κ := by
  have hst : (star u.1).map (starRingEnd ℂ) = star (suNConj u).1 := by
    ext i j; simp [suNConj, Matrix.star_apply]
  simpa only [bwdHopG, hst] using conjK_gConj_hop (e.1, true) (stepSite e.2.1 e.1 e.2.2) e.2.1 (star u.1) κ

theorem conjKGrassAut_gConj_linkHoppingG {L : Fin 4 → ℕ} {Nf N : ℕ} (e : Link4D L) (u : CompactSU N) (κ : ℝ) :
    conjKGrassAut (gConj (linkHoppingG (Nf := Nf) e u κ)) = linkHoppingG (Nf := Nf) e (suNConj u) κ := by
  rw [linkHoppingG, gConj_add, map_add, conjKGrassAut_gConj_fwdHopG, conjKGrassAut_gConj_bwdHopG]; rfl

theorem conjKGrassAut_gConj_massAll {L : Fin 4 → ℕ} {Nf N : ℕ} :
    conjKGrassAut (gConj (massAll L Nf N)) = massAll L Nf N := by
  have hcg : gConj (massAll L Nf N) = massAll L Nf N := by
    unfold massAll massOn massAt; simp_rw [gConj_sum]
    refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
      Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
    rw [gConj_mul, qBar, qPsi, psiBar, psi, gConj_gen, gConj_gen]
  rw [hcg]; exact siteSpinAut_massAll (Equiv.refl _) spinSwap0123 spinConjKPhase spinConjKPhase_unit

end SymmetryCovariance

end
end SymmetryPhysics.LatticeGauge.WilsonFermions4D
