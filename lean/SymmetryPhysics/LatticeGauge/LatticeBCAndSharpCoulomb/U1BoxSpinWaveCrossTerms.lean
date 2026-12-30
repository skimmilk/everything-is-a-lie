/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.LatticeGauge.GeneralLoopBounds.U1GeneralCoulombBound

/-!
# Momentum-Space Reflected-Image Cross-Terms & Discrete Torus Riemann–Lebesgue Decay

Provides the momentum-space analysis of the 15 nontrivial half-integer reflection cross-terms
`⟨B₀, R_g B₀⟩` (`g : Fin 4 → Bool`, `g ≠ false`) for a fixed closed current `J : ClosedCurrentZ4`
embedded in centered boxes `centeredBoxLo n` of side `N = 2n + 1`:

1. `crossIntegrand4D J g k` and `oscCrossSum n g J`: `N`-independent momentum-space cross-term
   integrand and its discrete torus sum on `T⁴(2 * (2n + 1))`.
2. `fourier_mul_star_reflect_centered`: exact identity factoring `Ĵ_t(p) * conj((R_g J_t)^∧(p))`
   into the half-torus oscillatory phase `exp(-i · 2n · ∑_{g ν} θ_ν)` times the smooth integrand.
3. `tendsto_oscCrossSum_zero`: discrete momentum-shift summation by parts (`p ↦ p + e_{ν₀}`) and
   dominated convergence on `brillouin4D` prove `oscCrossSum n g J.1 → 0` as `n → ∞`.
-/

open scoped Real BigOperators Topology
open Filter MeasureTheory

namespace SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb

open SymmetryPhysics.LatticeGauge.WegnerDuality4D
open SymmetryPhysics.LatticeGauge.Z2D4Thermo
open SymmetryPhysics.LatticeGauge.U1D4SpinWave
open SymmetryPhysics.LatticeGauge.U1Coulomb
open SymmetryPhysics.LatticeGauge.U1Deconfinement
open SymmetryPhysics.LatticeGauge.InfiniteVolumeOS
open SymmetryPhysics.LatticeGauge.GeneralLoopBounds

noncomputable section

/-- Sign-flipped momentum `k_ν ↦ (-1)^{g ν} k_ν`. -/
def flipMom (g : Fin 4 → Bool) (k : Fin 4 → ℝ) : Fin 4 → ℝ :=
  fun ν => if g ν then -k ν else k ν

/-- `N`-independent momentum-space cross-term integrand for reflected image `g : Fin 4 → Bool`. -/
def crossIntegrand4D (J : CurrentZ4) (g : Fin 4 → Bool) (k : Fin 4 → ℝ) : ℂ :=
  if lapSymbol4D k = 0 then 0 else
    (∑ μ : Fin 4, (reflectSign g (dir1 μ).1 : ℂ) *
      Complex.exp (-(Complex.I * ∑ ν : Fin 4, if g ν then ((if ν = μ then (2 : ℝ) else 1) : ℂ) * (k ν : ℂ) else 0)) *
      currentFourier J μ k * star (currentFourier J μ (flipMom g k))) / (lapSymbol4D k : ℂ)

/-- Oscillatory discrete momentum sum on `T⁴(2 * (2n + 1))` for reflected image `g`. -/
def oscCrossSum (n : ℕ) (g : Fin 4 → Bool) (J : CurrentZ4) : ℂ :=
  let N := 2 * n + 1
  haveI : NeZero (2 * N) := ⟨by omega⟩
  (1 / ((2 * N : ℂ) ^ 4)) * ∑ p : Vertex (isoL (2 * N)),
    Complex.exp (-(Complex.I * ((2 * n : ℕ) : ℂ) *
      ∑ ν : Fin 4, if g ν then ((2 * Real.pi * ((p ν).val : ℝ) / (2 * N : ℝ) : ℝ) : ℂ) else 0)) *
    crossIntegrand4D J g (fun ν => 2 * Real.pi * ((p ν).val : ℝ) / (2 * N : ℝ))

lemma lapSymbol4D_flipMom (g : Fin 4 → Bool) (k : Fin 4 → ℝ) :
    lapSymbol4D (flipMom g k) = lapSymbol4D k := by
  unfold lapSymbol4D flipMom; refine Finset.sum_congr rfl fun ν _ => ?_
  cases g ν <;> simp [neg_div, Real.sin_neg]

lemma crossIntegrand4D_periodic (J : CurrentZ4) (g : Fin 4 → Bool) (k : Fin 4 → ℝ) (m : Fin 4 → ℤ) :
    crossIntegrand4D J g (fun ν => k ν + 2 * Real.pi * (m ν : ℝ)) = crossIntegrand4D J g k := by
  unfold crossIntegrand4D; rw [lapSymbol4D_periodic]; split_ifs with h0
  · rfl
  · congr 1; refine Finset.sum_congr rfl fun μ _ => ?_
    rw [currentFourier_periodic]
    have hFlip : flipMom g (fun ν => k ν + 2 * Real.pi * (m ν : ℝ)) =
        fun ν => flipMom g k ν + 2 * Real.pi * ((if g ν then -m ν else m ν : ℤ) : ℝ) := funext fun ν => by
      dsimp only [flipMom]; cases g ν; (simp); (simp; ring)
    rw [hFlip, currentFourier_periodic]; congr 2; congr 1
    have hExpEq : -(Complex.I * ∑ ν : Fin 4, if g ν then ((if ν = μ then (2 : ℝ) else 1) : ℂ) *
        ((k ν + 2 * Real.pi * (m ν : ℝ) : ℝ) : ℂ) else 0) =
        -(Complex.I * ∑ ν : Fin 4, if g ν then ((if ν = μ then (2 : ℝ) else 1) : ℂ) * (k ν : ℂ) else 0) +
        ((-(∑ ν : Fin 4, if g ν then (if ν = μ then (2 : ℤ) else 1) * m ν else 0) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ν _ => ?_
      cases g ν; (simp); by_cases hνμ : ν = μ <;> simp [hνμ] <;> ring
    rw [hExpEq, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

lemma norm_crossIntegrand4D_le (J : ClosedCurrentZ4) (g : Fin 4 → Bool) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : Fin 4 → ℝ, (∀ ν, |k ν| ≤ Real.pi) → ‖crossIntegrand4D J.1 g k‖ ≤ C := by
  obtain ⟨C, hC0, hUb⟩ := coulombIntegrand4D_le_const J
  refine ⟨C, hC0, fun k hk => ?_⟩
  unfold crossIntegrand4D; split_ifs with h0
  · simp [hC0]
  · have hLapPos : 0 < lapSymbol4D k := lt_of_le_of_ne (lapSymbol4D_nonneg k) (Ne.symm h0)
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hLapPos.le, div_le_iff₀ hLapPos]
    have hTerm : ∀ μ : Fin 4,
        ‖(reflectSign g (dir1 μ).1 : ℂ) *
          Complex.exp (-(Complex.I * ∑ ν : Fin 4, if g ν then ((if ν = μ then (2 : ℝ) else 1) : ℂ) * (k ν : ℂ) else 0)) *
          currentFourier J.1 μ k * star (currentFourier J.1 μ (flipMom g k))‖ ≤
        (1 / 2 : ℝ) * (‖currentFourier J.1 μ k‖ ^ 2 + ‖currentFourier J.1 μ (flipMom g k)‖ ^ 2) := fun μ => by
      have hSign : ‖(reflectSign g (dir1 μ).1 : ℂ)‖ = 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs]; unfold reflectSign; simp
      have hExp : ‖Complex.exp (-(Complex.I * ∑ ν : Fin 4, if g ν then ((if ν = μ then (2 : ℝ) else 1) : ℂ) * (k ν : ℂ) else 0))‖ = 1 := by
        rw [show -(Complex.I * ∑ ν : Fin 4, if g ν then ((if ν = μ then (2 : ℝ) else 1) : ℂ) * (k ν : ℂ) else 0) =
          ((-(∑ ν : Fin 4, if g ν then (if ν = μ then (2 : ℝ) else 1) * k ν else 0) : ℝ) : ℂ) * Complex.I by
            push_cast; simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
            refine Finset.sum_congr rfl fun ν _ => ?_
            cases g ν; (simp); by_cases hνμ : ν = μ <;> simp [hνμ] <;> ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, norm_mul, hSign, hExp, one_mul, one_mul, norm_star]
      nlinarith [sq_nonneg (‖currentFourier J.1 μ k‖ - ‖currentFourier J.1 μ (flipMom g k)‖)]
    have hSum : ‖∑ μ : Fin 4, _‖ ≤ (1 / 2 : ℝ) * ((∑ μ : Fin 4, ‖currentFourier J.1 μ k‖ ^ 2) +
        ∑ μ : Fin 4, ‖currentFourier J.1 μ (flipMom g k)‖ ^ 2) :=
      (norm_sum_le _ _).trans ((Finset.sum_le_sum fun μ _ => hTerm μ).trans_eq (by rw [← Finset.mul_sum, Finset.sum_add_distrib]))
    have hUb1 := hUb k hk
    have hUb2 := hUb (flipMom g k) fun ν => by dsimp only [flipMom]; cases g ν <;> simp [hk ν]
    unfold coulombIntegrand4D at hUb1 hUb2
    rw [if_neg h0, div_le_iff₀ hLapPos] at hUb1
    rw [lapSymbol4D_flipMom, if_neg h0, div_le_iff₀ hLapPos] at hUb2
    linarith

private lemma continuous_crossIntegrandNum (J : CurrentZ4) (g : Fin 4 → Bool) :
    Continuous fun k : Fin 4 → ℝ => ∑ μ : Fin 4, (reflectSign g (dir1 μ).1 : ℂ) *
      Complex.exp (-(Complex.I * ∑ ν : Fin 4, if g ν then ((if ν = μ then (2 : ℝ) else 1) : ℂ) * (k ν : ℂ) else 0)) *
      currentFourier J μ k * star (currentFourier J μ (flipMom g k)) := by
  have hContFlip : Continuous (flipMom g) := continuous_pi fun ν => by
    dsimp only [flipMom]; cases g ν; exact continuous_apply ν; exact (continuous_apply ν).neg
  refine continuous_finsetSum _ fun μ _ =>
    (((continuous_const.mul (Complex.continuous_exp.comp ((continuous_const.mul
      (continuous_finsetSum _ fun ν _ => by
        cases g ν
        · exact continuous_const
        · exact continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply ν)))).neg))).mul
      (continuous_currentFourier J μ)).mul
      (continuous_star.comp ((continuous_currentFourier J μ).comp hContFlip)))

lemma measurable_crossIntegrand4D (J : CurrentZ4) (g : Fin 4 → Bool) :
    Measurable (crossIntegrand4D J g) := by
  unfold crossIntegrand4D
  exact Measurable.ite (measurableSet_eq_fun continuous_lapSymbol4D.measurable measurable_const) measurable_const
    ((continuous_crossIntegrandNum J g).measurable.div (Complex.continuous_ofReal.comp continuous_lapSymbol4D).measurable)

lemma continuousAt_crossIntegrand4D (J : CurrentZ4) (g : Fin 4 → Bool) {k : Fin 4 → ℝ}
    (hk : 0 < lapSymbol4D k) : ContinuousAt (crossIntegrand4D J g) k := by
  have hOpen : IsOpen {x : Fin 4 → ℝ | 0 < lapSymbol4D x} := isOpen_lt continuous_const continuous_lapSymbol4D
  have hDiv := (continuous_crossIntegrandNum J g).continuousAt.div
    (Complex.continuous_ofReal.comp continuous_lapSymbol4D).continuousAt (Complex.ofReal_ne_zero.mpr hk.ne')
  refine hDiv.congr (Filter.eventually_of_mem (hOpen.mem_nhds hk) fun x hx => ?_)
  unfold crossIntegrand4D; rw [if_neg (ne_of_gt hx)]; rfl

/-- Exact Fourier-coefficient formula for `Jt` and `reflectCochain N g Jt` on centered boxes
`lo = centeredBoxLo n`, `N = 2 * n + 1`. -/
theorem fourier_mul_star_reflect_centered (n : ℕ)
    {J : ClosedCurrentZ4} (hIn : CurrentInBoxU1 (centeredBoxLo n) (isoL (2 * n + 1)) J.1)
    (g : Fin 4 → Bool) (μ : Fin 4) (p : Vertex (isoL (2 * (2 * n + 1)))) :
    have : NeZero (2 * (2 * n + 1)) := ⟨by omega⟩
    let N := 2 * n + 1
    let Jt := torusCurrentOfBox N (restrictCurrentToBox (centeredBoxLo n) (isoL N) J.1)
    let k : Fin 4 → ℝ := fun ν => 2 * Real.pi * ((p ν).val : ℝ) / (2 * N : ℝ)
    fourierCoeff1 (2 * N) Jt μ p * star (fourierCoeff1 (2 * N) (reflectCochain N g Jt) μ p) =
      Complex.exp (-(Complex.I * ((2 * n : ℕ) : ℂ) * ∑ ν : Fin 4, if g ν then (k ν : ℂ) else 0)) *
      ((reflectSign g (dir1 μ).1 : ℂ) *
        Complex.exp (-(Complex.I * ∑ ν : Fin 4, if g ν then ((if ν = μ then (2 : ℝ) else 1) : ℂ) * (k ν : ℂ) else 0)) *
        currentFourier J.1 μ k * star (currentFourier J.1 μ (flipMom g k))) := by
  have : NeZero (2 * (2 * n + 1)) := ⟨by omega⟩
  dsimp only
  let N := 2 * n + 1
  let Jt := torusCurrentOfBox N (restrictCurrentToBox (centeredBoxLo n) (isoL N) J.1)
  let k : Fin 4 → ℝ := fun ν => 2 * Real.pi * ((p ν).val : ℝ) / (2 * N : ℝ)
  change fourierCoeff1 (2 * N) Jt μ p * star (fourierCoeff1 (2 * N) (reflectCochain N g Jt) μ p) =
    Complex.exp (-(Complex.I * ((2 * n : ℕ) : ℂ) * ∑ ν : Fin 4, if g ν then (k ν : ℂ) else 0)) *
    ((reflectSign g (dir1 μ).1 : ℂ) *
      Complex.exp (-(Complex.I * ∑ ν : Fin 4, if g ν then ((if ν = μ then (2 : ℝ) else 1) : ℂ) * (k ν : ℂ) else 0)) *
      currentFourier J.1 μ k * star (currentFourier J.1 μ (flipMom g k)))
  have hCexpZMod : ∀ (ν : Fin 4) (m : ℤ),
      Complex.exp (-(Complex.I * ((m : ZMod (2 * N)).val : ℂ) * (k ν : ℂ))) =
      Complex.exp (-(Complex.I * (m : ℂ) * (k ν : ℂ))) := fun ν m => by
    have hDvd : ((2 * N : ℕ) : ℤ) ∣ (((m : ZMod (2 * N)).val : ℤ) - m) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp
    rcases hDvd with ⟨q, hq⟩
    have hVal : (((m : ZMod (2 * N)).val : ℂ)) = (m : ℂ) + (2 * (N : ℂ)) * (q : ℂ) := by
      have hInt : ((m : ZMod (2 * N)).val : ℤ) = m + ((2 * N : ℕ) : ℤ) * q := by omega
      have hC : (((m : ZMod (2 * N)).val : ℤ) : ℂ) = ((m + ((2 * N : ℕ) : ℤ) * q : ℤ) : ℂ) := congrArg Int.cast hInt
      push_cast at hC; exact hC
    have hDiff : -(Complex.I * ((m : ZMod (2 * N)).val : ℂ) * (k ν : ℂ)) =
        -(Complex.I * (m : ℂ) * (k ν : ℂ)) + ((-(q * ((p ν).val : ℤ)) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      rw [hVal]; dsimp only [k]; push_cast
      have hNe : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hNe]; ring
    rw [hDiff, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  let S_box : Finset (Vertex (isoL (2 * N))) :=
    Finset.univ.filter fun y => (∀ ν : Fin 4, (y ν).val < N) ∧ (y μ).val + 1 < N
  let embV : Vertex (isoL (2 * N)) → LinkZ4 := fun y => (μ, fun ν => -(n : ℤ) + ((y ν).val : ℤ))
  have hSubImg : J.1.support.filter (fun e : LinkZ4 => e.1 = μ) ⊆ S_box.image embV := fun e he => by
    rcases Finset.mem_filter.mp he with ⟨heSupp, heDir⟩
    have hBox := hIn e heSupp; rcases e with ⟨d, x⟩; dsimp only at heDir; subst heDir
    let y : Vertex (isoL (2 * N)) := fun ν => (((x ν + (n : ℤ)).toNat : ℕ) : ZMod (2 * N))
    have hyVal : ∀ ν : Fin 4, (y ν).val = (x ν + (n : ℤ)).toNat := fun ν =>
      ZMod.val_natCast_of_lt (by have hν := hBox ν; simp only [centeredBoxLo, isoL, N] at hν ⊢; split_ifs at hν <;> omega)
    refine Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      fun ν => by rw [hyVal ν]; have hν := hBox ν; simp only [centeredBoxLo, isoL, N] at hν ⊢; split_ifs at hν <;> omega,
      by rw [hyVal d]; have hd := hBox d; simp only [centeredBoxLo, isoL, N] at hd ⊢; simp at hd; omega⟩,
      Prod.ext rfl (funext fun ν => by dsimp only [embV]; rw [hyVal ν]; have hν := hBox ν; simp only [centeredBoxLo, isoL] at hν; omega)⟩
  have hEmbInj : Set.InjOn embV S_box := fun y₁ _ y₂ _ hEq => funext fun ν => by
    have hν := congrFun (congrArg Prod.snd hEq) ν; dsimp only [embV] at hν; exact ZMod.val_injective (2 * N) (by omega)
  have hJtVal : ∀ y ∈ S_box, Jt (edgeCell (isoL (2 * N)) μ y) = (J.1 (embV y) : ℝ) := fun y hy => by
    rcases Finset.mem_filter.mp hy with ⟨_, hyLt, hyμ⟩
    unfold Jt torusCurrentOfBox torusCurrentOfBoxR edgeCell
    rw [dif_pos ⟨hyLt, fun ρ hρ => by rw [show ρ = μ by simpa [dir1] using hρ]; exact hyμ⟩]
    simp only [restrictCurrentToBox, embedBoxCell1, embV, centeredBoxLo]
    congr 2; exact Prod.ext (dir1Equiv.symm_apply_apply μ) rfl
  have hJtOut : ∀ y : Vertex (isoL (2 * N)), y ∉ S_box → Jt (edgeCell (isoL (2 * N)) μ y) = 0 := fun y hy => by
    unfold Jt torusCurrentOfBox torusCurrentOfBoxR
    exact dif_neg fun h => hy (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h.1, h.2 μ (by simp [edgeCell, dir1])⟩)
  have hStarChar : ∀ y : Vertex (isoL (2 * N)),
      star (torusChar (2 * N) p y) = Complex.exp (-(Complex.I * ∑ ν : Fin 4, ((y ν).val : ℂ) * (k ν : ℂ))) := fun y => by
    unfold torusChar; rw [Complex.star_def, ← Complex.exp_conj]; congr 1
    simp only [map_div₀, map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, map_natCast, map_sum, k]
    push_cast; simp_rw [Finset.mul_sum, Finset.sum_div, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun ν _ => by ring
  have hF1 : fourierCoeff1 (2 * N) Jt μ p =
      Complex.exp (-(Complex.I * (n : ℂ) * ∑ ν : Fin 4, (k ν : ℂ))) * currentFourier J.1 μ k := by
    unfold fourierCoeff1 currentFourier
    rw [← Finset.sum_subset (Finset.subset_univ S_box) (fun y _ hy => by rw [hJtOut y hy]; simp),
      Finset.sum_subset hSubImg (fun e heImg hNot => by
        rcases Finset.mem_image.mp heImg with ⟨y, _, rfl⟩
        have h0 : J.1 (embV y) = 0 := by by_contra hne; exact hNot (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, rfl⟩)
        simp [h0]), Finset.sum_image hEmbInj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [hJtVal y hy, Complex.ofReal_intCast, hStarChar y]
    have hExp : Complex.exp (-(Complex.I * ∑ ν : Fin 4, ((y ν).val : ℂ) * (k ν : ℂ))) =
        Complex.exp (-(Complex.I * (n : ℂ) * ∑ ν : Fin 4, (k ν : ℂ))) *
        Complex.exp (-(Complex.I * ∑ ν : Fin 4, ((embV y).2 ν : ℂ) * (k ν : ℂ))) := by
      rw [← Complex.exp_add]; congr 1; dsimp only [embV]; push_cast
      simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun ν _ => by ring
    rw [hExp]; ring
  have hF2 : fourierCoeff1 (2 * N) (reflectCochain N g Jt) μ p =
      (reflectSign g (dir1 μ).1 : ℂ) *
      Complex.exp (Complex.I * ∑ ν : Fin 4, if g ν then ((n : ℂ) + ((if ν = μ then (2 : ℝ) else 1) : ℂ)) * (k ν : ℂ)
        else -((n : ℂ) * (k ν : ℂ))) *
      currentFourier J.1 μ (flipMom g k) := by
    let invY : Vertex (isoL (2 * N)) ≃ Vertex (isoL (2 * N)) :=
      { toFun := fun x => (reflectCell N g (edgeCell (isoL (2 * N)) μ x)).2
        invFun := fun y => (reflectCell N g (edgeCell (isoL (2 * N)) μ y)).2
        left_inv := fun x => congrArg Prod.snd (reflectCell_invol N g (edgeCell (isoL (2 * N)) μ x))
        right_inv := fun y => congrArg Prod.snd (reflectCell_invol N g (edgeCell (isoL (2 * N)) μ y)) }
    unfold fourierCoeff1
    rw [Fintype.sum_equiv invY _ (fun y =>
        ((reflectSign g (dir1 μ).1 * Jt (edgeCell (isoL (2 * N)) μ y) : ℝ) : ℂ) *
          star (torusChar (2 * N) p (invY.symm y))) fun x => by
      dsimp only [reflectCochain, invY, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
      have h2 := congrArg Prod.snd (reflectCell_invol N g (edgeCell (isoL (2 * N)) μ x))
      change ((reflectSign g (dir1 μ).1 * Jt (reflectCell N g (edgeCell (isoL (2 * N)) μ x)) : ℝ) : ℂ) *
          star (torusChar (2 * N) p x) =
        ((reflectSign g (dir1 μ).1 * Jt (reflectCell N g (edgeCell (isoL (2 * N)) μ x)) : ℝ) : ℂ) *
          star (torusChar (2 * N) p (reflectCell N g (reflectCell N g (edgeCell (isoL (2 * N)) μ x))).2)
      rw [h2]; rfl]
    rw [← Finset.sum_subset (Finset.subset_univ S_box) (fun y _ hy => by rw [hJtOut y hy]; simp)]
    unfold currentFourier
    rw [Finset.sum_subset hSubImg (fun e heImg hNot => by
          rcases Finset.mem_image.mp heImg with ⟨y, _, rfl⟩
          have h0 : J.1 (embV y) = 0 := by by_contra hne; exact hNot (Finset.mem_filter.mpr ⟨Finsupp.mem_support_iff.mpr hne, rfl⟩)
          simp [h0]), Finset.sum_image hEmbInj, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y hy => ?_
    rw [hJtVal y hy, Complex.ofReal_mul, Complex.ofReal_intCast, hStarChar (invY.symm y)]
    have hExpY : Complex.exp (-(Complex.I * ∑ ν : Fin 4, (((invY.symm y) ν).val : ℂ) * (k ν : ℂ))) =
        Complex.exp (Complex.I * ∑ ν : Fin 4, if g ν then ((n : ℂ) + ((if ν = μ then (2 : ℝ) else 1) : ℂ)) * (k ν : ℂ)
          else -((n : ℂ) * (k ν : ℂ))) *
        Complex.exp (-(Complex.I * ∑ ν : Fin 4, ((embV y).2 ν : ℂ) * (flipMom g k ν : ℂ))) := by
      have hProdL : Complex.exp (-(Complex.I * ∑ ν : Fin 4, (((invY.symm y) ν).val : ℂ) * (k ν : ℂ))) =
          ∏ ν : Fin 4, Complex.exp (-(Complex.I * (((invY.symm y) ν).val : ℂ) * (k ν : ℂ))) := by
        rw [← Complex.exp_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        congr 1; exact Finset.sum_congr rfl fun ν _ => by ring
      have hProdR : Complex.exp (Complex.I * ∑ ν : Fin 4, if g ν then ((n : ℂ) + ((if ν = μ then (2 : ℝ) else 1) : ℂ)) * (k ν : ℂ)
            else -((n : ℂ) * (k ν : ℂ))) *
          Complex.exp (-(Complex.I * ∑ ν : Fin 4, ((embV y).2 ν : ℂ) * (flipMom g k ν : ℂ))) =
          ∏ ν : Fin 4, Complex.exp (if g ν then Complex.I * (((y ν).val : ℂ) + ((if ν = μ then (2 : ℝ) else 1) : ℂ)) * (k ν : ℂ)
            else -(Complex.I * ((y ν).val : ℂ) * (k ν : ℂ))) := by
        rw [← Complex.exp_add, ← Complex.exp_sum]; congr 1
        simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ν _ => ?_
        dsimp only [embV, flipMom]; cases g ν <;> by_cases hνμ : ν = μ <;> simp [hνμ] <;> ring
      rw [hProdL, hProdR]; refine Finset.prod_congr rfl fun ν _ => ?_
      have hInvY : invY.symm y ν = if g ν then (if ν ∈ (dir1 μ).1 then -(y ν) - 2 else -(y ν) - 1) else y ν := rfl
      rw [hInvY]; cases hgν : g ν
      · simp
      · simp only [↓reduceIte]
        have hMemDir : (ν ∈ (dir1 μ).1) ↔ ν = μ := by simp [dir1]
        by_cases hνμ : ν = μ
        · rw [if_pos (hMemDir.mpr hνμ), if_pos hνμ]
          have hCast : -(y ν) - 2 = (((-((y ν).val : ℤ) - 2 : ℤ) : ZMod (2 * N))) := by push_cast; simp
          rw [hCast, hCexpZMod ν (-((y ν).val : ℤ) - 2)]; congr 1; push_cast; ring
        · rw [if_neg (mt hMemDir.mp hνμ), if_neg hνμ]
          have hCast : -(y ν) - 1 = (((-((y ν).val : ℤ) - 1 : ℤ) : ZMod (2 * N))) := by push_cast; simp
          rw [hCast, hCexpZMod ν (-((y ν).val : ℤ) - 1)]; congr 1; push_cast; ring
    rw [hExpY]; ring
  rw [hF1, hF2, star_mul, star_mul, Complex.star_def, Complex.conj_ofReal, ← Complex.exp_conj]
  have hConj : (starRingEnd ℂ) (Complex.I * ∑ ν : Fin 4, if g ν then ((n : ℂ) + ((if ν = μ then (2 : ℝ) else 1) : ℂ)) * (k ν : ℂ)
      else -((n : ℂ) * (k ν : ℂ))) =
      -(Complex.I * ∑ ν : Fin 4, if g ν then ((n : ℂ) + ((if ν = μ then (2 : ℝ) else 1) : ℂ)) * (k ν : ℂ)
        else -((n : ℂ) * (k ν : ℂ))) := by
    rw [map_mul, Complex.conj_I, map_sum, neg_mul]; congr 2
    refine Finset.sum_congr rfl fun ν _ => ?_
    cases g ν; (simp); by_cases hνμ : ν = μ <;> simp [hνμ, map_ofNat]
  rw [hConj]
  have hComb : Complex.exp (-(Complex.I * (n : ℂ) * ∑ ν : Fin 4, (k ν : ℂ))) *
      Complex.exp (-(Complex.I * ∑ ν : Fin 4, if g ν then ((n : ℂ) + ((if ν = μ then (2 : ℝ) else 1) : ℂ)) * (k ν : ℂ)
        else -((n : ℂ) * (k ν : ℂ)))) =
      Complex.exp (-(Complex.I * ((2 * n : ℕ) : ℂ) * ∑ ν : Fin 4, if g ν then (k ν : ℂ) else 0)) *
      Complex.exp (-(Complex.I * ∑ ν : Fin 4, if g ν then ((if ν = μ then (2 : ℝ) else 1) : ℂ) * (k ν : ℂ) else 0)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]; congr 1
    push_cast; simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ν _ => ?_
    cases g ν; (simp; ring); by_cases hνμ : ν = μ <;> simp [hνμ] <;> ring
  rw [← Complex.star_def]
  linear_combination ((reflectSign g (dir1 μ).1 : ℂ) * currentFourier J.1 μ k * star (currentFourier J.1 μ (flipMom g k))) * hComb

/-- **Torus Riemann–Lebesgue Decay of Reflected Image Cross-Terms:**
For every `J : ClosedCurrentZ4` and every nontrivial reflection `g ≠ (fun _ => false)`,
`oscCrossSum n g J.1 → 0` as `n → ∞`. -/
theorem tendsto_oscCrossSum_zero (J : ClosedCurrentZ4) {g : Fin 4 → Bool}
    (hg : g ≠ fun _ => false) :
    Tendsto (fun n : ℕ => oscCrossSum n g J.1) atTop (𝓝 0) := by
  obtain ⟨ν₀, hν₀⟩ : ∃ ν₀ : Fin 4, g ν₀ = true := by
    by_contra h; push Not at h; exact hg (funext fun ν => Bool.eq_false_iff.mpr (h ν))
  obtain ⟨C, hC0, hUb⟩ := norm_crossIntegrand4D_le J g
  let hStep : ℕ → ℝ := fun n => Real.pi / ((2 * n + 1 : ℕ) : ℝ)
  let shiftVec (n : ℕ) : Fin 4 → ℝ := fun ν => if ν = ν₀ then hStep n else 0
  let diffFn : ℕ → (Fin 4 → ℝ) → ℝ := fun n k =>
    ‖crossIntegrand4D J.1 g (fun ν => (⌊k ν / hStep n⌋ : ℝ) * hStep n + shiftVec n ν) -
      crossIntegrand4D J.1 g (fun ν => (⌊k ν / hStep n⌋ : ℝ) * hStep n)‖
  have hIntLim : Tendsto (fun n : ℕ => (1 / (2 * Real.pi) ^ 4) * ∫ k in brillouin4D, diffFn n k) atTop (𝓝 0) := by
    have hMeasFloor : Measurable (Int.floor : ℝ → ℤ) :=
      measurable_to_countable fun y : ℝ => by
        rw [show (Int.floor : ℝ → ℤ) ⁻¹' {⌊y⌋} = Set.Ico (⌊y⌋ : ℝ) ((⌊y⌋ : ℝ) + 1) by ext x; simp]
        exact measurableSet_Ico
    have hLim0 : Tendsto (fun n : ℕ => ∫ k in brillouin4D, diffFn n k) atTop (𝓝 (∫ _k in brillouin4D, (0 : ℝ))) := by
      refine tendsto_integral_of_dominated_convergence (fun _ => 2 * C) ?_ ?_ ?_ ?_
      · intro n
        have hM1 : Measurable (fun k : Fin 4 → ℝ => fun ν => (⌊k ν / hStep n⌋ : ℝ) * hStep n) :=
          measurable_pi_lambda _ fun ν =>
            (measurable_from_top.comp (hMeasFloor.comp ((measurable_pi_apply ν).div_const _))).mul_const _
        have hM2 : Measurable (fun k : Fin 4 → ℝ => fun ν => (⌊k ν / hStep n⌋ : ℝ) * hStep n + shiftVec n ν) :=
          measurable_pi_lambda _ fun ν => ((measurable_pi_apply ν).comp hM1).add measurable_const
        exact (((measurable_crossIntegrand4D J.1 g).comp hM2).sub ((measurable_crossIntegrand4D J.1 g).comp hM1)).norm.aestronglyMeasurable
      · exact integrableOn_const volume_brillouin4D_lt_top.ne
      · intro n
        filter_upwards [ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)] with k hk
        rw [Real.norm_of_nonneg (norm_nonneg _)]
        have hNPos : (0 : ℝ) < ((2 * n + 1 : ℕ) : ℝ) := by positivity
        have hhPos : 0 < hStep n := div_pos Real.pi_pos hNPos
        have hEqPi : (2 * (n : ℝ) + 1) * hStep n = Real.pi := by
          dsimp only [hStep]; have : ((2 * n + 1 : ℕ) : ℝ) = 2 * (n : ℝ) + 1 := by push_cast; ring
          rw [this]; field_simp [show (2 * (n : ℝ) + 1) ≠ 0 by positivity]
        have hB1 : ∀ ν, |(⌊k ν / hStep n⌋ : ℝ) * hStep n| ≤ Real.pi := fun ν => by
          have hν := hk ν (Set.mem_univ ν); simp only [Set.mem_Ico] at hν
          have h1 : -(2 * (n : ℝ) + 1) ≤ (⌊k ν / hStep n⌋ : ℝ) := by
            have h1Z : -((2 * n + 1 : ℕ) : ℤ) ≤ ⌊k ν / hStep n⌋ := Int.le_floor.mpr (by
              rw [le_div_iff₀ hhPos]; push_cast; nlinarith [hν.1, hEqPi])
            exact_mod_cast h1Z
          have h2 : (⌊k ν / hStep n⌋ : ℝ) * hStep n ≤ k ν := (le_div_iff₀ hhPos).mp (Int.floor_le _)
          rw [abs_le]; exact ⟨by nlinarith [h1, hEqPi], by linarith [hν.2]⟩
        have hB2 : ‖crossIntegrand4D J.1 g (fun ν => (⌊k ν / hStep n⌋ : ℝ) * hStep n + shiftVec n ν)‖ ≤ C := by
          have hν₀Le : (⌊k ν₀ / hStep n⌋ : ℝ) * hStep n + hStep n ≤ Real.pi := by
            have hν := hk ν₀ (Set.mem_univ ν₀); simp only [Set.mem_Ico] at hν
            have h1Z : ⌊k ν₀ / hStep n⌋ ≤ ((2 * n + 1 : ℕ) : ℤ) - 1 := by
              have hlt : ⌊k ν₀ / hStep n⌋ < ((2 * n + 1 : ℕ) : ℤ) := Int.floor_lt.mpr (by
                rw [div_lt_iff₀ hhPos]; push_cast; nlinarith [hν.2, hEqPi])
              omega
            have h1R : (⌊k ν₀ / hStep n⌋ : ℝ) ≤ (2 * (n : ℝ) + 1) - 1 := by exact_mod_cast h1Z
            nlinarith [h1R, hEqPi]
          refine hUb _ fun ν => ?_; dsimp only [shiftVec]; by_cases hν : ν = ν₀
          · subst hν; rw [if_pos rfl, abs_le]; exact ⟨by linarith [(abs_le.mp (hB1 ν)).1, hhPos], hν₀Le⟩
          · rw [if_neg hν, add_zero]; exact hB1 ν
        exact (norm_sub_le _ _).trans (by linarith [hUb _ hB1, hB2])
      · let badSet : Set (Fin 4 → ℝ) := ({0} : Set (Fin 4 → ℝ)) ∪ ⋃ ν : Fin 4, {k : Fin 4 → ℝ | k ν = -Real.pi}
        have hNull : volume badSet = 0 := by
          refine measure_union_null (by simp) (measure_iUnion_null fun ν => ?_)
          have hSub : {k : Fin 4 → ℝ | k ν = -Real.pi} ⊆ Set.univ.pi fun ρ => if ρ = ν then {-Real.pi} else Set.univ :=
            fun k hk ρ _ => by dsimp only; split_ifs with h; (subst h; exact hk); trivial
          refine measure_mono_null hSub ?_; rw [MeasureTheory.volume_pi_pi]
          exact Finset.prod_eq_zero (Finset.mem_univ ν) (by simp)
        have hAE : ∀ᵐ k ∂(volume.restrict brillouin4D), k ∈ brillouin4D ∧ k ∉ badSet :=
          (ae_restrict_mem (MeasurableSet.univ_pi fun _ => measurableSet_Ico)).and
            (ae_restrict_of_ae (compl_mem_ae_iff.mpr hNull))
        filter_upwards [hAE] with k ⟨hkB, hkGood⟩
        simp only [badSet, Set.mem_union, Set.mem_singleton_iff, Set.mem_iUnion, Set.mem_ofPred_eq, not_or, not_exists] at hkGood
        have hLapPos : 0 < lapSymbol4D k := by
          obtain ⟨ν, hν⟩ : ∃ ν : Fin 4, k ν ≠ 0 := by by_contra h; push Not at h; exact hkGood.1 (funext h)
          have hI := hkB ν (Set.mem_univ ν); simp only [Set.mem_Ico] at hI
          have hNePi : k ν ≠ -Real.pi := hkGood.2 ν
          have hSinNe : Real.sin (k ν / 2) ≠ 0 := by
            rcases lt_or_gt_of_ne hν with hNeg | hPos
            · have h1 := Real.sin_pos_of_pos_of_lt_pi (show 0 < -(k ν / 2) by linarith) (by linarith [hI.1, Real.pi_pos])
              rw [Real.sin_neg] at h1; linarith
            · exact (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [hI.2, Real.pi_pos])).ne'
          exact lt_of_lt_of_le (by positivity : 0 < 4 * (Real.sin (k ν / 2)) ^ 2)
            (Finset.single_le_sum (f := fun ρ : Fin 4 => 4 * (Real.sin (k ρ / 2)) ^ 2) (fun _ _ => by positivity) (Finset.mem_univ ν))
        have hh0 : Tendsto hStep atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp (tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩))
        have hPt1 : Tendsto (fun n : ℕ => fun ν => (⌊k ν / hStep n⌋ : ℝ) * hStep n) atTop (𝓝 k) := by
          refine tendsto_pi_nhds.mpr fun ν => ?_
          refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using tendsto_const_nhds.sub hh0) tendsto_const_nhds ?_ ?_
          · exact Eventually.of_forall fun n => by
              have hhPos : 0 < hStep n := div_pos Real.pi_pos (by positivity)
              have := (div_lt_iff₀ hhPos).mp (Int.lt_floor_add_one (k ν / hStep n)); linarith
          · exact Eventually.of_forall fun n => by
              have hhPos : 0 < hStep n := div_pos Real.pi_pos (by positivity)
              exact (le_div_iff₀ hhPos).mp (Int.floor_le _)
        have hPt2 : Tendsto (fun n : ℕ => fun ν => (⌊k ν / hStep n⌋ : ℝ) * hStep n + shiftVec n ν) atTop (𝓝 k) := by
          refine tendsto_pi_nhds.mpr fun ν => ?_
          have h1 := (tendsto_pi_nhds.mp hPt1) ν
          have h2 : Tendsto (fun n => shiftVec n ν) atTop (𝓝 0) := by
            dsimp only [shiftVec]; by_cases hν : ν = ν₀; (simp [hν, hh0]); simp [hν]
          simpa using h1.add h2
        have hCont := continuousAt_crossIntegrand4D J.1 g hLapPos
        simpa [diffFn, sub_self] using ((hCont.tendsto.comp hPt2).sub (hCont.tendsto.comp hPt1)).norm
    simpa only [integral_zero, mul_zero] using hLim0.const_mul (1 / (2 * Real.pi) ^ 4)
  refine squeeze_zero_norm' ?_ hIntLim
  filter_upwards [eventually_ge_atTop 1] with n hn
  set N := 2 * n + 1
  have : NeZero (2 * N) := ⟨by omega⟩
  have hNPos : (0 : ℝ) < (N : ℝ) := by positivity
  have hhPos : 0 < hStep n := div_pos Real.pi_pos hNPos
  let θ : Vertex (isoL (2 * N)) → Fin 4 → ℝ := fun p ν => 2 * Real.pi * ((p ν).val : ℝ) / (2 * N : ℝ)
  let ψ : Vertex (isoL (2 * N)) → ℂ := fun p =>
    Complex.exp (-(Complex.I * ((2 * n : ℕ) : ℂ) * ∑ ν : Fin 4, if g ν then (θ p ν : ℂ) else 0))
  let ω : ℂ := Complex.exp (-(Complex.I * ((2 * n : ℕ) : ℂ) * ((Real.pi / (N : ℝ) : ℝ) : ℂ)))
  have hStepShift : ∀ p : Vertex (isoL (2 * N)), ψ (p + stepVec (isoL (2 * N)) ν₀) = ω * ψ p := fun p => by
    have hValStep : ∀ ν : Fin 4, ν ≠ ν₀ → (p + stepVec (isoL (2 * N)) ν₀) ν = p ν := fun ν hν => by simp [stepVec, hν]
    have hSumDiff : (∑ ν : Fin 4, if g ν then (θ (p + stepVec (isoL (2 * N)) ν₀) ν : ℂ) else 0) -
        (∑ ν : Fin 4, if g ν then (θ p ν : ℂ) else 0) =
        (θ (p + stepVec (isoL (2 * N)) ν₀) ν₀ : ℂ) - (θ p ν₀ : ℂ) := by
      rw [← Finset.sum_sub_distrib, Finset.sum_eq_single ν₀]
      · simp [hν₀]
      · intro ν _ hν; simp only [θ, hValStep ν hν, sub_self]
      · intro h; exact absurd (Finset.mem_univ ν₀) h
    have hAdd1 : ((p + stepVec (isoL (2 * N)) ν₀) ν₀ : ZMod (2 * N)) = p ν₀ + 1 := by simp [stepVec]
    have hDvd : ((2 * N : ℕ) : ℤ) ∣ ((((p ν₀ + 1).val : ℤ) - (((p ν₀).val : ℤ) + 1))) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast; simp
    rcases hDvd with ⟨q, hq⟩
    have hCast : ((p ν₀ + 1).val : ℝ) = ((p ν₀).val : ℝ) + 1 + (2 * (N : ℝ)) * (q : ℝ) := by
      have hInt : ((p ν₀ + 1).val : ℤ) = ((p ν₀).val : ℤ) + 1 + ((2 * N : ℕ) : ℤ) * q := by omega
      have hR : (((p ν₀ + 1).val : ℤ) : ℝ) = ((((p ν₀).val : ℤ) + 1 + ((2 * N : ℕ) : ℤ) * q : ℤ) : ℝ) := congrArg Int.cast hInt
      push_cast at hR; exact hR
    have hθDiff : (θ (p + stepVec (isoL (2 * N)) ν₀) ν₀ : ℂ) - (θ p ν₀ : ℂ) =
        ((Real.pi / (N : ℝ) : ℝ) : ℂ) + (q : ℂ) * (2 * Real.pi : ℂ) := by
      dsimp only [θ]; rw [hAdd1, hCast]; push_cast
      have hNeC : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hNeC]; ring
    have hEqExp : -(Complex.I * ((2 * n : ℕ) : ℂ) * ∑ ν : Fin 4, if g ν then (θ (p + stepVec (isoL (2 * N)) ν₀) ν : ℂ) else 0) =
        (-(Complex.I * ((2 * n : ℕ) : ℂ) * ((Real.pi / (N : ℝ) : ℝ) : ℂ)) +
         -(Complex.I * ((2 * n : ℕ) : ℂ) * ∑ ν : Fin 4, if g ν then (θ p ν : ℂ) else 0)) +
        ((-(2 * (n : ℤ) * q) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have hSub : (∑ ν : Fin 4, if g ν then (θ (p + stepVec (isoL (2 * N)) ν₀) ν : ℂ) else 0) =
          (∑ ν : Fin 4, if g ν then (θ p ν : ℂ) else 0) + ((Real.pi / (N : ℝ) : ℝ) : ℂ) + (q : ℂ) * (2 * Real.pi : ℂ) := by
        linear_combination hSumDiff + hθDiff
      rw [hSub]; push_cast; ring
    dsimp only [ψ, ω]
    rw [hEqExp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, Complex.exp_add]
  have h1Subω : (1 : ℝ) ≤ ‖(1 : ℂ) - ω‖ := by
    have hArg : -(Complex.I * ((2 * n : ℕ) : ℂ) * ((Real.pi / (N : ℝ) : ℝ) : ℂ)) =
        ((-(2 * (n : ℝ) * Real.pi / (N : ℝ)) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hRe : ((1 : ℂ) - ω).re = 1 - Real.cos (2 * (n : ℝ) * Real.pi / (N : ℝ)) := by
      dsimp only [ω]; rw [hArg, Complex.sub_re, Complex.one_re, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    have hCosLe : Real.cos (2 * (n : ℝ) * Real.pi / (N : ℝ)) ≤ 0 := by
      have hnR : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      have hNR : (N : ℝ) = 2 * (n : ℝ) + 1 := by dsimp only [N]; push_cast; ring
      exact Real.cos_nonpos_of_pi_div_two_le_of_le (by rw [div_le_div_iff₀ (by norm_num) hNPos]; nlinarith [Real.pi_pos])
        (by rw [div_le_iff₀ hNPos]; nlinarith [Real.pi_pos])
    exact (by linarith : (1 : ℝ) ≤ ((1 : ℂ) - ω).re).trans (Complex.re_le_norm _)
  have hωNorm : ‖ω‖ = 1 := by
    dsimp only [ω]
    rw [show -(Complex.I * ((2 * n : ℕ) : ℂ) * ((Real.pi / (N : ℝ) : ℝ) : ℂ)) =
      ((-(2 * (n : ℝ) * Real.pi / (N : ℝ)) : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hψNorm : ∀ p : Vertex (isoL (2 * N)), ‖ψ p‖ = 1 := fun p => by
    dsimp only [ψ]
    rw [show -(Complex.I * ((2 * n : ℕ) : ℂ) * ∑ ν : Fin 4, if g ν then (θ p ν : ℂ) else 0) =
      ((-(2 * (n : ℝ) * ∑ ν : Fin 4, if g ν then θ p ν else 0) : ℝ) : ℂ) * Complex.I by
        push_cast; simp_rw [Finset.mul_sum, ← Finset.sum_neg_distrib, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ν _ => ?_; cases g ν; (simp); (simp; ring), Complex.norm_exp_ofReal_mul_I]
  have hShiftId : ((1 : ℂ) - ω) * oscCrossSum n g J.1 =
      ω * ((1 / ((2 * N : ℂ) ^ 4)) * ∑ p : Vertex (isoL (2 * N)),
        ψ p * (crossIntegrand4D J.1 g (θ (p + stepVec (isoL (2 * N)) ν₀)) - crossIntegrand4D J.1 g (θ p))) := by
    have hS1 : oscCrossSum n g J.1 = (1 / ((2 * N : ℂ) ^ 4)) * ∑ p : Vertex (isoL (2 * N)),
        ψ p * crossIntegrand4D J.1 g (θ p) := rfl
    have hS2 : oscCrossSum n g J.1 = ω * ((1 / ((2 * N : ℂ) ^ 4)) * ∑ p : Vertex (isoL (2 * N)),
        ψ p * crossIntegrand4D J.1 g (θ (p + stepVec (isoL (2 * N)) ν₀))) := by
      rw [hS1, mul_left_comm]; congr 1; rw [Finset.mul_sum]
      refine (Fintype.sum_equiv (Equiv.addRight (stepVec (isoL (2 * N)) ν₀)) _ _ fun p => ?_).symm
      dsimp only [Equiv.coe_addRight]; rw [hStepShift p]; ring
    have hLin : ((1 : ℂ) - ω) * oscCrossSum n g J.1 = oscCrossSum n g J.1 - ω * oscCrossSum n g J.1 := by ring
    rw [hLin]; conv_lhs => arg 1; rw [hS2]
    conv_lhs => arg 2; arg 2; rw [hS1]
    rw [← mul_sub, ← mul_sub, ← Finset.sum_sub_distrib]; congr 2; refine Finset.sum_congr rfl fun p _ => by ring
  have hSumLe : ‖oscCrossSum n g J.1‖ ≤
      (1 / ((2 * N : ℝ) ^ 4)) * ∑ p : Vertex (isoL (2 * N)),
        ‖crossIntegrand4D J.1 g (θ (p + stepVec (isoL (2 * N)) ν₀)) - crossIntegrand4D J.1 g (θ p)‖ := by
    have hNormEq := congrArg norm hShiftId
    rw [norm_mul, norm_mul, hωNorm, one_mul, norm_mul, norm_div, norm_one, norm_pow] at hNormEq
    have hNormDen : ‖(2 * (N : ℂ))‖ = 2 * (N : ℝ) := by
      rw [show (2 * (N : ℂ)) = ((2 * (N : ℝ) : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    rw [hNormDen] at hNormEq
    have hLe1 : ‖oscCrossSum n g J.1‖ ≤ ‖(1 : ℂ) - ω‖ * ‖oscCrossSum n g J.1‖ := le_mul_of_one_le_left (norm_nonneg _) h1Subω
    refine hLe1.trans (hNormEq ▸ mul_le_mul_of_nonneg_left ?_ (by positivity))
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun p _ => by rw [norm_mul, hψNorm p, one_mul])
  have hGridEq : (1 / ((2 * N : ℝ) ^ 4)) * ∑ p : Vertex (isoL (2 * N)),
        ‖crossIntegrand4D J.1 g (θ (p + stepVec (isoL (2 * N)) ν₀)) - crossIntegrand4D J.1 g (θ p)‖ =
      (1 / (2 * Real.pi) ^ 4) * ∫ k in brillouin4D, diffFn n k := by
    let I1 : Finset ℤ := Finset.Ico (-(N : ℤ)) (N : ℤ)
    let grid : Finset (Fin 4 → ℤ) := Fintype.piFinset fun _ : Fin 4 => I1
    let cell : (Fin 4 → ℤ) → Set (Fin 4 → ℝ) := fun m =>
      Set.univ.pi fun ν => Set.Ico ((m ν : ℝ) * hStep n) (((m ν : ℝ) + 1) * hStep n)
    have hCellMeas : ∀ m, MeasurableSet (cell m) := fun _ => MeasurableSet.univ_pi fun _ => measurableSet_Ico
    have hDisj : (grid : Set (Fin 4 → ℤ)).PairwiseDisjoint cell := fun m₁ _ m₂ _ hne =>
      Set.disjoint_left.mpr fun k hk1 hk2 => hne (funext fun ν => by
        have h1 := hk1 ν (Set.mem_univ ν); have h2 := hk2 ν (Set.mem_univ ν); simp only [Set.mem_Ico] at h1 h2
        have h1Z : m₁ ν < m₂ ν + 1 := by exact_mod_cast (show (m₁ ν : ℝ) < (m₂ ν : ℝ) + 1 by nlinarith)
        have h2Z : m₂ ν < m₁ ν + 1 := by exact_mod_cast (show (m₂ ν : ℝ) < (m₁ ν : ℝ) + 1 by nlinarith)
        omega)
    have hCover : brillouin4D = ⋃ m ∈ grid, cell m := by
      ext k; simp only [brillouin4D, Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Ico,
        Set.mem_iUnion, grid, Fintype.mem_piFinset, I1, Finset.mem_Ico, cell]
      constructor
      · intro hk; refine ⟨fun ν => ⌊k ν / hStep n⌋, fun ν => ?_, fun ν => ?_⟩
        · have hEqPi : (N : ℝ) * hStep n = Real.pi := by dsimp only [hStep, N]; field_simp [hNPos.ne']
          exact ⟨Int.le_floor.mpr (by exact_mod_cast (show -(N : ℝ) ≤ k ν / hStep n by rw [le_div_iff₀ hhPos]; linarith [(hk ν).1])),
            Int.floor_lt.mpr (by exact_mod_cast (show k ν / hStep n < (N : ℝ) by rw [div_lt_iff₀ hhPos]; linarith [(hk ν).2]))⟩
        · exact ⟨(le_div_iff₀ hhPos).mp (Int.floor_le _), (div_lt_iff₀ hhPos).mp (Int.lt_floor_add_one _)⟩
      · rintro ⟨m, hm, hk⟩ ν
        have hEqPi : (N : ℝ) * hStep n = Real.pi := by dsimp only [hStep, N]; field_simp [hNPos.ne']
        have hlo : -(N : ℝ) ≤ (m ν : ℝ) := by exact_mod_cast (hm ν).1
        have hhi : (m ν : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast (by have := (hm ν).2; omega : m ν + 1 ≤ (N : ℤ))
        exact ⟨by nlinarith [(hk ν).1], by nlinarith [(hk ν).2]⟩
    have hOnCell : ∀ m ∈ grid, ∀ k ∈ cell m,
        diffFn n k = ‖crossIntegrand4D J.1 g (fun ν => (m ν : ℝ) * hStep n + shiftVec n ν) -
          crossIntegrand4D J.1 g (fun ν => (m ν : ℝ) * hStep n)‖ := fun m _ k hk => by
      dsimp only [diffFn]
      simp_rw [show ∀ ν, ⌊k ν / hStep n⌋ = m ν from fun ν => by
        have hν := hk ν (Set.mem_univ ν); simp only [Set.mem_Ico] at hν
        exact Int.floor_eq_iff.mpr ⟨(le_div_iff₀ hhPos).mpr hν.1, (div_lt_iff₀ hhPos).mpr hν.2⟩]
    have hVolCell : ∀ m : Fin 4 → ℤ, volume (cell m) = (ENNReal.ofReal (hStep n)) ^ 4 := fun m => by
      simp only [cell, MeasureTheory.volume_pi_pi, Real.volume_Ico]
      simp_rw [show ∀ a : ℝ, (a + 1) * hStep n - a * hStep n = hStep n from fun _ => by ring]; simp [Finset.prod_const]
    have hCellInt : ∀ m ∈ grid, ∫ k in cell m, diffFn n k = (hStep n) ^ 4 *
        ‖crossIntegrand4D J.1 g (fun ν => (m ν : ℝ) * hStep n + shiftVec n ν) -
          crossIntegrand4D J.1 g (fun ν => (m ν : ℝ) * hStep n)‖ := fun m hm => by
      rw [setIntegral_congr_fun (hCellMeas m) (hOnCell m hm), setIntegral_const, smul_eq_mul,
        Measure.real, hVolCell m, ENNReal.toReal_pow, ENNReal.toReal_ofReal hhPos.le]
    have hIntCell : ∀ m ∈ grid, IntegrableOn (diffFn n) (cell m) := fun m hm =>
      (integrableOn_const (by rw [hVolCell m]; exact (ENNReal.pow_lt_top ENNReal.ofReal_lt_top).ne)).congr_fun
        (fun k hk => (hOnCell m hm k hk).symm) (hCellMeas m)
    rw [hCover, integral_biUnion_finset grid (fun m _ => hCellMeas m) hDisj hIntCell,
      Finset.sum_congr rfl hCellInt, ← Finset.mul_sum, ← mul_assoc,
      show (1 / (2 * Real.pi) ^ 4) * (hStep n) ^ 4 = 1 / ((2 * N : ℝ) ^ 4) by
        dsimp only [hStep, N]; field_simp [Real.pi_ne_zero, hNPos.ne']]
    congr 1
    let φ : (Fin 4 → ℤ) → Vertex (isoL (2 * N)) := fun m ν => (m ν : ZMod (2 * N))
    have hZModShift : ∀ (a : ZMod (2 * N)) (t : ℤ), (t : ZMod (2 * N)) = a →
        ∃ z : ℤ, 2 * Real.pi * (a.val : ℝ) / (2 * N : ℝ) = (t : ℝ) * hStep n + 2 * Real.pi * (z : ℝ) := fun a t hat => by
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd ((a.val : ℤ) - t) (2 * N)).mp (by push_cast; rw [hat]; simp) with ⟨z, hz⟩
      refine ⟨z, ?_⟩
      have hC : ((a.val : ℤ) : ℝ) = ((t + ((2 * N : ℕ) : ℤ) * z : ℤ) : ℝ) := congrArg Int.cast (by omega)
      push_cast at hC; rw [hC]; dsimp only [hStep, N]; field_simp [hNPos.ne']
    refine Finset.sum_bij (fun m _ => φ m) (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_ |>.symm
    · intro m₁ hm₁ m₂ hm₂ hEq; funext ν
      have h1 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hm₁ ν)
      have h2 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hm₂ ν)
      rcases (ZMod.intCast_zmod_eq_zero_iff_dvd (m₁ ν - m₂ ν) (2 * N)).mp
        (by push_cast; exact sub_eq_zero.mpr (congrFun hEq ν)) with ⟨q, hq⟩; push_cast at hq
      have hq0 : q = 0 := by by_contra hne; rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
      subst hq0; omega
    · intro p _
      let m : Fin 4 → ℤ := fun ν => if (p ν).val < N then ((p ν).val : ℤ) else ((p ν).val : ℤ) - (2 * N : ℤ)
      refine ⟨m, Fintype.mem_piFinset.mpr fun ν => Finset.mem_Ico.mpr (by
        dsimp only [m]; have hlt := (p ν).val_lt; dsimp only [isoL] at hlt; split_ifs <;> omega),
        funext fun ν => by
          dsimp only [φ, m]; split_ifs
          · rw [Int.cast_natCast, ZMod.natCast_zmod_val]
          · push_cast; rw [ZMod.natCast_zmod_val,
              show ((2 : ZMod (2 * N)) * (N : ZMod (2 * N))) = ((2 * N : ℕ) : ZMod (2 * N)) by push_cast; ring,
              ZMod.natCast_self, sub_zero]⟩
    · intro m _
      choose z₁ hz₁ using fun ν => hZModShift (φ m ν) (m ν) rfl
      choose z₂ hz₂ using fun ν => (by
        obtain ⟨z, hz⟩ := hZModShift ((φ m + stepVec (isoL (2 * N)) ν₀) ν) (m ν + if ν = ν₀ then 1 else 0) (by
          dsimp only [φ]; by_cases hν : ν = ν₀; (subst hν; simp [stepVec]); simp [stepVec, hν])
        exact ⟨z, by dsimp only [θ, shiftVec]; rw [hz]; by_cases hν : ν = ν₀; (simp [hν]; ring); simp [hν]⟩ :
        ∃ z : ℤ, θ (φ m + stepVec (isoL (2 * N)) ν₀) ν = ((m ν : ℝ) * hStep n + shiftVec n ν) + 2 * Real.pi * (z : ℝ))
      rw [show θ (φ m) = fun ν => (m ν : ℝ) * hStep n + 2 * Real.pi * (z₁ ν : ℝ) from funext hz₁,
          show θ (φ m + stepVec (isoL (2 * N)) ν₀) = fun ν => ((m ν : ℝ) * hStep n + shiftVec n ν) + 2 * Real.pi * (z₂ ν : ℝ) from funext hz₂,
          crossIntegrand4D_periodic, crossIntegrand4D_periodic]
  exact hSumLe.trans_eq hGridEq

end
end SymmetryPhysics.LatticeGauge.LatticeBCAndSharpCoulomb
