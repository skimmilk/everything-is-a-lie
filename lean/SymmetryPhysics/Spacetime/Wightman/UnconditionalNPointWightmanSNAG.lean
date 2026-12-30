/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.UnconditionalNPointWightmanVanishing
import SymmetryPhysics.Spacetime.Wightman.PureWightmanSNAGSpectral4D
import SymmetryPhysics.Spacetime.Wightman.ReehSchlieder4D
import SymmetryPhysics.Spacetime.Wightman.FreeDiracReehSchliederBase4D

/-!
# Unconditional `n`-Point SNAG Distributional Fourier Support & Unbounded-Field Reeh–Schlieder

Derives multivariable distributional forward-cone Fourier support directly from the pure 4D
Wightman axioms (`PureWightmanField4D`: SNAG momentum PVM supported in `V̄₊`, invariant vacuum,
dense Poincaré-invariant domain, adjoint-paired covariant fields) and discharges the `n`-point
Fourier–Laplace representation hypothesis from unbounded-field Reeh–Schlieder cyclicity:

1. **Interleaved Gap-Variable Word Form (`shiftedGapWordVec`, `evalPureStarWord_trans_eq_shiftedGapWordVec`):**
   Using only Poincaré translation covariance and vacuum invariance, expresses any shifted mixed
   Borchers word `φ*(f₀^{a₀}) ⋯ φ*(f_{n-1}^{a_{n-1}}) Ω` as an interleaved translation product
   `U(ξ₀) A₀ U(ξ₁) A₁ ⋯ U(ξ_{n-1}) A_{n-1} Ω` in `ξ = shiftGapConfig a`.
2. **Single-Coordinate SNAG Vanishing (`snag_integral_inner_eq_zero`):**
   Directly from `(snagCovariantMomentumPVM U hcont).E ClosedForwardCone = 1`, any `h : TestFn4D`
   whose Minkowski Fourier transform vanishes on `ClosedForwardCone` annihilates
   `a ↦ ⟪Φ, U(poincareTrans a) χ⟫_ℂ` for all `Φ, χ ∈ H`.
3. **`n`-Point SNAG Fourier Support for Tempered Shifted Field Words (`snag_shiftedWord_fourierSupport`):**
   Given the explicit continuity and polynomial-growth hypothesis `htemp` on the gap-shifted
   `n`-point field words (an extra hypothesis beyond the 1-point continuity of `PureWightmanField4D`),
   approximating any `Ψ ∈ H` by `Ψ_k ∈ F.domain`, pulling `U(ξ₀) A₀ ⋯ A_{j-1}` onto `Ψ_k` via
   `F.field_adj_inner`, and applying `minkFourierPos_slice_nPointMinkFourierInv_eq_zero`, proves
   `HasForwardConeFourierSupport n (integralTemperedDist (fun ξ => ⟪Ψ, shiftedGapWordVec ... ξ⟫_ℂ))`.
4. **Unbounded-Field `n`-Point Reeh–Schlieder Cyclicity from SNAG + Word Tempering
   (`pureWightman_reeh_schlieder_star_cyclicity_of_tempered`,
    `pureWightman_reeh_schlieder_cyclicity_of_tempered`):**
   Eliminates the separate `n`-point Fourier–Laplace representation hypothesis (`hfl`) from
   unbounded-field Reeh–Schlieder cyclicity for `PureWightmanField4D`, retaining two explicit
   hypotheses: (a) `htemp` — continuity and polynomial growth of gap-shifted `n`-point field words
   (an explicit `n`-point tempering condition beyond the 1-point vacuum continuity in
   `PureWightmanField4D`), and (b) `hglob_dense` — global cyclicity of the translated field algebra.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube
open MeasureTheory Filter Topology Complex
open scoped InnerProductSpace

noncomputable section

/-! ### Section 1: Pure Wightman Mixed Words and Interleaved Gap Form -/

section PureWords
variable {d : ℕ} {ρ : SpinorRep d} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Apply `F.field` (`false`) or `F.fieldAdj` (`true`) on `F.domain`. -/
def pureFieldOrAdj (F : PureWightmanField4D ρ H) (b : Bool) (α : Fin d) (f : TestFn4D) :
    F.domain →ₗ[ℂ] F.domain :=
  if b then F.fieldAdj α f else F.field α f

/-- Evaluate a mixed Borchers word `w : List (Bool × Fin d × TestFn4D)` on `F.Ω ∈ F.domain`. -/
def evalPureStarWord (F : PureWightmanField4D ρ H) : List (Bool × Fin d × TestFn4D) → F.domain
  | [] => ⟨F.Ω, F.Ω_mem_domain⟩
  | (b, α, f) :: w => pureFieldOrAdj F b α f (evalPureStarWord F w)

/-- Local pure-field polynomial set `𝒜(𝒪) Ω` for `F : PureWightmanField4D ρ H`. -/
def localPureFieldMonomials (F : PureWightmanField4D ρ H) (𝒪 : Set Momentum) : Set H :=
  { v | ∃ l : List (Fin d × TestFn4D), (∀ p ∈ l, Function.support p.2 ⊆ 𝒪) ∧
    v = (evalPureStarWord F (l.map fun p => (false, p.1, p.2)) : H) }

/-- Local `*-algebra` polynomial set `𝒜*(𝒪) Ω` for `F : PureWightmanField4D ρ H`. -/
def localPureStarFieldMonomials (F : PureWightmanField4D ρ H) (𝒪 : Set Momentum) : Set H :=
  { v | ∃ w : List (Bool × Fin d × TestFn4D), (∀ p ∈ w, Function.support p.2.2 ⊆ 𝒪) ∧
    v = (evalPureStarWord F w : H) }

/-- Translation unitary restricted to `F.domain`. -/
def domTrans (F : PureWightmanField4D ρ H) (a : Momentum) (ψ : F.domain) : F.domain :=
  ⟨F.U (poincareTrans a) (ψ : H), F.domain_poincare_inv (poincareTrans a) ψ.2⟩

private lemma pureFieldOrAdj_trans (F : PureWightmanField4D ρ H) (a : Momentum)
    (b : Bool) (α : Fin d) (f : TestFn4D) (ψ : F.domain) :
    domTrans F a (pureFieldOrAdj F b α f ψ) =
      pureFieldOrAdj F b α (poincareTestAct (poincareTrans a) f) (domTrans F a ψ) := by
  apply Subtype.ext
  cases b
  · change F.U (poincareTrans a) (F.field α f ψ : H) = _
    rw [F.poincare_covariant (poincareTrans a) α f ψ]
    have hrot : (poincareTrans a).rot⁻¹ = 1 := by simp [poincareTrans]
    rw [hrot, map_one]
    simp [Matrix.one_apply, domTrans, pureFieldOrAdj]
  · change F.U (poincareTrans a) (F.fieldAdj α f ψ : H) = _
    rw [F.fieldAdj_poincare_covariant (poincareTrans a) α f ψ]
    have hrot : (poincareTrans a).rot⁻¹ = 1 := by simp [poincareTrans]
    rw [hrot, map_one]
    simp [Matrix.one_apply, domTrans, pureFieldOrAdj]

private lemma pureFieldOrAdj_adj_inner (F : PureWightmanField4D ρ H) (b : Bool) (α : Fin d)
    (f : TestFn4D) (ψ χ : F.domain) :
    ⟪(pureFieldOrAdj F b α f ψ : H), (χ : H)⟫_ℂ =
      ⟪(ψ : H), (pureFieldOrAdj F (!b) α (conjTestFn f) χ : H)⟫_ℂ := by
  cases b
  · exact F.field_adj_inner α f ψ χ
  · rw [← inner_conj_symm, ← inner_conj_symm (x := (ψ : H))]; congr 1
    have h := F.field_adj_inner α (conjTestFn f) χ ψ
    have hcc : conjTestFn (conjTestFn f) = f := by ext x; simp [conjTestFn_apply]
    rw [hcc] at h; exact h.symm

/-- Interleaved gap-variable translation product `U(ξ₀) A₀ U(ξ₁) A₁ ⋯ U(ξ_{n-1}) A_{n-1} Ω`
inside `F.domain`. -/
def shiftedGapWordVec (F : PureWightmanField4D ρ H) :
    {n : ℕ} → (Fin n → Bool) → (Fin n → Fin d) → (Fin n → TestFn4D) →
      (Fin n → Momentum) → F.domain
  | 0, _, _, _, _ => ⟨F.Ω, F.Ω_mem_domain⟩
  | _ + 1, b, α, f, ξ =>
    domTrans F (ξ 0) (pureFieldOrAdj F (b 0) (α 0) (f 0)
      (shiftedGapWordVec F (fun k => b k.succ) (fun k => α k.succ) (fun k => f k.succ)
        (fun k => ξ k.succ)))

private lemma domTrans_evalPureStarWord_ofFn (F : PureWightmanField4D ρ H) :
    ∀ {n : ℕ} (c : Momentum) (b : Fin n → Bool) (α : Fin n → Fin d) (f : Fin n → TestFn4D),
      domTrans F c (evalPureStarWord F (List.ofFn fun k => (b k, α k, f k))) =
        evalPureStarWord F (List.ofFn fun k => (b k, α k, poincareTestAct (poincareTrans c) (f k)))
  | 0, c, _, _, _ => Subtype.ext (F.Ω_inv (poincareTrans c))
  | _ + 1, c, b, α, f => by
    simp only [List.ofFn_succ, evalPureStarWord]
    rw [pureFieldOrAdj_trans, domTrans_evalPureStarWord_ofFn]

private lemma poincareTestAct_trans_add (c₁ c₂ : Momentum) (f : TestFn4D) :
    poincareTestAct (poincareTrans c₁) (poincareTestAct (poincareTrans c₂) f) =
      poincareTestAct (poincareTrans (c₁ + c₂)) f := by
  ext x; simp [poincareTestAct_apply, poincareTrans, sl2Act_one, sub_sub]

/-- Translating test functions in a mixed Borchers word by `a : Fin n → Momentum` equals
`shiftedGapWordVec` evaluated at `shiftGapConfig a`. -/
theorem evalPureStarWord_trans_eq_shiftedGapWordVec (F : PureWightmanField4D ρ H) :
    ∀ {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d) (f : Fin n → TestFn4D) (a : Fin n → Momentum),
      evalPureStarWord F (List.ofFn fun k => (b k, α k, poincareTestAct (poincareTrans (a k)) (f k))) =
        shiftedGapWordVec F b α f (shiftGapConfig a)
  | 0, _, _, _, _ => rfl
  | n + 1, b, α, f, a => by
    simp only [List.ofFn_succ, evalPureStarWord, shiftedGapWordVec]
    have h0 : shiftGapConfig a 0 = a 0 := by simp [shiftGapConfig]
    have htail : (fun k : Fin n => shiftGapConfig a k.succ) = shiftGapConfig (fun k => a k.succ - a 0) := by
      funext k; unfold shiftGapConfig
      by_cases hk : k.1 = 0
      · simp only [Fin.val_succ, hk, Nat.succ_ne_zero, ↓reduceDIte]
        have hzero : (⟨0 + 1 - 1, by omega⟩ : Fin (n + 1)) = 0 := rfl
        rw [hzero]
      · simp only [Fin.val_succ, hk, Nat.succ_ne_zero, ↓reduceDIte]
        have hprev : (⟨k.1 + 1 - 1, by omega⟩ : Fin (n + 1)) = (⟨k.1 - 1, by omega⟩ : Fin n).succ :=
          Fin.ext (by simp; omega)
        rw [hprev]; abel
    rw [h0, htail, ← evalPureStarWord_trans_eq_shiftedGapWordVec F (fun k => b k.succ) (fun k => α k.succ)
      (fun k => f k.succ) (fun k => a k.succ - a 0)]
    rw [pureFieldOrAdj_trans, domTrans_evalPureStarWord_ofFn]
    congr 2; congr 1; funext k
    rw [poincareTestAct_trans_add, show a 0 + (a k.succ - a 0) = a k.succ by abel]

/-- Isolating the `k`-th translation unitary `U(poincareTrans u)` inside `shiftedGapWordVec`
by pulling all preceding translations and field operators onto `ψ ∈ F.domain` via `F.field_adj_inner`. -/
lemma shiftedGapWordVec_split (F : PureWightmanField4D ρ H) :
    ∀ {n : ℕ} (k : Fin n) (b : Fin n → Bool) (α : Fin n → Fin d) (f : Fin n → TestFn4D)
      (ξ : Fin n → Momentum) (ψ : F.domain),
      ∃ (Φ χ : F.domain), ∀ u : Momentum,
        ⟪(ψ : H), (shiftedGapWordVec F b α f (Function.update ξ k u) : H)⟫_ℂ =
          ⟪(Φ : H), F.U (poincareTrans u) (χ : H)⟫_ℂ
  | 0, k, _, _, _, _, _ => Fin.elim0 k
  | n + 1, k, b, α, f, ξ, ψ => by
    refine Fin.cases ?_ (fun k' => ?_) k
    · refine ⟨ψ, pureFieldOrAdj F (b 0) (α 0) (f 0)
        (shiftedGapWordVec F (fun j => b j.succ) (fun j => α j.succ) (fun j => f j.succ) (fun j => ξ j.succ)),
        fun u => ?_⟩
      simp only [shiftedGapWordVec, Function.update_self, domTrans]
      have htail : (fun j : Fin n => Function.update ξ 0 u j.succ) = fun j => ξ j.succ :=
        funext fun j => Function.update_of_ne (Fin.succ_ne_zero j) _ _
      rw [htail]
    · let ψ₁ : F.domain := pureFieldOrAdj F (!(b 0)) (α 0) (conjTestFn (f 0)) (domTrans F (-ξ 0) ψ)
      obtain ⟨Φ, χ, hΦχ⟩ := shiftedGapWordVec_split F k' (fun j => b j.succ) (fun j => α j.succ)
        (fun j => f j.succ) (fun j => ξ j.succ) ψ₁
      refine ⟨Φ, χ, fun u => ?_⟩
      have h0 : Function.update ξ k'.succ u 0 = ξ 0 := Function.update_of_ne (Fin.succ_ne_zero k').symm _ _
      have htail : (fun j : Fin n => Function.update ξ k'.succ u j.succ) =
          Function.update (fun j : Fin n => ξ j.succ) k' u := by
        funext j
        by_cases hj : j = k'
        · subst hj; simp
        · simp [hj, (Fin.succ_injective _).ne hj]
      simp only [shiftedGapWordVec, h0, htail, domTrans]
      have hmove : ⟪(ψ : H), F.U (poincareTrans (ξ 0)) (pureFieldOrAdj F (b 0) (α 0) (f 0)
          (shiftedGapWordVec F (fun j => b j.succ) (fun j => α j.succ) (fun j => f j.succ)
            (Function.update (fun j => ξ j.succ) k' u)) : H)⟫_ℂ =
          ⟪(ψ₁ : H), (shiftedGapWordVec F (fun j => b j.succ) (fun j => α j.succ) (fun j => f j.succ)
            (Function.update (fun j => ξ j.succ) k' u) : H)⟫_ℂ := by
        rw [unitary_inner_inv_left, poincareTrans_inv]
        change ⟪(domTrans F (-ξ 0) ψ : H), (pureFieldOrAdj F (b 0) (α 0) (f 0) _ : H)⟫_ℂ = _
        rw [← inner_conj_symm, pureFieldOrAdj_adj_inner, inner_conj_symm]
      rw [hmove, hΦχ u]

end PureWords

/-! ### Section 2: Single-Coordinate SNAG Vanishing & `n`-Point Distributional Fourier Support -/

/-- **Single-Coordinate SNAG Fourier Vanishing:** If `(snagCovariantMomentumPVM U hcont).E V̄₊ = 1`
and `h : TestFn4D` satisfies `minkFourierPos h p = 0` for all `p ∈ ClosedForwardCone`, then
`∫ a, h a * ⟪Φ, U (poincareTrans a) χ⟫_ℂ = 0` for all `Φ, χ ∈ H`. -/
theorem snag_integral_inner_eq_zero {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    (U : PoincareCover →* (H →ₗᵢ[ℂ] H))
    (hcont : ∀ ψ : H, Continuous fun a : Momentum => U (poincareTrans a) ψ)
    (hspec : (snagCovariantMomentumPVM U hcont).E Spacetime.Wightman.ClosedForwardCone = 1)
    (Φ χ : H) {h : TestFn4D}
    (hvan : ∀ p ∈ Spacetime.WightmanTube.ClosedForwardCone, minkFourierPos h p = 0) :
    ∫ a : Momentum, h a * ⟪Φ, U (poincareTrans a) χ⟫_ℂ = 0 := by
  have hdiag (φ : H) : ∫ a : Momentum, h a * ⟪φ, U (poincareTrans a) φ⟫_ℂ = 0 := by
    let μ := snagDiagMeasure U hcont φ
    have hG_int : Integrable (fun z : Momentum × Momentum =>
        h z.1 * Complex.exp (I * (minkDot z.2 z.1 : ℂ))) (volume.prod μ) := by
      have hcont_exp : Continuous fun z : Momentum × Momentum => Complex.exp (I * (minkDot z.2 z.1 : ℂ)) :=
        Complex.continuous_exp.comp (continuous_const.mul (Complex.continuous_ofReal.comp
          (by unfold minkDot; fun_prop)))
      exact (h.integrable.norm.mul_prod (integrable_const (1 : ℝ))).mono'
        ((h.continuous.comp continuous_fst).aestronglyMeasurable.mul hcont_exp.aestronglyMeasurable)
        (ae_of_all _ fun z => by rw [norm_mul, mul_comm I, Complex.norm_exp_ofReal_mul_I, mul_one])
    calc ∫ a : Momentum, h a * ⟪φ, U (poincareTrans a) φ⟫_ℂ
        = ∫ a : Momentum, ∫ p : Momentum, h a * Complex.exp (I * (minkDot p a : ℂ)) ∂μ := by
            refine integral_congr_ae (ae_of_all _ fun a => ?_)
            dsimp only; rw [snagDiagMeasure_fourier U hcont φ a, ← integral_const_mul]
            exact integral_congr_ae (ae_of_all _ fun p => by dsimp only; congr 3; simp [minkDot]; ring)
      _ = ∫ p : Momentum, (∫ a : Momentum, h a * Complex.exp (I * (minkDot p a : ℂ))) ∂μ :=
            MeasureTheory.integral_integral_swap hG_int
      _ = ∫ p : Momentum, minkFourierPos h p ∂μ := rfl
      _ = 0 := by
            refine integral_eq_zero_of_ae ?_
            filter_upwards [ae_iff.mpr (snagDiagMeasure_support_forwardCone U hcont hspec φ)] with p hp
            exact hvan p hp
  have hint_diag (φ : H) : Integrable (fun a : Momentum => h a * ⟪φ, U (poincareTrans a) φ⟫_ℂ) volume :=
    (h.integrable.norm.mul_const (‖φ‖ * ‖φ‖)).mono'
      (h.continuous.mul (continuous_const.inner (hcont φ))).aestronglyMeasurable
      (ae_of_all _ fun a => by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_left ((norm_inner_le_norm _ _).trans_eq (by rw [(U _).norm_map])) (norm_nonneg _))
  have hpol : (fun a : Momentum => h a * ⟪Φ, U (poincareTrans a) χ⟫_ℂ) =
      fun a => (1 / 4 : ℂ) *
        ((h a * ⟪Φ + χ, U (poincareTrans a) (Φ + χ)⟫_ℂ -
          h a * ⟪Φ - χ, U (poincareTrans a) (Φ - χ)⟫_ℂ) -
         I * (h a * ⟪Φ + I • χ, U (poincareTrans a) (Φ + I • χ)⟫_ℂ -
              h a * ⟪Φ - I • χ, U (poincareTrans a) (Φ - I • χ)⟫_ℂ)) := by
    funext a
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, Complex.conj_I]
    ring_nf; simp [Complex.I_sq]; ring
  rw [hpol, MeasureTheory.integral_const_mul]
  have hsub1 : ∫ a : Momentum, (h a * ⟪Φ + χ, U (poincareTrans a) (Φ + χ)⟫_ℂ -
      h a * ⟪Φ - χ, U (poincareTrans a) (Φ - χ)⟫_ℂ) = 0 := by
    rw [MeasureTheory.integral_sub (hint_diag _) (hint_diag _), hdiag, hdiag, sub_self]
  have hsub2 : ∫ a : Momentum, (h a * ⟪Φ + I • χ, U (poincareTrans a) (Φ + I • χ)⟫_ℂ -
      h a * ⟪Φ - I • χ, U (poincareTrans a) (Φ - I • χ)⟫_ℂ) = 0 := by
    rw [MeasureTheory.integral_sub (hint_diag _) (hint_diag _), hdiag, hdiag, sub_self]
  have h1 : Integrable (fun a : Momentum =>
      h a * ⟪Φ + χ, U (poincareTrans a) (Φ + χ)⟫_ℂ - h a * ⟪Φ - χ, U (poincareTrans a) (Φ - χ)⟫_ℂ) volume :=
    (hint_diag _).sub (hint_diag _)
  have h2 : Integrable (fun a : Momentum =>
      I * (h a * ⟪Φ + I • χ, U (poincareTrans a) (Φ + I • χ)⟫_ℂ -
        h a * ⟪Φ - I • χ, U (poincareTrans a) (Φ - I • χ)⟫_ℂ)) volume :=
    ((hint_diag _).sub (hint_diag _)).const_mul I
  rw [MeasureTheory.integral_sub h1 h2, MeasureTheory.integral_const_mul, hsub1, hsub2]
  simp

/-- **Unconditional `n`-Point SNAG Distributional Fourier Support:** For any `PureWightmanField4D`,
any mixed word `(b, α, f)` whose gap-shifted vector `ξ ↦ (shiftedGapWordVec F b α f ξ : H)` is
continuous and polynomially bounded, and ANY Hilbert vector `Ψ : H` (not required to lie in
`F.domain`), the correlation `G_Ψ(ξ) = ⟪Ψ, shiftedGapWordVec F b α f ξ⟫_ℂ` has distributional
Fourier support in `(ClosedForwardCone)^n`. -/
theorem snag_shiftedWord_fourierSupport {d : ℕ} {ρ : SpinorRep d} {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) {n : ℕ} (b : Fin n → Bool) (α : Fin n → Fin d)
    (f : Fin n → TestFn4D)
    (hcont : Continuous fun ξ : Fin n → Momentum => (shiftedGapWordVec F b α f ξ : H))
    (hbd : ∃ C : ℝ, 0 ≤ C ∧ ∃ deg : ℕ, ∀ ξ : Fin n → Momentum,
      ‖(shiftedGapWordVec F b α f ξ : H)‖ ≤ C * (1 + ‖ξ‖) ^ deg)
    (Ψ : H) :
    have hG_cont : Continuous fun ξ : Fin n → Momentum => ⟪Ψ, (shiftedGapWordVec F b α f ξ : H)⟫_ℂ :=
      continuous_const.inner hcont
    have hG_bd : ∃ C' : ℝ, 0 ≤ C' ∧ ∃ deg : ℕ, ∀ ξ : Fin n → Momentum,
        ‖⟪Ψ, (shiftedGapWordVec F b α f ξ : H)⟫_ℂ‖ ≤ C' * (1 + ‖ξ‖) ^ deg := by
      rcases hbd with ⟨C, hC, deg, hCbd⟩
      exact ⟨‖Ψ‖ * C, mul_nonneg (norm_nonneg Ψ) hC, deg, fun ξ =>
        (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (hCbd ξ) (norm_nonneg Ψ)).trans_eq (by ring))⟩
    HasForwardConeFourierSupport n
      (integralTemperedDist (fun ξ => ⟪Ψ, (shiftedGapWordVec F b α f ξ : H)⟫_ℂ) hG_cont hG_bd) := by
  intro hG_cont hG_bd
  refine hasForwardConeFourierSupport_of_coordConeVanishing ?_
  intro k ψ hψ
  cases n with
  | zero => exact Fin.elim0 k
  | succ m =>
    rw [integralTemperedDist_apply]
    set φ : SchwartzConfig (m + 1) := (nPointMinkFourierPosCLE (m + 1)).symm ψ
    rcases hbd with ⟨C, hC, deg, hCbd⟩
    let e : (Fin (m + 1) → Momentum) ≃ᵐ Momentum × (Fin m → Momentum) :=
      MeasurableEquiv.piFinSuccAbove (fun _ : Fin (m + 1) => Momentum) k
    have hmp : MeasurePreserving e.symm
        ((volume : Measure Momentum).prod (volume : Measure (Fin m → Momentum)))
        (volume : Measure (Fin (m + 1) → Momentum)) := by
      rw [volume_pi, volume_pi]
      exact (measurePreserving_piFinSuccAbove (fun _ : Fin (m + 1) => (volume : Measure Momentum)) k).symm
    have hF_int : Integrable (fun ξ : Fin (m + 1) → Momentum =>
        φ ξ * ⟪Ψ, (shiftedGapWordVec F b α f ξ : H)⟫_ℂ) volume := by
      have hpow_int := schwartz_config_integrable_pow_mul φ deg
      have h1 : Integrable (fun ξ : Fin (m + 1) → Momentum =>
          (‖Ψ‖ * C * (2 : ℝ) ^ deg) * (‖φ ξ‖ + ‖ξ‖ ^ deg * ‖φ ξ‖)) volume :=
        ((schwartz_config_integrable φ).norm.add hpow_int).const_mul _
      refine h1.mono' (φ.continuous.mul hG_cont).aestronglyMeasurable (ae_of_all _ fun ξ => ?_)
      rw [norm_mul]
      have h2 : (1 + ‖ξ‖) ^ deg ≤ (2 : ℝ) ^ deg * (1 + ‖ξ‖ ^ deg) := by
        rcases le_total 1 ‖ξ‖ with h | h
        · have := (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖ξ‖ ≤ 2 * ‖ξ‖) deg).trans_eq (mul_pow 2 _ deg)
          nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) deg]
        · have := pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖ξ‖ ≤ 2) deg
          nlinarith [pow_nonneg (norm_nonneg ξ) deg, pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) deg]
      have hinner_bd : ‖⟪Ψ, (shiftedGapWordVec F b α f ξ : H)⟫_ℂ‖ ≤ ‖Ψ‖ * C * (1 + ‖ξ‖) ^ deg :=
        (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (hCbd ξ) (norm_nonneg Ψ)).trans_eq (by ring))
      calc ‖φ ξ‖ * ‖⟪Ψ, (shiftedGapWordVec F b α f ξ : H)⟫_ℂ‖
          ≤ ‖φ ξ‖ * (‖Ψ‖ * C * (1 + ‖ξ‖) ^ deg) := mul_le_mul_of_nonneg_left hinner_bd (norm_nonneg _)
        _ ≤ ‖φ ξ‖ * (‖Ψ‖ * C * ((2 : ℝ) ^ deg * (1 + ‖ξ‖ ^ deg))) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 (mul_nonneg (norm_nonneg Ψ) hC)) (norm_nonneg _)
        _ = (‖Ψ‖ * C * (2 : ℝ) ^ deg) * (‖φ ξ‖ + ‖ξ‖ ^ deg * ‖φ ξ‖) := by ring
    have hprod_int : Integrable (fun z : Momentum × (Fin m → Momentum) =>
        φ (e.symm z) * ⟪Ψ, (shiftedGapWordVec F b α f (e.symm z) : H)⟫_ℂ) (volume.prod volume) :=
      (hmp.integrable_comp_emb e.symm.measurableEmbedding).mpr hF_int
    rw [← hmp.integral_comp' (g := fun ξ => φ ξ * ⟪Ψ, (shiftedGapWordVec F b α f ξ : H)⟫_ℂ),
      MeasureTheory.integral_prod_symm _ hprod_int]
    refine MeasureTheory.integral_eq_zero_of_ae (ae_of_all _ fun r => ?_)
    let x₀ : Fin (m + 1) → Momentum := e.symm (0, r)
    have hupd (u : Momentum) : e.symm (u, r) = Function.update x₀ k u := by
      funext i
      by_cases hi : i = k
      · subst hi; simp [e, x₀, Function.update_self]
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
        simp [e, x₀, hi]
    let h_slice : TestFn4D := sliceSchwartz k x₀ φ
    have hvan_slice : ∀ q ∈ Spacetime.WightmanTube.ClosedForwardCone, minkFourierPos h_slice q = 0 :=
      fun q hq => minkFourierPos_slice_nPointMinkFourierInv_eq_zero k ψ x₀ q (fun p hp => hψ p (hp ▸ hq))
    have hdom_zero (χ_dom : F.domain) :
        ∫ u : Momentum, h_slice u * ⟪(χ_dom : H), (shiftedGapWordVec F b α f (Function.update x₀ k u) : H)⟫_ℂ = 0 := by
      obtain ⟨Φ, χ, hΦχ⟩ := shiftedGapWordVec_split F k b α f x₀ χ_dom
      simp_rw [hΦχ]
      exact snag_integral_inner_eq_zero F.U F.U_trans_cont F.spectral_condition (Φ : H) (χ : H) hvan_slice
    obtain ⟨seq, hseq_mem, hseq_tend⟩ : ∃ seq : ℕ → H, (∀ i, seq i ∈ F.domain) ∧ Tendsto seq atTop (𝓝 Ψ) := by
      have hmem : Ψ ∈ closure (F.domain : Set H) := by rw [F.domain_dense.closure_eq]; trivial
      exact mem_closure_iff_seq_limit.mp hmem
    have hnorm_bdd : ∃ M : ℝ, 0 ≤ M ∧ ∀ i : ℕ, ‖seq i‖ ≤ M := by
      obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.mp hseq_tend 1 zero_lt_one
      by_cases hN : N₀ = 0
      · refine ⟨‖Ψ‖ + 1, by positivity, fun i => ?_⟩
        have h1 := hN₀ i (by omega)
        rw [dist_eq_norm] at h1
        have h2 := norm_sub_norm_le (seq i) Ψ; linarith
      · refine ⟨max (‖Ψ‖ + 1) ((Finset.range N₀).sup' ⟨0, Finset.mem_range.mpr (Nat.pos_of_ne_zero hN)⟩ fun i => ‖seq i‖),
          le_max_of_le_left (by positivity), fun i => ?_⟩
        by_cases hi : i < N₀
        · exact (Finset.le_sup' (fun j => ‖seq j‖) (Finset.mem_range.mpr hi)).trans (le_max_right _ _)
        · have h1 := hN₀ i (by omega)
          rw [dist_eq_norm] at h1
          have h2 := norm_sub_norm_le (seq i) Ψ
          exact (show ‖seq i‖ ≤ ‖Ψ‖ + 1 by linarith).trans (le_max_left _ _)
    rcases hnorm_bdd with ⟨M, hM_nn, hM_bd⟩
    have hcont_upd : Continuous (Function.update x₀ k) := by
      rw [show Function.update x₀ k = fun u => e.symm (u, r) from funext fun u => (hupd u).symm]
      exact (continuous_piFinSuccAbove_symm k).comp (continuous_id.prodMk continuous_const)
    have hbound_int : Integrable (fun u : Momentum =>
        M * C * (2 : ℝ) ^ deg * ((1 + ‖x₀‖) ^ deg * ‖h_slice u‖ + ‖u‖ ^ deg * ‖h_slice u‖)) volume :=
      ((h_slice.integrable.norm.const_mul _).add (h_slice.integrable_pow_mul volume deg)).const_mul _
    have htend_int : Tendsto (fun i : ℕ => ∫ u : Momentum,
        h_slice u * ⟪seq i, (shiftedGapWordVec F b α f (Function.update x₀ k u) : H)⟫_ℂ)
        atTop (𝓝 (∫ u : Momentum, h_slice u * ⟪Ψ, (shiftedGapWordVec F b α f (Function.update x₀ k u) : H)⟫_ℂ)) := by
      refine MeasureTheory.tendsto_integral_of_dominated_convergence
        (bound := fun u : Momentum => M * C * (2 : ℝ) ^ deg * ((1 + ‖x₀‖) ^ deg * ‖h_slice u‖ + ‖u‖ ^ deg * ‖h_slice u‖))
        (fun i => ?_) hbound_int (fun i => ae_of_all _ fun u => ?_) (ae_of_all _ fun u => ?_)
      · exact (h_slice.continuous.mul (continuous_const.inner (hcont.comp hcont_upd))).aestronglyMeasurable
      · rw [norm_mul]
        have hnorm_upd : ‖Function.update x₀ k u‖ ≤ ‖x₀‖ + ‖u‖ :=
          (pi_norm_le_iff_of_nonneg (add_nonneg (norm_nonneg x₀) (norm_nonneg u))).mpr fun i => by
            by_cases hi : i = k
            · subst hi; simp [Function.update_self, norm_nonneg]
            · simp only [Function.update_of_ne hi]; exact (norm_le_pi_norm x₀ i).trans (le_add_of_nonneg_right (norm_nonneg u))
        have h1 : (1 + ‖Function.update x₀ k u‖) ^ deg ≤ (2 : ℝ) ^ deg * ((1 + ‖x₀‖) ^ deg + ‖u‖ ^ deg) := by
          have hle : 1 + ‖Function.update x₀ k u‖ ≤ (1 + ‖x₀‖) + ‖u‖ := by linarith
          have hmax : (1 + ‖x₀‖) + ‖u‖ ≤ 2 * max (1 + ‖x₀‖) ‖u‖ := by
            linarith [le_max_left (1 + ‖x₀‖) ‖u‖, le_max_right (1 + ‖x₀‖) ‖u‖]
          have hp := (pow_le_pow_left₀ (by positivity) (hle.trans hmax) deg).trans_eq (mul_pow 2 _ deg)
          rcases le_total (1 + ‖x₀‖) ‖u‖ with h | h
          · rw [max_eq_right h] at hp
            exact hp.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity))
          · rw [max_eq_left h] at hp
            exact hp.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity))
        have hin : ‖⟪seq i, (shiftedGapWordVec F b α f (Function.update x₀ k u) : H)⟫_ℂ‖ ≤
            M * C * (1 + ‖Function.update x₀ k u‖) ^ deg :=
          (norm_inner_le_norm _ _).trans
            ((mul_le_mul (hM_bd i) (hCbd _) (norm_nonneg _) hM_nn).trans_eq (by ring))
        calc ‖h_slice u‖ * ‖⟪seq i, (shiftedGapWordVec F b α f (Function.update x₀ k u) : H)⟫_ℂ‖
            ≤ ‖h_slice u‖ * (M * C * (1 + ‖Function.update x₀ k u‖) ^ deg) := mul_le_mul_of_nonneg_left hin (norm_nonneg _)
          _ ≤ ‖h_slice u‖ * (M * C * ((2 : ℝ) ^ deg * ((1 + ‖x₀‖) ^ deg + ‖u‖ ^ deg))) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (mul_nonneg hM_nn hC)) (norm_nonneg _)
          _ = M * C * (2 : ℝ) ^ deg * ((1 + ‖x₀‖) ^ deg * ‖h_slice u‖ + ‖u‖ ^ deg * ‖h_slice u‖) := by ring
      · exact ((continuous_id.inner continuous_const).const_mul (h_slice u)).continuousAt.tendsto.comp hseq_tend
    have hzero_seq : ∀ i : ℕ, ∫ u : Momentum,
        h_slice u * ⟪seq i, (shiftedGapWordVec F b α f (Function.update x₀ k u) : H)⟫_ℂ = 0 :=
      fun i => hdom_zero ⟨seq i, hseq_mem i⟩
    have hlim0 : ∫ u : Momentum, h_slice u * ⟪Ψ, (shiftedGapWordVec F b α f (Function.update x₀ k u) : H)⟫_ℂ = 0 :=
      tendsto_nhds_unique htend_int (tendsto_const_nhds.congr fun i => (hzero_seq i).symm)
    change ∫ u : Momentum, φ (e.symm (u, r)) * ⟪Ψ, (shiftedGapWordVec F b α f (e.symm (u, r)) : H)⟫_ℂ = 0
    simpa only [hupd, sliceSchwartz_apply, h_slice] using hlim0

/-! ### Section 3: Unbounded-Field `n`-Point Reeh–Schlieder Cyclicity (Zero `hfl` Hypothesis) -/

private lemma shiftGapConfig_prefixSum_pure {n : ℕ} {ε : ℝ} (hε : 0 < ε) {ξ : Fin n → Momentum}
    (hξ : ∀ k, ξ k ∈ Metric.ball (0 : Momentum) (ε / (n + 1 : ℝ))) :
    shiftGapConfig (prefixSumConfig ξ) = ξ ∧ ∀ k : Fin n, ‖prefixSumConfig ξ k‖ < ε := by
  constructor
  · funext k; unfold shiftGapConfig; by_cases hk : k.1 = 0
    · rw [dif_pos hk]; unfold prefixSumConfig
      simp_rw [show ∀ j : Fin n, (if j.1 ≤ k.1 then ξ j else 0) = if j = k then ξ j else 0 from fun j => by
        by_cases hj : j = k <;> simp [hj, show j ≠ k → ¬ j.1 ≤ k.1 by intro h; omega]]; simp
    · rw [dif_neg hk]; unfold prefixSumConfig; rw [← Finset.sum_sub_distrib]
      simp_rw [show ∀ j : Fin n, (if j.1 ≤ k.1 then ξ j else 0) - (if j.1 ≤ k.1 - 1 then ξ j else 0) = if j = k then ξ j else 0 from fun j => by
        by_cases hj : j = k
        · subst hj; simp [show ¬ j.1 ≤ j.1 - 1 by omega]
        · by_cases hle : j.1 ≤ k.1 <;> simp [hj, hle, show j.1 ≤ k.1 → j.1 ≤ k.1 - 1 by intro; omega,
            show ¬ j.1 ≤ k.1 → ¬ j.1 ≤ k.1 - 1 by intro; omega]]; simp
  · intro k; have hδ : 0 < ε / (n + 1 : ℝ) := by positivity
    calc ‖prefixSumConfig ξ k‖ ≤ ∑ j : Fin n, ‖if j.1 ≤ k.1 then ξ j else 0‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin n, (ε / (n + 1 : ℝ)) := Finset.sum_le_sum fun j _ => by
          split_ifs
          · exact (by simpa [Metric.mem_ball, dist_zero_right] using hξ j : ‖ξ j‖ < ε / (n + 1 : ℝ)).le
          · rw [norm_zero]; exact hδ.le
      _ = (n : ℝ) * (ε / (n + 1 : ℝ)) := by simp
      _ < ε := by rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1)]; nlinarith

/-- **All-`n` Unbounded-Field `*-Algebra` Reeh–Schlieder Cyclicity from SNAG + Word Tempering:**
Eliminates the separate `n`-point positive-measure Fourier–Laplace hypothesis (`hfl`) for any
`PureWightmanField4D ρ H`: distributional forward-cone Fourier support and forward-tube boundary
vanishing are derived unconditionally from SNAG (`F.spectral_condition`). The theorem retains two
explicit hypotheses:
1. `htemp`: gap-shifted `n`-point field words `ξ ↦ shiftedGapWordVec F b α f ξ` are continuous and
   polynomially bounded (an explicit `n`-point tempering hypothesis beyond the single-field vacuum
   continuity field of `PureWightmanField4D`);
2. `hglob_dense`: the globally translated mixed-word field algebra is cyclic on `F.Ω`. -/
theorem pureWightman_reeh_schlieder_star_cyclicity_of_tempered {d : ℕ} {ρ : SpinorRep d}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) {𝒪 : Set Momentum}
    (htemp : ∀ (n : ℕ) (b : Fin n → Bool) (α : Fin n → Fin d) (f : Fin n → TestFn4D),
      (∀ k, Function.support (f k) ⊆ 𝒪) →
      Continuous (fun ξ : Fin n → Momentum => (shiftedGapWordVec F b α f ξ : H)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∃ deg : ℕ, ∀ ξ : Fin n → Momentum,
        ‖(shiftedGapWordVec F b α f ξ : H)‖ ≤ C * (1 + ‖ξ‖) ^ deg)
    (hglob_dense : Dense (Submodule.span ℂ
      { v : H | ∃ (n : ℕ) (b : Fin n → Bool) (α : Fin n → Fin d) (f : Fin n → TestFn4D) (a : Fin n → Momentum),
        (∀ k, Function.support (f k) ⊆ 𝒪) ∧
        (∃ ε > 0, ∀ k, ∀ c : Momentum, ‖c‖ < ε → Function.support (poincareTestAct (poincareTrans c) (f k)) ⊆ 𝒪) ∧
        v = (evalPureStarWord F (List.ofFn fun k => (b k, α k, poincareTestAct (poincareTrans (a k)) (f k))) : H) } : Set H)) :
    Dense (Submodule.span ℂ (localPureStarFieldMonomials F 𝒪) : Set H) := by
  refine dense_span_of_orth_eq_zero fun Ψ hΨ => eq_zero_of_orth_dense_span hglob_dense ?_
  rintro _ ⟨n, b, α, f, a, hf, ⟨ε, hε, hshift⟩, rfl⟩
  rw [evalPureStarWord_trans_eq_shiftedGapWordVec F b α f a]
  obtain ⟨hcont, hbd⟩ := htemp n b α f hf
  have hG_cont : Continuous fun ξ : Fin n → Momentum => ⟪Ψ, (shiftedGapWordVec F b α f ξ : H)⟫_ℂ :=
    continuous_const.inner hcont
  have hG_bd : ∃ C' : ℝ, 0 ≤ C' ∧ ∃ deg : ℕ, ∀ ξ : Fin n → Momentum,
      ‖⟪Ψ, (shiftedGapWordVec F b α f ξ : H)⟫_ℂ‖ ≤ C' * (1 + ‖ξ‖) ^ deg := by
    rcases hbd with ⟨C, hC, deg, hCbd⟩
    exact ⟨‖Ψ‖ * C, mul_nonneg (norm_nonneg Ψ) hC, deg, fun ξ =>
      (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (hCbd ξ) (norm_nonneg Ψ)).trans_eq (by ring))⟩
  have hsupp := snag_shiftedWord_fourierSupport F b α f hcont hbd Ψ
  let δ : ℝ := ε / (n + 1 : ℝ)
  have hδ : 0 < δ := by positivity
  exact temperedDist_eq_zero_of_open_vanishing hG_cont hG_bd hsupp Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self hδ⟩ (fun ξ hξ => by
      have hξk : ∀ k : Fin n, ξ k ∈ Metric.ball (0 : Momentum) δ := fun k => by
        rw [Metric.mem_ball, dist_zero_right] at hξ ⊢
        exact (norm_le_pi_norm ξ k).trans_lt hξ
      obtain ⟨hgap, hbn⟩ := shiftGapConfig_prefixSum_pure hε hξk
      rw [← hgap, ← evalPureStarWord_trans_eq_shiftedGapWordVec]
      exact hΨ _ ⟨_, fun p hp => by rcases List.mem_ofFn.mp hp with ⟨k, rfl⟩; exact hshift k _ (hbn k), rfl⟩)
    (shiftGapConfig a)

/-- **All-`n` Unbounded-Field Pure-Field Reeh–Schlieder Cyclicity from SNAG + Word Tempering:**
Specialization of `pureWightman_reeh_schlieder_star_cyclicity_of_tempered` to pure-field monomials
`localPureFieldMonomials F 𝒪`, discharging `hfl` via SNAG under the explicit hypotheses `htemp`
(continuity and polynomial growth of shifted `n`-point words) and `hglob_dense` (global cyclicity
of translated pure-field words). -/
theorem pureWightman_reeh_schlieder_cyclicity_of_tempered {d : ℕ} {ρ : SpinorRep d}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (F : PureWightmanField4D ρ H) {𝒪 : Set Momentum}
    (htemp : ∀ (n : ℕ) (α : Fin n → Fin d) (f : Fin n → TestFn4D),
      (∀ k, Function.support (f k) ⊆ 𝒪) →
      Continuous (fun ξ : Fin n → Momentum => (shiftedGapWordVec F (fun _ => false) α f ξ : H)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∃ deg : ℕ, ∀ ξ : Fin n → Momentum,
        ‖(shiftedGapWordVec F (fun _ => false) α f ξ : H)‖ ≤ C * (1 + ‖ξ‖) ^ deg)
    (hglob_dense : Dense (Submodule.span ℂ
      { v : H | ∃ (n : ℕ) (α : Fin n → Fin d) (f : Fin n → TestFn4D) (a : Fin n → Momentum),
        (∀ k, Function.support (f k) ⊆ 𝒪) ∧
        (∃ ε > 0, ∀ k, ∀ c : Momentum, ‖c‖ < ε → Function.support (poincareTestAct (poincareTrans c) (f k)) ⊆ 𝒪) ∧
        v = (evalPureStarWord F (List.ofFn fun k => (false, α k, poincareTestAct (poincareTrans (a k)) (f k))) : H) } : Set H)) :
    Dense (Submodule.span ℂ (localPureFieldMonomials F 𝒪) : Set H) := by
  refine dense_span_of_orth_eq_zero fun Ψ hΨ => eq_zero_of_orth_dense_span hglob_dense ?_
  rintro _ ⟨n, α, f, a, hf, ⟨ε, hε, hshift⟩, rfl⟩
  rw [evalPureStarWord_trans_eq_shiftedGapWordVec F (fun _ => false) α f a]
  obtain ⟨hcont, hbd⟩ := htemp n α f hf
  have hG_cont : Continuous fun ξ : Fin n → Momentum => ⟪Ψ, (shiftedGapWordVec F (fun _ => false) α f ξ : H)⟫_ℂ :=
    continuous_const.inner hcont
  have hG_bd : ∃ C' : ℝ, 0 ≤ C' ∧ ∃ deg : ℕ, ∀ ξ : Fin n → Momentum,
      ‖⟪Ψ, (shiftedGapWordVec F (fun _ => false) α f ξ : H)⟫_ℂ‖ ≤ C' * (1 + ‖ξ‖) ^ deg := by
    rcases hbd with ⟨C, hC, deg, hCbd⟩
    exact ⟨‖Ψ‖ * C, mul_nonneg (norm_nonneg Ψ) hC, deg, fun ξ =>
      (norm_inner_le_norm _ _).trans ((mul_le_mul_of_nonneg_left (hCbd ξ) (norm_nonneg Ψ)).trans_eq (by ring))⟩
  have hsupp := snag_shiftedWord_fourierSupport F (fun _ => false) α f hcont hbd Ψ
  let δ : ℝ := ε / (n + 1 : ℝ)
  have hδ : 0 < δ := by positivity
  exact temperedDist_eq_zero_of_open_vanishing hG_cont hG_bd hsupp Metric.isOpen_ball
    ⟨0, Metric.mem_ball_self hδ⟩ (fun ξ hξ => by
      have hξk : ∀ k : Fin n, ξ k ∈ Metric.ball (0 : Momentum) δ := fun k => by
        rw [Metric.mem_ball, dist_zero_right] at hξ ⊢
        exact (norm_le_pi_norm ξ k).trans_lt hξ
      obtain ⟨hgap, hbn⟩ := shiftGapConfig_prefixSum_pure hε hξk
      rw [← hgap, ← evalPureStarWord_trans_eq_shiftedGapWordVec]
      refine hΨ _ ⟨List.ofFn fun k => (α k, poincareTestAct (poincareTrans (prefixSumConfig ξ k)) (f k)),
        fun p hp => by rcases List.mem_ofFn.mp hp with ⟨k, rfl⟩; exact hshift k _ (hbn k), ?_⟩
      simp [List.map_ofFn, Function.comp_def])
    (shiftGapConfig a)

end
end SymmetryPhysics.Spacetime.Wightman
