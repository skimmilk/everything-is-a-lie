/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.WightmanNPointLocalCov
import SymmetryPhysics.Spacetime.Wightman.BargmannHallWightmanNPaths

/-!
# Local Complex Lorentz Covariance Corollaries and Overlap Witnesses for `n`-Point BHW

Thin corollary and witness layer over `WightmanNPointLocalCov.hasLocalComplexCovariance_of_real_sl2c`
and `BargmannHallWightmanNPaths.bhw_overlap_path_connected`:

1. **Spinor & Scalar Local Complex Covariance in `sl2cPairToComplexLorentz` Convention:**
   `local_complex_covariance_spinor_n` and `local_complex_covariance_scalar_n`, obtained directly
   by pulling back `hasLocalComplexCovariance_of_real_sl2c` through `(A, B) ↦ (A, sl2cTransInv B)`.
2. **Non-Vacuous Witnesses:** Concrete `m = 2` non-real complex boost/rotation path witness,
   `m = 2` Lorentz-invariant scalar witness, and `m = 1` Weyl `(1/2, 0)` spinor witness.
-/

namespace SymmetryPhysics.Spacetime.Wightman

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner SymmetryPhysics.Spacetime.WightmanTube
open Matrix Filter Topology Metric
open _root_.Complex hiding eta
open scoped Matrix

noncomputable section

/-! ### Section 1: Local Complex Lorentz Covariance in `sl2cPairToComplexLorentz` Convention -/

/-- **Local Complex Lorentz Covariance on `ForwardTube m` (Spinor-Valued, Open Neighborhood Form):**
direct corollary of `WightmanNPointLocalCov.hasLocalComplexCovariance_of_real_sl2c` via the
continuous involution `(A, B) ↦ (A, sl2cTransInv B)`. -/
theorem local_complex_covariance_spinor_n {d m : ℕ} {ρ : SpinorRep d} (hρ : IsHolomorphicSpinorRep ρ)
    {W : (Fin (m + 1) → Fin d) → (Fin m → (Fin 4 → ℂ)) → ℂ}
    (hholo : ∀ α, DifferentiableOn ℂ (W α) (Spacetime.WightmanTube.ForwardTube m))
    (hreal : ∀ (A : SL2C) (α : Fin (m + 1) → Fin d) {z : Fin m → (Fin 4 → ℂ)},
      z ∈ Spacetime.WightmanTube.ForwardTube m →
      W α (complexLorentzActConfig (ofRealLorentz (sl2cToLorentz A)) z) =
        spinorProdAction ρ (realSL2CEmbed A) W α z)
    {z : Fin m → (Fin 4 → ℂ)} (hz : z ∈ Spacetime.WightmanTube.ForwardTube m) :
    ∃ U : Set (SL2C × SL2C), IsOpen U ∧ ((1 : SL2C), (1 : SL2C)) ∈ U ∧
      ∀ p ∈ U,
        complexLorentzActConfig (sl2cPairToComplexLorentz p) z ∈ Spacetime.WightmanTube.ForwardTube m ∧
        ∀ α, W α (complexLorentzActConfig (sl2cPairToComplexLorentz p) z) =
          spinorProdAction ρ (p.1, sl2cTransInv p.2) W α z := by
  have hreal' : ∀ (A : SL2C) (α : Fin (m + 1) → Fin d) {z : Fin m → (Fin 4 → ℂ)},
      z ∈ Spacetime.WightmanTube.ForwardTube m →
      W α (sl2cPairActConfig (realSL2CEmbed A) z) = spinorProdAction ρ (realSL2CEmbed A) W α z :=
    fun A α _ hz' => by rw [sl2cPairActConfig_real]; exact hreal A α hz'
  obtain ⟨V, hV_open, hV_one, hV⟩ := hasLocalComplexCovariance_of_real_sl2c hρ hholo hreal' z hz
  let swap : SL2C × SL2C → SL2C × SL2C := fun p => (p.1, sl2cTransInv p.2)
  have hswap_cont : Continuous swap :=
    continuous_fst.prodMk (continuous_sl2cTransInv.comp continuous_snd)
  refine ⟨swap ⁻¹' V, hV_open.preimage hswap_cont, ?_, fun p hp => ?_⟩
  · change ((1 : SL2C), sl2cTransInv 1) ∈ V; rw [map_one]; exact hV_one
  · have hact : sl2cPairActConfig (swap p) z = complexLorentzActConfig (sl2cPairToComplexLorentz p) z := by
      simp [sl2cPairActConfig, swap, sl2cTransInv_involutive]
    simpa [hact, swap] using hV (swap p) hp

/-- **Local Complex Lorentz Covariance on `ForwardTube m` (Scalar Form).** -/
theorem local_complex_covariance_scalar_n {m : ℕ} {W : (Fin m → (Fin 4 → ℂ)) → ℂ}
    (hholo : DifferentiableOn ℂ W (Spacetime.WightmanTube.ForwardTube m))
    (hreal : ∀ (A : SL2C) {z : Fin m → (Fin 4 → ℂ)}, z ∈ Spacetime.WightmanTube.ForwardTube m →
      W (complexLorentzActConfig (ofRealLorentz (sl2cToLorentz A)) z) = W z)
    {z : Fin m → (Fin 4 → ℂ)} (hz : z ∈ Spacetime.WightmanTube.ForwardTube m) :
    ∃ U : Set (SL2C × SL2C), IsOpen U ∧ ((1 : SL2C), (1 : SL2C)) ∈ U ∧
      ∀ p ∈ U,
        complexLorentzActConfig (sl2cPairToComplexLorentz p) z ∈ Spacetime.WightmanTube.ForwardTube m ∧
        W (complexLorentzActConfig (sl2cPairToComplexLorentz p) z) = W z := by
  let Ws : (Fin (m + 1) → Fin 1) → (Fin m → (Fin 4 → ℂ)) → ℂ := fun _ => W
  have hsp (g : SL2C × SL2C) (α : Fin (m + 1) → Fin 1) (w : Fin m → (Fin 4 → ℂ)) :
      spinorProdAction scalarSpinorRep g Ws α w = W w := by
    simp [spinorProdAction, scalarSpinorRep, Ws, Fin.eq_zero]
  obtain ⟨U, hU_open, hU_mem, hU⟩ := local_complex_covariance_spinor_n isHolomorphicSpinorRep_scalar
    (W := Ws) (fun _ => hholo) (fun A α _ hw => by rw [hsp]; exact hreal A hw) hz
  exact ⟨U, hU_open, hU_mem, fun p hp =>
    ⟨(hU p hp).1, by have h := (hU p hp).2 (fun _ => 0); rwa [hsp] at h⟩⟩

/-! ### Section 2: Non-Vacuous Sanity Checks (`m = 2` Path, Scalar, and Weyl Spinor) -/

/-- Explicit non-vacuous `m = 2` witness for `bhw_overlap_path_connected` with a non-real
complex `(0, 3)` boost (`θ = π / 4`) and complex `(1, 2)` rotation (`a = 1`). -/
theorem bhw_overlap_path_connected_m2_witness :
    let z : Fin 2 → (Fin 4 → ℂ) := ![ ![I, 0, 0, 0], ![2 * I, 0, 0, 0] ]
    let A := diagPathA 1 (Real.pi / 4) 1
    let B := diagPathB 1 (Real.pi / 4) 1
    z ∈ Spacetime.WightmanTube.ForwardTube 2 ∧
    complexLorentzActConfig (sl2cPairToComplexLorentz (A, B)) z ∈ Spacetime.WightmanTube.ForwardTube 2 ∧
    (¬ ∃ R : RestrictedLorentzGroup, ofRealLorentz R = sl2cPairToComplexLorentz (A, B)) ∧
    ∃ γ : Path ((1 : SL2C), (1 : SL2C)) (A, B),
      ∀ t : unitInterval,
        complexLorentzActConfig (sl2cPairToComplexLorentz (γ t)) z ∈ Spacetime.WightmanTube.ForwardTube 2 := by
  intro z A B
  have hz : z ∈ Spacetime.WightmanTube.ForwardTube 2 := fun k => by
    fin_cases k <;> exact ⟨by simp [z, imVec], by simp [z, imVec, minkowskiQuad]⟩
  have hcos : 0 < Real.cos (Real.pi / 4) := by rw [Real.cos_pi_div_four]; positivity
  have hexp_p : Complex.exp (I * ((Real.pi / 4 : ℝ) : ℂ)) =
      (Real.cos (Real.pi / 4) : ℂ) + (Real.sin (Real.pi / 4) : ℂ) * I := by
    rw [mul_comm, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  have hexp_m : Complex.exp (-(I * ((Real.pi / 4 : ℝ) : ℂ))) =
      (Real.cos (Real.pi / 4) : ℂ) - (Real.sin (Real.pi / 4) : ℂ) * I := by
    rw [show -(I * ((Real.pi / 4 : ℝ) : ℂ)) = ((-(Real.pi / 4) : ℝ) : ℂ) * I by push_cast; ring,
      Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
    push_cast; ring
  have hΛz : complexLorentzActConfig (sl2cPairToComplexLorentz (A, B)) z ∈
      Spacetime.WightmanTube.ForwardTube 2 := fun k => by
    have hnull : ∀ c : ℝ, 0 < c → imVec ((sl2cPairToComplexLorentz (A, B)).val *ᵥ ![(c : ℂ) * I, 0, 0, 0]) ∈
        ForwardCone := fun c hc => by
      have hm := complexMat_diagPath_mulVec 1 (Real.pi / 4) 1 ![(c : ℂ) * I, 0, 0, 0]
      have h00 : (complexMat ((sl2cPairToComplexLorentz (A, B)).val *ᵥ ![(c : ℂ) * I, 0, 0, 0]) 0 0).im =
          c * Real.cos (Real.pi / 4) := by
        rw [hm.1, one_mul, hexp_p]; simp [complexMat, mul_comm]
      have h11 : (complexMat ((sl2cPairToComplexLorentz (A, B)).val *ᵥ ![(c : ℂ) * I, 0, 0, 0]) 1 1).im =
          c * Real.cos (Real.pi / 4) := by
        rw [hm.2.1, one_mul, hexp_m]; simp [complexMat, mul_comm]
      have h01 : complexMat ((sl2cPairToComplexLorentz (A, B)).val *ᵥ ![(c : ℂ) * I, 0, 0, 0]) 0 1 = 0 := by
        rw [hm.2.2.1]; simp [complexMat]
      have h10 : complexMat ((sl2cPairToComplexLorentz (A, B)).val *ᵥ ![(c : ℂ) * I, 0, 0, 0]) 1 0 = 0 := by
        rw [hm.2.2.2]; simp [complexMat]
      have hy1 : imVec ((sl2cPairToComplexLorentz (A, B)).val *ᵥ ![(c : ℂ) * I, 0, 0, 0]) 1 = 0 := by
        have := congr_arg Complex.im (congr_arg₂ (· + ·) h01 h10); simp [complexMat, imVec] at this ⊢; linarith
      have hy2 : imVec ((sl2cPairToComplexLorentz (A, B)).val *ᵥ ![(c : ℂ) * I, 0, 0, 0]) 2 = 0 := by
        have := congr_arg Complex.re (congr_arg₂ (· - ·) h10 h01); simp [complexMat, imVec] at this ⊢; linarith
      have hp : imVec ((sl2cPairToComplexLorentz (A, B)).val *ᵥ ![(c : ℂ) * I, 0, 0, 0]) 0 +
          imVec ((sl2cPairToComplexLorentz (A, B)).val *ᵥ ![(c : ℂ) * I, 0, 0, 0]) 3 = c * Real.cos (Real.pi / 4) := by
        simpa [complexMat, imVec] using h00
      have hmn : imVec ((sl2cPairToComplexLorentz (A, B)).val *ᵥ ![(c : ℂ) * I, 0, 0, 0]) 0 -
          imVec ((sl2cPairToComplexLorentz (A, B)).val *ᵥ ![(c : ℂ) * I, 0, 0, 0]) 3 = c * Real.cos (Real.pi / 4) := by
        simpa [complexMat, imVec] using h11
      refine ⟨by linarith [mul_pos hc hcos], ?_⟩
      simp only [minkowskiQuad]; rw [hy1, hy2]; nlinarith [mul_pos hc hcos]
    change imVec ((sl2cPairToComplexLorentz (A, B)).val *ᵥ z k) ∈ ForwardCone
    fin_cases k
    · simpa [z] using hnull 1 zero_lt_one
    · simpa [z] using hnull 2 zero_lt_two
  have hnonreal : ¬ ∃ R : RestrictedLorentzGroup, ofRealLorentz R = sl2cPairToComplexLorentz (A, B) := by
    rintro ⟨R, hR⟩
    have hm := (complexMat_diagPath_mulVec 1 (Real.pi / 4) 1 ![1, 0, 0, 0]).1
    have hv : (sl2cPairToComplexLorentz (A, B)).val *ᵥ ![1, 0, 0, 0] = (ofRealLorentz R).val *ᵥ ![1, 0, 0, 0] := by rw [hR]
    have him0 : (complexMat ((ofRealLorentz R).val *ᵥ ![1, 0, 0, 0]) 0 0).im = 0 := by
      simp [complexMat, ofRealLorentz, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [hv, one_mul, hexp_p] at hm; have hsin := congr_arg Complex.im hm; rw [him0] at hsin
    simp [complexMat, Real.sin_pi_div_four] at hsin
    have : (0 : ℝ) < Real.sqrt 2 / 2 := by positivity
    linarith
  exact ⟨hz, hΛz, hnonreal, bhw_overlap_path_connected hz hΛz⟩

/-- Explicit non-vacuous `m = 2` witness for `local_complex_covariance_scalar_n`. -/
theorem local_complex_covariance_scalar_m2_witness :
    let W : (Fin 2 → (Fin 4 → ℂ)) → ℂ := fun z => minkowskiBilinC (z 0) (z 1)
    let z₀ : Fin 2 → (Fin 4 → ℂ) := ![ ![I, 0, 0, 0], ![2 * I, 0, 0, 0] ]
    ∃ U : Set (SL2C × SL2C), IsOpen U ∧ ((1 : SL2C), (1 : SL2C)) ∈ U ∧
      ∀ p ∈ U,
        complexLorentzActConfig (sl2cPairToComplexLorentz p) z₀ ∈ Spacetime.WightmanTube.ForwardTube 2 ∧
        W (complexLorentzActConfig (sl2cPairToComplexLorentz p) z₀) = W z₀ :=
  local_complex_covariance_scalar_n (W := fun z : Fin 2 → (Fin 4 → ℂ) => minkowskiBilinC (z 0) (z 1))
    (by unfold minkowskiBilinC; fun_prop)
    (fun A _ _ => complexLorentz_preserves_bilin (ofRealLorentz (sl2cToLorentz A)) _ _)
    (fun k => by fin_cases k <;> exact ⟨by simp [imVec], by simp [imVec, minkowskiQuad]⟩)

/-- Explicit non-vacuous half-integer spin witness (`weylLeftSpinorRep`, `m = 1`) for
`local_complex_covariance_spinor_n` via the `SL(2, ℂ)`-invariant antisymmetric spinor tensor `ε`. -/
theorem local_complex_covariance_weyl_m1_witness :
    let eps : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; -1, 0]
    let W : (Fin 2 → Fin 2) → (Fin 1 → (Fin 4 → ℂ)) → ℂ := fun α z => eps (α 0) (α 1) * minkowskiQuadC (z 0)
    let z₀ : Fin 1 → (Fin 4 → ℂ) := fun _ => ![I, 0, 0, 0]
    ∃ U : Set (SL2C × SL2C), IsOpen U ∧ ((1 : SL2C), (1 : SL2C)) ∈ U ∧
      ∀ p ∈ U,
        complexLorentzActConfig (sl2cPairToComplexLorentz p) z₀ ∈ Spacetime.WightmanTube.ForwardTube 1 ∧
        ∀ α, W α (complexLorentzActConfig (sl2cPairToComplexLorentz p) z₀) =
          spinorProdAction weylLeftSpinorRep (p.1, sl2cTransInv p.2) W α z₀ := by
  intro eps W z₀
  refine local_complex_covariance_spinor_n isHolomorphicSpinorRep_weylLeft (W := W)
    (fun α => by unfold W minkowskiQuadC minkowskiBilinC; fun_prop)
    (fun A α z _ => ?_) (fun _ => ⟨by simp [z₀, imVec], by simp [z₀, imVec, minkowskiQuad]⟩)
  have hq : minkowskiQuadC ((ofRealLorentz (sl2cToLorentz A)).val *ᵥ z 0) = minkowskiQuadC (z 0) :=
    complexLorentz_preserves_quad (ofRealLorentz (sl2cToLorentz A)) (z 0)
  have heps : ∑ β : Fin 2 → Fin 2, (A.1 (α 0) (β 0) * A.1 (α 1) (β 1)) * eps (β 0) (β 1) = eps (α 0) (α 1) := by
    have hdet : A.1 0 0 * A.1 1 1 - A.1 0 1 * A.1 1 0 = 1 := by have := A.2; rwa [Matrix.det_fin_two] at this
    let e2 : (Fin 2 → Fin 2) ≃ Fin 2 × Fin 2 :=
      ⟨fun f => (f 0, f 1), fun p => ![p.1, p.2], fun f => by ext i; fin_cases i <;> rfl, fun ⟨_, _⟩ => rfl⟩
    have hsum := Fintype.sum_equiv e2
      (fun β : Fin 2 → Fin 2 => (A.1 (α 0) (β 0) * A.1 (α 1) (β 1)) * eps (β 0) (β 1))
      (fun p : Fin 2 × Fin 2 => (A.1 (α 0) p.1 * A.1 (α 1) p.2) * eps p.1 p.2) (fun _ => rfl)
    rw [hsum, Fintype.sum_prod_type]
    generalize α 0 = i₀; generalize α 1 = i₁
    fin_cases i₀ <;> fin_cases i₁ <;>
      simp [Fin.sum_univ_two, eps] <;> first | linear_combination hdet | linear_combination -hdet | ring
  have hprod_eq (β : Fin 2 → Fin 2) :
      (∏ k : Fin 2, weylLeftSpinorRep.holoRep (realSL2CEmbed A) (α k) (β k)) = A.1 (α 0) (β 0) * A.1 (α 1) (β 1) := by
    rw [Fin.prod_univ_two]; rfl
  dsimp only [W, spinorProdAction, complexLorentzActConfig]
  rw [hq]
  simp_rw [hprod_eq]
  rw [show (∑ β : Fin 2 → Fin 2, A.1 (α 0) (β 0) * A.1 (α 1) (β 1) * (eps (β 0) (β 1) * minkowskiQuadC (z 0))) =
    (∑ β : Fin 2 → Fin 2, (A.1 (α 0) (β 0) * A.1 (α 1) (β 1)) * eps (β 0) (β 1)) * minkowskiQuadC (z 0) by
      rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring, heps]

end
end SymmetryPhysics.Spacetime.Wightman
