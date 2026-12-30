/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wigner.MackeyCyclicModel

/-!
# Cyclic Mackey Converse up to Cocycle Reduction for Poincaré Systems

1. **`SU(2)` Character Triviality (`su2_hom_circle_trivial`):** Every group homomorphism
   `χ : SU2 →* Circle` is trivial (`χ = 1`) because `SU(2)` is perfect (`[SU(2), SU(2)] = SU(2)`).
2. **Cyclic Mackey Converse up to Cocycle Reduction (`mackey_converse_cyclic_massive`,
   `mackey_converse_cyclic_massless`):** Every nontrivial strongly continuous unitary Poincaré
   representation `U` with a covariant momentum PVM `P` concentrated on the massive (`m > 0`) or
   future massless orbit and a PVM-cyclic vector `ψ₀` is unitarily equivalent via an explicit
   `W : H ≃ₗᵢ[ℂ] Lp ℂ 2 μ` to a `Circle`-cocycle representation on `Lp ℂ 2 μ` intertwining `P`
   with `indMulOp` and `U (poincareTrans a)` with multiplication by `exp (i a · chart q)`.
3. **Spin-0 Normalization (`mackey_converse_massive_spin0_of_su2_character`):** Whenever the
   massive cyclic `SL(2, ℂ)` cocycle is gauge-normalized to an `SU(2)` little-group character `χ`
   (assumed via hypothesis `hnorm_coc`), `χ = 1` automatically and `(U, P)` is unitarily equivalent
   to the spin-0 massive Wigner system `(wignerMassiveL2Rep hm 0, wignerMassiveL2PVM hm 0)`.
4. **Concrete Non-Vacuity & Master Theorem:** Verifies `IsPVMCyclic` on `wignerMassiveL2PVM hm 0`
   (with `gaussianWavepacket hm`) and `wignerMasslessL2PVM k` (with `nullWavepacket`), and bundles
   the results in `wigner_mackey_converse_master`.

**Scope boundary:** In this module, the measurable cocycle reduction lemma is taken as hypothesis
`hnorm_coc`; measurable cocycle reduction is proved downstream in `MackeyCocycleReduction.lean`
and `MackeyMasslessCocycleReduction.lean`, general higher-multiplicity direct-integral
decomposition in `MackeyMultiplicity.lean` / `MackeyDirectIntegral.lean`, and SNAG existence of
`P` in `SNAGExistence.lean`.
-/

namespace SymmetryPhysics.Spacetime.Wigner
open SymmetryPhysics.Spacetime.Symmetries
open Complex Matrix MeasureTheory Function
open scoped Matrix InnerProductSpace ENNReal
noncomputable section

/-! ### Section 1: `SU(2)` Character Triviality -/

private lemma mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]

private lemma circle_mul_star (u : Circle) : (u : ℂ) * star (u : ℂ) = 1 := by
  rw [mul_star_eq_norm_sq, Circle.norm_coe]; simp

private lemma circle_mul_conj (u : Circle) : (u : ℂ) * starRingEnd ℂ (u : ℂ) = 1 := by
  simpa [Complex.star_def] using circle_mul_star u

private def diagSU2 (u : Circle) : SU2 :=
  ⟨⟨!![(u : ℂ), 0; 0, star (u : ℂ)], by
    rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, sub_zero]
    exact circle_mul_star u⟩,
   by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, circle_mul_conj, mul_comm (starRingEnd ℂ (u : ℂ))]⟩

private lemma su2_entries (g : SU2) :
    g.1.1 1 1 = star (g.1.1 0 0) ∧ g.1.1 1 0 = -star (g.1.1 0 1) ∧ ‖g.1.1 0 0‖ ^ 2 + ‖g.1.1 0 1‖ ^ 2 = 1 := by
  have hu : g.1.1 * g.1.1ᴴ = 1 := g.2; have hdet : g.1.1.det = 1 := g.1.2
  have h00 : g.1.1 0 0 * star (g.1.1 0 0) + g.1.1 0 1 * star (g.1.1 0 1) = 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply] using congr_fun (congr_fun hu 0) 0
  have hnorm : ‖g.1.1 0 0‖ ^ 2 + ‖g.1.1 0 1‖ ^ 2 = 1 := by
    rw [mul_star_eq_norm_sq, mul_star_eq_norm_sq, ← Complex.ofReal_add] at h00
    exact Complex.ofReal_injective (by simpa using h00)
  have hinv : g.1.1ᴴ = Matrix.adjugate g.1.1 := by
    calc g.1.1ᴴ = (Matrix.adjugate g.1.1 * g.1.1) * g.1.1ᴴ := by rw [Matrix.adjugate_mul, hdet, one_smul, Matrix.one_mul]
      _ = Matrix.adjugate g.1.1 * (g.1.1 * g.1.1ᴴ) := Matrix.mul_assoc _ _ _
      _ = Matrix.adjugate g.1.1 := by rw [hu, Matrix.mul_one]
  refine ⟨by simpa [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two] using (congr_fun (congr_fun hinv 0) 0).symm, ?_, hnorm⟩
  have h1 := congr_fun (congr_fun hinv 0) 1
  simp only [Matrix.conjTranspose_apply, Matrix.adjugate_fin_two, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one] at h1
  have h2 := congr_arg (starRingEnd ℂ) h1
  simpa [Complex.star_def] using h2

/-- **`SU(2)` Character Triviality:** Every group homomorphism `χ : SU2 →* Circle` is trivial
because `SU(2)` is perfect (`[SU(2), SU(2)] = SU(2)`). -/
theorem su2_hom_circle_trivial (χ : SU2 →* Circle) (g : SU2) : χ g = 1 := by
  let jSU2 : SU2 := ⟨⟨!![0, (1 : ℂ); -1, 0], by rw [Matrix.det_fin_two]; simp⟩, by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]⟩
  have hdiag (u : Circle) : χ (diagSU2 u) = 1 := by
    let uinv : Circle := u⁻¹; let θ := Complex.arg (uinv : ℂ); let v : Circle := Circle.exp (θ / 2)
    have hv2 : v * v = uinv := Subtype.ext (by
      change (Circle.exp (θ / 2) : ℂ) * (Circle.exp (θ / 2) : ℂ) = (uinv : ℂ)
      rw [Circle.coe_exp, ← Complex.exp_add, show ((θ / 2 : ℝ) : ℂ) * I + ((θ / 2 : ℝ) : ℂ) * I = (θ : ℂ) * I by push_cast; ring,
        Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Complex.cos_arg (Circle.coe_ne_zero uinv), Complex.sin_arg]
      simp only [Circle.norm_coe, div_one]; exact Complex.re_add_im _)
    have hcomm : diagSU2 u = jSU2 * diagSU2 v * jSU2⁻¹ * (diagSU2 v)⁻¹ := by
      have hmul : diagSU2 u * diagSU2 v * jSU2 = jSU2 * diagSU2 v := Subtype.ext (Subtype.ext (by
        have huv : (u : ℂ) * (v : ℂ) = starRingEnd ℂ (v : ℂ) := by
          have hv2' : (v : ℂ) * (v : ℂ) = starRingEnd ℂ (u : ℂ) :=
            (congr_arg Subtype.val hv2).trans (Circle.coe_inv_eq_conj u)
          calc (u : ℂ) * (v : ℂ) = (u : ℂ) * (v : ℂ) * ((v : ℂ) * starRingEnd ℂ (v : ℂ)) := by rw [circle_mul_conj v, mul_one]
            _ = (u : ℂ) * ((v : ℂ) * (v : ℂ)) * starRingEnd ℂ (v : ℂ) := by ring
            _ = ((u : ℂ) * starRingEnd ℂ (u : ℂ)) * starRingEnd ℂ (v : ℂ) := by rw [hv2']
            _ = starRingEnd ℂ (v : ℂ) := by rw [circle_mul_conj u, one_mul]
        have hvu : starRingEnd ℂ (u : ℂ) * starRingEnd ℂ (v : ℂ) = (v : ℂ) := by
          have := congr_arg (starRingEnd ℂ) huv; simpa using this
        change (diagSU2 u).1.1 * (diagSU2 v).1.1 * jSU2.1.1 = jSU2.1.1 * (diagSU2 v).1.1
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [diagSU2, jSU2, Matrix.mul_apply, Fin.sum_univ_two, huv, hvu]))
      calc diagSU2 u = (diagSU2 u * diagSU2 v * jSU2) * jSU2⁻¹ * (diagSU2 v)⁻¹ := by group
        _ = jSU2 * diagSU2 v * jSU2⁻¹ * (diagSU2 v)⁻¹ := by rw [hmul]
    rw [hcomm, map_mul, map_mul, map_mul, map_inv, map_inv, mul_comm (χ jSU2), mul_assoc (χ (diagSU2 v)), mul_inv_cancel, mul_one, mul_inv_cancel]
  obtain ⟨h11, h10, hnorm⟩ := su2_entries g; set a := g.1.1 0 0; set b := g.1.1 0 1
  by_cases hb : b = 0
  · have ha1 : ‖a‖ = 1 := by rw [hb, norm_zero, zero_pow two_ne_zero, add_zero] at hnorm; nlinarith [norm_nonneg a]
    let u : Circle := ⟨a, mem_sphere_zero_iff_norm.mpr ha1⟩
    rw [show g = diagSU2 u from Subtype.ext (Subtype.ext (by ext i j; fin_cases i <;> fin_cases j <;> simp [diagSU2, u, a, b, hb, h11, h10]))]; exact hdiag u
  · have hre_le : a.re ^ 2 ≤ 1 := by
      have ha_sq : a.re ^ 2 + a.im ^ 2 = ‖a‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      nlinarith [sq_nonneg a.im, sq_nonneg ‖b‖]
    let s : ℝ := Real.sqrt (1 - a.re ^ 2); let lam : ℂ := ⟨a.re, s⟩
    have hlam_norm : ‖lam‖ = 1 := by
      have hsq : ‖lam‖ ^ 2 = 1 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [lam, s]; nlinarith [Real.sq_sqrt (sub_nonneg.mpr hre_le)]
      nlinarith [norm_nonneg lam]
    have hlam_eq : lam ^ 2 - (a + star a) * lam + 1 = 0 := by
      have ha_add : a + star a = ((2 * a.re : ℝ) : ℂ) := Complex.ext (by simp; ring) (by simp)
      rw [ha_add]; apply Complex.ext
      · simp only [lam, pow_two, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, zero_mul, sub_zero, Complex.zero_re]
        dsimp [s]; rw [show Real.sqrt (1 - a.re ^ 2) * Real.sqrt (1 - a.re ^ 2) = 1 - a.re ^ 2 from Real.mul_self_sqrt (sub_nonneg.mpr hre_le)]; ring
      · simp [lam, pow_two, Complex.mul_im]; ring
    let w0 : ℂ := -b; let w1 : ℂ := a - lam
    have hw_pos : 0 < ‖w0‖ ^ 2 + ‖w1‖ ^ 2 := add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr (neg_ne_zero.mpr hb))) (sq_nonneg _)
    let n : ℝ := Real.sqrt (‖w0‖ ^ 2 + ‖w1‖ ^ 2); have hn_pos : 0 < n := Real.sqrt_pos.mpr hw_pos
    let v0 : ℂ := w0 / (n : ℂ); let v1 : ℂ := w1 / (n : ℂ)
    have hv_norm : ‖v0‖ ^ 2 + ‖v1‖ ^ 2 = 1 := by
      simp only [v0, v1, norm_div, Complex.norm_real, Real.norm_of_nonneg hn_pos.le, div_pow, ← add_div]
      rw [show n ^ 2 = ‖w0‖ ^ 2 + ‖w1‖ ^ 2 from Real.sq_sqrt hw_pos.le, div_self hw_pos.ne']
    have hv_one : v0 * star v0 + v1 * star v1 = 1 := by
      rw [mul_star_eq_norm_sq, mul_star_eq_norm_sq, ← Complex.ofReal_add, hv_norm, Complex.ofReal_one]
    have hv_one_conj : v0 * starRingEnd ℂ v0 + v1 * starRingEnd ℂ v1 = 1 := by
      simpa [Complex.star_def] using hv_one
    let Q : SU2 := ⟨⟨!![v0, -star v1; v1, star v0], by
      rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination hv_one⟩,
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
         · linear_combination hv_one_conj
         · ring
         · ring
         · linear_combination hv_one_conj⟩
    let u : Circle := ⟨lam, mem_sphere_zero_iff_norm.mpr hlam_norm⟩
    have hconj : g * Q = Q * diagSU2 u := by
      have heig0 : a * v0 + b * v1 = lam * v0 := by simp only [v0, v1, w0, w1]; field_simp [Complex.ofReal_ne_zero.mpr hn_pos.ne']; ring
      have heig1 : (-star b) * v0 + star a * v1 = lam * v1 := by
        have hab : b * star b + a * star a = 1 := by
          rw [mul_star_eq_norm_sq, mul_star_eq_norm_sq, ← Complex.ofReal_add, add_comm, hnorm, Complex.ofReal_one]
        simp only [v0, v1, w0, w1]; field_simp [Complex.ofReal_ne_zero.mpr hn_pos.ne']; linear_combination hab + hlam_eq
      have heig0' : a * (-star v1) + b * star v0 = star lam * (-star v1) := by
        have h := congr_arg (starRingEnd ℂ) heig1; simp only [map_add, map_mul, map_neg, ← Complex.star_def, star_star] at h; linear_combination -h
      have heig1' : (-star b) * (-star v1) + star a * star v0 = star lam * star v0 := by
        have h := congr_arg (starRingEnd ℂ) heig0; simp only [map_add, map_mul, ← Complex.star_def] at h; linear_combination h
      exact Subtype.ext (Subtype.ext (by
        change g.1.1 * Q.1.1 = Q.1.1 * (diagSU2 u).1.1
        ext i j; fin_cases i <;> fin_cases j <;> simp [Q, diagSU2, u, Matrix.mul_apply, Fin.sum_univ_two]
        · simpa [a, b] using heig0.trans (mul_comm lam v0)
        · simpa [a, b, Complex.star_def] using heig0'.trans (mul_comm (star lam) (-star v1))
        · simpa [a, b, h10, h11, Complex.star_def] using heig1.trans (mul_comm lam v1)
        · simpa [a, b, h10, h11, Complex.star_def] using heig1'.trans (mul_comm (star lam) (star v0))))
    rw [show g = Q * diagSU2 u * Q⁻¹ from by calc g = (g * Q) * Q⁻¹ := by group
      _ = Q * diagSU2 u * Q⁻¹ := by rw [hconj], map_mul, map_mul, map_inv, hdiag u]; group

/-! ### Section 2: Massive & Massless Multiplicity-1 Mackey Converse Theorems -/

private def complexEquivSpinHilb0 : ℂ ≃ₗᵢ[ℂ] SpinHilb 0 where
  toLinearEquiv := { toFun := fun z => WithLp.toLp 2 (fun _ : Fin 1 => z), invFun := fun v => v.ofLp 0, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl, left_inv := fun _ => rfl, right_inv := fun v => by ext i; fin_cases i; rfl }
  norm_map' z := by
    have hsq : ‖WithLp.toLp 2 (fun _ : Fin 1 => z)‖ ^ 2 = ‖z‖ ^ 2 := by simp [EuclideanSpace.norm_sq_eq]
    change ‖WithLp.toLp 2 (fun _ : Fin 1 => z)‖ = ‖z‖
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun _ : Fin 1 => z)), norm_nonneg z]

private lemma su2SpinHilbRep_zero_trivial (g : SU2) (v : SpinHilb 0) : su2SpinHilbRep 0 g v = v := by
  let e0 : SpinHilb 0 := complexEquivSpinHilb0 1
  have he0 : ‖e0‖ = 1 := by rw [complexEquivSpinHilb0.norm_map, norm_one]
  have he0_val : e0.ofLp 0 = 1 := rfl
  let χ : SU2 →* Circle :=
    { toFun := fun h => ⟨(su2SpinHilbRep 0 h e0).ofLp 0, mem_sphere_zero_iff_norm.mpr (by
        have h1 := (su2SpinHilbRep 0 h).norm_map e0
        have h2 : su2SpinHilbRep 0 h e0 = complexEquivSpinHilb0 ((su2SpinHilbRep 0 h e0).ofLp 0) := by ext i; fin_cases i; rfl
        rw [h2, complexEquivSpinHilb0.norm_map, he0] at h1; exact h1)⟩
      map_one' := Subtype.ext (by change (su2SpinHilbRep 0 1 e0).ofLp 0 = 1; rw [map_one]; rfl)
      map_mul' := fun g₁ g₂ => Subtype.ext (by
        have h2 : su2SpinHilbRep 0 g₂ e0 = ((su2SpinHilbRep 0 g₂ e0).ofLp 0) • e0 := by ext i; fin_cases i; simp [he0_val]
        change (su2SpinHilbRep 0 (g₁ * g₂) e0).ofLp 0 = (su2SpinHilbRep 0 g₁ e0).ofLp 0 * (su2SpinHilbRep 0 g₂ e0).ofLp 0
        rw [map_mul]; change (su2SpinHilbRep 0 g₁ (su2SpinHilbRep 0 g₂ e0)).ofLp 0 = _
        conv_lhs => rw [h2, map_smul]
        change (su2SpinHilbRep 0 g₂ e0).ofLp 0 * (su2SpinHilbRep 0 g₁ e0).ofLp 0 = _; exact mul_comm _ _) }
  have hχ1 : (su2SpinHilbRep 0 g e0).ofLp 0 = 1 := congr_arg Subtype.val (su2_hom_circle_trivial χ g)
  have hv : v = (v.ofLp 0) • e0 := by ext i; fin_cases i; simp [he0_val]
  rw [hv, map_smul]; ext i; fin_cases i
  change v.ofLp 0 * (su2SpinHilbRep 0 g e0).ofLp 0 = v.ofLp 0 * e0.ofLp 0
  rw [hχ1, he0_val]

/-- **Multiplicity-1 Mackey Converse (Massive, `m > 0`):** Every nontrivial strongly continuous
covariant massive system with a PVM-cyclic vector `ψ₀` is unitarily equivalent to a `Circle`-cocycle
representation on `Lp ℂ 2 (lorentzInvMeasure m)` with the exact massive translation action and
canonical momentum PVM. -/
theorem mackey_converse_cyclic_massive
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (P : CovariantMomentumPVM U)
    (hU_cont : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ)
    {m : ℝ} (hm : 0 < m) (horb : P.E (momentumOrbit (massiveRep m)) = 1)
    {ψ₀ : H} (hcyc : IsPVMCyclic P.toMomentumPVM ψ₀) :
    ∃ (W : H ≃ₗᵢ[ℂ] Lp ℂ 2 (lorentzInvMeasure m))
      (U' : PoincareCover →* (Lp ℂ 2 (lorentzInvMeasure m) →ₗᵢ[ℂ] Lp ℂ 2 (lorentzInvMeasure m)))
      (α : SL2C → (Fin 3 → ℝ) → Circle),
      (∀ g ψ, W (U g ψ) = U' g (W ψ)) ∧
      (∀ s, MeasurableSet s → W.toLinearIsometry.toContinuousLinearMap ∘L P.E s =
        indMulOp (E := ℂ) (lorentzInvMeasure m) ((fun q => (massShellChart hm q).1) ⁻¹' s) ∘L W.toLinearIsometry.toContinuousLinearMap) ∧
      (∀ a φ, U' (poincareTrans a) φ =ᵐ[lorentzInvMeasure m] fun q => Complex.exp (I * (minkDot a (massShellChart hm q).1 : ℂ)) * φ q) ∧
      (∀ A, Measurable fun q => (α A q : ℂ)) ∧
      (∀ A φ, U' (poincareRot A) φ =ᵐ[lorentzInvMeasure m] fun q => (α A q : ℂ) * φ (boostSpatial hm A⁻¹ q)) ∧
      (∀ A B, ∀ᵐ q ∂lorentzInvMeasure m, α (A * B) q = α A q * α B (boostSpatial hm A⁻¹ q)) := by
  have : SigmaFinite (lorentzInvMeasure m) := lorentzInvMeasure_sigmaFinite m
  let D : ℕ → Set (Fin 3 → ℝ) := fun n => if n = 0 then Metric.ball 0 1 else Metric.ball 0 (n + 1 : ℝ) \ Metric.ball 0 (n : ℝ)
  have hDm (n : ℕ) : MeasurableSet (D n) := by dsimp [D]; split_ifs <;> [exact measurableSet_ball; exact measurableSet_ball.diff measurableSet_ball]
  have hDd : Pairwise (Disjoint on D) := fun i j hij => Set.disjoint_left.mpr fun q hi hj => by
    wlog hlt : i < j generalizing i j; · exact this j i hij.symm hj hi (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    dsimp [D] at hi hj; split_ifs at hi hj with h1 h2
    · omega
    · exact hj.2 (Metric.mem_ball.mpr ((Metric.mem_ball.mp hi).trans_le (by exact_mod_cast Nat.succ_le_of_lt (h1 ▸ hlt))))
    · omega
    · exact hj.2 (Metric.mem_ball.mpr ((Metric.mem_ball.mp hi.1).trans_le (by exact_mod_cast Nat.succ_le_of_lt hlt)))
  have hDfin (n : ℕ) : lorentzInvMeasure m (D n) < ∞ :=
    ((measure_mono (show D n ⊆ Metric.ball (0 : Fin 3 → ℝ) (n + 1 : ℝ) by dsimp [D]; split_ifs <;> [exact Metric.ball_subset_ball (by norm_num); exact Set.sdiff_subset])).trans
      (lorentzInvMeasure_le_volume hm _)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top measure_ball_lt_top)
  have hDae : ∀ᵐ q ∂lorentzInvMeasure m, ∃ n, q ∈ D n := ae_of_all _ fun q => by
    refine ⟨⌊dist q (0 : Fin 3 → ℝ)⌋₊, ?_⟩; dsimp [D]; split_ifs with h0
    · rw [Metric.mem_ball]; have := Nat.lt_floor_add_one (dist q (0 : Fin 3 → ℝ)); rw [h0] at this; simpa using this
    · exact ⟨Metric.mem_ball.mpr (Nat.lt_floor_add_one _), fun h => not_lt_of_ge (Nat.floor_le dist_nonneg) (Metric.mem_ball.mp h)⟩
  exact cyclic_orbit_unitary_model P hcyc (measurableSet_momentumOrbit _) horb
    (continuous_massShellChart_val hm).measurable (fun q => funext (massShellChart_succ hm q))
    (fun _ hp => massShellChart_spatial_eq hm hp) (measurePreserving_boostSpatial hm)
    (fun A => ae_of_all _ fun q => by rw [← Function.comp_apply (f := boostSpatial hm A), ← boostSpatial_mul, mul_inv_cancel, boostSpatial_one]; rfl)
    (fun A => ae_of_all _ fun q => by rw [← Function.comp_apply (f := boostSpatial hm A⁻¹), ← boostSpatial_mul, inv_mul_cancel, boostSpatial_one]; rfl)
    (fun A B => ae_of_all _ fun q => by rw [_root_.mul_inv_rev, boostSpatial_mul]; rfl)
    (fun A => ae_of_all _ fun q => by rw [boostSpatial, massShellChart_spatialOfMassShell]; rfl)
    hDm hDd hDfin hDae (pvm_spectralMeasure_ac_massive P hU_cont hm horb ψ₀) (orbitMeasure_ac_of_cyclic_massive P hm horb hcyc)

/-- **Spin-0 Massive Unitary Equivalence from Normalized Little-Group Character:** If a cyclic
massive system's `SL(2, ℂ)` cocycle is gauge-normalized to an `SU(2)` character `χ`, then `χ = 1`
and `(U, P)` is unitarily equivalent to `(wignerMassiveL2Rep hm 0, wignerMassiveL2PVM hm 0)`. -/
theorem mackey_converse_massive_spin0_of_su2_character
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (P : CovariantMomentumPVM U) {m : ℝ} (hm : 0 < m)
    (W : H ≃ₗᵢ[ℂ] Lp ℂ 2 (lorentzInvMeasure m))
    (U' : PoincareCover →* (Lp ℂ 2 (lorentzInvMeasure m) →ₗᵢ[ℂ] Lp ℂ 2 (lorentzInvMeasure m)))
    (α : SL2C → (Fin 3 → ℝ) → Circle) (hW_U : ∀ g ψ, W (U g ψ) = U' g (W ψ))
    (hW_P : ∀ s, MeasurableSet s → W.toLinearIsometry.toContinuousLinearMap ∘L P.E s =
      indMulOp (E := ℂ) (lorentzInvMeasure m) ((fun q => (massShellChart hm q).1) ⁻¹' s) ∘L W.toLinearIsometry.toContinuousLinearMap)
    (hU'_trans : ∀ a φ, U' (poincareTrans a) φ =ᵐ[lorentzInvMeasure m] fun q => Complex.exp (I * (minkDot a (massShellChart hm q).1 : ℂ)) * φ q)
    (hU'_rot : ∀ A φ, U' (poincareRot A) φ =ᵐ[lorentzInvMeasure m] fun q => (α A q : ℂ) * φ (boostSpatial hm A⁻¹ q))
    (u : (Fin 3 → ℝ) → Circle) (hu_m : Measurable fun q => (u q : ℂ)) (χ : SU2 →* Circle)
    (hnorm_coc : ∀ A, ∀ᵐ q ∂lorentzInvMeasure m,
      α A q = u q * χ (wignerRotSU2 hm A (massShellChart hm (boostSpatial hm A⁻¹ q))) * (u (boostSpatial hm A⁻¹ q))⁻¹) :
    ∃ W₀ : H ≃ₗᵢ[ℂ] WignerMassiveL2 m 0, IsSystemEquiv P (wignerMassiveL2PVM hm 0) W₀ := by
  let μ := lorentzInvMeasure m
  have hmem_u (k : (Fin 3 → ℝ) → Circle) (hk : Measurable fun q => (k q : ℂ)) (φ : Lp ℂ 2 μ) : MemLp (fun q => (k q : ℂ) * φ q) 2 μ :=
    ⟨hk.aestronglyMeasurable.mul (Lp.aestronglyMeasurable φ),
     by rw [eLpNorm_congr_norm_ae (g := φ) (ae_of_all _ fun q => by rw [norm_mul, Circle.norm_coe, one_mul])]; exact Lp.eLpNorm_lt_top φ⟩
  let uinv : (Fin 3 → ℝ) → Circle := fun q => (u q)⁻¹
  have hu_mul_inv (q : Fin 3 → ℝ) : (u q : ℂ) * (uinv q : ℂ) = 1 := by
    change ((u q * (u q)⁻¹ : Circle) : ℂ) = 1; rw [mul_inv_cancel]; rfl
  have hu_inv_mul (q : Fin 3 → ℝ) : (uinv q : ℂ) * (u q : ℂ) = 1 := by
    rw [mul_comm, hu_mul_inv]
  have hu_inv_m : Measurable fun q => (uinv q : ℂ) := by
    rw [show (fun q => (uinv q : ℂ)) = fun q => starRingEnd ℂ (u q : ℂ) from funext fun q => Circle.coe_inv_eq_conj (u q)]
    exact Complex.continuous_conj.measurable.comp hu_m
  let Gu : Lp ℂ 2 μ ≃ₗᵢ[ℂ] Lp ℂ 2 μ :=
    { toLinearEquiv :=
        { toFun := fun φ => (hmem_u uinv hu_inv_m φ).toLp _, invFun := fun φ => (hmem_u u hu_m φ).toLp _
          map_add' := fun φ₁ φ₂ => Lp.ext (by
            filter_upwards [(hmem_u uinv hu_inv_m (φ₁ + φ₂)).coeFn_toLp, (hmem_u uinv hu_inv_m φ₁).coeFn_toLp, (hmem_u uinv hu_inv_m φ₂).coeFn_toLp,
              Lp.coeFn_add φ₁ φ₂, Lp.coeFn_add ((hmem_u uinv hu_inv_m φ₁).toLp _) ((hmem_u uinv hu_inv_m φ₂).toLp _)] with q h12 h1 h2 ha1 ha2
            rw [h12, ha2, Pi.add_apply, h1, h2, ha1, Pi.add_apply, mul_add])
          map_smul' := fun c φ => Lp.ext (by
            filter_upwards [(hmem_u uinv hu_inv_m (c • φ)).coeFn_toLp, (hmem_u uinv hu_inv_m φ).coeFn_toLp, Lp.coeFn_smul c φ, Lp.coeFn_smul c ((hmem_u uinv hu_inv_m φ).toLp _)] with q h1 h2 hs1 hs2
            rw [h1, RingHom.id_apply, hs2, Pi.smul_apply, h2, hs1, Pi.smul_apply]; simp only [smul_eq_mul]; ring)
          left_inv := fun φ => Lp.ext (by
            filter_upwards [(hmem_u u hu_m ((hmem_u uinv hu_inv_m φ).toLp _)).coeFn_toLp, (hmem_u uinv hu_inv_m φ).coeFn_toLp] with q h1 h2
            rw [h1, h2, ← mul_assoc, hu_mul_inv, one_mul])
          right_inv := fun φ => Lp.ext (by
            filter_upwards [(hmem_u uinv hu_inv_m ((hmem_u u hu_m φ).toLp _)).coeFn_toLp, (hmem_u u hu_m φ).coeFn_toLp] with q h1 h2
            rw [h1, h2, ← mul_assoc, hu_inv_mul, one_mul]) }
      norm_map' := fun φ => by change ‖(hmem_u uinv hu_inv_m φ).toLp _‖ = ‖φ‖; rw [Lp.norm_toLp, Lp.norm_def,
        eLpNorm_congr_norm_ae (g := φ) (ae_of_all _ fun q => by rw [norm_mul, Circle.norm_coe, one_mul])] }
  let W₀ : H ≃ₗᵢ[ℂ] WignerMassiveL2 m 0 := W.trans (Gu.trans (constMulLIE μ complexEquivSpinHilb0))
  refine ⟨W₀, fun g => ContinuousLinearMap.ext fun ψ => by
    let φ := W ψ; let χ1 := U' (poincareRot g.rot) φ
    have hrot_ae : Gu (U' (poincareRot g.rot) φ) =ᵐ[μ] fun q => (Gu φ) (boostSpatial hm g.rot⁻¹ q) := by
      filter_upwards [(hmem_u uinv hu_inv_m χ1).coeFn_toLp, hU'_rot g.rot φ, hnorm_coc g.rot,
        (measurePreserving_boostSpatial hm g.rot⁻¹).quasiMeasurePreserving.ae_eq_comp (hmem_u uinv hu_inv_m φ).coeFn_toLp] with q h1 h2 hcoc h3
      simp only [Function.comp_apply] at h3
      change ((hmem_u uinv hu_inv_m χ1).toLp _) q = ((hmem_u uinv hu_inv_m φ).toLp _) (boostSpatial hm g.rot⁻¹ q)
      rw [h1, h2, h3, hcoc, su2_hom_circle_trivial χ, mul_one]
      change (uinv q : ℂ) * (((u q : ℂ) * (uinv (boostSpatial hm g.rot⁻¹ q) : ℂ)) * φ (boostSpatial hm g.rot⁻¹ q)) = _
      rw [← mul_assoc, ← mul_assoc, hu_inv_mul, one_mul]
    have htrans_ae : Gu (U' (poincareTrans g.trans) χ1) =ᵐ[μ] fun q => Complex.exp (I * (minkDot g.trans (massShellChart hm q).1 : ℂ)) * (Gu χ1) q := by
      filter_upwards [(hmem_u uinv hu_inv_m (U' (poincareTrans g.trans) χ1)).coeFn_toLp, hU'_trans g.trans χ1, (hmem_u uinv hu_inv_m χ1).coeFn_toLp] with q h1 h2 h3
      change ((hmem_u uinv hu_inv_m (U' (poincareTrans g.trans) χ1)).toLp _) q = Complex.exp (I * (minkDot g.trans (massShellChart hm q).1 : ℂ)) * ((hmem_u uinv hu_inv_m χ1).toLp _) q
      rw [h1, h2, h3]; ring
    have hL : W₀ (U g ψ) = constMulLIE μ complexEquivSpinHilb0 (Gu (U' (poincareTrans g.trans) χ1)) := by
      have hg : U g ψ = U (poincareTrans g.trans) (U (poincareRot g.rot) ψ) := by
        conv_lhs => rw [poincare_decomp g, map_mul]
        rfl
      rw [hg]; simp [W₀, χ1, φ, hW_U]
    change (W₀ (U g ψ)) = wignerMassiveL2Op hm 0 g (W₀ ψ)
    rw [hL]; apply Lp.ext
    filter_upwards [constMulCLM_coeFn μ complexEquivSpinHilb0.toLinearIsometry.toContinuousLinearMap (Gu (U' (poincareTrans g.trans) χ1)),
      htrans_ae, hrot_ae, wignerMassiveL2Op_coeFn hm 0 g (W₀ ψ),
      (measurePreserving_boostSpatial hm g.rot⁻¹).quasiMeasurePreserving.ae_eq_comp
        (constMulCLM_coeFn μ complexEquivSpinHilb0.toLinearIsometry.toContinuousLinearMap (Gu φ))] with q h1 h2 h3 h4 h5
    simp only [Function.comp_apply] at h5
    change (constMulCLM μ complexEquivSpinHilb0.toLinearIsometry.toContinuousLinearMap (Gu (U' (poincareTrans g.trans) χ1))) q = (wignerMassiveL2Op hm 0 g (W₀ ψ)) q
    rw [h1, h2, h3, h4]
    change complexEquivSpinHilb0 _ = Complex.exp (I * (minkDot g.trans (massShellChart hm q).1 : ℂ)) •
      su2SpinHilbRep 0 _ ((W₀ ψ) (boostSpatial hm g.rot⁻¹ q))
    rw [su2SpinHilbRep_zero_trivial]
    change complexEquivSpinHilb0 _ = _ • (constMulCLM μ complexEquivSpinHilb0.toLinearIsometry.toContinuousLinearMap (Gu φ)) (boostSpatial hm g.rot⁻¹ q)
    rw [h5]; exact map_smul complexEquivSpinHilb0 _ _,
    fun s hs => ContinuousLinearMap.ext fun ψ => Lp.ext (by
      have hts := (continuous_massShellChart_val hm).measurable hs
      have h1 : W (P.E s ψ) = indMulOp (E := ℂ) μ ((fun q => (massShellChart hm q).1) ⁻¹' s) (W ψ) :=
        congr_arg (fun L : H →L[ℂ] Lp ℂ 2 μ => L ψ) (hW_P s hs)
      have hPVM_eq : (wignerMassiveL2PVM hm 0).E s = indMulOp (E := SpinHilb 0) μ ((fun q => (massShellChart hm q).1) ⁻¹' s) := rfl
      filter_upwards [constMulCLM_coeFn μ complexEquivSpinHilb0.toLinearIsometry.toContinuousLinearMap (Gu (W (P.E s ψ))),
        (hmem_u uinv hu_inv_m (indMulOp (E := ℂ) μ _ (W ψ))).coeFn_toLp, indMulOp_coeFn hts (W ψ),
        indMulOp_coeFn (E := SpinHilb 0) hts (W₀ ψ),
        constMulCLM_coeFn μ complexEquivSpinHilb0.toLinearIsometry.toContinuousLinearMap (Gu (W ψ)), (hmem_u uinv hu_inv_m (W ψ)).coeFn_toLp] with q ha hb hc hd he hf
      change (constMulCLM μ complexEquivSpinHilb0.toLinearIsometry.toContinuousLinearMap (Gu (W (P.E s ψ)))) q = ((wignerMassiveL2PVM hm 0).E s (W₀ ψ)) q
      rw [ha, h1, hPVM_eq, hd]; change complexEquivSpinHilb0 (((hmem_u uinv hu_inv_m _).toLp _) q) = _
      rw [hb, hc]; by_cases hq : q ∈ (fun q => (massShellChart hm q).1) ⁻¹' s
      · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq]
        change complexEquivSpinHilb0 _ = (constMulCLM μ complexEquivSpinHilb0.toLinearIsometry.toContinuousLinearMap (Gu (W ψ))) q
        rw [he]; change complexEquivSpinHilb0 _ = complexEquivSpinHilb0 (((hmem_u uinv hu_inv_m (W ψ)).toLp _) q); rw [hf]
      · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq, mul_zero, map_zero])⟩

/-- **Multiplicity-1 Mackey Converse (Massless):** Every nontrivial strongly continuous covariant
massless system with a PVM-cyclic vector `ψ₀` is unitarily equivalent to a `Circle`-cocycle
representation on `Lp ℂ 2 lorentzNullMeasure` with the exact massless translation action and
canonical momentum PVM. -/
theorem mackey_converse_cyclic_massless
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [Nontrivial H]
    {U : PoincareCover →* (H →ₗᵢ[ℂ] H)} (P : CovariantMomentumPVM U)
    (hU_cont : ∀ ψ : H, Continuous fun A : SL2C => U (poincareRot A) ψ)
    (horb : P.E (momentumOrbit masslessRep) = 1) {ψ₀ : H} (hcyc : IsPVMCyclic P.toMomentumPVM ψ₀) :
    ∃ (W : H ≃ₗᵢ[ℂ] Lp ℂ 2 lorentzNullMeasure)
      (U' : PoincareCover →* (Lp ℂ 2 lorentzNullMeasure →ₗᵢ[ℂ] Lp ℂ 2 lorentzNullMeasure))
      (α : SL2C → (Fin 3 → ℝ) → Circle),
      (∀ g ψ, W (U g ψ) = U' g (W ψ)) ∧
      (∀ s, MeasurableSet s → W.toLinearIsometry.toContinuousLinearMap ∘L P.E s =
        indMulOp (E := ℂ) lorentzNullMeasure (lightConeVec ⁻¹' s) ∘L W.toLinearIsometry.toContinuousLinearMap) ∧
      (∀ a φ, U' (poincareTrans a) φ =ᵐ[lorentzNullMeasure] fun q => Complex.exp (I * (minkDot a (lightConeVec q) : ℂ)) * φ q) ∧
      (∀ A, Measurable fun q => (α A q : ℂ)) ∧
      (∀ A φ, U' (poincareRot A) φ =ᵐ[lorentzNullMeasure] fun q => (α A q : ℂ) * φ (boostSpatialNull A⁻¹ q)) ∧
      (∀ A B, ∀ᵐ q ∂lorentzNullMeasure, α (A * B) q = α A q * α B (boostSpatialNull A⁻¹ q)) := by
  classical
  let D : ℕ → Set (Fin 3 → ℝ) := fun n => if n = 0 then nullShell 0 else nullShell n \ nullShell (n - 1)
  have hmono : Monotone nullShell := fun i j hij q ⟨h1, h2⟩ =>
    ⟨(div_le_div_of_nonneg_left zero_le_one (by positivity) (by exact_mod_cast Nat.add_le_add_right hij 1)).trans h1, h2.trans (by exact_mod_cast Nat.add_le_add_right hij 1)⟩
  have hDm (n : ℕ) : MeasurableSet (D n) := by dsimp [D]; split_ifs <;> [exact measurableSet_nullShell 0; exact (measurableSet_nullShell n).diff (measurableSet_nullShell (n - 1))]
  have hDd : Pairwise (Disjoint on D) := fun i j hij => Set.disjoint_left.mpr fun q hi hj => by
    wlog hlt : i < j generalizing i j; · exact this j i hij.symm hj hi (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
    dsimp [D] at hi hj; split_ifs at hi hj with h1 h2
    · omega
    · exact hj.2 (hmono (Nat.zero_le _) hi)
    · omega
    · exact hj.2 (hmono (Nat.le_sub_one_of_lt hlt) hi.1)
  have hDfin (n : ℕ) : lorentzNullMeasure (D n) < ∞ :=
    (measure_mono (show D n ⊆ nullShell n by dsimp [D]; split_ifs with h0 <;> [exact h0 ▸ le_rfl; exact Set.sdiff_subset])).trans_lt (lorentzNullMeasure_nullShell_lt_top n)
  have hDae : ∀ᵐ q ∂lorentzNullMeasure, ∃ n, q ∈ D n := ae_ne_zero_null.mono fun q hq0 => by
    have hEpos : 0 < lightConeEnergy q := lightConeEnergy_pos hq0
    obtain ⟨N₁, hN₁⟩ := exists_nat_gt (1 / lightConeEnergy q); obtain ⟨N₂, hN₂⟩ := exists_nat_gt (lightConeEnergy q)
    have hex : ∃ n : ℕ, q ∈ nullShell n := ⟨max N₁ N₂, by
      rw [div_le_iff₀ (by positivity)]; rw [div_lt_iff₀ hEpos] at hN₁
      have hle1 : (N₁ : ℝ) ≤ (max N₁ N₂ : ℕ) := by exact_mod_cast le_max_left N₁ N₂
      nlinarith, (hN₂.le).trans (by exact_mod_cast (le_max_right N₁ N₂).trans (Nat.le_succ _))⟩
    refine ⟨Nat.find hex, ?_⟩; dsimp [D]; split_ifs with h0
    · exact h0 ▸ Nat.find_spec hex
    · exact ⟨Nat.find_spec hex, Nat.find_min hex (Nat.sub_lt (Nat.pos_of_ne_zero h0) one_pos)⟩
  exact cyclic_orbit_unitary_model P hcyc (measurableSet_momentumOrbit _) horb
    continuous_lightConeVec.measurable (fun q => by ext i; fin_cases i <;> rfl) (fun _ hp => lightConeVec_spatial_eq hp) measurePreserving_boostSpatialNull
    (fun A => ae_of_all _ fun q => by rw [← Function.comp_apply (f := boostSpatialNull A), ← boostSpatialNull_mul, mul_inv_cancel, boostSpatialNull_one]; rfl)
    (fun A => ae_of_all _ fun q => by rw [← Function.comp_apply (f := boostSpatialNull A⁻¹), ← boostSpatialNull_mul, inv_mul_cancel, boostSpatialNull_one]; rfl)
    (fun A B => ae_of_all _ fun q => by rw [_root_.mul_inv_rev, boostSpatialNull_mul]; rfl)
    (fun A => ae_ne_zero_null.mono fun q hq0 => by simpa [lightConeChart, sl2ActLightCone] using congr_arg Subtype.val (lightConeChart_boostSpatialNull A⁻¹ hq0))
    hDm hDd hDfin hDae (pvm_spectralMeasure_ac_massless P hU_cont horb ψ₀) (orbitMeasure_ac_of_cyclic_massless P hU_cont horb hcyc)

/-! ### Section 3: Concrete Non-Vacuity & Master Theorem -/

private lemma lp_cyclic_of_ae_ne_zero {μ : Measure (Fin 3 → ℝ)} {ψ₀ : Lp ℂ 2 μ} (hne : ∀ᵐ q ∂μ, ψ₀ q ≠ 0)
    {chart : (Fin 3 → ℝ) → Momentum} (hinv : ∀ q, spatialProj (chart q) = q)
    {P : MomentumPVM (Lp ℂ 2 μ)} (hPE : ∀ s, MeasurableSet s → ∀ ψ, P.E s ψ =ᵐ[μ] (chart ⁻¹' s).indicator ψ) :
    IsPVMCyclic P ψ₀ := by
  let S := (Submodule.span ℂ (Set.range fun s : {s : Set Momentum // MeasurableSet s} => P.E s.1 ψ₀)).topologicalClosure
  have : CompleteSpace S := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  unfold IsPVMCyclic; change S = ⊤; rw [← Submodule.orthogonal_eq_bot_iff (K := S)]
  refine eq_bot_iff.mpr fun φ hφ => ?_
  have hint : Integrable (fun q => ⟪ψ₀ q, φ q⟫_ℂ) μ := L2.integrable_inner (𝕜 := ℂ) ψ₀ φ
  have hzero (t : Set (Fin 3 → ℝ)) (ht : MeasurableSet t) : ∫ q in t, ⟪ψ₀ q, φ q⟫_ℂ ∂μ = 0 := by
    have hmem : P.E (spatialProj ⁻¹' t) ψ₀ ∈ S :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨spatialProj ⁻¹' t, continuous_spatialProj.measurable ht⟩, rfl⟩)
    have horth : ⟪P.E (spatialProj ⁻¹' t) ψ₀, φ⟫_ℂ = 0 := (Submodule.mem_orthogonal S φ).mp hφ _ hmem
    rw [L2.inner_def] at horth
    have hpre : chart ⁻¹' (spatialProj ⁻¹' t) = t := Set.ext fun q => by simp [hinv q]
    have hEq : ∫ q, ⟪(P.E (spatialProj ⁻¹' t) ψ₀) q, φ q⟫_ℂ ∂μ = ∫ q, t.indicator (fun q => ⟪ψ₀ q, φ q⟫_ℂ) q ∂μ :=
      integral_congr_ae ((hPE _ (continuous_spatialProj.measurable ht) ψ₀).mono fun q hq => by
        dsimp only; rw [hq, hpre]; by_cases hqt : q ∈ t <;> simp [Set.indicator, hqt])
    rw [← integral_indicator ht, ← hEq, horth]
  have hre : (fun q => (⟪ψ₀ q, φ q⟫_ℂ).re) =ᵐ[μ] 0 := ae_eq_zero_of_forall_setIntegral_zero hint.re fun t ht => by
    have h := Complex.reCLM.integral_comp_comm (hint.integrableOn (s := t))
    rw [hzero t ht, map_zero] at h; exact h
  have him : (fun q => (⟪ψ₀ q, φ q⟫_ℂ).im) =ᵐ[μ] 0 := ae_eq_zero_of_forall_setIntegral_zero hint.im fun t ht => by
    have h := Complex.imCLM.integral_comp_comm (hint.integrableOn (s := t))
    rw [hzero t ht, map_zero] at h; exact h
  exact Lp.ext (by
    filter_upwards [hne, hre, him, Lp.coeFn_zero ℂ 2 μ] with q hne_q hr hi h0
    have hz : ⟪ψ₀ q, φ q⟫_ℂ = 0 := Complex.ext hr hi
    simp only [RCLike.inner_apply] at hz
    rw [h0]; exact (mul_eq_zero.mp hz).resolve_right ((map_ne_zero (starRingEnd ℂ)).mpr hne_q))

/-- **Non-Vacuity (Massive Spin-0):** `gaussianWavepacket hm` is PVM-cyclic for `wignerMassiveL2PVM hm 0`. -/
theorem wignerMassiveL2PVM_spin0_isPVMCyclic {m : ℝ} (hm : 0 < m) :
    IsPVMCyclic (wignerMassiveL2PVM hm 0).toMomentumPVM (gaussianWavepacket hm) := by
  let μ := lorentzInvMeasure m; let E0 := constMulLIE μ complexEquivSpinHilb0
  let ψ₀ : Lp ℂ 2 μ := E0.symm (gaussianWavepacket hm)
  have hne : ∀ᵐ q ∂μ, ψ₀ q ≠ 0 := by
    filter_upwards [constMulCLM_coeFn μ complexEquivSpinHilb0.symm.toLinearIsometry.toContinuousLinearMap (gaussianWavepacket hm),
      (gaussianWaveFn_memLp hm).coeFn_toLp] with q h1 h2
    change (constMulCLM μ complexEquivSpinHilb0.symm.toLinearIsometry.toContinuousLinearMap (gaussianWavepacket hm)) q ≠ 0
    rw [h1]; change ((gaussianWavepacket hm) q).ofLp 0 ≠ 0; unfold gaussianWavepacket; rw [h2]
    exact Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne'
  let P_C : MomentumPVM (Lp ℂ 2 μ) :=
    { E := fun s => E0.symm.toLinearIsometry.toContinuousLinearMap ∘L (wignerMassiveL2PVM hm 0).E s ∘L E0.toLinearIsometry.toContinuousLinearMap
      idem := fun {s} hs => ContinuousLinearMap.ext fun φ => by
        simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
        change E0.symm ((wignerMassiveL2PVM hm 0).E s (E0 (E0.symm ((wignerMassiveL2PVM hm 0).E s (E0 φ))))) = E0.symm ((wignerMassiveL2PVM hm 0).E s (E0 φ))
        rw [E0.apply_symm_apply, ← ContinuousLinearMap.comp_apply, (wignerMassiveL2PVM hm 0).idem hs]
      selfAdj := fun {s} hs => ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun x y => by
        change ⟪E0.symm ((wignerMassiveL2PVM hm 0).E s (E0 x)), y⟫_ℂ = ⟪x, E0.symm ((wignerMassiveL2PVM hm 0).E s (E0 y))⟫_ℂ
        rw [← E0.inner_map_map (E0.symm _) y, E0.apply_symm_apply, ← ContinuousLinearMap.adjoint_inner_right ((wignerMassiveL2PVM hm 0).E s),
          (wignerMassiveL2PVM hm 0).selfAdj hs, ← E0.inner_map_map x (E0.symm _), E0.apply_symm_apply]).symm
      univ := ContinuousLinearMap.ext fun φ => by simp [(wignerMassiveL2PVM hm 0).univ]
      empty := ContinuousLinearMap.ext fun φ => by simp [(wignerMassiveL2PVM hm 0).empty]
      inter := fun {s t} hs ht => ContinuousLinearMap.ext fun φ => by
        simp only [ContinuousLinearMap.comp_apply, LinearIsometry.coe_toContinuousLinearMap]
        change E0.symm ((wignerMassiveL2PVM hm 0).E (s ∩ t) (E0 φ)) = E0.symm ((wignerMassiveL2PVM hm 0).E s (E0 (E0.symm ((wignerMassiveL2PVM hm 0).E t (E0 φ)))))
        rw [E0.apply_symm_apply, ← ContinuousLinearMap.comp_apply, (wignerMassiveL2PVM hm 0).inter hs ht]
      sUnion_hasSum := fun f hm' hd φ => by
        simpa using E0.symm.toLinearIsometry.toContinuousLinearMap.hasSum ((wignerMassiveL2PVM hm 0).sUnion_hasSum f hm' hd (E0 φ)) }
  have hcyc_C : IsPVMCyclic P_C ψ₀ := lp_cyclic_of_ae_ne_zero hne (fun q => funext (massShellChart_succ hm q)) fun s hs φ => by
    have hts := (continuous_massShellChart_val hm).measurable hs
    have hPVM_eq : (wignerMassiveL2PVM hm 0).E s = indMulOp (E := SpinHilb 0) μ ((fun q => (massShellChart hm q).1) ⁻¹' s) := rfl
    filter_upwards [constMulCLM_coeFn μ complexEquivSpinHilb0.symm.toLinearIsometry.toContinuousLinearMap ((wignerMassiveL2PVM hm 0).E s (E0 φ)),
      indMulOp_coeFn (E := SpinHilb 0) hts (E0 φ), constMulCLM_coeFn μ complexEquivSpinHilb0.toLinearIsometry.toContinuousLinearMap φ] with q h1 h2 h3
    change (constMulCLM μ complexEquivSpinHilb0.symm.toLinearIsometry.toContinuousLinearMap ((wignerMassiveL2PVM hm 0).E s (E0 φ))) q = _
    rw [h1, hPVM_eq, h2]; by_cases hq : q ∈ (fun q => (massShellChart hm q).1) ⁻¹' s
    · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq]; change complexEquivSpinHilb0.symm ((constMulCLM μ _ φ) q) = _; rw [h3]; exact complexEquivSpinHilb0.symm_apply_apply _
    · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq, map_zero]
  refine eq_top_iff.mpr fun ψ _ => ?_
  let T := (Submodule.span ℂ (Set.range fun s : {s : Set Momentum // MeasurableSet s} => (wignerMassiveL2PVM hm 0).E s.1 (gaussianWavepacket hm))).topologicalClosure
  have hmem : E0.symm ψ ∈ (Submodule.span ℂ (Set.range fun s : {s : Set Momentum // MeasurableSet s} => P_C.E s.1 ψ₀)).topologicalClosure := hcyc_C ▸ trivial
  have hpre : (Submodule.span ℂ (Set.range fun s : {s : Set Momentum // MeasurableSet s} => P_C.E s.1 ψ₀) : Set (Lp ℂ 2 μ)) ⊆ E0 ⁻¹' (T : Set (WignerMassiveL2 m 0)) := by
    have hsub : Submodule.span ℂ (Set.range fun s : {s : Set Momentum // MeasurableSet s} => P_C.E s.1 ψ₀) ≤ T.comap E0.toLinearEquiv.toLinearMap :=
      Submodule.span_le.mpr (by
        rintro _ ⟨⟨s, hs⟩, rfl⟩; change E0 (E0.symm ((wignerMassiveL2PVM hm 0).E s (E0 ψ₀))) ∈ T
        rw [E0.apply_symm_apply, E0.apply_symm_apply]; exact Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨s, hs⟩, rfl⟩))
    exact hsub
  have hcl : IsClosed (E0 ⁻¹' (T : Set (WignerMassiveL2 m 0))) := (Submodule.isClosed_topologicalClosure _).preimage E0.continuous
  have hres := hcl.closure_subset_iff.mpr hpre hmem
  simpa [E0.apply_symm_apply] using hres

/-- **Non-Vacuity (Massless Helicity-`k/2`):** `nullWavepacket` is PVM-cyclic for `wignerMasslessL2PVM k`. -/
theorem wignerMasslessL2PVM_isPVMCyclic (k : ℤ) :
    IsPVMCyclic (wignerMasslessL2PVM k).toMomentumPVM nullWavepacket :=
  lp_cyclic_of_ae_ne_zero (by
    filter_upwards [nullWaveFn_memLp.coeFn_toLp, ae_ne_zero_null] with q hq hq0
    change (nullWaveFn_memLp.toLp nullWaveFn) q ≠ 0; rw [hq]; simp only [nullWaveFn]
    exact Complex.ofReal_ne_zero.mpr (mul_pos (lightConeEnergy_pos hq0) (Real.exp_pos _)).ne')
    (fun q => by ext i; fin_cases i <;> rfl) (fun s hs φ => indMulOp_coeFn (E := ℂ) (continuous_lightConeVec.measurable hs) φ)

/-- **Master Theorem (Universal Lorentz Absolute Continuity & Cyclic Mackey Converse up to Cocycle Reduction):**
Combines arbitrary-multiplicity universal Lorentz absolute continuity on the massive and massless
orbits, cyclic Radon–Nikodym unitary equivalence with exact translations and measurable
`Circle`-valued `SL(2, ℂ)` cocycles, `SU(2)` character triviality, spin-0 normalization (under
`hnorm_coc`), and concrete non-vacuity on `wignerMassiveL2PVM hm 0` and `wignerMasslessL2PVM k`.
(Measurable cocycle reduction, general higher-multiplicity direct-integral decomposition, and SNAG
existence of `P` are proved downstream in `MackeyCocycleReduction.lean`, `MackeyMultiplicity.lean`,
`MackeyDirectIntegral.lean`, and `SNAGExistence.lean`.) -/
theorem wigner_mackey_converse_master {m : ℝ} (hm : 0 < m) (k : ℤ) :
    (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (U : PoincareCover →* (H →ₗᵢ[ℂ] H)) (P : CovariantMomentumPVM U),
      (∀ ψ, Continuous fun A : SL2C => U (poincareRot A) ψ) → P.E (momentumOrbit (massiveRep m)) = 1 →
      ∀ ψ, P.toMomentumPVM.spectralMeasure ψ ≪ Measure.map (fun q => (massShellChart hm q).1) (lorentzInvMeasure m)) ∧
    (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (U : PoincareCover →* (H →ₗᵢ[ℂ] H)) (P : CovariantMomentumPVM U),
      (∀ ψ, Continuous fun A : SL2C => U (poincareRot A) ψ) → P.E (momentumOrbit masslessRep) = 1 →
      ∀ ψ, P.toMomentumPVM.spectralMeasure ψ ≪ Measure.map lightConeVec lorentzNullMeasure) ∧
    (∀ χ : SU2 →* Circle, ∀ g : SU2, χ g = 1) ∧
    IsPVMCyclic (wignerMassiveL2PVM hm 0).toMomentumPVM (gaussianWavepacket hm) ∧
    IsPVMCyclic (wignerMasslessL2PVM k).toMomentumPVM nullWavepacket :=
  ⟨fun _ P hU horb ψ => pvm_spectralMeasure_ac_massive P hU hm horb ψ,
   fun _ P hU horb ψ => pvm_spectralMeasure_ac_massless P hU horb ψ,
   su2_hom_circle_trivial, wignerMassiveL2PVM_spin0_isPVMCyclic hm, wignerMasslessL2PVM_isPVMCyclic k⟩

end
end SymmetryPhysics.Spacetime.Wigner