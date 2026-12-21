/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.General.MatrixLieExpSurj
import EverythingIsALie.CompactLie.E7.Connectedness

/-!
# Exponential Surjectivity, Path-Connectedness, and Maximal-Torus Conjugacy for Compact `E₇`

Applies `compact_unitary_subgroup_exp_surjective` and `compactE7_isConnected` to `CompactE7 ⊂ USp(56)`
to establish the full-group structural theorems unconditionally on all of `CompactE7`:
1. **Exponential Bridge & Lie-Algebra Maximality (`e7ExpMat_eq_normedSpace_exp`, `e7LieAlg_of_exp_mem`):**
   identifies `e7ExpMat X t` with `NormedSpace.exp (t • X.1)` and proves that every skew-Hermitian
   `56 × 56` matrix whose one-parameter exponential stays in `CompactE7` lies in `E7LieAlg`.
2. **Full-Group Exponential Surjectivity & Path-Connectedness (`e7Exp_surjective`, `compactE7_isPathConnected`):**
   every `g : CompactE7` satisfies `∃ X : E7LieAlg, e7Exp X 1 = g`.
3. **Unconditional Full-Group Maximal-Torus Conjugacy (`compactE7_maximal_torus_conjugacy`,
   `compactE7_maximal_torus_conjugacy_dominant`, `compactE7_conj_invariant_eq_iff_torus`):**
   every `g : CompactE7` is conjugate to `e7TorusAngle ψ` (with `ψ` dominant), so conjugation-invariant
   functions on `CompactE7` are uniquely determined on `T⁷`.
4. Concrete off-torus sanity checks (`e7FlipJ`, `e7SeventhRefl`) and
   `compact_e7_exp_and_torus_conjugacy_master`.
-/

namespace EverythingIsALie.CompactLie.E7Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.G2Group
open EverythingIsALie.CompactLie.F4Group EverythingIsALie.CompactLie.E6
open EverythingIsALie.CompactLie.E6Group EverythingIsALie.CompactLie.E6GUT
open EverythingIsALie.CompactLie.E7 EverythingIsALie.CompactLie.E7Group
open EverythingIsALie.CompactLie.E7Weyl EverythingIsALie.CompactLie.E7Lie
noncomputable section

/-! ### 1. Exponential Bridge `e7ExpMat = NormedSpace.exp` and Maximality `e7LieAlg_of_exp_mem` -/

private def e7ExpCLMRaw (X : Mat56C) (t : ℝ) : Vec56C →L[ℝ] Vec56C :=
  NormedSpace.exp (t • mat56CLM X)

private def e7ExpMatRaw (X : Mat56C) (t : ℝ) : Mat56C :=
  Matrix.of fun i j => e7ExpCLMRaw X t (Pi.single j 1) i

private lemma mat56CLM_one : mat56CLM (1 : Mat56C) = 1 := by
  ext v i; simp [mat56CLM_apply]

private lemma mat56CLM_smul (t : ℝ) (X : Mat56C) : t • mat56CLM X = mat56CLM (t • X) := by
  ext v i; simp [mat56CLM_apply, Matrix.smul_mulVec]

private lemma mat56CLM_pow (A : Mat56C) (n : ℕ) : (mat56CLM A) ^ n = mat56CLM (A ^ n) := by
  induction n with
  | zero => exact mat56CLM_one.symm
  | succ k ih => rw [pow_succ, pow_succ, ih, mat56CLM_mul]

private lemma e7ExpCLMRaw_zero (X : Mat56C) : e7ExpCLMRaw X 0 = 1 := by
  change NormedSpace.exp ((0 : ℝ) • mat56CLM X) = 1
  rw [show (0 : ℝ) • mat56CLM X = 0 from ContinuousLinearMap.ext fun v => by simp, NormedSpace.exp_zero]

private lemma e7ExpMatRaw_mulVec (X : Mat56C) (t : ℝ) (v : Vec56C) :
    e7ExpMatRaw X t *ᵥ v = e7ExpCLMRaw X t v := by
  have hcmul (c : ℂ) (w : Vec56C) : e7ExpCLMRaw X t (c • w) = c • e7ExpCLMRaw X t w := by
    let S : Vec56C →L[ℝ] Vec56C := ((c • LinearMap.id (R := ℂ) (M := Vec56C)).restrictScalars ℝ).toContinuousLinearMap
    have hcomm : Commute (t • mat56CLM X) S := ContinuousLinearMap.ext fun u => by
      change (t : ℝ) • (X *ᵥ (c • u)) = c • ((t : ℝ) • (X *ᵥ u))
      rw [Matrix.mulVec_smul]; ext i; simp [Complex.real_smul]; ring
    exact congrArg (fun f : Vec56C →L[ℝ] Vec56C => f w) hcomm.exp_left.eq
  have hv : v = ∑ j : Fin 56, v j • Pi.single j (1 : ℂ) := funext fun _ => by
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hv, map_sum]
  simp_rw [hcmul]
  funext i; simp only [e7ExpMatRaw, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm]

private lemma e7ExpMatRaw_eq_normedSpace_exp (X : Mat56C) (t : ℝ) :
    e7ExpMatRaw X t = NormedSpace.exp (t • X) := by
  have hsumR : HasSum (fun n : ℕ => (n.factorial : ℝ)⁻¹ • (t • mat56CLM X) ^ n) (e7ExpCLMRaw X t) := by
    simpa [e7ExpCLMRaw, NormedSpace.expSeries_apply_eq] using
      NormedSpace.expSeries_hasSum_exp (𝕂 := ℝ) (t • mat56CLM X)
  let ev : (Vec56C →L[ℝ] Vec56C) →+ Mat56C :=
    { toFun := fun L => Matrix.of fun i j => L (Pi.single j 1) i
      map_zero' := by ext i j; rfl
      map_add' := fun A B => by ext i j; rfl }
  have hev_cont : Continuous ev :=
    continuous_pi fun i => continuous_pi fun j =>
      (continuous_apply i).comp (ContinuousLinearMap.apply ℝ Vec56C (Pi.single j 1)).continuous
  have hmap : HasSum (fun n : ℕ => (n.factorial : ℚ)⁻¹ • (t • X) ^ n) (e7ExpMatRaw X t) := by
    have hm := hsumR.map ev hev_cont
    have hfn : (⇑ev ∘ fun n : ℕ => (n.factorial : ℝ)⁻¹ • (t • mat56CLM X) ^ n) =
        fun n : ℕ => (n.factorial : ℚ)⁻¹ • (t • X) ^ n := funext fun n => by
      change Matrix.of (fun i j => ((n.factorial : ℝ)⁻¹ • (t • mat56CLM X) ^ n) (Pi.single j 1) i) = _
      rw [mat56CLM_smul, mat56CLM_pow]
      ext i j
      simp [mat56CLM_apply, Rat.smul_def, Complex.real_smul]
    rwa [hfn] at hm
  rw [NormedSpace.exp_eq_tsum ℚ]; exact hmap.tsum_eq.symm

/-- Exact agreement between `e7ExpMat X t` and the matrix exponential `NormedSpace.exp (t • X.1)`. -/
theorem e7ExpMat_eq_normedSpace_exp (X : E7LieAlg) (t : ℝ) :
    e7ExpMat X t = NormedSpace.exp (t • X.1) :=
  e7ExpMatRaw_eq_normedSpace_exp X.1 t

/-- **Lie Algebra Maximality (`E7LieAlg`):** every skew-Hermitian `56 × 56` matrix whose
one-parameter exponential stays in `CompactE7` lies in `E7LieAlg`. -/
theorem e7LieAlg_of_exp_mem (X : Mat56C) (hskew : Xᴴ = -X)
    (hexp : ∀ t : ℝ, ∃ g ∈ CompactE7, g.1 = NormedSpace.exp (t • X)) : X ∈ E7LieAlg := by
  have hd (u : Vec56C) : HasDerivAt (fun s : ℝ => e7ExpCLMRaw X s u) (X *ᵥ u) 0 := by
    have h1 := (ContinuousLinearMap.apply ℝ Vec56C u).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_exp_smul_const' (mat56CLM X) 0)
    refine h1.congr_deriv ?_
    change (mat56CLM X * e7ExpCLMRaw X 0) u = X *ᵥ u
    rw [e7ExpCLMRaw_zero, mul_one]; rfl
  refine ⟨hskew, fun v w => ?_, fun v => ?_⟩
  · have hconst (s : ℝ) : freudSymp (e7ExpCLMRaw X s v) (e7ExpCLMRaw X s w) = freudSymp v w := by
      obtain ⟨g, hgE7, hgEq⟩ := hexp s
      rw [← e7ExpMatRaw_mulVec, ← e7ExpMatRaw_mulVec, e7ExpMatRaw_eq_normedSpace_exp, ← hgEq]
      exact hgE7.1 v w
    have hdv := hasDerivAt_pi.mp (hd v)
    have hdw := hasDerivAt_pi.mp (hd w)
    have hdot (f g : ℝ → Vec27C) (df dg : Vec27C)
        (hf : ∀ i : Fin 27, HasDerivAt (fun s => f s i) (df i) 0)
        (hg : ∀ i : Fin 27, HasDerivAt (fun s => g s i) (dg i) 0) :
        HasDerivAt (fun s => dotProduct (f s) (g s)) (dotProduct df (g 0) + dotProduct (f 0) dg) 0 := by
      simpa [dotProduct, Finset.sum_add_distrib] using
        HasDerivAt.fun_sum (u := Finset.univ) fun i _ => (hf i).mul (hg i)
    have hsymp_d : HasDerivAt (fun s => freudSymp (e7ExpCLMRaw X s v) (e7ExpCLMRaw X s w))
        (freudSymp (X *ᵥ v) w + freudSymp v (X *ᵥ w)) 0 := by
      have h1 := (hdv (freudEquiv (Sum.inl ()))).mul (hdw (freudEquiv (Sum.inr (Sum.inr (Sum.inr ())))))
      have h2 := (hdv (freudEquiv (Sum.inr (Sum.inr (Sum.inr ()))))).mul (hdw (freudEquiv (Sum.inl ())))
      have h3 := hdot (fun s => (toFreud56 (e7ExpCLMRaw X s v)).2.1) (fun s => (toFreud56 (e7ExpCLMRaw X s w)).2.2.1)
        (toFreud56 (X *ᵥ v)).2.1 (toFreud56 (X *ᵥ w)).2.2.1 (fun i => hdv (freudEquiv (Sum.inr (Sum.inl i))))
        (fun i => hdw (freudEquiv (Sum.inr (Sum.inr (Sum.inl i)))))
      have h4 := hdot (fun s => (toFreud56 (e7ExpCLMRaw X s v)).2.2.1) (fun s => (toFreud56 (e7ExpCLMRaw X s w)).2.1)
        (toFreud56 (X *ᵥ v)).2.2.1 (toFreud56 (X *ᵥ w)).2.1 (fun i => hdv (freudEquiv (Sum.inr (Sum.inr (Sum.inl i)))))
        (fun i => hdw (freudEquiv (Sum.inr (Sum.inl i))))
      refine (((h1.sub h2).add h3).sub h4).congr_deriv ?_
      simp only [e7ExpCLMRaw_zero, one_apply_eq_self, freudSymp, toFreud56]
      ring
    have hzero_d : HasDerivAt (fun s => freudSymp (e7ExpCLMRaw X s v) (e7ExpCLMRaw X s w)) 0 0 := by
      simpa [hconst] using hasDerivAt_const (0 : ℝ) (freudSymp v w)
    exact hsymp_d.unique hzero_d
  · have hconst (s : ℝ) : freudQuartic (e7ExpCLMRaw X s v) = freudQuartic v := by
      obtain ⟨g, hgE7, hgEq⟩ := hexp s
      rw [← e7ExpMatRaw_mulVec, e7ExpMatRaw_eq_normedSpace_exp, ← hgEq]
      exact hgE7.2 v
    have hq_d : HasDerivAt (fun s => freudQuartic (e7ExpCLMRaw X s v)) (freudQuarticDeriv v (X *ᵥ v)) 0 := by
      simpa [e7ExpCLMRaw_zero] using hasDerivAt_freudQuartic (hd v)
    have hzero_d : HasDerivAt (fun s => freudQuartic (e7ExpCLMRaw X s v)) 0 0 := by
      simpa [hconst] using hasDerivAt_const (0 : ℝ) (freudQuartic v)
    exact hq_d.unique hzero_d

/-! ### 2. Full-Group Exponential Surjectivity, Path-Connectedness, and Maximal-Torus Conjugacy -/

/-- **Unconditional Full-Group Exponential Surjectivity (`E₇`):** every element `g : CompactE7`
is the Lie exponential `e7Exp X 1` of some `X ∈ E7LieAlg`. -/
theorem e7Exp_surjective (g : CompactE7) : ∃ X : E7LieAlg, e7Exp X 1 = g := by
  obtain ⟨X, hXmem, hXeq⟩ := compact_unitary_subgroup_exp_surjective
    CompactE7 isClosed_compactE7 compactE7_isConnected.toPreconnectedSpace E7LieAlg
    (fun X hX => hX.1)
    (fun X hX t => ⟨(e7Exp ⟨X, hX⟩ t).1, (e7Exp ⟨X, hX⟩ t).2, e7ExpMat_eq_normedSpace_exp ⟨X, hX⟩ t⟩)
    e7LieAlg_of_exp_mem g
  refine ⟨⟨X, hXmem⟩, Subtype.ext <| Subtype.ext ?_⟩
  change e7ExpMat ⟨X, hXmem⟩ 1 = g.1.1
  rw [e7ExpMat_eq_normedSpace_exp, one_smul, hXeq]

/-- **Path-Connectedness of Compact `E₇`:** every element connects to `1` along `t ↦ e7Exp X t`. -/
theorem compactE7_isPathConnected : PathConnectedSpace CompactE7 := by
  refine ⟨⟨1⟩, fun a b => ?_⟩
  have h1 (g : CompactE7) : Joined (1 : CompactE7) g := by
    obtain ⟨X, rfl⟩ := e7Exp_surjective g
    exact ⟨{ toFun := fun t => e7Exp X t.1
             continuous_toFun := (continuous_e7Exp X).comp continuous_subtype_val
             source' := e7Exp_zero X
             target' := rfl }⟩
  exact (h1 a).symm.trans (h1 b)

/-- **Unconditional Full-Group Maximal-Torus Conjugacy (`E₇`):** every `g : CompactE7` is
`CompactE7`-conjugate to a torus element `e7TorusAngle ψ`. -/
theorem compactE7_maximal_torus_conjugacy (g : CompactE7) :
    ∃ (h : CompactE7) (ψ : Fin 7 → ℝ), h * g * h⁻¹ = e7TorusAngle ψ := by
  obtain ⟨X, rfl⟩ := e7Exp_surjective g
  exact e7_exp_exists_conj_torus X 1

/-- **Dominant-Chamber Maximal-Torus Conjugacy (`E₇`):** every `g : CompactE7` is
`CompactE7`-conjugate to `e7TorusAngle ψ` with `ψ` in the closed dominant `E₇` Weyl chamber. -/
theorem compactE7_maximal_torus_conjugacy_dominant (g : CompactE7) :
    ∃ (h : CompactE7) (ψ : Fin 7 → ℝ), IsDominantE7Cartan ψ ∧ h * g * h⁻¹ = e7TorusAngle ψ := by
  obtain ⟨X, rfl⟩ := e7Exp_surjective g
  obtain ⟨h, ψ, hdom, hAd⟩ := e7_exists_conj_dominant_cartan X
  exact ⟨h, ψ, hdom, by rw [e7Exp_conj, hAd, e7Exp_ofCartan_one]⟩

/-- **Class-Function Determination on `T⁷ ⊂ E₇`:** two conjugation-invariant functions on
`CompactE7` are equal everywhere if and only if they agree on `e7TorusAngle`. -/
theorem compactE7_conj_invariant_eq_iff_torus {α : Type*} (f₁ f₂ : CompactE7 → α)
    (h₁ : ∀ h g : CompactE7, f₁ (h * g * h⁻¹) = f₁ g)
    (h₂ : ∀ h g : CompactE7, f₂ (h * g * h⁻¹) = f₂ g) :
    (∀ g : CompactE7, f₁ g = f₂ g) ↔ (∀ ψ : Fin 7 → ℝ, f₁ (e7TorusAngle ψ) = f₂ (e7TorusAngle ψ)) := by
  constructor
  · intro hall ψ; exact hall (e7TorusAngle ψ)
  · intro hT g
    obtain ⟨h, ψ, hconj⟩ := compactE7_maximal_torus_conjugacy g
    rw [← h₁ h g, ← h₂ h g, hconj, hT ψ]

/-! ### 3. Concrete Off-Torus Sanity Checks and Master Summary Theorem -/

theorem e7FlipJ_not_in_torus : ∀ ψ : Fin 7 → ℝ, e7FlipJ ≠ e7TorusAngle ψ := by
  intro ψ h
  have hv := congrArg (fun g : CompactE7 => (toFreud56 (g.1.1 *ᵥ ofFreud56 (1, 0, 0, 0))).2.2.2) h
  rw [toFreud56_e7FlipJ_mulVec, toFreud56_ofFreud56] at hv
  have hT : (toFreud56 ((e7TorusAngle ψ).1.1 *ᵥ ofFreud56 (1, 0, 0, 0))).2.2.2 = 0 := by
    change (toFreud56 ((u1ToE7 (e7AngleToU1 ψ) * e6ToE7 (e6TorusAngle (e7AngleToE6 ψ))).1.1 *ᵥ ofFreud56 (1, 0, 0, 0))).2.2.2 = 0
    have hmul : (u1ToE7 (e7AngleToU1 ψ) * e6ToE7 (e6TorusAngle (e7AngleToE6 ψ))).1.1 =
        (u1ToE7 (e7AngleToU1 ψ)).1.1 * (e6ToE7 (e6TorusAngle (e7AngleToE6 ψ))).1.1 := rfl
    rw [hmul, ← Matrix.mulVec_mulVec]
    change (toFreud56 (blockFreud56 _ _ _ _ *ᵥ (blockFreud56 1 _ _ 1 *ᵥ ofFreud56 (1, 0, 0, 0)))).2.2.2 = 0
    rw [toFreud56_blockFreud56_mulVec, toFreud56_blockFreud56_mulVec, toFreud56_ofFreud56]; simp
  rw [hT] at hv; exact one_ne_zero hv

theorem e7SeventhRefl_not_in_torus : ∀ ψ : Fin 7 → ℝ, e7SeventhRefl ≠ e7TorusAngle ψ := by
  intro ψ h
  let v₀ : Vec56C := ofFreud56 (0, 0, Pi.single 1 1, 0)
  have hv := congrArg (fun g : CompactE7 => (toFreud56 (g.1.1 *ᵥ v₀)).1) h
  have h7 : (toFreud56 (e7SeventhRefl.1.1 *ᵥ v₀)).1 = 1 := by
    have hrow : ∀ c : Fin 56, e7SeventhReflMat 0 c = if (29 : Fin 56) = c then 1 else 0 := fun _ => rfl
    change (e7SeventhReflMat *ᵥ v₀) 0 = 1
    simp only [Matrix.mulVec, dotProduct, hrow, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    change v₀ (freudEquiv (Sum.inr (Sum.inr (Sum.inl 1)))) = 1
    change (toFreud56 v₀).2.2.1 1 = 1
    rw [show v₀ = ofFreud56 (0, 0, Pi.single 1 1, 0) from rfl, toFreud56_ofFreud56]; simp
  have hT : (toFreud56 ((e7TorusAngle ψ).1.1 *ᵥ v₀)).1 = 0 := by
    change (toFreud56 ((u1ToE7 (e7AngleToU1 ψ) * e6ToE7 (e6TorusAngle (e7AngleToE6 ψ))).1.1 *ᵥ v₀)).1 = 0
    have hmul : (u1ToE7 (e7AngleToU1 ψ) * e6ToE7 (e6TorusAngle (e7AngleToE6 ψ))).1.1 =
        (u1ToE7 (e7AngleToU1 ψ)).1.1 * (e6ToE7 (e6TorusAngle (e7AngleToE6 ψ))).1.1 := rfl
    rw [hmul, ← Matrix.mulVec_mulVec]
    change (toFreud56 (blockFreud56 _ _ _ _ *ᵥ (blockFreud56 1 _ _ 1 *ᵥ ofFreud56 (0, 0, Pi.single 1 1, 0)))).1 = 0
    rw [toFreud56_blockFreud56_mulVec, toFreud56_blockFreud56_mulVec, toFreud56_ofFreud56]; simp
  rw [h7, hT] at hv; exact one_ne_zero hv

/-- **Master Summary Theorem (Part 1):** unconditional connectedness, path-connectedness,
exponential surjectivity, full-group and dominant-chamber maximal-torus conjugacy, class-function
determination on `T⁷`, and concrete off-torus witnesses (`e7FlipJ`, `e7SeventhRefl`) for `CompactE7`. -/
theorem compact_e7_exp_and_torus_conjugacy_master :
    ConnectedSpace CompactE7 ∧
    PathConnectedSpace CompactE7 ∧
    (∀ g : CompactE7, ∃ X : E7LieAlg, e7Exp X 1 = g) ∧
    (∀ g : CompactE7, ∃ (h : CompactE7) (ψ : Fin 7 → ℝ), h * g * h⁻¹ = e7TorusAngle ψ) ∧
    (∀ g : CompactE7, ∃ (h : CompactE7) (ψ : Fin 7 → ℝ),
      IsDominantE7Cartan ψ ∧ h * g * h⁻¹ = e7TorusAngle ψ) ∧
    (∀ (f₁ f₂ : CompactE7 → ℂ),
      (∀ h g : CompactE7, f₁ (h * g * h⁻¹) = f₁ g) →
      (∀ h g : CompactE7, f₂ (h * g * h⁻¹) = f₂ g) →
      ((∀ g : CompactE7, f₁ g = f₂ g) ↔ (∀ ψ : Fin 7 → ℝ, f₁ (e7TorusAngle ψ) = f₂ (e7TorusAngle ψ)))) ∧
    ((∀ ψ : Fin 7 → ℝ, e7FlipJ ≠ e7TorusAngle ψ) ∧
      (∀ ψ : Fin 7 → ℝ, e7SeventhRefl ≠ e7TorusAngle ψ)) :=
  ⟨compactE7_isConnected, compactE7_isPathConnected, e7Exp_surjective,
   compactE7_maximal_torus_conjugacy, compactE7_maximal_torus_conjugacy_dominant,
   fun f₁ f₂ h₁ h₂ => compactE7_conj_invariant_eq_iff_torus f₁ f₂ h₁ h₂,
   ⟨e7FlipJ_not_in_torus, e7SeventhRefl_not_in_torus⟩⟩

end
end EverythingIsALie.CompactLie.E7Haar
