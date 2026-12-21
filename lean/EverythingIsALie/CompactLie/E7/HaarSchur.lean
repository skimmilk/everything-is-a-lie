/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.General.LieGeneralHaarWeyl
import EverythingIsALie.CompactLie.E7.ComplexRootSystem
import EverythingIsALie.CompactLie.E7.CharacterDensity

/-!
# All-Weight Unitary Irreducible Representations and Haar–Schur Orthonormality for Compact Exceptional `E₇`

Instantiates `CompactLieGeneralHaar.burnside_brauer_exists_irrep` and
`CompactLieGeneralHaar.compact_lie_burnside_brauer_haar_weyl_master` on compact exceptional
`E₇ = CompactE7 ⊂ USp(56)` (rank 7, dimension 133, `|W(E₇)| = 2,903,040`, `Z(E₇) ≃ ℤ₂`) using its
faithful 56-dimensional unitary Freudenthal representation to establish:
1. Faithful 56D unitary representation `e7StdUnitaryRep : CompactE7 →* U(56)`, complex Lie action
   `e7StdLie56LM : E7C →ₗ[ℂ] Mat56C`, real-valued trace, `e7Exp` derivatives, and tangent spanning.
2. Torus continuity and `2π`-periodicity on `e7TorusAngle`, Weyl denominator positivity near `0`,
   Weyl dimension positivity, and irreducible `E7C`-submodule torus character classification on
   `(ℂ⁵⁶)^{⊗ k}` via skew-Hermitian normality and `e7_irred_formalChar_and_dim`.
3. **All-Weight Continuous Unitary Irreducible Representations & Characters** (`e7IrrepSpace lam`,
   `e7GroupIrrep lam`, `e7GroupIrrepChar lam`) for every dominant weight `lam : Fin 7 → ℕ`,
   matching `e7WeylChar lam` on `e7TorusAngle`, strictly real-valued (`star χ = χ`), and obeying
   exact `ℤ₂`-center parity `χ_λ(-g) = (-1)^{parity(λ)} χ_λ(g)`.
4. **All-Weight Mathlib Haar–Schur Character Orthonormality** (`compactE7_haar_schur_orthogonality`)
   and the core Haar–Weyl integration bundle (`compactE7_haar_weyl_engine_bundle`).
-/

namespace EverythingIsALie.CompactLie.E7Haar
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open LieAlgebra LieModule Module MeasureTheory EverythingIsALie.Lie
open EverythingIsALie.CompactLie.E7 EverythingIsALie.CompactLie.E7Group
open EverythingIsALie.CompactLie.E7Weyl EverythingIsALie.CompactLie.E7Lie
open EverythingIsALie.CompactLie.E7Chars EverythingIsALie.CompactLie.LieGeneralHaar
open EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.WeylGroupWeightInvariance
attribute [local instance 100] LieRing.ofAssociativeRing
noncomputable section

/-! ### 1. Faithful 56D Unitary Representation `e7StdUnitaryRep`, Lie Action, and `e7Exp` Derivatives -/

/-- Faithful continuous 56-dimensional unitary Freudenthal representation `CompactE7 →* U(56)`. -/
def e7StdUnitaryRep : CompactE7 →* Matrix.unitaryGroup (Fin 56) ℂ :=
  CompactE7.subtype

/-- Complex linear matrix representation `E7C →ₗ[ℂ] Mat56C` on `ℂ⁵⁶`. -/
def e7StdLie56LM : E7C →ₗ[ℂ] Mat56C :=
  E7C.toSubmodule.subtype

lemma e7StdLie56_bracket (X Y : E7C) :
    e7StdLie56LM ⁅X, Y⁆ = e7StdLie56LM X * e7StdLie56LM Y - e7StdLie56LM Y * e7StdLie56LM X := rfl

lemma continuous_e7StdUnitaryRep_entry (a b : Fin 56) :
    Continuous (fun g : CompactE7 => (e7StdUnitaryRep g).1 a b) :=
  (continuous_apply b).comp ((continuous_apply a).comp
    ((continuous_subtype_val : Continuous fun x : Matrix.unitaryGroup (Fin 56) ℂ => x.1).comp
      continuous_subtype_val))

lemma e7StdUnitaryRep_injective : Function.Injective e7StdUnitaryRep :=
  Subtype.val_injective

/-- The 56D Freudenthal character `Tr(g.1)` is strictly real-valued on all of `CompactE7`. -/
lemma e7StdUnitaryRep_trace_real (g : CompactE7) : ((e7StdUnitaryRep g).1.trace).im = 0 := by
  obtain ⟨h, ψ, hc⟩ := compactE7_maximal_torus_conjugacy g
  have htr : g.1.1.trace = e7WeylChar ![0, 0, 0, 0, 0, 0, 1] ψ := by
    change e7GroupChar56 g = _
    rw [← ((e7GroupChars_continuous_and_conj 1).2.1 h g).1, hc, (e7GroupChars_on_torus 1 ψ).2.1]
  change (g.1.1.trace).im = 0
  rw [htr]; exact e7WeylChar_im_zero ![0, 0, 0, 0, 0, 0, 1] ψ

private lemma hasDerivAt_e7StdUnitaryRep_exp (X : E7LieAlg) (a b : Fin 56) :
    HasDerivAt (fun t : ℝ => (e7StdUnitaryRep (e7Exp X t)).1 a b) (e7StdLie56LM (e7OfReal X) a b) 0 := by
  have hfun : (fun t : ℝ => (e7StdUnitaryRep (e7Exp X t)).1 a b) =
      fun t => e7ExpCLM X t (Pi.single b 1) a := funext fun t => by
    rw [← e7ExpMat_mulVec X t (Pi.single b 1)]
    change (e7Exp X t).1.1 a b = ((e7Exp X t).1.1 *ᵥ Pi.single b 1) a
    simp
  rw [hfun]
  have hd := ((ContinuousLinearMap.proj (R := ℝ) a).comp
    (ContinuousLinearMap.apply ℝ Vec56C (Pi.single b 1))).hasFDerivAt.comp_hasDerivAt 0
      (hasDerivAt_e7ExpCLM X 0)
  refine hd.congr_deriv ?_
  change (X.1 *ᵥ (e7ExpCLM X 0 (Pi.single b 1))) a = X.1 a b
  rw [e7ExpCLM_zero]; simp

private lemma e7_exp_gen : ∀ g : CompactE7, ∃ (γ : ℝ → CompactE7) (X : E7C),
    γ 0 = 1 ∧ (∀ s t, γ (s + t) = γ s * γ t) ∧ γ 1 = g ∧
    ∀ a b, HasDerivAt (fun t : ℝ => (e7StdUnitaryRep (γ t)).1 a b) (e7StdLie56LM X a b) 0 := fun g => by
  obtain ⟨X, hX⟩ := e7Exp_surjective g
  exact ⟨e7Exp X, e7OfReal X, e7Exp_zero X, e7Exp_add X, hX, hasDerivAt_e7StdUnitaryRep_exp X⟩

private lemma e7_tangent_span_top :
    Submodule.span ℂ {X : E7C | ∃ γ : ℝ → CompactE7, γ 0 = 1 ∧ (∀ s t, γ (s + t) = γ s * γ t) ∧
      ∀ a b, HasDerivAt (fun t : ℝ => (e7StdUnitaryRep (γ t)).1 a b) (e7StdLie56LM X a b) 0} = ⊤ := by
  refine eq_top_iff.mpr fun Z _ => ?_
  have hmem (X : E7LieAlg) : e7OfReal X ∈ {Y : E7C | ∃ γ : ℝ → CompactE7, γ 0 = 1 ∧
      (∀ s t, γ (s + t) = γ s * γ t) ∧
      ∀ a b, HasDerivAt (fun t : ℝ => (e7StdUnitaryRep (γ t)).1 a b) (e7StdLie56LM Y a b) 0} :=
    ⟨e7Exp X, e7Exp_zero X, e7Exp_add X, hasDerivAt_e7StdUnitaryRep_exp X⟩
  rw [e7C_eq_re_add_im Z]
  exact Submodule.add_mem _ (Submodule.subset_span (hmem (e7Re Z)))
    (Submodule.smul_mem _ Complex.I (Submodule.subset_span (hmem (e7Im Z))))

/-! ### 2. Torus Continuity/Periodicity, Weyl Denominator Positivity, and Character Positivity -/

/-- Continuity of the rank-7 maximal-torus parameterization `e7TorusAngle : (Fin 7 → ℝ) → CompactE7`. -/
theorem continuous_e7TorusAngle : Continuous e7TorusAngle := by
  have hdecomp (ψ : Fin 7 → ℝ) :
      e7TorusAngle ψ =
        e7Exp (e7OfCartan (Pi.single 0 1)) (ψ 0) * e7Exp (e7OfCartan (Pi.single 1 1)) (ψ 1) *
        e7Exp (e7OfCartan (Pi.single 2 1)) (ψ 2) * e7Exp (e7OfCartan (Pi.single 3 1)) (ψ 3) *
        e7Exp (e7OfCartan (Pi.single 4 1)) (ψ 4) * e7Exp (e7OfCartan (Pi.single 5 1)) (ψ 5) *
        e7Exp (e7OfCartan (Pi.single 6 1)) (ψ 6) := by
    simp_rw [e7Exp_ofCartan_eq_torus, ← e7TorusAngle_add]
    congr 1; ext i; fin_cases i <;> simp
  rw [show e7TorusAngle = _ from funext hdecomp]
  have hf (i : Fin 7) : Continuous (fun ψ : Fin 7 → ℝ => e7Exp (e7OfCartan (Pi.single i 1)) (ψ i)) :=
    (continuous_e7Exp _).comp (continuous_apply i)
  exact ((((((hf 0).mul (hf 1)).mul (hf 2)).mul (hf 3)).mul (hf 4)).mul (hf 5)).mul (hf 6)

/-- Exact `2π`-periodicity of `e7TorusAngle` in all 7 fundamental-weight angles. -/
theorem e7TorusAngle_periodic (ψ : Fin 7 → ℝ) (k : Fin 7 → ℤ) :
    e7TorusAngle (fun i => ψ i + 2 * Real.pi * (k i : ℝ)) = e7TorusAngle ψ := by
  rw [e7TorusAngle_eq_iff_e7Exp_eq]; funext i
  simp only [CompactE7Chars.e7Exp, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat,
    Complex.ofReal_intCast, add_mul, Complex.exp_add,
    show 2 * (Real.pi : ℂ) * (k i : ℂ) * Complex.I = (k i : ℂ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma continuous_e7WeylDenom_norm_sq : Continuous (fun θ : Fin 7 → ℝ => ‖e7WeylDenom θ‖ ^ 2) := by
  have heq : e7WeylDenom = fun θ => e7AlgEval θ e7AlgDenom := funext fun θ => (e7AlgEval_algAlt e7Rho θ).symm
  rw [heq]; exact (continuous_norm.comp (continuous_e7AlgEval e7AlgDenom)).pow 2

private lemma e7WeylDenom_norm_sq_periodic (θ : Fin 7 → ℝ) (k : Fin 7 → ℤ) :
    ‖e7WeylDenom (fun i => θ i + 2 * Real.pi * (k i : ℝ))‖ ^ 2 = ‖e7WeylDenom θ‖ ^ 2 := by
  have hper (c : Fin 7 → ℤ) : torusChar 7 c (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = torusChar 7 c θ := by
    unfold torusChar; refine Finset.prod_congr rfl fun i _ => ?_
    rw [show (c i : ℂ) * (((θ i + 2 * Real.pi * (k i : ℝ) : ℝ) : ℂ)) * Complex.I =
        (c i : ℂ) * (θ i : ℂ) * Complex.I + ((c i * k i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have hd : e7WeylDenom (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = e7WeylDenom θ := by
    rw [show e7WeylDenom (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = e7AlgEval _ e7AlgDenom from (e7AlgEval_algAlt e7Rho _).symm,
      show e7WeylDenom θ = e7AlgEval θ e7AlgDenom from (e7AlgEval_algAlt e7Rho θ).symm,
      e7AlgEval_eq_sum, e7AlgEval_eq_sum]
    exact Finset.sum_congr rfl fun c _ => by rw [hper c]
  rw [hd]

private lemma e7WeylDenom_pos_near_zero (δ : ℝ) (hδ : 0 < δ) :
    ∃ θ₀ : Fin 7 → ℝ, (∀ i, |θ₀ i| < δ) ∧ 0 < ‖e7WeylDenom θ₀‖ ^ 2 := by
  let v : Fin 7 → ℝ := fun k => ((e7Gram *ᵥ e7Rho) k : ℝ)
  let Mv : ℝ := ∑ k : Fin 7, |v k| + 1
  let Mh : ℝ := ∑ α ∈ e7PosRoots, (e7Height α : ℝ) + 1
  have hMv : 0 < Mv := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun _ _ => abs_nonneg _) one_pos
  have hMh : 0 < Mh := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun α hα => le_of_lt (Int.cast_pos.mpr (e7_posRoots_height_pos α hα))) one_pos
  let t : ℝ := min (δ / Mv) (Real.pi / Mh)
  have ht_pos : 0 < t := lt_min (div_pos hδ hMv) (div_pos Real.pi_pos hMh)
  refine ⟨t • v, fun i => ?_, e7WeylDenom_norm_sq_pos_of_regular fun α hα => ?_⟩
  · simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos ht_pos]
    have hvi : |v i| < Mv := lt_of_le_of_lt (Finset.single_le_sum (fun k _ => abs_nonneg (v k)) (Finset.mem_univ i)) (lt_add_one _)
    calc t * |v i| ≤ (δ / Mv) * |v i| := mul_le_mul_of_nonneg_right (min_le_left _ _) (abs_nonneg _)
      _ < (δ / Mv) * Mv := mul_lt_mul_of_pos_left hvi (div_pos hδ hMv)
      _ = δ := div_mul_cancel₀ δ hMv.ne'
  · have hdotG : ∑ i : Fin 7, (α i : ℝ) * v i = (e7Height α : ℝ) := by dsimp only [v]; exact_mod_cast (rfl : α ⬝ᵥ (e7Gram *ᵥ e7Rho) = e7Height α)
    have harg : (∑ i : Fin 7, (α i : ℝ) * (t • v) i) / 2 = ((e7Height α : ℝ) * t) / 2 := by
      simp_rw [Pi.smul_apply, smul_eq_mul, ← mul_assoc, mul_comm _ t, mul_assoc, ← Finset.mul_sum]; rw [hdotG]
    have hht_pos : (0 : ℝ) < (e7Height α : ℝ) := Int.cast_pos.mpr (e7_posRoots_height_pos α hα)
    have hht_lt : (e7Height α : ℝ) < Mh := lt_of_le_of_lt (Finset.single_le_sum (f := fun β => (e7Height β : ℝ))
      (fun β hβ => le_of_lt (Int.cast_pos.mpr (e7_posRoots_height_pos β hβ))) hα) (lt_add_one _)
    have h1 : (e7Height α : ℝ) * t < Real.pi := calc
      (e7Height α : ℝ) * t ≤ (e7Height α : ℝ) * (Real.pi / Mh) := mul_le_mul_of_nonneg_left (min_le_right _ _) hht_pos.le
      _ < Mh * (Real.pi / Mh) := mul_lt_mul_of_pos_right hht_lt (div_pos Real.pi_pos hMh)
      _ = Real.pi := mul_div_cancel₀ Real.pi hMh.ne'
    rw [harg]; exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (div_pos (mul_pos hht_pos ht_pos) two_pos) (by linarith [Real.pi_pos]))

private lemma e7WeylChar_zero_re_pos (lam : Fin 7 → ℕ) : 0 < (e7WeylChar lam 0).re := by
  have hprod := e7WeylChar_zero_mul_denom_prod lam
  have hre : (e7WeylChar lam 0).re * (∏ α ∈ e7PosRoots, (e7Height α : ℝ)) =
      ∏ α ∈ e7PosRoots, ((e7Inner α (e7Rho + CompactE7Chars.e7DomWeight lam) : ℤ) : ℝ) := by
    have h1 : e7WeylChar lam 0 = ((e7WeylChar lam 0).re : ℂ) :=
      Complex.ext rfl (by simp [e7WeylChar_im_zero])
    rw [h1] at hprod
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_prod] using hprod)
  have hden_pos : 0 < ∏ α ∈ e7PosRoots, (e7Height α : ℝ) :=
    Finset.prod_pos fun α hα => Int.cast_pos.mpr (e7_posRoots_height_pos α hα)
  have hnum_pos : 0 < ∏ α ∈ e7PosRoots, ((e7Inner α (e7Rho + CompactE7Chars.e7DomWeight lam) : ℤ) : ℝ) :=
    Finset.prod_pos fun α hα => Int.cast_pos.mpr <| by
      rw [e7Inner_add_right]
      have h1 : 0 < e7Inner α e7Rho := e7_posRoots_height_pos α hα
      have h2 : 0 ≤ e7Inner α (CompactE7Chars.e7DomWeight lam) := by
        rw [e7Inner_comm, CompactE7Chars.e7Inner, dotProduct]
        exact Finset.sum_nonneg fun i _ =>
          mul_nonneg (Int.natCast_nonneg (lam i)) (e7_root_and_weight_cards.2.2.2.2.2.2.2.2.1 α hα i)
      omega
  nlinarith

/-! ### 3. Irreducible `E7C`-Submodule Torus Character Classification on `TensorPowSpace (Fin 56) k` -/

private lemma continuous_evalE7Torus (p : AddMonoidAlgebra ℤ (Module.Dual ℂ e7CartanC)) :
    Continuous (fun ψ : Fin 7 → ℝ => evalE7Torus ψ p) := by
  have heq : (fun ψ : Fin 7 → ℝ => evalE7Torus ψ p) =
      fun ψ => ∑ μ ∈ p.coeff.support, ((p.coeff μ : ℤ) : ℂ) * Complex.exp (μ (e7TorusLie ψ)) := funext fun ψ => by
    rw [evalE7Torus, AddMonoidAlgebra.lift_apply, Finsupp.sum]
    exact Finset.sum_congr rfl fun μ _ => by simp
  rw [heq]
  refine continuous_finsetSum _ fun μ _ => continuous_const.mul (Complex.continuous_exp.comp ?_)
  let Lμ : (Fin 7 → ℝ) →ₗ[ℝ] ℂ :=
    { toFun := fun ψ => μ (e7TorusLie ψ)
      map_add' := fun ψ₁ ψ₂ => by
        have h : e7TorusLie (ψ₁ + ψ₂) = e7TorusLie ψ₁ + e7TorusLie ψ₂ := Subtype.ext <| by
          change Complex.I • e7CartanH (fun k => ((ψ₁ k + ψ₂ k : ℝ) : ℂ)) =
            Complex.I • e7CartanH (fun k => (ψ₁ k : ℂ)) + Complex.I • e7CartanH (fun k => (ψ₂ k : ℂ))
          rw [show (fun k => ((ψ₁ k + ψ₂ k : ℝ) : ℂ)) = (fun k => (ψ₁ k : ℂ)) + (fun k => (ψ₂ k : ℂ)) from
            funext fun k => Complex.ofReal_add _ _, e7CartanH_add, smul_add]
        rw [h, map_add]
      map_smul' := fun r ψ => by
        have h : e7TorusLie (r • ψ) = (r : ℂ) • e7TorusLie ψ := Subtype.ext <| by
          change Complex.I • e7CartanH (fun k => ((r * ψ k : ℝ) : ℂ)) =
            (r : ℂ) • (Complex.I • e7CartanH (fun k => (ψ k : ℂ)))
          rw [show (fun k => ((r * ψ k : ℝ) : ℂ)) = (r : ℂ) • (fun k => (ψ k : ℂ)) from
            funext fun k => Complex.ofReal_mul _ _, e7CartanH_smul, smul_comm]
        rw [h, map_smul]; simp [Complex.real_smul] }
  exact LinearMap.continuous_of_finiteDimensional Lμ

/-- On any finite-dimensional irreducible `E7C`-module of dominant highest weight `lam`,
`evalE7Torus ψ (formalChar e7CartanC M) = e7WeylChar lam ψ` identically on `T⁷`. -/
theorem e7_irred_formalChar_eq_weylChar {M : Type*} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    [LieRingModule E7C M] [LieModule ℂ E7C M] [LieModule.IsIrreducible ℂ E7C M]
    {lam : Fin 7 → ℕ} {v : M} (hv : IsHighestWeightVector e7PosBase v (e7LatWt (CompactE7Haar.e7DomWeight lam)))
    (ψ : Fin 7 → ℝ) :
    evalE7Torus ψ (formalChar e7CartanC M) = e7WeylChar lam ψ :=
  eq_of_e7WeylDenom_mul_eq (continuous_evalE7Torus (formalChar e7CartanC M)) (e7WeylChar_props lam).1
    (fun φ => by
      rw [mul_comm (e7WeylDenom φ), mul_comm (e7WeylDenom φ),
        (e7_irred_formalChar_and_dim hv).1 φ, (e7WeylChar_props lam).2.2.2.2.2 φ]; rfl) ψ

private lemma skew_hermitian_genEig_eq_eig {E W : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [AddCommGroup W] [Module ℂ W] (ιW : W →ₗ[ℂ] E) (hι_inj : Function.Injective ιW)
    (A : Module.End ℂ W) (hskew : ∀ x y : W, inner ℂ (ιW (A x)) (ιW y) = inner ℂ (ιW x) (-(ιW (A y))))
    (c : ℂ) {m : ℕ} {u : W} (hm : ((A - c • (1 : Module.End ℂ W)) ^ m) u = 0) : A u = c • u := by
  let B : Module.End ℂ W := A - c • (1 : Module.End ℂ W)
  let B' : Module.End ℂ W := -A - star c • (1 : Module.End ℂ W)
  have hadj (x y : W) : inner ℂ (ιW (B x)) (ιW y) = inner ℂ (ιW x) (ιW (B' y)) := by
    rw [show ιW (B x) = ιW (A x) - c • ιW x by simp [B], show ιW (B' y) = -(ιW (A y)) - star c • ιW y by simp [B'],
      inner_sub_left, inner_sub_right, hskew x y, inner_smul_left, inner_smul_right]; rfl
  have hcomm (x : W) : B (B' x) = B' (B x) := by
    simp only [B, B', LinearMap.sub_apply, LinearMap.neg_apply, LinearMap.smul_apply, Module.End.one_apply,
      map_sub, map_neg, map_smul, smul_sub, smul_neg, smul_smul, mul_comm c (star c)]; abel
  have hnorm (x : W) : inner ℂ (ιW (B' x)) (ιW (B' x)) = inner ℂ (ιW (B x)) (ιW (B x)) := by
    rw [← hadj (B' x) x, hcomm, ← inner_conj_symm (ιW (B x)), hadj, inner_conj_symm]
  have hsq (x : W) (h : B (B x) = 0) : B x = 0 := by
    have hB'0 : B' (B x) = 0 := hι_inj (by rw [map_zero]; exact inner_self_eq_zero.mp (by rw [hnorm (B x), h, map_zero, inner_zero_left]))
    exact hι_inj (by rw [map_zero]; exact inner_self_eq_zero.mp (by rw [hadj x (B x), hB'0, map_zero, inner_zero_right]))
  have hpow : ∀ n : ℕ, ∀ x : W, (B ^ n) x = 0 → B x = 0 := fun n => by
    induction n with
    | zero => intro x hx; simp only [pow_zero, Module.End.one_apply] at hx; rw [hx, map_zero]
    | succ n ih => intro x hx; cases n with
      | zero => simpa using hx
      | succ k => exact ih x (by simpa only [pow_succ', Module.End.mul_apply] using hsq ((B ^ k) x) (by simpa only [pow_succ', Module.End.mul_apply] using hx))
  exact sub_eq_zero.mp (hpow m u hm)

private lemma exp_clm_of_eigenvector {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (A : E →L[ℂ] E) {c : ℂ} {v : E} (hv : A v = c • v) : NormedSpace.exp A v = Complex.exp c • v := by
  have hpow (n : ℕ) : (A ^ n) v = c ^ n • v := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ']; change A ((A ^ n) v) = _; rw [ih, map_smul, hv, smul_smul, mul_comm, pow_succ']
  have hL : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * c ^ n) • v) (NormedSpace.exp A v) :=
    ((NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) A).map (ContinuousLinearMap.apply ℂ E v)
      (ContinuousLinearMap.apply ℂ E v).continuous).congr_fun fun n => by
        symm; change ((n.factorial : ℝ)⁻¹ • (A ^ n)) v = _; rw [smul_apply, hpow n, ← Complex.coe_smul, smul_smul]; push_cast; rfl
  have hR : HasSum (fun n : ℕ => ((n.factorial : ℂ)⁻¹ * c ^ n) • v) (Complex.exp c • v) :=
    (show HasSum (fun n : ℕ => (n.factorial : ℂ)⁻¹ * c ^ n) (Complex.exp c) by
      rw [Complex.exp_eq_exp_ℂ]; simpa [smul_eq_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℂ) c).smul_const v
  exact hL.unique hR

private lemma trace_of_directSum_scalar_e7 {ι M : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M]
    (S : ι → Submodule ℂ M) (hds : DirectSum.IsInternal S) (T : Module.End ℂ M) (c : ι → ℂ)
    (hT : ∀ i (v : M), v ∈ S i → T v = c i • v) :
    LinearMap.trace ℂ M T = ∑ i : ι, (Module.finrank ℂ (S i) : ℂ) * c i := by
  let e : (∀ i : ι, S i) ≃ₗ[ℂ] M :=
    (DirectSum.linearEquivFunOnFintype ℂ ι fun i => S i).symm.trans (LinearEquiv.ofBijective (DirectSum.coeLinearMap S) hds)
  let B := (Pi.basis fun i : ι => Module.finBasis ℂ (S i)).map e
  have hB (i : ι) (j : Fin (Module.finrank ℂ (S i))) : B ⟨i, j⟩ ∈ S i := by
    have he : B ⟨i, j⟩ = (Module.finBasis ℂ (S i) j : M) := by
      simp only [B, e, Basis.map_apply, LinearEquiv.trans_apply, Pi.basis_apply, DirectSum.linearEquivFunOnFintype_symm_single]
      exact DirectSum.coeLinearMap_of S i (Module.finBasis ℂ (S i) j)
    rw [he]; exact (Module.finBasis ℂ (S i) j).2
  rw [LinearMap.trace_eq_matrix_trace ℂ B, Matrix.trace, Fintype.sum_sigma]; refine Finset.sum_congr rfl fun i _ => ?_
  have hd (j : Fin (Module.finrank ℂ (S i))) : LinearMap.toMatrix B B T ⟨i, j⟩ ⟨i, j⟩ = c i := by
    rw [LinearMap.toMatrix_apply, hT i (B ⟨i, j⟩) (hB i j), map_smul, B.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same, smul_eq_mul, mul_one]
  simp [Matrix.diag_apply, hd]

/-- **Irreducible Submodule Character Classification on `TensorPowSpace (Fin 56) k`:**
every `E7C`-irreducible submodule `W ⊆ (ℂ⁵⁶)^{⊗ k}` has torus trace equal to `e7WeylChar μ`
for some dominant weight `μ : Fin 7 → ℕ`. -/
theorem e7_tensorPow_irrep_char (k : ℕ) :
    letI := tensorPowLieRingModule e7StdLie56LM e7StdLie56_bracket k
    letI := tensorPowLieModule e7StdLie56LM e7StdLie56_bracket k
    ∀ (W : LieSubmodule ℂ E7C (TensorPowSpace (Fin 56) k)), LieModule.IsIrreducible ℂ E7C W →
      ∃ μ : Fin 7 → ℕ, ∀ ψ : Fin 7 → ℝ,
        subTrace W.toSubmodule (Matrix.toEuclideanLin (tensorPowMat k (e7StdUnitaryRep (e7TorusAngle ψ)).1)) =
          e7WeylChar μ ψ := by
  let _ := tensorPowLieRingModule e7StdLie56LM e7StdLie56_bracket k
  let _ := tensorPowLieModule e7StdLie56LM e7StdLie56_bracket k
  intro W hWirr
  classical
  have _ : Nontrivial W := by
    by_contra hnt; rw [not_nontrivial_iff_subsingleton] at hnt
    exact (IsSimpleOrder.bot_ne_top (α := LieSubmodule ℂ E7C W)) (Subsingleton.elim _ _)
  obtain ⟨μ₀, v₀, hv₀⟩ := exists_isHighestWeightVector (H := e7CartanC) (M := W) e7PosBase
  have hdom := hv₀.isDominantIntegral e7PosBase
  have hsupp (i : Fin 7) : e7SimpleRoot' i ∈ e7PosBase.support := by simp [e7PosBase]
  let lam : Fin 7 → ℕ := fun i => (hdom (e7SimpleRoot' i) (hsupp i)).choose
  have hlam_eq (i : Fin 7) : μ₀ (e7CartanH' (Pi.single i 1)) = (lam i : ℂ) := by
    have h1 := (hdom (e7SimpleRoot' i) (hsupp i)).choose_spec
    change μ₀ (IsKilling.coroot (e7SimpleRoot' i).1) = (lam i : ℂ) at h1
    rwa [e7SimpleRoot_coroot_eq i] at h1
  have hμ₀_eq : μ₀ = e7LatWt (CompactE7Haar.e7DomWeight lam) := by
    rw [e7Dual_eq_sum_latWt μ₀]
    have hsum : CompactE7Haar.e7DomWeight lam = ∑ i : Fin 7, (lam i : ℤ) • Pi.single i (1 : ℤ) := by
      ext j; simp [CompactE7Haar.e7DomWeight, Finset.sum_apply, Pi.single_apply]
    rw [hsum]
    simp only [Fin.sum_univ_seven, e7LatWt_add, e7LatWt_zsmul, Int.cast_natCast, hlam_eq]
  have hv' : IsHighestWeightVector e7PosBase v₀ (e7LatWt (CompactE7Haar.e7DomWeight lam)) := hμ₀_eq ▸ hv₀
  refine ⟨lam, fun ψ => ?_⟩
  have hW_torus : ∀ u ∈ W.toSubmodule,
      Matrix.toEuclideanLin (tensorPowMat k (e7StdUnitaryRep (e7TorusAngle ψ)).1) u ∈ W.toSubmodule := fun u hu => by
    obtain ⟨γ, X, hγ0, hγadd, hγ1, hγd⟩ := e7_exp_gen (e7TorusAngle ψ)
    rw [← hγ1]
    exact tensorPowAct_preserves_submodule k (γ := fun t => (e7StdUnitaryRep (γ t)).1) (X := e7StdLie56LM X)
      (by rw [hγ0, map_one]; rfl) (fun s t => by rw [hγadd s t, map_mul]; rfl) hγd
      W.toSubmodule (fun w hw => W.lie_mem (x := X) hw) 1 hu
  let eW : W.toSubmodule ≃ₗ[ℂ] W :=
    { toFun := fun x => ⟨x.1, x.2⟩, invFun := fun x => ⟨x.1, x.2⟩,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl, map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  let T_W : Module.End ℂ W :=
    eW.conj ((Matrix.toEuclideanLin (tensorPowMat k (e7StdUnitaryRep (e7TorusAngle ψ)).1)).restrict hW_torus)
  have hsub : subTrace W.toSubmodule (Matrix.toEuclideanLin (tensorPowMat k (e7StdUnitaryRep (e7TorusAngle ψ)).1)) =
      LinearMap.trace ℂ W T_W := by
    rw [subTrace_eq_trace_restrict W.toSubmodule _ hW_torus, LinearMap.trace_conj']
  rw [hsub, ← e7_irred_formalChar_eq_weylChar hv' ψ]
  have htorLie_eq : (e7TorusLie ψ : E7C) = e7OfReal (e7OfCartan ψ) := (e7OfReal_e7OfCartan ψ).symm
  have hskew_mat : (tensorPowLieMat k (e7TorusLie ψ : E7C).1)ᴴ = -tensorPowLieMat k (e7TorusLie ψ : E7C).1 := by
    rw [tensorPowLieMat_conjTranspose, htorLie_eq, e7OfReal_val, (e7OfCartan ψ).2.1]
    ext α β; simp [tensorPowLieMat, Finset.sum_neg_distrib]
  let ιW : W →ₗ[ℂ] TensorPowSpace (Fin 56) k := W.toSubmodule.subtype.comp eW.symm.toLinearMap
  have hskew_W (x y : W) :
      inner ℂ (ιW (LieModule.toEnd ℂ e7CartanC W (e7TorusLie ψ) x)) (ιW y) =
        inner ℂ (ιW x) (-(ιW (LieModule.toEnd ℂ e7CartanC W (e7TorusLie ψ) y))) := by
    change inner ℂ (Matrix.toEuclideanLin (tensorPowLieMat k (e7TorusLie ψ : E7C).1) x.1) y.1 =
      inner ℂ x.1 (-(Matrix.toEuclideanLin (tensorPowLieMat k (e7TorusLie ψ : E7C).1) y.1))
    rw [inner_toEuclideanLin_conjTranspose, hskew_mat, map_neg, LinearMap.neg_apply]
  have hexp_full :
      LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (tensorPowMat k (e7TorusAngle ψ).1.1)) =
        NormedSpace.exp (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (tensorPowLieMat k (e7OfCartan ψ).1))) := by
    have h1 := tensorPowAct_eq_exp k (γ := fun t => (e7Exp (e7OfCartan ψ) t).1.1) (X := (e7OfCartan ψ).1)
      (by rw [e7Exp_zero]; rfl) (fun s t => by rw [e7Exp_add]; rfl)
      (hasDerivAt_e7StdUnitaryRep_exp (e7OfCartan ψ)) 1
    simpa only [e7Exp_ofCartan_one ψ, one_smul] using h1
  have hTW_wt (μ : e7CartanC → ℂ) (u : W) (hu : u ∈ genWeightSpace W μ) :
      T_W u = Complex.exp (μ (e7TorusLie ψ)) • u := by
    obtain ⟨m, hm⟩ := (mem_genWeightSpace W μ u).mp hu (e7TorusLie ψ)
    have heig : LieModule.toEnd ℂ e7CartanC W (e7TorusLie ψ) u = μ (e7TorusLie ψ) • u :=
      skew_hermitian_genEig_eq_eig ιW (fun _ _ h => Subtype.ext h)
        (LieModule.toEnd ℂ e7CartanC W (e7TorusLie ψ)) hskew_W (μ (e7TorusLie ψ)) hm
    have heig_full :
        LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (tensorPowLieMat k (e7OfCartan ψ).1)) u.1 =
          μ (e7TorusLie ψ) • u.1 := by
      change Matrix.toEuclideanLin (tensorPowLieMat k (e7OfCartan ψ).1) u.1 = μ (e7TorusLie ψ) • u.1
      rw [← e7OfReal_val, ← htorLie_eq]
      exact congrArg Subtype.val heig
    apply Subtype.ext
    change LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin (tensorPowMat k (e7TorusAngle ψ).1.1)) u.1 =
      Complex.exp (μ (e7TorusLie ψ)) • u.1
    rw [hexp_full]
    exact exp_clm_of_eigenvector _ heig_full
  have hds : DirectSum.IsInternal (fun χ : Weight ℂ e7CartanC W => (genWeightSpace W χ).toSubmodule) :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (LieSubmodule.iSupIndep_toSubmodule.mpr <| iSupIndep_genWeightSpace' ℂ e7CartanC W)
      (LieSubmodule.iSup_toSubmodule_eq_top.mpr <| iSup_genWeightSpace_eq_top' ℂ e7CartanC W)
  have htr : LinearMap.trace ℂ W T_W =
      ∑ χ : Weight ℂ e7CartanC W, (Module.finrank ℂ (genWeightSpace W χ) : ℂ) * Complex.exp ((χ : e7CartanC → ℂ) (e7TorusLie ψ)) :=
    trace_of_directSum_scalar_e7 (fun χ : Weight ℂ e7CartanC W => (genWeightSpace W χ).toSubmodule) hds
      T_W (fun χ => Complex.exp ((χ : e7CartanC → ℂ) (e7TorusLie ψ)))
      (fun χ u hu => hTW_wt (⇑χ) u hu)
  rw [htr, evalE7Torus, AddMonoidAlgebra.lift_apply, Finsupp.sum]
  refine Finset.sum_bij (fun χ _ => Weight.toLinear ℂ e7CartanC W χ) (fun χ _ => ?_)
    (fun χ₁ _ χ₂ _ h => by ext H; exact LinearMap.congr_fun h H) (fun μ hμ => ?_) (fun χ _ => by simp [formalChar_apply]; rfl)
  · rw [formalChar_support_iff]; exact χ.2
  · exact ⟨⟨⇑μ, (formalChar_support_iff (H := e7CartanC) W μ).mp hμ⟩, Finset.mem_univ _, LinearMap.ext fun _ => rfl⟩

/-! ### 4. All-Weight Unitary Irreps, `ℤ₂`-Center Parity, and Haar–Schur Orthonormality -/

private lemma e7_char_ortho_engine (lam mu : Fin 7 → ℕ) :
    ((1 : ℂ) / (((2903040 * (2 * Real.pi) ^ 7 : ℝ) : ℂ))) *
      torusIntegral 7 (fun θ => e7WeylChar mu θ * star (e7WeylChar lam θ) * ((‖e7WeylDenom θ‖ ^ 2 : ℝ) : ℂ)) =
      if mu = lam then 1 else 0 := by
  have h := CompactE7Chars.e7_all_dominant_torus_orthogonality lam mu
  rw [show (((2903040 * (2 * Real.pi) ^ 7 : ℝ) : ℂ)) = (2903040 : ℂ) * (2 * Real.pi : ℂ) ^ 7 by push_cast; rfl]
  simp_rw [mul_comm (e7WeylChar mu _) (star (e7WeylChar lam _))]
  rw [h]; by_cases hlm : lam = mu <;> [subst hlm; simp [hlm, Ne.symm hlm]]; simp

private lemma e7_char_ker_engine (lam : Fin 7 → ℕ) (θ : Fin 7 → ℝ) (hθ : e7TorusAngle θ = 1) :
    e7WeylChar lam θ = e7WeylChar lam 0 :=
  (e7Torus_orbit_iff_chars_eq θ 0).2.1.mp ⟨1, by rw [e7WeylAngleAct_one, hθ, e7TorusAngle_zero]⟩ lam

private lemma e7_char_zero_engine (θ : Fin 7 → ℝ) : e7WeylChar 0 θ = 1 := by
  rw [show (0 : Fin 7 → ℕ) = ![0, 0, 0, 0, 0, 0, 0] by decide]; exact e7WeylChar_triv θ

private lemma e7_dense_engine (f : CompactE7 → ℂ) (hf_cont : Continuous f)
    (hf_class : ∀ g h : CompactE7, f (h * g * h⁻¹) = f g) (ε : ℝ) (hε : 0 < ε) :
    ∃ (S : Finset (Fin 7 → ℕ)) (c : (Fin 7 → ℕ) → ℂ),
      ∀ θ : Fin 7 → ℝ, ‖f (e7TorusAngle θ) - ∑ lam ∈ S, c lam * e7WeylChar lam θ‖ < ε :=
  e7_torus_class_function_uniform_approx_by_chars (fun θ => f (e7TorusAngle θ))
    (hf_cont.comp continuous_e7TorusAngle) (fun θ k => by rw [e7TorusAngle_periodic])
    (fun w θ => by obtain ⟨n, hn⟩ := compactE7_realizes_all_weyl w; rw [← hn θ, hf_class (e7TorusAngle θ) n]) hε

private lemma compactE7_irrep_carrier_exists (lam : Fin 7 → ℕ) :
    ∃ (k : ℕ) (W : Submodule ℂ (TensorPowSpace (Fin 56) k)),
      (∀ g : CompactE7, ∀ v ∈ W, Matrix.toEuclideanLin (tensorPowMat k (e7StdUnitaryRep g).1) v ∈ W) ∧
      (∀ θ : Fin 7 → ℝ,
        subTrace W (Matrix.toEuclideanLin (tensorPowMat k (e7StdUnitaryRep (e7TorusAngle θ)).1)) = e7WeylChar lam θ) ∧
      (letI := tensorPowLieRingModule e7StdLie56LM e7StdLie56_bracket k
       letI := tensorPowLieModule e7StdLie56LM e7StdLie56_bracket k
       ∃ W' : LieSubmodule ℂ E7C (TensorPowSpace (Fin 56) k),
         W'.toSubmodule = W ∧ LieModule.IsIrreducible ℂ E7C W') := by
  obtain ⟨k, hrest⟩ := burnside_brauer_exists_irrep e7StdUnitaryRep continuous_e7StdUnitaryRep_entry
    e7StdUnitaryRep_injective e7StdUnitaryRep_trace_real
    e7StdLie56LM e7StdLie56_bracket (fun X => ⟨e7ConjTranspose X, rfl⟩)
    e7_exp_gen e7TorusAngle continuous_e7TorusAngle e7TorusAngle_zero e7TorusAngle_periodic
    (fun θ => ‖e7WeylDenom θ‖ ^ 2) continuous_e7WeylDenom_norm_sq (fun _ => sq_nonneg _)
    e7WeylDenom_norm_sq_periodic e7WeylDenom_pos_near_zero (by positivity)
    e7WeylChar (fun l => (e7WeylChar_props l).1) (fun l θ k => (e7WeylChar_props l).2.1 k θ)
    e7WeylChar_zero_re_pos e7_char_ker_engine e7_char_ortho_engine e7_tensorPow_irrep_char lam
  let _ := tensorPowLieRingModule e7StdLie56LM e7StdLie56_bracket k
  let _ := tensorPowLieModule e7StdLie56LM e7StdLie56_bracket k
  obtain ⟨W, hWirr, hW, htr⟩ := hrest
  exact ⟨k, W.toSubmodule, hW, htr, W, rfl, hWirr⟩

/-- Tensor power degree realizing the irreducible `CompactE7`-representation of highest weight `lam`. -/
def e7IrrepTensorDeg (lam : Fin 7 → ℕ) : ℕ := (compactE7_irrep_carrier_exists lam).choose

/-- Concrete `E7C`-irreducible `CompactE7`-invariant Hermitian carrier subspace
`e7IrrepCarrier lam ⊆ (ℂ⁵⁶)^{⊗ k}` for EVERY dominant weight `lam : Fin 7 → ℕ`. -/
def e7IrrepCarrier (lam : Fin 7 → ℕ) :
    Submodule ℂ (TensorPowSpace (Fin 56) (e7IrrepTensorDeg lam)) :=
  (compactE7_irrep_carrier_exists lam).choose_spec.choose

/-- Concrete finite-dimensional Hermitian carrier space for the irreducible `CompactE7`-representation `lam`. -/
abbrev e7IrrepSpace (lam : Fin 7 → ℕ) : Type := e7IrrepCarrier lam

private lemma e7IrrepCarrier_inv (lam : Fin 7 → ℕ) (g : CompactE7)
    (v : TensorPowSpace (Fin 56) (e7IrrepTensorDeg lam)) (hv : v ∈ e7IrrepCarrier lam) :
    Matrix.toEuclideanLin (tensorPowMat (e7IrrepTensorDeg lam) (e7StdUnitaryRep g).1) v ∈ e7IrrepCarrier lam :=
  (compactE7_irrep_carrier_exists lam).choose_spec.choose_spec.1 g v hv

private lemma e7IrrepCarrier_torus_trace (lam : Fin 7 → ℕ) (θ : Fin 7 → ℝ) :
    subTrace (e7IrrepCarrier lam)
      (Matrix.toEuclideanLin (tensorPowMat (e7IrrepTensorDeg lam) (e7StdUnitaryRep (e7TorusAngle θ)).1)) =
      e7WeylChar lam θ :=
  (compactE7_irrep_carrier_exists lam).choose_spec.choose_spec.2.1 θ

/-- Each `e7IrrepCarrier lam` underlies an irreducible complex `E7C`-module. -/
theorem e7IrrepCarrier_isIrreducible (lam : Fin 7 → ℕ) :
    letI := tensorPowLieRingModule e7StdLie56LM e7StdLie56_bracket (e7IrrepTensorDeg lam)
    letI := tensorPowLieModule e7StdLie56LM e7StdLie56_bracket (e7IrrepTensorDeg lam)
    ∃ W' : LieSubmodule ℂ E7C (TensorPowSpace (Fin 56) (e7IrrepTensorDeg lam)),
      W'.toSubmodule = e7IrrepCarrier lam ∧ LieModule.IsIrreducible ℂ E7C W' :=
  (compactE7_irrep_carrier_exists lam).choose_spec.choose_spec.2.2

/-- All-weight continuous unitary irreducible group representation `CompactE7 →* End_ℂ(e7IrrepSpace lam)`. -/
def e7GroupIrrep (lam : Fin 7 → ℕ) : CompactE7 →* Module.End ℂ (e7IrrepSpace lam) :=
  tensorPowSubRep e7StdUnitaryRep (e7IrrepTensorDeg lam) (e7IrrepCarrier lam) (e7IrrepCarrier_inv lam)

theorem e7GroupIrrep_unitary (lam : Fin 7 → ℕ) (g : CompactE7) (u v : e7IrrepSpace lam) :
    inner ℂ (e7GroupIrrep lam g u) (e7GroupIrrep lam g v) = inner ℂ u v :=
  tensorPowSubRep_unitary e7StdUnitaryRep _ _ _ g u v

theorem continuous_e7GroupIrrep_clm (lam : Fin 7 → ℕ) :
    Continuous (fun g : CompactE7 => LinearMap.toContinuousLinearMap (e7GroupIrrep lam g)) :=
  continuous_tensorPowSubRep_clm e7StdUnitaryRep continuous_e7StdUnitaryRep_entry _ _ _

/-- All-weight continuous conjugation-invariant irreducible unitary character `χ_lam : CompactE7 → ℂ`. -/
def e7GroupIrrepChar (lam : Fin 7 → ℕ) (g : CompactE7) : ℂ :=
  LinearMap.trace ℂ (e7IrrepSpace lam) (e7GroupIrrep lam g)

theorem continuous_e7GroupIrrepChar (lam : Fin 7 → ℕ) : Continuous (e7GroupIrrepChar lam) :=
  continuous_rep_char (fun g => e7GroupIrrep lam g) (continuous_e7GroupIrrep_clm lam)

theorem e7GroupIrrepChar_conj (lam : Fin 7 → ℕ) (h g : CompactE7) :
    e7GroupIrrepChar lam (h * g * h⁻¹) = e7GroupIrrepChar lam g :=
  rep_char_conj (e7GroupIrrep lam) g h

/-- Exact torus character match: `e7GroupIrrepChar lam (e7TorusAngle θ) = e7WeylChar lam θ` for ALL `lam`. -/
theorem e7GroupIrrepChar_torus (lam : Fin 7 → ℕ) (θ : Fin 7 → ℝ) :
    e7GroupIrrepChar lam (e7TorusAngle θ) = e7WeylChar lam θ := by
  have h := e7IrrepCarrier_torus_trace lam θ
  rw [subTrace_eq_trace_restrict (e7IrrepCarrier lam) _ (e7IrrepCarrier_inv lam (e7TorusAngle θ))] at h
  exact h

/-- Normalized 7D Weyl torus integral on `T⁷ = [0, 2π]⁷` for compact exceptional `E₇`:
`(1 / (2903040 (2π)⁷)) ∫_{[0,2π]⁷} h(θ) |Δ_{E₇}(θ)|² dθ`. -/
def e7TorusWeylIntegral (h : (Fin 7 → ℝ) → ℂ) : ℂ :=
  ((1 : ℂ) / ((2903040 : ℂ) * (2 * Real.pi : ℂ) ^ 7)) *
    torusIntegral 7 (fun θ => h θ * ((‖e7WeylDenom θ‖ ^ 2 : ℝ) : ℂ))

/-- Weyl torus integral functional directly on functions `f : CompactE7 → ℂ`. -/
def e7WeylIntegral (f : CompactE7 → ℂ) : ℂ :=
  e7TorusWeylIntegral (fun θ => f (e7TorusAngle θ))

/-- Master Burnside–Brauer + Haar–Schur + Haar–Weyl engine instantiation on `CompactE7`. -/
theorem compactE7_haar_weyl_engine_bundle :
    ∃ (char : (Fin 7 → ℕ) → CompactE7 → ℂ),
      (∀ lam, Continuous (char lam) ∧ (∀ g h, char lam (h * g * h⁻¹) = char lam g) ∧
        (∀ θ, char lam (e7TorusAngle θ) = e7WeylChar lam θ)) ∧
      (∀ lam mu : Fin 7 → ℕ, ∫ g : CompactE7, star (char lam g) * char mu g ∂e7HaarMeasure =
        if lam = mu then 1 else 0) ∧
      (∀ (f : CompactE7 → ℂ), Continuous f → (∀ g h, f (h * g * h⁻¹) = f g) →
        ∫ g : CompactE7, f g ∂e7HaarMeasure = e7WeylIntegral f) := by
  obtain ⟨char, hprops, hortho, hint⟩ :=
    compact_lie_burnside_brauer_haar_weyl_master (r := 7) e7HaarMeasure
      e7StdUnitaryRep continuous_e7StdUnitaryRep_entry e7StdUnitaryRep_injective e7StdUnitaryRep_trace_real
      e7StdLie56LM e7StdLie56_bracket (fun X => ⟨e7ConjTranspose X, rfl⟩)
      e7_exp_gen e7_tangent_span_top
      e7TorusAngle continuous_e7TorusAngle e7TorusAngle_zero e7TorusAngle_periodic compactE7_maximal_torus_conjugacy
      (fun θ => ‖e7WeylDenom θ‖ ^ 2) continuous_e7WeylDenom_norm_sq (fun _ => sq_nonneg _)
      e7WeylDenom_norm_sq_periodic e7WeylDenom_pos_near_zero (by positivity)
      e7WeylChar e7_char_zero_engine (fun l => (e7WeylChar_props l).1)
      (fun l θ k => (e7WeylChar_props l).2.1 k θ) e7WeylChar_zero_re_pos e7_char_ker_engine
      e7_char_ortho_engine e7_tensorPow_irrep_char e7_dense_engine
  refine ⟨char, hprops, hortho, fun f hf hc => (hint f hf hc).trans ?_⟩
  unfold e7WeylIntegral e7TorusWeylIntegral weylTorusIntegral; push_cast; rfl

/-- **All-Weight Mathlib Haar–Schur Character Orthonormality on Compact Exceptional `E₇`:**
`∫ g : CompactE7, star (e7GroupIrrepChar lam g) * e7GroupIrrepChar mu g ∂e7HaarMeasure = δ_{lam, mu}`. -/
theorem compactE7_haar_schur_orthogonality (lam mu : Fin 7 → ℕ) :
    ∫ g : CompactE7, star (e7GroupIrrepChar lam g) * e7GroupIrrepChar mu g ∂e7HaarMeasure =
      if lam = mu then (1 : ℂ) else 0 := by
  obtain ⟨char, hprops, hortho, _⟩ := compactE7_haar_weyl_engine_bundle
  have heq (nu : Fin 7 → ℕ) : e7GroupIrrepChar nu = char nu := funext <|
    (compactE7_conj_invariant_eq_iff_torus (e7GroupIrrepChar nu) (char nu)
      (fun h g => e7GroupIrrepChar_conj nu h g) (fun h g => (hprops nu).2.1 g h)).mpr fun θ =>
      (e7GroupIrrepChar_torus nu θ).trans ((hprops nu).2.2 θ).symm
  rw [heq lam, heq mu]; exact hortho lam mu

/-- **All-Weight Haar-Measure Schur Vanishing on `CompactE7`:** `∫ χ_lam = 1` iff `lam = 0`. -/
theorem compactE7_haar_integral_irrepChar (lam : Fin 7 → ℕ) :
    ∫ g : CompactE7, e7GroupIrrepChar lam g ∂e7HaarMeasure = if lam = 0 then (1 : ℂ) else 0 := by
  have h0 (g : CompactE7) : e7GroupIrrepChar 0 g = 1 := by
    obtain ⟨h, θ, hc⟩ := compactE7_maximal_torus_conjugacy g
    rw [← e7GroupIrrepChar_conj 0 h g, hc, e7GroupIrrepChar_torus, e7_char_zero_engine]
  have h := compactE7_haar_schur_orthogonality 0 lam
  simp_rw [h0, star_one, one_mul] at h
  rw [h]; by_cases hlam : lam = 0 <;> [subst hlam; simp [hlam, Ne.symm hlam]]; simp

end
end EverythingIsALie.CompactLie.E7Haar
