/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E6.TensorAndBranching
import EverythingIsALie.CompactLie.E6.WeylAndGUT
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Compact `E₆` Stone–Weierstrass Uniform Density, Exact 4-Way `W(E₆)`-Orbit Separation & Master Summary

Builds on `CompactE6WeylDenom`, `CompactE6AllWeightChars`, `CompactE6TensorAndBranching`, and
`CompactE6WeylAndGUT` to prove:
1. **Complex & Real Stone–Weierstrass Uniform Density** on `T⁶ / W(E₆)`
   (`e6_torus_class_function_uniform_approx_by_chars` and
   `e6_torus_real_class_function_uniform_approx_by_chars`): every continuous `2π`-periodic
   `W(E₆)`-invariant complex (or real) function on `ℝ⁶` is uniformly approximated by finite
   `ℂ`-linear combinations of `e6WeylChar lam`.
2. **Exact Period Lattice of `e6TorusAngle`** (`e6TorusAngle_eq_iff_e6Exp_eq`) and
   `e6TorusAngle e6CenterAngle = e6CenterGen`.
3. **Exact 4-Way `W(E₆)`-Orbit Separation on `T⁶`** (`e6Torus_orbit_iff_chars_eq`):
   `W(E₆)`-orbit ↔ concrete normalizer conjugacy in `N_{E₆}(T⁶)` ↔ all `e6WeylChar lam` agree ↔
   just the 6 fundamental characters `(χ₂₇, χ₇₈, χ₃₅₁, χ₂₉₂₅, χ₃₅₁̄, χ₂₇̄)` agree.
4. Concrete sanity checks (regular/singular `e6WeylDenom`, separating `27` from `27̄` at
   `e6CenterAngle`, separating the 3 `ℤ₃` center elements `1, ω, ω²`, and a concrete `W(E₆)` orbit)
   and `compact_e6_character_ring_and_density_master`.
-/

namespace EverythingIsALie.CompactLie.E6Chars
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.F4Group EverythingIsALie.CompactLie.F4Chars
open EverythingIsALie.CompactLie.E6 EverythingIsALie.CompactLie.E6Group EverythingIsALie.CompactLie.E6GUT
noncomputable section

private lemma card_frozenUniv (α : Type*) [Fintype α] : (frozenUniv α).card = Fintype.card α := by
  rw [frozenUniv_eq, Finset.card_univ]

/-! ### 1. Complex & Real Stone–Weierstrass Uniform Density on `T⁶ / W(E₆)` -/

/-- The standard 6-torus coordinate map `θ ↦ (e^{i θ₀}, …, e^{i θ₅})`. -/
def e6Exp (θ : Fin 6 → ℝ) : Fin 6 → ℂ := fun i => Complex.exp ((θ i : ℂ) * Complex.I)

/-- The compact 6-torus `T⁶ = range(e6Exp) ⊂ ℂ⁶`. -/
abbrev E6Torus6 : Set (Fin 6 → ℂ) := Set.range e6Exp

private lemma continuous_e6Exp : Continuous e6Exp :=
  continuous_pi fun i => Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_apply i)).mul continuous_const)

private lemma e6Exp_periodic (θ : Fin 6 → ℝ) (k : Fin 6 → ℤ) :
    e6Exp (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = e6Exp θ := funext fun i => by
  simp only [e6Exp, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast,
    add_mul, Complex.exp_add, show 2 * (Real.pi : ℂ) * (k i : ℂ) * Complex.I = (k i : ℂ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma e6Exp_eq_iff (θ₁ θ₂ : Fin 6 → ℝ) :
    e6Exp θ₁ = e6Exp θ₂ ↔ ∃ k : Fin 6 → ℤ, ∀ i, θ₁ i = θ₂ i + 2 * Real.pi * (k i : ℝ) := by
  refine ⟨fun h => ?_, fun ⟨k, hk⟩ => by rw [show θ₁ = fun i => θ₂ i + 2 * Real.pi * (k i : ℝ) from funext hk, e6Exp_periodic]⟩
  have hex (i : Fin 6) : ∃ n : ℤ, θ₁ i = θ₂ i + 2 * Real.pi * (n : ℝ) := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (congrFun h i)
    have him := congrArg Complex.im hn
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
    exact ⟨n, by linarith⟩
  exact ⟨fun i => (hex i).choose, fun i => (hex i).choose_spec⟩

private abbrev e6Cube : Set (Fin 6 → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) (2 * Real.pi))
private lemma isCompact_e6Cube : IsCompact e6Cube := isCompact_univ_pi fun _ => isCompact_Icc

private lemma e6Exp_image_cube : e6Exp '' e6Cube = E6Torus6 := by
  refine Set.Subset.antisymm (Set.image_subset_range _ _) ?_
  rintro _ ⟨θ, rfl⟩; let k : Fin 6 → ℤ := fun i => Int.floor (θ i / (2 * Real.pi))
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨fun i => θ i + 2 * Real.pi * (-k i : ℤ), fun i _ => ?_, e6Exp_periodic θ (fun i => -k i)⟩
  have hlo : (k i : ℝ) * (2 * Real.pi) ≤ θ i := (le_div_iff₀ h2pi).mp (Int.floor_le _)
  have hhi : θ i < ((k i : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
  exact ⟨by simp only [Int.cast_neg]; linarith, by simp only [Int.cast_neg]; linarith⟩

private instance compactSpace_e6Torus6 : CompactSpace E6Torus6 :=
  isCompact_iff_compactSpace.mp (e6Exp_image_cube ▸ isCompact_e6Cube.image continuous_e6Exp)

private lemma e6Torus6_ne_zero (z : E6Torus6) (i : Fin 6) : z.1 i ≠ 0 := by
  obtain ⟨θ, hθ⟩ := z.2; rw [← hθ]; exact Complex.exp_ne_zero _

private lemma e6Torus6_star (z : E6Torus6) (i : Fin 6) : star (z.1 i) = (z.1 i)⁻¹ := by
  obtain ⟨θ, hθ⟩ := z.2; rw [← hθ, e6Exp, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]; simp [Complex.conj_ofReal]

private def e6TorusMonomial (c : Fin 6 → ℤ) : C(E6Torus6, ℂ) :=
  ⟨fun z => ∏ i : Fin 6, (z.1 i) ^ (c i),
    continuous_finsetProd _ fun i _ => ((continuous_apply i).comp continuous_subtype_val).zpow₀ (c i) (fun z => Or.inl (e6Torus6_ne_zero z i))⟩

private lemma e6TorusMonomial_eval (c : Fin 6 → ℤ) (θ : Fin 6 → ℝ) :
    e6TorusMonomial c ⟨e6Exp θ, ⟨θ, rfl⟩⟩ = torusChar 6 c θ := by
  change ∏ i : Fin 6, (e6Exp θ i) ^ (c i) = ∏ i : Fin 6, Complex.exp ((c i : ℂ) * (θ i : ℂ) * Complex.I)
  exact Finset.prod_congr rfl fun i _ => by rw [e6Exp, ← Complex.exp_int_mul]; congr 1; ring

private abbrev e6TrigSubmodule : Submodule ℂ C(E6Torus6, ℂ) := Submodule.span ℂ (Set.range e6TorusMonomial)

private def e6TrigStarSubalgebra : StarSubalgebra ℂ C(E6Torus6, ℂ) where
  carrier := e6TrigSubmodule
  mul_mem' {x y} hx hy := Submodule.span_induction (p := fun x _ => x * y ∈ e6TrigSubmodule) (by
    rintro _ ⟨c, rfl⟩
    exact Submodule.span_induction (p := fun y _ => e6TorusMonomial c * y ∈ e6TrigSubmodule) (by
      rintro _ ⟨d, rfl⟩
      rw [show e6TorusMonomial c * e6TorusMonomial d = e6TorusMonomial (c + d) by
        ext z; simp only [e6TorusMonomial, ContinuousMap.mul_apply, ContinuousMap.coe_mk, ← Finset.prod_mul_distrib, Pi.add_apply]
        exact Finset.prod_congr rfl fun i _ => (zpow_add₀ (e6Torus6_ne_zero z i) (c i) (d i)).symm]
      exact Submodule.subset_span ⟨c + d, rfl⟩)
      (by simp) (fun _ _ _ _ hu hv => by rw [mul_add]; exact Submodule.add_mem _ hu hv) (fun a _ _ hu => by rw [mul_smul_comm]; exact Submodule.smul_mem _ a hu) hy)
    (by simp) (fun _ _ _ _ hu hv => by rw [add_mul]; exact Submodule.add_mem _ hu hv) (fun a _ _ hu => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hu) hx
  one_mem' := by rw [show (1 : C(E6Torus6, ℂ)) = e6TorusMonomial 0 by ext z; simp [e6TorusMonomial]]; exact Submodule.subset_span ⟨0, rfl⟩
  add_mem' hx hy := Submodule.add_mem _ hx hy; zero_mem' := Submodule.zero_mem _
  algebraMap_mem' a := by rw [show (algebraMap ℂ C(E6Torus6, ℂ)) a = a • e6TorusMonomial 0 by ext z; simp [e6TorusMonomial]]; exact Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩)
  star_mem' {x} hx := Submodule.span_induction (p := fun x _ => star x ∈ e6TrigSubmodule) (by
    rintro _ ⟨c, rfl⟩
    rw [show star (e6TorusMonomial c) = e6TorusMonomial (-c) by
      ext z; simp only [e6TorusMonomial, ContinuousMap.star_apply, ContinuousMap.coe_mk, star_prod, Pi.neg_apply]
      exact Finset.prod_congr rfl fun i _ => by rw [star_zpow₀, e6Torus6_star z i, inv_zpow', zpow_neg]]
    exact Submodule.subset_span ⟨-c, rfl⟩)
    (by simp) (fun _ _ _ _ hu hv => by rw [star_add]; exact Submodule.add_mem _ hu hv) (fun a _ _ hu => by rw [star_smul]; exact Submodule.smul_mem _ (star a) hu) hx

private lemma e6TrigStarSubalgebra_separatesPoints : e6TrigStarSubalgebra.SeparatesPoints := fun x y hxy => by
  obtain ⟨i, hi⟩ : ∃ i : Fin 6, x.1 i ≠ y.1 i := by by_contra hall; push Not at hall; exact hxy (Subtype.ext (funext hall))
  refine ⟨e6TorusMonomial (Pi.single i 1), ⟨e6TorusMonomial (Pi.single i 1), Submodule.subset_span ⟨Pi.single i 1, rfl⟩, rfl⟩, ?_⟩
  have heval (z : E6Torus6) : e6TorusMonomial (Pi.single i 1) z = z.1 i := by
    simp only [e6TorusMonomial, ContinuousMap.coe_mk]
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (fun h => (h (Finset.mem_univ _)).elim)]; simp
  rw [heval x, heval y]; exact hi

private lemma e6AlgEval_weylInv_mem_char_span {p : E6Alg} (hinv : ∀ w : E6Weyl, e6AlgAct w p = p) :
    (fun θ : Fin 6 → ℝ => e6AlgEval θ p) ∈ Submodule.span ℂ (Set.range e6WeylChar) :=
  AddSubgroup.closure_induction (p := fun q _ => (fun θ => e6AlgEval θ q) ∈ Submodule.span ℂ (Set.range e6WeylChar))
    (by rintro _ ⟨lam, rfl⟩; exact Submodule.subset_span ⟨lam, rfl⟩) (by simp only [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb => by simp only [map_add]; exact Submodule.add_mem _ ha hb)
    (fun _ _ ha => by simp only [map_neg]; exact Submodule.neg_mem _ ha) (e6_weylInv_mem_char_span hinv)

/-- **Complex Stone–Weierstrass Uniform Density on `T⁶ / W(E₆)`:**
Every continuous `2π`-periodic `W(E₆)`-invariant complex function `f : (Fin 6 → ℝ) → ℂ` is
uniformly approximated to within any `ε > 0` by a finite `ℂ`-linear combination of `e6WeylChar lam`. -/
theorem e6_torus_class_function_uniform_approx_by_chars
    (f : (Fin 6 → ℝ) → ℂ) (hcont : Continuous f)
    (hper : ∀ (θ : Fin 6 → ℝ) (k : Fin 6 → ℤ), f (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = f θ)
    (hinv : ∀ (w : E6Weyl) (θ : Fin 6 → ℝ), f (e6WeylAngleAct w θ) = f θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (Fin 6 → ℕ)) (c : (Fin 6 → ℕ) → ℂ),
      ∀ θ : Fin 6 → ℝ, ‖f θ - ∑ lam ∈ S, c lam * e6WeylChar lam θ‖ < ε := by
  have : CompactSpace e6Cube := isCompact_iff_compactSpace.mp isCompact_e6Cube
  let π : e6Cube → E6Torus6 := fun x => ⟨e6Exp x.1, ⟨x.1, rfl⟩⟩
  have hπ_cont : Continuous π := (continuous_e6Exp.comp continuous_subtype_val).subtype_mk _
  have hπ_quot : Topology.IsQuotientMap π := hπ_cont.isClosedMap.isQuotientMap hπ_cont fun z => by
    have hz : z.1 ∈ e6Exp '' e6Cube := by rw [e6Exp_image_cube]; exact z.2
    obtain ⟨θ, hθ, hEq⟩ := hz; exact ⟨⟨θ, hθ⟩, Subtype.ext hEq⟩
  let fbar : E6Torus6 → ℂ := fun z => f z.2.choose
  have hfbar_eq (θ : Fin 6 → ℝ) : fbar ⟨e6Exp θ, ⟨θ, rfl⟩⟩ = f θ := by
    obtain ⟨k, hk⟩ := (e6Exp_eq_iff _ _).mp (⟨e6Exp θ, ⟨θ, rfl⟩⟩ : E6Torus6).2.choose_spec
    change f _ = f θ; rw [show (⟨e6Exp θ, ⟨θ, rfl⟩⟩ : E6Torus6).2.choose = fun i => θ i + 2 * Real.pi * (k i : ℝ) from funext hk, hper]
  let F : C(E6Torus6, ℂ) := ⟨fbar, hπ_quot.continuous_iff.mpr <| by
    rw [show fbar ∘ π = fun x : e6Cube => f x.1 from funext fun x => hfbar_eq x.1]; exact hcont.comp continuous_subtype_val⟩
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints e6TrigStarSubalgebra e6TrigStarSubalgebra_separatesPoints
  obtain ⟨q, hq_mem, hq_dist⟩ := Metric.mem_closure_iff.mp
    (show F ∈ closure (e6TrigStarSubalgebra : Set C(E6Torus6, ℂ)) from show F ∈ e6TrigStarSubalgebra.topologicalClosure from htop.symm ▸ trivial) ε hε
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hq_mem
  have hq_eval (θ : Fin 6 → ℝ) : q ⟨e6Exp θ, ⟨θ, rfl⟩⟩ = ∑ m ∈ a.support, a m * torusChar 6 m θ := by
    simpa [Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply, e6TorusMonomial_eval] using congrArg (fun g : C(E6Torus6, ℂ) => g ⟨e6Exp θ, ⟨θ, rfl⟩⟩) ha.symm
  let p_avg (m : Fin 6 → ℤ) : E6Alg := ∑ w ∈ e6WeylSet, e6AlgAct w (AddMonoidAlgebra.single m 1)
  have hp_inv (m : Fin 6 → ℤ) (u : E6Weyl) : e6AlgAct u (p_avg m) = p_avg m := by
    simp only [p_avg, map_sum]
    refine Finset.sum_bij (fun w _ => u * w) (fun _ _ => mem_e6WeylSet _) (fun _ _ _ _ h => mul_left_cancel h)
      (fun v _ => ⟨u⁻¹ * v, mem_e6WeylSet _, by simp⟩) (fun w _ => by rw [e6AlgAct_single, e6AlgAct_single, e6AlgAct_single, mul_smul])
  have hp_eval (m : Fin 6 → ℤ) (θ : Fin 6 → ℝ) : e6AlgEval θ (p_avg m) = ∑ w ∈ e6WeylSet, torusChar 6 m (e6WeylAngleAct w θ) := by
    simp only [p_avg, map_sum]
    refine Finset.sum_bij (fun w _ => w⁻¹) (fun _ _ => mem_e6WeylSet _) (fun _ _ _ _ h => inv_injective h)
      (fun v _ => ⟨v⁻¹, mem_e6WeylSet _, inv_inv v⟩) (fun w _ => by
        rw [e6AlgAct_single, e6AlgEval_single, Int.cast_one, one_mul, torusChar_e6WeylAngleAct, inv_inv])
  let avgFn : (Fin 6 → ℝ) → ℂ := fun θ => ((51840 : ℂ)⁻¹) * ∑ m ∈ a.support, a m * e6AlgEval θ (p_avg m)
  have havg_mem : avgFn ∈ Submodule.span ℂ (Set.range e6WeylChar) := Submodule.smul_mem _ _ <| by
    rw [show (fun θ => ∑ m ∈ a.support, a m * e6AlgEval θ (p_avg m)) = ∑ m ∈ a.support, a m • (fun θ => e6AlgEval θ (p_avg m)) from funext fun θ => by simp [Finset.sum_apply]]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (e6AlgEval_weylInv_mem_char_span (hp_inv m))
  have havg_eq (θ : Fin 6 → ℝ) : avgFn θ = ((51840 : ℂ)⁻¹) * ∑ w ∈ e6WeylSet, q ⟨e6Exp (e6WeylAngleAct w θ), ⟨_, rfl⟩⟩ := by
    simp only [avgFn]; apply congrArg (((51840 : ℂ)⁻¹) * ·); simp_rw [hq_eval]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => by rw [hp_eval, Finset.mul_sum]
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp havg_mem
  have hc_eval (θ : Fin 6 → ℝ) : ∑ lam ∈ c.support, c lam * e6WeylChar lam θ = avgFn θ := by
    simpa [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc θ
  refine ⟨c.support, fun lam => c lam, fun θ => ?_⟩
  rw [hc_eval]
  have hcard : e6WeylSet.card = 51840 := by rw [e6WeylSet, card_frozenUniv, card_e6Weyl]
  have h51840C : (e6WeylSet.card : ℂ) = 51840 := by exact_mod_cast hcard
  have h51840R : (e6WeylSet.card : ℝ) = 51840 := by exact_mod_cast hcard
  have hdiff : f θ - avgFn θ = ((51840 : ℂ)⁻¹) * ∑ w ∈ e6WeylSet, (f (e6WeylAngleAct w θ) - q ⟨e6Exp (e6WeylAngleAct w θ), ⟨_, rfl⟩⟩) := by
    rw [havg_eq, Finset.sum_sub_distrib, Finset.sum_congr rfl fun w _ => hinv w θ, Finset.sum_const, nsmul_eq_mul, h51840C]; ring
  have hterm (w : E6Weyl) : ‖f (e6WeylAngleAct w θ) - q ⟨e6Exp (e6WeylAngleAct w θ), ⟨_, rfl⟩⟩‖ < ε := by
    rw [show f (e6WeylAngleAct w θ) - q ⟨e6Exp (e6WeylAngleAct w θ), ⟨_, rfl⟩⟩ = (F - q) ⟨e6Exp (e6WeylAngleAct w θ), ⟨_, rfl⟩⟩ by
      simp only [ContinuousMap.sub_apply, F, ContinuousMap.coe_mk, hfbar_eq]]
    exact lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm (F - q) _) (by rwa [← dist_eq_norm])
  have hsum_lt : ‖∑ w ∈ e6WeylSet, (f (e6WeylAngleAct w θ) - q ⟨e6Exp (e6WeylAngleAct w θ), ⟨_, rfl⟩⟩)‖ < 51840 * ε :=
    calc ‖∑ w ∈ e6WeylSet, (f (e6WeylAngleAct w θ) - q ⟨e6Exp (e6WeylAngleAct w θ), ⟨_, rfl⟩⟩)‖
        ≤ ∑ w ∈ e6WeylSet, ‖f (e6WeylAngleAct w θ) - q ⟨e6Exp (e6WeylAngleAct w θ), ⟨_, rfl⟩⟩‖ := norm_sum_le _ _
      _ < ∑ _w ∈ e6WeylSet, ε := Finset.sum_lt_sum_of_nonempty ⟨1, mem_e6WeylSet 1⟩ fun w _ => hterm w
      _ = 51840 * ε := by rw [Finset.sum_const, nsmul_eq_mul, h51840R]
  rw [hdiff, norm_mul, norm_inv, show ‖(51840 : ℂ)‖ = (51840 : ℝ) by norm_num]; nlinarith

/-- **Real-Valued Stone–Weierstrass Uniform Density on `T⁶ / W(E₆)`:**
Every continuous `2π`-periodic `W(E₆)`-invariant real function `f : (Fin 6 → ℝ) → ℝ` is uniformly
approximated by a conjugate-symmetric (hence real-valued) finite `ℂ`-linear combination of `e6WeylChar lam`. -/
theorem e6_torus_real_class_function_uniform_approx_by_chars
    (f : (Fin 6 → ℝ) → ℝ) (hcont : Continuous f)
    (hper : ∀ (θ : Fin 6 → ℝ) (k : Fin 6 → ℤ), f (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = f θ)
    (hinv : ∀ (w : E6Weyl) (θ : Fin 6 → ℝ), f (e6WeylAngleAct w θ) = f θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (Fin 6 → ℕ)) (c : (Fin 6 → ℕ) → ℂ),
      (∀ θ : Fin 6 → ℝ, star (∑ lam ∈ S, c lam * e6WeylChar lam θ) = ∑ lam ∈ S, c lam * e6WeylChar lam θ) ∧
      (∀ θ : Fin 6 → ℝ, |f θ - (∑ lam ∈ S, c lam * e6WeylChar lam θ).re| < ε) ∧
      (∀ θ : Fin 6 → ℝ, ‖(f θ : ℂ) - ∑ lam ∈ S, c lam * e6WeylChar lam θ‖ < ε) := by
  classical
  obtain ⟨S, c, happrox⟩ := e6_torus_class_function_uniform_approx_by_chars (fun θ => (f θ : ℂ))
    (Complex.continuous_ofReal.comp hcont) (fun θ k => congrArg Complex.ofReal (hper θ k))
    (fun w θ => congrArg Complex.ofReal (hinv w θ)) hε
  let S' : Finset (Fin 6 → ℕ) := S ∪ S.image e6ConjWt
  let c0 : (Fin 6 → ℕ) → ℂ := fun lam => if lam ∈ S then c lam else 0
  let c' : (Fin 6 → ℕ) → ℂ := fun lam => (c0 lam + star (c0 (e6ConjWt lam))) / 2
  have hP (θ : Fin 6 → ℝ) : ∑ lam ∈ S', c' lam * e6WeylChar lam θ =
      ((∑ lam ∈ S, c lam * e6WeylChar lam θ) + star (∑ lam ∈ S, c lam * e6WeylChar lam θ)) / 2 := by
    have h1 : ∑ lam ∈ S', c0 lam * e6WeylChar lam θ = ∑ lam ∈ S, c lam * e6WeylChar lam θ := by
      rw [← Finset.sum_subset Finset.subset_union_left (fun lam _ hnot => by simp [c0, hnot])]
      exact Finset.sum_congr rfl fun lam hlam => by simp [c0, hlam]
    have h2 : ∑ lam ∈ S', star (c0 (e6ConjWt lam)) * e6WeylChar lam θ = star (∑ lam ∈ S, c lam * e6WeylChar lam θ) := by
      rw [star_sum]
      have hsub : S.image e6ConjWt ⊆ S' := Finset.subset_union_right
      rw [← Finset.sum_subset hsub (fun lam _ hnot => by
        have hnotS : e6ConjWt lam ∉ S := fun h => hnot (Finset.mem_image.mpr ⟨e6ConjWt lam, h, e6ConjWt_invol lam⟩)
        simp [c0, hnotS]),
        Finset.sum_image (fun a _ b _ h => by simpa [e6ConjWt_invol] using congrArg e6ConjWt h)]
      exact Finset.sum_congr rfl fun lam hlam => by
        dsimp only [c0]; rw [e6ConjWt_invol, if_pos hlam, (e6WeylChar_props lam).2.2.2.1 θ, star_mul', mul_comm]
    have hsplit : ∑ lam ∈ S', c' lam * e6WeylChar lam θ =
        ((∑ lam ∈ S', c0 lam * e6WeylChar lam θ) + (∑ lam ∈ S', star (c0 (e6ConjWt lam)) * e6WeylChar lam θ)) / 2 := by
      rw [← Finset.sum_add_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun lam _ => by dsimp only [c']; ring
    rw [hsplit, h1, h2]
  refine ⟨S', c', fun θ => ?_, fun θ => ?_, fun θ => ?_⟩
  · rw [hP, star_div₀, star_add, star_star, star_ofNat, add_comm]
  · have hlt := happrox θ
    rw [hP, show (((∑ lam ∈ S, c lam * e6WeylChar lam θ) + star (∑ lam ∈ S, c lam * e6WeylChar lam θ)) / 2).re =
        (∑ lam ∈ S, c lam * e6WeylChar lam θ).re by simp [Complex.div_ofNat_re],
      show f θ - (∑ lam ∈ S, c lam * e6WeylChar lam θ).re = ((f θ : ℂ) - ∑ lam ∈ S, c lam * e6WeylChar lam θ).re by simp]
    exact lt_of_le_of_lt (Complex.abs_re_le_norm _) hlt
  · rw [hP, show (f θ : ℂ) - ((∑ lam ∈ S, c lam * e6WeylChar lam θ) + star (∑ lam ∈ S, c lam * e6WeylChar lam θ)) / 2 =
        (((f θ : ℂ) - ∑ lam ∈ S, c lam * e6WeylChar lam θ) + star ((f θ : ℂ) - ∑ lam ∈ S, c lam * e6WeylChar lam θ)) / 2 by
      simp [star_sub]; ring]
    calc ‖(((f θ : ℂ) - ∑ lam ∈ S, c lam * e6WeylChar lam θ) + star ((f θ : ℂ) - ∑ lam ∈ S, c lam * e6WeylChar lam θ)) / 2‖
        = ‖((f θ : ℂ) - ∑ lam ∈ S, c lam * e6WeylChar lam θ) + star ((f θ : ℂ) - ∑ lam ∈ S, c lam * e6WeylChar lam θ)‖ / 2 := by rw [norm_div, show ‖(2 : ℂ)‖ = (2 : ℝ) by norm_num]
      _ ≤ (‖(f θ : ℂ) - ∑ lam ∈ S, c lam * e6WeylChar lam θ‖ + ‖star ((f θ : ℂ) - ∑ lam ∈ S, c lam * e6WeylChar lam θ)‖) / 2 := by gcongr; exact norm_add_le _ _
      _ = ‖(f θ : ℂ) - ∑ lam ∈ S, c lam * e6WeylChar lam θ‖ := by rw [norm_star]; ring
      _ < ε := happrox θ

/-! ### 2. Exact Period Lattice of `e6TorusAngle` and 4-Way `W(E₆)`-Orbit Separation on `T⁶` -/

private lemma e6TorusAngle_tri_act (φ : Fin 6 → ℝ) (M : TriC) :
    let v := e6AngleToV φ
    let A := (albertToTri ((e6TorusAngle φ).1.1 *ᵥ triToAlbert M)).1
    let B := (albertToTri ((e6TorusAngle φ).1.1 *ᵥ triToAlbert M)).2.1
    let C := (albertToTri ((e6TorusAngle φ).1.1 *ᵥ triToAlbert M)).2.2
    (∀ i j : Fin 3, A i j = phaseC (e6TriA v i - e6TriB v j) * M.1 i j) ∧
    (∀ i j : Fin 3, B i j = phaseC (e6TriB v i - e6TriC v j) * M.2.1 i j) ∧
    (∀ i j : Fin 3, C i j = phaseC (e6TriC v i - e6TriA v j) * M.2.2 i j) := by
  dsimp only
  have hact : albertToTri ((e6TorusAngle φ).1.1 *ᵥ triToAlbert M) =
      su3CubedTri (su3Diag (e6TriA (e6AngleToV φ)) (e6TriA_sum _))
        (su3Diag (e6TriB (e6AngleToV φ)) (e6TriB_sum _))
        (su3Diag (e6TriC (e6AngleToV φ)) (e6TriC_sum _)) M := by
    rw [e6TorusAngle_eq_e6TorusV, e6TorusV_eq_su3Cubed]
    change albertToTri (triEndMat (su3CubedTri _ _ _) *ᵥ triToAlbert M) = _
    rw [triEndMat_mulVec _ (su3CubedTri_add _ _ _) (su3CubedTri_smul _ _ _), albertToTri_triToAlbert, albertToTri_triToAlbert]
  have hdiag (a b : Fin 3 → ℝ) (X : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
      (Matrix.diagonal (fun k => phaseC (a k)) * X * (Matrix.diagonal (fun k => phaseC (b k)))ᴴ) i j =
        phaseC (a i - b j) * X i j := by
    rw [Matrix.diagonal_conjTranspose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Pi.star_apply, ← phaseC_neg, sub_eq_add_neg, phaseC_add]; ring
  rw [hact]; exact ⟨fun i j => hdiag _ _ M.1 i j, fun i j => hdiag _ _ M.2.1 i j, fun i j => hdiag _ _ M.2.2 i j⟩

/-- **Exact Period Lattice of `e6TorusAngle`:** `e6TorusAngle φ₁ = e6TorusAngle φ₂ ↔ e6Exp φ₁ = e6Exp φ₂`. -/
theorem e6TorusAngle_eq_iff_e6Exp_eq (φ₁ φ₂ : Fin 6 → ℝ) :
    e6TorusAngle φ₁ = e6TorusAngle φ₂ ↔ e6Exp φ₁ = e6Exp φ₂ := by
  constructor
  · intro h
    have hA (i j : Fin 3) : phaseC (e6TriA (e6AngleToV φ₁) i - e6TriB (e6AngleToV φ₁) j) = phaseC (e6TriA (e6AngleToV φ₂) i - e6TriB (e6AngleToV φ₂) j) := by
      have hm := congrArg (fun g : CompactE6 => (albertToTri (g.1.1 *ᵥ triToAlbert (Matrix.single i j 1, 0, 0))).1 i j) h
      simpa [(e6TorusAngle_tri_act φ₁ (Matrix.single i j 1, 0, 0)).1 i j, (e6TorusAngle_tri_act φ₂ (Matrix.single i j 1, 0, 0)).1 i j] using hm
    have hC (i j : Fin 3) : phaseC (e6TriC (e6AngleToV φ₁) i - e6TriA (e6AngleToV φ₁) j) = phaseC (e6TriC (e6AngleToV φ₂) i - e6TriA (e6AngleToV φ₂) j) := by
      have hm := congrArg (fun g : CompactE6 => (albertToTri (g.1.1 *ᵥ triToAlbert (0, 0, Matrix.single i j 1))).2.2 i j) h
      simpa [(e6TorusAngle_tri_act φ₁ (0, 0, Matrix.single i j 1)).2.2 i j, (e6TorusAngle_tri_act φ₂ (0, 0, Matrix.single i j 1)).2.2 i j] using hm
    have he0 : e6Exp φ₁ 0 = e6Exp φ₂ 0 := by
      have h00 := hA 0 0; rw [show e6TriA (e6AngleToV φ₁) 0 - e6TriB (e6AngleToV φ₁) 0 = φ₁ 0 by simp [e6TriA, e6TriB, e6AngleToV]; ring,
        show e6TriA (e6AngleToV φ₂) 0 - e6TriB (e6AngleToV φ₂) 0 = φ₂ 0 by simp [e6TriA, e6TriB, e6AngleToV]; ring] at h00; exact h00
    have he5 : e6Exp φ₁ 5 = e6Exp φ₂ 5 := by
      have h11 := hA 1 1; rw [show e6TriA (e6AngleToV φ₁) 1 - e6TriB (e6AngleToV φ₁) 1 = -φ₁ 5 by simp [e6TriA, e6TriB, e6AngleToV]; ring,
        show e6TriA (e6AngleToV φ₂) 1 - e6TriB (e6AngleToV φ₂) 1 = -φ₂ 5 by simp [e6TriA, e6TriB, e6AngleToV]; ring] at h11
      have h11' := congrArg star h11; simp only [← phaseC_neg, neg_neg] at h11'; exact h11'
    have he1 : e6Exp φ₁ 1 = e6Exp φ₂ 1 := by
      have h01 := hA 0 1; rw [show e6TriA (e6AngleToV φ₁) 0 - e6TriB (e6AngleToV φ₁) 1 = φ₁ 1 + -φ₁ 5 by simp [e6TriA, e6TriB, e6AngleToV]; ring,
        show e6TriA (e6AngleToV φ₂) 0 - e6TriB (e6AngleToV φ₂) 1 = φ₂ 1 + -φ₂ 5 by simp [e6TriA, e6TriB, e6AngleToV]; ring, phaseC_add, phaseC_add, phaseC_neg, phaseC_neg] at h01
      change e6Exp φ₁ 1 * star (e6Exp φ₁ 5) = e6Exp φ₂ 1 * star (e6Exp φ₂ 5) at h01; rw [he5] at h01; exact mul_right_cancel₀ (star_ne_zero.mpr (Complex.exp_ne_zero _)) h01
    have he2 : e6Exp φ₁ 2 = e6Exp φ₂ 2 := by
      have h02 := hA 0 2; rw [show e6TriA (e6AngleToV φ₁) 0 - e6TriB (e6AngleToV φ₁) 2 = φ₁ 2 + -φ₁ 0 by simp [e6TriA, e6TriB, e6AngleToV]; ring,
        show e6TriA (e6AngleToV φ₂) 0 - e6TriB (e6AngleToV φ₂) 2 = φ₂ 2 + -φ₂ 0 by simp [e6TriA, e6TriB, e6AngleToV]; ring, phaseC_add, phaseC_add, phaseC_neg, phaseC_neg] at h02
      change e6Exp φ₁ 2 * star (e6Exp φ₁ 0) = e6Exp φ₂ 2 * star (e6Exp φ₂ 0) at h02; rw [he0] at h02; exact mul_right_cancel₀ (star_ne_zero.mpr (Complex.exp_ne_zero _)) h02
    have he4 : e6Exp φ₁ 4 = e6Exp φ₂ 4 := by
      have h20 := hC 2 0; rw [show e6TriC (e6AngleToV φ₁) 2 - e6TriA (e6AngleToV φ₁) 0 = -φ₁ 4 + φ₁ 5 by simp [e6TriC, e6TriB, e6TriA, e6AngleToV]; ring,
        show e6TriC (e6AngleToV φ₂) 2 - e6TriA (e6AngleToV φ₂) 0 = -φ₂ 4 + φ₂ 5 by simp [e6TriC, e6TriB, e6TriA, e6AngleToV]; ring, phaseC_add, phaseC_add, phaseC_neg, phaseC_neg] at h20
      change star (e6Exp φ₁ 4) * e6Exp φ₁ 5 = star (e6Exp φ₂ 4) * e6Exp φ₂ 5 at h20; rw [he5] at h20; exact star_injective (mul_right_cancel₀ (Complex.exp_ne_zero _) h20)
    have he3 : e6Exp φ₁ 3 = e6Exp φ₂ 3 := by
      have h10 := hC 1 0; rw [show e6TriC (e6AngleToV φ₁) 1 - e6TriA (e6AngleToV φ₁) 0 = -φ₁ 3 + φ₁ 4 by simp [e6TriC, e6TriB, e6TriA, e6AngleToV]; ring,
        show e6TriC (e6AngleToV φ₂) 1 - e6TriA (e6AngleToV φ₂) 0 = -φ₂ 3 + φ₂ 4 by simp [e6TriC, e6TriB, e6TriA, e6AngleToV]; ring, phaseC_add, phaseC_add, phaseC_neg, phaseC_neg] at h10
      change star (e6Exp φ₁ 3) * e6Exp φ₁ 4 = star (e6Exp φ₂ 3) * e6Exp φ₂ 4 at h10; rw [he4] at h10; exact star_injective (mul_right_cancel₀ (Complex.exp_ne_zero _) h10)
    funext k; fin_cases k; exacts [he0, he1, he2, he3, he4, he5]
  · intro h; obtain ⟨k, hk⟩ := (e6Exp_eq_iff φ₁ φ₂).mp h
    have hsh {a b : ℝ} (n : ℤ) (hab : a = b + 2 * Real.pi * (n : ℝ)) : phaseC a = phaseC b := by
      rw [hab, phaseC_add, phaseC_two_pi_mul n, mul_one]
    have hAB (a b : Fin 3) : phaseC (e6TriA (e6AngleToV φ₁) a - e6TriB (e6AngleToV φ₁) b) =
        phaseC (e6TriA (e6AngleToV φ₂) a - e6TriB (e6AngleToV φ₂) b) := by
      fin_cases a <;> fin_cases b
      exacts [hsh (k 0) (by simp only [e6TriA, e6TriB, e6AngleToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk]; push_cast; ring),
        hsh (k 1 - k 5) (by simp only [e6TriA, e6TriB, e6AngleToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk]; push_cast; ring),
        hsh (-k 0 + k 2) (by simp only [e6TriA, e6TriB, e6AngleToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk]; push_cast; ring),
        hsh (k 0 - k 1) (by simp only [e6TriA, e6TriB, e6AngleToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk]; push_cast; ring),
        hsh (-k 5) (by simp only [e6TriA, e6TriB, e6AngleToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk]; push_cast; ring),
        hsh (-k 0 - k 1 + k 2) (by simp only [e6TriA, e6TriB, e6AngleToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk]; push_cast; ring),
        hsh (k 0 - k 2 + k 5) (by simp only [e6TriA, e6TriB, e6AngleToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk]; push_cast; ring),
        hsh (k 1 - k 2) (by simp only [e6TriA, e6TriB, e6AngleToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk]; push_cast; ring),
        hsh (-k 0 + k 5) (by simp only [e6TriA, e6TriB, e6AngleToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk]; push_cast; ring)]
    have hBC (a b : Fin 3) : phaseC (e6TriB (e6AngleToV φ₁) a - e6TriC (e6AngleToV φ₁) b) =
        phaseC (e6TriB (e6AngleToV φ₂) a - e6TriC (e6AngleToV φ₂) b) := by
      fin_cases a <;> fin_cases b
      exacts [hsh (-k 0 + k 1 + k 2 - k 3) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk]; push_cast; ring),
        hsh (-k 0 + k 3 - k 4) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk]; push_cast; ring),
        hsh (-k 0 + k 4 - k 5) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk]; push_cast; ring),
        hsh (k 2 - k 3 + k 5) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk]; push_cast; ring),
        hsh (-k 1 + k 3 - k 4 + k 5) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk]; push_cast; ring),
        hsh (-k 1 + k 4) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk]; push_cast; ring),
        hsh (k 0 + k 1 - k 3) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk]; push_cast; ring),
        hsh (k 0 - k 2 + k 3 - k 4) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk]; push_cast; ring),
        hsh (k 0 - k 2 + k 4 - k 5) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk]; push_cast; ring)]
    have hCA (a b : Fin 3) : phaseC (e6TriC (e6AngleToV φ₁) a - e6TriA (e6AngleToV φ₁) b) =
        phaseC (e6TriC (e6AngleToV φ₂) a - e6TriA (e6AngleToV φ₂) b) := by
      fin_cases a <;> fin_cases b
      exacts [hsh (-k 1 - k 2 + k 3) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk]; push_cast; ring),
        hsh (-k 2 + k 3) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk]; push_cast; ring),
        hsh (-k 1 + k 3 - k 5) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk]; push_cast; ring),
        hsh (-k 3 + k 4) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk]; push_cast; ring),
        hsh (k 1 - k 3 + k 4) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk]; push_cast; ring),
        hsh (k 2 - k 3 + k 4 - k 5) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk]; push_cast; ring),
        hsh (-k 4 + k 5) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk]; push_cast; ring),
        hsh (k 1 - k 4 + k 5) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk]; push_cast; ring),
        hsh (k 2 - k 4) (by simp only [e6TriC, e6TriB, e6TriA, e6AngleToV, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, hk]; push_cast; ring)]
    refine Subtype.ext <| Subtype.ext <| Matrix.ext_of_mulVec_single fun idx => ?_
    let M : TriC := albertToTri (Pi.single idx 1)
    have hEq : albertToTri ((e6TorusAngle φ₁).1.1 *ᵥ triToAlbert M) = albertToTri ((e6TorusAngle φ₂).1.1 *ᵥ triToAlbert M) := by
      have h1 := e6TorusAngle_tri_act φ₁ M; have h2 := e6TorusAngle_tri_act φ₂ M; dsimp only at h1 h2
      exact Prod.ext (by ext a b; rw [h1.1, h2.1, hAB]) (Prod.ext (by ext a b; rw [h1.2.1, h2.2.1, hBC]) (by ext a b; rw [h1.2.2, h2.2.2, hCA]))
    have hR := congrArg triToAlbert hEq; rwa [triToAlbert_albertToTri, triToAlbert_albertToTri, triToAlbert_albertToTri] at hR

theorem e6TorusAngle_centerAngle : e6TorusAngle e6CenterAngle = e6CenterGen := by
  have h1 : e6TorusAngle (e6TorusToAngle (-(2 * Real.pi / 3)) (-(2 * Real.pi / 3)) 0) = e6CenterGen := by
    have hinv : e6AngleToTorus (e6TorusToAngle (-(2 * Real.pi / 3)) (-(2 * Real.pi / 3)) 0) = (-(2 * Real.pi / 3), -(2 * Real.pi / 3), 0) :=
      Prod.ext (by simp [e6AngleToTorus, e6TorusToAngle]; ring) (Prod.ext (by simp [e6AngleToTorus, e6TorusToAngle])
        (funext fun i => by fin_cases i <;> (simp [e6AngleToTorus, e6TorusToAngle]; ring)))
    unfold e6TorusAngle; rw [hinv]; exact e6Torus_hits_center.2
  rw [← h1, e6TorusAngle_eq_iff_e6Exp_eq, e6Exp_eq_iff]
  exact ⟨![1, 0, 0, 0, 0, -1], fun i => by fin_cases i <;> (simp [e6CenterAngle, e6TorusToAngle]; try ring)⟩

private lemma e6Exp_weylAngleAct_periodic (w : E6Weyl) (θ : Fin 6 → ℝ) (k : Fin 6 → ℤ) :
    e6Exp (e6WeylAngleAct w (fun i => θ i + 2 * Real.pi * (k i : ℝ))) = e6Exp (e6WeylAngleAct w θ) := by
  let k' : Fin 6 → ℤ := w⁻¹.valᵀ *ᵥ k
  have hlin : e6WeylAngleAct w (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = fun i => e6WeylAngleAct w θ i + 2 * Real.pi * (k' i : ℝ) := funext fun i => by
    simp only [e6WeylAngleAct, k', Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hlin, e6Exp_periodic]

private lemma e6_fund_eq_imp_all_chars_eq {φ₁ φ₂ : Fin 6 → ℝ}
    (hfund : ∀ i : Fin 6, e6WeylChar (Pi.single i 1) φ₁ = e6WeylChar (Pi.single i 1) φ₂) (lam : Fin 6 → ℕ) :
    e6WeylChar lam φ₁ = e6WeylChar lam φ₂ :=
  Subring.closure_induction (p := fun q _ => e6AlgEval φ₁ q = e6AlgEval φ₂ q)
    (by rintro _ ⟨i, rfl⟩; exact hfund i) (by simp) (by simp) (fun _ _ _ _ ha hb => by simp [ha, hb])
    (fun _ _ ha => by simp [ha]) (fun _ _ _ _ ha hb => by simp [ha, hb]) (e6_weylInv_mem_fund_subring (fun w => e6AlgAct_weylCharPoly w lam))

/-- **Exact 4-Way `W(E₆)`-Orbit Separation Theorem on `T⁶`:**
For any `φ₁, φ₂ : Fin 6 → ℝ`, `e6TorusAngle φ₁` and `e6TorusAngle φ₂` lie in the same `W(E₆)`-orbit
iff they are conjugate by a concrete Weyl normalizer `n ∈ N_{E₆}(T⁶)` iff all `e6WeylChar lam` agree
iff just the 6 fundamental characters `(χ₂₇, χ₇₈, χ₃₅₁, χ₂₉₂₅, χ₃₅₁̄, χ₂₇̄)` agree. -/
theorem e6Torus_orbit_iff_chars_eq (φ₁ φ₂ : Fin 6 → ℝ) :
    ((∃ w : E6Weyl, e6TorusAngle (e6WeylAngleAct w φ₁) = e6TorusAngle φ₂) ↔
      (∃ n : CompactE6, (∃ w : E6Weyl, ∀ φ : Fin 6 → ℝ, n * e6TorusAngle φ * n⁻¹ = e6TorusAngle (e6WeylAngleAct w φ)) ∧
        n * e6TorusAngle φ₁ * n⁻¹ = e6TorusAngle φ₂)) ∧
    ((∃ w : E6Weyl, e6TorusAngle (e6WeylAngleAct w φ₁) = e6TorusAngle φ₂) ↔
      ∀ lam : Fin 6 → ℕ, e6WeylChar lam φ₁ = e6WeylChar lam φ₂) ∧
    ((∃ w : E6Weyl, e6TorusAngle (e6WeylAngleAct w φ₁) = e6TorusAngle φ₂) ↔
      ∀ i : Fin 6, e6WeylChar (Pi.single i 1) φ₁ = e6WeylChar (Pi.single i 1) φ₂) ∧
    ((∃ w : E6Weyl, e6TorusAngle (e6WeylAngleAct w φ₁) = e6TorusAngle φ₂) ↔
      e6WeylChar ![1, 0, 0, 0, 0, 0] φ₁ = e6WeylChar ![1, 0, 0, 0, 0, 0] φ₂ ∧
      e6WeylChar ![0, 1, 0, 0, 0, 0] φ₁ = e6WeylChar ![0, 1, 0, 0, 0, 0] φ₂ ∧
      e6WeylChar ![0, 0, 1, 0, 0, 0] φ₁ = e6WeylChar ![0, 0, 1, 0, 0, 0] φ₂ ∧
      e6WeylChar ![0, 0, 0, 1, 0, 0] φ₁ = e6WeylChar ![0, 0, 0, 1, 0, 0] φ₂ ∧
      e6WeylChar ![0, 0, 0, 0, 1, 0] φ₁ = e6WeylChar ![0, 0, 0, 0, 1, 0] φ₂ ∧
      e6WeylChar ![0, 0, 0, 0, 0, 1] φ₁ = e6WeylChar ![0, 0, 0, 0, 0, 1] φ₂) := by
  have horb_all : (∃ w : E6Weyl, e6TorusAngle (e6WeylAngleAct w φ₁) = e6TorusAngle φ₂) ↔
      ∀ lam : Fin 6 → ℕ, e6WeylChar lam φ₁ = e6WeylChar lam φ₂ := by
    constructor
    · rintro ⟨w, hw⟩ lam; obtain ⟨k, hk⟩ := (e6Exp_eq_iff _ _).mp ((e6TorusAngle_eq_iff_e6Exp_eq _ _).mp hw.symm)
      rw [show φ₂ = fun i => e6WeylAngleAct w φ₁ i + 2 * Real.pi * (k i : ℝ) from funext hk,
        (e6WeylChar_props lam).2.1 k (e6WeylAngleAct w φ₁), (e6WeylChar_props lam).2.2.1 w φ₁]
    · intro hall; by_contra hnot; push Not at hnot
      let bump : (Fin 6 → ℝ) → ℝ := fun θ => ∏ w ∈ e6WeylSet, dist (e6Exp (e6WeylAngleAct w θ)) (e6Exp φ₁)
      have hcont_act (w : E6Weyl) : Continuous (e6WeylAngleAct w) := continuous_pi fun i => by
        unfold e6WeylAngleAct; simp only [Matrix.mulVec, dotProduct]; exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
      have hcont : Continuous bump := continuous_finsetProd _ fun w _ => (continuous_e6Exp.comp (hcont_act w)).dist continuous_const
      have hper (θ : Fin 6 → ℝ) (k : Fin 6 → ℤ) : bump (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = bump θ :=
        Finset.prod_congr rfl fun w _ => by rw [e6Exp_weylAngleAct_periodic]
      have hinv (u : E6Weyl) (θ : Fin 6 → ℝ) : bump (e6WeylAngleAct u θ) = bump θ :=
        Finset.prod_bij (fun w _ => w * u) (fun _ _ => mem_e6WeylSet _) (fun _ _ _ _ h => mul_right_cancel h)
          (fun v _ => ⟨v * u⁻¹, mem_e6WeylSet _, by simp⟩) (fun w _ => by rw [e6WeylAngleAct_mul])
      have hb1 : bump φ₁ = 0 := Finset.prod_eq_zero (mem_e6WeylSet 1) (by rw [e6WeylAngleAct_one, dist_self])
      have hb2 : 0 < bump φ₂ := Finset.prod_pos fun w _ => dist_pos.mpr fun hEq => by
        obtain ⟨k, hk⟩ := (e6Exp_eq_iff _ _).mp hEq
        have he2 := congrArg (fun φ => e6Exp (e6WeylAngleAct w⁻¹ φ)) (funext hk)
        rw [e6Exp_weylAngleAct_periodic, ← e6WeylAngleAct_mul, inv_mul_cancel, e6WeylAngleAct_one] at he2
        exact hnot w⁻¹ ((e6TorusAngle_eq_iff_e6Exp_eq _ _).mpr he2.symm)
      obtain ⟨S, c, _, happrox, _⟩ := e6_torus_real_class_function_uniform_approx_by_chars bump hcont hper hinv (half_pos hb2)
      have hp_eq : ∑ lam ∈ S, c lam * e6WeylChar lam φ₁ = ∑ lam ∈ S, c lam * e6WeylChar lam φ₂ :=
        Finset.sum_congr rfl fun lam _ => by rw [hall lam]
      have h1 := happrox φ₁; have h2 := happrox φ₂; rw [hb1, zero_sub, abs_neg] at h1; rw [← hp_eq] at h2
      linarith [(abs_lt.mp h1).1, (abs_lt.mp h1).2, (abs_lt.mp h2).1, (abs_lt.mp h2).2]
  have horb_fund : (∃ w : E6Weyl, e6TorusAngle (e6WeylAngleAct w φ₁) = e6TorusAngle φ₂) ↔
      ∀ i : Fin 6, e6WeylChar (Pi.single i 1) φ₁ = e6WeylChar (Pi.single i 1) φ₂ :=
    ⟨fun h i => horb_all.mp h (Pi.single i 1), fun h => horb_all.mpr (e6_fund_eq_imp_all_chars_eq h)⟩
  have hnorm : (∃ w : E6Weyl, e6TorusAngle (e6WeylAngleAct w φ₁) = e6TorusAngle φ₂) ↔
      ∃ n : CompactE6, (∃ w : E6Weyl, ∀ φ : Fin 6 → ℝ, n * e6TorusAngle φ * n⁻¹ = e6TorusAngle (e6WeylAngleAct w φ)) ∧
        n * e6TorusAngle φ₁ * n⁻¹ = e6TorusAngle φ₂ :=
    ⟨fun ⟨w, hw⟩ => let ⟨n, hn⟩ := compactE6_realizes_all_weyl w; ⟨n, ⟨w, hn⟩, by rw [hn φ₁, hw]⟩,
     fun ⟨_, ⟨w, hn⟩, hc⟩ => ⟨w, by rw [← hn φ₁, hc]⟩⟩
  have hs0 : Pi.single (0 : Fin 6) (1 : ℕ) = ![1, 0, 0, 0, 0, 0] := by decide
  have hs1 : Pi.single (1 : Fin 6) (1 : ℕ) = ![0, 1, 0, 0, 0, 0] := by decide
  have hs2 : Pi.single (2 : Fin 6) (1 : ℕ) = ![0, 0, 1, 0, 0, 0] := by decide
  have hs3 : Pi.single (3 : Fin 6) (1 : ℕ) = ![0, 0, 0, 1, 0, 0] := by decide
  have hs4 : Pi.single (4 : Fin 6) (1 : ℕ) = ![0, 0, 0, 0, 1, 0] := by decide
  have hs5 : Pi.single (5 : Fin 6) (1 : ℕ) = ![0, 0, 0, 0, 0, 1] := by decide
  refine ⟨hnorm, horb_all, horb_fund, horb_fund.trans ⟨fun h =>
    ⟨by rw [← hs0]; exact h 0, by rw [← hs1]; exact h 1, by rw [← hs2]; exact h 2,
     by rw [← hs3]; exact h 3, by rw [← hs4]; exact h 4, by rw [← hs5]; exact h 5⟩,
    fun ⟨h0, h1, h2, h3, h4, h5⟩ i => by
      fin_cases i; exacts [by change e6WeylChar (Pi.single (0 : Fin 6) 1) _ = e6WeylChar (Pi.single (0 : Fin 6) 1) _; rwa [hs0],
        by change e6WeylChar (Pi.single (1 : Fin 6) 1) _ = e6WeylChar (Pi.single (1 : Fin 6) 1) _; rwa [hs1],
        by change e6WeylChar (Pi.single (2 : Fin 6) 1) _ = e6WeylChar (Pi.single (2 : Fin 6) 1) _; rwa [hs2],
        by change e6WeylChar (Pi.single (3 : Fin 6) 1) _ = e6WeylChar (Pi.single (3 : Fin 6) 1) _; rwa [hs3],
        by change e6WeylChar (Pi.single (4 : Fin 6) 1) _ = e6WeylChar (Pi.single (4 : Fin 6) 1) _; rwa [hs4],
        by change e6WeylChar (Pi.single (5 : Fin 6) 1) _ = e6WeylChar (Pi.single (5 : Fin 6) 1) _; rwa [hs5]]⟩⟩

/-! ### 3. Concrete Non-Trivial Sanity Checks & Master Summary Theorem -/

/-- Concrete sanity checks: regular point with `‖e6WeylDenom‖² > 0`, singular point `0` with
`e6WeylDenom 0 = 0`, separating `27` from `27̄` at `e6CenterAngle`, separating the 3 `ℤ₃` center
elements `(1, e6CenterGen, e6CenterGen²)` into distinct `W(E₆)`-orbits, and a concrete non-trivial
`W(E₆)`-orbit match. -/
theorem e6_character_density_sanity :
    (∃ θ : Fin 6 → ℝ, 0 < ‖e6WeylDenom θ‖ ^ 2) ∧ e6WeylDenom 0 = 0 ∧
    (e6WeylChar ![1, 0, 0, 0, 0, 0] e6CenterAngle = 27 * omega3 ∧
      e6WeylChar ![0, 0, 0, 0, 0, 1] e6CenterAngle = 27 * omega3 ^ 2 ∧
      e6WeylChar ![1, 0, 0, 0, 0, 0] e6CenterAngle ≠ star (e6WeylChar ![1, 0, 0, 0, 0, 0] e6CenterAngle)) ∧
    (e6GroupChar27 (e6TorusAngle 0) = 27 ∧ e6GroupChar27 (e6TorusAngle e6CenterAngle) = 27 * omega3 ∧
      e6GroupChar27 (e6TorusAngle (2 • e6CenterAngle)) = 27 * omega3 ^ 2 ∧
      (¬ ∃ w : E6Weyl, e6TorusAngle (e6WeylAngleAct w 0) = e6TorusAngle e6CenterAngle) ∧
      (¬ ∃ w : E6Weyl, e6TorusAngle (e6WeylAngleAct w e6CenterAngle) = e6TorusAngle (2 • e6CenterAngle))) ∧
    (∃ w : E6Weyl, e6WeylAngleAct w ![0, 0, 1, 0, 0, 0] = ![1, 0, 1, 0, 0, 0] ∧
      ∀ lam : Fin 6 → ℕ, e6WeylChar lam ![0, 0, 1, 0, 0, 0] = e6WeylChar lam ![1, 0, 1, 0, 0, 0]) := by
  have hreg : ∃ θ : Fin 6 → ℝ, 0 < ‖e6WeylDenom θ‖ ^ 2 := by
    let θ₀ : Fin 6 → ℝ := (Real.pi / 40) • fun k => ((e6Gram *ᵥ e6Rho) k : ℝ)
    refine ⟨θ₀, e6WeylDenom_norm_sq_pos_of_regular fun α hα => ?_⟩
    have hdotG : ∑ i : Fin 6, (α i : ℝ) * ((e6Gram *ᵥ e6Rho) i : ℝ) = (e6Height α : ℝ) := by
      exact_mod_cast (rfl : α ⬝ᵥ (e6Gram *ᵥ e6Rho) = e6Height α)
    have hval : (∑ i : Fin 6, (α i : ℝ) * θ₀ i) / 2 = (((e6Height α : ℝ) / 2) * (Real.pi / 40)) := by
      simp_rw [θ₀, Pi.smul_apply, smul_eq_mul, mul_left_comm _ (Real.pi / 40), ← Finset.mul_sum]; rw [hdotG]; ring
    have hposR : (0 : ℝ) < (e6Height α : ℝ) := by exact_mod_cast e6_posRoots_height_pos α hα
    have hle : (e6Height α : ℝ) ≤ 33 := by
      exact_mod_cast (show ∀ β ∈ e6PosRootsList, e6Height β ≤ 33 by decide) α (List.mem_toFinset.mp hα)
    rw [hval]; exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos]))
  have hsing : e6WeylDenom 0 = 0 := by
    rw [e6_weylDenom_eq_trig, Finset.prod_eq_zero (e6Refl_posRoots 0).2.2.1 (by simp)]; simp
  have h27_c : e6WeylChar ![1, 0, 0, 0, 0, 0] e6CenterAngle = 27 * omega3 := by
    have htri := (e6WeylChar_props ![1, 0, 0, 0, 0, 0]).2.2.2.2.1 0
    rw [zero_add, show (e6CenterCharge (e6DomWeight ![1, 0, 0, 0, 0, 0])).val = 1 by decide,
      pow_one, (e6_fundamental_chars_and_tensor_ring 0).2.1.2.1] at htri; rw [htri]; ring
  have h27b_c : e6WeylChar ![0, 0, 0, 0, 0, 1] e6CenterAngle = 27 * omega3 ^ 2 := by
    rw [show ![0, 0, 0, 0, 0, 1] = e6ConjWt ![1, 0, 0, 0, 0, 0] by decide, (e6WeylChar_props _).2.2.2.1, h27_c,
      star_mul', star_ofNat, omega3_star, mul_comm]
  have h27_ne : e6WeylChar ![1, 0, 0, 0, 0, 0] e6CenterAngle ≠ star (e6WeylChar ![1, 0, 0, 0, 0, 0] e6CenterAngle) := by
    rw [h27_c, star_mul', star_ofNat, omega3_star]
    exact fun h => omega3_ne_sq (mul_left_cancel₀ (by norm_num : (27 : ℂ) ≠ 0) (by simpa [mul_comm] using h))
  have hg0 : e6GroupChar27 (e6TorusAngle 0) = 27 := by rw [e6TorusAngle_zero]; exact (e6GroupChars_continuous_and_conj 1).2.2.1
  have hg1 : e6GroupChar27 (e6TorusAngle e6CenterAngle) = 27 * omega3 := by rw [(e6GroupChars_on_torus 1 _).2.1, h27_c]
  have hg2 : e6GroupChar27 (e6TorusAngle (2 • e6CenterAngle)) = 27 * omega3 ^ 2 := by
    rw [(e6GroupChars_on_torus 1 _).2.1, show 2 • e6CenterAngle = e6CenterAngle + e6CenterAngle by rw [two_nsmul],
      (e6WeylChar_props ![1, 0, 0, 0, 0, 0]).2.2.2.2.1, show (e6CenterCharge (e6DomWeight ![1, 0, 0, 0, 0, 0])).val = 1 by decide,
      pow_one, h27_c]; ring
  have hno01 : ¬ ∃ w : E6Weyl, e6TorusAngle (e6WeylAngleAct w 0) = e6TorusAngle e6CenterAngle := fun h => by
    have heq := (e6Torus_orbit_iff_chars_eq 0 e6CenterAngle).2.1.mp h ![1, 0, 0, 0, 0, 0]
    rw [(e6_fundamental_chars_and_tensor_ring 0).2.1.2.1, h27_c] at heq
    exact omega3_ne_one (mul_left_cancel₀ (by norm_num : (27 : ℂ) ≠ 0) (by simpa using heq.symm))
  have hno12 : ¬ ∃ w : E6Weyl, e6TorusAngle (e6WeylAngleAct w e6CenterAngle) = e6TorusAngle (2 • e6CenterAngle) := fun h => by
    have heq := (e6Torus_orbit_iff_chars_eq e6CenterAngle (2 • e6CenterAngle)).2.1.mp h ![1, 0, 0, 0, 0, 0]
    rw [h27_c, ← (e6GroupChars_on_torus 1 (2 • e6CenterAngle)).2.1, hg2] at heq
    exact omega3_ne_sq (mul_left_cancel₀ (by norm_num : (27 : ℂ) ≠ 0) heq)
  have hact0 : e6WeylAngleAct (e6Refl 0) ![0, 0, 1, 0, 0, 0] = ![1, 0, 1, 0, 0, 0] := by
    ext i; unfold e6WeylAngleAct; rw [e6Refl_inv]
    fin_cases i <;> (simp [e6Refl, e6ReflMat, e6Cartan, Matrix.mulVec, dotProduct, Fin.sum_univ_six]; try norm_num)
  exact ⟨hreg, hsing, ⟨h27_c, h27b_c, h27_ne⟩, ⟨hg0, hg1, hg2, hno01, hno12⟩,
    e6Refl 0, hact0, (e6Torus_orbit_iff_chars_eq _ _).2.1.mp ⟨e6Refl 0, by rw [hact0]⟩⟩

/-- **Master Summary: All-Weight `E₆` Weyl Character Ring, Universal 6D Torus Orthonormality,
Steinberg 6-Fundamental Generation, Exact 4-Way `W(E₆)`-Orbit Separation on `T⁶`,
`E₆ → F₄` & `E₆ → (Spin(10)×U(1))/ℤ₄` Branching, and Stone–Weierstrass Uniform Density.** -/
theorem compact_e6_character_ring_and_density_master :
    (e6PosRoots.card = 36 ∧ (∀ θ, e6WeylDenom θ = e6WeylDenomProd θ) ∧
      (∀ θ, e6WeylDenom θ = (2 ^ 36 : ℂ) * ∏ α ∈ e6PosRoots, (Real.sin ((∑ i : Fin 6, (α i : ℝ) * θ i) / 2) : ℂ)) ∧
      ∀ θ, (∀ α ∈ e6PosRoots, Real.sin ((∑ i : Fin 6, (α i : ℝ) * θ i) / 2) ≠ 0) → 0 < ‖e6WeylDenom θ‖ ^ 2) ∧
    (∀ lam mu : Fin 6 → ℕ,
      ((1 : ℂ) / ((51840 : ℂ) * (2 * Real.pi : ℂ) ^ 6)) *
        torusIntegral 6 (fun θ => star (e6WeylChar lam θ) * e6WeylChar mu θ * ((‖e6WeylDenom θ‖ ^ 2 : ℝ) : ℂ)) =
        if lam = mu then 1 else 0) ∧
    (∀ lam : Fin 6 → ℕ, ∀ θ : Fin 6 → ℝ,
      e6WeylChar (e6ConjWt lam) θ = star (e6WeylChar lam θ) ∧
      e6WeylChar lam (θ + e6CenterAngle) = omega3 ^ (e6CenterCharge (e6DomWeight lam)).val * e6WeylChar lam θ) ∧
    (∀ θ : Fin 6 → ℝ,
      (e6WeylChar ![0, 0, 0, 0, 0, 0] 0 = 1 ∧ e6WeylChar ![1, 0, 0, 0, 0, 0] 0 = 27 ∧
        e6WeylChar ![0, 0, 0, 0, 0, 1] 0 = 27 ∧ e6WeylChar ![0, 1, 0, 0, 0, 0] 0 = 78 ∧
        e6WeylChar ![0, 0, 1, 0, 0, 0] 0 = 351 ∧ e6WeylChar ![0, 0, 0, 0, 1, 0] 0 = 351 ∧
        e6WeylChar ![0, 0, 0, 1, 0, 0] 0 = 2925) ∧
      e6Char27 θ * e6Char27Bar θ = 1 + e6Char78 θ + e6WeylChar ![1, 0, 0, 0, 0, 1] θ ∧
      (e6Char27 θ ^ 2 - e6Char27 (2 • θ)) / 2 = e6WeylChar ![0, 0, 1, 0, 0, 0] θ ∧
      (e6Char27 θ ^ 2 + e6Char27 (2 • θ)) / 2 = e6Char27Bar θ + e6WeylChar ![2, 0, 0, 0, 0, 0] θ ∧
      (e6Char27 θ ^ 3 - 3 * e6Char27 θ * e6Char27 (2 • θ) + 2 * e6Char27 (3 • θ)) / 6 = e6WeylChar ![0, 0, 0, 1, 0, 0] θ) ∧
    (∀ p : E6Alg, (∀ w : E6Weyl, e6AlgAct w p = p) → p ∈ Subring.closure (Set.range e6FundCharPoly)) ∧
    ((∀ θ : Fin 4 → ℝ, e6WeylChar ![1, 0, 0, 0, 0, 0] (e6TorusToAngle 0 0 θ) = 1 + f4WeylChar ![0, 0, 0, 1] θ ∧
        e6WeylChar ![0, 1, 0, 0, 0, 0] (e6TorusToAngle 0 0 θ) = f4WeylChar ![1, 0, 0, 0] θ + f4WeylChar ![0, 0, 0, 1] θ) ∧
      (∀ (θ : Fin 5 → ℝ) (φ : ℝ),
        e6WeylChar ![1, 0, 0, 0, 0, 0] (e6Spin10U1Angle θ φ) =
          phaseC (4 * φ) + phaseC (-2 * φ) * (∑ j : Fin 5, 2 * (Real.cos (θ j) : ℂ)) + phaseC φ * spin10SpinorChar θ ∧
        e6WeylChar ![0, 1, 0, 0, 0, 0] (e6Spin10U1Angle θ φ) =
          1 + spin10AdjChar θ + phaseC (-3 * φ) * spin10SpinorChar θ + phaseC (3 * φ) * star (spin10SpinorChar θ))) ∧
    (∀ φ₁ φ₂ : Fin 6 → ℝ,
      (∃ w : E6Weyl, e6TorusAngle (e6WeylAngleAct w φ₁) = e6TorusAngle φ₂) ↔
      ∀ i : Fin 6, e6WeylChar (Pi.single i 1) φ₁ = e6WeylChar (Pi.single i 1) φ₂) ∧
    (∀ (f : (Fin 6 → ℝ) → ℂ), Continuous f →
      (∀ θ (k : Fin 6 → ℤ), f (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = f θ) →
      (∀ w θ, f (e6WeylAngleAct w θ) = f θ) → ∀ {ε : ℝ}, 0 < ε →
      ∃ (S : Finset (Fin 6 → ℕ)) (c : (Fin 6 → ℕ) → ℂ), ∀ θ, ‖f θ - ∑ lam ∈ S, c lam * e6WeylChar lam θ‖ < ε) :=
  ⟨⟨e6_root_and_weight_cards.2.1, e6_weylDenom_eq_prod, e6_weylDenom_eq_trig, fun _ h => e6WeylDenom_norm_sq_pos_of_regular h⟩,
   e6_all_dominant_torus_orthogonality,
   fun lam θ => ⟨(e6WeylChar_props lam).2.2.2.1 θ, (e6WeylChar_props lam).2.2.2.2.1 θ⟩,
   fun θ => let h := e6_fundamental_chars_and_tensor_ring θ
     ⟨⟨h.2.1.1, h.2.1.2.1, h.2.1.2.2.1, h.2.1.2.2.2.1, h.2.1.2.2.2.2.1, h.2.1.2.2.2.2.2.1, h.2.1.2.2.2.2.2.2.1⟩,
      h.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩,
   fun _ h => e6_weylInv_mem_fund_subring h,
   ⟨fun θ => ⟨(e6_to_f4_char_branching θ).2.1, (e6_to_f4_char_branching θ).2.2.2⟩,
    fun θ φ => ⟨(e6_to_spin10_u1_char_branching θ φ).2.2.1, (e6_to_spin10_u1_char_branching θ φ).2.2.2⟩⟩,
   fun φ₁ φ₂ => (e6Torus_orbit_iff_chars_eq φ₁ φ₂).2.2.1,
   fun f hc hp hi _ hε => e6_torus_class_function_uniform_approx_by_chars f hc hp hi hε⟩

end
end EverythingIsALie.CompactLie.E6Chars
