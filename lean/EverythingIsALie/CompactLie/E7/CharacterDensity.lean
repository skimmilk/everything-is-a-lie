/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E7.TensorAndBranching
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Compact `E₇` Stone–Weierstrass Uniform Density, Exact 4-Way `W(E₇)`-Orbit Separation & Master Summary

Builds on `CompactE7WeylDenom`, `CompactE7AllWeightChars`, `CompactE7TensorAndBranching`, and
`CompactE6CharacterDensity` to prove:
1. **Complex & Real Stone–Weierstrass Uniform Density** on `T⁷ / W(E₇)`
   (`e7_torus_class_function_uniform_approx_by_chars` and
   `e7_torus_real_class_function_uniform_approx_by_chars`): every continuous `2π`-periodic
   `W(E₇)`-invariant complex (or real) function on `ℝ⁷` is uniformly approximated by finite
   linear combinations of `e7WeylChar lam` (real-valued `ℝ`-linear combinations for real functions,
   since every `E₇` character is strictly real via `-1 ∈ W(E₇)`).
2. **Exact Period Lattice of `e7TorusAngle`** (`e7TorusAngle_eq_iff_e7Exp_eq`) and
   `e7TorusAngle e7CenterAngle = CompactE7Group.e7NegOne`.
3. **Exact 4-Way `W(E₇)`-Orbit Separation on `T⁷`** (`e7Torus_orbit_iff_chars_eq`):
   `W(E₇)`-orbit ↔ concrete normalizer conjugacy in `N_{E₇}(T⁷)` ↔ all `e7WeylChar lam` agree ↔
   just the 7 fundamental characters `(133, 912, 8645, 365750, 27664, 1539, 56)` agree.
4. Concrete sanity checks (regular/singular `e7WeylDenom`, separating the two `ℤ₂` center elements
   `1` vs `-1` via `χ₅₆(0) = 56 ≠ -56 = χ₅₆(z₂)` while `χ₁₃₃(0) = 133 = χ₁₃₃(z₂)`, and a concrete
   non-trivial `W(E₇)` orbit) and `compact_e7_character_ring_and_density_master`.
-/

namespace EverythingIsALie.CompactLie.E7Chars
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.F4Group EverythingIsALie.CompactLie.E6 EverythingIsALie.CompactLie.E6Group
open EverythingIsALie.CompactLie.E6GUT EverythingIsALie.CompactLie.E7
open EverythingIsALie.CompactLie.E7Group EverythingIsALie.CompactLie.E7Weyl
noncomputable section

private lemma card_e7WeylSet : e7WeylSet.card = 2903040 := by
  rw [e7WeylSet, e7FrozenUniv_eq, Finset.card_univ, card_e7Weyl]

/-! ### 1. Complex & Real Stone–Weierstrass Uniform Density on `T⁷ / W(E₇)` -/

/-- The standard 7-torus coordinate map `θ ↦ (e^{i θ₀}, …, e^{i θ₆})`. -/
def e7Exp (θ : Fin 7 → ℝ) : Fin 7 → ℂ := fun i => Complex.exp ((θ i : ℂ) * Complex.I)

/-- The compact 7-torus `T⁷ = range(e7Exp) ⊂ ℂ⁷`. -/
abbrev E7Torus7 : Set (Fin 7 → ℂ) := Set.range e7Exp

private lemma continuous_e7Exp : Continuous e7Exp :=
  continuous_pi fun i => Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_apply i)).mul continuous_const)

private lemma e7Exp_periodic (θ : Fin 7 → ℝ) (k : Fin 7 → ℤ) :
    e7Exp (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = e7Exp θ := funext fun i => by
  simp only [e7Exp, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast,
    add_mul, Complex.exp_add, show 2 * (Real.pi : ℂ) * (k i : ℂ) * Complex.I = (k i : ℂ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma e7Exp_eq_iff (θ₁ θ₂ : Fin 7 → ℝ) :
    e7Exp θ₁ = e7Exp θ₂ ↔ ∃ k : Fin 7 → ℤ, ∀ i, θ₁ i = θ₂ i + 2 * Real.pi * (k i : ℝ) := by
  refine ⟨fun h => ?_, fun ⟨k, hk⟩ => by rw [show θ₁ = fun i => θ₂ i + 2 * Real.pi * (k i : ℝ) from funext hk, e7Exp_periodic]⟩
  have hex (i : Fin 7) : ∃ n : ℤ, θ₁ i = θ₂ i + 2 * Real.pi * (n : ℝ) := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (congrFun h i)
    have him := congrArg Complex.im hn
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
    exact ⟨n, by linarith⟩
  exact ⟨fun i => (hex i).choose, fun i => (hex i).choose_spec⟩

private abbrev e7Cube : Set (Fin 7 → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) (2 * Real.pi))
private lemma isCompact_e7Cube : IsCompact e7Cube := isCompact_univ_pi fun _ => isCompact_Icc

private lemma e7Exp_image_cube : e7Exp '' e7Cube = E7Torus7 := by
  refine Set.Subset.antisymm (Set.image_subset_range _ _) ?_
  rintro _ ⟨θ, rfl⟩; let k : Fin 7 → ℤ := fun i => Int.floor (θ i / (2 * Real.pi))
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨fun i => θ i + 2 * Real.pi * (-k i : ℤ), fun i _ => ?_, e7Exp_periodic θ (fun i => -k i)⟩
  have hlo : (k i : ℝ) * (2 * Real.pi) ≤ θ i := (le_div_iff₀ h2pi).mp (Int.floor_le _)
  have hhi : θ i < ((k i : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
  exact ⟨by simp only [Int.cast_neg]; linarith, by simp only [Int.cast_neg]; linarith⟩

private instance compactSpace_e7Torus7 : CompactSpace E7Torus7 :=
  isCompact_iff_compactSpace.mp (e7Exp_image_cube ▸ isCompact_e7Cube.image continuous_e7Exp)

private lemma e7Torus7_ne_zero (z : E7Torus7) (i : Fin 7) : z.1 i ≠ 0 := by
  obtain ⟨θ, hθ⟩ := z.2; rw [← hθ]; exact Complex.exp_ne_zero _

private lemma e7Torus7_star (z : E7Torus7) (i : Fin 7) : star (z.1 i) = (z.1 i)⁻¹ := by
  obtain ⟨θ, hθ⟩ := z.2; rw [← hθ, e7Exp, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]; simp [Complex.conj_ofReal]

private def e7TorusMonomial (c : Fin 7 → ℤ) : C(E7Torus7, ℂ) :=
  ⟨fun z => ∏ i : Fin 7, (z.1 i) ^ (c i),
    continuous_finsetProd _ fun i _ => ((continuous_apply i).comp continuous_subtype_val).zpow₀ (c i) (fun z => Or.inl (e7Torus7_ne_zero z i))⟩

private lemma e7TorusMonomial_eval (c : Fin 7 → ℤ) (θ : Fin 7 → ℝ) :
    e7TorusMonomial c ⟨e7Exp θ, ⟨θ, rfl⟩⟩ = torusChar 7 c θ := by
  change ∏ i : Fin 7, (e7Exp θ i) ^ (c i) = ∏ i : Fin 7, Complex.exp ((c i : ℂ) * (θ i : ℂ) * Complex.I)
  exact Finset.prod_congr rfl fun i _ => by rw [e7Exp, ← Complex.exp_int_mul]; congr 1; ring

private abbrev e7TrigSubmodule : Submodule ℂ C(E7Torus7, ℂ) := Submodule.span ℂ (Set.range e7TorusMonomial)

private def e7TrigStarSubalgebra : StarSubalgebra ℂ C(E7Torus7, ℂ) where
  carrier := e7TrigSubmodule
  mul_mem' {x y} hx hy := Submodule.span_induction (p := fun x _ => x * y ∈ e7TrigSubmodule) (by
    rintro _ ⟨c, rfl⟩
    exact Submodule.span_induction (p := fun y _ => e7TorusMonomial c * y ∈ e7TrigSubmodule) (by
      rintro _ ⟨d, rfl⟩
      rw [show e7TorusMonomial c * e7TorusMonomial d = e7TorusMonomial (c + d) by
        ext z; simp only [e7TorusMonomial, ContinuousMap.mul_apply, ContinuousMap.coe_mk, ← Finset.prod_mul_distrib, Pi.add_apply]
        exact Finset.prod_congr rfl fun i _ => (zpow_add₀ (e7Torus7_ne_zero z i) (c i) (d i)).symm]
      exact Submodule.subset_span ⟨c + d, rfl⟩)
      (by simp) (fun _ _ _ _ hu hv => by rw [mul_add]; exact Submodule.add_mem _ hu hv) (fun a _ _ hu => by rw [mul_smul_comm]; exact Submodule.smul_mem _ a hu) hy)
    (by simp) (fun _ _ _ _ hu hv => by rw [add_mul]; exact Submodule.add_mem _ hu hv) (fun a _ _ hu => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hu) hx
  one_mem' := by rw [show (1 : C(E7Torus7, ℂ)) = e7TorusMonomial 0 by ext z; simp [e7TorusMonomial]]; exact Submodule.subset_span ⟨0, rfl⟩
  add_mem' hx hy := Submodule.add_mem _ hx hy; zero_mem' := Submodule.zero_mem _
  algebraMap_mem' a := by rw [show (algebraMap ℂ C(E7Torus7, ℂ)) a = a • e7TorusMonomial 0 by ext z; simp [e7TorusMonomial]]; exact Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩)
  star_mem' {x} hx := Submodule.span_induction (p := fun x _ => star x ∈ e7TrigSubmodule) (by
    rintro _ ⟨c, rfl⟩
    rw [show star (e7TorusMonomial c) = e7TorusMonomial (-c) by
      ext z; simp only [e7TorusMonomial, ContinuousMap.star_apply, ContinuousMap.coe_mk, star_prod, Pi.neg_apply]
      exact Finset.prod_congr rfl fun i _ => by rw [star_zpow₀, e7Torus7_star z i, inv_zpow', zpow_neg]]
    exact Submodule.subset_span ⟨-c, rfl⟩)
    (by simp) (fun _ _ _ _ hu hv => by rw [star_add]; exact Submodule.add_mem _ hu hv) (fun a _ _ hu => by rw [star_smul]; exact Submodule.smul_mem _ (star a) hu) hx

private lemma e7TrigStarSubalgebra_separatesPoints : e7TrigStarSubalgebra.SeparatesPoints := fun x y hxy => by
  obtain ⟨i, hi⟩ : ∃ i : Fin 7, x.1 i ≠ y.1 i := by by_contra hall; push Not at hall; exact hxy (Subtype.ext (funext hall))
  refine ⟨e7TorusMonomial (Pi.single i 1), ⟨e7TorusMonomial (Pi.single i 1), Submodule.subset_span ⟨Pi.single i 1, rfl⟩, rfl⟩, ?_⟩
  have heval (z : E7Torus7) : e7TorusMonomial (Pi.single i 1) z = z.1 i := by
    simp only [e7TorusMonomial, ContinuousMap.coe_mk]
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (fun h => (h (Finset.mem_univ _)).elim)]; simp
  rw [heval x, heval y]; exact hi

private lemma e7AlgEval_weylInv_mem_char_span {p : E7Alg} (hinv : ∀ w : E7Weyl, e7AlgAct w p = p) :
    (fun θ : Fin 7 → ℝ => e7AlgEval θ p) ∈ Submodule.span ℂ (Set.range e7WeylChar) :=
  AddSubgroup.closure_induction (p := fun q _ => (fun θ => e7AlgEval θ q) ∈ Submodule.span ℂ (Set.range e7WeylChar))
    (by rintro _ ⟨lam, rfl⟩; exact Submodule.subset_span ⟨lam, rfl⟩) (by simp only [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ ha hb => by simp only [map_add]; exact Submodule.add_mem _ ha hb)
    (fun _ _ ha => by simp only [map_neg]; exact Submodule.neg_mem _ ha) (e7_weylInv_mem_char_span hinv)

/-- **Complex Stone–Weierstrass Uniform Density on `T⁷ / W(E₇)`:**
Every continuous `2π`-periodic `W(E₇)`-invariant complex function `f : (Fin 7 → ℝ) → ℂ` is
uniformly approximated to within any `ε > 0` by a finite `ℂ`-linear combination of `e7WeylChar lam`. -/
theorem e7_torus_class_function_uniform_approx_by_chars
    (f : (Fin 7 → ℝ) → ℂ) (hcont : Continuous f)
    (hper : ∀ (θ : Fin 7 → ℝ) (k : Fin 7 → ℤ), f (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = f θ)
    (hinv : ∀ (w : E7Weyl) (θ : Fin 7 → ℝ), f (e7WeylAngleAct w θ) = f θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (Fin 7 → ℕ)) (c : (Fin 7 → ℕ) → ℂ),
      ∀ θ : Fin 7 → ℝ, ‖f θ - ∑ lam ∈ S, c lam * e7WeylChar lam θ‖ < ε := by
  have : CompactSpace e7Cube := isCompact_iff_compactSpace.mp isCompact_e7Cube
  let π : e7Cube → E7Torus7 := fun x => ⟨e7Exp x.1, ⟨x.1, rfl⟩⟩
  have hπ_cont : Continuous π := (continuous_e7Exp.comp continuous_subtype_val).subtype_mk _
  have hπ_quot : Topology.IsQuotientMap π := hπ_cont.isClosedMap.isQuotientMap hπ_cont fun z => by
    have hz : z.1 ∈ e7Exp '' e7Cube := by rw [e7Exp_image_cube]; exact z.2
    obtain ⟨θ, hθ, hEq⟩ := hz; exact ⟨⟨θ, hθ⟩, Subtype.ext hEq⟩
  let fbar : E7Torus7 → ℂ := fun z => f z.2.choose
  have hfbar_eq (θ : Fin 7 → ℝ) : fbar ⟨e7Exp θ, ⟨θ, rfl⟩⟩ = f θ := by
    obtain ⟨k, hk⟩ := (e7Exp_eq_iff _ _).mp (⟨e7Exp θ, ⟨θ, rfl⟩⟩ : E7Torus7).2.choose_spec
    change f _ = f θ; rw [show (⟨e7Exp θ, ⟨θ, rfl⟩⟩ : E7Torus7).2.choose = fun i => θ i + 2 * Real.pi * (k i : ℝ) from funext hk, hper]
  let F : C(E7Torus7, ℂ) := ⟨fbar, hπ_quot.continuous_iff.mpr <| by
    rw [show fbar ∘ π = fun x : e7Cube => f x.1 from funext fun x => hfbar_eq x.1]; exact hcont.comp continuous_subtype_val⟩
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints e7TrigStarSubalgebra e7TrigStarSubalgebra_separatesPoints
  obtain ⟨q, hq_mem, hq_dist⟩ := Metric.mem_closure_iff.mp
    (show F ∈ closure (e7TrigStarSubalgebra : Set C(E7Torus7, ℂ)) from show F ∈ e7TrigStarSubalgebra.topologicalClosure from htop.symm ▸ trivial) ε hε
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hq_mem
  have hq_eval (θ : Fin 7 → ℝ) : q ⟨e7Exp θ, ⟨θ, rfl⟩⟩ = ∑ m ∈ a.support, a m * torusChar 7 m θ := by
    simpa [Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply, e7TorusMonomial_eval] using congrArg (fun g : C(E7Torus7, ℂ) => g ⟨e7Exp θ, ⟨θ, rfl⟩⟩) ha.symm
  let p_avg (m : Fin 7 → ℤ) : E7Alg := ∑ w ∈ e7WeylSet, e7AlgAct w (AddMonoidAlgebra.single m 1)
  have hp_inv (m : Fin 7 → ℤ) (u : E7Weyl) : e7AlgAct u (p_avg m) = p_avg m := by
    simp only [p_avg, map_sum]
    refine Finset.sum_bij (fun w _ => u * w) (fun _ _ => mem_e7WeylSet _) (fun _ _ _ _ h => mul_left_cancel h)
      (fun v _ => ⟨u⁻¹ * v, mem_e7WeylSet _, by simp⟩) (fun w _ => by rw [e7AlgAct_single, e7AlgAct_single, e7AlgAct_single, mul_smul])
  have hp_eval (m : Fin 7 → ℤ) (θ : Fin 7 → ℝ) : e7AlgEval θ (p_avg m) = ∑ w ∈ e7WeylSet, torusChar 7 m (e7WeylAngleAct w θ) := by
    simp only [p_avg, map_sum]
    refine Finset.sum_bij (fun w _ => w⁻¹) (fun _ _ => mem_e7WeylSet _) (fun _ _ _ _ h => inv_injective h)
      (fun v _ => ⟨v⁻¹, mem_e7WeylSet _, inv_inv v⟩) (fun w _ => by
        rw [e7AlgAct_single, e7AlgEval_single, Int.cast_one, one_mul, torusChar_e7WeylAngleAct, inv_inv])
  let avgFn : (Fin 7 → ℝ) → ℂ := fun θ => ((2903040 : ℂ)⁻¹) * ∑ m ∈ a.support, a m * e7AlgEval θ (p_avg m)
  have havg_mem : avgFn ∈ Submodule.span ℂ (Set.range e7WeylChar) := Submodule.smul_mem _ _ <| by
    rw [show (fun θ => ∑ m ∈ a.support, a m * e7AlgEval θ (p_avg m)) = ∑ m ∈ a.support, a m • (fun θ => e7AlgEval θ (p_avg m)) from funext fun θ => by simp [Finset.sum_apply]]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (e7AlgEval_weylInv_mem_char_span (hp_inv m))
  have havg_eq (θ : Fin 7 → ℝ) : avgFn θ = ((2903040 : ℂ)⁻¹) * ∑ w ∈ e7WeylSet, q ⟨e7Exp (e7WeylAngleAct w θ), ⟨_, rfl⟩⟩ := by
    simp only [avgFn]; apply congrArg (((2903040 : ℂ)⁻¹) * ·); simp_rw [hq_eval]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun m _ => by rw [hp_eval, Finset.mul_sum]
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp havg_mem
  have hc_eval (θ : Fin 7 → ℝ) : ∑ lam ∈ c.support, c lam * e7WeylChar lam θ = avgFn θ := by
    simpa [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc θ
  refine ⟨c.support, fun lam => c lam, fun θ => ?_⟩
  rw [hc_eval]
  have h290C : (e7WeylSet.card : ℂ) = 2903040 := by exact_mod_cast card_e7WeylSet
  have h290R : (e7WeylSet.card : ℝ) = 2903040 := by exact_mod_cast card_e7WeylSet
  have hdiff : f θ - avgFn θ = ((2903040 : ℂ)⁻¹) * ∑ w ∈ e7WeylSet, (f (e7WeylAngleAct w θ) - q ⟨e7Exp (e7WeylAngleAct w θ), ⟨_, rfl⟩⟩) := by
    rw [havg_eq, Finset.sum_sub_distrib, Finset.sum_congr rfl fun w _ => hinv w θ, Finset.sum_const, nsmul_eq_mul, h290C]; ring
  have hterm (w : E7Weyl) : ‖f (e7WeylAngleAct w θ) - q ⟨e7Exp (e7WeylAngleAct w θ), ⟨_, rfl⟩⟩‖ < ε := by
    rw [show f (e7WeylAngleAct w θ) - q ⟨e7Exp (e7WeylAngleAct w θ), ⟨_, rfl⟩⟩ = (F - q) ⟨e7Exp (e7WeylAngleAct w θ), ⟨_, rfl⟩⟩ by
      simp only [ContinuousMap.sub_apply, F, ContinuousMap.coe_mk, hfbar_eq]]
    exact lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm (F - q) _) (by rwa [← dist_eq_norm])
  have hsum_lt : ‖∑ w ∈ e7WeylSet, (f (e7WeylAngleAct w θ) - q ⟨e7Exp (e7WeylAngleAct w θ), ⟨_, rfl⟩⟩)‖ < 2903040 * ε :=
    calc ‖∑ w ∈ e7WeylSet, (f (e7WeylAngleAct w θ) - q ⟨e7Exp (e7WeylAngleAct w θ), ⟨_, rfl⟩⟩)‖
        ≤ ∑ w ∈ e7WeylSet, ‖f (e7WeylAngleAct w θ) - q ⟨e7Exp (e7WeylAngleAct w θ), ⟨_, rfl⟩⟩‖ := norm_sum_le _ _
      _ < ∑ _w ∈ e7WeylSet, ε := Finset.sum_lt_sum_of_nonempty ⟨1, mem_e7WeylSet 1⟩ fun w _ => hterm w
      _ = 2903040 * ε := by rw [Finset.sum_const, nsmul_eq_mul, h290R]
  rw [hdiff, norm_mul, norm_inv, show ‖(2903040 : ℂ)‖ = (2903040 : ℝ) by norm_num]; nlinarith

/-- **Real-Valued Stone–Weierstrass Uniform Density on `T⁷ / W(E₇)`:**
Every continuous `2π`-periodic `W(E₇)`-invariant real function `f : (Fin 7 → ℝ) → ℝ` is uniformly
approximated by a finite `ℝ`-linear combination of the strictly real `E₇` Weyl characters. -/
theorem e7_torus_real_class_function_uniform_approx_by_chars
    (f : (Fin 7 → ℝ) → ℝ) (hcont : Continuous f)
    (hper : ∀ (θ : Fin 7 → ℝ) (k : Fin 7 → ℤ), f (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = f θ)
    (hinv : ∀ (w : E7Weyl) (θ : Fin 7 → ℝ), f (e7WeylAngleAct w θ) = f θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (Fin 7 → ℕ)) (c : (Fin 7 → ℕ) → ℝ),
      (∀ θ : Fin 7 → ℝ, |f θ - ∑ lam ∈ S, c lam * e7WeylCharRe lam θ| < ε) ∧
      (∀ θ : Fin 7 → ℝ, ‖(f θ : ℂ) - ∑ lam ∈ S, (c lam : ℂ) * e7WeylChar lam θ‖ < ε) := by
  obtain ⟨S, cC, happrox⟩ := e7_torus_class_function_uniform_approx_by_chars (fun θ => (f θ : ℂ))
    (Complex.continuous_ofReal.comp hcont) (fun θ k => congrArg Complex.ofReal (hper θ k))
    (fun w θ => congrArg Complex.ofReal (hinv w θ)) hε
  refine ⟨S, fun lam => (cC lam).re, fun θ => ?_, fun θ => ?_⟩
  · have hre : (∑ lam ∈ S, cC lam * e7WeylChar lam θ).re = ∑ lam ∈ S, (cC lam).re * e7WeylCharRe lam θ := by
      rw [Complex.re_sum]; refine Finset.sum_congr rfl fun lam _ => ?_
      rw [Complex.mul_re, e7WeylChar_im_zero lam θ]; simp [e7WeylCharRe]
    rw [show f θ - ∑ lam ∈ S, (cC lam).re * e7WeylCharRe lam θ = ((f θ : ℂ) - ∑ lam ∈ S, cC lam * e7WeylChar lam θ).re by
      simp [hre]]
    exact lt_of_le_of_lt (Complex.abs_re_le_norm _) (happrox θ)
  · have hre_sum : ∑ lam ∈ S, cC lam * e7WeylChar lam θ + star (∑ lam ∈ S, cC lam * e7WeylChar lam θ) =
        2 * ∑ lam ∈ S, ((cC lam).re : ℂ) * e7WeylChar lam θ := by
      rw [star_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [star_mul', (e7WeylChar_props lam).2.2.2.1 θ, ← add_mul, Complex.star_def, Complex.add_conj]; push_cast; ring
    have heq : (f θ : ℂ) - ∑ lam ∈ S, ((cC lam).re : ℂ) * e7WeylChar lam θ =
        (((f θ : ℂ) - ∑ lam ∈ S, cC lam * e7WeylChar lam θ) + star ((f θ : ℂ) - ∑ lam ∈ S, cC lam * e7WeylChar lam θ)) / 2 := by
      rw [star_sub, show star (f θ : ℂ) = (f θ : ℂ) by rw [Complex.star_def, Complex.conj_ofReal]]
      linear_combination hre_sum / 2
    rw [heq, norm_div, show ‖(2 : ℂ)‖ = 2 by norm_num]
    have hle := norm_add_le ((f θ : ℂ) - ∑ lam ∈ S, cC lam * e7WeylChar lam θ) (star ((f θ : ℂ) - ∑ lam ∈ S, cC lam * e7WeylChar lam θ))
    rw [norm_star] at hle; linarith [happrox θ]

/-! ### 2. Exact Period Lattice of `e7TorusAngle` and 4-Way `W(E₇)`-Orbit Separation on `T⁷` -/

private lemma u1ToE7_zsmul_two_pi_div_three (k : ℤ) :
    u1ToE7 ((k : ℝ) * (2 * Real.pi / 3)) = e6ToE7 (e6CenterGen ^ k) := by
  have h1 : u1ToE7Hom (Multiplicative.ofAdd (2 * Real.pi / 3) ^ k) = u1ToE7Hom (Multiplicative.ofAdd (2 * Real.pi / 3)) ^ k :=
    map_zpow u1ToE7Hom _ k
  change u1ToE7 (k • (2 * Real.pi / 3)) = (u1ToE7 (2 * Real.pi / 3)) ^ k at h1
  rw [zsmul_eq_mul, u1ToE7_eq_e6ToE7_centerGen, ← map_zpow] at h1; exact h1

/-- **Exact Period Lattice of `e7TorusAngle`:** `e7TorusAngle ψ₁ = e7TorusAngle ψ₂ ↔ e7Exp ψ₁ = e7Exp ψ₂`. -/
theorem e7TorusAngle_eq_iff_e7Exp_eq (ψ₁ ψ₂ : Fin 7 → ℝ) :
    e7TorusAngle ψ₁ = e7TorusAngle ψ₂ ↔ e7Exp ψ₁ = e7Exp ψ₂ := by
  have hα (ψ : Fin 7 → ℝ) : (toFreud56 ((e7TorusAngle ψ).1.1 *ᵥ ofFreud56 (1, 0, 0, 0))).1 = e7Exp ψ 6 := by
    rw [e7TorusAngle_eq_u1_e6]
    change (toFreud56 ((u1E7Mat (e7AngleToU1 ψ) * blockFreud56 1 (e6TorusAngle (e7AngleToE6 ψ)).1.1
      (CompactE6Group.e6ChargeConj (e6TorusAngle (e7AngleToE6 ψ))).1.1 1) *ᵥ ofFreud56 (1, 0, 0, 0))).1 = _
    rw [u1E7Mat, blockFreud56_mul, toFreud56_blockFreud56_mulVec, toFreud56_ofFreud56, mul_one, mul_one]
    change phaseC (-3 * -(ψ 6 / 3)) = phaseC (ψ 6); congr 1; ring
  constructor
  · intro h
    have h6 : e7Exp ψ₁ 6 = e7Exp ψ₂ 6 := by rw [← hα ψ₁, ← hα ψ₂, h]
    obtain ⟨k6, hk6⟩ : ∃ n : ℤ, ψ₁ 6 = ψ₂ 6 + 2 * Real.pi * (n : ℝ) := by
      obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h6
      have him := congrArg Complex.im hn
      simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
      exact ⟨n, by linarith⟩
    have hu1 : u1ToE7 (e7AngleToU1 ψ₁) = u1ToE7 (e7AngleToU1 ψ₂) * e6ToE7 (e6CenterGen ^ (-k6)) := by
      rw [show e7AngleToU1 ψ₁ = e7AngleToU1 ψ₂ + ((-k6 : ℤ) : ℝ) * (2 * Real.pi / 3) by
        simp only [e7AngleToU1, hk6, Int.cast_neg]; ring, u1ToE7_add, u1ToE7_zsmul_two_pi_div_three]
    have he6eq : e6TorusAngle (((-k6 : ℤ) : ℝ) • e6CenterAngle7 + e7AngleToE6 ψ₁) = e6TorusAngle (e7AngleToE6 ψ₂) := by
      rw [e6TorusAngle_add', e6TorusAngle_zsmul', e6TorusAngle_centerAngle']
      apply e6ToE7_injective; apply mul_left_cancel (a := u1ToE7 (e7AngleToU1 ψ₂))
      rw [map_mul, ← mul_assoc, ← hu1]; exact h
    obtain ⟨m, hm⟩ := (e6TorusAngle_eq_iff_int_shift _ _).mp he6eq
    rw [e7Exp_eq_iff]
    refine ⟨![m 0 + k6, m 1 + k6, m 2 + k6, m 3 + 2 * k6, m 4 + 2 * k6, m 5 + k6, k6], fun i => ?_⟩
    fin_cases i
    · have h0 := hm 0; simp [e6CenterAngle7, e7AngleToE6, e7AngleToU1, hk6] at h0; simp; linarith
    · have h1 := hm 1; simp [e6CenterAngle7, e7AngleToE6, e7AngleToU1, hk6] at h1; simp; linarith
    · have h2 := hm 2; simp [e6CenterAngle7, e7AngleToE6, e7AngleToU1, hk6] at h2; simp; linarith
    · have h3 := hm 3; simp [e6CenterAngle7, e7AngleToE6, e7AngleToU1, hk6] at h3; simp; linarith
    · have h4 := hm 4; simp [e6CenterAngle7, e7AngleToE6, e7AngleToU1, hk6] at h4; simp; linarith
    · have h5 := hm 5; simp [e6CenterAngle7, e7AngleToE6, e7AngleToU1, hk6] at h5; simp; linarith
    · exact hk6
  · intro h; obtain ⟨k, hk⟩ := (e7Exp_eq_iff ψ₁ ψ₂).mp h
    have hu1 : u1ToE7 (e7AngleToU1 ψ₁) = u1ToE7 (e7AngleToU1 ψ₂) * e6ToE7 (e6CenterGen ^ (-k 6)) := by
      rw [show e7AngleToU1 ψ₁ = e7AngleToU1 ψ₂ + ((-k 6 : ℤ) : ℝ) * (2 * Real.pi / 3) by
        simp only [e7AngleToU1, hk 6, Int.cast_neg]; ring, u1ToE7_add, u1ToE7_zsmul_two_pi_div_three]
    have he6 : e6TorusAngle (e7AngleToE6 ψ₁) = e6CenterGen ^ (k 6) * e6TorusAngle (e7AngleToE6 ψ₂) := by
      rw [← e6TorusAngle_centerAngle', ← e6TorusAngle_zsmul', ← e6TorusAngle_add', e6TorusAngle_eq_iff_int_shift]
      refine ⟨![k 0 - k 6, k 1 - k 6, k 2 - k 6, k 3 - 2 * k 6, k 4 - 2 * k 6, k 5 - k 6], fun i => ?_⟩
      fin_cases i <;> (simp [e6CenterAngle7, e7AngleToE6, e7AngleToU1, hk]; ring)
    rw [e7TorusAngle_eq_u1_e6, e7TorusAngle_eq_u1_e6, hu1, he6, mul_assoc, ← map_mul, ← mul_assoc, zpow_neg, inv_mul_cancel, one_mul]

/-- The explicit angle `e7CenterAngle` hits the nontrivial `ℤ₂` center element `-I₅₆ ∈ CompactE7`. -/
theorem e7TorusAngle_centerAngle : e7TorusAngle e7CenterAngle = CompactE7Group.e7NegOne := by
  have h1 : e7TorusAngle (e7TorusToAngle Real.pi 0 0 0) = CompactE7Group.e7NegOne := by
    have hinv : e7AngleToTorus (e7TorusToAngle Real.pi 0 0 0) = (Real.pi, 0, 0, 0) := by
      have h6 : e6AngleToTorus (e6TorusToAngle 0 0 0) = (0, 0, 0) :=
        Prod.ext (by simp [e6AngleToTorus, e6TorusToAngle]) (Prod.ext (by simp [e6AngleToTorus, e6TorusToAngle])
          (funext fun k => by fin_cases k <;> simp [e6AngleToTorus, e6TorusToAngle]))
      have heq6 : (![e7TorusToAngle Real.pi 0 0 0 0 + 2 * -(e7TorusToAngle Real.pi 0 0 0 6 / 3),
          e7TorusToAngle Real.pi 0 0 0 1 + 3 * -(e7TorusToAngle Real.pi 0 0 0 6 / 3),
          e7TorusToAngle Real.pi 0 0 0 2 + 4 * -(e7TorusToAngle Real.pi 0 0 0 6 / 3),
          e7TorusToAngle Real.pi 0 0 0 3 + 6 * -(e7TorusToAngle Real.pi 0 0 0 6 / 3),
          e7TorusToAngle Real.pi 0 0 0 4 + 5 * -(e7TorusToAngle Real.pi 0 0 0 6 / 3),
          e7TorusToAngle Real.pi 0 0 0 5 + 4 * -(e7TorusToAngle Real.pi 0 0 0 6 / 3)] : Fin 6 → ℝ) = e6TorusToAngle 0 0 0 := by
        ext k; fin_cases k <;> (simp [e7TorusToAngle]; ring)
      simp only [e7AngleToTorus, heq6, h6]; exact Prod.ext (by simp [e7TorusToAngle]; ring) rfl
    unfold e7TorusAngle; rw [hinv]; exact e7Torus_hits_negOne
  rw [← h1, e7TorusAngle_eq_iff_e7Exp_eq, e7Exp_eq_iff]
  exact ⟨![1, 2, 2, 3, 3, 2, 2], fun i => by fin_cases i <;> (simp [e7CenterAngle, e7TorusToAngle, e6TorusToAngle]; try ring)⟩

private lemma e7Exp_weylAngleAct_periodic (w : E7Weyl) (θ : Fin 7 → ℝ) (k : Fin 7 → ℤ) :
    e7Exp (e7WeylAngleAct w (fun i => θ i + 2 * Real.pi * (k i : ℝ))) = e7Exp (e7WeylAngleAct w θ) := by
  let k' : Fin 7 → ℤ := w⁻¹.valᵀ *ᵥ k
  have hlin : e7WeylAngleAct w (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = fun i => e7WeylAngleAct w θ i + 2 * Real.pi * (k' i : ℝ) := funext fun i => by
    simp only [e7WeylAngleAct, k', Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hlin, e7Exp_periodic]

private lemma e7_fund_eq_imp_all_chars_eq {ψ₁ ψ₂ : Fin 7 → ℝ}
    (hfund : ∀ i : Fin 7, e7WeylChar (Pi.single i 1) ψ₁ = e7WeylChar (Pi.single i 1) ψ₂) (lam : Fin 7 → ℕ) :
    e7WeylChar lam ψ₁ = e7WeylChar lam ψ₂ :=
  Subring.closure_induction (p := fun q _ => e7AlgEval ψ₁ q = e7AlgEval ψ₂ q)
    (by rintro _ ⟨i, rfl⟩; exact hfund i) (by simp) (by simp) (fun _ _ _ _ ha hb => by simp [ha, hb])
    (fun _ _ ha => by simp [ha]) (fun _ _ _ _ ha hb => by simp [ha, hb]) (e7_weylInv_mem_fund_subring (fun w => e7AlgAct_weylCharPoly w lam))

/-- **Exact 4-Way `W(E₇)`-Orbit Separation Theorem on `T⁷`:**
For any `ψ₁, ψ₂ : Fin 7 → ℝ`, `e7TorusAngle ψ₁` and `e7TorusAngle ψ₂` lie in the same `W(E₇)`-orbit
iff they are conjugate by a concrete Weyl normalizer `n ∈ N_{E₇}(T⁷)` iff all `e7WeylChar lam` agree
iff just the 7 fundamental characters `(133, 912, 8645, 365750, 27664, 1539, 56)` agree. -/
theorem e7Torus_orbit_iff_chars_eq (ψ₁ ψ₂ : Fin 7 → ℝ) :
    ((∃ w : E7Weyl, e7TorusAngle (e7WeylAngleAct w ψ₁) = e7TorusAngle ψ₂) ↔
      (∃ n : CompactE7, (∃ w : E7Weyl, ∀ ψ : Fin 7 → ℝ, n * e7TorusAngle ψ * n⁻¹ = e7TorusAngle (e7WeylAngleAct w ψ)) ∧
        n * e7TorusAngle ψ₁ * n⁻¹ = e7TorusAngle ψ₂)) ∧
    ((∃ w : E7Weyl, e7TorusAngle (e7WeylAngleAct w ψ₁) = e7TorusAngle ψ₂) ↔
      ∀ lam : Fin 7 → ℕ, e7WeylChar lam ψ₁ = e7WeylChar lam ψ₂) ∧
    ((∃ w : E7Weyl, e7TorusAngle (e7WeylAngleAct w ψ₁) = e7TorusAngle ψ₂) ↔
      ∀ i : Fin 7, e7WeylChar (Pi.single i 1) ψ₁ = e7WeylChar (Pi.single i 1) ψ₂) ∧
    ((∃ w : E7Weyl, e7TorusAngle (e7WeylAngleAct w ψ₁) = e7TorusAngle ψ₂) ↔
      e7WeylChar ![1, 0, 0, 0, 0, 0, 0] ψ₁ = e7WeylChar ![1, 0, 0, 0, 0, 0, 0] ψ₂ ∧
      e7WeylChar ![0, 1, 0, 0, 0, 0, 0] ψ₁ = e7WeylChar ![0, 1, 0, 0, 0, 0, 0] ψ₂ ∧
      e7WeylChar ![0, 0, 1, 0, 0, 0, 0] ψ₁ = e7WeylChar ![0, 0, 1, 0, 0, 0, 0] ψ₂ ∧
      e7WeylChar ![0, 0, 0, 1, 0, 0, 0] ψ₁ = e7WeylChar ![0, 0, 0, 1, 0, 0, 0] ψ₂ ∧
      e7WeylChar ![0, 0, 0, 0, 1, 0, 0] ψ₁ = e7WeylChar ![0, 0, 0, 0, 1, 0, 0] ψ₂ ∧
      e7WeylChar ![0, 0, 0, 0, 0, 1, 0] ψ₁ = e7WeylChar ![0, 0, 0, 0, 0, 1, 0] ψ₂ ∧
      e7WeylChar ![0, 0, 0, 0, 0, 0, 1] ψ₁ = e7WeylChar ![0, 0, 0, 0, 0, 0, 1] ψ₂) := by
  have horb_all : (∃ w : E7Weyl, e7TorusAngle (e7WeylAngleAct w ψ₁) = e7TorusAngle ψ₂) ↔
      ∀ lam : Fin 7 → ℕ, e7WeylChar lam ψ₁ = e7WeylChar lam ψ₂ := by
    constructor
    · rintro ⟨w, hw⟩ lam; obtain ⟨k, hk⟩ := (e7Exp_eq_iff _ _).mp ((e7TorusAngle_eq_iff_e7Exp_eq _ _).mp hw.symm)
      rw [show ψ₂ = fun i => e7WeylAngleAct w ψ₁ i + 2 * Real.pi * (k i : ℝ) from funext hk,
        (e7WeylChar_props lam).2.1 k (e7WeylAngleAct w ψ₁), (e7WeylChar_props lam).2.2.1 w ψ₁]
    · intro hall; by_contra hnot; push Not at hnot
      let bump : (Fin 7 → ℝ) → ℝ := fun θ => ∏ w ∈ e7WeylSet, dist (e7Exp (e7WeylAngleAct w θ)) (e7Exp ψ₁)
      have hcont_act (w : E7Weyl) : Continuous (e7WeylAngleAct w) := continuous_pi fun i => by
        unfold e7WeylAngleAct; simp only [Matrix.mulVec, dotProduct]; exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
      have hcont : Continuous bump := continuous_finsetProd _ fun w _ => (continuous_e7Exp.comp (hcont_act w)).dist continuous_const
      have hper (θ : Fin 7 → ℝ) (k : Fin 7 → ℤ) : bump (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = bump θ :=
        Finset.prod_congr rfl fun w _ => by rw [e7Exp_weylAngleAct_periodic]
      have hinv (u : E7Weyl) (θ : Fin 7 → ℝ) : bump (e7WeylAngleAct u θ) = bump θ :=
        Finset.prod_bij (fun w _ => w * u) (fun _ _ => mem_e7WeylSet _) (fun _ _ _ _ h => mul_right_cancel h)
          (fun v _ => ⟨v * u⁻¹, mem_e7WeylSet _, by simp⟩) (fun w _ => by rw [e7WeylAngleAct_mul])
      have hb1 : bump ψ₁ = 0 := Finset.prod_eq_zero (mem_e7WeylSet 1) (by rw [e7WeylAngleAct_one, dist_self])
      have hb2 : 0 < bump ψ₂ := Finset.prod_pos fun w _ => dist_pos.mpr fun hEq => by
        obtain ⟨k, hk⟩ := (e7Exp_eq_iff _ _).mp hEq
        have he2 := congrArg (fun ψ => e7Exp (e7WeylAngleAct w⁻¹ ψ)) (funext hk)
        rw [e7Exp_weylAngleAct_periodic, ← e7WeylAngleAct_mul, inv_mul_cancel, e7WeylAngleAct_one] at he2
        exact hnot w⁻¹ ((e7TorusAngle_eq_iff_e7Exp_eq _ _).mpr he2.symm)
      obtain ⟨S, c, happrox, _⟩ := e7_torus_real_class_function_uniform_approx_by_chars bump hcont hper hinv (half_pos hb2)
      have hp_eq : ∑ lam ∈ S, c lam * e7WeylCharRe lam ψ₁ = ∑ lam ∈ S, c lam * e7WeylCharRe lam ψ₂ :=
        Finset.sum_congr rfl fun lam _ => by simp only [e7WeylCharRe, hall lam]
      have h1 := happrox ψ₁; have h2 := happrox ψ₂; rw [hb1, zero_sub, abs_neg] at h1; rw [← hp_eq] at h2
      linarith [(abs_lt.mp h1).1, (abs_lt.mp h1).2, (abs_lt.mp h2).1, (abs_lt.mp h2).2]
  have horb_fund : (∃ w : E7Weyl, e7TorusAngle (e7WeylAngleAct w ψ₁) = e7TorusAngle ψ₂) ↔
      ∀ i : Fin 7, e7WeylChar (Pi.single i 1) ψ₁ = e7WeylChar (Pi.single i 1) ψ₂ :=
    ⟨fun h i => horb_all.mp h (Pi.single i 1), fun h => horb_all.mpr (e7_fund_eq_imp_all_chars_eq h)⟩
  have hnorm : (∃ w : E7Weyl, e7TorusAngle (e7WeylAngleAct w ψ₁) = e7TorusAngle ψ₂) ↔
      ∃ n : CompactE7, (∃ w : E7Weyl, ∀ ψ : Fin 7 → ℝ, n * e7TorusAngle ψ * n⁻¹ = e7TorusAngle (e7WeylAngleAct w ψ)) ∧
        n * e7TorusAngle ψ₁ * n⁻¹ = e7TorusAngle ψ₂ :=
    ⟨fun ⟨w, hw⟩ => let ⟨n, hn⟩ := compactE7_realizes_all_weyl w; ⟨n, ⟨w, hn⟩, by rw [hn ψ₁, hw]⟩,
     fun ⟨_, ⟨w, hn⟩, hc⟩ => ⟨w, by rw [← hn ψ₁, hc]⟩⟩
  have hs0 : Pi.single (0 : Fin 7) (1 : ℕ) = ![1, 0, 0, 0, 0, 0, 0] := by decide
  have hs1 : Pi.single (1 : Fin 7) (1 : ℕ) = ![0, 1, 0, 0, 0, 0, 0] := by decide
  have hs2 : Pi.single (2 : Fin 7) (1 : ℕ) = ![0, 0, 1, 0, 0, 0, 0] := by decide
  have hs3 : Pi.single (3 : Fin 7) (1 : ℕ) = ![0, 0, 0, 1, 0, 0, 0] := by decide
  have hs4 : Pi.single (4 : Fin 7) (1 : ℕ) = ![0, 0, 0, 0, 1, 0, 0] := by decide
  have hs5 : Pi.single (5 : Fin 7) (1 : ℕ) = ![0, 0, 0, 0, 0, 1, 0] := by decide
  have hs6 : Pi.single (6 : Fin 7) (1 : ℕ) = ![0, 0, 0, 0, 0, 0, 1] := by decide
  refine ⟨hnorm, horb_all, horb_fund, horb_fund.trans ⟨fun h =>
    ⟨by rw [← hs0]; exact h 0, by rw [← hs1]; exact h 1, by rw [← hs2]; exact h 2,
     by rw [← hs3]; exact h 3, by rw [← hs4]; exact h 4, by rw [← hs5]; exact h 5, by rw [← hs6]; exact h 6⟩,
    fun ⟨h0, h1, h2, h3, h4, h5, h6⟩ i => by
      fin_cases i; exacts [by change e7WeylChar (Pi.single (0 : Fin 7) 1) _ = e7WeylChar (Pi.single (0 : Fin 7) 1) _; rwa [hs0],
        by change e7WeylChar (Pi.single (1 : Fin 7) 1) _ = e7WeylChar (Pi.single (1 : Fin 7) 1) _; rwa [hs1],
        by change e7WeylChar (Pi.single (2 : Fin 7) 1) _ = e7WeylChar (Pi.single (2 : Fin 7) 1) _; rwa [hs2],
        by change e7WeylChar (Pi.single (3 : Fin 7) 1) _ = e7WeylChar (Pi.single (3 : Fin 7) 1) _; rwa [hs3],
        by change e7WeylChar (Pi.single (4 : Fin 7) 1) _ = e7WeylChar (Pi.single (4 : Fin 7) 1) _; rwa [hs4],
        by change e7WeylChar (Pi.single (5 : Fin 7) 1) _ = e7WeylChar (Pi.single (5 : Fin 7) 1) _; rwa [hs5],
        by change e7WeylChar (Pi.single (6 : Fin 7) 1) _ = e7WeylChar (Pi.single (6 : Fin 7) 1) _; rwa [hs6]]⟩⟩

/-! ### 3. Concrete Non-Trivial Sanity Checks & Master Summary Theorem -/

/-- Concrete sanity checks: regular point with `‖e7WeylDenom‖² > 0`, singular point `0` with
`e7WeylDenom 0 = 0`, separating the two `ℤ₂` center elements `1` vs `-1` via `χ₅₆ = 56 ≠ -56`
while `χ₁₃₃ = 133 = 133`, and a concrete non-trivial `W(E₇)`-orbit match. -/
theorem e7_character_density_sanity :
    (∃ θ : Fin 7 → ℝ, 0 < ‖e7WeylDenom θ‖ ^ 2) ∧ e7WeylDenom 0 = 0 ∧
    (e7WeylChar ![0, 0, 0, 0, 0, 0, 1] 0 = 56 ∧ e7WeylChar ![0, 0, 0, 0, 0, 0, 1] e7CenterAngle = -56 ∧
      e7WeylChar ![1, 0, 0, 0, 0, 0, 0] 0 = 133 ∧ e7WeylChar ![1, 0, 0, 0, 0, 0, 0] e7CenterAngle = 133 ∧
      e7GroupChar56 (e7TorusAngle 0) = 56 ∧ e7GroupChar56 (e7TorusAngle e7CenterAngle) = -56 ∧
      (¬ ∃ w : E7Weyl, e7TorusAngle (e7WeylAngleAct w 0) = e7TorusAngle e7CenterAngle)) ∧
    (∃ w : E7Weyl, e7WeylAngleAct w ![0, 0, 0, 0, 0, 1, 0] = ![0, 0, 0, 0, 0, 1, 1] ∧
      ∀ lam : Fin 7 → ℕ, e7WeylChar lam ![0, 0, 0, 0, 0, 1, 0] = e7WeylChar lam ![0, 0, 0, 0, 0, 1, 1]) := by
  have hreg : ∃ θ : Fin 7 → ℝ, 0 < ‖e7WeylDenom θ‖ ^ 2 := by
    let θ₀ : Fin 7 → ℝ := (Real.pi / 40) • fun k => ((e7Gram *ᵥ e7Rho) k : ℝ)
    refine ⟨θ₀, e7WeylDenom_norm_sq_pos_of_regular fun α hα => ?_⟩
    have hdotG : ∑ i : Fin 7, (α i : ℝ) * ((e7Gram *ᵥ e7Rho) i : ℝ) = (e7Height α : ℝ) := by
      exact_mod_cast (rfl : α ⬝ᵥ (e7Gram *ᵥ e7Rho) = e7Height α)
    have hval : (∑ i : Fin 7, (α i : ℝ) * θ₀ i) / 2 = (((e7Height α : ℝ) / 2) * (Real.pi / 40)) := by
      simp_rw [θ₀, Pi.smul_apply, smul_eq_mul, mul_left_comm _ (Real.pi / 40), ← Finset.mul_sum]; rw [hdotG]; ring
    have hposR : (0 : ℝ) < (e7Height α : ℝ) := by exact_mod_cast e7_posRoots_height_pos α hα
    have hle : (e7Height α : ℝ) ≤ 34 := by
      have hZ : e7Height α ≤ 34 := by
        rw [e7PosRoots, List.mem_toFinset, e7PosRootsList] at hα
        rcases List.mem_append.mp hα with h0 | hp
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h0
          exact (show ∀ x ∈ e6PosRootsList, e7Height (e7FromE6Q x 0) ≤ 34 by decide) a ha
        · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hp
          exact (show ∀ y ∈ e6Weights27List, e7Height (e7FromE6Q y 2) ≤ 34 by decide) x hx
      exact_mod_cast hZ
    rw [hval]; exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos]))
  have hsing : e7WeylDenom 0 = 0 := by
    rw [e7_weylDenom_eq_trig, Finset.prod_eq_zero (e7Refl_posRoots 0).2.2.1 (by simp)]; simp
  have h56_0 : e7WeylChar ![0, 0, 0, 0, 0, 0, 1] 0 = 56 := (e7_fundamental_chars_and_tensor_ring 0).2.1.2.1
  have h56_c : e7WeylChar ![0, 0, 0, 0, 0, 0, 1] e7CenterAngle = -56 := by
    have h := (e7WeylChar_props ![0, 0, 0, 0, 0, 0, 1]).2.2.2.2.1 0
    rw [zero_add, show e7CenterCharge (e7DomWeight ![0, 0, 0, 0, 0, 0, 1]) = 1 by decide,
      show (1 : ZMod 2).val = 1 by decide, h56_0] at h; simpa using h
  have h133_0 : e7WeylChar ![1, 0, 0, 0, 0, 0, 0] 0 = 133 := (e7_fundamental_chars_and_tensor_ring 0).2.1.2.2.1
  have h133_c : e7WeylChar ![1, 0, 0, 0, 0, 0, 0] e7CenterAngle = 133 := by
    have h := (e7WeylChar_props ![1, 0, 0, 0, 0, 0, 0]).2.2.2.2.1 0
    rw [zero_add, show e7CenterCharge (e7DomWeight ![1, 0, 0, 0, 0, 0, 0]) = 0 by decide,
      show (0 : ZMod 2).val = 0 by decide, h133_0] at h; simpa using h
  have hg0 : e7GroupChar56 (e7TorusAngle 0) = 56 := by rw [(e7GroupChars_on_torus 1 0).2.1, h56_0]
  have hgc : e7GroupChar56 (e7TorusAngle e7CenterAngle) = -56 := by rw [(e7GroupChars_on_torus 1 _).2.1, h56_c]
  have hno0c : ¬ ∃ w : E7Weyl, e7TorusAngle (e7WeylAngleAct w 0) = e7TorusAngle e7CenterAngle := fun h => by
    have heq := (e7Torus_orbit_iff_chars_eq 0 e7CenterAngle).2.1.mp h ![0, 0, 0, 0, 0, 0, 1]
    rw [h56_0, h56_c] at heq; norm_num at heq
  have hact6 : e7WeylAngleAct (e7Refl 6) ![0, 0, 0, 0, 0, 1, 0] = ![0, 0, 0, 0, 0, 1, 1] := by
    ext i; unfold e7WeylAngleAct; rw [e7Refl_inv]
    fin_cases i <;> simp [e7Refl, e7ReflMat, e7Cartan, Matrix.mulVec, dotProduct, Fin.sum_univ_seven]
  exact ⟨hreg, hsing, ⟨h56_0, h56_c, h133_0, h133_c, hg0, hgc, hno0c⟩,
    e7Refl 6, hact6, (e7Torus_orbit_iff_chars_eq _ _).2.1.mp ⟨e7Refl 6, by rw [hact6]⟩⟩

/-- **Master Summary: All-Weight `E₇` Weyl Character Ring, Universal 7D Torus Orthonormality,
Steinberg 7-Fundamental Generation, Exact 4-Way `W(E₇)`-Orbit Separation on `T⁷`,
`E₇ → (E₆×U(1))/ℤ₃` & `E₇ → (Spin(12)×SU(2))/ℤ₂` Branching, and Stone–Weierstrass Uniform Density.** -/
theorem compact_e7_character_ring_and_density_master :
    (e7PosRoots.card = 63 ∧ (∀ θ, e7WeylDenom θ = e7WeylDenomProd θ) ∧
      (∀ θ, e7WeylDenom θ = (-(2 ^ 63 : ℂ) * Complex.I) * ∏ α ∈ e7PosRoots, (Real.sin ((∑ i : Fin 7, (α i : ℝ) * θ i) / 2) : ℂ)) ∧
      ∀ θ, (∀ α ∈ e7PosRoots, Real.sin ((∑ i : Fin 7, (α i : ℝ) * θ i) / 2) ≠ 0) → 0 < ‖e7WeylDenom θ‖ ^ 2) ∧
    (∀ lam mu : Fin 7 → ℕ,
      ((1 : ℂ) / ((2903040 : ℂ) * (2 * Real.pi : ℂ) ^ 7)) *
        torusIntegral 7 (fun θ => star (e7WeylChar lam θ) * e7WeylChar mu θ * ((‖e7WeylDenom θ‖ ^ 2 : ℝ) : ℂ)) =
        if lam = mu then 1 else 0) ∧
    (∀ lam : Fin 7 → ℕ, ∀ θ : Fin 7 → ℝ,
      (e7WeylChar lam θ).im = 0 ∧
      e7WeylChar lam (θ + e7CenterAngle) = (-1 : ℂ) ^ (e7CenterCharge (e7DomWeight lam)).val * e7WeylChar lam θ) ∧
    (∀ θ : Fin 7 → ℝ,
      (e7WeylChar ![0, 0, 0, 0, 0, 0, 0] 0 = 1 ∧ e7WeylChar ![0, 0, 0, 0, 0, 0, 1] 0 = 56 ∧
        e7WeylChar ![1, 0, 0, 0, 0, 0, 0] 0 = 133 ∧ e7WeylChar ![0, 1, 0, 0, 0, 0, 0] 0 = 912 ∧
        e7WeylChar ![0, 0, 0, 0, 0, 1, 0] 0 = 1539 ∧ e7WeylChar ![0, 0, 1, 0, 0, 0, 0] 0 = 8645 ∧
        e7WeylChar ![0, 0, 0, 0, 1, 0, 0] 0 = 27664 ∧ e7WeylChar ![0, 0, 0, 1, 0, 0, 0] 0 = 365750 ∧
        e7WeylChar ![0, 0, 0, 0, 0, 0, 2] 0 = 1463) ∧
      e7Char56 θ ^ 2 = 1 + e7Char133 θ + e7WeylChar ![0, 0, 0, 0, 0, 0, 2] θ + e7WeylChar ![0, 0, 0, 0, 0, 1, 0] θ ∧
      (e7Char56 θ ^ 2 - e7Char56 (2 • θ)) / 2 = 1 + e7WeylChar ![0, 0, 0, 0, 0, 1, 0] θ ∧
      (e7Char56 θ ^ 2 + e7Char56 (2 • θ)) / 2 = e7Char133 θ + e7WeylChar ![0, 0, 0, 0, 0, 0, 2] θ) ∧
    (∀ p : E7Alg, (∀ w : E7Weyl, e7AlgAct w p = p) → p ∈ Subring.closure (Set.range e7FundCharPoly)) ∧
    ((∀ (φ : Fin 6 → ℝ) (s : ℝ),
        e7WeylChar ![0, 0, 0, 0, 0, 0, 1] (e7E6U1Angle φ s) =
          phaseC (-3 * s) + phaseC (3 * s) + phaseC s * e6Char27 φ + phaseC (-s) * e6Char27Bar φ ∧
        e7WeylChar ![1, 0, 0, 0, 0, 0, 0] (e7E6U1Angle φ s) =
          1 + e6Char78 φ + phaseC (-2 * s) * e6Char27 φ + phaseC (2 * s) * e6Char27Bar φ) ∧
      (∀ (η : Fin 6 → ℝ) (τ : ℝ),
        e7WeylChar ![0, 0, 0, 0, 0, 0, 1] (e7Spin12SU2Angle η τ) =
          2 * (Real.cos τ : ℂ) * (∑ j : Fin 6, 2 * (Real.cos (η j) : ℂ)) +
          ∑ ε ∈ spin12OddSigns, phaseC ((∑ j : Fin 6, (if ε j then (-1 : ℝ) else 1) * η j) / 2))) ∧
    (∀ ψ₁ ψ₂ : Fin 7 → ℝ,
      (∃ w : E7Weyl, e7TorusAngle (e7WeylAngleAct w ψ₁) = e7TorusAngle ψ₂) ↔
      ∀ i : Fin 7, e7WeylChar (Pi.single i 1) ψ₁ = e7WeylChar (Pi.single i 1) ψ₂) ∧
    (∀ (f : (Fin 7 → ℝ) → ℂ), Continuous f →
      (∀ θ (k : Fin 7 → ℤ), f (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = f θ) →
      (∀ w θ, f (e7WeylAngleAct w θ) = f θ) → ∀ {ε : ℝ}, 0 < ε →
      ∃ (S : Finset (Fin 7 → ℕ)) (c : (Fin 7 → ℕ) → ℂ), ∀ θ, ‖f θ - ∑ lam ∈ S, c lam * e7WeylChar lam θ‖ < ε) :=
  ⟨⟨e7_root_and_weight_cards.2.1, e7_weylDenom_eq_prod, e7_weylDenom_eq_trig, fun _ h => e7WeylDenom_norm_sq_pos_of_regular h⟩,
   e7_all_dominant_torus_orthogonality,
   fun lam θ => ⟨e7WeylChar_im_zero lam θ, (e7WeylChar_props lam).2.2.2.2.1 θ⟩,
   fun θ => let h := e7_fundamental_chars_and_tensor_ring θ
     ⟨h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2⟩,
   fun _ h => e7_weylInv_mem_fund_subring h,
   ⟨fun φ s => ⟨(e7_to_e6_u1_char_branching φ s).2.1, (e7_to_e6_u1_char_branching φ s).2.2⟩,
    fun η τ => (e7_to_spin12_su2_char_branching η τ).2.2⟩,
   fun ψ₁ ψ₂ => (e7Torus_orbit_iff_chars_eq ψ₁ ψ₂).2.2.1,
   fun f hc hp hi _ hε => e7_torus_class_function_uniform_approx_by_chars f hc hp hi hε⟩

end
end EverythingIsALie.CompactLie.E7Chars
