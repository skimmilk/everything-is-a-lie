/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.E8.TensorAndBranching
import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-!
# Compact `E₈` Stone–Weierstrass Uniform Density, Exact 4-Way `W(E₈)`-Orbit Separation, and Master Summary

Builds on `CompactE8WeylDenom`, `CompactE8AllWeightChars`, and `CompactE8TensorAndBranching` to prove:
1. **Real & Complex Stone–Weierstrass Uniform Density on `T⁸ / W(E₈)`**
   (`e8_torus_class_function_uniform_approx_by_chars` and
   `e8_torus_complex_class_function_uniform_approx_by_chars`): every continuous `2π`-periodic
   `W(E₈)`-invariant real (or complex) function on `ℝ⁸` is uniformly approximated by finite
   `ℝ`-linear (resp. `ℂ`-linear) combinations of `e8RealChar lam` / `e8WeylChar lam`.
2. **Exact Period Lattice of `e8Torus`** (`e8Torus_eq_iff_e8Exp_eq`):
   `e8Torus θ₁ = e8Torus θ₂ ↔ e8Exp θ₁ = e8Exp θ₂` (from unimodularity `e8Gram * e8Cartan = 1`).
3. **Exact 4-Way `W(E₈)`-Orbit Separation on `T⁸`** (`e8Torus_orbit_iff_chars_eq`):
   `W(E₈)`-orbit ↔ concrete Weyl normalizer conjugacy in `N_{E₈}(T⁸)` ↔ all `e8WeylChar lam` agree ↔
   just the 8 fundamental characters `(χ_{ϖ₀}, …, χ_{ϖ₇})` agree.
4. Concrete non-trivial sanity checks (regular/singular `e8WeylDenom`, pairwise separation of `1`,
   the `Spin(16)/ℤ₂` involution `e8SO16Inv` with `χ_{248} = -8`, and the `(E₆ × SU(3))/ℤ₃` order-3
   element with `χ_{248} = 5`, plus a concrete `W(E₈)`-orbit match) and the master summary theorem
   `compact_e8_character_ring_and_density_master`.
-/

namespace EverythingIsALie.CompactLie.E8Chars
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix BigOperators
open EverythingIsALie.Lie EverythingIsALie.CompactLie.E6 EverythingIsALie.CompactLie.E7
open EverythingIsALie.CompactLie.E8 EverythingIsALie.CompactLie.E8Group
open EverythingIsALie.Lie.E8AdjointRepBridge
noncomputable section

private lemma card_e8WeylSet : e8WeylSet.card = 696729600 := by
  rw [e8WeylSet, e8FrozenUniv_eq, Finset.card_univ, card_e8Weyl]

private lemma e8WeylSet_nonempty : e8WeylSet.Nonempty := ⟨1, mem_e8WeylSet 1⟩

/-! ### 1. Real & Complex Stone–Weierstrass Uniform Density on `T⁸ / W(E₈)` -/

/-- The standard 8-torus coordinate map `θ ↦ (e^{i θ₀}, …, e^{i θ₇})`. -/
def e8ExpCoord (θ : Fin 8 → ℝ) : Fin 8 → ℂ := fun i => Complex.exp ((θ i : ℂ) * Complex.I)

/-- The compact 8-torus `T⁸ = range(e8ExpCoord) ⊂ ℂ⁸`. -/
abbrev E8Torus8 : Set (Fin 8 → ℂ) := Set.range e8ExpCoord

private lemma continuous_e8ExpCoord : Continuous e8ExpCoord :=
  continuous_pi fun i => Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp (continuous_apply i)).mul continuous_const)

private lemma e8ExpCoord_periodic (θ : Fin 8 → ℝ) (k : Fin 8 → ℤ) :
    e8ExpCoord (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = e8ExpCoord θ := funext fun i => by
  simp only [e8ExpCoord, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast,
    add_mul, Complex.exp_add, show 2 * (Real.pi : ℂ) * (k i : ℂ) * Complex.I = (k i : ℂ) * (2 * Real.pi * Complex.I) by ring,
    Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma e8ExpCoord_eq_iff (θ₁ θ₂ : Fin 8 → ℝ) :
    e8ExpCoord θ₁ = e8ExpCoord θ₂ ↔ ∃ k : Fin 8 → ℤ, ∀ i, θ₁ i = θ₂ i + 2 * Real.pi * (k i : ℝ) := by
  refine ⟨fun h => ?_, fun ⟨k, hk⟩ => by rw [show θ₁ = fun i => θ₂ i + 2 * Real.pi * (k i : ℝ) from funext hk, e8ExpCoord_periodic]⟩
  have hex (i : Fin 8) : ∃ n : ℤ, θ₁ i = θ₂ i + 2 * Real.pi * (n : ℝ) := by
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp (congrFun h i)
    have him := congrArg Complex.im hn
    simp only [Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, Complex.intCast_re, Complex.intCast_im, Complex.re_ofNat, Complex.im_ofNat] at him
    exact ⟨n, by linarith⟩
  exact ⟨fun i => (hex i).choose, fun i => (hex i).choose_spec⟩

private abbrev e8Cube : Set (Fin 8 → ℝ) := Set.univ.pi (fun _ => Set.Icc (0 : ℝ) (2 * Real.pi))
private lemma isCompact_e8Cube : IsCompact e8Cube := isCompact_univ_pi fun _ => isCompact_Icc

private lemma e8ExpCoord_image_cube : e8ExpCoord '' e8Cube = E8Torus8 := by
  refine Set.Subset.antisymm (Set.image_subset_range _ _) ?_
  rintro _ ⟨θ, rfl⟩; let k : Fin 8 → ℤ := fun i => Int.floor (θ i / (2 * Real.pi))
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  refine ⟨fun i => θ i + 2 * Real.pi * (-k i : ℤ), fun i _ => ?_, e8ExpCoord_periodic θ (fun i => -k i)⟩
  have hlo : (k i : ℝ) * (2 * Real.pi) ≤ θ i := (le_div_iff₀ h2pi).mp (Int.floor_le _)
  have hhi : θ i < ((k i : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
  exact ⟨by simp only [Int.cast_neg]; linarith, by simp only [Int.cast_neg]; linarith⟩

private instance compactSpace_e8Torus8 : CompactSpace E8Torus8 :=
  isCompact_iff_compactSpace.mp (e8ExpCoord_image_cube ▸ isCompact_e8Cube.image continuous_e8ExpCoord)

private lemma e8Torus8_ne_zero (z : E8Torus8) (i : Fin 8) : z.1 i ≠ 0 := by
  obtain ⟨θ, hθ⟩ := z.2; rw [← hθ]; exact Complex.exp_ne_zero _

private lemma e8Torus8_star (z : E8Torus8) (i : Fin 8) : star (z.1 i) = (z.1 i)⁻¹ := by
  obtain ⟨θ, hθ⟩ := z.2; rw [← hθ, e8ExpCoord, Complex.star_def, ← Complex.exp_conj, ← Complex.exp_neg]; simp [Complex.conj_ofReal]

private def e8TorusMonomial (c : Fin 8 → ℤ) : C(E8Torus8, ℂ) :=
  ⟨fun z => ∏ i : Fin 8, (z.1 i) ^ (c i),
    continuous_finsetProd _ fun i _ => ((continuous_apply i).comp continuous_subtype_val).zpow₀ (c i) (fun z => Or.inl (e8Torus8_ne_zero z i))⟩

private lemma e8TorusMonomial_eval (c : Fin 8 → ℤ) (θ : Fin 8 → ℝ) :
    e8TorusMonomial c ⟨e8ExpCoord θ, ⟨θ, rfl⟩⟩ = torusChar 8 c θ := by
  change ∏ i : Fin 8, (e8ExpCoord θ i) ^ (c i) = ∏ i : Fin 8, Complex.exp ((c i : ℂ) * (θ i : ℂ) * Complex.I)
  exact Finset.prod_congr rfl fun i _ => by rw [e8ExpCoord, ← Complex.exp_int_mul]; congr 1; ring

private abbrev e8TrigSubmodule : Submodule ℂ C(E8Torus8, ℂ) := Submodule.span ℂ (Set.range e8TorusMonomial)

private def e8TrigStarSubalgebra : StarSubalgebra ℂ C(E8Torus8, ℂ) where
  carrier := e8TrigSubmodule
  mul_mem' {x y} hx hy := Submodule.span_induction (p := fun x _ => x * y ∈ e8TrigSubmodule) (by
    rintro _ ⟨c, rfl⟩
    exact Submodule.span_induction (p := fun y _ => e8TorusMonomial c * y ∈ e8TrigSubmodule) (by
      rintro _ ⟨d, rfl⟩
      rw [show e8TorusMonomial c * e8TorusMonomial d = e8TorusMonomial (c + d) by
        ext z; simp only [e8TorusMonomial, ContinuousMap.mul_apply, ContinuousMap.coe_mk, ← Finset.prod_mul_distrib, Pi.add_apply]
        exact Finset.prod_congr rfl fun i _ => (zpow_add₀ (e8Torus8_ne_zero z i) (c i) (d i)).symm]
      exact Submodule.subset_span ⟨c + d, rfl⟩)
      (by simp) (fun _ _ _ _ hu hv => by rw [mul_add]; exact Submodule.add_mem _ hu hv) (fun a _ _ hu => by rw [mul_smul_comm]; exact Submodule.smul_mem _ a hu) hy)
    (by simp) (fun _ _ _ _ hu hv => by rw [add_mul]; exact Submodule.add_mem _ hu hv) (fun a _ _ hu => by rw [smul_mul_assoc]; exact Submodule.smul_mem _ a hu) hx
  one_mem' := by rw [show (1 : C(E8Torus8, ℂ)) = e8TorusMonomial 0 by ext z; simp [e8TorusMonomial]]; exact Submodule.subset_span ⟨0, rfl⟩
  add_mem' hx hy := Submodule.add_mem _ hx hy; zero_mem' := Submodule.zero_mem _
  algebraMap_mem' a := by rw [show (algebraMap ℂ C(E8Torus8, ℂ)) a = a • e8TorusMonomial 0 by ext z; simp [e8TorusMonomial]]; exact Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩)
  star_mem' {x} hx := Submodule.span_induction (p := fun x _ => star x ∈ e8TrigSubmodule) (by
    rintro _ ⟨c, rfl⟩
    rw [show star (e8TorusMonomial c) = e8TorusMonomial (-c) by
      ext z; simp only [e8TorusMonomial, ContinuousMap.star_apply, ContinuousMap.coe_mk, star_prod, Pi.neg_apply]
      exact Finset.prod_congr rfl fun i _ => by rw [star_zpow₀, e8Torus8_star z i, inv_zpow', zpow_neg]]
    exact Submodule.subset_span ⟨-c, rfl⟩)
    (by simp) (fun _ _ _ _ hu hv => by rw [star_add]; exact Submodule.add_mem _ hu hv) (fun a _ _ hu => by rw [star_smul]; exact Submodule.smul_mem _ (star a) hu) hx

private lemma e8TrigStarSubalgebra_separatesPoints : e8TrigStarSubalgebra.SeparatesPoints := fun x y hxy => by
  obtain ⟨i, hi⟩ : ∃ i : Fin 8, x.1 i ≠ y.1 i := by by_contra hall; push Not at hall; exact hxy (Subtype.ext (funext hall))
  refine ⟨e8TorusMonomial (Pi.single i 1), ⟨e8TorusMonomial (Pi.single i 1), Submodule.subset_span ⟨Pi.single i 1, rfl⟩, rfl⟩, ?_⟩
  have heval (z : E8Torus8) : e8TorusMonomial (Pi.single i 1) z = z.1 i := by
    simp only [e8TorusMonomial, ContinuousMap.coe_mk]
    rw [Finset.prod_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj]) (fun h => (h (Finset.mem_univ _)).elim)]; simp
  rw [heval x, heval y]; exact hi

private lemma e8AlgEval_weylInv_mem_realChar_span {p : E8Alg} (hinv : ∀ w : E8Weyl, e8AlgAct w p = p) :
    (fun θ : Fin 8 → ℝ => (e8AlgEval θ p).re) ∈ Submodule.span ℝ (Set.range e8RealChar) ∧
    ∀ θ : Fin 8 → ℝ, ((e8AlgEval θ p).re : ℂ) = e8AlgEval θ p := by
  have hmem := e8_weylInv_mem_char_span hinv
  exact ⟨AddSubgroup.closure_induction (p := fun q _ => (fun θ => (e8AlgEval θ q).re) ∈ Submodule.span ℝ (Set.range e8RealChar))
      (by rintro _ ⟨lam, rfl⟩; exact Submodule.subset_span ⟨lam, rfl⟩) (by simp only [map_zero, Complex.zero_re]; exact Submodule.zero_mem _)
      (fun _ _ _ _ ha hb => by simp only [map_add, Complex.add_re]; exact Submodule.add_mem _ ha hb)
      (fun _ _ ha => by simp only [map_neg, Complex.neg_re]; exact Submodule.neg_mem _ ha) hmem,
    fun θ => AddSubgroup.closure_induction (p := fun q _ => ((e8AlgEval θ q).re : ℂ) = e8AlgEval θ q)
      (by rintro _ ⟨lam, rfl⟩; exact e8RealChar_eq_complex lam θ) (by simp)
      (fun _ _ _ _ ha hb => by simp [ha, hb]) (fun _ _ ha => by simp [ha]) hmem⟩

/-- **Real Stone–Weierstrass Uniform Density on `T⁸ / W(E₈)`:**
Every continuous `2π`-periodic `W(E₈)`-invariant real function `f : (Fin 8 → ℝ) → ℝ` is uniformly
approximated to within any `ε > 0` by a finite `ℝ`-linear combination of `e8RealChar lam`
(equivalently `e8WeylChar lam`). -/
theorem e8_torus_class_function_uniform_approx_by_chars
    (f : (Fin 8 → ℝ) → ℝ) (hcont : Continuous f)
    (hper : ∀ (θ : Fin 8 → ℝ) (k : Fin 8 → ℤ), f (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = f θ)
    (hinv : ∀ (w : E8Weyl) (θ : Fin 8 → ℝ), f (e8WeylAngleAct w θ) = f θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (Fin 8 → ℕ)) (c : (Fin 8 → ℕ) → ℝ),
      (∀ θ : Fin 8 → ℝ, |f θ - ∑ lam ∈ S, c lam * e8RealChar lam θ| < ε) ∧
      (∀ θ : Fin 8 → ℝ, ‖(f θ : ℂ) - ∑ lam ∈ S, (c lam : ℂ) * e8WeylChar lam θ‖ < ε) := by
  have : CompactSpace e8Cube := isCompact_iff_compactSpace.mp isCompact_e8Cube
  let π : e8Cube → E8Torus8 := fun x => ⟨e8ExpCoord x.1, ⟨x.1, rfl⟩⟩
  have hπ_cont : Continuous π := (continuous_e8ExpCoord.comp continuous_subtype_val).subtype_mk _
  have hπ_quot : Topology.IsQuotientMap π := hπ_cont.isClosedMap.isQuotientMap hπ_cont fun z => by
    have hz : z.1 ∈ e8ExpCoord '' e8Cube := by rw [e8ExpCoord_image_cube]; exact z.2
    obtain ⟨θ, hθ, hEq⟩ := hz; exact ⟨⟨θ, hθ⟩, Subtype.ext hEq⟩
  let fbar : E8Torus8 → ℂ := fun z => (f z.2.choose : ℂ)
  have hfbar_eq (θ : Fin 8 → ℝ) : fbar ⟨e8ExpCoord θ, ⟨θ, rfl⟩⟩ = (f θ : ℂ) := by
    obtain ⟨k, hk⟩ := (e8ExpCoord_eq_iff _ _).mp (⟨e8ExpCoord θ, ⟨θ, rfl⟩⟩ : E8Torus8).2.choose_spec
    change (f _ : ℂ) = (f θ : ℂ)
    rw [show (⟨e8ExpCoord θ, ⟨θ, rfl⟩⟩ : E8Torus8).2.choose = fun i => θ i + 2 * Real.pi * (k i : ℝ) from funext hk, hper]
  let F : C(E8Torus8, ℂ) := ⟨fbar, hπ_quot.continuous_iff.mpr <| by
    rw [show fbar ∘ π = fun x : e8Cube => (f x.1 : ℂ) from funext fun x => hfbar_eq x.1]
    exact Complex.continuous_ofReal.comp (hcont.comp continuous_subtype_val)⟩
  have htop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints e8TrigStarSubalgebra e8TrigStarSubalgebra_separatesPoints
  obtain ⟨q, hq_mem, hq_dist⟩ := Metric.mem_closure_iff.mp
    (show F ∈ closure (e8TrigStarSubalgebra : Set C(E8Torus8, ℂ)) from show F ∈ e8TrigStarSubalgebra.topologicalClosure from htop.symm ▸ trivial) ε hε
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hq_mem
  have hq_eval (θ : Fin 8 → ℝ) : q ⟨e8ExpCoord θ, ⟨θ, rfl⟩⟩ = ∑ m ∈ a.support, a m * torusChar 8 m θ := by
    simpa [Finsupp.sum, ContinuousMap.coe_sum, Finset.sum_apply, e8TorusMonomial_eval] using congrArg (fun g : C(E8Torus8, ℂ) => g ⟨e8ExpCoord θ, ⟨θ, rfl⟩⟩) ha.symm
  let p_avg (m : Fin 8 → ℤ) : E8Alg := ∑ w ∈ e8WeylSet, e8AlgAct w (AddMonoidAlgebra.single m 1)
  have hp_inv (m : Fin 8 → ℤ) (u : E8Weyl) : e8AlgAct u (p_avg m) = p_avg m := by
    simp only [p_avg, map_sum]
    refine Finset.sum_bij (fun w _ => u * w) (fun _ _ => mem_e8WeylSet _) (fun _ _ _ _ h => mul_left_cancel h)
      (fun v _ => ⟨u⁻¹ * v, mem_e8WeylSet _, by simp⟩) (fun w _ => ?_)
    rw [e8AlgAct_single, e8AlgAct_single, e8AlgAct_single, mul_smul]
  have hp_eval (m : Fin 8 → ℤ) (θ : Fin 8 → ℝ) : e8AlgEval θ (p_avg m) = ∑ w ∈ e8WeylSet, torusChar 8 m (e8WeylAngleAct w θ) := by
    simp only [p_avg, map_sum]
    refine Finset.sum_bij (fun w _ => w⁻¹) (fun _ _ => mem_e8WeylSet _) (fun _ _ _ _ h => inv_injective h)
      (fun v _ => ⟨v⁻¹, mem_e8WeylSet _, inv_inv v⟩) (fun w _ => ?_)
    rw [e8AlgAct_single, e8AlgEval_single, Int.cast_one, one_mul, torusChar_e8WeylAngleAct, inv_inv]
  let avgFn : (Fin 8 → ℝ) → ℝ := fun θ => ((696729600 : ℝ)⁻¹) * ∑ m ∈ a.support, (a m).re * (e8AlgEval θ (p_avg m)).re
  have havg_mem : avgFn ∈ Submodule.span ℝ (Set.range e8RealChar) := Submodule.smul_mem _ _ <| by
    rw [show (fun θ => ∑ m ∈ a.support, (a m).re * (e8AlgEval θ (p_avg m)).re) =
        ∑ m ∈ a.support, (a m).re • (fun θ => (e8AlgEval θ (p_avg m)).re) from funext fun θ => by simp [Finset.sum_apply]]
    exact Submodule.sum_mem _ fun m _ => Submodule.smul_mem _ _ (e8AlgEval_weylInv_mem_realChar_span (hp_inv m)).1
  have havg_eq (θ : Fin 8 → ℝ) : avgFn θ = ((696729600 : ℝ)⁻¹) * ∑ w ∈ e8WeylSet, (q ⟨e8ExpCoord (e8WeylAngleAct w θ), ⟨_, rfl⟩⟩).re := by
    simp only [avgFn]; apply congrArg (((696729600 : ℝ)⁻¹) * ·); simp_rw [hq_eval, Complex.re_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    have h1 : (a m * e8AlgEval θ (p_avg m)).re = (a m).re * (e8AlgEval θ (p_avg m)).re := by
      rw [← (e8AlgEval_weylInv_mem_realChar_span (hp_inv m)).2 θ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [← h1, hp_eval, Finset.mul_sum, Complex.re_sum]
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp havg_mem
  have hc_eval (θ : Fin 8 → ℝ) : ∑ lam ∈ c.support, c lam * e8RealChar lam θ = avgFn θ := by
    simpa [Finsupp.sum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using congrFun hc θ
  have hbound (θ : Fin 8 → ℝ) : |f θ - avgFn θ| < ε := by
    have hW : (e8WeylSet.card : ℝ) = 696729600 := by exact_mod_cast card_e8WeylSet
    have hdiff : f θ - avgFn θ = ((696729600 : ℝ)⁻¹) * ∑ w ∈ e8WeylSet, (f (e8WeylAngleAct w θ) - (q ⟨e8ExpCoord (e8WeylAngleAct w θ), ⟨_, rfl⟩⟩).re) := by
      rw [havg_eq, Finset.sum_sub_distrib, Finset.sum_congr rfl fun w _ => hinv w θ, Finset.sum_const, nsmul_eq_mul, hW]; ring
    have hterm (w : E8Weyl) : |f (e8WeylAngleAct w θ) - (q ⟨e8ExpCoord (e8WeylAngleAct w θ), ⟨_, rfl⟩⟩).re| < ε := by
      rw [show f (e8WeylAngleAct w θ) - (q ⟨e8ExpCoord (e8WeylAngleAct w θ), ⟨_, rfl⟩⟩).re = ((F - q) ⟨e8ExpCoord (e8WeylAngleAct w θ), ⟨_, rfl⟩⟩).re by
        simp only [ContinuousMap.sub_apply, F, ContinuousMap.coe_mk, hfbar_eq, Complex.sub_re, Complex.ofReal_re]]
      exact lt_of_le_of_lt (Complex.abs_re_le_norm _) (lt_of_le_of_lt (ContinuousMap.norm_coe_le_norm (F - q) _) (by rwa [← dist_eq_norm]))
    rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < (696729600 : ℝ)⁻¹)]
    have hsum_lt : |∑ w ∈ e8WeylSet, (f (e8WeylAngleAct w θ) - (q ⟨e8ExpCoord (e8WeylAngleAct w θ), ⟨_, rfl⟩⟩).re)| < 696729600 * ε :=
      calc _ ≤ ∑ w ∈ e8WeylSet, |f (e8WeylAngleAct w θ) - (q ⟨e8ExpCoord (e8WeylAngleAct w θ), ⟨_, rfl⟩⟩).re| := Finset.abs_sum_le_sum_abs _ _
        _ < ∑ _w ∈ e8WeylSet, ε := Finset.sum_lt_sum_of_nonempty e8WeylSet_nonempty fun w _ => hterm w
        _ = 696729600 * ε := by rw [Finset.sum_const, nsmul_eq_mul, hW]
    nlinarith
  refine ⟨c.support, fun lam => c lam, fun θ => by rw [hc_eval]; exact hbound θ, fun θ => ?_⟩
  rw [show (f θ : ℂ) - ∑ lam ∈ c.support, (c lam : ℂ) * e8WeylChar lam θ = ((f θ - ∑ lam ∈ c.support, c lam * e8RealChar lam θ : ℝ) : ℂ) by
    simp_rw [← e8RealChar_eq_complex]; push_cast; rfl, Complex.norm_real, Real.norm_eq_abs, hc_eval]; exact hbound θ

/-- **Complex Stone–Weierstrass Uniform Density on `T⁸ / W(E₈)`:**
Every continuous `2π`-periodic `W(E₈)`-invariant complex function `f : (Fin 8 → ℝ) → ℂ` is
uniformly approximated to within any `ε > 0` by a finite `ℂ`-linear combination of `e8WeylChar lam`. -/
theorem e8_torus_complex_class_function_uniform_approx_by_chars
    (f : (Fin 8 → ℝ) → ℂ) (hcont : Continuous f)
    (hper : ∀ (θ : Fin 8 → ℝ) (k : Fin 8 → ℤ), f (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = f θ)
    (hinv : ∀ (w : E8Weyl) (θ : Fin 8 → ℝ), f (e8WeylAngleAct w θ) = f θ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (S : Finset (Fin 8 → ℕ)) (c : (Fin 8 → ℕ) → ℂ),
      ∀ θ : Fin 8 → ℝ, ‖f θ - ∑ lam ∈ S, c lam * e8WeylChar lam θ‖ < ε := by
  classical
  obtain ⟨SR, cR, hR, _⟩ := e8_torus_class_function_uniform_approx_by_chars (fun θ => (f θ).re)
    (Complex.continuous_re.comp hcont) (fun θ k => congrArg Complex.re (hper θ k))
    (fun w θ => congrArg Complex.re (hinv w θ)) (half_pos hε)
  obtain ⟨SI, cI, hI, _⟩ := e8_torus_class_function_uniform_approx_by_chars (fun θ => (f θ).im)
    (Complex.continuous_im.comp hcont) (fun θ k => congrArg Complex.im (hper θ k))
    (fun w θ => congrArg Complex.im (hinv w θ)) (half_pos hε)
  let S : Finset (Fin 8 → ℕ) := SR ∪ SI
  let c : (Fin 8 → ℕ) → ℂ := fun lam =>
    (if lam ∈ SR then (cR lam : ℂ) else 0) + (if lam ∈ SI then (cI lam : ℂ) else 0) * Complex.I
  refine ⟨S, c, fun θ => ?_⟩
  have hsum : ∑ lam ∈ S, c lam * e8WeylChar lam θ =
      ((∑ lam ∈ SR, cR lam * e8RealChar lam θ : ℝ) : ℂ) + ((∑ lam ∈ SI, cI lam * e8RealChar lam θ : ℝ) : ℂ) * Complex.I := by
    have h1 : ∑ lam ∈ S, (if lam ∈ SR then (cR lam : ℂ) else 0) * e8WeylChar lam θ =
        ((∑ lam ∈ SR, cR lam * e8RealChar lam θ : ℝ) : ℂ) := by
      rw [← Finset.sum_subset Finset.subset_union_left (fun lam _ hnot => by simp [hnot])]
      simp_rw [← e8RealChar_eq_complex, Complex.ofReal_sum, Complex.ofReal_mul]
      exact Finset.sum_congr rfl fun lam hlam => by simp [hlam]
    have h2 : ∑ lam ∈ S, (if lam ∈ SI then (cI lam : ℂ) else 0) * Complex.I * e8WeylChar lam θ =
        ((∑ lam ∈ SI, cI lam * e8RealChar lam θ : ℝ) : ℂ) * Complex.I := by
      rw [← Finset.sum_subset Finset.subset_union_right (fun lam _ hnot => by simp [hnot])]
      simp_rw [← e8RealChar_eq_complex, Complex.ofReal_sum, Complex.ofReal_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun lam hlam => by simp [hlam]; ring
    rw [← h1, ← h2, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun lam _ => by dsimp only [c]; ring
  rw [hsum, show f θ = ((f θ).re : ℂ) + ((f θ).im : ℂ) * Complex.I from (Complex.re_add_im (f θ)).symm,
    show (((f θ).re : ℂ) + ((f θ).im : ℂ) * Complex.I) -
        (((∑ lam ∈ SR, cR lam * e8RealChar lam θ : ℝ) : ℂ) + ((∑ lam ∈ SI, cI lam * e8RealChar lam θ : ℝ) : ℂ) * Complex.I) =
      (((f θ).re - ∑ lam ∈ SR, cR lam * e8RealChar lam θ : ℝ) : ℂ) +
        (((f θ).im - ∑ lam ∈ SI, cI lam * e8RealChar lam θ : ℝ) : ℂ) * Complex.I by push_cast; ring]
  calc ‖(((f θ).re - ∑ lam ∈ SR, cR lam * e8RealChar lam θ : ℝ) : ℂ) +
        (((f θ).im - ∑ lam ∈ SI, cI lam * e8RealChar lam θ : ℝ) : ℂ) * Complex.I‖
      ≤ ‖(((f θ).re - ∑ lam ∈ SR, cR lam * e8RealChar lam θ : ℝ) : ℂ)‖ +
        ‖(((f θ).im - ∑ lam ∈ SI, cI lam * e8RealChar lam θ : ℝ) : ℂ) * Complex.I‖ := norm_add_le _ _
    _ = |(f θ).re - ∑ lam ∈ SR, cR lam * e8RealChar lam θ| + |(f θ).im - ∑ lam ∈ SI, cI lam * e8RealChar lam θ| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    _ < ε / 2 + ε / 2 := add_lt_add (hR θ) (hI θ)
    _ = ε := add_halves ε

/-! ### 2. Exact Period Lattice of `e8Torus` and 4-Way `W(E₈)`-Orbit Separation on `T⁸` -/

/-- **Exact Period Lattice of `e8Torus`** (from unimodularity `e8Gram * e8Cartan = 1`):
`e8Torus θ₁ = e8Torus θ₂ ↔ e8ExpCoord θ₁ = e8ExpCoord θ₂`. -/
theorem e8Torus_eq_iff_e8ExpCoord_eq (θ₁ θ₂ : Fin 8 → ℝ) :
    e8Torus θ₁ = e8Torus θ₂ ↔ e8ExpCoord θ₁ = e8ExpCoord θ₂ := by
  have hdot_simple (j : Fin 8) (θ : Fin 8 → ℝ) :
      dotProduct (halfVec ℝ (e8SimpleVec j)) (e8AngleFromCartan θ) = ∑ m : Fin 8, (e8Cartan j m : ℝ) * θ m := by
    have hdot (a b : Fin 8) : dotProduct (halfVec ℝ (e8SimpleVec a)) (halfVec ℝ (e8SimpleVec b)) = (e8Cartan a b : ℝ) := by
      have h := dot_halfVec_eq_int ℝ (e8SimpleVec_isE8Vec a) (e8SimpleVec_isE8Vec b)
      have h4 : dotZ (e8SimpleVec a) (e8SimpleVec b) / 4 = e8Cartan a b := by fin_cases a <;> fin_cases b <;> decide
      simpa [dotProduct, h4] using h
    simp only [e8AngleFromCartan, dotProduct, Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← hdot j m, dotProduct, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
  constructor
  · intro h
    have htr (j : Fin 8) :
        Complex.exp (((dotProduct (halfVec ℝ (e8SimpleVec j)) (e8AngleFromCartan θ₁) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((dotProduct (halfVec ℝ (e8SimpleVec j)) (e8AngleFromCartan θ₂) : ℝ) : ℂ) * Complex.I) := by
      let r := e8SimplePosRoot j
      have hm := congrArg (fun g : CompactE8 => g.1.1 *ᵥ e8BasisU r) h
      change e8TorusRawMat (e8AngleFromCartan θ₁) *ᵥ e8BasisU r = e8TorusRawMat (e8AngleFromCartan θ₂) *ᵥ e8BasisU r at hm
      rw [e8TorusRawMat_mulVec, e8TorusRawMat_mulVec] at hm
      have hcos : Real.cos (dotProduct (halfVec ℝ r.1.1) (e8AngleFromCartan θ₁)) =
          Real.cos (dotProduct (halfVec ℝ r.1.1) (e8AngleFromCartan θ₂)) := by
        simpa [e8TorusAct, e8BasisU] using congrFun (congrArg e8UPart hm) r
      have hsin : Real.sin (dotProduct (halfVec ℝ r.1.1) (e8AngleFromCartan θ₁)) =
          Real.sin (dotProduct (halfVec ℝ r.1.1) (e8AngleFromCartan θ₂)) := by
        simpa [e8TorusAct, e8BasisU] using congrFun (congrArg e8VPart hm) r
      change Complex.exp (((dotProduct (halfVec ℝ r.1.1) (e8AngleFromCartan θ₁) : ℝ) : ℂ) * Complex.I) =
        Complex.exp (((dotProduct (halfVec ℝ r.1.1) (e8AngleFromCartan θ₂) : ℝ) : ℂ) * Complex.I)
      rw [Complex.exp_mul_I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_cos,
        ← Complex.ofReal_sin, ← Complex.ofReal_sin, hcos, hsin]
    funext k
    have hprod (θ : Fin 8 → ℝ) :
        (∏ j : Fin 8, (Complex.exp (((dotProduct (halfVec ℝ (e8SimpleVec j)) (e8AngleFromCartan θ) : ℝ) : ℂ) * Complex.I)) ^ (e8Gram k j)) =
          e8ExpCoord θ k := by
      have hpow (j : Fin 8) :
          (Complex.exp (((dotProduct (halfVec ℝ (e8SimpleVec j)) (e8AngleFromCartan θ) : ℝ) : ℂ) * Complex.I)) ^ (e8Gram k j) =
            Complex.exp ((((e8Gram k j : ℝ) * (∑ m : Fin 8, (e8Cartan j m : ℝ) * θ m) : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_int_mul, hdot_simple]; congr 1; push_cast; ring
      simp_rw [hpow, ← Complex.exp_sum]; unfold e8ExpCoord; congr 1
      have hgm (m : Fin 8) : ∑ j : Fin 8, (e8Gram k j : ℝ) * (e8Cartan j m : ℝ) = if k = m then 1 else 0 := by
        have hm := congrFun (congrFun e8Gram_mul_e8Cartan k) m; simp only [Matrix.mul_apply, Matrix.one_apply] at hm; exact_mod_cast hm
      have hsum : ∑ j : Fin 8, (e8Gram k j : ℝ) * ∑ m : Fin 8, (e8Cartan j m : ℝ) * θ m = θ k := by
        simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
        calc ∑ m : Fin 8, ∑ j : Fin 8, (e8Gram k j : ℝ) * ((e8Cartan j m : ℝ) * θ m)
            = ∑ m : Fin 8, (∑ j : Fin 8, (e8Gram k j : ℝ) * (e8Cartan j m : ℝ)) * θ m :=
                Finset.sum_congr rfl fun m _ => by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
          _ = θ k := by simp [hgm]
      rw [← Finset.sum_mul, ← Complex.ofReal_sum, hsum]
    rw [← hprod θ₁, ← hprod θ₂]
    exact Finset.prod_congr rfl fun j _ => by rw [htr j]
  · intro h; obtain ⟨k, hk⟩ := (e8ExpCoord_eq_iff θ₁ θ₂).mp h
    apply Subtype.ext; apply Subtype.ext; apply Matrix.ext_of_mulVec_single; intro idx
    change e8TorusRawMat (e8AngleFromCartan θ₁) *ᵥ Pi.single idx 1 = e8TorusRawMat (e8AngleFromCartan θ₂) *ᵥ Pi.single idx 1
    rw [e8TorusRawMat_mulVec, e8TorusRawMat_mulVec]
    have hshift (r : E8PosRoot) : ∃ n : ℤ, dotProduct (halfVec ℝ r.1.1) (e8AngleFromCartan θ₁) =
        dotProduct (halfVec ℝ r.1.1) (e8AngleFromCartan θ₂) + n * (2 * Real.pi) := by
      have hdecomp : halfVec ℝ r.1.1 = ∑ j : Fin 8, (e8CoordsZ r.1.1 j : ℝ) • halfVec ℝ (e8SimpleVec j) := by
        funext i; have h1 := congrFun (e8_decomp_Z r.1.2.1) i
        simp only [halfVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sum, Int.cast_mul, h1]
        rw [Finset.sum_div]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hdot (θ : Fin 8 → ℝ) : dotProduct (halfVec ℝ r.1.1) (e8AngleFromCartan θ) =
          ∑ m : Fin 8, ((∑ j : Fin 8, e8CoordsZ r.1.1 j * e8Cartan j m : ℤ) : ℝ) * θ m := by
        rw [hdecomp, sum_dotProduct]; simp_rw [smul_dotProduct, smul_eq_mul, hdot_simple, Finset.mul_sum]
        rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ => ?_
        simp only [Int.cast_sum, Int.cast_mul, Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring
      refine ⟨∑ m : Fin 8, (∑ j : Fin 8, e8CoordsZ r.1.1 j * e8Cartan j m) * k m, ?_⟩
      rw [hdot θ₁, hdot θ₂]
      simp only [hk, mul_add, Finset.sum_add_distrib, Int.cast_sum, Int.cast_mul, Finset.sum_mul]
      congr 1; exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    apply e8Vec_ext <;> funext r
    · simp [e8TorusAct]
    · obtain ⟨n, hn⟩ := hshift r
      simp only [e8TorusAct, e8UPart_mk, hn, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]
    · obtain ⟨n, hn⟩ := hshift r
      simp only [e8TorusAct, e8VPart_mk, hn, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

private lemma e8ExpCoord_weylAngleAct_periodic (w : E8Weyl) (θ : Fin 8 → ℝ) (k : Fin 8 → ℤ) :
    e8ExpCoord (e8WeylAngleAct w (fun i => θ i + 2 * Real.pi * (k i : ℝ))) = e8ExpCoord (e8WeylAngleAct w θ) := by
  let k' : Fin 8 → ℤ := w⁻¹.valᵀ *ᵥ k
  have hlin : e8WeylAngleAct w (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = fun i => e8WeylAngleAct w θ i + 2 * Real.pi * (k' i : ℝ) := funext fun i => by
    simp only [e8WeylAngleAct, k', Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply, Int.cast_sum, Int.cast_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hlin, e8ExpCoord_periodic]

private lemma e8_fund_eq_imp_all_chars_eq {θ₁ θ₂ : Fin 8 → ℝ}
    (hfund : ∀ i : Fin 8, e8WeylChar (Pi.single i 1) θ₁ = e8WeylChar (Pi.single i 1) θ₂) (lam : Fin 8 → ℕ) :
    e8WeylChar lam θ₁ = e8WeylChar lam θ₂ :=
  Subring.closure_induction (p := fun q _ => e8AlgEval θ₁ q = e8AlgEval θ₂ q)
    (by rintro _ ⟨i, rfl⟩; exact hfund i) (by simp) (by simp) (fun _ _ _ _ ha hb => by simp [ha, hb])
    (fun _ _ ha => by simp [ha]) (fun _ _ _ _ ha hb => by simp [ha, hb]) (e8_weylInv_mem_fund_subring (fun w => e8AlgAct_weylCharPoly w lam))

/-- **Exact 4-Way `W(E₈)`-Orbit Separation Theorem on `T⁸`:**
For any `θ₁, θ₂ : Fin 8 → ℝ`, `e8Torus θ₁` and `e8Torus θ₂` lie in the same `W(E₈)`-orbit
iff they are conjugate by a concrete Weyl normalizer `n ∈ N_{E₈}(T⁸)` iff all `e8WeylChar lam`
agree iff just the 8 fundamental characters `(χ_{ϖ₀}, …, χ_{ϖ₇})` agree. -/
theorem e8Torus_orbit_iff_chars_eq (θ₁ θ₂ : Fin 8 → ℝ) :
    ((∃ w : E8Weyl, e8Torus (e8WeylAngleAct w θ₁) = e8Torus θ₂) ↔
      (∃ n : CompactE8, (∃ w : E8Weyl, ∀ θ : Fin 8 → ℝ, n * e8Torus θ * n⁻¹ = e8Torus (e8WeylAngleAct w θ)) ∧
        n * e8Torus θ₁ * n⁻¹ = e8Torus θ₂)) ∧
    ((∃ w : E8Weyl, e8Torus (e8WeylAngleAct w θ₁) = e8Torus θ₂) ↔
      ∀ lam : Fin 8 → ℕ, e8WeylChar lam θ₁ = e8WeylChar lam θ₂) ∧
    ((∃ w : E8Weyl, e8Torus (e8WeylAngleAct w θ₁) = e8Torus θ₂) ↔
      ∀ i : Fin 8, e8WeylChar (Pi.single i 1) θ₁ = e8WeylChar (Pi.single i 1) θ₂) ∧
    ((∃ w : E8Weyl, e8Torus (e8WeylAngleAct w θ₁) = e8Torus θ₂) ↔
      e8WeylChar ![1, 0, 0, 0, 0, 0, 0, 0] θ₁ = e8WeylChar ![1, 0, 0, 0, 0, 0, 0, 0] θ₂ ∧
      e8WeylChar ![0, 1, 0, 0, 0, 0, 0, 0] θ₁ = e8WeylChar ![0, 1, 0, 0, 0, 0, 0, 0] θ₂ ∧
      e8WeylChar ![0, 0, 1, 0, 0, 0, 0, 0] θ₁ = e8WeylChar ![0, 0, 1, 0, 0, 0, 0, 0] θ₂ ∧
      e8WeylChar ![0, 0, 0, 1, 0, 0, 0, 0] θ₁ = e8WeylChar ![0, 0, 0, 1, 0, 0, 0, 0] θ₂ ∧
      e8WeylChar ![0, 0, 0, 0, 1, 0, 0, 0] θ₁ = e8WeylChar ![0, 0, 0, 0, 1, 0, 0, 0] θ₂ ∧
      e8WeylChar ![0, 0, 0, 0, 0, 1, 0, 0] θ₁ = e8WeylChar ![0, 0, 0, 0, 0, 1, 0, 0] θ₂ ∧
      e8WeylChar ![0, 0, 0, 0, 0, 0, 1, 0] θ₁ = e8WeylChar ![0, 0, 0, 0, 0, 0, 1, 0] θ₂ ∧
      e8WeylChar ![0, 0, 0, 0, 0, 0, 0, 1] θ₁ = e8WeylChar ![0, 0, 0, 0, 0, 0, 0, 1] θ₂) := by
  have horb_all : (∃ w : E8Weyl, e8Torus (e8WeylAngleAct w θ₁) = e8Torus θ₂) ↔
      ∀ lam : Fin 8 → ℕ, e8WeylChar lam θ₁ = e8WeylChar lam θ₂ := by
    constructor
    · rintro ⟨w, hw⟩ lam; obtain ⟨k, hk⟩ := (e8ExpCoord_eq_iff _ _).mp ((e8Torus_eq_iff_e8ExpCoord_eq _ _).mp hw.symm)
      rw [show θ₂ = fun i => e8WeylAngleAct w θ₁ i + 2 * Real.pi * (k i : ℝ) from funext hk,
        (e8WeylChar_props lam).2.1 k (e8WeylAngleAct w θ₁), (e8WeylChar_props lam).2.2.2.1 w θ₁]
    · intro hall; by_contra hnot; push Not at hnot
      let bump : (Fin 8 → ℝ) → ℝ := fun θ => ∏ w ∈ e8WeylSet, dist (e8ExpCoord (e8WeylAngleAct w θ)) (e8ExpCoord θ₁)
      have hcont_act (w : E8Weyl) : Continuous (e8WeylAngleAct w) := continuous_pi fun i => by
        unfold e8WeylAngleAct; simp only [Matrix.mulVec, dotProduct]; exact continuous_finsetSum _ fun j _ => continuous_const.mul (continuous_apply j)
      have hcont : Continuous bump := continuous_finsetProd _ fun w _ => (continuous_e8ExpCoord.comp (hcont_act w)).dist continuous_const
      have hper (θ : Fin 8 → ℝ) (k : Fin 8 → ℤ) : bump (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = bump θ :=
        Finset.prod_congr rfl fun w _ => by rw [e8ExpCoord_weylAngleAct_periodic]
      have hinv (u : E8Weyl) (θ : Fin 8 → ℝ) : bump (e8WeylAngleAct u θ) = bump θ :=
        Finset.prod_bij (fun w _ => w * u) (fun _ _ => mem_e8WeylSet _) (fun _ _ _ _ h => mul_right_cancel h)
          (fun v _ => ⟨v * u⁻¹, mem_e8WeylSet _, by simp⟩) (fun w _ => by rw [e8WeylAngleAct_mul])
      have hb1 : bump θ₁ = 0 := Finset.prod_eq_zero (mem_e8WeylSet 1) (by rw [e8WeylAngleAct_one, dist_self])
      have hb2 : 0 < bump θ₂ := Finset.prod_pos fun w _ => dist_pos.mpr fun hEq => by
        obtain ⟨k, hk⟩ := (e8ExpCoord_eq_iff _ _).mp hEq
        have he2 := congrArg (fun φ => e8ExpCoord (e8WeylAngleAct w⁻¹ φ)) (funext hk)
        rw [e8ExpCoord_weylAngleAct_periodic, ← e8WeylAngleAct_mul, inv_mul_cancel, e8WeylAngleAct_one] at he2
        exact hnot w⁻¹ ((e8Torus_eq_iff_e8ExpCoord_eq _ _).mpr he2.symm)
      obtain ⟨S, c, happrox, _⟩ := e8_torus_class_function_uniform_approx_by_chars bump hcont hper hinv (half_pos hb2)
      have hp_eq : ∑ lam ∈ S, c lam * e8RealChar lam θ₁ = ∑ lam ∈ S, c lam * e8RealChar lam θ₂ :=
        Finset.sum_congr rfl fun lam _ => by simp only [e8RealChar, hall lam]
      have h1 := happrox θ₁; have h2 := happrox θ₂; rw [hb1, zero_sub, abs_neg] at h1; rw [← hp_eq] at h2
      linarith [(abs_lt.mp h1).1, (abs_lt.mp h1).2, (abs_lt.mp h2).1, (abs_lt.mp h2).2]
  have horb_fund : (∃ w : E8Weyl, e8Torus (e8WeylAngleAct w θ₁) = e8Torus θ₂) ↔
      ∀ i : Fin 8, e8WeylChar (Pi.single i 1) θ₁ = e8WeylChar (Pi.single i 1) θ₂ :=
    ⟨fun h i => horb_all.mp h (Pi.single i 1), fun h => horb_all.mpr (e8_fund_eq_imp_all_chars_eq h)⟩
  have hnorm : (∃ w : E8Weyl, e8Torus (e8WeylAngleAct w θ₁) = e8Torus θ₂) ↔
      ∃ n : CompactE8, (∃ w : E8Weyl, ∀ θ : Fin 8 → ℝ, n * e8Torus θ * n⁻¹ = e8Torus (e8WeylAngleAct w θ)) ∧
        n * e8Torus θ₁ * n⁻¹ = e8Torus θ₂ :=
    ⟨fun ⟨w, hw⟩ => let ⟨n, hn⟩ := compactE8_realizes_all_weyl w; ⟨n, ⟨w, hn⟩, by rw [hn θ₁, hw]⟩,
     fun ⟨_, ⟨w, hn⟩, hc⟩ => ⟨w, by rw [← hn θ₁, hc]⟩⟩
  have hs0 : Pi.single (0 : Fin 8) (1 : ℕ) = ![1, 0, 0, 0, 0, 0, 0, 0] := by decide
  have hs1 : Pi.single (1 : Fin 8) (1 : ℕ) = ![0, 1, 0, 0, 0, 0, 0, 0] := by decide
  have hs2 : Pi.single (2 : Fin 8) (1 : ℕ) = ![0, 0, 1, 0, 0, 0, 0, 0] := by decide
  have hs3 : Pi.single (3 : Fin 8) (1 : ℕ) = ![0, 0, 0, 1, 0, 0, 0, 0] := by decide
  have hs4 : Pi.single (4 : Fin 8) (1 : ℕ) = ![0, 0, 0, 0, 1, 0, 0, 0] := by decide
  have hs5 : Pi.single (5 : Fin 8) (1 : ℕ) = ![0, 0, 0, 0, 0, 1, 0, 0] := by decide
  have hs6 : Pi.single (6 : Fin 8) (1 : ℕ) = ![0, 0, 0, 0, 0, 0, 1, 0] := by decide
  have hs7 : Pi.single (7 : Fin 8) (1 : ℕ) = ![0, 0, 0, 0, 0, 0, 0, 1] := by decide
  refine ⟨hnorm, horb_all, horb_fund, horb_fund.trans ⟨fun h =>
    ⟨by rw [← hs0]; exact h 0, by rw [← hs1]; exact h 1, by rw [← hs2]; exact h 2, by rw [← hs3]; exact h 3,
     by rw [← hs4]; exact h 4, by rw [← hs5]; exact h 5, by rw [← hs6]; exact h 6, by rw [← hs7]; exact h 7⟩,
    fun ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ i => by
      fin_cases i; exacts [
        by change e8WeylChar (Pi.single (0 : Fin 8) 1) _ = e8WeylChar (Pi.single (0 : Fin 8) 1) _; rwa [hs0],
        by change e8WeylChar (Pi.single (1 : Fin 8) 1) _ = e8WeylChar (Pi.single (1 : Fin 8) 1) _; rwa [hs1],
        by change e8WeylChar (Pi.single (2 : Fin 8) 1) _ = e8WeylChar (Pi.single (2 : Fin 8) 1) _; rwa [hs2],
        by change e8WeylChar (Pi.single (3 : Fin 8) 1) _ = e8WeylChar (Pi.single (3 : Fin 8) 1) _; rwa [hs3],
        by change e8WeylChar (Pi.single (4 : Fin 8) 1) _ = e8WeylChar (Pi.single (4 : Fin 8) 1) _; rwa [hs4],
        by change e8WeylChar (Pi.single (5 : Fin 8) 1) _ = e8WeylChar (Pi.single (5 : Fin 8) 1) _; rwa [hs5],
        by change e8WeylChar (Pi.single (6 : Fin 8) 1) _ = e8WeylChar (Pi.single (6 : Fin 8) 1) _; rwa [hs6],
        by change e8WeylChar (Pi.single (7 : Fin 8) 1) _ = e8WeylChar (Pi.single (7 : Fin 8) 1) _; rwa [hs7]]⟩⟩

/-! ### 3. Concrete Non-Trivial Sanity Checks & Master Summary Theorem -/

/-- Concrete sanity checks: regular point with `‖e8WeylDenom‖² > 0`, singular point `0` with
`e8WeylDenom 0 = 0`, pairwise `W(E₈)`-orbit separation of `1` (`χ_{248} = 248`), the `Spin(16)/ℤ₂`
involution (`χ_{248} = -8`), and the `(E₆ × SU(3))/ℤ₃` order-3 element (`χ_{248} = 5`), plus a
concrete non-trivial `W(E₈)`-orbit match. -/
theorem e8_character_density_sanity :
    let θSO16 := e8CartanFromAngle e8SO16Phi
    let θE6SU3 := e8E6SU3Angle 0 (2 * Real.pi / 3) (2 * Real.pi / 3)
    (∃ θ : Fin 8 → ℝ, 0 < ‖e8WeylDenom θ‖ ^ 2) ∧ e8WeylDenom 0 = 0 ∧
    (e8GroupChar248 (e8Torus 0) = 248 ∧ e8GroupChar248 (e8Torus θSO16) = -8 ∧
      e8GroupChar248 (e8Torus θE6SU3) = 5 ∧
      (¬ ∃ w : E8Weyl, e8Torus (e8WeylAngleAct w 0) = e8Torus θSO16) ∧
      (¬ ∃ w : E8Weyl, e8Torus (e8WeylAngleAct w 0) = e8Torus θE6SU3) ∧
      (¬ ∃ w : E8Weyl, e8Torus (e8WeylAngleAct w θSO16) = e8Torus θE6SU3)) ∧
    (∃ w : E8Weyl, e8WeylAngleAct w ![0, 0, 1, 0, 0, 0, 0, 0] = ![1, 0, 1, 0, 0, 0, 0, 0] ∧
      ∀ lam : Fin 8 → ℕ, e8WeylChar lam ![0, 0, 1, 0, 0, 0, 0, 0] = e8WeylChar lam ![1, 0, 1, 0, 0, 0, 0, 0]) := by
  dsimp only
  have hht_le : ∀ α ∈ e8PosRoots, e8Height α ≤ 29 := fun α hα => by
    rw [e8PosRoots, List.mem_toFinset, e8PosRootsList] at hα
    rcases List.mem_append.mp hα with hp | hp0
    · rcases List.mem_append.mp hp with h7 | hp1
      · rw [List.mem_singleton.mp h7]; decide
      · obtain ⟨μ, hμ, rfl⟩ := List.mem_map.mp hp1
        exact (show ∀ y ∈ e7Weights56List, e8Height (e8FromE7Q y 1) ≤ 29 by decide) μ hμ
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hp0
      rw [e7PosRootsList] at ha; rcases List.mem_append.mp ha with h6 | h27
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h6
        exact (show ∀ y ∈ e6PosRootsList, e8Height (e8FromE7Q (e7FromE6Q y 0) 0) ≤ 29 by decide) x hx
      · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h27
        exact (show ∀ y ∈ e6Weights27List, e8Height (e8FromE7Q (e7FromE6Q y 2) 0) ≤ 29 by decide) x hx
  have hreg : ∃ θ : Fin 8 → ℝ, 0 < ‖e8WeylDenom θ‖ ^ 2 := by
    let θ₀ : Fin 8 → ℝ := (Real.pi / 40) • fun k => ((e8Gram *ᵥ e8Rho) k : ℝ)
    refine ⟨θ₀, e8WeylDenom_norm_sq_pos_of_regular fun α hα => ?_⟩
    have hdotG : ∑ i : Fin 8, (α i : ℝ) * ((e8Gram *ᵥ e8Rho) i : ℝ) = (e8Height α : ℝ) := by
      exact_mod_cast (rfl : α ⬝ᵥ (e8Gram *ᵥ e8Rho) = e8Height α)
    have hval : (∑ i : Fin 8, (α i : ℝ) * θ₀ i) / 2 = (((e8Height α : ℝ) / 2) * (Real.pi / 40)) := by
      simp_rw [θ₀, Pi.smul_apply, smul_eq_mul, mul_left_comm _ (Real.pi / 40), ← Finset.mul_sum]; rw [hdotG]; ring
    have hposR : (0 : ℝ) < (e8Height α : ℝ) := by exact_mod_cast e8_posRoots_height_pos α hα
    have hle : (e8Height α : ℝ) ≤ 29 := by exact_mod_cast hht_le α hα
    rw [hval]; exact ne_of_gt (Real.sin_pos_of_pos_of_lt_pi (by positivity) (by nlinarith [Real.pi_pos]))
  have hsing : e8WeylDenom 0 = 0 := by
    rw [e8_weylDenom_eq_trig, Finset.prod_eq_zero (e8Refl_posRoots 0).2.2.1 (by simp)]; simp
  have hg0 : e8GroupChar248 (e8Torus 0) = 248 := by rw [e8Torus_zero]; exact (e8GroupChars_continuous_and_conj 1).2.2.1
  have hgSO : e8GroupChar248 (e8Torus (e8CartanFromAngle e8SO16Phi)) = -8 :=
    Complex.ofReal_injective (by rw [(e8GroupChars_on_torus 1 _).2.1, (e8_to_spin16_char_branching 0).2.2.2.2.2]; norm_num)
  have hgE6 : e8GroupChar248 (e8Torus (e8E6SU3Angle 0 (2 * Real.pi / 3) (2 * Real.pi / 3))) = 5 :=
    Complex.ofReal_injective (by rw [(e8GroupChars_on_torus 1 _).2.1, (e8_to_e6_su3_char_branching 0 0 0).2.2]; norm_num)
  have hsep (a b : Fin 8 → ℝ) (hne : e8GroupChar248 (e8Torus a) ≠ e8GroupChar248 (e8Torus b)) :
      ¬ ∃ w : E8Weyl, e8Torus (e8WeylAngleAct w a) = e8Torus b := fun h => by
    have heq := (e8Torus_orbit_iff_chars_eq a b).2.1.mp h e8AdjFundWt
    rw [← (e8GroupChars_on_torus 1 a).2.1, ← (e8GroupChars_on_torus 1 b).2.1] at heq
    exact hne (Complex.ofReal_injective heq)
  have href : e8WeylAngleAct (e8Refl 0) ![0, 0, 1, 0, 0, 0, 0, 0] = ![1, 0, 1, 0, 0, 0, 0, 0] := by
    rw [e8WeylAngleAct, e8Refl_inv']; funext i; fin_cases i <;>
      simp [e8Refl, e8ReflMat, CompactE8.e8Cartan, Matrix.mulVec, dotProduct, Fin.sum_univ_eight]
  exact ⟨hreg, hsing, ⟨hg0, hgSO, hgE6, hsep _ _ (by rw [hg0, hgSO]; norm_num),
    hsep _ _ (by rw [hg0, hgE6]; norm_num), hsep _ _ (by rw [hgSO, hgE6]; norm_num)⟩,
    e8Refl 0, href, fun lam => by rw [← href, (e8WeylChar_props lam).2.2.2.1]⟩

/-- **Master Summary: All-Weight `E₈` Weyl Character Ring, 120-Root Weyl Denominator Product,
Universal 8D Torus Orthonormality (`|W(E₈)| = 696,729,600`), Steinberg 8-Fundamental Generation,
`Spin(16)/ℤ₂` & `(E₆ × SU(3))/ℤ₃` Branching, Exact 4-Way Orbit Separation on `T⁸ / W(E₈)`, and
Stone–Weierstrass Uniform Density.** -/
theorem compact_e8_character_ring_and_density_master :
    (e8PosRoots.card = 120 ∧ (∀ θ, e8WeylDenom θ = e8WeylDenomProd θ) ∧
      ∀ θ, (∀ α ∈ e8PosRoots, Real.sin ((∑ i : Fin 8, (α i : ℝ) * θ i) / 2) ≠ 0) → 0 < ‖e8WeylDenom θ‖ ^ 2) ∧
    (∀ lam mu : Fin 8 → ℕ,
      ((1 : ℂ) / ((696729600 : ℂ) * (2 * Real.pi : ℂ) ^ 8)) *
        torusIntegral 8 (fun θ => star (e8WeylChar lam θ) * e8WeylChar mu θ * ((‖e8WeylDenom θ‖ ^ 2 : ℝ) : ℂ)) =
        if lam = mu then 1 else 0) ∧
    (∀ lam : Fin 8 → ℕ, ∀ θ : Fin 8 → ℝ, (e8WeylChar lam θ).im = 0) ∧
    (∀ p : E8Alg, (∀ w : E8Weyl, e8AlgAct w p = p) → p ∈ Subring.closure (Set.range e8FundCharPoly)) ∧
    (∀ θ : Fin 8 → ℝ,
      (e8WeylChar ![0, 0, 0, 0, 0, 0, 0, 0] 0 = 1 ∧ e8WeylChar e8AdjFundWt 0 = 248 ∧
        e8WeylChar ![1, 0, 0, 0, 0, 0, 0, 0] 0 = 3875 ∧ e8WeylChar ![0, 0, 0, 0, 0, 0, 0, 2] 0 = 27000 ∧
        e8WeylChar ![0, 0, 0, 0, 0, 0, 1, 0] 0 = 30380 ∧ e8WeylChar ![0, 1, 0, 0, 0, 0, 0, 0] 0 = 147250) ∧
      e8Char248 θ ^ 2 = 1 + e8Char248 θ + e8WeylChar ![1, 0, 0, 0, 0, 0, 0, 0] θ +
        e8WeylChar ![0, 0, 0, 0, 0, 0, 0, 2] θ + e8WeylChar ![0, 0, 0, 0, 0, 0, 1, 0] θ ∧
      (e8GroupExt2Char (e8Torus θ) : ℂ) = e8WeylChar e8AdjFundWt θ + e8WeylChar ![0, 0, 0, 0, 0, 0, 1, 0] θ ∧
      (e8GroupSym2Char (e8Torus θ) : ℂ) = 1 + e8WeylChar ![1, 0, 0, 0, 0, 0, 0, 0] θ + e8WeylChar ![0, 0, 0, 0, 0, 0, 0, 2] θ) ∧
    (∀ φ : Fin 8 → ℝ, e8WeylChar e8AdjFundWt (e8CartanFromAngle φ) = (spin16AdjChar φ : ℂ) + (spin16HalfSpinorChar φ : ℂ)) ∧
    (∀ (φ₆ : Fin 6 → ℝ) (u₁ u₂ : ℝ),
      e8WeylChar e8AdjFundWt (e8E6SU3Angle φ₆ u₁ u₂) =
        e6Char78 φ₆ + su3AdjChar u₁ u₂ + e6Char27 φ₆ * su3FundChar u₁ u₂ + e6Char27Bar φ₆ * star (su3FundChar u₁ u₂)) ∧
    (∀ θ₁ θ₂ : Fin 8 → ℝ,
      (∃ w : E8Weyl, e8Torus (e8WeylAngleAct w θ₁) = e8Torus θ₂) ↔
      ∀ i : Fin 8, e8WeylChar (Pi.single i 1) θ₁ = e8WeylChar (Pi.single i 1) θ₂) ∧
    (∀ (f : (Fin 8 → ℝ) → ℝ), Continuous f →
      (∀ θ (k : Fin 8 → ℤ), f (fun i => θ i + 2 * Real.pi * (k i : ℝ)) = f θ) →
      (∀ w θ, f (e8WeylAngleAct w θ) = f θ) → ∀ {ε : ℝ}, 0 < ε →
      ∃ (S : Finset (Fin 8 → ℕ)) (c : (Fin 8 → ℕ) → ℝ), ∀ θ, |f θ - ∑ lam ∈ S, c lam * e8RealChar lam θ| < ε) :=
  ⟨⟨card_e8PosRoots, e8_weylDenom_eq_prod, fun _ h => e8WeylDenom_norm_sq_pos_of_regular h⟩,
   e8_all_dominant_torus_orthogonality, e8WeylChar_im_eq_zero, fun _ h => e8_weylInv_mem_fund_subring h,
   fun θ => ⟨(e8_char248_sq_and_dims θ).1, (e8_char248_sq_and_dims θ).2,
     (e8GroupChars_on_torus 1 θ).2.2.1, (e8GroupChars_on_torus 1 θ).2.2.2⟩,
   fun φ => (e8_to_spin16_char_branching φ).2.1,
   fun φ₆ u₁ u₂ => (e8_to_e6_su3_char_branching φ₆ u₁ u₂).2.1,
   fun θ₁ θ₂ => (e8Torus_orbit_iff_chars_eq θ₁ θ₂).2.2.1,
   fun f hc hp hi _ hε => let ⟨S, c, h, _⟩ := e8_torus_class_function_uniform_approx_by_chars f hc hp hi hε; ⟨S, c, h⟩⟩

end
end EverythingIsALie.CompactLie.E8Chars
