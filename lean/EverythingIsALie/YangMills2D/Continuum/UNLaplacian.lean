/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Continuum.LieGroupHeatEquation
import EverythingIsALie.YangMills2D.Continuum.AbelianContinuumAndChernClass
import EverythingIsALie.CompactLie.Classical.UNPSUNHaarWeylIntegration

/-!
# All-`N` (`N ≥ 1`) `U(N)` Bi-Invariant Laplacian, Heat Kernel Construction, and Diagonal Projections

Constructs explicit 1-parameter subgroups `uNExp`, directional derivatives `uNLeftDeriv`, the
bi-invariant Casimir–Laplacian `uNGroupLaplacian`, Haar integration by parts and self-adjointness,
the `ℤ_N`-averaged `U(1) × SU(N)` continuum heat kernel `uNHeatKernel N t W` with lift invariance
`uNHeatKernel_u1MulSUN`, continuity, conjugation invariance, and diagonal-projection Cartan
decompositions on `CompactU N`.
-/

namespace EverythingIsALie.YangMills2D.UNHeatEquation
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix Real ENNReal BigOperators
open MeasureTheory Filter _root_.Topology LieAlgebra LieModule
open EverythingIsALie.CompactLie EverythingIsALie.Lie EverythingIsALie.CompactLie.LieGeneralHaar
open EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.SUNRepBridge
open EverythingIsALie.YangMills2D.FierzIdentities
open EverythingIsALie.YangMills2D.CompactGroup EverythingIsALie.YangMills2D.SUN
open EverythingIsALie.YangMills2D.AbelianContinuum
open EverythingIsALie.YangMills2D.LieGroupHeatEquation

noncomputable section
lemma continuous_of_comp_compact_surj {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace X] [T2Space Y] {φ : X → Y} (hφ : Continuous φ) (hsurj : Function.Surjective φ) {f : Y → Z} (hf : Continuous (f ∘ φ)) : Continuous f :=
  (hφ.isClosedMap.isQuotientMap hφ hsurj).continuous_iff.mpr hf

lemma continuous_circle_coe_zpow (k : ℤ) : Continuous fun z : Circle => (z : ℂ) ^ k :=
  (continuous_subtype_val.comp (continuous_zpow (G := Circle) k)).congr fun z => Circle.coe_zpow z k

/-! ### 1. Explicit 1-Parameter Subgroups `uNExp`, Laplacian, and Haar Integration by Parts -/

/-- Explicit 1-parameter subgroup `uNExp N a s = exp(i s T^a) ∈ CompactU N`. -/
def uNExp (N : ℕ) : UNGenIdx N → ℝ → CompactU N
  | Sum.inl r, s => uNSymTorus N (fun i => if i = r then s / Real.sqrt 2 else 0)
  | Sum.inr (Sum.inl pq), s => u1MulSUN N (1, suNIRot pq.1.1 pq.1.2 (ne_of_lt pq.2) (s / 2))
  | Sum.inr (Sum.inr pq), s => u1MulSUN N (1, suNRot pq.1.1 pq.1.2 (ne_of_lt pq.2) (s / 2))

theorem uNExp_zero (N : ℕ) (a : UNGenIdx N) : uNExp N a 0 = 1 := by
  rcases a with r | pq | pq
  · apply Subtype.ext; ext i j; by_cases hij : i = j <;> simp [uNExp, uNSymTorus, hij]
  · simp only [uNExp, zero_div, suNIRot_zero]; exact (u1MulSUN N).map_one
  · simp only [uNExp, zero_div, suNRot_zero]; exact (u1MulSUN N).map_one

theorem uNExp_add (N : ℕ) (a : UNGenIdx N) (s t : ℝ) : uNExp N a (s + t) = uNExp N a s * uNExp N a t := by
  rcases a with r | pq | pq
  · apply Subtype.ext; ext i j
    change (uNSymTorus N _).1 i j = ((uNSymTorus N _).1 * (uNSymTorus N _).1) i j
    simp only [uNSymTorus, Matrix.diagonal_mul_diagonal]
    by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq, ← Complex.exp_add]; split_ifs <;> [ (congr 1; push_cast; ring); simp ]
    · simp [hij]
  · simp only [uNExp, add_div, suNIRot_add, ← map_mul, Prod.mk_mul_mk, one_mul]
  · simp only [uNExp, add_div, suNRot_add, ← map_mul, Prod.mk_mul_mk, one_mul]

theorem uNExp_neg (N : ℕ) (a : UNGenIdx N) (s : ℝ) : uNExp N a (-s) = (uNExp N a s)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← uNExp_add, neg_add_cancel, uNExp_zero])

theorem continuous_uNExp (N : ℕ) (a : UNGenIdx N) : Continuous (uNExp N a) := by
  rcases a with r | pq | pq
  · refine Continuous.subtype_mk (continuous_pi fun i => continuous_pi fun j => ?_) _
    change Continuous fun s : ℝ => (uNSymTorus N (fun k => if k = r then s / Real.sqrt 2 else 0)).1 i j
    simp only [uNSymTorus]; by_cases hij : i = j
    · subst hij; simp only [Matrix.diagonal_apply_eq]; split_ifs <;> continuity
    · simp [hij]; exact continuous_const
  · exact (continuous_u1MulSUN N).comp (continuous_const.prodMk (continuous_suNExp N (Sum.inr (Sum.inl pq))))
  · exact (continuous_u1MulSUN N).comp (continuous_const.prodMk (continuous_suNExp N (Sum.inr (Sum.inr pq))))

theorem hasDerivAt_uNExp_zero (N : ℕ) (a : UNGenIdx N) (r c : Fin N) :
    HasDerivAt (fun s : ℝ => (uNExp N a s).1 r c) ((Complex.I • uNGen N a) r c) 0 := by
  rcases a with k | pq | pq
  · by_cases hrc : r = c
    · subst hrc; simp only [uNExp, uNSymTorus, Matrix.diagonal_apply_eq, uNGen, uNDiagGen, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, and_self]
      by_cases hrk : r = k
      · subst hrk; simp only [↓reduceIte]
        have hfun : (fun s : ℝ => Complex.exp (((s / Real.sqrt 2 : ℝ) : ℂ) * Complex.I)) =
            fun s : ℝ => Complex.exp ((s : ℂ) * (Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ))) := funext fun s => by congr 1; push_cast; ring
        rw [hfun]; simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ))).cexp
      · simp [hrk]; exact hasDerivAt_const (0 : ℝ) (1 : ℂ)
    · simp only [uNExp, uNSymTorus, Matrix.diagonal_apply_ne _ hrc, uNGen, uNDiagGen, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      simp [show ¬(r = k ∧ c = k) from fun ⟨h1, h2⟩ => hrc (h1.trans h2.symm)]; exact hasDerivAt_const (0 : ℝ) (0 : ℂ)
  · simpa [uNExp, u1MulSUN, suNExp, uNGen, suNGen] using hasDerivAt_suNExp_zero N (Sum.inr (Sum.inl pq)) r c
  · simpa [uNExp, u1MulSUN, suNExp, uNGen, suNGen] using hasDerivAt_suNExp_zero N (Sum.inr (Sum.inr pq)) r c

/-- Left-invariant directional derivative and bi-invariant Casimir–Laplacian on `CompactU N`. -/
def uNLeftDeriv (N : ℕ) (a : UNGenIdx N) (f : CompactU N → ℂ) (W : CompactU N) : ℂ :=
  deriv (fun s : ℝ => f (W * uNExp N a s)) 0
def uNGroupLaplacian (N : ℕ) (f : CompactU N → ℂ) (W : CompactU N) : ℂ :=
  ∑ a : UNGenIdx N, uNLeftDeriv N a (uNLeftDeriv N a f) W

theorem integral_uNLeftDeriv_mul {N : ℕ} [NeZero N] (a : UNGenIdx N) {f g f' g' : CompactU N → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hf' : Continuous f') (hg' : Continuous g')
    (hdf : ∀ W s, HasDerivAt (fun t : ℝ => f (W * uNExp N a t)) (f' (W * uNExp N a s)) s)
    (hdg : ∀ W s, HasDerivAt (fun t : ℝ => g (W * uNExp N a t)) (g' (W * uNExp N a s)) s) :
    ∫ W, uNLeftDeriv N a f W * g W ∂(uNHaarMeasure N) = -∫ W, f W * uNLeftDeriv N a g W ∂(uNHaarMeasure N) :=
  integral_leftDeriv_mul_general (uNHaarMeasure N) (uNExp_zero N a) hf hg hf' hg' hdf hdg

theorem integral_uNGroupLaplacian_mul {N : ℕ} [NeZero N] {f g : CompactU N → ℂ} (hf : Continuous f) (hg : Continuous g)
    (f1 f2 g1 g2 : UNGenIdx N → CompactU N → ℂ) (hf1 : ∀ a, Continuous (f1 a)) (hf2 : ∀ a, Continuous (f2 a))
    (hg1 : ∀ a, Continuous (g1 a)) (hg2 : ∀ a, Continuous (g2 a))
    (hdf1 : ∀ a W s, HasDerivAt (fun t => f (W * uNExp N a t)) (f1 a (W * uNExp N a s)) s)
    (hdf2 : ∀ a W s, HasDerivAt (fun t => f1 a (W * uNExp N a t)) (f2 a (W * uNExp N a s)) s)
    (hdg1 : ∀ a W s, HasDerivAt (fun t => g (W * uNExp N a t)) (g1 a (W * uNExp N a s)) s)
    (hdg2 : ∀ a W s, HasDerivAt (fun t => g1 a (W * uNExp N a t)) (g2 a (W * uNExp N a s)) s) :
    ∫ W, uNGroupLaplacian N f W * g W ∂(uNHaarMeasure N) = ∫ W, f W * uNGroupLaplacian N g W ∂(uNHaarMeasure N) :=
  integral_laplacian_mul_general (uNHaarMeasure N) (uNExp N) (uNExp_zero N) hf hg f1 f2 g1 g2 hf1 hf2 hg1 hg2 hdf1 hdf2 hdg1 hdg2

lemma hasDerivAt_shift_of_zero {G : Type*} [Group G] {γ : ℝ → G} (hadd : ∀ s t, γ (s + t) = γ s * γ t)
    {f f' : G → ℂ} (h0 : ∀ W, HasDerivAt (fun t : ℝ => f (W * γ t)) (f' W) 0) (W : G) (s : ℝ) :
    HasDerivAt (fun t : ℝ => f (W * γ t)) (f' (W * γ s)) s := by
  have h1 : HasDerivAt (fun h : ℝ => f (W * γ s * γ h)) (f' (W * γ s)) ((fun t : ℝ => t - s) s) := by
    dsimp only; rw [sub_self]; exact h0 (W * γ s)
  have hsh := (h1.scomp (h := fun t : ℝ => t - s) s ((hasDerivAt_id s).sub_const s)).congr_deriv (one_smul ℝ _)
  exact hsh.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t => by
    change f (W * γ t) = f (W * γ s * γ (t - s)); rw [mul_assoc, ← hadd, add_sub_cancel])

/-! ### 2. `U(1)` Heat Kernel Derivatives and All-`N` `U(N)` Heat Kernel Construction -/

lemma summable_u1_heat_pow (k : ℕ) {t : ℝ} (ht : 0 < t) :
    Summable fun m : ℤ => |(m : ℝ)| ^ k * Real.exp (-t * (m : ℝ) ^ 2 / 2) := by
  have hbase : Summable fun m : ℤ => Real.exp (-(t / 2) * (m : ℝ) ^ 2 / 2) := by
    simpa [u1YM2DSystem, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using u1YM2DSystem.heat_summable (t / 2) (half_pos ht)
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_) (hbase.mul_left (1 + (4 / t) ^ k * (k.factorial : ℝ)))
  by_cases hm0 : m = 0
  · subst hm0; simp only [Int.cast_zero, abs_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, zero_div, Real.exp_zero, mul_one]
    have h0k : (0 : ℝ) ^ k ≤ 1 := by cases k <;> simp
    linarith [show (0 : ℝ) ≤ (4 / t) ^ k * (k.factorial : ℝ) by positivity]
  · have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
    have hsq : |(m : ℝ)| ^ k ≤ ((m : ℝ) ^ 2) ^ k := pow_le_pow_left₀ (abs_nonneg _) (by rw [← sq_abs]; nlinarith) k
    set x : ℝ := (t / 4) * (m : ℝ) ^ 2
    have hxpow : ((m : ℝ) ^ 2) ^ k ≤ (4 / t) ^ k * (k.factorial : ℝ) * Real.exp x := by
      have h1 : x ^ k ≤ (k.factorial : ℝ) * Real.exp x := by
        have := mul_le_mul_of_nonneg_right (Real.pow_div_factorial_le_exp x (by positivity) k) (Nat.cast_nonneg k.factorial)
        rwa [div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)), mul_comm] at this
      have h2 : ((m : ℝ) ^ 2) ^ k = (4 / t) ^ k * x ^ k := by rw [← mul_pow]; congr 1; simp only [x]; field_simp [ht.ne']
      rw [h2, mul_assoc]; exact mul_le_mul_of_nonneg_left h1 (by positivity)
    rw [show Real.exp (-t * (m : ℝ) ^ 2 / 2) = Real.exp (-x) * Real.exp (-(t / 2) * (m : ℝ) ^ 2 / 2) by rw [← Real.exp_add]; congr 1; simp only [x]; ring]
    calc |(m : ℝ)| ^ k * (Real.exp (-x) * Real.exp (-(t / 2) * (m : ℝ) ^ 2 / 2))
        ≤ ((4 / t) ^ k * (k.factorial : ℝ) * Real.exp x) * (Real.exp (-x) * Real.exp (-(t / 2) * (m : ℝ) ^ 2 / 2)) := by gcongr; exact hsq.trans hxpow
      _ = (4 / t) ^ k * (k.factorial : ℝ) * Real.exp (-(t / 2) * (m : ℝ) ^ 2 / 2) := by
          rw [mul_assoc _ (Real.exp x), ← mul_assoc (Real.exp x), ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ (1 + (4 / t) ^ k * (k.factorial : ℝ)) * Real.exp (-(t / 2) * (m : ℝ) ^ 2 / 2) := by gcongr; linarith

lemma hasDerivAt_u1_heatKernel_time {t : ℝ} (ht : 0 < t) (z : Circle) :
    HasDerivAt (fun s : ℝ => heatKernelG u1YM2DSystem s z)
      (∑' m : ℤ, -(((m : ℝ) ^ 2 / 2 : ℝ) : ℂ) * (Real.exp (-t * (m : ℝ) ^ 2 / 2) : ℂ) * (z : ℂ) ^ m) t := by
  let a := t / 2; have ha : 0 < a := half_pos ht
  let g : ℤ → ℝ → ℂ := fun m s => (u1YM2DSystem.dim m : ℂ) * (Real.exp (-s * u1YM2DSystem.casimir m) : ℂ) * u1YM2DSystem.char m z
  let g' : ℤ → ℝ → ℂ := fun m s => -(((m : ℝ) ^ 2 / 2 : ℝ) : ℂ) * (Real.exp (-s * (m : ℝ) ^ 2 / 2) : ℂ) * (z : ℂ) ^ m
  exact hasDerivAt_tsum_of_isPreconnected (g := g) (g' := g')
    (u := fun m : ℤ => (1 / 2 : ℝ) * (|(m : ℝ)| ^ 2 * Real.exp (-a * (m : ℝ) ^ 2 / 2)))
    ((summable_u1_heat_pow 2 ha).mul_left (1 / 2)) isOpen_Ioi isPreconnected_Ioi
    (fun m s _ => by
      have hg_eq : g m = fun r : ℝ => (1 : ℂ) * (Real.exp (-r * ((m : ℝ) ^ 2 / 2)) : ℂ) * (z : ℂ) ^ m := funext fun r => by
        simp [g, u1YM2DSystem]
      rw [hg_eq]
      have hlin : HasDerivAt (fun r : ℝ => -r * ((m : ℝ) ^ 2 / 2)) (-((m : ℝ) ^ 2 / 2)) s := by simpa using (hasDerivAt_id s).neg.mul_const ((m : ℝ) ^ 2 / 2)
      exact (((hlin.exp.ofReal_comp).const_mul (1 : ℂ)).mul_const ((z : ℂ) ^ m)).congr_deriv (by
        dsimp only [g']; rw [show -s * ((m : ℝ) ^ 2 / 2) = -s * (m : ℝ) ^ 2 / 2 by ring]; push_cast; ring))
    (fun m s hs => by
      dsimp only [g']; rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real, norm_zpow, Circle.norm_coe, one_zpow, mul_one,
        Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (Real.exp_pos _).le, sq_abs]
      have hexp : Real.exp (-s * (m : ℝ) ^ 2 / 2) ≤ Real.exp (-a * (m : ℝ) ^ 2 / 2) := Real.exp_le_exp.mpr (by nlinarith [show a < s from hs, sq_nonneg (m : ℝ)])
      calc (m : ℝ) ^ 2 / 2 * Real.exp (-s * (m : ℝ) ^ 2 / 2) ≤ (m : ℝ) ^ 2 / 2 * Real.exp (-a * (m : ℝ) ^ 2 / 2) := by gcongr
        _ = 1 / 2 * ((m : ℝ) ^ 2 * Real.exp (-a * (m : ℝ) ^ 2 / 2)) := by ring)
    (Set.mem_Ioi.mpr (half_lt_self ht)) (hasSum_heatKernelG u1YM2DSystem ht z).summable (Set.mem_Ioi.mpr (half_lt_self ht))

lemma hasDerivAt_u1_heatKernel_rot {t : ℝ} (ht : 0 < t) (c : ℝ) (z : Circle) (s : ℝ) :
    HasDerivAt (fun r : ℝ => heatKernelG u1YM2DSystem t (z * Circle.exp (c * r)))
      (∑' m : ℤ, ((m : ℂ) * Complex.I * (c : ℂ)) * (Real.exp (-t * (m : ℝ) ^ 2 / 2) : ℂ) * ((z * Circle.exp (c * s) : Circle) : ℂ) ^ m) s := by
  let g : ℤ → ℝ → ℂ := fun m x => (u1YM2DSystem.dim m : ℂ) * (Real.exp (-t * u1YM2DSystem.casimir m) : ℂ) * u1YM2DSystem.char m (z * Circle.exp (c * x))
  let g' : ℤ → ℝ → ℂ := fun m x => ((m : ℂ) * Complex.I * (c : ℂ)) * (Real.exp (-t * (m : ℝ) ^ 2 / 2) : ℂ) * ((z * Circle.exp (c * x) : Circle) : ℂ) ^ m
  refine hasDerivAt_tsum (g := g) (g' := g') ((summable_u1_heat_pow 1 ht).mul_left |c|) (fun m r => ?_) (fun m r => ?_)
    (y₀ := (0 : ℝ)) (hasSum_heatKernelG u1YM2DSystem ht (z * Circle.exp (c * 0))).summable s
  · have hfun : g m = fun (x : ℝ) => ((Real.exp (-t * (m : ℝ) ^ 2 / 2) : ℂ) * (z : ℂ) ^ m) * Complex.exp ((x : ℂ) * ((m : ℂ) * Complex.I * (c : ℂ))) := funext fun x => by
      dsimp only [g, u1YM2DSystem]; rw [Nat.cast_one, one_mul, Circle.coe_mul, mul_zpow, Circle.coe_exp, ← Complex.exp_int_mul,
        show -t * ((m : ℝ) ^ 2 / 2) = -t * (m : ℝ) ^ 2 / 2 by ring, mul_assoc,
        show (m : ℂ) * (((c * x : ℝ) : ℂ) * Complex.I) = (x : ℂ) * ((m : ℂ) * Complex.I * (c : ℂ)) by push_cast; ring]
    rw [hfun]
    refine ((((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const ((m : ℂ) * Complex.I * (c : ℂ))).cexp).const_mul _).congr_deriv ?_
    dsimp only [g']; rw [Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul, Circle.coe_mul, mul_zpow, Circle.coe_exp, ← Complex.exp_int_mul,
      show (r : ℂ) * ((m : ℂ) * Complex.I * (c : ℂ)) = (m : ℂ) * (((c * r : ℝ) : ℂ) * Complex.I) by push_cast; ring]; ring
  · dsimp only [g']
    rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_I, mul_one,
      Complex.norm_real, Complex.norm_real, norm_zpow, Circle.norm_coe, one_zpow, mul_one,
      Real.norm_eq_abs, Real.norm_of_nonneg (Real.exp_pos _).le, pow_one]; exact le_of_eq (by ring)

lemma hasDerivAt_u1_heatKernel_rot2 {t : ℝ} (ht : 0 < t) (c : ℝ) (z : Circle) (s : ℝ) :
    HasDerivAt (fun r : ℝ => ∑' m : ℤ, ((m : ℂ) * Complex.I * (c : ℂ)) * (Real.exp (-t * (m : ℝ) ^ 2 / 2) : ℂ) * ((z * Circle.exp (c * r) : Circle) : ℂ) ^ m)
      (∑' m : ℤ, (-((m : ℂ) ^ 2 * (c : ℂ) ^ 2)) * (Real.exp (-t * (m : ℝ) ^ 2 / 2) : ℂ) * ((z * Circle.exp (c * s) : Circle) : ℂ) ^ m) s := by
  let g : ℤ → ℝ → ℂ := fun m x => ((m : ℂ) * Complex.I * (c : ℂ)) * (Real.exp (-t * (m : ℝ) ^ 2 / 2) : ℂ) * ((z * Circle.exp (c * x) : Circle) : ℂ) ^ m
  let g' : ℤ → ℝ → ℂ := fun m x => (-((m : ℂ) ^ 2 * (c : ℂ) ^ 2)) * (Real.exp (-t * (m : ℝ) ^ 2 / 2) : ℂ) * ((z * Circle.exp (c * x) : Circle) : ℂ) ^ m
  have hs0 : Summable fun m : ℤ => g m 0 := Summable.of_norm_bounded ((summable_u1_heat_pow 1 ht).mul_left |c|) fun m => by
    dsimp only [g]; rw [norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_intCast, Complex.norm_I, mul_one,
      Complex.norm_real, Complex.norm_real, norm_zpow, Circle.norm_coe, one_zpow, mul_one, Real.norm_eq_abs,
      Real.norm_of_nonneg (Real.exp_pos _).le, pow_one]; exact le_of_eq (by ring)
  refine hasDerivAt_tsum (g := g) (g' := g') ((summable_u1_heat_pow 2 ht).mul_left (c ^ 2)) (fun m r => ?_) (fun m r => ?_) (y₀ := (0 : ℝ)) hs0 s
  · have hfun : g m = fun (x : ℝ) => (((m : ℂ) * Complex.I * (c : ℂ)) * (Real.exp (-t * (m : ℝ) ^ 2 / 2) : ℂ) * (z : ℂ) ^ m) * Complex.exp ((x : ℂ) * ((m : ℂ) * Complex.I * (c : ℂ))) := funext fun x => by
      dsimp only [g]; rw [Circle.coe_mul, mul_zpow, Circle.coe_exp, ← Complex.exp_int_mul,
        show (x : ℂ) * ((m : ℂ) * Complex.I * (c : ℂ)) = (m : ℂ) * (((c * x : ℝ) : ℂ) * Complex.I) by push_cast; ring]; ring
    rw [hfun]
    refine ((((Complex.ofRealCLM.hasDerivAt (x := r)).mul_const ((m : ℂ) * Complex.I * (c : ℂ))).cexp).const_mul _).congr_deriv ?_
    dsimp only [g']; rw [Complex.ofRealCLM_apply, Complex.ofRealCLM_apply, Complex.ofReal_one, one_mul, Circle.coe_mul, mul_zpow, Circle.coe_exp, ← Complex.exp_int_mul,
      show (r : ℂ) * ((m : ℂ) * Complex.I * (c : ℂ)) = (m : ℂ) * (((c * r : ℝ) : ℂ) * Complex.I) by push_cast; ring]
    linear_combination (m : ℂ) ^ 2 * (c : ℂ) ^ 2 * (Real.exp (-t * (m : ℝ) ^ 2 / 2) : ℂ) * (z : ℂ) ^ m * Complex.exp ((m : ℂ) * (((c * r : ℝ) : ℂ) * Complex.I)) * Complex.I_sq
  · dsimp only [g']
    rw [norm_mul, norm_mul, norm_neg, norm_mul, norm_pow, norm_pow, Complex.norm_intCast, Complex.norm_real,
      Complex.norm_real, norm_zpow, Circle.norm_coe, one_zpow, mul_one, Real.norm_eq_abs, sq_abs,
      Real.norm_of_nonneg (Real.exp_pos _).le, sq_abs]; exact le_of_eq (by ring)

lemma u1Entry_mem_circle (W : CompactU 1) : W.1 0 0 ∈ Metric.sphere (0 : ℂ) 1 := by
  have hu := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp W.2) 0) 0
  simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.star_apply, Matrix.one_apply_eq, Complex.star_def, Complex.mul_conj'] at hu
  have hsq : ‖W.1 0 0‖ ^ 2 = 1 := by exact_mod_cast congrArg Complex.re hu
  rw [mem_sphere_zero_iff_norm]; nlinarith [norm_nonneg (W.1 0 0)]

/-- All-`N` (`N ≥ 1`) continuum heat kernel on `CompactU N`. -/
def uNHeatKernel (N : ℕ) (t : ℝ) (W : CompactU N) : ℂ :=
  if hN : 2 ≤ N then
    let p := (u1MulSUN_surjective (by omega : 1 ≤ N) W).choose
    ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ r : Fin N,
      heatKernelG u1YM2DSystem (t / (N : ℝ)) (p.1 * Circle.exp (2 * Real.pi * (r.1 : ℝ) / (N : ℝ))) *
      heatKernelG (suNYM2DSystem N hN) t (((suNCenterZeta N)⁻¹) ^ r.1 * p.2)
  else if h1 : N = 1 then
    heatKernelG u1YM2DSystem t ⟨(h1 ▸ W).1 0 0, u1Entry_mem_circle (h1 ▸ W)⟩
  else 1

private lemma circle_exp_root_eq_suNZeta (N : ℕ) (r : ℕ) :
    (Circle.exp (2 * Real.pi * (r : ℝ) / (N : ℝ)) : ℂ) = (suNZeta N) ^ r := by
  rw [Circle.coe_exp, suNZeta, ← Complex.exp_nat_mul]; congr 1; push_cast; ring

theorem uNHeatKernel_u1MulSUN {N : ℕ} (hN : 2 ≤ N) (t : ℝ) (z : Circle) (U : CompactSU N) :
    uNHeatKernel N t (u1MulSUN N (z, U)) =
      ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ r : Fin N,
        heatKernelG u1YM2DSystem (t / (N : ℝ)) (z * Circle.exp (2 * Real.pi * (r.1 : ℝ) / (N : ℝ))) *
        heatKernelG (suNYM2DSystem N hN) t (((suNCenterZeta N)⁻¹) ^ r.1 * U) := by
  unfold uNHeatKernel; rw [dif_pos hN]
  set p := (u1MulSUN_surjective (by omega : 1 ≤ N) (u1MulSUN N (z, U))).choose
  have hmat : (p.1 : ℂ) • p.2.1 = (z : ℂ) • U.1 :=
    congrArg Subtype.val (u1MulSUN_surjective (by omega : 1 ≤ N) (u1MulSUN N (z, U))).choose_spec
  let ζ : Circle := z⁻¹ * p.1
  have hζN : (ζ : ℂ) ^ N = 1 := by
    have hp2 : p.2.1 = ((ζ⁻¹ : Circle) : ℂ) • U.1 := by
      have hm := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => (p.1 : ℂ)⁻¹ • M) hmat
      rw [smul_smul, inv_mul_cancel₀ (Circle.coe_ne_zero p.1), one_smul, smul_smul] at hm
      simpa [ζ, mul_comm] using hm
    have hd : p.2.1.det = 1 := p.2.2.2; have hUd : U.1.det = 1 := U.2.2
    rw [hp2, Matrix.det_smul, Fintype.card_fin, hUd, mul_one, Circle.coe_inv, inv_pow] at hd
    exact inv_eq_one.mp hd
  have hζ_root : ∃ k : Fin N, ζ = Circle.exp (2 * Real.pi * (k.1 : ℝ) / (N : ℝ)) := by
    obtain ⟨φ, hφ⟩ := Circle.exp_surjective ζ
    have hexp1 : Complex.exp (((N : ℝ) * φ : ℝ) * Complex.I) = 1 := by
      have h1 := hζN; rw [← hφ, Circle.coe_exp, ← Complex.exp_nat_mul] at h1; simpa [mul_assoc] using h1
    obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp hexp1
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    have hφ_eq : φ = 2 * Real.pi * (m : ℝ) / (N : ℝ) := by
      have him := congrArg Complex.im hm
      simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
        mul_one, mul_zero, add_zero, zero_mul, Complex.intCast_re, Complex.intCast_im,
        Complex.re_ofNat, Complex.im_ofNat] at him
      field_simp [hN0]; linarith
    let k : Fin N := ⟨(m % (N : ℤ)).toNat, by
      have hpos : (0 : ℤ) < (N : ℤ) := by omega
      have h1 := Int.emod_nonneg m hpos.ne'
      have h2 := Int.emod_lt_of_pos m hpos
      exact_mod_cast (Int.toNat_lt h1).mpr h2⟩
    refine ⟨k, Subtype.ext ?_⟩
    rw [← hφ, Circle.coe_exp, Circle.coe_exp, hφ_eq]
    have hdiv : (m : ℝ) = (N : ℝ) * ((m / (N : ℤ) : ℤ) : ℝ) + (k.1 : ℝ) := by
      have hq := Int.mul_ediv_add_emod m (N : ℤ)
      have hk : ((k.1 : ℕ) : ℤ) = m % (N : ℤ) := Int.toNat_of_nonneg (Int.emod_nonneg m (by omega))
      exact_mod_cast (by linarith : m = (N : ℤ) * (m / (N : ℤ)) + ((k.1 : ℕ) : ℤ))
    have hN0C : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : ((2 * Real.pi * (m : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * (k.1 : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I + ((m / (N : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast [hdiv]; field_simp [hN0C]; ring
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  obtain ⟨k, hk⟩ := hζ_root
  have hp1 : p.1 = z * Circle.exp (2 * Real.pi * (k.1 : ℝ) / (N : ℝ)) := by rw [← hk]; simp [ζ]
  have hp2 : p.2 = ((suNCenterZeta N)⁻¹) ^ k.1 * U := by
    apply Subtype.ext
    have h1 := congrArg (fun M : Matrix (Fin N) (Fin N) ℂ => (p.1 : ℂ)⁻¹ • M) hmat
    rw [smul_smul, inv_mul_cancel₀ (Circle.coe_ne_zero p.1), one_smul, smul_smul] at h1
    change p.2.1 = (((suNCenterZeta N)⁻¹) ^ k.1).1 * U.1
    rw [h1, hp1, Circle.coe_mul, mul_inv, mul_comm (z : ℂ)⁻¹, mul_assoc, inv_mul_cancel₀ (Circle.coe_ne_zero z),
      mul_one, circle_exp_root_eq_suNZeta, ← inv_pow]
    have hinv : ((suNCenterZeta N)⁻¹).1 = (suNZeta N)⁻¹ • (1 : Matrix (Fin N) (Fin N) ℂ) := by
      have hmul : ((suNCenterZeta N)⁻¹).1 * (suNCenterZeta N).1 = 1 := congrArg Subtype.val (inv_mul_cancel (suNCenterZeta N))
      rw [suNCenterZeta_val (by omega), Matrix.mul_smul, Matrix.mul_one] at hmul
      have hsm := congrArg ((suNZeta N)⁻¹ • ·) hmul
      rw [smul_smul, inv_mul_cancel₀ (by simp [suNZeta, Complex.exp_ne_zero]), one_smul] at hsm; exact hsm
    have hpow : ∀ n : ℕ, (((suNCenterZeta N)⁻¹) ^ n).1 = (suNZeta N)⁻¹ ^ n • (1 : Matrix (Fin N) (Fin N) ℂ) := fun n => by
      induction n with | zero => simp | succ n ih =>
        change (((suNCenterZeta N)⁻¹) ^ n).1 * ((suNCenterZeta N)⁻¹).1 = _
        rw [ih, hinv, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, pow_succ]
    rw [hpow k.1, Matrix.smul_mul, Matrix.one_mul]
  let e : Fin N ≃ Fin N :=
    { toFun := fun r => ⟨(r.1 + k.1) % N, Nat.mod_lt _ (by omega)⟩
      invFun := fun s => ⟨(s.1 + N - k.1) % N, Nat.mod_lt _ (by omega)⟩
      left_inv := fun r => Fin.ext (by
        have hr := r.isLt; have hklt := k.isLt
        change ((r.1 + k.1) % N + N - k.1) % N = r.1
        by_cases h : r.1 + k.1 < N
        · have h1 : (r.1 + k.1) % N = r.1 + k.1 := Nat.mod_eq_of_lt h
          rw [h1, show r.1 + k.1 + N - k.1 = r.1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hr]
        · have h1 : (r.1 + k.1) % N = r.1 + k.1 - N := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [h1, show r.1 + k.1 - N + N - k.1 = r.1 by omega, Nat.mod_eq_of_lt hr])
      right_inv := fun s => Fin.ext (by
        have hs := s.isLt; have hklt := k.isLt
        change ((s.1 + N - k.1) % N + k.1) % N = s.1
        by_cases hsk : k.1 ≤ s.1
        · have h1 : (s.1 + N - k.1) % N = s.1 - k.1 := by
            rw [show s.1 + N - k.1 = (s.1 - k.1) + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          rw [h1, show s.1 - k.1 + k.1 = s.1 by omega, Nat.mod_eq_of_lt hs]
        · have h1 : (s.1 + N - k.1) % N = s.1 + N - k.1 := Nat.mod_eq_of_lt (by omega)
          rw [h1, show s.1 + N - k.1 + k.1 = s.1 + N by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hs]) }
  refine congrArg (((1 / (N : ℝ) : ℝ) : ℂ) * ·) (Fintype.sum_equiv e _ _ fun r => ?_)
  refine congrArg₂ (· * ·) (congrArg (heatKernelG u1YM2DSystem (t / (N : ℝ))) ?_) (congrArg (heatKernelG (suNYM2DSystem N hN) t) ?_)
  · rw [hp1, mul_assoc, ← Circle.exp_add]; congr 1; apply Subtype.ext; rw [Circle.coe_exp, Circle.coe_exp]
    have hN0C : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hqC : (r.1 : ℂ) + (k.1 : ℂ) = (N : ℂ) * (((r.1 + k.1) / N : ℕ) : ℂ) + (((r.1 + k.1) % N : ℕ) : ℂ) := by
      exact_mod_cast (Nat.div_add_mod (r.1 + k.1) N).symm
    have harg : ((2 * Real.pi * (k.1 : ℝ) / (N : ℝ) + 2 * Real.pi * (r.1 : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I =
        ((2 * Real.pi * (((r.1 + k.1) % N : ℕ) : ℝ) / (N : ℝ) : ℝ) : ℂ) * Complex.I + ((((r.1 + k.1) / N : ℕ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_ofNat, Int.cast_natCast]
      field_simp [hN0C]; rw [add_comm]; exact hqC.trans (add_comm _ _)
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]; rfl
  · rw [hp2, ← mul_assoc, ← pow_add]
    have hpowN : ((suNCenterZeta N)⁻¹) ^ N = 1 := by rw [inv_pow, suNCenterZeta_pow (by omega), inv_one]
    conv_lhs => rw [← Nat.div_add_mod (r.1 + k.1) N, pow_add, pow_mul, hpowN, one_pow, one_mul]
    rfl

theorem continuous_uNHeatKernel {N : ℕ} (hN : 1 ≤ N) {t : ℝ} (ht : 0 < t) : Continuous (uNHeatKernel N t) := by
  by_cases h2 : 2 ≤ N
  · refine continuous_of_comp_compact_surj (continuous_u1MulSUN N) (u1MulSUN_surjective hN) ?_
    rw [show uNHeatKernel N t ∘ u1MulSUN N = fun p : Circle × CompactSU N =>
        ((1 / (N : ℝ) : ℝ) : ℂ) * ∑ r : Fin N,
          heatKernelG u1YM2DSystem (t / (N : ℝ)) (p.1 * Circle.exp (2 * Real.pi * (r.1 : ℝ) / (N : ℝ))) *
          heatKernelG (suNYM2DSystem N h2) t (((suNCenterZeta N)⁻¹) ^ r.1 * p.2) from funext fun p => uNHeatKernel_u1MulSUN h2 t p.1 p.2]
    exact continuous_const.mul (continuous_finsetSum _ fun _ _ =>
      ((continuous_heatKernelG u1YM2DSystem (div_pos ht (by positivity))).comp (continuous_fst.mul continuous_const)).mul
      ((continuous_heatKernelG (suNYM2DSystem N h2) ht).comp (continuous_const.mul continuous_snd)))
  · have h1 : N = 1 := by omega
    subst h1; unfold uNHeatKernel; simp only [show ¬(2 ≤ 1) by omega, ↓reduceDIte]
    have hval : Continuous fun W : CompactU 1 => W.1 := continuous_subtype_val
    exact (continuous_heatKernelG u1YM2DSystem ht).comp
      (Continuous.subtype_mk ((continuous_apply (0 : Fin 1)).comp ((continuous_apply (0 : Fin 1)).comp hval)) _)

theorem uNHeatKernel_conj {N : ℕ} (hN : 1 ≤ N) (t : ℝ) (V W : CompactU N) : uNHeatKernel N t (V * W * V⁻¹) = uNHeatKernel N t W := by
  by_cases h2 : 2 ≤ N
  · obtain ⟨⟨z₁, U₁⟩, rfl⟩ := u1MulSUN_surjective hN V; obtain ⟨⟨z₂, U₂⟩, rfl⟩ := u1MulSUN_surjective hN W
    rw [← map_inv, ← map_mul, ← map_mul]
    change uNHeatKernel N t (u1MulSUN N (z₁ * z₂ * z₁⁻¹, U₁ * U₂ * U₁⁻¹)) = _
    rw [mul_right_comm, mul_inv_cancel, one_mul, uNHeatKernel_u1MulSUN h2, uNHeatKernel_u1MulSUN h2]
    refine congrArg (((1 / (N : ℝ) : ℝ) : ℂ) * ·) (Finset.sum_congr rfl fun r _ => congrArg (heatKernelG u1YM2DSystem _ _ * ·) ?_)
    have hc : (suNCenterZeta N)⁻¹ * U₁ = U₁ * (suNCenterZeta N)⁻¹ := by
      simpa [mul_assoc] using (congrArg (fun x => (suNCenterZeta N)⁻¹ * x * (suNCenterZeta N)⁻¹) (suNCenterZeta_center hN U₁)).symm
    have hcp : ∀ n : ℕ, ((suNCenterZeta N)⁻¹) ^ n * U₁ = U₁ * ((suNCenterZeta N)⁻¹) ^ n := fun n => by
      induction n with | zero => simp | succ n ih => rw [pow_succ', mul_assoc, ih, ← mul_assoc, hc, mul_assoc]
    rw [show ((suNCenterZeta N)⁻¹) ^ r.1 * (U₁ * U₂ * U₁⁻¹) = U₁ * (((suNCenterZeta N)⁻¹) ^ r.1 * U₂) * U₁⁻¹ by
      rw [← mul_assoc, ← mul_assoc, hcp r.1]; group, heatKernelG_conj]
  · have h1 : N = 1 := by omega
    subst h1; congr 1; apply Subtype.ext; ext i j; fin_cases i; fin_cases j
    change (V.1 * W.1 * V.1ᴴ) 0 0 = W.1 0 0
    have hV := congrFun (congrFun (Matrix.mem_unitaryGroup_iff.mp V.2) 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.conjTranspose_apply, Matrix.star_apply, Matrix.one_apply_eq] at hV ⊢
    calc V.1 0 0 * W.1 0 0 * star (V.1 0 0) = (V.1 0 0 * star (V.1 0 0)) * W.1 0 0 := by ring
      _ = W.1 0 0 := by rw [hV, one_mul]

/-! ### 3. Diagonal Projection, Smooth Directional Derivatives, and Exact All-`N` `U(N)` Heat Equation PDE -/

def suNDiagProjExp {N : ℕ} (r : Fin N) (s : ℝ) : CompactSU N :=
  suNTorus N (fun k => s * (if (⟨k.1, by omega⟩ : Fin N) = r then (1 / Real.sqrt 2 : ℝ) else 0) - s / ((N : ℝ) * Real.sqrt 2))

private lemma suNAngle_diagProj {N : ℕ} (hN : 2 ≤ N) (r : Fin N) (s : ℝ) (i : Fin N) :
    suNAngle N (fun k : Fin (N - 1) => s * (if (⟨k.1, by omega⟩ : Fin N) = r then (1 / Real.sqrt 2 : ℝ) else 0) - s / ((N : ℝ) * Real.sqrt 2)) i =
      s * ((if i = r then (1 / Real.sqrt 2 : ℝ) else 0) - 1 / ((N : ℝ) * Real.sqrt 2)) := by
  by_cases hi : i.1 < N - 1
  · rw [suNAngle, dif_pos hi]; dsimp only
    have hfin : (⟨i.1, by omega⟩ : Fin N) = i := Fin.ext rfl
    rw [hfin]; ring
  · rw [suNAngle, dif_neg hi]
    have hi_lt := i.isLt
    have hiL : i = ⟨N - 1, by omega⟩ := Fin.ext (by change i.1 = N - 1; omega)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    have hsum_ite : (∑ k : Fin (N - 1), if (⟨k.1, by omega⟩ : Fin N) = r then (1 / Real.sqrt 2 : ℝ) else 0) =
        if r.1 < N - 1 then (1 / Real.sqrt 2 : ℝ) else 0 := by
      by_cases hr : r.1 < N - 1
      · rw [if_pos hr]
        refine (Finset.sum_eq_single (s := Finset.univ)
          (f := fun k : Fin (N - 1) => if (⟨k.1, by omega⟩ : Fin N) = r then (1 / Real.sqrt 2 : ℝ) else 0)
          (⟨r.1, hr⟩ : Fin (N - 1))
          (fun k _ hk => by rw [if_neg (fun he : (⟨k.1, by omega⟩ : Fin N) = r => hk (Fin.ext (congrArg Fin.val he : k.1 = r.1)))])
          (fun h => absurd (Finset.mem_univ _) h)).trans (if_pos (Fin.ext rfl))
      · rw [if_neg hr]; exact Finset.sum_eq_zero fun k _ => if_neg fun he => hr (by have := k.isLt; rw [← congrArg Fin.val he]; exact this)
    rw [hsum_ite, hiL, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    have hN0 : (N : ℝ) ≠ 0 := by positivity
    have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
    by_cases hr : r.1 < N - 1
    · rw [if_pos hr, if_neg (fun he => by have := congrArg Fin.val he; dsimp at this; omega)]; field_simp [hN0, hsq]; ring
    · rw [if_neg hr, if_pos (Fin.ext (by have := r.isLt; omega) : (⟨N - 1, by omega⟩ : Fin N) = r)]; field_simp [hN0, hsq]; ring

lemma uNExp_diag_eq_u1MulSUN {N : ℕ} (hN : 2 ≤ N) (r : Fin N) (s : ℝ) :
    uNExp N (Sum.inl r) s = u1MulSUN N (Circle.exp (s / ((N : ℝ) * Real.sqrt 2)), suNDiagProjExp r s) := by
  apply Subtype.ext; ext i j
  change (uNSymTorus N _).1 i j = ((Circle.exp _ : ℂ) • (suNDiagProjExp r s).1) i j
  by_cases hij : i = j
  · subst hij; simp only [uNSymTorus, suNDiagProjExp, suNTorus, Matrix.smul_apply, Matrix.diagonal_apply_eq,
      suNTorusDiag_eq, Circle.coe_exp, smul_eq_mul, ← Complex.exp_add, suNAngle_diagProj hN r s i]
    congr 1; split_ifs <;> (push_cast; ring)
  · simp [uNSymTorus, suNDiagProjExp, suNTorus, hij]

def diagProjSL {N : ℕ} (hN : 1 ≤ N) (r : Fin N) : SL N :=
  ⟨Complex.I • (uNDiagGen r - (((1 / ((N : ℝ) * Real.sqrt 2) : ℝ) : ℂ) • (1 : Matrix (Fin N) (Fin N) ℂ))),
    LinearMap.mem_ker.mpr <| by
      change (Complex.I • (uNDiagGen r - _)).trace = 0
      rw [Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]
      have htr : (uNDiagGen r).trace = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
        simp only [uNDiagGen, Matrix.trace, Matrix.diag, Matrix.of_apply, and_self, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [htr, smul_eq_mul, smul_eq_mul]; have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega); push_cast; field_simp [hN0]; ring⟩

lemma hasDerivAt_suNDiagProjExp_zero {N : ℕ} (hN : 2 ≤ N) (r : Fin N) (i j : Fin N) :
    HasDerivAt (fun s : ℝ => (suNDiagProjExp r s).1 i j) ((diagProjSL (by omega : 1 ≤ N) r).1 i j) 0 := by
  by_cases hij : i = j
  · subst hij
    have hfun : (fun s : ℝ => (suNDiagProjExp r s).1 i i) = fun s : ℝ => Complex.exp ((s : ℂ) * ((diagProjSL (by omega) r).1 i i)) := funext fun s => by
      simp only [suNDiagProjExp, suNTorus, Matrix.diagonal_apply_eq, suNTorusDiag_eq, suNAngle_diagProj hN r s i,
        diagProjSL, uNDiagGen, Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply_eq, smul_eq_mul, and_self]
      congr 1; split_ifs <;> (push_cast; ring)
    rw [hfun]; simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const _).cexp
  · simp only [suNDiagProjExp, suNTorus, Matrix.diagonal_apply_ne _ hij, diagProjSL, uNDiagGen,
      Matrix.smul_apply, Matrix.sub_apply, Matrix.of_apply, Matrix.one_apply_ne hij, smul_eq_mul, mul_zero, sub_zero]
    simp [show ¬(i = r ∧ j = r) from fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)]; exact hasDerivAt_const (0 : ℝ) (0 : ℂ)

lemma diagProjSL_eq_sum_cartan {N : ℕ} (hN : 2 ≤ N) (r : Fin N) :
    diagProjSL (by omega : 1 ≤ N) r =
      ∑ m : Fin (N - 1), (Real.sqrt 2 * (suNCartanGen m r r).re : ℂ) • (Complex.I • suNGenSL N (Sum.inl m)) := by
  rw [slN_eq_sum_suNGen (by omega : 1 ≤ N) (diagProjSL (by omega) r), Fintype.sum_sum_type, Fintype.sum_sum_type]
  have hoff (c : ℂ) (pq : OffDiagPair N) : ((diagProjSL (by omega : 1 ≤ N) r).1 * offDiagGen c pq).trace = 0 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hij : i = j
    · subst hij; have hne := ne_of_lt pq.2
      simp [offDiagGen, show ¬(i = pq.1.1 ∧ i = pq.1.2) from fun ⟨a, b⟩ => hne (a.symm.trans b),
        show ¬(i = pq.1.2 ∧ i = pq.1.1) from fun ⟨a, b⟩ => hne (b.symm.trans a)]
    · simp [diagProjSL, uNDiagGen, show ¬(i = r ∧ j = r) from fun ⟨h1, h2⟩ => hij (h1.trans h2.symm), hij]
  have hs1 : ∑ pq : OffDiagPair N, (2 * ((diagProjSL (by omega : 1 ≤ N) r).1 * suNGen N (Sum.inr (Sum.inl pq))).trace) • suNGenSL N (Sum.inr (Sum.inl pq)) = 0 :=
    Finset.sum_eq_zero fun pq _ => by simp only [suNGen, offDiagSymGen, hoff, mul_zero, zero_smul]
  have hs2 : ∑ pq : OffDiagPair N, (2 * ((diagProjSL (by omega : 1 ≤ N) r).1 * suNGen N (Sum.inr (Sum.inr pq))).trace) • suNGenSL N (Sum.inr (Sum.inr pq)) = 0 :=
    Finset.sum_eq_zero fun pq _ => by simp only [suNGen, offDiagAntiGen, hoff, mul_zero, zero_smul]
  rw [hs1, hs2, add_zero, add_zero]
  refine Finset.sum_congr rfl fun m _ => ?_; rw [smul_smul]; congr 1
  have htr : ((diagProjSL (by omega : 1 ≤ N) r).1 * suNGen N (Sum.inl m)).trace = Complex.I * ((1 / Real.sqrt 2 : ℝ) : ℂ) * suNCartanGen m r r := by
    simp only [diagProjSL, Matrix.smul_mul, Matrix.sub_mul, Matrix.one_mul, Matrix.trace_smul,
      Matrix.trace_sub, suNGen_trace_zero N (Sum.inl m), smul_eq_mul, mul_zero, sub_zero]
    rw [mul_assoc]; congr 1; simp only [uNDiagGen, suNGen, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single r (fun i _ hir => Finset.sum_eq_zero fun _ _ => by simp [hir]) (fun h => absurd (Finset.mem_univ _) h),
      Finset.sum_eq_single r (fun _ _ hjr => by simp [hjr]) (fun h => absurd (Finset.mem_univ _) h), if_pos ⟨rfl, rfl⟩]
  rw [htr, ← suNCartanGen_diag_ofReal m r]
  have hsq : (Real.sqrt 2 : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr zero_lt_two).ne'
  have h2 : (2 : ℂ) = (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) := by exact_mod_cast (Real.mul_self_sqrt zero_le_two).symm
  push_cast; rw [h2]; field_simp [hsq]; simp only [Complex.ofReal_re]

private lemma sqrt2_cartan_norm_le_one {N : ℕ} (hN : 1 ≤ N) (r : Fin N) (m : Fin (N - 1)) :
    ‖(Real.sqrt 2 * (suNCartanGen m r r).re : ℂ)‖ ≤ 1 := by
  have hsq := congrArg Complex.re (suNCartanGen_sum_sq hN r r)
  have hrhs : ((1 / 2 : ℂ) * (1 - 1 / (N : ℂ))).re = (1 / 2 : ℝ) * (1 - 1 / (N : ℝ)) := by
    rw [show (1 / 2 : ℂ) * (1 - 1 / (N : ℂ)) = (((1 / 2 : ℝ) * (1 - 1 / (N : ℝ)) : ℝ) : ℂ) by push_cast; rfl, Complex.ofReal_re]
  rw [if_pos rfl, Complex.re_sum, hrhs] at hsq
  have hre : ∀ j : Fin (N - 1), (suNCartanGen j r r * suNCartanGen j r r).re = (suNCartanGen j r r).re * (suNCartanGen j r r).re := fun j => by
    simp [Complex.mul_re, suNCartanGen_diag_im]
  simp_rw [hre] at hsq
  have h1 : (suNCartanGen m r r).re ^ 2 ≤ 1 / 2 := by
    calc (suNCartanGen m r r).re ^ 2 ≤ ∑ j : Fin (N - 1), (suNCartanGen j r r).re * (suNCartanGen j r r).re := by
          rw [sq]; exact Finset.single_le_sum (f := fun j : Fin (N - 1) => (suNCartanGen j r r).re * (suNCartanGen j r r).re) (fun _ _ => mul_self_nonneg _) (Finset.mem_univ m)
      _ = (1 / 2 : ℝ) * (1 - 1 / (N : ℝ)) := hsq
      _ ≤ 1 / 2 := by nlinarith [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]
  rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]
  have h2 : (Real.sqrt 2 * |(suNCartanGen m r r).re|) ^ 2 ≤ 1 := by rw [mul_pow, Real.sq_sqrt zero_le_two, sq_abs]; linarith
  nlinarith [mul_nonneg (Real.sqrt_nonneg 2) (abs_nonneg (suNCartanGen m r r).re)]

lemma suN_diagProj_trace_bounds {N : ℕ} (hN : 2 ≤ N) (lam : SUNDomPart N) (r : Fin N) (V : CompactSU N) :
    let dρ := LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val)
    let ρ := suNGroupIrrep N hN lam.val (lam.dom hN)
    ‖LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (ρ V * dρ (diagProjSL (by omega) r))‖ ≤
      (N : ℝ) * ((suNYM2DSystem N hN).dim lam : ℝ) * (1 + suNCasimir N lam.val) ∧
    ‖LinearMap.trace ℂ (SUNIrrepSpace N lam.val) (ρ V * (dρ (diagProjSL (by omega) r) * dρ (diagProjSL (by omega) r)))‖ ≤
      (N : ℝ) ^ 2 * ((suNYM2DSystem N hN).dim lam : ℝ) * suNCasimir N lam.val := by
  let dρ := LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam.val)
  have hcas_nn := suNCasimir_nonneg hN lam
  have hnorm_op (v : SUNIrrepSpace N lam.val) : ‖(dρ (diagProjSL (by omega) r) v).1‖ ≤ (N : ℝ) * Real.sqrt (suNCasimir N lam.val) * ‖v.1‖ := by
    rw [diagProjSL_eq_sum_cartan hN r, map_sum, LinearMap.sum_apply, AddSubmonoidClass.coe_finsetSum]
    calc ‖∑ m : Fin (N - 1), _‖ ≤ ∑ m : Fin (N - 1), ‖(dρ (suNGenSL N (Sum.inl m)) v).1‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun m _ => by
            rw [map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply, SetLike.val_smul, SetLike.val_smul,
              norm_smul, norm_smul, Complex.norm_I, one_mul]
            exact mul_le_of_le_one_left (norm_nonneg _) (sqrt2_cartan_norm_le_one (by omega) r m))
      _ ≤ ∑ _m : Fin (N - 1), Real.sqrt (suNCasimir N lam.val) * ‖v.1‖ := Finset.sum_le_sum fun m _ => by
          have hsq := suN_dρ_norm_le hN lam (Sum.inl m) v
          nlinarith [Real.sq_sqrt hcas_nn, norm_nonneg (dρ (suNGenSL N (Sum.inl m)) v).1, mul_nonneg (Real.sqrt_nonneg (suNCasimir N lam.val)) (norm_nonneg v.1)]
      _ ≤ (N : ℝ) * Real.sqrt (suNCasimir N lam.val) * ‖v.1‖ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le N 1) (Real.sqrt_nonneg _)) (norm_nonneg _)
  refine ⟨(suN_trace_mul_norm_le hN lam V _ (C := (N : ℝ) * (1 + suNCasimir N lam.val)) fun v => (hnorm_op v).trans <| by
      have hsq : Real.sqrt (suNCasimir N lam.val) ≤ 1 + suNCasimir N lam.val := by nlinarith [Real.sq_sqrt hcas_nn, Real.sqrt_nonneg (suNCasimir N lam.val)]
      gcongr).trans_eq (by ring),
    (suN_trace_mul_norm_le hN lam V _ (C := (N : ℝ) ^ 2 * suNCasimir N lam.val) fun v => by
      rw [Module.End.mul_apply]
      calc ‖(dρ _ (dρ _ v)).1‖ ≤ (N : ℝ) * Real.sqrt (suNCasimir N lam.val) * ((N : ℝ) * Real.sqrt (suNCasimir N lam.val) * ‖v.1‖) :=
            (hnorm_op _).trans (mul_le_mul_of_nonneg_left (hnorm_op v) (by positivity))
        _ = (N : ℝ) ^ 2 * suNCasimir N lam.val * ‖v.1‖ := by rw [← mul_assoc, mul_mul_mul_comm, ← sq, Real.mul_self_sqrt hcas_nn]).trans_eq (by ring)⟩
end
end EverythingIsALie.YangMills2D.UNHeatEquation
