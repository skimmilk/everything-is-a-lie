/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.DeconvolutionKernel
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.NPointOS.RegTubeContinuation

/-!
# Test-Function Convolution, Multilinearity, and `supNorm`-Continuity of `phi4R2HDSchwinger`

Constructs smooth compactly supported 2D convolution `TestFnR2.conv` (commutativity, translation
equivariance, support radius, and Gevrey-mollifier `supNorm`-approximation), proves full
`ℝ`-multilinearity `phi4R2HDSchwingerMultilinear`, telescoping `supNorm`-Lipschitz bounds
`phi4R2HDSchwinger_telescoping_le`, and continuity of `x ↦ phi4R2HDSchwinger n (fun i => (f i).translate (x i))`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Topology Classical
open MeasureTheory Filter Complex

noncomputable section

/-! ### 1. Smooth Compactly Supported Convolution `TestFnR2.conv` -/

namespace TestFnR2

/-- Smooth compactly supported 2D convolution `(f * g)(z) = ∫ x, f(x) g(z - x) dx`. -/
def conv (f g : TestFnR2) : TestFnR2 where
  toFun := convolution f.toFun g.toFun (ContinuousLinearMap.mul ℝ ℝ) volume
  contDiff := g.hasCompactSupport.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ)
    f.continuous.locallyIntegrable g.contDiff
  hasCompactSupport := f.hasCompactSupport.convolution (ContinuousLinearMap.mul ℝ ℝ) g.hasCompactSupport

lemma conv_toFun (f g : TestFnR2) (z : ℝ × ℝ) :
    (f.conv g).toFun z = ∫ x : ℝ × ℝ, f.toFun x * g.toFun (z - x) := rfl

lemma conv_comm (f g : TestFnR2) : f.conv g = g.conv f := by
  ext z; rw [conv_toFun, conv_toFun]
  rw [← MeasureTheory.integral_sub_left_eq_self (fun x : ℝ × ℝ => f.toFun x * g.toFun (z - x)) volume z]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [sub_sub_cancel, mul_comm])

lemma conv_translate_left (f g : TestFnR2) (a : ℝ × ℝ) :
    (f.translate a).conv g = (f.conv g).translate a := by
  ext z; rw [conv_toFun, translate_toFun, conv_toFun]
  have h1 : ∀ x : ℝ × ℝ, (f.translate a).toFun x * g.toFun (z - x) = f.toFun (x - a) * g.toFun (z - x) := fun _ => rfl
  simp_rw [h1]
  rw [← MeasureTheory.integral_add_right_eq_self (fun x : ℝ × ℝ => f.toFun (x - a) * g.toFun (z - x)) a]
  exact integral_congr_ae (ae_of_all _ fun x => by
    have hsub : z - (x + a) = (z - a) - x := by ext <;> simp <;> ring
    change f.toFun (x + a - a) * g.toFun (z - (x + a)) = f.toFun x * g.toFun ((z.1 - a.1, z.2 - a.2) - x)
    rw [add_sub_cancel_right, hsub]; rfl)

lemma conv_supportedIn {f g : TestFnR2} {Rf Rg : ℕ} (hf : f.SupportedIn Rf) (hg : g.SupportedIn Rg) :
    (f.conv g).SupportedIn (Rf + Rg) := fun z hz => by
  rw [conv_toFun]
  refine integral_eq_zero_of_ae (ae_of_all _ fun x => ?_)
  dsimp only
  by_cases hx : x.1 < -(Rf : ℝ) ∨ (Rf : ℝ) ≤ x.1 ∨ x.2 < -(Rf : ℝ) ∨ (Rf : ℝ) ≤ x.2
  · simp [hf x hx]
  · push Not at hx
    have hzx : (z - x).1 < -(Rg : ℝ) ∨ (Rg : ℝ) ≤ (z - x).1 ∨ (z - x).2 < -(Rg : ℝ) ∨ (Rg : ℝ) ≤ (z - x).2 := by
      rcases hz with h | h | h | h <;> push_cast at h
      · exact Or.inl (by simp; linarith)
      · exact Or.inr (Or.inl (by simp; linarith))
      · exact Or.inr (Or.inr (Or.inl (by simp; linarith)))
      · exact Or.inr (Or.inr (Or.inr (by simp; linarith)))
    simp [hg (z - x) hzx]

lemma supNorm_translate_sub_self_le (f : TestFnR2) (a : ℝ × ℝ) :
    (f.translate a - f).supNorm ≤ |a.1| * f.partial1.supNorm + |a.2| * f.partial2.supNorm := by
  have h1 := TestFnR2.supNorm_translate_fst_sub_le f 0 a.2 a.1
  have h2 := TestFnR2.supNorm_translate_snd_sub_le f 0 0 a.2
  simp only [zero_add, TestFnR2.translate_zero] at h1 h2
  have hsplit : f.translate a - f = (f.translate (a.1, a.2) - f.translate (0, a.2)) + (f.translate (0, a.2) - f) := by
    ext x
    change f.toFun (x.1 - a.1, x.2 - a.2) - f.toFun x =
      (f.toFun (x.1 - a.1, x.2 - a.2) - f.toFun (x.1 - 0, x.2 - a.2)) +
        (f.toFun (x.1 - 0, x.2 - a.2) - f.toFun x)
    ring
  rw [hsplit]
  exact (TestFnR2.supNorm_add_le _ _).trans (add_le_add h1 h2)

lemma supNorm_translate_sub_translate_le (f : TestFnR2) (a b : ℝ × ℝ) :
    (f.translate a - f.translate b).supNorm ≤ |a.1 - b.1| * f.partial1.supNorm + |a.2 - b.2| * f.partial2.supNorm := by
  have hrew : f.translate a - f.translate b = (f.translate (a - b) - f).translate b := by
    ext x; simp only [TestFnR2.sub_toFun, TestFnR2.translate_toFun]
    congr 1; congr 1; ext <;> simp
  rw [hrew, TestFnR2.supNorm_translate]
  exact supNorm_translate_sub_self_le f (a - b)

lemma conv_gevreyScaledBump_supNorm_le (f : TestFnR2) {ε : ℝ} (hε : 0 < ε) :
    (f.conv (gevreyScaledBump ε hε).fn - f).supNorm ≤
      ε * (f.partial1.supNorm + f.partial2.supNorm) := by
  refine TestFnR2.supNorm_le _ fun z => ?_
  rw [show (f.conv (gevreyScaledBump ε hε).fn - f).toFun z =
      ((gevreyScaledBump ε hε).fn.conv f).toFun z - f.toFun z by rw [conv_comm]; rfl, conv_toFun]
  have hf_eq : f.toFun z = ∫ x : ℝ × ℝ, (gevreyScaledBump ε hε).fn.toFun x * f.toFun z := by
    rw [integral_mul_const, gevreyScaledBump_integral hε, one_mul]
  have hint1 : Integrable (fun x : ℝ × ℝ => (gevreyScaledBump ε hε).fn.toFun x * f.toFun (z - x)) volume :=
    ((gevreyScaledBump ε hε).fn.continuous.mul (f.continuous.comp (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport
      (gevreyScaledBump ε hε).fn.hasCompactSupport.mul_right
  have hint2 : Integrable (fun x : ℝ × ℝ => (gevreyScaledBump ε hε).fn.toFun x * f.toFun z) volume :=
    (gevreyScaledBump ε hε).fn.integrable.mul_const _
  rw [hf_eq, ← integral_sub hint1 hint2]
  have hdom : Integrable (fun x : ℝ × ℝ => (gevreyScaledBump ε hε).fn.toFun x *
      (ε * (f.partial1.supNorm + f.partial2.supNorm))) volume :=
    (gevreyScaledBump ε hε).fn.integrable.mul_const _
  calc |∫ x : ℝ × ℝ, ((gevreyScaledBump ε hε).fn.toFun x * f.toFun (z - x) -
          (gevreyScaledBump ε hε).fn.toFun x * f.toFun z)|
      ≤ ∫ x : ℝ × ℝ, |(gevreyScaledBump ε hε).fn.toFun x * f.toFun (z - x) -
          (gevreyScaledBump ε hε).fn.toFun x * f.toFun z| := abs_integral_le_integral_abs
    _ ≤ ∫ x : ℝ × ℝ, (gevreyScaledBump ε hε).fn.toFun x *
          (ε * (f.partial1.supNorm + f.partial2.supNorm)) := by
        refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) hdom (ae_of_all _ fun x => ?_)
        dsimp only
        rw [← mul_sub, abs_mul, abs_of_nonneg (gevreyScaledBump_nonneg hε x)]
        by_cases h0 : (gevreyScaledBump ε hε).fn.toFun x = 0
        · simp [h0]
        · have habs := gevreyScaledBump_abs_le_half hε h0
          refine mul_le_mul_of_nonneg_left ?_ (gevreyScaledBump_nonneg hε x)
          have hfx : |f.toFun (z - x) - f.toFun z| ≤ |x.1| * f.partial1.supNorm + |x.2| * f.partial2.supNorm :=
            ((f.translate x - f).abs_le_supNorm z).trans (supNorm_translate_sub_self_le f x)
          have h1 : |x.1| * f.partial1.supNorm ≤ ε * f.partial1.supNorm :=
            mul_le_mul_of_nonneg_right (by linarith [habs.1]) f.partial1.supNorm_nonneg
          have h2 : |x.2| * f.partial2.supNorm ≤ ε * f.partial2.supNorm :=
            mul_le_mul_of_nonneg_right (by linarith [habs.2]) f.partial2.supNorm_nonneg
          linarith
    _ = ε * (f.partial1.supNorm + f.partial2.supNorm) := by
        rw [integral_mul_const, gevreyScaledBump_integral hε, one_mul]

lemma euclidAct_zero_zero (g : TestFnR2) : TestFnR2.euclidAct 0 (0, 0) g = g := by
  ext x; simp [TestFnR2.euclidAct, TestFnR2.translate_toFun, TestFnR2.rotate_toFun, rot2D]

end TestFnR2

namespace NPointOSTestFnAlg

scoped instance instAddCommMonoidTestFnR2 : AddCommMonoid TestFnR2 where
  add := TestFnR2.add
  zero := TestFnR2.zero
  add_assoc a b c := by ext x; change (a.toFun x + b.toFun x) + c.toFun x = a.toFun x + (b.toFun x + c.toFun x); ring
  zero_add a := by ext x; change 0 + a.toFun x = a.toFun x; ring
  add_zero a := by ext x; change a.toFun x + 0 = a.toFun x; ring
  nsmul := nsmulRec
  add_comm a b := by ext x; change a.toFun x + b.toFun x = b.toFun x + a.toFun x; ring

scoped instance instModuleRealTestFnR2 : Module ℝ TestFnR2 where
  smul := TestFnR2.smul
  one_smul a := by ext x; change 1 * a.toFun x = a.toFun x; ring
  mul_smul r s a := by ext x; change (r * s) * a.toFun x = r * (s * a.toFun x); ring
  smul_zero r := by ext x; change r * 0 = 0; ring
  smul_add r a b := by ext x; change r * (a.toFun x + b.toFun x) = r * a.toFun x + r * b.toFun x; ring
  add_smul r s a := by ext x; change (r + s) * a.toFun x = r * a.toFun x + s * a.toFun x; ring
  zero_smul a := by ext x; change 0 * a.toFun x = 0; ring

end NPointOSTestFnAlg

/-! ### 2. Full Multilinearity and `supNorm`-Lipschitz Continuity of `phi4R2HDSchwinger` -/

section SchwingerMultilinear

open scoped NPointOSTestFnAlg

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

lemma phi4R2HDSchwinger_update_zero {n : ℕ} (f : Fin n → TestFnR2) (i₀ : Fin n) :
    phi4R2HDSchwinger m hm lam hlam n (Function.update f i₀ 0) = 0 := by
  have h1 := phi4R2HDSchwinger_update_sub hm hlam f i₀ 0 0
  have h00 : (0 : TestFnR2) - 0 = 0 := by ext x; simp
  rw [h00] at h1; linarith

lemma phi4R2HDSchwinger_update_add {n : ℕ} (f : Fin n → TestFnR2) (i₀ : Fin n) (g h : TestFnR2) :
    phi4R2HDSchwinger m hm lam hlam n (Function.update f i₀ (g + h)) =
      phi4R2HDSchwinger m hm lam hlam n (Function.update f i₀ g) +
        phi4R2HDSchwinger m hm lam hlam n (Function.update f i₀ h) := by
  have h1 := phi4R2HDSchwinger_update_sub hm hlam f i₀ (g + h) h
  have hsub : (g + h) - h = g := by ext x; change (g.toFun x + h.toFun x) - h.toFun x = g.toFun x; ring
  rw [hsub] at h1; linarith

lemma phi4R2HDSchwinger_update_smul {n : ℕ} (f : Fin n → TestFnR2) (i₀ : Fin n) (c : ℝ) (g : TestFnR2) :
    phi4R2HDSchwinger m hm lam hlam n (Function.update f i₀ (c • g)) =
      c * phi4R2HDSchwinger m hm lam hlam n (Function.update f i₀ g) := by
  let φ : ℝ → ℝ := fun t => phi4R2HDSchwinger m hm lam hlam n (Function.update f i₀ (t • g))
  have hφ_add (a b : ℝ) : φ (a + b) = φ a + φ b := by
    have hsm : (a + b) • g = a • g + b • g := by ext x; change (a + b) * g.toFun x = a * g.toFun x + b * g.toFun x; ring
    dsimp only [φ]; rw [hsm, phi4R2HDSchwinger_update_add hm hlam]
  have hφ_sub (a b : ℝ) : φ (a - b) = φ a - φ b := by
    have hsm : (a - b) • g = a • g - b • g := by ext x; change (a - b) * g.toFun x = a * g.toFun x - b * g.toFun x; ring
    dsimp only [φ]; rw [hsm, phi4R2HDSchwinger_update_sub hm hlam]
  have hφ_nat (k : ℕ) (a : ℝ) : φ ((k : ℝ) * a) = (k : ℝ) * φ a := by
    induction k with
    | zero => simp [φ, show (0 : ℝ) • g = 0 by ext x; simp, phi4R2HDSchwinger_update_zero hm hlam]
    | succ k ih => push_cast; rw [add_mul, one_mul, hφ_add, ih]; ring
  have hφ_rat (q : ℚ) : φ (q : ℝ) = (q : ℝ) * φ 1 := by
    have hnum : ∀ z : ℤ, φ (z : ℝ) = (z : ℝ) * φ 1 := fun z => by
      cases z with
      | ofNat k => simpa using hφ_nat k 1
      | negSucc k =>
        have h0 : φ 0 = 0 := by simpa using hφ_nat 0 1
        have hneg : ∀ x : ℝ, φ (-x) = -φ x := fun x => by
          have := hφ_sub 0 x; rw [zero_sub, h0, zero_sub] at this; exact this
        rw [show (Int.negSucc k : ℝ) = -(((k + 1 : ℕ) : ℝ)) by push_cast; ring, hneg,
          show ((k + 1 : ℕ) : ℝ) = ((k + 1 : ℕ) : ℝ) * 1 by ring, hφ_nat]; ring
    have hden_pos : (0 : ℝ) < (q.den : ℝ) := Nat.cast_pos.mpr q.pos
    have hmul := hφ_nat q.den (q : ℝ)
    rw [show (q.den : ℝ) * (q : ℝ) = (q.num : ℝ) by rw [Rat.cast_def, mul_div_cancel₀ _ hden_pos.ne'], hnum q.num] at hmul
    have := congr_arg (fun x => x / (q.den : ℝ)) hmul
    simp only [mul_div_cancel_left₀ _ hden_pos.ne'] at this
    rw [← this, Rat.cast_def]; ring
  have hR_ex : ∃ R : ℕ, 1 ≤ R ∧ (∀ i : Fin n, (f i).SupportedIn R) ∧ g.SupportedIn R := by
    have hrf (i : Fin n) := (f i).exists_suppRadius
    obtain ⟨Rg, hRg1, hRg⟩ := g.exists_suppRadius
    let R : ℕ := max Rg (Finset.univ.sup fun i : Fin n => (hrf i).choose)
    have hbox (h : TestFnR2) (Rh : ℕ) (hh : ∀ x : ℝ × ℝ, (Rh : ℝ) ≤ max |x.1| |x.2| → h.toFun x = 0)
        (hle : Rh ≤ R) : h.SupportedIn R := fun x hx => by
      apply hh x; have hler : (Rh : ℝ) ≤ (R : ℝ) := by exact_mod_cast hle
      rcases hx with h1 | h1 | h1 | h1
      · exact le_trans hler (by rw [le_max_iff]; left; linarith [neg_le_abs x.1])
      · exact le_trans hler (by rw [le_max_iff]; left; linarith [le_abs_self x.1])
      · exact le_trans hler (by rw [le_max_iff]; right; linarith [neg_le_abs x.2])
      · exact le_trans hler (by rw [le_max_iff]; right; linarith [le_abs_self x.2])
    exact ⟨R, le_trans hRg1 (le_max_left _ _), fun i => hbox (f i) _ (hrf i).choose_spec.2
      ((Finset.le_sup (f := fun j : Fin n => (hrf j).choose) (Finset.mem_univ i)).trans (le_max_right _ _)),
      hbox g Rg hRg (le_max_left _ _)⟩
  obtain ⟨R, hR1, hfR, hgR⟩ := hR_ex
  obtain ⟨A, _, hE0⟩ := phi4R2HDSchwinger_euclidAct_os_linear_growth hm hlam hR1
  have hφ_cont : Continuous φ := by
    let C : ℝ := (n.factorial : ℝ) * A ^ n * (∏ j ∈ Finset.univ.erase i₀, (f j).supNorm) * g.supNorm
    have hlip (a b : ℝ) : |φ a - φ b| ≤ C * |a - b| := by
      rw [← hφ_sub]
      have hsupp : ∀ i : Fin n, (Function.update f i₀ ((a - b) • g) i).SupportedIn R := fun i => by
        by_cases hi : i = i₀
        · subst hi; simp only [Function.update_self]; intro x hx; change (a - b) * g.toFun x = 0; rw [hgR x hx, mul_zero]
        · rw [Function.update_of_ne hi]; exact hfR i
      have hbd := hE0 n (Function.update f i₀ ((a - b) • g)) (fun _ => 0) (fun _ => (0, 0)) hsupp
      simp only [TestFnR2.euclidAct_zero_zero] at hbd
      have hprod_eq : (∏ i : Fin n, (Function.update f i₀ ((a - b) • g) i).supNorm) =
          |a - b| * g.supNorm * ∏ j ∈ Finset.univ.erase i₀, (f j).supNorm := by
        rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i₀), Function.update_self]
        have hsm_sup : ((a - b) • g).supNorm = |a - b| * g.supNorm := by
          refine le_antisymm (TestFnR2.supNorm_le _ fun x => ?_) ?_
          · change |(a - b) * g.toFun x| ≤ _; rw [abs_mul]; exact mul_le_mul_of_nonneg_left (g.abs_le_supNorm x) (abs_nonneg _)
          · by_cases hab : a - b = 0
            · simp [hab, TestFnR2.supNorm_nonneg]
            · rw [← le_div_iff₀' (abs_pos.mpr hab)]
              refine TestFnR2.supNorm_le _ fun x => ?_
              rw [le_div_iff₀' (abs_pos.mpr hab), ← abs_mul]; exact ((a - b) • g).abs_le_supNorm x
        rw [hsm_sup]; congr 1
        exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
      rw [hprod_eq] at hbd; exact hbd.trans_eq (by dsimp only [C]; ring)
    exact continuous_iff_continuousAt.mpr fun a => Metric.continuousAt_iff.mpr fun ε hε =>
      ⟨ε / (max C 0 + 1), div_pos hε (by positivity), fun b hb => by
        rw [Real.dist_eq] at hb ⊢
        calc |φ b - φ a| ≤ C * |b - a| := hlip b a
          _ ≤ (max C 0 + 1) * |b - a| := mul_le_mul_of_nonneg_right (by linarith [le_max_left C 0]) (abs_nonneg _)
          _ < (max C 0 + 1) * (ε / (max C 0 + 1)) := mul_lt_mul_of_pos_left hb (by positivity)
          _ = ε := mul_div_cancel₀ ε (by positivity)⟩
  have heq : φ = fun t : ℝ => t * φ 1 :=
    Rat.denseRange_cast.equalizer hφ_cont (continuous_id.mul continuous_const) (funext hφ_rat)
  have h1g : (1 : ℝ) • g = g := by ext x; change 1 * g.toFun x = g.toFun x; ring
  simpa [φ, h1g] using congr_fun heq c

lemma phi4R2HDSchwinger_update_finsetSum {n : ℕ} {ι : Type*} (f : Fin n → TestFnR2) (i₀ : Fin n)
    (s : Finset ι) (g : ι → TestFnR2) :
    phi4R2HDSchwinger m hm lam hlam n (Function.update f i₀ (∑ q ∈ s, g q)) =
      ∑ q ∈ s, phi4R2HDSchwinger m hm lam hlam n (Function.update f i₀ (g q)) := by
  induction s using Finset.induction with
  | empty => simp [phi4R2HDSchwinger_update_zero hm hlam]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, phi4R2HDSchwinger_update_add hm hlam, ih, Finset.sum_insert ha]

/-- Full multilinear expansion of `phi4R2HDSchwinger n` over finite linear combinations. -/
theorem phi4R2HDSchwinger_map_univ_sum_smul {n : ℕ} {ι : Type*} [Fintype ι]
    (c : Fin n → ι → ℝ) (h : Fin n → ι → TestFnR2) :
    phi4R2HDSchwinger m hm lam hlam n (fun i => ∑ q : ι, c i q • h i q) =
      ∑ α : Fin n → ι, (∏ i : Fin n, c i (α i)) *
        phi4R2HDSchwinger m hm lam hlam n (fun i => h i (α i)) := by
  have hstep : ∀ (k : ℕ) (hk : k ≤ n),
      phi4R2HDSchwinger m hm lam hlam n (fun i => ∑ q : ι, c i q • h i q) =
      ∑ α : Fin k → ι,
        (∏ j : Fin k, c ⟨j.1, lt_of_lt_of_le j.2 hk⟩ (α j)) *
        phi4R2HDSchwinger m hm lam hlam n
          (fun i => if hi : i.1 < k then h i (α ⟨i.1, hi⟩) else ∑ q : ι, c i q • h i q) := by
    intro k; induction k with
    | zero =>
      intro _
      rw [Fintype.sum_unique]; simp only [Finset.univ_eq_empty, Finset.prod_empty, one_mul, Nat.not_lt_zero, ↓reduceDIte]
    | succ k ih =>
      intro hk
      rw [ih (Nat.le_of_succ_le hk)]
      let i₀ : Fin n := ⟨k, hk⟩
      have hexp (α : Fin k → ι) :
          phi4R2HDSchwinger m hm lam hlam n
            (fun i => if hi : i.1 < k then h i (α ⟨i.1, hi⟩) else ∑ q : ι, c i q • h i q) =
          ∑ q : ι, c i₀ q * phi4R2HDSchwinger m hm lam hlam n
            (fun i => if hi : i.1 < k + 1 then h i (Fin.snoc (α := fun _ => ι) α q ⟨i.1, hi⟩)
              else ∑ q' : ι, c i q' • h i q') := by
        let base : Fin n → TestFnR2 := fun i =>
          if hi : i.1 < k then h i (α ⟨i.1, hi⟩) else ∑ q : ι, c i q • h i q
        have hupd : base = Function.update base i₀ (∑ q : ι, c i₀ q • h i₀ q) := by
          funext i; by_cases hi : i = i₀
          · subst hi; simp [base, i₀]
          · simp [Function.update_of_ne hi]
        rw [show (fun i => if hi : i.1 < k then h i (α ⟨i.1, hi⟩) else ∑ q : ι, c i q • h i q) =
            Function.update base i₀ (∑ q : ι, c i₀ q • h i₀ q) from hupd,
          phi4R2HDSchwinger_update_finsetSum hm hlam]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [phi4R2HDSchwinger_update_smul hm hlam]
        congr 2; funext i
        by_cases hi : i = i₀
        · subst hi; simp only [Function.update_self, Nat.lt_add_one, ↓reduceDIte, i₀]
          congr 1; exact (Fin.snoc_last (α := fun _ => ι) q α).symm
        · rw [Function.update_of_ne hi]; dsimp only [base]
          have hne : i.1 ≠ k := fun h => hi (Fin.ext h)
          by_cases hlt : i.1 < k
          · have hlt1 : i.1 < k + 1 := Nat.lt_succ_of_lt hlt
            simp only [hlt, hlt1, ↓reduceDIte]
            congr 1; exact (Fin.snoc_castSucc (α := fun _ => ι) q α ⟨i.1, hlt⟩).symm
          · have hlt1 : ¬ i.1 < k + 1 := by omega
            simp only [hlt, hlt1, ↓reduceDIte]
      simp_rw [hexp, Finset.mul_sum]
      rw [← Fintype.sum_prod_type']
      let e : (Fin k → ι) × ι ≃ (Fin (k + 1) → ι) :=
        { toFun := fun p => Fin.snoc (α := fun _ => ι) p.1 p.2
          invFun := fun β => (fun j => β j.castSucc, β (Fin.last k))
          left_inv := fun p => Prod.ext
            (funext fun j => Fin.snoc_castSucc (α := fun _ => ι) p.2 p.1 j)
            (Fin.snoc_last (α := fun _ => ι) p.2 p.1)
          right_inv := fun β => funext fun j => Fin.lastCases
            (by simp [Fin.snoc_last])
            (fun i => by simp [Fin.snoc_castSucc]) j }
      refine Fintype.sum_equiv e _ _ fun p => ?_
      dsimp only [e]
      rw [← mul_assoc, Fin.prod_univ_castSucc]
      congr 1
      · congr 1
        · refine Finset.prod_congr rfl fun j _ => ?_
          congr 1; exact (Fin.snoc_castSucc (α := fun _ => ι) p.2 p.1 j).symm
        · congr 1; exact (Fin.snoc_last (α := fun _ => ι) p.2 p.1).symm
  rw [hstep n le_rfl]
  exact Finset.sum_congr rfl fun α _ => by congr 2; funext i; simp [i.2]

/-- Telescoping `supNorm`-Lipschitz difference bound for `phi4R2HDSchwinger` on `[-R, R]²`. -/
theorem phi4R2HDSchwinger_telescoping_le {n R : ℕ} (hR : 1 ≤ R) :
    ∃ A : ℝ, 0 < A ∧ ∀ (f g : Fin n → TestFnR2),
      (∀ i, (f i).SupportedIn R) → (∀ i, (g i).SupportedIn R) →
      |phi4R2HDSchwinger m hm lam hlam n f - phi4R2HDSchwinger m hm lam hlam n g| ≤
        (n.factorial : ℝ) * A ^ n *
          ∑ i : Fin n, (f i - g i).supNorm *
            ∏ j ∈ Finset.univ.erase i, max (f j).supNorm (g j).supNorm := by
  obtain ⟨A, hA, hE0⟩ := phi4R2HDSchwinger_euclidAct_os_linear_growth hm hlam hR
  refine ⟨A, hA, fun f g hf hg => ?_⟩
  let mix (k : ℕ) (i : Fin n) : TestFnR2 := if i.1 < k then f i else g i
  have htel : phi4R2HDSchwinger m hm lam hlam n f - phi4R2HDSchwinger m hm lam hlam n g =
      ∑ i : Fin n, (phi4R2HDSchwinger m hm lam hlam n (mix (i.1 + 1)) -
        phi4R2HDSchwinger m hm lam hlam n (mix i.1)) := by
    have hsum := Finset.sum_range_sub (fun k => phi4R2HDSchwinger m hm lam hlam n (mix k)) n
    have hmn : mix n = f := funext fun i => by simp [mix, i.2]
    have hm0 : mix 0 = g := funext fun i => by simp [mix]
    rw [← hmn, ← hm0, ← hsum,
      ← Fin.sum_univ_eq_sum_range (fun k => phi4R2HDSchwinger m hm lam hlam n (mix (k + 1)) -
        phi4R2HDSchwinger m hm lam hlam n (mix k)) n]
  rw [htel, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  have hdiff : phi4R2HDSchwinger m hm lam hlam n (mix (i.1 + 1)) - phi4R2HDSchwinger m hm lam hlam n (mix i.1) =
      phi4R2HDSchwinger m hm lam hlam n (Function.update (mix i.1) i (f i - g i)) := by
    have h1 : mix (i.1 + 1) = Function.update (mix i.1) i (f i) := by
      ext j x; by_cases hj : j = i
      · subst hj; simp [mix]
      · have hne : j.1 ≠ i.1 := fun h => hj (Fin.ext h)
        simp only [Function.update_of_ne hj, mix]; split_ifs <;> first | rfl | omega
    have h2 : mix i.1 = Function.update (mix i.1) i (g i) := by
      ext j x; by_cases hj : j = i
      · subst hj; simp [mix]
      · simp [Function.update_of_ne hj]
    calc phi4R2HDSchwinger m hm lam hlam n (mix (i.1 + 1)) - phi4R2HDSchwinger m hm lam hlam n (mix i.1)
        = phi4R2HDSchwinger m hm lam hlam n (Function.update (mix i.1) i (f i)) -
            phi4R2HDSchwinger m hm lam hlam n (Function.update (mix i.1) i (g i)) := by
            congr 1; · rw [h1]
            · rw [← h2]
      _ = phi4R2HDSchwinger m hm lam hlam n (Function.update (mix i.1) i (f i - g i)) :=
            (phi4R2HDSchwinger_update_sub hm hlam (mix i.1) i (f i) (g i)).symm
  rw [hdiff]
  have hsupp : ∀ j : Fin n, (Function.update (mix i.1) i (f i - g i) j).SupportedIn R := fun j => by
    by_cases hj : j = i
    · subst hj; simp only [Function.update_self]; intro x hx; change (f j).toFun x - (g j).toFun x = 0
      rw [hf j x hx, hg j x hx, sub_self]
    · rw [Function.update_of_ne hj]; dsimp only [mix]; split_ifs; exact hf j; exact hg j
  have hbd := hE0 n (Function.update (mix i.1) i (f i - g i)) (fun _ => 0) (fun _ => (0, 0)) hsupp
  simp only [TestFnR2.euclidAct_zero_zero] at hbd
  refine hbd.trans ?_
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
  refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (TestFnR2.supNorm_nonneg _)) (by positivity)
  refine Finset.prod_le_prod (fun _ _ => TestFnR2.supNorm_nonneg _) fun j hj => ?_
  rw [Function.update_of_ne (Finset.mem_erase.mp hj).1]
  dsimp only [mix]; split_ifs
  · exact le_max_left _ _
  · exact le_max_right _ _

lemma phi4R2HDSchwinger_translate_continuous {n : ℕ} (f : Fin n → TestFnR2) :
    Continuous (fun x : Fin n → ℝ × ℝ => phi4R2HDSchwinger m hm lam hlam n (fun i => (f i).translate (x i))) := by
  refine continuous_iff_continuousAt.mpr fun x₀ => ?_
  have hrf (i : Fin n) := (f i).exists_suppRadius
  let Rf : ℕ := max 1 (Finset.univ.sup fun i : Fin n => (hrf i).choose)
  let Rx : ℕ := Nat.ceil (∑ i : Fin n, (|(x₀ i).1| + |(x₀ i).2|)) + 2
  let R : ℕ := Rf + Rx
  obtain ⟨A, hA, htel⟩ := phi4R2HDSchwinger_telescoping_le hm hlam (n := n) (R := R) (by omega)
  have hsupp_near (x : Fin n → ℝ × ℝ) (hx : ∀ i, |(x i).1 - (x₀ i).1| ≤ 1 ∧ |(x i).2 - (x₀ i).2| ≤ 1)
      (i : Fin n) : ((f i).translate (x i)).SupportedIn R := by
    have hfi : (f i).SupportedIn Rf := fun z hz => by
      apply (hrf i).choose_spec.2 z
      have hle : ((hrf i).choose : ℝ) ≤ (Rf : ℝ) := by
        exact_mod_cast (Finset.le_sup (f := fun j : Fin n => (hrf j).choose) (Finset.mem_univ i)).trans (le_max_right 1 _)
      rcases hz with h | h | h | h
      · exact le_trans hle (by rw [le_max_iff]; left; linarith [neg_le_abs z.1])
      · exact le_trans hle (by rw [le_max_iff]; left; linarith [le_abs_self z.1])
      · exact le_trans hle (by rw [le_max_iff]; right; linarith [neg_le_abs z.2])
      · exact le_trans hle (by rw [le_max_iff]; right; linarith [le_abs_self z.2])
    have hle1 : |(x i).1| ≤ (Rx : ℝ) := by
      have h1 : |(x₀ i).1| ≤ ∑ j : Fin n, (|(x₀ j).1| + |(x₀ j).2|) :=
        le_trans (le_add_of_nonneg_right (abs_nonneg (x₀ i).2))
          (Finset.single_le_sum (f := fun j : Fin n => |(x₀ j).1| + |(x₀ j).2|)
            (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i))
      have h2 := Nat.le_ceil (∑ j : Fin n, (|(x₀ j).1| + |(x₀ j).2|))
      have h3 := (abs_sub_abs_le_abs_sub (x i).1 (x₀ i).1).trans (hx i).1
      dsimp only [Rx]; push_cast; linarith
    have hle2 : |(x i).2| ≤ (Rx : ℝ) := by
      have h1 : |(x₀ i).2| ≤ ∑ j : Fin n, (|(x₀ j).1| + |(x₀ j).2|) :=
        le_trans (le_add_of_nonneg_left (abs_nonneg (x₀ i).1))
          (Finset.single_le_sum (f := fun j : Fin n => |(x₀ j).1| + |(x₀ j).2|)
            (fun j _ => add_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ i))
      have h2 := Nat.le_ceil (∑ j : Fin n, (|(x₀ j).1| + |(x₀ j).2|))
      have h3 := (abs_sub_abs_le_abs_sub (x i).2 (x₀ i).2).trans (hx i).2
      dsimp only [Rx]; push_cast; linarith
    exact supportedIn_translate_box hfi hle1 hle2
  let L : ℝ := (n.factorial : ℝ) * A ^ n * ∑ i : Fin n,
    ((f i).partial1.supNorm + (f i).partial2.supNorm) * ∏ j ∈ Finset.univ.erase i, (f j).supNorm
  refine Metric.continuousAt_iff.mpr fun ε hε => ⟨min 1 (ε / (max L 0 + 1)), lt_min zero_lt_one (div_pos hε (by positivity)), fun x hx => ?_⟩
  have hx_le (i : Fin n) : |(x i).1 - (x₀ i).1| < min 1 (ε / (max L 0 + 1)) ∧ |(x i).2 - (x₀ i).2| < min 1 (ε / (max L 0 + 1)) := by
    have hpi := (dist_pi_lt_iff (lt_min zero_lt_one (div_pos hε (by positivity)))).mp hx i
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hpi; exact hpi
  have h1 := htel (fun i => (f i).translate (x i)) (fun i => (f i).translate (x₀ i))
    (hsupp_near x fun i => ⟨(hx_le i).1.le.trans (min_le_left _ _), (hx_le i).2.le.trans (min_le_left _ _)⟩)
    (hsupp_near x₀ fun i => by simp)
  rw [Real.dist_eq]
  refine h1.trans_lt ?_
  have hsum_le : ∑ i : Fin n, ((f i).translate (x i) - (f i).translate (x₀ i)).supNorm *
        (∏ j ∈ Finset.univ.erase i, max ((f j).translate (x j)).supNorm ((f j).translate (x₀ j)).supNorm) ≤
      (ε / (max L 0 + 1)) * ∑ i : Fin n,
        ((f i).partial1.supNorm + (f i).partial2.supNorm) * ∏ j ∈ Finset.univ.erase i, (f j).supNorm := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    simp only [TestFnR2.supNorm_translate, max_self]
    have hd := (TestFnR2.supNorm_translate_sub_translate_le (f i) (x i) (x₀ i)).trans (add_le_add
      (mul_le_mul_of_nonneg_right ((hx_le i).1.le.trans (min_le_right _ _)) (f i).partial1.supNorm_nonneg)
      (mul_le_mul_of_nonneg_right ((hx_le i).2.le.trans (min_le_right _ _)) (f i).partial2.supNorm_nonneg))
    rw [← mul_add] at hd
    calc ((f i).translate (x i) - (f i).translate (x₀ i)).supNorm * ∏ j ∈ Finset.univ.erase i, (f j).supNorm
        ≤ (ε / (max L 0 + 1) * ((f i).partial1.supNorm + (f i).partial2.supNorm)) * ∏ j ∈ Finset.univ.erase i, (f j).supNorm :=
          mul_le_mul_of_nonneg_right hd (Finset.prod_nonneg fun _ _ => TestFnR2.supNorm_nonneg _)
      _ = _ := by ring
  calc (n.factorial : ℝ) * A ^ n * _ ≤ (n.factorial : ℝ) * A ^ n * ((ε / (max L 0 + 1)) * _) :=
        mul_le_mul_of_nonneg_left hsum_le (by positivity)
    _ = L * (ε / (max L 0 + 1)) := by dsimp only [L]; ring
    _ < (max L 0 + 1) * (ε / (max L 0 + 1)) := mul_lt_mul_of_pos_right (by linarith [le_max_left L 0]) (div_pos hε (by positivity))
    _ = ε := mul_div_cancel₀ ε (by positivity)

end SchwingerMultilinear

end

end SymmetryPhysics.QFT2D.Phi42D
