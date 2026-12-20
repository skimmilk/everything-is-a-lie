/-
Copyright (c) 2026 EverythingIsALie Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.Bridge.Phi42DDiagonalLimit

/-!
# Infinite-Volume `ℝ²` Interacting `φ⁴₂` Schwinger Functions, Schwinger–Dyson Identities,
Strict Non-Triviality, and Mass-`m` Free-Field Separation

Establishes the complete Euclidean field-theoretic properties of the infinite-volume `ℝ²`
interacting `φ⁴₂` Schwinger functions `phi4R2Schwinger` for EVERY mass `m > 0` and EVERY coupling
`lam > 0`:

1. **Exact `ℝ²` Symmetries and Uniform Bounds:** vacuum normalization (`phi4R2Schwinger_zero`),
   permutation symmetry (`phi4R2Schwinger_perm`), `ℝ²` translation invariance
   (`phi4R2Schwinger_translate`), time/space reflection and coordinate-swap symmetries
   (`phi4R2Schwinger_reflect1`, `phi4R2Schwinger_reflect2`, `phi4R2Schwinger_swap`), and
   volume-uniform moment bounds (`phi4R2Schwinger_abs_le`).
2. **Positivity, Cauchy–Schwarz, and Infinite-Volume `ℝ²` Schwinger–Dyson Identities:**
   `phi4R2Schwinger2_nonneg`, `phi4R2Schwinger2_cauchy_schwarz`, `phi4R2Cubic1_cauchy_schwarz`,
   `phi4R2_schwinger_dyson_2pt`, and `phi4R2_schwinger_dyson_4pt`.
3. **Strict Non-Triviality (`phi4R2Schwinger2_pos`):** proves `0 < phi4R2Schwinger m hm lam hlam 2 ![f, f]`
   for every nonzero `f : TestFnR2`, ruling out trivial collapse to zero.
4. **Free Mass-`m` GFF Separation Witness (`freeTorus_cubic3_massiveLap_eq`,
   `phi4R2_nonGaussian_witness`):** computes the exact volume-independent free mass-`m` GFF
   correlations `(S₂^free, S₄^free, C₃^free)` on `g₀ = smoothBumpR2 1` and `h₀ = g₀.massiveLap m`,
   proving `C₃^free = 6 ∫_{ℝ²} g₀⁴ > 0` so the free mass-`m` `ℝ²` GFF strictly violates the
   `lam > 0` 4-point Schwinger–Dyson identity satisfied by `phi4R2Schwinger`.
   (Full strict non-Gaussianity `u₄ = S₄ - 3 S₂² < 0`, excluding every Gaussian covariance, is
   proved in `Phi42DStrictNonGaussian`.)
-/

namespace EverythingIsALie.Bridge.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology
open EverythingIsALie.Bridge.YangMills2DWhiteNoise

noncomputable section

/-! ### 1. Exact Infinite-Volume `ℝ²` Symmetries and Uniform Bounds -/

private lemma supportedIn_mono_r2 {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) {f : TestFnR2} (hf : f.SupportedIn R₁) :
    f.SupportedIn R₂ := fun x hx => hf x (by
  have hcast : (R₁ : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast h
  rcases hx with h1 | h2 | h3 | h4
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · exact Or.inr (Or.inr (Or.inr (by linarith))))

private lemma eventually_pow2_subseq_ge (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (N : ℕ) :
    ∀ᶠ j : ℕ in atTop, N ≤ 2 ^ (phi4R2Subseq m hm lam hlam j) :=
  (eventually_ge_atTop N).mono fun j hj =>
    hj.trans ((phi4R2Subseq_strictMono m hm lam hlam).id_le j |>.trans Nat.lt_two_pow_self.le)

theorem phi4R2Schwinger_zero (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (f : Fin 0 → TestFnR2) :
    phi4R2Schwinger m hm lam hlam 0 f = 1 := by
  have hconst : (fun j => torusSchwinger (phi4R2Subseq m hm lam hlam j) hm hlam 0 f) = fun _ => 1 :=
    funext fun _ => by simp [torusSchwinger]
  exact tendsto_nhds_unique (tendsto_torusSchwinger_subseq m hm lam hlam 0 f) (by rw [hconst]; exact tendsto_const_nhds)

theorem phi4R2Schwinger_perm (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    {n : ℕ} (σ : Equiv.Perm (Fin n)) (f : Fin n → TestFnR2) :
    phi4R2Schwinger m hm lam hlam n (f ∘ σ) = phi4R2Schwinger m hm lam hlam n f := by
  have h1 := tendsto_torusSchwinger_subseq m hm lam hlam n (f ∘ σ)
  have h2 := tendsto_torusSchwinger_subseq m hm lam hlam n f
  have heq : ∀ j, torusSchwinger (phi4R2Subseq m hm lam hlam j) hm hlam n (f ∘ σ) =
      torusSchwinger (phi4R2Subseq m hm lam hlam j) hm hlam n f := fun j =>
    torusSchwinger_perm (phi4R2Subseq m hm lam hlam j) hm hlam σ f
  exact tendsto_nhds_unique (h1.congr heq) h2

theorem phi4R2Schwinger_translate (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (a : ℝ × ℝ) {n : ℕ} (f : Fin n → TestFnR2) :
    phi4R2Schwinger m hm lam hlam n (fun i => (f i).translate a) = phi4R2Schwinger m hm lam hlam n f := by
  let R : ℕ := max 1 (max (Finset.univ.sup fun i : Fin n => (f i).suppRadius)
    (Finset.univ.sup fun i : Fin n => ((f i).translate a).suppRadius))
  have hf : ∀ i, (f i).SupportedIn R := fun i => supportedIn_mono_r2
    (le_trans (Finset.le_sup (f := fun j : Fin n => (f j).suppRadius) (Finset.mem_univ i))
      (le_trans (le_max_left _ _) (le_max_right _ _))) (f i).supportedIn_suppRadius
  have hfa : ∀ i, ((f i).translate a).SupportedIn R := fun i => supportedIn_mono_r2
    (le_trans (Finset.le_sup (f := fun j : Fin n => ((f j).translate a).suppRadius) (Finset.mem_univ i))
      (le_trans (le_max_right _ _) (le_max_right _ _))) ((f i).translate a).supportedIn_suppRadius
  have hev : (fun j => torusSchwinger (phi4R2Subseq m hm lam hlam j) hm hlam n (fun i => (f i).translate a)) =ᶠ[atTop]
      fun j => torusSchwinger (phi4R2Subseq m hm lam hlam j) hm hlam n f :=
    (eventually_pow2_subseq_ge m hm lam hlam (2 * R + 2)).mono fun j hj =>
      torusSchwinger_translate hj hm hlam a f hf hfa
  exact tendsto_nhds_unique ((tendsto_torusSchwinger_subseq m hm lam hlam n _).congr' hev)
    (tendsto_torusSchwinger_subseq m hm lam hlam n f)

theorem phi4R2Schwinger_reflect1 (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    {n : ℕ} (f : Fin n → TestFnR2) :
    phi4R2Schwinger m hm lam hlam n (fun i => (f i).reflect1) = phi4R2Schwinger m hm lam hlam n f :=
  tendsto_nhds_unique ((tendsto_torusSchwinger_subseq m hm lam hlam n _).congr fun j =>
    torusSchwinger_reflect1 (phi4R2Subseq m hm lam hlam j) hm hlam f)
    (tendsto_torusSchwinger_subseq m hm lam hlam n f)

theorem phi4R2Schwinger_reflect2 (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    {n : ℕ} (f : Fin n → TestFnR2) :
    phi4R2Schwinger m hm lam hlam n (fun i => (f i).reflect2) = phi4R2Schwinger m hm lam hlam n f :=
  tendsto_nhds_unique ((tendsto_torusSchwinger_subseq m hm lam hlam n _).congr fun j =>
    torusSchwinger_reflect2 (phi4R2Subseq m hm lam hlam j) hm hlam f)
    (tendsto_torusSchwinger_subseq m hm lam hlam n f)

theorem phi4R2Schwinger_swap (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    {n : ℕ} (f : Fin n → TestFnR2) :
    phi4R2Schwinger m hm lam hlam n (fun i => (f i).swap) = phi4R2Schwinger m hm lam hlam n f :=
  tendsto_nhds_unique ((tendsto_torusSchwinger_subseq m hm lam hlam n _).congr fun j =>
    torusSchwinger_swap (phi4R2Subseq m hm lam hlam j) hm hlam f)
    (tendsto_torusSchwinger_subseq m hm lam hlam n f)

theorem phi4R2Schwinger_abs_le {R : ℕ} (hR : 1 ≤ R)
    (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) {n : ℕ} (f : Fin n → TestFnR2)
    (hf : ∀ i, (f i).SupportedIn R) :
    |phi4R2Schwinger m hm lam hlam n f| ≤
      if n = 0 then 1 else phiMomentConst m lam R n * ∑ i : Fin n, (f i).supNorm ^ n :=
  le_of_tendsto ((tendsto_torusSchwinger_subseq m hm lam hlam n f).abs)
    ((eventually_pow2_subseq_ge m hm lam hlam (2 * R + 2)).mono fun _ hj =>
      torusSchwinger_abs_le hR hj hm hlam f hf)

/-! ### 2. Positivity, Cauchy–Schwarz, Infinite-Volume Schwinger–Dyson, and Strict Non-Triviality -/

theorem phi4R2Schwinger2_nonneg (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (f : TestFnR2) :
    0 ≤ phi4R2Schwinger m hm lam hlam 2 ![f, f] :=
  ge_of_tendsto (tendsto_torusSchwinger_subseq m hm lam hlam 2 ![f, f])
    (Eventually.of_forall fun j => torusSchwinger2_nonneg (phi4R2Subseq m hm lam hlam j) hm hlam f)

theorem phi4R2Schwinger2_cauchy_schwarz (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (f g : TestFnR2) :
    (phi4R2Schwinger m hm lam hlam 2 ![f, g]) ^ 2 ≤
      phi4R2Schwinger m hm lam hlam 2 ![f, f] * phi4R2Schwinger m hm lam hlam 2 ![g, g] := by
  let R := max 1 (max f.suppRadius g.suppRadius)
  have hR : 1 ≤ R := le_max_left _ _
  have hf : f.SupportedIn R := supportedIn_mono_r2 (le_trans (le_max_left _ _) (le_max_right _ _)) f.supportedIn_suppRadius
  have hg : g.SupportedIn R := supportedIn_mono_r2 (le_trans (le_max_right _ _) (le_max_right _ _)) g.supportedIn_suppRadius
  exact le_of_tendsto_of_tendsto ((tendsto_torusSchwinger_subseq m hm lam hlam 2 ![f, g]).pow 2)
    ((tendsto_torusSchwinger_subseq m hm lam hlam 2 ![f, f]).mul (tendsto_torusSchwinger_subseq m hm lam hlam 2 ![g, g]))
    ((eventually_pow2_subseq_ge m hm lam hlam (2 * R + 2)).mono fun j hj =>
      torusSchwinger2_cauchy_schwarz hR hj hm hlam f g hf hg)

theorem phi4R2CubicSq_nonneg (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (f : TestFnR2) :
    0 ≤ phi4R2CubicSq m hm lam hlam f :=
  ge_of_tendsto (tendsto_torusCubicSq_subseq m hm lam hlam f)
    (Eventually.of_forall fun j => torusCubicSq_nonneg (phi4R2Subseq m hm lam hlam j) hm hlam f)

theorem phi4R2Cubic1_cauchy_schwarz (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (f g : TestFnR2) :
    (phi4R2Cubic1 m hm lam hlam f g) ^ 2 ≤
      phi4R2CubicSq m hm lam hlam f * phi4R2Schwinger m hm lam hlam 2 ![g, g] := by
  let R := max 1 (max f.suppRadius g.suppRadius)
  have hR : 1 ≤ R := le_max_left _ _
  have hf : f.SupportedIn R := supportedIn_mono_r2 (le_trans (le_max_left _ _) (le_max_right _ _)) f.supportedIn_suppRadius
  have hg : g.SupportedIn R := supportedIn_mono_r2 (le_trans (le_max_right _ _) (le_max_right _ _)) g.supportedIn_suppRadius
  exact le_of_tendsto_of_tendsto ((tendsto_torusCubic1_subseq m hm lam hlam f g).pow 2)
    ((tendsto_torusCubicSq_subseq m hm lam hlam f).mul (tendsto_torusSchwinger_subseq m hm lam hlam 2 ![g, g]))
    ((eventually_pow2_subseq_ge m hm lam hlam (2 * R + 2)).mono fun j hj =>
      torusCubic1_cauchy_schwarz hR hj hm hlam f g hf hg)

/-- **Exact Infinite-Volume `ℝ²` 2-Point Schwinger–Dyson Identity:**
`S^{(2)}_{ℝ²}((-Δ + m²)f, g) + 4 lam ⟨:φ³:(f) φ(g)⟩_{ℝ²} = ⟨f, g⟩_{L²(ℝ²)}`. -/
theorem phi4R2_schwinger_dyson_2pt (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (f g : TestFnR2) :
    phi4R2Schwinger m hm lam hlam 2 ![f.massiveLap m, g] + 4 * lam * phi4R2Cubic1 m hm lam hlam f g =
      TestFnR2.l2Inner f g := by
  let R := max 1 (max f.suppRadius g.suppRadius)
  have hf : f.SupportedIn R := supportedIn_mono_r2 (le_trans (le_max_left _ _) (le_max_right _ _)) f.supportedIn_suppRadius
  have hg : g.SupportedIn R := supportedIn_mono_r2 (le_trans (le_max_right _ _) (le_max_right _ _)) g.supportedIn_suppRadius
  have hlim := (tendsto_torusSchwinger_subseq m hm lam hlam 2 ![f.massiveLap m, g]).add
    ((tendsto_torusCubic1_subseq m hm lam hlam f g).const_mul (4 * lam))
  have hev : (fun j => torusSchwinger (phi4R2Subseq m hm lam hlam j) hm hlam 2 ![f.massiveLap m, g] +
      4 * lam * torusCubic1 (phi4R2Subseq m hm lam hlam j) hm hlam f g) =ᶠ[atTop] fun _ => TestFnR2.l2Inner f g :=
    (eventually_pow2_subseq_ge m hm lam hlam (2 * R + 2)).mono fun j hj =>
      torus_schwinger_dyson_2pt hj hm hlam f g hf hg
  exact tendsto_nhds_unique (hlim.congr' hev) tendsto_const_nhds

/-- **Exact Infinite-Volume `ℝ²` 4-Point Schwinger–Dyson Identity:**
`S^{(4)}_{ℝ²}((-Δ + m²)f, g, g, g) + 4 lam ⟨:φ³:(f) φ(g)³⟩_{ℝ²} = 3 ⟨f, g⟩_{L²} S^{(2)}_{ℝ²}(g, g)`. -/
theorem phi4R2_schwinger_dyson_4pt (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (f g : TestFnR2) :
    phi4R2Schwinger m hm lam hlam 4 ![f.massiveLap m, g, g, g] + 4 * lam * phi4R2Cubic3 m hm lam hlam f g =
      3 * TestFnR2.l2Inner f g * phi4R2Schwinger m hm lam hlam 2 ![g, g] := by
  let R := max 1 (max f.suppRadius g.suppRadius)
  have hf : f.SupportedIn R := supportedIn_mono_r2 (le_trans (le_max_left _ _) (le_max_right _ _)) f.supportedIn_suppRadius
  have hg : g.SupportedIn R := supportedIn_mono_r2 (le_trans (le_max_right _ _) (le_max_right _ _)) g.supportedIn_suppRadius
  have hlimL := (tendsto_torusSchwinger_subseq m hm lam hlam 4 ![f.massiveLap m, g, g, g]).add
    ((tendsto_torusCubic3_subseq m hm lam hlam f g).const_mul (4 * lam))
  have hlimR := (tendsto_torusSchwinger_subseq m hm lam hlam 2 ![g, g]).const_mul (3 * TestFnR2.l2Inner f g)
  have hev : (fun j => torusSchwinger (phi4R2Subseq m hm lam hlam j) hm hlam 4 ![f.massiveLap m, g, g, g] +
      4 * lam * torusCubic3 (phi4R2Subseq m hm lam hlam j) hm hlam f g) =ᶠ[atTop]
      fun j => 3 * TestFnR2.l2Inner f g * torusSchwinger (phi4R2Subseq m hm lam hlam j) hm hlam 2 ![g, g] :=
    (eventually_pow2_subseq_ge m hm lam hlam (2 * R + 2)).mono fun j hj =>
      torus_schwinger_dyson_4pt hj hm hlam f g hf hg
  exact tendsto_nhds_unique (hlimL.congr' hev) hlimR

/-- **Strict Non-Triviality of the Infinite-Volume `ℝ²` `φ⁴₂` Field:**
for EVERY `m > 0`, EVERY `lam > 0`, and EVERY nonzero `f : TestFnR2`,
`0 < phi4R2Schwinger m hm lam hlam 2 ![f, f]`, proving the infinite-volume field does NOT collapse
to zero. -/
theorem phi4R2Schwinger2_pos (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    {f : TestFnR2} (hne : ∃ x, f.toFun x ≠ 0) :
    0 < phi4R2Schwinger m hm lam hlam 2 ![f, f] := by
  have hnn := phi4R2Schwinger2_nonneg m hm lam hlam f
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · exfalso
    have hsd := phi4R2_schwinger_dyson_2pt m hm lam hlam f f
    have hcs1 := phi4R2Schwinger2_cauchy_schwarz m hm lam hlam (f.massiveLap m) f
    have hcs2 := phi4R2Cubic1_cauchy_schwarz m hm lam hlam f f
    rw [← h0, mul_zero] at hcs1 hcs2
    have ha : phi4R2Schwinger m hm lam hlam 2 ![f.massiveLap m, f] = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hcs1 (sq_nonneg _))
    have hb : phi4R2Cubic1 m hm lam hlam f f = 0 :=
      sq_eq_zero_iff.mp (le_antisymm hcs2 (sq_nonneg _))
    rw [ha, hb, mul_zero, add_zero] at hsd
    linarith [TestFnR2.l2Inner_self_pos hne]
  · exact hpos

/-! ### 3. Exact Free Mass-`m` `ℝ²` GFF Non-Gaussianity Contrast -/

private lemma fourierPartialSum_uniform_bound (L R : ℕ) (hL : 2 * R + 2 ≤ L)
    (m : ℝ) (hm : 0 < m) (f : TestFnR2) (hf : f.SupportedIn R) :
    ∃ M_u : ℝ, 0 ≤ M_u ∧ ∀ (N : ℕ) (y : ℝ × ℝ), |fourierPartialSum N (torusEmbed L f.toFun) y| ≤ M_u := by
  have hLpos : 1 ≤ L := by omega
  let mL : ℝ := torusMass L m
  have hmL : 0 < mL := torusMass_pos hLpos hm
  let g2 : TestFnR2 := (f.massiveLap m).massiveLap m
  have hg2_supp : g2.SupportedIn R := TestFnR2.massiveLap_supportedIn m (TestFnR2.massiveLap_supportedIn m hf)
  let c_m : ℝ := (min (mL ^ 2) ((2 * Real.pi) ^ 2))⁻¹
  have hcm : 0 < c_m := inv_pos.mpr (lt_min (sq_pos_of_pos hmL) (by positivity))
  have hcoeff_bd : ∀ j : ℤ × ℤ, |fourierCoeff2D (torusEmbed L f.toFun) j| ≤
      (L : ℝ) ^ 4 * (g2.supNorm * Real.sqrt 2) * c_m ^ 2 * (modeWeight j) ^ (-(2 : ℝ)) := fun j => by
    have h1 := fourierCoeff2D_torusEmbed_massiveLap L R hL m f hf j
    have h2 := fourierCoeff2D_torusEmbed_massiveLap L R hL m (f.massiveLap m) (TestFnR2.massiveLap_supportedIn m hf) j
    have heig : 0 < gffEig mL j := gffEig_pos hmL j
    have heq : fourierCoeff2D (torusEmbed L f.toFun) j =
        (L : ℝ) ^ 4 * ((gffEig mL j)⁻¹) ^ 2 * fourierCoeff2D (torusEmbed L g2.toFun) j := by
      have ha : fourierCoeff2D (torusEmbed L f.toFun) j =
          (L : ℝ) ^ 2 * (gffEig mL j)⁻¹ * fourierCoeff2D (torusEmbed L (f.massiveLap m).toFun) j := by
        have hmul := congrArg ((gffEig mL j)⁻¹ * ·) h1
        change (gffEig mL j)⁻¹ * ((L : ℝ) ^ 2 * fourierCoeff2D (torusEmbed L (f.massiveLap m).toFun) j) =
          (gffEig mL j)⁻¹ * (gffEig mL j * fourierCoeff2D (torusEmbed L f.toFun) j) at hmul
        rw [← mul_assoc (gffEig mL j)⁻¹ (gffEig mL j), inv_mul_cancel₀ heig.ne', one_mul] at hmul; linarith
      have hb : fourierCoeff2D (torusEmbed L (f.massiveLap m).toFun) j =
          (L : ℝ) ^ 2 * (gffEig mL j)⁻¹ * fourierCoeff2D (torusEmbed L g2.toFun) j := by
        have hmul := congrArg ((gffEig mL j)⁻¹ * ·) h2
        change (gffEig mL j)⁻¹ * ((L : ℝ) ^ 2 * fourierCoeff2D (torusEmbed L g2.toFun) j) =
          (gffEig mL j)⁻¹ * (gffEig mL j * fourierCoeff2D (torusEmbed L (f.massiveLap m).toFun) j) at hmul
        rw [← mul_assoc (gffEig mL j)⁻¹ (gffEig mL j), inv_mul_cancel₀ heig.ne', one_mul] at hmul; linarith
      rw [ha, hb]; ring
    have hc2 : |fourierCoeff2D (torusEmbed L g2.toFun) j| ≤ g2.supNorm * Real.sqrt 2 := by
      unfold fourierCoeff2D
      have hint : IntegrableOn (fun y => |torusEmbed L g2.toFun y * fourierBasis2D j y|) unitSquare volume :=
        (integrableOn_const (C := g2.supNorm * Real.sqrt 2) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
          (((measurable_torusEmbed L g2.measurable).mul (continuous_fourierBasis2D j).measurable).abs).aestronglyMeasurable
          (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_abs, abs_mul]
            exact mul_le_mul (abs_torusEmbed_le L g2.abs_le_supNorm y) (abs_fourierBasis2D_le j y) (abs_nonneg _) g2.supNorm_nonneg)
      calc |∫ y in unitSquare, torusEmbed L g2.toFun y * fourierBasis2D j y|
          ≤ ∫ y in unitSquare, |torusEmbed L g2.toFun y * fourierBasis2D j y| := abs_integral_le_integral_abs
        _ ≤ ∫ _y in unitSquare, g2.supNorm * Real.sqrt 2 :=
            integral_mono hint (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)) fun y => by
              rw [abs_mul]; exact mul_le_mul (abs_torusEmbed_le L g2.abs_le_supNorm y) (abs_fourierBasis2D_le j y) (abs_nonneg _) g2.supNorm_nonneg
        _ = g2.supNorm * Real.sqrt 2 := by rw [setIntegral_const, smul_eq_mul, Measure.real_def, volume_unitSquare, ENNReal.toReal_one, one_mul]
    have heig_le : ((gffEig mL j)⁻¹) ^ 2 ≤ c_m ^ 2 * (modeWeight j) ^ (-(2 : ℝ)) := by
      rw [Real.rpow_neg (modeWeight_pos j).le, Real.rpow_two, ← inv_pow]
      exact (pow_le_pow_left₀ (inv_nonneg.mpr heig.le) (gffEig_inv_le_modeWeight hmL j) 2).trans_eq (mul_pow _ _ _)
    rw [heq, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg (Nat.cast_nonneg L) 4), abs_of_nonneg (sq_nonneg _)]
    calc (L : ℝ) ^ 4 * (gffEig mL j)⁻¹ ^ 2 * |fourierCoeff2D (torusEmbed L g2.toFun) j|
        ≤ (L : ℝ) ^ 4 * (c_m ^ 2 * (modeWeight j) ^ (-(2 : ℝ))) * (g2.supNorm * Real.sqrt 2) :=
          mul_le_mul (mul_le_mul_of_nonneg_left heig_le (by positivity)) hc2 (abs_nonneg _)
            (mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) (modeWeight_rpow_nonneg j _)))
      _ = _ := by ring
  have hsum : Summable (fun j : ℤ × ℤ => (modeWeight j) ^ (-(2 : ℝ))) := summable_modeWeight_rpow (by norm_num)
  let K : ℝ := (L : ℝ) ^ 4 * (g2.supNorm * Real.sqrt 2) * c_m ^ 2 * Real.sqrt 2
  refine ⟨K * ∑' j : ℤ × ℤ, (modeWeight j) ^ (-(2 : ℝ)), mul_nonneg (by have := g2.supNorm_nonneg; positivity)
    (tsum_nonneg fun j => modeWeight_rpow_nonneg j _), fun N y => ?_⟩
  unfold fourierPartialSum
  calc |∑ j ∈ box2D N, fourierCoeff2D (torusEmbed L f.toFun) j * fourierBasis2D j y|
      ≤ ∑ j ∈ box2D N, |fourierCoeff2D (torusEmbed L f.toFun) j * fourierBasis2D j y| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ box2D N, K * (modeWeight j) ^ (-(2 : ℝ)) := Finset.sum_le_sum fun j _ => by
        rw [abs_mul]
        calc |fourierCoeff2D (torusEmbed L f.toFun) j| * |fourierBasis2D j y|
            ≤ ((L : ℝ) ^ 4 * (g2.supNorm * Real.sqrt 2) * c_m ^ 2 * (modeWeight j) ^ (-(2 : ℝ))) * Real.sqrt 2 :=
              mul_le_mul (hcoeff_bd j) (abs_fourierBasis2D_le j y) (abs_nonneg _)
                (mul_nonneg (by have := g2.supNorm_nonneg; positivity) (modeWeight_rpow_nonneg j _))
          _ = K * (modeWeight j) ^ (-(2 : ℝ)) := by simp only [K]; ring
    _ = K * ∑ j ∈ box2D N, (modeWeight j) ^ (-(2 : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ K * ∑' j : ℤ × ℤ, (modeWeight j) ^ (-(2 : ℝ)) :=
        mul_le_mul_of_nonneg_left (hsum.sum_le_tsum (box2D N) fun j _ => modeWeight_rpow_nonneg j _)
          (by have := g2.supNorm_nonneg; positivity)

/-- **Exact Volume-Independent Free Mass-`m` GFF Cubic-Triple Correlation:**
for EVERY `k` with `2 * R + 2 ≤ 2 ^ k`, EVERY `m > 0`, and EVERY `f : TestFnR2` supported in `R`,
`∫ :φ³:(f) φ((-Δ + m²)f)³ ∂μ_{free, k} = 6 ∫_{ℝ²} f(x)⁴ dx`. -/
theorem freeTorus_cubic3_massiveLap_eq {R k : ℕ} (hk : 2 * R + 2 ≤ 2 ^ k)
    {m : ℝ} (hm : 0 < m) (f : TestFnR2) (hf : f.SupportedIn R) :
    ∫ ω, cubicTorusFn k hm f ω * (phiTorusFn k hm (f.massiveLap m) ω) ^ 3
        ∂torusGFFMeasure (2 ^ k) (pow2_ge_one k) m hm =
      6 * ∫ x : ℝ × ℝ, (f.toFun x) ^ 4 := by
  let L : ℕ := 2 ^ k
  let mL : ℝ := torusMass L m
  have hmL : 0 < mL := torusMass_pos (pow2_ge_one k) hm
  let cL : ℝ := (L : ℝ) ^ 2
  have hcL : 0 ≤ cL := sq_nonneg _
  let u := torusEmbed L f.toFun
  let Lu := torusEmbed L (f.massiveLap m).toFun
  let LLu := fun y => cL * Lu y
  have hu_m : Measurable u := measurable_torusEmbed L f.measurable
  have hu_bd : ∀ y ∈ unitSquare, |u y| ≤ f.supNorm := fun y _ => abs_torusEmbed_le L f.abs_le_supNorm y
  have hLLu_m : Measurable LLu := (measurable_torusEmbed L (f.massiveLap m).measurable).const_mul cL
  have hLLu_bd : ∀ y ∈ unitSquare, |LLu y| ≤ cL * (f.massiveLap m).supNorm := fun y _ => by
    dsimp only [LLu]; rw [abs_mul, abs_of_nonneg hcL]
    exact mul_le_mul_of_nonneg_left (abs_torusEmbed_le L (f.massiveLap m).abs_le_supNorm y) hcL
  -- Step 1: Finite-cutoff identity via bivariate Wick orthogonality + Fubini
  have hcut : ∀ N : ℕ, ∫ ω, (cL * wickSmeared mL N 3 u ω) * (wickSmeared mL N 1 LLu ω) ^ 3 ∂gffMeasure mL hmL =
      6 * cL * ∫ y in unitSquare, u y * (fourierPartialSum N u y) ^ 3 := fun N => by
    let b : ℤ × ℤ → ℝ := fourierCoeff2D LLu
    let vX : ℝ := ∑ j ∈ box2D N, (b j) ^ 2 * (gffEig mL j)⁻¹
    have hX_eq : ∀ ω, wickSmeared mL N 1 LLu ω = linMode (box2D N) b ω := fun ω => by
      rw [wickSmeared_one_eq_sum mL N hLLu_m (mul_nonneg hcL (f.massiveLap m).supNorm_nonneg) hLLu_bd]
      unfold linMode; exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
    have hpt_y : ∀ y : ℝ × ℝ, ∫ ω, wickPoly 3 (gffVar mL N) (gffCutoff N ω y) * (wickSmeared mL N 1 LLu ω) ^ 3 ∂gffMeasure mL hmL =
        6 * (fourierPartialSum N u y) ^ 3 := fun y => by
      let a : ℤ × ℤ → ℝ := fun j => fourierBasis2D j y
      have hcut_a : ∀ ω, gffCutoff N ω y = linMode (box2D N) a ω := fun ω =>
        Finset.sum_congr rfl fun _ _ => mul_comm _ _
      have hv_a : ∑ j ∈ box2D N, (a j) ^ 2 * (gffEig mL j)⁻¹ = gffVar mL N := by
        rw [Finset.sum_congr rfl fun j _ => (by dsimp [a]; ring : (a j) ^ 2 * (gffEig mL j)⁻¹ = (gffEig mL j)⁻¹ * (fourierBasis2D j y * fourierBasis2D j y)),
          sum_box2D_fourierBasis2D_mul, gffCov_self]
      have hcov_ab : ∑ j ∈ box2D N, a j * b j * (gffEig mL j)⁻¹ = fourierPartialSum N u y := by
        unfold fourierPartialSum; refine Finset.sum_congr rfl fun j _ => ?_
        have hibp := fourierCoeff2D_torusEmbed_massiveLap L R hk m f hf j
        have hcLLu : b j = cL * fourierCoeff2D Lu j := by
          dsimp only [b, fourierCoeff2D, LLu]; rw [← integral_const_mul]; congr 1; ext z; ring
        have hbj : b j = gffEig mL j * fourierCoeff2D u j := by
          rw [hcLLu]; dsimp only [mL, cL, u, Lu] at *; linarith
        rw [hbj]; dsimp only [a]; field_simp [(gffEig_pos hmL j).ne']
      have hdecomp : ∀ ω, wickPoly 3 (gffVar mL N) (gffCutoff N ω y) * (wickSmeared mL N 1 LLu ω) ^ 3 =
          wickPoly 3 (∑ j ∈ box2D N, (a j) ^ 2 * (gffEig mL j)⁻¹) (linMode (box2D N) a ω) *
            wickPoly 3 vX (linMode (box2D N) b ω) +
          (3 * vX) * (wickPoly 3 (∑ j ∈ box2D N, (a j) ^ 2 * (gffEig mL j)⁻¹) (linMode (box2D N) a ω) *
            wickPoly 1 vX (linMode (box2D N) b ω)) := fun ω => by
        rw [hv_a, hcut_a, hX_eq]; simp only [wickPoly_three, wickPoly_one]; ring
      have hi3 : Integrable (fun ω => wickPoly 3 (∑ j ∈ box2D N, (a j) ^ 2 * (gffEig mL j)⁻¹) (linMode (box2D N) a ω) *
          wickPoly 3 vX (linMode (box2D N) b ω)) (gffMeasure mL hmL) := by
        have h1 : MemLp (fun ω => wickPoly 3 (gffVar mL N) (linMode (box2D N) a ω)) 2 (gffMeasure mL hmL) := by
          have := memLp_linMode mL hmL (box2D N) a
          exact ((memLp_pow_of_memLp_all this 3 2 (by simp)).sub ((this 2 (by simp)).const_mul (3 * gffVar mL N))).ae_eq
            (Eventually.of_forall fun ω => by simp [wickPoly_three])
        have h2 : MemLp (fun ω => wickPoly 3 vX (linMode (box2D N) b ω)) 2 (gffMeasure mL hmL) := by
          have := memLp_linMode mL hmL (box2D N) b
          exact ((memLp_pow_of_memLp_all this 3 2 (by simp)).sub ((this 2 (by simp)).const_mul (3 * vX))).ae_eq
            (Eventually.of_forall fun ω => by simp [wickPoly_three])
        rw [hv_a]; exact h1.integrable_mul h2
      have hi1 : Integrable (fun ω => wickPoly 3 (∑ j ∈ box2D N, (a j) ^ 2 * (gffEig mL j)⁻¹) (linMode (box2D N) a ω) *
          wickPoly 1 vX (linMode (box2D N) b ω)) (gffMeasure mL hmL) := by
        have h1 : MemLp (fun ω => wickPoly 3 (gffVar mL N) (linMode (box2D N) a ω)) 2 (gffMeasure mL hmL) := by
          have := memLp_linMode mL hmL (box2D N) a
          exact ((memLp_pow_of_memLp_all this 3 2 (by simp)).sub ((this 2 (by simp)).const_mul (3 * gffVar mL N))).ae_eq
            (Eventually.of_forall fun ω => by simp [wickPoly_three])
        rw [hv_a]; exact h1.integrable_mul (memLp_linMode mL hmL (box2D N) b 2 (by simp))
      rw [show (fun ω => wickPoly 3 (gffVar mL N) (gffCutoff N ω y) * (wickSmeared mL N 1 LLu ω) ^ 3) = _ from funext hdecomp,
        integral_add hi3 (hi1.const_mul _), integral_const_mul,
        integral_wickPoly_linMode_mul mL hmL (box2D N) a b 3 3,
        integral_wickPoly_linMode_mul mL hmL (box2D N) a b 3 1, hcov_ab]
      simp [Nat.factorial]
    -- Fubini on GFFSample × unitSquare
    have hprod_int : Integrable (fun p : GFFSample × (ℝ × ℝ) =>
        wickPoly 3 (gffVar mL N) (gffCutoff N p.1 p.2) * u p.2 * (wickSmeared mL N 1 LLu p.1) ^ 3)
        ((gffMeasure mL hmL).prod (volume.restrict unitSquare)) := by
      obtain ⟨C, hC, hwb⟩ := wickPoly_bound 3 (gffVar mL N)
      let D : GFFSample → ℝ := fun ω => C * (1 + Real.sqrt 2 * ∑ j ∈ box2D N, |ω j|) ^ 3 * f.supNorm * |wickSmeared mL N 1 LLu ω| ^ 3
      have hD_int : Integrable D (gffMeasure mL hmL) := by
        have hsum_m : ∀ q : ℝ≥0∞, q ≠ ∞ → MemLp (fun ω : GFFSample => 1 + Real.sqrt 2 * ∑ j ∈ box2D N, |ω j|) q (gffMeasure mL hmL) := fun q hq =>
          (memLp_const (1 : ℝ)).add (((memLp_finsetSum' (box2D N) fun j _ => (memLp_gff_eval mL hmL j q hq).norm).ae_eq
            (Eventually.of_forall fun ω => by simp [Finset.sum_apply, Real.norm_eq_abs])).const_mul (Real.sqrt 2))
        have h1 := memLp_pow_of_memLp_all hsum_m 3 2 (by simp)
        have h2 := memLp_pow_of_memLp_all (f := fun ω => |wickSmeared mL N 1 LLu ω|)
          (fun q hq => (memLp_wickSmeared mL hmL N 1 hLLu_m (mul_nonneg hcL (f.massiveLap m).supNorm_nonneg) hLLu_bd q hq).norm.ae_eq
            (Eventually.of_forall fun ω => by simp [Real.norm_eq_abs])) 3 2 (by simp)
        exact ((h1.integrable_mul h2).const_mul (C * f.supNorm)).congr (Eventually.of_forall fun ω => by dsimp [D]; ring)
      have hprod_meas : Measurable (fun p : GFFSample × (ℝ × ℝ) =>
          wickPoly 3 (gffVar mL N) (gffCutoff N p.1 p.2) * u p.2 * (wickSmeared mL N 1 LLu p.1) ^ 3) := by
        have hcut_m : Measurable (fun p : GFFSample × (ℝ × ℝ) => gffCutoff N p.1 p.2) :=
          Finset.measurable_sum (box2D N) fun j _ =>
            ((measurable_pi_apply j).comp measurable_fst).mul ((continuous_fourierBasis2D j).measurable.comp measurable_snd)
        have hW1_m : Measurable (wickSmeared mL N 1 LLu) := by
          obtain ⟨I, c, _, he⟩ := isModePoly_wickSmeared mL N 1 hLLu_m (mul_nonneg hcL (f.massiveLap m).supNorm_nonneg) hLLu_bd
          rw [show wickSmeared mL N 1 LLu = fun ω => ∑ α ∈ I, c α * ∏ j : box2D N, (ω j.1) ^ (α j) from funext he]
          exact Finset.measurable_sum I fun β _ =>
            measurable_const.mul (Finset.measurable_prod _ fun j _ => (measurable_pi_apply j.1).pow_const (β j))
        exact ((((continuous_wickPoly 3 _).measurable.comp hcut_m).mul (hu_m.comp measurable_snd)).mul ((hW1_m.comp measurable_fst).pow_const 3))
      have hdom : Integrable (fun p : GFFSample × (ℝ × ℝ) => D p.1 * (1 : ℝ)) ((gffMeasure mL hmL).prod (volume.restrict unitSquare)) :=
        hD_int.mul_prod (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top))
      refine hdom.mono' hprod_meas.aestronglyMeasurable (Eventually.of_forall fun p => ?_)
      rw [mul_one, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow]
      have hcut_bd : |gffCutoff N p.1 p.2| ≤ Real.sqrt 2 * ∑ j ∈ box2D N, |p.1 j| := by
        unfold gffCutoff
        calc |∑ j ∈ box2D N, p.1 j * fourierBasis2D j p.2|
            ≤ ∑ j ∈ box2D N, |p.1 j * fourierBasis2D j p.2| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ j ∈ box2D N, |p.1 j| * Real.sqrt 2 := Finset.sum_le_sum fun j _ => by
              rw [abs_mul]; exact mul_le_mul_of_nonneg_left (abs_fourierBasis2D_le j p.2) (abs_nonneg _)
          _ = Real.sqrt 2 * ∑ j ∈ box2D N, |p.1 j| := by rw [← Finset.sum_mul, mul_comm]
      have hw : |wickPoly 3 (gffVar mL N) (gffCutoff N p.1 p.2)| ≤ C * (1 + Real.sqrt 2 * ∑ j ∈ box2D N, |p.1 j|) ^ 3 :=
        (hwb _).trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 3) hC)
      exact mul_le_mul_of_nonneg_right (mul_le_mul hw (abs_torusEmbed_le L f.abs_le_supNorm p.2) (abs_nonneg _) (by positivity)) (by positivity)
    have hpull : ∫ ω, (cL * wickSmeared mL N 3 u ω) * (wickSmeared mL N 1 LLu ω) ^ 3 ∂gffMeasure mL hmL =
        cL * ∫ ω, (∫ y in unitSquare, wickPoly 3 (gffVar mL N) (gffCutoff N ω y) * u y * (wickSmeared mL N 1 LLu ω) ^ 3) ∂gffMeasure mL hmL := by
      rw [← integral_const_mul]; refine integral_congr_ae (Eventually.of_forall fun ω => ?_)
      dsimp only; unfold wickSmeared; rw [mul_assoc, ← integral_mul_const]
    rw [hpull, integral_integral_swap hprod_int]
    have hinner : ∀ y : ℝ × ℝ, ∫ ω, wickPoly 3 (gffVar mL N) (gffCutoff N ω y) * u y * (wickSmeared mL N 1 LLu ω) ^ 3 ∂gffMeasure mL hmL =
        6 * (u y * (fourierPartialSum N u y) ^ 3) := fun y => by
      have hrew : (fun ω => wickPoly 3 (gffVar mL N) (gffCutoff N ω y) * u y * (wickSmeared mL N 1 LLu ω) ^ 3) =
          fun ω => u y * (wickPoly 3 (gffVar mL N) (gffCutoff N ω y) * (wickSmeared mL N 1 LLu ω) ^ 3) := funext fun _ => by ring
      rw [hrew, integral_const_mul, hpt_y y]; ring
    simp_rw [hinner, integral_const_mul]; ring
  -- Step 2: Pass N → ∞ on both sides!
  have hLHS_lim : Tendsto (fun N => ∫ ω, (cL * wickSmeared mL N 3 u ω) * (wickSmeared mL N 1 LLu ω) ^ 3 ∂gffMeasure mL hmL)
      atTop (nhds (∫ ω, cubicTorusFn k hm f ω * (phiTorusFn k hm (f.massiveLap m) ω) ^ 3 ∂gffMeasure mL hmL)) := by
    have hW3_m : ∀ N, Measurable (fun ω => cL * wickSmeared mL N 3 u ω) := fun N => by
      obtain ⟨I, c, _, he⟩ := isModePoly_wickSmeared mL N 3 hu_m f.supNorm_nonneg hu_bd
      rw [show (fun ω => cL * wickSmeared mL N 3 u ω) = fun ω => cL * ∑ α ∈ I, c α * ∏ j : box2D N, (ω j.1) ^ (α j) from funext fun ω => by rw [he ω]]
      exact measurable_const.mul (Finset.measurable_sum I fun β _ =>
        measurable_const.mul (Finset.measurable_prod _ fun j _ => (measurable_pi_apply j.1).pow_const (β j)))
    have hW1_m : ∀ N, Measurable (fun ω => (wickSmeared mL N 1 LLu ω) ^ 3) := fun N => by
      obtain ⟨I, c, _, he⟩ := isModePoly_wickSmeared mL N 1 hLLu_m (mul_nonneg hcL (f.massiveLap m).supNorm_nonneg) hLLu_bd
      rw [show wickSmeared mL N 1 LLu = fun ω => ∑ α ∈ I, c α * ∏ j : box2D N, (ω j.1) ^ (α j) from funext he]
      exact (Finset.measurable_sum I fun β _ =>
        measurable_const.mul (Finset.measurable_prod _ fun j _ => (measurable_pi_apply j.1).pow_const (β j))).pow_const 3
    have hW3_L2 : Tendsto (fun N => ∫ ω, (cL * wickSmeared mL N 3 u ω - cubicTorusFn k hm f ω) ^ 2 ∂gffMeasure mL hmL) atTop (nhds 0) := by
      have hbd : ∀ N, ∫ ω, (cL * wickSmeared mL N 3 u ω - cubicTorusFn k hm f ω) ^ 2 ∂gffMeasure mL hmL ≤
          cL ^ 2 * (wickConvConst mL 3 * (∫ y in unitSquare, (u y) ^ 2) * ((N : ℝ) + 1)⁻¹) := fun N => by
        have hrew : ∫ ω, (cL * wickSmeared mL N 3 u ω - cubicTorusFn k hm f ω) ^ 2 ∂gffMeasure mL hmL =
            cL ^ 2 * ‖wickSmearedLp mL hmL N 3 hu_m f.supNorm_nonneg hu_bd -
              wickSmearedLimit mL hmL (by omega : 1 ≤ 3) hu_m f.supNorm_nonneg hu_bd‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← integral_const_mul]
          refine integral_congr_ae ?_
          filter_upwards [Lp.coeFn_sub (wickSmearedLp mL hmL N 3 hu_m f.supNorm_nonneg hu_bd)
              (wickSmearedLimit mL hmL (by omega : 1 ≤ 3) hu_m f.supNorm_nonneg hu_bd),
            MemLp.coeFn_toLp (memLp_wickSmeared mL hmL N 3 hu_m f.supNorm_nonneg hu_bd 2 (by simp)),
            wickSmeared3LimitRep_ae_eq mL hmL hu_m f.supNorm_nonneg hu_bd] with ω hsub h1 h2
          rw [hsub, Pi.sub_apply]; dsimp only [wickSmearedLp]; rw [h1, ← h2, RCLike.inner_apply, conj_trivial]
          unfold cubicTorusFn cubicTorus; dsimp only [cL, L, u]; ring
        rw [hrew]; exact mul_le_mul_of_nonneg_left (norm_sq_wickSmearedLp_sub_limit_le mL hmL N (by omega : 1 ≤ 3) hu_m f.supNorm_nonneg hu_bd) (sq_nonneg _)
      refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hbd ?_
      have hinv : Tendsto (fun N : ℕ => ((N : ℝ) + 1)⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      have h1 := ((hinv.const_mul (wickConvConst mL 3 * ∫ y in unitSquare, (u y) ^ 2)).const_mul (cL ^ 2))
      simpa [mul_zero] using h1.congr fun N => by ring
    have hW1_L4 := tendsto_wickSmeared_one_pow_L4 mL hmL hLLu_m (mul_nonneg hcL (f.massiveLap m).supNorm_nonneg) hLLu_bd 3 le_rfl
    have hW1_L2 : Tendsto (fun N => ∫ ω, ((wickSmeared mL N 1 LLu ω) ^ 3 - (phiTorusFn k hm (f.massiveLap m) ω) ^ 3) ^ 2 ∂gffMeasure mL hmL) atTop (nhds 0) := by
      have hbd : ∀ N, ∫ ω, ((wickSmeared mL N 1 LLu ω) ^ 3 - (phiTorusFn k hm (f.massiveLap m) ω) ^ 3) ^ 2 ∂gffMeasure mL hmL ≤
          Real.sqrt (∫ ω, ((wickSmeared mL N 1 LLu ω) ^ 3 - (phiTorusFn k hm (f.massiveLap m) ω) ^ 3) ^ 4 ∂gffMeasure mL hmL) := fun N => by
        have hdm : Measurable (fun ω => ((wickSmeared mL N 1 LLu ω) ^ 3 - (phiTorusFn k hm (f.massiveLap m) ω) ^ 3) ^ 2) :=
          ((hW1_m N).sub ((measurable_phiTorusFn k hm (f.massiveLap m)).pow_const 3)).pow_const 2
        have h4i : Integrable (fun ω => (((wickSmeared mL N 1 LLu ω) ^ 3 - (phiTorusFn k hm (f.massiveLap m) ω) ^ 3) ^ 2) ^ 2) (gffMeasure mL hmL) :=
          (integrable_sub_pow_even 2 (hW1_m N) ((measurable_phiTorusFn k hm (f.massiveLap m)).pow_const 3)
            (memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all
              (memLp_pow_of_memLp_all (memLp_wickSmeared mL hmL N 1 hLLu_m (mul_nonneg hcL (f.massiveLap m).supNorm_nonneg) hLLu_bd) 3) 4 1 (by simp)))
            hW1_L4.1).congr (Eventually.of_forall fun _ => by ring)
        have hcs := integral_mul_cauchy_schwarz (Y := fun _ => (1 : ℝ)) hdm measurable_const h4i (integrable_const _)
        simp only [mul_one, one_pow, integral_const, probReal_univ, smul_eq_mul] at hcs
        rw [← Real.sqrt_sq (integral_nonneg fun _ => sq_nonneg _)]
        exact (Real.sqrt_le_sqrt hcs).trans_eq (by congr 1; exact integral_congr_ae (Eventually.of_forall fun _ => by ring))
      refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) hbd ?_
      unfold phiTorusFn phiTorus
      simpa only [Function.comp_def, Real.sqrt_zero] using (Real.continuous_sqrt.tendsto 0).comp hW1_L4.2
    have hW30_sq : Integrable (fun ω => (cubicTorusFn k hm f ω) ^ 2) (gffMeasure mL hmL) := by
      have hb : Integrable (fun ω => (wickSmeared3LimitRep mL hmL hu_m f.supNorm_nonneg hu_bd ω) ^ 2) (gffMeasure mL hmL) :=
        (Lp.memLp (wickSmearedLimit mL hmL (by omega : 1 ≤ 3) hu_m f.supNorm_nonneg hu_bd)).integrable_sq.congr
          ((wickSmeared3LimitRep_ae_eq mL hmL hu_m f.supNorm_nonneg hu_bd).symm.mono fun ω hω => by simp only [hω])
      exact (hb.const_mul (cL ^ 2)).congr (Eventually.of_forall fun ω => by unfold cubicTorusFn cubicTorus; dsimp only [cL, L]; ring)
    have hW10_sq : Integrable (fun ω => ((phiTorusFn k hm (f.massiveLap m) ω) ^ 3) ^ 2) (gffMeasure mL hmL) :=
      (hW1_L4.1.add (integrable_const (1 : ℝ))).mono' (((measurable_phiTorusFn k hm (f.massiveLap m)).pow_const 3).pow_const 2).aestronglyMeasurable
        (Eventually.of_forall fun ω => by
          rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; dsimp only [Pi.add_apply]
          unfold phiTorusFn phiTorus; dsimp only [mL, L, cL, LLu, Lu]
          have h4 : (((phiSmeared mL hmL hLLu_m (mul_nonneg hcL (f.massiveLap m).supNorm_nonneg) hLLu_bd ω) ^ 3) ^ 2) ^ 2 =
              ((phiSmeared mL hmL hLLu_m (mul_nonneg hcL (f.massiveLap m).supNorm_nonneg) hLLu_bd ω) ^ 3) ^ 4 := by ring
          nlinarith [sq_nonneg (((phiSmeared mL hmL hLLu_m (mul_nonneg hcL (f.massiveLap m).supNorm_nonneg) hLLu_bd ω) ^ 3) ^ 2 - 1), h4])
    exact tendsto_integral_mul_of_L2 hW3_m (measurable_cubicTorusFn k hm f) hW1_m
      ((measurable_phiTorusFn k hm (f.massiveLap m)).pow_const 3)
      (fun N => ((memLp_wickSmeared mL hmL N 3 hu_m f.supNorm_nonneg hu_bd 2 (by simp)).integrable_sq.const_mul (cL ^ 2)).congr
        (Eventually.of_forall fun _ => by ring))
      hW30_sq
      (fun N => memLp_one_iff_integrable.mp (memLp_pow_of_memLp_all
        (memLp_pow_of_memLp_all (memLp_wickSmeared mL hmL N 1 hLLu_m (mul_nonneg hcL (f.massiveLap m).supNorm_nonneg) hLLu_bd) 3) 2 1 (by simp)))
      hW10_sq hW3_L2 hW1_L2
  have hRHS_lim : Tendsto (fun N => 6 * cL * ∫ y in unitSquare, u y * (fourierPartialSum N u y) ^ 3)
      atTop (nhds (6 * cL * ∫ y in unitSquare, (u y) ^ 4)) := by
    obtain ⟨M_u, hMu_nn, hMu_bd⟩ := fourierPartialSum_uniform_bound L R hk m hm f hf
    refine Tendsto.const_mul (6 * cL) ?_
    have hdiff : ∀ N, |(∫ y in unitSquare, u y * (fourierPartialSum N u y) ^ 3) - ∫ y in unitSquare, (u y) ^ 4| ≤
        f.supNorm * (3 * (M_u + f.supNorm) ^ 2) * Real.sqrt (∫ y in unitSquare, (fourierPartialSum N u y - u y) ^ 2) := fun N => by
      have hP_m : Measurable (fourierPartialSum N u) :=
        Finset.measurable_sum (box2D N) fun j _ => (continuous_fourierBasis2D j).measurable.const_mul _
      have hi1 : IntegrableOn (fun y => u y * (fourierPartialSum N u y) ^ 3) unitSquare volume :=
        (integrableOn_const (C := f.supNorm * M_u ^ 3) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
          (hu_m.mul (hP_m.pow_const 3)).aestronglyMeasurable (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_mul, abs_pow]
            exact mul_le_mul (abs_torusEmbed_le L f.abs_le_supNorm y) (pow_le_pow_left₀ (abs_nonneg _) (hMu_bd N y) 3) (by positivity) f.supNorm_nonneg)
      have hi2 : IntegrableOn (fun y => (u y) ^ 4) unitSquare volume :=
        (integrableOn_const (C := f.supNorm ^ 4) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
          (hu_m.pow_const 4).aestronglyMeasurable (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (abs_torusEmbed_le L f.abs_le_supNorm y) 4)
      have hD_m : Measurable (fun y => |fourierPartialSum N u y - u y|) := (hP_m.sub hu_m).abs
      have hD_int : IntegrableOn (fun y => |fourierPartialSum N u y - u y|) unitSquare volume :=
        (integrableOn_const (C := M_u + f.supNorm) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
          hD_m.aestronglyMeasurable (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_abs]; exact (abs_sub _ _).trans (add_le_add (hMu_bd N y) (abs_torusEmbed_le L f.abs_le_supNorm y)))
      have hD2_int : IntegrableOn (fun y => (fourierPartialSum N u y - u y) ^ 2) unitSquare volume :=
        (integrableOn_const (C := (M_u + f.supNorm) ^ 2) (by rw [volume_unitSquare]; exact ENNReal.one_ne_top)).mono'
          ((hP_m.sub hu_m).pow_const 2).aestronglyMeasurable (Eventually.of_forall fun y => by
            rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← sq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans (add_le_add (hMu_bd N y) (abs_torusEmbed_le L f.abs_le_supNorm y))) 2)
      have hcs := integral_mul_cauchy_schwarz (μ := volume.restrict unitSquare) (Y := fun _ => (1 : ℝ))
        hD_m measurable_const (hD2_int.congr (Eventually.of_forall fun _ => (sq_abs _).symm))
        (integrableOn_const (by rw [volume_unitSquare]; exact ENNReal.one_ne_top))
      simp only [mul_one, one_pow, sq_abs, setIntegral_const, Measure.real_def, volume_unitSquare, ENNReal.toReal_one, smul_eq_mul] at hcs
      have hL1 : ∫ y in unitSquare, |fourierPartialSum N u y - u y| ≤ Real.sqrt (∫ y in unitSquare, (fourierPartialSum N u y - u y) ^ 2) := by
        rw [← Real.sqrt_sq (integral_nonneg fun _ => abs_nonneg _)]; exact Real.sqrt_le_sqrt hcs
      rw [← integral_sub hi1 hi2]
      calc |∫ y in unitSquare, (u y * (fourierPartialSum N u y) ^ 3 - (u y) ^ 4)|
          ≤ ∫ y in unitSquare, |u y * (fourierPartialSum N u y) ^ 3 - (u y) ^ 4| := abs_integral_le_integral_abs
        _ ≤ ∫ y in unitSquare, (f.supNorm * (3 * (M_u + f.supNorm) ^ 2)) * |fourierPartialSum N u y - u y| :=
            integral_mono (hi1.sub hi2).abs (hD_int.const_mul _) fun y => by
              dsimp only [Pi.sub_apply]
              have hfac : u y * (fourierPartialSum N u y) ^ 3 - (u y) ^ 4 =
                  u y * (fourierPartialSum N u y - u y) * ((fourierPartialSum N u y) ^ 2 + fourierPartialSum N u y * u y + (u y) ^ 2) := by ring
              rw [hfac, abs_mul, abs_mul]
              have hq : |(fourierPartialSum N u y) ^ 2 + fourierPartialSum N u y * u y + (u y) ^ 2| ≤ 3 * (M_u + f.supNorm) ^ 2 := by
                have h1 : |fourierPartialSum N u y| ≤ M_u + f.supNorm := by linarith [hMu_bd N y, f.supNorm_nonneg]
                have h2 : |u y| ≤ M_u + f.supNorm := by linarith [abs_torusEmbed_le L f.abs_le_supNorm y]
                have ha1 := abs_add_le ((fourierPartialSum N u y) ^ 2 + fourierPartialSum N u y * u y) ((u y) ^ 2)
                have ha2 := abs_add_le ((fourierPartialSum N u y) ^ 2) (fourierPartialSum N u y * u y)
                simp only [abs_pow, abs_mul] at ha1 ha2
                nlinarith [abs_nonneg (fourierPartialSum N u y), abs_nonneg (u y)]
              exact (mul_le_mul (mul_le_mul_of_nonneg_right (abs_torusEmbed_le L f.abs_le_supNorm y) (abs_nonneg _))
                hq (abs_nonneg _) (mul_nonneg f.supNorm_nonneg (abs_nonneg _))).trans_eq (by ring)
        _ = f.supNorm * (3 * (M_u + f.supNorm) ^ 2) * ∫ y in unitSquare, |fourierPartialSum N u y - u y| := integral_const_mul _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left hL1 (by have := f.supNorm_nonneg; positivity)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun N => by simpa [Real.norm_eq_abs] using hdiff N) ?_
    simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using
      ((Real.continuous_sqrt.tendsto 0).comp (tendsto_fourierPartialSum_L2 L R hk f hf)).const_mul (f.supNorm * (3 * (M_u + f.supNorm) ^ 2))
  have heq := tendsto_nhds_unique (hLHS_lim.congr hcut) hRHS_lim
  let f2 : TestFnR2 := ⟨fun x => f.toFun x * f.toFun x, f.contDiff.mul f.contDiff, f.hasCompactSupport.mul_right⟩
  have hf2 : f2.SupportedIn R := fun x hx => by dsimp [f2]; rw [hf x hx]; norm_num
  have h4 := integral_torusEmbed_mul_eq_l2Inner L R hk f2 f2 hf2 hf2
  have hu4 : ∫ y in unitSquare, (u y) ^ 4 = ∫ y in unitSquare, torusEmbed L f2.toFun y * torusEmbed L f2.toFun y :=
    integral_congr_ae (Eventually.of_forall fun y => by unfold u torusEmbed f2; dsimp only; ring)
  have hf4 : TestFnR2.l2Inner f2 f2 = ∫ x : ℝ × ℝ, (f.toFun x) ^ 4 := by
    unfold TestFnR2.l2Inner f2; dsimp only; congr 1; ext x; ring
  change ∫ ω, cubicTorusFn k hm f ω * (phiTorusFn k hm (f.massiveLap m) ω) ^ 3 ∂gffMeasure mL hmL = _
  rw [heq, mul_assoc, hu4, h4, hf4]

/-- **Free Mass-`m` GFF Separation Witness (`phi4R2_nonGaussian_witness`):**
for EVERY `m > 0` and EVERY `lam > 0`, there exists `g₀ : TestFnR2` (`g₀ = smoothBumpR2 1`,
`h₀ = g₀.massiveLap m`) whose infinite-volume interacting correlations obey the `lam > 0` 4-point
Schwinger–Dyson identity while the free mass-`m` GFF on every dyadic torus `T²_{2^k}` (`k ≥ 3`)
has exact `k`-independent correlations violating it (`0 < C₃^free`), showing the limit differs
from the free field of mass `m`. (True strict non-Gaussianity `u₄ = S₄ - 3 S₂² < 0` excluding
every Gaussian covariance is proved in `Phi42DStrictNonGaussian`.) -/
theorem phi4R2_nonGaussian_witness (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) :
    ∃ g₀ : TestFnR2,
      let h₀ := g₀.massiveLap m
      (phi4R2Schwinger m hm lam hlam 4 ![h₀, h₀, h₀, h₀] + 4 * lam * phi4R2Cubic3 m hm lam hlam g₀ h₀ =
        3 * TestFnR2.l2Inner g₀ h₀ * phi4R2Schwinger m hm lam hlam 2 ![h₀, h₀]) ∧
      (∀ k : ℕ, 3 ≤ k →
        let μ₀ := torusGFFMeasure (2 ^ k) (pow2_ge_one k) m hm
        let S₂_free := ∫ ω, (phiTorusFn k hm h₀ ω) ^ 2 ∂μ₀
        let S₄_free := ∫ ω, (phiTorusFn k hm h₀ ω) ^ 4 ∂μ₀
        let C₃_free := ∫ ω, cubicTorusFn k hm g₀ ω * (phiTorusFn k hm h₀ ω) ^ 3 ∂μ₀
        S₄_free = 3 * TestFnR2.l2Inner g₀ h₀ * S₂_free ∧ 0 < C₃_free ∧
        (phi4R2Schwinger m hm lam hlam 2 ![h₀, h₀],
         phi4R2Schwinger m hm lam hlam 4 ![h₀, h₀, h₀, h₀],
         phi4R2Cubic3 m hm lam hlam g₀ h₀) ≠ (S₂_free, S₄_free, C₃_free)) := by
  let g₀ : TestFnR2 := TestFnR2.smoothBumpR2 1
  have hg₀ : g₀.SupportedIn 2 := TestFnR2.smoothBumpR2_supportedIn 1
  have hh₀ : (g₀.massiveLap m).SupportedIn 2 := TestFnR2.massiveLap_supportedIn m hg₀
  refine ⟨g₀, phi4R2_schwinger_dyson_4pt m hm lam hlam g₀ (g₀.massiveLap m), fun k hk3 => ?_⟩
  have hk : 2 * 2 + 2 ≤ 2 ^ k := by have : 2 ^ 3 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk3; omega
  have hsd4 := freeTorus_schwinger_dyson_4pt hk hm g₀ (g₀.massiveLap m) hg₀ hh₀
  have hc3 := freeTorus_cubic3_massiveLap_eq hk hm g₀ hg₀
  have hpow4 : ∀ ω, phiTorusFn k hm (g₀.massiveLap m) ω * (phiTorusFn k hm (g₀.massiveLap m) ω) ^ 3 =
      (phiTorusFn k hm (g₀.massiveLap m) ω) ^ 4 := fun _ => by ring
  simp_rw [hpow4] at hsd4
  have hg4_pos : 0 < ∫ x : ℝ × ℝ, (g₀.toFun x) ^ 4 := by
    let g2 : TestFnR2 := ⟨fun x => g₀.toFun x * g₀.toFun x, g₀.contDiff.mul g₀.contDiff, g₀.hasCompactSupport.mul_right⟩
    have hpos := TestFnR2.l2Inner_self_pos (f := g2) ⟨(0, 0), by
      dsimp [g2, g₀]; rw [TestFnR2.smoothBumpR2_eq_one 1 (by simp) (by simp)]; norm_num⟩
    have heq : TestFnR2.l2Inner g2 g2 = ∫ x : ℝ × ℝ, (g₀.toFun x) ^ 4 := by
      unfold TestFnR2.l2Inner g2; dsimp only; congr 1; ext x; ring
    rwa [← heq]
  have hc3_pos : 0 < ∫ ω, cubicTorusFn k hm g₀ ω * (phiTorusFn k hm (g₀.massiveLap m) ω) ^ 3
      ∂torusGFFMeasure (2 ^ k) (pow2_ge_one k) m hm := by rw [hc3]; positivity
  refine ⟨hsd4, hc3_pos, fun htri => ?_⟩
  have h1 := congrArg Prod.fst htri; have h2 := congrArg (fun p => p.2.1) htri; have h3 := congrArg (fun p => p.2.2) htri
  dsimp only at h1 h2 h3
  have hsd_int := phi4R2_schwinger_dyson_4pt m hm lam hlam g₀ (g₀.massiveLap m)
  rw [h1, h2, h3, hsd4] at hsd_int; nlinarith

end

end EverythingIsALie.Bridge.Phi42D
