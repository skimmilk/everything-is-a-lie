/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.SOEvenConjugacyAndDensity
import EverythingIsALie.CompactLie.Classical.SOEvenHaarSchur
import Mathlib.Analysis.Analytic.IsolatedZeros

/-!
# All-Rank Haar-Measure Weyl Integration and Schur Character Orthogonality for `CompactSO (2 * k)`

Combines all-rank maximal-torus conjugacy, Stone–Weierstrass uniform character density, and
Haar-measure Schur vanishing on `CompactSO (2 * k)` (`D_k`, `k ≥ 2`) to prove:
1. Dominant-weight equivalence `soEvenDomWeight_iff_isSOEvenDom`, regular-locus cancellation
   `soEven_eq_zero_of_weylDenom_mul_eq_zero`, and exact global character identification
   `soEvenClassChar_eq_groupIrrep_trace`: for every `k ≥ 2`, dominant weight `lam : Fin k → ℤ`,
   and `O : CompactSO (2 * k)`,
   `soEvenClassChar k lam O = LinearMap.trace ℂ (soEvenGroupIrrepSpace k lam) (soEvenGroupIrrep k lam O)`.
2. All-rank complex and real Weyl torus integral functionals `soEvenWeylHaar` and
   `soEvenWeylHaarReal` with Weyl group order `|W(D_k)| = 2^{k-1} k!`, character evaluation
   `soEvenWeylHaar_classChar_mul_star` / `soEvenWeylHaar_classChar`, and sup-norm bound
   `norm_soEvenWeylHaar_le`.
3. All-rank (`k ≥ 2`) Mathlib Haar-measure Weyl integration (`compact_soEven_haar_weyl_integration`
   and `compact_soEven_haar_weyl_integration_real`) and Schur character orthonormality
   (`compact_soEven_haar_schur_orthogonality` and `compact_soEven_haar_irrep_char_orthogonality`).

The quotient descent to `CompactPSOEven k = CompactSO (2 * k) ⧸ soEvenCenter k`, concrete
`k = 2, 3, 4` sanity checks, and unified master theorem live in
`CompactPSOEvenHaarWeylIntegration.lean`.
-/

namespace EverythingIsALie.CompactLie
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.Lie
open scoped Matrix BigOperators ENNReal Topology
open MeasureTheory Set
noncomputable section

/-! ### 1. Dominant Weights, Regular-Locus Cancellation, and Global Character Identification -/

/-- Equivalence between the adjacent-inequality dominant weight predicate `SOEvenDomWeight` and
the pairwise predicate `IsSOEvenDom` (`lam 0 ≥ ⋯ ≥ lam (k - 2) ≥ |lam (k - 1)|`). -/
theorem soEvenDomWeight_iff_isSOEvenDom {k : ℕ} (lam : Fin k → ℤ) :
    SOEvenDomWeight k lam ↔ IsSOEvenDom k lam := by
  refine ⟨fun h i j hij => ?_, fun h => ⟨fun i hi => ?_, fun hk => ?_⟩⟩
  · have hk2 : 2 ≤ k := by have := Fin.lt_def.mp hij; have := j.isLt; omega
    have hanti := soEvenDomWeight_antitone h
    by_cases hj : j.1 = k - 1
    · have hj' : j = ⟨k - 1, by omega⟩ := Fin.ext hj
      have hi : i ≤ ⟨k - 2, by omega⟩ := Fin.le_def.mpr (by have := Fin.lt_def.mp hij; dsimp; omega)
      rw [hj']; exact le_trans (h.2 hk2) (hanti hi)
    · have hjle : j ≤ ⟨k - 2, by omega⟩ := Fin.le_def.mpr (by have := j.isLt; dsimp; omega)
      have hj0 : 0 ≤ lam j := le_trans (abs_nonneg _) (le_trans (h.2 hk2) (hanti hjle))
      rw [abs_of_nonneg hj0]; exact hanti hij.le
  · exact le_trans (le_abs_self _) (h i ⟨i.1 + 1, hi⟩ (Nat.lt_succ_self i.1))
  · exact h ⟨k - 2, by omega⟩ ⟨k - 1, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))

lemma soEven_shifted_isDominantD {k : ℕ} {lam : Fin k → ℤ} (hlam : SOEvenDomWeight k lam) :
    IsDominantD k (fun i => lam i + soEvenRhoWeight k i) := by
  have his := (soEvenDomWeight_iff_isSOEvenDom lam).mp hlam
  intro i j hij
  have hle := his i j hij
  have hlt : i.1 < j.1 := hij
  have hjk : j.1 < k := j.isLt
  have hρj : 0 ≤ soEvenRhoWeight k j := by unfold soEvenRhoWeight; omega
  have hρlt : soEvenRhoWeight k j < soEvenRhoWeight k i := by unfold soEvenRhoWeight; omega
  have htri : |lam j + soEvenRhoWeight k j| ≤ |lam j| + |soEvenRhoWeight k j| := abs_add_le _ _
  rw [abs_of_nonneg hρj] at htri
  linarith

lemma soEven_shifted_eq_iff (k : ℕ) (lam₁ lam₂ : Fin k → ℤ) :
    (fun i : Fin k => lam₁ i + soEvenRhoWeight k i) = (fun i : Fin k => lam₂ i + soEvenRhoWeight k i) ↔
      lam₁ = lam₂ :=
  ⟨fun h => funext fun i => by have hi := congrFun h i; omega, fun h => h ▸ rfl⟩

/-- **Regular-Locus Cancellation on `T^k ⊂ CompactSO (2 * k)`:** if `G : (Fin k → ℝ) → ℂ` is
continuous and `soEvenWeylDenom k θ * G θ = 0` everywhere, then `G θ = 0` for all `θ : Fin k → ℝ`. -/
theorem soEven_eq_zero_of_weylDenom_mul_eq_zero (k : ℕ) {G : (Fin k → ℝ) → ℂ} (hG : Continuous G)
    (h0 : ∀ θ, soEvenWeylDenom k θ * G θ = 0) (θ : Fin k → ℝ) : G θ = 0 := by
  by_cases hk : k = 0
  · subst hk
    have h1 : soEvenWeylDenom 0 θ = 1 := by
      unfold soEvenWeylDenom soEvenAlt
      rw [Fintype.sum_eq_single (⟨(1, Fin.elim0), by simp⟩ : EvenSignedPerm 0)
        (fun w hw => absurd (Subtype.ext (Prod.ext (Subsingleton.elim _ _) (Subsingleton.elim _ _))) hw)]
      simp [signedPermSign]
    have hθ := h0 θ; rw [h1, one_mul] at hθ; exact hθ
  have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk
  have hex_ne : ∃ θ₀ : Fin k → ℝ, soEvenWeylDenom k θ₀ ≠ 0 := by
    by_contra hall; push Not at hall
    have horth := soEven_weylAlt_orthogonality k hk1 (soEvenRhoWeight k) (soEvenRhoWeight k)
      (by simpa using soEven_shifted_isDominantD (soEvenDomWeight_zero k))
      (by simpa using soEven_shifted_isDominantD (soEvenDomWeight_zero k))
    have hz : (fun φ : Fin k → ℝ => soEvenAlt k (soEvenRhoWeight k) φ * star (soEvenAlt k (soEvenRhoWeight k) φ)) =
        fun _ => 0 := funext fun φ => by change soEvenWeylDenom k φ * star (soEvenWeylDenom k φ) = 0; rw [hall φ, zero_mul]
    rw [hz, if_pos rfl, torusInt, torusIntegral_zero_fun, mul_zero] at horth
    exact zero_ne_one horth
  obtain ⟨θ₀, hθ₀⟩ := hex_ne
  let v : Fin k → ℝ := θ₀ - θ
  let F : ℂ → ℂ := fun z =>
    ∑ w : EvenSignedPerm k, (signedPermSign w.1 : ℂ) *
      ∏ i : Fin k, Complex.exp ((signedFreq k w.1 (soEvenRhoWeight k) i : ℂ) *
        ((θ i : ℂ) + z * (v i : ℂ)) * Complex.I)
  have hF_real (t : ℝ) : F (t : ℂ) = soEvenWeylDenom k (θ + t • v) := by
    unfold soEvenWeylDenom soEvenAlt
    refine Finset.sum_congr rfl fun w _ => congrArg _ <| Finset.prod_congr rfl fun i _ => by
      congr 1; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
  have hF_an : AnalyticOnNhd ℂ F Set.univ :=
    Finset.analyticOnNhd_fun_sum _ fun w _ => analyticOnNhd_const.mul <|
      Finset.analyticOnNhd_fun_prod _ fun i _ =>
        ((analyticOnNhd_const.mul (analyticOnNhd_const.add (analyticOnNhd_id.mul analyticOnNhd_const))).mul
          analyticOnNhd_const).cexp
  have hF1 : F (1 : ℂ) ≠ 0 := by
    have h1 := hF_real 1
    have hadd : θ + (1 : ℝ) • v = θ₀ := by ext i; simp [v]
    rw [Complex.ofReal_one, hadd] at h1; rwa [h1]
  have hne_nhds : ∀ᶠ z in 𝓝[≠] (0 : ℂ), F z ≠ 0 :=
    ((hF_an 0 trivial).eventually_eq_zero_or_eventually_ne_zero).resolve_left fun hzero =>
      hF1 (hF_an.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ trivial hzero trivial)
  have htend : Filter.Tendsto (fun t : ℝ => (t : ℂ)) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℂ)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa using (Complex.continuous_ofReal.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
      (eventually_nhdsWithin_of_forall fun t (ht : 0 < t) => Complex.ofReal_ne_zero.mpr ht.ne')
  have hG0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), G (θ + t • v) = 0 :=
    (htend.eventually hne_nhds).mono fun t ht => (mul_eq_zero.mp (h0 (θ + t • v))).resolve_left (by rwa [← hF_real t])
  have hc : Continuous (fun t : ℝ => G (θ + t • v)) :=
    hG.comp (continuous_const.add (continuous_id.smul continuous_const))
  exact tendsto_nhds_unique (by simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_const_nhds.congr' (hG0.mono fun _ h => h.symm))

/-- **Exact Global Character Identification on `CompactSO (2 * k)` (`k ≥ 2`):**
for every dominant weight `lam : Fin k → ℤ` and every `O : CompactSO (2 * k)`, the Jacobi–Trudi
class character `soEvenClassChar k lam O` equals `Tr(soEvenGroupIrrep k lam O)`. -/
theorem soEvenClassChar_eq_groupIrrep_trace {k : ℕ} (hk : 2 ≤ k) {lam : Fin k → ℤ}
    (hlam : SOEvenDomWeight k lam) (O : CompactSO (2 * k)) :
    soEvenClassChar k lam O = LinearMap.trace ℂ (soEvenGroupIrrepSpace k lam) (soEvenGroupIrrep k lam O) := by
  have his : IsSOEvenDom k lam := (soEvenDomWeight_iff_isSOEvenDom lam).mp hlam
  have htorus (θ : Fin k → ℝ) :
      soEvenClassChar k lam (soEvenTorus k θ) =
        LinearMap.trace ℂ (soEvenGroupIrrepSpace k lam) (soEvenGroupIrrep k lam (soEvenTorus k θ)) := by
    have hG : Continuous (fun φ : Fin k → ℝ =>
        soEvenClassChar k lam (soEvenTorus k φ) -
          LinearMap.trace ℂ (soEvenGroupIrrepSpace k lam) (soEvenGroupIrrep k lam (soEvenTorus k φ))) :=
      ((continuous_soEvenClassChar k lam).comp (continuous_soEvenTorus k)).sub
        ((continuous_soEvenGroupIrrep_char k lam).comp (continuous_soEvenTorus k))
    refine sub_eq_zero.mp (soEven_eq_zero_of_weylDenom_mul_eq_zero k hG (fun φ => ?_) θ)
    rw [mul_sub, soEvenWeylDenom_mul_soEvenClassChar k lam hlam φ,
      soEvenGroupIrrep_torus_weyl_character hk lam his φ, sub_self]
  obtain ⟨h, θ, hh⟩ := soEven_exists_conj_torus k O
  change soEvenClassChar k lam O = groupChar (soEvenGroupIrrep k lam) O
  rw [← soEvenClassChar_conj k lam h O, ← groupChar_conj (soEvenGroupIrrep k lam) h O, hh]
  exact htorus θ

/-- **All-Rank `CompactSO (2 * k)` Haar Integral of `soEvenClassChar`** (arbitrary bi-invariant
Borel probability measure `μ`). -/
theorem soEven_haar_integral_classChar_measure {k : ℕ} (hk : 2 ≤ k) {lam : Fin k → ℤ}
    (hlam : SOEvenDomWeight k lam)
    (μ : Measure (CompactSO (2 * k))) [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    [IsProbabilityMeasure μ] :
    ∫ O : CompactSO (2 * k), soEvenClassChar k lam O ∂μ = if lam = 0 then (1 : ℂ) else 0 := by
  simp_rw [soEvenClassChar_eq_groupIrrep_trace hk hlam]
  exact soEven_haar_integral_irrep_char hk lam ((soEvenDomWeight_iff_isSOEvenDom lam).mp hlam) μ

/-- **All-Rank `CompactSO (2 * k)` Haar Integral of `soEvenClassChar`** against `soEvenHaarMeasure k`. -/
theorem soEven_haar_integral_classChar {k : ℕ} (hk : 2 ≤ k) {lam : Fin k → ℤ}
    (hlam : SOEvenDomWeight k lam) :
    ∫ O : CompactSO (2 * k), soEvenClassChar k lam O ∂(soEvenHaarMeasure k) =
      if lam = 0 then (1 : ℂ) else 0 :=
  soEven_haar_integral_classChar_measure hk hlam (soEvenHaarMeasure k)

/-! ### 2. All-Rank `SO(2k)` Torus Weyl Integral Functionals (`soEvenWeylHaar` and `soEvenWeylHaarReal`) -/

/-- Iterated `k`-dimensional real torus `intervalIntegral` over `[0, 2π]^k`. -/
def soEvenTorusIntReal : (k : ℕ) → ((Fin k → ℝ) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | k + 1, f => ∫ t in (0 : ℝ)..(2 * Real.pi), soEvenTorusIntReal k (fun v => f (Fin.cons t v))

/-- Normalized `k`-dimensional complex Weyl torus integral on `T^k ⊂ CompactSO (2 * k)`:
`(1 / (2^{k-1} k! · (2π)^k)) ∫_{[0, 2π]^k} g(θ) |Δ_{D_k}(θ)|² dθ`. -/
def soEvenWeylHaar (k : ℕ) (g : (Fin k → ℝ) → ℂ) : ℂ :=
  ((1 : ℂ) / ((2 ^ (k - 1) * k.factorial : ℂ) * (2 * Real.pi : ℂ) ^ k)) *
    torusInt k (fun θ => g θ * ((‖soEvenWeylDenom k θ‖ ^ 2 : ℝ) : ℂ))

/-- Normalized `k`-dimensional real Weyl torus integral on `T^k ⊂ CompactSO (2 * k)`:
`(1 / (2^{k-1} k! · (2π)^k)) ∫_{[0, 2π]^k} g(θ) |Δ_{D_k}(θ)|² dθ`. -/
def soEvenWeylHaarReal (k : ℕ) (g : (Fin k → ℝ) → ℝ) : ℝ :=
  ((1 : ℝ) / ((2 ^ (k - 1) * k.factorial : ℝ) * (2 * Real.pi) ^ k)) *
    soEvenTorusIntReal k (fun θ => g θ * ‖soEvenWeylDenom k θ‖ ^ 2)

private lemma continuous_soEvenWeylDenom (k : ℕ) : Continuous (soEvenWeylDenom k) := by
  unfold soEvenWeylDenom soEvenAlt
  exact continuous_finsetSum _ fun w _ => continuous_const.mul <|
    continuous_finsetProd _ fun i _ =>
      Complex.continuous_exp.comp ((continuous_const.mul (Complex.continuous_ofReal.comp (continuous_apply i))).mul continuous_const)

private lemma continuous_soEvenWeylDensityReal (k : ℕ) : Continuous (fun θ : Fin k → ℝ => ‖soEvenWeylDenom k θ‖ ^ 2) :=
  (continuous_norm.comp (continuous_soEvenWeylDenom k)).pow 2

private lemma continuous_soEvenWeylDensityC (k : ℕ) :
    Continuous (fun θ : Fin k → ℝ => ((‖soEvenWeylDenom k θ‖ ^ 2 : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.comp (continuous_soEvenWeylDensityReal k)

/-- Exact Weyl torus inner product of dominant `SO(2k)` Jacobi–Trudi class characters (`k ≥ 1`). -/
theorem soEvenWeylHaar_classChar_mul_star {k : ℕ} (hk : 1 ≤ k) {lam₁ lam₂ : Fin k → ℤ}
    (h₁ : SOEvenDomWeight k lam₁) (h₂ : SOEvenDomWeight k lam₂) :
    soEvenWeylHaar k (fun θ => soEvenClassChar k lam₁ (soEvenTorus k θ) *
      star (soEvenClassChar k lam₂ (soEvenTorus k θ))) = if lam₁ = lam₂ then (1 : ℂ) else 0 := by
  have hrew (θ : Fin k → ℝ) :
      soEvenClassChar k lam₁ (soEvenTorus k θ) * star (soEvenClassChar k lam₂ (soEvenTorus k θ)) *
        ((‖soEvenWeylDenom k θ‖ ^ 2 : ℝ) : ℂ) =
      soEvenAlt k (fun i => lam₁ i + soEvenRhoWeight k i) θ *
        star (soEvenAlt k (fun i => lam₂ i + soEvenRhoWeight k i) θ) := by
    rw [show ((‖soEvenWeylDenom k θ‖ ^ 2 : ℝ) : ℂ) = soEvenWeylDenom k θ * star (soEvenWeylDenom k θ) by
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow],
      ← soEvenWeylDenom_mul_soEvenClassChar k lam₁ h₁ θ,
      ← soEvenWeylDenom_mul_soEvenClassChar k lam₂ h₂ θ, star_mul']; ring
  unfold soEvenWeylHaar; simp_rw [hrew]
  rw [soEven_weylAlt_orthogonality k hk _ _ (soEven_shifted_isDominantD h₁) (soEven_shifted_isDominantD h₂)]
  simp [soEven_shifted_eq_iff]

/-- Exact Weyl torus integral of every dominant `SO(2k)` Jacobi–Trudi class character (`k ≥ 1`). -/
theorem soEvenWeylHaar_classChar {k : ℕ} (hk : 1 ≤ k) {lam : Fin k → ℤ} (hlam : SOEvenDomWeight k lam) :
    soEvenWeylHaar k (fun θ => soEvenClassChar k lam (soEvenTorus k θ)) = if lam = 0 then (1 : ℂ) else 0 := by
  simpa [soEvenClassChar_zero] using soEvenWeylHaar_classChar_mul_star hk hlam (soEvenDomWeight_zero k)

/-- Normalization of the `k`-dimensional `SO(2k)` Weyl torus integral: `soEvenWeylHaar k 1 = 1`. -/
theorem soEvenWeylHaar_one {k : ℕ} (hk : 1 ≤ k) : soEvenWeylHaar k (fun _ => 1) = 1 := by
  simpa [soEvenClassChar_zero] using soEvenWeylHaar_classChar hk (soEvenDomWeight_zero k)

theorem soEvenWeylHaar_zero (k : ℕ) : soEvenWeylHaar k (fun _ => 0) = 0 := by simp [soEvenWeylHaar, torusInt, torusIntegral_zero_fun]
theorem soEvenWeylHaar_const_mul (k : ℕ) (c : ℂ) (g : (Fin k → ℝ) → ℂ) : soEvenWeylHaar k (fun θ => c * g θ) = c * soEvenWeylHaar k g := by
  unfold soEvenWeylHaar; simp_rw [mul_assoc, torusInt_const_mul]; ring
theorem soEvenWeylHaar_add (k : ℕ) {f g : (Fin k → ℝ) → ℂ} (hf : Continuous f) (hg : Continuous g) :
    soEvenWeylHaar k (fun θ => f θ + g θ) = soEvenWeylHaar k f + soEvenWeylHaar k g := by
  unfold soEvenWeylHaar torusInt; simp_rw [add_mul]
  rw [torusIntegral_add k (f := fun θ => f θ * ((‖soEvenWeylDenom k θ‖ ^ 2 : ℝ) : ℂ))
    (g := fun θ => g θ * ((‖soEvenWeylDenom k θ‖ ^ 2 : ℝ) : ℂ))
    (hf.mul (continuous_soEvenWeylDensityC k)) (hg.mul (continuous_soEvenWeylDensityC k)), mul_add]
theorem soEvenWeylHaar_sub (k : ℕ) {f g : (Fin k → ℝ) → ℂ} (hf : Continuous f) (hg : Continuous g) :
    soEvenWeylHaar k (fun θ => f θ - g θ) = soEvenWeylHaar k f - soEvenWeylHaar k g := by
  rw [show (fun θ => f θ - g θ) = fun θ => f θ + (-1 : ℂ) * g θ from funext fun _ => by ring,
    soEvenWeylHaar_add k (g := fun θ => (-1 : ℂ) * g θ) hf (continuous_const.mul hg), soEvenWeylHaar_const_mul]; ring
theorem soEvenWeylHaar_finset_sum (k : ℕ) {ι : Type*} (S : Finset ι)
    (f : ι → (Fin k → ℝ) → ℂ) (hf : ∀ i ∈ S, Continuous (f i)) :
    soEvenWeylHaar k (fun θ => ∑ i ∈ S, f i θ) = ∑ i ∈ S, soEvenWeylHaar k (f i) := by
  unfold soEvenWeylHaar; simp_rw [Finset.sum_mul]
  rw [torusInt_finsetSum S (fun i θ => f i θ * ((‖soEvenWeylDenom k θ‖ ^ 2 : ℝ) : ℂ))
    (fun i hi => (hf i hi).mul (continuous_soEvenWeylDensityC k)), Finset.mul_sum]

private lemma continuous_finCons_soEven (k : ℕ) : Continuous (fun p : ℝ × (Fin k → ℝ) => (Fin.cons p.1 p.2 : Fin (k + 1) → ℝ)) :=
  continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i
private lemma continuous_soEvenTorusIntReal {X : Type*} [TopologicalSpace X] :
    ∀ (k : ℕ) {F : X → (Fin k → ℝ) → ℝ}, Continuous (Function.uncurry F) → Continuous (fun x => soEvenTorusIntReal k (F x))
  | 0, _, hF => hF.comp (continuous_id.prodMk continuous_const)
  | k + 1, F, hF => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_soEvenTorusIntReal k (F := fun (p : X × ℝ) v => F p.1 (Fin.cons p.2 v)) <|
        hF.comp ((continuous_fst.comp continuous_fst).prodMk ((continuous_finCons_soEven k).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))) 0 (2 * Real.pi)
private lemma soEven_torusInt_ofReal : ∀ (k : ℕ) (w : (Fin k → ℝ) → ℝ), torusInt k (fun θ => (w θ : ℂ)) = ((soEvenTorusIntReal k w : ℝ) : ℂ)
  | 0, _ => rfl
  | k + 1, w => by simp only [torusInt, torusIntegral, soEvenTorusIntReal, soEven_torusInt_ofReal k, intervalIntegral.integral_ofReal]
private lemma soEvenTorusIntReal_const_mul : ∀ (k : ℕ) (c : ℝ) (w : (Fin k → ℝ) → ℝ), soEvenTorusIntReal k (fun θ => c * w θ) = c * soEvenTorusIntReal k w
  | 0, _, _ => rfl
  | k + 1, c, w => by simp only [soEvenTorusIntReal, soEvenTorusIntReal_const_mul k c, intervalIntegral.integral_const_mul]
private lemma norm_soEven_torusInt_le_real : ∀ (k : ℕ) {f : (Fin k → ℝ) → ℂ} {w : (Fin k → ℝ) → ℝ},
    Continuous f → Continuous w → (∀ θ, ‖f θ‖ ≤ w θ) → ‖torusInt k f‖ ≤ soEvenTorusIntReal k w
  | 0, _, _, _, _, hle => hle Fin.elim0
  | k + 1, f, w, hf, hw, hle => by
      have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      have hcf : Continuous (fun t : ℝ => torusInt k (fun v => f (Fin.cons t v))) := continuous_torusIntegral k (hf.comp (continuous_finCons_soEven k))
      have hcw : Continuous (fun t : ℝ => soEvenTorusIntReal k (fun v => w (Fin.cons t v))) := continuous_soEvenTorusIntReal k (hw.comp (continuous_finCons_soEven k))
      calc ‖torusInt (k + 1) f‖
          ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), ‖torusInt k (fun v => f (Fin.cons t v))‖ := intervalIntegral.norm_integral_le_integral_norm h2pi
        _ ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), soEvenTorusIntReal k (fun v => w (Fin.cons t v)) :=
            intervalIntegral.integral_mono_on h2pi ((continuous_norm.comp hcf).intervalIntegrable _ _) (hcw.intervalIntegrable _ _) fun t _ =>
              norm_soEven_torusInt_le_real k (hf.comp ((continuous_finCons_soEven k).comp (continuous_const.prodMk continuous_id)))
                (hw.comp ((continuous_finCons_soEven k).comp (continuous_const.prodMk continuous_id))) fun v => hle (Fin.cons t v)
theorem soEvenWeylHaar_ofReal (k : ℕ) (g : (Fin k → ℝ) → ℝ) : soEvenWeylHaar k (fun θ => (g θ : ℂ)) = ((soEvenWeylHaarReal k g : ℝ) : ℂ) := by
  unfold soEvenWeylHaar soEvenWeylHaarReal; simp_rw [← Complex.ofReal_mul, soEven_torusInt_ofReal]; push_cast; rfl
private lemma soEvenTorusIntReal_weylDensity {k : ℕ} (hk : 1 ≤ k) :
    soEvenTorusIntReal k (fun θ => ‖soEvenWeylDenom k θ‖ ^ 2) = (2 ^ (k - 1) * k.factorial : ℝ) * (2 * Real.pi) ^ k := by
  have h1 := soEvenWeylHaar_one hk; unfold soEvenWeylHaar at h1; simp only [one_mul, soEven_torusInt_ofReal] at h1
  have hden_ne : (2 ^ (k - 1) * k.factorial : ℂ) * (2 * Real.pi : ℂ) ^ k ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero _ two_ne_zero) (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)))
      (pow_ne_zero k (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  have hmul := congrArg (fun z : ℂ => ((2 ^ (k - 1) * k.factorial : ℂ) * (2 * Real.pi : ℂ) ^ k) * z) h1
  rw [← mul_assoc, mul_one_div_cancel hden_ne, one_mul, mul_one] at hmul; exact Complex.ofReal_injective (by exact_mod_cast hmul)
/-- Exact sup-norm bound for `soEvenWeylHaar k` (`k ≥ 1`). -/
theorem norm_soEvenWeylHaar_le {k : ℕ} (hk : 1 ≤ k) {g : (Fin k → ℝ) → ℂ} (hg : Continuous g) {C : ℝ}
    (hbound : ∀ θ, ‖g θ‖ ≤ C) : ‖soEvenWeylHaar k g‖ ≤ C := by
  have hden_pos : (0 : ℝ) < (2 ^ (k - 1) * k.factorial : ℝ) * (2 * Real.pi) ^ k := by
    have hf : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k); positivity
  have hnorm_coeff : ‖(1 : ℂ) / ((2 ^ (k - 1) * k.factorial : ℂ) * (2 * Real.pi : ℂ) ^ k)‖ = ((2 ^ (k - 1) * k.factorial : ℝ) * (2 * Real.pi) ^ k)⁻¹ := by
    rw [show ((2 ^ (k - 1) * k.factorial : ℂ) * (2 * Real.pi : ℂ) ^ k) = (((2 ^ (k - 1) * k.factorial : ℝ) * (2 * Real.pi) ^ k : ℝ) : ℂ) by push_cast; rfl,
      one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
  have hinner : ‖torusInt k (fun θ => g θ * ((‖soEvenWeylDenom k θ‖ ^ 2 : ℝ) : ℂ))‖ ≤ C * ((2 ^ (k - 1) * k.factorial : ℝ) * (2 * Real.pi) ^ k) :=
    (norm_soEven_torusInt_le_real k (f := fun θ => g θ * ((‖soEvenWeylDenom k θ‖ ^ 2 : ℝ) : ℂ))
      (w := fun θ => C * ‖soEvenWeylDenom k θ‖ ^ 2) (hg.mul (continuous_soEvenWeylDensityC k))
      (continuous_const.mul (continuous_soEvenWeylDensityReal k)) fun θ => by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_right (hbound θ) (sq_nonneg _)).trans_eq
      (by rw [soEvenTorusIntReal_const_mul, soEvenTorusIntReal_weylDensity hk])
  calc ‖soEvenWeylHaar k g‖ = ((2 ^ (k - 1) * k.factorial : ℝ) * (2 * Real.pi) ^ k)⁻¹ * ‖torusInt k (fun θ => g θ * ((‖soEvenWeylDenom k θ‖ ^ 2 : ℝ) : ℂ))‖ := by rw [soEvenWeylHaar, norm_mul, hnorm_coeff]
    _ ≤ ((2 ^ (k - 1) * k.factorial : ℝ) * (2 * Real.pi) ^ k)⁻¹ * (C * ((2 ^ (k - 1) * k.factorial : ℝ) * (2 * Real.pi) ^ k)) := mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hden_pos.le)
    _ = C := by field_simp [hden_pos.ne']

/-! ### 3. All-Rank (`k ≥ 2`) Mathlib Haar-Measure Weyl Integration and Schur Orthogonality -/

/-- **All-Rank (`k ≥ 2`) Mathlib Haar-Measure Weyl Integration Formula for `CompactSO (2 * k)`**
(arbitrary bi-invariant Borel probability measure `μ`). -/
theorem compact_soEven_haar_weyl_integration_measure {k : ℕ} (hk : 2 ≤ k)
    (μ : Measure (CompactSO (2 * k))) [Measure.IsMulLeftInvariant μ] [Measure.IsMulRightInvariant μ]
    [IsProbabilityMeasure μ] (f : CompactSO (2 * k) → ℂ) (hcont : Continuous f)
    (hclass : ∀ g h : CompactSO (2 * k), f (h * g * h⁻¹) = f g) :
    ∫ O : CompactSO (2 * k), f O ∂μ = soEvenWeylHaar k (fun θ => f (soEvenTorus k θ)) := by
  have hk1 : 1 ≤ k := by omega
  apply sub_eq_zero.mp; apply norm_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _); rw [zero_add]
  obtain ⟨S, c, happrox⟩ := soEven_class_function_uniform_approx_by_chars hk f hcont hclass (half_pos hε)
  let h : CompactSO (2 * k) → ℂ := fun O => ∑ lam ∈ S, c lam * soEvenClassChar k lam.1 O
  have hterm_cont : ∀ lam ∈ S, Continuous (fun O : CompactSO (2 * k) => c lam * soEvenClassChar k lam.1 O) :=
    fun lam _ => continuous_const.mul (continuous_soEvenClassChar k lam.1)
  have hh_cont : Continuous h := continuous_finsetSum S hterm_cont
  have hf_tor : Continuous (fun θ : Fin k → ℝ => f (soEvenTorus k θ)) := hcont.comp (continuous_soEvenTorus k)
  have hh_tor : Continuous (fun θ : Fin k → ℝ => h (soEvenTorus k θ)) := hh_cont.comp (continuous_soEvenTorus k)
  have h_eq : ∫ O : CompactSO (2 * k), h O ∂μ = soEvenWeylHaar k (fun θ => h (soEvenTorus k θ)) := by
    rw [integral_finsetSum S fun lam hlam => (hterm_cont lam hlam).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      soEvenWeylHaar_finset_sum k S (fun lam θ => c lam * soEvenClassChar k lam.1 (soEvenTorus k θ))
        (fun lam hlam => (hterm_cont lam hlam).comp (continuous_soEvenTorus k))]
    exact Finset.sum_congr rfl fun lam _ => by
      rw [integral_const_mul, soEvenWeylHaar_const_mul,
        soEven_haar_integral_classChar_measure hk lam.2 μ, soEvenWeylHaar_classChar hk1 lam.2]
  have hdiff : (∫ O : CompactSO (2 * k), f O ∂μ) - soEvenWeylHaar k (fun θ => f (soEvenTorus k θ)) =
      (∫ O : CompactSO (2 * k), (f O - h O) ∂μ) -
        soEvenWeylHaar k (fun θ => f (soEvenTorus k θ) - h (soEvenTorus k θ)) := by
    rw [integral_sub (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (hh_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      soEvenWeylHaar_sub k hf_tor hh_tor, h_eq]; ring
  rw [hdiff]
  have hH_le : ‖∫ O : CompactSO (2 * k), (f O - h O) ∂μ‖ ≤ ε / 2 := by
    simpa [probReal_univ] using norm_integral_le_of_norm_le_const (μ := μ)
      (Filter.Eventually.of_forall fun O => (happrox O).le)
  calc ‖(∫ O : CompactSO (2 * k), (f O - h O) ∂μ) -
          soEvenWeylHaar k (fun θ => f (soEvenTorus k θ) - h (soEvenTorus k θ))‖
      ≤ ‖∫ O : CompactSO (2 * k), (f O - h O) ∂μ‖ +
          ‖soEvenWeylHaar k (fun θ => f (soEvenTorus k θ) - h (soEvenTorus k θ))‖ := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add hH_le
        (norm_soEvenWeylHaar_le hk1 (hf_tor.sub hh_tor) fun θ => (happrox (soEvenTorus k θ)).le)
    _ = ε := add_halves ε

/-- **All-Rank (`k ≥ 2`) Mathlib Haar-Measure Weyl Integration Formula for `CompactSO (2 * k)`:**
for every continuous conjugation-invariant `f : CompactSO (2 * k) → ℂ`,
`∫ O, f O ∂(soEvenHaarMeasure k) = soEvenWeylHaar k (fun θ => f (soEvenTorus k θ))`. -/
theorem compact_soEven_haar_weyl_integration {k : ℕ} (hk : 2 ≤ k)
    (f : CompactSO (2 * k) → ℂ) (hcont : Continuous f)
    (hclass : ∀ g h : CompactSO (2 * k), f (h * g * h⁻¹) = f g) :
    ∫ O : CompactSO (2 * k), f O ∂(soEvenHaarMeasure k) = soEvenWeylHaar k (fun θ => f (soEvenTorus k θ)) :=
  compact_soEven_haar_weyl_integration_measure hk (soEvenHaarMeasure k) f hcont hclass

/-- **All-Rank (`k ≥ 2`) Real-Valued Haar-Measure Weyl Integration Formula for `CompactSO (2 * k)`.** -/
theorem compact_soEven_haar_weyl_integration_real {k : ℕ} (hk : 2 ≤ k)
    (f : CompactSO (2 * k) → ℝ) (hcont : Continuous f)
    (hclass : ∀ g h : CompactSO (2 * k), f (h * g * h⁻¹) = f g) :
    ∫ O : CompactSO (2 * k), f O ∂(soEvenHaarMeasure k) = soEvenWeylHaarReal k (fun θ => f (soEvenTorus k θ)) := by
  apply Complex.ofReal_injective
  have hof : ((∫ O : CompactSO (2 * k), f O ∂(soEvenHaarMeasure k) : ℝ) : ℂ) =
      ∫ O : CompactSO (2 * k), (f O : ℂ) ∂(soEvenHaarMeasure k) :=
    (Complex.ofRealCLM.integral_comp_comm
      (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).symm
  rw [hof, compact_soEven_haar_weyl_integration hk (fun O => (f O : ℂ)) (Complex.continuous_ofReal.comp hcont)
    (fun g h => congrArg Complex.ofReal (hclass g h)), soEvenWeylHaar_ofReal]

/-- **All-Rank (`k ≥ 2`) Haar-Measure Schur Character Orthogonality on `CompactSO (2 * k)`**
for Jacobi–Trudi class characters `soEvenClassChar k lam`. -/
theorem compact_soEven_haar_schur_orthogonality {k : ℕ} (hk : 2 ≤ k)
    {lam₁ lam₂ : Fin k → ℤ} (h₁ : SOEvenDomWeight k lam₁) (h₂ : SOEvenDomWeight k lam₂) :
    ∫ O : CompactSO (2 * k), soEvenClassChar k lam₁ O * star (soEvenClassChar k lam₂ O) ∂(soEvenHaarMeasure k) =
      if lam₁ = lam₂ then (1 : ℂ) else 0 := by
  rw [compact_soEven_haar_weyl_integration hk
    (fun O => soEvenClassChar k lam₁ O * star (soEvenClassChar k lam₂ O))
    ((continuous_soEvenClassChar k lam₁).mul (continuous_star.comp (continuous_soEvenClassChar k lam₂)))
    (fun g h => by rw [soEvenClassChar_conj, soEvenClassChar_conj])]
  exact soEvenWeylHaar_classChar_mul_star (by omega) h₁ h₂

/-- **All-Rank (`k ≥ 2`) Haar-Measure Irrep Character Orthogonality on `CompactSO (2 * k)`**
stated directly for `LinearMap.trace ℂ _ (soEvenGroupIrrep k lam O)`. -/
theorem compact_soEven_haar_irrep_char_orthogonality {k : ℕ} (hk : 2 ≤ k)
    {lam₁ lam₂ : Fin k → ℤ} (h₁ : SOEvenDomWeight k lam₁) (h₂ : SOEvenDomWeight k lam₂) :
    ∫ O : CompactSO (2 * k),
      LinearMap.trace ℂ (soEvenGroupIrrepSpace k lam₁) (soEvenGroupIrrep k lam₁ O) *
        star (LinearMap.trace ℂ (soEvenGroupIrrepSpace k lam₂) (soEvenGroupIrrep k lam₂ O)) ∂(soEvenHaarMeasure k) =
      if lam₁ = lam₂ then (1 : ℂ) else 0 := by
  simp_rw [← soEvenClassChar_eq_groupIrrep_trace hk h₁, ← soEvenClassChar_eq_groupIrrep_trace hk h₂]
  exact compact_soEven_haar_schur_orthogonality hk h₁ h₂

/-! ### 4. All-Rank `SO(2k)` Vector, Adjoint, and Chiral Character Bridges -/

/-- Dominant highest weights of the vector `(1, 0, …, 0)`, adjoint `(1, 1, 0, …, 0)` (`k ≥ 3`),
and chiral middle-exterior `⋀^k_+ = (1, …, 1)` and `⋀^k_- = (1, …, 1, -1)` representations of `SO(2k)`. -/
def soEvenVecLam (k : ℕ) : Fin k → ℤ := fun i => if i.1 = 0 then 1 else 0
def soEvenAdjLam (k : ℕ) : Fin k → ℤ := fun i => if i.1 < 2 then 1 else 0
def soEvenChiralPosLam (k : ℕ) : Fin k → ℤ := fun _ => 1
def soEvenChiralNegLam (k : ℕ) : Fin k → ℤ := fun i => if i.1 = k - 1 then -1 else 1

lemma soEvenVecLam_dom (k : ℕ) : SOEvenDomWeight k (soEvenVecLam k) :=
  ⟨fun i hi => by unfold soEvenVecLam; dsimp; split_ifs <;> omega,
   fun hk => by unfold soEvenVecLam; dsimp; split_ifs <;> (simp; try omega)⟩
lemma soEvenAdjLam_dom (k : ℕ) : SOEvenDomWeight k (soEvenAdjLam k) :=
  ⟨fun i hi => by unfold soEvenAdjLam; dsimp; split_ifs <;> omega,
   fun hk => by unfold soEvenAdjLam; dsimp; split_ifs <;> (simp; try omega)⟩
lemma soEvenChiralPosLam_dom (k : ℕ) : SOEvenDomWeight k (soEvenChiralPosLam k) :=
  ⟨fun _ _ => le_refl 1, fun _ => by simp [soEvenChiralPosLam]⟩
lemma soEvenChiralNegLam_dom (k : ℕ) : SOEvenDomWeight k (soEvenChiralNegLam k) :=
  ⟨fun i hi => by unfold soEvenChiralNegLam; dsimp; split_ifs <;> omega,
   fun hk => by unfold soEvenChiralNegLam; dsimp; rw [if_neg (by omega), if_pos rfl]; norm_num⟩
lemma soEvenChiralPosLam_ne_neg {k : ℕ} (hk : 1 ≤ k) : soEvenChiralPosLam k ≠ soEvenChiralNegLam k := fun h => by
  have := congrFun h ⟨k - 1, by omega⟩; simp [soEvenChiralPosLam, soEvenChiralNegLam] at this
lemma soEvenChiralPosLam_even {k : ℕ} (hk : Even k) : Even (∑ i : Fin k, soEvenChiralPosLam k i) := by
  simp only [soEvenChiralPosLam, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  rcases hk with ⟨m, rfl⟩; exact ⟨(m : ℤ), by push_cast; ring⟩
lemma soEvenChiralNegLam_even {k : ℕ} (hk1 : 1 ≤ k) (hk : Even k) : Even (∑ i : Fin k, soEvenChiralNegLam k i) := by
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (⟨k - 1, by omega⟩ : Fin k))]
  have h1 : soEvenChiralNegLam k ⟨k - 1, by omega⟩ = -1 := by simp [soEvenChiralNegLam]
  have h2 : ∑ i ∈ Finset.univ.erase (⟨k - 1, by omega⟩ : Fin k), soEvenChiralNegLam k i = ((k - 1 : ℕ) : ℤ) := by
    rw [Finset.sum_congr rfl (fun i hi => by simp [soEvenChiralNegLam, show i.1 ≠ k - 1 from fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)] : ∀ i ∈ _, _ = (1 : ℤ))]
    simp [Finset.card_erase_of_mem]
  rw [h1, h2]; rcases hk with ⟨m, hm⟩; exact ⟨(m : ℤ) - 1, by omega⟩
lemma soEvenAdjLam_even {k : ℕ} (hk : 2 ≤ k) : Even (∑ i : Fin k, soEvenAdjLam k i) := by
  have h01 : (⟨0, by omega⟩ : Fin k) ≠ ⟨1, by omega⟩ := by simp [Fin.ext_iff]
  rw [← Finset.sum_subset (Finset.subset_univ ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin k)))
    (fun i _ hi => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
                      have h0 : i.1 ≠ 0 := fun h => hi.1 (Fin.ext h); have h1 : i.1 ≠ 1 := fun h => hi.2 (Fin.ext h)
                      simp [soEvenAdjLam, show ¬ i.1 < 2 by omega]),
    Finset.sum_pair h01]
  exact ⟨1, by simp [soEvenAdjLam]⟩

/-- All-rank (`k ≥ 2`) vector character identification: `soEvenClassChar k (soEvenVecLam k) O = Tr(O)`. -/
theorem soEvenClassChar_vec {k : ℕ} (hk : 2 ≤ k) (O : CompactSO (2 * k)) :
    soEvenClassChar k (soEvenVecLam k) O = (O.1.1.trace : ℂ) := by
  have htr_conj (h g : CompactSO (2 * k)) : ((h * g * h⁻¹).1.1.trace : ℂ) = (g.1.1.trace : ℂ) := by
    change ((h.1.1 * g.1.1 * h.1.1ᵀ).trace : ℂ) = _; rw [Matrix.trace_mul_cycle, orth_T_mul h.1, Matrix.one_mul]
  have htr_cont : Continuous (fun g : CompactSO (2 * k) => (g.1.1.trace : ℂ)) :=
    Complex.continuous_ofReal.comp <| continuous_finsetSum _ fun i _ =>
      (continuous_apply i).comp ((continuous_apply i).comp (continuous_compactSO_val (2 * k)))
  have htorus (θ : Fin k → ℝ) : soEvenClassChar k (soEvenVecLam k) (soEvenTorus k θ) = ((soEvenTorus k θ).1.1.trace : ℂ) := by
    have hG : Continuous (fun φ : Fin k → ℝ => soEvenClassChar k (soEvenVecLam k) (soEvenTorus k φ) - ((soEvenTorus k φ).1.1.trace : ℂ)) :=
      ((continuous_soEvenClassChar k _).comp (continuous_soEvenTorus k)).sub (htr_cont.comp (continuous_soEvenTorus k))
    refine sub_eq_zero.mp (soEven_eq_zero_of_weylDenom_mul_eq_zero k hG (fun φ => ?_) θ)
    have hw : (fun i : Fin k => soEvenVecLam k i + soEvenRhoWeight k i) = soEvenVecWeight k := funext fun i => by
      unfold soEvenVecLam soEvenRhoWeight soEvenVecWeight; split_ifs <;> omega
    have hbr := soEven_vec_weylAlt_bridge k hk φ; rw [char_soVecGroupRep] at hbr
    rw [mul_sub, soEvenWeylDenom_mul_soEvenClassChar k _ (soEvenVecLam_dom k) φ, hw, hbr, sub_self]
  obtain ⟨h, θ, hh⟩ := soEven_exists_conj_torus k O
  rw [← soEvenClassChar_conj k _ h O, ← htr_conj h O, hh]; exact htorus θ

private lemma two_mul_elemSymm_two {α : Type*} [DecidableEq α] (S : Finset α) (x : α → ℂ) :
    2 * soFinsetElemSymm S x 2 = (∑ a ∈ S, x a) ^ 2 - ∑ a ∈ S, x a ^ 2 := by
  induction S using Finset.induction with
  | empty => rw [soFinsetElemSymm, Finset.powersetCard_eq_empty.mpr (by simp)]; simp
  | insert a s ha ih =>
      have he1 : soFinsetElemSymm s x 1 = ∑ b ∈ s, x b := by unfold soFinsetElemSymm; rw [Finset.powersetCard_one, Finset.sum_map]; simp
      rw [soFinsetElemSymm_insert ha x 1, mul_add, ih, he1, Finset.sum_insert ha, Finset.sum_insert ha]; ring

private lemma soBlockAppend_mul_even {m n : ℕ} (A₁ A₂ : CompactSO m) (B₁ B₂ : CompactSO n) :
    soBlockAppend A₁ B₁ * soBlockAppend A₂ B₂ = soBlockAppend (A₁ * A₂) (B₁ * B₂) :=
  Subtype.ext <| Subtype.ext <| by
    change Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv (Matrix.fromBlocks A₁.1.1 0 0 B₁.1.1) *
      Matrix.reindexAlgEquiv ℝ ℝ finSumFinEquiv (Matrix.fromBlocks A₂.1.1 0 0 B₂.1.1) = _
    rw [← map_mul, Matrix.fromBlocks_multiply]; simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]; rfl

private lemma soEvenTorus_sq_even : ∀ (k : ℕ) (θ : Fin k → ℝ),
    soEvenTorus k θ * soEvenTorus k θ = soEvenTorus k (fun i => 2 * θ i)
  | 0, _ => by simp [soEvenTorus]
  | k + 1, θ => by
      have hrot (t : ℝ) : rot2SO t * rot2SO t = rot2SO (2 * t) := Subtype.ext <| Subtype.ext <| by
        change (rot2SO t).1.1 * (rot2SO t).1.1 = (rot2SO (2 * t)).1.1
        ext i j; fin_cases i <;> fin_cases j <;>
          simp [rot2SO, Matrix.mul_apply, Fin.sum_univ_two, Real.cos_two_mul', Real.sin_two_mul] <;> ring
      rw [soEvenTorus, soEvenTorus, soBlockAppend_mul_even, soEvenTorus_sq_even k, hrot]; rfl

lemma soEvenElemSymmNat_two_eq_adj {k : ℕ} (O : CompactSO (2 * k)) :
    soEvenElemSymmNat k O 2 = ((LinearMap.trace ℝ (soAdjSpace (2 * k)) (soAdjGroupRep (2 * k) O) : ℝ) : ℂ) := by
  obtain ⟨h, θ, hh⟩ := soEven_exists_conj_torus k O
  have hadj_conj : LinearMap.trace ℝ (soAdjSpace (2 * k)) (soAdjGroupRep (2 * k) (h * O * h⁻¹)) =
      LinearMap.trace ℝ (soAdjSpace (2 * k)) (soAdjGroupRep (2 * k) O) := by
    rw [(soAdjGroupRep (2 * k)).map_mul, (soAdjGroupRep (2 * k)).map_mul, LinearMap.trace_mul_cycle,
      ← (soAdjGroupRep (2 * k)).map_mul, inv_mul_cancel, (soAdjGroupRep (2 * k)).map_one, one_mul]
  rw [← soEvenElemSymmNat_conj k h O 2, ← hadj_conj, hh, char_soAdjGroupRep, soEvenElemSymmNat_torus]
  have hsum1 : ∑ a : SOEvenEigIdx k, soEvenEigVal k θ a = ((soEvenTorus k θ).1.1.trace : ℂ) := by
    have ht := soEvenTorus_trace k θ; rw [char_soVecGroupRep] at ht; rw [ht]
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]; rfl
  have hsq : (soEvenTorus k θ).1.1 * (soEvenTorus k θ).1.1 = (soEvenTorus k (fun i => 2 * θ i)).1.1 :=
    congrArg (fun g : CompactSO (2 * k) => g.1.1) (soEvenTorus_sq_even k θ)
  have hsum2 : ∑ a : SOEvenEigIdx k, soEvenEigVal k θ a ^ 2 = (((soEvenTorus k θ).1.1 * (soEvenTorus k θ).1.1).trace : ℂ) := by
    have ht2 := soEvenTorus_trace k (fun i => 2 * θ i); rw [char_soVecGroupRep] at ht2; rw [hsq, ht2]
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [soEvenEigVal]; rw [sq, sq, eSO_mul, eSO_mul]; congr 1 <;> (unfold eSO; congr 1; push_cast; ring)
  have h2 := two_mul_elemSymm_two (Finset.univ : Finset (SOEvenEigIdx k)) (soEvenEigVal k θ)
  rw [hsum1, hsum2] at h2; rw [Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_ofNat]
  linear_combination h2 / 2

/-- All-rank (`k ≥ 2`) identification of the symmetrized `(1, 1, 0, …, 0)` determinant with `Tr(Ad_O)`. -/
theorem soEvenSymChar_adj {k : ℕ} (hk : 2 ≤ k) (O : CompactSO (2 * k)) :
    soEvenSymChar k (fun i => if i.1 < 2 then 1 else 0) O =
      ((LinearMap.trace ℝ (soAdjSpace (2 * k)) (soAdjGroupRep (2 * k) O) : ℝ) : ℂ) := by
  rw [← soEvenElemSymmNat_two_eq_adj O]
  let μ : Fin k → ℕ := fun i => if i.1 < 2 then 1 else 0
  let M : Matrix (Fin k) (Fin k) ℂ := Matrix.of fun i j =>
    soEvenCompleteHomogInt k O ((μ i : ℤ) - (i.1 : ℤ) + (j.1 : ℤ)) -
    soEvenCompleteHomogInt k O ((μ i : ℤ) - (i.1 : ℤ) - (j.1 : ℤ) - 2)
  let b : Fin k → ℕ := fun i => if i.1 < 2 then 0 else i.1
  have hbt : M.BlockTriangular b := fun i j hij => by
    have hi2 : ¬ i.1 < 2 := by dsimp [b] at hij; split_ifs at hij <;> omega
    have hji : j.1 < i.1 := by dsimp [b] at hij; split_ifs at hij <;> omega
    simp only [M, Matrix.of_apply, μ, hi2, ↓reduceIte, Nat.cast_zero, soEvenCompleteHomogInt,
      if_neg (by omega : ¬ (0 : ℤ) ≤ 0 - (i.1 : ℤ) + (j.1 : ℤ)),
      if_neg (by omega : ¬ (0 : ℤ) ≤ 0 - (i.1 : ℤ) - (j.1 : ℤ) - 2), sub_self]
  change M.det = soEvenElemSymmNat k O 2; rw [Matrix.BlockTriangular.det hbt]
  have h0mem : (0 : ℕ) ∈ Finset.univ.image b := Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, by simp [b]⟩
  rw [← Finset.mul_prod_erase _ _ h0mem]
  have hrest : ∏ m ∈ (Finset.univ.image b).erase 0, (M.toSquareBlock b m).det = 1 :=
    Finset.prod_eq_one fun m hm => by
      obtain ⟨i₀, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_erase.mp hm).2
      have hi₀ : ¬ i₀.1 < 2 := fun h => by have hne := (Finset.mem_erase.mp hm).1; dsimp [b] at hne; rw [if_pos h] at hne; exact hne rfl
      let _ : Unique {i : Fin k // b i = b i₀} :=
        ⟨⟨⟨i₀, rfl⟩⟩, fun ⟨j, hj⟩ => Subtype.ext (Fin.ext (by dsimp [b] at hj; split_ifs at hj <;> omega))⟩
      rw [Matrix.det_unique]; change M i₀ i₀ = 1
      simp only [M, Matrix.of_apply, μ, hi₀, ↓reduceIte, Nat.cast_zero, soEvenCompleteHomogInt,
        show (0 : ℤ) - (i₀.1 : ℤ) + (i₀.1 : ℤ) = 0 by ring, le_refl, ↓reduceIte, Int.toNat_zero, soEvenCompleteHomog,
        if_neg (by omega : ¬ (0 : ℤ) ≤ 0 - (i₀.1 : ℤ) - (i₀.1 : ℤ) - 2), sub_zero]
  rw [hrest, mul_one]
  let e2 : Fin 2 ≃ {i : Fin k // b i = 0} :=
    { toFun := fun r => ⟨⟨r.1, by omega⟩, by dsimp [b]; rw [if_pos r.isLt]⟩
      invFun := fun i => ⟨i.1.1, by have h := i.2; dsimp [b] at h; split_ifs at h with hlt; exact hlt; omega⟩
      left_inv := fun _ => Fin.ext rfl
      right_inv := fun _ => Subtype.ext (Fin.ext rfl) }
  rw [← Matrix.det_reindex_self e2.symm, show (M.toSquareBlock b 0).reindex e2.symm e2.symm =
    Matrix.of (fun r c : Fin 2 => M ⟨r.1, by omega⟩ ⟨c.1, by omega⟩) from rfl, Matrix.det_fin_two]
  have hh0 : soEvenCompleteHomog k O 0 = 1 := by simp [soEvenCompleteHomog]
  have hh1 : soEvenCompleteHomog k O 1 = soEvenElemSymmNat k O 1 := by
    unfold soEvenCompleteHomog; rw [Fin.sum_univ_one]; simp [hh0]
  have hh2 : soEvenCompleteHomog k O 2 = soEvenElemSymmNat k O 1 ^ 2 - soEvenElemSymmNat k O 2 := by
    unfold soEvenCompleteHomog; rw [Fin.sum_univ_two]; simp [hh0, hh1]; ring
  simp only [M, Matrix.of_apply, μ, Fin.val_zero, Fin.val_one, show 0 < 2 by decide, show 1 < 2 by decide,
    ↓reduceIte, Nat.cast_one, Nat.cast_zero, soEvenCompleteHomogInt]
  norm_num; simp only [show (2 : ℤ).toNat = 2 by decide, hh0, hh1, hh2]; ring

/-- For `k ≥ 3`, the adjoint representation of `CompactSO (2 * k)` is irreducible with highest weight `soEvenAdjLam k`. -/
theorem soEvenClassChar_adj {k : ℕ} (hk : 3 ≤ k) (O : CompactSO (2 * k)) :
    soEvenClassChar k (soEvenAdjLam k) O =
      ((LinearMap.trace ℝ (soAdjSpace (2 * k)) (soAdjGroupRep (2 * k) O) : ℝ) : ℂ) := by
  have hlast : soEvenAdjLam k ⟨k - 1, by omega⟩ = 0 := by simp [soEvenAdjLam, show ¬ k - 1 < 2 by omega]
  have hμ : (fun i : Fin k => (|soEvenAdjLam k i|).toNat) = fun i => if i.1 < 2 then 1 else 0 := funext fun i => by
    unfold soEvenAdjLam; split_ifs <;> decide
  unfold soEvenClassChar
  rw [dif_neg (by omega : k ≠ 0), if_pos hlast, hμ]
  exact soEvenSymChar_adj (by omega) O

/-- For `k = 2` (`SO(4)`), the adjoint representation splits as the two chiral 3D irreps `3_+ ⊕ 3_-`. -/
theorem soEven4_adj_split (O : CompactSO 4) :
    soEvenClassChar 2 (soEvenChiralPosLam 2) O + soEvenClassChar 2 (soEvenChiralNegLam 2) O =
      ((LinearMap.trace ℝ (soAdjSpace 4) (soAdjGroupRep 4 O) : ℝ) : ℂ) := by
  have h1 : (fun i : Fin 2 => (|(1 : ℤ)|).toNat) = fun i : Fin 2 => if i.1 < 2 then 1 else 0 :=
    funext fun i => by fin_cases i <;> decide
  have h2 : (fun i : Fin 2 => (|if i.1 = 1 then (-1 : ℤ) else 1|).toNat) = fun i : Fin 2 => if i.1 < 2 then 1 else 0 :=
    funext fun i => by fin_cases i <;> decide
  have h3 : (fun _ : Fin 2 => (|(1 : ℤ)|).toNat - 1) = (0 : Fin 2 → ℕ) := funext fun i => by fin_cases i <;> decide
  have h4 : (fun i : Fin 2 => (|if i.1 = 1 then (-1 : ℤ) else 1|).toNat - 1) = (0 : Fin 2 → ℕ) :=
    funext fun i => by fin_cases i <;> decide
  unfold soEvenClassChar
  simp only [OfNat.ofNat_ne_zero, ↓reduceDIte, soEvenChiralPosLam, soEvenChiralNegLam, ↓reduceIte,
    one_ne_zero, neg_eq_zero, zero_lt_one, show ¬ (0 : ℤ) < -1 by omega]
  rw [h1, h2, h3, h4, ← soEvenSymChar_adj (k := 2) (by omega) O]; ring

end
end EverythingIsALie.CompactLie