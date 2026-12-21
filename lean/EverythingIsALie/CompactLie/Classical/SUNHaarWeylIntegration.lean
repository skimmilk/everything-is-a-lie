/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.CompactLie.Classical.SUNConjugacyAndDensity
import EverythingIsALie.CompactLie.Classical.SUNGroupIrrepsAndHaarSchur

/-!
# All-`N` Haar-Measure Weyl Integration Formula and Schur Character Orthogonality for `CompactSU N`

Combines maximal-torus conjugacy, Stone–Weierstrass uniform Schur density, and Haar-measure
character averaging on `CompactSU N` (`N ≥ 2`) to prove:
1. **Exact Global Character Match (`suNSchurClassFn_eq_irrep_char`):**
   for every `N ≥ 2`, dominant partition `lam`, and `U ∈ CompactSU N`, the Jacobi–Trudi Schur
   class function equals the trace of `suNGroupIrrep`.
2. **All-`N` Torus Weyl Integral Functional (`suNWeylIntegral`):**
   linearity, normalization (`suNWeylIntegral_one`), Schur evaluation, and exact sup-norm bound.
3. **All-`N` (`N ≥ 2`) Mathlib Haar-Measure Weyl Integration Formula (`compactSUN_haar_weyl_integration`):**
   `∫ U, f U ∂(suNHaarMeasure N) = (1 / (N! (2π)^{N-1})) ∫_{[0, 2π]^{N-1}} f(suNTorus N θ) |Δ_N(θ)|² dθ`
   for every continuous class function `f : CompactSU N → ℂ`.
4. **All-`N` (`N ≥ 2`) Haar-Measure Schur Character Orthogonality:**
   orthonormality of both `suNSchurClassFn` and `suNGroupIrrep` characters under `suNHaarMeasure N`.
5. **All-`N` Concrete Corollaries, `N = 2, 3, 4, 5` Sanity Checks, and Master Theorem.**
-/

namespace EverythingIsALie.CompactLie
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras
open EverythingIsALie.Lie
open scoped Matrix BigOperators Topology
open MeasureTheory
noncomputable section

/-! ### 1. Regular-Locus Extension, Global Character Match, and Schur Haar Integrals -/

private lemma suNTorusDiag_eq' (N : ℕ) (θ : Fin (N - 1) → ℝ) (i : Fin N) :
    suNTorusDiag N θ i = Complex.exp ((suNAngle N θ i : ℂ) * Complex.I) := by
  change Complex.exp (((1 : ℤ) : ℂ) * (suNAngle N θ i : ℂ) * Complex.I) = _; simp

private lemma suNTorusDiag_ne_zero' (N : ℕ) (θ : Fin (N - 1) → ℝ) (i : Fin N) :
    suNTorusDiag N θ i ≠ 0 := by rw [suNTorusDiag_eq']; exact Complex.exp_ne_zero _

private lemma continuous_suNTorusDiag' (N : ℕ) (i : Fin N) :
    Continuous (fun θ : Fin (N - 1) → ℝ => suNTorusDiag N θ i) := by
  simp_rw [suNTorusDiag_eq']
  refine Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp ?_).mul continuous_const)
  unfold suNAngle
  exact if h : i.1 < N - 1 then by simp only [h, ↓reduceDIte]; exact continuous_apply (⟨i.1, h⟩ : Fin (N - 1))
    else by simp only [h, ↓reduceDIte]; exact (continuous_finsetSum _ fun j _ => continuous_apply j).neg

private lemma eq_zero_of_suNWeylDenom_mul_eq_zero' {N : ℕ} (hN : 2 ≤ N)
    {G : (Fin (N - 1) → ℝ) → ℂ} (hG : Continuous G)
    (h0 : ∀ θ, suNWeylDenom N θ * G θ = 0) (θ : Fin (N - 1) → ℝ) : G θ = 0 := by
  let v : Fin (N - 1) → ℝ := fun j => (j.1 + 1 : ℝ)
  have hv_inj : Function.Injective (suNAngle N v) := fun i j hij => by
    have hsum : (0 : ℝ) ≤ ∑ k : Fin (N - 1), ((k.1 : ℝ) + 1) := Finset.sum_nonneg fun _ _ => by positivity
    unfold suNAngle at hij; by_cases hi : i.1 < N - 1 <;> by_cases hj : j.1 < N - 1
    · simp only [hi, hj, ↓reduceDIte, v] at hij; exact Fin.ext (by exact_mod_cast add_right_cancel hij)
    · simp only [hi, hj, ↓reduceDIte, v] at hij; linarith [show (0 : ℝ) < (i.1 : ℝ) + 1 by positivity]
    · simp only [hi, hj, ↓reduceDIte, v] at hij; linarith [show (0 : ℝ) < (j.1 : ℝ) + 1 by positivity]
    · exact Fin.ext (by omega)
  have hpair : ∀ p : Fin N × Fin N, p.1 < p.2 →
      ∀ᶠ t in 𝓝[>] (0 : ℝ), suNTorusDiag N (θ + t • v) p.1 ≠ suNTorusDiag N (θ + t • v) p.2 := fun ⟨i, j⟩ hij => by
    have hcont_t : Continuous (fun t : ℝ => suNTorusDiag N (θ + t • v) i - suNTorusDiag N (θ + t • v) j) :=
      ((continuous_suNTorusDiag' N i).sub (continuous_suNTorusDiag' N j)).comp (continuous_const.add (continuous_id.smul continuous_const))
    by_cases heq0 : suNTorusDiag N θ i = suNTorusDiag N θ j
    · let b : ℝ := suNAngle N v i - suNAngle N v j
      have hb_ne : b ≠ 0 := sub_ne_zero.mpr fun h => (ne_of_lt hij) (hv_inj h)
      filter_upwards [Ioo_mem_nhdsGT (div_pos (by positivity) (abs_pos.mpr hb_ne) : 0 < 2 * Real.pi / |b|)] with t ht hdiag
      have hfac (k : Fin N) : suNTorusDiag N (θ + t • v) k = suNTorusDiag N θ k * Complex.exp ((t * suNAngle N v k : ℝ) * Complex.I) := by
        rw [suNTorusDiag_eq', suNTorusDiag_eq', ← Complex.exp_add]; congr 1; unfold suNAngle
        exact if hk : k.1 < N - 1 then by simp [hk, Pi.add_apply, Pi.smul_apply]; ring
        else by simp [hk, Pi.add_apply, Pi.smul_apply, Finset.sum_add_distrib, Finset.mul_sum]; ring
      rw [hfac i, hfac j, heq0] at hdiag
      obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.mp (mul_right_cancel₀ (Complex.exp_ne_zero _) <| by
        rw [← Complex.exp_add, one_mul, ← mul_left_cancel₀ (suNTorusDiag_ne_zero' N θ j) hdiag]
        congr 1; simp only [b]; push_cast; ring : Complex.exp ((t * b : ℝ) * Complex.I) = 1)
      have hreal : t * b = (m : ℝ) * (2 * Real.pi) := by
        have hC : ((t * b : ℝ) : ℂ) = (((m : ℝ) * (2 * Real.pi) : ℝ) : ℂ) :=
          mul_right_cancel₀ Complex.I_ne_zero (by push_cast at hm ⊢; linear_combination hm)
        exact_mod_cast hC
      have hm_ge : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs (fun hm0 => by rw [hm0, Int.cast_zero, zero_mul] at hreal; exact mul_ne_zero ht.1.ne' hb_ne hreal)
      have habs_lt : |t * b| < 2 * Real.pi := by rw [abs_mul, abs_of_pos ht.1]; exact (lt_div_iff₀ (abs_pos.mpr hb_ne)).mp ht.2
      have habs_ge : 2 * Real.pi ≤ |t * b| := by rw [hreal, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)]; nlinarith [Real.pi_pos]
      linarith
    · have hne0 : suNTorusDiag N (θ + (0 : ℝ) • v) i - suNTorusDiag N (θ + (0 : ℝ) • v) j ≠ 0 := by simpa [sub_ne_zero] using heq0
      filter_upwards [nhdsWithin_le_nhds (hcont_t.continuousAt.eventually_ne hne0)] with t ht; exact sub_ne_zero.mp ht
  have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), suNWeylDenom N (θ + t • v) ≠ 0 := by
    have hfin : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ p : Fin N × Fin N, p.1 < p.2 → suNTorusDiag N (θ + t • v) p.1 ≠ suNTorusDiag N (θ + t • v) p.2 :=
      Filter.eventually_all.mpr fun p => if hp : p.1 < p.2 then (hpair p hp).mono fun _ ht _ => ht else Filter.Eventually.of_forall fun _ h => absurd h hp
    filter_upwards [hfin] with t ht; rw [suNWeylDenom_eq_vandermonde]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => sub_ne_zero.mpr (ht (i, j) (Finset.mem_filter.mp hj).2)
  have hG0 : ∀ᶠ t in 𝓝[>] (0 : ℝ), G (θ + t • v) = 0 := hall.mono fun t ht => (mul_eq_zero.mp (h0 (θ + t • v))).resolve_left ht
  have hc : Continuous (fun t : ℝ => G (θ + t • v)) := hG.comp (continuous_const.add (continuous_id.smul continuous_const))
  exact tendsto_nhds_unique (by simpa using (hc.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds) (tendsto_const_nhds.congr' (hG0.mono fun _ h => h.symm))

/-- **Exact Global Character Match on `CompactSU N` (`N ≥ 2`):** for every dominant partition `lam`
and every `U : CompactSU N`, the Jacobi–Trudi Schur class function equals the trace of the
irreducible group representation `suNGroupIrrep N hN lam hlam`. -/
theorem suNSchurClassFn_eq_irrep_char {N : ℕ} (hN : 2 ≤ N)
    (lam : Fin N → ℕ) (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0) (U : CompactSU N) :
    suNSchurClassFn N hN lam U = LinearMap.trace ℂ _ (suNGroupIrrep N hN lam hlam U) := by
  have htorus (θ : Fin (N - 1) → ℝ) :
      suNSchurClassFn N hN lam (suNTorus N θ) = groupChar (suNGroupIrrep N hN lam hlam) (suNTorus N θ) := by
    have hG : Continuous (fun φ : Fin (N - 1) → ℝ =>
        suNSchurClassFn N hN lam (suNTorus N φ) - groupChar (suNGroupIrrep N hN lam hlam) (suNTorus N φ)) :=
      ((continuous_suNSchurClassFn hN lam).comp (continuous_suNTorus N)).sub
        ((continuous_suNGroupIrrep_char N hN lam hlam).comp (continuous_suNTorus N))
    refine sub_eq_zero.mp (eq_zero_of_suNWeylDenom_mul_eq_zero' hN hG (fun φ => ?_) θ)
    rw [mul_sub, suNWeylDenom_mul_suNSchurClassFn hN lam φ, suNGroupIrrep_torus_weyl_character hN lam hlam φ, sub_self]
  obtain ⟨V, θ, hV⟩ := suN_exists_conj_torus hN U
  change suNSchurClassFn N hN lam U = groupChar (suNGroupIrrep N hN lam hlam) U
  rw [← suNSchurClassFn_conj hN lam V U, ← groupChar_conj (suNGroupIrrep N hN lam hlam) V U, hV]
  exact htorus θ

/-- **All-`N` Schur Class-Function Haar Integral:** for every `N ≥ 2` and dominant partition `lam`,
`∫ U, suNSchurClassFn N hN lam U ∂(suNHaarMeasure N) = if lam = 0 then 1 else 0`. -/
theorem suN_haar_integral_schurClassFn {N : ℕ} (hN : 2 ≤ N)
    (lam : Fin N → ℕ) (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0) :
    ∫ U : CompactSU N, suNSchurClassFn N hN lam U ∂(suNHaarMeasure N) = if lam = 0 then (1 : ℂ) else 0 := by
  simp_rw [suNSchurClassFn_eq_irrep_char hN lam hlam]
  exact suN_haar_integral_irrep_char hN lam hlam (suNHaarMeasure N)

/-! ### 2. All-`N` Torus Weyl Integral Functional, Linearity, Evaluation, and Sup-Norm Bound -/

/-- The non-negative Weyl integration density `|Δ_N(θ)|²` on `T^{N-1} ⊂ CompactSU N`. -/
def suNWeylDensity (N : ℕ) (θ : Fin (N - 1) → ℝ) : ℝ := ‖suNWeylDenom N θ‖ ^ 2

/-- Normalized `(N - 1)`-dimensional Weyl torus integral functional on `T^{N-1} ⊂ CompactSU N`:
`(1 / (N! · (2π)^{N-1})) ∫_{[0, 2π]^{N-1}} g(θ) |Δ_N(θ)|² dθ`. -/
def suNWeylIntegral (N : ℕ) (g : (Fin (N - 1) → ℝ) → ℂ) : ℂ :=
  ((1 : ℂ) / ((N.factorial : ℂ) * (2 * Real.pi : ℂ) ^ (N - 1))) *
    torusIntegral (N - 1) (fun θ => g θ * ((suNWeylDensity N θ : ℝ) : ℂ))

private lemma continuous_suNWeylDensity (N : ℕ) : Continuous (suNWeylDensity N) := by
  have hden : Continuous (suNWeylDenom N) := by
    rw [show suNWeylDenom N = fun θ => ∏ i : Fin N, ∏ j ∈ Finset.univ.filter (i < ·),
        (suNTorusDiag N θ i - suNTorusDiag N θ j) from funext (suNWeylDenom_eq_vandermonde N)]
    exact continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ =>
      (continuous_suNTorusDiag' N i).sub (continuous_suNTorusDiag' N j)
  exact (continuous_norm.comp hden).pow 2

private lemma continuous_suNWeylDensityC (N : ℕ) :
    Continuous (fun θ : Fin (N - 1) → ℝ => ((suNWeylDensity N θ : ℝ) : ℂ)) :=
  Complex.continuous_ofReal.comp (continuous_suNWeylDensity N)

private lemma suNWeylIntegral_eq_inner (N : ℕ) (g : (Fin (N - 1) → ℝ) → ℂ) :
    suNWeylIntegral N g = suNWeylInner N g (fun _ => 1) := by simp [suNWeylIntegral, suNWeylInner, suNWeylDensity]

private lemma shifted_dom_strictAnti {N : ℕ} {lam : Fin N → ℕ} (hanti : Antitone lam) :
    StrictAnti (fun i : Fin N => lam i + (N - 1 - i.1)) := fun i j hij => by
  have hle : lam j ≤ lam i := hanti hij.le; have hlt : i.1 < j.1 := hij; have hjN : j.1 < N := j.isLt; dsimp only; omega

private lemma shifted_dom_eq_iff {N : ℕ} (lam mu : Fin N → ℕ) :
    (fun i : Fin N => lam i + (N - 1 - i.1)) = (fun i : Fin N => mu i + (N - 1 - i.1)) ↔ lam = mu :=
  ⟨fun h => funext fun i => by have hi := congrFun h i; omega, fun h => h ▸ rfl⟩

private lemma suNRho_strictAnti (N : ℕ) : StrictAnti (suNRho N) := fun i j hij => by
  have hlt : i.1 < j.1 := hij; have hjN : j.1 < N := j.isLt; unfold suNRho; omega

/-- Exact Weyl torus integral of every dominant Schur class function on `T^{N-1} ⊂ CompactSU N`. -/
theorem suNWeylIntegral_schurClassFn {N : ℕ} (hN : 2 ≤ N)
    (lam : Fin N → ℕ) (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0) :
    suNWeylIntegral N (fun θ => suNSchurClassFn N hN lam (suNTorus N θ)) = if lam = 0 then (1 : ℂ) else 0 := by
  rw [suNWeylIntegral_eq_inner]
  have hrho_last : suNRho N ⟨N - 1, by omega⟩ = 0 := by simp [suNRho]
  have hs_last : (fun i : Fin N => lam i + (N - 1 - i.1)) ⟨N - 1, by omega⟩ = 0 := by simp [hlam.2]
  rw [suN_weylInner_of_weylAlt (by omega) (shifted_dom_strictAnti hlam.1) (suNRho_strictAnti N) hs_last hrho_last
    (suNWeylDenom_mul_suNSchurClassFn hN lam) (fun θ => by rw [mul_one]; rfl)]
  have hiff : (fun i : Fin N => lam i + (N - 1 - i.1)) = suNRho N ↔ lam = 0 := by
    have h0 : suNRho N = fun i : Fin N => (0 : Fin N → ℕ) i + (N - 1 - i.1) := funext fun i => by simp [suNRho]
    rw [h0]; exact shifted_dom_eq_iff lam 0
  simp [hiff]

/-- Exact match between the Haar integral on `CompactSU N` and the torus Weyl integral on all
dominant Schur class functions (`N ≥ 2`). -/
theorem suN_haar_eq_weyl_on_schur {N : ℕ} (hN : 2 ≤ N)
    (lam : Fin N → ℕ) (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0) :
    ∫ U : CompactSU N, suNSchurClassFn N hN lam U ∂(suNHaarMeasure N) =
      suNWeylIntegral N (fun θ => suNSchurClassFn N hN lam (suNTorus N θ)) := by
  rw [suN_haar_integral_schurClassFn hN lam hlam, suNWeylIntegral_schurClassFn hN lam hlam]

/-- Normalization of the `(N - 1)`-dimensional Weyl torus integral: `suNWeylIntegral N 1 = 1`. -/
theorem suNWeylIntegral_one {N : ℕ} (hN : 1 ≤ N) : suNWeylIntegral N (fun _ => 1) = 1 := by
  rw [suNWeylIntegral_eq_inner]
  have hrho_last : suNRho N ⟨N - 1, by omega⟩ = 0 := by simp [suNRho]
  simpa using suN_weylInner_of_weylAlt hN (suNRho_strictAnti N) (suNRho_strictAnti N) hrho_last hrho_last
    (fun θ => by rw [mul_one]; rfl) (fun θ => by rw [mul_one]; rfl)

/-- Linearity of `suNWeylIntegral` (`zero`, `const_mul`, `add`, `sub`, `finset_sum`). -/
theorem suNWeylIntegral_zero (N : ℕ) : suNWeylIntegral N (fun _ => 0) = 0 := by
  simp [suNWeylIntegral, torusIntegral_zero_fun]

theorem suNWeylIntegral_const_mul (N : ℕ) (c : ℂ) (g : (Fin (N - 1) → ℝ) → ℂ) :
    suNWeylIntegral N (fun θ => c * g θ) = c * suNWeylIntegral N g := by
  unfold suNWeylIntegral; simp_rw [mul_assoc, torusIntegral_const_mul]; ring

theorem suNWeylIntegral_add (N : ℕ) {f g : (Fin (N - 1) → ℝ) → ℂ} (hf : Continuous f) (hg : Continuous g) :
    suNWeylIntegral N (fun θ => f θ + g θ) = suNWeylIntegral N f + suNWeylIntegral N g := by
  unfold suNWeylIntegral; simp_rw [add_mul]
  have hf' : Continuous (fun θ => f θ * ((suNWeylDensity N θ : ℝ) : ℂ)) := hf.mul (continuous_suNWeylDensityC N)
  have hg' : Continuous (fun θ => g θ * ((suNWeylDensity N θ : ℝ) : ℂ)) := hg.mul (continuous_suNWeylDensityC N)
  rw [torusIntegral_add (N - 1) hf' hg', mul_add]

theorem suNWeylIntegral_sub (N : ℕ) {f g : (Fin (N - 1) → ℝ) → ℂ} (hf : Continuous f) (hg : Continuous g) :
    suNWeylIntegral N (fun θ => f θ - g θ) = suNWeylIntegral N f - suNWeylIntegral N g := by
  have hg' : Continuous (fun θ => (-1 : ℂ) * g θ) := continuous_const.mul hg
  rw [show (fun θ => f θ - g θ) = fun θ => f θ + (-1 : ℂ) * g θ from funext fun _ => by ring,
    suNWeylIntegral_add N hf hg', suNWeylIntegral_const_mul]; ring

theorem suNWeylIntegral_finset_sum (N : ℕ) {ι : Type*} (S : Finset ι)
    (f : ι → (Fin (N - 1) → ℝ) → ℂ) (hf : ∀ i ∈ S, Continuous (f i)) :
    suNWeylIntegral N (fun θ => ∑ i ∈ S, f i θ) = ∑ i ∈ S, suNWeylIntegral N (f i) := by
  unfold suNWeylIntegral; simp_rw [Finset.sum_mul]
  have hf' : ∀ i ∈ S, Continuous (fun θ => f i θ * ((suNWeylDensity N θ : ℝ) : ℂ)) :=
    fun i hi => (hf i hi).mul (continuous_suNWeylDensityC N)
  rw [torusIntegral_finsetSum (N - 1) S hf', Finset.mul_sum]

private def torusIntegralReal : (k : ℕ) → ((Fin k → ℝ) → ℝ) → ℝ
  | 0, f => f Fin.elim0
  | k + 1, f => ∫ t in (0 : ℝ)..(2 * Real.pi), torusIntegralReal k (fun v => f (Fin.cons t v))

private lemma continuous_finCons' (k : ℕ) :
    Continuous (fun p : ℝ × (Fin k → ℝ) => (Fin.cons p.1 p.2 : Fin (k + 1) → ℝ)) :=
  continuous_pi fun i => Fin.cases continuous_fst (fun j => (continuous_apply j).comp continuous_snd) i

private lemma continuous_torusIntegralReal {X : Type*} [TopologicalSpace X] :
    ∀ (k : ℕ) {F : X → (Fin k → ℝ) → ℝ}, Continuous (Function.uncurry F) →
      Continuous (fun x => torusIntegralReal k (F x))
  | 0, _, hF => hF.comp (continuous_id.prodMk continuous_const)
  | k + 1, F, hF => intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (continuous_torusIntegralReal k (F := fun (p : X × ℝ) v => F p.1 (Fin.cons p.2 v)) <|
        hF.comp ((continuous_fst.comp continuous_fst).prodMk
          ((continuous_finCons' k).comp ((continuous_snd.comp continuous_fst).prodMk continuous_snd)))) 0 (2 * Real.pi)

private lemma torusIntegral_ofReal :
    ∀ (k : ℕ) (w : (Fin k → ℝ) → ℝ), torusIntegral k (fun θ => (w θ : ℂ)) = ((torusIntegralReal k w : ℝ) : ℂ)
  | 0, _ => rfl
  | k + 1, w => by simp only [torusIntegral, torusIntegralReal, torusIntegral_ofReal k, intervalIntegral.integral_ofReal]

private lemma torusIntegralReal_const_mul :
    ∀ (k : ℕ) (c : ℝ) (w : (Fin k → ℝ) → ℝ), torusIntegralReal k (fun θ => c * w θ) = c * torusIntegralReal k w
  | 0, _, _ => rfl
  | k + 1, c, w => by simp only [torusIntegralReal, torusIntegralReal_const_mul k c, intervalIntegral.integral_const_mul]

private lemma norm_torusIntegral_le_real :
    ∀ (k : ℕ) {f : (Fin k → ℝ) → ℂ} {w : (Fin k → ℝ) → ℝ},
      Continuous f → Continuous w → (∀ θ, ‖f θ‖ ≤ w θ) → ‖torusIntegral k f‖ ≤ torusIntegralReal k w
  | 0, _, _, _, _, hle => hle Fin.elim0
  | k + 1, f, w, hf, hw, hle => by
      have h2pi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
      have hcf : Continuous (fun t : ℝ => torusIntegral k (fun v => f (Fin.cons t v))) := continuous_torusIntegral k (hf.comp (continuous_finCons' k))
      have hcw : Continuous (fun t : ℝ => torusIntegralReal k (fun v => w (Fin.cons t v))) := continuous_torusIntegralReal k (hw.comp (continuous_finCons' k))
      calc ‖torusIntegral (k + 1) f‖
          ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), ‖torusIntegral k (fun v => f (Fin.cons t v))‖ := intervalIntegral.norm_integral_le_integral_norm h2pi
        _ ≤ ∫ t in (0 : ℝ)..(2 * Real.pi), torusIntegralReal k (fun v => w (Fin.cons t v)) :=
            intervalIntegral.integral_mono_on h2pi ((continuous_norm.comp hcf).intervalIntegrable _ _) (hcw.intervalIntegrable _ _) fun t _ =>
              norm_torusIntegral_le_real k (hf.comp ((continuous_finCons' k).comp (continuous_const.prodMk continuous_id)))
                (hw.comp ((continuous_finCons' k).comp (continuous_const.prodMk continuous_id))) fun v => hle (Fin.cons t v)

private lemma torusIntegralReal_suNWeylDensity {N : ℕ} (hN : 1 ≤ N) :
    torusIntegralReal (N - 1) (suNWeylDensity N) = (N.factorial : ℝ) * (2 * Real.pi) ^ (N - 1) := by
  have h1 := suNWeylIntegral_one hN; unfold suNWeylIntegral at h1; simp only [one_mul, torusIntegral_ofReal] at h1
  have hden_ne : (N.factorial : ℂ) * (2 * Real.pi : ℂ) ^ (N - 1) ≠ 0 :=
    mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero N))
      (pow_ne_zero _ (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)))
  have hmul := congrArg (fun z : ℂ => ((N.factorial : ℂ) * (2 * Real.pi : ℂ) ^ (N - 1)) * z) h1
  rw [← mul_assoc, mul_one_div_cancel hden_ne, one_mul, mul_one] at hmul
  exact Complex.ofReal_injective (by exact_mod_cast hmul)

/-- Exact sup-norm bound for `suNWeylIntegral N`: if `g` is continuous and `∀ θ, ‖g θ‖ ≤ C`,
then `‖suNWeylIntegral N g‖ ≤ C`. -/
theorem norm_suNWeylIntegral_le {N : ℕ} (hN : 1 ≤ N) {g : (Fin (N - 1) → ℝ) → ℂ}
    (hg : Continuous g) {C : ℝ} (hbound : ∀ θ, ‖g θ‖ ≤ C) : ‖suNWeylIntegral N g‖ ≤ C := by
  have hden_pos : (0 : ℝ) < (N.factorial : ℝ) * (2 * Real.pi) ^ (N - 1) := by
    have hf : (0 : ℝ) < (N.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos N); positivity
  have hnorm_coeff : ‖(1 : ℂ) / ((N.factorial : ℂ) * (2 * Real.pi : ℂ) ^ (N - 1))‖ = ((N.factorial : ℝ) * (2 * Real.pi) ^ (N - 1))⁻¹ := by
    rw [show ((N.factorial : ℂ) * (2 * Real.pi : ℂ) ^ (N - 1)) = (((N.factorial : ℝ) * (2 * Real.pi) ^ (N - 1) : ℝ) : ℂ) by push_cast; rfl,
      one_div, norm_inv, Complex.norm_real, Real.norm_of_nonneg hden_pos.le]
  have hinner : ‖torusIntegral (N - 1) (fun θ => g θ * ((suNWeylDensity N θ : ℝ) : ℂ))‖ ≤ C * ((N.factorial : ℝ) * (2 * Real.pi) ^ (N - 1)) := by
    calc ‖torusIntegral (N - 1) (fun θ => g θ * ((suNWeylDensity N θ : ℝ) : ℂ))‖
        ≤ torusIntegralReal (N - 1) (fun θ => C * suNWeylDensity N θ) :=
          norm_torusIntegral_le_real (N - 1) (hg.mul (continuous_suNWeylDensityC N)) (continuous_const.mul (continuous_suNWeylDensity N)) fun θ => by
            have hnn : 0 ≤ suNWeylDensity N θ := sq_nonneg _
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]; exact mul_le_mul_of_nonneg_right (hbound θ) hnn
      _ = C * ((N.factorial : ℝ) * (2 * Real.pi) ^ (N - 1)) := by rw [torusIntegralReal_const_mul, torusIntegralReal_suNWeylDensity hN]
  calc ‖suNWeylIntegral N g‖
      = ((N.factorial : ℝ) * (2 * Real.pi) ^ (N - 1))⁻¹ * ‖torusIntegral (N - 1) (fun θ => g θ * ((suNWeylDensity N θ : ℝ) : ℂ))‖ := by
        rw [suNWeylIntegral, norm_mul, hnorm_coeff]
    _ ≤ ((N.factorial : ℝ) * (2 * Real.pi) ^ (N - 1))⁻¹ * (C * ((N.factorial : ℝ) * (2 * Real.pi) ^ (N - 1))) :=
        mul_le_mul_of_nonneg_left hinner (inv_nonneg.mpr hden_pos.le)
    _ = C := by field_simp [hden_pos.ne']

private lemma norm_suNHaar_integral_le (N : ℕ) {g : CompactSU N → ℂ} {C : ℝ}
    (hbound : ∀ U : CompactSU N, ‖g U‖ ≤ C) : ‖∫ U : CompactSU N, g U ∂(suNHaarMeasure N)‖ ≤ C := by
  simpa [probReal_univ] using norm_integral_le_of_norm_le_const (μ := suNHaarMeasure N) (Filter.Eventually.of_forall hbound)

/-! ### 3. All-`N` (`N ≥ 2`) Mathlib Haar-Measure Weyl Integration Formula -/

/-- **All-`N` (`N ≥ 2`) Mathlib Haar-Measure Weyl Integration Formula for `CompactSU N`:**
for every `N ≥ 2` and every continuous class function `f : CompactSU N → ℂ`,
`∫ U, f U ∂(suNHaarMeasure N) = suNWeylIntegral N (fun θ => f (suNTorus N θ))`. -/
theorem compactSUN_haar_weyl_integration {N : ℕ} (hN : 2 ≤ N)
    (f : CompactSU N → ℂ) (hcont : Continuous f) (hclass : ∀ V U : CompactSU N, f (V * U * V⁻¹) = f U) :
    ∫ U : CompactSU N, f U ∂(suNHaarMeasure N) = suNWeylIntegral N (fun θ => f (suNTorus N θ)) := by
  apply sub_eq_zero.mp; apply norm_eq_zero.mp
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (norm_nonneg _); rw [zero_add]
  obtain ⟨S, c, happrox⟩ := suN_class_function_uniform_approx_by_schur hN f hcont (fun g h => hclass h g) (half_pos hε)
  let h : CompactSU N → ℂ := fun U => ∑ lam ∈ S, c lam * suNSchurClassFn N hN lam.1 U
  have hterm_cont : ∀ lam ∈ S, Continuous (fun U : CompactSU N => c lam * suNSchurClassFn N hN lam.1 U) :=
    fun lam _ => continuous_const.mul (continuous_suNSchurClassFn hN lam.1)
  have hh_cont : Continuous h := continuous_finsetSum S hterm_cont
  have hf_tor : Continuous (fun θ : Fin (N - 1) → ℝ => f (suNTorus N θ)) := hcont.comp (continuous_suNTorus N)
  have hh_tor : Continuous (fun θ : Fin (N - 1) → ℝ => h (suNTorus N θ)) := hh_cont.comp (continuous_suNTorus N)
  have h_eq : ∫ U : CompactSU N, h U ∂(suNHaarMeasure N) = suNWeylIntegral N (fun θ => h (suNTorus N θ)) := by
    rw [integral_finsetSum S fun lam hlam => (hterm_cont lam hlam).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
      suNWeylIntegral_finset_sum N S (fun lam θ => c lam * suNSchurClassFn N hN lam.1 (suNTorus N θ))
        (fun lam hlam => (hterm_cont lam hlam).comp (continuous_suNTorus N))]
    exact Finset.sum_congr rfl fun lam _ => by rw [integral_const_mul, suNWeylIntegral_const_mul, suN_haar_eq_weyl_on_schur hN lam.1 lam.2]
  have hdiff :
      (∫ U : CompactSU N, f U ∂(suNHaarMeasure N)) - suNWeylIntegral N (fun θ => f (suNTorus N θ)) =
        (∫ U : CompactSU N, (f U - h U) ∂(suNHaarMeasure N)) - suNWeylIntegral N (fun θ => f (suNTorus N θ) - h (suNTorus N θ)) := by
    rw [integral_sub (hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (hh_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      suNWeylIntegral_sub N hf_tor hh_tor, h_eq]; ring
  rw [hdiff]
  calc ‖(∫ U : CompactSU N, (f U - h U) ∂(suNHaarMeasure N)) - suNWeylIntegral N (fun θ => f (suNTorus N θ) - h (suNTorus N θ))‖
      ≤ ‖∫ U : CompactSU N, (f U - h U) ∂(suNHaarMeasure N)‖ + ‖suNWeylIntegral N (fun θ => f (suNTorus N θ) - h (suNTorus N θ))‖ := norm_sub_le _ _
    _ ≤ ε / 2 + ε / 2 := add_le_add (norm_suNHaar_integral_le N fun U => (happrox U).le)
        (norm_suNWeylIntegral_le (by omega) (hf_tor.sub hh_tor) fun θ => (happrox (suNTorus N θ)).le)
    _ = ε := add_halves ε

/-- All-`N` Weyl integration formula stated for any normalized Haar probability measure `μ`. -/
theorem compactSUN_haar_weyl_integration_measure {N : ℕ} (hN : 2 ≤ N)
    (μ : Measure (CompactSU N)) [Measure.IsHaarMeasure μ] [IsProbabilityMeasure μ]
    (f : CompactSU N → ℂ) (hcont : Continuous f) (hclass : ∀ V U : CompactSU N, f (V * U * V⁻¹) = f U) :
    ∫ U : CompactSU N, f U ∂μ = suNWeylIntegral N (fun θ => f (suNTorus N θ)) := by
  rw [suNHaarMeasure_unique N μ]; exact compactSUN_haar_weyl_integration hN f hcont hclass

/-! ### 4. All-`N` (`N ≥ 2`) Haar-Measure Schur Character Orthogonality -/

/-- **All-`N` (`N ≥ 2`) Haar-Measure Schur Character Orthogonality on `CompactSU N`:**
for all dominant partitions `lam, mu`,
`∫ U, star (suNSchurClassFn N hN lam U) * suNSchurClassFn N hN mu U ∂(suNHaarMeasure N) = δ_{lam, mu}`. -/
theorem compactSUN_haar_schur_orthogonality {N : ℕ} (hN : 2 ≤ N)
    (lam mu : Fin N → ℕ) (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0)
    (hmu : Antitone mu ∧ mu ⟨N - 1, by omega⟩ = 0) :
    ∫ U : CompactSU N, star (suNSchurClassFn N hN lam U) * suNSchurClassFn N hN mu U ∂(suNHaarMeasure N) =
      if lam = mu then (1 : ℂ) else 0 := by
  rw [compactSUN_haar_weyl_integration hN (fun U => star (suNSchurClassFn N hN lam U) * suNSchurClassFn N hN mu U)
    ((continuous_star.comp (continuous_suNSchurClassFn hN lam)).mul (continuous_suNSchurClassFn hN mu))
    (fun V U => by rw [suNSchurClassFn_conj, suNSchurClassFn_conj])]
  have hinner :
      suNWeylIntegral N (fun θ => star (suNSchurClassFn N hN lam (suNTorus N θ)) * suNSchurClassFn N hN mu (suNTorus N θ)) =
        suNWeylInner N (fun θ => suNSchurClassFn N hN mu (suNTorus N θ)) (fun θ => suNSchurClassFn N hN lam (suNTorus N θ)) := by
    unfold suNWeylIntegral suNWeylInner suNWeylDensity; congr 1; congr 1; funext θ; ring
  rw [hinner]
  have hs_last (ν : Fin N → ℕ) (hν : ν ⟨N - 1, by omega⟩ = 0) : (fun i : Fin N => ν i + (N - 1 - i.1)) ⟨N - 1, by omega⟩ = 0 := by simp [hν]
  rw [suN_weylInner_of_weylAlt (by omega) (shifted_dom_strictAnti hmu.1) (shifted_dom_strictAnti hlam.1)
    (hs_last mu hmu.2) (hs_last lam hlam.2) (suNWeylDenom_mul_suNSchurClassFn hN mu) (suNWeylDenom_mul_suNSchurClassFn hN lam)]
  simp [shifted_dom_eq_iff mu lam, eq_comm]

/-- **All-`N` (`N ≥ 2`) Haar-Measure Irrep Character Orthogonality on `CompactSU N`:**
stated directly for `LinearMap.trace ℂ _ (suNGroupIrrep N hN lam hlam U)`. -/
theorem compactSUN_haar_irrep_char_orthogonality {N : ℕ} (hN : 2 ≤ N)
    (lam mu : Fin N → ℕ) (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0)
    (hmu : Antitone mu ∧ mu ⟨N - 1, by omega⟩ = 0) :
    ∫ U : CompactSU N,
      star (LinearMap.trace ℂ _ (suNGroupIrrep N hN lam hlam U)) *
        LinearMap.trace ℂ _ (suNGroupIrrep N hN mu hmu U) ∂(suNHaarMeasure N) =
      if lam = mu then (1 : ℂ) else 0 := by
  simp_rw [← suNSchurClassFn_eq_irrep_char hN lam hlam, ← suNSchurClassFn_eq_irrep_char hN mu hmu]
  exact compactSUN_haar_schur_orthogonality hN lam mu hlam hmu

/-! ### 5. All-`N` Concrete Corollaries, `N = 2, 3, 4, 5` Sanity Checks, and Master Theorem -/

private lemma continuous_compactSUN_trace (N : ℕ) : Continuous (fun U : CompactSU N => U.1.trace) :=
  continuous_finsetSum _ fun i _ =>
    (continuous_apply i).comp ((continuous_apply i : Continuous fun M : Matrix (Fin N) (Fin N) ℂ => M i).comp continuous_subtype_val)

/-- For every `N ≥ 2` and `U : CompactSU N`, the fundamental Schur class function equals `U.1.trace`. -/
theorem suNSchurClassFn_fund {N : ℕ} (hN : 2 ≤ N) (U : CompactSU N) :
    suNSchurClassFn N hN (suNFundPartition N) U = U.1.trace := by
  have htr_conj (V X : CompactSU N) : (V * X * V⁻¹).1.trace = X.1.trace := by
    change (V.1 * X.1 * V⁻¹.1).trace = X.1.trace
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, show V⁻¹.1 * V.1 = 1 from V.2.1.1, Matrix.one_mul]
  have htorus (θ : Fin (N - 1) → ℝ) : suNSchurClassFn N hN (suNFundPartition N) (suNTorus N θ) = (suNTorus N θ).1.trace := by
    have hG : Continuous (fun φ : Fin (N - 1) → ℝ =>
        suNSchurClassFn N hN (suNFundPartition N) (suNTorus N φ) - (suNTorus N φ).1.trace) :=
      ((continuous_suNSchurClassFn hN _).comp (continuous_suNTorus N)).sub ((continuous_compactSUN_trace N).comp (continuous_suNTorus N))
    refine sub_eq_zero.mp (eq_zero_of_suNWeylDenom_mul_eq_zero' hN hG (fun φ => ?_) θ)
    rw [mul_sub, suNWeylDenom_mul_suNSchurClassFn hN (suNFundPartition N) φ]
    have htr_weyl : suNWeylDenom N φ * (suNTorus N φ).1.trace = suNWeylAlt N (fun i => suNFundPartition N i + (N - 1 - i.1)) φ := by
      have htr : (suNTorus N φ).1.trace = ∑ i : Fin N, suNTorusDiag N φ i := by simp [suNTorus, Matrix.trace]
      rw [htr, suNWeylDenom, suN_fund_pieri_weylAlt, Finset.sum_eq_single (⟨0, by omega⟩ : Fin N)]
      · congr 1; funext i; simp only [Function.update_apply, suNRho, suNFundPartition, Fin.ext_iff]; split_ifs <;> omega
      · intro k _ hk; have hk0 : 0 < k.1 := Nat.pos_of_ne_zero fun h => hk (Fin.ext h); have hkN : k.1 < N := k.isLt
        exact suNWeylAlt_update_eq_zero_of_collision hk0 (by simp [suNRho]; omega) φ
      · intro h; exact absurd (Finset.mem_univ _) h
    rw [htr_weyl, sub_self]
  obtain ⟨V, θ, hV⟩ := suN_exists_conj_torus hN U
  rw [← suNSchurClassFn_conj hN _ V U, ← htr_conj V U, hV]; exact htorus θ

/-- Normalization check: `∫ U, 1 ∂(suNHaarMeasure N) = 1`. -/
theorem suN_haar_integral_one (N : ℕ) : ∫ _ : CompactSU N, (1 : ℂ) ∂(suNHaarMeasure N) = 1 := by
  rw [integral_const, probReal_univ, one_smul]

/-- Fundamental × antifundamental Haar integral: `∫ U, |Tr U|² ∂(suNHaarMeasure N) = 1` for all `N ≥ 2`. -/
theorem suN_haar_integral_trace_norm_sq {N : ℕ} (hN : 2 ≤ N) :
    ∫ U : CompactSU N, ((‖U.1.trace‖ ^ 2 : ℝ) : ℂ) ∂(suNHaarMeasure N) = 1 := by
  have hfn : (fun U : CompactSU N => ((‖U.1.trace‖ ^ 2 : ℝ) : ℂ)) =
      fun U => star (suNSchurClassFn N hN (suNFundPartition N) U) * suNSchurClassFn N hN (suNFundPartition N) U := funext fun U => by
    rw [suNSchurClassFn_fund hN U, mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  rw [hfn, compactSUN_haar_schur_orthogonality hN _ _ (suNFundPartition_dom hN) (suNFundPartition_dom hN)]; simp

/-- Adjoint character Haar integral: `∫ U, (|Tr U|² - 1) ∂(suNHaarMeasure N) = 0` for all `N ≥ 2`. -/
theorem suN_haar_integral_adjoint_char {N : ℕ} (hN : 2 ≤ N) :
    ∫ U : CompactSU N, (((‖U.1.trace‖ ^ 2 : ℝ) : ℂ) - 1) ∂(suNHaarMeasure N) = 0 := by
  have htr_cont : Continuous (fun U : CompactSU N => ((‖U.1.trace‖ ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((continuous_norm.comp (continuous_compactSUN_trace N)).pow 2)
  rw [integral_sub (htr_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (integrable_const _), suN_haar_integral_trace_norm_sq hN, suN_haar_integral_one N, sub_self]

/-- All-`N` (`N ≥ 2`) concrete sanity bundle: `∫ 1 = 1`, `∫ |Tr U|² = 1`, `∫ (|Tr U|² - 1) = 0`,
and orthogonality of the fundamental and trivial characters. -/
theorem compactSUN_haar_weyl_sanity {N : ℕ} (hN : 2 ≤ N) :
    (∫ _ : CompactSU N, (1 : ℂ) ∂(suNHaarMeasure N) = 1) ∧
    (∫ U : CompactSU N, ((‖U.1.trace‖ ^ 2 : ℝ) : ℂ) ∂(suNHaarMeasure N) = 1) ∧
    (∫ U : CompactSU N, (((‖U.1.trace‖ ^ 2 : ℝ) : ℂ) - 1) ∂(suNHaarMeasure N) = 0) ∧
    (∫ U : CompactSU N, star (suNSchurClassFn N hN (suNFundPartition N) U) * suNSchurClassFn N hN 0 U ∂(suNHaarMeasure N) = 0) :=
  ⟨suN_haar_integral_one N, suN_haar_integral_trace_norm_sq hN, suN_haar_integral_adjoint_char hN,
   by rw [compactSUN_haar_schur_orthogonality hN _ _ (suNFundPartition_dom hN) (suNZeroPartition_dom hN), if_neg (suNFundPartition_ne_zero hN)]⟩

/-- Concrete `N = 2, 3, 4, 5` instantiations of `compactSUN_haar_weyl_sanity`. -/
theorem compactSUN_haar_weyl_sanity_2_3_4_5 :
    ((∫ _ : CompactSU 2, (1 : ℂ) ∂(suNHaarMeasure 2) = 1) ∧ (∫ U : CompactSU 2, ((‖U.1.trace‖ ^ 2 : ℝ) : ℂ) ∂(suNHaarMeasure 2) = 1) ∧
     (∫ U : CompactSU 2, (((‖U.1.trace‖ ^ 2 : ℝ) : ℂ) - 1) ∂(suNHaarMeasure 2) = 0) ∧
     (∫ U : CompactSU 2, star (suNSchurClassFn 2 (by norm_num) (suNFundPartition 2) U) * suNSchurClassFn 2 (by norm_num) 0 U ∂(suNHaarMeasure 2) = 0)) ∧
    ((∫ _ : CompactSU 3, (1 : ℂ) ∂(suNHaarMeasure 3) = 1) ∧ (∫ U : CompactSU 3, ((‖U.1.trace‖ ^ 2 : ℝ) : ℂ) ∂(suNHaarMeasure 3) = 1) ∧
     (∫ U : CompactSU 3, (((‖U.1.trace‖ ^ 2 : ℝ) : ℂ) - 1) ∂(suNHaarMeasure 3) = 0) ∧
     (∫ U : CompactSU 3, star (suNSchurClassFn 3 (by norm_num) (suNFundPartition 3) U) * suNSchurClassFn 3 (by norm_num) 0 U ∂(suNHaarMeasure 3) = 0)) ∧
    ((∫ _ : CompactSU 4, (1 : ℂ) ∂(suNHaarMeasure 4) = 1) ∧ (∫ U : CompactSU 4, ((‖U.1.trace‖ ^ 2 : ℝ) : ℂ) ∂(suNHaarMeasure 4) = 1) ∧
     (∫ U : CompactSU 4, (((‖U.1.trace‖ ^ 2 : ℝ) : ℂ) - 1) ∂(suNHaarMeasure 4) = 0) ∧
     (∫ U : CompactSU 4, star (suNSchurClassFn 4 (by norm_num) (suNFundPartition 4) U) * suNSchurClassFn 4 (by norm_num) 0 U ∂(suNHaarMeasure 4) = 0)) ∧
    ((∫ _ : CompactSU 5, (1 : ℂ) ∂(suNHaarMeasure 5) = 1) ∧ (∫ U : CompactSU 5, ((‖U.1.trace‖ ^ 2 : ℝ) : ℂ) ∂(suNHaarMeasure 5) = 1) ∧
     (∫ U : CompactSU 5, (((‖U.1.trace‖ ^ 2 : ℝ) : ℂ) - 1) ∂(suNHaarMeasure 5) = 0) ∧
     (∫ U : CompactSU 5, star (suNSchurClassFn 5 (by norm_num) (suNFundPartition 5) U) * suNSchurClassFn 5 (by norm_num) 0 U ∂(suNHaarMeasure 5) = 0)) :=
  ⟨compactSUN_haar_weyl_sanity (by norm_num), compactSUN_haar_weyl_sanity (by norm_num),
   compactSUN_haar_weyl_sanity (by norm_num), compactSUN_haar_weyl_sanity (by norm_num)⟩

/-- **Master Theorem for All-`N` (`N ≥ 2`) Compact `SU(N)` Mathlib Haar-Measure Weyl Integration
and Schur Character Orthogonality:** bundles uniqueness of `suNHaarMeasure N`, the all-`N`
Haar-measure Weyl integration formula for continuous class functions, Schur character
orthonormality (both for `suNSchurClassFn` and `suNGroupIrrep`), and the `∫ |Tr U|² = 1` /
adjoint `∫ (|Tr U|² - 1) = 0` identities. -/
theorem compact_suN_haar_weyl_integration_master {N : ℕ} (hN : 2 ≤ N) :
    (∀ μ : Measure (CompactSU N), [Measure.IsHaarMeasure μ] → [IsProbabilityMeasure μ] → μ = suNHaarMeasure N) ∧
    (∀ (f : CompactSU N → ℂ), Continuous f → (∀ V U : CompactSU N, f (V * U * V⁻¹) = f U) →
      ∫ U : CompactSU N, f U ∂(suNHaarMeasure N) = suNWeylIntegral N (fun θ => f (suNTorus N θ))) ∧
    (∀ (lam mu : Fin N → ℕ), (Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0) → (Antitone mu ∧ mu ⟨N - 1, by omega⟩ = 0) →
      ∫ U : CompactSU N, star (suNSchurClassFn N hN lam U) * suNSchurClassFn N hN mu U ∂(suNHaarMeasure N) = if lam = mu then (1 : ℂ) else 0) ∧
    (∀ (lam mu : Fin N → ℕ) (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0) (hmu : Antitone mu ∧ mu ⟨N - 1, by omega⟩ = 0),
      ∫ U : CompactSU N, star (LinearMap.trace ℂ _ (suNGroupIrrep N hN lam hlam U)) *
        LinearMap.trace ℂ _ (suNGroupIrrep N hN mu hmu U) ∂(suNHaarMeasure N) = if lam = mu then (1 : ℂ) else 0) ∧
    (∫ U : CompactSU N, ((‖U.1.trace‖ ^ 2 : ℝ) : ℂ) ∂(suNHaarMeasure N) = 1) ∧
    (∫ U : CompactSU N, (((‖U.1.trace‖ ^ 2 : ℝ) : ℂ) - 1) ∂(suNHaarMeasure N) = 0) :=
  ⟨fun μ _ _ => suNHaarMeasure_unique N μ, compactSUN_haar_weyl_integration hN,
   compactSUN_haar_schur_orthogonality hN, compactSUN_haar_irrep_char_orthogonality hN,
   suN_haar_integral_trace_norm_sq hN, suN_haar_integral_adjoint_char hN⟩

end
end EverythingIsALie.CompactLie