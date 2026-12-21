/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import EverythingIsALie.YangMills2D.Continuum.FierzIdentities
import EverythingIsALie.YangMills2D.Geometry.SUNMigdalWittenInstance
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.ParametricIntegral

/-!
# Bi-Invariant `SU(N)` Lie-Group Laplacian, Haar Integration by Parts, and Casimir Eigenvalue

Constructs explicit 1-parameter subgroups `suNExp` (`CompactSU N`) matching `suNGen`
(`Tr(T^a T^b) = (1/2) δ_{ab}`), and proves:
1. General compact Lie-group integration by parts and Casimir–Laplacian self-adjointness on Haar
   measure (`integral_leftDeriv_mul_general`, `integral_laplacian_mul_general`,
   `integral_suNLeftDeriv_mul`, `integral_suNGroupLaplacian_mul`).
2. Exact Casimir eigenvalue `suNCasimirEnd_eq_smul` on every irreducible `SU(N)` representation
   (`N ≥ 2`) via Schur's lemma and highest-weight evaluation.
-/

namespace EverythingIsALie.YangMills2D.LieGroupHeatEquation
open EverythingIsALie.Lie.Representations
open EverythingIsALie.Lie.Anomalies
open EverythingIsALie.Lie.Algebras

open scoped Matrix Real ENNReal BigOperators
open MeasureTheory Filter Topology LieAlgebra LieModule RootPairing
open EverythingIsALie.CompactLie EverythingIsALie.Lie EverythingIsALie.CompactLie.LieGeneralHaar
open EverythingIsALie.Lie.HighestWeight EverythingIsALie.Lie.SUNRepBridge
open EverythingIsALie.Lie.ComplexWeylCharacterTheorem
open EverythingIsALie.Lie.UniversalSUNCubicAnomalyBridge
open EverythingIsALie.YangMills2D.FierzIdentities
open EverythingIsALie.YangMills2D.CompactGroup EverythingIsALie.YangMills2D.SUN

noncomputable section
/-! ### 1. Explicit 1-Parameter Subgroups `suNExp` and General Lie-Group Integration by Parts -/

private lemma star_ofReal_C (x : ℝ) : star (x : ℂ) = (x : ℂ) := Complex.conj_ofReal x
private lemma neg_star_I_mul_ofReal (x : ℝ) : -star (Complex.I * (x : ℂ)) = Complex.I * (x : ℂ) := by
  rw [star_mul', Complex.star_def, Complex.conj_I, Complex.conj_ofReal]; ring

lemma suNIRot_zero {N : ℕ} (i j : Fin N) (hij : i ≠ j) : suNIRot i j hij 0 = 1 :=
  Subtype.ext <| Matrix.ext fun r c => by
    change (suNBlock i j hij (Real.cos 0) (Complex.I * Real.sin 0) _).1 r c = (1 : Matrix (Fin N) (Fin N) ℂ) r c
    simp only [suNBlock, Real.cos_zero, Complex.ofReal_one, Real.sin_zero, Complex.ofReal_zero,
      mul_zero, star_zero, neg_zero, star_one, Matrix.of_apply, Matrix.one_apply]
    by_cases hri : r = i <;> by_cases hci : c = i <;> by_cases hrj : r = j <;> by_cases hcj : c = j <;> simp_all [hij.symm]

lemma suNIRot_add {N : ℕ} (i j : Fin N) (hij : i ≠ j) (s t : ℝ) :
    suNIRot i j hij (s + t) = suNIRot i j hij s * suNIRot i j hij t :=
  Subtype.ext <| Matrix.ext fun r c => by
    change (suNIRot i j hij (s + t)).1 r c = ((suNIRot i j hij s).1 * (suNIRot i j hij t).1) r c
    rw [Matrix.mul_apply]
    have hcos : (Real.cos (s + t) : ℂ) = Real.cos s * Real.cos t - Real.sin s * Real.sin t := by exact_mod_cast Real.cos_add s t
    have hsin : (Real.sin (s + t) : ℂ) = Real.sin s * Real.cos t + Real.cos s * Real.sin t := by exact_mod_cast Real.sin_add s t
    by_cases hri : r = i
    · subst hri
      rw [← Finset.sum_subset (Finset.subset_univ ({r, j} : Finset (Fin N))) (fun k _ hk => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [suNIRot, suNBlock, hk.1, hk.2, Ne.symm hk.1]), Finset.sum_pair hij]
      by_cases hcr : c = r
      · subst hcr; simp only [suNIRot, suNBlock, Matrix.of_apply, hij, hij.symm, and_self, and_false, false_and, ↓reduceIte, star_ofReal_C, neg_star_I_mul_ofReal, hcos]
        linear_combination -(Real.sin s : ℂ) * (Real.sin t : ℂ) * Complex.I_sq
      · by_cases hcj : c = j
        · subst hcj; simp only [suNIRot, suNBlock, Matrix.of_apply, hij.symm, and_self, and_false, false_and, ↓reduceIte, star_ofReal_C, neg_star_I_mul_ofReal, hsin]; ring
        · simp [suNIRot, suNBlock, hcr, hcj, Ne.symm hcr, Ne.symm hcj, hij, hij.symm]
    · by_cases hrj : r = j
      · subst hrj
        rw [← Finset.sum_subset (Finset.subset_univ ({i, r} : Finset (Fin N))) (fun k _ hk => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk; simp [suNIRot, suNBlock, hri, hk.1, hk.2, Ne.symm hk.2]), Finset.sum_pair hij]
        by_cases hci : c = i
        · subst hci; simp only [suNIRot, suNBlock, Matrix.of_apply, hij, hij.symm, and_self, and_false, false_and, ↓reduceIte, star_ofReal_C, neg_star_I_mul_ofReal]; rw [hsin]; ring
        · by_cases hcr : c = r
          · subst hcr; simp only [suNIRot, suNBlock, Matrix.of_apply, hij, hij.symm, and_self, and_false, false_and, ↓reduceIte, star_ofReal_C, neg_star_I_mul_ofReal]
            rw [hcos]; linear_combination -(Real.sin s : ℂ) * (Real.sin t : ℂ) * Complex.I_sq
          · simp [suNIRot, suNBlock, hci, hcr, Ne.symm hci, Ne.symm hcr, hij, hij.symm]
      · rw [Finset.sum_eq_single r (fun k _ hkr => by simp [suNIRot, suNBlock, hri, hrj, Ne.symm hkr]) (fun h0 => absurd (Finset.mem_univ _) h0)]
        by_cases hrc : r = c <;> [ (subst hrc; simp [suNIRot, suNBlock, hri, hrj]); simp [suNIRot, suNBlock, hri, hrj, hrc] ]

lemma suNCartanGen_diag_im {N : ℕ} (m : Fin (N - 1)) (i : Fin N) : (suNCartanGen m i i).im = 0 := by
  have h := congrArg Complex.im (congrFun (congrFun (suNGen_isHermitian N (Sum.inl m)) i) i)
  simp only [suNGen, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at h; linarith

lemma suNCartanGen_diag_ofReal {N : ℕ} (m : Fin (N - 1)) (i : Fin N) : ((suNCartanGen m i i).re : ℂ) = suNCartanGen m i i :=
  Complex.ext (by simp) (by simp [suNCartanGen_diag_im m i])

lemma suNCartanGen_offdiag {N : ℕ} (m : Fin (N - 1)) {i j : Fin N} (hij : i ≠ j) : suNCartanGen m i j = 0 := by
  simp [suNCartanGen, hij]

private lemma suNAngle_cartan {N : ℕ} (m : Fin (N - 1)) (s : ℝ) (i : Fin N) :
    suNAngle N (fun k : Fin (N - 1) => s * (suNCartanGen m ⟨k.1, by omega⟩ ⟨k.1, by omega⟩).re) i = s * (suNCartanGen m i i).re := by
  unfold suNAngle; split_ifs with hi
  · rfl
  · have hN : 1 ≤ N := Nat.pos_of_ne_zero (Nat.ne_zero_of_lt i.isLt)
    let iL : Fin N := ⟨N - 1, by omega⟩
    have hiL : i = iL := Fin.ext (by have := i.isLt; dsimp [iL]; omega)
    have htr : ∑ j : Fin N, (suNCartanGen m j j).re = 0 := by
      simpa [suNGen, Matrix.trace, Matrix.diag] using congrArg Complex.re (suNGen_trace_zero N (Sum.inl m))
    have hsplit : ∑ j : Fin N, (suNCartanGen m j j).re =
        (∑ k : Fin (N - 1), (suNCartanGen m ⟨k.1, by omega⟩ ⟨k.1, by omega⟩).re) + (suNCartanGen m iL iL).re := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ iL), add_comm]; congr 1
      refine Finset.sum_bij (fun (j : Fin N) hj => (⟨j.1, by have hjne : j.1 ≠ N - 1 := fun h => (Finset.mem_erase.mp hj).1 (Fin.ext (by simpa [iL] using h)); have := j.isLt; omega⟩ : Fin (N - 1)))
        (fun _ _ => Finset.mem_univ _) (fun j₁ _ j₂ _ h => Fin.ext (congrArg (fun x : Fin (N - 1) => x.1) h))
        (fun k _ => ⟨⟨k.1, by omega⟩, Finset.mem_erase.mpr ⟨fun h => by have := congrArg Fin.val h; dsimp [iL] at this; omega, Finset.mem_univ _⟩, Fin.ext rfl⟩) (fun _ _ => rfl)
    rw [← Finset.mul_sum, hiL]
    have hneg : -(∑ k : Fin (N - 1), (suNCartanGen m ⟨k.1, by omega⟩ ⟨k.1, by omega⟩).re) = (suNCartanGen m iL iL).re := by linarith
    calc -(s * ∑ k : Fin (N - 1), (suNCartanGen m ⟨k.1, by omega⟩ ⟨k.1, by omega⟩).re)
        = s * -(∑ k : Fin (N - 1), (suNCartanGen m ⟨k.1, by omega⟩ ⟨k.1, by omega⟩).re) := by ring
      _ = s * (suNCartanGen m iL iL).re := by rw [hneg]

/-- Explicit 1-parameter subgroup `suNExp N a s = exp(i s T^a) ∈ CompactSU N`. -/
def suNExp (N : ℕ) : SUNGenIdx N → ℝ → CompactSU N
  | Sum.inl m, s => suNTorus N (fun k => s * (suNCartanGen m ⟨k.1, by omega⟩ ⟨k.1, by omega⟩).re)
  | Sum.inr (Sum.inl pq), s => suNIRot pq.1.1 pq.1.2 (ne_of_lt pq.2) (s / 2)
  | Sum.inr (Sum.inr pq), s => suNRot pq.1.1 pq.1.2 (ne_of_lt pq.2) (s / 2)

theorem suNExp_zero (N : ℕ) (a : SUNGenIdx N) : suNExp N a 0 = 1 := by
  rcases a with m | pq | pq
  · simp only [suNExp, zero_mul]; exact suNTorus_zero N
  · simpa [suNExp] using suNIRot_zero pq.1.1 pq.1.2 (ne_of_lt pq.2)
  · simpa [suNExp] using suNRot_zero pq.1.1 pq.1.2 (ne_of_lt pq.2)

theorem suNExp_add (N : ℕ) (a : SUNGenIdx N) (s t : ℝ) : suNExp N a (s + t) = suNExp N a s * suNExp N a t := by
  rcases a with m | pq | pq
  · simp only [suNExp, ← suNTorus_add]; congr 1; funext k; simp only [Pi.add_apply]; ring
  · simp only [suNExp, add_div]; exact suNIRot_add pq.1.1 pq.1.2 (ne_of_lt pq.2) (s / 2) (t / 2)
  · simp only [suNExp, add_div]; exact suNRot_add pq.1.1 pq.1.2 (ne_of_lt pq.2) (s / 2) (t / 2)

theorem suNExp_neg (N : ℕ) (a : SUNGenIdx N) (s : ℝ) : suNExp N a (-s) = (suNExp N a s)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← suNExp_add, neg_add_cancel, suNExp_zero])

theorem continuous_suNExp (N : ℕ) (a : SUNGenIdx N) : Continuous (suNExp N a) := by
  rcases a with m | pq | pq
  · exact (continuous_suNTorus N).comp (continuous_pi fun _ => continuous_id.mul continuous_const)
  · refine Continuous.subtype_mk (continuous_pi fun r => continuous_pi fun c => ?_) _
    change Continuous fun s : ℝ => (suNIRot pq.1.1 pq.1.2 (ne_of_lt pq.2) (s / 2)).1 r c
    simp only [suNIRot, suNBlock, Matrix.of_apply]; split_ifs <;> continuity
  · refine Continuous.subtype_mk (continuous_pi fun r => continuous_pi fun c => ?_) _
    change Continuous fun s : ℝ => (suNRot pq.1.1 pq.1.2 (ne_of_lt pq.2) (s / 2)).1 r c
    simp only [suNRot, suNBlock, Matrix.of_apply]; split_ifs <;> continuity

/-- Exact tangent vector at `s = 0`: `(d/ds)|_{s=0} suNExp N a s = i • suNGen N a`. -/
theorem hasDerivAt_suNExp_zero (N : ℕ) (a : SUNGenIdx N) (r c : Fin N) :
    HasDerivAt (fun s : ℝ => (suNExp N a s).1 r c) ((Complex.I • suNGen N a) r c) 0 := by
  rcases a with m | pq | pq
  · by_cases hrc : r = c
    · subst hrc
      have hfun : (fun s : ℝ => (suNExp N (Sum.inl m) s).1 r r) = fun s : ℝ => Complex.exp ((s : ℂ) * (Complex.I * suNCartanGen m r r)) := funext fun s => by
        simp only [suNExp, suNTorus, Matrix.diagonal_apply_eq, suNTorusDiag_eq, suNAngle_cartan]; congr 1; rw [Complex.ofReal_mul, suNCartanGen_diag_ofReal]; ring
      rw [hfun]; simpa [suNGen] using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const (Complex.I * suNCartanGen m r r)).cexp
    · simp only [suNExp, suNTorus, Matrix.diagonal_apply_ne _ hrc, suNGen, Matrix.smul_apply, suNCartanGen_offdiag m hrc, smul_zero]
      exact hasDerivAt_const (0 : ℝ) (0 : ℂ)
  · have hij : pq.1.1 ≠ pq.1.2 := ne_of_lt pq.2
    have hcos : HasDerivAt (fun s : ℝ => (Real.cos (s / 2) : ℂ)) 0 0 := by
      simpa using ((Real.hasDerivAt_cos (0 / 2)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).div_const 2)).ofReal_comp
    have hisin : HasDerivAt (fun s : ℝ => Complex.I * (Real.sin (s / 2) : ℂ)) (Complex.I * (1 / 2 : ℂ)) 0 := by
      simpa [one_div] using (((Real.hasDerivAt_sin (0 / 2)).comp (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).div_const 2)).ofReal_comp).const_mul Complex.I
    simp only [suNExp, suNIRot, suNBlock, Matrix.of_apply, suNGen, offDiagSymGen, offDiagGen, Matrix.smul_apply, smul_eq_mul, star_div₀, star_one, star_ofNat]
    by_cases h1 : r = pq.1.1 ∧ c = pq.1.1
    · rcases h1 with ⟨rfl, rfl⟩; simpa [hij, hij.symm] using hcos
    · by_cases h2 : r = pq.1.1 ∧ c = pq.1.2
      · rcases h2 with ⟨rfl, rfl⟩; simpa [hij, hij.symm] using hisin
      · by_cases h3 : r = pq.1.2 ∧ c = pq.1.1
        · rcases h3 with ⟨rfl, rfl⟩; simpa only [hij, hij.symm, and_self, and_false, false_and, ↓reduceIte, neg_star_I_mul_ofReal, zero_add] using hisin
        · by_cases h4 : r = pq.1.2 ∧ c = pq.1.2
          · rcases h4 with ⟨rfl, rfl⟩; simpa only [hij, hij.symm, and_self, and_false, false_and, ↓reduceIte, star_ofReal_C, add_zero, mul_zero] using hcos
          · simp only [h1, h2, h3, h4, ↓reduceIte, add_zero, mul_zero]; exact hasDerivAt_const (0 : ℝ) _
  · have hij : pq.1.1 ≠ pq.1.2 := ne_of_lt pq.2
    have hhalf : HasDerivAt (fun s : ℝ => s / 2) (1 / 2 : ℝ) 0 := (hasDerivAt_id (0 : ℝ)).div_const 2
    have hrot : HasDerivAt (fun u : ℝ => (suNRot pq.1.1 pq.1.2 hij u).1 r c)
        (Matrix.single pq.1.1 pq.1.2 (1 : ℂ) r c - Matrix.single pq.1.2 pq.1.1 (1 : ℂ) r c) ((fun s : ℝ => s / 2) 0) := by
      simpa using hasDerivAt_suNRot pq.1.1 pq.1.2 hij r c
    have hcomp := hrot.scomp (0 : ℝ) hhalf
    have hval : (1 / 2 : ℝ) • (Matrix.single pq.1.1 pq.1.2 (1 : ℂ) r c - Matrix.single pq.1.2 pq.1.1 (1 : ℂ) r c) =
        (Complex.I • suNGen N (Sum.inr (Sum.inr pq))) r c := by
      rw [Complex.real_smul]
      simp only [suNGen, offDiagAntiGen, offDiagGen, Matrix.smul_apply, Matrix.of_apply, Matrix.single,
        smul_eq_mul, star_neg, star_div₀, Complex.star_def, Complex.conj_I, star_ofNat, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
      by_cases h1 : r = pq.1.1 ∧ c = pq.1.2
      · rcases h1 with ⟨rfl, rfl⟩; simp only [hij, hij.symm, and_self, ↓reduceIte, sub_zero, add_zero]; ring_nf; rw [Complex.I_sq]; norm_num
      · by_cases h2 : r = pq.1.2 ∧ c = pq.1.1
        · rcases h2 with ⟨rfl, rfl⟩; simp only [hij, hij.symm, and_self, ↓reduceIte, zero_sub, zero_add]; ring_nf; rw [Complex.I_sq]; norm_num
        · simp [h1, h2, show ¬(pq.1.1 = r ∧ pq.1.2 = c) from fun ⟨a, b⟩ => h1 ⟨a.symm, b.symm⟩,
            show ¬(pq.1.2 = r ∧ pq.1.1 = c) from fun ⟨a, b⟩ => h2 ⟨a.symm, b.symm⟩]
    exact hcomp.congr_deriv hval

/-- Left-invariant directional derivative and bi-invariant Casimir–Laplacian on `CompactSU N`. -/
def suNLeftDeriv (N : ℕ) (a : SUNGenIdx N) (f : CompactSU N → ℂ) (U : CompactSU N) : ℂ :=
  deriv (fun s : ℝ => f (U * suNExp N a s)) 0
def suNGroupLaplacian (N : ℕ) (f : CompactSU N → ℂ) (U : CompactSU N) : ℂ :=
  ∑ a : SUNGenIdx N, suNLeftDeriv N a (suNLeftDeriv N a f) U

/-- General Lie-group integration by parts on any compact group with right-invariant Haar measure. -/
theorem integral_leftDeriv_mul_general {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulRightInvariant μ]
    {γ : ℝ → G} (hγ0 : γ 0 = 1) {f g f' g' : G → ℂ} (hf : Continuous f) (hg : Continuous g) (hf' : Continuous f') (hg' : Continuous g')
    (hdf : ∀ U s, HasDerivAt (fun t : ℝ => f (U * γ t)) (f' (U * γ s)) s)
    (hdg : ∀ U s, HasDerivAt (fun t : ℝ => g (U * γ t)) (g' (U * γ s)) s) :
    ∫ U, deriv (fun t : ℝ => f (U * γ t)) 0 * g U ∂μ = -∫ U, f U * deriv (fun t : ℝ => g (U * γ t)) 0 ∂μ := by
  have hconst (s : ℝ) : ∫ U, f (U * γ s) * g (U * γ s) ∂μ = ∫ U, f U * g U ∂μ :=
    integral_mul_right_eq_self (μ := μ) (fun U => f U * g U) (γ s)
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn ((hf'.mul hg).add (hf.mul hg')).continuousOn
  have hdiff : HasDerivAt (fun s : ℝ => ∫ U, f (U * γ s) * g (U * γ s) ∂μ)
      (∫ U, (f' (U * γ 0) * g (U * γ 0) + f (U * γ 0) * g' (U * γ 0)) ∂μ) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one)
      (Filter.Eventually.of_forall fun _ => ((hf.comp (continuous_id.mul continuous_const)).mul (hg.comp (continuous_id.mul continuous_const))).aestronglyMeasurable)
      (((hf.comp (continuous_id.mul continuous_const)).mul (hg.comp (continuous_id.mul continuous_const))).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      ((((hf'.comp (continuous_id.mul continuous_const)).mul (hg.comp (continuous_id.mul continuous_const))).add
        ((hf.comp (continuous_id.mul continuous_const)).mul (hg'.comp (continuous_id.mul continuous_const)))).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun U s _ => hM (U * γ s) (Set.mem_univ _)) (integrable_const M)
      (Filter.Eventually.of_forall fun U s _ => (hdf U s).mul (hdg U s))).2
  have h0 : ∫ U, (f' U * g U + f U * g' U) ∂μ = 0 := by
    rw [show (fun s : ℝ => ∫ U, f (U * γ s) * g (U * γ s) ∂μ) = fun _ => ∫ U, f U * g U ∂μ from funext hconst] at hdiff
    simpa [hγ0, mul_one] using hdiff.unique (hasDerivAt_const (0 : ℝ) _)
  simp_rw [show ∀ U, deriv (fun t : ℝ => f (U * γ t)) 0 = f' U from fun U => by simpa [hγ0, mul_one] using (hdf U 0).deriv,
    show ∀ U, deriv (fun t : ℝ => g (U * γ t)) 0 = g' U from fun U => by simpa [hγ0, mul_one] using (hdg U 0).deriv]
  have hint1 : Integrable (fun U => f' U * g U) μ := (hf'.mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun U => f U * g' U) μ := (hf.mul hg').integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_add hint1 hint2] at h0; exact eq_neg_of_add_eq_zero_left h0

/-- General self-adjointness of a sum of squared directional derivatives on a compact group. -/
theorem integral_laplacian_mul_general {G ι : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G] [BorelSpace G] [Fintype ι]
    (μ : Measure G) [IsProbabilityMeasure μ] [Measure.IsMulRightInvariant μ]
    (γ : ι → ℝ → G) (hγ0 : ∀ a, γ a 0 = 1) {f g : G → ℂ} (hf : Continuous f) (hg : Continuous g)
    (f1 f2 g1 g2 : ι → G → ℂ) (hf1 : ∀ a, Continuous (f1 a)) (hf2 : ∀ a, Continuous (f2 a))
    (hg1 : ∀ a, Continuous (g1 a)) (hg2 : ∀ a, Continuous (g2 a))
    (hdf1 : ∀ a U s, HasDerivAt (fun t => f (U * γ a t)) (f1 a (U * γ a s)) s)
    (hdf2 : ∀ a U s, HasDerivAt (fun t => f1 a (U * γ a t)) (f2 a (U * γ a s)) s)
    (hdg1 : ∀ a U s, HasDerivAt (fun t => g (U * γ a t)) (g1 a (U * γ a s)) s)
    (hdg2 : ∀ a U s, HasDerivAt (fun t => g1 a (U * γ a t)) (g2 a (U * γ a s)) s) :
    ∫ U, (∑ a : ι, deriv (fun s => deriv (fun t => f (U * γ a s * γ a t)) 0) 0) * g U ∂μ =
      ∫ U, f U * (∑ a : ι, deriv (fun s => deriv (fun t => g (U * γ a s * γ a t)) 0) 0) ∂μ := by
  have h1f (a : ι) : (fun U => deriv (fun t => f (U * γ a t)) 0) = f1 a := funext fun U => by simpa [hγ0] using (hdf1 a U 0).deriv
  have h2f (a : ι) : (fun U => deriv (fun s => deriv (fun t => f (U * γ a s * γ a t)) 0) 0) = f2 a := funext fun U => by
    simp_rw [fun s => congrFun (h1f a) (U * γ a s)]; simpa [hγ0] using (hdf2 a U 0).deriv
  have h1g (a : ι) : (fun U => deriv (fun t => g (U * γ a t)) 0) = g1 a := funext fun U => by simpa [hγ0] using (hdg1 a U 0).deriv
  have h2g (a : ι) : (fun U => deriv (fun s => deriv (fun t => g (U * γ a s * γ a t)) 0) 0) = g2 a := funext fun U => by
    simp_rw [fun s => congrFun (h1g a) (U * γ a s)]; simpa [hγ0] using (hdg2 a U 0).deriv
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum _ fun a _ => by rw [show (fun U => deriv (fun s => deriv (fun t => f (U * γ a s * γ a t)) 0) 0 * g U) = fun U => f2 a U * g U from funext fun U => by rw [congrFun (h2f a) U]]; exact ((hf2 a).mul hg).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _),
    integral_finsetSum _ fun a _ => by rw [show (fun U => f U * deriv (fun s => deriv (fun t => g (U * γ a s * γ a t)) 0) 0) = fun U => f U * g2 a U from funext fun U => by rw [congrFun (h2g a) U]]; exact (hf.mul (hg2 a)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)]
  refine Finset.sum_congr rfl fun a _ => ?_
  simp_rw [fun U s => congrFun (h1f a) (U * γ a s), fun U s => congrFun (h1g a) (U * γ a s)]
  rw [integral_leftDeriv_mul_general μ (hγ0 a) (hf1 a) hg (hf2 a) (hg1 a) (hdf2 a) (hdg1 a),
    show (fun U => f1 a U * deriv (fun t => g (U * γ a t)) 0) = fun U => deriv (fun t => f (U * γ a t)) 0 * g1 a U from
      funext fun U => by rw [congrFun (h1f a) U, congrFun (h1g a) U],
    integral_leftDeriv_mul_general μ (hγ0 a) hf (hg1 a) (hf1 a) (hg2 a) (hdf1 a) (hdg2 a), neg_neg]

theorem integral_suNLeftDeriv_mul {N : ℕ} (a : SUNGenIdx N) {f g f' g' : CompactSU N → ℂ}
    (hf : Continuous f) (hg : Continuous g) (hf' : Continuous f') (hg' : Continuous g')
    (hdf : ∀ U s, HasDerivAt (fun t : ℝ => f (U * suNExp N a t)) (f' (U * suNExp N a s)) s)
    (hdg : ∀ U s, HasDerivAt (fun t : ℝ => g (U * suNExp N a t)) (g' (U * suNExp N a s)) s) :
    ∫ U, suNLeftDeriv N a f U * g U ∂(suNHaarMeasure N) = -∫ U, f U * suNLeftDeriv N a g U ∂(suNHaarMeasure N) :=
  integral_leftDeriv_mul_general (suNHaarMeasure N) (suNExp_zero N a) hf hg hf' hg' hdf hdg

theorem integral_suNGroupLaplacian_mul {N : ℕ} {f g : CompactSU N → ℂ} (hf : Continuous f) (hg : Continuous g)
    (f1 f2 g1 g2 : SUNGenIdx N → CompactSU N → ℂ) (hf1 : ∀ a, Continuous (f1 a)) (hf2 : ∀ a, Continuous (f2 a))
    (hg1 : ∀ a, Continuous (g1 a)) (hg2 : ∀ a, Continuous (g2 a))
    (hdf1 : ∀ a U s, HasDerivAt (fun t => f (U * suNExp N a t)) (f1 a (U * suNExp N a s)) s)
    (hdf2 : ∀ a U s, HasDerivAt (fun t => f1 a (U * suNExp N a t)) (f2 a (U * suNExp N a s)) s)
    (hdg1 : ∀ a U s, HasDerivAt (fun t => g (U * suNExp N a t)) (g1 a (U * suNExp N a s)) s)
    (hdg2 : ∀ a U s, HasDerivAt (fun t => g1 a (U * suNExp N a t)) (g2 a (U * suNExp N a s)) s) :
    ∫ U, suNGroupLaplacian N f U * g U ∂(suNHaarMeasure N) = ∫ U, f U * suNGroupLaplacian N g U ∂(suNHaarMeasure N) :=
  integral_laplacian_mul_general (suNHaarMeasure N) (suNExp N) (suNExp_zero N) hf hg f1 f2 g1 g2 hf1 hf2 hg1 hg2 hdf1 hdf2 hdg1 hdg2

/-! ### 2. Exact Casimir Eigenvalue on Every `suNGroupIrrep` -/

/-- `suNGen N a` viewed as an element of `SL N = sl_N(ℂ)`. -/
def suNGenSL (N : ℕ) (a : SUNGenIdx N) : SL N := ⟨suNGen N a, LinearMap.mem_ker.mpr (suNGen_trace_zero N a)⟩

private lemma slN_sum_val {N : ℕ} {ι : Type*} (s : Finset ι) (g : ι → SL N) : (∑ k ∈ s, g k).val = ∑ k ∈ s, (g k).val := by
  classical induction s using Finset.induction with | empty => rfl | insert a s ha ih => simp only [Finset.sum_insert ha]; exact congrArg ((g a).val + ·) ih

lemma slN_eq_sum_suNGen {N : ℕ} (hN : 1 ≤ N) (Z : SL N) :
    Z = ∑ b : SUNGenIdx N, (2 * (Z.1 * suNGen N b).trace) • suNGenSL N b := by
  apply Subtype.ext; ext i j; rw [slN_sum_val, Matrix.sum_apply]
  have h1 : ∑ b : SUNGenIdx N, ((2 * (Z.1 * suNGen N b).trace) • suNGenSL N b).1 i j =
      ∑ k : Fin N, ∑ l : Fin N, (2 * Z.1 k l) * ∑ b : SUNGenIdx N, suNGen N b l k * suNGen N b i j := by
    have hpt (b : SUNGenIdx N) : ((2 * (Z.1 * suNGen N b).trace) • suNGenSL N b).1 i j =
        ∑ k : Fin N, ∑ l : Fin N, (2 * Z.1 k l) * (suNGen N b l k * suNGen N b i j) := by
      change (2 * (Z.1 * suNGen N b).trace) * suNGen N b i j = _
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    simp_rw [hpt]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun k _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun l _ => (Finset.mul_sum _ _ _).symm
  rw [h1]; simp_rw [suN_fierz_completeness hN]
  have htr : Z.1.trace = 0 := LinearMap.mem_ker.mp Z.2
  have hinner (k : Fin N) : ∑ l : Fin N, (2 * Z.1 k l) *
      ((1 / 2 : ℂ) * ((if l = j then 1 else 0) * (if k = i then 1 else 0) -
        (1 / (N : ℂ)) * (if l = k then 1 else 0) * (if i = j then 1 else 0))) =
      (if k = i then Z.1 k j else 0) - (1 / (N : ℂ)) * (if i = j then Z.1 k k else 0) := by
    have hpt (l : Fin N) : (2 * Z.1 k l) * ((1 / 2 : ℂ) * ((if l = j then 1 else 0) * (if k = i then 1 else 0) -
        (1 / (N : ℂ)) * (if l = k then 1 else 0) * (if i = j then 1 else 0))) =
        (if l = j then (if k = i then Z.1 k l else 0) else 0) - (if l = k then (1 / (N : ℂ)) * (if i = j then Z.1 k l else 0) else 0) := by
      split_ifs <;> ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_ite_eq']; simp
  simp_rw [hinner, Finset.sum_sub_distrib, Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, ← Finset.mul_sum]; change Z.1 i i = Z.1 i i - (1 / (N : ℂ)) * Z.1.trace; rw [htr, mul_zero, sub_zero]
  · simp [hij]

/-- Quadratic Casimir endomorphism `∑_a (dρ T^a)^2` on `SUNIrrepSpace N lam`. -/
def suNCasimirEnd (N : ℕ) (lam : Fin N → ℕ) : Module.End ℂ (SUNIrrepSpace N lam) :=
  ∑ a : SUNGenIdx N, LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam) (suNGenSL N a) *
    LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam) (suNGenSL N a)

private lemma sum_skew_sym_eq_zero {ι M : Type*} [Fintype ι] [AddCommGroup M] [Module ℂ M]
    (c : ι → ι → ℂ) (f : ι → ι → M) (hc : ∀ a b, c a b + c b a = 0) (hf : ∀ a b, f b a = f a b) :
    ∑ a : ι, ∑ b : ι, c a b • f a b = 0 := by
  have hS : (∑ a, ∑ b, c a b • f a b) + (∑ a, ∑ b, c a b • f a b) = 0 := by
    calc (∑ a, ∑ b, c a b • f a b) + (∑ a, ∑ b, c a b • f a b)
        = (∑ a, ∑ b, c a b • f a b) + (∑ a, ∑ b, c b a • f b a) := by congr 1; exact Finset.sum_comm
      _ = ∑ a, ∑ b, (c a b + c b a) • f a b := by
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun a _ => ?_
          rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ => by rw [hf b a, add_smul]
      _ = 0 := Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by rw [hc a b, zero_smul]
  exact (smul_eq_zero.mp (by rw [two_smul]; exact hS : (2 : ℂ) • (∑ a, ∑ b, c a b • f a b) = 0)).resolve_left (by norm_num)

private lemma suNCasimirEnd_comm {N : ℕ} (hN : 1 ≤ N) (lam : Fin N → ℕ) (Y : SL N) (v : SUNIrrepSpace N lam) :
    LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam) Y (suNCasimirEnd N lam v) =
      suNCasimirEnd N lam (LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam) Y v) := by
  let dρ := LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam)
  let c : SUNGenIdx N → SUNGenIdx N → ℂ := fun a b => 2 * (⁅Y, suNGenSL N a⁆.1 * suNGen N b).trace
  have hanti (a b : SUNGenIdx N) : c a b + c b a = 0 := by
    have htr (A B : Matrix (Fin N) (Fin N) ℂ) : ((Y.1 * A - A * Y.1) * B).trace = (Y.1 * (A * B)).trace - (Y.1 * (B * A)).trace := by
      rw [sub_mul, Matrix.trace_sub, Matrix.mul_assoc]; congr 1
      rw [Matrix.trace_mul_comm (A * Y.1) B, ← Matrix.mul_assoc, Matrix.trace_mul_comm (B * A) Y.1]
    change 2 * ((Y.1 * suNGen N a - suNGen N a * Y.1) * suNGen N b).trace +
      2 * ((Y.1 * suNGen N b - suNGen N b * Y.1) * suNGen N a).trace = 0
    rw [htr, htr]; ring
  apply sub_eq_zero.mp
  have hstep : dρ Y (suNCasimirEnd N lam v) - suNCasimirEnd N lam (dρ Y v) =
      ∑ a : SUNGenIdx N, (dρ ⁅Y, suNGenSL N a⁆ (dρ (suNGenSL N a) v) + dρ (suNGenSL N a) (dρ ⁅Y, suNGenSL N a⁆ v)) := by
    simp only [suNCasimirEnd, LinearMap.sum_apply, map_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    have hbr (w : SUNIrrepSpace N lam) : dρ ⁅Y, suNGenSL N a⁆ w = dρ Y (dρ (suNGenSL N a) w) - dρ (suNGenSL N a) (dρ Y w) := by
      change ⁅⁅Y, suNGenSL N a⁆, w⁆ = ⁅Y, ⁅suNGenSL N a, w⁆⁆ - ⁅suNGenSL N a, ⁅Y, w⁆⁆; rw [leibniz_lie]; abel
    rw [Module.End.mul_apply, Module.End.mul_apply, hbr, hbr, map_sub]; abel
  rw [hstep]
  have hexp (a : SUNGenIdx N) : dρ ⁅Y, suNGenSL N a⁆ (dρ (suNGenSL N a) v) + dρ (suNGenSL N a) (dρ ⁅Y, suNGenSL N a⁆ v) =
      ∑ b : SUNGenIdx N, c a b • (dρ (suNGenSL N b) (dρ (suNGenSL N a) v) + dρ (suNGenSL N a) (dρ (suNGenSL N b) v)) := by
    conv_lhs => rw [slN_eq_sum_suNGen hN ⁅Y, suNGenSL N a⁆]
    simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, ← Finset.sum_add_distrib, smul_add, c]
  simp_rw [hexp]
  exact sum_skew_sym_eq_zero c (fun a b => dρ (suNGenSL N b) (dρ (suNGenSL N a) v) + dρ (suNGenSL N a) (dρ (suNGenSL N b) v)) hanti (fun _ _ => add_comm _ _)

lemma suNCartanGen_sum_sq {N : ℕ} (hN : 1 ≤ N) (i j : Fin N) :
    ∑ m : Fin (N - 1), suNCartanGen m i i * suNCartanGen m j j = (1 / 2 : ℂ) * ((if i = j then 1 else 0) - 1 / (N : ℂ)) := by
  have h := suN_fierz_completeness hN i i j j
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type] at h
  have h0 (c : ℂ) (pq : OffDiagPair N) : offDiagGen c pq i i = 0 := by
    simp only [offDiagGen, Matrix.of_apply]; have hne := ne_of_lt pq.2
    simp [show ¬(i = pq.1.1 ∧ i = pq.1.2) from fun ⟨a, b⟩ => hne (a.symm.trans b),
      show ¬(i = pq.1.2 ∧ i = pq.1.1) from fun ⟨a, b⟩ => hne (b.symm.trans a)]
  have hoff1 : ∑ pq : OffDiagPair N, offDiagSymGen pq i i * offDiagSymGen pq j j = 0 := Finset.sum_eq_zero fun pq _ => by rw [offDiagSymGen, h0, zero_mul]
  have hoff2 : ∑ pq : OffDiagPair N, offDiagAntiGen pq i i * offDiagAntiGen pq j j = 0 := Finset.sum_eq_zero fun pq _ => by rw [offDiagAntiGen, h0, zero_mul]
  by_cases hij : i = j <;> simp_all [suNGen]

private lemma suNCasimirEnd_hwVec_cartan {N : ℕ} (hN : 2 ≤ N) {lam : Fin N → ℕ}
    (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0) :
    ∑ m : Fin (N - 1), (LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam) (suNGenSL N (Sum.inl m)) *
        LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam) (suNGenSL N (Sum.inl m))) (suNIrrepHWVec N lam) =
      ((1 / 2 : ℂ) * ((∑ i : Fin N, ((lam i : ℂ) ^ 2)) - (∑ i : Fin N, (lam i : ℂ)) ^ 2 / (N : ℂ))) • suNIrrepHWVec N lam := by
  let dρ := LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam); let v := suNIrrepHWVec N lam
  have hv := suNIrrepHWVec_isHighestWeightVector hN hlam
  have hm (m : Fin (N - 1)) : dρ (suNGenSL N (Sum.inl m)) v = (∑ i : Fin N, (lam i : ℂ) * suNCartanGen m i i) • v :=
    hv.lie_cartan ⟨suNGenSL N (Sum.inl m), fun i j hij => suNCartanGen_offdiag m hij⟩
  have hsq (m : Fin (N - 1)) : (dρ (suNGenSL N (Sum.inl m)) * dρ (suNGenSL N (Sum.inl m))) v =
      ((∑ i : Fin N, (lam i : ℂ) * suNCartanGen m i i) * (∑ j : Fin N, (lam j : ℂ) * suNCartanGen m j j)) • v := by
    rw [Module.End.mul_apply, hm m, map_smul, hm m, smul_smul]
  change ∑ m : Fin (N - 1), (dρ (suNGenSL N (Sum.inl m)) * dρ (suNGenSL N (Sum.inl m))) v = _ • v
  simp_rw [hsq, ← Finset.sum_smul]; congr 1
  have hswap : ∑ m : Fin (N - 1), (∑ i : Fin N, (lam i : ℂ) * suNCartanGen m i i) * (∑ j : Fin N, (lam j : ℂ) * suNCartanGen m j j) =
      ∑ i : Fin N, ∑ j : Fin N, ((lam i : ℂ) * (lam j : ℂ)) * ∑ m : Fin (N - 1), suNCartanGen m i i * suNCartanGen m j j := by
    have h1 (m : Fin (N - 1)) : (∑ i : Fin N, (lam i : ℂ) * suNCartanGen m i i) * (∑ j : Fin N, (lam j : ℂ) * suNCartanGen m j j) =
        ∑ i : Fin N, ∑ j : Fin N, ((lam i : ℂ) * (lam j : ℂ)) * (suNCartanGen m i i * suNCartanGen m j j) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ => by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    simp_rw [h1]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
  rw [hswap]; simp_rw [suNCartanGen_sum_sq (by omega : 1 ≤ N)]
  have hpt (i j : Fin N) : ((lam i : ℂ) * (lam j : ℂ)) * ((1 / 2 : ℂ) * ((if i = j then 1 else 0) - 1 / (N : ℂ))) =
      (1 / 2 : ℂ) * ((if j = i then (lam i : ℂ) ^ 2 else 0) - (lam i : ℂ) * (lam j : ℂ) / (N : ℂ)) := by
    by_cases h : i = j <;> simp [h, eq_comm] <;> ring
  simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]
  congr 1; congr 1; simp_rw [← Finset.sum_div, ← Finset.mul_sum, ← Finset.sum_mul, sq]

private lemma suNCasimirEnd_hwVec_offDiag {N : ℕ} (hN : 2 ≤ N) {lam : Fin N → ℕ}
    (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0) :
    (∑ pq : OffDiagPair N, (LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam) (suNGenSL N (Sum.inr (Sum.inl pq))) *
        LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam) (suNGenSL N (Sum.inr (Sum.inl pq)))) (suNIrrepHWVec N lam)) +
      (∑ pq : OffDiagPair N, (LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam) (suNGenSL N (Sum.inr (Sum.inr pq))) *
        LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam) (suNGenSL N (Sum.inr (Sum.inr pq)))) (suNIrrepHWVec N lam)) =
      ((1 / 2 : ℂ) * ∑ i : Fin N, (lam i : ℂ) * ((N : ℂ) + 1 - 2 * ((i.1 : ℂ) + 1))) • suNIrrepHWVec N lam := by
  let dρ := LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam); let v := suNIrrepHWVec N lam
  have hv := suNIrrepHWVec_isHighestWeightVector hN hlam
  rw [← Finset.sum_add_distrib]
  have hpair (pq : OffDiagPair N) :
      (dρ (suNGenSL N (Sum.inr (Sum.inl pq))) * dρ (suNGenSL N (Sum.inr (Sum.inl pq)))) v +
      (dρ (suNGenSL N (Sum.inr (Sum.inr pq))) * dρ (suNGenSL N (Sum.inr (Sum.inr pq)))) v =
      ((1 / 2 : ℂ) * ((lam pq.1.1 : ℂ) - (lam pq.1.2 : ℂ))) • v := by
    have hij : pq.1.1 ≠ pq.1.2 := ne_of_lt pq.2
    let E : SL N := SpecialLinear.single pq.1.1 pq.1.2 hij (1 : ℂ)
    let F : SL N := SpecialLinear.single pq.1.2 pq.1.1 hij.symm (1 : ℂ)
    have hS : suNGenSL N (Sum.inr (Sum.inl pq)) = (1 / 2 : ℂ) • (E + F) := by
      apply Subtype.ext; ext r c
      change offDiagSymGen pq r c = (1 / 2 : ℂ) * (Matrix.single pq.1.1 pq.1.2 (1 : ℂ) r c + Matrix.single pq.1.2 pq.1.1 (1 : ℂ) r c)
      simp only [offDiagSymGen, offDiagGen, Matrix.of_apply, Matrix.single, star_div₀, star_one, star_ofNat]
      by_cases h1 : r = pq.1.1 ∧ c = pq.1.2
      · rcases h1 with ⟨rfl, rfl⟩; simp [hij, hij.symm]
      · by_cases h2 : r = pq.1.2 ∧ c = pq.1.1
        · rcases h2 with ⟨rfl, rfl⟩; simp [hij, hij.symm]
        · simp [h1, h2, show ¬(pq.1.1 = r ∧ pq.1.2 = c) from fun ⟨a, b⟩ => h1 ⟨a.symm, b.symm⟩, show ¬(pq.1.2 = r ∧ pq.1.1 = c) from fun ⟨a, b⟩ => h2 ⟨a.symm, b.symm⟩]
    have hA : suNGenSL N (Sum.inr (Sum.inr pq)) = (-(Complex.I / 2)) • (E - F) := by
      apply Subtype.ext; ext r c
      change offDiagAntiGen pq r c = (-(Complex.I / 2)) * (Matrix.single pq.1.1 pq.1.2 (1 : ℂ) r c - Matrix.single pq.1.2 pq.1.1 (1 : ℂ) r c)
      simp only [offDiagAntiGen, offDiagGen, Matrix.of_apply, Matrix.single, star_neg, star_div₀, Complex.star_def, Complex.conj_I, star_ofNat]
      by_cases h1 : r = pq.1.1 ∧ c = pq.1.2
      · rcases h1 with ⟨rfl, rfl⟩; simp [hij, hij.symm]
      · by_cases h2 : r = pq.1.2 ∧ c = pq.1.1
        · rcases h2 with ⟨rfl, rfl⟩; simp [hij, hij.symm]; ring
        · simp [h1, h2, show ¬(pq.1.1 = r ∧ pq.1.2 = c) from fun ⟨a, b⟩ => h1 ⟨a.symm, b.symm⟩, show ¬(pq.1.2 = r ∧ pq.1.1 = c) from fun ⟨a, b⟩ => h2 ⟨a.symm, b.symm⟩]
    have hEv : dρ E v = 0 := hv.lie_pos_root (slNRoot N pq.1.1 pq.1.2 hij)
      ((slNPosBase_isPos_iff hN hij).mpr pq.2) E (slN_single_mem_rootSpace hij)
    have hEF : ⁅E, F⁆ = (slNHij N pq.1.1 pq.1.2 : SL N) := by
      apply Subtype.ext; ext r c
      change (Matrix.single pq.1.1 pq.1.2 (1 : ℂ) * Matrix.single pq.1.2 pq.1.1 (1 : ℂ) -
        Matrix.single pq.1.2 pq.1.1 (1 : ℂ) * Matrix.single pq.1.1 pq.1.2 (1 : ℂ)) r c = (slNHij N pq.1.1 pq.1.2).1.1 r c
      rw [Matrix.sub_apply, Matrix.mul_apply, Matrix.mul_apply]
      have hm1 : ∑ k : Fin N, Matrix.single pq.1.1 pq.1.2 (1 : ℂ) r k * Matrix.single pq.1.2 pq.1.1 (1 : ℂ) k c = if r = pq.1.1 ∧ c = pq.1.1 then 1 else 0 := by
        rw [Finset.sum_eq_single pq.1.2 (fun k _ hk => by simp [Matrix.single, Ne.symm hk]) (fun h => absurd (Finset.mem_univ _) h)]
        by_cases h1 : r = pq.1.1 <;> by_cases h2 : c = pq.1.1 <;> simp [Matrix.single, h1, h2, eq_comm]
      have hm2 : ∑ k : Fin N, Matrix.single pq.1.2 pq.1.1 (1 : ℂ) r k * Matrix.single pq.1.1 pq.1.2 (1 : ℂ) k c = if r = pq.1.2 ∧ c = pq.1.2 then 1 else 0 := by
        rw [Finset.sum_eq_single pq.1.1 (fun k _ hk => by simp [Matrix.single, Ne.symm hk]) (fun h => absurd (Finset.mem_univ _) h)]
        by_cases h1 : r = pq.1.2 <;> by_cases h2 : c = pq.1.2 <;> simp [Matrix.single, h1, h2, eq_comm]
      rw [hm1, hm2]; by_cases hrc : r = c
      · subst hrc; rw [slNHij_val_diag]; by_cases h1 : r = pq.1.1 <;> by_cases h2 : r = pq.1.2 <;> simp_all
      · rw [(slNHij N pq.1.1 pq.1.2).2 r c hrc]
        simp [show ¬(r = pq.1.1 ∧ c = pq.1.1) from fun ⟨a, b⟩ => hrc (a.trans b.symm), show ¬(r = pq.1.2 ∧ c = pq.1.2) from fun ⟨a, b⟩ => hrc (a.trans b.symm)]
    have hbrv : dρ E (dρ F v) = ((lam pq.1.1 : ℂ) - (lam pq.1.2 : ℂ)) • v := by
      have h1 : dρ E (dρ F v) = dρ ⁅E, F⁆ v + dρ F (dρ E v) := by change ⁅E, ⁅F, v⁆⁆ = ⁅⁅E, F⁆, v⁆ + ⁅F, ⁅E, v⁆⁆; exact leibniz_lie E F v
      rw [h1, hEv, map_zero, add_zero, hEF]
      have hval : suNWeightFun lam (slNHij N pq.1.1 pq.1.2) = (lam pq.1.1 : ℂ) - (lam pq.1.2 : ℂ) := by
        simp only [suNWeightFun, LinearMap.coe_mk, AddHom.coe_mk, slNHij_val_diag, mul_sub, mul_ite, mul_one, mul_zero,
          Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      simpa [dρ, v, hval] using hv.lie_cartan (slNHij N pq.1.1 pq.1.2)
    rw [hS, hA, map_smul, map_smul, map_add, map_sub]
    have hI2 : (-(Complex.I / 2)) * (-(Complex.I / 2)) = -(1 / 4 : ℂ) := by ring_nf; rw [Complex.I_sq]; norm_num
    have h14 : (1 / 2 : ℂ) * (1 / 2 : ℂ) = 1 / 4 := by norm_num
    have hop : (((1 / 2 : ℂ) • (dρ E + dρ F)) * ((1 / 2 : ℂ) • (dρ E + dρ F))) v +
        (((-(Complex.I / 2)) • (dρ E - dρ F)) * ((-(Complex.I / 2)) • (dρ E - dρ F))) v =
        (1 / 2 : ℂ) • (dρ E (dρ F v) + dρ F (dρ E v)) := by
      simp only [Module.End.mul_apply, LinearMap.smul_apply, LinearMap.add_apply, LinearMap.sub_apply,
        map_smul, map_add, map_sub, smul_add, smul_sub, smul_smul, hI2, h14]; module
    rw [hop, hEv, map_zero, add_zero, hbrv, smul_smul]
  change ∑ pq : OffDiagPair N, ((dρ (suNGenSL N (Sum.inr (Sum.inl pq))) * dρ (suNGenSL N (Sum.inr (Sum.inl pq)))) v +
    (dρ (suNGenSL N (Sum.inr (Sum.inr pq))) * dρ (suNGenSL N (Sum.inr (Sum.inr pq)))) v) = _ • v
  simp_rw [hpair, ← Finset.sum_smul]; congr 1; rw [← Finset.mul_sum]; congr 1
  calc ∑ pq : OffDiagPair N, ((lam pq.1.1 : ℂ) - (lam pq.1.2 : ℂ))
      = ∑ p : Fin N, ∑ q : Fin N, if p < q then (lam p : ℂ) - (lam q : ℂ) else 0 := by
        rw [← Fintype.sum_prod_type', ← Finset.sum_filter]
        refine Finset.sum_bij (fun pq _ => pq.1) (fun pq _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, pq.2⟩)
          (fun _ _ _ _ h => Subtype.ext h) (fun pq hpq => ⟨⟨pq, (Finset.mem_filter.mp hpq).2⟩, Finset.mem_univ _, rfl⟩) (fun _ _ => rfl)
    _ = ∑ i : Fin N, ((Finset.univ.filter (fun q : Fin N => i < q)).card : ℂ) * (lam i : ℂ) -
        ∑ i : Fin N, ((Finset.univ.filter (fun p : Fin N => p < i)).card : ℂ) * (lam i : ℂ) := by
        have hsp (p q : Fin N) : (if p < q then (lam p : ℂ) - (lam q : ℂ) else 0) = (if p < q then (lam p : ℂ) else 0) - (if p < q then (lam q : ℂ) else 0) := by split_ifs <;> ring
        simp_rw [hsp, Finset.sum_sub_distrib]; congr 1
        · refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
        · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun i _ => by rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ i : Fin N, (lam i : ℂ) * ((N : ℂ) + 1 - 2 * ((i.1 : ℂ) + 1)) := by
        rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
        have hgt : (Finset.univ.filter (fun q : Fin N => i < q)).card = N - 1 - i.1 := by
          trans (Finset.range (N - 1 - i.1)).card
          · refine Finset.card_bij (fun q _ => q.1 - (i.1 + 1))
              (fun q hq => Finset.mem_range.mpr (by have := (Finset.mem_filter.mp hq).2; have := q.isLt; omega))
              (fun q₁ h₁ q₂ h₂ he => Fin.ext (by have := (Finset.mem_filter.mp h₁).2; have := (Finset.mem_filter.mp h₂).2; omega))
              (fun r hr => ⟨⟨r + i.1 + 1, by have := Finset.mem_range.mp hr; omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.lt_def.mpr (by dsimp; omega)⟩, by dsimp; omega⟩)
          · exact Finset.card_range _
        have hlt : (Finset.univ.filter (fun p : Fin N => p < i)).card = i.1 := card_filter_val_lt_fin (Nat.le_of_lt i.isLt)
        rw [hgt, hlt, Nat.cast_sub (by have := i.isLt; omega), Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]; ring

private lemma suNCasimirEnd_hwVec {N : ℕ} (hN : 2 ≤ N) {lam : Fin N → ℕ}
    (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0) :
    suNCasimirEnd N lam (suNIrrepHWVec N lam) = ((suNCasimir N lam : ℝ) : ℂ) • suNIrrepHWVec N lam := by
  rw [suNCasimirEnd, LinearMap.sum_apply, Fintype.sum_sum_type, Fintype.sum_sum_type,
    suNCasimirEnd_hwVec_cartan hN hlam, suNCasimirEnd_hwVec_offDiag hN hlam, ← add_smul]
  congr 1
  simp only [suNCasimir, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div, Complex.ofReal_sum,
    Complex.ofReal_pow, Complex.ofReal_natCast, Complex.ofReal_one, Complex.ofReal_ofNat, Complex.ofReal_add]
  rw [← mul_add]; congr 1
  have hsum_add : (∑ i : Fin N, (lam i : ℂ) ^ 2) + ∑ i : Fin N, (lam i : ℂ) * ((N : ℂ) + 1 - 2 * ((i.1 : ℂ) + 1)) =
      ∑ i : Fin N, (lam i : ℂ) * ((lam i : ℂ) + (N : ℂ) + 1 - 2 * ((i.1 : ℂ) + 1)) := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by ring
  linear_combination hsum_add

/-- **Exact Scalar Action of the Quadratic Casimir on Every Irreducible `SU(N)` Representation.** -/
theorem suNCasimirEnd_eq_smul {N : ℕ} (hN : 2 ≤ N) {lam : Fin N → ℕ}
    (hlam : Antitone lam ∧ lam ⟨N - 1, by omega⟩ = 0) :
    suNCasimirEnd N lam = ((suNCasimir N lam : ℝ) : ℂ) • (LinearMap.id : Module.End ℂ (SUNIrrepSpace N lam)) := by
  let P : Module.End ℂ (SUNIrrepSpace N lam) := suNCasimirEnd N lam - ((suNCasimir N lam : ℝ) : ℂ) • LinearMap.id
  let K : LieSubmodule ℂ (SL N) (SUNIrrepSpace N lam) :=
    { toSubmodule := LinearMap.ker P
      lie_mem := fun {Y v} hv => by
        have hP0 : suNCasimirEnd N lam v = ((suNCasimir N lam : ℝ) : ℂ) • v := sub_eq_zero.mp hv
        change suNCasimirEnd N lam (LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam) Y v) -
          ((suNCasimir N lam : ℝ) : ℂ) • LieModule.toEnd ℂ (SL N) (SUNIrrepSpace N lam) Y v = 0
        rw [← suNCasimirEnd_comm (by omega : 1 ≤ N) lam Y v, hP0, map_smul, sub_self] }
  have hmem : suNIrrepHWVec N lam ∈ K := by change P (suNIrrepHWVec N lam) = 0; simp [P, suNCasimirEnd_hwVec hN hlam]
  have htop : K = ⊤ := by
    let K_amb : LieSubmodule ℂ (SL N) (TensorSpace N (suNFundFactors N lam)) := K.map (suNIrrepSubmodule N lam).incl
    have hle : suNIrrepSubmodule N lam ≤ K_amb := (LieSubmodule.lieSpan_le).mpr (Set.singleton_subset_iff.mpr ⟨suNIrrepHWVec N lam, hmem, rfl⟩)
    exact eq_top_iff.mpr fun v _ => by obtain ⟨w, hw, hvw⟩ := hle v.2; exact (Subtype.ext hvw) ▸ hw
  exact sub_eq_zero.mp (LinearMap.ext fun v => by have hv : v ∈ K := htop ▸ trivial; exact hv)
end
end EverythingIsALie.YangMills2D.LieGroupHeatEquation
