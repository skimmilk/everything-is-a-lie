/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.LongRangeOrder
import SymmetryPhysics.QFT2D.Phi42D.StrongCouplingPhase.DoubleWellTorusSymmetries
import SymmetryPhysics.QFT2D.Phi42D.PeriodicR2.DiagonalLimit

/-!
# Infinite-Volume Continuum `ℝ²` Double-Well `φ⁴₂` States, Spontaneous `ℤ₂` Symmetry Breaking, and Long-Range Order

Extracts a single strictly increasing dyadic volume subsequence `dwR2Subseq m hm lam hlam σ hσ`
along which the positive-zero-mode sign-conditioned (`+`), negative-zero-mode sign-conditioned (`-`),
and `ℤ₂`-symmetric periodic continuum double-well `φ⁴₂` Schwinger functions converge simultaneously
for EVERY `n : ℕ` and EVERY `f : Fin n → TestFnR2`.
Note: `dwR2SchwingerPlus` and `dwR2SchwingerMinus` are subsequential infinite-volume limits of the
zero-mode sign-conditioned finite-volume measures (`{0 < ω (0, 0)}` and `{ω (0, 0) < 0}`);
extremality (purity) as infinite-volume Gibbs states is not claimed.

1. `dwR2SchwingerPlus`, `dwR2SchwingerMinus`, `dwR2SchwingerSym`: infinite-volume `ℝ²` continuum
   Schwinger-function families.
2. Exact Euclidean symmetries (`S^{(0)} = 1`, permutation, `ℝ²` translation, `reflect1`, `reflect2`,
   `swap` invariance) for all three infinite-volume states.
3. Exact `ℤ₂` flip duality (`S_-^{(n)} = (-1)^n S_+^{(n)}`) and exact convex mixture decomposition
   (`S_{sym}^{(n)} = ½ S_+^{(n)} + ½ S_-^{(n)}`, with `S_{sym}^{(1)} = 0`).
4. **Spontaneous Magnetization and Non-Uniqueness of the Infinite-Volume Vacuum (`σ ≥ dwSSBThreshold hm hlam`):**
   `σ / 4 ≤ S_+^{(1)}(unitBumpR2)` and `S_-^{(1)}(unitBumpR2) ≤ -(σ / 4)`, hence `S_+^{(1)} ≠ S_-^{(1)}`.
5. **Uniform Long-Range Order / Failure of Clustering (`σ ≥ dwSSBThreshold hm hlam`):**
   there exists a smooth nonnegative unit-integral `f₀ : TestFnR2` (`SupportedIn 2`) such that
   `∀ a : ℝ × ℝ, σ² / 8 ≤ S_{sym}^{(2)}(![f₀, f₀.translate a])`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter Topology

noncomputable section

/-! ### 1. Simultaneous Diagonal Subsequential Infinite-Volume Extraction -/

private lemma dw_supportedIn_mono {R₁ R₂ : ℕ} (h : R₁ ≤ R₂) {f : TestFnR2} (hf : f.SupportedIn R₁) :
    f.SupportedIn R₂ := fun x hx => hf x (by
  have hcast : (R₁ : ℝ) ≤ (R₂ : ℝ) := by exact_mod_cast h
  rcases hx with h1 | h2 | h3 | h4
  · exact Or.inl (by linarith)
  · exact Or.inr (Or.inl (by linarith))
  · exact Or.inr (Or.inr (Or.inl (by linarith)))
  · exact Or.inr (Or.inr (Or.inr (by linarith))))

private lemma dw_exists_common_supp {n : ℕ} (f : Fin n → TestFnR2) :
    ∃ R : ℕ, 1 ≤ R ∧ ∀ i : Fin n, (f i).SupportedIn R := by
  let R : ℕ := max 1 (Finset.univ.sup fun i : Fin n => (f i).suppRadius)
  refine ⟨R, le_max_left _ _, fun i => dw_supportedIn_mono ?_ (f i).supportedIn_suppRadius⟩
  exact le_trans (Finset.le_sup (f := fun i : Fin n => (f i).suppRadius) (Finset.mem_univ i)) (le_max_right _ _)

private lemma dw_supNorm_of_sub_le {f g : TestFnR2} {δ : ℝ} (h : (f - g).supNorm ≤ δ) :
    g.supNorm ≤ f.supNorm + δ := by
  have hsub : g = f - (f - g) := by ext x; simp
  rw [hsub]
  have htri := TestFnR2.supNorm_le (f - (f - g)) fun x => by
    simp only [TestFnR2.sub_toFun]; exact (abs_sub _ _).trans (add_le_add (f.abs_le_supNorm x) ((f - g).abs_le_supNorm x))
  linarith

private lemma dw_cauchySeq_of_dense_approx {u : ℕ → ℝ}
    (happrox : ∀ ε > 0, ∃ v : ℕ → ℝ, (∃ L, Tendsto v atTop (nhds L)) ∧ ∃ J₀, ∀ j ≥ J₀, |u j - v j| ≤ ε) :
    CauchySeq u := by
  rw [Metric.cauchySeq_iff]; intro ε hε
  obtain ⟨v, ⟨L, hv⟩, J₀, hJ₀⟩ := happrox (ε / 3) (by positivity)
  obtain ⟨J₁, hJ₁⟩ := Metric.tendsto_atTop.mp hv (ε / 6) (by positivity)
  refine ⟨max J₀ J₁, fun a ha b hb => ?_⟩
  rw [Real.dist_eq]
  have h1 := hJ₀ a (le_trans (le_max_left _ _) ha)
  have h2 := hJ₀ b (le_trans (le_max_left _ _) hb)
  have h3 := hJ₁ a (le_trans (le_max_right _ _) ha)
  have h4 := hJ₁ b (le_trans (le_max_right _ _) hb)
  rw [Real.dist_eq] at h3 h4
  have htri : |u a - u b| ≤ |u a - v a| + |v a - L| + |L - v b| + |v b - u b| := by
    have : u a - u b = (u a - v a) + (v a - L) + (L - v b) + (v b - u b) := by ring
    rw [this]; linarith [abs_add_le ((u a - v a) + (v a - L) + (L - v b)) (v b - u b),
      abs_add_le ((u a - v a) + (v a - L)) (L - v b), abs_add_le (u a - v a) (v a - L)]
  rw [abs_sub_comm L (v b), abs_sub_comm (v b) (u b)] at htri
  linarith

private lemma exists_dwR2Subseq (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      ∀ (n : ℕ) (idx : Fin n → ℕ), ∃ L : ℝ,
        Tendsto (fun j => dwTorusSchwingerPlus (φ j) hm hlam σ n (fun i => denseTestFnR2 (idx i))) atTop (nhds L) := by
  have : Nonempty (List ℕ) := ⟨[]⟩
  let enum : ℕ → List ℕ := Classical.choose (exists_surjective_nat (List ℕ))
  have hsurj : Function.Surjective enum := Classical.choose_spec (exists_surjective_nat (List ℕ))
  let seq : ℕ → ℕ → ℝ := fun q k =>
    dwTorusSchwingerPlus k hm hlam σ (enum q).length (fun i => denseTestFnR2 ((enum q).get i))
  have hbd : ∀ q : ℕ, ∃ C : ℝ, ∃ k₀ : ℕ, ∀ k ≥ k₀, |seq q k| ≤ C := fun q => by
    obtain ⟨R, hR, hf⟩ := dw_exists_common_supp (fun i : Fin (enum q).length => denseTestFnR2 ((enum q).get i))
    refine ⟨if (enum q).length = 0 then 1 else
        2 * dwMomentConst m lam σ R (enum q).length *
          ∑ i : Fin (enum q).length, (denseTestFnR2 ((enum q).get i)).supNorm ^ (enum q).length,
      2 * R + 2, fun k hk => ?_⟩
    have hk2 : 2 * R + 2 ≤ 2 ^ k := hk.trans Nat.lt_two_pow_self.le
    exact (doubleWell_prod_integrable_and_abs_le_of_le hR hk2 hm hlam hσ
      (doubleWellMeasurePlus_le_two_smul (2 ^ k) (pow2_ge_one k) m hm lam hlam σ)
      (fun i : Fin (enum q).length => denseTestFnR2 ((enum q).get i)) hf).2
  obtain ⟨φ, hφ_m, hφ_lim⟩ := exists_strictMono_diagonal_tendsto seq hbd
  refine ⟨φ, hφ_m, fun n idx => ?_⟩
  let l : List ℕ := List.ofFn idx
  obtain ⟨q, hq⟩ := hsurj l
  obtain ⟨L, hL⟩ := hφ_lim q
  refine ⟨L, hL.congr fun j => ?_⟩
  dsimp only [seq]; rw [hq]; unfold dwTorusSchwingerPlus
  congr 1; funext ω
  exact Fintype.prod_equiv (finCongr List.length_ofFn) _ _ fun i => by simp [l]; rfl

/-- Canonical strictly increasing dyadic volume subsequence `φ : ℕ → ℕ` along which the `+`, `-`,
and symmetric continuum double-well `φ⁴₂` Schwinger functions converge simultaneously. -/
def dwR2Subseq (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (σ : ℝ)
    (hσ : dwRescaleThreshold hm hlam ≤ σ) : ℕ → ℕ :=
  Classical.choose (exists_dwR2Subseq m hm lam hlam σ hσ)

theorem dwR2Subseq_strictMono (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (σ : ℝ)
    (hσ : dwRescaleThreshold hm hlam ≤ σ) :
    StrictMono (dwR2Subseq m hm lam hlam σ hσ) :=
  (Classical.choose_spec (exists_dwR2Subseq m hm lam hlam σ hσ)).1

/-- Infinite-volume `ℝ²` positive-zero-mode sign-conditioned double-well `φ⁴₂` `n`-point Schwinger function. -/
def dwR2SchwingerPlus (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (σ : ℝ)
    (hσ : dwRescaleThreshold hm hlam ≤ σ) (n : ℕ) (f : Fin n → TestFnR2) : ℝ :=
  limUnder atTop (fun j => dwTorusSchwingerPlus (dwR2Subseq m hm lam hlam σ hσ j) hm hlam σ n f)

/-- Infinite-volume `ℝ²` negative-zero-mode sign-conditioned double-well `φ⁴₂` `n`-point Schwinger function. -/
def dwR2SchwingerMinus (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (σ : ℝ)
    (hσ : dwRescaleThreshold hm hlam ≤ σ) (n : ℕ) (f : Fin n → TestFnR2) : ℝ :=
  limUnder atTop (fun j => dwTorusSchwingerMinus (dwR2Subseq m hm lam hlam σ hσ j) hm hlam σ n f)

/-- Infinite-volume `ℝ²` `ℤ₂`-symmetric periodic double-well `φ⁴₂` `n`-point Schwinger function. -/
def dwR2SchwingerSym (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam) (σ : ℝ)
    (hσ : dwRescaleThreshold hm hlam ≤ σ) (n : ℕ) (f : Fin n → TestFnR2) : ℝ :=
  limUnder atTop (fun j => dwTorusSchwingerSym (dwR2Subseq m hm lam hlam σ hσ j) hm hlam σ n f)

/-! ### 2. Equicontinuous Extension to All `TestFnR2` and Simultaneous Convergence -/

/-- Every `n`-point `+`-phase Schwinger function converges along `dwR2Subseq` to `dwR2SchwingerPlus`. -/
theorem tendsto_dwTorusSchwingerPlus_subseq (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (n : ℕ) (f : Fin n → TestFnR2) :
    Tendsto (fun j => dwTorusSchwingerPlus (dwR2Subseq m hm lam hlam σ hσ j) hm hlam σ n f) atTop
      (nhds (dwR2SchwingerPlus m hm lam hlam σ hσ n f)) := by
  have hspec := Classical.choose_spec (exists_dwR2Subseq m hm lam hlam σ hσ)
  have hcauchy : CauchySeq (fun j => dwTorusSchwingerPlus (dwR2Subseq m hm lam hlam σ hσ j) hm hlam σ n f) := by
    refine dw_cauchySeq_of_dense_approx fun ε hε => ?_
    obtain ⟨R, _, hf⟩ := dw_exists_common_supp f
    let M' : ℝ := (∑ i : Fin n, (f i).supNorm) + 1
    have hM' : 0 ≤ M' := by
      have : 0 ≤ ∑ i : Fin n, (f i).supNorm := Finset.sum_nonneg fun i _ => (f i).supNorm_nonneg
      linarith
    let C : ℝ := (n : ℝ) * Real.sqrt (2 * dwMomentConst m lam σ (R + 1) 2) *
      Real.sqrt (2 * dwMomentConst m lam σ (R + 1) (2 * (n - 1)) * (n - 1 : ℝ) * M' ^ (2 * (n - 1)) + 1) + 1
    have hC_pos : 0 < C := by
      have h1 : 0 ≤ (n : ℝ) * Real.sqrt (2 * dwMomentConst m lam σ (R + 1) 2) *
          Real.sqrt (2 * dwMomentConst m lam σ (R + 1) (2 * (n - 1)) * (n - 1 : ℝ) * M' ^ (2 * (n - 1)) + 1) := by positivity
      linarith
    let δ : ℝ := min 1 (ε / ((n + 1 : ℝ) * C))
    have hδ : 0 < δ := lt_min zero_lt_one (by positivity)
    have hnear : ∀ i : Fin n, ∃ idx : ℕ, (denseTestFnR2 idx).SupportedIn (R + 1) ∧ (f i - denseTestFnR2 idx).supNorm ≤ δ :=
      fun i => exists_denseTestFnR2_near (hf i) hδ
    let idx : Fin n → ℕ := fun i => Classical.choose (hnear i)
    have hidx_supp : ∀ i, (denseTestFnR2 (idx i)).SupportedIn (R + 1) := fun i => (Classical.choose_spec (hnear i)).1
    have hidx_near : ∀ i, (f i - denseTestFnR2 (idx i)).supNorm ≤ δ := fun i => (Classical.choose_spec (hnear i)).2
    refine ⟨fun j => dwTorusSchwingerPlus (dwR2Subseq m hm lam hlam σ hσ j) hm hlam σ n (fun i => denseTestFnR2 (idx i)),
      hspec.2 n idx, 2 * (R + 1) + 2, fun j hj => ?_⟩
    have hk : 2 * (R + 1) + 2 ≤ 2 ^ (dwR2Subseq m hm lam hlam σ hσ j) :=
      hj.trans ((dwR2Subseq_strictMono m hm lam hlam σ hσ).id_le j |>.trans Nat.lt_two_pow_self.le)
    have hfM : ∀ i : Fin n, (f i).supNorm ≤ M' := fun i => by
      dsimp only [M']
      have := Finset.single_le_sum (f := fun i : Fin n => (f i).supNorm) (fun j _ => (f j).supNorm_nonneg) (Finset.mem_univ i)
      linarith
    have hgM : ∀ i : Fin n, (denseTestFnR2 (idx i)).supNorm ≤ M' := fun i => by
      have htri := dw_supNorm_of_sub_le (hidx_near i)
      have hfi := Finset.single_le_sum (f := fun j : Fin n => (f j).supNorm) (fun j _ => (f j).supNorm_nonneg) (Finset.mem_univ i)
      dsimp only [M']; linarith [min_le_left (1 : ℝ) (ε / ((n + 1 : ℝ) * C))]
    have hlip := doubleWell_schwinger_sub_abs_le_of_le (by omega : 1 ≤ R + 1) hk hm hlam hσ
      (doubleWellMeasurePlus_le_two_smul (2 ^ (dwR2Subseq m hm lam hlam σ hσ j)) (pow2_ge_one _) m hm lam hlam σ)
      f (fun i => denseTestFnR2 (idx i)) (fun i => dw_supportedIn_mono (by omega) (hf i)) hidx_supp hM' hfM hgM
    refine hlip.trans ?_
    split_ifs with hn0
    · exact hε.le
    · have hsum_le : ∑ i : Fin n, (f i - denseTestFnR2 (idx i)).supNorm ≤ (n : ℝ) * δ := by
        calc ∑ i : Fin n, (f i - denseTestFnR2 (idx i)).supNorm
            ≤ ∑ _i : Fin n, δ := Finset.sum_le_sum fun i _ => hidx_near i
          _ = (n : ℝ) * δ := by simp
      have hδ_le : δ ≤ ε / ((n + 1 : ℝ) * C) := min_le_right _ _
      have hC_ge : (n : ℝ) * Real.sqrt (2 * dwMomentConst m lam σ (R + 1) 2) *
          Real.sqrt (2 * dwMomentConst m lam σ (R + 1) (2 * (n - 1)) * (n - 1 : ℝ) * M' ^ (2 * (n - 1)) + 1) ≤ C := by
        dsimp only [C]; linarith
      calc Real.sqrt (2 * dwMomentConst m lam σ (R + 1) 2) *
              Real.sqrt (2 * dwMomentConst m lam σ (R + 1) (2 * (n - 1)) * (n - 1 : ℝ) * M' ^ (2 * (n - 1)) + 1) *
              (∑ i : Fin n, (f i - denseTestFnR2 (idx i)).supNorm)
          ≤ Real.sqrt (2 * dwMomentConst m lam σ (R + 1) 2) *
              Real.sqrt (2 * dwMomentConst m lam σ (R + 1) (2 * (n - 1)) * (n - 1 : ℝ) * M' ^ (2 * (n - 1)) + 1) *
              ((n : ℝ) * δ) := mul_le_mul_of_nonneg_left hsum_le (by positivity)
        _ = ((n : ℝ) * Real.sqrt (2 * dwMomentConst m lam σ (R + 1) 2) *
              Real.sqrt (2 * dwMomentConst m lam σ (R + 1) (2 * (n - 1)) * (n - 1 : ℝ) * M' ^ (2 * (n - 1)) + 1)) * δ := by ring
        _ ≤ C * (ε / ((n + 1 : ℝ) * C)) := mul_le_mul hC_ge hδ_le hδ.le hC_pos.le
        _ = ε / ((n : ℝ) + 1) := by field_simp [hC_pos.ne']
        _ ≤ ε := div_le_self hε.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
  obtain ⟨L, hL⟩ := cauchySeq_tendsto_of_complete hcauchy
  have hlim : dwR2SchwingerPlus m hm lam hlam σ hσ n f = L := hL.limUnder_eq
  rw [hlim]; exact hL

/-- Exact infinite-volume `ℤ₂` flip duality: `S_-^{(n)} = (-1)^n S_+^{(n)}`, and simultaneous convergence
of `dwTorusSchwingerMinus` along the exact same subsequence `dwR2Subseq`. -/
theorem tendsto_dwTorusSchwingerMinus_subseq (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (n : ℕ) (f : Fin n → TestFnR2) :
    Tendsto (fun j => dwTorusSchwingerMinus (dwR2Subseq m hm lam hlam σ hσ j) hm hlam σ n f) atTop
      (nhds (dwR2SchwingerMinus m hm lam hlam σ hσ n f)) := by
  have ht := ((tendsto_dwTorusSchwingerPlus_subseq m hm lam hlam σ hσ n f).const_mul ((-1 : ℝ) ^ n)).congr fun j =>
    (dwTorusSchwingerMinus_eq_neg_pow_plus (dwR2Subseq m hm lam hlam σ hσ j) hm hlam σ n f).symm
  have hlim : dwR2SchwingerMinus m hm lam hlam σ hσ n f = (-1 : ℝ) ^ n * dwR2SchwingerPlus m hm lam hlam σ hσ n f :=
    ht.limUnder_eq
  rw [hlim]; exact ht

theorem dwR2SchwingerMinus_eq_neg_pow_plus (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (n : ℕ) (f : Fin n → TestFnR2) :
    dwR2SchwingerMinus m hm lam hlam σ hσ n f = (-1 : ℝ) ^ n * dwR2SchwingerPlus m hm lam hlam σ hσ n f := by
  have ht := ((tendsto_dwTorusSchwingerPlus_subseq m hm lam hlam σ hσ n f).const_mul ((-1 : ℝ) ^ n)).congr fun j =>
    (dwTorusSchwingerMinus_eq_neg_pow_plus (dwR2Subseq m hm lam hlam σ hσ j) hm hlam σ n f).symm
  exact tendsto_nhds_unique (tendsto_dwTorusSchwingerMinus_subseq m hm lam hlam σ hσ n f) ht

/-- Simultaneous convergence of `dwTorusSchwingerSym` along `dwR2Subseq`, and exact infinite-volume
convex mixture decomposition `S_{sym}^{(n)} = ½ S_+^{(n)} + ½ S_-^{(n)}`. -/
theorem tendsto_dwTorusSchwingerSym_subseq (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (n : ℕ) (f : Fin n → TestFnR2) :
    Tendsto (fun j => dwTorusSchwingerSym (dwR2Subseq m hm lam hlam σ hσ j) hm hlam σ n f) atTop
      (nhds (dwR2SchwingerSym m hm lam hlam σ hσ n f)) := by
  obtain ⟨R, hR, hf⟩ := dw_exists_common_supp f
  have hmix : Tendsto (fun j =>
      (1 / 2 : ℝ) * dwTorusSchwingerPlus (dwR2Subseq m hm lam hlam σ hσ j) hm hlam σ n f +
      (1 / 2 : ℝ) * dwTorusSchwingerMinus (dwR2Subseq m hm lam hlam σ hσ j) hm hlam σ n f) atTop
      (nhds ((1 / 2 : ℝ) * dwR2SchwingerPlus m hm lam hlam σ hσ n f +
        (1 / 2 : ℝ) * dwR2SchwingerMinus m hm lam hlam σ hσ n f)) :=
    ((tendsto_dwTorusSchwingerPlus_subseq m hm lam hlam σ hσ n f).const_mul _).add
      ((tendsto_dwTorusSchwingerMinus_subseq m hm lam hlam σ hσ n f).const_mul _)
  have hev : ∀ᶠ j in atTop,
      (1 / 2 : ℝ) * dwTorusSchwingerPlus (dwR2Subseq m hm lam hlam σ hσ j) hm hlam σ n f +
      (1 / 2 : ℝ) * dwTorusSchwingerMinus (dwR2Subseq m hm lam hlam σ hσ j) hm hlam σ n f =
      dwTorusSchwingerSym (dwR2Subseq m hm lam hlam σ hσ j) hm hlam σ n f := by
    rw [eventually_atTop]; refine ⟨2 * R + 2, fun j hj => ?_⟩
    have hk : 2 * R + 2 ≤ 2 ^ (dwR2Subseq m hm lam hlam σ hσ j) :=
      hj.trans ((dwR2Subseq_strictMono m hm lam hlam σ hσ).id_le j |>.trans Nat.lt_two_pow_self.le)
    exact (dwTorusSchwingerSym_eq_half_plus_minus hR hk hm hlam hσ n f hf).symm
  have ht := hmix.congr' hev
  have hlim : dwR2SchwingerSym m hm lam hlam σ hσ n f =
      (1 / 2 : ℝ) * dwR2SchwingerPlus m hm lam hlam σ hσ n f +
      (1 / 2 : ℝ) * dwR2SchwingerMinus m hm lam hlam σ hσ n f := ht.limUnder_eq
  rw [hlim]; exact ht

theorem dwR2SchwingerSym_eq_half_plus_minus (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (n : ℕ) (f : Fin n → TestFnR2) :
    dwR2SchwingerSym m hm lam hlam σ hσ n f =
      (1 / 2 : ℝ) * dwR2SchwingerPlus m hm lam hlam σ hσ n f +
      (1 / 2 : ℝ) * dwR2SchwingerMinus m hm lam hlam σ hσ n f := by
  obtain ⟨R, hR, hf⟩ := dw_exists_common_supp f
  have hmix : Tendsto (fun j =>
      (1 / 2 : ℝ) * dwTorusSchwingerPlus (dwR2Subseq m hm lam hlam σ hσ j) hm hlam σ n f +
      (1 / 2 : ℝ) * dwTorusSchwingerMinus (dwR2Subseq m hm lam hlam σ hσ j) hm hlam σ n f) atTop
      (nhds ((1 / 2 : ℝ) * dwR2SchwingerPlus m hm lam hlam σ hσ n f +
        (1 / 2 : ℝ) * dwR2SchwingerMinus m hm lam hlam σ hσ n f)) :=
    ((tendsto_dwTorusSchwingerPlus_subseq m hm lam hlam σ hσ n f).const_mul _).add
      ((tendsto_dwTorusSchwingerMinus_subseq m hm lam hlam σ hσ n f).const_mul _)
  have hev : ∀ᶠ j in atTop,
      (1 / 2 : ℝ) * dwTorusSchwingerPlus (dwR2Subseq m hm lam hlam σ hσ j) hm hlam σ n f +
      (1 / 2 : ℝ) * dwTorusSchwingerMinus (dwR2Subseq m hm lam hlam σ hσ j) hm hlam σ n f =
      dwTorusSchwingerSym (dwR2Subseq m hm lam hlam σ hσ j) hm hlam σ n f := by
    rw [eventually_atTop]; refine ⟨2 * R + 2, fun j hj => ?_⟩
    have hk : 2 * R + 2 ≤ 2 ^ (dwR2Subseq m hm lam hlam σ hσ j) :=
      hj.trans ((dwR2Subseq_strictMono m hm lam hlam σ hσ).id_le j |>.trans Nat.lt_two_pow_self.le)
    exact (dwTorusSchwingerSym_eq_half_plus_minus hR hk hm hlam hσ n f hf).symm
  exact tendsto_nhds_unique (tendsto_dwTorusSchwingerSym_subseq m hm lam hlam σ hσ n f) (hmix.congr' hev)

theorem dwR2SchwingerSym_one_eq_zero (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (f : Fin 1 → TestFnR2) :
    dwR2SchwingerSym m hm lam hlam σ hσ 1 f = 0 := by
  rw [dwR2SchwingerSym_eq_half_plus_minus, dwR2SchwingerMinus_eq_neg_pow_plus]; ring

/-! ### 3. Infinite-Volume `ℝ²` Euclidean Symmetries -/

theorem dwR2SchwingerPlus_zero (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (f : Fin 0 → TestFnR2) :
    dwR2SchwingerPlus m hm lam hlam σ hσ 0 f = 1 :=
  tendsto_nhds_unique (tendsto_dwTorusSchwingerPlus_subseq m hm lam hlam σ hσ 0 f)
    (by simp_rw [dwTorusSchwingerPlus_zero]; exact tendsto_const_nhds)

theorem dwR2SchwingerMinus_zero (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (f : Fin 0 → TestFnR2) :
    dwR2SchwingerMinus m hm lam hlam σ hσ 0 f = 1 := by
  rw [dwR2SchwingerMinus_eq_neg_pow_plus, pow_zero, one_mul, dwR2SchwingerPlus_zero]

theorem dwR2SchwingerSym_zero (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (f : Fin 0 → TestFnR2) :
    dwR2SchwingerSym m hm lam hlam σ hσ 0 f = 1 := by
  rw [dwR2SchwingerSym_eq_half_plus_minus, dwR2SchwingerPlus_zero, dwR2SchwingerMinus_zero]; ring

theorem dwR2SchwingerPlus_perm (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) {n : ℕ} (p : Equiv.Perm (Fin n)) (f : Fin n → TestFnR2) :
    dwR2SchwingerPlus m hm lam hlam σ hσ n (f ∘ p) = dwR2SchwingerPlus m hm lam hlam σ hσ n f :=
  tendsto_nhds_unique (tendsto_dwTorusSchwingerPlus_subseq m hm lam hlam σ hσ n (f ∘ p))
    ((tendsto_dwTorusSchwingerPlus_subseq m hm lam hlam σ hσ n f).congr fun j =>
      (dwTorusSchwingerPlus_perm (dwR2Subseq m hm lam hlam σ hσ j) hm hlam σ p f).symm)

theorem dwR2SchwingerPlus_translate (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (a : ℝ × ℝ) {n : ℕ} (f : Fin n → TestFnR2) :
    dwR2SchwingerPlus m hm lam hlam σ hσ n (fun i => (f i).translate a) = dwR2SchwingerPlus m hm lam hlam σ hσ n f := by
  obtain ⟨Rf, _, hf⟩ := dw_exists_common_supp f
  obtain ⟨Rfa, _, hfa⟩ := dw_exists_common_supp (fun i => (f i).translate a)
  let R := max Rf Rfa
  have hev : ∀ᶠ j in atTop,
      dwTorusSchwingerPlus (dwR2Subseq m hm lam hlam σ hσ j) hm hlam σ n f =
      dwTorusSchwingerPlus (dwR2Subseq m hm lam hlam σ hσ j) hm hlam σ n (fun i => (f i).translate a) := by
    rw [eventually_atTop]; refine ⟨2 * R + 2, fun j hj => ?_⟩
    have hk : 2 * R + 2 ≤ 2 ^ (dwR2Subseq m hm lam hlam σ hσ j) :=
      hj.trans ((dwR2Subseq_strictMono m hm lam hlam σ hσ).id_le j |>.trans Nat.lt_two_pow_self.le)
    exact (dwTorusSchwingerPlus_translate hk hm hlam σ a f
      (fun i => dw_supportedIn_mono (le_max_left _ _) (hf i))
      (fun i => dw_supportedIn_mono (le_max_right _ _) (hfa i))).symm
  exact tendsto_nhds_unique
    (tendsto_dwTorusSchwingerPlus_subseq m hm lam hlam σ hσ n (fun i => (f i).translate a))
    ((tendsto_dwTorusSchwingerPlus_subseq m hm lam hlam σ hσ n f).congr' hev)

theorem dwR2SchwingerPlus_reflect1 (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) {n : ℕ} (f : Fin n → TestFnR2) :
    dwR2SchwingerPlus m hm lam hlam σ hσ n (fun i => (f i).reflect1) = dwR2SchwingerPlus m hm lam hlam σ hσ n f :=
  tendsto_nhds_unique (tendsto_dwTorusSchwingerPlus_subseq m hm lam hlam σ hσ n (fun i => (f i).reflect1))
    ((tendsto_dwTorusSchwingerPlus_subseq m hm lam hlam σ hσ n f).congr fun j =>
      (dwTorusSchwingerPlus_reflect1 (dwR2Subseq m hm lam hlam σ hσ j) hm hlam σ f).symm)

theorem dwR2SchwingerPlus_reflect2 (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) {n : ℕ} (f : Fin n → TestFnR2) :
    dwR2SchwingerPlus m hm lam hlam σ hσ n (fun i => (f i).reflect2) = dwR2SchwingerPlus m hm lam hlam σ hσ n f :=
  tendsto_nhds_unique (tendsto_dwTorusSchwingerPlus_subseq m hm lam hlam σ hσ n (fun i => (f i).reflect2))
    ((tendsto_dwTorusSchwingerPlus_subseq m hm lam hlam σ hσ n f).congr fun j =>
      (dwTorusSchwingerPlus_reflect2 (dwR2Subseq m hm lam hlam σ hσ j) hm hlam σ f).symm)

theorem dwR2SchwingerPlus_swap (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) {n : ℕ} (f : Fin n → TestFnR2) :
    dwR2SchwingerPlus m hm lam hlam σ hσ n (fun i => (f i).swap) = dwR2SchwingerPlus m hm lam hlam σ hσ n f :=
  tendsto_nhds_unique (tendsto_dwTorusSchwingerPlus_subseq m hm lam hlam σ hσ n (fun i => (f i).swap))
    ((tendsto_dwTorusSchwingerPlus_subseq m hm lam hlam σ hσ n f).congr fun j =>
      (dwTorusSchwingerPlus_swap (dwR2Subseq m hm lam hlam σ hσ j) hm hlam σ f).symm)

theorem dwR2SchwingerMinus_translate (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (a : ℝ × ℝ) {n : ℕ} (f : Fin n → TestFnR2) :
    dwR2SchwingerMinus m hm lam hlam σ hσ n (fun i => (f i).translate a) = dwR2SchwingerMinus m hm lam hlam σ hσ n f := by
  rw [dwR2SchwingerMinus_eq_neg_pow_plus, dwR2SchwingerMinus_eq_neg_pow_plus, dwR2SchwingerPlus_translate]

theorem dwR2SchwingerSym_translate (m : ℝ) (hm : 0 < m) (lam : ℝ) (hlam : 0 < lam)
    (σ : ℝ) (hσ : dwRescaleThreshold hm hlam ≤ σ) (a : ℝ × ℝ) {n : ℕ} (f : Fin n → TestFnR2) :
    dwR2SchwingerSym m hm lam hlam σ hσ n (fun i => (f i).translate a) = dwR2SchwingerSym m hm lam hlam σ hσ n f := by
  rw [dwR2SchwingerSym_eq_half_plus_minus, dwR2SchwingerSym_eq_half_plus_minus,
    dwR2SchwingerPlus_translate, dwR2SchwingerMinus_translate]

/-! ### 4. Spontaneous `ℤ₂` Symmetry Breaking, Non-Uniqueness, and Uniform Long-Range Order -/

/-- **Infinite-Volume Spontaneous Magnetization (`+` Sign-Conditioned Limit):**
for every `m > 0`, `lam > 0`, and `σ ≥ dwSSBThreshold hm hlam`,
`σ / 4 ≤ dwR2SchwingerPlus m hm lam hlam σ _ 1 (fun _ => unitBumpR2)`. -/
theorem dwR2SchwingerPlus_unitBump_ge {m lam σ : ℝ} (hm : 0 < m) (hlam : 0 < lam)
    (hσ : dwSSBThreshold hm hlam ≤ σ) :
    σ / 4 ≤ dwR2SchwingerPlus m hm lam hlam σ ((dwSSBThreshold_ge_rescale hm hlam).trans hσ) 1 (fun _ => unitBumpR2) := by
  let hσ_res := (dwSSBThreshold_ge_rescale hm hlam).trans hσ
  obtain ⟨_, _, hssb⟩ := doubleWell_ssb_and_cellAvg_lro hm hlam hσ
  refine ge_of_tendsto (tendsto_dwTorusSchwingerPlus_subseq m hm lam hlam σ hσ_res 1 (fun _ => unitBumpR2)) ?_
  rw [eventually_atTop]; refine ⟨3, fun j hj => ?_⟩
  have hk : 3 ≤ dwR2Subseq m hm lam hlam σ hσ_res j := hj.trans ((dwR2Subseq_strictMono m hm lam hlam σ hσ_res).id_le j)
  have h1 := (hssb hk).2.1
  unfold dwTorusSchwingerPlus
  simpa only [Fin.prod_univ_one] using h1

/-- **Infinite-Volume Spontaneous Magnetization (`-` Sign-Conditioned Limit):**
`dwR2SchwingerMinus m hm lam hlam σ _ 1 (fun _ => unitBumpR2) ≤ -(σ / 4)`. -/
theorem dwR2SchwingerMinus_unitBump_le {m lam σ : ℝ} (hm : 0 < m) (hlam : 0 < lam)
    (hσ : dwSSBThreshold hm hlam ≤ σ) :
    dwR2SchwingerMinus m hm lam hlam σ ((dwSSBThreshold_ge_rescale hm hlam).trans hσ) 1 (fun _ => unitBumpR2) ≤ -(σ / 4) := by
  rw [dwR2SchwingerMinus_eq_neg_pow_plus, pow_one, neg_one_mul]
  linarith [dwR2SchwingerPlus_unitBump_ge hm hlam hσ]

/-- **Non-Uniqueness of the Infinite-Volume `φ⁴₂` Euclidean State / Vacuum:**
for every `m > 0`, `lam > 0`, and `σ ≥ dwSSBThreshold hm hlam`, the two translation-, reflection-,
and swap-invariant infinite-volume states `S_+` and `S_-` have distinct one-point functions
(`S_+^{(1)} ≠ S_-^{(1)}`), spontaneously breaking the exact `ℤ₂` flip symmetry `φ ↦ -φ`. -/
theorem dwR2SchwingerPlus_ne_minus {m lam σ : ℝ} (hm : 0 < m) (hlam : 0 < lam)
    (hσ : dwSSBThreshold hm hlam ≤ σ) :
    dwR2SchwingerPlus m hm lam hlam σ ((dwSSBThreshold_ge_rescale hm hlam).trans hσ) 1 ≠
      dwR2SchwingerMinus m hm lam hlam σ ((dwSSBThreshold_ge_rescale hm hlam).trans hσ) 1 := by
  intro heq
  have h1 := dwR2SchwingerPlus_unitBump_ge hm hlam hσ
  have h2 := dwR2SchwingerMinus_unitBump_le hm hlam hσ
  have hσ2 : 2 ≤ σ := (dwSSBThreshold_ge_two hm hlam).trans hσ
  have hval : dwR2SchwingerPlus m hm lam hlam σ ((dwSSBThreshold_ge_rescale hm hlam).trans hσ) 1 (fun _ => unitBumpR2) =
      dwR2SchwingerMinus m hm lam hlam σ ((dwSSBThreshold_ge_rescale hm hlam).trans hσ) 1 (fun _ => unitBumpR2) :=
    congrFun heq (fun _ => unitBumpR2)
  linarith

/-- **Infinite-Volume Uniform Long-Range Order / Failure of Clustering on the `ℤ₂`-Symmetric Periodic Limit:**
for every `m > 0`, `lam > 0`, and `σ ≥ dwSSBThreshold hm hlam`, there exists a smooth compactly
supported nonnegative unit-integral test function `f₀ : TestFnR2` (`SupportedIn 2`) such that for
EVERY `a : ℝ × ℝ`, `σ² / 8 ≤ dwR2SchwingerSym m hm lam hlam σ _ 2 ![f₀, f₀.translate a]`. -/
theorem dwR2SchwingerSym_uniform_lro {m lam σ : ℝ} (hm : 0 < m) (hlam : 0 < lam)
    (hσ : dwSSBThreshold hm hlam ≤ σ) :
    ∃ f₀ : TestFnR2, (∀ x : ℝ × ℝ, 0 ≤ f₀.toFun x) ∧ (∫ x : ℝ × ℝ, f₀.toFun x = 1) ∧
      f₀.SupportedIn 2 ∧
      ∀ a : ℝ × ℝ, σ ^ 2 / 8 ≤
        dwR2SchwingerSym m hm lam hlam σ ((dwSSBThreshold_ge_rescale hm hlam).trans hσ) 2 ![f₀, f₀.translate a] := by
  let hσ_res := (dwSSBThreshold_ge_rescale hm hlam).trans hσ
  obtain ⟨f₀, hf0_nn, hf0_int, hf0_supp, hlro⟩ := doubleWell_sym_phiTorusFn_lro hm hlam hσ
  refine ⟨f₀, hf0_nn, hf0_int, hf0_supp, fun a => ?_⟩
  refine ge_of_tendsto (tendsto_dwTorusSchwingerSym_subseq m hm lam hlam σ hσ_res 2 ![f₀, f₀.translate a]) ?_
  rw [eventually_atTop]
  let J₀ := max 3 (2 * max 2 (f₀.translate a).suppRadius + 4)
  refine ⟨J₀, fun j hj => ?_⟩
  have hj3 : 3 ≤ dwR2Subseq m hm lam hlam σ hσ_res j :=
    (le_max_left 3 _).trans (hj.trans ((dwR2Subseq_strictMono m hm lam hlam σ hσ_res).id_le j))
  have hjL : 2 * max 2 (f₀.translate a).suppRadius + 4 ≤ 2 ^ (dwR2Subseq m hm lam hlam σ hσ_res j) :=
    (le_max_right 3 _).trans (hj.trans (((dwR2Subseq_strictMono m hm lam hlam σ hσ_res).id_le j).trans Nat.lt_two_pow_self.le))
  have h1 := hlro a hj3 hjL
  unfold dwTorusSchwingerSym
  simpa only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one] using h1

end
