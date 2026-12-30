/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.ContinuumHDWightmanConeOp
import SymmetryPhysics.QFT2D.Phi42D.HalfDirichlet.UnconditionalPhi4R2SO2

/-!
# `ISO(2)`-Invariant Multi-Point Moment Bounds and Unconditional Multi-Cut / Two-Point Tubes

Establishes the unconditional `ISO(2)`-invariant multi-point Schwinger bounds and 2D forward-tube
analytic continuations for `phi4R2HDSchwinger` (`m > 0, lam ≥ 0`):

1. **Unconditional `ISO(2)`-Invariant Multi-Point Moment Bounds (`phi4R2HDSchwinger_dyadic_pow_le`,
   `phi4R2HDSchwinger_euclidAct_abs_le`, `dirHDOSMkC_monomial_norm_le`):**
   proves via `2^k`-fold iterated Cauchy–Schwarz on `dirHDMeasure` and `phi4R2HDSchwinger_euclidAct`
   that `|phi4R2HDSchwinger n (i ↦ (g i).euclidAct (θ i) (a i))|` is uniformly bounded independently
   of all rotations `θ_i` and translations `a_i`, giving uniform Hilbert-norm bounds for arbitrarily
   shifted positive-time monomials.
2. **2D Multi-Point Forward Tubes (`ForwardTube2D`, `ClosedForwardTube2D`) and Unconditional
   Multi-Cut / Two-Point Continuation (`dirHDMultiCutTube`, `dirHDTwoPointTube`):**
   proves Fréchet holomorphy on `euclidTube2D`, continuity and uniform boundedness on
   `closedEuclidTube2D`, exact Euclidean match with `phi4R2HDSchwinger`, and continuous convergence
   to the Minkowski boundary `⟪u_L, e^{-i t H} U_a^ℂ u_R⟫_ℂ`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators InnerProductSpace Topology
open MeasureTheory ProbabilityTheory Filter Complex

noncomputable section

/-! ### 1. Unconditional `ISO(2)`-Invariant Multi-Point Moment Bounds -/

private lemma integral_mul_sq_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω → ℝ} (hf2 : Integrable (fun ω => (f ω) ^ 2) μ)
    (hg2 : Integrable (fun ω => (g ω) ^ 2) μ) (hfg : Integrable (fun ω => f ω * g ω) μ) :
    (∫ ω, f ω * g ω ∂μ) ^ 2 ≤ (∫ ω, (f ω) ^ 2 ∂μ) * (∫ ω, (g ω) ^ 2 ∂μ) := by
  have hquad (t : ℝ) : 0 ≤ (∫ ω, (f ω) ^ 2 ∂μ) * (t * t) + (-2 * ∫ ω, f ω * g ω ∂μ) * t +
      (∫ ω, (g ω) ^ 2 ∂μ) := by
    have hnn : 0 ≤ ∫ ω, (t * f ω - g ω) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hexp : (fun ω => (t * f ω - g ω) ^ 2) =
        fun ω => (t ^ 2) * (f ω) ^ 2 + ((-2 * t) * (f ω * g ω) + (g ω) ^ 2) := funext fun ω => by ring
    have hadd1 := integral_add (hf2.const_mul (t ^ 2)) ((hfg.const_mul (-2 * t)).add hg2)
    have hadd2 := integral_add (hfg.const_mul (-2 * t)) hg2
    simp only [Pi.add_apply] at hadd1 hadd2
    rw [hexp, hadd1, hadd2, integral_const_mul, integral_const_mul] at hnn
    linarith
  have hdisc := discrim_le_zero hquad
  unfold discrim at hdisc; nlinarith

private lemma abs_integral_prod_dyadic_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (k : ℕ) (hk : 1 ≤ k) (X : Fin (2 ^ k) → Ω → ℝ)
    (hint : ∀ (m : ℕ) (S : Finset (Fin (2 ^ k))), Integrable (fun ω => ∏ i ∈ S, (X i ω) ^ m) μ) :
    |∫ ω, ∏ i : Fin (2 ^ k), X i ω ∂μ| ^ (2 ^ k) ≤ ∏ i : Fin (2 ^ k), ∫ ω, (X i ω) ^ (2 ^ k) ∂μ := by
  induction k, hk using Nat.le_induction with
  | base =>
    have hcs := integral_mul_sq_le (μ := μ) (f := X 0) (g := X 1)
      (by simpa using hint 2 {0}) (by simpa using hint 2 {1})
      (by simpa [Finset.prod_pair (show (0 : Fin 2) ≠ 1 by decide)] using hint 1 {0, 1})
    simpa [Fin.prod_univ_two, sq_abs] using hcs
  | succ k hk ih =>
    let eL : Fin (2 ^ k) → Fin (2 ^ (k + 1)) := fun j => ⟨j.1, by have := j.2; rw [pow_succ]; omega⟩
    let eR : Fin (2 ^ k) → Fin (2 ^ (k + 1)) := fun j => ⟨2 ^ k + j.1, by have := j.2; rw [pow_succ]; omega⟩
    have heL_inj : Function.Injective eL := fun a b h => Fin.ext (by simpa [eL] using congr_arg Fin.val h)
    have heR_inj : Function.Injective eR := fun a b h => Fin.ext (by
      have := congr_arg Fin.val h; simp only [eR] at this; omega)
    let A : Ω → ℝ := fun ω => ∏ j : Fin (2 ^ k), X (eL j) ω
    let B : Ω → ℝ := fun ω => ∏ j : Fin (2 ^ k), X (eR j) ω
    have hdisj : Disjoint (Finset.univ.image eL) (Finset.univ.image eR) := by
      rw [Finset.disjoint_left]; rintro _ h1 h2
      rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨b, _, hb⟩
      have := congr_arg Fin.val hb; simp only [eL, eR] at this; omega
    have hunion : Finset.univ.image eL ∪ Finset.univ.image eR = (Finset.univ : Finset (Fin (2 ^ (k + 1)))) := by
      ext i; simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
      by_cases hi : i.1 < 2 ^ k
      · exact Or.inl ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
      · have hi2 : i.1 < 2 ^ k * 2 := by rw [← pow_succ]; exact i.2
        exact Or.inr ⟨⟨i.1 - 2 ^ k, by omega⟩, Fin.ext (by dsimp only [eR]; omega)⟩
    have hsplit (ω : Ω) : (∏ i : Fin (2 ^ (k + 1)), X i ω) = A ω * B ω := by
      rw [← hunion, Finset.prod_union hdisj, Finset.prod_image (fun a _ b _ h => heL_inj h),
        Finset.prod_image (fun a _ b _ h => heR_inj h)]
    have hA2 (ω : Ω) : (A ω) ^ 2 = ∏ j : Fin (2 ^ k), (X (eL j) ω) ^ 2 := by dsimp only [A]; rw [Finset.prod_pow]
    have hB2 (ω : Ω) : (B ω) ^ 2 = ∏ j : Fin (2 ^ k), (X (eR j) ω) ^ 2 := by dsimp only [B]; rw [Finset.prod_pow]
    have hA2_int : Integrable (fun ω => (A ω) ^ 2) μ := by
      refine (hint 2 (Finset.univ.image eL)).congr (ae_of_all _ fun ω => ?_); dsimp only
      rw [Finset.prod_image (fun a _ b _ h => heL_inj h), hA2]
    have hB2_int : Integrable (fun ω => (B ω) ^ 2) μ := by
      refine (hint 2 (Finset.univ.image eR)).congr (ae_of_all _ fun ω => ?_); dsimp only
      rw [Finset.prod_image (fun a _ b _ h => heR_inj h), hB2]
    have hAB_int : Integrable (fun ω => A ω * B ω) μ :=
      (hint 1 Finset.univ).congr (ae_of_all _ fun ω => by simp [hsplit])
    have hcs := integral_mul_sq_le hA2_int hB2_int hAB_int
    have hpow : |∫ ω, ∏ i : Fin (2 ^ (k + 1)), X i ω ∂μ| ^ (2 ^ (k + 1)) ≤
        (∫ ω, (A ω) ^ 2 ∂μ) ^ (2 ^ k) * (∫ ω, (B ω) ^ 2 ∂μ) ^ (2 ^ k) := by
      have h1 : |∫ ω, ∏ i : Fin (2 ^ (k + 1)), X i ω ∂μ| ^ (2 ^ (k + 1)) =
          ((∫ ω, A ω * B ω ∂μ) ^ 2) ^ (2 ^ k) := by simp_rw [hsplit]; rw [pow_succ', pow_mul, sq_abs]
      rw [h1, ← mul_pow]; exact pow_le_pow_left₀ (sq_nonneg _) hcs (2 ^ k)
    have hihA := ih (fun j ω => (X (eL j) ω) ^ 2) (fun m S => by
      refine (hint (2 * m) (S.image eL)).congr (ae_of_all _ fun ω => ?_); dsimp only
      rw [Finset.prod_image (fun a _ b _ h => heL_inj h)]
      exact Finset.prod_congr rfl fun j _ => by rw [← pow_mul])
    have hihB := ih (fun j ω => (X (eR j) ω) ^ 2) (fun m S => by
      refine (hint (2 * m) (S.image eR)).congr (ae_of_all _ fun ω => ?_); dsimp only
      rw [Finset.prod_image (fun a _ b _ h => heR_inj h)]
      exact Finset.prod_congr rfl fun j _ => by rw [← pow_mul])
    have hAnn : 0 ≤ ∫ ω, (A ω) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hBnn : 0 ≤ ∫ ω, (B ω) ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
    have hA_le : (∫ ω, (A ω) ^ 2 ∂μ) ^ (2 ^ k) ≤ ∏ j : Fin (2 ^ k), ∫ ω, (X (eL j) ω) ^ (2 ^ (k + 1)) ∂μ := by
      rw [← abs_of_nonneg hAnn]; simp_rw [hA2]
      refine hihA.trans_eq (Finset.prod_congr rfl fun j _ => integral_congr_ae (ae_of_all _ fun ω => ?_))
      dsimp only; rw [← pow_mul, ← pow_succ']
    have hB_le : (∫ ω, (B ω) ^ 2 ∂μ) ^ (2 ^ k) ≤ ∏ j : Fin (2 ^ k), ∫ ω, (X (eR j) ω) ^ (2 ^ (k + 1)) ∂μ := by
      rw [← abs_of_nonneg hBnn]; simp_rw [hB2]
      refine hihB.trans_eq (Finset.prod_congr rfl fun j _ => integral_congr_ae (ae_of_all _ fun ω => ?_))
      dsimp only; rw [← pow_mul, ← pow_succ']
    have hprod_eq : (∏ j : Fin (2 ^ k), ∫ ω, (X (eL j) ω) ^ (2 ^ (k + 1)) ∂μ) *
        (∏ j : Fin (2 ^ k), ∫ ω, (X (eR j) ω) ^ (2 ^ (k + 1)) ∂μ) =
        ∏ i : Fin (2 ^ (k + 1)), ∫ ω, (X i ω) ^ (2 ^ (k + 1)) ∂μ := by
      rw [← hunion, Finset.prod_union hdisj, Finset.prod_image (fun a _ b _ h => heL_inj h),
        Finset.prod_image (fun a _ b _ h => heR_inj h)]
    calc |∫ ω, ∏ i : Fin (2 ^ (k + 1)), X i ω ∂μ| ^ (2 ^ (k + 1))
        ≤ (∫ ω, (A ω) ^ 2 ∂μ) ^ (2 ^ k) * (∫ ω, (B ω) ^ 2 ∂μ) ^ (2 ^ k) := hpow
      _ ≤ (∏ j : Fin (2 ^ k), ∫ ω, (X (eL j) ω) ^ (2 ^ (k + 1)) ∂μ) *
            (∏ j : Fin (2 ^ k), ∫ ω, (X (eR j) ω) ^ (2 ^ (k + 1)) ∂μ) :=
          mul_le_mul hA_le hB_le (pow_nonneg hBnn _) (Finset.prod_nonneg fun _ _ => integral_nonneg fun _ =>
            Even.pow_nonneg (even_two.pow_of_ne_zero (by omega)) _)
      _ = ∏ i : Fin (2 ^ (k + 1)), ∫ ω, (X i ω) ^ (2 ^ (k + 1)) ∂μ := hprod_eq

/-- **Unconditional Dyadic Moment Bound for `phi4R2HDSchwinger`:**
for every `m > 0`, `lam ≥ 0`, `k ≥ 1`, `n ≤ 2^k`, and `f : Fin n → TestFnR2`,
`|S_n(f₁, …, fₙ)|^(2^k) ≤ ∏ i, S_{2^k}(f_i, …, f_i)`. -/
theorem phi4R2HDSchwinger_dyadic_pow_le {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {n k : ℕ} (hk : 1 ≤ k) (hn : n ≤ 2 ^ k) (f : Fin n → TestFnR2) :
    |phi4R2HDSchwinger m hm lam hlam n f| ^ (2 ^ k) ≤
      ∏ i : Fin n, phi4R2HDSchwinger m hm lam hlam (2 ^ k) (fun _ => f i) := by
  have hfin (j : ℕ) :
      |dirHDSchwingerSet m hm lam hlam (dirSquare 0 (0, 0) ((j : ℝ) + 1)) n f| ^ (2 ^ k) ≤
        ∏ i : Fin n, dirHDSchwingerSet m hm lam hlam (dirSquare 0 (0, 0) ((j : ℝ) + 1)) (2 ^ k) (fun _ => f i) := by
    have hL : (0 : ℝ) < (j : ℝ) + 1 := by positivity
    rw [dirHDSchwingerSet_dirSquare m hm lam hlam 0 (0, 0) ((j : ℝ) + 1) hL]
    simp_rw [dirHDSchwingerSet_dirSquare m hm lam hlam 0 (0, 0) ((j : ℝ) + 1) hL]
    set μ := dirHDMeasure m hm ((j : ℝ) + 1) hL lam hlam
    have : IsProbabilityMeasure μ := inferInstance
    let X : Fin (2 ^ k) → GFFSample → ℝ := fun i ω =>
      if h : i.1 < n then phiDirSquare m hm 0 (0, 0) ((j : ℝ) + 1) hL (f ⟨i.1, h⟩) ω else 1
    have hint : ∀ (d : ℕ) (S : Finset (Fin (2 ^ k))), Integrable (fun ω => ∏ i ∈ S, (X i ω) ^ d) μ := by
      intro d S
      let S' : Finset (Fin (2 ^ k)) := S.filter fun i => i.1 < n
      let L : List TestFnR2 := (S'.toList.map fun i =>
        if h : i.1 < n then List.replicate d (f ⟨i.1, h⟩) else []).flatten
      have hprod_eq (ω : GFFSample) : (∏ i ∈ S, (X i ω) ^ d) =
          ∏ idx : Fin L.length, phiDirSquare m hm 0 (0, 0) ((j : ℝ) + 1) hL (L.get idx) ω := by
        have h1 : (∏ i ∈ S, (X i ω) ^ d) = ∏ i ∈ S', (X i ω) ^ d := by
          rw [← Finset.prod_filter_mul_prod_filter_not S (fun i : Fin (2 ^ k) => i.1 < n)]
          have hnot : (∏ i ∈ S.filter (fun i : Fin (2 ^ k) => ¬i.1 < n), (X i ω) ^ d) = 1 :=
            Finset.prod_eq_one fun i hi => by
              have hni : ¬i.1 < n := (Finset.mem_filter.mp hi).2; simp [X, hni]
          rw [hnot, mul_one]
        have hto : (∏ i ∈ S', (X i ω) ^ d) = (S'.toList.map fun i => (X i ω) ^ d).prod := by
          rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
        rw [h1, hto]
        have hlist : ∀ (M : List TestFnR2),
            (M.map fun g => phiDirSquare m hm 0 (0, 0) ((j : ℝ) + 1) hL g ω).prod =
              ∏ idx : Fin M.length, phiDirSquare m hm 0 (0, 0) ((j : ℝ) + 1) hL (M.get idx) ω := by
          intro M; induction M with
          | nil => simp
          | cons a tl ih => simp [Fin.prod_univ_succ, ih]
        rw [← hlist L, show L = (S'.toList.map fun i => if h : i.1 < n then List.replicate d (f ⟨i.1, h⟩) else []).flatten from rfl,
          List.map_flatten, List.prod_flatten, List.map_map, List.map_map]
        congr 1; refine List.map_congr_left fun i hi => ?_
        have hlt : i.1 < n := (Finset.mem_filter.mp (Finset.mem_toList.mp hi)).2
        simp [X, hlt, List.map_replicate, List.prod_replicate]
      refine (integrable_prod_phiDirSquare_dirHDMeasure m hm ((j : ℝ) + 1) hL hlam 0 (0, 0)
        (fun idx : Fin L.length => L.get idx)).congr (ae_of_all _ fun ω => (hprod_eq ω).symm)
    have hdy := abs_integral_prod_dyadic_le k hk X hint
    let e : Fin n ↪ Fin (2 ^ k) := ⟨fun i => ⟨i.1, lt_of_lt_of_le i.2 hn⟩,
      fun a b h => Fin.ext (by simpa using congr_arg Fin.val h)⟩
    have hev (i : Fin n) : (e i).1 = i.1 := rfl
    have hLHS : (∫ ω, ∏ i : Fin (2 ^ k), X i ω ∂μ) =
        dirHDSchwinger m hm lam hlam 0 (0, 0) ((j : ℝ) + 1) hL n f := by
      unfold dirHDSchwinger; refine integral_congr_ae (ae_of_all _ fun ω => ?_); dsimp only
      rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map e)) (fun i _ hi => by
        have hni : ¬i.1 < n := fun hlt => hi (Finset.mem_map.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [X, hni]), Finset.prod_map]
      exact Finset.prod_congr rfl fun i _ => by simp only [X, hev, i.2, ↓reduceDIte]
    have hRHS : (∏ i : Fin (2 ^ k), ∫ ω, (X i ω) ^ (2 ^ k) ∂μ) =
        ∏ i : Fin n, dirHDSchwinger m hm lam hlam 0 (0, 0) ((j : ℝ) + 1) hL (2 ^ k) (fun _ => f i) := by
      rw [← Finset.prod_subset (Finset.subset_univ (Finset.univ.map e)) (fun i _ hi => by
        have hni : ¬i.1 < n := fun hlt => hi (Finset.mem_map.mpr ⟨⟨i.1, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
        simp [X, hni]), Finset.prod_map]
      refine Finset.prod_congr rfl fun i _ => ?_
      unfold dirHDSchwinger; refine integral_congr_ae (ae_of_all _ fun ω => ?_); dsimp only
      simp only [X, hev, i.2, ↓reduceDIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hLHS, hRHS] at hdy; exact hdy
  have hsq : ∀ j : ℕ, IsDirSquare (dirSquare 0 (0, 0) ((j : ℝ) + 1)) := fun j => ⟨0, (0, 0), (j : ℝ) + 1, by positivity, rfl⟩
  have hcof : IsCofinalRegions (0 : ℝ × ℝ) (fun j : ℕ => dirSquare 0 (0, 0) ((j : ℝ) + 1)) :=
    isCofinal_dirSquare_seq 0 (0, 0)
  have hL : Tendsto (fun j : ℕ => |dirHDSchwingerSet m hm lam hlam (dirSquare 0 (0, 0) ((j : ℝ) + 1)) n f| ^ (2 ^ k))
      atTop (𝓝 (|phi4R2HDSchwinger m hm lam hlam n f| ^ (2 ^ k))) :=
    (((phi4R2HDSchwinger_tendsto_of_cofinal hm hlam hsq hcof n f).abs).pow (2 ^ k))
  have hR : Tendsto (fun j : ℕ => ∏ i : Fin n, dirHDSchwingerSet m hm lam hlam (dirSquare 0 (0, 0) ((j : ℝ) + 1)) (2 ^ k) (fun _ => f i))
      atTop (𝓝 (∏ i : Fin n, phi4R2HDSchwinger m hm lam hlam (2 ^ k) (fun _ => f i))) :=
    tendsto_finsetProd Finset.univ fun i _ => phi4R2HDSchwinger_tendsto_of_cofinal hm hlam hsq hcof (2 ^ k) (fun _ => f i)
  exact le_of_tendsto_of_tendsto hL hR (Eventually.of_forall hfin)

/-- **Unconditional `ISO(2)`-Invariant Multi-Point Schwinger Bound:**
`|S_n((g_i).euclidAct (θ_i) (a_i))| ≤ ∏ i, (S_{2^k}(g_i, …, g_i))^(1 / 2^k)`,
completely independent of all rotations `θ_i` and translations `a_i`. -/
theorem phi4R2HDSchwinger_euclidAct_abs_le {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {n k : ℕ} (hk : 1 ≤ k) (hn : n ≤ 2 ^ k) (g : Fin n → TestFnR2)
    (θ : Fin n → ℝ) (a : Fin n → ℝ × ℝ) :
    |phi4R2HDSchwinger m hm lam hlam n (fun i => (g i).euclidAct (θ i) (a i))| ≤
      ∏ i : Fin n, (phi4R2HDSchwinger m hm lam hlam (2 ^ k) (fun _ => g i)) ^ (((2 ^ k : ℕ) : ℝ)⁻¹) := by
  have hdy := phi4R2HDSchwinger_dyadic_pow_le hm hlam hk hn (fun i => (g i).euclidAct (θ i) (a i))
  have hinv (i : Fin n) :
      phi4R2HDSchwinger m hm lam hlam (2 ^ k) (fun _ => (g i).euclidAct (θ i) (a i)) =
        phi4R2HDSchwinger m hm lam hlam (2 ^ k) (fun _ => g i) :=
    phi4R2HDSchwinger_euclidAct hm hlam (θ i) (a i) (2 ^ k) (fun _ => g i)
  simp_rw [hinv] at hdy
  have hnn (i : Fin n) : 0 ≤ phi4R2HDSchwinger m hm lam hlam (2 ^ k) (fun _ => g i) := by
    have hsq : ∀ j : ℕ, IsDirSquare (dirSquare 0 (0, 0) ((j : ℝ) + 1)) := fun j => ⟨0, (0, 0), (j : ℝ) + 1, by positivity, rfl⟩
    have hcof := isCofinal_dirSquare_seq 0 (0, 0)
    refine ge_of_tendsto (phi4R2HDSchwinger_tendsto_of_cofinal hm hlam hsq hcof (2 ^ k) (fun _ => g i))
      (Eventually.of_forall fun j => ?_)
    rw [dirHDSchwingerSet_dirSquare m hm lam hlam 0 (0, 0) ((j : ℝ) + 1) (by positivity)]; unfold dirHDSchwinger
    refine integral_nonneg fun ω => ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    exact Even.pow_nonneg (even_two.pow_of_ne_zero (by omega)) _
  have hp : (0 : ℝ) < (2 ^ k : ℕ) := by positivity
  have hrpow : (|phi4R2HDSchwinger m hm lam hlam n (fun i => (g i).euclidAct (θ i) (a i))| ^ (2 ^ k)) ^ (((2 ^ k : ℕ) : ℝ)⁻¹) ≤
      (∏ i : Fin n, phi4R2HDSchwinger m hm lam hlam (2 ^ k) (fun _ => g i)) ^ (((2 ^ k : ℕ) : ℝ)⁻¹) :=
    Real.rpow_le_rpow (pow_nonneg (abs_nonneg _) _) hdy (inv_nonneg.mpr hp.le)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _), mul_inv_cancel₀ hp.ne', Real.rpow_one] at hrpow
  refine hrpow.trans_eq ?_
  exact (Real.finsetProd_rpow Finset.univ (fun i => phi4R2HDSchwinger m hm lam hlam (2 ^ k) (fun _ => g i))
    (fun i _ => hnn i) (((2 ^ k : ℕ) : ℝ)⁻¹)).symm

/-- **Uniform Hilbert-Norm Bound for Arbitrarily Shifted Positive-Time Monomials:**
the OS Hilbert-space norm of a monomial `φ(f₁(· - (t₁, a₁))) ⋯ φ(fₙ(· - (tₙ, aₙ))) Ω` is bounded
uniformly in all shifts `t_i ≥ 0` and `a_i ∈ ℝ`. -/
theorem dirHDOSMkC_monomial_norm_le {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)
    {n k : ℕ} (hk : 1 ≤ k) (hn : 2 * n ≤ 2 ^ k) (g : Fin n → PosTestFnR2)
    (t : Fin n → ℝ) (ht : ∀ i, 0 ≤ t i) (a : Fin n → ℝ) :
    let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
    let l : List PosTestFnR2 := List.ofFn fun i => ((g i).translateTime (t i) (ht i)).translateSpace (a i)
    ‖dirHDOSMkC m hm lam hlam hMB (Finsupp.single l 1)‖ ^ 2 ≤
      (∏ i : Fin n, (phi4R2HDSchwinger m hm lam hlam (2 ^ k) (fun _ => (g i).fn.reflect1)) ^ (((2 ^ k : ℕ) : ℝ)⁻¹)) *
      (∏ i : Fin n, (phi4R2HDSchwinger m hm lam hlam (2 ^ k) (fun _ => (g i).fn)) ^ (((2 ^ k : ℕ) : ℝ)⁻¹)) := by
  intro hMB l
  unfold dirHDOSMkC
  rw [LinearIsometry.norm_map, dirHDOSMk_norm_sq]
  have hbilin : dirHDInfOSBilinFun m hm lam hlam (Finsupp.single l 1) (Finsupp.single l 1) =
      dirHDInfListSchwinger m hm lam hlam ((l.map fun f => f.fn.reflect1) ++ (l.map fun f => f.fn)) := by
    simp [dirHDInfOSBilinFun]
  rw [hbilin]
  let L := (l.map fun f => f.fn.reflect1) ++ (l.map fun f => f.fn)
  have hlen : L.length = n + n := by simp [L, l]
  let base : Fin (n + n) → TestFnR2 := fun idx =>
    if h : idx.1 < n then (g ⟨idx.1, h⟩).fn.reflect1 else (g ⟨idx.1 - n, by omega⟩).fn
  let shift : Fin (n + n) → ℝ × ℝ := fun idx =>
    if h : idx.1 < n then (-t ⟨idx.1, h⟩, a ⟨idx.1, h⟩) else (t ⟨idx.1 - n, by omega⟩, a ⟨idx.1 - n, by omega⟩)
  have hcast : dirHDInfListSchwinger m hm lam hlam L =
      phi4R2HDSchwinger m hm lam hlam (n + n) (fun idx => (base idx).euclidAct 0 (shift idx)) := by
    unfold dirHDInfListSchwinger phi4R2HDSchwinger
    refine dirHDInfSchwinger_cast hlen m hm lam hlam _ _ fun idx => ?_
    simp only [L, l, List.get_eq_getElem, finCongr_apply]
    by_cases h : idx.1 < n
    · rw [List.getElem_append_left (by simp [h])]
      simp only [List.getElem_map, List.getElem_ofFn, base, shift, Fin.val_cast, h, ↓reduceDIte]
      ext ⟨x₁, x₂⟩
      simp only [PosTestFnR2.translateTime, PosTestFnR2.translateSpace, TestFnR2.euclidAct,
        TestFnR2.translate_toFun, TestFnR2.rotate_toFun, TestFnR2.reflect1_toFun, rot2D,
        Real.cos_zero, Real.sin_zero, neg_zero]
      congr 1; apply Prod.ext <;> ring
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_ofFn, List.getElem_map, List.getElem_ofFn,
        base, shift, Fin.val_cast, h, ↓reduceDIte]
      ext ⟨x₁, x₂⟩
      simp only [PosTestFnR2.translateTime, PosTestFnR2.translateSpace, TestFnR2.euclidAct,
        TestFnR2.translate_toFun, TestFnR2.rotate_toFun, rot2D, Real.cos_zero, Real.sin_zero, neg_zero]
      congr 1; apply Prod.ext <;> ring
  rw [hcast]
  refine (le_abs_self _).trans ((phi4R2HDSchwinger_euclidAct_abs_le hm hlam hk (by omega) base (fun _ => 0) shift).trans_eq ?_)
  rw [Fin.prod_univ_add]
  congr 1
  · exact Finset.prod_congr rfl fun i _ => by simp only [base, Fin.val_castAdd, i.2, ↓reduceDIte]
  · exact Finset.prod_congr rfl fun i _ => by
      have hni : ¬(n + i.1 < n) := by omega
      simp only [base, Fin.val_natAdd, hni, ↓reduceDIte, Nat.add_sub_cancel_left]

/-! ### 2. Multi-Point 2D Forward Tubes & Unconditional Multi-Cut / Two-Point Continuation -/

/-- Open `m`-variable 2D Euclidean forward tube `{(w_0, …, w_{m-1}) | ∀ k, |Im w_{k,1}| < Re w_{k,0}}`. -/
def ForwardTube2D (m : ℕ) : Set (Fin m → ℂ × ℂ) := {ζ | ∀ k : Fin m, ζ k ∈ euclidTube2D}

/-- Closed `m`-variable 2D Euclidean forward tube `{(w_0, …, w_{m-1}) | ∀ k, |Im w_{k,1}| ≤ Re w_{k,0}}`. -/
def ClosedForwardTube2D (m : ℕ) : Set (Fin m → ℂ × ℂ) := {ζ | ∀ k : Fin m, ζ k ∈ closedEuclidTube2D}

lemma isOpen_forwardTube2D (m : ℕ) : IsOpen (ForwardTube2D m) := by
  have heq : ForwardTube2D m = ⋂ k : Fin m, (fun ζ : Fin m → ℂ × ℂ => ζ k) ⁻¹' euclidTube2D := by
    ext ζ; simp [ForwardTube2D]
  rw [heq]
  exact isOpen_iInter_of_finite fun k => isOpen_euclidTube2D.preimage (continuous_apply k)

lemma forwardTube2D_subset_closed (m : ℕ) : ForwardTube2D m ⊆ ClosedForwardTube2D m :=
  fun _ hζ k => euclidTube2D_subset_closed (hζ k)

section UnconditionalMultiCut

variable {m : ℝ} (hm : 0 < m) {lam : ℝ} (hlam : 0 ≤ lam)

/-- **Unconditional Multi-Cut 2D Complex-Spacetime Continuation:**
for any left/right positive-time polynomials `P_L, P_R : PosPolyR2`, defines the analytic
continuation `w ↦ ⟪u_L, e^{-w₀ H + i w₁ P} u_R⟫_ℂ` on `closedEuclidTube2D`. -/
def dirHDMultiCutTube (P_L P_R : PosPolyR2) (w : ℂ × ℂ) : ℂ :=
  dirHDConeForm (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) w
    (dirHDOSMkC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) P_L)
    (dirHDOSMkC m hm lam hlam (unconditionalDirichletHDMonotoneAndBounded m hm lam hlam) P_R)

theorem dirHDMultiCutTube_differentiableOn (P_L P_R : PosPolyR2) :
    DifferentiableOn ℂ (dirHDMultiCutTube hm hlam P_L P_R) euclidTube2D :=
  dirHDConeForm_differentiableOn _ _ _

theorem dirHDMultiCutTube_continuousOn (P_L P_R : PosPolyR2) :
    ContinuousOn (dirHDMultiCutTube hm hlam P_L P_R) closedEuclidTube2D :=
  dirHDConeForm_continuousOn _ _ _

theorem dirHDMultiCutTube_euclid_eq (P_L P_R : PosPolyR2) {σ : ℝ} (hσ : 0 ≤ σ) (a : ℝ) :
    dirHDMultiCutTube hm hlam P_L P_R ((σ : ℂ), (a : ℂ)) =
      (dirHDInfOSBilinFun m hm lam hlam P_L (posPolyTimeShift σ hσ (posPolySpaceShift a P_R)) : ℂ) := by
  let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
  have hw : ((σ : ℂ), (a : ℂ)) ∈ closedEuclidTube2D := by simpa [closedEuclidTube2D] using hσ
  dsimp only [dirHDMultiCutTube]
  rw [← dirHDConeClosedC_inner hMB hw, dirHDConeClosedC_real_eq hMB hσ a]
  change ⟪dirHDOSMkC m hm lam hlam hMB P_L,
    HilbertComplexification.complexifyCLM (dirHDTransferCLM m hm lam hlam hMB σ hσ)
      (HilbertComplexification.complexifyCLM (dirHDSpaceCLM m hm lam hlam hMB a)
        (HilbertComplexification.ofReal (dirHDOSMk m hm lam hlam hMB P_R)))⟫_ℂ = _
  rw [HilbertComplexification.complexifyCLM_ofReal, dirHDSpaceCLM_mk,
    HilbertComplexification.complexifyCLM_ofReal, dirHDTransferCLM_mk, ← dirHDOSMkC, dirHDOSMkC_inner]

theorem dirHDMultiCutTube_minkowski_eq (P_L P_R : PosPolyR2) (t a : ℝ) :
    let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
    dirHDMultiCutTube hm hlam P_L P_R (I * (t : ℂ), (a : ℂ)) =
      ⟪dirHDOSMkC m hm lam hlam hMB P_L,
        dirHDSpacetimeUnitaryC m hm lam hlam hMB t a (dirHDOSMkC m hm lam hlam hMB P_R)⟫_ℂ := by
  let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
  have hw : (I * (t : ℂ), (a : ℂ)) ∈ closedEuclidTube2D := by simp [closedEuclidTube2D]
  dsimp only [dirHDMultiCutTube]
  rw [← dirHDConeClosedC_inner hMB hw, dirHDConeClosedC_minkowski_eq hMB t a]; rfl

theorem dirHDMultiCutTube_norm_le (P_L P_R : PosPolyR2) {w : ℂ × ℂ} (hw : w ∈ closedEuclidTube2D) :
    let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
    ‖dirHDMultiCutTube hm hlam P_L P_R w‖ ≤
      ‖dirHDOSMkC m hm lam hlam hMB P_L‖ * ‖dirHDOSMkC m hm lam hlam hMB P_R‖ := by
  let hMB := unconditionalDirichletHDMonotoneAndBounded m hm lam hlam
  dsimp only [dirHDMultiCutTube]
  rw [← dirHDConeClosedC_inner hMB hw]
  calc _ ≤ ‖dirHDOSMkC m hm lam hlam hMB P_L‖ * ‖dirHDConeClosedC hMB w hw (dirHDOSMkC m hm lam hlam hMB P_R)‖ :=
        norm_inner_le_norm _ _
    _ ≤ ‖dirHDOSMkC m hm lam hlam hMB P_L‖ * (1 * ‖dirHDOSMkC m hm lam hlam hMB P_R‖) :=
        mul_le_mul_of_nonneg_left (((dirHDConeClosedC hMB w hw).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (dirHDConeClosedC_norm_le hMB hw) (norm_nonneg _))) (norm_nonneg _)
    _ = _ := by ring

/-- **Unconditional Interacting 2-Point Wightman Tube Function** for `phi4R2HDSchwinger`:
analytically continues `(σ, a) ↦ phi4R2HDSchwinger 2 ![f.reflect1, g.translate (σ, a)]` to
`closedEuclidTube2D`. -/
def dirHDTwoPointTube (f g : PosTestFnR2) (w : ℂ × ℂ) : ℂ :=
  dirHDMultiCutTube hm hlam (Finsupp.single [f] 1) (Finsupp.single [g] 1) w

theorem dirHDTwoPointTube_euclid_eq (f g : PosTestFnR2) {σ : ℝ} (hσ : 0 ≤ σ) (a : ℝ) :
    dirHDTwoPointTube hm hlam f g ((σ : ℂ), (a : ℂ)) =
      (phi4R2HDSchwinger m hm lam hlam 2 ![f.fn.reflect1, ((g.translateSpace a).translateTime σ hσ).fn] : ℂ) := by
  unfold dirHDTwoPointTube
  rw [dirHDMultiCutTube_euclid_eq hm hlam _ _ hσ a]
  congr 1
  simp only [dirHDInfOSBilinFun, posPolyTimeShift, posPolySpaceShift, Finsupp.lmapDomain_apply,
    Finsupp.mapDomain_single, Finsupp.sum_single_index, zero_mul, mul_zero, one_mul,
    List.map_cons, List.map_nil, List.cons_append, List.nil_append]
  unfold dirHDInfListSchwinger phi4R2HDSchwinger
  refine dirHDInfSchwinger_cast (by simp : ([f.fn.reflect1, ((g.translateSpace a).translateTime σ hσ).fn]).length = 2)
    m hm lam hlam _ _ fun i => by fin_cases i <;> rfl

end UnconditionalMultiCut

end

end SymmetryPhysics.QFT2D.Phi42D
