/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D.LatticeCosineModel
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-!
# Bond-Midpoint Reflection Positivity and 1D/2D Lattice Chessboard Inequalities

Establishes reflection positivity and chessboard inequalities on the periodic 2D lattice
`Lat2D N = Fin N × Fin N` for the massive cosine-perturbed scalar field theory:

1. **Abstract 1D Chessboard Inequality (`abstract_chessboard_1d`):** for any even length `M = 2 * h`
   (`h ≥ 1`) and any nonnegative, cyclically shift-invariant, half-reflection-positive functional
   `Φ : (Fin M → α) → ℝ`, `(Φ f)^M ≤ ∏ i : Fin M, Φ (fun _ => f i)`.
2. **Real Gaussian Bond Decoupling (`exp_neg_half_sq_sub_eq_gaussian`):**
   `exp(-(κ/2)(u - v)²) = (1/√(2π)) ∫ exp(-t²/2) * exp(-κ u² + √κ t u) * exp(-κ v² + √κ t v) dt`.
3. **Half-Lattice Reflection Positivity (`latCosine_half_rp`):** for any even width `N = 2 * h`
   (`h ≥ 1`) and any bounded nonnegative measurable half-lattice observables `FL, FR`,
   `(∫ FL(φ_L) FR(Θ φ_R) W(φ))² ≤ (∫ FL(φ_L) FL(Θ φ_R) W(φ)) * (∫ FR(φ_L) FR(Θ φ_R) W(φ))`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-! ### 1. Abstract 1D Chessboard Inequality on Even Cycles `Fin (2 * h)` -/

/-- Left-half reflection on `Fin (2 * h)`: keeps `i < h` and mirrors `i ≥ h` to `2h - 1 - i`. -/
def halfReflectLeft {h : ℕ} (f : Fin (2 * h) → α) : Fin (2 * h) → α := fun i =>
  if _ : i.1 < h then f i else f ⟨2 * h - 1 - i.1, by omega⟩

/-- Right-half reflection on `Fin (2 * h)`: mirrors `i < h` to `2h - 1 - i` and keeps `i ≥ h`. -/
def halfReflectRight {h : ℕ} (f : Fin (2 * h) → α) : Fin (2 * h) → α := fun i =>
  if _ : i.1 < h then f ⟨2 * h - 1 - i.1, by omega⟩ else f i

/-- Cyclic shift by `k` steps on `Fin M`. -/
def finShift {M : ℕ} (hM : 0 < M) (k : ℕ) (i : Fin M) : Fin M :=
  ⟨(i.1 + k) % M, Nat.mod_lt _ hM⟩

private lemma finShift_zero {M : ℕ} (hM : 0 < M) (i : Fin M) : finShift hM 0 i = i := by
  apply Fin.ext; simp [finShift, Nat.mod_eq_of_lt i.2]

private lemma finShift_add {M : ℕ} (hM : 0 < M) (a b : ℕ) (i : Fin M) :
    finShift hM (a + b) i = finShift hM b (finShift hM a i) := by
  apply Fin.ext; dsimp [finShift]
  rw [← add_assoc, Nat.add_mod (i.1 + a)]
  conv_rhs => rw [Nat.add_mod ((i.1 + a) % M), Nat.mod_mod]

private lemma finShift_one_eq_succ {M : ℕ} (hM : 0 < M) (i : Fin M) :
    finShift hM 1 i = finSuccMod i := by
  apply Fin.ext; rfl

private def constRunFrom {M : ℕ} (hM : 0 < M) (c : Fin M → Fin M) (s : Fin M) : ℕ :=
  ((Finset.range (M + 1)).filter fun L => ∀ j : ℕ, j < L → c (finShift hM j s) = c s).max'
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun j hj => by
      rw [show j = 0 by omega, finShift_zero]⟩⟩

private def maxConstRun {M : ℕ} (hM : 0 < M) (c : Fin M → Fin M) : ℕ :=
  (Finset.univ.image (constRunFrom hM c)).max'
    (Finset.image_nonempty.mpr ⟨⟨0, hM⟩, Finset.mem_univ _⟩)

private lemma constRunFrom_le {M : ℕ} (hM : 0 < M) (c : Fin M → Fin M) (s : Fin M) :
    constRunFrom hM c s ≤ M := by
  have hmem := Finset.max'_mem _ (show ((Finset.range (M + 1)).filter fun L =>
      ∀ j : ℕ, j < L → c (finShift hM j s) = c s).Nonempty from
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun j hj => by
      rw [show j = 0 by omega, finShift_zero]⟩⟩)
  have hr := Finset.mem_range.mp (Finset.mem_filter.mp hmem).1; unfold constRunFrom; omega

private lemma constRunFrom_spec {M : ℕ} (hM : 0 < M) (c : Fin M → Fin M) (s : Fin M) :
    ∀ j : ℕ, j < constRunFrom hM c s → c (finShift hM j s) = c s := by
  have hmem := Finset.max'_mem _ (show ((Finset.range (M + 1)).filter fun L =>
      ∀ j : ℕ, j < L → c (finShift hM j s) = c s).Nonempty from
    ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), fun j hj => by
      rw [show j = 0 by omega, finShift_zero]⟩⟩)
  exact (Finset.mem_filter.mp hmem).2

private lemma le_constRunFrom {M : ℕ} (hM : 0 < M) (c : Fin M → Fin M) (s : Fin M) {L : ℕ}
    (hL : L ≤ M) (hrun : ∀ j : ℕ, j < L → c (finShift hM j s) = c s) :
    L ≤ constRunFrom hM c s :=
  Finset.le_max' _ L (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hrun⟩)

private lemma le_maxConstRun {M : ℕ} (hM : 0 < M) (c : Fin M → Fin M) (s : Fin M) :
    constRunFrom hM c s ≤ maxConstRun hM c :=
  Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ s))

/-- **Abstract 1D Chessboard Inequality (`abstract_chessboard_1d`):**
for any even length `M = 2 * h` (`h ≥ 1`) and any nonnegative, cyclically shift-invariant,
half-reflection-positive functional `Φ : (Fin (2 * h) → α) → ℝ`,
`(Φ f)^(2 * h) ≤ ∏ i : Fin (2 * h), Φ (fun _ => f i)`. -/
theorem abstract_chessboard_1d {α : Type*} {h : ℕ} (hh : 1 ≤ h)
    (Φ : (Fin (2 * h) → α) → ℝ)
    (hnn : ∀ f, 0 ≤ Φ f)
    (hshift : ∀ f, Φ (fun i => f (finSuccMod i)) = Φ f)
    (hRP : ∀ f, (Φ f) ^ 2 ≤ Φ (halfReflectLeft f) * Φ (halfReflectRight f))
    (f : Fin (2 * h) → α) :
    (Φ f) ^ (2 * h) ≤ ∏ i : Fin (2 * h), Φ (fun _ => f i) := by
  have hM : 0 < 2 * h := by omega
  have hshift_k : ∀ (k : ℕ) (g : Fin (2 * h) → α), Φ (fun i => g (finShift hM k i)) = Φ g := by
    intro k; induction k with
    | zero => intro g; simp [finShift_zero]
    | succ k ih =>
      intro g
      let g' : Fin (2 * h) → α := fun j => g (finShift hM k j)
      have heq : (fun i => g (finShift hM (k + 1) i)) = fun i => g' (finSuccMod i) :=
        funext fun i => by
          dsimp only [g']; rw [← finShift_one_eq_succ hM, ← finShift_add hM 1 k, add_comm]
      rw [heq, hshift g']; exact ih g
  suffices hε : ∀ ε : ℝ, 0 < ε → (Φ f) ^ (2 * h) ≤ ∏ i : Fin (2 * h), (Φ (fun _ => f i) + ε) by
    have hlim : Tendsto (fun ε : ℝ => ∏ i : Fin (2 * h), (Φ (fun _ => f i) + ε)) (𝓝[>] 0)
        (nhds (∏ i : Fin (2 * h), (Φ (fun _ => f i) + 0))) :=
      tendsto_finsetProd Finset.univ fun i _ =>
        tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds)
    simp only [add_zero] at hlim
    exact ge_of_tendsto hlim (eventually_nhdsWithin_of_forall fun ε hεp => hε ε hεp)
  intro ε hε
  let D : (Fin (2 * h) → Fin (2 * h)) → ℝ := fun c => ∏ i : Fin (2 * h), (Φ (fun _ => f (c i)) + ε)
  have hD_pos : ∀ c, 0 < D c := fun c => Finset.prod_pos fun i _ => by linarith [hnn (fun _ => f (c i))]
  let W : (Fin (2 * h) → Fin (2 * h)) → ℝ := fun c => (Φ (f ∘ c)) ^ (2 * h) / D c
  have hW_nn : ∀ c, 0 ≤ W c := fun c => div_nonneg (pow_nonneg (hnn _) _) (hD_pos c).le
  have hD_shift : ∀ (k : ℕ) (c : Fin (2 * h) → Fin (2 * h)), D (fun i => c (finShift hM k i)) = D c := fun k c => by
    let e : Fin (2 * h) ≃ Fin (2 * h) :=
      { toFun := finShift hM k
        invFun := finShift hM (2 * h - k % (2 * h))
        left_inv := fun i => by
          apply Fin.ext; dsimp [finShift]
          have hk : k % (2 * h) < 2 * h := Nat.mod_lt k hM
          have hdiv := Nat.div_add_mod k (2 * h)
          have hsub : k % (2 * h) + (2 * h - k % (2 * h)) = 2 * h := by omega
          have heq : i.1 + k + (2 * h - k % (2 * h)) = i.1 + (k / (2 * h) + 1) * (2 * h) := by linarith
          rw [Nat.add_mod ((i.1 + k) % (2 * h)), Nat.mod_mod, ← Nat.add_mod, heq,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
        right_inv := fun i => by
          apply Fin.ext; dsimp [finShift]
          have hk : k % (2 * h) < 2 * h := Nat.mod_lt k hM
          have hdiv := Nat.div_add_mod k (2 * h)
          have hsub : k % (2 * h) + (2 * h - k % (2 * h)) = 2 * h := by omega
          have heq : i.1 + (2 * h - k % (2 * h)) + k = i.1 + (k / (2 * h) + 1) * (2 * h) := by linarith
          rw [Nat.add_mod ((i.1 + (2 * h - k % (2 * h))) % (2 * h)), Nat.mod_mod, ← Nat.add_mod, heq,
            Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2] }
    exact Fintype.prod_equiv e _ _ fun _ => rfl
  have hW_shift : ∀ (k : ℕ) (c : Fin (2 * h) → Fin (2 * h)), W (fun i => c (finShift hM k i)) = W c := fun k c => by
    dsimp only [W]; rw [hD_shift k c]
    have hcomp : f ∘ (fun i => c (finShift hM k i)) = fun i => (f ∘ c) (finShift hM k i) := rfl
    rw [hcomp, hshift_k k (f ∘ c)]
  have hD_RP : ∀ c : Fin (2 * h) → Fin (2 * h),
      (D c) ^ 2 = D (halfReflectLeft c) * D (halfReflectRight c) := fun c => by
    let g : Fin (2 * h) → ℝ := fun i => Φ (fun _ => f (c i)) + ε
    have hsplit : ∀ u : Fin (2 * h) → ℝ, ∏ i : Fin (2 * h), u i =
        (∏ i ∈ Finset.univ.filter (fun i : Fin (2 * h) => i.1 < h), u i) *
        (∏ i ∈ Finset.univ.filter (fun i : Fin (2 * h) => ¬ i.1 < h), u i) := fun u =>
      (Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin (2 * h) => i.1 < h) u).symm
    have hmir : ∀ (u : Fin (2 * h) → ℝ),
        ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * h) => ¬ i.1 < h), u ⟨2 * h - 1 - i.1, by omega⟩ =
        ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * h) => i.1 < h), u i := fun u =>
      Finset.prod_bij (fun i _ => ⟨2 * h - 1 - i.1, by omega⟩) (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)
        (fun i₁ _ i₂ _ heq => by
          have hv := congrArg Fin.val heq; simp only at hv
          have h1 := i₁.2; have h2 := i₂.2; apply Fin.ext; omega)
        (fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨⟨2 * h - 1 - j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            by apply Fin.ext; dsimp; omega⟩)
        (fun _ _ => rfl)
    have hmir2 : ∀ (u : Fin (2 * h) → ℝ),
        ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * h) => i.1 < h), u ⟨2 * h - 1 - i.1, by omega⟩ =
        ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * h) => ¬ i.1 < h), u i := fun u =>
      Finset.prod_bij (fun i _ => ⟨2 * h - 1 - i.1, by omega⟩) (fun i hi => by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega)
        (fun i₁ _ i₂ _ heq => by
          have hv := congrArg Fin.val heq; simp only at hv
          have h1 := i₁.2; have h2 := i₂.2; apply Fin.ext; omega)
        (fun j hj => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          have hj2 := j.2
          refine ⟨⟨2 * h - 1 - j.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
            by apply Fin.ext; dsimp; omega⟩)
        (fun _ _ => rfl)
    have hL : D (halfReflectLeft c) = (∏ i ∈ Finset.univ.filter (fun i : Fin (2 * h) => i.1 < h), g i) ^ 2 := by
      dsimp only [D]; rw [hsplit]
      have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * h) => i.1 < h), (Φ (fun _ => f (halfReflectLeft c i)) + ε) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * h) => i.1 < h), g i :=
        Finset.prod_congr rfl fun i hi => by simp [halfReflectLeft, (Finset.mem_filter.mp hi).2, g]
      have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * h) => ¬ i.1 < h), (Φ (fun _ => f (halfReflectLeft c i)) + ε) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * h) => ¬ i.1 < h), g ⟨2 * h - 1 - i.1, by omega⟩ :=
        Finset.prod_congr rfl fun i hi => by simp [halfReflectLeft, (Finset.mem_filter.mp hi).2, g]
      rw [h1, h2, hmir g, sq]
    have hR : D (halfReflectRight c) = (∏ i ∈ Finset.univ.filter (fun i : Fin (2 * h) => ¬ i.1 < h), g i) ^ 2 := by
      dsimp only [D]; rw [hsplit]
      have h1 : ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * h) => i.1 < h), (Φ (fun _ => f (halfReflectRight c i)) + ε) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * h) => i.1 < h), g ⟨2 * h - 1 - i.1, by omega⟩ :=
        Finset.prod_congr rfl fun i hi => by simp [halfReflectRight, (Finset.mem_filter.mp hi).2, g]
      have h2 : ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * h) => ¬ i.1 < h), (Φ (fun _ => f (halfReflectRight c i)) + ε) =
          ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * h) => ¬ i.1 < h), g i :=
        Finset.prod_congr rfl fun i hi => by simp [halfReflectRight, (Finset.mem_filter.mp hi).2, g]
      rw [h1, h2, hmir2 g, sq]
    rw [hL, hR]; dsimp only [D]; rw [hsplit g]; ring
  have hW_RP : ∀ c : Fin (2 * h) → Fin (2 * h),
      (W c) ^ 2 ≤ W (halfReflectLeft c) * W (halfReflectRight c) := fun c => by
    dsimp only [W]; rw [div_pow, div_mul_div_comm, ← hD_RP c]
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    rw [← pow_mul, mul_comm (2 * h) 2, pow_mul, ← mul_pow]
    have hcompL : f ∘ halfReflectLeft c = halfReflectLeft (f ∘ c) := funext fun i => by
      dsimp only [Function.comp_apply, halfReflectLeft]; split_ifs <;> rfl
    have hcompR : f ∘ halfReflectRight c = halfReflectRight (f ∘ c) := funext fun i => by
      dsimp only [Function.comp_apply, halfReflectRight]; split_ifs <;> rfl
    rw [hcompL, hcompR]
    exact pow_le_pow_left₀ (sq_nonneg _) (hRP (f ∘ c)) (2 * h)
  obtain ⟨c_max, _, hc_max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin (2 * h) → Fin (2 * h))) W
    ⟨id, Finset.mem_univ id⟩
  let Mset := Finset.univ.filter fun c : Fin (2 * h) → Fin (2 * h) => W c = W c_max
  obtain ⟨c, hc_mem, hc_run⟩ := Finset.exists_max_image Mset (maxConstRun hM)
    ⟨c_max, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  have hWc_max : ∀ d, W d ≤ W c := fun d => (hc_max d (Finset.mem_univ d)).trans_eq (Finset.mem_filter.mp hc_mem).2.symm
  have hWc_le1 : W c ≤ 1 := by
    by_cases hW0 : W c = 0
    · linarith
    have hWpos : 0 < W c := lt_of_le_of_ne (hW_nn c) (Ne.symm hW0)
    by_cases hfull : maxConstRun hM c = 2 * h
    · obtain ⟨s, hs_eq⟩ : ∃ s : Fin (2 * h), constRunFrom hM c s = 2 * h := by
        have hmem : maxConstRun hM c ∈ Finset.univ.image (constRunFrom hM c) :=
          Finset.max'_mem _ (Finset.image_nonempty.mpr ⟨(⟨0, hM⟩ : Fin (2 * h)), Finset.mem_univ _⟩)
        rw [hfull] at hmem
        obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hmem; exact ⟨s, hs⟩
      have hconst : ∀ i : Fin (2 * h), c i = c s := fun i => by
        let j : ℕ := (i.1 + 2 * h - s.1) % (2 * h)
        have hj : j < constRunFrom hM c s := by rw [hs_eq]; exact Nat.mod_lt _ hM
        have hsh : finShift hM j s = i := by
          apply Fin.ext; dsimp [finShift, j]
          rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, show s.1 + (i.1 + 2 * h - s.1) = i.1 + 2 * h by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt i.2]
        rw [← hsh]; exact constRunFrom_spec hM c s j hj
      dsimp only [W, D]
      have hcomp : f ∘ c = fun _ => f (c s) := funext fun i => by simp [hconst i]
      have hprod : ∏ i : Fin (2 * h), (Φ (fun _ => f (c i)) + ε) = (Φ (fun _ => f (c s)) + ε) ^ (2 * h) := by
        rw [Finset.prod_congr rfl fun i _ => by rw [hconst i], Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hcomp, hprod, div_le_one (pow_pos (by linarith [hnn (fun _ => f (c s))]) _)]
      exact pow_le_pow_left₀ (hnn _) (by linarith) _
    · exfalso
      have hmem : maxConstRun hM c ∈ Finset.univ.image (constRunFrom hM c) :=
        Finset.max'_mem _ (Finset.image_nonempty.mpr ⟨(⟨0, hM⟩ : Fin (2 * h)), Finset.mem_univ _⟩)
      obtain ⟨s, _, hs⟩ := Finset.mem_image.mp hmem
      set L : ℕ := maxConstRun hM c
      have hL_lt : L < 2 * h := lt_of_le_of_ne (hs ▸ constRunFrom_le hM c s) hfull
      have hL_pos : 1 ≤ L := by
        rw [← hs]; exact le_constRunFrom hM c s (by omega) fun j hj => by
          rw [show j = 0 by omega, finShift_zero]
      let c' : Fin (2 * h) → Fin (2 * h) := fun i => c (finShift hM s.1 i)
      have hWc' : W c' = W c := hW_shift s.1 c
      have hc'_run : ∀ j : ℕ, (hj : j < L) → c' ⟨j, lt_trans hj hL_lt⟩ = c s := fun j hj => by
        dsimp only [c']
        have hsh : finShift hM s.1 ⟨j, lt_trans hj hL_lt⟩ = finShift hM j s := by
          apply Fin.ext; dsimp [finShift]; congr 1; omega
        rw [hsh]; exact constRunFrom_spec hM c s j (by omega)
      have hRP' := hW_RP c'; rw [hWc'] at hRP'
      have hWL_eq : W (halfReflectLeft c') = W c := by
        by_contra hne
        have hlt : W (halfReflectLeft c') < W c := lt_of_le_of_ne (hWc_max _) hne
        have hmul : W (halfReflectLeft c') * W (halfReflectRight c') < W c * W c := by
          nlinarith [hWpos, hWc_max (halfReflectRight c'), hW_nn (halfReflectRight c'), hW_nn (halfReflectLeft c')]
        linarith [sq (W c)]
      have hWL_mem : halfReflectLeft c' ∈ Mset :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hWL_eq.trans (Finset.mem_filter.mp hc_mem).2⟩
      have hrun_le : maxConstRun hM (halfReflectLeft c') ≤ L := hc_run (halfReflectLeft c') hWL_mem
      let L' : ℕ := min (2 * h) (2 * L)
      have hL'_gt : L < L' := by dsimp [L']; omega
      have hL'_le : L' ≤ 2 * h := min_le_left _ _
      let s' : Fin (2 * h) := ⟨2 * h - min h L, by omega⟩
      have hrun' : ∀ j : ℕ, j < L' → halfReflectLeft c' (finShift hM j s') = halfReflectLeft c' s' := by
        have hs'_val : halfReflectLeft c' s' = c s := by
          dsimp only [halfReflectLeft, s']; rw [dif_neg (by omega)]
          have h1 := hc'_run (min h L - 1) (by omega)
          convert h1 using 2; apply Fin.ext; dsimp; omega
        intro j hj; rw [hs'_val]
        by_cases hlt : j < min h L
        · have hpos : (finShift hM j s').1 = 2 * h - min h L + j := by
            dsimp [finShift, s']; rw [Nat.mod_eq_of_lt (by omega)]
          dsimp only [halfReflectLeft]; rw [dif_neg (by omega)]
          have h1 := hc'_run (min h L - 1 - j) (by omega)
          convert h1 using 2; apply Fin.ext; dsimp; omega
        · have hpos : (finShift hM j s').1 = j - min h L := by
            dsimp [finShift, s']
            have : 2 * h - min h L + j = (j - min h L) + 2 * h := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
          by_cases hlt2 : j - min h L < h
          · dsimp only [halfReflectLeft]; rw [dif_pos (by omega)]
            have h1 := hc'_run (j - min h L) (by dsimp [L'] at hj; omega)
            convert h1 using 2; apply Fin.ext; exact hpos
          · dsimp only [halfReflectLeft]; rw [dif_neg (by omega)]
            have h1 := hc'_run (2 * h - 1 - (j - min h L)) (by dsimp [L'] at hj; omega)
            convert h1 using 2; apply Fin.ext; dsimp; omega
      have hge := (le_constRunFrom hM (halfReflectLeft c') s' hL'_le hrun').trans (le_maxConstRun hM _ s')
      omega
  have hid := (hWc_max id).trans hWc_le1
  have hid' : (Φ f) ^ (2 * h) / D id ≤ 1 := by simpa [W] using hid
  exact (div_le_one (hD_pos id)).mp hid'


end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D
