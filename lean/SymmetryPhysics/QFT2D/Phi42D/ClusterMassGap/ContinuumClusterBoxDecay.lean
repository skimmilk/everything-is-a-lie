/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Phi42D.ClusterMassGap.ContinuumClusterBridge

/-!
# Continuum Finite-Volume Exponential Clustering on Centered Squares

Combines `latHDSchwinger_eq_hdExpect`, `hdExpect_connected_smearedProd_decay`, and
`tendsto_latHDSchwinger_rotSquare` to prove `dirHDSchwinger_connected_decay_box`:
for `m ≥ mCluster0`, `0 ≤ lam ≤ 1`, any two test-function lists `l₁, l₂`, large separation
`t ≥ 2 * (R₁ + R₂) + 10`, and any box size `L ≥ ⌈t⌉₊ + R₁ + R₂ + 6`, the finite-volume
continuum Half-Dirichlet connected correlation on `dirSquare 0 (0, 0) (2 L)` decays as
`C₀ * exp (-t)` with `C₀` strictly independent of `(L, t, m, lam)`.
-/

namespace SymmetryPhysics.QFT2D.Phi42D

open scoped Real ENNReal NNReal BigOperators Matrix
open MeasureTheory ProbabilityTheory Filter Topology Set

noncomputable section

private theorem polyDiam_translate (S : Finset (ℤ × ℤ)) (v : ℤ × ℤ) :
    polyDiam (S.image (· + v)) = polyDiam S := by
  unfold polyDiam
  have hgrid : ∀ a b : ℤ × ℤ, gridDist (a + v) (b + v) = gridDist a b := fun a b => by
    unfold gridDist; congr 1 <;> congr 1 <;> congr 1 <;> simp
  refine le_antisymm ?_ ?_
  · refine Finset.sup_le fun p hp => ?_
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    obtain ⟨a, ha, hpa⟩ := Finset.mem_image.mp h1
    obtain ⟨b, hb, hpb⟩ := Finset.mem_image.mp h2
    rw [← hpa, ← hpb, hgrid]
    exact Finset.le_sup (f := fun q : (ℤ × ℤ) × (ℤ × ℤ) => gridDist q.1 q.2)
      (b := (a, b)) (Finset.mem_product.mpr ⟨ha, hb⟩)
  · refine Finset.sup_le fun p hp => ?_
    rcases Finset.mem_product.mp hp with ⟨h1, h2⟩
    have hmem : (p.1 + v, p.2 + v) ∈ S.image (· + v) ×ˢ S.image (· + v) :=
      Finset.mem_product.mpr ⟨Finset.mem_image_of_mem _ h1, Finset.mem_image_of_mem _ h2⟩
    rw [← hgrid p.1 p.2]
    exact Finset.le_sup (f := fun q : (ℤ × ℤ) × (ℤ × ℤ) => gridDist q.1 q.2)
      (b := (p.1 + v, p.2 + v)) hmem

private theorem list_suppRadius_le (l : List TestFnR2) {g : TestFnR2} (hg : g ∈ l) :
    g.suppRadius ≤ (l.map TestFnR2.suppRadius).foldr max 1 := by
  induction l with
  | nil => cases hg
  | cons a tl ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hg with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

private theorem list_supNorm_le (l : List TestFnR2) {g : TestFnR2} (hg : g ∈ l) :
    g.supNorm ≤ (l.map TestFnR2.supNorm).foldr max 1 := by
  induction l with
  | nil => cases hg
  | cons a tl ih =>
    simp only [List.map_cons, List.foldr_cons]
    rcases List.mem_cons.mp hg with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

private theorem list_one_le_foldr_supNorm (l : List TestFnR2) :
    (1 : ℝ) ≤ (l.map TestFnR2.supNorm).foldr max 1 := by
  induction l with
  | nil => simp
  | cons a tl ih => simp only [List.map_cons, List.foldr_cons]; exact ih.trans (le_max_right _ _)

/-- **Finite-Volume Continuum Half-Dirichlet Connected Exponential Clustering:**
for `m ≥ mCluster0`, `0 ≤ lam ≤ 1`, any two test-function lists `l₁, l₂`, large separation
`t ≥ 2 * (R₁ + R₂) + 10`, and any box size `L ≥ ⌈t⌉₊ + R₁ + R₂ + 6`, the finite-volume continuum
Half-Dirichlet connected correlation on `dirSquare 0 (0, 0) (2 L)` decays as `C₀ * exp (-t)`
with `C₀` strictly independent of `(L, t, m, lam)`. -/
theorem dirHDSchwinger_connected_decay_box {m lam : ℝ} (hm : mCluster0 ≤ m)
    (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1) (l₁ l₂ : List TestFnR2) :
    let hm_pos : 0 < m := lt_of_lt_of_le mCluster0_pos hm
    let R₁ : ℕ := (l₁.map TestFnR2.suppRadius).foldr max 1
    let R₂ : ℕ := (l₂.map TestFnR2.suppRadius).foldr max 1
    ∃ C₀ : ℝ, 0 ≤ C₀ ∧
      ∀ (t : ℝ), (2 * ((R₁ + R₂ : ℕ) : ℝ) + 10) ≤ t →
      ∀ (L : ℕ) (hL_ge : ⌈t⌉₊ + R₁ + R₂ + 6 ≤ L),
        have h2L : (0 : ℝ) < 2 * (L : ℝ) := by
          have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
          linarith
        let l₂t := l₂.map (TestFnR2.translate (t, 0))
        let l_all := l₁ ++ l₂t
        |dirHDSchwinger m hm_pos lam hlam0 0 (0, 0) (2 * (L : ℝ)) h2L l_all.length (fun i => l_all.get i) -
          dirHDSchwinger m hm_pos lam hlam0 0 (0, 0) (2 * (L : ℝ)) h2L l₁.length (fun i => l₁.get i) *
            dirHDSchwinger m hm_pos lam hlam0 0 (0, 0) (2 * (L : ℝ)) h2L l₂t.length (fun i => l₂t.get i)| ≤
          C₀ * Real.exp (-t) := by
  intro hm_pos R₁ R₂
  let Mf : ℝ := (l₁.map TestFnR2.supNorm).foldr max 1
  let Mg : ℝ := (l₂.map TestFnR2.supNorm).foldr max 1
  have hMf1 : 1 ≤ Mf := list_one_le_foldr_supNorm l₁
  have hMg1 : 1 ≤ Mg := list_one_le_foldr_supNorm l₂
  let A₀ : Finset (ℤ × ℤ) :=
    Finset.Ico (0 : ℤ) (2 * (R₁ : ℤ) + 2) ×ˢ Finset.Ico (0 : ℤ) (2 * (R₁ : ℤ) + 2)
  let B₀ : Finset (ℤ × ℤ) :=
    Finset.Ico (0 : ℤ) (2 * (R₂ : ℤ) + 3) ×ˢ Finset.Ico (0 : ℤ) (2 * (R₂ : ℤ) + 2)
  let C₀ : ℝ := obsClusterDecayConst A₀.card (polyDiam A₀) l₁.length Mf *
    obsClusterDecayConst B₀.card (polyDiam B₀) l₂.length Mg * Real.exp ((R₁ : ℝ) + (R₂ : ℝ) + 4)
  refine ⟨C₀, mul_nonneg (mul_nonneg (obsClusterDecayConst_nonneg _ _ _ _)
    (obsClusterDecayConst_nonneg _ _ _ _)) (Real.exp_pos _).le, fun t ht L hL_ge => ?_⟩
  intro h2L l₂t l_all
  let a_L : ℝ × ℝ := ((L : ℝ) + 1 / 2, (L : ℝ) + 1 / 2)
  let L_T : ℝ := 4 * (L : ℝ) + 4
  have hLT : 0 < L_T := by dsimp only [L_T]; positivity
  let f₁ : Fin l₁.length → TestFnR2 := fun j => (l₁.get j).translate a_L
  let f₂ : Fin l₂t.length → TestFnR2 := fun j => (l₂t.get j).translate a_L
  let f₁₂ : Fin l_all.length → TestFnR2 := fun j => (l_all.get j).translate a_L
  have hshift_eq : ∀ (l : List TestFnR2),
      dirHDSchwinger m hm_pos lam hlam0 0 (0, 0) (2 * (L : ℝ)) h2L l.length (fun i => l.get i) =
        dirHDSchwinger m hm_pos lam hlam0 0 a_L (2 * (L : ℝ)) h2L l.length (fun i => (l.get i).translate a_L) := fun l => by
    have h := dirHDSchwinger_euclidAct m hm_pos lam hlam0 0 0 a_L (0, 0) (2 * (L : ℝ)) h2L l.length (fun i => l.get i)
    have ha : euclidIsom 0 a_L (0, 0) = a_L := by ext <;> simp [euclidIsom, rot2D]
    have htr : ∀ g : TestFnR2, g.euclidAct 0 a_L = g.translate a_L := fun g => by
      ext x; simp [TestFnR2.euclidAct, TestFnR2.translate, rot2D]
    simp only [add_zero, ha, htr] at h; exact h.symm
  rw [hshift_eq l_all, hshift_eq l₁, hshift_eq l₂t]
  let Nseq : ℕ → ℕ := fun r => (4 * L + 4) * (2 * r + 1)
  have hN4 : ∀ r, 4 ≤ Nseq r := fun r => by dsimp only [Nseq]; nlinarith
  have hNeven : ∀ r, Nseq r % 2 = 0 := fun r => by
    dsimp only [Nseq]; rw [show (4 * L + 4) * (2 * r + 1) = 2 * ((2 * L + 2) * (2 * r + 1)) by ring]; omega
  have hδ0 : Tendsto (fun r => latSpacing L_T (Nseq r)) atTop (nhds 0) := by
    have heq : (fun r => latSpacing L_T (Nseq r)) = fun r => ((2 * r + 1 : ℕ) : ℝ)⁻¹ :=
      funext fun r => oddSquare_latSpacing L r
    rw [heq]
    refine tendsto_inv_atTop_zero.comp ?_
    exact tendsto_natCast_atTop_atTop.comp (Filter.tendsto_atTop_mono (fun r => by omega : ∀ r, r ≤ 2 * r + 1) tendsto_id)
  have hlim₁ := tendsto_latHDSchwinger_rotSquare hLT hm_pos a_L h2L hlam0 (oddSquare_subset_quarter L)
    hN4 hNeven hδ0 l₁.length f₁
  have hlim₂ := tendsto_latHDSchwinger_rotSquare hLT hm_pos a_L h2L hlam0 (oddSquare_subset_quarter L)
    hN4 hNeven hδ0 l₂t.length f₂
  have hlim₁₂ := tendsto_latHDSchwinger_rotSquare hLT hm_pos a_L h2L hlam0 (oddSquare_subset_quarter L)
    hN4 hNeven hδ0 l_all.length f₁₂
  have hlim_abs := ((hlim₁₂.sub (hlim₁.mul hlim₂)).abs)
  refine le_of_tendsto hlim_abs ?_
  filter_upwards [Filter.eventually_ge_atTop (⌈m⌉₊)] with r hr
  dsimp only
  let M : ℕ := 2 * r + 1
  have hM : 1 ≤ M := by omega
  have hmδ : m * (M : ℝ)⁻¹ ≤ 1 := by
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    rw [mul_inv_le_iff₀ hMpos, one_mul]
    have h1 : m ≤ (⌈m⌉₊ : ℝ) := Nat.le_ceil m
    have h2 : (⌈m⌉₊ : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : ⌈m⌉₊ ≤ M)
    linarith
  let shift : ℤ × ℤ := ((r + 1 : ℤ), (r + 1 : ℤ))
  have hEq₁ := latHDSchwinger_eq_hdExpect L r hm_pos hlam0 l₁.length f₁
  have hEq₂ := latHDSchwinger_eq_hdExpect L r hm_pos hlam0 l₂t.length f₂
  have hEq₁₂ := latHDSchwinger_eq_hdExpect L r hm_pos hlam0 l_all.length f₁₂
  dsimp only at hEq₁ hEq₂ hEq₁₂
  rw [hEq₁, hEq₂, hEq₁₂]
  let fsLat : Fin l₁.length → ↥(unionUnitSquares M (clusterBox L)) → ℝ :=
    fun j x => (f₁ j).toFun (latticeScale (M : ℝ)⁻¹ (x.1 + shift))
  let gsLat : Fin l₂t.length → ↥(unionUnitSquares M (clusterBox L)) → ℝ :=
    fun j x => (f₂ j).toFun (latticeScale (M : ℝ)⁻¹ (x.1 + shift))
  have hprod_eq : smearedProd M (clusterBox L) (fun j x => (f₁₂ j).toFun (latticeScale (M : ℝ)⁻¹ (x.1 + shift))) =
      fun φ => smearedProd M (clusterBox L) fsLat φ * smearedProd M (clusterBox L) gsLat φ := by
    funext φ; unfold smearedProd
    have hlen : l_all.length = l₁.length + l₂t.length := List.length_append
    rw [Fintype.prod_equiv (finCongr hlen) _ (fun k : Fin (l₁.length + l₂t.length) =>
        smearedField M (clusterBox L)
          (fun x => (f₁₂ ((finCongr hlen).symm k)).toFun (latticeScale (M : ℝ)⁻¹ (x.1 + shift))) φ)
        (fun i => by simp),
      Fin.prod_univ_add]
    congr 1
    · refine Finset.prod_congr rfl fun j _ => ?_
      congr 1; funext x; dsimp only [f₁₂, f₁, fsLat, l_all]
      congr 1; congr 1
      change (l₁ ++ l₂t)[j.1] = l₁[j.1]
      exact List.getElem_append_left j.isLt
    · refine Finset.prod_congr rfl fun j _ => ?_
      congr 1; funext x; dsimp only [f₁₂, f₂, gsLat, l_all]
      congr 1; congr 1
      change (l₁ ++ l₂t)[l₁.length + j.1] = l₂t[j.1]
      simp [List.getElem_append_right (Nat.le_add_right l₁.length j.1)]
  rw [hprod_eq]
  let k_t : ℤ := ⌊t⌋
  have hkt_le : (k_t : ℝ) ≤ t := Int.floor_le t
  have hkt_gt : t < (k_t : ℝ) + 1 := Int.lt_floor_add_one t
  have hkt_ceil : k_t ≤ (⌈t⌉₊ : ℤ) := by
    have : (k_t : ℝ) ≤ (⌈t⌉₊ : ℝ) := hkt_le.trans (Nat.le_ceil t)
    exact_mod_cast this
  have hkt_lb : 2 * ((R₁ : ℤ) + (R₂ : ℤ)) + 10 ≤ k_t := by
    have h : ((2 * ((R₁ : ℤ) + (R₂ : ℤ)) + 10 : ℤ) : ℝ) ≤ t := by
      push_cast at ht ⊢; linarith
    exact Int.le_floor.mpr h
  let vA : ℤ × ℤ := ((L : ℤ) - (R₁ : ℤ) - 1, (L : ℤ) - (R₁ : ℤ) - 1)
  let vB : ℤ × ℤ := ((L : ℤ) + k_t - (R₂ : ℤ) - 1, (L : ℤ) - (R₂ : ℤ) - 1)
  let A : Finset (ℤ × ℤ) := A₀.image (· + vA)
  let B : Finset (ℤ × ℤ) := B₀.image (· + vB)
  have hA_card : A.card = A₀.card := Finset.card_image_of_injective A₀ (fun _ _ h => add_right_cancel h)
  have hB_card : B.card = B₀.card := Finset.card_image_of_injective B₀ (fun _ _ h => add_right_cancel h)
  have hA_diam : polyDiam A = polyDiam A₀ := polyDiam_translate A₀ vA
  have hB_diam : polyDiam B = polyDiam B₀ := polyDiam_translate B₀ vB
  have hA_sub : A ⊆ clusterBox L := fun Δ hΔ => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hΔ
    simp only [A₀, clusterBox, Finset.mem_product, Finset.mem_Ico] at hu ⊢
    exact ⟨⟨by dsimp [vA]; omega, by dsimp [vA]; omega⟩, ⟨by dsimp [vA]; omega, by dsimp [vA]; omega⟩⟩
  have hB_sub : B ⊆ clusterBox L := fun Δ hΔ => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hΔ
    simp only [B₀, clusterBox, Finset.mem_product, Finset.mem_Ico] at hu ⊢
    exact ⟨⟨by dsimp [vB]; omega, by dsimp [vB]; omega⟩, ⟨by dsimp [vB]; omega, by dsimp [vB]; omega⟩⟩
  have hA_ne : A.Nonempty := ⟨(0, 0) + vA, Finset.mem_image_of_mem _ (by simp [A₀]; omega)⟩
  have hB_ne : B.Nonempty := ⟨(0, 0) + vB, Finset.mem_image_of_mem _ (by simp [B₀]; omega)⟩
  have hAB : Disjoint A B := Finset.disjoint_left.mpr fun Δ hΔA hΔB => by
    obtain ⟨u, hu, h1⟩ := Finset.mem_image.mp hΔA
    obtain ⟨v, hv, h2⟩ := Finset.mem_image.mp hΔB
    simp only [A₀, B₀, Finset.mem_product, Finset.mem_Ico] at hu hv
    have hx := congrArg Prod.fst (h1.trans h2.symm)
    dsimp [vA, vB] at hx; omega
  have hscale_bd : ∀ (x : ℤ × ℤ),
      ((sqOf M x).1 : ℝ) + 1 / 2 ≤ ((M : ℝ)⁻¹ * ((x.1 + (r + 1 : ℤ) : ℤ) : ℝ)) ∧
      ((M : ℝ)⁻¹ * ((x.1 + (r + 1 : ℤ) : ℤ) : ℝ)) < ((sqOf M x).1 : ℝ) + 2 ∧
      ((sqOf M x).2 : ℝ) + 1 / 2 ≤ ((M : ℝ)⁻¹ * ((x.2 + (r + 1 : ℤ) : ℤ) : ℝ)) ∧
      ((M : ℝ)⁻¹ * ((x.2 + (r + 1 : ℤ) : ℤ) : ℝ)) < ((sqOf M x).2 : ℝ) + 2 := fun x => by
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have h1d : ∀ z : ℤ,
        ((z / (M : ℤ) : ℤ) : ℝ) + 1 / 2 ≤ (M : ℝ)⁻¹ * ((z + (r + 1 : ℤ) : ℤ) : ℝ) ∧
        (M : ℝ)⁻¹ * ((z + (r + 1 : ℤ) : ℤ) : ℝ) < ((z / (M : ℤ) : ℤ) : ℝ) + 2 := fun z => by
      have hm := Int.mul_ediv_add_emod z (M : ℤ)
      have hr0 := Int.emod_nonneg z (by omega : (M : ℤ) ≠ 0)
      have hrM := Int.emod_lt_of_pos z (by omega : (0 : ℤ) < M)
      have hcast : (z : ℝ) = (M : ℝ) * ((z / (M : ℤ) : ℤ) : ℝ) + ((z % (M : ℤ) : ℤ) : ℝ) := by
        exact_mod_cast hm.symm
      have hM_eq : (M : ℝ) = 2 * (r : ℝ) + 1 := by exact_mod_cast (rfl : M = 2 * r + 1)
      have hr0r : (0 : ℝ) ≤ ((z % (M : ℤ) : ℤ) : ℝ) := by exact_mod_cast hr0
      have hrMr : ((z % (M : ℤ) : ℤ) : ℝ) < (M : ℝ) := by exact_mod_cast hrM
      constructor
      · rw [le_inv_mul_iff₀ hMpos]; push_cast; linarith
      · rw [inv_mul_lt_iff₀ hMpos]; push_cast; linarith
    exact ⟨(h1d x.1).1, (h1d x.1).2, (h1d x.2).1, (h1d x.2).2⟩
  have hfs_supp : ∀ j x, sqOf M x.1 ∉ A → fsLat j x = 0 := fun j x hx => by
    dsimp only [fsLat, f₁, TestFnR2.translate_toFun]
    have hsupp := (l₁.get j).supportedIn_of_le (list_suppRadius_le l₁ (List.get_mem l₁ j))
    apply hsupp
    by_contra hnot; apply hx
    simp only [not_or, not_lt, not_le] at hnot
    rcases hnot with ⟨h1, h2, h3, h4⟩
    obtain ⟨sx1, sx2, sy1, sy2⟩ := hscale_bd x.1
    simp only [latticeScale, shift, Prod.fst_add, Prod.snd_add, a_L] at h1 h2 h3 h4
    have hq1_lo : (L : ℤ) - (R₁ : ℤ) - 1 ≤ (sqOf M x.1).1 := by
      have : (((L : ℤ) - (R₁ : ℤ) - 2 : ℤ) : ℝ) < ((sqOf M x.1).1 : ℝ) := by push_cast; linarith
      have := Int.cast_lt.mp this; omega
    have hq1_hi : (sqOf M x.1).1 < (L : ℤ) + (R₁ : ℤ) + 1 := by
      have : ((sqOf M x.1).1 : ℝ) < (((L : ℤ) + (R₁ : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact Int.cast_lt.mp this
    have hq2_lo : (L : ℤ) - (R₁ : ℤ) - 1 ≤ (sqOf M x.1).2 := by
      have : (((L : ℤ) - (R₁ : ℤ) - 2 : ℤ) : ℝ) < ((sqOf M x.1).2 : ℝ) := by push_cast; linarith
      have := Int.cast_lt.mp this; omega
    have hq2_hi : (sqOf M x.1).2 < (L : ℤ) + (R₁ : ℤ) + 1 := by
      have : ((sqOf M x.1).2 : ℝ) < (((L : ℤ) + (R₁ : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact Int.cast_lt.mp this
    refine Finset.mem_image.mpr ⟨((sqOf M x.1).1 - vA.1, (sqOf M x.1).2 - vA.2), ?_, by ext <;> simp⟩
    simp only [A₀, Finset.mem_product, Finset.mem_Ico, vA]; omega
  have hget2 : ∀ j : Fin l₂t.length,
      l₂t.get j = (l₂.get ⟨j.1, by simpa [l₂t] using j.2⟩).translate (t, 0) := fun j => by
    change (l₂.map (TestFnR2.translate (t, 0)))[j.1] = (l₂[j.1]'(by simpa [l₂t] using j.2)).translate (t, 0)
    exact List.getElem_map _
  have hgs_supp : ∀ j x, sqOf M x.1 ∉ B → gsLat j x = 0 := fun j x hx => by
    dsimp only [gsLat, f₂]
    rw [hget2 j]
    simp only [TestFnR2.translate_toFun]
    have hsupp := (l₂.get ⟨j.1, by simpa [l₂t] using j.2⟩).supportedIn_of_le (list_suppRadius_le l₂ (List.get_mem l₂ _))
    apply hsupp
    by_contra hnot; apply hx
    simp only [not_or, not_lt, not_le] at hnot
    rcases hnot with ⟨h1, h2, h3, h4⟩
    obtain ⟨sx1, sx2, sy1, sy2⟩ := hscale_bd x.1
    simp only [latticeScale, shift, Prod.fst_add, Prod.snd_add, a_L, sub_zero] at h1 h2 h3 h4
    have hq1_lo : (L : ℤ) + k_t - (R₂ : ℤ) - 1 ≤ (sqOf M x.1).1 := by
      have : (((L : ℤ) + k_t - (R₂ : ℤ) - 2 : ℤ) : ℝ) < ((sqOf M x.1).1 : ℝ) := by push_cast; linarith
      have := Int.cast_lt.mp this; omega
    have hq1_hi : (sqOf M x.1).1 < (L : ℤ) + k_t + (R₂ : ℤ) + 2 := by
      have : ((sqOf M x.1).1 : ℝ) < (((L : ℤ) + k_t + (R₂ : ℤ) + 2 : ℤ) : ℝ) := by push_cast; linarith
      exact Int.cast_lt.mp this
    have hq2_lo : (L : ℤ) - (R₂ : ℤ) - 1 ≤ (sqOf M x.1).2 := by
      have : (((L : ℤ) - (R₂ : ℤ) - 2 : ℤ) : ℝ) < ((sqOf M x.1).2 : ℝ) := by push_cast; linarith
      have := Int.cast_lt.mp this; omega
    have hq2_hi : (sqOf M x.1).2 < (L : ℤ) + (R₂ : ℤ) + 1 := by
      have : ((sqOf M x.1).2 : ℝ) < (((L : ℤ) + (R₂ : ℤ) + 1 : ℤ) : ℝ) := by push_cast; linarith
      exact Int.cast_lt.mp this
    refine Finset.mem_image.mpr ⟨((sqOf M x.1).1 - vB.1, (sqOf M x.1).2 - vB.2), ?_, by ext <;> simp⟩
    simp only [B₀, Finset.mem_product, Finset.mem_Ico, vB]; omega
  have hfs_bd : ∀ j x, |fsLat j x| ≤ Mf := fun j x =>
    ((l₁.get j).abs_le_supNorm _).trans (list_supNorm_le l₁ (List.get_mem l₁ j))
  have hgs_bd : ∀ j x, |gsLat j x| ≤ Mg := fun j x => by
    dsimp only [gsLat, f₂]
    rw [hget2 j]
    exact ((l₂.get ⟨j.1, by simpa [l₂t] using j.2⟩).abs_le_supNorm _).trans (list_supNorm_le l₂ (List.get_mem l₂ _))
  have hdec := hdExpect_connected_smearedProd_decay hM hm hmδ (clusterBox L) hlam0 hlam1
    hA_sub hB_sub hA_ne hB_ne hAB fsLat hfs_supp hMf1 hfs_bd gsLat hgs_supp hMg1 hgs_bd
  dsimp only at hdec
  have hC2 : obsClusterDecayConst B₀.card (polyDiam B₀) l₂t.length Mg =
      obsClusterDecayConst B₀.card (polyDiam B₀) l₂.length Mg :=
    congrArg (fun k => obsClusterDecayConst B₀.card (polyDiam B₀) k Mg) (List.length_map _)
  rw [hA_card, hB_card, hA_diam, hB_diam, hC2] at hdec
  refine hdec.trans ?_
  obtain ⟨Δ₁, hΔ₁, Δ₂, hΔ₂, hmin⟩ := exists_mem_gridDistBlock_eq hA_ne hB_ne
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hΔ₁
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hΔ₂
  simp only [A₀, B₀, Finset.mem_product, Finset.mem_Ico] at hu hv
  have hgd_ge : t - ((R₁ : ℝ) + (R₂ : ℝ) + 4) ≤ (gridDistBlock A B : ℝ) := by
    have hnat : ((k_t - (R₁ : ℤ) - (R₂ : ℤ) - 3 : ℤ)) ≤ (gridDist (u + vA) (v + vB) : ℤ) := by
      unfold gridDist; dsimp [vA, vB]; omega
    have hreal : ((k_t - (R₁ : ℤ) - (R₂ : ℤ) - 3 : ℤ) : ℝ) ≤ (gridDistBlock A B : ℝ) := by
      rw [hmin]; exact_mod_cast hnat
    push_cast at hreal; linarith
  have hexp : Real.exp (-(gridDistBlock A B : ℝ)) ≤
      Real.exp ((R₁ : ℝ) + (R₂ : ℝ) + 4) * Real.exp (-t) := by
    rw [← Real.exp_add]; exact Real.exp_le_exp.mpr (by linarith)
  dsimp only [C₀]
  have hstep := mul_le_mul_of_nonneg_left hexp
    (mul_nonneg (obsClusterDecayConst_nonneg A₀.card (polyDiam A₀) l₁.length Mf)
      (obsClusterDecayConst_nonneg B₀.card (polyDiam B₀) l₂.length Mg))
  exact hstep.trans (le_of_eq (by ring))

end

end SymmetryPhysics.QFT2D.Phi42D
