/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.FullTorus.SineGordonCauchyBound

/-!
# Midpoint Riemann-Sum Convergence on `quarterSquare`

Proves convergence of `L × L` midpoint Riemann sums on `quarterSquare = [-1/8, 1/8]²`
(`tendsto_quarterSquare_riemannSum`) and on `quarterSquare ×ˢ quarterSquare`
(`tendsto_quarterSquare_sq_riemannSum`) for arbitrary continuous integrands via
step-function dominated convergence.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.FullTorus

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Schwinger2D SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-- Midpoint of the `k`-th subinterval in the uniform `L`-subdivision of `[-1/8, 1/8]`. -/
def mid1D (L : ℕ) (k : Fin L) : ℝ :=
  -1 / 8 + ((k : ℝ) + 1 / 2) / (4 * (L : ℝ))

/-- `L × L` midpoint grid on `quarterSquare = [-1/8, 1/8]²`. -/
def gridPt (L : ℕ) (p : Fin L × Fin L) : ℝ × ℝ :=
  (mid1D L p.1, mid1D L p.2)

/-- Area weight `1 / (16 L²)` of each cell in the `L × L` subdivision of `quarterSquare`. -/
def gridWt (L : ℕ) : ℝ :=
  1 / (16 * ((L : ℝ) ^ 2))

/-- Half-open `k`-th 1D cell `[-1/8 + k/(4L), -1/8 + (k+1)/(4L))` in `[-1/8, 1/8]`. -/
def cell1D (L : ℕ) (k : Fin L) : Set ℝ :=
  Set.Ico (-1 / 8 + (k : ℝ) / (4 * (L : ℝ))) (-1 / 8 + ((k : ℝ) + 1) / (4 * (L : ℝ)))

/-- Cell index map on `[-1/8, 1/8]` into `Fin (L + 1)`. -/
def cellIdx (L : ℕ) (t : ℝ) : Fin (L + 1) :=
  ⟨min L (Nat.floor (4 * ((L + 1 : ℕ) : ℝ) * (t + 1 / 8))), Nat.lt_succ_of_le (min_le_left _ _)⟩

lemma mid1D_mem_Icc {L : ℕ} (k : Fin L) : mid1D L k ∈ Set.Icc (-1 / 8 : ℝ) (1 / 8) := by
  have hL : 0 < (L : ℝ) := Nat.cast_pos.mpr (Fin.pos k)
  have hk_lt : (k : ℝ) + 1 ≤ (L : ℝ) := by exact_mod_cast k.isLt
  have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
  constructor
  · unfold mid1D; have : 0 ≤ ((k : ℝ) + 1 / 2) / (4 * (L : ℝ)) := by positivity
    linarith
  · unfold mid1D
    have h1 : ((k : ℝ) + 1 / 2) / (4 * (L : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith

lemma gridPt_mem_quarterSquare {L : ℕ} (p : Fin L × Fin L) : gridPt L p ∈ quarterSquare :=
  ⟨mid1D_mem_Icc p.1, mid1D_mem_Icc p.2⟩

lemma gridWt_nonneg (L : ℕ) : 0 ≤ gridWt L := by unfold gridWt; positivity

private lemma cell1D_volume {L : ℕ} (k : Fin (L + 1)) :
    volume (cell1D (L + 1) k) = ENNReal.ofReal (1 / (4 * ((L + 1 : ℕ) : ℝ))) := by
  unfold cell1D; rw [Real.volume_Ico]; congr 1; field_simp; ring

private lemma cell1D_disjoint {L : ℕ} {i j : Fin (L + 1)} (hij : i ≠ j) :
    Disjoint (cell1D (L + 1) i) (cell1D (L + 1) j) := by
  have hL : (0 : ℝ) < 4 * ((L + 1 : ℕ) : ℝ) := by positivity
  refine Set.disjoint_left.mpr fun t hi hj => ?_
  unfold cell1D at hi hj
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
  · have h1 : ((i : ℝ) + 1) ≤ (j : ℝ) := by exact_mod_cast hlt
    have h2 : ((i : ℝ) + 1) / (4 * ((L + 1 : ℕ) : ℝ)) ≤ (j : ℝ) / (4 * ((L + 1 : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_right h1 hL.le
    linarith [hi.2, hj.1]
  · have h1 : ((j : ℝ) + 1) ≤ (i : ℝ) := by exact_mod_cast hgt
    have h2 : ((j : ℝ) + 1) / (4 * ((L + 1 : ℕ) : ℝ)) ≤ (i : ℝ) / (4 * ((L + 1 : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_right h1 hL.le
    linarith [hj.2, hi.1]

private lemma cell1D_iUnion (L : ℕ) :
    (⋃ k : Fin (L + 1), cell1D (L + 1) k) = Set.Ico (-1 / 8 : ℝ) (1 / 8) := by
  have hL : (0 : ℝ) < 4 * ((L + 1 : ℕ) : ℝ) := by positivity
  ext t; simp only [Set.mem_iUnion, cell1D, Set.mem_Ico]
  constructor
  · rintro ⟨k, h1, h2⟩
    have hk_nn : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg _
    have hk_le : ((k : ℝ) + 1) ≤ ((L + 1 : ℕ) : ℝ) := by exact_mod_cast k.isLt
    have ha : 0 ≤ (k : ℝ) / (4 * ((L + 1 : ℕ) : ℝ)) := by positivity
    have hb : ((k : ℝ) + 1) / (4 * ((L + 1 : ℕ) : ℝ)) ≤ 1 / 4 := by
      rw [div_le_div_iff₀ hL (by norm_num)]; linarith
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    let u : ℝ := 4 * ((L + 1 : ℕ) : ℝ) * (t + 1 / 8)
    have hu_nn : 0 ≤ u := by dsimp [u]; nlinarith
    have hu_lt : u < ((L + 1 : ℕ) : ℝ) := by dsimp [u]; nlinarith
    have hfl_lt : Nat.floor u < L + 1 := (Nat.floor_lt hu_nn).mpr hu_lt
    refine ⟨⟨Nat.floor u, hfl_lt⟩, ?_, ?_⟩
    · have hfl_le : (Nat.floor u : ℝ) ≤ u := Nat.floor_le hu_nn
      have hdiv : (Nat.floor u : ℝ) / (4 * ((L + 1 : ℕ) : ℝ)) ≤ t + 1 / 8 := by
        rw [div_le_iff₀ hL]; dsimp [u] at hfl_le; linarith
      linarith
    · have hlt_fl : u < (Nat.floor u : ℝ) + 1 := Nat.lt_floor_add_one u
      have hdiv : t + 1 / 8 < ((Nat.floor u : ℝ) + 1) / (4 * ((L + 1 : ℕ) : ℝ)) := by
        rw [lt_div_iff₀ hL]; dsimp [u] at hlt_fl; linarith
      linarith

private lemma cellIdx_eq_of_mem_cell1D {L : ℕ} {k : Fin (L + 1)} {t : ℝ} (ht : t ∈ cell1D (L + 1) k) :
    cellIdx L t = k := by
  have hL : (0 : ℝ) < 4 * ((L + 1 : ℕ) : ℝ) := by positivity
  unfold cell1D at ht
  let u : ℝ := 4 * ((L + 1 : ℕ) : ℝ) * (t + 1 / 8)
  have hu1 : (k : ℝ) ≤ u := by
    have h1 : (k : ℝ) / (4 * ((L + 1 : ℕ) : ℝ)) ≤ t + 1 / 8 := by linarith [ht.1]
    rw [div_le_iff₀ hL] at h1; dsimp [u]; linarith
  have hu2 : u < (k : ℝ) + 1 := by
    have h2 : t + 1 / 8 < ((k : ℝ) + 1) / (4 * ((L + 1 : ℕ) : ℝ)) := by linarith [ht.2]
    rw [lt_div_iff₀ hL] at h2; dsimp [u]; linarith
  have hfl : Nat.floor u = k.val := Nat.floor_eq_iff (by linarith [Nat.cast_nonneg (α := ℝ) k.val]) |>.mpr ⟨hu1, hu2⟩
  dsimp only [u] at hfl
  ext; simp only [cellIdx, hfl, min_eq_right (Nat.le_of_lt_succ k.isLt)]

private lemma abs_mid1D_cellIdx_sub_le {L : ℕ} {t : ℝ} (ht : t ∈ Set.Icc (-1 / 8 : ℝ) (1 / 8)) :
    |mid1D (L + 1) (cellIdx L t) - t| ≤ 1 / (4 * ((L + 1 : ℕ) : ℝ)) := by
  have hL : (0 : ℝ) < 4 * ((L + 1 : ℕ) : ℝ) := by positivity
  by_cases htop : t < 1 / 8
  · have hmem : t ∈ Set.Ico (-1 / 8 : ℝ) (1 / 8) := ⟨ht.1, htop⟩
    rw [← cell1D_iUnion L, Set.mem_iUnion] at hmem
    obtain ⟨k, hk⟩ := hmem
    rw [cellIdx_eq_of_mem_cell1D hk]
    unfold cell1D at hk; unfold mid1D; rw [abs_le]
    have hhalf : (1 / 2 : ℝ) / (4 * ((L + 1 : ℕ) : ℝ)) ≤ 1 / (4 * ((L + 1 : ℕ) : ℝ)) :=
      div_le_div_of_nonneg_right (by norm_num) hL.le
    have hid1 : ((k : ℝ) + 1 / 2) / (4 * ((L + 1 : ℕ) : ℝ)) =
        (k : ℝ) / (4 * ((L + 1 : ℕ) : ℝ)) + (1 / 2) / (4 * ((L + 1 : ℕ) : ℝ)) := by ring
    have hid2 : ((k : ℝ) + 1) / (4 * ((L + 1 : ℕ) : ℝ)) =
        ((k : ℝ) + 1 / 2) / (4 * ((L + 1 : ℕ) : ℝ)) + (1 / 2) / (4 * ((L + 1 : ℕ) : ℝ)) := by ring
    constructor <;> linarith [hk.1, hk.2]
  · have ht_eq : t = 1 / 8 := le_antisymm ht.2 (not_lt.mp htop)
    subst ht_eq
    have hu : 4 * ((L + 1 : ℕ) : ℝ) * (1 / 8 + 1 / 8) = ((L + 1 : ℕ) : ℝ) := by ring
    have hidx : (cellIdx L (1 / 8)).val = L := by
      simp only [cellIdx, hu, Nat.floor_natCast, min_eq_left (Nat.le_succ L)]
    unfold mid1D; rw [hidx]
    have hdiff : -1 / 8 + ((L : ℝ) + 1 / 2) / (4 * ((L + 1 : ℕ) : ℝ)) - 1 / 8 =
        -(1 / 2) / (4 * ((L + 1 : ℕ) : ℝ)) := by push_cast; field_simp; ring
    rw [hdiff, abs_div, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_of_pos hL]
    exact div_le_div_of_nonneg_right (by norm_num) hL.le

private lemma tendsto_mid1D_cellIdx {t : ℝ} (ht : t ∈ Set.Icc (-1 / 8 : ℝ) (1 / 8)) :
    Tendsto (fun L : ℕ => mid1D (L + 1) (cellIdx L t)) atTop (𝓝 t) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (4 * ε))
  refine ⟨N, fun L hL => ?_⟩
  rw [Real.dist_eq]
  refine (abs_mid1D_cellIdx_sub_le ht).trans_lt ?_
  have hL' : (N : ℝ) < ((L + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_succ_of_le hL
  have h4 : 1 / (4 * ε) < ((L + 1 : ℕ) : ℝ) := hN.trans hL'
  rw [div_lt_iff₀ (by positivity)] at h4 ⊢; linarith

private lemma tendsto_gridPt_cellIdx {x : ℝ × ℝ} (hx : x ∈ quarterSquare) :
    Tendsto (fun L : ℕ => gridPt (L + 1) (cellIdx L x.1, cellIdx L x.2)) atTop (𝓝 x) :=
  (tendsto_mid1D_cellIdx hx.1).prodMk_nhds (tendsto_mid1D_cellIdx hx.2)

lemma ae_eq_set_prod_of_subset {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {ν : Measure β} [SigmaFinite μ] [SigmaFinite ν]
    {s₁ t₁ : Set α} {s₂ t₂ : Set β} (hsub1 : t₁ ⊆ s₁) (hsub2 : t₂ ⊆ s₂)
    (h1 : μ (s₁ \ t₁) = 0) (h2 : ν (s₂ \ t₂) = 0) :
    (s₁ ×ˢ s₂ : Set (α × β)) =ᵐ[μ.prod ν] t₁ ×ˢ t₂ := by
  rw [ae_eq_set]
  have hdiff1 : (s₁ ×ˢ s₂) \ (t₁ ×ˢ t₂) ⊆ ((s₁ \ t₁) ×ˢ Set.univ) ∪ (Set.univ ×ˢ (s₂ \ t₂)) := by
    intro ⟨a, b⟩ ⟨⟨ha, hb⟩, hnot⟩
    by_cases ha' : a ∈ t₁
    · exact Or.inr ⟨trivial, hb, fun hb' => hnot ⟨ha', hb'⟩⟩
    · exact Or.inl ⟨⟨ha, ha'⟩, trivial⟩
  have hdiff2 : (t₁ ×ˢ t₂) \ (s₁ ×ˢ s₂) = ∅ := Set.sdiff_eq_empty.mpr (Set.prod_mono hsub1 hsub2)
  refine ⟨measure_mono_null hdiff1 ?_, by rw [hdiff2, measure_empty]⟩
  rw [measure_union_null_iff, Measure.prod_prod, Measure.prod_prod, h1, h2]
  simp

lemma ae_Icc_sq_Ico (a b : ℝ) :
    (Set.Icc a b ×ˢ Set.Icc a b : Set (ℝ × ℝ)) =ᵐ[volume] Set.Ico a b ×ˢ Set.Ico a b := by
  have hdiff : volume (Set.Icc a b \ Set.Ico a b) = 0 :=
    measure_mono_null (fun x ⟨⟨h1, h2⟩, hnot⟩ => le_antisymm h2 (not_lt.mp fun hlt => hnot ⟨h1, hlt⟩))
      Real.volume_singleton
  rw [Measure.volume_eq_prod]
  exact ae_eq_set_prod_of_subset Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self hdiff hdiff

private lemma measurable_gridPt_cellIdx (L : ℕ) :
    Measurable (fun x : ℝ × ℝ => gridPt (L + 1) (cellIdx L x.1, cellIdx L x.2)) := by
  have hidx : Measurable (cellIdx L) :=
    (measurable_from_top (f := fun n : ℕ =>
      (⟨min L n, Nat.lt_succ_of_le (min_le_left L n)⟩ : Fin (L + 1)))).comp
      (Nat.measurable_floor.comp (measurable_const.mul (measurable_id.add measurable_const)))
  exact ((measurable_from_top (f := mid1D (L + 1))).comp (hidx.comp measurable_fst)).prodMk
    ((measurable_from_top (f := mid1D (L + 1))).comp (hidx.comp measurable_snd))

/-- Midpoint Riemann-sum convergence for any continuous function on `quarterSquare`. -/
theorem tendsto_quarterSquare_riemannSum {f : ℝ × ℝ → ℝ} (hf : Continuous f) :
    Tendsto (fun L : ℕ =>
      ∑ p : Fin (L + 1) × Fin (L + 1), gridWt (L + 1) * f (gridPt (L + 1) p))
      atTop (𝓝 (∫ x in quarterSquare, f x)) := by
  let g : ℕ → ℝ × ℝ → ℝ := fun L x => f (gridPt (L + 1) (cellIdx L x.1, cellIdx L x.2))
  have hsum_eq : ∀ L : ℕ, ∫ x in quarterSquare, g L x =
      ∑ p : Fin (L + 1) × Fin (L + 1), gridWt (L + 1) * f (gridPt (L + 1) p) := fun L => by
    unfold quarterSquare
    rw [setIntegral_congr_set (ae_Icc_sq_Ico (-1 / 8) (1 / 8))]
    have hpart : (Set.Ico (-1 / 8 : ℝ) (1 / 8) ×ˢ Set.Ico (-1 / 8 : ℝ) (1 / 8) : Set (ℝ × ℝ)) =
        ⋃ p ∈ (Finset.univ : Finset (Fin (L + 1) × Fin (L + 1))),
          cell1D (L + 1) p.1 ×ˢ cell1D (L + 1) p.2 := by
      ext ⟨x, y⟩; simp only [Set.mem_prod, ← cell1D_iUnion L, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and]
      exact ⟨fun ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ => ⟨(i, j), hi, hj⟩, fun ⟨⟨i, j⟩, hi, hj⟩ => ⟨⟨i, hi⟩, ⟨j, hj⟩⟩⟩
    rw [hpart, MeasureTheory.integral_biUnion_finset]
    · refine Finset.sum_congr rfl fun p _ => ?_
      have hms : MeasurableSet (cell1D (L + 1) p.1 ×ˢ cell1D (L + 1) p.2) := measurableSet_Ico.prod measurableSet_Ico
      have hcongr : Set.EqOn (g L) (fun _ => f (gridPt (L + 1) p)) (cell1D (L + 1) p.1 ×ˢ cell1D (L + 1) p.2) := by
        intro x ⟨h1, h2⟩; dsimp [g]; rw [cellIdx_eq_of_mem_cell1D h1, cellIdx_eq_of_mem_cell1D h2]
      rw [setIntegral_congr_fun hms hcongr,
        setIntegral_const, smul_eq_mul, Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod,
        cell1D_volume p.1, cell1D_volume p.2, ← ENNReal.ofReal_mul (by positivity),
        ENNReal.toReal_ofReal (by positivity)]
      congr 1; unfold gridWt; ring
    · intro p _; exact measurableSet_Ico.prod measurableSet_Ico
    · intro p _ q _ hpq
      refine Set.disjoint_left.mpr fun x ⟨h1, h2⟩ ⟨h3, h4⟩ => ?_
      by_cases hfst : p.1 = q.1
      · exact Set.disjoint_left.mp (cell1D_disjoint (fun h => hpq (Prod.ext hfst h))) h2 h4
      · exact Set.disjoint_left.mp (cell1D_disjoint hfst) h1 h3
    · intro p _
      have hmeas : MeasurableSet (cell1D (L + 1) p.1 ×ˢ cell1D (L + 1) p.2) := measurableSet_Ico.prod measurableSet_Ico
      have hcongr : Set.EqOn (g L) (fun _ => f (gridPt (L + 1) p)) (cell1D (L + 1) p.1 ×ˢ cell1D (L + 1) p.2) := by
        intro x ⟨h1, h2⟩; dsimp [g]; rw [cellIdx_eq_of_mem_cell1D h1, cellIdx_eq_of_mem_cell1D h2]
      refine (integrableOn_const (by
        rw [Measure.volume_eq_prod, Measure.prod_prod, cell1D_volume, cell1D_volume]
        exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne)).congr_fun
        (fun x hx => (hcongr hx).symm) hmeas
  simp_rw [← hsum_eq]
  have hcomp_Q : IsCompact quarterSquare := isCompact_Icc.prod isCompact_Icc
  obtain ⟨M_f, hM_f⟩ := hcomp_Q.exists_bound_of_continuousOn hf.continuousOn
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => M_f)
    (fun L => (hf.measurable.comp (measurable_gridPt_cellIdx L)).aestronglyMeasurable)
    (integrableOn_const hcomp_Q.measure_lt_top.ne)
    (fun L => ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc) fun _ _ =>
      hM_f _ (gridPt_mem_quarterSquare _))
    (ae_restrict_of_forall_mem (measurableSet_Icc.prod measurableSet_Icc) fun x hx =>
      (hf.tendsto x).comp (tendsto_gridPt_cellIdx hx))

/-- Double midpoint Riemann-sum convergence for any continuous kernel on `quarterSquare ×ˢ quarterSquare`. -/
theorem tendsto_quarterSquare_sq_riemannSum {K : (ℝ × ℝ) × (ℝ × ℝ) → ℝ} (hK : Continuous K) :
    Tendsto (fun L : ℕ =>
      ∑ a : Fin (L + 1) × Fin (L + 1), ∑ b : Fin (L + 1) × Fin (L + 1),
        gridWt (L + 1) * gridWt (L + 1) * K (gridPt (L + 1) a, gridPt (L + 1) b))
      atTop (𝓝 (∫ p in quarterSquare ×ˢ quarterSquare, K p)) := by
  let g : ℕ → (ℝ × ℝ) × (ℝ × ℝ) → ℝ := fun L p =>
    K (gridPt (L + 1) (cellIdx L p.1.1, cellIdx L p.1.2), gridPt (L + 1) (cellIdx L p.2.1, cellIdx L p.2.2))
  let cell2D (L : ℕ) (a : Fin (L + 1) × Fin (L + 1)) : Set (ℝ × ℝ) := cell1D (L + 1) a.1 ×ˢ cell1D (L + 1) a.2
  have hae2 : (quarterSquare ×ˢ quarterSquare : Set ((ℝ × ℝ) × (ℝ × ℝ))) =ᵐ[volume]
      (Set.Ico (-1 / 8 : ℝ) (1 / 8) ×ˢ Set.Ico (-1 / 8 : ℝ) (1 / 8)) ×ˢ
        (Set.Ico (-1 / 8 : ℝ) (1 / 8) ×ˢ Set.Ico (-1 / 8 : ℝ) (1 / 8)) := by
    have h1 := ae_Icc_sq_Ico (-1 / 8 : ℝ) (1 / 8)
    rw [ae_eq_set] at h1; unfold quarterSquare; rw [Measure.volume_eq_prod]
    exact ae_eq_set_prod_of_subset (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self)
      (Set.prod_mono Set.Ico_subset_Icc_self Set.Ico_subset_Icc_self) h1.1 h1.1
  have hsum_eq : ∀ L : ℕ, ∫ p in quarterSquare ×ˢ quarterSquare, g L p =
      ∑ a : Fin (L + 1) × Fin (L + 1), ∑ b : Fin (L + 1) × Fin (L + 1),
        gridWt (L + 1) * gridWt (L + 1) * K (gridPt (L + 1) a, gridPt (L + 1) b) := fun L => by
    rw [setIntegral_congr_set hae2]
    let I2 : Set (ℝ × ℝ) := Set.Ico (-1 / 8 : ℝ) (1 / 8) ×ˢ Set.Ico (-1 / 8 : ℝ) (1 / 8)
    have hpart : (I2 ×ˢ I2 : Set ((ℝ × ℝ) × (ℝ × ℝ))) =
        ⋃ q ∈ (Finset.univ : Finset ((Fin (L + 1) × Fin (L + 1)) × (Fin (L + 1) × Fin (L + 1)))),
          cell2D L q.1 ×ˢ cell2D L q.2 := by
      ext ⟨⟨x1, x2⟩, ⟨y1, y2⟩⟩
      simp only [I2, cell2D, Set.mem_prod, ← cell1D_iUnion L, Set.mem_iUnion, Finset.mem_univ, exists_prop, true_and]
      exact ⟨fun ⟨⟨⟨a1, ha1⟩, ⟨a2, ha2⟩⟩, ⟨⟨b1, hb1⟩, ⟨b2, hb2⟩⟩⟩ => ⟨((a1, a2), (b1, b2)), ⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩,
        fun ⟨⟨⟨a1, a2⟩, ⟨b1, b2⟩⟩, ⟨ha1, ha2⟩, ⟨hb1, hb2⟩⟩ => ⟨⟨⟨a1, ha1⟩, ⟨a2, ha2⟩⟩, ⟨⟨b1, hb1⟩, ⟨b2, hb2⟩⟩⟩⟩
    have hvol2 : ∀ a : Fin (L + 1) × Fin (L + 1), volume (cell2D L a) = ENNReal.ofReal (gridWt (L + 1)) := fun a => by
      dsimp [cell2D]; rw [Measure.volume_eq_prod, Measure.prod_prod, cell1D_volume a.1, cell1D_volume a.2,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; unfold gridWt; ring
    rw [hpart, MeasureTheory.integral_biUnion_finset, Fintype.sum_prod_type]
    · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
      dsimp only
      have hms : MeasurableSet (cell2D L a ×ˢ cell2D L b) :=
        (measurableSet_Ico.prod measurableSet_Ico).prod (measurableSet_Ico.prod measurableSet_Ico)
      have hcongr : Set.EqOn (g L) (fun _ => K (gridPt (L + 1) a, gridPt (L + 1) b)) (cell2D L a ×ˢ cell2D L b) := by
        intro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
        dsimp [g]; rw [cellIdx_eq_of_mem_cell1D hx1, cellIdx_eq_of_mem_cell1D hx2,
          cellIdx_eq_of_mem_cell1D hy1, cellIdx_eq_of_mem_cell1D hy2]
      rw [setIntegral_congr_fun hms hcongr,
        setIntegral_const, smul_eq_mul, Measure.real_def, Measure.volume_eq_prod, Measure.prod_prod,
        hvol2 a, hvol2 b, ← ENNReal.ofReal_mul (gridWt_nonneg _),
        ENNReal.toReal_ofReal (mul_nonneg (gridWt_nonneg _) (gridWt_nonneg _))]
    · intro q _; exact (measurableSet_Ico.prod measurableSet_Ico).prod (measurableSet_Ico.prod measurableSet_Ico)
    · intro p _ q _ hpq
      refine Set.disjoint_left.mpr fun ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ ⟨⟨hx3, hx4⟩, ⟨hy3, hy4⟩⟩ => ?_
      by_cases h1 : p.1.1 = q.1.1
      · by_cases h2 : p.1.2 = q.1.2
        · by_cases h3 : p.2.1 = q.2.1
          · exact Set.disjoint_left.mp (cell1D_disjoint (fun h => hpq (Prod.ext (Prod.ext h1 h2) (Prod.ext h3 h)))) hy2 hy4
          · exact Set.disjoint_left.mp (cell1D_disjoint h3) hy1 hy3
        · exact Set.disjoint_left.mp (cell1D_disjoint h2) hx2 hx4
      · exact Set.disjoint_left.mp (cell1D_disjoint h1) hx1 hx3
    · intro q _
      have hmeas : MeasurableSet (cell2D L q.1 ×ˢ cell2D L q.2) :=
        (measurableSet_Ico.prod measurableSet_Ico).prod (measurableSet_Ico.prod measurableSet_Ico)
      have hcongr : Set.EqOn (g L) (fun _ => K (gridPt (L + 1) q.1, gridPt (L + 1) q.2)) (cell2D L q.1 ×ˢ cell2D L q.2) := by
        intro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩
        dsimp [g]; rw [cellIdx_eq_of_mem_cell1D hx1, cellIdx_eq_of_mem_cell1D hx2,
          cellIdx_eq_of_mem_cell1D hy1, cellIdx_eq_of_mem_cell1D hy2]
      refine (integrableOn_const (by
        rw [Measure.volume_eq_prod, Measure.prod_prod, hvol2, hvol2]
        exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top).ne)).congr_fun
        (fun p hp => (hcongr hp).symm) hmeas
  simp_rw [← hsum_eq]
  have hcomp : IsCompact (quarterSquare ×ˢ quarterSquare) :=
    (isCompact_Icc.prod isCompact_Icc).prod (isCompact_Icc.prod isCompact_Icc)
  obtain ⟨M_K, hM_K⟩ := hcomp.exists_bound_of_continuousOn hK.continuousOn
  refine MeasureTheory.tendsto_integral_of_dominated_convergence (fun _ => M_K)
    (fun L => (hK.measurable.comp (((measurable_gridPt_cellIdx L).comp measurable_fst).prodMk
      ((measurable_gridPt_cellIdx L).comp measurable_snd))).aestronglyMeasurable)
    (integrableOn_const hcomp.measure_lt_top.ne)
    (fun L => ae_restrict_of_forall_mem ((measurableSet_Icc.prod measurableSet_Icc).prod (measurableSet_Icc.prod measurableSet_Icc))
      fun _ _ => hM_K _ ⟨gridPt_mem_quarterSquare _, gridPt_mem_quarterSquare _⟩)
    (ae_restrict_of_forall_mem ((measurableSet_Icc.prod measurableSet_Icc).prod (measurableSet_Icc.prod measurableSet_Icc))
      fun p ⟨hp1, hp2⟩ => (hK.tendsto p).comp ((tendsto_gridPt_cellIdx hp1).prodMk_nhds (tendsto_gridPt_cellIdx hp2)))

end

end SymmetryPhysics.QFT2D.Schwinger2D.FullTorus
