/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D.LatticeGibbsExistence

/-!
# Boundary-Condition-Independent Thermodynamic Limit in the Uniformly Convex Regime

Proves that in the uniformly convex regime `|μ| β² < m_γ²` (for EVERY `κ ≥ 0`, `m_γ > 0`,
`β ∈ ℝ` — including `κ = 1, β = 2√π` — and `θ ∈ ℝ`), the finite-box boundary-condition Gibbs
measures `latBoxBCMeasureExt (V n) κ m_γ μ β θ (η n)` converge to the unique infinite-volume
DLR Gibbs state `ν` (whose existence is proved in `LatticeGibbsExistence.lean` and whose
uniqueness is proved in `LatticeUniqueVacuum.lean`) for ANY exhausting sequence of finite boxes
`V n ↑ ℤ²` and ANY uniformly bounded sequence of boundary conditions `|η n z| ≤ B`.
-/

namespace SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D

open scoped Real ENNReal NNReal BigOperators
open MeasureTheory ProbabilityTheory Filter _root_.Topology
open SymmetryPhysics.QFT2D.Phi42D

noncomputable section

/-- **Boundary-Condition-Independent Thermodynamic Limit (`|μ| β² < m_γ²`):**
for ANY exhausting sequence of finite boxes `V n ↑ ℤ²`, ANY uniformly bounded boundary conditions
`|η n z| ≤ B`, ANY tempered infinite-volume DLR Gibbs state `ν` (`IsZ2CosineDLR κ m_γ μ β θ ν`),
and ANY finitely-supported Lipschitz observable `f`, the finite-box expectations converge to `ν`:
`∫ f ∂latBoxBCMeasureExt (V n) κ m_γ μ β θ (η n) → ∫ f ∂ν`. -/
theorem tendsto_latBoxBCMeasureExt_independent_of_bc {κ m_γ μ β θ B : ℝ} (hκ : 0 ≤ κ) (hm : 0 < m_γ)
    (hsub : |μ| * β ^ 2 < m_γ ^ 2) (hB : 0 ≤ B)
    {V : ℕ → Finset (ℤ × ℤ)} (hV : ∀ z : ℤ × ℤ, ∀ᶠ n in atTop, z ∈ V n)
    {η : ℕ → ℤ × ℤ → ℝ} (hη : ∀ n z, |η n z| ≤ B)
    {ν : Measure (ℤ × ℤ → ℝ)} (hν : IsZ2CosineDLR κ m_γ μ β θ ν)
    {S₀ : Finset (ℤ × ℤ)} {L₀ : ℤ × ℤ → ℝ} {f : (ℤ × ℤ → ℝ) → ℝ} (hf : IsFinLipZ2 S₀ L₀ f) :
    Tendsto (fun n => ∫ φ, f φ ∂latBoxBCMeasureExt (V n) κ m_γ μ β θ (η n)) atTop
      (nhds (∫ φ, f φ ∂ν)) := by
  set α : ℝ := 4 * κ + m_γ ^ 2 - |μ| * β ^ 2
  set r : ℝ := 4 * κ / α
  have hα : 0 < α := by dsimp [α]; linarith
  have hr_nn : 0 ≤ r := div_nonneg (by linarith) hα.le
  have hr_lt1 : r < 1 := (div_lt_one hα).mpr (by dsimp [α]; linarith)
  have _ := hν.isProb
  obtain ⟨Mν, hMν_nn, hMν⟩ := hν.tempered
  set Mbox : ℝ := 1 + boxSqBound κ m_γ μ β θ B
  have hMbox_nn : 0 ≤ Mbox := by linarith [boxSqBound_nonneg (κ := κ) (m_γ := m_γ) (μ := μ) (β := β) (θ := θ) (B := B)]
  have hbox_abs : ∀ n z, Integrable (fun φ : ℤ × ℤ → ℝ => |φ z|) (latBoxBCMeasureExt (V n) κ m_γ μ β θ (η n)) ∧
      ∫ φ, |φ z| ∂latBoxBCMeasureExt (V n) κ m_γ μ β θ (η n) ≤ Mbox := fun n z => by
    have _ := isProbabilityMeasure_latBoxBCMeasureExt (V n) hκ hm μ β θ (η n)
    have hsq : Integrable (fun φ : ℤ × ℤ → ℝ => (φ z) ^ 2) (latBoxBCMeasureExt (V n) κ m_γ μ β θ (η n)) :=
      (integrable_abs_pow_latBoxBCMeasureExt (V n) hκ hm μ β θ (η n) z 2).congr
        (Eventually.of_forall fun φ => sq_abs (φ z))
    have h1 : Integrable (fun φ : ℤ × ℤ → ℝ => |φ z|) (latBoxBCMeasureExt (V n) κ m_γ μ β θ (η n)) :=
      (integrable_abs_pow_latBoxBCMeasureExt (V n) hκ hm μ β θ (η n) z 1).congr
        (Eventually.of_forall fun φ => pow_one _)
    have hdom : Integrable (fun φ : ℤ × ℤ → ℝ => 1 + (φ z) ^ 2) (latBoxBCMeasureExt (V n) κ m_γ μ β θ (η n)) :=
      (integrable_const 1).add hsq
    refine ⟨h1, (integral_mono h1 hdom fun φ => by
      nlinarith [sq_nonneg (|φ z| - 1), sq_abs (φ z)]).trans ?_⟩
    rw [integral_add (integrable_const 1) hsq, integral_const, probReal_univ, one_smul]
    linarith [latBoxBCMeasureExt_site_sq_le (θ := θ) hκ hm hsub hB (hη n) (V n) z]
  have hint_lip_box : ∀ n (S : Finset (ℤ × ℤ)) (L : ℤ × ℤ → ℝ) (g : (ℤ × ℤ → ℝ) → ℝ),
      IsFinLipZ2 S L g → Integrable g (latBoxBCMeasureExt (V n) κ m_γ μ β θ (η n)) := fun n S L g hg => by
    have _ := isProbabilityMeasure_latBoxBCMeasureExt (V n) hκ hm μ β θ (η n)
    have hdom : Integrable (fun φ : ℤ × ℤ → ℝ => |g 0| + ∑ w ∈ S, L w * |φ w|)
        (latBoxBCMeasureExt (V n) κ m_γ μ β θ (η n)) :=
      (integrable_const |g 0|).add (integrable_finsetSum S fun w _ => (hbox_abs n w).1.const_mul (L w))
    refine hdom.mono' (continuous_of_isFinLipZ2 hg).aestronglyMeasurable (Eventually.of_forall fun φ => ?_)
    rw [Real.norm_eq_abs]; have h := hg.2.2 φ 0; simp only [Pi.zero_apply, sub_zero] at h
    linarith [abs_sub_abs_le_abs_sub (g φ) (g 0)]
  have hparity_sweep : ∀ (par : ℤ) (A S : Finset (ℤ × ℤ)) (L : ℤ × ℤ → ℝ) (g : (ℤ × ℤ → ℝ) → ℝ),
      IsFinLipZ2 S L g → (∀ z ∈ A, (z.1 + z.2) % 2 = par) →
      ∃ S' L' g', IsFinLipZ2 S' L' g' ∧
        (∫ φ, g' φ ∂ν = ∫ φ, g φ ∂ν) ∧
        (∀ n, A ⊆ V n → ∫ φ, g' φ ∂latBoxBCMeasureExt (V n) κ m_γ μ β θ (η n) =
          ∫ φ, g φ ∂latBoxBCMeasureExt (V n) κ m_γ μ β θ (η n)) ∧
        (∀ z ∈ A, L' z = 0) ∧
        (∀ z, z ∉ A → (z.1 + z.2) % 2 = par → L' z = L z) ∧
        (∑ w ∈ S', L' w = (∑ w ∈ S, L w) - (1 - r) * (∑ z ∈ A, L z)) := by
    intro par A
    induction A using Finset.induction_on with
    | empty =>
      intro S L g hg _
      exact ⟨S, L, g, hg, rfl, fun _ _ => rfl, fun _ h => absurd h (Finset.notMem_empty _),
        fun _ _ _ => rfl, by simp⟩
    | @insert a A ha ih =>
      intro S L g hg hpar
      have ha_par : (a.1 + a.2) % 2 = par := hpar a (Finset.mem_insert_self a A)
      obtain ⟨S₁, L₁, g₁, hg₁, h1ν, h1box, hA0, hA_eq, hsum₁⟩ :=
        ih S L g hg fun z hz => hpar z (Finset.mem_insert_of_mem hz)
      let L₂ : ℤ × ℤ → ℝ := fun w => if w = a then 0 else L₁ w + (if w ∈ z2Nbrs a then (κ / α) * L₁ a else 0)
      have hg₂ := isFinLipZ2_z2HeatBathOp (θ := θ) hκ hm hsub a hg₁
      have ha_not_nbr : a ∉ z2Nbrs a := by
        unfold z2Nbrs; simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (h | h | h | h) <;> have h1 := congrArg Prod.fst h <;> have h2 := congrArg Prod.snd h <;> (dsimp at h1 h2; omega)
      have hnbr_par : ∀ w ∈ z2Nbrs a, (w.1 + w.2) % 2 ≠ par := fun w hw => by
        unfold z2Nbrs at hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl | rfl <;> omega
      have hsum₂ : ∑ w ∈ S₁ ∪ z2Nbrs a, L₂ w = (∑ w ∈ S₁, L₁ w) - (1 - r) * L₁ a := by
        have h1 : ∑ w ∈ S₁ ∪ z2Nbrs a, L₂ w =
            (∑ w ∈ S₁ ∪ z2Nbrs a, if w ≠ a then L₁ w else 0) +
            (∑ w ∈ S₁ ∪ z2Nbrs a, if w ∈ z2Nbrs a then (κ / α) * L₁ a else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun w _ => ?_
          dsimp only [L₂]; by_cases hwa : w = a
          · subst hwa; simp [ha_not_nbr]
          · by_cases hwn : w ∈ z2Nbrs a <;> simp [hwa, hwn]
        rw [h1, ← Finset.sum_filter, ← Finset.sum_filter]
        have hf1 : ∑ w ∈ (S₁ ∪ z2Nbrs a).filter (fun w => w ≠ a), L₁ w = (∑ w ∈ S₁, L₁ w) - L₁ a := by
          have hsub1 : S₁.erase a ⊆ (S₁ ∪ z2Nbrs a).filter (fun w => w ≠ a) := fun w hw =>
            Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_erase.mp hw).2, (Finset.mem_erase.mp hw).1⟩
          have heq : ∑ w ∈ (S₁ ∪ z2Nbrs a).filter (fun w => w ≠ a), L₁ w = ∑ w ∈ S₁.erase a, L₁ w :=
            (Finset.sum_subset hsub1 fun w hw hnot =>
              hg₁.2.1 w fun hs => hnot (Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hw).2, hs⟩)).symm
          rw [heq]; by_cases haS : a ∈ S₁
          · linarith [Finset.add_sum_erase S₁ L₁ haS]
          · rw [Finset.erase_eq_of_notMem haS, hg₁.2.1 a haS, sub_zero]
        have hcard4 : (z2Nbrs a).card = 4 := by
          rcases a with ⟨x, y⟩; unfold z2Nbrs
          rw [Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega),
            Finset.card_insert_of_notMem (by simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]; omega),
            Finset.card_insert_of_notMem (by simp only [Finset.mem_singleton, Prod.mk.injEq]; omega), Finset.card_singleton]
        have hf2 : ∑ w ∈ (S₁ ∪ z2Nbrs a).filter (fun w => w ∈ z2Nbrs a), (κ / α) * L₁ a = r * L₁ a := by
          rw [show (S₁ ∪ z2Nbrs a).filter (fun w => w ∈ z2Nbrs a) = z2Nbrs a by
            ext w; simp only [Finset.mem_filter, Finset.mem_union]; tauto, Finset.sum_const, hcard4, nsmul_eq_mul]
          dsimp [r]; ring
        rw [hf1, hf2]; ring
      refine ⟨S₁ ∪ z2Nbrs a, L₂, z2HeatBathOp κ m_γ μ β θ a g₁, hg₂, (hν.dlr a S₁ L₁ g₁ hg₁).trans h1ν,
        fun n hsubV => ?_, fun z hz => ?_, fun z hz hzpar => ?_, ?_⟩
      · have haV : a ∈ V n := hsubV (Finset.mem_insert_self a A)
        have hAV : A ⊆ V n := fun w hw => hsubV (Finset.mem_insert_of_mem hw)
        exact (integral_z2HeatBathOp_latBoxBCMeasureExt hκ hm μ β θ (η n) haV (hint_lip_box n S₁ L₁ g₁ hg₁)).trans (h1box n hAV)
      · rcases Finset.mem_insert.mp hz with rfl | hzA
        · simp [L₂]
        · have hza : z ≠ a := fun h => ha (h ▸ hzA)
          have hzn : z ∉ z2Nbrs a := fun h => hnbr_par z h (hpar z (Finset.mem_insert_of_mem hzA))
          simp [L₂, hza, hzn, hA0 z hzA]
      · have hza : z ≠ a := fun h => hz (h ▸ Finset.mem_insert_self a A)
        have hzA : z ∉ A := fun h => hz (Finset.mem_insert_of_mem h)
        have hzn : z ∉ z2Nbrs a := fun h => hnbr_par z h hzpar
        simp [L₂, hza, hzn, hA_eq z hzA hzpar]
      · rw [hsum₂, hA_eq a ha ha_par, hsum₁, Finset.sum_insert ha]; ring
  have hfull_sweep : ∀ (S : Finset (ℤ × ℤ)) (L : ℤ × ℤ → ℝ) (g : (ℤ × ℤ → ℝ) → ℝ),
      IsFinLipZ2 S L g →
      ∃ U S' L' g', IsFinLipZ2 S' L' g' ∧
        (∫ φ, g' φ ∂ν = ∫ φ, g φ ∂ν) ∧
        (∀ n, U ⊆ V n → ∫ φ, g' φ ∂latBoxBCMeasureExt (V n) κ m_γ μ β θ (η n) =
          ∫ φ, g φ ∂latBoxBCMeasureExt (V n) κ m_γ μ β θ (η n)) ∧
        (∑ w ∈ S', L' w ≤ r * ∑ w ∈ S, L w) := by
    intro S L g hg
    let E0 := S.filter fun z => (z.1 + z.2) % 2 = 0
    obtain ⟨S₁, L₁, g₁, hg₁, h1ν, h1box, hE0_zero, hE0_eq, hsum₁⟩ :=
      hparity_sweep 0 E0 S L g hg fun z hz => (Finset.mem_filter.mp hz).2
    let O1 := S₁.filter fun z => (z.1 + z.2) % 2 = 1
    obtain ⟨S₂, L₂, g₂, hg₂, h2ν, h2box, _, _, hsum₂⟩ :=
      hparity_sweep 1 O1 S₁ L₁ g₁ hg₁ fun z hz => (Finset.mem_filter.mp hz).2
    have hsplit : ∑ w ∈ S₁, L₁ w = ∑ z ∈ O1, L₁ z := by
      rw [← Finset.sum_filter_add_sum_filter_not S₁ (fun z => (z.1 + z.2) % 2 = 1)]
      have h0 : ∑ w ∈ S₁.filter (fun z => ¬ (z.1 + z.2) % 2 = 1), L₁ w = 0 :=
        Finset.sum_eq_zero fun w hw => by
          have hmem := Finset.mem_filter.mp hw
          have heven : (w.1 + w.2) % 2 = 0 := by omega
          by_cases hwE : w ∈ E0
          · exact hE0_zero w hwE
          · have hnotS : w ∉ S := fun hs => hwE (Finset.mem_filter.mpr ⟨hs, heven⟩)
            rw [hE0_eq w hwE heven, hg.2.1 w hnotS]
      rw [h0, add_zero]
    have hsum1_le : ∑ w ∈ S₁, L₁ w ≤ ∑ w ∈ S, L w := by
      have hnn : 0 ≤ (1 - r) * ∑ z ∈ E0, L z := mul_nonneg (by linarith) (Finset.sum_nonneg fun z _ => hg.1 z)
      linarith
    have hsum2_le : ∑ w ∈ S₂, L₂ w ≤ r * ∑ w ∈ S, L w := by
      rw [hsum₂, ← hsplit]; nlinarith
    exact ⟨E0 ∪ O1, S₂, L₂, g₂, hg₂, h2ν.trans h1ν, fun n hsubV =>
      (h2box n (Finset.subset_union_right.trans hsubV)).trans (h1box n (Finset.subset_union_left.trans hsubV)),
      hsum2_le⟩
  have hiter : ∀ k : ℕ, ∃ U S L g, IsFinLipZ2 S L g ∧
      (∫ φ, g φ ∂ν = ∫ φ, f φ ∂ν) ∧
      (∀ n, U ⊆ V n → ∫ φ, g φ ∂latBoxBCMeasureExt (V n) κ m_γ μ β θ (η n) =
        ∫ φ, f φ ∂latBoxBCMeasureExt (V n) κ m_γ μ β θ (η n)) ∧
      (∑ w ∈ S, L w ≤ r ^ k * ∑ w ∈ S₀, L₀ w) := by
    intro k; induction k with
    | zero => exact ⟨∅, S₀, L₀, f, hf, rfl, fun _ _ => rfl, by simp⟩
    | succ k ih =>
      obtain ⟨U₁, S₁, L₁, g₁, hg₁, h1ν, h1box, h1sum⟩ := ih
      obtain ⟨U₂, S₂, L₂, g₂, hg₂, h2ν, h2box, h2sum⟩ := hfull_sweep S₁ L₁ g₁ hg₁
      refine ⟨U₁ ∪ U₂, S₂, L₂, g₂, hg₂, h2ν.trans h1ν, fun n hsubV =>
        (h2box n (Finset.subset_union_right.trans hsubV)).trans (h1box n (Finset.subset_union_left.trans hsubV)), ?_⟩
      calc ∑ w ∈ S₂, L₂ w ≤ r * ∑ w ∈ S₁, L₁ w := h2sum
        _ ≤ r * (r ^ k * ∑ w ∈ S₀, L₀ w) := mul_le_mul_of_nonneg_left h1sum hr_nn
        _ = r ^ (k + 1) * ∑ w ∈ S₀, L₀ w := by rw [pow_succ']; ring
  rw [Metric.tendsto_atTop]
  intro ε hε
  set K₀ : ℝ := ∑ w ∈ S₀, L₀ w
  have hK₀_nn : 0 ≤ K₀ := Finset.sum_nonneg fun w _ => hf.1 w
  have htend0 : Tendsto (fun k : ℕ => (Mbox + Mν) * (r ^ k * K₀)) atTop (nhds 0) := by
    have h1 := ((tendsto_pow_atTop_nhds_zero_of_lt_one hr_nn hr_lt1).mul_const K₀).const_mul (Mbox + Mν)
    simpa using h1
  obtain ⟨k, hk⟩ := (htend0.eventually (gt_mem_nhds hε)).exists
  obtain ⟨U, S, L, g, hg, hgν, hgbox, hsum_k⟩ := hiter k
  have hU_ev : ∀ᶠ n in atTop, U ⊆ V n := by
    have hall : ∀ᶠ n in atTop, ∀ z ∈ U, z ∈ V n := (Filter.eventually_all_finset U).mpr fun z _ => hV z
    exact hall.mono fun n hn => fun z hz => hn z hz
  obtain ⟨N₀, hN₀⟩ := Filter.eventually_atTop.mp hU_ev
  refine ⟨N₀, fun n hn => ?_⟩
  rw [Real.dist_eq, ← hgν, ← hgbox n (hN₀ n hn)]
  have _ := isProbabilityMeasure_latBoxBCMeasureExt (V n) hκ hm μ β θ (η n)
  have h1 : |∫ φ, g φ ∂latBoxBCMeasureExt (V n) κ m_γ μ β θ (η n) - g 0| ≤ Mbox * ∑ w ∈ S, L w := by
    have heq : ∫ φ, g φ ∂latBoxBCMeasureExt (V n) κ m_γ μ β θ (η n) - g 0 =
        ∫ φ, (g φ - g 0) ∂latBoxBCMeasureExt (V n) κ m_γ μ β θ (η n) := by
      rw [integral_sub (hint_lip_box n S L g hg) (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [heq]
    have hdom := integrable_finsetSum S fun w _ => (hbox_abs n w).1.const_mul (L w)
    calc |∫ φ, (g φ - g 0) ∂latBoxBCMeasureExt (V n) κ m_γ μ β θ (η n)|
        ≤ ∫ φ, |g φ - g 0| ∂latBoxBCMeasureExt (V n) κ m_γ μ β θ (η n) := by
            simpa only [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (μ := latBoxBCMeasureExt (V n) κ m_γ μ β θ (η n)) (fun φ => g φ - g 0)
      _ ≤ ∫ φ, (∑ w ∈ S, L w * |φ w|) ∂latBoxBCMeasureExt (V n) κ m_γ μ β θ (η n) :=
          integral_mono ((hint_lip_box n S L g hg).sub (integrable_const _)).abs hdom fun φ => by
            simpa only [Pi.zero_apply, sub_zero] using hg.2.2 φ 0
      _ = ∑ w ∈ S, L w * ∫ φ, |φ w| ∂latBoxBCMeasureExt (V n) κ m_γ μ β θ (η n) := by
          rw [integral_finsetSum S fun w _ => (hbox_abs n w).1.const_mul (L w)]
          exact Finset.sum_congr rfl fun w _ => integral_const_mul _ _
      _ ≤ ∑ w ∈ S, L w * Mbox := Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hbox_abs n w).2 (hg.1 w)
      _ = Mbox * ∑ w ∈ S, L w := by rw [← Finset.sum_mul, mul_comm]
  have h2 : |∫ φ, g φ ∂ν - g 0| ≤ Mν * ∑ w ∈ S, L w := by
    have hg_int_ν : Integrable g ν := by
      have hdom : Integrable (fun φ : ℤ × ℤ → ℝ => |g 0| + ∑ w ∈ S, L w * |φ w|) ν :=
        (integrable_const |g 0|).add (integrable_finsetSum S fun w _ => (hMν w).1.const_mul (L w))
      refine hdom.mono' (continuous_of_isFinLipZ2 hg).aestronglyMeasurable (Eventually.of_forall fun φ => ?_)
      rw [Real.norm_eq_abs]; have h := hg.2.2 φ 0; simp only [Pi.zero_apply, sub_zero] at h
      linarith [abs_sub_abs_le_abs_sub (g φ) (g 0)]
    have heq : ∫ φ, g φ ∂ν - g 0 = ∫ φ, (g φ - g 0) ∂ν := by
      rw [integral_sub hg_int_ν (integrable_const _), integral_const, probReal_univ, one_smul]
    rw [heq]
    have hdom := integrable_finsetSum S fun w _ => (hMν w).1.const_mul (L w)
    calc |∫ φ, (g φ - g 0) ∂ν|
        ≤ ∫ φ, |g φ - g 0| ∂ν := by
            simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (μ := ν) (fun φ => g φ - g 0)
      _ ≤ ∫ φ, (∑ w ∈ S, L w * |φ w|) ∂ν :=
          integral_mono (hg_int_ν.sub (integrable_const _)).abs hdom fun φ => by
            simpa only [Pi.zero_apply, sub_zero] using hg.2.2 φ 0
      _ = ∑ w ∈ S, L w * ∫ φ, |φ w| ∂ν := by
          rw [integral_finsetSum S fun w _ => (hMν w).1.const_mul (L w)]
          exact Finset.sum_congr rfl fun w _ => integral_const_mul _ _
      _ ≤ ∑ w ∈ S, L w * Mν := Finset.sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (hMν w).2 (hg.1 w)
      _ = Mν * ∑ w ∈ S, L w := by rw [← Finset.sum_mul, mul_comm]
  have htri : |∫ φ, g φ ∂latBoxBCMeasureExt (V n) κ m_γ μ β θ (η n) - ∫ φ, g φ ∂ν| ≤
      (Mbox + Mν) * ∑ w ∈ S, L w := by
    have h := abs_sub_le (∫ φ, g φ ∂latBoxBCMeasureExt (V n) κ m_γ μ β θ (η n)) (g 0) (∫ φ, g φ ∂ν)
    rw [abs_sub_comm (g 0)] at h; linarith
  have hbd : (Mbox + Mν) * ∑ w ∈ S, L w ≤ (Mbox + Mν) * (r ^ k * K₀) :=
    mul_le_mul_of_nonneg_left hsum_k (by linarith)
  linarith

end

end SymmetryPhysics.QFT2D.Schwinger2D.MassiveBosonizedSchwinger2D
