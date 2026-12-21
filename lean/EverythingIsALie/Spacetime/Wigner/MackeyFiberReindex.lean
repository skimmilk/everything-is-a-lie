/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import EverythingIsALie.Spacetime.Wigner.MackeyMultiplicity
import Mathlib.Data.Nat.Nth

/-!
# Measurable `Nat.nth` Fiber Re-Indexing and Pointwise Unitary Reconstruction

1. **Measurable `Nat.nth` Re-Indexing (`exists_constant_rank_fiber_equiv`):** Compresses a
   constant-multiplicity variable-rank embedding `W₀ : H →ₗᵢ[ℂ] Lp L2Seq 2 μ` (with
   `multFn S q = d` a.e.) into a unitary equivalence `W : H ≃ₗᵢ[ℂ] Lp (FiberHilb d) 2 μ`
   intertwining `P.E s` with pointwise indicator multiplication `indMulOp`.
2. **Pointwise Unitary Reconstruction (`unitaryOfColumns`):** Builds a unitary equivalence
   `FiberHilb d ≃ₗᵢ[ℂ] FiberHilb d` from two orthonormal column/row families `{g j}` and `{h i}`
   satisfying the adjoint matrix-entry relation `⟪fiberBasis d i, g j⟫ = ⟪h i, fiberBasis d j⟫`,
   uniformly for both finite `d = (n : ℕ)` and countably infinite `d = ⊤`.
-/

namespace EverythingIsALie.Spacetime.Wigner
open EverythingIsALie.Spacetime.Symmetries
open Complex Matrix MeasureTheory Function TopologicalSpace
open scoped Matrix InnerProductSpace ENNReal Topology
noncomputable section

/-! ### Section 1: Measurable `Nat.nth` Re-Indexing into `FiberHilb d` -/

private lemma separableSpace_l2Seq : TopologicalSpace.SeparableSpace L2Seq := by
  obtain ⟨f, hf⟩ := TopologicalSpace.exists_dense_seq ℂ
  let e : ℕ → L2Seq := fun n => lp.single (E := fun _ : ℕ => ℂ) 2 n (1 : ℂ)
  let g : (N : ℕ) × (Fin N → ℕ) → L2Seq := fun p => ∑ i : Fin p.1, f (p.2 i) • e i.1
  refine ⟨⟨Set.range g, Set.countable_range g, Metric.dense_iff.mpr fun v ε hε => ?_⟩⟩
  have hsum := l2Seq_summable v
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hsum.hasSum.tendsto_sum_nat) ((ε / 2) ^ 2) (by positivity)
  have htail : ‖(∑ i ∈ Finset.range N, v i • e i) - v‖ < ε / 2 := by
    let δ := (∑ i ∈ Finset.range N, v i • e i) - v
    have hδ_c (j : ℕ) : δ j = if j < N then 0 else -(v j) := by
      have hsm : ∀ s : Finset ℕ, (∑ i ∈ s, v i • e i) j = ∑ i ∈ s, if j = i then v i else 0 := fun s => by
        induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, lp.coeFn_add, Pi.add_apply, ih, lp.coeFn_smul, Pi.smul_apply, lp.single_apply, smul_eq_mul]; by_cases hja : j = a <;> simp [hja]
      change (∑ i ∈ Finset.range N, v i • e i) j - v j = _; rw [hsm]
      by_cases hj : j < N
      · rw [Finset.sum_eq_single j (fun i _ hij => if_neg hij.symm) (fun h => absurd (Finset.mem_range.mpr hj) h)]; simp [hj]
      · rw [Finset.sum_eq_zero fun i hi => if_neg (fun (h : j = i) => hj (h ▸ Finset.mem_range.mp hi))]; simp [hj]
    have hsq : ‖δ‖ ^ 2 = (∑' j, ‖v j‖ ^ 2) - ∑ j ∈ Finset.range N, ‖v j‖ ^ 2 := by
      have h1 : ‖δ‖ ^ 2 = ∑' j, ‖δ j‖ ^ 2 := by simpa using lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) δ
      have h2 : ∑' j, ‖δ j‖ ^ 2 = ∑' j, if j < N then (0 : ℝ) else ‖v j‖ ^ 2 := tsum_congr fun j => by rw [hδ_c j]; split_ifs <;> simp
      have hfin : ∑' j, (if j < N then ‖v j‖ ^ 2 else (0 : ℝ)) = ∑ j ∈ Finset.range N, ‖v j‖ ^ 2 := by
        rw [tsum_eq_sum (s := Finset.range N) fun j hj => if_neg (by simpa using hj)]; exact Finset.sum_congr rfl fun j hj => if_pos (Finset.mem_range.mp hj)
      have h3 : (∑ j ∈ Finset.range N, ‖v j‖ ^ 2) + (∑' j, if j < N then (0 : ℝ) else ‖v j‖ ^ 2) = ∑' j, ‖v j‖ ^ 2 := by
        rw [← hfin, ← Summable.tsum_add (summable_of_ne_finset_zero (s := Finset.range N) fun j hj => if_neg (by simpa using hj))
          (hsum.of_nonneg_of_le (fun j => by split_ifs <;> positivity) (fun j => by split_ifs <;> [exact sq_nonneg _; exact le_rfl]))]
        exact tsum_congr fun j => by split_ifs <;> ring
      linarith
    have hd0 := hN N le_rfl
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hsum.sum_le_tsum (Finset.range N) fun _ _ => sq_nonneg _)), neg_sub] at hd0
    change ‖δ‖ < ε / 2; nlinarith [norm_nonneg δ]
  choose a ha using fun i : Fin N => Metric.denseRange_iff.mp hf (v i.1) (ε / (2 * (N + 1 : ℝ))) (by positivity)
  refine ⟨g ⟨N, a⟩, ?_, ⟨⟨N, a⟩, rfl⟩⟩
  rw [Metric.mem_ball, dist_eq_norm]
  have hsum_fin : ∑ i ∈ Finset.range N, v i • e i = ∑ i : Fin N, v i.1 • e i.1 := (Fin.sum_univ_eq_sum_range (fun i => v i • e i) N).symm
  have hdiff : ‖g ⟨N, a⟩ - ∑ i ∈ Finset.range N, v i • e i‖ < ε / 2 := by
    rw [hsum_fin]; dsimp only [g]; rw [← Finset.sum_sub_distrib]
    calc ‖∑ i : Fin N, (f (a i) • e i.1 - v i.1 • e i.1)‖
        ≤ ∑ i : Fin N, ‖(f (a i) - v i.1) • e i.1‖ := (norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun i _ => by rw [sub_smul])
      _ ≤ ∑ _i : Fin N, (ε / (2 * (N + 1 : ℝ))) := Finset.sum_le_sum fun i _ => by
          rw [norm_smul, lp.norm_single (by norm_num), norm_one, mul_one, ← dist_eq_norm, dist_comm]; exact (ha i).le
      _ = (N : ℝ) * (ε / (2 * (N + 1 : ℝ))) := by simp
      _ < ε / 2 := by
          have hpos : (0 : ℝ) < N + 1 := by positivity
          rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  calc ‖g ⟨N, a⟩ - v‖ = ‖(g ⟨N, a⟩ - ∑ i ∈ Finset.range N, v i • e i) + ((∑ i ∈ Finset.range N, v i • e i) - v)‖ := by abel_nf
    _ ≤ ‖g ⟨N, a⟩ - ∑ i ∈ Finset.range N, v i • e i‖ + ‖(∑ i ∈ Finset.range N, v i • e i) - v‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hdiff htail
    _ = ε := add_halves ε

/-- Separability of `FiberHilb d` for every rank `d : ℕ∞` (both finite `EuclideanSpace` and
countably infinite `ℓ²(ℕ, ℂ)`), definitionally matching `ENat.recTopCoe`. -/
instance instSeparableSpaceFiberHilb (d : ℕ∞) : TopologicalSpace.SeparableSpace (FiberHilb d) :=
  ENat.recTopCoe separableSpace_l2Seq
    (fun n => (inferInstance : TopologicalSpace.SeparableSpace (EuclideanSpace ℂ (Fin n)))) d

lemma measurable_to_nat_of_singleton {X : Type*} [MeasurableSpace X] {f : X → ℕ}
    (hf : ∀ m : ℕ, MeasurableSet (f ⁻¹' {m})) : Measurable f := fun s _ => by
  rw [show f ⁻¹' s = ⋃ m ∈ s, f ⁻¹' {m} by ext x; simp]
  exact MeasurableSet.biUnion (Set.to_countable s) fun m _ => hf m

lemma measurable_eval_nat {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {f : X → ℕ} (hf : Measurable f) {g : ℕ → X → Y} (hg : ∀ m, Measurable (g m)) :
    Measurable fun x => g (f x) x := fun s hs => by
  rw [show (fun x => g (f x) x) ⁻¹' s = ⋃ m : ℕ, (f ⁻¹' {m}) ∩ (g m ⁻¹' s) by ext x; simp]
  exact MeasurableSet.iUnion fun m => (hf (measurableSet_singleton m)).inter (hg m hs)

private def fiberIdxVal : (d : ℕ∞) → FiberIdx d → ℕ := ENat.recTopCoe (fun k => k) (fun _ k => k.1)

private def fiberIdxOfNat : (d : ℕ∞) → (m : ℕ) → ((m : ℝ≥0∞) < (d : ℝ≥0∞)) → FiberIdx d :=
  ENat.recTopCoe (fun m _ => m) (fun _ m hm => ⟨m, by exact_mod_cast hm⟩)

private lemma fiberIdxVal_lt (d : ℕ∞) (k : FiberIdx d) : (fiberIdxVal d k : ℝ≥0∞) < (d : ℝ≥0∞) := by
  induction d using ENat.recTopCoe with
  | top => exact ENNReal.natCast_lt_top k
  | coe n => exact_mod_cast k.2

private lemma fiberIdxVal_ofNat (d : ℕ∞) (m : ℕ) (hm : (m : ℝ≥0∞) < (d : ℝ≥0∞)) :
    fiberIdxVal d (fiberIdxOfNat d m hm) = m := by
  induction d using ENat.recTopCoe with
  | top => rfl
  | coe n => rfl

private lemma fiberIdxOfNat_val (d : ℕ∞) (k : FiberIdx d) :
    fiberIdxOfNat d (fiberIdxVal d k) (fiberIdxVal_lt d k) = k := by
  induction d using ENat.recTopCoe with
  | top => rfl
  | coe n => exact Fin.ext rfl

private lemma fiberIdxVal_injective (d : ℕ∞) : Function.Injective (fiberIdxVal d) := by
  induction d using ENat.recTopCoe with
  | top => exact fun _ _ h => h
  | coe n => exact Fin.val_injective

private def idxNat (S : ℕ → Set (Fin 3 → ℝ)) (q : Fin 3 → ℝ) (k : ℕ) : ℕ :=
  open Classical in Nat.nth (fun n => q ∈ S n) k

private def cntNat (S : ℕ → Set (Fin 3 → ℝ)) (q : Fin 3 → ℝ) (m : ℕ) : ℕ :=
  open Classical in Nat.count (fun n => q ∈ S n) m

private lemma measurable_cntNat {S : ℕ → Set (Fin 3 → ℝ)} (hSm : ∀ n, MeasurableSet (S n)) (m : ℕ) :
    Measurable fun q => cntNat S q m := by
  classical
  induction m with
  | zero => simpa only [cntNat, Nat.count_zero] using measurable_const
  | succ m ih =>
    have heq : (fun q => cntNat S q (m + 1)) = fun q => cntNat S q m + if q ∈ S m then 1 else 0 := funext fun q => by
      simp only [cntNat, Nat.count_succ]
    rw [heq]; exact ih.add (Measurable.ite (hSm m) measurable_const measurable_const)

private lemma lt_card_of_multFn_eq {S : ℕ → Set (Fin 3 → ℝ)} {q : Fin 3 → ℝ} {d : ℕ∞}
    (hq : multFn S q = (d : ℝ≥0∞)) {k : ℕ} (hk : (k : ℝ≥0∞) < (d : ℝ≥0∞)) :
    ∀ hf : (Set.ofPred fun n => q ∈ S n).Finite, k < hf.toFinset.card := fun hf => by
  cases d with
  | top => exact absurd hf ((multFn_eq_top_iff S q).mp hq)
  | coe n₀ =>
    obtain ⟨hf', hcard⟩ := (multFn_eq_fin_iff S q n₀).mp hq
    have hEq : hf.toFinset = hf'.toFinset := by ext m; simp
    rw [hEq, hcard]; exact_mod_cast hk

private lemma cntNat_lt_of_multFn_eq {S : ℕ → Set (Fin 3 → ℝ)} {q : Fin 3 → ℝ} {d : ℕ∞}
    (hq : multFn S q = (d : ℝ≥0∞)) {m : ℕ} (hm : q ∈ S m) :
    (cntNat S q m : ℝ≥0∞) < (d : ℝ≥0∞) := by
  classical
  cases d with
  | top => exact ENNReal.natCast_lt_top _
  | coe n₀ =>
    obtain ⟨hf, hcard⟩ := (multFn_eq_fin_iff S q n₀).mp hq
    have hlt : cntNat S q m < hf.toFinset.card := by
      rw [cntNat, Nat.count_eq_card_filter_range]
      exact Finset.card_lt_card ⟨fun j hj => by simpa using (Finset.mem_filter.mp hj).2, fun hsub => by
        have := Finset.mem_filter.mp (hsub (by simpa using hm)); exact (lt_irrefl m) (Finset.mem_range.mp this.1)⟩
    rw [hcard] at hlt; exact_mod_cast hlt

private lemma idxNat_mem {S : ℕ → Set (Fin 3 → ℝ)} {q : Fin 3 → ℝ} {d : ℕ∞}
    (hq : multFn S q = (d : ℝ≥0∞)) (k : FiberIdx d) : q ∈ S (idxNat S q (fiberIdxVal d k)) := by
  classical exact Nat.nth_mem (fiberIdxVal d k) (lt_card_of_multFn_eq hq (fiberIdxVal_lt d k))

private lemma cntNat_idxNat {S : ℕ → Set (Fin 3 → ℝ)} {q : Fin 3 → ℝ} {d : ℕ∞}
    (hq : multFn S q = (d : ℝ≥0∞)) (k : FiberIdx d) : cntNat S q (idxNat S q (fiberIdxVal d k)) = fiberIdxVal d k := by
  classical exact Nat.count_nth (lt_card_of_multFn_eq hq (fiberIdxVal_lt d k))

private lemma idxNat_cntNat {S : ℕ → Set (Fin 3 → ℝ)} {q : Fin 3 → ℝ} {m : ℕ} (hm : q ∈ S m) :
    idxNat S q (cntNat S q m) = m := by classical exact Nat.nth_count hm

private lemma idxNat_inj {S : ℕ → Set (Fin 3 → ℝ)} {q : Fin 3 → ℝ} {d : ℕ∞} (hq : multFn S q = (d : ℝ≥0∞)) :
    Function.Injective fun k : FiberIdx d => idxNat S q (fiberIdxVal d k) := fun k₁ k₂ h => by
  dsimp only at h
  exact fiberIdxVal_injective d (by rw [← cntNat_idxNat hq k₁, ← cntNat_idxNat hq k₂, h])

private lemma measurable_idxNat_on {S : ℕ → Set (Fin 3 → ℝ)} (hSm : ∀ n, MeasurableSet (S n))
    (d : ℕ∞) (k : FiberIdx d) :
    Measurable fun q => if multFn S q = (d : ℝ≥0∞) then idxNat S q (fiberIdxVal d k) else 0 := by
  classical
  let G : Set (Fin 3 → ℝ) := {q | multFn S q = (d : ℝ≥0∞)}
  have hGm : MeasurableSet G := (measurable_multFn hSm) (measurableSet_singleton _)
  refine measurable_to_nat_of_singleton fun m => ?_
  have heq : (fun q => if multFn S q = (d : ℝ≥0∞) then idxNat S q (fiberIdxVal d k) else 0) ⁻¹' {m} =
      (G ∩ S m ∩ {q | cntNat S q m = fiberIdxVal d k}) ∪ (Gᶜ ∩ if (0 : ℕ) = m then Set.univ else ∅) := by
    ext q; simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_compl_iff, G]
    by_cases hq : multFn S q = (d : ℝ≥0∞)
    · simp only [hq, ↓reduceIte, true_and, not_true_eq_false, false_and, or_false]
      exact ⟨fun h => ⟨h ▸ idxNat_mem hq k, h ▸ cntNat_idxNat hq k⟩, fun ⟨hm, hc⟩ => by rw [← hc, idxNat_cntNat hm]⟩
    · simp only [hq, ↓reduceIte, false_and, not_false_eq_true, true_and, false_or]; split_ifs with h0 <;> simp [h0]
  rw [heq]; refine ((hGm.inter (hSm m)).inter ((measurable_cntNat hSm m) (measurableSet_singleton _))).union (hGm.compl.inter ?_)
  split_ifs <;> [exact MeasurableSet.univ; exact MeasurableSet.empty]

private def reindexFwdPt (S : ℕ → Set (Fin 3 → ℝ)) (d : ℕ∞) (q : Fin 3 → ℝ) (v : L2Seq) : FiberHilb d := by
  classical
  exact if hq : multFn S q = (d : ℝ≥0∞) then
    fiberHilbOfCoord d (fun k => v (idxNat S q (fiberIdxVal d k)))
      (summable_of_sum_le (fun _ => sq_nonneg _) fun F => by
        have hle := (l2Seq_summable v).sum_le_tsum (F.image fun k => idxNat S q (fiberIdxVal d k)) (fun _ _ => sq_nonneg _)
        rw [Finset.sum_image fun a _ b _ h => idxNat_inj hq h] at hle; exact hle)
  else 0

private lemma reindexFwdPt_coord (S : ℕ → Set (Fin 3 → ℝ)) (d : ℕ∞) (q : Fin 3 → ℝ) (v : L2Seq) (k : FiberIdx d) :
    fiberCoord d (reindexFwdPt S d q v) k = open Classical in if multFn S q = (d : ℝ≥0∞) then v (idxNat S q (fiberIdxVal d k)) else 0 := by
  classical dsimp only [reindexFwdPt]; split_ifs with hq <;> [exact fiberCoord_ofCoord d _ _ k; exact fiberCoord_zero d k]

private lemma reindexFwdPt_norm_le (S : ℕ → Set (Fin 3 → ℝ)) (d : ℕ∞) (q : Fin 3 → ℝ) (v : L2Seq) :
    ‖reindexFwdPt S d q v‖ ≤ ‖v‖ := by
  classical
  by_cases hq : multFn S q = (d : ℝ≥0∞)
  · have hsq : ENNReal.ofReal (‖reindexFwdPt S d q v‖ ^ 2) ≤ ENNReal.ofReal (‖v‖ ^ 2) := by
      rw [fiberHilb_norm_sq_eq_tsum, l2Seq_norm_sq_eq_tsum]; simp_rw [reindexFwdPt_coord, if_pos hq]
      exact ENNReal.tsum_comp_le_tsum_of_injective (idxNat_inj hq) (fun n => ENNReal.ofReal (‖v n‖ ^ 2))
    nlinarith [(ENNReal.ofReal_le_ofReal_iff (sq_nonneg ‖v‖)).mp hsq, norm_nonneg (reindexFwdPt S d q v), norm_nonneg v]
  · simp [reindexFwdPt, hq, norm_nonneg]

private lemma reindexBwdPt_tsum_eq (S : ℕ → Set (Fin 3 → ℝ)) (d : ℕ∞) {q : Fin 3 → ℝ} (hq : multFn S q = (d : ℝ≥0∞))
    (w : FiberHilb d) :
    ∑' n : ℕ, ENNReal.ofReal (‖open Classical in if hm : q ∈ S n then fiberCoord d w (fiberIdxOfNat d (cntNat S q n) (cntNat_lt_of_multFn_eq hq hm)) else 0‖ ^ 2) =
      ENNReal.ofReal (‖w‖ ^ 2) := by
  classical
  rw [fiberHilb_norm_sq_eq_tsum d w]
  let f : FiberIdx d → ℕ := fun k => idxNat S q (fiberIdxVal d k)
  have hfinj : Function.Injective f := idxNat_inj hq
  let term : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (‖if hm : q ∈ S n then fiberCoord d w (fiberIdxOfNat d (cntNat S q n) (cntNat_lt_of_multFn_eq hq hm)) else 0‖ ^ 2)
  have hzero : ∀ n ∉ Set.range f, term n = 0 := fun n hn => by
    by_cases hm : q ∈ S n
    · exact absurd ⟨fiberIdxOfNat d (cntNat S q n) (cntNat_lt_of_multFn_eq hq hm), by dsimp [f]; rw [fiberIdxVal_ofNat, idxNat_cntNat hm]⟩ hn
    · simp [term, hm]
  change ∑' n : ℕ, term n = _
  rw [← tsum_subtype_eq_of_support_subset (s := Set.range f) (fun n hn => by by_contra hnr; exact hn (hzero n hnr)),
    tsum_range term hfinj]
  refine tsum_congr fun k => ?_; dsimp only [term, f]; rw [dif_pos (idxNat_mem hq k)]; congr 4
  exact (by simp_rw [cntNat_idxNat hq k]; exact fiberIdxOfNat_val d k : fiberIdxOfNat d (cntNat S q (idxNat S q (fiberIdxVal d k))) _ = k)

private def reindexBwdPt (S : ℕ → Set (Fin 3 → ℝ)) (d : ℕ∞) (q : Fin 3 → ℝ) (w : FiberHilb d) : L2Seq := by
  classical
  exact if hq : multFn S q = (d : ℝ≥0∞) then
    ⟨fun n => if hm : q ∈ S n then fiberCoord d w (fiberIdxOfNat d (cntNat S q n) (cntNat_lt_of_multFn_eq hq hm)) else 0,
     (memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)).mpr (by
       simpa using summable_of_ennreal_tsum_lt_top (fun _ => sq_nonneg _) (by
         simpa only using (reindexBwdPt_tsum_eq S d hq w).trans_lt ENNReal.ofReal_lt_top))⟩
  else 0

private lemma reindexBwdPt_apply (S : ℕ → Set (Fin 3 → ℝ)) (d : ℕ∞) {q : Fin 3 → ℝ} (hq : multFn S q = (d : ℝ≥0∞))
    (w : FiberHilb d) (n : ℕ) :
    (reindexBwdPt S d q w) n = open Classical in if hm : q ∈ S n then fiberCoord d w (fiberIdxOfNat d (cntNat S q n) (cntNat_lt_of_multFn_eq hq hm)) else 0 := by
  classical simp [reindexBwdPt, hq]

private lemma reindexBwdPt_norm (S : ℕ → Set (Fin 3 → ℝ)) (d : ℕ∞) {q : Fin 3 → ℝ} (hq : multFn S q = (d : ℝ≥0∞))
    (w : FiberHilb d) : ‖reindexBwdPt S d q w‖ = ‖w‖ := by
  classical
  have hsq : ENNReal.ofReal (‖reindexBwdPt S d q w‖ ^ 2) = ENNReal.ofReal (‖w‖ ^ 2) := by
    rw [l2Seq_norm_sq_eq_tsum]; simp_rw [reindexBwdPt_apply S d hq w]; exact reindexBwdPt_tsum_eq S d hq w
  have h2 := (ENNReal.ofReal_eq_ofReal_iff (sq_nonneg _) (sq_nonneg _)).mp hsq
  nlinarith [norm_nonneg (reindexBwdPt S d q w), norm_nonneg w]

private lemma reindexFwdPt_bwdPt (S : ℕ → Set (Fin 3 → ℝ)) (d : ℕ∞) {q : Fin 3 → ℝ} (hq : multFn S q = (d : ℝ≥0∞))
    (w : FiberHilb d) : reindexFwdPt S d q (reindexBwdPt S d q w) = w :=
  fiberHilb_ext d fun k => by
    classical rw [reindexFwdPt_coord, if_pos hq, reindexBwdPt_apply S d hq w, dif_pos (idxNat_mem hq k)]
    congr 1; simp_rw [cntNat_idxNat hq k]; exact fiberIdxOfNat_val d k

private lemma reindexBwdPt_fwdPt (S : ℕ → Set (Fin 3 → ℝ)) (d : ℕ∞) {q : Fin 3 → ℝ} (hq : multFn S q = (d : ℝ≥0∞))
    (v : L2Seq) (n : ℕ) : (reindexBwdPt S d q (reindexFwdPt S d q v)) n = open Classical in if q ∈ S n then v n else 0 := by
  classical rw [reindexBwdPt_apply S d hq]
  by_cases hm : q ∈ S n
  · rw [dif_pos hm, if_pos hm, reindexFwdPt_coord, if_pos hq, fiberIdxVal_ofNat, idxNat_cntNat hm]
  · rw [dif_neg hm, if_neg hm]

private lemma reindexFwd_memLp {μ : Measure (Fin 3 → ℝ)} (S : ℕ → Set (Fin 3 → ℝ)) (hSm : ∀ n, MeasurableSet (S n))
    (d : ℕ∞) (φ : Lp L2Seq 2 μ) : MemLp (fun q => reindexFwdPt S d q ((Lp.aestronglyMeasurable φ).mk φ q)) 2 μ := by
  classical
  let φm := (Lp.aestronglyMeasurable φ).mk φ
  have hcoord (m : ℕ) : Measurable fun q => (φm q) m := by
    rw [show (fun q => (φm q) m) = fun q => ⟪lp.single (E := fun _ : ℕ => ℂ) 2 m (1 : ℂ), φm q⟫_ℂ from funext fun q => by rw [lp.inner_single_left]; simp]
    exact ((innerSL ℂ (lp.single (E := fun _ : ℕ => ℂ) 2 m (1 : ℂ))).continuous.comp_stronglyMeasurable (Lp.aestronglyMeasurable φ).stronglyMeasurable_mk).measurable
  have hsm : StronglyMeasurable fun q => reindexFwdPt S d q (φm q) := stronglyMeasurable_fiberHilb_of_coord d fun k => by
    simp_rw [reindexFwdPt_coord]
    have heq : (fun q => if multFn S q = (d : ℝ≥0∞) then (φm q) (idxNat S q (fiberIdxVal d k)) else 0) =
        fun q => if multFn S q = (d : ℝ≥0∞) then (φm q) (if multFn S q = (d : ℝ≥0∞) then idxNat S q (fiberIdxVal d k) else 0) else 0 :=
      funext fun q => by by_cases hq : multFn S q = (d : ℝ≥0∞) <;> simp [hq]
    rw [heq]; exact Measurable.ite ((measurable_multFn hSm) (measurableSet_singleton _)) (measurable_eval_nat (measurable_idxNat_on hSm d k) hcoord) measurable_const
  exact ⟨hsm.aestronglyMeasurable, (eLpNorm_mono_ae ((Lp.aestronglyMeasurable φ).ae_eq_mk.mono fun q hq => by rw [hq]; exact reindexFwdPt_norm_le S d q _)).trans_lt (Lp.eLpNorm_lt_top φ)⟩

private lemma reindexBwd_memLp {μ : Measure (Fin 3 → ℝ)} (S : ℕ → Set (Fin 3 → ℝ)) (hSm : ∀ n, MeasurableSet (S n))
    (d : ℕ∞) (hmult : ∀ᵐ q ∂μ, multFn S q = (d : ℝ≥0∞)) (ψ : Lp (FiberHilb d) 2 μ) :
    MemLp (fun q => reindexBwdPt S d q ((Lp.aestronglyMeasurable ψ).mk ψ q)) 2 μ := by
  classical
  let ψm := (Lp.aestronglyMeasurable ψ).mk ψ
  have hcoord (k : ℕ) : Measurable fun q => if hk : (k : ℝ≥0∞) < (d : ℝ≥0∞) then fiberCoord d (ψm q) (fiberIdxOfNat d k hk) else 0 := by
    by_cases hk : (k : ℝ≥0∞) < (d : ℝ≥0∞)
    · simp only [hk, ↓reduceDIte]
      rw [show (fun q => fiberCoord d (ψm q) (fiberIdxOfNat d k hk)) = fun q => ⟪fiberBasis d (fiberIdxOfNat d k hk), ψm q⟫_ℂ from funext fun q => (inner_fiberBasis_left d _ _).symm]
      exact ((innerSL ℂ (fiberBasis d (fiberIdxOfNat d k hk))).continuous.comp_stronglyMeasurable (Lp.aestronglyMeasurable ψ).stronglyMeasurable_mk).measurable
    · simp only [hk, ↓reduceDIte]; exact measurable_const
  have hsm : StronglyMeasurable fun q => reindexBwdPt S d q (ψm q) := stronglyMeasurable_fiberHilb_of_coord ⊤ fun n : ℕ => by
    change Measurable fun q => (reindexBwdPt S d q (ψm q)) n
    have heq : (fun q => (reindexBwdPt S d q (ψm q)) n) =
        fun q => if multFn S q = (d : ℝ≥0∞) then if q ∈ S n then (if hk : (cntNat S q n : ℝ≥0∞) < (d : ℝ≥0∞) then fiberCoord d (ψm q) (fiberIdxOfNat d (cntNat S q n) hk) else 0) else 0 else 0 := by
      ext q; by_cases hq : multFn S q = (d : ℝ≥0∞)
      · rw [reindexBwdPt_apply S d hq, if_pos hq]; by_cases hm : q ∈ S n <;> simp [hm, cntNat_lt_of_multFn_eq hq]
      · simp [reindexBwdPt, hq]
    rw [heq]
    exact Measurable.ite ((measurable_multFn hSm) (measurableSet_singleton _))
      (Measurable.ite (hSm n) (measurable_eval_nat (measurable_cntNat hSm n) hcoord) measurable_const) measurable_const
  exact ⟨hsm.aestronglyMeasurable, (eLpNorm_mono_ae ((hmult.and (Lp.aestronglyMeasurable ψ).ae_eq_mk).mono fun q ⟨hq, hψ⟩ => by
    rw [hψ, reindexBwdPt_norm S d hq])).trans_lt (Lp.eLpNorm_lt_top ψ)⟩

/-- Compresses a constant-multiplicity `L2Seq` embedding into a constant-rank unitary equivalence
`W : H ≃ₗᵢ[ℂ] Lp (FiberHilb d) 2 μ` intertwining `P.E s` with `indMulOp`. -/
theorem exists_constant_rank_fiber_equiv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μ : Measure (Fin 3 → ℝ)} {P : MomentumPVM H} {chart : (Fin 3 → ℝ) → Momentum} (hchart : Measurable chart)
    {S : ℕ → Set (Fin 3 → ℝ)} (hSm : ∀ n, MeasurableSet (S n)) (d : ℕ∞) (hmult : ∀ᵐ q ∂μ, multFn S q = (d : ℝ≥0∞))
    (W₀ : H →ₗᵢ[ℂ] Lp L2Seq 2 μ) (W₀_inv : Lp L2Seq 2 μ →L[ℂ] H)
    (hWW : ∀ φ, W₀ (W₀_inv φ) = projSupportOp S hSm φ) (hW_inv : ∀ ψ, W₀_inv (W₀ ψ) = ψ)
    (hW_P : ∀ s, MeasurableSet s → W₀.toContinuousLinearMap ∘L P.E s = indMulOp (E := L2Seq) μ (chart ⁻¹' s) ∘L W₀.toContinuousLinearMap) :
    ∃ W : H ≃ₗᵢ[ℂ] Lp (FiberHilb d) 2 μ,
      ∀ s, MeasurableSet s → W.toLinearIsometry.toContinuousLinearMap ∘L P.E s =
        indMulOp (E := FiberHilb d) μ (chart ⁻¹' s) ∘L W.toLinearIsometry.toContinuousLinearMap := by
  classical
  let FwdLM : Lp L2Seq 2 μ →ₗ[ℂ] Lp (FiberHilb d) 2 μ :=
    { toFun := fun φ => (reindexFwd_memLp S hSm d φ).toLp _
      map_add' := fun φ₁ φ₂ => Lp.ext (by
        filter_upwards [(reindexFwd_memLp S hSm d (φ₁ + φ₂)).coeFn_toLp, Lp.coeFn_add ((reindexFwd_memLp S hSm d φ₁).toLp _) ((reindexFwd_memLp S hSm d φ₂).toLp _),
          (reindexFwd_memLp S hSm d φ₁).coeFn_toLp, (reindexFwd_memLp S hSm d φ₂).coeFn_toLp,
          (Lp.aestronglyMeasurable (φ₁ + φ₂)).ae_eq_mk, Lp.coeFn_add φ₁ φ₂, (Lp.aestronglyMeasurable φ₁).ae_eq_mk, (Lp.aestronglyMeasurable φ₂).ae_eq_mk] with q h1 h2 h3 h4 ha hb hc hd
        rw [h1, h2, Pi.add_apply, h3, h4]; refine fiberHilb_ext d fun k => ?_
        rw [fiberCoord_add, reindexFwdPt_coord, reindexFwdPt_coord, reindexFwdPt_coord, ← ha, hb, Pi.add_apply, hc, hd, lp.coeFn_add, Pi.add_apply]; split_ifs <;> simp)
      map_smul' := fun c φ => Lp.ext (by
        filter_upwards [(reindexFwd_memLp S hSm d (c • φ)).coeFn_toLp, Lp.coeFn_smul c ((reindexFwd_memLp S hSm d φ).toLp _), (reindexFwd_memLp S hSm d φ).coeFn_toLp,
          (Lp.aestronglyMeasurable (c • φ)).ae_eq_mk, Lp.coeFn_smul c φ, (Lp.aestronglyMeasurable φ).ae_eq_mk] with q h1 h2 h3 ha hb hc
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]; refine fiberHilb_ext d fun k => ?_
        rw [fiberCoord_smul, reindexFwdPt_coord, reindexFwdPt_coord, ← ha, hb, Pi.smul_apply, hc, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]; split_ifs <;> simp) }
  let BwdLM : Lp (FiberHilb d) 2 μ →ₗ[ℂ] Lp L2Seq 2 μ :=
    { toFun := fun ψ => (reindexBwd_memLp S hSm d hmult ψ).toLp _
      map_add' := fun ψ₁ ψ₂ => Lp.ext (by
        filter_upwards [hmult, (reindexBwd_memLp S hSm d hmult (ψ₁ + ψ₂)).coeFn_toLp, Lp.coeFn_add ((reindexBwd_memLp S hSm d hmult ψ₁).toLp _) ((reindexBwd_memLp S hSm d hmult ψ₂).toLp _),
          (reindexBwd_memLp S hSm d hmult ψ₁).coeFn_toLp, (reindexBwd_memLp S hSm d hmult ψ₂).coeFn_toLp,
          (Lp.aestronglyMeasurable (ψ₁ + ψ₂)).ae_eq_mk, Lp.coeFn_add ψ₁ ψ₂, (Lp.aestronglyMeasurable ψ₁).ae_eq_mk, (Lp.aestronglyMeasurable ψ₂).ae_eq_mk] with q hq h1 h2 h3 h4 ha hb hc hd
        rw [h1, h2, Pi.add_apply, h3, h4]; refine lp.ext (funext fun n => ?_)
        rw [lp.coeFn_add, Pi.add_apply, reindexBwdPt_apply S d hq, reindexBwdPt_apply S d hq, reindexBwdPt_apply S d hq, ← ha, hb, Pi.add_apply, hc, hd]
        split_ifs with hm <;> [exact fiberCoord_add d _ _ _; simp])
      map_smul' := fun c ψ => Lp.ext (by
        filter_upwards [hmult, (reindexBwd_memLp S hSm d hmult (c • ψ)).coeFn_toLp, Lp.coeFn_smul c ((reindexBwd_memLp S hSm d hmult ψ).toLp _),
          (reindexBwd_memLp S hSm d hmult ψ).coeFn_toLp, (Lp.aestronglyMeasurable (c • ψ)).ae_eq_mk, Lp.coeFn_smul c ψ, (Lp.aestronglyMeasurable ψ).ae_eq_mk] with q hq h1 h2 h3 ha hb hc
        rw [h1, RingHom.id_apply, h2, Pi.smul_apply, h3]; refine lp.ext (funext fun n => ?_)
        rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, reindexBwdPt_apply S d hq, reindexBwdPt_apply S d hq, ← ha, hb, Pi.smul_apply, hc]
        split_ifs with hm <;> [exact fiberCoord_smul d c _ _; simp]) }
  have hFB (ψ : Lp (FiberHilb d) 2 μ) : FwdLM (BwdLM ψ) = ψ := Lp.ext (by
    filter_upwards [hmult, (reindexFwd_memLp S hSm d (BwdLM ψ)).coeFn_toLp, (Lp.aestronglyMeasurable (BwdLM ψ)).ae_eq_mk,
      (reindexBwd_memLp S hSm d hmult ψ).coeFn_toLp, (Lp.aestronglyMeasurable ψ).ae_eq_mk] with q hq h1 h2 h3 h4
    have h3' : (BwdLM ψ) q = reindexBwdPt S d q ((Lp.aestronglyMeasurable ψ).mk ψ q) := h3
    change ((reindexFwd_memLp S hSm d (BwdLM ψ)).toLp _) q = ψ q; rw [h1, ← h2, h3', reindexFwdPt_bwdPt S d hq, ← h4])
  have hBF (φ : Lp L2Seq 2 μ) : BwdLM (FwdLM φ) = projSupportOp S hSm φ := Lp.ext (by
    filter_upwards [hmult, (reindexBwd_memLp S hSm d hmult (FwdLM φ)).coeFn_toLp, (Lp.aestronglyMeasurable (FwdLM φ)).ae_eq_mk,
      (reindexFwd_memLp S hSm d φ).coeFn_toLp, (Lp.aestronglyMeasurable φ).ae_eq_mk, projSupportOp_coeFn S hSm φ] with q hq h1 h2 h3 h4 h5
    have h3' : (FwdLM φ) q = reindexFwdPt S d q ((Lp.aestronglyMeasurable φ).mk φ q) := h3
    refine lp.ext (funext fun n => ?_); change ((reindexBwd_memLp S hSm d hmult (FwdLM φ)).toLp _ q) n = _
    rw [h1, ← h2, h3', reindexBwdPt_fwdPt S d hq, h5 n, h4])
  have hBwd_norm (ψ : Lp (FiberHilb d) 2 μ) : ‖BwdLM ψ‖ = ‖ψ‖ := by
    change ‖(reindexBwd_memLp S hSm d hmult ψ).toLp _‖ = ‖ψ‖; rw [Lp.norm_toLp, Lp.norm_def]; congr 1
    exact eLpNorm_congr_norm_ae ((hmult.and (Lp.aestronglyMeasurable ψ).ae_eq_mk).mono fun q ⟨hq, hψ⟩ => by rw [reindexBwdPt_norm S d hq, ← hψ])
  let W : H ≃ₗᵢ[ℂ] Lp (FiberHilb d) 2 μ :=
    { toLinearEquiv := LinearEquiv.ofLinearMap (FwdLM.comp W₀.toLinearMap) (W₀_inv.toLinearMap.comp BwdLM)
        (LinearMap.ext fun ψ => by change FwdLM (W₀ (W₀_inv (BwdLM ψ))) = ψ; rw [hWW, ← hBF, hFB, hFB])
        (LinearMap.ext fun x => by change W₀_inv (BwdLM (FwdLM (W₀ x))) = x; rw [hBF, show projSupportOp S hSm (W₀ x) = W₀ x by rw [← hWW, hW_inv], hW_inv])
      norm_map' := fun x => by
        have h : BwdLM (FwdLM (W₀ x)) = W₀ x := by rw [hBF, ← hWW, hW_inv]
        change ‖FwdLM (W₀ x)‖ = ‖x‖; rw [← hBwd_norm, h, W₀.norm_map] }
  refine ⟨W, fun s hs => ContinuousLinearMap.ext fun x => Lp.ext ?_⟩
  have hW_E : W₀ (P.E s x) = indMulOp (E := L2Seq) μ (chart ⁻¹' s) (W₀ x) := congr_arg (fun L : H →L[ℂ] Lp L2Seq 2 μ => L x) (hW_P s hs)
  change (FwdLM (W₀ (P.E s x))) =ᵐ[μ] indMulOp (E := FiberHilb d) μ (chart ⁻¹' s) (FwdLM (W₀ x))
  rw [hW_E]
  filter_upwards [(reindexFwd_memLp S hSm d (indMulOp (E := L2Seq) μ (chart ⁻¹' s) (W₀ x))).coeFn_toLp,
    (Lp.aestronglyMeasurable (indMulOp (E := L2Seq) μ (chart ⁻¹' s) (W₀ x))).ae_eq_mk,
    indMulOp_coeFn (hchart hs) (W₀ x), indMulOp_coeFn (hchart hs) (FwdLM (W₀ x)),
    (reindexFwd_memLp S hSm d (W₀ x)).coeFn_toLp, (Lp.aestronglyMeasurable (W₀ x)).ae_eq_mk] with q h1 h2 h3 h4 h5 h6
  have h5' : (FwdLM (W₀ x)) q = reindexFwdPt S d q ((Lp.aestronglyMeasurable (W₀ x)).mk (W₀ x) q) := h5
  change ((reindexFwd_memLp S hSm d _).toLp _) q = _; rw [h1, ← h2, h3, h4]
  refine fiberHilb_ext d fun k => ?_; rw [reindexFwdPt_coord]
  by_cases hq : q ∈ chart ⁻¹' s
  · rw [Set.indicator_of_mem hq, Set.indicator_of_mem hq, h5', reindexFwdPt_coord, ← h6]
  · rw [Set.indicator_of_notMem hq, Set.indicator_of_notMem hq, fiberCoord_zero]; split_ifs <;> rfl

/-! ### Section 2: Complex Polarization & Pointwise Unitary Reconstruction -/

lemma clm_eq_zero_of_inner_self_zero_fiber {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (T : E →L[ℂ] E) (h : ∀ x : E, ⟪x, T x⟫_ℂ = 0) : T = 0 := by
  have hpol : ∀ x y : E, ⟪x, T y⟫_ℂ = 0 := fun x y => by
    have h1 := h (x + y); have h2 := h (x - y); have h3 := h (x + I • y); have h4 := h (x - I • y)
    simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      inner_smul_left, inner_smul_right, h x, h y, Complex.conj_I] at h1 h2 h3 h4
    have ha : ⟪x, T y⟫_ℂ + ⟪y, T x⟫_ℂ = 0 := by linear_combination (h1 - h2) / 2
    have hb : I * (⟪x, T y⟫_ℂ - ⟪y, T x⟫_ℂ) = 0 := by linear_combination (h3 - h4) / 2
    have hc : ⟪x, T y⟫_ℂ - ⟪y, T x⟫_ℂ = 0 := (mul_eq_zero.mp hb).resolve_left I_ne_zero
    linear_combination (ha + hc) / 2
  exact ContinuousLinearMap.ext fun y => inner_self_eq_zero.mp (hpol (T y) y)

/-- Constructs a unitary equivalence `FiberHilb d ≃ₗᵢ[ℂ] FiberHilb d` from orthonormal column
and row families `{g j}` and `{h i}` satisfying `⟪fiberBasis d i, g j⟫ = ⟪h i, fiberBasis d j⟫`. -/
def unitaryOfColumns (d : ℕ∞) [DecidableEq (FiberIdx d)] (g h : FiberIdx d → FiberHilb d)
    (hg : ∀ j j', ⟪g j, g j'⟫_ℂ = if j = j' then 1 else 0) (hh : ∀ i i', ⟪h i, h i'⟫_ℂ = if i = i' then 1 else 0)
    (hgh : ∀ i j, ⟪fiberBasis d i, g j⟫_ℂ = ⟪h i, fiberBasis d j⟫_ℂ) : FiberHilb d ≃ₗᵢ[ℂ] FiberHilb d := by
  have hsh (v : FiberHilb d) : Summable fun i => ‖⟪h i, v⟫_ℂ‖ ^ 2 := summable_of_sum_le (fun _ => sq_nonneg _) fun F => bessel_finset F (fun a _ b _ => hh a b) v
  have hsg (w : FiberHilb d) : Summable fun j => ‖⟪g j, w⟫_ℂ‖ ^ 2 := summable_of_sum_le (fun _ => sq_nonneg _) fun F => bessel_finset F (fun a _ b _ => hg a b) w
  let LLM : FiberHilb d →ₗ[ℂ] FiberHilb d :=
    { toFun := fun v => fiberHilbOfCoord d (fun i => ⟪h i, v⟫_ℂ) (hsh v)
      map_add' := fun v₁ v₂ => fiberHilb_ext d fun i => by rw [fiberCoord_add, fiberCoord_ofCoord, fiberCoord_ofCoord, fiberCoord_ofCoord, inner_add_right]
      map_smul' := fun c v => fiberHilb_ext d fun i => by rw [RingHom.id_apply, fiberCoord_smul, fiberCoord_ofCoord, fiberCoord_ofCoord, inner_smul_right] }
  let RLM : FiberHilb d →ₗ[ℂ] FiberHilb d :=
    { toFun := fun w => fiberHilbOfCoord d (fun j => ⟪g j, w⟫_ℂ) (hsg w)
      map_add' := fun w₁ w₂ => fiberHilb_ext d fun j => by rw [fiberCoord_add, fiberCoord_ofCoord, fiberCoord_ofCoord, fiberCoord_ofCoord, inner_add_right]
      map_smul' := fun c w => fiberHilb_ext d fun j => by rw [RingHom.id_apply, fiberCoord_smul, fiberCoord_ofCoord, fiberCoord_ofCoord, inner_smul_right] }
  have hLn (v : FiberHilb d) : ‖LLM v‖ ≤ ‖v‖ := norm_fiberHilbOfCoord_le d _ (hsh v) (norm_nonneg v) (Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) fun F => bessel_finset F (fun a _ b _ => hh a b) v)
  have hRn (w : FiberHilb d) : ‖RLM w‖ ≤ ‖w‖ := norm_fiberHilbOfCoord_le d _ (hsg w) (norm_nonneg w) (Real.tsum_le_of_sum_le (fun _ => sq_nonneg _) fun F => bessel_finset F (fun a _ b _ => hg a b) w)
  let L : FiberHilb d →L[ℂ] FiberHilb d := LLM.mkContinuous 1 fun v => by rw [one_mul]; exact hLn v
  let R : FiberHilb d →L[ℂ] FiberHilb d := RLM.mkContinuous 1 fun w => by rw [one_mul]; exact hRn w
  have hLcoord (v : FiberHilb d) (i : FiberIdx d) : fiberCoord d (L v) i = ⟪h i, v⟫_ℂ := fiberCoord_ofCoord d _ _ i
  have hRcoord (w : FiberHilb d) (j : FiberIdx d) : fiberCoord d (R w) j = ⟪g j, w⟫_ℂ := fiberCoord_ofCoord d _ _ j
  have hLb (j : FiberIdx d) : L (fiberBasis d j) = g j := fiberHilb_ext d fun i => by
    rw [hLcoord, ← hgh i j, inner_fiberBasis_left]
  have hRb (i : FiberIdx d) : R (fiberBasis d i) = h i := fiberHilb_ext d fun j => by
    rw [hRcoord, ← inner_conj_symm, hgh i j, inner_conj_symm, inner_fiberBasis_left]
  have hRL : R.comp L = ContinuousLinearMap.id ℂ (FiberHilb d) := fiberHilb_clm_ext d fun j => fiberHilb_ext d fun j' => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hLb j, hRcoord, hg j' j, ← inner_fiberBasis_left, fiberBasis_inner]; split_ifs <;> rfl
  have hLR : L.comp R = ContinuousLinearMap.id ℂ (FiberHilb d) := fiberHilb_clm_ext d fun i => fiberHilb_ext d fun i' => by
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, hRb i, hLcoord, hh i' i, ← inner_fiberBasis_left, fiberBasis_inner]; split_ifs <;> rfl
  exact
    { toLinearEquiv := LinearEquiv.ofLinearMap L.toLinearMap R.toLinearMap (LinearMap.ext fun w => congr_arg (fun T => T w) hLR) (LinearMap.ext fun v => congr_arg (fun T => T v) hRL)
      norm_map' := fun v => le_antisymm (hLn v) (by
        have hRLv : R (L v) = v := congr_arg (fun T => T v) hRL
        have hle := hRn (L v); change ‖R (L v)‖ ≤ ‖L v‖ at hle; rwa [hRLv] at hle) }

lemma unitaryOfColumns_coord (d : ℕ∞) [DecidableEq (FiberIdx d)] (g h : FiberIdx d → FiberHilb d)
    (hg : ∀ j j', ⟪g j, g j'⟫_ℂ = if j = j' then 1 else 0) (hh : ∀ i i', ⟪h i, h i'⟫_ℂ = if i = i' then 1 else 0)
    (hgh : ∀ i j, ⟪fiberBasis d i, g j⟫_ℂ = ⟪h i, fiberBasis d j⟫_ℂ) (v : FiberHilb d) (i : FiberIdx d) :
    fiberCoord d (unitaryOfColumns d g h hg hh hgh v) i = ⟪h i, v⟫_ℂ := by
  dsimp only [unitaryOfColumns]; exact fiberCoord_ofCoord d _ _ i

end
end EverythingIsALie.Spacetime.Wigner