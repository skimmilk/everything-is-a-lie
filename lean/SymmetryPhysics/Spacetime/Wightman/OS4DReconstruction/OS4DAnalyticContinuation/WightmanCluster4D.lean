/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

import SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation.WightmanPositivity4D

/-!
# Spacelike Cluster Property from Euclidean Spatial Clustering `(E4)`

Derives Minkowski spacelike clustering of `osWightmanDist E` directly from `(E4)`
`SatisfiesEuclideanCluster E` by constructing the limiting Minkowski Borchers-word vectors
inside `OSHilbert E`:

1. `osSpaceU_osWordState4D`: spatial-translation covariance `osSpaceU E a` on `osWordState4D`.
2. `osWordDeltaState4D` & `osWordLimitState4D`: double Cauchy limit (`ε → 0⁺`, then `δ → 0⁺`)
   in the complete OS Hilbert space `OSHilbert E`, satisfying exact Wightman inner products
   `⟪osWordLimitState4D E w₁, osWordLimitState4D E w₂⟫_ℂ = evalSchwingerList (osWightmanDist E) (scalarWordAdj w₁ ++ w₂)`
   and exact `osSpaceU E a` covariance.
3. `osSpaceU_cluster_all`: density lift of `SatisfiesEuclideanCluster E` to all `Φ₁, Φ₂ ∈ OSHilbert E`.
4. `osWightmanDist_spacelike_cluster`: Minkowski spacelike cluster factorization for all
   `n₁, n₂ : ℕ`, `f₁, f₂`, and unit spatial directions `v ∈ S²`.
-/

namespace SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation

open SymmetryPhysics.Spacetime.Symmetries SymmetryPhysics.Spacetime.Wigner
  SymmetryPhysics.Spacetime.WightmanTube SymmetryPhysics.Spacetime.Wightman
  SymmetryPhysics.Spacetime.Wightman.StandardReehSchlieder
  SymmetryPhysics.Spacetime.Wightman.SchwartzKernel
  SymmetryPhysics.Spacetime.Wightman.GeneralDynamicalCPT
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction
  SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DOrdered1975
open SymmetryPhysics.QFT2D.Phi42D
open Matrix MeasureTheory Filter Topology Metric Complex
open scoped BigOperators Classical InnerProductSpace

noncomputable section

/-! ### Spatial Translation Covariance on Regularized Word States -/

/-- Translate every test function in a scalar Borchers word by the pure spatial vector `euclidSpaceVec a`. -/
def spatialShiftWord (a : Fin 3 → ℝ) (w : ScalarWord) : ScalarWord :=
  w.map (euclidTransTestFn (euclidSpaceVec a))

lemma osSpaceU_osTupleState4D (E : OS1975SchwingerSystem4D) (a : Fin 3 → ℝ) (d : ℕ)
    (f : Fin (d + 1) → TestFn4D) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    osSpaceU1975 E a (osTupleState4D E d f ε hε δ) =
      osTupleState4D E d (fun k => euclidTransTestFn (euclidSpaceVec a) (f k)) ε hε δ := by
  unfold osTupleState4D
  change (osSpaceU1975 E a).toContinuousLinearMap (∫ x : Fin (d + 1) → Momentum, _) = _
  rw [← (osSpaceU1975 E a).toContinuousLinearMap.integral_comp_comm
    (integrable_osTupleState4D_integrand E d f hε hε1 hδ)]
  let shift : Fin (d + 1) → Momentum := fun _ => euclidSpaceVec a
  rw [← MeasureTheory.integral_sub_right_eq_self _ shift]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change osSpaceU1975 E a ((∏ k : Fin (d + 1), f k ((x - shift) k)) •
      regStateShift4D E d ε hε ((δ / 2 : ℂ) - I * ((x - shift) 0 0 : ℂ)) (fun b => (x - shift) 0 b.succ)
        (tupleTimeCoord δ (x - shift)) (tupleSpaceCoord (x - shift))) = _
  rw [map_smul]
  have hprod : (∏ k : Fin (d + 1), f k ((x - shift) k)) =
      ∏ k : Fin (d + 1), euclidTransTestFn (euclidSpaceVec a) (f k) (x k) :=
    Finset.prod_congr rfl fun k _ => (euclidTransTestFn_apply (euclidSpaceVec a) (f k) (x k)).symm
  rw [hprod]
  congr 1
  have h0 : (x - shift) 0 0 = x 0 0 := by simp [shift, euclidSpaceVec]
  have hsp : a + (fun b : Fin 3 => (x - shift) 0 b.succ) = fun b => x 0 b.succ := by
    ext b; fin_cases b <;> simp [shift, euclidSpaceVec]
  have ht : tupleTimeCoord δ (x - shift) = tupleTimeCoord δ x := by
    ext j; simp [tupleTimeCoord, shift, euclidSpaceVec]
  have hy : tupleSpaceCoord (x - shift) = tupleSpaceCoord x := by
    ext j b; simp only [tupleSpaceCoord, Pi.sub_apply, shift]; ring
  rw [h0, ht, hy]
  unfold regStateShift4D
  rw [← osHolT_comm_spaceU E (by simp; linarith) a, ← osSpaceU1975_add, hsp]

private lemma osTupleState4D_congr (E : OS1975SchwingerSystem4D) {d₁ d₂ : ℕ} (hd : d₁ = d₂)
    (f₁ : Fin (d₁ + 1) → TestFn4D) (f₂ : Fin (d₂ + 1) → TestFn4D)
    (hf : ∀ k : Fin (d₁ + 1), f₁ k = f₂ (k.cast (congrArg (· + 1) hd)))
    (ε : ℝ) (hε : 0 < ε) (δ : ℝ) :
    osTupleState4D E d₁ f₁ ε hε δ = osTupleState4D E d₂ f₂ ε hε δ := by
  subst hd; congr 1; exact funext hf

lemma osSpaceU_osWordState4D (E : OS1975SchwingerSystem4D) (a : Fin 3 → ℝ) (w : ScalarWord)
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) {δ : ℝ} (hδ : 0 < δ) :
    osSpaceU1975 E a (osWordState4D E w ε hε δ) =
      osWordState4D E (spatialShiftWord a w) ε hε δ := by
  cases w with
  | nil => simp [osWordState4D, spatialShiftWord, osSpaceU1975_vac]
  | cons f₀ rest =>
    simp only [osWordState4D, spatialShiftWord, List.map_cons]
    rw [osSpaceU_osTupleState4D E a rest.length _ hε hε1 hδ]
    refine osTupleState4D_congr E (List.length_map _).symm _ _ (fun k => ?_) ε hε δ
    cases k with
    | mk i hi =>
      cases i with
      | zero => rfl
      | succ j => simp only [Fin.cast_mk, List.getElem_cons_succ, List.getElem_map]

/-! ### Double Cauchy Limit in `OSHilbert E` -/

private lemma cauchySeq_of_inner_tendsto {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ψ : ℕ → H} {c : ℂ}
    (hlim : Tendsto (fun p : ℕ × ℕ => ⟪ψ p.1, ψ p.2⟫_ℂ) (atTop ×ˢ atTop) (𝓝 c)) :
    CauchySeq ψ := by
  have h1 : Tendsto (fun p : ℕ × ℕ => ⟪ψ p.1, ψ p.1⟫_ℂ) (atTop ×ˢ atTop) (𝓝 c) :=
    hlim.comp ((tendsto_fst.prodMk tendsto_fst))
  have h2 : Tendsto (fun p : ℕ × ℕ => ⟪ψ p.2, ψ p.1⟫_ℂ) (atTop ×ˢ atTop) (𝓝 c) :=
    hlim.comp ((tendsto_snd.prodMk tendsto_fst))
  have h3 : Tendsto (fun p : ℕ × ℕ => ⟪ψ p.2, ψ p.2⟫_ℂ) (atTop ×ˢ atTop) (𝓝 c) :=
    hlim.comp ((tendsto_snd.prodMk tendsto_snd))
  have hsq : Tendsto (fun p : ℕ × ℕ => ‖ψ p.1 - ψ p.2‖ ^ 2) (atTop ×ˢ atTop) (𝓝 0) := by
    have hcomb := ((Complex.continuous_re.tendsto _).comp (((h1.sub hlim).sub h2).add h3))
    have h0 : (c - c - c + c).re = 0 := by simp
    rw [h0] at hcomb
    refine hcomb.congr fun ⟨n, m⟩ => ?_
    have hn : (‖ψ n - ψ m‖ ^ 2 : ℝ) = (⟪ψ n - ψ m, ψ n - ψ m⟫_ℂ).re := by
      rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq]
    rw [hn, inner_sub_left, inner_sub_right, inner_sub_right]
    simp [sub_eq_add_neg]; ring
  rw [Metric.cauchySeq_iff]
  intro r hr
  have hlt := (tendsto_order.mp hsq).2 (r ^ 2) (sq_pos_of_pos hr)
  rw [Filter.eventually_prod_iff] at hlt
  obtain ⟨p₁, hp₁, p₂, hp₂, hsub⟩ := hlt
  rw [Filter.eventually_atTop] at hp₁ hp₂
  obtain ⟨N₁, hN₁⟩ := hp₁
  obtain ⟨N₂, hN₂⟩ := hp₂
  refine ⟨max N₁ N₂, fun n hn m hm => ?_⟩
  have hnm : ‖ψ n - ψ m‖ ^ 2 < r ^ 2 := hsub (hN₁ n ((le_max_left _ _).trans hn)) (hN₂ m ((le_max_right _ _).trans hm))
  rw [dist_eq_norm]
  nlinarith [norm_nonneg (ψ n - ψ m)]

private lemma inv_nat_pos (n : ℕ) : 0 < 1 / ((n : ℝ) + 1) := by positivity

private lemma inv_nat_le_one (n : ℕ) : 1 / ((n : ℝ) + 1) ≤ 1 := by
  rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]

private lemma tendsto_inv_nat : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

private lemma exists_osWordDeltaState4D (E : OS1975SchwingerSystem4D) (w : ScalarWord) {δ : ℝ} (hδ : 0 < δ) :
    ∃ Φ : OSHilbert1975 E, Tendsto (fun n : ℕ => osWordState4D E w (1 / ((n : ℝ) + 1)) (inv_nat_pos n) δ)
      atTop (𝓝 Φ) := by
  refine cauchySeq_tendsto_of_complete (cauchySeq_of_inner_tendsto (c := wordEtaPairing E w w hδ.le hδ.le) ?_)
  exact tendsto_inner_osWordState4D E w w hδ hδ
    (fun p : ℕ × ℕ => inv_nat_pos p.1) (fun p => inv_nat_le_one p.1)
    (fun p => inv_nat_pos p.2) (fun p => inv_nat_le_one p.2)
    (tendsto_inv_nat.comp tendsto_fst) (tendsto_inv_nat.comp tendsto_snd)

/-- Intermediate `ε → 0⁺` limit state in `OSHilbert1975 E` for a Borchers word `w` at imaginary shift `δ > 0`. -/
def osWordDeltaState4D (E : OS1975SchwingerSystem4D) (w : ScalarWord) {δ : ℝ} (hδ : 0 < δ) : OSHilbert1975 E :=
  Classical.choose (exists_osWordDeltaState4D E w hδ)

private lemma tendsto_osWordDeltaState4D (E : OS1975SchwingerSystem4D) (w : ScalarWord) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun n : ℕ => osWordState4D E w (1 / ((n : ℝ) + 1)) (inv_nat_pos n) δ)
      atTop (𝓝 (osWordDeltaState4D E w hδ)) :=
  Classical.choose_spec (exists_osWordDeltaState4D E w hδ)

private lemma inner_osWordDeltaState4D (E : OS1975SchwingerSystem4D) (w₁ w₂ : ScalarWord)
    {δ₁ δ₂ : ℝ} (hδ₁ : 0 < δ₁) (hδ₂ : 0 < δ₂) :
    ⟪osWordDeltaState4D E w₁ hδ₁, osWordDeltaState4D E w₂ hδ₂⟫_ℂ =
      wordEtaPairing E w₁ w₂ hδ₁.le hδ₂.le := by
  have h1 := (tendsto_osWordDeltaState4D E w₁ hδ₁).inner (𝕜 := ℂ) (tendsto_osWordDeltaState4D E w₂ hδ₂)
  have h2 := tendsto_inner_osWordState4D E w₁ w₂ hδ₁ hδ₂
    inv_nat_pos inv_nat_le_one inv_nat_pos inv_nat_le_one tendsto_inv_nat tendsto_inv_nat
  exact tendsto_nhds_unique h1 h2

private lemma osSpaceU_osWordDeltaState4D (E : OS1975SchwingerSystem4D) (a : Fin 3 → ℝ) (w : ScalarWord)
    {δ : ℝ} (hδ : 0 < δ) :
    osSpaceU1975 E a (osWordDeltaState4D E w hδ) = osWordDeltaState4D E (spatialShiftWord a w) hδ := by
  have h1 := ((osSpaceU1975 E a).continuous.tendsto _).comp (tendsto_osWordDeltaState4D E w hδ)
  have h2 := tendsto_osWordDeltaState4D E (spatialShiftWord a w) hδ
  refine tendsto_nhds_unique (h1.congr fun n => ?_) h2
  exact osSpaceU_osWordState4D E a w (inv_nat_pos n) (inv_nat_le_one n) hδ

private lemma osWordDeltaState4D_nil (E : OS1975SchwingerSystem4D) {δ : ℝ} (hδ : 0 < δ) :
    osWordDeltaState4D E [] hδ = osVac1975 E :=
  tendsto_nhds_unique (tendsto_osWordDeltaState4D E [] hδ) tendsto_const_nhds

private lemma exists_osWordLimitState4D (E : OS1975SchwingerSystem4D) (w : ScalarWord) :
    ∃ Φ : OSHilbert1975 E, Tendsto (fun k : ℕ => osWordDeltaState4D E w (inv_nat_pos k)) atTop (𝓝 Φ) := by
  refine cauchySeq_tendsto_of_complete
    (cauchySeq_of_inner_tendsto (c := evalSchwingerList (osWightmanDist E) (scalarWordAdj w ++ w)) ?_)
  have h1 := tendsto_wordEtaPairing_zero E w w
    (fun p : ℕ × ℕ => (inv_nat_pos p.1).le) (fun p => (inv_nat_pos p.2).le)
    (tendsto_inv_nat.comp tendsto_fst) (tendsto_inv_nat.comp tendsto_snd)
  exact h1.congr fun ⟨k, l⟩ => (inner_osWordDeltaState4D E w w (inv_nat_pos k) (inv_nat_pos l)).symm

/-- Limiting Minkowski Borchers-word state in `OSHilbert1975 E` (double limit `ε → 0⁺`, `δ → 0⁺`). -/
def osWordLimitState4D (E : OS1975SchwingerSystem4D) (w : ScalarWord) : OSHilbert1975 E :=
  Classical.choose (exists_osWordLimitState4D E w)

private lemma tendsto_osWordLimitState4D (E : OS1975SchwingerSystem4D) (w : ScalarWord) :
    Tendsto (fun k : ℕ => osWordDeltaState4D E w (inv_nat_pos k)) atTop (𝓝 (osWordLimitState4D E w)) :=
  Classical.choose_spec (exists_osWordLimitState4D E w)

theorem inner_osWordLimitState4D (E : OS1975SchwingerSystem4D) (w₁ w₂ : ScalarWord) :
    ⟪osWordLimitState4D E w₁, osWordLimitState4D E w₂⟫_ℂ =
      evalSchwingerList (osWightmanDist E) (scalarWordAdj w₁ ++ w₂) := by
  have h1 := (tendsto_osWordLimitState4D E w₁).inner (𝕜 := ℂ) (tendsto_osWordLimitState4D E w₂)
  have h2 := (tendsto_wordEtaPairing_zero E w₁ w₂
    (fun k => (inv_nat_pos k).le) (fun k => (inv_nat_pos k).le) tendsto_inv_nat tendsto_inv_nat).congr
      fun k => (inner_osWordDeltaState4D E w₁ w₂ (inv_nat_pos k) (inv_nat_pos k)).symm
  exact tendsto_nhds_unique h1 h2

theorem osSpaceU_osWordLimitState4D (E : OS1975SchwingerSystem4D) (a : Fin 3 → ℝ) (w : ScalarWord) :
    osSpaceU1975 E a (osWordLimitState4D E w) = osWordLimitState4D E (spatialShiftWord a w) := by
  have h1 := ((osSpaceU1975 E a).continuous.tendsto _).comp (tendsto_osWordLimitState4D E w)
  have h2 := tendsto_osWordLimitState4D E (spatialShiftWord a w)
  exact tendsto_nhds_unique (h1.congr fun k => osSpaceU_osWordDeltaState4D E a w (inv_nat_pos k)) h2

theorem osWordLimitState4D_nil (E : OS1975SchwingerSystem4D) : osWordLimitState4D E [] = osVac1975 E :=
  tendsto_nhds_unique (tendsto_osWordLimitState4D E [])
    (tendsto_const_nhds.congr fun k => (osWordDeltaState4D_nil E (inv_nat_pos k)).symm)

/-! ### Density Lift of `(E4)` Euclidean Clustering and Minkowski Spacelike Clustering -/

/-- Density lift of `(E4)` `SatisfiesEuclideanCluster1975 E` to ALL vectors `Φ₁, Φ₂ ∈ OSHilbert1975 E`. -/
theorem osSpaceU_cluster_all (E : OS1975SchwingerSystem4D) (hclust : SatisfiesEuclideanCluster1975 E)
    (Φ₁ Φ₂ : OSHilbert1975 E) (v : Fin 3 → ℝ) (hv : IsUnitSpatialVec v) :
    Tendsto (fun r : ℝ => ⟪Φ₁, osSpaceU1975 E (r • v) Φ₂⟫_ℂ) atTop
      (𝓝 (⟪Φ₁, osVac1975 E⟫_ℂ * ⟪osVac1975 E, Φ₂⟫_ℂ)) := by
  have hsingle (w₁ w₂ : OrderedOSWord) :
      Tendsto (fun r : ℝ => ⟪osEmbed1975 E (osWordSingle1975 w₁),
          osSpaceU1975 E (r • v) (osEmbed1975 E (osWordSingle1975 w₂))⟫_ℂ)
        atTop (𝓝 (⟪osEmbed1975 E (osWordSingle1975 w₁), osVac1975 E⟫_ℂ *
          ⟪osVac1975 E, osEmbed1975 E (osWordSingle1975 w₂)⟫_ℂ)) := by
    let n₁ := w₁.1.length
    let n₂ := w₂.1.length
    let f₁ : Fin n₁ → TestFn4D := fun i => thetaTestFn (w₁.1[n₁ - 1 - i.1]'(by omega)).1
    let f₂ : Fin n₂ → TestFn4D := fun j => (w₂.1[j.1]).1
    have hlen1 : (osWordReflect w₁.1 ++ orderedNil.1.map Subtype.val).length = n₁ := by
      simp [osWordReflect, orderedNil, n₁]
    have hpt1 : ∀ i : Fin (osWordReflect w₁.1 ++ orderedNil.1.map Subtype.val).length,
        (osWordReflect w₁.1 ++ orderedNil.1.map Subtype.val)[i.1] = f₁ (i.cast hlen1) := fun i => by
      simp only [orderedNil, List.map_nil, List.append_nil, osWordReflect, List.getElem_map,
        List.getElem_reverse, f₁, n₁]; rfl
    have hf₁ : prodSchwartz f₁ ∈ ZeroAtCoincidences n₁ :=
      prodSchwartz_mem_zeroAtCoincidences_of_len_eq hlen1
        (orderedReflectAppend_mem_zeroAtCoincidences w₁ orderedNil) hpt1
    have hlen2 : (osWordReflect orderedNil.1 ++ w₂.1.map Subtype.val).length = n₂ := by
      simp [osWordReflect, orderedNil, n₂]
    have hpt2 : ∀ j : Fin (osWordReflect orderedNil.1 ++ w₂.1.map Subtype.val).length,
        (osWordReflect orderedNil.1 ++ w₂.1.map Subtype.val)[j.1] = f₂ (j.cast hlen2) := fun j => by
      simp only [orderedNil, osWordReflect, List.reverse_nil, List.map_nil, List.nil_append,
        List.getElem_map, f₂]; rfl
    have hf₂ : prodSchwartz f₂ ∈ ZeroAtCoincidences n₂ :=
      prodSchwartz_mem_zeroAtCoincidences_of_len_eq hlen2
        (orderedReflectAppend_mem_zeroAtCoincidences orderedNil w₂) hpt2
    have hvac1 : ⟪osEmbed1975 E (osWordSingle1975 w₁), osVac1975 E⟫_ℂ = E.S n₁ ⟨prodSchwartz f₁, hf₁⟩ := by
      simp only [osVac1975, osWordSingle1975, osEmbed1975_inner, osInner1975_single_single, star_one, one_mul]
      exact evalS0List_eq_of_len_eq E.S hlen1 _ f₁ _ hf₁ hpt1
    have hvac2 : ⟪osVac1975 E, osEmbed1975 E (osWordSingle1975 w₂)⟫_ℂ = E.S n₂ ⟨prodSchwartz f₂, hf₂⟩ := by
      simp only [osVac1975, osWordSingle1975, osEmbed1975_inner, osInner1975_single_single, star_one, one_mul]
      exact evalS0List_eq_of_len_eq E.S hlen2 _ f₂ _ hf₂ hpt2
    have hlen_r (r : ℝ) : (osWordReflect w₁.1 ++ (orderedShiftSpace (r • v) w₂).1.map Subtype.val).length = n₁ + n₂ := by
      simp [osWordReflect, orderedShiftSpace, n₁, n₂]
    have hpt_r (r : ℝ) : ∀ i : Fin (osWordReflect w₁.1 ++ (orderedShiftSpace (r • v) w₂).1.map Subtype.val).length,
        (osWordReflect w₁.1 ++ (orderedShiftSpace (r • v) w₂).1.map Subtype.val)[i.1] =
          (Fin.append f₁ (fun j => euclidTransTestFn (spatialShift r v) (f₂ j))) (i.cast (hlen_r r)) := fun i => by
      by_cases hi : i.1 < n₁
      · have hlu : i.1 < (osWordReflect w₁.1).length := by simp [osWordReflect]; exact hi
        rw [List.getElem_append_left hlu, show i.cast (hlen_r r) = Fin.castAdd n₂ ⟨i.1, hi⟩ from Fin.ext rfl,
          Fin.append_left]
        simp [osWordReflect, f₁, n₁]
      · have hge : (osWordReflect w₁.1).length ≤ i.1 := by simp [osWordReflect]; omega
        have hi_lt : i.1 < n₁ + n₂ := (hlen_r r) ▸ i.2
        rw [List.getElem_append_right hge,
          show i.cast (hlen_r r) = Fin.natAdd n₁ ⟨i.1 - n₁, by omega⟩ from Fin.ext (by simp; omega),
          Fin.append_right]
        have hlr : (osWordReflect w₁.1).length = n₁ := by simp [osWordReflect, n₁]
        simp only [List.getElem_map, hlr, orderedShiftSpace, posShiftSpace, f₂]
        exact congrArg (fun a => euclidTransTestFn a (w₂.1[i.1 - n₁]'(by omega)).1)
          (by ext μ; fin_cases μ <;> simp [euclidSpaceVec, spatialShift])
    have hsep (r : ℝ) : prodSchwartz (Fin.append f₁
        (fun j => euclidTransTestFn (spatialShift r v) (f₂ j))) ∈ ZeroAtCoincidences (n₁ + n₂) :=
      prodSchwartz_mem_zeroAtCoincidences_of_len_eq (hlen_r r)
        (orderedReflectAppend_mem_zeroAtCoincidences w₁ (orderedShiftSpace (r • v) w₂)) (hpt_r r)
    have heq (r : ℝ) : ⟪osEmbed1975 E (osWordSingle1975 w₁),
          osSpaceU1975 E (r • v) (osEmbed1975 E (osWordSingle1975 w₂))⟫_ℂ =
        E.S (n₁ + n₂) ⟨prodSchwartz (Fin.append f₁
          (fun j => euclidTransTestFn (spatialShift r v) (f₂ j))), hsep r⟩ := by
      simp only [osSpaceU1975_embed, osWordSingle1975, osSpaceAlgAct1975_single, osEmbed1975_inner,
        osInner1975_single_single, star_one, one_mul]
      exact evalS0List_eq_of_len_eq E.S (hlen_r r) _ _ _ (hsep r) (hpt_r r)
    rw [hvac1, hvac2]; simp_rw [heq]
    exact hclust f₁ f₂ hf₁ hf₂ v hv hsep
  have halg (x y : OrderedBorchersAlg) :
      Tendsto (fun r : ℝ => ⟪osEmbed1975 E x, osSpaceU1975 E (r • v) (osEmbed1975 E y)⟫_ℂ) atTop
        (𝓝 (⟪osEmbed1975 E x, osVac1975 E⟫_ℂ * ⟪osVac1975 E, osEmbed1975 E y⟫_ℂ)) := by
    induction x using Finsupp.induction_linear with
    | zero => simp
    | add x₁ x₂ ih₁ ih₂ =>
      simp only [map_add, inner_add_left, add_mul]
      exact ih₁.add ih₂
    | single w₁ c₁ =>
      induction y using Finsupp.induction_linear with
      | zero => simp
      | add y₁ y₂ ih₁ ih₂ =>
        simp only [map_add, inner_add_right, mul_add]
        exact ih₁.add ih₂
      | single w₂ c₂ =>
        have hx : Finsupp.single w₁ c₁ = c₁ • osWordSingle1975 w₁ := by simp [osWordSingle1975]
        have hy : Finsupp.single w₂ c₂ = c₂ • osWordSingle1975 w₂ := by simp [osWordSingle1975]
        rw [hx, hy]
        simp only [map_smul, inner_smul_left, inner_smul_right]
        have hlim := ((hsingle w₁ w₂).const_mul c₂).const_mul ((starRingEnd ℂ) c₁)
        simpa [mul_assoc, mul_left_comm, mul_comm] using hlim
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hvac_n : ‖osVac1975 E‖ = 1 := by
    have hsq : ‖osVac1975 E‖ ^ 2 = 1 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), RCLike.re_eq_complex_re, osVac1975, osWordSingle1975,
        osEmbed1975_inner, osInner1975_single_single]
      simp [E.evalOrderedPair_nil]
    nlinarith [norm_nonneg (osVac1975 E)]
  let δ : ℝ := min 1 (ε / (6 * (‖Φ₁‖ + ‖Φ₂‖ + 1)))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  have hδ_le1 : δ ≤ 1 := min_le_left _ _
  have hδ_leε : δ ≤ ε / (6 * (‖Φ₁‖ + ‖Φ₂‖ + 1)) := min_le_right _ _
  obtain ⟨_, hd₁, ⟨x, rfl⟩⟩ := Metric.dense_iff.mp (denseRange_osEmbed1975 E) Φ₁ δ hδ_pos
  obtain ⟨_, hd₂, ⟨y, rfl⟩⟩ := Metric.dense_iff.mp (denseRange_osEmbed1975 E) Φ₂ δ hδ_pos
  rw [Metric.mem_ball, dist_eq_norm, norm_sub_rev] at hd₁ hd₂
  have hx_le : ‖osEmbed1975 E x‖ ≤ ‖Φ₁‖ + 1 := by
    have h := norm_add_le (osEmbed1975 E x - Φ₁) Φ₁
    rw [sub_add_cancel, norm_sub_rev] at h
    linarith
  filter_upwards [Metric.tendsto_nhds.mp (halg x y) (ε / 3) (by positivity)] with r hr
  rw [dist_eq_norm] at hr ⊢
  have hterm1 : ‖⟪Φ₁, osSpaceU1975 E (r • v) Φ₂⟫_ℂ - ⟪osEmbed1975 E x, osSpaceU1975 E (r • v) (osEmbed1975 E y)⟫_ℂ‖ ≤
      ‖Φ₁ - osEmbed1975 E x‖ * ‖Φ₂‖ + ‖osEmbed1975 E x‖ * ‖Φ₂ - osEmbed1975 E y‖ := by
    have hsp : ⟪Φ₁, osSpaceU1975 E (r • v) Φ₂⟫_ℂ - ⟪osEmbed1975 E x, osSpaceU1975 E (r • v) (osEmbed1975 E y)⟫_ℂ =
        ⟪Φ₁ - osEmbed1975 E x, osSpaceU1975 E (r • v) Φ₂⟫_ℂ +
        ⟪osEmbed1975 E x, osSpaceU1975 E (r • v) (Φ₂ - osEmbed1975 E y)⟫_ℂ := by
      rw [inner_sub_left, map_sub, inner_sub_right]; ring
    rw [hsp]
    calc ‖_‖ ≤ ‖⟪Φ₁ - osEmbed1975 E x, osSpaceU1975 E (r • v) Φ₂⟫_ℂ‖ +
            ‖⟪osEmbed1975 E x, osSpaceU1975 E (r • v) (Φ₂ - osEmbed1975 E y)⟫_ℂ‖ := norm_add_le _ _
      _ ≤ ‖Φ₁ - osEmbed1975 E x‖ * ‖osSpaceU1975 E (r • v) Φ₂‖ +
            ‖osEmbed1975 E x‖ * ‖osSpaceU1975 E (r • v) (Φ₂ - osEmbed1975 E y)‖ :=
          add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _)
      _ = ‖Φ₁ - osEmbed1975 E x‖ * ‖Φ₂‖ + ‖osEmbed1975 E x‖ * ‖Φ₂ - osEmbed1975 E y‖ := by
          rw [(osSpaceU1975 E (r • v)).norm_map, (osSpaceU1975 E (r • v)).norm_map]
  have hterm2 : ‖⟪Φ₁, osVac1975 E⟫_ℂ * ⟪osVac1975 E, Φ₂⟫_ℂ - ⟪osEmbed1975 E x, osVac1975 E⟫_ℂ * ⟪osVac1975 E, osEmbed1975 E y⟫_ℂ‖ ≤
      ‖Φ₁ - osEmbed1975 E x‖ * ‖Φ₂‖ + ‖osEmbed1975 E x‖ * ‖Φ₂ - osEmbed1975 E y‖ := by
    have hsp : ⟪Φ₁, osVac1975 E⟫_ℂ * ⟪osVac1975 E, Φ₂⟫_ℂ - ⟪osEmbed1975 E x, osVac1975 E⟫_ℂ * ⟪osVac1975 E, osEmbed1975 E y⟫_ℂ =
        ⟪Φ₁ - osEmbed1975 E x, osVac1975 E⟫_ℂ * ⟪osVac1975 E, Φ₂⟫_ℂ +
        ⟪osEmbed1975 E x, osVac1975 E⟫_ℂ * ⟪osVac1975 E, Φ₂ - osEmbed1975 E y⟫_ℂ := by
      rw [inner_sub_left, inner_sub_right]; ring
    rw [hsp]
    calc ‖_‖ ≤ ‖⟪Φ₁ - osEmbed1975 E x, osVac1975 E⟫_ℂ‖ * ‖⟪osVac1975 E, Φ₂⟫_ℂ‖ +
            ‖⟪osEmbed1975 E x, osVac1975 E⟫_ℂ‖ * ‖⟪osVac1975 E, Φ₂ - osEmbed1975 E y⟫_ℂ‖ :=
          (norm_add_le _ _).trans_eq (by rw [norm_mul, norm_mul])
      _ ≤ (‖Φ₁ - osEmbed1975 E x‖ * 1) * (1 * ‖Φ₂‖) + (‖osEmbed1975 E x‖ * 1) * (1 * ‖Φ₂ - osEmbed1975 E y‖) := by
          refine add_le_add (mul_le_mul (by simpa [hvac_n] using norm_inner_le_norm (Φ₁ - osEmbed1975 E x) (osVac1975 E))
              (by simpa [hvac_n] using norm_inner_le_norm (osVac1975 E) Φ₂) (norm_nonneg _) (by positivity))
            (mul_le_mul (by simpa [hvac_n] using norm_inner_le_norm (osEmbed1975 E x) (osVac1975 E))
              (by simpa [hvac_n] using norm_inner_le_norm (osVac1975 E) (Φ₂ - osEmbed1975 E y)) (norm_nonneg _) (by positivity))
      _ = _ := by ring
  have hsmall : ‖Φ₁ - osEmbed1975 E x‖ * ‖Φ₂‖ + ‖osEmbed1975 E x‖ * ‖Φ₂ - osEmbed1975 E y‖ < ε / 3 := by
    have h1 : ‖Φ₁ - osEmbed1975 E x‖ * ‖Φ₂‖ ≤ δ * ‖Φ₂‖ := mul_le_mul_of_nonneg_right hd₁.le (norm_nonneg _)
    have h2 : ‖osEmbed1975 E x‖ * ‖Φ₂ - osEmbed1975 E y‖ ≤ (‖Φ₁‖ + 1) * δ :=
      mul_le_mul hx_le hd₂.le (norm_nonneg _) (by positivity)
    have h3 : δ * (‖Φ₁‖ + ‖Φ₂‖ + 1) ≤ ε / 6 := by
      calc δ * (‖Φ₁‖ + ‖Φ₂‖ + 1) ≤ (ε / (6 * (‖Φ₁‖ + ‖Φ₂‖ + 1))) * (‖Φ₁‖ + ‖Φ₂‖ + 1) :=
            mul_le_mul_of_nonneg_right hδ_leε (by positivity)
        _ = ε / 6 := by field_simp [show (‖Φ₁‖ + ‖Φ₂‖ + 1 : ℝ) ≠ 0 by positivity]
    linarith
  have htri : ‖⟪Φ₁, osSpaceU1975 E (r • v) Φ₂⟫_ℂ - ⟪Φ₁, osVac1975 E⟫_ℂ * ⟪osVac1975 E, Φ₂⟫_ℂ‖ ≤
      ‖⟪Φ₁, osSpaceU1975 E (r • v) Φ₂⟫_ℂ - ⟪osEmbed1975 E x, osSpaceU1975 E (r • v) (osEmbed1975 E y)⟫_ℂ‖ +
      ‖⟪osEmbed1975 E x, osSpaceU1975 E (r • v) (osEmbed1975 E y)⟫_ℂ - ⟪osEmbed1975 E x, osVac1975 E⟫_ℂ * ⟪osVac1975 E, osEmbed1975 E y⟫_ℂ‖ +
      ‖⟪Φ₁, osVac1975 E⟫_ℂ * ⟪osVac1975 E, Φ₂⟫_ℂ - ⟪osEmbed1975 E x, osVac1975 E⟫_ℂ * ⟪osVac1975 E, osEmbed1975 E y⟫_ℂ‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub (⟪Φ₁, osSpaceU1975 E (r • v) Φ₂⟫_ℂ)
      (⟪osEmbed1975 E x, osSpaceU1975 E (r • v) (osEmbed1975 E y)⟫_ℂ) (⟪Φ₁, osVac1975 E⟫_ℂ * ⟪osVac1975 E, Φ₂⟫_ℂ)
    have h' := norm_sub_le_norm_sub_add_norm_sub (⟪osEmbed1975 E x, osSpaceU1975 E (r • v) (osEmbed1975 E y)⟫_ℂ)
      (⟪osEmbed1975 E x, osVac1975 E⟫_ℂ * ⟪osVac1975 E, osEmbed1975 E y⟫_ℂ) (⟪Φ₁, osVac1975 E⟫_ℂ * ⟪osVac1975 E, Φ₂⟫_ℂ)
    rw [norm_sub_rev (⟪osEmbed1975 E x, osVac1975 E⟫_ℂ * ⟪osVac1975 E, osEmbed1975 E y⟫_ℂ)] at h'
    linarith
  linarith

/-- **Minkowski Spacelike Cluster Property from `(E4)` Euclidean Clustering:**
If `E` satisfies `SatisfiesEuclideanCluster1975 E`, then `osWightmanDist E` satisfies exact
spacelike cluster factorization for all `n₁, n₂ : ℕ`, `f₁, f₂`, and unit spatial vectors `v ∈ S²`. -/
theorem osWightmanDist_spacelike_cluster (E : OS1975SchwingerSystem4D)
    (hclust : SatisfiesEuclideanCluster1975 E)
    {n₁ n₂ : ℕ} (f₁ : Fin n₁ → TestFn4D) (f₂ : Fin n₂ → TestFn4D)
    (v : Fin 3 → ℝ) (hv : IsUnitSpatialVec v) :
    Tendsto (fun r : ℝ =>
      osWightmanDist E (n₁ + n₂) (prodSchwartz (Fin.append f₁
        (fun j => poincareTestAct (poincareTrans (spatialShift r v)) (f₂ j)))))
      atTop (𝓝 (osWightmanDist E n₁ (prodSchwartz f₁) * osWightmanDist E n₂ (prodSchwartz f₂))) := by
  let w₁ : ScalarWord := scalarWordAdj (List.ofFn f₁)
  let w₂ : ScalarWord := List.ofFn f₂
  have hw₁_adj : scalarWordAdj w₁ = List.ofFn f₁ := by
    dsimp only [w₁, scalarWordAdj]
    rw [← List.map_reverse, List.reverse_reverse, List.map_map]
    refine (List.map_congr_left fun f _ => ?_).trans (List.map_id _)
    ext x; simp [conjTestFn_apply]
  have h1 := osSpaceU_cluster_all E hclust (osWordLimitState4D E w₁) (osWordLimitState4D E w₂) v hv
  have hvac1 : ⟪osWordLimitState4D E w₁, osVac1975 E⟫_ℂ = osWightmanDist E n₁ (prodSchwartz f₁) := by
    rw [← osWordLimitState4D_nil E, inner_osWordLimitState4D, hw₁_adj, List.append_nil,
      evalSchwingerList_ofFn]
  have hvac2 : ⟪osVac1975 E, osWordLimitState4D E w₂⟫_ℂ = osWightmanDist E n₂ (prodSchwartz f₂) := by
    rw [← osWordLimitState4D_nil E, inner_osWordLimitState4D]
    simp only [scalarWordAdj, List.reverse_nil, List.map_nil, List.nil_append, w₂, evalSchwingerList_ofFn]
  have hr_eq (r : ℝ) : ⟪osWordLimitState4D E w₁, osSpaceU1975 E (r • v) (osWordLimitState4D E w₂)⟫_ℂ =
      osWightmanDist E (n₁ + n₂) (prodSchwartz (Fin.append f₁
        (fun j => poincareTestAct (poincareTrans (spatialShift r v)) (f₂ j)))) := by
    rw [osSpaceU_osWordLimitState4D, inner_osWordLimitState4D, hw₁_adj]
    unfold evalSchwingerList spatialShiftWord
    have hlen : (List.ofFn f₁ ++ w₂.map (euclidTransTestFn (euclidSpaceVec (r • v)))).length = n₁ + n₂ := by
      simp [w₂]
    refine evalSchwingerList_eq_of_len_eq (osWightmanDist E) hlen _ _ fun i => ?_
    by_cases hi : i.1 < n₁
    · rw [List.getElem_append_left (by simp; exact hi),
        show i.cast hlen = Fin.castAdd n₂ ⟨i.1, hi⟩ from Fin.ext rfl, Fin.append_left]
      simp
    · rw [List.getElem_append_right (by simp; omega),
        show i.cast hlen = Fin.natAdd n₁ ⟨i.1 - n₁, by omega⟩ from Fin.ext (by simp; omega),
        Fin.append_right]
      simp only [List.length_ofFn, List.getElem_map, w₂, List.getElem_ofFn, euclidTransTestFn]
      exact congrArg (fun a => poincareTestAct (poincareTrans a) (f₂ ⟨i.1 - n₁, by omega⟩))
        (by ext μ; fin_cases μ <;> simp [euclidSpaceVec, spatialShift])
  rw [hvac1, hvac2] at h1
  exact h1.congr hr_eq

end
end SymmetryPhysics.Spacetime.Wightman.OS4DReconstruction.OS4DAnalyticContinuation
