/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Manifolds.InteriorManifoldChart

/-!
# Compactly Supported Interior Cohomology via Boundary Collars

For any compact Hausdorff space `W` equipped with a `TopologicalBoundaryCollar W bdy`, this module:

1. Constructs the cofinal family of open collar neighborhoods `collarNbhd C ε` and compact interior
   complements `collarCompact C ε : CompactIn (Set.univ : Set ↥bdyᶜ)` (`exists_collarCompact_ge`).
2. Proves that `(W, bdy) ↪ (W, collarNbhd C ε)` induces isomorphisms on both `topRelHomology` and
   `topRelCohomology` (`collarRetractHomologyEquiv`, `collarRetractCohomologyEquiv`), and combines
   them with open-neighborhood excision to build the canonical compactly supported cohomology
   equivalence `collarCompactCohomologyEquiv : CompactCohomology Set.univ k ≃ₗ topRelCohomology W bdy k`.
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold ContDiff CategoryTheory
open scoped Classical
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.Mod2RelativeHomology
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct

namespace SymmetryPhysics.Topology.GeometricBordism

/-! ### 1. Collar Neighborhoods, Compact Interior Complements, and Cofinality -/

section CollarNeighborhoods

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W] {bdy : Set W}
  (C : TopologicalBoundaryCollar W bdy)

/-- Open collar neighborhood `C.collarHomeo '' (C.B × [0, ε))` of `bdy` in `W`. -/
def collarNbhd (ε : ℝ) : Set W :=
  (fun p : C.B × Set.Ico (0 : ℝ) 1 ↦ (C.collarHomeo p : W)) '' {p | p.2.1 < ε}

omit [T2Space W] [CompactSpace W] in
lemma isOpen_collarNbhd (ε : ℝ) : IsOpen (collarNbhd C ε) := by
  have hEq : collarNbhd C ε = Subtype.val '' (C.collarHomeo '' {p : C.B × Set.Ico (0 : ℝ) 1 | p.2.1 < ε}) :=
    Set.image_comp Subtype.val C.collarHomeo _
  rw [hEq]
  exact C.isOpen_collarSet.isOpenMap_subtype_val _
    (C.collarHomeo.isOpenMap _ (isOpen_lt (continuous_subtype_val.comp continuous_snd) continuous_const))

omit [T2Space W] [CompactSpace W] in
lemma collarNbhd_mono {ε₁ ε₂ : ℝ} (h : ε₁ ≤ ε₂) : collarNbhd C ε₁ ⊆ collarNbhd C ε₂ := by
  rintro _ ⟨p, hp, rfl⟩; exact ⟨p, lt_of_lt_of_le hp h, rfl⟩

omit [T2Space W] [CompactSpace W] in
lemma bdy_subset_collarNbhd {ε : ℝ} (hε : 0 < ε) : bdy ⊆ collarNbhd C ε := fun w hw ↦ by
  let q := C.collarHomeo.symm ⟨w, C.bdy_subset_collar hw⟩
  have hq0 : q.2.1 = 0 := (C.mem_bdy_iff q).mp (by
    rw [congrArg Subtype.val (C.collarHomeo.apply_symm_apply _)]; exact hw)
  exact ⟨q, by change q.2.1 < ε; linarith, congrArg Subtype.val (C.collarHomeo.apply_symm_apply _)⟩

/-- Compact complement `W \ collarNbhd C ε` viewed inside `CompactIn (Set.univ : Set ↥bdyᶜ)`. -/
def collarCompact {ε : ℝ} (hε : 0 < ε) : CompactIn (Set.univ : Set ↥(bdyᶜ : Set W)) :=
  ⟨Subtype.val ⁻¹' (collarNbhd C ε)ᶜ, by
    refine Topology.IsInducing.subtypeVal.isCompact_iff.mpr ?_
    have hsub : (collarNbhd C ε)ᶜ ⊆ Set.range (Subtype.val : ↥(bdyᶜ : Set W) → W) := by
      rw [Subtype.range_coe_subtype]; exact Set.compl_subset_compl.mpr (bdy_subset_collarNbhd C hε)
    rw [Set.image_preimage_eq_iff.mpr hsub]
    exact (isOpen_collarNbhd C ε).isClosed_compl.isCompact, Set.subset_univ _⟩

omit [T2Space W] in
lemma collarCompact_antitone {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) (h : ε₁ ≤ ε₂) :
    collarCompact C hε₂ ≤ collarCompact C hε₁ := fun _ hu hN ↦ hu (collarNbhd_mono C h hN)

omit [T2Space W] in
lemma mem_uCompl_collarCompact_iff {ε : ℝ} (hε : 0 < ε) (u : ↥(Set.univ : Set ↥(bdyᶜ : Set W))) :
    u ∈ uCompl (Set.univ : Set ↥(bdyᶜ : Set W)) (collarCompact C hε) ↔ u.1.1 ∈ collarNbhd C ε := by
  simp [uCompl, collarCompact]

/-- Cofinality of `{collarCompact C ε | ε ∈ (0, 1)}` in `CompactIn (Set.univ : Set ↥bdyᶜ)`. -/
theorem exists_collarCompact_ge (K : CompactIn (Set.univ : Set ↥(bdyᶜ : Set W))) :
    ∃ (ε : ℝ) (hε : 0 < ε), ε < 1 ∧ K ≤ collarCompact C hε := by
  let KW : Set W := Subtype.val '' K.1
  have hKW_closed : IsClosed KW := (K.2.1.image continuous_subtype_val).isClosed
  let f : C.B × Set.Ico (0 : ℝ) 1 → W := fun p ↦ (C.collarHomeo p : W)
  have hf_cont : Continuous f := continuous_subtype_val.comp C.collarHomeo.continuous
  let U : Set (C.B × Set.Ico (0 : ℝ) 1) := f ⁻¹' KWᶜ
  have hU_open : IsOpen U := hKW_closed.isOpen_compl.preimage hf_cont
  have h0_mem : ∀ b : C.B, (b, (⟨0, le_rfl, zero_lt_one⟩ : Set.Ico (0 : ℝ) 1)) ∈ U := by
    intro b ⟨u, _, hu⟩
    have hbdy : f (b, ⟨0, le_rfl, zero_lt_one⟩) ∈ bdy := (C.mem_bdy_iff _).mpr rfl
    exact u.2 (hu.symm ▸ hbdy)
  have hbox : ∀ b : C.B, ∃ (V : Set C.B) (δ : ℝ),
      IsOpen V ∧ b ∈ V ∧ 0 < δ ∧ δ < 1 ∧ (V ×ˢ {t : Set.Ico (0 : ℝ) 1 | t.1 < δ}) ⊆ U := by
    intro b
    obtain ⟨V, T, hVo, hTo, hbV, h0T, hVT⟩ :=
      isOpen_prod_iff.mp hU_open b ⟨0, le_rfl, zero_lt_one⟩ (h0_mem b)
    have hT_nhds : (Subtype.val : Set.Ico (0 : ℝ) 1 → ℝ) ⁻¹'
        Metric.ball (0 : ℝ) 1 ∈ nhds (⟨0, le_rfl, zero_lt_one⟩ : Set.Ico (0 : ℝ) 1) :=
      (Metric.isOpen_ball.preimage continuous_subtype_val).mem_nhds (by simp)
    rw [isOpen_induced_iff] at hTo
    obtain ⟨T', hT'o, hT'eq⟩ := hTo
    have h0T' : (0 : ℝ) ∈ T' := by
      have : (⟨0, le_rfl, zero_lt_one⟩ : Set.Ico (0 : ℝ) 1) ∈ Subtype.val ⁻¹' T' := by
        rw [hT'eq]; exact h0T
      exact this
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.isOpen_iff.mp hT'o 0 h0T'
    refine ⟨V, min (δ / 2) (1 / 2), hVo, hbV, lt_min (half_pos hδ_pos) (by norm_num),
      lt_of_le_of_lt (min_le_right _ _) (by norm_num), ?_⟩
    rintro ⟨b', t⟩ ⟨hb', ht⟩
    refine hVT ⟨hb', ?_⟩
    rw [← hT'eq]; refine hδ_ball ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg t.2.1]
    exact lt_of_lt_of_le ht (le_trans (min_le_left _ _) (half_lt_self hδ_pos).le)
  choose V δ hVo hbV hδ_pos hδ_lt hsub using hbox
  obtain ⟨s, hsCov⟩ := isCompact_univ.elim_finite_subcover V hVo
    (fun b _ ↦ Set.mem_iUnion.mpr ⟨b, hbV b⟩)
  by_cases hs : s.Nonempty
  · let ε := min (1 / 2) (s.inf' hs δ)
    have hε_pos : 0 < ε := lt_min (by norm_num) ((Finset.lt_inf'_iff hs).mpr fun b _ ↦ hδ_pos b)
    refine ⟨ε, hε_pos, lt_of_le_of_lt (min_le_left _ _) (by norm_num), fun u hu hN ↦ ?_⟩
    rcases hN with ⟨⟨b, t⟩, ht, hEq⟩
    obtain ⟨b₀, hb₀s, hbV₀⟩ := Set.mem_iUnion₂.mp (hsCov (Set.mem_univ b))
    have ht' : t.1 < δ b₀ := lt_of_lt_of_le ht (le_trans (min_le_right _ _) (Finset.inf'_le δ hb₀s))
    exact hsub b₀ ⟨hbV₀, show t ∈ {t : Set.Ico (0 : ℝ) 1 | t.1 < δ b₀} from ht'⟩ ⟨u, hu, hEq.symm⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hs
    have hBe : IsEmpty C.B := ⟨fun b ↦ by
      have := hsCov (Set.mem_univ b); simp [hs] at this⟩
    refine ⟨1 / 2, by norm_num, by norm_num, fun u _ hN ↦ ?_⟩
    rcases hN with ⟨⟨b, _⟩, _, _⟩; exact hBe.elim b

end CollarNeighborhoods

/-! ### 2. Collar Retraction Pair Equivalences and Compactly Supported Cohomology -/

section CollarRetractionAndCompactCohomology

variable {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W] {bdy : Set W}
  (C : TopologicalBoundaryCollar W bdy)

omit [T2Space W] [CompactSpace W] in
/-- Straight-line collar retraction induces an isomorphism `H_m(bdy; 𝔽₂) ≃ H_m(collarNbhd C ε; 𝔽₂)`. -/
theorem bdy_subset_collarNbhd_homology_bijective {ε : ℝ} (hε : 0 < ε) (_hε1 : ε ≤ 1) (m : ℕ) :
    Function.Bijective
      (Mod2RelativeHomology.homologyMap (subsetIncl (bdy_subset_collarNbhd C hε)) m) := by
  let N := collarNbhd C ε
  have hmemC : ∀ w : ↥N, w.1 ∈ C.collarSet := fun w ↦ by
    rcases w.2 with ⟨p, _, hp⟩; rw [← hp]; exact (C.collarHomeo p).2
  have hlt : ∀ w : ↥N, (C.collarHomeo.symm ⟨w.1, hmemC w⟩).2.1 < ε := fun w ↦ by
    rcases w.2 with ⟨p, hp, hpw⟩
    have hEq : C.collarHomeo p = ⟨w.1, hmemC w⟩ := Subtype.ext hpw
    have hqp : C.collarHomeo.symm ⟨w.1, hmemC w⟩ = p := by
      rw [← hEq, C.collarHomeo.symm_apply_apply]
    rw [hqp]; exact hp
  let qmap : C(↥N, C.B × Set.Ico (0 : ℝ) 1) :=
    ⟨fun w ↦ C.collarHomeo.symm ⟨w.1, hmemC w⟩,
      C.collarHomeo.symm.continuous.comp (continuous_subtype_val.subtype_mk _)⟩
  let r : C(↥N, ↥bdy) :=
    ⟨fun w ↦ ⟨(C.collarHomeo ((qmap w).1, ⟨0, le_rfl, zero_lt_one⟩) : W),
        (C.mem_bdy_iff _).mpr rfl⟩,
      (continuous_subtype_val.comp (C.collarHomeo.continuous.comp
        ((continuous_fst.comp qmap.continuous).prodMk continuous_const))).subtype_mk _⟩
  have hri : r.comp (subsetIncl (bdy_subset_collarNbhd C hε)) = ContinuousMap.id ↥bdy := by
    ext x; dsimp only [r, qmap, subsetIncl, ContinuousMap.comp_apply, ContinuousMap.coe_mk,
      ContinuousMap.id_apply]
    let q := C.collarHomeo.symm ⟨x.1, C.bdy_subset_collar x.2⟩
    have hq0 : q.2.1 = 0 := (C.mem_bdy_iff q).mp (by
      rw [congrArg Subtype.val (C.collarHomeo.apply_symm_apply _)]; exact x.2)
    have hqEq : (q.1, (⟨0, le_rfl, zero_lt_one⟩ : Set.Ico (0 : ℝ) 1)) = q :=
      Prod.ext rfl (Subtype.ext hq0.symm)
    change (C.collarHomeo (q.1, ⟨0, le_rfl, zero_lt_one⟩) : W) = x.1
    rw [hqEq]; exact congrArg Subtype.val (C.collarHomeo.apply_symm_apply _)
  have hH : ContinuousMap.Homotopy (ContinuousMap.id ↥N)
      ((subsetIncl (bdy_subset_collarNbhd C hε)).comp r) :=
    { toFun := fun p ↦
        let q := qmap p.2
        let s : ℝ := 1 - (p.1 : ℝ)
        have hs0 : 0 ≤ s := sub_nonneg.mpr p.1.2.2
        have hs1 : s ≤ 1 := by linarith [p.1.2.1]
        let t' : Set.Ico (0 : ℝ) 1 := ⟨s * q.2.1, mul_nonneg hs0 q.2.2.1,
          lt_of_le_of_lt (mul_le_of_le_one_left q.2.2.1 hs1) q.2.2.2⟩
        ⟨(C.collarHomeo (q.1, t') : W), ⟨(q.1, t'),
          lt_of_le_of_lt (mul_le_of_le_one_left q.2.2.1 hs1) (hlt p.2), rfl⟩⟩
      continuous_toFun := by
        refine (continuous_subtype_val.comp (C.collarHomeo.continuous.comp
          ((continuous_fst.comp (qmap.continuous.comp continuous_snd)).prodMk ?_))).subtype_mk _
        refine Continuous.subtype_mk ?_ _
        exact (continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul
          (continuous_subtype_val.comp (continuous_snd.comp (qmap.continuous.comp continuous_snd)))
      map_zero_left := fun w ↦ by
        ext1
        have hEq : ((qmap w).1, (⟨(1 - ((0 : unitInterval) : ℝ)) * (qmap w).2.1,
            mul_nonneg (sub_nonneg.mpr (0 : unitInterval).2.2) (qmap w).2.2.1,
            lt_of_le_of_lt (mul_le_of_le_one_left (qmap w).2.2.1 (by linarith [(0 : unitInterval).2.1]))
              (qmap w).2.2.2⟩ : Set.Ico (0 : ℝ) 1)) = qmap w :=
          Prod.ext rfl (Subtype.ext (by simp))
        change (C.collarHomeo _ : W) = w.1
        rw [hEq]
        exact congrArg Subtype.val (C.collarHomeo.apply_symm_apply ⟨w.1, hmemC w⟩)
      map_one_left := fun w ↦ by
        ext1
        have hEq : ((qmap w).1, (⟨(1 - ((1 : unitInterval) : ℝ)) * (qmap w).2.1,
            mul_nonneg (sub_nonneg.mpr (1 : unitInterval).2.2) (qmap w).2.2.1,
            lt_of_le_of_lt (mul_le_of_le_one_left (qmap w).2.2.1 (by linarith [(1 : unitInterval).2.1]))
              (qmap w).2.2.2⟩ : Set.Ico (0 : ℝ) 1)) =
            ((qmap w).1, ⟨0, le_rfl, zero_lt_one⟩) :=
          Prod.ext rfl (Subtype.ext (by simp))
        change (C.collarHomeo _ : W) = (C.collarHomeo ((qmap w).1, ⟨0, le_rfl, zero_lt_one⟩) : W)
        rw [hEq] }
  have h1 : (Mod2RelativeHomology.homologyMap r m).comp
      (Mod2RelativeHomology.homologyMap (subsetIncl (bdy_subset_collarNbhd C hε)) m) = LinearMap.id := by
    rw [← Mod2RelativeHomology.homologyMap_comp, hri, Mod2RelativeHomology.homologyMap_id]
  have h2 : (Mod2RelativeHomology.homologyMap (subsetIncl (bdy_subset_collarNbhd C hε)) m).comp
      (Mod2RelativeHomology.homologyMap r m) = LinearMap.id := by
    rw [← Mod2RelativeHomology.homologyMap_comp, ← homologyMap_eq_of_homotopy hH m,
      Mod2RelativeHomology.homologyMap_id]
  exact ⟨Function.LeftInverse.injective (fun x ↦ LinearMap.congr_fun h1 x),
    Function.RightInverse.surjective (fun y ↦ LinearMap.congr_fun h2 y)⟩

/-- Pair-inclusion isomorphism `H_k(W, bdy; 𝔽₂) ≃ₗ H_k(W, collarNbhd C ε; 𝔽₂)`. -/
def collarRetractHomologyEquiv {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (k : ℕ) :
    topRelHomology W bdy k ≃ₗ[ZMod 2] topRelHomology W (collarNbhd C ε) k :=
  LinearEquiv.ofBijective
    (topRelHomologyMap (ContinuousMap.id W) (bdy_subset_collarNbhd C hε) k)
    (bijective_of_conj (topRelHomologyEquivMod2 W bdy k).toEquiv
      (topRelHomologyEquivMod2 W (collarNbhd C ε) k).toEquiv
      (fun z ↦ topRelHomologyEquivMod2_natural (ContinuousMap.id W) (bdy_subset_collarNbhd C hε) k z)
      (relHomologyMap_bijective_of_subspace_iso (bdy_subset_collarNbhd C hε)
        (bdy_subset_collarNbhd_homology_bijective C hε hε1) k))

omit [T2Space W] [CompactSpace W] in
@[simp] lemma collarRetractHomologyEquiv_apply {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (k : ℕ)
    (z : topRelHomology W bdy k) :
    collarRetractHomologyEquiv C hε hε1 k z =
      topRelHomologyMap (ContinuousMap.id W) (bdy_subset_collarNbhd C hε) k z := rfl

/-- Pair-inclusion isomorphism `H^k(W, collarNbhd C ε; 𝔽₂) ≃ₗ H^k(W, bdy; 𝔽₂)`. -/
def collarRetractCohomologyEquiv {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (k : ℕ) :
    topRelCohomology W (collarNbhd C ε) k ≃ₗ[ZMod 2] topRelCohomology W bdy k := by
  let f := topRelCohomologyMap (ContinuousMap.id W) (bdy_subset_collarNbhd C hε) k
  let eH := LinearEquiv.ofBijective
    (relHomologyMap (relInclPairMap (bdy_subset_collarNbhd C hε)) k)
    (relHomologyMap_bijective_of_subspace_iso (bdy_subset_collarNbhd C hε)
      (bdy_subset_collarNbhd_homology_bijective C hε hε1) k)
  let eN := (topRelCohomologyEquivMod2 W (collarNbhd C ε) k).trans
    (relUniversalCoeffEquiv W (collarNbhd C ε) k)
  let eB := (topRelCohomologyEquivMod2 W bdy k).trans (relUniversalCoeffEquiv W bdy k)
  refine LinearEquiv.ofBijective f (bijective_of_conj eN.toEquiv eB.toEquiv
    (fun α ↦ LinearMap.ext fun z ↦ ?_) eH.dualMap.bijective)
  obtain ⟨z', rfl⟩ := (topRelHomologyEquivMod2 W bdy k).surjective z
  change relKroneckerEval W bdy k (topRelCohomologyEquivMod2 W bdy k (f α))
      (topRelHomologyEquivMod2 W bdy k z') =
    relKroneckerEval W (collarNbhd C ε) k (topRelCohomologyEquivMod2 W (collarNbhd C ε) k α)
      (eH (topRelHomologyEquivMod2 W bdy k z'))
  have hpush : eH (topRelHomologyEquivMod2 W bdy k z') =
      topRelHomologyEquivMod2 W (collarNbhd C ε) k
        (topRelHomologyMap (ContinuousMap.id W) (bdy_subset_collarNbhd C hε) k z') :=
    (topRelHomologyEquivMod2_natural (ContinuousMap.id W) (bdy_subset_collarNbhd C hε) k z').symm
  rw [hpush, topRelCohomologyEquivMod2_kronecker, topRelCohomologyEquivMod2_kronecker]
  exact Quotient.inductionOn' α fun α ↦ Quotient.inductionOn' z' fun z' ↦
    (kronecker_chainMap (topSSetMap (ContinuousMap.id W)) k α.1 z'.1).symm

omit [T2Space W] [CompactSpace W] in
@[simp] lemma collarRetractCohomologyEquiv_apply {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (k : ℕ)
    (α : topRelCohomology W (collarNbhd C ε) k) :
    collarRetractCohomologyEquiv C hε hε1 k α =
      topRelCohomologyMap (ContinuousMap.id W) (bdy_subset_collarNbhd C hε) k α := rfl

omit [T2Space W] [CompactSpace W] in
private lemma compl_bdyCompl_subset_interior_collarNbhd {ε : ℝ} (hε : 0 < ε) :
    (bdyᶜ : Set W)ᶜ ⊆ interior (collarNbhd C ε) := by
  rw [compl_compl, (isOpen_collarNbhd C ε).interior_eq]
  exact bdy_subset_collarNbhd C hε

/-- Open-neighborhood excision `H_k(bdyᶜ, bdyᶜ ∩ N_ε) ≃ₗ H_k(W, N_ε)`. -/
def collarExcisionHomologyEquiv {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    topRelHomology ↥(bdyᶜ : Set W) (Subtype.val ⁻¹' collarNbhd C ε) k ≃ₗ[ZMod 2]
      topRelHomology W (collarNbhd C ε) k :=
  topRelHomology_excision_open C.isOpen_bdyCompl (compl_bdyCompl_subset_interior_collarNbhd C hε) k

/-- Open-neighborhood excision `H^k(W, N_ε) ≃ₗ H^k(bdyᶜ, bdyᶜ ∩ N_ε)`. -/
def collarExcisionCohomologyEquiv {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    topRelCohomology W (collarNbhd C ε) k ≃ₗ[ZMod 2]
      topRelCohomology ↥(bdyᶜ : Set W) (Subtype.val ⁻¹' collarNbhd C ε) k :=
  topRelCohomology_excision_open C.isOpen_bdyCompl (compl_bdyCompl_subset_interior_collarNbhd C hε) k

/-- Canonical projection `↥(Set.univ : Set ↥bdyᶜ) → ↥bdyᶜ`. -/
def univValC : C(↥(Set.univ : Set ↥(bdyᶜ : Set W)), ↥(bdyᶜ : Set W)) :=
  ⟨Subtype.val, continuous_subtype_val⟩

private def univMkC : C(↥(bdyᶜ : Set W), ↥(Set.univ : Set ↥(bdyᶜ : Set W))) :=
  ⟨fun x ↦ ⟨x, trivial⟩, continuous_id.subtype_mk (fun _ ↦ trivial)⟩

omit [T2Space W] in
lemma univVal_mapsTo {ε : ℝ} (hε : 0 < ε) :
    Set.MapsTo (univValC (bdy := bdy))
      (uCompl (Set.univ : Set ↥(bdyᶜ : Set W)) (collarCompact C hε))
      (Subtype.val ⁻¹' collarNbhd C ε) :=
  fun u hu ↦ (mem_uCompl_collarCompact_iff C hε u).mp hu

omit [T2Space W] in
private lemma univMk_mapsTo {ε : ℝ} (hε : 0 < ε) :
    Set.MapsTo (univMkC (bdy := bdy))
      (Subtype.val ⁻¹' collarNbhd C ε)
      (uCompl (Set.univ : Set ↥(bdyᶜ : Set W)) (collarCompact C hε)) :=
  fun _ hx ↦ (mem_uCompl_collarCompact_iff C hε _).mpr hx

lemma topRelHomologyMap_comp_apply {X Y Z : Type} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace Z] {A : Set X} {B : Set Y} {C_set : Set Z}
    (g : C(Y, Z)) (hBC : Set.MapsTo g B C_set) (f : C(X, Y)) (hAB : Set.MapsTo f A B) (k : ℕ)
    (z : topRelHomology X A k) :
    topRelHomologyMap (g.comp f) (hBC.comp hAB) k z =
      topRelHomologyMap g hBC k (topRelHomologyMap f hAB k z) := by
  refine Quotient.inductionOn' z fun z ↦ ?_
  change Mod2CapProduct.relHomologyMk _ _ k _ = Mod2CapProduct.relHomologyMk _ _ k _
  congr 1; apply Subtype.ext
  change Mod2CapProduct.chainMap (topSSetMap (g.comp f)) k z.1 =
    Mod2CapProduct.chainMap (topSSetMap g) k (Mod2CapProduct.chainMap (topSSetMap f) k z.1)
  rw [← PoincareDuality.chainMap_comp, ← TopCat.toSSet.map_comp]; rfl

private lemma topRelHomologyMap_id_apply {X : Type} [TopologicalSpace X] (A : Set X) (k : ℕ)
    (z : topRelHomology X A k) :
    topRelHomologyMap (ContinuousMap.id X) (fun _ h ↦ h) k z = z := by
  refine Quotient.inductionOn' z fun z ↦ ?_
  change Mod2CapProduct.relHomologyMk _ _ k _ = Mod2CapProduct.relHomologyMk _ _ k z
  congr 1; apply Subtype.ext
  have hid : topSSetMap (ContinuousMap.id X) = 𝟙 (topSSet X) := TopCat.toSSet.map_id (TopCat.of X)
  change Mod2CapProduct.chainMap (topSSetMap (ContinuousMap.id X)) k z.1 = z.1
  rw [hid, PoincareDuality.chainMap_id]

/-- Equivalence `H_k(univ, univ \ K_ε) ≃ₗ H_k(bdyᶜ, bdyᶜ ∩ N_ε)`. -/
def collarUnivHomologyEquiv {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    topRelHomology ↥(Set.univ : Set ↥(bdyᶜ : Set W))
      (uCompl (Set.univ : Set ↥(bdyᶜ : Set W)) (collarCompact C hε)) k ≃ₗ[ZMod 2]
      topRelHomology ↥(bdyᶜ : Set W) (Subtype.val ⁻¹' collarNbhd C ε) k :=
  LinearEquiv.ofLinearMap
    (topRelHomologyMap (univValC (bdy := bdy)) (univVal_mapsTo C hε) k)
    (topRelHomologyMap (univMkC (bdy := bdy)) (univMk_mapsTo C hε) k)
    (LinearMap.ext fun z ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply, ← topRelHomologyMap_comp_apply]
      exact topRelHomologyMap_id_apply _ k z)
    (LinearMap.ext fun z ↦ by
      rw [LinearMap.comp_apply, LinearMap.id_apply, ← topRelHomologyMap_comp_apply]
      exact topRelHomologyMap_id_apply _ k z)

/-- Equivalence `H^k(bdyᶜ, bdyᶜ ∩ N_ε) ≃ₗ H^k(univ, univ \ K_ε)`. -/
def collarUnivCohomologyEquiv {ε : ℝ} (hε : 0 < ε) (k : ℕ) :
    topRelCohomology ↥(bdyᶜ : Set W) (Subtype.val ⁻¹' collarNbhd C ε) k ≃ₗ[ZMod 2]
      topRelCohomology ↥(Set.univ : Set ↥(bdyᶜ : Set W))
        (uCompl (Set.univ : Set ↥(bdyᶜ : Set W)) (collarCompact C hε)) k :=
  LinearEquiv.ofLinearMap
    (topRelCohomologyMap (univValC (bdy := bdy)) (univVal_mapsTo C hε) k)
    (topRelCohomologyMap (univMkC (bdy := bdy)) (univMk_mapsTo C hε) k)
    (LinearMap.ext fun α ↦ Quotient.inductionOn' α fun _ ↦ rfl)
    (LinearMap.ext fun α ↦ Quotient.inductionOn' α fun _ ↦ rfl)

/-- Level-`ε` cohomology equivalence `H^k(W, bdy) ≃ₗ H^k(univ, univ \ K_ε)`. -/
def collarLevelCohomologyEquiv {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (k : ℕ) :
    topRelCohomology W bdy k ≃ₗ[ZMod 2]
      topRelCohomology ↥(Set.univ : Set ↥(bdyᶜ : Set W))
        (uCompl (Set.univ : Set ↥(bdyᶜ : Set W)) (collarCompact C hε)) k :=
  (collarRetractCohomologyEquiv C hε hε1 k).symm.trans
    ((collarExcisionCohomologyEquiv C hε k).trans (collarUnivCohomologyEquiv C hε k))

/-- Level-`ε` homology equivalence `H_k(univ, univ \ K_ε) ≃ₗ H_k(W, bdy)`. -/
def collarLevelHomologyEquiv {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) (k : ℕ) :
    topRelHomology ↥(Set.univ : Set ↥(bdyᶜ : Set W))
      (uCompl (Set.univ : Set ↥(bdyᶜ : Set W)) (collarCompact C hε)) k ≃ₗ[ZMod 2]
      topRelHomology W bdy k :=
  (collarUnivHomologyEquiv C hε k).trans
    ((collarExcisionHomologyEquiv C hε k).trans (collarRetractHomologyEquiv C hε hε1 k).symm)

lemma collarLevelCohomologyEquiv_compat {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₁1 : ε₁ ≤ 1)
    (hε₂ : 0 < ε₂) (hε₂1 : ε₂ ≤ 1) (hle : ε₁ ≤ ε₂) (k : ℕ) (α : topRelCohomology W bdy k) :
    compactRes (Set.univ : Set ↥(bdyᶜ : Set W)) k
        (collarCompact C hε₂) (collarCompact C hε₁) (collarCompact_antitone C hε₁ hε₂ hle)
        (collarLevelCohomologyEquiv C hε₂ hε₂1 k α) =
      collarLevelCohomologyEquiv C hε₁ hε₁1 k α := by
  let β₂ := (collarRetractCohomologyEquiv C hε₂ hε₂1 k).symm α
  have hβ₁ : (collarRetractCohomologyEquiv C hε₁ hε₁1 k).symm α =
      topRelCohomologyMap (ContinuousMap.id W) (collarNbhd_mono C hle) k β₂ := by
    apply (collarRetractCohomologyEquiv C hε₁ hε₁1 k).injective
    rw [LinearEquiv.apply_symm_apply]
    have hcomp : collarRetractCohomologyEquiv C hε₁ hε₁1 k
        (topRelCohomologyMap (ContinuousMap.id W) (collarNbhd_mono C hle) k β₂) =
        collarRetractCohomologyEquiv C hε₂ hε₂1 k β₂ :=
      Quotient.inductionOn' β₂ fun _ ↦ rfl
    rw [hcomp, LinearEquiv.apply_symm_apply]
  change compactRes _ k _ _ _ (collarUnivCohomologyEquiv C hε₂ k (collarExcisionCohomologyEquiv C hε₂ k β₂)) =
    collarUnivCohomologyEquiv C hε₁ k (collarExcisionCohomologyEquiv C hε₁ k
      ((collarRetractCohomologyEquiv C hε₁ hε₁1 k).symm α))
  rw [hβ₁]
  refine Quotient.inductionOn' β₂ fun _ ↦ rfl

lemma compactRes_collarCompact_bijective {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₁1 : ε₁ ≤ 1)
    (hε₂ : 0 < ε₂) (hε₂1 : ε₂ ≤ 1) (hle : ε₁ ≤ ε₂) (k : ℕ) :
    Function.Bijective (compactRes (Set.univ : Set ↥(bdyᶜ : Set W)) k
      (collarCompact C hε₂) (collarCompact C hε₁) (collarCompact_antitone C hε₁ hε₂ hle)) := by
  have hEq : (compactRes (Set.univ : Set ↥(bdyᶜ : Set W)) k
        (collarCompact C hε₂) (collarCompact C hε₁) (collarCompact_antitone C hε₁ hε₂ hle) : _ → _) =
      (collarLevelCohomologyEquiv C hε₁ hε₁1 k) ∘ (collarLevelCohomologyEquiv C hε₂ hε₂1 k).symm :=
    funext fun x ↦ by
      have h := collarLevelCohomologyEquiv_compat C hε₁ hε₁1 hε₂ hε₂1 hle k
        ((collarLevelCohomologyEquiv C hε₂ hε₂1 k).symm x)
      rwa [LinearEquiv.apply_symm_apply] at h
  rw [hEq]
  exact (collarLevelCohomologyEquiv C hε₁ hε₁1 k).bijective.comp
    (collarLevelCohomologyEquiv C hε₂ hε₂1 k).symm.bijective

lemma half_pos_real : (0 : ℝ) < 1 / 2 := by norm_num
lemma half_le_one_real : (1 / 2 : ℝ) ≤ 1 := by norm_num

/-- `compactCohomologyOf Set.univ k (collarCompact C (1/2))` is a bijection onto
`CompactCohomology (Set.univ : Set ↥bdyᶜ) k`. -/
theorem compactCohomologyOf_collarCompact_bijective (k : ℕ) :
    Function.Bijective
      (compactCohomologyOf (Set.univ : Set ↥(bdyᶜ : Set W)) k (collarCompact C half_pos_real)) := by
  constructor
  · suffices h0 : ∀ α, compactCohomologyOf (Set.univ : Set ↥(bdyᶜ : Set W)) k
        (collarCompact C half_pos_real) α = 0 → α = 0 by
      intro a b hab
      have hsum : a + b = 0 := h0 (a + b) (by
        rw [map_add, hab, ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul])
      calc a = a + (b + b) := by
            rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul, add_zero]
        _ = (a + b) + b := (add_assoc a b b).symm
        _ = b := by rw [hsum, zero_add]
    intro α hα
    obtain ⟨K, hK0, hres⟩ := compactCohomologyOf_eq_zero_iff.mp hα
    obtain ⟨ε, hε, hε1, hKε⟩ := exists_collarCompact_ge C K
    let ε' := min ε (1 / 2)
    have hε'_pos : 0 < ε' := lt_min hε half_pos_real
    have hε'_le_half : ε' ≤ 1 / 2 := min_le_right _ _
    have hε'_le_one : ε' ≤ 1 := le_trans hε'_le_half half_le_one_real
    have hKε' : K ≤ collarCompact C hε'_pos :=
      hKε.trans (collarCompact_antitone C hε'_pos hε (min_le_left _ _))
    have hres' : compactRes (Set.univ : Set ↥(bdyᶜ : Set W)) k
        (collarCompact C half_pos_real) (collarCompact C hε'_pos)
        (collarCompact_antitone C hε'_pos half_pos_real hε'_le_half) α = 0 := by
      rw [← compactRes_comp hK0 hKε' α, hres, map_zero]
    exact (compactRes_collarCompact_bijective C hε'_pos hε'_le_one half_pos_real half_le_one_real
      hε'_le_half k).1 (hres'.trans (map_zero _).symm)
  · intro x
    obtain ⟨K, β, rfl⟩ := compactCohomology_exists_of (Set.univ : Set ↥(bdyᶜ : Set W)) k x
    obtain ⟨ε, hε, _, hKε⟩ := exists_collarCompact_ge C K
    let ε' := min ε (1 / 2)
    have hε'_pos : 0 < ε' := lt_min hε half_pos_real
    have hε'_le_half : ε' ≤ 1 / 2 := min_le_right _ _
    have hε'_le_one : ε' ≤ 1 := le_trans hε'_le_half half_le_one_real
    have hKε' : K ≤ collarCompact C hε'_pos :=
      hKε.trans (collarCompact_antitone C hε'_pos hε (min_le_left _ _))
    obtain ⟨α, hα⟩ := (compactRes_collarCompact_bijective C hε'_pos hε'_le_one half_pos_real
      half_le_one_real hε'_le_half k).2 (compactRes _ k K (collarCompact C hε'_pos) hKε' β)
    exact ⟨α, by rw [← compactCohomologyOf_res (collarCompact_antitone C hε'_pos half_pos_real hε'_le_half),
      hα, compactCohomologyOf_res hKε']⟩

/-- Canonical isomorphism `CompactCohomology (Set.univ : Set ↥bdyᶜ) k ≃ₗ[ZMod 2] topRelCohomology W bdy k`. -/
def collarCompactCohomologyEquiv (k : ℕ) :
    CompactCohomology (Set.univ : Set ↥(bdyᶜ : Set W)) k ≃ₗ[ZMod 2] topRelCohomology W bdy k :=
  (LinearEquiv.ofBijective
    (compactCohomologyOf (Set.univ : Set ↥(bdyᶜ : Set W)) k (collarCompact C half_pos_real))
    (compactCohomologyOf_collarCompact_bijective C k)).symm.trans
    (collarLevelCohomologyEquiv C half_pos_real half_le_one_real k).symm

@[simp] lemma collarCompactCohomologyEquiv_symm_apply (k : ℕ) (α : topRelCohomology W bdy k) :
    (collarCompactCohomologyEquiv C k).symm α =
      compactCohomologyOf (Set.univ : Set ↥(bdyᶜ : Set W)) k (collarCompact C half_pos_real)
        (collarLevelCohomologyEquiv C half_pos_real half_le_one_real k α) := rfl

end CollarRetractionAndCompactCohomology

/-! ### 3. Relative Fundamental Class `collaredFundRel` -/

section CollaredFundamentalClass

variable {d : ℕ} {W : Type} [TopologicalSpace W] [T2Space W] [CompactSpace W]
  [ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) W]
  [IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ W]

/-- Canonical relative mod-2 fundamental class `[W, ∂W] ∈ H_{d+1}(W, ∂W; 𝔽₂)` of a compact
Hausdorff collared smooth `(d + 1)`-manifold with boundary. -/
def collaredFundRel (C : TopologicalBoundaryCollar W (((𝓡 d).prod (𝓡∂ 1)).boundary W)) :
    topRelHomology W (((𝓡 d).prod (𝓡∂ 1)).boundary W) (d + 1) :=
  collarLevelHomologyEquiv C half_pos_real half_le_one_real (d + 1)
    ((interiorOrientationSystem d W).fundClass Set.univ isOpen_univ (collarCompact C half_pos_real))

/-- Independence of `collaredFundRel C` from the collar radius `ε ∈ (0, 1]`. -/
theorem collaredFundRel_eq_of_eps
    (C : TopologicalBoundaryCollar W (((𝓡 d).prod (𝓡∂ 1)).boundary W))
    {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    collaredFundRel C =
      collarLevelHomologyEquiv C hε hε1 (d + 1)
        ((interiorOrientationSystem d W).fundClass Set.univ isOpen_univ (collarCompact C hε)) := by
  have hstep : ∀ {ε₁ ε₂ : ℝ} (h₁ : 0 < ε₁) (h₁1 : ε₁ ≤ 1) (h₂ : 0 < ε₂) (h₂1 : ε₂ ≤ 1)
      (hle : ε₁ ≤ ε₂),
      collarLevelHomologyEquiv C h₁ h₁1 (d + 1)
          ((interiorOrientationSystem d W).fundClass Set.univ isOpen_univ (collarCompact C h₁)) =
        collarLevelHomologyEquiv C h₂ h₂1 (d + 1)
          ((interiorOrientationSystem d W).fundClass Set.univ isOpen_univ (collarCompact C h₂)) := by
    intro ε₁ ε₂ h₁ h₁1 h₂ h₂1 hle
    apply (collarRetractHomologyEquiv C h₂ h₂1 (d + 1)).injective
    dsimp only [collarLevelHomologyEquiv, LinearEquiv.trans_apply]
    rw [LinearEquiv.apply_symm_apply]
    have hcompRet : collarRetractHomologyEquiv C h₂ h₂1 (d + 1)
        ((collarRetractHomologyEquiv C h₁ h₁1 (d + 1)).symm
          (collarExcisionHomologyEquiv C h₁ (d + 1)
            (collarUnivHomologyEquiv C h₁ (d + 1)
              ((interiorOrientationSystem d W).fundClass Set.univ isOpen_univ (collarCompact C h₁))))) =
        topRelHomologyMap (ContinuousMap.id W) (fun _ h ↦ collarNbhd_mono C hle h) (d + 1)
          (collarExcisionHomologyEquiv C h₁ (d + 1)
            (collarUnivHomologyEquiv C h₁ (d + 1)
              ((interiorOrientationSystem d W).fundClass Set.univ isOpen_univ (collarCompact C h₁)))) := by
      let z := (collarRetractHomologyEquiv C h₁ h₁1 (d + 1)).symm
        (collarExcisionHomologyEquiv C h₁ (d + 1) (collarUnivHomologyEquiv C h₁ (d + 1)
          ((interiorOrientationSystem d W).fundClass Set.univ isOpen_univ (collarCompact C h₁))))
      have hz : topRelHomologyMap (ContinuousMap.id W) (bdy_subset_collarNbhd C h₁) (d + 1) z =
          collarExcisionHomologyEquiv C h₁ (d + 1) (collarUnivHomologyEquiv C h₁ (d + 1)
            ((interiorOrientationSystem d W).fundClass Set.univ isOpen_univ (collarCompact C h₁))) :=
        (collarRetractHomologyEquiv C h₁ h₁1 (d + 1)).apply_symm_apply _
      change collarRetractHomologyEquiv C h₂ h₂1 (d + 1) z = _
      rw [← hz, collarRetractHomologyEquiv_apply]
      exact topRelHomologyMap_comp_apply (ContinuousMap.id W) (fun _ h ↦ collarNbhd_mono C hle h)
        (ContinuousMap.id W) (bdy_subset_collarNbhd C h₁) (d + 1) z
    rw [hcompRet]
    have hcompat := (interiorOrientationSystem d W).compat_compact Set.univ isOpen_univ
      (collarCompact C h₂) (collarCompact C h₁) (collarCompact_antitone C h₁ h₂ hle)
    rw [← hcompat]
    let μ₁ := (interiorOrientationSystem d W).fundClass Set.univ isOpen_univ (collarCompact C h₁)
    let fIncl := subspaceInclusion ((((𝓡 d).prod (𝓡∂ 1)).boundary W)ᶜ : Set W)
    have hm1 : Set.MapsTo (ContinuousMap.id W) (collarNbhd C ε₁) (collarNbhd C ε₂) :=
      fun _ h ↦ collarNbhd_mono C hle h
    have hm2 : Set.MapsTo fIncl (Subtype.val ⁻¹' collarNbhd C ε₁) (collarNbhd C ε₁) := fun _ h ↦ h
    have hm2' : Set.MapsTo fIncl (Subtype.val ⁻¹' collarNbhd C ε₂) (collarNbhd C ε₂) := fun _ h ↦ h
    have hL : topRelHomologyMap (ContinuousMap.id W) hm1 (d + 1)
        (collarExcisionHomologyEquiv C h₁ (d + 1) (collarUnivHomologyEquiv C h₁ (d + 1) μ₁)) =
        topRelHomologyMap (((ContinuousMap.id W).comp fIncl).comp (univValC (bdy := _)))
          ((hm1.comp hm2).comp (univVal_mapsTo C h₁)) (d + 1) μ₁ := by
      change topRelHomologyMap (ContinuousMap.id W) hm1 (d + 1)
          (topRelHomologyMap fIncl hm2 (d + 1)
            (topRelHomologyMap (univValC (bdy := _)) (univVal_mapsTo C h₁) (d + 1) μ₁)) = _
      rw [← topRelHomologyMap_comp_apply, ← topRelHomologyMap_comp_apply]
    have hR : collarExcisionHomologyEquiv C h₂ (d + 1) (collarUnivHomologyEquiv C h₂ (d + 1)
          (topRelHomologyMap (ContinuousMap.id _)
            (uCompl_mapsTo _ (collarCompact_antitone C h₁ h₂ hle)) (d + 1) μ₁)) =
        topRelHomologyMap ((fIncl.comp (univValC (bdy := _))).comp (ContinuousMap.id _))
          ((hm2'.comp (univVal_mapsTo C h₂)).comp
            (uCompl_mapsTo _ (collarCompact_antitone C h₁ h₂ hle))) (d + 1) μ₁ := by
      change topRelHomologyMap fIncl hm2' (d + 1)
          (topRelHomologyMap (univValC (bdy := _)) (univVal_mapsTo C h₂) (d + 1)
            (topRelHomologyMap (ContinuousMap.id _)
              (uCompl_mapsTo _ (collarCompact_antitone C h₁ h₂ hle)) (d + 1) μ₁)) = _
      rw [← topRelHomologyMap_comp_apply, ← topRelHomologyMap_comp_apply]
    rw [hL, hR]; rfl
  let ε' := min ε (1 / 2)
  have hε' : 0 < ε' := lt_min hε half_pos_real
  have hε'1 : ε' ≤ 1 := le_trans (min_le_right _ _) half_le_one_real
  exact (hstep hε' hε'1 half_pos_real half_le_one_real (min_le_right _ _)).symm.trans
    (hstep hε' hε'1 hε hε1 (min_le_left _ _))

end CollaredFundamentalClass

end SymmetryPhysics.Topology.GeometricBordism
