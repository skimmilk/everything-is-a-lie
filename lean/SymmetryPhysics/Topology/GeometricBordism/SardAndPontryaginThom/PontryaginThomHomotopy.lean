/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.UnorientedBordism.CollaredBordismGluing

/-!
# Bordism Homotopy for the Pontryagin–Thom Collapse Map

Given a smooth collared bordism `B : SmoothBordism s t` between closed `n`-manifolds embedded in
`ℝ^{n+k}` (`n + 1 < k`, `n + k + 1 ≤ N`), this file proves `ptHomotopyClass_eq_of_smoothBordism`:
the Pontryagin–Thom collapse maps of `s` and `t` define the same class in
`PointedHomotopyGroup (n + k) (MO k N)`.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped Manifold ContDiff RealInnerProductSpace Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups

namespace SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

/-! ### 1. Reindexing isometry and open immersion locus -/

section Helpers

/-- Linear isometry reindexing `ℝ^{n+k+1} ≃ₗᵢ[ℝ] ℝ^{(n+1)+k}` preserving coordinate indices. -/
private def assocEquiv (n k : ℕ) :
    EuclideanSpace ℝ (Fin (n + k + 1)) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin ((n + 1) + k)) where
  toFun v := WithLp.toLp 2 fun i => v ⟨i.1, by omega⟩
  invFun w := WithLp.toLp 2 fun i => w ⟨i.1, by omega⟩
  map_add' _ _ := by ext i; rfl
  map_smul' _ _ := by ext i; rfl
  left_inv _ := by ext i; rfl
  right_inv _ := by ext i; rfl
  norm_map' v := by
    have hsq : ‖(WithLp.toLp 2 fun i : Fin ((n + 1) + k) => v ⟨i.1, by omega⟩ :
        EuclideanSpace ℝ (Fin ((n + 1) + k)))‖ ^ 2 = ‖v‖ ^ 2 := by
      simp only [EuclideanSpace.norm_sq_eq]
      exact Fintype.sum_equiv (finCongr (by omega : (n + 1) + k = n + k + 1)) _ _ fun _ => rfl
    change ‖(WithLp.toLp 2 fun i : Fin ((n + 1) + k) => v ⟨i.1, by omega⟩ :
        EuclideanSpace ℝ (Fin ((n + 1) + k)))‖ = ‖v‖
    nlinarith [norm_nonneg v, norm_nonneg (WithLp.toLp 2 fun i : Fin ((n + 1) + k) => v ⟨i.1, by omega⟩ :
      EuclideanSpace ℝ (Fin ((n + 1) + k)))]

/-- Extensionality for `Bundle.TotalSpace` of the tautological bundle over `Grassmannian k N`. -/
lemma tautTotalSpace_ext {k N : ℕ} {P₁ P₂ : Grassmannian k N}
    {v₁ : TautFiber k N P₁} {v₂ : TautFiber k N P₂} (hP : P₁ = P₂) (hv : v₁.1 = v₂.1) :
    (⟨P₁, v₁⟩ : Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) (TautFiber k N)) = ⟨P₂, v₂⟩ := by
  subst hP; congr 1; exact Subtype.ext hv

private lemma padVec_assocEquiv {n k N : ℕ} (hN1 : n + k + 1 ≤ N) (v : EuclideanSpace ℝ (Fin (n + k + 1))) :
    padVec (by omega : (n + 1) + k ≤ N) (assocEquiv n k v) = padVec hN1 v := by
  ext i; by_cases hi : i.1 < n + k + 1
  · rw [padVec_apply_lt (by omega : (n + 1) + k ≤ N) _ (by omega), padVec_apply_lt hN1 _ hi]; rfl
  · rw [padVec_apply_ge (by omega : (n + 1) + k ≤ N) _ (by omega), padVec_apply_ge hN1 _ (not_lt.mp hi)]

private lemma isOpen_immersionSet {m d : ℕ} {U : Type*}
    [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin m)) U] [IsManifold (𝓡 m) ∞ U]
    {E : U → EuclideanSpace ℝ (Fin d)} (hE : ContMDiff (𝓡 m) (𝓡 d) ∞ E) :
    IsOpen {z : U | Injective (mfderiv (𝓡 m) (𝓡 d) E z)} := by
  rw [isOpen_iff_mem_nhds]; intro z₀ hz₀
  let c := chartAt (EuclideanSpace ℝ (Fin m)) z₀
  have hc : c ∈ atlas (EuclideanSpace ℝ (Fin m)) U := chart_mem_atlas _ z₀
  let Φ : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin d) := E ∘ c.symm
  have hΦ : ContDiffOn ℝ ∞ Φ c.target := by
    have h1 : ContMDiffOn (𝓡 m) (𝓡 d) ∞ Φ c.target :=
      hE.comp_contMDiffOn (contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 m) (n := ∞)
        (IsManifold.subset_maximalAtlas hc))
    simpa [contMDiffOn_iff_contDiffOn] using h1
  have hcont_fd : ContinuousOn (fun y => fderiv ℝ Φ y) c.target :=
    (hΦ.fderiv_of_isOpen (m := ∞) c.open_target (by simp)).continuousOn
  let L₀ : EuclideanSpace ℝ (Fin m) →L[ℝ] EuclideanSpace ℝ (Fin d) := fderiv ℝ Φ (c z₀)
  have hL₀_inj : Injective L₀ := by
    have hcd : DifferentiableAt ℝ Φ (c z₀) :=
      (hΦ.contDiffAt (c.open_target.mem_nhds (c.map_source (mem_chart_source _ z₀)))).differentiableAt (by simp)
    have h' : HasMFDerivAt (𝓡 m) (𝓡 d) E z₀ L₀ := ⟨(hE z₀).continuousAt, hcd.hasFDerivAt.hasFDerivWithinAt⟩
    exact h'.mfderiv ▸ hz₀
  have hdet0 : (L₀.adjoint.comp L₀).det ≠ 0 := by
    have hinj : Injective (L₀.adjoint.comp L₀) := fun v₁ v₂ hv => by
      have h0 : L₀.adjoint (L₀ (v₁ - v₂)) = 0 := by rw [map_sub, map_sub, sub_eq_zero]; exact hv
      have hsq : ⟪L₀ (v₁ - v₂), L₀ (v₁ - v₂)⟫ = 0 := by
        rw [← ContinuousLinearMap.adjoint_inner_left, h0, inner_zero_left]
      exact sub_eq_zero.mp (hL₀_inj ((inner_self_eq_zero.mp hsq).trans (map_zero L₀).symm))
    have hbij : Bijective (L₀.adjoint.comp L₀) :=
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    let e := LinearEquiv.ofBijective (L₀.adjoint.comp L₀).toLinearMap hbij
    exact ((LinearMap.isUnit_iff_isUnit_det _).mp
      ⟨⟨_, e.symm.toLinearMap, LinearMap.ext e.apply_symm_apply, LinearMap.ext e.symm_apply_apply⟩, rfl⟩).ne_zero
  have hcont_det : ContinuousOn (fun y => (L₀.adjoint.comp (fderiv ℝ Φ y)).det) c.target :=
    ContinuousLinearMap.continuous_det.comp_continuousOn
      ((ContinuousLinearMap.compL ℝ _ _ _ L₀.adjoint).continuous.comp_continuousOn hcont_fd)
  let V_t := c.target ∩ {y | (L₀.adjoint.comp (fderiv ℝ Φ y)).det ≠ 0}
  let W := c.source ∩ c ⁻¹' V_t
  have hW_open : IsOpen W := c.continuousOn_toFun.isOpen_inter_preimage c.open_source
    (hcont_det.isOpen_inter_preimage c.open_target isOpen_ne)
  refine Filter.mem_of_superset (hW_open.mem_nhds ⟨mem_chart_source _ z₀, c.map_source (mem_chart_source _ z₀), hdet0⟩) ?_
  intro z ⟨hzs, hzt, hdetz⟩
  have hbij := bijective_of_det_ne_zero hdetz
  have hfd_inj : Injective (fderiv ℝ Φ (c z)) := fun v₁ v₂ hv =>
    hbij.1 (by simp [ContinuousLinearMap.comp_apply, hv])
  have hmd_cs : MDifferentiableAt (𝓡 m) (𝓡 m) c.symm (c z) :=
    ((contMDiffOn_symm_of_mem_maximalAtlas (I := 𝓡 m) (n := ∞) (IsManifold.subset_maximalAtlas hc)).contMDiffAt
      (c.open_target.mem_nhds hzt)).mdifferentiableAt (by simp)
  have hmd_c : MDifferentiableAt (𝓡 m) (𝓡 m) c z :=
    ((contMDiffOn_of_mem_maximalAtlas (I := 𝓡 m) (n := ∞) (IsManifold.subset_maximalAtlas hc)).contMDiffAt
      (c.open_source.mem_nhds hzs)).mdifferentiableAt (by simp)
  have hcomp := mfderiv_comp (c z) ((hE (c.symm (c z))).mdifferentiableAt (by simp)) hmd_cs
  rw [show mfderiv (𝓡 m) (𝓡 d) Φ (c z) = fderiv ℝ Φ (c z) from mfderiv_eq_fderiv] at hcomp
  have hsurj : Surjective (mfderiv (𝓡 m) (𝓡 m) c.symm (c z)) := by
    have hi := mfderiv_comp z hmd_cs hmd_c
    have heq : (c.symm ∘ c) =ᶠ[𝓝 z] id := Filter.Eventually.mono (c.open_source.mem_nhds hzs) fun w hw => c.left_inv hw
    rw [heq.mfderiv_eq, mfderiv_id] at hi
    exact fun v => ⟨mfderiv (𝓡 m) (𝓡 m) c z v, (DFunLike.congr_fun hi v).symm⟩
  have hcongr : ∀ {a b : U} (hab : a = b), Injective (mfderiv (𝓡 m) (𝓡 d) E a) → Injective (mfderiv (𝓡 m) (𝓡 d) E b) := by
    rintro _ _ rfl h; exact h
  apply hcongr (c.left_inv hzs)
  intro v₁ v₂ hv; obtain ⟨u₁, rfl⟩ := hsurj v₁; obtain ⟨u₂, rfl⟩ := hsurj v₂
  congr 1; exact hfd_inj (by rw [hcomp]; exact hv)

private lemma exists_tubular_radius_on_compact {m d : ℕ} (hmd : m ≤ d) {M : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [IsManifold (𝓡 m) ∞ M] [T2Space M]
    {K : Set M} (hK : IsCompact K)
    {e : M → EuclideanSpace ℝ (Fin d)} (he : ContMDiff (𝓡 m) (𝓡 d) ∞ e)
    (himm : ∀ x : M, Injective (mfderiv (𝓡 m) (𝓡 d) e x)) (he_inj : Set.InjOn e K) :
    letI := chartedSpaceNormalBundle hmd he himm
    ∃ ε : ℝ, 0 < ε ∧
      Set.InjOn (normalExp m e) {q : NormalBundle m e | q.1.1 ∈ K ∧ ‖q.1.2‖ < ε} ∧
      ∀ q : NormalBundle m e, q.1.1 ∈ K → ‖q.1.2‖ < ε →
        ∃ φ : OpenPartialHomeomorph (NormalBundle m e) (EuclideanSpace ℝ (Fin d)),
          q ∈ φ.source ∧ (∀ p ∈ φ.source, φ p = normalExp m e p) := by
  let _ := chartedSpaceNormalBundle hmd he himm
  have _ := isManifold_normalBundle hmd he himm
  choose φ hφ_mem hφ_eq _ using exists_normalExp_localDiffeo_at_zero hmd he himm
  have hprod : ∀ x : M, ∃ (U : Set M) (δ : ℝ), IsOpen U ∧ x ∈ U ∧ 0 < δ ∧
      ∀ q : NormalBundle m e, q.1.1 ∈ U → ‖q.1.2‖ < δ → q ∈ (φ x).source := fun x => by
    obtain ⟨W, hW_open, hW_eq⟩ := isOpen_induced_iff.mp (φ x).open_source
    have hxW : (x, (0 : EuclideanSpace ℝ (Fin d))) ∈ W := by have := hφ_mem x; rw [← hW_eq] at this; exact this
    obtain ⟨U, B, hU_open, hB_open, hxU, h0B, hUB⟩ := isOpen_prod_iff.mp hW_open x 0 hxW
    obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hB_open 0 h0B
    refine ⟨U, δ, hU_open, hxU, hδ_pos, fun q hqU hqδ => ?_⟩
    rw [← hW_eq]; exact hUB ⟨hqU, hball (by simpa [Metric.mem_ball, dist_zero_right] using hqδ)⟩
  choose U δ hU_open hxU hδ_pos hUδ_sub using hprod
  obtain ⟨s, hs_cov⟩ := hK.elim_finite_subcover U hU_open fun x _ => mem_iUnion.mpr ⟨x, hxU x⟩
  rcases s.eq_empty_or_nonempty with rfl | hs_ne
  · exact ⟨1, zero_lt_one, fun p hp => (show p.1.1 ∈ (∅ : Set M) by simpa using hs_cov hp.1).elim,
      fun p hp => (show p.1.1 ∈ (∅ : Set M) by simpa using hs_cov hp).elim⟩
  · let ε₁ : ℝ := s.inf' hs_ne δ
    have hε₁_pos : 0 < ε₁ := (Finset.lt_inf'_iff hs_ne).mpr fun x _ => hδ_pos x
    have hloc₁ : ∀ q : NormalBundle m e, q.1.1 ∈ K → ‖q.1.2‖ < ε₁ → ∃ x : M, q ∈ (φ x).source := fun q hqK hqε => by
      have hmem : q.1.1 ∈ ⋃ x ∈ s, U x := hs_cov hqK
      simp only [mem_iUnion] at hmem; obtain ⟨x, hxs, hqx⟩ := hmem
      exact ⟨x, hUδ_sub x q hqx (lt_of_lt_of_le hqε (Finset.inf'_le δ hxs))⟩
    suffices h_inj : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧
        Set.InjOn (normalExp m e) {q : NormalBundle m e | q.1.1 ∈ K ∧ ‖q.1.2‖ < ε} by
      obtain ⟨ε, hε_pos, hε_le, hinj⟩ := h_inj
      exact ⟨ε, hε_pos, hinj, fun q hqK hqε =>
        let ⟨x, hqx⟩ := hloc₁ q hqK (lt_of_lt_of_le hqε hε_le); ⟨φ x, hqx, hφ_eq x⟩⟩
    by_contra h_no; push Not at h_no
    have h_pair : ∀ j : ℕ, ∃ p q : NormalBundle m e,
        p.1.1 ∈ K ∧ ‖p.1.2‖ < min ε₁ (1 / ((j : ℝ) + 1)) ∧
        q.1.1 ∈ K ∧ ‖q.1.2‖ < min ε₁ (1 / ((j : ℝ) + 1)) ∧
        normalExp m e p = normalExp m e q ∧ p ≠ q := fun j => by
      have hr : 0 < min ε₁ (1 / ((j : ℝ) + 1)) := lt_min hε₁_pos (by positivity)
      have hnot := h_no (min ε₁ (1 / ((j : ℝ) + 1))) hr (min_le_left _ _)
      unfold Set.InjOn at hnot; push Not at hnot
      obtain ⟨p, hp, q, hq, heq, hne⟩ := hnot; exact ⟨p, q, hp.1, hp.2, hq.1, hq.2, heq, hne⟩
    choose p q hpK hp_lt hqK hq_lt hpq_eq hpq_ne using h_pair
    let F : Filter (M × M) := Filter.map (fun j : ℕ => ((p j).1.1, (q j).1.1)) atTop
    have hF_neBot : F.NeBot := Filter.map_neBot
    obtain ⟨⟨x, y⟩, ⟨hxK, hyK⟩, hcl⟩ := (hK.prod hK).exists_clusterPt (f := F)
      (Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Filter.Eventually.of_forall fun j => ⟨hpK j, hqK j⟩)))
    have hfreq : ∀ {W : Set (M × M)}, W ∈ 𝓝 (x, y) → ∀ N₀ : ℕ, ∃ j : ℕ, N₀ ≤ j ∧ ((p j).1.1, (q j).1.1) ∈ W :=
      fun {W} hW N₀ => by
        have h1 : ∃ᶠ z in F, z ∈ W := hcl.frequently hW
        have h2 : ∃ᶠ j : ℕ in atTop, ((p j).1.1, (q j).1.1) ∈ W := Filter.frequently_map.mp h1
        exact Filter.frequently_atTop.mp h2 N₀
    have hex_eq : e x = e y := by
      by_contra hne; set d₀ : ℝ := ‖e x - e y‖
      have hd₀ : 0 < d₀ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
      have hWx : {x' : M | ‖e x' - e x‖ < d₀ / 4} ∈ 𝓝 x :=
        (isOpen_lt (he.continuous.sub continuous_const).norm continuous_const).mem_nhds (by simp [hd₀])
      have hWy : {y' : M | ‖e y' - e y‖ < d₀ / 4} ∈ 𝓝 y :=
        (isOpen_lt (he.continuous.sub continuous_const).norm continuous_const).mem_nhds (by simp [hd₀])
      obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (show (0 : ℝ) < d₀ / 4 by linarith)
      obtain ⟨j, hjN, hjx, hjy⟩ := hfreq (prod_mem_nhds hWx hWy) N₀
      have h1j : 1 / ((j : ℝ) + 1) < d₀ / 4 :=
        lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hjN)) hN₀
      have hpv : ‖(p j).1.2‖ < d₀ / 4 := (lt_of_lt_of_le (hp_lt j) (min_le_right _ _)).trans h1j
      have hqv : ‖(q j).1.2‖ < d₀ / 4 := (lt_of_lt_of_le (hq_lt j) (min_le_right _ _)).trans h1j
      have h_exp : e (p j).1.1 + (p j).1.2 = e (q j).1.1 + (q j).1.2 := hpq_eq j
      have hsub : e (p j).1.1 - e (q j).1.1 = (q j).1.2 - (p j).1.2 := by
        rw [sub_eq_sub_iff_add_eq_add]; simpa [add_comm] using h_exp
      have hdiff : e x - e y = (e x - e (p j).1.1) - (p j).1.2 + (q j).1.2 + (e (q j).1.1 - e y) := by
        calc e x - e y = (e x - e (p j).1.1) + (e (p j).1.1 - e (q j).1.1) + (e (q j).1.1 - e y) := by abel
          _ = (e x - e (p j).1.1) + ((q j).1.2 - (p j).1.2) + (e (q j).1.1 - e y) := by rw [hsub]
          _ = _ := by abel
      have hjx' : ‖e x - e (p j).1.1‖ < d₀ / 4 := by rw [norm_sub_rev]; exact hjx
      have hjy' : ‖e (q j).1.1 - e y‖ < d₀ / 4 := hjy
      linarith [norm_add_le ((e x - e (p j).1.1) - (p j).1.2 + (q j).1.2) (e (q j).1.1 - e y),
        norm_add_le ((e x - e (p j).1.1) - (p j).1.2) (q j).1.2, norm_sub_le (e x - e (p j).1.1) (p j).1.2,
        show d₀ = ‖(e x - e (p j).1.1) - (p j).1.2 + (q j).1.2 + (e (q j).1.1 - e y)‖ by rw [← hdiff]]
    have hxy : x = y := he_inj hxK hyK hex_eq; subst hxy
    obtain ⟨N₀, hN₀⟩ := exists_nat_one_div_lt (hδ_pos x)
    obtain ⟨j, hjN, hjx, hjy⟩ := hfreq (prod_mem_nhds ((hU_open x).mem_nhds (hxU x)) ((hU_open x).mem_nhds (hxU x))) N₀
    have h1j : 1 / ((j : ℝ) + 1) < δ x :=
      lt_of_le_of_lt (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.succ_le_succ hjN)) hN₀
    have hpφ : p j ∈ (φ x).source := hUδ_sub x (p j) hjx ((lt_of_lt_of_le (hp_lt j) (min_le_right _ _)).trans h1j)
    have hqφ : q j ∈ (φ x).source := hUδ_sub x (q j) hjy ((lt_of_lt_of_le (hq_lt j) (min_le_right _ _)).trans h1j)
    exact hpq_ne j ((φ x).injOn hpφ hqφ (by rw [hφ_eq x _ hpφ, hφ_eq x _ hqφ, hpq_eq j]))

private lemma normalGaussMap_eq_of_straight {n k N : ℕ} (hN1 : n + k + 1 ≤ N)
    {M U : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) U] [IsManifold (𝓡 (n + 1)) ∞ U]
    {e : M → EuclideanSpace ℝ (Fin (n + k))} (he_imm : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e x))
    {E : U → EuclideanSpace ℝ (Fin ((n + 1) + k))} (hE_imm : ∀ u, Injective (mfderiv (𝓡 (n + 1)) (𝓡 ((n + 1) + k)) E u))
    {x : M} {u : U}
    (hN_eq : ∀ v : EuclideanSpace ℝ (Fin ((n + 1) + k)),
      v ∈ normalSubspace (n + 1) E u ↔
        (assocEquiv n k).symm v (Fin.last (n + k)) = 0 ∧
        projVec (Nat.le_succ (n + k)) ((assocEquiv n k).symm v) ∈ normalSubspace n e x) :
    normalGaussMap (n + 1) E hE_imm (by omega : (n + 1) + k ≤ N) u =
      normalGaussMap n e he_imm (Nat.le_trans (Nat.le_succ _) hN1) x := by
  have hN0 : n + k ≤ N := Nat.le_trans (Nat.le_succ _) hN1
  have hN1' : (n + 1) + k ≤ N := by omega
  have hproj_eq : ∀ w : EuclideanSpace ℝ (Fin ((n + 1) + k)),
      normalProj (n + 1) E u w =
        assocEquiv n k (snocVec (n + k) (normalProj n e x (projVec (Nat.le_succ (n + k)) ((assocEquiv n k).symm w)), 0)) := by
    intro w
    set P : EuclideanSpace ℝ (Fin ((n + 1) + k)) :=
      assocEquiv n k (snocVec (n + k) (normalProj n e x (projVec (Nat.le_succ (n + k)) ((assocEquiv n k).symm w)), 0))
    have hP_mem : P ∈ normalSubspace (n + 1) E u :=
      (hN_eq P).mpr ⟨by simp [P], by simpa [P] using normalProj_mem e x _⟩
    have hdiff_orth : ∀ v ∈ normalSubspace (n + 1) E u, ⟪w - P, v⟫ = 0 := fun v hv => by
      obtain ⟨hv_last, hv_n⟩ := (hN_eq v).mp hv
      rw [← (assocEquiv n k).symm.inner_map_map (w - P) v, map_sub]
      have hv_eq : snocVec (n + k) (projVec (Nat.le_succ (n + k)) ((assocEquiv n k).symm v), 0) =
          (assocEquiv n k).symm v := by
        rw [← hv_last]; exact (snocVec (n + k)).apply_symm_apply _
      have hw_eq : snocVec (n + k) (projVec (Nat.le_succ (n + k)) ((assocEquiv n k).symm w),
          ((assocEquiv n k).symm w) (Fin.last (n + k))) = (assocEquiv n k).symm w :=
        (snocVec (n + k)).apply_symm_apply _
      have hPsym : (assocEquiv n k).symm P =
          snocVec (n + k) (normalProj n e x (projVec (Nat.le_succ (n + k)) ((assocEquiv n k).symm w)), 0) :=
        (assocEquiv n k).symm_apply_apply _
      have hsub_t : projVec (Nat.le_succ (n + k)) ((assocEquiv n k).symm w) -
          normalProj n e x (projVec (Nat.le_succ (n + k)) ((assocEquiv n k).symm w)) ∈ tangentSubspace n e x := by
        rw [normalProj_eq_id_sub]; simp [Submodule.starProjection_apply_mem]
      rw [hPsym, inner_sub_left, ← hw_eq, ← hv_eq, inner_snocVec, inner_snocVec, projVec_snocVec,
        mul_zero, mul_zero, add_zero, add_zero, ← inner_sub_left]
      exact Submodule.inner_right_of_mem_orthogonal hsub_t hv_n
    have hdiff_mem : normalProj (n + 1) E u w - P ∈ normalSubspace (n + 1) E u :=
      Submodule.sub_mem _ (normalProj_mem E u w) hP_mem
    have h0 : ⟪normalProj (n + 1) E u w - P, normalProj (n + 1) E u w - P⟫ = 0 := by
      have hwt : w - normalProj (n + 1) E u w ∈ tangentSubspace (n + 1) E u := by
        rw [normalProj_eq_id_sub]; simp [Submodule.starProjection_apply_mem]
      have h1 := Submodule.inner_right_of_mem_orthogonal hwt hdiff_mem
      have h2 := hdiff_orth (normalProj (n + 1) E u w - P) hdiff_mem
      have hsub : (w - P) - (w - normalProj (n + 1) E u w) = normalProj (n + 1) E u w - P := by abel
      calc ⟪normalProj (n + 1) E u w - P, normalProj (n + 1) E u w - P⟫
          = ⟪(w - P) - (w - normalProj (n + 1) E u w), normalProj (n + 1) E u w - P⟫ := by rw [hsub]
        _ = ⟪w - P, normalProj (n + 1) E u w - P⟫ - ⟪w - normalProj (n + 1) E u w, normalProj (n + 1) E u w - P⟫ :=
            inner_sub_left _ _ _
        _ = 0 := by rw [h2, h1, sub_zero]
    exact sub_eq_zero.mp (inner_self_eq_zero.mp h0)
  apply Subtype.ext; ext i j
  change (normalProjOp (n + 1) E hN1' u (EuclideanSpace.single j (1 : ℝ))) i =
    (normalProjOp n e hN0 x (EuclideanSpace.single j (1 : ℝ))) i
  change (padVec hN1' (normalProj (n + 1) E u (projVec hN1' (EuclideanSpace.single j (1 : ℝ))))) i =
    (padVec hN0 (normalProj n e x (projVec hN0 (EuclideanSpace.single j (1 : ℝ))))) i
  rw [hproj_eq, padVec_assocEquiv hN1]
  have hpr : projVec (Nat.le_succ (n + k)) ((assocEquiv n k).symm (projVec hN1' (EuclideanSpace.single j (1 : ℝ)))) =
      projVec hN0 (EuclideanSpace.single j (1 : ℝ)) := by ext r; rfl
  rw [hpr]
  by_cases hi : i.1 < n + k
  · rw [padVec_apply_lt hN1 _ (by omega), padVec_apply_lt hN0 _ hi]
    simpa [Fin.castSucc] using snocVec_castSucc (normalProj n e x (projVec hN0 (EuclideanSpace.single j (1 : ℝ)))) 0 ⟨i.1, hi⟩
  · by_cases hi1 : i.1 < n + k + 1
    · rw [padVec_apply_lt hN1 _ hi1, padVec_apply_ge hN0 _ (not_lt.mp hi)]
      have hlast : (⟨i.1, hi1⟩ : Fin (n + k + 1)) = Fin.last (n + k) := Fin.ext (show i.1 = n + k by omega)
      rw [hlast, snocVec_last]
    · rw [padVec_apply_ge hN1 _ (not_lt.mp hi1), padVec_apply_ge hN0 _ (not_lt.mp hi)]

end Helpers

/-! ### 2. Bordism homotopy theorem -/

set_option maxHeartbeats 400000 in
/-- Any smooth collared bordism `B : SmoothBordism s t` between closed `n`-manifolds embedded in
`ℝ^{n+k}` (`n + 1 < k`, `n + k + 1 ≤ N`) induces a compactly supported homotopy between their
Pontryagin–Thom collapse maps, so they define the same class in `PointedHomotopyGroup (n + k) (MO k N)`. -/
theorem ptHomotopyClass_eq_of_smoothBordism {n k N : ℕ} (hnk : n + 1 < k) (hN1 : n + k + 1 ≤ N)
    {s t : HausdorffSingularManifold.{0} PUnit ∞ (𝓡 n)} (B : SmoothBordism s t)
    {e_s : s.M → EuclideanSpace ℝ (Fin (n + k))} (he_s : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e_s)
    (he_s_inj : Injective e_s) (he_s_imm : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e_s x))
    (T_s : TubularNeighborhood (Nat.le_add_right n k) he_s he_s_imm)
    {e_t : t.M → EuclideanSpace ℝ (Fin (n + k))} (he_t : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e_t)
    (he_t_inj : Injective e_t) (he_t_imm : ∀ y, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) e_t y))
    (T_t : TubularNeighborhood (Nat.le_add_right n k) he_t he_t_imm) :
    ptHomotopyClass T_s (Nat.le_trans (Nat.le_succ _) hN1) =
      ptHomotopyClass T_t (Nat.le_trans (Nat.le_succ _) hN1) := by
  have hN0 : n + k ≤ N := Nat.le_trans (Nat.le_succ _) hN1
  have hN1' : (n + 1) + k ≤ N := by omega
  obtain ⟨D⟩ := exists_collared_bordism_extension hnk B he_s he_s_inj he_s_imm he_t he_t_inj he_t_imm
  let U_imm : TopologicalSpace.Opens D.U :=
    ⟨{z : D.U | Injective (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) D.E z)}, isOpen_immersionSet D.E_smooth⟩
  let A := assocEquiv n k
  let E_a : U_imm → EuclideanSpace ℝ (Fin ((n + 1) + k)) := fun z => A (D.E z.1)
  have hEa_cd : ContMDiff (𝓡 (n + 1)) (𝓡 ((n + 1) + k)) ∞ E_a :=
    A.toContinuousLinearEquiv.contDiff.contMDiff.comp (D.E_smooth.comp contMDiff_subtype_val)
  have hι_cd : ∀ z : U_imm, ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ (Subtype.val : U_imm → D.U) z :=
    fun z => contMDiff_subtype_val z
  have hι_surj : ∀ z : U_imm, Surjective (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (Subtype.val : U_imm → D.U) z) := fun z => by
    let inv : D.U → U_imm := fun w => if hw : w ∈ U_imm then ⟨w, hw⟩ else z
    have hinv : ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ inv z.1 :=
      (contMDiffAt_subtype_iff (U := U_imm) (f := inv) (x := z)).mp
        (contMDiffAt_id.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by simp [inv, w.2]))
    have hinv0 : inv z.1 = z := by simp [inv, z.2]
    have hc := mfderiv_comp z.1 (hinv0 ▸ (hι_cd z).mdifferentiableAt (by simp)) (hinv.mdifferentiableAt (by simp))
    have heq : (Subtype.val ∘ inv) =ᶠ[𝓝 z.1] id :=
      Filter.Eventually.mono (U_imm.isOpen.mem_nhds z.2) fun w hw => by
        dsimp only [inv, Function.comp_apply, id_eq]; rw [dif_pos (show w ∈ U_imm from hw)]
    rw [heq.mfderiv_eq, mfderiv_id] at hc
    have hcongr : ∀ {a : U_imm} (ha : a = z), Surjective (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) Subtype.val a) →
        Surjective (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) Subtype.val z) := by rintro _ rfl h; exact h
    exact hcongr hinv0 fun v => ⟨mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) inv z.1 v, (DFunLike.congr_fun hc v).symm⟩
  have hmf_Ea : ∀ z : U_imm,
      mfderiv (𝓡 (n + 1)) (𝓡 ((n + 1) + k)) E_a z =
        A.toContinuousLinearEquiv.toContinuousLinearMap.comp
          ((mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) D.E z.1).comp
            (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (Subtype.val : U_imm → D.U) z)) := fun z => by
    have h1 := (A.toContinuousLinearEquiv.hasFDerivAt.hasMFDerivAt.comp z
      (((D.E_smooth z.1).comp z (hι_cd z)).mdifferentiableAt (by simp)).hasMFDerivAt).mfderiv
    have h2 := mfderiv_comp z ((D.E_smooth z.1).mdifferentiableAt (by simp)) ((hι_cd z).mdifferentiableAt (by simp))
    exact h1.trans (by rw [h2]; rfl)
  have hEa_imm : ∀ z : U_imm, Injective (mfderiv (𝓡 (n + 1)) (𝓡 ((n + 1) + k)) E_a z) := fun z => by
    rw [hmf_Ea z]
    let inv : D.U → U_imm := fun w => if hw : w ∈ U_imm then ⟨w, hw⟩ else z
    have hinv : ContMDiffAt (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ inv z.1 :=
      (contMDiffAt_subtype_iff (U := U_imm) (f := inv) (x := z)).mp
        (contMDiffAt_id.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w => by simp [inv, w.2]))
    have hc := mfderiv_comp z (hinv.mdifferentiableAt (by simp)) ((hι_cd z).mdifferentiableAt (by simp))
    rw [show (inv ∘ Subtype.val) = id from funext fun w => by simp [inv, w.2], mfderiv_id] at hc
    exact A.injective.comp (z.2.comp fun v₁ v₂ hv =>
      (DFunLike.congr_fun hc v₁).trans ((congrArg (mfderiv _ _ inv z.1) hv).trans (DFunLike.congr_fun hc v₂).symm))
  have hEa_normal : ∀ (z : U_imm) (v : EuclideanSpace ℝ (Fin ((n + 1) + k))),
      v ∈ normalSubspace (n + 1) E_a z ↔ A.symm v ∈ normalSubspace (n + 1) D.E z.1 := fun z v => by
    rw [normalSubspace, normalSubspace, Submodule.mem_orthogonal, Submodule.mem_orthogonal]
    constructor
    · rintro hv _ ⟨w, rfl⟩
      obtain ⟨u, rfl⟩ := hι_surj z w
      let ew : EuclideanSpace ℝ (Fin (n + k + 1)) := mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) D.E z.1 (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) Subtype.val z u)
      have h0 := hv (mfderiv (𝓡 (n + 1)) (𝓡 ((n + 1) + k)) E_a z u) ⟨u, rfl⟩
      rw [hmf_Ea z] at h0; change ⟪A ew, v⟫ = 0 at h0
      rw [← A.symm.inner_map_map (A ew) v, A.symm_apply_apply] at h0; exact h0
    · rintro hv _ ⟨u, rfl⟩
      let ew : EuclideanSpace ℝ (Fin (n + k + 1)) := mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) D.E z.1 (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) Subtype.val z u)
      rw [hmf_Ea z]; change ⟪A ew, v⟫ = 0
      rw [← A.symm.inner_map_map (A ew) v, A.symm_apply_apply]; exact hv ew ⟨_, rfl⟩
  let K_i : Set U_imm := Subtype.val ⁻¹' D.K; let V_i : Set U_imm := Subtype.val ⁻¹' D.V
  have hKi_compact : IsCompact K_i := by
    have himg : (Subtype.val : U_imm → D.U) '' K_i = D.K := by
      ext w; exact ⟨fun ⟨_, h, e⟩ => e ▸ h, fun hw => ⟨⟨w, D.E_imm w hw⟩, hw, rfl⟩⟩
    exact U_imm.isOpen.isOpenEmbedding_subtypeVal.isInducing.isCompact_iff.mpr (himg ▸ D.K_compact)
  have hVi_open : IsOpen V_i := D.V_open.preimage continuous_subtype_val
  let _ := chartedSpaceNormalBundle (Nat.le_add_right (n + 1) k) hEa_cd hEa_imm
  obtain ⟨ε₀, hε₀_pos, hε₀_inj, hε₀_loc⟩ :=
    exists_tubular_radius_on_compact (Nat.le_add_right (n + 1) k) hKi_compact hEa_cd hEa_imm
      fun z₁ hz₁ z₂ hz₂ h => Subtype.ext (D.E_inj hz₁ hz₂ (A.injective h))
  let ε : ℝ := min (min (min ε₀ D.δ) (1 / 8)) (min T_s.radius T_t.radius) / 2
  have hε_pos : 0 < ε := by positivity [hε₀_pos, D.δ_pos, T_s.radius_pos, T_t.radius_pos]
  have hε_lt_min : ε < min (min (min ε₀ D.δ) (1 / 8)) (min T_s.radius T_t.radius) := by
    dsimp only [ε] at hε_pos ⊢; linarith
  have hε_lt_ε₀ : ε < ε₀ := hε_lt_min.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))
  have hε_lt_δ : ε < D.δ := hε_lt_min.trans_le ((min_le_left _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))
  have hε_lt_8 : ε < 1 / 8 := hε_lt_min.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε_lt_s : ε < T_s.radius := hε_lt_min.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε_lt_t : ε < T_t.radius := hε_lt_min.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let domV : Set (NormalBundle (n + 1) E_a) := {q | q.1.1 ∈ V_i ∧ ‖q.1.2‖ < ε}
  have hdomV_open : IsOpen domV :=
    (hVi_open.preimage (continuous_fst.comp continuous_subtype_val)).inter
      (isOpen_lt ((continuous_snd.comp continuous_subtype_val).norm) continuous_const)
  have hdomV_sub : domV ⊆ {q | q.1.1 ∈ K_i ∧ ‖q.1.2‖ < ε₀} := fun q hq => ⟨D.V_sub_K hq.1, hq.2.trans hε_lt_ε₀⟩
  let W_tube : Set (EuclideanSpace ℝ (Fin ((n + 1) + k))) := normalExp (n + 1) E_a '' domV
  let snocA : unitInterval × EuclideanSpace ℝ (Fin (n + k)) → EuclideanSpace ℝ (Fin ((n + 1) + k)) :=
    fun p => A (snocVec (n + k) (p.2, p.1.1))
  have hsnocA_cont : Continuous snocA :=
    A.continuous.comp ((snocVec (n + k)).continuous.comp (continuous_snd.prodMk (continuous_subtype_val.comp continuous_fst)))
  let bp := thomBasepoint (EuclideanSpace ℝ (Fin k)) (TautFiber k N)
  let H_fun : unitInterval × EuclideanSpace ℝ (Fin (n + k)) → MO k N := fun p =>
    if hz : snocA p ∈ W_tube then
      thomMk (mkTautDiskPoint (himm := hEa_imm) hN1' hε_pos hz.choose.2 hz.choose_spec.1.2)
    else bp
  have hH_at_q : ∀ (p : unitInterval × EuclideanSpace ℝ (Fin (n + k))) (q : NormalBundle (n + 1) E_a)
      (hq : q ∈ domV), normalExp (n + 1) E_a q = snocA p →
      H_fun p = thomMk (mkTautDiskPoint (himm := hEa_imm) hN1' hε_pos q.2 hq.2) := by
    intro p q hq hEq
    have hz : snocA p ∈ W_tube := ⟨q, hq, hEq⟩
    simp only [H_fun, dif_pos hz]
    have hq_eq : hz.choose = q := hε₀_inj (hdomV_sub hz.choose_spec.1) (hdomV_sub hq) (hz.choose_spec.2.trans hEq.symm)
    congr 1; apply Subtype.ext; cases hq_eq; rfl
  have hH_cont : Continuous H_fun := by
    rw [continuous_iff_continuousAt]; rintro ⟨s₀, y₀⟩
    by_cases hz₀ : snocA (s₀, y₀) ∈ W_tube
    · rcases hz₀ with ⟨q₀, hq₀, hq₀_eq⟩
      obtain ⟨φ, hq₀φ, hφ_eq⟩ := hε₀_loc q₀ (D.V_sub_K hq₀.1) (hq₀.2.trans hε_lt_ε₀)
      have hO_nbhd : IsOpen (φ '' (φ.source ∩ domV)) :=
        φ.isOpen_image_of_subset_source (φ.open_source.inter hdomV_open) inter_subset_left
      have hz₀O : snocA (s₀, y₀) ∈ φ '' (φ.source ∩ domV) := ⟨q₀, ⟨hq₀φ, hq₀⟩, (hφ_eq q₀ hq₀φ).trans hq₀_eq⟩
      let pre : TopologicalSpace.Opens (unitInterval × EuclideanSpace ℝ (Fin (n + k))) :=
        ⟨snocA ⁻¹' (φ '' (φ.source ∩ domV)), hO_nbhd.preimage hsnocA_cont⟩
      have hq_mem : ∀ p : pre, φ.symm (snocA p.1) ∈ domV := fun p => by
        rcases p.2 with ⟨q', ⟨hq'φ, hq'V⟩, hEq⟩
        exact (show φ.symm (snocA p.1) = q' by rw [← hEq, φ.left_inv hq'φ]) ▸ hq'V
      let liftDisk : pre → DiskBundle (EuclideanSpace ℝ (Fin k)) (TautFiber k N) := fun p =>
        mkTautDiskPoint (himm := hEa_imm) hN1' hε_pos (φ.symm (snocA p.1)).2 (hq_mem p).2
      have hφs_cont : ContinuousAt φ.symm (snocA (s₀, y₀)) :=
        φ.continuousOn_invFun.continuousAt (φ.open_target.mem_nhds (hq₀_eq ▸ (hφ_eq q₀ hq₀φ) ▸ φ.map_source hq₀φ))
      have hq_cont : ContinuousAt (fun p : pre => φ.symm (snocA p.1)) ⟨(s₀, y₀), hz₀O⟩ :=
        hφs_cont.comp (f := fun p : pre => snocA p.1) (hsnocA_cont.comp continuous_subtype_val).continuousAt
      have hdisk_cont : ContinuousAt liftDisk ⟨(s₀, y₀), hz₀O⟩ := by
        apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
        rw [(isInducing_tautEmbed k N).continuousAt_iff]
        change ContinuousAt (fun p : pre =>
          (normalGaussMap (n + 1) E_a hEa_imm hN1' (φ.symm (snocA p.1)).1.1,
            ε⁻¹ • padVec hN1' (φ.symm (snocA p.1)).1.2)) ⟨(s₀, y₀), hz₀O⟩
        exact ((continuous_normalGaussMap hEa_cd hEa_imm hN1').continuousAt.comp
            (continuous_fst.continuousAt.comp (continuous_subtype_val.continuousAt.comp hq_cont))).prodMk
          (((padVec hN1').continuous.continuousAt.comp
            (continuous_snd.continuousAt.comp (continuous_subtype_val.continuousAt.comp hq_cont))).const_smul ε⁻¹)
      have hcomp := continuous_thomMk.continuousAt.comp hdisk_cont
      have hsub_eq : ∀ p : pre, H_fun p.1 = thomMk (liftDisk p) := fun p => by
        rcases p.2 with ⟨q', ⟨hq'φ, hq'V⟩, hEq⟩
        have hq' : φ.symm (snocA p.1) = q' := by rw [← hEq, φ.left_inv hq'φ]
        rw [hH_at_q p.1 q' hq'V ((hφ_eq q' hq'φ).symm.trans hEq)]
        congr 1; apply Subtype.ext; simp only [liftDisk]; cases hq'; rfl
      exact (pre.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨(s₀, y₀), hz₀O⟩)).mp
        (hcomp.congr (Filter.Eventually.of_forall fun p => (hsub_eq p).symm))
    · rw [ContinuousAt, Filter.tendsto_def]; intro U_bp hU_bp
      have hU' : U_bp ∈ 𝓝 bp := by simpa [H_fun, hz₀] using hU_bp
      obtain ⟨U₀, hU₀_sub, hU₀_open, hU₀_mem⟩ := mem_nhds_iff.mp hU'
      obtain ⟨r, hr0, hr1, hrU⟩ := exists_radius_lt_one_of_nhds_thomBasepoint hU₀_open hU₀_mem
      let C_r := normalExp (n + 1) E_a '' {q : NormalBundle (n + 1) E_a | q.1.1 ∈ K_i ∧ ‖q.1.2‖ ≤ r * ε}
      have hCr_closed : IsClosed C_r := by
        let S : Set (U_imm × EuclideanSpace ℝ (Fin ((n + 1) + k))) :=
          {p | p.1 ∈ K_i ∧ p.2 ∈ Metric.closedBall 0 (r * ε) ∧ p.2 ∈ normalSubspace (n + 1) E_a p.1}
        have hS_comp : IsCompact S := by
          refine (hKi_compact.prod (isCompact_closedBall 0 (r * ε))).of_isClosed_subset ?_ (fun _ hp => ⟨hp.1, hp.2.1⟩)
          have hnorm_closed : IsClosed {p : U_imm × EuclideanSpace ℝ (Fin ((n + 1) + k)) | p.2 ∈ normalSubspace (n + 1) E_a p.1} := by
            have heq : {p : U_imm × EuclideanSpace ℝ (Fin ((n + 1) + k)) | p.2 ∈ normalSubspace (n + 1) E_a p.1} =
                {p | normalProj (n + 1) E_a p.1 p.2 = p.2} := by
              ext ⟨u, v⟩; exact ⟨fun hv => normalProj_eq_self hv, fun hv => by
                have hv' : normalProj (n + 1) E_a u v = v := hv
                show v ∈ normalSubspace (n + 1) E_a u; rw [← hv']; exact normalProj_mem E_a u v⟩
            rw [heq]
            have h1 := (contMDiff_normalProj hEa_cd hEa_imm).continuous
            exact isClosed_eq ((h1.comp continuous_fst).clm_apply continuous_snd) continuous_snd
          exact (hKi_compact.isClosed.preimage continuous_fst).inter
            ((isClosed_closedBall.preimage continuous_snd).inter hnorm_closed)
        have hCr_eq : C_r = (fun p : U_imm × EuclideanSpace ℝ (Fin ((n + 1) + k)) => E_a p.1 + p.2) '' S := by
          ext y; constructor
          · rintro ⟨q, ⟨hqK, hqr⟩, rfl⟩; exact ⟨q.1, ⟨hqK, by simpa [Metric.mem_closedBall] using hqr, q.2⟩, rfl⟩
          · rintro ⟨⟨u, v⟩, ⟨huK, hvr, hvn⟩, rfl⟩; exact ⟨⟨(u, v), hvn⟩, ⟨huK, by simpa [Metric.mem_closedBall] using hvr⟩, rfl⟩
        rw [hCr_eq]; exact (hS_comp.image ((hEa_cd.continuous.comp continuous_fst).add continuous_snd)).isClosed
      have hz₀_notCr : snocA (s₀, y₀) ∉ C_r := by
        rintro ⟨q, ⟨hqK, hqr⟩, hEq⟩
        have hqv : ‖q.1.2‖ < ε := lt_of_le_of_lt hqr (by nlinarith)
        have hsym := congrArg A.symm hEq; simp only [snocA, normalExp, E_a, map_add, A.symm_apply_apply] at hsym
        have hlast_diff : |(D.E q.1.1) (Fin.last (n + k)) - s₀.1| < 1 / 8 := by
          have h1 := congrArg (fun v => v (Fin.last (n + k))) hsym; simp only [PiLp.add_apply, snocVec_last] at h1
          rw [show (D.E q.1.1) (Fin.last (n + k)) - s₀.1 = -(A.symm q.1.2) (Fin.last (n + k)) by linarith, abs_neg]
          exact (abs_last_le_norm (A.symm q.1.2)).trans_lt (by rw [A.symm.norm_map]; exact hqv.trans hε_lt_8)
        exact hz₀ ⟨q, ⟨D.mem_V_of_last q.1.1 hqK
          (by linarith [(abs_lt.mp hlast_diff).1, s₀.2.1]) (by linarith [(abs_lt.mp hlast_diff).2, s₀.2.2]), hqv⟩, hEq⟩
      refine Filter.mem_of_superset ((hCr_closed.isOpen_compl.preimage hsnocA_cont).mem_nhds hz₀_notCr) fun p hp => ?_
      show H_fun p ∈ U_bp
      by_cases hzt : snocA p ∈ W_tube
      · rcases hzt with ⟨q, hqV, hEq⟩
        rw [hH_at_q p q hqV hEq]
        have hgt : r * ε < ‖q.1.2‖ := by by_contra hle; exact hp ⟨q, ⟨D.V_sub_K hqV.1, not_lt.mp hle⟩, hEq⟩
        refine hU₀_sub (hrU _ ?_); show r < ‖ε⁻¹ • padVec hN1' q.1.2‖
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε_pos), norm_padVec]
        exact (lt_inv_mul_iff₀ hε_pos).mpr (by linarith)
      · rw [show H_fun p = bp from dif_neg hzt]; exact hU₀_sub hU₀_mem
  -- Unified endpoint helper for `s = 0` and `s = 1`:
  have hEndpoint : ∀ {M : Type} [TopologicalSpace M] [CompactSpace M] [T2Space M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
      {eM : M → EuclideanSpace ℝ (Fin (n + k))} {heM : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ eM}
      {heM_imm : ∀ x, Injective (mfderiv (𝓡 n) (𝓡 (n + k)) eM x)}
      (TM : TubularNeighborhood (Nat.le_add_right n k) heM heM_imm) (hεM : ε < TM.radius)
      (s_end : unitInterval) (pt : M → ℝ → D.U)
      (hpt_K : ∀ x, pt x s_end.1 ∈ D.K) (hpt_E : ∀ x, D.E (pt x s_end.1) = snocVec (n + k) (eM x, s_end.1))
      (hcap : ∀ z ∈ D.K, |(D.E z) (Fin.last (n + k)) - s_end.1| < D.δ → ∃ x : M, z = pt x ((D.E z) (Fin.last (n + k))))
      (hns : ∀ x τ, |τ - s_end.1| < D.δ → ∀ v : EuclideanSpace ℝ (Fin (n + k + 1)),
        v ∈ normalSubspace (n + 1) D.E (pt x τ) ↔ v (Fin.last (n + k)) = 0 ∧ projVec (Nat.le_succ (n + k)) v ∈ normalSubspace n eM x),
      ∀ y, H_fun (s_end, y) = ptCollapseMapAt TM hN0 ε hε_pos hεM.le y := by
    intro M _ _ _ _ _ eM heM heM_imm TM hεM s_end pt hpt_K hpt_E hcap hns y
    by_cases hy : ∃ hyT : y ∈ TM.nbhd, ‖TM.fiberVec ⟨y, hyT⟩‖ < ε
    · rcases hy with ⟨hyT, hfv⟩
      let x := TM.retract ⟨y, hyT⟩; let w := TM.fiberVec ⟨y, hyT⟩
      let u : U_imm := ⟨pt x s_end.1, D.E_imm _ (hpt_K x)⟩
      have huV : u ∈ V_i := D.mem_V_of_last u.1 (hpt_K x)
        (by rw [hpt_E x, snocVec_last]; linarith [s_end.2.1]) (by rw [hpt_E x, snocVec_last]; linarith [s_end.2.2])
      let v : EuclideanSpace ℝ (Fin ((n + 1) + k)) := A (snocVec (n + k) (w, 0))
      have hv_n : v ∈ normalSubspace (n + 1) E_a u := by
        rw [hEa_normal, A.symm_apply_apply, hns x s_end.1 (by simpa using D.δ_pos)]
        exact ⟨snocVec_last w 0, by simpa using TM.fiberVec_mem_normal ⟨y, hyT⟩⟩
      have hv_norm : ‖v‖ = ‖w‖ := by
        rw [show ‖v‖ = ‖snocVec (n + k) (w, 0)‖ from A.norm_map _]
        have hsq : ‖snocVec (n + k) (w, 0)‖ ^ 2 = ‖w‖ ^ 2 := by simp [norm_sq_snocVec]
        nlinarith [norm_nonneg (snocVec (n + k) (w, 0)), norm_nonneg w]
      have hEq : normalExp (n + 1) E_a ⟨(u, v), hv_n⟩ = snocA (s_end, y) := by
        change A (D.E (pt x s_end.1)) + A (snocVec (n + k) (w, 0)) = A (snocVec (n + k) (y, s_end.1))
        rw [hpt_E x, ← map_add, ← map_add, Prod.mk_add_mk, add_zero, (TM.val_eq_emb_add_fiberVec ⟨y, hyT⟩).symm]
      rw [hH_at_q (s_end, y) ⟨(u, v), hv_n⟩ ⟨huV, hv_norm ▸ hfv⟩ hEq,
        show ptCollapseMapAt TM hN0 ε hε_pos hεM.le y = _ from ptCollapseFunAt_of_mem TM hN0 hε_pos hyT hfv]
      congr 1; apply Subtype.ext; apply tautTotalSpace_ext
      · exact normalGaussMap_eq_of_straight hN1 heM_imm hEa_imm fun vv => by
          rw [hEa_normal]; exact hns x s_end.1 (by simpa using D.δ_pos) (A.symm vv)
      · change ε⁻¹ • padVec hN1' v = ε⁻¹ • padVec hN0 w
        rw [show v = A (snocVec (n + k) (w, 0)) from rfl, padVec_assocEquiv hN1]
        congr 1; ext i; by_cases hi : i.1 < n + k
        · rw [padVec_apply_lt hN1 _ (by omega), padVec_apply_lt hN0 _ hi]
          simpa [Fin.castSucc] using snocVec_castSucc w 0 ⟨i.1, hi⟩
        · by_cases hi1 : i.1 < n + k + 1
          · rw [padVec_apply_lt hN1 _ hi1, padVec_apply_ge hN0 _ (not_lt.mp hi)]
            have hlast : (⟨i.1, hi1⟩ : Fin (n + k + 1)) = Fin.last (n + k) := Fin.ext (show i.1 = n + k by omega)
            rw [hlast, snocVec_last]
          · rw [padVec_apply_ge hN1 _ (not_lt.mp hi1), padVec_apply_ge hN0 _ (not_lt.mp hi)]
    · have hnotW : snocA (s_end, y) ∉ W_tube := by
        rintro ⟨q, hqV, hEq⟩
        have hsym := congrArg A.symm hEq; simp only [snocA, normalExp, E_a, map_add, A.symm_apply_apply] at hsym
        have hlast := congrArg (fun v => v (Fin.last (n + k))) hsym; simp only [PiLp.add_apply, snocVec_last] at hlast
        have hE_abs : |(D.E q.1.1.1) (Fin.last (n + k)) - s_end.1| < D.δ := by
          rw [show (D.E q.1.1.1) (Fin.last (n + k)) - s_end.1 = -(A.symm q.1.2) (Fin.last (n + k)) by linarith, abs_neg]
          exact (abs_last_le_norm (A.symm q.1.2)).trans_lt (by rw [A.symm.norm_map]; exact hqV.2.trans hε_lt_δ)
        obtain ⟨x, hx⟩ := hcap q.1.1.1 (D.V_sub_K hqV.1) hE_abs
        have hvn : A.symm q.1.2 ∈ normalSubspace (n + 1) D.E (pt x ((D.E q.1.1.1) (Fin.last (n + k)))) := by
          rw [← hx, ← hEa_normal]; exact q.2
        have hns' := (hns x ((D.E q.1.1.1) (Fin.last (n + k))) hE_abs (A.symm q.1.2)).mp hvn
        have hτ : (D.E q.1.1.1) (Fin.last (n + k)) = s_end.1 := by linarith [hns'.1]
        rw [hτ] at hx
        let w := projVec (Nat.le_succ (n + k)) (A.symm q.1.2)
        have hw_norm : ‖w‖ < ε := by
          have hsq : ‖A.symm q.1.2‖ ^ 2 = ‖w‖ ^ 2 + ((A.symm q.1.2) (Fin.last (n + k))) ^ 2 := by
            have h := norm_sq_snocVec w ((A.symm q.1.2) (Fin.last (n + k)))
            rwa [show snocVec (n + k) (w, (A.symm q.1.2) (Fin.last (n + k))) = A.symm q.1.2 from
              (snocVec (n + k)).apply_symm_apply _] at h
          rw [hns'.1, A.symm.norm_map] at hsq
          have hnw : ‖w‖ = ‖q.1.2‖ := by nlinarith [norm_nonneg w, norm_nonneg q.1.2]
          exact hnw.symm ▸ hqV.2
        have hy_exp : normalExp n eM ⟨(x, w), hns'.2⟩ = y := by
          have := congrArg (projVec (Nat.le_succ (n + k))) hsym
          rw [projVec_snocVec, map_add, hx, hpt_E x, projVec_snocVec] at this; exact this
        let _ := chartedSpaceNormalBundle (Nat.le_add_right n k) heM heM_imm
        let pd : NormalOpenDiskBundle n eM TM.radius := ⟨⟨(x, w), hns'.2⟩, hw_norm.trans hεM⟩
        have hyT : y ∈ TM.nbhd := by rw [← hy_exp, ← TM.diffeo_val pd]; exact (TM.diffeo pd).2
        have hsub : (⟨y, hyT⟩ : TM.nbhd) = TM.diffeo pd := Subtype.ext (by rw [TM.diffeo_val pd, hy_exp])
        have hfv : TM.fiberVec ⟨y, hyT⟩ = w := by rw [hsub]; simp [TubularNeighborhood.fiberVec, pd]
        exact hy ⟨hyT, hfv ▸ hw_norm⟩
      have hL : H_fun (s_end, y) = bp := dif_neg hnotW
      have hR : ptCollapseMapAt TM hN0 ε hε_pos hεM.le y = bp := by
        by_cases hyT : y ∈ TM.nbhd
        · exact ptCollapseFunAt_of_ge TM hN0 hε_pos hyT (not_lt.mp fun hlt => hy ⟨hyT, hlt⟩)
        · exact ptCollapseFunAt_of_not_mem TM hN0 hε_pos hyT
      exact hL.trans hR.symm
  have h0_val : ((0 : unitInterval) : ℝ) = 0 := rfl; have h1_val : ((1 : unitInterval) : ℝ) = 1 := rfl
  have hH0 := hEndpoint T_s hε_lt_s 0 D.leftPt (fun x => D.leftPt_mem_K x 0 (by norm_num) D.δ_pos)
    (fun x => D.leftPt_E x 0 (by norm_num) D.δ_pos)
    (fun z hz habs => by rw [h0_val, sub_zero] at habs; exact D.left_collar_capture z hz (by linarith [(abs_lt.mp habs).1, D.δ_le]) (abs_lt.mp habs).2)
    (fun x τ habs v => by rw [h0_val, sub_zero] at habs; exact D.left_normalSubspace x τ (by linarith [(abs_lt.mp habs).1, D.δ_le]) (abs_lt.mp habs).2 v)
  have hH1 := hEndpoint T_t hε_lt_t 1 D.rightPt (fun y => D.rightPt_mem_K y 1 (by linarith [D.δ_pos]) (by norm_num))
    (fun y => D.rightPt_E y 1 (by linarith [D.δ_pos]) (by norm_num))
    (fun z hz habs => by rw [h1_val] at habs; exact D.right_collar_capture z hz (by linarith [(abs_lt.mp habs).1]) (by linarith [(abs_lt.mp habs).2, D.δ_le]))
    (fun y τ habs v => by rw [h1_val] at habs; exact D.right_normalSubspace y τ (by linarith [(abs_lt.mp habs).1]) (by linarith [(abs_lt.mp habs).2, D.δ_le]) v)
  obtain ⟨M, hM⟩ := (D.K_compact.image D.E_smooth.continuous).isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin (n + k + 1)))
  let R := max M 0 + ε + 1
  have hHR : ∀ (s₀ : unitInterval) (y : EuclideanSpace ℝ (Fin (n + k))), y ∉ Metric.ball 0 R → H_fun (s₀, y) = bp := by
    intro s₀ y hy; apply dif_neg; rintro ⟨q, hqV, hEq⟩
    have hqM : ‖D.E q.1.1.1‖ < M := by simpa [Metric.mem_ball, dist_zero_right] using hM ⟨q.1.1.1, D.V_sub_K hqV.1, rfl⟩
    have hy_le : ‖y‖ ≤ ‖snocVec (n + k) (y, s₀.1)‖ := by
      have hsq := norm_sq_snocVec y s₀.1
      nlinarith [norm_nonneg y, norm_nonneg (snocVec (n + k) (y, s₀.1)), sq_nonneg (s₀.1 : ℝ)]
    have hsnoc_le : ‖snocVec (n + k) (y, s₀.1)‖ ≤ ‖D.E q.1.1.1‖ + ‖q.1.2‖ := by
      have h1 : ‖snocA (s₀, y)‖ = ‖snocVec (n + k) (y, s₀.1)‖ := A.norm_map _
      rw [← h1, ← hEq]; exact (norm_add_le _ _).trans (by rw [A.norm_map])
    exact hy (by simp only [Metric.mem_ball, dist_zero_right, R]; linarith [le_max_left M 0, hqV.2])
  rw [← ptHomotopyClassAt_eq_ptHomotopyClass T_s hN0 ε hε_pos hε_lt_s.le,
      ← ptHomotopyClassAt_eq_ptHomotopyClass T_t hN0 ε hε_pos hε_lt_t.le]
  exact homotopyGroupClassOfBallSupport_eq_of_homotopy _ _ ⟨H_fun, hH_cont⟩ hH0 hH1 hHR

end SymmetryPhysics.Topology.GeometricBordism.PontryaginThom
