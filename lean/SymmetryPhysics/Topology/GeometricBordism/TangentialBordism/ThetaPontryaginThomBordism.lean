/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.TangentialBordism.ThetaPontryaginThomCollapse

/-!
# Direct `ThetaBordism` Homotopy Invariance for the Generalized Collapse Map

Proves that any collared `θ`-bordism `B : ThetaBordism hN1 s t` induces a ball-supported homotopy
in `HalfSmash X (Mθ θ) (mthetaBase θ)` between the generalized Pontryagin–Thom collapse maps of
`s` and `t`, requiring no compactness assumptions on `X` or `θ.B`:

1. `collar_normalSubspace`: normal subspace characterization on any straight open collar.
2. `thetaPtHomotopyClass_eq_of_thetaBordism`: direct bordism homotopy invariance over the compact
   extended `[-δ/2, L + δ/2]`-slab of `B`.
-/

noncomputable section

open Set Function Filter Topology Metric Matrix
open scoped Manifold ContDiff RealInnerProductSpace unitInterval Classical
open SymmetryPhysics.Topology.GeometricBordism.Tubular
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.HomotopyGroups
open SymmetryPhysics.Topology.GeometricBordism.PontryaginThom

namespace SymmetryPhysics.Topology.GeometricBordism.Theta

/-! ### 1. Compact-Slab Tubular Radius & Collar Normal Subspace -/

section BordismTubular

private lemma exists_tubular_radius_on_compact_theta {m d : ℕ} (hmd : m ≤ d) {M : Type*}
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
      fun {W} hW N₀ => Filter.frequently_atTop.mp (Filter.frequently_map.mp (hcl.frequently hW)) N₀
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

/-- Extensionality for `Bundle.TotalSpace` of the pullback tautological bundle `θ.tautBundle`. -/
lemma thetaTotalSpace_ext {k N : ℕ} {θ : TangentialStructure k N} {b₁ b₂ : θ.B}
    {v₁ : θ.tautBundle b₁} {v₂ : θ.tautBundle b₂} (hb : b₁ = b₂) (hv : v₁.1 = v₂.1) :
    (⟨b₁, v₁⟩ : Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) θ.tautBundle) = ⟨b₂, v₂⟩ := by
  subst hb; congr 1; exact Subtype.ext hv

/-- On any straight open collar `M × J ≃ₘ^∞ O ⊆ U` with `E (col (x, r)) = snocVec (e x, r)`,
the normal subspace of `E` sits orthogonally in `ℝ^{n+k} × {0}`. -/
lemma collar_normalSubspace {n k : ℕ} {M U : Type*}
    [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M]
    [TopologicalSpace U] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) U] [IsManifold (𝓡 (n + 1)) ∞ U]
    {J : TopologicalSpace.Opens ℝ} {O : TopologicalSpace.Opens U}
    (col : Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) (M × J) O ∞)
    {e : M → EuclideanSpace ℝ (Fin (n + k))} (he : ContMDiff (𝓡 n) (𝓡 (n + k)) ∞ e)
    {E : U → EuclideanSpace ℝ (Fin (n + k + 1))} (hE : ContMDiff (𝓡 (n + 1)) (𝓡 (n + k + 1)) ∞ E)
    (hcol_E : ∀ (x : M) (r : J), E (col (x, r)).1 = snocVec (n + k) (e x, r.1))
    (x : M) (r : J) (v : EuclideanSpace ℝ (Fin (n + k + 1))) :
    v ∈ normalSubspace (n + 1) E (col (x, r)).1 ↔
      v (Fin.last (n + k)) = 0 ∧ projVec (Nat.le_succ (n + k)) v ∈ normalSubspace n e x := by
  let g : M × J → U := fun p => (col p).1
  have hg_cd : ContMDiff ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) ∞ g :=
    contMDiff_subtype_val.comp col.contMDiff
  have hg_surj : Surjective (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) g (x, r)) := by
    let inv : U → M × J := fun u => if hu : u ∈ O then col.symm ⟨u, hu⟩ else (x, r)
    have hinv : ContMDiffAt (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) ∞ inv (col (x, r)).1 :=
      (contMDiffAt_subtype_iff (U := O) (f := inv) (x := col (x, r))).mp
        (col.symm.contMDiff.contMDiffAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun w => by simp [inv, w.2]))
    have hc := mfderiv_comp (col (x, r)).1
      (show MDifferentiableAt _ _ g (inv (col (x, r)).1) by
        simp only [inv, (col (x, r)).2, ↓reduceDIte, col.symm_apply_apply]
        exact (hg_cd (x, r)).mdifferentiableAt (by simp))
      (hinv.mdifferentiableAt (by simp))
    have heq : (g ∘ inv) =ᶠ[𝓝 (col (x, r)).1] id :=
      Filter.Eventually.mono (O.isOpen.mem_nhds (col (x, r)).2) fun u hu => by
        change (col (if hu' : u ∈ O then col.symm ⟨u, hu'⟩ else (x, r))).1 = u
        rw [dif_pos (show u ∈ O from hu), col.apply_symm_apply]
    rw [heq.mfderiv_eq, mfderiv_id] at hc
    have hinv0 : inv (col (x, r)).1 = (x, r) := by simp [inv, (col (x, r)).2]
    have hcongr : ∀ {a : M × J} (_ : a = (x, r)),
        Surjective (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) g a) →
        Surjective (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) g (x, r)) := by
      rintro _ rfl h; exact h
    exact hcongr hinv0 fun w => ⟨mfderiv (𝓡 (n + 1)) ((𝓡 n).prod 𝓘(ℝ, ℝ)) inv (col (x, r)).1 w,
      (DFunLike.congr_fun hc w).symm⟩
  have hcomp_deriv : ∀ u : TangentSpace ((𝓡 n).prod 𝓘(ℝ, ℝ)) (x, r),
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E (col (x, r)).1
        (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) g (x, r) u) : EuclideanSpace ℝ (Fin (n + k + 1))) =
      snocVec (n + k) ((mfderiv (𝓡 n) (𝓡 (n + k)) e x u.1 : EuclideanSpace ℝ (Fin (n + k))), u.2) := fun u => by
    have h1 := mfderiv_comp (x, r) ((hE (col (x, r)).1).mdifferentiableAt (by simp))
      ((hg_cd (x, r)).mdifferentiableAt (by simp))
    have hEg : (E ∘ g) = (snocVec (n + k)) ∘ (Prod.map e (Subtype.val : J → ℝ)) :=
      funext fun ⟨x', r'⟩ => hcol_E x' r'
    have hsub : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : J → ℝ) r
        (ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) r)) :=
      ⟨continuous_subtype_val.continuousAt,
        ((hasFDerivAt_id r.1).congr_of_eventuallyEq
          (Filter.Eventually.mono ((chartAt ℝ r).open_target.mem_nhds
            ((chartAt ℝ r).map_source (mem_chart_source _ r))) fun t ht => by
            change ((chartAt ℝ r).symm t).1 = t
            exact (chartAt ℝ r).right_inv ht)).hasFDerivWithinAt⟩
    have h2 := ((he x).mdifferentiableAt (by simp)).hasMFDerivAt.prodMap (p := (x, r)) hsub
    have hsnoc : HasMFDerivAt ((𝓡 (n + k)).prod 𝓘(ℝ, ℝ)) (𝓡 (n + k + 1)) (snocVec (n + k)) (e x, r.1)
        (snocVec (n + k)).toContinuousLinearEquiv.toContinuousLinearMap :=
      ⟨(snocVec (n + k)).continuous.continuousAt,
        (snocVec (n + k)).toContinuousLinearEquiv.toContinuousLinearMap.hasFDerivAt.hasFDerivWithinAt⟩
    have h3 := hsnoc.comp (x, r) h2
    have hEq := h1.symm.trans (by rw [hEg]; exact h3.mfderiv)
    have hsub_mf : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : J → ℝ) r =
        ContinuousLinearMap.id ℝ (TangentSpace 𝓘(ℝ, ℝ) r) := hsub.mfderiv
    have h4 := DFunLike.congr_fun hEq u
    exact h4.trans (by
      change snocVec (n + k) ((mfderiv (𝓡 n) (𝓡 (n + k)) e x u.1 : EuclideanSpace ℝ (Fin (n + k))),
        mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (Subtype.val : J → ℝ) r u.2) = _
      rw [hsub_mf]; rfl)
  rw [normalSubspace, Submodule.mem_orthogonal, normalSubspace, Submodule.mem_orthogonal]
  constructor
  · intro hv
    have hlast : v (Fin.last (n + k)) = 0 := by
      let u0 : TangentSpace ((𝓡 n).prod 𝓘(ℝ, ℝ)) (x, r) := (0, 1)
      let ev : EuclideanSpace ℝ (Fin (n + k + 1)) :=
        mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E (col (x, r)).1 (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) g (x, r) u0)
      have h0 : ⟪ev, v⟫ = 0 := hv ev ⟨mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) g (x, r) u0, rfl⟩
      have hev : ev = snocVec (n + k) (0, 1) := by
        have h := hcomp_deriv u0; change ev = snocVec (n + k) ((mfderiv (𝓡 n) (𝓡 (n + k)) e x 0 : EuclideanSpace ℝ (Fin (n + k))), 1) at h
        rwa [map_zero] at h
      rw [hev] at h0
      have hv_eq : snocVec (n + k) (projVec (Nat.le_succ (n + k)) v, v (Fin.last (n + k))) = v :=
        (snocVec (n + k)).apply_symm_apply v
      rw [← hv_eq, inner_snocVec] at h0; simpa using h0
    refine ⟨hlast, ?_⟩
    rintro _ ⟨t, rfl⟩
    let u1 : TangentSpace ((𝓡 n).prod 𝓘(ℝ, ℝ)) (x, r) := (t, 0)
    let we : EuclideanSpace ℝ (Fin (n + k)) := mfderiv (𝓡 n) (𝓡 (n + k)) e x t
    let ev : EuclideanSpace ℝ (Fin (n + k + 1)) :=
      mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E (col (x, r)).1 (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) g (x, r) u1)
    have h0 : ⟪ev, v⟫ = 0 := hv ev ⟨mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) g (x, r) u1, rfl⟩
    have hev : ev = snocVec (n + k) (we, 0) := hcomp_deriv u1
    rw [hev] at h0
    have hv_eq : snocVec (n + k) (projVec (Nat.le_succ (n + k)) v, v (Fin.last (n + k))) = v :=
      (snocVec (n + k)).apply_symm_apply v
    rw [← hv_eq, inner_snocVec] at h0; simp only [zero_mul, add_zero] at h0; exact h0
  · rintro ⟨hlast, hv⟩ _ ⟨w, rfl⟩
    obtain ⟨u, rfl⟩ := hg_surj w
    let we : EuclideanSpace ℝ (Fin (n + k)) := mfderiv (𝓡 n) (𝓡 (n + k)) e x u.1
    let r_u : ℝ := u.2
    let ev : EuclideanSpace ℝ (Fin (n + k + 1)) :=
      mfderiv (𝓡 (n + 1)) (𝓡 (n + k + 1)) E (col (x, r)).1 (mfderiv ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) g (x, r) u)
    change ⟪ev, v⟫ = 0
    have hev : ev = snocVec (n + k) (we, r_u) := hcomp_deriv u
    rw [hev]
    have hv_eq : snocVec (n + k) (projVec (Nat.le_succ (n + k)) v, v (Fin.last (n + k))) = v :=
      (snocVec (n + k)).apply_symm_apply v
    rw [← hv_eq, inner_snocVec, hlast, mul_zero, add_zero]
    exact hv we ⟨u.1, rfl⟩

/-- Disk bundle point in `θ.tautBundle` from a normal vector to `B : ThetaBordism hN1 s t`. -/
private def mkBordismThetaDisk {n k N : ℕ} {hN : n + k ≤ N} {hN1 : n + k + 1 ≤ N}
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    {s t : ThetaSingularManifold n k N hN θ X} (B : ThetaBordism hN1 s t)
    {ε : ℝ} (hε0 : 0 < ε) (q : NormalBundle (n + 1) B.E) (hlt : ‖q.1.2‖ < ε) :
    DiskBundle (EuclideanSpace ℝ (Fin k)) θ.tautBundle :=
  ⟨Bundle.TotalSpace.mk (B.lift.lift q.1.1)
    ⟨ε⁻¹ • padVec hN1 q.1.2, by
      rw [B.lift.map_lift q.1.1]
      change bordismNormalProjMatrix n B.E hN1 q.1.1 *ᵥ (ε⁻¹ • (padVec hN1 q.1.2 : Fin N → ℝ)) =
        ε⁻¹ • (padVec hN1 q.1.2 : Fin N → ℝ)
      rw [Matrix.mulVec_smul, bordismNormalProjMatrix_mulVec]
      congr 1; ext i; simp only [bordismNormalProjOp, ContinuousLinearMap.comp_apply,
        projVec_padVec, normalProj_eq_self q.2]⟩,
    by
      change ‖ε⁻¹ • padVec hN1 q.1.2‖ ≤ 1
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε0), norm_padVec]
      exact le_of_lt ((inv_mul_lt_iff₀ hε0).mpr (by simpa using hlt))⟩

private lemma padVec_snocVec_zero {n k N : ℕ} (hN : n + k ≤ N) (hN1 : n + k + 1 ≤ N)
    (w : EuclideanSpace ℝ (Fin (n + k))) :
    padVec hN1 (snocVec (n + k) (w, 0)) = padVec hN w := by
  ext i; by_cases hi : i.1 < n + k
  · rw [padVec_apply_lt hN1 _ (by omega), padVec_apply_lt hN _ hi]
    simpa [Fin.castSucc] using snocVec_castSucc w 0 ⟨i.1, hi⟩
  · by_cases hi1 : i.1 < n + k + 1
    · rw [padVec_apply_lt hN1 _ hi1, padVec_apply_ge hN _ (not_lt.mp hi)]
      have hlast : (⟨i.1, hi1⟩ : Fin (n + k + 1)) = Fin.last (n + k) := Fin.ext (show i.1 = n + k by omega)
      rw [hlast, snocVec_last]
    · rw [padVec_apply_ge hN1 _ (not_lt.mp hi1), padVec_apply_ge hN _ (not_lt.mp hi)]

end BordismTubular

/-! ### 2. Direct `ThetaBordism` Homotopy Invariance -/

section BordismInvariance

set_option maxHeartbeats 400000 in
/-- **Direct `ThetaBordism` homotopy invariance:** any collared `θ`-bordism `B : ThetaBordism hN1 s t`
induces a ball-supported homotopy in `HalfSmash X (Mθ θ)` between the generalized collapse maps of
`s` and `t`, requiring no compactness assumptions on `X` or `θ.B`. -/
theorem thetaPtHomotopyClass_eq_of_thetaBordism {n k N : ℕ} {hN : n + k ≤ N} {hN1 : n + k + 1 ≤ N}
    {θ : TangentialStructure k N} {X : Type*} [TopologicalSpace X]
    {s t : ThetaSingularManifold n k N hN θ X} (B : ThetaBordism hN1 s t)
    (T_s : TubularNeighborhood (Nat.le_add_right n k) s.e_smooth s.e_imm)
    (T_t : TubularNeighborhood (Nat.le_add_right n k) t.e_smooth t.e_imm) :
    thetaPtHomotopyClass s T_s = thetaPtHomotopyClass t T_t := by
  let K_B : Set B.U := {z | -B.δ / 2 ≤ B.tau z ∧ B.tau z ≤ B.L + B.δ / 2}
  let V_B : Set B.U := {z | -B.δ / 2 < B.tau z ∧ B.tau z < B.L + B.δ / 2}
  have hVB_open : IsOpen V_B :=
    (isOpen_lt continuous_const B.continuous_tau).inter (isOpen_lt B.continuous_tau continuous_const)
  have hVB_sub : V_B ⊆ K_B := fun _ hz => ⟨hz.1.le, hz.2.le⟩
  have hKB_compact : IsCompact K_B := by
    let IL : Set (⟨Set.Ioo (-B.δ) B.δ, isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) :=
      {r | -B.δ / 2 ≤ r.1 ∧ r.1 ≤ 0}
    let IR : Set (⟨Set.Ioo (B.L - B.δ) (B.L + B.δ), isOpen_Ioo⟩ : TopologicalSpace.Opens ℝ) :=
      {r | B.L ≤ r.1 ∧ r.1 ≤ B.L + B.δ / 2}
    have hIL_comp : IsCompact IL := by
      have himg : Subtype.val '' IL = Set.Icc (-B.δ / 2) 0 := by
        ext r; constructor
        · rintro ⟨⟨_, _⟩, hr, rfl⟩; exact hr
        · intro hr; exact ⟨⟨r, by linarith [B.δ_pos, hr.1], by linarith [B.δ_pos, hr.2]⟩, hr, rfl⟩
      exact isOpen_Ioo.isOpenEmbedding_subtypeVal.isInducing.isCompact_iff.mpr (himg ▸ isCompact_Icc)
    have hIR_comp : IsCompact IR := by
      have himg : Subtype.val '' IR = Set.Icc B.L (B.L + B.δ / 2) := by
        ext r; constructor
        · rintro ⟨⟨_, _⟩, hr, rfl⟩; exact hr
        · intro hr; exact ⟨⟨r, by linarith [B.δ_pos, hr.1], by linarith [B.δ_pos, hr.2]⟩, hr, rfl⟩
      exact isOpen_Ioo.isOpenEmbedding_subtypeVal.isInducing.isCompact_iff.mpr (himg ▸ isCompact_Icc)
    let K_union := ({z : B.U | 0 ≤ B.tau z ∧ B.tau z ≤ B.L}) ∪
      ((fun p => (B.leftCollar p).1) '' (Set.univ ×ˢ IL)) ∪
      ((fun p => (B.rightCollar p).1) '' (Set.univ ×ˢ IR))
    have hKu_comp : IsCompact K_union :=
      (B.slab_compact.union ((isCompact_univ.prod hIL_comp).image
        (continuous_subtype_val.comp B.leftCollar.continuous))).union
        ((isCompact_univ.prod hIR_comp).image
          (continuous_subtype_val.comp B.rightCollar.continuous))
    have hKB_eq : K_B = K_union := by
      ext z; constructor
      · rintro ⟨h1, h2⟩
        by_cases h0 : 0 ≤ B.tau z
        · by_cases hL : B.tau z ≤ B.L
          · exact Or.inl (Or.inl ⟨h0, hL⟩)
          · right
            have hzR : B.L - B.δ < B.tau z := by linarith [B.δ_pos]
            let p := B.rightCollar.symm ⟨z, hzR⟩
            have hp_eq : (B.rightCollar p).1 = z := congrArg Subtype.val (B.rightCollar.apply_symm_apply ⟨z, hzR⟩)
            have hp_tau : p.2.1 = B.tau z := by
              have hE := B.rightCollar_E p.1 p.2; rw [hp_eq] at hE
              have h := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k + 1)) => v (Fin.last (n + k))) hE
              rw [snocVec_last] at h; exact h.symm
            exact ⟨p, ⟨mem_univ _, show B.L ≤ p.2.1 ∧ p.2.1 ≤ B.L + B.δ / 2 by
              rw [hp_tau]; exact ⟨le_of_not_ge hL, h2⟩⟩, hp_eq⟩
        · left; right
          have hzL : B.tau z < B.δ := by linarith [B.δ_pos]
          let p := B.leftCollar.symm ⟨z, hzL⟩
          have hp_eq : (B.leftCollar p).1 = z := congrArg Subtype.val (B.leftCollar.apply_symm_apply ⟨z, hzL⟩)
          have hp_tau : p.2.1 = B.tau z := by
            have hE := B.leftCollar_E p.1 p.2; rw [hp_eq] at hE
            have h := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k + 1)) => v (Fin.last (n + k))) hE
            rw [snocVec_last] at h; exact h.symm
          exact ⟨p, ⟨mem_univ _, show -B.δ / 2 ≤ p.2.1 ∧ p.2.1 ≤ 0 by
            rw [hp_tau]; exact ⟨h1, le_of_not_ge h0⟩⟩, hp_eq⟩
      · rintro ((⟨h1, h2⟩ | ⟨⟨x, r⟩, ⟨_, hr1, hr2⟩, rfl⟩) | ⟨⟨y, r⟩, ⟨_, hr1, hr2⟩, rfl⟩)
        · exact ⟨by linarith [B.δ_pos], by linarith [B.δ_pos]⟩
        · change -B.δ / 2 ≤ B.tau (B.leftCollar (x, r)).1 ∧ B.tau (B.leftCollar (x, r)).1 ≤ B.L + B.δ / 2
          have htau : B.tau (B.leftCollar (x, r)).1 = r.1 := by
            change (B.E (B.leftCollar (x, r)).1) (Fin.last (n + k)) = r.1
            rw [B.leftCollar_E, snocVec_last]
          rw [htau]; exact ⟨hr1, by linarith [B.L_pos, B.δ_pos]⟩
        · change -B.δ / 2 ≤ B.tau (B.rightCollar (y, r)).1 ∧ B.tau (B.rightCollar (y, r)).1 ≤ B.L + B.δ / 2
          have htau : B.tau (B.rightCollar (y, r)).1 = r.1 := by
            change (B.E (B.rightCollar (y, r)).1) (Fin.last (n + k)) = r.1
            rw [B.rightCollar_E, snocVec_last]
          rw [htau]; exact ⟨by linarith [B.L_pos, B.δ_pos], hr2⟩
    rwa [hKB_eq]
  have hmd : n + 1 ≤ n + k + 1 := by omega
  let _ := chartedSpaceNormalBundle hmd B.E_smooth B.E_imm
  obtain ⟨ε₀, hε₀_pos, hε₀_inj, hε₀_loc⟩ :=
    exists_tubular_radius_on_compact_theta hmd hKB_compact B.E_smooth B.E_imm B.E_inj.injOn
  let ε : ℝ := min (min ε₀ (B.δ / 2)) (min T_s.radius T_t.radius) / 2
  have hε_pos : 0 < ε := by positivity [hε₀_pos, B.δ_pos, T_s.radius_pos, T_t.radius_pos]
  have hε_lt_min : ε < min (min ε₀ (B.δ / 2)) (min T_s.radius T_t.radius) := by dsimp only [ε] at hε_pos ⊢; linarith
  have hε_lt_ε₀ : ε < ε₀ := hε_lt_min.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hε_lt_δ2 : ε < B.δ / 2 := hε_lt_min.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hε_lt_s : ε < T_s.radius := hε_lt_min.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hε_lt_t : ε < T_t.radius := hε_lt_min.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  let domV : Set (NormalBundle (n + 1) B.E) := {q | q.1.1 ∈ V_B ∧ ‖q.1.2‖ < ε}
  have hdomV_open : IsOpen domV :=
    (hVB_open.preimage (continuous_fst.comp continuous_subtype_val)).inter
      (isOpen_lt (continuous_snd.comp continuous_subtype_val).norm continuous_const)
  have hdomV_sub : domV ⊆ {q | q.1.1 ∈ K_B ∧ ‖q.1.2‖ < ε₀} := fun q hq => ⟨hVB_sub hq.1, hq.2.trans hε_lt_ε₀⟩
  let W_tube : Set (EuclideanSpace ℝ (Fin (n + k + 1))) := normalExp (n + 1) B.E '' domV
  let snocL : unitInterval × EuclideanSpace ℝ (Fin (n + k)) → EuclideanSpace ℝ (Fin (n + k + 1)) :=
    fun p => snocVec (n + k) (p.2, (p.1 : ℝ) * B.L)
  have hsnocL_cont : Continuous snocL :=
    (snocVec (n + k)).continuous.comp
      (continuous_snd.prodMk ((continuous_subtype_val.comp continuous_fst).mul continuous_const))
  let bp := halfSmashBasepoint X (Mθ θ) (mthetaBase θ)
  let H_fun : unitInterval × EuclideanSpace ℝ (Fin (n + k)) → HalfSmash X (Mθ θ) (mthetaBase θ) := fun p =>
    if hz : snocL p ∈ W_tube then
      halfSmashMk (B.F hz.choose.1.1) (thomMk (mkBordismThetaDisk B hε_pos hz.choose hz.choose_spec.1.2))
    else bp
  have hH_at_q : ∀ (p : unitInterval × EuclideanSpace ℝ (Fin (n + k))) (q : NormalBundle (n + 1) B.E)
      (hq : q ∈ domV), normalExp (n + 1) B.E q = snocL p →
      H_fun p = halfSmashMk (B.F q.1.1) (thomMk (mkBordismThetaDisk B hε_pos q hq.2)) := by
    intro p q hq hEq
    have hz : snocL p ∈ W_tube := ⟨q, hq, hEq⟩
    simp only [H_fun, dif_pos hz]
    have hq_eq : hz.choose = q := hε₀_inj (hdomV_sub hz.choose_spec.1) (hdomV_sub hq) (hz.choose_spec.2.trans hEq.symm)
    cases hq_eq; rfl
  have hH_cont : Continuous H_fun := by
    rw [continuous_iff_continuousAt]; rintro ⟨u₀, y₀⟩
    by_cases hz₀ : snocL (u₀, y₀) ∈ W_tube
    · rcases hz₀ with ⟨q₀, hq₀, hq₀_eq⟩
      obtain ⟨φ, hq₀φ, hφ_eq⟩ := hε₀_loc q₀ (hVB_sub hq₀.1) (hq₀.2.trans hε_lt_ε₀)
      have hO_nbhd : IsOpen (φ '' (φ.source ∩ domV)) :=
        φ.isOpen_image_of_subset_source (φ.open_source.inter hdomV_open) inter_subset_left
      have hz₀O : snocL (u₀, y₀) ∈ φ '' (φ.source ∩ domV) := ⟨q₀, ⟨hq₀φ, hq₀⟩, (hφ_eq q₀ hq₀φ).trans hq₀_eq⟩
      let pre : TopologicalSpace.Opens (unitInterval × EuclideanSpace ℝ (Fin (n + k))) :=
        ⟨snocL ⁻¹' (φ '' (φ.source ∩ domV)), hO_nbhd.preimage hsnocL_cont⟩
      have hq_mem : ∀ p : pre, φ.symm (snocL p.1) ∈ domV := fun p => by
        rcases p.2 with ⟨q', ⟨hq'φ, hq'V⟩, hEq⟩
        exact (show φ.symm (snocL p.1) = q' by rw [← hEq, φ.left_inv hq'φ]) ▸ hq'V
      let liftDisk : pre → DiskBundle (EuclideanSpace ℝ (Fin k)) θ.tautBundle := fun p =>
        mkBordismThetaDisk B hε_pos (φ.symm (snocL p.1)) (hq_mem p).2
      have hφs_cont : ContinuousAt φ.symm (snocL (u₀, y₀)) :=
        φ.continuousOn_invFun.continuousAt (φ.open_target.mem_nhds (hq₀_eq ▸ (hφ_eq q₀ hq₀φ) ▸ φ.map_source hq₀φ))
      have hq_cont : ContinuousAt (fun p : pre => φ.symm (snocL p.1)) ⟨(u₀, y₀), hz₀O⟩ :=
        hφs_cont.comp (f := fun p : pre => snocL p.1) (hsnocL_cont.comp continuous_subtype_val).continuousAt
      have hdisk_cont : ContinuousAt liftDisk ⟨(u₀, y₀), hz₀O⟩ := by
        apply Topology.IsInducing.subtypeVal.continuousAt_iff.mpr
        rw [(inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin k)) (TautFiber k N) θ.map).continuousAt_iff]
        refine (B.lift.lift.continuous.continuousAt.comp
          (continuous_fst.continuousAt.comp (continuous_subtype_val.continuousAt.comp hq_cont))).prodMk ?_
        rw [(isInducing_tautEmbed k N).continuousAt_iff]
        exact ((θ.map.continuous.comp B.lift.lift.continuous).continuousAt.comp
            (continuous_fst.continuousAt.comp (continuous_subtype_val.continuousAt.comp hq_cont))).prodMk
          (((padVec hN1).continuous.continuousAt.comp
            (continuous_snd.continuousAt.comp (continuous_subtype_val.continuousAt.comp hq_cont))).const_smul ε⁻¹)
      have hcomp : ContinuousAt (fun p : pre => halfSmashMk (y₀ := mthetaBase θ)
          (B.F (φ.symm (snocL p.1)).1.1) (thomMk (liftDisk p))) ⟨(u₀, y₀), hz₀O⟩ :=
        continuous_halfSmashMk.continuousAt.comp
          ((B.F.continuous.continuousAt.comp
            (continuous_fst.continuousAt.comp (continuous_subtype_val.continuousAt.comp hq_cont))).prodMk
            (continuous_thomMk.continuousAt.comp hdisk_cont))
      have hsub_eq : ∀ p : pre, H_fun p.1 = halfSmashMk (B.F (φ.symm (snocL p.1)).1.1) (thomMk (liftDisk p)) := fun p => by
        rcases p.2 with ⟨q', ⟨hq'φ, hq'V⟩, hEq⟩
        have hq' : φ.symm (snocL p.1) = q' := by rw [← hEq, φ.left_inv hq'φ]
        rw [hH_at_q p.1 q' hq'V ((hφ_eq q' hq'φ).symm.trans hEq)]; simp only [liftDisk]; cases hq'; rfl
      exact (pre.isOpen.isOpenEmbedding_subtypeVal.continuousAt_iff (x := ⟨(u₀, y₀), hz₀O⟩)).mp
        (hcomp.congr (Filter.Eventually.of_forall fun p => (hsub_eq p).symm))
    · rw [ContinuousAt, Filter.tendsto_def]; intro U_bp hU_bp
      have hU' : U_bp ∈ 𝓝 bp := by simpa [H_fun, hz₀] using hU_bp
      obtain ⟨U₀, hU₀_sub, hU₀_open, hU₀_mem⟩ := mem_nhds_iff.mp hU'
      have : CompactSpace K_B := isCompact_iff_compactSpace.mp hKB_compact
      obtain ⟨r, hr0, hr1, hrU⟩ := exists_radius_lt_one_of_compact_halfSmash
        (fX := fun z : K_B => B.F z.1) (B.F.continuous.comp continuous_subtype_val)
        (gB := fun z : K_B => B.lift.lift z.1) (B.lift.lift.continuous.comp continuous_subtype_val) hU₀_open hU₀_mem
      let C_r := normalExp (n + 1) B.E '' {q : NormalBundle (n + 1) B.E | q.1.1 ∈ K_B ∧ ‖q.1.2‖ ≤ r * ε}
      have hCr_closed : IsClosed C_r := by
        let S : Set (B.U × EuclideanSpace ℝ (Fin (n + k + 1))) :=
          {p | p.1 ∈ K_B ∧ p.2 ∈ Metric.closedBall 0 (r * ε) ∧ p.2 ∈ normalSubspace (n + 1) B.E p.1}
        have hS_comp : IsCompact S := by
          refine (hKB_compact.prod (isCompact_closedBall 0 (r * ε))).of_isClosed_subset ?_ (fun _ hp => ⟨hp.1, hp.2.1⟩)
          have hnorm_cl : IsClosed {p : B.U × EuclideanSpace ℝ (Fin (n + k + 1)) | p.2 ∈ normalSubspace (n + 1) B.E p.1} := by
            have heq : {p : B.U × EuclideanSpace ℝ (Fin (n + k + 1)) | p.2 ∈ normalSubspace (n + 1) B.E p.1} =
                {p | normalProj (n + 1) B.E p.1 p.2 = p.2} := by
              ext ⟨u, v⟩; exact ⟨fun hv => normalProj_eq_self hv, fun hv => by
                change normalProj (n + 1) B.E u v = v at hv
                change v ∈ normalSubspace (n + 1) B.E u; rw [← hv]; exact normalProj_mem B.E u v⟩
            rw [heq]
            exact isClosed_eq (((contMDiff_normalProj B.E_smooth B.E_imm).continuous.comp continuous_fst).clm_apply
              continuous_snd) continuous_snd
          exact (hKB_compact.isClosed.preimage continuous_fst).inter
            ((isClosed_closedBall.preimage continuous_snd).inter hnorm_cl)
        have hCr_eq : C_r = (fun p : B.U × EuclideanSpace ℝ (Fin (n + k + 1)) => B.E p.1 + p.2) '' S := by
          ext y; constructor
          · rintro ⟨q, ⟨hqK, hqr⟩, rfl⟩; exact ⟨q.1, ⟨hqK, by simpa [Metric.mem_closedBall] using hqr, q.2⟩, rfl⟩
          · rintro ⟨⟨u, v⟩, ⟨huK, hvr, hvn⟩, rfl⟩; exact ⟨⟨(u, v), hvn⟩, ⟨huK, by simpa [Metric.mem_closedBall] using hvr⟩, rfl⟩
        rw [hCr_eq]; exact (hS_comp.image ((B.E_smooth.continuous.comp continuous_fst).add continuous_snd)).isClosed
      have hz₀_notCr : snocL (u₀, y₀) ∉ C_r := by
        rintro ⟨q, ⟨hqK, hqr⟩, hEq⟩
        have hqv : ‖q.1.2‖ < ε := lt_of_le_of_lt hqr (by nlinarith)
        have hlast := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k + 1)) => v (Fin.last (n + k))) hEq
        simp only [normalExp, PiLp.add_apply, snocL, snocVec_last] at hlast
        have habs : |B.tau q.1.1 - (u₀ : ℝ) * B.L| < B.δ / 2 := by
          rw [show B.tau q.1.1 - (u₀ : ℝ) * B.L = -q.1.2 (Fin.last (n + k)) by change (B.E q.1.1) _ - _ = _; linarith,
            abs_neg]
          exact (abs_last_le_norm q.1.2).trans_lt (hqv.trans hε_lt_δ2)
        have huL0 : 0 ≤ (u₀ : ℝ) * B.L := mul_nonneg u₀.2.1 B.L_pos.le
        have huL1 : (u₀ : ℝ) * B.L ≤ B.L := mul_le_of_le_one_left B.L_pos.le u₀.2.2
        exact hz₀ ⟨q, ⟨⟨by linarith [(abs_lt.mp habs).1], by linarith [(abs_lt.mp habs).2]⟩, hqv⟩, hEq⟩
      refine Filter.mem_of_superset ((hCr_closed.isOpen_compl.preimage hsnocL_cont).mem_nhds hz₀_notCr) fun p hp => ?_
      show H_fun p ∈ U_bp
      by_cases hzt : snocL p ∈ W_tube
      · rcases hzt with ⟨q, hqV, hEq⟩
        rw [hH_at_q p q hqV hEq]
        have hgt : r * ε < ‖q.1.2‖ := by by_contra hle; exact hp ⟨q, ⟨hVB_sub hqV.1, not_lt.mp hle⟩, hEq⟩
        refine hU₀_sub (hrU ⟨q.1.1, hVB_sub hqV.1⟩ (ε⁻¹ • padVec hN1 q.1.2)
          (mkBordismThetaDisk B hε_pos q hqV.2).1.2.2 (mkBordismThetaDisk B hε_pos q hqV.2).2 ?_)
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hε_pos), norm_padVec]
        exact (lt_inv_mul_iff₀ hε_pos).mpr (by linarith)
      · rw [show H_fun p = bp from dif_neg hzt]; exact hU₀_sub hU₀_mem
  -- Unified endpoint helper for `u = 0` (`s`, height `0`) and `u = 1` (`t`, height `B.L`):
  have hEndpoint : ∀ {m_s : ThetaSingularManifold n k N hN θ X}
      (Tm : TubularNeighborhood (Nat.le_add_right n k) m_s.e_smooth m_s.e_imm) (hεm : ε < Tm.radius)
      (u_end : unitInterval) {J : TopologicalSpace.Opens ℝ} {O : TopologicalSpace.Opens B.U}
      (col : Diffeomorph ((𝓡 n).prod 𝓘(ℝ, ℝ)) (𝓡 (n + 1)) (m_s.M × J) O ∞)
      (hJ_mem : (u_end : ℝ) * B.L ∈ J)
      (hO_cap : ∀ z : B.U, |B.tau z - (u_end : ℝ) * B.L| < B.δ / 2 → z ∈ O)
      (hcol_E : ∀ (x : m_s.M) (r : J), B.E (col (x, r)).1 = snocVec (n + k) (m_s.e x, r.1))
      (hcol_F : ∀ (x : m_s.M) (r : J), B.F (col (x, r)).1 = m_s.f x)
      (hcol_lift : ∀ (x : m_s.M) (r : J), B.lift.lift (col (x, r)).1 = m_s.lift.lift x),
      ∀ y, H_fun (u_end, y) = thetaCollapseMapAt m_s Tm ε hε_pos hεm.le y := by
    intro m_s Tm hεm u_end J O col hJ_mem hO_cap hcol_E hcol_F hcol_lift y
    by_cases hy : ∃ hyT : y ∈ Tm.nbhd, ‖Tm.fiberVec ⟨y, hyT⟩‖ < ε
    · rcases hy with ⟨hyT, hfv⟩
      let x := Tm.retract ⟨y, hyT⟩; let w := Tm.fiberVec ⟨y, hyT⟩
      let u : B.U := (col (x, ⟨(u_end : ℝ) * B.L, hJ_mem⟩)).1
      have hu_tau : B.tau u = (u_end : ℝ) * B.L := by
        change (B.E u) (Fin.last (n + k)) = _; rw [hcol_E, snocVec_last]
      have huV : u ∈ V_B := ⟨by rw [hu_tau]; linarith [mul_nonneg u_end.2.1 B.L_pos.le, B.δ_pos],
        by rw [hu_tau]; linarith [mul_le_of_le_one_left B.L_pos.le u_end.2.2, B.δ_pos]⟩
      let v : EuclideanSpace ℝ (Fin (n + k + 1)) := snocVec (n + k) (w, 0)
      have hv_n : v ∈ normalSubspace (n + 1) B.E u :=
        (collar_normalSubspace col m_s.e_smooth B.E_smooth hcol_E x ⟨(u_end : ℝ) * B.L, hJ_mem⟩ v).mpr
          ⟨snocVec_last w 0, by simpa [v] using Tm.fiberVec_mem_normal ⟨y, hyT⟩⟩
      have hv_norm : ‖v‖ = ‖w‖ := by
        have hsq : ‖v‖ ^ 2 = ‖w‖ ^ 2 := by simp [v, norm_sq_snocVec]
        nlinarith [norm_nonneg v, norm_nonneg w]
      have hEq : normalExp (n + 1) B.E ⟨(u, v), hv_n⟩ = snocL (u_end, y) := by
        change B.E u + snocVec (n + k) (w, 0) = snocVec (n + k) (y, (u_end : ℝ) * B.L)
        rw [hcol_E, ← map_add, Prod.mk_add_mk, add_zero, (Tm.val_eq_emb_add_fiberVec ⟨y, hyT⟩).symm]
      rw [hH_at_q (u_end, y) ⟨(u, v), hv_n⟩ ⟨huV, hv_norm ▸ hfv⟩ hEq,
        show thetaCollapseMapAt m_s Tm ε hε_pos hεm.le y = _ from thetaCollapseFunAt_of_mem m_s Tm hε_pos hyT hfv]
      have hFu : B.F u = m_s.f x := hcol_F x ⟨(u_end : ℝ) * B.L, hJ_mem⟩
      rw [hFu]; congr 1; apply congrArg thomMk; apply Subtype.ext
      exact thetaTotalSpace_ext (hcol_lift x ⟨(u_end : ℝ) * B.L, hJ_mem⟩)
        (congrArg (ε⁻¹ • ·) (padVec_snocVec_zero hN hN1 w))
    · have hnotW : snocL (u_end, y) ∉ W_tube := by
        rintro ⟨q, hqV, hEq⟩
        have hlast := congrArg (fun v : EuclideanSpace ℝ (Fin (n + k + 1)) => v (Fin.last (n + k))) hEq
        simp only [normalExp, PiLp.add_apply, snocL, snocVec_last] at hlast
        have habs : |B.tau q.1.1 - (u_end : ℝ) * B.L| < B.δ / 2 := by
          rw [show B.tau q.1.1 - (u_end : ℝ) * B.L = -q.1.2 (Fin.last (n + k)) by change (B.E q.1.1) _ - _ = _; linarith,
            abs_neg]
          exact (abs_last_le_norm q.1.2).trans_lt (hqV.2.trans hε_lt_δ2)
        have hqO : q.1.1 ∈ O := hO_cap q.1.1 habs
        let p := col.symm ⟨q.1.1, hqO⟩
        have hp_eq : (col p).1 = q.1.1 := congrArg Subtype.val (col.apply_symm_apply ⟨q.1.1, hqO⟩)
        have hns := (collar_normalSubspace col m_s.e_smooth B.E_smooth hcol_E p.1 p.2 q.1.2).mp (hp_eq.symm ▸ q.2)
        let w := projVec (Nat.le_succ (n + k)) q.1.2
        have hw_norm : ‖w‖ < ε := by
          have hsq : ‖q.1.2‖ ^ 2 = ‖w‖ ^ 2 + (q.1.2 (Fin.last (n + k))) ^ 2 := by
            have h := norm_sq_snocVec w (q.1.2 (Fin.last (n + k)))
            rwa [show snocVec (n + k) (w, q.1.2 (Fin.last (n + k))) = q.1.2 from
              (snocVec (n + k)).apply_symm_apply _] at h
          rw [hns.1] at hsq
          have hnw : ‖w‖ = ‖q.1.2‖ := by nlinarith [norm_nonneg w, norm_nonneg q.1.2]
          exact hnw.symm ▸ hqV.2
        have hy_exp : normalExp n m_s.e ⟨(p.1, w), hns.2⟩ = y := by
          have := congrArg (projVec (Nat.le_succ (n + k))) hEq
          change projVec (Nat.le_succ (n + k)) (B.E q.1.1 + q.1.2) =
            projVec (Nat.le_succ (n + k)) (snocVec (n + k) (y, (u_end : ℝ) * B.L)) at this
          rw [projVec_snocVec, map_add, ← hp_eq, hcol_E p.1 p.2, projVec_snocVec] at this; exact this
        let _ := chartedSpaceNormalBundle (Nat.le_add_right n k) m_s.e_smooth m_s.e_imm
        let pd : NormalOpenDiskBundle n m_s.e Tm.radius := ⟨⟨(p.1, w), hns.2⟩, hw_norm.trans hεm⟩
        have hyT : y ∈ Tm.nbhd := by rw [← hy_exp, ← Tm.diffeo_val pd]; exact (Tm.diffeo pd).2
        have hsub : (⟨y, hyT⟩ : Tm.nbhd) = Tm.diffeo pd := Subtype.ext (by rw [Tm.diffeo_val pd, hy_exp])
        have hfv : Tm.fiberVec ⟨y, hyT⟩ = w := by rw [hsub]; simp [TubularNeighborhood.fiberVec, pd]
        exact hy ⟨hyT, hfv ▸ hw_norm⟩
      have hL : H_fun (u_end, y) = bp := dif_neg hnotW
      have hR : thetaCollapseMapAt m_s Tm ε hε_pos hεm.le y = bp := by
        by_cases hyT : y ∈ Tm.nbhd
        · exact thetaCollapseFunAt_of_ge m_s Tm hε_pos hyT (not_lt.mp fun hlt => hy ⟨hyT, hlt⟩)
        · exact thetaCollapseFunAt_of_not_mem m_s Tm hε_pos hyT
      exact hL.trans hR.symm
  have hH0 := hEndpoint T_s hε_lt_s 0 B.leftCollar
    (by simp [B.δ_pos]) (fun z hz => by
      change B.tau z < B.δ; simp only [Set.Icc.coe_zero, zero_mul, sub_zero] at hz
      linarith [(abs_lt.mp hz).2, B.δ_pos]) B.leftCollar_E B.leftCollar_F B.leftCollar_lift
  have hH1 := hEndpoint T_t hε_lt_t 1 B.rightCollar
    (by simp [B.δ_pos]) (fun z hz => by
      change B.L - B.δ < B.tau z; simp only [Set.Icc.coe_one, one_mul] at hz
      linarith [(abs_lt.mp hz).1, B.δ_pos]) B.rightCollar_E B.rightCollar_F B.rightCollar_lift
  obtain ⟨M, hM⟩ := (hKB_compact.image B.E_smooth.continuous).isBounded.subset_ball (0 : EuclideanSpace ℝ (Fin (n + k + 1)))
  let R := max M 0 + ε + 1
  have hHR : ∀ (u₀ : unitInterval) (y : EuclideanSpace ℝ (Fin (n + k))), y ∉ Metric.ball 0 R → H_fun (u₀, y) = bp := by
    intro u₀ y hy; apply dif_neg; rintro ⟨q, hqV, hEq⟩
    have hqM : ‖B.E q.1.1‖ < M := by simpa [Metric.mem_ball, dist_zero_right] using hM ⟨q.1.1, hVB_sub hqV.1, rfl⟩
    have hy_le : ‖y‖ ≤ ‖snocL (u₀, y)‖ := by
      have hsq := norm_sq_snocVec y ((u₀ : ℝ) * B.L)
      nlinarith [norm_nonneg y, norm_nonneg (snocL (u₀, y)), sq_nonneg ((u₀ : ℝ) * B.L)]
    have hsnoc_le : ‖snocL (u₀, y)‖ ≤ ‖B.E q.1.1‖ + ‖q.1.2‖ := by
      rw [← hEq]; exact norm_add_le _ _
    exact hy (by simp only [Metric.mem_ball, dist_zero_right, R]; linarith [le_max_left M 0, hqV.2])
  rw [← thetaPtHomotopyClassAt_eq_thetaPtHomotopyClass s T_s ε hε_pos hε_lt_s.le,
      ← thetaPtHomotopyClassAt_eq_thetaPtHomotopyClass t T_t ε hε_pos hε_lt_t.le]
  exact homotopyGroupClassOfBallSupport_eq_of_homotopy _ _ ⟨H_fun, hH_cont⟩ hH0 hH1 hHR

end BordismInvariance

end SymmetryPhysics.Topology.GeometricBordism.Theta
