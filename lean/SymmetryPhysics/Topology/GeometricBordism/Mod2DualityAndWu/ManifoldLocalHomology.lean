/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Analysis.Convex.Basic
import Mathlib.Geometry.Manifold.ChartedSpace
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.Mod2RelativeMayerVietoris

/-!
# Local Mod-2 Homology on Manifolds and Radial Deformation Retraction

Building unconditionally on `Mod2RelativeMayerVietoris` and `LocalEuclideanHomology`, this module
establishes:

1. **Empty pairs, homotopy invariance, and unconditional local Euclidean homology**
   (`mod2RelHomologyEmptyEquiv`, `homologyMap_eq_of_homotopy`,
   `euclideanLocalHomologyEquivZMod2`, `euclideanLocalHomology_subsingleton_of_ne`):
   `H_k(ℝ^d, ℝ^d \ {0}; 𝔽₂)` equals `𝔽₂` for `k = d` and `0` for `k ≠ d`, for every `d : ℕ`.
2. **Pair homeomorphism invariance, five-lemma for subspace inclusions, and radial deformation
   retraction (`relHomology_convex_iso_point`):** For any compact convex `K ⊆ ℝ^d` with `y₀ ∈ K`,
   the inclusion `(ℝ^d, ℝ^d \ K) ↪ (ℝ^d, ℝ^d \ {y₀})` induces an isomorphism on `Mod2RelHomology`.
3. **Manifold local homology (`localHomologyEquivZMod2`, `localHomology_subsingleton_of_ne`,
   `relHomology_chart_convex_iso_point`):** For any Hausdorff topological `d`-manifold `M`
   (`ChartedSpace (EuclideanSpace ℝ (Fin d)) M`), `H_d(M, M \ {x}; 𝔽₂) ≃ₗ 𝔽₂`,
   `H_k(M, M \ {x}; 𝔽₂) = 0` for `k ≠ d`, and every compact convex chart subset `K ∋ x`
   induces an isomorphism `H_k(M, M \ K; 𝔽₂) ≃ₗ H_k(M, M \ {x}; 𝔽₂)`.
-/

namespace SymmetryPhysics.Topology.GeometricBordism.PoincareDuality

noncomputable section

open CategoryTheory Limits
open SymmetryPhysics.Topology.GeometricBordism.Mod2RelativeHomology
open SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision
open SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology

/-! ### 1. Empty Pairs, Homotopy Invariance, and Unconditional Local Euclidean Homology -/

/-- Canonical isomorphism `Mod2RelHomology X ∅ k ≃ₗ[ZMod 2] Mod2Homology X k`. -/
def mod2RelHomologyEmptyEquiv (X : Type) [TopologicalSpace X] (k : ℕ) :
    Mod2RelHomology X ∅ k ≃ₗ[ZMod 2] Mod2Homology X k :=
  have hEmptyZero : ∀ m, Subsingleton (Mod2Homology (∅ : Set X) m) := fun m ↦ ⟨fun x y ↦ by
    obtain ⟨z₁, rfl⟩ := homologyMk_surjective (∅ : Set X) m x
    obtain ⟨z₂, rfl⟩ := homologyMk_surjective (∅ : Set X) m y
    congr 1; apply Subtype.ext; apply (mod2ChainEquivFinsupp (∅ : Set X) m).injective
    ext σ; exact ((TopCat.of (∅ : Set X)).toSSetObjEquiv (.op (SimplexCategory.mk m)) σ
      (stdSimplex.vertex 0)).2.elim⟩
  (LinearEquiv.ofBijective (quotHomologyMap X ∅ k) ⟨by
    rw [← LinearMap.ker_eq_bot, ← exact_incl_quot_homology X ∅ k, Submodule.eq_bot_iff]
    rintro _ ⟨a, rfl⟩; have := hEmptyZero k; rw [Subsingleton.elim a 0, map_zero], by
    cases k with
    | zero => exact quotHomologyMap_zero_surjective X ∅
    | succ k =>
      intro z; have := hEmptyZero k
      have hz : z ∈ LinearMap.ker (relBoundaryMap X ∅ k) := Subsingleton.elim _ _
      rw [← exact_quot_relBoundary_homology X ∅ k] at hz; exact hz⟩).symm

lemma homologyMap_eq_of_homotopy {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f g : C(X, Y)} (H : ContinuousMap.Homotopy f g) (k : ℕ) :
    homologyMap f k = homologyMap g k := by
  let fp : PairMap X ∅ Y ∅ := ⟨f, fun _ h ↦ h.elim⟩
  let gp : PairMap X ∅ Y ∅ := ⟨g, fun _ h ↦ h.elim⟩
  have hrel := relHomologyMap_eq_of_pairHomotopy (f := fp) (g := gp) ⟨H, fun _ _ h ↦ h.elim⟩ k
  refine LinearMap.ext fun x ↦ (mod2RelHomologyEmptyEquiv Y k).symm.injective ?_
  have hcomm : ∀ (h : C(X, Y)) (hp : PairMap X ∅ Y ∅), hp.toContinuousMap = h →
      quotHomologyMap Y ∅ k (homologyMap h k x) = relHomologyMap hp k (quotHomologyMap X ∅ k x) := by
    intro h hp hEq
    obtain ⟨z, rfl⟩ := homologyMk_surjective X k x
    change relHomologyMk Y ∅ k ⟨relChainMk Y ∅ k (chainMap h k z.1), _⟩ =
      relHomologyMk Y ∅ k ⟨relChainMap hp k (relChainMk X ∅ k z.1), _⟩
    congr 1; apply Subtype.ext
    change relChainMk Y ∅ k (chainMap h k z.1) = relChainMap hp k (relChainMk X ∅ k z.1)
    rw [relChainMap_mk, hEq]
  change quotHomologyMap Y ∅ k (homologyMap f k x) = quotHomologyMap Y ∅ k (homologyMap g k x)
  rw [hcomm f fp rfl, hcomm g gp rfl, hrel]

/-- **Unconditional Local Euclidean Homology (degree `d`):** for every `d : ℕ`,
`H_d(ℝ^d, ℝ^d \ {0}; 𝔽₂) ≃ₗ[ZMod 2] ZMod 2`. -/
def euclideanLocalHomologyEquivZMod2 (d : ℕ) :
    Mod2RelHomology (EuclideanSpace ℝ (Fin d)) (puncturedEuclid d) d ≃ₗ[ZMod 2] ZMod 2 := by
  cases d with
  | zero =>
    have hemp : puncturedEuclid 0 = (∅ : Set (EuclideanSpace ℝ (Fin 0))) := by
      ext x; simp [puncturedEuclid, Subsingleton.elim x 0]
    let eEmp : Mod2RelHomology (EuclideanSpace ℝ (Fin 0)) (puncturedEuclid 0) 0 ≃ₗ[ZMod 2]
        Mod2RelHomology (EuclideanSpace ℝ (Fin 0)) ∅ 0 := by rw [hemp]
    exact eEmp.trans ((mod2RelHomologyEmptyEquiv _ 0).trans
      ((mod2HomologyEquivHMod2 _ 0).trans (sanity_HMod2_zero_euclidean 0)))
  | succ n =>
    exact ((local_euclidean_homology (n + 1) (Nat.succ_pos n)
      (fun m ↦ mayerVietorisDataOfOpenCover (isOpen_upperHemi m) (isOpen_lowerHemi m)
        (upperHemi_union_lowerHemi m))
      (pairLESDataOfPair (EuclideanSpace ℝ (Fin (n + 1))) (puncturedEuclid (n + 1))) (n + 1)).1
        rfl).some

/-- **Unconditional Local Euclidean Homology (degrees `k ≠ d`):** for every `d : ℕ` and `k ≠ d`,
`H_k(ℝ^d, ℝ^d \ {0}; 𝔽₂) = 0`. -/
theorem euclideanLocalHomology_subsingleton_of_ne (d : ℕ) {k : ℕ} (hk : k ≠ d) :
    Subsingleton (Mod2RelHomology (EuclideanSpace ℝ (Fin d)) (puncturedEuclid d) k) := by
  cases d with
  | zero =>
    have hemp : puncturedEuclid 0 = (∅ : Set (EuclideanSpace ℝ (Fin 0))) := by
      ext x; simp [puncturedEuclid, Subsingleton.elim x 0]
    rw [hemp]
    exact ((mod2RelHomologyEmptyEquiv _ k).trans (mod2HomologyEquivHMod2 _ k)).toEquiv.subsingleton_congr.mpr
      (sanity_HMod2_pos_euclidean 0 hk)
  | succ n =>
    exact (local_euclidean_homology (n + 1) (Nat.succ_pos n)
      (fun m ↦ mayerVietorisDataOfOpenCover (isOpen_upperHemi m) (isOpen_lowerHemi m)
        (upperHemi_union_lowerHemi m))
      (pairLESDataOfPair (EuclideanSpace ℝ (Fin (n + 1))) (puncturedEuclid (n + 1))) k).2 hk

/-! ### 2. Pair Homeomorphisms, Five-Lemma for Subspace Inclusions, and Radial Retraction -/

/-- A homeomorphism of pairs `(X, A) ≃ₜ (Y, B)` induces a linear equivalence on `Mod2RelHomology`. -/
def relHomologyEquivOfPairHomeomorph {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {A : Set X} {B : Set Y} (h : X ≃ₜ Y) (hAB : ∀ x, x ∈ A ↔ h x ∈ B) (k : ℕ) :
    Mod2RelHomology X A k ≃ₗ[ZMod 2] Mod2RelHomology Y B k := by
  let f : PairMap X A Y B := ⟨⟨h, h.continuous⟩, fun x hx ↦ (hAB x).mp hx⟩
  let g : PairMap Y B X A := ⟨⟨h.symm, h.symm.continuous⟩, fun y hy ↦ (hAB (h.symm y)).mpr (by simpa using hy)⟩
  have hfg : f.comp g = PairMap.id Y B := by
    dsimp only [f, g, PairMap.comp, PairMap.id]; congr 1; ext y; exact h.apply_symm_apply y
  have hgf : g.comp f = PairMap.id X A := by
    dsimp only [f, g, PairMap.comp, PairMap.id]; congr 1; ext x; exact h.symm_apply_apply x
  exact LinearEquiv.ofLinearMap (relHomologyMap f k) (relHomologyMap g k)
    (by rw [← relHomologyMap_comp, hfg, relHomologyMap_id])
    (by rw [← relHomologyMap_comp, hgf, relHomologyMap_id])

/-- If `A ⊆ B ⊆ X` and `A ↪ B` induces isomorphisms on `Mod2Homology` in all degrees, then
`(X, A) ↪ (X, B)` induces an isomorphism on `Mod2RelHomology` in every degree `k`. -/
theorem relHomologyMap_bijective_of_subspace_iso {X : Type} [TopologicalSpace X]
    {A B : Set X} (hAB : A ⊆ B)
    (hiso : ∀ m, Function.Bijective (homologyMap (subsetIncl hAB) m)) (k : ℕ) :
    Function.Bijective (relHomologyMap (relInclPairMap hAB) k) := by
  have hq : ∀ m (x : Mod2Homology X m),
      relHomologyMap (relInclPairMap hAB) m (quotHomologyMap X A m x) = quotHomologyMap X B m x := by
    intro m x; obtain ⟨z, rfl⟩ := homologyMk_surjective X m x
    change relHomologyMk X B m ⟨relChainMap (relInclPairMap hAB) m (relChainMk X A m z.1), _⟩ =
      relHomologyMk X B m ⟨relChainMk X B m z.1, _⟩
    congr 1; apply Subtype.ext
    change relChainMap (relInclPairMap hAB) m (relChainMk X A m z.1) = relChainMk X B m z.1
    rw [relChainMap_mk]
    change relChainMk X B m (chainMap (ContinuousMap.id X) m z.1) = _
    rw [chainMap_id, LinearMap.id_apply]
  have hincl : ∀ m (a : Mod2Homology ↥A m),
      inclHomologyMap X B m (homologyMap (subsetIncl hAB) m a) = inclHomologyMap X A m a := by
    intro m a; dsimp only [inclHomologyMap]; rw [← LinearMap.comp_apply, ← homologyMap_comp]; rfl
  have hbd : ∀ m (z : Mod2RelHomology X A (m + 1)),
      homologyMap (subsetIncl hAB) m (relBoundaryMap X A m z) =
        relBoundaryMap X B m (relHomologyMap (relInclPairMap hAB) (m + 1) z) := fun m z ↦
    LinearMap.congr_fun (relBoundaryMap_natural (relInclPairMap hAB) m) z
  constructor
  · rw [injective_iff_map_eq_zero]; intro z hz
    cases k with
    | zero =>
      obtain ⟨x, rfl⟩ := quotHomologyMap_zero_surjective X A z
      rw [hq 0 x] at hz
      obtain ⟨b, hb⟩ := (exact_incl_quot_homology X B 0).symm ▸ LinearMap.mem_ker.mpr hz
      obtain ⟨a, rfl⟩ := (hiso 0).2 b
      rw [hincl 0 a] at hb
      exact LinearMap.mem_ker.mp ((exact_incl_quot_homology X A 0) ▸ ⟨a, hb⟩)
    | succ m =>
      have hbd0 : relBoundaryMap X A m z = 0 := (hiso m).1 (by rw [hbd m z, hz, map_zero, map_zero])
      obtain ⟨x, rfl⟩ := (exact_quot_relBoundary_homology X A m).symm ▸ LinearMap.mem_ker.mpr hbd0
      rw [hq (m + 1) x] at hz
      obtain ⟨b, hb⟩ := (exact_incl_quot_homology X B (m + 1)).symm ▸ LinearMap.mem_ker.mpr hz
      obtain ⟨a, rfl⟩ := (hiso (m + 1)).2 b
      rw [hincl (m + 1) a] at hb
      exact LinearMap.mem_ker.mp ((exact_incl_quot_homology X A (m + 1)) ▸ ⟨a, hb⟩)
  · intro w
    cases k with
    | zero =>
      obtain ⟨x, rfl⟩ := quotHomologyMap_zero_surjective X B w
      exact ⟨quotHomologyMap X A 0 x, hq 0 x⟩
    | succ m =>
      obtain ⟨a, ha⟩ := (hiso m).2 (relBoundaryMap X B m w)
      have ha0 : inclHomologyMap X A m a = 0 := by
        rw [← hincl m a, ha]
        exact LinearMap.mem_ker.mp ((exact_relBoundary_incl_homology X B m) ▸ ⟨w, rfl⟩)
      obtain ⟨z₁, hz₁⟩ := (exact_relBoundary_incl_homology X A m).symm ▸ LinearMap.mem_ker.mpr ha0
      have hbd0 : relBoundaryMap X B m (w + relHomologyMap (relInclPairMap hAB) (m + 1) z₁) = 0 := by
        rw [map_add, ← hbd m z₁, hz₁, ha, ← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul]
      obtain ⟨x, hx⟩ := (exact_quot_relBoundary_homology X B m).symm ▸ LinearMap.mem_ker.mpr hbd0
      refine ⟨z₁ + quotHomologyMap X A (m + 1) x, ?_⟩
      rw [map_add, hq (m + 1) x, hx]
      calc relHomologyMap (relInclPairMap hAB) (m + 1) z₁ +
            (w + relHomologyMap (relInclPairMap hAB) (m + 1) z₁)
          = (relHomologyMap (relInclPairMap hAB) (m + 1) z₁ +
            relHomologyMap (relInclPairMap hAB) (m + 1) z₁) + w := by abel
        _ = w := by rw [← two_smul (ZMod 2), show (2 : ZMod 2) = 0 by decide, zero_smul, zero_add]

/-- Radial deformation retraction for any compact convex subset `K ⊆ ℝ^d` containing `y₀`:
the inclusion `(ℝ^d, ℝ^d \ K) ↪ (ℝ^d, ℝ^d \ {y₀})` induces an isomorphism on `Mod2RelHomology`. -/
theorem relHomology_convex_iso_point {d : ℕ} {K : Set (EuclideanSpace ℝ (Fin d))}
    (hKc : IsCompact K) (hKconv : Convex ℝ K) {y₀ : EuclideanSpace ℝ (Fin d)} (hy₀ : y₀ ∈ K) (k : ℕ) :
    Function.Bijective (relHomologyMap
      (relInclPairMap (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hy₀))) k) := by
  obtain ⟨R, hKR⟩ := hKc.isBounded.subset_ball y₀
  let R' := max R 1
  have hR'pos : 0 < R' := lt_of_lt_of_le zero_lt_one (le_max_right R 1)
  have hKR' : K ⊆ Metric.ball y₀ R' := hKR.trans (Metric.ball_subset_ball (le_max_left R 1))
  let B := Metric.ball y₀ R'
  have hBK : (Bᶜ : Set _) ⊆ Kᶜ := Set.compl_subset_compl.mpr hKR'
  have hKpt : (Kᶜ : Set _) ⊆ ({y₀}ᶜ : Set _) :=
    Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hy₀)
  let ρ₀ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) :=
    fun z ↦ y₀ + max 1 (R' / ‖z - y₀‖) • (z - y₀)
  have hρ₀_mem : ∀ z, z ≠ y₀ → ρ₀ z ∈ Bᶜ := by
    intro z hz
    have hpos : 0 < ‖z - y₀‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hz)
    change ¬ dist (ρ₀ z) y₀ < R'
    rw [not_lt, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg
      (le_trans zero_le_one (le_max_left _ _)), max_mul_of_nonneg _ _ hpos.le, one_mul,
      div_mul_cancel₀ _ hpos.ne']
    exact le_max_right _ _
  have hρ₀_eq : ∀ z ∈ Bᶜ, ρ₀ z = z := by
    intro z hz
    have hge : R' ≤ ‖z - y₀‖ := by simpa [B, Metric.mem_ball, dist_eq_norm] using hz
    have hpos : 0 < ‖z - y₀‖ := lt_of_lt_of_le hR'pos hge
    have hle : R' / ‖z - y₀‖ ≤ 1 := (div_le_one hpos).mpr hge
    simp [ρ₀, max_eq_left hle]
  have hray : ∀ {S : Set (EuclideanSpace ℝ (Fin d))}, Convex ℝ S → y₀ ∈ S →
      ∀ (t : unitInterval) (z : EuclideanSpace ℝ (Fin d)), z ∉ S →
        (1 - (t : ℝ)) • z + (t : ℝ) • ρ₀ z ∉ S := by
    intro S hSconv hyS t z hz hmem
    let c := max 1 (R' / ‖z - y₀‖)
    let lam := (1 - (t : ℝ)) + (t : ℝ) * c
    have hc : 1 ≤ c := le_max_left _ _
    have hlam : 1 ≤ lam := by have ht0 : 0 ≤ (t : ℝ) := t.2.1; nlinarith
    have hlam_pos : 0 < lam := lt_of_lt_of_le zero_lt_one hlam
    have hH : (1 - (t : ℝ)) • z + (t : ℝ) • ρ₀ z = y₀ + lam • (z - y₀) := by
      have : ρ₀ z = y₀ + c • (z - y₀) := rfl
      rw [this, smul_add, smul_smul, ← add_assoc, add_smul, smul_sub, smul_sub]; module
    have hz_eq : z = (1 - lam⁻¹) • y₀ + lam⁻¹ • ((1 - (t : ℝ)) • z + (t : ℝ) • ρ₀ z) := by
      rw [hH, smul_add, smul_smul, inv_mul_cancel₀ hlam_pos.ne', one_smul]; module
    exact hz (hz_eq ▸ hSconv hyS hmem (sub_nonneg.mpr (inv_le_one_of_one_le₀ hlam))
      (inv_nonneg.mpr hlam_pos.le) (sub_add_cancel 1 lam⁻¹))
  have hretract_iso : ∀ {S : Set (EuclideanSpace ℝ (Fin d))} (hSconv : Convex ℝ S)
      (hyS : y₀ ∈ S) (hBS : (Bᶜ : Set _) ⊆ Sᶜ) (m : ℕ),
      Function.Bijective (homologyMap (subsetIncl hBS) m) := by
    intro S hSconv hyS hBS m
    have hne : ∀ z : ↥(Sᶜ : Set _), z.1 ≠ y₀ := fun z h ↦ z.2 (h ▸ hyS)
    have hcontρ : Continuous (fun z : ↥(Sᶜ : Set _) ↦ ρ₀ z.1) := by
      have hscale : Continuous (fun z : ↥(Sᶜ : Set _) ↦ max 1 (R' / ‖z.1 - y₀‖)) :=
        continuous_const.max (continuous_const.div
          (continuous_subtype_val.sub continuous_const).norm
          (fun z ↦ norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne z))))
      exact continuous_const.add (hscale.smul (continuous_subtype_val.sub continuous_const))
    let r : C(↥(Sᶜ : Set _), ↥(Bᶜ : Set _)) :=
      ⟨fun z ↦ ⟨ρ₀ z.1, hρ₀_mem z.1 (hne z)⟩, hcontρ.subtype_mk _⟩
    have hri : r.comp (subsetIncl hBS) = ContinuousMap.id _ :=
      ContinuousMap.ext fun z ↦ Subtype.ext (hρ₀_eq z.1 z.2)
    have hir : ContinuousMap.Homotopy (ContinuousMap.id _) ((subsetIncl hBS).comp r) :=
      { toFun := fun p ↦ ⟨(1 - (p.1 : ℝ)) • p.2.1 + (p.1 : ℝ) • ρ₀ p.2.1,
          hray hSconv hyS p.1 p.2.1 p.2.2⟩
        continuous_toFun := by
          refine Continuous.subtype_mk ?_ _
          exact ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).smul
            (continuous_subtype_val.comp continuous_snd)).add
            ((continuous_subtype_val.comp continuous_fst).smul (hcontρ.comp continuous_snd))
        map_zero_left := fun z ↦ Subtype.ext (by simp)
        map_one_left := fun z ↦ Subtype.ext (by simp [r, subsetIncl]) }
    have h1 : (homologyMap r m).comp (homologyMap (subsetIncl hBS) m) = LinearMap.id := by
      rw [← homologyMap_comp, hri, homologyMap_id]
    have h2 : (homologyMap (subsetIncl hBS) m).comp (homologyMap r m) = LinearMap.id := by
      rw [← homologyMap_comp, ← homologyMap_eq_of_homotopy hir m, homologyMap_id]
    exact ⟨Function.LeftInverse.injective (fun x ↦ LinearMap.congr_fun h1 x),
      Function.RightInverse.surjective (fun y ↦ LinearMap.congr_fun h2 y)⟩
  refine relHomologyMap_bijective_of_subspace_iso hKpt (fun m ↦ ?_) k
  have hB1 := hretract_iso hKconv hy₀ hBK m
  have hB2 := hretract_iso (convex_singleton y₀) (Set.mem_singleton y₀) (hBK.trans hKpt) m
  have hcomp : homologyMap (subsetIncl (hBK.trans hKpt)) m =
      (homologyMap (subsetIncl hKpt) m).comp (homologyMap (subsetIncl hBK) m) :=
    homologyMap_comp (subsetIncl hKpt) (subsetIncl hBK) m
  rw [hcomp] at hB2
  exact ⟨fun a₁ a₂ h ↦ by
      obtain ⟨b₁, rfl⟩ := hB1.2 a₁; obtain ⟨b₂, rfl⟩ := hB1.2 a₂
      exact congrArg _ (hB2.1 h),
    fun y ↦ by obtain ⟨b, hb⟩ := hB2.2 y; exact ⟨homologyMap (subsetIncl hBK) m b, hb⟩⟩

/-! ### 3. Local Homology on Manifolds and Compact Convex Chart Subsets -/

section ManifoldLocal

variable {d : ℕ} {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin d)) M]

/-- Local homology `H_d(M, M \ {x}; 𝔽₂) ≃ₗ[ZMod 2] ZMod 2` at any point `x : M`. -/
def localHomologyEquivZMod2 (x : M) :
    Mod2RelHomology M ({x}ᶜ : Set M) d ≃ₗ[ZMod 2] ZMod 2 := by
  let e := chartAt (EuclideanSpace ℝ (Fin d)) x
  have hxU : x ∈ e.source := mem_chart_source _ x
  have hU : e.sourceᶜ ⊆ interior ({x}ᶜ : Set M) := by
    rw [isOpen_compl_singleton.interior_eq]; intro y hy hEq; exact hy (hEq ▸ hxU)
  have hV : e.targetᶜ ⊆ interior ({e x}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [isOpen_compl_singleton.interior_eq]; intro y hy hEq; exact hy (hEq ▸ e.map_source hxU)
  let eExc₁ := (mod2RelHomology_excision_open e.open_source hU d).symm
  let eChart : Mod2RelHomology ↥e.source (Subtype.val ⁻¹' ({x}ᶜ : Set M)) d ≃ₗ[ZMod 2]
      Mod2RelHomology ↥e.target (Subtype.val ⁻¹' ({e x}ᶜ : Set (EuclideanSpace ℝ (Fin d)))) d :=
    relHomologyEquivOfPairHomeomorph e.toHomeomorphSourceTarget (fun y ↦ by
      change ¬ y.1 = x ↔ ¬ e y.1 = e x
      exact not_congr ⟨fun h ↦ congrArg e h, fun h ↦ e.injOn y.2 hxU h⟩) d
  let eExc₂ := mod2RelHomology_excision_open e.open_target hV d
  let eTrans : Mod2RelHomology (EuclideanSpace ℝ (Fin d)) ({e x}ᶜ : Set _) d ≃ₗ[ZMod 2]
      Mod2RelHomology (EuclideanSpace ℝ (Fin d)) (puncturedEuclid d) d :=
    relHomologyEquivOfPairHomeomorph (Homeomorph.subRight (e x)) (fun y ↦ by
      simp [puncturedEuclid, sub_eq_zero]) d
  exact eExc₁.trans (eChart.trans (eExc₂.trans (eTrans.trans (euclideanLocalHomologyEquivZMod2 d))))

/-- Local homology vanishes in degrees `k ≠ d`: `H_k(M, M \ {x}; 𝔽₂) = 0`. -/
theorem localHomology_subsingleton_of_ne (x : M) {k : ℕ} (hk : k ≠ d) :
    Subsingleton (Mod2RelHomology M ({x}ᶜ : Set M) k) := by
  let e := chartAt (EuclideanSpace ℝ (Fin d)) x
  have hxU : x ∈ e.source := mem_chart_source _ x
  have hU : e.sourceᶜ ⊆ interior ({x}ᶜ : Set M) := by
    rw [isOpen_compl_singleton.interior_eq]; intro y hy hEq; exact hy (hEq ▸ hxU)
  have hV : e.targetᶜ ⊆ interior ({e x}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [isOpen_compl_singleton.interior_eq]; intro y hy hEq; exact hy (hEq ▸ e.map_source hxU)
  let eExc₁ := (mod2RelHomology_excision_open e.open_source hU k).symm
  let eChart : Mod2RelHomology ↥e.source (Subtype.val ⁻¹' ({x}ᶜ : Set M)) k ≃ₗ[ZMod 2]
      Mod2RelHomology ↥e.target (Subtype.val ⁻¹' ({e x}ᶜ : Set (EuclideanSpace ℝ (Fin d)))) k :=
    relHomologyEquivOfPairHomeomorph e.toHomeomorphSourceTarget (fun y ↦ by
      change ¬ y.1 = x ↔ ¬ e y.1 = e x
      exact not_congr ⟨fun h ↦ congrArg e h, fun h ↦ e.injOn y.2 hxU h⟩) k
  let eExc₂ := mod2RelHomology_excision_open e.open_target hV k
  let eTrans : Mod2RelHomology (EuclideanSpace ℝ (Fin d)) ({e x}ᶜ : Set _) k ≃ₗ[ZMod 2]
      Mod2RelHomology (EuclideanSpace ℝ (Fin d)) (puncturedEuclid d) k :=
    relHomologyEquivOfPairHomeomorph (Homeomorph.subRight (e x)) (fun y ↦ by
      simp [puncturedEuclid, sub_eq_zero]) k
  exact (eExc₁.trans (eChart.trans (eExc₂.trans eTrans))).toEquiv.subsingleton_congr.mpr
    (euclideanLocalHomology_subsingleton_of_ne d hk)

/-- Restriction map `H_k(M, M \ K; 𝔽₂) →ₗ H_k(M, M \ {x}; 𝔽₂)` for `x ∈ K`. -/
def localRestrictMap {K : Set M} (x : M) (hx : x ∈ K) (k : ℕ) :
    Mod2RelHomology M Kᶜ k →ₗ[ZMod 2] Mod2RelHomology M ({x}ᶜ : Set M) k :=
  relHomologyMap (relInclPairMap (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx))) k

/-- Any two nonzero elements of `H_d(M, M \ {x}; 𝔽₂) ≃ₗ ZMod 2` are equal. -/
lemma localHomology_eq_of_ne_zero {x : M} {a b : Mod2RelHomology M ({x}ᶜ : Set M) d}
    (ha : a ≠ 0) (hb : b ≠ 0) : a = b := by
  let e := localHomologyEquivZMod2 (d := d) x
  apply e.injective
  have ha' : e a ≠ 0 := fun h ↦ ha (e.injective (by simpa using h))
  have hb' : e b ≠ 0 := fun h ↦ hb (e.injective (by simpa using h))
  generalize e a = u at ha' ⊢; generalize e b = v at hb' ⊢
  fin_cases u <;> fin_cases v <;> first | rfl | exact absurd rfl ha' | exact absurd rfl hb'

omit [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] in
/-- For any compact convex subset `K` inside a chart `e.source` and any `x ∈ K`,
`localRestrictMap x hx k : H_k(M, M \ K; 𝔽₂) →ₗ H_k(M, M \ {x}; 𝔽₂)` is bijective. -/
theorem relHomology_chart_convex_iso_point
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) {K : Set M}
    (hKc : IsCompact K) (hKU : K ⊆ e.source) (hKconv : Convex ℝ (e '' K))
    {x : M} (hx : x ∈ K) (k : ℕ) :
    Function.Bijective (localRestrictMap x hx k) := by
  have hxU : x ∈ e.source := hKU hx
  have hKc' : IsCompact (e '' K) := hKc.image_of_continuousOn (e.continuousOn.mono hKU)
  have hUK : e.sourceᶜ ⊆ interior (Kᶜ : Set M) := by
    rw [hKc.isClosed.isOpen_compl.interior_eq]; exact Set.compl_subset_compl.mpr hKU
  have hUx : e.sourceᶜ ⊆ interior ({x}ᶜ : Set M) := by
    rw [isOpen_compl_singleton.interior_eq]; intro y hy hEq; exact hy (hEq ▸ hxU)
  have hVK : e.targetᶜ ⊆ interior ((e '' K)ᶜ : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [hKc'.isClosed.isOpen_compl.interior_eq]
    exact Set.compl_subset_compl.mpr (e.mapsTo.mono_left hKU).image_subset
  have hVx : e.targetᶜ ⊆ interior ({e x}ᶜ : Set (EuclideanSpace ℝ (Fin d))) := by
    rw [isOpen_compl_singleton.interior_eq]; intro y hy hEq; exact hy (hEq ▸ e.map_source hxU)
  let e₁ := mod2RelHomology_excision_open e.open_source hUK k
  let e₂ := mod2RelHomology_excision_open e.open_source hUx k
  let e₃ : Mod2RelHomology ↥e.source (Subtype.val ⁻¹' Kᶜ) k ≃ₗ[ZMod 2]
      Mod2RelHomology ↥e.target (Subtype.val ⁻¹' (e '' K)ᶜ) k :=
    relHomologyEquivOfPairHomeomorph e.toHomeomorphSourceTarget (fun y ↦ by
      change ¬ y.1 ∈ K ↔ ¬ e y.1 ∈ e '' K
      exact not_congr ⟨fun hy ↦ ⟨y.1, hy, rfl⟩, by
        rintro ⟨z, hz, hEq⟩; rwa [e.injOn y.2 (hKU hz) hEq.symm]⟩) k
  let e₄ : Mod2RelHomology ↥e.source (Subtype.val ⁻¹' ({x}ᶜ : Set M)) k ≃ₗ[ZMod 2]
      Mod2RelHomology ↥e.target (Subtype.val ⁻¹' ({e x}ᶜ : Set (EuclideanSpace ℝ (Fin d)))) k :=
    relHomologyEquivOfPairHomeomorph e.toHomeomorphSourceTarget (fun y ↦ by
      change ¬ y.1 = x ↔ ¬ e y.1 = e x
      exact not_congr ⟨fun h ↦ congrArg e h, fun h ↦ e.injOn y.2 hxU h⟩) k
  let e₅ := mod2RelHomology_excision_open e.open_target hVK k
  let e₆ := mod2RelHomology_excision_open e.open_target hVx k
  let fE := relHomologyMap (relInclPairMap (Set.compl_subset_compl.mpr
    (Set.singleton_subset_iff.mpr (Set.mem_image_of_mem e hx)))) k
  have hfE : Function.Bijective fE :=
    relHomology_convex_iso_point hKc' hKconv (Set.mem_image_of_mem e hx) k
  have hcomm : ∀ z, localRestrictMap x hx k (e₁ z) = e₂ (e₄.symm (e₆.symm (fE (e₅ (e₃ z))))) := by
    intro z
    let pMid : PairMap ↥e.source ((Subtype.val : ↥e.source → M) ⁻¹' Kᶜ)
        ↥e.source ((Subtype.val : ↥e.source → M) ⁻¹' ({x}ᶜ : Set M)) :=
      relInclPairMap (fun y hy hEq ↦ hy (hEq ▸ hx))
    let pK : PairMap ↥e.source ((Subtype.val : ↥e.source → M) ⁻¹' Kᶜ) M Kᶜ :=
      ⟨subspaceInclusion e.source, fun _ hy ↦ hy⟩
    let px : PairMap ↥e.source ((Subtype.val : ↥e.source → M) ⁻¹' ({x}ᶜ : Set M)) M ({x}ᶜ : Set M) :=
      ⟨subspaceInclusion e.source, fun _ hy ↦ hy⟩
    let pK' : PairMap ↥e.target ((Subtype.val : ↥e.target → _) ⁻¹' (e '' K)ᶜ)
        (EuclideanSpace ℝ (Fin d)) (e '' K)ᶜ := ⟨subspaceInclusion e.target, fun _ hy ↦ hy⟩
    let px' : PairMap ↥e.target ((Subtype.val : ↥e.target → _) ⁻¹' ({e x}ᶜ : Set _))
        (EuclideanSpace ℝ (Fin d)) ({e x}ᶜ : Set _) := ⟨subspaceInclusion e.target, fun _ hy ↦ hy⟩
    let pC3 : PairMap ↥e.source ((Subtype.val : ↥e.source → M) ⁻¹' Kᶜ)
        ↥e.target ((Subtype.val : ↥e.target → _) ⁻¹' (e '' K)ᶜ) :=
      ⟨⟨e.toHomeomorphSourceTarget, e.toHomeomorphSourceTarget.continuous⟩, fun y hy ↦ by
        rintro ⟨w, hw, hEq⟩; exact hy (e.injOn y.2 (hKU hw) hEq.symm ▸ hw)⟩
    let pC4 : PairMap ↥e.source ((Subtype.val : ↥e.source → M) ⁻¹' ({x}ᶜ : Set M))
        ↥e.target ((Subtype.val : ↥e.target → _) ⁻¹' ({e x}ᶜ : Set _)) :=
      ⟨⟨e.toHomeomorphSourceTarget, e.toHomeomorphSourceTarget.continuous⟩, fun y hy hEq ↦
        hy (e.injOn y.2 hxU hEq)⟩
    let pE : PairMap (EuclideanSpace ℝ (Fin d)) (e '' K)ᶜ (EuclideanSpace ℝ (Fin d)) ({e x}ᶜ : Set _) :=
      relInclPairMap (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr (Set.mem_image_of_mem e hx)))
    have hmid : fE (e₅ (e₃ z)) = e₆ (e₄ (relHomologyMap pMid k z)) := by
      have hL : fE (e₅ (e₃ z)) = relHomologyMap ((pE.comp pK').comp pC3) k z := by
        rw [relHomologyMap_comp, relHomologyMap_comp]; dsimp only [e₅]; rw [mod2RelHomology_excision_open_apply]; rfl
      have hR : e₆ (e₄ (relHomologyMap pMid k z)) = relHomologyMap ((px'.comp pC4).comp pMid) k z := by
        rw [relHomologyMap_comp, relHomologyMap_comp]; dsimp only [e₆]; rw [mod2RelHomology_excision_open_apply]; rfl
      rw [hL, hR]; congr 2
    rw [hmid, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    have hL : localRestrictMap x hx k (e₁ z) =
        relHomologyMap ((relInclPairMap (Set.compl_subset_compl.mpr (Set.singleton_subset_iff.mpr hx))).comp pK) k z := by
      rw [relHomologyMap_comp]; dsimp only [e₁]; rw [mod2RelHomology_excision_open_apply]; rfl
    have hR : e₂ (relHomologyMap pMid k z) = relHomologyMap (px.comp pMid) k z := by
      rw [relHomologyMap_comp]; dsimp only [e₂]; rw [mod2RelHomology_excision_open_apply]; rfl
    rw [hL, hR]; congr 2
  have heq : (localRestrictMap x hx k : _ → _) =
      (fun z ↦ e₂ (e₄.symm (e₆.symm (fE (e₅ (e₃ (e₁.symm z))))))) := by
    ext w; have := hcomm (e₁.symm w); simpa using this
  rw [heq]
  exact e₂.bijective.comp (e₄.symm.bijective.comp (e₆.symm.bijective.comp
    (hfE.comp (e₅.bijective.comp (e₃.bijective.comp e₁.symm.bijective)))))

end ManifoldLocal

end

end SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
