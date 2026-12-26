/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralManifoldOrientation
import SymmetryPhysics.Topology.GeometricBordism.IntegralCohomologyAndClasses.IntegralHomologyMV

/-!
# Compact Convex Cofinality and Unconditional Manifold Homology Finite Generation

1. **Compact convex cofinality in `ℝ^d` (`exists_compactConvex_superset`):** every compact subset
   of a convex open set `U ⊆ ℝ^d` lies in a compact convex subset of `U` containing a chosen
   basepoint `x₀ ∈ U`.
2. **Unconditional finite generation (`intManifold_homology_finite`):** via naturality of the
   integral Mayer–Vietoris connecting map (`intAbsMVConnecting_natural`) and a Noetherian
   finite-image induction over a finite chart cover, every singular homology group `H_k(M; ℤ)` of
   a compact Hausdorff `d`-manifold `M` is finitely generated over `ℤ`.
-/

noncomputable section

namespace SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology

open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.LocalEuclideanHomology
open scoped BigOperators

/-! ### 1. Compact Convex Cofinality in `ℝ^d` -/

lemma isCompact_stdSimplex_fin (ι : Type*) [Fintype ι] : IsCompact (stdSimplex ℝ ι) := by
  refine (isCompact_univ_pi fun _ : ι => isCompact_Icc (a := (0 : ℝ)) (b := 1)).of_isClosed_subset ?_ ?_
  · have hEq : stdSimplex ℝ ι = (⋂ i : ι, (fun f : ι → ℝ => f i) ⁻¹' Set.Ici 0) ∩
        ((fun f : ι → ℝ => ∑ i, f i) ⁻¹' {1}) := by ext f; simp [stdSimplex]
    rw [hEq]
    exact (isClosed_iInter fun i => isClosed_Ici.preimage (continuous_apply i)).inter
      (isClosed_singleton.preimage (continuous_finsetSum _ fun i _ => continuous_apply i))
  · intro f hf i _
    exact ⟨hf.1 i, by linarith [Finset.single_le_sum (fun j _ => hf.1 j) (Finset.mem_univ i), hf.2]⟩

private def intCubeVert {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) (δ : ℝ) (s : Fin d → Bool) :
    EuclideanSpace ℝ (Fin d) :=
  y + (WithLp.equiv 2 (Fin d → ℝ)).symm fun i => if s i then δ else -δ

private lemma norm_intCubeVert_sub_le {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) {δ : ℝ} (hδ : 0 ≤ δ)
    (s : Fin d → Bool) : ‖intCubeVert y δ s - y‖ ≤ (d + 1 : ℝ) * δ := by
  rw [intCubeVert, add_sub_cancel_left]
  have hsq : ‖(WithLp.equiv 2 (Fin d → ℝ)).symm (fun i => if s i then δ else -δ)‖ ^ 2 ≤ ((d + 1 : ℝ) * δ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hsum : (∑ i : Fin d, ‖((WithLp.equiv 2 (Fin d → ℝ)).symm fun j => if s j then δ else -δ).ofLp i‖ ^ 2) = (d : ℝ) * δ ^ 2 := by
      calc _ = ∑ _i : Fin d, δ ^ 2 := Finset.sum_congr rfl fun i _ => by
                change ‖if s i then δ else -δ‖ ^ 2 = δ ^ 2; cases s i <;> simp [Real.norm_eq_abs, sq_abs]
        _ = (d : ℝ) * δ ^ 2 := by simp
    rw [hsum]; have hle : (d : ℝ) ≤ ((d : ℝ) + 1) ^ 2 := by nlinarith
    have hδ2 : 0 ≤ δ ^ 2 := sq_nonneg δ; nlinarith
  have hnn : 0 ≤ (d + 1 : ℝ) * δ := by positivity
  nlinarith [norm_nonneg ((WithLp.equiv 2 (Fin d → ℝ)).symm fun i => if s i then δ else -δ)]

private def intFinsetHull {d : ℕ} (s : Finset (EuclideanSpace ℝ (Fin d))) : Set (EuclideanSpace ℝ (Fin d)) :=
  Set.range fun w : stdSimplex ℝ s => ∑ p : s, w.1 p • p.1

private lemma isCompact_intFinsetHull {d : ℕ} (s : Finset (EuclideanSpace ℝ (Fin d))) : IsCompact (intFinsetHull s) := by
  have hc : Continuous (fun w : stdSimplex ℝ s => ∑ p : s, w.1 p • p.1) :=
    continuous_finsetSum _ fun p _ => ((continuous_apply p).comp continuous_subtype_val).smul continuous_const
  simpa [intFinsetHull, Set.image_univ] using (isCompact_iff_isCompact_univ.mp (isCompact_stdSimplex_fin s)).image hc

private lemma convex_intFinsetHull {d : ℕ} (s : Finset (EuclideanSpace ℝ (Fin d))) : Convex ℝ (intFinsetHull s) := by
  rintro _ ⟨w₁, rfl⟩ _ ⟨w₂, rfl⟩ a b ha hb hab
  refine ⟨⟨fun p => a * w₁.1 p + b * w₂.1 p, fun p => by nlinarith [w₁.2.1 p, w₂.2.1 p], by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, w₁.2.2, w₂.2.2, mul_one, hab]⟩, ?_⟩
  simp only [add_smul, mul_smul, Finset.sum_add_distrib, ← Finset.smul_sum]

private lemma ball_subset_intFinsetHull {d : ℕ} {y : EuclideanSpace ℝ (Fin d)} {δ : ℝ} (hδ : 0 < δ)
    {s : Finset (EuclideanSpace ℝ (Fin d))} (hcube : ∀ b : Fin d → Bool, intCubeVert y δ b ∈ s) :
    Metric.ball y δ ⊆ intFinsetHull s := by
  classical
  intro z hz
  have hcoord : ∀ i : Fin d, |z i - y i| ≤ δ := fun i => by
    rw [show |z i - y i| = ‖(z - y) i‖ by simp [Real.norm_eq_abs]]
    exact (PiLp.norm_apply_le (z - y) i).trans (le_of_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hz))
  let w1 : Fin d → Bool → ℝ := fun i b => if b then (1 + (z i - y i) / δ) / 2 else (1 - (z i - y i) / δ) / 2
  have hw1_nn : ∀ i b, 0 ≤ w1 i b := fun i b => by
    have hab := abs_le.mp (hcoord i)
    have h1 : -1 ≤ (z i - y i) / δ := by rw [le_div_iff₀ hδ]; linarith
    have h2 : (z i - y i) / δ ≤ 1 := by rw [div_le_iff₀ hδ]; linarith
    cases b <;> dsimp only [w1] <;> simp <;> linarith
  have hw1_sum : ∀ i, w1 i true + w1 i false = 1 := fun i => by dsimp only [w1]; simp; ring
  have hw1_val : ∀ i, ∑ b : Bool, w1 i b * (if b then δ else -δ) = z i - y i := fun i => by simp [w1]; field_simp [hδ.ne']; ring
  let W : (Fin d → Bool) → ℝ := fun b => ∏ i : Fin d, w1 i (b i)
  have hW_nn : ∀ b, 0 ≤ W b := fun b => Finset.prod_nonneg fun i _ => hw1_nn i (b i)
  have hW_sum : ∑ b : Fin d → Bool, W b = 1 := by rw [← Fintype.prod_sum (fun i b => w1 i b)]; simp [hw1_sum]
  let g : s → ℝ := fun p => ∑ b : Fin d → Bool, if p = ⟨intCubeVert y δ b, hcube b⟩ then W b else 0
  refine ⟨⟨g, fun p => Finset.sum_nonneg fun b _ => by split_ifs <;> [exact hW_nn b; exact le_refl 0], by
      simp only [g]; rw [Finset.sum_comm]; simp [hW_sum]⟩, ?_⟩
  have hrearr : (∑ p : s, g p • p.1) = ∑ b : Fin d → Bool, W b • intCubeVert y δ b := by
    simp only [g, Finset.sum_smul]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [show (∑ p : s, (if p = ⟨intCubeVert y δ b, hcube b⟩ then W b else 0) • p.1) =
        ∑ p : s, if p = ⟨intCubeVert y δ b, hcube b⟩ then W b • p.1 else 0 from Finset.sum_congr rfl fun p _ => by split_ifs <;> simp]
    simp
  change (∑ p : s, g p • p.1) = z; rw [hrearr]; ext i
  have hpi : (∑ b : Fin d → Bool, W b • intCubeVert y δ b).ofLp i = ∑ b : Fin d → Bool, W b * (y.ofLp i + if b i then δ else -δ) := by
    simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]; rfl
  change (∑ b : Fin d → Bool, W b • intCubeVert y δ b).ofLp i = z.ofLp i; rw [hpi]
  have hsplit : (∑ b : Fin d → Bool, W b * (y.ofLp i + if b i then δ else -δ)) = (∑ b : Fin d → Bool, W b) * y.ofLp i +
      ∑ b : Fin d → Bool, ∏ j : Fin d, (if j = i then w1 j (b j) * (if b j then δ else -δ) else w1 j (b j)) := by
    rw [Finset.sum_mul, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun b _ => ?_; rw [mul_add]; congr 1
    dsimp only [W]; rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase Finset.univ (fun j => if j = i then w1 j (b j) * (if b j then δ else -δ) else w1 j (b j)) (Finset.mem_univ i)]
    simp only [↓reduceIte, mul_right_comm]; congr 1; exact Finset.prod_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
  rw [hsplit, hW_sum, one_mul, ← Fintype.prod_sum (fun j c => if j = i then w1 j c * (if c then δ else -δ) else w1 j c),
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  have hrest : (∏ j ∈ Finset.univ.erase i, ∑ c : Bool, if j = i then w1 j c * (if c then δ else -δ) else w1 j c) = 1 :=
    Finset.prod_eq_one fun j hj => by simp [(Finset.mem_erase.mp hj).1, hw1_sum j]
  simp only [↓reduceIte, hrest, mul_one, hw1_val i, add_sub_cancel]

/-- Compact convex subsets containing `x₀` are cofinal in `CompactIn U` for convex open `U ⊆ ℝ^d`. -/
lemma exists_compactConvex_superset {d : ℕ} {U : Set (EuclideanSpace ℝ (Fin d))}
    (hU : IsOpen U) (hconv : Convex ℝ U) {x₀ : EuclideanSpace ℝ (Fin d)} (hx₀ : x₀ ∈ U) (K : CompactIn U) :
    ∃ L : CompactIn U, Convex ℝ L.1 ∧ x₀ ∈ L.1 ∧ K ≤ L := by
  classical
  choose r hr_pos hr_sub using fun y : K.1 => Metric.isOpen_iff.mp hU y.1 (K.2.2 y.2)
  let δ : K.1 → ℝ := fun y => r y / (2 * (d + 1 : ℝ))
  have hδ_pos : ∀ y : K.1, 0 < δ y := fun y => div_pos (hr_pos y) (by positivity)
  obtain ⟨t, htCov⟩ := K.2.1.elim_finite_subcover (fun y : K.1 => Metric.ball y.1 (δ y))
    (fun _ => Metric.isOpen_ball) (fun y hy => Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (hδ_pos ⟨y, hy⟩)⟩)
  let s : Finset (EuclideanSpace ℝ (Fin d)) := insert x₀ (t.biUnion fun y => Finset.univ.image (intCubeVert y.1 (δ y)))
  have hsU : (s : Set _) ⊆ U := by
    intro p hp; simp only [s, Finset.coe_insert, Finset.coe_biUnion, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_insert_iff, Set.mem_iUnion, Set.mem_range] at hp
    rcases hp with rfl | ⟨y, _, b, rfl⟩
    · exact hx₀
    · refine hr_sub y ?_; rw [Metric.mem_ball, dist_eq_norm]
      have h1 := norm_intCubeVert_sub_le y.1 (hδ_pos y).le b
      have h2 : (d + 1 : ℝ) * δ y = r y / 2 := by dsimp only [δ]; field_simp
      linarith [hr_pos y]
  refine ⟨⟨intFinsetHull s, isCompact_intFinsetHull s, fun _ ⟨w, hw⟩ => hw ▸ hconv.sum_mem (fun p _ => w.2.1 p) w.2.2 (fun p _ => hsU p.2)⟩,
    convex_intFinsetHull s, ⟨⟨fun q => if q = ⟨x₀, Finset.mem_insert_self x₀ _⟩ then 1 else 0,
      fun q => by dsimp only; split_ifs <;> norm_num, by simp⟩, by simp⟩, fun z hz => ?_⟩
  obtain ⟨y, hyt, hzb⟩ := Set.mem_iUnion₂.mp (htCov hz)
  exact ball_subset_intFinsetHull (hδ_pos y) (fun b => Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨y, hyt, Finset.mem_image.mpr ⟨b, Finset.mem_univ b, rfl⟩⟩)) hzb

/-! ### 2. Naturality of `intAbsMVConnecting` and Unconditional Finite Generation -/

private lemma intAbsMVConnecting_natural {M : Type} [TopologicalSpace M] {V₁ V₂ B₁ B₂ : Set M}
    (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂) (hB₁ : IsOpen B₁) (hB₂ : IsOpen B₂)
    (h1 : V₁ ⊆ B₁) (h2 : V₂ ⊆ B₂) (m : ℕ) (x : IntTopHomology ↥(V₁ ∪ V₂ : Set M) (m + 1)) :
    intAbsMVConnecting hB₁ hB₂ m (intTopHomologyMap (openIncl (Set.union_subset_union h1 h2)) (m + 1) x) =
      intTopHomologyMap (openIncl (Set.inter_subset_inter h1 h2)) m (intAbsMVConnecting hV₁ hV₂ m x) := by
  let c := intAbsMVConnecting hV₁ hV₂ m x
  obtain ⟨z, hz⟩ := Submodule.Quotient.mk_surjective _ c
  have hker : intAbsMVIncl V₁ V₂ m c = 0 := LinearMap.mem_ker.mp (by rw [intAbsMV_exact_at_inter hV₁ hV₂ m]; exact ⟨x, rfl⟩)
  rw [← hz] at hker
  obtain ⟨w₁, hw₁⟩ := (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.fst hker)
  obtain ⟨w₂, hw₂⟩ := (Submodule.Quotient.mk_eq_zero _).mp (congrArg Prod.snd hker)
  have hw₁' : intBoundary (topSSet ↥V₁) m w₁ = intChainMap (topSSetMap (openIncl Set.inter_subset_left)) m z.1 := congrArg Subtype.val hw₁
  have hw₂' : intBoundary (topSSet ↥V₂) m w₂ = intChainMap (topSSetMap (openIncl Set.inter_subset_right)) m z.1 := congrArg Subtype.val hw₂
  obtain ⟨hcyc, hUVcyc, hspecV⟩ := intAbsMVConnecting_spec hV₁ hV₂ m w₁ w₂ z.1 hw₁' hw₂'
  let y : IntTopHomology ↥(V₁ ∪ V₂ : Set M) (m + 1) := intHomologyMk _ (m + 1) ⟨_, hcyc⟩
  have hz' : intHomologyMk (topSSet ↥(V₁ ∩ V₂ : Set M)) m z = c := hz
  have hdiff : x - y ∈ LinearMap.range (intAbsMVSum V₁ V₂ (m + 1)) := by
    rw [← intAbsMV_exact_at_union hV₁ hV₂ m]
    refine LinearMap.mem_ker.mpr (by rw [map_sub, hspecV, show intHomologyMk _ m ⟨z.1, hUVcyc⟩ = intHomologyMk _ m z from rfl, hz']; exact sub_self c)
  rcases hdiff with ⟨⟨a, b⟩, hab⟩
  have hxEq : x = y + intAbsMVSum V₁ V₂ (m + 1) (a, b) := by rw [hab]; abel
  have hsum0 : intAbsMVConnecting hB₁ hB₂ m (intTopHomologyMap (openIncl (Set.union_subset_union h1 h2)) (m + 1) (intAbsMVSum V₁ V₂ (m + 1) (a, b))) = 0 := by
    have hmem : intTopHomologyMap (openIncl (Set.union_subset_union h1 h2)) (m + 1) (intAbsMVSum V₁ V₂ (m + 1) (a, b)) ∈
        LinearMap.range (intAbsMVSum B₁ B₂ (m + 1)) :=
      ⟨(intTopHomologyMap (openIncl h1) (m + 1) a, intTopHomologyMap (openIncl h2) (m + 1) b), by
        change intTopHomologyMap _ (m + 1) (intTopHomologyMap _ (m + 1) a) - intTopHomologyMap _ (m + 1) (intTopHomologyMap _ (m + 1) b) =
          intTopHomologyMap _ (m + 1) (intTopHomologyMap _ (m + 1) a - intTopHomologyMap _ (m + 1) b)
        rw [map_sub]; congr 1
        · exact Quotient.inductionOn' a fun u => congrArg (intHomologyMk _ _) (Subtype.ext (by
            change intChainMap _ _ (intChainMap _ _ u.1) = intChainMap _ _ (intChainMap _ _ u.1); rw [← intChainMap_comp, ← intChainMap_comp]; rfl))
        · exact Quotient.inductionOn' b fun u => congrArg (intHomologyMk _ _) (Subtype.ext (by
            change intChainMap _ _ (intChainMap _ _ u.1) = intChainMap _ _ (intChainMap _ _ u.1); rw [← intChainMap_comp, ← intChainMap_comp]; rfl))⟩
    exact LinearMap.mem_ker.mp ((intAbsMV_exact_at_union hB₁ hB₂ m).symm ▸ hmem)
  obtain ⟨hcycB, _, hspecB⟩ := intAbsMVConnecting_spec hB₁ hB₂ m
    (intChainMap (topSSetMap (openIncl h1)) (m + 1) w₁) (intChainMap (topSSetMap (openIncl h2)) (m + 1) w₂)
    (intChainMap (topSSetMap (openIncl (Set.inter_subset_inter h1 h2))) m z.1)
    (by rw [← intChainMap_boundary, hw₁', ← intChainMap_comp, ← intChainMap_comp]; rfl)
    (by rw [← intChainMap_boundary, hw₂', ← intChainMap_comp, ← intChainMap_comp]; rfl)
  have hcEq : intAbsMVConnecting hV₁ hV₂ m x = c := rfl
  rw [hcEq, hxEq, map_add, map_add, hsum0, add_zero]
  have hyB : intTopHomologyMap (openIncl (Set.union_subset_union h1 h2)) (m + 1) y = intHomologyMk _ (m + 1) ⟨_, hcycB⟩ :=
    congrArg (intHomologyMk _ (m + 1)) (Subtype.ext (by
      change intChainMap _ _ (_ - _) = intChainMap _ _ (intChainMap _ _ w₁) - intChainMap _ _ (intChainMap _ _ w₂)
      rw [map_sub, ← intChainMap_comp, ← intChainMap_comp, ← intChainMap_comp, ← intChainMap_comp]; rfl))
  rw [hyB, hspecB, ← hz]; rfl

private lemma module_finite_of_exact {R A B : Type*} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] (f : A →ₗ[R] B) (hker : (LinearMap.ker f).FG) (himg : (LinearMap.range f).FG) :
    Module.Finite R A := by
  classical
  obtain ⟨sK, hsK⟩ := hker; obtain ⟨sR, hsR⟩ := himg
  let lift : sR → A := fun r => (show r.1 ∈ LinearMap.range f from hsR ▸ Submodule.subset_span r.2).choose
  refine Module.Finite.of_fg_top ⟨sK ∪ Finset.univ.image lift, eq_top_iff.mpr fun x _ => ?_⟩
  have hfx : f x ∈ Submodule.span R (sR : Set B) := hsR ▸ ⟨x, rfl⟩
  rw [Finsupp.mem_span_iff_linearCombination] at hfx; obtain ⟨g, hg⟩ := hfx
  let y : A := g.sum fun r c => c • lift r
  have hfy : f y = f x := by
    rw [← hg]; simp only [y, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [map_smul]; congr 1
    exact (show r.1 ∈ LinearMap.range f from hsR ▸ Submodule.subset_span r.2).choose_spec
  have hxy : x - y ∈ Submodule.span R (sK : Set A) := hsK ▸ LinearMap.mem_ker.mpr (by rw [map_sub, hfy, sub_self])
  have hxy' : x - y ∈ Submodule.span R ((sK ∪ Finset.univ.image lift : Finset A) : Set A) :=
    Submodule.span_mono (Finset.coe_subset.mpr Finset.subset_union_left) hxy
  have hy' : y ∈ Submodule.span R ((sK ∪ Finset.univ.image lift : Finset A) : Set A) :=
    Submodule.sum_mem _ fun r _ => Submodule.smul_mem _ (g r)
      (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_union_right _ (Finset.mem_image_of_mem lift (Finset.mem_univ r)))))
  simpa using Submodule.add_mem _ hxy' hy'

private lemma submodule_fg_of_le_fg {R A : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup A] [Module R A] {P Q : Submodule R A} (hP : P.FG) (hQP : Q ≤ P) : Q.FG := by
  classical
  have : Module.Finite R P := Module.Finite.iff_fg.mpr hP
  obtain ⟨s, hs⟩ := IsNoetherian.noetherian (Submodule.comap P.subtype Q)
  refine ⟨s.image Subtype.val, le_antisymm (Submodule.span_le.mpr fun _ hx => by
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩; exact (hs ▸ Submodule.subset_span ha : a ∈ Submodule.comap P.subtype Q))
    fun z hz => ?_⟩
  have hmem : (⟨z, hQP hz⟩ : P) ∈ Submodule.span R (s : Set P) := hs ▸ hz
  rw [Finsupp.mem_span_iff_linearCombination] at hmem; obtain ⟨g, hg⟩ := hmem
  have hval : z = ∑ a ∈ g.support, g a • (a : P).1 := by
    have := congrArg Subtype.val hg; simpa [Finsupp.linearCombination_apply, Finsupp.sum] using this.symm
  rw [hval]; exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ (g a)
    (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem Subtype.val a.2)))

private lemma intTopHomology_finite_of_eq {M : Type} [TopologicalSpace M] {S T : Set M} (h : S = T) (k : ℕ)
    (hS : Module.Finite ℤ (IntTopHomology ↥S k)) : Module.Finite ℤ (IntTopHomology ↥T k) := by subst h; exact hS

private lemma intTopHomology_finite_union {M : Type} [TopologicalSpace M] {A B : Set M}
    (hA : IsOpen A) (hB : IsOpen B) (hFA : ∀ k, Module.Finite ℤ (IntTopHomology ↥A k))
    (hFB : ∀ k, Module.Finite ℤ (IntTopHomology ↥B k)) (hFAB : ∀ k, Module.Finite ℤ (IntTopHomology ↥(A ∩ B : Set M) k)) :
    ∀ k, Module.Finite ℤ (IntTopHomology ↥(A ∪ B : Set M) k) := fun k => by
  cases k with
  | zero =>
    have := hFA 0; have := hFB 0
    exact Module.Finite.of_surjective (intAbsMVSum A B 0) (intAbsMVSum_zero_surjective hA hB)
  | succ m =>
    have := hFA (m + 1); have := hFB (m + 1); have := hFAB m
    have hker : (LinearMap.ker (intAbsMVConnecting hA hB m)).FG := by
      rw [intAbsMV_exact_at_union hA hB m, LinearMap.range_eq_map]
      exact (Module.Finite.fg_top (R := ℤ) (M := IntTopHomology ↥A (m + 1) × IntTopHomology ↥B (m + 1))).map (intAbsMVSum A B (m + 1))
    have himg : (LinearMap.range (intAbsMVConnecting hA hB m)).FG := IsNoetherian.noetherian _
    exact module_finite_of_exact (intAbsMVConnecting hA hB m) hker himg

private lemma intTopHomology_chartConvex_finite {d : ℕ} {M : Type} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) (W : Set M) (hWe : W ⊆ e.source) (hWc : Convex ℝ (e '' W)) (k : ℕ) :
    Module.Finite ℤ (IntTopHomology ↥W k) := by
  by_cases hne : W.Nonempty
  · obtain ⟨x₀, hx₀⟩ := hne
    let φ : ↥W ≃ₜ ↥(e '' W) :=
      { toFun := fun u => ⟨e u.1, u.1, u.2, rfl⟩
        invFun := fun v => ⟨e.symm v.1, by rcases v.2 with ⟨x, hxW, hxv⟩; rw [← hxv, e.left_inv (hWe hxW)]; exact hxW⟩
        left_inv := fun u => Subtype.ext (e.left_inv (hWe u.2))
        right_inv := fun v => Subtype.ext (by change e (e.symm v.1) = v.1; rcases v.2 with ⟨x, hxW, hxv⟩; rw [← hxv, e.right_inv (e.map_source (hWe hxW))])
        continuous_toFun := (e.continuousOn.comp_continuous continuous_subtype_val fun u => hWe u.2).subtype_mk _
        continuous_invFun := (e.continuousOn_symm.comp_continuous continuous_subtype_val fun v => by
          rcases v.2 with ⟨x, hxW, hxv⟩; rw [← hxv]; exact e.map_source (hWe hxW)).subtype_mk fun v => by
          rcases v.2 with ⟨x, hxW, hxv⟩; change e.symm v.1 ∈ W; rw [← hxv, e.left_inv (hWe hxW)]; exact hxW }
    have : ContractibleSpace ↥(e '' W) := hWc.contractibleSpace ⟨e x₀, x₀, hx₀, rfl⟩
    cases k with
    | zero =>
      let eq0 := (intTopHomologyEquivOfHomeomorph φ 0).trans (intTopHomology_contractible_zero_equiv ↥(e '' W))
      exact Module.Finite.of_surjective eq0.symm.toLinearMap eq0.symm.surjective
    | succ m =>
      have := (intTopHomologyEquivOfHomeomorph φ (m + 1)).toEquiv.subsingleton_congr.mpr
        (intTopHomology_contractible_pos_subsingleton ↥(e '' W) (m + 1) (Nat.succ_pos m))
      exact Module.Finite.of_fg_top ⟨∅, eq_top_iff.mpr fun z _ => by rw [Subsingleton.elim z 0]; exact Submodule.zero_mem _⟩
  · have : IsEmpty ↥W := ⟨fun u => hne ⟨u.1, u.2⟩⟩
    have : Subsingleton (IntTopHomology ↥W k) := ⟨fun x y => Quotient.inductionOn₂' x y fun _ _ =>
      congrArg (intHomologyMk _ k) (Subtype.ext (Finsupp.ext fun σ =>
        IsEmpty.elim ‹IsEmpty ↥W› (((TopCat.of ↥W).toSSetObjEquiv (op ⦋k⦌) σ) (stdSimplexZeroVertex k))))⟩
    exact Module.Finite.of_fg_top ⟨∅, eq_top_iff.mpr fun z _ => by rw [Subsingleton.elim z 0]; exact Submodule.zero_mem _⟩

private lemma intTopHomology_biUnion_chartConvex_finite {d : ℕ} {M α : Type} [TopologicalSpace M] [DecidableEq α]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) (t : Finset α) (F : α → Set M)
    (hFo : ∀ i ∈ t, IsOpen (F i)) (hFe : ∀ i ∈ t, F i ⊆ e.source) (hFc : ∀ i ∈ t, Convex ℝ (e '' F i)) :
    ∀ k, Module.Finite ℤ (IntTopHomology ↥(⋃ i ∈ t, F i : Set M) k) := by
  induction t using Finset.induction_on generalizing F with
  | empty =>
    intro k
    have : IsEmpty ↥(⋃ i ∈ (∅ : Finset α), F i : Set M) := ⟨fun ⟨_, hx⟩ => by simp at hx⟩
    have : Subsingleton (IntTopHomology ↥(⋃ i ∈ (∅ : Finset α), F i : Set M) k) := ⟨fun x y => Quotient.inductionOn₂' x y fun _ _ =>
      congrArg (intHomologyMk _ k) (Subtype.ext (Finsupp.ext fun σ =>
        IsEmpty.elim ‹IsEmpty _› (((TopCat.of _).toSSetObjEquiv (op ⦋k⦌) σ) (stdSimplexZeroVertex k))))⟩
    exact Module.Finite.of_fg_top ⟨∅, eq_top_iff.mpr fun z _ => by rw [Subsingleton.elim z 0]; exact Submodule.zero_mem _⟩
  | @insert a t' _ ih =>
    have hFa := hFo a (Finset.mem_insert_self a t'); have hFt := isOpen_biUnion fun i hi => hFo i (Finset.mem_insert_of_mem hi)
    have hInter : ∀ k, Module.Finite ℤ (IntTopHomology ↥(F a ∩ (⋃ i ∈ t', F i) : Set M) k) := by
      have hEq : F a ∩ (⋃ i ∈ t', F i) = ⋃ i ∈ t', (F a ∩ F i) := by ext x; simp
      have h1 := ih (fun i => F a ∩ F i) (fun i hi => hFa.inter (hFo i (Finset.mem_insert_of_mem hi)))
        (fun i hi => Set.inter_subset_left.trans (hFe a (Finset.mem_insert_self a t')))
        (fun i hi => by
          have hE : e '' (F a ∩ F i) = e '' F a ∩ e '' F i :=
            Set.image_inter_on fun x hx y hy hxy => e.injOn (hFe i (Finset.mem_insert_of_mem hi) hx) (hFe a (Finset.mem_insert_self a t') hy) hxy
          rw [hE]; exact (hFc a (Finset.mem_insert_self a t')).inter (hFc i (Finset.mem_insert_of_mem hi)))
      intro k; exact intTopHomology_finite_of_eq hEq.symm k (h1 k)
    have hEqU : (⋃ i ∈ insert a t', F i) = F a ∪ (⋃ i ∈ t', F i) := by ext x; simp
    intro k
    exact intTopHomology_finite_of_eq hEqU.symm k
      (intTopHomology_finite_union hFa hFt (intTopHomology_chartConvex_finite e (F a) (hFe a (Finset.mem_insert_self a t')) (hFc a (Finset.mem_insert_self a t')))
        (ih F (fun i hi => hFo i (Finset.mem_insert_of_mem hi)) (fun i hi => hFe i (Finset.mem_insert_of_mem hi))
          (fun i hi => hFc i (Finset.mem_insert_of_mem hi))) hInter k)

private lemma intTopHomology_chartCompact_open_finite {d : ℕ} {M : Type} [TopologicalSpace M]
    (e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin d))) {K U : Set M}
    (hKc : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) (hKe : K ⊆ e.source) :
    ∃ V : Set M, IsOpen V ∧ K ⊆ V ∧ V ⊆ U ∧ ∀ k, Module.Finite ℤ (IntTopHomology ↥V k) := by
  classical
  have hball : ∀ x : K, ∃ B : Set M, IsOpen B ∧ x.1 ∈ B ∧ B ⊆ U ∩ e.source ∧ Convex ℝ (e '' B) := fun ⟨x, hx⟩ => by
    have heU : IsOpen (e '' (U ∩ e.source)) := by
      have h1 : e '' (U ∩ e.source) = e.target ∩ e.symm ⁻¹' U := by
        ext y; simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
        exact ⟨fun ⟨z, ⟨hzU, hzs⟩, hzy⟩ => ⟨hzy ▸ e.map_source hzs, hzy ▸ (e.left_inv hzs).symm ▸ hzU⟩,
          fun ⟨hyT, hyU⟩ => ⟨e.symm y, ⟨hyU, e.map_target hyT⟩, e.right_inv hyT⟩⟩
      rw [h1]; exact e.continuousOn_symm.isOpen_inter_preimage e.open_target hU
    obtain ⟨r, hr, hbr⟩ := Metric.isOpen_iff.mp heU (e x) ⟨x, ⟨hKU hx, hKe hx⟩, rfl⟩
    have hbt : Metric.ball (e x) r ⊆ e.target := hbr.trans (e.mapsTo.mono_left Set.inter_subset_right).image_subset
    let B := e.symm '' Metric.ball (e x) r
    have hBsub : B ⊆ U ∩ e.source := by rintro _ ⟨y, hy, rfl⟩; rcases hbr hy with ⟨z, hz, rfl⟩; rwa [e.left_inv hz.2]
    have hBopen : IsOpen B := by
      have h1 : B = e.source ∩ e ⁻¹' Metric.ball (e x) r := by
        ext z; simp only [B, Set.mem_image, Set.mem_inter_iff, Set.mem_preimage]
        exact ⟨fun ⟨y, hy, hyz⟩ => ⟨hyz ▸ e.map_target (hbt hy), hyz ▸ (e.right_inv (hbt hy)).symm ▸ hy⟩,
          fun ⟨hzs, hzb⟩ => ⟨e z, hzb, e.left_inv hzs⟩⟩
      rw [h1]; exact e.continuousOn.isOpen_inter_preimage e.open_source Metric.isOpen_ball
    have heB : e '' B = Metric.ball (e x) r := by
      ext y; simp only [B, Set.mem_image]
      exact ⟨fun ⟨_, ⟨z, hz, rfl⟩, hy⟩ => hy ▸ (e.right_inv (hbt hz)).symm ▸ hz, fun hy => ⟨e.symm y, ⟨y, hy, rfl⟩, e.right_inv (hbt hy)⟩⟩
    exact ⟨B, hBopen, ⟨e x, Metric.mem_ball_self hr, e.left_inv (hKe hx)⟩, hBsub, heB.symm ▸ convex_ball (e x) r⟩
  choose B hBo hxB hBsub hBconv using hball
  obtain ⟨s, hsCov⟩ := hKc.elim_finite_subcover B hBo (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, hxB ⟨x, hx⟩⟩)
  exact ⟨⋃ x ∈ s, B x, isOpen_biUnion fun x _ => hBo x, hsCov,
    Set.iUnion₂_subset fun x _ => (hBsub x).trans Set.inter_subset_left,
    intTopHomology_biUnion_chartConvex_finite e s B (fun x _ => hBo x) (fun x _ => (hBsub x).trans Set.inter_subset_right) (fun x _ => hBconv x)⟩

/-- **Unconditional Finite Generation:** every singular homology group `H_k(M; ℤ)` of a compact
Hausdorff `d`-manifold `M` is finitely generated over `ℤ`. -/
theorem intManifold_homology_finite (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) M] (k : ℕ) : Module.Finite ℤ (IntTopHomology M k) := by
  classical
  have : LocallyCompactSpace M := intManifoldLocallyCompactSpace (d := d) M
  let HasFinImg (V U : Set M) (hVU : V ⊆ U) : Prop := ∀ m, (LinearMap.range (intTopHomologyMap (openIncl hVU) m)).FG
  have hShrink : ∀ {K B : Set M}, IsCompact K → IsOpen B → K ⊆ B → ∃ C : Set M, IsCompact C ∧ K ⊆ interior C ∧ C ⊆ B := fun {K B} hKc hBo hKB => by
    choose C hC_nhds hCB hCc using fun x : K => LocallyCompactSpace.local_compact_nhds x.1 B (hBo.mem_nhds (hKB x.2))
    obtain ⟨t, ht⟩ := hKc.elim_finite_subcover (fun x : K => interior (C x)) (fun _ => isOpen_interior)
      (fun x hx => Set.mem_iUnion.mpr ⟨⟨x, hx⟩, mem_interior_iff_mem_nhds.mpr (hC_nhds ⟨x, hx⟩)⟩)
    refine ⟨⋃ x ∈ t, C x, t.isCompact_biUnion fun x _ => hCc x, ht.trans (Set.iUnion₂_subset fun x hx =>
      interior_mono (Set.subset_biUnion_of_mem hx)), Set.iUnion₂_subset fun x _ => hCB x⟩
  have hGlue : ∀ {V₁ V₂ B₁ B₂ U : Set M} (hV₁ : IsOpen V₁) (hV₂ : IsOpen V₂) (hB₁ : IsOpen B₁) (hB₂ : IsOpen B₂)
      (h1 : V₁ ⊆ B₁) (h2 : V₂ ⊆ B₂) (h1U : B₁ ⊆ U) (h2U : B₂ ⊆ U),
      HasFinImg (V₁ ∩ V₂) (B₁ ∩ B₂) (Set.inter_subset_inter h1 h2) → HasFinImg B₁ U h1U → HasFinImg B₂ U h2U →
      HasFinImg (V₁ ∪ V₂) U ((Set.union_subset_union h1 h2).trans (Set.union_subset h1U h2U)) := by
    intro V₁ V₂ B₁ B₂ U hV₁ hV₂ hB₁ hB₂ h1 h2 h1U h2U hInt hF1 hF2 m
    let hVB : V₁ ∪ V₂ ⊆ B₁ ∪ B₂ := Set.union_subset_union h1 h2
    let hBU : B₁ ∪ B₂ ⊆ U := Set.union_subset h1U h2U
    let fBU := intTopHomologyMap (openIncl hBU) m
    let fVB := intTopHomologyMap (openIncl hVB) m
    have hcomp : intTopHomologyMap (openIncl (hVB.trans hBU)) m = fBU.comp fVB := LinearMap.ext fun z =>
      Quotient.inductionOn' z fun c => congrArg (intHomologyMk _ m) (Subtype.ext (by
        change intChainMap _ m c.1 = intChainMap _ m (intChainMap _ m c.1); rw [← intChainMap_comp]; rfl))
    have hSumImg : Submodule.map fBU (LinearMap.range (intAbsMVSum B₁ B₂ m)) ≤
        LinearMap.range (intTopHomologyMap (openIncl h1U) m) ⊔ LinearMap.range (intTopHomologyMap (openIncl h2U) m) := by
      rintro _ ⟨_, ⟨⟨a, b⟩, rfl⟩, rfl⟩
      have hsub : fBU (intAbsMVSum B₁ B₂ m (a, b)) = intTopHomologyMap (openIncl h1U) m a - intTopHomologyMap (openIncl h2U) m b := by
        change fBU (intTopHomologyMap _ m a - intTopHomologyMap _ m b) = _; rw [map_sub]; congr 1
        · exact Quotient.inductionOn' a fun u => congrArg (intHomologyMk _ m) (Subtype.ext (by change intChainMap _ m (intChainMap _ m u.1) = _; rw [← intChainMap_comp]; rfl))
        · exact Quotient.inductionOn' b fun u => congrArg (intHomologyMk _ m) (Subtype.ext (by change intChainMap _ m (intChainMap _ m u.1) = _; rw [← intChainMap_comp]; rfl))
      rw [hsub]; exact Submodule.sub_mem _ (Submodule.mem_sup_left ⟨a, rfl⟩) (Submodule.mem_sup_right ⟨b, rfl⟩)
    have hSupFG : (LinearMap.range (intTopHomologyMap (openIncl h1U) m) ⊔ LinearMap.range (intTopHomologyMap (openIncl h2U) m)).FG :=
      (hF1 m).sup (hF2 m)
    cases m with
    | zero =>
      rw [hcomp, LinearMap.range_comp]
      exact submodule_fg_of_le_fg hSupFG ((Submodule.map_mono fun y _ => intAbsMVSum_zero_surjective hB₁ hB₂ y).trans hSumImg)
    | succ r =>
      let δB := intAbsMVConnecting hB₁ hB₂ r
      have hδsub : Submodule.map δB (LinearMap.range fVB) ≤ LinearMap.range (intTopHomologyMap (openIncl (Set.inter_subset_inter h1 h2)) r) := by
        rintro _ ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨intAbsMVConnecting hV₁ hV₂ r x, (intAbsMVConnecting_natural hV₁ hV₂ hB₁ hB₂ h1 h2 r x).symm⟩
      obtain ⟨s, hs⟩ := submodule_fg_of_le_fg (hInt r) hδsub
      choose v hv hvδ using fun y : s => (show y.1 ∈ Submodule.map δB (LinearMap.range fVB) from hs ▸ Submodule.subset_span y.2)
      let P : Submodule ℤ (IntTopHomology ↥U (r + 1)) :=
        Submodule.span ℤ ((Finset.univ.image fun y : s => fBU (v y) : Finset _) : Set _) ⊔
        (LinearMap.range (intTopHomologyMap (openIncl h1U) (r + 1)) ⊔ LinearMap.range (intTopHomologyMap (openIncl h2U) (r + 1)))
      have hPFG : P.FG := Submodule.FG.sup ⟨Finset.univ.image fun y : s => fBU (v y), rfl⟩ hSupFG
      have hle : Submodule.map fBU (LinearMap.range fVB) ≤ P := by
        rintro _ ⟨z, hz, rfl⟩
        have hδz : δB z ∈ Submodule.span ℤ (s : Set _) := hs ▸ ⟨z, hz, rfl⟩
        rw [Finsupp.mem_span_iff_linearCombination] at hδz; obtain ⟨g, hg⟩ := hδz
        let w := g.sum fun y c => c • v y
        have hker : z - w ∈ LinearMap.range (intAbsMVSum B₁ B₂ (r + 1)) := by
          rw [← intAbsMV_exact_at_union hB₁ hB₂ r]; refine LinearMap.mem_ker.mpr ?_
          rw [map_sub, sub_eq_zero, ← hg]; simp only [w, Finsupp.linearCombination_apply, Finsupp.sum, map_sum]
          exact (Finset.sum_congr rfl fun y _ => by rw [map_smul, hvδ y]; rfl).symm
        have hwP : fBU w ∈ P := Submodule.mem_sup_left (by
          simp only [w, Finsupp.sum, map_sum]; exact Submodule.sum_mem _ fun y _ => by
            rw [map_smul]; exact Submodule.smul_mem _ (g y) (Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ y)))))
        have hzwP : fBU (z - w) ∈ P := Submodule.mem_sup_right (hSumImg ⟨z - w, hker, rfl⟩)
        simpa [map_sub] using Submodule.add_mem P hzwP hwP
      rw [hcomp, LinearMap.range_comp]; exact submodule_fg_of_le_fg hPFG hle
  have hMain : ∀ (t : Finset M) (K : M → Set M), (∀ x ∈ t, IsCompact (K x) ∧ K x ⊆ (chartAt (EuclideanSpace ℝ (Fin d)) x).source) →
      ∃ V : Set M, IsOpen V ∧ (⋃ x ∈ t, K x) ⊆ V ∧ HasFinImg V Set.univ (Set.subset_univ V) := by
    intro t; induction t using Finset.induction_on with
    | empty =>
      intro K _
      refine ⟨∅, isOpen_empty, by simp, fun m => ?_⟩
      have : IsEmpty ↥(∅ : Set M) := ⟨fun u => u.2⟩
      have : Subsingleton (IntTopHomology ↥(∅ : Set M) m) := ⟨fun a b => Quotient.inductionOn₂' a b fun _ _ =>
        congrArg (intHomologyMk _ m) (Subtype.ext (Finsupp.ext fun σ => IsEmpty.elim ‹IsEmpty _› (((TopCat.of _).toSSetObjEquiv (op ⦋m⦌) σ) (stdSimplexZeroVertex m))))⟩
      have htop : (⊤ : Submodule ℤ (IntTopHomology ↥(∅ : Set M) m)).FG :=
        ⟨∅, eq_top_iff.mpr fun z _ => by rw [Subsingleton.elim z 0]; exact Submodule.zero_mem _⟩
      rw [LinearMap.range_eq_map]; exact htop.map (intTopHomologyMap (openIncl (Set.subset_univ ∅)) m)
    | @insert a s _ ih =>
      intro K hK
      obtain ⟨B₁, hB₁o, hK₁B₁, hB₁e, hB₁fin⟩ := intTopHomology_chartCompact_open_finite (chartAt (EuclideanSpace ℝ (Fin d)) a)
        (hK a (Finset.mem_insert_self a s)).1 (chartAt _ a).open_source (hK a (Finset.mem_insert_self a s)).2 (hK a (Finset.mem_insert_self a s)).2
      obtain ⟨B₂, hB₂o, hK₂B₂, hB₂fin⟩ := ih K fun x hx => hK x (Finset.mem_insert_of_mem hx)
      obtain ⟨C₁, hC₁c, hK₁C₁, hC₁B₁⟩ := hShrink (hK a (Finset.mem_insert_self a s)).1 hB₁o hK₁B₁
      obtain ⟨C₂, hC₂c, hK₂C₂, hC₂B₂⟩ := hShrink (s.isCompact_biUnion fun x hx => (hK x (Finset.mem_insert_of_mem hx)).1) hB₂o hK₂B₂
      obtain ⟨W, _, hCW, hWB, hWfin⟩ := intTopHomology_chartCompact_open_finite (chartAt (EuclideanSpace ℝ (Fin d)) a)
        (hC₁c.inter hC₂c) (hB₁o.inter hB₂o) (Set.inter_subset_inter hC₁B₁ hC₂B₂) (Set.inter_subset_left.trans (hC₁B₁.trans hB₁e))
      have hIntFin : HasFinImg (interior C₁ ∩ interior C₂) (B₁ ∩ B₂) (Set.inter_subset_inter (interior_subset.trans hC₁B₁) (interior_subset.trans hC₂B₂)) := fun m => by
        have hsub : interior C₁ ∩ interior C₂ ⊆ W := (Set.inter_subset_inter interior_subset interior_subset).trans hCW
        have := hWfin m
        have hcomp : intTopHomologyMap (openIncl (Set.inter_subset_inter (interior_subset.trans hC₁B₁) (interior_subset.trans hC₂B₂))) m =
            (intTopHomologyMap (openIncl hWB) m).comp (intTopHomologyMap (openIncl hsub) m) := LinearMap.ext fun z =>
          Quotient.inductionOn' z fun c => congrArg (intHomologyMk _ m) (Subtype.ext (by change intChainMap _ m c.1 = intChainMap _ m (intChainMap _ m c.1); rw [← intChainMap_comp]; rfl))
        have hRFG : (LinearMap.range (intTopHomologyMap (openIncl hWB) m)).FG := by
          rw [LinearMap.range_eq_map]; exact (Module.Finite.fg_top (R := ℤ) (M := IntTopHomology ↥W m)).map _
        rw [hcomp, LinearMap.range_comp]
        exact submodule_fg_of_le_fg hRFG fun _ ⟨w, _, hw⟩ => ⟨w, hw⟩
      have hB₁U : HasFinImg B₁ Set.univ (Set.subset_univ B₁) := fun m => by
        have := hB₁fin m; rw [LinearMap.range_eq_map]; exact (Module.Finite.fg_top (R := ℤ) (M := IntTopHomology ↥B₁ m)).map _
      refine ⟨interior C₁ ∪ interior C₂, isOpen_interior.union isOpen_interior, ?_,
        hGlue isOpen_interior isOpen_interior hB₁o hB₂o (interior_subset.trans hC₁B₁) (interior_subset.trans hC₂B₂)
          (Set.subset_univ B₁) (Set.subset_univ B₂) hIntFin hB₁U hB₂fin⟩
      intro y hy; simp only [Set.mem_iUnion, Finset.mem_insert] at hy
      rcases hy with ⟨x, rfl | hxs, hyx⟩
      · exact Or.inl (hK₁C₁ hyx)
      · exact Or.inr (hK₂C₂ (Set.mem_iUnion₂.mpr ⟨x, hxs, hyx⟩))
  choose N hNn hNe hNc using fun x : M => LocallyCompactSpace.local_compact_nhds x (chartAt (EuclideanSpace ℝ (Fin d)) x).source
    ((chartAt _ x).open_source.mem_nhds (mem_chart_source _ x))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun x : M => interior (N x)) (fun _ => isOpen_interior)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, mem_interior_iff_mem_nhds.mpr (hNn x)⟩)
  obtain ⟨V, _, hUV, hVfin⟩ := hMain t N fun x _ => ⟨hNc x, hNe x⟩
  have hVuniv : V = Set.univ := Set.eq_univ_of_forall fun x => hUV (Set.iUnion₂_mono (fun _ _ => interior_subset) (ht (Set.mem_univ x)))
  have hSurj : Function.Surjective (intTopHomologyMap (openIncl (Set.subset_univ V)) k) := by
    let φ : ↥(Set.univ : Set M) ≃ₜ ↥V :=
      { toFun := fun u => ⟨u.1, hVuniv ▸ u.2⟩, invFun := fun v => ⟨v.1, trivial⟩
        left_inv := fun _ => rfl, right_inv := fun _ => rfl
        continuous_toFun := continuous_subtype_val.subtype_mk _, continuous_invFun := continuous_subtype_val.subtype_mk _ }
    intro z; refine ⟨intTopHomologyMap ⟨φ, φ.continuous⟩ k z, Quotient.inductionOn' z fun c => congrArg (intHomologyMk _ k) (Subtype.ext ?_)⟩
    change intChainMap _ k (intChainMap _ k c.1) = c.1
    rw [← intChainMap_comp, show topSSetMap ⟨φ, φ.continuous⟩ ≫ topSSetMap (openIncl (Set.subset_univ V)) = 𝟙 _ from by
      ext m σ; apply ((TopCat.of ↥(Set.univ : Set M)).toSSetObjEquiv m).injective; ext _; rfl, intChainMap_id]
  have hTopFG : (⊤ : Submodule ℤ (IntTopHomology ↥(Set.univ : Set M) k)).FG := by
    rw [← LinearMap.range_eq_top.mpr hSurj]; exact hVfin k
  exact Module.Finite.of_fg_top (by
    rw [← LinearMap.range_eq_top.mpr (intTopHomologyEquivOfHomeomorph (Homeomorph.Set.univ M) k).surjective, LinearMap.range_eq_map]
    exact hTopFG.map (intTopHomologyEquivOfHomeomorph (Homeomorph.Set.univ M) k).toLinearMap)

end SymmetryPhysics.Topology.GeometricBordism.IntegralCohomology
