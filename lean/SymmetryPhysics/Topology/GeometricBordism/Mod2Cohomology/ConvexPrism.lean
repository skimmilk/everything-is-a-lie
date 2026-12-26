/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.DeRhamAndChernWeil.SimplexStokes

/-!
# Straight-Line Convex Prism Homotopy for Singular and Smooth Cohomology

Constructs the triangulated straight-line prism homotopy `(s, t) ↦ (1 - s) x₀ + s σ(t)` on any
nonempty convex open subset `U : Opens (EuclideanSpace ℝ (Fin N))`, uniformly for any subcomplex
`S : (topSSet U).Subcomplex` closed under constant and prism simplices (`IsPrismClosed`):

1. **Prism simplices:** `prismTime`, `prismSimplex`, `constSimp`, face boundary identities, and
   `IsPrismClosed` verified for both `⊤` (`isPrismClosed_top`) and `smoothSSet N U`
   (`isPrismClosed_smoothSSet`).
2. **Cohomology of convex open sets:** `realCohomology_succ_prism_subsingleton` (vanishing in
   degrees `≥ 1`) and `realCohomology_zero_prism` (`H^0(S; ℝ) ≃ₗ[ℝ] ℝ`).
-/

noncomputable section

open Set Function Filter Topology TopologicalSpace Manifold IsManifold
open CategoryTheory Limits Opposite Simplicial
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SingularSubdivision
open scoped BigOperators Classical ContDiff

namespace SymmetryPhysics.Topology.GeometricBordism

section ConvexPrism

variable {N : ℕ} {U : Opens (EuclideanSpace ℝ (Fin N))}

/-- Linear prism time `t ↦ ∑_{j > i} t_j` on `StdSimp (n + 1)`. -/
def prismTime {n : ℕ} (i : Fin (n + 1)) (t : StdSimp (n + 1)) : ℝ :=
  ∑ j : Fin (n + 2), if i.1 < j.1 then t j else 0

lemma prismTime_nonneg {n : ℕ} (i : Fin (n + 1)) (t : StdSimp (n + 1)) : 0 ≤ prismTime i t :=
  Finset.sum_nonneg fun j _ ↦ by split_ifs; exacts [t.2.1 j, le_rfl]

lemma prismTime_le_one {n : ℕ} (i : Fin (n + 1)) (t : StdSimp (n + 1)) : prismTime i t ≤ 1 :=
  (Finset.sum_le_sum fun j _ ↦ by split_ifs; exacts [le_rfl, t.2.1 j]).trans_eq t.2.2

private lemma continuous_prismTime {n : ℕ} (i : Fin (n + 1)) : Continuous (prismTime (n := n) i) :=
  continuous_finsetSum _ fun j _ ↦ by
    by_cases h : i.1 < j.1
    · simp only [if_pos h]; exact (continuous_apply j).comp continuous_subtype_val
    · simp only [if_neg h]; exact continuous_const

private lemma continuous_stdSimplex_map {m n : ℕ} (φ : Fin (m + 1) → Fin (n + 1)) :
    Continuous (stdSimplex.map (S := ℝ) φ) :=
  Continuous.subtype_mk (continuous_pi fun b ↦ by
    simp only [FunOnFinite.linearMap_apply_apply]
    exact continuous_finsetSum _ fun j _ ↦ (continuous_apply j).comp continuous_subtype_val) _

/-- The `i`-th straight-line prism `(n + 1)`-simplex joining `x₀` to `σ` in a convex open set `U`. -/
def prismSimplex (hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin N)))) (x₀ : U)
    {n : ℕ} (σ : (topSSet U) _⦋n⦌) (i : Fin (n + 1)) : (topSSet U) _⦋n + 1⦌ :=
  ((TopCat.of U).toSSetObjEquiv (op ⦋n + 1⦌)).symm
    ⟨fun t ↦ ⟨(1 - prismTime i t) • x₀.1 + (prismTime i t) • (((TopCat.of U).toSSetObjEquiv (op ⦋n⦌) σ)
          (stdSimplex.map (SimplexCategory.σ i).toOrderHom t)).1,
        hU x₀.2 (((TopCat.of U).toSSetObjEquiv (op ⦋n⦌) σ) _).2 (sub_nonneg.mpr (prismTime_le_one i t))
          (prismTime_nonneg i t) (sub_add_cancel _ _)⟩,
      Continuous.subtype_mk (((continuous_const.sub (continuous_prismTime i)).smul continuous_const).add
        ((continuous_prismTime i).smul (continuous_subtype_val.comp
          ((((TopCat.of U).toSSetObjEquiv (op ⦋n⦌) σ).continuous).comp (continuous_stdSimplex_map _))))) _⟩

/-- Constant `n`-simplex at `x₀ : U`. -/
def constSimp (x₀ : U) (n : ℕ) : (topSSet U) _⦋n⦌ :=
  ((TopCat.of U).toSSetObjEquiv (op ⦋n⦌)).symm ⟨fun _ ↦ x₀, continuous_const⟩

private lemma prismTime_map_δ {n : ℕ} (i : Fin (n + 1)) (a : Fin (n + 2)) (s : StdSimp n) :
    prismTime i (stdSimplex.map (SimplexCategory.δ a).toOrderHom s) =
      ∑ x : Fin (n + 1), if i.1 < (a.succAbove x).1 then s x else 0 := by
  simp only [prismTime, stdSimplex.map_coe, FunOnFinite.linearMap_apply_apply]
  have hrew : ∀ j : Fin (n + 2),
      (if i.1 < j.1 then ∑ x ∈ Finset.univ.filter (fun x ↦ (SimplexCategory.δ a).toOrderHom x = j), s x else 0) =
        ∑ x : Fin (n + 1), if i.1 < j.1 ∧ a.succAbove x = j then s x else 0 := fun j ↦ by
    rw [Finset.sum_filter]; split_ifs with hj
    · exact Finset.sum_congr rfl fun x _ ↦ by simp [hj]; rfl
    · simp [hj]
  simp_rw [hrew]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.sum_eq_single (a.succAbove x) (fun j _ hj ↦ by rw [if_neg]; rintro ⟨_, h2⟩; exact hj h2.symm) (by simp)]
  simp

private lemma prismTime_δ_lt {m : ℕ} {b : Fin (m + 2)} {j : Fin (m + 1)} (hbj : b.1 ≤ j.1) (s : StdSimp (m + 1)) :
    prismTime j.succ (stdSimplex.map (SimplexCategory.δ b.castSucc).toOrderHom s) = prismTime j s := by
  rw [prismTime_map_δ]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hiff : j.1 + 1 < (b.castSucc.succAbove x).1 ↔ j.1 < x.1 := by
    simp only [Fin.succAbove]; split_ifs with hlt
    · change x.1 < b.1 at hlt; simp; omega
    · change ¬ x.1 < b.1 at hlt; simp
  simp only [Fin.val_succ, hiff]

private lemma prismTime_δ_gt {m : ℕ} {b : Fin (m + 2)} {j : Fin (m + 1)} (hjb : j.1 < b.1) (s : StdSimp (m + 1)) :
    prismTime j.castSucc (stdSimplex.map (SimplexCategory.δ b.succ).toOrderHom s) = prismTime j s := by
  rw [prismTime_map_δ]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  have hiff : j.1 < (b.succ.succAbove x).1 ↔ j.1 < x.1 := by
    simp only [Fin.succAbove]; split_ifs with hlt
    · change x.1 < b.1 + 1 at hlt; simp
    · change ¬ x.1 < b.1 + 1 at hlt; simp; omega
  simp only [Fin.val_castSucc, hiff]

private lemma prismTime_δ_diag {n : ℕ} (i : Fin (n + 1)) (s : StdSimp n) :
    (prismTime i (stdSimplex.map (SimplexCategory.δ i.castSucc).toOrderHom s) =
      ∑ x : Fin (n + 1), if i.1 ≤ x.1 then s x else 0) ∧
    (prismTime i (stdSimplex.map (SimplexCategory.δ i.succ).toOrderHom s) =
      ∑ x : Fin (n + 1), if i.1 < x.1 then s x else 0) := by
  refine ⟨(prismTime_map_δ i i.castSucc s).trans (Finset.sum_congr rfl fun x _ ↦ ?_),
    (prismTime_map_δ i i.succ s).trans (Finset.sum_congr rfl fun x _ ↦ ?_)⟩
  · have hiff : i.1 < (i.castSucc.succAbove x).1 ↔ i.1 ≤ x.1 := by
      simp only [Fin.succAbove]; split_ifs with hlt
      · change x.1 < i.1 at hlt; simp; omega
      · change ¬ x.1 < i.1 at hlt; simp
    simp [hiff]
  · have hiff : i.1 < (i.succ.succAbove x).1 ↔ i.1 < x.1 := by
      simp only [Fin.succAbove]; split_ifs with hlt
      · change x.1 < i.1 + 1 at hlt; simp
      · change ¬ x.1 < i.1 + 1 at hlt; simp; omega
    simp [hiff]

private lemma topSSet_δ_apply {X : Type} [TopologicalSpace X] {n : ℕ} (a : Fin (n + 2))
    (σ : (topSSet X) _⦋n + 1⦌) (s : StdSimp n) :
    ((TopCat.of X).toSSetObjEquiv (op ⦋n⦌) ((topSSet X).δ a σ)) s =
      ((TopCat.of X).toSSetObjEquiv (op ⦋n + 1⦌) σ) (stdSimplex.map (SimplexCategory.δ a).toOrderHom s) := rfl

private lemma prismSimplex_δ_zero (hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin N)))) (x₀ : U)
    {n : ℕ} (σ : (topSSet U) _⦋n⦌) : (topSSet U).δ 0 (prismSimplex hU x₀ σ 0) = σ := by
  apply ((TopCat.of U).toSSetObjEquiv (op ⦋n⦌)).injective; refine ContinuousMap.ext fun s ↦ Subtype.ext ?_
  rw [topSSet_δ_apply]
  have ht : prismTime (0 : Fin (n + 1)) (stdSimplex.map (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom s) = 1 := by
    rw [show (0 : Fin (n + 2)) = (0 : Fin (n + 1)).castSucc from rfl, (prismTime_δ_diag (0 : Fin (n + 1)) s).1]; simp
  have hproj : stdSimplex.map (SimplexCategory.σ (0 : Fin (n + 1))).toOrderHom
      (stdSimplex.map (SimplexCategory.δ (0 : Fin (n + 2))).toOrderHom s) = s := by
    rw [stdSimplex.map_comp_apply]; convert stdSimplex.map_id_apply s; ext x
    exact congrArg Fin.val (congrFun (congrArg (fun f : ⦋n⦌ ⟶ ⦋n⦌ ↦ (f.toOrderHom : Fin (n + 1) → Fin (n + 1)))
      (SimplexCategory.δ_comp_σ_self (i := (0 : Fin (n + 1))))) x)
  change (1 - prismTime 0 (stdSimplex.map (SimplexCategory.δ 0).toOrderHom s)) • x₀.1 +
    (prismTime 0 (stdSimplex.map (SimplexCategory.δ 0).toOrderHom s)) •
      (((TopCat.of U).toSSetObjEquiv (op ⦋n⦌) σ) (stdSimplex.map (SimplexCategory.σ 0).toOrderHom
        (stdSimplex.map (SimplexCategory.δ 0).toOrderHom s))).1 = _
  rw [ht, hproj]; simp

private lemma prismSimplex_δ_last (hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin N)))) (x₀ : U)
    {n : ℕ} (σ : (topSSet U) _⦋n⦌) :
    (topSSet U).δ (Fin.last (n + 1)) (prismSimplex hU x₀ σ (Fin.last n)) = constSimp x₀ n := by
  apply ((TopCat.of U).toSSetObjEquiv (op ⦋n⦌)).injective; refine ContinuousMap.ext fun s ↦ Subtype.ext ?_
  rw [topSSet_δ_apply]
  have ht : prismTime (Fin.last n) (stdSimplex.map (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom s) = 0 := by
    rw [show Fin.last (n + 1) = (Fin.last n).succ from rfl, (prismTime_δ_diag (Fin.last n) s).2]
    exact Finset.sum_eq_zero fun x _ ↦ if_neg (by simp; omega)
  change (1 - prismTime (Fin.last n) (stdSimplex.map (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom s)) • x₀.1 +
    (prismTime (Fin.last n) (stdSimplex.map (SimplexCategory.δ (Fin.last (n + 1))).toOrderHom s)) • _ = x₀.1
  rw [ht]; simp

private lemma prismSimplex_δ_diag_eq (hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin N)))) (x₀ : U)
    {m : ℕ} (σ : (topSSet U) _⦋m + 1⦌) (j : Fin (m + 1)) :
    (topSSet U).δ j.castSucc.succ (prismSimplex hU x₀ σ j.castSucc) =
      (topSSet U).δ j.succ.castSucc (prismSimplex hU x₀ σ j.succ) := by
  apply ((TopCat.of U).toSSetObjEquiv (op ⦋m + 1⦌)).injective; refine ContinuousMap.ext fun s ↦ Subtype.ext ?_
  rw [topSSet_δ_apply, topSSet_δ_apply]
  have ht : prismTime j.castSucc (stdSimplex.map (SimplexCategory.δ j.castSucc.succ).toOrderHom s) =
      prismTime j.succ (stdSimplex.map (SimplexCategory.δ j.succ.castSucc).toOrderHom s) := by
    rw [(prismTime_δ_diag j.castSucc s).2, (prismTime_δ_diag j.succ s).1]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    split_ifs <;> try rfl
    all_goals (simp only [Fin.val_castSucc, Fin.val_succ] at *; omega)
  have hp1 : stdSimplex.map (SimplexCategory.σ j.castSucc).toOrderHom
      (stdSimplex.map (SimplexCategory.δ j.castSucc.succ).toOrderHom s) = s := by
    rw [stdSimplex.map_comp_apply]; convert stdSimplex.map_id_apply s; ext x
    exact congrArg Fin.val (congrFun (congrArg (fun f : ⦋m + 1⦌ ⟶ ⦋m + 1⦌ ↦ (f.toOrderHom : _ → _))
      (SimplexCategory.δ_comp_σ_succ (i := j.castSucc))) x)
  have hp2 : stdSimplex.map (SimplexCategory.σ j.succ).toOrderHom
      (stdSimplex.map (SimplexCategory.δ j.succ.castSucc).toOrderHom s) = s := by
    rw [stdSimplex.map_comp_apply]; convert stdSimplex.map_id_apply s; ext x
    exact congrArg Fin.val (congrFun (congrArg (fun f : ⦋m + 1⦌ ⟶ ⦋m + 1⦌ ↦ (f.toOrderHom : _ → _))
      (SimplexCategory.δ_comp_σ_self (i := j.succ))) x)
  change (1 - prismTime j.castSucc (stdSimplex.map (SimplexCategory.δ j.castSucc.succ).toOrderHom s)) • x₀.1 +
      (prismTime j.castSucc (stdSimplex.map (SimplexCategory.δ j.castSucc.succ).toOrderHom s)) •
        (((TopCat.of U).toSSetObjEquiv _ σ) (stdSimplex.map (SimplexCategory.σ j.castSucc).toOrderHom
          (stdSimplex.map (SimplexCategory.δ j.castSucc.succ).toOrderHom s))).1 =
    (1 - prismTime j.succ (stdSimplex.map (SimplexCategory.δ j.succ.castSucc).toOrderHom s)) • x₀.1 +
      (prismTime j.succ (stdSimplex.map (SimplexCategory.δ j.succ.castSucc).toOrderHom s)) •
        (((TopCat.of U).toSSetObjEquiv _ σ) (stdSimplex.map (SimplexCategory.σ j.succ).toOrderHom
          (stdSimplex.map (SimplexCategory.δ j.succ.castSucc).toOrderHom s))).1
  rw [ht, hp1, hp2]

private lemma prismSimplex_δ_lt (hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin N)))) (x₀ : U)
    {m : ℕ} (σ : (topSSet U) _⦋m + 1⦌) (b : Fin (m + 2)) (j : Fin (m + 1)) (hbj : b.1 ≤ j.1) :
    (topSSet U).δ b.castSucc (prismSimplex hU x₀ σ j.succ) = prismSimplex hU x₀ ((topSSet U).δ b σ) j := by
  apply ((TopCat.of U).toSSetObjEquiv (op ⦋m + 1⦌)).injective; refine ContinuousMap.ext fun s ↦ Subtype.ext ?_
  rw [topSSet_δ_apply]
  have hp : stdSimplex.map (SimplexCategory.σ j.succ).toOrderHom (stdSimplex.map (SimplexCategory.δ b.castSucc).toOrderHom s) =
      stdSimplex.map (SimplexCategory.δ b).toOrderHom (stdSimplex.map (SimplexCategory.σ j).toOrderHom s) := by
    rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]; congr 1; ext x
    exact congrArg Fin.val (congrFun (congrArg (fun f : ⦋m + 1⦌ ⟶ ⦋m + 1⦌ ↦ (f.toOrderHom : _ → _))
      (SimplexCategory.δ_comp_σ_of_le (i := b) (j := j) hbj)) x)
  change (1 - prismTime j.succ (stdSimplex.map (SimplexCategory.δ b.castSucc).toOrderHom s)) • x₀.1 +
      (prismTime j.succ (stdSimplex.map (SimplexCategory.δ b.castSucc).toOrderHom s)) •
        (((TopCat.of U).toSSetObjEquiv _ σ) (stdSimplex.map (SimplexCategory.σ j.succ).toOrderHom
          (stdSimplex.map (SimplexCategory.δ b.castSucc).toOrderHom s))).1 =
    (1 - prismTime j s) • x₀.1 + (prismTime j s) •
      (((TopCat.of U).toSSetObjEquiv _ σ) (stdSimplex.map (SimplexCategory.δ b).toOrderHom
        (stdSimplex.map (SimplexCategory.σ j).toOrderHom s))).1
  rw [prismTime_δ_lt hbj s, hp]

private lemma prismSimplex_δ_gt (hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin N)))) (x₀ : U)
    {m : ℕ} (σ : (topSSet U) _⦋m + 1⦌) (b : Fin (m + 2)) (j : Fin (m + 1)) (hjb : j.1 < b.1) :
    (topSSet U).δ b.succ (prismSimplex hU x₀ σ j.castSucc) = prismSimplex hU x₀ ((topSSet U).δ b σ) j := by
  apply ((TopCat.of U).toSSetObjEquiv (op ⦋m + 1⦌)).injective; refine ContinuousMap.ext fun s ↦ Subtype.ext ?_
  rw [topSSet_δ_apply]
  have hp : stdSimplex.map (SimplexCategory.σ j.castSucc).toOrderHom (stdSimplex.map (SimplexCategory.δ b.succ).toOrderHom s) =
      stdSimplex.map (SimplexCategory.δ b).toOrderHom (stdSimplex.map (SimplexCategory.σ j).toOrderHom s) := by
    rw [stdSimplex.map_comp_apply, stdSimplex.map_comp_apply]; congr 1; ext x
    exact congrArg Fin.val (congrFun (congrArg (fun f : ⦋m + 1⦌ ⟶ ⦋m + 1⦌ ↦ (f.toOrderHom : _ → _))
      (SimplexCategory.δ_comp_σ_of_gt (i := b) (j := j) hjb)) x)
  change (1 - prismTime j.castSucc (stdSimplex.map (SimplexCategory.δ b.succ).toOrderHom s)) • x₀.1 +
      (prismTime j.castSucc (stdSimplex.map (SimplexCategory.δ b.succ).toOrderHom s)) •
        (((TopCat.of U).toSSetObjEquiv _ σ) (stdSimplex.map (SimplexCategory.σ j.castSucc).toOrderHom
          (stdSimplex.map (SimplexCategory.δ b.succ).toOrderHom s))).1 =
    (1 - prismTime j s) • x₀.1 + (prismTime j s) •
      (((TopCat.of U).toSSetObjEquiv _ σ) (stdSimplex.map (SimplexCategory.δ b).toOrderHom
        (stdSimplex.map (SimplexCategory.σ j).toOrderHom s))).1
  rw [prismTime_δ_gt hjb s, hp]

/-- Closure of a subcomplex `S ⊆ topSSet U` under `constSimp x₀` and `prismSimplex hU x₀`. -/
def IsPrismClosed (hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin N)))) (x₀ : U) (S : (topSSet U).Subcomplex) : Prop :=
  (∀ n, constSimp x₀ n ∈ S.obj (op ⦋n⦌)) ∧
  ∀ {n : ℕ} (σ : (topSSet U) _⦋n⦌), σ ∈ S.obj (op ⦋n⦌) → ∀ i : Fin (n + 1), prismSimplex hU x₀ σ i ∈ S.obj (op ⦋n + 1⦌)

lemma isPrismClosed_top (hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin N)))) (x₀ : U) :
    IsPrismClosed hU x₀ (⊤ : (topSSet U).Subcomplex) := ⟨fun _ ↦ trivial, fun _ _ _ ↦ trivial⟩

lemma isPrismClosed_smoothSSet (hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin N)))) (x₀ : U) :
    IsPrismClosed hU x₀ (smoothSSet N U) := by
  refine ⟨fun n ↦ ⟨Set.univ, fun _ ↦ x₀, isOpen_univ, Set.subset_univ _, contMDiffOn_const, fun _ _ ↦ rfl⟩, ?_⟩
  intro n σ ⟨V, g, hV, hsub, hg, heq⟩ i
  let π : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin n) := mapEuclid (SimplexCategory.σ i).toOrderHom
  let τ : EuclideanSpace ℝ (Fin (n + 1)) → ℝ := fun x ↦ ∑ j : Fin (n + 2), if i.1 < j.1 then baryWeight x j else 0
  let G : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin N) := fun x ↦ (1 - τ x) • x₀.1 + (τ x) • (g (π x)).1
  have hπ_cd : ContDiff ℝ ∞ π := contDiff_mapEuclid _
  have hτ_cd : ContDiff ℝ ∞ τ := ContDiff.sum fun j _ ↦ by
    by_cases h : i.1 < j.1
    · simp only [if_pos h]; exact contDiff_baryWeight j
    · simp only [if_neg h]; exact contDiff_const
  have hgV : ContDiffOn ℝ ∞ (fun x ↦ (g (π x)).1) (π ⁻¹' V) :=
    ((contMDiff_subtype_val.comp_contMDiffOn hg).comp hπ_cd.contMDiff.contMDiffOn fun _ hx ↦ hx).contDiffOn
  have hG_cd : ContDiffOn ℝ ∞ G (π ⁻¹' V) :=
    ((contDiff_const.sub hτ_cd).contDiffOn.smul contDiffOn_const).add (hτ_cd.contDiffOn.smul hgV)
  let W : Set (EuclideanSpace ℝ (Fin (n + 1))) := (π ⁻¹' V) ∩ G ⁻¹' (U : Set _)
  have hW_open : IsOpen W := by
    have hV' : IsOpen (π ⁻¹' V) := hV.preimage hπ_cd.continuous
    rw [isOpen_iff_mem_nhds]; intro x ⟨hx1, hx2⟩
    have hnh := hG_cd.continuousOn x hx1 (U.isOpen.mem_nhds hx2)
    rw [nhdsWithin_eq_nhds.mpr (hV'.mem_nhds hx1)] at hnh; exact Filter.inter_mem (hV'.mem_nhds hx1) hnh
  have hW_sub : euclidSimplex (n + 1) ⊆ W := fun x hx ↦ by
    have hπx : π x ∈ euclidSimplex n := mapEuclid_mem _ hx
    have hτx : τ x = prismTime i (euclidToStdSimp (n + 1) ⟨x, hx⟩) := rfl
    refine ⟨hsub hπx, ?_⟩
    rw [Set.mem_preimage, show G x = (1 - τ x) • x₀.1 + (τ x) • (g (π x)).1 from rfl, hτx]
    exact hU x₀.2 (g (π x)).2 (sub_nonneg.mpr (prismTime_le_one i _)) (prismTime_nonneg i _) (sub_add_cancel _ _)
  let g' : EuclideanSpace ℝ (Fin (n + 1)) → U := fun x ↦ if h : G x ∈ U then ⟨G x, h⟩ else x₀
  refine ⟨W, g', hW_open, hW_sub, fun x hx ↦ ?_, fun x hx ↦ Subtype.ext ?_⟩
  · rw [← ContMDiffWithinAt.subtypeVal_comp_iff]
    refine ((hG_cd x hx.1).contMDiffWithinAt.mono Set.inter_subset_left).congr (fun y hy ↦ ?_) ?_
    · change (g' y).1 = G y; simp only [g', dif_pos (show G y ∈ U from hy.2)]
    · change (g' x).1 = G x; simp only [g', dif_pos (show G x ∈ U from hx.2)]
  · simp only [g', dif_pos (show G x ∈ U from (hW_sub hx).2)]
    change (1 - τ x) • x₀.1 + (τ x) • (g (π x)).1 = _
    rw [heq (π x) (mapEuclid_mem _ hx), euclidToStdSimp_mapEuclid]; rfl

private def prismLift {hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin N)))} {x₀ : U}
    {S : (topSSet U).Subcomplex} (hS : IsPrismClosed hU x₀ S) {n : ℕ}
    (σ : (S : SSet.{0}) _⦋n⦌) (i : Fin (n + 1)) : (S : SSet.{0}) _⦋n + 1⦌ :=
  ⟨prismSimplex hU x₀ σ.1 i, hS.2 σ.1 σ.2 i⟩

/-- Prism homotopy operator `P : C^{n+1}(S; ℝ) → C^n(S; ℝ)` for a prism-closed subcomplex `S`. -/
private def prismOp {hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin N)))} {x₀ : U} {S : (topSSet U).Subcomplex}
    (hS : IsPrismClosed hU x₀ S) (n : ℕ) (α : RealCochain (S : SSet.{0}) (n + 1)) : RealCochain (S : SSet.{0}) n :=
  fun σ ↦ ∑ i : Fin (n + 1), (-1 : ℝ) ^ (i : ℕ) * α (prismLift hS σ i)

private lemma prismOp_formula_zero {hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin N)))} {x₀ : U}
    {S : (topSSet U).Subcomplex} (hS : IsPrismClosed hU x₀ S) (α : RealCochain (S : SSet.{0}) 0)
    (σ : (S : SSet.{0}) _⦋0⦌) :
    prismOp hS 0 (realCoboundary (S : SSet.{0}) 0 α) σ = α σ - α ⟨constSimp x₀ 0, hS.1 0⟩ := by
  dsimp only [prismOp]; rw [Fin.sum_univ_one, Fin.val_zero, pow_zero, one_mul, realCoboundary_apply, Fin.sum_univ_two]
  have h0 : (S : SSet.{0}).δ 0 (prismLift hS σ 0) = σ := Subtype.ext (prismSimplex_δ_zero hU x₀ σ.1)
  have h1 : (S : SSet.{0}).δ 1 (prismLift hS σ 0) = ⟨constSimp x₀ 0, hS.1 0⟩ :=
    Subtype.ext (prismSimplex_δ_last hU x₀ σ.1)
  rw [h0, h1]; simp; ring

private lemma prismOp_formula_succ {hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin N)))} {x₀ : U}
    {S : (topSSet U).Subcomplex} (hS : IsPrismClosed hU x₀ S) (m : ℕ)
    (α : RealCochain (S : SSet.{0}) (m + 1)) (σ : (S : SSet.{0}) _⦋m + 1⦌) :
    realCoboundary (S : SSet.{0}) m (prismOp hS m α) σ + prismOp hS (m + 1) (realCoboundary (S : SSet.{0}) (m + 1) α) σ =
      α σ - α ⟨constSimp x₀ (m + 1), hS.1 (m + 1)⟩ := by
  let f : Fin (m + 2) → Fin (m + 3) → ℝ := fun i a ↦
    (-1 : ℝ) ^ (i : ℕ) * ((-1 : ℝ) ^ (a : ℕ) * α ((S : SSet.{0}).δ a (prismLift hS σ i)))
  have hPδ : prismOp hS (m + 1) (realCoboundary (S : SSet.{0}) (m + 1) α) σ = ∑ i : Fin (m + 2), ∑ a : Fin (m + 3), f i a := by
    dsimp only [prismOp, f]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [realCoboundary_apply, Finset.mul_sum]
  have hdiag : ∀ i : Fin (m + 2), ∑ a : Fin (m + 3), f i a =
      f i i.castSucc + f i i.succ +
      (∑ b : Fin (m + 2), if b.1 < i.1 then f i b.castSucc else 0) +
      (∑ b : Fin (m + 2), if i.1 < b.1 then f i b.succ else 0) := fun i ↦ by
    have hsplit : ∑ a : Fin (m + 3), f i a =
        (∑ a : Fin (m + 3), if a = i.castSucc ∨ a = i.succ then f i a else 0) +
        (∑ a : Fin (m + 3), if a.1 < i.1 then f i a else 0) +
        (∑ a : Fin (m + 3), if i.1 + 1 < a.1 then f i a else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rcases lt_trichotomy a.1 i.1 with hlt | heq | hgt
      · have h1 : ¬ (a = i.castSucc ∨ a = i.succ) := by
          rintro (rfl | rfl) <;> (simp only [Fin.val_castSucc, Fin.val_succ] at hlt; omega)
        rw [if_neg h1, if_pos hlt, if_neg (by omega)]; ring
      · rw [if_pos (Or.inl (Fin.ext heq)), if_neg (by omega), if_neg (by omega)]; ring
      · by_cases heq1 : a.1 = i.1 + 1
        · rw [if_pos (Or.inr (Fin.ext heq1)), if_neg (by omega), if_neg (by omega)]; ring
        · have h1 : ¬ (a = i.castSucc ∨ a = i.succ) := by
            rintro (rfl | rfl)
            · simp at hgt
            · simp at heq1
          rw [if_neg h1, if_neg (by omega), if_pos (by omega)]; ring
    rw [hsplit]; congr 1
    · congr 1
      · rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
        have hfilt : Finset.univ.filter (fun a : Fin (m + 3) ↦ a = i.castSucc ∨ a = i.succ) = {i.castSucc, i.succ} := by ext a; simp
        rw [hfilt, Finset.sum_pair (fun h ↦ by have := congrArg Fin.val h; simp at this)]
      · rw [Fin.sum_univ_castSucc]; simp only [Fin.val_last, show ¬ m + 2 < i.1 by omega, ite_false, add_zero]; rfl
    · rw [Fin.sum_univ_succ]; simp only [Fin.val_zero, show ¬ i.1 + 1 < 0 by omega, ite_false, zero_add]
      exact Finset.sum_congr rfl fun b _ ↦ by simp
  have hdiag_sum : ∑ i : Fin (m + 2), (f i i.castSucc + f i i.succ) = α σ - α ⟨constSimp x₀ (m + 1), hS.1 (m + 1)⟩ := by
    rw [Finset.sum_add_distrib, Fin.sum_univ_succ (f := fun i ↦ f i i.castSucc), Fin.sum_univ_castSucc (f := fun i ↦ f i i.succ)]
    have htel : ∑ j : Fin (m + 1), f j.succ j.succ.castSucc + ∑ j : Fin (m + 1), f j.castSucc j.castSucc.succ = 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_eq_zero fun j _ ↦ ?_
      have heq : (S : SSet.{0}).δ j.castSucc.succ (prismLift hS σ j.castSucc) =
          (S : SSet.{0}).δ j.succ.castSucc (prismLift hS σ j.succ) :=
        Subtype.ext (prismSimplex_δ_diag_eq hU x₀ σ.1 j)
      simp only [f, heq, Fin.val_succ, Fin.val_castSucc, pow_succ]; ring
    have hf0 : f 0 (0 : Fin (m + 2)).castSucc = α σ := by
      have h0 : (S : SSet.{0}).δ (0 : Fin (m + 3)) (prismLift hS σ 0) = σ :=
        Subtype.ext (prismSimplex_δ_zero hU x₀ σ.1)
      simp [f, h0]
    have hfl : f (Fin.last (m + 1)) (Fin.last (m + 1)).succ = -α ⟨constSimp x₀ (m + 1), hS.1 (m + 1)⟩ := by
      have hl : (S : SSet.{0}).δ (Fin.last (m + 1)).succ (prismLift hS σ (Fin.last (m + 1))) =
          ⟨constSimp x₀ (m + 1), hS.1 (m + 1)⟩ := Subtype.ext (prismSimplex_δ_last hU x₀ σ.1)
      have hsq : (-1 : ℝ) ^ (Fin.last (m + 1) : ℕ) * (-1 : ℝ) ^ (Fin.last (m + 1) : ℕ) = 1 := by
        rw [← pow_add, ← two_mul, pow_mul]; norm_num
      simp only [f, hl, Fin.val_succ, pow_succ, ← mul_assoc]; rw [hsq]; ring
    linarith
  have hoff_sum : (∑ i : Fin (m + 2), ∑ b : Fin (m + 2), if b.1 < i.1 then f i b.castSucc else 0) +
      (∑ i : Fin (m + 2), ∑ b : Fin (m + 2), if i.1 < b.1 then f i b.succ else 0) =
      -realCoboundary (S : SSet.{0}) m (prismOp hS m α) σ := by
    rw [Fin.sum_univ_succ (f := fun i ↦ ∑ b : Fin (m + 2), if b.1 < i.1 then f i b.castSucc else 0),
      Fin.sum_univ_castSucc (f := fun i ↦ ∑ b : Fin (m + 2), if i.1 < b.1 then f i b.succ else 0)]
    have hz1 : ∑ b : Fin (m + 2), (if b.1 < (0 : Fin (m + 2)).1 then f 0 b.castSucc else 0) = 0 := by simp
    have hz2 : ∑ b : Fin (m + 2), (if (Fin.last (m + 1)).1 < b.1 then f (Fin.last (m + 1)) b.succ else 0) = 0 :=
      Finset.sum_eq_zero fun b _ ↦ if_neg (by simp; omega)
    rw [hz1, hz2, zero_add, add_zero, ← Finset.sum_add_distrib]
    simp_rw [← Finset.sum_add_distrib]; rw [Finset.sum_comm]
    simp only [realCoboundary_apply, prismOp, Finset.mul_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hbj : b.1 ≤ j.1
    · rw [if_pos (show b.1 < j.succ.1 by simp; omega), if_neg (show ¬ j.castSucc.1 < b.1 by simp; omega), add_zero]
      have hlt : (S : SSet.{0}).δ b.castSucc (prismLift hS σ j.succ) = prismLift hS ((S : SSet.{0}).δ b σ) j :=
        Subtype.ext (prismSimplex_δ_lt hU x₀ σ.1 b j hbj)
      simp only [f, hlt, Fin.val_succ, Fin.val_castSucc, pow_succ]; ring
    · rw [if_neg (show ¬ b.1 < j.succ.1 by simp; omega), if_pos (show j.castSucc.1 < b.1 by simp; omega), zero_add]
      have hgt : (S : SSet.{0}).δ b.succ (prismLift hS σ j.castSucc) = prismLift hS ((S : SSet.{0}).δ b σ) j :=
        Subtype.ext (prismSimplex_δ_gt hU x₀ σ.1 b j (by omega))
      simp only [f, hgt, Fin.val_succ, Fin.val_castSucc, pow_succ]; ring
  rw [Finset.sum_add_distrib] at hdiag_sum
  rw [hPδ]; simp_rw [hdiag, Finset.sum_add_distrib]; linarith

/-- Higher cohomology of any prism-closed subcomplex on a nonempty convex open set vanishes. -/
theorem realCohomology_succ_prism_subsingleton {hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin N)))} (x₀ : U)
    {S : (topSSet U).Subcomplex} (hS : IsPrismClosed hU x₀ S) (k : ℕ) :
    Subsingleton (RealCohomology (S : SSet.{0}) (k + 1)) := by
  let toPt : (S : SSet.{0}) ⟶ topSSet PUnit :=
    { app := fun m ↦ TypeCat.ofHom fun _ ↦ ((TopCat.of PUnit).toSSetObjEquiv m).symm ⟨fun _ ↦ PUnit.unit, continuous_const⟩
      naturality := fun _ _ _ ↦ by ext _; exact ((TopCat.of PUnit).toSSetObjEquiv _).injective (by ext t) }
  let fromPt : topSSet PUnit ⟶ (S : SSet.{0}) :=
    { app := fun m ↦ TypeCat.ofHom fun _ ↦ ⟨constSimp x₀ m.unop.len, hS.1 m.unop.len⟩
      naturality := fun _ _ _ ↦ by
        ext _; exact Subtype.ext (((TopCat.of U).toSSetObjEquiv _).injective (by ext t; rfl)) }
  refine Subsingleton.intro fun a b ↦ ?_
  suffices h0 : ∀ x : RealCohomology (S : SSet.{0}) (k + 1), x = 0 by rw [h0 a, h0 b]
  intro x; refine Quotient.inductionOn' x fun α ↦ ?_
  have hpt0 : realCohomologyMap (toPt ≫ fromPt) (k + 1) (Submodule.Quotient.mk α) = 0 := by
    rw [realCohomologyMap_comp, LinearMap.comp_apply]
    have := realSingularCohomology_punit_succ_subsingleton k
    rw [Subsingleton.elim (realCohomologyMap fromPt (k + 1) (Submodule.Quotient.mk α)) 0, map_zero]
  have hsub : (Submodule.Quotient.mk α : RealCohomology (S : SSet.{0}) (k + 1)) -
      realCohomologyMap (toPt ≫ fromPt) (k + 1) (Submodule.Quotient.mk α) = 0 := by
    change (Submodule.Quotient.mk _ : RealCohomology (S : SSet.{0}) (k + 1)) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    refine ⟨prismOp hS k α.1, Subtype.ext (funext fun σ ↦ ?_)⟩
    have hform := prismOp_formula_succ hS k α.1 σ
    rw [show realCoboundary (S : SSet.{0}) (k + 1) α.1 = 0 from α.2,
      show prismOp hS (k + 1) 0 σ = 0 from by dsimp only [prismOp]; exact Finset.sum_eq_zero fun _ _ ↦ by simp,
      add_zero] at hform
    exact hform
  rw [hpt0, sub_zero] at hsub; exact hsub

/-- Degree-0 cohomology of a prism-closed subcomplex on a nonempty convex open set is `≃ₗ[ℝ] ℝ`. -/
def realCohomology_zero_prism {hU : Convex ℝ (U : Set (EuclideanSpace ℝ (Fin N)))} (x₀ : U)
    {S : (topSSet U).Subcomplex} (hS : IsPrismClosed hU x₀ S) :
    RealCohomology (S : SSet.{0}) 0 ≃ₗ[ℝ] ℝ :=
  LinearEquiv.ofBijective
    (Submodule.liftQ (realCoboundaries (S : SSet.{0}) 0)
      { toFun := fun α ↦ α.1 ⟨constSimp x₀ 0, hS.1 0⟩
        map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
      (by intro z hz; rw [realCoboundaries, Submodule.mem_bot] at hz; subst hz; simp))
    ⟨by rw [injective_iff_map_eq_zero]; intro a ha; refine Quotient.inductionOn' a (fun α hα ↦ ?_) ha
        change (Submodule.Quotient.mk α : RealCohomology (S : SSet.{0}) 0) = 0
        rw [Submodule.Quotient.mk_eq_zero, realCoboundaries, Submodule.mem_bot]
        refine Subtype.ext (funext fun σ ↦ ?_)
        have hform := prismOp_formula_zero hS α.1 σ
        rw [show realCoboundary (S : SSet.{0}) 0 α.1 = 0 from α.2,
          show prismOp hS 0 0 σ = 0 from by dsimp only [prismOp]; exact Finset.sum_eq_zero fun _ _ ↦ by simp] at hform
        change α.1 ⟨constSimp x₀ 0, hS.1 0⟩ = 0 at hα; change α.1 σ = 0; linarith,
     fun r ↦ ⟨realCohomologyMk (S : SSet.{0}) (fun _ ↦ r) (by
       funext σ; simp [realCoboundary_apply, Fin.sum_univ_two]), rfl⟩⟩

/-- Non-vacuous sanity check: `H^1_{sm}(ℝ¹; ℝ) = 0` via the convex prism homotopy. -/
theorem convexPrism_r1_sanity :
    Subsingleton (RealCohomology (smoothSSet 1 (⊤ : Opens (EuclideanSpace ℝ (Fin 1))) : SSet.{0}) 1) :=
  realCohomology_succ_prism_subsingleton (hU := convex_univ) (⟨0, Set.mem_univ _⟩ : (⊤ : Opens (EuclideanSpace ℝ (Fin 1))))
    (isPrismClosed_smoothSSet convex_univ ⟨0, Set.mem_univ _⟩) 0

end ConvexPrism

end SymmetryPhysics.Topology.GeometricBordism
