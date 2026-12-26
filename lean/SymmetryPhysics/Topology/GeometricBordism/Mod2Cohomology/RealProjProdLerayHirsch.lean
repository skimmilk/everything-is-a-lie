/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.RealProjCohomology
import SymmetryPhysics.Topology.GeometricBordism.SardAndPontryaginThom.ThomGlueInduction

/-!
# Product Mod-2 Real Projective Leray–Hirsch Theorem

Defines `cupPow1`, `RealLerayHirschDom`, and `realLerayHirschMap`, and proves the product case
`realLerayHirschProd_bijective`: for every topological space `U` and all `n, m : ℕ`,
`realLerayHirschMap pr₁ (pr₂^*(rpGen n)) (n + 1) m` is bijective.
-/

noncomputable section

open CategoryTheory Matrix Opposite Simplicial FiberBundle Topology Metric Set Function
open scoped BigOperators Classical

namespace SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.SteenrodCupI
open SymmetryPhysics.Topology.GeometricBordism.SteenrodSquares
open SymmetryPhysics.Topology.GeometricBordism.Thom

/-! ### 1. Cup Powers, Leray–Hirsch Map, and Equatorial Inclusion -/

/-- `k`-th cup power of a degree-1 mod-2 cohomology class `t ∈ H¹(Y; 𝔽₂)`. -/
def cupPow1 {Y : Type} [TopologicalSpace Y] (t : topCohomology Y 1) (k : ℕ) : topCohomology Y k :=
  match k with
  | 0 => cohomologyOne (topSSet Y)
  | k + 1 => cup (topSSet Y) (cupPow1 t k) t

@[simp] lemma cupPow1_zero {Y : Type} [TopologicalSpace Y] (t : topCohomology Y 1) : cupPow1 t 0 = cohomologyOne (topSSet Y) := rfl

lemma cupPow1_rpGen (n k : ℕ) : cupPow1 (rpGen n) k = rpGenPow n k := by
  induction k with | zero => rfl | succ k ih => change cup (topSSet _) (cupPow1 (rpGen n) k) (rpGen n) = _; rw [ih]; rfl

lemma topCohomologyMap_cupPow1 {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (t : topCohomology Y 1) (k : ℕ) :
    Mod2CapProduct.cohomologyMap (topSSetMap f) k (cupPow1 t k) = cupPow1 (Mod2CapProduct.cohomologyMap (topSSetMap f) 1 t) k := by
  induction k with | zero => rfl | succ k ih => change Mod2CapProduct.cohomologyMap (topSSetMap f) (k + 1) (cup (topSSet Y) (cupPow1 t k) t) = _; rw [topCohomologyMap_cup_t, ih]; rfl

/-- Domain `⨁_{i < r, i ≤ m} H^{m - i}(X; 𝔽₂)` of the mod-2 real projective Leray–Hirsch map. -/
abbrev RealLerayHirschDom (X : Type) [TopologicalSpace X] (r m : ℕ) : Type :=
  ∀ i : {i : Fin r // i.1 ≤ m}, topCohomology X (m - i.1)

/-- The mod-2 Leray–Hirsch linear map `(c_i) ↦ ∑_i π^*(c_i) ⌣ ξ^i`. -/
def realLerayHirschMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (π : C(Y, X)) (ξ : topCohomology Y 1) (r m : ℕ) :
    RealLerayHirschDom X r m →ₗ[ZMod 2] topCohomology Y m where
  toFun c := ∑ i : {i : Fin r // i.1 ≤ m}, topCohomologyCast (Nat.sub_add_cancel i.2) (cup (topSSet Y) (Mod2CapProduct.cohomologyMap (topSSetMap π) (m - i.1) (c i)) (cupPow1 ξ i.1.1))
  map_add' _ _ := by simp only [Pi.add_apply, map_add, LinearMap.add_apply, Finset.sum_add_distrib]
  map_smul' _ _ := by rw [RingHom.id_apply, Finset.smul_sum]; exact Finset.sum_congr rfl fun _ _ => by simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply]

private lemma rlhTerm_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (π : C(Y, X)) (ξ : topCohomology Y 1) {m i : ℕ} (hi : i ≤ m) :
    topCohomologyCast (Nat.sub_add_cancel hi) (cup (topSSet Y) (Mod2CapProduct.cohomologyMap (topSSetMap π) (m - i) 0) (cupPow1 ξ i)) = 0 := by
  rw [LinearMap.map_zero, LinearMap.map_zero, LinearMap.zero_apply]
  exact (show ∀ {a b : ℕ} (h : a = b), topCohomologyCast (X := Y) h 0 = 0 by rintro _ _ rfl; rfl) _

private lemma realLerayHirsch_pullback_trunc {X Y₁ Y₂ : Type} [TopologicalSpace X] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    (π₁ : C(Y₁, X)) (π₂ : C(Y₂, X)) (f : C(Y₁, Y₂)) (hπ : ∀ y, π₂ (f y) = π₁ y) (ξ₁ : topCohomology Y₁ 1) (ξ₂ : topCohomology Y₂ 1)
    (hξ : Mod2CapProduct.cohomologyMap (topSSetMap f) 1 ξ₂ = ξ₁) (r k : ℕ) (c : RealLerayHirschDom X r k) :
    Mod2CapProduct.cohomologyMap (topSSetMap f) k (realLerayHirschMap π₂ ξ₂ (r + 1) k (fun p => if hlt : p.1.1 < r then c ⟨⟨p.1.1, hlt⟩, p.2⟩ else 0)) =
      realLerayHirschMap π₁ ξ₁ r k c := by
  let g : {i : Fin (r + 1) // i.1 ≤ k} → topCohomology Y₁ k := fun p => Mod2CapProduct.cohomologyMap (topSSetMap f) k
    (topCohomologyCast (Nat.sub_add_cancel p.2) (cup (topSSet Y₂) (Mod2CapProduct.cohomologyMap (topSSetMap π₂) (k - p.1.1) (if hlt : p.1.1 < r then c ⟨⟨p.1.1, hlt⟩, p.2⟩ else 0)) (cupPow1 ξ₂ p.1.1)))
  have h1 : Mod2CapProduct.cohomologyMap (topSSetMap f) k (realLerayHirschMap π₂ ξ₂ (r + 1) k (fun p => if hlt : p.1.1 < r then c ⟨⟨p.1.1, hlt⟩, p.2⟩ else 0)) = ∑ p : {i : Fin (r + 1) // i.1 ≤ k}, g p := by
    change Mod2CapProduct.cohomologyMap (topSSetMap f) k (∑ p : {i : Fin (r + 1) // i.1 ≤ k}, _) = _; exact map_sum _ _ _
  have h2 : ∑ p ∈ Finset.univ.filter (fun p : {i : Fin (r + 1) // i.1 ≤ k} => p.1.1 < r), g p = ∑ p, g p :=
    Finset.sum_subset (Finset.filter_subset _ _) fun p _ hnot => by
      have hge : ¬ p.1.1 < r := fun h => hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact (congrArg (fun z => Mod2CapProduct.cohomologyMap (topSSetMap f) k (topCohomologyCast (Nat.sub_add_cancel p.2) (cup (topSSet Y₂) (Mod2CapProduct.cohomologyMap (topSSetMap π₂) (k - p.1.1) z) (cupPow1 ξ₂ p.1.1)))) (dif_neg hge)).trans ((congrArg _ (rlhTerm_zero _ _ p.2)).trans (LinearMap.map_zero _))
  refine h1.trans (h2.symm.trans ?_); change _ = ∑ b : {i : Fin r // i.1 ≤ k}, _
  refine Finset.sum_bij (fun a ha => ⟨⟨a.1.1, (Finset.mem_filter.mp ha).2⟩, a.2⟩) (fun _ _ => Finset.mem_univ _)
    (fun _ _ _ _ h => Subtype.ext (Fin.ext (congrArg (fun x : {i : Fin r // i.1 ≤ k} => x.1.1) h)))
    (fun b _ => ⟨⟨b.1.castSucc, b.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.1.2⟩, rfl⟩) fun ⟨⟨j, hj⟩, hjk⟩ ha => ?_
  have hlt : j < r := (Finset.mem_filter.mp ha).2
  have hc_pos : (if h : j < r then c ⟨⟨j, h⟩, hjk⟩ else 0) = c ⟨⟨j, hlt⟩, hjk⟩ := dif_pos hlt
  have s1 := congrArg (fun z => Mod2CapProduct.cohomologyMap (topSSetMap f) k (topCohomologyCast (Nat.sub_add_cancel hjk) (cup (topSSet Y₂) (Mod2CapProduct.cohomologyMap (topSSetMap π₂) (k - j) z) (cupPow1 ξ₂ j)))) hc_pos
  have s2 := topCohomologyCast_natural f (Nat.sub_add_cancel hjk) (cup (topSSet Y₂) (Mod2CapProduct.cohomologyMap (topSSetMap π₂) (k - j) (c ⟨⟨j, hlt⟩, hjk⟩)) (cupPow1 ξ₂ j))
  have s3 := congrArg (topCohomologyCast (Nat.sub_add_cancel hjk)) (topCohomologyMap_cup_t f (Mod2CapProduct.cohomologyMap (topSSetMap π₂) (k - j) (c ⟨⟨j, hlt⟩, hjk⟩)) (cupPow1 ξ₂ j))
  have s4 := congrArg (fun z => topCohomologyCast (Nat.sub_add_cancel hjk) (cup (topSSet Y₁) z (Mod2CapProduct.cohomologyMap (topSSetMap f) j (cupPow1 ξ₂ j)))) (topCohomologyMap_comp_eq_t hπ (k - j) (c ⟨⟨j, hlt⟩, hjk⟩))
  have s5 := congrArg (fun w => topCohomologyCast (Nat.sub_add_cancel hjk) (cup (topSSet Y₁) (Mod2CapProduct.cohomologyMap (topSSetMap π₁) (k - j) (c ⟨⟨j, hlt⟩, hjk⟩)) w)) ((topCohomologyMap_cupPow1 f ξ₂ j).trans (congrArg (fun t => cupPow1 t j) hξ))
  exact s1.trans (s2.trans (s3.trans (s4.trans s5)))

private lemma realLerayHirsch_split_top {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (π : C(Y, X)) (ξ : topCohomology Y 1) (r m : ℕ) (c : RealLerayHirschDom X (r + 1) m) :
    realLerayHirschMap π ξ (r + 1) m c = realLerayHirschMap π ξ (r + 1) m (fun p => if p.1.1 < r then c p else 0) +
      (if hm : r ≤ m then topCohomologyCast (Nat.sub_add_cancel hm) (cup (topSSet Y) (Mod2CapProduct.cohomologyMap (topSSetMap π) (m - r) (c ⟨Fin.last r, hm⟩)) (cupPow1 ξ r)) else 0) := by
  change ∑ i : {i : Fin (r + 1) // i.1 ≤ m}, _ = (∑ i : {i : Fin (r + 1) // i.1 ≤ m}, _) + _
  have h1 : ∀ i : {i : Fin (r + 1) // i.1 ≤ m}, i.1.1 < r ∨ i.1 = Fin.last r := fun ⟨i, _⟩ =>
    if h : i.1 < r then Or.inl h else Or.inr (Fin.ext (by have := i.2; simp; omega))
  by_cases hm : r ≤ m
  · rw [dif_pos hm]; let topIdx : {i : Fin (r + 1) // i.1 ≤ m} := ⟨Fin.last r, hm⟩
    let f1 : {i : Fin (r + 1) // i.1 ≤ m} → topCohomology Y m := fun i => topCohomologyCast (Nat.sub_add_cancel i.2) (cup (topSSet Y) (Mod2CapProduct.cohomologyMap (topSSetMap π) (m - i.1.1) (c i)) (cupPow1 ξ i.1.1))
    let f2 : {i : Fin (r + 1) // i.1 ≤ m} → topCohomology Y m := fun i => topCohomologyCast (Nat.sub_add_cancel i.2) (cup (topSSet Y) (Mod2CapProduct.cohomologyMap (topSSetMap π) (m - i.1.1) (if i.1.1 < r then c i else 0)) (cupPow1 ξ i.1.1))
    have hL : ∑ i, f1 i = (∑ i ∈ Finset.univ.erase topIdx, f1 i) + f1 topIdx := (Finset.add_sum_erase Finset.univ f1 (Finset.mem_univ topIdx)).symm.trans (add_comm _ _)
    have hR : ∑ i, f2 i = f2 topIdx + ∑ i ∈ Finset.univ.erase topIdx, f2 i := (Finset.add_sum_erase Finset.univ f2 (Finset.mem_univ topIdx)).symm
    have hzero : f2 topIdx = 0 := (congrArg (fun z => topCohomologyCast (Nat.sub_add_cancel hm) (cup (topSSet Y) (Mod2CapProduct.cohomologyMap (topSSetMap π) (m - r) z) (cupPow1 ξ r))) (if_neg (Nat.lt_irrefl r))).trans (rlhTerm_zero _ _ hm)
    have hsum : ∑ i ∈ Finset.univ.erase topIdx, f1 i = ∑ i ∈ Finset.univ.erase topIdx, f2 i :=
      Finset.sum_congr rfl fun i hi => (congrArg (fun z => topCohomologyCast (Nat.sub_add_cancel i.2) (cup (topSSet Y) (Mod2CapProduct.cohomologyMap (topSSetMap π) (m - i.1.1) z) (cupPow1 ξ i.1.1))) (if_pos ((h1 i).resolve_right fun h => Finset.ne_of_mem_erase hi (Subtype.ext h)))).symm
    exact hL.trans (congrArg (· + f1 topIdx) (hsum.trans ((zero_add _).symm.trans ((congrArg (· + _) hzero.symm).trans hR.symm))))
  · rw [dif_neg hm, add_zero]; exact Finset.sum_congr rfl fun i _ => (congrArg (fun z => topCohomologyCast (Nat.sub_add_cancel i.2) (cup (topSSet Y) (Mod2CapProduct.cohomologyMap (topSSetMap π) (m - i.1.1) z) (cupPow1 ξ i.1.1))) (if_pos ((h1 i).resolve_right fun h => hm (by simpa [h] using i.2)))).symm

/-- Canonical equatorial inclusion `ℝℙ^n ↪ ℝℙ^{n+1}` sending `[x] ↦ [(0, x)]`. -/
def rpConsIncl (n : ℕ) : C(RealProjManifold n, RealProjManifold (n + 1)) :=
  let liftSph : SmoothSphere n → SmoothSphere (n + 1) := fun x =>
    ⟨WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) (0 : ℝ) fun j => x.1 j), by
      rw [Metric.mem_sphere, dist_zero_right]
      have hsq : ‖(WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) (0 : ℝ) fun j => x.1 j) : EuclideanSpace ℝ (Fin (n + 2)))‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ, norm_zero, pow_two, mul_zero, zero_add]
        have hx := congrArg (· ^ 2) (by rw [← dist_zero_right]; exact Metric.mem_sphere.mp x.2 : ‖x.1‖ = 1); rw [EuclideanSpace.norm_sq_eq] at hx; simpa [pow_two] using hx
      nlinarith [norm_nonneg (WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) (0 : ℝ) fun j => x.1 j) : EuclideanSpace ℝ (Fin (n + 2)))]⟩
  ⟨Quotient.lift (fun x => rpProj (n + 1) (liftSph x)) fun x y hxy => by
    rcases hxy with h | h; · rw [h]
    rw [h]; apply rpProj_eq_iff.mpr; right; apply Subtype.ext; apply PiLp.ext; intro i; exact Fin.cases (by simp [liftSph]) (fun j => by simp [liftSph]) i,
   ((continuous_rpProj (n + 1)).comp (Continuous.subtype_mk ((EuclideanSpace.equiv _ ℝ).symm.continuous.comp <|
     continuous_pi fun i => Fin.cases continuous_const (fun j => (EuclideanSpace.proj j).continuous.comp continuous_subtype_val) i) _)).quotient_lift _⟩

private lemma rpConsIncl_pullback_gen (n : ℕ) : Mod2CapProduct.cohomologyMap (topSSetMap (rpConsIncl n)) 1 (rpGen (n + 1)) = rpGen n := by
  let embVec : EuclideanSpace ℝ (Fin (n + 1)) → EuclideanSpace ℝ (Fin (n + 2)) := fun v => WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) (0 : ℝ) fun j => v j)
  have hemb_cont : Continuous embVec := (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm.continuous.comp <| continuous_pi fun i => Fin.cases continuous_const (fun j => (EuclideanSpace.proj j).continuous) i
  have hmem : ∀ (p : RealProjManifold n) (v : TautLineFiber n p), embVec v.1 ∈ TautSubmodule (realProjHomeomorphGrassmannian (n + 1) (rpConsIncl n p)) := fun p v => by
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective p; funext i
    change ∑ k : Fin (n + 2), (Fin.cons (α := fun _ => ℝ) 0 (fun j => x.1 j) i * Fin.cons (α := fun _ => ℝ) 0 (fun j => x.1 j) k) * Fin.cons (α := fun _ => ℝ) 0 (fun j => v.1 j) k = Fin.cons (α := fun _ => ℝ) 0 (fun j => v.1 j) i
    rw [Fin.sum_univ_succ]; refine Fin.cases (by simp) (fun j => ?_) i
    have hvj : ∑ k : Fin (n + 1), (x.1 j * x.1 k) * v.1 k = v.1 j := congrFun v.2 j; simpa [Fin.cons_zero, Fin.cons_succ] using hvj
  have hinv_mem : ∀ (p : RealProjManifold n) (w : TautLineFiber (n + 1) (rpConsIncl n p)), (WithLp.toLp 2 fun j : Fin (n + 1) => w.1 j.succ) ∈ TautSubmodule (realProjHomeomorphGrassmannian n p) := fun p w => by
    obtain ⟨x, rfl⟩ := Quotient.mk_surjective p; funext j; have hwj := congrFun w.2 j.succ
    change ∑ k : Fin (n + 2), (Fin.cons (α := fun _ => ℝ) 0 (fun l => x.1 l) j.succ * Fin.cons (α := fun _ => ℝ) 0 (fun l => x.1 l) k) * w.1 k = w.1 j.succ at hwj
    rw [Fin.sum_univ_succ] at hwj; change ∑ k : Fin (n + 1), (x.1 j * x.1 k) * w.1 k.succ = w.1 j.succ; simpa [Fin.cons_zero, Fin.cons_succ] using hwj
  let fibHomeo (p : RealProjManifold n) : TautLineFiber n p ≃ₜ TautLineFiber (n + 1) (rpConsIncl n p) :=
    { toFun := fun v => ⟨embVec v.1, hmem p v⟩, invFun := fun w => ⟨WithLp.toLp 2 fun j : Fin (n + 1) => w.1 j.succ, hinv_mem p w⟩
      left_inv := fun _ => Subtype.ext (PiLp.ext fun _ => rfl)
      right_inv := fun w => Subtype.ext (PiLp.ext fun i => Fin.cases (by
        obtain ⟨x, rfl⟩ := Quotient.mk_surjective p; have hw0 := congrFun w.2 0
        change ∑ k : Fin (n + 2), (Fin.cons (α := fun _ => ℝ) 0 (fun l => x.1 l) 0 * Fin.cons (α := fun _ => ℝ) 0 (fun l => x.1 l) k) * w.1 k = w.1 0 at hw0; simpa [embVec] using hw0) (fun _ => rfl) i)
      continuous_toFun := (hemb_cont.comp continuous_subtype_val).subtype_mk (fun v => hmem p v)
      continuous_invFun := ((EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.comp (continuous_pi fun j : Fin (n + 1) => (EuclideanSpace.proj j.succ).continuous.comp continuous_subtype_val)).subtype_mk (fun w => hinv_mem p w) }
  let φ : C(Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1)) (TautLineFiber n), Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1)) (TautLineFiber (n + 1))) :=
    ⟨fun q => Bundle.TotalSpace.mk (rpConsIncl n q.1) (fibHomeo q.1 q.2), by
      have hproj := FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 1)) (TautLineFiber n)
      rw [(inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin 1)) (TautFiber 1 (n + 2)) (realProjHomeomorphGrassmannian (n + 1))).continuous_iff]
      refine ((rpConsIncl n).continuous.comp hproj).prodMk ?_; rw [(isInducing_tautEmbed 1 (n + 2)).continuous_iff]
      exact ((realProjHomeomorphGrassmannian (n + 1)).continuous.comp ((rpConsIncl n).continuous.comp hproj)).prodMk
        (hemb_cont.comp (continuous_snd.comp ((isInducing_tautEmbed 1 (n + 1)).continuous.comp (Pullback.continuous_lift (EuclideanSpace ℝ (Fin 1)) (TautFiber 1 (n + 1)) (realProjHomeomorphGrassmannian n)))))⟩
  exact (bundleSWClassGen_pullback (E₁ := TautLineFiber n) (E₂ := TautLineFiber (n + 1)) (eucEquivFin 1) (eucEquivFin_nonzero 1) (eucEquivFin 1) (eucEquivFin_nonzero 1)
    (rpConsIncl n) φ (fun _ => rfl) (fun p => ⟨fibHomeo p, fun _ => rfl, fun v =>
      ⟨fun hv h0 => hv (Subtype.ext (PiLp.ext fun j => congrArg (fun z : TautLineFiber (n + 1) (rpConsIncl n p) => z.1 j.succ) h0)),
       fun h0 hv => h0 (Subtype.ext (PiLp.ext fun i => Fin.cases rfl (fun _ => by rw [hv]; rfl) i))⟩⟩) 1).symm

/-! ### 2. Affine Chart Excision and Deformation Retraction of `ℝℙ^{n+1} \ {p₀}` -/

/-- Open affine chart `U₀ = {[x] ∈ ℝℙ^{n+1} | x₀ ≠ 0}`. -/
def rpOpenU0 (n : ℕ) : Set (RealProjManifold (n + 1)) := {p | ∀ x : SmoothSphere (n + 1), rpProj (n + 1) x = p → x.1 0 ≠ 0}

/-- Open complement `V₀ = ℝℙ^{n+1} \ {rpBasepoint (n + 1)}`. -/
def rpOpenV0 (n : ℕ) : Set (RealProjManifold (n + 1)) := {p | p ≠ rpBasepoint (n + 1)}

private lemma isOpen_rpOpenU0 (n : ℕ) : IsOpen (rpOpenU0 n) := by
  change IsOpen (rpProj (n + 1) ⁻¹' rpOpenU0 n)
  rw [show rpProj (n + 1) ⁻¹' rpOpenU0 n = Set.ofPred fun x : SmoothSphere (n + 1) => x.1 0 ≠ 0 by
    ext x; refine ⟨fun h => h x rfl, fun hx y hy => ?_⟩
    rcases rpProj_eq_iff.mp hy with h | h
    · rw [h]; exact hx
    · rw [h]; simpa [PiLp.neg_apply] using hx]
  exact isOpen_ne.preimage ((EuclideanSpace.proj (0 : Fin (n + 2))).continuous.comp continuous_subtype_val)

private lemma isOpen_rpOpenV0 (n : ℕ) : IsOpen (rpOpenV0 n) := isOpen_ne

private lemma rpOpenU0_union_V0 (n : ℕ) : rpOpenU0 n ∪ rpOpenV0 n = Set.univ := by
  ext p; simp only [Set.mem_union, Set.mem_univ, iff_true]; by_cases hp : p = rpBasepoint (n + 1)
  · left; intro x hx; rcases rpProj_eq_iff.mp (hx.trans hp) with h | h <;> (rw [h]; simp [smoothSphereBasepoint])
  · exact Or.inr hp

private lemma rpConsIncl_mem_V0 (n : ℕ) (p : RealProjManifold n) : rpConsIncl n p ∈ rpOpenV0 n := by
  obtain ⟨x, rfl⟩ := Quotient.mk_surjective p; intro h; rcases rpProj_eq_iff.mp h with heq | heq <;> have h0 := congrArg (fun s : SmoothSphere (n + 1) => s.1 0) heq <;> simp [smoothSphereBasepoint] at h0

private lemma rpProj_sub_isOpenMap (n : ℕ) {S : Set (RealProjManifold (n + 1))} (hS : IsOpen S) :
    IsOpenMap (fun x : ↥(rpProj (n + 1) ⁻¹' S) => (⟨rpProj (n + 1) x.1, x.2⟩ : ↥S)) := fun W hW => by
  rcases isOpen_induced_iff.mp hW with ⟨V, hV, rfl⟩
  have hpre : rpProj (n + 1) ⁻¹' (rpProj (n + 1) '' (V ∩ rpProj (n + 1) ⁻¹' S)) =
      (V ∩ rpProj (n + 1) ⁻¹' S) ∪ Neg.neg ⁻¹' (V ∩ rpProj (n + 1) ⁻¹' S) := by
    ext z; simp only [Set.mem_preimage, Set.mem_image, Set.mem_union]
    exact ⟨fun ⟨w, hw, hwz⟩ => (rpProj_eq_iff.mp hwz).elim (fun h => Or.inl (h ▸ hw)) (fun h => Or.inr (by simpa [h] using hw)),
      fun h => h.elim (fun hz => ⟨z, hz, rfl⟩) (fun hz => ⟨-z, hz, rpProj_neg (n + 1) z⟩)⟩
  have himg : IsOpen (rpProj (n + 1) '' (V ∩ rpProj (n + 1) ⁻¹' S)) := by
    change IsOpen (rpProj (n + 1) ⁻¹' _); rw [hpre]
    exact (hV.inter (hS.preimage (continuous_rpProj (n + 1)))).union ((hV.inter (hS.preimage (continuous_rpProj (n + 1)))).preimage continuous_neg)
  refine isOpen_induced_iff.mpr ⟨_, himg, ?_⟩
  ext ⟨p, _⟩; exact ⟨fun ⟨x, ⟨hxV, hxS⟩, hxp⟩ => ⟨⟨x, hxS⟩, hxV, Subtype.ext hxp⟩,
    fun ⟨⟨x, hxS⟩, hxV, hxp⟩ => ⟨x, ⟨hxV, hxS⟩, congrArg Subtype.val hxp⟩⟩

private lemma rpProj_sub_isQuotientMap (n : ℕ) {S : Set (RealProjManifold (n + 1))} (hS : IsOpen S) :
    IsQuotientMap (fun x : ↥(rpProj (n + 1) ⁻¹' S) => (⟨rpProj (n + 1) x.1, x.2⟩ : ↥S)) :=
  (rpProj_sub_isOpenMap n hS).isQuotientMap (((continuous_rpProj (n + 1)).comp continuous_subtype_val).subtype_mk _) fun ⟨p, hp⟩ =>
    let ⟨x, hx⟩ := Quotient.mk_surjective p; ⟨⟨x, by change ⟦x⟧ ∈ S; rwa [hx]⟩, Subtype.ext hx⟩

private def rpAffVec (n : ℕ) (v : Fin (n + 1) → ℝ) : EuclideanSpace ℝ (Fin (n + 2)) :=
  WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) (1 : ℝ) v)

private lemma rpAffVec_norm_pos (n : ℕ) (v : Fin (n + 1) → ℝ) : 0 < ‖rpAffVec n v‖ :=
  norm_pos_iff.mpr fun h0 => one_ne_zero (α := ℝ) (by have h := congrArg (fun w : EuclideanSpace ℝ (Fin (n + 2)) => w (0 : Fin (n + 2))) h0; simp [rpAffVec] at h)

private def rpAffSph (n : ℕ) (v : Fin (n + 1) → ℝ) : SmoothSphere (n + 1) :=
  ⟨‖rpAffVec n v‖⁻¹ • rpAffVec n v, by rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (rpAffVec_norm_pos n v).ne']⟩

/-- Affine chart homeomorphism `ℝ^{n+1} ≃ₜ U₀ ⊆ ℝℙ^{n+1}`. -/
private def rpAffineHomeo (n : ℕ) : (Fin (n + 1) → ℝ) ≃ₜ ↥(rpOpenU0 n) where
  toFun v := ⟨rpProj (n + 1) (rpAffSph n v), fun y hy => by
    rcases rpProj_eq_iff.mp hy with h | h <;> rw [h]
    · change ‖rpAffVec n v‖⁻¹ * 1 ≠ 0; simp [(rpAffVec_norm_pos n v).ne']
    · change -(‖rpAffVec n v‖⁻¹ * 1) ≠ 0; simp [(rpAffVec_norm_pos n v).ne']⟩
  invFun p := Quotient.liftOn p.1 (fun x j => x.1 j.succ / x.1 0) fun _ _ hxy => by
    rcases hxy with h | h
    · rw [h]
    · rw [h]; funext j; exact neg_div_neg_eq _ _
  left_inv v := funext fun j => by change (‖rpAffVec n v‖⁻¹ * v j) / (‖rpAffVec n v‖⁻¹ * 1) = v j; field_simp [(rpAffVec_norm_pos n v).ne']
  right_inv p := Subtype.ext <| by
    rcases p with ⟨p, hp⟩; obtain ⟨x, rfl⟩ := Quotient.mk_surjective p; have hx0 : x.1 0 ≠ 0 := hp x rfl
    let w : Fin (n + 1) → ℝ := fun j => x.1 j.succ / x.1 0
    have hrel : (x.1 0) • rpAffVec n w = x.1 := PiLp.ext fun i => Fin.cases (by change x.1 0 * 1 = x.1 0; ring) (fun j => by change x.1 0 * (x.1 j.succ / x.1 0) = x.1 j.succ; field_simp [hx0]) i
    have hnorm : |x.1 0| * ‖rpAffVec n w‖ = 1 := by have := congrArg norm hrel; rw [norm_smul, Real.norm_eq_abs] at this; exact this.trans (by rw [← dist_zero_right]; exact Metric.mem_sphere.mp x.2)
    rcases lt_or_gt_of_ne hx0 with hlt | hgt
    · apply rpProj_eq_iff.mpr; right; apply Subtype.ext; apply PiLp.ext; intro i
      have h1 : ‖rpAffVec n w‖⁻¹ = -x.1 0 := by rw [abs_of_neg hlt] at hnorm; exact inv_eq_of_mul_eq_one_right (by linarith)
      change ‖rpAffVec n w‖⁻¹ * rpAffVec n w i = -(x.1 i); rw [h1, ← congrArg (fun z : EuclideanSpace ℝ (Fin (n + 2)) => z i) hrel]; change (-x.1 0) * rpAffVec n w i = -(x.1 0 * rpAffVec n w i); ring
    · apply rpProj_eq_iff.mpr; left; apply Subtype.ext; apply PiLp.ext; intro i
      have h1 : ‖rpAffVec n w‖⁻¹ = x.1 0 := by rw [abs_of_pos hgt] at hnorm; exact inv_eq_of_mul_eq_one_right (by linarith)
      change ‖rpAffVec n w‖⁻¹ * rpAffVec n w i = x.1 i; rw [h1, ← congrArg (fun z : EuclideanSpace ℝ (Fin (n + 2)) => z i) hrel]; rfl
  continuous_toFun := by
    have hv : Continuous (rpAffVec n) := (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm.continuous.comp <| continuous_pi fun i => Fin.cases continuous_const (fun j => continuous_apply j) i
    exact ((continuous_rpProj (n + 1)).comp ((((continuous_norm.comp hv).inv₀ fun v => (rpAffVec_norm_pos n v).ne').smul hv).subtype_mk _)).subtype_mk _
  continuous_invFun := by
    rw [(rpProj_sub_isQuotientMap n (isOpen_rpOpenU0 n)).continuous_iff]
    exact continuous_pi fun j : Fin (n + 1) => ((EuclideanSpace.proj j.succ).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)).div
      ((EuclideanSpace.proj (0 : Fin (n + 2))).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)) fun x => x.2 x.1 rfl

private lemma rpAffineHomeo_mem_V0 (n : ℕ) (v : Fin (n + 1) → ℝ) :
    v ∈ finNonzero (n + 1) ↔ (rpAffineHomeo n v).1 ∈ rpOpenV0 n := by
  constructor
  · intro hv hbp; change rpProj (n + 1) (rpAffSph n v) = rpProj (n + 1) (smoothSphereBasepoint (n + 1)) at hbp
    rcases rpProj_eq_iff.mp hbp with h | h <;> apply hv <;> funext j <;> have hj := congrArg (fun s : SmoothSphere (n + 1) => s.1 j.succ) h
    · change ‖rpAffVec n v‖⁻¹ * v j = 0 at hj; exact (mul_eq_zero.mp hj).resolve_left (inv_ne_zero (rpAffVec_norm_pos n v).ne')
    · change ‖rpAffVec n v‖⁻¹ * v j = -(0 : ℝ) at hj; rw [neg_zero] at hj; exact (mul_eq_zero.mp hj).resolve_left (inv_ne_zero (rpAffVec_norm_pos n v).ne')
  · intro hV h0; apply hV; change rpProj (n + 1) (rpAffSph n v) = rpProj (n + 1) (smoothSphereBasepoint (n + 1))
    have hnorm : ‖rpAffVec n v‖ = 1 := by
      have hsq : ‖rpAffVec n v‖ ^ 2 = 1 := by rw [rpAffVec, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; simp [h0]
      nlinarith [norm_nonneg (rpAffVec n v)]
    apply rpProj_eq_iff.mpr; left; apply Subtype.ext; apply PiLp.ext; intro i; exact Fin.cases (by change ‖rpAffVec n v‖⁻¹ * 1 = 1; rw [hnorm]; simp) (fun j => by change ‖rpAffVec n v‖⁻¹ * v j = 0; simp [h0]) i

private def rpAffChartHomeo (n : ℕ) : (Fin (n + 1) → ℝ) ≃ₜ ↥((rpOpenU0 n)ᶜᶜ : Set (RealProjManifold (n + 1))) where
  toFun v := ⟨(rpAffineHomeo n v).1, not_not.mpr (rpAffineHomeo n v).2⟩
  invFun p := (rpAffineHomeo n).symm ⟨p.1, not_not.mp p.2⟩
  left_inv v := (rpAffineHomeo n).symm_apply_apply v
  right_inv p := Subtype.ext <| by show (rpAffineHomeo n ((rpAffineHomeo n).symm ⟨p.1, not_not.mp p.2⟩)).1 = p.1; exact congrArg Subtype.val ((rpAffineHomeo n).apply_symm_apply ⟨p.1, not_not.mp p.2⟩)
  continuous_toFun := (continuous_subtype_val.comp (rpAffineHomeo n).continuous).subtype_mk _
  continuous_invFun := (rpAffineHomeo n).symm.continuous.comp (continuous_subtype_val.subtype_mk fun p => not_not.mp p.2)

private def rpExcisionEquiv (n m : ℕ) : topRelCohomology (RealProjManifold (n + 1)) (rpOpenV0 n) m ≃ₗ[ZMod 2] topRelCohomology (Fin (n + 1) → ℝ) (finNonzero (n + 1)) m :=
  (topRelCohomology_excision (by rw [(isOpen_rpOpenU0 n).isClosed_compl.closure_eq, (isOpen_rpOpenV0 n).interior_eq]; intro p hZ; exact (by rw [rpOpenU0_union_V0]; exact Set.mem_univ p : p ∈ rpOpenU0 n ∪ rpOpenV0 n).resolve_left hZ) m).trans
    (topPairHomeomorphEquiv (rpAffChartHomeo n) (rpAffineHomeo_mem_V0 n) m)

private def rpTopRelClass (n : ℕ) : topRelCohomology (RealProjManifold (n + 1)) (rpOpenV0 n) (n + 1) := (rpExcisionEquiv n (n + 1)).symm (finRealThomClass (n + 1))

private def rpProdChartHomeo (U : Type) [TopologicalSpace U] (n : ℕ) : U × (Fin (n + 1) → ℝ) ≃ₜ ↥(((Set.univ ×ˢ rpOpenU0 n : Set (U × RealProjManifold (n + 1)))ᶜ)ᶜ) where
  toFun p := ⟨(p.1, (rpAffineHomeo n p.2).1), not_not.mpr ⟨trivial, (rpAffineHomeo n p.2).2⟩⟩
  invFun p := (p.1.1, (rpAffineHomeo n).symm ⟨p.1.2, (not_not.mp p.2).2⟩)
  left_inv p := Prod.ext rfl ((rpAffineHomeo n).symm_apply_apply p.2)
  right_inv p := Subtype.ext <| Prod.ext rfl <| by show (rpAffineHomeo n ((rpAffineHomeo n).symm ⟨p.1.2, (not_not.mp p.2).2⟩)).1 = p.1.2; exact congrArg Subtype.val ((rpAffineHomeo n).apply_symm_apply ⟨p.1.2, (not_not.mp p.2).2⟩)
  continuous_toFun := (continuous_fst.prodMk (continuous_subtype_val.comp ((rpAffineHomeo n).continuous.comp continuous_snd))).subtype_mk _
  continuous_invFun := (continuous_fst.comp continuous_subtype_val).prodMk ((rpAffineHomeo n).symm.continuous.comp ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p => (not_not.mp p.2).2))

private def rpProdExcisionEquiv (U : Type) [TopologicalSpace U] (n m : ℕ) :
    topRelCohomology (U × RealProjManifold (n + 1)) (Set.univ ×ˢ rpOpenV0 n) m ≃ₗ[ZMod 2] topRelCohomology (U × (Fin (n + 1) → ℝ)) (Set.univ ×ˢ finNonzero (n + 1)) m :=
  (topRelCohomology_excision (by rw [(isOpen_univ.prod (isOpen_rpOpenU0 n)).isClosed_compl.closure_eq, (isOpen_univ.prod (isOpen_rpOpenV0 n)).interior_eq]; intro ⟨_, p⟩ hZ; exact ⟨trivial, (by rw [rpOpenU0_union_V0]; exact Set.mem_univ p : p ∈ rpOpenU0 n ∪ rpOpenV0 n).resolve_left fun h => hZ ⟨trivial, h⟩⟩) m).trans
    (topPairHomeomorphEquiv (rpProdChartHomeo U n) (fun ⟨_, v⟩ => by simp only [Set.mem_preimage, Set.mem_prod, Set.mem_univ, true_and]; exact rpAffineHomeo_mem_V0 n v) m)

private lemma rpProd_snd_mapsTo (U : Type) [TopologicalSpace U] (n : ℕ) : Set.MapsTo (⟨Prod.snd, continuous_snd⟩ : C(U × RealProjManifold (n + 1), RealProjManifold (n + 1))) (Set.univ ×ˢ rpOpenV0 n) (rpOpenV0 n) := fun _ h => (Set.mem_prod.mp h).2

private lemma rpProdExcision_cup_bijective (U : Type) [TopologicalSpace U] (n : ℕ) :
    (∀ m < n + 1, Subsingleton (topRelCohomology (U × RealProjManifold (n + 1)) (Set.univ ×ˢ rpOpenV0 n) m)) ∧
    ∀ k : ℕ, Function.Bijective (fun x : topCohomology U k => cupRelRight (topSSet (U × RealProjManifold (n + 1))) (subspaceSubcomplex _ (Set.univ ×ˢ rpOpenV0 n))
      (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) k x) (topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (rpProd_snd_mapsTo U n) (n + 1) (rpTopRelClass n))) := by
  refine ⟨fun m hm => (rpProdExcisionEquiv U n m).toEquiv.subsingleton_congr.mpr (trivialBundle_relCohomology_lt_subsingleton U (n + 1) m hm), fun k => ?_⟩
  let fAff : C(Fin (n + 1) → ℝ, RealProjManifold (n + 1)) := ⟨fun v => (rpAffineHomeo n v).1, continuous_subtype_val.comp (rpAffineHomeo n).continuous⟩
  have hfAff_nz : Set.MapsTo fAff (finNonzero (n + 1)) (rpOpenV0 n) := fun v hv => (rpAffineHomeo_mem_V0 n v).mp hv
  have hAff_class : topRelCohomologyMap fAff hfAff_nz (n + 1) (rpTopRelClass n) = finRealThomClass (n + 1) :=
    (show ∀ u, topRelCohomologyMap fAff hfAff_nz (n + 1) u = rpExcisionEquiv n (n + 1) u from fun u => Quotient.inductionOn' u fun _ => rfl) (rpTopRelClass n) |>.trans ((rpExcisionEquiv n (n + 1)).apply_symm_apply _)
  have hcompat : ∀ x : topCohomology U k, rpProdExcisionEquiv U n (k + (n + 1)) (cupRelRight _ _ (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) k x)
      (topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (rpProd_snd_mapsTo U n) (n + 1) (rpTopRelClass n))) = trivialBundleThomIso U (n + 1) k x := fun x => by
    let fU : C(U × (Fin (n + 1) → ℝ), U × RealProjManifold (n + 1)) := ⟨fun p => (p.1, fAff p.2), continuous_fst.prodMk (fAff.continuous.comp continuous_snd)⟩
    have hfU_nz : Set.MapsTo fU (Set.univ ×ˢ finNonzero (n + 1)) (Set.univ ×ˢ rpOpenV0 n) := fun p hp => ⟨trivial, hfAff_nz (Set.mem_prod.mp hp).2⟩
    rw [(show ∀ u, rpProdExcisionEquiv U n (k + (n + 1)) u = topRelCohomologyMap fU hfU_nz (k + (n + 1)) u from fun u => Quotient.inductionOn' u fun _ => rfl),
      topRelCohomologyMap_cupRelRight, topCohomologyMap_comp_eq_t (h := ⟨Prod.fst, continuous_fst⟩) (fun _ => rfl),
      topRelCohomologyMap_comp_eq_t (f := fU) (g := ⟨Prod.snd, continuous_snd⟩) (h := fAff.comp ⟨Prod.snd, continuous_snd⟩) (hf := hfU_nz) (hg := rpProd_snd_mapsTo U n) (hh := fun _ h => hfAff_nz (Set.mem_prod.mp h).2) (fun _ => rfl),
      ← topRelCohomologyMap_comp_eq_t (f := ⟨Prod.snd, continuous_snd⟩) (g := fAff) (hf := fun _ h => (Set.mem_prod.mp h).2) (hg := hfAff_nz) (hh := fun _ h => hfAff_nz (Set.mem_prod.mp h).2) (fun _ => rfl), hAff_class]; rfl
  exact (Function.Bijective.of_comp_iff' (rpProdExcisionEquiv U n (k + (n + 1))).bijective _).mp (by rw [show (rpProdExcisionEquiv U n (k + (n + 1))) ∘ _ = trivialBundleThomIso U (n + 1) k from funext hcompat]; exact (trivialBundleThomIso U (n + 1) k).bijective)

private def rpTailVec (n : ℕ) (x : SmoothSphere (n + 1)) : EuclideanSpace ℝ (Fin (n + 1)) := WithLp.toLp 2 fun j : Fin (n + 1) => x.1 j.succ

private lemma rpTailVec_pos (n : ℕ) (x : ↥(rpProj (n + 1) ⁻¹' rpOpenV0 n)) : 0 < ‖rpTailVec n x.1‖ :=
  norm_pos_iff.mpr fun h0 => x.2 <| by
    have ht : ∀ j : Fin (n + 1), x.1.1 j.succ = 0 := fun j => congrArg (fun w : EuclideanSpace ℝ (Fin (n + 1)) => w j) h0
    have hsq : (x.1.1 0) ^ 2 = 1 := by have h1 := congrArg (· ^ 2) (by rw [← dist_zero_right]; exact Metric.mem_sphere.mp x.1.2 : ‖x.1.1‖ = 1); rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ] at h1; simpa [ht, pow_two] using h1
    rcases sq_eq_one_iff.mp hsq with h1 | h1
    · exact rpProj_eq_iff.mpr (Or.inl (Subtype.ext (PiLp.ext fun i => Fin.cases (by simp [smoothSphereBasepoint, h1]) (fun j => by rw [ht j]; simp [smoothSphereBasepoint]) i)))
    · exact rpProj_eq_iff.mpr (Or.inr (Subtype.ext (PiLp.ext fun i => Fin.cases (by simp [smoothSphereBasepoint, h1]) (fun j => by rw [ht j]; simp [smoothSphereBasepoint]) i)))

/-- Deformation retraction `U × V₀ ≃ U × ℝℙ^n` inducing `H^m(U × V₀) ≃ₗ H^m(U × ℝℙ^n)`. -/
private lemma rpProdV0Incl_bijective (U : Type) [TopologicalSpace U] (n m : ℕ) :
    Function.Bijective (Mod2CapProduct.cohomologyMap (topSSetMap
      (⟨fun p : U × RealProjManifold n => (p.1, ⟨rpConsIncl n p.2, rpConsIncl_mem_V0 n p.2⟩),
        continuous_fst.prodMk (((rpConsIncl n).continuous.comp continuous_snd).subtype_mk _)⟩ :
        C(U × RealProjManifold n, U × ↥(rpOpenV0 n)))) m) := by
  let qV : ↥(rpProj (n + 1) ⁻¹' rpOpenV0 n) → ↥(rpOpenV0 n) := fun x => ⟨rpProj (n + 1) x.1, x.2⟩
  have hqV_quot : IsQuotientMap qV := rpProj_sub_isQuotientMap n (isOpen_rpOpenV0 n)
  have hqV_surj : Surjective qV := hqV_quot.surjective
  have htail_cont : Continuous (fun x : ↥(rpProj (n + 1) ⁻¹' rpOpenV0 n) => rpTailVec n x.1) :=
    (EuclideanSpace.equiv (Fin (n + 1)) ℝ).symm.continuous.comp <|
      continuous_pi fun j : Fin (n + 1) => (EuclideanSpace.proj j.succ).continuous.comp (continuous_subtype_val.comp continuous_subtype_val)
  let rSph (x : ↥(rpProj (n + 1) ⁻¹' rpOpenV0 n)) : SmoothSphere n :=
    ⟨‖rpTailVec n x.1‖⁻¹ • rpTailVec n x.1, by rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (rpTailVec_pos n x).ne']⟩
  have hrSph_cont : Continuous rSph := (((continuous_norm.comp htail_cont).inv₀ fun x => (rpTailVec_pos n x).ne').smul htail_cont).subtype_mk _
  let r0 : C(↥(rpOpenV0 n), RealProjManifold n) := ⟨fun p => rpProj n (rSph (Classical.choose (hqV_surj p))), by
    rw [hqV_quot.continuous_iff]; refine ((continuous_rpProj n).comp hrSph_cont).congr fun x => ?_
    set y : ↥(rpProj (n + 1) ⁻¹' rpOpenV0 n) := Classical.choose (hqV_surj (qV x))
    rcases rpProj_eq_iff.mp (congrArg Subtype.val (Classical.choose_spec (hqV_surj (qV x)))) with h | h
    · exact congrArg (fun z => rpProj n (rSph z)) (Subtype.ext h).symm
    · apply rpProj_eq_iff.mpr; right; apply Subtype.ext
      have hneg : rpTailVec n y.1 = -rpTailVec n x.1 := PiLp.ext fun j => by simpa [rpTailVec] using congrArg (fun s : SmoothSphere (n + 1) => s.1 j.succ) h
      change ‖rpTailVec n x.1‖⁻¹ • rpTailVec n x.1 = -(‖rpTailVec n y.1‖⁻¹ • rpTailVec n y.1); rw [hneg, norm_neg, smul_neg, neg_neg]⟩
  let ιV : C(U × RealProjManifold n, U × ↥(rpOpenV0 n)) := ⟨fun p => (p.1, ⟨rpConsIncl n p.2, rpConsIncl_mem_V0 n p.2⟩), continuous_fst.prodMk (((rpConsIncl n).continuous.comp continuous_snd).subtype_mk _)⟩
  let rU : C(U × ↥(rpOpenV0 n), U × RealProjManifold n) := ⟨fun p => (p.1, r0 p.2), continuous_fst.prodMk (r0.continuous.comp continuous_snd)⟩
  have hri : ∀ p : U × RealProjManifold n, rU (ιV p) = p := fun ⟨_, q⟩ => Prod.ext rfl <| by
    obtain ⟨z, rfl⟩ := Quotient.mk_surjective q
    set y : ↥(rpProj (n + 1) ⁻¹' rpOpenV0 n) := Classical.choose (hqV_surj ⟨rpConsIncl n (rpProj n z), rpConsIncl_mem_V0 n (rpProj n z)⟩)
    rcases rpProj_eq_iff.mp (congrArg Subtype.val (Classical.choose_spec (hqV_surj ⟨rpConsIncl n (rpProj n z), rpConsIncl_mem_V0 n (rpProj n z)⟩))) with h | h
    · have hw : rpTailVec n y.1 = z.1 := PiLp.ext fun j => by simpa [rpTailVec] using congrArg (fun s : SmoothSphere (n + 1) => s.1 j.succ) h
      apply rpProj_eq_iff.mpr; left; apply Subtype.ext; change ‖rpTailVec n y.1‖⁻¹ • rpTailVec n y.1 = z.1; rw [hw, show ‖z.1‖ = 1 by rw [← dist_zero_right]; exact Metric.mem_sphere.mp z.2, inv_one, one_smul]
    · have hw : rpTailVec n y.1 = -z.1 := PiLp.ext fun j => by simpa [rpTailVec] using congrArg (fun s : SmoothSphere (n + 1) => s.1 j.succ) h
      apply rpProj_eq_iff.mpr; right; apply Subtype.ext; change ‖rpTailVec n y.1‖⁻¹ • rpTailVec n y.1 = -z.1; rw [hw, norm_neg, show ‖z.1‖ = 1 by rw [← dist_zero_right]; exact Metric.mem_sphere.mp z.2, inv_one, one_smul]
  let hVec (s : unitInterval) (x : ↥(rpProj (n + 1) ⁻¹' rpOpenV0 n)) : EuclideanSpace ℝ (Fin (n + 2)) :=
    WithLp.toLp 2 (Fin.cons (α := fun _ => ℝ) ((1 - (s : ℝ)) * x.1.1 0) fun j => x.1.1 j.succ)
  have hh_pos : ∀ s x, 0 < ‖hVec s x‖ := fun s x => norm_pos_iff.mpr fun h0 => (rpTailVec_pos n x).ne' (norm_eq_zero.mpr (PiLp.ext fun j => by
    simpa [hVec, rpTailVec] using congrArg (fun w : EuclideanSpace ℝ (Fin (n + 2)) => w j.succ) h0))
  let hSph (s : unitInterval) (x : ↥(rpProj (n + 1) ⁻¹' rpOpenV0 n)) : SmoothSphere (n + 1) :=
    ⟨‖hVec s x‖⁻¹ • hVec s x, by rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)), inv_mul_cancel₀ (hh_pos s x).ne']⟩
  have hh_mem : ∀ s x, rpProj (n + 1) (hSph s x) ∈ rpOpenV0 n := fun s x hbp => (rpTailVec_pos n x).ne' (norm_eq_zero.mpr (PiLp.ext fun j => by
    rcases rpProj_eq_iff.mp hbp with h | h <;> have hj := congrArg (fun y : SmoothSphere (n + 1) => y.1 j.succ) h
    · change ‖hVec s x‖⁻¹ * x.1.1 j.succ = 0 at hj; exact (mul_eq_zero.mp hj).resolve_left (inv_ne_zero (hh_pos s x).ne')
    · change ‖hVec s x‖⁻¹ * x.1.1 j.succ = -(0 : ℝ) at hj; rw [neg_zero] at hj; exact (mul_eq_zero.mp hj).resolve_left (inv_ne_zero (hh_pos s x).ne')))
  have hhVec_cont : Continuous fun sx : unitInterval × ↥(rpProj (n + 1) ⁻¹' rpOpenV0 n) => hVec sx.1 sx.2 :=
    (EuclideanSpace.equiv (Fin (n + 2)) ℝ).symm.continuous.comp <| continuous_pi fun i =>
      Fin.cases ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).mul ((EuclideanSpace.proj (0 : Fin (n + 2))).continuous.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))))
        (fun j => (EuclideanSpace.proj j.succ).continuous.comp (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd))) i
  let H_raw : unitInterval × ↥(rpProj (n + 1) ⁻¹' rpOpenV0 n) → ↥(rpOpenV0 n) := fun sx => ⟨rpProj (n + 1) (hSph sx.1 sx.2), hh_mem sx.1 sx.2⟩
  have hH_raw_cont : Continuous H_raw := ((continuous_rpProj (n + 1)).comp ((((continuous_norm.comp hhVec_cont).inv₀ fun sx => (hh_pos sx.1 sx.2).ne').smul hhVec_cont).subtype_mk _)).subtype_mk _
  have hq_prod : IsQuotientMap (Prod.map (id : unitInterval → unitInterval) qV) :=
    (IsOpenMap.id.prodMap (rpProj_sub_isOpenMap n (isOpen_rpOpenV0 n))).isQuotientMap (continuous_id.prodMap hqV_quot.continuous) (surjective_id.prodMap hqV_surj)
  let H0 : ContinuousMap.Homotopy (ContinuousMap.id ↥(rpOpenV0 n))
      ⟨fun p => ⟨rpConsIncl n (r0 p), rpConsIncl_mem_V0 n (r0 p)⟩, ((rpConsIncl n).continuous.comp r0.continuous).subtype_mk _⟩ :=
    { toFun := fun sp => H_raw (sp.1, Classical.choose (hqV_surj sp.2))
      continuous_toFun := by
        rw [hq_prod.continuous_iff]; refine hH_raw_cont.congr fun ⟨s, x⟩ => Subtype.ext ?_
        set y : ↥(rpProj (n + 1) ⁻¹' rpOpenV0 n) := Classical.choose (hqV_surj (qV x))
        rcases rpProj_eq_iff.mp (congrArg Subtype.val (Classical.choose_spec (hqV_surj (qV x)))) with h | h
        · exact congrArg (fun z => (H_raw (s, z)).1) (Subtype.ext h).symm
        · apply rpProj_eq_iff.mpr; right; apply Subtype.ext
          have hneg : hVec s y = -hVec s x := PiLp.ext fun i => by have h1 : y.1.1 = -x.1.1 := congrArg Subtype.val h; exact Fin.cases (by simp [hVec, h1]) (fun j => by simp [hVec, h1]) i
          change ‖hVec s x‖⁻¹ • hVec s x = -(‖hVec s y‖⁻¹ • hVec s y); rw [hneg, norm_neg, smul_neg, neg_neg]
      map_zero_left := fun p => Subtype.ext <| by
        set x : ↥(rpProj (n + 1) ⁻¹' rpOpenV0 n) := Classical.choose (hqV_surj p)
        have hv : hVec 0 x = x.1.1 := PiLp.ext fun i => Fin.cases (by simp [hVec]) (fun _ => rfl) i
        exact (congrArg (rpProj (n + 1)) (Subtype.ext (by change ‖hVec 0 x‖⁻¹ • hVec 0 x = x.1.1; rw [hv, show ‖x.1.1‖ = 1 by rw [← dist_zero_right]; exact Metric.mem_sphere.mp x.1.2, inv_one, one_smul]))).trans
          (congrArg Subtype.val (Classical.choose_spec (hqV_surj p)))
      map_one_left := fun p => Subtype.ext <| by
        set x : ↥(rpProj (n + 1) ⁻¹' rpOpenV0 n) := Classical.choose (hqV_surj p)
        have hnw : ‖hVec 1 x‖ = ‖rpTailVec n x.1‖ := by
          have hsq : ‖hVec 1 x‖ ^ 2 = ‖rpTailVec n x.1‖ ^ 2 := by rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_succ]; simp [hVec, rpTailVec]
          nlinarith [norm_nonneg (hVec 1 x), norm_nonneg (rpTailVec n x.1)]
        apply rpProj_eq_iff.mpr; left; apply Subtype.ext; apply PiLp.ext; intro i
        exact Fin.cases (by simp [hSph, hVec]) (fun j => by change ‖hVec 1 x‖⁻¹ * x.1.1 j.succ = ‖rpTailVec n x.1‖⁻¹ * x.1.1 j.succ; rw [hnw]) i }
  let HU : ContinuousMap.Homotopy (ContinuousMap.id (U × ↥(rpOpenV0 n))) (ιV.comp rU) :=
    { toFun := fun ⟨s, u, p⟩ => (u, H0 (s, p)), continuous_toFun := (continuous_fst.comp continuous_snd).prodMk (H0.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
      map_zero_left := fun ⟨_, p⟩ => Prod.ext rfl (H0.map_zero_left p), map_one_left := fun ⟨_, p⟩ => Prod.ext rfl (H0.map_one_left p) }
  exact Function.bijective_iff_has_inverse.mpr ⟨Mod2CapProduct.cohomologyMap (topSSetMap rU) m,
    fun y => (topCohomologyMap_comp_eq_t (h := ιV.comp rU) (fun _ => rfl) m y).trans ((LinearMap.congr_fun (topCohomologyMap_eq_of_homotopy HU m) y).symm.trans (topCohomologyMap_id_t (fun _ => rfl) m y)),
    fun x => (topCohomologyMap_comp_eq_t (h := ContinuousMap.id _) hri m x).trans (topCohomologyMap_id_t (fun _ => rfl) m x)⟩

private def rpSubspaceTopIso (X : Type) [TopologicalSpace X] (A : Set X) :
    ((subspaceSubcomplex X A : (topSSet X).Subcomplex) : SSet.{0}) ≅ topSSet ↥A where
  hom := { app := fun m => TypeCat.ofHom fun σ => ((TopCat.of ↥A).toSSetObjEquiv m).symm ⟨fun t => ⟨((TopCat.of X).toSSetObjEquiv m σ.1) t, σ.2 ⟨t, rfl⟩⟩, ((TopCat.of X).toSSetObjEquiv m σ.1).continuous.subtype_mk _⟩
           naturality := fun _ _ _ => by ext _; apply ((TopCat.of ↥A).toSSetObjEquiv _).injective; exact ContinuousMap.ext fun _ => rfl }
  inv := { app := fun m => TypeCat.ofHom fun τ => ⟨(topSSetMap ⟨Subtype.val, continuous_subtype_val⟩).app m τ, by rintro _ ⟨t, rfl⟩; exact (((TopCat.of ↥A).toSSetObjEquiv m τ) t).2⟩
           naturality := fun _ _ _ => by ext _; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv _).injective; exact ContinuousMap.ext fun _ => rfl }
  hom_inv_id := by ext m _; apply Subtype.ext; apply ((TopCat.of X).toSSetObjEquiv m).injective; exact ContinuousMap.ext fun _ => rfl
  inv_hom_id := by ext m _; apply ((TopCat.of ↥A).toSSetObjEquiv m).injective; exact ContinuousMap.ext fun _ => rfl

private lemma cohomologyMap_subspace_factor {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} (f : C(Y, X)) (fA : C(Y, ↥A)) (hfA : ∀ y, (fA y).1 = f y) (k : ℕ) (z : topCohomology X k) :
    Mod2CapProduct.cohomologyMap (topSSetMap f) k z = Mod2CapProduct.cohomologyMap (topSSetMap fA) k (Mod2CapProduct.cohomologyMap (rpSubspaceTopIso X A).symm.hom k (Mod2CapProduct.cohomologyMap (subspaceSubcomplex X A).ι k z)) :=
  Quotient.inductionOn' z fun α => congrArg (cohomologyMk _ k) (Subtype.ext (funext fun _ => congrArg α.1 (((TopCat.of X).toSSetObjEquiv _).injective (ContinuousMap.ext fun _ => (hfA _).symm))))

private lemma relToAbs_topRelCohomologyMap {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] {A : Set X} {B : Set Y} (f : C(X, Y)) (hf : Set.MapsTo f A B) (k : ℕ) (u : topRelCohomology Y B k) :
    relToAbs (topSSet X) (subspaceSubcomplex X A) k (topRelCohomologyMap f hf k u) = Mod2CapProduct.cohomologyMap (topSSetMap f) k (relToAbs (topSSet Y) (subspaceSubcomplex Y B) k u) :=
  Quotient.inductionOn' u fun _ => rfl

private lemma relToAbs_rpTopRelClass (n : ℕ) : relToAbs (topSSet (RealProjManifold (n + 1))) (subspaceSubcomplex _ (rpOpenV0 n)) (n + 1) (rpTopRelClass n) = rpGenPow (n + 1) (n + 1) := by
  have hne : relToAbs _ _ (n + 1) (rpTopRelClass n) ≠ 0 := by
    intro h0; have hmem : rpTopRelClass n ∈ LinearMap.ker (relToAbs (topSSet (RealProjManifold (n + 1))) (subspaceSubcomplex _ (rpOpenV0 n)) (n + 1)) := h0
    rw [← pairLES_exact_at_rel] at hmem; rcases hmem with ⟨y, hy⟩
    let eIso := rpSubspaceTopIso (RealProjManifold (n + 1)) (rpOpenV0 n)
    let ιV : C(RealProjManifold n, ↥(rpOpenV0 n)) := ⟨fun p => ⟨rpConsIncl n p, rpConsIncl_mem_V0 n p⟩, (rpConsIncl n).continuous.subtype_mk _⟩
    have hι_bij : Function.Bijective (Mod2CapProduct.cohomologyMap (topSSetMap ιV) n) := by
      let e1 : RealProjManifold n ≃ₜ PUnit.{1} × RealProjManifold n := (Homeomorph.punitProd _).symm; let e2 : ↥(rpOpenV0 n) ≃ₜ PUnit.{1} × ↥(rpOpenV0 n) := (Homeomorph.punitProd _).symm
      let ιP : C(PUnit.{1} × RealProjManifold n, PUnit.{1} × ↥(rpOpenV0 n)) := ⟨fun q => (q.1, ιV q.2), continuous_fst.prodMk (ιV.continuous.comp continuous_snd)⟩
      rw [show (Mod2CapProduct.cohomologyMap (topSSetMap ιV) n : _ → _) = topCohomologyHomeomorphEquiv e1 n ∘ Mod2CapProduct.cohomologyMap (topSSetMap ιP) n ∘ (topCohomologyHomeomorphEquiv e2 n).symm from funext fun z => by
        change _ = Mod2CapProduct.cohomologyMap (topSSetMap ⟨e1, e1.continuous⟩) n (Mod2CapProduct.cohomologyMap (topSSetMap ιP) n (Mod2CapProduct.cohomologyMap (topSSetMap ⟨e2.symm, e2.symm.continuous⟩) n z))
        rw [topCohomologyMap_comp_eq_t (h := ⟨fun q : PUnit.{1} × RealProjManifold n => ιV q.2, ιV.continuous.comp continuous_snd⟩) (fun _ => rfl), topCohomologyMap_comp_eq_t (h := ιV) (fun _ => rfl)]]
      exact (topCohomologyHomeomorphEquiv e1 n).bijective.comp ((rpProdV0Incl_bijective PUnit.{1} n n).comp (topCohomologyHomeomorphEquiv e2 n).symm.bijective)
    have hsurj : Function.Surjective (Mod2CapProduct.cohomologyMap (subspaceSubcomplex (RealProjManifold (n + 1)) (rpOpenV0 n)).ι n) := fun z => by
      let c := rpCohomologyEquivZMod2 n n le_rfl (Mod2CapProduct.cohomologyMap (topSSetMap ιV) n (Mod2CapProduct.cohomologyMap eIso.symm.hom n z))
      refine ⟨c • rpGenPow (n + 1) n, (cohomologyMap_bijective_of_iso eIso.symm n).1 (hι_bij.1 ?_)⟩
      rw [← cohomologyMap_subspace_factor (rpConsIncl n) ιV (fun _ => rfl) n, map_smul, ← cupPow1_rpGen, topCohomologyMap_cupPow1, rpConsIncl_pullback_gen, cupPow1_rpGen]
      exact (rpCohomologyEquivZMod2 n n le_rfl).symm_apply_apply _
    rcases hsurj y with ⟨w, rfl⟩
    rw [LinearMap.mem_ker.mp ((pairLES_exact_at_sub (topSSet _) (subspaceSubcomplex _ (rpOpenV0 n)) n) ▸ ⟨w, rfl⟩)] at hy
    exact finRealThomClass_ne_zero (n + 1) (((rpExcisionEquiv n (n + 1)).apply_symm_apply _).symm.trans ((congrArg (rpExcisionEquiv n (n + 1)) hy.symm).trans (map_zero _)))
  let e := rpCohomologyEquivZMod2 (n + 1) (n + 1) le_rfl; apply e.injective; rw [rpCohomologyEquivZMod2_genPow]
  exact (by decide : ∀ a : ZMod 2, a ≠ 0 → a = 1) _ fun h => hne (e.injective (h.trans (map_zero e).symm))

/-! ### 3. Product Mod-2 Real Projective Leray–Hirsch Theorem -/

/-- **Product Mod-2 Real Projective Leray–Hirsch Theorem:** for every topological space `U` and all
`n, m : ℕ`, `realLerayHirschMap pr₁ (pr₂^*(rpGen n)) (n + 1) m` is bijective. -/
theorem realLerayHirschProd_bijective (U : Type) [TopologicalSpace U] (n : ℕ) :
    ∀ m : ℕ, Function.Bijective (realLerayHirschMap
      (⟨Prod.fst, continuous_fst⟩ : C(U × RealProjManifold n, U))
      (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.snd, continuous_snd⟩) 1 (rpGen n)) (n + 1) m) := by
  induction n with
  | zero =>
    intro m; let pr1 : C(U × RealProjManifold 0, U) := ⟨Prod.fst, continuous_fst⟩
    let sec1 : C(U, U × RealProjManifold 0) := ⟨fun u => (u, rpBasepoint 0), continuous_id.prodMk continuous_const⟩
    have huniq : ∀ p : RealProjManifold 0, p = rpBasepoint 0 := fun p => by
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective p
      have hsq : (x.1 0) ^ 2 = 1 := by
        have h := congrArg (· ^ 2) (by rw [← dist_zero_right]; exact Metric.mem_sphere.mp x.2 : ‖x.1‖ = 1); rw [EuclideanSpace.norm_sq_eq] at h; simpa using h
      rcases sq_eq_one_iff.mp hsq with h1 | h1
      · exact rpProj_eq_iff.mpr (Or.inl (Subtype.ext (PiLp.ext fun i => by rw [Fin.eq_zero i]; simp [smoothSphereBasepoint, h1])))
      · exact rpProj_eq_iff.mpr (Or.inr (Subtype.ext (PiLp.ext fun i => by rw [Fin.eq_zero i]; simp [smoothSphereBasepoint, h1])))
    have hpr1_bij : Function.Bijective (Mod2CapProduct.cohomologyMap (topSSetMap pr1) m) :=
      Function.bijective_iff_has_inverse.mpr ⟨Mod2CapProduct.cohomologyMap (topSSetMap sec1) m,
        fun x => (topCohomologyMap_comp_eq_t (h := ContinuousMap.id U) (fun _ => rfl) m x).trans (topCohomologyMap_id_t (fun _ => rfl) m x),
        fun y => (topCohomologyMap_comp_eq_t (h := ContinuousMap.id _) (fun ⟨_, p⟩ => Prod.ext rfl (huniq p).symm) m y).trans (topCohomologyMap_id_t (fun _ => rfl) m y)⟩
    have hdom : ∀ c : RealLerayHirschDom U 1 m, realLerayHirschMap pr1 (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.snd, continuous_snd⟩) 1 (rpGen 0)) 1 m c =
        Mod2CapProduct.cohomologyMap (topSSetMap pr1) m (c ⟨0, Nat.zero_le m⟩) := fun c => by
      have huniv : (Finset.univ : Finset {i : Fin 1 // i.1 ≤ m}) = {⟨0, Nat.zero_le m⟩} := by ext ⟨i, _⟩; simp [Fin.eq_zero i]
      simp only [realLerayHirschMap, LinearMap.coe_mk, AddHom.coe_mk, huniv, Finset.sum_singleton]; exact cup_one_right (topSSet _) _
    have hev_bij : Function.Bijective (fun c : RealLerayHirschDom U 1 m => c ⟨0, Nat.zero_le m⟩) :=
      ⟨fun _ _ h => funext fun ⟨i, hi⟩ => by have : (⟨i, hi⟩ : {i : Fin 1 // i.1 ≤ m}) = ⟨0, Nat.zero_le m⟩ := Subtype.ext (Fin.eq_zero i); rwa [this],
       fun x => ⟨fun ⟨i, _⟩ => topCohomologyCast (congrArg (m - ·) (congrArg Fin.val (Fin.eq_zero i).symm)) x, rfl⟩⟩
    rw [show (realLerayHirschMap pr1 _ 1 m : _ → _) = Mod2CapProduct.cohomologyMap (topSSetMap pr1) m ∘ fun c => c ⟨0, Nat.zero_le m⟩ from funext hdom]
    exact hpr1_bij.comp hev_bij
  | succ n ih =>
    intro m; let X := U × RealProjManifold (n + 1); let A : Set X := Set.univ ×ˢ rpOpenV0 n
    let t_big := Mod2CapProduct.cohomologyMap (topSSetMap (⟨Prod.snd, continuous_snd⟩ : C(X, RealProjManifold (n + 1)))) 1 (rpGen (n + 1))
    let t_sm := Mod2CapProduct.cohomologyMap (topSSetMap (⟨Prod.snd, continuous_snd⟩ : C(U × RealProjManifold n, RealProjManifold n))) 1 (rpGen n)
    let ιX : C(U × RealProjManifold n, X) := ⟨fun p => (p.1, rpConsIncl n p.2), continuous_fst.prodMk ((rpConsIncl n).continuous.comp continuous_snd)⟩
    let ιA : C(U × RealProjManifold n, ↥A) := ⟨fun p => ⟨ιX p, ⟨trivial, rpConsIncl_mem_V0 n p.2⟩⟩, ιX.continuous.subtype_mk _⟩
    let eA : ↥A ≃ₜ U × ↥(rpOpenV0 n) :=
      { toFun := fun ⟨⟨u, p⟩, h⟩ => (u, ⟨p, h.2⟩), invFun := fun ⟨u, ⟨p, h⟩⟩ => ⟨(u, p), ⟨trivial, h⟩⟩, left_inv := fun _ => rfl, right_inv := fun _ => rfl
        continuous_toFun := (continuous_fst.comp continuous_subtype_val).prodMk ((continuous_snd.comp continuous_subtype_val).subtype_mk fun p => p.2.2)
        continuous_invFun := (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk fun p => ⟨trivial, p.2.2⟩ }
    have hιA_bij : ∀ k, Function.Bijective (Mod2CapProduct.cohomologyMap (topSSetMap ιA) k) := fun k => by
      let ιV : C(U × RealProjManifold n, U × ↥(rpOpenV0 n)) := ⟨fun p => (p.1, ⟨rpConsIncl n p.2, rpConsIncl_mem_V0 n p.2⟩), continuous_fst.prodMk (((rpConsIncl n).continuous.comp continuous_snd).subtype_mk _)⟩
      rw [show (Mod2CapProduct.cohomologyMap (topSSetMap ιA) k : _ → _) = Mod2CapProduct.cohomologyMap (topSSetMap ιV) k ∘ (topCohomologyHomeomorphEquiv eA k).symm from
        funext fun z => (topCohomologyMap_comp_eq_t (h := ιA) (fun _ => rfl) k z).symm]
      exact (rpProdV0Incl_bijective U n k).comp (topCohomologyHomeomorphEquiv eA k).symm.bijective
    have ht_pull : Mod2CapProduct.cohomologyMap (topSSetMap ιX) 1 t_big = t_sm :=
      (topCohomologyMap_comp_eq_t (h := (rpConsIncl n).comp ⟨Prod.snd, continuous_snd⟩) (fun _ => rfl) 1 _).trans
        ((topCohomologyMap_comp_eq_t (f := ⟨Prod.snd, continuous_snd⟩) (g := rpConsIncl n) (fun _ => rfl) 1 _).symm.trans
          (congrArg (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.snd, continuous_snd⟩) 1) (rpConsIncl_pullback_gen n)))
    have hιX_lh := realLerayHirsch_pullback_trunc ⟨Prod.fst, continuous_fst⟩ ⟨Prod.fst, continuous_fst⟩ ιX (fun _ => rfl) t_sm t_big ht_pull (n + 1)
    have hι_surj : ∀ k, Function.Surjective (Mod2CapProduct.cohomologyMap (subspaceSubcomplex X A).ι k) := fun k y => by
      rcases (ih k).2 (Mod2CapProduct.cohomologyMap (topSSetMap ιA) k (Mod2CapProduct.cohomologyMap (rpSubspaceTopIso X A).symm.hom k y)) with ⟨c, hc⟩
      refine ⟨realLerayHirschMap ⟨Prod.fst, continuous_fst⟩ t_big (n + 2) k (fun p => if hlt : p.1.1 < n + 1 then c ⟨⟨p.1.1, hlt⟩, p.2⟩ else 0),
        (cohomologyMap_bijective_of_iso (rpSubspaceTopIso X A).symm k).1 ((hιA_bij k).1 ?_)⟩
      rw [← cohomologyMap_subspace_factor ιX ιA (fun _ => rfl) k, hιX_lh k c, hc]
    have hrel_inj : Function.Injective (relToAbs (topSSet X) (subspaceSubcomplex X A) m) := by
      cases m with
      | zero => exact relToAbs_zero_injective _ _
      | succ k => rw [injective_iff_map_eq_zero]; intro z hz; have hz' : z ∈ LinearMap.ker (relToAbs (topSSet X) (subspaceSubcomplex X A) (k + 1)) := hz; rw [← pairLES_exact_at_rel] at hz'; rcases hz' with ⟨y, rfl⟩; rcases hι_surj k y with ⟨w, rfl⟩; exact LinearMap.mem_ker.mp ((pairLES_exact_at_sub (topSSet X) (subspaceSubcomplex X A) k) ▸ ⟨w, rfl⟩)
    have htop_rel_eq : ∀ (x : topCohomology U (m - (n + 1))) (hm : n + 1 ≤ m),
        topCohomologyCast (Nat.sub_add_cancel hm) (cup (topSSet X) (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) (m - (n + 1)) x) (cupPow1 t_big (n + 1))) =
        relToAbs (topSSet X) (subspaceSubcomplex X A) m (relCohomologyCast (topSSet X) (subspaceSubcomplex X A) (Nat.sub_add_cancel hm)
          (cupRelRight (topSSet X) (subspaceSubcomplex X A) (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) (m - (n + 1)) x)
            (topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (rpProd_snd_mapsTo U n) (n + 1) (rpTopRelClass n)))) := fun x hm => by
      have h1 : relToAbs (topSSet X) (subspaceSubcomplex X A) (n + 1) (topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (rpProd_snd_mapsTo U n) (n + 1) (rpTopRelClass n)) = cupPow1 t_big (n + 1) := by
        rw [relToAbs_topRelCohomologyMap (⟨Prod.snd, continuous_snd⟩ : C(X, RealProjManifold (n + 1))) (rpProd_snd_mapsTo U n) (n + 1) (rpTopRelClass n),
          relToAbs_rpTopRelClass, ← cupPow1_rpGen, topCohomologyMap_cupPow1]
      have hcast : ∀ {a b : ℕ} (h : a = b) (u : topRelCohomology X A a), topCohomologyCast h (relToAbs (topSSet X) (subspaceSubcomplex X A) a u) =
          relToAbs (topSSet X) (subspaceSubcomplex X A) b (relCohomologyCast (topSSet X) (subspaceSubcomplex X A) h u) := by rintro _ _ rfl _; rfl
      rw [← hcast, relToAbs_cupRelRight, h1]
    have hsplit := realLerayHirsch_split_top ⟨Prod.fst, continuous_fst⟩ t_big (n + 1) m
    have htop_van : ∀ (x : topCohomology U (m - (n + 1))) (hm : n + 1 ≤ m),
        Mod2CapProduct.cohomologyMap (topSSetMap ιX) m (topCohomologyCast (Nat.sub_add_cancel hm)
          (cup (topSSet X) (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) (m - (n + 1)) x) (cupPow1 t_big (n + 1)))) = 0 := fun x hm => by
      rw [htop_rel_eq x hm, cohomologyMap_subspace_factor ιX ιA (fun _ => rfl) m]
      have h0 : ∀ u, Mod2CapProduct.cohomologyMap (subspaceSubcomplex X A).ι m (relToAbs (topSSet X) (subspaceSubcomplex X A) m u) = 0 :=
        fun u => LinearMap.mem_ker.mp ((pairLES_exact_at_abs (topSSet X) (subspaceSubcomplex X A) m) ▸ ⟨u, rfl⟩)
      rw [h0, LinearMap.map_zero, LinearMap.map_zero]
    constructor
    · rw [injective_iff_map_eq_zero]; intro c hc
      have hι0 : Mod2CapProduct.cohomologyMap (topSSetMap ιX) m (realLerayHirschMap ⟨Prod.fst, continuous_fst⟩ t_big (n + 2) m c) = 0 := by rw [hc, LinearMap.map_zero]
      rw [hsplit c, map_add, show Mod2CapProduct.cohomologyMap (topSSetMap ιX) m (if hm : n + 1 ≤ m then _ else 0) = 0 from by split_ifs with hm; exact htop_van _ hm; exact LinearMap.map_zero _, add_zero] at hι0
      let rest : RealLerayHirschDom U (n + 1) m := fun ⟨i, hi⟩ => c ⟨i.castSucc, hi⟩
      have hrest_eq : (fun p => if p.1.1 < n + 1 then c p else 0) = (fun p => if hlt : p.1.1 < n + 1 then rest ⟨⟨p.1.1, hlt⟩, p.2⟩ else 0) :=
        funext fun ⟨i, hi⟩ => by
          by_cases hlt : i.1 < n + 1
          · obtain ⟨j, rfl⟩ : ∃ j : Fin (n + 1), j.castSucc = i := ⟨⟨i.1, hlt⟩, Fin.ext rfl⟩
            have hL : (if j.1 < n + 1 then c ⟨j.castSucc, hi⟩ else 0) = c ⟨j.castSucc, hi⟩ := if_pos hlt
            have hR : (if h : j.1 < n + 1 then rest ⟨⟨j.1, h⟩, hi⟩ else 0) = c ⟨j.castSucc, hi⟩ := dif_pos hlt
            exact hL.trans hR.symm
          · have hL : (if i.1 < n + 1 then c ⟨i, hi⟩ else (0 : topCohomology U (m - i.1))) = 0 := if_neg hlt
            have hR : (if h : i.1 < n + 1 then rest ⟨⟨i.1, h⟩, hi⟩ else (0 : topCohomology U (m - i.1))) = 0 := dif_neg hlt
            exact hL.trans hR.symm
      rw [hrest_eq, hιX_lh m rest] at hι0
      have hrest0 : rest = 0 := (ih m).1 (hι0.trans (LinearMap.map_zero _).symm)
      have hlow0 : ∀ (i : Fin (n + 2)) (hi : i.1 ≤ m), i.1 < n + 1 → c ⟨i, hi⟩ = 0 := fun i hi hlt => by
        obtain ⟨j, rfl⟩ : ∃ j : Fin (n + 1), j.castSucc = i := ⟨⟨i.1, hlt⟩, Fin.ext rfl⟩
        exact congrFun hrest0 ⟨j, hi⟩
      have h0dom : (fun p => if p.1.1 < n + 1 then c p else 0) = (0 : RealLerayHirschDom U (n + 2) m) := funext fun ⟨i, hi⟩ => by
        change (if i.1 < n + 1 then c ⟨i, hi⟩ else (0 : topCohomology U (m - i.1))) = 0
        by_cases hlt : i.1 < n + 1
        · exact (if_pos hlt).trans (hlow0 i hi hlt)
        · exact if_neg hlt
      have htop_zero : (if hm : n + 1 ≤ m then topCohomologyCast (Nat.sub_add_cancel hm) (cup (topSSet X)
          (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) (m - (n + 1)) (c ⟨Fin.last (n + 1), hm⟩)) (cupPow1 t_big (n + 1))) else 0) = 0 :=
        (zero_add _).symm.trans ((congrArg (· + _) ((congrArg (realLerayHirschMap ⟨Prod.fst, continuous_fst⟩ t_big (n + 2) m) h0dom).trans (LinearMap.map_zero _)).symm).trans ((hsplit c).symm.trans hc))
      funext ⟨i, hi⟩; by_cases hlt : i.1 < n + 1
      · exact hlow0 i hi hlt
      · have hil : i = Fin.last (n + 1) := Fin.ext (by have := i.2; simp; omega); subst hil
        have hi' : n + 1 ≤ m := by simpa using hi
        have hc' := ((dif_pos hi').symm.trans htop_zero)
        rw [htop_rel_eq _ hi'] at hc'
        have h0' : cupRelRight (topSSet X) (subspaceSubcomplex X A)
            (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) (m - (n + 1)) (c ⟨Fin.last (n + 1), hi'⟩))
            (topRelCohomologyMap ⟨Prod.snd, continuous_snd⟩ (rpProd_snd_mapsTo U n) (n + 1) (rpTopRelClass n)) = 0 :=
          (relCohomologyCast (topSSet X) (subspaceSubcomplex X A) (Nat.sub_add_cancel hi)).injective
            ((hrel_inj (hc'.trans (LinearMap.map_zero _).symm)).trans (LinearEquiv.map_zero _).symm)
        exact ((rpProdExcision_cup_bijective U n).2 (m - (n + 1))).1
          (h0'.trans (by change 0 = cupRelRight _ _ (Mod2CapProduct.cohomologyMap _ _ 0) _; rw [LinearMap.map_zero, LinearMap.map_zero, LinearMap.zero_apply]))
    · intro y; rcases (ih m).2 (Mod2CapProduct.cohomologyMap (topSSetMap ιX) m y) with ⟨c_low, hc_low⟩
      let c0 : RealLerayHirschDom U (n + 2) m := fun p => if hlt : p.1.1 < n + 1 then c_low ⟨⟨p.1.1, hlt⟩, p.2⟩ else 0
      let y' := y - realLerayHirschMap ⟨Prod.fst, continuous_fst⟩ t_big (n + 2) m c0
      have hy'_ι : Mod2CapProduct.cohomologyMap (topSSetMap ιX) m y' = 0 := by rw [map_sub, hιX_lh m c_low, hc_low, sub_self]
      rw [cohomologyMap_subspace_factor ιX ιA (fun _ => rfl) m] at hy'_ι
      have hmem : y' ∈ LinearMap.ker (Mod2CapProduct.cohomologyMap (subspaceSubcomplex X A).ι m) :=
        (cohomologyMap_bijective_of_iso (rpSubspaceTopIso X A).symm m).1
          (((hιA_bij m).1 (hy'_ι.trans (LinearMap.map_zero _).symm)).trans (LinearMap.map_zero _).symm)
      rw [← pairLES_exact_at_abs] at hmem; rcases hmem with ⟨u, hu⟩
      by_cases hm : n + 1 ≤ m
      · rcases ((rpProdExcision_cup_bijective U n).2 (m - (n + 1))).2 (relCohomologyCast (topSSet X) (subspaceSubcomplex X A) (Nat.sub_add_cancel hm).symm u) with ⟨x_top, hx_top⟩
        let c_full : RealLerayHirschDom U (n + 2) m := fun p => if hlt : p.1.1 < n + 1 then c_low ⟨⟨p.1.1, hlt⟩, p.2⟩ else topCohomologyCast (congrArg (m - ·) (show n + 1 = p.1.1 by have := p.1.2; omega)) x_top
        have hlow_eq : (fun p => if p.1.1 < n + 1 then c_full p else 0) = c0 := funext fun ⟨i, hi⟩ => by
          by_cases hlt : i.1 < n + 1
          · have hL : (if i.1 < n + 1 then c_full ⟨i, hi⟩ else 0) = c_full ⟨i, hi⟩ := if_pos hlt
            have hM : c_full ⟨i, hi⟩ = c_low ⟨⟨i.1, hlt⟩, hi⟩ := dif_pos hlt
            have hR : c0 ⟨i, hi⟩ = c_low ⟨⟨i.1, hlt⟩, hi⟩ := dif_pos hlt
            exact (hL.trans hM).trans hR.symm
          · have hL : (if i.1 < n + 1 then c_full ⟨i, hi⟩ else 0) = 0 := if_neg hlt
            have hR : c0 ⟨i, hi⟩ = 0 := dif_neg hlt
            exact hL.trans hR.symm
        have htop_eq : c_full ⟨Fin.last (n + 1), hm⟩ = x_top :=
          (dif_neg (Nat.lt_irrefl (n + 1))).trans (topCohomologyCast_rfl x_top)
        refine ⟨c_full, ?_⟩
        rw [hsplit c_full, hlow_eq, dif_pos hm, htop_eq, htop_rel_eq x_top hm]
        refine (congrArg (fun z => realLerayHirschMap ⟨Prod.fst, continuous_fst⟩ t_big (n + 2) m c0 + relToAbs _ _ m (relCohomologyCast _ _ (Nat.sub_add_cancel hm) z)) hx_top).trans ?_
        rw [relCohomologyCast_cancel, hu]; exact add_sub_cancel _ _
      · have := (rpProdExcision_cup_bijective U n).1 m (Nat.lt_of_not_ge hm); rw [Subsingleton.elim u 0, LinearMap.map_zero] at hu
        have h1 : realLerayHirschMap ⟨Prod.fst, continuous_fst⟩ t_big (n + 2) m c0 + y' = y := add_sub_cancel _ _; rw [← hu, add_zero] at h1; exact ⟨c0, h1⟩

/-- Concrete non-vacuous sanity check: `realLerayHirschProd_bijective` on `ℝℙ¹ × ℝℙ¹` in degree `1`. -/
theorem realLerayHirschProd_rp1_sanity :
    Function.Bijective (realLerayHirschMap
      (⟨Prod.fst, continuous_fst⟩ : C(RealProjManifold 1 × RealProjManifold 1, RealProjManifold 1))
      (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.snd, continuous_snd⟩) 1 (rpGen 1)) 2 1) :=
  realLerayHirschProd_bijective (RealProjManifold 1) 1 1

end SymmetryPhysics.Topology.GeometricBordism.ThomCohomology
