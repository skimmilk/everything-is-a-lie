/-
Copyright (c) 2026 William DeGraaf. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.Algebra.Polynomial.Basic
import SymmetryPhysics.Topology.GeometricBordism.SpinBordism1D.SpinRegularRepBundle
import SymmetryPhysics.Topology.GeometricBordism.Mod2Cohomology.RealProjProdLerayHirsch

/-!
# Dickson Invariant Pullbacks and Non-Vanishing of `w₄, w₆, w₇` on `BSpin`

Computes the mod-2 cohomology pullback of the tautological `Spin(k)` bundle along the
regular-representation classifying map `spinDicksonMap : (ℝℙ⁴)³ → BSpin(k, k * 125, m)`:

1. **`segreRP_pullback_rpGen`:** proves `(segreRP b)^*(x₁₂₄) = ∑ r, (if b r then 1 else 0) • pr_r^*(x₄)`
   in `H¹((ℝℙ⁴)³; 𝔽₂)` via `realLerayHirschProd_bijective` and coordinate-axis restriction.
2. **`spinDicksonMap_pullback_swClass`:** identifies `(spinDicksonMap hk m)^*(w_n(γ_Spin))` with
   `evalRP 3 4 (dicksonPoly n)` using `splitMap_pullback_swClass_eq_esymm`.
3. **`bSpin_swClass_4_6_7_ne_zero`:** proves `dicksonPoly 4, 6, 7 ≠ 0` of individual degree `≤ 4`
   and deduces via `rpPi_mvPoly_eval_injective` that `w₄, w₆, w₇` of
   `(spinStructure k (k * 125) m).tautBundle` are all nonzero for every `k ≥ 8` and `m : ℕ`.
-/

noncomputable section

open CategoryTheory Matrix Opposite Simplicial FiberBundle Topology Metric Set Function
open scoped BigOperators RealInnerProductSpace

namespace SymmetryPhysics.Topology.GeometricBordism.SpinLowerBound

open SymmetryPhysics.Topology.GeometricBordism.Generators
open SymmetryPhysics.Topology.GeometricBordism.GrassmannianCohomology
open SymmetryPhysics.Topology.GeometricBordism.Mod2CapProduct
open SymmetryPhysics.Topology.GeometricBordism.Mod2CohomologyRing
open SymmetryPhysics.Topology.GeometricBordism.PoincareDuality
open SymmetryPhysics.Topology.GeometricBordism.Tangential
open SymmetryPhysics.Topology.GeometricBordism.Thom
open SymmetryPhysics.Topology.GeometricBordism.ThomCohomology

/-! ### 1. `H¹` Pullback of the Triple Segre Map `(ℝℙ⁴)³ → ℝℙ¹²⁴` -/

private def prodRP3QuotEquiv : (Fin 3 → RealProjManifold 4) ≃ₜ
    (RealProjManifold 4 × RealProjManifold 4) × RealProjManifold 4 where
  toFun p := ((p 0, p 1), p 2)
  invFun q := ![q.1.1, q.1.2, q.2]
  left_inv p := funext fun i => by fin_cases i <;> rfl
  right_inv _ := rfl
  continuous_toFun := ((continuous_apply 0).prodMk (continuous_apply 1)).prodMk (continuous_apply 2)
  continuous_invFun := continuous_pi fun i => by
    fin_cases i
    · exact continuous_fst.comp continuous_fst
    · exact continuous_snd.comp continuous_fst
    · exact continuous_snd

private def coordEmbedVec (ι : Fin 5 ↪ Fin 125) :
    EuclideanSpace ℝ (Fin 5) →ₗ[ℝ] EuclideanSpace ℝ (Fin 125) where
  toFun v := (EuclideanSpace.equiv (Fin 125) ℝ).symm fun j =>
    if h : ∃ a : Fin 5, ι a = j then v (Classical.choose h) else 0
  map_add' u v := PiLp.ext fun j => by
    change (if h : ∃ a : Fin 5, ι a = j then (u + v) (Classical.choose h) else 0) =
      (if h : ∃ a : Fin 5, ι a = j then u (Classical.choose h) else 0) +
      (if h : ∃ a : Fin 5, ι a = j then v (Classical.choose h) else 0)
    by_cases h : ∃ a : Fin 5, ι a = j <;> simp [h]
  map_smul' c v := PiLp.ext fun j => by
    change (if h : ∃ a : Fin 5, ι a = j then (c • v) (Classical.choose h) else 0) =
      c * (if h : ∃ a : Fin 5, ι a = j then v (Classical.choose h) else 0)
    by_cases h : ∃ a : Fin 5, ι a = j <;> simp [h]

private lemma coordEmbedVec_norm_sq (ι : Fin 5 ↪ Fin 125) (v : EuclideanSpace ℝ (Fin 5)) :
    ∑ j : Fin 125, (coordEmbedVec ι v j) ^ 2 = ∑ a : Fin 5, (v a) ^ 2 := by
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι)) (fun j _ hj => by
    have hnot : ¬ ∃ a : Fin 5, ι a = j := fun ⟨a, ha⟩ => hj (Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ha⟩)
    change (if h : ∃ a : Fin 5, ι a = j then v (Classical.choose h) else 0) ^ 2 = 0
    simp [hnot])]
  rw [Finset.sum_image (fun _ _ _ _ h => ι.injective h)]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hex : ∃ b : Fin 5, ι b = ι a := ⟨a, rfl⟩
  have hc : Classical.choose hex = a := ι.injective (Classical.choose_spec hex)
  change (if h : ∃ b : Fin 5, ι b = ι a then v (Classical.choose h) else 0) ^ 2 = (v a) ^ 2
  rw [dif_pos hex, hc]

private lemma rpEmbed_pullback_gen (ι : Fin 5 ↪ Fin 125) (f : C(RealProjManifold 4, RealProjManifold 124))
    (hf : ∀ x : SmoothSphere 4, f (rpProj 4 x) = rpProj 124
      ⟨coordEmbedVec ι x.1, by
        rw [mem_sphere_zero_iff_norm]
        have hx : ∑ a : Fin 5, (x.1 a) ^ 2 = 1 := by
          have h := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp x.2)
          rw [EuclideanSpace.norm_sq_eq] at h; simpa [sq] using h
        have hsq : ‖coordEmbedVec ι x.1‖ ^ 2 = 1 := by
          rw [EuclideanSpace.norm_sq_eq]; simpa [sq] using (coordEmbedVec_norm_sq ι x.1).trans hx
        nlinarith [norm_nonneg (coordEmbedVec ι x.1)]⟩) :
    Mod2CapProduct.cohomologyMap (topSSetMap f) 1 (rpGen 124) = rpGen 4 := by
  have hpush_cont : Continuous (coordEmbedVec ι) :=
    (EuclideanSpace.equiv (Fin 125) ℝ).symm.continuous.comp <| continuous_pi fun j => by
      by_cases h : ∃ a : Fin 5, ι a = j
      · simpa [coordEmbedVec, h] using (EuclideanSpace.proj (Classical.choose h)).continuous
      · simpa [coordEmbedVec, h] using (continuous_const : Continuous (fun _ : EuclideanSpace ℝ (Fin 5) => (0 : ℝ)))
  have hpush_inj : Function.Injective (coordEmbedVec ι) := fun u v huv => PiLp.ext fun a => by
    have h := congrArg (fun w : EuclideanSpace ℝ (Fin 125) => w (ι a)) huv
    have hex : ∃ b : Fin 5, ι b = ι a := ⟨a, rfl⟩
    have hc : Classical.choose hex = a := ι.injective (Classical.choose_spec hex)
    change (if h : ∃ b : Fin 5, ι b = ι a then u (Classical.choose h) else 0) =
      (if h : ∃ b : Fin 5, ι b = ι a then v (Classical.choose h) else 0) at h
    rwa [dif_pos hex, dif_pos hex, hc] at h
  have hmem : ∀ (p : RealProjManifold 4) (v : TautLineFiber 4 p),
      (realProjHomeomorphGrassmannian 124 (f p)).1 *ᵥ (coordEmbedVec ι v.1) = coordEmbedVec ι v.1 := fun p v => by
    have hp : ∃ x : SmoothSphere 4, rpProj 4 x = p := Quotient.mk_surjective p
    obtain ⟨x, rfl⟩ := hp
    have hv : (realProjHomeomorphGrassmannian 4 (rpProj 4 x)).1 *ᵥ v.1 = v.1 := v.2
    have hx_sub : ∃ c : ℝ, v.1 = c • x.1 := by
      refine ⟨∑ b : Fin 5, x.1 b * v.1 b, PiLp.ext fun a => ?_⟩
      have ha := congrFun hv a
      change (∑ b : Fin 5, (x.1 a * x.1 b) * v.1 b) = v.1 a at ha
      rw [← ha]; simp only [PiLp.smul_apply, smul_eq_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    rcases hx_sub with ⟨c, hvc⟩
    rw [hf x, hvc, map_smul]; ext j
    change (∑ l : Fin 125, ((coordEmbedVec ι x.1) j * (coordEmbedVec ι x.1) l) * (c * (coordEmbedVec ι x.1) l)) =
      c * (coordEmbedVec ι x.1) j
    have hnorm1 : ∑ l : Fin 125, (coordEmbedVec ι x.1) l * (coordEmbedVec ι x.1) l = 1 := by
      have hx : ∑ a : Fin 5, (x.1 a) ^ 2 = 1 := by
        have h := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.mp x.2)
        rw [EuclideanSpace.norm_sq_eq] at h; simpa [sq] using h
      simpa [sq] using (coordEmbedVec_norm_sq ι x.1).trans hx
    calc ∑ l : Fin 125, ((coordEmbedVec ι x.1) j * (coordEmbedVec ι x.1) l) * (c * (coordEmbedVec ι x.1) l)
        = c * (coordEmbedVec ι x.1) j * ∑ l : Fin 125, (coordEmbedVec ι x.1) l * (coordEmbedVec ι x.1) l := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
      _ = c * (coordEmbedVec ι x.1) j := by rw [hnorm1, mul_one]
  have hcoord_apply : ∀ (v : EuclideanSpace ℝ (Fin 5)) (a : Fin 5), coordEmbedVec ι v (ι a) = v a := fun v a => by
    have hex : ∃ b : Fin 5, ι b = ι a := ⟨a, rfl⟩
    have hc : Classical.choose hex = a := ι.injective (Classical.choose_spec hex)
    change (if h : ∃ b : Fin 5, ι b = ι a then v (Classical.choose h) else 0) = v a
    rw [dif_pos hex, hc]
  have hinv_mem : ∀ (p : RealProjManifold 4) (w : TautLineFiber 124 (f p)),
      (realProjHomeomorphGrassmannian 4 p).1 *ᵥ ((EuclideanSpace.equiv (Fin 5) ℝ).symm fun a => w.1 (ι a)) =
        ((EuclideanSpace.equiv (Fin 5) ℝ).symm fun a => w.1 (ι a)) := fun p w => by
    have hp : ∃ x : SmoothSphere 4, rpProj 4 x = p := Quotient.mk_surjective p
    obtain ⟨x, rfl⟩ := hp
    let wv : EuclideanSpace ℝ (Fin 125) := w.1
    have hw : (realProjHomeomorphGrassmannian 124 (f (rpProj 4 x))).1 *ᵥ wv = wv := w.2
    rw [hf x] at hw
    ext a; have hwa := congrFun hw (ι a)
    change ∑ l : Fin 125, ((coordEmbedVec ι x.1) (ι a) * (coordEmbedVec ι x.1) l) * wv l = wv (ι a) at hwa
    change ∑ b : Fin 5, (x.1 a * x.1 b) * wv (ι b) = wv (ι a)
    rw [← hwa, ← Finset.sum_subset (Finset.subset_univ (Finset.univ.image ι)) (fun l _ hl => by
      have hnot : ¬ ∃ b : Fin 5, ι b = l := fun ⟨b, hb⟩ => hl (Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hb⟩)
      have h0 : coordEmbedVec ι x.1 l = 0 := by
        change (if h : ∃ b : Fin 5, ι b = l then x.1 (Classical.choose h) else 0) = 0; rw [dif_neg hnot]
      rw [h0, mul_zero, zero_mul]), Finset.sum_image (fun _ _ _ _ h => ι.injective h)]
    exact Finset.sum_congr rfl fun b _ => by rw [hcoord_apply, hcoord_apply]
  let fibHomeo (p : RealProjManifold 4) : TautLineFiber 4 p ≃ₜ TautLineFiber 124 (f p) :=
    { toFun := fun v => ⟨coordEmbedVec ι v.1, hmem p v⟩
      invFun := fun w => ⟨(EuclideanSpace.equiv (Fin 5) ℝ).symm fun a => w.1 (ι a), hinv_mem p w⟩
      left_inv := fun v => Subtype.ext (PiLp.ext fun a => hcoord_apply v.1 a)
      right_inv := fun w => Subtype.ext (PiLp.ext fun j => by
        by_cases h : ∃ a : Fin 5, ι a = j
        · rcases h with ⟨a, rfl⟩; exact hcoord_apply _ a
        · have h0 : coordEmbedVec ι ((EuclideanSpace.equiv (Fin 5) ℝ).symm fun a => w.1 (ι a)) j = 0 := by
            change (if h' : ∃ a : Fin 5, ι a = j then _ else 0) = 0; rw [dif_neg h]
          rw [h0]
          have hp : ∃ x : SmoothSphere 4, rpProj 4 x = p := Quotient.mk_surjective p
          obtain ⟨x, rfl⟩ := hp
          let wv : EuclideanSpace ℝ (Fin 125) := w.1
          have hw : (realProjHomeomorphGrassmannian 124 (f (rpProj 4 x))).1 *ᵥ wv = wv := w.2
          rw [hf x] at hw
          have hwj := congrFun hw j
          change ∑ l : Fin 125, ((coordEmbedVec ι x.1) j * (coordEmbedVec ι x.1) l) * wv l = wv j at hwj
          have hx0 : coordEmbedVec ι x.1 j = 0 := by
            change (if h' : ∃ a : Fin 5, ι a = j then _ else 0) = 0; rw [dif_neg h]
          simpa [hx0] using hwj)
      continuous_toFun := (hpush_cont.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := ((EuclideanSpace.equiv (Fin 5) ℝ).symm.continuous.comp
        (continuous_pi fun a => (EuclideanSpace.proj (ι a)).continuous.comp continuous_subtype_val)).subtype_mk _ }
  let φ : C(Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1)) (TautLineFiber 4),
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin 1)) (TautLineFiber 124)) :=
    ⟨fun q => Bundle.TotalSpace.mk (f q.1) (fibHomeo q.1 q.2), by
      have hproj := FiberBundle.continuous_proj (EuclideanSpace ℝ (Fin 1)) (TautLineFiber 4)
      rw [(inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin 1)) (TautFiber 1 125) (realProjHomeomorphGrassmannian 124)).continuous_iff]
      refine (f.continuous.comp hproj).prodMk ?_; rw [(isInducing_tautEmbed 1 125).continuous_iff]
      exact ((realProjHomeomorphGrassmannian 124).continuous.comp (f.continuous.comp hproj)).prodMk
        (hpush_cont.comp (continuous_snd.comp ((isInducing_tautEmbed 1 5).continuous.comp
          (Pullback.continuous_lift (EuclideanSpace ℝ (Fin 1)) (TautFiber 1 5) (realProjHomeomorphGrassmannian 4)))))⟩
  exact (bundleSWClassGen_pullback (E₁ := TautLineFiber 4) (E₂ := TautLineFiber 124)
    (eucEquivFin 1) (eucEquivFin_nonzero 1) (eucEquivFin 1) (eucEquivFin_nonzero 1)
    f φ (fun _ => rfl) (fun p => ⟨fibHomeo p, fun _ => rfl, fun v =>
      ⟨fun hv h0 => hv (Subtype.ext (hpush_inj ((congrArg Subtype.val h0).trans (map_zero _).symm))),
       fun h0 hv => h0 (by rw [hv]; exact Subtype.ext (map_zero _))⟩⟩) 1).symm

private def homeoCohEquiv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) (m : ℕ) :
    topCohomology Y m ≃ₗ[ZMod 2] topCohomology X m where
  toFun := Mod2CapProduct.cohomologyMap (topSSetMap ⟨e, e.continuous⟩) m
  invFun := Mod2CapProduct.cohomologyMap (topSSetMap ⟨e.symm, e.symm.continuous⟩) m
  map_add' := map_add _
  map_smul' := map_smul _
  left_inv y := (topCohomologyMap_comp_eq_t (h := ContinuousMap.id Y) e.apply_symm_apply m y).trans
    (topCohomologyMap_id_t (fun _ => rfl) m y)
  right_inv x := (topCohomologyMap_comp_eq_t (h := ContinuousMap.id X) e.symm_apply_apply m x).trans
    (topCohomologyMap_id_t (fun _ => rfl) m x)

private lemma topCup_one_left {Z : Type} [TopologicalSpace Z] (y : topCohomology Z 1) :
    cup (topSSet Z) (cohomologyOne (topSSet Z)) y = y :=
  topToRing_injective Z 1 (by
    change topToRing Z (0 + 1) (cup (topSSet Z) (cohomologyOne (topSSet Z)) y) = topToRing Z 1 y
    rw [← topToRing_mul Z (p := 0) (q := 1), topToRing_one, one_mul])

private lemma topCup_one_right {Z : Type} [TopologicalSpace Z] {d : ℕ} (y : topCohomology Z d) :
    cup (topSSet Z) y (cohomologyOne (topSSet Z)) = y :=
  topToRing_injective Z d (by
    change topToRing Z (d + 0) (cup (topSSet Z) y (cohomologyOne (topSSet Z))) = topToRing Z d y
    rw [← topToRing_mul Z (p := d) (q := 0), topToRing_one, mul_one])

private lemma topCohomologyMap_one {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (g : C(X, Y)) :
    Mod2CapProduct.cohomologyMap (topSSetMap g) 0 (cohomologyOne (topSSet Y)) = cohomologyOne (topSSet X) :=
  topToRing_injective X 0 (by rw [← topToRing_pullback, topToRing_one, map_one, topToRing_one])

private lemma rp4_prod_cohomology_zero (X : Type) [TopologicalSpace X] (y : topCohomology (X × RealProjManifold 4) 0) :
    ∃ b : topCohomology X 0, y = Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) 0 b := by
  obtain ⟨u, hu⟩ := (realLerayHirschProd_bijective X 4 0).2 y
  let i0 : {i : Fin (4 + 1) // i.1 ≤ 0} := ⟨0, le_rfl⟩
  refine ⟨u i0, hu.symm.trans ?_⟩
  change ∑ i : {i : Fin (4 + 1) // i.1 ≤ 0}, _ = _
  have huniv : (Finset.univ : Finset {i : Fin (4 + 1) // i.1 ≤ 0}) = {i0} := by
    ext ⟨⟨i, hi⟩, hle⟩; have hi' : i ≤ 0 := hle
    simp only [Finset.mem_univ, Finset.mem_singleton, Subtype.ext_iff, Fin.ext_iff, true_iff, i0]
    change i = 0; omega
  rw [huniv, Finset.sum_singleton]; exact topCup_one_right _

private lemma rp4_prod_cohomology_one (X : Type) [TopologicalSpace X] (y : topCohomology (X × RealProjManifold 4) 1) :
    ∃ (a : topCohomology X 1) (b : topCohomology X 0),
      y = Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) 1 a +
        cup (topSSet _) (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) 0 b)
          (Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.snd, continuous_snd⟩) 1 (rpGen 4)) := by
  obtain ⟨u, hu⟩ := (realLerayHirschProd_bijective X 4 1).2 y
  let i0 : {i : Fin (4 + 1) // i.1 ≤ 1} := ⟨0, Nat.zero_le 1⟩
  let i1 : {i : Fin (4 + 1) // i.1 ≤ 1} := ⟨1, le_rfl⟩
  refine ⟨u i0, u i1, hu.symm.trans ?_⟩
  change ∑ i : {i : Fin (4 + 1) // i.1 ≤ 1}, _ = _
  have huniv : (Finset.univ : Finset {i : Fin (4 + 1) // i.1 ≤ 1}) = {i0, i1} := by
    ext ⟨⟨i, hi⟩, hle⟩; have hi' : i ≤ 1 := hle
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff, Fin.ext_iff, true_iff, i0, i1]
    change i = 0 ∨ i = 1; omega
  rw [huniv, Finset.sum_pair (by decide)]
  congr 1
  · exact topCup_one_right _
  · exact congrArg (cup (topSSet _) _) (topCup_one_left _)

private lemma rp3_cohomology_one_span (α : topCohomology (Fin 3 → RealProjManifold 4) 1) :
    ∃ c : Fin 3 → ZMod 2, α = ∑ r : Fin 3,
      c r • Mod2CapProduct.cohomologyMap
        (topSSetMap ⟨fun p : Fin 3 → RealProjManifold 4 => p r, continuous_apply r⟩) 1 (rpGen 4) := by
  let e := prodRP3QuotEquiv
  let β := (homeoCohEquiv e 1).symm α
  obtain ⟨u1, u0, hu⟩ := rp4_prod_cohomology_one (RealProjManifold 4 × RealProjManifold 4) β
  obtain ⟨v1, v0, hv⟩ := rp4_prod_cohomology_one (RealProjManifold 4) u1
  obtain ⟨w0, hw⟩ := rp4_prod_cohomology_zero (RealProjManifold 4) u0
  let c0 := rpCohomologyEquivZMod2 4 1 (by omega) v1
  let c1 := rpCohomologyEquivZMod2 4 0 (by omega) v0
  let c2 := rpCohomologyEquivZMod2 4 0 (by omega) w0
  refine ⟨![c0, c1, c2], ?_⟩
  apply (homeoCohEquiv e 1).symm.injective
  have hv1 : v1 = c0 • rpGen 4 := by
    have h := (rpCohomologyEquivZMod2 4 1 (by omega)).symm_apply_apply v1
    rw [rpCohomologyEquivZMod2_symm_apply, rpGenPow_one] at h; exact h.symm
  have hv0 : v0 = c1 • cohomologyOne (topSSet _) := by
    have h := (rpCohomologyEquivZMod2 4 0 (by omega)).symm_apply_apply v0
    rw [rpCohomologyEquivZMod2_symm_apply, rpGenPow_zero] at h; exact h.symm
  have hw0 : w0 = c2 • cohomologyOne (topSSet _) := by
    have h := (rpCohomologyEquivZMod2 4 0 (by omega)).symm_apply_apply w0
    rw [rpCohomologyEquivZMod2_symm_apply, rpGenPow_zero] at h; exact h.symm
  have hcup_smul : ∀ {Z : Type} [TopologicalSpace Z] (r : ZMod 2) (y : topCohomology Z 1),
      cup (topSSet Z) (r • cohomologyOne (topSSet Z)) y = r • y := fun {Z _} r y => by
    rw [LinearMap.map_smul, LinearMap.smul_apply, topCup_one_left]
  have hw' : u0 = c2 • cohomologyOne (topSSet _) := by
    rw [hw, hw0, LinearMap.map_smul, topCohomologyMap_one]
  have hv' : u1 = c0 • Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.fst, continuous_fst⟩) 1 (rpGen 4) +
      c1 • Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.snd, continuous_snd⟩) 1 (rpGen 4) := by
    rw [hv, hv1, hv0, LinearMap.map_smul, LinearMap.map_smul, topCohomologyMap_one, hcup_smul]
  have hβ : β = c0 • Mod2CapProduct.cohomologyMap (topSSetMap ⟨fun q : (RealProjManifold 4 × RealProjManifold 4) × RealProjManifold 4 => q.1.1, continuous_fst.comp continuous_fst⟩) 1 (rpGen 4) +
      c1 • Mod2CapProduct.cohomologyMap (topSSetMap ⟨fun q : (RealProjManifold 4 × RealProjManifold 4) × RealProjManifold 4 => q.1.2, continuous_snd.comp continuous_fst⟩) 1 (rpGen 4) +
      c2 • Mod2CapProduct.cohomologyMap (topSSetMap ⟨Prod.snd, continuous_snd⟩) 1 (rpGen 4) := by
    rw [hu, hv', hw', LinearMap.map_add, LinearMap.map_smul, LinearMap.map_smul, LinearMap.map_smul,
      topCohomologyMap_one, hcup_smul,
      topCohomologyMap_comp_eq_t (h := ⟨fun q => q.1.1, continuous_fst.comp continuous_fst⟩) (fun _ => rfl),
      topCohomologyMap_comp_eq_t (h := ⟨fun q => q.1.2, continuous_snd.comp continuous_fst⟩) (fun _ => rfl)]
  change β = _
  rw [hβ, Fin.sum_univ_three, map_add, map_add, map_smul, map_smul, map_smul]
  congr 1; congr 1
  · congr 1; exact (topCohomologyMap_comp_eq_t (f := ⟨e.symm, e.symm.continuous⟩) (h := ⟨fun q => q.1.1, continuous_fst.comp continuous_fst⟩) (fun _ => rfl) 1 (rpGen 4)).symm
  · congr 1; exact (topCohomologyMap_comp_eq_t (f := ⟨e.symm, e.symm.continuous⟩) (h := ⟨fun q => q.1.2, continuous_snd.comp continuous_fst⟩) (fun _ => rfl) 1 (rpGen 4)).symm
  · congr 1; exact (topCohomologyMap_comp_eq_t (f := ⟨e.symm, e.symm.continuous⟩) (h := ⟨Prod.snd, continuous_snd⟩) (fun _ => rfl) 1 (rpGen 4)).symm

private lemma const_map_pullback_one_zero {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (y₀ : Y) (f : C(X, Y)) (hf : ∀ x, f x = y₀) (α : topCohomology Y 1) :
    Mod2CapProduct.cohomologyMap (topSSetMap f) 1 α = 0 := by
  let c1 : C(X, RealProjManifold 0) := ⟨fun _ => rpProj 0 ⟨EuclideanSpace.single 0 1, by simp⟩, continuous_const⟩
  let c2 : C(RealProjManifold 0, Y) := ⟨fun _ => y₀, continuous_const⟩
  rw [← topCohomologyMap_comp_eq_t (f := c1) (g := c2) (h := f) (fun x => (hf x).symm) 1 α]
  have : Subsingleton (topCohomology (RealProjManifold 0) 1) := rpCohomology_subsingleton_of_gt 0 1 (by omega)
  rw [Subsingleton.elim (Mod2CapProduct.cohomologyMap (topSSetMap c2) 1 α) 0, map_zero]

/-- `H¹` pullback of `rpGen 124` along `segreRP b : (ℝℙ⁴)³ → ℝℙ¹²⁴`. -/
theorem segreRP_pullback_rpGen (b : Fin 3 → Bool) :
    Mod2CapProduct.cohomologyMap (topSSetMap (segreRP b)) 1 (rpGen 124) =
      ∑ r : Fin 3, (if b r then (1 : ZMod 2) else 0) •
        Mod2CapProduct.cohomologyMap (topSSetMap ⟨fun p : Fin 3 → RealProjManifold 4 => p r, continuous_apply r⟩) 1 (rpGen 4) := by
  obtain ⟨c, hc⟩ := rp3_cohomology_one_span (Mod2CapProduct.cohomologyMap (topSSetMap (segreRP b)) 1 (rpGen 124))
  rw [hc]; refine Finset.sum_congr rfl fun r _ => ?_; congr 1
  let axis : C(RealProjManifold 4, Fin 3 → RealProjManifold 4) :=
    ⟨fun p s => if s = r then p else rpProj 4 baseSph4,
      continuous_pi fun s => by
        by_cases hs : s = r
        · simp only [if_pos hs]; exact continuous_id
        · simp only [if_neg hs]; exact continuous_const⟩
  have hcomp_rhs : Mod2CapProduct.cohomologyMap (topSSetMap axis) 1
      (∑ s : Fin 3, c s • Mod2CapProduct.cohomologyMap (topSSetMap ⟨fun p : Fin 3 → RealProjManifold 4 => p s, continuous_apply s⟩) 1 (rpGen 4)) =
      c r • rpGen 4 := by
    rw [map_sum, Finset.sum_eq_single r]
    · rw [map_smul, topCohomologyMap_comp_eq_t (h := ContinuousMap.id _) (fun p => by simp [axis]),
        topCohomologyMap_id_t (fun _ => rfl)]
    · intro s _ hsr
      rw [map_smul, topCohomologyMap_comp_eq_t (h := ⟨fun _ => rpProj 4 baseSph4, continuous_const⟩) (fun _ => by simp [axis, hsr]),
        const_map_pullback_one_zero (rpProj 4 baseSph4) _ (fun _ => rfl), smul_zero]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hcomp_lhs := congrArg (Mod2CapProduct.cohomologyMap (topSSetMap axis) 1) hc
  rw [hcomp_rhs] at hcomp_lhs
  have haxis_lhs : Mod2CapProduct.cohomologyMap (topSSetMap axis) 1
      (Mod2CapProduct.cohomologyMap (topSSetMap (segreRP b)) 1 (rpGen 124)) =
      (if b r then (1 : ZMod 2) else 0) • rpGen 4 := by
    by_cases hbr : b r = true
    · rw [if_pos hbr, one_smul, topCohomologyMap_comp_eq_t (h := (segreRP b).comp axis) (fun _ => rfl)]
      have hcoord : ∀ (ι : Fin 5 ↪ Fin 125),
          (∀ (x : SmoothSphere 4) (j : Fin 125),
            (if b 0 then (if (0 : Fin 3) = r then x else baseSph4) else baseSph4).1 (idx125.symm j).1 *
            (if b 1 then (if (1 : Fin 3) = r then x else baseSph4) else baseSph4).1 (idx125.symm j).2.1 *
            (if b 2 then (if (2 : Fin 3) = r then x else baseSph4) else baseSph4).1 (idx125.symm j).2.2 =
            if h : ∃ a : Fin 5, ι a = j then x.1 (Classical.choose h) else 0) →
          Mod2CapProduct.cohomologyMap (topSSetMap ((segreRP b).comp axis)) 1 (rpGen 124) = rpGen 4 :=
        fun ι hι => rpEmbed_pullback_gen ι ((segreRP b).comp axis) fun x => by
          change segreRP b (axis (rpProj 4 x)) = _
          have hax : axis (rpProj 4 x) = fun s => rpProj 4 (if s = r then x else baseSph4) :=
            funext fun s => by change (if s = r then rpProj 4 x else rpProj 4 baseSph4) = _; split_ifs <;> rfl
          rw [hax, segreRP_apply]; congr 1; apply Subtype.ext; apply PiLp.ext; intro j; exact hι x j
      match r with
      | 0 =>
        let ι : Fin 5 ↪ Fin 125 := ⟨fun a => idx125 (a, 0, 0), fun _ _ h => congrArg Prod.fst (idx125.injective h)⟩
        refine hcoord ι fun x j => ?_
        obtain ⟨⟨t0, t1, t2⟩, ht⟩ : ∃ t, idx125 t = j := ⟨idx125.symm j, idx125.apply_symm_apply j⟩
        subst ht; rw [idx125.symm_apply_apply]
        by_cases h0 : t1 = 0 ∧ t2 = 0
        · rcases h0 with ⟨rfl, rfl⟩
          have hex : ∃ a : Fin 5, ι a = idx125 (t0, 0, 0) := ⟨t0, rfl⟩
          have hc' : Classical.choose hex = t0 := ι.injective (Classical.choose_spec hex)
          rw [dif_pos hex, hc']; simp [hbr, baseSph4]
        · have hnot : ¬ ∃ a : Fin 5, ι a = idx125 (t0, t1, t2) := fun ⟨a, ha⟩ => by
            have := idx125.injective ha; exact h0 ⟨congrArg (fun q => q.2.1) this.symm, congrArg (fun q => q.2.2) this.symm⟩
          rw [dif_neg hnot]; rcases not_and_or.mp h0 with h1 | h2 <;> [simp [hbr, baseSph4, h1]; simp [hbr, baseSph4, h2]]
      | 1 =>
        let ι : Fin 5 ↪ Fin 125 := ⟨fun a => idx125 (0, a, 0), fun _ _ h => congrArg (fun q => q.2.1) (idx125.injective h)⟩
        refine hcoord ι fun x j => ?_
        obtain ⟨⟨t0, t1, t2⟩, ht⟩ : ∃ t, idx125 t = j := ⟨idx125.symm j, idx125.apply_symm_apply j⟩
        subst ht; rw [idx125.symm_apply_apply]
        by_cases h0 : t0 = 0 ∧ t2 = 0
        · rcases h0 with ⟨rfl, rfl⟩
          have hex : ∃ a : Fin 5, ι a = idx125 (0, t1, 0) := ⟨t1, rfl⟩
          have hc' : Classical.choose hex = t1 := ι.injective (Classical.choose_spec hex)
          rw [dif_pos hex, hc']; simp [hbr, baseSph4]
        · have hnot : ¬ ∃ a : Fin 5, ι a = idx125 (t0, t1, t2) := fun ⟨a, ha⟩ => by
            have := idx125.injective ha; exact h0 ⟨congrArg Prod.fst this.symm, congrArg (fun q => q.2.2) this.symm⟩
          rw [dif_neg hnot]; rcases not_and_or.mp h0 with h1 | h2 <;> [simp [hbr, baseSph4, h1]; simp [hbr, baseSph4, h2]]
      | 2 =>
        let ι : Fin 5 ↪ Fin 125 := ⟨fun a => idx125 (0, 0, a), fun _ _ h => congrArg (fun q => q.2.2) (idx125.injective h)⟩
        refine hcoord ι fun x j => ?_
        obtain ⟨⟨t0, t1, t2⟩, ht⟩ : ∃ t, idx125 t = j := ⟨idx125.symm j, idx125.apply_symm_apply j⟩
        subst ht; rw [idx125.symm_apply_apply]
        by_cases h0 : t0 = 0 ∧ t1 = 0
        · rcases h0 with ⟨rfl, rfl⟩
          have hex : ∃ a : Fin 5, ι a = idx125 (0, 0, t2) := ⟨t2, rfl⟩
          have hc' : Classical.choose hex = t2 := ι.injective (Classical.choose_spec hex)
          rw [dif_pos hex, hc']; simp [hbr, baseSph4]
        · have hnot : ¬ ∃ a : Fin 5, ι a = idx125 (t0, t1, t2) := fun ⟨a, ha⟩ => by
            have := idx125.injective ha; exact h0 ⟨congrArg Prod.fst this.symm, congrArg (fun q => q.2.1) this.symm⟩
          rw [dif_neg hnot]; rcases not_and_or.mp h0 with h1 | h2 <;> [simp [hbr, baseSph4, h1]; simp [hbr, baseSph4, h2]]
    · rw [if_neg hbr, zero_smul, topCohomologyMap_comp_eq_t (h := (segreRP b).comp axis) (fun _ => rfl)]
      refine const_map_pullback_one_zero (rpProj 124 (segreSph b (fun _ => baseSph4))) _ (fun p => ?_) _
      obtain ⟨x, rfl⟩ := Quotient.mk_surjective p
      have hax : axis (rpProj 4 x) = fun s => rpProj 4 (if s = r then x else baseSph4) :=
        funext fun s => by change (if s = r then rpProj 4 x else rpProj 4 baseSph4) = _; split_ifs <;> rfl
      change segreRP b (axis (rpProj 4 x)) = _
      rw [hax, segreRP_apply]; congr 1; apply Subtype.ext; apply PiLp.ext; intro j
      have hbrF : b r = false := Bool.eq_false_iff.mpr hbr
      change (if b 0 then (if (0 : Fin 3) = r then x else baseSph4) else baseSph4).1 (idx125.symm j).1 *
          (if b 1 then (if (1 : Fin 3) = r then x else baseSph4) else baseSph4).1 (idx125.symm j).2.1 *
          (if b 2 then (if (2 : Fin 3) = r then x else baseSph4) else baseSph4).1 (idx125.symm j).2.2 =
        (if b 0 then baseSph4 else baseSph4).1 (idx125.symm j).1 *
          (if b 1 then baseSph4 else baseSph4).1 (idx125.symm j).2.1 *
          (if b 2 then baseSph4 else baseSph4).1 (idx125.symm j).2.2
      match r with | 0 => simp [hbrF] | 1 => simp [hbrF] | 2 => simp [hbrF]
  have h1 := congrArg (rpCohomologyEquivZMod2 4 1 (by omega)) (haxis_lhs.symm.trans hcomp_lhs)
  simp only [map_smul, ← rpGenPow_one 4, rpCohomologyEquivZMod2_genPow, smul_eq_mul, mul_one] at h1
  exact h1.symm

/-! ### 2. Dickson Polynomials and Non-Vanishing of `w₄, w₆, w₇` on `BSpin` -/

/-- The `n`-th Dickson polynomial `e_n(0, x, y, x+y, z, x+z, y+z, x+y+z) ∈ 𝔽₂[x, y, z]`. -/
def dicksonPoly (n : ℕ) : MvPolynomial (Fin 3) (ZMod 2) :=
  MvPolynomial.aeval (fun i : Fin 8 =>
    ∑ r : Fin 3, if dicksonBit r i then MvPolynomial.X r else 0) (MvPolynomial.esymm (Fin 8) (ZMod 2) n)

private lemma dicksonPoly_deg_le_four (n : ℕ) :
    ∀ d ∈ (dicksonPoly n).support, ∀ r : Fin 3, d r ≤ 4 := by
  let L : Fin 8 → MvPolynomial (Fin 3) (ZMod 2) := fun i =>
    ∑ r : Fin 3, if dicksonBit r i then MvPolynomial.X r else 0
  have hL_deg : ∀ (i : Fin 8) (d : Fin 3 →₀ ℕ), d ∈ (L i).support →
      ∀ r : Fin 3, d r ≤ if dicksonBit r i then 1 else 0 := fun i d hd r => by
    rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hd) with ⟨s, _, hs⟩
    by_cases hbs : dicksonBit s i = true
    · rw [if_pos hbs, MvPolynomial.support_X, Finset.mem_singleton] at hs; subst hs
      by_cases hrs : r = s
      · subst hrs; simp [hbs]
      · simp [hrs]
    · rw [if_neg hbs, MvPolynomial.support_zero] at hs; exact absurd hs (Finset.notMem_empty _)
  have hprod_deg : ∀ (S : Finset (Fin 8)) (d : Fin 3 →₀ ℕ), d ∈ (∏ i ∈ S, L i).support →
      ∀ r : Fin 3, d r ≤ ∑ i ∈ S, if dicksonBit r i then 1 else 0 := by
    intro S; induction S using Finset.induction with
    | empty => intro d hd r; rw [Finset.prod_empty, MvPolynomial.support_one, Finset.mem_singleton] at hd; subst hd; simp
    | insert a S ha ih =>
      intro d hd r; rw [Finset.prod_insert ha] at hd
      rcases Finset.mem_add.mp (MvPolynomial.support_mul _ _ hd) with ⟨d₁, hd₁, d₂, hd₂, rfl⟩
      rw [Finset.sum_insert ha, Finsupp.coe_add, Pi.add_apply]
      exact add_le_add (hL_deg a d₁ hd₁ r) (ih d₂ hd₂ r)
  intro d hd r
  change d ∈ (MvPolynomial.aeval L (MvPolynomial.esymm (Fin 8) (ZMod 2) n)).support at hd
  rw [MvPolynomial.esymm, map_sum] at hd
  rcases Finset.mem_biUnion.mp (MvPolynomial.support_sum hd) with ⟨S, _, hS⟩
  rw [map_prod] at hS
  calc d r ≤ ∑ i ∈ S, if dicksonBit r i then 1 else 0 := hprod_deg S d (by simpa using hS) r
    _ ≤ ∑ i : Fin 8, if dicksonBit r i then 1 else 0 := Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
    _ = 4 := by fin_cases r <;> decide

private lemma dicksonPoly_ne_zero_4_6_7 :
    dicksonPoly 4 ≠ 0 ∧ dicksonPoly 6 ≠ 0 ∧ dicksonPoly 7 ≠ 0 := by
  have heval : ∀ {R : Type} [CommRing R] [Algebra (ZMod 2) R] (v : Fin 3 → R) (n : ℕ),
      MvPolynomial.aeval v (dicksonPoly n) =
        ∑ S ∈ Finset.powersetCard n (Finset.univ : Finset (Fin 8)),
          ∏ i ∈ S, ∑ r : Fin 3, if dicksonBit r i then v r else 0 := fun v n => by
    simp only [dicksonPoly, MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.aeval_X]
    refine Finset.sum_congr rfl fun S _ => Finset.prod_congr rfl fun i _ => ?_
    exact Finset.sum_congr rfl fun r _ => by split_ifs <;> simp
  refine ⟨fun h4 => ?_, fun h6 => ?_, fun h7 => ?_⟩
  · let v4 : Fin 3 → ZMod 2 := ![1, 0, 0]
    have h := congrArg (MvPolynomial.aeval v4) h4; rw [heval, map_zero] at h
    let nz4 : Finset (Fin 8) := {1, 3, 5, 7}
    have hsum4 : (∑ S ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 8)),
        ∏ i ∈ S, ∑ r : Fin 3, if dicksonBit r i then v4 r else 0) =
        ∏ i ∈ nz4, ∑ r : Fin 3, if dicksonBit r i then v4 r else 0 := by
      rw [Finset.sum_eq_single nz4]
      · intro S hS hSne
        have hhas : (0 : Fin 8) ∈ S ∨ (2 : Fin 8) ∈ S ∨ (4 : Fin 8) ∈ S ∨ (6 : Fin 8) ∈ S := by
          by_contra hnot; push Not at hnot
          have hsub : S ⊆ nz4 := fun i hi => by fin_cases i <;> simp_all [nz4]
          exact hSne (Finset.eq_of_subset_of_card_le hsub (by rw [(Finset.mem_powersetCard.mp hS).2]; decide))
        rcases hhas with h0 | h2 | h4' | h6' <;>
          [exact Finset.prod_eq_zero h0 (by decide); exact Finset.prod_eq_zero h2 (by decide);
           exact Finset.prod_eq_zero h4' (by decide); exact Finset.prod_eq_zero h6' (by decide)]
      · intro hnot; exact absurd (by decide : nz4 ∈ Finset.powersetCard 4 (Finset.univ : Finset (Fin 8))) hnot
    rw [hsum4] at h
    exact (by decide : (∏ i ∈ nz4, ∑ r : Fin 3, if dicksonBit r i then v4 r else 0) ≠ 0) h
  · let v6 : Fin 3 → Polynomial (ZMod 2) := ![1, Polynomial.X, 0]
    have h := congrArg (MvPolynomial.aeval v6) h6; rw [heval, map_zero] at h
    let nz6 : Finset (Fin 8) := {1, 2, 3, 5, 6, 7}
    have hsum6 : (∑ S ∈ Finset.powersetCard 6 (Finset.univ : Finset (Fin 8)),
        ∏ i ∈ S, ∑ r : Fin 3, if dicksonBit r i then v6 r else 0) =
        ∏ i ∈ nz6, ∑ r : Fin 3, if dicksonBit r i then v6 r else 0 := by
      rw [Finset.sum_eq_single nz6]
      · intro S hS hSne
        have hhas0 : (0 : Fin 8) ∈ S ∨ (4 : Fin 8) ∈ S := by
          by_contra hnot; push Not at hnot
          exact hSne (Finset.eq_of_subset_of_card_le (fun i hi => by fin_cases i <;> simp_all [nz6])
            (by rw [(Finset.mem_powersetCard.mp hS).2]; decide))
        rcases hhas0 with h0 | h4
        · exact Finset.prod_eq_zero h0 (by simp [dicksonBit, v6])
        · exact Finset.prod_eq_zero h4 (by simp [dicksonBit, v6, Fin.sum_univ_three])
      · intro hnot; exact absurd (by decide : nz6 ∈ Finset.powersetCard 6 (Finset.univ : Finset (Fin 8))) hnot
    rw [hsum6] at h
    have h1X : (1 + Polynomial.X : Polynomial (ZMod 2)) ≠ 0 := fun h0 => by
      have := congrArg (Polynomial.eval 0) h0; simp at this
    refine (Finset.prod_ne_zero_iff.mpr fun i hi => ?_) h
    have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by simpa [nz6] using hi
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [dicksonBit, v6, Fin.sum_univ_three, h1X]
  · let v7 : Fin 3 → Polynomial (ZMod 2) := ![1, Polynomial.X, Polynomial.X ^ 3]
    have h := congrArg (MvPolynomial.aeval v7) h7; rw [heval, map_zero] at h
    let nz7 : Finset (Fin 8) := {1, 2, 3, 4, 5, 6, 7}
    have hsum7 : (∑ S ∈ Finset.powersetCard 7 (Finset.univ : Finset (Fin 8)),
        ∏ i ∈ S, ∑ r : Fin 3, if dicksonBit r i then v7 r else 0) =
        ∏ i ∈ nz7, ∑ r : Fin 3, if dicksonBit r i then v7 r else 0 := by
      rw [Finset.sum_eq_single nz7]
      · intro S hS hSne
        have h0 : (0 : Fin 8) ∈ S := by
          by_contra hnot
          exact hSne (Finset.eq_of_subset_of_card_le (fun i hi => by fin_cases i <;> simp_all [nz7])
            (by rw [(Finset.mem_powersetCard.mp hS).2]; decide))
        exact Finset.prod_eq_zero h0 (by simp [dicksonBit, v7])
      · intro hnot; exact absurd (by decide : nz7 ∈ Finset.powersetCard 7 (Finset.univ : Finset (Fin 8))) hnot
    rw [hsum7] at h
    have h1X : (1 + Polynomial.X : Polynomial (ZMod 2)) ≠ 0 := fun h0 => by have := congrArg (Polynomial.eval 0) h0; simp at this
    have h1X3 : (1 + Polynomial.X ^ 3 : Polynomial (ZMod 2)) ≠ 0 := fun h0 => by have := congrArg (Polynomial.eval 0) h0; simp at this
    have hXX3 : (Polynomial.X + Polynomial.X ^ 3 : Polynomial (ZMod 2)) ≠ 0 := fun h0 => by have := congrArg (fun p => p.coeff 1) h0; simp [Polynomial.coeff_X_pow] at this
    have h1XX3 : (1 + Polynomial.X + Polynomial.X ^ 3 : Polynomial (ZMod 2)) ≠ 0 := fun h0 => by have := congrArg (Polynomial.eval 0) h0; simp at this
    refine (Finset.prod_ne_zero_iff.mpr fun i hi => ?_) h
    have : i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by simpa [nz7] using hi
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [dicksonBit, v7, Fin.sum_univ_three, h1X, h1X3, hXX3, h1XX3]

/-- Pullback of `w_n(γ_Spin)` along `spinDicksonMap hk m` equals `evalRP 3 4 (dicksonPoly n)`. -/
theorem spinDicksonMap_pullback_swClass {k : ℕ} (hk : 8 ≤ k) (m n : ℕ) :
    letI : CompactSpace (spinStructure k (k * 125) m).B := instCompactSpacePrincipalClassifyingSpace
    pullbackAlgHom (TopCat.ofHom (spinDicksonMap hk m))
      (topToRing (spinStructure k (k * 125) m).B n
        (bundleSWClass k (spinStructure k (k * 125) m).tautBundle n)) =
      evalRP 3 4 (dicksonPoly n) := by
  have : CompactSpace (spinStructure k (k * 125) m).B := instCompactSpacePrincipalClassifyingSpace
  let fMap : C((spinStructure k (k * 125) m).B, Grassmannian k (k * 125)) :=
    (spinStructure k (k * 125) m).map
  let φLift : C(Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) (Bundle.Pullback fMap (TautFiber k (k * 125))),
      Bundle.TotalSpace (EuclideanSpace ℝ (Fin k)) (TautFiber k (k * 125))) :=
    ⟨Bundle.Pullback.lift fMap, Pullback.continuous_lift (EuclideanSpace ℝ (Fin k)) (TautFiber k (k * 125)) fMap⟩
  have hsw_pull : bundleSWClass k (spinStructure k (k * 125) m).tautBundle n =
      Mod2CapProduct.cohomologyMap (topSSetMap fMap) n (bundleSWClass k (TautFiber k (k * 125)) n) :=
    bundleSWClassGen_pullback (E₁ := Bundle.Pullback fMap (TautFiber k (k * 125))) (E₂ := TautFiber k (k * 125))
      (eucEquivFin k) (eucEquivFin_nonzero k) (eucEquivFin k) (eucEquivFin_nonzero k)
      fMap φLift (fun _ => rfl) (fun _ => ⟨Homeomorph.refl _, fun _ => rfl, fun _ => Iff.rfl⟩) n
  let segTuple : C(Fin 3 → RealProjManifold 4, Fin k → RealProjManifold 124) :=
    ⟨fun p i => segreRP (dicksonBits i) p, continuous_pi fun i => (segreRP (dicksonBits i)).continuous⟩
  rw [hsw_pull, ← topToRing_pullback, ← AlgHom.comp_apply, ← pullbackAlgHom_comp]
  have hfac : TopCat.ofHom (spinDicksonMap hk m) ≫ TopCat.ofHom (spinStructure k (k * 125) m).map =
      TopCat.ofHom segTuple ≫ TopCat.ofHom (splitMap k 124) :=
    TopCat.hom_ext (ContinuousMap.ext fun p => spinDicksonMap_comp_map hk m p)
  rw [hfac, pullbackAlgHom_comp, AlgHom.comp_apply, splitMap_pullback_swClass_eq_esymm k 124 n]
  have hcomp_eval : ∀ P : MvPolynomial (Fin k) (ZMod 2),
      pullbackAlgHom (TopCat.ofHom segTuple) (evalRP k 124 P) =
        evalRP 3 4 (MvPolynomial.aeval (fun i : Fin k =>
          ∑ r : Fin 3, if dicksonBit r i then MvPolynomial.X r else 0) P) := fun P => by
    induction P using MvPolynomial.induction_on with
    | C _ => simp
    | add _ _ hp hq => simp [map_add, hp, hq]
    | mul_X p i hp =>
      rw [map_mul, map_mul, map_mul, map_mul, hp]; congr 1
      simp only [evalRP, MvPolynomial.aeval_X, rpRingGen, topToRing_pullback, map_sum]
      rw [topCohomologyMap_comp_eq_t (h := segreRP (dicksonBits i)) (fun _ => rfl), segreRP_pullback_rpGen, map_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hbi : dicksonBit r i = true <;> simp [dicksonBits, hbi]
  rw [hcomp_eval]; congr 1
  simp only [dicksonPoly, MvPolynomial.esymm, map_sum, map_prod, MvPolynomial.aeval_X]
  let emb : Fin 8 ↪ Fin k := ⟨fun i : Fin 8 => (⟨i.1, by omega⟩ : Fin k),
    fun _ _ h => Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)⟩
  have hbit_emb : ∀ (r : Fin 3) (a : Fin 8), dicksonBit r (emb a) = dicksonBit r a := fun _ _ => rfl
  symm
  refine Finset.sum_bij_ne_zero (fun S _ _ => S.map emb) (fun S hS _ => ?_)
    (fun _ _ _ _ _ _ h => Finset.map_injective emb h) (fun T hT hT0 => ?_) (fun S _ _ => ?_)
  · simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS ⊢; rw [Finset.card_map, hS]
  · have hsub : ∀ i ∈ T, i.1 < 8 := fun i hi => by
      by_contra hge
      exact hT0 (Finset.prod_eq_zero hi (Finset.sum_eq_zero fun r _ => by simp [dicksonBit, hge]))
    have hmap : (T.preimage emb (fun _ _ _ _ h => emb.injective h)).map emb = T := by
      ext i; simp only [Finset.mem_map]
      exact ⟨fun ⟨_, ha, h⟩ => h ▸ Finset.mem_preimage.mp ha, fun hi => ⟨⟨i.1, hsub i hi⟩, Finset.mem_preimage.mpr hi, Fin.ext rfl⟩⟩
    refine ⟨T.preimage emb (fun _ _ _ _ h => emb.injective h), ?_, ?_, hmap⟩
    · simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and] at hT ⊢; rw [← Finset.card_map emb, hmap, hT]
    · intro h0; apply hT0; convert h0 using 1; conv_lhs => rw [← hmap]
      rw [Finset.prod_map]; exact Finset.prod_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => by rw [hbit_emb]
  · rw [Finset.prod_map]; exact Finset.prod_congr rfl fun a _ => Finset.sum_congr rfl fun r _ => by rw [hbit_emb]

/-- **Non-vanishing of `w₄, w₆, w₇` on `BSpin(k, k * 125, m)`:** for every `k ≥ 8` and `m : ℕ`,
the Stiefel–Whitney classes `w₄`, `w₆`, and `w₇` of `(spinStructure k (k * 125) m).tautBundle`
are all nonzero. -/
theorem bSpin_swClass_4_6_7_ne_zero {k : ℕ} (hk : 8 ≤ k) (m : ℕ) :
    letI : CompactSpace (spinStructure k (k * 125) m).B := instCompactSpacePrincipalClassifyingSpace
    bundleSWClass k (spinStructure k (k * 125) m).tautBundle 4 ≠ 0 ∧
    bundleSWClass k (spinStructure k (k * 125) m).tautBundle 6 ≠ 0 ∧
    bundleSWClass k (spinStructure k (k * 125) m).tautBundle 7 ≠ 0 := by
  have : CompactSpace (spinStructure k (k * 125) m).B := instCompactSpacePrincipalClassifyingSpace
  have hne : ∀ n, dicksonPoly n ≠ 0 →
      bundleSWClass k (spinStructure k (k * 125) m).tautBundle n ≠ 0 := fun n hn h0 => by
    have hpull := spinDicksonMap_pullback_swClass hk m n
    rw [h0, map_zero, map_zero] at hpull
    exact hn (rpPi_mvPoly_eval_injective 3 4 (dicksonPoly n) (dicksonPoly_deg_le_four n) hpull.symm)
  exact ⟨hne 4 dicksonPoly_ne_zero_4_6_7.1, hne 6 dicksonPoly_ne_zero_4_6_7.2.1,
    hne 7 dicksonPoly_ne_zero_4_6_7.2.2⟩

/-- Concrete non-vacuous sanity check at `k = 8, m = 0`: `w₄, w₆, w₇ ≠ 0` on `BSpin(8, 1000, 0)`. -/
theorem spinRegularRepLowerBound_sanity :
    letI : CompactSpace (spinStructure 8 (8 * 125) 0).B := instCompactSpacePrincipalClassifyingSpace
    bundleSWClass 8 (spinStructure 8 (8 * 125) 0).tautBundle 4 ≠ 0 ∧
    bundleSWClass 8 (spinStructure 8 (8 * 125) 0).tautBundle 6 ≠ 0 ∧
    bundleSWClass 8 (spinStructure 8 (8 * 125) 0).tautBundle 7 ≠ 0 :=
  bSpin_swClass_4_6_7_ne_zero (le_refl 8) 0

end SymmetryPhysics.Topology.GeometricBordism.SpinLowerBound
